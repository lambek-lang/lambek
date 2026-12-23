#!/usr/bin/env python3
r"""KEXP v1 conformance and Linux benchmarks for LambekKernel.Main (G3-K6).

    python3 tests/test_kernel.py --self-test [--quick]
    python3 tests/test_kernel.py --kernel-bin ./kernel --leanc-bin ./kernel-lean \
        --hw --kernel-aarch64-bin ./kernel-arm --json /tmp/kernel.json

Both executables read stdin to EOF. Raw KEXP means one single-threaded check.
Alternatively prepend exactly 16 bytes, struct.pack("<4sIII", b"LKRN", mode,
threadsLog2, iters), immediately followed by the unchanged KEXP file. All
integers are little endian (LKRN = 0x4e524b4c). Mode 0 checks once. Mode 1
benchmarks max(1,iters) complete checks. threadsLog2 is 0..3 (1, 2, 4, 8
workers). In both modes KEXP policyFlags selects std (0), propext (1),
allow-all (2), none (3), or constructive (4, propext and Quot.sound).
Exit 0 means success, nonzero means rejection. On benchmark success Io.emitU64
prints elapsed_nanos (total monotonic wall time) then checked_decls (number of
KEXP declaration records per check), each as decimal digits plus newline.
Read through EOF even for large modules (LambekCheck exceeds 300 MB).

Supply prebuilt binaries. The A10 needs any dynamic runtime used by leanc.
The private wait4 launcher framing never reaches the checker. Each process
has a 300 s timeout by default. Timings use the median after one warmup per
thread count. Use --modules Std --timeout 900 for a longer Std run. Choose
a disk-backed --remote-dir for large modules (default /var/tmp). On the
host, set TMPDIR to a disk-backed directory if /tmp is tmpfs.
The optional host lean4checker replays .olean modules separately, with a
different root set. Use --lean4checker-bin /path/to/leanchecker for Lean 4.36's
bundled checker.
"""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
LAKE = ["flock", ".lake/lambek-v2-lake.lock", "env", "LEAN_NUM_THREADS=1", "lake", "--wfail"]
MAGIC, VERSION = 0x5058454B, 1
STD, STRICT_PROP, ALLOW_ALL, NO_AXIOMS, CONSTRUCTIVE = range(5)
HEADER = struct.Struct("<10I3Q")
WORD = struct.Struct("<I")
NAME = LEVEL = struct.Struct("<4I")
EXPR = struct.Struct("<6I")
DECL = struct.Struct("<8I")
ENVELOPE = struct.Struct("<4sIII")
AX, DEFN, THM, OPAQUE, QUOT, INDUCT = range(6)
BVAR, SORT, CONST, APP, LAM, FORALL = range(6)
FVAR, MVAR = 12, 13
SUCC, MAX, PARAM = 1, 2, 4
IS_IMPREDICATIVE, IS_K, HAS_PROJECTIONS, HAS_ETA, HAS_LARGE_ELIM = 8, 16, 32, 64, 128
SAFE_REGULAR = (1 << 8) | 2


def require(test, message):
    if not test:
        raise ValueError(message)


def align8(n):
    return (n + 7) & ~7


def fnv1a64(data):
    h = 0xcbf29ce484222325
    for byte in data:
        h = ((h ^ byte) * 0x100000001b3) & 0xffffffffffffffff
    return h


class KexpBuilder:
    """Packed tables in wire order. Parsed tables are views into the input."""

    def __init__(self, policy=STD, parent=None):
        self.policy, self.parent = policy, parent
        self.pool = bytearray()
        self.aux = bytearray()
        self.names = bytearray(NAME.size)    # anonymous
        self.levels = bytearray(LEVEL.size)  # zero
        self.exprs = bytearray()
        self.decls = bytearray()
        self._names = {"": 0}

    def counts(self):
        return (len(self.names) // NAME.size, len(self.levels) // LEVEL.size,
                len(self.exprs) // EXPR.size, len(self.decls) // DECL.size,
                len(self.pool), len(self.aux) // WORD.size)

    def encode(self):
        payload = b"".join((self.pool, bytes(-len(self.pool) % 8),
                            self.aux, bytes(-len(self.aux) % 8),
                            self.names, self.levels, self.exprs, self.decls))
        return HEADER.pack(MAGIC, VERSION, self.policy, int(self.parent is not None),
                           *self.counts(), fnv1a64(payload), self.parent or 0, len(payload)) + payload

    @classmethod
    def parse(cls, data):
        require(len(data) >= HEADER.size, "short header")
        magic, version, policy, flags, nn, nl, ne, nd, nb, na, digest, parent, size = HEADER.unpack_from(data)
        require(magic == MAGIC, "bad magic")
        require(version == VERSION, "bad version")
        require(policy <= CONSTRUCTIVE and flags <= 1 and (flags or not parent), "bad flags")
        aux = HEADER.size + align8(nb)
        names = aux + align8(4 * na)
        levels = names + nn * NAME.size
        exprs = levels + nl * LEVEL.size
        decls = exprs + ne * EXPR.size
        require(nn and nl and decls + nd * DECL.size == len(data) == HEADER.size + size,
                "bad section sizes")
        v = memoryview(data)
        require(not any(v[HEADER.size + nb:aux]) and not any(v[aux + 4*na:names]), "bad padding")
        require(fnv1a64(v[HEADER.size:]) == digest, "bad sliceHash")
        t = cls(policy, parent if flags else None)
        t.pool, t.aux = v[HEADER.size:HEADER.size + nb], v[aux:aux + 4*na]
        t.names, t.levels = v[names:levels], v[levels:exprs]
        t.exprs, t.decls = v[exprs:decls], v[decls:]
        require(not any(t.names[:16]) and not any(t.levels[:16]), "missing anonymous/zero")
        return t

    def name(self, text):
        if text not in self._names:
            prefix, _, part = text.rpartition(".")
            parent = self.name(prefix)
            raw = part.encode()
            self._names[text] = len(self.names) // NAME.size
            self.names += NAME.pack(1, parent, len(self.pool), len(raw))
            self.pool += raw
        return self._names[text]

    def words(self, values):
        off = len(self.aux) // WORD.size
        for x in values:
            self.aux += WORD.pack(x)
        return off

    def level(self, tag, a, b=0):
        self.levels += LEVEL.pack(tag, a, b, 0)
        return len(self.levels) // LEVEL.size - 1

    def expr(self, tag, a, b=0, c=0, d=0, e=0):
        self.exprs += EXPR.pack(tag, a, b, c, d, e)
        return len(self.exprs) // EXPR.size - 1

    def const(self, name, *levels):
        return self.expr(CONST, self.name(name), self.words(levels), len(levels))

    def app(self, fn, *args):
        for arg in args:
            fn = self.expr(APP, fn, arg)
        return fn

    def pi(self, name, domain, body, implicit=False):
        return self.expr(FORALL, self.name(name), int(implicit), domain, body)

    def decl(self, kind, name, ty, value=0, params=(), meta=0, height=0):
        if kind == DEFN:
            meta, height = SAFE_REGULAR, 1
        self.decls += DECL.pack(kind, self.name(name), self.words(params), len(params),
                                ty, value, meta, height)

    def induct(self, name, ty, ctors, nparams=0, params=(), flags=HAS_LARGE_ELIM):
        start = self.words(x for ctor, typ in ctors for x in (self.name(ctor), typ))
        types = self.words((self.name(name), ty, start, len(ctors), flags))
        self.decl(INDUCT, name, nparams, types, params, height=1)


def equality(b, extra_ctor=False):
    u = b.name("u")
    level = b.level(PARAM, u)
    sort, prop = b.expr(SORT, level), b.expr(SORT, 0)
    x, y = b.expr(BVAR, 0), b.expr(BVAR, 1)
    relation = b.pi("a", x, b.pi("a", y, prop))
    eq = b.pi("α", sort, relation, implicit=True)
    refl = b.app(b.const("Eq", level), y, x, x)
    ctor = b.pi("α", sort, b.pi("a", x, refl), implicit=True)
    ctors = [("Eq.refl", ctor)]
    if extra_ctor:
        ctors.append(("Eq.other", ctor))
    flags = 0 if extra_ctor else (IS_K | HAS_LARGE_ELIM)
    b.induct("Eq", eq, ctors, nparams=2, params=(u,), flags=flags)


def propext(spoof=None):
    b = KexpBuilder(STRICT_PROP)
    equality(b, extra_ctor=spoof == "Eq")
    prop = b.expr(SORT, 0)
    x, y, z, w = (b.expr(BVAR, i) for i in range(4))
    iff = b.const("Iff")
    ty = b.pi("a", prop, b.pi("b", prop, prop))
    # Under a b mp, b → a becomes (#1 → #3). Change it to b → b.
    mp = b.pi("_", y, y)
    mpr = b.pi("_", y, z if spoof == "Iff" else w)
    intro = b.pi("mp", mp, b.pi("mpr", mpr, b.app(iff, w, z)))
    intro = b.pi("a", prop, b.pi("b", prop, intro, True), True)
    b.induct("Iff", ty, [("Iff.intro", intro)], nparams=2,
             flags=HAS_PROJECTIONS | HAS_ETA | HAS_LARGE_ELIM)
    result = b.app(b.const("Eq", b.level(SUCC, 0)), prop, z, y)
    proof = b.pi("_", b.app(iff, y, x), result)
    b.decl(AX, "propext", b.pi("a", prop, b.pi("b", prop, proof, True), True))
    return b


def quotient(with_eq=True, sound=False):
    b = KexpBuilder()
    if with_eq:
        equality(b)
    u = b.name("u")
    level = b.level(PARAM, u)
    max1u = b.level(MAX, b.level(SUCC, 0), level)
    sort, sort_max, prop = b.expr(SORT, level), b.expr(SORT, max1u), b.expr(SORT, 0)
    x, y, z, w, v = (b.expr(BVAR, i) for i in range(5))
    relation = b.pi("a", x, b.pi("a", y, prop))
    ty = b.pi("α", sort, b.pi("r", relation, sort_max), implicit=True)
    b.decl(QUOT, "Quot", ty, params=(u,))
    if sound:
        # Under α r a b h, the two sides are Quot.mk α r a and Quot.mk α r b.
        q = b.app(b.const("Quot", level), v, w)
        mk = b.app(b.const("Quot.mk", level), v, w)
        eq = b.app(b.const("Eq", max1u), q, b.app(mk, z), b.app(mk, y))
        proof = b.pi("h", b.app(z, y, x), eq)
        args = b.pi("a", y, b.pi("b", z, proof, True), True)
        ty = b.pi("α", sort, b.pi("r", relation, args, True), True)
        b.decl(AX, "Quot.sound", ty, params=(u,))
    return b


def choice():
    b = KexpBuilder()
    u = b.name("u")
    level = b.level(PARAM, u)
    sort, prop = b.expr(SORT, level), b.expr(SORT, 0)
    x, y = b.expr(BVAR, 0), b.expr(BVAR, 1)
    ne = b.const("Nonempty", level)
    intro = b.pi("α", sort, b.pi("a", x, b.app(ne, y)), True)
    b.induct("Nonempty", b.pi("α", sort, prop), [("Nonempty.intro", intro)], 1, (u,),
             flags=IS_IMPREDICATIVE)
    ty = b.pi("α", sort, b.pi("_", b.app(ne, x), y), True)
    b.decl(AX, "Classical.choice", ty, params=(u,))
    return b


def with_policy(data, policy):
    return data[:8] + WORD.pack(policy) + data[12:]


def flipped(data, offset):
    out = bytearray(data)
    out[offset] ^= 1
    return bytes(out)


def fixtures():
    positive, negative = {}, {}
    b = KexpBuilder()
    prop, x = b.expr(SORT, 0), b.expr(BVAR, 0)
    ty = b.pi("P", prop, prop)
    body = b.expr(LAM, b.name("P"), 0, prop, x)
    b.decl(DEFN, "id_prop", ty, body)
    good = positive["id_prop"] = b.encode()
    b.policy = NO_AXIOMS
    positive["id_prop_none"] = b.encode()
    b.policy = CONSTRUCTIVE + 1
    negative["bad_policy"] = b.encode()
    negative["bad_magic"] = flipped(good, 0)
    negative["bad_hash"] = flipped(good, HEADER.size)
    negative["truncated"] = good[:-8]

    b = KexpBuilder()
    prop = b.expr(SORT, 0)
    b.decl(DEFN, "B", prop, b.const("A"))
    b.decl(DEFN, "A", prop, b.pi("P", prop, b.expr(BVAR, 0)))
    negative["forward_ref_cycle"] = b.encode()

    b = KexpBuilder()
    b.decl(DEFN, "loop", b.expr(SORT, 0), b.const("loop"))
    negative["self_cycle"] = b.encode()

    b = KexpBuilder()
    u = b.level(PARAM, b.name("u"))
    b.decl(DEFN, "bad", b.expr(SORT, b.level(SUCC, u)), b.expr(SORT, u))
    negative["bad_level_param"] = b.encode()

    for name, tag in (("has_mvar", MVAR), ("has_fvar", FVAR), ("loose_bvar", BVAR)):
        b = KexpBuilder()
        b.decl(DEFN, "bad", b.expr(SORT, 0), b.expr(tag, 0 if tag == BVAR else b.name("x")))
        negative[name] = b.encode()

    b = KexpBuilder()
    prop, x = b.expr(SORT, 0), b.expr(BVAR, 0)
    b.decl(THM, "bad", b.pi("P", prop, x), b.expr(LAM, b.name("P"), 0, prop, x))
    negative["ill_typed_defeq"] = b.encode()

    b = KexpBuilder()
    prop = b.expr(SORT, 0)
    b.decl(THM, "non_prop", prop, b.pi("P", prop, b.expr(BVAR, 0)))
    negative["non_prop_thm"] = b.encode()

    b = KexpBuilder()
    ty0 = b.expr(SORT, b.level(SUCC, 0))
    x, y = b.expr(BVAR, 0), b.expr(BVAR, 1)
    fam = b.const("Fam")
    b.induct("Fam", b.pi("A", ty0, b.pi("a", x, ty0)),
             [("Fam.mk", b.pi("A", ty0, b.pi("a", x, b.app(fam, y, x))))], nparams=1)
    t = b.const("T")
    b.induct("T", ty0, [
        ("T.leaf", t),
        ("T.node", b.pi("t", t, b.pi("f", b.app(fam, t, x), t))),
    ])
    negative["nested_index_type_param"] = b.encode()

    b = KexpBuilder()
    bad = b.const("Bad")
    domain = b.pi("x", bad, b.expr(SORT, 0))
    b.induct("Bad", b.expr(SORT, b.level(SUCC, 0)), [("Bad.mk", b.pi("f", domain, bad))])
    negative["non_positive_inductive"] = b.encode()
    negative["bogus_quot_no_eq"] = quotient(False).encode()

    b = KexpBuilder(STRICT_PROP)
    b.decl(AX, "myAx", b.expr(SORT, 0))
    negative["unauthorized_axiom_propext"] = b.encode()
    b.policy = CONSTRUCTIVE
    negative["unauthorized_axiom_constructive"] = b.encode()
    b.policy = ALLOW_ALL
    control = b.encode()

    positive["strict_propext"] = propext().encode()
    positive["constructive_quot_sound"] = with_policy(quotient(sound=True).encode(), CONSTRUCTIVE)
    positive["std_choice"] = choice().encode()
    positive["quot_valid"] = quotient().encode()
    negative["unauthorized_propext_none"] = with_policy(positive["strict_propext"], NO_AXIOMS)
    negative["unauthorized_choice_constructive"] = with_policy(positive["std_choice"], CONSTRUCTIVE)
    negative["unauthorized_sound_propext"] = with_policy(positive["constructive_quot_sound"], STRICT_PROP)

    for name in ("propext", "Quot.sound", "Classical.choice"):
        b = KexpBuilder()
        b.decl(AX, name, b.expr(SORT, 0))
        negative["spoof_" + name] = b.encode()
    for name in ("Eq", "Iff"):
        negative["spoof_" + name] = with_policy(propext(name).encode(), STD)
    for name in ("ByteArray.getAsNat", "ByteArray.getAsNat!"):
        # A safe definition passes the ordinary declaration checks even under 'none'.
        b = KexpBuilder()
        prop = b.expr(SORT, 0)
        b.decl(DEFN, name, prop, b.pi("P", prop, b.expr(BVAR, 0)))
        negative["spoof_" + name] = b.encode()

    for spoof in (False, True):
        b = KexpBuilder()
        nat = b.const("Nat")
        domain = b.expr(SORT, 0) if spoof else nat
        b.induct("Nat", b.expr(SORT, b.level(SUCC, 0)),
                 [("Nat.zero", nat), ("Nat.succ", b.pi("n", domain, nat))])
        if spoof:
            negative["spoof_Nat"] = b.encode()
        else:
            positive["nat_induct"] = b.encode()

    for label, data in list(negative.items()):
        if label.startswith("spoof_"):
            positive["allow_" + label] = with_policy(data, ALLOW_ALL)
            for policy in (STRICT_PROP, CONSTRUCTIVE, NO_AXIOMS):
                negative[f"{label}_policy{policy}"] = with_policy(data, policy)
    return positive, negative, control


def signatures(t, prelude=False):
    """Decode the little fixture language independently of the builder.

    Erase binder names and refer to universes by parameter position so that
    synthetic declarations can be compared with the export modulo renaming.
    """
    def name(i):
        if not i:
            return ""
        tag, parent, off, size = NAME.unpack_from(t.names, i * NAME.size)
        require(tag == 1 and parent < i and off + size <= len(t.pool), "bad name")
        return (name(parent) + "." if parent else "") + bytes(t.pool[off:off+size]).decode()

    def words(off, count):
        require((off + count) * 4 <= len(t.aux), "bad aux slice")
        return struct.unpack_from(f"<{count}I", t.aux, off * 4)

    def level(i):
        tag, a, b, reserved = LEVEL.unpack_from(t.levels, i * LEVEL.size)
        require(reserved == 0, "bad level reserved")
        if not i:
            require(b == 0, "bad level operands")
            return "0"
        if tag == SUCC and a < i:
            require(b == 0, "bad level operands")
            return "s" + level(a)
        if tag == MAX and a < i and b < i:
            return f"m({level(a)},{level(b)})"
        require(tag == PARAM and b == 0, "unexpected level")
        return f"u{params.index(a)}" if a in params else "?" + name(a)

    def expr(i, limit=None):
        require(limit is None or i < limit, "forward expression reference")
        tag, a, b, c, d, e = EXPR.unpack_from(t.exprs, i * EXPR.size)
        require(e == 0, "bad expression padding")
        if tag in (LAM, FORALL):
            require(a < len(t.names) // NAME.size and b <= 1, "bad binder")
            op = "lam" if tag == LAM else "pi"
            return f"({op}{'*' if b else ''} {expr(c, i)} {expr(d, i)})"
        require(not d, "bad operand")
        if tag == CONST:
            return name(a) + "".join("." + level(j) for j in words(b, c))
        require(not c, "bad operand")
        if tag == APP:
            return f"({expr(a, i)} {expr(b, i)})"
        require(not b, "bad operand")
        if tag == SORT:
            return "S" + level(a)
        if tag == BVAR:
            return f"#{a}"
        require(tag in (FVAR, MVAR), "unexpected expression")
        return ("free " if tag == FVAR else "meta ") + name(a)

    result = []
    for k, n, off, count, ty, value, meta, height in DECL.iter_unpack(t.decls):
        if prelude:
            tag, parent, _, _ = NAME.unpack_from(t.names, n * NAME.size)
            if tag != 1 or parent or name(n) not in ("Nat", "Eq", "Quot"):
                continue
        params = words(off, count)
        decl = (k, name(n), count)
        if k == INDUCT:
            require(height == 1 and not meta, "expected one safe inductive")
            primary, typ, start, num, _flags = words(value, 5)
            require(primary == n, "bad primary type")
            ctors = tuple((name(c), expr(e)) for c, e in
                          (words(start + 2*j, 2) for j in range(num)))
            decl += (ty, expr(typ), ctors)
        else:
            require((meta, height) == ((SAFE_REGULAR, 1) if k == DEFN else (0, 0)), "bad metadata")
            decl += (expr(ty),)
            if k in (DEFN, THM):
                decl += (expr(value),)
            else:
                require(not value, "unexpected value")
        result.append(decl)
    return result


def check_fixtures(positive, negative, control):
    expected = {
        "id_prop": [(DEFN, "id_prop", 0, "(pi S0 S0)", "(lam S0 #0)")],
        "nat_induct": [(INDUCT, "Nat", 0, 0, "Ss0",
                        (("Nat.zero", "Nat"), ("Nat.succ", "(pi Nat Nat)")))],
        "quot_valid": [
            (INDUCT, "Eq", 1, 2, "(pi* Su0 (pi #0 (pi #1 S0)))",
             (("Eq.refl", "(pi* Su0 (pi #0 (((Eq.u0 #1) #0) #0)))"),)),
            (QUOT, "Quot", 1, "(pi* Su0 (pi (pi #0 (pi #1 S0)) Sm(s0,u0)))")],
        "forward_ref_cycle": [(DEFN, "B", 0, "S0", "A"), (DEFN, "A", 0, "S0", "(pi S0 #0)")],
        "self_cycle": [(DEFN, "loop", 0, "S0", "loop")],
        "bad_level_param": [(DEFN, "bad", 0, "Ss?u", "S?u")],
        "has_mvar": [(DEFN, "bad", 0, "S0", "meta x")],
        "has_fvar": [(DEFN, "bad", 0, "S0", "free x")],
        "loose_bvar": [(DEFN, "bad", 0, "S0", "#0")],
        "ill_typed_defeq": [(THM, "bad", 0, "(pi S0 #0)", "(lam S0 #0)")],
        "non_prop_thm": [(THM, "non_prop", 0, "S0", "(pi S0 #0)")],
        "nested_index_type_param": [
            (INDUCT, "Fam", 0, 1, "(pi Ss0 (pi #0 Ss0))",
             (("Fam.mk", "(pi Ss0 (pi #0 ((Fam #1) #0)))"),)),
            (INDUCT, "T", 0, 0, "Ss0",
             (("T.leaf", "T"), ("T.node", "(pi T (pi ((Fam T) #0) T))"))),
        ],
        "non_positive_inductive": [(INDUCT, "Bad", 0, 0, "Ss0",
                                    (("Bad.mk", "(pi (pi Bad S0) Bad)"),))],
        "unauthorized_axiom_propext": [(AX, "myAx", 0, "S0")],
        "std_choice": [
            (INDUCT, "Nonempty", 1, 1, "(pi Su0 S0)",
             (("Nonempty.intro", "(pi* Su0 (pi #0 (Nonempty.u0 #1)))"),)),
            (AX, "Classical.choice", 1, "(pi* Su0 (pi (Nonempty.u0 #0) #1))")],
    }
    eq = expected["quot_valid"][0]
    intro = "(pi* S0 (pi* S0 (pi (pi #1 #1) (pi (pi #1 #3) ((Iff #3) #2)))))"
    iff = (INDUCT, "Iff", 0, 2, "(pi S0 (pi S0 S0))", (("Iff.intro", intro),))
    ext = (AX, "propext", 0, "(pi* S0 (pi* S0 (pi ((Iff #1) #0) (((Eq.s0 S0) #2) #1))))")
    expected["strict_propext"] = [eq, iff, ext]
    expected["constructive_quot_sound"] = expected["quot_valid"] + [
        (AX, "Quot.sound", 1, "(pi* Su0 (pi* (pi #0 (pi #1 S0)) (pi* #1 (pi* #2 (pi ((#2 #1) #0) "
         "(((Eq.m(s0,u0) ((Quot.u0 #4) #3)) (((Quot.mk.u0 #4) #3) #2)) (((Quot.mk.u0 #4) #3) #1)))))))")]
    expected["id_prop_none"] = expected["id_prop"]
    expected["unauthorized_propext_none"] = expected["strict_propext"]
    expected["unauthorized_choice_constructive"] = expected["std_choice"]
    expected["unauthorized_sound_propext"] = expected["constructive_quot_sound"]
    expected["unauthorized_axiom_constructive"] = expected["unauthorized_axiom_propext"]
    expected["bogus_quot_no_eq"] = expected["quot_valid"][1:]
    policies = {
        "id_prop_none": NO_AXIOMS,
        "strict_propext": STRICT_PROP,
        "unauthorized_axiom_propext": STRICT_PROP,
        "unauthorized_propext_none": NO_AXIOMS,
        "constructive_quot_sound": CONSTRUCTIVE,
        "unauthorized_sound_propext": STRICT_PROP,
        "unauthorized_choice_constructive": CONSTRUCTIVE,
        "unauthorized_axiom_constructive": CONSTRUCTIVE,
    }
    spoofs = {
        "Eq": [eq[:-1] + (eq[-1] + (("Eq.other", eq[-1][0][1]),),), iff, ext],
        "Iff": [eq, iff[:-1] + ((("Iff.intro", intro.replace("#1 #3", "#1 #2")),),), ext],
        "Nat": [(INDUCT, "Nat", 0, 0, "Ss0", (("Nat.zero", "Nat"), ("Nat.succ", "(pi S0 Nat)")))],
    }
    for name in ("propext", "Quot.sound", "Classical.choice"):
        spoofs[name] = [(AX, name, 0, "S0")]
    for name in ("ByteArray.getAsNat", "ByteArray.getAsNat!"):
        spoofs[name] = [(DEFN, name, 0, "S0", "(pi S0 #0)")]
    for name, signature in spoofs.items():
        key = "spoof_" + name
        expected[key] = expected["allow_" + key] = signature
        policies["allow_" + key] = ALLOW_ALL
        require(positive["allow_" + key] == with_policy(negative[key], ALLOW_ALL), key)
        for policy in (STRICT_PROP, CONSTRUCTIVE, NO_AXIOMS):
            label = f"{key}_policy{policy}"
            expected[label], policies[label] = signature, policy
            require(negative[label] == with_policy(negative[key], policy), label)
    errors = {"bad_magic": "bad magic", "bad_hash": "bad sliceHash", "truncated": "bad section sizes",
              "bad_policy": "bad flags"}
    require(set(positive) == {"id_prop", "id_prop_none", "nat_induct", "quot_valid",
                              "strict_propext", "constructive_quot_sound", "std_choice"} |
            {"allow_spoof_" + name for name in spoofs} and
            set(negative) == (expected.keys() | errors.keys()) - positive.keys(), "incomplete fixture suite")
    for label, data in {**positive, **negative}.items():
        try:
            t = KexpBuilder.parse(data)
        except ValueError as exc:
            require(errors.get(label) == str(exc), f"{label}: {exc}")
            continue
        require(label not in errors, f"{label}: accepted malformed file")
        require(t.encode() == data and signatures(t) == expected[label], f"{label}: wrong structure")
        require(t.policy == policies.get(label, STD), f"{label}: wrong policy")
    strict = negative["unauthorized_axiom_propext"]
    require(KexpBuilder.parse(control).policy == ALLOW_ALL and
            control == strict[:8] + WORD.pack(ALLOW_ALL) + strict[12:], "bad allow-all control")
    print(f"PASS  KEXP structure and mutations ({len(positive)} positive, {len(negative)} negative, "
          "1 allow-all control)", flush=True)
    return expected["nat_induct"] + expected["quot_valid"]


def module_policy(module):
    if module.partition(".")[0] == "LambekZip":
        return CONSTRUCTIVE, "constructive"
    return STD, "std"


def check_module_cli(module, kernel_bin, threads, runs):
    policy, flag = module_policy(module)
    env = os.environ.copy()
    toolchain = ROOT / "lean-toolchain"
    if toolchain.is_file():
        env.setdefault("ELAN_TOOLCHAIN", toolchain.read_text().strip())
    env["LEAN_PATH"] = subprocess.check_output([*LAKE, "env", "printenv", "LEAN_PATH"],
                                                cwd=ROOT, text=True).strip()
    rows = []
    for n in threads:
        times, peaks = [], []
        nd = None
        for j in range(1 + runs):
            with tempfile.TemporaryFile() as out:
                t0 = time.monotonic_ns()
                with subprocess.Popen([kernel_bin, "--threads", str(n), "--policy", flag,
                                       "--bench", module], cwd=ROOT, env=env,
                                      stdin=subprocess.DEVNULL, stdout=out) as p:
                    _, status, usage = os.wait4(p.pid, 0)
                    rc = os.waitstatus_to_exitcode(status)
                wall = time.monotonic_ns() - t0
                out.seek(0)
                data = out.read()
                require(rc == 0, f"{kernel_bin} {module} {n}t failed: exit {rc}")
                require(re.fullmatch(rb"[0-9]{1,20}\n[0-9]{1,20}\n", data),
                        f"{module} {n}t unexpected output: {data[:80]!r}")
                elapsed, checked = map(int, data.splitlines())
                require(elapsed > 0 and checked > 0, f"{module} {n}t bad stats: {data!r}")
                if nd is None:
                    nd = checked
                else:
                    require(checked == nd, f"{module} decl count changed: {checked} vs {nd}")
                if j:
                    times.append(elapsed)
                    peaks.append(usage.ru_maxrss)
        seconds = statistics.median(times) / 1e9
        rows.append(dict(arch="x86-64", checker="kernel", module=module, threads=n,
                         checked_decls=nd, elapsed_nanos=times,
                         check_seconds=seconds, decls_per_sec=nd / seconds,
                         peak_rss_kib=max(peaks)))
        print(f"x86-64 kernel {module} {n}t  {seconds:.6f} s  "
              f"{nd/seconds:.0f} decls/s  {max(peaks)} KiB", flush=True)
    return dict(module=module, policy=policy, decls=nd), rows


# Like bench_zip.py, use a small static Linux parent so wait4 measures each
# fresh checker, without Python's RSS or Orchard transport time. Each batch
# record is [size, count, payload, count × 16-byte prefixes]. A zero prefix
# means raw stdin. Both launch paths redirect a regular batch file so sendfile
# can copy each payload once into an unlinked file with room for its prefix.
BATCH = struct.Struct("<II")
FRAME = struct.Struct("<iIQQ")
RAW = bytes(16)
LAUNCHER = r"""
typedef long word;
typedef unsigned int u32;
#ifdef __aarch64__
enum { READ=63, WRITE=64, CLOSE=57, SEEK=62, COPY=71, MEMFD=279, DUP=24,
       OPENAT=56, UNLINKAT=35,
       CLONE=220, EXEC=221, WAIT4=260, EXIT=93, TIMER=103, LIMIT=261, CLOCK=113 };
__asm__(".global _start\n_start: mov x0, sp\nb run");
static word call(word id, word a, word b, word c, word d) {
    register word x0 asm("x0")=a, x1 asm("x1")=b, x2 asm("x2")=c,
                  x3 asm("x3")=d, x8 asm("x8")=id;
    asm volatile("svc 0" : "+r"(x0) : "r"(x1),"r"(x2),"r"(x3),"r"(x8) : "memory","cc");
    return x0;
}
#else
enum { READ=0, WRITE=1, CLOSE=3, SEEK=8, COPY=40, MEMFD=319, DUP=292,
       OPENAT=257, UNLINKAT=263,
       CLONE=56, EXEC=59, WAIT4=61, EXIT=60, TIMER=38, LIMIT=302, CLOCK=228 };
__asm__(".global _start\n_start: mov %rsp,%rdi\ncall run");
static word call(word id, word a, word b, word c, word d) {
    register word r10 asm("r10")=d;
    asm volatile("syscall" : "+a"(id) : "D"(a),"S"(b),"d"(c),"r"(r10)
                 : "rcx","r11","memory","cc");
    return id;
}
#endif
__attribute__((noreturn)) static void quit(int status) {
    call(EXIT,status,0,0,0);
    __builtin_unreachable();
}
static word checked(word n) {
    if (n < 0) quit(120);
    return n;
}
static void copy(int dst, int src, word count) {
    while (count) {
        word n = checked(call(COPY,dst,src,0,count));
        if (!n) quit(121);
        count -= n;
    }
}
static word now(void) {
    word ts[2];
    checked(call(CLOCK,1,(word)ts,0,0));
    return ts[0]*1000000000 + ts[1];
}
void run(word *stack) {
    // launch TIMEOUT EXE [ARG...]
    if (stack[0] < 3) quit(122);
    word alarm[]={0,0,0,0};
    for (const char *s=(const char *)stack[2]; *s; ++s) {
        if (*s < '0' || *s > '9') quit(122);
        alarm[2] = alarm[2]*10 + (*s - '0');
        if (alarm[2] > 0xffffffff) quit(122);
    }
    if (!alarm[2]) quit(122);
    for (;;) {
        u32 header[2];
        word got = checked(call(READ,0,(word)header,8,0));
        if (!got) quit(0);
        if (got != 8) quit(123);
        enum { AT_FDCWD=-100, O_RDWR=2, O_CREAT=0100, O_EXCL=0200, O_CLOEXEC=02000000 };
        static const char path[]=".kexp_in";
        word in = checked(call(OPENAT,AT_FDCWD,(word)path,O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC,0600));
        checked(call(UNLINKAT,AT_FDCWD,(word)path,0,0));
        checked(call(SEEK,in,16,0,0));
        copy(in,0,header[0]);
        for (u32 i=0; i<header[1]; ++i) {
            u32 prefix[4];
            if (call(READ,0,(word)prefix,16,0) != 16) quit(123);
            checked(call(SEEK,in,0,0,0));
            if (prefix[0]) {
                if (call(WRITE,in,(word)prefix,16,0) != 16) quit(124);
            }
            checked(call(SEEK,in,prefix[0] ? 0 : 16,0,0));
            word out = checked(call(MEMFD,(word)"output",1,0,0));
            word start = now();
            word pid = checked(call(CLONE,17,0,0,0));
            if (!pid) {
                static const word maxfile[]={2<<20,2<<20}, nocore[]={0,0};
                checked(call(LIMIT,0,4,(word)nocore,0));
                checked(call(LIMIT,0,1,(word)maxfile,0));
                checked(call(TIMER,0,(word)alarm,0,0));
                checked(call(DUP,in,0,0,0));
                checked(call(DUP,out,1,0,0));
                call(EXEC,stack[3],(word)(stack+3),(word)(stack+stack[0]+2),0);
                quit(126);
            }
            struct { int status; u32 size; word rss, nanos; } reply;
            word usage[18];
            checked(call(WAIT4,pid,(word)&reply.status,0,(word)usage));
            reply.nanos = now() - start;
            reply.rss = usage[4];
            reply.size = checked(call(SEEK,out,0,2,0));
            checked(call(SEEK,out,0,0,0));
            if (call(WRITE,1,(word)&reply,sizeof reply,0) != sizeof reply) quit(124);
            copy(1,out,reply.size);
            checked(call(CLOSE,out,0,0,0));
            if (reply.status & 127) quit(0);
        }
        checked(call(CLOSE,in,0,0,0));
    }
}
"""


def build_launcher(work, arch):
    exe = work / f"launch-{arch}"
    obj = exe.with_suffix(".o")
    ld, flags, link = "ld", ["-mcx16"], ["-m", "elf_x86_64"]
    if arch == "aarch64":
        ld = shutil.which("ld.lld")
        if not ld:
            prefix = subprocess.check_output(["env", "LEAN_NUM_THREADS=1", "lean", "--print-prefix"], cwd=ROOT, text=True)
            ld = Path(prefix.strip()) / "bin/ld.lld"
        flags = ["-march=armv8-a", "-mno-outline-atomics"]
        link = ["-m", "aarch64linux", "-z", "max-page-size=0x10000", "-z", "common-page-size=0x10000"]
    subprocess.run(["clang", f"--target={arch}-unknown-linux-gnu", *flags, "-O3",
                    "-ffreestanding", "-fno-stack-protector", "-x", "c", "-c", "-", "-o", obj],
                   input=LAUNCHER.encode(), check=True)
    subprocess.run([ld, "--static", "-nostdlib", *link, obj, "-o", exe], check=True)
    if arch == "aarch64":
        elf = exe.read_bytes()
        offset, = struct.unpack_from("<Q", elf, 32)
        stride, count = struct.unpack_from("<HH", elf, 54)
        headers = [struct.unpack_from("<IIQQQQQQ", elf, offset + i*stride) for i in range(count)]
        loads = [h for h in headers if h[0] == 1]
        require(elf[18:20] == b"\xb7\0" and loads and
                all(h[7] == 65536 and (h[2] - h[3]) % 65536 == 0 for h in loads),
                "AArch64 launcher needs 64 KiB-aligned load segments")
    return exe


def outer_timeout(seconds):
    return max(1800, seconds * 20)


def orchard(timeout, *args):
    for attempt in range(3):
        p = subprocess.run(["orchard", *args], capture_output=True, timeout=outer_timeout(timeout))
        if p.returncode == 0:
            return p.stdout
        if p.returncode not in (14, 255) or attempt == 2:
            raise ValueError(f"orchard {args} exit {p.returncode}: {p.stderr[-1000:]!r}")
        time.sleep(0.3 * (attempt + 1))


def local(launcher, batch, *cmd, timeout, env=None):
    with batch.open("rb") as f:
        return subprocess.check_output([launcher, str(timeout), *cmd], cwd=launcher.parent,
                                       env=env, stdin=f, timeout=outer_timeout(timeout))


@contextmanager
def targets(work, args):
    host = build_launcher(work, "x86_64")
    binaries = {"kernel": args.kernel_bin, "leanc": args.leanc_bin}
    arm = {"kernel": args.kernel_aarch64_bin, "leanc": args.leanc_aarch64_bin}
    directory = str(args.remote_dir / work.name)
    if not args.remote_dir.is_absolute():
        directory = f"./{directory}"

    def remote(*cmd):
        return orchard(args.timeout, "exec", "--", *cmd)

    def push(src, name):
        orchard(args.timeout, "push", src, f"{directory}/{name}")

    def run(batch):
        for name, exe in binaries.items():
            if exe:
                yield "x86-64", name, local(host, batch, exe.resolve(), timeout=args.timeout)
        if args.hw:
            push(batch, "batch")
            for name, exe in arm.items():
                if exe:
                    yield "Apple A10 ARM64", name, remote(
                        "sh", "-c", f"cd {shlex.quote(directory)} && chmod +x launch {name} "
                        f"&& exec ./launch {args.timeout} ./{name} <batch")

    if not args.hw:
        yield host, run
        return
    launcher = build_launcher(work, "aarch64")
    require(remote("uname", "-m").strip() == b"aarch64", "expected AArch64 Orchard target")
    remote("mkdir", "-p", "-m", "700", directory)
    try:
        push(launcher, "launch")
        for name, exe in arm.items():
            if exe:
                push(exe.resolve(), name)
        yield host, run
    finally:
        remote("rm", "-rf", directory)


def replies(blob, labels):
    pos = 0
    for label in labels:
        require(pos + FRAME.size <= len(blob), f"{label}: missing result")
        status, size, rss, nanos = FRAME.unpack_from(blob, pos)
        pos += FRAME.size
        require(pos + size <= len(blob), f"{label}: short stdout")
        output = blob[pos:pos + size]
        pos += size
        code = os.waitstatus_to_exitcode(status)
        require(code >= 0, f"{label}: signal {-code} (14 means timeout)")
        require(code not in (120, 126, 127), f"{label}: launcher or exec failure {code}")
        yield code, output, rss, nanos
    require(pos == len(blob), "unexpected trailing result data")


def conformance(batch, run, threads, positive, negative, control):
    cases = {**positive, **negative, "axiom_allow_all": control}
    # Exercise declIdx and policy gates on the parallel path as well.
    prefixes = {"raw": RAW, f"{threads}t": ENVELOPE.pack(b"LKRN", 0, threads.bit_length() - 1, 1)}
    with batch.open("wb") as f:
        for data in cases.values():
            f.write(BATCH.pack(len(data), len(prefixes)))
            f.write(data)
            f.writelines(prefixes.values())
    results = []
    for arch, name, blob in run(batch):
        label = f"{arch} {name}"
        keys = [(key, mode) for key in cases for mode in prefixes]
        frames = replies(blob, [f"{label} {key}/{mode}" for key, mode in keys])
        exits = {key: {} for key in cases}
        failed = []
        for (key, mode), (code, _, _, _) in zip(keys, frames, strict=True):
            exits[key][mode] = code
            if code != int(key in negative):
                failed.append(f"{key}/{mode}")
        require(not failed, f"{label} unexpected verdicts: {', '.join(failed)}")
        print(f"PASS  {label} raw and {threads}t accepted {len(positive)}/{len(positive)} positive "
              f"and allow-all control, rejected {len(negative)}/{len(negative)} negative", flush=True)
        results.append(dict(arch=arch, checker=name, exits=exits))
    return results


def benchmark(batch, run, path, info, args):
    module, nd = info["module"], info["decls"]
    # One untimed raw check, then a warmup and independent processes per width.
    requests = [RAW]
    for n in args.threads:
        requests += [ENVELOPE.pack(b"LKRN", 1, n.bit_length() - 1, args.iters)] * (1 + args.runs)
    with batch.open("wb") as f, path.open("rb") as src:
        f.write(BATCH.pack(info["bytes"], len(requests)))
        shutil.copyfileobj(src, f)
        f.writelines(requests)

    rows = []
    for arch, name, blob in run(batch):
        label = f"{arch} {name} {module}"
        labels = [label] + [f"{label} {n}t" for n in args.threads for _ in range(1 + args.runs)]
        samples = list(replies(blob, labels))
        require(samples[0][0] == 0, f"{label}: raw check failed, exit {samples[0][0]}")
        for i, n in enumerate(args.threads):
            start = 1 + i * (1 + args.runs)
            times, peaks, walls = [], [], []
            for j, (code, output, rss, wall) in enumerate(samples[start:start + 1 + args.runs]):
                where = f"{label} {n}t"
                require(code == 0, f"{where}: benchmark exit {code}")
                require(re.fullmatch(rb"[0-9]{1,20}\n[0-9]{1,20}\n", output),
                        f"{where}: expected two decimal lines, got {output[:80]!r}")
                elapsed, checked = map(int, output.splitlines())
                require(0 < elapsed < 2**64 and checked == nd,
                        f"{where}: got {elapsed} ns and {checked} decls, expected {nd} decls")
                if j:
                    times.append(elapsed)
                    peaks.append(rss)
                    walls.append(wall)
            seconds = statistics.median(times) / (args.iters * 1e9)
            rows.append(dict(arch=arch, checker=name, module=module, threads=n,
                             checked_decls=nd, elapsed_nanos=times, process_nanos=walls,
                             check_seconds=seconds, decls_per_sec=nd/seconds, peak_rss_kib=max(peaks)))
    by_key = {(r["arch"], r["checker"], r["threads"]): r["check_seconds"] for r in rows}
    for r in rows:
        arch, name, n = r["arch"], r["checker"], r["threads"]
        if (arch, name, 1) in by_key:
            r["speedup"] = by_key[arch, name, 1] / r["check_seconds"]
        if name == "kernel" and (arch, "leanc", n) in by_key:
            r["vs_leanc"] = by_key[arch, "leanc", n] / r["check_seconds"]
        ratios = " ".join(f"{key}={r[key]:.2f}x" for key in ("speedup", "vs_leanc") if key in r)
        print(f"{arch} {name} {module} {n}t  {r['check_seconds']:.6f} s  "
              f"{r['decls_per_sec']:.0f} decls/s  {r['peak_rss_kib']} KiB  {ratios}", flush=True)
    return rows


def replay(host, batch, module, args):
    # The .olean replay includes imports and has no KEXP declaration count.
    runs = args.runs
    env = os.environ.copy()
    toolchain = ROOT / "lean-toolchain"
    if toolchain.is_file():
        env.setdefault("ELAN_TOOLCHAIN", toolchain.read_text().strip())
    env["LEAN_PATH"] = subprocess.check_output([*LAKE, "env", "printenv", "LEAN_PATH"],
                                                cwd=ROOT, text=True).strip()
    batch.write_bytes(BATCH.pack(0, runs + 1) + RAW * (runs + 1))
    blob = local(host, batch, args.lean4checker_bin.absolute(), "--fresh", module,
                 timeout=args.timeout, env=env)
    samples = list(replies(blob, [f"lean4checker {module}"] * (runs + 1)))
    require(all(code == 0 for code, *_ in samples), f"lean4checker rejected {module}")
    times = [wall for _, _, _, wall in samples[1:]]
    peak = max(rss for _, _, rss, _ in samples[1:])
    seconds = statistics.median(times) / 1e9
    print(f"x86-64 lean4checker {module} .olean replay  {seconds:.6f} s  {peak} KiB", flush=True)
    return dict(module=module, process_nanos=times, process_seconds=seconds, peak_rss_kib=peak)


def options():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true", help="validate fixtures and exports without a kernel")
    mode.add_argument("--kernel-bin", type=Path, help="host x86-64 lambek-kernel")
    p.add_argument("--quick", action="store_true", help="only export Init.Prelude in self-test")
    p.add_argument("--leanc-bin", type=Path, help="host Lean C/RC build of the checker")
    p.add_argument("--lean4checker-bin", type=Path, help="optional .olean checker supporting --fresh MODULE")
    p.add_argument("--hw", action="store_true", help="also run on Apple A10 via Orchard")
    p.add_argument("--remote-dir", type=Path, default=Path("/var/tmp"),
                   help="parent directory for --hw batches (default /var/tmp)")
    p.add_argument("--timeout", type=int, default=300, help="seconds per checker process (default 300)")
    p.add_argument("--kernel-aarch64-bin", type=Path, help="AArch64 kernel ELF for --hw")
    p.add_argument("--leanc-aarch64-bin", type=Path, help="optional AArch64 Lean C/RC ELF")
    p.add_argument("--threads", default="1,2,4,8")
    p.add_argument("--modules", help="comma-separated modules to export, e.g. Init,Std")
    p.add_argument("--runs", type=int, default=3, help="measured processes per thread count (default 3)")
    p.add_argument("--iters", type=int, default=1, help="checks per measured process (default 1)")
    p.add_argument("--json", type=Path, help="save verdicts, export metadata and raw timings")
    args = p.parse_args()
    if not 1 <= args.timeout < 2**32:
        p.error("--timeout expects a positive UInt32 number of seconds")
    if args.modules is None:
        args.modules = "Init.Prelude,LambekCheck" if args.self_test else "Init.Prelude,Init,LambekCheck"
    args.modules = args.modules.split(",")
    if len(set(args.modules)) != len(args.modules) or not all(
            re.fullmatch(r"[\w']+(?:\.[\w']+)*", m) for m in args.modules):
        p.error("expected comma-separated module names")
    widths = args.threads.split(",")
    if len(set(widths)) != len(widths) or not set(widths) <= {"1", "2", "4", "8"}:
        p.error("--threads expects a comma-separated subset of 1,2,4,8")
    args.threads = list(map(int, widths))
    if args.runs < 1 or not 1 <= args.iters < 2**32:
        p.error("expected positive --runs and positive UInt32 --iters")
    if args.self_test:
        if args.hw or args.leanc_bin or args.lean4checker_bin or args.kernel_aarch64_bin or args.leanc_aarch64_bin:
            p.error("benchmark binaries and --hw require --kernel-bin")
        if args.quick:
            args.modules = ["Init.Prelude"]
        return args
    if args.quick:
        p.error("--quick requires --self-test")
    if args.hw and not args.kernel_aarch64_bin:
        p.error("--hw requires --kernel-aarch64-bin")
    if not args.hw and (args.kernel_aarch64_bin or args.leanc_aarch64_bin):
        p.error("AArch64 binaries require --hw")
    if args.hw and not shutil.which("orchard"):
        p.error("orchard unavailable")
    if not args.lean4checker_bin and (checker := shutil.which("lean4checker")):
        args.lean4checker_bin = Path(checker)
    for path in (args.kernel_bin, args.leanc_bin, args.lean4checker_bin):
        if path and not (path.is_file() and os.access(path, os.X_OK)):
            p.error(f"cannot execute {path}")
    for path in (args.kernel_aarch64_bin, args.leanc_aarch64_bin):
        if path and not path.is_file():
            p.error(f"missing executable {path}")
    return args


def main():
    args = options()
    cases = fixtures()
    reference = check_fixtures(*cases)
    report = dict(exports=[], positive=list(cases[0]), negative=list(cases[1]))
    with tempfile.TemporaryDirectory(prefix="lambek_kernel_") as tmp:
        work = Path(tmp)
        batch = work / "batch"
        if not args.self_test:
            if "LambekCheck" in args.modules and not (ROOT / ".lake/build/lib/lean/LambekCheck.olean").exists():
                subprocess.run([*LAKE, "build", "LambekCheck"], cwd=ROOT, check=True)
            with targets(work, args) as (host, run):
                report.update(runs=args.runs, iters=args.iters, benchmarks=[], replay=[],
                              conformance=conformance(batch, run, max(args.threads), *cases))
                for module in args.modules:
                    info, rows = check_module_cli(module, args.kernel_bin, args.threads, args.runs)
                    report["exports"].append(info)
                    report["benchmarks"].extend(rows)
                    if args.lean4checker_bin:
                        report["replay"].append(replay(host, batch, module, args))
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print("PASS  " + ("self-test" if args.self_test else "kernel conformance and benchmarks"))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, struct.error, subprocess.SubprocessError) as exc:
        sys.exit(f"FAIL  {exc}")
