#!/usr/bin/env python3
"""G-L3. Exercise the built frontend and both frozen kernels without Lean or Lake."""

from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
LANG = BIN / "lambek_lang"
BASE = ROOT / "build/mf-init-base.kexp"
FOREST = ROOT / "examples/forest_chase/forest_chase.lbk"
BSEARCH = ROOT / "examples/bsearch/bsearch.lbk"
ARRAY_OPS = ROOT / "examples/array_ops/array_ops.lbk"
POLICIES = {"none": 3, "propext": 1, "constructive": 4, "std": 0}

RUNTIME = """fn size(p: Slice@c[U32], n: U64) -> U64  # m: Memory@c[Unique; U32]
{
    return n
}
pub fn main() -> U64 {
    x := 20 + 22
    return x
}
"""
CONTRACT = """    ## requires value(m).len == n.toNat
    ## ensures result.toNat == old(value(m)).len
    ## ensures value(m) == old(value(m))
"""
AUTO = """## theorem halve(i: Nat, n: Nat)
##     requires i < n
##     ensures i / 2 < n
## {
##     show i / 2 < n by auto
## }
"""
PURE = """## inductive Color {
##     Red,
##     Blue(Nat)
## }
## def first[T](xs: Sequence[T]): Option[T] :=
##     xs.get?(0)
## def countdown(n: Nat, a: Nat): Nat :=
##     match n { case 0 => a case succ(k) => countdown(k, a + 1) }
## def sum_nat(xs: Sequence[Nat]): Nat :=
##     match xs {
##         case nil => 0
##         case cons(h, t) => h + sum_nat(t)
##     }
## def Uniform(): LargeProposition :=
##     forall (P: Proposition) P -> P
## theorem identity()
##     ensures Uniform()
## {
##     assume Q: Proposition
##     assume h: Q
##     show Q by h
## }
## theorem sum_nil()
##     ensures sum_nat(nil) == 0
## {
##     show sum_nat(nil) == 0 by reflexivity
## }
## theorem color(x: Color)
##     ensures x == x
## {
##     match x {
##         case Red => show Red == Red by reflexivity
##         case Blue(i) => show Blue(i) == Blue(i) by reflexivity
##     }
## }
## theorem chainTest(a: Nat, b: Nat, c: Nat)
##     requires ab: a == b
##     requires cb: c == b
##     ensures a == c
## {
##     have bc: b == c by symmetry(cb)
##     chain { a == b by ab; == c by bc }
## }
## theorem seqInd[T](xs: Sequence[T], y: Nat)
##     ensures y == y
## {
##     induction xs generalizing y {
##         case nil => show y == y by reflexivity
##         case cons(a, tl, ih) => show y == y by ih(y)
##     }
## }
## theorem cases(n: Nat)
##     ensures n <= n
## {
##     if h: n == 0 { show n <= n by auto } else { show n <= n by auto }
## }
## theorem wrap32()
##     ensures U32(4294967295) + 1 == U32(0)
## {
##     show U32(4294967295) + 1 == U32(0) by decide
## }
## theorem wrap64()
##     ensures U64(18446744073709551615) + 1 == U64(0)
## {
##     show U64(18446744073709551615) + 1 == U64(0) by decide
## }
""" + AUTO + RUNTIME.replace("{\n    return n", CONTRACT + "{\n    return n")

QUOT = """## quotient Bag[T] := Sequence[T] by Permutation[T] {
##     reflexive perm_refl
##     symmetric perm_symm
##     transitive perm_trans
## }
## def bag_len[T](b: Bag[T]): Nat :=
##     Quotient.lift((xs) => xs.len, length_respects, b)
## theorem bag_comm[T](xs: Sequence[T], ys: Sequence[T])
##     ensures Bag.mk(append(xs, ys)) == [append(ys, xs)]
## {
##     show Bag.mk(append(xs, ys)) == [append(ys, xs)] by Quotient.sound(perm_append_comm(xs, ys))
## }
"""

SUBOBJECT = """## def Positive(n: Nat): Proposition := n > 0
## theorem pos_inhabited ensures exists (n: Nat) Positive(n) {
##     show exists (n: Nat) Positive(n) by auto
## }
## subobject Pos: Type := Nat where (n) => n > 0 { witness pos_inhabited }
## subobject Even: Type := Nat where (n) => n % 2 == 0
## def one: Pos := Pos.mk(1, decide)
## def two: Even := Even.mk(2, auto)
## def ident[T: Inhabited](a: T): T := a
## def back(s: Pos): Pos := ident(s)
## theorem beta ensures one.val == 1 { show one.val == 1 by reflexivity }
## theorem proj(s: Pos) ensures Positive(s.val) {
##     have h: Positive(s.val) by s.prop
##     show Positive(s.val) by h
## }
## theorem positive_at(n: Nat) requires h: n > 0 ensures Positive(n) {
##     show Positive(n) by h
## }
## theorem with_premise(n: Nat) requires h: n > 0 ensures n > 0 {
##     show Positive(n) by Pos.mk(n, positive_at(n, h)).prop
## }
## theorem seeded(s: Pos) ensures s.val > 0 { show s.val > 0 by auto }
## theorem mono(a: Pos, b: Pos) requires h: a.val == b.val ensures a == b {
##     show a == b by extensionality
## }
## theorem from_hyp(a: Nat) requires h: a > 0 ensures a == a {
##     have b: Pos.mk(a, h).val == a by reflexivity
##     show a == a by b
## }
## theorem three_positive ensures 3 > 0 { show 3 > 0 by decide }
## def three: Pos := Pos.mk(3, three_positive())
## theorem lower(n: Nat) ensures 0 <= n { show 0 <= n by auto }
## subobject NN: Type := Nat where (n) => 0 <= n
## def wrap(n: Nat): NN := NN.mk(n, Nat.zero_le(n))
## def wrap_lemma(n: Nat): NN := NN.mk(n, lower(n))
## subobject Single[T: Type]: Type := T where (x) => x == x
## theorem same[T](x: T) ensures x == x { show x == x by reflexivity }
## def singleton[T](x: T): Single[T] := Single.mk(x, same(x))
## def HProp: LargeType := WorldPerm -> Proposition
## def persistent(p: HProp): LargeProposition := forall (w: WorldPerm) p(w) -> p(w)
## subobject Pers: LargeType := HProp where persistent
## theorem pers_prop(s: Pers) ensures persistent(s.val) { show persistent(s.val) by s.prop }
## theorem pers_auto(s: Pers) ensures persistent(s.val) { show persistent(s.val) by auto }
## theorem pers_mono(a: Pers, b: Pers) requires h: a.val == b.val ensures a == b {
##     show a == b by extensionality(h)
## }
## theorem pers_inhabited ensures exists (p: HProp) persistent(p) {
##     show exists (p: HProp) persistent(p) by Exists.intro((w) => true, auto)
## }
## subobject PersistentHProp: LargeType := HProp where persistent { witness pers_inhabited }
## subobject Big[T]: LargeType := T where (x) => forall (P: Proposition) P -> P
## theorem big_ok(s: Big[Nat]) ensures forall (P: Proposition) P -> P {
##     show forall (P: Proposition) P -> P by s.prop
## }
"""

PROP = """## theorem propEq(P: Proposition, Q: Proposition)
##     requires h: P <-> Q
##     ensures P == Q
## {
##     show P == Q by extensionality(h)
## }
"""
FUN = """## theorem funEq(f: Nat -> Nat, g: Nat -> Nat)
##     requires h: forall (i: Nat) f(i) == g(i)
##     ensures f == g
## {
##     show f == g by extensionality(h)
## }
"""
LEAN = """## theorem bounded(xs: Sequence[U32], n: Nat)
##     requires xs.len < n
##     ensures xs.len <= n
## {
##     extern lean "Bounds.bounded"
## }
"""
HOL = """## theorem same[T: Inhabited](x: T)
##     ensures x == x
## {
##     extern isabelle "Order.same"
## }
"""


def source(work, name, body, pkg="Sample"):
    path = work / (name + ".lbk")
    path.write_text(f"package {pkg}\n\n{body}\n")
    return path


def run(*cmd, reject=None):
    """Require a normal exit. A crash or an unrelated parse error never counts."""
    proc = subprocess.run(cmd, capture_output=True, timeout=30)
    err = proc.stderr.decode(errors="replace")
    if proc.returncode != (0 if reject is None else 1) or (reject and reject not in err):
        raise AssertionError(f"CIRCUIT_BREAKER: {cmd} expected {reject!r}, "
                             f"exit {proc.returncode}, stderr {err!r}")
    return proc.stdout


def require(ok, label):
    if not ok:
        raise AssertionError("CIRCUIT_BREAKER: " + label)


def erasure(work):
    plain = source(work, "plain", RUNTIME)
    ghost = source(work, "ghost", PURE)
    for path in (FOREST, BSEARCH, ARRAY_OPS, ROOT / "examples/hello/hello.lbk", plain, ghost):
        require(run(LANG, path, "--check-erasure") == b"PASS\n", str(path))
        yield f"erasure {path.name}"
    named = run(LANG, FOREST, "--emit", "lirt")
    require(b"&forest_chase.chase_root" in named, "missing debug names in LIRT")
    require(named == run(LANG, FOREST, "--entry", "main", "--emit", "lirt"), "default entry drift")
    yield "forest_chase named LIRT matches explicit --entry main"
    lirb = work / "forest.lirb"
    canon = work / "forest.canon.lirt"
    run(LANG, FOREST, "--emit", "lirb", "-o", lirb)
    run(BIN / "lambek", "convert", lirb, "-o", canon)
    require(canon.read_bytes() == FOREST.with_name("lbk_forest.lirt").read_bytes(), "forest canonical IR drift")
    yield "forest_chase canonical LIRT matches golden fixture"
    refs = {f: run(LANG, plain, "--emit", f) for f in ("lirt", "lirb")}
    for path in (plain, ghost):
        for mode, suffix in (("original", ""), ("expand", ".lbkc"), ("clean", ".lbk")):
            formatted = path
            if suffix:
                formatted = work / (path.stem + "-" + mode + suffix)
                run(LANG, path, "--check-spec", "--fmt", mode, "-o", formatted)
                if path == ghost:
                    text = formatted.read_text()
                    require(all(s in text for s in ("## inductive Color", "## theorem seqInd", "old(")),
                            f"{mode} dropped ghost declarations")
            for fmt, expected in refs.items():
                actual = run(LANG, formatted, "--check-spec", "--check-erasure", "--emit", fmt)
                require(expected and actual == expected, f"{formatted} changed {fmt}")
                yield f"{path.stem} {mode} {fmt}"
    plan = work / "sites.plan"
    args = ("--entry", "bench_main", "--opt", "--emit", "lirb")
    run(LANG, FOREST, *args, "--emit-plan", plan, "-o", work / "bench.lirb")
    require(plan.read_text().strip() and (work / "bench.lirb").read_bytes() == run(LANG, FOREST, *args),
            "entry, opt, plan and file output")
    yield "entry, opt, plan and binary file output"
    shadow = source(work, "shadow", """## def x(): U64 := 0
fn main() -> U64 {
    x := 1
    return x
}""")
    require(run(LANG, shadow, "--check-spec", "--emit", "lirb"), "shadowed ghost")
    yield "runtime binder shadows ghost name"
    help_text = run(LANG, "--help").decode()
    for flag in ("--entry", "--emit", "-o", "--emit-plan", "--fmt", "--check-erasure", "--opt",
                 "--check-spec", "--emit-kexp", "--base-kexp", "--import-kexp", "--emit-vc"):
        require(flag in help_text, f"help missing {flag}")
    yield "help lists legacy, spec, and import-kexp flags"


def header(data, policy):
    magic, version, flags, parent, names, levels, exprs, decls, pool, aux, digest, phash, size = (
        struct.unpack_from("<4s9I3Q", data))
    require((magic, version, flags, parent, phash) == (b"KEXP", 1, POLICIES[policy], 0, 0),
            f"wrong KEXP header for {policy}")
    sections = ((pool + 7) & ~7) + ((aux * 4 + 7) & ~7) + 16*(names + levels) + 24*exprs + 32*decls
    require(size == len(data) - 64 == sections and min(names, levels, exprs, decls, digest) > 0,
            "empty or inconsistent KEXP")
    return decls


def certificates(work):
    ordered = ("none", "propext", "constructive")
    for name, body, policy in [("pure", PURE, "none"), ("subobject", SUBOBJECT, "none"), ("prop", PROP, "propext"),
                               ("fun", FUN, "constructive"), ("quot", QUOT, "constructive"),
                               ("prop_auto", PROP + AUTO, "propext"),
                               ("fun_auto", AUTO + FUN, "constructive")]:
        path = source(work, name, body)
        summary = run(LANG, path, "--check-spec")
        require(summary == f"PASS (policy={policy}, pending=0)\n".encode(), repr(summary))
        yield False, f"{name} exact summary {policy}"
        cert = work / f"{name}.kexp"
        opts = ["--check-spec"] if name == "pure" else []
        run(LANG, path, *opts, "--base-kexp", BASE, "--emit-kexp", cert)
        data = cert.read_bytes()
        count = header(data, policy)
        require(count > struct.unpack_from("<I", BASE.read_bytes(), 28)[0], "missing emitted declarations")
        yield False, f"{name} standalone header"
        if name == "pure":
            delta = work / "delta.kexp"
            run(LANG, path, "--emit-kexp", delta)
            raw = delta.read_bytes()
            require(header(raw, "none") < count, "expected a delta")
            h = 0xcbf29ce484222325
            for b in raw[64:]:
                h = ((h ^ b) * 0x100000001b3) & 0xffffffffffffffff
            require(h == struct.unpack_from("<Q", raw, 40)[0], "delta payload digest")
            yield False, "nonempty KEXP v1 delta and digest"
        for backend in ("native", "llvm"):
            kernel = BIN / ("lambek-kernel-olean-" + backend)
            run(kernel, "--kexp", cert, "--policy", policy)
            yield False, f"{backend} {name} policy {policy}"
            for lower in ordered:
                if lower == policy:
                    break
                code = POLICIES[lower]
                run(kernel, "--kexp", cert, "--policy", lower, reject="")
                yield True, f"{backend} {name} policy {lower}"
                # Only policyFlags changes. The digest covers bytes 64 onward.
                forged = work / "forged.kexp"
                forged.write_bytes(data[:8] + struct.pack("<I", code) + data[12:])
                run(kernel, "--kexp", forged, "--policy", lower, reject="")
                yield True, f"{backend} {name} forged {lower}"

    # Verify --import-kexp closing an external Lean proof in both frozen kernels.
    imp_src = source(work, "imp_provider", "## theorem ext_id(n: Nat) ensures n == n { show n == n by reflexivity }")
    imp_delta = work / "imp_provider.kexp"
    run(LANG, imp_src, "--emit-kexp", imp_delta)
    ext_src = source(work, "imp_consumer",
                     '## theorem closed_by_import(n: Nat) ensures n == n { extern lean "PSTT.Sample.ext_id" }')
    closed_kexp = work / "imp_closed.kexp"
    run(LANG, ext_src, "--base-kexp", BASE, "--import-kexp", imp_delta, "--emit-kexp", closed_kexp)
    for backend in ("native", "llvm"):
        run(BIN / ("lambek-kernel-olean-" + backend), "--kexp", closed_kexp, "--policy", "std")
        yield False, f"{backend} import-kexp closed extern lean proof"


def obligations(work):
    path = source(work, "external", LEAN + HOL, "_Logic.Bounds")
    require(run(LANG, path, "--check-spec") == b"PASS (policy=std, pending=2)\n", "pending count")
    yield False, "two pending external proofs"
    vc = work / "nested" / "vc"
    run(LANG, path, "--check-spec", "--emit-vc", vc)
    stem = "Pkg_Logic_Bounds_VC"
    require({p.name for p in vc.iterdir()} == {stem + ".lean", stem + ".thy"}, "wrong VC names")
    lean = (vc / (stem + ".lean")).read_text()
    hol = (vc / (stem + ".thy")).read_text()
    require(f"namespace {stem}\n" in lean and f"end {stem}\n" in lean and
            f"-- theorem Bounds.bounded : {stem}.bounded_stmt" in lean and
            "def bounded_stmt : Prop :=\n  (∀ (_b0 : (List UInt32)), (∀ (_b1 : Nat), "
            "(((List.length _b0) < _b1) → ((List.length _b0) <= _b1))))" in lean and
            "prove_bounded : bounded_stmt" in lean and "sorry" not in lean, lean)
    yield False, "typed Lean statement and obligation"
    require(hol.startswith(f"theory {stem}\n  imports Main\nbegin\n") and hol.endswith("end\n") and
            """lemma "Order_same": "(ALL b0::'tT. (b0 = b0))"\n  oops""" in hol, hol)
    yield False, "typed polymorphic Isabelle statement"
    for label, src, files in [("lean", LEAN, {"Sample_VC.lean"}), ("hol", HOL, {"Sample_VC.thy"}),
                              ("closed", AUTO, set())]:
        single = source(work, label, src)
        dest = work / label
        run(LANG, single, "--emit-vc", dest)
        require({p.name for p in dest.iterdir()} == files, f"unexpected stubs for {label}")
        yield False, f"{label} selective VC generation"
    for label in ("lean", "hol", "external"):
        for mode, args in [("delta", []), ("standalone", ["--base-kexp", BASE])]:
            target = work / "pending.kexp"
            run(LANG, work / (label + ".lbk"), "--emit-kexp", target, *args,
                reject="unresolved proof obligations")
            require(not target.exists(), "wrote pending proof")
            yield True, f"pending {label} {mode}"


def contract(rail, clause, body="return"):
    return f"fn f() # {rail}\n    ## {clause}\n{{\n    {body}\n}}"


def rejection_cases():
    sort_error = "type or proposition size mismatch"
    auto_error = "auto could not derive the goal"
    mem = "m: Memory@c[Unique; U32]"
    post = "ensures value(m).len == 0"
    pos = "## subobject Pos: Type := Nat where (n) => n > 0\n"
    yield "old proof", "## proof p() { ensures true; show true by decide }", "unknown ghost declaration"
    yield "old alias", "## alias X := Nat", "unknown ghost declaration"
    yield "old lambda", "## def x: Nat -> Nat := fn(n) => n", "reserved for runtime"
    yield "old continue", "fn f() { for x := 0 { continue(x) } }", "expected continue"
    yield "old contract", "fn f() {\n ## ensures true\n return\n}", "contracts must precede"
    yield "small base", "## subobject Bad: Type := Proposition where (p) => p", "small subobject"
    yield "small predicate", "## subobject Bad: Type := Nat where (n) => forall (P: Proposition) P", "small subobject"
    yield "not a predicate", "## subobject Bad: LargeType := Nat where (n) => n", sort_error
    yield "wrong arity", "## subobject Bad: Type := Nat where (n, k) => n > k", "unary predicate"
    yield "unknown predicate", "## subobject Bad: Type := Nat where missing", "unary predicate"
    yield "false mk", pos + "## def bad: Pos := Pos.mk(0, auto)", "true closed"
    yield "distinct subobjects", """## subobject First[T]: Type := T where (x) => x == x
## subobject Other[T]: Type := T where (x) => x == x
## def read[T](s: First[T]): T := s.val
## def bad(s: Other[Nat]): Nat := read(s)
""", "expected First, got Other"
    yield "unknown hyp", pos + "## def bad: Pos := Pos.mk(1, h)", "unknown hypothesis"
    yield "unrelated lemma", pos + "## def bad: Pos := Pos.mk(1, Nat.zero_le(1))", "definitional equality"
    yield "invalid val", pos + "## def bad(n: Nat): Nat := n.val", "expected a subobject"
    yield "wrong prop", pos + "## theorem bad(s: Pos) ensures s.val == 0 { show s.val == 0 by s.prop }", "definitional equality"
    yield "invalid ext", pos + "## theorem bad(a: Pos, b: Pos) ensures a == b { show a == b by extensionality }", auto_error
    yield "missing witness", pos.strip() + " { witness missing }", "unknown witness theorem"
    yield "wrong witness", "## theorem w ensures true { show true by decide }\n" + pos.strip() + " { witness w }", "definitional equality"
    yield "uninhabited", pos + "## def f[T: Inhabited](a: T): T := a\n## def g(a: Pos): Pos := f(a)", "missing nonempty witness"
    yield "large in list", pos.replace(": Type", ": LargeType") + "## def Bad: Type := Sequence[Pos]", "non-Type argument"
    yield "large prop arrow", "## def Bad: LargeType := Nat -> LargeProposition", "only a definition result"
    yield "large prop parameter", "## def bad(p: LargeProposition): Proposition := p", "only a definition result"
    for args in ["j := j, i := i", "i := i", "i := i, k := j"]:
        yield "wrong continue " + args, f"fn f() {{ for i := 0, j := 1 {{ continue({args}) }} }}", "match loop header"
    yield "forall Prop", "## def bad(): Proposition := forall (P: Proposition) P", sort_error
    yield "exists Prop", "## def bad(): Proposition := exists (P: Proposition) P", sort_error
    for sort in ("LargeType", "Proposition"):
        yield f"parameter over {sort}", f"## def bad[T: {sort}](x: T): Proposition := true", "only Type parameters"
    for container in ("Option", "Sequence"):
        yield f"{container}[Proposition]", f"## def Bad: Type := {container}[Proposition]", "non-Type argument"
    yield "small type HProp", "## def HProp: Type := WorldPerm -> Proposition", "large type"
    yield "LargeProposition as Proposition", """## def Large(): LargeProposition := forall (P: Proposition) P
## def small(p: Proposition): Proposition := p
## def bad(): Proposition := small(Large())""", sort_error
    yield "non-decreasing recursion", """## def bad_rec(n: Nat): Nat :=
##     match n { case 0 => 0 case succ(k) => bad_rec(n) }""", "structurally decrease"
    yield "LEM", "## theorem bad(P: Proposition) ensures P || !P { show P || !P by auto }", auto_error
    yield "AC", """## theorem choose[T](R: Nat -> T -> Proposition)
##     requires h: forall (i: Nat) exists (x: T) R(i)(x)
##     ensures exists (f: Nat -> T) forall (i: Nat) R(i)(f(i))
## {
##     show exists (f: Nat -> T) forall (i: Nat) R(i)(f(i)) by auto
## }""", auto_error
    yield "Uninit", contract(mem.replace("Unique", "Uninit"), "requires value(m).len == 0"), "value on Uninit"
    yield "consumed", contract(mem + " ->", post), "value on consumed capability"
    yield "moved", contract(mem + " -> out", post), "value on consumed capability"
    yield "freed", contract(mem, post, "free() # m\n    return"), "value on consumed capability"
    yield "shared atomic", contract("m: Atomic@c[1/2; U32]", "requires value(m) == 1"), "value on shared atomic"
    yield "old in precondition", contract(mem, "requires old(value(m)).len == 0"), "old outside"
    yield "result in precondition", "fn f() -> U64\n    ## requires result == 0\n{\n    return 0\n}", "result outside"
    yield "false postcondition", "fn bad_post(x: U64) -> U64\n    ## ensures result == x + 1\n{\n    return x\n}", "postcondition"
    yield "broken decreases", "fn bad_dec(n: U64) -> U64 {\n    for i := n { ## decreases i.toNat\n        if i == 0 { return 0 }\n        continue(i := i)\n    }\n}", "decreases"
    early = "## theorem early() ensures true { show true by later() }"
    yield "missing lemma", early, "unknown proof later"
    yield "forward lemma", early + "\n## theorem later() ensures true { show true by decide }", "unknown proof later"
    yield "unbound variable", "## def bad(): Proposition := z == 0", "unknown primitive z"
    yield "ghost function at runtime", """## def secret(): U64 := 7
fn main() -> U64 { return secret() + 1 }""", "ghost reference"
    yield "proof at runtime", """## theorem secret() ensures true { show true by decide }
fn main() -> U64 { return secret() }""", "ghost reference"
    yield "bare proof at runtime", """## theorem secret() ensures true { show true by decide }
fn main() -> U64 { return secret }""", "ghost reference"
    yield "false strict order", "## theorem bad(n: Nat) ensures n < n { show n < n by auto }", auto_error
    yield "shift breaks bound", AUTO.replace("i / 2", "(i << 1)"), auto_error
    yield "Isabelle without Inhabited", HOL.replace(": Inhabited", ""), "Isabelle requires Inhabited"


def runtime_cases(work):
    tool = BIN / "lambek"
    scalars = ROOT / "examples/scalars/scalars.lbk"
    expanded = work / "scalars.lbkc"
    run(LANG, scalars, "--fmt", "expand", "-o", expanded)
    require("smaller: Bool" in expanded.read_text(), "lost comparison type")
    for mode in ("--opt", "--no-opt"):
        ir = work / "scalars.lirt"
        opts = ["--opt"] if mode == "--opt" else []
        run(LANG, expanded, "--check-spec", "--emit", "lirt", "-o", ir, *opts)
        require(ir.read_text().count("to-word") >= 4, "missing sub-word widening")
        run(tool, "verify", ir)
        exe = work / "scalars"
        run(tool, "build", "--lbk", scalars, "--check-spec", mode, "-o", exe)
        run(exe)
        yield False, f"scalar lowering, verification and execution {mode}"

    for op, yes, no in [("<", "x < y", "y <= x"), ("<=", "x <= y", "y < x"),
                        (">", "y < x", "x <= y"), (">=", "y <= x", "x < y"),
                        ("==", "x == y", "x != y"), ("!=", "x != y", "x == y")]:
        body = f"""fn yes(x: U64, y: U64) -> U64
    ## requires {yes}
{{
    return 1
}}
fn no(x: U64, y: U64) -> U64
    ## requires {no}
{{
    return 0
}}
fn cmp(x: U64, y: U64) -> U64 {{
    b := x {op} y
    if b {{ return yes(x, y) }} else {{ return no(x, y) }}
}}"""
        run(LANG, source(work, "cmp", body), "--check-spec")
        yield False, f"value comparison {op} preserves both branches"

    ghosts = """## def Word: Type := U64
## inductive Color { Red, Blue(U64) }
## quotient Class := Nat by Eq { equivalence eq_is_equiv }
## def secret(): U64 := 42
## def holds(): Proposition := true
## theorem trivial() ensures true { show true by decide }
"""
    for decl in ["fn main(x: Word) -> U64 { return x }", "fn main() -> Color { return 0 }",
                 "fn main() -> U64 {\n x: Word := 1\n return x\n}",
                 "fn main(x: Slice@c[Color]) -> U64 { return 0 }"]:
        path = source(work, "type_leak", ghosts + decl)
        run(LANG, path, "--check-spec", reject="unknown runtime type")
        run(tool, "build", "--lbk", path, "-o", work / "bad", reject="unknown runtime type")
        yield True, "ghost type in " + decl.splitlines()[0]
    for expr in ["Red", "Blue(0)", "secret()", "holds()", "trivial()", "Word(3)", "Class(0)",
                 "Nat(0)", "Int(0)", "WorldPerm(0)", "PoolMap(0)", "Proposition(0)"]:
        path = source(work, "leak", ghosts + f"fn main() -> U64 {{ return {expr} }}")
        run(LANG, path, "--check-spec", reject="ghost reference")
        run(tool, "build", "--lbk", path, "--check-spec", "-o", work / "bad", reject="ghost reference")
        yield True, f"runtime leak {expr} in both CLIs"
    for label, body, error in [
        ("fallthrough", "fn f() { x := 0 }", "expected return"),
        ("missing else", "fn f(x: Bool) { if x { return } }", "expected return"),
        ("after return", "fn f() {\n return\n return\n}", "statement after terminator"),
        ("after loop", "fn f() {\n for x := 0 { return }\n return\n}", "statement after terminator"),
        ("after continue", "fn f() { for x := 0 {\n continue(x := x)\n return\n} }", "statement after terminator"),
        ("self call", "fn f() -> U64\n ## ensures false\n{\n return f()\n}", "runtime recursion"),
        ("cycle", "fn f() -> U64 { return g() }\nfn g() -> U64 { return f() }", "runtime recursion"),
        ("width", "fn f(x: U8) -> U8 { return x + 1 }", "like-width"),
        ("condition width", "fn f(x: U8) { if x == 0 { return } else { return } }", "like-width"),
        ("division", "fn f() -> U64 { return 3 / 2 }", "unsupported runtime operator"),
        ("remainder", "fn f() -> U64 { return 3 % 2 }", "unsupported runtime operator"),
        ("wrapped recursion", """## def f(n: Nat): Nat :=
##   1 + (match n { case 0 => 0 case succ(k) => f(k) })""", "structurally decrease"),
        ("nested descent", """## def f(n: Nat): Nat :=
##   match n { case 0 => 0 case succ(k) => match k { case 0 => 0 case succ(j) => f(j) } }""", "structurally decrease"),
    ]:
        run(LANG, source(work, "invalid", body), "--check-spec", reject=error)
        yield True, label


def invalid_flags(work):
    path = source(work, "flags", AUTO)
    original = path.read_bytes()
    base = work / "base.kexp"
    snapshot = BASE.read_bytes()
    base.write_bytes(snapshot)
    dest = work / "out.kexp"
    collision = "paths must be distinct"
    alias = work / "alias"
    alias.symlink_to(path)
    linked = work / "linked"
    original_base = work / "original.kexp"
    original_base.write_bytes(snapshot)
    linked.hardlink_to(original_base)
    for label, error, args in [
        ("base alone", "requires --emit-kexp", ["--base-kexp", base]),
        ("import alone", "requires --emit-kexp and --base-kexp", ["--import-kexp", base]),
        ("missing value", "missing value", ["--emit-kexp", "--check-spec"]),
        ("duplicate", "duplicate", ["--check-spec", "--check-spec"]),
        ("source overwrite", collision, ["--emit-kexp", path]),
        ("symlink overwrite", collision, ["--emit-kexp", alias]),
        ("hard link overwrite", "hard-linked output", ["--emit-kexp", linked, "--base-kexp", original_base]),
        ("base overwrite", collision, ["--emit-kexp", base, "--base-kexp", base]),
        ("malformed base", "invalid KEXP header", ["--base-kexp", source(work, "bad_base", AUTO), "--emit-kexp", dest]),
        ("output collision", collision, ["--emit-kexp", dest, "-o", str(work) + "/./out.kexp"]),
        ("plan collision", collision, ["--emit-kexp", dest, "--emit-plan", dest]),
        ("VC collision", collision, ["--emit-vc", work, "-o", work / "Sample_VC.lean",
                                     "--fmt", "clean"]),
    ]:
        src = source(work, "clash", LEAN) if label == "VC collision" else path
        run(LANG, src, *args, reject=error)
        require(path.read_bytes() == original and base.read_bytes() == snapshot and
                linked.read_bytes() == snapshot and not dest.exists() and
                not (work / "Sample_VC.lean").exists(), "output on rejection")
        yield label


def cases(work):
    for label in erasure(work):
        yield False, label
    yield from runtime_cases(work)
    yield from certificates(work)
    yield from obligations(work)
    for label, body, diagnostic in rejection_cases():
        run(LANG, source(work, "reject", body), "--check-spec", reject=diagnostic)
        yield True, label
    for label in invalid_flags(work):
        yield True, label


def main():
    counts = [0, 0]
    with tempfile.TemporaryDirectory(prefix="lambek-pstt-") as directory:
        for rejection, label in cases(Path(directory)):
            counts[rejection] += 1
            print("PASS", "reject" if rejection else "accept", label, flush=True)
    print(f"PASS G-L3: {counts[0]} positive, {counts[1]} negative, 0 failed")


if __name__ == "__main__":
    main()
