#!/usr/bin/env python3
"""Replay OpenTheory exports against the prebuilt native KEXP checker."""
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from test_kernel import (CONSTRUCTIVE, DECL, HEADER, NO_AXIOMS, STRICT_PROP,
                         THM, fnv1a64, require, with_policy)

ROOT = Path(__file__).resolve().parents[1]
KERNEL = ROOT / ".lake/build/bin/lambek-kernel-olean-native"
LAKE = ["flock", "/tmp/lambek-v2-lake.lock", "env", "LEAN_NUM_THREADS=1", "lake"]
BOOL = '"bool" typeOp nil opType'
IND = '"ind" typeOp nil opType'
A = '"A" varType'


def fn(a, b):
    return f'"->" typeOp {a} {b} nil cons cons opType'


def var(n, ty):
    return f'"{n}" {ty} var'


def const(n, ty):
    return f"{json.dumps(n)} const {ty} constTerm"


def app(f, *xs):
    return f + "".join(f" {x} appTerm" for x in xs)


def eq(t, a, b):
    return app(const("=", fn(t, fn(t, BOOL))), a, b)


def quantify(v, t, body, op="!"):
    return app(const("Data.Bool." + op, fn(fn(t, BOOL), BOOL)), f"{v} {body} absTerm")


def export(proof, goal, *hs):
    return f"{proof} {' '.join(hs)} nil{' cons' * len(hs)} {goal} thm"


def article(commands):
    return "# Generated OpenTheory article\n6\nversion\n" + "\n".join(commands.split()) + "\n"


def fixtures():
    p, q = (var(n, BOOL) + " varTerm" for n in ("p", "q"))
    pq = eq(BOOL, p, q)
    yield "identity", export(f"{p} assume", p, p)
    yield "modus", export(f"{pq} assume {p} assume eqMp", q, pq, p)

    x = var("x", A)
    ident = f"{x} {x} varTerm absTerm"
    id_ty = fn(A, A)
    yield "constant", export(f'"id" {ident} defineConst', eq(id_ty, const("id", id_ty), ident))
    yield "funext", export(f"{x} {x} varTerm refl absThm", eq(id_ty, ident, ident))

    a = var("a", BOOL)
    pred = f"{a} {eq(BOOL, a + ' varTerm', a + ' varTerm')} absTerm"
    witness = f"{app(pred, p)} betaConv sym {p} refl eqMp"
    intro = f'"Sub" "abs" "rep" nil {witness} defineTypeOp pop'
    sub = '"Sub" typeOp nil opType'
    v = var("v", sub)
    rep = app(const("rep", fn(sub, BOOL)), v + " varTerm")
    lhs = f"{v} {app(const('abs', fn(BOOL, sub)), rep)} absTerm"
    rhs = f"{v} {v} varTerm absTerm"
    yield "typedef", export(intro, eq(fn(sub, sub), lhs, rhs))

    neg = const("Data.Bool.~", fn(BOOL, BOOL))
    disj = const("Data.Bool.\\/", fn(BOOL, fn(BOOL, BOOL)))
    em = app(disj, p, app(neg, p))
    yield "em", export(f"nil {em} axiom", em)
    pred_ty = fn(A, BOOL)
    pred = var("P", pred_ty) + " varTerm"
    chosen = app(const("select", fn(pred_ty, A)), pred)
    premise, conclusion = app(pred, x + " varTerm"), app(pred, chosen)
    yield "choice", export(f"{premise} nil cons {conclusion} axiom", conclusion, premise)
    imp = const("Data.Bool.==>", fn(BOOL, fn(BOOL, BOOL)))
    choice = quantify(var("P", pred_ty), pred_ty, quantify(x, A, app(imp, premise, conclusion)))
    yield "choice_all", export(f"nil {choice} axiom", choice)
    f = var("f", id_ty)
    eta = eq(id_ty, f"{x} {f} varTerm {x} varTerm appTerm absTerm", f + " varTerm")
    ext = quantify(f, id_ty, eta)
    yield "eta", export(f"nil {ext} axiom", ext)
    endo = fn(IND, IND)
    g = var("g", endo)
    inj, onto = (app(const("Function." + k, fn(endo, BOOL)), g + " varTerm")
                 for k in ("injective", "surjective"))
    conj = const("Data.Bool./\\", fn(BOOL, fn(BOOL, BOOL)))
    inf = quantify(g, endo, app(conj, inj, app(neg, onto)), "?")
    yield "infinity", export(f"nil {inf} axiom", inf)

    # Isabelle/HOL-style congruence, m = n |- Suc m = Suc n.
    m, n = (var(k, IND) + " varTerm" for k in ("m", "n"))
    succ = const("Hol.succ", fn(IND, IND))
    mn = eq(IND, m, n)
    yield "suc", export(f"{succ} refl {mn} assume appThm",
                        eq(IND, app(succ, m), app(succ, n)), mn)


def compile_files(paths):
    commands = ["import LambekKexp.HolToKexp", "#eval do"]
    for path in paths:
        src, dst = map(lambda p: json.dumps(str(p)), (path, path.with_suffix(".kexp")))
        commands.append(f"  LambekKexp.compileOpenTheoryFile {src} {dst}")
    return subprocess.run([*LAKE, "env", "lean", "-M", "1800", "--stdin"], cwd=ROOT,
                          text=True, input="\n".join(commands) + "\n", capture_output=True, timeout=180)


def check(path, policy="std", expected=0):
    result = subprocess.run([KERNEL, "--kexp", path, "--policy", policy], cwd=ROOT, timeout=60)
    require(result.returncode == expected, f"{path.name} ({policy}) returned {result.returncode}")


def main():
    subprocess.run([*LAKE, "--wfail", "build", "LambekKexp.HolPrelude", "LambekKexp.HolToKexp"],
                   cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        paths = []
        for label, commands in fixtures():
            paths.append(root / f"{label}.art")
            paths[-1].write_text(article(commands), encoding="utf-8")
        result = compile_files(paths)
        require(result.returncode == 0, result.stdout + result.stderr)
        for path in paths:
            check(path.with_suffix(".kexp"))

        bad = root / "oracle.art"
        bad.write_text(article(f"nil {var('p', BOOL)} varTerm axiom"), encoding="utf-8")
        result = compile_files([bad])
        require(result.returncode != 0 and "unrecognized axiom" in result.stdout + result.stderr,
                "unknown import was not rejected by the VM")

        data = (root / "choice.kexp").read_bytes()
        for policy, code in [("none", NO_AXIOMS), ("propext", STRICT_PROP),
                             ("constructive", CONSTRUCTIVE)]:
            path = root / f"{policy}.kexp"
            path.write_bytes(with_policy(data, code))
            check(path, policy, 1)

        # Replace the exported proof by its type, preserving the file digest.
        bad = bytearray(data)
        decl = list(DECL.unpack_from(bad, len(bad) - DECL.size))
        require(decl[0] == THM and decl[4] != decl[5], "expected a final theorem")
        decl[5] = decl[4]
        DECL.pack_into(bad, len(bad) - DECL.size, *decl)
        struct.pack_into("<Q", bad, 40, fnv1a64(bad[HEADER.size:]))
        path = root / "corrupt.kexp"
        path.write_bytes(bad)
        check(path, expected=1)
    print(f"HOL KEXP: {len(paths)} articles and 5 negative controls passed")


if __name__ == "__main__":
    main()
