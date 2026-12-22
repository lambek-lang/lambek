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
POLICIES = {"none": 3, "propext": 1, "constructive": 4}

RUNTIME = """func size['c](p: Slice@c[U32], n: U64) -> U64 {  # m: Mem@c[Unique; U32]
    return n
}
pub func main() -> U64 {
    x := 20 + 22
    return x
}
"""
CONTRACT = """    spec {
        requires val(m).len == n.toNat
        ensures result.toNat == old(val(m)).len
        ensures val(m) == old(val(m))
    }
"""
AUTO = """proof halve(i,n: Nat) {
    requires i < n
    ensures i / 2 < n
    show i / 2 < n by auto
}
"""
PURE = """data enum Color {
    Red, Blue(Nat)
}
spec func first[T](xs: Seq[T]): Opt[T] := xs.get?(0)
spec large prop Uniform() := forall P: Prop, P -> P
proof identity() {
    ensures Uniform()
    assume Q: Prop
    assume h: Q
    show Q by h
}
proof color(x: Color) {
    ensures x == x
    match x {
        case Red => show Red == Red by refl
        case Blue(i) => show Blue(i) == Blue(i) by refl
    }
}
proof chain(a,b,c: Nat) {
    requires ab: a == b
    requires cb: c == b
    ensures a == c
    have bc: b == c by symm(cb)
    calc { a == b by ab; == c by bc }
}
proof seqInd[T](xs: Seq[T], y: Nat) {
    ensures y == y
    induction xs generalizing y {
        case nil => show y == y by refl
        case cons(a,tl,ih) => show y == y by ih(y)
    }
}
proof cases(n: Nat) {
    ensures n <= n
    if h: n == 0 { show n <= n by auto } else { show n <= n by auto }
}
proof wrap32() {
    ensures U32(4294967295) + 1 == U32(0)
    show U32(4294967295) + 1 == U32(0) by decide
}
proof wrap64() {
    ensures U64(18446744073709551615) + 1 == U64(0)
    show U64(18446744073709551615) + 1 == U64(0) by decide
}
""" + AUTO + RUNTIME.replace("    return n", CONTRACT + "    return n")

PROP = """proof propEq(P,Q: Prop) {
    requires h: P <-> Q
    ensures P == Q
    show P == Q by ext(h)
}
"""
FUN = """proof funEq(f,g: Nat -> Nat) {
    requires h: forall i: Nat, f(i) == g(i)
    ensures f == g
    show f == g by ext(h)
}
"""
LEAN = """proof bounded(xs: Seq[U32], n: Nat) {
    requires xs.len < n
    ensures xs.len <= n
    extern lean "Bounds.bounded"
}
"""
HOL = """proof same[T: Inhabited](x: T) {
    ensures x == x
    extern isabelle "Order.same"
}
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
    for path in (FOREST, plain, ghost):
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
                    require(all(s in text for s in ("data enum Color", "proof seqInd", "old(")),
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
    shadow = source(work, "shadow", """spec func x(): U64 := 0
func main() -> U64 {
    x := 1
    return x
}""")
    require(run(LANG, shadow, "--check-spec", "--emit", "lirb"), "shadowed ghost")
    yield "runtime binder shadows ghost name"
    help_text = run(LANG, "--help").decode()
    for flag in ("--entry", "--emit", "-o", "--emit-plan", "--fmt", "--check-erasure", "--opt",
                 "--check-spec", "--emit-kexp", "--base-kexp", "--emit-vc"):
        require(flag in help_text, f"help missing {flag}")
    yield "help lists legacy and spec flags"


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
    for name, body, policy in [("pure", PURE, "none"), ("prop", PROP, "propext"),
                               ("fun", FUN, "constructive"), ("prop_auto", PROP + AUTO, "propext"),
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
            for lower, code in POLICIES.items():
                if lower == policy:
                    break
                run(kernel, "--kexp", cert, "--policy", lower, reject="")
                yield True, f"{backend} {name} policy {lower}"
                # Only policyFlags changes. The digest covers bytes 64 onward.
                forged = work / "forged.kexp"
                forged.write_bytes(data[:8] + struct.pack("<I", code) + data[12:])
                run(kernel, "--kexp", forged, "--policy", lower, reject="")
                yield True, f"{backend} {name} forged {lower}"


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
    return f"func f() {{ # {rail}\n    spec {{ {clause} }}\n    {body}\n}}"


def rejection_cases():
    sort_error = "type or proposition size mismatch"
    auto_error = "auto could not derive the goal"
    mem = "m: Mem@c[Unique; U32]"
    post = "ensures val(m).len == 0"
    yield "forall Prop", "spec prop bad() := forall P: Prop, P", sort_error
    yield "exists Prop", "spec prop bad() := exists P: Prop, P", sort_error
    for sort in ("Col", "Prop"):
        yield f"parameter over {sort}", f"spec prop bad[T: {sort}](x:T) := true", "only Set parameters"
    for container in ("List", "Seq"):
        yield f"{container}[Prop]", f"spec type Bad := {container}[Prop]", "non-Set argument"
    yield "Prop_l as Prop", """spec large prop Large() := forall P: Prop, P
spec prop small(p: Prop) := p
spec prop bad() := small(Large())""", sort_error
    yield "LEM", "proof bad(P: Prop) { ensures P || !P show P || !P by auto }", auto_error
    yield "AC", """proof choose[T](R: Nat -> T -> Prop) {
    requires h: forall i: Nat, exists x: T, R(i)(x)
    ensures exists f: Nat -> T, forall i: Nat, R(i)(f(i))
    show exists f: Nat -> T, forall i: Nat, R(i)(f(i)) by auto
}""", auto_error
    yield "Uninit", contract(mem.replace("Unique", "Uninit"), "requires val(m).len == 0"), "val on Uninit"
    yield "consumed", contract(mem + " ->", post), "val on consumed capability"
    yield "moved", contract(mem + " -> out", post), "val on consumed capability"
    yield "freed", contract(mem, post, "free() # m\n    return"), "val on consumed capability"
    yield "shared atomic", contract("m: Atomic@c[1/2; U32]", "requires val(m) == 1"), "val on shared atomic"
    yield "old in precondition", contract(mem, "requires old(val(m)).len == 0"), "old outside"
    yield "result in precondition", "func f() -> U64 { spec { requires result == 0 } return 0 }", "result outside"
    early = "proof early() { ensures true show true by later() }"
    yield "missing lemma", early, "unknown proof later"
    yield "forward lemma", early + "\nproof later() { ensures true show true by decide }", "unknown proof later"
    yield "unbound variable", "spec prop bad() := z == 0", "unknown primitive z"
    yield "ghost function at runtime", """spec func secret(): U64 := 7
func main() -> U64 { return secret() + 1 }""", "ghost reference"
    yield "proof at runtime", """proof secret() { ensures true show true by decide }
func main() -> U64 { return secret() }""", "ghost reference"
    yield "bare proof at runtime", """proof secret() { ensures true show true by decide }
func main() -> U64 { return secret }""", "ghost reference"
    yield "false strict order", "proof bad(n: Nat) { ensures n < n show n < n by auto }", auto_error
    yield "shift breaks bound", AUTO.replace("i / 2", "(i << 1)"), auto_error
    yield "Isabelle without Inhabited", HOL.replace(": Inhabited", ""), "Isabelle requires Inhabited"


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
