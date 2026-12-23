#!/usr/bin/env python3
"""G-L4 / G-P2. Self-certify the slice examples with built tools and frozen kernels."""

from pathlib import Path
import subprocess
import sys
import tempfile

from test_forest_chase import (
    BACKENDS, BENCH_GOLDEN, BIN, EXAMPLE, FRONTENDS, GOLDEN, LAMBEK, LANG, LBK, ROOT,
    build_args, check_asm, identical, require, run,
)

FOREST = next(front for front in FRONTENDS if front.key == "lbk")
ROOTS = "LambekKexp.ProofBaseRoots"
DECL = "LbkSelfCert.cert"
EMIT = "--emit-dead-arm-kexp"
PROOF = "--proof-base-kexp"


def emit(work, entry, base):
    stem = FOREST.stem(entry == "bench_main")
    ir, plan, cert = (work / f"{stem}.{ext}" for ext in ("lirt", "plan", "kexp"))
    stdout = run(LANG, LBK, "--entry", entry, "--check-erasure", "--check-spec",
                 "--emit", "lirt", "-o", ir, "--emit-plan", plan,
                 EMIT, cert, PROOF, base, "--cert-decl", DECL)
    require(not stdout and plan.read_bytes() == b"2 0,0 0\n", f"{entry} unexpected output or plan")
    require("&forest_chase.chase_root" in ir.read_text(), f"{entry} missing named chase_root")
    # LIRB drops debug names, giving numeric function IDs in the canonical text.
    binary = ir.with_suffix(".lirb")
    canonical = ir.with_suffix(".canonical.lirt")
    run(LAMBEK, "convert", ir, "-o", binary)
    run(LAMBEK, "convert", binary, "-o", canonical)
    identical(EXAMPLE / ir.name, canonical)
    print(f"PASS {entry} canonical LIRT, plan and {cert.stat().st_size} byte certificate", flush=True)
    return ir, plan, cert


def certified_args(ir, plan, cert, backend, decl=DECL):
    return [*build_args(ir, backend), "--cert-plan", plan, "--cert-decl", decl,
            "--cert-kexp", cert, "--cert-policy", "std",
            "--kernel-bin", BIN / f"lambek-kernel-olean-{backend}"]


def builds(ir, plan, cert, entry, n, expected):
    for backend in BACKENDS:
        baseline = ir.with_suffix(f".{backend}.baseline")
        certified = ir.with_suffix(f".{backend}.certified")
        run(*build_args(ir, backend), "-o", baseline)
        run(*certified_args(ir, plan, cert, backend), "-o", certified)
        for exe in (baseline, certified):
            run(exe, code=expected & 0xff)
        # Includes Clang's inlined and unrolled copies of fn_2.
        before, _ = check_asm(baseline, backend, FOREST, n, False)
        after, _ = check_asm(certified, backend, FOREST, n, True)
        require(before > 0 and after == 0, f"{entry} {backend} bounds branches {before} -> {after}")
        print(f"PASS {entry} N={n} {backend} exit {expected & 0xff}, "
              f"chase_root bounds branches {before} -> {after}", flush=True)


def tampering(ir, plan, cert):
    wrong = ir.with_suffix(".wrong.plan")
    wrong.write_bytes(b"2 0,0 1\n")
    cases = [("wrong live arm", ir, wrong)]
    # Also challenge the kernel with valid IR for the changed shift.
    source = ir.read_bytes()
    for label, old, new in [("constant", b"const.u64 64 ", b"const.u64 65 "),
                            ("shift", b" shr ", b" shl ")]:
        changed = source.replace(old, new, 1)
        require(len(changed) == len(source) and sum(x != y for x, y in zip(source, changed)) == 1,
                f"{label} expected one changed byte")
        bad = ir.with_suffix(f".{label}.lirt")
        bad.write_bytes(changed)
        run(LAMBEK, "verify", bad)
        cases.append((label, bad, plan))
    for label, program, sites in cases:
        for backend in BACKENDS:
            target = ir.with_suffix(f".rejected.{backend}")
            run(*certified_args(program, sites, cert, backend), "-o", target, code=1,
                diagnostic=f"kernel rejected {DECL} (exit 1)")
            require(not target.exists(), f"{backend} left a binary after rejecting {label}")
        print(f"PASS both kernels rejected {label} without output", flush=True)


def bad_sources(work, base):
    source = LBK.read_text()
    for label, old, new, diagnostic in [
        ("left shift", "i >> 1", "i << 1", "parent_of: postcondition"),
        ("doubling", "i >> 1", "i * 2", "parent_of: postcondition"),
        ("missing precondition", "ValidForest(value(m)) && cur.toNat", "cur.toNat", "chase_root"),
    ]:
        require(source.count(old) == 1, f"ambiguous mutation for {label}")
        bad = work / "bad.lbk"
        bad.write_text(source.replace(old, new))
        cert, ir, plan = (bad.with_suffix(ext) for ext in (".kexp", ".lirt", ".plan"))
        run(LANG, bad, EMIT, cert, PROOF, base, "--emit", "lirt", "-o", ir,
            "--emit-plan", plan, code=1, diagnostic=diagnostic)
        require(not any(p.exists() for p in (cert, ir, plan)), f"output after rejecting {label}")
        print(f"PASS frontend rejected {label} without output", flush=True)


def bad_flags(work, proof_base):
    # Exercise overwrite cases only on private copies.
    src, base, out = work / "copy.lbk", work / "copy.kexp", work / "out.kexp"
    src.write_bytes(LBK.read_bytes())
    base.write_bytes(proof_base.read_bytes())
    alias = work / "alias"
    alias.symlink_to(src)
    external = work / "external.lbk"
    external.write_text('package Sample\n## theorem p(n: Nat) ensures n == n { extern lean "Sample.p" }\n')
    vc = work / "Sample_VC.lean"
    collision = "paths must be distinct"
    for label, path, diagnostic, args in [
        ("missing base", src, "requires --proof-base-kexp", [EMIT, out]),
        ("base alone", src, "requires --emit-dead-arm-kexp", [PROOF, base]),
        ("name alone", src, "requires --emit-dead-arm-kexp", ["--cert-decl", DECL]),
        ("source", src, collision, [EMIT, src, PROOF, base]),
        ("symlink", src, collision, [EMIT, alias, PROOF, base]),
        ("proof base", src, collision, [EMIT, base, PROOF, base]),
        ("IR", src, collision, [EMIT, out, PROOF, base, "-o", f"{work}/./out.kexp"]),
        ("plan", src, collision, [EMIT, out, PROOF, base, "--emit-plan", out]),
        ("proof delta", src, collision, [EMIT, out, PROOF, base, "--emit-kexp", out]),
        ("delta base", src, collision, [EMIT, out, PROOF, base, "--emit-kexp", vc, "--base-kexp", out]),
        ("VC", external, collision, [EMIT, vc, PROOF, base, "--emit-vc", work]),
    ]:
        run(LANG, path, *args, code=1, diagnostic=diagnostic)
        identical(src, LBK)
        identical(base, proof_base)
        require(not out.exists() and not vc.exists(), f"output after rejecting {label}")
        print(f"PASS rejected {label} flag combination", flush=True)


def cli_modes(work, reference, base):
    default = work / "default.kexp"
    require(run(LANG, LBK, EMIT, default, PROOF, base) == "", "certificate-only stdout")
    identical(default, reference)
    custom = "Forest.SelfCert"
    cert, ir, plan = (work / f"custom.{ext}" for ext in ("kexp", "lirb", "plan"))
    run(LANG, LBK, "--opt", "--emit", "lirb", "-o", ir, "--emit-plan", plan,
        EMIT, cert, PROOF, base, "--cert-decl", custom)
    exe = work / "custom"
    run(*certified_args(ir, plan, cert, "llvm", custom), "-o", exe)
    run(exe, code=GOLDEN & 0xff)
    print("PASS silent certificate-only defaults and custom declaration with --opt and LIRB", flush=True)


def proof_base(work):
    base = work / "lambek-proof-base.kexp"
    run("lake", "build", ROOTS)
    with base.open("wb") as stream:
        subprocess.run(["lake", "env", BIN / "lambek-kernel-olean-native",
                        "--policy", "std", "--dump-kexp", ROOTS],
                       cwd=ROOT, stdout=stream, timeout=600, check=True)
    print(f"PASS generated {base.stat().st_size} byte proof base", flush=True)
    return base


def slice_example(work, name, base):
    src = ROOT / "examples" / name / f"{name}.lbk"
    ir, plan, cert = (work / f"{name}.{ext}" for ext in ("lirt", "plan", "kexp"))
    run(LANG, src, "--check-erasure", "--check-spec", "--emit", "lirt", "-o", ir,
        "--emit-plan", plan, EMIT, cert, PROOF, base, "--cert-decl", DECL, timeout=600)
    require(len(plan.read_text().splitlines()) == {"bsearch": 2, "array_ops": 5}[name],
            f"{name} incomplete dead-arm plan")
    for backend in BACKENDS:
        exe = work / f"{name}.{backend}"
        run(*certified_args(ir, plan, cert, backend), "-o", exe)
        run(exe)
        print(f"PASS {name} {backend} certified and executed", flush=True)


def main():
    require(run(LANG, LBK, "--check-spec") == "PASS (policy=none, pending=0)\n", "spec check")
    require(run(LANG, LBK, "--check-erasure") == "PASS\n", "erasure check")
    print("PASS standalone spec and erasure checks", flush=True)
    with tempfile.TemporaryDirectory(prefix="lbk_self_cert_") as tmp:
        work = Path(tmp)
        base = proof_base(work)
        bad_flags(work, base)
        bad_sources(work, base)
        for name in ("bsearch", "array_ops"):
            slice_example(work, name, base)
        small = emit(work, "main", base)
        builds(*small, "main", 64, GOLDEN)
        builds(*emit(work, "bench_main", base), "bench_main", 4096, BENCH_GOLDEN)
        cli_modes(work, small[2], base)
        tampering(*small)
    print("PASS G-L4 / G-P2")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"CIRCUIT_BREAKER: {exc}")
