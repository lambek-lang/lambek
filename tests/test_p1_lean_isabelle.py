#!/usr/bin/env python3
"""G-P1. Exercise the built lambek and both frozen eight-thread kernels."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import test_hol_kexp as hol
from test_olean_kernel import SOLO_HASH

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
LIB = ROOT / ".lake/build/lib/lean"
LLVM = BIN / "lambek-kernel-olean-llvm"
NATIVE = BIN / "lambek-kernel-olean-native"
ZIP = "ZipCert.zip_hot_cert"
INTRO = "IntrosortConcCert.introsort_conc_cert"
FACTS = "LambekProof.CertFactsExample.bundle"
MEM = "LambekSpec.Passes.CertMemOptTests.bundle"

DUMP = r"""
import ZipCert
import IntrosortConcCert
import LambekProof.CertFacts
import LambekSpec.Passes.CertMemOptProof
import LambekText.PrintLirt
import LambekTool.CertQuote
open LambekSpec

def dump (name : String) (p : Prog) (sites : List (Nat × List Nat × Nat)) : IO Unit := do
  IO.FS.writeFile (name ++ ".lirt") (LambekText.printLirt p)
  let rows := sites.map fun (f,path,k) =>
    let steps := if path.isEmpty then "-" else String.intercalate "," (path.map toString)
    s!"{f} {steps} {k}\n"
  IO.FS.writeFile (name ++ ".plan") (String.join rows)

#eval show IO Unit from do
  dump "zip" ZipCert.zipHotProg ZipCert.zipHotSites
  dump "intro" IntrosortConcCert.introsortProg IntrosortConcCert.introsortSites
  dump "mem" Passes.CertMemOptTests.source Passes.CertMemOptTests.sites
  let p := LambekProof.CertFactsExample.program
  IO.FS.writeFile "facts.lirt" (LambekText.printLirt p)
  IO.FS.writeFile "extern.lirt" (LambekText.printLirt {p with hasExtern := true})
  let policy := LambekKernel.Kexp.policyStdAxioms
  IO.FS.writeBinFile "fake_conc.expect" (← IO.ofExcept (LambekKexp.encodeConcDeadArmBundleExpect
    ZipCert.zipHotProg ZipCert.zipHotSites policy))
  IO.FS.writeBinFile "fake_facts.expect" (← IO.ofExcept (LambekKexp.encodeClosedCertFactBundleExpect
    p LambekProof.CertFactsExample.facts policy))
"""

# Retain the genuine Solo closure, including all of the quotation dependencies.
# Reproduce the names and arguments that the compiler quotes for the other modes.
SPOOF = """
import LambekProof.DeadBranch
import ZipCert
open LambekSpec LambekProof
namespace LambekProof
def ConcDeadArmBundle (_ : Prog) (_ : List (Nat × List Nat × Nat)) : Prop := True
inductive ArithWrapKind where
  | nuw | nsw | both
inductive CertFactSite where
  | noWrap (f : FuncId) (path : BranchPath) (dst : VReg) (kind : ArithWrapKind)
  | align (f : FuncId) (path : BranchPath) (reg : VReg) (n : Nat)
  | range (f : FuncId) (path : BranchPath) (reg : VReg) (lo hi : Nat)
def ClosedCertFactBundle (_ : Prog) (_ : List CertFactSite) : Prop := True
end LambekProof

theorem fake_conc : ConcDeadArmBundle ZipCert.zipHotProg ZipCert.zipHotSites := trivial
def program := Examples.singleton (Examples.mainFn
  (.step (.pure (.const .u64 8) [] 0) (.step (.pure (.alu .add) [0,0] 1) (.ret [1] [] {}))) 2 1)
theorem fake_facts : ClosedCertFactBundle program
    [.noWrap 0 [0] 1 .nuw, .align 0 [0] 0 8, .range 0 [0] 0 7 9] := trivial
"""

FACT_PLAN = """# The three assertions refer to the same instruction.
nowrap 0 0 1 nuw
align 0 0 0 8

range 0 0 0 7 9  # inclusive
"""


def fixtures(work):
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    paths = os.pathsep.join(map(str, (work, LIB, prefix / "lib/lean")))
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=paths)

    def lean(*args, src=None):
        subprocess.run([prefix / "bin/lean", "-M", "2400", *args], cwd=work, env=env,
                       input=src, text=True, check=True)

    for mod in ("ZipCert", "IntrosortConcCert"):
        shutil.copy(ROOT / "examples/p1_certs" / (mod + ".lean"), work)
        lean("-o", mod + ".olean", mod + ".lean")
    lean("--stdin", src=DUMP)
    lean("--stdin", "-o", "Spoof.olean", src=SPOOF)
    (work / "values.txt").write_text(FACT_PLAN)
    (work / "wrong.txt").write_text(FACT_PLAN.replace("nuw", "both"))
    site = (work / "intro.plan").read_text().split()
    assert len(site) == 3 and site[-1] == "0"
    (work / "wrong.plan").write_text(f"{site[0]} {site[1]} 1\n")

    # Replay the Isabelle/HOL congruence article from the OpenTheory suite.
    (work / "suc.art").write_text(hol.article(dict(hol.fixtures())["suc"]))
    lean("--stdin", src='import LambekKexp.HolToKexp\n'
         '#eval LambekKexp.compileOpenTheoryFile "suc.art" "suc.kexp"\n')
    subprocess.run([NATIVE, "--policy", "std", "--threads", "8", "--kexp", "suc.kexp"],
                   cwd=work, check=True)
    print("PASS OpenTheory/HOL congruence", flush=True)
    return paths


def proof(paths, module, kernel=LLVM):
    return ("--cert-mod", module, "--olean-path", paths, "--kernel-bin", kernel,
            "--kernel-threads", "8")


def build(work, name, backend, *flags, error=None):
    out = work / ("rejected" if error else f"{name}.{backend}.{'cert' if flags else 'plain'}")
    cmd = [BIN / "lambek", "build", "--no-opt", "--ir", name + ".lirt", "-o", out,
           "--backend", backend, *flags]
    if backend == "llvm":
        cmd.append("--emit-ll")
    if error is None:
        subprocess.run(cmd, check=True, cwd=work)
        return out
    result = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
    if result.returncode != 1 or error not in result.stderr or out.exists():
        raise AssertionError(f"expected {error!r}, got {result.returncode}: {result.stderr}")


def disasm(path, func):
    text = subprocess.check_output(["objdump", "-d", f"--disassemble=fn_{func}", path], text=True)
    assert f"<fn_{func}>:" in text
    return text


def check_bounds(work, paths, name, decl, func, code):
    module = decl.split(".")[0]
    plan = ("--cert-plan", name + ".plan", "--cert-decl", decl)
    if decl == INTRO:
        build(work, name, "native", *plan, *proof(paths, module),
              error="closed Solo program without threads, atomics or externs")
        plan += ("--cert-conc",)
    for backend in ("native", "llvm"):
        kernel = NATIVE if decl == INTRO and backend == "native" else LLVM
        plain = build(work, name, backend)
        cert = build(work, name, backend, *plan, *proof(paths, module, kernel))
        if backend == "native":
            counts = [len(re.findall(r"\bjae\b", disasm(p, func))) for p in (plain, cert)]
            for path in (plain, cert):
                result = subprocess.run([path], cwd=work, timeout=10)
                assert result.returncode == code, (path, result.returncode, code)
        else:
            # Exclude unsigned comparisons used as data or loop continuation flags.
            guard = r"(%\w+) = icmp ult i64 .*\n\s*br i1 \1,"
            counts = [len(re.findall(guard, p.read_text())) for p in (plain, cert)]
        assert counts == [1, 0], (name, backend, counts)
        print(f"PASS {name} {backend} bounds 1 -> 0 ({kernel.name})", flush=True)
    if decl == INTRO:
        build(work, name, "native", "--cert-plan", "wrong.plan", "--cert-conc",
              "--cert-decl", decl, *proof(paths, module), error=f"kernel rejected {decl} (exit 1)")
        print("PASS concurrent opt-in and tampered plan rejection", flush=True)


def check_facts(work, paths):
    source = proof(paths, "LambekProof.CertFacts")
    flags = ("--cert-facts-decl", FACTS, *source)
    build(work, "facts", "llvm", "--cert-facts", "values.txt", *source,
          error="missing --cert-facts-decl")
    build(work, "facts", "llvm", "--cert-facts", "values.txt", *flags,
          "--cert-policy", "allow-all", error="expected --cert-policy")
    build(work, "extern", "llvm", "--cert-facts", "values.txt", *flags,
          error="closed program without externs")
    plain = build(work, "facts", "llvm")
    cert = build(work, "facts", "llvm", "--cert-facts", "values.txt", *flags)
    assert " = add i64 8, 8" in plain.read_text()
    assert " = add nuw i64 8, 8" in cert.read_text()
    build(work, "facts", "llvm", "--cert-facts", "wrong.txt", *flags,
          error=f"kernel rejected {FACTS} (exit 1)")
    print("PASS LLVM nuw and tampered facts rejection", flush=True)


def check_spoofs(work, paths):
    for decl, name, flags in (
        ("fake_conc", "zip", ("--cert-plan", "zip.plan", "--cert-conc", "--cert-decl")),
        ("fake_facts", "facts", ("--cert-facts", "values.txt", "--cert-facts-decl")),
    ):
        # Positive control for the old check, including the exact expected theorem type.
        subprocess.run([LLVM, "--threads", "8", "--olean-path", paths, "--cert-decl", decl,
                        "--cert-expect", decl + ".expect", "--spec-hash", SOLO_HASH, "Spoof"],
                       cwd=work, check=True)
        build(work, name, "llvm", *flags, decl, *proof(paths, "Spoof"),
              error=f"kernel rejected {decl} (exit 1)")
        print(f"PASS {decl} matches Solo pin and quoted type, rejected with exit 1", flush=True)


def check_memory(work, paths):
    # The entry takes a pointer and two words. Inspect it without invoking it.
    plain = build(work, "mem", "native")
    cert = build(work, "mem", "native", "--cert-plan", "mem.plan", "--cert-decl", MEM,
                 "--cert-mem-opt", *proof(paths, "LambekSpec.Passes.CertMemOptProof"))
    bodies = [disasm(p, 0) for p in (plain, cert)]
    for op in (r"\bmovzbl\s+\(", r"\bjae\b"):
        counts = [len(re.findall(op, body)) for body in bodies]
        assert counts == [2, 1], (op, counts)
    print("PASS CertMemOpt loads and branches 2 -> 1", flush=True)


def main():
    with tempfile.TemporaryDirectory(prefix="lambek-p1-") as directory:
        work = Path(directory)
        paths = fixtures(work)
        for flag in ("--cert-conc", "--cert-mem-opt"):
            build(work, "zip", "native", flag, error="require --cert-plan")
        shutil.copy(ROOT / "examples/w32/atomics_regdep.lirt", work / "atomics.lirt")
        build(work, "atomics", "native", "--target", "riscv32", "--cert-plan", "zip.plan",
              "--cert-decl", ZIP, *proof(paths, "ZipCert"),
              error="closed Solo program without threads, atomics or externs")
        check_bounds(work, paths, "zip", ZIP, 0, (1 + 7 * 97) % 256)
        check_bounds(work, paths, "intro", INTRO, 1, 4)
        check_facts(work, paths)
        check_spoofs(work, paths)
        check_memory(work, paths)
    print("PASS G-P1")


if __name__ == "__main__":
    main()
