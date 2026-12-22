#!/usr/bin/env python3
"""G-L1. Run against the built tools and frozen native kernel, without rebuilding them."""

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
LIB = ROOT / ".lake/build/lib/lean"
LAMBEK = BIN / "lambek"
KERNEL = BIN / "lambek-kernel-olean-native"
MOD = "LambekProof.Tests"
DECL = MOD + ".Closed.bundle"
THREADS = ("--kernel-threads", "8")
STD = ("--cert-policy", "std")
MODULE = ("--cert-mod", MOD)
KEXP = ("--cert-kexp", "tests.kexp")
NATIVE = ("--backend", "native", "--target", "x86_64", "--no-symtab", "-j", "2")
LLVM = ("--backend", "llvm", "--emit-ll", "--opt-level", "O2")
WASM = ("--backend", "wasm")
DARWIN = ("--backend", "native", "--target", "arm64-darwin", "--emit-obj")

# Serialize the actual theorem input. fullOptProg folds its branch away, so
# Closed.bundle applies to --no-opt and must fail against the optimized IR.
FIXTURE = """
import LambekProof.Tests
import LambekText.PrintLirt
open LambekSpec LambekProof
#eval show IO Unit from do
  let p := Examples.singleton Tests.Closed.fn
  IO.FS.writeFile "closed.lirt" (LambekText.printLirt p)
  IO.FS.writeFile "extern.lirt" (LambekText.printLirt { p with hasExtern := true })
"""

# Same names, arguments, and theorem type, but a different specification.
SPOOF = """
import LambekProof.Examples
namespace LambekProof
open LambekSpec Examples
def ClosedDeadArmBundle (_p : Prog) (_sites : List (Nat × List Nat × Nat)) : Prop := True
namespace Tests.Closed
def body := Expr.step (.pure (.const .u64 42) [] 2) (.ret [2] [] {})
def fn := mainFn (.step (.pure (.const .u64 1) [] 0)
  (.branch (.brNz 0 1) [body,.ret [0] [] {}])) 3 1
theorem bundle : ClosedDeadArmBundle (singleton fn) [(0,[0],0)] := True.intro
end Tests.Closed
end LambekProof
"""


def run(work, *cmd, **kwargs):
    return subprocess.run(cmd, cwd=work, check=True, **kwargs)


def fixtures(work):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    lean = Path(prefix) / "bin/lean"
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(LIB))
    for src, args in [(FIXTURE, ()), (SPOOF, ("-o", "Spoof.olean"))]:
        run(work, lean, "-M", "1800", "--stdin", *args, input=src, text=True, env=env)
    (work / "live.plan").write_text("0 0 0\n")
    (work / "wrong.plan").write_text("0 0 1\n")
    (work / "empty.plan").write_text("")
    lirt = (work / "closed.lirt").read_text()
    assert lirt.count("u64 42") == 1
    (work / "changed.lirt").write_text(lirt.replace("u64 42", "u64 43"))
    for name in ("closed", "changed", "extern"):
        run(work, LAMBEK, "verify", name + ".lirt")
    return ("--olean-path", work, "--olean-path", LIB, "--olean-path", Path(prefix) / "lib/lean")


def reject(work, label, error, *cmd):
    out = work / "rejected.out"
    result = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
    if result.returncode == 0 or out.exists():
        raise AssertionError(f"CIRCUIT_BREAKER: {label} returned {result.returncode}, "
                             f"output exists={out.exists()}: {cmd}")
    if result.returncode != 1 or error not in result.stderr:
        raise AssertionError(f"{label} failed unexpectedly ({result.returncode}): {result.stderr}")
    print(f"PASS reject {label}", flush=True)


def emitters(work):
    for name, args in [
        ("llvm", ("closed.lirt", "--target", "x86_64")),
        ("wasm", ("--no-opt",)),
    ]:
        exe = BIN / ("lambek_" + name)
        tail = ("closed.lirt",) if name == "wasm" else ()
        reject(work, name + " bare plan", "lambek build --cert-plan", exe, *args,
               "--cert-plan", "live.plan", "-o", "rejected.out", *tail)
        run(work, exe, *args, "--unsafe-unchecked-cert-plan", "live.plan",
            "-o", name + ".unchecked", *tail)
        run(work, exe, *args, "-o", name + ".plain", *tail)
        assert (work / (name + ".unchecked")).read_bytes() != (work / (name + ".plain")).read_bytes()
        print(f"PASS {name} explicit unchecked erasure", flush=True)


def build(*flags, lirt="closed.lirt", plan="live.plan", decl=DECL, source=MODULE,
          policy=STD, threads=THREADS, kernel=KERNEL, opt=False, out="rejected.out"):
    args = [LAMBEK, "build", "--ir", lirt, "-o", out, *flags]
    if not opt:
        args.append("--no-opt")
    if plan:
        args.extend(("--cert-plan", plan))
    if decl:
        args.extend(("--cert-decl", decl))
    if kernel:
        args.extend(("--kernel-bin", kernel))
    return [*args, *source, *threads, *policy]


def check_flags(work):
    reject(work, "(a) missing declaration", "missing --cert-decl", *build(decl=None))
    reject(work, "missing kernel", "missing --kernel-bin", *build(kernel=None))
    reject(work, "missing proof source", "exactly one", *build(source=()))
    for policy in ("allow-all", "all"):
        reject(work, "(e) " + policy, "expected --cert-policy",
               *build(policy=("--cert-policy", policy)))
    reject(work, "(f) uncertified dead arms", "cannot combine --dead-arms",
           *build("--dead-arms", "empty.plan"))
    reject(work, "(h) extern program", "closed Solo program", *build(lirt="extern.lirt", opt=True))
    reject(work, "(h) KEXP and olean path", "--olean-path requires --cert-mod",
           *build("--olean-path", LIB, source=KEXP))
    reject(work, "(h) both proof sources", "exactly one", *build(source=KEXP + MODULE))
    reject(work, "unsupported thread count", "expected --kernel-threads",
           *build(threads=("--kernel-threads", "3")))
    reject(work, "seed", "--cert-plan requires --backend", *build("--backend", "seed"))
    for target in ("riscv32", "thumbv8m"):
        reject(work, target + " word width", "word width does not match target",
               *build("--target", target, "--board", "rp2350", "--uf2"))
    for flag, value in [MODULE, KEXP, STD, THREADS, ("--cert-decl", DECL),
                        ("--kernel-bin", KERNEL), ("--olean-path", LIB)]:
        reject(work, flag + " without plan", "require --cert-plan", LAMBEK, "build",
               "--ir", "closed.lirt", "-o", "rejected.out", flag, value)


def positive(work, paths):
    with (work / "tests.kexp").open("wb") as stream:
        run(work, KERNEL, "--policy", "std", "--dump-kexp", MOD, stdout=stream)
    for name, backend in [("native", NATIVE), ("llvm", LLVM), ("wasm", WASM), ("darwin", DARWIN)]:
        for kind, source in [("mod", MODULE + paths), ("kexp", KEXP)]:
            if name == "darwin" and kind == "kexp":
                continue
            out = work / f"{name}.{kind}"
            # Also exercise the default std policy on Darwin.
            run(work, *build(*backend, source=source, out=out, policy=() if name == "darwin" else STD))
            data = out.read_bytes()
            if name == "native":
                assert data.startswith(b"\x7fELF")
                assert subprocess.run([out], cwd=work).returncode == 42
            elif name == "darwin":
                assert data.startswith(b"\xcf\xfa\xed\xfe")
            else:
                assert data == (work / (name + ".unchecked")).read_bytes()
                assert b"ret i64 42" in data if name == "llvm" else data.startswith(b"\0asm")
            if kind == "kexp":
                assert data == (work / f"{name}.mod").read_bytes()
            print(f"PASS {name} --cert-{kind}", flush=True)


def check_binding(work, paths):
    def mismatch(label, **kwargs):
        decl = kwargs.get("decl", DECL)
        reject(work, label, f"kernel rejected {decl} (exit 1)", *build(**kwargs))

    mismatch("(b) one-byte IR change", lirt="changed.lirt")
    mismatch("(c) wrong live arm", plan="wrong.plan", source=KEXP)
    mismatch("(d) different theorem type", decl=MOD + ".Closed.checked", source=KEXP)
    # A standalone theorem audit succeeds for the spoof. Binding to the
    # compiler's frozen definition must still reject it.
    run(work, KERNEL, "--policy", "std", "--threads", "8", "--cert-decl", DECL,
        "--olean-path", os.pathsep.join(map(str, paths[1::2])), "Spoof")
    mismatch("(g) spoofed ClosedDeadArmBundle", source=("--cert-mod", "Spoof", *paths))
    mismatch("empty plan", plan="empty.plan")
    mismatch("source theorem after optimization", opt=True, source=KEXP)


def main():
    with tempfile.TemporaryDirectory(prefix="lambek-binding-") as directory:
        work = Path(directory)
        paths = fixtures(work)
        emitters(work)
        check_flags(work)
        positive(work, paths)
        check_binding(work, paths)
    print("PASS G-L1")


if __name__ == "__main__":
    main()
