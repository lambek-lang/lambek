#!/usr/bin/env python3
"""Check a DIMACS CNF and binary LRAT proof with Lrat.entry_lrat.

Exit codes are 0 for verified, 1 for rejected and 2 for usage or tool errors.
Without --bin, builds use --thingol or export the existing LambekLrat session.
File-pair checks cache builds in build/lrat. Native builds are static PIEs.
LLVM builds use clang and a standalone runtime.
"""

import argparse
import hashlib
import itertools
import os
from pathlib import Path
import platform
import shutil
import stat
import struct
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
CHUNK = 64 * 1024


def tool(name):
    """Also look in the repository's pinned Lean toolchain."""
    found = shutil.which(name)
    if found or not (ROOT / "lean-toolchain").is_file():
        return found
    version = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    return shutil.which(str(Path.home() / ".elan/toolchains" / version / "bin" / name))


def run(*cmd, expected=0):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode != expected:
        detail = proc.stdout.decode(errors="replace").strip()
        raise RuntimeError(f"{cmd[0]} exited {proc.returncode} {detail}".rstrip())


def build(elf, opts):
    # Publish only a complete executable, even for simultaneous cache misses.
    elf.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=elf.parent) as tmp:
        work = Path(tmp)
        src = opts.thingol
        if src is None:
            run("isabelle", "export", "-n", "-d", ROOT / "isabelle", "-O", work,
                "-p", "2", "-x", "*:**.thingol", "LambekLrat")
            src = work / "Lrat.thingol"
        arch = opts.arch
        kind = "lirb" if opts.backend == "native" else "ll"
        ir = work / f"entry_lrat.{kind}"
        out = work / "checker"
        run(BIN / "lambek_extract", "--thingol", src, "--entry", "Lrat.entry_lrat",
            "--arch", arch, "--opt", "--emit", kind, "--out", ir)
        if kind == "lirb":
            run(BIN / "lambek_native", "--arch", arch, ir, "-o", out)
        else:
            target = f"--target={arch}-unknown-linux-gnu"
            x86 = arch == "x86_64"
            flags = ["-mcx16"] if x86 else ["-march=armv8-a", "-mno-outline-atomics"]
            obj, rt = work / "checker.o", work / "runtime.o"
            run("clang", target, "-O3", *flags, "-c", ir, "-o", obj)
            run("clang", target, "-c", ROOT / f"runtime/llvm_rt_{arch}.s", "-o", rt)
            run(tool("ld.lld") or "ld", "--static", "-nostdlib", "-m",
                "elf_x86_64" if x86 else "aarch64linux", obj, rt, "-o", out)
        out.replace(elf)


def cached_checker(opts):
    cache = ROOT / "build/lrat"
    deps = [Path(__file__), BIN / "lambek_extract"]
    if opts.thingol:
        # A supplied export must never replace the default session's checker.
        digest = hashlib.sha256()
        with opts.thingol.open("rb") as src:
            for block in iter(lambda: src.read(CHUNK), b""):
                digest.update(block)
        cache /= digest.hexdigest()
    else:
        deps.append(ROOT / "isabelle/Lrat/Lrat.thy")
    if opts.backend == "llvm":
        cache /= "llvm"
        deps.append(ROOT / f"runtime/llvm_rt_{opts.arch}.s")
    else:
        deps.append(BIN / "lambek_native")
    elf = cache / f"entry_lrat.{opts.arch}"
    if not elf.is_file() or any(p.stat().st_mtime_ns > elf.stat().st_mtime_ns for p in deps):
        build(elf, opts)
    return elf


def size(src):
    info = os.fstat(src.fileno())
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"{src.name} must be a regular file")
    return info.st_size


def stream(src, length, pipe):
    while length:
        chunk = src.read(min(CHUNK, length))
        if not chunk:
            raise OSError(f"{src.name} shrank during verification")
        pipe.write(chunk)
        length -= len(chunk)
    if src.read(1):
        raise OSError(f"{src.name} grew during verification")


def verify(elf, problem, proof, opts):
    with problem.open("rb") as cnf, proof.open("rb") as lrat:
        n, m = size(cnf), size(lrat)
        if 8 + n + m >= 1 << 32:
            raise ValueError("framed input must be smaller than 2^32 bytes")
        if elf is None:
            elf = cached_checker(opts)
        cmd = [elf.resolve(strict=True)]
        if opts.arch != platform.machine():
            cmd.insert(0, f"qemu-{opts.arch}-static")
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL) as proc:
            with proc.stdin as pipe:
                pipe.write(struct.pack("<Q", n))
                stream(cnf, n, pipe)
                stream(lrat, m, pipe)
            code = proc.wait()
    if code not in (0, 1):
        raise RuntimeError(f"{elf} exited {code}")
    if not opts.quiet:
        print("s VERIFIED" if code == 0 else "s NOT VERIFIED")
    return code


def self_test(opts):
    with tempfile.TemporaryDirectory(prefix="lrat-check-") as tmp:
        work = Path(tmp)
        elf = opts.bin or work / "checker"
        if not opts.bin:
            build(elf, opts)
        problem, proof = work / "problem.cnf", work / "proof.lrat"

        def check(name, expected):
            cmd = [sys.executable, __file__, "--bin", elf, "--arch", opts.arch, problem, proof]
            result = subprocess.run(cmd, capture_output=True)
            verdict = b"s VERIFIED\n" if expected == 0 else b"s NOT VERIFIED\n"
            if result.returncode != expected or result.stdout != verdict:
                raise RuntimeError(f"{name} expected {expected}, got {result.returncode} "
                                   f"{result.stdout!r} {result.stderr!r}")
            if not opts.quiet:
                print(f"PASS  {name}")

        # Binary records from Lrat.thy sample_rup, sample_rat and sample_tampered.
        problem.write_bytes(b"c units\np cnf 1 2\n1 0\n-1 0\n")
        proof.write_bytes(bytes([97, 6, 0, 2, 4, 0]))
        check("RUP", 0)
        proof.write_bytes(bytes([97, 6, 0, 2, 2, 0]))
        check("tampered hint rejected", 1)
        problem.write_bytes(b"p cnf 4 5\n-1 2 0\n2 3 0\n2 -3 0\n4 0\n-4 0\n")
        proof.write_bytes(bytes([97, 12, 2, 0, 3, 4, 6, 0, 100, 2, 0, 97, 14, 0, 8, 10, 0]))
        check("RAT and deletion", 0)

        cadical = tool("cadical")
        if not cadical:
            if not opts.quiet:
                print("SKIP  CaDiCaL unavailable")
            return
        rows = [range(i * 5 + 1, i * 5 + 6) for i in range(6)]
        clauses = rows + [(-x, -y) for col in zip(*rows) for x, y in itertools.combinations(col, 2)]
        with problem.open("w", encoding="ascii") as out:
            print("p cnf 30", len(clauses), file=out)
            for clause in clauses:
                print(*clause, 0, file=out)
        proof.unlink()
        run(cadical, "--lrat", "--binary", "-q", problem, proof, expected=20)
        check("CaDiCaL PHP(6,5)", 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bin", type=Path, metavar="ELF", help="use a prebuilt checker")
    mode.add_argument("--build", type=Path, metavar="ELF", help="build a standalone checker and exit")
    parser.add_argument("--thingol", type=Path, help="use an existing Lrat.thingol export")
    parser.add_argument("--arch", choices=("x86_64", "aarch64"), default=platform.machine(),
                        help="checker architecture (cross-execution uses qemu-ARCH-static)")
    parser.add_argument("--backend", choices=("native", "llvm"), default="native")
    parser.add_argument("--self-test", action="store_true", help="exercise the file-pair CLI")
    parser.add_argument("--quiet", "-q", action="store_true", help="suppress status output")
    parser.add_argument("problem", type=Path, nargs="?", metavar="problem.cnf")
    parser.add_argument("proof", type=Path, nargs="?", metavar="proof.lrat")
    opts = parser.parse_args()
    if opts.build and opts.self_test:
        parser.error("--build and --self-test are separate modes")
    if opts.build or opts.self_test:
        if opts.problem or opts.proof:
            parser.error("--build and --self-test take no input pair")
        if opts.build:
            build(opts.build, opts)
        else:
            self_test(opts)
        return 0
    if not opts.problem or not opts.proof:
        parser.error("provide both problem.cnf and proof.lrat")
    return verify(opts.bin, opts.problem, opts.proof, opts)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"lrat-check: {exc}", file=sys.stderr)
        sys.exit(2)
