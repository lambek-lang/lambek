#!/usr/bin/env python3
"""Tier-1 differential oracle harness running Lambek V2 x86-64 ELFs on Rattle's x86-run.

External, zero-TCB-import audit of:
  1. All M1 SeedX86 standalone ELFs (EncodeX86, Elf64, raw-hex LinuxSyscalls.lean)
  2. All M1 EmitLLVM -O3 standalone ELFs (EmitLLVM, llvm_rt_x86_64.s)
  3. All M2 multi-threaded EmitLLVM -O3 ELFs (clone, futex, SYS_membarrier, atomics)
  4. Optional lambek-zip small-corpus raw/zlib/gzip compress + decompress round-trips

Skips cleanly with exit 0 when x86-run is unavailable unless --require is passed.
"""
import argparse
import gzip
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_X86_RUN = ROOT / ".lake/packages/x86/x86-run/.lake/build/bin/x86-run"
LAMBEK = ROOT / ".lake/build/bin/lambek"
LAMBEK_LLVM = ROOT / ".lake/build/bin/lambek_llvm"
LAMBEK_EXTRACT = ROOT / ".lake/build/bin/lambek_extract"

sys.path.insert(0, str(ROOT / "tests"))
import test_m2_vm as vm


def find_x86_run(explicit: str | None) -> Path | None:
    if explicit is not None:
        c = Path(explicit)
        return c.resolve() if (c.is_file() and os.access(c, os.X_OK)) else None
    candidates = []
    env_bin = os.environ.get("X86_RUN_BIN")
    if env_bin:
        candidates.append(Path(env_bin))
    candidates.append(DEFAULT_X86_RUN)
    for c in candidates:
        if c.is_file() and os.access(c, os.X_OK):
            return c.resolve()
    return None


def find_linker() -> str:
    try:
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
        bundled = Path(prefix) / "bin/ld.lld"
        if bundled.is_file():
            return str(bundled)
    except (OSError, subprocess.CalledProcessError):
        pass
    for ld in ("ld.lld", "lld", "ld"):
        p = shutil.which(ld)
        if p:
            return p
    raise RuntimeError("No linker (ld.lld/lld/ld) found in PATH")


def run_cmd(cmd, *, input_bytes: bytes | None = None, timeout: int = 120,
            check: bool = True, cwd: Path | None = None):
    p = subprocess.run(
        [str(c) for c in cmd],
        input=input_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        cwd=str(cwd) if cwd is not None else None,
    )
    if check and p.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={p.returncode}): {' '.join(str(c) for c in cmd)}\n"
            f"stdout={p.stdout[:400]!r}\nstderr={p.stderr[:800]!r}"
        )
    return p


def build_llvm_rt(work: Path) -> Path:
    rt_o = work / "llvm_rt_x86_64.o"
    run_cmd([
        "clang", "--target=x86_64-unknown-linux-gnu", "-c",
        ROOT / "runtime/llvm_rt_x86_64.s", "-o", rt_o,
    ])
    return rt_o


def compile_llvm_elf(lir_path: Path, out_elf: Path, rt_o: Path, ld: str, opt: bool = True) -> Path:
    ll = out_elf.with_suffix(".ll")
    obj = out_elf.with_suffix(".o")
    cmd = [LAMBEK_LLVM, lir_path, "--target", "x86_64", "-o", ll]
    if opt:
        cmd.append("--opt")
    run_cmd(cmd)
    run_cmd(["clang", "--target=x86_64-unknown-linux-gnu", "-mcx16", "-O3", "-c", ll, "-o", obj])
    run_cmd([ld, "--static", "-nostdlib", "-m", "elf_x86_64", obj, rt_o, "-o", out_elf])
    out_elf.chmod(0o755)
    return out_elf


def run_x86(x86_run: Path, elf: Path, *, stdin_bytes: bytes | None = None,
            threads: int = 1, timeout: int = 120) -> tuple[int, bytes, bytes]:
    cmd = [x86_run]
    if threads > 1:
        cmd += ["--threads", str(threads)]
    cmd.append(elf)
    p = run_cmd(cmd, input_bytes=stdin_bytes, timeout=timeout, check=False)
    if p.returncode == 125:
        raise RuntimeError(
            f"x86-run aborted (status 125) on {elf.name}:\n"
            f"stderr={p.stderr.decode(errors='replace')[:800]}"
        )
    return p.returncode, p.stdout, p.stderr


def run_m1_seed_suite(x86_run: Path, work: Path, manifest: dict) -> int:
    m1_dir = ROOT / "examples/m1"
    seed_dir = work / "seed_m1"
    seed_dir.mkdir()
    passed = 0
    for lirt in sorted(m1_dir.glob("*.lirt")):
        name = lirt.stem
        expected = (manifest[name]["exit_code"], manifest[name]["stdout"].encode())
        elf = seed_dir / f"{name}.elf"
        run_cmd([LAMBEK, "build", "--ir", lirt, "--backend", "seed", "-o", elf, "--target", "x86_64"])
        elf.chmod(0o755)
        t0 = time.monotonic()
        host_p = run_cmd([elf], check=False)
        host_obs = (host_p.returncode, host_p.stdout)
        x86_rc, x86_out, x86_err = run_x86(x86_run, elf)
        dt = time.monotonic() - t0
        if host_obs != expected:
            raise AssertionError(f"SeedX86 {name} host {host_obs!r} != manifest {expected!r}")
        if (x86_rc, x86_out) != expected:
            raise AssertionError(
                f"SeedX86 {name} x86-run ({x86_rc}, {x86_out!r}) != expected {expected!r}\n"
                f"stderr={x86_err.decode(errors='replace')[:400]}"
            )
        passed += 1
        print(f"  [PASS] SeedX86/{name:<18s} rc={x86_rc} ({dt:.2f}s)")
    return passed


def run_m1_llvm_suite(x86_run: Path, work: Path, rt_o: Path, ld: str, manifest: dict) -> int:
    m1_dir = ROOT / "examples/m1"
    llvm_dir = work / "llvm_m1"
    llvm_dir.mkdir()
    passed = 0
    for lirt in sorted(m1_dir.glob("*.lirt")):
        name = lirt.stem
        expected = (manifest[name]["exit_code"], manifest[name]["stdout"].encode())
        elf = compile_llvm_elf(lirt, llvm_dir / f"{name}.elf", rt_o, ld, opt=True)
        t0 = time.monotonic()
        host_p = run_cmd([elf], check=False)
        host_obs = (host_p.returncode, host_p.stdout)
        x86_rc, x86_out, x86_err = run_x86(x86_run, elf)
        dt = time.monotonic() - t0
        if host_obs != expected:
            raise AssertionError(f"EmitLLVM-M1 {name} host {host_obs!r} != manifest {expected!r}")
        if (x86_rc, x86_out) != expected:
            raise AssertionError(
                f"EmitLLVM-M1 {name} x86-run ({x86_rc}, {x86_out!r}) != expected {expected!r}\n"
                f"stderr={x86_err.decode(errors='replace')[:400]}"
            )
        passed += 1
        print(f"  [PASS] EmitLLVM-M1/{name:<14s} rc={x86_rc} ({dt:.2f}s)")
    return passed


def run_m2_llvm_suite(x86_run: Path, work: Path, rt_o: Path, ld: str) -> int:
    m2_dir = ROOT / "examples/m2"
    llvm_dir = work / "llvm_m2"
    llvm_dir.mkdir()
    passed = 0
    for lirt in sorted(m2_dir.glob("*.lirt")):
        name = lirt.stem
        if name not in vm.CASES:
            continue
        allowed_rcs = {row[0] for row in vm.CASES[name][0]}
        elf = compile_llvm_elf(lirt, llvm_dir / f"{name}.elf", rt_o, ld, opt=True)
        t0 = time.monotonic()
        host_p = run_cmd([elf], check=False)
        if host_p.returncode not in allowed_rcs:
            raise AssertionError(
                f"EmitLLVM-M2 {name} host rc={host_p.returncode} not in {sorted(allowed_rcs)}"
            )
        x86_rc, x86_out, x86_err = run_x86(x86_run, elf, threads=8, timeout=180)
        dt = time.monotonic() - t0
        if x86_rc not in allowed_rcs or x86_out != b"":
            raise AssertionError(
                f"EmitLLVM-M2 {name} x86-run ({x86_rc}, {x86_out!r}) not in allowed {sorted(allowed_rcs)}\n"
                f"stderr={x86_err.decode(errors='replace')[:400]}"
            )
        passed += 1
        print(f"  [PASS] EmitLLVM-M2/{name:<18s} rc={x86_rc} in {sorted(allowed_rcs)} ({dt:.2f}s)")
    return passed


def zip_frame(mode: int, payload: bytes, param: int = 1 << 20) -> bytes:
    # 8-byte lambek-zip protocol: [mode:1, pad:3, param:u32 LE] + payload
    return struct.pack("<B3xI", mode, param) + payload


def run_zip_suite(x86_run: Path, zip_elf: Path) -> int:
    # Small representative payloads exercising stored, fixed, dynamic & overlapping LZ77 + CRC32/Adler32
    samples = [
        ("empty", b""),
        ("rle_overlap", b"A" * 64 + b"ABC" * 32 + b"Z" * 16),
        ("text_small", b"The quick brown fox jumps over the lazy dog. " * 6),
    ]
    passed = 0
    for label, raw in samples:
        for mode_enc, mode_dec, fmt in ((3, 0, "raw"), (4, 1, "zlib"), (5, 2, "gzip")):
            t0 = time.monotonic()
            # 1. Compress under x86-run and compare byte-for-byte with host lambek-zip
            enc_in = zip_frame(mode_enc, raw, 0)
            host_enc = run_cmd([zip_elf], input_bytes=enc_in)
            x86_rc, x86_enc, x86_err = run_x86(x86_run, zip_elf, stdin_bytes=enc_in, timeout=180)
            if x86_rc != 0 or x86_enc != host_enc.stdout:
                raise AssertionError(
                    f"lambek-zip compress {label}/{fmt} mismatch: rc={x86_rc} "
                    f"len={len(x86_enc)} vs host {len(host_enc.stdout)} "
                    f"stderr={x86_err.decode(errors='replace')[:400]}"
                )
            # Independent Python decode check
            if fmt == "raw":
                assert zlib.decompress(x86_enc, -15) == raw
            elif fmt == "zlib":
                assert zlib.decompress(x86_enc) == raw
            else:
                assert gzip.decompress(x86_enc) == raw

            # 2. Decompress under x86-run and verify exact recovery
            dec_in = zip_frame(mode_dec, x86_enc, 1 << 20)
            x86_drc, x86_dec, x86_derr = run_x86(x86_run, zip_elf, stdin_bytes=dec_in, timeout=180)
            dt = time.monotonic() - t0
            if x86_drc != 0 or x86_dec != raw:
                raise AssertionError(
                    f"lambek-zip decompress {label}/{fmt} mismatch: rc={x86_drc} "
                    f"len={len(x86_dec)} vs expected {len(raw)} "
                    f"stderr={x86_derr.decode(errors='replace')[:400]}"
                )
            passed += 1
            print(f"  [PASS] lambek-zip/{label}/{fmt:<4s} ({len(raw)}B -> {len(x86_enc)}B -> {len(x86_dec)}B, {dt:.2f}s)")
    return passed


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Lambek V2 x86-64 ELFs on Rattle x86-run oracle")
    ap.add_argument("--x86-run", default=None, help="Path to x86-run binary")
    ap.add_argument("--require", action="store_true", help="Fail instead of skipping if x86-run is missing")
    ap.add_argument("--lambek-zip", default=None, help="Prebuilt x86-64 lambek-zip ELF to test")
    ap.add_argument("--skip-m1", action="store_true")
    ap.add_argument("--skip-m2", action="store_true")
    ap.add_argument("--skip-zip", action="store_true")
    args = ap.parse_args()

    x86_run = find_x86_run(args.x86_run)
    if x86_run is None:
        msg = f"x86-run binary not found (checked --x86-run, $X86_RUN_BIN, {DEFAULT_X86_RUN})"
        if args.require:
            print(f"FAIL: {msg}", file=sys.stderr)
            return 1
        print(f"SKIP: {msg}")
        return 0

    ld = find_linker()
    raw_manifest = json.loads((ROOT / "examples/m1/manifest.json").read_text())
    manifest = {Path(f["file"]).stem: f for f in raw_manifest["fixtures"] if f.get("verify_ok", True)}
    totals = {}

    with tempfile.TemporaryDirectory(prefix="lambek_x86run_") as tmp:
        work = Path(tmp)
        rt_o = build_llvm_rt(work)
        if not args.skip_m1:
            print("=== Suite 1: M1 SeedX86 standalone ELFs ===")
            totals["seed_m1"] = run_m1_seed_suite(x86_run, work, manifest)
            print("=== Suite 2: M1 EmitLLVM -O3 standalone ELFs ===")
            totals["llvm_m1"] = run_m1_llvm_suite(x86_run, work, rt_o, ld, manifest)
        if not args.skip_m2:
            print("=== Suite 3: M2 multi-threaded EmitLLVM -O3 ELFs ===")
            totals["llvm_m2"] = run_m2_llvm_suite(x86_run, work, rt_o, ld)
        if not args.skip_zip:
            zip_elf: Path | None = None
            if args.lambek_zip:
                zip_elf = Path(args.lambek_zip).resolve()
            elif LAMBEK_EXTRACT.is_file():
                print("=== Building lambek-zip ELF for Suite 4 ===")
                zip_lirb = work / "lambek_zip.lirb"
                run_cmd([
                    "lake", "env", LAMBEK_EXTRACT, "--module", "LambekZip.Main",
                    "--entry", "LambekZip.Main.runMain", "--emit", "lirb", "--opt",
                    "--out", zip_lirb,
                ], cwd=ROOT)
                zip_elf = compile_llvm_elf(zip_lirb, work / "lambek_zip.elf", rt_o, ld, opt=True)
            if zip_elf is not None:
                print("=== Suite 4: lambek-zip small-corpus round-trips ===")
                totals["lambek_zip"] = run_zip_suite(x86_run, zip_elf)

    summary = ", ".join(f"{k}={v}" for k, v in totals.items())
    print(f"PASS: x86-run differential oracle ({summary})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
