#!/usr/bin/env python3
"""End-to-end macOS ARM64 (arm64-darwin) verification for Lambek.

Tests both `--backend llvm --target arm64-darwin` and Ring-0 verified zero-LLVM
`--backend native --target arm64-darwin` (MachO64A64 + runtime/llvm_rt_darwin_arm64.c)
across all 25 M1/M2/M2-HW fixtures, `--emit-obj`, and LambekZip round-trips.
"""
import glob
import os
import platform
import struct
import subprocess
import sys
import tempfile
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LAMBEK = os.path.join(ROOT, ".lake", "build", "bin", "lambek")


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def test_fixtures(td):
    fixtures = sorted(
        glob.glob(os.path.join(ROOT, "examples", "m1", "*.lirt"))
        + glob.glob(os.path.join(ROOT, "examples", "m2", "*.lirt"))
        + glob.glob(os.path.join(ROOT, "examples", "m2_hw", "*.lirt"))
    )
    assert len(fixtures) == 25, f"expected 25 fixtures, got {len(fixtures)}"
    for f in fixtures:
        name = os.path.basename(f)[:-4]
        bin_l = os.path.join(td, f"{name}_llvm")
        bin_n = os.path.join(td, f"{name}_nat")
        r1 = run([LAMBEK, "build", "--ir", f, "--backend", "llvm", "--target", "arm64-darwin", "-o", bin_l])
        assert r1.returncode == 0, f"LLVM build failed for {name}: {r1.stderr}"
        assert "warning:" not in r1.stderr.lower(), f"LLVM warning on {name}: {r1.stderr}"
        r2 = run([LAMBEK, "build", "--ir", f, "--backend", "native", "--target", "arm64-darwin", "-o", bin_n])
        assert r2.returncode == 0, f"Native Mach-O build failed for {name}: {r2.stderr}"
        el = run([bin_l], timeout=15)
        en = run([bin_n], timeout=15)
        assert el.returncode == en.returncode, f"exit mismatch {name}: llvm={el.returncode} nat={en.returncode}"
        if name == "sb_relaxed_hw":
            # Relaxed store-buffering litmus count is hardware-nondeterministic.
            vl = int(el.stdout.strip())
            vn = int(en.stdout.strip())
            assert 0 <= vl <= 2000 and 0 <= vn <= 2000, f"bad litmus count: {vl}, {vn}"
        else:
            assert el.stdout == en.stdout, f"stdout mismatch {name}: llvm={el.stdout!r} nat={en.stdout!r}"
    # Verify --emit-obj produces a valid Mach-O 64-bit relocatable object (0xfeedfacf, MH_OBJECT=1).
    obj_path = os.path.join(td, "vtable.o")
    r3 = run([LAMBEK, "build", "--ir", os.path.join(ROOT, "examples", "m1", "vtable.lirt"),
              "--backend", "native", "--target", "arm64-darwin", "--emit-obj", "-o", obj_path])
    assert r3.returncode == 0, f"--emit-obj failed: {r3.stderr}"
    hdr = open(obj_path, "rb").read(16)
    magic, cputype, _, filetype = struct.unpack("<IIII", hdr)
    assert magic == 0xfeedfacf and cputype == 0x0100000c and filetype == 1, f"bad Mach-O header: {hdr.hex()}"
    print(f"OK: 25/25 fixtures + --emit-obj Mach-O header passed (LLVM == Ring-0 Native Mach-O, 0 warnings)")


def test_zip(td):
    bin_l = os.path.join(td, "zip_llvm")
    bin_n = os.path.join(td, "zip_nat")
    for backend, out in (("llvm", bin_l), ("native", bin_n)):
        r = run([LAMBEK, "build", "--module", "LambekZip.Main", "--entry", "LambekZip.Main.runMain",
                 "--backend", backend, "--target", "arm64-darwin", "-o", out])
        assert r.returncode == 0, f"LambekZip {backend} build failed: {r.stderr}"
    payload = (b"Lambek arm64-darwin verified DEFLATE test! " * 600 + bytes(range(256)) * 12)
    for fmt, wbits, dec_mode, enc_mode in (
        ("raw", -15, 0, 3),
        ("zlib", 15, 1, 4),
        ("gzip", 31, 2, 5),
    ):
        co = zlib.compressobj(6, zlib.DEFLATED, wbits)
        comp = co.compress(payload) + co.flush()
        for label, binp in (("llvm", bin_l), ("native", bin_n)):
            dec = subprocess.check_output([binp], input=struct.pack("<II", dec_mode, 0) + comp)
            assert dec == payload, f"{label} {fmt} decode mismatch"
            enc = subprocess.check_output([binp], input=struct.pack("<II", enc_mode, 6) + payload)
            assert zlib.decompress(enc, wbits) == payload, f"{label} {fmt} encode mismatch"
            self_dec = subprocess.check_output([binp], input=struct.pack("<II", dec_mode, 0) + enc)
            assert self_dec == payload, f"{label} {fmt} self round-trip mismatch"
    print("OK: LambekZip raw/zlib/gzip decode+encode+self passed on both LLVM and Ring-0 Native Mach-O")


def main():
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        print(f"SKIP: test_macos_arm64.py requires Darwin arm64 (got {platform.system()}/{platform.machine()})")
        return 0
    assert os.path.exists(LAMBEK), f"missing {LAMBEK}; run `lake build lambek`"
    with tempfile.TemporaryDirectory() as td:
        test_fixtures(td)
        test_zip(td)
    return 0


if __name__ == "__main__":
    sys.exit(main())
