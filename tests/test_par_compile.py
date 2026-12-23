#!/usr/bin/env python3
"""Check native parallel compilation against the serial pipeline and SelfHost.

Run on Linux x86-64. Use --check-scaling on an idle benchmark machine to
enforce the wall-time targets. All runs check parity and report peak RSS.
"""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import time

from test_g5_ddc import BIN, CORPUS, ROOT, fixtures, identical, sha
from test_selfhost import ARCHES, LAKE, MODULE, RSS_LIMIT_MIB, TARGETS, extract, run


def native(src, arch, mode, jobs, out):
    cmd = [BIN / "lambek_native", "--arch", arch, mode, "-j", str(jobs), src, "-o", out]
    start = time.monotonic()
    with subprocess.Popen(cmd, cwd=ROOT, env={**os.environ, "LEAN_NUM_THREADS": "1"}) as proc:
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    elapsed = time.monotonic() - start
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    return elapsed, usage.ru_maxrss / 1024


def check(compiler, src, arch, mode):
    label = f"{src.stem} {arch} {mode}"
    out = src.parent / "image"
    if compiler is not None:
        flags = 3 if mode == "--opt" else 2  # symbol table on in both modes
        packet = bytes((TARGETS.index(arch), flags)) + src.read_bytes()
        reference = run(compiler, data=packet, limit_mib=RSS_LIMIT_MIB)
    times = {}
    for jobs in (1, 2, 4, 8):
        elapsed, rss = native(src, arch, mode, jobs, out)
        times[jobs] = elapsed
        image = out.read_bytes()
        if jobs == 1:
            serial = image
            digest = (identical(f"{label} SelfHost vs -j 1", reference, serial)
                      if compiler is not None else sha(serial))
        else:
            identical(f"{label} -j 1 vs -j {jobs}", serial, image)
        if src.stem.startswith("Lambek"):
            print(f"{label} -j {jobs}  {elapsed:.3f}s  {rss:.1f} MiB  "
                  f"{times[1]/elapsed:.2f}x", flush=True)
    if (src.stem, arch, mode) == ("LambekZip", "x86_64", "--opt"):
        run(BIN / "lambek", "build", "--ir", src, "--target", arch, mode,
            "--jobs", "4", "-o", out)
        identical(f"{label} lambek build --jobs 4", serial, out.read_bytes())
    sources = "SelfHost and " if compiler is not None else ""
    print(f"PASS {label} {sources}-j 1/2/4/8  sha256 {digest}", flush=True)
    return times


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true",
                        help="M1 and LambekZip on x86-64, comparing SelfHost only with --lambekc")
    parser.add_argument("--lambekc", type=Path, help="reuse a local x86-64 SelfHost compiler")
    parser.add_argument("--check-scaling", action="store_true")
    args = parser.parse_args()
    apps = ("LambekZip",) if args.quick else ("LambekZip", "LambekKernel")
    arches = ("x86_64",) if args.quick else ARCHES
    targets = ["lambek_native", "lambek", "lambek_extract", *(app + ".Main" for app in apps)]
    if not args.quick and not args.lambekc:
        targets.append(MODULE)
    subprocess.run([*LAKE, *targets], cwd=ROOT, check=True)
    misses = []
    with tempfile.TemporaryDirectory(prefix="lambek-par-") as tmp:
        work = Path(tmp)
        if args.lambekc:
            compiler = args.lambekc.resolve()
        elif args.quick:
            compiler = None
            print("QUICK (serial reference, SelfHost skipped)", flush=True)
        else:
            compiler = work / "lambekc"
            src = extract(MODULE, work / "lambekc.lirb")
            run(BIN / "lambek_native", "-j", "1", "--no-opt", src, "-o", compiler,
                label="bootstrap SelfHost")
        for filename in fixtures():
            src = work / Path(filename).with_suffix(".lirb")
            run(BIN / "lambek", "convert", CORPUS / filename, "-o", src)
            for arch in arches:
                for mode in ("--opt", "--no-opt"):
                    check(compiler, src, arch, mode)
        for app in apps:
            src = extract(app + ".Main", work / (app + ".lirb"))
            times = check(compiler, src, "x86_64", "--opt")
            for jobs, target in ((4, 2.5), (8, 3.2)):
                speedup = times[1] / times[jobs]
                if speedup < target:
                    misses.append(f"{app} -j {jobs} achieved {speedup:.2f}x, target {target}x")
            if app == "LambekZip":
                check(compiler, src, "x86_64", "--no-opt")
                if not args.quick:
                    for mode in ("--opt", "--no-opt"):
                        check(compiler, src, "aarch64", mode)
    if misses:
        print("\n".join(misses))
        if args.check_scaling:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
