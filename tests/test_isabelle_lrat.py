#!/usr/bin/env python3
"""Verify both LambekLrat entries, replay binary certificates and time the checkers.

Requires the built Isabelle session (or --thingol), Lambek tools, x86-run and
qemu-aarch64-static. Builds LLVM executables and generates a real CaDiCaL
certificate when the corresponding tools are installed.
"""
import argparse
import itertools
import os
from pathlib import Path
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
EXTRACT = BIN / "lambek_extract"
X86_RUN = ROOT / ".lake/packages/x86/x86-run"
SMOKE = "Lrat.entry_lrat_smoke"
CHECKER = "Lrat.entry_lrat"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, data=b"", code=0, timeout=120):
    p = subprocess.run(cmd, input=data, capture_output=True, cwd=ROOT, timeout=timeout)
    if p.returncode != code:
        raise RuntimeError(f"{' '.join(map(str, cmd))} returned {p.returncode}, expected {code}\n"
                           f"stdout={p.stdout!r}\nstderr={p.stderr!r}")
    return p.stdout


def export_lrat(work):
    run("isabelle", "export", "-n", "-d", ROOT / "isabelle", "-O", work,
        "-p", "2", "-x", "*:**.thingol", "LambekLrat")
    return work / "Lrat.thingol"


def check_entries(path):
    entries = re.search(r'\(entries(?:\s+\(const "[^"]+"\))+\s*\)', path.read_text())
    require(entries and sorted(re.findall(r'"([^"]+)"', entries[0])) == [CHECKER, SMOKE],
            f"{path} expected both LRAT entries")
    run(EXTRACT, "--thingol", path, "--opt", "--out", "/dev/null")
    print("PASS  Ring-0 verifyProg for both entries", flush=True)


def check_elf(elf, arch, pie):
    image = elf.read_bytes()
    machine = {"x86_64": 62, "aarch64": 183}[arch]
    require(image.startswith(b"\x7fELF\x02\x01") and
            struct.unpack_from("<HH", image, 16) == (3 if pie else 2, machine),
            f"{elf} unexpected ELF type or machine")
    phoff, = struct.unpack_from("<Q", image, 32)
    size, count = struct.unpack_from("<HH", image, 54)
    types = {struct.unpack_from("<I", image, phoff + i * size)[0] for i in range(count)}
    require(1 in types and not types.intersection({2, 3}), f"{elf} expected standalone ELF")
    kind = f"{arch} static PIE V1–V5" if pie else "clang -O3 static"
    print(f"PASS  {elf.stem} {kind}  {len(image)} bytes ({len(image)/1024:.2f} KiB)", flush=True)


def compile_entry(work, path, entry, x86, qemu, rt):
    args = [EXTRACT, "--thingol", path, "--entry", entry, "--opt"]
    lirt = work / f"{entry}.lirt"
    run(*args, "--emit", "lirt", "--out", lirt)
    if entry == SMOKE:
        lines = run(BIN / "lambek_vm", "--solo", lirt).decode().splitlines()
        require(lines[:2] == ["OUTCOME halted 0", "IO"] and "LEAKS 0" in lines,
                f"{entry} VM output {lines}")
        print(f"PASS  {entry} VM halted 0, leaks 0", flush=True)

    host = lirt.with_suffix(".x86_64")
    arm = lirt.with_suffix(".aarch64")
    for arch, elf in (("x86_64", host), ("aarch64", arm)):
        # compileNative runs verifyProg and all five validators before emitting.
        run(BIN / "lambek_native", "--arch", arch, lirt, "-o", elf)
        check_elf(elf, arch, pie=True)
    targets = {"x86_64": [host], "aarch64": [qemu, arm], "x86-run": [x86, host]}

    ll = lirt.with_suffix(".ll")
    run(*args, "--emit", "ll", "--out", ll)
    emitted = lirt.with_suffix(".backend.ll")
    run(BIN / "lambek_llvm", lirt, "--target", "x86_64", "-o", emitted)
    require(ll.read_bytes() == emitted.read_bytes(), f"{entry} LLVM emission mismatch")
    if rt:
        obj, elf = lirt.with_suffix(".o"), lirt.with_suffix(".llvm")
        run("clang", "--target=x86_64-unknown-linux-gnu", "-mcx16", "-O3", "-c", ll, "-o", obj)
        run(shutil.which("ld.lld") or "ld", "--static", "-nostdlib", "-m", "elf_x86_64",
            obj, rt, "-o", elf)
        check_elf(elf, "x86_64", pie=False)
        targets["LLVM"] = [elf]
    return targets


def frame(cnf, proof):
    # entry_lrat reads up to 2^32 bytes, parse_frame permits at most 2^32 - 1.
    require(8 + len(cnf) + len(proof) < 1 << 32, "frame exceeds parse_frame limit")
    return struct.pack("<Q", len(cnf)) + cnf + proof


def dimacs(nvars, clauses):
    rows = [f"p cnf {nvars} {len(clauses)}\n"]
    rows.extend(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
    return "".join(rows).encode("ascii")


def tokens(values):
    # Literal and ID codes share the low sign bit. Code 1 is reserved.
    out = bytearray()
    for v in values:
        x = (abs(v) << 1) | (v < 0)
        require(x < 1 << 32, "LRAT token exceeds u32")
        while x >= 128:
            out.append((x & 127) | 128)
            x >>= 7
        out.append(x)
    return bytes(out)


def add(cid, clause, hints):
    return b"a" + tokens([cid, *clause, 0, *hints, 0])


def delete(*ids):
    return b"d" + tokens([*ids, 0])


def horn(n):
    """Derive units up to the midpoint, then replay one long implication chain."""
    clauses = [(1,)] + [(-x, x + 1) for x in range(1, n)] + [(-n,)]
    proof = bytearray()
    unit = 1
    for x in range(2, n // 2 + 1):
        cid = n + x
        proof.extend(add(cid, [x], [unit, x]))
        proof.extend(delete(unit, x))
        unit = cid
    proof.extend(add(unit + 1, [], [unit, *range(n // 2 + 1, n + 2)]))
    return dimacs(n, clauses), bytes(proof)


def pigeonhole(holes):
    """Refute PHP(h+1,h) by resolving the tree of partial injections bottom up."""
    rows = [range(i * holes + 1, (i + 1) * holes + 1) for i in range(holes + 1)]
    clauses = list(rows)
    collision = {}
    for column in zip(*rows):
        for a, b in itertools.combinations(column, 2):
            clauses.append((-a, -b))
            collision[a, b] = len(clauses)

    proof = bytearray()
    ids = itertools.count(len(clauses) + 1)

    def refute(prefix):
        # Assume the prefix. Each occupied hole is excluded by a binary
        # clause, each free one by its child's learned clause. The next
        # pigeon's positive clause then conflicts. The root learns [].
        i = len(prefix)
        hints = []
        for h, x in enumerate(rows[i]):
            if h in prefix:
                hints.append(collision[prefix[h], x])
            else:
                hints.append(refute({**prefix, h: x}))
        cid = next(ids)
        proof.extend(add(cid, [-x for x in prefix.values()], [*hints, i + 1]))
        return cid

    refute({})
    return dimacs(holes * (holes + 1), clauses), bytes(proof)


def small_cases():
    cnf = dimacs(2, [(1,), (-1, 2), (-2,)])
    unit = add(4, [2], [1, 2])
    end = add(5, [], [4, 3])
    rup = unit + end
    valid = frame(cnf, rup)
    yield "RUP chain", valid, 0
    yield "DIMACS comments and CRLF", frame(b"c chain\r\n" + cnf.replace(b"\n", b"\r\n"), rup), 0

    # Delete one occurrence of -1 and introduce the fresh unit 65. For
    # pivot 1, both surviving candidates must be visited in ID order.
    # Assuming 2 false forces opposite signs of 3, and likewise 4 and 5.
    rat_cnf = dimacs(7, [(-1, 2), (2, 3), (2, -3), (-1, 4), (4, 5), (4, -5),
                         (-2, -4), (-1, 7)])

    def rat(hints):
        prefix = delete(8) + add(64, [65], [])
        pivot = add(99, [1], [64, *hints])
        suffix = delete(2, 3, 5, 6, 64) + add(100, [], [99, 1, 4, 7])
        return frame(rat_cnf, prefix + pivot + suffix)

    yield "RAT fresh pivot, sparse IDs, deletion", rat([-1, 2, 3, -4, 5, 6]), 0
    yield "RAT missing candidate", rat([-1, 2, 3]), 1
    yield "RAT broken chain", rat([-1, 2, -4, 5, 6]), 1
    yield "RAT reversed candidates", rat([-4, 5, 6, -1, 2, 3]), 1
    yield "SAT bogus empty clause", frame(dimacs(1, [(1,)]), add(2, [], [1])), 1
    yield "RUP missing hint", frame(cnf, unit + add(5, [], [4])), 1
    flipped = bytearray(rup)
    flipped[2] ^= 1  # first derived literal, +2 becomes -2
    yield "RUP flipped sign", frame(cnf, flipped), 1
    yield "RUP deleted hint", frame(cnf, unit + delete(4) + end), 1
    yield "RUP missing empty clause", frame(cnf, unit), 1
    yield "addition after empty clause", frame(cnf, rup + add(6, [], [4, 3])), 1
    yield "truncated LEB128", frame(cnf, unit + b"a\x80"), 1
    yield "nonminimal LEB128", frame(cnf, b"a\x88\x00" + rup[2:]), 1
    yield "overflowing LEB128", frame(cnf, b"a\x88\x80\x80\x80\x10" + rup[2:]), 1
    yield "LRAT negative zero", frame(cnf, b"a\x08\x01" + rup[3:]), 1
    yield "truncated frame header", valid[:7], 1
    yield "oversized CNF length", struct.pack("<Q", len(valid) + 1) + valid[8:], 1
    yield "bad DIMACS header", frame(cnf.replace(b"cnf", b"cnx"), rup), 1
    yield "DIMACS negative zero", frame(cnf.replace(b"1 0", b"1 -0", 1), rup), 1
    yield "DIMACS variable out of range", frame(cnf.replace(b"cnf 2", b"cnf 1"), rup), 1


def find_cadical():
    version = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    toolchains = Path.home() / ".elan/toolchains"
    for path in itertools.chain([toolchains / version / "bin/cadical", shutil.which("cadical")],
                                (ROOT / ".lake").rglob("cadical"), toolchains.glob("*/bin/cadical")):
        if path and Path(path).is_file() and os.access(path, os.X_OK):
            return Path(path)
    return None


def solve(cadical, work, cnf):
    source, output = work / "php.cnf", work / "php.lrat"
    source.write_bytes(cnf)
    run(cadical, "--lrat", "--binary", "-q", source, output, code=20)
    proof = output.read_bytes()
    require(proof.startswith((b"a", b"d")), "expected binary LRAT from CaDiCaL")
    return proof


def verify(targets, name, data, code):
    for target, cmd in targets.items():
        try:
            out = run(*cmd, data=data, code=code, timeout=300 if target == "x86-run" else 30)
            require(not out, f"unexpected stdout {out!r}")
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
            raise RuntimeError(f"{name} on {target} ({len(data)} bytes)\n{exc}") from exc
    print(f"PASS  {name:<38} exit {code}  {', '.join(targets)}", flush=True)


def benchmark(targets, cadical, work, cnf, proof):
    data = frame(cnf, proof)
    print(f"BENCH  {cnf.splitlines()[0].decode()}, {len(proof)} proof bytes, "
          f"{len(data)} framed bytes, median of 5 wall-clock runs including launch and I/O")
    commands = {key: (targets[key], data, 0) for key in ("x86_64", "LLVM") if key in targets}
    if cadical:
        # CaDiCaL checks its own derivation internally. It cannot replay an
        # external proof, so report its solve + check time separately.
        source = work / "bench.cnf"
        source.write_bytes(cnf)
        cmd = [cadical, "--lrat", "--binary", "--check", "--checkproof=2", "-q",
               source, work / "bench.lrat"]
        commands["CaDiCaL solve + internal LRAT check"] = (cmd, b"", 20)
    times = {key: [] for key in commands}
    for _ in range(5):
        for key, (cmd, stdin, code) in commands.items():
            start = time.perf_counter_ns()
            run(*cmd, data=stdin, code=code)
            times[key].append(time.perf_counter_ns() - start)
    for key, samples in times.items():
        print(f"  {key:<36} {statistics.median(samples)/1e6:.3f} ms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thingol", type=Path, help="existing Lrat.thingol export")
    opts = parser.parse_args()
    runner = X86_RUN if X86_RUN.is_file() else X86_RUN / ".lake/build/bin/x86-run"
    x86 = Path(os.environ.get("X86_RUN_BIN", runner)).resolve()
    qemu = shutil.which("qemu-aarch64-static")
    require(x86.is_file() and os.access(x86, os.X_OK), f"missing x86-run at {x86}")
    require(qemu, "missing qemu-aarch64-static")
    cadical = find_cadical()
    clang = shutil.which("clang")
    print(f"x86-run={x86}, qemu={qemu}, clang={clang}, cadical={cadical}", flush=True)
    with tempfile.TemporaryDirectory(prefix="lambek_lrat_") as tmp:
        work = Path(tmp)
        path = opts.thingol.resolve() if opts.thingol else export_lrat(work)
        check_entries(path)
        rt = None
        if clang:
            rt = work / "llvm_rt_x86_64.o"
            run(clang, "--target=x86_64-unknown-linux-gnu", "-c",
                ROOT / "runtime/llvm_rt_x86_64.s", "-o", rt)
        smoke = compile_entry(work, path, SMOKE, x86, qemu, rt)
        verify(smoke, SMOKE, b"", 0)
        targets = compile_entry(work, path, CHECKER, x86, qemu, rt)
        for name, data, code in small_cases():
            verify(targets, name, data, code)
        for n in (64, 512):
            verify(targets, f"Horn {n + 1} clauses", frame(*horn(n)), 0)
        for h in (3, 4):
            verify(targets, f"PHP({h+1},{h}) resolution", frame(*pigeonhole(h)), 0)
        if cadical:
            cnf, _ = pigeonhole(5)
            proof = solve(cadical, work, cnf)
            verify(targets, f"CaDiCaL PHP(6,5) {len(proof)} bytes", frame(cnf, proof), 0)
            verify(targets, "CaDiCaL truncated proof", frame(cnf, proof[:-1]), 1)

        # This large case crosses the 64 KiB stdin chunk boundary and
        # exercises three-byte LEB128 for both learned literals and IDs.
        large = {key: cmd for key, cmd in targets.items() if key != "x86-run"}
        cnf, proof = horn(32768)
        verify(large, "Horn 32769 clauses", frame(cnf, proof), 0)
        benchmark(large, cadical, work, cnf, proof)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
