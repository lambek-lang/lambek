#!/usr/bin/env python3
"""Verify forest chase across Lean, Isabelle and LambekLang on Linux x86-64.

Requires built lambek_extract, lambek_lang, lambek, lambek_vm and
lambek-kernel-olean-native, clang, objdump and a built LambekForest session
or --thingol FILE. G-L2 binds each extracted program and its ordered plan
to a constructive ForestChaseCert theorem before certified code generation.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import os
from pathlib import Path
import re
import shlex
import shutil
from statistics import median
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
EXAMPLE = ROOT / "examples/forest_chase"
LBK = EXAMPLE / "forest_chase.lbk"
LANG = BIN / "lambek_lang"
LAMBEK = BIN / "lambek"
NATIVE_KERNEL = BIN / "lambek-kernel-olean-native"
LLVM_KERNEL = BIN / "lambek-kernel-olean-llvm"
CERT = "ForestChaseCert"
BACKENDS = {"native": "lambek_native", "llvm": "clang -O2"}
GOLDEN = 20912
BENCH_GOLDEN = 2973856000
INNER = (0, 0, 1) + (0,) * 12 + (1,)
OPT_SITES = (
    (4, INNER + (0, 1), 0),
    (4, INNER + (0,) * 10 + (1,), 0),
    (5, (0,) * 14 + (1,), 0),
    (5, (0,) * 24 + (1,), 0),
)
LBK_SITES = ((2, (0, 0), 0),)


@dataclass(frozen=True)
class Frontend:
    key: str
    label: str
    entry: str
    bench: str
    chase: str

    def stem(self, bench):
        return f"{self.key}_forest{'_bench' if bench else ''}"

    @property
    def sites(self):
        return LBK_SITES if self.key == "lbk" else OPT_SITES


FRONTENDS = (
    Frontend("lean", "Lean 4", "ForestChase.entry", "ForestChase.benchEntry",
             "&ForestChase.chaseRoot"),
    Frontend("isa", "Isabelle/HOL", "ForestChase.entry_forest_chase",
             "ForestChase.entry_forest_bench", "&ForestChase.chase_root"),
    Frontend("lbk", ".lbk", "main", "bench_main", "&forest_chase.chase_root"),
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*args, code=0, diagnostic=None, timeout=None):
    if timeout is None:
        timeout = 600 if "--cert-decl" in args else 180
    p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    if p.returncode != code or (diagnostic and diagnostic not in p.stderr):
        expected = f"exit {code}" + (f" with {diagnostic!r}" if diagnostic else "")
        raise RuntimeError(f"{shlex.join(map(str, args))} expected {expected}, got "
                           f"{p.returncode}\nstdout: {p.stdout}\nstderr: {p.stderr}")
    return p.stdout


def export_forest(work):
    require(shutil.which("isabelle"), "isabelle unavailable, supply --thingol ForestChase.thingol")
    run("isabelle", "export", "-n", "-d", ROOT / "isabelle", "-O", work, "-p", "2",
        "-x", "LambekForest.ForestChase:code/ForestChase.thingol", "LambekForest")
    return work / "ForestChase.thingol"


def audit(work, bundle_kernel):
    prefix = Path(run("lean", "--print-prefix").strip())
    paths = os.pathsep.join(map(str, (work, ROOT / ".lake/build/lib/lean", prefix / "lib/lean")))
    os.environ["LEAN_PATH"] = paths
    # Lean 4.38 defines WellFounded.fixF via Classical.choice (Acc has no large elim),
    # so LambekSpec's sparse matchers / Nat.land require standard Lean axioms (std).
    kernel = [NATIVE_KERNEL, "--threads", "8", "--policy", "std", "--olean-path", paths]
    constructive_kernel = [NATIVE_KERNEL, "--threads", "8", "--policy", "constructive", "--olean-path", paths]
    for module in ("ForestChaseElab", CERT):
        run("lean", "-DwarningAsError=true", "-R", EXAMPLE,
            "-o", work / f"{module}.olean", EXAMPLE / f"{module}.lean", timeout=900)
    result = run(*kernel, "--bench", CERT, timeout=600)
    require(re.fullmatch(r"[1-9]\d*\s+[1-9]\d*\s*", result), f"invalid kernel stats {result!r}")
    bad = work / "BadClassical.lean"
    bad.write_text("noncomputable def bad (h : Nonempty Nat) : Nat := Classical.choice h\n")
    run("lean", "-R", work, "-o", bad.with_suffix(".olean"), bad)
    run(*constructive_kernel, bad.stem, code=1)
    bad_ax = work / "BadAxiom.lean"
    bad_ax.write_text("axiom badAx : Prop\ntheorem bad : badAx := by exact badAx\n")
    run("lean", "-R", work, "-o", bad_ax.with_suffix(".olean"), bad_ax)
    run(*kernel, bad_ax.stem, code=1)
    print(f"PASS  {CERT} under std with native kernel ({result.split()[1]} declarations), "
          "Classical.choice rejected under constructive, custom axiom rejected under std", flush=True)
    print(f"Per-bundle kernel: {bundle_kernel.name}", flush=True)
    return ["--kernel-bin", bundle_kernel, "--cert-policy", "std",
            "--kernel-threads", "4", "--olean-path", paths]


def certificate_root(work, front, bench):
    """After the full audit, root each build at the requested theorem's closure.

    The driver still binds --cert-decl to the original ForestChaseCert theorem.
    This import lets the kernel skip the other five bundles on repeated builds.
    """
    stem = front.stem(bench)
    module = f"Audit_{stem}"
    src = work / f"{module}.lean"
    prog = front.key + ("Bench" if bench else "Forest")
    sites = "lbkSites" if front.key == "lbk" else "optSites"
    src.write_text(f"import {CERT}\n"
                   f"theorem selected : LambekProof.ClosedDeadArmBundle {CERT}.{prog} "
                   f"{CERT}.{sites} := {CERT}.{stem}_cert\n")
    run("lean", "-DwarningAsError=true", "-R", work, "-o", src.with_suffix(".olean"), src)
    return ["--cert-mod", module]


def identical(original, other):
    a, b = original.read_bytes(), other.read_bytes()
    if a != b:
        i = next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))
        raise ValueError(f"{original.name} != {other.name} at byte {i}, "
                         f"{a[i:i+48]!r} != {b[i:i+48]!r}")


def check_format(work, original_lirt):
    expanded = work / "forest_chase.lbkc"
    clean = work / "forest_chase_clean.lbk"
    for src, fmt, dest in [(LBK, "expand", expanded), (expanded, "clean", clean),
                           (clean, None, None)]:
        result = run(LANG, src, "--check-erasure")
        require(result.strip() == "PASS", f"{src.name} erasure returned {result!r}")
        if fmt:
            run(LANG, src, "--fmt", fmt, "-o", dest)
        if src != LBK:
            lirt = src.with_suffix(".lirt")
            run(LANG, src, "--entry", "main", "--emit", "lirt", "-o", lirt)
            identical(original_lirt, lirt)
    print("PASS  two-stage erasure and byte-identical original, expanded and cleaned LIRT")


def extract(work, front, thingol, bench):
    entry = front.bench if bench else front.entry
    lirt = work / f"{front.stem(bench)}.lirt"
    binary = lirt.with_suffix(".lirb")
    if front.key == "lbk":
        plan = lirt.with_suffix(".plan")
        args = [LANG, LBK, "--entry", entry]
        run(*args, "--emit", "lirt", "-o", lirt, "--emit-plan", plan)
        run(*args, "--emit", "lirb", "-o", binary)
    else:
        plan = EXAMPLE / f"{front.key}_forest.plan"
        source = (["--thingol", thingol] if front.key == "isa"
                  else ["--file", EXAMPLE / "ForestChase.lean"])
        args = [BIN / "lambek_extract", *source, "--entry", entry, "--opt"]
        run(*args, "--emit", "lirt", "--out", lirt)
        run(*args, "--emit", "lirb", "--out", binary)

    expected = [[str(fid), ",".join(map(str, path)), str(arm)] for fid, path, arm in front.sites]
    sites = [line.partition("#")[0].split() for line in plan.read_text().splitlines()]
    require([site for site in sites if site] == expected,
            f"{plan.name} expected {expected}, got {sites}")
    text = lirt.read_text()
    names = re.findall(r"^fn \S+ ([^\s=]+)", text, re.M)
    require(front.chase in names, f"{lirt.name} missing {front.chase}, got {names}")
    if bench:
        constants = re.findall(r"\bconst\.u64 (\d+)\b", text)
        require("4096" in constants and "2000" in constants,
                f"{lirt.name} expected N=4096 and 2000 rounds, got {constants}")
    run(LAMBEK, "verify", lirt)
    # Compare named output against direct binary emission before checking
    # the exact canonical program to which the certificate is bound.
    encoded = lirt.with_suffix(".converted.lirb")
    run(LAMBEK, "convert", lirt, "-o", encoded)
    identical(binary, encoded)
    converted = lirt.with_suffix(".converted.lirt")
    run(LAMBEK, "convert", binary, "-o", converted)
    identical(EXAMPLE / lirt.name, converted)
    if not bench:
        vm = run(BIN / "lambek_vm", "--solo", lirt)
        lines = [s for s in vm.splitlines() if s.startswith(("OUTCOME", "LEAKS"))]
        require(lines == [f"OUTCOME halted {GOLDEN}", "LEAKS 0"], f"{lirt.name} Solo\n{vm}")
    print(f"PASS  {entry} named LIRT round-trip" +
          ("" if bench else f", Solo halted {GOLDEN}, leaks 0"), flush=True)
    return lirt, plan


def build_args(lirt, backend):
    args = [LAMBEK, "build", "--ir", lirt, "--no-opt", "--target", "x86_64", "--backend", backend]
    if backend == "llvm":
        args.extend(["--opt-level", "O2", "--runtime-dir", ROOT / "runtime"])
    return args


def reject_tampered(lirt, plan, cert_decl, cert):
    rows = [line.partition("#")[0].strip() for line in plan.read_text().splitlines()]
    first, *rest = [row for row in rows if row]
    fid, path, arm = first.split()
    bad_arm = lirt.with_suffix(".bad_arm.plan")
    bad_path = lirt.with_suffix(".bad_path.plan")
    bad_arm.write_text("\n".join([f"{fid} {path} 9", *rest]) + "\n")
    bad_path.write_text("\n".join([f"{fid} {path},0 {arm}", *rest]) + "\n")

    bad_lirt = lirt.with_suffix(".bad_lirt.lirt")
    original = lirt.read_bytes()
    changed = original.replace(b"const.u64 64 ", b"const.u64 65 ", 1)
    require(changed != original, f"{lirt.name} missing constant for one-byte change")
    bad_lirt.write_bytes(changed)
    run(LAMBEK, "verify", bad_lirt)

    def reject(label, program, sites, backend):
        out = lirt.with_suffix(f".{label}.{backend}")
        run(*build_args(program, backend), "--cert-plan", sites, "--cert-decl", cert_decl,
            *cert, "-o", out, code=1, diagnostic=f"kernel rejected {cert_decl} (exit 1)")
        require(not out.exists(), f"{backend} left output after rejecting {label}")

    cases = [("bad_arm", lirt, bad_arm), ("bad_path", lirt, bad_path), ("bad_lirt", bad_lirt, plan)]
    with ThreadPoolExecutor(max_workers=2) as pool:
        checks = [pool.submit(reject, *case, backend) for case in cases for backend in BACKENDS]
        for check in checks:
            check.result()
    for label, _, _ in cases:
        print(f"PASS  {label} kernel rejected {cert_decl} on native and LLVM, no output", flush=True)


def check_ir(ll, front, certified):
    text = ll.read_text()
    for fid, loads in Counter(site[0] for site in front.sites).items():
        match = re.search(rf"^define [^\n]*@fn_{fid}\(.*?^}}", text, re.M | re.S)
        require(match, f"{ll.name} missing definition of @fn_{fid}")
        body = match[0]
        # The two sumRoots loop tests feed switches. Only the buffer checks
        # branch directly on the result of the unsigned comparison.
        comparisons = re.findall(r"(%[\w.]+) = icmp ult i64\b", body)
        guards = [v for v in comparisons if f"br i1 {v}," in body]
        require(body.count("load i32") == loads
                and len(guards) == (0 if certified else loads)
                and body.count("icmp u") == len(guards) + (2 if fid == 4 else 0),
                f"{ll.name} unexpected fn_{fid} chase loads or bounds comparisons\n{body}")


def check_asm(elf, backend, front, n, certified):
    dump = run("objdump", "-d", "--no-show-raw-insn", elf)
    symbols = re.findall(r"^[0-9a-f]+ <(fn_\d+|lambek_entry)>:\n(.*?)(?=^[0-9a-f]+ <|\Z)",
                         dump, re.M | re.S)
    # Find chase bodies by their indexed U32 loads, even after inlining.
    load = re.compile(r"\bmovl?\s+\(%\w+,%\w+,4\),%")
    chase = {name: body for name, body in symbols if load.search(body)}
    expected = Counter(f"fn_{site[0]}" for site in front.sites)
    if backend == "native":
        require(chase.keys() == expected.keys(), f"{elf.name} unexpected chase bodies {list(chase)}")
    else:
        require(chase, f"{elf.name} missing LLVM chase loads")

    total = compares = 0
    for name, body in chase.items():
        insns = re.findall(r"^\s*([0-9a-f]+):\s+(.+)$", body, re.M)
        compares += sum(op.startswith("cmp") for _, op in insns)
        jumps = []
        saw_fill = False
        for i, (pc, op) in enumerate(insns):
            jump, *args = op.split()
            if jump not in ("ja", "jae", "jb", "jbe"):
                continue
            cmp = insns[i - 1][1] if i else ""
            if backend == "llvm":
                detail = f"{elf.name} {name} unexpected {jump} at {pc} after {cmp}\n{body}"
                match = re.fullmatch(r"cmp[lq]?\s+(\$0x[0-9a-f]+|%\w+),%\w+", cmp)
                require(match, detail)
                limit = match[1]
                if jump == "jb":
                    # Inlined fillForest advances four elements per iteration.
                    # A bounds check can also jump backward.
                    require(name == "fn_0" and not saw_fill and limit == f"${n - 4:#x}"
                            and int(insns[0][0], 16) <= int(args[0], 16) < int(pc, 16), detail)
                    saw_fill = True
                    continue
                require((jump == "ja" and limit == f"${n - 1:#x}")
                        or (jump == "jae" and (limit == f"${n:#x}" or limit.startswith("%"))),
                        detail)
            jumps.append((cmp, jump))
        detail = f"{elf.name} {name} unexpected unsigned branches {jumps}\n{body}"
        if backend == "native" and name == "fn_4":
            # The outer loop compares against its count argument at entry and backedge.
            outer = [(cmp, jump) for cmp, jump in jumps if re.match(r"cmp\w*\s+%r8,", cmp)]
            require([jump for _, jump in outer] == ["jae", "jb"], detail)
            jumps = [pair for pair in jumps if pair not in outer]
        loads = len(load.findall(body))
        if backend == "native":
            require(loads == expected[name], detail)
            for cmp, jump in jumps:
                require(jump == "jae" and cmp.startswith("cmp"), detail)
        require(len(jumps) == (0 if certified else loads), detail)
        total += len(jumps)
    if backend == "llvm":
        bounds = 0 if certified else 2
        require(total == bounds, f"{elf.name} expected {bounds} bounds branches, got {total}")
    return total, compares


def build_pair(front, backend, lirt, plan, cert, bench):
    cert_decl = f"{CERT}.{front.stem(bench)}_cert"
    pair, counts, compares = [], [], []
    for mode in ("baseline", "certified") if cert is not None else ("baseline",):
        certified = mode == "certified"
        elf = lirt.with_suffix(f".{backend}.{mode}")
        args = build_args(lirt, backend)
        if certified:
            args.extend(["--cert-plan", plan, "--cert-decl", cert_decl, *cert])
        if backend == "llvm":
            ll = elf.with_name(elf.name + ".ll")
            run(*args, "--emit-ll", "-o", ll)
            check_ir(ll, front, certified)
        run(*args, "-o", elf)
        header = elf.read_bytes()[:20]
        require(header.startswith(b"\x7fELF\x02\x01") and header[18:20] == b"\x3e\x00",
                f"{elf.name} expected ELF64 x86-64, got {header!r}")
        run(elf, code=(BENCH_GOLDEN if bench else GOLDEN) & 0xff)
        guards, cmps = check_asm(elf, backend, front, 4096 if bench else 64, certified)
        pair.append(elf)
        counts.append(guards)
        compares.append(cmps)
    if cert is None:
        print(f"PASS  {lirt.name} {BACKENDS[backend]} baseline, {counts[0]} bounds branches",
              flush=True)
        return pair, counts
    if backend == "native":
        require(compares[0] > compares[1], f"{lirt.name} native cmp count did not drop {compares}")
    print(f"PASS  {lirt.name} {BACKENDS[backend]} both exits, bounds branches "
          f"{counts[0]} -> {counts[1]}", flush=True)
    return pair, counts


def benchmark(rows, runs):
    order = [exe for _, _, pair, _ in rows for exe in pair]
    samples = {exe: [] for exe in order}
    for _ in range(runs):
        for exe in order:
            start = time.perf_counter_ns()
            run(exe, code=BENCH_GOLDEN & 0xff)
            samples[exe].append((time.perf_counter_ns() - start) / 1e6)
        order = order[1:] + order[:1]
    print(f"\nForest chase, N=4096, 2000 rounds, medians of {runs} runs")
    print("| Frontend | Backend | Baseline ms | Certified ms | Speedup | Bounds branches |")
    print("|:---------|:--------|------------:|-------------:|--------:|----------------:|")
    for front, backend, pair, counts in rows:
        base, cert = (median(samples[exe]) for exe in pair)
        print(f"| {front.label} | {BACKENDS[backend]} | {base:.3f} | {cert:.3f} | "
              f"{(base / cert - 1) * 100:+.1f}% | {counts[0]} -> {counts[1]} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=5, help="timed runs per ELF (default 5)")
    parser.add_argument("--skip-bench", action="store_true", help="skip benchmark builds and timings")
    parser.add_argument("--thingol", type=Path, help="existing ForestChase.thingol export")
    parser.add_argument("--asm-only", action="store_true",
                        help="check extraction and baseline IR/assembly without kernel audits or timings")
    parser.add_argument("--kernel", choices=("native", "llvm"),
                        help="force the per-bundle kernel (default LLVM if built, otherwise native)")
    opts = parser.parse_args()
    if opts.runs < 1:
        parser.error("--runs must be positive")
    if opts.asm_only and (opts.kernel or opts.skip_bench):
        parser.error("--asm-only checks all six baselines and cannot use --kernel or --skip-bench")
    bundle_kernel = LLVM_KERNEL if opts.kernel == "llvm" or (
        opts.kernel is None and LLVM_KERNEL.is_file()) else NATIVE_KERNEL
    if not opts.asm_only and not bundle_kernel.is_file():
        parser.error(f"missing {bundle_kernel}")
    with tempfile.TemporaryDirectory(prefix="lambek_forest_chase_") as tmp:
        work = Path(tmp).resolve()
        os.environ.update(TMPDIR=str(work), LEAN_NUM_THREADS="1")
        if opts.asm_only:
            print("ASM-ONLY (kernel audits skipped)", flush=True)
        else:
            kernel = audit(work, bundle_kernel)
        thingol = opts.thingol.resolve() if opts.thingol else export_forest(work)
        require(thingol.is_file(), f"missing {thingol}, build LambekForest or supply --thingol")
        for bench in (False, True):
            jobs = []
            for front in FRONTENDS:
                lirt, plan = extract(work, front, thingol, bench)
                if bench and opts.skip_bench:
                    continue
                cert = None if opts.asm_only else kernel + certificate_root(work, front, bench)
                if cert is not None and not bench and front.key == "lean":
                    reject_tampered(lirt, plan, f"{CERT}.{front.stem(bench)}_cert", cert)
                if not bench and front.key == "lbk":
                    check_format(work, lirt)
                for backend in BACKENDS:
                    jobs.append((front, backend, lirt, plan, cert, bench))
            # Share two slots across all backends. LLVM checks both IR and ELF.
            with ThreadPoolExecutor(max_workers=2) as pool:
                builds = [(job[0], job[1], pool.submit(build_pair, *job)) for job in jobs]
                rows = [(front, backend, *build.result()) for front, backend, build in builds]
            if bench and rows and not opts.asm_only:
                benchmark(rows, opts.runs)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"CIRCUIT_BREAKER: {exc}")
