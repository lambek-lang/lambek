#!/usr/bin/env python3
"""Run after building lambek_llvm, LambekEmit.Tests, lambek and lambek_vm."""
import argparse
from contextlib import ExitStack
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import test_aarch64 as seed
import test_llvm_rt as runtime
import test_m2_vm as vm

ROOT = seed.ROOT
CLI = ROOT / ".lake/build/bin/lambek_llvm"
run = seed.run
require = seed.require
ARCHES = ("x86_64", "aarch64")


def audit_ir(name, arch, ir):
    require(f'target triple = "{arch}-unknown-linux-gnu"' in ir
            and 'target datalayout = "' in ir and "define i64 @lambek_entry()" in ir,
            f"{name} missing target or entry")
    require("inttoptr" not in ir and "__atomic_" not in ir, f"{name} unsafe conversion or libcall")
    invariant = [s for s in ir.splitlines() if "!invariant.load" in s]
    if name == "vtable":
        require(len(invariant) == 1 and "load ptr, ptr @static_9" in invariant[0]
                and "!invariant.load !0" in invariant[0], "missing static vtable load")
    elif name == "relocated":
        require(len(invariant) == 3 and "getelementptr inbounds (i8, ptr @static_0, i64 1)" in ir,
                "missing static relocation or discriminant/slot/payload load")
    else:
        require(not invariant, f"{name} non-static invariant load")
    if name in ("mp_dep_fence", "mp_dep_hw"):
        reads = [s for s in ir.splitlines() if "load atomic ptr" in s]
        require(len(reads) == 1 and " acquire," in reads[0], f"{name} dep ordering {reads}")
    if name == "dep_cas":
        swaps = [s for s in ir.splitlines() if "cmpxchg ptr" in s]
        require(len(swaps) == 1 and " acq_rel acquire," in swaps[0],
                f"dependent CAS ordering {swaps}")
    expected = {
        "stack_borrow_spawn": [("1", "noalias", "0")],
        "mp_rel_acq": [("1", "noalias", "2")],
        "mp_dep_hw": [("2", "noalias", "4")],
        "arc_poolro_4th": [("1", "readonly", "0")],
    }
    defs = "\n".join(line for line in ir.splitlines() if line.startswith("define "))
    attrs = [(fid, attr, reg)
             for fid, params in re.findall(r"define .*?@fn_(\d+)\((.*)\)", defs)
             for attr, reg in re.findall(r"ptr (noalias|readonly)(?: nonnull)? %v(\d+)", params)]
    require(attrs == expected.get(name, []) and len(attrs) == defs.count("noalias") + defs.count("readonly"),
            f"{name} unexpected alias facts {attrs}")
    if name == "wide_take_bytes":
        for width in (16, 32, 64):
            for op in ("load", "store"):
                require(re.search(rf"{op} i{width}\b.*align 1$", ir, re.M),
                        f"missing unaligned {op} i{width}")
    if name == "pair":
        require(all(s in ir for s in ("store atomic i128", "load atomic i128", "cmpxchg ptr",
                                      "acq_rel acquire, align 16", "insertelement <2 x i64>")),
                "pair probe incomplete")
    if name == "tails":
        require(ir.count("musttail") == 1 and "musttail call fastcc i64 @fn_1()" in ir
                and "= tail call fastcc i64 @fn_2(i64 42)" in ir, "tail signature gate")
    else:
        require("musttail" not in ir, f"{name} unexpected musttail")


class Target:
    def __init__(self, work, arch, ld):
        self.arch = arch
        self.work = work / arch
        self.work.mkdir()
        self.target = f"--target={arch}-unknown-linux-gnu"
        self.rt = self.work / "rt.o"
        run("clang", self.target, "-c", ROOT / f"runtime/llvm_rt_{arch}.s", "-o", self.rt)
        self.link = [ld, "--static", "-nostdlib", "-m"]
        if arch == "aarch64":
            self.flags = ["-march=armv8-a", "-mno-outline-atomics"]
            self.link += ["aarch64linux", "-z", "max-page-size=0x10000", "-z", "common-page-size=0x10000"]
        else:
            self.flags = ["-mcx16"]
            self.link += ["elf_x86_64"]

    def compile(self, path, name, opt=False):
        elf = self.work / name
        ll = elf.with_suffix(".ll")
        obj = elf.with_suffix(".o")
        args = [CLI, path, "--target", self.arch, "-o", ll] + (["--opt"] if opt else [])
        run(*args)
        audit_ir(path.stem.removesuffix("_tuple"), self.arch, ll.read_text())
        run("opt", "-passes=verify", "-disable-output", ll)
        run("clang", self.target, *self.flags, "-O3", "-c", ll, "-o", obj)
        run(*self.link, obj, self.rt, "-o", elf)
        runtime.audit(elf, self.arch)
        if name == "pair":
            dump = run("llvm-objdump", "-d", elf).stdout.decode()
            ops = ["ldaxp", "stlxp", "stxp"] if self.arch == "aarch64" else ["cmpxchg16b"]
            require(all(op in dump for op in ops), f"{self.arch} missing pair128 instructions")
        return elf


def native(elf):
    p = run(elf, check=False)
    require(p.returncode >= 0, f"{elf} killed by signal {-p.returncode}")
    return p.returncode, p.stdout


def solo_oracle(path, case):
    expected = (case["exit_code"], case["stdout"].encode())
    lines = run(vm.VM, "--solo", path).stdout.decode().splitlines()
    result = lines[0].split()
    output = b"".join(f"{int(n)}\n".encode() for n in lines[1].split()[1:])
    require(result[:2] in (["OUTCOME", "halted"], ["OUTCOME", "exited"])
            and len(result) == 3 and lines[1].split()[0] == "IO" and "LEAKS 0" in lines
            and (int(result[2]), output) == expected, f"{path.name} VM/manifest mismatch {lines}")
    return {expected}


def checks(path, group, solo, work):
    name = path.stem
    if group == "m1":
        yield path, solo_oracle(path, solo[name])
    elif group == "m2":
        vm.explore(path)
        rows = vm.CASES[name][0]
        yield path, {(row[0], b"") for row in rows}
        width = len(next(iter(rows)))
        if width > 1:
            probe = work / f"{name}_tuple.lirt"
            probe.write_text(seed.tuple_probe(path.read_text(), width))
            yield probe, {(row[0], b"".join(f"{n}\n".encode() for n in row)) for row in rows}
    else:
        yield path, None


def verify_runs(name, elf, runners, expected, backend):
    for platform, execute in runners:
        observed = execute(elf)
        if expected is None:
            print(f"{backend} {platform}", end="  ")
            seed.check_stress(name, *observed)
        else:
            require(observed in expected,
                    f"{name} {backend} {platform} unexpected {observed!r}, allowed {expected!r}")


def probes(work):
    # Reuse the Lean probes through the public .lirt parser and verifier.
    driver = """import LambekText.PrintLirt
import LambekEmit.Tests
open LambekSpec LambekEmit.Tests
def main (files : List String) : IO Unit := do
  let programs := [pair, tails, relocated, arithmetic, ← IO.ofExcept casProbe]
  for file in files, p in programs do IO.FS.writeFile file (LambekText.printLirt p)
"""
    cases = [("pair", 43), ("tails", 42), ("relocated", 42), ("arithmetic", 39)]
    paths = [work / f"{name}.lirt" for name, _ in cases]
    cas = work / "cas.lirt"
    run("lake", "env", "lean", "--stdin", "--run", "-", *paths, cas, data=driver.encode())
    for (name, code), path in zip(cases, paths):
        if name != "pair":
            solo_oracle(path, {"exit_code": code, "stdout": ""})
        yield path, {(code, b"")}
    # The publisher can race the CAS. The reader returns its success flag twice.
    path = work / "dep_cas.lirt"
    path.write_text(seed.tuple_probe(cas.read_text(), 2))
    yield path, {(0, b"0\n0\n"), (1, b"1\n1\n")}


def check_cli(work):
    good = seed.EXAMPLES / "m1/fib.lirt"
    ll = work / "options.ll"
    ir = run(CLI, good, "--target", "x86_64").stdout
    run(CLI, good, "-o", ll, "--target", "x86_64")
    require(ir == ll.read_bytes(), "stdout and -o differ")
    for args in [(), ("--target", "arm"), ("--target", "x86_64", "--target", "aarch64")]:
        require(run(CLI, good, *args, check=False).returncode == 1, f"accepted {args}")
    for path in (seed.EXAMPLES / "m1/reject").glob("*.lirt"):
        p = run(CLI, path, "--target", "x86_64", "-o", ll, check=False)
        require(p.returncode == 1 and not p.stdout and ll.read_bytes() == ir,
                f"{path.name} failed to reject before emission")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hw", action="store_true", help="also run on Apple A10 via Orchard")
    args = parser.parse_args()
    manifest = json.loads((seed.EXAMPLES / "m1/manifest.json").read_text())["fixtures"]
    solo = {Path(c["file"]).stem: c for c in manifest if c["verify_ok"]}
    require((len(solo), len(vm.CASES), len(seed.STRESS)) == (12, 9, 4), "incomplete expectations")
    with tempfile.TemporaryDirectory(prefix="lambek_llvm_") as tmp, ExitStack() as stack:
        work = Path(tmp)
        check_cli(work)
        runners = {"x86_64": [("host", native)],
                   "aarch64": [("QEMU", stack.enter_context(seed.execution(False)))]}
        if args.hw:
            # Use the same three-attempt Orchard transport as the SeedAArch64 suite.
            seed.REMOTE = f"/tmp/{work.name}"
            runners["aarch64"].append(("A10", stack.enter_context(seed.execution(True))))
        ld = runtime.linker()
        targets = {a: Target(work, a, ld) for a in ARCHES}
        for path, expected in probes(work):
            for arch, target in targets.items():
                elf = target.compile(path, path.stem)
                verify_runs(path.stem, elf, runners[arch], expected, "LLVM")
        print("PASS  pair128, dependent CAS, arithmetic, SIMD, static match, join and tail probes")
        for group, cases in [("m1", solo), ("m2", vm.CASES), ("m2_hw", seed.STRESS)]:
            files = vm.corpus(seed.EXAMPLES / group, cases)
            for original in files:
                for path, expected in checks(original, group, solo, work):
                    name = path.stem
                    for arch, target in targets.items():
                        if arch == "aarch64" or group == "m1":
                            elf = work / ("seed_" + arch + "_" + name)
                            run(seed.CLI, "build", "--ir", path, "--backend", "seed",
                                "--target", arch, "-o", elf)
                            runtime.audit(elf, arch)
                            verify_runs(name, elf, runners[arch], expected, "Seed")
                        elf = target.compile(path, name)
                        verify_runs(name, elf, runners[arch], expected, "LLVM")
                        if group in ("m1", "m2"):
                            opt_elf = target.compile(path, name + "_opt", opt=True)
                            verify_runs(name + "_opt", opt_elf, runners[arch], expected, "LLVM --opt")
            print(f"PASS  {group} {len(files)}/{len(cases)}")
    print("PASS  LLVM verifier, IR and ELF audits, 0 unknown instructions, LSE or atomic libcalls")
    print("PASS  x86-64 + AArch64 QEMU" + (" + Apple A10" if args.hw else ""))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
