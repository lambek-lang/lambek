#!/usr/bin/env python3
"""Build lambek first. Run here with QEMU or pass --hw for Orchard."""
import argparse
from contextlib import contextmanager
import itertools
import json
from pathlib import Path
import re
import runpy
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/lambek"
EXAMPLES = ROOT / "examples"
REMOTE = "/tmp/lambek_a64"
ROUNDS = 2000
STRESS = {"sb_relaxed_hw", "sb_seqcst_hw", "mp_dep_hw", "epoch_rcu_hw"}
RUNTIME = set("""_start rt_exit rt_alloc_aligned rt_free_cell rt_io_emit rt_read_fd
                 rt_write_fd rt_mono_nanos rt_futex_wait_eq rt_global_barrier
                 rt_spawn rt_join""".split())
LSE = re.compile(r"\b(?:cas|swp|(?:ld|st)(?:add|clr|eor|set|smax|smin|umax|umin))\w*\b")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, data=None, check=True):
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=90, input=data)
    if check and p.returncode:
        raise ValueError(f"{cmd} returned {p.returncode}: {(p.stdout + p.stderr)!r}")
    return p


def check_header(elf, symbols=True):
    b = elf.read_bytes()
    kind, machine, version, entry, phoff = struct.unpack_from("<HHIQQ", b, 16)
    stride, count, _, sections = struct.unpack_from("<4H", b, 54)
    base = 0x400000 if elf.name == "vtable" else 0
    require(b.startswith(b"\x7fELF\x02\x01\x01") and machine == 183 and version == 1
            and kind == (2 if base else 3) and entry == base + 240
            and sections == (6 if symbols else 4), f"{elf.name} invalid ELF64 header")
    loads = []
    for i in range(count):
        ty, flags, off, addr, _, size, mem, align = struct.unpack_from(
            "<II6Q", b, phoff + i * stride)
        require(ty not in (2, 3), f"{elf.name} needs dynamic linking")
        if ty == 1:
            require(align == 65536 and off % align == addr % align == 0
                    and 0 < size == mem and off + size <= len(b),
                    f"{elf.name} invalid PT_LOAD at {off:#x}")
            loads.append((flags, off, addr, size))
    require(loads and loads[0][:3] == (5, 0, base) and loads[0][3] > 240
            and len(loads) == count - 1 and count in (2, 3), f"{elf.name} invalid RX")
    if len(loads) == 2:
        flags, off, addr, _ = loads[1]
        require(flags == 4 and off >= loads[0][3] and addr >= base + off,
                f"{elf.name} overlapping or writable rodata")
    require(not base or len(loads) == 2, "missing vtable")


def dependent_loads(reader):
    """Follow the seed's frame spills from the pointer load to the dereference."""
    slots = set()
    regs = set()
    for op, reg, addr in re.findall(r"\b(ldr|ldur|stur)\s+(x\d+), \[([^\]]+)\]", reader):
        if op == "ldr":
            if addr in regs:
                return True
            regs.add(reg)
        elif op == "stur":
            (slots.add if reg in regs else slots.discard)(addr)
        else:
            (regs.add if addr in slots else regs.discard)(reg)
    return False


def audit(elf, source):
    name = elf.name
    check_header(elf)
    dump = run("llvm-objdump", "-d", "--no-show-raw-insn", elf).stdout.decode()
    require("<unknown>" not in dump and not LSE.search(dump), f"{name} unknown opcode or LSE")
    parts = re.split(r"(?m)^[0-9a-f]+ <(\w+)>:\s*\n", dump)
    functions = dict(zip(parts[1::2], parts[2::2]))
    expected = RUNTIME | {f"fn_{n}" for n in re.findall(r"\bfn \S+ &(\d+)\b", source)}
    require(expected <= functions.keys(), f"{name} missing {expected - functions.keys()}")
    code = "".join(body for key, body in functions.items() if key.startswith("fn_"))
    if name == "wide_take_bytes":
        takes = list(re.finditer(r"\bcmp\s+x9, x10\s+\w+:\s+b\.(?:lo|cc)\b", code))
        require(len(takes) == 5, "expected one unsigned test per byte take")
        require(not re.search(r"\b(?:tst|ands)\b", code), "unexpected pool address test")
        require("udiv" not in code[:takes[-1].end()], "division in byte window")
        for op in ("ldr", "str"):
            for access in (rf"{op}\s+x9", rf"{op}\s+w9", rf"{op}h\s+w9"):
                require(re.search(rf"\b{access}, \[x10\]", code), f"missing wide access {access}")
    if name in STRESS:
        require(code.count("<rt_spawn>") == code.count("<rt_join>") == 2 and "yield" in code,
                f"{name} expected two workers with spin hints")
    if name in ("mp_dep_fence", "mp_dep_hw"):
        reader = functions["fn_1"]
        # The old litmus upgrades a dependent slot before returning it.
        # The hardware reader consumes the pointer locally, without upgrading.
        barriers = re.findall(r"\bdmb\s+(\w+)", reader)
        require(barriers == (["ishld"] if name == "mp_dep_fence" else [])
                and "ldar" not in reader, f"{name} unexpected reader barriers")
        require(dependent_loads(reader)
                and "stlr" in functions["fn_2" if name == "mp_dep_hw" else "fn_0"],
                f"{name} missing plain pointer/payload loads or release publication")
    if name in ("mp_rel_acq", "sb_seqcst"):
        require("stlr" in code and "ldar" in code, f"{name} missing STLR/LDAR")
    if name.startswith("sb_") and "_hw" in name:
        worker = functions["fn_1"]
        # Exclude the round-counter acquire and completion release.
        accesses = re.findall(r"\b(ldar|stlr|dmb|str|ldr)\b", worker)
        pair = {"sb_relaxed_hw": ["str", "ldr"],
                "sb_seqcst_hw": ["stlr", "dmb", "ldar"],
                "sb_seqcst_hw_bare": ["stlr", "ldar"]}[name]
        require(accesses == ["ldar", *pair, "stlr"], f"{name} unexpected accesses {accesses}")
    if name in ("epoch_rcu", "epoch_rcu_hw"):
        stub = functions["rt_global_barrier"]
        require(re.search(r"\bbl\s+.*<rt_global_barrier>", code)
                and re.search(r"mov\s+x8, #(?:0x11b|283)\b.*?\bsvc\b", stub, re.S),
                f"{name} missing SYS_membarrier")
        if name == "epoch_rcu_hw":
            reader = functions["fn_1"]
            require("ldr" in reader and not re.search(r"\b(ldar|dmb|stlr)\b", reader),
                    "epoch reader must be relaxed")


def check_options(work):
    src = EXAMPLES / "m1/fib.lirt"
    elf = work / "options"
    cmd = (CLI, "build", "--ir", src, "--backend", "seed")
    run(*cmd, "-o", elf)
    default = elf.read_bytes()
    run(*cmd, "-o", elf, "--target", "x86_64")
    require(default == elf.read_bytes(), "explicit x86_64 differs from default")
    for groups in itertools.permutations([("-o", elf), ("--target", "aarch64"), ("--no-symtab",)]):
        run(*cmd, *itertools.chain.from_iterable(groups))
        check_header(elf, symbols=False)
    for args in [("--target",), ("--target", "arm"), ("--target", "aarch64", "--target", "x86_64")]:
        require(run(*cmd, "-o", elf, *args, check=False).returncode == 1, f"accepted {args}")


def orchard_run(*args):
    for attempt in range(3):
        p = run("orchard", *args, check=False)
        if p.returncode == 0:
            return p
        if p.returncode not in (14, 255) or attempt == 2:
            raise ValueError(f"{('orchard', *args)} returned {p.returncode}: {(p.stdout + p.stderr)!r}")
        time.sleep(0.3 * (attempt + 1))
    raise AssertionError("unreachable")


def remote(*args):
    return orchard_run("exec", "--", *args).stdout


@contextmanager
def execution(hw):
    if not hw:
        def qemu(elf):
            p = run("qemu-aarch64-static", elf, check=False)
            require(p.returncode >= 0, f"{elf.name} signal {-p.returncode}: {p.stderr!r}")
            return p.returncode, p.stdout
        yield qemu
        return

    # Own the directory exclusively. Never remove a pre-existing directory.
    remote("mkdir", "-m", "700", REMOTE)
    try:
        def orchard(elf):
            path = f"{REMOTE}/{elf.name}"
            orchard_run("push", elf, path)
            # Transport success and nonzero program exits are independent.
            result = remote("sh", "-c", f"chmod +x {path} || exit 1; {path}; "
                            "printf 'LAMBEK_EXIT=%d\\n' \"$?\"")
            stdout, sep, status = result.rpartition(b"LAMBEK_EXIT=")
            require(sep and status.strip().isdigit(), f"{elf.name} bad Orchard reply {result!r}")
            return int(status), stdout
        yield orchard
    finally:
        remote("rm", "-rf", REMOTE)


def tuple_probe(source, width):
    """Call the original main and emit every return word, including non-x0 results."""
    entry = len(re.findall(r"^fn ", source, re.M))
    outputs = " ".join(f"%{i}" for i in range(width))
    emits = "\n".join(f"  %{i} io-emit  # @2" for i in range(width))
    require("main &0 " in source, "expected entry function 0")
    return source.replace("main &0 ", f"main &{entry} ", 1) + f"""
fn fast &{entry} () -> (u64)  # (@0:effect[sync] @1:effect[exit] @2:effect[io]) -> (effect[sync] effect[exit] effect[io])
  () call &0 -> ({outputs})  # (@0 @1) -> (@4 @5)
{emits}
  (%0) ret  # (@4 @5 @2)
end-fn
"""


def compile_probe(elf, source):
    src = elf.with_suffix(".lirt")
    src.write_text(source)
    run(CLI, "build", "--ir", src, "--backend", "seed", "-o", elf, "--target", "aarch64")
    audit(elf, source)


def check_stress(name, status, stdout):
    require(status == 0 and re.fullmatch(rb"(0|[1-9]\d*)\n", stdout),
            f"{name} exit {status}, stdout {stdout!r}")
    n = int(stdout)
    if name.startswith("sb_"):
        require(n <= (ROUNDS if name == "sb_relaxed_hw" else 0), f"{name} invalid count {n}")
        print(f"{name}  (0,0) in {n}/{ROUNDS} rounds")
    else:
        require(n == ROUNDS, f"{name} only {n} rounds")
        print(f"{name}  {n} rounds, 0 {'stale reads' if name == 'mp_dep_hw' else 'errors'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hw", action="store_true", help="run on the attached Apple A10 via Orchard")
    args = parser.parse_args()
    manifest = json.loads((EXAMPLES / "m1/manifest.json").read_text())["fixtures"]
    solo = {Path(c["file"]).stem: c for c in manifest if c["verify_ok"]}
    litmus = runpy.run_path(str(ROOT / "tests/test_m2_vm.py"))["CASES"]
    require(len(solo) == 12 and len(litmus) == 9, "incomplete expectations")
    with tempfile.TemporaryDirectory() as tmp, execution(args.hw) as execute:
        work = Path(tmp)
        check_options(work)
        for directory, cases in [("m1", solo), ("m2", litmus), ("m2_hw", STRESS)]:
            files = sorted((EXAMPLES / directory).glob("*.lirt"))
            require({p.stem for p in files} == set(cases), f"{directory} corpus mismatch")
            for path in files:
                name = path.stem
                elf = work / name
                source = path.read_text()
                run(CLI, "verify", path)
                run(CLI, "build", "--ir", path, "--backend", "seed", "--target", "aarch64", "-o", elf)
                audit(elf, source)
                status, stdout = execute(elf)
                if directory == "m2_hw":
                    check_stress(name, status, stdout)
                    if name == "sb_seqcst_hw":
                        # QEMU TCG on x86 permits store buffering across STLR/LDAR.
                        # Audit the bare pair locally and exercise it on silicon.
                        bare = work / "sb_seqcst_hw_bare"
                        probe, count = re.subn(r"(?m)^ *fence\[mem\.seqCst\.system\] .*\n", "", source)
                        require(count == 1, "expected one TCG compatibility fence")
                        compile_probe(bare, probe)
                        if args.hw:
                            check_stress(bare.name, *execute(bare))
                    continue
                if directory == "m1":
                    case = solo[name]
                    require((status, stdout) == (case["exit_code"], case["stdout"].encode()),
                            f"{name} exit {status}, stdout {stdout!r}")
                else:
                    outcomes = litmus[name][0]
                    require(not stdout and status in {row[0] for row in outcomes},
                            f"{name} exit {status}, stdout {stdout!r}")
                    width = len(next(iter(outcomes)))
                    if width > 1:
                        extra = work / (name + "_tuple")
                        compile_probe(extra, tuple_probe(source, width))
                        code, output = execute(extra)
                        require(any(code == row[0] and output == b"".join(f"{n}\n".encode() for n in row)
                                    for row in outcomes), f"{name} forbidden tuple {code}, {output!r}")
            print(f"{directory}  {len(files)}/{len(cases)} passed")
    print("PASS  llvm-objdump: 0 unknown, 0 LSE, dependency and barrier checks passed")
    print("PASS  " + ("Orchard" if args.hw else "qemu-aarch64-static"))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, struct.error, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
