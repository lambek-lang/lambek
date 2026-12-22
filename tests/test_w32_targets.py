#!/usr/bin/env python3
"""VM, ELF32, machine code and QEMU parity. Run from the repository root after a Lake build."""
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
EXAMPLES = ROOT / "examples"
ARM, RV = "thumbv8m", "riscv32"
RV_QEMU = shutil.which("qemu-system-riscv32")


def values(regs):
    return "(" + " ".join(f"%{i}" for i in regs) + ")"


def ret(value, caps=()):
    rail = "  # (" + " ".join(f"@{i}" for i in caps) + ")" if caps else ""
    return f"(%{value}) ret{rail}"


def function(i, ops, params=(), effects=(), result="u32"):
    ports = " ".join(f"%{j}:{t}" for j, t in enumerate(params))
    header = f"fn fast &{i} ({ports}) -> ({result})"
    if effects:
        caps = " ".join(f"@{j}:effect[{e}]" for j, e in enumerate(effects))
        returns = " ".join(f"effect[{e}]" for e in effects)
        header += f"  # ({caps}) -> ({returns})"
    return "\n".join([header, *("  " + op for op in ops), "end-fn"])


def program(*funcs, rec=False):
    flags = "rec" if rec else ""
    return f"lirt v1 w32 main &0 flags [{flags}]\n\n" + "\n\n".join(funcs) + "\n"


def const(dst, value, w="u32"):
    return f"const.{w} {value} -> %{dst}"


def call(i, args, dst):
    return f"{values(args)} call &{i} -> (%{dst})"


def emit(src):
    return f"%{src} io-emit  # @0"


def tail(n):
    args = range(n)
    main = [const(j, 13 if j == 0 else j + 6) for j in args] + [call(1, args, n), ret(n)]
    again = [n+2, *reversed(args[1:])]
    loop = ["%0 br-nz", f"case 0 (%{n}) =>", const(n+1, 1),
            f"%0 %{n+1} sub -> %{n+2}", f"{values(again)} tail-call &1",
            "case 1 =>", ret(n-1), "end-branch"]
    return program(function(0, main), function(1, loop, params=["u32"]*n), rec=True)


def bitops():
    ops = []
    dst = 0
    for n in (8, 16, 32):
        w = f"u{n}"
        a, b = dst, dst+1
        ops += [const(a, (1 << (n-1)) + 3, w), const(b, (1 << n) - 5, w), const(b+1, 0, w)]
        dst += 3
        tests = [f"%{a} %{b} {op}" for op in ("umulhi", "smulhi", "rol", "ror")]
        tests += [f"%{x} {op}.{w}" for x in (a, b+1) for op in ("clz", "ctz", "bswap", "popcnt")]
        for op in tests:
            ops += [f"{op} -> %{dst}", f"%{dst} to-word -> %{dst+1}", emit(dst+1)]
            dst += 2
    ops += [const(dst, 0xffffffff), emit(dst), ret(dst, [0])]
    return program(function(0, ops, effects=["io"]))


def division():
    # Keep both the parameter divisor and the ISel constant-divisor path live.
    helpers, main = [], [const(0, 0x80000000), const(1, 0xffffffff)]
    for op in ("srem-nz", "sdiv-nz", "urem-nz", "udiv-nz"):
        for divisor in (None, 7, 8, 0xffffffff):
            i = len(helpers) + 1
            params = ["u32"] * (2 if divisor is None else 1)
            ops = [] if divisor is None else [const(1, divisor)]
            ops += ["%1 br-nz", "case 0 (%2) =>", f"%0 %2 {op} -> %3", ret(3),
                    "case 1 =>", ret(0), "end-branch"]
            helpers.append(function(i, ops, params=params))
            main += [call(i, range(len(params)), i+1), emit(i+1)]
    return program(function(0, main + [ret(0, [0])], effects=["io"]), *helpers)


def narrow_division():
    # Widen the dividend and refine the narrow divisor directly.
    helpers, main = [], []
    for bits in (8, 16):
        w = f"u{bits}"
        for literal in (True, False):
            i = len(helpers)+1
            base = 3*(i-1)
            params = [w] * (1 if literal else 2)
            ops = [const(1, 7, w)] if literal else []
            ops += ["%0 to-word -> %2", "%1 br-nz", "case 0 (%3) =>",
                    "%2 %3 udiv-nz -> %4", ret(4), "case 1 =>", ret(2), "end-branch"]
            helpers.append(function(i, ops, params=params))
            main += [const(base, 2**bits-1, w), const(base+1, 7, w),
                     call(i, range(base, base+len(params)), base+2), emit(base+2)]
    return program(function(0, main+[ret(11, [0])], effects=["io"]), *helpers)


def switch(n, key):
    ops = [const(0, key), f"%0 br-switch[{n}]"]
    for i in range(n+1):
        ops += [f"case {i} =>", const(i+1, 31+i), ret(i+1)]
    return program(function(0, ops + ["end-branch"]))


def spawn():
    ops = [const(0, 37), const(1, 99), "() br-spawn[&1]  # () @0",
           "case 0 (^0 %2 | @2) =>", "%2 thread-join -> ()  # @2 -> ()", ret(1, [0]),
           "case 1 =>", ret(0, [0]), "end-branch"]
    worker = function(1, ["() ret"], result="")
    return program(function(0, ops, effects=["sync"]), worker)


def mmio(w):
    # The VM reads zero. Write zero to the reload/MSIP register and read it back.
    ops = [const(2, 0, w), f"%1 %2 mmio-store.{w}  # @0", f"%1 mmio-load.{w} -> %3  # @0",
           "%3 to-word -> %4", ret(4, [0])]
    return program(function(0, ops, params=["u32", f"mmio-ptr[{w}]"], effects=["mmio"]))


def atomic(n, update):
    w, size = f"u{n}", n // 8
    # Convert a singleton stack interval to an atomic cell, then restore
    # exclusive ownership before popping its frame.
    fail = "%0 exit  # @1"
    ops = [const(0, 93), const(1, 4, w), const(2, 8, w), const(3, 12, w),
           f"push-stack[{size} {size}] -> (c0 '0 '1 s1 %4 %5 %6)  # @2 -> (@3 @4 @5)",
           f"%4 br-div-len[{size}]", "case 0 (%7) =>", "%7 br-uncons-len",
           "case 0 (%8) =>", fail, "case 1 ('2 %9 %10) =>", "%10 br-uncons-len",
           "case 0 (%11) =>", "%11 %9 cast-pos-val -> %14",
           f"%5 %6 %7 cast-mem[{w}] -> %15  # @5 -> @6", "%15 %14 (%1) put  # @6 -> @7",
           "# %15 %14 @7 promote-atomic -> @8",
           f"%15 %14 (%2) atomic-store[{w} relaxed system]  # @8 @0"]
    dst = 16
    if update in ("rmw", "both"):
        ops.append(f"%15 %14 %1 atomic-rmw[add {w} acqRel system] -> %{dst}  # @8 @0")
        dst += 1
    if update in ("cas", "both"):
        exp = 3 if update == "both" else 2
        ops.append(f"%15 %14 (%{exp}) (%1) atomic-cas[{w} strong seqCst acquire system] "
                   f"-> (%{dst}) %{dst+1}  # @8 @0")
        dst += 2
    ops += [f"%15 %14 atomic-load[{w} relaxed system] -> (%{dst})  # @8 @0",
            f"%{dst} to-word -> %{dst+1}", "# %15 %14 @8 demote-atomic -> @9",
            "# @9 drop-mem -> @10", f"%15 uncast-mem -> %{dst+2}  # @10 -> @11",
            f"%{dst+2} pop-stack  # @3 @4 @11 -> @12", ret(dst+1, [0, 1]),
            "case 1 ('3 %12 %13) =>", fail, "end-branch", "end-branch",
            "case 1 =>", fail, "end-branch"]
    return program(function(0, ops, effects=["sync", "exit"]))


def run(*args, check=True):
    p = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=30)
    if check and p.returncode:
        raise RuntimeError(f"{args} returned {p.returncode}: {(p.stdout+p.stderr)!r}")
    return p


def oracle(src, name, arch):
    args = []
    if name == "spawn_fallback":
        args = ["--no-spawn"]
    if name == "mmio":
        addr = 0xe000e014 if arch == ARM else 0x02000000
        args = ["--arg", "0", "--arg", str(addr)]
    report = run(BIN/"lambek_vm", *args, src).stdout.decode()
    if name == "mmio":
        for op in ("store", "load"):
            assert f"MmioEvent.{op} (LambekSpec.IntWidth.u32) {addr} 0" in report
    match = re.search(r"^OUTCOME (?:halted|exited) (\d+)\nIO(.*)$", report, re.M)
    assert match and "LEAKS 0\n" in report, report
    return int(match[1]), b"".join(v.encode()+b"\n" for v in match[2].split())


def execute(elf, arch, expected):
    if arch == ARM:
        cmd = ["/usr/bin/qemu-system-arm", "-M", "mps2-an505", "-nographic"]
    elif RV_QEMU:
        cmd = [RV_QEMU, "-M", "virt", "-bios", "none", "-nographic"]
    else:
        return
    config = "enable=on,target=native"
    status, output = expected
    # Without a chardev QEMU routes SYS_WRITE0 to its diagnostic console.
    p = run(*cmd, "-semihosting-config", config, "-kernel", elf, check=False)
    assert p.returncode == status % 256 and (p.stdout, p.stderr) in (
        (output, b""), (b"", output)), (elf, expected, p)
    if output:
        p = run(*cmd, "-serial", "null", "-monitor", "none", "-chardev", "stdio,id=console",
                "-semihosting-config", config+",chardev=console", "-kernel", elf, check=False)
        assert (p.returncode, p.stdout, p.stderr) == (status % 256, output, b""), p


def build(src, arch, elf, *flags, reject=False):
    for cmd in ([BIN/"lambek_native", "--arch", arch, src],
                [BIN/"lambek", "build", "--backend", "native", "--target", arch, "--ir", src]):
        path = elf if cmd[0].name == "lambek_native" else elf.with_suffix(".lambek")
        p = run(*cmd, *flags, "-o", path, check=not reject)
        if reject:
            assert p.returncode == 1 and b"sub-word atomic RMW/CAS requires Zabha" in p.stderr, p
            assert not path.exists()
    if not reject:
        assert elf.read_bytes() == path.read_bytes(), f"CLI disagreement: {elf}"


def inspect_elf(elf, arch, pico=False):
    b = elf.read_bytes()
    arm = arch == ARM
    base = 0x10000000 if arm or pico else 0x80000000
    assert b.startswith(b"\x7fELF\x01\x01\x01")
    kind, machine, ver, entry, ph, sh, flags = struct.unpack_from("<HH5I", b, 16)
    assert (kind, machine, ver, ph, flags) == (2, 40 if arm else 243, 1, 52, 0x05000000 if arm else 0)
    pic = 32 if pico and not arm else 0
    count = 7 if pic else 6
    assert struct.unpack_from("<6H", b, 40) == (52, 32, 1, 40, count, count-1)
    pt, off, va, pa, size, mem, prot, align = struct.unpack_from("<8I", b, ph)
    assert (pt, va, pa, mem, prot, align) == (1, base, base, size, 5, 4)
    payload = b[off:off+size]
    assert len(payload) == size and size <= 0x400000
    sections = [struct.unpack_from("<10I", b, sh+40*i) for i in range(count)]
    _, text, ro, sym, strings, *extra, names = sections

    def string(section, start):
        return b[section[4]+start:section[4]+section[5]].split(b"\0")[0].decode()

    labels = ["", ".text", ".rodata", ".symtab", ".strtab"]
    if pic:
        assert extra[0][1:6] == (1, 2, base, off, pic)
        labels.append(".picobin")
    assert [string(names, s[0]) for s in sections] == labels + [".shstrtab"]
    assert text[1:5] == (1, 6, base+pic, off+pic) and ro[1:3] == (1, 2)
    assert ro[3] % ro[8] == 0 and ro[3]-base == ro[4]-off >= text[5]+pic
    assert ro[4]+ro[5] == off+size
    assert sym[1] == 2 and sym[6] == 4 and sym[9] == 16 and sym[5] % 16 == 0
    functions, mappings = {}, []
    for i in range(1, sym[5]//16):
        key, value, length, info, other, idx = struct.unpack_from("<IIIBBH", b, sym[4]+16*i)
        name = string(strings, key)
        assert other == 0
        if i < sym[7]:
            assert info == length == 0 and name in ("$d", "$t")
            mappings.append((name, value, idx))
        else:
            assert info == 0x12 and idx == 1 and length > 0 and value % 2 == arm
            functions[name] = value
    assert {k for k in functions if k.startswith("rt_")} == {
        "rt_exit", "rt_alloc_aligned", "rt_free_cell", "rt_io_emit"}
    if arm:
        assert entry == functions["Reset_Handler"] == base + (85 if pico else 65)
        assert struct.unpack_from("<16I", payload) == (
            0x20082000 if pico else 0x38200000, entry, *([functions["Default_Handler"]]*14))
        assert mappings[:2] == [("$d", base, 1), ("$t", entry-1, 1)]
        if ro[5]:
            assert ("$d", ro[3], 2) in mappings
    else:
        assert entry == functions["_start"] == base + (32 if pico else 0)
        assert not mappings
    return payload, b[ro[4]:ro[4]+ro[5]], ro[3], functions, mappings


def disassemble(elf, arch):
    opts = (["--triple=thumbv8m.main-none-eabi"] if arch == ARM else
            ["--triple=riscv32", "--mattr=+m,+a,+zba,+zbb,+zihintpause"])
    dump = run("llvm-objdump", *opts, "-d", "--no-show-raw-insn", elf).stdout.decode()
    assert "<unknown>" not in dump and ".short" not in dump, elf
    if arch == RV:
        assert ".word" not in dump, elf
    return dump


def audit(elf, arch, name):
    payload, data, addr, funcs, maps = inspect_elf(elf, arch)
    arm = arch == ARM
    dump = disassemble(elf, arch)
    code = dump.split("<fn_0>:")[1]
    if name == "vtable":
        assert struct.unpack("<I", data) == (funcs["fn_1"],)
        assert re.search(r"\bblx\b" if arm else r"\bjalr\b", code)
    if name == "tail12":
        loop = code.split("<fn_1>:")[1]
        assert re.search(r"ldr.w.*\[r7, #(?:0x)?8\]" if arm else r"lw.*(?:0x10|16)\(s0\)", loop)
        assert re.search(r"\bb\.w\s+.*<fn_1>" if arm else r"\bj\s+.*<fn_1>", loop)
    if name == "bitops_mulhi":
        for op in (("umull", "smull", "rbit", "clz") if arm else ("mulhu", "mulh", "ctz", "clz", "cpop")):
            assert re.search(rf"\b{op}\b", code), op
    if name == "divNz":
        for op in (("sdiv", "udiv") if arm else ("div", "divu")):
            assert re.search(rf"\b{op}\b", code), op
    if name == "mmio":
        assert re.search(r"str.w.*\[r1\].*ldr.w.*\[r1\]" if arm else
                         r"\bsw\b.*\(a1\).*\blw\b.*\(a1\)", code, re.S)
    if name == "atomic32":
        assert all(op in code for op in (("ldaex", "stlex") if arm else ("amoadd.w", "lr.w", "sc.w")))
    if name == "atomics_regdep":
        reader = code.split("<fn_1>:")[1]
        assert not re.search(r"\b(dmb|dsb|isb|lda\w*|fence\w*|amo\w*|lr\.w)\b", reader)
        chain = (r"ldr\.w\s+(\w+), \[r0\].*mov\s+(\w+), \1\s.*ldr\.w\s+\w+, \[\2\]" if arm else
                 r"lw\s+(\w+), (?:0x)?0\(a0\).*mv\s+(\w+), \1\s.*lw\s+\w+, (?:0x)?0\(\2\)")
        assert re.search(chain, reader, re.S), reader
    if name.startswith("switch"):
        count = 520 if name == "switch_far" else 8
        if arm:
            tbh = int(re.search(r"([0-9a-f]+):\s+tbh\b", code)[1], 16)
            assert maps[2:] == [("$d", tbh+4, 1), ("$t", tbh+4+2*count, 1)]
            table = struct.unpack_from(f"<{count}H", payload, tbh+4-0x10000000)
            assert table == tuple(count+3*i for i in range(count))
        else:
            assert re.search(r"auipc.*sh2add.*\blw\b.*\bj(?:al)?r\b", code, re.S)
            table = struct.unpack(f"<{count}i", data)
            start = int(re.search(r"([0-9a-f]+):\s+auipc", code)[1], 16)+24
            assert all(addr+d == start+8*i for i, d in enumerate(table))
            if count == 520:
                jump = re.search(r"bltu[^\n]*\n([0-9a-f]+):\s+j\s+0x([0-9a-f]+)", code)
                assert jump and int(jump[2], 16)-int(jump[1], 16) > 4096


def rp2350(work, src, arch):
    arm = arch == ARM
    elf = work/f"{arch}-pico"
    opts = ["--board", "rp2350"]
    build(src, arch, elf, *opts)
    payload, _, _, _, _ = inspect_elf(elf, arch, True)
    dump = disassemble(elf, arch)
    assert "bkpt" not in dump and "ebreak" not in dump
    assert ("#0x4007" if arm else "0x40070") in dump
    uf2 = work/f"{arch}-uf2"
    build(src, arch, uf2, *opts, "--uf2")
    raw = uf2.read_bytes()
    count = (len(payload)+255)//256
    assert len(raw) == count*512
    flash = bytearray()
    for i in range(count):
        block = raw[512*i:512*(i+1)]
        assert struct.unpack_from("<8I", block) == (
            0x0a324655, 0x9e5d5157, 0x2000, 0x10000000+i*256, 256, i, count,
            0xe48bff59 if arm else 0xe48bff5a)
        assert block[288:508] == bytes(220) and struct.unpack_from("<I", block, 508)[0] == 0x0ab16f30
        flash.extend(block[32:288])
    assert flash == payload.ljust(count*256, b"\0")
    words = ((0xffffded3, 0x10210142, 0x1ff, 0, 0xab123579) if arm else
             (0xffffded3, 0x11010142, 0x344, 0x10000020, 0x20082000, 0x4ff, 0, 0xab123579))
    assert struct.unpack_from(f"<{len(words)}I", flash[:4096], 64 if arm else 0) == words


def board_options(work, arch):
    src = work/"fib.lirt"
    board, other = ("mps2-an505", "qemu-virt-rv32") if arch == ARM else ("qemu-virt-rv32", "mps2-an505")
    elf = work/f"{arch}-explicit"
    build(src, arch, elf, "--board", board, "--jobs", "2")
    assert elf.read_bytes() == (work/f"fib-{arch}").read_bytes()
    stripped = work/f"{arch}-stripped"
    build(src, arch, stripped, "--no-symtab")
    assert b".symtab" not in stripped.read_bytes()
    execute(stripped, arch, (55, b"55\n"))
    for opts in (["--board", other], ["--uf2"]):
        for cmd in ([BIN/"lambek_native", "--arch", arch, src],
                    [BIN/"lambek", "build", "--target", arch, "--ir", src]):
            p = run(*cmd, *opts, "-o", work/"invalid", check=False)
            assert p.returncode == 1 and b"board" in p.stderr and not (work/"invalid").exists()


def main():
    if not RV_QEMU:
        print("SKIP qemu-system-riscv32 unavailable, checking RV32 images and disassembly")
    fib = (EXAMPLES/"m1/fib.lirt").read_text().replace("v1 main", "v1 w32 main").replace("u64", "u32")
    fixtures = {"fib": (fib, 55), "tail5": (tail(5), 7), "tail12": (tail(12), 7),
                "bitops_mulhi": (bitops(), 0xffffffff), "divNz": (division(), 0x80000000),
                "div_narrow": (narrow_division(), 65535//7),
                "mmio": (mmio("u32"), 0), "switch": (switch(8, 3), 34),
                "switch_far": (switch(520, 519), 550), "spawn_fallback": (spawn(), 37)}
    for name, result in (("box", 38), ("option_box", 34), ("stack_align32", 0), ("vtable", 42),
                         ("atomics_regdep", 42)):
        fixtures[name] = ((EXAMPLES/f"w32/{name}.lirt").read_text(), result)
    for n in (8, 16):
        fixtures[f"atomic{n}"] = atomic(n, None), 8
        fixtures[f"rmw{n}"] = atomic(n, "rmw"), 12
        fixtures[f"cas{n}"] = atomic(n, "cas"), 4
    fixtures["atomic32"] = atomic(32, "both"), 4
    with tempfile.TemporaryDirectory(dir=ROOT/".lake") as tmp:
        work = Path(tmp)
        for name, (source, result) in fixtures.items():
            src = work/f"{name}.lirt"
            src.write_text(source)
            flags = ["--no-opt"] if name.startswith(("bitops", "div", "switch", "tail")) else []
            for arch in (ARM, RV):
                expected = oracle(src, name, arch)
                assert expected[0] == result, (name, expected)
                elf = work/f"{name}-{arch}"
                reject = arch == RV and name.startswith(("rmw", "cas"))
                build(src, arch, elf, *flags, reject=reject)
                if not reject:
                    audit(elf, arch, name)
                    execute(elf, arch, expected)
            print("PASS", name, flush=True)
        for arch in (ARM, RV):
            board_options(work, arch)
            rp2350(work, work/"mmio.lirt", arch)
            rp2350(work, work/"vtable.lirt", arch)
            print("PASS RP2350 ELF/PICOBIN/UF2", arch)


if __name__ == "__main__":
    main()
