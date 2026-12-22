#!/usr/bin/env python3
"""ARM1176 Linux differential tests. Build lambek_native, lambek and lambek_vm first."""
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import test_w32_targets as w32
from test_w32_targets import BIN, EXAMPLES, const, emit, function, program, ret, run, values

NATIVE = (BIN/"lambek_native", "--arch", "armv6")
BUILD = (BIN/"lambek", "build", "--backend", "native", "--target", "armv6", "--ir")
FORBIDDEN = re.compile(r"\b(?:movw|movt|udiv|sdiv|dmb|dsb|isb|ubfx|sbfx|rbit|mls|cbnz|cbz)"
                       r"(?:eq|ne|cs|cc|lo|hs|mi|pl|vs|vc|hi|ls|ge|lt|gt|le|al)?\b")
RUNTIME = set("""_start rt_exit rt_alloc_aligned rt_free_cell rt_io_emit rt_read_fd rt_write_fd
                 rt_mono_nanos rt_argc rt_argv rt_getenv rt_spawn rt_join rt_global_barrier
                 rt_futex_wait_eq rt_udivmod rt_sdivmod""".split())


def options(work):
    for binary in ("lambek", "lambek_native"):
        assert b"armv6" in run(BIN/binary, "--help").stdout
    src = EXAMPLES/"w32/box.lirt"
    out = work/"invalid"
    for cli in (NATIVE, BUILD):
        for args, message in [([src, "--board", "rp2350"], b"board"),
                              ([src, "--uf2"], b"uf2"),
                              ([src, "--board", "rp2350", "--uf2"], b"board"),
                              ([EXAMPLES/"m1/fib.lirt"], b"word width does not match target")]:
            p = run(*cli, *args, "-o", out, check=False)
            assert p.returncode == 1 and message in p.stderr and not out.exists(), p
    for backend in ("seed", "llvm"):
        p = run(BIN/"lambek", "build", "--backend", backend, "--target", "armv6",
                "--ir", src, "-o", out, check=False)
        assert p.returncode == 1 and f"unsupported backend/target: {backend}/armv6".encode() in p.stderr, p
        assert not out.exists()
    assert run(*NATIVE, src, "--verify-only", "-j", "2").stdout == b"OK\n"


def inspect_elf(elf, name, symbols):
    b = elf.read_bytes()
    base = 0x10000 if name in ("vtable", "closure") else 0
    assert b.startswith(b"\x7fELF\x01\x01\x01")
    kind, machine, ver, entry, ph, sh, flags = struct.unpack_from("<HH5I", b, 16)
    assert (kind, machine, ver, flags) == (2 if base else 3, 40, 1, 0x05000000)
    assert entry == base+180 and ph == 52
    eh, ps, count, ss, n, names = struct.unpack_from("<6H", b, 40)
    assert (eh, ps, ss, n, names) == (52, 32, 40, 7 if symbols else 5, n-1)
    loads = []
    for i in range(count):
        ty, off, va, pa, size, mem, prot, align = struct.unpack_from("<8I", b, ph+i*ps)
        assert ty not in (2, 3)  # PT_DYNAMIC, PT_INTERP
        if ty == 1:
            assert align == 4096 and off % align == va % align == 0
            assert va == pa and size <= mem and off+size <= len(b)
            if loads:
                assert loads[-1][2]+loads[-1][3] <= va
            loads.append((prot, off, va, mem))
        else:
            assert ty == 0x6474e551 and prot == 6  # non-executable GNU_STACK
    sections = [struct.unpack_from("<10I", b, sh+i*ss) for i in range(n)]
    text, ro, bss = sections[1:4]
    assert text[2:5] == (6, entry, 180) and ro[2] == 2 and bss[1:3] == (8, 3)
    assert loads == [(5, 0, base, 180+text[5])] + (
        [(4, ro[4], ro[3], ro[5])] if ro[5] else []) + [(6, 0, bss[3], bss[5])]
    data = b[ro[4]:ro[4]+ro[5]]
    if not symbols:
        assert all(s[1] != 2 for s in sections) and b".symtab" not in b
        return None, data, ro[3]
    sym, strings = sections[4:6]
    assert sym[1] == 2 and sym[6] == 5 and sym[9] == 16 and sym[5] % 16 == 0
    funcs, maps = {}, []
    for i in range(1, sym[5]//16):
        key, value, size, info, _, sec = struct.unpack_from("<IIIBBH", b, sym[4]+16*i)
        label = b[strings[4]+key:].split(b"\0", 1)[0].decode()
        if info == 0:
            maps.append((label, value, sec))
        elif info == 0x12:
            assert sec == 1 and size and value % 4 == 0
            funcs[label] = value
        else:
            assert info == 1 and sec == 3
    assert maps == [("$a", entry, 1)] + ([("$d", ro[3], 2)] if data else [])
    assert RUNTIME <= funcs.keys() and funcs["_start"] == entry
    return funcs, data, ro[3]


def audit(elf, name, symbols):
    funcs, data, ro_addr = inspect_elf(elf, name, symbols)
    dump = run("llvm-objdump", "-d", "--mcpu=arm1176jzf-s", "--no-show-raw-insn", elf).stdout.decode()
    assert "elf32-littlearm" in dump and "<unknown>" not in dump and ".word" not in dump, elf
    bad = [line for line in dump.splitlines() if FORBIDDEN.search(line)]
    assert not bad, (elf, bad)
    if not symbols:
        return
    parts = re.split(r"(?m)^[0-9a-f]+ <(\w+)>:\s*\n", dump)
    bodies = dict(zip(parts[1::2], parts[2::2]))
    code = "".join(s for label, s in bodies.items() if label.startswith("fn_"))
    assert code and funcs.keys() <= bodies.keys()
    if name == "vtable":
        assert struct.unpack("<I", data) == (funcs["fn_1"],) and "blx" in code
    if name.startswith("tail"):
        assert re.search(r"ldr.*\[r11, #(?:0x)?8\]", code) and re.search(r"\bb\s+.*<fn_1>", code)
    if name.startswith("switch"):
        targets = {ro_addr+d for d in struct.unpack("<8i", data)}
        addresses = {int(pc, 16) for pc in re.findall(r"(?m)^\s*([0-9a-f]+):", bodies["fn_0"])}
        assert len(targets) == 8 and targets <= addresses
    if name == "bitops":
        assert all(op in code for op in ("umull", "smull", "clz", "ror", "rev"))
    if name == "division":
        assert all(f"<rt_{sign}divmod>" in code for sign in "us")
    if name == "magic":
        assert "umull" in code and "divmod" not in code
    if name == "sret":
        assert "r10" in bodies["fn_2"] and "<fn_0>" in bodies["fn_2"]
    if name.startswith("stack_align"):
        shift = 6 if name == "stack_align64" else 5
        assert re.search(rf"\blsr\s+r12, r12, #(?:0x)?{shift}\b", code)
    if name == "atomics_regdep":
        assert "mcr" not in bodies["fn_1"] and "mcr" in bodies["fn_0"]
    if name == "box":
        assert "<rt_alloc_aligned>" in code and "<rt_free_cell>" in code
    if name == "closure":
        assert "blx" in code and struct.unpack("<II", data) == (funcs["fn_1"], 42)
    if name.startswith("indexed"):
        bits, scale = map(int, name[7:].split("_"))
        if bits == 16:
            assert "ldrh" in code and not re.search(r"\b(?:ldr|str)h.*\blsl\b", code)
            assert re.search(rf"\badd\b.*lsl #(?:0x)?{scale.bit_length()-1}\b", code), code
        else:
            assert re.search(r"\bldrb\b.*\[r\d+, r" if bits == 8 else r"\bldr\b.*lsl #(?:0x)?2", code), code
    if name.startswith("divisible"):
        assert code.count("umull") >= 3 and "divmod" not in code
        if name == "divisible12":
            assert re.search(r"\btst\s+r[0-9], #(?:0x)?3\b", code)
    if name.startswith(("atomic8_", "atomic16_", "atomic32_")):
        bits, mode = name[6:].split("_")
        suffix = {"8": "b", "16": "h", "32": ""}[bits]
        assert all(re.search(rf"\b{op}{suffix}\b", code) for op in ("ldrex", "strex"))
        assert ("mcr" in code) == (mode == "ordered")
        assert ("<rt_futex_wait_eq>" if bits == "32" else "yield") in code
    if name == "counter":
        assert "<rt_spawn>" in code and "<rt_join>" in code and "ldrex" in bodies["fn_1"]
    if name == "barrier":
        assert "<rt_global_barrier>" in code and "svc" in bodies["rt_global_barrier"]
    if name == "hosted":
        for stub in ("rt_argc", "rt_argv", "rt_getenv", "rt_read_fd", "rt_write_fd", "rt_mono_nanos"):
            assert f"<{stub}>" in code and "r10" not in bodies[stub]
        assert re.search(r"\bstr\s+r10, (\[sp[^]]*\]).*<rt_argc>.*\bldr\s+r10, \1", code, re.S), code


def oracle(src, concurrent=False):
    flags = ["--explore", "--max-depth", "256", "--max-states", "8192"] if concurrent else []
    report = run(BIN/"lambek_vm", *flags, src).stdout.decode()
    if concurrent:
        assert "STUCK false" in report and "TRAPPED false" in report, report
        assert int(re.search(r"STATES (\d+)", report)[1]) < 8192, report
    else:
        assert "LEAKS 0\n" in report, report
    # The Linux startup wrapper returns the first word of a multi-result main.
    outcomes = re.findall(r"^OUTCOME (?:halted|exited) (\d+)(?: \d+)*\nIO(.*)$", report, re.M)
    assert len(outcomes) == 1, report
    status, io = outcomes[0]
    return int(status) % 256, b"".join(v.encode()+b"\n" for v in io.split())


def check(work, src, opt="--no-opt", *, symbols=True, reference=None, env=(), argv=(), stdin=b""):
    name = src.stem
    expected = oracle(reference or src, name == "counter")
    flags = [opt, "-j", "2"] + ([] if symbols else ["--no-symtab"])
    images = []
    for cli, suffix in ((NATIVE, ".native"), (BUILD, ".tool")):
        elf = work/(name+suffix)
        run(*cli, src, *flags, "-o", elf)
        audit(elf, name, symbols)
        images.append(elf)
    assert images[0].read_bytes() == images[1].read_bytes(), (name, flags)
    # Both drivers produced the same bytes. Execute the image once.
    cmd = ["qemu-arm-static", "-cpu", "arm1176"]
    for entry in env:
        cmd.extend(["-E", entry])
    p = subprocess.run([*cmd, images[0], *argv], input=stdin, capture_output=True, timeout=15)
    assert (p.returncode, p.stdout, p.stderr) == (*expected, b""), (name, flags, expected, p)
    print("PASS", name, *flags, flush=True)


def division(literal):
    # The second argument remains live across every software divide. Expose all
    # 32 bits of each result, including wraparound and the remainder sign.
    main, helpers = [], []
    dst = 0
    for x, y in [(0x80000000, 0xffffffff), (0xfffffff1, 7), (3, 99), (0xffffffff, 1),
                 (0xffffffff, 0x80000000), (0x87654321, 0xfffffff9), (0x7fffffff, 5)]:
        main += [const(dst, x), const(dst+1, 0x12345678), const(dst+2, y)]
        a = dst
        dst += 3
        for op in ("srem-nz", "sdiv-nz", "urem-nz", "udiv-nz"):
            count = 2 if literal else 3
            i = len(helpers)+1
            ops = [const(2, y)] if literal else []
            ops += ["%2 br-nz", "case 0 (%3) =>", f"%0 %3 {op} -> %4",
                    "%4 %1 xor -> %5", ret(5), "case 1 =>", ret(1), "end-branch"]
            helpers.append(function(i, ops, params=["u32"]*count))
            main += [w32.call(i, range(a, a+count), dst), emit(dst)]
            dst += 1
    return program(function(0, main+[ret(dst-1, [0])], effects=["io"]), *helpers)


def sret():
    results = " ".join(["u32"]*6)
    args = range(6)
    callee = function(1, [f"{values(reversed(args))} ret"], params=["u32"]*6, result=results)
    out = range(6, 12)
    ops = [const(i, 41+i) for i in args]
    ops += [f"{values(args)} call &1 -> {values(out)}"]
    ops += [emit(i) for i in out]
    ops += [f"{values(out)} ret  # (@0)"]
    return program(function(0, ops, effects=["io"], result=results), callee)


def module(*funcs, decls=(), flags=()):
    head = f"lirt v1 w32 main &0 flags [{' '.join(flags)}]"
    return "\n\n".join([head, *decls, *funcs]) + "\n"


def indexed(bits, scale):
    # Multiplication before the refinement lets ISel combine the factor
    # with the element stride. Each possible wrong scale reads different bytes.
    size = bits//8
    data = bytes(range(1, 25)).hex()
    table = f'static D0 align 4 ty u{bits} bytes "{data}"'
    main = function(0, [const(0, 2), w32.call(1, [0], 1), emit(1), ret(1, [0])], effects=["io"])
    ops = ["static-ptr[D0] -> ('0 '1 %1 %2)", const(3, scale//size),
           "%0 %3 mul -> %4", "%4 %2 br-lt", "case 0 (%5) =>",
           "%5 %2 split-idx-pos -> ('2 '3 %6 %7 %8)", "%7 one-len -> %9",
           "%9 %8 len-join -> %10", f"%1 %6 %10 ptr-split[{size}] -> (%11 %12)",
           f"%12 %9 %8 ptr-split[{size}] -> (%13 %14)", "# static-cap -> @1",
           "%13 %7 load -> (%15)  # @1", "# @1 drop-imm",
           "%15 to-word -> %16", ret(16), "case 1 =>", ret(0), "end-branch"]
    return module(main, function(1, ops, params=["u32"]), decls=[table])


def divisible(stride):
    # Walk every prefix of a byte array. Both predicates must agree. Carry
    # the loop index, sum, base and length across the reciprocal multiplies.
    size = 4 if stride == 12 else 1
    fields = " ".join(f"{i}:u{8*size}" for i in range(0, stride, size))
    layout = f"type T0 size {stride} align {size} disc unit pools 0\n  arm fields ({fields}) pads ()\nend-type"
    table = f'static D0 align 4 ty u8@1 bytes "{bytes(61).hex()}"'
    ops = ["static-ptr[D0] -> ('0 '1 %0 %1)", const(2, 0), const(3, 1), const(4, 255),
           "(%2 %2) loop (%5:u32 %6:u32)  # (@0) -> (@1:stack-top[0 s0])",
           "%5 %1 br-lt", "case 0 (%7) =>",
           "%7 %1 split-idx-pos -> ('2 '3 %8 %9 %10)", "%9 one-len -> %11",
           "%11 %10 len-join -> %12", "%0 %8 %12 ptr-split[1] -> (%13 %14)",
           "%5 %3 add -> %15", f"%8 br-div-len[{stride}]", "case 0 (%16) =>",
           "%13 %8 br-pool-cast-pod[T0]", "case 0 (%17 %18) =>",
           "%16 to-word -> %19", "%18 to-word -> %20",
           "%6 %19 add -> %21", "%21 %20 add -> %22",
           "(%15 %22) cont-loop  # (@1)", "case 1 =>", ret(4), "end-branch",
           "case 1 =>", "%13 %8 br-pool-cast-pod[T0]", "case 0 (%23 %24) =>",
           ret(4), "case 1 =>", "(%15 %6) cont-loop  # (@1)", "end-branch",
           "end-branch", "case 1 =>", ret(6), "end-branch", "end-loop"]
    return module(function(0, ops), decls=[layout, table])


def closure():
    # A two-word static environment contains the implementation and its payload.
    decls = [
        "type T0 size 8 align 4 disc unit pools 0\n  arm fields (0:P0[; word] 4:u32) pads ()\nend-type",
        "pack P0 pools 0 slots 1 disc unit send sync\n  arm (fn-ptr[S1])\nend-pack",
        "sig S0 forall[$0] () -> (u32)  # (pool-cap[$0 imm ro]) -> ()",
        "sig S1 forall[$0 '0 '1] (ptr[T0 $0 '0 '1] is-one[8 '0 '1]) -> (u32)  # (pool-cap[$0 imm ro]) -> ()",
        'static D0 align 4 ty T0 bytes "000000002a000000" relocs (fn-ptr(0 &1))',
    ]
    ops = ["static-ptr[D0] -> ('0 '1 %0 %1)", const(2, 99), "%1 br-uncons-len",
           "case 0 (%3) =>", ret(2), "case 1 ('2 %4 %5) =>",
           "%4 one-len -> %6", "%0 %6 %5 ptr-split[8] -> (%7 %8)", "# static-cap -> @1",
           "%7 %4 mk-closure[S0 0] -> %9  # @1",
           "() call closure(%9) subst[$0:=static] -> (%10)  # (@1) -> ()",
           ret(10), "end-branch"]
    impl = "\n".join([
        "fn fast &1 forall[$0 '0 '1] (%0:ptr[T0 $0 '0 '1] %1:is-one[8 '0 '1]) -> (u32)  # (@0:pool-cap[$0 imm ro]) -> ()",
        "  %0 %1 ptr-field[T0 0 1] -> (%2 %3)",
        "  %2 %3 load -> (%4)  # @0",
        "  # @0 drop-imm",
        "  (%4) ret",
        "end-fn",
    ])
    return module(function(0, ops), impl, decls=decls)


def atomic_cell(bits):
    # A singleton stack interval with a full atomic capability in slot @9.
    w, size = f"u{bits}", bits//8
    return [const(0, 93), const(1, 4, w), const(2, 8, w), const(3, 12, w),
            f"push-stack[{size} {size}] -> (c0 '0 '1 s1 %4 %5 %6)  # @3 -> (@4 @5 @6)",
            f"%4 br-div-len[{size}]", "case 0 (%7) =>", "%7 br-uncons-len",
            "case 0 (%8) =>", "%0 exit  # @1", "case 1 ('2 %9 %10) =>", "%10 br-uncons-len",
            "case 0 (%11) =>", "%11 %9 cast-pos-val -> %14",
            f"%5 %6 %7 cast-mem[{w}] -> %15  # @6 -> @7",
            "%15 %14 (%1) put  # @7 -> @8",
            "# %15 %14 @8 promote-atomic -> @9"]


def finish_cell(cap, dst, result, extra_close=()):
    return [f"# %15 %14 @{cap} demote-atomic -> @{cap+1}",
            f"# @{cap+1} drop-mem -> @{cap+2}",
            f"%15 uncast-mem -> %{dst}  # @{cap+2} -> @{cap+3}",
            f"%{dst} pop-stack  # @4 @5 @{cap+3} -> @{cap+4}",
            ret(result, [0, 1, 2]),
            *extra_close,
            "case 1 ('3 %12 %13) =>", "%0 exit  # @1", "end-branch",
            "end-branch", "case 1 =>", "%0 exit  # @1", "end-branch"]


def atomic(bits, ordered):
    w = f"u{bits}"
    store, rmw, cas, load = (("release", "acqRel", "seqCst acquire", "acquire") if ordered else
                             ("relaxed", "relaxed", "relaxed relaxed", "relaxed"))
    ops = atomic_cell(bits)
    # Wait while equal to 4 after storing 8. The futex must return EAGAIN
    # and the subword loops must observe the mismatch on their first load.
    ops += [f"%15 %14 (%2) atomic-store[{w} {store} system]  # @9 @0",
            f"%15 %14 %1 atomic-wait-eq[{w}]  # @9 @0",
            f"%15 %14 %1 atomic-rmw[add {w} {rmw} system] -> %16  # @9 @0",
            f"%15 %14 (%3) (%1) atomic-cas[{w} strong {cas} system] -> (%17) %18  # @9 @0",
            f"%15 %14 (%3) (%2) atomic-cas[{w} strong {cas} system] -> (%19) %20  # @9 @0",
            f"%15 %14 atomic-load[{w} {load} system] -> (%21)  # @9 @0"]
    # Report old values and both CAS flags independently.
    for dst, reg in enumerate((16, 17, 18, 19, 20, 21), 22):
        ops += [f"%{reg} to-word -> %{dst}", f"%{dst} io-emit  # @2"]
    return program(function(0, ops+finish_cell(9, 28, 27), effects=["sync", "exit", "io"]))


def counter():
    # Parent and child each own half of the same atomic cell. Pass six
    # physical words, then return five in reverse order through the thunk.
    work = "  %0 %1 %2 atomic-rmw[add u32 relaxed system]  # @1 @0"
    worker = "\n".join([
        "fn fast &1 forall[c0 '0 '1] (%0:ptr[u32 c0 '0 '1] %1:is-one[4 '0 '1] %2:u32 %3:u32 %4:u32 %5:u32 %6:u32) -> (u32 u32 u32 u32 u32)  # (@0:effect[sync] @1:atomic[u32 c0 '0 '1 1/2]) -> (effect[sync] atomic[u32 c0 '0 '1 1/2])",
        *[work]*4,
        "  (%6 %5 %4 %3 %2) ret  # (@0 @1)",
        "end-fn",
    ])
    ops = atomic_cell(32) + [
        "# @9 split-cap[1/2 1/2] -> (@10 @11)",
        const(16, 16), const(17, 20),
        "(%15 %14 %1 %2 %3 %16 %17) br-spawn[&1] subst[c0:=c0 '0:='0 '1:='1]  # (@11) @0",
        "case 0 (^0 %18 | @12) =>",
        *["%15 %14 %1 atomic-rmw[add u32 relaxed system]  # @10 @0"]*4,
        "%18 thread-join -> (%19 %20 %21 %22 %23)  # @12 -> (@13)",
        "# @10 @13 join-cap -> @14",
        "%15 %14 atomic-load[u32 acquire system] -> (%24)  # @14 @0",
        *[f"%{i} io-emit  # @2" for i in range(19, 25)],
        *finish_cell(14, 25, 24, extra_close=("case 1 =>", "%0 exit  # @1", "end-branch")),
    ]
    return program(function(0, ops, effects=["sync", "exit", "io"]), worker)


def barrier():
    ops = [const(0, 23), "fence[globalExpedited]  # @0", ret(0, [0])]
    return program(function(0, ops, effects=["sync"]))


def hosted(model):
    # lambek_vm runs with noExtern. Model just the Linux boundary on fixed
    # inputs. Decimal lines let ioEmit reproduce the exact bytes of write_fd.
    calls = [("rt_argc", 0), ("rt_argv", 3), ("rt_getenv", 4), ("rt_read_fd", 3),
             ("rt_write_fd", 3), ("rt_mono_nanos", 0)]
    externs = [f'extern E{i} sysv "{name.encode().hex()}" stack 64 ({" ".join(["u32"]*n)}) -> (u32)'
               for i, (name, n) in enumerate(calls)]
    key = b"LAMBEK_ARMV6"
    table = f'static D0 align 1 ty u8@1 bytes "{key.hex()}"'
    ops = ["push-stack[32 16] -> (c0 '0 '1 s1 %0 %1 %2)  # @1 -> (@2 @3 @4)",
           "%1 ptr-addr -> %3", "static-ptr[D0] -> ('2 '3 %4 %5)",
           "%4 ptr-addr -> %6", const(7, len(key)), const(8, 0), const(9, 1),
           const(10, 4), const(11, 123), const(12, 456), const(13, 789)]

    def invoke(i, args, dst, value, line=None):
        if model:
            if line is not None:
                ops.append(emit(line))
            ops.append(const(dst, value))
        else:
            ops.append(f"{values(args)} call E{i} -> (%{dst})")

    invoke(5, [], 14, 100)
    invoke(0, [], 15, 2)
    ops.append(emit(15))
    invoke(1, [9, 3, 10], 16, 4)
    # Always write the four-byte test window. Check the returned lengths
    # separately so a syscall error can never become a write length.
    invoke(4, [9, 3, 10], 17, 4, 11)
    invoke(2, [6, 7, 3, 10], 18, 4)
    invoke(4, [9, 3, 10], 19, 4, 12)
    invoke(3, [8, 3, 10], 20, 4)
    invoke(4, [9, 3, 10], 21, 4, 13)
    invoke(5, [], 22, 200)
    ops += [emit(i) for i in (16, 18, 20)]
    # Subtract modulo 2^32 so a clock wrap during the test is harmless.
    ops += ["%22 %14 sub -> %23", "%8 %23 lt -> %24", emit(24),
            "%17 %19 add -> %25", "%25 %21 add -> %26",
            "%1 pop-stack  # @2 @3 @4 -> @5", ret(26, [0])]
    body = function(0, ops, effects=["io"]).replace("fn fast &0", "fn sysv &0")
    return module(body, decls=[table, *([] if model else externs)],
                  flags=() if model else ("extern",))


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        options(work)
        examples = sorted((EXAMPLES/"w32").glob("*.lirt"))
        assert {"atomics_regdep", "box", "option_box", "stack_align32", "vtable"} <= {p.stem for p in examples}
        for src in examples:
            for opt in ("--opt", "--no-opt"):
                check(work, src, opt)
        check(work, EXAMPLES/"w32/vtable.lirt", "--opt", symbols=False)
        align = (EXAMPLES/"w32/stack_align32.lirt").read_text()
        fixtures = dict(bitops=w32.bitops(), division=division(False), magic=division(True),
                        narrow=w32.narrow_division(), tail5=w32.tail(5), tail12=w32.tail(12),
                        sret=sret(), switch=w32.switch(8, 5), switch_default=w32.switch(8, 9),
                        stack_align64=align.replace("push-stack[32 32]", "push-stack[64 64]")
                                           .replace("br-aligned[32]", "br-aligned[64]")
                                           .replace("const.u32 31", "const.u32 63"))
        fixtures["closure"] = closure()
        for bits, scale in [(8, 1), (16, 2), (16, 4), (16, 8), (32, 4)]:
            fixtures[f"indexed{bits}_{scale}"] = indexed(bits, scale)
        for stride in (3, 5, 12):
            fixtures[f"divisible{stride}"] = divisible(stride)
        for bits in (8, 16, 32):
            for mode in ("relaxed", "ordered"):
                fixtures[f"atomic{bits}_{mode}"] = atomic(bits, mode == "ordered")
        fixtures.update(counter=counter(), barrier=barrier())
        reference = work/"linux_model.lirt"
        reference.write_text(hosted(True))
        linux = work/"hosted.lirt"
        linux.write_text(hosted(False))
        check(work, linux, reference=reference, env=["LAMBEK_ARMV6=456\n"],
              argv=["123\n"], stdin=b"789\n")
        for name, source in fixtures.items():
            src = work/f"{name}.lirt"
            src.write_text(source)
            check(work, src)
            if name.startswith("atomic") or name in ("counter", "barrier"):
                check(work, src, "--opt")


if __name__ == "__main__":
    main()
