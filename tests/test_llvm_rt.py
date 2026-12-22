#!/usr/bin/env python3
"""Link and run the freestanding LLVM ABI on Linux x86-64 and AArch64."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = b"0\n55\n18446744073709551615\n"
LSE = re.compile(r"\b(?:cas|swp|(?:ld|st)(?:add|clr|eor|set|smax|smin|umax|umin))\w*\b")


def run(*cmd, data=None, check=True):
    p = subprocess.run(cmd, cwd=ROOT, input=data, capture_output=True, timeout=60)
    if check and p.returncode:
        raise ValueError(f"{cmd} exited {p.returncode}: {(p.stdout + p.stderr)!r}")
    return p


def tool(name):
    path = shutil.which(name)
    if not path:
        raise ValueError(f"missing {name}")
    return path


def linker():
    prefix = run("lean", "--print-prefix").stdout.decode().strip()
    bundled = Path(prefix) / "bin/ld.lld"
    return bundled if bundled.is_file() else tool("ld.lld")


def lean(query):
    p = subprocess.run(["flock", "/tmp/lambek-v2-lake.lock", "lake", "env", "lean", "--stdin"],
                       env=dict(os.environ, LEAN_NUM_THREADS="1"), cwd=ROOT, input=query.encode(),
                       capture_output=True, timeout=180)
    if p.returncode:
        raise ValueError((p.stdout + p.stderr).decode())
    return p.stdout.decode()


def runtime_abi(arch):
    query = f"""import LambekEmit.RuntimeABI
open LambekEmit
#eval IO.println (TargetArch.{arch}.triple)
#eval IO.println (TargetArch.{arch}.dataLayout)
#eval IO.println (TargetArch.{arch}.ldEmulation)
#eval IO.println maxSpawnPacketBytes
#eval IO.println entrySignature
#eval IO.print runtimeDecls
"""
    return lean(query).split("\n", 5)


SMOKE = """
@go = internal global i32 0, align 4
@startup = internal global i64 0, align 8

; Keep both ends of a 96 KiB frame live across the start gate, even under -O2.
define internal void @worker(ptr %pkt) noinline optnone {
  %frame = alloca [98304 x i8], align 16
  %end = getelementptr i8, ptr %frame, i64 98296
  %input = load <4 x i64>, ptr %pkt, align 8
  %first = extractelement <4 x i64> %input, i32 0
  store volatile i64 %first, ptr %frame
  store volatile i64 100, ptr %end
  br label %wait
wait:
  %go = load atomic i32, ptr @go acquire, align 4
  %ready = icmp ne i32 %go, 0
  br i1 %ready, label %compute, label %wait
compute:
  %a = load volatile i64, ptr %frame
  %b = load volatile i64, ptr %end
  %sum0 = add i64 %a, %b
  %before = load i64, ptr @startup
  %now = call i64 @rt_has_feat(i64 9)
  %diff = xor i64 %before, %now
  %sum = add i64 %sum0, %diff
  %rest = add <4 x i64> %input, <i64 0, i64 200, i64 300, i64 400>
  %result = insertelement <4 x i64> %rest, i64 %sum, i32 0
  store <4 x i64> %result, ptr %pkt, align 8
  ret void
}

define internal i1 @check_cell(i64 %align) {
  %p = call ptr @rt_alloc_aligned(i64 4096, i64 %align)
  %null = icmp eq ptr %p, null
  br i1 %null, label %fail, label %test
fail:
  ret i1 false
test:
  %addr = ptrtoint ptr %p to i64
  %mask = sub i64 %align, 1
  %low = and i64 %addr, %mask
  %aligned = icmp eq i64 %low, 0
  %last = getelementptr i8, ptr %p, i64 4088
  store volatile i64 12345, ptr %last, align 1
  %value = load volatile i64, ptr %last, align 1
  call void @rt_free_cell(ptr %p, i64 4096)
  %matches = icmp eq i64 %value, 12345
  %ok = and i1 %aligned, %matches
  ret i1 %ok
}

ENTRY {
  %probe = call i64 @rt_has_feat(i64 9)
  store i64 %probe, ptr @startup
  call void @rt_io_emit(i64 0)
  call void @rt_io_emit(i64 55)
  call void @rt_io_emit(i64 18446744073709551615)

  %cell = call i1 @check_cell(i64 64)
  %large = call i1 @check_cell(i64 65536)
  %zero = call ptr @rt_alloc_aligned(i64 0, i64 8)
  %bad = call ptr @rt_alloc_aligned(i64 1, i64 3)
  %wrap = call ptr @rt_alloc_aligned(i64 -17, i64 64)
  %z = icmp eq ptr %zero, null
  %b = icmp eq ptr %bad, null
  %w = icmp eq ptr %wrap, null
  %valid = and i1 %cell, %large
  %invalid = and i1 %z, %b
  %rejected = and i1 %invalid, %w
  %allocOK = and i1 %valid, %rejected
  br i1 %allocOK, label %clock, label %allocFail
allocFail:
  ret i64 1
clock:
  %start = call i64 @rt_mono_nanos()
  call void @rt_global_barrier()
  %stop = call i64 @rt_mono_nanos()
  %positive = icmp sgt i64 %start, 0
  %ordered = icmp sge i64 %stop, %start
  %clockOK = and i1 %positive, %ordered
  br i1 %clockOK, label %raw, label %clockFail
clockFail:
  ret i64 2
raw:
  %r = call i64 @rt_read_fd(i64 -1, ptr @go, i64 1)
  %s = call i64 @rt_write_fd(i64 -1, ptr @go, i64 1)
  %f = call i64 @rt_futex_wait_eq(ptr @go, i32 1)
  %readOK = icmp eq i64 %r, -9
  %writeOK = icmp eq i64 %s, -9
  %futexOK = icmp eq i64 %f, -11
  %fdOK = and i1 %readOK, %writeOK
  %rawOK = and i1 %fdOK, %futexOK
  br i1 %rawOK, label %setup, label %rawFail
rawFail:
  ret i64 3
setup:
  %handles = alloca [4 x ptr], align 8
  %pkt = alloca <4 x i64>, align 16
  %oversize = call ptr @rt_spawn(ptr @worker, ptr null, i64 70000)
  %limitOK = icmp eq ptr %oversize, null
  br i1 %limitOK, label %spawn, label %limitFail
limitFail:
  ret i64 4
spawn:
  %i = phi i64 [0, %setup], [%next, %spawned]
  %seed = insertelement <4 x i64> poison, i64 %i, i32 0
  %offset = shufflevector <4 x i64> %seed, <4 x i64> poison, <4 x i32> zeroinitializer
  %args = add <4 x i64> %offset, <i64 10, i64 20, i64 30, i64 40>
  store <4 x i64> %args, ptr %pkt, align 16
  %h = call ptr @rt_spawn(ptr @worker, ptr %pkt, i64 32)
  %failed = icmp eq ptr %h, null
  br i1 %failed, label %spawnFail, label %spawned
spawnFail:
  call void @rt_exit(i64 5)
  unreachable
spawned:
  %slot = getelementptr ptr, ptr %handles, i64 %i
  store ptr %h, ptr %slot
  %next = add i64 %i, 1
  %all = icmp eq i64 %next, 4
  br i1 %all, label %release, label %spawn
release:
  store atomic i32 1, ptr @go release, align 4
  br label %join
join:
  %j = phi i64 [0, %release], [%after, %joined]
  %pos = getelementptr ptr, ptr %handles, i64 %j
  %handle = load ptr, ptr %pos
  call void @rt_join(ptr %handle, ptr %pkt, i64 32)
  %out = load <4 x i64>, ptr %pkt, align 16
  %base = insertelement <4 x i64> poison, i64 %j, i32 0
  %idx = shufflevector <4 x i64> %base, <4 x i64> poison, <4 x i32> zeroinitializer
  %expected = add <4 x i64> %idx, <i64 110, i64 220, i64 330, i64 440>
  %match = icmp eq <4 x i64> %out, %expected
  %bits = bitcast <4 x i1> %match to i4
  %ok = icmp eq i4 %bits, -1
  br i1 %ok, label %joined, label %joinFail
joinFail:
  ret i64 6
joined:
  %after = add i64 %j, 1
  %done = icmp eq i64 %after, 4
  br i1 %done, label %success, label %join
success:
  ret i64 0
}
"""


def audit(elf, arch):
    headers = run("llvm-readelf", "-lW", elf).stdout.decode()
    if "LOAD" not in headers or re.search(r"\b(INTERP|DYNAMIC)\b", headers):
        raise ValueError(f"{arch} expected static ELF:\n{headers}")
    dump = run("llvm-objdump", "-d", "--no-show-raw-insn", elf).stdout.decode()
    if "<unknown>" in dump or "__atomic_" in dump:
        raise ValueError(f"{arch} unknown instruction or atomic libcall")
    if arch == "aarch64":
        if LSE.search(dump):
            raise ValueError("AArch64 LSE instruction")
        if any(line.split()[-1] != "0x10000" for line in headers.splitlines()
               if line.strip().startswith("LOAD ")):
            raise ValueError("expected 64 KiB PT_LOAD alignment")


def build(work, clang, ld, arch, name="smoke", ir=None, v3=False):
    triple, layout, emulation, limit, entry, decls = runtime_abi(arch)
    if int(limit) != 65504:
        raise ValueError(f"unexpected packet limit {limit}")
    arm = arch == "aarch64"
    flags = ["-march=armv8-a", "-mno-outline-atomics"] if arm else ["-mcx16"]
    if v3:
        flags = ["-march=x86-64-v3"]
    pages = ["-z", "max-page-size=0x10000", "-z", "common-page-size=0x10000"] if arm else []
    if ir is None:
        ir = f'target datalayout = "{layout}"\ntarget triple = "{triple}"\n'
        ir += decls + SMOKE.replace("ENTRY", entry)
    obj = work / f"{arch}_{name}.o"
    rt = work / f"rt_{arch}.o"
    elf = work / f"{arch}_{name}"
    run("opt", "-passes=verify", "-disable-output", "-", data=ir.encode())
    run(clang, f"--target={triple}", *flags, "-Werror", "-O3", "-x", "ir", "-c", "-", "-o", obj,
        data=ir.encode())
    run(clang, f"--target={triple}", "-c", ROOT / f"runtime/llvm_rt_{arch}.s", "-o", rt)
    run(ld, "-m", emulation, "--static", "-nostdlib", *pages, obj, rt, "-o", elf)
    audit(elf, arch)
    return elf


def feature_ir(arch):
    triple, layout, _, _, entry, decls = runtime_abi(arch)
    ir = f'target datalayout = "{layout}"\ntarget triple = "{triple}"\n'
    ir += decls + entry + " {\n"
    for i, bit in enumerate([*range(65), 65, 73, -1]):
        ir += f"  %b{i} = call i64 @rt_has_feat(i64 {bit})\n"
        ir += f"  call void @rt_io_emit(i64 %b{i})\n"
    return ir + "  ret i64 0\n}\n"


def host_mask():
    flags = next(line for line in Path("/proc/cpuinfo").read_text().splitlines()
                 if line.startswith("flags")).split()
    avx = "avx" in flags
    avx2 = avx and "avx2" in flags
    zmm = avx and all(f in flags for f in ("avx512f", "avx512bw", "avx512vl"))
    bits = ["cx16" in flags, avx2, avx and "fma" in flags, zmm, False,
            "ssse3" in flags, "pclmulqdq" in flags, avx2 and "vpclmulqdq" in flags,
            zmm and "avx512_vnni" in flags, "popcnt" in flags]
    return sum(int(b) << i for i, b in enumerate(bits))


def check_simd(runner, features, elf, expected_mask=None):
    bits = list(map(int, run(*runner, features, "extra", "argv").stdout.split()))
    if len(bits) != 68 or any(bits[10:]) or not set(bits) <= {0, 1}:
        raise ValueError(f"invalid feature bits {bits}")
    mask = sum(b << i for i, b in enumerate(bits))
    if expected_mask is not None and mask != expected_mask:
        raise ValueError(f"{runner} feature mask {mask:#x} != {expected_mask:#x}")
    if (bits[7] and not bits[1]) or (bits[8] and not (bits[3] or bits[4])):
        raise ValueError(f"inconsistent feature bits {bits}")
    got = run(*runner, elf).stdout
    seed = int(got.splitlines()[0])
    oracle = lean(f"""import LambekEmit.Tests
#eval show IO Unit from do
  let some words := LambekEmit.Tests.simdOracle {seed} {mask} | throw (IO.userError "stuck")
  for w in words do IO.println w
""").encode()
    if got != oracle:
        a, b = got.splitlines(), oracle.splitlines()
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{elf.name} seed {seed} mask {mask:#x} word {i}: {a[i:i+1]} != {b[i:i+1]}")
    print(f"PASS  {' '.join([*runner, elf.name])}  feature mask {mask:#05x}, "
          f"{len(got.splitlines())} words agree with LambekSpec")


def check_intrinsics(arch, ir):
    attrs = dict(re.findall(r'attributes #(\d+) = \{ "target-features"="([^"]*)" \}', ir))
    expected = ({"+ssse3": "x86.ssse3.pshuf.b.128", "+avx2": "x86.avx2.pshuf.b",
                 "+avx512f": "x86.avx512.pshuf.b.512", "+pclmul": "x86.pclmulqdq(",
                 "+avx2,+vpclmulqdq": "x86.pclmulqdq.256",
                 "+avx512f,+avx512bw,+avx512vl,+vpclmulqdq": "x86.pclmulqdq.512"}
                if arch == "x86_64" else {"+aes": "aarch64.neon.pmull64"})
    bodies = re.findall(r"^define internal .*?@fn_\d+\(.*?\) nounwind #(\d+) \{\n([^}]+)\}",
                        ir, re.MULTILINE)
    for features, intrinsic in expected.items():
        wanted = set(features.split(","))
        if not any(wanted.issubset(attrs[group].split(","))
                   and "@llvm." + intrinsic in body and "@__lambek_" not in body
                   for group, body in bodies):
            raise ValueError(f"{arch} missing direct {intrinsic} under {features}")



def simd_tests(work, clang, ld, arch, runner, lirt):
    features = build(work, clang, ld, arch, "features", feature_ir(arch))
    cli = ROOT / ".lake/build/bin/lambek_llvm"
    ir = run(cli, lirt, "--target", arch).stdout.decode()
    check_intrinsics(arch, ir)
    elf = build(work, clang, ld, arch, "simd", ir)
    dump = run("llvm-objdump", "-d", elf).stdout.decode()
    ops = ("tbl", "pmull") if arch == "aarch64" else ("pshufb", "vpshufb", "pclmulqdq", "vpclmulqdq")
    for op in ops:
        if not re.search(rf"\b{op}\b", dump):
            raise ValueError(f"{arch} missing {op}")
    if arch == "aarch64":
        check_simd([*runner, "-cpu", "max"], features, elf, 0x350)
        check_simd([*runner, "-cpu", "cortex-a53"], features, elf, 0x250)
    else:
        mask = host_mask()
        check_simd([], features, elf, mask)
        v3 = build(work, clang, ld, arch, "simd_v3", ir, v3=True)
        check_simd([], features, v3, mask)
        qemu = shutil.which("qemu-x86_64-static") or shutil.which("qemu-x86_64")
        if qemu:
            check_simd([qemu, "-cpu", "max"], features, elf)
            check_simd([qemu, "-cpu", "qemu64,-ssse3,-popcnt,-pclmulqdq"], features, elf, 1)



def orchard(*args):
    for attempt in range(3):
        p = run("orchard", *args, check=False)
        if p.returncode == 0:
            return p.stdout
        if p.returncode not in (14, 255) or attempt == 2:
            raise ValueError(f"orchard {args} exited {p.returncode}: {(p.stdout + p.stderr)!r}")
        time.sleep(0.3 * (attempt + 1))


def hardware(elf):
    remote = f"/tmp/{elf.parent.name}"
    path = f"{remote}/smoke"
    orchard("exec", "--", "mkdir", "-m", "700", remote)
    try:
        orchard("push", elf, path)
        reply = orchard("exec", "--", "sh", "-c", f"chmod +x {path} || exit 1; {path}; "
                        "printf 'LAMBEK_EXIT=%d\\n' \"$?\"")
        stdout, sep, status = reply.rpartition(b"LAMBEK_EXIT=")
        if not sep or not status.strip().isdigit():
            raise ValueError(f"bad Orchard reply {reply!r}")
        verify("Apple A10", int(status), stdout)
    finally:
        orchard("exec", "--", "rm", "-f", path)
        orchard("exec", "--", "rmdir", remote)


def verify(name, code, stdout):
    if code or stdout != EXPECTED:
        raise ValueError(f"{name} exited {code}, stdout {stdout!r}")
    print(f"PASS  {name}  exact stdout, cells, clock, barrier, fd/futex, 4 workers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hw", action="store_true", help="also run on Apple A10 via Orchard")
    args = parser.parse_args()
    clang, ld = tool("clang"), linker()
    with tempfile.TemporaryDirectory(prefix="lambek_llvm_rt_") as tmp:
        lirt = Path(tmp) / "simd.lirt"
        lirt.write_text(lean("""import LambekText.PrintLirt
import LambekEmit.Tests
#eval IO.println (LambekText.printLirt LambekEmit.Tests.simdProgram)
"""))
        for arch in ("x86_64", "aarch64"):
            elf = build(Path(tmp), clang, ld, arch)
            runner = [shutil.which("qemu-aarch64-static") or tool("qemu-aarch64")] if arch == "aarch64" else []
            p = run(*runner, elf, check=False)
            verify(" ".join([*runner, arch]), p.returncode, p.stdout)
            simd_tests(Path(tmp), clang, ld, arch, runner, lirt)
            if args.hw and arch == "aarch64":
                hardware(elf)
    print("PASS  static ELFs, 0 unknown instructions, 0 LSE, 0 dynamic dependencies")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
