#!/usr/bin/env python3
"""Verify the five Isabelle Introsort entries and benchmark Linux x86-64 sorts.

Requires the built Lambek tools and Isabelle sessions, x86-run, QEMU, GCC,
Clang, LLD, binutils, llvm-strip and the Isabelle MLton and Poly/ML bundles.
All generated build inputs and executables live in one temporary directory.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import os
from pathlib import Path
import platform
import random
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
MODEL = ROOT / ".lake/packages/x86/x86-run/.lake/build/bin/x86-run"
_ISABELLE = shutil.which("isabelle")
CONTRIB = (Path(_ISABELLE).resolve().parents[1] if _ISABELLE else Path.home() / ".local/opt/Isabelle2026") / "contrib"
ENTRIES = ("smoke", "check_seq", "check_par", "bench_seq", "bench_par")
PREFIX = "Introsort.entry_introsort_"
NATIVE, ARM, LLVM, SIM = "Native x86-64", "Native AArch64", "LLVM -O3", "x86-run"
GPP, CLANG, C, MLTON, POLY = "g++ std::sort", "clang++ std::sort", "gcc qsort", "Opt MLton", "Opt Poly/ML"
SIZES = (0, 1, 2, 3, 15, 16, 17, 31, 32, 33, 64, 257, 4096, 16385)
DEPTHS = range(5)
PATTERNS = ("Random", "Reversed", "Sorted", "Organ-pipe", "Few-unique", "Sawtooth")
SCALING = (0, 1, 4)
MASK = (1 << 64) - 1


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(work, *cmd, data=b"", code=0, context="", timeout=120, **env):
    p = subprocess.run(cmd, input=data, capture_output=True, cwd=work, timeout=timeout,
                       env={**os.environ, "TMPDIR": str(work), "LC_ALL": "C", **env})
    if p.returncode != code:
        raise RuntimeError(f"{context} {cmd} exited {p.returncode}, expected {code}\n"
                           f"{p.stdout[:4000]!r}\n{p.stderr[-4000:]!r}")
    return p.stdout


def profile(work, elf, target):
    static = target in (NATIVE, ARM, LLVM)
    if static:
        image = elf.read_bytes()
        kind, machine = struct.unpack_from("<HH", image, 16)
        require(image.startswith(b"\x7fELF\x02\x01") and kind == (2 if target == LLVM else 3)
                and machine == (183 if target == ARM else 62), f"{elf}: wrong ELF header")
        offset, = struct.unpack_from("<Q", image, 32)
        size, count = struct.unpack_from("<HH", image, 54)
        types = {struct.unpack_from("<I", image, offset + i*size)[0] for i in range(count)}
        require(1 in types and not types.intersection({2, 3}), f"{elf}: expected standalone ELF")
    deps = run(work, "ldd", elf, code=int(static)).decode()
    libs = re.findall(r"^\s*(lib\S+) => /", deps, flags=re.M)
    require(bool(libs) != static and "not found" not in deps, f"ldd {elf}: {deps}")
    stripped = work / "stripped"
    run(work, "llvm-strip" if target == ARM else "strip", "-o", stripped, elf)
    return elf.stat().st_size, stripped.stat().st_size, libs


def build_lambek(work, thingol):
    entries = re.search(r'\(entries(?:\s+\(const "[^"]+"\))+\s*\)', thingol.read_text())
    require(entries and sorted(re.findall(r'"([^"]+)"', entries[0])) ==
            sorted(PREFIX + e for e in ENTRIES), f"{thingol}: expected all five entries")
    extract = [BIN / "lambek_extract", "--thingol", thingol, "--opt"]
    run(work, *extract, "--out", "/dev/null")
    print("PASS  Ring-0 verifyProg for all five entries", flush=True)
    toolchain = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    linker = shutil.which("ld.lld") or Path.home() / ".elan/toolchains" / toolchain / "bin/ld.lld"
    clang = ["clang", "--target=x86_64-unknown-linux-gnu", "-O3", "-mcx16", "-c"]
    run(work, *clang, ROOT / "runtime/llvm_rt_x86_64.s", "-o", "rt.o")
    commands, profiles = {}, {}
    for entry in ENTRIES:
        args = [*extract, "--entry", PREFIX + entry]
        lirt, ll = work / f"{entry}.lirt", work / f"{entry}.ll"
        run(work, *args, "--emit", "lirt", "--out", lirt)
        for arch, target in (("x86_64", NATIVE), ("aarch64", ARM)):
            elf = work / f"{entry}.{arch}"
            run(work, BIN / "lambek_native", "--arch", arch, lirt, "-o", elf)
            profiles[target, entry] = profile(work, elf, target)
            if target == NATIVE:
                commands[NATIVE, entry] = [elf]
                commands[SIM, entry] = [MODEL, "--threads", "8", elf]
            else:
                commands[ARM, entry] = ["qemu-aarch64-static", elf]
        run(work, *args, "--emit", "ll", "--out", ll)
        run(work, BIN / "lambek_llvm", lirt, "--target", "x86_64", "-o", "backend.ll")
        require(ll.read_bytes() == (work / "backend.ll").read_bytes(),
                f"{entry}: direct LLVM emission mismatch")
        elf = work / f"{entry}.llvm"
        run(work, *clang, ll, "-o", "sort.o")
        run(work, linker, "--static", "-nostdlib", "sort.o", "rt.o", "-o", elf)
        profiles[LLVM, entry] = profile(work, elf, LLVM)
        commands[LLVM, entry] = [elf]
        print(f"PASS  {entry} V1–V5 x86-64 / AArch64 / LLVM -O3 bytes "
              + " / ".join(str(profiles[t, entry][0]) for t in (NATIVE, ARM, LLVM)), flush=True)
    return commands, profiles


def distributions(n):
    rng = random.Random(0x1C2 + n)
    yield "All equal", [42] * n
    yield "Binary", [rng.getrandbits(1) for _ in range(n)]
    yield "Sorted", list(range(n))
    yield "Reversed", list(reversed(range(n)))
    yield "Organ-pipe", [min(i, n-1-i) for i in range(n)]
    yield "Sawtooth", [i % 37 for i in range(n)]
    # Musser's median-of-three killer on the largest multiple of four.
    m = n - n % 4
    killer = [x for i in range(1, m//2, 2) for x in (i, i + m//2)]
    yield "Median-of-three killer", killer + list(range(2, m+1, 2)) + list(range(m+1, n+1))
    extremes = (0, 1, 2**63-1, 2**63, MASK)
    yield "Extremes", [extremes[i % len(extremes)] for i in range(n)]
    yield "Pseudorandom", [rng.getrandbits(64) for _ in range(n)]


def check_output(work, commands, target, entry, depth, name, payload, expected):
    case = f"{target} {entry} n={len(payload)//8} {name} depth={depth}"
    out = run(work, *commands[target, entry], context=case,
              data=struct.pack("<Q", depth) + payload)
    if out != expected:
        i = next((i for i, (a, b) in enumerate(zip(out, expected)) if a != b),
                 min(len(out), len(expected)))
        raise RuntimeError(f"{case} byte {i}: got {out[i:i+8].hex()}, "
                           f"expected {expected[i:i+8].hex()}")
    return entry


def differential(work, commands, sim_limit):
    # Independent simulator processes are expensive to start. Bound concurrency
    # and keep all parallel execution of test cases outside timed rounds.
    pool = ThreadPoolExecutor(max_workers=min(10, len(os.sched_getaffinity(0))))
    try:
        return check_targets(work, commands, pool, sim_limit)
    finally:
        pool.shutdown(cancel_futures=True)


def check_targets(work, commands, pool, sim_limit):
    counts = Counter()
    for target in (NATIVE, ARM, LLVM, SIM):
        require(run(work, *commands[target, "smoke"]) == b"", f"{target} smoke output")
        counts[target, "smoke"] += 1
        for entry in ("check_seq", "check_par"):
            for length in (0, 7, 12):
                out = run(work, *commands[target, entry], data=bytes(length), code=1,
                          context=f"{target} {entry} malformed {length}")
                require(not out, f"{target} {entry} malformed {length} emitted output")
                counts[target, "malformed"] += 1
        for n in SIZES:
            if target == SIM and n > sim_limit:
                continue
            pack = struct.Struct(f"<{n}Q").pack
            pending = []
            for name, words in distributions(n):
                payload, expected = pack(*words), pack(*sorted(words))
                for entry in ("check_seq", "check_par"):
                    for depth in DEPTHS if entry == "check_par" else (0,):
                        args = work, commands, target, entry, depth, name, payload, expected
                        if target == SIM:
                            pending.append(pool.submit(check_output, *args))
                        else:
                            counts[target, check_output(*args)] += 1
            for future in as_completed(pending):
                counts[target, future.result()] += 1
            if target == SIM:
                print(f"PASS  {target} n={n}", flush=True)
        print(f"PASS  {target} smoke, 6 malformed, {counts[target, 'check_seq']} sequential "
              f"and {counts[target, 'check_par']} parallel outputs", flush=True)
    return counts


def sml_driver():
    types = {"word": "_ RT.w", "lin_u64_vec": "RT.vec", "mut_u64_slice": "RT.vec"}
    ops = {"0 :: 'a::len word": "RT.zero", "1 :: 'a::len word": "RT.one",
           "literal": "RT.literal", "clz64": "RT.clz",
           "lin_u64_vec_with_mut_slice": "RT.withSlice", "lin_u64_vec_push": "RT.push",
           "lin_u64_vec_get": "RT.get", "lin_u64_vec_free_then": "RT.release",
           "mut_u64_slice_get": "RT.get", "mut_u64_slice_set": "RT.set",
           "mut_u64_slice_len": "RT.len"}
    for op in "add sub mul div mod xor shr eq lt le".split():
        ops["u64_" + op] = "RT." + op + "W"
    mappings = [f'{kind} "{k}" => (SML) "{v}"'
                for kind, pairs in (("type_constructor", types), ("constant", ops))
                for k, v in pairs.items()]
    return r'''theory SortDriver imports "LambekIntrosort.Introsort" "HOL-Library.Code_Target_Numeral" begin
definition literal :: "integer \<Rightarrow> integer \<Rightarrow> 'a::len word" where
  "literal n k = word_of_int (int_of_integer k)"
lemma [code]: "Word.of_int k = (literal (integer_of_nat LENGTH('a))
     (integer_of_int k) :: 'a::len word)"
  by (simp add: literal_def)
code_printing
''' + "\n| ".join(mappings) + '''
export_code Introsort.introsort_seq_vec Introsort.fill_sample Introsort.sorted_hash
  in SML module_name SortOpt file_prefix SortOpt
end
'''


def export_sml(work):
    user = Path.home() / ".isabelle/Isabelle2026"
    tmp = work / ".isabelle/Isabelle2026"
    (tmp / "etc").mkdir(parents=True)
    settings = user / "etc/settings"
    (tmp / "etc/settings").write_text(
        (settings.read_text() if settings.exists() else "") + '\nUSER_HOME="$HOME"\n')
    for src in (user / "heaps").rglob("Lambek*"):
        if src.stem in ("LambekStd", "LambekLNLRef", "LambekIntrosort") and src.is_file():
            dst = tmp / src.relative_to(user)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
    (work / "ROOT").write_text('''session SortExport = LambekIntrosort +
  sessions "HOL-Library"
  theories SortDriver
  export_files (in "out") [2] "*:**.ML"
''')
    (work / "SortDriver.thy").write_text(sml_driver())
    log = run(work, "isabelle", "build", "-j1", "-o", "threads=2", "-e",
              "-d", ROOT / "isabelle", "-d", work, "SortExport", USER_HOME=str(work),
              LC_ALL="C.UTF-8", timeout=600)
    print(log.decode(), flush=True)
    return (work / "out/SortOpt.ML").read_text()


# Both SML targets call clock_gettime(CLOCK_MONOTONIC) through their FFI.
MLTON_CLOCK = """
val clockGettime = _import "clock_gettime" : Int32.int * Int64.int array -> Int32.int;
val stamp = Array.array (2, 0 : Int64.int)
fun now () =
  if clockGettime (1, stamp) <> 0 then raise Fail "clock_gettime"
  else Int64.toLarge (Array.sub (stamp, 0)) * 1000000000 + Int64.toLarge (Array.sub (stamp, 1))
"""

POLY_SUPPORT = """
local
  open Foreign
  val clock = buildCall2 (getSymbol (loadLibrary "libc.so.6") "clock_gettime",
                          (cInt, cStar (cStruct2 (cLong, cLong))), cInt)
  val stamp = ref (0, 0)
in
  fun now () =
    if clock (1, stamp) <> 0 then raise Fail "clock_gettime"
    else let val (s, ns) = !stamp in Int.toLarge s * 1000000000 + Int.toLarge ns end
end

structure Word64Array = struct
  type array = Word8Array.array
  fun length a = Word8Array.length a div 8
  fun sub (a, i) =
    let val lo = Word64.fromLargeWord (PackWord32Little.subArr (a, 2*i))
        val hi = Word64.fromLargeWord (PackWord32Little.subArr (a, 2*i+1))
    in Word64.orb (lo, Word64.<< (hi, 0w32)) end
  fun update (a, i, w) =
    (PackWord32Little.update (a, 2*i, Word64.toLargeWord w);
     PackWord32Little.update (a, 2*i+1, Word64.toLargeWord (Word64.>> (w, 0w32))))
  fun array (n, 0w0 : Word64.word) = Word8Array.array (8*n, 0w0)
    | array _ = raise Fail "expected zero initialization"
end
"""

SML_RUNTIME = """
structure RT = struct
  structure A = Word64Array
  structure W = Word64
  type 'a w = W.word
  type vec = A.array * int
  val zero : W.word = 0w0
  val one : W.word = 0w1
  fun literal n k = W.andb (W.fromLargeInt k,
      W.>> (0wxFFFFFFFFFFFFFFFF, Word.fromInt (64 - IntInf.toInt n)))
  fun addW x y = W.+ (x,y)
  fun subW x y = W.- (x,y)
  fun mulW x y = W.* (x,y)
  fun divW x y = if y = zero then zero else W.div (x,y)
  fun modW x y = if y = zero then x else W.mod (x,y)
  fun xorW x y = W.xorb (x,y)
  fun shrW x k = W.>> (x, Word.fromInt (W.toInt (W.andb (k, 0w63))))
  fun eqW (x:W.word) y = x = y
  fun ltW x y = W.< (x,y)
  fun leW x y = W.<= (x,y)
  fun clz x =
    let fun loop y i = if y = zero then i else loop (W.>> (y,0w1)) (subW i one)
    in loop x 0w64 end
  fun len ((_,n):vec) = W.fromInt n
  fun get (v as (a,_)) i = if i >= len v then zero else A.sub (a,W.toInt i)
  fun set (v as (a,_)) i x =
    (if i >= len v then () else A.update (a,W.toInt i,x); v)
  fun push (v as (a,n)) x =
    if n >= A.length a then v else (A.update (a,n,x); (a,n+1))
  fun withSlice f (v:vec) d = f v d
  fun release (v:vec) x = x
end
"""

SML_MAIN = r"""
fun main () =
  let fun read acc =
        let val v = Posix.IO.readVec (Posix.FileSys.stdin, 65536)
        in if Word8Vector.length v = 0 then Word8Vector.concat (List.rev acc)
           else read (v :: acc) end
      val input = read []
      fun get i =
        let fun part j = Word64.fromLargeWord (PackWord32Little.subVec (input, j))
        in Word64.orb (part (2*i), Word64.<< (part (2*i+1), 0w32)) end
      val () = if Word8Vector.length input = 24 andalso get 1 < 0w6 then ()
               else raise Fail "invalid benchmark input"
      val n = get 0
      val a = Word64Array.array (Int.max (1, Word64.toInt n), 0w0)
      val v = SortOpt.fill_sample (a,0) n (get 1) 0w0
      val start = now ()
      val w = SortOpt.introsort_seq_vec v
      val elapsed = now () - start
      val (ok,h) = SortOpt.sorted_hash w n 0w0 0w0 0w1 0wxCBF29CE484222325
      fun decimal x = Word64.fmt StringCvt.DEC x
      val () = print (LargeInt.toString elapsed ^ "\n" ^ decimal ok ^ "\n" ^ decimal h ^ "\n")
  in OS.Process.exit (if ok = 0w1 then OS.Process.success else OS.Process.failure) end
"""


def build_sml(work, generated):
    for target, tool, pattern in [(MLTON, "mlton", "mlton-*/x86_64-linux/bin/mlton"),
                                  (POLY, "polyc", "polyml-*/x86_64-linux/polyc")]:
        compiler = next(CONTRIB.glob(pattern), None) or shutil.which(tool)
        require(compiler, f"missing {tool}")
        source = work / (tool + ".sml")
        elf = work / tool
        support = MLTON_CLOCK if target == MLTON else POLY_SUPPORT
        source.write_text(support + SML_RUNTIME + generated + SML_MAIN +
                          ("\nval () = main ()\n" if target == MLTON else ""))
        options = ["-default-ann", "allowFFI true", "-output"] if target == MLTON else ["-o"]
        run(work, compiler, *options, elf, source)
        yield target, elf


C_SOURCE = r"""
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifdef __cplusplus
#include <algorithm>
#include <vector>
#endif

static uint64_t nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t splitmix64(uint64_t i) {
    uint64_t x = (i + 2) * UINT64_C(0x9E3779B97F4A7C15);
    uint64_t y = (x ^ (x >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    uint64_t z = (y ^ (y >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static uint64_t sample(uint64_t n, uint64_t pat, uint64_t i) {
    switch (pat) {
    case 0: return splitmix64(i);
    case 1: return n - 1 - i;
    case 2: return i;
    case 3: return i < n/2 ? i : n - 1 - i;
    case 4: return splitmix64(i) % 16;
    case 5: return i % 37;
    default: return 42;
    }
}

#ifndef __cplusplus
static int compare(const void *p, const void *q) {
    uint64_t a = *(const uint64_t *)p, b = *(const uint64_t *)q;
    return (a > b) - (a < b);
}
#endif

int main(void) {
    uint64_t input[3];
    if (fread(input, 1, 24, stdin) != 24 || getchar() != EOF) return 1;
    uint64_t n = input[0], pat = input[1];
    if (pat >= 6 || n > SIZE_MAX / 8) return 1;
#ifdef __cplusplus
    std::vector<uint64_t> v(n);
#else
    uint64_t *v = malloc((n ? n : 1) * sizeof(*v));
    if (!v) return 2;
#endif
    for (uint64_t i = 0; i < n; ++i) v[i] = sample(n, pat, i);
    uint64_t start = nanos();
#ifdef __cplusplus
    std::sort(v.begin(), v.end());
#else
    qsort(v, n, sizeof(*v), compare);
#endif
    uint64_t elapsed = nanos() - start;
    uint64_t ok = 1, h = UINT64_C(0xCBF29CE484222325), prev = 0;
    for (uint64_t i = 0; i < n; ++i) {
        uint64_t x = v[i];
        if (x < prev) ok = 0;
        h = (h ^ x) * UINT64_C(0x100000001B3);
        prev = x;
    }
#ifndef __cplusplus
    free(v);
#endif
    printf("%" PRIu64 "\n%" PRIu64 "\n%" PRIu64 "\n", elapsed, ok, h);
    return ok ? 0 : 1;
}
"""


def build_c(work):
    for target, compiler in [(GPP, "g++"), (CLANG, "clang++"), (C, "gcc")]:
        source = work / ("bench.c" if target == C else "bench.cpp")
        source.write_text(C_SOURCE)
        elf = work / compiler
        run(work, compiler, "-std=c99" if target == C else "-std=c++17",
            "-O3", "-Wall", "-Wextra", "-Werror", source, "-o", elf)
        yield target, elf


def sample_words(n, pattern):
    for i in range(n):
        if pattern in (0, 4):
            x = ((i+2) * 0x9E3779B97F4A7C15) & MASK
            y = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & MASK
            z = ((y ^ (y >> 27)) * 0x94D049BB133111EB) & MASK
            value = z ^ (z >> 31)
            yield value if pattern == 0 else value % 16
        elif pattern == 1:
            yield n-1-i
        elif pattern == 2:
            yield i
        elif pattern == 3:
            yield min(i, n-1-i)
        elif pattern == 5:
            yield i % 37
        else:
            raise ValueError(pattern)


def reference(n, pattern):
    h = 0xCBF29CE484222325
    for word in sorted(sample_words(n, pattern)):
        h = ((h ^ word) * 0x100000001B3) & MASK
    return h


def measure(work, commands, target, depth, n, pattern, expected):
    entry = "bench_seq" if depth is None else "bench_par"
    context = f"{target} {entry} n={n} pattern={pattern} depth={depth}"
    out = run(work, *commands[target, entry], context=context,
              data=struct.pack("<QQQ", n, pattern, depth or 0))
    require(re.fullmatch(rb"[0-9]+\n[0-9]+\n[0-9]+\n", out), f"{context} invalid output {out!r}")
    ns, ok, h = map(int, out.splitlines())
    require(ok == 1 and h == expected and 0 < ns <= MASK,
            f"{context} got ns={ns} ok={ok} hash={h}, expected ok=1 hash={expected}")
    return ns


SEQUENTIAL = (NATIVE, LLVM, GPP, CLANG, C, MLTON, POLY)
PARALLEL = [(t, d) for d in DEPTHS for t in (NATIVE, LLVM)]


def benchmark(work, commands, runs, fast):
    hashes, medians = {}, {}
    samples = Counter()
    model_hash = reference(257, 0)
    for depth in (None, 3):
        measure(work, commands, SIM, depth, 257, 0, model_hash)
        samples[257] += 1
    for n in (65536, 1_000_000, 10_000_000) if runs else (65536,):
        if fast and n == 10_000_000:
            continue
        for p in SCALING if n == 10_000_000 else range(6):
            expected = hashes[n, p] = reference(n, p)
            targets = (GPP, CLANG) if n == 10_000_000 else SEQUENTIAL
            cells = [(t, None) for t in targets] + PARALLEL
            if fast and n == 1_000_000:
                cells.remove((POLY, None))
            if n == 65536:
                cells.extend((ARM, d) for d in (None, *DEPTHS))
            values = {cell: [] for cell in cells}
            rounds = runs if n > 65536 else 0
            for r in range(rounds + 1):
                for cell in reversed(cells) if r % 2 else cells:
                    elapsed = measure(work, commands, *cell, n, p, expected)
                    samples[n] += 1
                    if r:
                        values[cell].append(elapsed)
            if rounds:
                for (target, depth), times in values.items():
                    medians[n, p, target, depth] = statistics.median(times)
            print(f"PASS  n={n:,} {PATTERNS[p]} hash={expected} "
                  f"{len(cells)} variants × {rounds+1} runs", flush=True)
    return hashes, medians, samples


def memory():
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            group = Path("/sys/fs/cgroup") / line[3:].lstrip("/")
            if (group / "memory.peak").exists():
                peak = int((group / "memory.peak").read_text())
                events = dict(row.split() for row in (group / "memory.events").read_text().splitlines())
                return (f"Linux cgroup lifetime peak {peak/2**20:,.1f} MiB including builds "
                        f"and other activity, {events['high']} high events, {events['oom']} OOM "
                        f"events and {events['oom_kill']} OOM kills.")
    return ""


def table(lines, header, rows):
    lines.append("| " + " | ".join(header) + " |")
    lines.append("|" + "---|" * len(header))
    for row in rows:
        lines.append("| " + " | ".join(map(str, row)) + " |")
    lines.append("")


def timings(lines, runs, medians):
    def rate(n, ns):
        return f"{ns/1e6:.3f} / {n*1000/ns:.2f}"

    def result(n, p, t, d):
        ns = medians[n, p, t, d]
        return [rate(n, ns), f"{medians[n,p,t,0]/ns:.3f}×",
                f"{medians[n,p,GPP,None]/ns:.3f}×", f"{medians[n,p,CLANG,None]/ns:.3f}×"]

    lines += [f"One warmup and **{runs} measured runs** per cell. All timings below give "
              "**median ms / million elements per second**. Speedups divide the baseline "
              "median by the measured median. Values above 1× favor the measured sort.", "",
              "## Sequential sorts on 1,000,000 words", ""]
    n = 1_000_000
    table(lines, ["Implementation", *PATTERNS],
          [[t] + [rate(n, medians[n, p, t, None]) for p in range(6)] for t in SEQUENTIAL])
    lines += ["## Parallel scaling", "",
              "Depth limits the number of fork levels. A slice below 4,096 words or at "
              "depth zero goes to the sequential worker. Each worker computes its own "
              "introsort depth bound. The task column is an upper bound on leaf tasks. "
              "Timings include partitioning, spawn and join. The C++ baselines use one thread.", ""]
    tail = ["ms / M elem/s", "vs depth 0", "vs g++", "vs clang++"]
    summary = []
    details = []
    for n in (1_000_000, 10_000_000):
        for p in SCALING:
            details += [f"### {n:,} words · {PATTERNS[p]}", ""]
            rows = [[t, "—", 1, rate(n, medians[n, p, t, None]), "—", "—", "—"]
                    for t in (GPP, CLANG)]
            for t in (NATIVE, LLVM):
                best = min(DEPTHS, key=lambda d: medians[n, p, t, d])
                summary.append([f"{n:,}", PATTERNS[p], t, best, *result(n, p, t, best)])
                for d in DEPTHS:
                    rows.append([t, d, 2**d, *result(n, p, t, d)])
            table(details, ["Sort", "Depth", "Tasks ≤", *tail], rows)
    table(lines, ["Words", "Pattern", "Backend", "Best depth", *tail], summary)
    lines.extend(details)


def report(thingol, runs, profiles, counts, hashes, medians, samples):
    cpu = next(s.split(":", 1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
               if s.startswith("model name"))
    available = os.sched_getaffinity(0)
    cores = {Path(f"/sys/devices/system/cpu/cpu{i}/topology/thread_siblings_list").read_text()
             for i in available}
    head = subprocess.check_output(["git", "rev-parse", "--short=10", "HEAD"], cwd=ROOT, text=True)
    lines = ["# Isabelle Introsort on unsigned 64-bit words", "",
             f"**{cpu}** · {len(cores)} cores / {len(available)} logical CPUs · "
             f"Linux {platform.machine()} · Python {platform.python_version()} · "
             f"HEAD `{head.strip()}` (local working tree).", ""]
    if runs:
        timings(lines, runs, medians)
    lines += ["## Binary sizes and dependencies", "",
              "All five entries passed Ring-0 `verifyProg`. Both native targets passed V1–V5 "
              "and emitted static PIEs. Direct and standalone LLVM IR matched byte for byte. "
              "LLVM links the freestanding assembly runtime. The LLVM compiler and runtime "
              "are trusted for that path.", ""]
    table(lines, ["Target", "Entry", "Bytes", "KiB", "Stripped bytes", "Stripped KiB", "Libraries"],
          [[t, entry, f"{size:,}", f"{size/1024:.2f}", f"{small:,}", f"{small/1024:.2f}",
            f"{len(libs)} " + ", ".join(libs) if libs else "0"]
           for (t, entry), (size, small, libs) in profiles.items()])
    lines += ["Library counts use `ldd` and exclude the loader and vDSO. Sizes exclude shared "
              "objects. Unstripped executables were used throughout. Every Lambek ELF also "
              "passed a program-header check for absence of dynamic linking.", "",
              "## Differential verification", "",
              f"All **{sum(counts.values()):,}** smoke, full-output and malformed-input runs passed. "
              "Each output matched Python `sorted()` byte for byte. Both check entries rejected "
              "0-, 7- and 12-byte inputs with exit 1 and no output.", ""]
    table(lines, ["Target", "Smoke", "Sequential", "Parallel", "Malformed"],
          [[t] + [counts[t, k] for k in ("smoke", "check_seq", "check_par", "malformed")]
           for t in (NATIVE, ARM, LLVM, SIM)])
    lines += ["- Sizes include " + ", ".join(map(str, SIZES)) + " words. QEMU ran the AArch64 "
              "ELFs. `x86-run --threads 8` covered sizes through 257. Each parallel input ran at "
              "all five depths from 0 to 4.",
              "- Distributions include " + ", ".join(name.lower() for name, _ in distributions(0)) + ".",
              f"- **{sum(samples.values()):,}** benchmark outputs passed sortedness and exact "
              "hash checks against Python, including all warmups. The model ran both entries "
              "on 257 random words. At 65,536 words all seven sequential builds, AArch64 under "
              "QEMU and all five parallel depths on native x86-64, LLVM and QEMU ran all six patterns."]
    if runs:
        lines += ["- The 1M suite covers the seven sequential builds and all five native x86-64 "
                  "and LLVM parallel depths on every pattern. The 10M suite covers the two "
                  "C++ builds and both parallel builds at every depth on three patterns."]
    lines += ["", "The hash starts at `0xCBF29CE484222325`. Each step XORs one whole word "
              "and multiplies by `0x100000001B3` modulo 2⁶⁴.", ""]
    sizes = sorted({n for n, _ in hashes})
    table(lines, ["Pattern"] + [f"{n:,} words" for n in sizes],
          [[f"{p} · {name}"] + [hashes.get((n, p), "—") for n in sizes]
           for p, name in enumerate(PATTERNS)])
    lines += ["## Method and reproduction", "",
              "- Each binary reads three little-endian u64 words for size, pattern and depth. "
              "The clocks bracket only the sort. Startup, input generation, sortedness checks "
              "and hashing are excluded. All clocks use Linux `CLOCK_MONOTONIC` in process. "
              "Measured rounds alternate execution order to reduce drift.",
              "- Both C++17 builds and the C99 glibc qsort build use `-O3`. LLVM uses "
              "`clang -O3 -mcx16` and `ld.lld --static -nostdlib`.",
              "- Isabelle exports the sequential vector sort, generator and hash using "
              "`Code_Target_Numeral` and SML `code_printing`. MLton uses Word64Array. Poly/ML "
              "uses Word8Array with two PackWord32Little accesses per word. Both use checked "
              "constant-time indexing and trust the mappings, linear use, FFI and SML runtimes.",
              f"- Input `Introsort.thingol` SHA-256 `{hashlib.sha256(thingol.read_bytes()).hexdigest()}`.",
              "- Run [the suite](../tests/test_isabelle_introsort.py) from the repository root "
              "with `python3 tests/test_isabelle_introsort.py "
              f"{'--runs ' + str(runs) if runs else '--skip-bench'} "
              "--report examples/isabelle_introsort_report.md`. Supply `--thingol PATH` "
              "to use an existing export."]
    mem = memory()
    if mem:
        lines.append("- " + mem)
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thingol", type=Path, help="pre-exported Introsort.thingol")
    parser.add_argument("--runs", type=int, default=5)
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--report", type=Path, help="write Markdown instead of printing it")
    output.add_argument("--fast", action="store_true",
                        help="limit x86-run differential sizes to 16 and skip Poly/ML 1M, 10M and reports")
    parser.add_argument("--skip-bench", action="store_true", help="omit timed 1M and 10M rounds")
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    runs = 0 if args.skip_bench else args.runs
    if args.fast:
        print("FAST (x86-run differential n <= 16, skipping Poly/ML 1M and all 10M runs)", flush=True)
    with tempfile.TemporaryDirectory(prefix="isabelle_introsort_") as tmp:
        work = Path(tmp)
        if args.thingol:
            thingol = args.thingol.resolve()
        else:
            run(work, "isabelle", "export", "-n", "-d", ROOT / "isabelle", "-O", work,
                "-p", "2", "-x", "*:**.thingol", "LambekIntrosort", LC_ALL="C.UTF-8")
            thingol = work / "Introsort.thingol"
        commands, profiles = build_lambek(work, thingol)
        for t, elf in [*build_c(work), *build_sml(work, export_sml(work))]:
            profiles[t, "bench_seq"] = profile(work, elf, t)
            commands[t, "bench_seq"] = [elf]
            print(f"PASS  {t} {elf.stat().st_size:,} bytes", flush=True)
        counts = differential(work, commands, 16 if args.fast else 257)
        hashes, medians, samples = benchmark(work, commands, runs, args.fast)
        if args.fast:
            print(f"PASS  FAST  {sum(counts.values())} differential checks, "
                  f"{sum(samples.values())} benchmark outputs")
            return
        markdown = report(thingol, runs, profiles, counts, hashes, medians, samples)
        if args.report:
            args.report.write_text(markdown)
            print(f"Wrote {args.report}")
        else:
            print(markdown)


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        sys.exit(f"CIRCUIT_BREAKER_TRIGGERED: {error}")

