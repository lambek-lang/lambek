#!/usr/bin/env python3
"""Build and compare the framed Isabelle LRAT checkers on Linux x86-64.

Uses the sibling regression suite's frame encoders and test vectors. Requires
the built Lambek tools and Isabelle sessions, Lean with CaDiCaL, MLton, Poly/ML,
clang, gcc and binutils. All generated sources and executables are temporary.
"""
import argparse
from dataclasses import dataclass
import itertools
import os
from pathlib import Path
import platform
import re
import select
import shlex
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
import test_isabelle_lrat as lrat

ROOT = lrat.ROOT
def find_isabelle_home():
    exe = shutil.which("isabelle")
    if exe:
        return Path(exe).resolve().parents[1]
    return Path.home() / ".local/opt/Isabelle2026"


ISABELLE = find_isabelle_home()
PURE_LIMIT = 15


def run(work, *cmd, code=0, env=None, timeout=120):
    p = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=timeout,
                       env={**os.environ, "TMPDIR": str(work), **(env or {})})
    if p.returncode != code:
        raise RuntimeError(f"{cmd} exited {p.returncode}, expected {code}\n{p.stdout}{p.stderr}")
    return p.stdout


def sml_tools():
    for tool, pattern in [("mlton", "mlton-*/x86_64-linux/bin/mlton"),
                          ("polyc", "polyml-*/x86_64-linux/polyc")]:
        path = shutil.which(tool) or next((ISABELLE / "contrib").glob(pattern), None)
        lrat.require(path, f"missing {tool}")
        yield tool, path


def export_sml(work, opt):
    # Keep even the build database under work. Preserve Isabelle's ~ spelling
    # of source paths in the copied heap metadata so parents stay up to date.
    user = Path.home() / ".isabelle/Isabelle2026"
    tmp = work / ".isabelle/Isabelle2026"
    (tmp / "etc").mkdir(parents=True)
    settings = user / "etc/settings"
    (tmp / "etc/settings").write_text(
        (settings.read_text() if settings.exists() else "") + '\nUSER_HOME="$HOME"\n')
    for src in (user / "heaps").rglob("Lambek*"):
        if src.stem in ("LambekLrat", "LambekStd") and src.is_file():
            dst = tmp / src.relative_to(user)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
    (work / "ROOT").write_text('''session SmlExport = LambekLrat +
  sessions "HOL-Library"
  theories PureDriver OptDriver
  export_files (in "out") [2] "*:**.ML"
''')
    # 'open' makes constructors visible in the signature, including RoBytes.
    (work / "PureDriver.thy").write_text('''theory PureDriver imports "LambekLrat.Lrat" begin
export_code open Lrat.check_lrat_framed in SML module_name LratPure file_prefix LratPure
end
''')
    (work / "OptDriver.thy").write_text(
        'theory OptDriver imports "LambekLrat.Lrat" "HOL-Library.Code_Target_Numeral" begin\n'
        + opt + '\nend\n')
    print(run(work, "isabelle", "build", "-e", "-d", ROOT / "isabelle", "-d", work,
              "SmlExport", env={"USER_HOME": str(work)}), flush=True)


# Read directly from fd 0 to avoid retaining Poly/ML's StreamIO chunks.
STDIN = """
structure Input = struct
  fun readAll () =
    let fun loop acc =
          let val v = Posix.IO.readVec (Posix.FileSys.stdin, 65536)
          in if Word8Vector.length v = 0 then Word8Vector.concat (List.rev acc)
             else loop (v :: acc) end
    in loop [] end
end
fun main () =
  let val bytes = Input.readAll ()
"""

PURE_MAIN = STDIN + """
      open LratPure
      fun num 1 = One
        | num n = (if n mod 2 = 0 then Bit0 else Bit1) (num (n div 2))
      val table = Vector.tabulate (256, fn n => Word (if n = 0 then Zero_int else Pos (num n)))
      val input = RoBytes (Word8Vector.foldr
          (fn (x, xs) => Vector.sub (table, Word8.toInt x) :: xs) [] bytes)
      val ok = u64_eq (check_lrat_framed input) (Word Zero_int)
  in OS.Process.exit (if ok then OS.Process.success else OS.Process.failure) end
"""


def compile_sml(work, mode, tool, compiler, runtime, main):
    path = work / f"{mode}-{tool}"
    src = path.with_suffix(".sml")
    checker = (work / "out" / f"Lrat{mode}.ML").read_text()
    src.write_text(runtime + "\n" + checker + main +
                   ("\nval () = main ()\n" if tool == "mlton" else ""))
    run(work, compiler, "-output" if tool == "mlton" else "-o", path, src)
    return path


def opt_theory():
    # HOL uses one 'a word type constructor, with the length in the type.
    # Specialize the operations, keeping a phantom parameter at the SML boundary.
    types = dict(word="_ RT.w", ro_bytes="Word8VectorSlice.slice", lin_buf="B.t",
                 lin_u32_vec="V.t", lin_u64_vec="T.t", lin_u32_buf="M.t")
    ops = {"0 :: 'a::len word": "RT.zero", "1 :: 'a::len word": "RT.one",
           "literal": "RT.literal", "ro_len": "RT.size", "ro_slice": "RT.slice",
           "ro_get_byte": "RT.byte", "ro_read_u64le": "RT.read64"}
    for n in (8, 16, 32, 64):
        for op in ("add sub mul div mod and or xor complement shl shr eq lt le "
                   "of_u8 of_u16 of_u32 of_u64").split():
            ops[f"u{n}_{op}"] = f"W{n}." + op.replace("_", "") + "W"
    for name, module in [("lin_buf", "B"), ("lin_u32_vec", "V"),
                         ("lin_u64_vec", "T"), ("lin_u32_buf", "M")]:
        methods = ["alloc", "len", "get", "set", "free_then"]
        if module != "M":
            methods += ["push", "spare", "reserve"]
        for m in methods:
            suffix = "_byte" if module == "B" and m in ("get", "set") else ""
            ops[f"{name}_{m}{suffix}"] = module + "." + m.replace("_", "")
    mappings = [f'{kind} "{k}" => (SML) "{v}"'
                for kind, entries in [("type_constructor", types), ("constant", ops)]
                for k, v in entries.items()]
    return r'''
definition literal :: "integer \<Rightarrow> integer \<Rightarrow> 'a::len word" where
  "literal n k = word_of_int (int_of_integer k)"
lemma [code]: "Word.of_int k = (literal (integer_of_nat LENGTH('a))
     (integer_of_int k) :: 'a::len word)"
  by (simp add: literal_def)
code_printing
''' + "\n| ".join(mappings) + '''
export_code Lrat.check_lrat_framed in SML module_name LratOpt file_prefix LratOpt
'''


OPT_MAIN = STDIN + """
      val ok = LratOpt.check_lrat_framed (Word8VectorSlice.full bytes) = 0w0
  in OS.Process.exit (if ok then OS.Process.success else OS.Process.failure) end
"""

# PackWord32Little indexes 32-bit words. Word8Array indexes bytes.
POLY_ARRAYS = """
fun fillArray (a, n, w, update) =
  let fun loop i = if i = n then a else (update (a, i, w); loop (i + 1))
  in loop 0 end

structure Word32Array = struct
  type array = Word8Array.array
  fun length a = Word8Array.length a div 4
  fun sub (a, i) = Word32.fromLargeWord (PackWord32Little.subArr (a, i))
  fun update (a, i, w) = PackWord32Little.update (a, i, Word32.toLargeWord w)
  fun array (n, w) =
    let val a = Word8Array.array (4 * n, 0w0)
    in if w = 0w0 then a else fillArray (a, n, w, update) end
  fun copy {src, dst, di} = Word8Array.copy {src=src, dst=dst, di=4 * di}
end

structure Word64Array = struct
  type array = Word8Array.array
  fun length a = Word8Array.length a div 8
  fun sub (a, i) =
    let val lo = Word64.fromLargeWord (PackWord32Little.subArr (a, 2 * i))
        val hi = Word64.fromLargeWord (PackWord32Little.subArr (a, 2 * i + 1))
    in Word64.orb (lo, Word64.<< (hi, 0w32)) end
  fun update (a, i, w) =
    (PackWord32Little.update (a, 2 * i, Word64.toLargeWord w);
     PackWord32Little.update (a, 2 * i + 1, Word64.toLargeWord (Word64.>> (w, 0w32))))
  fun array (n, w) =
    let val a = Word8Array.array (8 * n, 0w0)
    in if w = 0w0 then a else fillArray (a, n, w, update) end
  fun copy {src, dst, di} = Word8Array.copy {src=src, dst=dst, di=8 * di}
end
"""

OPT_RUNTIME = """
structure RT = struct
  structure S = Word8VectorSlice
  type 'a w = Word64.word
  val zero : Word64.word = 0w0
  val one : Word64.word = 0w1
  fun literal n k = Word64.andb (Word64.fromLargeInt k,
      Word64.>> (0wxFFFFFFFFFFFFFFFF, Word.fromInt (64 - IntInf.toInt n)))
  fun size s = Word64.fromInt (S.length s)
  fun byte s i = if i >= size s then zero
                 else Word64.fromInt (Word8.toInt (S.sub (s, Word64.toInt i)))
  fun clip i n = Word64.toInt (Word64.min (i, Word64.fromInt n))
  fun slice s i n =
    let val start = clip i (S.length s)
    in S.subslice (s, start, SOME (clip n (S.length s - start))) end
  fun read64 s i =
    let fun loop 0 acc = acc
          | loop n acc = loop (n-1) (Word64.orb (Word64.<< (acc, 0w8),
                byte s (Word64.+ (i, Word64.fromInt (n-1)))))
    in if i > size s orelse Word64.- (size s, i) < 0w8 then zero
       else loop 8 zero end
end

functor Words(W : WORD) = struct
  fun narrow x = W.fromLargeWord (Word64.toLargeWord x)
  fun widen x = Word64.fromLargeWord (W.toLargeWord x)
  fun cast x = widen (narrow x)
  val ofu8W = cast and ofu16W = cast and ofu32W = cast and ofu64W = cast
  fun addW x y = widen (W.+ (narrow x, narrow y))
  fun subW x y = widen (W.- (narrow x, narrow y))
  fun mulW x y = widen (W.* (narrow x, narrow y))
  fun divW x y = if y = RT.zero then RT.zero else widen (W.div (narrow x, narrow y))
  fun modW x y = if y = RT.zero then x else widen (W.mod (narrow x, narrow y))
  fun andW x y = widen (W.andb (narrow x, narrow y))
  fun orW x y = widen (W.orb (narrow x, narrow y))
  fun xorW x y = widen (W.xorb (narrow x, narrow y))
  fun complementW x = widen (W.notb (narrow x))
  fun shift k = Word.andb (Word.fromLargeWord (Word64.toLargeWord k),
                            Word.fromInt (W.wordSize-1))
  fun shlW x k = widen (W.<< (narrow x, shift k))
  fun shrW x k = widen (W.>> (narrow x, shift k))
  fun eqW x y = narrow x = narrow y
  fun ltW x y = W.< (narrow x, narrow y)
  fun leW x y = W.<= (narrow x, narrow y)
end
structure W8 = Words(Word8)
structure W16 = Words(Word16)
structure W32 = Words(Word32)
structure W64 = Words(Word64)
"""


def opt_runtime(tool):
    text = (POLY_ARRAYS if tool == "polyc" else "") + OPT_RUNTIME
    for module, n in [("B", 8), ("V", 32), ("T", 64), ("M", 32)]:
        text += f"""
structure {module} = struct
  structure A = Word{n}Array
  structure W = W{n}
  type t = {{arr : A.array ref, len : int ref}}
  val limit : Word64.word = 0w{(2**64 - 1) // (n // 8)}
  fun alloc cap : t option =
    if cap = RT.zero orelse cap > limit then NONE
    else let val n = Word64.toInt cap
         in SOME {{arr=ref (A.array (n, 0w0)), len=ref {"n" if module == "M" else "0"}}} end
  fun len (b:t) = Word64.fromInt (!(#len b))
  fun capacity (b:t) = Word64.fromInt (A.length (!(#arr b)))
  fun spare b = Word64.- (capacity b, len b)
  fun get (b:t) i = if i >= len b then RT.zero
                    else W.widen (A.sub (!(#arr b), Word64.toInt i))
  fun set (b:t) i x =
    (if i >= len b then () else A.update (!(#arr b), Word64.toInt i, W.narrow x); b)
  fun push (b as {{arr,len}}:t) x =
    (if !len >= A.length (!arr) then ()
     else (A.update (!arr, !len, W.narrow x); len := !len + 1); b)
  fun reserve (b as {{arr,...}}:t) extra =
    if extra > Word64.- (limit, len b) then NONE
    else if extra <= spare b then SOME b
    else let val cap = capacity b
             val grow = if cap > Word64.- (limit, cap) then limit else cap + cap
             val a = A.array (Word64.toInt (Word64.max (grow, len b + extra)), 0w0)
         in A.copy {{src= !arr, dst=a, di=0}}; arr := a; SOME b end
  fun freethen (b:t) x = x
end
"""
    return text


C99 = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* All arrays are owned by this single-use process. Distinguish invalid
   certificates (1) from allocation or input failures (2). */
typedef uint32_t U;
typedef uint8_t Byte;
typedef struct { U start, len; } Clause;
static U *pool, used = 1, generation;
static Clause *table;
static size_t slots, capacity;
static Byte *marks;
static U *trail;
static size_t room, top, trail_cap;
static const Byte *pos, *end;

static void reject(void) { exit(1); }
static void *resize(void *p, size_t n) {
    void *q = realloc(p, n);
    if (!q) exit(2);
    return q;
}

static void install(U id, U start) {
    if (id < slots) reject();
    if (id >= capacity) {
        capacity = (size_t)id + 1 > 2*capacity ? (size_t)id + 1 : 2*capacity;
        table = resize(table, capacity * sizeof *table);
    }
    while (slots < id) table[slots++] = (Clause){0, 0};
    table[slots++] = (Clause){start, used - start};
}

static Clause active(U id) {
    if (id >= slots || !table[id].start) reject();
    return table[id];
}

static int space(Byte b) { return b == ' ' || (9 <= b && b <= 13); }
static void skip(int comments) {
    for (;;) {
        while (pos < end && space(*pos)) ++pos;
        if (!comments || pos == end || *pos != 'c') return;
        while (pos < end && *pos != '\n' && *pos != '\r') ++pos;
    }
}

static U decimal(void) {
    const Byte *start = pos;
    uint64_t x = 0;
    while (pos < end && !space(*pos)) {
        U d = *pos++ - '0';
        if (d > 9 || (x = 10*x+d) > INT32_MAX) reject();
    }
    if (pos == start) reject();
    return (U)x;
}

static U dimacs(size_t length) {
    skip(1);
    if (end-pos < 2 || *pos++ != 'p' || !space(*pos)) reject();
    skip(0);
    if (end-pos < 4 || memcmp(pos,"cnf",3) || !space(pos[3])) reject();
    pos += 3;
    skip(1);
    U vars = decimal();
    skip(1);
    U count = decimal();
    if (count > length) reject();
    capacity = (size_t)count + 1;
    table = resize(NULL, capacity * sizeof *table);
    table[0] = (Clause){0,0};
    slots = 1;
    for (U id = 1; id <= count; ++id) {
        U start = used;
        for (;;) {
            skip(1);
            int sign = pos < end && *pos == '-';
            pos += sign;
            U x = decimal();
            if (x > vars || (!x && sign)) reject();
            if (!x) break;
            pool[used++] = (x << 1) | sign;
        }
        install(id,start);
    }
    skip(1);
    if (pos != end) reject();
    return vars;
}

static U token(void) {
    U x = 0;
    for (unsigned k = 0; ; k += 7) {
        if (pos == end) reject();
        U b = *pos++;
        if ((k == 28 && b > 15) || (k && !b)) reject();
        x |= (b & 127) << k;
        if (b < 128) {
            if (x == 1) reject();
            return x;
        }
    }
}

/* A byte per falsified literal, with a rollback trail between resolvents. */
static void reset(size_t need) {
    if (need > room) {
        room = need > 2*room ? need : 2*room;
        free(marks);
        marks = calloc(room,1);
        if (!marks) exit(2);
        generation = 0;
        top = 0;
    }
    if (!++generation) reject();
    while (top) marks[trail[--top]] = 0;
}

static void mark(U x) {
    if (marks[x]) return;
    if (top == trail_cap) {
        trail_cap = trail_cap ? 2*trail_cap : 64;
        trail = resize(trail, trail_cap * sizeof *trail);
    }
    marks[x] = 1;
    trail[top++] = x;
}

static int seed(Clause c, U skip_lit) {
    int clash = 0;
    for (U i = 0; i < c.len; ++i) {
        U x = pool[c.start+i];
        if (x == skip_lit) continue;
        clash |= marks[x^1];
        mark(x);
    }
    return clash;
}

static U chain(int *clash) {
    for (;;) {
        U hint = token();
        if (!hint || (hint & 1)) return hint >> 1;
        if (*clash) reject();
        Clause c = active(hint >> 1);
        U unit = 0;
        for (U i = 0; i < c.len; ++i) {
            U x = pool[c.start+i];
            if (marks[x] || x == unit) continue;
            if (unit) reject();
            unit = x;
        }
        if (!unit) *clash = 1;
        else mark(unit^1);
    }
}

static void verify(Clause c, size_t need) {
    const Byte *prefix = pos;
    reset(need);
    int hit = seed(c,0);
    U next = chain(&hit);
    if (!hit) {
        if (!c.len) reject();
        U complement = pool[c.start]^1;
        for (size_t id = 1; id < slots; ++id) {
            Clause d = table[id];
            U i = 0;
            while (i < d.len && pool[d.start+i] != complement) ++i;
            if (i == d.len) continue;
            if (id != next) reject();
            const Byte *private_hints = pos;
            reset(need);
            pos = prefix;
            hit = seed(c,0);
            chain(&hit);
            pos = private_hints;
            hit |= seed(d,complement);
            next = chain(&hit);
            if (!hit) reject();
        }
    }
    if (next) reject();
}

static int replay(U vars) {
    size_t need = 2*((size_t)vars+1);
    int done = 0;
    while (pos < end) {
        Byte tag = *pos++;
        if (tag == 'd') {
            for (U x; (x = token()) != 0; ) {
                if (x & 1) reject();
                active(x >> 1);
                table[x >> 1] = (Clause){0,0};
            }
        } else {
            if (tag != 'a' || done) reject();
            U code = token();
            if ((code & 1) || (code >> 1) < slots) reject();
            U start = used;
            for (U x; (x = token()) != 0; ) {
                pool[used++] = x;
                if (x >= need) need = (size_t)(x | 1) + 1;
            }
            verify((Clause){start, used-start}, need);
            install(code >> 1,start);
            done = used == start;
        }
    }
    return !done;
}

int main(void) {
    Byte *data = NULL;
    size_t size = 0, cap = 0;
    do {
        if (size == cap) {
            cap = cap ? 2*cap : 65536;
            data = resize(data,cap);
        }
        size += fread(data+size,1,cap-size,stdin);
        if (ferror(stdin)) return 2;
        if (size > UINT32_MAX) reject();
    } while (!feof(stdin));
    if (size < 8) reject();
    uint64_t length = 0;
    for (unsigned i = 0; i < 8; ++i) length |= (uint64_t)data[i] << (8*i);
    if (length > size-8) reject();
    /* At most one pool entry per frame byte, including the sentinel. */
    pool = resize(NULL, size * sizeof *pool);
    pos = data+8;
    end = pos+length;
    U vars = dimacs(length);
    end = data+size;
    return replay(vars);
}
"""


def build_lambek(work, thingol):
    args = [lrat.EXTRACT, "--thingol", thingol, "--entry", lrat.CHECKER, "--opt"]
    lirb, ll = work / "checker.lirb", work / "checker.ll"
    run(work, *args, "--emit", "lirb", "--out", lirb)
    for arch in ("x86_64", "aarch64"):
        target = work / arch
        run(work, lrat.BIN / "lambek_native", "--arch", arch, lirb, "-o", target)
        lrat.check_elf(target, arch, True)
    run(work, *args, "--emit", "ll", "--out", ll)
    for source, obj in [(ll, "checker.o"), (ROOT / "runtime/llvm_rt_x86_64.s", "rt.o")]:
        run(work, "clang", "--target=x86_64-unknown-linux-gnu", "-O3", "-mcx16",
            "-c", source, "-o", obj)
    run(work, shutil.which("ld.lld") or "ld", "--static", "-nostdlib",
        "checker.o", "rt.o", "-o", "LLVM")
    lrat.check_elf(work / "LLVM", "x86_64", False)


# Linux carries the pre-exec RSS high-water mark into wait4. Forking directly
# from Python would charge its entire live heap to even a tiny standalone ELF.
# CLONE_PARENT makes the checker a child of Python, launched from a tiny image.
LAUNCHER = r"""
#define _GNU_SOURCE
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>
int main(int argc, char **argv) {
    if (argc != 3 || dup2(0, 3) < 0 || !freopen(argv[2], "rb", stdin)) return 2;
    char go;
    if (write(1, "!", 1) != 1 || read(3, &go, 1) != 1) return 2;
    long pid = syscall(SYS_clone, CLONE_PARENT | SIGCHLD, 0, 0, 0, 0);
    if (pid < 0) { perror("clone"); return 2; }
    if (pid == 0) {
        close(3);
        if (dup2(2, 1) < 0) _exit(125);
        execl(argv[1], argv[1], (char *)0);
        _exit(126);
    }
    printf("%ld\n",pid);
    return 0;
}
"""


def build_c(work):
    (work / "launch.c").write_text(LAUNCHER)
    run(work, "gcc", "-O2", "-static", "launch.c", "-o", "launch")
    (work / "check.c").write_text(C99)
    for cc in ("clang", "gcc"):
        run(work, cc, "-std=c99", "-O3", "-DNDEBUG", "-Wall", "-Wextra", "-Werror",
            "check.c", "-o", cc)


def measure(work, target, source, expected, limit):
    with tempfile.TemporaryFile(dir=work) as log:
        with subprocess.Popen([work / "launch", work / target, source], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=log) as proc:
            lrat.require(proc.stdout.read(1) == b"!", "launcher failed to initialize")
            start = time.perf_counter_ns()
            proc.stdin.write(b"!")
            proc.stdin.flush()
            pid = int(proc.stdout.readline())
            fd = os.pidfd_open(pid)
            try:
                expired = not select.select([fd], [], [], limit)[0]
                if expired:
                    os.kill(pid, signal.SIGTERM)
                _, status, usage = os.wait4(pid, 0)
                elapsed = time.perf_counter_ns() - start
            finally:
                os.close(fd)
        log.seek(0)
        output = log.read()
        code = os.waitstatus_to_exitcode(status)
        where = f"{target} on {source.name}"
        limited = target.startswith("Pure-") and limit == PURE_LIMIT
        if limited and proc.returncode == 0 and (b"Run out of store" in output or
                                                 b"Out of memory" in output):
            return "oom"
        if proc.returncode or output or usage.ru_maxrss <= 0:
            raise RuntimeError(f"{where}: launcher={proc.returncode}, {usage}, {output!r}")
        if limited and expired and code == -signal.SIGTERM:
            return None
        if code != expected or expired:
            raise RuntimeError(f"CIRCUIT_BREAKER_TRIGGERED: {where} exit {code}, "
                               f"expected {expected}, timeout={expired}")
        return elapsed, usage.ru_maxrss


THEOREMS = {
    "bv_hd32": "(a b : BitVec 32) : a + b = (a ^^^ b) + ((a &&& b) <<< 1)",
    "bv_mul4_comm": "(a b : BitVec 4) : a * b = b * a",
    "bv_dist3": "(a b c : BitVec 3) : a * (b + c) = a * b + a * c",
}


def lean_cases(work, cadical):
    lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    lines = ["import Std.Tactic.BVDecide", "set_option maxHeartbeats 0"]
    for name, stmt in THEOREMS.items():
        wrapper = work / (name + ".sh")
        wrapper.write_text(f"""#!/bin/sh
{shlex.quote(str(cadical))} "$@"
rc=$?
if [ "$rc" = 20 ]; then
    mkdir {name} && cp "$1" {name}/input.cnf && cp "$2" {name}/proof.lrat || exit 125
fi
exit "$rc"
""")
        wrapper.chmod(0o700)
        lines += [f'set_option sat.solver "{wrapper}" in',
                  f"theorem {name} {stmt} := by bv_decide (config := {{ acNf := false }})"]
    (work / "Proofs.lean").write_text("\n".join(lines) + "\n")
    run(work, lean, "-j1", "Proofs.lean")
    for name in THEOREMS:
        yield name, (work / name / "input.cnf").read_bytes(), (work / name / "proof.lrat").read_bytes()


def grid(n, height, chess=False):
    # Number each edge once. A domino occupies an edge. A Tseitin vertex
    # excludes precisely the assignments of the wrong parity on its star.
    incident = {v: [] for v in range(n*height) if not chess or v not in (0, n*height-1)}
    edges = 0
    for v in incident:
        for u in (v-n, v-1 if v % n else -1):
            if u in incident:
                edges += 1
                incident[u].append(edges)
                incident[v].append(edges)
    clauses = []
    for v, xs in incident.items():
        if chess:
            clauses.append(xs)
            clauses.extend((-a, -b) for a, b in itertools.combinations(xs, 2))
        else:
            for signs in itertools.product((1, -1), repeat=len(xs)):
                if signs.count(-1) % 2 != (v == 0):
                    clauses.append([x*s for x, s in zip(xs, signs)])
    return lrat.dimacs(edges, clauses)


def cadical_cases(work, cadical):
    cases = {f"PHP({h+1},{h})": lrat.pigeonhole(h)[0] for h in (5, 6)}
    cases.update({f"Tseitin {n}×{m}": grid(n, m)
                  for n, m in [(5, 5), (6, 6), (7, 7), (7, 8)]})
    cases["MC(6)"] = grid(6, 6, chess=True)
    for name, cnf in cases.items():
        src, dst = work / (name + ".cnf"), work / (name + ".lrat")
        src.write_bytes(cnf)
        run(work, cadical, "--lrat", "--binary", "-q", src, dst, code=20, timeout=5)
        yield name, cnf, dst.read_bytes()


LABELS = {
    "x86_64": "Native x86-64", "aarch64": "Native AArch64", "LLVM": "LLVM -O3",
    "Pure-mlton": "Pure MLton", "Pure-polyc": "Pure Poly/ML",
    "Opt-mlton": "Opt MLton", "Opt-polyc": "Opt Poly/ML",
    "clang": "C99 clang", "gcc": "C99 gcc",
}
TARGETS = [k for k in LABELS if k != "aarch64"]


def profile(work, k):
    exe = work / k
    strip = "llvm-strip" if k == "aarch64" else "strip"
    copy = work / (k + ".stripped")
    run(work, strip, "-o", copy, exe)
    static = k in ("x86_64", "aarch64", "LLVM")
    deps = run(work, "ldd", exe, code=int(static), env={"LC_ALL": "C"})
    libs = re.findall(r"^\s*(lib\S+) => /", deps, flags=re.M)
    lrat.require(bool(libs) != static and "not found" not in deps, f"ldd {k}: {deps}")
    return exe.stat().st_size, copy.stat().st_size, libs


@dataclass
class Case:
    name: str
    source: Path
    cnf: int
    proof: int
    deletions: int

    @property
    def size(self):
        return 8 + self.cnf + self.proof


def count_deletions(proof):
    # A zero cannot occur inside a canonical LEB128. Only count record tags.
    i = deletes = additions = 0
    while i < len(proof):
        tag = proof[i]
        lrat.require(tag in b"ad", f"bad LRAT tag at {i}")
        i = proof.index(0, i+1) + 1
        if tag == ord("a"):
            additions += 1
            i = proof.index(0, i) + 1
        else:
            deletes += 1
    lrat.require(additions, "expected a non-empty binary LRAT proof")
    return deletes


def corpus(work, cadical):
    horns = ((f"Horn({n})", *lrat.horn(n)) for n in (32769, 131072))
    cases = []
    for name, cnf, proof in itertools.chain(lean_cases(work, cadical),
                                          cadical_cases(work, cadical), horns):
        case = Case(name, work / (name + ".frame"), len(cnf), len(proof), count_deletions(proof))
        case.source.write_bytes(lrat.frame(cnf, proof))
        print(f"{name}: {case.size:,} bytes, {case.proof:,} LRAT, {case.deletions} deletions",
              flush=True)
        cases.append(case)
    return cases


def differential(work, cases):
    tests = list(lrat.small_cases())
    for name in ("PHP(6,5)", "bv_mul4_comm"):
        data = next(c.source.read_bytes() for c in cases if c.name == name)
        tests.append((f"{name} truncated by one byte", data[:-1], 1))
    for name, data, expected in tests:
        path = work / name
        path.write_bytes(data)
        for k in TARGETS:
            measure(work, k, path, expected, 600 if k.startswith("Pure-") else 30)
        print(f"PASS {name} exit {expected} × {len(TARGETS)}", flush=True)
    return [name for name, _, expected in tests if expected == 1]


@dataclass
class Result:
    status: str
    warm_ns: int | None
    ns: float | None = None
    peak: int | None = None

    def cutoff(self):
        label = "OOM (HOL list)" if self.status == "oom" else f">{PURE_LIMIT}s (O(n²) list)"
        return label + (" †" if self.warm_ns is not None else "")


def benchmark(work, cases, runs):
    results = {}
    fast = [k for k in TARGETS if not k.startswith("Pure-")]
    pure_targets = [k for k in TARGETS if k.startswith("Pure-")]

    def record(case, k, warm_ns, samples):
        ns = statistics.median(t for t, _ in samples)
        peak = max(rss for _, rss in samples)
        results[case.name, k] = Result("ok", warm_ns, ns, peak)
        print(f"  {case.name} {k} {ns/1e6:.3f} ms {peak} KiB", flush=True)

    def cutoff(case, k, outcome, warm_ns=None):
        result = Result("timeout" if outcome is None else "oom", warm_ns)
        results[case.name, k] = result
        print(f"  {case.name} {k} {result.cutoff()}", flush=True)

    # Finish every alternating round before the long HOL list traversals.
    for case in cases:
        warm_ns = {}
        samples = {k: [] for k in fast}
        for k in fast:
            warm_ns[k], _ = measure(work, k, case.source, 0, 30)
            print(f"PASS {case.name} {k} warmup {warm_ns[k]/1e6:.3f} ms", flush=True)
        for i in range(runs):
            for k in (reversed(fast) if i % 2 else fast):
                samples[k].append(measure(work, k, case.source, 0, 30))
        for k in fast:
            record(case, k, warm_ns[k], samples[k])

    for case in cases:
        limit = PURE_LIMIT if case.size >= 16384 else 600
        for k in pure_targets:
            # Lean requires a complete accepting replay even on large frames.
            warm = measure(work, k, case.source, 0, 600 if case.name in THEOREMS else limit)
            if warm is None or warm == "oom":
                cutoff(case, k, warm)
                continue
            print(f"PASS {case.name} {k} warmup {warm[0]/1e6:.3f} ms", flush=True)
            count = min(runs, 3) if warm[0] > 5_000_000_000 else runs
            timed = []
            for _ in range(count):
                sample = measure(work, k, case.source, 0, limit)
                if sample is None or sample == "oom":
                    cutoff(case, k, sample, warm[0])
                    break
                timed.append(sample)
            else:
                record(case, k, warm[0], timed)
    return results


def memory():
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            path = Path("/sys/fs/cgroup") / line[3:].lstrip("/")
            if (path / "memory.peak").exists():
                events = dict(row.split() for row in (path / "memory.events").read_text().splitlines())
                return int((path / "memory.peak").read_text()), int(events["oom"]), int(events["oom_kill"])
    return None


def report(work, thingol, runs, profiles, cases, negative, results):
    import hashlib
    cpu = re.search(r"model name\s+: (.+)", Path("/proc/cpuinfo").read_text())[1]
    commit = run(work, "git", "-C", ROOT, "rev-parse", "--short=10", "HEAD").strip()
    digest = hashlib.sha256(thingol.read_bytes()).hexdigest()
    total = sum(c.size for c in cases)
    lines = ["# Framed binary LRAT benchmark", "",
             f"**{cpu}** · Linux {platform.machine()} · Python {platform.python_version()} · "
             f"HEAD `{commit}` (local working tree) · up to {runs} measured runs after one warmup.",
             "", f"The {len(cases)} valid frames contain **{total:,} bytes**. Each checker reads "
             "the same little-endian 64-bit CNF length, ASCII DIMACS and binary LRAT from stdin.",
             "", "## Binary sizes and trust boundaries", ""]

    def table(headers, rows):
        lines.append("| " + " | ".join(headers) + " |")
        lines.append("|" + "---|" * len(headers))
        for row in rows:
            lines.append("| " + " | ".join(map(str, row)) + " |")
        lines.append("")

    def boundary(k):
        if k in ("x86_64", "aarch64"):
            return "Ring-0 linearity, V1–V5, static PIE" + (" (size only)" if k == "aarch64" else "")
        if k == "LLVM":
            return "Ring-0 IR, trusted LLVM and assembly runtime"
        if k.startswith("Pure"):
            return "HOL lists, checked SML, GC"
        if k.startswith("Opt"):
            return "Checked arrays, GC, trusted mappings and linear use"
        return "Independent C99, manual bounds and memory management"

    table(["Binary", "Bytes", "KiB", "Stripped bytes", "Stripped KiB", "Libraries", "Safety and TCB"],
          [[LABELS[k], f"{size:,}", f"{size/1024:.2f}", f"{strip:,}", f"{strip/1024:.2f}",
            f"{len(libs)} " + ", ".join(libs) if libs else "Static, zero libc", boundary(k)]
           for k, (size, strip, libs) in profiles.items()])
    lines += ["Library counts include resolved shared libraries from `ldd`, excluding the loader "
              "and vDSO. Sizes exclude shared objects. Timings use the original binaries. "
              "The native validators check compiler stages. The HOL soundness theorem concerns "
              "the checker and its own framed CNF parser. The SML toolchains and the C99 "
              "reference remain trusted for their respective measurements.",
              "", "## Lean 4 cross-prover replay", "",
              f"`{(ROOT / 'lean-toolchain').read_text().strip()}` proved all three theorems with "
              "`bv_decide` and `acNf := false`. A wrapper copied the exact solver inputs and outputs "
              "and returned CaDiCaL’s status 20. Lean checked each proof. Every checker completed "
              "a separate accepting replay, including both Pure builds.", ""]
    pure_targets = [k for k in TARGETS if k.startswith("Pure-")]
    table(["Theorem", "BitVec goal", "CNF bytes", "LRAT bytes", "Independent exit 0"]
          + [f"{LABELS[k]} warmup (s)" for k in pure_targets],
          [[c.name, f"`{THEOREMS[c.name]}`", f"{c.cnf:,}", f"{c.proof:,}",
            f"{len(TARGETS)}/{len(TARGETS)}"]
           + [f"{results[c.name, k].warm_ns/1e9:.3f}" for k in pure_targets]
           for c in cases if c.name in THEOREMS])
    lines += ["Widths keep the unmodified HOL list replay tractable. Multiplication and "
              "distributivity already generate thousands of bytes at four and three bits.",
              "", "## Valid corpus", ""]
    table(["Instance", "CNF bytes", "LRAT bytes", "Framed bytes", "Deletion records"],
          [[c.name, f"{c.cnf:,}", f"{c.proof:,}", f"{c.size:,}", f"{c.deletions:,}"] for c in cases])
    lines += ["CaDiCaL produced the pigeonhole, odd-charge grid and opposite-corner chessboard "
              "proofs. Horn chains use the regression suite’s deterministic generator. "
              "The Horn parameter counts variables. Each chain has one more input clause.",
              "", "## Replay performance", "",
              "Each cell gives **median ms / decimal MB/s / peak RSS KiB**. "
              "The aggregate divides total framed bytes by the sum of instance medians. "
              "Peak RSS is the maximum over measured children. A dash means the full corpus "
              "or ratio was unavailable.", ""]
    aggregate = {}
    for k in TARGETS:
        values = [results[c.name, k].ns for c in cases]
        aggregate[k] = sum(values) if all(values) else None

    def cell(c, k):
        result = results[c.name, k]
        if result.status != "ok":
            return result.cutoff()
        return f"{result.ns/1e6:.3f} / {c.size*1000/result.ns:.3f} / {result.peak:,}"

    def ratio(a, b):
        return f"{a/b:.3f}×" if a and b else "—"

    table(["Checker", "Completed medians", "Sum ms", "Corpus MB/s", "Peak KiB"],
          [[LABELS[k], f"{sum(results[c.name, k].status == 'ok' for c in cases)}/{len(cases)}",
            f"{ns/1e6:.3f}" if ns else "—", f"{total*1000/ns:.3f}" if ns else "—",
            f"{max(results[c.name, k].peak for c in cases):,}" if ns else "—"]
           for k, ns in aggregate.items()])
    for title, keys in [("Lambek and C99", ["x86_64", "LLVM", "clang", "gcc"]),
                        ("Isabelle export to SML", [k for k in TARGETS if "-" in k])]:
        lines += ["### " + title, ""]
        table(["Instance"] + [LABELS[k] for k in keys],
              [[c.name] + [cell(c, k) for k in keys] for c in cases])
    lines += [f"For Pure SML frames of at least 16 KiB, **>{PURE_LIMIT}s (O(n²) list)** means "
              "the run exceeded the time limit. **OOM (HOL list)** means the SML runtime "
              "exhausted its heap processing the HOL list. † marks an earlier accepting warmup. "
              "Without †, neither outcome gives a verdict. Lean warmups and all differential "
              "tests require a completed verdict. Repeated linear list traversals can cause "
              "quadratic work or worse.", "",
              "All six fast checkers ran first across the entire corpus. Each frame had one "
              f"warmup per checker followed by {runs} rounds, reversing checker order each round. "
              f"Pure SML ran last. Each Pure build used {runs} timed runs per frame unless its "
              f"warmup exceeded 5 s, in which case it used min({runs}, 3). A timeout or heap "
              "exhaustion ends sampling for that cell without a median.",
              "", "### Speedup by instance", "",
              "Each column divides the comparison time by the named Lambek time. Values above "
              "1 mean Lambek finished sooner.", ""]
    pairs = [("x86_64", k) for k in TARGETS if "-" in k] + [("LLVM", k) for k in ("clang", "gcc")]
    table(["Instance"] + [f"{'Native' if a == 'x86_64' else 'LLVM'} vs {LABELS[b]}" for a,b in pairs],
          [[c.name] + [ratio(results[c.name, b].ns, results[c.name, a].ns) for a,b in pairs]
           for c in cases] + [["Corpus"] + [ratio(aggregate[b], aggregate[a]) for a,b in pairs]])
    lines += ["## Findings", "",
              f"- Native reached **{total*1000/aggregate['x86_64']:.2f} MB/s** over all frames. "
              f"Its speedup was {ratio(aggregate['Opt-mlton'], aggregate['x86_64'])} against Opt MLton "
              f"and {ratio(aggregate['Opt-polyc'], aggregate['x86_64'])} against Opt Poly/ML.",
              f"- LLVM reached **{total*1000/aggregate['LLVM']:.2f} MB/s**. Its speedup was "
              f"{ratio(aggregate['clang'],aggregate['LLVM'])} against clang and "
              f"{ratio(aggregate['gcc'],aggregate['LLVM'])} against gcc. C uses a byte mark array "
              "and a rollback trail. HOL uses generation-stamped 32-bit marks.",
              f"- Horn frames account for {sum(c.size for c in cases if c.name.startswith('Horn'))/total:.1%} "
              "of bytes. Their long propagation chains and the deletion-heavy grids exercise different "
              "access patterns. Startup and I/O weigh heavily on the smallest inputs.",
              "", "## Differential gate", "",
              f"All {len(TARGETS)} executables rejected all {len(negative)} mutations with exit 1 "
              f"(**{len(TARGETS)*len(negative)}/{len(TARGETS)*len(negative)}**). All three positive "
              "fixtures, including the sparse-ID RAT proof, returned 0 on every executable.",
              "", ", ".join(negative) + ".", "", "## Method and reproduction", "",
              "- Pure uses `export_code open` to expose constructors without overrides. Opt uses "
              "`Code_Target_Numeral` and SML `code_printing`. A phantom width parameter on a Word64 "
              "carrier represents HOL’s single word constructor. Operations narrow to their unsigned "
              "width and widen the result. Shifts mask their counts. HOL defines division by zero "
              "as zero and remainder by zero as the dividend.",
              "- Opt uses zero-copy byte slices, growable vectors and a fixed mark buffer. "
              "Poly/ML packs Word32 and Word64 into unboxed Word8Array via PackWord32Little. "
              "The checker uses the handles "
              "linearly, which makes mutation appropriate here. SML does not enforce that ownership "
              "discipline. Lambek checks it in Ring-0.",
              "- Python times release of a ready launcher through child exit with `perf_counter_ns`. "
              "A small static Linux launcher uses `CLONE_PARENT` so Python can call `os.wait4` on "
              "the checker without charging it Python’s pre-exec RSS. The launcher's small pre-exec "
              "footprint sets a floor for tiny images. Timing includes fork, exec, stdin from a "
              "cached regular file, and shutdown. Proof generation, compilation and the launcher’s "
              "own startup are excluded.",
              f"- Input `Lrat.thingol` SHA-256 `{digest}`.",
              "- Both C builds use `-std=c99 -O3 -DNDEBUG`. LLVM uses `clang -O3 -mcx16` "
              f"and `{Path(shutil.which('ld.lld') or 'ld').name} --static -nostdlib`.",
              f"- Run [the benchmark](../tests/bench_isabelle_lrat.py) from the repository root "
              f"with `python3 tests/bench_isabelle_lrat.py --runs {runs} "
              "--report examples/isabelle_lrat_bench_report.md`. "
              "Use `--thingol PATH` to supply a pre-exported file as in this run."]
    mem = memory()
    if mem:
        lines.append(f"- Linux cgroup lifetime peak {mem[0]/2**20:,.1f} MiB including builds "
                     f"and other activity, {mem[1]} OOM events and {mem[2]} OOM kills.")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thingol", type=Path)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    cadical = lrat.find_cadical()
    lrat.require(cadical, "missing CaDiCaL")
    with tempfile.TemporaryDirectory(prefix="lrat_bench_") as tmp:
        work = Path(tmp)
        thingol = args.thingol.resolve() if args.thingol else lrat.export_lrat(work)
        build_lambek(work, thingol)
        export_sml(work, opt_theory())
        for tool, compiler in sml_tools():
            compile_sml(work, "Pure", tool, compiler, "", PURE_MAIN)
            compile_sml(work, "Opt", tool, compiler, opt_runtime(tool), OPT_MAIN)
        build_c(work)
        profiles = {k: profile(work, k) for k in LABELS}
        cases = corpus(work, cadical)
        negative = differential(work, cases)
        results = benchmark(work, cases, args.runs)
        markdown = report(work, thingol, args.runs, profiles, cases, negative, results)
        if args.report:
            args.report.write_text(markdown)
            print(f"Wrote {args.report}")
        else:
            print(markdown)


if __name__ == "__main__":
    main()
