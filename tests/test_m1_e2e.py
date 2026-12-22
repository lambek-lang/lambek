#!/usr/bin/env python3
"""Check M1 .lirt with the CLI or one ephemeral Lean driver, then run native ELFs.

Run from the repository root after building the imported Lean modules. Native modes need
Linux x86-64, GNU binutils and an ASan/LSan-capable C compiler. With strace
installed, also audit each standalone process's mmap and munmap syscalls.
If the sandbox blocks LSan's thread scan, require exact ASan live-byte balance.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "examples/m1"
DEFAULT_CLI = ROOT / ".lake/build/bin/lambek"

# The first argument after --run is the virtual filename, even with --stdin.
LEAN = """
import LambekText.ParseLirt
import LambekText.PrintLirt
import LambekSpec.Verify
BACKEND_IMPORTS
open LambekSpec

def checkFixture (stage file output : String) : IO Unit := do
  let src ← IO.FS.readFile file
  match LambekText.parseLirt src with
  | .error msg =>
    unless stage == "parse" do throw (IO.userError ("parse: " ++ msg))
  | .ok p =>
    if stage == "parse" then throw (IO.userError "unexpected parse success")
    let printed := LambekText.printLirt p
    unless printed == src do throw (IO.userError "noncanonical input")
    let q ← IO.ofExcept (LambekText.parseLirt printed)
    unless LambekText.printLirt q == printed do throw (IO.userError "unstable print")
    match verifyProg q with
    | .error msg =>
      unless stage == "verify" do throw (IO.userError ("verify: " ++ msg))
    | .ok _ =>
      unless stage == "accept" do throw (IO.userError "unexpected verifier success")
      EMIT

def main (args : List String) : IO Unit := do
  for arg in args do
    let [stage,file,output] := arg.splitOn "|" | throw (IO.userError "bad fixture argument")
    try checkFixture stage file output
    catch err => throw (IO.userError (file ++ ": " ++ toString err))
  IO.println s!"checked {args.length}"
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, data=None, code=0, timeout=15, **kw):
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=timeout,
                       cwd=ROOT, env=dict(os.environ, LC_ALL="C", **kw))
    ok = p.returncode > 0 if code is None else p.returncode == code
    if not ok:
        expected = "rejection" if code is None else code
        raise ValueError(f"{cmd[0]} returned {p.returncode}, expected {expected}\n"
                         + (p.stdout + p.stderr).decode(errors="replace"))
    return p.stdout


def fixtures():
    cases = json.loads((CORPUS / "manifest.json").read_text())["fixtures"]
    files = {str(p.relative_to(CORPUS)) for p in CORPUS.rglob("*.lirt")}
    require(len(cases) == len(files) and {c["file"] for c in cases} == files,
            "manifest must cover each .lirt exactly once")
    expected = {"fib", "box", "array", "wbox", "arena", "ro_arena", "option_box",
                "vtable", "stack_align32", "brand_scope", "bitops_mulhi", "wide_take_bytes"}
    require({c["file"] for c in cases if c["verify_ok"]} == {f"{x}.lirt" for x in expected}
            and len(cases) >= len(expected) + 25, "incomplete M1 corpus")
    for c in cases:
        good = c["verify_ok"]
        require(good == c["zero_leaks"] and good != c["file"].startswith("reject/"),
                f'{c["file"]}: inconsistent expectations')
        if good:
            require(c["parse_ok"] and 0 <= c["exit_code"] <= 255 and c["allocations"] >= 0,
                    f'{c["file"]}: invalid execution expectations')
    return cases


def lean(cases, tmp, emit):
    imports = "import LambekBackend.SeedX86\nimport LambekOracles.Elf64" if emit else ""
    action = """let phys ← IO.ofExcept (LambekBackend.lowerSeedX86 q)
      if file.endsWith "/stack_align32.lirt" then
        unless phys.funcs.any (fun f => f.id == phys.main && f.maxAlign == 32) do
          throw (IO.userError "expected maxAlign = 32")
      let elf ← IO.ofExcept (LambekOracles.emitElf64 phys)
      IO.FS.writeBinFile output elf""" if emit else "pure ()"
    driver = LEAN.replace("BACKEND_IMPORTS", imports).replace("EMIT", action)
    args = []
    for c in cases:
        stage = "accept" if c["verify_ok"] else "verify" if c["parse_ok"] else "parse"
        args.append(f'{stage}|{CORPUS / c["file"]}|{tmp / Path(c["file"]).stem}')
    output = run("lake", "env", "lean", "--stdin", "--run", "-", *args,
                 data=driver.encode(), timeout=120)
    require(output.splitlines()[-1:] == [f"checked {len(cases)}".encode()],
            f"Lean driver did not finish: {output!r}")


def cli_check(cli, source, elf, accept):
    code = 0 if accept else None
    run(cli, "verify", source, code=code)
    if accept:
        printed = run(cli, "print", source)
        require(printed == source.read_bytes(), "CLI print differs from canonical input")
        copy = elf.with_suffix(".canonical.lirt")
        copy.write_bytes(printed)
        binary = elf.with_suffix(".lirb")
        run(cli, "convert", copy, "-o", binary)
        require(run(cli, "print", binary) == printed, "LIRB round trip changed the program")
        require(run(cli, "print", copy) == printed, "CLI print is not idempotent")
    run(cli, "build", "--ir", source, "--backend", "seed", "-o", elf, code=code)


def inspect_elf(elf, count):
    data = elf.read_bytes()
    require(data.startswith(b"\x7fELF\x02\x01") and struct.unpack_from("<H", data, 18)[0] == 62,
            "expected Linux x86-64 ELF64")
    off = struct.unpack_from("<Q", data, 32)[0]
    size, n = struct.unpack_from("<HH", data, 54)
    segments = [struct.unpack_from("<IIQQQQ", data, off + i * size) for i in range(n)]
    require(not any(s[0] in (2, 3) for s in segments), "dynamic segment or interpreter")
    text, = [s for s in segments if s[0] == 1 and s[1] & 1]
    dump = run("objdump", "-d", "--no-show-raw-insn", "-j", ".text", elf).decode()
    # The runtime intentionally has UD2 if exit_group returns.
    bad = re.search(r"\(bad\)|\.byte\b|%[xyz]mm[0-4]\b|\bvzero(?:upper|all)\b", dump)
    require(not bad, f"invalid opcode or scalar clobber: {bad and bad.group()}")
    require("<fn_0>:" in dump and re.search(r"^\s*[0-9a-f]+:\s+\w+", dump, re.M),
            "missing main function or empty disassembly")
    if not count:
        require(not re.search(r"\bcallq?\s+.*<rt_(alloc_aligned|free_cell)>", dump),
                "unexpected heap call")
    if elf.name == "wide_take_bytes":
        code = run("llvm-objdump", "-d", "--no-show-raw-insn", elf).decode().split("<fn_0>:")[1]
        takes = list(re.finditer(r"\bcmpq\s+\$(?:0x)?([248]), %rax\s+\w+:\s+jb\b", code))
        require([m[1] for m in takes] == ["8", "8", "4", "2", "4"],
                "expected one unsigned test per byte take")
        require(not re.search(r"\btestq\b", code), "unexpected pool address test")
        require("divq" not in code[:takes[-1].end()], "division in byte window")
        accesses = re.findall(r"\b(mov\w+)\s+.*\(%r10\)", code)
        require(accesses == ["movq", "movq", "movl", "movl", "movw", "movzwl", "movl"],
                f"unexpected wide accesses {accesses}")
    if elf.name == "bitops_mulhi":
        asm = run("llvm-objdump", "-d", "--no-show-raw-insn", elf).decode()
        require(not re.search(r"<unknown>|\b(?:lzcnt|tzcnt|popcnt|bswapw)\w*", asm),
                "unsupported scalar instruction")
        for mnemonic in ("bsrl", "bsrq", "bsfl", "bsfq", "rolw", "bswapl", "bswapq",
                         "mulq", "imulq", "shrq"):
            require(re.search(rf"\b{mnemonic}\b", asm), f"missing {mnemonic}")
    if elf.name == "vtable":
        rodata, = [s for s in segments if s[0] == 1 and s[1] == 4]
        target = re.search(r"^([0-9a-f]+) <fn_1>:", dump, re.M)
        require(target and rodata[5] == 8 and
                struct.unpack_from("<Q", data, rodata[2])[0] == int(target[1], 16) and
                re.search(r"\bcallq?\s+\*", dump) and b".rodata" in run("objdump", "-h", elf),
                "expected a read-only pointer to fn_1 and an indirect call")
    return text


def trace(elf, c):
    log = elf.with_suffix(".trace")
    out = run("strace", "-qq", "-e", "trace=mmap,munmap", "-o", log, elf, code=c["exit_code"])
    require(out == c["stdout"].encode(), "traced stdout mismatch")
    check_mappings(log.read_text().splitlines(), c["allocations"])


def check_mappings(lines, expected):
    live = set()
    count = 0
    for line in lines:
        alloc = re.fullmatch(r"mmap\([^,]+, (\d+), .*\)\s+= (0x[0-9a-f]+)", line)
        free = re.fullmatch(r"munmap\((0x[0-9a-f]+), (\d+)\)\s+= 0", line)
        if alloc:
            key = (int(alloc[2], 16), int(alloc[1]))
            require(key not in live, f"duplicate mapping: {line}")
            live.add(key)
            count += 1
        elif free:
            key = (int(free[1], 16), int(free[2]))
            require(key in live, f"unmatched munmap: {line}")
            live.remove(key)
        else:
            raise ValueError(f"failed or unexpected trace record: {line}")
    require(not live and count == expected, f"{count} mappings, outstanding {live}")


# Re-link the emitted heap-using functions, preserving all PC-relative distances.
# The two runtime entry points become jumps to C. Run once with the actual
# mmap stubs (checking headers and mapping lifetime), then with sanitizer-owned
# allocations. ASan instruments the C boundary, not the generated machine code.
HARNESS = r"""
#include <assert.h>
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/mman.h>

extern uint64_t fixture(void);
extern void *raw_alloc(size_t, size_t);
extern void raw_free(void *);
extern size_t __sanitizer_get_current_allocated_bytes(void);
static void *live[EXPECTED];
static uintptr_t bases[EXPECTED];
static size_t sizes[EXPECTED];
static unsigned allocated, released, hosted;

void *checked_alloc(size_t bytes, size_t align) {
    void *p = NULL;
    assert(allocated < EXPECTED && bytes && align);
    if (hosted) {
        assert(posix_memalign(&p, align, bytes) == 0);
    } else {
        p = raw_alloc(bytes, align);
        assert(p);
        uintptr_t *header = p;
        uintptr_t base = header[-2];
        assert(header[-1] == bytes + 16 + align);
        assert((uintptr_t)p == ((base + 16 + align - 1) & ~(align - 1)));
        bases[allocated] = base;
        sizes[allocated] = header[-1];
    }
    assert(p && (uintptr_t)p % align == 0);
    live[allocated++] = p;
    return p;
}

void checked_free(void *p) {
    unsigned i = 0;
    while (i < allocated && live[i] != p) ++i;
    assert(p && i < allocated);
    live[i] = NULL;
    if (hosted) {
        free(p);
    } else {
        uintptr_t *header = p;
        void *base = (void *)header[-2];
        unsigned char page;
        assert(header[-2] == bases[i] && header[-1] == sizes[i] && sizes[i] <= 4096);
        assert(mincore(base, 1, &page) == 0);
        raw_free(p);
        assert(mincore(base, 1, &page) == -1 && errno == ENOMEM);
    }
    ++released;
}

int main(int argc, char **argv) {
    if (argc > 1) return 0;  // Probe LSan before running any fixture code.
    for (hosted = 0; hosted < 2; ++hosted) {
        allocated = released = 0;
        size_t before = __sanitizer_get_current_allocated_bytes();
        assert(fixture() == RESULT);
        assert(allocated == EXPECTED && released == allocated);
        assert(__sanitizer_get_current_allocated_bytes() == before);
    }
    return 0;
}
"""


def sanitizer(elf, c, segment, lsan):
    _, _, file_off, addr, _, length = segment
    # In these fixtures the only data addresses come from the allocator.
    # .incbin keeps the compiler's exact machine code and avoids reassembly.
    symbols = {}
    for line in run("nm", "-S", elf).decode().splitlines():
        start, size, _, name = line.split()
        symbols[name] = (file_off + int(start, 16) - addr, int(size, 16))
    alloc, na = symbols["rt_alloc_aligned"]
    free, nf = symbols["rt_free_cell"]
    entry, _ = symbols["fn_0"]
    end = file_off + length
    require(alloc + na == free and free + nf <= entry < end, "unexpected seed runtime layout")
    asm = f"""
    .pushsection .text
    raw_alloc:
    .incbin "{elf}", {alloc}, {na}
    raw_free:
    .incbin "{elf}", {free}, {nf}
    start_alloc:
    jmp checked_alloc
    .org start_alloc + {free - alloc}, 0x90
    jmp checked_free
    .org start_alloc + {free + nf - alloc}, 0x90
    .incbin "{elf}", {free + nf}, {end - free - nf}
    .set fixture, start_alloc + {entry - alloc}
    .popsection
    """
    src = HARNESS + "\n__asm__(" + json.dumps(asm) + ");\n"
    exe = elf.with_suffix(".asan")
    run(os.environ.get("CC", "cc"), "-O1", "-fno-omit-frame-pointer", "-fno-pie", "-no-pie",
        "-fsanitize=address,leak", f'-DEXPECTED={c["allocations"]}', f'-DRESULT={c["exit_code"]}',
        "-x", "c", "-", "-o", exe, data=src.encode())
    if lsan is None:
        try:
            run(exe, "probe", ASAN_OPTIONS="detect_leaks=1", LSAN_OPTIONS="exitcode=97")
            lsan = True
        except ValueError as exc:
            if "LeakSanitizer does not work under ptrace" not in str(exc):
                raise
            print("LSan thread scan blocked. Checking ASan live bytes and individual frees.")
            lsan = False
    run(exe, ASAN_OPTIONS=f"detect_leaks={int(lsan)}:halt_on_error=1", LSAN_OPTIONS="exitcode=97")
    return lsan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--parse-only", action="store_true", help="check the codec and verifier in Lean")
    mode.add_argument("--lean-direct", action="store_true", help="also emit ELF directly in Lean")
    mode.add_argument("--cli", type=Path, help=f"compiler (default {DEFAULT_CLI})")
    args = parser.parse_args()
    cases = fixtures()
    cli = None if args.parse_only or args.lean_direct else (args.cli or DEFAULT_CLI).resolve()
    if not args.parse_only:
        require((platform.system(), platform.machine()) == ("Linux", "x86_64"),
                "native M1 tests require Linux x86-64")
    tracing = shutil.which("strace")
    lsan = None
    if not args.parse_only and not tracing:
        print("strace unavailable. Checking runtime mapping lifetimes and hosted ASan/LSan.")
    with tempfile.TemporaryDirectory(prefix="m1-", dir=CORPUS) as work:
        tmp = Path(work)
        if not cli:
            lean(cases, tmp, args.lean_direct)
        for c in cases:
            source = CORPUS / c["file"]
            elf = tmp / source.stem
            try:
                if cli:
                    cli_check(cli, source, elf, c["verify_ok"])
                if not c["verify_ok"] or args.parse_only:
                    require(not elf.exists(), "unexpected ELF")
                    continue
                segment = inspect_elf(elf, c["allocations"])
                elf.chmod(0o700)
                stdout = run(elf, code=c["exit_code"])
                require(stdout == c["stdout"].encode(), f"unexpected stdout: {stdout!r}")
                if tracing:
                    trace(elf, c)
                if c["allocations"]:
                    lsan = sanitizer(elf, c, segment, lsan)
                print(f'{source.stem}: exit {c["exit_code"]}, stdout {stdout!r}, '
                      f'{c["allocations"]} allocations, zero leaks')
            except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
                raise ValueError(f"{source.name}: {exc}") from exc
    n = sum(c["verify_ok"] for c in cases)
    print(f"M1 passed: {n} accepted, {len(cases) - n} rejected")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"ERROR: {exc}")

