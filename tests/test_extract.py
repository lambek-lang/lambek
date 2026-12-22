#!/usr/bin/env python3
"""Build lambek_extract, LambekExtract.Tests and lambek_llvm before running."""

import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from test_llvm import ROOT, CLI as LLVM, Target, require, runtime

EXTRACT = ROOT / ".lake/build/bin/lambek_extract"
MODULE = "LambekExtract.Tests"
FIXTURES = ROOT / "lean/LambekExtract/Tests.lean"
ECHO = b"hello\x00\xffLambek\n"
# Check the unoptimized program exercises the intended lowerings.
WORK = ("promote-atomic", "atomic-rmw", "relaxed", "demote-atomic", "free-cell",
        "split-cap", "join-cap", "br-spawn", "thread-join", "sync", "redeem")
POSITIVES = {
    "entryWork": WORK,
    "entryWorkAlias": (*WORK, "static-cap"),
    "entryArithBitOps": ("cont-loop", "udiv-nz", "clz", "ctz", "bswap", "umulhi", "smulhi"),
    "entryStaticRoWide": ("static-ptr", "br-take-bytes", "br-pool-cast-pod"),
    "entryLinBufLz77": ("niche-null", "br-alloc-cell", "free-cell", "cont-loop"),
    "entryMultiArmAdt": ("br-open-pack", "pack-slot", "jp", "cont-loop"),
    "entryTyped": ("br-alloc-cell", "br-div-len", "br-uncons-len", "put", "br-le", "mem-split",
                   "drop-mem", "join-mem", "free-cell"),
    "entryParallel": ("pool-new", "deposit", "split-cap", "br-spawn", "thread-join", "join-cap",
                      "sync", "static-cap", "pool-destroy", "redeem"),
    "entryIoEcho": ("extern", "io-emit", "free-cell"),
}
NEGATIVES = {
    "badCounterAlias": "linear variable aliased",
    "badCounterLeak": "linear value leaked",
    "badWorkerFree": "cannot free fractional SharedCounter",
    "badCapture": "closure",
    "badU64Buf": "linear variable aliased",
    "badU32Vec": "linear variable aliased",
    "badU64Vec": "linear variable aliased",
    "badAlias": "linear variable aliased",
    "badLeak": "linear value leaked",
    "badUseAfterMove": "use after move",
    "badEscapeRo": "escaping toRoBytes",
    "badHigherOrder": "higher-order function type",
    "badRuntimeNat": "unsupported runtime type Nat",
}


def run(*cmd, data=b"", check=True, timeout=20):
    p = subprocess.run(cmd, input=data, capture_output=True, cwd=ROOT, timeout=timeout)
    if p.returncode < 0 or (check and p.returncode):
        raise ValueError(f"{cmd} exited {p.returncode}: {(p.stdout + p.stderr)!r}")
    return p


# Keep the fixture's import closure small. Run the actual structured machine on
# the serialized programs in a separate Lean process. The stock VM uses noExtern.
MACHINE = r"""
import LambekText.ParseLirt
import LambekText.PrintLirt
import LambekSpec.ConcMachine

open LambekSpec

-- readFd receives an exclusively owned, freshly zero-filled byte range.
-- ExternOracle returns only a heap, so fill those initialization messages
-- at their existing timestamps, visible to the caller's unchanged view.
def readInput (h : ViewHeap) (l off : Nat) (bs : List UInt8) : Option ViewHeap := do
  let raw ← h.raw.writeBytes l off bs
  let msgs ← h.msgs.mapM fun m => do
    if m.loc != l || m.off >= off + bs.length || m.off + m.bytes.length <= off then
      return m
    let bytes ← raw.readBytes l m.off m.bytes.length
    if pos : 0 < bytes.length then return {m with bytes, nonempty := pos}
    none
  return {h with raw, msgs}

-- In Solo, tag 0 records ioEmit words and tag 1 records raw stdout bytes.
def streams (p : Prog) (input : List UInt8) : ExternOracle := fun id args h => do
  let decl ← p.lookupExtern? id
  match decl.name, args with
  | "readFd", [.word 0, .ptr l off, .word n] =>
    let bs := input.take n.toNat
    return ([.word (UInt64.ofNat bs.length)], ← readInput h l off bs)
  | "writeFd", [.word 1, .ptr l off, .word n] =>
    let bs ← h.raw.readBytes l off n.toNat
    return ([.word n], bs.foldl (fun g b => g.appendIo 1 b.toUInt64) h)
  | "monoNanos", [] => return ([.word 1], h)
  | _, _ => none

-- Round-robin over runnable threads, skipping only completed threads and
-- parents blocked on a live child. A stuck instruction still fails the test.
def runnable (s : ConcState) (tid : Nat) : Bool := Id.run do
  let some t := s.threads.find? tid | return false
  if t.completed.isSome then return false
  if let .threadJoin r .. := t.expr then
    let some id := t.nat r | return false
    return (s.threads.find? id).any (·.completed.isSome)
  return true

def readProgram (path : String) : IO Prog := do
  let src ← IO.FS.readFile path
  let p ← IO.ofExcept (LambekText.parseLirt src)
  -- Debug names are erased by parsing, so compare programs after canonical printing.
  let q ← IO.ofExcept (LambekText.parseLirt (LambekText.printLirt p))
  unless q == p do throw (IO.userError s!"{path}: codec roundtrip")
  IO.ofExcept (verifyProg p)
  return p

def simulate (path : String) (p : Prog) (input : List UInt8) (spawnSuccess : Bool) : IO String := do
  let some types := collectProgTypes p | throw (IO.userError "missing types")
  let some initial := initConcState p | throw (IO.userError "initialization failed")
  let mut state := initial
  let mut pending := input
  let mut tid := 0
  let mut firstClaims := []
  let mut joined := 0
  let mut claims := 0
  for i in [:100000] do
    if let .halted [.word code] := state.status then
      if state.heap.raw.blocks.any (fun b => b.alive && !b.isStatic && !b.isStack) then
        throw (IO.userError s!"{path}: live heap block")
      let mut out := ByteArray.empty
      for (tag, v) in state.heap.ioLog do
        out := if tag == 0 then out ++ (toString v ++ "\n").toUTF8 else out.push v.toUInt8
      -- Only entryParallel follows the four leaves with a static fork.
      let forks := if !spawnSuccess then 0 else if path.contains "entryParallel" then 4
        else if path.contains "entryWork" then 3 else 0
      if path.contains "entryWork" then
        -- Successful claims, four terminal misses, and the final fetch.
        let expected := if path.contains "Alias" then 12 else 13
        if spawnSuccess && firstClaims.eraseDups.length != 4 then
          throw (IO.userError s!"{path}: first four claims by {firstClaims}")
        unless claims == expected do throw (IO.userError s!"{path}: {claims} atomic updates")
      unless state.nextTid == forks + 1 && joined == forks do
        throw (IO.userError s!"{path}: expected {forks} forks, joined {joined}")
      return s!"[{code},{out.toList}]"
    let .ok next ev := stepConc p types zeroMmio (streams p pending) 65536 state {tid, spawnSuccess}
      | throw (IO.userError s!"{path}: stuck at step {i}, status {repr state.status}")
    if let .extern id := ev.action then
      if (p.lookupExtern? id).any (·.name == "readFd") then
        let some t := state.threads.find? 0 | throw (IO.userError "missing thread")
        let .call _ [_,_,r] .. := t.expr | throw (IO.userError "invalid readFd")
        let some n := t.nat r | throw (IO.userError "invalid read count")
        pending := pending.drop n
    if let .atomicRmw _ _ 8 .relaxed .. := ev.action then
      if claims < 4 then firstClaims := tid :: firstClaims
      claims := claims + 1
    if let .join _ := ev.action then joined := joined + 1
    if next.nextTid > 1 && next.status == .running then
      let order := (List.range' (tid+1) next.nextTid).map (· % next.nextTid)
      let some k := order.find? (runnable next) | throw (IO.userError s!"{path}: deadlock")
      tid := k
    state := next
  throw (IO.userError s!"{path}: step limit")

def main (args : List String) : IO Unit := do
  let file :: paths := args | throw (IO.userError "expected stdin file and LIRT paths")
  let input ← IO.FS.readBinFile file
  for path in paths do
    let p ← readProgram path
    let result ← simulate path p input.toList true
    if path.contains "entryParallel" || path.contains "entryWork" then
      unless (← simulate path p input.toList false) == result do
        throw (IO.userError s!"{path}: sequential fallback mismatch")
    IO.println result
"""


def check_machine(work, cases):
    stdin = work / "stdin"
    stdin.write_bytes(ECHO)
    lines = run("lake", "env", "lean", "--stdin", "--run", "-", stdin, *cases,
                data=MACHINE.encode(), timeout=180).stdout.splitlines()
    require(len(lines) == len(cases), f"unexpected machine output {lines!r}")
    for (path, expected), line in zip(cases.items(), lines):
        code, output = json.loads(line)
        actual = code, bytes(output)
        require(actual == expected, f"{path.name} ConcMachine {actual!r}, Lean {expected!r}")
    print(f"PASS  {len(lines)} codec roundtrips and ConcMachine runs, zero live heap blocks")


def lirt_tokens(text):
    # Separate instruction mnemonics from widths, operands and capability rails.
    return re.findall(r"(?<![&%@.\w-])[a-z][a-z0-9-]*", text)


def entry_args(name):
    return [EXTRACT, "--module", MODULE, "--entry", f"{MODULE}.{name}"]


def check_cli(work):
    for flag in ("-h", "--help"):
        require(b"Usage: lambek_extract" in run(EXTRACT, flag).stdout, flag)
    for args in [[], ["--module", MODULE], ["--entry", "test"],
                 ["--module", MODULE, "--file", FIXTURES, "--entry", "test"],
                 ["--emit", "ir"], ["--arch", "arm"], ["--unknown"]]:
        p = run(EXTRACT, *args, check=False)
        require(p.returncode == 1 and p.stderr and not p.stdout, f"accepted {args}")
    for name, message in NEGATIVES.items():
        p = run(*entry_args(name), check=False)
        require(p.returncode == 1 and not p.stdout and name.encode() in p.stderr
                and message.encode() in p.stderr, f"{name}: {p.returncode}, {p.stderr!r}")
    print(f"PASS  CLI options and {len(NEGATIVES)} rejection diagnostics")

    for flags in ([], ["--opt"]):
        free = lirt_tokens(run(EXTRACT, "--module", MODULE, "--entry", "LambekStd.SharedCounter.free",
                               *flags).stdout.decode())
        require(free.count("demote-atomic") == free.count("free-cell") == 1 and "sync" not in free,
                "free must demote the exclusive cell without synchronization")
        reset = lirt_tokens(run(*entry_args("resetArena"), *flags).stdout.decode())
        forbidden = {"br-alloc-cell", "free-cell", "loop", "call", "load", "put", "store"}
        require(not forbidden.intersection(reset) and "br-le" in reset,
                "arena reset must shrink in place with a single bounds branch")
    print("PASS  clear and truncate in place, no allocation, calls, loops or element accesses")

    src = work / "Standalone.lean"
    src.write_text("import LambekStd.Io\n"
                   "def standalone : BaseIO UInt64 := do\n"
                   "  LambekStd.Io.emitU64 42\n"
                   "  return 7\n")
    lirt = run(EXTRACT, "--file", src, "--entry", "standalone").stdout
    require(lirt.startswith(b"lirt v1 ") and b"io-emit" in lirt, "standalone LIRT")
    run("lake", "env", "lean", "-R", work, "-o", src.with_suffix(".olean"), src)
    imported = run(EXTRACT, "--lean-path", work / "empty", "--lean-path", work,
                   "--module", "Standalone", "--entry", "standalone").stdout
    require(lirt == imported, "standalone --file and --module differ")
    print("PASS  standalone --file, default stdout and repeatable --lean-path")


def compile_elf(target, name, args, lirt):
    arch = target.arch
    elf = target.work / name
    ll = elf.with_suffix(".ll")
    obj = elf.with_suffix(".o")
    run(*args, "--emit", "ll", "--arch", arch, "--out", ll)
    ir = ll.read_bytes()
    require(f'target triple = "{arch}-unknown-linux-gnu"'.encode() in ir
            and b"define i64 @lambek_entry()" in ir, f"{ll} missing target or entry")
    require(b"inttoptr" not in ir and b"__atomic_" not in ir, f"{ll} unsafe IR")
    # Independent parse/verify/render via the existing CLI, with no second optimization.
    require(ir == run(LLVM, lirt, "--target", arch).stdout, f"{ll} differs via .lirt")
    run("opt", "-passes=verify", "-disable-output", ll)
    run("clang", target.target, *target.flags, "-O3", "-c", ll, "-o", obj)
    run(*target.link, obj, target.rt, "-o", elf)
    runtime.audit(elf, arch)
    if name.startswith("entryWork"):
        require(re.search(rb"atomicrmw add ptr .*?, i64 .*? monotonic, align 8", ir),
                f"{ll} missing relaxed word fetch-add")
        dump = run("llvm-objdump", "-d", "--no-show-raw-insn", obj).stdout
        if arch == "aarch64":
            require(b"ldxr" in dump and b"stxr" in dump, f"{obj} missing exclusive loop")
        else:
            require(b"lock" in dump and b"xadd" in dump, f"{obj} missing locked fetch-add")
    return elf


def check_fixture(work, targets, qemu, name, cases):
    data = ECHO if name == "entryIoEcho" else b""
    ref = run("lake", "env", "lean", "--run", FIXTURES, name, data=data, check=False)
    require(not ref.stderr and ref.stdout and ref.returncode not in range(101, 106),
            f"{name} reference failed: {ref.returncode}, {ref.stderr!r}")
    if data:
        require(ref.returncode == 0 and ref.stdout.startswith(data) and ref.stdout.endswith(b"\n1\n"),
                f"invalid echo or clock: {ref.stdout!r}")
    if name == "entryTyped":
        require(ref.returncode == 0, "typed fixture failed")
    if name.startswith("entryWork"):
        # 1..48 for three distinct pools. The aliased case skips offsets 0,1.
        total = sum(range(1, 49))
        if name.endswith("Alias"):
            total = 2 * sum(range(3, 17)) + sum(range(3, 16)) + 255
        require((ref.returncode, ref.stdout) == (0, f"{total}\n24\n".encode()), "queue sum or claims")
    if name == "entryParallel":
        require((ref.returncode, ref.stdout) == (0, b"136\n16\n10\n297\n"), "sum or pair order")
    expected = ref.returncode, ref.stdout
    for opt in (False, True):
        label = name + ("_opt" if opt else "")
        args = entry_args(name) + (["--opt"] if opt else [])
        lirt = work / f"{label}.lirt"
        run(*args, "--emit", "lirt", "--out", lirt)
        require(lirt.stat().st_size, f"empty {lirt}")
        tokens = lirt_tokens(lirt.read_text())
        if not opt:
            missing = set(POSITIVES[name]).difference(tokens)
            require(not missing, f"{name} missing lowerings {missing}")
        if name.startswith("entryWork") and not opt:
            pools = 1 if name.endswith("Alias") else 3
            require(tokens.count("deposit") == pools and tokens.count("br-alloc-cell") == pools + 1,
                    f"{label} unexpected allocation or deposit")
            require(tokens.count("split-cap") == (pools + 1) * tokens.count("br-spawn"),
                    f"{label} must split once per dynamic pool and once per counter")
        if name == "entryTyped":
            # Seven reserve sites, one shared growth helper per width.
            require(tokens.count("fn") == 3 and tokens.count("call") == 7,
                    f"{label} growth helper sharing")
        cases[lirt] = expected
        arm = opt or name.startswith("entryWork")
        for arch in (("x86_64", "aarch64") if arm else ("x86_64",)):
            elf = compile_elf(targets[arch], label, args, lirt)
            command = [qemu, elf] if arch == "aarch64" else [elf]
            p = run(*command, data=data, check=False)
            actual = p.returncode, p.stdout
            require(actual == expected, f"{label} {arch} {actual!r}, Lean {expected!r}, {p.stderr!r}")
    modes = "plain + optimized" if name.startswith("entryWork") else "optimized"
    print(f"PASS  {name} Lean, x86-64 plain + optimized, AArch64 QEMU {modes}")


def main():
    qemu = shutil.which("qemu-aarch64-static") or runtime.tool("qemu-aarch64")
    with tempfile.TemporaryDirectory(prefix="lambek_extract_") as tmp:
        work = Path(tmp)
        check_cli(work)
        ld = runtime.linker()
        targets = {a: Target(work, a, ld) for a in ("x86_64", "aarch64")}
        cases = {}
        for name in POSITIVES:
            check_fixture(work, targets, qemu, name, cases)
        check_machine(work, cases)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    require(peak <= 1536, f"peak child RSS {peak:.1f} MiB exceeds 1.5 GiB")
    print(f"PASS  LLVM and static ELF audits, peak child RSS {peak:.1f} MiB")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
