#!/usr/bin/env python3
"""Exercise scoped slices after both frontends, including real and failed spawns.

Build LambekExtract.Tests, LambekExtract.Isabelle.Tests, lambek_extract,
lambek_vm, lambek_native and lambek_llvm before running.
"""
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
from test_extract import compile_elf, lirt_tokens
from test_isabelle import EXTRACT, native
from test_llvm import Target, runtime
from test_m2_vm import VM, require, run
from test_x86_model import find_x86_run, run_x86

MODULE = "LambekExtract.Tests"
CASES = ("edges", "small", "large")
ARCHES = ("x86_64", "aarch64")


def lean_entry(name):
    return [EXTRACT, "--module", MODULE, "--entry", f"{MODULE}.Slice.{name}"]


def fixtures(work):
    # Reuse the synthetic v1 builders from the frontend unit tests. Go through
    # the CLI's actual decoder and audit for every generated file.
    source = f"""
import LambekExtract.Tests
import LambekExtract.Isabelle.Tests
open LambekExtract
#eval show IO Unit from do
  unless [Tests.Slice.edges, Tests.Slice.small, Tests.Slice.large] == [0,0,0] do
    throw (IO.userError "Lean reference failed")
  IO.ofExcept Isabelle.Tests.Slice.rejectIo
  let dir : System.FilePath := {json.dumps(str(work))}
  IO.FS.writeFile (dir / "edges.thingol") Isabelle.Tests.Slice.edges
  IO.FS.writeFile (dir / "small.thingol") (Isabelle.Tests.Slice.sortTest false)
  IO.FS.writeFile (dir / "large.thingol") (Isabelle.Tests.Slice.sortTest true)
"""
    run("lake", "env", "lean", "--stdin", data=source.encode(), timeout=60)
    for name, message in (("badAlias", "use after move"), ("badLeak", "MutU64Slice leaked"),
                          ("badPack", "cannot pack MutU64Slice"), ("badClosure", "closure")):
        result = run(*lean_entry(name), code=1)
        require(not result.stdout and message.encode() in result.stderr,
                f"{name}: expected {message}, got {result.stderr!r}")
    print("PASS  Lean reference, aliasing, leakage, Option, capture and IO worker rejection", flush=True)


def check_vm(lirt):
    # DFS prints the schedule but not the live heap count. Replay it and a
    # second schedule in which every spawn takes the sequential fallback.
    lines = run(VM, "--explore", "--trace", "--max-depth", "8192", "--max-states",
                "8192", lirt, timeout=60).stdout.decode().splitlines()
    require([s for s in lines if s.startswith("OUTCOME")] == ["OUTCOME halted 0"]
            and "STUCK false" in lines and "TRAPPED false" in lines, f"{lirt.name} {lines[:6]}")
    tids = [int(s.split()[1]) for s in lines if s.startswith("EVENT ")]
    spawns = [s for s in lines if "ConcAction.spawn " in s]
    joins = [s for s in lines if "ConcAction.join " in s]
    require(len(spawns) == len(joins) >= 2 and 1 in tids, f"{lirt.name} {spawns} {joins}")
    source = f"""
import LambekVM.VM
#eval show IO Unit from do
  let src ← IO.FS.readFile {json.dumps(str(lirt))}
  let tids : List Nat := {tids}
  let success := tids.map fun tid => ({{tid}} : LambekSpec.SchedChoice)
  let fallback := List.replicate 8192 ({{tid := 0, spawnSuccess := false}} : LambekSpec.SchedChoice)
  for schedule in [success, fallback] do
    let r := LambekVM.runLirText src [] {{mode := .trace schedule}}
    unless r.outcome == some (.halted [.word 0] [] []) && r.liveHeapBlocks == 0 do
      throw (IO.userError s!"{{repr r.outcome}}, leaks {{r.liveHeapBlocks}}, {{repr r.error}}")
"""
    run("lake", "env", "lean", "--stdin", data=source.encode(), timeout=60)


def execute(elf, arch):
    command = [elf] if arch == "x86_64" else ["qemu-aarch64-static", elf]
    result = run(*command, timeout=60)
    require(not result.stdout and not result.stderr, f"{elf}: {result.stdout!r} {result.stderr!r}")


def check_case(work, targets, runner, frontend, name, args):
    label = f"{frontend}_{name}"
    raw = lirt_tokens(run(*args, "--emit", "lirt").stdout.decode())
    required = {"ptr-split", "mem-split", "join-mem", "br-lt", "split-idx-pos", "load", "store",
                "br-le", "split-cut", "zero-len", "br-spawn", "thread-join", "sync"}
    if name != "edges":
        required.update(("loop", "cont-loop"))
    require(not required.difference(raw), f"{label} missing {required.difference(raw)}")
    require(raw.count("br-alloc-cell") == 1 and raw.count("br-spawn") == raw.count("thread-join") == 2,
            f"{label} expected one vector allocation and both cut arms")
    lirt = work / f"{label}.lirt"
    run(*args, "--opt", "--emit", "lirt", "--out", lirt)
    if name != "large":
        check_vm(lirt)
    for arch in ARCHES:
        elf = native(lirt, arch)
        execute(elf, arch)
        if arch == "x86_64" and name != "large":
            status, out, err = run_x86(runner, elf, threads=8)
            require(status == 0 and not out, f"{label} x86-run {status} {out!r} {err!r}")
        execute(compile_elf(targets[arch], label, [*args, "--opt"], lirt), arch)
    extra = "VM spawn + fallback, leaks 0, x86-run" if name != "large" else "4096 sorted, sum 8386560"
    print(f"PASS  {label}  {extra}, native V1–V5 + LLVM -O3 on x86_64 and AArch64", flush=True)


def main():
    runner = find_x86_run(None)
    require(runner, "x86-run unavailable")
    with tempfile.TemporaryDirectory(prefix="lambek_mut_slice_") as tmp:
        work = Path(tmp)
        fixtures(work)
        targets = {a: Target(work, a, runtime.linker()) for a in ARCHES}
        for name in CASES:
            check_case(work, targets, runner, "lean", name, lean_entry(name))
            check_case(work, targets, runner, "thingol", name,
                       [EXTRACT, "--thingol", work / f"{name}.thingol", "--entry", "main"])


if __name__ == "__main__":
    main()
