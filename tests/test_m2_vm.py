#!/usr/bin/env python3
"""Run from the repository root after lake build LambekVM.Litmus lambek_vm lambek.

Use native ELFs as the Solo oracle. Exhaust the finite weak-memory litmus
programs with successful allocations and spawns. PoolRo uses bounded DFS.
"""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
M1 = ROOT / "examples/m1"
M2 = ROOT / "examples/m2"
BIN = ROOT / ".lake/build/bin"
VM = BIN / "lambek_vm"
DEPTH = 96
STATE_LIMIT = 131072

PAIRS = set(itertools.product(range(2), repeat=2))
QUADS = set(itertools.product(range(2), repeat=4))
# Expected return tuples, complete schedule count, spawned workers, heap cells.
# Counts also catch silent depth cutoffs, including loss of duplicate outcomes.
CASES = {
    "sb_relaxed": (PAIRS, 32, 1, 0),
    "sb_seqcst": (PAIRS - {(0, 0)}, 10, 1, 0),
    "mp_rel_acq": ({(0, 0), (1, 42)}, 6, 1, 0),
    "mp_dep_fence": ({(0, 0), (1, 42)}, 127, 1, 1),
    "iriw_rel_acq": (QUADS, 5147, 3, 0),
    "iriw_seqcst": (QUADS - {(1, 0, 1, 0)}, 1170, 3, 0),
    "epoch_rcu": (PAIRS - {(0, 0)}, 53, 1, 0),
    "stack_borrow_spawn": ({(42,)}, 1, 1, 0),
    "arc_poolro_4th": ({(168,)}, None, 4, 2),
}
REJECTIONS = {
    "reject_dep_escape", "reject_poolro_store", "reject_poolro_nonsync",
    "reject_stack_unprotected_spawn",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(*cmd, code=0, data=None, timeout=15):
    result = subprocess.run(cmd, cwd=ROOT, capture_output=True, input=data, timeout=timeout)
    if result.returncode != code:
        raise ValueError(f"{' '.join(map(str, cmd))} returned {result.returncode}, expected {code}\n"
                         + (result.stdout + result.stderr).decode(errors="replace"))
    return result


def corpus(path, names):
    files = sorted(path.glob("*.lirt"))
    diff = {p.stem for p in files} ^ set(names)
    require(not diff, f"{path} corpus mismatch {sorted(diff)}")
    return files


def check_solo():
    manifest = json.loads((M1 / "manifest.json").read_text())["fixtures"]
    cases = {Path(c["file"]).stem: c for c in manifest if c["verify_ok"]}
    require(len(cases) == 12, "expected twelve positive M1 fixtures")
    with tempfile.TemporaryDirectory(dir=M2) as work:
        for path in corpus(M1, cases):
            case = cases[path.stem]
            elf = Path(work) / path.stem
            run(BIN / "lambek", "build", "--ir", path, "--backend", "seed", "-o", elf)
            elf.chmod(0o700)
            native = run(elf, code=case["exit_code"])
            require(native.stdout == case["stdout"].encode(), f"{path.name} native stdout mismatch")
            solo = run(VM, "--solo", path).stdout.decode().splitlines()
            outcome = solo[0].split()
            require(outcome in (["OUTCOME", label, str(native.returncode)]
                                for label in ("halted", "exited")), f"{path.name} {solo}")
            io = solo[1].split()
            require(io[:1] == ["IO"] and len(solo) == 5 and solo[3] == "LEAKS 0",
                    f"{path.name} invalid Solo output {solo}")
            output = b"".join(f"{int(value)}\n".encode() for value in io[1:])
            require(output == native.stdout, f"{path.name} Solo IO {output!r} vs ELF {native.stdout!r}")
    return len(cases)


def check_trace(name, events, workers, heap_cells):
    # --explore prints events per distinct result. Check the actual lifetimes,
    # including stack pops. The Lean runner also checks liveHeapBlocks on replay.
    live = {}
    children = set()
    spawned = allocated = 0
    for event in events:
        _, tid, action, *args = event.split()
        action = action.removeprefix("LambekSpec.ConcAction.")
        if action == "alloc":
            loc, _, _, stack = args
            require(loc not in live, f"{name} duplicate allocation {loc}")
            live[loc] = stack
            allocated += stack == "false"
        elif action == "free":
            loc, stack = args
            require(live.pop(loc, None) == stack, f"{name} unmatched free {loc}")
        elif action == "spawn":
            children.add((tid, args[0]))
            spawned += 1
        elif action == "join":
            children.remove((tid, args[0]))
    require(not children and spawned == workers, f"{name} incomplete spawn/join trace")
    require(not live and allocated == heap_cells, f"{name} allocated {allocated}, live {live}")
    if name == "epoch_rcu":
        require(any("FenceKind.globalExpedited" in e for e in events), "missing expedited fence")
    if name == "mp_dep_fence":
        require(any("SyncFenceKind.acquire" in e for e in events), "missing acquiring fence")


def explore(path):
    name = path.stem
    expected, schedules, workers, heap_cells = CASES[name]
    result = run(VM, "--explore", "--trace", "--max-depth", str(DEPTH),
                 "--max-states", str(STATE_LIMIT), path)
    lines = result.stdout.decode().splitlines()
    header = dict(line.split() for line in lines[:5])
    require(header["STUCK"] == header["TRAPPED"] == "false", f"{name} {header}")
    traces = int(header["TRACES"])
    if schedules is None:
        require(traces >= 1000, f"{name} insufficient coverage {header}")
    else:
        require(int(header["STATES"]) < STATE_LIMIT and traces == schedules,
                f"{name} incomplete exploration {header}, expected {schedules} schedules")

    outcomes = set()
    events = []
    output = iter(lines[5:])
    for line in output:
        if line.startswith("EVENT "):
            events.append(line)
            continue
        require(line.startswith("OUTCOME halted ") and next(output, None) == "IO",
                f"{name} unexpected observation {line}")
        check_trace(name, events, workers, heap_cells)
        events.clear()
        outcome = tuple(map(int, line.split()[2:]))
        require(outcome not in outcomes, f"{name} duplicate outcome {outcome}")
        outcomes.add(outcome)
    require(not events and outcomes == expected,
            f"{name} missing {expected - outcomes}, unexpected {outcomes - expected}")
    return traces, len(outcomes)


def check_rejections():
    files = corpus(M2 / "reject", REJECTIONS)
    for path in files:
        result = run(VM, "--explore", path, code=1)
        require(result.stderr.strip() == b"lambek_vm: invalid function" and not result.stdout,
                f"{path.name} expected verification failure, got {result.stderr!r}")
    return len(files)


def main():
    count = check_solo()
    results = [(path.stem, *explore(path)) for path in corpus(M2, CASES)]
    rejected = check_rejections()
    # Check source/fixture equality and replay each observed result with the
    # original read timestamps. Keep this out of module elaboration.
    driver = b"import LambekVM.Litmus\ndef main : IO Unit := LambekVM.Litmus.runAllLitmus\n"
    run("lake", "env", "lean", "--stdin", "--run", "-", data=driver, timeout=30)

    print(f"{'M2 program':<22} {'traces':>7} {'outcomes':>9}  coverage")
    for name, traces, outcomes in results:
        coverage = "bounded" if CASES[name][1] is None else "complete"
        print(f"{name:<22} {traces:>7} {outcomes:>9}  {coverage}")
    print(f"PASS  Solo/ELF {count}/12  M2 {len(results)}/{len(CASES)}  "
          f"rejections {rejected}/{len(REJECTIONS)}  stuck 0  leaks 0")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, KeyError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
