#!/usr/bin/env python3
"""Stop 2 Linux x86-64 ELF parity and planted-bug rejection.

Uses prebuilt Lambek tools and Lean libraries. Forest proof objects and all
executables are temporary. The default checks live Lean validators on fib.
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
import time

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
M1 = ROOT / "examples/m1"
FOREST = ROOT / "examples/forest_chase"
GOLDEN = 20912
SMOKE = "Lrat.entry_lrat_smoke"
FIXTURES = ("fib", "array", "box", "option_box", "vtable", "stack_align32",
            "bitops_mulhi", "wbox", "arena", "ro_arena", "brand_scope", "wide_take_bytes")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def invoke(*cmd, data=b"", timeout=180, env=None, cwd=ROOT):
    return subprocess.run(cmd, input=data, capture_output=True, timeout=timeout, cwd=cwd, env=env)


def run(*cmd, **kwargs):
    p = invoke(*cmd, **kwargs)
    if p.returncode:
        raise RuntimeError(f"{' '.join(map(str, cmd))} returned {p.returncode}\n"
                           f"{(p.stdout + p.stderr).decode(errors='replace')}")
    return p.stdout


def runner(override):
    candidates = [override] if override else [
        *( [Path(os.environ["X86_RUN_BIN"])] if os.environ.get("X86_RUN_BIN") else [] ),
        ROOT / ".lake/packages/x86/x86-run",
    ]
    for path in candidates:
        exe = path / ".lake/build/bin/x86-run" if path.is_dir() else path
        if exe.is_file() and os.access(exe, os.X_OK):
            return exe.resolve()
    raise ValueError(f"missing executable x86-run in {candidates}, supply --x86-run")


def check_elf(elf):
    raw = elf.read_bytes()
    require(len(raw) >= 64 and raw.startswith(b"\x7fELF\x02\x01\x01"), f"{elf.name} invalid ELF64")
    kind, machine, version, entry, offset = struct.unpack_from("<HHIQQ", raw, 16)
    size, stride, count = struct.unpack_from("<HHH", raw, 52)
    require(kind in (2, 3) and machine == 62 and version == 1 and size == 64 and
            stride == 56 and size <= offset and offset + stride * count <= len(raw),
            f"{elf.name} expected x86-64 ET_EXEC or ET_DYN with valid program headers")
    executable = False
    for i in range(count):
        ty, flags, off, addr, _, filesz, memsz, _ = struct.unpack_from(
            "<II6Q", raw, offset + i * stride)
        require(ty not in (2, 3), f"{elf.name} unexpected PT_DYNAMIC or PT_INTERP")
        if ty == 1:
            require(filesz <= memsz and off + filesz <= len(raw), f"{elf.name} bad PT_LOAD")
            if flags & 1 and addr <= entry < addr + filesz:
                executable = True
    require(executable, f"{elf.name} entry outside executable PT_LOAD")


def solo(lirt, status, stdout=b""):
    raw = run(BIN / "lambek_vm", "--solo", lirt)
    match = re.fullmatch(rb"OUTCOME halted (\d+)\nIO((?: \d+)*)\nSTEPS \d+\nLEAKS 0\n"
                         rb"MAX_STACK \d+\n?", raw)
    require(match, f"{lirt.name} unexpected Solo result {raw!r}")
    # ioEmit prints each unsigned word as a line. Linux exposes only the low byte.
    result = int(match[1]), b"".join(word + b"\n" for word in match[2].split())
    require(result == (status, stdout), f"{lirt.name} expected {(status, stdout)!r}, Solo {result!r}")
    return status & 255, stdout


def parity(elf, x86, expected):
    check_elf(elf)
    native = invoke(elf)
    model = invoke(x86, elf)
    linux = native.returncode, native.stdout
    simulated = model.returncode, model.stdout
    if linux != simulated:
        sys.exit(f"CIRCUIT_BREAKER: {elf.name} Linux {linux!r}, x86-run {simulated!r}, "
                 f"Linux stderr={native.stderr!r}, x86-run stderr={model.stderr!r}")
    require(linux == expected, f"{elf.name} Linux and x86-run {linux!r}, Solo {expected!r}")
    print(f"PASS  {elf.name} Linux == x86-run == Solo  exit {linux[0]} stdout {linux[1]!r}",
          flush=True)


def native(work, lirt, opt=True):
    elf = work / (lirt.stem + (".opt" if opt else ".no-opt"))
    flags = [] if opt else ["--no-opt"]
    run(BIN / "lambek_native", "--arch", "x86_64", *flags, lirt, "-o", elf)
    return elf


def m1(work, x86):
    rows = json.loads((M1 / "manifest.json").read_text())["fixtures"]
    cases = {row["file"]: row for row in rows if row["verify_ok"]}
    for name in FIXTURES:
        lirt = M1 / f"{name}.lirt"
        row = cases[lirt.name]
        expected = solo(lirt, row["exit_code"], row["stdout"].encode())
        for opt in (True, False):
            parity(native(work, lirt, opt), x86, expected)


def lrat(work, x86, opts):
    if opts.skip_isabelle:
        print("SKIP  LRAT smoke (--skip-isabelle)")
        return
    if opts.lrat_thingol:
        source = opts.lrat_thingol.resolve()
    else:
        require(shutil.which("isabelle"), "missing isabelle, supply --lrat-thingol or --skip-isabelle")
        source = work / "Lrat.thingol"
        p = invoke("isabelle", "export", "-n", "-d", ROOT / "isabelle", "-O", work,
                   "-p", "2", "-x", "*:**.thingol", "LambekLrat")
        detail = (p.stdout + p.stderr).decode(errors="replace")
        if p.returncode and re.search(r"(Missing build database|Missing session database|"
                                      r"No build database|Session not built).*LambekLrat", detail, re.I):
            print(f"SKIP  LambekLrat session unbuilt ({detail.strip()})")
            return
        require(not p.returncode, f"isabelle export failed\n{detail}")
    require(source.is_file(), f"missing LRAT export {source}")
    lirt = work / f"{SMOKE}.lirt"
    run(BIN / "lambek_extract", "--thingol", source, "--entry", SMOKE,
        "--opt", "--emit", "lirt", "--out", lirt)
    parity(native(work, lirt), x86, solo(lirt, 0))


def driver(lirt, elf, opt=False):
    return [BIN / "lambek", "build", "--ir", lirt, "--backend", "native", "--target",
            "x86_64", "--opt" if opt else "--no-opt", "-o", elf]


def certificate(work, name):
    # Instantiate ForestChaseElab's proof macros one theorem per kernel root.
    # This keeps the N=4096 benchmark proofs out of the three smoke checks.
    prefix = Path(run("lean", "--print-prefix").decode().strip())
    paths = os.pathsep.join(map(str, (work, ROOT / ".lake/build/lib/lean", prefix / "lib/lean")))
    env = dict(os.environ, LEAN_PATH=paths)
    elab = work / "ForestChaseElab.olean"
    if not elab.exists():
        run("lean", "-R", FOREST, "-o", elab, FOREST / "ForestChaseElab.lean", env=env)
    plan = "lbkPlan" if name == "lbk_forest" else "optPlan"
    fill = "" if name == "lbk_forest" else """
def fillData : Func × RawFuncTypes := forest_fill_data
theorem sharedFill : Replay.FillProof fillData := certify_fill fillData
"""
    proof = f"""import ForestChaseElab
namespace ForestChaseCert
open LambekSpec LambekProof
def program : Prog := forest_lirt "{name}.lirt"
def sites := {plan}.map fun a => (a.funcId,a.path,a.liveArm)
{fill}
theorem {name}_cert : ClosedDeadArmBundle program sites :=
  certify_ir program "{name}.lirt"
end ForestChaseCert
"""
    print(f"Checking {name} ClosedDeadArmBundle ...", flush=True)
    run("lean", "-j2", "--stdin", "-o", work / f"{name}.olean", cwd=FOREST,
        data=proof.encode(), env=env, timeout=900)
    # Lean 4.38 defines WellFounded.fixF via Classical.choice (Acc has no large elim),
    # so LambekSpec's sparse matchers / Nat.land require standard Lean axioms (std).
    return ["--kernel-bin", BIN / "lambek-kernel-olean-native", "--kernel-threads", "8",
            "--cert-mod", name, "--cert-policy", "std", "--olean-path", paths]


def forests(work, x86):
    for name in ("lbk_forest", "lean_forest", "isa_forest"):
        lirt = FOREST / f"{name}.lirt"
        expected = solo(lirt, GOLDEN)
        baseline, certified = work / f"{name}.plain", work / f"{name}.certified"
        run(*driver(lirt, baseline))
        parity(baseline, x86, expected)
        decl = f"ForestChaseCert.{name}_cert"
        args = [*certificate(work, name), "--cert-decl", decl, "--cert-plan"]
        run(*driver(lirt, certified), *args, lirt.with_suffix(".plan"), timeout=600)
        parity(certified, x86, expected)
        require(baseline.read_bytes() != certified.read_bytes(), f"{name} plan had no effect")
        if name == "lbk_forest":
            bad = work / "flipped.plan"
            bad.write_text("2 0,0 1\n")
            out = work / "flipped.elf"
            p = invoke(*driver(lirt, out), *args, bad, timeout=600)
            if p.returncode == 0 or out.exists():
                sys.exit(f"CIRCUIT_BREAKER: {name} accepted flipped DeadArmPlan (2,[0,0],1) "
                         f"exit {p.returncode}, ELF exists={out.exists()}")
            require(p.returncode == 1 and f"kernel rejected {decl} (exit 1)".encode() in p.stderr,
                    f"unexpected certificate failure {p.returncode} {p.stderr!r}")
            print("PASS  kernel rejected flipped DeadArmPlan (2,[0,0],1)", flush=True)


# Use the driver's current runtime layout for the Flat witness. Older standalone
# lambek_native binaries can have different stub lengths. Never count a mutation
# as rejected until the unmodified file passes the same validator.
CONTROLS = r"""
import LambekText.ParseLirt
import LambekX86Proof.ValFlat
import LambekBackend.Native.ValMach
import LambekSpec.Passes.OptPipeline
open LambekSpec LambekBackend LambekX86Proof

def reject (label : String) (accepted : Bool) : IO Unit := do
  if accepted then throw (IO.userError ("CIRCUIT_BREAKER: accepted " ++ label))
  IO.println ("PASS  rejected " ++ label)

def checkFib (file : String) : IO Unit := do
  let p ← IO.ofExcept (LambekText.parseLirt (← IO.FS.readFile "examples/m1/fib.lirt"))
  let a ← IO.ofExcept (compileNative .x86_64 p)
  let m := a.allocated
  let bs := (← IO.FS.readBinFile file).data.toList.map UInt8.toBitVec
  let some v := checkElfLayout bs | throw (IO.userError "invalid clean fib ELF")
  unless checkMach a.optimized m && verifySW m && checkFlatX86 v m do
    throw (IO.userError "clean fib failed Mach/verifySW/Flat")
  let some layout := flatLayout v m | throw (IO.userError "missing fib layout")
  let fn :: _ := layout.funcs | throw (IO.userError "missing fib function")
  let start := v.entryOff + fn.start
  unless (bs.drop start).take 4 == [0x55,0x48,0x8b,0xec] do
    throw (IO.userError "expected push rbp and mov rbp,rsp")
  let some call := fn.sites.find? (fun s => match s.op with
    | .rel .call _ => true | _ => false) | throw (IO.userError "missing rel32 call")
  let patch := fun (off : Nat) (mask : _root_.X86.Byte) => do
    let some b := bs[off]? | throw (IO.userError "mutation outside file")
    let some w := checkElfLayout (bs.set off (b ^^^ mask))
      | throw (IO.userError "text mutation failed ELF parsing")
    pure (checkFlatX86 w m)
  -- Change only e_entry, then swap RBP and RSP in the ModRM byte.
  let some b := bs[24]? | throw (IO.userError "missing entry")
  reject "fib ELF e_entry bit 0" (checkElfLayout (bs.set 24 (b ^^^ 1))).isSome
  reject s!"fib swapped RBP/RSP at byte {start+3}" (← patch (start+3) (0xec ^^^ 0xe5))
  let f :: fs := m.funcs | throw (IO.userError "missing allocated fib")
  let _ :: more := f.shrinkWrap.restores | throw (IO.userError "missing callee-save restore")
  let lost := { f with shrinkWrap := { f.shrinkWrap with restores := more } }
  let bad := { m with funcs := lost :: fs }
  reject "fib dropped callee-save restore (verifySW)" (verifySW bad)
  reject "fib dropped callee-save restore (Flat)" (checkFlatX86 v bad)
  let disp := v.entryOff + call.off + 1
  reject s!"fib rel32 call displacement at byte {disp}" (← patch disp 1)

open LambekSpec.Passes Verify StructOpt
def checkSpin : IO Unit := do
  let f : Func := { id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
                    body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0 }
  let p : Prog := { funcs := [f], main := 0, schema := [], packs := [], sigs := [],
                    externs := [], statics := [] }
  let spin := { f with numCaps := 2, body := .loop [] [0] {} [] [(1,.stackTop 0 0)] {} (.contLoop [] [1] {}) }
  let q := { p with funcs := [spin] }
  IO.ofExcept (verifyProg p)
  IO.ofExcept (verifyProg q)
  match h : collectProgTypes p with
  | none => throw (IO.userError "could not type source")
  | some src =>
    unless (attempt p src h (funcIndex p)).isOk do
      throw (IO.userError "StructOpt rejected identity")
    reject "ret () to silent loop (StructOpt)" (attempt p src h (funcIndex q)).isOk
  reject "ret () to silent loop (MemOpt)" (decide ((MemOptConc.Replay.validateDraft q p).val.funcs ≠ p.funcs))
  reject "ret () to silent loop (AlgOpt)" (decide ((AlgOpt.Replay.validateDraft q p).val.funcs ≠ p.funcs))

#eval show IO Unit from do
  let some work ← IO.getEnv "TMPDIR" | throw (IO.userError "missing TMPDIR")
  checkFib (work ++ "/fib.driver")
  checkSpin
  IO.println "live controls complete"
"""


def lean_controls(work, x86, extended):
    elf = work / "fib.driver"
    run(*driver(M1 / "fib.lirt", elf, True))
    parity(elf, x86, solo(M1 / "fib.lirt", 55, b"55\n"))
    script = CONTROLS
    if extended:
        script += """
def replay (name : String) : IO Unit := do
  let p ← IO.ofExcept (LambekText.parseLirt (← IO.FS.readFile ("examples/m1/" ++ name ++ ".lirt")))
  IO.ofExcept (verifyProg p)
  let s ← IO.ofExcept (selectProg .x86_64 p [] [])
  unless !p.hasExtern && checkMach p (eraseProg (scheduleProg s false)) do
    throw (IO.userError ("checkMach failed for " ++ name))
  IO.println ("PASS  checkMach " ++ name)
#eval show IO Unit from do
"""
        script += "".join(f'  replay "{name}"\n' for name in FIXTURES)
    print("Checking live Lean validators ...", flush=True)
    p = invoke("flock", "/tmp/lambek-v2-lake.lock", "lake", "env", "lean", "--stdin",
               data=script.encode(), timeout=900)
    log = (p.stdout + p.stderr).decode(errors="replace")
    if "CIRCUIT_BREAKER:" in log:
        sys.exit(log[log.index("CIRCUIT_BREAKER:"):].strip())
    require(p.returncode == 0 and "live controls complete" in log, log)
    print(log.strip(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--x86-run", type=Path, help="x86-run executable or project directory")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--lrat-thingol", type=Path, help="existing Lrat.thingol export")
    group.add_argument("--skip-isabelle", action="store_true", help="skip LRAT smoke")
    parser.add_argument("--run-lean-validators", "--check-lean-negatives", action="store_true",
                        help="extend the default six live rejection checks with checkMach "
                             "replay on every unoptimized M1 fixture")
    opts = parser.parse_args()
    require(sys.platform == "linux" and platform.machine() == "x86_64", "requires Linux x86-64")
    start = time.monotonic()
    x86 = runner(opts.x86_run)
    print(f"x86-run={x86}", flush=True)
    with tempfile.TemporaryDirectory(prefix="stop2_elf_") as tmp:
        work = Path(tmp).resolve()
        os.environ["TMPDIR"] = str(work)
        m1(work, x86)
        lrat(work, x86, opts)
        lean_controls(work, x86, opts.run_lean_validators)
        forests(work, x86)
    print(f"PASS  Stop 2 parity and 6/6 negative classes in {time.monotonic()-start:.2f}s")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
