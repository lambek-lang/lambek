import LambekVM.VM
import LambekText.ReadProg

namespace LambekVM
open LambekSpec

def usage : String :=
  "Usage: lambek_vm [OPTIONS] <file.lirt|file.lirb>\n" ++
  "  --solo                  Run deterministic single-thread Solo mode (default)\n" ++
  "  --no-spawn              Take the spawn failure arm in Solo mode\n" ++
  "  --explore               Explore weak-memory schedules (DFS)\n" ++
  "  --max-steps N           Max steps in Solo mode (default: 100000)\n" ++
  "  --max-depth N           Max trace depth in explore mode (default: 40)\n" ++
  "  --max-states N          Max states in explore mode (default: 8192)\n" ++
  "  --explore-weak-cas      Include spurious weak CAS failures in exploration\n" ++
  "  --stack-bytes N         Per-thread stack byte limit (default: 65536)\n" ++
  "  --arg N                 Pass u64 word argument to main (repeatable)\n" ++
  "  --trace                 Print step-by-step ConcEvent trace (one per outcome)\n" ++
  "  --no-verify             Skip verifyProg (for negative/raw testing)\n" ++
  "  --help                  Show this help message"

private structure Options where
  file : Option String := none
  args : List RawVal := []
  cfg : VMConfig := {}
  explore : Bool := false
  depth : Nat := 40
  states : Nat := 8192
  weak : Bool := false

private def parseArgs (opts : Options) : List String → Except String Options
  | [] => .ok {opts with args := opts.args.reverse}
  | "--no-spawn"::xs => parseArgs {opts with cfg.spawnSuccess := false} xs
  | "--solo"::xs => parseArgs {opts with explore := false} xs
  | "--explore"::xs => parseArgs {opts with explore := true} xs
  | "--explore-weak-cas"::xs => parseArgs {opts with weak := true} xs
  | "--trace"::xs => parseArgs {opts with cfg.trace := true} xs
  | "--no-verify"::xs => parseArgs {opts with cfg.verify := false} xs
  | flag::xs => do
    if !flag.startsWith "-" then
      if opts.file.isSome then throw "expected a single input file"
      parseArgs {opts with file := some flag} xs
    else
      if !["--arg","--max-steps","--max-depth","--max-states","--stack-bytes"].contains flag then
        throw s!"unknown option {flag}"
      let raw::rest := xs | throw s!"missing value for {flag}"
      let some n := raw.toNat? | throw s!"expected a natural number for {flag}"
      match flag with
      | "--max-steps" => parseArgs {opts with cfg.maxSteps := n} rest
      | "--max-depth" => parseArgs {opts with depth := n} rest
      | "--max-states" => parseArgs {opts with states := n} rest
      | "--stack-bytes" => parseArgs {opts with cfg.stackSlotBytes := n} rest
      | _ =>
        if n >= UInt64.size then throw "--arg exceeds u64 range"
        parseArgs {opts with args := .word (UInt64.ofNat n)::opts.args} rest

private def valueText : RawVal → String
  | .word w => toString w
  | .ptr l o => s!"ptr({l},{o})"
  | .zeroSlot => "zeroSlot"
  | .vec sh lanes => s!"vec({reprStr sh},[{String.intercalate "," (lanes.map toString)}])"

private def printOutcome (out : Option ConcOutcome) (partialIo : List UInt64 := []) : IO Unit := do
  let (label,values,mmio) := match out with
    | none => ("timeout",partialIo,[])
    | some .stuck => ("stuck",partialIo,[])
    | some (.trapped vs ms) => ("trapped",vs,ms)
    | some (.exited code vs ms) => (s!"exited {code}",vs,ms)
    | some (.halted ret vs ms) => (String.intercalate " " ("halted"::ret.map valueText),vs,ms)
  IO.println s!"OUTCOME {label}"
  IO.println (String.intercalate " " ("IO"::values.map toString))
  for ev in mmio do IO.println s!"MMIO {(repr ev).pretty 1024}"

private def printEvents (events : List ConcEvent) : IO Unit := do
  for e in events do IO.println s!"EVENT {e.tid} {(repr e.action).pretty 1024}"

private def printRun (r : VMRunResult) : IO UInt32 := do
  if let some msg := r.error then throw (IO.userError msg)
  printEvents r.events
  printOutcome r.outcome r.io
  IO.println s!"STEPS {r.steps}"
  IO.println s!"LEAKS {r.liveHeapBlocks}"
  IO.println s!"MAX_STACK {r.maxStackUsed}"
  match r.outcome with
  | some (.halted ..) | some (.exited ..) => return 0
  | _ => return 1

private def printExploration (r : VMExploreResult) : IO Unit := do
  if let some msg := r.error then throw (IO.userError msg)
  IO.println s!"STATES {r.statesExplored}"
  IO.println s!"TRACES {r.completedTraces}"
  IO.println s!"STUCK {r.stuckFound}"
  IO.println s!"TRAPPED {r.trappedFound}"
  IO.println s!"MAX_STACK {r.maxStackUsed}"
  let mut traces := r.traces
  for out in r.distinctOutcomes do
    if let events::rest := traces then
      printEvents events
      traces := rest
    printOutcome (some out)

def run (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    IO.println usage
    return 0
  let opts ← IO.ofExcept (parseArgs {} args)
  let some file := opts.file | throw (IO.userError usage)
  let p ← LambekText.readProgFile file
  if opts.explore then
    let cfg := {opts.cfg with mode := .explore opts.depth opts.states opts.weak}
    printExploration (exploreSchedules p opts.args cfg)
    return 0
  printRun (runSolo p opts.args opts.cfg)

end LambekVM

def main (args : List String) : IO UInt32 := do
  try
    LambekVM.run args
  catch err =>
    IO.eprintln s!"lambek_vm: {err}"
    return 1
