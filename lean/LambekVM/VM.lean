import LambekText.ParseLirt
import LambekSpec.Verify
import LambekSpec.ConcMachine

namespace LambekVM
open LambekSpec

inductive VMMode where
  | solo
  | explore (maxDepth : Nat := 24) (maxStates : Nat := 4096) (exploreWeakCas : Bool := false)
  | trace (choices : List SchedChoice)

structure VMConfig where
  stackSlotBytes : Nat := 65536
  maxSteps : Nat := 100000
  verify : Bool := true
  mode : VMMode := .solo
  spawnSuccess : Bool := true
  trace : Bool := false

structure VMRunResult where
  outcome : Option ConcOutcome := none
  steps : Nat := 0
  liveHeapBlocks : Nat := 0
  maxStackUsed : Nat := 0
  events : List ConcEvent := []
  -- Preserve output even when execution runs out of fuel or gets stuck.
  io : List UInt64 := []
  error : Option String := none
deriving Repr

structure VMExploreResult where
  distinctOutcomes : List ConcOutcome := []
  stuckFound : Bool := false
  stuckWitness : Option (List SchedChoice) := none
  trappedFound : Bool := false
  statesExplored : Nat := 0
  completedTraces : Nat := 0
  maxStackUsed : Nat := 0
  -- When requested, one representative trace per distinct outcome, in order.
  traces : List (List ConcEvent) := []
  error : Option String := none
deriving Repr

/-- Use declaration order so sparse function IDs do not affect address spacing. -/
def initCodeAddrs (p : Prog) : List (FuncId × PhysAddr) :=
  p.funcs.zipIdx.map fun (f,i) => (f.id, 0x100000 + i * 16)

private def prepare (p : Prog) (args : List RawVal) (cfg : VMConfig) :
    Except String (ProgTypes × ConcState) := do
  if cfg.verify then verifyProg p
  let some types := collectProgTypes p | throw "cannot collect program types"
  let some s := initConcState p args (initCodeAddrs p)
    | throw "cannot initialize static storage or bind main arguments"
  return (types,s)

private def peakStack (s : ConcState) (peak : Nat) : Nat :=
  s.threads.entries.foldl (fun n entry => max n entry.2.stackUsed) peak

private def finish (s : ConcState) (steps peak : Nat) (events : List ConcEvent) : VMRunResult :=
  { outcome := s.outcome, steps, maxStackUsed := peak, events := events.reverse
    io := s.heap.ioLog.map Prod.snd
    liveHeapBlocks := s.heap.raw.blocks.countP fun b => b.alive && !b.isStatic && !b.isStack }

-- A finite replay stops at the end of its prefix, without inventing Solo steps.
private def drive (p : Prog) (types : ProgTypes) (cfg : VMConfig) (s : ConcState)
    (peak : Nat) (events : List ConcEvent) : Nat → VMRunResult
  | 0 => finish s cfg.maxSteps peak events
  | fuel+1 => Id.run do
    let steps := cfg.maxSteps - (fuel+1)
    let .running := s.status | return finish s steps peak events
    let (choice, cfg) ← match cfg.mode with
      | .trace [] => return finish s steps peak events
      | .trace (c::cs) => pure (c, {cfg with mode := .trace cs, trace := true})
      | .solo => pure ({tid := 0, spawnSuccess := cfg.spawnSuccess : SchedChoice}, cfg)
      | .explore .. => return {error := some "use exploreSchedules or exploreLirText for exploration"}
    match stepConc p types zeroMmio noExtern cfg.stackSlotBytes s choice with
    | .stuck => return finish {s with status := .stuck} (steps+1) peak events
    | .ok u ev =>
      return drive p types cfg u (peakStack u peak) (if cfg.trace then ev::events else events) fuel

/-- Run thread zero with latest reads, or replay an explicit schedule. -/
def runSolo (p : Prog) (args : List RawVal := []) (cfg : VMConfig := {}) : VMRunResult :=
  match prepare p args cfg with
  | .error msg => {error := some msg}
  | .ok (types,s) => drive p types cfg s 0 [] cfg.maxSteps

def runLirText (src : String) (args : List RawVal := []) (cfg : VMConfig := {}) : VMRunResult :=
  match LambekText.parseLirt src with
  | .error msg => {error := some msg}
  | .ok p => runSolo p args cfg

private def threadChoices (ww : WordWidth) (s : ConcState) (weak : Bool) (acc : List SchedChoice)
    (t : ThreadState) : List SchedChoice := Id.run do
  if t.completed.isSome || t.joined then return acc
  let c : SchedChoice := {tid := t.tid}
  match t.expr with
  | .threadJoin r .. =>
    let some k := t.nat r | return acc
    let some child := s.threads.find? k | return acc
    if child.completed.isSome && !child.joined && k != t.tid then return c::acc
    return acc
  | .step (.effect (.atomicLoad ty ord _ ptr ..)) _ =>
    let some (l,o) := t.ptr ptr | return acc
    let n := ty.byteWidth ww
    let some ph := s.heap.phases.lookupObject l o n | return acc
    let view := t.effView ptr
    let sc := decide (ord = .seqCst)
    return s.heap.msgs.foldl (fun cs m =>
      if s.heap.eligibleAtomicMsg view l o n ph.phaseId sc m then
        {c with pickTs := m.ts}::cs
      else cs) acc
  | .step (.effect (.atomicCas _ true ..)) _ =>
    if weak then return {c with spuriousFail := true}::c::acc
    return c::acc
  | _ => return c::acc

/-- In thread order, with newest eligible reads first. A blocked join contributes
no transition, even if its parent is the lowest-numbered thread. -/
def enabledChoices (ww : WordWidth) (s : ConcState) (exploreWeakCas : Bool := false) : List SchedChoice :=
  match s.status with
  | .running =>
    (s.threads.entries.foldl (fun cs entry => threadChoices ww s exploreWeakCas cs entry.2) []).reverse
  | _ => []

private structure Branch where
  state : ConcState
  remaining : Nat
  path : List SchedChoice := []
  events : List ConcEvent := []

private structure Pending where
  branch : Branch
  next : SchedChoice
  others : List SchedChoice

private def complete (r : VMExploreResult) (b : Branch) (out : ConcOutcome)
    (trace : Bool) : VMExploreResult := Id.run do
  let r := {r with completedTraces := r.completedTraces + 1}
  if r.distinctOutcomes.contains out then return r
  let r := {r with distinctOutcomes := out::r.distinctOutcomes
                   traces := if trace then b.events.reverse::r.traces else r.traces}
  match out with
  | .stuck => return {r with stuckFound := true, stuckWitness := some b.path.reverse}
  | .trapped .. => return {r with trappedFound := true}
  | _ => return r

-- A frame retains the untried choices, so each unit of state fuel pays for
-- exactly one visited prefix. Sibling states are built only when visited.
private def visit (ww : WordWidth) (b : Branch) (pending : List Pending) (r : VMExploreResult)
    (weak trace : Bool) : List Pending × VMExploreResult := Id.run do
  let r := {r with statesExplored := r.statesExplored+1
                   maxStackUsed := peakStack b.state r.maxStackUsed}
  let .running := b.state.status |
    return (pending, complete r b (b.state.outcome.getD .stuck) trace)
  if b.remaining == 0 then return (pending,r)
  let c::cs := enabledChoices ww b.state weak | return (pending, complete r b .stuck trace)
  return (⟨b,c,cs⟩::pending,r)

private def dfs (p : Prog) (types : ProgTypes) (cfg : VMConfig) (weak : Bool)
    (pending : List Pending) (r : VMExploreResult) : Nat → VMExploreResult
  | 0 => r
  | fuel+1 =>
    match pending with
    | [] => r
    | ⟨b,c,cs⟩::rest =>
      let rest := match cs with
        | [] => rest
        | x::xs => ⟨b,x,xs⟩::rest
      let (state,events) := match stepConc p types zeroMmio noExtern cfg.stackSlotBytes b.state c with
        | .ok s ev => (s, if cfg.trace then ev::b.events else b.events)
        | .stuck => ({b.state with status := .stuck}, b.events)
      let child := {state, remaining := b.remaining-1, path := c::b.path, events : Branch}
      let (pending,r) := visit p.wordWidth child rest r weak cfg.trace
      dfs p types cfg weak pending r fuel

/-- Explore schedule prefixes. Depth counts transitions and the root counts
as one state. A cutoff does not imply a terminal outcome. -/
def exploreSchedules (p : Prog) (args : List RawVal := []) (cfg : VMConfig := {}) :
    VMExploreResult := Id.run do
  let (types,s) ← match prepare p args cfg with
    | .error msg => return {error := some msg}
    | .ok init => pure init
  let (depth,states,weak) := match cfg.mode with
    | .explore d n w => (d,n,w)
    | _ => (24,4096,false)
  let fuel+1 := states | return {}
  let (pending,r) := visit p.wordWidth {state := s, remaining := depth} [] {} weak cfg.trace
  let r := dfs p types cfg weak pending r fuel
  return {r with distinctOutcomes := r.distinctOutcomes.reverse, traces := r.traces.reverse}

def exploreLirText (src : String) (args : List RawVal := []) (cfg : VMConfig := {}) :
    VMExploreResult :=
  match LambekText.parseLirt src with
  | .error msg => {error := some msg}
  | .ok p => exploreSchedules p args cfg

end LambekVM
