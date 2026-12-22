import LambekSpec.Passes.AlgOptProof

/-! Plan-directed look-through. The plan selects occurrences in the source.
It never seeds the replay engine's semantic hypotheses. An unproved cut can
still carry an immutable read into its live arm while retaining the guard.
The two validators operate on the actual compacted bodies. -/
namespace LambekSpec.Passes
namespace CertMemOpt
open StructOpt MemOptConc

abbrev Sites := List (List Nat × Nat)

def child (i : Nat) (sites : Sites) : Sites :=
  sites.filterMap fun
    | (j::xs,k) => if i == j then some (xs,k) else none
    | _ => none

def choice (sites : Sites) : Option Nat :=
  (sites.find? fun s => s.1.isEmpty).map Prod.snd

inductive Phase where
  | memory
  | constants

structure State where
  mem : Facts := {}
  literals : Constants := .nil
  active : Bool := false

/-- Track dominating reads even before a selected branch. A substitution
is made only inside a selected arm. No exclusive writes cross a branch. -/
def memoryStep (ft : FuncTypes) (s : State) (i : Instr) : Option Instr × State :=
  let out := s.mem.wires.instr i
  let next := s.mem.after ft i
  match i with
  | .mem (.load ptr _ cap _ _ [dst] none) =>
    if immutable ft ptr cap then
      if let some prev := s.mem.read ptr cap true then
        if s.active then (none,{s with mem := next.link dst prev})
        else (some out,{s with mem := next})
      else (some out,{s with mem := next.remember ptr cap dst})
    else (some out,{s with mem := next})
  | _ => (some out,{s with mem := next})

def constantStep (ww : WordWidth) (s : State) (i : Instr) : Option Instr × State :=
  match i with
  | .pure op args d =>
    match foldValue ww s.literals op args with
    | some (w,v) =>
      let next := {s with literals := s.literals.put d (w,v)}
      (some (if s.active then .pure (.const w v) [] d else i),next)
    | none => (some i,s)
  | _ => (some i,s)

/-- A dominance proof may provide a replacement for a narrow witness.
Restrict this path to value substitutions (no capability edits). -/
def memoryCut (p : Prog) (ft : FuncTypes) (s : State) (test : NarrowCond)
    (es : List Expr) (live : Nat) : Option (Option Instr × State) := do
  guard (test matches .brLt .. | .brLe .. | .brNz .. | .brAligned ..)
  let fold ← select p ft 0 s.mem.forgetWrites test es
  guard (fold.index == live)
  return (fold.before,{s with mem := fold.facts,active := true})

/-- Even an unused witness can be discarded only when paired replay
proves the selected outcome. A retained guard still allows propagation. -/
def constantCut (s : State) (test : NarrowCond) (es : List Expr) (live : Nat) :
    Option (Option Instr × State) := do
  match test with
  | .brSwitch .. => guard (selected s.literals test == some live)
  | .brNz r d =>
    guard (live == 0 && (s.literals.get r).any (fun x => x.2 != 0))
    guard (!escapes (mark .nil [d]) (← listGet es live))
  | _ => none
  return (none,{s with active := true})

/- Consume paths in original SSA order, even when a step is deleted.
Accumulate the unary spine so long basic blocks take constant stack. -/
mutual
def walk (p : Prog) (ft : FuncTypes) (phase : Phase) (sites : Sites) (s : State)
    (acc : List SpineFrame) : Expr → Expr
  | .step i e =>
    let (out,next) := match phase with
      | .memory => memoryStep ft s i
      | .constants => constantStep p.wordWidth s i
    let acc := match out with
      | none => acc
      | some op => .step op :: acc
    walk p ft phase (child 0 sites) next acc e
  | .branch test es =>
    let k := s.mem.wires.narrow test
    let live := choice sites
    let cut := live.bind fun i => match phase with
      | .memory => memoryCut p ft s k es i
      | .constants => constantCut s k es i
    let arms := walkArms p ft phase sites s k live (cut.map Prod.snd) 0 es
    let kept := Expr.branch k arms
    let out := match cut,live.bind (listGet arms) with
      | some (before,_),some arm => prepend before arm
      | _,_ => kept
    unwindSpine acc out
  | .jp j vs cs q b e =>
    let inner := {s with mem := s.mem.header ft vs cs}
    unwindSpine acc <| .jp j vs cs q
      (walk p ft phase (child 0 sites) inner [] b)
      (walk p ft phase (child 1 sites) {s with mem := s.mem.forgetWrites} [] e)
  | .loop vs cs w ds ts q b =>
    let inner := {s with mem := s.mem.header ft ds ts}
    unwindSpine acc <| .loop (vs.map s.mem.wires.vMap) cs w ds ts q
      (walk p ft phase (child 0 sites) inner [] b)
  | .call k vs cs ds ts σ q e =>
    let w := s.mem.wires
    let next := {s with mem := (s.mem.consume cs).forgetWrites.bind ft ds ts}
    walk p ft phase (child 0 sites) next
      (.call (w.target k) (vs.map w.vMap) cs ds ts σ q :: acc) e
  | .threadJoin r c vs cs q e =>
    let next := {s with mem := s.mem.forgetWrites.bind ft vs cs}
    walk p ft phase (child 0 sites) next
      (.threadJoin (s.mem.wires.vMap r) c vs cs q :: acc) e
  | .jmp j vs cs w => unwindSpine acc (.jmp j (vs.map s.mem.wires.vMap) cs w)
  | .contLoop vs cs w => unwindSpine acc (.contLoop (vs.map s.mem.wires.vMap) cs w)
  | .tailCall k vs cs σ w =>
    unwindSpine acc (.tailCall (s.mem.wires.target k) (vs.map s.mem.wires.vMap) cs σ w)
  | .ret vs cs w => unwindSpine acc (.ret (vs.map s.mem.wires.vMap) cs w)
  | .exit r c => unwindSpine acc (.exit (s.mem.wires.vMap r) c)
  | .trap c => unwindSpine acc (.trap c)
def walkArms (p : Prog) (ft : FuncTypes) (phase : Phase) (sites : Sites) (s : State)
    (test : NarrowCond) (live : Option Nat) (cut : Option State) (i : Nat) :
    List Expr → List Expr
  | [] => []
  | e::es =>
    let next := if live == some i then
        cut.getD {s with mem := arm ft s.mem test i,active := true}
      else {s with mem := arm ft s.mem test i,active := s.active && live.isNone}
    walk p ft phase (child i sites) next [] e ::
      walkArms p ft phase sites s test live cut (i+1) es
end

def propose (p : Prog) (types : ProgTypes) (phase : Phase) (plan : CertLivePlan) (f : Func) : Func :=
  let sites := (plan.filter fun a => a.1 == f.id).map Prod.snd
  if sites.isEmpty then f else
  match types.get f.id with
  | none => f
  | some ft =>
    let mem := ({} : Facts).bind ft (f.paramVals.map Prod.fst) (f.paramCaps.map Prod.fst)
    compact f (walk p ft phase sites {mem} [] f.body)

def draft (p : Prog) (phase : Phase) (plan : CertLivePlan) : Prog :=
  match collectProgTypes p with
  | none => p
  | some types => {p with funcs := p.funcs.map (propose p types phase plan)}

/-- Both replay engines distinguish advanceTarget from unlock. No plan
entry can discharge a guarded backedge, or authorize a target-only spin. -/
def replay (phase : Phase) (p candidate : Prog) : {q : Prog // WfProgRefines p q} :=
  match phase with
  | .memory => MemOptConc.Replay.validateDraft candidate p
  | .constants => AlgOpt.Replay.validateDraft candidate p

def check (phase : Phase) (p candidate : Prog) : Bool :=
  decide ((replay phase p candidate).val = candidate)

/-- Re-index surviving branches before any subsequent pass sees the plan.
If replay cannot recover a path, discard the edit and retain the old paths. -/
def transport (phase : Phase) (p q : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  match phase with
  | .memory => CertTransport.memoryPhase p q plan
  | .constants =>
    CertTransport.replay p q plan fun g f d => do
      let ci := AlgOpt.Replay.cleanIndex g.src
      let r := AlgOpt.Replay.traceCheck g ci false (AlgOpt.Replay.checkFuel f d) false []
        (AlgOpt.Replay.startIn ci.val f) (AlgOpt.Replay.startIn ci.val d)
      r.trail?

abbrev Result (p : Prog) := {q : Prog // WfProgRefines p q} × CertLivePlan

def keep (p : Prog) (plan : CertLivePlan) : Result p := (⟨p,.refl⟩,plan)

def applyPhase (p : Prog) (phase : Phase) (plan : CertLivePlan) : Result p :=
  if plan.isEmpty then keep p plan else
  let goal := draft p phase plan
  if goal.funcs = p.funcs then keep p plan else
  let checked := replay phase p goal
  match transport phase p checked.val plan with
  | some out => (checked,out)
  | none => keep p plan

def run (p : Prog) : CertLivePlan → Result p
  | [] => keep p []
  | a::as =>
    match CertTransport.normalize p (a::as) with
    | none => keep p (a::as)
    | some sites =>
      let (mid,remaining) := applyPhase p .memory sites
      let (last,out) := applyPhase mid.val .constants remaining
      (⟨last.val,mid.property.trans last.property⟩,out)

end CertMemOpt

def certMemOptProg (p : Prog) (plan : CertLivePlan) : Prog :=
  (CertMemOpt.run p plan).1.val

def certMemOptWithPlan (p : Prog) (plan : CertLivePlan) : Prog × CertLivePlan :=
  let result := CertMemOpt.run p plan
  (result.1.val,result.2)

end LambekSpec.Passes
