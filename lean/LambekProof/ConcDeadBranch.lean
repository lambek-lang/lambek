import LambekProof.DeadBranch
import LambekProof.MultiReplay
import LambekSpec.ConcSoloCollapse

/-! Dead arms under arbitrary schedules. The plan and paths have exactly the
same meaning as in Stage A. Only the ghost control state is thread indexed.
All data movement uses the concurrent register operations, including their
address dependencies. -/
namespace LambekProof
open LambekSpec

structure ConcMachine where
  prog : Prog
  types : ProgTypes
  mmio : MmioOracle
  ext : ExternOracle
  limit : Nat

def noConcExtern : ExternOracle := fun _ _ _ => none
def zeroConcMmio : MmioOracle := fun _ _ _ => 0

def ConcMachine.step (m : ConcMachine) (c : SchedChoice) (s : ConcState) :=
  stepConc m.prog m.types m.mmio m.ext m.limit s c

def ConcMachine.run (m : ConcMachine) (cs : List SchedChoice) (s : ConcState) :=
  runSteps m.prog m.types m.mmio m.ext m.limit s cs

structure SavedPath where
  path : BranchPath := []
  joins : SortedMap JoinId BranchPath := .empty
  joinLoops : SortedMap JoinId (Option BranchPath) := .empty
  loopTarget : Option BranchPath := none

structure ThreadPath extends SavedPath where
  callStack : List SavedPath := []
deriving Inhabited

def ThreadPath.child (p : ThreadPath) (i : Nat) : ThreadPath :=
  {p with path := p.path ++ [i]}

/-- The caller saves the address of its continuation. External calls
return immediately and tail transfers inherit the current return stack. -/
def ThreadPath.advance (p : ThreadPath) (e : Expr) (arm : Nat) : ThreadPath :=
  let k := p.child 0
  match e with
  | .branch .. => p.child arm
  | .step .. | .threadJoin .. | .call (.extern _) .. => k
  | .call .. => {callStack := k.toSavedPath :: p.callStack}
  | .tailCall .. => {callStack := p.callStack}
  | .ret .. =>
    match p.callStack with
    | [] => p
    | f :: rest => ⟨f,rest⟩
  | .jp j .. =>
    {p.child 1 with joins := p.joins.insert j k.path, joinLoops := p.joinLoops.insert j p.loopTarget}
  | .jmp j .. =>
    {p with path := (p.joins.find? j).getD p.path, loopTarget := (p.joinLoops.find? j).getD none}
  | .loop .. => {k with loopTarget := some k.path}
  | .contLoop .. => {p with path := p.loopTarget.getD p.path}
  | .exit .. | .trap .. => p

structure ErasedConcMachine where
  conc : ConcState
  paths : SortedMap Nat ThreadPath := .empty

def ErasedConcMachine.ofConc (s : ConcState) : ErasedConcMachine := {conc := s}

def ErasedConcMachine.pc (z : ErasedConcMachine) (tid : Nat) : ThreadPath :=
  (z.paths.find? tid).getD {}

def ErasedConcMachine.commit (z : ErasedConcMachine) (tid : Nat) (e : Expr) (arm : Nat)
    (ch : Conc.Change) : ErasedConcMachine :=
  let (s,u,ev) := ch
  let paths := match ev with
    | .spawn k => z.paths.insert k {}
    | _ => z.paths
  -- An overflowing call has not entered the callee. A stack push,
  -- like other instructions, already installed its continuation.
  let pc := match e,ev with
    | .call ..,.stackOverflow => z.pc tid
    | _,_ => (z.pc tid).advance e arm
  ⟨{s with threads := s.threads.insert tid u}, paths.insert tid pc⟩

private def concSplit (t : ThreadState) (lo hi len pre one post rem : VReg) :
    Option ThreadState := do
  let a ← t.nat lo
  let b ← t.nat hi
  return (t.splitIndex pre one post a (← t.nat len)).number rem (b-a-1)

/-- For a data match the address and static layout determine the load
annotation and field offsets. No discriminant is read. -/
private def concFields (p : Prog) (s : ConcState) (t : ThreadState)
    (tid r : Nat) (specs : MatchArmSpecs) (i : Nat) : Option Conc.Change := do
  let cl ← p.schema.lookup? tid
  let (l,o) ← t.ptr r
  let (delta,n) := Verify.discRange p.wordWidth cl.disc 0
  let ev := ConcAction.ordLoad l (o+delta) n
  match specs with
  | .cell _ => return (s,t,ev)
  | .pool ss =>
    let arm ← listGet cl.arms i
    let ds ← listGet ss i
    return (s,(ds.zip arm.fields).foldl (fun u ((d,one),f) => u.field l o r d one f) t,ev)

/-- Perform only the statically selected arm's bindings. In particular,
moves copy the source dependency and zero-slot bindings clear it. -/
def erasedConcNarrow (p : Prog) (ft : FuncTypes) (s : ConcState) (t : ThreadState)
    (test : NarrowCond) (i : Nat) : Option Conc.Change := do
  let arm := fun u => (s,u,ConcAction.branch i)
  match test,i with
  | .brNz r d,0 =>
    match ← ft.valTy r with
    | .bits (.int _) => return arm (← t.moves [d] [r])
    | .len .. => return arm (t.set d .zeroSlot)
    | _ => none
  | .brLt r _ d,0 | .brLe r _ d,0 => return arm (← t.moves [d] [r])
  | .brTakeBytes r k _ one tail,0 =>
    return arm ((t.set one .zeroSlot).number tail ((← t.nat r)-k))
  | .brAligned _ _ d,0 | .brAdj _ _ _ d,0 => return arm (t.set d .zeroSlot)
  | .brDivLen r stride d,0 => return arm (t.number d ((← t.nat r)/stride))
  | .brSwitch ..,_ | .brHasFeat ..,_ => return arm t
  | .brUnconsLen _ _ eq _ _,0 => return arm (t.set eq .zeroSlot)
  | .brUnconsLen n _ _ one tail,1 =>
    return arm ((t.set one .zeroSlot).number tail ((← t.nat n)-1))
  | .brPoolCastPod ty r len d n,0 =>
    let stride ← ty.byteSize? p.wordWidth p.schema
    return arm ((← t.moves [d] [r]).number n ((← t.nat len)/stride))
  | .brOpenPack _ _ _ _ slots _ specs,_ =>
    let spec ← listGet specs i
    return arm (← t.unpack slots spec.valDsts spec.zeroWitDsts)
  | .brMatch tid r _ _ specs,_ => concFields p s t tid r specs i
  | .brLtIdx a b n _ _ pre one post rem,0 => return arm (← concSplit t a b n pre one post rem)
  | .brLtIdx a _ n _ _ pre one post _,1 =>
    return arm (t.splitIndex pre one post (← t.nat a) (← t.nat n))
  | .brLtIdx a b n _ _ pre one post rem,2 => return arm (← concSplit t b a n pre one post rem)
  | _,_ => none

section
variable {p : Prog} {ft : FuncTypes} {s : ConcState} {t : ThreadState}
  {c : SchedChoice} {ch : Conc.Change}

private theorem concFields_sound
    (h : Conc.matchArm p ft s t tid r specs = some (i,ch)) :
    concFields p s t tid r specs i = some ch := by
  unfold Conc.matchArm at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨cl,layout,h⟩ := option_bind_some h
  obtain ⟨⟨l,o⟩,base,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨arm,entry,h⟩ := option_bind_some h
  dsimp only at h
  split at h <;> try contradiction
  · obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rw [concFields,layout,base]; rfl
  · obtain ⟨ds,dests,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rw [concFields,layout,base]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [entry,dests]; rfl

private theorem concIdx_sound
    (h : Conc.narrow p ft c s t (.brLtIdx a b n l u pre one post rem) = some (i,ch)) :
    erasedConcNarrow p ft s t (.brLtIdx a b n l u pre one post rem) i = some ch := by
  unfold Conc.narrow at h
  dsimp only at h
  obtain ⟨x,left,h⟩ := option_bind_some h
  obtain ⟨y,right,h⟩ := option_bind_some h
  obtain ⟨_,len,h⟩ := option_bind_some h
  split at h
  · rename_i eq
    cases h
    rw [Nat.min_eq_left (Nat.le_of_eq (Nat.beq_eq.mp eq)),erasedConcNarrow,left,len]; rfl
  split at h
  · rename_i lt
    have le := Nat.le_of_lt lt
    cases h
    rw [Nat.min_eq_left le,Nat.max_eq_right le,erasedConcNarrow]
    dsimp only [concSplit]
    rw [left,right,len]; rfl
  · rename_i ge
    have le := Nat.le_of_not_lt ge
    cases h
    rw [Nat.min_eq_right le,Nat.max_eq_left le,erasedConcNarrow]
    dsimp only [concSplit]
    rw [left,right,len]; rfl

theorem erasedConcNarrow_sound (shape : Erasable test i)
    (h : Conc.narrow p ft c s t test = some (i,ch)) :
    erasedConcNarrow p ft s t test i = some ch := by
  cases shape with
  | matchArm => exact concFields_sound h
  | ltIdx | eqIdx | gtIdx => exact concIdx_sound h
  | nz =>
    unfold Conc.narrow at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨v,ty,h⟩ := option_bind_some h
    rw [erasedConcNarrow]
    dsimp only
    rw [ty]
    cases v <;> try contradiction
    case bits b =>
      cases b <;> try contradiction
      obtain ⟨_,move,h⟩ := option_bind_some h
      dsimp only at h
      split at h <;> cases h
      rw [Option.bind_eq_bind,Option.bind_some,move]; rfl
    case len =>
      dsimp only at h
      split at h <;> cases h
      rfl
  | lt | le =>
    unfold Conc.narrow at h
    iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,move,h⟩ := option_bind_some h
    dsimp only at h
    split at h <;> cases h
    rw [erasedConcNarrow,move]; rfl
  | aligned | divLen | chunk | empty | uncons =>
    unfold Conc.narrow at h
    obtain ⟨_,read,h⟩ := option_bind_some h
    dsimp only at h
    split at h <;> cases h
    first | rfl | (rw [erasedConcNarrow,read]; rfl)
  | adj =>
    unfold Conc.narrow at h
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    dsimp only at h
    split at h <;> cases h
    rfl
  | switch =>
    unfold Conc.narrow at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rfl
  | hasFeat | noFeat =>
    unfold Conc.narrow at h
    dsimp only at h
    split at h <;> cases h
    rfl
  | poolCastPod =>
    unfold Conc.narrow at h
    obtain ⟨_,stride,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,len,h⟩ := option_bind_some h
    split at h
    · obtain ⟨_,move,h⟩ := option_bind_some h
      dsimp only at h
      split at h <;> cases h
      rw [erasedConcNarrow,stride,move,len]; rfl
    · obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,move,h⟩ := option_bind_some h
      dsimp only at h
      split at h <;> cases h
      rw [erasedConcNarrow,stride,move,len]; rfl
  | openPack =>
    unfold Conc.narrow at h
    iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,arm,h⟩ := option_bind_some h
    obtain ⟨_,out,h⟩ := option_bind_some h
    cases h
    rw [erasedConcNarrow,arm]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [out]; rfl
end

/-- Select the subtree and install its expression. Spawn and allocation
always use the original evaluator since neither is an erasable test. -/
def selectConcArm (m : ConcMachine) (plan : DeadArmPlan) (c : SchedChoice)
    (z : ErasedConcMachine) (t : ThreadState) (ft : FuncTypes) (test : NarrowCond)
    (arms : List Expr) : Option (Nat × Conc.Change) := do
  let (i,s,u,ev) ← match plan.find? (site t.funcId (z.pc c.tid).path test) with
    | none => Conc.narrow m.prog ft c z.conc t test
    | some a => do pure (a.liveArm,← erasedConcNarrow m.prog ft z.conc t test a.liveArm)
  return (i,s,{u with expr := ← listGet arms i},ev)

def transitionErasedConc (m : ConcMachine) (plan : DeadArmPlan) (c : SchedChoice)
    (z : ErasedConcMachine) (t : ThreadState) (ft : FuncTypes) : Option ErasedConcMachine :=
  match t.expr with
  | .branch test arms => do
    let (i,ch) ← selectConcArm m plan c z t ft test arms
    return z.commit c.tid t.expr i ch
  | _ => (Conc.transition m.prog ft m.mmio m.ext m.limit z.conc t c).map
      (z.commit c.tid t.expr 0)

def EnabledThread (c : SchedChoice) (t : ThreadState) : Prop :=
  (t.completed.isSome || t.joined || t.tid != c.tid) = false

def ErasedConcMachine.stuck (z : ErasedConcMachine) : ErasedConcMachine :=
  {z with conc := {z.conc with status := .stuck}}

def stepErasedConc (m : ConcMachine) (plan : DeadArmPlan) (c : SchedChoice)
    (z : ErasedConcMachine) : ErasedConcMachine :=
  match z.conc.status with
  | .running =>
    match z.conc.threads.find? c.tid with
    | none => z.stuck
    | some t =>
      if t.completed.isSome || t.joined || t.tid != c.tid then z.stuck else
      match m.types.get t.funcId with
      | none => z.stuck
      | some ft => (transitionErasedConc m plan c z t ft).getD z.stuck
  | _ => z

/-- Replay one successful instruction without unfolding the scheduler. -/
theorem stepErasedConc_of_transition {m : ConcMachine} {plan : DeadArmPlan}
    {z z' : ErasedConcMachine} {c : SchedChoice}
    {t : ThreadState} {ft : FuncTypes}
    (running : z.conc.status = .running) (get : z.conc.threads.find? c.tid = some t)
    (live : EnabledThread c t) (ty : m.types.get t.funcId = some ft)
    (go : transitionErasedConc m plan c z t ft = some z') :
    stepErasedConc m plan c z = z' := by
  unfold EnabledThread at live
  unfold stepErasedConc
  rw [running,get]
  dsimp only
  rw [live,ty]
  dsimp only
  rw [go]; rfl

def runErasedConc (m : ConcMachine) (plan : DeadArmPlan) :
    List SchedChoice → ErasedConcMachine → ErasedConcMachine
  | [], z => z
  | c::cs, z => runErasedConc m plan cs (stepErasedConc m plan c z)

section
variable {m : ConcMachine} {z : ErasedConcMachine}

theorem transitionErasedConc_empty (m : ConcMachine) (c : SchedChoice)
    (z : ErasedConcMachine) (t : ThreadState) (ft : FuncTypes) :
    (transitionErasedConc m [] c z t ft).map ErasedConcMachine.conc =
      (Conc.transition m.prog ft m.mmio m.ext m.limit z.conc t c).map
        (fun (s,u,_) => {s with threads := s.threads.insert c.tid u}) := by
  unfold transitionErasedConc
  split
  · rename_i test arms pc
    rw [Conc.transition,pc]
    dsimp only [selectConcArm,List.find?]
    cases Conc.narrow m.prog ft c z.conc t test with
    | none => rfl
    | some pair =>
      obtain ⟨i,s,u,ev⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases listGet arms i <;> rfl
  · cases Conc.transition m.prog ft m.mmio m.ext m.limit z.conc t c <;> rfl

theorem stepErasedConc_empty (m : ConcMachine) (c : SchedChoice) (z : ErasedConcMachine) :
    (stepErasedConc m [] c z).conc = m.run [c] z.conc := by
  unfold stepErasedConc ConcMachine.run
  rw [runSteps]
  cases run : z.conc.status <;> try rfl
  rw [stepConc,run]
  cases z.conc.threads.find? c.tid with
  | none => rfl
  | some t =>
    dsimp only
    cases t.completed.isSome || t.joined || t.tid != c.tid <;> try rfl
    cases m.types.get t.funcId with
    | none => rfl
    | some ft =>
      dsimp only
      have eq := transitionErasedConc_empty m c z t ft
      cases h : transitionErasedConc m [] c z t ft <;>
        cases g : Conc.transition m.prog ft m.mmio m.ext m.limit z.conc t c <;>
        rw [h,g] at eq <;> first | rfl | contradiction | exact Option.some.inj eq

theorem ConcMachine.run_cons (m : ConcMachine) (c : SchedChoice) (cs : List SchedChoice)
    (s : ConcState) : m.run (c::cs) s = m.run cs (m.run [c] s) := by
  unfold ConcMachine.run
  rw [runSteps,runSteps]
  cases h : s.status <;> try (dsimp only; cases cs <;> first | rfl | rw [runSteps,h])
  cases stepConc m.prog m.types m.mmio m.ext m.limit s c with
  | ok => rfl
  | stuck => cases cs <;> rfl

theorem runErasedConc_empty (m : ConcMachine) (cs : List SchedChoice) (z : ErasedConcMachine) :
    (runErasedConc m [] cs z).conc = m.run cs z.conc := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih => rw [runErasedConc,ih,stepErasedConc_empty,← ConcMachine.run_cons]

abbrev ConcAssertion := ConcState → Prop

def ConcEntryCaps (m : ConcMachine) (s : ConcState) : Prop :=
  ∃ args code start caps,
    (initConcState m.prog args code start).map (fun r => {r with caps}) = some s

theorem ConcEntryCaps.of_initConcState {s : ConcState}
    (init : initConcState m.prog args code start = some s) (caps : IsaFeat → Bool := s.caps) :
    ConcEntryCaps m {s with caps} := by
  refine ⟨args,code,start,caps,?_⟩
  rw [init]; rfl

def ConcReached (m : ConcMachine) (pre : ConcAssertion) (z : ErasedConcMachine) : Prop :=
  ∃ s cs, pre s ∧ runErasedConc m [] cs (.ofConc s) = z

variable {plan : DeadArmPlan} {pre : ConcAssertion}

theorem ConcReached.step (reach : ConcReached m pre z) (c : SchedChoice) :
    ConcReached m pre (stepErasedConc m [] c z) := by
  obtain ⟨s,cs,ok,rfl⟩ := reach
  refine ⟨s,cs ++ [c],ok,?_⟩
  generalize ErasedConcMachine.ofConc s = x
  induction cs generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- The premise uses the original evaluator on a prefix of the empty
plan. It therefore cannot assume the result of the erasure it justifies. -/
def ConcLiveAt (m : ConcMachine) (pre : ConcAssertion) (a : DeadArmEntry) : Prop :=
  ∀ z, ConcReached m pre z → z.conc.status = .running →
    ∀ c t, z.conc.threads.find? c.tid = some t → EnabledThread c t →
    t.funcId = a.funcId → (z.pc c.tid).path = a.path →
    ∀ arms, t.expr = .branch a.cond arms →
    ∀ ft, m.types.get t.funcId = some ft →
      ∃ ch, Conc.narrow m.prog ft c z.conc t a.cond = some (a.liveArm,ch)

structure ConcDeadArmCert (m : ConcMachine) (plan : DeadArmPlan)
    (pre : ConcAssertion := ConcEntryCaps m) : Prop where
  verified : verifyProg m.prog = .ok ()
  built : collectProgTypes m.prog = some m.types
  valid : ∀ a ∈ plan, a.Valid m.prog
  live : ∀ a ∈ plan, ConcLiveAt m pre a

theorem selectConcArm_eq (cert : ConcDeadArmCert m plan pre) (reach : ConcReached m pre z)
    (run : z.conc.status = .running) {c : SchedChoice} {t : ThreadState}
    (get : z.conc.threads.find? c.tid = some t) (enabled : EnabledThread c t)
    (pc : t.expr = .branch test arms) (ty : m.types.get t.funcId = some ft) :
    selectConcArm m plan c z t ft test arms = selectConcArm m [] c z t ft test arms := by
  unfold selectConcArm
  cases h : plan.find? (site t.funcId (z.pc c.tid).path test) with
  | none => rfl
  | some a =>
    have mem := List.mem_of_find?_eq_some h
    have eq := List.find?_some h
    unfold site at eq
    obtain ⟨fid,path,rfl⟩ := of_decide_eq_true eq
    obtain ⟨ch,hit⟩ := cert.live a mem z reach run c t get enabled fid.symm path.symm arms pc ft ty
    dsimp only [List.find?]
    rw [erasedConcNarrow_sound (cert.valid a mem).1 hit,hit]
    rfl

theorem stepErasedConc_eq (cert : ConcDeadArmCert m plan pre) (reach : ConcReached m pre z)
    (c : SchedChoice) : stepErasedConc m plan c z = stepErasedConc m [] c z := by
  unfold stepErasedConc
  cases run : z.conc.status <;> try rfl
  cases get : z.conc.threads.find? c.tid with
  | none => rfl
  | some t =>
    dsimp only
    cases enabled : t.completed.isSome || t.joined || t.tid != c.tid <;> try rfl
    cases ty : m.types.get t.funcId with
    | none => rfl
    | some ft =>
      dsimp only
      unfold transitionErasedConc
      cases pc : t.expr <;> try rfl
      dsimp only
      rw [selectConcArm_eq cert reach run get enabled pc ty]

theorem runErasedConc_eq (cert : ConcDeadArmCert m plan pre) (reach : ConcReached m pre z)
    (cs : List SchedChoice) : runErasedConc m plan cs z = runErasedConc m [] cs z := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    rw [runErasedConc,runErasedConc,stepErasedConc_eq cert reach]
    exact ih (reach.step c)

/-- The same schedule preserves the entire state, including all views,
timestamp histories, feature masks, and thread completion flags. -/
theorem concDeadArmPlan_sound (cert : ConcDeadArmCert m plan pre) {s : ConcState}
    (init : pre s) (cs : List SchedChoice) :
    (runErasedConc m plan cs (.ofConc s)).conc = m.run cs s := by
  have reach : ConcReached m pre (.ofConc s) := ⟨s,[],init,rfl⟩
  rw [runErasedConc_eq cert reach,runErasedConc_empty]
  rfl

def ConcDeadArmBundle (p : Prog) (sites : List (Nat × List Nat × Nat)) : Prop :=
  p.hasExtern = false ∧
  ∃ (types : ProgTypes) (plan : DeadArmPlan),
    plan.map (fun a => (a.funcId,a.path,a.liveArm)) = sites ∧
    ∀ mmio limit,
      let m : ConcMachine := ⟨p,types,mmio,noConcExtern,limit⟩
      (∃ s, ConcEntryCaps m s) ∧ ConcDeadArmCert m plan (ConcEntryCaps m)

theorem ConcDeadArmBundle.verifyProg (bundle : ConcDeadArmBundle p sites) :
    LambekSpec.verifyProg p = .ok () := by
  obtain ⟨_,_,_,_,cert⟩ := bundle
  exact (cert zeroConcMmio 0).2.verified

theorem ConcDeadArmBundle.erased_sound (bundle : ConcDeadArmBundle p sites) :
    ∃ (types : ProgTypes) (plan : DeadArmPlan),
      collectProgTypes p = some types ∧
      plan.map (fun a => (a.funcId,a.path,a.liveArm)) = sites ∧
      ∀ mmio limit,
        let m : ConcMachine := ⟨p,types,mmio,noConcExtern,limit⟩
        ∀ s, ConcEntryCaps m s → ∀ cs : List SchedChoice,
          (runErasedConc m plan cs (.ofConc s)).conc = m.run cs s := by
  obtain ⟨_,types,plan,mapped,cert⟩ := bundle
  exact ⟨types,plan,(cert zeroConcMmio 0).2.built,mapped,
    fun mmio limit _ init => concDeadArmPlan_sound (cert mmio limit).2 init⟩
end

/-! Prefix reasoning. Clients prove preservation for one successful
transition. Missing threads, failed transitions, and stopped states cannot
expose any further running program counter. -/

structure ConcInvariant (m : ConcMachine) (pre inv : ConcAssertion) : Prop where
  initial : ∀ s, pre s → inv s
  preserve : ∀ s, inv s → s.status = .running →
    ∀ c t, s.threads.find? c.tid = some t → EnabledThread c t →
    ∀ ft, m.types.get t.funcId = some ft →
    ∀ y u ev, Conc.transition m.prog ft m.mmio m.ext m.limit s t c = some (y,u,ev) →
      y.status = .running → inv {y with threads := y.threads.insert c.tid u}

section
variable {m : ConcMachine} {pre inv : ConcAssertion}

theorem ConcInvariant.step (h : ConcInvariant m pre inv) {s : ConcState} (ok : inv s)
    (c : SchedChoice) (run : (m.run [c] s).status = .running) : inv (m.run [c] s) := by
  unfold ConcMachine.run at run ⊢
  rw [runSteps] at run ⊢
  cases hs : s.status <;> rw [hs] at run <;> try exact ok
  rw [stepConc,hs] at run ⊢
  cases get : s.threads.find? c.tid <;> rw [get] at run <;> try contradiction
  rename_i t
  dsimp only at run ⊢
  cases live : t.completed.isSome || t.joined || t.tid != c.tid <;> rw [live] at run <;>
    try contradiction
  cases ty : m.types.get t.funcId <;> rw [ty] at run <;> try contradiction
  rename_i ft
  dsimp only at run ⊢
  cases go : Conc.transition m.prog ft m.mmio m.ext m.limit s t c <;> rw [go] at run <;>
    try contradiction
  rename_i ch
  obtain ⟨y,u,ev⟩ := ch
  exact h.preserve s ok hs c t get live ft ty y u ev go run

theorem concInvariant_sound (h : ConcInvariant m pre inv) {s : ConcState} (init : pre s)
    (cs : List SchedChoice) (run : (m.run cs s).status = .running) : inv (m.run cs s) := by
  have ok := h.initial s init
  clear init
  induction cs generalizing s with
  | nil => exact ok
  | cons c cs ih =>
    rw [ConcMachine.run_cons] at run ⊢
    refine ih run (h.step ok c ?_)
    generalize m.run [c] s = y at run ⊢
    cases cs with
    | nil => exact run
    | cons =>
      unfold ConcMachine.run at run
      rw [runSteps] at run
      cases st : y.status <;> rw [st] at run <;> first | rfl | exact st.symm.trans run

theorem ConcInvariant.reached (h : ConcInvariant m pre inv) {z : ErasedConcMachine}
    (reach : ConcReached m pre z) (run : z.conc.status = .running) : inv z.conc := by
  obtain ⟨s,cs,ok,rfl⟩ := reach
  rw [runErasedConc_empty] at run ⊢
  exact concInvariant_sound h ok cs run

/-- A local guard lemma can ignore the ghost path when it holds at
every occurrence of this test in the function. -/
theorem ConcInvariant.liveAt (h : ConcInvariant m pre inv) {a : DeadArmEntry}
    (hit : ∀ s, inv s → ∀ c t, s.threads.find? c.tid = some t → EnabledThread c t →
      t.funcId = a.funcId → ∀ arms, t.expr = .branch a.cond arms →
      ∀ ft, m.types.get t.funcId = some ft →
        ∃ ch, Conc.narrow m.prog ft c s t a.cond = some (a.liveArm,ch)) :
    ConcLiveAt m pre a := by
  intro z reach run c t get live fid _ arms pc ft ty
  exact hit _ (h.reached reach run) c t get live fid arms pc ft ty
end

abbrev ThreadAssertion := ViewHeap → ThreadState → Prop

def AllThreads (P : ThreadAssertion) (s : ConcState) : Prop :=
  ∀ k t, s.threads.find? k = some t → P s.heap t

/-- Exclude the old local state of the scheduled thread. Its own writes
may invalidate its old assertion before the new registers are installed. -/
def OtherThreads (P : ThreadAssertion) (k : Nat) (s : ConcState) : Prop :=
  ∀ j, j ≠ k → ∀ t, s.threads.find? j = some t → P s.heap t

section
variable {P : ThreadAssertion} {s : ConcState} {u : ThreadState} {k : Nat}

theorem AllThreads.others (all : AllThreads P s) (k : Nat) : OtherThreads P k s :=
  fun j _ => all j

theorem OtherThreads.commit (frame : OtherThreads P k s) (ok : P s.heap u) :
    AllThreads P {s with threads := s.threads.insert k u} := by
  intro j t get
  change (s.threads.insert k u).find? j = some t at get
  by_cases eq : j = k
  · rw [eq,SortedMap.find?_insert_same] at get
    cases get
    exact ok
  · rw [SortedMap.find?_insert_ne _ _ eq] at get
    exact frame j eq t get

theorem AllThreads.insert (all : AllThreads P s) (k : Nat) (ok : P s.heap u) :
    AllThreads P {s with threads := s.threads.insert k u} :=
  (all.others k).commit ok

theorem AllThreads.singleton (ok : P s.heap u) (k : Nat) :
    AllThreads P {s with threads := SortedMap.empty.insert k u} := by
  apply AllThreads.insert (s := {s with threads := .empty}) _ _ ok
  intro _ _ get
  contradiction

/-- Separate the scheduled thread's postcondition from the frame, which
includes a newly spawned child or a joined worker when applicable. -/
theorem ConcInvariant.ofThreads {m : ConcMachine} {pre : ConcAssertion}
    (init : ∀ s, pre s → AllThreads P s)
    (next : ∀ s, AllThreads P s → s.status = .running →
      ∀ c t, s.threads.find? c.tid = some t → EnabledThread c t → P s.heap t →
      ∀ ft, m.types.get t.funcId = some ft →
      ∀ y u ev, Conc.transition m.prog ft m.mmio m.ext m.limit s t c = some (y,u,ev) →
        y.status = .running → OtherThreads P c.tid y ∧ P y.heap u) :
    ConcInvariant m pre (AllThreads P) := by
  refine ⟨init,?_⟩
  intro s all run c t get live ft ty y u ev go running
  obtain ⟨frame,localOk⟩ := next s all run c t get live (all _ _ get) ft ty y u ev go running
  exact frame.commit localOk
end

/-- A byte observation at the effective view, including dependencies
carried by the pointer register. -/
def ThreadReads (r : VReg) (l off : Nat) (bs : List UInt8) : ThreadAssertion :=
  fun h t => h.readBytesAtView (t.effView r) l off bs.length = some bs

section
variable {h g : ViewHeap} {t u : ThreadState} {bs data : List UInt8} {r : VReg} {l off : Nat}

theorem ThreadReads.disjoint (read : ThreadReads r l off bs h t)
    (write : h.writeOrdinary tid k j data pos = some (g,msg))
    (apart : l ≠ k ∨ off+bs.length ≤ j ∨ j+data.length ≤ off) :
    ThreadReads r l off bs g t := by
  unfold ThreadReads
  rw [ViewHeap.writeOrdinary_frame_disjoint write _ apart]
  exact read

theorem ThreadReads.advance (read : ThreadReads r l off bs h t) (ok : h.Consistent width)
    (caught : ∀ i, off ≤ i → i < off+bs.length → h.maxTs l i ≤ (t.effView r).get (l,i))
    (le : (t.effView r).le (u.effView r)) : ThreadReads r l off bs h u := by
  unfold ThreadReads
  rw [ViewHeap.readBytesAtView_mono_of_caughtUp ok caught le]
  exact read

/-- Across a heap-only change, prove stability only for resident peers.
Their lookup and distinct id can supply disjointness of owned slices. -/
theorem AllThreads.frame {P : ThreadAssertion} {s : ConcState} (all : AllThreads P s)
    (k : Nat) (keep : ∀ j, j ≠ k → ∀ t, s.threads.find? j = some t → P s.heap t → P g t) :
    OtherThreads P k {s with heap := g} :=
  fun j ne t get => keep j ne t get (all j t get)
end

namespace MultiReplay

/-- The synchronized collectors agree for all programs, including those
with thread and atomic operations. No Solo hypothesis is needed. -/
theorem collectConc {p : Prog} {raw : RawProgTypes} (built : RawProgTypes.build p = some raw) :
    ∃ types, collectProgTypes p = some types ∧ TypesAgree types raw := by
  obtain ⟨types,ok⟩ := (collectRawProgTypes_iff p).mpr ⟨raw,built⟩
  exact ⟨types,ok,collectRawProgTypes_agree ok built⟩

theorem concLookup {types : ProgTypes} {raw : RawProgTypes} (agree : TypesAgree types raw)
    {ft : RawFuncTypes} (slot : raw.get fid = some ft) :
    types.get fid = some ⟨ft.vs,ft.cs⟩ := by
  rw [agree] at slot
  cases get : types.get fid <;> rw [get] at slot <;> try contradiction
  cases slot
  rfl

end MultiReplay
end LambekProof
