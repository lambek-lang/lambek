import LambekProof.Lifter
import LambekProof.Examples

/-! A lowering certificate identifies an occurrence, even if several
branches have identical syntax. Paths, plan lookup and the shadow stack
are compile-time information. Only the data movement in erasedNarrow and
the selected subtree are prescribed for instruction selection. -/

namespace LambekProof
open LambekSpec RawMachine

/-- Child numbers from the function root. A unary continuation has child
zero, a join has body zero and continuation one, and arms are zero-based. -/
abbrev BranchPath := List Nat

def subtree : BranchPath → Expr → Option Expr
  | [], e => some e
  | i::path, e => do
    let child ← match e, i with
      | .step _ k, 0 | .call _ _ _ _ _ _ _ k, 0 | .threadJoin _ _ _ _ _ k, 0
      | .jp _ _ _ _ k _, 0 | .jp _ _ _ _ _ k, 1 | .loop _ _ _ _ _ _ k, 0 => some k
      | .branch _ arms, j => listGet arms j
      | _, _ => none
    subtree path child

structure DeadArmEntry where
  funcId : FuncId
  path : BranchPath
  cond : NarrowCond
  liveArm : Nat

abbrev DeadArmPlan := List DeadArmEntry

/-- Only these shapes have a straight-line lowering. -/
inductive Erasable : NarrowCond → Nat → Prop
  | nz : Erasable (.brNz r d) 0
  | lt : Erasable (.brLt r n d) 0
  | le : Erasable (.brLe r n d) 0
  | chunk : Erasable (.brTakeBytes r k mid one tail) 0
  | aligned : Erasable (.brAligned r a d) 0
  | divLen : Erasable (.brDivLen n stride d) 0
  | switch : Erasable (.brSwitch r n) i
  | empty : Erasable (.brUnconsLen n mid eq one tail) 0
  | uncons : Erasable (.brUnconsLen n mid eq one tail) 1
  | poolCastPod : Erasable (.brPoolCastPod ty r len d n) 0
  | openPack : Erasable (.brOpenPack pid pools pv tag slots cap specs) i
  | matchArm : Erasable (.brMatch tid r one cap specs) i
  | adj : Erasable (.brAdj a n b d) 0
  | hasFeat : Erasable (.brHasFeat f cap) 0
  | noFeat : Erasable (.brHasFeat f cap) 1
  | ltIdx : Erasable (.brLtIdx a b n l h pre one post rem) 0
  | eqIdx : Erasable (.brLtIdx a b n l h pre one post rem) 1
  | gtIdx : Erasable (.brLtIdx a b n l h pre one post rem) 2

def DeadArmEntry.Valid (p : Prog) (a : DeadArmEntry) :=
  Erasable a.cond a.liveArm ∧ ∃ f arms e,
    p.lookupFunc? a.funcId = some f ∧ subtree a.path f.body = some (.branch a.cond arms) ∧
    listGet arms a.liveArm = some e

/-- The strict arms fix the order of the source registers. Read both
indices from the input state before binding the split and remainder. -/
private def orderedSplit (s : RawState) (lo hi n pre one post rem : VReg) : Option RawState := do
  let a := (← word s lo).toNat
  let b := (← word s hi).toNat
  let y ← splitIndex s a (← word s n).toNat pre one post
  return put y rem (num (b-a-1))

/-- Only the selected arm's data movement remains. Schema lookups are
static. A cell match changes only capabilities, while a pool match forms
field addresses without reading the heap. Zero-slot witnesses remain
explicit in the raw register environment. -/
def erasedNarrow (p : Prog) (t : RawFuncTypes) (s : RawState) : NarrowCond → Nat → Option RawState
  | .brNz r d, 0 => do
    match ← t.valTy r with
    | .bits (.int _) => return put s d (.word (← word s r))
    | .len .. => return put s d .zeroSlot
    | _ => none
  | .brLt r _ d, 0 | .brLe r _ d, 0 => do return put s d (.word (← word s r))
  | .brTakeBytes r k _ one tail, 0 => do
    return put (put s one .zeroSlot) tail (num ((← word s r).toNat - k))
  | .brAligned _ _ d, 0 => some (put s d .zeroSlot)
  | .brDivLen r stride d, 0 => do return put s d (num ((← word s r).toNat / stride))
  | .brSwitch .., _ => some s
  | .brUnconsLen _ _ eq _ _, 0 => some (put s eq .zeroSlot)
  | .brUnconsLen n _ _ one tail, 1 => do
    return put (put s one .zeroSlot) tail (num ((← word s n).toNat - 1))
  | .brPoolCastPod ty r len d n, 0 => do
    let stride ← ty.byteSize? p.wordWidth p.schema
    let bytes := (← word s len).toNat
    RawMachine.bind s [d,n] [← s.regs.find? r,num (bytes / stride)]
  | .brOpenPack _ _ _ _ slots _ specs, i => do
    let spec ← listGet specs i
    unpack s slots spec.valDsts spec.zeroWitDsts
  | .brMatch _ _ _ _ (.cell _), _ => some s
  | .brMatch tid r _ _ (.pool arms), i => do
    let cl ← p.schema.lookup? tid
    let arm ← listGet cl.arms i
    let ds ← listGet arms i
    let (l,off) ← ptr s r
    return (ds.zip arm.fields).foldl (fun y ((d,one),f) => field y l off f d one) s
  | .brAdj _ _ _ d, 0 => some (put s d .zeroSlot)
  | .brHasFeat .., 0 | .brHasFeat .., 1 => some s
  | .brLtIdx a b n _ _ pre one post rem, 0 => orderedSplit s a b n pre one post rem
  | .brLtIdx a _ n _ _ pre one post _, 1 => do
    splitIndex s (← word s a).toNat (← word s n).toNat pre one post
  | .brLtIdx a b n _ _ pre one post rem, 2 => orderedSplit s b a n pre one post rem
  | _, _ => none

private theorem binary_live {s y : RawState} {ok : Bool}
    (h : binary s ok d v = some (0,y)) : put s d v = y := by
  cases ok <;> cases h
  rfl

private theorem erasedMatch_sound {p : Prog} {t : RawFuncTypes} {s y : RawState}
    (h : matchArm p t s tid r specs = some (i,y)) :
    erasedNarrow p t s (.brMatch tid r one cap specs) i = some y := by
  unfold matchArm at h
  obtain ⟨v,_,h⟩ := option_bind_some h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨cl,layout,h⟩ := option_bind_some h
  obtain ⟨⟨l,off⟩,base,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨arm,entry,h⟩ := option_bind_some h
  split at h <;> try contradiction
  · obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rfl
  · obtain ⟨ds,dests,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rw [erasedNarrow,layout]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [entry,dests,base]
    rfl

private theorem erasedIdx_sound {p : Prog} {t : RawFuncTypes} {s y : RawState} {c : RawChoice}
    (h : narrow p t c s (.brLtIdx a b n l u pre one post rem) = some (i,y)) :
    erasedNarrow p t s (.brLtIdx a b n l u pre one post rem) i = some y := by
  rw [narrow] at h
  obtain ⟨x,left,h⟩ := option_bind_some h
  obtain ⟨z,right,h⟩ := option_bind_some h
  obtain ⟨_,len,h⟩ := option_bind_some h
  obtain ⟨_,cut,h⟩ := option_bind_some h
  split at h
  · rename_i eq
    cases h
    rw [Nat.min_eq_left (Nat.le_of_eq (Nat.beq_eq.mp eq))] at cut
    rw [erasedNarrow,left,len]
    exact cut
  split at h
  · rename_i lt
    have le := Nat.le_of_lt lt
    rw [Nat.min_eq_left le] at cut
    rw [Nat.min_eq_left le,Nat.max_eq_right le] at h
    cases h
    rw [erasedNarrow,orderedSplit,left,right,len]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [cut]; rfl
  · rename_i ge
    have le := Nat.le_of_not_lt ge
    rw [Nat.min_eq_right le] at cut
    rw [Nat.min_eq_right le,Nat.max_eq_left le] at h
    cases h
    rw [erasedNarrow,orderedSplit,left,right,len]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [cut]; rfl

/-- Certificates only need to establish the arm number. Register and
heap agreement follow uniformly, including the zero-slot refinements. -/
theorem erasedNarrow_sound {p : Prog} {t : RawFuncTypes} {s y : RawState} {c : RawChoice}
    (shape : Erasable test i) (h : narrow p t c s test = some (i,y)) :
    erasedNarrow p t s test i = some y := by
  cases shape with
  | nz =>
    rw [narrow] at h
    obtain ⟨w,read,h⟩ := option_bind_some h
    obtain ⟨v,ty,h⟩ := option_bind_some h
    rw [erasedNarrow,ty]
    cases v <;> try contradiction
    case bits b =>
      cases b <;> try contradiction
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [read,← binary_live h]; rfl
    case len => rw [← binary_live h]; rfl
  | lt | le =>
    rw [narrow] at h
    obtain ⟨w,read,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    rw [erasedNarrow,read,← binary_live h]; rfl
  | aligned =>
    rw [narrow] at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    rw [← binary_live h]; rfl
  | divLen =>
    rw [narrow] at h
    obtain ⟨_,read,h⟩ := option_bind_some h
    rw [erasedNarrow,read,← binary_live h]; rfl
  | chunk =>
    rw [narrow] at h
    obtain ⟨_,read,h⟩ := option_bind_some h
    rw [erasedNarrow,read]
    dsimp only at h
    split at h <;> cases h
    rfl
  | switch =>
    rw [narrow] at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rfl
  | empty | uncons =>
    rw [narrow] at h
    obtain ⟨_,read,h⟩ := option_bind_some h
    dsimp only at h
    split at h <;> cases h
    first | rfl | (rw [erasedNarrow,read]; rfl)
  | poolCastPod =>
    rw [narrow] at h
    obtain ⟨_,stride,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,len,h⟩ := option_bind_some h
    rw [erasedNarrow,stride,len]
    dsimp only at h
    split at h
    · obtain ⟨_,src,h⟩ := option_bind_some h
      split at h <;> cases h
      rw [src]; rfl
    · obtain ⟨_,_,h⟩ := option_bind_some h
      split at h
      · cases h
      obtain ⟨_,src,h⟩ := option_bind_some h
      cases h
      rw [src]; rfl
  | openPack =>
    rw [narrow] at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,arm,h⟩ := option_bind_some h
    obtain ⟨_,out,h⟩ := option_bind_some h
    cases h
    rw [erasedNarrow,arm]
    exact out
  | matchArm => exact erasedMatch_sound h
  | adj =>
    rw [narrow] at h
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    rw [← binary_live h]; rfl
  | hasFeat | noFeat =>
    rw [narrow] at h
    have eq : s = y := congrArg Prod.snd (Option.some.inj h)
    rw [← eq]; rfl
  | ltIdx | eqIdx | gtIdx => exact erasedIdx_sound h

structure Cursor where
  path : BranchPath := []
  loop : Option BranchPath := none
  joins : SortedMap JoinId (BranchPath × Option BranchPath) := .empty

structure ErasedMachine where
  raw : RawState
  pc : Cursor := {}
  callers : List Cursor := []

def Cursor.child (p : Cursor) (i : Nat) : Cursor := {p with path := p.path ++ [i]}

/-- The cursor shadows exactly the lexical targets saved by jp, loop,
call and resume. A tail transfer keeps the caller's return address. -/
def follow (z : ErasedMachine) (y : RawState) : ErasedMachine :=
  let p := z.pc
  let k := p.child 0
  let same := {z with raw := y}
  match z.raw.expr with
  | .step .. | .call (.extern _) .. => {same with pc := k}
  | .call .. => ⟨y,{},k::z.callers⟩
  | .tailCall .. => ⟨y,{},z.callers⟩
  | .ret .. =>
    match z.callers with
    | [] => same
    | pc::rest => ⟨y,pc,rest⟩
  | .jp j .. =>
    {same with pc := {p.child 1 with joins := p.joins.insert j (k.path,p.loop)}}
  | .jmp j .. =>
    match p.joins.find? j with
    | none => same
    | some (path,loop) => {same with pc := {p with path,loop}}
  | .loop .. => {same with pc := {k with loop := some k.path}}
  | .contLoop .. => {same with pc := {p with path := p.loop.getD p.path}}
  | _ => same

theorem follow_raw (z : ErasedMachine) (y : RawState) : (follow z y).raw = y := by
  dsimp only [follow]
  split <;> first | rfl | split <;> rfl

def site (fid : FuncId) (path : BranchPath) (test : NarrowCond) (a : DeadArmEntry) : Bool :=
  decide (a.funcId = fid ∧ a.path = path ∧ a.cond = test)

def selectArm (m : Machine) (plan : DeadArmPlan) (c : RawChoice) (z : ErasedMachine)
    (t : RawFuncTypes) (test : NarrowCond) : Option (Nat × RawState) :=
  match plan.find? (site z.raw.funcId z.pc.path test) with
  | none => narrow m.prog t c z.raw test
  | some a => do return (a.liveArm,← erasedNarrow m.prog t z.raw test a.liveArm)

def transitionErased (m : Machine) (plan : DeadArmPlan) (c : RawChoice)
    (z : ErasedMachine) : Option ErasedMachine :=
  match z.raw.expr with
  | .branch test arms => do
    let t ← m.types.get z.raw.funcId
    let (i,y) ← selectArm m plan c z t test
    let next ← listGet arms i
    return ⟨{y with expr := next},z.pc.child i,z.callers⟩
  | _ => (transition m.prog m.types m.mmio m.ext m.limit c z.raw).map (follow z)

def stepErased (m : Machine) (plan : DeadArmPlan) (c : RawChoice)
    (z : ErasedMachine) : ErasedMachine :=
  match z.raw.status with
  | .running => (transitionErased m plan c z).getD {z with raw := {z.raw with status := .stuck}}
  | _ => z

def runErased (m : Machine) (plan : DeadArmPlan) : Fuel → ErasedMachine → ErasedMachine
  | [], z => z
  | c::cs, z => runErased m plan cs (stepErased m plan c z)

section
variable {m : Machine} {z : ErasedMachine} {plan : DeadArmPlan} {pre : Assertion}

/-- Forgetting the cursor gives the ordinary raw execution, including
malformed inputs and stuttering past the end of the schedule. -/
theorem transition_empty (m : Machine) (c : RawChoice) (z : ErasedMachine) :
    (transitionErased m [] c z).map ErasedMachine.raw =
      transition m.prog m.types m.mmio m.ext m.limit c z.raw := by
  unfold transitionErased
  split
  · rename_i test arms pc
    rw [transition,pc]
    cases m.types.get z.raw.funcId with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,selectArm,List.find?]
      cases narrow m.prog t c z.raw test with
      | none => rfl
      | some pair =>
        obtain ⟨i,y⟩ := pair
        dsimp only [Option.bind_some]
        cases listGet arms i <;> rfl
  · cases transition m.prog m.types m.mmio m.ext m.limit c z.raw with
    | none => rfl
    | some y => exact congrArg some (follow_raw z y)

theorem step_empty (m : Machine) (c : RawChoice) (z : ErasedMachine) :
    (stepErased m [] c z).raw = m.run [c] z.raw := by
  unfold stepErased Machine.run
  rw [runRaw]
  cases run : z.raw.status <;> try rfl
  rw [stepRaw,run,← transition_empty]
  cases transitionErased m [] c z <;> rfl

theorem run_empty (m : Machine) (cs : Fuel) (z : ErasedMachine) :
    (runErased m [] cs z).raw = m.run cs z.raw := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    rw [runErased,ih,step_empty]
    exact (run_append (m := m) (cs := [c]) (ds := cs)).symm

def Entry (m : Machine) (s : RawState) : Prop :=
  ∃ args code start, initRawState m.prog args code start = some s

/-- Entry over all runtime ISA-feature bitmasks, including those enabling
arm zero of a `brHasFeat` test. -/
def EntryCaps (m : Machine) (s : RawState) : Prop :=
  ∃ args code start caps,
    (initRawState m.prog args code start).map (fun r => { r with caps }) = some s

theorem EntryCaps.of_initRawState {s : RawState}
    (init : initRawState m.prog args code start = some s) (caps : IsaFeat → Bool := s.caps) :
    EntryCaps m {s with caps} := by
  refine ⟨args,code,start,caps,?_⟩
  rw [init]
  rfl

/-- Reachability uses the unoptimized semantics with a ghost program counter.
The optional assertion restricts entry to the contract of an open function. -/
def Reached (m : Machine) (pre : Assertion) (z : ErasedMachine) : Prop :=
  ∃ s cs, pre s ∧ runErased m [] cs {raw := s} = z

theorem Reached.step (reach : Reached m pre z) (c : RawChoice) :
    Reached m pre (stepErased m [] c z) := by
  obtain ⟨s,cs,ok,rfl⟩ := reach
  refine ⟨s,cs ++ [c],ok,?_⟩
  generalize ({raw := s} : ErasedMachine) = x
  induction cs generalizing x with
  | nil => rfl
  | cons a cs ih => exact ih _

def LiveAt (m : Machine) (pre : Assertion) (a : DeadArmEntry) : Prop :=
  ∀ z, Reached m pre z → z.raw.status = .running →
    z.raw.funcId = a.funcId → z.pc.path = a.path →
    ∀ arms, z.raw.expr = .branch a.cond arms →
    ∀ t, m.types.get a.funcId = some t → ∀ c,
      ∃ y, narrow m.prog t c z.raw a.cond = some (a.liveArm,y)

structure DeadArmCert (m : Machine) (plan : DeadArmPlan) (pre : Assertion := Entry m) : Prop where
  verified : verifyProg m.prog = .ok ()
  built : RawProgTypes.build m.prog = some m.types
  valid : ∀ a ∈ plan, a.Valid m.prog
  live : ∀ a ∈ plan, LiveAt m pre a

/-- Closed Solo certificate for either word width. The same plan must cover
every MMIO oracle, stack limit and runtime ISA-feature bitmask. -/
def ClosedDeadArmBundle (p : Prog) (sites : List (Nat × List Nat × Nat)) : Prop :=
  Solo.Program p ∧ p.hasExtern = false ∧
  ∃ (types : RawProgTypes) (plan : DeadArmPlan),
    plan.map (fun a => (a.funcId, a.path, a.liveArm)) = sites ∧
    ∀ mmio limit,
      let m : Machine := ⟨p, types, mmio, noRawExtern, limit⟩
      (∃ s, EntryCaps m s) ∧ DeadArmCert m plan (EntryCaps m)

theorem ClosedDeadArmBundle.verifyProg (bundle : ClosedDeadArmBundle p sites) :
    LambekSpec.verifyProg p = .ok () := by
  obtain ⟨_,_,_,_,_,cert⟩ := bundle
  exact (cert zeroMmio 0).2.verified

theorem selectArm_eq (cert : DeadArmCert m plan pre) (reach : Reached m pre z)
    (run : z.raw.status = .running) (pc : z.raw.expr = .branch test arms)
    (ty : m.types.get z.raw.funcId = some t) (c : RawChoice) :
    selectArm m plan c z t test = narrow m.prog t c z.raw test := by
  unfold selectArm
  cases h : plan.find? (site z.raw.funcId z.pc.path test) with
  | none => rfl
  | some a =>
    have mem := List.mem_of_find?_eq_some h
    have eq := List.find?_some h
    unfold site at eq
    obtain ⟨fid,path,rfl⟩ := of_decide_eq_true eq
    obtain ⟨y,hit⟩ := cert.live a mem z reach run fid.symm path.symm arms pc t
      (by rw [fid]; exact ty) c
    dsimp only
    rw [erasedNarrow_sound (cert.valid a mem).1 hit,hit]
    rfl

theorem stepErased_eq (cert : DeadArmCert m plan pre) (reach : Reached m pre z)
    (c : RawChoice) : stepErased m plan c z = stepErased m [] c z := by
  unfold stepErased
  cases run : z.raw.status <;> try rfl
  suffices transitionErased m plan c z = transitionErased m [] c z by rw [this]
  unfold transitionErased
  cases pc : z.raw.expr <;> try rfl
  cases ty : m.types.get z.raw.funcId with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [selectArm_eq cert reach run pc ty c]
    rfl

theorem runErased_eq (cert : DeadArmCert m plan pre) (reach : Reached m pre z) (cs : Fuel) :
    runErased m plan cs z = runErased m [] cs z := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih =>
    rw [runErased,runErased,stepErased_eq cert reach]
    exact ih (reach.step c)

/-- Strong prefix simulation. No termination or determinacy hypothesis
about allocation is needed. The very same choices work in both directions. -/
theorem deadArmPlan_sound (cert : DeadArmCert m plan pre) {s : RawState} (init : pre s)
    (cs : Fuel) : (runErased m plan cs {raw := s}).raw = m.run cs s := by
  have reach : Reached m pre {raw := s} := ⟨s,[],init,rfl⟩
  rw [runErased_eq cert reach,run_empty]

/-- The certified sites admit one verified type table and one erasure plan
that preserve every execution prefix from every permitted entry. -/
theorem ClosedDeadArmBundle.erased_sound (bundle : ClosedDeadArmBundle p sites) :
    ∃ (types : RawProgTypes) (plan : DeadArmPlan),
      RawProgTypes.build p = some types ∧
      plan.map (fun a => (a.funcId, a.path, a.liveArm)) = sites ∧
      ∀ mmio limit,
        let m : Machine := ⟨p, types, mmio, noRawExtern, limit⟩
        ∀ s, EntryCaps m s → ∀ cs : Fuel, (runErased m plan cs {raw := s}).raw = m.run cs s := by
  obtain ⟨_,_,types,plan,mapped,cert⟩ := bundle
  exact ⟨types,plan,(cert zeroMmio 0).2.built,mapped,
    fun mmio limit _ init => deadArmPlan_sound (cert mmio limit).2 init⟩

theorem DeadArmCert.observations (cert : DeadArmCert m plan pre) {s : RawState} (init : pre s)
    (cs : Fuel) :
    let y := (runErased m plan cs {raw := s}).raw
    y.outcome? = (m.run cs s).outcome? ∧ y.heap = (m.run cs s).heap := by
  dsimp only
  rw [deadArmPlan_sound cert init]
  exact ⟨rfl,rfl⟩
/-! A reusable introduction rule for a single guarded straight-line
function. Once control has entered its success arm, a running prefix can
never again be at a branch. No bound on the caller's schedule is assumed. -/

def Away (s : RawState) : Prop :=
  s.status = .running → ∀ test arms, s.expr ≠ .branch test arms

def Straight (m : Machine) (e : Expr) : Prop :=
  ∀ s : RawState, s.expr = e → s.callStack = [] → ∀ cs, WP m cs s Away

theorem Straight.ret : Straight m (.ret rs caps wit) := by
  intro s pc empty cs
  cases cs with
  | nil => exact fun _ _ _ h => by change s.expr = _ at h; rw [pc] at h; contradiction
  | cons c cs =>
    unfold WP Machine.run
    rw [runRaw]
    cases run : s.status <;> try (intro h; change s.status = .running at h; rw [run] at h; contradiction)
    rw [stepRaw,run]
    cases go : transition m.prog m.types m.mmio m.ext m.limit c s with
    | none => intro h; contradiction
    | some y =>
      rw [transition,pc] at go
      obtain ⟨_,_,go⟩ := option_bind_some go
      obtain ⟨_,_,go⟩ := option_bind_some go
      rw [resume,empty] at go
      obtain ⟨_,_,go⟩ := option_bind_some go
      cases go
      cases cs <;> intro h <;> contradiction

def KeepsStack (i : Instr) : Prop :=
  ∀ {m t c s y}, liftInstr m t c s i = some y → y.callStack = s.callStack

theorem Straight.step (keep : KeepsStack i) (rest : Straight m e) : Straight m (.step i e) := by
  intro s pc empty cs
  cases cs with
  | nil => exact fun _ _ _ h => by change s.expr = _ at h; rw [pc] at h; contradiction
  | cons c cs =>
    unfold WP Machine.run
    rw [runRaw]
    cases run : s.status <;> try (intro h; change s.status = .running at h; rw [run] at h; contradiction)
    rw [stepRaw,run]
    cases go : transition m.prog m.types m.mmio m.ext m.limit c s with
    | none => intro h; contradiction
    | some y =>
      rw [transition,pc] at go
      obtain ⟨t,_,go⟩ := option_bind_some go
      have eq : (do
          let u ← liftInstr m t c s i
          pure {u with expr := e}) = some y := by cases i <;> exact go
      obtain ⟨u,ev,eq⟩ := option_bind_some eq
      cases eq
      exact rest {u with expr := e} rfl ((keep ev).trans empty) cs

theorem KeepsStack.pureOp : KeepsStack (.pure op args d) := by
  intro m t c s y h
  rw [liftInstr] at h
  cases ev : evalPure m.prog.wordWidth t s op args <;> rw [ev] at h <;> cases h
  rfl

theorem KeepsStack.ghostOp : KeepsStack (.ghost op) := by
  intro m t c s y h
  have eq := congrArg RawState.callStack (Eval.ghostFrame (show ghost s op = some y from h))
  exact eq

theorem KeepsStack.load : KeepsStack (.mem (.load r one cap pools feat ds pk)) := by
  intro m t c s y h
  have eq := congrArg RawState.callStack (Eval.readFrame (show access m.prog.wordWidth t s r ds false = some y from h))
  exact eq

theorem KeepsStack.oneLen : KeepsStack (.mem (.oneLen d r)) := by
  intro m t c s y h
  cases h
  rfl

theorem KeepsStack.splitIdx : KeepsStack (.mem (.splitIdxPos a b d i j r n)) := by
  intro m t c s y h
  rw [liftInstr,memory] at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  rfl

theorem KeepsStack.ptrSplit : KeepsStack (.mem (.ptrSplit u v stride r n k)) := by
  intro m t c s y h
  rw [liftInstr,memory] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  rfl

theorem KeepsStack.lenJoin : KeepsStack (.mem (.lenJoin d i j)) := by
  intro m t c s y h
  rw [liftInstr,memory] at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  rfl

def guarded (test : NarrowCond) (body : Expr) := Expr.branch test [body,.ret [0] [] {}]

def Requires (test : NarrowCond) (body : Expr) (P : Assertion) (s : RawState) :=
  s.funcId = 0 ∧ s.expr = guarded test body ∧ s.callStack = [] ∧ P s

def rootSite (test : NarrowCond) : DeadArmEntry := ⟨0,[],test,0⟩

theorem root_live {P : Assertion} (ty : m.types.get 0 = some t)
    (tail : Straight m body)
    (hit : ∀ s, P s → ∀ c, ∃ y, narrow m.prog t c s test = some (0,y) ∧ y.callStack = s.callStack) :
    LiveAt m (Requires test body P) (rootSite test) := by
  intro z reach run _ _ arms pc u types c
  obtain ⟨s,cs,⟨fid,entry,empty,ok⟩,rfl⟩ := reach
  rw [run_empty] at run pc ⊢
  cases cs with
  | nil =>
    have eq := Option.some.inj (ty.symm.trans types)
    subst u
    obtain ⟨y,h,_⟩ := hit s ok c
    exact ⟨y,h⟩
  | cons a cs =>
    change (m.run (a::cs) s).status = .running at run
    cases status : s.status <;> try (unfold Machine.run at run; rw [runRaw,status] at run; change s.status = .running at run; rw [status] at run; contradiction)
    obtain ⟨y,h,frame⟩ := hit s ok a
    have away : WP m (a::cs) s Away :=
      WP.branch status (by rw [fid]; exact ty) entry h rfl
        (tail {y with expr := body} rfl (frame.trans empty) cs)
    exact False.elim (away run _ _ pc)

end

namespace Erasure
open Examples Examples.Replay

def machine (p : Prog) (t : RawFuncTypes) : Machine :=
  ⟨p,table t,zeroMmio,noRawExtern,0⟩

open Verify in
/-- Replay a singleton in its universal scope. Both traversals start from
the same argument context, including the implicit stack capability. -/
theorem replaySingleton {f : Func} {ss : List StaticDecl} {data : Verify.Table StaticDecl}
    {s : NomScope} {a x y z : Ctx} {u : RawFuncTypes}
    (idx : index (singleton f ss) = some (envOf f ss data))
    (id : f.id = 0) (sigOk : validSig (envOf f ss data) (signature f) = true)
    (scope : f.quant.scope? = some s) (packs : s.noms.pack = [])
    (args : bindPorts (envOf f ss data) {names := s.addNom .stack 0}
      f.paramVals f.paramCaps {} = some a)
    (caps : a.bindC a.cs.size top = some x)
    (h : Checked (envOf f ss data) f x {} f.body y z u)
    (counts : (y.vs.size == f.numVals && y.cs.size == f.numCaps && y.nextPack == f.numPacks) = true)
    (sizes : (u.vs.size == f.numVals && u.cs.size == f.numCaps && z.nextPack == f.numPacks) = true)
    (leaf : y.calls = [])
    (stat : ss.all (staticOK (envOf f ss data)) = true) :
    verifyProg (singleton f ss) = .ok () ∧
    RawProgTypes.build (singleton f ss) = some (table u) := by
  let p := envOf f ss data
  have check : checkFunc p f = some (0,[]) := by
    unfold checkFunc
    rw [sigOk,scope]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [packs]
    change (do
      let a ← bindPorts p {names := s.addNom .stack 0} f.paramVals f.paramCaps {}
      let x ← a.bindC a.cs.size top
      let y ← verifyExpr p f x f.body
      guard (y.vs.size == f.numVals && y.cs.size == f.numCaps && y.nextPack == f.numPacks)
      return (f.id,y.calls)) = _
    rw [args,Option.bind_eq_bind,Option.bind_some,caps,Option.bind_some,h.1,Option.bind_some,counts,id,leaf]
    rfl
  have build : RawFuncTypes.build p f = some u := by
    unfold RawFuncTypes.build
    rw [scope,Option.bind_eq_bind,Option.bind_some,packs]
    change (do
      let a ← bindPorts p {names := s.addNom .stack 0} f.paramVals f.paramCaps {}
      let x ← a.bindC a.cs.size top
      let (t,y) ← RawFuncTypes.collect p {} x f.body
      guard (t.vs.size == f.numVals && t.cs.size == f.numCaps && y.nextPack == f.numPacks)
      return t) = _
    rw [args,Option.bind_eq_bind,Option.bind_some,caps,Option.bind_some,h.2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sizes]
    rfl
  constructor
  · rw [verifyProg,idx]
    dsimp only
    rw [show p.statics = ss from rfl,stat,show p.funcs = [f] from rfl,Verify.mapM_cons,check]
    rfl
  · rw [RawProgTypes.build,idx,show (singleton f ss).funcs = [f] from rfl,
      Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,build,id]
    rfl

def sliceQuant : FuncQuant := {forallPos := [0,1]}

def sliceScope : NomScope := {pos := [0,1]}

def sliceArgs := add (add {emptyCtx with names := sliceScope.addNom .stack 0} 0)
  1 (.len 1 (.var 0) (.var 1))

def withStack (a : Verify.Ctx) : Verify.Ctx :=
  {a with cs := #[some top], live := 1, top := some 0, undo := .cap 0 none :: a.undo}

namespace Divide

def test := NarrowCond.brNz 1 2
def body := Expr.step (.pure (.divNz false false) [0,2] 3) (.ret [3] [] {})
def fn := {mainFn (guarded test body) 4 1 with paramVals := [(0,(ValTy.bits (P := PoolRef) (.int .u64))),(1,(ValTy.bits (P := PoolRef) (.int .u64)))]}
def slots : RawFuncTypes := ⟨#[(ValTy.bits (P := PoolRef) (.int .u64)),(ValTy.bits (P := PoolRef) (.int .u64)),.nz,(ValTy.bits (P := PoolRef) (.int .u64))],#[top]⟩
def mach := machine (singleton fn) slots

def args := add (add emptyCtx 0) 1
def start := withStack args
def reserved := {start with vs := start.vs.push none}
def success := add {start with undo := []} 2 .nz
def doneCtx := {reserved with vs := reserved.vs.push none}

theorem checked : Checked (envOf fn) fn start {} fn.body doneCtx doneCtx slots := by
  let v : RawFuncTypes := ⟨#[(ValTy.bits (P := PoolRef) (.int .u64)),(ValTy.bits (P := PoolRef) (.int .u64)),.nz],#[top]⟩
  refine binaryReturn (arm := {vs := [(2,.nz)]}) (a := reserved) (b := success)
    (v := v) (y := add success 3) (z := add success 3) (last := {doneCtx with undo := []})
    rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := add success 3) (v := v) rfl rfl ?_
  exact ⟨rfl,rfl⟩

def plan := [rootSite test]
def pre := Requires test body fun s => ∃ d, word s 1 = some d ∧ d.toNat ≠ 0

theorem hit {s : RawState} {d : UInt64} (get : word s 1 = some d) (nz : d.toNat ≠ 0)
    (c : RawChoice) : narrow mach.prog slots c s test = some (0,put s 2 (.word d)) := by
  rw [test,Eval.brNz (width := .u64) get rfl,binary]
  cases h : d.toNat with
  | zero => exact False.elim (nz h)
  | succ => rfl

theorem cert : DeadArmCert mach plan pre := by
  have replay := replaySingleton (s := {}) (a := args)
    rfl rfl rfl rfl rfl rfl rfl checked rfl rfl rfl rfl
  refine ⟨replay.1,replay.2,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨.nz,fn,[body,.ret [0] [] {}],body,rfl,rfl,rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine root_live (t := slots) rfl (.step KeepsStack.pureOp .ret) ?_
  rintro s ⟨d,get,nz⟩ c
  exact ⟨_,hit get nz c,rfl⟩

end Divide

namespace Index

def test := NarrowCond.brLt 0 1 3
/-- Split the slice around the proven index, then borrow the middle byte. -/
def body : Expr :=
  .step (.mem (.splitIdxPos 4 5 6 2 3 3 1)) <|
  .step (.mem (.oneLen 7 5)) <|
  .step (.mem (.lenJoin 8 7 6)) <|
  .step (.mem (.ptrSplit 9 10 1 2 4 8)) <|
  .step (.mem (.ptrSplit 11 12 1 10 7 6)) <|
  .step (.ghost (.staticCap 1)) <|
  .step (.mem (.load 11 5 1 [] none [13])) <|
  .step (.ghost (.dropImm 1)) <|
  .step (.pure .toWord [13] 14) (.ret [14] [] {})

def fn := {mainFn (guarded test body) 15 2 with
  quant := sliceQuant
  paramVals := [(0,(ValTy.bits (P := PoolRef) (.int .u64))),(1,.len 1 (.var 0) (.var 1)),
                (2,.ptr Verify.byte (.pool .static) (.var 0) (.var 1))]}
def ptr (i j : Nat) : Verify.V := .ptr Verify.byte (.pool .static) (.var i) (.var j)
def len (i j : Nat) : Verify.V := .len 1 (.var i) (.var j)
def idx : Verify.V := .idx 1 (.var 0) (.var 1)
def slots : RawFuncTypes :=
  ⟨#[(ValTy.bits (P := PoolRef) (.int .u64)),len 0 1,ptr 0 1,idx,len 0 2,.isOne 1 (.var 2) (.var 3),len 3 1,
     len 2 3,len 2 1,ptr 0 2,ptr 2 1,ptr 2 3,ptr 3 1,.bits (.int .u8),(ValTy.bits (P := PoolRef) (.int .u64))],
   #[top,Ro.imm]⟩
def mach := machine (singleton fn [roTable]) slots

def env := envOf fn [roTable] (Verify.Table.nil.put 0 roTable)
def args := add sliceArgs 2 (ptr 0 1)
def start := withStack args
def reserved := {start with vs := start.vs.push none}
def success : Verify.Ctx :=
  {add {start with undo := []} 3 idx with nonempty := [(.var 0,.var 1)]}
def splitPos : Verify.Ctx :=
  {add (add (add success 4 (len 0 2)) 5 (.isOne 1 (.var 2) (.var 3))) 6 (len 3 1) with
    names := {start.names with pos := [2,3,0,1]},
    nonempty := [(.var 2,.var 3),(.var 0,.var 1)]}
def one := add splitPos 7 (len 2 3)
def joined := add one 8 (len 2 1)
def suffix := add (add joined 9 (ptr 0 2)) 10 (ptr 2 1)
def middle := add (add suffix 11 (ptr 2 3)) 12 (ptr 3 1)
def granted : Verify.Ctx :=
  {middle with cs := middle.cs.push (some Ro.imm), live := 2, undo := .cap 1 none :: middle.undo}
def loaded := add granted 13 (.bits (.int .u8))
def dropped : Verify.Ctx :=
  {loaded with cs := middle.cs.push none, live := 1, undo := .cap 1 (some Ro.imm) :: loaded.undo}
def wide := add dropped 14
def doneCtx : Verify.Ctx :=
  {reserved with vs := reserved.vs ++ Array.replicate 11 none, cs := reserved.cs.push none}

def prefixTypes (n c : Nat) : RawFuncTypes := ⟨slots.vs.extract 0 n,slots.cs.extract 0 c⟩

theorem checked : Checked env fn start {} fn.body doneCtx doneCtx slots := by
  refine binaryReturn (arm := {vs := [(3,idx)]}) (a := reserved) (b := success)
    (v := prefixTypes 4 1) (y := wide) (z := wide) (last := {doneCtx with undo := []})
    rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := splitPos) (v := prefixTypes 4 1) rfl rfl ?_
  refine instr (a := one) (v := prefixTypes 7 1) rfl rfl ?_
  refine instr (a := joined) (v := prefixTypes 8 1) rfl rfl ?_
  refine instr (a := suffix) (v := prefixTypes 9 1) rfl rfl ?_
  refine instr (a := middle) (v := prefixTypes 11 1) rfl rfl ?_
  refine instr (a := granted) (v := prefixTypes 13 1) rfl rfl ?_
  refine instr (a := loaded) (v := prefixTypes 13 2) rfl rfl ?_
  refine instr (a := dropped) (v := prefixTypes 14 2) rfl rfl ?_
  refine instr (a := wide) (v := prefixTypes 14 2) rfl rfl ?_
  exact ⟨rfl,rfl⟩

def plan := [rootSite test]
def pre := Requires test body fun s =>
  ∃ i n, word s 0 = some i ∧ word s 1 = some n ∧ i.toNat < n.toNat

theorem straight : Straight mach body :=
  .step KeepsStack.splitIdx <| .step KeepsStack.oneLen <| .step KeepsStack.lenJoin <|
  .step KeepsStack.ptrSplit <| .step KeepsStack.ptrSplit <| .step KeepsStack.ghostOp <|
  .step KeepsStack.load <| .step KeepsStack.ghostOp <| .step KeepsStack.pureOp .ret

theorem cert : DeadArmCert mach plan pre := by
  have replay := replaySingleton (s := sliceScope) (a := args)
    rfl rfl rfl rfl rfl rfl rfl checked rfl rfl rfl rfl
  refine ⟨replay.1,replay.2,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨.lt,fn,[body,.ret [0] [] {}],body,rfl,rfl,rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine root_live (t := slots) rfl straight ?_
  rintro s ⟨i,n,get,len,lt⟩ c
  refine ⟨put s 3 (.word i),?_,rfl⟩
  rw [test,Eval.brLt get len,binary,ite_eq_left (decide_eq_true lt)]

end Index

namespace Chunk

def test := NarrowCond.brTakeBytes 1 16 2 2 3
def body := Expr.step (.pure .toWord [3] 4) (.ret [4] [] {})
def fn := {mainFn (guarded test body) 5 1 with
  quant := sliceQuant, paramVals := [(0,(ValTy.bits (P := PoolRef) (.int .u64))),(1,.len 1 (.var 0) (.var 1))]}
def witnessTy : Verify.V := .isOne 16 (.var 0) (.var 2)
def tailTy : Verify.V := .len 1 (.var 2) (.var 1)
def slots : RawFuncTypes :=
  ⟨#[(ValTy.bits (P := PoolRef) (.int .u64)),.len 1 (.var 0) (.var 1),witnessTy,tailTy,(ValTy.bits (P := PoolRef) (.int .u64))],#[top]⟩
def mach := machine (singleton fn) slots

def start := withStack sliceArgs
def reserved := {start with vs := (start.vs.push none).push none}
def success : Verify.Ctx :=
  {add (add {start with undo := []} 2 witnessTy) 3 tailTy with
    names := {start.names with pos := [2,0,1]}, nonempty := [(.var 0,.var 2)]}
def doneCtx := {reserved with vs := reserved.vs.push none}

theorem checked : Checked (envOf fn) fn start {} fn.body doneCtx doneCtx slots := by
  let v : RawFuncTypes := ⟨slots.vs.extract 0 4,#[top]⟩
  refine binaryReturn (arm := {q := {pos := [2]}, vs := [(2,witnessTy),(3,tailTy)]})
    (a := reserved) (b := success) (v := v) (y := add success 4) (z := add success 4)
    (last := {doneCtx with undo := []}) rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  refine instr (a := add success 4) (v := v) rfl rfl ?_
  exact ⟨rfl,rfl⟩

def plan := [rootSite test]
def pre := Requires test body fun s => ∃ n, word s 1 = some n ∧ 16 ≤ n.toNat

theorem cert : DeadArmCert mach plan pre := by
  have replay := replaySingleton (s := sliceScope) (a := sliceArgs)
    rfl rfl rfl rfl rfl rfl rfl checked rfl rfl rfl rfl
  refine ⟨replay.1,replay.2,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨.chunk,fn,[body,.ret [0] [] {}],body,rfl,rfl,rfl⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  refine root_live (t := slots) rfl (.step KeepsStack.pureOp .ret) ?_
  rintro s ⟨n,get,ge⟩ c
  refine ⟨put (put s 2 .zeroSlot) 3 (num (n.toNat-16)),?_,rfl⟩
  rw [test,Eval.brTakeBytes get,ite_eq_left ge]

end Chunk
end Erasure
end LambekProof
