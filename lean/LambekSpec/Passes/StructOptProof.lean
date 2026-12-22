import LambekSpec.Passes.StructOpt
import LambekSpec.Passes.WfRefines

/-! # Structural translation validation

A point assigns symbolic values to registers. The two sides interpret these
symbols using one valuation for raw values and another for dependency views.
A silent edge changes the representation while preserving both valuations.
A synchronized edge may extend them in the order used by the machine.

The step index counts target transitions. Shared join bodies are checked
under fresh arguments. Loop headers become available as hypotheses after both
sides have advanced. Synchronous calls use the entry hypothesis and suspend
a related pair of continuations, so recursion never requires syntactic
unrolling. An inlined call instead suspends just the source scope.

The final schedule argument runs the simulation at two source stack limits
to prove safety, overflow reflection and the outcome clause of WfProgRefines.
-/

namespace LambekSpec.Passes

abbrev CertLiveSite := FuncId × List Nat × Nat
abbrev CertLivePlan := List CertLiveSite

namespace CertTransport

/-- Edges of the successful Corr derivation. A cut has two children and
a synchronized branch has one edge per pair of aligned arms. -/
inductive Edge where
  | unary
  | arm (index : Nat)
  | left (index : Nat)
  | right
  | quietLeft
  | quietRight
  | header (leftSteps : Nat)
  | drainLeft (count : Nat)
  | drainRight (count : Nat)

inductive Trail where
  | done
  | move (edge : Edge) (tail : Trail)
  | both (a b : Trail)

/-- Keep the proof and its trace together through alternatives. Failed
trials (including speculative cuts) contribute no paths to a later trial.
Proof erasure leaves two nullary constructors on the ordinary path.
Only traceCheck introduces a recorded leaf. -/
inductive Logged (P : Prop) where
  | reject
  | pass (proof : P)
  | recorded (trail : Trail) (proof : P)

namespace Logged
variable {P Q : Prop}

@[inline] def plain (c : MemOpt.Check P) : Logged P :=
  if h : c.ok then .pass (c.sound h) else .reject

@[inline] def toCheck : Logged P → MemOpt.Check P
  | .reject => MemOpt.reject
  | .pass h | .recorded _ h => MemOpt.accept h

@[inline] def ok (c : Logged P) := c.toCheck.ok

@[inline] def implies (c : Logged P) (h : P → Q) : Logged Q :=
  match c with
  | .reject => .reject
  | .pass p => .pass (h p)
  | .recorded t p => .recorded t (h p)

@[inline] def both (c : Logged P) (d : Logged Q) : Logged (P ∧ Q) :=
  match c,d with
  | .reject,_ | _,.reject => .reject
  | .pass p,.pass q => .pass ⟨p,q⟩
  | .pass p,.recorded t q | .recorded t p,.pass q => .recorded t ⟨p,q⟩
  | .recorded a p,.recorded b q => .recorded (.both a b) ⟨p,q⟩

-- Keep edge arguments lazy, in particular the length of a pure run.
@[macro_inline] def via (c : Logged P) (e : Edge) : Logged P :=
  match c with
  | .recorded t h => .recorded (.move e t) h
  | other => other

@[inline] def record : Logged P → Logged P
  | .pass h => .recorded .done h
  | other => other

def trail? : Logged P → Option Trail
  | .recorded t _ => some t
  | _ => none

end Logged
end CertTransport

@[inline] def MemOpt.Check.along {P Q} (c : MemOpt.Check P) (d : CertTransport.Logged Q) :
    CertTransport.Logged (P ∧ Q) :=
  if h : c.ok then d.implies fun q => ⟨c.sound h,q⟩ else .reject

end LambekSpec.Passes

namespace LambekSpec.Passes.StructOpt
open Simulation SoundnessControl
open MemOpt (Check reject accept)

abbrev Valuation := Nat → RawVal
deriving instance DecidableEq for Verify.Table

-- Keep an enumeration of the occupied paths for backedge certificates.
-- The proof fields are erased. Overwriting a key never grows the enumeration.
structure Index (α : Type) where
  tree : Verify.Table α
  keys : List Nat
  complete : ∀ i v, tree.get i = some v → i ∈ keys
  deriving DecidableEq

namespace Index
variable {α : Type}

theorem nilGet (i : Nat) : (Verify.Table.nil : Verify.Table α).get i = none := by
  unfold Verify.Table.get
  cases (i+1).log2 <;> rfl

def empty : Index α := ⟨.nil,[],by intro i v h; rw [nilGet] at h; cases h⟩
def lookup (a : Index α) (i : Nat) := a.tree.get i
def insert (a : Index α) (k : Nat) (v : α) : Index α :=
  ⟨a.tree.put k v,if (a.lookup k).isSome then a.keys else k::a.keys,by
    intro i w h
    by_cases eq : i = k
    · subst i
      cases get : a.lookup k with
      | none => exact .head _
      | some x => exact a.complete _ _ get
    rw [Verify.Table.get_put_ne _ _ eq] at h
    split
    · exact a.complete _ _ h
    exact .tail _ (a.complete _ _ h)⟩

theorem same (a : Index α) (k : Nat) (v : α) : (a.insert k v).lookup k = some v :=
  Verify.Table.get_put_same ..
theorem other (a : Index α) {i k : Nat} (v : α) (ne : i ≠ k) :
    (a.insert k v).lookup i = a.lookup i := Verify.Table.get_put_ne _ _ ne
end Index

-- Store a symbol together with the depth at which it was bound. This is
-- a signed offset represented by two naturals, with no truncation on raise.
structure File where
  shift : Nat
  map : Verify.Table (Option (Nat × Nat))
  bound : ∀ i j n, map.get i = some (some (j,n)) → n ≤ shift
  deriving DecidableEq

attribute [-instance] instDecidableEqTable

def File.empty : File := ⟨0,.nil,by
  intro i j n h
  change Verify.Table.nil.get i = _ at h
  rw [Index.nilGet] at h
  cases h⟩

def File.lookup (a : File) (i : Nat) : Option Nat :=
  (a.map.get i).join.map fun (j,n) => j + (a.shift - n)

theorem File.emptyLookup (i : Nat) : File.empty.lookup i = none := by
  unfold lookup empty
  rw [Index.nilGet]; rfl

def File.set (a : File) (d : Nat) (v : Option Nat) : File :=
  ⟨a.shift,a.map.put d (v.map (·,a.shift)),by
    intro i j n h
    by_cases eq : i = d
    · subst i
      rw [Verify.Table.get_put_same] at h
      cases v <;> cases h
      exact Nat.le_refl _
    rw [Verify.Table.get_put_ne _ _ eq] at h
    exact a.bound _ _ _ h⟩

theorem File.setSame (a : File) (d : Nat) (v : Option Nat) : (a.set d v).lookup d = v := by
  unfold lookup set
  rw [Verify.Table.get_put_same]
  cases v with
  | none => rfl
  | some j => exact congrArg some (congrArg (j + ·) (Nat.sub_self a.shift))

theorem File.setOther (a : File) {i d : Nat} (v : Option Nat) (ne : i ≠ d) :
    (a.set d v).lookup i = a.lookup i := by
  unfold lookup set
  rw [Verify.Table.get_put_ne _ _ ne]

def File.erase (a : File) (d : Nat) := a.set d none

theorem File.erased {a : File} {i d j} (h : (a.erase d).lookup i = some j) :
    a.lookup i = some j ∧ i ≠ d := by
  unfold erase at h
  by_cases eq : i = d
  · subst i; rw [setSame] at h; cases h
  rw [setOther _ _ eq] at h
  exact ⟨h,eq⟩

def Holds (ν : Valuation) (a : File) (r : RegEnv) : Prop :=
  ∀ i j, a.lookup i = some j → r.find? i = some (ν j)

def put (a : File) (d j : Nat) := a.set d (some j)
def assign (a : File) (ds js : List Nat) : File :=
  (ds.zip js).foldl (fun g z => put g z.1 z.2) a

variable {a b : File} {ν : Valuation} {r : RegEnv} {i j : Nat} {rs ds js : List Nat}

theorem lookupMem {α} {xs : List (Nat × α)} {z : α} (h : xs.lookup i = some z) :
    (i,z) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases h
      rw [Nat.beq_eq.mp eq]
      exact .head _
    exact .tail _ (ih h)

theorem Holds.get (h : Holds ν a r) (hit : a.lookup i = some j) : r.find? i = some (ν j) :=
  h _ _ hit

theorem Holds.putVal (h : Holds ν a r) (d j) :
    Holds ν (put a d j) (r.insert d (ν j)) := by
  intro k l m
  unfold put at m
  by_cases eq : k = d
  · subst k; rw [File.setSame] at m; cases m; exact SortedMap.find?_insert_same ..
  rw [File.setOther _ _ eq] at m
  rw [SortedMap.find?_insert_ne _ _ eq]
  exact h _ _ m

theorem Holds.read (h : Holds ν a r) (hit : rs.mapM (fun d => a.lookup d) = some js) :
    rs.mapM r.find? = some (js.map ν) := by
  induction rs generalizing js with
  | nil => cases hit; rfl
  | cons x xs ih =>
    rw [Verify.mapM_cons] at hit ⊢
    obtain ⟨j,m,hit⟩ := option_bind_some hit
    obtain ⟨js',rest,hit⟩ := option_bind_some hit
    cases hit
    rw [h.get m,Simulation.someBind,ih rest]; rfl

theorem Holds.write (h : Holds ν a r) (ds js) :
    Holds ν (assign a ds js) (Output.writes r ds (js.map ν)) := by
  induction ds generalizing js a r with
  | nil => exact h
  | cons d ds ih =>
    cases js with
    | nil => exact h
    | cons j js => exact ih (h.putVal d j) js

def raiseFile (a : File) : File :=
  ⟨a.shift + 1,a.map,fun i j n h => Nat.le_succ_of_le (a.bound i j n h)⟩

theorem lookupRaise (a : File) (i : Nat) :
    (raiseFile a).lookup i = (a.lookup i).map Nat.succ := by
  unfold File.lookup raiseFile
  cases h : a.map.get i with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some z =>
      obtain ⟨j,n⟩ := z
      change some (j + (a.shift.succ - n)) = some (j + (a.shift - n) + 1)
      rw [Nat.succ_sub (a.bound _ _ _ h)]
      rfl

def pushVal (v : RawVal) (ν : Valuation) : Valuation
  | 0 => v
  | i+1 => ν i

theorem Holds.raise (h : Holds ν a r) (v) : Holds (pushVal v ν) (raiseFile a) r := by
  intro i j m
  rw [lookupRaise] at m
  cases hit : a.lookup i with
  | none => rw [hit] at m; cases m
  | some k => rw [hit] at m; cases m; exact h _ _ hit

abbrev Jumps := Index (JoinTarget × Option JoinTarget)
structure Scope where
  id : Nat
  file : File := .empty
  joins : Jumps := .empty
  loop : Option JoinTarget := none
  hwDepth : Nat := 0
  deriving DecidableEq

structure Saved where
  scope : Scope
  ds : List Nat
  next : Expr
  deriving DecidableEq

structure Point where
  scope : Scope
  stack : List Saved := []
  deriving DecidableEq

def JReal (l : Jumps) (m : SortedMap Nat JoinTarget)
    (n : SortedMap Nat (Option JoinTarget)) :=
  ∀ i z, l.lookup i = some z → m.find? i = some z.1 ∧ n.find? i = some z.2

abbrev HW := List (Loc × Nat)
abbrev Rest := List ConcFrame
def hwStackBytes : HW → Nat
  | [] => 0
  | (_,n)::xs => hwStackBytes xs + n
def flatFrames : Rest → HW
  | [] => []
  | f::fs => f.hwStack ++ flatFrames fs

-- Only the prefix of inlined activations participates in the shared
-- hardware stack. The suspended synchronous callers account for base.
structure Data where
  val : Valuation
  dep : Nat → View
  cv : View := .empty
  av : View := .empty
  rv : View := .empty
  sv : View := .empty
  hw : HW := []
  base : Nat := 0

def Data.size (D : Data) := D.base + hwStackBytes D.hw
def Data.push (D : Data) (v : RawVal) (a : View) :=
  {D with val := pushVal v D.val, dep := fun | 0 => a | i+1 => D.dep i}

def DepHolds {av} (δ : Nat → View) (a : File) (d : RegDep av) :=
  ∀ i j, a.lookup i = some j → d.get i = δ j

variable {av : View} {δ : Nat → View} {dep : RegDep av} {D : Data} {fs gs : Rest}

theorem DepHolds.putVal (h : DepHolds δ a dep) (d j) {v} (le : View.le v av) (eq : v = δ j) :
    DepHolds δ (put a d j) (dep.set d v le) := by
  intro k l m
  unfold put at m
  by_cases same : k = d
  · subst k; rw [File.setSame] at m; cases m; exact (RegDep.get_set ..).trans eq
  rw [File.setOther _ _ same] at m
  rw [RegDep.get_other _ same]
  exact h _ _ m

theorem DepHolds.write {src : RegDep av} (h : DepHolds δ a dep) (ds : List Nat)
    (eq : rs.map src.get = js.map δ) : DepHolds δ (assign a ds js) (Output.returned src dep ds rs) := by
  induction ds generalizing a dep rs js with
  | nil => exact h
  | cons d ds ih =>
    cases rs <;> cases js <;> try (first | exact h | cases eq)
    rename_i r _ j _
    exact ih (h.putVal d j (src.get_le r) (List.cons.inj eq).1) (List.cons.inj eq).2

theorem DepHolds.read (h : DepHolds δ a dep) (hit : rs.mapM (fun d => a.lookup d) = some js) :
    rs.map dep.get = js.map δ := by
  induction rs generalizing js with
  | nil => cases hit; rfl
  | cons i rs ih =>
    rw [Verify.mapM_cons] at hit
    obtain ⟨j,get,hit⟩ := option_bind_some hit
    obtain ⟨ks,tail,hit⟩ := option_bind_some hit
    cases hit
    rw [List.map_cons,List.map_cons,h _ _ get,ih tail]

theorem DepHolds.raise (h : DepHolds D.dep a dep) (v w) :
    DepHolds (D.push v w).dep (raiseFile a) dep := by
  intro i j m
  rw [lookupRaise] at m
  cases hit : a.lookup i with
  | none => rw [hit] at m; cases m
  | some k => rw [hit] at m; cases m; exact h _ _ hit

structure FrameReal (D : Data) (x : Saved) (f : ConcFrame) : Prop where
  id : f.funcId = x.scope.id
  regs : Holds D.val x.scope.file f.regs
  deps : DepHolds D.dep x.scope.file f.savedDeps
  le : f.savedAcq.le D.av
  jumps : JReal x.scope.joins f.joins f.joinLoops
  loop : f.loopTarget = x.scope.loop
  hw : f.hwStack.length = x.scope.hwDepth
  ds : f.outVals = x.ds
  next : f.next = x.next

inductive Frames (D : Data) (rest : Rest) : List Saved → Rest → Prop where
  | nil : Frames D rest [] rest
  | cons {x f xs fs} : FrameReal D x f → Frames D rest xs fs → Frames D rest (x::xs) (f::fs)

structure Real (ww : WordWidth) (D : Data) (x : Point) (t : ThreadState) (fs : Rest) : Prop where
  id : t.funcId = x.scope.id
  regs : Holds D.val x.scope.file t.regs
  deps : DepHolds D.dep x.scope.file t.deps
  cv : t.curView = D.cv
  av : t.acqView = D.av
  rv : t.relView = D.rv
  sv : t.storeView = D.sv
  jumps : JReal x.scope.joins t.joins t.joinLoops
  loop : t.loopTarget = x.scope.loop
  hw : t.hwStack.length = x.scope.hwDepth
  frames : Frames D fs x.stack t.callStack
  flat : t.hwStack ++ flatFrames (t.callStack.take x.stack.length) = D.hw
  used : t.stackUsed = D.size + x.stack.length * callFrameOverhead ww

variable {ww : WordWidth}
variable {x y : Point} {t u : ThreadState} {s z : ConcState} {p q : Prog} {ts us : ProgTypes}

def Point.file (x : Point) := x.scope.file
def Point.withFile (x : Point) (a : File) := {x with scope := {x.scope with file := a}}
def Point.raise (x : Point) := Point.mk {x.scope with file := raiseFile x.file}
  (x.stack.map fun f => {f with scope := {f.scope with file := raiseFile f.scope.file}})
def Point.write (x : Point) (d : Nat) := x.raise.withFile (put x.raise.file d 0)

theorem Real.raise (h : Real ww D x t fs) (v w) : Real ww (D.push v w) x.raise t fs := by
  refine ⟨h.id,h.regs.raise v,h.deps.raise v w,h.cv,h.av,h.rv,h.sv,h.jumps,h.loop,h.hw,?_,?_,?_⟩
  · have fr := h.frames
    unfold Point.raise
    dsimp only
    generalize x.stack = as, t.callStack = bs at fr ⊢
    induction fr with
    | nil => exact .nil
    | cons hd _ ih =>
      exact .cons ⟨hd.id,hd.regs.raise v,hd.deps.raise v w,hd.le,hd.jumps,hd.loop,hd.hw,hd.ds,hd.next⟩ ih
  · simp only [Point.raise,List.length_map]; exact h.flat
  simp only [Point.raise,List.length_map]; exact h.used

theorem Real.derive (h : Real ww D x t fs) (d v args) {w} (eq : t.deps.joinDeps args = w) :
    Real ww (D.push v w) (x.write d) (t.derived d v args) fs :=
  let a := h.raise v w
  ⟨a.id,a.regs.putVal d 0,a.deps.putVal d 0 (t.deps.joinDeps_bound args) eq,
    a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames,a.flat,a.used⟩

theorem Real.set (h : Real ww D x t fs) (d v) : Real ww (D.push v .empty) (x.write d) (t.set d v) fs := by
  have a := h.raise v .empty
  refine ⟨a.id,a.regs.putVal d 0,?_,a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames,a.flat,a.used⟩
  have dep := a.deps.putVal d 0 (View.bot _) rfl
  rw [RegDep.set,ite_eq_left rfl] at dep
  exact dep

theorem Real.pc (h : Real ww D x t fs) (e) : Real ww D x {t with expr := e} fs :=
  ⟨h.id,h.regs,h.deps,h.cv,h.av,h.rv,h.sv,h.jumps,h.loop,h.hw,h.frames,h.flat,h.used⟩

theorem Frames.grow {D' : Data} {xs ys} (h : Frames D fs xs ys)
    (v : D.val = D'.val) (d : D.dep = D'.dep) (a : D.av.le D'.av) : Frames D' fs xs ys := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih =>
    exact .cons ⟨hd.id,by rw [← v]; exact hd.regs,by rw [← d]; exact hd.deps,
      View.trans hd.le a,hd.jumps,hd.loop,hd.hw,hd.ds,hd.next⟩ ih

theorem Real.acquire (h : Real ww D x t fs) (a) :
    Real ww {D with av := D.av.join a} x (t.acquire a) fs :=
  ⟨h.id,h.regs,h.deps,h.cv,congrArg (·.join a) h.av,h.rv,h.sv,h.jumps,h.loop,h.hw,
    h.frames.grow rfl rfl (View.left _ _),h.flat,h.used⟩

theorem Real.empty (h : Real ww D x t fs) (eq : x.scope.hwDepth = 0) : t.hwStack = [] :=
  List.eq_nil_of_length_eq_zero (h.hw.trans eq)

theorem Real.rest (h : Real ww D x t fs) (eq : x.stack = []) : t.callStack = fs := by
  have fr := h.frames
  rw [eq] at fr
  generalize t.callStack = ls at fr ⊢
  cases fr; rfl

abbrev CodeAt := Point × Expr
structure Goal where
  left : CodeAt
  right : CodeAt
  -- Each cyclic assumption needs both a productive source step and
  -- a target transition paying for the finite replay index.
  guarded : Bool := false
  targetPending : Bool := false

def unlock (Γ : List Goal) := Γ.map fun ab => {ab with guarded := false}
def advanceTarget (Γ : List Goal) := Γ.map fun ab => {ab with targetPending := false}

structure World where
  src : Prog
  dst : Prog
  left : ProgTypes
  right : ProgTypes
  width : src.wordWidth = dst.wordWidth
  schema : src.schema = dst.schema
  packs : src.packs = dst.packs
  statics : src.statics = dst.statics
  ext : src.externs = dst.externs
  foreign : src.hasExtern = dst.hasExtern

structure Options where
  mm : MmioOracle
  ext : ExternOracle
  limit : Nat
  large : Bool
  budget : Nat

def inlineStackOverhead (ww : WordWidth) := 128 * callFrameOverhead ww
def Options.bound (o : Options) (ww : WordWidth) :=
  if o.large then o.limit + inlineStackOverhead ww else o.limit

def World.A (g : World) (o : Options) : Execution := ⟨g.src,g.left,o.mm,o.ext,(o.bound g.src.wordWidth)⟩
def World.B (g : World) (o : Options) : Execution := ⟨g.dst,g.right,o.mm,o.ext,o.limit⟩

def Active (t : ThreadState) := t.completed = none ∧ t.joined = false
def Same (t u : ThreadState) :=
  u.tid = t.tid ∧ u.completed = t.completed ∧ u.joined = t.joined

structure AtPC (ww : WordWidth) (D : Data) (a : CodeAt) (t : ThreadState) (fs : Rest) extends Real ww D a.1 t fs where
  pc : t.expr = a.2

-- A silent prefix has no scheduler precondition. Its only possible observable
-- event is the failure to allocate a call frame.
structure Silent (p : Prog) (ts : ProgTypes) (a b : CodeAt) (need : Nat) : Prop where
  bound : need ≤ inlineStackOverhead p.wordWidth
  run : ∀ {D t fs}, AtPC p.wordWidth D a t fs → Active t → ∃ ft v act, ts.get t.funcId = some ft ∧
    Same t v ∧ AtPC p.wordWidth D b v fs ∧ act ≠ .stackOverflow ∧ observeAction act = [] ∧
    (∀ s c, s.status = .running → s.threads.find? c.tid = some t → t.tid = c.tid →
      Active t → AdmissibleChoice p s c) ∧
    ∀ s c mm ext lim, Conc.transition p ft mm ext lim s t c =
      some (if need ≠ 0 ∧ D.size + need > lim then Conc.overflow s t else (s,v,act))

theorem Real.move (h : Real ww D x t fs) (read : rs.mapM (fun d => x.file.lookup d) = some js)
    (len : ds.length = js.length) :
    ∃ v, t.moves ds rs = some v ∧ Same t v ∧ Real ww D (x.withFile (assign x.file ds js)) v fs ∧
      v.loopTarget = t.loopTarget := by
  have fold (r : RegEnv) (a : File) (ok : Holds D.val a r) :
      ∃ out, (ds.zip rs).foldlM (SoundnessMemPack.Port.transfer t) r = some out ∧
      Holds D.val (assign a ds js) out := by
    induction rs generalizing ds js a r with
    | nil =>
      cases read; cases ds <;> first | exact ⟨_,rfl,ok⟩ | cases len
    | cons i rs ih =>
      rw [Verify.mapM_cons] at read
      obtain ⟨j,hit,read⟩ := option_bind_some read
      obtain ⟨ks,tail,read⟩ := option_bind_some read
      cases read
      cases ds with
      | nil => cases len
      | cons d ds =>
        obtain ⟨out,run,res⟩ := ih tail (Nat.succ.inj len) _ _ (ok.putVal d j)
        refine ⟨out,?_,res⟩
        rw [List.zip_cons_cons,List.foldlM_cons,SoundnessMemPack.Port.transfer,h.regs.get hit]
        exact run
  obtain ⟨out,run,res⟩ := fold _ _ h.regs
  have eq : rs.length = js.length := by
    clear fold run res
    induction rs generalizing js ds with
    | nil => cases read; rfl
    | cons i rs ih =>
      rw [Verify.mapM_cons] at read
      obtain ⟨_,_,read⟩ := option_bind_some read
      obtain ⟨ks,tail,read⟩ := option_bind_some read
      cases read
      exact congrArg Nat.succ (ih (ds := ks) tail rfl)
  let v := {t with regs := out, deps := Output.returned t.deps t.deps ds rs}
  refine ⟨v,?_,⟨rfl,rfl,rfl⟩,⟨h.id,res,h.deps.write _ (h.deps.read read),h.cv,h.av,h.rv,h.sv,h.jumps,h.loop,h.hw,h.frames,h.flat,h.used⟩,rfl⟩
  rw [ThreadState.moves,show (ds.length == rs.length) = true from Nat.beq_eq.mpr (len.trans eq.symm)]
  exact congrArg (fun y => y.bind fun z => some {v with regs := z}) run

variable {e f : Expr} {ft : FuncTypes}

def Point.enterJ (x : Point) (k : Nat) (ps : ValPorts) (body : Expr) :=
  {x with scope := {x.scope with joins := x.scope.joins.insert k ((ps.map Prod.fst,body),x.scope.loop)}}

theorem jpSilent (ty : ts.get x.scope.id = some ft) (k ps cs q body) :
    Silent p ts (x,.jp k ps cs q body e) (x.enterJ k ps body,e) 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro D t fs h activeNow
  let v := {t with
    expr := e, joins := t.joins.insert k (ps.map Prod.fst,body),
    joinLoops := t.joinLoops.insert k t.loopTarget}
  refine ⟨ft,v,.pure,by rw [h.id]; exact ty,⟨rfl,rfl,rfl⟩,
    ⟨⟨h.id,h.regs,h.deps,h.cv,h.av,h.rv,h.sv,?_,h.loop,h.hw,h.frames,h.flat,h.used⟩,rfl⟩,(fun bad => nomatch bad),rfl,?_,?_⟩
  · intro i z hit
    change (x.scope.joins.insert k ((ps.map Prod.fst,body),x.scope.loop)).lookup i = some z at hit
    by_cases neq : i = k
    · subst i; rw [Index.same] at hit; cases hit
      dsimp only [v]
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same,h.loop]
      exact ⟨rfl,rfl⟩
    rw [Index.other _ _ neq] at hit
    dsimp only [v]
    rw [SortedMap.find?_insert_ne _ _ neq,SortedMap.find?_insert_ne _ _ neq]
    exact h.jumps _ _ hit
  · intro s c st get tid active
    refine ⟨st,_,get,tid,active.1,active.2,?_⟩
    rw [h.pc]; trivial
  intro s c mm ext lim
  rw [Conc.transition,h.pc,ite_eq_right (fun h => h.1 rfl)]; rfl

def Point.atLoop (x : Point) (l : Option JoinTarget) :=
  {x with scope := {x.scope with loop := l}}

def Plain (e : Expr) := match e with
  | .jmp .. | .loop .. | .contLoop .. | .call .. | .ret .. | .exit .. | .trap .. | .tailCall .. => true
  | _ => false

theorem plainChoice (pc : t.expr = e) (h : Plain e = true) :
    ∀ s c, s.status = .running → s.threads.find? c.tid = some t → t.tid = c.tid →
      Active t → AdmissibleChoice p s c := by
  intro s c st get tid active
  refine ⟨st,_,get,tid,active.1,active.2,?_⟩
  rw [pc]; cases e <;> first | trivial | cases h

theorem edgeSilent {l : Option JoinTarget} (ty : ts.get x.scope.id = some ft)
    (read : rs.mapM (fun d => x.file.lookup d) = some js)
    (len : ds.length = js.length) (plain : Plain e = true)
    (jump : ∀ {D t fs}, AtPC p.wordWidth D (x,e) t fs → ∀ s c mm ext lim,
      Conc.transition p ft mm ext lim s t c =
        Conc.jump s {t with loopTarget := l} (ds,f) rs) :
    Silent p ts (x,e) ((x.atLoop l).withFile (assign x.file ds js),f) 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro D t fs h activeNow
  have base : Real p.wordWidth D (x.atLoop l) {t with loopTarget := l} fs :=
    ⟨h.id,h.regs,h.deps,h.cv,h.av,h.rv,h.sv,h.jumps,rfl,h.hw,h.frames,h.flat,h.used⟩
  obtain ⟨v,run,same,rv,_⟩ := Real.move base read len
  refine ⟨ft,{v with expr := f},.pure,by rw [h.id]; exact ty,same,
    ⟨rv.pc f,rfl⟩,(fun bad => nomatch bad),rfl,plainChoice h.pc plain,?_⟩
  intro s c mm ext lim
  rw [jump h,Conc.jump,ite_eq_right (fun h => h.1 rfl)]
  dsimp only; rw [run]; rfl

def Point.enter (x : Point) (g : Func) (ds js : List Nat) (next : Expr) : Point :=
  ⟨{id := g.id, file := assign .empty (g.paramVals.map Prod.fst) js},
   ⟨x.scope,ds,next⟩::x.stack⟩

theorem callSilent {k g} (ty : ts.get x.scope.id = some ft)
    (lookup : p.lookupFunc? k = some g)
    (read : rs.mapM (fun d => x.file.lookup d) = some js)
    (len : (g.paramVals.map Prod.fst).length = js.length)
    (bound : x.stack.length * callFrameOverhead p.wordWidth + callFrameOverhead p.wordWidth ≤ inlineStackOverhead p.wordWidth)
    (cs es σ q) :
    Silent p ts (x,.call (.direct k) rs cs ds es σ q e) (x.enter g ds js e,g.body)
      (x.stack.length * callFrameOverhead p.wordWidth + callFrameOverhead p.wordWidth) := by
  refine ⟨bound,?_⟩
  intro D t rest h activeNow
  let ps := g.paramVals.map Prod.fst
  let init : ThreadState := {tid := t.tid, funcId := g.id, expr := g.body}
  let frame : ConcFrame := ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,
    t.loopTarget,t.hwStack,ds,e⟩
  let v : ThreadState := {init with
    regs := Output.writes .empty ps (js.map D.val)
    frameId := t.nextFrameId, nextFrameId := t.nextFrameId+1
    callStack := frame::t.callStack, stackUsed := t.stackUsed + callFrameOverhead p.wordWidth
    curView := t.curView, acqView := t.acqView, deps := t.deps.jump ps rs, relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}
  have start := Output.bindVals (ds := ps) (zs := js.map D.val) init
    (len.trans (List.length_map (f := D.val)).symm)
  have rr : Real p.wordWidth D (x.enter g ds js e) v rest := by
    refine ⟨rfl,Holds.write (a := .empty) (by intro i j m; rw [File.emptyLookup] at m; cases m) _ _,?_,h.cv,h.av,h.rv,h.sv,?_,rfl,rfl,
      .cons ⟨h.id,h.regs,h.deps,by change t.acqView.le _; rw [h.av]; exact View.refl _,h.jumps,h.loop,h.hw,rfl,rfl⟩
        h.frames,h.flat,?_⟩
    · change DepHolds D.dep (assign .empty ps js) (t.deps.jump ps rs)
      rw [Entry.jump]
      exact DepHolds.write (a := .empty) (by intro i j m; rw [File.emptyLookup] at m; cases m) _ (h.deps.read read)
    · intro i z hit; change Verify.Table.nil.get i = _ at hit; rw [Index.nilGet] at hit; cases hit
    change t.stackUsed + _ = D.size + (x.stack.length+1) * _
    rw [h.used,Nat.succ_mul,Nat.add_assoc]
  refine ⟨ft,v,.call,by rw [h.id]; exact ty,?_,⟨rr,rfl⟩,(fun bad => nomatch bad),rfl,plainChoice h.pc rfl,?_⟩
  · -- Entering a function is only used on active threads.
    exact ⟨rfl,activeNow.1.symm,activeNow.2.symm⟩
  intro s c mm ext lim
  rw [Conc.transition,h.pc]
  dsimp only [Conc.call]
  rw [h.used,Nat.add_assoc]
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left ⟨Nat.ne_of_gt (Nat.add_pos_right _ (by cases p.wordWidth <;> decide : 0 < callFrameOverhead p.wordWidth)),h⟩]; rfl
  rename_i ne
  rw [ite_eq_right (fun k => ne k.2)]
  rw [Conc.enter]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [lookup]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [h.regs.read read]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Conc.startThread]
  rw [start]
  unfold v
  rw [h.used,Nat.add_assoc]; rfl

theorem retSilent {a : Saved} {fs} (ty : ts.get x.scope.id = some ft)
    (empty : x.scope.hwDepth = 0) (stack : x.stack = a::fs) (read : rs.mapM (fun d => x.file.lookup d) = some js)
    (len : a.ds.length = js.length) (cs w) :
    Silent p ts (x,.ret rs cs w) (⟨{a.scope with file := assign a.scope.file a.ds js},fs⟩,a.next) 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro D t rest h _
  have fr := h.frames
  change Frames D rest x.stack t.callStack at fr
  rw [stack] at fr
  generalize eq : t.callStack = frames at fr
  cases fr with
  | @cons _ g _ gs hd tail =>
    let v := {t with
      regs := Output.writes g.regs g.outVals (js.map D.val)
      funcId := g.funcId, frameId := g.frameId, expr := g.next
      joins := g.joins, joinLoops := g.joinLoops, loopTarget := g.loopTarget
      hwStack := g.hwStack, callStack := gs, stackUsed := t.stackUsed-callFrameOverhead p.wordWidth
      acqView := t.acqView.join g.savedAcq
      deps := Output.returned (t.deps.grow (View.left _ _))
        (g.savedDeps.grow (View.right _ _)) g.outVals rs}
    refine ⟨ft,v,.ret,by rw [h.id]; exact ty,⟨rfl,rfl,rfl⟩,
      ⟨⟨hd.id,?_,?_,h.cv,?_,h.rv,h.sv,hd.jumps,hd.loop,hd.hw,tail,?_,?_⟩,hd.next⟩,(fun bad => nomatch bad),rfl,plainChoice h.pc rfl,?_⟩
    · dsimp only [v]; rw [hd.ds]; exact hd.regs.write _ _
    · dsimp only [v]; rw [hd.ds]
      exact DepHolds.write (src := t.deps.grow (View.left _ g.savedAcq))
        (dep := g.savedDeps.grow (View.right t.acqView _)) hd.deps _ (h.deps.read read)
    · change t.acqView.join g.savedAcq = D.av
      rw [h.av,View.absorb hd.le]
    · have flat := h.flat
      change t.hwStack ++ flatFrames (t.callStack.take x.stack.length) = _ at flat
      rw [stack,eq,h.toReal.empty empty] at flat
      exact flat
    · change t.stackUsed - _ = D.size + fs.length * _
      have size : t.stackUsed = D.size + x.stack.length * _ := h.used
      rw [size,stack,List.length_cons,Nat.succ_mul,← Nat.add_assoc,Nat.add_sub_cancel]
    intro s c mm ext lim
    rw [Conc.transition,h.pc,ite_eq_right (fun h => h.1 rfl)]
    dsimp only [Conc.resume]
    rw [h.toReal.empty empty,h.regs.read read]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [eq]
    dsimp only
    rw [Output.bindVals _ ((congrArg List.length hd.ds).trans (len.trans (List.length_map (f := D.val)).symm))]
    rfl


/-! ## Thread pairs, schedules and the step index -/

def receive (t : ThreadState) : List View → ThreadState
  | [] => t
  | a::as => receive (t.acquire a) as

structure Pair (R : Pairing) (t u : ThreadState) : Prop where
  tid : t.tid = u.tid
  done : t.completed = u.completed
  joined : t.joined = u.joined
  view : t.curView = u.curView
  active : Active u → ∀ as, R (receive t as) (receive u as)

structure Match (R : Pairing) (s z : ConcState) : Prop where
  status : s.status = z.status
  heap : s.heap = z.heap
  caps : s.caps = z.caps
  tid : s.nextTid = z.nextTid
  nextAddr : s.nextAddr = z.nextAddr
  threads : ∀ i, Option.Rel (Pair R) (s.threads.find? i) (z.threads.find? i)

variable {R S : Pairing} {g : World} {o : Options} {n : Nat} {c : SchedChoice}

theorem Pair.weaken (h : Pair R t u) (sub : ∀ {t u}, R t u → S t u) : Pair S t u :=
  ⟨h.tid,h.done,h.joined,h.view,fun live as => sub (h.active live as)⟩

theorem Match.weaken (h : Match R s z) (sub : ∀ {t u}, R t u → S t u) : Match S s z := by
  refine ⟨h.status,h.heap,h.caps,h.tid,h.nextAddr,?_⟩
  intro i
  have pair := h.threads i
  generalize s.threads.find? i = x, z.threads.find? i = y at pair ⊢
  cases pair with
  | none => exact .none
  | some a => exact .some ⟨a.tid,a.done,a.joined,a.view,fun hu as => sub (a.active hu as)⟩

theorem Match.put (h : Match R s z) (i) (rel : Pair R t u) :
    Match R (install s i t) (install z i u) := by
  refine ⟨h.status,h.heap,h.caps,h.tid,h.nextAddr,?_⟩
  intro j
  dsimp only [install]
  by_cases eq : j = i
  · subst j; rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]; exact .some rel
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact h.threads _

theorem Match.pcLeft (h : Match R s z) (get : z.threads.find? i = some u) (rel : Pair R t u) :
    Match R (install s i t) z := by
  refine ⟨h.status,h.heap,h.caps,h.tid,h.nextAddr,?_⟩
  intro j
  dsimp only [install]
  by_cases eq : j = i
  · subst j; rw [SortedMap.find?_insert_same,get]; exact .some rel
  rw [SortedMap.find?_insert_ne _ _ eq]
  exact h.threads _

theorem Match.pcRight (h : Match R s z) (get : s.threads.find? i = some t) (rel : Pair R t u) :
    Match R s (install z i u) := by
  refine ⟨h.status,h.heap,h.caps,h.tid,h.nextAddr,?_⟩
  intro j
  dsimp only [install]
  by_cases eq : j = i
  · subst j; rw [SortedMap.find?_insert_same,get]; exact .some rel
  rw [SortedMap.find?_insert_ne _ _ eq]
  exact h.threads _

structure Pick (g : World) (o : Options) (R : Pairing) (s z : ConcState)
    (t u : ThreadState) (c : SchedChoice) : Prop where
  safe : (g.A o).Safe s
  rel : Match R s z
  src : s.threads.find? c.tid = some t
  dst : z.threads.find? c.tid = some u
  tid : t.tid = c.tid
  tid' : u.tid = c.tid
  left : Active t
  right : Active u
  ad : AdmissibleChoice g.dst z c
  col : collectProgTypes g.src = some g.left
  col' : collectProgTypes g.dst = some g.right

def Stop (g : World) (o : Options) (s z : ConcState) (c : SchedChoice) :=
  if o.large then ∃ w ev, (g.B o).step z c = .ok w ev ∧ w.status = .trapped
  else (g.A o).OverflowPrefix s []

def Win (g : World) (o : Options) (R : Nat → Nat → Pairing) (L B : Nat)
    (s z : ConcState) (c : SchedChoice) :=
  Stop g o s z c ∨
    ∃ v w ev, (∃ i, i ≤ o.budget - L + 1 ∧
      (g.A o).Path s (List.replicate i c) v (observeAction ev.action) ∧
      (i = 0 → B < o.budget ∧ v = s ∧ ∃ x y, s.threads.find? c.tid = some x ∧
        w = install z c.tid y ∧ Pair (R 0 (B+1)) x y)) ∧ (g.A o).Safe v ∧
      (g.B o).step z c = .ok w ev ∧ Match (R 0 0) v w ∧ ev.action ≠ .stackOverflow

-- L and B count consecutive unmatched source and target steps for
-- this actor. A synchronized edge resets both counters.
def Grade (g : World) (o : Options) : Nat → Nat → Nat → Pairing
  | 0 => fun _ _ _ _ => True
  | n+1 => fun L B t u => Grade g o n L B t u ∧
    ∀ {s z c}, Pick g o (Grade g o n 0 0) s z t u c → Win g o (Grade g o n) L B s z c

abbrev Good (g : World) (o : Options) (n : Nat) := Grade g o n 0 0

variable {L B : Nat}

theorem Grade.relax {g : World} {o : Options} {n i j : Nat} {t u : ThreadState}
    (h : Grade g o n L B t u) (l : i ≤ L) (r : j ≤ B) :
    Grade g o n i j t u := by
  induction n generalizing L B i j t u with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih h.1 l r,?_⟩
    intro s z c pick
    rcases h.2 pick with stop | ⟨v,w,ev,⟨k,le,p,dry⟩,post⟩
    · exact .inl stop
    refine .inr ⟨_,_,_,⟨_,by omega,p,?_⟩,post⟩
    intro eq
    obtain ⟨lt,e,x,y,get,install,pair⟩ := dry eq
    exact ⟨by omega,e,_,_,get,install,pair.tid,pair.done,pair.joined,pair.view,
      fun active as => ih (pair.active active as) (Nat.le_refl _) (Nat.succ_le_succ r)⟩

theorem down (h : Good g o (n+1) t u) : Good g o n t u := h.1

def symbolsFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: symbolsFrom (start+1) n

def symbols := symbolsFrom 0

theorem symbolsNext (n : Nat) : symbols (n+1) = 0 :: (symbols n).map Nat.succ := by
  have shift (start : Nat) : symbolsFrom (start+1) n = (symbolsFrom start n).map Nat.succ := by
    induction n generalizing start with
    | zero => rfl
    | succ n ih =>
      exact congrArg ((start+1) :: ·) (ih (start+1))
  exact congrArg (0 :: ·) (shift 0)

def Start (f : Func) : CodeAt :=
  (⟨{id := f.id, file := assign .empty (f.paramVals.map Prod.fst) (symbols f.paramVals.length)},[]⟩,f.body)

def Finished (R : Pairing) (a b : Conc.Change) :=
  Match R a.1 b.1 ∧ Pair R a.2.1 b.2.1 ∧ b.2.2 ≠ .stackOverflow ∧ observeAction a.2.2 = observeAction b.2.2

-- A synchronized caller owns a continuation for every later acquisition
-- view and every corresponding vector of return values and dependencies.
def StackRel (ww : WordWidth) (R : Pairing) (base : Nat) (av : View) (fs gs : Rest) :=
  ∀ {s z : ConcState} {t u : ThreadState} {rs ss : List Nat}, Match R s z → t.tid = u.tid → Active t → Active u →
    t.curView = u.curView → t.acqView = u.acqView → t.relView = u.relView → t.storeView = u.storeView → av.le t.acqView →
    t.hwStack = [] → u.hwStack = [] → t.callStack = fs → u.callStack = gs →
    t.stackUsed = base → u.stackUsed = base →
    rs.mapM t.regs.find? = ss.mapM u.regs.find? → rs.map t.deps.get = ss.map u.deps.get →
    Runs (Finished R) (Conc.resume ww s t rs) (Conc.resume ww z u ss)

def Suffix (g : World) (o : Options) (n : Nat) (D : Data) (fs gs : Rest) :=
  D.size ≤ o.limit ∧ ∀ m, m ≤ n → StackRel g.src.wordWidth (Good g o m) D.base D.av fs gs

theorem Suffix.grow {D' : Data} (h : Suffix g o n D fs gs) (le : D.av.le D'.av)
    (base : D'.base = D.base) (bound : D'.size ≤ o.limit) : Suffix g o n D' fs gs := by
  refine ⟨bound,?_⟩
  rw [base]
  intro m mn s z t u rs ss sh tid a b cv av rv sv acq
  exact h.2 m mn sh tid a b cv av rv sv (View.trans le acq)

theorem Suffix.down (h : Suffix g o (n+1) D fs gs) : Suffix g o n D fs gs :=
  ⟨h.1,fun m mn => h.2 m (Nat.le_succ_of_le mn)⟩

def Satisfies (g : World) (o : Options) (n : Nat) (a b : CodeAt) (L B : Nat := 0) :=
  ∀ ⦃m⦄, m ≤ n → ∀ {D t u fs gs}, AtPC g.src.wordWidth D a t fs → AtPC g.src.wordWidth D b u gs → Suffix g o m D fs gs → Grade g o m L B t u

def EntriesOK (g : World) (o : Options) (n : Nat) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Satisfies g o n (Start f) (Start d)

def Hyp (g : World) (o : Options) (n L B k : Nat) (Γ : List Goal) :=
  ∀ ab ∈ Γ, Satisfies g o (if ab.targetPending then n.pred else n) ab.left ab.right
    ((if ab.targetPending then 0 else L) + k) ((if ab.guarded then 0 else B) + k)

/-- A finite derivation reserves k units on each side. At a cut the
continuation pays for its body. A guarded backedge starts a new budget
only for the side which has actually made progress. -/
def Bounded (g : World) (Γ : List Goal) (a b : CodeAt) (k : Nat) :=
  ∀ o n L B, L + k ≤ o.budget → B + k ≤ o.budget →
    EntriesOK g o n → Hyp g o (n+1) L B k Γ → Satisfies g o (n+1) a b L B

def Corr (g : World) (Γ : List Goal) (a b : CodeAt) := ∃ k, Bounded g Γ a b k

variable {Γ : List Goal} {a₁ a₂ b₁ b₂ : CodeAt}

theorem Satisfies.pair {L B : Nat} (h : Satisfies g o n a₁ b₁ L B) (a : AtPC g.src.wordWidth D a₁ t fs) (b : AtPC g.src.wordWidth D b₁ u gs)
    (suf : Suffix g o n D fs gs) (tid : t.tid = u.tid)
    (done : t.completed = u.completed) (joined : t.joined = u.joined) : Pair (Grade g o n L B) t u := by
  refine ⟨tid,done,joined,a.cv.trans b.cv.symm,?_⟩
  intro act as
  clear act tid done joined
  induction as generalizing D t u with
  | nil => exact h (Nat.le_refl _) a b suf
  | cons v as ih =>
    exact ih ⟨a.toReal.acquire v,a.pc⟩ ⟨b.toReal.acquire v,b.pc⟩ (suf.grow (View.left _ _) rfl suf.1)

theorem Satisfies.down (h : Satisfies g o (n+1) a₁ b₁ L B) : Satisfies g o n a₁ b₁ L B :=
  fun {_} le => h (Nat.le_succ_of_le le)

theorem EntriesOK.down (h : EntriesOK g o (n+1)) : EntriesOK g o n := by
  intro i f get
  obtain ⟨d,x,y,r⟩ := h _ _ get
  exact ⟨d,x,y,r.down⟩

variable {k₀ : Nat}

theorem Satisfies.relax {i j : Nat} (h : Satisfies g o n a₁ b₁ L B)
    (l : i ≤ L) (r : j ≤ B) : Satisfies g o n a₁ b₁ i j :=
  fun {_} le {_ _ _ _ _} a b suf => Grade.relax (h le a b suf) l r

theorem Hyp.down (h : Hyp g o (n+1) L B k₀ Γ) : Hyp g o n L B k₀ Γ :=
  fun i m {_} le => h i m (Nat.le_trans le (by
    cases i.targetPending
    · exact Nat.le_succ _
    · exact Nat.pred_le _))

theorem Hyp.mono {l r j : Nat} (h : Hyp g o n L B k₀ Γ)
    (a : j ≤ k₀) (b : l + j ≤ L + k₀) (c : r + j ≤ B + k₀) : Hyp g o n l r j Γ := by
  intro i m
  exact (h i m).relax (by split <;> omega) (by split <;> omega)

theorem Hyp.left (h : Hyp g o n L B (k₀+1) Γ) : Hyp g o n (L+1) 0 k₀ (unlock Γ) := by
  intro i m
  obtain ⟨j,mem,rfl⟩ := mem_map_elim m
  apply (h j mem).relax
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega

theorem Hyp.right (h : Hyp g o (n+1) L B (k₀+1) Γ) : Hyp g o n 0 (B+1) k₀ (advanceTarget Γ) := by
  intro i m
  obtain ⟨j,mem,rfl⟩ := mem_map_elim m
  have sat : Satisfies g o n j.left j.right
      ((if j.targetPending then 0 else L) + (k₀+1)) ((if j.guarded then 0 else B) + (k₀+1)) :=
    fun {_} le => h j mem (Nat.le_trans le (by cases j.targetPending <;> simp))
  apply sat.relax
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega

theorem Bounded.mono {j} (h : Bounded g Γ a₁ b₁ k₀) (le : k₀ ≤ j) :
    Bounded g Γ a₁ b₁ j :=
  fun o n L B l r e hyp => h o n L B (by omega) (by omega) e (hyp.mono le (by omega) (by omega))

theorem zeroSat : Satisfies g o 0 a₁ b₁ L B := by
  intro m le D t u fs gs a b suf
  cases Nat.eq_zero_of_le_zero le
  trivial

theorem later {k} (tail : Bounded g (unlock Γ) a₁ b₁ k) (entries : EntriesOK g o n)
    (hyp : Hyp g o (n+1) L B k₀ Γ) (small : k ≤ k₀) (room : L + k₀ ≤ o.budget) :
    Satisfies g o n a₁ b₁ := by
  cases n with
  | zero => exact zeroSat
  | succ n =>
    apply tail o n 0 0 (by omega) (by omega) entries.down
    intro i m
    obtain ⟨j,mem,rfl⟩ := mem_map_elim m
    apply (hyp.down j mem).relax
    · dsimp only; split <;> omega
    · dsimp only; split <;> omega

theorem liftSat (prev : Satisfies g o n a₁ b₁ L B)
    (step : ∀ {D t u fs gs s z c}, AtPC g.src.wordWidth D a₁ t fs → AtPC g.src.wordWidth D b₁ u gs →
      Suffix g o (n+1) D fs gs → Pick g o (Good g o n) s z t u c → Win g o (Grade g o n) L B s z c) :
    Satisfies g o (n+1) a₁ b₁ L B := by
  intro m le D t u fs gs ht hu suf
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst m
    exact ⟨prev (Nat.le_refl _) ht hu suf.down,step ht hu suf⟩
  exact prev (Nat.le_of_lt_succ lt) ht hu suf

theorem build (step : ∀ {o n L B D t u fs gs s z c}, L + k₀ ≤ o.budget → B + k₀ ≤ o.budget → EntriesOK g o n → Hyp g o (n+1) L B k₀ Γ →
    AtPC g.src.wordWidth D a₁ t fs → AtPC g.src.wordWidth D b₁ u gs → Suffix g o (n+1) D fs gs →
    Pick g o (Good g o n) s z t u c → Win g o (Grade g o n) L B s z c) : Bounded g Γ a₁ b₁ k₀ := by
  intro o n L B hl hr entries hyp
  induction n with
  | zero => exact liftSat zeroSat (step hl hr entries hyp)
  | succ n ih => exact liftSat (ih entries.down hyp.down) (step hl hr entries hyp)

theorem skipLeft (st : Silent g.src g.left a₁ a₂ n) (tail : Corr g (unlock Γ) a₂ b₁) :
    Corr g Γ a₁ b₁ := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o m debtL debtR D t u fs gs s z c capL capR entries hyp ht hu suf pick
  obtain ⟨ft,v,act,ty,same,hv,_,silent,ch,run⟩ := st.run ht pick.left
  have ad := ch s c (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left
  obtain ⟨r,ev,step,safe⟩ := pick.safe.next ad
  have h := step
  change stepConc g.src g.left o.mm o.ext (o.bound g.src.wordWidth) s c = _ at h
  rw [enabled ad pick.src ty,run] at h
  by_cases lt : n ≠ 0 ∧ D.size + n > (o.bound g.src.wordWidth)
  · rw [ite_eq_left lt] at h
    cases h
    left
    unfold Stop
    split
    · rename_i eq
      have over := lt.2
      unfold Options.bound at over
      rw [ite_eq_left eq] at over
      exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add suf.1 st.bound) over)
    exact Execution.quietHit ad step rfl
  rw [ite_eq_right lt] at h
  cases h
  have sat := tail o m (debtL+1) 0 (by omega) (by omega) entries hyp.left
  have pair := (sat.down.relax (Nat.zero_le _) (Nat.zero_le _)).pair hv hu suf.down (same.1.trans (pick.tid.trans pick.tid'.symm))
    (same.2.1.trans (pick.left.1.trans pick.right.1.symm))
    (same.2.2.trans (pick.left.2.trans pick.right.2.symm))
  have next : Pick g o (Good g o m) (install s c.tid v) z v u c :=
    ⟨safe,pick.rel.pcLeft pick.dst pair,SortedMap.find?_insert_same ..,pick.dst,
      same.1.trans pick.tid,pick.tid',⟨same.2.1.trans pick.left.1,same.2.2.trans pick.left.2⟩,
      pick.right,pick.ad,pick.col,pick.col'⟩
  -- A source-only step spends no target index.
  rcases (sat (Nat.le_refl _) hv hu suf).2 next with stop | ⟨_,_,_,⟨i,le,steps,_⟩,sf,act,rel,ne⟩
  · left
    unfold Stop at stop ⊢
    split at stop <;> rename_i eq
    · rw [ite_eq_left eq]; exact stop
    rw [ite_eq_right eq]; exact (Execution.Path.silent (a := g.A o) (tr := []) ad step silent .nil).prependOverflow stop
  refine .inr ⟨_,_,_,⟨i+1,by omega,?_,fun eq => nomatch eq⟩,sf,act,rel,ne⟩
  rw [List.replicate_succ]
  exact steps.silent ad step silent

theorem skipRight (st : Silent g.dst g.right b₁ b₂ 0)
    (tail : Corr g (advanceTarget Γ) a₁ b₂) : Corr g Γ a₁ b₁ := by
  obtain ⟨k,tail⟩ := tail
  refine ⟨k+1,?_⟩
  apply build
  intro o n L B D t u fs gs s z c capL capR entries hyp ht hu suf pick
  have post : Satisfies g o n a₁ b₂ 0 (B+1) := by
    cases n with
    | zero => exact zeroSat
    | succ n => exact tail o n 0 (B+1) (by omega) (by omega) entries.down hyp.right
  obtain ⟨ft,v,act,ty,same,hv,ne,silent,_,run⟩ := st.run (D := D) (t := u) (fs := gs) (by rw [← g.width]; exact hu) pick.right
  rw [← g.width] at hv
  have pair := post.pair ht hv suf.down
    (pick.tid.trans (same.1.trans pick.tid').symm)
    (pick.left.1.trans (same.2.1.trans pick.right.1).symm)
    (pick.left.2.trans (same.2.2.trans pick.right.2).symm)
  refine .inr ⟨s,install z c.tid v,⟨c.tid,act⟩,
    ⟨0,Nat.zero_le _,Execution.Path.empty silent,fun _ => ⟨by omega,rfl,_,_,pick.src,rfl,pair⟩⟩,
    pick.safe,?_,pick.rel.pcRight pick.src (pair.weaken (fun h => Grade.relax h (Nat.zero_le _) (Nat.zero_le _))),ne⟩
  change stepConc g.dst g.right o.mm o.ext o.limit z c = _
  rw [enabled pick.ad pick.dst ty,run,ite_eq_right (fun k => k.1 rfl)]

theorem Pick.choice (h : Pick g o R s z t u c)
    (trivialStep : ∀ (s : ConcState) (c : SchedChoice), s.status = .running →
      s.threads.find? c.tid = some t → t.tid = c.tid → Active t → AdmissibleChoice g.src s c) :
    AdmissibleChoice g.src s c :=
  trivialStep s c (h.rel.status.trans h.ad.1) h.src h.tid h.left

theorem Pick.sync {ft ft'} (pick : Pick g o (Good g o n) s z t u c)
    (lt : g.left.get t.funcId = some ft) (rt : g.right.get u.funcId = some ft')
    (ad : AdmissibleChoice g.src s c)
    (sim : ∀ v w act, Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c = some (v,w,act) →
      ∃ v' w' act', Conc.transition g.dst ft' o.mm o.ext o.limit z u c = some (v',w',act') ∧
        Match (Good g o n) v v' ∧ Pair (Good g o n) w w' ∧ act' ≠ .stackOverflow ∧ observeAction act = observeAction act') : Win g o (Grade g o n) L B s z c := by
  obtain ⟨r,ev,step,safe⟩ := pick.safe.next ad
  have h := step
  change stepConc g.src g.left o.mm o.ext (o.bound g.src.wordWidth) s c = _ at h
  rw [enabled ad pick.src lt] at h
  split at h <;> try cases h
  rename_i tr
  obtain ⟨v',w',act',run,rel,pair,ne,obs⟩ := sim _ _ _ tr
  refine .inr ⟨_,install v' c.tid w',⟨c.tid,act'⟩,⟨1,Nat.succ_le_succ (Nat.zero_le _),Execution.Path.single ad step obs,fun e => nomatch e⟩,safe,?_,rel.put _ pair,ne⟩
  change stepConc g.dst g.right o.mm o.ext o.limit z c = _
  rw [enabled pick.ad pick.dst rt,run]


/-! ## Corresponding register reads and writes -/

def Reads (x y : Point) (rs ss : List Nat) :=
  ∃ js, rs.mapM (fun d => x.file.lookup d) = some js ∧
    ss.mapM (fun d => y.file.lookup d) = some js

def testReads (x y : Point) (rs ss) : Check (Reads x y rs ss) :=
  match h : rs.mapM (fun d => x.file.lookup d) with
  | none => reject
  | some js =>
    if eq : ss.mapM (fun d => y.file.lookup d) = some js then accept ⟨_,h,eq⟩ else reject

variable {ss : List Nat} {ft' : FuncTypes}

theorem Reads.same (h : Reads x y rs ss) (a : Real ww D x t fs) (b : Real ww D y u gs) :
    rs.mapM t.regs.find? = ss.mapM u.regs.find? := by
  obtain ⟨_,r,s⟩ := h
  exact (a.regs.read r).trans (b.regs.read s).symm

theorem Reads.uncons (h : Reads x y (i::rs) (j::ss)) (a : Real ww D x t fs) (b : Real ww D y u gs) :
    t.regs.find? i = u.regs.find? j ∧ Reads x y rs ss := by
  obtain ⟨_,r,s⟩ := h
  rw [Verify.mapM_cons] at r s
  obtain ⟨_,ri,r⟩ := option_bind_some r
  obtain ⟨_,rr,r⟩ := option_bind_some r
  obtain ⟨_,sj,s⟩ := option_bind_some s
  obtain ⟨_,sr,s⟩ := option_bind_some s
  cases r; cases s
  exact ⟨(a.regs.get ri).trans (b.regs.get sj).symm,_,rr,sr⟩

theorem Reads.length (h : Reads x y rs ss) : rs.length = ss.length := by
  obtain ⟨_,r,s⟩ := h
  have eq {a : File} {rs js : List Nat} (q : rs.mapM (fun d => a.lookup d) = some js) :
      rs.length = js.length := by
    induction rs generalizing js with
    | nil => cases q; rfl
    | cons i rs ih =>
      rw [Verify.mapM_cons] at q
      obtain ⟨_,_,q⟩ := option_bind_some q
      obtain ⟨_,tail,q⟩ := option_bind_some q
      cases q; exact congrArg Nat.succ (ih tail)
  exact (eq r).trans (eq s).symm

def stripFeat : PureOp → PureOp
  | .simd op _ => .simd op []
  | op => op

def width (ft : FuncTypes) (op : PureOp) (rs : List Nat) :=
  match op,rs with
  | .alu _,r::_ => ft.valTy r
  | _,_ => none

-- Eliminate both operand lists at once. Each cons exposes exactly one
-- equality of register reads, including for ill-shaped instructions.
inductive Operands (t u : ThreadState) : List Nat → List Nat → Prop where
  | nil : Operands t u [] []
  | cons {a b : Nat} {as bs : List Nat} : t.regs.find? a = u.regs.find? b → Operands t u as bs →
      Operands t u (a::as) (b::bs)

theorem Reads.operands (read : Reads x y rs ss) (a : Real ww D x t fs) (b : Real ww D y u gs) :
    Operands t u rs ss := by
  have len := read.length
  induction rs generalizing ss with
  | nil => cases ss with
    | nil => exact .nil
    | cons => cases len
  | cons i rs ih =>
    cases ss with
    | nil => cases len
    | cons j ss =>
      obtain ⟨eq,tail⟩ := read.uncons a b
      exact .cons eq (ih tail (Nat.succ.inj len))

theorem evalEq {op op'} (a : Real ww D x t fs) (b : Real ww D y u gs) (read : Reads x y rs ss)
    (same : stripFeat op = stripFeat op') (ty : width ft op rs = width ft' op' ss) (raw) :
    Conc.evalPure ww ft raw t rs op = Conc.evalPure ww ft' raw u ss op' := by
  have canonical (ft t rs op) :
      Conc.evalPure ww ft raw t rs op = Conc.evalPure ww ft raw t rs (stripFeat op) := by
    cases op <;> rfl
  rw [canonical ft,canonical ft',same]
  have wd : width ft (stripFeat op') rs = width ft' (stripFeat op') ss := by
    have strip (ft op rs) : width ft (stripFeat op) rs = width ft op rs := by cases op <;> rfl
    rw [strip ft',← same,strip]; exact ty
  generalize stripFeat op' = k at wd ⊢
  have args := read.operands a b
  cases k with
  | simd => rw [Conc.evalPure,Conc.evalPure,read.same a b]
  | const => cases args <;> rfl
  | toWord | unop | ptrAddr =>
    cases args with
    | nil => rfl
    | cons r tail =>
      cases tail with
      | cons => rfl
      | nil =>
        dsimp only [Conc.evalPure,ThreadState.word,ThreadState.ptr]
        rw [r]
  | alu | divNz | ptrEq =>
    cases args with
    | nil => rfl
    | @cons i j _ _ r tail =>
      cases tail with
      | nil => rfl
      | cons r' rest =>
        cases rest with
        | cons => rfl
        | nil =>
          dsimp only [Conc.evalPure,ThreadState.word,ThreadState.ptr]
          rw [r,r']
          try rw [show ft.valTy i = ft'.valTy j from wd]
  | select =>
    cases args with
    | nil => rfl
    | cons r tail =>
      cases tail with
      | nil => rfl
      | cons r' rest =>
        cases rest with
        | nil => rfl
        | cons r'' last =>
          cases last with
          | cons => rfl
          | nil =>
            dsimp only [Conc.evalPure,ThreadState.word]
            rw [r,r',r'']

def many (x : Point) : List Nat → Point
  | [] => x
  | d::ds => many (x.write d) ds

def Data.bind (D : Data) : List RawVal → List View → Data
  | v::vs,a::as => (D.push v a).bind vs as
  | _,_ => D

theorem Data.bindInfo (D : Data) (vs as) : (D.bind vs as).size = D.size ∧
    (D.bind vs as).base = D.base ∧ (D.bind vs as).av = D.av := by
  induction vs generalizing D as with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    cases as with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a as => exact ih _ _

theorem Suffix.bind (h : Suffix g o n D fs gs) (vs as) : Suffix g o n (D.bind vs as) fs gs := by
  obtain ⟨size,base,av⟩ := D.bindInfo vs as
  exact h.grow (by rw [av]; exact View.refl _) base (by rw [size]; exact h.1)

theorem Real.returned {vs : List RawVal} (h : Real ww D x t fs) (src : RegDep t.acqView)
    (len : ds.length = vs.length) (len' : ds.length = rs.length) :
    Real ww (D.bind vs (rs.map src.get)) (many x ds)
      {t with regs := Output.writes t.regs ds vs, deps := Output.returned src t.deps ds rs} fs := by
  induction ds generalizing x t D vs rs with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      cases rs with
      | nil => cases len'
      | cons i rs =>
        have a := h.raise v (src.get i)
        have mid : Real ww (D.push v (src.get i)) (x.write d)
            {t with regs := t.regs.insert d v, deps := t.deps.set d (src.get i) (src.get_le i)} fs :=
          ⟨a.id,a.regs.putVal d 0,a.deps.putVal d 0 (src.get_le i) rfl,a.cv,a.av,a.rv,a.sv,
           a.jumps,a.loop,a.hw,a.frames,a.flat,a.used⟩
        exact ih mid src (Nat.succ.inj len) (Nat.succ.inj len')

def Data.sets (D : Data) (vs : List RawVal) := D.bind vs (vs.map fun _ => .empty)

theorem Real.bind {vs} (h : Real ww D x t fs) (len : ds.length = vs.length) :
    Real ww (D.sets vs) (many x ds)
      {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds} fs := by
  induction ds generalizing x t D vs with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs => exact ih (h.set d v) (Nat.succ.inj len)

structure Both (g : World) (o : Options) (n : Nat) (x y : Point) (t u : ThreadState) : Prop where
  tid : t.tid = u.tid
  done : t.completed = u.completed
  joined : t.joined = u.joined
  real : ∃ D fs gs, Real g.src.wordWidth D x t fs ∧ Real g.src.wordWidth D y u gs ∧ Suffix g o n D fs gs

structure Along (g : World) (o : Options) (n : Nat) (e f : Expr) (x y : Point) (t u : ThreadState)
    : Prop extends Both g o n x y t u where
  left : t.expr = e
  right : u.expr = f

variable {v w : ThreadState} {ds' : List Nat}

theorem Along.finish (h : Along g o n e f x y t u) (sat : Satisfies g o n (x,e) (y,f)) :
    Pair (Good g o n) t u := by
  obtain ⟨_,_,_,a,b,suf⟩ := h.real
  exact sat.pair ⟨a,h.left⟩ ⟨b,h.right⟩ suf h.tid h.done h.joined

theorem Along.pc (h : Along g o n e f x y t u) (i j) :
    Along g o n i j x y {t with expr := i} {u with expr := j} := by
  obtain ⟨D,_,_,a,b,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,D,_,_,a.pc _,b.pc _,suf⟩,rfl,rfl⟩

theorem Along.view (h : Along g o n e f x y t u) : t.curView = u.curView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.cv.trans b.cv.symm

theorem Along.acq (h : Along g o n e f x y t u) : t.acqView = u.acqView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.av.trans b.av.symm

theorem Along.rel (h : Along g o n e f x y t u) : t.relView = u.relView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.rv.trans b.rv.symm

theorem Along.read (h : Along g o n e f x y t u) (r : Reads x y rs ss) :
    rs.mapM t.regs.find? = ss.mapM u.regs.find? := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact r.same a b

theorem Along.deps (h : Along g o n e f x y t u) (r : Reads x y rs ss) :
    rs.map t.deps.get = ss.map u.deps.get := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  obtain ⟨_,l,r⟩ := r
  exact (a.deps.read l).trans (b.deps.read r).symm

theorem Along.get (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) :
    t.regs.find? i = u.regs.find? j := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact (r.uncons a b).1

theorem Along.dependency (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) :
    t.deps.get i = u.deps.get j := (List.cons.inj (h.deps r)).1

theorem Along.eff (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) :
    t.effView i = u.effView j := by rw [ThreadState.effView,ThreadState.effView,h.view,h.dependency r]

theorem Along.ptr (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) :
    t.ptr i = u.ptr j := by rw [ThreadState.ptr,ThreadState.ptr,h.get r]

theorem Along.word (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) :
    t.word i = u.word j := by rw [ThreadState.word,ThreadState.word,h.get r]

theorem Along.nat (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) :
    t.nat i = u.nat j := by rw [ThreadState.nat,ThreadState.nat,h.word r]

theorem Along.addr (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) (raw) :
    Conc.address raw t i = Conc.address raw u j := by unfold Conc.address; rw [h.ptr r]

theorem Along.acquire (h : Along g o n e f x y t u) (v) :
    Along g o n e f x y (t.acquire v) (u.acquire v) := by
  obtain ⟨_,_,_,a,b,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.acquire v,b.acquire v,
    suf.grow (View.left _ _) rfl suf.1⟩,h.left,h.right⟩

theorem Along.stores (h : Along g o n e f x y t u) : t.storeView = u.storeView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  exact a.sv.trans b.sv.symm

theorem Along.advance (h : Along g o n e f x y t u) (v) :
    Along g o n e f x y (t.advance v) (u.advance v) := by
  obtain ⟨D,_,_,a,b,suf⟩ := (h.acquire v).real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv.join v,sv := D.sv,rv := D.rv},_,_,
    ⟨a.id,a.regs,a.deps,congrArg (·.join v) a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,congrArg (·.join v) b.cv,b.av,b.rv,b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    suf⟩,h.left,h.right⟩

theorem Along.wrote (h : Along g o n e f x y t u) (v) :
    Along g o n e f x y (t.wrote v) (u.wrote v) := by
  obtain ⟨D,_,_,a,b,suf⟩ := (h.advance v).real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv,sv := D.sv.join v,rv := D.rv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,a.rv,congrArg (·.join v) a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,b.rv,congrArg (·.join v) b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    suf⟩,h.left,h.right⟩

theorem Along.releaseStores (h : Along g o n e f x y t u) :
    Along g o n e f x y {t with relView := t.relView.join t.storeView} {u with relView := u.relView.join u.storeView} := by
  obtain ⟨D,_,_,a,b,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv,sv := D.sv,rv := D.rv.join D.sv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,(by have eq := congr (congrArg View.join a.rv) a.sv; exact eq),a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,(by have eq := congr (congrArg View.join b.rv) b.sv; exact eq),b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    suf⟩,h.left,h.right⟩

theorem Along.set (h : Along g o n e f x y t u) (d d' v) :
    Along g o n e f (x.write d) (y.write d') (t.set d v) (u.set d' v) := by
  obtain ⟨_,_,_,a,b,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.set _ _,b.set _ _,suf⟩,h.left,h.right⟩

theorem Along.number (h : Along g o n e f x y t u) (d d' v) :
    Along g o n e f (x.write d) (y.write d') (t.number d v) (u.number d' v) :=
  h.set _ _ _

theorem Along.derive (h : Along g o n e f x y t u) (d d' v) (eq : t.deps.joinDeps rs = u.deps.joinDeps ss) :
    Along g o n e f (x.write d) (y.write d') (t.derived d v rs) (u.derived d' v ss) := by
  obtain ⟨_,_,_,a,b,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.derive _ _ _ eq,b.derive _ _ _ rfl,suf⟩,h.left,h.right⟩

theorem Along.bind (h : Along g o n e f x y t u) (len : ds.length = ds'.length) (vs) :
    Runs (Along g o n e f (many x ds) (many y ds')) (t.bindVals ds vs) (u.bindVals ds' vs) := by
  intro v hit
  have l : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := len.symm.trans l
  rw [Output.bindVals _ l] at hit
  cases hit
  obtain ⟨_,_,_,a,b,suf⟩ := h.real
  exact ⟨_,Output.bindVals _ l',⟨h.tid,h.done,h.joined,_,_,_,a.bind l,b.bind l',
    suf.bind _ _⟩,h.left,h.right⟩

theorem Match.memory (h : Match R s z) (heap) : Match R {s with heap} {z with heap} :=
  ⟨h.status,rfl,h.caps,h.tid,h.nextAddr,h.threads⟩

theorem Match.stop (h : Match R s z) (status) : Match R {s with status} {z with status} :=
  ⟨rfl,h.heap,h.caps,h.tid,h.nextAddr,h.threads⟩

theorem emptyStack : StackRel ww R 0 av [] [] := by
  intro s z t u rs ss h tid a b cv _ _ _ _ hw hw' l r _ _ vals _
  unfold Conc.resume
  rw [hw,hw',l,r,vals,tid]
  apply Runs.same
  intro _
  apply Runs.same
  intro _
  exact Runs.pure ⟨h.stop _,⟨rfl,rfl,a.2.trans b.2.symm,cv,fun act => nomatch act.1⟩,(fun bad => nomatch bad),rfl⟩


/-! ## Synchronous calls, returns and tail transfers -/

theorem Real.base (a : Real ww D x t fs) (xs : x.stack = []) (hw : t.hwStack = []) :
    t.stackUsed = D.base := by
  have flat := a.flat
  rw [xs,hw] at flat
  rw [a.used,Data.size,← flat,xs,List.length_nil,Nat.zero_mul]; rfl

theorem retCorr {cs w cs' w'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (l : x.scope.hwDepth = 0) (r : y.scope.hwDepth = 0) (reads : Reads x y rs ss) :
    Corr g Γ (x,.ret rs cs w) (y,.ret ss cs' w') := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR _ _ ht hu suf pick
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc rfl))
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  have h : Along g o n _ _ x y t u := ⟨⟨pick.tid.trans pick.tid'.symm,
    pick.left.1.trans pick.right.1.symm,pick.left.2.trans pick.right.2.symm,
    D,fs,gs,ht.toReal,hu.toReal,suf.down⟩,ht.pc,hu.pc⟩
  have a := ht.toReal.empty l
  have b := hu.toReal.empty r
  obtain ⟨⟨_,_,_⟩,run,out⟩ := suf.2 n (Nat.le_succ _) pick.rel h.tid pick.left pick.right
    h.view h.acq h.rel h.stores (by rw [ht.av]; exact View.refl _) a b (ht.toReal.rest xs) (hu.toReal.rest ys)
    (ht.toReal.base xs a) (hu.toReal.base ys b) (h.read reads) (h.deps reads) _ tr
  rw [g.width] at run
  exact ⟨_,_,_,run,out⟩

def save (t : ThreadState) (ds : List Nat) (e : Expr) : ConcFrame :=
  ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,t.loopTarget,t.hwStack,ds,e⟩

def reset (ww : WordWidth) (t v : ThreadState) (e : Expr) : ThreadState :=
  {v with
    funcId := t.funcId,frameId := t.frameId,expr := e,regs := t.regs,
    joins := t.joins,joinLoops := t.joinLoops,loopTarget := t.loopTarget,hwStack := t.hwStack,
    stackUsed := v.stackUsed-callFrameOverhead ww,callStack := t.callStack,
    acqView := v.acqView.join t.acqView,deps := t.deps.grow (View.right _ _)}

def restored (ww : WordWidth) (t v : ThreadState) (e : Expr) (ds rs : List Nat) (vs : List RawVal) :=
  {reset ww t v e with
    regs := Output.writes t.regs ds vs,
    deps := Output.returned (v.deps.grow (View.left _ t.acqView))
      (t.deps.grow (View.right _ _)) ds rs}

theorem restoreEq (ww : WordWidth) (stack : v.callStack = save t ds e :: t.callStack)
    (hw : v.hwStack = []) {vs} (vals : rs.mapM v.regs.find? = some vs) :
    Conc.resume ww s v rs = if ds.length = vs.length then some (s,restored ww t v e ds rs vs,.ret) else none := by
  unfold Conc.resume
  rw [hw,vals,stack]
  dsimp only [save,Option.bind_eq_bind,Option.bind_some]
  split
  · rename_i len
    rw [Output.bindVals _ len]; rfl
  rename_i ne
  have eq : (ds.length == vs.length) = false := Bool.eq_false_iff.mpr (fun h => ne (Nat.beq_eq.mp h))
  unfold ThreadState.bindVals
  rw [eq]; rfl

theorem Real.restore (a : Real ww D x t fs) (xs : x.stack = []) (le : D.av.le v.acqView)
    (size : v.stackUsed = D.size + callFrameOverhead ww) {vs}
    (len : ds.length = vs.length) (len' : ds.length = rs.length) (e) :
    AtPC ww (({D with cv := v.curView,av := v.acqView,rv := v.relView,sv := v.storeView} : Data).bind
      vs (rs.map v.deps.get)) (many x ds,e) (restored ww t v e ds rs vs) fs := by
  have mid : Real ww {D with cv := v.curView,av := v.acqView,rv := v.relView,sv := v.storeView} x (reset ww t v e) fs := by
    refine ⟨a.id,a.regs,a.deps,rfl,?_,rfl,rfl,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl le,a.flat,?_⟩
    · change v.acqView.join t.acqView = v.acqView
      rw [a.av,View.absorb le]
    change v.stackUsed - _ = D.size + x.stack.length * _
    rw [size,Nat.add_sub_cancel,xs,List.length_nil,Nat.zero_mul]; rfl
  exact ⟨mid.returned (v.deps.grow (View.left _ t.acqView)) len len',rfl⟩

theorem readSize {α β : Type} {l : List α} {fn : α → Option β} {vals}
    (hit : l.mapM fn = some vals) : l.length = vals.length := by
  induction l generalizing vals with
  | nil => cases hit; rfl
  | cons i rs ih =>
    rw [Verify.mapM_cons] at hit
    obtain ⟨_,_,hit⟩ := option_bind_some hit
    obtain ⟨_,tail,hit⟩ := option_bind_some hit
    cases hit
    exact congrArg Nat.succ (ih tail)

theorem stackCons (a : Real g.src.wordWidth D x t fs) (b : Real g.src.wordWidth D y u gs) (suf : Suffix g o n D fs gs)
    (xs : x.stack = []) (ys : y.stack = []) (len : ds.length = ds'.length)
    (sat : Satisfies g o n (many x ds,e) (many y ds',f)) :
    StackRel g.src.wordWidth (Good g o n) (D.size + callFrameOverhead g.src.wordWidth) D.av
      (save t ds e :: t.callStack) (save u ds' f :: u.callStack) := by
  intro s z v w rs ss sh tid l r cv acq rv sv le hw hw' st st' used used' vals deps
  intro out run
  cases hit : rs.mapM v.regs.find? with
  | none => unfold Conc.resume at run; rw [hw,hit] at run; cases run
  | some vs =>
    rw [restoreEq g.src.wordWidth st hw hit] at run
    split at run
    · rename_i size
      cases run
      have size' := len.symm.trans size
      have lenRs := readSize hit
      have eq := congrArg List.length deps
      rw [List.length_map,List.length_map] at eq
      have x' := a.restore xs le used size (size.trans lenRs.symm) e
      have y' := b.restore ys (by rw [← acq]; exact le) used' size' ((size'.trans lenRs.symm).trans eq) f
      rw [deps,cv,acq,rv,sv] at x'
      have post : Suffix g o n {D with cv := w.curView,av := w.acqView,rv := w.relView,sv := w.storeView} fs gs :=
        suf.grow (by rw [← acq]; exact le) rfl suf.1
      rw [restoreEq g.src.wordWidth st' hw' (vals.symm.trans hit),ite_eq_left size']
      exact ⟨_,rfl,sh,sat.pair x' y' (post.bind _ _) tid (l.1.trans r.1.symm)
        (l.2.trans r.2.symm),(fun bad => nomatch bad),rfl⟩
    cases run

def valuation : List RawVal → Valuation
  | [] => fun _ => .zeroSlot
  | v::vs => pushVal v (valuation vs)

theorem symbolVals (vs : List RawVal) : (symbols vs.length).map (valuation vs) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,symbolsNext,List.map_cons,List.map_map]
    exact congrArg (v :: ·) ih

theorem startBoth {vs f d k} (run : Conc.startThread k f vs = some t)
    (same : d.paramVals = f.paramVals) : ∃ u, Conc.startThread k d vs = some u := by
  unfold Conc.startThread at run ⊢
  obtain ⟨_,gd,_⟩ := option_bind_some run
  rw [same]
  exact ⟨_,Output.bindVals _ (Nat.beq_eq.mp (passed gd))⟩

def values {α} (fallback : α) : List α → Nat → α
  | [] => fun _ => fallback
  | x::xs => fun | 0 => x | i+1 => values fallback xs i

theorem symbolMap {α} (a : α) (xs : List α) : (symbols xs.length).map (values a xs) = xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,symbolsNext,List.map_cons,List.map_map]
    exact congrArg (v :: ·) ih

theorem assignMem (mem : (assign a ds js).lookup i = some j) : a.lookup i = some j ∨ (i,j) ∈ ds.zip js := by
  induction ds generalizing a js with
  | nil => exact .inl mem
  | cons d ds ih =>
    cases js with
    | nil => exact .inl mem
    | cons k ks =>
      rcases ih (a := put a d k) (js := ks) mem with m | m
      · unfold put at m
        by_cases eq : i = d
        · subst i; rw [File.setSame] at m; cases m; exact .inr (.head _)
        rw [File.setOther _ _ eq] at m
        exact .inl m
      exact .inr (.tail _ m)

theorem startDeps (ps : List Nat) (f : Nat → View) (eq : ∀ i, dep.get i = f i) :
    DepHolds (values View.empty (ps.map f)) (assign .empty ps (symbols ps.length)) dep := by
  intro i j m
  have aux {δ : Nat → View} {a b : List Nat} (hit : (i,j) ∈ a.zip b) (same : a.map f = b.map δ) : f i = δ j := by
    induction a generalizing b with
    | nil => cases hit
    | cons r rs ih =>
      cases b with
      | nil => cases hit
      | cons k ks =>
        cases hit with
        | head => exact (List.cons.inj same).1
        | tail _ m => exact ih m (List.cons.inj same).2
  rw [eq]
  apply aux ((assignMem m).resolve_left (by intro h; rw [File.emptyLookup] at h; cases h))
  have h := symbolMap View.empty (ps.map f)
  rw [List.length_map] at h; exact h.symm

def resumeAt (t : ThreadState) (fs : Rest) (base : Nat) (cv av rv : View) (sv : {v : View // v.le cv}) (d : RegDep av) (fid next : Nat) :=
  {t with frameId := fid, nextFrameId := next,callStack := fs,stackUsed := base,curView := cv,acqView := av,deps := d,relView := rv,storeView := sv.val,storeBound := sv.property}

theorem started (ww : WordWidth) {vs fn k} (run : Conc.startThread k fn vs = some t)
    (fs base cv av rv fid next) (sv : {v : View // v.le cv}) (d : RegDep av) (f : Nat → View) (eq : ∀ i, d.get i = f i) :
    AtPC ww ⟨valuation vs,values .empty ((fn.paramVals.map Prod.fst).map f),cv,av,rv,sv.val,[],base⟩
      (Start fn) (resumeAt t fs base cv av rv sv d fid next) fs := by
  unfold Conc.startThread at run
  have len : (fn.paramVals.map Prod.fst).length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some run
    exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ len] at run
  cases run
  refine ⟨⟨rfl,?_,?_,rfl,rfl,rfl,rfl,?_,rfl,rfl,.nil,rfl,by rw [show (Start fn).1.stack = [] by rfl,List.length_nil,Nat.zero_mul]; rfl⟩,rfl⟩
  · have eq : fn.paramVals.length = vs.length := (List.length_map ..).symm.trans len
    have h := Holds.write (a := .empty) (r := .empty) (ν := valuation vs)
      (by intro i j m; rw [File.emptyLookup] at m; cases m) (fn.paramVals.map Prod.fst) (symbols fn.paramVals.length)
    rw [eq,symbolVals,← eq] at h; exact h
  · have h := startDeps (fn.paramVals.map Prod.fst) f eq
    rw [List.length_map] at h; exact h
  · intro i z hit; change Verify.Table.nil.get i = _ at hit; rw [Index.nilGet] at hit; cases hit

theorem startInfo {vs fn k} (run : Conc.startThread k fn vs = some t) :
    t.tid = k ∧ Active t ∧ t.callStack = [] ∧ t.stackUsed = 0 ∧
    t.curView = .empty ∧ t.acqView = .empty ∧ t.relView = .empty := by
  unfold Conc.startThread at run
  have len : (fn.paramVals.map Prod.fst).length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some run
    exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ len] at run
  cases run
  exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem startPair (fid next fid' next' : Nat) {vs fn fn' k k' cv av rv av' cv' rv' base}
    (l : Conc.startThread k fn vs = some t) (r : Conc.startThread k' fn' vs = some u)
    (same : fn'.paramVals = fn.paramVals) (tid : k = k')
    (dep : RegDep av) (dep' : RegDep av') (eq : ∀ i, dep.get i = dep'.get i)
    (ec : cv = cv') (ea : av = av') (er : rv = rv')
    (sv : {v : View // v.le cv}) (sv' : {v : View // v.le cv'}) (es : sv.val = sv'.val)
    (size : base ≤ o.limit) (stack : ∀ m, m ≤ n → StackRel g.src.wordWidth (Good g o m) base av fs gs)
    (sat : Satisfies g o n (Start fn) (Start fn')) :
    Pair (Good g o n) (resumeAt t fs base cv av rv sv dep fid next) (resumeAt u gs base cv' av' rv' sv' dep' fid' next') := by
  subst cv' av' rv'
  have eqs := Subtype.ext es
  subst sv'
  have a := started g.src.wordWidth l fs base cv av rv fid next sv dep dep'.get eq
  have b := started g.src.wordWidth r gs base cv av rv fid' next' sv dep' dep'.get (fun _ => rfl)
  rw [same] at b
  obtain ⟨i,act,_⟩ := startInfo l
  obtain ⟨j,act',_⟩ := startInfo r
  exact sat.pair a b ⟨size,stack⟩ (i.trans (tid.trans j.symm))
    (act.1.trans act'.1.symm) (act.2.trans act'.2.symm)

theorem jumpEq {a b} {d : RegDep a} {d' : RegDep b} (ps : List Nat)
    (eq : rs.map d.get = ss.map d'.get) :
    ∀ i, (d.jump ps rs).get i = (d'.jump ps ss).get i := by
  rw [Entry.jump,Entry.jump]
  suffices ∀ (l : RegDep a) (r : RegDep b), (∀ i, l.get i = r.get i) →
      ∀ i, (Output.returned d l ps rs).get i = (Output.returned d' r ps ss).get i from
    this _ _ (fun _ => rfl)
  induction ps generalizing rs ss with
  | nil => exact fun _ _ h => h
  | cons p ps ih =>
    cases rs <;> cases ss <;> try (first | exact fun _ _ h => h | cases eq)
    rename_i x xs y ys
    intro l r h
    apply ih (List.cons.inj eq).2 (l.set p _ (d.get_le x)) (r.set p _ (d'.get_le y))
    intro i
    by_cases ne : i = p
    · subst i; rw [RegDep.get_set,RegDep.get_set]; exact (List.cons.inj eq).1
    rw [RegDep.get_other _ ne,RegDep.get_other _ ne,h]

inductive Target (x y : Point) : CallTarget → CallTarget → Prop where
  | direct (k) : Target x y (.direct k) (.direct k)
  | indirect {i j : Nat} : Reads x y [i] [j] → Target x y (.indirect i) (.indirect j)
  | closure {i j : Nat} : Reads x y [i] [j] → Target x y (.closure i) (.closure j)

def testTarget (x y : Point) : (k l : CallTarget) → Check (Target x y k l)
  | .direct i,.direct j => if eq : i = j then accept (by cases eq; exact .direct i) else reject
  | .indirect i,.indirect j => (testReads x y [i] [j]).implies Target.indirect
  | .closure i,.closure j => (testReads x y [i] [j]).implies Target.closure
  | _,_ => reject

variable {k k' : CallTarget}

theorem resolveBoth (h : Along g o n e f x y t u) (target : Target x y k k') (heap) :
    Runs (fun l r => l.1 = r.1 ∧ Option.Rel (fun a b => Reads x y [a] [b]) l.2 r.2)
      (resolve g.src.wordWidth heap t k) (resolve g.src.wordWidth heap u k') := by
  cases target with
  | direct => exact Runs.pure ⟨rfl,.none⟩
  | indirect r =>
    dsimp only [resolve]; rw [h.word r]
    apply Runs.same; intro _
    apply Runs.same; intro _
    exact Runs.pure ⟨rfl,.none⟩
  | closure r =>
    dsimp only [resolve]; rw [h.ptr r,h.eff r]
    apply Runs.same; rintro ⟨_,_⟩
    iterate 3 (apply Runs.same; intro _)
    exact Runs.pure ⟨rfl,.some r⟩

theorem argBoth {l r ps args vs dep} (h : Along g o n e f x y t u) (read : Reads x y rs ss)
    (self : Option.Rel (fun a b => Reads x y [a] [b]) l r)
    (run : arguments t ps rs args l = some (vs,dep)) :
    ∃ dep', arguments u ps ss args r = some (vs,dep') ∧ ∀ i, dep.get i = dep'.get i := by
  cases self with
  | none => cases run; exact ⟨_,rfl,jumpEq _ (h.deps read)⟩
  | some p =>
    cases ps with
    | nil => cases run
    | cons a ps =>
      cases ps with
      | nil => cases run
      | cons b ps =>
        rw [arguments,h.get p] at run
        obtain ⟨_,get,run⟩ := option_bind_some run
        cases run
        rw [arguments,get]
        refine ⟨_,rfl,jumpEq _ ?_⟩
        rw [List.map_cons,List.map_cons,h.dependency p,h.deps read]

def withStack (t : ThreadState) (fs : Rest) (base : Nat) := {t with callStack := fs,stackUsed := base}

theorem enterBoth {heap base} (h : Along g o n e f x y t u) (target : Target x y k k')
    (read : Reads x y rs ss) (entries : EntriesOK g o n) (size : base ≤ o.limit)
    (stack : ∀ m, m ≤ n → StackRel g.src.wordWidth (Good g o m) base t.acqView fs gs) :
    Runs (fun a b => Pair (Good g o n) (withStack a fs base) (withStack b gs base) ∧
        a.callStack = t.callStack ∧ b.callStack = u.callStack ∧
        a.stackUsed = t.stackUsed ∧ b.stackUsed = u.stackUsed)
      (Conc.enter g.src heap t k rs) (Conc.enter g.dst heap u k' ss) := by
  rw [enterForm,enterForm,h.read read,← g.width]
  apply Runs.thenRun (resolveBoth h target heap)
  rintro ⟨i,l⟩ ⟨j,r⟩ ⟨eq,self⟩
  change i = j at eq; subst j
  intro v hit
  obtain ⟨fn,get,hit⟩ := option_bind_some hit
  obtain ⟨args,vals,hit⟩ := option_bind_some hit
  obtain ⟨⟨vs,d⟩,arg,hit⟩ := option_bind_some hit
  obtain ⟨a,run,hit⟩ := option_bind_some hit
  cases hit
  obtain ⟨fn',get',same,sat⟩ := entries _ _ get
  obtain ⟨d',arg',eq⟩ := argBoth h read self arg
  rw [h.tid] at run
  obtain ⟨b,run'⟩ := startBoth run same
  have pair := startPair t.nextFrameId (t.nextFrameId+1) u.nextFrameId (u.nextFrameId+1) (fs := fs) (gs := gs) run run' same rfl d d' eq h.view h.acq h.rel
    ⟨_,t.storeBound⟩ ⟨_,u.storeBound⟩ h.stores size stack sat
  -- Frame ids are private to the ghost state.
  dsimp only
  rw [get',Simulation.someBind,same,vals,Simulation.someBind,arg',Simulation.someBind,run']
  refine ⟨_,rfl,?_,rfl,rfl,rfl,rfl⟩
  exact pair

theorem Pick.along (p : Pick g o (Good g o n) s z t u c)
    (a : AtPC g.src.wordWidth D (x,e) t fs) (b : AtPC g.src.wordWidth D (y,f) u gs) (suf : Suffix g o (n+1) D fs gs) :
    Along g o n e f x y t u :=
  ⟨⟨p.tid.trans p.tid'.symm,p.left.1.trans p.right.1.symm,p.left.2.trans p.right.2.symm,
    _,_,_,a.toReal,b.toReal,suf.down⟩,a.pc,b.pc⟩

theorem Pick.overflow (p : Pick g o (Good g o n) s z t u c)
    (lt : g.left.get t.funcId = some ft) (rt : g.right.get u.funcId = some ft')
    (ad : AdmissibleChoice g.src s c)
    (left : o.large = false → ∃ w, Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c =
      some ({s with status := .trapped},w,.stackOverflow))
    (right : o.large = true → ∃ w, Conc.transition g.dst ft' o.mm o.ext o.limit z u c =
      some ({z with status := .trapped},w,.stackOverflow)) : Win g o (Grade g o n) L B s z c := by
  left
  unfold Stop
  split
  · rename_i eq
    obtain ⟨w,tr⟩ := right eq
    refine ⟨install {z with status := .trapped} c.tid w,⟨c.tid,.stackOverflow⟩,?_,rfl⟩
    change stepConc g.dst g.right o.mm o.ext o.limit z c = _
    rw [enabled p.ad p.dst rt,tr]
  rename_i eq
  obtain ⟨w,tr⟩ := left (Bool.eq_false_iff.mpr eq)
  refine Execution.quietHit (u := install {s with status := .trapped} c.tid w)
    (ev := ⟨c.tid,.stackOverflow⟩) ad ?_ rfl
  change stepConc g.src g.left o.mm o.ext (o.bound g.src.wordWidth) s c = _
  rw [enabled ad p.src lt,tr]

theorem Satisfies.restrict {m} (sat : Satisfies g o n a₁ b₁) (le : m ≤ n) : Satisfies g o m a₁ b₁ :=
  fun {_} h => sat (Nat.le_trans h le)

theorem tailCorr {cs cs' σ σ' w w'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (l : x.scope.hwDepth = 0) (r : y.scope.hwDepth = 0)
    (target : Target x y k k') (reads : Reads x y rs ss) :
    Corr g Γ (x,.tailCall k rs cs σ w) (y,.tailCall k' ss cs' σ' w') := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR entries _ ht hu suf pick
  have h := pick.along ht hu suf
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc rfl))
  intro v out act tr
  have a := ht.toReal.empty l
  have b := hu.toReal.empty r
  rw [Conc.transition,ht.pc,a,pick.rel.heap] at tr
  rw [Conc.transition,hu.pc,b]
  obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨v,run,tr⟩ := option_bind_some tr
  cases tr
  have base : D.size = D.base := by
    have flat := ht.flat
    change t.hwStack ++ flatFrames (t.callStack.take x.stack.length) = _ at flat
    rw [xs,a] at flat; rw [Data.size,← flat]; rfl
  have stack : ∀ m, m ≤ n → StackRel g.src.wordWidth (Good g o m) D.base t.acqView fs gs := by
    rw [ht.av]; exact suf.down.2
  obtain ⟨w,run',pair,l,r,i,j⟩ := enterBoth h target reads entries (base ▸ suf.1) stack _ run
  have vEq : withStack out fs D.base = out := by
    unfold withStack; rw [← ht.toReal.rest xs,← l,← ht.toReal.base xs a,← i]
  have wEq : withStack w gs D.base = w := by
    unfold withStack; rw [← hu.toReal.rest ys,← r,← hu.toReal.base ys b,← j]
  rw [vEq,wEq] at pair
  dsimp only
  rw [run']
  exact ⟨_,_,_,rfl,pick.rel,pair,(fun bad => nomatch bad),rfl⟩

theorem callForm (target : Target x y k k') (p ext lim s t rs ds e) :
    Conc.call p ext lim s t k rs ds e =
      (if t.stackUsed + callFrameOverhead p.wordWidth > lim then some (Conc.overflow s t) else do
        let v ← Conc.enter p s.heap t k rs
        return (s,withStack v (save t ds e :: t.callStack) (t.stackUsed+callFrameOverhead p.wordWidth),.call)) := by
  cases target <;> rfl

theorem Target.flip (target : Target x y k k') : Target y x k' k := by
  cases target with
  | direct => exact .direct _
  | indirect r => obtain ⟨_,a,b⟩ := r; exact .indirect ⟨_,b,a⟩
  | closure r => obtain ⟨_,a,b⟩ := r; exact .closure ⟨_,b,a⟩

theorem Real.size (h : Real ww D x t fs) (xs : x.stack = []) : t.stackUsed = D.size := by
  rw [h.used,xs,List.length_nil,Nat.zero_mul]; rfl

theorem Options.room (ww : WordWidth) (o : Options) : o.limit ≤ (o.bound ww) := by
  unfold bound; split
  · exact Nat.le_add_right ..
  exact Nat.le_refl _

theorem callCorr {cs cs' σ σ' q q' es es'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (target : Target x y k k') (reads : Reads x y rs ss) (len : ds.length = ds'.length)
    (tail : Corr g (unlock Γ) (many x ds,e) (many y ds',f)) :
    Corr g Γ (x,.call k rs cs ds es σ q e) (y,.call k' ss cs' ds' es' σ' q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR entries hyp ht hu suf pick
  have h := pick.along ht hu suf
  have ad := pick.choice (plainChoice ht.pc rfl)
  have l := (show g.left.get t.funcId = some ft by rw [ht.id]; exact lt)
  have r := (show g.right.get u.funcId = some ft' by rw [hu.id]; exact rt)
  have a := ht.toReal.size xs
  have b := hu.toReal.size ys
  by_cases over : D.size + callFrameOverhead g.src.wordWidth > o.limit
  · apply pick.overflow l r ad
    · intro small
      rw [Conc.transition,ht.pc]
      dsimp only
      rw [callForm target,a,Options.bound,small,ite_eq_right (by decide : ¬ false = true),
        ite_eq_left over]
      exact ⟨_,rfl⟩
    intro _
    rw [Conc.transition,hu.pc]
    dsimp only
    rw [callForm target.flip,← g.width,b,ite_eq_left over]
    exact ⟨_,rfl⟩
  have room := Nat.le_of_not_gt over
  apply pick.sync l r ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  dsimp only at tr
  rw [callForm target,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans room (o.room g.src.wordWidth))),
    pick.rel.heap] at tr
  rw [Conc.transition,hu.pc]
  dsimp only
  rw [callForm target.flip,← g.width,b,ite_eq_right over]
  obtain ⟨v,run,tr⟩ := option_bind_some tr
  cases tr
  have sat := later tail entries hyp (Nat.le_refl _) capL
  have stack : ∀ m, m ≤ n → StackRel g.src.wordWidth (Good g o m) (D.size + callFrameOverhead g.src.wordWidth) t.acqView
      (save t ds e :: t.callStack) (save u ds' f :: u.callStack) := by
    rw [ht.av]
    intro m mn
    exact stackCons ht.toReal hu.toReal ⟨suf.1,fun i im => suf.down.2 i (Nat.le_trans im mn)⟩
      xs ys len (sat.restrict mn)
  obtain ⟨_,hit,pair,_⟩ := enterBoth h target reads entries room stack _ run
  rw [hit]
  exact ⟨_,_,_,rfl,pick.rel,pair,(fun bad => nomatch bad),rfl⟩


/-! ## Simulation of individual instructions -/

theorem movesEq {vs} (hit : rs.mapM t.regs.find? = some vs) (len : ds.length = rs.length) :
    t.moves ds rs = some {t with
      regs := Output.writes t.regs ds vs, deps := Output.returned t.deps t.deps ds rs} := by
  have fold (r : RegEnv) : (ds.zip rs).foldlM (SoundnessMemPack.Port.transfer t) r =
      some (Output.writes r ds vs) := by
    induction rs generalizing r ds vs with
    | nil => cases hit; cases ds <;> first | rfl | cases len
    | cons i rs ih =>
      rw [Verify.mapM_cons] at hit
      obtain ⟨v,get,hit⟩ := option_bind_some hit
      obtain ⟨vs,tail,hit⟩ := option_bind_some hit
      cases hit
      cases ds with
      | nil => cases len
      | cons d ds =>
        rw [List.zip_cons_cons,List.foldlM_cons,SoundnessMemPack.Port.transfer,get]
        exact ih tail (Nat.succ.inj len) _
  unfold ThreadState.moves
  rw [show (ds.length == rs.length) = true from Nat.beq_eq.mpr len]
  exact congrArg (fun y => y.bind fun r => some {t with
    regs := r, deps := Output.returned t.deps t.deps ds rs}) (fold t.regs)

theorem Along.moves (h : Along g o n e f x y t u) (read : Reads x y rs ss)
    (len : ds.length = ds'.length) :
    Runs (Along g o n e f (many x ds) (many y ds')) (t.moves ds rs) (u.moves ds' ss) := by
  intro v hit
  have l : ds.length = rs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := (len.symm.trans l).trans read.length
  have deps := h.deps read
  obtain ⟨D,_,_,a,b,suf⟩ := h.real
  obtain ⟨_,p,q⟩ := read
  have v₁ := a.regs.read p
  have v₂ := b.regs.read q
  rw [movesEq v₁ l] at hit
  cases hit
  have left := a.returned t.deps (l.trans (readSize v₁)) l
  rw [deps] at left
  exact ⟨_,movesEq v₂ l',⟨h.tid,h.done,h.joined,_,_,_,left,
    b.returned u.deps (l'.trans (readSize v₂)) l',suf.bind _ _⟩,h.left,h.right⟩

def stamps (ds : List Nat) (i : Nat) (a : Nat → View) (t : ThreadState) :=
  (ds.zipIdx i).foldl (fun u (d,j) => Conc.attach u d (a j)) t

def Data.stamped (a : Nat → View) (D : Data) (i : Nat) : List RawVal → Data
  | [] => D
  | v::vs => stamped a (({D with av := D.av.join (a i)} : Data).push v (a i)) (i+1) vs

theorem Suffix.stamped (suf : Suffix g o n D fs gs) (a i vs) :
    Suffix g o n (D.stamped a i vs) fs gs := by
  induction vs generalizing D i with
  | nil => exact suf
  | cons v vs ih =>
    rw [Data.stamped]
    apply ih
    exact suf.grow (View.left _ _) rfl suf.1

theorem Real.stamped {vs : List RawVal} (h : Real ww D x t fs) (a i)
    (l : ds.length = vs.length) (d : RegDep t.acqView)
    (ok : ∀ k, k ∉ ds → d.get k = t.deps.get k) :
    Real ww (D.stamped a i vs) (many x ds)
      (stamps ds i a {t with regs := Output.writes t.regs ds vs, deps := d}) fs := by
  induction ds generalizing D x t vs i with
  | nil =>
    cases vs with
    | cons => cases l
    | nil =>
      refine ⟨h.id,h.regs,?_,h.cv,h.av,h.rv,h.sv,h.jumps,h.loop,h.hw,h.frames,h.flat,h.used⟩
      intro k j m
      exact (ok k (fun h => nomatch h)).trans (h.deps _ _ m)
  | cons r ds ih =>
    cases vs with
    | nil => cases l
    | cons v vs =>
      let w := a i
      have b := (h.acquire w).raise v w
      let mid := Conc.attach {t with regs := t.regs.insert r v} r w
      have step : Real ww (({D with av := D.av.join w} : Data).push v w) (x.write r) mid fs :=
        ⟨b.id,b.regs.putVal r 0,b.deps.putVal r 0 (View.right _ _) rfl,b.cv,b.av,b.rv,b.sv,
          b.jumps,b.loop,b.hw,b.frames,b.flat,b.used⟩
      apply ih step (i+1) (Nat.succ.inj l) ((d.grow (View.left _ w)).set r w (View.right _ _))
      intro k m
      dsimp only [mid,Conc.attach,ThreadState.acquire]
      by_cases eq : k = r
      · subst k; rw [RegDep.get_set,RegDep.get_set]
      rw [RegDep.get_other _ eq,RegDep.get_other _ eq]
      exact ok _ (fun h => (List.mem_cons.mp h).elim eq m)

theorem stampsPC (t : ThreadState) (ds i a) :
    Same t (stamps ds i a t) ∧ (stamps ds i a t).expr = t.expr := by
  induction ds generalizing i t with
  | nil => exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  | cons d ds ih => exact ih (Conc.attach t d (a i)) (i+1)

theorem Along.stamp (h : Along g o n e f x y t u) (l : ds.length = ds'.length)
    {vs} (len : ds.length = vs.length) (a) :
    Along g o n e f (many x ds) (many y ds')
      (stamps ds 0 a {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds})
      (stamps ds' 0 a {u with regs := Output.writes u.regs ds' vs, deps := Output.clear u.deps ds'}) := by
  obtain ⟨D,_,_,p,q,suf⟩ := h.real
  have clear {av} (d : RegDep av) (ds : List Nat) (k) (m : k ∉ ds) :
      (Output.clear d ds).get k = d.get k := by
    induction ds generalizing d with
    | nil => rfl
    | cons r ds ih =>
      rw [Output.clear,List.foldl_cons]
      refine (ih (d.erase r) (fun h => m (.tail _ h))).trans ?_
      dsimp only [RegDep.erase,RegDep.get]
      rw [SortedMap.find?_erase_ne _ (show k ≠ r from fun e => m (e ▸ List.mem_cons_self))]
  have ⟨i,pc⟩ := stampsPC {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds} ds 0 a
  have ⟨j,pc'⟩ := stampsPC {u with regs := Output.writes u.regs ds' vs, deps := Output.clear u.deps ds'} ds' 0 a
  exact ⟨⟨i.1.trans (h.tid.trans j.1.symm),i.2.1.trans (h.done.trans j.2.1.symm),
    i.2.2.trans (h.joined.trans j.2.2.symm),_,_,_,p.stamped a 0 len _ (clear _ _),
    q.stamped a 0 (l.symm.trans len) _ (clear _ _),suf.stamped _ _ _⟩,pc.trans h.left,pc'.trans h.right⟩

def Next (g : World) (o : Options) (n : Nat) (e f : Expr) (x y : Point)
    (a b : Conc.Change) := Match (Good g o n) a.1 b.1 ∧
  Along g o n e f x y a.2.1 b.2.1 ∧ b.2.2 ≠ .stackOverflow ∧ observeAction a.2.2 = observeAction b.2.2

theorem doneStep {act act'} (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (ne : act' ≠ .stackOverflow) (obs : observeAction act = observeAction act' := by rfl) :
    Runs (Next g o n e f x y) (some (s,t,act)) (some (z,u,act')) :=
  Runs.pure ⟨sh,h,ne,obs⟩

def exec (p : Prog) (ft : FuncTypes) (mm : MmioOracle) (lim : Nat) (c : SchedChoice)
    (s : ConcState) (t : ThreadState) : Instr → Option Conc.Change
  | .pure op args d => do return (s,t.derived d (← Conc.evalPure p.wordWidth ft s.heap.raw t args op) args,.pure)
  | .ghost op => Conc.ghost p.wordWidth ft s t op
  | .mem op => Conc.memory p ft lim c s t op
  | .effect op => Conc.effect p.wordWidth ft mm c s t op

def demand (p : Prog) (s : ConcState) (t : ThreadState) (c : SchedChoice) : Instr → Prop
  | .effect (.atomicLoad ty ord _ r ..) => c.pickTs = 0 ∨
      (Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs ord).isSome = true
  | .effect (.atomicCas ty weak succ fail _ r _ exp ..) =>
      CasChoice p s t c ty weak succ fail r exp
  | .mem (.pushStack n a ..) =>
      ∀ addr, c.allocAddr = some addr → (s.heap.raw.allocBlock p.wordWidth addr n a true).isSome = true
  | _ => True

variable {i₁ i₂ : Instr} {x' y' : Point}

theorem execEq (pc : t.expr = .step i₁ e) (ft mm ext lim s c) :
    Conc.transition p ft mm ext lim s t c = exec p ft mm lim c s {t with expr := e} i₁ := by
  rw [Conc.transition,pc]
  cases i₁ <;> rfl

theorem stepChoice (pc : t.expr = .step i₁ e) (status : s.status = .running)
    (get : s.threads.find? c.tid = some t) (tid : t.tid = c.tid) (act : Active t) :
    AdmissibleChoice p s c ↔ demand p s t c i₁ := by
  constructor
  · rintro ⟨_,_,hit,_,_,_,ok⟩
    cases hit.symm.trans get
    rw [pc] at ok
    cases i₁ <;> try exact ok
    all_goals rename_i op; cases op <;> exact ok
  intro ok
  refine ⟨status,_,get,tid,act.1,act.2,?_⟩
  rw [pc]
  cases i₁ <;> try exact ok
  all_goals rename_i op; cases op <;> exact ok

def Enable (g : World) (ft ft' : FuncTypes) (x y : Point) (i j : Instr) :=
  ∀ {o n e f t u s z c}, Pick g o (Good g o n) s z t u c → Along g o n e f x y t u →
    g.left.get t.funcId = some ft → g.right.get u.funcId = some ft' →
    demand g.dst z u c j → demand g.src s t c i

def StepSim (g : World) (ft ft' : FuncTypes) (x y x' y' : Point) (i j : Instr) :=
  ∀ {o n e f t u s z c}, Match (Good g o n) s z → Along g o n e f x y t u →
    Runs (Next g o n e f x' y') (exec g.src ft o.mm (o.bound g.src.wordWidth) c s t i)
      (exec g.dst ft' o.mm o.limit c z u j)

theorem instrCorr (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (ad : Enable g ft ft' x y i₁ i₂) (sim : StepSim g ft ft' x y x' y' i₁ i₂)
    (tail : Corr g (unlock Γ) (x',e) (y',f)) : Corr g Γ (x,.step i₁ e) (y,.step i₂ f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR entries hyp ht hu suf pick
  have h := pick.along ht hu suf
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have ok := (stepChoice hu.pc pick.ad.1 pick.dst pick.tid' pick.right).mp pick.ad
  apply pick.sync l r ((stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr
    (ad pick h l r ok))
  intro v w act tr
  rw [execEq ht.pc] at tr
  rw [execEq hu.pc]
  obtain ⟨⟨_,_,_⟩,run,sh,post,ne⟩ := sim pick.rel (h.pc e f) _ tr
  exact ⟨_,_,_,run,sh,post.finish (later tail entries hyp (Nat.le_refl _) capL),ne⟩

theorem joinEq (h : Along g o n e f x y t u) (read : Reads x y rs ss) :
    t.deps.joinDeps rs = u.deps.joinDeps ss := by
  have eq := h.deps read
  clear read
  induction rs generalizing ss with
  | nil => cases ss <;> first | rfl | cases eq
  | cons r rs ih =>
    cases ss with
    | nil => cases eq
    | cons i ss => rw [RegDep.joinDeps,RegDep.joinDeps,(List.cons.inj eq).1,ih (List.cons.inj eq).2]

theorem pureStep {op op' d d'} (read : Reads x y rs ss) (same : stripFeat op = stripFeat op')
    (ty : width ft op rs = width ft' op' ss) :
    StepSim g ft ft' x y (x.write d) (y.write d') (.pure op rs d) (.pure op' ss d') := by
  intro o n e f t u s z c sh h
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  dsimp only [exec]
  rw [evalEq a b read same ty,sh.heap,← g.width]
  apply Runs.same
  intro _
  exact doneStep sh (h.derive _ _ _ (joinEq h read)) (fun bad => nomatch bad)

open CertTransport (Logged)

abbrev TraceGo (g : World) (Γ : List Goal) := ∀ a b, Logged (Corr g Γ a b)
abbrev TraceRecur (g : World) := Bool → ∀ Γ, TraceGo g Γ

abbrev Go (g : World) (Γ : List Goal) := ∀ a b, Check (Corr g Γ a b)

@[inline] def plainGo (go : Go g Γ) : TraceGo g Γ := fun a b => .plain (go a b)

@[inline] def unaryGo (go : TraceGo g Γ) : TraceGo g Γ :=
  fun a b => (go a b).via .unary

def stepCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (x' y' : Point)
    (ad : Enable g ft ft' x y i₁ i₂) (sim : Check (StepSim g ft ft' x y x' y' i₁ i₂)) :
    Logged (Corr g Γ (x,.step i₁ e) (y,.step i₂ f)) :=
  (sim.along (go (x',e) (y',f))).implies fun h => instrCorr lt rt ad h.1 h.2

@[inline] def stepCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (x' y' : Point)
    (ad : Enable g ft ft' x y i₁ i₂) (sim : Check (StepSim g ft ft' x y x' y' i₁ i₂)) :
    Check (Corr g Γ (x,.step i₁ e) (y,.step i₂ f)) :=
  (stepCheckLog (plainGo go) lt rt e f x' y' ad sim).toCheck

/-! ## View updates and global fences -/

variable {s' : ConcState}

theorem acquireThread (p : Pair R t u) (v) : Pair R (t.acquire v) (u.acquire v) :=
  ⟨p.tid,p.done,p.joined,p.view,fun a as => p.active a (v::as)⟩

inductive BroadcastRel (R : Pairing) : Entries → Entries → Prop where
  | nil : BroadcastRel R [] []
  | cons {t u i xs ys} : Pair R t u → BroadcastRel R xs ys →
      BroadcastRel R ((i,t)::xs) ((i,u)::ys)

theorem broadcastEntries {xs ys} (eq : keys xs = keys ys)
    (rel : ∀ i t u, (i,t) ∈ xs → (i,u) ∈ ys → Pair R t u) :
    BroadcastRel R (live xs) (live ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact .nil | cases eq
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨j,u⟩ := y
      change (i,())::keys xs = (j,())::keys ys at eq
      obtain ⟨eq,tail⟩ := List.cons.inj eq
      cases eq
      have h := rel _ _ _ (.head _) (.head _)
      have rest := ih tail (fun i t u a b => rel i t u (.tail _ a) (.tail _ b))
      dsimp only [live,List.filter]
      rw [h.done]
      split
      · exact .cons h rest
      exact rest

/-- Global expedited fences fold over the live thread table in key order.
Sorted map extensionality gives identical key lists before filtering. -/
theorem livePairs (sh : Match R s s') :
    BroadcastRel R (live s.threads.entries) (live s'.threads.entries) := by
  have eq : s.threads.mapVals (fun _ => ()) = s'.threads.mapVals (fun _ => ()) := by
    apply SortedMap.ext
    intro i
    rw [SortedMap.find?_mapVals,SortedMap.find?_mapVals]
    have rel := sh.threads i
    generalize s.threads.find? i = x at rel ⊢
    generalize s'.threads.find? i = y at rel ⊢
    cases rel <;> rfl
  apply broadcastEntries (congrArg SortedMap.entries eq)
  intro i t u x y
  have rel := sh.threads i
  rw [(SortedMap.find?_eq_some_iff_mem _ _ _).mpr x,(SortedMap.find?_eq_some_iff_mem _ _ _).mpr y] at rel
  cases rel; assumption

theorem BroadcastRel.combine {xs ys} (h : BroadcastRel R xs ys) (a) :
    combined xs a = combined ys a := by
  induction h generalizing a with
  | nil => rfl
  | cons rel _ ih =>
    dsimp only [combined,List.foldl]
    rw [rel.view]
    exact ih _

theorem BroadcastRel.send {xs ys} (h : BroadcastRel R xs ys) (a)
    (sh : Match R s s') :
    Match R {s with threads := broadcast xs a s.threads}
      {s' with threads := broadcast ys a s'.threads} := by
  induction h generalizing s s' with
  | nil => exact sh
  | cons rel _ ih => exact ih (sh.put _ (acquireThread rel a))

theorem Along.release (h : Along g o n e f x y t u) :
    Along g o n e f x y {t with relView := t.curView} {u with relView := u.curView} := by
  obtain ⟨D,_,_,a,b,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,{D with rv := D.cv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,a.cv,a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,b.cv,b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    suf⟩,h.left,h.right⟩

theorem barrier (sh : Match R s s') (h : Along g o n e f x y t u) (kind) :
    Match R (Conc.barrier s t kind).1 (Conc.barrier s' u kind).1 ∧
    Along g o n e f x y (Conc.barrier s t kind).2 (Conc.barrier s' u kind).2 := by
  let v := if Verify.gaining kind then t.advance t.acqView else t
  let w := if Verify.gaining kind then u.advance u.acqView else u
  have mid : Along g o n e f x y v w := by
    unfold v w
    rw [h.acq]
    split
    · exact h.advance _
    exact h
  have glob : Match R
      {s with threads := broadcast (live s.threads.entries) v.curView s.threads}
      {s' with threads := broadcast (live s'.threads.entries) w.curView s'.threads} ∧
      Along g o n e f x y
        {v.advance (combined (live s.threads.entries) v.curView) with
          relView := (v.advance (combined (live s.threads.entries) v.curView)).curView}
        {w.advance (combined (live s'.threads.entries) w.curView) with
          relView := (w.advance (combined (live s'.threads.entries) w.curView)).curView} := by
    rw [mid.view,(livePairs sh).combine]
    exact ⟨(livePairs sh).send _ sh,(mid.advance _).release⟩
  have seq {g₁ g' : ViewHeap} (he : g₁ = g') :
      Match R {s with heap := {g₁ with scFenceView := (v.advance g₁.scFenceView).curView}}
        {s' with heap := {g' with scFenceView := (w.advance g'.scFenceView).curView}} ∧
      Along g o n e f x y
        {v.advance g₁.scFenceView with relView := (v.advance g₁.scFenceView).curView}
        {w.advance g'.scFenceView with relView := (w.advance g'.scFenceView).curView} := by
    subst g'
    refine ⟨?_,(mid.advance _).release⟩
    rw [(mid.advance g₁.scFenceView).view]
    exact sh.memory _
  cases kind <;> first | exact glob | exact ⟨sh,mid⟩ | skip
  rename_i ord _
  cases ord <;> first | exact ⟨sh,mid⟩ | exact ⟨sh,mid.release⟩ | exact seq sh.heap | exact ⟨sh,mid.releaseStores⟩

theorem Along.pick (h : Along g o n e f x y t u) (r : Reads x y [i] [j]) (heap k ts ord) :
    Conc.pick heap t i k ts ord = Conc.pick heap u j k ts ord := by
  unfold Conc.pick
  rw [h.ptr r,h.eff r]

theorem slotRead (ww : WordWidth) {ty} (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) (raw bs) :
    Conc.atomRead ww ft raw i ty bs = Conc.atomRead ww ft' raw j ty bs := by
  cases ty <;> try rfl
  dsimp only [Conc.atomRead]; rw [eq]

theorem slotBytes (ww : WordWidth) {ty} (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) (raw vs) :
    Conc.atomBytes ww ft raw i ty vs = Conc.atomBytes ww ft' raw j ty vs := by
  cases ty <;> try rfl
  dsimp only [Conc.atomBytes]; rw [eq]

def Observed (g : World) (o : Options) (n : Nat) (e f : Expr) (x y : Point)
    (a b : ConcState × ThreadState) :=
  Match (Good g o n) a.1 b.1 ∧ Along g o n e f x y a.2 b.2

theorem clearGrow {av bv} (d : RegDep av) (le : View.le av bv) (ds) :
    (Output.clear d ds).grow le = Output.clear (d.grow le) ds := by
  induction ds generalizing d with
  | nil => rfl
  | cons i ds ih => exact ih (d.erase i)

theorem constStamp (t : ThreadState) (ds : List Nat) (v i) :
    ds.foldl (fun u d => Conc.attach u d v) t = stamps ds i (fun _ => v) t := by
  induction ds generalizing t i with
  | nil => rfl
  | cons d ds ih => exact ih _ _

theorem observeEq (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (_r : Reads x y [i] [j]) (len : ds.length = ds'.length) (ord msg vs) :
    Runs (Observed g o n e f (many x ds) (many y ds')) (Conc.observe s t i ord msg ds vs)
      (Conc.observe z u j ord msg ds' vs) := by
  unfold Conc.observe
  let a := msg.stamp
  have mid := h.advance a
  intro out run
  obtain ⟨v,bind,run⟩ := option_bind_some run
  have size : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some bind; exact Nat.beq_eq.mp (passed gd)
  have size' := len.symm.trans size
  obtain ⟨w,bind',post⟩ := mid.bind len vs v bind
  dsimp only
  unfold a at bind'
  rw [bind',Simulation.someBind]
  cases ord <;> cases run
  all_goals first
    | exact ⟨_,rfl,sh,post.advance _⟩
    | skip
  case seqCst =>
    rw [sh.heap]
    refine ⟨_,rfl,?_,post.advance _⟩
    exact sh.memory _
  all_goals
    rw [Output.bindVals _ size] at bind
    rw [Output.bindVals _ size'] at bind'
    cases bind; cases bind'
    refine ⟨_,rfl,sh,?_⟩
    dsimp only [ThreadState.acquire]
    rw [clearGrow,clearGrow,constStamp _ _ _ 0,constStamp _ _ _ 0]
    exact (mid.acquire _).stamp len size _

def Published (g : World) (o : Options) (n : Nat) (e f : Expr) (x y : Point)
    (a b : ConcState × ThreadState × MemMsg) :=
  Match (Good g o n) a.1 b.1 ∧ Along g o n e f x y a.2.1 b.2.1

theorem publishEq (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (r : Reads x y [i] [j]) (ord bs) :
    Runs (Published g o n e f x y) (Conc.publish s t i ord bs) (Conc.publish z u j ord bs) := by
  unfold Conc.publish
  rw [h.ptr r,sh.heap,h.tid]
  apply Runs.same; rintro ⟨l,off⟩
  apply Runs.same; intro ph
  let sc := decide (ord = SyncOrder.seqCst)
  let v := if sc then t.advance z.heap.scFenceView else t
  let w := if sc then u.advance z.heap.scFenceView else u
  have mid : Along g o n e f x y v w := by
    unfold v w; split
    · exact h.advance _
    exact h
  have cur := mid.view
  have rel := mid.rel
  unfold v w sc at cur rel
  dsimp only
  rw [cur,rel]
  split
  · apply Runs.same
    rintro ⟨_,_⟩
    exact Runs.pure ⟨sh.memory _,mid.wrote _⟩
  exact Runs.fail


/-! ## Heap access and hardware stack accounting -/

def elem (ft : FuncTypes) (r : Nat) : Option Verify.E := do
  let .ptr ty .. ← ft.valTy r | none
  return ty

theorem loadEq (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (read : Reads x y [i] [j]) (ty : elem ft i = elem ft' j) (len : ds.length = ds'.length) :
    Runs (Next g o n e f (many x ds) (many y ds')) (Conc.load g.src.wordWidth ft s t i ds)
      (Conc.load g.src.wordWidth ft' z u j ds') := by
  unfold Conc.load
  rw [h.ptr read,sh.heap,h.eff read,h.dependency read]
  unfold elem at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty <;> try cases ty
  rename_i v; cases v <;> cases ty
  dsimp only [Simulation.someBind]
  apply Runs.same
  rintro ⟨l,r⟩
  apply Runs.same; intro _
  apply Runs.same; intro _
  apply Runs.same; intro vs
  intro out run
  obtain ⟨v,bind,run⟩ := option_bind_some run
  have size : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some bind; exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ size] at bind
  cases bind; cases run
  rw [Output.bindVals _ (len.symm.trans size)]
  exact ⟨_,rfl,sh,h.stamp len size (fun k =>
    let off := slotByteOff g.src.wordWidth r k
    let init := (z.heap.sliceInit.find? (l,off)).getD .empty
    let origin := ((z.heap.fieldOrigins.lookupSlot g.src.wordWidth l r k).map SlotOrigin.originView).getD .empty
    ((u.deps.get j).join init).join origin),(fun bad => nomatch bad),rfl⟩

theorem storeEq (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (read : Reads x y [i] [j]) (delta bs) :
    Runs (Next g o n e f x y) (Conc.store s t i delta bs) (Conc.store z u j delta bs) := by
  unfold Conc.store
  rw [h.ptr read,h.tid,sh.heap]
  apply Runs.same; rintro ⟨_,_⟩
  apply Runs.same; rintro ⟨_,_⟩
  exact doneStep (sh.memory _) (h.wrote _) (fun bad => nomatch bad)

theorem writeEq (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (read : Reads x y [i] [j]) (ty : elem ft i = elem ft' j) (vals : Reads x y rs ss) :
    Runs (Next g o n e f x y) (do
      let .ptr ty .. ← ft.valTy i | none
      Conc.store s t i 0 (← Conc.encode g.src.wordWidth s.heap.raw ty (← rs.mapM t.regs.find?))) (do
      let .ptr ty .. ← ft'.valTy j | none
      Conc.store z u j 0 (← Conc.encode g.src.wordWidth z.heap.raw ty (← ss.mapM u.regs.find?))) := by
  rw [h.read vals,sh.heap]
  unfold elem at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty <;> try cases ty
  rename_i v; cases v <;> cases ty
  dsimp only [Simulation.someBind]
  apply Runs.same; intro _
  apply Runs.same; intro _
  exact storeEq sh h read _ _

theorem Along.foldSet (h : Along g o n e f x y t u) (len : ds.length = ds'.length) (v) :
    Along g o n e f (many x ds) (many y ds')
      (ds.foldl (fun t d => t.set d v) t) (ds'.foldl (fun t d => t.set d v) u) := by
  induction ds generalizing ds' x y t u with
  | nil => cases ds' <;> first | exact h | cases len
  | cons d ds ih =>
    cases ds' with
    | nil => cases len
    | cons d' ds' => exact ih (ds' := ds') (y := y.write d') (u := u.set d' v) (h.set d d' v) (Nat.succ.inj len)

theorem Reads.take (r : Reads x y rs ss) (n) : Reads x y (rs.take n) (ss.take n) := by
  obtain ⟨js,l,r⟩ := r
  have aux {a : File} {rs js : List Nat} (hit : rs.mapM (fun d => a.lookup d) = some js) :
      (rs.take n).mapM (fun d => a.lookup d) = some (js.take n) := by
    induction n generalizing rs js with
    | zero => rfl
    | succ n ih =>
      cases rs with
      | nil => cases hit; rfl
      | cons i rs =>
        rw [Verify.mapM_cons] at hit
        obtain ⟨j,get,hit⟩ := option_bind_some hit
        obtain ⟨_,tail,hit⟩ := option_bind_some hit
        cases hit
        rw [List.take_succ_cons,Verify.mapM_cons,get,Simulation.someBind,ih tail]; rfl
  exact ⟨_,aux l,aux r⟩

theorem Along.unpack {zs zs' : List Nat} (h : Along g o n e f x y t u) (read : Reads x y rs ss)
    (len : ds.length = ds'.length) (zero : zs.length = zs'.length) :
    Runs (Along g o n e f (many (many x ds) zs) (many (many y ds') zs'))
      (t.unpack rs ds zs) (u.unpack ss ds' zs') := by
  unfold ThreadState.unpack
  rw [len]
  apply Runs.thenRun (h.moves (read.take _) len)
  intro _ _ mid
  exact Runs.pure (mid.foldSet zero _)

theorem Along.move (h : Along g o n e f x y t u) (read : Reads x y [i] [j]) (d d') :
    Runs (Along g o n e f (x.write d) (y.write d')) (t.moves [d] [i]) (u.moves [d'] [j]) :=
  h.moves (ds := [d]) (ds' := [d']) read rfl

theorem Along.split (h : Along g o n e f x y t u) (a b d a' b' d' i k) :
    Along g o n e f (many x [a,b,d]) (many y [a',b',d'])
      (t.splitIndex a b d i k) (u.splitIndex a' b' d' i k) :=
  ((h.number a a' _).set b b' _).number d d' _

theorem Along.field (h : Along g o n e f x y t u) (a b d d' l r fld)
    (eq : t.deps.get i = u.deps.get j) :
    Along g o n e f (many x [a,b]) (many y [d,d'])
      (t.field l r i a b fld) (u.field l r j d d' fld) :=
  (h.derive a d _ (rs := [i]) (ss := [j]) (by dsimp only [RegDep.joinDeps]; rw [eq])).set b d' _

def Point.depth (x : Point) (k : Nat) := {x with scope := {x.scope with hwDepth := k}}
def Point.push (x : Point) := x.depth (x.scope.hwDepth+1)
def Point.pop (x : Point) := x.depth (x.scope.hwDepth-1)

theorem Real.push (a : Real ww D x t fs) (l k) :
    Real ww {D with hw := (l,k)::D.hw} x.push
      {t with hwStack := (l,k)::t.hwStack,stackUsed := t.stackUsed+k} fs := by
  refine ⟨a.id,a.regs,a.deps,a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,congrArg Nat.succ a.hw,
    a.frames.grow rfl rfl (View.refl _),congrArg ((l,k) :: ·) a.flat,?_⟩
  change t.stackUsed + k = D.base + (hwStackBytes D.hw+k) + _
  rw [a.used,Data.size,← Nat.add_assoc D.base,Nat.add_right_comm]; rfl

theorem Along.push (h : Along g o n e f x y t u) (l k) (room : u.stackUsed+k ≤ o.limit) :
    Along g o n e f x.push y.push
      {t with hwStack := (l,k)::t.hwStack,stackUsed := t.stackUsed+k}
      {u with hwStack := (l,k)::u.hwStack,stackUsed := u.stackUsed+k} := by
  obtain ⟨D,_,_,a,b,suf⟩ := h.real
  refine ⟨⟨h.tid,h.done,h.joined,_,_,_,a.push _ _,b.push _ _,
    suf.grow (View.refl _) rfl ?_⟩,h.left,h.right⟩
  rw [b.used] at room
  change D.base + (hwStackBytes D.hw+k) ≤ _
  rw [← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) room

theorem Real.pop {l k xs} (a : Real ww D x t fs) (eq : t.hwStack = (l,k)::xs) :
    Real ww {D with hw := D.hw.tail} x.pop
      {t with hwStack := xs,stackUsed := t.stackUsed-k} fs := by
  have flat := a.flat
  rw [eq] at flat
  refine ⟨a.id,a.regs,a.deps,a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,?_,
    a.frames.grow rfl rfl (View.refl _),?_,?_⟩
  · change xs.length = x.scope.hwDepth - 1
    rw [← a.hw,eq]; rfl
  · exact congrArg List.tail flat
  change t.stackUsed - k = D.base + hwStackBytes D.hw.tail + _
  rw [a.used,Data.size,← flat]
  dsimp only [List.cons_append,List.tail_cons,hwStackBytes]
  rw [← Nat.add_assoc D.base,Nat.add_right_comm _ k,Nat.add_sub_cancel]; rfl

theorem popEq (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (read : Reads x y [i] [j]) (depth : 0 < y.scope.hwDepth) :
    Runs (Next g o n e f x.pop y.pop) (Conc.free s t i true) (Conc.free z u j true) := by
  unfold Conc.free
  rw [h.ptr read,sh.heap]
  apply Runs.same
  rintro ⟨_,_|_⟩
  case succ => exact Runs.fail
  iterate 3 (apply Runs.same; intro _)
  obtain ⟨D,_,_,a,b,suf⟩ := h.real
  have l := a.flat
  have r := b.flat
  cases eq : t.hwStack with
  | nil => exact Runs.fail
  | cons p xs =>
    obtain ⟨k,v⟩ := p
    rw [eq] at l
    cases eq' : u.hwStack with
    | nil => rw [← b.hw,eq'] at depth; cases depth
    | cons p ys =>
      rw [eq'] at r
      cases (List.cons.inj (l.trans r.symm)).1
      dsimp only
      apply Runs.same
      intro _
      refine doneStep (sh.memory _) ⟨⟨h.tid,h.done,h.joined,_,_,_,a.pop eq,b.pop eq',
        suf.grow (View.refl _) rfl ?_⟩,h.left,h.right⟩ (fun bad => nomatch bad)
      apply Nat.le_trans _ suf.1
      change D.base + hwStackBytes D.hw.tail ≤ D.base + hwStackBytes D.hw
      rw [← l]; exact Nat.add_le_add_left (Nat.le_add_right ..) _

theorem Match.alloc (sh : Match R s z) (heap addr) :
    Match R {s with heap,nextAddr := addr} {z with heap,nextAddr := addr} :=
  ⟨sh.status,rfl,sh.caps,sh.tid,rfl,sh.threads⟩

theorem Along.alloc (h : Along g o n e f x y t u) (a b d a' b' d' l k) :
    Along g o n e f (many x [a,b,d]) (many y [a',b',d'])
      (((t.number a k).set b (.ptr l 0)).set d .zeroSlot)
      (((u.number a' k).set b' (.ptr l 0)).set d' .zeroSlot) :=
  ((h.number a a' _).set b b' _).set d d' _

theorem eitherTrue {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a
  · exact ⟨Or.inr,fun h => h.resolve_left Bool.false_ne_true⟩
  exact ⟨fun _ => .inl rfl,fun _ => rfl⟩

theorem pushCorr {k al cell lo hi st a b d top ot fr m cell' lo' hi' st' a' b' d' top' ot' fr' m'}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (xs : x.stack.length * callFrameOverhead g.src.wordWidth ≤ inlineStackOverhead g.src.wordWidth) (ys : y.stack = [])
    (tail : Corr g (unlock Γ) ((many x [a,b,d]).push,e) ((many y [a',b',d']).push,f)) :
    Corr g Γ (x,.step (.mem (.pushStack k al cell lo hi st a b d top ot fr m)) e)
      (y,.step (.mem (.pushStack k al cell' lo' hi' st' a' b' d' top' ot' fr' m')) f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR entries hyp ht hu suf pick
  have h := pick.along ht hu suf
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have ok := (stepChoice hu.pc pick.ad.1 pick.dst pick.tid' pick.right).mp pick.ad
  have ad : AdmissibleChoice g.src s c := by
    apply (stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr
    dsimp only [demand]; rw [pick.rel.heap,g.width]; exact ok
  let addr := c.allocAddr.getD (paddedStackBytes z.nextAddr al)
  let over := fun (used lim : Nat) => (used + paddedStackBytes k al > lim || addr+k ≥ g.src.wordWidth.maxAddr)
  have size := hu.toReal.size ys
  have used : t.stackUsed = u.stackUsed + x.stack.length * callFrameOverhead g.src.wordWidth := by
    rw [size]; exact ht.used
  by_cases hit : over u.stackUsed o.limit = true
  · apply pick.overflow l r ad
    · intro small
      have eq : over t.stackUsed (o.bound g.src.wordWidth) = true := by
        unfold over at hit ⊢
        rw [Options.bound,small,ite_eq_right (by decide : ¬ false = true),used,Nat.add_right_comm]
        rcases eitherTrue.mp hit with a | b
        · exact eitherTrue.mpr (.inl (decide_eq_true
            (Nat.lt_of_lt_of_le (of_decide_eq_true a) (Nat.le_add_right ..))))
        exact eitherTrue.mpr (.inr b)
      rw [execEq ht.pc]
      dsimp only [exec,Conc.memory]
      rw [pick.rel.nextAddr,ite_eq_left eq,← pick.rel.nextAddr]; exact ⟨_,rfl⟩
    intro _
    rw [execEq hu.pc]
    dsimp only [exec,Conc.memory]
    rw [← g.width,ite_eq_left hit]; exact ⟨_,rfl⟩
  have room : u.stackUsed + paddedStackBytes k al ≤ o.limit :=
    Nat.le_of_not_gt (fun gt => hit (eitherTrue.mpr (.inl (decide_eq_true gt))))
  by_cases left : over t.stackUsed (o.bound g.src.wordWidth) = true
  · apply pick.overflow l r ad
    · intro _
      rw [execEq ht.pc]
      dsimp only [exec,Conc.memory]
      rw [pick.rel.nextAddr,ite_eq_left left,← pick.rel.nextAddr]; exact ⟨_,rfl⟩
    intro large
    rcases eitherTrue.mp left with a | b
    · have le : t.stackUsed + paddedStackBytes k al ≤ (o.bound g.src.wordWidth) := by
        rw [used,Nat.add_right_comm,Options.bound,ite_eq_left large]
        exact Nat.add_le_add room xs
      exact False.elim (Nat.not_lt_of_ge le (of_decide_eq_true a))
    exact False.elim (hit (eitherTrue.mpr (.inr b)))
  apply pick.sync l r ad
  intro v w act tr
  rw [execEq ht.pc] at tr
  rw [execEq hu.pc]
  dsimp only [exec,Conc.memory] at tr ⊢
  rw [pick.rel.nextAddr,ite_eq_right left,Conc.allocate,pick.rel.heap,pick.rel.nextAddr] at tr
  rw [← g.width,ite_eq_right hit,Conc.allocate]
  obtain ⟨⟨loc,heap⟩,get,tr⟩ := option_bind_some tr
  cases tr
  rw [get]
  exact ⟨_,_,_,rfl,pick.rel.alloc _ _,
    (((h.pc e f).alloc a b d a' b' d' loc k).push loc _ room).finish (later tail entries hyp (Nat.le_refl _) capL),
    (fun bad => nomatch bad),rfl⟩


/-! ## Ghost instructions and silent erasure -/

def atomicWidth (ww : WordWidth) (ft : FuncTypes) (a : Nat) : Option Nat := do
  let .atomic ty .. ← ft.capTy a | none
  return ty.byteWidth ww

def noop : GhostOp → Bool
  | .castPosVal .. | .castMem .. | .uncastMem .. | .deposit ..
  | .alignStep .. | .alignWeaken .. | .promoteAtomic .. | .demoteAtomic .. => false
  | _ => true

theorem noopEq (ww : WordWidth) {op} (eq : noop op = true) :
    Conc.ghost ww ft s t op = some (s,t,.ghost) := by
  cases op <;> first | rfl | cases eq

theorem ghostSilent {op} (ty : ts.get x.scope.id = some ft) (eq : noop op = true) :
    Silent p ts (x,.step (.ghost op) e) (x,e) 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro D t fs h _
  refine ⟨ft,{t with expr := e},.ghost,by rw [h.id]; exact ty,⟨rfl,rfl,rfl⟩,
    ⟨h.toReal.pc e,rfl⟩,(fun bad => nomatch bad),rfl,?_,?_⟩
  · intro s c st get tid active
    exact (stepChoice h.pc st get tid active).mpr True.intro
  intro s c mm ext lim
  rw [execEq h.pc,exec,noopEq _ eq,ite_eq_right (fun k => k.1 rfl)]

def checkGhostLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : GhostOp) → Logged (Corr g Γ (x,.step (.ghost i) e) (y,.step (.ghost j) f))
  | .castPosVal d _ i _, .castPosVal d' _ i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .castMem _ d i .., .castMem _ d' i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .uncastMem d i _, .uncastMem d' i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .deposit d _ i .., .deposit d' _ i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        rw [h.ptr r1]
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .alignStep d .., .alignStep d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        exact doneStep sh (h.set d d' _) (fun bad => nomatch bad)))
  | .alignWeaken d .., .alignWeaken d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        exact doneStep sh (h.set d d' _) (fun bad => nomatch bad)))
  | .promoteAtomic i _ _ _ a, .promoteAtomic i' _ _ _ a' =>
    if ok : atomicWidth g.src.wordWidth ft a = atomicWidth g.src.wordWidth ft' a' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.ghost]
          unfold atomicWidth at ok
          cases l : ft.capTy a <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          cases r : ft'.capTy a' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          dsimp only [Simulation.someBind] at ok ⊢
          have eq := Option.some.inj ok
          rw [← g.width,eq,h.ptr r1,sh.heap,h.addr r1,h.view,h.tid]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          apply Runs.same; intro _
          split
          · apply Runs.same; rintro ⟨_,_,_⟩
            exact doneStep (sh.memory _) (h.wrote _) (fun bad => nomatch bad)
          exact Runs.fail))
    else .reject
  | .demoteAtomic i _ a .., .demoteAtomic i' _ a' .. =>
    if ok : atomicWidth g.src.wordWidth ft a = atomicWidth g.src.wordWidth ft' a' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.ghost]
          unfold atomicWidth at ok
          cases l : ft.capTy a <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          cases r : ft'.capTy a' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          dsimp only [Simulation.someBind] at ok ⊢
          have eq := Option.some.inj ok
          rw [← g.width,eq,h.ptr r1,sh.heap]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
    else .reject
  | a,b =>
    if ok : noop a = true ∧ noop b = true then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial) (accept (by
        intro o n e f t u s z c sh h
        rw [exec,exec,noopEq _ ok.1,noopEq _ ok.2]
        exact doneStep sh h (fun bad => nomatch bad)))
    else .reject

@[inline] def checkGhost (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : GhostOp) → Check (Corr g Γ (x,.step (.ghost i) e) (y,.step (.ghost j) f)) :=
  fun i j => (checkGhostLog (plainGo go) lt rt e f i j).toCheck

/-! ## Pack construction and elimination -/

def packed (x : Point) (slots vs : List Nat) (tag : Option Nat) :=
  let y := many (many x (slots.take vs.length)) (slots.drop vs.length)
  tag.elim y (fun d => y.write d)

theorem readOne (r : Reads x y [i] [j]) : ∃ k, x.file.lookup i = some k ∧ y.file.lookup j = some k := by
  obtain ⟨_,l,r⟩ := r
  rw [Verify.mapM_cons] at l r
  obtain ⟨_,a,l⟩ := option_bind_some l
  obtain ⟨_,b,r⟩ := option_bind_some r
  cases l; cases r
  exact ⟨_,a,b⟩

theorem keepRead {a : File} {d} (hit : a.lookup i = some j) (ne : i ≠ d) :
    (put (raiseFile a) d 0).lookup i = some (j+1) := by
  unfold put
  rw [File.setOther _ _ ne,lookupRaise,hit]; rfl

theorem Reads.after {k l a b} (r : Reads x y [i] [j]) (s : Reads x y [k] [l])
    (p : i ≠ a) (q : j ≠ b) (p' : k ≠ a) (q' : l ≠ b) :
    Reads (x.write a) (y.write b) [i,k] [j,l] := by
  obtain ⟨m,r,r'⟩ := readOne r
  obtain ⟨n,s,s'⟩ := readOne s
  refine ⟨[m+1,n+1],?_,?_⟩
  · rw [Verify.mapM_cons,show (x.write a).file.lookup i = _ from keepRead r p,
        Simulation.someBind,Verify.mapM_cons,show (x.write a).file.lookup k = _ from keepRead s p']; rfl
  rw [Verify.mapM_cons,show (y.write b).file.lookup j = _ from keepRead r' q,
      Simulation.someBind,Verify.mapM_cons,show (y.write b).file.lookup l = _ from keepRead s' q']; rfl


/-! ## Atomic operations and dependency propagation -/

theorem Reads.preserve (read : Reads x y [i] [j]) (len : ds.length = ds'.length)
    (l : i ∉ ds) (r : j ∉ ds') : Reads (many x ds) (many y ds') [i] [j] := by
  induction ds generalizing ds' x y with
  | nil => cases ds' <;> first | exact read | cases len
  | cons d ds ih =>
    cases ds' with
    | nil => cases len
    | cons d' ds' =>
      obtain ⟨_,a,b⟩ := readOne read
      have p := keepRead (d := d) a (fun eq => l (eq ▸ List.mem_cons_self))
      have q := keepRead (d := d') b (fun eq => r (eq ▸ List.mem_cons_self))
      apply ih (x := x.write d) (y := y.write d') (ds' := ds') _ (Nat.succ.inj len)
        (fun m => l (.tail _ m)) (fun m => r (.tail _ m))
      exact ⟨_,by rw [Verify.mapM_cons,show (x.write d).file.lookup i = _ from p]; rfl,
        by rw [Verify.mapM_cons,show (y.write d').file.lookup j = _ from q]; rfl⟩

theorem casEnable {ty weak succ fail scope scope' one one' des des' ok ok' cap sync tgt feat pack
    cap' sync' tgt' feat' pack'} (r : Reads x y [i] [j]) (args : Reads x y rs ss)
    (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) :
    Enable g ft ft' x y
      (.effect (.atomicCas ty weak succ fail scope i one rs des ds ok cap sync tgt feat pack))
      (.effect (.atomicCas ty weak succ fail scope' j one' ss des' ds' ok' cap' sync' tgt' feat' pack')) := by
  intro o n e f t u s z c p h lt rt ad
  rcases ad with zero | ⟨m,get,test⟩
  · exact .inl zero
  refine .inr ⟨m,by rw [p.rel.heap,g.width,h.pick r]; exact get,?_⟩
  intro ts ft₀ old vs col lookup read vals
  cases col.symm.trans p.col
  cases lookup.symm.trans lt
  rw [p.rel.heap,slotRead g.src.wordWidth eq,g.width] at read
  rw [h.read args] at vals
  rw [p.rel.heap,h.eff r,g.width]
  exact test _ _ old vs p.col' rt read vals

theorem casEq {ty exp des exp' des'} (sh : Match (Good g o n) s z) (h : Along g o n e f x y t u)
    (r : Reads x y [i] [j]) (args : Reads x y exp exp') (vals : Reads x y des des')
    (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) (len : ds.length = ds'.length)
    (l : i ∉ ds) (b : j ∉ ds') (c weak succ fail a a') :
    Runs (Next g o n e f ((many x ds).write a) ((many y ds').write a'))
      (Conc.cas g.src.wordWidth ft c s t ty weak succ fail i exp des ds a)
      (Conc.cas g.src.wordWidth ft' c z u ty weak succ fail j exp' des' ds' a') := by
  unfold Conc.cas
  rw [h.ptr r,sh.heap,h.read args,h.read vals,h.eff r]
  apply Runs.same; rintro ⟨_,_⟩
  dsimp only
  rw [h.pick r]
  apply Runs.same; intro m
  rw [slotRead g.src.wordWidth eq]
  iterate 3 (apply Runs.same; intro _)
  apply Runs.thenRun (observeEq sh h r len _ _ _)
  rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
  dsimp only at next mid ⊢
  split
  · exact doneStep next (mid.number _ _ _) (fun bad => nomatch bad)
  rw [next.heap]
  apply Runs.same; intro _
  apply Runs.same; intro _
  rw [slotBytes g.src.wordWidth eq]
  apply Runs.same; intro _
  apply Runs.thenRun (publishEq next mid (r.preserve len l b) _ _)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
  exact doneStep post (done.number _ _ _) (fun bad => nomatch bad)


/-! ## Effect validation -/

theorem mapSame {α β : Type} {as bs : List α} (len : as.length = bs.length) (b : β) :
    as.map (fun _ => b) = bs.map (fun _ => b) := by
  induction as generalizing bs with
  | nil => cases bs <;> first | rfl | cases len
  | cons a as ih =>
    cases bs with
    | nil => cases len
    | cons c bs => exact congrArg (b :: ·) (ih (Nat.succ.inj len))

def apart (r : Nat) (ds : List Nat) := ds.all fun d => decide (r ≠ d)
theorem apartOK (h : apart i ds = true) : i ∉ ds :=
  fun m => (of_decide_eq_true (allOk h _ m)) rfl

def checkEffectLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : EffectOp) → Logged (Corr g Γ (x,.step (.effect i) e) (y,.step (.effect j) f))
  | .ioEmit i _, .ioEmit i' _ =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        rw [h.word r1,sh.heap,h.tid]
        apply Runs.same; intro _
        exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
  | .mmioLoad d width i _, .mmioLoad d' width' i' _ =>
    if ok : width = width' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.word r1,sh.heap,h.tid]
          apply Runs.same; intro _
          exact doneStep (sh.memory _) (h.set d d' _) (fun bad => nomatch bad)))
    else .reject
  | .mmioStore width i j _, .mmioStore width' i' j' _ =>
    if ok : width = width' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.word r1,h.word r2,sh.heap,h.tid]
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
    else .reject
  | .cpuRelax _, .cpuRelax _ =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      (accept (by
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        exact doneStep sh h (fun bad => nomatch bad)))
  | .atomicWaitEq width i .., .atomicWaitEq width' i' .. =>
    if ok : width = width' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.ptr r1,sh.heap]
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh h (fun bad => nomatch bad)))
    else .reject
  | .fence kind _ rs ds, .fence kind' _ rs' ds' =>
    if ok : kind = kind' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y rs rs').implies (by
          intro r1
          obtain ⟨rfl,h2⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          have same : rs.isEmpty = rs'.isEmpty := by
            have l := r1.length
            cases rs <;> cases rs' <;> first | rfl | cases l
          rw [same,h.read r1]
          apply Runs.same; intro _
          obtain ⟨next,mid⟩ := barrier sh h kind
          apply Runs.same; intro _
          apply Runs.thenRun (mid.bind h2 _)
          intro _ _ post
          exact doneStep next post (fun bad => nomatch bad)))
    else .reject
  | .atomicStore ty ord _ i _ vs .., .atomicStore ty' ord' _ i' _ vs' .. =>
    if ok : ty = ty' ∧ ord = ord' ∧ Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,rfl,h3⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [← g.width,h.read r2,sh.heap]
          apply Runs.same; intro _
          rw [slotBytes g.src.wordWidth h3]
          apply Runs.same; intro _
          apply Runs.thenRun (publishEq sh h r1 _ _)
          rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,mid⟩
          exact doneStep post mid (fun bad => nomatch bad)))
    else .reject
  | .atomicRmw op width ord _ i _ j d .., .atomicRmw op' width' ord' _ i' _ j' d' .. =>
    if ok : op = op' ∧ width = width' ∧ ord = ord' ∧ d.toList.length = d'.toList.length ∧ apart i d.toList ∧ apart i' d'.toList then
      stepCheckLog go lt rt e f (many x d.toList) (many y d'.toList) (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,rfl,rfl,h4,h5,h6⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [sh.heap,h.pick r1,h.word r2]
          apply Runs.same; intro msg
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          rw [mapSame h4]
          apply Runs.thenRun (observeEq sh h r1 h4 _ _ _)
          rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
          apply Runs.thenRun (publishEq next mid (r1.preserve h4 (apartOK h5) (apartOK h6)) _ _)
          rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
          exact doneStep post done (fun bad => nomatch bad)))
    else .reject
  | .atomicLoad ty ord _ i _ _ _ _ _ ds _, .atomicLoad ty' ord' _ i' _ _ _ _ _ ds' _ =>
    if ok : ty = ty' ∧ ord = ord' ∧ ds.length = ds'.length ∧
        Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty then
      ((testReads x y [i] [i']).along (go (many x ds,e) (many y ds',f))).implies (by
        rintro ⟨r,tail⟩
        obtain ⟨rfl,rfl,len,eq⟩ := ok
        refine instrCorr lt rt ?_ ?_ tail
        · intro o n e f t u s z c p h _ _ ad
          dsimp only [demand] at ad ⊢
          rw [p.rel.heap,g.width,h.pick r]; exact ad
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        rw [← g.width,sh.heap,h.pick r]
        apply Runs.same; intro m
        rw [slotRead g.src.wordWidth eq]
        apply Runs.same; intro _
        apply Runs.thenRun (observeEq sh h r len _ _ _)
        rintro ⟨_,_⟩ ⟨_,_⟩ ⟨post,mid⟩
        exact doneStep post mid (fun bad => nomatch bad))
    else .reject
  | .atomicCas ty weak succ fail _ i _ exp des ds a .., .atomicCas ty' weak' succ' fail' _ i' _ exp' des' ds' a' .. =>
    if ok : ty = ty' ∧ weak = weak' ∧ succ = succ' ∧ fail = fail' ∧
        Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty ∧ ds.length = ds'.length ∧ apart i ds ∧ apart i' ds' then
      ((testReads x y [i] [i']).along ((testReads x y exp exp').along ((testReads x y des des').along
        (go ((many x ds).write a,e) ((many y ds').write a',f))))).implies (by
          obtain ⟨rfl,rfl,rfl,rfl,eq,len,l,b⟩ := ok
          rintro ⟨r,vals,rest,tail⟩
          refine instrCorr lt rt (casEnable r vals eq) ?_ tail
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [← g.width]
          exact casEq sh h r vals rest eq len (apartOK l) (apartOK b) c weak succ fail a a')
    else .reject
  | _,_ => .reject

@[inline] def checkEffect (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : EffectOp) → Check (Corr g Γ (x,.step (.effect i) e) (y,.step (.effect j) f)) :=
  fun i j => (checkEffectLog (plainGo go) lt rt e f i j).toCheck

/-! ## Memory validation -/

def checkMemLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : MemOp) → Logged (Corr g Γ (x,.step (.mem i) e) (y,.step (.mem j) f))
  | .load i _ _ _ _ ds _, .load i' _ _ _ _ ds' _ =>
    if ok : elem ft i = elem ft' i' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact loadEq sh h r1 h1 h2))
    else .reject
  | .take i _ _ _ _ _ ds _, .take i' _ _ _ _ _ ds' _ =>
    if ok : elem ft i = elem ft' i' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact loadEq sh h r1 h1 h2))
    else .reject
  | .store i _ _ _ _ vs, .store i' _ _ _ _ vs' =>
    if ok : elem ft i = elem ft' i' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact writeEq sh h r1 ok r2))
    else .reject
  | .put i _ _ _ _ _ vs _, .put i' _ _ _ _ _ vs' _ =>
    if ok : elem ft i = elem ft' i' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact writeEq sh h r1 ok r2))
    else .reject
  | .putTag tid k i .., .putTag tid' k' i' .. =>
    if ok : tid = tid' ∧ k = k' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,rfl⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width,g.schema]
          apply Runs.same; intro cl
          split
          · exact doneStep sh h (fun bad => nomatch bad)
          exact storeEq sh h r1 _ _))
    else .reject
  | .openPack _ _ _ _ rs _ ds zs _, .openPack _ _ _ _ rs' _ ds' zs' _ =>
    if ok : ds.length = ds'.length ∧ zs.length = zs'.length then
      stepCheckLog go lt rt e f (many (many x ds) zs) (many (many y ds') zs') (by unfold Enable; intros; trivial)
        ((testReads x y rs rs').implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          apply Runs.thenRun (h.unpack r1 h1 h2)
          intro _ _ mid
          exact doneStep sh mid (fun bad => nomatch bad)))
    else .reject
  | .splitCut a b _ i j, .splitCut a' b' _ i' j' =>
    stepCheckLog go lt rt e f (many x [a,b]) (many y [a',b']) (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh ((h.number a a' _).number b b' _) (fun bad => nomatch bad)))
  | .splitIdxPos a b d _ _ i j, .splitIdxPos a' b' d' _ _ i' j' =>
    stepCheckLog go lt rt e f (many x [a,b,d]) (many y [a',b',d']) (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh (h.split a b d a' b' d' _ _) (fun bad => nomatch bad)))
  | .lenJoin d i j, .lenJoin d' i' j' =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
  | .lenBytes d stride i, .lenBytes d' stride' i' =>
    if ok : stride = stride' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.nat r1]
          apply Runs.same; intro _
          exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
    else .reject
  | .oneLen d _, .oneLen d' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
  | .zeroLen d .., .zeroLen d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
  | .mkFnPtr d fn _, .mkFnPtr d' fn' _ =>
    if ok : fn = fn' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        (accept (by
          cases ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [sh.heap]
          apply Runs.same; intro _
          exact doneStep sh (h.number d d' _) (fun bad => nomatch bad)))
    else .reject
  | .ptrSplit a b stride i j _, .ptrSplit a' b' stride' i' j' _ =>
    if ok : stride = stride' ∧ i ≠ a ∧ i' ≠ a' ∧ j ≠ a ∧ j' ≠ a' then
      stepCheckLog go lt rt e f (many x [a,b]) (many y [a',b']) (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,h2,h3,h4,h5⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.ptr r1,h.nat r2]
          apply Runs.same; rintro ⟨_,_⟩
          have read : Reads (x.write a) (y.write a') [i,j] [i',j'] := Reads.after r1 r2 h2 h3 h4 h5
          apply Runs.thenRun (h.move r1 a a')
          intro _ _ mid
          apply Runs.same; intro _
          exact doneStep sh (mid.derive b b' _ (joinEq mid read)) (fun bad => nomatch bad)))
    else .reject
  | .ptrJoin d i _, .ptrJoin d' i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .mkClosure d _ _ i .., .mkClosure d' _ _ i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .ptrField d a tid k m i _, .ptrField d' a' tid' k' m' i' _ =>
    if ok : tid = tid' ∧ k = k' ∧ m = m' then
      stepCheckLog go lt rt e f (many x [d,a]) (many y [d',a']) (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,rfl,rfl⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.ptr r1,g.schema]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh (h.field d a d' a' _ _ _ (h.dependency r1)) (fun bad => nomatch bad)))
    else .reject
  | .pushStack k al _ _ _ _ a b d .., .pushStack k' al' _ _ _ _ a' b' d' .. =>
    if ok : k = k' ∧ al = al' ∧ x.stack.length * callFrameOverhead g.src.wordWidth ≤ inlineStackOverhead g.src.wordWidth ∧
        y.stack = [] then
      (go ((many x [a,b,d]).push,e) ((many y [a',b',d']).push,f)).implies (by
        obtain ⟨rfl,rfl,xs,ys⟩ := ok
        exact pushCorr lt rt xs ys)
    else .reject
  | .popStack i .., .popStack i' .. =>
    if ok : 0 < x.scope.hwDepth ∧ 0 < y.scope.hwDepth then
      stepCheckLog go lt rt e f (x.pop) (y.pop) (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          exact popEq sh h r1 h2))
    else .reject
  | .freeCell i .., .freeCell i' .. =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        dsimp only [Conc.free]
        rw [h.ptr r1,sh.heap]
        apply Runs.same; rintro ⟨_,_|_⟩
        case succ => exact Runs.fail
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
  | .staticPtr i j _ _ sid, .staticPtr i' j' _ _ sid' =>
    if ok : sid = sid' then
      stepCheckLog go lt rt e f (many x [i,j]) (many y [i',j']) (by unfold Enable; intros; trivial)
        (accept (by
          cases ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          unfold Prog.lookupStatic?
          rw [← g.width,g.statics,g.schema,sh.heap]
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh ((h.set i i' _).number j j' _) (fun bad => nomatch bad)))
    else .reject
  | .mkPack pid _ k _ _ tag slots _ vs .., .mkPack pid' _ k' _ _ tag' slots' _ vs' .. =>
    if ok : pid = pid' ∧ k = k' ∧ slots.length = slots'.length ∧ tag.isSome = tag'.isSome then
      stepCheckLog go lt rt e f (packed x slots vs tag) (packed y slots' vs' tag') (by unfold Enable; intros; trivial)
        ((testReads x y vs vs').implies (by
          intro r1
          obtain ⟨rfl,rfl,h3,h4⟩ := ok
          intro o n e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          have len := r1.length
          rw [g.packs,len,h3]
          apply Runs.same; intro _
          apply Runs.same; intro _
          have takeLen : (slots.take vs'.length).length = (slots'.take vs'.length).length := by
            rw [List.length_take,List.length_take,h3]
          apply Runs.thenRun (h.moves r1 takeLen)
          intro _ _ mid
          have dropLen : (slots.drop vs'.length).length = (slots'.drop vs'.length).length := by
            rw [List.length_drop,List.length_drop,h3]
          have post := mid.foldSet dropLen (.word 0)
          unfold packed
          rw [len]
          cases tag <;> cases tag' <;> first | cases h4 | skip
          · exact doneStep sh post (fun bad => nomatch bad)
          exact doneStep sh (post.number _ _ _) (fun bad => nomatch bad)))
    else .reject
  | _,_ => .reject

@[inline] def checkMem (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : MemOp) → Check (Corr g Γ (x,.step (.mem i) e) (y,.step (.mem j) f)) :=
  fun i j => (checkMemLog (plainGo go) lt rt e f i j).toCheck

/-! ## Arm destinations and branch simulation -/

def fields (x : Point) : List (Nat × Nat) → Point
  | [] => x
  | (a,b)::ds => fields (many x [a,b]) ds

def dest (x : Point) (k : NarrowCond) (i : Nat) :=
  match k with
  | .brNz _ d | .brLt _ _ d | .brLe _ _ d | .brSpawn _ _ _ _ _ d ..
  | .brAligned _ _ d | .brDivLen _ _ d | .brAdj _ _ _ d =>
    if i == 0 then x.write d else x
  | .brUnconsLen _ _ eq one tail => if i == 0 then x.write eq else many x [one,tail]
  | .brTakeBytes _ _ _ a b | .brPoolCastPod _ _ _ a b =>
    if i == 0 then many x [a,b] else x
  | .brLtIdx _ _ _ _ _ a b d r =>
    let y := many x [a,b,d]
    if i == 1 then y else y.write r
  | .brAllocCell _ _ _ _ _ _ a b d .. => if i == 0 then many x [a,b,d] else x
  | .brMatch _ _ _ _ (.pool arms) => fields x ((listGet arms i).getD [])
  | .brOpenPack _ _ _ _ _ _ arms =>
    match listGet arms i with
    | some a => many (many x a.valDsts) a.zeroWitDsts
    | none => x
  | _ => x

def ArmPost (g : World) (o : Options) (n : Nat) (e f : Expr) (x y : Point)
    (k k' : NarrowCond) (a b : Nat × Conc.Change) :=
  a.1 = b.1 ∧ Next g o n e f (dest x k a.1) (dest y k' b.1) a.2 b.2

def ArmSim (g : World) (ft ft' : FuncTypes) (x y : Point) (k k' : NarrowCond) :=
  ∀ {o n e f t u s z c}, EntriesOK g o n → Match (Good g o n) s z → Along g o n e f x y t u →
    Runs (ArmPost g o n e f x y k k') (Conc.narrow g.src ft c s t k) (Conc.narrow g.dst ft' c z u k')

theorem armDone {k k' : NarrowCond} {act act' i} (sh : Match (Good g o n) s z)
    (h : Along g o n e f (dest x k i) (dest y k' i) t u) (ne : act' ≠ .stackOverflow) (obs : observeAction act = observeAction act' := by rfl) :
    Runs (ArmPost g o n e f x y k k') (some (i,s,t,act)) (some (i,z,u,act')) :=
  Runs.pure ⟨rfl,sh,h,ne,obs⟩

theorem armBound {es : List Expr} {P : Nat → Expr → Nat → Prop}
    (h : ∀ i e, listGet es i = some e → ∃ k, P i e k) :
    ∃ K, ∀ i e, listGet es i = some e → ∃ k, k ≤ K ∧ P i e k := by
  induction es generalizing P with
  | nil => exact ⟨0,fun _ _ h => nomatch h⟩
  | cons e es ih =>
    obtain ⟨a,p⟩ := h 0 e rfl
    obtain ⟨b,t⟩ := ih (P := fun i => P (i+1)) (fun i => h (i+1))
    refine ⟨a+b,?_⟩
    intro i f get
    cases i with
    | zero => cases get; exact ⟨_,Nat.le_add_right ..,p⟩
    | succ i =>
      obtain ⟨k,le,h⟩ := t i f get
      exact ⟨_,by omega,h⟩

def Arms (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (es fs : List Expr) :=
  ∀ i e, listGet es i = some e →
    ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) (dest x k i,e) (dest y k' i,f)

theorem branchCorr {k k' es fs} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft')
    (rule : ArmSim g ft ft' x y k k') (arms : Arms g Γ x y k k' es fs) :
    Corr g Γ (x,.branch k es) (y,.branch k' fs) := by
  obtain ⟨cost,uniform⟩ := armBound (P := fun i e l =>
    ∃ f, listGet fs i = some f ∧ Bounded g (unlock Γ) (dest x k i,e) (dest y k' i,f) l)
    (es := es) (by
      intro i e hit
      obtain ⟨f,get,l,p⟩ := arms _ _ hit
      exact ⟨l,f,get,p⟩)
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR D t u ls ms s z c capL capR entries hyp ht hu suf pick
  have ad : AdmissibleChoice g.src s c := by
    refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
    rw [ht.pc]; trivial
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt) ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  dsimp only at tr ⊢
  obtain ⟨⟨i,v,w,ev⟩,hit,tr⟩ := option_bind_some tr
  obtain ⟨e,get,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨⟨j,v',w',ev'⟩,hit',eq,rel,mid,ne⟩ :=
    rule entries pick.rel (pick.along ht hu suf) _ hit
  change i = j at eq; subst j
  obtain ⟨_,small,f,get',tail⟩ := uniform _ _ get
  rw [hit',Simulation.someBind]
  dsimp only; rw [get']
  exact ⟨_,_,_,rfl,rel,(mid.pc e f).finish (later tail entries hyp small capL),ne⟩

theorem spawn {fn cs d k l h σ cs' d' k' l' h' σ'} (r : Reads x y rs ss) :
    ArmSim g ft ft' x y (.brSpawn fn rs cs k h d l σ) (.brSpawn fn ss cs' k' h' d' l' σ') := by
  intro o n e f t u s z c entries sh pair
  dsimp only [Conc.narrow]
  rw [← g.width,sh.tid]
  split
  · exact armDone sh pair (fun bad => nomatch bad)
  intro out tr
  obtain ⟨_,create,tr⟩ := option_bind_some tr
  unfold Conc.spawn at create ⊢
  obtain ⟨fn,get,create⟩ := option_bind_some create
  obtain ⟨vs,vals,create⟩ := option_bind_some create
  obtain ⟨child,run,create⟩ := option_bind_some create
  cases create; cases tr
  obtain ⟨fn',get',same,corr⟩ := entries _ _ get
  rw [sh.tid] at run
  obtain ⟨child',run'⟩ := startBoth run same
  have link := startPair 0 1 0 1 (fs := []) (gs := []) run run' same rfl
    (RegDep.empty : RegDep t.curView) (RegDep.empty : RegDep u.curView) (fun _ => rfl)
    pair.view pair.view (rfl : View.empty = View.empty) ⟨_,View.bot _⟩ ⟨_,View.bot _⟩ rfl (Nat.zero_le _) (fun _ _ => emptyStack) corr
  rw [pair.read r] at vals
  rw [get',Simulation.someBind,vals,Simulation.someBind,run']
  have rel : Match (Good g o n) {s with nextTid := z.nextTid+1} {z with nextTid := z.nextTid+1} :=
    ⟨sh.status,sh.heap,sh.caps,rfl,sh.nextAddr,sh.threads⟩
  rw [sh.tid]
  have init {child k fn} (run : Conc.startThread k fn vs = some child) :
      child.frameId = 0 ∧ child.nextFrameId = 1 ∧ child.callStack = [] ∧
      child.stackUsed = 0 ∧ child.relView = .empty := by
    unfold Conc.startThread at run
    have len : (fn.paramVals.map Prod.fst).length = vs.length := by
      obtain ⟨_,gd,_⟩ := option_bind_some run
      exact Nat.beq_eq.mp (passed gd)
    rw [Output.bindVals _ len] at run
    cases run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,i,j,l⟩ := init run
  obtain ⟨a',b',i',j',l'⟩ := init run'
  refine ⟨_,rfl,rfl,?_,pair.number d d' _,(fun bad => nomatch bad),rfl⟩
  dsimp only
  rw [a,b,i,j,l,a',b',i',j',l']
  exact rel.put _ link

def nzKind (ft : FuncTypes) (i : Nat) := match ft.valTy i with
  | some (.bits (.int _)) => some true
  | some (.len ..) => some false
  | _ => none

theorem indexedRead (read : Reads x y rs ss) (i : Nat) :
    Option.Rel (fun a b => Reads x y [a] [b]) (listGet rs i) (listGet ss i) := by
  obtain ⟨js,l,r⟩ := read
  induction rs generalizing i ss js with
  | nil =>
    cases l
    cases ss with
    | nil => exact .none
    | cons =>
      rw [Verify.mapM_cons] at r
      obtain ⟨_,_,r⟩ := option_bind_some r
      obtain ⟨_,_,r⟩ := option_bind_some r
      cases r
  | cons a rs ih =>
    rw [Verify.mapM_cons] at l
    obtain ⟨_,l₁,l⟩ := option_bind_some l
    obtain ⟨_,l₂,l⟩ := option_bind_some l
    cases l
    cases ss with
    | nil => cases r
    | cons b ss =>
      rw [Verify.mapM_cons] at r
      obtain ⟨_,r₁,r⟩ := option_bind_some r
      obtain ⟨_,r₂,r⟩ := option_bind_some r
      cases r
      cases i with
      | zero => exact .some ⟨_,by rw [Verify.mapM_cons,l₁]; rfl,by rw [Verify.mapM_cons,r₁]; rfl⟩
      | succ i => exact ih i _ l₂ r₂

theorem packEq {tag tag' : Option Nat} (h : Along g o n e f x y t u) (read : Reads x y rs ss)
    (tags : Reads x y tag.toList tag'.toList) (disc) :
    Conc.packArm t tag rs disc = Conc.packArm u tag' ss disc := by
  cases disc with
  | unit => rfl
  | tag =>
    have len := tags.length
    cases tag <;> cases tag' <;> first | rfl | exact h.nat tags | cases len
  | nicheZero i | nicheNull i =>
    have rel := indexedRead read i
    dsimp only [Conc.packArm]
    generalize listGet rs i = a, listGet ss i = b at rel ⊢
    cases rel with
    | none => rfl
    | some p =>
      dsimp only [Simulation.someBind]
      first | rw [h.nat p] | rw [h.get p]

theorem sameAt {α β : Type} {fn : α → β} {as bs : List α}
    (eq : as.map fn = bs.map fn) (i : Nat) :
    Option.Rel (fun a b => fn a = fn b) (listGet as i) (listGet bs i) := by
  induction as generalizing bs i with
  | nil => cases bs <;> first | exact .none | cases eq
  | cons a as ih =>
    cases bs with
    | nil => cases eq
    | cons b bs =>
      cases i with
      | zero => exact .some (List.cons.inj eq).1
      | succ i => exact ih (List.cons.inj eq).2 i

def armSize (a : OpenPackArmSpec) := (a.valDsts.length,a.zeroWitDsts.length)

theorem openEq {pid p q pv pv' cap cap'} {tag tag' : Option Nat} {as bs : List OpenPackArmSpec} (read : Reads x y rs ss)
    (tags : Reads x y tag.toList tag'.toList) (eq : as.map armSize = bs.map armSize) :
    ArmSim g ft ft' x y (.brOpenPack pid p pv tag rs cap as) (.brOpenPack pid q pv' tag' ss cap' bs) := by
  intro o n e f t u s z c _ sh h
  dsimp only [Conc.narrow]
  rw [g.packs]
  apply Runs.same; intro pd
  rw [packEq h read tags]
  apply Runs.same; intro i
  have rel := sameAt eq i
  cases ha : listGet as i <;> cases hb : listGet bs i <;> rw [ha,hb] at rel <;> cases rel <;> try exact Runs.fail
  rename_i size
  ·
    dsimp only [Simulation.someBind]
    apply Runs.thenRun (h.unpack read (congrArg Prod.fst size) (congrArg Prod.snd size))
    intro _ _ mid
    refine Runs.pure ⟨rfl,sh,?_,(fun bad => nomatch bad),rfl⟩
    dsimp only [dest]; rw [ha,hb]; exact mid

def clearFields (i : Nat) (ps : List (Nat × Nat)) :=
  ps.all fun p => decide (i ≠ p.1 ∧ i ≠ p.2)

theorem Along.fieldsEq {as bs : List (Nat × Nat)} (h : Along g o n e f x y t u)
    (eq : t.deps.get i = u.deps.get j) (len : as.length = bs.length)
    (l : clearFields i as = true) (r : clearFields j bs = true) (loc off : Nat) (fs : List FieldLayout) :
    fs.length = as.length →
    Along g o n e f (fields x as) (fields y bs)
      ((as.zip fs).foldl (fun u ((a,b),fld) => u.field loc off i a b fld) t)
      ((bs.zip fs).foldl (fun u ((a,b),fld) => u.field loc off j a b fld) u) := by
  intro size
  have stable (v : ThreadState) (k a b : Nat) (fld) (ne : k ≠ a ∧ k ≠ b) :
      (v.field loc off k a b fld).deps.get k = v.deps.get k := by
    dsimp only [ThreadState.field,ThreadState.derived,ThreadState.set]
    have er (d : RegDep v.acqView) : (d.erase b).get k = d.get k := by
      dsimp only [RegDep.get,RegDep.erase]; rw [SortedMap.find?_erase_ne _ ne.2]
    rw [er,RegDep.get_other _ ne.1]
  induction as generalizing x y t u bs fs with
  | nil => cases bs <;> first | exact h | cases len
  | cons p as ih =>
    cases bs with
    | nil => cases len
    | cons q bs =>
      cases fs with
      | nil => cases size
      | cons fld fs =>
        obtain ⟨a,b⟩ := p
        obtain ⟨a',b'⟩ := q
        obtain ⟨l₁,l₂⟩ := Bool.and_eq_true_iff.mp l
        obtain ⟨r₁,r₂⟩ := Bool.and_eq_true_iff.mp r
        exact ih (h.field a b a' b' loc off fld eq)
          ((stable t i a b fld (of_decide_eq_true l₁)).trans
            (eq.trans (stable u j a' b' fld (of_decide_eq_true r₁)).symm))
          (Nat.succ.inj len) l₂ r₂ fs (Nat.succ.inj size)

def matchKind (ft : FuncTypes) (i : Nat) := match ft.valTy i with
  | some (.ptr (.data k _) (.cell _) ..) => some (k,false)
  | some (.ptr (.data k _) (.pool ..) ..) => some (k,true)
  | _ => none

def compatible (i : Nat) (a : MatchArmSpecs) (j : Nat) (b : MatchArmSpecs) :=
  match a,b with
  | .cell as,.cell bs => decide (as.length = bs.length)
  | .pool as,.pool bs => decide (as.map List.length = bs.map List.length) &&
      as.all (clearFields i) && bs.all (clearFields j)
  | _,_ => false

theorem getMem {α : Type} {xs : List α} {v} (h : listGet xs i = some v) : v ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons a xs ih =>
    cases i with
    | zero => cases h; exact .head _
    | succ i => exact .tail _ (ih h)

theorem matchEq {tid one cap specs one' cap' specs'}
    (read : Reads x y [i] [j]) (ty : matchKind ft i = matchKind ft' j)
    (ok : compatible i specs j specs' = true) :
    ArmSim g ft ft' x y (.brMatch tid i one cap specs) (.brMatch tid j one' cap' specs') := by
  intro o n e f t u s z c _ sh h
  dsimp only [Conc.narrow,Conc.matchArm]
  rw [← g.width,g.schema,sh.heap,h.ptr read,h.eff read]
  unfold matchKind at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  rename_i v owner _ _; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty
  case none => cases owner <;> cases ty
  rename_i v; cases v <;> try (cases owner <;> cases ty)
  rename_i v owner' _ _; cases v <;> try (cases owner <;> cases ty)
  cases owner <;> cases owner' <;> cases ty
  all_goals
    dsimp only [Simulation.someBind]
    apply Runs.same; intro _
    apply Runs.same; intro cl
    apply Runs.same; rintro ⟨loc,off⟩
    apply Runs.same; intro _
    apply Runs.same; intro k
    apply Runs.same; intro arm
  · cases specs <;> cases specs' <;> try exact Runs.fail
    all_goals try exact False.elim (Bool.false_ne_true ok)
    rename_i as bs
    have eq : as.length = bs.length := of_decide_eq_true ok
    have hit := sameAt (fn := fun _ => ()) (as := as) (bs := bs)
      (mapSame eq ()) k
    dsimp only
    generalize listGet as k = a, listGet bs k = b at hit ⊢
    cases hit with
    | none => exact Runs.fail
    | some => exact armDone sh h (fun bad => nomatch bad)
  cases specs <;> cases specs' <;> try exact Runs.fail
  all_goals try exact False.elim (Bool.false_ne_true ok)
  rename_i as bs
  obtain ⟨ok,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,l⟩ := Bool.and_eq_true_iff.mp ok
  have hit := sameAt (fn := List.length) (as := as) (bs := bs) (of_decide_eq_true eq) k
  dsimp only
  cases a : listGet as k with
  | none => exact Runs.fail
  | some ds =>
    rw [a] at hit
    cases b : listGet bs k <;> rw [b] at hit <;> cases hit
    rename_i ds' len
    dsimp only [Simulation.someBind]
    rw [len]
    intro out run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    have size := Nat.beq_eq.mp (passed gd)
    rw [gd]
    refine ⟨_,rfl,rfl,sh,?_,(fun bad => nomatch bad),rfl⟩
    dsimp only [dest]
    rw [a,b]
    exact h.fieldsEq (h.dependency read) len (allOk l _ (getMem a))
      (allOk r _ (getMem b)) _ _ _ (size.symm.trans len.symm)


/-! ## Validation of narrowing conditions -/

def checkNarrow (g : World) (ft ft' : FuncTypes) (x y : Point) :
    (k k' : NarrowCond) → Check (ArmSim g ft ft' x y k k')
  | .brHasFeat isa _, .brHasFeat isa' _ =>
    if ok : isa = isa' then
      accept (by
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [sh.caps]
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brSwitch i m, .brSwitch i' m' =>
    if ok : m = m' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brSpawn fn rs .., .brSpawn fn' rs' .. =>
    if eq : fn = fn' then (testReads x y rs rs').implies (by cases eq; exact spawn) else reject
  | .brLt i j d, .brLt i' j' d' =>
    ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        split
        · exact armDone sh mid (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brLe i j d, .brLe i' j' d' =>
    ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        split
        · exact armDone sh mid (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brUnconsLen i _ a b d, .brUnconsLen i' _ a' b' d' =>
    (testReads x y [i] [i']).implies (by
        intro r1
        intro o n e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1]
        apply Runs.same; intro _
        split
        · exact armDone sh (h.set a a' _) (fun bad => nomatch bad)
        exact armDone sh ((h.set b b' _).number d d' _) (fun bad => nomatch bad))
  | .brTakeBytes i k _ a b, .brTakeBytes i' k' _ a' b' =>
    if ok : k = k' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          split
          · exact armDone sh ((h.set a a' _).number b b' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brLtIdx i j m _ _ a b d r, .brLtIdx i' j' m' _ _ a' b' d' r' =>
    ((testReads x y [i] [i']).both ((testReads x y [j] [j']).both (testReads x y [m] [m']))).implies (by
        rintro ⟨r1,r2,r3⟩
        intro o n e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2,h.nat r3]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.same; intro _
        split
        · exact armDone sh (h.split a b d a' b' d' _ _) (fun bad => nomatch bad)
        split <;> exact armDone sh ((h.split a b d a' b' d' _ _).number r r' _) (fun bad => nomatch bad))
  | .brAdj i m j d, .brAdj i' m' j' d' =>
    ((testReads x y [i] [i']).both ((testReads x y [j] [j']).both (testReads x y [m] [m']))).implies (by
        rintro ⟨r1,r2,r3⟩
        intro o n e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.ptr r1,h.ptr r2,h.nat r3]
        apply Runs.same; rintro ⟨_,_⟩
        apply Runs.same; rintro ⟨_,_⟩
        apply Runs.same; intro _
        split
        · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brAligned i al d, .brAligned i' al' d' =>
    if ok : al = al' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [sh.heap,h.addr r1]
          apply Runs.same; intro _
          split
          · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brDivLen i stride d, .brDivLen i' stride' d' =>
    if ok : stride = stride' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          split
          · exact armDone sh (h.number d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brPoolCastPod ty i j a b, .brPoolCastPod ty' i' j' a' b' =>
    if ok : ty = ty' then
      ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← g.width,g.schema,sh.heap,h.nat r2,h.addr r1]
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          split
          · apply Runs.thenRun (h.move r1 a a')
            intro _ _ mid
            split
            · exact armDone sh (mid.number b b' _) (fun bad => nomatch bad)
            exact armDone sh h (fun bad => nomatch bad)
          apply Runs.same; intro _
          apply Runs.thenRun (h.move r1 a a')
          intro _ _ mid
          split
          · exact armDone sh (mid.number b b' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brNz i d, .brNz i' d' =>
    if ok : nzKind ft i = nzKind ft' i' then
      (testReads x y [i] [i']).implies (by
          intro r1
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          unfold nzKind at ok
          cases l : ft.valTy i <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          case bits rep =>
            cases rep <;> try exact Runs.fail
            cases r : ft'.valTy i' <;> rw [r] at ok <;> try cases ok
            rename_i v; cases v <;> try cases ok
            rename_i rep; cases rep <;> try cases ok
            dsimp only [Simulation.someBind]
            apply Runs.thenRun (h.move r1 d d')
            intro _ _ mid
            split
            · exact armDone sh mid (fun bad => nomatch bad)
            exact armDone sh h (fun bad => nomatch bad)
          cases r : ft'.valTy i' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          case bits rep => cases rep <;> cases ok
          dsimp only [Simulation.someBind]
          split
          · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brOpenPack pid _ _ tag rs _ as, .brOpenPack pid' _ _ tag' rs' _ as' =>
    if ok : pid = pid' ∧ as.map armSize = as'.map armSize then
      ((testReads x y rs rs').both (testReads x y tag.toList tag'.toList)).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,h2⟩ := ok
          exact openEq r1 r2 h2)
    else reject
  | .brMatch tid i _ _ spec, .brMatch tid' i' _ _ spec' =>
    if ok : tid = tid' ∧ matchKind ft i = matchKind ft' i' ∧ compatible i spec i' spec' = true then
      (testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,h2,h3⟩ := ok
          exact matchEq r1 h2 h3)
    else reject
  | .brAllocCell i j al _ _ _ a b d .., .brAllocCell i' j' al' _ _ _ a' b' d' .. =>
    if ok : al = al' then
      ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← g.width,h.nat r1,h.nat r2,sh.nextAddr]
          apply Runs.same; intro _
          split
          · exact armDone sh h (fun bad => nomatch bad)
          apply Runs.same; intro _
          unfold Conc.allocate
          rw [sh.heap,sh.nextAddr]
          cases z.heap.allocBlock g.src.wordWidth _ _ _ false with
          | none => exact armDone sh h (fun bad => nomatch bad)
          | some p =>
            obtain ⟨l,heap⟩ := p
            exact armDone (sh.alloc _ _) (h.alloc a b d a' b' d' _ _) (fun bad => nomatch bad))
    else reject
  | _,_ => reject


/-! ## Thread join and external calls -/

theorem joinCorr {c₁ c₂ ks ls q q'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (r : Reads x y [i] [j])
    (len : ss.length = rs.length) (tail : Corr g (unlock Γ) (many x rs,e) (many y ss,f)) :
    Corr g Γ (x,.threadJoin i c₁ rs ks q e) (y,.threadJoin j c₂ ss ls q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR entries hyp ht hu suf pick
  have h := pick.along ht hu suf
  obtain ⟨_,_,found,_,_,_,choice⟩ := pick.ad
  cases found.symm.trans pick.dst
  rw [hu.pc] at choice
  obtain ⟨k,child',vs,num,ne,hit,done,free⟩ := choice
  have pair := pick.rel.threads k
  rw [hit] at pair
  generalize get : s.threads.find? k = opt at pair
  cases pair with
  | some pair =>
    rename_i child
    have read := (h.nat r).trans num
    have tid := pick.tid.trans pick.tid'.symm
    have ad : AdmissibleChoice g.src s c := by
      refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
      rw [ht.pc]
      exact ⟨_,_,vs,read,by rw [tid]; exact ne,get,pair.done.trans done,pair.joined.trans free⟩
    apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt) ad
    intro v w act tr
    rw [Conc.transition,ht.pc] at tr
    rw [Conc.transition,hu.pc]
    dsimp only at tr ⊢
    rw [read,Simulation.someBind,get,Simulation.someBind,pair.done,done,pair.joined,tid] at tr
    rw [num,Simulation.someBind,hit,Simulation.someBind,done]
    obtain ⟨_,gd,tr⟩ := option_bind_some tr
    rw [gd]
    obtain ⟨_,foundVs,tr⟩ := option_bind_some tr
    cases foundVs
    obtain ⟨th,bind,tr⟩ := option_bind_some tr
    cases tr
    rw [pair.view] at bind
    obtain ⟨_,run,post⟩ := (h.advance child'.curView).bind len.symm vs _ bind
    rw [Simulation.someBind,Simulation.someBind,run]
    exact ⟨_,_,_,rfl,pick.rel.put k (t := {child with completed := some vs, joined := true})
      (u := {child' with completed := some vs, joined := true})
      ⟨pair.tid,rfl,rfl,pair.view,fun a => nomatch a.2⟩,
      (post.pc e f).finish (later tail entries hyp (Nat.le_refl _) capL),(fun bad => nomatch bad),rfl⟩

theorem terminal (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (plain : Plain e = true)
    (sim : ∀ {o n t u s z c}, Match (Good g o n) s z → Along g o n e f x y t u →
      Runs (Next g o n e f x y) (Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c)
        (Conc.transition g.dst ft' o.mm o.ext o.limit z u c)) : Corr g Γ (x,e) (y,f) := by
  refine ⟨0,?_⟩
  intro o n L B _ _ entries hyp
  have lift (n) (prev : Satisfies g o n (x,e) (y,f) L B) : Satisfies g o (n+1) (x,e) (y,f) L B := by
    apply liftSat prev
    intro D t u fs gs s z c ht hu suf pick
    apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
      (pick.choice (plainChoice ht.pc plain))
    intro v w act tr
    obtain ⟨⟨_,_,_⟩,run,sh,post,ne⟩ := sim pick.rel (pick.along ht hu suf) _ tr
    exact ⟨_,_,_,run,sh,post.finish (prev.relax (Nat.zero_le _) (Nat.zero_le _)),ne⟩
  clear entries hyp
  induction n with
  | zero => exact lift _ zeroSat
  | succ n ih => exact lift _ ih

theorem externalForm {id decl} (flag : p.hasExtern = true) (get : p.lookupExtern? id = some decl)
    (t s ext limit rs ds e) :
    Conc.call p ext limit s t (.extern id) rs ds e =
    (if t.stackUsed + callFrameOverhead p.wordWidth + decl.stackBytes > limit then some (Conc.overflow s t)
    else do
      let (vs,h) ← ext id (← rs.mapM t.regs.find?) s.heap
      let u ← t.bindVals ds vs
      return ({s with heap := h,nextAddr := Conc.highWater h.raw s.nextAddr},{u with expr := e},.extern id)) := by
  unfold Conc.call
  dsimp only
  split
  · rename_i over
    rw [ite_eq_left (Nat.lt_of_lt_of_le over (Nat.le_add_right ..))]; rfl
  rw [flag,get]
  rfl

theorem externalCorr {id decl cs cs' σ σ' q q' es es'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (flag : g.src.hasExtern = true) (get : g.src.lookupExtern? id = some decl)
    (reads : Reads x y rs ss) (len : ds.length = ds'.length)
    (tail : Corr g (unlock Γ) (many x ds,e) (many y ds',f)) :
    Corr g Γ (x,.call (.extern id) rs cs ds es σ q e) (y,.call (.extern id) ss cs' ds' es' σ' q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR D t u fs gs s z c capL capR entries hyp ht hu suf pick
  have h := pick.along ht hu suf
  have ad := pick.choice (plainChoice ht.pc rfl)
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have a := ht.toReal.size xs
  have b := hu.toReal.size ys
  have get' : g.dst.lookupExtern? id = some decl := by unfold Prog.lookupExtern?; rw [← g.ext]; exact get
  have flag' := g.foreign.symm.trans flag
  by_cases over : D.size + callFrameOverhead g.src.wordWidth + decl.stackBytes > o.limit
  · apply pick.overflow l r ad
    · intro small
      rw [Conc.transition,ht.pc]; dsimp only
      rw [externalForm flag get,a,Options.bound,small,ite_eq_right (by decide : ¬ false = true),ite_eq_left over]
      exact ⟨_,rfl⟩
    intro _
    rw [Conc.transition,hu.pc]; dsimp only
    rw [externalForm flag' get',← g.width,b,ite_eq_left over]
    exact ⟨_,rfl⟩
  apply pick.sync l r ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  dsimp only at tr ⊢
  rw [externalForm flag get,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_gt over) (o.room g.src.wordWidth))),
    pick.rel.heap,h.read reads,pick.rel.nextAddr] at tr
  rw [externalForm flag' get',← g.width,b,ite_eq_right over]
  obtain ⟨_,vals,tr⟩ := option_bind_some tr
  obtain ⟨⟨_,_⟩,oracle,tr⟩ := option_bind_some tr
  obtain ⟨_,bind,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨_,run,mid⟩ := h.bind len _ _ bind
  rw [vals,Simulation.someBind,oracle,Simulation.someBind]; dsimp only
  rw [run]
  exact ⟨_,_,_,rfl,pick.rel.alloc _ _,(mid.pc e f).finish (later tail entries hyp (Nat.le_refl _) capL),(fun bad => nomatch bad),rfl⟩


/-! ## Control transfers, symbolic subsumption and the recursive checker -/

/- Backedge certificate. A renaming of value symbols witnesses inclusion
in an earlier simulation relation. It need not be injective. -/
-- Most variables on a control edge are framed. Translate those symbols
-- by the common depth difference and record only the exceptions.
structure Renaming where
  delta : Nat
  limit : Nat := 0
  exceptions : Sub := .nil

def Renaming.apply (σ : Renaming) (i : Nat) :=
  if i < σ.limit then (σ.exceptions.get i).getD (i + σ.delta) else i + σ.delta

abbrev Slots := Verify.Table (Option (Nat × Nat))

def collectMappings (u v : Nat) : Slots → Slots → Renaming → Renaming
  | .node a l r, .node b m n, σ =>
    let t := match a,b with
      | some (some (i,h)), some (some (j,k)) =>
        let x := i + (u - h)
        let y := j + (v - k)
        if x + σ.delta == y then σ else
          ⟨σ.delta,max σ.limit (x+1),σ.exceptions.put x y⟩
      | _,_ => σ
    collectMappings u v r n (collectMappings u v l m t)
  | _,_,σ => σ

def mappings (a b c d : File) : Renaming :=
  collectMappings a.shift b.shift a.map b.map
    (collectMappings c.shift d.shift c.map d.map ⟨b.shift - a.shift,0,.nil⟩)

def slotOK (σ : Renaming) (u v : Nat)
    (a b : Option (Option (Nat × Nat))) : Bool :=
  match a with
  | some (some (i,h)) =>
    match b with
    | some (some (j,k)) => j + (v - k) == σ.apply (i + (u - h))
    | _ => false
  | _ => true

-- Traverse corresponding paths together. A missing target subtree
-- discharges only erased entries.
def compatibleSlots (σ : Renaming) (u v : Nat) : Slots → Slots → Bool
  | .nil, _ => true
  | .node a l r, .nil => slotOK σ u v a none &&
      compatibleSlots σ u v l .nil && compatibleSlots σ u v r .nil
  | .node a l r, .node b m n => slotOK σ u v a b &&
      compatibleSlots σ u v l m && compatibleSlots σ u v r n

theorem compatibleSlotsRead {σ : Renaming} {u v : Nat} {s t : Slots}
    (ok : compatibleSlots σ u v s t = true) (k n : Nat) :
    slotOK σ u v (Verify.Table.read k n s) (Verify.Table.read k n t) = true := by
  induction n generalizing s t with
  | zero =>
    cases s with
    | nil => rfl
    | node =>
      cases t <;> rw [compatibleSlots] at ok <;>
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  | succ n ih =>
    cases s with
    | nil => rfl
    | node a l r =>
      cases t with
      | nil =>
        rw [compatibleSlots] at ok
        obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
        have b := (Bool.and_eq_true_iff.mp ab).2
        rw [Verify.Table.read,Verify.Table.read]
        have empty : Verify.Table.read (α := Option (Nat × Nat)) k n .nil = none := by cases n <;> rfl
        split
        · have e := ih c; rw [empty] at e; exact e
        · have e := ih b; rw [empty] at e; exact e
      | node b m z =>
        rw [compatibleSlots] at ok
        obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
        rw [Verify.Table.read,Verify.Table.read]
        split
        · exact ih c
        exact ih (Bool.and_eq_true_iff.mp ab).2

def covers (σ : Renaming) (a b : File) := compatibleSlots σ a.shift b.shift a.map b.map

theorem covered {σ : Renaming} (ok : covers σ a b = true) (hit : a.lookup i = some j) :
    b.lookup i = some (σ.apply j) := by
  have h : slotOK σ a.shift b.shift (a.map.get i) (b.map.get i) = true :=
    compatibleSlotsRead ok _ _
  unfold File.lookup at hit ⊢
  generalize a.map.get i = left at hit h
  generalize b.map.get i = right at h ⊢
  rcases left with _ | (_ | ⟨x,n⟩) <;> cases hit
  rcases right with _ | (_ | ⟨y,m⟩) <;> try cases h
  exact congrArg some (Nat.beq_eq.mp h)

-- Jump targets and continuations share the original syntax. Lean's checked
-- pointer shortcut falls back to structural equality on distinct allocations.
def samePC (a b : Expr) : Bool := decide (a = b)

def sameLoop (a b : Option JoinTarget) : Bool := decide (a = b)

def sameJump (a b : Option (JoinTarget × Option JoinTarget)) : Bool := decide (a = b)

-- A backedge compares each side with its own header. Suspended callers
-- keep their control state, but their symbols rise with the active file.
def coversStack (σ : Renaming) : List Saved → List Saved → Bool
  | [], [] => true
  | a::as, b::bs =>
    decide (a.scope.id = b.scope.id ∧ a.scope.joins = b.scope.joins ∧
      a.scope.loop = b.scope.loop ∧ a.scope.hwDepth = b.scope.hwDepth ∧
      a.ds = b.ds ∧ a.next = b.next) &&
    covers σ a.scope.file b.scope.file && coversStack σ as bs
  | _, _ => false

theorem coversStackSound {σ : Renaming} {xs ys : List Saved} {rest : Rest}
    (ok : coversStack σ xs ys = true) (h : Frames D rest ys fs) :
    xs.length = ys.length ∧
    Frames {D with val := fun i => D.val (σ.apply i), dep := fun i => D.dep (σ.apply i)}
      rest xs fs := by
  induction h generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,.nil⟩
    | cons => cases ok
  | cons hd _ ih =>
    cases xs with
    | nil => cases ok
    | cons a as =>
      rw [coversStack] at ok
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨eq,file⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨i,j,l,k,d,n⟩ := of_decide_eq_true eq
      obtain ⟨len,frames⟩ := ih tail
      refine ⟨congrArg Nat.succ len,.cons ⟨hd.id.trans i.symm,?_,?_,hd.le,?_,
        hd.loop.trans l.symm,hd.hw.trans k.symm,hd.ds.trans d.symm,hd.next.trans n.symm⟩ frames⟩
      · intro r v m; exact hd.regs.get (covered file m)
      · intro r v m; exact hd.deps _ _ (covered file m)
      rw [j]; exact hd.jumps

def subsumes (σ : Renaming) (a b : CodeAt) : Bool :=
  let x := a.1
  let y := b.1
  (samePC a.2 b.2 && sameLoop x.scope.loop y.scope.loop &&
      decide (x.scope.id = y.scope.id ∧ x.scope.hwDepth = y.scope.hwDepth)) &&
    (x.scope.joins.keys.all fun r => sameJump (y.scope.joins.lookup r) (x.scope.joins.lookup r)) &&
    covers σ x.file y.file && coversStack σ x.stack y.stack

theorem coverSound {σ : Renaming} (ok : subsumes σ a₁ a₂ = true) (h : AtPC ww D a₂ t fs) :
    AtPC ww {D with val := fun i => D.val (σ.apply i), dep := fun i => D.dep (σ.apply i)} a₁ t fs := by
  obtain ⟨ok,stack⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨len,frames⟩ := coversStackSound stack h.frames
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,j⟩ := Bool.and_eq_true_iff.mp eq
  obtain ⟨pc,eq⟩ := Bool.and_eq_true_iff.mp eq
  obtain ⟨pc,l⟩ := Bool.and_eq_true_iff.mp pc
  have pc : a₁.2 = a₂.2 := of_decide_eq_true pc
  have l : a₁.1.scope.loop = a₂.1.scope.loop := of_decide_eq_true l
  obtain ⟨i,k⟩ := of_decide_eq_true eq
  refine ⟨⟨h.id.trans i.symm,?_,?_,h.cv,h.av,h.rv,h.sv,?_,h.loop.trans l.symm,
    h.hw.trans k.symm,frames,?_,?_⟩,h.pc.trans pc.symm⟩
  · intro r d m; exact h.regs.get (covered ok m)
  · intro r d m; exact h.deps _ _ (covered ok m)
  · intro r z hit
    have same : a₂.1.scope.joins.lookup r = a₁.1.scope.joins.lookup r :=
      of_decide_eq_true (allOk j r (a₁.1.scope.joins.complete _ _ hit))
    exact h.jumps _ _ (same.trans hit)
  · rw [len]; exact h.flat
  rw [len]; exact h.used

def closed (g : World) (Γ : List Goal) (a b : CodeAt) : Check (Corr g Γ a b) :=
  let hit := fun pair : Goal =>
    !(pair.guarded || pair.targetPending) && (StructOpt.samePC pair.left.2 a.2 && StructOpt.samePC pair.right.2 b.2) &&
    let σ := mappings pair.left.1.file a.1.file pair.right.1.file b.1.file
    subsumes σ pair.left a && subsumes σ pair.right b
  match found : Γ.find? hit with
  | none => reject
  | some pair => accept (by
    refine ⟨0,?_⟩
    intro o n L B _ _ _ hyp m le D t u fs gs ht hu suf
    have mem := List.mem_of_find?_eq_some found
    have ok : hit pair = true := List.find?_some found
    obtain ⟨act,both⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
    have ready := (Bool.and_eq_true_iff.mp act).1
    have delayed : pair.targetPending = false := by
      cases eq : pair.targetPending <;> first | rfl | rw [eq,Bool.or_true] at ready; cases ready
    have paid : pair.guarded = false := by
      cases eq : pair.guarded <;> first | rfl | rw [eq,Bool.true_or] at ready; cases ready
    have q := hyp pair mem
    rw [delayed,paid] at q
    exact q le (coverSound l ht) (coverSound r hu) suf)

structure Quiet (p : Prog) (ts : ProgTypes) (a : CodeAt) where
  out : CodeAt
  need : Nat
  proof : Silent p ts a out need

def quiet (inlineCall : Bool) (p : Prog) (ts : ProgTypes) (x : Point) :
    (e : Expr) → Option (Quiet p ts (x,e))
  | .jp k ps cs q b e =>
    match ty : ts.get x.scope.id with
    | some _ => some ⟨_,_,jpSilent ty k ps cs q b⟩
    | none => none
  | .jmp k rs cs w =>
    match ty : ts.get x.scope.id, hit : x.scope.joins.lookup k,
        read : rs.mapM (fun d => x.file.lookup d) with
    | some _, some ((ds,f),l), some js =>
      if len : ds.length = js.length then
        some ⟨_,_,edgeSilent (l := l) (f := f) ty read len rfl (by
          intro D t fs h s c mm ext lim
          have ⟨j,r⟩ := h.jumps _ _ hit
          rw [Conc.transition,h.pc]
          dsimp only; rw [j,r]; rfl)⟩
      else none
    | _,_,_ => none
  | .loop rs cs w ps es q b =>
    match ty : ts.get x.scope.id, read : rs.mapM (fun d => x.file.lookup d) with
    | some _, some js =>
      if len : (ps.map Prod.fst).length = js.length then
        some ⟨_,_,edgeSilent (l := some (ps.map Prod.fst,b)) (f := b) ty read len rfl (by
          intro D t fs h s c mm ext lim
          rw [Conc.transition,h.pc])⟩
      else none
    | _,_ => none
  | .contLoop rs cs w =>
    match ty : ts.get x.scope.id, hit : x.scope.loop,
        read : rs.mapM (fun d => x.file.lookup d) with
    | some _, some (ds,f), some js =>
      if len : ds.length = js.length then
        some ⟨_,_,edgeSilent (l := some (ds,f)) (f := f) ty read len rfl (by
          intro D t fs h s c mm ext lim
          have eq := h.loop.trans hit
          rw [Conc.transition,h.pc]
          dsimp only; rw [eq,Simulation.someBind]
          rw [← eq,← show t.expr = .contLoop rs cs w from h.pc])⟩
      else none
    | _,_,_ => none
  | .call (.direct k) rs cs ds es σ q e =>
    if !inlineCall then none else
    match ty : ts.get x.scope.id, hit : p.lookupFunc? k,
        read : rs.mapM (fun d => x.file.lookup d) with
    | some _, some f, some js =>
      if ok : inlineCall = true ∧ (f.paramVals.map Prod.fst).length = js.length ∧
          x.stack.length * callFrameOverhead p.wordWidth + callFrameOverhead p.wordWidth ≤ inlineStackOverhead p.wordWidth then
        some ⟨_,_,callSilent ty hit read ok.2.1 ok.2.2 cs es σ q⟩
      else none
    | _,_,_ => none
  | .ret rs cs w =>
    match ty : ts.get x.scope.id, hit : x.stack, read : rs.mapM (fun d => x.file.lookup d) with
    | some _, a::_, some js =>
      if len : x.scope.hwDepth = 0 ∧ a.ds.length = js.length then
        some ⟨_,_,retSilent ty len.1 hit read len.2 cs w⟩
      else none
    | _,_,_ => none
  | .step (.ghost op) _ =>
    match ty : ts.get x.scope.id with
    | some _ => if eq : noop op then some ⟨_,_,ghostSilent ty eq⟩ else none
    | _ => none
  | _ => none

def checkArmsLog (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (go : TraceGo g (unlock Γ)) (n : Nat) :
    (es fs : List Expr) → Logged (∀ i e, listGet es i = some e →
      ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) (dest x k (n+i),e) (dest y k' (n+i),f))
  | [], [] => .plain (accept (fun _ _ h => nomatch h))
  | e::es, f::fs =>
    (((go (dest x k n,e) (dest y k' n,f)).via (.arm n)).both
      (checkArmsLog g Γ x y k k' go (n+1) es fs)).implies (by
        intro h i a get
        cases i with
        | zero => cases get; exact ⟨_,rfl,h.1⟩
        | succ i =>
          rw [show n + i.succ = n+1+i by rw [Nat.add_comm n 1,Nat.add_assoc,
            Nat.add_comm 1 (n+i),Nat.add_succ]]
          exact h.2 i a get)
  | _,_ => .reject

@[inline] def checkArms (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (go : ∀ a b, Check (Corr g (unlock Γ) a b)) (n : Nat) :
    (es fs : List Expr) → Check (∀ i e, listGet es i = some e →
      ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) (dest x k (n+i),e) (dest y k' (n+i),f)) :=
  fun es fs => (checkArmsLog g Γ x y k k' (plainGo go) n es fs).toCheck

def syncCheckLog (g : World) (Γ : List Goal) (x y : Point) (go : TraceGo g (unlock Γ))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .ret rs .., .ret ss .. =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ x.scope.hwDepth = 0 ∧ y.scope.hwDepth = 0 then
      Logged.plain <| (testReads x y rs ss).implies (retCorr lt rt ok.1 ok.2.1 ok.2.2.1 ok.2.2.2)
    else .reject
  | .step (.pure op rs d) e,.step (.pure op' ss d') f =>
    if ok : stripFeat op = stripFeat op' ∧ width ft op rs = width ft' op' ss then
      stepCheckLog (unaryGo go) lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y rs ss).implies fun h => pureStep h ok.1 ok.2)
    else .reject
  | .step (.ghost i) e,.step (.ghost j) f => (checkGhostLog go lt rt e f i j).via .unary
  | .step (.mem i) e,.step (.mem j) f => (checkMemLog go lt rt e f i j).via .unary
  | .step (.effect i) e,.step (.effect j) f => (checkEffectLog go lt rt e f i j).via .unary
  | .exit i _,.exit j _ =>
    Logged.plain <| (testReads x y [i] [j]).implies (by
      intro r
      apply terminal lt rt rfl
      intro o n t u s z c sh h
      rw [Conc.transition,Conc.transition,h.left,h.right]
      dsimp only
      rw [h.word r]
      apply Runs.same; intro _
      exact doneStep (sh.stop _) h (fun bad => nomatch bad))
  | .trap _,.trap _ => Logged.plain <| accept (by
      apply terminal lt rt rfl
      intro o n t u s z c sh h
      rw [Conc.transition,Conc.transition,h.left,h.right]
      exact doneStep (sh.stop _) h (fun bad => nomatch bad))
  | .tailCall k rs ..,.tailCall l ss .. =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ x.scope.hwDepth = 0 ∧ y.scope.hwDepth = 0 then
      Logged.plain <| ((testTarget x y k l).both (testReads x y rs ss)).implies fun h =>
        tailCorr lt rt ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 h.1 h.2
    else .reject
  | .call (.extern i) rs _ ds _ _ _ e,.call (.extern j) ss _ ds' _ _ _ f =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ i = j ∧ g.src.hasExtern = true ∧ ds.length = ds'.length then
      match get : g.src.lookupExtern? i with
      | some _ => ((testReads x y rs ss).along (unaryGo go (many x ds,e) (many y ds',f))).implies (by
          obtain ⟨xs,ys,rfl,flag,len⟩ := ok
          intro h; exact externalCorr lt rt xs ys flag get h.1 len h.2)
      | none => .reject
    else .reject
  | .call k rs _ ds _ _ _ e,.call l ss _ ds' _ _ _ f =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ ds.length = ds'.length then
      ((testTarget x y k l).along ((testReads x y rs ss).along
        (unaryGo go (many x ds,e) (many y ds',f)))).implies fun h =>
          callCorr lt rt ok.1 ok.2.1 h.1 h.2.1 ok.2.2 h.2.2
    else .reject
  | .branch k es,.branch k' fs =>
    ((checkNarrow g ft ft' x y k k').along (checkArmsLog g Γ x y k k' go 0 es fs)).implies (by
      intro h; apply branchCorr lt rt h.1
      intro i e hit
      have out := h.2 i e hit
      rw [Nat.zero_add] at out; exact out)
  | .threadJoin i _ rs _ _ e,.threadJoin j _ ss _ _ f =>
    if len : ss.length = rs.length then
      ((testReads x y [i] [j]).along (unaryGo go (many x rs,e) (many y ss,f))).implies
        fun h => joinCorr lt rt h.1 len h.2
    else .reject
  | _,_ => .reject

@[inline] def syncCheck (g : World) (Γ : List Goal) (x y : Point) (go : ∀ a b, Check (Corr g (unlock Γ) a b))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (syncCheckLog g Γ x y (plainGo go) lt rt e f).toCheck

def sameDirect : Expr → Expr → Bool
  | .call (.direct i) ..,.call (.direct j) .. => i == j
  | _,_ => false

-- A cut shares the certificate for a join body between all incoming
-- edges. A loop additionally assumes its own header one rank lower.
theorem cut {a b : CodeAt} (body : Corr g Γ a₁ b₁)
    (tail : Corr g (⟨a₁,b₁,false,false⟩::Γ) a b) : Corr g Γ a b := by
  obtain ⟨l,body⟩ := body
  obtain ⟨r,tail⟩ := tail
  refine ⟨r+l,?_⟩
  intro o n L B a b entries hyp
  apply tail o n L B (by omega) (by omega) entries
  intro i mem
  cases mem with
  | head =>
    exact body o n (L+r) (B+r) (by omega) (by omega) entries (hyp.mono (by omega) (by omega) (by omega))
  | tail _ m => exact hyp.mono (l := L) (r := B) (Nat.le_add_right r l) (by omega) (by omega) _ m

theorem loopCut (body : Corr g (⟨a₁,b₁,true,true⟩::Γ) a₁ b₁) : Corr g Γ a₁ b₁ := by
  obtain ⟨k,body⟩ := body
  refine ⟨k+k,?_⟩
  intro o n L B a b entries hyp
  suffices Satisfies g o (n+1) a₁ b₁ (max L k) (max B k) from
    this.relax (Nat.le_max_left ..) (Nat.le_max_left ..)
  have tail : Hyp g o (n+1) (max L k) (max B k) k Γ :=
    hyp.mono (by omega) (by omega) (by omega)
  clear hyp
  induction n with
  | zero =>
    apply body o 0 _ _ (by omega) (by omega) entries
    intro i mem
    cases mem with
    | head => exact zeroSat
    | tail _ m => exact tail _ m
  | succ n ih =>
    apply body o (n+1) _ _ (by omega) (by omega) entries
    intro i mem
    cases mem with
    | head =>
      have q := ih entries.down tail.down
      exact q.relax (by dsimp; omega) (by dsimp; omega)
    | tail _ m => exact tail _ m

abbrev Recur (g : World) := Bool → ∀ Γ, Go g Γ

@[inline] def plainRecur (go : Recur g) : TraceRecur g :=
  fun p Γ => plainGo (go p Γ)

-- Only control transfers can land on a previously certified header.
def followLog (g : World) (go : TraceRecur g) (edge : Expr) (preferRight : Bool)
    (Γ : List Goal) (a b : CodeAt) : Logged (Corr g Γ a b) :=
  match edge with
  | .jmp .. | .loop .. | .contLoop .. | .ret .. =>
    let hit := Logged.plain (closed g Γ a b)
    if hit.ok then hit else go preferRight Γ a b
  | _ => go preferRight Γ a b

@[inline] def follow (g : World) (go : Recur g) (edge : Expr) (preferRight : Bool)
    (Γ : List Goal) (a b : CodeAt) : Check (Corr g Γ a b) :=
  (followLog g (plainRecur go) edge preferRight Γ a b).toCheck

def walkLog (g : World) (go : TraceRecur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Logged (Corr g Γ a b) :=
    let r := quiet false g.dst g.right b.1 b.2
    -- Enter a spliced leaf before consuming its loop binder. Otherwise
    -- the two headers never meet and every backedge replays the body.
    let enter := match a.2,b.2 with
      | .call (.direct _) ..,.loop .. => true
      | _,_ => r.isNone && !sameDirect a.2 b.2
    let l := quiet enter g.src g.left a.1 a.2
    let rightEdge := match a.2,b.2 with
      | .contLoop .., .contLoop .. => false
      | _, .contLoop .. => true
      | _,_ => false
    match (if (preferRight || rightEdge) && r.isSome then none else l),r with
    | some st,_ =>
      ((followLog g go a.2 true (unlock Γ) st.out b).via .quietLeft).implies (skipLeft st.proof)
    | none,some st =>
      if h : st.need = 0 then
        ((followLog g go b.2 false (advanceTarget Γ) a st.out).via .quietRight).implies
          (skipRight (by rw [← h]; exact st.proof))
      else .reject
    | none,none =>
      match lt : g.left.get a.1.scope.id, rt : g.right.get b.1.scope.id with
      | some _,some _ => syncCheckLog g Γ a.1 b.1 (go false (unlock Γ)) lt rt a.2 b.2
      | _,_ => .reject

@[inline] def walk (g : World) (go : Recur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Check (Corr g Γ a b) :=
  (walkLog g (plainRecur go) preferRight Γ a b).toCheck

def header (x : Point) (ps : ValPorts) (body : Expr) : CodeAt :=
  (many (x.atLoop (some (ps.map Prod.fst,body))) (ps.map Prod.fst),body)

-- Record how many child-zero edges lead to the source cut. For a
-- peeled guard the source is already there. Opening can consume both
-- the call and the immediately following openPack.
def boundaryInfo (a b : CodeAt) : Option (Goal × Nat) :=
  match a.2, b.2 with
  | .jp i ps _ _ body cont, .jp j qs _ _ body' _ => do
    -- A spliced leaf has fresh join names. Each jump is still checked
    -- against its own lexical environment by edgeSilent and closed.
    guard (i == j || !a.1.stack.isEmpty)
    let dest := (many b.1 (qs.map Prod.fst),body')
    if ps.length == qs.length then
      return (⟨(many a.1 (ps.map Prod.fst),body),dest,false,false⟩, 1)
    let first::rest := incoming (some i) cont | none
    let π := joinProjection ps cont first rest
    let keep := retain π.mask (ps.map Prod.fst)
    guard (keep.length == qs.length)
    let fixed := π.pairs ps first.1
    let js ← fixed.mapM fun z => a.1.file.lookup z.2
    let x := a.1.withFile (assign a.1.file (fixed.map Prod.fst) js)
    return (⟨(many x keep,body),dest,false,false⟩, 1)
  | .call (.direct _) _ _ ds _ _ _ next, .jp _ ps _ _ body _ =>
    -- A multi-return leaf sends every result to this continuation.
    -- Check the caller suffix once, even when it contains another call,
    -- including when Opening pushed an immediate openPack into the exits.
    match next with
    | .step (.mem (.openPack _ _ _ _ slots _ vs zs _)) rest =>
      let outs := vs ++ zs
      if ds == slots && outs.length == ps.length then
        some (⟨(many a.1 outs,rest),(many b.1 (ps.map Prod.fst),body),false,false⟩, 2)
      else if ds.length == ps.length then
        some (⟨(many a.1 ds,next),(many b.1 (ps.map Prod.fst),body),false,false⟩, 1)
      else none
    | _ =>
      if ds.length == ps.length then
        some (⟨(many a.1 ds,next),(many b.1 (ps.map Prod.fst),body),false,false⟩, 1)
      else none
  | .loop rs _ w ps _ _ body, .loop _ _ _ qs _ _ body' => do
    let dest := header b.1 qs body'
    if ps.length == qs.length then return (⟨header a.1 ps body,dest,true,true⟩, 1)
    -- Stripped ports keep their initial symbols. Generalize only the
    -- changing arguments, then check the induced substitution at each edge.
    let ds := ps.map Prod.fst
    let js ← rs.mapM (fun d => a.1.file.lookup d)
    let keep := retain (loopProjection ps w body).mask ds
    guard (keep.length == qs.length)
    let x := a.1.withFile (assign a.1.file ds js)
    return (⟨(many (x.atLoop (some (ds,body))) keep,body),dest,true,true⟩, 1)
  | _, .loop _ _ _ ps _ _ body => do
    let (ds,original) ← a.1.scope.loop
    let h ← peelGuardChain original
    let ds := ds ++ h.carried.map Prod.fst
    guard (ds.length == ps.length)
    guard (samePC a.2 h.body)
    -- The next test overwrites these slots on the left. Forget them
    -- without lowering the shared depth of the peeled test's symbols.
    let dead := h.temps
    let left := a.1.withFile (dead.foldl File.erase a.1.file)
    return (⟨(many left ds,a.2),header b.1 ps body,true,true⟩, 0)
  | _,_ => none

def boundary (a b : CodeAt) : Option Goal := (boundaryInfo a b).map Prod.fst

def checkAtLog (g : World) (go : TraceRecur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Logged (Corr g Γ a b) :=
  let cycle : Logged (Corr g Γ a b) := match b.2 with
    | .contLoop .. => Logged.plain (closed g Γ a b)
    | _ => .reject
  if cycle.ok then cycle else
  match boundaryInfo a b with
  | none => walkLog g go preferRight Γ a b
  | some (h,steps) =>
    let body : Logged (Corr g Γ h.left h.right) := if h.guarded then
        (go false (⟨h.left,h.right,true,true⟩::Γ) h.left h.right).implies loopCut
      else go false Γ h.left h.right
    if body.ok then
      let pref := match a.2, b.2 with
        | .loop .., .loop .. => false
        | _, .loop .. => true
        | .jp .., .jp .. => false
        | _, _ => preferRight
      ((body.via (.header steps)).both
        (walkLog g go pref (⟨h.left,h.right,false,false⟩::Γ) a b)).implies
        (fun pair => cut pair.1 pair.2)
    -- A failed shared body invalidates this pairing. Do not retry the
    -- same subtree separately at each incoming jump. Only the guessed
    -- call/return cut can instead be a straight-line substitution.
    else match a.2,b.2 with
      | .call ..,.jp .. => walkLog g go preferRight Γ a b
      | _,_ => .reject

@[inline] def checkAt (g : World) (go : Recur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Check (Corr g Γ a b) :=
  (checkAtLog g (plainRecur go) preferRight Γ a b).toCheck

@[noinline] def traceCheck (g : World) : Nat → TraceRecur g
  | 0 => fun _ _ _ _ => .reject
  | fuel+1 => fun pref Γ a b =>
    (checkAtLog g (traceCheck g fuel) pref Γ a b).record

@[noinline] def check (g : World) : Nat → Recur g
  | 0 => fun _ _ _ _ => reject
  | fuel+1 => checkAt g (check g fuel)


/-! ## From paired entries to program refinement -/

structure Tables (g : World) : Prop where
  src : collectProgTypes g.src = some g.left
  dst : collectProgTypes g.dst = some g.right

/-- The extra per-thread relation records how many target-only steps
have elapsed since source progress. While stuttering only the selected
thread changes. Its successor must satisfy the next, stricter grade. -/
def Credit (g : World) (o : Options) (n : Nat) (s z : ConcState) (d : Execution.Debt) :=
  (g.A o).Safe s ∧ Match (Good g o n) s z ∧
  ∀ i, Option.Rel (Pair (Grade g o n 0 (d i))) (s.threads.find? i) (z.threads.find? i)

theorem indexed (tables : Tables g) (small : o.large = false) :
    (g.A o).Indexed (g.B o) (o.budget+1) (Credit g o) := by
  intro n s z d c w ev h ad act live
  obtain ⟨safe,rel,paid⟩ := h
  have won : Win g o (Grade g o n) 0 (d c.tid) s z c := by
    have keep := ad
    obtain ⟨_,u,get,tid,done,joined,_⟩ := keep
    have pair := paid c.tid
    rw [get] at pair
    generalize read : s.threads.find? c.tid = th at pair
    cases pair with
    | some pair =>
      exact (pair.active ⟨done,joined⟩ []).2
        ⟨safe,rel.weaken down,read,get,pair.tid.trans tid,tid,
          ⟨pair.done.trans done,pair.joined.trans joined⟩,⟨done,joined⟩,ad,tables.src,tables.dst⟩
  rcases won with over | ⟨v,w',ev',⟨j,le,path,dry⟩,sf,res,post,_⟩
  · unfold Stop at over
    rw [small] at over
    exact .inl over
  cases res.symm.trans act
  have running : v.status = .running := post.status.trans live
  refine .inr ⟨j,v,le,path,running,?_,?_⟩
  · cases j with
    | succ j =>
      exact ⟨sf,post,post.threads⟩
    | zero =>
      obtain ⟨_,rfl,x,y,get,rfl,pair⟩ := dry rfl
      refine ⟨sf,(rel.weaken down).pcRight get
        (pair.weaken (fun h => Grade.relax h (Nat.zero_le _) (Nat.zero_le _))),?_⟩
      intro i
      by_cases eq : i = c.tid
      · subst i
        rw [get,install,SortedMap.find?_insert_same]
        simp only [Execution.charge,ite_true]
        exact .some pair
      rw [install,SortedMap.find?_insert_ne _ _ eq]
      simp only [Execution.charge,ite_true,ite_eq_right eq]
      have p := paid i
      generalize v.threads.find? i = x', z.threads.find? i = y' at p ⊢
      cases p with
      | none => exact .none
      | some p => exact .some (p.weaken (fun h => h.1))
  intro eq
  subst j
  obtain ⟨lt,rfl,_,_,get,_⟩ := dry rfl
  exact Execution.decreases get (Nat.lt_succ_of_lt lt)

theorem Match.step (tables : Tables g) (h : Match (Good g o (n+1)) s z) (safe : (g.A o).Safe s)
    (ad : AdmissibleChoice g.dst z c) : Win g o (Grade g o n) 0 0 s z c := by
  have keep := ad
  obtain ⟨_,u,get,tid,done,joined,_⟩ := keep
  have pair := h.threads c.tid
  rw [get] at pair
  generalize read : s.threads.find? c.tid = th at pair
  cases pair with
  | some pair =>
    exact (pair.active ⟨done,joined⟩ []).2
      ⟨safe,h.weaken down,read,get,pair.tid.trans tid,tid,
        ⟨pair.done.trans done,pair.joined.trans joined⟩,⟨done,joined⟩,ad,tables.src,tables.dst⟩

theorem Match.out (h : Match R s z) : z.outcome = s.outcome := by
  rw [ConcState.outcome,ConcState.outcome,h.status,h.heap]

theorem schedules (tables : Tables g) {cs : List SchedChoice} (safe : (g.A o).Safe s)
    (h : Match (Good g o cs.length) s z) (legal : (g.B o).legal z cs) :
    (if o.large then ((g.B o).run z cs).outcome ≠ some .stuck
     else (g.A o).Replay (g.B o) s z cs) := by
  induction cs generalizing s z with
  | nil =>
    split
    · change z.outcome ≠ _
      rw [h.out]
      exact safe [] (Execution.nil _ _)
    exact .inr ⟨(fun hit => nomatch hit),[],Execution.nil _ _,rfl,h.out⟩
  | cons c cs ih =>
    by_cases status : z.status = .running
    · have ad := legal [] c cs rfl status
      rcases h.step tables safe ad with fail | ⟨v,w,ev,⟨i,le,steps,_⟩,sf,act,rel,ne⟩
      · unfold Stop at fail
        split at fail <;> rename_i eq
        · rw [ite_eq_left eq]
          obtain ⟨w,ev,step,trap⟩ := fail
          unfold Execution.step at step
          rw [Execution.run,runSteps,status,step]
          have halted : runSteps g.dst g.right o.mm o.ext o.limit w cs = w := by
            cases cs with
            | nil => rfl
            | cons => rw [runSteps,trap]
          dsimp only [World.B]
          rw [halted,ConcState.outcome,trap]; intro bad; cases bad
        rw [ite_eq_right eq]
        exact .inl (fail.weaken List.nil_prefix)
      have tail := ih sf rel (Execution.tail ad act legal)
      split at tail <;> rename_i eq
      · rw [ite_eq_left eq]
        unfold Execution.step at act
        rw [Execution.run,runSteps,status,act]
        exact tail
      rw [ite_eq_right eq]
      exact .cons ad act ne steps tail
    split
    · rw [Execution.run,runSteps.eq_2]
      have ok : z.outcome ≠ some .stuck := h.out.symm ▸ safe [] (Execution.nil _ _)
      cases st : z.status <;> first | exact ok | exact False.elim (status st)
    exact .stop h.out status _

theorem funcBound {p : Prog} {P : Func → Nat → Prop}
    (h : ∀ f, p.lookupFunc? f.id = some f → ∃ k, P f k) :
    ∃ K, ∀ i f, p.lookupFunc? i = some f → ∃ k, k ≤ K ∧ P f k := by
  have bound (fs : List Func) :
      ∃ K, ∀ f ∈ fs, p.lookupFunc? f.id = some f → ∃ k, k ≤ K ∧ P f k := by
    induction fs with
    | nil => exact ⟨0,fun _ m => nomatch m⟩
    | cons f fs ih =>
      obtain ⟨b,t⟩ := ih
      by_cases eq : p.lookupFunc? f.id = some f
      · obtain ⟨a,p⟩ := h _ eq
        refine ⟨a+b,?_⟩
        intro x m get
        cases m with
        | head => exact ⟨_,Nat.le_add_right ..,p⟩
        | tail _ m =>
          obtain ⟨k,le,h⟩ := t x m get
          exact ⟨_,by omega,h⟩
      refine ⟨b,?_⟩
      intro x m get
      cases m with
      | head => exact False.elim (eq get)
      | tail _ m => exact t x m get
  obtain ⟨K,b⟩ := bound p.funcs
  refine ⟨K,?_⟩
  intro i f get
  have id : (f.id == i) = true := List.find?_some (p := fun x : Func => x.id == i) get
  have eq : f.id = i := Nat.beq_eq.mp id
  exact b f (List.mem_of_find?_eq_some get) (eq.symm ▸ get)

def AllEntries (g : World) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Corr g [] (Start f) (Start d)

def Fits (g : World) (K : Nat) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Bounded g [] (Start f) (Start d) K

theorem AllEntries.fits (h : AllEntries g) : ∃ K, Fits g K := by
  obtain ⟨K,b⟩ := funcBound (p := g.src) (P := fun f k =>
    ∃ d, g.dst.lookupFunc? f.id = some d ∧ d.paramVals = f.paramVals ∧
      Bounded g [] (Start f) (Start d) k) (by
        intro f get
        obtain ⟨d,x,y,k,p⟩ := h _ _ get
        exact ⟨k,d,x,y,p⟩)
  refine ⟨K,?_⟩
  intro i f get
  have id : (f.id == i) = true := List.find?_some (p := fun x : Func => x.id == i) get
  have eq : f.id = i := Nat.beq_eq.mp id
  obtain ⟨k,le,d,x,y,p⟩ := b i f get
  exact ⟨d,eq ▸ x,y,p.mono le⟩

theorem entries (o : Options) (all : Fits g o.budget) (n) : EntriesOK g o n := by
  induction n with
  | zero =>
    intro i f get
    obtain ⟨_,x,y,_⟩ := all _ _ get
    exact ⟨_,x,y,zeroSat⟩
  | succ n ih =>
    intro i f get
    obtain ⟨_,x,y,corr⟩ := all _ _ get
    exact ⟨_,x,y,corr o n 0 0 (by omega) (by omega) ih (fun _ m => nomatch m)⟩

variable {args : List RawVal} {code : List (FuncId × PhysAddr)} {addr : PhysAddr}
  {caps : IsaFeat → Bool}

theorem initialPair {fn fn'} (l : Conc.startThread 0 fn args = some t)
    (r : Conc.startThread 0 fn' args = some u) (same : fn'.paramVals = fn.paramVals)
    (sat : Satisfies g o n (Start fn) (Start fn')) : Pair (Good g o n) t u := by
  have a := l
  have b := r
  unfold Conc.startThread at a b
  have len : (fn.paramVals.map Prod.fst).length = args.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some a
    exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ len] at a
  rw [same,Output.bindVals _ len] at b
  cases a; cases b
  let d : RegDep View.empty := Output.clear .empty (fn.paramVals.map Prod.fst)
  exact startPair 0 1 0 1 (fs := []) (gs := []) (cv := .empty) (rv := .empty) l r same rfl d d
    (fun _ => rfl) rfl rfl rfl ⟨_,View.bot _⟩ ⟨_,View.bot _⟩ rfl (Nat.zero_le _) (fun _ _ => emptyStack) sat

theorem init (main : g.dst.main = g.src.main)
    (heap : ViewHeap.initStatic g.dst code addr = ViewHeap.initStatic g.src code addr)
    (run : initConcState g.src args code addr caps = some s) (o : Options) (n) (all : Fits g o.budget) :
    ∃ z, initConcState g.dst args code addr caps = some z ∧ Match (Good g o n) s z := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,hs,run⟩ := option_bind_some run
  obtain ⟨_,st,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,hit,same,corr⟩ := entries o all n _ _ get
  obtain ⟨_,su⟩ := startBoth st same
  unfold initConcState
  rw [gd,main,hit,heap,hs,Simulation.someBind,Simulation.someBind,Simulation.someBind,su]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k
  dsimp only
  by_cases eq : k = 0
  · subst k
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .some (initialPair st su same corr)
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact .none

theorem refineRuns (tables : Tables g) (all : AllEntries g) (main : g.dst.main = g.src.main)
    (heap : ViewHeap.initStatic g.dst code addr = ViewHeap.initStatic g.src code addr)
    (left : initConcState g.src args code addr caps = some s)
    (right : initConcState g.dst args code addr caps = some z)
    (mm ext limit) (safe : ∀ lim, (Execution.mk g.src g.left mm ext lim).Safe s) :
    (Execution.mk g.src g.left mm ext limit).Refines ⟨g.dst,g.right,mm,ext,limit⟩ s z := by
  obtain ⟨K,fits⟩ := all.fits
  let small : Options := ⟨mm,ext,limit,false,K⟩
  let large : Options := ⟨mm,ext,limit,true,K⟩
  have rel (o : Options) (n) (h : Fits g o.budget) : Match (Good g o n) s z := by
    obtain ⟨_,hit,h⟩ := init main heap left o n h
    cases hit.symm.trans right; exact h
  have live : s.status = .running := by
    iterate 4 obtain ⟨_,_,left⟩ := option_bind_some left
    cases left; rfl
  refine Execution.PrefixRefines.limit ?_ (indexed (o := small) tables rfl) ?_ live
  case refine_2 =>
    intro n
    have p := rel small n fits
    exact ⟨safe limit,p,p.threads⟩
  apply Execution.PrefixRefines.ofReplay
  · intro cs legal
    exact schedules (g := g) (o := large) (cs := cs) tables
      (safe (limit + inlineStackOverhead g.src.wordWidth)) (rel large _ fits) legal
  intro cs legal
  exact schedules (g := g) (o := small) (cs := cs) tables (safe limit) (rel small _ fits) legal

inductive Phase where
  | frame | inlineLeaf | rotate | unfold

def checkFuel (f d : Func) : Nat := 16 + 4 * (cost f.body + cost d.body)

def propose (phase : Phase) (env : Verify.Env) (f : Func) : Option Func := do
  let d ← match phase with
    | .frame => some (normalize f)
    | .inlineLeaf => expandIn env f
    | .rotate => rotate f
    | .unfold => unfold f
  guard (!samePC d.body f.body)
  let _ ← Verify.checkFunc env d
  return d

-- Individual preflight is needed only for a rejected batch.
def candidateOnce (p : Prog) (phase : Phase) (ts : ProgTypes) (env : Verify.Env) (f : Func) : Option Func := do
  let d ← propose phase env f
  let ft ← FuncTypes.build env d
  let us := (Verify.Table.nil : ProgTypes).put f.id ft
  let g : World := ⟨p,p,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  guard (check g (checkFuel f d) false [] (Start f) (Start d)).ok
  return d

-- Streaming compilation has one visit per function, while the batch
-- pipeline below replays two framing rounds over the whole program.
def candidate (p : Prog) (phase : Phase) (ts : ProgTypes) (env : Verify.Env) (f : Func) : Option Func := do
  let d ← candidateOnce p phase ts env f
  let .frame := phase | return d
  let ft ← FuncTypes.build env d
  return (candidateOnce p .frame (ts.put d.id ft) env d).getD d

def editIn (p : Prog) (phase : Phase) (env : Option Verify.Env) (ts : Option ProgTypes)
    (f : Func) : Func :=
  let d := (do candidateOnce p phase (← ts) (← env) f).getD f
  {f with body := d.body, numVals := d.numVals, numCaps := d.numCaps, numPacks := d.numPacks}

-- Pass the indexes across the map boundary explicitly so the compiled
-- loop constructs them once for the whole program.
@[noinline] def draftIn (p : Prog) (phase : Phase) (env : Option Verify.Env) (ts : Option ProgTypes) :=
  {p with funcs := p.funcs.map (editIn p phase env ts)}

-- Only code and the three local counts can change. One projection and
-- one entry-interface proof serve all three translation validators.
abbrev Edits := Verify.Table Func

def edit (phase : Edits) (f : Func) : Func :=
  let d := (phase.get f.id).getD f
  {f with body := d.body, numVals := d.numVals, numCaps := d.numCaps, numPacks := d.numPacks}

def batch (p : Prog) (phase : Edits) := {p with funcs := p.funcs.map (edit phase)}

theorem edit_id (phase : Edits) (f : Func) : (edit phase f).id = f.id := by
  rfl

theorem edit_cc (phase : Edits) (f : Func) : (edit phase f).cc = f.cc := by
  rfl

theorem edit_paramVals (phase : Edits) (f : Func) :
    (edit phase f).paramVals = f.paramVals := by
  rfl

theorem edit_sig (phase : Edits) (f : Func) :
    Verify.signature (edit phase f) = Verify.signature f := by
  rfl

theorem draftLookup (phase : Edits) {i f} (get : p.lookupFunc? i = some f) :
    (batch p phase).lookupFunc? i = some (edit phase f) := by
  unfold Prog.lookupFunc? at get ⊢
  change (p.funcs.map (edit phase)).find? (fun f => f.id == i) = _
  generalize p.funcs = fs at get ⊢
  induction fs with
  | nil => cases get
  | cons a fs ih =>
    rw [List.find?_cons] at get
    rw [List.map_cons,List.find?_cons,edit_id]
    split at get
    · cases get; rfl
    exact ih get

theorem interface (p : Prog) (phase : Edits) : EntryInterface p (batch p phase) := by
  have funcs (id f) (get : p.lookupFunc? id = some f) :
      ∃ g, (batch p phase).lookupFunc? id = some g ∧ Program.Same f g :=
    ⟨_,draftLookup _ get,edit_id ..,edit_cc ..,edit_sig ..⟩
  refine ⟨rfl,rfl,funcs p.main,rfl,rfl,rfl,?_,rfl,rfl,rfl,funcs,?_⟩
  · intro d mem
    obtain ⟨_,m,rfl⟩ := mem_map_elim (f := edit phase) mem
    exact ⟨_,m,edit_id ..⟩
  · intro f g get hit
    rw [Option.some.inj (hit.symm.trans (draftLookup phase get))]
    exact edit_paramVals ..

theorem inDraft {f : Func} {fs : List Func} (change : Func → Func) (h : f ∈ fs) :
    (f,change f) ∈ fs.zip (fs.map change) := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

structure Report (P : Prop) where
  failed : Option Func
  sound : failed = none → P

def inspect (test : Func → Func → Bool) : List (Func × Func) → Option Func
  | [] => none
  | (f,d)::xs => if test f d then inspect test xs else some f

theorem inspected {test : Func → Func → Bool} {xs : List (Func × Func)}
    (ok : inspect test xs = none) (f d : Func) (m : (f,d) ∈ xs) : test f d = true := by
  induction xs with
  | nil => cases m
  | cons z xs ih =>
    obtain ⟨a,b⟩ := z
    rw [inspect] at ok
    split at ok
    · rename_i h
      cases m with
      | head => exact h
      | tail _ mem => exact ih ok mem
    cases ok

-- Check the actual paired bodies. Replaying the optimizer here would repeat
-- the verifier preflight for every function in the program.
def validateIn (g : World) (phase : Edits) (eq : g.dst = batch g.src phase) :
    Report (AllEntries g) :=
  let test := fun (f d : Func) => check g (checkFuel f d) false [] (Start f) (Start d)
  ⟨inspect (fun f d => (test f d).ok) (g.src.funcs.zip g.dst.funcs),by
    intro ok i f get
    have mem : (f,edit phase f) ∈ g.src.funcs.zip g.dst.funcs := by
      rw [eq]
      exact inDraft (edit phase) (List.mem_of_find?_eq_some get)
    refine ⟨edit phase f,?_,edit_paramVals ..,(test f (edit phase f)).sound
      (inspected ok f (edit phase f) mem)⟩
    rw [eq]
    exact draftLookup _ get⟩

def localEdits (p : Prog) (phase : Phase) :=
  funcIndex (draftIn p phase (Verify.index p) (collectProgTypes p))

def draft (p : Prog) (phase : Phase) := batch p (localEdits p phase)

def validate (p : Prog) (phase : Phase) (ts us : ProgTypes) : Check (AllEntries
    ⟨p,draft p phase,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩) :=
  let report := validateIn ⟨p,draft p phase,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩ (localEdits p phase) rfl
  ⟨decide (report.failed = none),fun h => report.sound (of_decide_eq_true h)⟩

theorem draft_refines {phase}
    (valid : verifyProg (batch p phase) = .ok ())
    (col : collectProgTypes p = some ts) (col' : collectProgTypes (batch p phase) = some us)
    (test : AllEntries ⟨p,batch p phase,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩) :
    WfProgRefines p (batch p phase) := by
  refine ⟨fun _ => valid,fun _ => interface _ _,?_,?_⟩
  · intro _ args code addr caps s hit
    obtain ⟨K,fits⟩ := test.fits
    obtain ⟨_,run,_⟩ := init (args := args) (code := code) (addr := addr) (caps := caps)
      rfl rfl hit ⟨zeroMmio,noExtern,0,false,K⟩ 0 fits
    exact ⟨_,_,col',run⟩
  intro _ args code addr caps s t a b mm ext limit x y l r ground
  cases col.symm.trans x
  cases col'.symm.trans y
  exact refineRuns (args := args) (code := code) (addr := addr) (caps := caps)
    ⟨col,col'⟩ test rfl rfl l r mm ext limit ground.safe

-- Check the paired bodies once in the actual destination world. On a
-- rejected pair, restore the original body before retrying. Multiple
-- failures or ill-typed proposals use the isolated per-function preflight.
@[noinline] def attempt (p : Prog) (ts : ProgTypes) (col : collectProgTypes p = some ts)
    (edits : Edits) : Except (Option Func) {q : Prog // WfProgRefines p q} :=
  let q := batch p edits
  if q.funcs = p.funcs then .ok ⟨p,WfProgRefines.refl⟩ else
  match col' : collectProgTypes q with
  | none => .error none
  | some us =>
    let checked := validateIn ⟨p,q,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩ edits rfl
    match ok : checked.failed with
    | some f => .error (some f)
    | none =>
      match valid : verifyProg q with
      | .error _ => .error none
      | .ok () => .ok ⟨q,draft_refines valid col col' (checked.sound ok)⟩

def run (phase : Phase) (p : Prog) : {q : Prog // WfProgRefines p q} :=
  let keep := Subtype.mk p (WfProgRefines.refl (p := p))
  match col : collectProgTypes p, Verify.index p with
  | some ts, some env =>
    let edits := p.funcs.foldl (fun (t : Edits) f =>
      match propose phase env f with
      | none => t
      | some d => t.put f.id d) .nil
    match attempt p ts col edits with
    | .ok q => q
    | .error _ =>
      let patch := funcIndex (draftIn p phase (some env) (some ts))
      (attempt p ts col patch).toOption.getD keep
  | _,_ => keep

end LambekSpec.Passes.StructOpt

namespace LambekSpec.Passes

-- A projected join can expose an identity feedback edge. Replay the two
-- projections separately so each cut sees its own incoming arguments.
def frameOnce (p : Prog) := (StructOpt.run .frame p).val
def jpLoopOptProg (p : Prog) := frameOnce (frameOnce p)
def inlineProg (p : Prog) := (StructOpt.run .inlineLeaf p).val
def rotateProg (p : Prog) := (StructOpt.run .rotate p).val
def unfoldProg (p : Prog) := (StructOpt.run .unfold p).val
def structOptProg (p : Prog) := unfoldProg (rotateProg (inlineProg (jpLoopOptProg p)))

theorem jpLoopOptProg_refines {p : Prog} : WfProgRefines p (jpLoopOptProg p) :=
  (StructOpt.run .frame p).property.trans (StructOpt.run .frame (frameOnce p)).property

theorem inlineProg_refines {p : Prog} : WfProgRefines p (inlineProg p) :=
  (StructOpt.run .inlineLeaf p).property

theorem rotateProg_refines {p : Prog} : WfProgRefines p (rotateProg p) :=
  (StructOpt.run .rotate p).property

theorem unfoldProg_refines {p : Prog} : WfProgRefines p (unfoldProg p) :=
  (StructOpt.run .unfold p).property

theorem structOptProg_refines {p : Prog} : WfProgRefines p (structOptProg p) :=
  ((jpLoopOptProg_refines.trans inlineProg_refines).trans rotateProg_refines).trans unfoldProg_refines

theorem structOptProg_verify {p : Prog} (h : verifyProg p = .ok ()) :
    verifyProg (structOptProg p) = .ok () :=
  structOptProg_refines.verify h

namespace CertTransport

/-- The zipper follows control transfers as well as lexical descent. A jump
restores the loop enclosing its join, and a return restores the entire caller. -/
structure Location where
  rev : List Nat
  expr : Expr
  loop : Option (List Nat × Expr) := none

structure Frame extends Location where
  fid : FuncId
  joins : Verify.Table Location := .nil

structure Cursor extends Frame where
  callers : List Frame := []

def root (f : Func) : Cursor := { fid := f.id, rev := [], expr := f.body }

def childExpr (i : Nat) : Expr → Option Expr
  | .branch _ es => listGet es i
  | .jp _ _ _ _ b e => if i == 0 then some b else if i == 1 then some e else none
  | .step _ e | .threadJoin _ _ _ _ _ e | .loop _ _ _ _ _ _ e
  | .call _ _ _ _ _ _ _ e => if i == 0 then some e else none
  | _ => none

def Cursor.child (c : Cursor) (i : Nat) : Option Cursor := do
  let e ← childExpr i c.expr
  let rev := i :: c.rev
  let loop := match c.expr with
    | .loop .. => some (rev,e)
    | _ => c.loop
  return { c with expr := e, rev, loop }

def Cursor.skip (c : Cursor) : Nat → Option Cursor
  | 0 => some c
  | n+1 => do (← c.child 0).skip n

def Cursor.quiet (p : Prog) (c : Cursor) : Option Cursor := do
  match c.expr with
  | .jp j _ _ _ body _ =>
    let joins := c.joins.put j ⟨0::c.rev,body,c.loop⟩
    return { (← c.child 1) with joins }
  | .jmp j .. => return { c with toLocation := ← c.joins.get j }
  | .contLoop .. =>
    let (rev,expr) ← c.loop
    return { c with rev,expr }
  | .call (.direct i) .. =>
    let next ← c.child 0
    return { root (← p.lookupFunc? i) with callers := next.toFrame :: c.callers }
  | .ret .. =>
    let frame::callers := c.callers | none
    return ⟨frame,callers⟩
  | .loop .. | .step .. => c.child 0
  | _ => none

/-- Arm edges only arise from checkArms or a paired yes/no proof.
One-sided folds never emit a site, even when the next expression branches. -/
def collect (p q : Prog) (plan : CertLivePlan) (x y : Cursor) (acc : CertLivePlan) :
    Trail → Option CertLivePlan
  | .done => some acc
  | .both l r => do
    let acc ← collect p q plan x y acc l
    collect p q plan x y acc r
  | .move edge tail => do
    match edge with
    | .arm i =>
      let .branch _ es := x.expr | none
      let .branch _ fs := y.expr | none
      guard (i < es.length && i < fs.length)
      let acc := if plan.contains (x.fid,x.rev.reverse,i) then
          (y.fid,y.rev.reverse,i)::acc else acc
      collect p q plan (← x.child i) (← y.child i) acc tail
    | .unary => collect p q plan (← x.child 0) (← y.child 0) acc tail
    | .left i => collect p q plan (← x.child i) y acc tail
    | .right => collect p q plan x (← y.child 0) acc tail
    | .quietLeft => collect p q plan (← x.quiet p) y acc tail
    | .quietRight => collect p q plan x (← y.quiet q) acc tail
    | .header steps => collect p q plan (← x.skip steps) (← y.child 0) acc tail
    | .drainLeft n => collect p q plan (← x.skip n) y acc tail
    | .drainRight n => collect p q plan x (← y.skip n) acc tail

def belowDead (live : Nat) : List Nat → List Nat → Bool
  | [], j::_ => live != j
  | i::is, j::js => i == j && belowDead live is js
  | _,_ => false

def subtree (e : Expr) : List Nat → Option Expr
  | [] => some e
  | i::is => do subtree (← childExpr i e) is

-- Exactly the straight-line entries supported by erasedEntry.
def erasable (i : Nat) : NarrowCond → Bool
  | .brSpawn .. | .brAllocCell .. => false
  | .brSwitch .. | .brOpenPack .. | .brMatch .. => true
  | .brHasFeat .. | .brUnconsLen .. => i < 2
  | .brLtIdx .. => i < 3
  | .brNz .. | .brLt .. | .brLe .. | .brTakeBytes .. | .brAligned ..
  | .brDivLen .. | .brPoolCastPod .. | .brAdj .. => i == 0

/-- Normalize after gathering all cuts. A dominating site may be visited
after a descendant, or via a different incoming edge. -/
def normalize (p : Prog) (sites : CertLivePlan) : Option CertLivePlan := do
  let mut out : CertLivePlan := []
  for (fid,path,i) in sites do
    if !sites.any (fun (g,pre,j) => fid == g && belowDead j pre path) then
      if let some (_,_,j) := out.find? (fun (g,r,_) => fid == g && path == r) then
        guard (i == j)
      else
        let f ← p.lookupFunc? fid
        let .branch cond es ← subtree f.body path | none
        guard (i < es.length && erasable i cond)
        out := (fid,path,i)::out
  return out.reverse

/-- All three validators edit only function bodies and local counts.
Use the committed function pairs, including each per-function fallback. -/
def replay (p q : Prog) (plan : CertLivePlan)
    (trace : StructOpt.World → Func → Func → Option Trail) : Option CertLivePlan := do
  if plan.isEmpty then return []
  if p.funcs = q.funcs then return ← normalize q plan
  let dst := { p with funcs := q.funcs }
  let g : StructOpt.World := ⟨p,dst,← collectProgTypes p,← collectProgTypes dst,
    rfl,rfl,rfl,rfl,rfl,rfl⟩
  let mut out : CertLivePlan := []
  guard (p.funcs.length == q.funcs.length)
  for f in p.funcs, d in q.funcs do
    guard (f.id == d.id)
    if StructOpt.samePC f.body d.body then
      out := (plan.filter fun s => s.1 == f.id) ++ out
    else
      out ← collect p dst plan (root f) (root d) out (← trace g f d)
  normalize q out.reverse

def structPhase (p q : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  replay p q plan fun g f d => do
    let r := StructOpt.traceCheck g (StructOpt.checkFuel f d) false []
      (StructOpt.Start f) (StructOpt.Start d)
    r.trail?

def structural (p : Prog) (plan : CertLivePlan) : Option (Prog × CertLivePlan) := do
  let first := frameOnce p
  let a := frameOnce first
  let plan ← (structPhase p first plan).bind (structPhase first a)
  let b := inlineProg a
  let plan ← structPhase a b plan
  let c := rotateProg b
  let plan ← structPhase b c plan
  let d := unfoldProg c
  return (d,← structPhase c d plan)

end CertTransport

def transportStructOpt (src : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  if plan.isEmpty then some [] else (CertTransport.structural src plan).map Prod.snd

end LambekSpec.Passes
