import LambekSpec.Passes.Local
import LambekSpec.Soundness
import LambekSpec.ConcSoloCollapse

namespace LambekSpec.Passes

/-! The intermediate program need not have the same syntactic external
contract. Progress on every admissible prefix is the semantic premise
preserved by outcome inclusion, even with an opaque external oracle. -/

structure Execution where
  prog : Prog
  types : ProgTypes
  mm : MmioOracle
  ext : ExternOracle
  limit : Nat

namespace Execution

abbrev run (a : Execution) := runSteps a.prog a.types a.mm a.ext a.limit
abbrev step (a : Execution) := stepConc a.prog a.types a.mm a.ext a.limit
abbrev legal (a : Execution) := AdmissibleSchedule a.prog a.types a.mm a.ext a.limit

def Safe (a : Execution) (s : ConcState) : Prop :=
  ∀ cs, a.legal s cs → (a.run s cs).outcome ≠ some .stuck

def Matches (a b : Execution) (s t : ConcState) : Prop :=
  ∀ ds, b.legal t ds → ∃ cs, a.legal s cs ∧ (b.run t ds).outcome = (a.run s cs).outcome

variable {a b d : Execution} {s t u : ConcState} {c : SchedChoice} {ev : ConcEvent}

theorem nil (a : Execution) (s) : a.legal s [] := by
  intro xs c ys eq
  cases xs <;> cases eq

theorem cons (ad : AdmissibleChoice a.prog s c) (step : a.step s c = .ok u ev)
    {cs} (ok : a.legal u cs) : a.legal s (c::cs) := by
  intro pre d rest eq
  cases pre with
  | nil => cases eq; exact fun _ => ad
  | cons x pre =>
    obtain ⟨rfl,h⟩ := List.cons.inj eq
    unfold Execution.step at step
    rw [runSteps,ad.1,step]
    exact ok pre d rest h

theorem tail (ad : AdmissibleChoice a.prog s c) (step : a.step s c = .ok u ev)
    {cs} (ok : a.legal s (c::cs)) : a.legal u cs := by
  intro pre d rest eq
  have h := ok (c::pre) d rest (by rw [eq]; rfl)
  unfold Execution.step at step
  rw [runSteps,ad.1,step] at h
  exact h

theorem Safe.next (h : a.Safe s) (ad : AdmissibleChoice a.prog s c) :
    ∃ u ev, a.step s c = .ok u ev ∧ a.Safe u := by
  cases act : a.step s c with
  | stuck =>
    have ok : a.legal s [c] := by
      intro pre d rest eq
      cases pre with
      | nil => cases eq; exact fun _ => ad
      | cons x pre =>
        cases pre <;> cases eq
    refine False.elim (h _ ok ?_)
    unfold Execution.step at act
    rw [run,runSteps,ad.1,act]; rfl
  | ok u ev =>
    refine ⟨_,_,rfl,fun cs ok => ?_⟩
    have ne := h _ (cons ad act ok)
    unfold Execution.step at act
    rw [run,runSteps,ad.1,act] at ne
    exact ne

theorem Matches.safe (h : a.Matches b s t) (ok : a.Safe s) : b.Safe t := by
  intro ds ad
  obtain ⟨_,legal,eq⟩ := h ds ad
  rw [eq]; exact ok _ legal

theorem Matches.trans (h : a.Matches b s t) (k : b.Matches d t u) : a.Matches d s u := by
  intro ds ad
  obtain ⟨_,legal,eq⟩ := k ds ad
  obtain ⟨_,ok,eq'⟩ := h _ legal
  exact ⟨_,ok,eq.trans eq'⟩

end Execution

structure ProgRefines (p q : Prog) : Prop where
  init : ∀ {args code start caps s}, initConcState p args code start caps = some s →
    ∃ ts t, collectProgTypes q = some ts ∧ initConcState q args code start caps = some t
  simulate : ∀ {args code start caps s t ts us} (mm ext limit),
    collectProgTypes p = some ts → collectProgTypes q = some us →
    initConcState p args code start caps = some s → initConcState q args code start caps = some t →
    (Execution.mk p ts mm ext limit).Safe s →
    (Execution.mk p ts mm ext limit).Matches ⟨q,us,mm,ext,limit⟩ s t

theorem ProgRefines.trans {p q r} (h : ProgRefines p q) (k : ProgRefines q r) : ProgRefines p r := by
  constructor
  · intro args code start caps s hit
    obtain ⟨_,_,_,mid⟩ := h.init hit
    exact k.init mid
  intro args code start caps s t ts us mm ext limit col col' a b safe
  obtain ⟨_,_,ty,mid⟩ := h.init a
  have first := h.simulate mm ext limit col ty a mid safe
  exact first.trans (k.simulate mm ext limit ty col' mid b (first.safe safe))

theorem ProgRefines.refl {p} (ok : verifyProg p = .ok ()) : ProgRefines p p := by
  obtain ⟨_,col⟩ := verifyProg_collectProgTypes ok
  refine ⟨fun h => ⟨_,_,col,h⟩,?_⟩
  intro args code start caps s t ts us mm ext limit u v a b _ cs sched
  cases a.symm.trans b
  cases u.symm.trans v
  exact ⟨cs,sched,rfl⟩

namespace MemOpt
open RawMachine Execution

/-! A raw transition is used only via the two directions of the checked
single-thread projection. Allocation choices stay with the original step. -/

structure Machine extends Execution where
  raw : RawProgTypes
  agree : TypesAgree types raw
  fuel : Nat

def At (a : Machine) (s : ConcState) (x : RawState) := SoloState a.prog s ∧ RawEquiv s x

def Next (a : Machine) (x : RawState) (c : SchedChoice) :=
  RawMachine.transition a.prog a.raw a.mm noRawExtern a.limit c.toRaw x

def Plain : Expr → Bool
  | .call .. => false
  | _ => true

variable {ww : WordWidth}
variable {a b : Machine} {s t u : ConcState} {x y z : RawState} {c : SchedChoice}

theorem At.running (h : At a s x) (r : x.status = .running) : s.status = .running := by
  rw [h.2.status] at r
  cases e : s.status <;> rw [e] at r <;> first | rfl | cases r

private theorem oracle (p ft mm ext limit s t c) (plain : Plain t.expr = true) :
    Conc.transition p ft mm ext limit s t c = Conc.transition p ft mm noExtern limit s t c := by
  unfold Conc.transition
  cases e : t.expr <;> first | rfl | rw [e] at plain; cases plain

theorem At.step (h : At a s x) (r : x.status = .running) (plain : Plain x.expr = true)
    (zero : c.tid = 0) :
    SoloStep a.prog (a.step s c)
      (match Next a x c with | some z => .ok z | none => .stuck) := by
  have sim := stepConc_solo_sim a.agree h.1 h.2 (h.running r) a.mm a.limit c zero
  rw [stepRaw,r] at sim
  suffices eq : a.step s c = stepConc a.prog a.types a.mm noExtern a.limit s c by
    rw [eq]; exact sim
  obtain ⟨v,get,_,_⟩ := h.1.thread
  have proj := h.2
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  unfold Execution.step stepConc
  rw [zero,get,h.running r]
  dsimp only
  cases a.types.get v.funcId with
  | none => rfl
  | some ft => dsimp only; rw [oracle _ _ _ a.ext _ _ _ _ plain]

def Allowed (ww : WordWidth) (x : RawState) (c : SchedChoice) : Prop :=
  match x.expr with
  | .step (.mem (.pushStack n al ..)) _ =>
    ∀ addr, c.allocAddr = some addr → (x.heap.allocBlock ww addr n al true).isSome = true
  | .step (.effect ..) _ | .threadJoin .. | .trap _ => False
  | _ => True

theorem At.choice (h : At a s x) (r : x.status = .running) (zero : c.tid = 0)
    (ok : Allowed a.prog.wordWidth x c) : AdmissibleChoice a.prog s c := by
  have running := h.running r
  obtain ⟨v,get,live,_⟩ := h.1.thread
  have proj := h.2
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  obtain ⟨done,join⟩ := live.ready running
  refine ⟨running,v,zero.symm ▸ get,live.tid.trans zero.symm,done,join,?_⟩
  dsimp only [Allowed,Solo.project] at ok
  cases e : v.expr <;> rw [e] at ok <;> try exact True.intro
  case step i _ =>
    cases i <;> try exact True.intro
    case mem op => cases op <;> first | exact True.intro | exact ok
    case effect => exact False.elim ok
  case threadJoin => exact False.elim ok

theorem At.push (h : At a s x) (ad : AdmissibleChoice a.prog s c)
    {n al k l m i d r j o f g w e}
    (pc : x.expr = .step (.mem (.pushStack n al k l m i d r j o f g w)) e) :
    ∀ addr, c.allocAddr = some addr → (x.heap.allocBlock a.prog.wordWidth addr n al true).isSome = true := by
  have zero := h.1.unique_tid ad
  obtain ⟨v,get,_,_⟩ := h.1.thread
  have proj := h.2
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  obtain ⟨_,_,hit,_,_,_,ad⟩ := ad
  rw [zero,get] at hit
  cases hit
  change v.expr = _ at pc
  rw [pc] at ad
  exact ad


theorem At.advance (h : At a s x) (r : x.status = .running) (plain : Plain x.expr = true)
    (zero : c.tid = 0) (ok : Allowed a.prog.wordWidth x c) (safe : a.Safe s) :
    ∃ z u ev, Next a x c = some z ∧ a.step s c = .ok u ev ∧ At a u z ∧ a.Safe u := by
  obtain ⟨_,_,act,safe'⟩ := safe.next (h.choice r zero ok)
  have both := h.step r plain zero
  rw [act] at both
  cases run : Next a x c <;> rw [run] at both <;> cases both
  case ok live proj => exact ⟨_,_,_,rfl,act,⟨live,proj⟩,safe'⟩

theorem At.follow (h : At a s x) (r : x.status = .running) (plain : Plain x.expr = true)
    (zero : c.tid = 0) (run : Next a x c = some z) :
    ∃ u ev, a.step s c = .ok u ev ∧ At a u z := by
  have both := h.step r plain zero
  rw [run] at both
  cases step : a.step s c <;> rw [step] at both <;> cases both
  case ok live proj => exact ⟨_,_,rfl,live,proj⟩

/-- Retain the source steps from the initial simulation. A certified replay
never executes an explicit trap, even when a stack allocation fails. -/
inductive Replay (a : Execution) : ConcState → List SchedChoice → Prop where
  | nil {s : ConcState} : Replay a s []
  | cons {s u : ConcState} {c : SchedChoice} {ev cs} {t : ThreadState} : AdmissibleChoice a.prog s c → a.step s c = .ok u ev →
      s.threads.find? c.tid = some t → (∀ k, t.expr ≠ .trap k) →
      Replay a u cs → Replay a s (c::cs)

theorem Replay.legal {a : Execution} {cs} (h : Replay a s cs) : a.legal s cs := by
  induction h with
  | nil => exact Execution.nil _ _
  | cons ad act _ _ _ ih => exact Execution.cons ad act ih

theorem At.replay {ev cs} (h : At a s x) (r : x.status = .running) (zero : c.tid = 0)
    (ok : Allowed a.prog.wordWidth x c) (step : a.step s c = .ok u ev) (tail : Replay a.toExecution u cs) :
    Replay a.toExecution s (c::cs) := by
  obtain ⟨v,get,_,_⟩ := h.1.thread
  refine .cons (h.choice r zero ok) step (zero.symm ▸ get) ?_ tail
  have proj := h.2
  unfold RawEquiv projectRawState at proj
  rw [get] at proj
  cases proj
  intro k eq
  dsimp only [Allowed,Solo.project] at ok
  rw [eq] at ok
  exact ok

def Sim (a b : Machine) (x y : RawState) : Prop :=
  ∀ {s t}, At a s x → At b t y → a.Safe s →
    ∀ ds, b.legal t ds → ds.length ≤ b.fuel →
      ∃ cs, Replay a.toExecution s cs ∧ (b.run t ds).outcome = (a.run s cs).outcome

theorem skip (r : x.status = .running) (plain : Plain x.expr = true)
    (ok : Allowed a.prog.wordWidth x {}) (next : ∀ z, Next a x {} = some z → Sim a b z y) : Sim a b x y := by
  intro s t src dst safe ds sched bound
  obtain ⟨_,_,_,run,act,live,safe'⟩ := src.advance r plain rfl ok safe
  obtain ⟨_,ad,eq⟩ := next _ run live dst safe' ds sched bound
  refine ⟨_,src.replay r rfl ok act ad,?_⟩
  unfold Execution.step at act
  rw [Execution.run,Execution.run,runSteps,src.running r,act]
  exact eq

theorem guardedSync (rx : x.status = .running) (ry : y.status = .running)
    (px : Plain x.expr = true) (py : Plain y.expr = true)
    (allowed : ∀ {t c}, At b t y → AdmissibleChoice b.prog t c → Allowed a.prog.wordWidth x c)
    (next : ∀ c z, Next a x c = some z → ∃ w, Next b y c = some w ∧ Sim a {b with fuel := b.fuel - 1} z w) :
    Sim a b x y := by
  intro s t src dst safe ds sched bound
  cases ds with
  | nil =>
    refine ⟨[],.nil,?_⟩
    rw [Execution.run,Execution.run,runSteps,runSteps,ConcState.outcome,ConcState.outcome,
      src.running rx,dst.running ry]
  | cons c cs =>
    have ad := sched [] c cs rfl (dst.running ry)
    have zero := dst.1.unique_tid ad
    have ok := allowed dst ad
    obtain ⟨_,_,_,run,act,live,safe'⟩ := src.advance rx px zero ok safe
    obtain ⟨_,run',sim⟩ := next c _ run
    obtain ⟨_,_,act',live'⟩ := dst.follow ry py zero run'
    obtain ⟨_,legal,eq⟩ := sim live live' safe' cs (tail ad act' sched) (Nat.le_sub_one_of_lt bound)
    refine ⟨_,src.replay rx zero ok act legal,?_⟩
    unfold Execution.step at act act'
    rw [Execution.run,Execution.run,runSteps,dst.running ry,act',runSteps,src.running rx,act]
    exact eq

theorem sync (rx : x.status = .running) (ry : y.status = .running)
    (px : Plain x.expr = true) (py : Plain y.expr = true)
    (allowed : ∀ {t c}, At b t y → AdmissibleChoice b.prog t c → Allowed a.prog.wordWidth x c)
    (next : ∀ c z, Next a x c = some z → ∃ w, Next b y c = some w ∧ Sim a b z w) :
    Sim a b x y := by
  apply guardedSync rx ry px py allowed
  intro c z run
  obtain ⟨_,act,sim⟩ := next c z run
  refine ⟨_,act,?_⟩
  intro s t src dst safe ds sched bound
  exact sim src dst safe ds sched (Nat.le_trans bound (Nat.sub_le _ _))

theorem finish (endx : x.status ≠ .running) (endy : y.status = x.status)
    (io : x.ioLog = y.ioLog) (mm : x.mmioLog = y.mmioLog) : Sim a b x y := by
  intro s t src dst _ cs _ _
  have eq : y.outcome? = x.outcome? := by
    rw [RawState.outcome?,RawState.outcome?,endy,io,mm]
  rw [dst.2.outcome,src.2.outcome] at eq
  have out := congrArg (Option.map RawOutcome.toConc) eq
  have inv (o : Option ConcOutcome) : (o.map ConcOutcome.toRaw).map RawOutcome.toConc = o := by
    cases o with
    | none => rfl
    | some v => cases v <;> rfl
  rw [inv,inv] at out
  refine ⟨[],.nil,?_⟩
  cases cs with
  | nil => exact out
  | cons =>
    have ne : t.status ≠ .running := by
      intro r
      apply endx
      rw [← endy,dst.2.status,r]; rfl
    rw [Execution.run,runSteps]
    cases st : t.status <;> first | exact out | exact False.elim (ne st)


/-! Each lexical substitution records one equation between the two files.
Writing either endpoint shadows the older equation. -/
inductive Map where
  | same
  | forget (r : Nat) (prev : Map)
  | cut (n : Nat) (prev : Map)
  | hide (tag : Option Nat) (prev : Map)
  | alias (d r : Nat) (prev : Map)
  | bind (d r : Nat) (prev : Map)

def Map.read : Map → Nat → Option Nat
  | .same, i => some i
  | .forget r m, i => if m.read i = some r then none else m.read i
  | .cut n m, i => if i < n then m.read i else none
  | .hide tag m, i => if tag = some i then none else m.read i
  | .alias d r m, i => if i = d then some r else m.read i
  | .bind d r m, i => if i = d then some r else
      if m.read i = some r then none else m.read i

structure File (m : Map) (x y : RawState) : Prop where
  heap : x.heap = y.heap
  stack : x.hwStack = y.hwStack
  used : x.stackUsed = y.stackUsed
  addr : x.nextAddr = y.nextAddr
  io : x.ioLog = y.ioLog
  mm : x.mmioLog = y.mmioLog
  caps : x.caps = y.caps
  regs : ∀ i j, m.read i = some j → x.regs.find? i = y.regs.find? j

variable {m : Map} {i j : Nat} {rs ds : List Nat} {v : RawVal}

theorem File.same (x : RawState) : File .same x x := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i j h
  cases h; rfl

theorem File.bind (h : File m x y) (i j v) :
    File (.bind i j m) (put x i v) (put y j v) := by
  refine {h with regs := ?_}
  intro a b read
  dsimp only [put]
  rw [Map.read] at read
  split at read
  · subst a; cases read; rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
  rename_i ne
  split at read
  · cases read
  rename_i miss
  rw [SortedMap.find?_insert_ne _ _ ne,
    SortedMap.find?_insert_ne _ _ (show b ≠ j from fun eq => miss (eq ▸ read))]
  exact h.regs _ _ read

theorem File.forget (h : File m x y) (j v) : File (.forget j m) x (put y j v) := by
  refine {h with regs := ?_}
  intro a b read
  dsimp only [put]
  rw [Map.read] at read
  split at read
  · cases read
  rename_i miss
  rw [SortedMap.find?_insert_ne _ _ (show b ≠ j from fun eq => miss (eq ▸ read))]
  exact h.regs _ _ read

theorem File.alias (h : File m x y) (d) (hit : y.regs.find? j = some v) :
    File (.alias d j m) (put x d v) y := by
  refine {h with regs := ?_}
  intro a b read
  dsimp only [put]
  rw [Map.read] at read
  split at read
  · subst a; cases read; rw [SortedMap.find?_insert_same,hit]
  rename_i ne
  rw [SortedMap.find?_insert_ne _ _ ne]; exact h.regs _ _ read

theorem File.word (h : File m x y) (r : m.read i = some j) :
    RawMachine.word x i = RawMachine.word y j := by rw [RawMachine.word,RawMachine.word,h.regs _ _ r]

theorem File.ptr (h : File m x y) (r : m.read i = some j) :
    RawMachine.ptr x i = RawMachine.ptr y j := by rw [RawMachine.ptr,RawMachine.ptr,h.regs _ _ r]

theorem File.values (h : File m x y) (r : rs.mapM m.read = some ds) :
    RawMachine.values x rs = RawMachine.values y ds := by
  unfold RawMachine.values
  induction rs generalizing ds with
  | nil => cases r; rfl
  | cons i rs ih =>
    rw [Verify.mapM_cons] at r
    obtain ⟨j,read,r⟩ := option_bind_some r
    obtain ⟨ys,tail,r⟩ := option_bind_some r
    cases r
    rw [Verify.mapM_cons,Verify.mapM_cons,h.regs _ _ read,ih tail]

inductive Fact where
  | none
  | loaded (ptr target : Nat)
  | packed (slot target : Nat) (tag : Option Nat) (arm : Nat)
deriving DecidableEq

abbrev Features := List (IsaFeat × Bool)

structure Scope where
  map : Map := .same
  fact : Fact := .none
  feat : Features := []

structure Header where
  src : JoinTarget
  dst : JoinTarget
  outer : Map
  bound : Nat
  cache : Fact

def Header.entry (h : Header) : Scope :=
  let m := Map.cut h.bound h.outer
  let m := match h.src.1,h.dst.1 with
    | [i],[j] => Map.bind i j m
    | _,_ => m
  {map := m, fact := h.cache}

structure Context where
  p : Prog
  src : RawFuncTypes
  dst : RawFuncTypes
  fn : Nat
  header : Option Header := none

def pc (x : RawState) (e : Expr) := {x with expr := e}
structure Active (g : Context) (x : RawState) (dst : Bool := false) : Prop where
  id : x.funcId = g.fn
  run : x.status = .running
  root : x.callStack = []
  target : x.loopTarget = g.header.map (fun h => match dst with | true => h.dst | false => h.src)

variable {g : Context} {e f : Expr}

def compute (p : Prog) (t : RawFuncTypes) (mm : MmioOracle) (lim : Nat)
    (c : RawChoice) (x : RawState) : Instr → Option RawState
  | .pure op args d => (evalPure p.wordWidth t x op args).map (put x d)
  | .ghost op => ghost x op
  | .mem op => memory p t lim c x op
  | .effect op => effect mm x op

theorem step_eq {ft} (i : Instr) (hit : a.raw.get x.funcId = some ft) :
    Next a (pc x (.step i e)) c =
      (compute a.prog ft a.mm a.limit c.toRaw (pc x (.step i e)) i >>= fun z => some (pc z e)) := by
  unfold Next transition
  dsimp only [pc]
  rw [hit]
  cases i <;> rfl

theorem branch_eq {ft} (k : NarrowCond) (es : List Expr) (hit : a.raw.get x.funcId = some ft) :
    Next a (pc x (.branch k es)) c = (do
      let (i,z) ← narrow a.prog ft c.toRaw (pc x (.branch k es)) k
      return pc z (← listGet es i)) := by
  unfold Next transition
  dsimp only [pc]
  rw [hit]; rfl

/-- A computed check paired with its erased semantic justification. -/
structure Check (P : Prop) where
  ok : Bool
  sound : ok = true → P

@[inline] def reject {P : Prop} : Check P := ⟨false,fun h => nomatch h⟩
@[inline] def accept {P : Prop} (h : P) : Check P := ⟨true,fun _ => h⟩

@[inline] def Check.implies {P Q : Prop} (r : Check P) (h : P → Q) : Check Q :=
  ⟨r.ok,fun e => h (r.sound e)⟩

@[inline] def Check.both {P Q : Prop} (r : Check P) (s : Check Q) : Check (P ∧ Q) :=
  ⟨r.ok && s.ok,fun e => ⟨r.sound (Bool.and_eq_true_iff.mp e).1,s.sound (Bool.and_eq_true_iff.mp e).2⟩⟩


def fetch (ww : WordWidth) (t : RawFuncTypes) (x : RawState) (r : Nat) : Option (List RawVal) := do
  let .ptr ty .. ← t.valTy r | none
  let (l,o) ← ptr x r
  let bs ← x.heap.readBytes l o (← ty.byteSize? ww [])
  decodeElem ww x.heap ty bs

def write (ww : WordWidth) (t : RawFuncTypes) (x : RawState) (r : Nat) (rs : List Nat) : Option RawHeap := do
  let .ptr ty .. ← t.valTy r | none
  let (l,o) ← ptr x r
  let bs ← encodeElem ww x.heap ty (← values x rs)
  guard (0 < bs.length)
  x.heap.writeBytes l o bs

theorem read_eq (ww : WordWidth) (t x r d) : access ww t x r [d] false =
    (fetch ww t x r >>= fun vs => bind x [d] vs) := by
  unfold access fetch
  cases t.valTy r with
  | none => rfl
  | some ty =>
    cases ty <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rename_i ty _ _ _
    cases ptr x r <;> try rfl
    cases ty.byteSize? ww [] <;> try rfl
    dsimp only [Option.bind_some]
    rw [Option.bind_assoc]; rfl

theorem write_eq (ww : WordWidth) (t x r rs) : access ww t x r rs true =
    (write ww t x r rs >>= fun h => some {x with heap := h}) := by
  unfold access write
  cases t.valTy r with
  | none => rfl
  | some ty =>
    cases ty <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rename_i ty _ _ _
    cases ptr x r <;> try rfl
    cases values x rs <;> try rfl
    rename_i vs
    dsimp only [Option.bind_some]
    cases encodeElem ww x.heap ty vs with
    | none => rfl
    | some bs =>
      dsimp only [Option.bind_some]
      rw [Option.bind_assoc]; rfl

theorem read_one {ft r d} (h : access ww ft x r [d] false = some z) :
    ∃ v, fetch ww ft x r = some [v] ∧ z = put x d v := by
  rw [read_eq] at h
  obtain ⟨vs,get,h⟩ := option_bind_some h
  cases vs with
  | nil => cases h
  | cons v vs =>
    cases vs with
    | nil => cases h; exact ⟨_,get,rfl⟩
    | cons => cases h

theorem File.fetch {ft ft' : RawFuncTypes} (h : File m x y) (r : m.read i = some j)
    (ty : ft.valTy i = ft'.valTy j) :
    MemOpt.fetch ww ft x i = MemOpt.fetch ww ft' y j := by
  rw [MemOpt.fetch,MemOpt.fetch,ty,h.ptr r,h.heap]

theorem File.write {ft ft' : RawFuncTypes} (h : File m x y) (r : m.read i = some j)
    (args : rs.mapM m.read = some ds) (ty : ft.valTy i = ft'.valTy j) :
    MemOpt.write ww ft x i rs = MemOpt.write ww ft' y j ds := by
  rw [MemOpt.write,MemOpt.write,ty,h.ptr r,h.heap,h.values args]

/-- Word and vector writes round-trip even without assuming that arbitrary
raw inputs of a narrow integer type have already been truncated. -/
def lossless : BitsRep → Bool
  | .int .u64 | .vec _ => true
  | _ => false

private theorem roundTrip {rep : BitsRep} {a v bs} (ok : lossless rep = true)
    (enc : encodeElem ww x.heap (.bits rep a) [v] = some bs) (h : RawHeap) :
    bs.length = rep.byteSize ∧ decodeElem ww h (.bits rep a) bs = some [v] := by
  cases rep with
  | int w =>
    cases w <;> try cases ok
    cases v <;> try cases enc
    rename_i w
    have len : (encodeWidth .u64 w).length = (BitsRep.int .u64).byteSize := encodeWidth_length .u64 w
    refine ⟨len,?_⟩
    rw [decodeElem,ite_eq_left len,encodeWidth,decodeBytesNat_encodeBytesNat]
    exact congrArg (fun z => some [RawVal.word z]) (IntWidth.trunc64_u64 w)
    · intro _ bad; cases bad
  | float => cases ok
  | vec sh =>
    cases v <;> try cases enc
    rw [encodeElem] at enc
    split at enc
    · rename_i hit
      obtain ⟨shape,wf⟩ := Bool.and_eq_true_iff.mp hit
      cases of_decide_eq_true shape
      cases enc
      have valid := wfVec_iff.mp wf
      refine ⟨encodeSimdBytes_length valid,?_⟩
      rw [decodeElem,decode_encode_simd valid]; rfl
    cases enc

def exactCell (ft : RawFuncTypes) (i : Nat) :=
  match ft.valTy i with
  | some (.ptr (.bits b _) (.cell _) ..) => lossless b
  | _ => false

theorem readBack {ft r d h} (ty : exactCell ft r = true) (wr : write ww ft x r [d] = some h) :
    ∃ v, x.regs.find? d = some v ∧ fetch ww ft {x with heap := h} r = some [v] := by
  unfold exactCell at ty
  split at ty
  · rename_i b a k l u get
    rw [write,get] at wr
    obtain ⟨⟨j,o⟩,atPtr,wr⟩ := option_bind_some (show (ptr x r >>= _) = some h from wr)
    obtain ⟨vs,vals,wr⟩ := option_bind_some wr
    rw [values,Verify.mapM_cons] at vals
    obtain ⟨v,val,vals⟩ := option_bind_some vals
    cases vals
    obtain ⟨bs,enc,wr⟩ := option_bind_some wr
    obtain ⟨_,_,wr⟩ := option_bind_some wr
    obtain ⟨len,dec⟩ := roundTrip (x := x) ty enc h
    have back := RawHeap.readBytes_writeBytes wr
    rw [len] at back
    refine ⟨_,val,?_⟩
    rw [fetch,get]
    change (ptr x r >>= _) = _
    rw [atPtr,Option.bind_eq_bind,Option.bind_some]
    dsimp only [ElemTy.byteSize?,Option.bind_eq_bind,Option.bind_some]
    rw [back]; exact dec
  cases ty


def Knows (fs : Features) (x : RawState) := ∀ f v, (f,v) ∈ fs → x.caps f = v

def Holds (g : Context) (x y : RawState) : Fact → Prop
  | .none => True
  | .loaded r j => ∃ v, fetch g.p.wordWidth g.src x r = some [v] ∧ y.regs.find? j = some v
  | .packed d j tag arm => (x.regs.find? d = y.regs.find? j) ∧
      ∀ r, tag = some r → RawMachine.word x r = some (UInt64.ofNat arm)

structure Inputs (g : Context) (s : Scope) (x y : RawState) : Prop where
  left : Active g x
  right : Active g y true
  file : File s.map x y
  feat : Knows s.feat x
  fact : Holds g x y s.fact

structure Link (g : Context) (a b : Machine) : Prop where
  p : a.prog = g.p
  width : a.prog.wordWidth = b.prog.wordWidth
  schema : a.prog.schema = b.prog.schema
  packs : a.prog.packs = b.prog.packs
  statics : a.prog.statics = b.prog.statics
  src : a.raw.get g.fn = some g.src
  dst : b.raw.get g.fn = some g.dst
  limit : a.limit = b.limit
  mm : a.mm = b.mm
  back : ∀ h, g.header = some h → ∀ {x y}, Inputs g h.entry x y →
    Sim a {b with fuel := b.fuel - 1} (pc x h.src.2) (pc y h.dst.2)

theorem Link.left (l : Link g a b) (ax : Active g x) : a.raw.get x.funcId = some g.src :=
  ax.id.symm ▸ l.src
theorem Link.right (l : Link g a b) (ay : Active g y true) : b.raw.get y.funcId = some g.dst :=
  ay.id.symm ▸ l.dst

def Corr (g : Context) (s : Scope) (e f : Expr) :=
  ∀ {a b x y}, Link g a b → Inputs g s x y → Sim a b (pc x e) (pc y f)

variable {sc : Scope} {op op' : Instr}

theorem Inputs.pc (h : Inputs g sc x y) (e f) : Inputs g sc (MemOpt.pc x e) (MemOpt.pc y f) := by
  refine ⟨{h.left with},{h.right with},{h.file with},h.feat,?_⟩
  have fact := h.fact
  cases eq : sc.fact <;> rw [eq] at fact <;> exact fact

def Act (g : Context) (sc sc' : Scope) (op op' : Instr) : Prop :=
  ∀ {a b x y} (c : RawChoice), Link g a b → Inputs g sc x y →
  ∀ z, compute a.prog g.src a.mm a.limit c x op = some z →
    ∃ w, compute b.prog g.dst b.mm b.limit c y op' = some w ∧
      (Inputs g sc' z w ∨ (z.status ≠ .running ∧ w.status = z.status ∧ z.ioLog = w.ioLog ∧
        z.mmioLog = w.mmioLog))

def ordinary : Instr → Bool
  | .effect .. | .mem (.pushStack ..) => false
  | _ => true

theorem step {sc'} (h : Act g sc sc' op op') (normal : ordinary op = true)
    (tail : Corr g sc' e f) : Corr g sc (.step op e) (.step op' f) := by
  intro a b x y l input
  refine sync (x := pc x (.step op e)) (y := pc y (.step op' f)) input.left.run input.right.run rfl rfl ?_ ?_
  · intro t c _ _
    cases op with
    | pure | ghost => exact True.intro
    | mem o => cases o <;> first | exact True.intro | cases normal
    | effect => cases normal
  intro c z run
  rw [step_eq _ (l.left input.left)] at run
  obtain ⟨_,act,run⟩ := option_bind_some run
  cases run
  obtain ⟨w,act',post⟩ := h _ l (input.pc _ (.step op' f)) _ act
  refine ⟨pc w f,?_,?_⟩
  · rw [step_eq _ (l.right input.right),act']; rfl
  rcases post with ok | ⟨stop,eq,io,mm⟩
  · exact tail l ok
  exact finish (x := pc _ e) (y := pc w f) stop eq io mm

def Erase (g : Context) (sc sc' : Scope) (op : Instr) : Prop :=
  ∀ {x y}, Inputs g sc x y → ∀ z, compute g.p g.src zeroMmio 0 {} x op = some z →
    Inputs g sc' z y

theorem erase {sc'} (h : Erase g sc sc' op)
    (ind : ∀ mm n x, compute g.p g.src mm n {} x op = compute g.p g.src zeroMmio 0 {} x op)
    (normal : ordinary op = true)
    (tail : Corr g sc' e f) : Corr g sc (.step op e) f := by
  intro a b x y l input
  refine skip (x := pc x (.step op e)) input.left.run rfl ?_ ?_
  · cases op with
    | pure | ghost => exact True.intro
    | mem o => cases o <;> first | exact True.intro | cases normal
    | effect => cases normal
  intro z run
  rw [step_eq _ (l.left input.left)] at run
  obtain ⟨_,act,run⟩ := option_bind_some run
  cases run
  rw [l.p,show ({} : SchedChoice).toRaw = {} from rfl,ind] at act
  exact tail l (h (input.pc _ f) _ act)

theorem returned {cs cs' w w'} (args : rs.mapM sc.map.read = some ds) :
    Corr g sc (.ret rs cs w) (.ret ds cs' w') := by
  intro a b x y l h
  refine sync (x := pc x (.ret rs cs w)) (y := pc y (.ret ds cs' w')) h.left.run h.right.run rfl rfl (fun _ _ => True.intro) ?_
  intro c z run
  unfold Next transition at run ⊢
  dsimp only [pc] at run ⊢
  rw [l.left h.left] at run
  rw [l.right h.right]
  dsimp only [Option.bind_eq_bind,Option.bind_some,values,resume] at run ⊢
  have vals := h.file.values args
  unfold values at vals
  rw [vals,h.left.root,h.file.stack] at run
  rw [h.right.root]
  obtain ⟨vs,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  rw [get]
  dsimp only [Option.bind_some]
  rw [gd]
  refine ⟨_,rfl,?_⟩
  apply finish
  · intro eq; cases eq
  · rfl
  · exact h.file.io
  · exact h.file.mm

theorem reuse {r j d one cap pools feat pack} (ne : r ≠ d) (hit : sc.fact = .loaded r j) :
    Erase g sc {sc with map := .alias d j sc.map}
      (.mem (.load r one cap pools feat [d] pack)) := by
  intro x y h z run
  have cache := h.fact
  rw [hit] at cache
  obtain ⟨v,read,reg⟩ := cache
  obtain ⟨_,get,rfl⟩ := read_one run
  cases read.symm.trans get
  refine ⟨{h.left with},h.right,h.file.alias _ reg,h.feat,?_⟩
  dsimp only
  rw [hit]
  refine ⟨v,?_,reg⟩
  unfold fetch ptr put
  dsimp only
  rw [SortedMap.find?_insert_ne _ _ ne]
  exact read

theorem remember {r j d d' one cap pools feat pack one' cap' pools' feat' pack'}
    (reg : sc.map.read r = some j) (ty : g.src.valTy r = g.dst.valTy j) (ne : r ≠ d) :
    Act g sc {sc with map := .bind d d' sc.map, fact := .loaded r d'}
      (.mem (.load r one cap pools feat [d] pack))
      (.mem (.load j one' cap' pools' feat' [d'] pack')) := by
  intro a b x y c l h z run
  have width := l.width
  rw [l.p] at width
  rw [l.p] at run
  obtain ⟨v,get,rfl⟩ := read_one run
  have read := (h.file.fetch reg ty).symm.trans get
  refine ⟨put y d' v,?_,.inl ⟨{h.left with},{h.right with},h.file.bind _ _ _,h.feat,
    v,?_,SortedMap.find?_insert_same ..⟩⟩
  · rw [compute,memory,read_eq,← width,read]; rfl
  change fetch g.p.wordWidth g.src (put x d v) r = _
  unfold fetch ptr put
  dsimp only
  rw [SortedMap.find?_insert_ne _ _ ne]
  exact get


abbrev WriteOp (i : Instr) (r d : Nat) :=
  ∀ p ft mm lim c x, compute p ft mm lim c x i = access p.wordWidth ft x r [d] true

theorem forwarded {r j d d'} (lhs : WriteOp op r d) (rhs : WriteOp op' j d')
    (reg : sc.map.read r = some j) (arg : sc.map.read d = some d')
    (ty : g.src.valTy r = g.dst.valTy j) (ok : exactCell g.src r = true) :
    Act g sc {sc with fact := .loaded r d'} op op' := by
  intro a b x y c l h z run
  have width := l.width
  rw [l.p] at width
  rw [l.p] at run
  rw [lhs,write_eq] at run
  obtain ⟨heap,wr,run⟩ := option_bind_some run
  cases run
  have args : [d].mapM sc.map.read = some [d'] := by rw [Verify.mapM_cons,arg]; rfl
  have wr' := (h.file.write reg args ty).symm.trans wr
  obtain ⟨v,val,get⟩ := readBack ok wr
  refine ⟨{y with heap},?_,.inl ⟨{h.left with},{h.right with},{h.file with heap := rfl},h.feat,
    v,get,(h.file.regs _ _ arg).symm.trans val⟩⟩
  rw [rhs,write_eq,← width,wr']; rfl

def keep (f : Fact) (d j : Nat) : Fact :=
  match f with
  | .loaded r k => if r = d ∨ k = j then .none else f
  | .packed slot k tag _ => if slot = d ∨ k = j ∨ tag = some d then .none else f
  | .none => .none

theorem Inputs.put (h : Inputs g sc x y) (d j v) :
    Inputs g {sc with map := .bind d j sc.map, fact := keep sc.fact d j}
      (RawMachine.put x d v) (RawMachine.put y j v) := by
  refine ⟨{h.left with},{h.right with},h.file.bind _ _ _,h.feat,?_⟩
  have fact := h.fact
  dsimp only
  cases eq : sc.fact <;> try exact True.intro
  case loaded r k =>
    rw [eq] at fact
    obtain ⟨w,get,val⟩ := fact
    rw [keep]
    split
    · exact True.intro
    rename_i ne
    refine ⟨w,?_,?_⟩
    · unfold fetch ptr RawMachine.put
      dsimp only
      rw [SortedMap.find?_insert_ne _ _ (show r ≠ d from fun e => ne (.inl e))]
      exact get
    exact (SortedMap.find?_insert_ne _ _ (show k ≠ j from fun e => ne (.inr e))).trans val
  case packed slot k tag arm =>
    rw [eq] at fact
    obtain ⟨hit,disc⟩ := fact
    rw [keep]
    split
    · exact True.intro
    rename_i ne
    constructor
    · dsimp only [RawMachine.put]
      rw [SortedMap.find?_insert_ne _ _ (show slot ≠ d from fun e => ne (.inl e)),
        SortedMap.find?_insert_ne _ _ (show k ≠ j from fun e => ne (.inr (.inl e)))]
      exact hit
    intro r someTag
    unfold RawMachine.word RawMachine.put
    dsimp only
    rw [SortedMap.find?_insert_ne _ _ (show r ≠ d from fun e => ne (.inr (.inr (e ▸ someTag))))]
    exact disc r someTag

def PureEq (g : Context) (m : Map) (o o' : PureOp) (rs ds : List Nat) :=
  ∀ {x y}, File m x y → evalPure g.p.wordWidth g.src x o rs = evalPure g.p.wordWidth g.dst y o' ds

def pureCheck (g : Context) (m : Map) :
    (o o' : PureOp) → (rs ds : List Nat) → Check (PureEq g m o o' rs ds)
  | .const w v, .const w' v', [], [] =>
    if h : w = w' ∧ v = v' then accept (by obtain ⟨rfl,rfl⟩ := h; intro _ _ _; rfl) else reject
  | .toWord, .toWord, [i], [j] =>
    if h : m.read i = some j then accept (by
      intro x y file; rw [evalPure,evalPure,file.word h]) else reject
  | .unop o, .unop q, [i], [j] =>
    if h : o = q ∧ m.read i = some j then accept (by
      intro x y file; rw [evalPure,evalPure,file.word h.2,h.1]) else reject
  | .alu o, .alu q, [i,k], [j,l] =>
    if h : o = q ∧ m.read i = some j ∧ m.read k = some l ∧ g.src.valTy i = g.dst.valTy j then
      accept (by
        intro x y file; rw [evalPure,evalPure,file.word h.2.1,file.word h.2.2.1,h.1,h.2.2.2])
    else reject
  | .simd o _, .simd q _, rs, ds =>
    if h : o = q ∧ rs.mapM m.read = some ds then accept (by
      intro x y file; rw [evalPure,evalPure,file.values h.2,h.1]) else reject
  | _,_,_,_ => reject

theorem pureStep {o o' d j} (eq : PureEq g sc.map o o' rs ds) :
    Act g sc {sc with map := .bind d j sc.map, fact := keep sc.fact d j}
      (.pure o rs d) (.pure o' ds j) := by
  intro a b x y c l h z run
  have width := l.width
  rw [l.p] at width
  rw [l.p] at run
  rw [compute,eq h.file] at run
  cases val : evalPure g.p.wordWidth g.dst y o' ds <;> rw [val] at run <;> cases run
  exact ⟨_,by rw [compute,← width,val]; rfl,.inl (h.put _ _ _)⟩

def silent : GhostOp → Bool
  | .castPosVal .. | .castMem .. | .uncastMem .. | .deposit .. | .alignWeaken ..
  | .alignStep .. | .promoteAtomic .. | .demoteAtomic .. => false
  | _ => true

theorem silent_eq {o} (h : silent o = true) (x) : ghost x o = some x := by
  cases o <;> first | rfl | cases h

theorem ghostStep {o o'} (src : silent o = true) (dst : silent o' = true) :
    Act g sc sc (.ghost o) (.ghost o') := by
  intro a b x y c _ h z run
  rw [compute,silent_eq src] at run
  cases run
  exact ⟨_,silent_eq dst _,.inl h⟩


theorem staticStep {d n d' n' lo hi lo' hi' sid} :
    Act g sc {sc with map := .bind n n' (.bind d d' sc.map), fact := .none}
      (.mem (.staticPtr d n lo hi sid)) (.mem (.staticPtr d' n' lo' hi' sid)) := by
  intro a b x y c l h z run
  rw [compute,memory,Prog.lookupStatic?,l.statics,l.schema,l.width,h.file.heap] at run
  obtain ⟨st,get,run⟩ := option_bind_some run
  obtain ⟨j,loc,run⟩ := option_bind_some run
  obtain ⟨stride,size,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  have post := (h.put d d' (.ptr j 0)).put n n' (num (st.bytes.length / stride))
  refine ⟨_,?_,.inl ⟨post.left,post.right,post.file,post.feat,True.intro⟩⟩
  rw [compute,memory,Prog.lookupStatic?,get,Option.bind_eq_bind,Option.bind_some,loc,
    Option.bind_eq_bind,Option.bind_some,size,Option.bind_eq_bind,Option.bind_some,gd]; rfl

theorem splitStep {d j d' j' stride r r' n n' k k'}
    (reg : sc.map.read r = some r') (len : sc.map.read n = some n') :
    Act g sc {sc with map := .bind j j' (.bind d d' sc.map), fact := .none}
      (.mem (.ptrSplit d j stride r n k)) (.mem (.ptrSplit d' j' stride r' n' k')) := by
  intro a b x y c l h z run
  rw [compute,memory,h.file.ptr reg,h.file.word len] at run
  obtain ⟨⟨b₀,o⟩,get,run⟩ := option_bind_some run
  obtain ⟨v,val,run⟩ := option_bind_some run
  cases run
  have post := (h.put d d' (.ptr b₀ o)).put j j' (.ptr b₀ (o+stride*v.toNat))
  refine ⟨_,?_,.inl ⟨post.left,post.right,post.file,post.feat,True.intro⟩⟩
  rw [compute,memory,get,Option.bind_eq_bind,Option.bind_some,val]; rfl

def Move (o : GhostOp) (i j : Nat) :=
  ∀ x, ghost x o = (do return put x j (← x.regs.find? i))

theorem moveStep {o o' r r' d d'} (src : Move o r d) (dst : Move o' r' d')
    (reg : sc.map.read r = some r') :
    Act g sc {sc with map := .bind d d' sc.map, fact := keep sc.fact d d'}
      (.ghost o) (.ghost o') := by
  intro a b x y c _ h z run
  rw [compute,src,h.file.regs _ _ reg] at run
  obtain ⟨v,get,run⟩ := option_bind_some run
  cases run
  exact ⟨_,by rw [compute,dst,get]; rfl,.inl (h.put _ _ _)⟩

private theorem releaseAt {y : RawState} {r j} (stack : Bool) (p : ptr y r = some (j,0)) :
    release y r stack = (do
      let b ← y.heap.getBlock j
      guard (!b.isStatic && b.isStack == stack)
      let h ← y.heap.freeBlock j
      if !stack then return {y with heap := h}
      let (k,n)::rest := y.hwStack | none
      guard (k == j)
      return {y with heap := h,hwStack := rest,stackUsed := y.stackUsed-n}) := by
  rw [release,p]; rfl

theorem freeStep {o o' r r' stack}
    (src : ∀ p ft mm lim c x, compute p ft mm lim c x o = release x r stack)
    (dst : ∀ p ft mm lim c x, compute p ft mm lim c x o' = release x r' stack)
    (reg : sc.map.read r = some r') :
    Act g sc {sc with fact := .none} o o' := by
  intro a b x y c _ h z run
  rw [src,release,h.file.ptr reg,h.file.heap,h.file.stack,h.file.used] at run
  obtain ⟨⟨j,o⟩,get,run⟩ := option_bind_some run
  cases o with
  | succ => cases run
  | zero =>
    obtain ⟨bl,hit,run⟩ := option_bind_some run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨heap,freed,run⟩ := option_bind_some run
    rw [dst,releaseAt stack get,hit,Option.bind_eq_bind,Option.bind_some,gd,
      Option.bind_eq_bind,Option.bind_some,freed,Option.bind_eq_bind,Option.bind_some]
    cases stack with
    | false =>
      cases run
      exact ⟨_,rfl,.inl ⟨{h.left with},{h.right with},{h.file with heap := rfl,stack := rfl,used := rfl},h.feat,True.intro⟩⟩
    | true =>
      cases st : y.hwStack with
      | nil => rw [st] at run; cases run
      | cons hd tl =>
        rw [st] at run
        obtain ⟨_,ok,run⟩ := option_bind_some run
        cases run
        dsimp only
        rw [ok]
        exact ⟨_,rfl,.inl ⟨{h.left with},{h.right with},
          {h.file with heap := rfl,stack := rfl,used := rfl},h.feat,True.intro⟩⟩

/-! A full single-slot payload is a register move. Keep the tag equation
separate, since the branch reads the encoded discriminant. -/
theorem packStep {k ps arm pv w tag d arg j} (reg : sc.map.read arg = some j)
    (fresh : ∀ r, tag = some r → d ≠ r) :
    Erase g sc {sc with map := .hide tag (.alias d j sc.map), fact := .packed d j tag arm}
      (.mem (.mkPack k ps arm pv w tag [d] none [arg] [] [])) := by
  intro x y h z run
  rw [compute,memory] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨vs,vals,run⟩ := option_bind_some run
  rw [values,Verify.mapM_cons] at vals
  obtain ⟨v,get,vals⟩ := option_bind_some vals
  cases vals
  obtain ⟨_,mk,run⟩ := option_bind_some run
  cases mk
  have hit := (h.file.regs _ _ reg).symm.trans get
  have slot := h.file.alias d hit
  cases tag with
  | none =>
    cases run
    exact ⟨{h.left with},h.right,{slot with regs := fun i k read => slot.regs i k read},h.feat,slot.regs d j (by rw [Map.read,ite_eq_left rfl]),
      fun _ e => nomatch e⟩
  | some r =>
    cases run
    have ne := fresh r rfl
    refine ⟨{h.left with},h.right,?_,h.feat,?_,?_⟩
    · refine {slot with regs := ?_}
      intro i k read
      by_cases eq : i = r
      · subst i
        rw [Map.read,ite_eq_left rfl] at read
        cases read
      rw [Map.read,ite_eq_right (fun e => eq (Option.some.inj e).symm)] at read
      exact (SortedMap.find?_insert_ne _ _ eq).trans (slot.regs i k read)
    · exact (SortedMap.find?_insert_ne _ _ ne).trans (slot.regs d j (by rw [Map.read,ite_eq_left rfl]))
    · intro i eq
      cases eq
      unfold word
      dsimp only [put]
      rw [SortedMap.find?_insert_same]; rfl


theorem openSlot {slot j tag arm d} (hit : sc.fact = .packed slot j tag arm)
    (h : Inputs g sc x y) (run : unpack x [slot] [d] [] = some z) :
    Inputs g {sc with map := .alias d j sc.map, fact := .none} z y := by
  have fact := h.fact
  rw [hit] at fact
  obtain ⟨eq,_⟩ := fact
  obtain ⟨vs,vals,run⟩ := option_bind_some run
  change values x [slot] = some vs at vals
  rw [values,Verify.mapM_cons,eq] at vals
  obtain ⟨v,get,vals⟩ := option_bind_some vals
  cases vals
  cases run
  exact ⟨{h.left with},h.right,h.file.alias _ get,h.feat,True.intro⟩

theorem openStep {slot j arm d k ps pv q} (hit : sc.fact = .packed slot j none arm) :
    Erase g sc {sc with map := .alias d j sc.map, fact := .none}
      (.mem (.openPack k ps pv q [slot] none [d] [] [])) :=
  fun h _ run => openSlot hit h run

theorem openBranch {slot j arm d k ps pv r specs es pd spec}
    (hit : sc.fact = .packed slot j (some r) arm) (get : g.p.packs.lookup? k = some pd)
    (disc : pd.disc = .tag) (small : (UInt64.ofNat arm).toNat = arm)
    (atSpec : listGet specs arm = some spec) (vs : spec.valDsts = [d])
    (zs : spec.zeroWitDsts = []) (atArm : listGet es arm = some e)
    (body : Corr g {sc with map := .alias d j sc.map, fact := .none} e f) :
    Corr g sc (.branch (.brOpenPack k ps pv (some r) [slot] none specs) es) f := by
  intro a b x y l h
  let src := pc x (.branch (.brOpenPack k ps pv (some r) [slot] none specs) es)
  have input := h.pc (.branch (.brOpenPack k ps pv (some r) [slot] none specs) es) f
  have fact := input.fact
  rw [hit] at fact
  obtain ⟨_,tag⟩ := fact
  have val := tag r rfl
  apply skip (a := a) (b := b) (x := src) (y := pc y f) h.left.run rfl True.intro
  intro z run
  rw [branch_eq _ _ (l.left h.left)] at run
  obtain ⟨⟨idx,u⟩,n,run⟩ := option_bind_some run
  rw [narrow,l.p,get,Option.bind_eq_bind,Option.bind_some,disc,packArm] at n
  dsimp only [Option.bind_eq_bind,Option.bind_some] at n
  rw [val] at n
  dsimp only [Option.bind_some,pure] at n
  rw [small,atSpec,Option.bind_some,vs,zs] at n
  obtain ⟨_,un,n⟩ := option_bind_some n
  cases n
  dsimp only at run
  rw [atArm] at run
  cases run
  exact body l (openSlot hit input un)

def Scope.assume (sc : Scope) (isa : IsaFeat) (v : Bool) :=
  {sc with feat := (isa,v)::sc.feat}

theorem Inputs.assume (h : Inputs g sc x y) {isa v} (eq : x.caps isa = v) :
    Inputs g (sc.assume isa v) x y := by
  refine {h with feat := ?_}
  intro i j m
  cases m with
  | head => exact eq
  | tail _ mem => exact h.feat _ _ mem

theorem positive {isa c src u v yes no}
    (known : (isa,true) ∈ sc.feat) (body : Corr g sc yes f) :
    Corr g sc (.branch (.brHasFeat isa c) [yes,no]) (.step (.ghost (.dupImm src u v)) f) := by
  intro a b x y l h
  refine sync (x := pc x (.branch (.brHasFeat isa c) [yes,no]))
    (y := pc y (.step (.ghost (.dupImm src u v)) f))
    h.left.run h.right.run rfl rfl (fun _ _ => True.intro) ?_
  intro ch z run
  rw [branch_eq _ _ (l.left h.left),narrow] at run
  simp only [pc,h.feat _ _ known] at run
  cases run
  refine ⟨pc y f,?_,body l h⟩
  rw [step_eq _ (l.right h.right)]; rfl

theorem negative {isa c yes no}
    (known : (isa,false) ∈ sc.feat) (body : Corr g sc no f) :
    Corr g sc (.branch (.brHasFeat isa c) [yes,no]) f := by
  intro a b x y l h
  refine skip (x := pc x (.branch (.brHasFeat isa c) [yes,no])) h.left.run rfl True.intro ?_
  intro z run
  rw [branch_eq _ _ (l.left h.left),narrow] at run
  simp only [pc,h.feat _ _ known] at run
  cases run
  exact body l h

theorem feature {isa c c' yes no yes' no'}
    (a₀ : Corr g (sc.assume isa true) yes yes') (a₁ : Corr g (sc.assume isa false) no no') :
    Corr g sc (.branch (.brHasFeat isa c) [yes,no])
      (.branch (.brHasFeat isa c') [yes',no']) := by
  intro a b x y l h
  refine sync (x := pc x (.branch (.brHasFeat isa c) [yes,no]))
    (y := pc y (.branch (.brHasFeat isa c') [yes',no']))
    h.left.run h.right.run rfl rfl (fun _ _ => True.intro) ?_
  intro ch z run
  rw [branch_eq _ _ (l.left h.left),narrow] at run
  rw [branch_eq _ _ (l.right h.right),narrow]
  have same := congrFun h.file.caps isa
  cases eq : x.caps isa <;> simp only [pc,eq] at run <;> cases run
  · exact ⟨_,by simp only [pc,← same,eq]; rfl,a₁ l (h.assume eq)⟩
  · exact ⟨_,by simp only [pc,← same,eq]; rfl,a₀ l (h.assume eq)⟩


theorem takeBytes {n n' k mid mid' d d' t t' yes no yes' no'}
    (reg : sc.map.read n = some n')
    (a₀ : Corr g {sc with map := .bind t t' (.bind d d' sc.map), fact := .none} yes yes')
    (a₁ : Corr g sc no no') :
    Corr g sc (.branch (.brTakeBytes n k mid d t) [yes,no])
      (.branch (.brTakeBytes n' k mid' d' t') [yes',no']) := by
  intro a b x y l h
  let src := pc x (.branch (.brTakeBytes n k mid d t) [yes,no])
  let dst := pc y (.branch (.brTakeBytes n' k mid' d' t') [yes',no'])
  apply sync (x := src) (y := dst) h.left.run h.right.run rfl rfl (fun _ _ => True.intro)
  intro ch z run
  rw [branch_eq _ _ (l.left h.left),narrow] at run
  rw [branch_eq _ _ (l.right h.right),narrow]
  have val : word src n = word dst n' := h.file.word reg
  dsimp only [src,dst] at val
  rw [val] at run
  cases v : word dst n' with
  | none => unfold dst at v; rw [v] at run; cases run
  | some w =>
    unfold dst at v
    rw [v] at run
    by_cases ok : k ≤ w.toNat
    · dsimp only [Option.bind_eq_bind,Option.bind_some] at run ⊢
      rw [ite_eq_left ok] at run ⊢
      cases run
      have post := (h.put d d' .zeroSlot).put t t' (num (w.toNat-k))
      exact ⟨_,rfl,a₀ l ⟨post.left,post.right,post.file,post.feat,True.intro⟩⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some] at run ⊢
    rw [ite_eq_right ok] at run ⊢
    cases run
    exact ⟨_,rfl,a₁ l h⟩

private theorem orTrue (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem pushStep {n al k lo hi i len r d o f₀ m₀ w k' lo' hi' i' len' r' d' o' f' m' w'}
    (body : Corr g {sc with map := .bind d d' (.bind r r' (.bind len len' sc.map)), fact := .none} e f) :
    Corr g sc (.step (.mem (.pushStack n al k lo hi i len r d o f₀ m₀ w)) e)
      (.step (.mem (.pushStack n al k' lo' hi' i' len' r' d' o' f' m' w')) f) := by
  intro a b x y l h
  let src := pc x (.step (.mem (.pushStack n al k lo hi i len r d o f₀ m₀ w)) e)
  let dst := pc y (.step (.mem (.pushStack n al k' lo' hi' i' len' r' d' o' f' m' w')) f)
  apply sync (x := src) (y := dst) h.left.run h.right.run rfl rfl
  · intro t c atY ad
    change ∀ addr, c.allocAddr = some addr → (x.heap.allocBlock a.prog.wordWidth addr n al true).isSome = true
    rw [h.file.heap,l.width]
    exact atY.push ad rfl
  intro ch z run
  rw [step_eq _ (l.left h.left)] at run
  rw [step_eq _ (l.right h.right)]
  obtain ⟨u,act,run⟩ := option_bind_some run
  cases run
  rw [compute,memory,push] at act ⊢
  let size := rawPaddedStackBytes n al
  let addr := ch.toRaw.allocAddr.getD (rawPaddedStackBytes y.nextAddr al)
  have sameA : src.nextAddr = y.nextAddr := h.file.addr
  have sameU : src.stackUsed = y.stackUsed := h.file.used
  have sameH : src.heap = y.heap := h.file.heap
  unfold src at sameA sameU sameH
  rw [sameA,sameU,l.limit,l.width,sameH] at act
  by_cases over : y.stackUsed + size > b.limit ∨ addr+n ≥ b.prog.wordWidth.maxAddr
  · have full : (decide (y.stackUsed + size > b.limit) || decide (addr+n ≥ b.prog.wordWidth.maxAddr)) = true :=
      (orTrue _ _).mpr (over.imp (fun v => decide_eq_true v) (fun v => decide_eq_true v))
    rw [ite_eq_left full] at act
    cases act
    have big : (decide (dst.stackUsed + size > b.limit) ||
        decide (ch.toRaw.allocAddr.getD (rawPaddedStackBytes dst.nextAddr al)+n ≥ b.prog.wordWidth.maxAddr)) = true := full
    unfold dst at big
    rw [ite_eq_left big]
    refine ⟨_,rfl,?_⟩
    apply finish
    · intro eq; cases eq
    · rfl
    · exact h.file.io
    · exact h.file.mm
  have small : (decide (y.stackUsed + size > b.limit) || decide (addr+n ≥ b.prog.wordWidth.maxAddr)) ≠ true :=
    fun e => over (((orTrue _ _).mp e).imp of_decide_eq_true of_decide_eq_true)
  have fits : (decide (dst.stackUsed + size > b.limit) ||
      decide (ch.toRaw.allocAddr.getD (rawPaddedStackBytes dst.nextAddr al)+n ≥ b.prog.wordWidth.maxAddr)) ≠ true := small
  unfold dst at fits
  rw [ite_eq_right small] at act
  rw [ite_eq_right fits]
  obtain ⟨u,alloc,act⟩ := option_bind_some act
  rw [allocate,sameH,sameA] at alloc
  obtain ⟨⟨j,heap⟩,get,alloc⟩ := option_bind_some alloc
  cases alloc
  cases act
  have post := ((h.put len len' (num n)).put r r' (.ptr j 0)).put d d' .zeroSlot
  change y.heap.allocBlock b.prog.wordWidth addr n al true = _ at get
  have alloc' : dst.heap.allocBlock b.prog.wordWidth
      (ch.toRaw.allocAddr.getD (rawPaddedStackBytes dst.nextAddr al)) n al true = some (j,heap) := get
  unfold dst at alloc'
  rw [allocate,alloc']
  refine ⟨_,rfl,?_⟩
  apply body l
  refine ⟨{h.left with},{h.right with},?_,post.feat,True.intro⟩
  exact {post.file with
    heap := rfl,addr := rfl,used := rfl
    stack := congrArg (List.cons (y.heap.nextLoc,size)) h.file.stack}


def Context.inside (g : Context) (h : Header) := {g with header := some h}

/-- A backedge spends one scheduler choice. Induction on the remaining
target prefix ties the loop without unfolding it or bounding its execution. -/
theorem iterate (l : Link g a b) {h : Header}
    (body : Corr (g.inside h) h.entry h.src.2 h.dst.2)
    (input : Inputs (g.inside h) h.entry x y) :
    Sim a b (pc x h.src.2) (pc y h.dst.2) := by
  suffices all : ∀ n x y, Inputs (g.inside h) h.entry x y →
      Sim a {b with fuel := n} (pc x h.src.2) (pc y h.dst.2) from @all b.fuel _ _ input
  intro n
  induction n with
  | zero =>
    intro x y state s t src dst _ cs _ len
    cases cs with
    | nil =>
      refine ⟨[],.nil,?_⟩
      have rs := src.running state.left.run
      have rt := dst.running state.right.run
      rw [Execution.run,Execution.run,runSteps,runSteps,ConcState.outcome,ConcState.outcome,rs,rt]
    | cons => exact False.elim (Nat.not_succ_le_zero _ len)
  | succ n ih =>
    intro x y state
    refine @body a {b with fuel := n+1} x y ?_ state
    refine ⟨l.p,l.width,l.schema,l.packs,l.statics,l.src,l.dst,l.limit,l.mm,?_⟩
    intro k eq u v inv
    cases eq
    exact @ih _ _ inv

def coversPrefix (m outer : Map) : Nat → Bool
  | 0 => true
  | i+1 => coversPrefix m outer i &&
      match outer.read i with
      | none => true
      | some j => decide (m.read i = some j)

def covers (m : Map) (h : Header) := coversPrefix m h.outer h.bound

theorem covered {outer : Map} {n} (ok : coversPrefix m outer n = true)
    (lt : i < n) (read : outer.read i = some j) : m.read i = some j := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [coversPrefix] at ok
    obtain ⟨tail,head⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
    · subst n
      rw [read] at head
      exact of_decide_eq_true head
    exact ih tail less

theorem File.cut {h : Header} (file : File m x y) (ok : covers m h = true) :
    File (.cut h.bound h.outer) x y := by
  refine {file with regs := ?_}
  intro i j read
  rw [Map.read] at read
  split at read
  · rename_i lt
    exact file.regs _ _ (covered ok lt read)
  cases read

def emptyHeader (sc : Scope) (n : Nat) (e f : Expr) : Header :=
  ⟨([],e),([],f),sc.map,n,sc.fact⟩

theorem loopEntry {cs w ds q cs' w' ds' q'} (n : Nat)
    (tail : Corr (g.inside (emptyHeader sc n e f)) (emptyHeader sc n e f).entry e f) :
    Corr g sc (.loop [] cs w [] ds q e) (.loop [] cs' w' [] ds' q' f) := by
  intro a b x y l h
  apply sync (x := pc x (.loop [] cs w [] ds q e)) (y := pc y (.loop [] cs' w' [] ds' q' f))
    h.left.run h.right.run rfl rfl (fun _ _ => True.intro)
  intro c z run
  rw [Next,transition] at run ⊢
  dsimp only [pc] at run ⊢
  rw [l.left h.left] at run
  rw [l.right h.right]
  cases run
  refine ⟨_,rfl,?_⟩
  apply iterate (x := {x with loopTarget := some ([],e)}) (y := {y with loopTarget := some ([],f)})
    (h := emptyHeader sc n e f) l tail
  refine ⟨⟨h.left.id,h.left.run,h.left.root,rfl⟩,⟨h.right.id,h.right.run,h.right.root,rfl⟩,
    {h.file with regs := ?_},(fun _ _ m => nomatch m),?_⟩
  · intro i j read
    change Map.read (.cut n sc.map) i = some j at read
    rw [Map.read] at read
    split at read
    · exact h.file.regs _ _ read
    cases read
  have fact := h.fact
  change Holds _ _ _ sc.fact
  cases eq : sc.fact <;> rw [eq] at fact <;> exact fact

theorem switch {r r' yes yes' no no'} (reg : sc.map.read r = some r')
    (left : Corr g sc yes yes') (right : Corr g sc no no') :
    Corr g sc (.branch (.brSwitch r 1) [yes,no]) (.branch (.brSwitch r' 1) [yes',no']) := by
  intro a b x y l h
  let src := pc x (.branch (.brSwitch r 1) [yes,no])
  let dst := pc y (.branch (.brSwitch r' 1) [yes',no'])
  apply sync (x := src) (y := dst) h.left.run h.right.run rfl rfl (fun _ _ => True.intro)
  intro c z run
  rw [branch_eq _ _ (l.left h.left),narrow] at run
  rw [branch_eq _ _ (l.right h.right),narrow]
  have val : word src r = word dst r' := h.file.word reg
  dsimp only [src,dst] at val
  rw [val] at run
  cases v : word dst r' with
  | none => unfold dst at v; rw [v] at run; cases run
  | some w =>
    unfold dst at v
    rw [v] at run
    dsimp only [Option.bind_eq_bind,Option.bind_some,pure] at run ⊢
    cases n : w.toNat with
    | zero => rw [n] at run; cases run; exact ⟨_,rfl,left l h⟩
    | succ k =>
      have one : min (k + 1) 1 = 1 := Nat.min_eq_right (Nat.succ_pos k)
      rw [n,one] at run
      rw [one]
      cases run
      exact ⟨_,rfl,right l h⟩

private theorem File.trim (file : File m x y) (n) : File (.cut n m) x y := by
  refine {file with regs := ?_}
  intro i j read
  rw [Map.read] at read
  split at read
  · exact file.regs _ _ read
  cases read

def carried (sc : Scope) (i j : Nat) (e f : Expr) : Header :=
  ⟨([i],e),([j],f),sc.map,i,keep sc.fact i j⟩

theorem singleLoop {i j r r' cs w ds q cs' w' ds' q' ty ty'}
    (reg : sc.map.read r = some r')
    (tail : Corr (g.inside (carried sc i j e f)) (carried sc i j e f).entry e f) :
    Corr g sc (.loop [r] cs w [(i,ty)] ds q e) (.loop [r'] cs' w' [(j,ty')] ds' q' f) := by
  intro a b x y l h
  let src := pc x (.loop [r] cs w [(i,ty)] ds q e)
  let dst := pc y (.loop [r'] cs' w' [(j,ty')] ds' q' f)
  apply sync (x := src) (y := dst) h.left.run h.right.run rfl rfl (fun _ _ => True.intro)
  intro c z run
  rw [Next,transition] at run ⊢
  dsimp only [src,dst,pc] at run ⊢
  rw [l.left h.left] at run
  rw [l.right h.right]
  dsimp only [Option.bind_eq_bind,Option.bind_some,jump,values] at run ⊢
  rw [Verify.mapM_cons,h.file.regs _ _ reg] at run
  obtain ⟨vs,vals,run⟩ := option_bind_some run
  obtain ⟨v,val,vals⟩ := option_bind_some vals
  cases vals
  cases run
  rw [Verify.mapM_cons,val]
  refine ⟨_,rfl,?_⟩
  let hd := carried sc i j e f
  apply iterate (x := {put x i v with loopTarget := some hd.src})
    (y := {put y j v with loopTarget := some hd.dst}) (h := hd) l tail
  refine ⟨⟨h.left.id,h.left.run,h.left.root,rfl⟩,⟨h.right.id,h.right.run,h.right.root,rfl⟩,
    {((h.file.trim i).bind i j v) with},(fun _ _ mem => nomatch mem),?_⟩
  have fact := (h.put i j v).fact
  change Holds _ _ _ (keep sc.fact i j)
  dsimp only at fact
  cases eq : keep sc.fact i j <;> rw [eq] at fact <;> exact fact

theorem continueOne {cs w cs' w' hd i j r r'} (head : g.header = some hd)
    (ps : hd.src.1 = [i]) (qs : hd.dst.1 = [j])
    (cover : covers sc.map hd = true) (cache : keep sc.fact i j = hd.cache)
    (reg : sc.map.read r = some r') :
    Corr g sc (.contLoop [r] cs w) (.contLoop [r'] cs' w') := by
  intro a b x y l state
  apply guardedSync (x := pc x (.contLoop [r] cs w)) (y := pc y (.contLoop [r'] cs' w'))
    state.left.run state.right.run rfl rfl (fun _ _ => True.intro)
  intro c z run
  rw [Next,transition] at run ⊢
  dsimp only [pc] at run ⊢
  rw [l.left state.left,state.left.target,head] at run
  rw [l.right state.right,state.right.target,head]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,jump,values] at run ⊢
  rw [ps,Verify.mapM_cons,state.file.regs _ _ reg] at run
  obtain ⟨vs,vals,run⟩ := option_bind_some run
  obtain ⟨v,val,vals⟩ := option_bind_some vals
  cases vals
  cases run
  rw [qs,Verify.mapM_cons,val]
  refine ⟨_,rfl,?_⟩
  have lt : x.loopTarget = some hd.src := by rw [state.left.target,head]; rfl
  have rt : y.loopTarget = some hd.dst := by rw [state.right.target,head]; rfl
  rw [← lt,← rt]
  apply l.back hd head (x := put x i v) (y := put y j v)
  have post := state.put i j v
  have fact := post.fact
  dsimp only at fact
  rw [cache] at fact
  refine ⟨post.left,post.right,?_,(fun _ _ m => nomatch m),fact⟩
  unfold Header.entry
  rw [ps,qs]
  exact (state.file.cut cover).bind i j v

theorem again {cs w cs' w' h} (head : g.header = some h)
    (ps : h.src.1 = []) (qs : h.dst.1 = [])
    (cover : covers sc.map h = true) (cache : sc.fact = h.cache) :
    Corr g sc (.contLoop [] cs w) (.contLoop [] cs' w') := by
  intro a b x y l state
  apply guardedSync (x := pc x (.contLoop [] cs w)) (y := pc y (.contLoop [] cs' w'))
    state.left.run state.right.run rfl rfl (fun _ _ => True.intro)
  intro c z run
  rw [Next,transition] at run ⊢
  dsimp only [pc] at run ⊢
  rw [l.left state.left,state.left.target,head] at run
  rw [l.right state.right,state.right.target,head]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,jump] at run ⊢
  rw [ps] at run
  rw [qs]
  cases run
  refine ⟨_,rfl,?_⟩
  have lt : x.loopTarget = some h.src := by rw [state.left.target,head]; rfl
  have rt : y.loopTarget = some h.dst := by rw [state.right.target,head]; rfl
  rw [← lt,← rt]
  apply l.back h head (x := x) (y := y)
  have fact := state.fact
  rw [cache] at fact
  refine ⟨state.left,state.right,?_,(fun _ _ m => nomatch m),fact⟩
  unfold Header.entry
  rw [ps,qs]
  exact state.file.cut cover

/-- The preheader may read only a location read unconditionally on entry.
Source progress supplies the read, even for an arbitrary initial heap. -/
theorem firstRead {u cs w i ty ds q r n cap d}
    (hit : a.raw.get x.funcId = some g.src) (run : x.status = .running) (ne : r ≠ i)
    (src : At a s (pc x (.loop [u] cs w [(i,ty)] ds q
      (.step (.mem (.load r n cap [] none [d] none)) e)))) (safe : a.Safe s) :
    ∃ v, fetch a.prog.wordWidth g.src x r = some [v] := by
  obtain ⟨_,_,_,act,_,live,safe'⟩ := src.advance (c := {}) run rfl rfl True.intro safe
  rw [Next,transition] at act
  dsimp only [pc] at act
  rw [hit] at act
  dsimp only [Option.bind_eq_bind,Option.bind_some,jump,values] at act
  rw [Verify.mapM_cons] at act
  obtain ⟨vs,vals,act⟩ := option_bind_some act
  obtain ⟨v,_,vals⟩ := option_bind_some vals
  cases vals
  cases act
  let body := Expr.step (.mem (.load r n cap [] none [d] none)) e
  let z := {put x i v with loopTarget := some ([i],body)}
  change At a _ (pc z (.step (.mem (.load r n cap [] none [d] none)) e)) at live
  obtain ⟨_,_,_,read,_,_,_⟩ := live.advance (c := {}) run rfl rfl True.intro safe'
  rw [step_eq _ (show a.raw.get z.funcId = some g.src from hit)] at read
  obtain ⟨_,acc,_⟩ := option_bind_some read
  obtain ⟨val,get,_⟩ := read_one acc
  change fetch a.prog.wordWidth g.src (put x i v) r = _ at get
  unfold fetch ptr put at get
  dsimp only at get
  rw [SortedMap.find?_insert_ne _ _ ne] at get
  exact ⟨_,get⟩

def preload (sc : Scope) (r j : Nat) : Scope :=
  {sc with map := .forget j sc.map, fact := .loaded r j}

def Ready (g : Context) (e : Expr) (r : Nat) :=
  ∀ {a : Machine} {x : RawState} {s}, a.raw.get x.funcId = some g.src → x.status = .running →
    At a s (pc x e) → a.Safe s → ∃ v, fetch a.prog.wordWidth g.src x r = some [v]

theorem firstReadEmpty {cs w ds q n cap d r} :
    Ready g (.loop [] cs w [] ds q (.step (.mem (.load r n cap [] none [d] none)) e)) r := by
  intro a x s hit run src safe
  obtain ⟨_,_,_,act,_,live,safe'⟩ := src.advance (c := {}) run rfl rfl True.intro safe
  rw [Next,transition] at act
  dsimp only [pc] at act
  rw [hit] at act
  cases act
  let body := Expr.step (.mem (.load r n cap [] none [d] none)) e
  let z := {x with loopTarget := some ([],body)}
  change At a _ (pc z (.step (.mem (.load r n cap [] none [d] none)) e)) at live
  obtain ⟨_,_,_,read,_,_,_⟩ := live.advance (c := {}) run rfl rfl True.intro safe'
  rw [step_eq _ (show a.raw.get z.funcId = some g.src from hit)] at read
  obtain ⟨_,acc,_⟩ := option_bind_some read
  obtain ⟨val,get,_⟩ := read_one acc
  exact ⟨_,get⟩

theorem hoist {r r' n' cap' j}
    (reg : sc.map.read r = some r') (tyeq : g.src.valTy r = g.dst.valTy r')
    (ready : Ready g e r)
    (tail : Corr g (preload sc r j) e f) :
    Corr g sc e (.step (.mem (.load r' n' cap' [] none [j] none)) f) := by
  intro a b x y l h s t src dst safe choices sched bound
  cases choices with
  | nil =>
    refine ⟨[],.nil,?_⟩
    rw [Execution.run,Execution.run,runSteps,runSteps,ConcState.outcome,ConcState.outcome,
      src.running h.left.run,dst.running h.right.run]
  | cons c cs =>
    have ad := sched [] c cs rfl (dst.running h.right.run)
    obtain ⟨v,get⟩ := ready (l.left h.left) h.left.run src safe
    rw [l.p] at get
    have read := (h.file.fetch reg tyeq).symm.trans get
    have step : Next b (pc y (.step (.mem (.load r' n' cap' [] none [j] none)) f)) c =
        some (pc (put y j v) f) := by
      rw [step_eq _ (l.right h.right),compute,memory,read_eq,← l.width,l.p]
      change ((fetch g.p.wordWidth g.dst y r' >>= _) >>= _) = _
      rw [read]; rfl
    obtain ⟨_,_,act,live⟩ := dst.follow h.right.run rfl (dst.1.unique_tid ad) step
    have post : Inputs g (preload sc r j) x (put y j v) :=
      ⟨h.left,{h.right with},h.file.forget j v,h.feat,v,get,SortedMap.find?_insert_same ..⟩
    obtain ⟨_,legal,eq⟩ := tail l post src live safe cs (Execution.tail ad act sched)
      (Nat.le_trans (Nat.le_succ _) bound)
    refine ⟨_,legal,?_⟩
    unfold Execution.step at act
    rw [Execution.run,runSteps,dst.running h.right.run,act]
    exact eq

/-- Only the checked operation and its successor environment survive
elaboration. No interpreter or proof search is part of the optimizer. -/
abbrev Action (g : Context) (sc : Scope) (i j : Instr) :=
  Option {out : Scope // Act g sc out i j}

def writes (g : Context) (sc : Scope) (i j : Instr) (r d r' d' : Nat)
    (left : WriteOp i r d) (right : WriteOp j r' d') : Action g sc i j :=
  if h : sc.map.read r = some r' ∧ sc.map.read d = some d' ∧
      g.src.valTy r = g.dst.valTy r' ∧ exactCell g.src r = true then
    some ⟨_,forwarded left right h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  else none

theorem oneStep {d d' r r'} :
    Act g sc {sc with map := .bind d d' sc.map, fact := keep sc.fact d d'}
      (.mem (.oneLen d r)) (.mem (.oneLen d' r')) := by
  intro a b x y c _ h z run
  cases run
  exact ⟨_,rfl,.inl (h.put _ _ _)⟩

theorem bytesStep {d d' r r' stride} (reg : sc.map.read r = some r') :
    Act g sc {sc with map := .bind d d' sc.map, fact := keep sc.fact d d'}
      (.mem (.lenBytes d stride r)) (.mem (.lenBytes d' stride r')) := by
  intro a b x y c _ h z run
  rw [compute,memory,h.file.word reg] at run
  obtain ⟨v,val,run⟩ := option_bind_some run
  cases run
  exact ⟨_,by rw [compute,memory,val]; rfl,.inl (h.put _ _ _)⟩

def checkMem (g : Context) (sc : Scope) :
    (i j : MemOp) → Action g sc (.mem i) (.mem j)
  | .oneLen .., .oneLen .. => some ⟨_,oneStep⟩
  | .lenBytes d stride r, .lenBytes d' stride' r' =>
    if h : stride = stride' ∧ sc.map.read r = some r' then
      some ⟨{sc with map := .bind d d' sc.map, fact := keep sc.fact d d'},
        by rw [h.1]; exact bytesStep h.2⟩ else none
  | .load r _ _ _ _ [d] none, .load r' _ _ _ _ [d'] none =>
    if h : sc.map.read r = some r' ∧ g.src.valTy r = g.dst.valTy r' ∧ r ≠ d then
      some ⟨_,remember h.1 h.2.1 h.2.2⟩ else none
  | .put r _ _ _ _ _ [d] none, .put r' _ _ _ _ _ [d'] none =>
    writes g sc _ _ r d r' d' (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  | .store r _ _ _ _ [d], .store r' _ _ _ _ [d'] =>
    writes g sc _ _ r d r' d' (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  | .staticPtr _ _ _ _ sid, .staticPtr _ _ _ _ sid' =>
    if h : sid = sid' then some ⟨_,by cases h; exact staticStep⟩ else none
  | .ptrSplit d j stride r n _, .ptrSplit d' j' stride' r' n' _ =>
    if h : stride = stride' ∧ sc.map.read r = some r' ∧ sc.map.read n = some n' then
      some ⟨{sc with map := .bind j j' (.bind d d' sc.map), fact := .none},by rw [h.1]; exact splitStep h.2.1 h.2.2⟩ else none
  | .freeCell r _ _, .freeCell r' _ _ =>
    if h : sc.map.read r = some r' then
      some ⟨_,freeStep (stack := false) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) h⟩
    else none
  | .popStack r .., .popStack r' .. =>
    if h : sc.map.read r = some r' then
      some ⟨_,freeStep (stack := true) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) h⟩
    else none
  | _,_ => none

def checkGhost (g : Context) (sc : Scope) :
    (i j : GhostOp) → Action g sc (.ghost i) (.ghost j)
  | .castMem _ d r .., .castMem _ d' r' .. | .uncastMem d r _, .uncastMem d' r' _ =>
    if h : sc.map.read r = some r' then
      some ⟨_,moveStep (d := d) (d' := d') (fun _ => rfl) (fun _ => rfl) h⟩
    else none
  | i,j =>
    if h : silent i = true ∧ silent j = true then some ⟨sc,ghostStep h.1 h.2⟩ else none

def checkAct (g : Context) (sc : Scope) : (i j : Instr) → Action g sc i j
  | .pure o rs _,.pure o' ds _ =>
    let t := pureCheck g sc.map o o' rs ds
    if h : t.ok then some ⟨_,pureStep (t.sound h)⟩ else none
  | .mem i,.mem j => checkMem g sc i j
  | .ghost i,.ghost j => checkGhost g sc i j
  | _,_ => none

def erased (g : Context) (sc : Scope) : (i : Instr) → Option {out : Scope //
    Erase g sc out i ∧ (∀ mm n x, compute g.p g.src mm n {} x i =
      compute g.p g.src zeroMmio 0 {} x i) ∧ ordinary i = true}
  | .mem (.load r _ _ _ _ [d] none) =>
    match h : sc.fact with
    | .loaded k j =>
      if eq : k = r ∧ r ≠ d then some ⟨_,reuse eq.2 (eq.1 ▸ h : sc.fact = .loaded r j),fun _ _ _ => rfl,rfl⟩
      else none
    | _ => none
  | .mem (.mkPack _ _ _ _ _ tag [d] none [arg] [] []) =>
    match h : sc.map.read arg with
    | some _j =>
      if ne : tag ≠ some d then
        some ⟨_,packStep (tag := tag) (d := d) h (fun _ e eq => ne (e.trans (congrArg some eq.symm))),fun _ _ _ => rfl,rfl⟩
      else none
    | _ => none
  | .mem (.openPack _ _ _ _ [d] none [_] [] []) =>
    match h : sc.fact with
    | .packed k j none arm =>
      if eq : k = d then
        some ⟨_,openStep (eq ▸ h : sc.fact = .packed d j none arm),fun _ _ _ => rfl,rfl⟩
      else none
    | _ => none
  | _ => none


def openInfo (g : Context) (sc : Scope) (k slot tag : Nat) (specs : List OpenPackArmSpec) :
    Option {v : Nat × Nat × Nat //
      ∃ pd spec, sc.fact = .packed slot v.2.1 (some tag) v.1 ∧ g.p.packs.lookup? k = some pd ∧
        pd.disc = .tag ∧ (UInt64.ofNat v.1).toNat = v.1 ∧ listGet specs v.1 = some spec ∧
        spec.valDsts = [v.2.2] ∧ spec.zeroWitDsts = []} :=
  match sc.fact, g.p.packs.lookup? k with
  | .packed s j (some t) arm, some pd =>
    match ix : listGet specs arm with
    | some spec =>
      match vs : spec.valDsts with
      | [d] =>
        if ok : s = slot ∧ t = tag ∧ pd.disc = .tag ∧ (UInt64.ofNat arm).toNat = arm ∧
            spec.zeroWitDsts = [] then
          some ⟨(arm,j,d),pd,spec,by rw [ok.1,ok.2.1],rfl,ok.2.2.1,ok.2.2.2.1,ix,vs,ok.2.2.2.2⟩
        else none
      | _ => none
    | none => none
  | _,_ => none

mutual
def certify (g : Context) (sc : Scope) : (e f : Expr) → Check (Corr g sc e f)
  | .ret rs _ _, .ret ds _ _ =>
    if h : rs.mapM sc.map.read = some ds then accept (returned h) else reject
  | .step (.mem (.pushStack n al _ _ _ _ len r d ..)) e,
    .step (.mem (.pushStack n' al' _ _ _ _ len' r' d' ..)) f =>
    if eq : n = n' ∧ al = al' then
      (certify g {sc with map := .bind d d' (.bind r r' (.bind len len' sc.map)), fact := .none} e f).implies
        (by rw [eq.1,eq.2]; exact pushStep)
    else reject
  | .step i e,f =>
    match erased g sc i with
    | some ⟨s,h⟩ => (certify g s e f).implies (erase h.1 h.2.1 h.2.2)
    | none =>
      match f with
      | .step j f =>
        if normal : ordinary i = true then
          match checkAct g sc i j with
          | some ⟨s,h⟩ => (certify g s e f).implies (step h normal)
          | none => reject
        else reject
      | _ => reject
  | .branch (.brHasFeat isa _) [yes,no], f =>
    if on : (isa,true) ∈ sc.feat then
      match f with
      | .step (.ghost (.dupImm ..)) body => (certify g sc yes body).implies (positive on)
      | _ => reject
    else if off : (isa,false) ∈ sc.feat then (certify g sc no f).implies (negative off)
    else
      match f with
      | .branch (.brHasFeat isa' _) [yes',no'] =>
        if eq : isa = isa' then
          ((certify g (sc.assume isa true) yes yes').both
            (certify g (sc.assume isa false) no no')).implies
              (by intro h; rw [← eq]; exact feature h.1 h.2)
        else reject
      | _ => reject
  | .branch (.brSwitch r 1) [yes,no],.branch (.brSwitch r' 1) [yes',no'] =>
    if h : sc.map.read r = some r' then
      ((certify g sc yes yes').both (certify g sc no no')).implies fun tail => switch h tail.1 tail.2
    else reject
  | .loop [] _ _ [] _ _ e, .loop [] _ _ [] _ _ f =>
    let n := match e with
      | .step (.mem (.load _ _ _ _ _ [d] _)) _ => d
      | _ => g.src.vs.size
    let h := emptyHeader sc n e f
    (certify (g.inside h) h.entry e f).implies (loopEntry n)
  | .loop [] _ _ [] _ _ body,
    .step (.mem (.load r' _ _ [] none [d'] none)) (.loop [] _ _ [] _ _ f) =>
    match eq : body with
    | .step (.mem (.load r _ _ [] none [d] none)) _ =>
      let s := preload sc r d'
      if ok : sc.map.read r = some r' ∧ g.src.valTy r = g.dst.valTy r' then
        let h := emptyHeader s d body f
        (certify (g.inside h) h.entry body f).implies (by
          intro tail
          subst body
          apply hoist ok.1 ok.2
          · exact firstReadEmpty
          exact loopEntry d tail)
      else reject
    | _ => reject
  | .loop [u] _ _ [(i,_)] _ _ body,
    .step (.mem (.load r' _ _ [] none [d'] none)) (.loop [u'] _ _ [(j,_)] _ _ f) =>
    match eq : body with
    | .step (.mem (.load r _ _ [] none [_] none)) _ =>
      let s := preload sc r d'
      if ok : sc.map.read r = some r' ∧ g.src.valTy r = g.dst.valTy r' ∧ r ≠ i ∧
          s.map.read u = some u' then
        let h := carried s i j body f
        (certify (g.inside h) h.entry body f).implies (by
          intro tail
          subst body
          apply hoist ok.1 ok.2.1
          · intro a x z hit run src safe
            exact firstRead (g := g) hit run ok.2.2.1 src safe
          exact singleLoop ok.2.2.2 tail)
      else reject
    | _ => reject
  | .loop [r] _ _ [(i,_)] _ _ e,.loop [r'] _ _ [(j,_)] _ _ f =>
    if reg : sc.map.read r = some r' then
      let h := carried sc i j e f
      (certify (g.inside h) h.entry e f).implies (singleLoop reg)
    else reject
  | .contLoop [] _ _,.contLoop [] _ _ =>
    match head : g.header with
    | none => reject
    | some h =>
      if ok : h.src.1 = [] ∧ h.dst.1 = [] ∧ covers sc.map h = true ∧ sc.fact = h.cache then
        accept (again head ok.1 ok.2.1 ok.2.2.1 ok.2.2.2)
      else reject
  | .contLoop [r] _ _,.contLoop [r'] _ _ =>
    match head : g.header with
    | none => reject
    | some h =>
      match ps : h.src.1,qs : h.dst.1 with
      | [i],[j] =>
        if ok : covers sc.map h = true ∧ keep sc.fact i j = h.cache ∧ sc.map.read r = some r' then
          accept (continueOne head ps qs ok.1 ok.2.1 ok.2.2)
        else reject
      | _,_ => reject
  | .branch (.brTakeBytes n k _ d t) [yes,no], .branch (.brTakeBytes n' k' _ d' t') [yes',no'] =>
    if eq : k = k' ∧ sc.map.read n = some n' then
      ((certify g {sc with map := .bind t t' (.bind d d' sc.map), fact := .none} yes yes').both
        (certify g sc no no')).implies (by intro h; rw [eq.1]; exact takeBytes eq.2 h.1 h.2)
    else reject
  | .branch (.brOpenPack k _ _ (some r) [d] none specs) es,f =>
    match openInfo g sc k d r specs with
    | none => reject
    | some ⟨(i,j,v),h⟩ =>
      (certArm g {sc with map := .alias v j sc.map, fact := .none} es i f).implies (by
        rintro ⟨_,ix,body⟩
        obtain ⟨_,_,a,b,c,u,w,vs,zs⟩ := h
        exact openBranch a b c u w vs zs ix body)
  | _,_ => reject

def certArm (g : Context) (sc : Scope) : (es : List Expr) → (i : Nat) → (f : Expr) →
    Check (∃ e, listGet es i = some e ∧ Corr g sc e f)
  | [],_,_ => reject
  | e::_,0,f => (certify g sc e f).implies fun h => ⟨_,rfl,h⟩
  | _::es,i+1,f => (certArm g sc es i f).implies fun h => h
end


/-! Generate a sparse candidate, then compact the three namespaces together.
The checker reads both dense programs and verifies the actual register
equations, including the result of compaction. -/

def roLoadCSE (ft : RawFuncTypes) (r c : Nat) : Bool :=
  match ft.valTy r, ft.capTy c with
  | some (.ptr (.bits ..) (.pool p false) ..), some (.poolCap q _ (.ro _)) => decide (p = q)
  | _,_ => false

def cellForward (ft : RawFuncTypes) (r c : Nat) : Bool :=
  exactCell ft r && match ft.valTy r,ft.capTy c with
  | some (.ptr t (.cell k) l h), some cap => decide (cap = .mem t k l h Verify.full)
  | _,_ => false

def packSROA (p : Prog) (k arm : Nat) : Bool := Option.isSome do
  let pd ← p.packs.lookup? k
  guard (pd.isCopy && pd.slotCount == 1 && (decide (pd.disc = .unit) || decide (pd.disc = .tag)))
  let [.bits _] := (← listGet pd.arms arm).valTypes | none

structure Draft where
  aliases : List (Nat × Nat) := []
  caps : List (Nat × Nat) := []
  features : List (IsaFeat × Option CapVar) := []
  read : Option (Nat × Nat) := none
  cell : Option (Nat × Nat × Nat) := none
  pack : Option (Nat × Nat × Nat × Option Nat × Nat × Nat) := none

def Draft.val (s : Draft) (i : Nat) := (s.aliases.lookup i).getD i
def Draft.cap (s : Draft) (i : Nat) := (s.caps.lookup i).getD i

def Draft.clear (s : Draft) := {s with read := none, cell := none, pack := none}

def Draft.link (s : Draft) (i j : Nat) := {s with aliases := (i,j)::s.aliases}

/-- Only branch binders introduce evidence. A successful nested test
consumes the outer name, so assign a fresh name to its residual copy. -/
def featFold (s : Draft) (isa : IsaFeat) := s.features.lookup isa

def Draft.reuse (s : Draft) (r c : Nat) : Option Nat :=
  match s.cell,s.read with
  | some (i,k,v),_ => if i == r && k == c then some v else none
  | _,some (i,v) => if i == r then some v else none
  | _,_ => none

def draftStep (p : Prog) (ft : RawFuncTypes) (s : Draft) (i : Instr) : Option Instr × Draft :=
  match i with
  | .pure o args d =>
    let op := match o with
      | .simd k cs => PureOp.simd k (cs.map s.cap)
      | _ => o
    (some (.pure op (args.map s.val) d),s)
  | .ghost (.dropImm c) =>
    (some (.ghost (.dropImm (s.cap c))),{s with cell := none})
  | .ghost (.dupImm c a b) =>
    (some (.ghost (.dupImm (s.cap c) a b)),{s with cell := none})
  | .ghost o => (some i,if silent o then {s with cell := none} else s.clear)
  | .mem (.load r o c ts feat [d] none) =>
    match s.reuse r c with
    | some v => (none,s.link d v)
    | none =>
      let rd := if roLoadCSE ft r c then some (r,d) else none
      (some (.mem (.load r o c ts (feat.map s.cap) [d] none)),{s.clear with read := rd})
  | .mem (.put r o c k ts feat [v] none) =>
    let value := s.val v
    let wr := if cellForward ft r k then some (r,k,value) else none
    (some (.mem (.put r o c k ts (feat.map s.cap) [value] none)),{s.clear with cell := wr})
  | .mem (.store r o c ts feat [v]) =>
    let value := s.val v
    let wr := if cellForward ft r c then some (r,c,value) else none
    (some (.mem (.store r o c ts (feat.map s.cap) [value])),{s.clear with cell := wr})
  | .mem (.mkPack k _ arm pv _ tag [d] none [v] [] []) =>
    if packSROA p k arm then
      (none,{s.clear with pack := some (k,pv,d,tag,arm,s.val v)})
    else (some i,s.clear)
  | .mem (.openPack k _ pv _ [d] none [out] [] []) =>
    match s.pack with
    | some (k',pv',d',none,0,v) =>
      if k == k' && pv == pv' && d == d' then (none,s.clear.link out v) else (some i,s.clear)
    | _ => (some i,s.clear)
  | _ => (some i,s.clear)

mutual
def draft (p : Prog) (ft : RawFuncTypes) (base : Nat) (s : Draft) : Expr → Expr
  | .step i e =>
    let (o,s') := draftStep p ft s i
    let rest := draft p ft base s' e
    match o with
    | none => rest
    | some j => .step j rest
  | .ret vs cs w => .ret (vs.map s.val) (cs.map s.cap) w
  | .branch (.brHasFeat isa c) [yes,no] =>
    match featFold s isa with
    | some (some outer) =>
      let fresh := base+c
      .step (.ghost (.dupImm (s.cap outer) fresh c))
        (draft p ft base {s with caps := (outer,fresh)::s.caps} yes)
    | some none => draft p ft base s no
    | none =>
      .branch (.brHasFeat isa c)
        [draft p ft base {s with features := (isa,some c)::s.features} yes,
         draft p ft base {s with features := (isa,none)::s.features} no]
  | .branch (.brOpenPack k ps pv tag [d] none specs) es =>
    let original := Expr.branch (.brOpenPack k ps pv tag [d] none specs) es
    match s.pack with
    | some (k',pv',d',tag',i,v) =>
      if k == k' && pv == pv' && d == d' && tag == tag' then
        match listGet specs i with
        | some ⟨_,[out],[],[]⟩ =>
          (listGet (draftArms p ft base (s.clear.link out v) es) i).getD original
        | _ => original
      else original
    | _ => original
  | .branch (.brSwitch r n) es => .branch (.brSwitch (s.val r) n) (draftArms p ft base s es)
  | .contLoop vs cs w => .contLoop (vs.map s.val) (cs.map s.cap) w
  | .branch cond es => .branch cond (draftArms p ft base s.clear es)
  | .loop vs cs w ds ts q body =>
    let inputs := cs.map s.cap
    let scope := {s with cell := none,pack := none,features := []}
    let moved := match body with
      | .step (.mem (.load r one c [] none [d] none)) _ =>
        if decide (ds.length ≤ 1) && roLoadCSE ft r c && (s.reuse r c).isNone then
          (((ts.map Prod.fst).zip inputs).lookup c).map fun outer => (r,one,outer,d)
        else none
      | _ => none
    match moved with
    | some (r,one,outer,d) =>
      .step (.mem (.load r one outer [] none [d] none))
        (.loop (vs.map s.val) inputs w ds ts q (draft p ft base {scope with read := some (r,d)} body))
    | none => .loop (vs.map s.val) inputs w ds ts q (draft p ft base scope body)
  | e => e
def draftArms (p : Prog) (ft : RawFuncTypes) (base : Nat) (s : Draft) : List Expr → List Expr
  | [] => []
  | e::es => draft p ft base s e :: draftArms p ft base s es
end


variable {p q : Prog} {fn fn' : Func} {ts us : ProgTypes}

private theorem initHeap (width : p.wordWidth = q.wordWidth) (st : p.statics = q.statics) (code start) :
    RawHeap.initStaticHeap p code start = RawHeap.initStaticHeap q code start := by
  unfold RawHeap.initStaticHeap RawHeap.staticsOk
  rw [st,width]

private theorem initCaps (p : Prog) (args code start caps) :
    initConcState p args code start caps =
      (initConcState p args code start).map (fun s => {s with caps}) := by
  unfold initConcState
  cases guard (0 < start) (f := Option) <;> try rfl
  cases p.lookupFunc? p.main <;> try rfl
  rename_i fn
  cases ViewHeap.initStatic p code start <;> try rfl
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases Conc.startThread 0 fn args <;> rfl

private theorem withCaps {x} (h : SoloState p s ∧ RawEquiv s x) (caps : IsaFeat → Bool) :
    SoloState p {s with caps} ∧ RawEquiv {s with caps} {x with caps} := by
  obtain ⟨⟨prog,t,get,live,ok⟩,proj⟩ := h
  refine ⟨⟨prog,t,get,{live with},ok⟩,?_⟩
  unfold RawEquiv projectRawState at proj ⊢
  dsimp only
  rw [get] at proj ⊢
  cases proj
  rfl

private theorem rawStart (src : Solo.Program p) (dst : Solo.Program q)
    (width : p.wordWidth = q.wordWidth)
    (st : p.statics = q.statics) (main : p.lookupFunc? p.main = some fn)
    (main' : q.lookupFunc? q.main = some fn') (id : fn.id = fn'.id)
    (params : fn.paramVals = fn'.paramVals) {args code start caps}
    (init : initConcState p args code start caps = some s) :
    ∃ t x, initConcState q args code start caps = some t ∧
      (SoloState p s ∧ RawEquiv s (pc x fn.body)) ∧ (SoloState q t ∧ RawEquiv t (pc x fn'.body)) ∧
      x.funcId = fn.id ∧ x.status = .running ∧ x.callStack = [] ∧ x.loopTarget = none := by
  rw [initCaps] at init
  cases initial : initConcState p args code start <;> rw [initial] at init <;> cases init
  have pair := Solo.init src args code start
  rw [initial] at pair
  cases run : initRawState p args code start <;> rw [run] at pair <;> cases pair
  case ok h =>
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,hit,run⟩ := option_bind_some run
    cases hit.symm.trans main
    obtain ⟨heap,mem,run⟩ := option_bind_some run
    obtain ⟨regs,vals,run⟩ := option_bind_some run
    cases run
    let x : RawState := {heap,funcId := fn.id,expr := fn.body,regs,nextAddr := highWater heap start}
    have hr : initRawState q args code start = some (pc x fn'.body) := by
      rw [initRawState,gd,Option.bind_eq_bind,Option.bind_some,main',Option.bind_eq_bind,
        Option.bind_some,← initHeap width st,mem,Option.bind_eq_bind,Option.bind_some,
        ← params,vals,← id]; rfl
    have sim := Solo.init dst args code start
    rw [hr] at sim
    cases eq : initConcState q args code start <;> rw [eq] at sim <;> cases sim
    case ok post =>
      rw [initCaps,eq]
      exact ⟨_,{x with caps},rfl,withCaps h caps,withCaps post caps,rfl,rfl,rfl,rfl⟩

theorem certSchedules (src : Solo.Program p) (dst : Solo.Program q)
    (width : p.wordWidth = q.wordWidth)
    (schema : p.schema = q.schema) (packs : p.packs = q.packs) (st : p.statics = q.statics)
    (main : p.lookupFunc? p.main = some fn) (main' : q.lookupFunc? q.main = some fn')
    (id : fn.id = fn'.id) (params : fn.paramVals = fn'.paramVals)
    (col : collectProgTypes p = some ts) (col' : collectProgTypes q = some us)
    {ft ft'} (get : ts.get fn.id = some ft) (get' : us.get fn.id = some ft')
    (corr : Corr ⟨p,ft.toRaw,ft'.toRaw,fn.id,none⟩ {} fn.body fn'.body)
    {args code start caps t mm ext limit ds}
    (init : initConcState p args code start caps = some s)
    (init' : initConcState q args code start caps = some t)
    (safe : (Execution.mk p ts mm ext limit).Safe s)
    (sched : AdmissibleSchedule q us mm ext limit t ds) :
    ∃ cs, Replay ⟨p,ts,mm,ext,limit⟩ s cs ∧
      (runSteps q us mm ext limit t ds).outcome = (runSteps p ts mm ext limit s cs).outcome := by
  obtain ⟨_,x,hit,first,last,func,run,root,loop⟩ := rawStart src dst width st main main' id params init
  cases hit.symm.trans init'
  obtain ⟨rt,r⟩ := (collectRawProgTypes_iff p).mp ⟨_,col⟩
  obtain ⟨rt',r'⟩ := (collectRawProgTypes_iff q).mp ⟨_,col'⟩
  let a : Machine := ⟨⟨p,ts,mm,ext,limit⟩,rt,collectRawProgTypes_agree col r,0⟩
  let b : Machine := ⟨⟨q,us,mm,ext,limit⟩,rt',collectRawProgTypes_agree col' r',ds.length⟩
  have active : Active ⟨p,ft.toRaw,ft'.toRaw,fn.id,none⟩ x := ⟨func,run,root,loop⟩
  refine corr (a := a) (b := b) (x := x) (y := x) ⟨rfl,width,schema,packs,st,?_,?_,rfl,rfl,fun _ e => nomatch e⟩
    ⟨active,⟨func,run,root,loop⟩,File.same x,(fun _ _ h => nomatch h),True.intro⟩ first last safe ds sched (Nat.le_refl _)
  · exact (a.agree fn.id).trans (by change (ts.get fn.id).map _ = _; rw [get]; rfl)
  · exact (b.agree fn.id).trans (by change (us.get fn.id).map _ = _; rw [get']; rfl)

private theorem certSound (src : Solo.Program p) (dst : Solo.Program q)
    (width : p.wordWidth = q.wordWidth)
    (schema : p.schema = q.schema) (packs : p.packs = q.packs) (st : p.statics = q.statics)
    (main : p.lookupFunc? p.main = some fn) (main' : q.lookupFunc? q.main = some fn')
    (id : fn.id = fn'.id) (params : fn.paramVals = fn'.paramVals)
    (col : collectProgTypes p = some ts) (col' : collectProgTypes q = some us)
    {ft ft'} (get : ts.get fn.id = some ft) (get' : us.get fn.id = some ft')
    (corr : Corr ⟨p,ft.toRaw,ft'.toRaw,fn.id,none⟩ {} fn.body fn'.body) : ProgRefines p q := by
  constructor
  · intro args code start caps s init
    obtain ⟨_,_,hit,_⟩ := rawStart src dst width st main main' id params init
    exact ⟨_,_,col',hit⟩
  intro args code start caps s t ts' us' mm ext limit hx hy init init' safe
  cases col.symm.trans hx
  cases col'.symm.trans hy
  intro ds sched
  obtain ⟨_,steps,eq⟩ := certSchedules src dst width schema packs st main main' id params col col' get get'
    corr init init' safe sched
  exact ⟨_,steps.legal,eq⟩

structure Certified (p : Prog) where
  out : Prog
  verified : verifyProg out = .ok ()
  refines : ProgRefines p out

def propose (p : Prog) : Option (Certified p) :=
  if solo : p.usesThreads = false ∧ p.usesAtomics = false then
    match main : p.lookupFunc? p.main, col : collectProgTypes p with
    | some fn, some ts =>
      match get : ts.get fn.id with
      | none => none
      | some ft =>
        let body := draft p ft.toRaw fn.numCaps {} fn.body
        if body = fn.body then none else
        let edit := renumberFunc {fn with body}
        let q := {p with funcs := p.funcs.map fun f => if f.id == fn.id then edit else f}
        match valid : verifyProg q with
        | .error _ => none
        | .ok () =>
          match main' : q.lookupFunc? q.main, col' : collectProgTypes q with
          | some fn',some us =>
            match get' : us.get fn.id with
            | none => none
            | some ft' =>
              if same : (q.usesThreads = false ∧ q.usesAtomics = false) ∧ fn.id = fn'.id ∧
                  fn.paramVals = fn'.paramVals then
                let check := certify ⟨p,ft.toRaw,ft'.toRaw,fn.id,none⟩ {} fn.body fn'.body
                if ok : check.ok then
                  some ⟨q,valid,certSound solo same.1 rfl rfl rfl rfl main main' same.2.1 same.2.2
                    col col' get get' (check.sound ok)⟩
                else none
              else none
          | _,_ => none
    | _,_ => none
  else none

end MemOpt

def memOptProg (p : Prog) : Prog :=
  match MemOpt.propose p with
  | none => p
  | some cert => cert.out

theorem memOptProg_verify {p : Prog} (h : verifyProg p = .ok ()) :
    verifyProg (memOptProg p) = .ok () := by
  unfold memOptProg
  split
  · exact h
  rename_i cert _
  exact cert.verified

theorem memOptProg_refines {p : Prog} (h : verifyProg p = .ok ()) :
    ProgRefines p (memOptProg p) := by
  unfold memOptProg
  split
  · exact ProgRefines.refl h
  rename_i cert _
  exact cert.refines

end LambekSpec.Passes

