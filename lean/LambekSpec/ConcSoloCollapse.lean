import LambekSpec.ConcStateWf
import LambekSpec.RawMachine

/-! Solo execution and erasure of the concurrent heap.

The two machines install the successor expression at different points in an
instruction. `Solo.project` therefore takes a program counter. `Finished`
compares an intermediate result at the old counter and `Next` compares the
committed ones. `Both` propagates failure in either direction.

All results for runs use the rejecting external oracle on both sides. A
general external call could replace the heap and invalidate its history. -/
namespace LambekSpec

def FuncTypes.toRaw (t : FuncTypes) : RawFuncTypes := ⟨t.vs,t.cs⟩

theorem FuncTypes.toRaw_valTy (t : FuncTypes) (r) : t.toRaw.valTy r = t.valTy r := rfl
theorem FuncTypes.toRaw_capTy (t : FuncTypes) (c) : t.toRaw.capTy c = t.capTy c := rfl

def TypesAgree (c : ProgTypes) (r : RawProgTypes) := ∀ k, r.get k = (c.get k).map FuncTypes.toRaw

namespace Solo
open Verify

/-- Synchronized failure or related successes. -/
inductive Both {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop where
  | fail : Both R none none
  | ok {x y} : R x y → Both R (some x) (some y)

variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

private theorem through {o : Option γ} {f : γ → Option α} {g : γ → Option β}
    (h : ∀ a, Both R (f a) (g a)) : Both R (o >>= f) (o >>= g) := by
  cases o with
  | none => exact .fail
  | some a => exact h a

private theorem Both.thenDo {x : Option γ} {y : Option δ} (b : Both S x y)
    {f : γ → Option α} {g : δ → Option β}
    (h : ∀ a b, S a b → Both R (f a) (g b)) : Both R (x >>= f) (y >>= g) := by
  cases b with
  | fail => exact .fail
  | ok r => exact h _ _ r

local macro "readBoth" : tactic => `(tactic| (apply through; intro))

/-! Type collection follows the same nested expression and arm recursion. -/
private theorem slots (src : Array (Option α)) (dst : Array α) (n) :
    FuncTypes.appendSlots src dst n = RawFuncTypes.appendSlots src dst n := by
  induction n generalizing dst with
  | zero => rfl
  | succ n ih => exact ih _

private theorem record (t : FuncTypes) (x : Ctx) :
    RawFuncTypes.record t.toRaw x = (FuncTypes.record t x).toRaw :=
  by
    change RawFuncTypes.mk (RawFuncTypes.appendSlots x.vs t.vs _)
      (RawFuncTypes.appendSlots x.cs t.cs _) = _
    rw [← slots, ← slots]; rfl

private theorem arms (t : FuncTypes) (xs : List Arm) :
    xs.foldl RawFuncTypes.recordArm t.toRaw =
      (xs.foldl FuncTypes.recordArm t).toRaw := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    have eq : RawFuncTypes.recordArm t.toRaw a =
        (FuncTypes.recordArm t a).toRaw := by
      unfold FuncTypes.toRaw
      cases a with | mk _ _ _ _ b _ => cases b <;> rfl
    rw [List.foldl_cons, List.foldl_cons, eq, ih]

private def Replay (x : FuncTypes × Ctx) (y : RawFuncTypes × Ctx) :=
  y = (x.1.toRaw,x.2)

private abbrev collect := FuncTypes.collect
private abbrev collectR := RawFuncTypes.collect
private abbrev branchC := FuncTypes.collectArms
private abbrev branchR := RawFuncTypes.collectArms

private theorem replay (env : Env) (e : Expr) : ∀ (t : FuncTypes) x,
    Both Replay (collect env t x e) (collectR env t.toRaw x e) := by
  induction e using Expr.rec (motive_2 := fun es => ∀ ss (t : FuncTypes) x,
      Both Replay (branchC env t x es ss) (branchR env t.toRaw x es ss)) with
  | step _ _ ih | call _ _ _ _ _ _ _ _ ih =>
    intro t x; readBoth; rw [record]; exact ih _ _
  | threadJoin _ _ _ _ _ _ ih =>
    intro t x; apply through; rintro ⟨c,y⟩; cases c <;> try exact .fail
    iterate 3 readBoth
    rw [record]; exact ih _ _
  | loop _ _ _ _ _ _ _ ih =>
    intro t x; readBoth; readBoth; rw [record]; exact ih _ _
  | jp _ _ _ _ _ _ body cont =>
    intro t x; readBoth; rw [record]
    apply (body _ _).thenDo
    rintro ⟨u,y⟩ _ rfl
    exact cont _ _
  | branch _ _ ih =>
    intro t x; readBoth; readBoth
    rw [record,record,arms]; exact ih _ _ _
  | nil ss t x =>
    cases ss
    · exact .ok rfl
    · exact .fail
  | cons _ _ ih rest ss t x =>
    cases ss with
    | nil => exact .fail
    | cons a tail =>
      readBoth
      apply (ih _ _).thenDo
      rintro ⟨u,y⟩ _ rfl
      exact rest _ _ _
  | _ => intro t x; exact .ok (congrArg (·,x) (record t x))

private theorem build (env : Env) (f : Func) :
    Both (fun t u => u = t.toRaw) (FuncTypes.build env f) (RawFuncTypes.build env f) := by
  iterate 3 readBoth
  apply (replay env f.body {} _).thenDo
  rintro ⟨t,x⟩ _ rfl
  readBoth
  exact .ok rfl

private theorem program (env : Env) (fs : List Func) {c r} (h : TypesAgree c r) :
    Both TypesAgree
      (fs.foldlM (fun t f => do return t.put f.id (← FuncTypes.build env f)) c)
      (fs.foldlM (fun t f => do return t.put f.id (← RawFuncTypes.build env f)) r) := by
  induction fs generalizing c r with
  | nil => exact .ok h
  | cons f fs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    have b := build env f
    generalize FuncTypes.build env f = u at b ⊢
    generalize RawFuncTypes.build env f = v at b ⊢
    cases b with
    | fail => exact .fail
    | ok eq =>
      subst eq
      apply ih
      intro k
      by_cases e : k = f.id
      · subst k; rw [Table.get_put_same, Table.get_put_same]; rfl
      rw [Table.get_put_ne _ _ e, Table.get_put_ne _ _ e, h]

theorem collect_types (p : Prog) : Both TypesAgree (collectProgTypes p) (RawProgTypes.build p) := by
  readBoth
  apply program
  intro k
  unfold Table.get
  cases (k+1).log2 <;> rfl

end Solo

theorem collectRawProgTypes_iff (p : Prog) :
    (∃ c, collectProgTypes p = some c) ↔ (∃ r, RawProgTypes.build p = some r) := by
  have b := Solo.collect_types p
  generalize collectProgTypes p = x at b ⊢
  generalize RawProgTypes.build p = y at b ⊢
  cases b with
  | fail => exact ⟨(fun ⟨_,e⟩ => nomatch e), (fun ⟨_,e⟩ => nomatch e)⟩
  | ok _ => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩

theorem collectRawProgTypes_agree {p c r} (hc : collectProgTypes p = some c)
    (hr : RawProgTypes.build p = some r) : TypesAgree c r := by
  have b := Solo.collect_types p
  rw [hc,hr] at b
  cases b with | ok eq => exact eq

def SchedChoice.toRaw (c : SchedChoice) : RawChoice := ⟨c.allocSuccess,c.allocAddr⟩
def RawChoice.toSolo (c : RawChoice) : SchedChoice :=
  {allocSuccess := c.allocSuccess, allocAddr := c.allocAddr}

def ConcStatus.toRaw : ConcStatus → RawStatus
  | .running => .running
  | .halted vs => .halted vs
  | .exited n => .exited n
  | .trapped => .trapped
  | .stuck => .stuck

def ConcFrame.toRaw (f : ConcFrame) : RawFrame :=
  ⟨f.funcId,f.regs,f.joins,f.joinLoops,f.loopTarget,f.hwStack,f.outVals,f.next⟩

namespace Solo

def project (s : ConcState) (t : ThreadState) (pc : Expr) : RawState :=
  ⟨s.heap.raw,t.funcId,pc,t.regs,t.joins,t.joinLoops,t.loopTarget,t.hwStack,
   t.callStack.map ConcFrame.toRaw,t.stackUsed,s.nextAddr,s.heap.ioLog.map Prod.snd,
   s.heap.mmioLog.map Prod.snd,s.status.toRaw,s.caps⟩

def Program (p : Prog) := p.usesThreads = false ∧ p.usesAtomics = false

def Safe (e : Expr) :=
  Prog.uses Prog.Feature.threads e = false ∧
  Prog.uses Prog.Feature.atomics e = false

private theorem notAny {α : Type} {q : α → Bool} {xs : List α} (e : xs.any q = false)
    (a) (m : a ∈ xs) : q a = false := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at e
    rcases List.mem_cons.mp m with rfl|m
    · exact e.1
    · exact ih e.2 m

private theorem Program.body {p : Prog} (h : Program p) {k f} (get : p.lookupFunc? k = some f) :
    Safe f.body :=
  let m := List.mem_of_find?_eq_some get
  ⟨notAny h.1 f m,notAny h.2 f m⟩

def LoopSafe (o : Option JoinTarget) := ∀ j, o = some j → Safe j.2

structure Control (joins : SortedMap JoinId JoinTarget)
    (loops : SortedMap JoinId (Option JoinTarget)) (loop : Option JoinTarget) : Prop where
  jump : ∀ k j, joins.find? k = some j → Safe j.2
  saved : ∀ k, LoopSafe ((loops.find? k).getD none)
  current : LoopSafe loop

def Saved (v : View) (f : ConcFrame) :=
  f.savedAcq.le v ∧ Safe f.next ∧ Control f.joins f.joinLoops f.loopTarget

/-- The saved acquisition bounds survive calls and ordinary writes.
Control safety includes suspended expressions, since a jump or return
can resume execution outside the current subtree. -/
structure Live (p : Prog) (s : ConcState) (t : ThreadState) : Prop where
  tid : t.tid = 0
  next : s.nextTid = 1
  single : ∀ k, k ≠ 0 → s.threads.find? k = none
  ready : s.status = .running → t.completed = none ∧ t.joined = false
  consistent : s.heap.Consistent p.wordWidth
  phases : s.heap.phases.active = .empty
  ordinary : ∀ m ∈ s.heap.msgs, m.isAtomic = false
  caught : s.heap.maxView.le t.curView
  current : t.curView.le s.heap.maxView
  acq : t.acqView.le s.heap.maxView
  slices : ∀ k, ((s.heap.sliceInit.find? k).getD .empty).le s.heap.maxView
  origins : ∀ k, s.heap.fieldOrigins.find? k = none
  control : Control t.joins t.joinLoops t.loopTarget
  frames : ∀ f ∈ t.callStack, Saved s.heap.maxView f

variable {p : Prog} {s : ConcState} {t : ThreadState}

theorem Live.read (h : Live p s t) (r l off n) :
    s.heap.readBytesAtView (t.effView r) l off n = s.heap.raw.readBytes l off n :=
  ViewHeap.readBytesAtView_of_caughtUp h.consistent fun i _ _ =>
    View.trans h.caught (View.left _ (t.deps.get r)) (l,i)

private theorem Live.reg (h : Live p s t) (regs deps) :
    Live p s {t with regs, deps} := {h with}

end Solo

def projectRawState (s : ConcState) : Option RawState :=
  (s.threads.find? 0).map fun t => Solo.project s t t.expr

def RawEquiv (s : ConcState) (r : RawState) := projectRawState s = some r

structure SoloState (p : Prog) (s : ConcState) : Prop where
  program : Solo.Program p
  thread : ∃ t, s.threads.find? 0 = some t ∧ Solo.Live p s t ∧ Solo.Safe t.expr

theorem SoloState.read {p s} (h : SoloState p s) {t} (get : s.threads.find? 0 = some t)
    (r l off n) : s.heap.readBytesAtView (t.effView r) l off n = s.heap.raw.readBytes l off n := by
  obtain ⟨_,h',live,_⟩ := h.thread
  rw [get] at h'; cases h'; exact live.read r l off n

theorem SoloState.unique_tid {p s c} (h : SoloState p s) (a : AdmissibleChoice p s c) :
    c.tid = 0 := by
  obtain ⟨_,_,live,_⟩ := h.thread
  obtain ⟨_,_,get,_⟩ := a
  exact Decidable.byContradiction fun ne => by rw [live.single _ ne] at get; cases get

namespace Solo
open RawMachine
variable {s : ConcState} {t : ThreadState} {p : Prog}

/-! Simultaneous register transfers read their sources before any writes. -/
private theorem succEq (n m : Nat) : (n+1 == m+1) = (n == m) := by
  change Nat.beq (n+1) (m+1) = Nat.beq n m
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, Nat.succ.injEq]

private def Update (t u : ThreadState) (regs : RegEnv) :=
  ∃ deps : RegDep t.acqView, u = {t with regs,deps}

private theorem bindings (t : ThreadState) (ds vs) :
    Both (Update t) (t.bindVals ds vs) (bindVals t.regs ds vs) := by
  induction ds generalizing t vs with
  | nil => cases vs <;> first | exact .fail | exact .ok ⟨_,rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => exact .fail
    | cons v vs =>
      have eq : t.bindVals (d::ds) (v::vs) = (t.set d v).bindVals ds vs := by
        unfold ThreadState.bindVals
        rw [List.length_cons,List.length_cons,succEq]
        rfl
      rw [eq, bindVals]
      have b := ih (t.set d v) vs
      generalize (t.set d v).bindVals ds vs = x at b ⊢
      change Both _ x (bindVals (t.set d v).regs ds vs)
      generalize bindVals (t.set d v).regs ds vs = y at b ⊢
      cases b with
      | fail => exact .fail
      | ok eq => obtain ⟨_,rfl⟩ := eq; exact .ok ⟨_,rfl⟩

private def copyRegs (src dst : RegEnv) (ds rs : List VReg) : Option RegEnv := do
  guard (ds.length == rs.length)
  (ds.zip rs).foldlM (fun env (d,r) => do return env.insert d (← src.find? r)) dst

private theorem copies (src dst : RegEnv) (ds rs) :
    copyRegs src dst ds rs = (rs.mapM src.find? >>= bindVals dst ds) := by
  induction ds generalizing dst rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [Verify.mapM_cons]
      cases src.find? r with
      | none => rfl
      | some v => cases rs.mapM src.find? <;> rfl
  | cons d ds ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [Verify.mapM_cons]
      unfold copyRegs
      rw [List.length_cons,List.length_cons,succEq]
      cases a : ds.length == rs.length with
      | false =>
        cases eq : src.find? r with
        | none => rfl
        | some v =>
          have rec' := ih (dst.insert d v) rs
          unfold copyRegs at rec'
          rw [a] at rec'
          cases b : rs.mapM src.find? <;> rw [b] at rec' <;> exact rec'
      | true =>
        dsimp only [guard, ite_eq_left rfl, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
        rw [List.zip_cons_cons, List.foldlM_cons]
        cases eq : src.find? r with
        | none => rfl
        | some v =>
          have rec' := ih (dst.insert d v) rs
          unfold copyRegs at rec'
          rw [a] at rec'
          cases b : rs.mapM src.find? <;> rw [b] at rec' <;> exact rec'

private theorem moves (t : ThreadState) (ds rs) :
    Both (Update t) (t.moves ds rs) (rs.mapM t.regs.find? >>= bindVals t.regs ds) := by
  rw [← copies]
  unfold ThreadState.moves copyRegs
  apply through; intro
  dsimp only
  generalize (List.foldlM _ t.regs (ds.zip rs) : Option RegEnv) = x
  cases x with
  | none => exact .fail
  | some _ => exact .ok ⟨_,rfl⟩

private theorem moveOne (t : ThreadState) (d r) :
    Both (Update t) (t.moves [d] [r]) ((t.regs.find? r).map (t.regs.insert d)) := by
  have b := moves t [d] [r]
  rw [Verify.mapM_cons] at b
  cases e : t.regs.find? r <;> rw [e] at b <;> exact b

private theorem putMany (t : ThreadState) (ds : List VReg) (v : RawVal) :
    Both (Update t) (some (ds.foldl (fun u d => u.set d v) t))
      (bindVals t.regs ds (List.replicate ds.length v)) := by
  induction ds generalizing t with
  | nil => exact .ok ⟨_,rfl⟩
  | cons d ds ih =>
    rw [List.foldl_cons, List.length_cons,List.replicate_succ,bindVals]
    have b := ih (t.set d v)
    change Both _ _ (bindVals (t.set d v).regs _ _)
    generalize bindVals (t.set d v).regs ds (List.replicate ds.length v) = y at b ⊢
    cases b with
    | ok eq => obtain ⟨deps,eq⟩ := eq; exact .ok ⟨_,eq⟩

private theorem wrongLength (env : RegEnv) (ds vs) (ne : ds.length ≠ vs.length) :
    bindVals env ds vs = none := by
  induction ds generalizing vs env with
  | nil => cases vs <;> first | rfl | exact False.elim (ne rfl)
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih _ _ (fun e => ne (congrArg Nat.succ e))

private theorem bindAppend (env : RegEnv) (ds vs zs) (v : RawVal) :
    bindVals env (ds ++ zs) (vs ++ List.replicate zs.length v) =
      (bindVals env ds vs >>= fun regs => bindVals regs zs (List.replicate zs.length v)) := by
  by_cases len : ds.length = vs.length
  · induction ds generalizing env vs with
    | nil => cases vs <;> first | rfl | cases len
    | cons d ds ih =>
      cases vs with
      | nil => cases len
      | cons a vs => exact ih _ _ (Nat.succ.inj len)
  rw [wrongLength _ ds vs len, wrongLength]
  · rfl
  · rw [List.length_append,List.length_append,List.length_replicate]
    exact fun e => len (Nat.add_right_cancel e)

local macro "readBoth" : tactic => `(tactic| (apply through; intro))

private theorem padded (t : ThreadState) (rs ds zs : List VReg) (v : RawVal) :
    Both (Update t) (do
      let u ← t.moves ds rs
      return zs.foldl (fun a z => a.set z v) u)
      (do let vs ← rs.mapM t.regs.find?
          bindVals t.regs (ds ++ zs) (vs ++ List.replicate zs.length v)) := by
  have b := moves t ds rs
  cases eq : rs.mapM t.regs.find? with
  | none =>
    rw [eq] at b
    generalize t.moves ds rs = x at b ⊢
    cases b; exact .fail
  | some vs =>
    rw [eq] at b
    change Both _ _ (bindVals _ _ _)
    rw [bindAppend]
    change Both _ _ (bindVals t.regs ds vs) at b
    apply b.thenDo
    rintro u regs ⟨deps,rfl⟩
    have r := putMany ({t with regs,deps}) zs v
    change Both _ _ (bindVals regs _ _) at r
    generalize bindVals regs zs (List.replicate zs.length v) = y at r ⊢
    cases r with
    | ok eq => obtain ⟨_,eq⟩ := eq; exact .ok ⟨_,eq⟩

private theorem unpacked (t : ThreadState) (rs ds zs) :
    Both (Update t) (t.unpack rs ds zs)
      (do let vs ← (rs.take ds.length).mapM t.regs.find?
          bindVals t.regs (ds ++ zs) (vs ++ List.replicate zs.length .zeroSlot)) :=
  padded t _ _ _ _
private theorem sameBind {o : Option α} {f g : α → Option β}
    (h : ∀ a, o = some a → f a = g a) : o.bind f = o.bind g := by
  cases o with
  | none => rfl
  | some _ => exact h _ rfl

private theorem filterNil {p : α → Bool} {xs : List α} (h : ∀ x ∈ xs, p x ≠ true) :
    xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,ite_eq_right (h x (.head _))]
    exact ih fun a m => h a (.tail _ m)

private theorem allMem {p : α → Bool} {xs : List α} (h : xs.all p = true)
    (x) (m : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    · exact ih h.2 m

variable {ww : WordWidth}

/-- Uniqueness of the live block containing an address equates the singleton
filter in Conc with the first match in Raw. -/

private theorem resolve (h : RawHeap) (wf : h.wellFormed ww = true) (w : UInt64) :
    Conc.resolvePtr h w = resolvePtr h w := by
  let hit := fun b : AllocBlock => b.alive && b.baseAddr ≤ w.toNat && w.toNat < b.baseAddr + b.size
  let test := containsAddr w.toNat
  have same (b) : hit b = true ↔ test b = true := by
    change (_ && _ && _) = true ↔ (b.alive && decide (_ ∧ _)) = true
    constructor
    · intro e
      rw [Bool.and_eq_true,Bool.and_eq_true] at e
      exact (Bool.and_eq_true _ _).mpr ⟨e.1.1, decide_eq_true
        ⟨of_decide_eq_true e.1.2, of_decide_eq_true e.2⟩⟩
    · intro e
      rw [Bool.and_eq_true] at e
      have pair := of_decide_eq_true e.2
      exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨e.1,decide_eq_true pair.1⟩,decide_eq_true pair.2⟩
  suffices ∀ xs : List AllocBlock, (RawHeap.mk xs h.nextLoc [] []).wellFormed ww = true →
      xs.filter hit = (xs.find? test).toList by
    unfold Conc.resolvePtr resolvePtr
    rw [this h.blocks wf]
    cases h.blocks.find? test <;> rfl
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro ok
    let apart := fun y : AllocBlock => y.loc != x.loc && (!y.alive || !x.alive ||
      y.baseAddr + y.size ≤ x.baseAddr || x.baseAddr + x.size ≤ y.baseAddr)
    change (_ && xs.all apart && (RawHeap.mk xs h.nextLoc [] []).wellFormed ww) = true at ok
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [List.filter_cons,List.find?_cons, Bool.eq_iff_iff.mpr (same x)]
    cases hx : test x with
    | false => exact ih ok.2
    | true =>
      have empty : xs.filter hit = [] := by
        apply filterNil
        intro y m hy
        have sep := allMem ok.1.2 y m
        replace hx := (same x).mpr hx
        unfold hit at hx hy
        rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff] at hx hy
        unfold apart at sep
        rw [hx.1.1,hy.1.1,Bool.not_true,Bool.false_or,Bool.false_or,Bool.and_eq_true,
          Bool.or_eq_true,decide_eq_true_iff,decide_eq_true_iff] at sep
        rcases sep.2 with l|r
        · exact Nat.not_lt_of_le (Nat.le_trans l hx.1.2) hy.2
        · exact Nat.not_lt_of_le (Nat.le_trans r hy.1.2) hx.2
      rw [empty]; rfl

private theorem natEq {m n : Nat} : ((m == n) = true) = (m = n) := Nat.beq_eq

private theorem decodeSlots (h : RawHeap) (wf : h.wellFormed ww = true) (rs bs) :
    Conc.decodeSlotBytes ww h rs bs = decodeSlotBytes ww h rs bs := by
  induction rs generalizing bs with
  | nil => cases bs <;> rfl
  | cons r rs ih =>
    rw [Conc.decodeSlotBytes, decodeSlotBytes]
    apply sameBind
    intro w _
    let tail := fun v => do
      let vs ← decodeSlotBytes ww h rs (bs.drop ww.byteWidth)
      pure (v :: vs)
    have rest (v : RawVal) :
        (do let vs ← Conc.decodeSlotBytes ww h rs (bs.drop ww.byteWidth); pure (v :: vs)) = tail v := by
      rw [ih]
    cases r with
    | word nz =>
      change (if (nz && w.toNat == 0) then none else _) =
        ((if (nz && w.toNat == 0) then none else some (RawVal.word w)) >>= tail)
      split
      · rfl
      · exact rest _
    | ptr =>
      apply Eq.trans _ (congrArg (fun o => o >>= tail) (resolve h wf w))
      apply sameBind
      exact fun _ _ => rest _
    | optPtr =>
      change (if w.toNat == 0 then _ else _) =
        ((if w.toNat = 0 then some (RawVal.word w) else resolvePtr h w) >>= tail)
      by_cases z : w.toNat = 0
      · have e : w = 0 := UInt64.toNat_inj.mp z
        subst w; exact rest _
      rw [ite_eq_right z, ite_eq_right (fun e => z (natEq.mp e)),resolve h wf]
      apply sameBind
      exact fun _ _ => rest _

private theorem decoded (h : RawHeap) (wf : h.wellFormed ww = true) (ty bs) :
    Conc.decode ww h ty bs = decodeElem ww h ty bs := by
  cases ty with
  | data => rfl
  | pack => exact decodeSlots _ wf _ _
  | bits rep a =>
    cases rep <;> try rfl
    all_goals
      unfold Conc.decode decodeElem
      dsimp only
      split
      · rename_i e
        have a := natEq.mpr e
        rw [a]; rfl
      · rename_i e
        have a := Bool.eq_false_iff.mpr (fun x => e (natEq.mp x))
        rw [a]; rfl

private theorem encoded (h : RawHeap) (ty vs) :
    Conc.encode ww h ty vs = encodeElem ww h ty vs := by
  cases ty with
  | data => rfl
  | pack => rfl
  | bits b a =>
    cases vs with
    | nil => cases b <;> rfl
    | cons v vs =>
      cases b <;> cases v <;> cases vs <;> try rfl
      rw [Conc.encode,encodeElem]
      unfold guard
      split <;> rfl

private theorem pureAgrees (ft : FuncTypes) (s : ConcState) (t : ThreadState) (pc op rs) :
    Conc.evalPure ww ft s.heap.raw t rs op = evalPure ww ft.toRaw (project s t pc) op rs := by
  cases op with
  | simd op _ => rfl
  | select => rcases rs with _|⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩ <;> rfl
  | const => cases rs <;> rfl
  | toWord =>
    rcases rs with _|⟨a,_|_⟩ <;> try rfl
    change (t.word a >>= _) = (t.word a).map _
    cases t.word a <;> rfl
  | divNz rem sign =>
    rcases rs with _|⟨a,_|⟨b,_|_⟩⟩ <;> try rfl
    apply sameBind; intro w _
    by_cases z : w.toNat = 0
    · rw [z]; rfl
    · have a := Bool.eq_false_iff.mpr (fun x => z (natEq.mp x))
      unfold bne guard; rw [a,ite_eq_left z]; rfl
  | ptrAddr =>
    rcases rs with _|⟨a,_|_⟩ <;> try rfl
    rw [Conc.evalPure,evalPure,addr,addrNat]
    change _ = Option.map _ (Option.map _ (t.ptr a >>= _))
    cases t.ptr a with
    | none => rfl
    | some v =>
      rcases v with ⟨l,o⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,project]
      cases s.heap.raw.getBlock l with
      | none => rfl
      | some b =>
        dsimp only [Option.bind_some]; cases (guard (o ≤ b.size) : Option Unit) <;> rfl
  | ptrEq =>
    rcases rs with _|⟨a,_|⟨b,_|_⟩⟩ <;> try rfl
    rw [Conc.evalPure,evalPure]
    unfold addr addrNat RawMachine.ptr ThreadState.ptr project
    dsimp only
    cases t.regs.find? a <;> try rfl
    rename_i x; cases x <;> try rfl
    rename_i l o
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases s.heap.raw.getBlock l with
    | none => cases t.regs.find? b <;> try rfl
              rename_i y; cases y <;> rfl
    | some ba =>
      dsimp only [Option.bind_some]
      cases t.regs.find? b with
      | none => cases (guard (o ≤ ba.size) : Option Unit) <;> rfl
      | some y =>
        cases y with
        | ptr k i =>
          dsimp only [Option.bind_some]
          cases s.heap.raw.getBlock k with
          | none => cases (guard (o ≤ ba.size) : Option Unit) <;> rfl
          | some bb =>
            dsimp only [Option.bind_some,guard]
            by_cases good : o ≤ ba.size
            · rw [decide_eq_true good,ite_eq_left good,Bool.true_and]
              by_cases e : i ≤ bb.size
              · rw [decide_eq_true e,ite_eq_left e]
                rw [ite_eq_left (rfl : true = true)]
                dsimp only [Option.pure_def,Option.bind_some,Option.map_some,num]
                split
                · rename_i z; rw [ite_eq_left (natEq.mp z)]; rfl
                · rename_i z; rw [ite_eq_right (fun k => z (natEq.mpr k))]; rfl
              · rw [decide_eq_false e,ite_eq_right e]; rfl
            · rw [decide_eq_false good,ite_eq_right good]; rfl
        | _ => cases (guard (o ≤ ba.size) : Option Unit) <;> rfl
  | _ =>
    rcases rs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl

/-! Instruction results before committing the next program counter. -/
private def Finished (p : Prog) (pc next : Expr) (x : Conc.Change) (y : RawState) :=
  Live p x.1 x.2.1 ∧ x.2.1.expr = next ∧ y = project x.1 x.2.1 pc

private abbrev Work (p : Prog) (t : ThreadState) (pc : Expr) := Both (Finished p pc t.expr)

private theorem erased (m : FieldOriginMap) (l off n) (h : ∀ k, m.find? k = none) :
    ∀ k, (m.eraseRange l off n).find? k = none := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k
    change ((m.eraseRange l off n).erase (l,off+n)).find? k = none
    by_cases e : k = (l,off+n)
    · subst k; exact SortedMap.find?_erase_same _ _
    exact (SortedMap.find?_erase_ne _ e).trans (ih k)

private theorem store (h : Live p s t) (pc r delta bs) :
    Work p t pc (Conc.store s t r delta bs) (do
      let (l,o) ← t.ptr r
      guard (0 < bs.length)
      return {project s t pc with heap := ← s.heap.raw.writeBytes l (o+delta) bs}) := by
  apply through; rintro ⟨l,o⟩
  dsimp only
  unfold ViewHeap.writeOrdinary?
  split
  · rename_i pos
    dsimp only [guard,ite_eq_left pos,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [ite_eq_left pos]
    unfold ViewHeap.writeOrdinary
    cases w : s.heap.raw.writeBytes l (o+delta) bs with
    | none => exact .fail
    | some a =>
      let m := ViewHeap.message s.heap t.tid l (o+delta) bs pos false 0 .empty
      let g := ViewHeap.publish s.heap a m false
      have hw : s.heap.writeOrdinary t.tid l (o+delta) bs pos = some (g,m) := by
        unfold ViewHeap.writeOrdinary; rw [w]; rfl
      have mono := ViewHeap.writeOrdinary_maxView_le hw
      have up := View.right s.heap.maxView m.stamp
      refine .ok ⟨{ h with
        consistent := (ViewHeap.writeOrdinary_consistent h.consistent hw).frame rfl rfl
        ordinary := ?_
        caught := View.join_le (View.trans h.caught (View.left _ _))
          (View.right _ _)
        current := View.join_le (View.trans h.current mono) up
        acq := View.join_le (View.trans h.acq mono) up
        slices := fun k => View.trans (h.slices k) mono
        origins := ?_
        frames := ?_ },rfl,rfl⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl|tail
        · rfl
        · exact h.ordinary x tail
      · exact erased _ _ _ _ h.origins
      · intro f mem
        exact ⟨View.trans (h.frames f mem).1 mono,(h.frames f mem).2⟩
  · rename_i neg
    simp [guard,neg]
    exact .fail

private theorem emptyLe (v : View) : View.empty.le v := fun k => by rw [View.get_empty]; exact Nat.zero_le _

private theorem loadViews (h : Live p s t) (v : View) (bound : v.le s.heap.maxView) (l o) (xs : List (VReg × Nat)) (pc : Expr) :
    let u := xs.foldl (fun a (d,i) =>
      let init := (s.heap.sliceInit.find? (l,slotByteOff p.wordWidth o i)).getD .empty
      let origin := ((s.heap.fieldOrigins.lookupSlot p.wordWidth l o i).map SlotOrigin.originView).getD .empty
      Conc.attach a d ((v.join init).join origin)) t
    Live p s u ∧ u.expr = t.expr ∧ project s u pc = project s t pc := by
  let f := fun (a : ThreadState) (x : VReg × Nat) =>
    let init := (s.heap.sliceInit.find? (l,slotByteOff p.wordWidth o x.2)).getD .empty
    let origin := ((s.heap.fieldOrigins.lookupSlot p.wordWidth l o x.2).map SlotOrigin.originView).getD .empty
    Conc.attach a x.1 ((v.join init).join origin)
  suffices ∀ u, Live p s u → Live p s (xs.foldl f u) ∧ (xs.foldl f u).expr = u.expr ∧
      project s (xs.foldl f u) pc = project s u pc from this t h
  induction xs with
  | nil => exact fun _ a => ⟨a,rfl,rfl⟩
  | cons x xs ih =>
    intro u a
    apply ih (f u x)
    refine {a with acq := View.join_le a.acq (View.join_le
      (View.join_le bound (h.slices _)) ?_)}
    unfold FieldOriginMap.lookupSlot
    rw [h.origins]; exact emptyLe _

private theorem load (h : Live p s t) (ft : FuncTypes) (pc r ds) :
    Work p t pc (Conc.load p.wordWidth ft s t r ds) (access p.wordWidth ft.toRaw (project s t pc) r ds false) := by
  apply through; intro ty; cases ty <;> try exact .fail
  apply through; rintro ⟨l,o⟩
  readBoth
  dsimp only
  rw [h.read]
  readBoth
  rw [decoded _ h.consistent.geometry]
  readBoth
  apply (bindings _ _ _).thenDo
  rintro _ regs ⟨deps,rfl⟩
  have a := loadViews (h.reg regs deps) (t.deps.get r) (View.trans (t.deps.get_le r) h.acq) l o ds.zipIdx pc
  exact .ok ⟨a.1,a.2.1,a.2.2.symm⟩

private theorem write (h : Live p s t) (ft : FuncTypes) (pc r rs) :
    Work p t pc (do
      let .ptr ty .. ← ft.valTy r | none
      Conc.store s t r 0 (← Conc.encode p.wordWidth s.heap.raw ty (← rs.mapM t.regs.find?)))
      (access p.wordWidth ft.toRaw (project s t pc) r rs true) := by
  apply through; intro ty; cases ty <;> try exact .fail
  rename_i ty _ _ _
  dsimp only [values,project]
  have ptrEq : ptr (project s t pc) r = t.ptr r := rfl
  dsimp only [project] at ptrEq
  rw [ptrEq]
  cases e : rs.mapM t.regs.find? with
  | none => cases t.ptr r <;> try exact .fail
  | some vs =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [encoded]
    cases b : encodeElem p.wordWidth s.heap.raw ty vs with
    | none => cases t.ptr r <;> exact .fail
    | some bs =>
      have a := store h pc r 0 bs
      exact a

private theorem allocation (h : Live p s t) (pc a n al len r d stack) :
    Work p t pc (Conc.allocate p.wordWidth s t a n al len r d stack) (do
      let y ← allocate p.wordWidth (project s t pc) a n al stack len r d
      return if stack then {y with hwStack := (s.heap.raw.nextLoc,rawPaddedStackBytes n al)::t.hwStack,
                                   stackUsed := t.stackUsed + rawPaddedStackBytes n al} else y) := by
  unfold Conc.allocate ViewHeap.allocBlock allocate
  dsimp only [project]
  cases eq : s.heap.raw.allocBlock p.wordWidth a n al stack with
  | none => exact .fail
  | some z =>
    obtain ⟨l,g⟩ := z
    have e := (RawHeap.alloc_fresh eq).2.1
    subst l
    have a' : s.heap.allocBlock p.wordWidth a n al stack = some (s.heap.raw.nextLoc,{s.heap with raw := g}) := by
      unfold ViewHeap.allocBlock; rw [eq]; rfl
    cases stack <;> exact .ok ⟨{h with consistent := ViewHeap.allocBlock_consistent h.consistent a'},rfl,rfl⟩

private theorem releaseBlock (h : Live p s t) (pc r stack) :
    Work p t pc (Conc.free s t r stack) (release (project s t pc) r stack) := by
  apply through; rintro ⟨l,_|o⟩
  · readBoth; readBoth
    unfold ViewHeap.freeBlock
    dsimp only [project]
    cases e : s.heap.raw.freeBlock l with
    | none => exact .fail
    | some g =>
      have a : s.heap.freeBlock l = some {s.heap with raw := g} := by
        unfold ViewHeap.freeBlock; rw [e]; rfl
      have ok := ViewHeap.freeBlock_consistent h.consistent a
      cases stack
      · exact .ok ⟨{h with consistent := ok},rfl,rfl⟩
      cases t.hwStack with
      | nil => exact .fail
      | cons x xs =>
        obtain ⟨k,n⟩ := x
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Bool.not_true, Bool.false_eq_true,ite_false]
        readBoth
        exact .ok ⟨{h with consistent := ok},rfl,rfl⟩
  · exact .fail

private theorem onWord {R : α → β → Prop} {r : VReg} {pc}
    {f : Nat → Option α} {g : UInt64 → Option β} (h : ∀ w : UInt64, Both R (f w.toNat) (g w)) :
    Both R (t.nat r >>= f) (word (project s t pc) r >>= g) := by
  change Both _ ((t.word r).map UInt64.toNat >>= f) (t.word r >>= g)
  cases t.word r with
  | none => exact .fail
  | some _ => exact h _

private theorem moved (t : ThreadState) (d r) {v} (e : t.regs.find? r = some v) :
    ∃ deps : RegDep t.acqView, t.moves [d] [r] = some {t with regs := t.regs.insert d v,deps} := by
  have b := moveOne t d r
  rw [e] at b
  generalize t.moves [d] [r] = u at b ⊢
  cases b with | ok eq => obtain ⟨_,rfl⟩ := eq; exact ⟨_,rfl⟩

private theorem ptrHit {r l o} (e : t.ptr r = some (l,o)) : t.regs.find? r = some (.ptr l o) := by
  unfold ThreadState.ptr at e
  cases a : t.regs.find? r <;> rw [a] at e
  · cases e
  · rename_i v; cases v <;> cases e; rfl

private theorem inspectBoth {o : Option γ} {f : γ → Option α} {g : γ → Option β}
    (h : ∀ a, o = some a → Both R (f a) (g a)) : Both R (o >>= f) (o >>= g) := by
  cases o with
  | none => exact .fail
  | some _ => exact h _ rfl

local macro "doneRegs" h:ident : tactic =>
  `(tactic| exact .ok ⟨{$h with},rfl,rfl⟩)

private theorem copyOne (h : Live p s t) (pc d r ev) :
    Work p t pc (do return (s,← t.moves [d] [r],ev))
      (do return put (project s t pc) d (← t.regs.find? r)) := by
  have b := moveOne t d r
  cases e : t.regs.find? r <;> rw [e] at b <;>
    generalize t.moves [d] [r] = u at b ⊢
  · cases b; exact .fail
  · cases b with | ok eq => obtain ⟨_,rfl⟩ := eq; doneRegs h

private theorem memoryStep (h : Live p s t) (pc ft lim) (c : SchedChoice) (op : MemOp) :
    Work p t pc (Conc.memory p ft lim c s t op)
      (memory p ft.toRaw lim c.toRaw (project s t pc) op) := by
  cases op with
  | load | take => exact load h _ _ _ _
  | store | put => exact write h _ _ _ _
  | popStack | freeCell => exact releaseBlock h _ _ _
  | ptrJoin | mkClosure => exact copyOne h _ _ _ _
  | openPack _ _ _ _ rs _ ds zs _ =>
    have b := unpacked t rs ds zs
    rw [Conc.memory,memory]
    unfold unpack RawMachine.bind values
    dsimp only [project]
    dsimp only [Option.bind_eq_bind]
    rw [← Option.bind_assoc]
    apply b.thenDo
    rintro _ _ ⟨_,rfl⟩; doneRegs h
  | splitCut =>
    apply onWord; intro w; apply onWord; intro
    refine .ok ⟨{h with},rfl,?_⟩
    unfold project ThreadState.number ThreadState.set
    dsimp only; rw [UInt64.ofNat_toNat]; rfl
  | splitIdxPos | lenJoin =>
    apply onWord; intro; apply onWord; intro; doneRegs h
  | lenBytes _ stride _ =>
    apply onWord; intro w
    rw [Nat.mul_comm stride]; doneRegs h
  | ptrSplit d _ _ r _ _ =>
    apply inspectBoth; rintro ⟨l,o⟩ e
    obtain ⟨deps,eq⟩ := moved t d r (ptrHit e)
    dsimp only; rw [eq]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply onWord; intro; doneRegs h
  | ptrField =>
    iterate 4 readBoth
    doneRegs h
  | staticPtr =>
    iterate 4 readBoth
    doneRegs h
  | mkFnPtr => readBoth; doneRegs h
  | oneLen | zeroLen => doneRegs h
  | pushStack n a _ _ _ _ len r al =>
    rw [Conc.memory,memory,push]
    dsimp only [project,SchedChoice.toRaw,rawPaddedStackBytes,paddedStackBytes]
    split <;> split <;> try contradiction
    · exact .ok ⟨{h with ready := by intro e; cases e},rfl,rfl⟩
    · exact allocation h pc _ n a len r al true
  | putTag tid i r _ _ _ =>
    apply through; intro cl
    generalize Verify.discRange p.wordWidth cl.disc i = z
    obtain ⟨delta,n⟩ := z
    dsimp only
    split
    · doneRegs h
    · rename_i nz
      have pos : 0 < (encodeBytesNat n i).length := by
        rw [encodeBytesNat_length]; exact Nat.pos_of_ne_zero (fun e => nz (Nat.beq_eq.mpr e))
      have a := store h pc r delta (encodeBytesNat n i)
      rw [show ptr (project s t pc) r = t.ptr r from rfl]
      cases e : t.ptr r with
      | none => unfold Conc.store; rw [e]; exact .fail
      | some z =>
        rw [e] at a
        dsimp only [Option.bind_eq_bind,Option.bind_some,guard,Option.pure_def] at a
        rw [ite_eq_left pos] at a
        exact a
  | mkPack _ _ i _ _ tag slots _ rs _ _ =>
    readBoth; readBoth
    have b := padded t rs (slots.take rs.length) (slots.drop rs.length) (RawVal.word 0)
    rw [List.take_append_drop,List.length_drop] at b
    have eq : (do
        let vs ← rs.mapM t.regs.find?
        bindVals t.regs slots (vs ++ List.replicate (slots.length-rs.length) (RawVal.word 0))) =
      (do let vs ← rs.mapM t.regs.find?
          bindVals t.regs slots (vs ++ List.replicate (slots.length-vs.length) (RawVal.word 0))) := by
      apply sameBind
      intro vs m; rw [(Verify.mapM_inv m).1]
    rw [eq] at b
    dsimp only [RawMachine.bind,values,Option.bind_eq_bind,project]
    rw [← Option.bind_assoc, ← Option.bind_assoc]
    dsimp only [Option.bind_eq_bind] at b
    generalize t.moves (slots.take rs.length) rs = u at b ⊢
    generalize (rs.mapM t.regs.find?).bind (fun vs =>
      bindVals t.regs slots (vs ++ List.replicate (slots.length-vs.length) (RawVal.word 0))) = y at b ⊢
    cases u with
    | none => cases b; exact .fail
    | some u =>
      dsimp only [Option.bind_some,Option.pure_def] at b ⊢
      generalize List.foldl _ u (slots.drop rs.length) = v at b ⊢
      cases b with
      | ok eq => obtain ⟨_,rfl⟩ := eq; cases tag <;> doneRegs h

private def Plain (i : Instr) := Prog.detects Prog.Feature.atomics
  (.step i (.trap 0)) = false

private theorem ghosts (h : Live p s t) (pc ft op) (plain : Plain (.ghost op)) :
    Work p t pc (Conc.ghost p.wordWidth ft s t op) (ghost (project s t pc) op) := by
  cases op <;> first | doneRegs h | exact copyOne h _ _ _ _ | cases plain
  rename_i d _ r _ _
  apply inspectBoth; rintro ⟨l,o⟩ e
  obtain ⟨deps,eq⟩ := moved t d r (ptrHit e)
  dsimp only; rw [eq]
  doneRegs h

private theorem effects (h : Live p s t) (pc ft mm c op) (plain : Plain (.effect op)) :
    Work p t pc (Conc.effect p.wordWidth ft mm c s t op) (effect mm (project s t pc) op) := by
  cases op with
  | ioEmit =>
    readBoth; refine .ok ⟨{h with consistent := h.consistent.frame rfl rfl},rfl,?_⟩
    unfold project ViewHeap.appendIo; dsimp only; rw [List.map_append]; rfl
  | mmioStore =>
    readBoth; readBoth; refine .ok ⟨{h with consistent := h.consistent.frame rfl rfl},rfl,?_⟩
    unfold project ViewHeap.appendMmio; dsimp only; rw [List.map_append]; rfl
  | mmioLoad =>
    readBoth; refine .ok ⟨{h with consistent := h.consistent.frame rfl rfl},rfl,?_⟩
    unfold put project ViewHeap.appendMmio; dsimp only; rw [List.map_append, List.length_map]; rfl
  | _ => cases plain

/-! Narrowing and branch-local register bindings. -/
private def Chosen (p : Prog) (t : ThreadState) (x : Nat × Conc.Change) (y : Nat × RawState) :=
  x.1 = y.1 ∧ Finished p t.expr t.expr x.2 y.2

private theorem fields (h : Live p s t) (l o r) (xs : List ((VReg × VReg) × FieldLayout)) :
    let u := xs.foldl (fun u ((d,one),f) => u.field l o r d one f) t
    Live p s u ∧ u.expr = t.expr ∧
    xs.foldl (fun y ((d,one),f) => field y l o f d one) (project s t t.expr) =
      project s u t.expr := by
  induction xs generalizing t with
  | nil => exact ⟨h,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨d,one⟩,f⟩ := a
    exact ih (t := t.field l o r d one f) {h with}

local macro "armOk" h:ident : tactic => `(tactic| exact .ok ⟨rfl,{$h with},rfl,rfl⟩)

private theorem matchArms (h : Live p s t) (ft tid r specs) :
    Both (Chosen p t) (Conc.matchArm p ft s t tid r specs)
      (matchArm p ft.toRaw (project s t t.expr) tid r specs) := by
  apply through; intro ty; cases ty <;> try exact .fail
  rename_i ty owner _ _
  cases ty <;> try exact .fail
  readBoth; readBoth; readBoth
  dsimp only; rw [h.read]
  readBoth; readBoth; readBoth
  cases owner <;> cases specs <;> try exact .fail
  · readBoth; armOk h
  · readBoth; readBoth; exact .ok ⟨rfl,fields h _ _ _ _⟩

private theorem wordMove (t : ThreadState) (r d) {x} (e : t.word r = some x) :
    ∃ deps : RegDep t.acqView, t.moves [d] [r] =
      some {t with regs := t.regs.insert d (.word x),deps} := by
  apply moved
  unfold ThreadState.word at e
  cases a : t.regs.find? r <;> rw [a] at e
  · cases e
  · rename_i v; cases v <;> cases e; rfl

private theorem readWord {R : α → β → Prop} {r : VReg} {pc}
    {f : Nat → Option α} {g : UInt64 → Option β}
    (h : ∀ w : UInt64, t.word r = some w → Both R (f w.toNat) (g w)) :
    Both R (t.nat r >>= f) (word (project s t pc) r >>= g) := by
  change Both _ ((t.word r).map UInt64.toNat >>= f) (t.word r >>= g)
  cases eq : t.word r with
  | none => exact .fail
  | some _ => exact h _ eq

private theorem packDisc (s : ConcState) (t : ThreadState) (tag rs disc) :
    Conc.packArm t tag rs disc = packArm (project s t t.expr) tag rs disc := by
  cases disc with
  | tag =>
    cases tag with
    | none => rfl
    | some r =>
      change (t.word r).map _ = (t.word r >>= _)
      cases t.word r <;> rfl
  | nicheZero =>
    apply sameBind; intro r _
    change ((t.word r).map UInt64.toNat >>= _) = (t.word r >>= _)
    cases t.word r <;> rfl
  | _ => rfl

private def NoSpawn (b : NarrowCond) :=
  Prog.detects Prog.Feature.threads (.branch b []) = false

private theorem allocArm (h : Live p s t) (a n al len r d) :
    Both (Chosen p t)
      (do let some ch := Conc.allocate p.wordWidth s t a n al len r d false | return (1,s,t,ConcAction.branch 1)
          return (0,ch))
      (do let some y := allocate p.wordWidth (project s t t.expr) a n al false len r d | return (1,project s t t.expr)
          return (0,y)) := by
  have b := allocation h t.expr a n al len r d false
  generalize Conc.allocate p.wordWidth s t a n al len r d false = x at b ⊢
  generalize allocate p.wordWidth (project s t t.expr) a n al false len r d = y at b ⊢
  cases y with
  | none => cases b; armOk h
  | some _ => cases b with | ok eq => exact .ok ⟨rfl,eq⟩

local macro "binaryOk" h:ident : tactic =>
  `(tactic| (unfold binary; (try dsimp only); split <;> armOk $h))

private theorem bothIf {q : Prop} [Decidable q] {x y : Option α} {u v : Option β}
    (a : Both R x u) (b : Both R y v) :
    Both R (if q then x else y) (if q then u else v) := by
  by_cases e : q
  · rw [ite_eq_left e,ite_eq_left e]; exact a
  rw [ite_eq_right e,ite_eq_right e]; exact b

private theorem agreeTests {a b : Bool} (h : ¬(!a || !b) = true) : (a && b) = true := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

private theorem branchStep (h : Live p s t) (ft) (c : SchedChoice) (op) (plain : NoSpawn op) :
    Both (Chosen p t) (Conc.narrow p ft c s t op)
      (narrow p ft.toRaw c.toRaw (project s t t.expr) op) := by
  cases op with
  | brSpawn => cases plain
  | brMatch => exact matchArms h _ _ _ _
  | brHasFeat => armOk h
  | brSwitch => apply onWord; intro; armOk h
  | brNz r d =>
    apply readWord; intro w e
    obtain ⟨deps,eq⟩ := wordMove t r d e
    apply through; intro ty; cases ty <;> try exact .fail
    · rename_i rep; cases rep <;> try exact .fail
      rw [eq]; dsimp only [Option.bind_eq_bind,Option.bind_some]; binaryOk h
    · binaryOk h
  | brLt r _ d | brLe r _ d =>
    apply readWord; intro w e; apply onWord; intro
    obtain ⟨deps,eq⟩ := wordMove t r d e
    rw [eq]; dsimp only [Option.bind_eq_bind,Option.bind_some]; binaryOk h
  | brAdj =>
    readBoth; readBoth; apply onWord; intro; binaryOk h
  | brAligned => readBoth; binaryOk h
  | brDivLen => apply onWord; intro; binaryOk h
  | brTakeBytes =>
    apply onWord; intro
    simp only [decide_eq_true_eq]
    split <;> armOk h
  | brUnconsLen =>
    apply onWord; intro
    dsimp only; split <;> armOk h
  | brLtIdx =>
    iterate 3 (apply onWord; intro)
    dsimp only [splitIndex,RawMachine.bind,bindVals,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    split <;> armOk h
  | brPoolCastPod _ r _ d _ =>
    readBoth; readBoth; apply onWord; intro w
    dsimp only
    apply bothIf
    · have mv := moveOne t d r
      dsimp only [project]
      cases get : t.regs.find? r <;> rw [get] at mv
      · generalize t.moves [d] [r] = u at mv ⊢
        cases mv; exact .fail
      obtain ⟨_,eq⟩ := moved t d r get
      rw [eq]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      split <;> armOk h
    apply inspectBoth; intro a e
    change Conc.address s.heap.raw t r = some a at e
    unfold Conc.address at e
    cases ptr : t.ptr r <;> rw [ptr] at e
    · cases e
    rename_i z; obtain ⟨l,o⟩ := z
    have get := ptrHit ptr
    obtain ⟨deps,eq⟩ := moved t d r get
    dsimp only [project]; rw [eq,get]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    split <;> split <;> try armOk h
    · rename_i yes no
      have pair := (Bool.and_eq_true _ _).mp yes
      unfold bne at no; rw [pair.1,pair.2] at no; cases no
    · rename_i yes no
      exact False.elim (yes (agreeTests no))
  | brAllocCell _ _ minA _ _ _ len r al _ _ =>
    apply onWord; intro w
    dsimp only [SchedChoice.toRaw]
    apply bothIf
    · armOk h
    ·
      apply onWord; intro n
      exact allocArm h (c.allocAddr.getD (paddedStackBytes s.nextAddr w.toNat)) n.toNat w.toNat len r al
  | brOpenPack _ _ _ tag rs _ _ =>
    readBoth; rw [packDisc s]
    readBoth; apply through; intro spec
    dsimp only [unpack,RawMachine.bind,values,Option.bind_eq_bind]
    rw [← Option.bind_assoc,Option.bind_assoc]
    apply (unpacked t rs spec.valDsts spec.zeroWitDsts).thenDo
    rintro _ _ ⟨_,rfl⟩; armOk h

/-! Control transfers and the committed successor relation. -/
private def Next (p : Prog) (x : Conc.Change) (y : RawState) :=
  Live p x.1 x.2.1 ∧ Safe x.2.1.expr ∧ y = project x.1 x.2.1 x.2.1.expr

private theorem noControl : Control .empty .empty none := by
  constructor
  · intro k j eq; rw [SortedMap.find?_empty] at eq; cases eq
  · intro k j eq; rw [SortedMap.find?_empty] at eq; cases eq
  · intro j eq; cases eq

private theorem start (tid) (f : Func) (vs) :
    Both (Update {tid,funcId := f.id,expr := f.body}) (Conc.startThread tid f vs)
      (bindVals .empty (f.paramVals.map Prod.fst) vs) := bindings _ _ _

private def Entered (p : Prog) (s : ConcState) (t : ThreadState) (fs : List ConcFrame) (used : Nat)
    (u : ThreadState) (r : RawState) :=
  let v := {u with callStack := fs, stackUsed := used}
  Live p s v ∧ Safe v.expr ∧ r = project s v v.expr ∧
    u.callStack = t.callStack ∧ u.stackUsed = t.stackUsed

private theorem enterFn (solo : Program p) (h : Live p s t) (fs used)
    (frames : ∀ f ∈ fs, Saved s.heap.maxView f) (fn : FuncId) (vs : List RawVal)
    (deps : Func → RegDep t.acqView) :
    Both (Entered p s t fs used) (do
      let f ← p.lookupFunc? fn
      let u ← Conc.startThread t.tid f vs
      return {u with
        frameId := t.nextFrameId, nextFrameId := t.nextFrameId+1,
        callStack := t.callStack, stackUsed := t.stackUsed, curView := t.curView,
        acqView := t.acqView, deps := deps f, relView := t.relView, storeView := t.storeView, storeBound := t.storeBound})
      (do let f ← p.lookupFunc? fn
          let regs ← bindVals .empty (f.paramVals.map Prod.fst) vs
          return {project s t t.expr with
            funcId := fn, expr := f.body, regs, joins := .empty,
            joinLoops := .empty,loopTarget := none,hwStack := [],callStack := fs.map ConcFrame.toRaw,
            stackUsed := used}) := by
  apply inspectBoth; intro f get
  have id : f.id = fn := by
    have e := List.find?_some get
    exact Nat.beq_eq.mp e
  apply (start _ _ _).thenDo
  rintro _ regs ⟨_,rfl⟩
  refine .ok ⟨{h with control := noControl,frames,ready := fun _ => ⟨rfl,rfl⟩},solo.body get,?_,rfl,rfl⟩
  subst fn; rfl

private theorem dead {o : Option γ} {f : γ → Option α}
    (h : ∀ a, Both R (f a) none) : Both R (o >>= f) none := by
  cases o with
  | none => exact .fail
  | some _ => exact h _

private theorem entering (solo : Program p) (h : Live p s t) (fs used)
    (frames : ∀ f ∈ fs, Saved s.heap.maxView f) (k rs) :
    Both (Entered p s t fs used) (Conc.enter p s.heap t k rs)
      (do let args ← rs.mapM t.regs.find?
          enter p {project s t t.expr with callStack := fs.map ConcFrame.toRaw,stackUsed := used} k args) := by
  unfold Conc.enter enter
  cases k <;> dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,project]
  case extern =>
    cases rs.mapM t.regs.find? <;> exact .fail
  case direct fn =>
    cases rs.mapM t.regs.find? with
    | none => cases p.lookupFunc? fn <;> exact .fail
    | some vs =>
      exact enterFn solo h fs used frames fn vs
        (fun f => t.deps.jump (f.paramVals.map Prod.fst) rs)
  case indirect r =>
    cases rs.mapM t.regs.find? with
    | none =>
      apply dead; intro; apply dead; intro; apply dead; intro; exact .fail
    | some vs =>
      dsimp only [Option.bind_some]
      readBoth; apply through; intro fn
      exact enterFn solo h fs used frames fn vs
        (fun f => t.deps.jump (f.paramVals.map Prod.fst) rs)
  case closure r =>
    cases rs.mapM t.regs.find? with
    | none =>
      iterate 5 (apply dead; intro)
      exact .fail
    | some vs =>
      dsimp only [Option.bind_some]
      apply inspectBoth; rintro ⟨l,o⟩ ptr
      dsimp only; rw [h.read]
      readBoth; readBoth; apply through; intro fn
      apply inspectBoth; intro f get
      have id : f.id = fn := by
        have e := List.find?_some get
        exact Nat.beq_eq.mp e
      unfold Conc.startThread
      rw [ptrHit ptr]
      generalize f.paramVals.map Prod.fst = ps
      rcases ps with _|⟨d,_|⟨z,ds⟩⟩ <;> try exact .fail
      dsimp only [Option.bind_some,Option.bind_eq_bind,Option.pure_def]
      apply (bindings _ _ _).thenDo
      rintro _ regs ⟨_,rfl⟩
      refine .ok ⟨{h with control := noControl,frames,ready := fun _ => ⟨rfl,rfl⟩},solo.body get,?_,rfl,rfl⟩
      subst fn; rfl

private theorem Both.leftBind {x : Option γ} {y : Option β} {P : γ → β → Prop}
    (b : Both P x y) {f : γ → Option α} (h : ∀ a b, P a b → Both R (f a) (some b)) :
    Both R (x >>= f) y := by
  cases b with
  | fail => exact .fail
  | ok r => exact h _ _ r

private theorem subcall (solo : Program p) (h : Live p s t) (k rs ds next)
    (safe : Safe next) :
    let f : ConcFrame := ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,
      t.loopTarget,t.hwStack,ds,next⟩
    let used := t.stackUsed + callFrameOverhead p.wordWidth
    Both (Next p) (do
      let u ← Conc.enter p s.heap t k rs
      return (s,{u with callStack := f::t.callStack, stackUsed := used},ConcAction.call))
      (do let args ← rs.mapM t.regs.find?
          enter p {project s t t.expr with callStack := f.toRaw::t.callStack.map ConcFrame.toRaw,
                                           stackUsed := used} k args) := by
  intro f used
  have saved : ∀ a ∈ f::t.callStack, Saved s.heap.maxView a := by
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨h.acq,safe,h.control⟩
    · exact h.frames a m
  apply (entering solo h _ used saved k rs).leftBind
  rintro u y ⟨live,ok,eq,_⟩; exact .ok ⟨live,ok,eq⟩

private theorem tail (solo : Program p) (h : Live p s t) (k rs) :
    Both (Next p) (do return (s,← Conc.enter p s.heap t k rs,ConcAction.call))
      (do enter p (project s t t.expr) k (← rs.mapM t.regs.find?)) := by
  apply (entering solo h _ t.stackUsed h.frames k rs).leftBind
  rintro u y ⟨live,ok,eq,stack,used⟩
  rw [← stack,← used] at live eq
  exact .ok ⟨live,ok,eq⟩

private theorem calling (solo : Program p) (h : Live p s t) (safe : Safe t.expr)
    (lim k rs ds next) (ok : Safe next) :
    Both (Next p) (Conc.call p noExtern lim s t k rs ds next)
      (call p (fun _ _ _ => none) lim (project s t t.expr) k rs ds next) := by
  unfold Conc.call call
  dsimp only [project,callFrameOverhead,rawCallFrameOverhead]
  apply bothIf
  · exact .ok ⟨{h with ready := by intro e; cases e},safe,rfl⟩
  cases k <;> try exact subcall solo h _ _ _ _ ok
  readBoth; readBoth
  apply bothIf
  · exact .ok ⟨{h with ready := by intro e; cases e},safe,rfl⟩
  readBoth; exact .fail

private theorem swap {α β γ : Type} (x : Option α) (y : Option β) (f : β → Option γ) :
    (x >>= fun _ => y >>= f) = (y >>= fun a => x >>= fun _ => f a) := by
  cases x <;> cases y <;> rfl

private theorem returning (h : Live p s t) (safe : Safe t.expr) (rs) :
    Both (Next p) (Conc.resume p.wordWidth s t rs)
      (do resume p.wordWidth (project s t t.expr) (← rs.mapM t.regs.find?)) := by
  unfold Conc.resume
  rw [swap]
  readBoth; readBoth
  dsimp only [project]
  cases stack : t.callStack with
  | nil =>
    dsimp only; rw [h.tid]
    exact .ok ⟨{h with tid := rfl, ready := (by intro eq; cases eq), frames := by intro f m; cases m},safe,rfl⟩
  | cons f fs =>
    have saved := h.frames
    rw [stack] at saved
    obtain ⟨bound,ok,control⟩ := saved f (.head _)
    apply (bindings _ _ _).thenDo
    rintro _ regs ⟨_,rfl⟩
    exact .ok ⟨{h with
      control,acq := View.join_le h.acq bound
      frames := fun a m => saved a (.tail _ m)},ok,rfl⟩

private theorem jumping (h : Live p s t) (target : JoinTarget) (ok : Safe target.2) (rs) :
    Both (Next p) (Conc.jump s t target rs) (jump (project s t t.expr) target rs) := by
  unfold Conc.jump jump RawMachine.bind values
  dsimp only [Option.bind_eq_bind]
  rw [← Option.bind_assoc]
  apply (moves t target.1 rs).thenDo
  rintro _ regs ⟨_,rfl⟩
  exact .ok ⟨{h with},ok,rfl⟩

private theorem Control.insert {js ls o} (h : Control js ls o) (k ps body) (ok : Safe body) :
    Control (js.insert k (ps,body)) (ls.insert k o) o := by
  refine ⟨?_,?_,h.current⟩
  · intro j a e
    by_cases eq : j = k
    · subst j; rw [SortedMap.find?_insert_same] at e; cases e; exact ok
    rw [SortedMap.find?_insert_ne _ _ eq] at e; exact h.jump _ _ e
  · intro j
    by_cases eq : j = k
    · subst j; rw [SortedMap.find?_insert_same]; exact h.current
    rw [SortedMap.find?_insert_ne _ _ eq]; exact h.saved _

theorem branchSafe {b es} (ok : Safe (.branch b es)) :
    NoSpawn b ∧ ∀ i e, listGet es i = some e → Safe e := by
  have a : (Prog.detects Prog.Feature.threads (.branch b es) ||
      Prog.usesArms Prog.Feature.threads es) = false := ok.1
  have c : Prog.usesArms Prog.Feature.atomics es = false := ok.2
  obtain ⟨no,esOk⟩ := Bool.or_eq_false_iff.mp a
  refine ⟨by cases b <;> exact no,?_⟩
  intro i e get
  rw [Verify.listGet_eq] at get
  have mem := List.mem_of_getElem? get
  clear get no ok a
  induction es with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨(Bool.or_eq_false_iff.mp esOk).1,(Bool.or_eq_false_iff.mp c).1⟩
    · exact ih (Bool.or_eq_false_iff.mp c).2 (Bool.or_eq_false_iff.mp esOk).2 m

private theorem advance {pc next x y} (b : Both (Finished p pc next) x y) (ok : Safe next) :
    Both (Next p) x (do let z ← y; return {z with expr := next}) := by
  cases b with
  | fail => exact .fail
  | ok r =>
    obtain ⟨live,rfl,rfl⟩ := r
    exact .ok ⟨live,ok,rfl⟩

private theorem instruction (h : Live p s t) (ft mm lim c i next) (safe : Safe (.step i next)) :
    let u := {t with expr := next}
    Both (Next p) (match i with
      | .pure op args d => do return (s,u.derived d (← Conc.evalPure p.wordWidth ft s.heap.raw t args op) args,ConcAction.pure)
      | .ghost op => Conc.ghost p.wordWidth ft s u op
      | .mem op => Conc.memory p ft lim c s u op
      | .effect op => Conc.effect p.wordWidth ft mm c s u op)
      (do let y ← match i with
            | .pure op args d => (evalPure p.wordWidth ft.toRaw (project s t t.expr) op args).map (put (project s t t.expr) d)
            | .ghost op => ghost (project s t t.expr) op
            | .mem op => memory p ft.toRaw lim c.toRaw (project s t t.expr) op
            | .effect op => effect mm (project s t t.expr) op
          return {y with expr := next}) := by
  intro u
  have a : (Prog.detects Prog.Feature.atomics (.step i next) ||
      Prog.uses Prog.Feature.atomics next) = false := safe.2
  obtain ⟨plain,b⟩ := Bool.or_eq_false_iff.mp a
  have ok : Safe next := ⟨safe.1,b⟩
  have live : Live p s u := {h with}
  cases i with
  | mem op => exact advance (memoryStep live t.expr ft lim c op) ok
  | ghost op => exact advance (ghosts live t.expr ft op (by cases op <;> exact plain)) ok
  | effect op => exact advance (effects live t.expr ft mm c op (by cases op <;> exact plain)) ok
  | pure op args d =>
    dsimp only; rw [pureAgrees ft s t t.expr]
    cases evalPure p.wordWidth ft.toRaw (project s t t.expr) op args with
    | none => exact .fail
    | some v => exact .ok ⟨{h with},ok,rfl⟩

private theorem transitions (solo : Program p) (h : Live p s t) (safe : Safe t.expr)
    {types : RawProgTypes} {ft : FuncTypes} (get : types.get t.funcId = some ft.toRaw) (mm lim c) :
    Both (Next p) (Conc.transition p ft mm noExtern lim s t c)
      (transition p types mm (fun _ _ _ => none) lim c.toRaw (project s t t.expr)) := by
  unfold transition Conc.transition
  rw [show (project s t t.expr).funcId = t.funcId from rfl,get]
  dsimp only [Option.bind_eq_bind,Option.bind_some,project]
  have orig := safe
  cases e : t.expr <;> rw [e] at safe <;> dsimp only <;> try rw [← e]
  case step i next =>
    have b := instruction (p := p) h ft mm lim c i next safe
    cases i <;> exact b
  case call k rs _ ds _ _ _ next =>
    exact calling solo h orig lim k rs ds next safe
  case threadJoin => cases safe.1
  case jp j vs _ _ body cont =>
    have a : (Prog.uses Prog.Feature.threads body ||
      Prog.uses Prog.Feature.threads cont) = false := safe.1
    have b : (Prog.uses Prog.Feature.atomics body ||
      Prog.uses Prog.Feature.atomics cont) = false := safe.2
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp a
    obtain ⟨u,v⟩ := Bool.or_eq_false_iff.mp b
    exact .ok ⟨{h with control := h.control.insert _ _ _ ⟨l,u⟩},⟨r,v⟩,rfl⟩
  case jmp j rs _ _ =>
    apply inspectBoth; intro a get
    let o := (t.joinLoops.find? j).getD none
    have live : Live p s {t with loopTarget := o} :=
      {h with control := {h.control with current := h.control.saved j}}
    exact jumping live a (h.control.jump _ _ get) rs
  case loop rs _ _ ps _ _ body =>
    let a : JoinTarget := (ps.map Prod.fst,body)
    have live : Live p s {t with loopTarget := some a} :=
      {h with control := {h.control with current := by intro j eq; cases eq; exact safe}}
    exact jumping live a safe rs
  case contLoop =>
    apply inspectBoth; intro a get
    exact jumping h a (h.control.current _ get) _
  case tailCall =>
    readBoth; exact tail solo h _ _
  case ret => exact returning h orig _
  case branch b es =>
    obtain ⟨no,arms⟩ := branchSafe safe
    apply (branchStep h ft c b no).thenDo
    rintro ⟨i,x,u,ev⟩ ⟨j,y⟩ ⟨eq,live,_,raw⟩
    change i = j at eq; subst j
    change y = project x u t.expr at raw; subst y
    apply inspectBoth; intro z hz
    exact .ok ⟨{live with},arms i z hz,rfl⟩
  case exit =>
    readBoth; exact .ok ⟨{h with ready := by intro eq; cases eq},orig,rfl⟩
  case trap => exact .ok ⟨{h with ready := by intro eq; cases eq},orig,rfl⟩

private theorem independent (p : Prog) (ft mm ext lim s) (t : ThreadState) (ok : Safe t.expr)
    (a b : SchedChoice) (eq : a.toRaw = b.toRaw) :
    Conc.transition p ft mm ext lim s t a = Conc.transition p ft mm ext lim s t b := by
  obtain ⟨ta,pa,fa,sa,aa,ca⟩ := a
  obtain ⟨tb,pb,fb,sb,ab,cb⟩ := b
  cases eq
  unfold Conc.transition
  cases e : t.expr <;> try rfl
  · rw [e] at ok
    rename_i i n; cases i <;> try rfl
    rename_i op; cases op <;> first | rfl | cases ok.2
  · rw [e] at ok
    rename_i cond es
    cases cond <;> first | rfl | cases ok.1

theorem init (solo : Program p) (args code startAddr) :
    Both (fun s r => SoloState p s ∧ RawEquiv s r)
      (initConcState p args code startAddr) (initRawState p args code startAddr) := by
  readBoth; apply inspectBoth; intro f get
  unfold ViewHeap.initStatic
  cases e : RawHeap.initStaticHeap p code startAddr with
  | none => exact .fail
  | some raw =>
    have ok : ViewHeap.initStatic p code startAddr = some {raw} := by
      unfold ViewHeap.initStatic; rw [e]; rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    apply (start 0 f args).thenDo
    rintro u regs ⟨deps,rfl⟩
    refine .ok ⟨⟨solo,_,SortedMap.find?_insert_same _ _ _,?_,solo.body get⟩,?_⟩
    · refine ⟨rfl,rfl,?_,fun _ => ⟨rfl,rfl⟩,ViewHeap.initStatic_consistent ok,rfl,?_,
        View.refl _,View.refl _,View.refl _,?_,?_,noControl,?_⟩
      · intro k ne; exact (SortedMap.find?_insert_ne _ _ ne).trans (SortedMap.find?_empty _)
      · intro m mem; cases mem
      · intro k; dsimp only; rw [SortedMap.find?_empty]; exact View.refl _
      · exact fun k => SortedMap.find?_empty k
      · intro a m; cases m
    · unfold RawEquiv projectRawState
      dsimp only; rw [SortedMap.find?_insert_same]; rfl

end Solo

def noRawExtern : RawExternOracle := fun _ _ _ => none

/-- A failed transition agrees on both sides. A successful one restores the full invariant. -/
inductive SoloStep (p : Prog) : StepResult → RawStepResult → Prop where
  | stuck : SoloStep p .stuck .stuck
  | ok {s r ev} : SoloState p s → RawEquiv s r → SoloStep p (.ok s ev) (.ok r)

variable {p : Prog} {ct : ProgTypes} {rt : RawProgTypes} {s : ConcState} {r : RawState}

theorem stepConc_solo_sim (types : TypesAgree ct rt) (solo : SoloState p s)
    (proj : RawEquiv s r) (running : s.status = .running) (mm : MmioOracle) (lim : Nat)
    (c : SchedChoice) (zero : c.tid = 0) :
    SoloStep p (stepConc p ct mm noExtern lim s c) (stepRaw p rt mm noRawExtern lim c.toRaw r) := by
  obtain ⟨t,get,h,safe⟩ := solo.thread
  unfold RawEquiv projectRawState at proj
  rw [get] at proj; cases proj
  obtain ⟨done,joined⟩ := h.ready running
  unfold stepConc stepRaw
  rw [zero,get,running]
  dsimp only
  rw [done,joined,h.tid]
  rw [show (Solo.project s t t.expr).status = .running by
    unfold Solo.project; dsimp only; rw [running]; rfl]
  cases eq : ct.get t.funcId with
  | none =>
    have miss := types t.funcId
    rw [eq] at miss
    unfold RawMachine.transition
    rw [show (Solo.project s t t.expr).funcId = t.funcId from rfl,miss]
    exact .stuck
  | some ft =>
    have hit := types t.funcId
    rw [eq] at hit
    have sim := Solo.transitions solo.program h safe (ft := ft) hit mm lim c
    change Solo.Both _ _ (RawMachine.transition p rt mm noRawExtern lim c.toRaw
      (Solo.project s t t.expr)) at sim
    dsimp only
    generalize Conc.transition p ft mm noExtern lim s t c = x at sim ⊢
    generalize RawMachine.transition p rt mm noRawExtern lim c.toRaw
      (Solo.project s t t.expr) = y at sim ⊢
    cases sim with
    | fail => exact .stuck
    | @ok x y eq =>
      obtain ⟨a,u,ev⟩ := x
      obtain ⟨live,ok,rfl⟩ := eq
      refine .ok ⟨solo.program,u,SortedMap.find?_insert_same _ _ _,?_,ok⟩ ?_
      · exact {live with single := fun k ne =>
          (SortedMap.find?_insert_ne _ _ ne).trans (live.single k ne)}
      · unfold RawEquiv projectRawState
        dsimp only; rw [SortedMap.find?_insert_same]; rfl

theorem stepConc_solo_independent (solo : SoloState p s) (ct mm ext lim)
    {a b : SchedChoice} (za : a.tid = 0) (zb : b.tid = 0) (same : a.toRaw = b.toRaw) :
    stepConc p ct mm ext lim s a = stepConc p ct mm ext lim s b := by
  obtain ⟨t,get,_,safe⟩ := solo.thread
  unfold stepConc
  rw [za,zb,get]
  cases s.status <;> try rfl
  dsimp only
  cases ct.get t.funcId with
  | none => rfl
  | some ft => dsimp only; rw [Solo.independent p ft mm ext lim s t safe a b same]

theorem stepRaw_solo_sim (types : TypesAgree ct rt) (solo : SoloState p s)
    (proj : RawEquiv s r) (running : s.status = .running) (mm lim) (c : RawChoice) :
    SoloStep p (stepConc p ct mm noExtern lim s c.toSolo) (stepRaw p rt mm noRawExtern lim c r) :=
  stepConc_solo_sim types solo proj running mm lim c.toSolo rfl

theorem stepConc_admissible_sim (types : TypesAgree ct rt) (solo : SoloState p s)
    (proj : RawEquiv s r) (mm lim) {c} (a : AdmissibleChoice p s c) :
    SoloStep p (stepConc p ct mm noExtern lim s c) (stepRaw p rt mm noRawExtern lim c.toRaw r) :=
  stepConc_solo_sim types solo proj a.1 mm lim c (solo.unique_tid a)

theorem RawEquiv.status (h : RawEquiv s r) : r.status = s.status.toRaw := by
  unfold RawEquiv projectRawState at h
  cases e : s.threads.find? 0 <;> rw [e] at h <;> cases h
  rfl

theorem runSteps_solo_sim (types : TypesAgree ct rt) (solo : SoloState p s)
    (proj : RawEquiv s r) (mm lim) (cs : List SchedChoice) (zero : ∀ c ∈ cs, c.tid = 0) :
    RawEquiv (runSteps p ct mm noExtern lim s cs)
      (runRaw p rt mm noRawExtern lim (cs.map SchedChoice.toRaw) r) := by
  induction cs generalizing s r with
  | nil => exact proj
  | cons c cs ih =>
    rw [runSteps,List.map_cons,runRaw,proj.status]
    cases st : s.status <;> try exact proj
    have sim := stepConc_solo_sim types solo proj st mm lim c (zero c (.head _))
    generalize stepConc p ct mm noExtern lim s c = x at sim ⊢
    generalize stepRaw p rt mm noRawExtern lim c.toRaw r = y at sim ⊢
    cases sim with
    | ok inv eq => exact ih inv eq fun a m => zero a (.tail _ m)
    | stuck =>
      obtain ⟨t,get,_⟩ := solo.thread
      unfold RawEquiv projectRawState at proj ⊢
      rw [get] at proj; cases proj
      dsimp only; rw [get]; rfl

def ConcOutcome.toRaw : ConcOutcome → RawOutcome
  | .halted vs io mmio => .halted vs io mmio
  | .exited code io mmio => .exited code io mmio
  | .trapped io mmio => .trapped io mmio
  | .stuck => .stuck

def RawOutcome.toConc : RawOutcome → ConcOutcome
  | .halted vs io mmio => .halted vs io mmio
  | .exited code io mmio => .exited code io mmio
  | .trapped io mmio => .trapped io mmio
  | .stuck => .stuck

private theorem mapped {α β : Type} {x : Option α} {f : α → β} {y}
    (e : x.map f = some y) : ∃ a, x = some a ∧ f a = y := by
  cases x with
  | none => cases e
  | some a => cases e; exact ⟨a,rfl,rfl⟩

private theorem liftZero (cs : List RawChoice) : ∀ c ∈ cs.map RawChoice.toSolo, c.tid = 0 := by
  induction cs with
  | nil => intro c m; cases m
  | cons x xs ih =>
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · exact ih c m

theorem RawEquiv.outcome (h : RawEquiv s r) :
    r.outcome? = s.outcome.map ConcOutcome.toRaw := by
  unfold RawEquiv projectRawState at h
  obtain ⟨t,get,rfl⟩ := mapped h
  unfold RawState.outcome? Solo.project ConcState.outcome
  dsimp only; cases s.status <;> rfl

theorem RawEquiv.outcome_iff (h : RawEquiv s r) (o : RawOutcome) :
    s.outcome = some o.toConc ↔ r.outcome? = some o := by
  rw [h.outcome]
  constructor
  · intro eq; rw [eq]; cases o <;> rfl
  · intro eq
    obtain ⟨a,get,rfl⟩ := mapped eq
    cases a <;> exact get

theorem runRaw_solo_sim (types : TypesAgree ct rt) (solo : SoloState p s)
    (proj : RawEquiv s r) (mm lim) (cs : List RawChoice) :
    RawEquiv (runSteps p ct mm noExtern lim s (cs.map RawChoice.toSolo))
      (runRaw p rt mm noRawExtern lim cs r) := by
  have sim := runSteps_solo_sim types solo proj mm lim (cs.map RawChoice.toSolo)
    (liftZero cs)
  have eq : (cs.map RawChoice.toSolo).map SchedChoice.toRaw = cs := by
    clear sim
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons,List.map_cons,ih]; rfl
  rw [eq] at sim
  exact sim

/-- Projection of every prefix gives the deterministic raw trace, including
the empty prefix and repeated terminal states. -/
theorem rawTrace_solo_sim (types : TypesAgree ct rt) (solo : SoloState p s)
    (proj : RawEquiv s r) (mm lim) (cs : List SchedChoice) (zero : ∀ c ∈ cs, c.tid = 0)
    {trace out} :
    RawTrace p rt mm noRawExtern lim (cs.map SchedChoice.toRaw) r trace out ↔
      (List.range (cs.length+1)).mapM
        (fun n => projectRawState (runSteps p ct mm noExtern lim s (cs.take n))) = some trace ∧
      out = (runSteps p ct mm noExtern lim s cs).outcome.map ConcOutcome.toRaw := by
  have prefixEq (n : Nat) :
      projectRawState (runSteps p ct mm noExtern lim s (cs.take n)) =
        some (runRaw p rt mm noRawExtern lim ((cs.map SchedChoice.toRaw).take n) r) := by
    have take : (cs.map SchedChoice.toRaw).take n = (cs.take n).map SchedChoice.toRaw := by
      clear zero
      induction cs generalizing n with
      | nil => cases n <;> rfl
      | cons c cs ih => cases n with
        | zero => rfl
        | succ n => exact congrArg (c.toRaw :: ·) (ih n)
    rw [take]
    exact runSteps_solo_sim types solo proj mm lim _ fun c m => zero c (List.mem_of_mem_take m)
  have samples (ns : List Nat) :
      ns.mapM (fun n => projectRawState (runSteps p ct mm noExtern lim s (cs.take n))) =
        some (ns.map fun n => runRaw p rt mm noRawExtern lim ((cs.map SchedChoice.toRaw).take n) r) := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [Verify.mapM_cons,prefixEq]
      dsimp only [Option.bind_eq_bind,Option.bind_some]; rw [ih]; rfl
  unfold RawTrace
  rw [samples, List.length_map, (runSteps_solo_sim types solo proj mm lim cs zero).outcome]
  exact and_congr (Iff.intro (fun e => congrArg some e.symm) (fun e => (Option.some.inj e).symm)) Iff.rfl

theorem init_solo_sim (solo : Solo.Program p) {args code start}
    (ic : initConcState p args code start = some s)
    (ir : initRawState p args code start = some r) : SoloState p s ∧ RawEquiv s r := by
  have init := Solo.init solo args code start
  rw [ic,ir] at init
  cases init with | ok pair => exact pair

/-- Headline theorem 3b. The allocation schedule is shared. A failed
instruction on thread zero is observable as stuck on both sides. -/
theorem conc_solo_collapse (solo : Solo.Program p)
    (hc : collectProgTypes p = some ct) (hr : RawProgTypes.build p = some rt)
    {args code start} (ic : initConcState p args code start = some s)
    (ir : initRawState p args code start = some r)
    (mm : MmioOracle) (lim : Nat) (o : RawOutcome) :
    (∃ cs : List SchedChoice, (∀ c ∈ cs, c.tid = 0) ∧
      (runSteps p ct mm noExtern lim s cs).outcome = some o.toConc) ↔
    (∃ cs : List RawChoice, (runRaw p rt mm noRawExtern lim cs r).outcome? = some o) := by
  have types := collectRawProgTypes_agree hc hr
  obtain ⟨inv,proj⟩ := init_solo_sim solo ic ir
  constructor
  · rintro ⟨cs,z,e⟩
    exact ⟨_,((runSteps_solo_sim types inv proj mm lim cs z).outcome_iff o).mp e⟩
  · rintro ⟨cs,e⟩
    exact ⟨cs.map RawChoice.toSolo,liftZero cs,
      ((runRaw_solo_sim types inv proj mm lim cs).outcome_iff o).mpr e⟩

end LambekSpec

