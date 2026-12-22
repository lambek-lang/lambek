import LambekBackend.AArch64Spec
import LambekBackend.PhysMachine

/-! ARMv8 scalar memory fragment. Histories are newest first, with one
naturally aligned, fixed-size cell per location. A timestamp denotes a cut
of the history. Projection to a particular address takes the newest write
to that cell in the cut. In particular a newer unrelated event never makes
an unchanged cell unreadable. -/
namespace LambekBackend
open LambekSpec

structure A64Msg where
  id : Nat
  addr : PhysAddr
  val : UInt64
  relView : Nat
  size : A64MemSize := .x64
deriving DecidableEq, Repr

abbrev RegDep := List Nat
abbrev A64Pool := List A64Msg

/-- Dependency joins are set unions, including when both operands alias. -/
def RegDep.join (xs ys : RegDep) : RegDep :=
  ys.foldl (fun ds id => ds.insert id) xs

structure A64Thread where
  tid : Nat
  code : List A64Instr := []
  pc : Nat := 0
  gprs : A64Reg → UInt64 := fun _ => 0
  regDeps : A64Reg → RegDep := fun _ => []
  sp : UInt64 := 0
  spDeps : RegDep := []
  view : Nat := 0
  coh : PhysAddr → Nat := fun _ => 0
  acqView : Nat := 0
  loadView : Nat := 0
  storeView : Nat := 0
  excl : Option (PhysAddr × Nat) := none

structure A64State where
  pool : A64Pool
  threads : List A64Thread

namespace A64Pool

def clock : A64Pool → Nat
  | [] => 0
  | m :: _ => m.id

def latest (p : A64Pool) (a : PhysAddr) : Option A64Msg :=
  p.find? fun m => m.addr == a

def project (p : A64Pool) (a : PhysAddr) (cut : Nat) : Nat :=
  ((p.find? fun m => m.addr == a && decide (m.id ≤ cut)).map A64Msg.id).getD 0

/-- Syntactic provenance names source writes. Only their published cuts
flow along a dependency. A plain read does not acquire for other registers. -/
def depView (p : A64Pool) (deps : RegDep) (a : PhysAddr) : Nat :=
  let cut := p.foldl (fun n m => if deps.contains m.id then max n m.relView else n) 0
  p.project a cut

end A64Pool

namespace A64Thread

def val (t : A64Thread) : A64ValReg → UInt64
  | .reg r => t.gprs r
  | .xzr => 0

def deps (t : A64Thread) : A64ValReg → RegDep
  | .reg r => t.regDeps r
  | .xzr => []

def base (t : A64Thread) : A64BaseReg → UInt64
  | .reg r => t.gprs r
  | .sp => t.sp

def baseDeps (t : A64Thread) : A64BaseReg → RegDep
  | .reg r => t.regDeps r
  | .sp => t.spDeps

def put (t : A64Thread) (dst : A64ValReg) (v : UInt64) (ds : RegDep) : A64Thread :=
  match dst with
  | .xzr => t
  | .reg r => { t with
      gprs := fun x => if x = r then v else t.gprs x
      regDeps := fun x => if x = r then ds else t.regDeps x }

def invalidate (t : A64Thread) (a : PhysAddr) : A64Thread :=
  match t.excl with
  | some (b,_) => if b = a then { t with excl := none } else t
  | none => t

def floor (t : A64Thread) (p : A64Pool) (a : PhysAddr) (ds : RegDep) : Nat :=
  max (max (t.coh a) (p.depView ds a)) (p.project a t.acqView)

def see (t : A64Thread) (m : A64Msg) : A64Thread :=
  { t with
    view := max t.view m.id
    coh := fun a => if a = m.addr then m.id else t.coh a }

def receive (t : A64Thread) (m : A64Msg) (dst : A64ValReg) (acquire exclusive : Bool)
    (ds : RegDep) :
    A64Thread :=
  let u := (t.see m).put dst m.val (ds.insert m.id)
  { u with
    loadView := max t.loadView m.relView
    acqView := if acquire then max t.acqView m.relView else t.acqView
    view := if acquire then max u.view m.relView else u.view
    excl := if exclusive then some (m.addr,m.id) else t.excl }

def barrier (t : A64Thread) (p : A64Pool) : DmbOpt → A64Thread
  | .ishld => { t with view := max t.view t.loadView, acqView := max t.acqView t.loadView }
  | .ishst => { t with storeView := t.view }
  | .ish | .sy =>
    let cut := max t.view p.clock
    { t with view := cut, acqView := cut, storeView := cut }

end A64Thread

/-- A local instruction can publish at most one message. -/
structure A64Effect where
  thread : A64Thread
  write : Option A64Msg := none

def A64Effect.history (e : A64Effect) (p : A64Pool) : A64Pool :=
  match e.write with
  | none => p
  | some m => m :: p

def A64Effect.notify (e : A64Effect) (t : A64Thread) : A64Thread :=
  match e.write with
  | none => t
  | some m => t.invalidate m.addr

def a64Value (sz : A64MemSize) (v : UInt64) : UInt64 :=
  UInt64.ofNat (v.toNat % 2^(8 * sz.bytes))

def a64Publish (p : A64Pool) (t : A64Thread) (a : PhysAddr) (sz : A64MemSize)
    (v : UInt64) (release : Bool) : A64Effect :=
  let m : A64Msg := ⟨p.clock + 1, a, a64Value sz v, if release then t.view else t.storeView, sz⟩
  ⟨(t.invalidate a).see m, some m⟩

def a64Reserved (p : A64Pool) (t : A64Thread) (a : PhysAddr) (sz : A64MemSize) : Bool :=
  match p.latest a with
  | none => false
  | some m => decide (m.size = sz ∧ t.excl = some (a,m.id))

def a64Stxr (p : A64Pool) (t : A64Thread) (a : PhysAddr) (sz : A64MemSize)
    (rs : A64ValReg) (v : UInt64) (release : Bool) : A64Effect :=
  let u := { t with excl := none }
  if a64Reserved p t a sz then a64Publish p (u.put rs 0 []) a sz v release
  else ⟨u.put rs 1 [],none⟩

private def a64LoadFrom (p : A64Pool) (t : A64Thread) (a : PhysAddr) (ds : RegDep)
    (sz : A64MemSize) (rt : A64ValReg) (acquire exclusive : Bool) (m : A64Msg) :
    Option A64Effect :=
  if m.addr = a ∧ m.size = sz ∧ t.floor p a ds ≤ m.id ∧
      (exclusive = true → p.latest a = some m) then
    some ⟨t.receive m rt acquire exclusive ds,none⟩
  else none

/-- The nondeterministic read-from choice ranges over actual pool members. -/
def a64Loads (p : A64Pool) (t : A64Thread) (a : PhysAddr) (ds : RegDep)
    (sz : A64MemSize) (rt : A64ValReg) (acquire exclusive : Bool) : List A64Effect :=
  p.filterMap (a64LoadFrom p t a ds sz rt acquire exclusive)

private def narrow (w : A64Width) (v : UInt64) : UInt64 :=
  if w = .w32 then a64Value .w32 v else v

/-- The memory fragment includes integer address formation. Dependencies
follow source operands even when the arithmetic result is constant. -/
def a64Exec (p : A64Pool) (t : A64Thread) (i : A64Instr) : List A64Effect :=
  let next := { t with pc := t.pc + 1 }
  let load := fun sz dst rn off ds acq excl =>
    let a := (t.base rn + off).toNat
    a64Loads p next a ((t.baseDeps rn).join ds) sz dst acq excl
  let store := fun sz src rn off rel =>
    [a64Publish p next (t.base rn + off).toNat sz (t.val src) rel]
  match i with
  | .ldrUoff sz dst rn k => load sz dst rn (UInt64.ofNat (sz.bytes*k)) [] false false
  | .strUoff sz src rn k => store sz src rn (UInt64.ofNat (sz.bytes*k)) false
  | .ldrReg sz dst rn rm => load sz dst rn (t.val rm) (t.deps rm) false false
  | .strReg sz src rn rm => store sz src rn (t.val rm) false
  | .ldur sz dst rn off =>
    a64Loads p next (addDisp (t.base rn).toNat off).toNat (t.baseDeps rn) sz dst false false
  | .stur sz src rn off =>
    [a64Publish p next (addDisp (t.base rn).toNat off).toNat sz (t.val src) false]
  | .ldar sz dst rn => load sz dst rn 0 [] true false
  | .stlr sz src rn => store sz src rn 0 true
  | .ldxr sz acq dst rn => a64Loads p next (t.base rn).toNat (t.baseDeps rn) sz dst acq true
  | .stxr sz rel rs src rn => [a64Stxr p next (t.base rn).toNat sz rs (t.val src) rel]
  | .dmb opt => [⟨next.barrier p opt,none⟩]
  | .addReg w d l r | .subReg w d l r | .eorReg w d l r | .andReg w d l r | .orrReg w d l r =>
    let x := t.val l
    let y := t.val r
    let v := match i with
      | .addReg .. => x + y
      | .subReg .. => x - y
      | .eorReg .. => UInt64.ofNat (x.toNat ^^^ y.toNat)
      | .andReg .. => UInt64.ofNat (x.toNat &&& y.toNat)
      | _ => UInt64.ofNat (x.toNat ||| y.toNat)
    [⟨next.put d (narrow w v) ((t.deps l).join (t.deps r)), none⟩]
  | .addImm w d rn k shift | .subImm w d rn k shift =>
    let n := UInt64.ofNat (if shift then k*4096 else k)
    let v := narrow w (match i with | .addImm .. => t.base rn + n | _ => t.base rn - n)
    let u := match d with
      | .sp => { next with sp := v, spDeps := t.baseDeps rn }
      | .reg r => next.put (.reg r) v (t.baseDeps rn)
    [⟨u,none⟩]
  | .movz w d k hw => [⟨next.put d (narrow w (UInt64.ofNat (k <<< (16*hw)))) [],none⟩]
  | .nop | .yield => [⟨next,none⟩]
  | _ => []

def A64State.install (s : A64State) (tid : Nat) (e : A64Effect) : A64State :=
  ⟨e.history s.pool, s.threads.map fun t => if t.tid = tid then e.thread else e.notify t⟩

def A64State.moves (s : A64State) : List A64State :=
  s.threads.flatMap fun t =>
    match t.code[t.pc]? with
    | none => []
    | some i => (a64Exec s.pool t i).map (s.install t.tid)

def A64Step (s u : A64State) : Prop := u ∈ s.moves

inductive A64Steps : A64State → A64State → Prop where
  | refl (s) : A64Steps s s
  | cons {s u v} : A64Step s u → A64Steps u v → A64Steps s v

/-- No valid read-from edge lies below either local coherence or the
published cut carried by the syntactic address operands. -/
theorem a64_load_floor {p : A64Pool} {t : A64Thread} {a : PhysAddr} {ds : RegDep}
    {sz : A64MemSize} {rt : A64ValReg} {acq excl : Bool} {e : A64Effect}
    (h : e ∈ a64Loads p t a ds sz rt acq excl) :
    ∃ m ∈ p, m.addr = a ∧ max (t.coh a) (p.depView ds a) ≤ m.id ∧
      m.size = sz ∧ (excl = true → p.latest a = some m) ∧
      e = ⟨t.receive m rt acq excl ds,none⟩ := by
  let f := a64LoadFrom p t a ds sz rt acq excl
  have source : ∀ xs : List A64Msg, e ∈ xs.filterMap f → ∃ m ∈ xs, f m = some e := by
    intro xs
    induction xs with
    | nil => intro mem; cases mem
    | cons m ms ih =>
      rw [List.filterMap_cons]
      cases eq : f m with
      | none =>
        intro mem
        obtain ⟨b,mb,fb⟩ := ih mem
        exact ⟨b,.tail _ mb,fb⟩
      | some v =>
        intro mem
        cases mem with
        | head => exact ⟨m,.head _,eq⟩
        | tail _ rest =>
          obtain ⟨b,mb,fb⟩ := ih rest
          exact ⟨b,.tail _ mb,fb⟩
  obtain ⟨m,mem,hit⟩ := source p h
  unfold f a64LoadFrom at hit
  split at hit
  · rename_i ok
    exact ⟨m,mem,ok.1,Nat.le_trans (Nat.le_max_left _ _) ok.2.2.1,
      ok.2.1,ok.2.2.2,(Option.some.inj hit).symm⟩
  · cases hit

/-- Every exclusive instruction edge establishes the reservation checked
by the subsequent store. The load itself publishes nothing. -/
theorem a64_ldxr_reserves {p : A64Pool} {t : A64Thread} {sz : A64MemSize}
    {rt : A64ValReg} {rn : A64BaseReg} {acq : Bool} {e : A64Effect}
    (h : e ∈ a64Exec p t (.ldxr sz acq rt rn)) :
    e.write = none ∧ a64Reserved p e.thread (t.base rn).toNat sz = true := by
  change e ∈ a64Loads p { t with pc := t.pc + 1 } (t.base rn).toNat
    (t.baseDeps rn) sz rt acq true at h
  obtain ⟨m,_,addr,_,width,last,rfl⟩ := a64_load_floor h
  refine ⟨rfl,?_⟩
  rw [a64Reserved,last rfl]
  apply decide_eq_true
  exact ⟨width,congrArg (fun a => some (a,m.id)) addr⟩

theorem a64_invalidate_matching (t : A64Thread) (a : PhysAddr) (id : Nat)
    (h : t.excl = some (a,id)) :
    (t.invalidate a).excl = none := by
  simp only [A64Thread.invalidate, h, ite_true]

/-- A conflicting publication clears the remote monitor. The failed
exclusive store must leave the entire history unchanged. -/
theorem a64_stxr_invalidated (p : A64Pool) (t : A64Thread) (a : PhysAddr) (id : Nat)
    (reserved : t.excl = some (a,id)) (writer : A64Thread) (sz : A64MemSize)
    (other desired : UInt64) (rs : A64Reg) (rel : Bool) :
    let w := a64Publish p writer a sz other rel
    let e := a64Stxr (w.history p) (w.notify t) a sz (.reg rs) desired rel
    e.thread.gprs rs = 1 ∧ e.thread.excl = none ∧ e.history (w.history p) = w.history p := by
  let w := a64Publish p writer a sz other rel
  have clear : (w.notify t).excl = none := a64_invalidate_matching t a id reserved
  have failed : a64Reserved (w.history p) (w.notify t) a sz ≠ true := by
    unfold a64Reserved
    split
    · intro bad; cases bad
    · intro ok
      have eq := (of_decide_eq_true ok).2
      rw [clear] at eq
      cases eq
  dsimp only
  unfold a64Stxr
  rw [ite_eq_right failed]
  have status (s : A64Thread) : (s.put (.reg rs) 1 []).gprs rs = 1 := by
    simp only [A64Thread.put,ite_true]
  exact ⟨status { w.notify t with excl := none },rfl,rfl⟩

/-- Successful compare arm of an exclusive loop. The load returns the
compared word. The store is one publication when the version still matches,
and a failed attempt contributes no message, even on a same-value rewrite. -/
theorem a64_llsc_atomic_cas_progress (p : A64Pool) (t : A64Thread) (m : A64Msg)
    (rt rs : A64Reg) (ds : RegDep) (desired : UInt64) (acq rel : Bool)
    (latest : p.latest m.addr = some m) :
    let u := t.receive m (.reg rt) acq true ds
    let win := a64Stxr p u m.addr m.size (.reg rs) desired rel
    u.gprs rt = m.val ∧ u.excl = some (m.addr,m.id) ∧
    win.thread.gprs rs = 0 ∧ win.thread.excl = none ∧
    win.history p = ⟨p.clock + 1,m.addr,a64Value m.size desired,
      if rel then u.view else u.storeView,m.size⟩ :: p ∧
    ∀ q : A64Pool, ∀ n : A64Msg, q.latest m.addr = some n → n.id ≠ m.id →
      let lose := a64Stxr q u m.addr m.size (.reg rs) desired rel
      lose.thread.gprs rs = 1 ∧ lose.thread.excl = none ∧ lose.history q = q := by
  let u := t.receive m (.reg rt) acq true ds
  have monitor : u.excl = some (m.addr,m.id) := rfl
  have reserved : a64Reserved p u m.addr m.size = true := by
    simp only [a64Reserved,latest,monitor,decide_true, and_self]
  have put (s : A64Thread) (r : A64Reg) (v : UInt64) (ds : RegDep) :
      (s.put (.reg r) v ds).gprs r = v := by simp only [A64Thread.put,ite_true]
  dsimp only
  refine ⟨put (t.see m) rt m.val (ds.insert m.id),monitor,?_,?_,?_,?_⟩
  · unfold a64Stxr
    rw [ite_eq_left reserved]
    exact put { u with excl := none } rs 0 []
  · unfold a64Stxr
    rw [ite_eq_left reserved]
    rfl
  · unfold a64Stxr
    rw [ite_eq_left reserved]
    rfl
  · intro q n last changed
    have failed : a64Reserved q u m.addr m.size ≠ true := by
      intro ok
      rw [a64Reserved,last] at ok
      have eq := (of_decide_eq_true ok).2
      rw [monitor] at eq
      exact changed (congrArg Prod.snd (Option.some.inj eq.symm))
    unfold a64Stxr
    rw [ite_eq_right failed]
    exact ⟨put { u with excl := none } rs 1 [],rfl,rfl⟩

namespace A64Litmus

def initial (release dependent : Bool) : A64State :=
  let store := if release then A64Instr.stlr .x64 (.reg .x3) (.reg .x1)
    else .strUoff .x64 (.reg .x3) (.reg .x1) 0
  let writer : A64Thread := {
    tid := 0
    code := [.strUoff .x64 (.reg .x2) (.reg .x0) 0, store]
    gprs := fun r => match r with
      | .x0 => 8 | .x1 => 16 | .x2 => 42 | .x3 => if dependent then 8 else 1 | _ => 0 }
  let reader : A64Thread := {
    tid := 1
    code := [.ldrUoff .x64 (.reg .x4) (.reg .x1) 0,
      .ldrUoff .x64 (.reg .x5) (.reg (if dependent then .x4 else .x0)) 0]
    gprs := fun r => match r with | .x0 => 8 | .x1 => 16 | _ => 0 }
  ⟨[⟨2,16,0,0,.x64⟩,⟨1,8,0,0,.x64⟩], [writer,reader]⟩

def safe : Nat → A64State → Bool
  | 0, s => ok s && s.moves.isEmpty
  | n+1, s => ok s && s.moves.all (safe n)
where
  ok (s : A64State) : Bool :=
    match s.threads with
    | [_,r] => decide (r.pc = 2 → r.gprs .x4 = 8 → r.gprs .x5 = 42)
    | _ => false

private theorem all_ok {α : Type} {xs : List α} {f : α → Bool}
    (h : xs.all f = true) (x : α) (mem : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases mem with
    | head => exact h.1
    | tail _ rest => exact ih h.2 rest

theorem safe_sound {s u : A64State} {n : Nat}
    (safeAt : safe n s = true) (steps : A64Steps s u) : safe.ok u = true := by
  induction steps generalizing n with
  | refl => cases n <;> exact (Bool.and_eq_true _ _ |>.mp safeAt).1
  | @cons s v u step _ ih =>
    cases n with
    | zero =>
      have empty := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp safeAt).2
      unfold A64Step at step
      rw [empty] at step
      cases step
    | succ n => exact ih (n := n) (all_ok (Bool.and_eq_true _ _ |>.mp safeAt).2 v step)

/-- Choose one edge at each step, including the read-from alternatives. -/
def path (s : A64State) : List Nat → Option A64State
  | [] => some s
  | i :: is => do
    let v ← s.moves[i]?
    path v is

theorem path_sound {s u : A64State} {is : List Nat} (h : path s is = some u) : A64Steps s u := by
  induction is generalizing s with
  | nil => cases h; exact .refl _
  | cons i is ih =>
    rw [path] at h
    obtain ⟨v,edge,rest⟩ := option_bind_some h
    exact .cons (List.mem_of_getElem? edge) (ih rest)

def outcome (s : A64State) : Option (Nat × UInt64 × UInt64) :=
  match s.threads with
  | [_,r] => some (r.pc,r.gprs .x4,r.gprs .x5)
  | _ => none

end A64Litmus

theorem a64_mp_relaxed_allows_stale :
    ∃ s, A64Steps (A64Litmus.initial false false) s ∧
      ∃ l r, s.threads = [l,r] ∧ r.pc = 2 ∧ r.gprs .x4 = 1 ∧ r.gprs .x5 = 0 := by
  have h : (A64Litmus.path (A64Litmus.initial false false) [0,0,0,1] >>= A64Litmus.outcome) =
      some (2,1,0) := by decide +kernel
  obtain ⟨s,run,ok⟩ := option_bind_some h
  refine ⟨s,A64Litmus.path_sound run,?_⟩
  unfold A64Litmus.outcome at ok
  split at ok
  · rename_i l r eq
    have parts := Option.some.inj ok
    simp only [Prod.mk.injEq] at parts
    exact ⟨l,r,eq,parts⟩
  · cases ok

theorem a64_mp_stlr_regdep_forbids_stale {s : A64State}
    (steps : A64Steps (A64Litmus.initial true true) s)
    {l r : A64Thread} (eq : s.threads = [l,r]) (done : r.pc = 2) (ptr : r.gprs .x4 = 8) :
    r.gprs .x5 = 42 := by
  have ok := A64Litmus.safe_sound (n := 4) (by decide) steps
  rw [A64Litmus.safe.ok, eq] at ok
  exact of_decide_eq_true ok done ptr

end LambekBackend
