import LambekX86Proof.ValFlatProof

/-! A choice made by Linux is known only at the allocation attempt. A cut
commits just the consumed part of the choice stream. Every extension must
replay the prefix, so an infinite branch yields one fixed MSSA execution. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

abbrev Stream := Nat → RawChoice

def install (s : MSSAState) (cs : Stream) : MSSAState := {s with choices := cs}

def Agrees (s : MSSAState) (cs : Stream) : Prop :=
  ∀ k, k < s.attempts → cs k = s.choices k

abbrev machine (m : MSSAProg) : MSSAMachine := ⟨m,WordWidth.w64.maxAddr⟩

/-- Edges point from the successor to its predecessor for accessibility. -/
structure Edge (m : MSSAProg) (t s : MSSAState) : Prop where
  mono : s.attempts ≤ t.attempts
  keep : Agrees s t.choices
  replay : ∀ cs, Agrees t cs → MSSAStep (machine m) (install s cs) (install t cs)

def Reached (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (s : MSSAState) : Prop :=
  ∀ cs, Agrees s cs → ∃ src, Initial view l m base src ∧
    MSSAStar (machine m) src (install s cs)

variable {m : MSSAProg} {view : ElfView} {l : FlatLayout} {base : Nat}
  {s t : MSSAState} {cs : Stream}

theorem Edge.back (e : Edge m t s) (h : Agrees t cs) : Agrees s cs :=
  fun k lt => (h k (Nat.lt_of_lt_of_le lt e.mono)).trans (e.keep k lt)

theorem Reached.initial (init : Initial view l m base s) : Reached view l m base s := by
  obtain ⟨choices,eq⟩ := init
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨_,ok,_,fn,_,heap,_,regs,rfl⟩ := eq
  intro cs _
  refine ⟨_,⟨cs,?_⟩,.refl _⟩
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨_,ok,_,fn,_,heap,_,regs,rfl⟩

theorem Reached.step (path : Reached view l m base s) (e : Edge m t s) :
    Reached view l m base t := by
  intro cs ext
  obtain ⟨src,init,star⟩ := path cs (e.back ext)
  exact ⟨src,init,mssaStar_trans star (.cons (e.replay cs ext) (.refl _))⟩

theorem Reached.fixed (path : Reached view l m base s) :
    ∃ src, Initial view l m base src ∧ MSSAStar (machine m) src s :=
  path s.choices (fun _ _ => rfl)

theorem Reached.progress (path : Reached view l m base s) (safe : Safe view l m base)
    (live : s.status = .running) (ok : MSSAPlacementOK s) :
    s.expr ≠ .trap ∧ ∃ t, MSSAStep (machine m) s t := by
  obtain ⟨src,init,star⟩ := path.fixed
  exact safe.2 src init s star live ok

private theorem compatible {f : Nat → MSSAState} (steps : ∀ i, Edge m (f (i+1)) (f i))
    {i j : Nat} (le : i ≤ j) :
    (f i).attempts ≤ (f j).attempts ∧ Agrees (f i) (f j).choices := by
  induction le with
  | refl => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | step h ih =>
    exact ⟨Nat.le_trans ih.1 (steps _).mono,fun k lt =>
      ((steps _).keep k (Nat.lt_of_lt_of_le lt ih.1)).trans (ih.2 k lt)⟩

/-- No unboundedness assumption on the number of allocations. A branch
may also diverge after using only a finite number of choices. -/
theorem streamOfPath (f : Nat → MSSAState) (steps : ∀ i, Edge m (f (i+1)) (f i)) :
    ∃ cs, ∀ i, Agrees (f i) cs := by
  have pick (k : Nat) : ∃ c, ∀ i, k < (f i).attempts → c = (f i).choices k := by
    by_cases h : ∃ j, k < (f j).attempts
    · obtain ⟨j,hj⟩ := h
      refine ⟨(f j).choices k,fun i hi => ?_⟩
      rcases Nat.le_total i j with le|le
      · exact (compatible steps le).2 k hi
      · exact ((compatible steps le).2 k hj).symm
    exact ⟨{},fun i hi => False.elim (h ⟨i,hi⟩)⟩
  exact ⟨fun k => (pick k).choose,fun i k lt => (pick k).choose_spec i lt⟩

private theorem noInfinite {a : MSSAMachine} (path : MSSAStar a s t)
    (finite : ∀ f, ¬ MSSAInfinite a s f) : ∀ f, ¬ MSSAInfinite a t f := by
  induction path with
  | refl => exact finite
  | @cons s u t step _ ih =>
    apply ih
    intro f inf
    refine finite (fun n => match n with | 0 => s | k+1 => f k) ⟨rfl,?_⟩
    intro n
    cases n with
    | zero => change MSSAStep a s (f 0); rw [inf.1]; exact step
    | succ n => exact inf.2 n

theorem Reached.accessible (path : Reached view l m base s)
    (term : Terminates view l m base) : Acc (Edge m) s := by
  apply Classical.byContradiction
  intro bad
  let S := {u // ¬Acc (Edge m) u}
  have next (u : S) : ∃ w : S, Edge m w.val u.val := by
    apply Classical.byContradiction
    intro none
    exact u.property (.intro _ fun w e => Classical.byContradiction fun h => none ⟨⟨w,h⟩,e⟩)
  let chain : Nat → S := Nat.rec ⟨s,bad⟩ fun _ u => (next u).choose
  let f := fun i => (chain i).val
  have steps (i) : Edge m (f (i+1)) (f i) := (next (chain i)).choose_spec
  obtain ⟨cs,ext⟩ := streamOfPath f steps
  obtain ⟨src,init,star⟩ := path cs (ext 0)
  exact noInfinite star (term src init) (fun i => install (f i) cs)
    ⟨rfl,fun i => (steps i).replay cs (ext (i+1))⟩

abbrev Progress (m : MSSAProg) := Relation.TransGen (Edge m)

theorem Reached.down (path : Reached view l m base s)
    (term : Terminates view l m base) : Acc (Progress m) s :=
  (path.accessible term).transGen

end LambekX86Proof.Flat.Stitch
