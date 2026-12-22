import LambekX86Proof.ValMachScratch

/-! A sequence of simultaneous SSA definitions inside one source step.
Intermediate states need no progress witness. Source safety is recovered
only at the next actual program point. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s : MSSAState} {r b out : RawState}
  {c t u : Ctx} {x y z : Verify.Ctx} {v : Values}

def RawRange (r : RawState) (low : Nat) :=
  ∀ i a, r.regs.find? i = some a → i < low

theorem RawRange.put {low d v} (h : RawRange r low) (lt : d < low) :
    RawRange (RawMachine.put r d v) low := by
  intro i val hit
  by_cases eq : i = d
  · exact eq.symm ▸ lt
  rw [RawMachine.put,SortedMap.find?_insert_ne _ _ eq] at hit
  exact h i val hit

structure Local (a : MSSAMachine) (r : RawState) (s : MSSAState) (c : Ctx) (x : Verify.Ctx) (low high : Nat) : Prop where
  aliases : Aliases c r
  bound : Bound c x
  words : ∃ v, WordEnv r v
  routed : Routed x c r s.toMSSACore
  supply : Supply a s c r x low high

theorem Prefix.localState {p types low} (h : Prefix p types a r s c x) (le : x.vs.size ≤ low) :
    Local a r s c x low low := by
  refine ⟨h.aliases,h.bound,h.words,h.routed,le,Nat.le_refl _,?_⟩
  intro v hv
  obtain ⟨num,block,av⟩ := h.equations v hv
  exact ⟨v,.refl ..,h.tracked v hv,⟨num,block⟩,av⟩

structure Batch (x : Verify.Ctx) (c : Ctx) (r : RawState)
    (y : Verify.Ctx) (t : Ctx) (out : RawState) : Prop where
  same : SameSite c t
  tag : marks t = marks c
  frames : t.frames = c.frames
  cap : Captures x c r y t out
  state : {out with regs := r.regs} = r
  range : ∀ {low}, y.vs.size ≤ low → RawRange r low → RawRange out low
  run : ∀ {a s low high}, y.vs.size ≤ low → Local a r s c x low high → Local a out s t y low high

theorem Batch.grow (r : RawState) (c : Ctx) (le : x.vs.size ≤ y.vs.size) :
    Batch x c r y c r := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,⟨rfl,le,fun _ _ => rfl,.refl _,fun _ h => h⟩,rfl,fun _ h => h,?_⟩
  intro a s low high bound h
  exact ⟨h.aliases,h.bound.change rfl le,h.words,h.routed.change le (fun _ _ => rfl) rfl rfl rfl rfl,h.supply.grow le bound⟩

theorem Batch.trans (left : Batch x c r y t b) (right : Batch y t b z u out) :
    Batch x c r z u out := by
  have eq := congrArg (fun w : RawState => {w with regs := r.regs}) right.state
  exact ⟨⟨right.same.ft.trans left.same.ft,right.same.fid.trans left.same.fid,
      right.same.path.trans left.same.path,right.same.plan.trans left.same.plan,
      right.same.image.trans left.same.image⟩,
    right.tag.trans left.tag,right.frames.trans left.frames,left.cap.trans right.cap,eq.trans left.state,
    fun lim old => right.range lim (left.range (Nat.le_trans right.cap.grows lim) old),
    fun lim old => right.run lim (left.run (Nat.le_trans right.cap.grows lim) old)⟩

def frontier (n : Nat) : Verify.Ctx := {vs := Array.replicate n none}

theorem frontier_size (n) : (frontier n).vs.size = n := by simp [frontier]

theorem Batch.proof {d} (fresh : x.vs.size ≤ d) (le : d < y.vs.size)
    (zero : c.runtime d = false) : Batch x c r y c (RawMachine.put r d .zeroSlot) := by
  apply (Batch.grow r c (y := frontier d) (by rw [frontier_size]; exact fresh)).trans
  have eq := (frontier_size d).symm
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,.install rfl eq le rfl (.refl _) rfl,rfl,
    fun lim old => old.put (Nat.lt_of_lt_of_le le lim),?_⟩
  intro a s low high bound h
  have old := h.bound.new (i := d) (by rw [frontier_size]; exact Nat.le_refl _)
  have size : (frontier d).vs.size ≤ y.vs.size := by rw [frontier_size]; exact Nat.le_of_lt le
  refine ⟨h.aliases.install h.bound eq (a := .zeroSlot) rfl rfl (fun _ _ => rfl)
    (.inl old) (fun _ => zero),h.bound.change rfl size,?_,h.routed.put (Nat.le_of_eq eq.symm) le,bound,h.supply.room,?_⟩
  · obtain ⟨w,hw⟩ := h.words
    refine ⟨w,?_⟩
    intro i a get
    change (r.regs.insert d .zeroSlot).find? i = some a at get
    by_cases id : i = d
    · subst i
      rw [SortedMap.find?_insert_same] at get
      exact .inr (Option.some.inj get.symm)
    rw [SortedMap.find?_insert_ne _ _ id] at get
    exact hw _ _ get
  intro v hv
  obtain ⟨w,fill,real⟩ := h.supply.realize v (Scoped.put (r := r) (val := .zeroSlot) eq le hv).1
  exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩

theorem Batch.localOp {i d val w} (fresh : x.vs.size ≤ d) (le : d < y.vs.size)
    (bits : mssaBits r.heap val = some w) (route : ForPut x c r d val i)
    (eq : ∀ v, Scoped r x v → Aliases c r → Bound c x → v d = w → Tracks c v r → Facts c v → ∀ {a s}, LocalOp a s c r v i) :
    Batch x c r y (c.add i) (RawMachine.put r d val) := by
  obtain ⟨al,ft,ready,_⟩ := stable c i
  have grow : x.vs.size ≤ y.vs.size := Nat.le_trans fresh (Nat.le_of_lt le)
  have fd := (frontier_size d).symm
  have lt : x.vs.size ≤ (frontier d).vs.size := by rw [frontier_size]; exact fresh
  refine ⟨sameAdd c i,addTag c i,addFrames c i,(Batch.grow r c lt).cap.trans
    (.install ft fd le rfl (.refl _) ready),rfl,
      fun lim old => old.put (Nat.lt_of_lt_of_le le lim),?_⟩
  intro a s low high bound h
  obtain ⟨_,hb⟩ := h.words
  have nz : val ≠ .zeroSlot := by intro e; rw [e] at bits; cases bits
  have old : Aliases c (RawMachine.put r d val) :=
    h.aliases.install (h.bound.change rfl lt) fd rfl rfl (fun _ _ => rfl)
      (.inl (h.bound.new fresh)) (fun e => False.elim (nz e))
  refine ⟨old.change al ft rfl,h.bound.change al grow,hb.put bits d,h.routed.install fresh le h.aliases route,bound,h.supply.room,?_⟩
  intro v hv
  obtain ⟨prev,dst⟩ := Scoped.put (r := r) (val := val) fd le hv
  obtain ⟨w,fill,real⟩ := h.supply.realize v (prev.before lt)
  have same := (fill.source d (Nat.lt_of_lt_of_le le bound)).trans
    (Option.some.inj ((dst.resolve_right nz).symm.trans bits))
  obtain ⟨num,b⟩ := real.equations
  have ext := real.add (eq w (fill.scoped h.supply.fits (prev.before lt)) h.aliases h.bound same
    real.tracked b.facts)
  exact ⟨w,fill,ext.tracked.replace rfl rfl rfl (.refl _),ext.equations,ext.available⟩

theorem Batch.slot {i d val w} (fresh : x.vs.size ≤ d) (le : d < y.vs.size)
    (bits : mssaBits r.heap val = some w) (route : ForPut x c r d val i)
    (eq : ∀ v, Scoped r x v → Aliases c r → Bound c x → v d = w → Arithmetic v i) :
    Batch x c r y (c.add i) (RawMachine.put r d val) :=
  Batch.localOp fresh le bits route fun v sc al bd dst _ _ => (eq v sc al bd dst).localOp

end LambekX86Proof.ValMach
