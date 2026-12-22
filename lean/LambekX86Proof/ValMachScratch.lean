import LambekX86Proof.ValMachLengths

/-! A valuation may differ on the interval of private temporaries between
the source name supply and the current cursor. Future virtual registers
remain universally quantified, including the next scratch destination. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s : MSSAState} {c : Ctx} {r : RawState} {x : Verify.Ctx}
  {low high next j : Nat} {v w : Values} {i : MSSAInstr}

structure Fills (low high : Nat) (v w : Values) : Prop where
  source : ∀ i, i < low → w i = v i
  future : ∀ i, high ≤ i → w i = v i

theorem Fills.refl (low high v) : Fills low high v v :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Fills.widen (h : Fills low high v w) (le : high ≤ next) : Fills low next v w :=
  ⟨h.source,fun i lt => h.future i (Nat.le_trans le lt)⟩

theorem Fills.scoped (h : Fills low high v w)
    (bound : x.vs.size ≤ low) (sc : Scoped r x v) : Scoped r x w := by
  intro k lt val get
  rw [h.source k (Nat.lt_of_lt_of_le lt bound)]
  exact sc k lt val get

def Patched (v : Values) (j : Nat) (word : UInt64) : Values :=
  fun i => if i = j then word else v i

theorem patchFills {word} (bound : low ≤ high) (h : Fills low high (Patched v high word) w) :
    w high = word ∧ Fills low (high+1) v w := by
  refine ⟨by rw [h.future high (Nat.le_refl _),Patched,ite_eq_left rfl],?_,?_⟩
  · intro j lt
    rw [h.source j lt,Patched,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt bound))]
  intro j lt
  rw [h.future j (by omega),Patched,ite_eq_right (show j ≠ high by omega)]

structure Realized (a : MSSAMachine) (s : MSSAState) (c : Ctx) (r : RawState) (v : Values) : Prop where
  tracked : Tracks c v r
  equations : ∃ num, Block (model a v) v (Within s) ⟨s,0⟩ (finish (shadow s r num) c) c
  available : Available c v s.toMSSACore

theorem Realized.add (h : Realized a s c r v) (op : LocalOp a s c r v i) :
    Realized a s (c.add i) r v := by
  obtain ⟨num,b⟩ := h.equations
  exact ⟨op.track h.tracked b.facts,⟨num,b.add (op.obligation num)⟩,fun j hit =>
    h.available j (by rw [(stable ..).2.2.1] at hit; exact hit)⟩

structure Supply (a : MSSAMachine) (s : MSSAState) (c : Ctx) (r : RawState)
    (x : Verify.Ctx) (low high : Nat) : Prop where
  fits : x.vs.size ≤ low
  room : low ≤ high
  realize : ∀ v, Scoped r x v → ∃ w, Fills low high v w ∧ Realized a s c r w

theorem Supply.exact {v} (h : Supply a s c r x low low)
    (sc : Scoped r x v) : Realized a s c r v := by
  obtain ⟨w,fill,real⟩ := h.realize v sc
  have eq : w = v := by
    funext j
    rcases Nat.lt_or_ge j low with lt|ge
    · exact fill.source j lt
    exact fill.future j ge
  rw [← eq]
  exact real

theorem Supply.grow {y : Verify.Ctx} (h : Supply a s c r x low high)
    (le : x.vs.size ≤ y.vs.size) (bound : y.vs.size ≤ low) :
    Supply a s c r y low high :=
  ⟨bound,h.room,fun v sc => h.realize v (sc.before le)⟩

theorem Supply.widen (h : Supply a s c r x low high) (le : high ≤ next) :
    Supply a s c r x low next := by
  refine ⟨h.fits,Nat.le_trans h.room le,?_⟩
  intro v hv
  obtain ⟨w,fill,real⟩ := h.realize v hv
  exact ⟨w,fill.widen le,real⟩

theorem Supply.scratch (h : Supply a s c r x low high)
    (word : UInt64)
    (op : ∀ v, Scoped r x v → v high = word → Realized a s c r v → LocalOp a s c r v i) :
    Supply a s (c.add i) r x low (high+1) := by
  refine ⟨h.fits,Nat.le_succ_of_le h.room,?_⟩
  intro v hv
  have patched : Scoped r x (Patched v high word) := by
    intro k lt val get
    have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_trans h.fits h.room))
    rw [Patched,ite_eq_right ne]
    exact hv k lt val get
  obtain ⟨w,fill,real⟩ := h.realize _ patched
  obtain ⟨dst,ext⟩ := patchFills h.room fill
  exact ⟨w,ext,real.add (op w (ext.scoped h.fits hv) dst real)⟩

end LambekX86Proof.ValMach
