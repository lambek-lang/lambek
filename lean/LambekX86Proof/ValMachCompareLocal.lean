import LambekX86Proof.ValMachCompareCalc

/-! Enter the speculative block using a word for the remainder on all
paths. Only the two unequal paths will retain this word. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s : MSSAState} {c : Ctx} {r : RawState} {x y : Verify.Ctx}
  {low h i j n pre one post rem : Nat} {u v w : UInt64}

structure OrderReads (x : Verify.Ctx) (r : RawState) (i j n : Nat) (u v w : UInt64) : Prop where
  left : RawMachine.word r i = some u
  right : RawMachine.word r j = some v
  len : RawMachine.word r n = some w
  il : i < x.vs.size
  jl : j < x.vs.size
  nl : n < x.vs.size
  short : u.toNat < w.toNat
  other : v.toNat < w.toNat

theorem OrderReads.flip (h : OrderReads x r i j n u v w) : OrderReads x r j i n v u w :=
  ⟨h.right,h.left,h.len,h.jl,h.il,h.nl,h.other,h.short⟩

theorem OrderReads.bound (read : OrderReads x r i j n u v w) : (lowerIndex u v).toNat < w.toNat := by
  have lt := Nat.lt_of_le_of_lt (Nat.min_le_left u.toNat v.toNat) read.short
  rw [lowerIndex,uint64_toNat_ofNat_lt (Nat.lt_trans lt w.toNat_lt)]
  exact lt

theorem Realized.put {z : Values} {val} {d : Nat} (real : Realized a s c r z) :
    Realized a s c (RawMachine.put r d val) z :=
  ⟨real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩

theorem Local.ordered (old : Local a r s c x low h) (lim : y.vs.size ≤ low)
    (read : OrderReads x r i j n u v w) (pos : Positions x y pre one post rem)
    (zero : c.runtime one = false) :
    Local a (fullResult r (lowerIndex u v) (upperIndex u v) w pre one post rem) s
      (orderBlock c i j n pre post rem h) y low (h+4) := by
  let lo := lowerIndex u v
  let hi := upperIndex u v
  have made := pos.full (u := lo) (v := hi) (w := w) old.aliases old.bound old.words zero
  have stay : StableContext c (orderBlock c i j n pre post rem h) := orderStable
  refine ⟨made.aliases.change stay.aliases stay.same.ft rfl,old.bound.change stay.aliases made.cap.grows,
    made.words,stay.routed (old.routed.change made.cap.grows made.cap.regs rfl rfl rfl rfl),
    lim,Nat.le_trans old.supply.room (Nat.le_add_right ..),?_⟩
  intro z sc
  obtain ⟨t,fill,real,cmp,max,diff,gap⟩ := old.supply.four (made.prior sc old.words)
    (evalAluOp .lt .u64 u v) hi (difference lo w) (difference lo hi)
  have prev := made.prior (fill.scoped lim sc) old.words
  obtain ⟨min,postEq,remEq⟩ := pos.values (fill.scoped lim sc)
  have result := orderCalc real (prev.word old.aliases old.bound read.left read.il)
    (prev.word old.aliases old.bound read.right read.jl)
    (prev.word old.aliases old.bound read.len read.nl) read.bound cmp max diff gap min postEq remEq
  exact ⟨_,fill,result.put.put.put.put⟩

end LambekX86Proof.ValMach
