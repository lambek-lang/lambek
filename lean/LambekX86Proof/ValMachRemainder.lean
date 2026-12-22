import LambekX86Proof.ValMachMeasure

/-! Arithmetic generated at the entry of a length-refining branch. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor)

variable {v : Values} {w : UInt64} {n i d one k j : Nat} {q : NarrowCond}
  {c t : Ctx} {x y : Verify.Ctx} {r b : RawState} {u z : Cursor}

theorem Arithmetic.divide (pos : 0 < k) (small : k < 2^64)
    (eq : v d = UInt64.ofNat ((v i).toNat / k)) :
    Arithmetic v (.divConst (.ofNat k) 0 0 false false i d) := by
  have nz : (UInt64.ofNat k).toNat ≠ 0 := by
    rw [show (UInt64.ofNat k).toNat = k % 2^64 from rfl,Nat.mod_eq_of_lt small]
    exact Nat.ne_of_gt pos
  have div : v d = evalDivNz .w64 false false (v i) (.ofNat k) := by
    change v d = UInt64.ofNat ((v i).toNat / (UInt64.ofNat k).toNat)
    rw [show (UInt64.ofNat k).toNat = k % 2^64 from rfl,Nat.mod_eq_of_lt small,eq]
  refine ⟨?_,⟨nz,div⟩,fun _ _ => ⟨⟨nz,div⟩,fun _ => rfl,rfl⟩,by intro _ _ he; cases he⟩
  intro _ hd
  cases hd
  refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
  intro _ h; cases h; rfl

theorem subWord (le : k ≤ w.toNat) :
    UInt64.ofNat (w.toNat - k) = evalAluOp .sub .u64 w (UInt64.ofNat k) := by
  have small := Nat.lt_of_le_of_lt le w.toNat_lt
  change _ = UInt64.ofNat ((w.toNat % 2^64 + 2^64 - (UInt64.ofNat k).toNat % 2^64) % 2^64)
  rw [Nat.mod_eq_of_lt w.toNat_lt,show (UInt64.ofNat k).toNat = k % 2^64 from rfl,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small]
  have eq : w.toNat + 2^64 - k = (w.toNat-k) + 2^64 := by omega
  rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) w.toNat_lt)]

theorem Batch.quotient (read : RawMachine.word r j = some w) (lt : j < x.vs.size)
    (pos : 0 < k) (fresh : x.vs.size ≤ d) (le : d < y.vs.size) :
    Batch x c r y (c.divide j k d) (RawMachine.put r d (RawMachine.num (w.toNat / k))) := by
  unfold Ctx.divide
  split
  · rename_i big
    apply Batch.slot fresh le (w := .ofNat (w.toNat/k)) rfl (.word rfl)
    intro v _ _ _ eq
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le w.toNat_lt big)] at eq
    exact .literal eq
  · rename_i small
    apply Batch.slot fresh le (w := .ofNat (w.toNat/k)) rfl (.word rfl)
    intro v hv al bound eq
    apply Arithmetic.divide pos (Nat.lt_of_not_ge small)
    rw [hv.word al bound read lt,eq]

theorem Batch.subtract (read : RawMachine.word r j = some w) (lt : j < x.vs.size)
    (enough : k ≤ w.toNat) (fresh : x.vs.size ≤ one) (after : one < d)
    (le : d < y.vs.size) (zero : c.runtime one = false) :
    Batch x c r y (c.add (.aluImm .sub .u64 (.ofNat k) (c.reg j) d))
      (RawMachine.put (RawMachine.put r one .zeroSlot) d (RawMachine.num (w.toNat-k))) := by
  have less : one < (frontier d).vs.size := by rw [frontier_size]; exact after
  apply (Batch.proof fresh less zero).trans
  apply Batch.slot (by rw [frontier_size]; exact Nat.le_refl _) le (w := .ofNat (w.toNat-k)) rfl (.word rfl)
  intro v hv al bound eq
  have read' : RawMachine.word (RawMachine.put r one .zeroSlot) j = some w := by
    rw [RawMachine.word,RawMachine.put,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt fresh))]
    exact read
  have size := Nat.lt_trans (Nat.lt_of_lt_of_le lt fresh) less
  apply Arithmetic.imm
  rw [hv.word al bound read' size,IntWidth.trunc64_u64,immNat,eq,subWord enough]

end LambekX86Proof.ValMach
