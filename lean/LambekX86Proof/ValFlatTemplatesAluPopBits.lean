import LambekX86Proof.ValFlatTemplatesAluScan

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

theorem ones_lt (x n : Nat) : countOnes x n ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [countOnes]; have := ih (x/2); omega

theorem ones_mod (x n : Nat) : countOnes (x % 2^n) n = countOnes x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [countOnes,countOnes,Nat.pow_succ',Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,ih]

theorem ones_step (x n : Nat) (nz : x ≠ 0) (lt : x < 2^n) :
    countOnes (x &&& (x-1)) n + 1 = countOnes x n := by
  induction n generalizing x with
  | zero => simp at lt; contradiction
  | succ n ih =>
    have zero : (x &&& (x-1)) % 2 = 0 := by
      have h := @Nat.and_mod_two_eq_one x (x-1)
      omega
    rw [countOnes,countOnes,Nat.and_div_two,zero,Nat.zero_add]
    rcases Nat.mod_two_eq_zero_or_one x with a | a
    · rw [show (x-1)/2 = x/2-1 by omega,ih _ (by omega) (by rw [Nat.pow_succ] at lt; omega),
        a,Nat.zero_add]
    · rw [show (x-1)/2 = x/2 by omega,Nat.and_self,a,Nat.add_comm]

def clearBit (v : U64) := v &&& (v - 1#64)

theorem clearBit_lt (v : U64) (nz : BitVec.toNat v ≠ 0) :
    BitVec.toNat (clearBit v) < BitVec.toNat v ∧
    countOnes (BitVec.toNat (clearBit v)) 64 + 1 = countOnes (BitVec.toNat v) 64 := by
  have one : 1#64 ≤ v := BitVec.le_def.mpr (show 1 ≤ BitVec.toNat v by omega)
  rw [clearBit,BitVec.toNat_and,BitVec.toNat_sub_of_le one,show (1#64).toNat = 1 by rfl]
  exact ⟨Nat.lt_of_le_of_lt Nat.and_le_right (by omega),ones_step _ _ nz v.isLt⟩

theorem popEval (w : IntWidth) (v : U64) :
    (evalUnOp .w64 (.popcnt w) ⟨v⟩).toBitVec =
      BitVec.ofNat 64 (countOnes (BitVec.toNat (clip w v)) 64) := by
  rw [evalUnOp,countFits w _ (ones_lt ..),clip_low]
  have zero (n : Nat) : countOnes 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [countOnes]; simp [ih]
  have aux (n m x : Nat) (le : n ≤ m) (lt : x < 2^n) :
      countOnes x m = countOnes x n := by
    induction n generalizing m x with
    | zero => rw [show x = 0 by omega,zero,zero]
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [countOnes,countOnes,ih m (x/2) (by omega)
          (by rw [Nat.pow_succ] at lt; omega)]
  rw [aux _ _ _ (bits_le w) (Nat.mod_lt _ (Nat.two_pow_pos _)),ones_mod]
  rfl

end LambekX86Proof.Flat.Alu
