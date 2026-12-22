import LambekX86Proof.ValFlatTemplatesAluUnop

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open NativeLower (xshiftImm)

def powerCode (rem : Bool) (z x : X86Reg) (n : Nat) : NativeLower.Code :=
  let pre := move z x
  let k := n.log2
  if n == 1 && !rem then pre
  else if !rem then pre ++ [.xv (xshiftImm .shr .u64 z k (by decide))]
  else if n ≤ 2^32 then pre ++ [.xv (.andImm32 z (UInt32.ofNat (n-1)))]
  else pre ++ [.xv (xshiftImm .shl .u64 z (64-k) (by decide)),
    .xv (xshiftImm .shr .u64 z (64-k) (by decide))]

theorem Effect.shr64 (d : X86Reg) (k : Nat) (lt : k < 64) (t : FileRegs) :
    Effect (native [.xv (xshiftImm .shr .u64 d k (by decide))]) t
      (t.set (reg d) (t.get (reg d) >>> k)) := by
  have a := Effect.shiftImm .shr .u64 d k (by decide) t
  rw [show IntWidth.u64.bitWidth = 64 by rfl,Nat.mod_eq_of_lt lt] at a
  exact a

theorem Effect.shl64 (d : X86Reg) (k : Nat) (lt : k < 64) (t : FileRegs) :
    Effect (native [.xv (xshiftImm .shl .u64 d k (by decide))]) t
      (t.set (reg d) (t.get (reg d) <<< k)) := by
  have a := Effect.shiftImm .shl .u64 d k (by decide) t
  rw [show IntWidth.u64.bitWidth = 64 by rfl,Nat.mod_eq_of_lt lt] at a
  have e (x : U64) : shifted .shl .u64 x k = x <<< k := by
    change x <<< min k 64 = _
    rw [Nat.min_eq_left (Nat.le_of_lt lt)]
  rwa [e] at a

theorem Effect.powerDiv (rem : Bool) (z x : X86Reg) (n : Nat)
    (pow : ISel.powerOfTwo n = true) (small : n < 2^64) (t : FileRegs) :
    Effect (native (powerCode rem z x n)) t
      (t.set (reg z) (quotient rem false (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  have eq := power pow
  have nz : n ≠ 0 := by rw [eq]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have bound := (Nat.log2_lt nz).mpr small
  have pre := Effect.move t z x
  cases rem
  · simp only [powerCode,Bool.not_false,Bool.and_true,beq_iff_eq,↓reduceIte]
    split
    · subst n
      simp only [quotient,Bool.false_eq_true,↓reduceIte,
        BitVec.udiv_one]
      exact pre
    have h := pre.append (Effect.shr64 z n.log2 bound _)
    rw [Table.get_set_self,set_twice] at h
    have e (v : U64) : v >>> n.log2 = quotient false false v (BitVec.ofNat 64 n) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,← eq,divNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt small]; rfl
    rwa [e] at h
  · simp only [powerCode,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i le
      have h := pre.append (Effect.mask32 _ z (show n-1 < 2^32 by omega))
      rw [Table.get_set_self,set_twice] at h
      have e (v : U64) : v &&& BitVec.ofNat 64 (n-1) =
          quotient true false v (BitVec.ofNat 64 n) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
          divNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,eq,Nat.and_two_pow_sub_one_eq_mod]
        rfl
      rwa [e] at h
    rename_i large
    have lt : 64-n.log2 < 64 := by
      have h : n.log2 ≠ 0 := by intro h; rw [h] at eq; omega
      omega
    have h := pre.append ((Effect.shl64 z _ lt _).append (Effect.shr64 z _ lt _))
    simp only [Table.get_set_self,set_twice] at h
    have e (v : U64) : (v <<< (64-n.log2)) >>> (64-n.log2) =
        quotient true false v (BitVec.ofNat 64 n) := by
      have full : 2^64 = n * 2^(64-n.log2) := by
        conv => rhs; lhs; rw [eq]
        rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt bound)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq,divNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
        full,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      rfl
    rw [e] at h
    exact h

end LambekX86Proof.Flat.Alu
