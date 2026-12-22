import LambekX86Proof.ValFlatTemplatesAluReg

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def negIf (b : Bool) (x : U64) : U64 := if b then -x else x

def quotient (rem signed : Bool) (x y : U64) : U64 :=
  if signed then (if rem then x.srem y else x.sdiv y)
  else if rem then x % y else x / y

theorem signed_div (rem : Bool) (x y : U64) :
    quotient rem true x y = negIf (if rem then (BitVec.msb x) else (BitVec.msb x) != (BitVec.msb y))
      (quotient rem false (negIf (BitVec.msb x) x) (negIf (BitVec.msb y) y)) := by
  cases rem <;> cases a : (BitVec.msb x) <;> cases b : (BitVec.msb y) <;>
    simp [quotient,negIf,BitVec.srem_eq,BitVec.sdiv_eq,a,b,BitVec.udiv_eq]

theorem divMinusOne (x : U64) :
    x.sdiv (-1#64) = -x ∧ x.srem (-1#64) = 0#64 := by
  have neg : (-1#64).msb = true := rfl
  cases a : (BitVec.msb x) <;> simp only [BitVec.sdiv_eq,BitVec.srem_eq,a,neg] <;> simp [BitVec.udiv_eq]

theorem magNat (x : U64) :
    BitVec.toNat (negIf (BitVec.msb x) x) = if (BitVec.msb x) then 2^64 - (BitVec.toNat x) else (BitVec.toNat x) := by
  unfold negIf
  split
  · rename_i h
    rw [BitVec.toNat_neg,Nat.mod_eq_of_lt]
    rw [BitVec.msb_eq_decide,decide_eq_true_eq] at h
    omega
  rfl

theorem divNat (rem : Bool) (x y : U64) :
    BitVec.toNat (quotient rem false x y) =
      if rem then (BitVec.toNat x) % (BitVec.toNat y) else (BitVec.toNat x) / (BitVec.toNat y) := by
  cases rem <;> rfl

theorem div_eval (rem signed : Bool) (x y : U64) :
    quotient rem signed x y = (evalDivNz .w64 rem signed ⟨x⟩ ⟨y⟩).toBitVec := by
  cases signed
  · apply BitVec.eq_of_toNat_eq
    rw [divNat,evalDivNz]
    change _ = (BitVec.ofNat 64 (if rem then (BitVec.toNat x) % (BitVec.toNat y) else (BitVec.toNat x) / (BitVec.toNat y))).toNat
    rw [BitVec.toNat_ofNat,← divNat,Nat.mod_eq_of_lt (BitVec.isLt _)]
  rw [evalDivNz]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,UInt64.toNat_ofBitVec]
  split
  · rename_i h
    have a : x = BitVec.intMin 64 := BitVec.eq_of_toNat_eq h.1
    have b : y = -1#64 := BitVec.eq_of_toNat_eq h.2
    subst x y
    cases rem <;> rfl
  rw [signed_div]
  have sign (x : U64) : decide ((BitVec.toNat x) ≥ WordWidth.w64.halfAddr) = (BitVec.msb x) :=
    (BitVec.msb_eq_decide _).symm
  rw [sign,sign,UInt64.toBitVec_ofNat']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have hn (b : Bool) (v : U64) : BitVec.toNat (negIf b v) =
      (if b then 2^64 - BitVec.toNat v else BitVec.toNat v) % 2^64 := by
    cases b
    · exact (Nat.mod_eq_of_lt v.isLt).symm
    exact BitVec.toNat_neg _
  rw [hn,divNat,magNat,magNat,show WordWidth.w64.maxAddr = 2^64 by rfl,Nat.mod_mod]

end LambekX86Proof.Flat.Alu
