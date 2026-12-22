import LambekX86Proof.ValFlatTemplatesAluShift

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def highOp (sign : Bool) : AluOp := if sign then .smulhi else .umulhi
def mode (sign : Bool) : Insn.Sign := if sign then .signed else .unsigned

theorem high_comm (s : Bool) (w : IntWidth) (x y : U64) :
    bin (highOp s) w x y = bin (highOp s) w y x := by
  cases s <;> simp only [bin,highOp,Bool.false_eq_true,↓reduceIte,evalAluOp,
    signedMulHigh,Nat.mul_comm,Int.mul_comm]

theorem signed_low {n : Nat} (x : BitVec n) (pos : 0 < n) :
    x.toInt = if x.toNat < 2^(n-1) then Int.ofNat x.toNat
      else Int.ofNat x.toNat - Int.ofNat (2^n) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have eq : 2^n = (2:Nat)^(n-1)*2 := by rw [← Nat.pow_succ,show (n-1).succ = n by omega]
  simp only [Int.ofNat_eq_natCast]
  split <;> split <;> omega

theorem high_bits (s : Bool) (w : IntWidth) (x y : U64) :
    let a := x.setWidth w.bitWidth
    let b := y.setWidth w.bitWidth
    let p := (mode s).product a b
    ((p >>> w.bitWidth).setWidth w.bitWidth).setWidth 64 = bin (highOp s) w x y := by
  let n := w.bitWidth
  let a := x.setWidth n
  let b := y.setWidth n
  have ax : BitVec.toNat x % 2^w.bitWidth = a.toNat := (BitVec.toNat_setWidth ..).symm
  have by' : BitVec.toNat y % 2^w.bitWidth = b.toNat := (BitVec.toNat_setWidth ..).symm
  have size : 2^(2*n) = (2:Nat)^n * 2^n := by rw [Nat.two_mul,Nat.pow_add]
  have small (z : Nat) : z % 2^w.bitWidth % 2^64 = z % 2^w.bitWidth :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w.bitWidth))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)))
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 (((mode s).product a b >>> n).setWidth n)).toNat = _
  rw [BitVec.toNat_setWidth_of_le (bits_le w),BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  cases s with
  | false =>
    change ((a.setWidth (2*n) * b.setWidth (2*n)).toNat / 2^n) % 2^n = _
    rw [BitVec.toNat_mul,BitVec.toNat_setWidth_of_le (b := a) (by omega),
      BitVec.toNat_setWidth_of_le (b := b) (by omega),size,Nat.mod_mul_right_div_self,Nat.mod_mod]
    simp only [bin,highOp,Bool.false_eq_true,↓reduceIte,evalAluOp,modulus,UInt64.toNat_ofBitVec,
      UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,ax,by',small]
    rfl
  | true =>
    change ((a.signExtend (2*n) * b.signExtend (2*n)).toNat / 2^n) % 2^n = _
    rw [BitVec.signExtend,BitVec.signExtend,← BitVec.ofInt_mul,BitVec.toNat_ofInt,size,
      signed_low a (bits_pos w),signed_low b (bits_pos w)]
    simp only [bin,highOp,↓reduceIte,evalAluOp,modulus,UInt64.toNat_ofBitVec,
      UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,ax,by',small,signedMulHigh]
    rfl

theorem narrow_high (s : Bool) (w : IntWidth) (ne : w ≠ .u64) (x y : U64) :
    let a := (mode s).extend 64 (x.setWidth w.bitWidth)
    let b := (mode s).extend 64 (y.setWidth w.bitWidth)
    clip w ((a*b) >>> w.bitWidth) = bin (highOp s) w x y := by
  let n := w.bitWidth
  have le : 2*n ≤ 64 := by unfold n; cases w <;> first | contradiction | decide
  have project (v : U64) : (v >>> n).setWidth n = (v.setWidth (2*n) >>> n).setWidth n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Nat.two_mul,Nat.pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod]
  have ext (v : BitVec n) :
      ((mode s).extend 64 v).setWidth (2*n) = (mode s).extend (2*n) v := by
    cases s
    · exact BitVec.setWidth_setWidth_of_le v le
    · change (v.signExtend 64).setWidth (2*n) = v.signExtend (2*n)
      ext i hi
      simp [BitVec.getElem_signExtend,show i < 64 by omega]
  rw [← high_bits]
  dsimp only [clip]
  rw [project,BitVec.setWidth_mul _ _ le,ext,ext]
  rfl

end LambekX86Proof.Flat.Alu
