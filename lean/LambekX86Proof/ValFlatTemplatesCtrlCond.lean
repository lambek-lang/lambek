import LambekX86Proof.ValFlatTemplatesCtrlSites
import LambekX86Proof.ValFlatTemplatesAluMove

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

open WpEnv
def widen (op : AluOp) (w : IntWidth) (x : U64) :=
  if op == .slt || op == .sle then (x.setWidth w.bitWidth).signExtend 64 else clip w x

private theorem biased {n : Nat} (x : BitVec (n+1)) :
    Int.ofNat (x.toNat ^^^ 2^n) = x.toInt + Int.ofNat (2^n) := by
  have small := x.isLt
  have pos := Nat.two_pow_pos n
  rw [Nat.pow_succ] at small
  have rem := Nat.mod_add_div (x.toNat ^^^ 2^n) (2^n)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mod_self,Nat.div_self pos,
    Nat.xor_zero] at rem
  rw [BitVec.toInt_eq_toNat_cond,Nat.pow_succ]
  by_cases lo : x.toNat < 2^n
  · rw [Nat.div_eq_of_lt lo,Nat.mod_eq_of_lt lo,Nat.zero_xor,Nat.mul_one] at rem
    simp only [Int.ofNat_eq_natCast]
    split <;> omega
  · have d : x.toNat / 2^n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [d,Nat.xor_self,Nat.mul_zero] at rem
    have div := Nat.mod_add_div x.toNat (2^n)
    rw [d,Nat.mul_one] at div
    simp only [Int.ofNat_eq_natCast]
    split <;> omega

private theorem sign_key (w : IntWidth) (x : UInt64) :
    Int.ofNat (x.toNat % 2^w.bitWidth ^^^ 2^(w.bitWidth-1)) =
      (x.toBitVec.setWidth w.bitWidth).toInt + Int.ofNat (2^(w.bitWidth-1)) := by
  have pos : 0 < w.bitWidth := by cases w <;> decide
  generalize w.bitWidth = n at *
  cases n with
  | zero => omega
  | succ n =>
    have h := biased (n := n) (x.toBitVec.setWidth (n+1))
    rw [BitVec.toNat_setWidth] at h
    exact h

theorem compare_flags {op : AluOp} (valid : MachCond.isComparison op = true)
    (w : IntWidth) (x y : UInt64) (f : Flags) :
    (cond (NativeLower.cc op)).holds
      (Insn.compareFlags (widen op w x.toBitVec) (widen op w y.toBitVec) f) =
      ((evalAluOp op w x y).toNat != 0) := by
  have le : w.bitWidth ≤ 64 := by cases w <;> decide
  have modulus : 256^w.byteWidth = 2^w.bitWidth := by cases w <;> decide
  have mod1 : 1 % 2^w.bitWidth = 1 := by cases w <;> decide
  have zx (x : UInt64) : BitVec.toNat (clip w x.toBitVec) = x.toNat % 2^w.bitWidth := by
    rw [clip,BitVec.toNat_setWidth_of_le le,BitVec.toNat_setWidth]; rfl
  have sx := sign_key w x
  have sy := sign_key w y
  simp only [Int.ofNat_eq_natCast] at sx sy
  have sle (a b : U64) : Insn.Cond.lessOrEqual.holds (Insn.compareFlags a b f) =
      ((a == b) || BitVec.slt a b) := by
    rw [← cmp_zf a b f, ← cmp_slt a b f]; rfl
  cases op <;> simp only [MachCond.isComparison,Bool.false_eq_true] at valid
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [NativeLower.cc,cond,widen,show (AluOp.slt == AluOp.slt) = true by rfl,
      show (AluOp.sle == AluOp.sle) = true by rfl,beq_iff_eq,Bool.or_eq_true,
      reduceCtorEq,or_self,true_or,or_true,↓reduceIte,sle,cmp_slt]
    simp only [Insn.Cond.holds,cmp_zf,cmp_cf,Bool.or_eq_true,beq_iff_eq,
      BitVec.ult_eq_decide,BitVec.slt_eq_decide,decide_eq_true_eq,
      evalAluOp,modulus,bne_iff_ne,UInt64.toNat_ofNat',BitVec.toInt_signExtend_of_le le]
    first
    | rw [← BitVec.toNat_inj,zx,zx]
    | rw [← BitVec.toInt_inj,BitVec.toInt_signExtend_of_le le,BitVec.toInt_signExtend_of_le le]
    | skip
    try simp only [zx]
    split <;> simp only [mod1,Nat.zero_mod] <;> omega

end Ctrl
end LambekX86Proof.Flat
