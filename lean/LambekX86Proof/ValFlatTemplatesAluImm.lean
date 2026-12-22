import LambekX86Proof.ValFlatTemplatesAluShift

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {d x : X86Reg} {n : Nat} {w : IntWidth} {t : FileRegs}

theorem signed64 (n : Nat) :
    BitVec.ofInt 64 (ISel.signedWord .w64 n) = BitVec.ofNat 64 n := by
  unfold ISel.signedWord
  split
  · rw [Int.ofNat_eq_natCast,BitVec.ofInt_natCast]
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,Int.ofNat_eq_natCast,
    BitVec.ofInt_natCast,show BitVec.ofInt 64 (Int.ofNat WordWidth.w64.maxAddr) = 0#64 by rfl,
    BitVec.neg_zero,BitVec.add_zero]

theorem signed32 (ok : LambekBackend.X86.fits32 (ISel.signedWord .w64 n) = true) :
    (UInt32.ofNat n).toBitVec.signExtend 64 = BitVec.ofNat 64 n := by
  have eq : BitVec.ofInt 32 (ISel.signedWord .w64 n) = (UInt32.ofNat n).toBitVec := by
    unfold ISel.signedWord
    split
    · rw [Int.ofNat_eq_natCast,BitVec.ofInt_natCast]; rfl
    rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,Int.ofNat_eq_natCast,
      BitVec.ofInt_natCast,show BitVec.ofInt 32 (Int.ofNat WordWidth.w64.maxAddr) = 0#32 by rfl,
      BitVec.neg_zero,BitVec.add_zero]; rfl
  have range := of_decide_eq_true ok
  rw [← eq,BitVec.signExtend,BitVec.toInt_ofInt,Int.bmod_eq_of_le,signed64] <;> omega

theorem clip_clip {m : IntWidth} (le : w.bitWidth ≤ m.bitWidth) (v : U64) :
    clip w (clip m v) = clip w v := by
  apply BitVec.eq_of_toNat_eq
  rw [clip_low,clip_low,clip_low,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]

theorem Effect.withPost {xs : NativeLower.Code} {val : U64}
    (a : Effect (native xs) t (t.set (reg d) val)) (w : IntWidth) :
    Effect (native (xs ++ Alu.post w d)) t (t.set (reg d) (clip w val)) := by
  have b := a.append (Effect.post _ w d)
  rw [Table.get_set_self,set_twice] at b
  exact b

def imOp : Insn.AluOp → AluImmOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor

theorem Effect.logicImm (t : FileRegs) (op : Insn.AluOp) (w : IntWidth) (d x : X86Reg)
    (ok : LambekBackend.X86.fits32 (ISel.signedWord .w64 n) = true) :
    Effect (native (Alu.move d x ++ [.xv (.aluImm64 (imOp op) d (UInt32.ofNat n))] ++ Alu.post w d))
      t (t.set (reg d) (bin (logicOp op) w (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  rw [bin_logic]
  apply Effect.withPost
  let u := t.set (reg d) (t.get (reg x))
  have a : Effect (native [.xv (.aluImm64 (imOp op) d (UInt32.ofNat n))]) u
      (u.set (reg d) (op.apply (u.get (reg d)) (BitVec.ofNat 64 n))) := by
    apply Effect.extra (ins := opI op .b64 (reg d) ((UInt32.ofNat n).toBitVec.signExtend 64))
      (by cases op <;> rfl)
    intro _
    rw [signed32 ok]
    exact Effect.sets (fun _ => rfl) (.aluScalar op .b64 _ (.imm _)) rfl
  have b := (Effect.move t d x).append a
  simp only [u,Table.get_set_self,set_twice] at b
  exact b

theorem Effect.imulImm (t : FileRegs) (w : IntWidth) (d x : X86Reg)
    (ok : LambekBackend.X86.fits32 (ISel.signedWord .w64 n) = true) :
    Effect (native ([.xv (.imulImm64 d x (UInt32.ofNat n))] ++ Alu.post w d))
      t (t.set (reg d) (bin .mul w (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  rw [bin_mul]
  apply Effect.withPost
  apply Effect.extra rfl
  intro _
  rw [signed32 ok]
  exact Effect.sets (fun _ => rfl) .imulImm rfl

theorem Effect.mask32 (t : FileRegs) (d : X86Reg) (small : n < 2^32) :
    Effect (native [.xv (.andImm32 d (UInt32.ofNat n))]) t
      (t.set (reg d) (t.get (reg d) &&& BitVec.ofNat 64 n)) := by
  apply Effect.extra rfl
  intro _
  refine Effect.sets (fun _ => rfl) (.aluScalar .and .b32 _ (.imm _)) ?_
  change BitVec.setWidth 64 ((t.get (reg d)).setWidth 32 &&& BitVec.ofNat 32 n) = _
  rw [← BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64) n,← BitVec.setWidth_and]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (Nat.lt_of_le_of_lt (Nat.mod_le ..) small))

theorem Effect.andImm (t : FileRegs) (d x : X86Reg) (small : n < 2^32) (bound : n < 2^w.bitWidth) :
    Effect (native (Alu.move d x ++ [.xv (.andImm32 d (UInt32.ofNat n))])) t
      (t.set (reg d) (bin .and w (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  have a := (Effect.move t d x).append (Effect.mask32 _ d small)
  rw [Table.get_set_self,set_twice] at a
  rw [show AluOp.and = logicOp .and by rfl,bin_logic]
  suffices clip w (t.get (reg x) &&& BitVec.ofNat 64 n) =
      t.get (reg x) &&& BitVec.ofNat 64 n by rw [Insn.AluOp.apply,this]; exact a
  apply BitVec.eq_of_toNat_eq
  rw [clip_low,BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (Nat.lt_of_le_of_lt (Nat.mod_le ..) bound))

theorem Effect.scaleMul (t : FileRegs) (d x : X86Reg) (scaleOK : [3,5,9].contains n = true) :
    Effect (native [.x (.leaSib d x x (n-1) 0)]) t
      (t.set (reg d) (bin .mul .u64 (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  have ok : [1,2,4,8].contains (n-1) = true := by simp at scaleOK ⊢; omega
  have eq : 1 + (n-1) = n := by simp at scaleOK; omega
  have a := Effect.sib t d x x ok 0
  rw [show (mssaImm 0).toBitVec = 0#64 by rfl,BitVec.add_zero] at a
  rw [bin_mul,clip64]
  have h := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at h
  rw [← h,BitVec.mul_add,show BitVec.ofNat 64 1 = 1#64 by rfl,BitVec.mul_one]
  exact a

theorem Effect.shiftPre (t : FileRegs) (d x : X86Reg) (op : ShiftImmOp)
    (h : w = .u32 ∨ w = .u64) (n : Nat) :
    Effect (native (Alu.move d x ++ [.xv (NativeLower.xshiftImm op w d n h)])) t
      (t.set (reg d) (shifted op w (t.get (reg x)) (n % w.bitWidth))) := by
  have a := (Effect.move t d x).append (Effect.shiftImm op w d n h _)
  rw [Table.get_set_self,set_twice] at a
  exact a

theorem power (h : ISel.powerOfTwo n = true) : n = 2^n.log2 := by
  simp only [ISel.powerOfTwo,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨k,rfl⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp h
  rw [Nat.log2_two_pow]

theorem shifted_mul (w : IntWidth) (a : U64) (k : Nat) (lt : k < w.bitWidth) :
    shifted .shl w a (k % w.bitWidth) = clip w (a * BitVec.ofNat 64 (2^k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [shifted,modelShift,Insn.ShiftOp.apply,Nat.mod_eq_of_lt lt,Nat.min_eq_left (Nat.le_of_lt lt),
    BitVec.toNat_setWidth_of_le (bits_le w),BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,
    clip_low,BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (bits_le w)),
    Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
      (Nat.lt_of_lt_of_le lt (bits_le w))),Nat.mod_mul_mod]

theorem Effect.powerMul (t : FileRegs) (d x : X86Reg) (pow : ISel.powerOfTwo n = true)
    (bound : n < 2^w.bitWidth) :
    Effect (native (Alu.move d x ++ [.xv (NativeLower.xshiftImm .shl
      (if w == .u64 then .u64 else .u32) d n.log2 (by split <;> decide))] ++
        (if w == .u64 || w == .u32 then [] else Alu.post w d))) t
      (t.set (reg d) (bin .mul w (t.get (reg x)) (BitVec.ofNat 64 n))) := by
  have ne : n ≠ 0 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp pow).1
  have lt := (Nat.log2_lt ne).mpr bound
  rw [bin_mul]
  have eq := power pow
  cases w with
  | u64 =>
    have a := Effect.shiftPre t d x .shl (w := .u64) (.inr rfl) n.log2
    rw [shifted_mul _ _ _ lt,← eq] at a
    simpa [Alu.move] using a
  | u8 | u16 | u32 =>
    have a := Effect.shiftPre t d x .shl (w := .u32) (.inl rfl) n.log2
    rw [shifted_mul _ _ _ (by simp [IntWidth.bitWidth,IntWidth.byteWidth] at lt ⊢; omega),← eq] at a
    first
    | simpa [Alu.move] using a
    | have b := a.withPost .u8
      rw [clip_clip (by decide)] at b
      exact b
    | have b := a.withPost .u16
      rw [clip_clip (by decide)] at b
      exact b

end LambekX86Proof.Flat.Alu
