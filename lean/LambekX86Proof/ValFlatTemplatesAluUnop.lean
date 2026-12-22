import LambekX86Proof.ValFlatTemplatesAluPop
import LambekX86Proof.ValFlatTemplatesAluBytes

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open LambekBackend.X86 (unary)

theorem bnotEval (w : IntWidth) (v : U64) :
    (evalUnOp .w64 (.bnot w) ⟨v⟩).toBitVec = clip w (~~~v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalUnOp,modulus,UInt64.toNat_ofBitVec,UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,
    clip,BitVec.setWidth_not (bits_le w),BitVec.toNat_setWidth_of_le (bits_le w),
    BitVec.toNat_not,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)
  omega

theorem sextEval (w : IntWidth) (v : U64) :
    (evalUnOp .w64 (.sext w) ⟨v⟩).toBitVec = (v.setWidth w.bitWidth).signExtend 64 := by
  rw [evalUnOp,← clip_word,WordWidth.intWidth,clip64]
  have trunc : (w.trunc64 ⟨v⟩).toNat = (v.setWidth w.bitWidth).toNat := by
    rw [← show BitVec.toNat (clip w v) = (w.trunc64 ⟨v⟩).toNat from
      congrArg BitVec.toNat (clip_word w ⟨v⟩),clip_low,BitVec.toNat_setWidth]
  rw [trunc,UInt64.toBitVec_ofNat']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth_of_le (bits_le w),BitVec.msb_eq_decide,
    BitVec.toNat_ofNat,show WordWidth.w64.maxAddr = 2^64 by rfl]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)
  have := (v.setWidth w.bitWidth).isLt
  split <;> rename_i h
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega),Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_left (decide_eq_true (by omega)),Nat.add_comm,Nat.mod_eq_of_lt (by omega)]

theorem Effect.bnot (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (unary (.bnot w) d x)) t
      (t.set (reg d) (clip w (~~~t.get (reg x)))) := by
  have inv (u : FileRegs) : Effect (atoms [.group .bnot d]) u (u.set (reg d) (~~~u.get (reg d))) :=
    Effect.atom (a := .group .bnot d) rfl fun _ _ =>
      Run.one (fun _ => rfl) fun k => .notReg .b64 _ (k _ trivial)
  have h := ((Effect.copy t d x).atomsAppend (inv _)).atomsAppend (Effect.extend w _ d d)
  simp only [Table.get_set_self,set_twice] at h
  exact h

theorem rotateShort (x : BitVec 16) (y : BitVec 16) :
    Bits.splice (x.setWidth 64) 0 y = y.setWidth 64 := by
  simp only [Bits.splice,Bits.zext,Bits.slice,BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero,BitVec.setWidth_xor,BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),
    BitVec.setWidth_eq,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem Effect.swap (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (unary (.bswap w) d x)) t (t.set (reg d) (swapped w (t.get (reg x)))) := by
  cases w with
  | u8 => exact Effect.extend .u8 t d x
  | u16 =>
    let v := (t.get (reg x)).setWidth 16
    let u := t.set (reg d) (v.setWidth 64)
    have h : Effect (atoms [.shiftImm .rol .u16 d 8]) u
        (u.set (reg d) ((v.rotateLeft 8).setWidth 64)) := by
      apply Effect.atom rfl
      intro _
      refine Effect.sets (fun _ => rfl) (.shift .rol .b16 _ (.imm _)) ?_
      change Bits.splice (u.get (reg d)) 0 (((u.get (reg d)).setWidth 16).rotateLeft 8) = _
      unfold u
      rw [Table.get_set_self,rotateShort,BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),
        BitVec.setWidth_eq]
    unfold u at h
    rw [set_twice] at h
    exact (Effect.extend .u16 t d x).atomsAppend h
  | u32 =>
    have h (u : FileRegs) : Effect (atoms [.bswap false d]) u
        (u.set (reg d) (swapped .u32 (u.get (reg d)))) :=
      Effect.atom (a := .bswap false d) rfl fun _ _ =>
        Run.one (fun _ => rfl) fun k => .bswap .b32 (k _ trivial)
    have a := (Effect.copy t d x).atomsAppend (h _)
    rw [Table.get_set_self,set_twice] at a
    exact a
  | u64 =>
    have h (u : FileRegs) : Effect (atoms [.bswap true d]) u
        (u.set (reg d) (swapped .u64 (u.get (reg d)))) :=
      Effect.atom (a := .bswap true d) rfl fun _ _ =>
        Run.one (fun _ => rfl) fun k => .bswap .b64 (k _ trivial)
    have a := (Effect.copy t d x).atomsAppend (h _)
    rw [Table.get_set_self,set_twice] at a
    exact a

theorem Writes.unary (op : UnOp) (t : FileRegs) (d x : X86Reg) :
    Writes (native [.x (.unop op d x)]) t d (evalUnOp .w64 op ⟨t.get (reg x)⟩).toBitVec := by
  cases op with
  | popcnt w => exact Writes.population w t d x
  | clz w => exact Writes.ofEffect ((Effect.countZeros true w d x t).plain rfl)
  | ctz w => exact Writes.ofEffect ((Effect.countZeros false w d x t).plain rfl)
  | bswap w => rw [swapEval]; exact Writes.ofEffect ((Effect.swap w t d x).plain rfl)
  | bnot w => rw [bnotEval]; exact Writes.ofEffect ((Effect.bnot w t d x).plain rfl)
  | trunc w => rw [evalUnOp,← clip_word]; exact Writes.ofEffect (Effect.trunc t w d x)
  | sext w =>
    rw [sextEval]
    cases w with
    | u64 =>
      rw [show IntWidth.u64.bitWidth = 64 by rfl,BitVec.setWidth_eq,BitVec.signExtend_eq]
      exact Writes.ofEffect ((Effect.copy t d x).plain rfl)
    | u8 | u16 | u32 =>
      apply Writes.ofEffect
      apply Effect.plain _ rfl
      apply Effect.atom rfl
      intro _ _
      exact Run.one (fun _ => rfl) fun k => .extend _ _ _ (k _ trivial)

end LambekX86Proof.Flat.Alu
