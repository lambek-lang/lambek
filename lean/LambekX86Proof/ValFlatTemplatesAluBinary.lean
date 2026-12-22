import LambekX86Proof.ValFlatTemplatesAluAddr

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

variable {d x : X86Reg} {t : FileRegs} {w : IntWidth}

def bin (op : AluOp) (w : IntWidth) (a b : U64) :=
  (evalAluOp op w ⟨a⟩ ⟨b⟩).toBitVec

theorem modulus (w : IntWidth) : 256^w.byteWidth = 2^w.bitWidth := by cases w <;> decide
theorem bits_le (w : IntWidth) : w.bitWidth ≤ 64 := by cases w <;> decide
theorem width_bits (w : IntWidth) : (width w).bits = w.bitWidth := by cases w <;> rfl

theorem clip_splice {n : Nat} (h : n ≤ 64) (v : U64) (x : BitVec n) :
    (Bits.splice v 0 x).setWidth n = x := by
  simp only [Bits.splice,Bits.zext,Bits.slice,BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero,BitVec.setWidth_xor,BitVec.setWidth_setWidth_of_le _ h,
    BitVec.setWidth_eq,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem clip_low (w : IntWidth) (v : U64) :
    BitVec.toNat (clip w v) = BitVec.toNat v % 2^w.bitWidth := by
  rw [clip,BitVec.toNat_setWidth_of_le (bits_le w),BitVec.toNat_setWidth]

def logicOp : Insn.AluOp → AluOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor

theorem narrow_sub {m n} (x y : BitVec m) (h : n ≤ m) :
    (x - y).setWidth n = x.setWidth n - y.setWidth n := by
  symm
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.setWidth_add _ _ h,BitVec.sub_add_cancel]

theorem bin_logic (op : Insn.AluOp) (w : IntWidth) (x y : U64) :
    bin (logicOp op) w x y = clip w (op.apply x y) := by
  have he (v : U64) : BitVec.toNat v % 2^w.bitWidth = (v.setWidth w.bitWidth).toNat := by
    rw [BitVec.toNat_setWidth]
  have sub (a b : BitVec w.bitWidth) :
      a.toNat + 2^w.bitWidth - b.toNat = 2^w.bitWidth - b.toNat + a.toNat := by omega
  apply BitVec.eq_of_toNat_eq
  rw [clip_low]
  cases op <;> simp only [bin,logicOp,evalAluOp,modulus,UInt64.toNat_ofBitVec,
    UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w.bitWidth))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w))),Insn.AluOp.apply,he]
  all_goals
    simp only [BitVec.setWidth_add _ _ (bits_le w), narrow_sub _ _ (bits_le w),
      BitVec.setWidth_and,BitVec.setWidth_or,BitVec.setWidth_xor,
      BitVec.toNat_add,BitVec.toNat_sub,sub,← BitVec.toNat_and,← BitVec.toNat_or,
      ← BitVec.toNat_xor,BitVec.toNat_mod_cancel]

theorem bin_mul (w : IntWidth) (x y : U64) : bin .mul w x y = clip w (x * y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [bin,evalAluOp,modulus,UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,
    UInt64.toNat_ofBitVec,clip_low,BitVec.toNat_mul,← Nat.mul_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (bits_le w))]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w.bitWidth))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)))

def basic : Insn.AluOp → LambekBackend.X86.Op
  | .add => .add | .sub => .sub | .and => .band | .or => .bor | .xor => .bxor

theorem Effect.result (w : IntWidth) (t : FileRegs) (d : X86Reg) :
    Effect (atoms (LambekBackend.X86.result w d)) t
      (t.set (reg d) (if w = .u8 ∨ w = .u16 then clip w (t.get (reg d)) else t.get (reg d))) := by
  cases w
  · exact Effect.extend .u8 t d d
  · exact Effect.extend .u16 t d d
  all_goals simp only [reduceCtorEq,or_self,↓reduceIte,set_same]; exact Effect.nil

theorem Effect.finish {xs : LambekBackend.X86.Code} {v u : U64}
    (a : Effect (atoms xs) t (t.set (reg d) v))
    (h : (if w = .u8 ∨ w = .u16 then clip w v else v) = u) :
    Effect (atoms (xs ++ LambekBackend.X86.result w d)) t (t.set (reg d) u) := by
  have r := a.atomsAppend (Effect.result w _ d)
  rw [Table.get_set_self,set_twice,h] at r
  exact r

theorem writeback_logic (op : Insn.AluOp) (w : IntWidth) (x y : U64) :
    let v := WpEnv.writeback (width w) x
      (op.apply (x.setWidth (width w).bits) (y.setWidth (width w).bits))
    (if w = .u8 ∨ w = .u16 then clip w v else v) = clip w (op.apply x y) := by
  have eq : op.apply (x.setWidth (width w).bits) (y.setWidth (width w).bits) =
      (op.apply x y).setWidth (width w).bits := by
    have le : (width w).bits ≤ 64 := width_bits w ▸ bits_le w
    cases op <;> simp [Insn.AluOp.apply,BitVec.setWidth_add _ _ le,narrow_sub _ _ le,
      BitVec.setWidth_and,BitVec.setWidth_or,BitVec.setWidth_xor]
  rw [eq]
  cases w with
  | u8 | u16 =>
    simp only [WpEnv.writeback,width,Size.bits,show (8 <ᵇ 32) = true by decide,
      show (16 <ᵇ 32) = true by decide,↓reduceIte,true_or,or_true,clip,
      IntWidth.bitWidth,IntWidth.byteWidth,Nat.reduceMul]
    rw [clip_splice (by decide)]
  | u32 | u64 => rfl

theorem Effect.basic (op : Insn.AluOp) (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (LambekBackend.X86.alu (logicOp op) w d x)) t
      (t.set (reg d) (bin (logicOp op) w (t.get (reg d)) (t.get (reg x)))) := by
  have eq : LambekBackend.X86.alu (logicOp op) w d x =
      [Atom.rr (Alu.basic op) w d x] ++ LambekBackend.X86.result w d := by cases op <;> rfl
  rw [eq,bin_logic]
  refine Effect.finish ?_ (writeback_logic op w _ _)
  apply Effect.atom (ins := User.alu op (width w) (reg d) (reg x)) (by cases op <;> rfl)
  intro n
  exact Effect.sets (fun _ => rfl) (.aluScalar op (width w) (reg d) (.reg (.low (reg x)))) rfl

theorem Effect.mul (w : IntWidth) (t : FileRegs) (d x : X86Reg) :
    Effect (atoms (LambekBackend.X86.alu .mul w d x)) t
      (t.set (reg d) (bin .mul w (t.get (reg d)) (t.get (reg x)))) := by
  rw [bin_mul]
  have narrow := by
    exact Effect.atom (t := t) (u := t.set (reg d) (((t.get (reg d)).setWidth 32 *
      (t.get (reg x)).setWidth 32).setWidth 64)) (a := .rr .imul .u32 d x) rfl
      (fun _ => Effect.sets (fun _ => rfl) .imul32 rfl)
  cases w with
  | u64 =>
    rw [clip64]
    exact Effect.atom (a := .rr .imul .u64 d x) rfl fun _ => Effect.sets (fun _ => rfl) .imul rfl
  | u8 | u16 | u32 =>
    refine Effect.finish narrow ?_
    simp only [clip,IntWidth.bitWidth,IntWidth.byteWidth,Nat.reduceMul,reduceCtorEq,
      or_self,true_or,or_true,↓reduceIte]
    rw [← BitVec.setWidth_mul _ _ (by decide : 32 ≤ 64)]
    all_goals congr 1
    all_goals rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_setWidth_of_le _ (by decide)]

end LambekX86Proof.Flat.Alu
