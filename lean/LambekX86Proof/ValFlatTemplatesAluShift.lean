import LambekX86Proof.ValFlatTemplatesAluCompare

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def shiftOp : ShiftImmOp → AluOp
  | .shl => .shl | .shr => .shr | .sar => .sar | .rol => .rol | .ror => .ror

def modelShift : ShiftImmOp → Insn.ShiftOp
  | .shl => .shl | .shr => .shr | .sar => .sar | .rol => .rol | .ror => .ror

theorem sar_nat {n k : Nat} (x : BitVec n) (lt : k < n) :
    (x.sshiftRight k).toNat = if x.toNat < 2^(n-1) then x.toNat >>> k
      else (x.toNat >>> k) ||| (2^n-2^(n-k)) := by
  split
  next h =>
    rw [BitVec.sshiftRight_eq_of_msb_false (by simp [BitVec.msb_eq_decide,h]),
      BitVec.toNat_ushiftRight]
  next h =>
    have msb : x.msb = true := by rw [BitVec.msb_eq_decide,decide_eq_true_eq]; omega
    have eq : x.sshiftRight k = (x >>> k) ||| ~~~((~~~0#n) >>> k) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases yes : k+i < n <;>
        simp [BitVec.getElem_sshiftRight,
          hi, yes,msb]
    have mask : (2^n - 1) / 2^k = 2^(n-k)-1 := by
      have pos := Nat.two_pow_pos k
      have prod : 2^(n-k) * 2^k = 2^n := by rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lt)]
      have nz := Nat.two_pow_pos (n-k)
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_one_mul,prod]; omega
      · rw [Nat.sub_add_cancel nz,prod]; exact Nat.sub_one_lt (Nat.ne_of_gt (Nat.two_pow_pos n))
    rw [eq,BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_not,
      BitVec.toNat_ushiftRight,BitVec.toNat_not,BitVec.toNat_zero,Nat.sub_zero,
      Nat.shiftRight_eq_div_pow (2^n-1),mask]
    have := Nat.two_pow_pos (n-k)
    congr 1; omega

theorem bits_pos (w : IntWidth) : 0 < w.bitWidth := by cases w <;> decide

def shifted (op : ShiftImmOp) (w : IntWidth) (x : U64) (k : Nat) :=
  ((modelShift op).apply (x.setWidth w.bitWidth) k).setWidth 64

theorem bin_shift (op : ShiftImmOp) (w : IntWidth) (x y : U64) :
    bin (shiftOp op) w x y = shifted op w x (y.toNat % w.bitWidth) := by
  let k := BitVec.toNat y % w.bitWidth
  have lt : k < w.bitWidth := Nat.mod_lt _ (bits_pos w)
  have cut : BitVec.toNat y % 2^w.bitWidth % w.bitWidth = k :=
    Nat.mod_mod_of_dvd _ (show w.bitWidth ∣ 2^w.bitWidth by cases w <;> decide)
  have small (z : Nat) : z % 2^w.bitWidth % 2^64 = z % 2^w.bitWidth :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w.bitWidth))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_le w)))
  let a := x.setWidth w.bitWidth
  have ax : BitVec.toNat x % 2^w.bitWidth = a.toNat := (BitVec.toNat_setWidth ..).symm
  have right (m : Nat) : (a.toNat >>> m) % 2^w.bitWidth = a.toNat >>> m := by
    rw [← BitVec.toNat_ushiftRight,BitVec.toNat_mod_cancel]
  apply BitVec.eq_of_toNat_eq
  change _ = (BitVec.setWidth 64 ((modelShift op).apply a k)).toNat
  rw [BitVec.toNat_setWidth_of_le (bits_le w)]
  cases op <;> simp only [bin,shiftOp,modelShift,evalAluOp,modulus,UInt64.toNat_ofBitVec,
    UInt64.toBitVec_ofNat',BitVec.toNat_ofNat,small,ax,cut,Insn.ShiftOp.apply,
    Nat.min_eq_left (Nat.le_of_lt lt),Nat.mod_eq_of_lt lt,Bits.sshiftRight,BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight,right]
  case sar =>
    rw [← sar_nat a lt,BitVec.toNat_mod_cancel]
  case shr => rw [← BitVec.toNat_ushiftRight]; exact Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (bits_le w))
  all_goals
    by_cases zero : k = 0
    · simp [zero,BitVec.ushiftRight_eq_zero,BitVec.shiftLeft_eq_zero,BitVec.toNat_mod_cancel]
    simp only [zero,↓reduceIte,Nat.or_mod_two_pow,right,BitVec.toNat_or,
      BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight]

theorem shift_zero (op : ShiftImmOp) (w : IntWidth) (x : U64) :
    shifted op w x 0 = clip w x := by
  cases op <;> simp [shifted,modelShift,Insn.ShiftOp.apply,Bits.sshiftRight,
    BitVec.ushiftRight_eq_zero,BitVec.shiftLeft_eq_zero,clip]

theorem shift_imm_amount {w : IntWidth} (h : w = .u32 ∨ w = .u64) (t : FileRegs) (n : Nat) :
    WpEnv.shiftAmount (width w) t (.imm (UInt8.ofNat (n % w.bitWidth)).toBitVec) =
      n % w.bitWidth := by
  rcases h with rfl|rfl <;>
    simp only [WpEnv.shiftAmount,Bits.field,Bits.toNat,Bits.slice,Bits.zext,width,
      Insn.countBits,BitVec.ushiftRight_zero,BitVec.toNat_setWidth,UInt8.toBitVec_ofNat',
      BitVec.toNat_ofNat,IntWidth.bitWidth,IntWidth.byteWidth,Size.bits] <;> omega

theorem Effect.shiftImm (op : ShiftImmOp) (w : IntWidth) (d : X86Reg) (n : Nat)
    (h : w = .u32 ∨ w = .u64) (t : FileRegs) :
    Effect (native [.xv (NativeLower.xshiftImm op w d n h)]) t
      (t.set (reg d) (shifted op w (t.get (reg d)) (n % w.bitWidth))) := by
  apply Effect.extra rfl
  intro m
  have rule := WpEnv.Sets.shift (modelShift op) (width w) (reg d)
    (.imm (UInt8.ofNat (n % w.bitWidth)).toBitVec)
  refine Effect.sets (fun _ => rfl) rule ?_
  rw [shift_imm_amount h]
  rcases h with rfl|rfl <;> rfl

end LambekX86Proof.Flat.Alu
