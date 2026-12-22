import LambekX86Proof.ValFlatTemplatesAluReg

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

theorem revSpec : ∃ f : Nat → Nat → Nat → Nat, (∀ (w : IntWidth) (x : UInt64),
    evalUnOp .w64 (.bswap w) x =
      w.trunc64 (UInt64.ofNat (f w.byteWidth (w.trunc64 x).toNat 0))) ∧
    (∀ x a, f 0 x a = a) ∧ ∀ n x a, f (n+1) x a = f n (x/256) (256*a+x%256) := by
  refine ⟨_,fun w x => rfl,fun x a => rfl,fun n x a => rfl⟩

def swapped (w : IntWidth) (x : U64) :=
  match w with
  | .u8 => clip .u8 x
  | .u16 => ((x.setWidth 16).rotateLeft 8).setWidth 64
  | .u32 => (Insn.reverseLanes 8 (x.setWidth 32)).setWidth 64
  | .u64 => Insn.reverseLanes 8 x

theorem swapEval (w : IntWidth) (x : U64) :
    (evalUnOp .w64 (.bswap w) ⟨x⟩).toBitVec = swapped w x := by
  obtain ⟨f,spec,base,step⟩ := revSpec
  rw [spec,← clip_word,show (w.trunc64 ⟨x⟩).toNat = BitVec.toNat (clip w x) from
    congrArg BitVec.toNat (clip_word w ⟨x⟩).symm]
  apply BitVec.eq_of_toNat_eq
  rw [clip_low,clip_low,UInt64.toBitVec_ofNat',BitVec.toNat_ofNat]
  cases w with
  | u8 =>
    rw [swapped,clip_low]
    rw [show IntWidth.u8.byteWidth = 1 by rfl,step,base,show IntWidth.u8.bitWidth = 8 by rfl,
      Nat.mod_mod_of_dvd _ (show 2^8 ∣ 2^64 by decide)]
    simp only [Nat.mul_zero,Nat.zero_add,show 2^8 = 256 by rfl,Nat.mod_mod]
  | u16 =>
    rw [swapped,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_rotateLeft,
      BitVec.toNat_setWidth]
    have h : (BitVec.toNat x % 2^16) >>> 8 < 2^8 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have e (v : Nat) : (v <<< 8) % 2^16 = (v % 256) <<< 8 := by
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,show 2^16 = 256 * 2^8 by rfl,
        Nat.mul_mod_mul_right]
    rw [show IntWidth.u16.byteWidth = 2 by rfl,step,step,base,show IntWidth.u16.bitWidth = 16 by rfl,
      Nat.mod_mod_of_dvd _ (show 2^16 ∣ 2^64 by decide),show 8 % 16 = 8 by rfl,
      show 16-8 = 8 by rfl,e,← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    generalize BitVec.toNat x % 2^16 = m at *
    rw [Nat.shiftRight_eq_div_pow] at h
    have := Nat.mod_lt m (by decide : 0 < 256)
    change m / 256 < 256 at h
    rw [show 2^8 = 256 by rfl,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : 256 * (256*0 + m%256) + m/256 < 2^16)]
    omega
  | u32 =>
    have val : BitVec.toNat (swapped .u32 x) =
        ((BitVec.toNat x % 2^32) / 16777216 % 256 + 256 *
        ((BitVec.toNat x % 2^32) / 65536 % 256 + 256 *
        ((BitVec.toNat x % 2^32) / 256 % 256 + 256 *
        ((BitVec.toNat x % 2^32) % 256 + 256 * 0)))) % 2^32 := by
      rw [swapped,BitVec.toNat_setWidth_of_le (by decide)]
      simp only [Insn.reverseLanes,Bits.ofLanes,Bits.ofList,show 32/8 = 4 by rfl,
        show List.range 4 = [0,1,2,3] by rfl,
        List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,Bits.toNat,Bits.lane,
        Bits.slice,Bits.zext,Bits.ofNat,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
        BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.reduceSub,Nat.reduceMul,
        Nat.reducePow,Nat.div_one]
    rw [val,Nat.mod_mod_of_dvd _ (show 2^IntWidth.u32.bitWidth ∣ 2^64 by decide)]
    simp only [IntWidth.byteWidth,step,base,
      show ∀ a b, 256*a+b%256 = b%256+256*a from fun _ _ => Nat.add_comm ..,
      Nat.div_div_eq_div_mul]
    rfl
  | u64 =>
    have val : BitVec.toNat (swapped .u64 x) =
        (BitVec.toNat x / 72057594037927936 % 256 + 256 *
        (BitVec.toNat x / 281474976710656 % 256 + 256 *
        (BitVec.toNat x / 1099511627776 % 256 + 256 *
        (BitVec.toNat x / 4294967296 % 256 + 256 *
        (BitVec.toNat x / 16777216 % 256 + 256 *
        (BitVec.toNat x / 65536 % 256 + 256 *
        (BitVec.toNat x / 256 % 256 + 256 *
        (BitVec.toNat x % 256 + 256 *
        0)))))))) % 2^64 := by
      rw [swapped]
      simp only [Insn.reverseLanes,Bits.ofLanes,Bits.ofList,show 64/8 = 8 by rfl,
        show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
        List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,Bits.toNat,Bits.lane,
        Bits.slice,Bits.zext,Bits.ofNat,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
        BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.reduceSub,Nat.reduceMul,
        Nat.reducePow,Nat.div_one]
    rw [val,show IntWidth.u64.bitWidth = 64 by rfl,Nat.mod_mod,BitVec.toNat_mod_cancel]
    simp only [IntWidth.byteWidth,step,base,
      show ∀ a b, 256*a+b%256 = b%256+256*a from fun _ _ => Nat.add_comm ..,
      Nat.div_div_eq_div_mul,Nat.reduceMul,Nat.add_zero,Nat.zero_add]

end LambekX86Proof.Flat.Alu
