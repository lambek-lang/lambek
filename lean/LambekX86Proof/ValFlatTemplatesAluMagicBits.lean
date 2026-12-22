import LambekX86Proof.ValFlatTemplatesAluPower

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

def signBits (b : Bool) : U64 := if b then BitVec.allOnes 64 else 0#64

theorem signShift (v : U64) :
    BitVec.sshiftRight v 63 = signBits (BitVec.msb v) := by
  have clear (u : U64) (lt : BitVec.toNat u < 2^63) : u >>> 63 = 0#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt lt,BitVec.toNat_zero])
  cases eq : BitVec.msb v
  · rw [BitVec.sshiftRight_eq_of_msb_false eq]
    rw [BitVec.msb_eq_decide,decide_eq_false_iff_not] at eq
    exact clear v (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_true eq]
  rw [BitVec.msb_eq_decide,decide_eq_true_eq] at eq
  rw [clear _ (by rw [BitVec.toNat_not]; omega)]; rfl

theorem correctSign (b : Bool) (x : U64) :
    (x ^^^ signBits b) - signBits b = negIf b x := by
  cases b
  · simp [signBits,negIf]
  change (x ^^^ BitVec.allOnes 64) - (-1#64) = -x
  rw [BitVec.xor_allOnes,BitVec.sub_eq_add_neg,BitVec.neg_neg,BitVec.neg_eq_not_add]

def mag (s : Bool) (v : U64) := negIf (s && BitVec.msb v) v

theorem mag_eq (s : Bool) (v : U64) :
    ISel.magnitude .w64 s ⟨v⟩ = BitVec.toNat (mag s v) := by
  cases s
  · rfl
  unfold mag
  rw [Bool.true_and,magNat,BitVec.msb_eq_decide]
  simp [ISel.magnitude,show WordWidth.w64.maxAddr = 2^64 by rfl,
    show WordWidth.w64.halfAddr = 2^63 by rfl]

def magicQ (m k : UInt64) (a : U64) :=
  let h := bin .umulhi .u64 a m.toBitVec
  if k.toNat == 0 then a else (((a-h) >>> 1) + h) >>> (k.toNat-1)

theorem highBound (a b : U64) : bin .umulhi .u64 a b ≤ a := by
  apply BitVec.le_def.mpr
  change (BitVec.toNat a % 2^64 * (BitVec.toNat b % 2^64) / 2^64) % 2^64 % 2^64 ≤ _
  rw [BitVec.toNat_mod_cancel,BitVec.toNat_mod_cancel,Nat.mod_mod]
  refine Nat.le_trans (Nat.mod_le ..) ?_
  calc
    _ ≤ BitVec.toNat a * 2^64 / 2^64 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt b.isLt))
    _ = _ := Nat.mul_div_cancel _ (by decide)

theorem qNat (a h : U64) (le : h ≤ a) (k : Nat) :
    BitVec.toNat ((((a-h) >>> 1) + h) >>> k) =
      ((BitVec.toNat a - BitVec.toNat h)/2 + BitVec.toNat h) >>> k := by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_add,BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le le,Nat.shiftRight_eq_div_pow _ 1]
  have := a.isLt
  have := BitVec.le_def.mp le
  rw [Nat.mod_eq_of_lt (by omega)]

theorem magicQ_eq {d m k : UInt64} {s : Bool} (valid : divConstValid d m k s = true) (x : U64) :
    magicQ m k (mag s x) = mag s x / mag s d.toBitVec := by
  have q := divConstValid_quotient valid ⟨x⟩
  have eq (a : U64) : UInt64.ofNat (BitVec.toNat a) = ⟨a⟩ := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofNat',BitVec.ofNat_toNat,BitVec.setWidth_eq]
  dsimp only at q
  rw [mag_eq,show ISel.magnitude .w64 s d = _ from mag_eq s d.toBitVec,eq] at q
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,← q]
  unfold magicQ
  split
  · rfl
  exact qNat _ _ (highBound ..) _

theorem remainder_eq (a b : U64) : a - a / b * b = a % b := by
  apply BitVec.eq_of_toNat_eq
  have e : BitVec.toNat (a / b * b) = BitVec.toNat a / BitVec.toNat b * BitVec.toNat b := by
    rw [BitVec.toNat_mul,BitVec.toNat_udiv,Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) a.isLt)]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [e]; exact Nat.div_mul_le_self ..)),
    e,BitVec.toNat_umod,Nat.mul_comm,← Nat.mod_eq_sub_mul_div]

def correction (r : Bool) (d x : U64) := BitVec.msb x != (!r && BitVec.msb d)

theorem corrected (r : Bool) (d x : U64) :
    negIf (correction r d x) (quotient r false (mag true x) (mag true d)) =
      quotient r true x d := by
  rw [signed_div]
  cases r <;> simp [correction,mag]

end LambekX86Proof.Flat.Alu
