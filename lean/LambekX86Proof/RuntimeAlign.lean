import LambekX86Proof.RuntimeExitFree

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

/-- The mask check is exactly the power-of-two predicate, including
the explicit rejection of zero. -/
theorem validAlign (d : U64) :
    (d ≠ 0#64 ∧ (d + -1#64) &&& d = 0#64) ↔ d.toNat.IsPowerOfTwo := by
  rw [← Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo, BitVec.and_comm,
    ← BitVec.sub_eq_add_neg]
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, Bits.toNat, BitVec.toNat_ofNat]
  constructor
  · rintro ⟨nz, eq⟩
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow]; omega)] at eq
    exact ⟨nz, eq⟩
  · rintro ⟨nz, eq⟩
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simp [BitVec.usubOverflow]; omega)]
    exact ⟨nz, eq⟩

theorem roundDown (x d : U64) (power : d.toNat.IsPowerOfTwo) :
    (x &&& -d).toNat + x.toNat % d.toNat = x.toNat := by
  have pos := Nat.pos_of_isPowerOfTwo power
  have low : (x &&& (d - 1#64)).toNat = x.toNat % d.toNat := by
    unfold Bits.toNat at *
    rw [BitVec.toNat_and, BitVec.toNat_sub_of_not_usubOverflow
      (by simp [BitVec.usubOverflow]; omega)]
    obtain ⟨k, p⟩ := power
    rw [p]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have mask : d - 1#64 = ~~~(-d) := by rw [BitVec.not_eq_neg_add, BitVec.neg_neg]
  rw [← low, mask]
  have disjoint : (x &&& -d) &&& (x &&& ~~~(-d)) = 0#64 := by
    ext i
    simp
    grind only
  unfold Bits.toNat
  rw [← BitVec.toNat_add_of_and_eq_zero disjoint, BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  apply congrArg BitVec.toNat
  ext i
  simp
  grind only

def payload (base align : U64) : U64 := (base + align + 15#64) &&& -align

theorem payload_bounds {size align : U64} (fresh : Fresh v y base len)
    (power : align.toNat.IsPowerOfTwo) (length : len.toNat = size.toNat + 16 + align.toNat) :
    let p := payload base align
    base.toNat + 16 ≤ p.toNat ∧ p.toNat + size.toNat ≤ base.toNat + len.toNat ∧
    p.toNat % align.toNat = 0 ∧ p.toNat % 8 = 0 ∧ base.toNat + len.toNat ≤ 2 ^ 47 := by
  have page := fresh.aligned
  have low := fresh.low
  simp only [PageRange.stop, PageRange.of, pageOf, pagesFor, userPages, pageBytes] at low
  have pageAligned : base.toNat % 4096 = 0 := by
    simpa [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth] using page
  let sum := base + align + 15#64
  have sumEq : sum.toNat = base.toNat + align.toNat + 15 := by
    unfold Bits.toNat at *
    simp only [sum, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have pos := Nat.pos_of_isPowerOfTwo power
  have split := roundDown sum align power
  have lt := Nat.mod_lt sum.toNat pos
  have div := Nat.mod_add_div sum.toNat align.toNat
  have mul : (payload base align).toNat = align.toNat * (sum.toNat / align.toNat) := by
    change (sum &&& -align).toNat = _
    omega
  refine ⟨?_, ?_, by rw [mul, Nat.mul_mod_right], ?_, by omega⟩
  · change _ ≤ (sum &&& -align).toNat; omega
  · change (sum &&& -align).toNat + _ ≤ _; omega
  · obtain ⟨k, p⟩ := power
    by_cases large : 3 ≤ k
    · rw [mul]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
        (show 8 ∣ align.toNat by rw [p]; exact Nat.pow_dvd_pow 2 large) (Nat.dvd_mul_right _ _))
    · have small : align.toNat = 1 ∨ align.toNat = 2 ∨ align.toNat = 4 := by
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl <;> simp [p]
      change (sum &&& -align).toNat % 8 = 0
      rcases small with eq|eq|eq <;> rw [eq] at split sumEq <;> omega

end LambekX86Proof.RuntimeWP
