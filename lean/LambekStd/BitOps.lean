import LambekStd.Basic
import LambekSpec.Base

namespace LambekStd.BitOps

private def countLeading (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if x < 2^n then countLeading x n + 1 else 0

private def countTrailing : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 == 0 then countTrailing n (x / 2) + 1 else 0

def clz32 (x : UInt32) : UInt32 := UInt32.ofNat (countLeading x.toNat 32)
def clz64 (x : UInt64) : UInt64 := UInt64.ofNat (countLeading x.toNat 64)
def ctz32 (x : UInt32) : UInt32 := UInt32.ofNat (countTrailing 32 x.toNat)
def ctz64 (x : UInt64) : UInt64 := UInt64.ofNat (countTrailing 64 x.toNat)

@[simp] theorem clz32_zero : clz32 0 = 32 := by decide
@[simp] theorem clz64_zero : clz64 0 = 64 := by decide
@[simp] theorem ctz32_zero : ctz32 0 = 32 := by decide
@[simp] theorem ctz64_zero : ctz64 0 = 64 := by decide

def popcnt32 (x : UInt32) : UInt32 := UInt32.ofNat (LambekSpec.countOnes x.toNat 32)
def popcnt64 (x : UInt64) : UInt64 := UInt64.ofNat (LambekSpec.countOnes x.toNat 64)

@[simp] theorem popcnt32_zero : popcnt32 0 = 0 := by decide
@[simp] theorem popcnt64_zero : popcnt64 0 = 0 := by decide
@[simp] theorem popcnt32_max : popcnt32 0xffffffff = 32 := by decide
@[simp] theorem popcnt64_max : popcnt64 0xffffffffffffffff = 64 := by decide

def select32 (cond a b : UInt32) : UInt32 := if cond = 0 then b else a
def select64 (cond a b : UInt64) : UInt64 := if cond = 0 then b else a

@[simp] theorem select32_zero (a b : UInt32) : select32 0 a b = b := rfl
@[simp] theorem select64_zero (a b : UInt64) : select64 0 a b = b := rfl

@[simp] theorem select32_ne_zero {c : UInt32} (h : c ≠ 0) (a b : UInt32) :
    select32 c a b = a := by simp [select32, h]

@[simp] theorem select64_ne_zero {c : UInt64} (h : c ≠ 0) (a b : UInt64) :
    select64 c a b = a := by simp [select64, h]

def bswap16 (x : UInt16) : UInt16 := leU16 (hi16 x) (lo16 x)
def bswap32 (x : UInt32) : UInt32 := join32 (bswap16 (hi32 x)) (bswap16 (lo32 x))
def bswap64 (x : UInt64) : UInt64 := join64 (bswap32 (hi64 x)) (bswap32 (lo64 x))

theorem bswap16_bytes (x : UInt16) : putLeU16 (bswap16 x) = (putLeU16 x).reverse := by
  simp [bswap16, putLeU16]

theorem bswap32_bytes (x : UInt32) : putLeU32 (bswap32 x) = (putLeU32 x).reverse := by
  simp [bswap32, putLeU32, bswap16_bytes]

theorem bswap64_bytes (x : UInt64) : putLeU64 (bswap64 x) = (putLeU64 x).reverse := by
  simp [bswap64, putLeU64, bswap32_bytes]

@[simp] theorem bswap16_involutive (x : UInt16) : bswap16 (bswap16 x) = x := by
  simp [bswap16]

@[simp] theorem bswap32_involutive (x : UInt32) : bswap32 (bswap32 x) = x := by
  simp [bswap32]

@[simp] theorem bswap64_involutive (x : UInt64) : bswap64 (bswap64 x) = x := by
  simp [bswap64]

def umulhi32 (x y : UInt32) : UInt32 := UInt32.ofNat (x.toNat * y.toNat / 2^32)

theorem umulhi32_eq (x y : UInt32) :
    (umulhi32 x y).toNat = (x.toNat * y.toNat) / 2^32 :=
  UInt32.toNat_ofNat_of_lt' ((Nat.div_lt_iff_lt_mul (by decide)).mpr
    (Nat.mul_lt_mul_of_lt_of_lt x.toNat_lt y.toNat_lt))

private def signed32 (a : Nat) : Int :=
  if a < 2^31 then Int.ofNat a else Int.ofNat a - Int.ofNat (2^32)

def smulhi32 (x y : UInt32) : UInt32 :=
  let modulus : Nat := 2^32
  let product := signed32 x.toNat * signed32 y.toNat
  UInt32.ofNat ((product % Int.ofNat (modulus * modulus)).toNat / modulus)

def umulhi64 (x y : UInt64) : UInt64 := UInt64.ofNat (x.toNat * y.toNat / 2^64)

theorem umulhi64_eq (x y : UInt64) :
    (umulhi64 x y).toNat = (x.toNat * y.toNat) / 2^64 :=
  UInt64.toNat_ofNat_of_lt' ((Nat.div_lt_iff_lt_mul (by decide)).mpr
    (Nat.mul_lt_mul_of_lt_of_lt x.toNat_lt y.toNat_lt))

private def signed (a : Nat) : Int :=
  if a < 2^63 then Int.ofNat a else Int.ofNat a - Int.ofNat (2^64)

/-- Take the high word of the Euclidean residue of the signed product. -/
def smulhi64 (x y : UInt64) : UInt64 :=
  let modulus : Nat := 2^64
  let product := signed x.toNat * signed y.toNat
  UInt64.ofNat ((product % Int.ofNat (modulus * modulus)).toNat / modulus)

/-- Reverse the low n bits, placing the low bit at weight 2^(n-1). -/
def bitReverseNat : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 * 2^n + bitReverseNat n (x / 2)

private theorem bitReverseNat_zero (n : Nat) : bitReverseNat n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitReverseNat, ih]

-- Once x is exhausted, only zero padding remains. Avoid constructing huge
-- powers of two even when the requested bit count exceeds the word width.
private def reverseLoop : Nat → Nat → Nat → UInt32
  | 0, _, acc => UInt32.ofNat acc
  | n+1, x, acc =>
    if x = 0 then
      if 32 ≤ n+1 then 0 else UInt32.ofNat (acc * 2^(n+1))
    else reverseLoop n (x / 2) (acc * 2 + x % 2)

def bitReverse (bits x : UInt32) : UInt32 := reverseLoop bits.toNat x.toNat 0

private theorem reverseLoop_eq (n x acc : Nat) :
    reverseLoop n x acc = UInt32.ofNat (acc * 2^n + bitReverseNat n x) := by
  induction n generalizing x acc with
  | zero => simp [reverseLoop, bitReverseNat]
  | succ n ih =>
    rw [reverseLoop]
    split
    · subst x
      simp only [bitReverseNat_zero, Nat.add_zero]
      split
      · rename_i h
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat', Nat.mod_eq_zero_of_dvd
          (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) acc)]
        rfl
      · rfl
    · rw [ih, bitReverseNat, Nat.add_mul, Nat.add_assoc, Nat.pow_succ,
        Nat.mul_assoc acc, Nat.mul_comm 2 (2^n)]

theorem bitReverse_eq (bits x : UInt32) :
    bitReverse bits x = UInt32.ofNat (bitReverseNat bits.toNat x.toNat) := by
  simp [bitReverse, reverseLoop_eq]

theorem bitReverseNat_lt (n x : Nat) : bitReverseNat n x < 2^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [bitReverseNat, Nat.pow_succ, Nat.mul_two]
    have h : x % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt x (by decide))
    apply Nat.add_lt_add_of_le_of_lt _ (ih _)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^n) h

theorem bitReverse_toNat (bits x : UInt32) (h : bits.toNat ≤ 32) :
    (bitReverse bits x).toNat = bitReverseNat bits.toNat x.toNat := by
  rw [bitReverse_eq]
  exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (bitReverseNat_lt ..)
    (Nat.pow_le_pow_right (by decide) h))

end LambekStd.BitOps
