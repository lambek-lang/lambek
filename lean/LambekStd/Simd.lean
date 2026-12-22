import LambekStd.Basic
import LambekSpec.SimdArith

/-! Lane zero is least significant. Feature witnesses have no runtime fields.
The executable reference provides all features. Extraction introduces witnesses
only on the successful edge of the corresponding hardware probe. -/
namespace LambekStd
open LambekSpec

structure FeatPclmul where deriving Repr
structure FeatAvx2 where deriving Repr
structure FeatAvx512 where deriving Repr
structure FeatVpclmul where deriving Repr
structure FeatSsse3 where deriving Repr
structure FeatVnni where deriving Repr
structure FeatNeon where deriving Repr

structure Simd128 where
  lo : UInt64
  hi : UInt64
deriving DecidableEq, Repr, Inhabited

structure Simd256 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
deriving DecidableEq, Repr, Inhabited

structure Simd512 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
deriving DecidableEq, Repr, Inhabited

namespace Simd

/-- Feature bits are independent inputs to the reference probes. -/
structure CpuCaps where
  avx512 : Bool := false
  pclmul : Bool := false
  avx2 : Bool := false
  vpclmul : Bool := false
  ssse3 : Bool := false
  vnni : Bool := false
  neon : Bool := false

def probeAvx512On (c : CpuCaps) : Option FeatAvx512 := if c.avx512 then some ⟨⟩ else none
def probePclmulOn (c : CpuCaps) : Option FeatPclmul := if c.pclmul then some ⟨⟩ else none
def probeAvx2On (c : CpuCaps) : Option FeatAvx2 := if c.avx2 then some ⟨⟩ else none
def probeVpclmulOn (c : CpuCaps) : Option FeatVpclmul := if c.vpclmul then some ⟨⟩ else none
def probeSsse3On (c : CpuCaps) : Option FeatSsse3 := if c.ssse3 then some ⟨⟩ else none
def probeVnniOn (c : CpuCaps) : Option FeatVnni := if c.vnni then some ⟨⟩ else none
def probeNeonOn (c : CpuCaps) : Option FeatNeon := if c.neon then some ⟨⟩ else none

/-- The host exercises the vector implementations. Kernel proofs must handle
both outcomes of each hardware probe. -/
opaque hostCpuCaps : CpuCaps := ⟨true, true, true, true, true, true, true⟩

@[noinline] def probeAvx512 : Option FeatAvx512 := probeAvx512On hostCpuCaps
@[noinline] def probePclmul : Option FeatPclmul := probePclmulOn hostCpuCaps
@[noinline] def probeAvx2 : Option FeatAvx2 := probeAvx2On hostCpuCaps
@[noinline] def probeVpclmul : Option FeatVpclmul := probeVpclmulOn hostCpuCaps
@[noinline] def probeSsse3 : Option FeatSsse3 := probeSsse3On hostCpuCaps
@[noinline] def probeVnni : Option FeatVnni := probeVnniOn hostCpuCaps
@[noinline] def probeNeon : Option FeatNeon := probeNeonOn hostCpuCaps

/-- Little-endian radix expansion. Reducing each digit here implements the
lane ring even for double-width products and negative residues. -/
def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 % base + base * pack base n (fun i => f (i+1))

theorem pack_congr (base n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    pack base n f = pack base n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (Nat.zero_lt_succ n), ih _ _ (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]

theorem pack_lt {base : Nat} (hb : 0 < base) (n : Nat) (f : Nat → Nat) :
    pack base n f < base^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [pack, Nat.pow_succ', Nat.add_comm]
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hb) _)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (ih _)

theorem digit_pack {base n i : Nat} (hb : 0 < base) (h : i < n) (f : Nat → Nat) :
    pack base n f / base^i % base = f i % base := by
  induction n generalizing i f with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    cases i with
    | zero => rw [pack, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_mod]
    | succ i =>
      rw [pack, Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt (Nat.mod_lt _ hb), Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ h) (fun j => f (j+1))

def digit (l : IntWidth) (x i : Nat) : Nat :=
  x / (2^l.bitWidth)^i % 2^l.bitWidth

private def tab (w : SimdWidth) (l : IntWidth) (f : Nat → Nat) :=
  pack (2^l.bitWidth) (SimdShape.laneCount ⟨w,l⟩) f

private def binary (w : SimdWidth) (l : IntWidth) (op : SimdBinOp) (x y : Nat) :=
  tab w l fun i => binLane ⟨w,l⟩ op (UInt64.ofNat (digit l x i)) (UInt64.ofNat (digit l y i))

private def shift (l : IntWidth) (op : SimdShiftOp) (x : Nat) (k : UInt64) :=
  tab .v128 l fun i =>
    shiftLane op l.bitWidth (k.toNat % l.bitWidth) (UInt64.ofNat (digit l x i))

private def widen (w : SimdWidth) (l : IntWidth) (signed high : Bool) (x : Nat) :=
  let start := if high then SimdShape.laneCount ⟨w,l.nextWidth⟩ else 0
  tab w l.nextWidth fun i => widenLane l signed (digit l x (start+i))

private def narrow (l : IntWidth) (sat : Option Bool) (x y : Nat) :=
  tab .v128 l.prevWidth fun i => narrowLane ⟨.v128,l⟩ sat (digit l (x + 2^128*y) i)

def dotLane (signedB : Bool) (x y i : Nat) :=
  let prod := fun j =>
    let b := digit .u8 y (4*i+j)
    digit .u8 x (4*i+j) * (if signedB && b ≥ 128 then 2^32 - 256 + b else b)
  prod 0 + prod 1 + prod 2 + prod 3

theorem dotLane_unsigned (a b i : Nat) (h : ∀ j, j < 4 → digit .u8 b (4*i+j) < 128) :
    dotLane true a b i = dotLane false a b i := by
  simp only [dotLane, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    decide_eq_false (Nat.not_le.mpr (h 0 (by decide))),
    decide_eq_false (Nat.not_le.mpr (h 1 (by decide))),
    decide_eq_false (Nat.not_le.mpr (h 2 (by decide))),
    decide_eq_false (Nat.not_le.mpr (h 3 (by decide)))]

private theorem join_mod (n b : Nat) : n % b + b * (n / b % b) = n % (b*b) := by
  apply Nat.add_right_cancel (m := b*b * (n / (b*b)))
  rw [Nat.mod_add_div, ← Nat.div_div_eq_div_mul, Nat.add_assoc, Nat.mul_assoc,
    ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]

private theorem join_lt {a b k : Nat} (ha : a < k) (hb : b < k) : a + k*b < k*k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha _)
    (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb)

private theorem byteIndex_lt {n i j : Nat} (hi : i < n) (hj : j < 4) : 4*i+j < 4*n := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (4*i))
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hi

private def signs (w : SimdWidth) (x : Nat) :=
  UInt64.ofNat (pack 2 w.byteSize fun i => if digit .u8 x i < 128 then 0 else 1)

private def sum32 (w : SimdWidth) (x : Nat) :=
  UInt32.ofNat (((List.range (w.byteSize / 4)).map (digit .u32 x)).sum)

private def blend (bits m a b : Nat) := (m &&& a) ||| ((2^bits - 1 - m) &&& b)

theorem clProduct_xor (a b n y : Nat) :
    clProduct (a ^^^ b) n y = clProduct a n y ^^^ clProduct b n y := by
  induction n generalizing y with
  | zero => simp [clProduct]
  | succ n ih =>
    have dbl (x z : Nat) : 2 * (x ^^^ z) = 2*x ^^^ 2*z := by
      simpa only [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm _ 2] using
        (Nat.shiftLeft_xor_distrib (a := x) (b := z) (i := 1))
    rw [clProduct, clProduct, clProduct, ih, dbl]
    split
    · rw [← Nat.xor_assoc, Nat.xor_assoc a b, Nat.xor_comm b (2 * _),
          ← Nat.xor_assoc, Nat.xor_assoc (a ^^^ _)]
    · simp

end Simd
open Simd

namespace Simd128

def bits (a : Simd128) := a.lo.toNat + 2^64 * a.hi.toNat
def wrap (n : Nat) : Simd128 := ⟨UInt64.ofNat n,UInt64.ofNat (n / 2^64)⟩

theorem bits_wrap (n : Nat) : (wrap n).bits = n % 2^128 := by
  simp only [bits, wrap, UInt64.toNat_ofNat']
  apply Nat.add_right_cancel (m := 2^128 * (n / 2^128))
  rw [Nat.mod_add_div]
  change n % 2^64 + 2^64 * (n / 2^64 % 2^64) +
    (2^64 * 2^64) * (n / (2^64 * 2^64)) = n
  rw [← Nat.div_div_eq_div_mul, Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add,
      Nat.mod_add_div, Nat.mod_add_div]

theorem bits_lt (a : Simd128) : a.bits < 2^128 := join_lt a.lo.toNat_lt a.hi.toNat_lt

theorem wrap_bits (a : Simd128) : wrap a.bits = a := by
  apply Simd128.mk.injEq _ _ _ _ |>.mpr
  constructor <;> apply UInt64.toNat.inj <;>
    simp only [bits, UInt64.toNat_ofNat', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.lo.toNat_lt,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2^64), Nat.div_eq_of_lt a.lo.toNat_lt,
      Nat.zero_add, Nat.mod_eq_of_lt a.hi.toNat_lt]

def lane (a : Simd128) (l : IntWidth) (i : Nat) := digit l a.bits i

theorem lane_tab (l : IntWidth) (f : Nat → Nat) (i : Nat)
    (hi : i < SimdShape.laneCount ⟨.v128,l⟩) :
    (wrap (tab .v128 l f)).lane l i = f i % 2^l.bitWidth := by
  have pos : 0 < 2^l.bitWidth := Nat.pow_pos (by decide)
  have size : (2^l.bitWidth)^(SimdShape.laneCount ⟨.v128,l⟩) = 2^128 := by cases l <;> decide
  rw [lane, digit, bits_wrap, ← size, tab, Nat.mod_eq_of_lt (pack_lt pos _ _)]
  exact digit_pack pos hi f

def zero : Simd128 := ⟨0,0⟩
def fromU64x2 (lo hi : UInt64) : Simd128 := ⟨lo,hi⟩
def fromU32x4 (a b c d : UInt32) : Simd128 := ⟨join64 a b,join64 c d⟩
def loU64 (a : Simd128) := a.lo
def hiU64 (a : Simd128) := a.hi

@[simp] theorem fromU64x2_lo (a b : UInt64) : (fromU64x2 a b).lo = a := rfl
@[simp] theorem fromU64x2_hi (a b : UInt64) : (fromU64x2 a b).hi = b := rfl

def splatU8 (x : UInt8) : Simd128 := wrap (tab .v128 .u8 fun _ => x.toNat)
def splatU16 (x : UInt16) : Simd128 := wrap (tab .v128 .u16 fun _ => x.toNat)
def splatU32 (x : UInt32) : Simd128 := wrap (tab .v128 .u32 fun _ => x.toNat)
def splatU64 (x : UInt64) : Simd128 := wrap (tab .v128 .u64 fun _ => x.toNat)
def extractU64_0 (a : Simd128) : UInt64 := a.lo
def extractU64_1 (a : Simd128) : UInt64 := a.hi
def extractU32_0 (a : Simd128) : UInt32 := UInt32.ofNat (digit .u32 a.bits 0)
def extractU32_1 (a : Simd128) : UInt32 := UInt32.ofNat (digit .u32 a.bits 1)
def extractU32_2 (a : Simd128) : UInt32 := UInt32.ofNat (digit .u32 a.bits 2)
def extractU32_3 (a : Simd128) : UInt32 := UInt32.ofNat (digit .u32 a.bits 3)

def xor (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .xor a.bits b.bits)
def and (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .and a.bits b.bits)
def or (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .or a.bits b.bits)
def andnot (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .andnot a.bits b.bits)
def eqU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .eq a.bits b.bits)
def eqU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .eq a.bits b.bits)
def eqU32 (a b : Simd128) : Simd128 := wrap (binary .v128 .u32 .eq a.bits b.bits)
def ltU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .lt a.bits b.bits)
def uminU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .umin a.bits b.bits)
def umaxU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .umax a.bits b.bits)
def addU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .add a.bits b.bits)
def addU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .add a.bits b.bits)
def addU32 (a b : Simd128) : Simd128 := wrap (binary .v128 .u32 .add a.bits b.bits)
def addU64 (a b : Simd128) : Simd128 := wrap (binary .v128 .u64 .add a.bits b.bits)
def subU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .sub a.bits b.bits)
def subU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .sub a.bits b.bits)
def subU32 (a b : Simd128) : Simd128 := wrap (binary .v128 .u32 .sub a.bits b.bits)
def usubSatU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .usubSat a.bits b.bits)
def usubSatU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .usubSat a.bits b.bits)
def uaddSatU8 (a b : Simd128) : Simd128 := wrap (binary .v128 .u8 .uaddSat a.bits b.bits)
def uaddSatU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .uaddSat a.bits b.bits)
def mulU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .mul a.bits b.bits)
def mulU32 (a b : Simd128) : Simd128 := wrap (binary .v128 .u32 .mul a.bits b.bits)
def umulhiU16 (a b : Simd128) : Simd128 := wrap (binary .v128 .u16 .umulhi a.bits b.bits)

def shlU16 (a : Simd128) (k : UInt64) : Simd128 := wrap (shift .u16 .shl a.bits k)
def shrU16 (a : Simd128) (k : UInt64) : Simd128 := wrap (shift .u16 .shr a.bits k)
def shlU32 (a : Simd128) (k : UInt64) : Simd128 := wrap (shift .u32 .shl a.bits k)
def shrU32 (a : Simd128) (k : UInt64) : Simd128 := wrap (shift .u32 .shr a.bits k)
def hsumU32 (a : Simd128) : UInt32 := sum32 .v128 a.bits
def bitmaskU8 (a : Simd128) : UInt64 := signs .v128 a.bits
def permute (a idx : Simd128) : Simd128 :=
  wrap (tab .v128 .u8 fun i => digit .u8 a.bits (digit .u8 idx.bits i))
def select (m a b : Simd128) : Simd128 := wrap (blend 128 m.bits a.bits b.bits)
def dot4U8 (a b : Simd128) : Simd128 := wrap (tab .v128 .u32 (dotLane false a.bits b.bits))
def dot4I8 (a b : Simd128) : Simd128 := wrap (tab .v128 .u32 (dotLane true a.bits b.bits))

def widenU8ToU16Lo (a : Simd128) : Simd128 := wrap (widen .v128 .u8 false false a.bits)
def widenU8ToU16Hi (a : Simd128) : Simd128 := wrap (widen .v128 .u8 false true a.bits)
def widenU16ToU32Lo (a : Simd128) : Simd128 := wrap (widen .v128 .u16 false false a.bits)
def widenU16ToU32Hi (a : Simd128) : Simd128 := wrap (widen .v128 .u16 false true a.bits)
def widenI8ToI16Lo (a : Simd128) : Simd128 := wrap (widen .v128 .u8 true false a.bits)
def widenI8ToI16Hi (a : Simd128) : Simd128 := wrap (widen .v128 .u8 true true a.bits)
def widenI16ToI32Lo (a : Simd128) : Simd128 := wrap (widen .v128 .u16 true false a.bits)
def widenI16ToI32Hi (a : Simd128) : Simd128 := wrap (widen .v128 .u16 true true a.bits)
def narrowU16ToU8 (a b : Simd128) : Simd128 := wrap (narrow .u16 none a.bits b.bits)
def narrowU16ToU8Sat (a b : Simd128) : Simd128 := wrap (narrow .u16 (some false) a.bits b.bits)
def narrowU32ToU16 (a b : Simd128) : Simd128 := wrap (narrow .u32 none a.bits b.bits)
def narrowU32ToU16Sat (a b : Simd128) : Simd128 := wrap (narrow .u32 (some false) a.bits b.bits)

/-- Extract a window of a followed by b. Extraction requires a literal 1..15. -/
def alignr (a b : Simd128) (imm : Nat) : Simd128 :=
  if 0 < imm ∧ imm < 16 then wrap ((a.bits + 2^128 * b.bits) / 256^imm) else zero

/-- Suffixes spell the immediate in hexadecimal. Bit 0 selects a, bit 4 selects b. -/
def clmul00 (_ : FeatPclmul) (a b : Simd128) : Simd128 := wrap (clProduct a.lo.toNat 64 b.lo.toNat)
def clmul01 (_ : FeatPclmul) (a b : Simd128) : Simd128 := wrap (clProduct a.hi.toNat 64 b.lo.toNat)
def clmul10 (_ : FeatPclmul) (a b : Simd128) : Simd128 := wrap (clProduct a.lo.toNat 64 b.hi.toNat)
def clmul11 (_ : FeatPclmul) (a b : Simd128) : Simd128 := wrap (clProduct a.hi.toNat 64 b.hi.toNat)

theorem clmul00_eq (tok : FeatPclmul) (a b : Simd128) :
    clmul00 tok a b = wrap (clProduct a.lo.toNat 64 b.lo.toNat) := rfl

theorem usubSatU16_lane (a b : Simd128) (i : Nat) (hi : i < 8) :
    (usubSatU16 a b).lane .u16 i = a.lane .u16 i - b.lane .u16 i := by
  have bound (x : Simd128) : x.lane .u16 i < 2^16 := Nat.mod_lt _ (by decide : 0 < 2^16)
  have word (x : Simd128) := UInt64.toNat_ofNat_of_lt'
    (Nat.lt_trans (bound x) (by decide : 2^16 < UInt64.size))
  rw [usubSatU16, binary, lane_tab _ _ _ hi]
  change ((UInt64.ofNat (a.lane .u16 i)).toNat - (UInt64.ofNat (b.lane .u16 i)).toNat) % 2^16 = _
  rw [word, word, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (bound a))]

theorem dot4U8_lane (a b : Simd128) (i : Nat) (hi : i < 4) :
    (dot4U8 a b).lane .u32 i =
      (a.lane .u8 (4*i) * b.lane .u8 (4*i) + a.lane .u8 (4*i+1) * b.lane .u8 (4*i+1) +
       a.lane .u8 (4*i+2) * b.lane .u8 (4*i+2) + a.lane .u8 (4*i+3) * b.lane .u8 (4*i+3)) % 2^32 := by
  rw [dot4U8, lane_tab _ _ _ hi]
  rfl

theorem bitmaskU8_bit (a : Simd128) (i : Nat) (hi : i < 16) :
    (bitmaskU8 a).toNat.testBit i = decide (128 ≤ a.lane .u8 i) := by
  rw [bitmaskU8, signs, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow,
      decide_eq_true (Nat.lt_trans hi (by decide : 16 < 64)), Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq, digit_pack (base := 2) (n := SimdWidth.v128.byteSize) (by decide) hi]
  change decide ((if a.lane .u8 i < 128 then 0 else 1) % 2 = 1) = _
  split
  · rename_i h
    rw [decide_eq_false (Nat.not_le.mpr h)]
    rfl
  · rename_i h
    rw [decide_eq_true (Nat.le_of_not_lt h)]
    rfl

end Simd128

namespace Simd256

def bits (a : Simd256) :=
  Simd128.bits ⟨a.w0,a.w1⟩ + 2^128 * Simd128.bits ⟨a.w2,a.w3⟩

def wrap (n : Nat) : Simd256 :=
  let lo := Simd128.wrap n
  let hi := Simd128.wrap (n / 2^128)
  ⟨lo.lo,lo.hi,hi.lo,hi.hi⟩

theorem bits_wrap (n : Nat) : (wrap n).bits = n % 2^256 := by
  change (Simd128.wrap n).bits + 2^128 * (Simd128.wrap (n / 2^128)).bits = _
  rw [Simd128.bits_wrap, Simd128.bits_wrap, join_mod]

theorem bits_lt (a : Simd256) : a.bits < 2^256 :=
  join_lt (Simd128.bits_lt ⟨a.w0,a.w1⟩) (Simd128.bits_lt ⟨a.w2,a.w3⟩)

theorem wrap_bits (a : Simd256) : wrap a.bits = a := by
  let l : Simd128 := ⟨a.w0,a.w1⟩
  let h : Simd128 := ⟨a.w2,a.w3⟩
  have lo : Simd128.wrap a.bits = l := by
    rw [← Simd128.wrap_bits (Simd128.wrap _), Simd128.bits_wrap, bits,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.bits_lt, Simd128.wrap_bits]
  have hi : Simd128.wrap (a.bits / 2^128) = h := by
    rw [bits, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt l.bits_lt,
      Nat.zero_add, Simd128.wrap_bits]
  simp only [wrap, lo, hi]
  rfl

@[noinline] def lo128 (_ : FeatAvx2) (a : Simd256) : Simd128 := ⟨a.w0,a.w1⟩
@[noinline] def hi128 (_ : FeatAvx2) (a : Simd256) : Simd128 := ⟨a.w2,a.w3⟩

@[noinline] def zero (_ : FeatAvx2) : Simd256 := ⟨0,0,0,0⟩
@[noinline] def fromU64x4 (_ : FeatAvx2) (a b c d : UInt64) : Simd256 := ⟨a,b,c,d⟩

@[noinline] def fromSimd128x2 (_ : FeatAvx2) (a b : Simd128) : Simd256 :=
  ⟨a.lo,a.hi,b.lo,b.hi⟩

@[noinline] def splatU8 (_ : FeatAvx2) (x : UInt8) : Simd256 := wrap (tab .v256 .u8 fun _ => x.toNat)
@[noinline] def splatU16 (_ : FeatAvx2) (x : UInt16) : Simd256 := wrap (tab .v256 .u16 fun _ => x.toNat)
@[noinline] def splatU32 (_ : FeatAvx2) (x : UInt32) : Simd256 := wrap (tab .v256 .u32 fun _ => x.toNat)
@[noinline] def splatU64 (_ : FeatAvx2) (x : UInt64) : Simd256 := wrap (tab .v256 .u64 fun _ => x.toNat)
@[noinline] def extractU64_0 (_ : FeatAvx2) (a : Simd256) : UInt64 := a.w0
@[noinline] def extractU64_1 (_ : FeatAvx2) (a : Simd256) : UInt64 := a.w1
@[noinline] def extractU64_2 (_ : FeatAvx2) (a : Simd256) : UInt64 := a.w2
@[noinline] def extractU64_3 (_ : FeatAvx2) (a : Simd256) : UInt64 := a.w3
@[noinline] def extractU32_0 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 0)
@[noinline] def extractU32_1 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 1)
@[noinline] def extractU32_2 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 2)
@[noinline] def extractU32_3 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 3)
@[noinline] def extractU32_4 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 4)
@[noinline] def extractU32_5 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 5)
@[noinline] def extractU32_6 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 6)
@[noinline] def extractU32_7 (_ : FeatAvx2) (a : Simd256) : UInt32 := UInt32.ofNat (digit .u32 a.bits 7)

@[noinline] def xor (t : FeatAvx2) (a b : Simd256) : Simd256 :=
  fromSimd128x2 t ((lo128 t a).xor (lo128 t b)) ((hi128 t a).xor (hi128 t b))
@[noinline] def and (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .and a.bits b.bits)
@[noinline] def or (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .or a.bits b.bits)
@[noinline] def andnot (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (binary .v256 .u8 .andnot a.bits b.bits)
@[noinline] def eqU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .eq a.bits b.bits)
@[noinline] def eqU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u16 .eq a.bits b.bits)
@[noinline] def eqU32 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u32 .eq a.bits b.bits)
@[noinline] def ltU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .lt a.bits b.bits)
@[noinline] def uminU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .umin a.bits b.bits)
@[noinline] def umaxU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .umax a.bits b.bits)
@[noinline] def addU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .add a.bits b.bits)
@[noinline] def addU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u16 .add a.bits b.bits)
@[noinline] def addU32 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u32 .add a.bits b.bits)
@[noinline] def addU64 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u64 .add a.bits b.bits)
@[noinline] def subU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u8 .sub a.bits b.bits)
@[noinline] def subU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u16 .sub a.bits b.bits)
@[noinline] def subU32 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u32 .sub a.bits b.bits)
@[noinline] def usubSatU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (binary .v256 .u8 .usubSat a.bits b.bits)
@[noinline] def usubSatU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (binary .v256 .u16 .usubSat a.bits b.bits)
@[noinline] def uaddSatU8 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (binary .v256 .u8 .uaddSat a.bits b.bits)
@[noinline] def uaddSatU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (binary .v256 .u16 .uaddSat a.bits b.bits)
@[noinline] def mulU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u16 .mul a.bits b.bits)
@[noinline] def mulU32 (_ : FeatAvx2) (a b : Simd256) : Simd256 := wrap (binary .v256 .u32 .mul a.bits b.bits)
@[noinline] def umulhiU16 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (binary .v256 .u16 .umulhi a.bits b.bits)

@[noinline] def hsumU32 (_ : FeatAvx2) (a : Simd256) : UInt32 := sum32 .v256 a.bits
@[noinline] def bitmaskU8 (_ : FeatAvx2) (a : Simd256) : UInt64 := signs .v256 a.bits
@[noinline] def permute (_ : FeatAvx2) (a idx : Simd256) : Simd256 :=
  wrap (tab .v256 .u8 fun i => digit .u8 a.bits (digit .u8 idx.bits i))
@[noinline] def select (_ : FeatAvx2) (m a b : Simd256) : Simd256 := wrap (blend 256 m.bits a.bits b.bits)
@[noinline] def dot4U8 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (tab .v256 .u32 (dotLane false a.bits b.bits))
@[noinline] def dot4U8S (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (tab .v256 .u32 (dotLane true a.bits b.bits))
@[noinline] def dot4I8 (_ : FeatAvx2) (a b : Simd256) : Simd256 :=
  wrap (tab .v256 .u32 (dotLane true a.bits b.bits))

@[noinline] def widenU8ToU16Lo (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u8 false false a.bits)
@[noinline] def widenU8ToU16Hi (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u8 false true a.bits)
@[noinline] def widenU16ToU32Lo (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u16 false false a.bits)
@[noinline] def widenU16ToU32Hi (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u16 false true a.bits)
@[noinline] def widenI8ToI16Lo (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u8 true false a.bits)
@[noinline] def widenI8ToI16Hi (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u8 true true a.bits)
@[noinline] def widenI16ToI32Lo (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u16 true false a.bits)
@[noinline] def widenI16ToI32Hi (_ : FeatAvx2) (a : Simd256) : Simd256 :=
  wrap (widen .v256 .u16 true true a.bits)
@[noinline] def clmul00 (tok : FeatAvx2) (_ : FeatVpclmul) (a b : Simd256) : Simd256 :=
  fromSimd128x2 tok (Simd128.wrap (clProduct a.w0.toNat 64 b.w0.toNat))
    (Simd128.wrap (clProduct a.w2.toNat 64 b.w2.toNat))
@[noinline] def clmul01 (tok : FeatAvx2) (_ : FeatVpclmul) (a b : Simd256) : Simd256 :=
  fromSimd128x2 tok (Simd128.wrap (clProduct a.w1.toNat 64 b.w0.toNat))
    (Simd128.wrap (clProduct a.w3.toNat 64 b.w2.toNat))
@[noinline] def clmul10 (tok : FeatAvx2) (_ : FeatVpclmul) (a b : Simd256) : Simd256 :=
  fromSimd128x2 tok (Simd128.wrap (clProduct a.w0.toNat 64 b.w1.toNat))
    (Simd128.wrap (clProduct a.w2.toNat 64 b.w3.toNat))
@[noinline] def clmul11 (tok : FeatAvx2) (_ : FeatVpclmul) (a b : Simd256) : Simd256 :=
  fromSimd128x2 tok (Simd128.wrap (clProduct a.w1.toNat 64 b.w1.toNat))
    (Simd128.wrap (clProduct a.w3.toNat 64 b.w3.toNat))


theorem xor_eq (t : FeatAvx2) (a b : Simd256) :
    xor t a b = fromSimd128x2 t
      (Simd128.xor (lo128 t a) (lo128 t b))
      (Simd128.xor (hi128 t a) (hi128 t b)) := rfl

theorem clmul00_eq (t : FeatAvx2) (p : FeatVpclmul) (a b : Simd256) :
    clmul00 t p a b = fromSimd128x2 t
      (Simd128.clmul00 ⟨⟩ (lo128 t a) (lo128 t b))
      (Simd128.clmul00 ⟨⟩ (hi128 t a) (hi128 t b)) := rfl

theorem clmul11_eq (t : FeatAvx2) (p : FeatVpclmul) (a b : Simd256) :
    clmul11 t p a b = fromSimd128x2 t
      (Simd128.clmul11 ⟨⟩ (lo128 t a) (lo128 t b))
      (Simd128.clmul11 ⟨⟩ (hi128 t a) (hi128 t b)) := rfl

theorem dot4U8S_eq (t : FeatAvx2) (a b : Simd256)
    (h : ∀ j : Fin 32, digit .u8 b.bits j.val < 128) :
    dot4U8S t a b = dot4U8 t a b := by
  apply congrArg wrap
  apply pack_congr
  intro i hi
  change i < 8 at hi
  exact dotLane_unsigned _ _ _ (fun j hj => h ⟨4*i+j, byteIndex_lt hi hj⟩)

end Simd256

namespace Simd512

def bits (a : Simd512) :=
  Simd256.bits ⟨a.w0,a.w1,a.w2,a.w3⟩ + 2^256 * Simd256.bits ⟨a.w4,a.w5,a.w6,a.w7⟩

def wrap (n : Nat) : Simd512 :=
  let l := Simd256.wrap n
  let h := Simd256.wrap (n / 2^256)
  ⟨l.w0,l.w1,l.w2,l.w3,h.w0,h.w1,h.w2,h.w3⟩

set_option exponentiation.threshold 512 in
theorem bits_wrap (n : Nat) : (wrap n).bits = n % 2^512 := by
  change (Simd256.wrap n).bits + 2^256 * (Simd256.wrap (n / 2^256)).bits = _
  simp only [Simd256.bits_wrap, join_mod]

theorem wrap_bits (a : Simd512) : wrap a.bits = a := by
  let l : Simd256 := ⟨a.w0,a.w1,a.w2,a.w3⟩
  let h : Simd256 := ⟨a.w4,a.w5,a.w6,a.w7⟩
  have lo : Simd256.wrap a.bits = l := by
    rw [← Simd256.wrap_bits (Simd256.wrap _), Simd256.bits_wrap, bits,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.bits_lt, Simd256.wrap_bits]
  have hi : Simd256.wrap (a.bits / 2^256) = h := by
    rw [bits, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt l.bits_lt,
      Nat.zero_add, Simd256.wrap_bits]
  simp only [wrap, lo, hi]
  rfl

@[noinline] def zero (_ : FeatAvx512) : Simd512 := ⟨0,0,0,0,0,0,0,0⟩
@[noinline] def fromU64x8 (_ : FeatAvx512) (a b c d e f g h : UInt64) : Simd512 := ⟨a,b,c,d,e,f,g,h⟩

-- Cross-width constructors and projections require both width witnesses.
@[noinline] def fromSimd256x2 (_ : FeatAvx512) (_ : FeatAvx2) (a b : Simd256) : Simd512 :=
  ⟨a.w0,a.w1,a.w2,a.w3,b.w0,b.w1,b.w2,b.w3⟩
@[noinline] def lo256 (_ : FeatAvx512) (_ : FeatAvx2) (a : Simd512) : Simd256 := ⟨a.w0,a.w1,a.w2,a.w3⟩
@[noinline] def hi256 (_ : FeatAvx512) (_ : FeatAvx2) (a : Simd512) : Simd256 := ⟨a.w4,a.w5,a.w6,a.w7⟩

@[noinline] def fromSimd128x4 (_ : FeatAvx512) (a b c d : Simd128) : Simd512 :=
  ⟨a.lo,a.hi,b.lo,b.hi,c.lo,c.hi,d.lo,d.hi⟩
@[noinline] def lane0 (_ : FeatAvx512) (a : Simd512) : Simd128 := ⟨a.w0,a.w1⟩
@[noinline] def lane1 (_ : FeatAvx512) (a : Simd512) : Simd128 := ⟨a.w2,a.w3⟩
@[noinline] def lane2 (_ : FeatAvx512) (a : Simd512) : Simd128 := ⟨a.w4,a.w5⟩
@[noinline] def lane3 (_ : FeatAvx512) (a : Simd512) : Simd128 := ⟨a.w6,a.w7⟩

@[noinline] def splatU8 (_ : FeatAvx512) (x : UInt8) := wrap (tab .v512 .u8 fun _ => x.toNat)
@[noinline] def splatU32 (_ : FeatAvx512) (x : UInt32) := wrap (tab .v512 .u32 fun _ => x.toNat)
@[noinline] def addU32 (_ : FeatAvx512) (a b : Simd512) := wrap (binary .v512 .u32 .add a.bits b.bits)
@[noinline] def hsumU32 (_ : FeatAvx512) (a : Simd512) := sum32 .v512 a.bits
@[noinline] def dot4U8 (_ : FeatAvx512) (a b : Simd512) :=
  wrap (tab .v512 .u32 (dotLane false a.bits b.bits))
@[noinline] def dot4U8S (_ : FeatAvx512) (a b : Simd512) :=
  wrap (tab .v512 .u32 (dotLane true a.bits b.bits))

def lane (a : Simd512) (l : IntWidth) (i : Nat) := digit l a.bits i

set_option exponentiation.threshold 512 in
theorem lane_tab (l : IntWidth) (f : Nat → Nat) (i : Nat)
    (hi : i < SimdShape.laneCount ⟨.v512,l⟩) :
    (wrap (tab .v512 l f)).lane l i = f i % 2^l.bitWidth := by
  have pos : 0 < 2^l.bitWidth := Nat.pow_pos (by decide)
  have size : (2^l.bitWidth)^(SimdShape.laneCount ⟨.v512,l⟩) = 2^512 := by cases l <;> decide
  rw [lane, digit, bits_wrap, ← size, tab, Nat.mod_eq_of_lt (pack_lt pos _ _)]
  exact digit_pack pos hi f

theorem addU32_lane (t : FeatAvx512) (a b : Simd512) (i : Nat) (hi : i < 16) :
    (addU32 t a b).lane .u32 i = (a.lane .u32 i + b.lane .u32 i) % 2^32 := by
  have cast (v : Simd512) : (UInt64.ofNat (v.lane .u32 i)).toNat = v.lane .u32 i :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^32))
      (by decide : 2^32 < UInt64.size))
  rw [addU32, binary, lane_tab _ _ _ hi]
  change ((UInt64.ofNat (a.lane .u32 i)).toNat + (UInt64.ofNat (b.lane .u32 i)).toNat) % 2^32 = _
  rw [cast, cast]

theorem dot4U8_lane (t : FeatAvx512) (a b : Simd512) (i : Nat) (hi : i < 16) :
    (dot4U8 t a b).lane .u32 i = dotLane false a.bits b.bits i % 2^32 :=
  lane_tab .u32 _ i hi

theorem dot4U8S_lane (t : FeatAvx512) (a b : Simd512) (i : Nat) (hi : i < 16) :
    (dot4U8S t a b).lane .u32 i = dotLane true a.bits b.bits i % 2^32 :=
  lane_tab .u32 _ i hi

theorem hsumU32_eq (t : FeatAvx512) (a : Simd512) :
    hsumU32 t a = UInt32.ofNat (((List.range 16).map (a.lane .u32)).sum) := rfl

private def map₂ (t : FeatAvx512) (f : Simd128 → Simd128 → Simd128) (a b : Simd512) :=
  fromSimd128x4 t (f (lane0 t a) (lane0 t b)) (f (lane1 t a) (lane1 t b))
    (f (lane2 t a) (lane2 t b)) (f (lane3 t a) (lane3 t b))

@[noinline] def xor (t : FeatAvx512) (a b : Simd512) :=
  map₂ t Simd128.xor a b

theorem xor_eq (t : FeatAvx512) (a b : Simd512) :
    xor t a b = fromSimd128x4 t
      (Simd128.xor (lane0 t a) (lane0 t b))
      (Simd128.xor (lane1 t a) (lane1 t b))
      (Simd128.xor (lane2 t a) (lane2 t b))
      (Simd128.xor (lane3 t a) (lane3 t b)) := rfl

@[noinline] def clmul00 (t : FeatAvx512) (_ : FeatVpclmul) (a b : Simd512) :=
  map₂ t (Simd128.clmul00 ⟨⟩) a b

theorem clmul00_eq (t : FeatAvx512) (p : FeatVpclmul) (a b : Simd512) :
    clmul00 t p a b = fromSimd128x4 t
      (Simd128.clmul00 ⟨⟩ (lane0 t a) (lane0 t b))
      (Simd128.clmul00 ⟨⟩ (lane1 t a) (lane1 t b))
      (Simd128.clmul00 ⟨⟩ (lane2 t a) (lane2 t b))
      (Simd128.clmul00 ⟨⟩ (lane3 t a) (lane3 t b)) := rfl

@[noinline] def clmul01 (t : FeatAvx512) (_ : FeatVpclmul) (a b : Simd512) :=
  map₂ t (Simd128.clmul01 ⟨⟩) a b
@[noinline] def clmul10 (t : FeatAvx512) (_ : FeatVpclmul) (a b : Simd512) :=
  map₂ t (Simd128.clmul10 ⟨⟩) a b
@[noinline] def clmul11 (t : FeatAvx512) (_ : FeatVpclmul) (a b : Simd512) :=
  map₂ t (Simd128.clmul11 ⟨⟩) a b

theorem clmul11_eq (t : FeatAvx512) (p : FeatVpclmul) (a b : Simd512) :
    clmul11 t p a b = fromSimd128x4 t
      (Simd128.clmul11 ⟨⟩ (lane0 t a) (lane0 t b))
      (Simd128.clmul11 ⟨⟩ (lane1 t a) (lane1 t b))
      (Simd128.clmul11 ⟨⟩ (lane2 t a) (lane2 t b))
      (Simd128.clmul11 ⟨⟩ (lane3 t a) (lane3 t b)) := rfl

theorem dot4U8S_eq (t : FeatAvx512) (a b : Simd512)
    (h : ∀ j : Fin 64, digit .u8 b.bits j.val < 128) :
    dot4U8S t a b = dot4U8 t a b := by
  apply congrArg wrap
  apply pack_congr
  intro i hi
  change i < 16 at hi
  exact dotLane_unsigned _ _ _ (fun j hj => h ⟨4*i+j, byteIndex_lt hi hj⟩)

end Simd512

end LambekStd
