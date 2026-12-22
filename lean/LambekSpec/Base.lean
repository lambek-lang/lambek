/-! Shared indices, bit representations and scalar semantics of LambekIR. -/

namespace LambekSpec

abbrev Loc := Nat
abbrev VReg := Nat
abbrev CapVar := Nat
abbrev CellVar := Nat
abbrev PoolVar := Nat
abbrev BrandVar := Nat
abbrev PackVar := Nat
abbrev HandleVar := Nat
abbrev StackVar := Nat
abbrev PosVar := Nat
abbrev ShareVar := Nat
abbrev TypeId := Nat
abbrev PackId := Nat
abbrev SigId := Nat
abbrev FuncId := Nat
abbrev JoinId := Nat
abbrev PhysAddr := Nat
abbrev PC := FuncId × Nat

/-! ## Scalar and vector geometry -/

/-- Raw unrefined integer widths for flat byte memory and volatile MMIO. -/
inductive IntWidth where
  | u8 | u16 | u32 | u64
deriving DecidableEq, Repr

namespace IntWidth

def byteWidth : IntWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

def bitWidth (w : IntWidth) : Nat := w.byteWidth * 8

def mask (w : IntWidth) : UInt64 := UInt64.ofNat (256 ^ w.byteWidth - 1)

def trunc64 (w : IntWidth) (v : UInt64) : UInt64 :=
  UInt64.ofNat (v.toNat % 256 ^ w.byteWidth)

theorem byteWidth_pos (w : IntWidth) : 0 < w.byteWidth := by
  cases w <;> decide

theorem trunc64_u64 (v : UInt64) : IntWidth.u64.trunc64 v = v := by
  have hlt : v.toNat < 256 ^ 8 := v.toBitVec.isLt
  rw [trunc64, byteWidth, Nat.mod_eq_of_lt hlt, UInt64.ofNat_toNat]

end IntWidth

inductive FloatWidth where
  | f32 | f64
deriving DecidableEq, Repr

def FloatWidth.byteWidth : FloatWidth → Nat
  | .f32 => 4
  | .f64 => 8

inductive SimdWidth where
  | v128 | v256 | v512
deriving DecidableEq, Repr

def SimdWidth.byteSize : SimdWidth → Nat
  | .v128 => 16
  | .v256 => 32
  | .v512 => 64

def SimdWidth.align (w : SimdWidth) : Nat := w.byteSize

structure SimdShape where
  width : SimdWidth
  lane : IntWidth
deriving DecidableEq, Repr

namespace SimdShape

def byteSize (sh : SimdShape) : Nat := sh.width.byteSize
def align (sh : SimdShape) : Nat := sh.width.align
def laneBits (sh : SimdShape) : Nat := sh.lane.bitWidth
def laneMask (sh : SimdShape) : UInt64 := sh.lane.mask
def laneCount (sh : SimdShape) : Nat := sh.byteSize / sh.lane.byteWidth

theorem laneCount_pos (sh : SimdShape) : 0 < sh.laneCount := by
  rcases sh with ⟨w, l⟩
  cases w <;> cases l <;> decide

theorem laneCount_mul_byteWidth (sh : SimdShape) :
    sh.laneCount * sh.lane.byteWidth = sh.width.byteSize := by
  rcases sh with ⟨w, l⟩
  cases w <;> cases l <;> rfl

theorem laneCount_even (sh : SimdShape) :
    sh.laneCount / 2 + sh.laneCount / 2 = sh.laneCount := by
  rcases sh with ⟨w, l⟩
  cases w <;> cases l <;> rfl

end SimdShape

inductive BitsRep where
  | int (w : IntWidth)
  | vec (sh : SimdShape)
  | float (w : FloatWidth)
deriving DecidableEq, Repr

def BitsRep.byteSize : BitsRep → Nat
  | .int w => w.byteWidth
  | .vec sh => sh.byteSize
  | .float w => w.byteWidth

def BitsRep.align (rep : BitsRep) : Nat := rep.byteSize

inductive WordWidth where
  | w32 | w64
deriving DecidableEq, Repr

namespace WordWidth
def intWidth  : WordWidth → IntWidth | .w32 => .u32 | .w64 => .u64
def byteWidth (w : WordWidth) : Nat := w.intWidth.byteWidth       -- 4 or 8
def bitWidth  (w : WordWidth) : Nat := w.intWidth.bitWidth        -- 32 or 64
def maxAddr   (w : WordWidth) : Nat := 256 ^ w.byteWidth          -- 2^32 or 2^64
def halfAddr  (w : WordWidth) : Nat := 2 ^ (w.bitWidth - 1)       -- 2^31 or 2^63

def argGprFloor : WordWidth → Nat | .w32 => 4 | .w64 => 6
def argVecFloor : WordWidth → Nat | .w32 => 0 | .w64 => 8

def admitsInt (ww : WordWidth) (w : IntWidth) : Bool :=
  w.byteWidth ≤ ww.byteWidth

def admitsBits (ww : WordWidth) : BitsRep → Bool
  | .int w   => ww.admitsInt w
  | .float _ => ww == .w64
  | .vec _   => ww == .w64

theorem byteWidth_pos (w : WordWidth) : 0 < w.byteWidth := by cases w <;> decide
theorem byteWidth_le_8 (w : WordWidth) : w.byteWidth ≤ 8 := by cases w <;> decide
theorem maxAddr_le_u64 (w : WordWidth) : w.maxAddr ≤ 2 ^ 64 := by cases w <;> decide
theorem trunc64_word {w : WordWidth} {v : UInt64} (h : v.toNat < w.maxAddr) :
    w.intWidth.trunc64 v = v := by
  unfold IntWidth.trunc64
  change v.toNat < 256 ^ w.intWidth.byteWidth at h
  rw [Nat.mod_eq_of_lt h, UInt64.ofNat_toNat]
end WordWidth

/-! ## Byte streams and machine traces -/

/-- Constructive list prefix relation. -/
def ListPrefix {α : Type} (p l : List α) : Prop :=
  ∃ rest, l = p ++ rest

theorem listPrefix_refl {α : Type} (l : List α) : ListPrefix l l :=
  ⟨[], (List.append_nil l).symm⟩

theorem listPrefix_nil {α : Type} (l : List α) : ListPrefix [] l :=
  ⟨l, rfl⟩

theorem listPrefix_trans {α : Type} {a b c : List α}
    (hab : ListPrefix a b) (hbc : ListPrefix b c) : ListPrefix a c := by
  obtain ⟨r1, h1⟩ := hab; obtain ⟨r2, h2⟩ := hbc
  exact ⟨r1 ++ r2, by rw [h2, h1, List.append_assoc]⟩

theorem listPrefix_append_right {α : Type} (l r : List α) : ListPrefix l (l ++ r) :=
  ⟨r, rfl⟩

/-- Constructive total indexing into a list. -/
def listGet {α : Type} : List α → Nat → Option α
  | [], _          => none
  | x :: _, 0      => some x
  | _ :: xs, n + 1 => listGet xs n

theorem list_replicate_length {α : Type} : ∀ (n : Nat) (v : α), (List.replicate n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (list_replicate_length n v)

theorem nat_beq_self (n : Nat) : (n == n) = true := Nat.beq_eq.mpr rfl

private theorem nat_mod_mul_split (n a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    n % a + a * ((n / a) % b) = n % (a * b) := by
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.div_add_mod (n / a) b
  have hlt1 := Nat.mod_lt n ha
  have hlt2 := Nat.mod_lt (n / a) hb
  have hrem_lt : n % a + a * ((n / a) % b) < a * b := by
    have hmul : a * ((n / a) % b + 1) ≤ a * b := Nat.mul_le_mul_left a hlt2
    rw [Nat.mul_succ] at hmul
    have hlt' : n % a + a * ((n / a) % b) < a + a * ((n / a) % b) :=
      Nat.add_lt_add_right hlt1 _
    rw [Nat.add_comm a] at hlt'
    exact Nat.lt_of_lt_of_le hlt' hmul
  have hdecomp : n = (n % a + a * ((n / a) % b)) + (a * b) * ((n / a) / b) := by
    calc n = a * (n / a) + n % a := h1.symm
      _ = a * (b * ((n / a) / b) + (n / a) % b) + n % a := by rw [h2]
      _ = ((a * b) * ((n / a) / b) + a * ((n / a) % b)) + n % a := by
            rw [Nat.mul_add, Nat.mul_assoc]
      _ = (n % a + a * ((n / a) % b)) + (a * b) * ((n / a) / b) := by
            rw [Nat.add_comm, Nat.add_comm ((a * b) * ((n / a) / b)), Nat.add_assoc]
  conv => rhs; rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

private theorem pow256_pos : ∀ k : Nat, 0 < 256 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow256_pos k) (by decide)

theorem uint64_toNat_ofNat_lt {n : Nat} (hlt : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt hlt

def encodeBytesNat : Nat → Nat → List UInt8
  | 0, _     => []
  | k + 1, n => UInt8.ofNat (n % 256) :: encodeBytesNat k (n / 256)

def decodeBytesNat : List UInt8 → Nat
  | []      => 0
  | b :: bs => b.toNat + 256 * decodeBytesNat bs

theorem encodeBytesNat_length : ∀ (k n : Nat), (encodeBytesNat k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (encodeBytesNat_length k (n / 256))

theorem decodeBytesNat_lt : ∀ (bs : List UInt8), decodeBytesNat bs < 256 ^ bs.length
  | [] => Nat.zero_lt_one
  | b :: bs => by
    dsimp [decodeBytesNat, List.length]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ bs.length) 256]
    have hmul : 256 * (decodeBytesNat bs + 1) ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_left 256 (decodeBytesNat_lt bs)
    rw [Nat.mul_succ] at hmul
    have hlt' : b.toNat + 256 * decodeBytesNat bs < 256 + 256 * decodeBytesNat bs :=
      Nat.add_lt_add_right b.toBitVec.isLt _
    rw [Nat.add_comm 256] at hlt'
    exact Nat.lt_of_lt_of_le hlt' hmul

theorem decodeBytesNat_encodeBytesNat : ∀ (k n : Nat),
    decodeBytesNat (encodeBytesNat k n) = n % 256 ^ k
  | 0, n => (Nat.mod_one n).symm
  | k + 1, n => by
    dsimp [encodeBytesNat, decodeBytesNat]
    change (n % 256) % 256 + 256 * decodeBytesNat (encodeBytesNat k (n / 256)) = n % 256 ^ (k + 1)
    rw [Nat.mod_mod, decodeBytesNat_encodeBytesNat k (n / 256), Nat.pow_succ,
        Nat.mul_comm (256 ^ k) 256]
    exact nat_mod_mul_split n 256 (256 ^ k) (by decide) (pow256_pos k)

theorem encodeBytesNat_decodeBytesNat : ∀ (bs : List UInt8),
    encodeBytesNat bs.length (decodeBytesNat bs) = bs
  | [] => rfl
  | b :: bs => by
    dsimp [List.length, decodeBytesNat, encodeBytesNat]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hmod : (b.toNat + 256 * decodeBytesNat bs) % 256 = b.toNat := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hdiv : (b.toNat + 256 * decodeBytesNat bs) / 256 = decodeBytesNat bs := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hmod, hdiv, UInt8.ofNat_toNat, encodeBytesNat_decodeBytesNat bs]

def encodeWidth (w : IntWidth) (v : UInt64) : List UInt8 :=
  encodeBytesNat w.byteWidth v.toNat

def decodeWidth (w : IntWidth) (bs : List UInt8) : Option UInt64 :=
  if bs.length == w.byteWidth then some (UInt64.ofNat (decodeBytesNat bs)) else none

theorem encodeWidth_length (w : IntWidth) (v : UInt64) :
    (encodeWidth w v).length = w.byteWidth :=
  encodeBytesNat_length w.byteWidth v.toNat

theorem decodeWidth_encodeWidth (w : IntWidth) (v : UInt64) :
    decodeWidth w (encodeWidth w v) = some (w.trunc64 v) := by
  unfold decodeWidth encodeWidth IntWidth.trunc64
  simp only [encodeBytesNat_length, nat_beq_self, ↓reduceIte, decodeBytesNat_encodeBytesNat]

theorem decodeWidth_encodeWidth_u64 (v : UInt64) :
    decodeWidth .u64 (encodeWidth .u64 v) = some v := by
  rw [decodeWidth_encodeWidth, IntWidth.trunc64_u64]

theorem encodeWidth_decodeWidth {w : IntWidth} {bs : List UInt8} {v : UInt64}
    (h : decodeWidth w bs = some v) : encodeWidth w v = bs := by
  unfold decodeWidth at h
  cases hlen : (bs.length == w.byteWidth) with
  | false => rw [hlen] at h; contradiction
  | true =>
    simp only [hlen, ↓reduceIte] at h
    injection h with hv; subst hv
    have hblen : bs.length = w.byteWidth := Nat.beq_eq.mp hlen
    have hpow : 256 ^ w.byteWidth ≤ 2 ^ 64 := by cases w <;> decide
    have hlt : decodeBytesNat bs < 2 ^ 64 := Nat.lt_of_lt_of_le (hblen ▸ decodeBytesNat_lt bs) hpow
    unfold encodeWidth
    rw [uint64_toNat_ofNat_lt hlt, ← hblen]
    exact encodeBytesNat_decodeBytesNat bs

/-- Fixed-width little-endian access. Decoding requires exactly one scalar. -/
abbrev encodeLE := encodeWidth
abbrev decodeLE := decodeWidth

theorem encodeLE_length (w : IntWidth) (v : UInt64) :
    (encodeLE w v).length = w.byteWidth := encodeWidth_length w v

theorem decodeLE_encodeLE (w : IntWidth) (v : UInt64) :
    decodeLE w (encodeLE w v) = some (w.trunc64 v) := decodeWidth_encodeWidth w v

theorem decodeLE_encodeLE_u64 (v : UInt64) :
    decodeLE .u64 (encodeLE .u64 v) = some v := decodeWidth_encodeWidth_u64 v

theorem encodeLE_decodeLE {w : IntWidth} {bs : List UInt8} {v : UInt64}
    (h : decodeLE w bs = some v) : encodeLE w v = bs := encodeWidth_decodeWidth h

/-! ## Scalar operations -/

inductive UnOp where
  | bnot  (w : IntWidth)
  | trunc (w : IntWidth)
  | sext  (w : IntWidth)
  | clz   (w : IntWidth)
  | ctz   (w : IntWidth)
  | bswap (w : IntWidth)
  | popcnt (w : IntWidth)
deriving DecidableEq, Repr

def UnOp.resultWidth (ww : WordWidth) : UnOp → IntWidth
  | .bnot w | .trunc w | .clz w | .ctz w | .bswap w | .popcnt w => w
  | .sext _ => ww.intWidth

private def countLeading (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if x < 2^n then countLeading x n + 1 else 0

private def countTrailing : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 == 0 then countTrailing n (x / 2) + 1 else 0

/-- Hamming weight of the low n bits of x. -/
def countOnes (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => x % 2 + countOnes (x / 2) n

private def reverseBytes : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, x, acc => reverseBytes n (x / 256) (256 * acc + x % 256)

def evalUnOp (ww : WordWidth) (op : UnOp) (x : UInt64) : UInt64 :=
  match op with
  | .bnot w =>
    let full := 256 ^ w.byteWidth
    UInt64.ofNat ((full - 1) - (x.toNat % full))
  | .clz w => w.trunc64 (UInt64.ofNat (countLeading (w.trunc64 x).toNat w.bitWidth))
  | .ctz w => w.trunc64 (UInt64.ofNat (countTrailing w.bitWidth (w.trunc64 x).toNat))
  | .popcnt w => w.trunc64 (UInt64.ofNat (countOnes x.toNat w.bitWidth))
  | .bswap w => w.trunc64 (UInt64.ofNat (reverseBytes w.byteWidth (w.trunc64 x).toNat 0))
  | .trunc w => w.trunc64 x
  | .sext w =>
    let v := (w.trunc64 x).toNat
    let half := 2 ^ (w.bitWidth - 1)
    let full := 2 ^ w.bitWidth
    ww.intWidth.trunc64 (UInt64.ofNat (if v < half then v else ww.maxAddr - full + v))

private theorem trunc64_ofNat_width (w : IntWidth) {n : Nat} (hn : n < 256 ^ w.byteWidth) :
    w.trunc64 (UInt64.ofNat n) = UInt64.ofNat n := by
  have hmax : 256 ^ w.byteWidth ≤ 2 ^ 64 := by cases w <;> decide
  unfold IntWidth.trunc64
  rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le hn hmax), Nat.mod_eq_of_lt hn]

theorem evalUnOp_trunc_idempotent (ww : WordWidth) (w : IntWidth) (x : UInt64) :
    evalUnOp ww (.trunc w) (evalUnOp ww (.trunc w) x) = evalUnOp ww (.trunc w) x :=
  trunc64_ofNat_width w (Nat.mod_lt x.toNat (by cases w <;> decide))

theorem evalUnOp_bnot_truncated (ww : WordWidth) (w : IntWidth) (x : UInt64) :
    w.trunc64 (evalUnOp ww (.bnot w) x) = evalUnOp ww (.bnot w) x := by
  dsimp only [evalUnOp]
  apply trunc64_ofNat_width
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by cases w <;> decide)

theorem evalUnOp_truncated (ww : WordWidth) (op : UnOp) (x : UInt64) :
    (op.resultWidth ww).trunc64 (evalUnOp ww op x) = evalUnOp ww op x := by
  cases op with
  | bnot w => exact evalUnOp_bnot_truncated ww w x
  | trunc w | clz w | ctz w | bswap w | popcnt w => exact evalUnOp_trunc_idempotent ww w _
  | sext _ => exact evalUnOp_trunc_idempotent ww ww.intWidth _

inductive AluOp where
  | add | sub | mul | umulhi | smulhi | and | or | xor | shl | shr | sar | rol | ror
  | eq | lt | le | slt | sle
deriving DecidableEq, Repr

/-- Reduce the signed product modulo the double-width modulus before
taking the high half. This also implements floor division for negative products. -/
def signedMulHigh (sign modulus a b : Nat) : Nat :=
  let sa := if a < sign then Int.ofNat a else Int.ofNat a - Int.ofNat modulus
  let sb := if b < sign then Int.ofNat b else Int.ofNat b - Int.ofNat modulus
  ((sa * sb) % Int.ofNat (modulus * modulus)).toNat / modulus

/-- Operands denote low-width bit patterns. Shift and rotation counts are
reduced modulo the bit width. Flipping the sign bit orders signed values. -/
def evalAluOp (op : AluOp) (w : IntWidth) (x y : UInt64) : UInt64 :=
  let modulus := 256 ^ w.byteWidth
  let bits := w.bitWidth
  let sign := 2 ^ (bits - 1)
  let a := x.toNat % modulus
  let b := y.toNat % modulus
  let k := b % bits
  let result := match op with
    | .add => a + b
    | .sub => a + modulus - b
    | .mul => a * b
    | .umulhi => (a * b) / modulus
    | .smulhi => signedMulHigh sign modulus a b
    | .and => a &&& b
    | .or  => a ||| b
    | .xor => a ^^^ b
    | .shl => a <<< k
    | .shr => a >>> k
    | .sar => if a < sign then a >>> k else (a >>> k) ||| (modulus - 2 ^ (bits - k))
    | .rol => if k = 0 then a else (a <<< k) ||| (a >>> (bits - k))
    | .ror => if k = 0 then a else (a >>> k) ||| (a <<< (bits - k))
    | .eq  => if a == b then 1 else 0
    | .lt  => if a < b then 1 else 0
    | .le  => if a ≤ b then 1 else 0
    | .slt => if (a ^^^ sign) < (b ^^^ sign) then 1 else 0
    | .sle => if (a ^^^ sign) ≤ (b ^^^ sign) then 1 else 0
  UInt64.ofNat (result % modulus)

/-- The divisor has type `nz` in the IR. Unsigned magnitudes handle even
the signed minimum divided by −1, with the quotient wrapping to the minimum. -/
def evalDivNz (ww : WordWidth) (isRem isSigned : Bool) (x y : UInt64) : UInt64 :=
  let modulus := ww.maxAddr
  let sign := ww.halfAddr
  let a := x.toNat
  let b := y.toNat
  if !isSigned then
    UInt64.ofNat (if isRem then a % b else a / b)
  else if a = sign ∧ b = modulus - 1 then
    UInt64.ofNat (if isRem then 0 else sign)
  else
    let negX := decide (a ≥ sign)
    let negY := decide (b ≥ sign)
    let absX := if negX then modulus - a else a
    let absY := if negY then modulus - b else b
    let mag := if isRem then absX % absY else absX / absY
    let neg := if isRem then negX else negX != negY
    UInt64.ofNat ((if neg then modulus - mag else mag) % modulus)

/-! ## Effects, synchronization and linkage -/

inductive EffectKind where
  | io | exit | mmio | tau | sync
deriving DecidableEq, Repr

inductive IsaFeat where
  | cx16 | avx2 | fma3 | avx512 | neon
  | ssse3 | pclmul | vpclmul | vnni | popcnt
deriving DecidableEq, Repr

/-- Hardware memory ordering for `std/sync` barriers and atomic accesses. -/
inductive SyncOrder where
  | relaxed | acquire | release | acqRel | seqCst
deriving DecidableEq, Repr

def SyncOrder.validLoad : SyncOrder → Bool
  | .relaxed | .acquire | .seqCst => true
  | .release | .acqRel => false

def SyncOrder.validStore : SyncOrder → Bool
  | .relaxed | .release | .seqCst => true
  | .acquire | .acqRel => false

def SyncOrder.validRmw : SyncOrder → Bool
  | .relaxed | .acquire | .release | .acqRel | .seqCst => true

def SyncOrder.validCas (succOrd failOrd : SyncOrder) : Bool :=
  succOrd.validRmw && failOrd.validLoad

inductive SyncScope where
  | system | dma
deriving DecidableEq, Repr

inductive SyncFenceKind where
  | acquire | release | acqRel | seqCst | storeStore
deriving DecidableEq, Repr

inductive AtomicRmwOp where
  | xchg | add | sub | and | or | xor
deriving DecidableEq, Repr

def evalAtomicRmwOp (w : IntWidth) (op : AtomicRmwOp) (old val : UInt64) : UInt64 :=
  let modulus := 256 ^ w.byteWidth
  let a := old.toNat % modulus
  let b := val.toNat % modulus
  let result := match op with
    | .xchg => b
    | .add => a + b
    | .sub => a + modulus - b
    | .and => a &&& b
    | .or  => a ||| b
    | .xor => a ^^^ b
  UInt64.ofNat (result % modulus)

inductive CallConv where
  | fast | sysv | bare
deriving DecidableEq, Repr

inductive StaticReloc where
  | fnPtr (off : Nat) (fid : FuncId)
  | staticPtr (off : Nat) (sid : Nat) (byteOff : Nat)
deriving DecidableEq, Repr

end LambekSpec
