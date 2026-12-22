import LambekZip.Checksum
import LambekZip.Spec
import LambekStd.LinArray
import LambekStd.BitOps

namespace LambekZip
open LambekStd

-- Use the digit equations directly, avoiding order-package instances.
theorem lowMaskBit (n i : Nat) : (2^n-1).testBit i = decide (i < n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have := Nat.two_pow_pos n
    rw [Nat.pow_succ]
    cases i with
    | zero =>
      rw [Nat.testBit_zero,show (2^n*2-1)%2 = 1 by omega]
      simp
    | succ i =>
      rw [Nat.testBit_succ,show (2^n*2-1)/2 = 2^n-1 by omega,ih]
      simp

theorem lowMask (x n : Nat) : x &&& (2^n-1) = x % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,lowMaskBit,Nat.testBit_mod_two_pow,Bool.and_comm]

theorem modDiv (m n k : Nat) : m % (n*k) / n = m / n % k := by
  cases n with
  | zero => simp
  | succ n =>
    cases k with
    | zero => simp
    | succ k =>
      have hn := Nat.succ_pos n
      have bound := Nat.mod_lt m (Nat.mul_pos hn (Nat.succ_pos k))
      conv => rhs; rw [← Nat.mod_add_div m ((n+1)*(k+1))]
      rw [Nat.mul_assoc,Nat.add_mul_div_left _ _ hn,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm (k+1) (n+1)];exact bound))]

local instance natEqBool : LawfulBEq Nat where
  eq_of_beq := (Nat.beq_eq_true_eq _ _).mp
  rfl := (Nat.beq_eq_true_eq _ _).mpr rfl

/-- Each RFC 1951 record is the payload above the code width.
The low byte is the extra width, followed by the little-endian base. -/
def lengthsBytes : ByteArray := ByteArray.mk #[
  0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 8, 0, 0,
  0, 9, 0, 0, 0, 10, 0, 0, 1, 11, 0, 0, 1, 13, 0, 0, 1, 15, 0, 0, 1, 17, 0, 0,
  2, 19, 0, 0, 2, 23, 0, 0, 2, 27, 0, 0, 2, 31, 0, 0, 3, 35, 0, 0, 3, 43, 0, 0,
  3, 51, 0, 0, 3, 59, 0, 0, 4, 67, 0, 0, 4, 83, 0, 0, 4, 99, 0, 0, 4, 115, 0, 0,
  5, 131, 0, 0, 5, 163, 0, 0, 5, 195, 0, 0, 5, 227, 0, 0, 0, 2, 1, 0]

def distancesBytes : ByteArray := ByteArray.mk #[
  0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 1, 5, 0, 0, 1, 7, 0, 0,
  2, 9, 0, 0, 2, 13, 0, 0, 3, 17, 0, 0, 3, 25, 0, 0, 4, 33, 0, 0, 4, 49, 0, 0,
  5, 65, 0, 0, 5, 97, 0, 0, 6, 129, 0, 0, 6, 193, 0, 0, 7, 1, 1, 0, 7, 129, 1, 0,
  8, 1, 2, 0, 8, 1, 3, 0, 9, 1, 4, 0, 9, 1, 6, 0, 10, 1, 8, 0, 10, 1, 12, 0,
  11, 1, 16, 0, 11, 1, 24, 0, 12, 1, 32, 0, 12, 1, 48, 0, 13, 1, 64, 0, 13, 1, 96, 0]

inductive Alphabet where
  | raw
  | lit
  | dist

@[inline] def Alphabet.width : Alphabet → UInt64
  | .lit => 11
  | _ => 10

@[inline] def Alphabet.size : Alphabet → UInt64
  | .lit => 2048
  | _ => 1024

@[inline] def Alphabet.stride : Alphabet → UInt64
  | .lit => 16
  | _ => 32

@[inline] def Alphabet.link : Alphabet → UInt32
  | .lit => 132
  | _ => 133

@[inline] def Alphabet.payload (g : Alphabet) (s : UInt64) : UInt32 :=
  match g with
  | .raw => s.toUInt32
  | .lit =>
    if s ≤ 256 then s.toUInt32 else if 285 < s then 512 else
      (RoBytes.ofByteArray lengthsBytes).readU32LE ((s-257)*4)
  | .dist =>
    if 29 < s then 0 else (RoBytes.ofByteArray distancesBytes).readU32LE (s*4)

@[inline] def Alphabet.entry (g : Alphabet) (s len : UInt64) : UInt32 :=
  let l := len.toUInt32
  match g with
  | .raw => s.toUInt32 * 256 + l
  | .lit =>
    if s < 256 then
      (0x80000000 : UInt32) + s.toUInt32 * 256 + l
    else if s = 256 then
      (0x10000000 : UInt32) + l
    else if 285 < s then
      (0x08000000 : UInt32) + l
    else
      let p := (RoBytes.ofByteArray lengthsBytes).readU32LE ((s - 257) * 4)
      (0x40000000 : UInt32) + ((p >>> 8) - 3) * 65536 + l * 256 + (l + (p &&& 255))
  | .dist =>
    if 29 < s then
      (0x08000000 : UInt32) + l
    else
      let p := (RoBytes.ofByteArray distancesBytes).readU32LE (s * 4)
      (0x80000000 : UInt32) + (p >>> 8) * 65536 + l * 256 + (l + (p &&& 255))

@[inline] def rootWord (tbl : LinU32Buf) (bits : UInt64) : UInt32 :=
  tbl.get (bits &&& 1023)

@[inline] def litRoot (tbl : LinU32Buf) (bits : UInt64) : UInt32 :=
  tbl.get (bits &&& 2047)

@[inline] def distRoot (tbl : LinU32Buf) (bits : UInt64) : UInt32 :=
  tbl.get (bits &&& 1023)

@[inline] def lookupTwoLevel (tbl : LinU32Buf) (bitBuf : UInt64) : UInt32 :=
  let word := rootWord tbl bitBuf
  if word &&& 128 = 0 then word
  else tbl.get ((word >>> 8).toUInt64 + ((bitBuf >>> 10) &&& 31))

@[inline] def lookupDistSub (tbl : LinU32Buf) (bitBuf : UInt64) (word : UInt32) : UInt32 :=
  if word &&& 128 = 0 then word
  else tbl.get ((word >>> 8).toUInt64 + ((bitBuf >>> 10) &&& 31))

/-- Distance table lookup: Bit 31 (`≥ 0x80000000`) marks a direct valid distance
leaf, combining the non-link and validity tests into one `testl; jns` branch. -/
@[inline] def lookupDist (tbl : LinU32Buf) (bitBuf : UInt64) : UInt32 :=
  let word := distRoot tbl bitBuf
  if 0x80000000 ≤ word then word
  else lookupDistSub tbl bitBuf word

@[inline] def lookupDistTwoLevel (tbl : LinU32Buf) (bitBuf : UInt64) : UInt32 :=
  let word := distRoot tbl bitBuf
  if word &&& 128 = 0 then word
  else tbl.get ((word >>> 8).toUInt64 + ((bitBuf >>> 10) &&& 31))

@[inline] def lookupLit (tbl : LinU32Buf) (bits : UInt64) : UInt32 :=
  let word := litRoot tbl bits
  if word &&& 128 = 0 then word
  else tbl.get ((word >>> 8).toUInt64 + ((bits >>> 11) &&& 15))

@[inline] def Alphabet.lookup (g : Alphabet) (tbl : LinU32Buf) (bits : UInt64) :=
  match g with
  | .lit => lookupLit tbl bits
  | .dist => lookupDistTwoLevel tbl bits
  | .raw => lookupTwoLevel tbl bits

def spread (tbl : LinU32Buf) (pos step stop : UInt64) (word : UInt32) :
    Option LinU32Buf :=
  if pos < stop then
    if tbl.get pos ≠ 0 then tbl.freeThen none
    else if pos < pos+step then spread (tbl.set pos word) (pos+step) step stop word
    else tbl.freeThen none
  else some tbl
termination_by stop.toNat - pos.toNat
decreasing_by
  exact Nat.sub_lt_sub_left (by assumption) (by assumption)

def insertCode (g : Alphabet) (tbl : LinU32Buf) (sym len rev frontier : UInt64) (code : UInt32) :
    Option LinU32Buf :=
  let word := g.entry sym len
  if len ≤ g.width then spread tbl rev (1 <<< len) g.size word
  else
    let r := rev % g.size
    let top := (code >>> (len-g.width).toUInt32).toUInt64
    if top < frontier || g.size ≤ top then tbl.freeThen none else
    let base := g.size + g.stride*(top-frontier)
    let link := base.toUInt32 * 256 + g.link
    let old := tbl.get r
    if old ≠ 0 && old ≠ link then tbl.freeThen none else
      spread (tbl.set r link) (base + rev / g.size) (1 <<< (len-g.width)) (base+g.stride) word

abbrev AlphabetResult := LinU16Buf × LinU32Buf × LinU32Buf × UInt64

def emitCodes (g : Alphabet) (lengths : LinU16Buf) (codes tbl : LinU32Buf)
    (off sym n frontier need : UInt64) : Option AlphabetResult :=
  if n = 0 then some (lengths,codes,tbl,need) else
    let len := (lengths.get (off+sym)).toUInt64
    if len = 0 then emitCodes g lengths codes tbl off (sym+1) (n-1) frontier need
    else
      let code := codes.get len
      let rev := (BitOps.bitReverse len.toUInt32 code).toUInt64
      match insertCode g tbl sym len rev frontier code with
      | none => lengths.freeThen (codes.freeThen none)
      | some tbl => emitCodes g lengths (codes.set len (code+1)) tbl off (sym+1) (n-1) frontier need
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

/-- Turn the histogram into the first code of each width in place. -/
def firstCodes (counts : LinU32Buf) (i : UInt64) (code : UInt32) : LinU32Buf :=
  if i < 16 then
    let next := (code + counts.get i) * 2
    firstCodes (counts.set i code) (i+1) next
  else counts
termination_by 16 - i.toNat
decreasing_by
  have h : i.toNat < 16 := by exact (by assumption : i < 16)
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

def histogram (lengths : LinU16Buf) (counts : LinU32Buf)
    (i n rootWidth : UInt64) (sum active : UInt32) (strict wide : Bool) :
    Option (LinU16Buf × LinU32Buf × Bool) :=
  if n = 0 then
    if sum = 32768 || (!strict && (active = 0 || (active = 1 && sum = 16384))) then
      some (lengths, counts, wide)
    else lengths.freeThen (counts.freeThen none)
  else
    let len := (lengths.get i).toUInt64
    if 15 < len then lengths.freeThen (counts.freeThen none)
    else if len = 0 then histogram lengths counts (i+1) (n-1) rootWidth sum active strict wide
    else
      let c := counts.get len
      histogram lengths (counts.set len (c+1)) (i+1) (n-1) rootWidth
        (sum + (1 <<< (15-len.toUInt32))) (active+1) strict (wide || rootWidth < len)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def clearPrefix (a : LinU32Buf) (i n : UInt64) : LinU32Buf :=
  if i < n then clearPrefix (a.set i 0) (i+1) n else a
termination_by n.toNat - i.toNat
decreasing_by
  have h : i.toNat < n.toNat := by exact (by assumption : i < n)
  have := n.toNat_lt
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  omega

/-- The remaining canonical prefixes start at the first code of
width root+1 divided by two. Each needs a full row of suffixes.
Empty and singleton alphabets need only the root. -/
def buildInto (g : Alphabet) (lengths : LinU16Buf) (off n : UInt64) (strict : Bool)
    (counts tbl : LinU32Buf) (prevUsed : UInt64) : Option AlphabetResult :=
  if n > 320 || off > lengths.len || n > lengths.len - off ||
      counts.len < 16 || prevUsed > tbl.len then
    lengths.freeThen (counts.freeThen (tbl.freeThen none))
  else
    match histogram lengths (clearPrefix counts 0 16) off n g.width 0 0 strict false with
    | none => tbl.freeThen none
    | some (lengths, counts, wide) =>
      let codes := firstCodes counts 1 0
      let frontier := if wide then (codes.get (g.width+1) >>> 1).toUInt64 else g.size
      if g.size < frontier then lengths.freeThen (codes.freeThen (tbl.freeThen none)) else
      let need := g.size + g.stride*(g.size-frontier)
      if tbl.len < need then lengths.freeThen (codes.freeThen (tbl.freeThen none)) else
      -- Clear both the previous footprint and any newly exposed slots.
      let stop := if prevUsed < need then need else prevUsed
      emitCodes g lengths codes (clearPrefix tbl 0 stop) off 0 n frontier need

@[inline] def buildAlphabetInto (a : LinU16Buf) (off n : UInt64) (strict : Bool)
    (c t : LinU32Buf) (prev : UInt64) := buildInto .raw a off n strict c t prev

@[inline] def buildLitLenInto (a : LinU16Buf) (off n : UInt64) (c t : LinU32Buf) (prev : UInt64) :=
  buildInto .lit a off n false c t prev

@[inline] def buildDistInto (a : LinU16Buf) (off n : UInt64) (c t : LinU32Buf) (prev : UInt64) :=
  buildInto .dist a off n false c t prev

def buildTable (g : Alphabet) (lengths : LinU16Buf) (off n : UInt64) (strict : Bool) :
    Option LinU32Buf :=
  match LinU32Buf.alloc 16 with
  | none => lengths.freeThen none
  | some counts =>
    match LinU32Buf.alloc 6144 with
    | none => lengths.freeThen (counts.freeThen none)
    | some tbl =>
      match buildInto g lengths off n strict counts tbl 0 with
      | none => none
      | some (a,c,t,_) => a.freeThen (c.freeThen (some t))

def buildAlphabet (lengths : LinU16Buf) (off n : UInt64) (strict : Bool) :=
  buildTable .raw lengths off n strict

def buildTwoLevel (lengths : LinU16Buf) (numSyms : UInt64) : Option LinU32Buf :=
  buildAlphabet lengths 0 numSyms false

def fillLengths (a : LinU16Buf) (off n : UInt64) (v : UInt16) : LinU16Buf :=
  if n = 0 then a else fillLengths (a.set off v) (off+1) (n-1) v
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def buildFixedLitLenTable (_ : Unit) : Option LinU32Buf :=
  match LinU16Buf.alloc 288 with
  | none => none
  | some a =>
    let a := fillLengths a 0 144 8
    let a := fillLengths a 144 112 9
    let a := fillLengths a 256 24 7
    buildTable .lit (fillLengths a 280 8 8) 0 288 false

def buildFixedDistTable (_ : Unit) : Option LinU32Buf :=
  match LinU16Buf.alloc 32 with
  | none => none
  | some a => buildTable .dist (a.fill 5) 0 32 false

/- Pointwise semantics of a row write. The zero-slot check proves that
every accepted insertion preserves all previously assigned codes. -/
def cell (a : LinU32Buf) (i : Nat) : UInt32 := a.data[i]?.getD 0

theorem get_cell (a : LinU32Buf) (i : UInt64) : a.get i = cell a i.toNat := rfl

theorem set_cell (a : LinU32Buf) (i : UInt64) (v : UInt32)
    (hi : i.toNat < a.data.size) (j : Nat) :
    cell (a.set i v) j = if j = i.toNat then v else cell a j := by
  by_cases h : j = i.toNat
  · subst j; simp [cell, LinU32Buf.set, hi]
  · simp only [cell, LinU32Buf.set, Array.getElem?_setIfInBounds_ne (Ne.symm h), ite_eq_right h]

def Written (a b : LinU32Buf) (lo step hi : Nat) (v : UInt32) : Prop :=
  b.data.size = a.data.size ∧ ∀ j,
    if lo ≤ j ∧ j < hi ∧ j % step = lo % step then cell a j = 0 ∧ cell b j = v
    else cell b j = cell a j

theorem spread_written {a b : LinU32Buf} {p d endPos : UInt64} {v : UInt32}
    (h : spread a p d endPos v = some b)
    (hs : endPos.toNat ≤ a.data.size) :
    Written a b p.toNat d.toNat endPos.toNat v := by
  rw [spread] at h
  split at h
  · rename_i hp
    have hp' := UInt64.lt_iff_toNat_lt.mp hp
    split at h
    · contradiction
    rename_i hz
    split at h
    · rename_i hd
      have hlt := UInt64.lt_iff_toNat_lt.mp hd
      have hadd : (p+d).toNat = p.toNat + d.toNat := by
        rw [UInt64.toNat_add] at hlt ⊢
        have h1 := p.toNat_lt
        have h2 := d.toNat_lt
        by_cases h' : p.toNat + d.toNat < 2^64
        · exact Nat.mod_eq_of_lt h'
        rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h'), Nat.mod_eq_of_lt (by omega)] at hlt
        omega
      obtain ⟨sz,r⟩ := spread_written h (by simpa [LinU32Buf.set] using hs)
      rw [hadd] at r
      refine ⟨by simpa [LinU32Buf.set] using sz, fun j => ?_⟩
      specialize r j
      rw [Nat.add_mod_right, set_cell _ _ _ (by omega)] at r
      by_cases hj : j = p.toNat
      · subst j
        rw [ite_eq_right (by omega : ¬ (p.toNat+d.toNat ≤ p.toNat ∧
          p.toNat < endPos.toNat ∧ p.toNat % d.toNat = p.toNat % d.toNat)), ite_eq_left rfl] at r
        exact ite_eq_left (And.intro (Nat.le_refl _) (And.intro hp' rfl)) |>.mpr
          ⟨Decidable.not_not.mp hz, r⟩
      rw [ite_eq_right hj] at r
      have hh : (p.toNat ≤ j ∧ j < endPos.toNat ∧ j % d.toNat = p.toNat % d.toNat) ↔
          (p.toNat+d.toNat ≤ j ∧ j < endPos.toNat ∧ j % d.toNat = p.toNat % d.toNat) := by
        refine ⟨fun ⟨le,lt,e⟩ => ⟨?_,lt,e⟩, fun ⟨le,r⟩ => ⟨by omega,r⟩⟩
        have he := Nat.mod_add_div j d.toNat
        rw [e] at he
        have he' := Nat.mod_add_div p.toNat d.toNat
        have hl : p.toNat / d.toNat < j / d.toNat := by
          apply Nat.lt_of_not_ge
          intro h'
          have := Nat.mul_le_mul_left d.toNat h'
          omega
        have := Nat.mul_le_mul_left d.toNat hl
        rw [Nat.mul_succ] at this
        omega
      simp only [hh]; exact r
    · contradiction
  · rename_i hp
    cases h
    refine ⟨rfl, fun j => ?_⟩
    rw [ite_eq_right (by have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hp); omega)]
termination_by endPos.toNat - p.toNat
decreasing_by exact Nat.sub_lt_sub_left (by assumption) (by assumption)

def Alphabet.bits (g : Alphabet) := g.width.toNat
def Alphabet.roots (g : Alphabet) := g.size.toNat
def Alphabet.slots (g : Alphabet) := g.stride.toNat

theorem Alphabet.radix (g : Alphabet) : 2^g.bits = g.roots := by cases g <;> rfl
theorem Alphabet.suffix (g : Alphabet) : 2^(15-g.bits) = g.slots := by cases g <;> rfl
theorem Alphabet.range (g : Alphabet) : 10 ≤ g.bits ∧ g.bits ≤ 11 := by cases g <;> decide
theorem Alphabet.dims (g : Alphabet) :
    (g.roots = 1024 ∧ g.slots = 32) ∨ (g.roots = 2048 ∧ g.slots = 16) := by
  cases g <;> decide

theorem Alphabet.positive (g : Alphabet) : 0 < g.roots := by cases g <;> decide

def Alphabet.value (g : Alphabet) (s : Nat) : Nat :=
  match g with
  | .raw => s
  | .lit => (Alphabet.lit.payload (.ofNat s)).toNat
  | .dist => (Alphabet.dist.payload (.ofNat s)).toNat

/-- All valid payloads are exactly the RFC base and extra width. -/
theorem lengths_valid : ∀ i : Fin 29,
    let p := Alphabet.lit.value (i.val+257)
    lenBase (i.val+257) = some (p/256,p%256) ∧ 3 ≤ p/256 ∧
      p%256 ≤ 5 ∧ p/256 + 2^(p%256) ≤ 259 := by decide +kernel

theorem distances_valid : ∀ i : Fin 30,
    let p := Alphabet.dist.value i.val
    distBase i.val = some (p/256,p%256) ∧ 1 ≤ p/256 ∧
      p/256 ≤ 24577 ∧ p%256 ≤ 13 := by decide +kernel

theorem small_lit {s : Nat} (hs : s ≤ 256) : Alphabet.lit.value s = s := by
  have eq : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' (by change s < 2^64; omega)
  simp only [Alphabet.value,Alphabet.payload,ite_eq_left (show UInt64.ofNat s ≤ 256 from
    UInt64.le_iff_toNat_le.mpr (eq.symm ▸ hs)),UInt64.toNat_toUInt32,eq,Nat.mod_eq_of_lt (by omega : s < 2^32)]

theorem reserved_lit {s : Nat} (hs : 285 < s) (hm : s < 320) : Alphabet.lit.value s = 512 := by
  have eq : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' (by change s < 2^64; omega)
  have lt : 285 < UInt64.ofNat s := UInt64.lt_iff_toNat_lt.mpr (eq.symm ▸ hs)
  rw [Alphabet.value,Alphabet.payload,ite_eq_right (UInt64.not_le.mpr (UInt64.lt_trans (by decide) lt)),
    ite_eq_left lt]; rfl

theorem reserved_dist {s : Nat} (hs : 29 < s) (hm : s < 320) : Alphabet.dist.value s = 0 := by
  have eq : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' (by change s < 2^64; omega)
  have lt : 29 < UInt64.ofNat s := UInt64.lt_iff_toNat_lt.mpr (eq.symm ▸ hs)
  rw [Alphabet.value,Alphabet.payload,ite_eq_left lt]; rfl

theorem valid_lit {s : Nat} (hs : 256 < s) (hm : s ≤ 285) :
    let p := Alphabet.lit.value s
    lenBase s = some (p/256,p%256) ∧ 3 ≤ p/256 ∧
      p%256 ≤ 5 ∧ p/256 + 2^(p%256) ≤ 259 := by
  have t := lengths_valid ⟨s-257,by omega⟩
  dsimp only at t
  rwa [Nat.sub_add_cancel hs] at t

theorem Alphabet.value_lt (g : Alphabet) {s : Nat} (hs : s < 320) : g.value s < 2^24 := by
  cases g with
  | raw => exact Nat.lt_trans hs (by decide)
  | lit =>
    by_cases h : s ≤ 256
    · rw [small_lit h]; omega
    by_cases k : 285 < s
    · rw [reserved_lit k hs]; decide
    have := (valid_lit (Nat.lt_of_not_ge h) (Nat.le_of_not_gt k)).2.2.2
    have := Nat.zero_le (2^(Alphabet.lit.value s % 256))
    omega
  | dist =>
    by_cases h : 29 < s
    · rw [reserved_dist h hs]; decide
    have t : Alphabet.dist.value s / 256 ≤ 24577 := (distances_valid ⟨s,by omega⟩).2.2.1
    omega

theorem Alphabet.payload_eq (g : Alphabet) (s : UInt64) :
    g.payload s = UInt32.ofNat (g.value s.toNat) := by
  cases g with
  | raw => exact UInt32.toNat_inj.mp (by rw [Alphabet.payload,UInt64.toNat_toUInt32,UInt32.toNat_ofNat'];rfl)
  | lit | dist => rw [Alphabet.value,UInt64.ofNat_toNat,UInt32.ofNat_toNat]

/-- Byte-0 field of a table leaf: code width for `.raw`/literal/EOB/reserved,
pre-summed `code_bits + extra_bits` for `.lit` lengths and `.dist` leaves. -/
def Alphabet.tag (g : Alphabet) (len s : Nat) : Nat :=
  match g with
  | .raw => len
  | .lit => if s ≤ 256 ∨ 285 < s then len else len + Alphabet.lit.value s % 256
  | .dist => if 29 < s then len else len + Alphabet.dist.value s % 256

/-- Upper 24 bits of a table leaf, carrying Bit-31/30/28 flags, base, and code width. -/
def Alphabet.pay (g : Alphabet) (len s : Nat) : Nat :=
  match g with
  | .raw => s
  | .lit =>
    if s < 256 then 0x800000 + s
    else if s = 256 then 0x100000
    else if 285 < s then 0x080000
    else 0x400000 + (Alphabet.lit.value s / 256 - 3) * 256 + len
  | .dist =>
    if 29 < s then 0x080000
    else 0x800000 + (Alphabet.dist.value s / 256) * 256 + len

theorem bit_mask_iff (w : UInt32) (k : Nat) (hk : k < 32) :
    (w &&& UInt32.ofNat (2^k) ≠ 0) ↔ (w.toNat / 2^k) % 2 = 1 := by
  have h2k : 2^k < 2^32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have hpow : (UInt32.ofNat (2^k)).toNat = 2^k := UInt32.toNat_ofNat_of_lt' h2k
  have hand : (w &&& UInt32.ofNat (2^k)).toNat = if w.toNat.testBit k then 2^k else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt32.toNat_and, hpow, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi
      cases hw : w.toNat.testBit k <;> simp
    · simp only [decide_eq_false hi, Bool.and_false]
      cases w.toNat.testBit k <;> simp [hi]
  rw [show (w &&& UInt32.ofNat (2^k) ≠ 0) ↔ (w &&& UInt32.ofNat (2^k)).toNat ≠ 0 from
    ⟨fun h z => h (UInt32.toNat_inj.mp z), fun h z => h (congrArg UInt32.toNat z)⟩,
    hand, Nat.testBit_eq_decide_div_mod_eq]
  cases h : decide ((w.toNat / 2^k) % 2 = 1)
  · simp only [Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, false_iff]
    exact of_decide_eq_false h
  · simp only [ite_true, ne_eq, Nat.ne_of_gt (Nat.two_pow_pos k), not_false_eq_true, true_iff]
    exact of_decide_eq_true h

theorem bit30_iff (w : UInt32) :
    (w &&& 0x40000000 ≠ 0) ↔ (w.toNat / 0x40000000) % 2 = 1 :=
  bit_mask_iff w 30 (by decide)

theorem bit28_iff (w : UInt32) :
    (w &&& 0x10000000 ≠ 0) ↔ (w.toNat / 0x10000000) % 2 = 1 :=
  bit_mask_iff w 28 (by decide)

def Alphabet.codeBits (g : Alphabet) (w : UInt32) : Nat :=
  match g with
  | .raw => entryTag w
  | .lit => if w &&& 0x40000000 ≠ 0 then entryPayload w % 256 else entryTag w
  | .dist => if 0x80000000 ≤ w then entryPayload w % 256 else entryTag w

theorem Alphabet.tag_bounds (g : Alphabet) {len s : Nat}
    (hl : 0 < len) (hm : len ≤ 15) (hs : s < 320) :
    0 < g.tag len s ∧ g.tag len s ≤ 28 := by
  cases g with
  | raw => dsimp only [Alphabet.tag]; exact ⟨hl, by omega⟩
  | lit =>
    dsimp only [Alphabet.tag]
    split
    · exact ⟨hl, by omega⟩
    · rename_i h
      have h1 : 256 < s := by omega
      have h2 : s ≤ 285 := by omega
      have := (valid_lit h1 h2).2.2.1
      omega
  | dist =>
    dsimp only [Alphabet.tag]
    split
    · exact ⟨hl, by omega⟩
    · rename_i h
      have hdist := (distances_valid ⟨s, by omega⟩).2.2.2
      dsimp only at hdist
      omega

theorem Alphabet.pay_lt (g : Alphabet) {len s : Nat} (hm : len ≤ 15) (hs : s < 320) :
    g.pay len s < 2^24 := by
  cases g with
  | raw => dsimp only [Alphabet.pay]; exact Nat.lt_trans hs (by decide)
  | lit =>
    dsimp only [Alphabet.pay]
    split
    · omega
    · split
      · omega
      · split
        · omega
        · have h1 : 256 < s := by omega
          have h2 : s ≤ 285 := by omega
          have := (valid_lit h1 h2).2.2.2
          have := Nat.two_pow_pos (Alphabet.lit.value s % 256)
          omega
  | dist =>
    dsimp only [Alphabet.pay]
    split
    · omega
    · have hdist := (distances_valid ⟨s, by omega⟩).2.2.1
      dsimp only at hdist
      omega

theorem Alphabet.codeBits_pack (g : Alphabet) {len s : Nat}
    (hl : 0 < len) (hm : len ≤ 15) (hs : s < 320) :
    g.codeBits (packEntry (g.tag len s) (g.pay len s)) = len := by
  have ⟨ht1, ht2⟩ := g.tag_bounds hl hm hs
  have hp := g.pay_lt hm hs
  have ⟨et, ep⟩ := unpackEntry_packEntry (tag := g.tag len s) (payload := g.pay len s)
    (by omega) hp
  have hnat : (packEntry (g.tag len s) (g.pay len s)).toNat =
      256 * g.pay len s + g.tag len s := by
    rw [packEntry, UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
  cases g with
  | raw => exact et
  | lit =>
    dsimp only [Alphabet.codeBits]
    split
    · rename_i h30
      rw [bit30_iff, hnat] at h30
      rw [ep]
      dsimp only [Alphabet.pay] at h30 ⊢
      split at h30
      · omega
      · split at h30
        · omega
        · split at h30
          · omega
          · rename_i h1 h2 h3
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            omega
    · rename_i h30
      rw [bit30_iff, hnat] at h30
      rw [et]
      dsimp only [Alphabet.tag, Alphabet.pay] at h30 ⊢
      by_cases h1 : s < 256
      · rw [ite_eq_left (show s ≤ 256 ∨ 285 < s from .inl (by omega))]
      · by_cases h2 : s = 256
        · rw [ite_eq_left (show s ≤ 256 ∨ 285 < s from .inl (by omega))]
        · by_cases h3 : 285 < s
          · rw [ite_eq_left (show s ≤ 256 ∨ 285 < s from .inr h3)]
          · exfalso
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right (show ¬ (s ≤ 256 ∨ 285 < s) by omega)] at h30
            have ⟨_, _, hve, hvl⟩ := valid_lit (by omega : 256 < s) (by omega : s ≤ 285)
            have := Nat.two_pow_pos (Alphabet.lit.value s % 256)
            have hdiv : (256 * (0x400000 + (Alphabet.lit.value s / 256 - 3) * 256 + len) +
                (len + Alphabet.lit.value s % 256)) / 0x40000000 = 1 :=
              Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hdiv] at h30; exact h30 rfl
  | dist =>
    dsimp only [Alphabet.codeBits]
    split
    · rename_i h31
      have h31' : 0x80000000 ≤ (packEntry (Alphabet.dist.tag len s) (Alphabet.dist.pay len s)).toNat := h31
      rw [hnat] at h31'
      rw [ep]
      dsimp only [Alphabet.pay] at h31' ⊢
      split at h31'
      · omega
      · rename_i hle
        rw [ite_eq_right hle]
        omega
    · rename_i h31
      have h31' : (packEntry (Alphabet.dist.tag len s) (Alphabet.dist.pay len s)).toNat < 0x80000000 :=
        UInt32.not_le.mp h31
      rw [hnat] at h31'
      rw [et]
      dsimp only [Alphabet.tag, Alphabet.pay] at h31' ⊢
      split at h31'
      · rename_i hgt
        rw [ite_eq_left hgt]
      · exfalso; omega

theorem Alphabet.entry_eq (g : Alphabet) {s len : UInt64}
    (hl : 0 < len.toNat) (hm : len.toNat ≤ 15) (hs : s.toNat < 320) :
    g.entry s len = packEntry (g.tag len.toNat s.toNat) (g.pay len.toNat s.toNat) := by
  have el : len.toUInt32.toNat = len.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
  have es : s.toUInt32.toNat = s.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
  have ⟨ht1, ht2⟩ := g.tag_bounds hl hm hs
  have hp := g.pay_lt hm hs
  apply UInt32.toNat_inj.mp
  rw [packEntry, UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
  cases g with
  | raw =>
    dsimp only [Alphabet.entry, Alphabet.tag, Alphabet.pay]
    rw [UInt32.toNat_add, UInt32.toNat_mul, es, el]
    change (s.toNat * 256 % 2^32 + len.toNat) % 2^32 = 256 * s.toNat + len.toNat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  | lit =>
    dsimp only [Alphabet.entry, Alphabet.tag, Alphabet.pay]
    by_cases h1 : s < 256
    · have h1n : s.toNat < 256 := h1
      rw [ite_eq_left h1, ite_eq_left h1n, ite_eq_left (show s.toNat ≤ 256 ∨ 285 < s.toNat from .inl (by omega)),
        UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_mul, es, el]
      change (((0x80000000 + s.toNat * 256 % 2^32) % 2^32) + len.toNat) % 2^32 =
        256 * (0x800000 + s.toNat) + len.toNat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have h1n : ¬ s.toNat < 256 := h1
      by_cases h2 : s = 256
      · have h2n : s.toNat = 256 := congrArg UInt64.toNat h2
        rw [ite_eq_right h1, ite_eq_right h1n, ite_eq_left h2, ite_eq_left h2n,
          ite_eq_left (show s.toNat ≤ 256 ∨ 285 < s.toNat from .inl (by omega)), UInt32.toNat_add, el]
        change (0x10000000 + len.toNat) % 2^32 = 256 * 0x100000 + len.toNat
        rw [Nat.mod_eq_of_lt (by omega)]
      · have h2n : s.toNat ≠ 256 := fun e => h2 (UInt64.toNat_inj.mp e)
        by_cases h3 : 285 < s
        · have h3n : 285 < s.toNat := h3
          rw [ite_eq_right h1, ite_eq_right h1n, ite_eq_right h2, ite_eq_right h2n,
            ite_eq_left h3, ite_eq_left h3n, ite_eq_left (show s.toNat ≤ 256 ∨ 285 < s.toNat from .inr h3n),
            UInt32.toNat_add, el]
          change (0x08000000 + len.toNat) % 2^32 = 256 * 0x080000 + len.toNat
          rw [Nat.mod_eq_of_lt (by omega)]
        · have h3n : ¬ 285 < s.toNat := h3
          have hlo : 256 < s.toNat := by omega
          have hhi : s.toNat ≤ 285 := by omega
          have hval : ((RoBytes.ofByteArray lengthsBytes).readU32LE ((s - 257) * 4)).toNat =
              Alphabet.lit.value s.toNat := by
            have := Alphabet.payload_eq .lit s
            dsimp only [Alphabet.payload] at this
            rw [ite_eq_right (show ¬ s ≤ 256 from UInt64.not_le.mpr (UInt64.lt_iff_toNat_lt.mpr hlo)),
              ite_eq_right h3] at this
            rw [this, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Alphabet.lit.value_lt hs) (by decide))]
          have hv := valid_lit hlo hhi
          have hp255 : (((RoBytes.ofByteArray lengthsBytes).readU32LE ((s - 257) * 4)) &&& 255).toNat =
              Alphabet.lit.value s.toNat % 256 := by
            rw [UInt32.toNat_and, hval]; exact lowMask _ 8
          have hp8 : (((RoBytes.ofByteArray lengthsBytes).readU32LE ((s - 257) * 4)) >>> 8).toNat =
              Alphabet.lit.value s.toNat / 256 := by
            rw [UInt32.toNat_shiftRight, hval, Nat.shiftRight_eq_div_pow]; rfl
          have hbase_le : Alphabet.lit.value s.toNat / 256 ≤ 258 := by
            have := Nat.two_pow_pos (Alphabet.lit.value s.toNat % 256); omega
          have hex_le : Alphabet.lit.value s.toNat % 256 ≤ 5 := hv.2.2.1
          rw [ite_eq_right h1, ite_eq_right h1n, ite_eq_right h2, ite_eq_right h2n,
            ite_eq_right h3, ite_eq_right h3n, ite_eq_right (show ¬ (s.toNat ≤ 256 ∨ 285 < s.toNat) by omega),
            UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add,
            UInt32.toNat_mul, UInt32.toNat_mul,
            UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hp8]; exact hv.2.1)),
            hp8, hp255, el]
          change (((0x40000000 + (Alphabet.lit.value s.toNat / 256 - 3) * 65536 % 2^32) % 2^32 +
              len.toNat * 256 % 2^32) % 2^32 + (len.toNat + Alphabet.lit.value s.toNat % 256) % 2^32) % 2^32 = _
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
  | dist =>
    dsimp only [Alphabet.entry, Alphabet.tag, Alphabet.pay]
    by_cases h1 : 29 < s
    · have h1n : 29 < s.toNat := h1
      rw [ite_eq_left h1, ite_eq_left h1n, ite_eq_left h1n, UInt32.toNat_add, el]
      change (0x08000000 + len.toNat) % 2^32 = 256 * 0x080000 + len.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
    · have h1n : ¬ 29 < s.toNat := h1
      have hval : ((RoBytes.ofByteArray distancesBytes).readU32LE (s * 4)).toNat =
          Alphabet.dist.value s.toNat := by
        have := Alphabet.payload_eq .dist s
        dsimp only [Alphabet.payload] at this
        rw [ite_eq_right h1] at this
        rw [this, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans (Alphabet.dist.value_lt hs) (by decide))]
      have hv := distances_valid ⟨s.toNat, by omega⟩
      dsimp only at hv
      have hp255 : (((RoBytes.ofByteArray distancesBytes).readU32LE (s * 4)) &&& 255).toNat =
          Alphabet.dist.value s.toNat % 256 := by
        rw [UInt32.toNat_and, hval]; exact lowMask _ 8
      have hp8 : (((RoBytes.ofByteArray distancesBytes).readU32LE (s * 4)) >>> 8).toNat =
          Alphabet.dist.value s.toNat / 256 := by
        rw [UInt32.toNat_shiftRight, hval, Nat.shiftRight_eq_div_pow]; rfl
      have hbase_le : Alphabet.dist.value s.toNat / 256 ≤ 24577 := hv.2.2.1
      have hex_le : Alphabet.dist.value s.toNat % 256 ≤ 13 := hv.2.2.2
      rw [ite_eq_right h1, ite_eq_right h1n, ite_eq_right h1n,
        UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_mul, UInt32.toNat_mul, hp8, hp255, el]
      change (((0x80000000 + (Alphabet.dist.value s.toNat / 256) * 65536 % 2^32) % 2^32 +
          len.toNat * 256 % 2^32) % 2^32 + (len.toNat + Alphabet.dist.value s.toNat % 256) % 2^32) % 2^32 = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

-- Rotate the reversed root space so that the live rows start at zero.
-- The rotation is a permutation even for roots occupied by short leaves.
def row (g : Alphabet) (f r : Nat) := (BitOps.bitReverseNat g.bits r + g.roots - f%g.roots) % g.roots

theorem row_lt (g : Alphabet) (f r : Nat) : row g f r < g.roots := Nat.mod_lt _ g.positive

theorem reverse_snoc (n x b : Nat) (hx : x < 2^n) (hb : b < 2) :
    BitOps.bitReverseNat (n+1) (b*2^n+x) = 2*BitOps.bitReverseNat n x + b := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
    simp [this,BitOps.bitReverseNat,Nat.mod_eq_of_lt hb]
  | succ n ih =>
    rw [BitOps.bitReverseNat, Nat.pow_succ,← Nat.mul_assoc b,Nat.mul_comm (b*2^n),Nat.mul_add_mod,
      Nat.mul_add_div (by decide : 0 < 2), ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx),
      BitOps.bitReverseNat,Nat.mul_add,← Nat.add_assoc]
    rw [Nat.mul_comm (2^n), Nat.mul_left_comm]

theorem reverse_twice (n x : Nat) (hx : x < 2^n) :
    BitOps.bitReverseNat n (BitOps.bitReverseNat n x) = x := by
  induction n generalizing x with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm
  | succ n ih =>
    conv => lhs; arg 2; rw [BitOps.bitReverseNat]
    rw [reverse_snoc _ _ _ (BitOps.bitReverseNat_lt ..)
      (Nat.mod_lt _ (by decide)),ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)]
    omega

theorem row_inj {g : Alphabet} {f r s : Nat} (hr : r < g.roots) (hs : s < g.roots)
    (e : row g f r = row g f s) : r = s := by
  rw [← g.radix] at hr hs
  unfold row at e
  have a : BitOps.bitReverseNat g.bits r < g.roots := g.radix ▸ BitOps.bitReverseNat_lt ..
  have b : BitOps.bitReverseNat g.bits s < g.roots := g.radix ▸ BitOps.bitReverseNat_lt ..
  have eq : BitOps.bitReverseNat g.bits r = BitOps.bitReverseNat g.bits s := by
    rcases g.dims with ⟨rsize,_⟩|⟨rsize,_⟩ <;> rw [rsize] at a b e <;> omega
  exact (reverse_twice g.bits r hr).symm.trans ((congrArg (BitOps.bitReverseNat g.bits) eq).trans
    (reverse_twice g.bits s hs))

theorem reverse_root (g : Alphabet) (n x : Nat) :
    BitOps.bitReverseNat (n+g.bits) x % g.roots = BitOps.bitReverseNat g.bits (x / 2^n) := by
  rw [← g.radix]
  induction n generalizing x with
  | zero => simp only [Nat.zero_add,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt (BitOps.bitReverseNat_lt ..)]
  | succ n ih =>
    rw [Nat.succ_add,BitOps.bitReverseNat,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm _ (2^g.bits),
      Nat.mul_add_mod,ih,Nat.div_div_eq_div_mul,Nat.pow_succ']

def ptr (g : Alphabet) (r : Nat) := packEntry g.link.toNat (g.roots+g.slots*r)
def slot (g : Alphabet) (f : Nat) (w : Nat) := g.roots + g.slots*row g f (w%g.roots) + w/g.roots%g.slots
def observeAt (g : Alphabet) (f : Nat) (a : LinU32Buf) (w : Nat) :=
  let x := cell a (w%g.roots)
  if x &&& 128 = 0 then x else cell a (slot g f w)

def Clean (g : Alphabet) (f : Nat) (a : LinU32Buf) : Prop :=
  ∀ w, (cell a (w%g.roots) &&& 128 ≠ 0 →
        cell a (w%g.roots) = ptr g (row g f (w%g.roots)) ∧ row g f (w%g.roots) + f < g.roots) ∧
    (cell a (w%g.roots) = 0 → row g f (w%g.roots) + f < g.roots → cell a (slot g f w) = 0) ∧
    (cell a (w%g.roots) &&& 128 = 0 → g.codeBits (cell a (w%g.roots)) ≤ g.bits)

theorem mask128 (x : UInt32) :
    (x &&& 128).toNat = entryTag x &&& 128 := by
  rw [UInt32.toNat_and]
  have h : x.toNat &&& 128 < 2^8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  change x.toNat &&& 128 = x.toNat % 2^8 &&& 128
  rw [← Nat.mod_eq_of_lt h, Nat.and_mod_two_pow]

theorem ptr_info {g : Alphabet} {r : Nat} (hr : r < g.roots) :
    ptr g r &&& 128 ≠ 0 ∧ entryPayload (ptr g r) = g.roots + g.slots*r ∧
    (ptr g r).toNat < 0x10000000 := by
  have bound : g.roots + g.slots*r < 2^24 := by
    rcases g.dims with ⟨rsize,stride⟩|⟨rsize,stride⟩ <;> simp only [rsize,stride] at * <;> omega
  have small : g.roots + g.slots*r < 0x100000 := by
    rcases g.dims with ⟨rsize,stride⟩|⟨rsize,stride⟩ <;> simp only [rsize,stride] at * <;> omega
  have ⟨t,p⟩ := unpackEntry_packEntry (tag := g.link.toNat) (by cases g <;> decide) bound
  have hlink_lt : g.link.toNat < 256 := by cases g <;> decide
  have hlt : (ptr g r).toNat < 0x10000000 := by
    rw [ptr, packEntry, UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
    omega
  refine ⟨fun h => ?_, p, hlt⟩
  have he := mask128 (ptr g r)
  rw [h, ptr,t] at he
  cases g <;> contradiction

theorem leaf_info {len sym : Nat} (hl : 0 < len) (hm : len < 128) (hs : sym < 2^24) :
    packEntry len sym &&& 128 = 0 ∧ packEntry len sym ≠ 0 := by
  have ⟨t,_⟩ := unpackEntry_packEntry (tag := len) (payload := sym) (by omega) (by omega)
  refine ⟨UInt32.toNat_inj.mp ?_, fun h => ?_⟩
  · rw [mask128,t]
    have h : len &&& 128 < 2^7 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
    rw [← Nat.mod_eq_of_lt h, Nat.and_mod_two_pow]
    change len % 2^7 &&& 0 = 0
    exact Nat.and_zero _
  · rw [h] at t
    exact Nat.ne_of_gt hl t.symm

theorem lookup_observe {g : Alphabet} {f : Nat} {a : LinU32Buf} (ha : Clean g f a) (w : UInt64) :
    g.lookup a w = observeAt g f a w.toNat := by
  have root : g.lookup a w =
      let x := cell a (w.toNat % g.roots)
      if x &&& 128 = 0 then x else
        cell a ((entryPayload x + w.toNat / g.roots % g.slots) % 2^64) := by
    have low (x : UInt64) : (x >>> 10).toNat = x.toNat / 1024 := by
      rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]; rfl
    have high (x : UInt64) : (x >>> 11).toNat = x.toNat / 2048 := by
      rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]; rfl
    cases g <;> simp only [Alphabet.lookup,lookupTwoLevel,lookupDistTwoLevel,lookupLit,
      rootWord,litRoot,distRoot,get_cell,
      UInt64.toNat_and,UInt64.toNat_add,UInt32.toNat_toUInt64,UInt32.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow,low,high,show (1023:UInt64).toNat = 2^10-1 by rfl,
      show (2047:UInt64).toNat = 2^11-1 by rfl,show (31:UInt64).toNat = 2^5-1 by rfl,
      show (15:UInt64).toNat = 2^4-1 by rfl,lowMask] <;> rfl
  rw [root]
  simp only [observeAt]
  split
  · rfl
  · rename_i h
    rw [((ha w.toNat).1 h).1,(ptr_info (row_lt g f _)).2.1]
    have := row_lt g f (w.toNat % g.roots)
    unfold slot
    congr 1
    apply Nat.mod_eq_of_lt
    rcases g.dims with ⟨rsize,stride⟩|⟨rsize,stride⟩ <;> simp only [rsize,stride] at * <;> omega

def ZeroTail (a : LinU32Buf) (n : UInt64) : Prop :=
  ∀ j, n.toNat ≤ j → cell a j = 0

def Framed (g : Alphabet) (f : Nat) (a b : LinU32Buf) : Prop :=
  ∀ j, g.roots + g.slots*(g.roots-f) ≤ j → cell b j = cell a j

def Inserted (g : Alphabet) (f : Nat) (a b : LinU32Buf) (c : Code) :=
  b.data.size = a.data.size ∧ Clean g f b ∧ Framed g f a b ∧ ∀ w,
    if w % 2^c.len = c.rev then observeAt g f a w = 0 ∧
      observeAt g f b w = packEntry (g.tag c.len c.sym) (g.pay c.len c.sym)
    else observeAt g f b w = observeAt g f a w

theorem short_insert {g : Alphabet} {f : Nat} {a b : LinU32Buf} {c : Code}
    (clean : Clean g f a) (hl : 0 < c.len) (hm : c.len ≤ g.bits) (hs : c.sym < 320)
    (hr : c.rev < 2^c.len)
    (h : Written a b c.rev (2^c.len) g.roots (packEntry (g.tag c.len c.sym) (g.pay c.len c.sym))) :
    Inserted g f a b c := by
  have hm15 : c.len ≤ 15 := by have := g.range; omega
  have ⟨ht1, ht2⟩ := g.tag_bounds hl hm15 hs
  have ⟨mask,nz⟩ := leaf_info ht1 (by omega) (g.pay_lt hm15 hs)
  have work (w : Nat) :
      ((cell b (w%g.roots) &&& 128 ≠ 0 →
        cell b (w%g.roots) = ptr g (row g f (w%g.roots)) ∧ row g f (w%g.roots) + f < g.roots) ∧
       (cell b (w%g.roots) = 0 → row g f (w%g.roots) + f < g.roots → cell b (slot g f w) = 0) ∧
       (cell b (w%g.roots) &&& 128 = 0 → g.codeBits (cell b (w%g.roots)) ≤ g.bits)) ∧
      (if w % 2^c.len = c.rev then observeAt g f a w = 0 ∧
        observeAt g f b w = packEntry (g.tag c.len c.sym) (g.pay c.len c.sym)
       else observeAt g f b w = observeAt g f a w) := by
    have root := h.2 (w%g.roots)
    have sub := h.2 (slot g f w)
    rw [ite_eq_right (by unfold slot; omega)] at sub
    rw [Nat.mod_mod_of_dvd w (show 2^c.len ∣ g.roots by rw [← g.radix]; exact Nat.pow_dvd_pow 2 hm),
      Nat.mod_eq_of_lt hr] at root
    by_cases hw : w % 2^c.len = c.rev
    · have hle : c.rev ≤ w%g.roots := by
        rw [← hw, ← Nat.mod_mod_of_dvd w (show 2^c.len ∣ g.roots by rw [← g.radix]; exact Nat.pow_dvd_pow 2 hm)]
        exact Nat.mod_le ..
      rw [ite_eq_left ⟨hle,Nat.mod_lt _ g.positive,hw⟩] at root
      simp only [hw, ite_true, root.1, root.2, observeAt, mask, nz]
      exact ⟨⟨fun h => False.elim (h rfl), fun h => False.elim h, fun _ => by
        rw [g.codeBits_pack hl hm15 hs]; exact hm⟩, rfl, trivial⟩
    · rw [ite_eq_right (fun k => hw k.2.2)] at root
      simp only [ite_eq_right hw, observeAt, root, sub]
      exact ⟨clean w,trivial⟩
  refine ⟨h.1, fun w => (work w).1, ?_, fun w => (work w).2⟩
  intro j hj
  have eq := h.2 j
  rw [ite_eq_right (fun k => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right ..) hj) k.2.1)] at eq
  exact eq

theorem long_match (g : Alphabet) (w v n : Nat) :
    w % 2^(n+g.bits) = v ↔ w%g.roots = v%g.roots ∧ w/g.roots % 2^n = v/g.roots := by
  rw [Nat.add_comm n, Nat.pow_add,g.radix]
  change w % (g.roots*2^n) = v ↔ _
  have low := Nat.mod_mod_of_dvd w (Nat.dvd_mul_right g.roots (2^n))
  have high := modDiv w g.roots (2^n)
  constructor
  · intro h; rw [h] at low high; exact ⟨low.symm, high.symm⟩
  · rintro ⟨lo,hi⟩
    rw [← Nat.mod_add_div (w % (g.roots*2^n)) g.roots, low, high, lo, hi, Nat.mod_add_div]

theorem slot_match (g : Alphabet) (f w v n : Nat) (hn : n ≤ 15-g.bits) (hv : v/g.roots < 2^n) :
    let start := g.roots + g.slots*row g f (v%g.roots)
    (start + v/g.roots ≤ slot g f w ∧ slot g f w < start+g.slots ∧
      slot g f w % 2^n = (start + v/g.roots) % 2^n) ↔ w % 2^(n+g.bits) = v := by
  dsimp only [slot]
  rw [long_match g]
  have eq (r j : Nat) : (g.roots+g.slots*r+j) % 2^n = j % 2^n := by
    have d : 2^n ∣ g.roots+g.slots*r := Nat.dvd_trans ((g.suffix ▸ Nat.pow_dvd_pow 2 hn))
      (Nat.dvd_add (by cases g <;> decide : g.slots ∣ g.roots) (Nat.dvd_mul_right g.slots r))
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.zero_add, Nat.mod_mod]
  rw [eq, eq, Nat.mod_mod_of_dvd _ (show 2^n ∣ g.slots from (g.suffix ▸ Nat.pow_dvd_pow 2 hn)), Nat.mod_eq_of_lt hv]
  have hle : w/g.roots % 2^n ≤ w/g.roots%g.slots := by
    rw [← Nat.mod_mod_of_dvd (w/g.roots) (show 2^n ∣ g.slots from (g.suffix ▸ Nat.pow_dvd_pow 2 hn))]
    exact Nat.mod_le ..
  have iff : row g f (w%g.roots) = row g f (v%g.roots) ↔ w%g.roots = v%g.roots :=
    ⟨row_inj (Nat.mod_lt _ g.positive) (Nat.mod_lt _ g.positive),congrArg _⟩
  constructor
  · rintro ⟨l,u,e⟩
    refine ⟨iff.mp ?_,e⟩
    rcases g.dims with ⟨_,hs⟩|⟨_,hs⟩ <;> rw [hs] at l u <;> omega
  · rintro ⟨r,e⟩
    rw [iff.mpr r]
    exact ⟨by omega,Nat.add_lt_add_left (Nat.mod_lt _ (by cases g <;> decide)) _,e⟩

theorem long_insert {g : Alphabet} {f : Nat} {a b : LinU32Buf} {c : Code} {r : UInt64}
    (clean : Clean g f a) (hm : g.bits < c.len) (hm' : c.len ≤ 15) (hr : c.rev < 2^c.len)
    (er : r.toNat = c.rev%g.roots) (sz : g.roots ≤ a.data.size)
    (active : row g f r.toNat + f < g.roots)
    (old : a.get r = 0 ∨ a.get r = ptr g (row g f r.toNat))
    (h : Written (a.set r (ptr g (row g f r.toNat))) b (g.roots+g.slots*row g f r.toNat+c.rev/g.roots)
      (2^(c.len-g.bits)) (g.roots+g.slots*row g f r.toNat+g.slots)
      (packEntry (g.tag c.len c.sym) (g.pay c.len c.sym))) :
    Inserted g f a b c := by
  have ir : r.toNat < g.roots := er ▸ Nat.mod_lt _ g.positive
  have j := set_cell a r (ptr g (row g f r.toNat)) (by omega)
  have he : c.len-g.bits+g.bits = c.len := by omega
  have hv : c.rev / g.roots < 2^(c.len-g.bits) := by
    rw [Nat.div_lt_iff_lt_mul g.positive]
    rw [← g.radix]
    change c.rev < 2^(c.len-g.bits) * 2^g.bits
    rwa [← Nat.pow_add, he]
  have root (w : Nat) : cell b (w%g.roots) =
      if w%g.roots = r.toNat then ptr g (row g f r.toNat) else cell a (w%g.roots) := by
    have rootEnd : g.roots ≤ g.roots + g.slots*row g f r.toNat + c.rev/g.roots :=
      Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
    have k := h.2 (w%g.roots)
    rw [ite_eq_right (fun k => Nat.not_lt_of_ge (Nat.le_trans rootEnd k.1) (Nat.mod_lt _ g.positive)),j] at k
    exact k
  have sub (w : Nat) :
      if w % 2^c.len = c.rev then cell a (slot g f w) = 0 ∧
        cell b (slot g f w) = packEntry (g.tag c.len c.sym) (g.pay c.len c.sym)
      else cell b (slot g f w) = cell a (slot g f w) := by
    have k := h.2 (slot g f w)
    have match' := slot_match g f w c.rev (c.len-g.bits) (by omega) hv
    dsimp only at match'
    rw [he, ← er] at match'
    rw [j, ite_eq_right (by unfold slot; omega : slot g f w ≠ r.toNat)] at k
    simp only [match'] at k
    exact k
  have mask := (ptr_info (row_lt g f r.toNat)).1
  have nz : ptr g (row g f r.toNat) ≠ 0 := fun h => mask (by rw [h]; rfl)
  have other (w : Nat) (hw : w%g.roots ≠ r.toNat) : w % 2^c.len ≠ c.rev := by
    intro hit
    apply hw
    rw [er, ← hit, Nat.mod_mod_of_dvd w (show g.roots ∣ 2^c.len by rw [← g.radix]; exact Nat.pow_dvd_pow 2 (Nat.le_of_lt hm))]
  refine ⟨by simpa [LinU32Buf.set] using h.1, fun w => ?_, ?_, fun w => ?_⟩
  · rw [root]
    split
    · rename_i e; rw [e]; exact ⟨fun _ => ⟨rfl, active⟩, fun h => False.elim (nz h), fun h => False.elim (mask h)⟩
    · rename_i e
      have k := sub w
      rw [ite_eq_right (other w e)] at k
      rw [k]; exact clean w
  · intro i hi
    have eq := h.2 i
    have bound := Nat.mul_le_mul_left g.slots (show row g f r.toNat + 1 ≤ g.roots-f by omega)
    rw [Nat.mul_succ] at bound
    rw [ite_eq_right (fun k => Nat.not_lt_of_ge (by omega) k.2.1),j,ite_eq_right (by omega)] at eq
    exact eq
  · have k := sub w
    by_cases hw : w%g.roots = r.toNat
    · have oa : observeAt g f a w = cell a (slot g f w) := by
        unfold observeAt
        dsimp only
        rw [get_cell] at old
        rcases old with hd|hd
        · rw [← hw] at hd
          rw [hd,(clean w).2.1 hd (by rw [hw];exact active)]; rfl
        · rw [hw,hd,ite_eq_right mask]
      simp only [observeAt, root, ite_eq_left hw, ite_eq_right mask] at oa ⊢
      rw [oa]; exact k
    · rw [ite_eq_right (other w hw)] at k ⊢
      simp only [observeAt, root, ite_eq_right hw,k]

theorem pow_shift {x : UInt64} (h : x.toNat ≤ 15) :
    ((1 : UInt64) <<< x).toNat = 2^x.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : x.toNat < 64),
    Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) h) (by decide)

theorem word32 (x : UInt64) : x.toUInt32 = UInt32.ofNat x.toNat := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt32.toNat_ofNat']

theorem row_space (g : Alphabet) (r : Nat) (hr : r ≤ g.roots) :
    g.slots*r ≤ 32768 ∧ g.roots ≤ 2048 ∧ g.slots ≤ 32 := by
  rcases g.dims with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at hr <;> rw [a,b] <;>
    exact ⟨by omega,by decide,by decide⟩

theorem long_row {g : Alphabet} {l v f : UInt64} {code : UInt32}
    (hl : g.bits < l.toNat) (hm : l.toNat ≤ 15)
    (rev : v = (BitOps.bitReverse l.toUInt32 code).toUInt64)
    (low : f.toNat ≤ (code >>> (l-g.width).toUInt32).toUInt64.toNat)
    (high : (code >>> (l-g.width).toUInt32).toUInt64.toNat < g.roots) :
    row g f.toNat (v.toNat%g.roots) = (code >>> (l-g.width).toUInt32).toUInt64.toNat - f.toNat := by
  have ed : (l-g.width).toNat = l.toNat-g.bits := UInt64.toNat_sub_of_le l g.width (by exact Nat.le_of_lt hl)
  have et : (code >>> (l-g.width).toUInt32).toUInt64.toNat = code.toNat / 2^(l.toNat-g.bits) := by
    rw [UInt32.toNat_toUInt64,UInt32.toNat_shiftRight,UInt64.toNat_toUInt32,ed,
      Nat.mod_eq_of_lt (by omega : l.toNat-g.bits < 2^32), Nat.mod_eq_of_lt (by omega : l.toNat-g.bits < 32),
      Nat.shiftRight_eq_div_pow]
  rw [et] at low high ⊢
  have el : l.toUInt32.toNat = l.toNat := by rw [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by omega)]
  have eq := reverse_root g (l.toNat-g.bits) code.toNat
  rw [Nat.sub_add_cancel (Nat.le_of_lt hl)] at eq
  rw [row,rev,UInt32.toNat_toUInt64,BitOps.bitReverse_toNat _ _ (by omega),el,eq,
    reverse_twice g.bits _ (by rwa [g.radix])]
  rcases g.dims with ⟨rsize,_⟩|⟨rsize,_⟩ <;> rw [rsize] at high ⊢ <;> omega

theorem insert_sound {g : Alphabet} {a b : LinU32Buf} {s l v f : UInt64} {code : UInt32}
    (clean : Clean g f.toNat a) (hl : 0 < l.toNat) (hm : l.toNat ≤ 15) (hs : s.toNat < 320)
    (hr : v.toNat < 2^l.toNat) (sz : g.roots + g.slots*(g.roots-f.toNat) ≤ a.data.size)
    (rev : v = (BitOps.bitReverse l.toUInt32 code).toUInt64)
    (h : insertCode g a s l v f code = some b) :
    Inserted g f.toNat a b ⟨s.toNat,l.toNat,v.toNat⟩ := by
  have word : g.entry s l = packEntry (g.tag l.toNat s.toNat) (g.pay l.toNat s.toNat) :=
    g.entry_eq hl hm hs
  simp only [insertCode,word] at h
  split at h
  · rename_i hle
    have hw := spread_written h (Nat.le_trans (Nat.le_add_right ..) sz)
    rw [pow_shift hm] at hw
    exact short_insert clean hl hle hs hr hw
  · rename_i hgt
    have h10 : g.bits < l.toNat := UInt64.not_le.mp hgt
    let r := v % g.size
    let top := (code >>> (l-g.width).toUInt32).toUInt64
    split at h
    · contradiction
    rename_i ok
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt,UInt64.not_le] at ok
    have low : f.toNat ≤ top.toNat := ok.1
    have high : top.toNat < g.roots := ok.2
    let base := g.size+g.stride*(top-f)
    have er : r.toNat = v.toNat%g.roots := by rw [show r = v % g.size from rfl, UInt64.toNat_mod]; rfl
    have eq := long_row (g := g) h10 hm rev low high
    rw [← er] at eq
    change row g f.toNat r.toNat = top.toNat - f.toNat at eq
    have active : row g f.toNat r.toNat + f.toNat < g.roots := by omega
    have prod := row_space g (row g f.toNat r.toNat) (by omega)
    have eb : base.toNat = g.roots+g.slots*row g f.toNat r.toNat := by
      simp only [base, UInt64.toNat_add, UInt64.toNat_mul]
      rw [UInt64.toNat_sub_of_le top f ok.1, ← eq]
      change (g.roots + g.slots*row g f.toNat r.toNat % 2^64) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega : g.slots*row g f.toNat r.toNat < 2^64), Nat.mod_eq_of_lt (by omega)]
    have ep : base.toUInt32 * 256 + g.link = ptr g (row g f.toNat r.toNat) := by
      rw [ptr,packEntry,Nat.mul_comm 256,UInt32.ofNat_add,UInt32.ofNat_mul,word32,eb,UInt32.ofNat_toNat]
      rfl
    have eend : (base+g.stride).toNat = g.roots+g.slots*row g f.toNat r.toNat+g.slots := by
      rw [UInt64.toNat_add,eb,show g.stride.toNat = g.slots by rfl]; exact Nat.mod_eq_of_lt (by omega)
    have ev := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hm)
    have := Nat.div_le_self v.toNat g.roots
    have estart : (base+v/g.size).toNat = g.roots+g.slots*row g f.toNat r.toNat+v.toNat/g.roots := by
      rw [UInt64.toNat_add,eb,UInt64.toNat_div,show g.size.toNat = g.roots by rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have ed : (l-g.width).toNat = l.toNat-g.bits :=
      UInt64.toNat_sub_of_le l g.width (by exact Nat.le_of_lt h10)
    have esp := pow_shift (x := l-g.width) (by omega)
    rw [ed] at esp
    change (if a.get r ≠ 0 && a.get r ≠ base.toUInt32 * 256 + g.link then _
      else spread (a.set r (base.toUInt32 * 256 + g.link)) (base + v/g.size) (1 <<< (l-g.width))
        (base+g.stride) _) = _ at h
    rw [ep] at h
    split at h
    · contradiction
    rename_i old
    have ho : a.get r = 0 ∨ a.get r = ptr g (row g f.toNat r.toNat) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at old
      exact Decidable.or_iff_not_imp_left.mpr fun ne => Decidable.not_not.mp fun ne' => old ⟨ne,ne'⟩
    have bound := Nat.mul_le_mul_left g.slots (show row g f.toNat r.toNat + 1 ≤ g.roots-f.toNat by omega)
    rw [Nat.mul_succ] at bound
    have hw := spread_written h (by
      simp only [LinU32Buf.set, Array.size_setIfInBounds]
      omega)
    rw [estart,esp,eend] at hw
    exact long_insert clean h10 hm hr er (by omega) active ho hw

/-- Relate widths to the consecutive alphabet in the input buffer. -/
def Widths (a : LinU16Buf) (off : Nat) (xs : List Nat) : Prop :=
  off + xs.length < 2^64 ∧ ∀ j, j < xs.length →
    (a.get (UInt64.ofNat (off+j))).toNat = xs.getD j 0

theorem widths_cons {a : LinU16Buf} {off x xs} (h : Widths a off (x :: xs)) :
    (a.get (UInt64.ofNat off)).toNat = x ∧ Widths a (off+1) xs := by
  obtain ⟨le,k⟩ := h
  rw [List.length_cons] at le
  refine ⟨k 0 (Nat.succ_pos _),by omega,fun j hj => ?_⟩
  rw [Nat.add_right_comm, Nat.add_assoc]
  exact k (j+1) (Nat.succ_lt_succ hj)

def Counts (t : LinU32Buf) (xs : List Nat) :=
  16 ≤ t.data.size ∧ ∀ j, 0 < j → j ≤ 15 → cell t j = .ofNat (xs.count j)

def Hist (t : LinU32Buf) (xs : List Nat) (rw : UInt64) (sum active : UInt32) (wide : Bool) :=
  Counts t xs ∧ sum.toNat = kraftSum xs ∧
  active.toNat = (xs.filter (· != 0)).length ∧
  (∀ x ∈ xs, x ≤ 15) ∧ (∀ x ∈ xs, rw.toNat < x → wide = true) ∧
  sum.toNat ≤ xs.length * 32768

theorem hist_zero {t xs rw s k w} (h : Hist t xs rw s k w) :
    Hist t (xs ++ [0]) rw s k w := by
  obtain ⟨⟨sz,c⟩,he,hk,hb,hw,hs⟩ := h
  refine ⟨⟨sz,fun j hj hm => ?_⟩,?_,?_,?_,?_,?_⟩
  · rw [c j hj hm]
    simp [List.count_append, Nat.ne_of_lt hj]
  · simpa [kraftSum] using he
  · simpa using hk
  · simp [or_imp]; exact fun x => ⟨hb x,by omega⟩
  · simp [or_imp]; exact fun x => ⟨hw x,by omega⟩
  · rw [List.length_append]; exact Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem hist_add {t xs rw s k w} {l : UInt64} (h : Hist t xs rw s k w)
    (hl : 0 < l.toNat) (hm : l.toNat ≤ 15) (hn : xs.length < 320) :
    Hist (t.set l (t.get l + 1)) (xs ++ [l.toNat]) rw
      (s + (1 <<< (15-l.toUInt32))) (k+1) (w || rw < l) := by
  obtain ⟨⟨sz,c⟩,he,hk,hb,hw,hs⟩ := h
  have hnz := Nat.ne_of_gt hl
  have ep : (1 <<< (15-l.toUInt32) : UInt32).toNat = 2^(15-l.toNat) := by
    have q : l.toUInt32.toNat = l.toNat := by rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_sub_of_le 15 _ (by exact (show l.toUInt32.toNat ≤ 15 by omega)), q, Nat.shiftLeft_eq, UInt32.toNat_one, Nat.one_mul]
    change 2^((15-l.toNat)%32) % 2^32 = _
    rw [Nat.mod_eq_of_lt (by omega : 15-l.toNat < 32), Nat.mod_eq_of_lt]
    exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have bound : 2^(15-l.toNat) ≤ 32768 := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have add : (s + (1 <<< (15-l.toUInt32))).toNat = s.toNat + 2^(15-l.toNat) := by
    rw [UInt32.toNat_add, ep, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by simpa only [LinU32Buf.set, Array.size_setIfInBounds] using sz,fun j hj hj' => ?_⟩,?_,?_,?_,?_,?_⟩
  · rw [set_cell _ _ _ (by omega), get_cell, c _ hl hm, c _ hj hj', List.count_append,
      List.count_singleton, UInt32.ofNat_add]
    simp only [Nat.beq_eq_true_eq]
    by_cases h : j = l.toNat
    · subst j; simp
    · simp [h, Ne.symm h]
  · rw [add,he]; simp [kraftSum,hnz,maxCodeBits]
  · have := List.length_filter_le (fun x : Nat => x != 0) xs
    rw [UInt32.toNat_add,UInt32.toNat_one,Nat.mod_eq_of_lt (by omega),hk]
    simp [hnz]
  · simp [or_imp]; exact fun x => ⟨hb x,by omega⟩
  · intro j hj hrw
    rcases List.mem_append.mp hj with hj|hj
    · exact Bool.or_eq_true_iff.mpr (.inl (hw j hj hrw))
    · have := List.mem_singleton.mp hj
      subst j
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true hrw))
  · rw [add,List.length_append,List.length_singleton,Nat.succ_mul]; exact Nat.add_le_add hs bound

theorem filterKraft (xs : List Nat) :
    kraftSum (xs.filter (· != 0)) = kraftSum xs := by
  unfold kraftSum
  suffices ∀ z, (xs.filter (· != 0)).foldl (fun k n => if n = 0 then k else k + 2^(maxCodeBits-n)) z =
      xs.foldl (fun k n => if n = 0 then k else k + 2^(maxCodeBits-n)) z from this 0
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro z
    by_cases h : x = 0 <;> simp [h,ih]

theorem valid_hist {t xs rw s k w strict} (h : Hist t xs rw s k w)
    (ok : (s = 32768 || (!strict && (k = 0 || (k = 1 && s = 16384)))) = true) :
    validKraft xs = true ∧ (strict = true → kraftSum xs = 32768) := by
  obtain ⟨_,he,hk,hb,_,_⟩ := h
  have all : xs.all (· ≤ maxCodeBits) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hb x hx))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
  simp only [validKraft,all,Bool.true_and,Bool.or_eq_true,beq_iff_eq]
  rcases ok with rfl|⟨rfl,hk'⟩
  · exact ⟨.inl (.inl he.symm), fun _ => he.symm⟩
  refine ⟨?_,by simp⟩
  rcases hk' with rfl|⟨rfl,rfl⟩
  · right
    have hz := List.length_eq_zero_iff.mp hk.symm
    apply List.all_eq_true.mpr
    intro a ha
    by_cases h : a = 0
    · subst a;rfl
    have bad : a ∈ xs.filter (· != 0) := List.mem_filter.mpr ⟨ha,bne_iff_ne.mpr h⟩
    rw [hz] at bad
    cases bad
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hk.symm
    rw [← filterKraft, hx] at he
    have hn : x ≠ 0 := by intro e; subst x; contradiction
    simp only [kraftSum,List.foldl_cons,ite_eq_right hn,Nat.zero_add,List.foldl_nil] at he
    have hl : 2^14 = 2^(15-x) := he
    have h1 : 14 ≤ 15-x := Nat.le_of_not_gt fun h =>
      (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h)) hl.symm
    have h2 : 15-x ≤ 14 := Nat.le_of_not_gt fun h =>
      (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h)) hl
    rw [show x = 1 by omega] at hx
    exact .inl (.inr hx)

theorem histogram_sound {a b : LinU16Buf} {t u : LinU32Buf} {i n rw : UInt64} {s k : UInt32} {strict wide w : Bool}
    {xs ys : List Nat} (h : histogram a t i n rw s k strict wide = some (b,u,w))
    (hv : Widths a i.toNat ys) (hn : n.toNat = ys.length) (ht : Hist t xs rw s k wide)
    (hm : xs.length+ys.length ≤ 320) :
    b = a ∧ Counts u (xs++ys) ∧ validKraft (xs++ys) = true ∧
    (strict = true → kraftSum (xs++ys) = 32768) ∧
    (∀ x ∈ xs++ys, rw.toNat < x → w = true) := by
  induction ys generalizing t i n s k wide xs with
  | nil =>
    have en : n = 0 := UInt64.toNat_inj.mp hn
    rw [histogram,ite_eq_left en] at h
    split at h
    · rename_i ok
      cases h
      rw [List.append_nil]
      have v := valid_hist ht ok
      exact ⟨rfl,ht.1,v.1,v.2,ht.2.2.2.2.1⟩
    · contradiction
  | cons y ys ih =>
    rw [List.length_cons] at hn hm
    have ne : n ≠ 0 := fun h => by subst n;rw [UInt64.toNat_zero] at hn;contradiction
    have e := pred64_nat ne
    have hi : (i+1).toNat = i.toNat+1 := by
      have hh := hv.1
      rw [List.length_cons] at hh
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨eq,tail⟩ := widths_cons hv
    rw [UInt64.ofNat_toNat] at eq
    rw [← hi] at tail
    let l := (a.get i).toUInt64
    have ly : l.toNat = y := by rw [show l = (a.get i).toUInt64 from rfl,UInt16.toNat_toUInt64,eq]
    rw [histogram,ite_eq_right ne] at h
    dsimp only at h
    split at h
    · contradiction
    rename_i le
    have hl : l.toNat ≤ 15 := UInt64.not_lt.mp le
    rw [show xs ++ y :: ys = (xs ++ [y]) ++ ys by simp]
    split at h
    · rename_i hz
      have ey : y = 0 := ly.symm.trans (congrArg UInt64.toNat hz)
      rw [ey]
      exact ih h tail (by omega) (hist_zero ht) (by simp; omega)
    · rename_i nz
      have hp : 0 < l.toNat := Nat.pos_of_ne_zero fun eq => nz (UInt64.toNat_inj.mp eq)
      rw [← ly]
      exact ih h tail (by omega) (hist_add ht hp hl (by omega)) (by simp; omega)

def Next (t : LinU32Buf) (ns : List Nat) :=
  16 ≤ t.data.size ∧ ns.length = 16 ∧
  ∀ j, 0 < j → j ≤ 15 → cell t j = .ofNat (ns.getD j 0)

theorem next_set {a ns} {i : UInt64} (hn : Next a ns) (hi : 0 < i.toNat) (hm : i.toNat ≤ 15) :
    Next (a.set i (a.get i + 1)) (ns.set i.toNat (ns.getD i.toNat 0+1)) := by
  obtain ⟨sz,len,k⟩ := hn
  refine ⟨by simpa only [LinU32Buf.set, Array.size_setIfInBounds] using sz, by simp [len],fun j hj hj' => ?_⟩
  rw [set_cell _ _ _ (by omega),get_cell,k _ hi hm,k _ hj hj']
  simp only [List.getD_eq_getElem?_getD,List.getElem?_set,ite_eq_left (by omega : i.toNat < ns.length)]
  by_cases h : j = i.toNat
  · subst j; simp [UInt32.ofNat_add]
  · simp [h, Ne.symm h]

theorem firstCodes_sound (xs : List Nat) (a : LinU32Buf) (i : UInt64)
    (hi : 0 < i.toNat) (sz : 16 ≤ a.data.size)
    (hc : ∀ j, 0 < j → j ≤ 15 → cell a j = .ofNat
      (if j < i.toNat then nextCode xs j else xs.count j)) :
    Next (firstCodes a i (.ofNat (nextCode xs i.toNat)))
      ((List.range 16).map (nextCode xs)) := by
  rw [firstCodes]
  split
  · rename_i h
    have h' : i.toNat < 16 := h
    have e : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    have step : (UInt32.ofNat (nextCode xs i.toNat) + a.get i)*2 =
        UInt32.ofNat (nextCode xs (i+1).toNat) := by
      rw [e,nextCode,blCount,ite_eq_right (Nat.ne_of_gt hi),get_cell,hc _ hi (by omega),
        ite_eq_right (Nat.lt_irrefl _),UInt32.ofNat_mul,UInt32.ofNat_add]
      rfl
    dsimp only
    rw [step]
    apply firstCodes_sound xs _ _ (by omega) (by simpa only [LinU32Buf.set, Array.size_setIfInBounds] using sz)
    intro j hj hm
    rw [set_cell _ _ _ (by omega),hc _ hj hm,e]
    split <;> split <;> first | subst j; rfl | omega | split <;> first | rfl | omega
  · rename_i h
    have h' : 16 ≤ i.toNat := UInt64.not_lt.mp h
    refine ⟨sz, by simp, fun j hj hm => ?_⟩
    rw [hc _ hj hm,ite_eq_left (by omega),List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range (by omega)]
    rfl
termination_by 16 - i.toNat
decreasing_by omega

def assignments (xs ns : List Nat) (i : Nat) : CanonicalTable :=
  ((assignCodes ns xs).zipIdx i).filterMap fun ((n, rev), sym) =>
    if n = 0 then none else some ⟨sym,n,rev⟩

theorem assignments_cons (l i : Nat) (xs ns : List Nat) :
    assignments (l::xs) ns i =
    if l = 0 then assignments xs ns (i+1) else
      ⟨i,l,bitReverseNat l (ns.getD l 0)⟩ ::
        assignments xs (ns.set l (ns.getD l 0+1)) (i+1) := by
  have ha : assignCodes ns (l::xs) =
      if l = 0 then (0,0) :: assignCodes ns xs
      else (l,bitReverseNat l (ns.getD l 0)) :: assignCodes (ns.set l (ns.getD l 0+1)) xs :=
    by rfl
  unfold assignments
  rw [ha]
  by_cases h : l = 0 <;> simp [h]

theorem rev_eq (l x : Nat) (hl : l ≤ 32) :
    BitOps.bitReverseNat l (x % 2^32) = bitReverseNat l x := by
  suffices ∀ m, l ≤ m → BitOps.bitReverseNat l (x % 2^m) = bitReverseNat l x from this _ hl
  clear hl
  induction l generalizing x with
  | zero => intros; rfl
  | succ l ih =>
    rintro (_|m) h
    · contradiction
    rw [BitOps.bitReverseNat,bitReverseNat,Nat.pow_succ',Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..),
      modDiv,ih _ _ (Nat.le_of_succ_le_succ h)]

theorem rev_word {l : UInt64} {t ns} (hi : 0 < l.toNat) (hm : l.toNat ≤ 15)
    (ht : Next t ns) :
    (BitOps.bitReverse l.toUInt32 (t.get l)).toUInt64.toNat =
      bitReverseNat l.toNat (ns.getD l.toNat 0) := by
  have el : l.toUInt32.toNat = l.toNat := by rw [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_toUInt64, BitOps.bitReverse_toNat _ _ (by omega),el,get_cell,ht.2.2 _ hi hm,
    UInt32.toNat_ofNat',rev_eq _ _ (by omega)]

def Extends (g : Alphabet) (f : Nat) (a b : LinU32Buf) (cs : CanonicalTable) : Prop :=
  Clean g f b ∧
  (∀ c ∈ cs, 0 < c.len ∧ c.len ≤ 15 ∧ c.sym < 320 ∧ c.rev < 2^c.len) ∧
  (∀ w, (∀ c ∈ cs, w % 2^c.len = c.rev →
    observeAt g f a w = 0 ∧ observeAt g f b w = packEntry (g.tag c.len c.sym) (g.pay c.len c.sym) ∧
    ∀ x ∈ cs, w % 2^x.len = x.rev → x = c) ∧
    ((∀ c ∈ cs, w % 2^c.len ≠ c.rev) → observeAt g f b w = observeAt g f a w))

theorem extends_cons {g : Alphabet} {f : Nat} {a b d : LinU32Buf} {c : Code} {cs : CanonicalTable}
    (hl : 0 < c.len) (hm : c.len ≤ 15) (hs : c.sym < 320) (hr : c.rev < 2^c.len)
    (h : Inserted g f a b c) (k : Extends g f b d cs) : Extends g f a d (c::cs) := by
  refine ⟨k.1,fun x hx => ?_,fun w => ?_⟩
  · rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hl,hm,hs,hr⟩
    · exact k.2.1 x hx
  have ⟨hit,miss⟩ := k.2.2 w
  have ins := h.2.2.2 w
  split at ins
  · rename_i eq
    have ⟨ht1, ht2⟩ := g.tag_bounds hl hm hs
    have no (x) (hx : x ∈ cs) : w % 2^x.len ≠ x.rev := by
      intro hw
      exact (leaf_info ht1 (by omega) (g.pay_lt hm hs)).2 (ins.2.symm.trans (hit x hx hw).1)
    refine ⟨fun x hx hw => ?_,fun h' => False.elim (h' c (.head _) eq)⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · refine ⟨ins.1,(miss no).trans ins.2,fun y hy ey => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · rfl
      · exact False.elim (no _ hy ey)
    · exact False.elim (no _ hx hw)
  · rename_i ne
    refine ⟨fun x hx hw => ?_,fun n => (miss fun y hy => n y (.tail _ hy)).trans ins⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · contradiction
    · obtain ⟨zero,word,uniq⟩ := hit _ hx hw
      refine ⟨ins.symm.trans zero,word,fun y hy ey => ?_⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · contradiction
      · exact uniq _ hy ey

theorem emit_sound {g : Alphabet} {a a' : LinU16Buf} {codes tbl b c' : LinU32Buf}
    {off i n f need used : UInt64} {xs ns : List Nat}
    (h : emitCodes g a codes tbl off i n f need = some (a',c',b,used))
    (hv : Widths a (off.toNat+i.toNat) xs) (hn : n.toNat = xs.length)
    (ht : Next codes ns) (clean : Clean g f.toNat tbl) (sz : g.roots + g.slots*(g.roots-f.toNat) ≤ tbl.data.size)
    (hm : i.toNat+xs.length ≤ 320) (hl : ∀ x ∈ xs, x ≤ 15) :
    b.data.size = tbl.data.size ∧ a' = a ∧ used = need ∧ Framed g f.toNat tbl b ∧ Extends g f.toNat tbl b (assignments xs ns i.toNat) := by
  induction xs generalizing codes tbl i n ns with
  | nil =>
    have e : n = 0 := UInt64.toNat_inj.mp hn
    rw [emitCodes,ite_eq_left e] at h
    cases h
    refine ⟨rfl,rfl,rfl,fun _ _ => rfl,?_⟩
    change Extends g f.toNat b b []
    simp [Extends,clean]
  | cons x xs ih =>
    rw [List.length_cons] at hn hm
    have ne : n ≠ 0 := fun h => by subst n;rw [UInt64.toNat_zero] at hn;contradiction
    have e := pred64_nat ne
    have ei : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨eq,tail⟩ := widths_cons hv
    rw [UInt64.ofNat_add,UInt64.ofNat_toNat,UInt64.ofNat_toNat] at eq
    rw [Nat.add_assoc,← ei] at tail
    let l := (a.get (off+i)).toUInt64
    have el : l.toNat = x := (UInt16.toNat_toUInt64 _).trans eq
    have le : l.toNat ≤ 15 := el ▸ hl x (.head _)
    have rest := fun y hy => hl y (List.mem_cons_of_mem x hy)
    rw [assignments_cons]
    rw [emitCodes,ite_eq_right ne] at h
    dsimp only at h
    split at h
    · rename_i hz
      have ex : x = 0 := el.symm.trans (congrArg UInt64.toNat hz)
      rw [ite_eq_left ex,← ei]
      exact ih h tail (by omega) ht clean sz (by omega) rest
    · rename_i nz
      have hp : 0 < l.toNat := Nat.pos_of_ne_zero fun eq => nz (UInt64.toNat_inj.mp eq)
      rw [← el,ite_eq_right (Nat.ne_of_gt hp)]
      split at h
      · contradiction
      rename_i t hit
      let v := (BitOps.bitReverse l.toUInt32 (codes.get l)).toUInt64
      have ev : v.toNat = _ := rev_word hp le ht
      have rv : v.toNat < 2^l.toNat := by
        have el' : l.toUInt32.toNat = l.toNat := by
          rw [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by omega)]
        unfold v
        rw [UInt32.toNat_toUInt64, BitOps.bitReverse_toNat _ _ (by omega),el']
        exact BitOps.bitReverseNat_lt ..
      have ins := insert_sound (s := i) clean hp le (by omega) rv sz
        rfl hit
      rw [← ev,← ei]
      obtain ⟨hsz,eq',usage,frame,ext⟩ := ih h tail (by omega) (next_set ht hp le) ins.2.1
        (by rw [ins.1];exact sz) (by omega) rest
      exact ⟨hsz.trans ins.1,eq',usage,fun j hj => (frame j hj).trans (ins.2.2.1 j hj),
        extends_cons hp le (by dsimp; omega) rv ins ext⟩

def observe (g : Alphabet) (b : LinU32Buf) (w : Nat) :=
  let x := cell b (w%g.roots)
  if x &&& 128 = 0 then x else cell b (entryPayload x + w/g.roots%g.slots)

theorem observe_eq {g : Alphabet} {f b} (h : Clean g f b) (w : Nat) : observe g b w = observeAt g f b w := by
  simp only [observe,observeAt]
  split
  · rfl
  · rename_i tagged
    rw [((h w).1 tagged).1,(ptr_info (row_lt g f _)).2.1]
    rfl

/-- The allocated and packed tables may number their subtables differently.
This relation fixes the decoded word on every 15-bit window. -/
structure Represents (g : Alphabet) (b : LinU32Buf) (cs : CanonicalTable) : Prop where
  clean : ∃ f, Clean g f b
  bounds : ∀ c ∈ cs, 0 < c.len ∧ c.len ≤ 15 ∧ c.sym < 320 ∧ c.rev < 2^c.len
  hit : ∀ w, ∀ c ∈ cs, w % 2^c.len = c.rev → observe g b w = packEntry (g.tag c.len c.sym) (g.pay c.len c.sym)
  unique : ∀ w, ∀ c ∈ cs, w % 2^c.len = c.rev → ∀ x ∈ cs, w % 2^x.len = x.rev → x = c
  miss : ∀ w, (∀ c ∈ cs, w % 2^c.len ≠ c.rev) → observe g b w = 0

theorem Represents.prefix {g b cs} (h : Represents g b cs) : prefixFree cs = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨hl,hm,hs,_⟩ := h.bounds c hc
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl,hm,by omega⟩,List.all_eq_true.mpr ?_⟩
  intro d hd
  apply decide_eq_true
  intro _ he
  obtain ⟨dl,dm,ds,dr⟩ := h.bounds d hd
  exact h.unique _ c hc he d hd (Nat.mod_eq_of_lt dr)

theorem Represents.of_agree {g : Alphabet} {a b : LinU32Buf} {cs : CanonicalTable} {f N : Nat}
    (rep : Represents g a cs) (hc : Clean g f a) (hbnd : g.roots + g.slots * (g.roots - f) ≤ N)
    (hagree : ∀ j, j < N → cell b j = cell a j) :
    Represents g b cs := by
  have hslot_lt : ∀ w, row g f (w % g.roots) + f < g.roots → slot g f w < N := by
    intro w hact
    have hmul := Nat.mul_le_mul_left g.slots (show row g f (w % g.roots) + 1 ≤ g.roots - f by omega)
    rw [Nat.mul_succ] at hmul
    unfold slot
    have := Nat.mod_lt (w / g.roots) (show 0 < g.slots by cases g <;> decide)
    omega
  have hroot_lt : ∀ w, w % g.roots < N := fun w => by
    have := Nat.mod_lt w g.positive; omega
  have hclean_b : Clean g f b := by
    intro w
    rw [hagree (w % g.roots) (hroot_lt w)]
    refine ⟨(hc w).1, fun hz hact => ?_, (hc w).2.2⟩
    rw [hagree (slot g f w) (hslot_lt w hact)]
    exact (hc w).2.1 hz hact
  have hobs : ∀ w, observe g b w = observe g a w := by
    intro w
    rw [observe_eq hclean_b, observe_eq hc]
    simp only [observeAt]
    rw [hagree (w % g.roots) (hroot_lt w)]
    split
    · rfl
    · rename_i htag
      exact hagree (slot g f w) (hslot_lt w ((hc w).1 htag).2)
  exact ⟨⟨f, hclean_b⟩, rep.bounds, fun w c hc' he => (hobs w).trans (rep.hit w c hc' he),
    rep.unique, fun w hm => (hobs w).trans (rep.miss w hm)⟩

abbrev RepresentsLitLen := Represents .lit
abbrev RepresentsDist := Represents .dist

theorem clearPrefix_ok (a : LinU32Buf) (i n : UInt64) (hs : n.toNat ≤ a.data.size) :
    (clearPrefix a i n).data.size = a.data.size ∧
    ∀ j, cell (clearPrefix a i n) j =
      if i.toNat ≤ j ∧ j < n.toNat then 0 else cell a j := by
  rw [clearPrefix]
  split
  · rename_i lt
    have le := UInt64.lt_iff_toNat_lt.mp lt
    have := n.toNat_lt
    have hi : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨sz,h⟩ := clearPrefix_ok (a.set i 0) (i+1) n (by simpa [LinU32Buf.set] using hs)
    refine ⟨by simpa [LinU32Buf.set] using sz,fun j => ?_⟩
    rw [h,hi,set_cell _ _ _ (by omega)]
    by_cases eq : j = i.toNat
    · subst j
      rw [ite_eq_right (fun k => Nat.lt_irrefl _ k.1),ite_eq_left rfl,
        ite_eq_left ⟨Nat.le_refl _,le⟩]
    · have hiff : (i.toNat+1 ≤ j ∧ j < n.toNat) ↔ (i.toNat ≤ j ∧ j < n.toNat) :=
        ⟨fun k => ⟨Nat.le_of_lt k.1,k.2⟩,fun k => ⟨Nat.lt_of_le_of_ne k.1 (Ne.symm eq),k.2⟩⟩
      simp only [hiff,ite_eq_right eq]
  · rename_i ge
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ge)
    exact ⟨rfl,fun _ => (ite_eq_right (by omega)).symm⟩
termination_by n.toNat - i.toNat
decreasing_by omega

theorem buf_len_le (a : LinU32Buf) : a.len.toNat ≤ a.data.size := Nat.mod_le ..

theorem init_clean {g : Alphabet} {a : LinU32Buf} {prev f : UInt64}
    (fp : f.toNat ≤ g.roots) (hp : prev ≤ a.len)
    (ht : g.size + g.stride*(g.size-f) ≤ a.len) :
    let need := g.size + g.stride*(g.size-f)
    let t := clearPrefix a 0 (if prev < need then need else prev)
    Clean g f.toNat t ∧ g.roots + g.slots*(g.roots-f.toNat) ≤ t.data.size ∧
    (∀ w, observeAt g f.toNat t w = 0) ∧ need.toNat = g.roots+g.slots*(g.roots-f.toNat) ∧
    (ZeroTail a prev → ∀ j, cell t j = 0) := by
  let need := g.size + g.stride*(g.size-f)
  let stop := if prev < need then need else prev
  have en : need.toNat = g.roots+g.slots*(g.roots-f.toNat) := by
    have := row_space g (g.roots-f.toNat) (Nat.sub_le ..)
    unfold need
    rw [UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_sub_of_le g.size f fp]
    change (g.roots+g.slots*(g.roots-f.toNat) % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : g.slots*(g.roots-f.toNat) < 2^64),Nat.mod_eq_of_lt (by omega)]
  have he : need ≤ stop ∧ stop ≤ a.len := by
    unfold stop
    split
    · exact ⟨UInt64.le_refl _,ht⟩
    · exact ⟨UInt64.not_lt.mp (by assumption),hp⟩
  have le := UInt64.le_iff_toNat_le.mp he.1
  have hs := Nat.le_trans (UInt64.le_iff_toNat_le.mp he.2) (buf_len_le a)
  have ⟨sz,z⟩ := clearPrefix_ok a 0 stop hs
  have zero (j) (hj : j < need.toNat) : cell (clearPrefix a 0 stop) j = 0 :=
    (z j).trans (ite_eq_left ⟨Nat.zero_le _,Nat.lt_of_lt_of_le hj le⟩)
  dsimp only
  refine ⟨fun w => ?_,by rw [sz];omega,fun w => ?_,en,?_⟩
  · rw [zero _ (by have := Nat.mod_lt w g.positive;omega)]
    refine ⟨fun h => False.elim (h rfl),fun _ h => zero _ ?_,fun _ => by
      cases g <;> simp [Alphabet.codeBits, entryTag]⟩
    have le := Nat.mul_le_mul_left g.slots (show row g f.toNat (w%g.roots) + 1 ≤ g.roots-f.toNat by omega)
    rw [Nat.mul_succ] at le
    unfold slot
    have := Nat.mod_lt (w/g.roots) (show 0 < g.slots by cases g <;> decide)
    omega
  · rw [observeAt,zero _ (by have := Nat.mod_lt w g.positive;omega)];rfl
  · intro tail j
    have old : prev ≤ stop := by
      unfold stop
      split
      · exact UInt64.le_of_lt (by assumption)
      · exact UInt64.le_refl _
    rw [z]
    split
    · rfl
    · rename_i miss
      exact tail j (Nat.le_trans (UInt64.le_iff_toNat_le.mp old)
        (Nat.le_of_not_gt fun lt => miss ⟨Nat.zero_le _,lt⟩))

theorem buildInto_spec {g : Alphabet} {a a' b c c' tbl prev used off n strict xs}
    (h : buildInto g a off n strict c tbl prev = some (a',c',b,used))
    (hv : Widths a off.toNat xs) (hn : n.toNat = xs.length) :
    (ZeroTail tbl prev → ZeroTail b used) ∧
    (∃ f, Clean g f b ∧ g.roots + g.slots * (g.roots - f) = used.toNat) ∧
    b.data.size = tbl.data.size ∧
    a' = a ∧ ∃ cs, buildCanonicalTable xs = some cs ∧ Represents g b cs ∧
      (strict = true → kraftSum xs = 32768) := by
  unfold buildInto at h
  split at h
  · contradiction
  rename_i size
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,UInt64.not_lt,gt_iff_lt] at size
  have hm : xs.length ≤ 320 := hn ▸ (show n.toNat ≤ 320 from size.1.1.1.1)
  have hs : (16:UInt64).toNat ≤ c.data.size := Nat.le_trans size.1.2 (buf_len_le c)
  have ⟨sc,zc⟩ := clearPrefix_ok c 0 16 hs
  have ht : Hist (clearPrefix c 0 16) [] g.width 0 0 false := by
    refine ⟨⟨by rw [sc];exact hs,fun j _ hj => ?_⟩,rfl,rfl,?_,?_,Nat.le_refl _⟩
    · rw [zc,ite_eq_left ⟨Nat.zero_le _,Nat.lt_succ_of_le hj⟩]; rfl
    · simp
    · simp
  split at h
  · contradiction
  rename_i lens t wide hh
  have ⟨rfl,c,v,full,_⟩ := histogram_sound hh hv hn ht (by simpa using hm)
  simp only [List.nil_append] at c v full
  dsimp only at h
  generalize (if wide then ((firstCodes t 1 0).get (g.width+1) >>> 1).toUInt64 else g.size) = f at h
  split at h
  · contradiction
  rename_i hf
  split at h
  · cases h
  rename_i fit
  have ⟨init,sz,z,need,allZero⟩ := init_clean (g := g) (f := f) (UInt64.not_lt.mp hf) size.2 (UInt64.not_lt.mp fit)
  have hstop_le : (if prev < g.size + g.stride * (g.size - f) then g.size + g.stride * (g.size - f) else prev).toNat ≤ tbl.data.size := by
    split
    · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp fit)) (buf_len_le tbl)
    · exact Nat.le_trans (UInt64.le_iff_toNat_le.mp size.2) (buf_len_le tbl)
  have ⟨szClear, _⟩ := clearPrefix_ok tbl 0
    (if prev < g.size + g.stride * (g.size - f) then g.size + g.stride * (g.size - f) else prev) hstop_le
  have hb : ∀ x ∈ xs, x ≤ 15 := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).1 x hx)
  have nx := firstCodes_sound xs t 1 (by decide) c.1 (by
    intro j hj hj'
    rw [ite_eq_right (by exact Nat.not_lt_of_ge hj), c.2 _ hj hj'])
  obtain ⟨hsz,eq,usage,frame,ext⟩ := emit_sound (ns := (List.range 16).map (nextCode xs)) h hv hn nx init sz
    (by simpa using hm) hb
  refine ⟨?_, ⟨f.toNat, ext.1, (usage.symm ▸ need).symm⟩, hsz.trans szClear, eq, ?_⟩
  · intro tail j hj
    rw [usage,need] at hj
    exact (frame j hj).trans (allZero tail j)
  let cs := assignments xs ((List.range 16).map (nextCode xs)) 0
  have rep : Represents g b cs := by
    refine ⟨⟨_,ext.1⟩,ext.2.1,fun j c hc he => ?_,fun j c hc he => ((ext.2.2 j).1 c hc he).2.2,fun j hj => ?_⟩
    · exact (observe_eq ext.1 j).trans ((ext.2.2 j).1 c hc he).2.1
    · rw [observe_eq ext.1,(ext.2.2 j).2 hj,z]
  refine ⟨cs,?_,rep,full⟩
  simp only [buildCanonicalTable,buildCanonicalCodes,v,ite_true,Option.bind_eq_bind,Option.bind]
  change (if prefixFree cs then some cs else none) = some cs
  rw [rep.prefix]; rfl

theorem buildInto_sound {g : Alphabet} {a a' b c c' tbl prev used off n strict xs}
    (h : buildInto g a off n strict c tbl prev = some (a',c',b,used))
    (hv : Widths a off.toNat xs) (hn : n.toNat = xs.length) :
    a' = a ∧ ∃ cs, buildCanonicalTable xs = some cs ∧ Represents g b cs ∧
      (strict = true → kraftSum xs = 32768) := by
  exact (buildInto_spec h hv hn).2.2.2

theorem buildLitLenInto_sound {a a' b c c' tbl prev used off n xs}
    (h : buildLitLenInto a off n c tbl prev = some (a',c',b,used))
    (hv : Widths a off.toNat xs) (hn : n.toNat = xs.length) :
    a' = a ∧ ∃ cs, buildCanonicalTable xs = some cs ∧ RepresentsLitLen b cs := by
  obtain ⟨eq,cs,hc,rep,_⟩ := buildInto_sound (g := .lit) (strict := false) h hv hn
  exact ⟨eq,cs,hc,rep⟩

theorem buildDistInto_sound {a a' b c c' tbl prev used off n xs}
    (h : buildDistInto a off n c tbl prev = some (a',c',b,used))
    (hv : Widths a off.toNat xs) (hn : n.toNat = xs.length) :
    a' = a ∧ ∃ cs, buildCanonicalTable xs = some cs ∧ RepresentsDist b cs := by
  obtain ⟨eq,cs,hc,rep,_⟩ := buildInto_sound (g := .dist) (strict := false) h hv hn
  exact ⟨eq,cs,hc,rep⟩

theorem buildTable_sound {g : Alphabet} {a b off n strict xs}
    (h : buildTable g a off n strict = some b)
    (hv : Widths a off.toNat xs) (hn : n.toNat = xs.length) :
    ∃ cs, buildCanonicalTable xs = some cs ∧ Represents g b cs ∧
      (strict = true → kraftSum xs = 32768) := by
  unfold buildTable at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i a' c' tbl used he
  rw [LinU16Buf.freeThen_eq,LinU32Buf.freeThen_eq] at h
  cases h
  exact (buildInto_sound (g := g) he hv hn).2

theorem buildTwoLevel_sound {a b n xs} (h : buildTwoLevel a n = some b)
    (hv : Widths a 0 xs) (hn : n.toNat = xs.length) :
    ∃ cs, buildCanonicalTable xs = some cs ∧ Represents .raw b cs ∧
      buildTwoLevelSpec xs = some (flattenTable cs) := by
  obtain ⟨cs,hc,rep,_⟩ := buildTable_sound (g := .raw) (strict := false) (off := 0) h hv hn
  exact ⟨cs,hc,rep,by rw [buildTwoLevelSpec,hc];rfl⟩

theorem Represents.lookup {g : Alphabet} {b cs} (h : Represents g b cs) (w : UInt64)
    (nz : g.lookup b w ≠ 0) :
    ∃ c ∈ cs, w.toNat % 2^c.len = c.rev ∧
      g.lookup b w = packEntry (g.tag c.len c.sym) (g.pay c.len c.sym) := by
  obtain ⟨_,clean⟩ := h.clean
  rw [lookup_observe clean,← observe_eq clean] at nz ⊢
  by_cases hit : ∃ c ∈ cs, w.toNat % 2^c.len = c.rev
  · obtain ⟨c,hc,he⟩ := hit
    exact ⟨c,hc,he,h.hit _ c hc he⟩
  · exact False.elim (nz (h.miss _ (fun c hc he => hit ⟨c,hc,he⟩)))

theorem Represents.direct {b cs} (rep : RepresentsLitLen b cs) (bits : UInt64)
    (mask : litRoot b bits &&& 128 = 0) :
    lookupLit b bits = litRoot b bits ∧ Alphabet.lit.codeBits (litRoot b bits) ≤ 11 := by
  obtain ⟨f,clean⟩ := rep.clean
  refine ⟨ite_eq_left mask,?_⟩
  have eq : litRoot b bits = cell b (bits.toNat % Alphabet.lit.roots) := by
    rw [litRoot,get_cell,UInt64.toNat_and,show (2047:UInt64).toNat = 2^11-1 by rfl,lowMask];rfl
  rw [eq] at mask ⊢
  exact (clean bits.toNat).2.2 mask

theorem Represents.rootLiteral {b cs} (rep : RepresentsLitLen b cs) (bits : UInt64)
    (ok : 0x80000000 ≤ litRoot b bits) :
    lookupLit b bits = litRoot b bits ∧ entryTag (litRoot b bits) ≤ 11 ∧
      litRoot b bits ≠ 0 ∧ 0x80000000 ≤ litRoot b bits := by
  let w := litRoot b bits
  have hge : 0x80000000 ≤ w.toNat := ok
  have nz : w ≠ 0 := fun eq => by rw [eq] at hge; contradiction
  obtain ⟨f,clean⟩ := rep.clean
  have root : w = cell b (bits.toNat % Alphabet.lit.roots) := by
    unfold w litRoot
    rw [get_cell,UInt64.toNat_and,show (2047:UInt64).toNat = 2^11-1 by rfl,lowMask];rfl
  have mask : w &&& 128 = 0 := by
    rw [root] at hge ⊢
    apply Decidable.byContradiction
    intro link
    have hlt := (ptr_info (g := .lit) (row_lt .lit f (bits.toNat % Alphabet.lit.roots))).2.2
    rw [((clean bits.toNat).1 link).1] at hge
    omega
  have ⟨eq,len⟩ := rep.direct bits mask
  have hno30 : ¬ (w &&& 0x40000000 ≠ 0) := by
    intro h30
    rw [bit30_iff] at h30
    have hlookup : lookupLit b bits ≠ 0 := eq.symm ▸ nz
    obtain ⟨c, hc, _, hw⟩ := rep.lookup bits hlookup
    dsimp only [Alphabet.lookup] at hw
    rw [eq] at hw
    obtain ⟨hl, hm, hs, _⟩ := rep.bounds c hc
    have ⟨ht1, ht2⟩ := Alphabet.lit.tag_bounds hl hm hs
    have hp := Alphabet.lit.pay_lt hm hs
    have hnat : w.toNat = 256 * Alphabet.lit.pay c.len c.sym + Alphabet.lit.tag c.len c.sym := by
      dsimp only [w]
      rw [hw, packEntry, UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
    rw [hnat] at hge h30
    dsimp only [Alphabet.pay] at hge h30
    by_cases hc1 : c.sym < 256
    · rw [ite_eq_left hc1] at h30; omega
    · by_cases hc2 : c.sym = 256
      · rw [ite_eq_right hc1, ite_eq_left hc2] at hge; omega
      · by_cases hc3 : 285 < c.sym
        · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3] at hge; omega
        · rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3] at hge
          have hvl := (valid_lit (by omega : 256 < c.sym) (by omega : c.sym ≤ 285)).2.2.2
          have := Nat.two_pow_pos (Alphabet.lit.value c.sym % 256)
          omega
  have hcb : Alphabet.lit.codeBits w = entryTag w := by
    dsimp only [Alphabet.codeBits]; exact ite_eq_right hno30
  rw [hcb] at len
  exact ⟨eq, len, nz, ok⟩

theorem Represents.rootLength {b cs} (rep : RepresentsLitLen b cs) (bits : UInt64)
    (ok : litRoot b bits &&& 0x40000000 ≠ 0) :
    lookupLit b bits = litRoot b bits ∧ Alphabet.lit.codeBits (litRoot b bits) ≤ 11 := by
  obtain ⟨f, clean⟩ := rep.clean
  have root : litRoot b bits = cell b (bits.toNat % Alphabet.lit.roots) := by
    rw [litRoot, get_cell, UInt64.toNat_and, show (2047 : UInt64).toNat = 2^11 - 1 from rfl, lowMask]; rfl
  have mask : litRoot b bits &&& 128 = 0 := by
    rw [root] at ok ⊢
    apply Decidable.byContradiction
    intro link
    have hlt := (ptr_info (g := .lit) (row_lt .lit f (bits.toNat % Alphabet.lit.roots))).2.2
    rw [((clean bits.toNat).1 link).1, bit30_iff] at ok
    omega
  exact rep.direct bits mask

theorem RepresentsDist.lookupDist_eq {b cs} (rep : RepresentsDist b cs) (bits : UInt64) :
    lookupDist b bits = lookupDistTwoLevel b bits := by
  dsimp only [lookupDist, lookupDistTwoLevel]
  split
  · rename_i hge
    have hge' : 0x80000000 ≤ (distRoot b bits).toNat := hge
    obtain ⟨f, clean⟩ := rep.clean
    have root : distRoot b bits = cell b (bits.toNat % Alphabet.dist.roots) := by
      rw [distRoot, get_cell, UInt64.toNat_and, show (1023 : UInt64).toNat = 2^10 - 1 from rfl, lowMask]; rfl
    have mask : distRoot b bits &&& 128 = 0 := by
      rw [root] at hge' ⊢
      apply Decidable.byContradiction
      intro link
      have hlt := (ptr_info (g := .dist) (row_lt .dist f (bits.toNat % Alphabet.dist.roots))).2.2
      rw [((clean bits.toNat).1 link).1] at hge'
      omega
    exact (ite_eq_left mask).symm
  · rfl

theorem lookupTwoLevel_sound {b cs xs w bits}
    (hc : buildCanonicalTable xs = some cs) (rep : Represents .raw b cs)
    (nz : lookupTwoLevel b w ≠ 0)
    (hn : entryTag (lookupTwoLevel b w) ≤ bits.length)
    (hw : bitsToNat (bits.take (entryTag (lookupTwoLevel b w))) =
      w.toNat % 2^(entryTag (lookupTwoLevel b w))) :
    lookupTwoLevelSpec (flattenTable cs) (bitsToNat bits) =
        some (entryPayload (lookupTwoLevel b w),entryTag (lookupTwoLevel b w)) ∧
      lookupTwoLevelSpec (flattenTable cs) (bitsToNat bits) = decodeSymbolSpec cs bits := by
  obtain ⟨c,hc',he,hword⟩ := rep.lookup w nz
  change lookupTwoLevel b w = packEntry c.len c.sym at hword
  obtain ⟨_,hm,hs,_⟩ := rep.bounds c hc'
  obtain ⟨tag,pay⟩ := unpackEntry_packEntry (tag := c.len) (payload := c.sym) (by omega) (by omega)
  rw [hword,tag] at hn hw
  rw [hword,pay,tag]
  have hb : buildTwoLevelSpec xs = some (flattenTable cs) := by
    rw [buildTwoLevelSpec,hc]; rfl
  exact lookupTwoLevelSpec_eq_decodeSymbolSpec hb hc hc' hn (hw.trans he)

theorem widths_empty (a : LinU16Buf) : Widths a 0 [] :=
  ⟨by decide,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem widths_fill_range {a : LinU16Buf} {xs : List Nat} (h : Widths a 0 xs)
    (i n : UInt64) (v : UInt16) (hi : i.toNat = xs.length)
    (hs : i.toNat+n.toNat ≤ a.data.size) (sz : i.toNat+n.toNat < 2^64) :
    Widths (fillLengths a i n v) 0 (xs ++ List.replicate n.toNat v.toNat) ∧
    (fillLengths a i n v).data.size = a.data.size := by
  rw [fillLengths]
  split
  · subst n; simpa using h
  rename_i ne
  have hn := pred64_nat ne
  have he : (i+1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  have hw : Widths (a.set i v) 0 (xs ++ [v.toNat]) := by
    have le : (xs ++ [v.toNat]).length = xs.length+1 := by simp
    refine ⟨by omega, fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases hj' : j < xs.length
    · have hne : i ≠ UInt64.ofNat (0+j) := by
        intro e
        have h' := congrArg UInt64.toNat e
        rw [UInt64.toNat_ofNat_of_lt' (by change 0+j < 2^64; omega)] at h'
        omega
      rw [List.getElem?_append_left hj',LinU16Buf.get_set_ne _ _ _ _ hne]
      exact h.2 j hj'
    · have hjx : j = xs.length := by omega
      rw [hjx,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,Nat.zero_add,← hi,
        UInt64.ofNat_toNat,LinU16Buf.get_set_same _ _ _ (by omega)]
      rfl
  have ss : (a.set i v).data.size = a.data.size := by simp [LinU16Buf.set]
  have result := widths_fill_range hw (i+1) (n-1) v (by simp [he,hi]) (by omega) (by omega)
  rw [← hn,List.replicate_succ,← ss] -- align the appended run
  rw [List.append_assoc] at result
  exact result
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

theorem widths_fill {a : LinU16Buf} {xs : List Nat} (h : Widths a 0 xs)
    (i n : UInt64) (v : UInt16) (hi : i.toNat = xs.length)
    (hs : i.toNat+n.toNat ≤ a.data.size) (sz : a.data.size < 2^64) :
    Widths (fillLengths a i n v) 0 (xs ++ List.replicate n.toNat v.toNat) ∧
    (fillLengths a i n v).data.size = a.data.size :=
  widths_fill_range h i n v hi hs (Nat.lt_of_le_of_lt hs sz)

theorem widths_alloc {n a} (h : LinU16Buf.alloc n = some a) :
    a.data.size = n.toNat ∧ Widths a 0 (List.replicate n.toNat 0) := by
  have sz : a.data.size = n.toNat := by
    unfold LinU16Buf.alloc at h
    split at h
    · contradiction
    cases h; simp
  refine ⟨sz,by simpa using n.toNat_lt,fun i hi => ?_⟩
  rw [List.length_replicate] at hi
  rw [LinU16Buf.alloc_get h,List.getD_eq_getElem?_getD,List.getElem?_replicate,ite_eq_left hi]
  rfl

theorem fixedLit_sound {b} (h : buildFixedLitLenTable () = some b) :
    ∃ cs, buildCanonicalTable fixedLitLenLengths = some cs ∧ RepresentsLitLen b cs := by
  unfold buildFixedLitLenTable at h
  split at h
  · contradiction
  rename_i a ha
  have s : a.data.size = 288 := (widths_alloc ha).1
  have ⟨h1,s1⟩ := widths_fill (widths_empty a) 0 144 8 rfl (by rw [s];decide) (by rw [s];decide)
  rw [List.nil_append] at h1
  have ⟨h2,s2⟩ := widths_fill h1 144 112 9 (by simp) (by rw [s1,s];decide) (by rw [s1,s];decide)
  have ⟨h3,s3⟩ := widths_fill h2 256 24 7 (by simp only [List.length_append,List.length_replicate];rfl) (by rw [s2,s1,s];decide)
    (by rw [s2,s1,s];decide)
  have ⟨h4,_⟩ := widths_fill h3 280 8 8 (by simp only [List.length_append,List.length_replicate];rfl) (by rw [s3,s2,s1,s];decide)
    (by rw [s3,s2,s1,s];decide)
  obtain ⟨cs,hc,r,_⟩ := buildTable_sound h h4 (by simp only [List.length_append,List.length_replicate];rfl)
  exact ⟨cs,hc,r⟩

theorem fixedDist_sound {b} (h : buildFixedDistTable () = some b) :
    ∃ cs, buildCanonicalTable fixedDistLengths = some cs ∧ RepresentsDist b cs := by
  unfold buildFixedDistTable at h
  split at h
  · contradiction
  rename_i a ha
  have s : a.data.size = 32 := (widths_alloc ha).1
  have hv : Widths (a.fill 5) 0 fixedDistLengths := by
    refine ⟨by decide,fun j hj => ?_⟩
    simp only [fixedDistLengths,List.length_replicate] at hj
    rw [LinU16Buf.fill_get _ _ _ (by rw [UInt64.toNat_ofNat_of_lt' (by change 0+j < 2^64; omega)];omega),
        fixedDistLengths,List.getD_eq_getElem?_getD,List.getElem?_replicate,ite_eq_left hj]
    rfl
  obtain ⟨cs,hc,r,_⟩ := buildTable_sound h hv (by simp [fixedDistLengths])
  exact ⟨cs,hc,r⟩

end LambekZip
