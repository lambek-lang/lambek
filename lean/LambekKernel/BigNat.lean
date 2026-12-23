import LambekStd.LinVec
import LambekStd.RoBytes
import LambekStd.BitOps

/-! Canonical unsigned literals in 64-bit limbs. A handle lives until the worker
clears its arena. All calls thread ownership, including reads. A failing
allocation or size check consumes the slab, so callers can propagate failure
without leaking it. -/
namespace LambekKernel
open LambekStd

abbrev BigNatVal := UInt64

structure NatArena where
  limbs : LinU64Vec

def NatArena.alloc (cap : UInt64) : Option NatArena :=
  match LinU64Vec.alloc cap with
  | none => none
  | some v => some ⟨v⟩

def NatArena.clear (a : NatArena) : NatArena := ⟨a.limbs.clear⟩

namespace BigNat

theorem pred64_lt {n : UInt64} (h : n ≠ 0) : (n - 1).toNat < n.toNat := by
  have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by exact p)]
  exact Nat.sub_lt p Nat.zero_lt_one

abbrev Result := Option (NatArena × BigNatVal)
def maxNatBytes : UInt64 := 134217728
def maxLimbs : UInt64 := maxNatBytes / 8
def bigBit : UInt64 := 0x8000000000000000

-- Bits 0..30 address the first 64-bit limb. Bits 31..62 count significant limbs.
@[always_inline] def offset (x : BigNatVal) : UInt64 := x &&& 0x7fffffff

@[always_inline] def size (x : BigNatVal) : UInt64 :=
  if x < bigBit then
    if x == 0 then 0 else 1
  else (x >>> 31).toUInt32.toUInt64

def reserve (v : LinU64Vec) (n : UInt64) : Option LinU64Vec :=
  if v.len + n > 0x80000000 then v.freeThen none else v.reserve n

@[always_inline] def digit (v : LinU64Vec) (x i : UInt64) : UInt64 :=
  if x < bigBit then
    if i == 0 then x else 0
  else if i < size x then v.get (offset x + i) else 0

@[always_inline] def bitLength (v : LinU64Vec) (x : BigNatVal) : UInt64 :=
  if x < bigBit then 64 - BitOps.clz64 x
  else size x * 64 - BitOps.clz64 (v.get (offset x + size x - 1))

-- The pinned 64-bit Lean runtime charges one word even for a scalar.
@[always_inline] def storageBytes (x : BigNatVal) : UInt64 :=
  if x < bigBit then 8 else size x * 8

def fromU64 (a : NatArena) (x : UInt64) : Result :=
  if x < bigBit then some (a, x)
  else
    let v := a.limbs
    let start := v.len
    match reserve v 1 with
    | none => none
    | some w =>
      some (⟨w.push x⟩, bigBit ||| ((1 : UInt64) <<< 31) ||| start)

def toU64? (a : NatArena) (x : BigNatVal) : NatArena × Option UInt64 :=
  let v := a.limbs
  let r := if x < bigBit then some x else if size x > 1 then none
           else some (v.get (offset x))
  (⟨v⟩, r)

def trim (v : LinU64Vec) (start n : UInt64) : LinU64Vec × UInt64 :=
  if _h : n = 0 then (v, 0)
  else if v.get (start + n - 1) == 0 then trim v start (n - 1)
  else (v, n)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Publish a normalized slice and release scratch space above it. -/
def finish (v : LinU64Vec) (start n : UInt64) : Result :=
  let (v, k) := trim v start n
  if k > maxLimbs then v.freeThen none
  else if k == 0 then some (⟨v.truncate start⟩, 0)
  else if k == 1 then
    let x := v.get start
    if x < bigBit then some (⟨v.truncate start⟩, x)
    else some (⟨v.truncate (start + 1)⟩, bigBit ||| ((1 : UInt64) <<< 31) ||| start)
  else
    some (⟨v.truncate (start + k)⟩, bigBit ||| (k <<< 31) ||| start)

def trimBytes (src : RoBytes) (off n : UInt64) : UInt64 :=
  if _h : n = 0 then 0
  else if src.getByte (off + n - 1) == 0 then trimBytes src off (n - 1) else n
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def readTail (src : RoBytes) (off n acc : UInt64) : UInt64 :=
  if _h : n = 0 then acc
  else readTail src off (n - 1) ((acc <<< 8) ||| (src.getByte (off + n - 1)).toUInt64)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def readWords (v : LinU64Vec) (src : RoBytes) (off n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else readWords (v.push (src.readU64LE off)) src (off + 8) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def fromLeRoBytes (a : NatArena) (src : RoBytes) (off len : UInt64) : Result :=
  if off > src.len || len > src.len - off then a.limbs.freeThen none
  else
    let n := trimBytes src off len
    if n ≤ 8 then fromU64 a (readTail src off n 0)
    else if n > maxNatBytes then a.limbs.freeThen none
    else
      let v := a.limbs
      let start := v.len
      let k := (n + 7) / 8
      match reserve v k with
      | none => none
      | some w =>
        let full := k - 1
        let w := readWords w src off full
        let tail := readTail src (off + full * 8) (n - full * 8) 0
        finish (w.push tail) start k

def cmpLoop (v : LinU64Vec) (x y n : UInt64) : LinU64Vec × Ordering :=
  if _h : n = 0 then (v, .eq)
  else
    let p := digit v x (n - 1)
    let q := digit v y (n - 1)
    if p == q then cmpLoop v x y (n - 1)
    else (v, if p < q then .lt else .gt)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def natCmp (a : NatArena) (x y : BigNatVal) : NatArena × Ordering :=
  if x == y then (a, .eq)
  else if x < bigBit || y < bigBit then (a, if x < y then .lt else .gt)
  else if size x != size y then (a, if size x < size y then .lt else .gt)
  else
    let (v, c) := cmpLoop a.limbs x y (size x)
    (⟨v⟩, c)

def natEq (a : NatArena) (x y : BigNatVal) : NatArena × Bool :=
  let (a, c) := natCmp a x y
  (a, match c with | .eq => true | _ => false)

def natBeq (a : NatArena) (x y : BigNatVal) := natEq a x y

def natBle (a : NatArena) (x y : BigNatVal) : NatArena × Bool :=
  let (a, c) := natCmp a x y
  (a, match c with | .gt => false | _ => true)

def hashLoop (v : LinU64Vec) (x n acc : UInt64) : NatArena × UInt64 :=
  if _h : n = 0 then (⟨v⟩, acc)
  else hashLoop v x (n - 1) ((acc ^^^ digit v x (n - 1)) * 0x100000001b3)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def natHash (a : NatArena) (x : BigNatVal) : NatArena × UInt64 :=
  if x < bigBit then (a, x * 0x9e3779b97f4a7c15)
  else hashLoop a.limbs x (size x) 0xcbf29ce484222325

def low64 (a : NatArena) (x : BigNatVal) : NatArena × UInt64 :=
  let v := a.limbs
  let r := if x < bigBit then x else v.get (offset x)
  (⟨v⟩, r)

def eqU64LeRoBytes (u : UInt64) (src : RoBytes) (off len : UInt64) : Bool :=
  if off > src.len || len > src.len - off then false else
  let n := trimBytes src off len
  n ≤ 8 && readTail src off n 0 == u

def eqRoBytesLoop (src : RoBytes) (i j n : UInt64) : Bool :=
  if _h : n = 0 then true
  else src.getByte i == src.getByte j && eqRoBytesLoop src (i + 1) (j + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def eqRoBytes (src : RoBytes) (off1 len1 off2 len2 : UInt64) : Bool :=
  if off1 > src.len || len1 > src.len - off1 || off2 > src.len || len2 > src.len - off2 then false
  else
    let n1 := trimBytes src off1 len1
    let n2 := trimBytes src off2 len2
    n1 == n2 && (off1 == off2 || eqRoBytesLoop src off1 off2 n1)

def eqWordsLoop (v : LinU64Vec) (x : BigNatVal) (src : RoBytes) (off i n : UInt64) :
    LinU64Vec × Bool :=
  if _h : n = 0 then (v, true)
  else if digit v x i != src.readU64LE off then (v, false)
  else eqWordsLoop v x src (off + 8) (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def eqLeRoBytes (a : NatArena) (x : BigNatVal) (src : RoBytes) (off len : UInt64) :
    NatArena × Bool :=
  if off > src.len || len > src.len - off then (a, false)
  else
    let n := trimBytes src off len
    if x < bigBit then (a, n ≤ 8 && readTail src off n 0 == x)
    else
      let v := a.limbs
      let sx := size x
      let blen := (bitLength v x + 7) / 8
      if n != blen then (⟨v⟩, false)
      else
        let topIdx := sx - 1
        let tailLen := n - topIdx * 8
        if digit v x topIdx != readTail src (off + topIdx * 8) tailLen 0 then (⟨v⟩, false)
        else
          let (v, ok) := eqWordsLoop v x src off 0 topIdx
          (⟨v⟩, ok)

def eqU64 (a : NatArena) (x : BigNatVal) (u : UInt64) : NatArena × Bool :=
  let (a, o) := toU64? a x
  (a, match o with | some v => v == u | none => false)

inductive Op where
  | add | sub | land | lor | xor

def zipLoop (v : LinU64Vec) (op : Op) (x y i n carry : UInt64) : LinU64Vec :=
  if _h : n = 0 then
    if carry == 0 then v else v.push carry
  else
    let p := digit v x i
    let q := digit v y i
    match op with
    | .add =>
      let s1 := p + q
      let c1 : UInt64 := if s1 < p then 1 else 0
      let s2 := s1 + carry
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      zipLoop (v.push s2) op x y (i + 1) (n - 1) (c1 + c2)
    | .sub =>
      let d1 := p - q
      let b1 : UInt64 := if p < q then 1 else 0
      let d2 := d1 - carry
      let b2 : UInt64 := if d1 < carry then 1 else 0
      zipLoop (v.push d2) op x y (i + 1) (n - 1) (b1 + b2)
    | .land => zipLoop (v.push (p &&& q)) op x y (i + 1) (n - 1) 0
    | .lor => zipLoop (v.push (p ||| q)) op x y (i + 1) (n - 1) 0
    | .xor => zipLoop (v.push (p ^^^ q)) op x y (i + 1) (n - 1) 0
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- Specialized branch-free inner limb loops for big-by-big arithmetic.
def addDirectLoop (v : LinU64Vec) (ox oy sx sy i n carry : UInt64) : LinU64Vec :=
  if _h : n = 0 then
    if carry == 0 then v else v.push carry
  else
    let p := if i < sx then v.get (ox + i) else 0
    let q := if i < sy then v.get (oy + i) else 0
    let s1 := p + q
    let c1 : UInt64 := if s1 < p then 1 else 0
    let s2 := s1 + carry
    let c2 : UInt64 := if s2 < s1 then 1 else 0
    addDirectLoop (v.push s2) ox oy sx sy (i + 1) (n - 1) (c1 + c2)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def subDirectLoop (v : LinU64Vec) (ox oy sx sy i n borrow : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let p := if i < sx then v.get (ox + i) else 0
    let q := if i < sy then v.get (oy + i) else 0
    let d1 := p - q
    let b1 : UInt64 := if p < q then 1 else 0
    let d2 := d1 - borrow
    let b2 : UInt64 := if d1 < borrow then 1 else 0
    subDirectLoop (v.push d2) ox oy sx sy (i + 1) (n - 1) (b1 + b2)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def landDirectLoop (v : LinU64Vec) (ox oy i n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else landDirectLoop (v.push (v.get (ox + i) &&& v.get (oy + i))) ox oy (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def lorDirectLoop (v : LinU64Vec) (ox oy sx sy i n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let p := if i < sx then v.get (ox + i) else 0
    let q := if i < sy then v.get (oy + i) else 0
    lorDirectLoop (v.push (p ||| q)) ox oy sx sy (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def xorDirectLoop (v : LinU64Vec) (ox oy sx sy i n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let p := if i < sx then v.get (ox + i) else 0
    let q := if i < sy then v.get (oy + i) else 0
    xorDirectLoop (v.push (p ^^^ q)) ox oy sx sy (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def zip (a : NatArena) (op : Op) (x y : BigNatVal) : Result :=
  let sx := size x
  let sy := size y
  let n := match op with
    | .land => if sx < sy then sx else sy
    | _ => if sx > sy then sx else sy
  let v := a.limbs
  let start := v.len
  match reserve v (n + 1) with
  | none => none
  | some w =>
    let w :=
      if x >= bigBit && y >= bigBit then
        let ox := offset x
        let oy := offset y
        match op with
        | .add => addDirectLoop w ox oy sx sy 0 n 0
        | .sub => subDirectLoop w ox oy sx sy 0 n 0
        | .land => landDirectLoop w ox oy 0 n
        | .lor => lorDirectLoop w ox oy sx sy 0 n
        | .xor => xorDirectLoop w ox oy sx sy 0 n
      else zipLoop w op x y 0 n 0
    let len := w.len - start
    finish w start len

def natAdd (a : NatArena) (x y : BigNatVal) : Result :=
  if x < bigBit && y < bigBit then fromU64 a (x + y)
  else zip a .add x y

def natSucc (a : NatArena) (x : BigNatVal) : Result := natAdd a x 1

def natSub (a : NatArena) (x y : BigNatVal) : Result :=
  if x < bigBit && y < bigBit then some (a, if x < y then 0 else x - y)
  else
    let (a, le) := natBle a x y
    if le then some (a, 0) else zip a .sub x y

def natLand (a : NatArena) (x y : BigNatVal) : Result :=
  if x == 0 || y == 0 then some (a, 0)
  else if x < bigBit && y < bigBit then some (a, x &&& y)
  else if x < bigBit then
    let v := a.limbs
    let r := x &&& v.get (offset y)
    some (⟨v⟩, r)
  else if y < bigBit then
    let v := a.limbs
    let r := v.get (offset x) &&& y
    some (⟨v⟩, r)
  else zip a .land x y

def natLor (a : NatArena) (x y : BigNatVal) : Result :=
  if x < bigBit && y < bigBit then some (a, x ||| y) else zip a .lor x y

def natXor (a : NatArena) (x y : BigNatVal) : Result :=
  if x < bigBit && y < bigBit then some (a, x ^^^ y) else zip a .xor x y

def zeros (v : LinU64Vec) (n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v else zeros (v.push 0) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- Direct-indexed 64-bit limb multiply-accumulate: zero digit/bounds branching in inner loop.
-- Exact 64-bit limb law: (B-1)^2 + (B-1) + (B-1) = B^2 - 1 for B = 2^64.
def mulRowDirect (v : LinU64Vec) (atIdx p oyIdx n carry : UInt64) : LinU64Vec :=
  if _h : n = 0 then v.set atIdx carry
  else
    let q := v.get oyIdx
    if q == 0 && carry == 0 then
      mulRowDirect v (atIdx + 1) p (oyIdx + 1) (n - 1) 0
    else
      let lo := p * q
      let hi := BitOps.umulhi64 p q
      let acc := v.get atIdx
      let s1 := lo + acc
      let c1 : UInt64 := if s1 < lo then 1 else 0
      let s2 := s1 + carry
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      mulRowDirect (v.set atIdx s2) (atIdx + 1) p (oyIdx + 1) (n - 1) (hi + c1 + c2)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def mulRow (v : LinU64Vec) (atIdx p y j n carry : UInt64) : LinU64Vec :=
  if _h : n = 0 then v.set atIdx carry
  else
    let q := digit v y j
    if q == 0 && carry == 0 then
      mulRow v (atIdx + 1) p y (j + 1) (n - 1) 0
    else
      let lo := p * q
      let hi := BitOps.umulhi64 p q
      let acc := v.get atIdx
      let s1 := lo + acc
      let c1 : UInt64 := if s1 < lo then 1 else 0
      let s2 := s1 + carry
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      mulRow (v.set atIdx s2) (atIdx + 1) p y (j + 1) (n - 1) (hi + c1 + c2)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

/-- Count leading zero limbs at the low end of a big limb slice (skip zero prefix in mul). -/
def lowZeroLimbs (v : LinU64Vec) (base n acc : UInt64) : LinU64Vec × UInt64 :=
  if _h : n = 0 then (v, acc)
  else if v.get base != 0 then (v, acc)
  else lowZeroLimbs v (base + 1) (n - 1) (acc + 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def mulRowsDirect (v : LinU64Vec) (start x oyOff sySkip syEff i n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let p := digit v x i
    if p == 0 then mulRowsDirect v start x oyOff sySkip syEff (i + 1) (n - 1)
    else
      let v := mulRowDirect v (start + i + sySkip) p (oyOff + sySkip) syEff 0
      mulRowsDirect v start x oyOff sySkip syEff (i + 1) (n - 1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def mulRows (v : LinU64Vec) (start x y i n sy : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let p := digit v x i
    if p == 0 then mulRows v start x y (i + 1) (n - 1) sy
    else
      let v := mulRow v (start + i) p y 0 sy 0
      mulRows v start x y (i + 1) (n - 1) sy
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def natMul (a : NatArena) (x y : BigNatVal) : Result :=
  if x == 0 || y == 0 then some (a, 0)
  else if x == 1 then some (a, y)
  else if y == 1 then some (a, x)
  else if x < bigBit && y < bigBit && BitOps.umulhi64 x y == 0 then fromU64 a (x * y)
  else
    let (ox, oy) := if size x <= size y then (x, y) else (y, x)
    let sx := size ox
    let sy := size oy
    let n := sx + sy
    let v := a.limbs
    let start := v.len
    if n > maxLimbs + 1 then v.freeThen none
    else match reserve v n with
    | none => none
    | some w =>
      let w := zeros w n
      let w :=
        if oy >= bigBit then
          let oyOff := offset oy
          let (w, skip) := lowZeroLimbs w oyOff sy 0
          mulRowsDirect w start ox oyOff skip (sy - skip) 0 sx
        else mulRows w start ox oy 0 sx sy
      finish w start n

-- For left shifts, wrapping subtraction maps positions below the first
-- occupied limb to indices outside the input. digit zero-extends there.
@[always_inline] def shifted (v : LinU64Vec) (x i bits : UInt64) : UInt64 :=
  if bits == 0 then digit v x i
  else (digit v x i <<< bits) ||| (digit v x (i - 1) >>> (64 - bits))

def shiftLoop (v : LinU64Vec) (x i bits n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let z := shifted v x i bits
    shiftLoop (v.push z) x (i + 1) bits (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def shiftWords (v : LinU64Vec) (x i bits len : UInt64) : Result :=
  let n := (len + 63) / 64
  let start := v.len
  match reserve v n with
  | none => none
  | some w => finish (shiftLoop w x i bits n) start n

def natShiftLeft (a : NatArena) (x k : BigNatVal) : Result :=
  if x == 0 then some (a, 0)
  else if k > 0xffffffff || storageBytes x + k / 8 + 1 > maxNatBytes then a.limbs.freeThen none
  else
    let v := a.limbs
    let len := bitLength v x + k
    if len > maxNatBytes * 8 then v.freeThen none
    else if len < 63 then some (⟨v⟩, x <<< k)
    else shiftWords v x (0 - k / 64) (k % 64) len

def natShiftRight (a : NatArena) (x k : BigNatVal) : Result :=
  let v := a.limbs
  let len := bitLength v x
  if k ≥ len then some (⟨v⟩, 0)
  else if x < bigBit then some (⟨v⟩, x >>> k)
  else
    let r := k % 64
    if r == 0 then shiftWords v x (k / 64) 0 (len - k)
    else shiftWords v x (k / 64 + 1) (64 - r) (len - k)

def powLoop (a : NatArena) (x k acc fuel : UInt64) : Result :=
  if _h : fuel = 0 then some (a, acc)
  else if k == 0 then some (a, acc)
  else if k == 1 then natMul a acc x
  else match natMul a x x with
  | none => none
  | some (a, sq) =>
    if k &&& 1 == 0 then powLoop a sq (k >>> 1) acc (fuel - 1)
    else match natMul a acc x with
    | none => none
    | some (a, r) => powLoop a sq (k >>> 1) r (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def natPow (a : NatArena) (x k : BigNatVal) : Result :=
  if k > 0xffffffff then a.limbs.freeThen none
  else if k == 0 then some (a, 1)
  else if x ≤ 1 then some (a, x)
  else if x < bigBit && (x &&& (x - 1)) == 0 then
    let tz := 63 - BitOps.clz64 x
    if k > (maxNatBytes * 8) / tz then a.limbs.freeThen none
    else natShiftLeft a 1 (tz * k)
  else
    let v := a.limbs
    let bits := bitLength v x
    if bits > maxNatBytes * 8 / k || storageBytes x > maxNatBytes / k then v.freeThen none
    else powLoop ⟨v⟩ x k 1 32

/-! Exact power-of-2 divisor detection (`y = 2^k`): enables O(n) shift/mask
division and modulo without long division. -/

def allZeroLoop (v : LinU64Vec) (base n : UInt64) : LinU64Vec × Bool :=
  if _h : n = 0 then (v, true)
  else if v.get (base + n - 1) != 0 then (v, false)
  else allZeroLoop v base (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def pow2Shift (v : LinU64Vec) (y : BigNatVal) : LinU64Vec × Option UInt64 :=
  if y == 0 then (v, none)
  else if y < bigBit then
    if (y &&& (y - 1)) == 0 then (v, some (BitOps.ctz64 y)) else (v, none)
  else
    let sy := size y
    let off := offset y
    let top := v.get (off + sy - 1)
    if (top &&& (top - 1)) != 0 then (v, none)
    else
      let (v, ok) := allZeroLoop v off (sy - 1)
      if ok then (v, some ((sy - 1) * 64 + BitOps.ctz64 top)) else (v, none)

def copyLowLoop (v : LinU64Vec) (x i n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else copyLowLoop (v.push (digit v x i)) x (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def modPow2 (a : NatArena) (x bits : BigNatVal) : Result :=
  if bits == 0 || x == 0 then some (a, 0)
  else
    let v := a.limbs
    let len := bitLength v x
    if len <= bits then some (⟨v⟩, x)
    else if bits < 63 then
      let mask := ((1 : UInt64) <<< bits) - 1
      let r := digit v x 0 &&& mask
      some (⟨v⟩, r)
    else
      let full := bits / 64
      let rem := bits % 64
      let need := full + (if rem == 0 then 0 else 1)
      let start := v.len
      match reserve v need with
      | none => none
      | some w =>
        let w := copyLowLoop w x 0 full
        let w := if rem == 0 then w else
          let mask := ((1 : UInt64) <<< rem) - 1
          w.push (digit w x full &&& mask)
        finish w start need

/-! Single-limb division fast path for 32-bit divisors (`y < 2^32`). -/

def mod1Loop (v : LinU64Vec) (x y rem n : UInt64) : LinU64Vec × UInt64 :=
  if _h : n = 0 then (v, rem)
  else
    let d := digit v x (n - 1)
    let curHi := (rem <<< 32) ||| (d >>> 32)
    let rem1 := curHi % y
    let curLo := (rem1 <<< 32) ||| (d &&& 0xffffffff)
    mod1Loop v x y (curLo % y) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def div1Loop (v : LinU64Vec) (q x y rem n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let d := digit v x (n - 1)
    let curHi := (rem <<< 32) ||| (d >>> 32)
    let qHi := curHi / y
    let rem1 := curHi % y
    let curLo := (rem1 <<< 32) ||| (d &&& 0xffffffff)
    let qLo := curLo / y
    let word := (qHi <<< 32) ||| qLo
    div1Loop (v.set (q + n - 1) word) q x y (curLo % y) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

/-! Binary long division in 64-bit limbs. -/

def geShift (v : LinU64Vec) (r y bits n : UInt64) : LinU64Vec × Bool :=
  if _h : n = 0 then (v, true)
  else
    let p := v.get (r + n - 1)
    let q := shifted v y (n - 1) bits
    if p == q then geShift v r y bits (n - 1) else (v, decide (p > q))
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def subShift (v : LinU64Vec) (r y bits i n borrow : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let p := v.get (r + i)
    let q := shifted v y i bits
    let d1 := p - q
    let b1 : UInt64 := if p < q then 1 else 0
    let d2 := d1 - borrow
    let b2 : UInt64 := if d1 < borrow then 1 else 0
    subShift (v.set (r + i) d2) r y bits (i + 1) (n - 1) (b1 + b2)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def divLoop (v : LinU64Vec) (q r y n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else
    let i := (n - 1) / 64
    let bits := (n - 1) % 64
    let (v, ge) := geShift v (r + i) y bits (size y + 1)
    if ge then
      let w := subShift v (r + i) y bits 0 (size y + 1) 0
      if q == r then divLoop w q r y (n - 1)
      else
        let word := w.get (q + i) ||| ((1 : UInt64) <<< bits)
        divLoop (w.set (q + i) word) q r y (n - 1)
    else divLoop v q r y (n - 1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def divMod (a : NatArena) (x y : BigNatVal) (quot : Bool) : Result :=
  if y == 0 then some (a, if quot then 0 else x)
  else if x < bigBit && y < bigBit then some (a, if quot then x / y else x % y)
  else if y == 1 then some (a, if quot then x else 0)
  else
    let (a, le) := natBle a x y
    if le then
      let (a, eq) := natEq a x y
      if eq then some (a, if quot then 1 else 0) else some (a, if quot then 0 else x)
    else
      let (v, p2) := pow2Shift a.limbs y
      match p2 with
      | some k =>
        if quot then natShiftRight ⟨v⟩ x k else modPow2 ⟨v⟩ x k
      | none =>
        if y < 0x100000000 then
          let sx := size x
          if !quot then
            let (v, rem) := mod1Loop v x y 0 sx
            some (⟨v⟩, rem)
          else
            let q := v.len
            match reserve v sx with
            | none => none
            | some w => finish (div1Loop (zeros w sx) q x y 0 sx) q sx
        else
          let n := bitLength v x - bitLength v y + 1
          let q := v.len
          let m := if quot then (n + 63) / 64 else 0
          match reserve v (m + size x) with
          | none => none
          | some w =>
            let w := shiftLoop (zeros w m) x 0 0 (size x)
            finish (divLoop w q (q + m) y n) q (if quot then m else size x)

def natDiv (a : NatArena) (x y : BigNatVal) : Result := divMod a x y true
def natMod (a : NatArena) (x y : BigNatVal) : Result := divMod a x y false

-- Slide live Euclidean operands down over discarded remainders. Sources
-- are in allocation order and always above or at their destinations.
def slide (v : LinU64Vec) (dst src n : UInt64) : LinU64Vec :=
  if _h : n = 0 then v
  else slide (v.set dst (v.get src)) (dst + 1) (src + 1) (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def moveTo (v : LinU64Vec) (mark x : UInt64) : LinU64Vec × UInt64 × UInt64 :=
  if x < bigBit || offset x < mark then (v, x, mark)
  else
    let w := slide v mark (offset x) (size x)
    (w, bigBit ||| (size x <<< 31) ||| mark, mark + size x)

def gcdLoop (a : NatArena) (mark x y fuel : UInt64) : Result :=
  if _h : fuel = 0 then a.limbs.freeThen none
  else if y == 0 then some (a, x)
  else match natMod a x y with
  | none => none
  | some (a, r) =>
    let (w, b, pos) := moveTo a.limbs mark y
    let (w, c, stop) := moveTo w pos r
    gcdLoop ⟨w.truncate stop⟩ mark b c (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def natGcd (a : NatArena) (x y : BigNatVal) : Result :=
  -- At most one initial swap, then every two steps halve the divisor.
  let v := a.limbs
  let mark := v.len
  let fuel := 2 * bitLength v y + 3
  gcdLoop ⟨v⟩ mark x y fuel

end BigNat
end LambekKernel
