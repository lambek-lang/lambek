import LambekKernel.KexpSpec
import LambekStd.LinBuf
import LambekStd.LinArray
import LambekStd.LinVec

/-! KEXP v1 structural pass. The result is a tensor of the original borrow,
a packed header buffer, ordinary constants and well-known IDs. The caller
freezes the buffer alongside the original borrow for Phase1Env.ofParsed. -/
namespace LambekKernel
open LambekStd Kexp

abbrev ParsedKexp := RoBytes × LinBuf × LinU32Vec × LinU32Buf

namespace KexpParse

theorem pred64_lt {n : UInt64} (h : n ≠ 0) : (n - 1).toNat < n.toNat := by
  have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by exact p)]
  exact Nat.sub_lt p Nat.zero_lt_one

structure Sections where
  nn : UInt64
  nl : UInt64
  ne : UInt64
  nd : UInt64
  nb : UInt64
  na : UInt64
  aux : UInt64
  names : UInt64
  levels : UInt64
  exprs : UInt64
  decls : UInt64

def digest (r : RoBytes) (h i n : UInt64) : UInt64 :=
  if n = 0 then h else digest r (fnv1a64Step h (r.getByte i)) (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def zeros (r : RoBytes) (i n : UInt64) : Bool :=
  if n = 0 then true else r.getByte i == 0 && zeros r (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Each count is widened before scaling. Even with all counts maximal
the last offset is below 2^39. The local ID bit is reserved. -/
def sections (r : RoBytes) (verifyDigest : Bool := true) : Option Sections :=
  if r.len < 64 || r.readU32LE 0 != magic || r.readU32LE 4 != version ||
     r.readU32LE 8 > policyConstructive || r.readU32LE 12 > hasParentHash ||
     (r.readU32LE 12 == 0 && r.readU64LE 48 != 0) || r.readU64LE 56 != r.len-64 then none else
  let nn := (r.readU32LE 16).toUInt64
  let nl := (r.readU32LE 20).toUInt64
  let ne := (r.readU32LE 24).toUInt64
  let nd := (r.readU32LE 28).toUInt64
  let nb := (r.readU32LE 32).toUInt64
  let na := (r.readU32LE 36).toUInt64
  let aux := 64 + ((nb+7) &&& 0xfffffffffffffff8)
  let names := aux + ((4*na+7) &&& 0xfffffffffffffff8)
  let levels := names + 16*nn
  let exprs := levels + 16*nl
  let decls := exprs + 24*ne
  if nn == 0 || nl == 0 || nn > 0x80000000 || nl > 0x80000000 || ne > 0x80000000 ||
     decls + 32*nd != r.len || !zeros r (64+nb) (aux-64-nb) ||
     !zeros r (aux+4*na) (names-aux-4*na) ||
     (verifyDigest && digest r fnvOffsetBasis 64 (r.len-64) != r.readU64LE 40) then none
  else some ⟨nn,nl,ne,nd,nb,na,aux,names,levels,exprs,decls⟩

def utf8 (r : RoBytes) (i n : UInt64) (need lo hi : UInt8) : Bool :=
  if n = 0 then need == 0 else
  let b := r.getByte i
  if need != 0 then
    b >= lo && b <= hi && utf8 r (i+1) (n-1) (need-1) 128 191
  else if b < 128 then utf8 r (i+1) (n-1) 0 0 0
  else if b < 194 then false
  else if b < 224 then utf8 r (i+1) (n-1) 1 128 191
  else if b < 240 then utf8 r (i+1) (n-1) 2 (if b == 224 then 160 else 128) (if b == 237 then 159 else 191)
  else if b < 245 then utf8 r (i+1) (n-1) 3 (if b == 240 then 144 else 128) (if b == 244 then 143 else 191)
  else false
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- Lean 4.36 mixHash and the distinct MurmurHash64A byte mixer.
def mul : UInt64 := 0xc6a4a7935bd1e995
def mix (h k : UInt64) : UInt64 :=
  let x := k * mul
  (h ^^^ x ^^^ (x >>> 47) ^^^ mul) * mul

def lowBytes (r : RoBytes) (i n acc : UInt64) : UInt64 :=
  if n = 0 then acc else lowBytes r i (n-1) ((acc <<< 8) ||| (r.getByte (i+n-1)).toUInt64)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def hashWords (r : RoBytes) (i n h : UInt64) : UInt64 :=
  if n = 0 then h else
  let x := r.readU64LE i * mul
  hashWords r (i+8) (n-1) ((h ^^^ ((x ^^^ (x >>> 47)) * mul)) * mul)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def hashBytes (r : RoBytes) (i n : UInt64) : UInt64 :=
  let h := hashWords r i (n/8) (11 ^^^ (n * mul))
  let k := n % 8
  let h := if k == 0 then h else (h ^^^ lowBytes r (i+n-k) k 0) * mul
  let h := (h ^^^ (h >>> 47)) * mul
  h ^^^ (h >>> 47)

-- Exact little-endian component comparisons, including length. Slot 43
-- holds the temporary parent of Classical.choice and is never serialized.
def rootSlot (a b len : UInt64) : UInt32 :=
  if len == 2 && a == 0x7145 then 0 else -- Eq
  if len == 4 && a == 0x746f7551 then 2 else -- Quot
  if len == 3 && a == 0x74614e then 6 else -- Nat
  if len == 4 && a == 0x6c6f6f42 then 23 else -- Bool
  if len == 6 && a == 0x676e69727453 then 26 else -- String
  if len == 9 && a == 0x6172724165747942 && b == 0x79 then 28 else -- ByteArray
  if len == 5 && a == 0x7961727241 then 32 else -- Array
  if len == 4 && a == 0x7473694c then 34 else -- List
  if len == 5 && a == 0x38746e4955 then 37 else -- UInt8
  if len == 11 && a == 0x6465527265676165 && b == 0x656375 then 39 else -- eagerReduce
  if len == 7 && a == 0x747865706f7270 then 40 else -- propext
  if len == 9 && a == 0x6163697373616c43 && b == 0x6c then 43 else -- Classical
  0xffffffff

def EqSlot (a _b len : UInt64) : UInt32 :=
  if len == 4 && a == 0x6c666572 then 1 else -- Eq.refl
  0xffffffff

def QuotSlot (a _b len : UInt64) : UInt32 :=
  if len == 2 && a == 0x6b6d then 3 else -- Quot.mk
  if len == 4 && a == 0x7466696c then 4 else -- Quot.lift
  if len == 3 && a == 0x646e69 then 5 else -- Quot.ind
  if len == 5 && a == 0x646e756f73 then 42 else -- Quot.sound
  0xffffffff

def NatSlot (a b len : UInt64) : UInt32 :=
  if len == 4 && a == 0x6f72657a then 7 else -- Nat.zero
  if len == 4 && a == 0x63637573 then 8 else -- Nat.succ
  if len == 3 && a == 0x646461 then 9 else -- Nat.add
  if len == 3 && a == 0x627573 then 10 else -- Nat.sub
  if len == 3 && a == 0x6c756d then 11 else -- Nat.mul
  if len == 3 && a == 0x776f70 then 12 else -- Nat.pow
  if len == 3 && a == 0x646367 then 13 else -- Nat.gcd
  if len == 3 && a == 0x646f6d then 14 else -- Nat.mod
  if len == 3 && a == 0x766964 then 15 else -- Nat.div
  if len == 3 && a == 0x716562 then 16 else -- Nat.beq
  if len == 3 && a == 0x656c62 then 17 else -- Nat.ble
  if len == 4 && a == 0x646e616c then 18 else -- Nat.land
  if len == 3 && a == 0x726f6c then 19 else -- Nat.lor
  if len == 3 && a == 0x726f78 then 20 else -- Nat.xor
  if len == 9 && a == 0x66654c7466696873 && b == 0x74 then 21 else -- Nat.shiftLeft
  if len == 10 && a == 0x6769527466696873 && b == 0x7468 then 22 else -- Nat.shiftRight
  0xffffffff

def BoolSlot (a _b len : UInt64) : UInt32 :=
  if len == 5 && a == 0x65736c6166 then 24 else -- Bool.false
  if len == 4 && a == 0x65757274 then 25 else -- Bool.true
  0xffffffff

def StringSlot (a b len : UInt64) : UInt32 :=
  if len == 11 && a == 0x724165747942666f && b == 0x796172 then 27 else -- String.ofByteArray
  0xffffffff

def ByteArraySlot (a b len : UInt64) : UInt32 :=
  if len == 2 && a == 0x6b6d then 29 else -- ByteArray.mk
  if len == 4 && a == 0x657a6973 then 30 else -- ByteArray.size
  if len == 9 && a == 0x74614e7341746567 && b == 33 then 31 else -- ByteArray.getAsNat!
  0xffffffff

def ArraySlot (a _b len : UInt64) : UInt32 :=
  if len == 2 && a == 0x6b6d then 33 else -- Array.mk
  0xffffffff

def ListSlot (a _b len : UInt64) : UInt32 :=
  if len == 3 && a == 0x6c696e then 35 else -- List.nil
  if len == 4 && a == 0x736e6f63 then 36 else -- List.cons
  0xffffffff

def UInt8Slot (a _b len : UInt64) : UInt32 :=
  if len == 5 && a == 0x74614e666f then 38 else -- UInt8.ofNat
  0xffffffff

def ClassicalSlot (a _b len : UInt64) : UInt32 :=
  if len == 6 && a == 0x6563696f6863 then 41 else -- Classical.choice
  0xffffffff

def resolve (r : RoBytes) (wk : LinU32Buf) (id parent : UInt32) (off len : UInt64) : LinU32Buf :=
  if len > 11 then wk else
  let a := if len < 8 then lowBytes r off len 0 else r.readU64LE off
  let b := if len > 8 then lowBytes r (off+8) (len-8) 0 else 0
  let slot := if parent == 0 then rootSlot a b len else
    if parent == wk.get 0 then EqSlot a b len else
    if parent == wk.get 2 then QuotSlot a b len else
    if parent == wk.get 6 then NatSlot a b len else
    if parent == wk.get 23 then BoolSlot a b len else
    if parent == wk.get 26 then StringSlot a b len else
    if parent == wk.get 28 then ByteArraySlot a b len else
    if parent == wk.get 32 then ArraySlot a b len else
    if parent == wk.get 34 then ListSlot a b len else
    if parent == wk.get 37 then UInt8Slot a b len else
    if parent == wk.get 43 then ClassicalSlot a b len else
    0xffffffff
  if slot == 0xffffffff then wk else wk.set slot.toUInt64 id

def equalTail (r : RoBytes) (p q n : UInt64) : Bool :=
  if n = 0 then true else
  r.getByte p == r.getByte q && equalTail r (p+1) (q+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def equalWords (r : RoBytes) (p q words tail : UInt64) : Bool :=
  if words = 0 then equalTail r p q tail else
  r.readU64LE p == r.readU64LE q && equalWords r (p+8) (q+8) (words-1) tail
termination_by words.toNat
decreasing_by exact pred64_lt (by assumption)

def equalRun (r : RoBytes) (p q n : UInt64) : Bool :=
  equalWords r p q (n/8) (n%8)

-- Interned parents make component equality sufficient. Reject aliases so
-- ID equality is also structural equality for declaration and policy checks.
def nextPow2 (n cap : UInt64) (fuel : UInt64) : UInt64 :=
  if fuel = 0 then cap else if cap >= n then cap else nextPow2 n (cap <<< 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def uniqueName (r : RoBytes) (namesOff mask : UInt64) (m : LinU32Buf) (id slot fuel : UInt64) :
    Option LinU32Buf :=
  if fuel = 0 then m.freeThen none else
  let old := m.get slot
  if old == 0 then some (m.set slot id.toUInt32) else
  let p := namesOff + 16 * id
  let q := namesOff + 16 * old.toUInt64
  let same := r.readU64LE p == r.readU64LE q && r.readU32LE (p+12) == r.readU32LE (q+12) &&
    (if r.readU32LE p == NameTag.num then r.readU32LE (p+8) == r.readU32LE (q+8)
     else equalRun r (64+(r.readU32LE (p+8)).toUInt64) (64+(r.readU32LE (q+8)).toUInt64)
       (r.readU32LE (p+12)).toUInt64)
  if same then m.freeThen none else uniqueName r namesOff mask m id ((slot+1) &&& mask) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def namesLoop (r : RoBytes) (nn nb namesOff mask : UInt64) (verifyUtf8 : Bool)
    (hs : LinU64Vec) (wk m : LinU32Buf) (n : UInt64) : Option (LinU64Vec × LinU32Buf) :=
  if n = 0 then m.freeThen (some (hs, wk)) else
  let i := nn - n
  let p := namesOff + 16 * i
  let t := r.readU32LE p
  let parent := r.readU32LE (p+4)
  let a := (r.readU32LE (p+8)).toUInt64
  let b := (r.readU32LE (p+12)).toUInt64
  let valid := t == NameTag.num || (a+b <= nb &&
    ((t == NameTag.str && (!verifyUtf8 || utf8 r (64+a) b 0 0 0)) ||
     (t == NameTag.numBig && b > 8 && r.getByte (63+a+b) != 0)))
  if parent.toUInt64 >= i || !valid then m.freeThen (hs.freeThen (wk.freeThen none)) else
  let h := mix (hs.get parent.toUInt64) (if t == NameTag.str then hashBytes r (64+a) b
    else if t == NameTag.num then r.readU64LE (p+8) else 17)
  match uniqueName r namesOff mask m i ((h ^^^ (h >>> 32)) &&& mask) (mask + 1) with
  | none => hs.freeThen (wk.freeThen none)
  | some m =>
    let wk := if t == NameTag.str then resolve r wk i.toUInt32 parent (64+a) b else wk
    namesLoop r nn nb namesOff mask verifyUtf8 (hs.push h) wk m (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def parseNames (r : RoBytes) (s : Sections) (verifyUtf8 : Bool) : Option (LinU64Vec × LinU32Buf) :=
  if r.readU64LE s.names != 0 || r.readU64LE (s.names+8) != 0 then none else
  let cap := nextPow2 (2 * s.nn) 16 40
  match LinU64Vec.alloc (s.nn + s.nl) with
  | none => none
  | some hs =>
    match LinU32Buf.allocTag 1 44 with
    | none => hs.freeThen none
    | some wk =>
      match LinU32Buf.allocTag 2 cap with
      | none => hs.freeThen (wk.freeThen none)
      | some m => namesLoop r s.nn s.nb s.names (cap - 1) verifyUtf8 (hs.push 1723) (wk.fill 0xffffffff) (m.fill 0) (s.nn-1)

-- Name hashes precede level summaries in scratch. The latter use the
-- same low hash and parameter bit as expression headers.
def summary (h : UInt64) (param : Bool) : UInt64 :=
  (h &&& 0xffffffff) ||| (if param then 0x80000000000 else 0)

def levelsLoop (r : RoBytes) (s : Sections) (hs : LinU64Vec) (n : UInt64) : Option LinU64Vec :=
  if n = 0 then some hs else
  let i := s.nl-n
  let p := s.levels + 16*i
  let t := r.readU32LE p
  let a := (r.readU32LE (p+4)).toUInt64
  let b := (r.readU32LE (p+8)).toUInt64
  let valid := if i == 0 then t == LevelTag.zero && a == 0 && b == 0
    else if t == LevelTag.param then a < s.nn && b == 0
    else if t == LevelTag.succ then a < i && b == 0
    else (t == LevelTag.max || t == LevelTag.imax) && a < i && b < i
  if !valid || r.readU32LE (p+12) != 0 then hs.freeThen none else
  let h := if i == 0 then 2221
    else if t == LevelTag.param then summary (mix 2239 (hs.get a)) true
    else
      let x := hs.get (s.nn+a)
      let y := hs.get (s.nn+b)
      let hx := x &&& 0xffffffff
      let hy := y &&& 0xffffffff
      let hash := if t == LevelTag.succ then mix 2243 hx
        else mix (if t == LevelTag.max then 2251 else 2267) (mix hx hy)
      summary hash ((x ||| y) >>> 43 != 0)
  levelsLoop r s (hs.push h) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

@[inline] def maxWord (x y : UInt64) := if x < y then y else x

@[inline] def depth (h : UInt64) := (h >>> 32) &&& 255

@[inline] def rangeOf (h : UInt64) := h >>> 44

@[inline] def pack (hash flags d range : UInt64) : UInt64 :=
  let d := if d > 255 then 255 else d
  let range := if range > 0xfffff then 0xfffff else range
  (hash &&& (0xffffffff : UInt64)) ||| (d <<< 32) ||| (flags &&& (0x80000000000 : UInt64)) ||| (range <<< 44)

def literalHash (r : RoBytes) (verifyUtf8 : Bool) (t : UInt32) (p n lo hi small : UInt64) : Option UInt64 :=
  if t == ExprTag.litNat then
    if n > 134217728 || (n != 0 && r.getByte (p+n-1) == 0) then none else
    let x := if n < 8 then lowBytes r p n 0 else r.readU64LE p
    let fits := n <= 8 && x < 0x8000000000000000
    if (if fits then small == 1 && x == (lo ||| (hi <<< 32))
        else small == 0 && lo == 0 && hi == 0) then some x else none
  else if t == ExprTag.litStr && verifyUtf8 && !utf8 r p n 0 0 0 then none
  else some (hashBytes r p n)

def constLevels (r : RoBytes) (nn nl : UInt64) (hs : LinU64Vec) (p n hash flags : UInt64) :
    Option (LinU64Vec × UInt64 × UInt64) :=
  if n = 0 then some (hs,hash,flags) else
  let i := (r.readU32LE p).toUInt64
  if i >= nl then hs.freeThen none else
  let l := hs.get (nn+i)
  constLevels r nn nl hs (p+4) (n-1) (mix hash (l &&& 0xffffffff)) (flags ||| l)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- Absorbing 20-bit saturation: a range >= 0xfffff stays saturated through binders,
-- so no open expression can ever wrap or become closed, eliminating the 8*ne scratch table.
@[inline] def bindRange (rz : UInt64) : UInt64 :=
  if rz == 0 then 0 else if rz == 0xfffff then 0xfffff else rz - 1

@[inline] def stepExpr (r : RoBytes) (nn nl nb na auxOff : UInt64) (verifyUtf8 : Bool)
    (i : UInt64) (hs : LinU64Vec) (hdrs : LinBuf) (w0 w1 w2 : UInt64) :
    Option (LinU64Vec × LinBuf) :=
  let t := w0.toUInt32
  let a := w0 >>> 32
  let b := w1 &&& 0xffffffff
  let c := w1 >>> 32
  let d := w2 &&& 0xffffffff
  let e := w2 >>> 32
  if t == ExprTag.app then
    if a >= i || b >= i || c != 0 || d != 0 || e != 0 then hs.freeThen (hdrs.freeThen none) else
    let x := hdrs.readU64LE (8 * a)
    let y := hdrs.readU64LE (8 * b)
    let dep := 1 + maxWord (depth x) (depth y)
    let rng := maxWord (rangeOf x) (rangeOf y)
    some (hs, hdrs.writeU64LE (pack (mix x y) (x ||| y) dep rng))
  else if t == ExprTag.lam || t == ExprTag.forallE then
    if a >= nn || b > BinderTag.reserved.toUInt64 || c >= i || d >= i || e != 0 then hs.freeThen (hdrs.freeThen none) else
    let x := hdrs.readU64LE (8 * c)
    let z := hdrs.readU64LE (8 * d)
    let dep := 1 + maxWord (depth x) (depth z)
    let h := mix dep (mix (x &&& 0xffffffff) (z &&& 0xffffffff))
    let rng := maxWord (rangeOf x) (bindRange (rangeOf z))
    some (hs, hdrs.writeU64LE (pack h (x ||| z) dep rng))
  else if t == ExprTag.const then
    if a >= nn || b + c > na || d != 0 || e != 0 then hs.freeThen (hdrs.freeThen none) else
    match constLevels r nn nl hs (auxOff + 4 * b) c 7 0 with
    | none => hdrs.freeThen none
    | some (hs, hash, flags) =>
      let h := mix 5 (mix (hs.get a) hash)
      some (hs, hdrs.writeU64LE (pack h flags 0 0))
  else if t == ExprTag.bvar then
    if c != 0 || d != 0 || e != 0 then hs.freeThen (hdrs.freeThen none) else
    let idx := a ||| (b <<< 32)
    let rng := if b != 0 || a >= 0xfffff then 0xfffff else a + 1
    some (hs, hdrs.writeU64LE (pack (mix 7 idx) 0 0 rng))
  else if t == ExprTag.sort then
    if a >= nl || b != 0 || c != 0 || d != 0 || e != 0 then hs.freeThen (hdrs.freeThen none) else
    let l := hs.get (nn + a)
    some (hs, hdrs.writeU64LE (pack (mix 11 (l &&& 0xffffffff)) l 0 0))
  else if t == ExprTag.letE then
    if a >= nn || b >= i || c >= i || d >= i || e > 1 then hs.freeThen (hdrs.freeThen none) else
    let x := hdrs.readU64LE (8 * b)
    let y := hdrs.readU64LE (8 * c)
    let z := hdrs.readU64LE (8 * d)
    let dep := 1 + maxWord (depth x) (maxWord (depth y) (depth z))
    let h := mix dep (mix (x &&& 0xffffffff) (mix (y &&& 0xffffffff) (z &&& 0xffffffff)))
    let rng := maxWord (rangeOf x) (maxWord (rangeOf y) (bindRange (rangeOf z)))
    some (hs, hdrs.writeU64LE (pack h (x ||| y ||| z) dep rng))
  else if t == ExprTag.proj then
    if a >= nn || c >= i || d != 0 || e != 0 then hs.freeThen (hdrs.freeThen none) else
    let x := hdrs.readU64LE (8 * c)
    let dep := 1 + depth x
    let h := mix dep (mix (hs.get a) (mix b (x &&& 0xffffffff)))
    some (hs, hdrs.writeU64LE (pack h x dep (rangeOf x)))
  else if t == ExprTag.mdata then
    if a >= i || b != 0 || c != 0 || d != 0 || e != 0 then hs.freeThen (hdrs.freeThen none) else
    let x := hdrs.readU64LE (8 * a)
    some (hs, hdrs.writeU64LE x)
  else if t == ExprTag.litNat || t == ExprTag.litStr || t == ExprTag.litByteArray then
    if a + b > nb || (t != ExprTag.litNat && (c != 0 || d != 0 || e != 0)) then hs.freeThen (hdrs.freeThen none) else
    match literalHash r verifyUtf8 t (64 + a) b c d e with
    | none => hs.freeThen (hdrs.freeThen none)
    | some h => some (hs, hdrs.writeU64LE (summary (mix 3 h) false))
  else hs.freeThen (hdrs.freeThen none)

def exprsLoop (r : RoBytes) (nn nl ne nb na auxOff exprsOff : UInt64) (verifyUtf8 : Bool)
    (hs : LinU64Vec) (hdrs : LinBuf) (n : UInt64) : Option LinBuf :=
  if n = 0 then hs.freeThen (some hdrs) else
  let i := ne - n
  let p := exprsOff + 24 * i
  match stepExpr r nn nl nb na auxOff verifyUtf8 i hs hdrs
      (r.readU64LE p) (r.readU64LE (p + 8)) (r.readU64LE (p + 16)) with
  | none => none
  | some (hs, hdrs) => exprsLoop r nn nl ne nb na auxOff exprsOff verifyUtf8 hs hdrs (n - 1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def closed (h : UInt64) : Bool := h &&& 0xfffff70000000000 == 0

-- The first half of seen is stamped with declIdx+1 for parameter
-- distinctness. The second half records globally declared names.
def paramsLoop (r : RoBytes) (s : Sections) (seen : LinU32Buf) (stamp : UInt32)
    (p n : UInt64) : Option LinU32Buf :=
  if n = 0 then some seen else
  let id := (r.readU32LE p).toUInt64
  if id >= s.nn || seen.get id == stamp then seen.freeThen none else
    paramsLoop r s (seen.set id stamp) stamp (p+4) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def registerName (s : Sections) (seen : LinU32Buf) (name : UInt64) : Option LinU32Buf :=
  if name == 0 || name >= s.nn || seen.get (s.nn+name) != 0 then seen.freeThen none
  else some (seen.set (s.nn+name) 1)

abbrev Checked := Option (LinBuf × LinU32Buf)

def checkSignature (r : RoBytes) (s : Sections) (hdrs : LinBuf) (seen : LinU32Buf)
    (p : UInt64) : Checked :=
  let ty := (r.readU32LE (p+4)).toUInt64
  if ty >= s.ne || !closed (hdrs.readU64LE (8 * ty)) then hdrs.freeThen (seen.freeThen none) else
  match registerName s seen (r.readU32LE p).toUInt64 with
  | none => hdrs.freeThen none
  | some seen => some (hdrs,seen)

def ctorsLoop (r : RoBytes) (s : Sections) (hdrs : LinBuf) (seen : LinU32Buf)
    (p n : UInt64) : Checked :=
  if n = 0 then some (hdrs,seen) else
  match checkSignature r s hdrs seen p with
  | none => none
  | some (hdrs,seen) => ctorsLoop r s hdrs seen (p+8) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def typesLoop (r : RoBytes) (s : Sections) (hdrs : LinBuf) (seen : LinU32Buf)
    (p n : UInt64) : Checked :=
  if n = 0 then some (hdrs,seen) else
  let off := (r.readU32LE (p+8)).toUInt64
  let len := (r.readU32LE (p+12)).toUInt64
  let fl := r.readU32LE (p+16)
  if off+2*len > s.na || (fl &&& 0xffffff07) != 0 then hdrs.freeThen (seen.freeThen none) else
  match checkSignature r s hdrs seen p with
  | none => none
  | some (hdrs,seen) =>
    match ctorsLoop r s hdrs seen (s.aux+4*off) len with
    | none => none
    | some (hdrs,seen) => typesLoop r s hdrs seen (p+20) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def metadata (k a b : UInt32) : Bool :=
  if k == DeclKind.defn then
    let hint := a &&& 255
    hint <= hintRegular && (a >>> 8) <= safetyPartial && (hint == hintRegular || b == 0)
  else if k == DeclKind.induct then a <= 1 && b != 0
  else if k == DeclKind.ax || k == DeclKind.opaqueDecl then a <= 1 && b == 0
  else k <= DeclKind.quot && a == 0 && b == 0

def checkDecl (r : RoBytes) (s : Sections) (hdrs : LinBuf) (seen : LinU32Buf)
    (k name ty value count : UInt32) : Checked :=
  if k == DeclKind.induct then
    let p := s.aux + 4*value.toUInt64
    if value.toUInt64 + 5*count.toUInt64 > s.na || r.readU32LE p != name then
      hdrs.freeThen (seen.freeThen none)
    else typesLoop r s hdrs seen p count.toUInt64
  else
    let ok := if k == DeclKind.ax || k == DeclKind.quot then value == 0
      else value.toUInt64 < s.ne && closed (hdrs.readU64LE (8 * value.toUInt64))
    if !ok || ty.toUInt64 >= s.ne || !closed (hdrs.readU64LE (8 * ty.toUInt64)) then
      hdrs.freeThen (seen.freeThen none)
    else
      match registerName s seen name.toUInt64 with
      | none => hdrs.freeThen none
      | some seen => some (hdrs,seen)

def declsLoop (r : RoBytes) (s : Sections) (hdrs : LinBuf) (seen : LinU32Buf)
    (cs : LinU32Vec) (n : UInt64) : Option (LinBuf × LinU32Vec) :=
  if n = 0 then seen.freeThen (some (hdrs,cs)) else
  let i := s.nd-n
  let p := s.decls + 32*i
  let k := r.readU32LE p
  let name := r.readU32LE (p+4)
  let off := r.readU32LE (p+8)
  let len := r.readU32LE (p+12)
  let ty := r.readU32LE (p+16)
  let val := r.readU32LE (p+20)
  let a := r.readU32LE (p+24)
  let b := r.readU32LE (p+28)
  if !metadata k a b || off.toUInt64 + len.toUInt64 > s.na then
    hdrs.freeThen (seen.freeThen (cs.freeThen none))
  else
    match paramsLoop r s seen (i+1).toUInt32 (s.aux+4*off.toUInt64) len.toUInt64 with
    | none => hdrs.freeThen (cs.freeThen none)
    | some seen =>
      match checkDecl r s hdrs seen k name ty val b with
      | none => cs.freeThen none
      | some (hdrs,seen) =>
        let cs := if k >= DeclKind.quot then cs else
          let cs := (((cs.push k).push i.toUInt32).push name).push off
          let cs := (((cs.push len).push ty).push (if k == DeclKind.ax then 0xffffffff else val)).push a
          (((cs.push b).push 0).push 0).push 0
        declsLoop r s hdrs seen cs (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def parseBody (r : RoBytes) (s : Sections) (verifyUtf8 : Bool) (hs : LinU64Vec) :
    Option (LinBuf × LinU32Vec) :=
  match levelsLoop r s hs s.nl with
  | none => none
  | some hs =>
    -- LinBuf requires positive capacity even for an empty expression table.
    match LinBuf.alloc (if s.ne == 0 then 1 else 8 * s.ne) with
    | none => hs.freeThen none
    | some hdrs =>
      match exprsLoop r s.nn s.nl s.ne s.nb s.na s.aux s.exprs verifyUtf8 hs hdrs s.ne with
      | none => none
      | some hdrs =>
        match LinU32Buf.allocTag 4 (2*s.nn) with
        | none => hdrs.freeThen none
        | some seen =>
          match LinU32Vec.alloc (12*s.nd+1) with
          | none => hdrs.freeThen (seen.freeThen none)
          | some cs => declsLoop r s hdrs (seen.fill 0) cs s.nd

def parse (src : RoBytes) (verifyDigest : Bool) (verifyUtf8 : Bool := true) : Option ParsedKexp :=
  match sections src verifyDigest with
  | none => none
  | some s =>
    match parseNames src s verifyUtf8 with
    | none => none
    | some (hs,wk) =>
      match parseBody src s verifyUtf8 hs with
      | none => wk.freeThen none
      | some (hdrs,cs) => some (src,hdrs,cs,wk)

/-- The internal producer omits only the transport digest. All section,
name, UTF-8, DAG and declaration checks still apply to translated input. -/
def parseKexpTrusted (src : RoBytes) : Option ParsedKexp := parse src false true

/-- NDJSON already validates strict RFC 3629 UTF-8 on every name and string literal. -/
def parseKexpFromNdjson (src : RoBytes) : Option ParsedKexp := parse src false false

end KexpParse

def parseKexp (src : RoBytes) : Option ParsedKexp := KexpParse.parse src true

end LambekKernel
