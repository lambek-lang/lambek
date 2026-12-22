import LambekStd.LinVec
import LambekStd.RoBytes
import LambekKernel.KexpSpec

/-! Universe levels over the validated, topologically ordered KEXP tables.
Zero is always ID 0. Local nodes may reference either table. Clearing the
worker's slab invalidates all local IDs at once. -/
namespace LambekKernel
open LambekStd Kexp

structure LevelEnvView where
  ro : RoBytes
  levelsOff : UInt64
  numLevels : UInt32

structure LevelArena where
  words : LinU64Vec

def LevelArena.alloc (nodes : UInt64) : Option LevelArena :=
  if nodes > 0x7fffffff then none else
  match LinU64Vec.alloc (2 * nodes) with
  | none => none
  | some w => some ⟨w⟩

def LevelArena.clear (a : LevelArena) : LevelArena := ⟨a.words.clear⟩

namespace Level

theorem pred64_lt {n : UInt64} (h : n ≠ 0) : (n - 1).toNat < n.toNat := by
  have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by exact p)]
  exact Nat.sub_lt p Nat.zero_lt_one

def LOCAL_BIT : UInt32 := 0x80000000
def paramBit : UInt32 := 0x80000000
def positiveBit : UInt32 := 0x40000000
def hashMask : UInt32 := 0x3fffffff
abbrev Result := Option (LevelArena × UInt32)
abbrev Decision := Option (LevelArena × Bool)

structure Node where
  tag : UInt32
  x : UInt32
  y : UInt32
  info : UInt32

@[inline] def pair (x y : UInt32) : UInt64 := x.toUInt64 ||| (y.toUInt64 <<< 32)

-- Each edge strictly decreases the ID, including across the local boundary.
@[inline] def budget (v : LevelEnvView) (u : UInt32) : UInt64 :=
  if u < LOCAL_BIT then u.toUInt64 + 1
  else v.numLevels.toUInt64 + (u - LOCAL_BIT).toUInt64 + 2

def read (v : LevelEnvView) (a : LevelArena) (u : UInt32) : LevelArena × Node :=
  if u == 0 then (a, ⟨0, 0, 0, 2221⟩)
  else if u < LOCAL_BIT then
    let p := v.levelsOff + 16 * u.toUInt64
    (a, ⟨v.ro.readU32LE p, v.ro.readU32LE (p+4), v.ro.readU32LE (p+8), 0⟩)
  else
    let w := a.words
    let p := 2 * (u - LOCAL_BIT).toUInt64
    let lo := w.get p
    let hi := w.get (p+1)
    (⟨w⟩, ⟨lo.toUInt32, (lo >>> 32).toUInt32, hi.toUInt32, (hi >>> 32).toUInt32⟩)

def mix (h k : UInt64) : UInt64 :=
  let m := 0xc6a4a7935bd1e995
  let x := k * m
  (h ^^^ x ^^^ (x >>> 47) ^^^ m) * m

-- Local flags and a structural fingerprint. Equality always checks structure.
def nodeInfo (tag x y : UInt32) : UInt32 :=
  let p := if tag == LevelTag.param then paramBit
    else if tag == LevelTag.mvar then 0 else (x ||| y) &&& paramBit
  let nz := if tag == LevelTag.succ then positiveBit
    else if tag == LevelTag.max then (x ||| y) &&& positiveBit
    else if tag == LevelTag.imax then y &&& positiveBit else 0
  p ||| nz ||| ((mix tag.toUInt64 (pair x y)).toUInt32 &&& hashMask)

def envInfo (v : LevelEnvView) (u : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then 0 else if u == 0 then 2221 else
  let p := v.levelsOff + 16 * u.toUInt64
  let t := v.ro.readU32LE p
  let x := v.ro.readU32LE (p+4)
  if t >= LevelTag.param then nodeInfo t x 0 else
  let h := envInfo v x (fuel-1)
  if t == LevelTag.succ then nodeInfo t h 0 else
  let y := v.ro.readU32LE (p+8)
  nodeInfo t h (if x == y then h else envInfo v y (fuel-1))
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def info (v : LevelEnvView) (a : LevelArena) (u : UInt32) : LevelArena × UInt32 :=
  if u < LOCAL_BIT then (a, envInfo v u (budget v u)) else
  let (a, n) := read v a u
  (a, n.info)

def hasParam (v : LevelEnvView) (a : LevelArena) (u : UInt32) : LevelArena × Bool :=
  let (a, h) := info v a u
  (a, h &&& paramBit != 0)

def isNeverZero (v : LevelEnvView) (a : LevelArena) (u : UInt32) : LevelArena × Bool :=
  let (a, h) := info v a u
  (a, h &&& positiveBit != 0)

def pushNode (a : LevelArena) (tag x y h : UInt32) : Result :=
  let w := a.words
  let i := w.len / 2
  if i >= 0x7fffffff then w.freeThen none else
  match w.reserve 2 with
  | none => none
  | some w => some (⟨(w.push (pair tag x)).push (pair y h)⟩, LOCAL_BIT ||| i.toUInt32)

def mkZero : UInt32 := 0

def mkParam (a : LevelArena) (name : UInt32) : Result :=
  pushNode a LevelTag.param name 0 (nodeInfo LevelTag.param name 0)

def mkSucc (v : LevelEnvView) (a : LevelArena) (x : UInt32) : Result :=
  let (a, h) := info v a x
  pushNode a LevelTag.succ x 0 (nodeInfo LevelTag.succ h 0)

def mkBinary (v : LevelEnvView) (a : LevelArena) (t x y : UInt32) : Result :=
  let (a, h) := info v a x
  let (a, k) := info v a y
  pushNode a t x y (nodeInfo t h k)

def addOffset (v : LevelEnvView) (a : LevelArena) (x : UInt32) (k : UInt64) : Result :=
  if k = 0 then some (a, x) else
  match mkSucc v a x with
  | none => none
  | some (a, y) => addOffset v a y (k-1)
termination_by k.toNat
decreasing_by exact pred64_lt (by assumption)

def offsetLoop (v : LevelEnvView) (a : LevelArena) (x k : UInt32) (fuel : UInt64) :
    LevelArena × UInt32 × UInt32 :=
  if fuel = 0 then (a, x, k) else
  let (a, n) := read v a x
  if n.tag == LevelTag.succ then offsetLoop v a n.x (k+1) (fuel-1) else (a, x, k)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def getOffset (v : LevelEnvView) (a : LevelArena) (x : UInt32) :=
  offsetLoop v a x 0 (budget v x)

def eqLoop (v : LevelEnvView) (a : LevelArena) (x y : UInt32) (fuel : UInt64) :
    LevelArena × Bool :=
  if x == y then (a, true) else if fuel = 0 then (a, false) else
  let (a, l) := read v a x
  let (a, r) := read v a y
  if l.tag != r.tag || (x >= LOCAL_BIT && y >= LOCAL_BIT && l.info != r.info) then (a, false)
  else if l.tag >= LevelTag.param then (a, l.x == r.x)
  else if l.tag == LevelTag.succ || (l.x == l.y && r.x == r.y) then
    eqLoop v a l.x r.x (fuel-1)
  else
    let (a, b) := eqLoop v a l.x r.x (fuel-1)
    if !b then (a, false)
    else eqLoop v a l.y r.y (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def levelEqStruct (v : LevelEnvView) (a : LevelArena) (x y : UInt32) :=
  eqLoop v a x y (budget v x)

def maxContains (v : LevelEnvView) (a : LevelArena) (x y : UInt32) : LevelArena × Bool :=
  let (a, n) := read v a x
  if n.tag != LevelTag.max then (a, false) else
  let (a, b) := levelEqStruct v a n.x y
  if b then (a, true) else levelEqStruct v a n.y y

def mkMax (v : LevelEnvView) (a : LevelArena) (x y : UInt32) : Result :=
  if x == 0 then some (a, y) else if y == 0 || x == y then some (a, x) else
  let (a, b) := maxContains v a x y
  if b then some (a, x) else
  let (a, b) := maxContains v a y x
  if b then some (a, y) else
  let (a, u, i) := getOffset v a x
  let (a, w, j) := getOffset v a y
  let (a, eq) := levelEqStruct v a u w
  if eq then some (a, if i >= j then x else y)
  else mkBinary v a LevelTag.max x y

def mkIMax (v : LevelEnvView) (a : LevelArena) (x y : UInt32) : Result :=
  if y == 0 || x == 0 || x == y then some (a, y) else
  let (a, nz) := isNeverZero v a y
  if nz then mkMax v a x y else
  let (a, l) := read v a x
  if l.tag == LevelTag.succ && l.x == 0 then some (a, y) else
  let (a, eq) := levelEqStruct v a x y
  if eq then some (a, x) else mkBinary v a LevelTag.imax x y

-- Both KEXP and the sealed environment put the name records immediately
-- before levels. The sealed header stores absolute byte and auxiliary bases.
def byteBase (r : RoBytes) : UInt64 :=
  if r.readU32LE 0 == Kexp.magic then 64 else r.readU64LE 72

def auxBase (r : RoBytes) : UInt64 :=
  if r.readU32LE 0 == Kexp.magic then 64 + (((r.readU32LE 32).toUInt64 + 7) &&& 0xfffffffffffffff8)
  else r.readU64LE 80

def namesBase (r : RoBytes) : UInt64 :=
  if r.readU32LE 0 == Kexp.magic then auxBase r + (((r.readU32LE 36).toUInt64 + 1) / 2) * 8
  else r.readU64LE 88

-- Parameter lists start at an absolute byte offset. Return the first match.
def findParam (r : RoBytes) (off i len : UInt64) (name : UInt32) : UInt64 :=
  if len = 0 then i else if r.readU32LE off == name then i else
  findParam r (off+4) (i+1) (len-1) name
termination_by len.toNat
decreasing_by exact pred64_lt (by assumption)

def checkLoop (v : LevelEnvView) (a : LevelArena) (u : UInt32) (r : RoBytes)
    (off len fuel : UInt64) : LevelArena × Bool :=
  if fuel = 0 then (a, false) else
  let (a, n) := read v a u
  if n.tag == LevelTag.param then (a, decide (findParam r off 0 len n.x < len))
  else if n.tag == LevelTag.mvar then (a, false)
  else if u == 0 || (u >= LOCAL_BIT && n.info &&& paramBit == 0) then (a, true)
  else
    let (a, b) := checkLoop v a n.x r off len (fuel-1)
    if !b then (a, false) else if n.tag == LevelTag.succ || n.x == n.y then (a, true)
    else checkLoop v a n.y r off len (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def checkLevelParams (v : LevelEnvView) (a : LevelArena) (u : UInt32)
    (r : RoBytes) (off : UInt64) (len : UInt32) : LevelArena × Bool :=
  if off > r.len || len.toUInt64 * 4 > r.len - off then (a, false)
  else checkLoop v a u r off len.toUInt64 (budget v u)

structure Subst where
  params : UInt64
  args : UInt64
  len : UInt64
  localArgs : Bool

abbrev InstResult := Option (LevelArena × LinU32Vec × UInt32)

def withArgs (args : LinU32Vec) (res : Result) : InstResult :=
  match res with
  | none => args.freeThen none
  | some (a, u) => some (a, args, u)

def instLoop (v : LevelEnvView) (a : LevelArena) (args : LinU32Vec)
    (s : Subst) (u : UInt32) (fuel : UInt64) : InstResult :=
  if fuel = 0 then a.words.freeThen (args.freeThen none) else
  let (a, n) := read v a u
  if u == 0 || n.tag == LevelTag.mvar || (u >= LOCAL_BIT && n.info &&& paramBit == 0) then
    some (a, args, u)
  else if n.tag == LevelTag.param then
    let i := findParam v.ro s.params 0 s.len n.x
    if i == s.len then some (a, args, u) else
    let z := if s.localArgs then args.get (s.args+i) else v.ro.readU32LE (s.args + 4*i)
    some (a, args, z)
  else match instLoop v a args s n.x (fuel-1) with
  | none => none
  | some (a, args, x) =>
    if n.tag == LevelTag.succ then
      if x == n.x then some (a, args, u) else withArgs args (mkSucc v a x)
    else if n.x == n.y then some (a, args, if x == n.x then u else x)
    else match instLoop v a args s n.y (fuel-1) with
    | none => none
    | some (a, args, y) =>
      if x == n.x && y == n.y then some (a, args, u)
      else if n.tag == LevelTag.max then withArgs args (mkMax v a x y)
      else withArgs args (mkIMax v a x y)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

/-- Both offsets count auxiliary words. Bit 31 on the argument offset selects
the worker vector. Substitutions are simultaneous and preserve unchanged IDs. -/
def instantiateLevel (v : LevelEnvView) (a : LevelArena) (args : LinU32Vec)
    (u psOff psLen argsOff argsLen : UInt32) : InstResult :=
  let base := auxBase v.ro
  let ps := base + 4 * psOff.toUInt64
  let len := psLen.toUInt64
  let loc := decide (argsOff >= LOCAL_BIT)
  let pos := if loc then (argsOff - LOCAL_BIT).toUInt64 else base + 4 * argsOff.toUInt64
  if psLen != argsLen || ps + 4*len > v.ro.len ||
      (if loc then pos + len > args.len else pos + 4*len > v.ro.len) then
    a.words.freeThen (args.freeThen none)
  else if len == 0 then some (a, args, u)
  else instLoop v a args ⟨ps, pos, len, loc⟩ u (budget v u)

/-! Sublevel comparison, as in Lean.Level.Canonical. Stream the lower
level's obligations instead of materializing two maps of condition sets.
The scratch suffix of the slab records the parameters assumed positive.

For a constant k under guard E it suffices by monotonicity to evaluate the
upper term at the least assignment satisfying E. For x+k we also need an
active occurrence of x with offset ≥ k under E ∪ {x}. Test this by setting
x to 2^32, strictly greater than every possible path length. This separates
the unbounded x summands from all constants. Other assignments can only
enable more summands. Thus each obligation can use its own dominator. -/

def contains (w : LinU64Vec) (start count name : UInt64) : LinU64Vec × Bool :=
  if count = 0 then (w, false) else
  if w.get (start + count - 1) == name then (w, true)
  else contains w start (count-1) name
termination_by count.toNat
decreasing_by exact pred64_lt (by assumption)

def large : UInt64 := 0x100000000

-- Rebuild the result after projecting the owner. Reusing the input pair
-- here would move its linear field twice in extracted code.
@[noinline] def evaluated (a : LevelArena) (x : UInt64) := (a, x)

def evalAt (v : LevelEnvView) (a : LevelArena) (u : UInt32) (start focus fuel : UInt64) :
    LevelArena × UInt64 :=
  if fuel = 0 then (a, 0) else
  let (a, n) := read v a u
  if u == 0 then (a, 0)
  else if n.tag >= LevelTag.param then
    if n.x.toUInt64 == focus then (a, large) else
    let w := a.words
    let count := w.len - start
    let (w, b) := contains w start count n.x.toUInt64
    (⟨w⟩, if b then 1 else 0)
  else if n.tag == LevelTag.succ then
    let (a, x) := evalAt v a n.x start focus (fuel-1)
    (a, x+1)
  else
    let (a, y) := evalAt v a n.y start focus (fuel-1)
    if n.x == n.y || (n.tag == LevelTag.imax && y == 0) then evaluated a y
    else
      let (a, x) := evalAt v a n.x start focus (fuel-1)
      evaluated a (if x > y then x else y)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[noinline] def answer (a : LevelArena) (b : Bool) : Decision := some (a, b)

def checkVariable (v : LevelEnvView) (a : LevelArena) (upper name : UInt32)
    (start k : UInt64) : Decision :=
  let (a, value) := evalAt v a upper start name.toUInt64 (budget v upper)
  answer a (decide (value >= large + k))

-- When guard is nonzero, check the same obligation conditional on guard > 0.
-- A max guard is disjunctive and an imax guard depends only on its right arm.
def geqLoop (v : LevelEnvView) (a : LevelArena) (upper lower guard : UInt32)
    (k start fuel : UInt64) : Decision :=
  if fuel = 0 then a.words.freeThen none else
  if guard != 0 then
    let (a, g) := read v a guard
    if g.tag == LevelTag.succ then geqLoop v a upper lower 0 k start (fuel-1)
    else if g.tag >= LevelTag.param then
      let w := a.words
      let pos := w.len
      match w.reserve 1 with
      | none => none
      | some w =>
        match geqLoop v ⟨w.push g.x.toUInt64⟩ upper lower 0 k start (fuel-1) with
        | none => none
        | some (a, ok) => some (⟨a.words.truncate pos⟩, ok)
    else if g.tag == LevelTag.imax || g.x == 0 || g.x == g.y then
      if g.y == 0 then answer a true else geqLoop v a upper lower g.y k start (fuel-1)
    else match geqLoop v a upper lower g.x k start (fuel-1) with
    | none => none
    | some (a, ok) =>
      if !ok || g.y == 0 then answer a ok else geqLoop v a upper lower g.y k start (fuel-1)
  else if k == 0 && (lower == 0 || lower == upper) then answer a true
  else
    let (a, n) := read v a lower
    if lower == 0 || n.tag >= LevelTag.param then
      if k == 0 then checkVariable v a upper n.x start k else
      let (a, c) := evalAt v a upper start large (budget v upper)
      if c < k then answer a false
      else if lower == 0 then answer a true
      else checkVariable v a upper n.x start k
    else if n.tag == LevelTag.succ then geqLoop v a upper n.x 0 (k+1) start (fuel-1)
    else match geqLoop v a upper n.y 0 k start (fuel-1) with
    | none => none
    | some (a, ok) =>
      if !ok || n.x == n.y || (n.tag == LevelTag.imax && n.y == 0) then answer a ok
      else geqLoop v a upper n.x (if n.tag == LevelTag.imax then n.y else 0) k start (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def isGeqCore (v : LevelEnvView) (a : LevelArena) (x y : UInt32) : Decision :=
  let w := a.words
  let start := w.len
  -- Each of at most d-1 edges may also inspect a guard of length ≤ d-1.
  -- This bound still fits when both tables are full and d = 2^32.
  let d := budget v y
  geqLoop v ⟨w⟩ x y 0 0 start (1 + d * (d-1))

def isGeq (v : LevelEnvView) (a : LevelArena) (x y : UInt32) : Decision :=
  if y == 0 || x == y then answer a true else isGeqCore v a x y

def isLeq (v : LevelEnvView) (a : LevelArena) (x y : UInt32) := isGeq v a y x

def isEquiv (v : LevelEnvView) (a : LevelArena) (x y : UInt32) : Decision :=
  let (a, eq) := levelEqStruct v a x y
  if eq then answer a true else
  match isGeq v a x y with
  | none => none
  | some (a, b) => if b then isGeq v a y x else answer a false

/-! Lean uses Name.lt for the order of summands, independent of both hash
and insertion order. Numeric components have two possible wire encodings. -/
def cmpWord (x y : UInt64) : Ordering :=
  if x < y then .lt else if x == y then .eq else .gt

def cmpBytes (r : RoBytes) (p q len : UInt64) (rev : Bool) : Ordering :=
  if len = 0 then .eq else
  let i := if rev then len-1 else 0
  let x := r.getByte (p+i)
  let y := r.getByte (q+i)
  let step := if rev then 0 else 1
  if x == y then cmpBytes r (p+step) (q+step) (len-1) rev
  else if x < y then .lt else .gt
termination_by len.toNat
decreasing_by exact pred64_lt (by assumption)

def cmpName (r : RoBytes) (base : UInt64) (x y : UInt32) (fuel : UInt64) : Ordering :=
  if x == y then .eq else
  if fuel = 0 then .eq else if x == 0 || y == 0 then cmpWord x.toUInt64 y.toUInt64 else
  let p := base + 16 * x.toUInt64
  let q := base + 16 * y.toUInt64
  let t := r.readU32LE p
  let s := r.readU32LE q
  if t == 0 || s == 0 then cmpWord x.toUInt64 y.toUInt64
  else if t == NameTag.str && s != NameTag.str then .gt
  else if t != NameTag.str && s == NameTag.str then .lt
  else match cmpName r base (r.readU32LE (p+4)) (r.readU32LE (q+4)) (fuel-1) with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
    if t != s then cmpWord t.toUInt64 s.toUInt64
    else if t == NameTag.num then cmpWord (r.readU64LE (p+8)) (r.readU64LE (q+8))
    else
      let i := byteBase r + (r.readU32LE (p+8)).toUInt64
      let j := byteBase r + (r.readU32LE (q+8)).toUInt64
      let m := (r.readU32LE (p+12)).toUInt64
      let n := (r.readU32LE (q+12)).toUInt64
      if t == NameTag.numBig && m != n then cmpWord m n else
      match cmpBytes r i j (if m < n then m else n) (t == NameTag.numBig) with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmpWord m n
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def rank (tag : UInt32) : UInt64 :=
  if tag == 0 then 0 else if tag >= LevelTag.param then tag.toUInt64 - 3 else tag.toUInt64 + 2

@[noinline] def ordered (a : LevelArena) (c : Ordering) := (a, c)

def normCmp (v : LevelEnvView) (a : LevelArena) (x y : UInt32) (fuel : UInt64) :
    LevelArena × Ordering :=
  if fuel = 0 then ordered a .eq else if x == y then ordered a .eq else
  let (a, u, i) := getOffset v a x
  let (a, w, j) := getOffset v a y
  let k := cmpWord i.toUInt64 j.toUInt64
  if u == w then ordered a k else
  let (a, l) := read v a u
  let (a, r) := read v a w
  if l.tag != r.tag then (a, cmpWord (rank l.tag) (rank r.tag))
  else if l.tag >= LevelTag.param then
    if l.x == r.x then ordered a k
    else (a, cmpName v.ro (namesBase v.ro) l.x r.x (l.x.toUInt64+1))
  else
    let (a, c) := normCmp v a l.x r.x (fuel-1)
    match c with
    | .lt => ordered a .lt
    | .gt => ordered a .gt
    | .eq =>
      let (a, d) := normCmp v a l.y r.y (fuel-1)
      match d with
      | .lt => ordered a .lt
      | .gt => ordered a .gt
      | .eq => ordered a k
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- A normalized max is a left spine with its greatest summand on the right.
-- Peel from that end to combine like bases and discard subsumed constants.
def lastArg (v : LevelEnvView) (a : LevelArena) (u : UInt32) :
    LevelArena × UInt32 × UInt32 :=
  let (a, n) := read v a u
  if n.tag == LevelTag.max then (a, n.x, n.y) else (a, 0, u)

def mergeMax (v : LevelEnvView) (a : LevelArena) (x y extra bound : UInt32)
    (fuel : UInt64) : Result :=
  if fuel = 0 then a.words.freeThen none else
  let (a, xs, l) := lastArg v a x
  let (a, ys, r) := lastArg v a y
  let (a, u, i) := getOffset v a l
  let (a, w, j) := getOffset v a r
  let (a, c) := normCmp v a u w (budget v u)
  let takeL := match c with | .lt => false | _ => true
  let takeR := match c with | .gt => false | _ => true
  let left := if takeL then xs else x
  let right := if takeR then ys else y
  let arg := if takeL && (!takeR || i >= j) then l else r
  let k := if takeL && (!takeR || i >= j) then i else j
  if u == 0 && w == 0 && k > 0 && k <= bound then some (a, 0)
  else if left == 0 && right == 0 then addOffset v a arg extra.toUInt64
  else match mergeMax v a left right extra (if bound >= k then bound else k) (fuel-1) with
  | none => none
  | some (a, rest) =>
    if rest == 0 then addOffset v a arg extra.toUInt64 else
    match addOffset v a arg extra.toUInt64 with
    | none => none
    | some (a, z) =>
      mkBinary v a LevelTag.max rest z
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def normalizeBinary (v : LevelEnvView) (a : LevelArena) (tag l r k : UInt32) : Result :=
  let steps := budget v l + budget v r
  if tag == LevelTag.max then mergeMax v a l r k 0 steps
  else
    let (a, nz) := isNeverZero v a r
    if nz then
      match mergeMax v a l r 0 0 steps with
      | none => none
      | some (a, z) => addOffset v a z k.toUInt64
    else match mkIMax v a l r with
    | none => none
    | some (a, z) => addOffset v a z k.toUInt64

def normalizeLoop (v : LevelEnvView) (a : LevelArena) (x : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then a.words.freeThen none else
  let (a, base, k) := getOffset v a x
  let (a, n) := read v a base
  if n.tag != LevelTag.max && n.tag != LevelTag.imax then some (a, x)
  else match normalizeLoop v a n.x (fuel-1) with
  | none => none
  | some (a, l) =>
    if n.x == n.y then normalizeBinary v a n.tag l l k else
    match normalizeLoop v a n.y (fuel-1) with
    | none => none
    | some (a, r) =>
      normalizeBinary v a n.tag l r k
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def normalize (v : LevelEnvView) (a : LevelArena) (x : UInt32) : Result :=
  normalizeLoop v a x (budget v x)

-- The expression worker consumes the full Lean hash plus universe flags.
-- KEXP stores names as parent chains and strings as unpadded UTF-8 bytes.
def mul : UInt64 := 0xc6a4a7935bd1e995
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

def hashName (r : RoBytes) (base : UInt64) (id : UInt32) (fuel : UInt64) : UInt64 :=
  if fuel = 0 then 1723 else if id == 0 then 1723 else
  let p := base + 16 * id.toUInt64
  let t := r.readU32LE p
  let k := if t == NameTag.str then
      hashBytes r (byteBase r + (r.readU32LE (p+8)).toUInt64) (r.readU32LE (p+12)).toUInt64
    else if t == NameTag.num then r.readU64LE (p+8)
    else if t == NameTag.numBig then 17 else id.toUInt64
  mix (hashName r base (r.readU32LE (p+4)) (fuel-1)) k
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def binarySummary (tag : UInt32) (l r : UInt64) : UInt64 :=
  let h := mix (if tag == LevelTag.max then 2251 else 2267)
    (mix (l &&& 0xffffffff) (r &&& 0xffffffff))
  (h &&& 0xffffffff) ||| ((l ||| r) &&& 0xc0000000000)

def summaryLoop (v : LevelEnvView) (a : LevelArena) (x : UInt32) (fuel : UInt64) :
    LevelArena × UInt64 :=
  if fuel = 0 then (a, 0) else if x == 0 then (a, 2221) else
  let (a, n) := read v a x
  if n.tag >= LevelTag.param then
    let h := hashName v.ro (namesBase v.ro) n.x n.x.toUInt64
    if n.tag == LevelTag.param then (a, (mix 2239 h &&& (0xffffffff : UInt64)) ||| ((1 : UInt64) <<< 43))
    else (a, (mix 2237 h &&& (0xffffffff : UInt64)) ||| ((1 : UInt64) <<< 42))
  else
    let (a, l) := summaryLoop v a n.x (fuel-1)
    if n.tag == LevelTag.succ then
      (a, (mix 2243 (l &&& 0xffffffff) &&& 0xffffffff) ||| (l &&& 0xc0000000000))
    else if n.x == n.y then (a, binarySummary n.tag l l)
    else
      let (a, r) := summaryLoop v a n.y (fuel-1)
      (a, binarySummary n.tag l r)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def levelSummary (v : LevelEnvView) (a : LevelArena) (x : UInt32) :=
  summaryLoop v a x (budget v x)

def levelHash (v : LevelEnvView) (a : LevelArena) (x : UInt32) : LevelArena × UInt32 :=
  let (a, s) := levelSummary v a x
  (a, s.toUInt32)

end Level
end LambekKernel
