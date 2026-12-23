import LambekKernel.Env
import LambekKernel.BigNat
import LambekKernel.Level

/-! Per-worker storage. IDs, local slices and cache contents expire together at reset.
All buffer owners are threaded through calls, including searches. -/

namespace LambekKernel
open LambekStd

abbrev ExprId := UInt32

@[inline] def packWords (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

@[inline] def highWord (x : UInt64) : UInt32 := (x >>> 32).toUInt32

abbrev ExprView := EnvView

namespace ExprHeader

def fvarBit : UInt64 := (1 : UInt64) <<< 40
def exprMVarBit : UInt64 := (1 : UInt64) <<< 41
def univMVarBit : UInt64 := (1 : UInt64) <<< 42
def univParamBit : UInt64 := (1 : UInt64) <<< 43
def rangeMax : UInt64 := 0xfffff

@[inline] def hasFVar (h : UInt64) : Bool := h &&& fvarBit != 0
@[inline] def hasExprMVar (h : UInt64) : Bool := h &&& exprMVarBit != 0
@[inline] def hasUnivMVar (h : UInt64) : Bool := h &&& univMVarBit != 0
@[inline] def hasMVar (h : UInt64) : Bool := h &&& (exprMVarBit ||| univMVarBit) != 0
@[inline] def hasUnivParam (h : UInt64) : Bool := h &&& univParamBit != 0
@[inline] def looseBVarRange (h : UInt64) : UInt64 := h >>> 44
@[inline] def depth (h : UInt64) : UInt64 := (h >>> 32) &&& 255

def pack (hash : UInt32) (flags range approxDepth : UInt64) : UInt64 :=
  let r := if range > rangeMax then rangeMax else range
  let d := if approxDepth > 255 then 255 else approxDepth
  hash.toUInt64 ||| (d <<< 32) ||| (flags &&& ((15 : UInt64) <<< 40)) ||| (r <<< 44)

/-- Lean's UInt32 hash mixer, expressed in the fixed-width primitive fragment. -/
def mixHash32 (h k : UInt32) : UInt32 :=
  let k := k * 0xcc9e2d51
  let x := h ^^^ ((k ^^^ (k >>> 15)) * 0x1b873593)
  ((x <<< 13) ||| (x >>> 19)) * 5 + 0xe6546b64

end ExprHeader

namespace Arena

def cacheN : UInt64 := 65536
def walkN : UInt64 := 16384
def consN : UInt64 := 65536
def walkBase : UInt64 := 16 * cacheN
def consBase : UInt64 := walkBase + 2 * walkN
def slabSize : UInt64 := consBase + consN

-- Capacities count vector elements. Thread the replacement size through
-- freeThen so the old mapping is released before requesting the new one.
def shrinkU64 (v : LinU64Vec) (maxCap defaultCap : UInt64) : Option LinU64Vec :=
  if v.cap <= maxCap then some v.clear else LinU64Vec.alloc (v.freeThen defaultCap)

def shrinkU32 (v : LinU32Vec) (maxCap defaultCap : UInt64) : Option LinU32Vec :=
  if v.cap <= maxCap then some v.clear else LinU32Vec.alloc (v.freeThen defaultCap)

-- Keep the kernel from unfolding bounded recursion at a concrete fuel
-- during conversion. Both bounds are ordinary constants in executable code.
opaque probeFuel : UInt64 := 7
opaque walkSteps : UInt64 := 0xffffffffffffffff

-- Each probe returns the absolute word index of the key. An expired
-- slot ends the chain. On saturation, replace the eighth candidate.
def mapProbe (slab : LinU64Buf) (base key slot fuel : UInt64) : LinU64Buf × UInt64 :=
  let i := base + 2 * slot
  if fuel = 0 then (slab, i) else
  let k := slab.get i
  if k == key || highWord k != highWord key then (slab, i)
  else mapProbe slab base key ((slot + 1) &&& (cacheN - 1)) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def mapSlot (slab : LinU64Buf) (table key : UInt64) : LinU64Buf × UInt64 :=
  let home := (ExprHeader.mixHash32 0 key.toUInt32).toUInt64 &&& (cacheN - 1)
  mapProbe slab (2 * cacheN * table) key home probeFuel

-- Both pair sets and the walk table have full-width keys. The second
-- word holds the generation alone for pairs, above the result for walks.
def pairProbe (slab : LinU64Buf) (base mask key : UInt64) (gen : UInt32)
    (slot fuel : UInt64) : LinU64Buf × UInt64 :=
  let i := base + 2 * slot
  if fuel = 0 then (slab, i) else
  let tag := slab.get (i + 1)
  let g := if base == walkBase then highWord tag else tag.toUInt32
  if g != gen || slab.get i == key then (slab, i)
  else pairProbe slab base mask key gen ((slot + 1) &&& mask) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def pairSlot (slab : LinU64Buf) (success : Bool) (x y gen : UInt32) : LinU64Buf × UInt64 :=
  let base := (if success then 12 else 14) * cacheN
  let hash := ExprHeader.mixHash32 (ExprHeader.mixHash32 0 x) y
  pairProbe slab base (cacheN - 1) (packWords y x) gen (hash.toUInt64 &&& (cacheN - 1)) probeFuel

def walkSlot (slab : LinU64Buf) (key : UInt64) (gen : UInt32) : LinU64Buf × UInt64 :=
  let hash := ExprHeader.mixHash32 (ExprHeader.mixHash32 0 key.toUInt32) (highWord key)
  pairProbe slab walkBase (walkN - 1) key gen (hash.toUInt64 &&& (walkN - 1)) probeFuel

end Arena
open Arena

/-- The work vector holds the local context below the walk mark. Expression
walks neither extend nor search that context. Persistent auxiliary slices,
including levels allocated during substitution, live in a separate vector. -/
inductive ArenaStorage where
  | exhausted
  | live (exprWords : LinU64Vec) (auxU32 work : LinU32Vec) (slab : LinU64Buf)

structure LocalArena where
  storage : ArenaStorage
  fvarWalk : UInt64
  consCache : UInt64

structure LocalEntry where
  fvarId : UInt32
  binderInfo : UInt32
  typeExprId : UInt32
  valExprId : UInt32

namespace LocalArena

@[always_inline] def nextFVar (a : LocalArena) := a.fvarWalk.toUInt32
@[always_inline] def walkGen (a : LocalArena) := highWord a.fvarWalk
@[always_inline] def consGen (a : LocalArena) := a.consCache.toUInt32
@[always_inline] def cacheGen (a : LocalArena) := highWord a.consCache

-- Keep repacking explicit after borrowing a live storage field in LCNF.
@[noinline] def rejoin (w : LinU64Vec) (u work : LinU32Vec) (slab : LinU64Buf) : ArenaStorage :=
  .live w u work slab

-- Live generations start at one and skip zero on wrap. Testing this
-- scalar keeps the linear storage intact until its next operation.
def exhausted : LocalArena := ⟨.exhausted, 0, 0⟩

@[always_inline] def isExhausted (a : LocalArena) : Bool :=
  a.consGen == 0

def freeThen {α : Type} (a : LocalArena) (x : α) : α :=
  match a.storage with
  | .exhausted => x
  | .live w u l slab => w.freeThen (u.freeThen (l.freeThen (slab.freeThen x)))

def free (a : LocalArena) : Unit := a.freeThen ()

/-- Initial capacities count expression nodes, auxiliary words and context entries. -/
def alloc (nodes aux entries : UInt64) : Option LocalArena :=
  if nodes > 0x7fffffff || aux > 0x80000000 || entries > 0xfffffffe then none else
  match LinU64Vec.allocTag 1 (nodes * 4) with
  | none => none
  | some w =>
    match LinU32Vec.allocTag 2 aux with
    | none => w.freeThen none
    | some u =>
      match LinU32Vec.allocTag 3 (entries * 4) with
      | none => w.freeThen (u.freeThen none)
      | some l =>
        match LinU64Buf.allocTag 4 slabSize with
        | none => w.freeThen (u.freeThen (l.freeThen none))
        | some slab => some ⟨.live w u l slab, packWords 1 1, packWords 1 1⟩

-- Generation zero always denotes an empty slot. Clearing the other
-- tables on wrap merely evicts their entries.
def advance (slab : LinU64Buf) (gen : UInt32) : LinU64Buf × UInt32 :=
  if gen + 1 == 0 then (slab.fill 0, 1) else (slab, gen + 1)

def reset (a : LocalArena) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    -- Reuse up to 16 MiB of expressions and 4 MiB of auxiliary words.
    -- Larger outliers return to the small worker defaults.
    match shrinkU64 w 2097152 (4 * 65536) with
    | none => u.freeThen (l.freeThen (slab.freeThen exhausted))
    | some w =>
      match shrinkU32 u 1048576 131072 with
      | none => w.freeThen (l.freeThen (slab.freeThen exhausted))
      | some u =>
        match shrinkU32 l 16384 (4 * 2048) with
        | none => w.freeThen (u.freeThen (slab.freeThen exhausted))
        | some l =>
          let (slab, g) := advance slab a.walkGen
          let (slab, cg) := advance slab a.consGen
          let (slab, mg) := advance slab a.cacheGen
          ⟨.live w u l slab, packWords 1 g, packWords cg mg⟩

def clearMemo (a : LocalArena) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    let (slab, g) := advance slab a.cacheGen
    {a with storage := rejoin w u l slab, consCache := packWords a.consGen g}

def nextWalkGen (a : LocalArena) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    let (slab, g) := advance slab a.walkGen
    {a with storage := rejoin w u l slab, fvarWalk := packWords a.nextFVar g}

def mapLookup (a : LocalArena) (table : UInt64) (key : UInt32) : LocalArena × UInt64 :=
  match a.storage with
  | .exhausted => (exhausted, NONE_ID.toUInt64)
  | .live w u l slab =>
    let k := packWords key a.cacheGen
    let (slab, i) := mapSlot slab table k
    let r := if slab.get i == k then slab.get (i+1) else NONE_ID.toUInt64
    ({a with storage := rejoin w u l slab}, r)

def mapInsert (a : LocalArena) (table : UInt64) (key : UInt32) (val : UInt64) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    let k := packWords key a.cacheGen
    let (slab, i) := mapSlot slab table k
    {a with storage := .live w u l ((slab.set i k).set (i+1) val)}

def pairLookup (a : LocalArena) (success : Bool) (x y : UInt32) : LocalArena × Bool :=
  match a.storage with
  | .exhausted => (exhausted, false)
  | .live w u l slab =>
    let (slab, i) := pairSlot slab success x y a.cacheGen
    let ok := slab.get (i+1) == a.cacheGen.toUInt64 && slab.get i == packWords y x
    ({a with storage := rejoin w u l slab}, ok)

def pairInsert (a : LocalArena) (success : Bool) (x y : UInt32) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    let (slab, i) := pairSlot slab success x y a.cacheGen
    let slab := (slab.set i (packWords y x)).set (i+1) a.cacheGen.toUInt64
    {a with storage := .live w u l slab}

def walkLookup (a : LocalArena) (key : UInt64) : LocalArena × UInt32 :=
  match a.storage with
  | .exhausted => (exhausted, NONE_ID)
  | .live w u l slab =>
    let (slab, i) := walkSlot slab key a.walkGen
    let tag := slab.get (i+1)
    let r := if highWord tag == a.walkGen && slab.get i == key then tag.toUInt32 else NONE_ID
    ({a with storage := rejoin w u l slab}, r)

def walkInsert (a : LocalArena) (key : UInt64) (val : UInt32) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    let (slab, i) := walkSlot slab key a.walkGen
    let slab := (slab.set i key).set (i+1) (packWords val a.walkGen)
    {a with storage := .live w u l slab}

@[always_inline] def saveLen (a : LocalArena) : UInt64 :=
  match a.storage with
  | .exhausted => 0
  | .live _ _ l .. => l.len

def mark (a : LocalArena) : LocalArena × UInt64 :=
  match a.storage with
  | .exhausted => (exhausted, 0)
  | .live w u l slab =>
    let len := l.len
    ({a with storage := rejoin w u l slab}, len)

/-- Only restore a mark from saveLen. Never recycle a name while cached
expressions from this declaration can still refer to it. -/
def restoreLen (a : LocalArena) (mark : UInt64) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    {a with storage := .live w u (l.truncate (mark &&& 0xfffffffffffffffc)) slab}

@[noinline] def ensureWords (w : LinU64Vec) (n : UInt64) : Option LinU64Vec :=
  if w.spare < n then w.reserve n else some w

@[noinline] def ensureAux (u : LinU32Vec) (n : UInt64) : Option LinU32Vec :=
  if u.len >= LOCAL_BIT.toUInt64 || u.len + n > LOCAL_BIT.toUInt64 then u.freeThen none
  else if u.spare < n then u.reserve n else some u

/-- All entries occupy four words. Walks save and restore the context
boundary, so their continuations may also use this stack recursively. -/
def pushFrame (a : LocalArena) (e offset x y : UInt32) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    match l.reserve 4 with
    | none => w.freeThen (u.freeThen (slab.freeThen exhausted))
    | some l =>
      let l := (((l.push e).push offset).push x).push y
      {a with storage := rejoin w u l slab}

structure Frame where
  e : UInt32
  offset : UInt32
  x : UInt32
  y : UInt32

def popFrame (a : LocalArena) : LocalArena × Frame :=
  match a.storage with
  | .exhausted => (exhausted, ⟨NONE_ID,0,0,0⟩)
  | .live w u l slab =>
    let i := l.len - 4
    let f : Frame := ⟨l.get i, l.get (i+1), l.get (i+2), l.get (i+3)⟩
    ({a with storage := rejoin w u (l.truncate i) slab}, f)

def pushEntry (a : LocalArena) (ty val bi : UInt32) : LocalArena × UInt32 :=
  let id := a.nextFVar
  if id == NONE_ID then (a, NONE_ID) else
  let a := a.pushFrame id bi ty val
  if a.isExhausted then (a, NONE_ID) else
  ({a with fvarWalk := packWords (id + 1) a.walkGen}, id)

def zerosU32 (v : LinU32Vec) (n : UInt64) : LinU32Vec :=
  if _h : n = 0 then v else zerosU32 (v.push 0) (n - 1)
termination_by n.toNat
decreasing_by exact BigNat.pred64_lt (by assumption)

def reserveAux (a : LocalArena) (len : UInt32) : LocalArena × UInt32 :=
  match a.storage with
  | .exhausted => (exhausted, NONE_ID)
  | .live w u l slab =>
    let start := u.len
    match ensureAux u len.toUInt64 with
    | none => w.freeThen (l.freeThen (slab.freeThen (exhausted, NONE_ID)))
    | some u =>
      let u := zerosU32 u len.toUInt64
      ({a with storage := rejoin w u l slab}, start.toUInt32)

/-- Release a scratch slice only while it is still the suffix. Nested
reductions may have appended persistent level arguments used by constants. -/
def releaseAux (a : LocalArena) (off len : UInt32) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    let u := if u.len == off.toUInt64 + len.toUInt64 then u.truncate off.toUInt64 else u
    {a with storage := .live w u l slab}

def putAux (a : LocalArena) (i x : UInt32) : LocalArena :=
  match a.storage with
  | .exhausted => exhausted
  | .live w u l slab =>
    {a with storage := .live w (u.set i.toUInt64 x) l slab}

def getAux (a : LocalArena) (i : UInt32) : LocalArena × UInt32 :=
  match a.storage with
  | .exhausted => (exhausted, NONE_ID)
  | .live w u l slab =>
    let x := u.get i.toUInt64
    ({a with storage := rejoin w u l slab}, x)

def auxLen (a : LocalArena) : LocalArena × UInt64 :=
  match a.storage with
  | .exhausted => (exhausted, 0)
  | .live w u l slab =>
    let len := u.len
    ({a with storage := rejoin w u l slab}, len)

-- Level.instantiateLevel consumes both the level and auxiliary slabs on failure.
def instantiateLevel (a : LocalArena) (view : LevelEnvView) (levels : LevelArena)
    (id params count args : UInt32) : Option (LocalArena × LevelArena × UInt32) :=
  match a.storage with
  | .exhausted => levels.words.freeThen none
  | .live w u l slab =>
    match Level.instantiateLevel view levels u id params count args count with
    | none => w.freeThen (l.freeThen (slab.freeThen none))
    | some (levels, u, r) => some ({a with storage := rejoin w u l slab}, levels, r)

def pushLocal (a : LocalArena) (ty bi : UInt32) : LocalArena × UInt32 :=
  a.pushEntry ty NONE_ID bi

def pushLet (a : LocalArena) (ty val : UInt32) : LocalArena × UInt32 :=
  a.pushEntry ty val Kexp.BinderTag.explicit

def search (l : LinU32Vec) (id : UInt32) (fuel : UInt64) : LinU32Vec × Option LocalEntry :=
  if fuel = 0 then (l, none) else
  let i := (fuel - 1) * 4
  if l.get i == id then
    (l, some ⟨id, l.get (i+1), l.get (i+2), l.get (i+3)⟩)
  else search l id (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def findLocal (a : LocalArena) (id : UInt32) : LocalArena × Option LocalEntry :=
  match a.storage with
  | .exhausted => (exhausted, none)
  | .live w u l slab =>
    let (l, entry) := search l id (l.len >>> 2)
    ({a with storage := rejoin w u l slab}, entry)

end LocalArena
end LambekKernel
