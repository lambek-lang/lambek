import LambekKernel.Env
import LambekKernel.BigNat
import LambekKernel.Level
import LambekKernel.Arena
import LambekKernel.ExprOps

/-! Declaration-local type checking over a sealed environment. Expression IDs,
local levels, limb slices and all cache entries share one generation. -/
namespace LambekKernel
open LambekStd Kexp

/-- Some arithmetic and universe operations consume their inputs on allocation
failure. Keep that path distinct from a type error, which retains the worker. -/
inductive TcStorage where
  | exhausted
  | live (arena : LocalArena) (levels : LevelArena) (nats : NatArena)

structure TcState where
  storage : TcStorage
  declParams : UInt64
  lenFlags : UInt64
  magicMask : UInt64

namespace TcState

-- Inline scalar projections so reading a field never moves the linear storage.
@[inline] def maxDeclIdx (s : TcState) := s.declParams.toUInt32
@[inline] def lparamsOff (s : TcState) := highWord s.declParams
@[inline] def lparamsLen (s : TcState) := s.lenFlags.toUInt32

-- The upper half is independent of the full-width parameter count.
def allowBit : UInt64 := (1 : UInt64) <<< 32
def eagerBit : UInt64 := (1 : UInt64) <<< 33
def missedBit : UInt64 := (1 : UInt64) <<< 34
def specBit : UInt64 := (1 : UInt64) <<< 35
def specHitBit : UInt64 := (1 : UInt64) <<< 36
def specClearMask : UInt64 := ~~~(specBit ||| specHitBit ||| ((0xffff : UInt64) <<< 48))
@[inline] def allowUnsafe (s : TcState) : Bool := s.lenFlags &&& allowBit != 0
@[inline] def eagerReduce (s : TcState) : Bool := s.lenFlags &&& eagerBit != 0
@[inline] def missedConst (s : TcState) : Bool := s.lenFlags &&& missedBit != 0
@[inline] def inSpec (s : TcState) : Bool := s.lenFlags &&& specBit != 0
@[inline] def specHit (s : TcState) : Bool := s.lenFlags &&& specHitBit != 0
@[inline] def specBudget (s : TcState) : UInt64 := s.lenFlags >>> 48
@[inline] def magicEnabled (s : TcState) (slot : UInt32) : Bool :=
  (s.magicMask &&& ((1 : UInt64) <<< slot.toUInt64)) != 0

def setEager (s : TcState) (on : Bool) : TcState :=
  {s with lenFlags := if on then s.lenFlags ||| eagerBit else s.lenFlags &&& (~~~eagerBit)}

def setSpec (s : TcState) (on hit : Bool) (budget : UInt64) : TcState :=
  let base := s.lenFlags &&& specClearMask
  let flags := (if on then specBit else 0) ||| (if hit then specHitBit else 0)
  {s with lenFlags := base ||| flags ||| ((budget &&& 0xffff) <<< 48)}

def consumeSpec (s : TcState) : TcState × Bool :=
  if !s.inSpec then (s, true) else
  if s.specHit then (s, false) else
  let b := s.specBudget
  if b == 0 then (s.setSpec true true 0, false) else (s.setSpec true false (b - 1), true)

def alloc (nodes aux entries levelNodes limbs : UInt64) (magicMask : UInt64 := 0xffffffffffffffff) :
    Option TcState :=
  match LocalArena.alloc nodes aux entries with
  | none => none
  | some a =>
    match LevelArena.alloc levelNodes with
    | none => a.freeThen none
    | some l =>
      match NatArena.alloc limbs with
      | none => a.freeThen (l.words.freeThen none)
      | some n => some ⟨.live a l n, 0, 0, magicMask⟩

def freeThen {α : Type} (s : TcState) (x : α) : α :=
  match s.storage with
  | .exhausted => x
  | .live a l n => a.freeThen (l.words.freeThen (n.limbs.freeThen x))

def free (s : TcState) : Unit := s.freeThen ()

def reset (s : TcState) : TcState :=
  let mask := s.magicMask
  match s.storage with
  | .exhausted => ⟨.exhausted, 0, 0, mask⟩
  | .live a l n =>
    let a := a.reset
    if a.isExhausted then a.freeThen (l.words.freeThen (n.limbs.freeThen ⟨.exhausted, 0, 0, mask⟩)) else
    -- Retain up to 128 KiB of level pairs and 64 KiB of limbs.
    match Arena.shrinkU64 l.words 16384 (2 * 4096) with
    | none => a.freeThen (n.limbs.freeThen ⟨.exhausted, 0, 0, mask⟩)
    | some words =>
      match Arena.shrinkU32 n.limbs 16384 2048 with
      | none => a.freeThen (words.freeThen ⟨.exhausted, 0, 0, mask⟩)
      | some limbs => ⟨.live a ⟨words⟩ ⟨limbs⟩, 0, 0, mask⟩

def beginDecl (s : TcState) (idx off len : UInt32) (allow : Bool) : TcState :=
  {s.reset with
    declParams := packWords idx off
    lenFlags := len.toUInt64 ||| (if allow then allowBit else 0)}

end TcState

namespace TypeChecker

@[always_inline] def viewOfEnv (e : EnvView) : ExprView := e

def levelViewOfEnv (e : EnvView) : LevelEnvView := ⟨e.ro, e.levelsOff, e.numLevels⟩

abbrev Result := TcState × UInt32
abbrev Decision := TcState × Bool

def invalid : ExprNode := ⟨0, NONE_ID, 0, 0, 0, 0, 0⟩

def inspect (v : EnvView) (s : TcState) (e : UInt32) : TcState × ExprNode :=
  if e == NONE_ID || (e < LOCAL_BIT && e >= v.numExprs) then (s, invalid) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, invalid)
  | .live a l n =>
    let (a, x) := inspectExpr (viewOfEnv v) a e
    ({s with storage := .live a l n}, x)

def levelArg (v : EnvView) (s : TcState) (off i : UInt32) : Result :=
  if off < LOCAL_BIT then (s, v.readAuxU32 (off+i)) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, x) := a.getAux ((off &&& ID_MASK) + i)
    ({s with storage := .live a l n}, x)

def save (s : TcState) : TcState × UInt64 :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, 0)
  | .live a l n =>
    let (a, mark) := a.mark
    ({s with storage := .live a l n}, mark)

def restore (s : TcState) (mark : UInt64) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n => {s with storage := .live (a.restoreLen mark) l n}

def reserveSlice (s : TcState) (len : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, start) := a.reserveAux len
    ({s with storage := .live a l n}, start)

def put (s : TcState) (i x : UInt32) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n =>
    {s with storage := .live (a.putAux i x) l n}

def get (s : TcState) (i : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, x) := a.getAux i
    ({s with storage := .live a l n}, x)

def push (s : TcState) (ty val bi : UInt32) : Result :=
  if ty == NONE_ID then (s, NONE_ID) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, id) := a.pushEntry ty val bi
    let (a, x) := mkFVar a id
    ({s with storage := .live a l n}, x)

def lookupLocal (s : TcState) (id : UInt32) (value : Bool) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, d) := a.findLocal id
    let x := match d with
      | none => NONE_ID
      | some t => if value then t.valExprId else t.typeExprId
    ({s with storage := .live a l n}, x)

def collect (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) :
    TcState × UInt32 × UInt32 × UInt32 :=
  if e == NONE_ID then (s, NONE_ID, 0, 0) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID, 0, 0)
  | .live a l n =>
    let (a, h, off, len) := collectAppArgs (viewOfEnv v) a e fuel
    ({s with storage := .live a l n}, h, off, len)

def releaseArgs (s : TcState) (off len : UInt32) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n => {s with storage := .live (a.releaseAux off len) l n}

def spine (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) :
    TcState × UInt32 × UInt32 :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID, 0)
  | .live a l n =>
    let (a, h, len) := AppSpine.scan (viewOfEnv v) a e 0 fuel
    ({s with storage := .live a l n}, h, len)

def app (v : EnvView) (s : TcState) (fn arg : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkApp (viewOfEnv v) a fn arg
    ({s with storage := .live a l n}, r)

def apps (v : EnvView) (s : TcState) (fn off len : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkAppN (viewOfEnv v) a fn off len
    ({s with storage := .live a l n}, r)

def binary (v : EnvView) (s : TcState) (tag name bi x y : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkBinary (viewOfEnv v) a tag name bi x y
    ({s with storage := .live a l n}, r)

def proj (v : EnvView) (s : TcState) (name idx obj : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkProj (viewOfEnv v) a name idx obj
    ({s with storage := .live a l n}, r)

def letExpr (v : EnvView) (s : TcState) (name ty val body nd : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkLetE (viewOfEnv v) a name ty val body nd
    ({s with storage := .live a l n}, r)

def metadataExpr (v : EnvView) (s : TcState) (e : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkMData (viewOfEnv v) a e
    ({s with storage := .live a l n}, r)

def inst (v : EnvView) (s : TcState) (e x : UInt32) (fuel : UInt64) : Result :=
  if x == NONE_ID then (s, NONE_ID) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := instantiate1 (viewOfEnv v) a e x fuel
    ({s with storage := .live a l n}, r)

def instMany (v : EnvView) (s : TcState) (e off len : UInt32) (fuel : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := instantiateRev (viewOfEnv v) a e off len fuel
    ({s with storage := .live a l n}, r)

def closeMany (v : EnvView) (s : TcState) (e off len : UInt32) (fuel : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := abstractRange (viewOfEnv v) a e off len fuel
    ({s with storage := .live a l n}, r)

def structEq (v : EnvView) (s : TcState) (x y : UInt32) (fuel : UInt64) : Decision :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    let (a, n, r) := exprEqStruct (viewOfEnv v) a n x y fuel
    ({s with storage := .live a l n}, r)

def litSmall (s : TcState) (value : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkLitNatSmall a value
    ({s with storage := .live a l n}, r)

def bound (s : TcState) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkBVar a 0
    ({s with storage := .live a l n}, r)

def constExpr (v : EnvView) (s : TcState) (name off len sums : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := mkConstLocal (viewOfEnv v) a name off len sums
    ({s with storage := .live a l n}, r)

inductive Memo where
  | inferChecked | inferOnly | core | full | unfold | unitLike

def Memo.table (m : Memo) : UInt64 :=
  match m with
  | .inferChecked => 0
  | .inferOnly => 1
  | .core => 2
  | .full => 3
  | .unfold => 4
  | .unitLike => 5

def cached (s : TcState) (m : Memo) (e : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, x) := a.mapLookup m.table e
    ({s with storage := .live a l n}, x.toUInt32)

def record (s : TcState) (m : Memo) (e r : UInt32) : Result :=
  if r == NONE_ID then (s, NONE_ID) else
  if s.specHit then (s, r) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n => ({s with storage := .live (a.mapInsert m.table e r.toUInt64) l n}, r)

def startWalk (s : TcState) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n => {s with storage := .live a.nextWalkGen l n}

def walkGet (s : TcState) (key : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, x) := a.walkLookup key
    ({s with storage := .live a l n}, x)

def walkPut (s : TcState) (key : UInt64) (val : UInt32) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n => {s with storage := .live (a.walkInsert key val) l n}

-- Normalization repeatedly sees fresh IDs for the same term. Keep the
-- original ID beside the result in the existing value word. A hash hit
-- is only a candidate, and never discharges a type-checking obligation.
def cachedWhnf (v : EnvView) (s : TcState) (m : Memo) (e : UInt32) (fuel : UInt64) :
    TcState × UInt32 × UInt32 :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, 0, NONE_ID)
  | .live a l n =>
    let (a, h) := inspectHdr v a e
    let (a, entry) := a.mapLookup m.table h.toUInt32
    let src := highWord entry
    let r := entry.toUInt32
    let (a, n, same) := if r == NONE_ID || src == e then (a, n, true)
      else exprEqStruct v a n src e fuel
    let hit := if !same then NONE_ID else if src == r then e else r
    ({s with storage := .live a l n}, h.toUInt32, hit)

def recordWhnf (s : TcState) (m : Memo) (hash e r : UInt32) : Result :=
  if r == NONE_ID then (s, NONE_ID) else
  if s.specHit then (s, r) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n => ({s with storage := .live (a.mapInsert m.table hash (packWords r e)) l n}, r)

-- The success set witnesses equality. The failure set only rules out
-- the same-head argument shortcut, never equality after unfolding.
-- Eager reduction and budgeted speculation can change that shortcut's
-- outcome, so bypass the failure set while either flag is set.
def cachedPair (s : TcState) (success : Bool) (x y : UInt32) : Decision :=
  if !success && (s.eagerReduce || s.inSpec) then (s, false) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    let (a, hit) := a.pairLookup success (if x < y then x else y) (if x < y then y else x)
    ({s with storage := .live a l n}, hit)

def recordPair (s : TcState) (success : Bool) (x y : UInt32) (ok : Bool) : Decision :=
  if success != ok || (!success && (s.eagerReduce || s.inSpec || s.specHit)) then (s, ok) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    let a := a.pairInsert success (if x < y then x else y) (if x < y then y else x)
    ({s with storage := .live a l n}, ok)

def checkLevel (v : EnvView) (s : TcState) (u : UInt32) : Decision :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    let (l, ok) := Level.checkLevelParams (levelViewOfEnv v) l u v.ro
      (v.auxU32Off + 4 * s.lparamsOff.toUInt64) s.lparamsLen
    ({s with storage := .live a l n}, ok)

@[noinline] def result (s : TcState) (x : UInt32) : Result := (s, x)
@[noinline] def positive (s : TcState) : Decision := (s, true)
@[noinline] def negative (s : TcState) : Decision := (s, false)

def checkLevels (v : EnvView) (s : TcState) (off : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then (s, true) else
  let (s, u) := levelArg v s off (fuel-1).toUInt32
  let (s, ok) := checkLevel v s u
  if ok then checkLevels v s off (fuel-1) else negative s
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def equiv (v : EnvView) (s : TcState) (x y : UInt32) : Decision :=
  if x == NONE_ID || y == NONE_ID then (s, false) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    match Level.isEquiv (levelViewOfEnv v) l x y with
    | none => a.freeThen (n.limbs.freeThen ({s with storage := .exhausted}, false))
    | some (l, ok) => ({s with storage := .live a l n}, ok)

def equivArgs (v : EnvView) (s : TcState) (x y : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then (s, true) else
  let (s, u) := levelArg v s x (fuel-1).toUInt32
  let (s, w) := levelArg v s y (fuel-1).toUInt32
  let (s, ok) := equiv v s u w
  if ok then equivArgs v s x y (fuel-1) else negative s
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def makeLevel (v : LevelEnvView) (l : LevelArena) (x y : UInt32) : Level.Result :=
  if y == NONE_ID then Level.mkSucc v l x else Level.mkIMax v l x y

def newLevel (v : EnvView) (s : TcState) (x y : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    match makeLevel (levelViewOfEnv v) l x y with
    | none => a.freeThen (n.limbs.freeThen ({s with storage := .exhausted}, NONE_ID))
    | some (l, u) => ({s with storage := .live a l n}, u)

def sortExpr (v : EnvView) (s : TcState) (u : UInt32) : Result :=
  if u == NONE_ID then (s, NONE_ID) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (l, h) := Level.levelSummary (levelViewOfEnv v) l u
    let (a, e) := mkSort (viewOfEnv v) a u h
    ({s with storage := .live a l n}, e)

structure Substitution where
  params : UInt32
  count : UInt32
  args : UInt32

def substLevel (v : EnvView) (s : TcState) (sub : Substitution) (u : UInt32) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    match a.instantiateLevel (levelViewOfEnv v) l u sub.params sub.count sub.args with
    | none => n.limbs.freeThen ({s with storage := .exhausted}, NONE_ID)
    | some (a, l, r) => ({s with storage := .live a l n}, r)

def putSummary (v : EnvView) (s : TcState) (i u : UInt32) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n =>
    let (l, h) := Level.levelSummary (levelViewOfEnv v) l u
    let a := (a.putAux i h.toUInt32).putAux (i+1) (highWord h)
    {s with storage := .live a l n}

def substArgs (v : EnvView) (s : TcState) (sub : Substitution) (src dst sums : UInt32)
    (changed : Bool) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, if changed then 1 else 0) else
  let i := (fuel-1).toUInt32
  let (s, u) := levelArg v s src i
  let (s, r) := substLevel v s sub u
  if r == NONE_ID then (s, NONE_ID) else
  let s := putSummary v (put s (dst+i) r) (sums+2*i) r
  substArgs v s sub src dst sums (changed || r != u) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def nextWalkGen (s : TcState) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n => {s with storage := .live a.nextWalkGen l n}

def walkLookup (s : TcState) (key : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, hit) := a.walkLookup key
    ({s with storage := .live a l n}, hit)

def rememberSubst (key : UInt64) (res : Result) : Result :=
  let (s, r) := res
  if r == NONE_ID then (s, NONE_ID) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n => ({s with storage := .live (a.walkInsert key r) l n}, r)

def copySummaries (v : EnvView) (s : TcState) (src dst : UInt32) (fuel : UInt64) : TcState :=
  if fuel = 0 then s else
  let (s, u) := levelArg v s src 0
  copySummaries v (putSummary v s dst u) (src+1) (dst+2) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def isIdLevels (v : EnvView) (lparamsOff levelsOff : UInt32) (fuel : UInt64) : Bool :=
  if _h : fuel = 0 then true else
  let i := (fuel - 1).toUInt32
  let lvl := v.readLevel (v.readAuxU32 (levelsOff + i))
  lvl.tag == LevelTag.param && lvl.a == v.readAuxU32 (lparamsOff + i) &&
    isIdLevels v lparamsOff levelsOff (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def substLeaf (v : EnvView) (s : TcState) (sub : Substitution) (e : UInt32)
    (t : ExprNode) : Result :=
  let key := packWords e 0
  if t.tag == ExprTag.sort then
    let (s, u) := substLevel v s sub t.a
    rememberSubst key (if u == t.a then (s, e) else sortExpr v s u)
  else if t.tag == ExprTag.const then
    if t.b < LOCAL_BIT && t.c == sub.count && t.c > 0 &&
        isIdLevels v sub.params t.b t.c.toUInt64 then
      if sub.args < LOCAL_BIT then
        rememberSubst key (constExpr v s t.a sub.args t.c NONE_ID)
      else
        let (s, sumOff) := reserveSlice s (2 * t.c)
        if sumOff == NONE_ID then (s, NONE_ID) else
        let s := copySummaries v s sub.args sumOff t.c.toUInt64
        let (s, r) := constExpr v s t.a sub.args t.c sumOff
        rememberSubst key (releaseArgs s sumOff (2 * t.c), r)
    else if t.c > ID_MASK / 3 then (s, NONE_ID) else
    let (s, off) := reserveSlice s (3*t.c)
    if off == NONE_ID then (s, NONE_ID) else
    let (s, changed) := substArgs v s sub t.b off (off+t.c) false t.c.toUInt64
    if changed == NONE_ID then (releaseArgs s off (3*t.c), NONE_ID) else
    if changed != 0 then
      let (s, r) := constExpr v s t.a (LOCAL_BIT ||| off) t.c (off+t.c)
      rememberSubst key (releaseArgs s (off+t.c) (2*t.c), r)
    else
      rememberSubst key (releaseArgs s off (3*t.c), e)
  else (s, e)

abbrev SubstStep := TcState × ExprWalk.Cursor

@[inline] def substDone (res : Result) : SubstStep :=
  let (s, r) := res
  (s, ⟨r, 0, 0, true⟩)

def substDescend (v : EnvView) (s : TcState) (sub : Substitution) (c : ExprWalk.Cursor)
    (atLimit : Bool) : SubstStep :=
  let (s, t) := inspect v s c.id
  if t.tag == NONE_ID then substDone (s, NONE_ID) else
  if !hdrHasUnivParam t.hdr then substDone (s, c.id) else
  let (s, hit) := walkLookup s (packWords c.id 0)
  if hit != NONE_ID then substDone (s, hit) else
  if atLimit then substDone (s, NONE_ID) else
  if t.tag == ExprTag.sort || t.tag == ExprTag.const then substDone (substLeaf v s sub c.id t)
  else
    match s.storage with
    | .exhausted => substDone ({s with storage := .exhausted}, NONE_ID)
    | .live a l n =>
      let (a, next) := ExprWalk.enter a c t
      ({s with storage := .live a l n}, next)

def substResume (v : EnvView) (s : TcState) (c : ExprWalk.Cursor) : SubstStep :=
  match s.storage with
  | .exhausted => substDone ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, next) := ExprWalk.resume v a c false true
    ({s with storage := .live a l n}, next)

def substLoop (v : EnvView) (s : TcState) (sub : Substitution) (c : ExprWalk.Cursor)
    (mark fuel steps : UInt64) : Result :=
  if steps = 0 then (s, NONE_ID) else
  if c.id == NONE_ID then (s, NONE_ID) else
  let (s, pos) := save s
  if c.up && pos == mark then (s, c.id) else
  let (s, next) := if c.up then substResume v s c
    else substDescend v s sub c (decide ((pos - mark) / 4 >= fuel))
  substLoop v s sub next mark fuel (steps - 1)
termination_by steps.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def substExpr (v : EnvView) (s : TcState) (sub : Substitution) (e : UInt32)
    (fuel : UInt64) : Result :=
  let (s, mark) := save s
  let (s, r) := substLoop v s sub ⟨e, 0, 0, false⟩ mark fuel Arena.walkSteps
  (restore s mark, r)

def instantiateLevelParamsExpr (env : EnvView) (st : TcState)
    (e lparamsOff lparamsLen argsOff argsLen : UInt32) (argsAreLocal : Bool)
    (fuel : UInt64) : Result :=
  if lparamsLen != argsLen then (st, NONE_ID) else
  if argsLen == 0 then (st, e) else
  let off := if argsAreLocal then argsOff ||| LOCAL_BIT else argsOff
  substExpr env (nextWalkGen st) ⟨lparamsOff, lparamsLen, off⟩ e fuel

def specialize (v : EnvView) (s : TcState) (d : ConstRec) (t : ExprNode) (e : UInt32)
    (fuel : UInt64) : Result :=
  instantiateLevelParamsExpr v s e d.lparamsOff d.lparamsLen t.b t.c (decide (t.b >= LOCAL_BIT)) fuel


/-- Names in the well-known table only identify syntax. A name is usable
as a constant only after its declaration has become visible. -/
def visible (v : EnvView) (name limit : UInt32) (allow : Bool) : Option ConstRec :=
  if name >= v.numNames then none else
  match v.findConstVisible name limit with
  | none => none
  | some d =>
    if allow then some d
    else if d.kind == ConstKind.defn then
      if d.metaA >>> 8 == safetySafe then some d else none
    else if d.kind == ConstKind.ax || d.kind == ConstKind.opaqueDecl then
      if d.metaA == 0 then some d else none
    else if d.kind >= ConstKind.induct && d.declIdx < v.numDecls &&
        (v.readDecl d.declIdx).kind == DeclKind.induct && (v.readDecl d.declIdx).metaA != 0 then none
    else some d

def markMissed (s : TcState) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted, lenFlags := s.lenFlags ||| TcState.missedBit}
  | .live a l n => {s with storage := .live a l n, lenFlags := s.lenFlags ||| TcState.missedBit}

def lookupVisible (v : EnvView) (s : TcState) (name : UInt32) (forceAllow : Bool := false) :
    TcState × Option ConstRec :=
  match visible v name s.maxDeclIdx (forceAllow || s.allowUnsafe) with
  | some d => (s, some d)
  | none => (markMissed s, none)

def known (v : EnvView) (s : TcState) (slot : UInt32) : Result :=
  let id := v.readWellKnown slot
  let (s, found) := lookupVisible v s id
  match found with
  | none => (s, NONE_ID)
  | some d =>
    if d.lparamsLen != 0 then (s, NONE_ID) else constExpr v s id 0 0 NONE_ID

def inferConstant (v : EnvView) (s : TcState) (t : ExprNode) (only : Bool)
    (fuel : UInt64) : Result :=
  let (s, found) := lookupVisible v s t.a only
  match found with
  | none => (s, NONE_ID)
  | some d =>
    if t.c != d.lparamsLen then (s, NONE_ID) else
    if only then specialize v s d t d.typeExprId fuel else
    let (s, ok) := checkLevels v s t.b t.c.toUInt64
    if ok then specialize v s d t d.typeExprId fuel else (s, NONE_ID)

def sortSuccessor (v : EnvView) (s : TcState) (u : UInt32) : Result :=
  let (s, r) := newLevel v s u NONE_ID
  sortExpr v s r

def inferSort (v : EnvView) (s : TcState) (u : UInt32) (only : Bool) : Result :=
  if only then sortSuccessor v s u else
  let (s, ok) := checkLevel v s u
  if ok then sortSuccessor v s u else (s, NONE_ID)

def deltaInfo (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) :
    TcState × UInt64 × UInt32 :=
  let (s, h, _) := spine v s e fuel
  let (s, t) := inspect v s h
  if t.tag != ExprTag.const then (s, 0, h) else
  let (s, found) := lookupVisible v s t.a
  match found with
  | none => (s, 0, h)
  | some d =>
    if d.kind != ConstKind.defn || d.lparamsLen != t.c then (s, 0, h) else
    let hint := d.metaA &&& 255
    let rank : UInt64 := if hint == hintAbbrev then 0x100000002
      else if hint == hintRegular then d.metaB.toUInt64 + 2 else 1
    (s, rank, h)

def unfoldDefinition (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  let (s, h, _) := spine v s e fuel
  let (s, t) := inspect v s h
  if t.tag != ExprTag.const then (s, e) else
  let (s, found) := lookupVisible v s t.a
  match found with
  | none => (s, e)
  | some d =>
    if d.kind != ConstKind.defn || d.lparamsLen != t.c then (s, e) else
    let (s, ok) := s.consumeSpec
    if !ok then (s, NONE_ID) else
    -- Specialization can allocate persistent universe slices. Collect
    -- afterwards so the application spine alone occupies the suffix.
    let (s, hit) := cached s .unfold h
    let (s, r) := if hit != NONE_ID then result s hit else
      let (s, r) := specialize v s d t d.valExprId fuel
      record s .unfold h r
    if r == NONE_ID then (s, NONE_ID) else
    let (s, head, off, len) := collect v s e fuel
    if head == NONE_ID then (s, NONE_ID) else
    let (s, x) := apps v s r off len
    (releaseArgs s off len, x)

/-- Literal encoding 2 is worker-only. Its two payload words contain a
canonical limb handle. ExprEq.literal compares such handles by identity,
so a negative structural test still needs the magnitude comparison. -/
def natValue (v : EnvView) (s : TcState) (t : ExprNode) : TcState × UInt64 :=
  if t.tag != ExprTag.litNat then (s, 0) else
  if t.e == 2 then (s, packWords t.c t.d) else
  if t.e == 1 then
    let u := packWords t.c t.d
    if u < BigNat.bigBit then (s, u) else
    match s.storage with
    | .exhausted => ({s with storage := .exhausted}, 0)
    | .live a l n =>
      match BigNat.fromU64 n u with
      | none => a.freeThen (l.words.freeThen ({s with storage := .exhausted}, 0))
      | some (n, x) => ({s with storage := .live a l n}, x)
  else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, 0)
  | .live a l n =>
    match BigNat.fromLeRoBytes n v.ro (v.bytePoolOff+t.a.toUInt64) t.b.toUInt64 with
    | none => a.freeThen (l.words.freeThen ({s with storage := .exhausted}, 0))
    | some (n, x) => ({s with storage := .live a l n}, x)

def evalNat (n : NatArena) (op : UInt32) (x y : UInt64) : BigNat.Result :=
  if op == WellKnown.Nat_succ then BigNat.natSucc n x
  else if op == WellKnown.Nat_add then BigNat.natAdd n x y
  else if op == WellKnown.Nat_sub then BigNat.natSub n x y
  else if op == WellKnown.Nat_mul then BigNat.natMul n x y
  else if op == WellKnown.Nat_pow then BigNat.natPow n x y
  else if op == WellKnown.Nat_gcd then BigNat.natGcd n x y
  else if op == WellKnown.Nat_mod then BigNat.natMod n x y
  else if op == WellKnown.Nat_div then BigNat.natDiv n x y
  else if op == WellKnown.Nat_land then BigNat.natLand n x y
  else if op == WellKnown.Nat_lor then BigNat.natLor n x y
  else if op == WellKnown.Nat_xor then BigNat.natXor n x y
  else if op == WellKnown.Nat_shiftLeft then BigNat.natShiftLeft n x y
  else BigNat.natShiftRight n x y

def magnitudeEq (s : TcState) (x y : UInt64) (le : Bool) : Decision :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    if le then
      let (n, ok) := BigNat.natBle n x y
      ({s with storage := .live a l n}, ok)
    else
      let (n, ok) := BigNat.natBeq n x y
      ({s with storage := .live a l n}, ok)

def computeNat (v : EnvView) (s : TcState) (op : UInt32) (x y : UInt64) : Result :=
  if op == WellKnown.Nat_beq || op == WellKnown.Nat_ble then
    let (s, b) := magnitudeEq s x y (op == WellKnown.Nat_ble)
    known v s (if b then WellKnown.Bool_true else WellKnown.Bool_false)
  else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    match evalNat n op x y with
    | none => a.freeThen (l.words.freeThen ({s with storage := .exhausted}, NONE_ID))
    | some (n, r) =>
      if r < BigNat.bigBit then
        litSmall {s with storage := .live a l n} r
      else
        let (n, lo) := BigNat.low64 n r
        let h := ExprHeader.mixHash64 3 lo
        let (a, e) := allocExpr a ⟨h &&& 0xffffffff, ExprTag.litNat, 0, 0, r.toUInt32, highWord r, 2⟩
        ({s with storage := .live a l n}, e)

def isConst (v : EnvView) (t : ExprNode) (slot : UInt32) : Bool :=
  t.tag == ExprTag.const && t.c == 0 && t.a == v.readWellKnown slot

def isNumeral (v : EnvView) (t : ExprNode) : Bool :=
  t.tag == ExprTag.litNat || isConst v t WellKnown.Nat_zero

def natOp (v : EnvView) (name : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  let op := WellKnown.Nat_zero + fuel.toUInt32
  if v.readWellKnown op == name then op else natOp v name (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def natLitToConstructor (v : EnvView) (s : TcState) (t : ExprNode) : Result :=
  let (s, x) := natValue v s t
  if x == 0 then known v s WellKnown.Nat_zero else
  let (s, h) := known v s WellKnown.Nat_succ
  let (s, pred) := computeNat v s WellKnown.Nat_sub x 1
  app v s h pred

def byteList (v : EnvView) (s : TcState) (cons ofNat tail : UInt32)
    (start fuel : UInt64) : Result :=
  if fuel = 0 then (s, tail) else
  let (s, lit) := litSmall s (v.ro.getByte (start+fuel-1)).toUInt64
  let (s, x) := app v s ofNat lit
  let (s, f) := app v s cons x
  let (s, r) := app v s f tail
  if r == NONE_ID then (s, NONE_ID) else byteList v s cons ofNat r start (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def atZero (v : EnvView) (s : TcState) (slot off arg : UInt32) : Result :=
  let name := v.readWellKnown slot
  let (s, found) := lookupVisible v s name
  match found with
  | none => (s, NONE_ID)
  | some d =>
    if d.lparamsLen != 1 then (s, NONE_ID) else
    let (s, f) := constExpr v s name (off ||| LOCAL_BIT) 1 NONE_ID
    app v s f arg

def byteArrayData (v : EnvView) (s : TcState) (t : ExprNode) : Result :=
  let (s, off) := reserveSlice s 1
  if off == NONE_ID then (s, NONE_ID) else
  let (s, u) := known v s WellKnown.UInt8
  let (s, ofNat) := known v s WellKnown.UInt8_ofNat
  let (s, cons) := atZero v s WellKnown.List_cons off u
  let (s, nil) := atZero v s WellKnown.List_nil off u
  let (s, mk) := atZero v s WellKnown.Array_mk off u
  let (s, xs) := byteList v s cons ofNat nil (v.bytePoolOff+t.a.toUInt64) t.b.toUInt64
  app v s mk xs

def stringBytes (s : TcState) (t : ExprNode) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, e) := allocExpr a {t with tag := ExprTag.litByteArray}
    ({s with storage := .live a l n}, e)

def projection (v : EnvView) (s : TcState) (e obj name idx : UInt32) (fuel : UInt64) : Result :=
  let (s, t) := inspect v s obj
  if t.tag == NONE_ID then (s, NONE_ID)
  else if idx == 0 && t.tag == ExprTag.litStr && name == v.readWellKnown WellKnown.String then
    stringBytes s t
  else if idx == 0 && t.tag == ExprTag.litByteArray && name == v.readWellKnown WellKnown.ByteArray then
    byteArrayData v s t
  else
    let (s, h, off, len) := collect v s obj fuel
    let (s, res) :=
      let (s, f) := inspect v s h
      if f.tag != ExprTag.const then (s, e) else
      let (s, found) := lookupVisible v s f.a
      match found with
      | none => (s, e)
      | some d =>
        if d.kind != ConstKind.ctor || d.valExprId != name || idx >= d.metaA ||
            d.metaB.toUInt64 + idx.toUInt64 >= len.toUInt64 then (s, e)
        else get s (off + d.metaB + idx)
    (releaseArgs s off len, res)


def ctorOf (v : EnvView) (s : TcState) (d : ConstRec) : TcState × Option ConstRec :=
  if d.kind != ConstKind.induct || d.extraLen != 1 || d.extraOff >= v.numInductAux then (s, none) else
  match visible v (v.readInductAux d.extraOff) s.maxDeclIdx s.allowUnsafe with
  | none => (markMissed s, none)
  | some c =>
    if c.kind == ConstKind.ctor && c.valExprId == d.nameId then (s, some c) else (s, none)

def hasFlag (d : ConstRec) (mask : UInt32) : Bool := d.inductFlags &&& mask != 0

def copySlice (s : TcState) (src dst : UInt32) (fuel : UInt64) : TcState :=
  if fuel = 0 then s else
  let (s, x) := get s src
  copySlice (put s dst x) (src+1) (dst+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def sameLevels (v : EnvView) (s : TcState) (name : UInt32) (t : ExprNode) : Result :=
  if t.b < LOCAL_BIT then constExpr v s name t.b t.c NONE_ID else
  let (s, off) := reserveSlice s (2*t.c)
  if off == NONE_ID then (s, NONE_ID) else
  let (s, r) := constExpr v (copySummaries v s t.b off t.c.toUInt64) name t.b t.c off
  (releaseArgs s off (2*t.c), r)

def addProjections (v : EnvView) (s : TcState) (name obj i fn : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, fn) else
  let (s, p) := proj v s name i obj
  let (s, f) := app v s fn p
  if f == NONE_ID then (s, NONE_ID) else addProjections v s name obj (i+1) f (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def constructorFor (v : EnvView) (s : TcState) (d : ConstRec) (ty obj : UInt32)
    (k : Bool) (fuel : UInt64) : Result :=
  let (s, h, off, len) := collect v s ty fuel
  let (s, t) := inspect v s h
  if t.tag != ExprTag.const || t.a != d.nameId || len < d.metaB then (s, obj) else
  let (s, found) := ctorOf v s d
  match found with
  | none => (s, obj)
  | some c =>
    if (k && c.metaA != 0) || t.c != c.lparamsLen then (s, obj) else
    let (s, f) := sameLevels v s c.nameId t
    let (s, f) := apps v s f off d.metaB
    addProjections v s d.nameId obj 0 f c.metaA.toUInt64

def findRule (v : EnvView) (name off : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  if v.readInductAux off == name then off else findRule v name (off+3) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def dropLams (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, e) else
  let (s, t) := inspect v s e
  if t.tag != ExprTag.lam then (s, NONE_ID) else dropLams v s t.d (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

structure Call where
  expr : UInt32
  head : ExprNode
  off : UInt32
  len : UInt32

def applyRule (v : EnvView) (s : TcState) (call : Call) (d : ConstRec)
    (major idx : UInt32) (fuel : UInt64) : Result :=
  if major == NONE_ID then (s, NONE_ID) else
  let (s, h, args, count) := collect v s major fuel
  let (s, res) :=
    let (s, f) := inspect v s h
    if f.tag != ExprTag.const then (s, call.expr) else
    let base := d.extraOff
    let r := findRule v f.a (base+5) (v.readInductAux (base+4)).toUInt64
    if r == NONE_ID then (s, call.expr) else
    let (s, ok) := s.consumeSpec
    if !ok then (s, NONE_ID) else
    let fields := v.readInductAux (r+1)
    let pre := d.metaB + v.readInductAux (base+1) + v.readInductAux (base+2)
    if fields > count || pre > idx || pre.toUInt64 + fields.toUInt64 > ID_MASK.toUInt64 then
      (s, NONE_ID)
    else
      let num := pre + fields
      let (s, body) := dropLams v s (v.readInductAux (r+2)) num.toUInt64
      let (s, rhs) := specialize v s d call.head body fuel
      if rhs == NONE_ID then (s, NONE_ID) else
      let (s, off) := reserveSlice s num
      if off == NONE_ID then (s, NONE_ID) else
      let s := copySlice s call.off off pre.toUInt64
      let s := copySlice s (args+count-fields) (off+pre) fields.toUInt64
      let (s, rhs) := instMany v s rhs off num fuel
      apps v (releaseArgs s off num) rhs (call.off+idx+1) (call.len-idx-1)
  (releaseArgs s args count, res)

def beta (v : EnvView) (s : TcState) (fn off len used : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, NONE_ID) else
  let (s, f) := inspect v s fn
  if used < len && f.tag == ExprTag.lam then beta v s f.d off len (used+1) (fuel-1) else
  let (s, body) := instMany v s fn off used fuel
  apps v s body (off+used) (len-used)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

/-- The inferred type can discard its arguments or select one directly.
Avoid general substitution (and spurious dependencies) in these two cases. -/
def cheapBetaBody (v : EnvView) (s : TcState) (e fn off len i : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, e) else
  let (s, t) := inspect v s fn
  if i < len && t.tag == ExprTag.lam then cheapBetaBody v s e t.d off len (i+1) (fuel-1)
  else if !hdrHasLooseBVars t.hdr then apps v s fn (off+i) (len-i)
  else if t.tag == ExprTag.bvar && t.b == 0 && t.a < i then
    let (s, x) := get s (off+i-t.a-1)
    apps v s x (off+i) (len-i)
  else (s, e)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def cheapBeta (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  let (s, h, count) := spine v s e fuel
  if count == 0 then (s, e) else
  let (s, t) := inspect v s h
  if t.tag != ExprTag.lam then (s, e) else
  let (s, head, off, len) := collect v s e fuel
  if head == NONE_ID then (s, e) else
  cheapBetaBody v s e h off len 0 fuel

def closeOne (v : EnvView) (s : TcState) (e id : UInt32) (fuel : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, r) := abstract1 (viewOfEnv v) a e id fuel
    ({s with storage := .live a l n}, r)

def countBinders (v : EnvView) (s : TcState) (e tag acc : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, NONE_ID) else
  let (s, t) := inspect v s e
  if t.tag != tag then (s, acc) else countBinders v s t.d tag (acc+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

/-- Telescope scratch holds the substitutions, their local names, and the
original binder nodes (or domain universes for dependent products). -/
structure Telescope where
  off : UInt32
  size : UInt32
  tag : UInt32

def wrapBinders (v : EnvView) (s : TcState) (tel : Telescope) (body : UInt32)
    (fuel : UInt64) : Result :=
  if fuel = 0 then (s, body) else
  let (s, id) := get s (tel.off+2*tel.size+(fuel-1).toUInt32)
  let (s, t) := inspect v s id
  if tel.tag == ExprTag.letE then
    let (s, r) := letExpr v s t.a t.b t.c body t.e
    wrapBinders v s tel r (fuel-1)
  else
    let (s, r) := binary v s ExprTag.forallE t.a t.b t.c body
    wrapBinders v s tel r (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def foldPi (v : EnvView) (s : TcState) (off u : UInt32) (fuel : UInt64) : Result :=
  if u == NONE_ID then (s, NONE_ID) else
  if fuel = 0 then sortExpr v s u else
  let (s, x) := get s (off+(fuel-1).toUInt32)
  let (s, r) := newLevel v s x u
  foldPi v s off r (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def predOf (v : EnvView) (s : TcState) (t : ExprNode) : Result :=
  if t.tag == ExprTag.litNat then
    let (s, x) := natValue v s t
    if x == 0 then (s, NONE_ID) else computeNat v s WellKnown.Nat_sub x 1
  else if t.tag == ExprTag.app then
    let (s, f) := inspect v s t.a
    if isConst v f WellKnown.Nat_succ then (s, t.b) else (s, NONE_ID)
  else (s, NONE_ID)

def zeroNat (v : EnvView) (t : ExprNode) : Bool :=
  isConst v t WellKnown.Nat_zero || (t.tag == ExprTag.litNat && t.e == 1 && t.c == 0 && t.d == 0)

def literalEq (v : EnvView) (s : TcState) (x y : ExprNode) : Decision :=
  if x.tag != y.tag then (s, false) else
  if x.tag != ExprTag.litNat then (s, ExprEq.literal (viewOfEnv v) x y) else
  let (s, a) := natValue v s x
  let (s, b) := natValue v s y
  magnitudeEq s a b false

def constEq (v : EnvView) (s : TcState) (x y : ExprNode) : Decision :=
  if x.a != y.a || x.c != y.c then (s, false) else equivArgs v s x.b y.b x.c.toUInt64

def isLiteral (t : ExprNode) : Bool :=
  t.tag == ExprTag.litNat || t.tag == ExprTag.litStr || t.tag == ExprTag.litByteArray

def eagerArg (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Decision :=
  if !s.magicEnabled WellKnown.eagerReduce then (s, false) else
  let (s, h, n) := spine v s e fuel
  if n != 2 then (s, false) else
  let (s, t) := inspect v s h
  (s, t.tag == ExprTag.const && t.a == v.readWellKnown WellKnown.eagerReduce)


def byteArrayGet (v : EnvView) (t : ExprNode) : Bool :=
  isConst v t WellKnown.ByteArray_getAsNat

def isMagicNatHead (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Decision :=
  let (s, h, len) := spine v s e fuel
  if len == 0 || len > 2 then (s, false) else
  let (s, t) := inspect v s h
  if t.tag != ExprTag.const || t.c != 0 then (s, false) else
  let ok :=
    (len == 1 && isConst v t WellKnown.ByteArray_size && s.magicEnabled WellKnown.ByteArray_size) ||
    (len == 2 && byteArrayGet v t && s.magicEnabled WellKnown.ByteArray_getAsNat) ||
    (let op := natOp v t.a 15
     op != NONE_ID && s.magicEnabled op &&
       (if op == WellKnown.Nat_succ then len == 1 else len == 2))
  (s, ok)

/-- Unfolding resumes at the delta test. Cancelling successors or reducing
a numeral starts a fresh comparison, including the proof-irrelevance test. -/
inductive EqStep where
  | done (ok : Bool)
  | restart (t u : UInt32)
  | delta (t u : UInt32)

abbrev EqResult := TcState × EqStep

def restartEq (s : TcState) (t u : UInt32) : EqResult :=
  if t == NONE_ID || u == NONE_ID then (s, .done false) else
  if t == u then (s, .done true) else
  let (s, hit) := cachedPair s true t u
  (s, if hit then .done true else .restart t u)

def isDefEqOffset (v : EnvView) (s : TcState) (x y : ExprNode) : TcState × Option EqStep :=
  if zeroNat v x && zeroNat v y then (s, some (.done true)) else
  let (s, a) := predOf v s x
  if a == NONE_ID then (s, none) else
  let (s, b) := predOf v s y
  if b == NONE_ID then (s, none) else
  let (s, next) := restartEq s a b
  (s, some next)

namespace Work

structure Job where
  kind : UInt32
  fuel : UInt64
  a : UInt32 := 0
  b : UInt32 := 0
  c : UInt32 := 0
  d : UInt32 := 0
  e : UInt32 := 0
  f : UInt32 := 0
  g : UInt32 := 0

abbrev Move := TcState × UInt32 × Job

@[noinline] def deltaResult (s : TcState) (step : Option EqStep) : TcState × Option EqStep := (s, step)

@[noinline] def move (s : TcState) (top : UInt32) (job : Job) : Move := (s, top, job)

def returned : UInt32 := 0
def infer : UInt32 := 1
def memo : UInt32 := 2
def release : UInt32 := 3
def scope : UInt32 := 4
def head : UInt32 := 5
def argument : UInt32 := 6
def projection : UInt32 := 7
def telescope : UInt32 := 8
def domain : UInt32 := 9
def value : UInt32 := 10
def body : UInt32 := 11
def equal : UInt32 := 12
def pair : UInt32 := 13
def core : UInt32 := 14
def delta : UInt32 := 15
def args : UInt32 := 16
def fallback : UInt32 := 17
def reverseArgs : UInt32 := 18
def unfold : UInt32 := 19
def binding : UInt32 := 20
def bindNext : UInt32 := 21
def unknown : UInt32 := 22
def deltaPair : UInt32 := 23
def heads : UInt32 := 24
def reduced : UInt32 := 25
def failedPair : UInt32 := 26

@[noinline] def done (s : TcState) (top result : UInt32) : Move :=
  (s, top, {kind := returned, fuel := 0, a := result})

def verdict (s : TcState) (top : UInt32) (ok : Bool) : Move :=
  done s top (if ok then 1 else 0)

@[noinline] def pushJob (s : TcState) (top : UInt32) (frame : Job) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live arena levels nats =>
    match arena.storage with
    | .exhausted => ({s with storage := .live LocalArena.exhausted levels nats}, NONE_ID)
    | .live words aux locals slab =>
      let off := aux.len.toUInt32
      match LocalArena.ensureAux aux 11 with
      | none => words.freeThen (locals.freeThen (slab.freeThen
          ({s with storage := .live LocalArena.exhausted levels nats}, NONE_ID)))
      | some aux =>
        let aux := (((aux.push top).push frame.kind).push frame.fuel.toUInt32).push (highWord frame.fuel)
        let aux := (((aux.push frame.a).push frame.b).push frame.c).push frame.d
        let aux := ((aux.push frame.e).push frame.f).push frame.g
        let arena := {arena with storage := LocalArena.rejoin words aux locals slab}
        ({s with storage := .live arena levels nats}, off)

@[noinline] def descend (s : TcState) (top : UInt32) (frame next : Job) : Move :=
  let (s, top) := pushJob s top frame
  if top == NONE_ID then done s top NONE_ID else (s, top, next)

@[noinline] def pop (s : TcState) (top : UInt32) : Move :=
  match s.storage with
  | .exhausted => done {s with storage := .exhausted} NONE_ID NONE_ID
  | .live arena levels nats =>
    match arena.storage with
    | .exhausted => done {s with storage := .live LocalArena.exhausted levels nats} NONE_ID NONE_ID
    | .live words aux locals slab =>
      let pos := top.toUInt64
      let prev := aux.get pos
      let frame : Job := ⟨aux.get (pos+1), packWords (aux.get (pos+2)) (aux.get (pos+3)),
        aux.get (pos+4), aux.get (pos+5), aux.get (pos+6), aux.get (pos+7),
        aux.get (pos+8), aux.get (pos+9), aux.get (pos+10)⟩
      let aux := if aux.len == pos+11 then aux.truncate pos else aux
      let arena := {arena with storage := LocalArena.rejoin words aux locals slab}
      ({s with storage := .live arena levels nats}, prev, frame)

def inferJob (expr : UInt32) (fuel : UInt64) : Job := {kind := infer, fuel, a := expr}
def eqJob (lhs rhs : UInt32) (fuel : UInt64) : Job := {kind := equal, fuel, a := lhs, b := rhs}
def scopeJob (mark : UInt64) : Job := {kind := scope, fuel := 0, a := mark.toUInt32, b := highWord mark}
def releaseJob (off len : UInt32) : Job := {kind := release, fuel := 0, a := off, b := len}

def telJob (kind : UInt32) (fuel : UInt64) (tel : Telescope) (expr index : UInt32)
    (ty val : UInt32 := 0) : Job :=
  ⟨kind, fuel, tel.off, tel.size, tel.tag, expr, index, ty, val⟩

def openBinder (v : EnvView) (s : TcState) (top : UInt32) (tel : Telescope) (expr index ty val level : UInt32)
    (fuel : UInt64) : Move :=
  if level == NONE_ID then done s top NONE_ID else
  let (s, node) := inspect v s expr
  let (s, localId) := push s ty val (if node.tag == ExprTag.letE then 0 else node.b)
  if localId == NONE_ID then done s top NONE_ID else
  let (s, var) := inspect v s localId
  let s := put (put s (tel.off+index) localId) (tel.off+tel.size+index) var.a
  let s := put s (tel.off+2*tel.size+index) (if node.tag == ExprTag.forallE then level else expr)
  (s, top, telJob telescope (fuel-1) tel node.d (index+1))

@[noinline] def enterTel (v : EnvView) (s : TcState) (top : UInt32) (job : Job) (only : Bool) : Move :=
  let fuel := job.fuel
  if fuel == 0 then done s top NONE_ID else
  let tel : Telescope := ⟨job.a, job.b, job.c⟩
  let index := job.e
  if index == tel.size then
    let (s, expr) := instMany v s job.d tel.off index fuel
    let pi := tel.tag == ExprTag.forallE
    if pi && fuel == 1 then done s top NONE_ID else
    let remaining := if pi then fuel-1 else fuel
    descend s top {job with kind := body, fuel := remaining} (inferJob expr (remaining-1))
  else
    let (s, node) := inspect v s job.d
    let isLet := node.tag == ExprTag.letE
    let (s, ty) := instMany v s (if isLet then node.b else node.c) tel.off index fuel
    let (s, val) := instMany v s (if isLet then node.c else NONE_ID) tel.off index fuel
    if ty == NONE_ID || (isLet && val == NONE_ID) || fuel == 1 then done s top NONE_ID else
    if only && node.tag != ExprTag.forallE then openBinder v s top tel job.d index ty val 0 fuel else
    if fuel == 2 then done s top NONE_ID else
    descend s top {job with kind := domain, fuel := fuel-2, f := ty, g := val} (inferJob ty (fuel-3))

@[noinline] def enterLeaf (v : EnvView) (s : TcState) (node : ExprNode)
    (only : Bool) (fuel : UInt64) : TcState × UInt32 :=
  if node.tag == ExprTag.sort then inferSort v s node.a only
  else if node.tag == ExprTag.const then inferConstant v s node only fuel
  else if node.tag == ExprTag.fvar then lookupLocal s node.a false
  else if node.tag == ExprTag.litNat then
    if !s.magicEnabled WellKnown.Nat || node.b.toUInt64 > BigNat.maxNatBytes then (s, NONE_ID)
    else known v s WellKnown.Nat
  else if node.tag == ExprTag.litStr then
    if !s.magicEnabled WellKnown.String then (s, NONE_ID) else known v s WellKnown.String
  else if node.tag == ExprTag.litByteArray then
    if !s.magicEnabled WellKnown.ByteArray then (s, NONE_ID) else known v s WellKnown.ByteArray
  else (s, NONE_ID)

@[noinline] def enterNode (v : EnvView) (s : TcState) (top expr : UInt32) (node : ExprNode)
    (only : Bool) (fuel : UInt64) : Move :=
  if fuel == 0 then done s top NONE_ID else
  if node.tag == ExprTag.mdata then (s, top, inferJob node.a (fuel-1))
  else if node.tag == ExprTag.app then
    let (s, fn, off, len) := collect v s expr fuel
    if fn == NONE_ID then done s top NONE_ID else
    let (s, top) := pushJob s top (releaseJob off len)
    descend s top {kind := head, fuel := fuel-1, a := off, b := len} (inferJob fn (fuel-1))
  else if node.tag == ExprTag.proj then
    if fuel == 1 then done s top NONE_ID else
    descend s top {kind := projection, fuel := fuel-1, a := node.a, b := node.b, c := node.c}
      (inferJob node.c (fuel-2))
  else if node.tag == ExprTag.lam || node.tag == ExprTag.forallE || node.tag == ExprTag.letE then
    let (s, count) := countBinders v s expr node.tag 0 fuel
    if count > ID_MASK / 3 then done s top NONE_ID else
    let (s, off) := reserveSlice s (3*count)
    if off == NONE_ID then done s top NONE_ID else
    let (s, mark) := save s
    descend s top (scopeJob mark) (telJob telescope (fuel-1) ⟨off,count,node.tag⟩ expr 0)
  else
    let (s, ty) := enterLeaf v s node only fuel
    done s top ty

@[noinline] def enterInfer (v : EnvView) (s : TcState) (top expr : UInt32) (only : Bool) (fuel : UInt64) : Move :=
  if fuel == 0 || expr == NONE_ID then done s top NONE_ID else
  let (s, hit) := cached s (if only then Memo.inferOnly else Memo.inferChecked) expr
  if hit != NONE_ID then done s top hit else
  let (s, node) := inspect v s expr
  if hdrHasLooseBVars node.hdr || hdrHasMVar node.hdr then done s top NONE_ID else
  let (s, top) := pushJob s top {kind := memo, fuel := 0, a := expr}
  if top == NONE_ID then done s top NONE_ID else
  enterNode v s top expr node only (fuel-1)

def continueEq (s : TcState) (top : UInt32) (fuel : UInt64) (step : EqStep) : Move :=
  match step with
  | .done ok => verdict s top ok
  | .restart lhs rhs => (s, top, {kind := core, fuel, a := lhs, b := rhs})
  | .delta lhs rhs => (s, top, {kind := delta, fuel, a := lhs, b := rhs})

def enterEq (s : TcState) (top lhs rhs : UInt32) (fuel : UInt64) : Move :=
  if lhs == NONE_ID || rhs == NONE_ID then done s top 0 else
  if lhs == rhs then done s top 1 else
  if fuel == 0 then done s top 0 else
  let (s, hit) := cachedPair s true lhs rhs
  if hit then done s top 1 else
  descend s top {kind := pair, fuel := 0, a := lhs, b := rhs}
    {kind := core, fuel := fuel-1, a := lhs, b := rhs}

@[noinline] def quick (v : EnvView) (s : TcState) (top lhs rhs : UInt32) (fuel : UInt64) : Move :=
  if lhs == NONE_ID || rhs == NONE_ID || fuel == 0 then done s top 0 else
  let (s, same) := structEq v s lhs rhs fuel
  if same then done s top 1 else
  let (s, left) := inspect v s lhs
  let (s, right) := inspect v s rhs
  if left.tag == ExprTag.mdata || right.tag == ExprTag.mdata then
    (s, top, eqJob (if left.tag == ExprTag.mdata then left.a else lhs)
      (if right.tag == ExprTag.mdata then right.a else rhs) (fuel-1))
  else if left.tag != right.tag then (s, top, {kind := unknown, fuel := 0})
  else if left.tag == ExprTag.sort then
    let (s, ok) := equiv v s left.a right.a
    verdict s top ok
  else if isLiteral left then
    let (s, ok) := literalEq v s left right
    verdict s top ok
  else if left.tag == ExprTag.fvar && left.a == right.a then done s top 1
  else if left.tag == ExprTag.lam || left.tag == ExprTag.forallE then
    let (s, count) := countBinders v s lhs left.tag 0 fuel
    if count == NONE_ID then done s top 0 else
    let (s, off) := reserveSlice s count
    if off == NONE_ID then done s top 0 else
    let (s, mark) := save s
    descend s top (scopeJob mark) {kind := binding, fuel := fuel-1, a := lhs, b := rhs, c := left.tag, d := off}
  else (s, top, {kind := unknown, fuel := 0})

@[noinline] def bind (v : EnvView) (s : TcState) (top : UInt32) (task : Job) : Move :=
  if task.fuel == 0 then done s top 0 else
  let (s, left) := inspect v s task.a
  let (s, right) := inspect v s task.b
  let both := left.tag == task.c && right.tag == task.c
  let (s, lhs) := instMany v s (if both then left.c else task.a) task.d task.e task.fuel
  let (s, rhs) := instMany v s (if both then right.c else task.b) task.d task.e task.fuel
  let next := eqJob lhs rhs (task.fuel-1)
  if !both then (s, top, next) else
  let frame := {task with kind := bindNext, fuel := task.fuel-1, a := left.d, b := right.d, f := rhs, g := right.b}
  descend s top frame next

def enterApp (v : EnvView) (s : TcState) (top lhs rhs : UInt32) (fuel : UInt64) : Move :=
  if fuel == 0 then done s top 0 else
  let (s, fn, off, len) := collect v s lhs fuel
  if len == 0 then done s top 0 else
  let (s, other, start, count) := collect v s rhs fuel
  if len != count then done (releaseArgs s off (len+count)) top 0 else
  let (s, top) := pushJob s top (releaseJob off (len+count))
  descend s top {kind := args, fuel := fuel-1, a := off, b := start, c := len} (eqJob fn other (fuel-1))

def forward (s : TcState) (top : UInt32) (task : Job) : Move :=
  if task.c == 0 then done s top 1 else
  if task.fuel == 0 then done s top 0 else
  let (s, lhs) := get s task.a
  let (s, rhs) := get s task.b
  descend s top {kind := args, fuel := task.fuel-1, a := task.a+1, b := task.b+1, c := task.c-1}
    (eqJob lhs rhs (task.fuel-1))

def backward (v : EnvView) (s : TcState) (top : UInt32) (task : Job) : Move :=
  if task.fuel == 0 then done s top 0 else
  let (s, left) := inspect v s task.a
  let (s, right) := inspect v s task.b
  if left.tag != ExprTag.app then verdict s top (right.tag != ExprTag.app) else
  if right.tag != ExprTag.app then done s top 0 else
  descend s top {kind := reverseArgs, fuel := task.fuel-1, a := left.a, b := right.a}
    (eqJob left.b right.b (task.fuel-1))

def tryArgs (v : EnvView) (s : TcState) (top lhs rhs fn other : UInt32) (fuel : UInt64) : Move :=
  if fuel == 0 then done s top 0 else
  let (s, left) := inspect v s fn
  let (s, right) := inspect v s other
  if left.a != right.a then done s top 0 else
  let (s, failed) := cachedPair s false lhs rhs
  if failed then done s top 0 else
  let (s, same) := constEq v s left right
  if !same then
    let (s, ok) := recordPair s false lhs rhs false
    verdict s top ok
  else descend s top {kind := failedPair, fuel := 0, a := lhs, b := rhs}
    {kind := reverseArgs, fuel := fuel-1, a := lhs, b := rhs}

@[noinline] def eqSimple (v : EnvView) (s : TcState) (top : UInt32) (task : Job) (ok : Bool) : Move :=
  if task.kind == equal then enterEq s top task.a task.b task.fuel
  else if task.kind == pair || task.kind == failedPair then
    let (s, ok) := recordPair s (task.kind == pair) task.a task.b ok
    verdict s top ok
  else if task.kind == binding then bind v s top task
  else if !ok then done s top 0
  else if task.kind == args then forward s top task
  else if task.kind == reverseArgs then backward v s top task
  else if task.kind == bindNext then
    let (s, localId) := push s task.f NONE_ID task.g
    if localId == NONE_ID then done s top 0 else
    (put s (task.d+task.e) localId, top, {task with kind := binding, e := task.e+1})
  else done s top 0

theorem below {bound fuel steps : UInt64} (h : fuel ≤ bound) :
    Prod.Lex (· < ·) (· < ·) (fuel.toNat, 0) (bound.toNat, steps.toNat+1) := by
  cases Nat.eq_or_lt_of_le (UInt64.le_iff_toNat_le.mp h) with
  | inl heq => rw [heq]; exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  | inr hlt => exact Prod.Lex.left _ _ hlt

end Work

namespace Whnf

def whnfEnter : UInt32 := 27
def whnfStep : UInt32 := 28
def afterCore : UInt32 := 29
def memoFull : UInt32 := 30
def coreEnter : UInt32 := 31
def coreStep : UInt32 := 32
def memoCore : UInt32 := 33
def afterProj : UInt32 := 34
def afterAppHead : UInt32 := 35
def afterQuot : UInt32 := 36
def afterRecMajor : UInt32 := 37
def natTry : UInt32 := 38
def nat1 : UInt32 := 39
def nat2a : UInt32 := 40
def nat2b : UInt32 := 41

@[inline] def packFlags (cr cp single : Bool) : UInt32 :=
  (if cr then 1 else 0) ||| (if cp then 2 else 0) ||| (if single then 4 else 0)

@[inline] def finishCore (s : TcState) (top e r flags : UInt32) (fuel : UInt64) : Work.Move :=
  if r == NONE_ID then Work.done s top NONE_ID
  else if (flags &&& 4) != 0 || r == e then Work.done s top r
  else if fuel == 0 then Work.done s top NONE_ID
  else (s, top, {kind := coreStep, fuel := fuel - 1, a := r, b := flags, c := 1})

@[noinline] def unfoldOrDone (v : EnvView) (s : TcState) (top t : UInt32) (fb : Bool)
    (fuel : UInt64) : Work.Move :=
  if !fb then Work.done s top t else
  if fuel == 0 then Work.done s top NONE_ID else
  let (s, x) := unfoldDefinition v s t fuel
  if x == NONE_ID then Work.done s top NONE_ID
  else if x == t then Work.done s top t
  else (s, top, {kind := whnfStep, fuel := fuel - 1, a := x, b := 1})

/-- Fast irreducibility check for whnfCore: returns 0 if may reduce,
1 if definitely in whnfCore normal form, 2 on error/fuel exhaustion. -/
def fastCoreCheck (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : TcState × UInt32 :=
  let (s, t) := inspect v s e
  if t.tag == NONE_ID then (s, 2)
  else if t.tag == ExprTag.mdata || t.tag == ExprTag.letE || t.tag == ExprTag.fvar ||
      t.tag == ExprTag.proj then (s, 0)
  else if t.tag == ExprTag.app then
    let (s, h, len) := spine v s e fuel
    if h == NONE_ID then (s, 2) else
    let (s, ht) := inspect v s h
    if ht.tag != ExprTag.const then (s, 0) else
    let (s, found) := lookupVisible v s ht.a
    match found with
    | none => (s, 1)
    | some d =>
      if d.lparamsLen != ht.c then (s, 1)
      else if d.kind == ConstKind.recursor then (s, 0)
      else if d.kind == ConstKind.quot && ((d.metaA == 2 && len > 5) || (d.metaA == 3 && len > 4)) then (s, 0)
      else (s, 1)
  else (s, 1)

/-- Fast irreducibility check for full whnf: returns 0 if may reduce,
1 if definitely in WHNF, 2 on error/fuel exhaustion. -/
def fastWhnfCheck (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : TcState × UInt32 :=
  let (s, t) := inspect v s e
  if t.tag == NONE_ID then (s, 2)
  else if t.tag == ExprTag.mdata || t.tag == ExprTag.letE || t.tag == ExprTag.fvar ||
      t.tag == ExprTag.proj then (s, 0)
  else if t.tag == ExprTag.const then
    let (s, found) := lookupVisible v s t.a
    match found with
    | none => (s, 1)
    | some d => (s, if d.kind == ConstKind.defn && d.lparamsLen == t.c then 0 else 1)
  else if t.tag == ExprTag.app then
    let (s, h, len) := spine v s e fuel
    if h == NONE_ID then (s, 2) else
    let (s, ht) := inspect v s h
    if ht.tag != ExprTag.const then (s, 0) else
    let (s, found) := lookupVisible v s ht.a
    match found with
    | none => (s, 1)
    | some d =>
      if d.lparamsLen != ht.c then (s, 1)
      else if d.kind == ConstKind.defn || d.kind == ConstKind.recursor then (s, 0)
      else if d.kind == ConstKind.quot && ((d.metaA == 2 && len > 5) || (d.metaA == 3 && len > 4)) then (s, 0)
      else if d.kind == ConstKind.ctor && len == 1 && ht.a == v.readWellKnown WellKnown.Nat_succ then (s, 0)
      else (s, 1)
  else (s, 1)

@[noinline] def enterWhnf (v : EnvView) (s : TcState) (top e : UInt32) (fuel : UInt64) : Work.Move :=
  if e == NONE_ID || fuel == 0 then Work.done s top NONE_ID else
  let (s, st) := fastWhnfCheck v s e fuel
  if st == 1 then Work.done s top e else
  if st == 2 then Work.done s top NONE_ID else
  let (s, hash, hit) := cachedWhnf v s .full e fuel
  if hit != NONE_ID then Work.done s top hit else
  Work.descend s top {kind := memoFull, fuel := 0, a := e, b := hash}
    {kind := whnfStep, fuel := fuel - 1, a := e, b := 0}

@[noinline] def stepWhnf (v : EnvView) (s : TcState) (top e checkCache : UInt32)
    (fuel : UInt64) : Work.Move :=
  if e == NONE_ID || fuel == 0 then Work.done s top NONE_ID else
  let (s, st) := fastWhnfCheck v s e fuel
  if st == 1 then Work.done s top e else
  if st == 2 then Work.done s top NONE_ID else
  let (s, hit) := if checkCache != 0 then
      let (s, _, h) := cachedWhnf v s .full e fuel
      (s, h)
    else (s, NONE_ID)
  if hit != NONE_ID then Work.done s top hit else
  let (s, cst) := fastCoreCheck v s e fuel
  if cst == 2 then Work.done s top NONE_ID else
  if cst == 1 then (s, top, {kind := natTry, fuel := fuel - 1, a := e, b := 1}) else
  Work.descend s top {kind := afterCore, fuel := fuel - 1}
    {kind := coreEnter, fuel := fuel - 1, a := e, b := 0}

@[noinline] def enterCore (v : EnvView) (s : TcState) (top e flags : UInt32)
    (fuel : UInt64) : Work.Move :=
  if e == NONE_ID || fuel == 0 then Work.done s top NONE_ID else
  let (s, cst) := fastCoreCheck v s e fuel
  if cst == 1 then Work.done s top e else
  if cst == 2 then Work.done s top NONE_ID else
  let (s, hash, hit) := cachedWhnf v s .core e fuel
  if hit != NONE_ID then Work.done s top hit else
  let next : Work.Job := {kind := coreStep, fuel := fuel - 1, a := e, b := flags &&& 3, c := 0}
  if (flags &&& 3) != 0 then (s, top, next)
  else Work.descend s top {kind := memoCore, fuel := 0, a := e, b := hash} next

@[noinline] def stepCore (v : EnvView) (s : TcState) (top e flags checkCache : UInt32)
    (fuel : UInt64) : Work.Move :=
  if e == NONE_ID || fuel == 0 then Work.done s top NONE_ID else
  let (s, hit) := if checkCache != 0 then
      let (s, _, h) := cachedWhnf v s .core e fuel
      (s, h)
    else (s, NONE_ID)
  if hit != NONE_ID then Work.done s top hit else
  let (s, t) := inspect v s e
  if t.tag == ExprTag.mdata then finishCore s top e t.a flags fuel
  else if t.tag == ExprTag.letE then
    let (s, r) := inst v s t.d t.c fuel
    finishCore s top e r flags fuel
  else if t.tag == ExprTag.fvar then
    let (s, x) := lookupLocal s t.a true
    if x == NONE_ID then Work.done s top e else finishCore s top e x flags fuel
  else if t.tag == ExprTag.proj then
    let frame : Work.Job := {kind := afterProj, fuel := fuel - 1, a := e, b := flags, c := t.a, d := t.b}
    let next : Work.Job :=
      if (flags &&& 2) != 0 then {kind := coreEnter, fuel := fuel - 1, a := t.c, b := flags &&& 3}
      else {kind := whnfEnter, fuel := fuel - 1, a := t.c}
    Work.descend s top frame next
  else if t.tag == ExprTag.app then
    let (s, h, off, len) := collect v s e fuel
    if h == NONE_ID then Work.done (releaseArgs s off len) top NONE_ID else
    let frame : Work.Job :=
      {kind := afterAppHead, fuel := fuel - 1, a := e, b := flags, c := h, d := off, e := len}
    let next : Work.Job := {kind := coreEnter, fuel := fuel - 1, a := h, b := flags &&& 3}
    Work.descend s top frame next
  else Work.done s top e

@[noinline] def startNat (v : EnvView) (s : TcState) (top e fbFlag : UInt32)
    (fuel : UInt64) : Work.Move :=
  let fb := fbFlag != 0
  if fuel == 0 then Work.done s top NONE_ID else
  let (s, t) := inspect v s e
  if t.tag != ExprTag.app then unfoldOrDone v s top e fb fuel else
  let (s, f) := inspect v s t.a
  let two := f.tag == ExprTag.app
  let (s, h) := inspect v s (if two then f.a else t.a)
  if h.tag != ExprTag.const || h.c != 0 then unfoldOrDone v s top e fb fuel else
  let (s, found) := lookupVisible v s h.a
  match found with
  | none => unfoldOrDone v s top e fb fuel
  | some _ =>
    let size := isConst v h WellKnown.ByteArray_size && s.magicEnabled WellKnown.ByteArray_size
    let byte := byteArrayGet v h && s.magicEnabled WellKnown.ByteArray_getAsNat
    let op := natOp v h.a 15
    let op := if op != NONE_ID && s.magicEnabled op then op else NONE_ID
    if two then
      if !byte && (op == NONE_ID || op == WellKnown.Nat_succ) then unfoldOrDone v s top e fb fuel else
      let frame : Work.Job :=
        {kind := nat2a, fuel := fuel - 1, a := e, b := if byte then 0 else op, c := t.b, d := fbFlag}
      Work.descend s top frame {kind := whnfEnter, fuel := fuel - 1, a := f.b}
    else
      if !size && op != WellKnown.Nat_succ then unfoldOrDone v s top e fb fuel else
      let frame : Work.Job :=
        {kind := nat1, fuel := fuel - 1, a := e, b := if size then 0 else 1, c := fbFlag}
      Work.descend s top frame {kind := whnfEnter, fuel := fuel - 1, a := t.b}

@[noinline] def finishNat1 (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (a : UInt32) : Work.Move :=
  if a == NONE_ID then Work.done s top NONE_ID else
  let e := task.a
  let size := task.b == 0
  let fb := task.c != 0
  let (s, x) := inspect v s a
  if size then
    if x.tag == ExprTag.litByteArray then
      let (s, r) := litSmall s x.b.toUInt64
      Work.done s top r
    else unfoldOrDone v s top e fb task.fuel
  else if isNumeral v x then
    let (s, p) := natValue v s x
    let (s, r) := computeNat v s WellKnown.Nat_succ p 0
    Work.done s top r
  else unfoldOrDone v s top e fb task.fuel

@[noinline] def finishNat2a (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (a : UInt32) : Work.Move :=
  if a == NONE_ID then Work.done s top NONE_ID else
  let e := task.a
  let byte := task.b == 0
  let fb := task.d != 0
  let (s, x) := inspect v s a
  if (if byte then x.tag != ExprTag.litByteArray else !isNumeral v x) then
    unfoldOrDone v s top e fb task.fuel
  else if task.fuel == 0 then Work.done s top NONE_ID
  else
    let frame : Work.Job :=
      {kind := nat2b, fuel := task.fuel - 1, a := e, b := task.b, c := a, d := task.d}
    Work.descend s top frame {kind := whnfEnter, fuel := task.fuel - 1, a := task.c}

@[noinline] def finishNat2b (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (b : UInt32) : Work.Move :=
  if b == NONE_ID then Work.done s top NONE_ID else
  let e := task.a
  let byte := task.b == 0
  let fb := task.d != 0
  let (s, y) := inspect v s b
  if !isNumeral v y then unfoldOrDone v s top e fb task.fuel else
  let (s, x) := inspect v s task.c
  let (s, q) := natValue v s y
  let (s, r) :=
    if byte then
      litSmall s (if q < x.b.toUInt64 then (v.ro.getByte (v.bytePoolOff+x.a.toUInt64+q)).toUInt64 else 0)
    else
      let (s, p) := natValue v s x
      computeNat v s task.b p q
  if r != e || !fb then Work.done s top r else unfoldOrDone v s top e true task.fuel

@[noinline] def finishQuot (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (mk : UInt32) : Work.Move :=
  let e := task.a
  let flags := task.b
  let off := task.c
  let len := task.d
  if mk == NONE_ID then Work.done (releaseArgs s off len) top NONE_ID else
  let (s, h, slen) := spine v s mk task.fuel
  let (s, t) := inspect v s h
  if slen != 3 || t.tag != ExprTag.const then Work.done (releaseArgs s off len) top e else
  let (s, found) := lookupVisible v s t.a
  match found with
  | none => Work.done (releaseArgs s off len) top e
  | some d =>
    if d.kind != ConstKind.quot || d.metaA != 1 then Work.done (releaseArgs s off len) top e else
    let (s, ok) := s.consumeSpec
    if !ok then Work.done (releaseArgs s off len) top NONE_ID else
    let (s, m) := inspect v s mk
    let (s, f) := get s (off+3)
    let (s, r) := app v s f m.b
    let nextOff := task.e
    let (s, r) := apps v s r (off+nextOff) (len-nextOff)
    finishCore (releaseArgs s off len) top e r flags task.fuel

inductive RecPrep where
  | move (m : Work.Move)
  | needAppCtor (s : TcState) (ind d : ConstRec) (head : ExprNode) (obj idx : UInt32) (k : Bool)
  | needRecCtor (s : TcState) (ind d : ConstRec) (head : ExprNode) (m idx : UInt32)

@[noinline] def prepAppHead (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (f : UInt32) (fuel : UInt64) : RecPrep :=
  let e := task.a
  let flags := task.b
  let h := task.c
  let off := task.d
  let len := task.e
  if fuel == 0 || f == NONE_ID then .move (Work.done (releaseArgs s off len) top NONE_ID) else
  let (s, head) := inspect v s f
  if head.tag == ExprTag.lam then
    let (s, r) := beta v s f off len 0 fuel
    .move (finishCore (releaseArgs s off len) top e r flags fuel)
  else if h != f then
    let (s, r) := apps v s f off len
    .move (finishCore (releaseArgs s off len) top e r flags fuel)
  else if head.tag != ExprTag.const then .move (Work.done (releaseArgs s off len) top e)
  else
    let (s, found) := lookupVisible v s head.a
    match found with
    | none => .move (Work.done (releaseArgs s off len) top e)
    | some d =>
      if d.lparamsLen != head.c then .move (Work.done (releaseArgs s off len) top e)
      else if d.kind == ConstKind.quot && ((d.metaA == 2 && len > 5) || (d.metaA == 3 && len > 4)) then
        let majorIdx : UInt32 := if d.metaA == 2 then 5 else 4
        let (s, q) := get s (off+majorIdx)
        let frame : Work.Job :=
          {kind := afterQuot, fuel := fuel - 1, a := e, b := flags, c := off, d := len, e := majorIdx + 1}
        .move (Work.descend s top frame {kind := whnfEnter, fuel := fuel - 1, a := q})
      else if d.kind == ConstKind.recursor then
        if d.extraOff.toUInt64 + 5 > v.numInductAux.toUInt64 then
          .move (Work.done (releaseArgs s off len) top NONE_ID)
        else
          let idx := v.readInductAux (d.extraOff+3)
          let rules := v.readInductAux (d.extraOff+4)
          if idx >= len || rules == 0 then .move (Work.done (releaseArgs s off len) top e)
          else if d.extraOff.toUInt64 + 5 + 3*rules.toUInt64 > v.numInductAux.toUInt64 then
            .move (Work.done (releaseArgs s off len) top NONE_ID)
          else
            let (s, foundInd) := lookupVisible v s d.valExprId
            match foundInd with
            | none => .move (Work.done (releaseArgs s off len) top e)
            | some ind =>
              if ind.kind != ConstKind.induct then .move (Work.done (releaseArgs s off len) top e) else
              let (s, obj) := get s (off+idx)
              let k := hasFlag d InductFlags.isK
              if k || hasFlag ind InductFlags.hasEta then
                .needAppCtor s ind d head obj idx k
              else
                let frame : Work.Job :=
                  {kind := afterRecMajor, fuel := fuel - 1, a := e, b := flags,
                   c := f, d := off, e := len, f := idx}
                let next : Work.Job :=
                  if (flags &&& 1) != 0 then {kind := coreEnter, fuel := fuel - 1, a := obj, b := flags &&& 3}
                  else {kind := whnfEnter, fuel := fuel - 1, a := obj}
                .move (Work.descend s top frame next)
      else .move (Work.done (releaseArgs s off len) top e)

@[noinline] def prepRecMajor (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (m : UInt32) (fuel : UInt64) : RecPrep :=
  let e := task.a
  let flags := task.b
  let f := task.c
  let off := task.d
  let len := task.e
  let idx := task.f
  if fuel == 0 || m == NONE_ID then .move (Work.done (releaseArgs s off len) top NONE_ID) else
  let (s, head) := inspect v s f
  let (s, foundD) := lookupVisible v s head.a
  match foundD with
  | none => .move (Work.done (releaseArgs s off len) top NONE_ID)
  | some d =>
    let (s, foundInd) := lookupVisible v s d.valExprId
    match foundInd with
    | none => .move (Work.done (releaseArgs s off len) top NONE_ID)
    | some ind =>
      let (s, mt) := inspect v s m
      if mt.tag == ExprTag.litNat then
        let (s, m) := natLitToConstructor v s mt
        let (s, r) := applyRule v s ⟨e, head, off, len⟩ d m idx fuel
        .move (finishCore (releaseArgs s off len) top e r flags fuel)
      else if hasFlag ind InductFlags.hasEta then
        .needRecCtor s ind d head m idx
      else
        let (s, r) := applyRule v s ⟨e, head, off, len⟩ d m idx fuel
        .move (finishCore (releaseArgs s off len) top e r flags fuel)

@[noinline] def dispatchPure (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (val : UInt32) (fuel : UInt64) : RecPrep :=
  if task.kind == memoFull then
    let (s, r) := recordWhnf s .full task.b task.a val
    .move (Work.done s top r)
  else if task.kind == memoCore then
    let (s, r) := recordWhnf s .core task.b task.a val
    .move (Work.done s top r)
  else if task.kind == whnfEnter then .move (enterWhnf v s top task.a fuel)
  else if task.kind == whnfStep then .move (stepWhnf v s top task.a task.b fuel)
  else if task.kind == afterCore then
    .move (if val == NONE_ID then Work.done s top NONE_ID else startNat v s top val 1 fuel)
  else if task.kind == natTry then .move (startNat v s top task.a task.b fuel)
  else if task.kind == nat1 then .move (finishNat1 v s top task val)
  else if task.kind == nat2a then .move (finishNat2a v s top task val)
  else if task.kind == nat2b then .move (finishNat2b v s top task val)
  else if task.kind == coreEnter then .move (enterCore v s top task.a task.b fuel)
  else if task.kind == coreStep then .move (stepCore v s top task.a task.b task.c fuel)
  else if task.kind == afterProj then
    if val == NONE_ID then .move (Work.done s top NONE_ID) else
    let (s, r) := projection v s task.a val task.c task.d fuel
    .move (finishCore s top task.a r task.b fuel)
  else if task.kind == afterQuot then .move (finishQuot v s top task val)
  else if task.kind == afterAppHead then prepAppHead v s top task val fuel
  else if task.kind == afterRecMajor then prepRecMajor v s top task val fuel
  else .move (Work.done s NONE_ID NONE_ID)

end Whnf

/- Scoped Cheney copying compaction for local `ExprNode`s allocated above a
`runTc` entry high-water mark `gcBase`. All external `ExprId`s on the caller's
stack have index `< gcBase` and never move; all live roots `>= gcBase` live in
`(job, top, locals[localsBase..])`. Advisory caches in `slab` are invalidated
in O(1) by advancing `consGen` and `cacheGen`. -/
namespace RegionGc

def disabled : UInt64 := 0xffffffffffffffff
def threshold : UInt64 := 4194304 -- 4M nodes = 128 MiB
def memoSoftCap : UInt64 := 524288 * 4 -- 512K nodes = 16 MiB soft cap for Memo.full/unfold

@[noinline] def mark (s : TcState) : TcState × UInt64 × UInt32 :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, disabled, 0)
  | .live arena levels nats =>
    match arena.storage with
    | .exhausted => ({s with storage := .live LocalArena.exhausted levels nats}, disabled, 0)
    | .live w u l slab =>
      let gb := (w.len >>> 2).toUInt32
      let lb := l.len.toUInt32
      let gn := gb + threshold.toUInt32
      let arena := {arena with storage := LocalArena.rejoin w u l slab}
      ({s with storage := .live arena levels nats}, packWords gb lb, gn)

@[inline] def hasA (k : UInt32) : Bool :=
  if k <= 2 then true
  else if k >= 12 && k <= 26 then k != 16
  else if k >= 27 && k <= 41 then k != 29
  else false

@[inline] def hasB (k : UInt32) : Bool :=
  if k >= 12 && k <= 26 then k != 16 else false

@[inline] def hasC (k : UInt32) : Bool :=
  if k >= 5 && k <= 7 then true
  else if k == 35 || k == 37 then true
  else k == 40 || k == 41

@[inline] def hasD (k : UInt32) : Bool :=
  if k == 6 then true else k >= 8 && k <= 11

@[inline] def hasF (k : UInt32) : Bool :=
  if k == 9 || k == 10 then true else k == 21

@[inline] def hasG (k : UInt32) : Bool :=
  k == 9 || k == 10

inductive CopyRes where
  | ok (w : LinU64Vec) (fwd : LinU32Buf) (dst : LinU64Vec) (id : UInt32)
  | fail (w : LinU64Vec)

@[noinline] def CopyRes.okOf (w : LinU64Vec) (fwd : LinU32Buf) (dst : LinU64Vec) (id : UInt32) : CopyRes :=
  .ok w fwd dst id

@[noinline] def CopyRes.failOf (w : LinU64Vec) : CopyRes := .fail w

inductive TraceRes where
  | ok (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf) (dst : LinU64Vec)
  | fail (w : LinU64Vec) (u : LinU32Vec)

@[noinline] def TraceRes.okOf (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf) (dst : LinU64Vec) : TraceRes :=
  .ok w u fwd dst

@[noinline] def TraceRes.failOf (w : LinU64Vec) (u : LinU32Vec) : TraceRes := .fail w u

def copyId (gcBase : UInt64) (w : LinU64Vec) (fwd : LinU32Buf) (dst : LinU64Vec) (id : UInt32) : CopyRes :=
  if id == NONE_ID || id < LOCAL_BIT then .okOf w fwd dst id else
  let idx := (id &&& ID_MASK).toUInt64
  if idx < gcBase then .okOf w fwd dst id else
  let rel := idx - gcBase
  if rel >= fwd.len then .okOf w fwd dst id else
  let entry := fwd.get rel
  if entry != 0 then
    .okOf w fwd dst (LOCAL_BIT ||| (gcBase.toUInt32 + entry - 1))
  else
    let newRel := (dst.len >>> 2).toUInt32
    match LocalArena.ensureWords dst 4 with
    | none => fwd.freeThen (.failOf w)
    | some dst =>
      let p := idx * 4
      let dst := (((dst.push (w.get p)).push (w.get (p + 1))).push (w.get (p + 2))).push (w.get (p + 3))
      let fwd := fwd.set rel (newRel + 1)
      .okOf w fwd dst (LOCAL_BIT ||| (gcBase.toUInt32 + newRel))

def traceOpt (gcBase : UInt64) (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf)
    (dst : LinU64Vec) (cond : Bool) (id : UInt32) : TraceRes :=
  if !cond then .okOf w u fwd dst else
  match copyId gcBase w fwd dst id with
  | .fail w => .failOf w u
  | .ok w fwd dst _ => .okOf w u fwd dst

def traceSlice (gcBase : UInt64) (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf)
    (dst : LinU64Vec) (off fuel : UInt64) : TraceRes :=
  if _h : fuel = 0 then .okOf w u fwd dst else
  if off >= u.len then .okOf w u fwd dst else
  match copyId gcBase w fwd dst (u.get off) with
  | .fail w => .failOf w u
  | .ok w fwd dst _ => traceSlice gcBase w u fwd dst (off + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def traceLocals (gcBase : UInt64) (w : LinU64Vec) (l : LinU32Vec) (fwd : LinU32Buf)
    (dst : LinU64Vec) (off fuel : UInt64) : TraceRes :=
  if _h : fuel = 0 then .okOf w l fwd dst else
  if off + 3 >= l.len then .okOf w l fwd dst else
  match copyId gcBase w fwd dst (l.get (off + 2)) with
  | .fail w => .failOf w l
  | .ok w fwd dst _ =>
    match copyId gcBase w fwd dst (l.get (off + 3)) with
    | .fail w => .failOf w l
    | .ok w fwd dst _ => traceLocals gcBase w l fwd dst (off + 4) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def traceJobSlices (gcBase : UInt64) (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf)
    (dst : LinU64Vec) (k a b c d e : UInt32) : TraceRes :=
  if k == Work.head || k == Work.argument then
    traceSlice gcBase w u fwd dst a.toUInt64 b.toUInt64
  else if k >= Work.telescope && k <= Work.body then
    match traceSlice gcBase w u fwd dst a.toUInt64 e.toUInt64 with
    | .fail w u => .failOf w u
    | .ok w u fwd dst =>
      if c != ExprTag.forallE then
        traceSlice gcBase w u fwd dst (a.toUInt64 + 2 * b.toUInt64) e.toUInt64
      else .okOf w u fwd dst
  else if k == Work.args then
    match traceSlice gcBase w u fwd dst a.toUInt64 c.toUInt64 with
    | .fail w u => .failOf w u
    | .ok w u fwd dst => traceSlice gcBase w u fwd dst b.toUInt64 c.toUInt64
  else if k == Work.binding || k == Work.bindNext then
    traceSlice gcBase w u fwd dst d.toUInt64 e.toUInt64
  else if k == Whnf.afterAppHead || k == Whnf.afterRecMajor then
    traceSlice gcBase w u fwd dst d.toUInt64 e.toUInt64
  else if k == Whnf.afterQuot then
    traceSlice gcBase w u fwd dst c.toUInt64 d.toUInt64
  else .okOf w u fwd dst

def traceFields (gcBase : UInt64) (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf)
    (dst : LinU64Vec) (k a b c d e f g : UInt32) : TraceRes :=
  if k > 41 then fwd.freeThen (dst.freeThen (.failOf w u)) else
  match traceOpt gcBase w u fwd dst (hasA k) a with
  | .fail w u => .failOf w u
  | .ok w u fwd dst =>
    match traceOpt gcBase w u fwd dst (hasB k) b with
    | .fail w u => .failOf w u
    | .ok w u fwd dst =>
      match traceOpt gcBase w u fwd dst (hasC k) c with
      | .fail w u => .failOf w u
      | .ok w u fwd dst =>
        match traceOpt gcBase w u fwd dst (hasD k) d with
        | .fail w u => .failOf w u
        | .ok w u fwd dst =>
          match traceOpt gcBase w u fwd dst (hasF k) f with
          | .fail w u => .failOf w u
          | .ok w u fwd dst =>
            match traceOpt gcBase w u fwd dst (hasG k) g with
            | .fail w u => .failOf w u
            | .ok w u fwd dst =>
              traceJobSlices gcBase w u fwd dst k a b c d e

def traceFrames (gcBase : UInt64) (w : LinU64Vec) (u : LinU32Vec) (fwd : LinU32Buf)
    (dst : LinU64Vec) (ptr : UInt32) (fuel : UInt64) : TraceRes :=
  if ptr == NONE_ID then .okOf w u fwd dst else
  if _h : fuel = 0 then fwd.freeThen (dst.freeThen (.failOf w u)) else
  let pos := ptr.toUInt64
  if pos + 10 >= u.len then fwd.freeThen (dst.freeThen (.failOf w u)) else
  let prev := u.get pos
  let k := u.get (pos + 1)
  let a := u.get (pos + 4)
  let b := u.get (pos + 5)
  let c := u.get (pos + 6)
  let d := u.get (pos + 7)
  let e := u.get (pos + 8)
  let f := u.get (pos + 9)
  let g := u.get (pos + 10)
  match traceFields gcBase w u fwd dst k a b c d e f g with
  | .fail w u => .failOf w u
  | .ok w u fwd dst => traceFrames gcBase w u fwd dst prev (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def scanNode (gcBase : UInt64) (w : LinU64Vec) (fwd : LinU32Buf) (dst : LinU64Vec)
    (scan : UInt64) : CopyRes :=
  let x := dst.get (scan + 1)
  let y := dst.get (scan + 2)
  let z := dst.get (scan + 3)
  let tag := x.toUInt32
  let a := highWord x
  let b := y.toUInt32
  let c := highWord y
  let d := z.toUInt32
  let e := highWord z
  if tag == ExprTag.app then
    match copyId gcBase w fwd dst a with
    | .fail w => .failOf w
    | .ok w fwd dst a' =>
      match copyId gcBase w fwd dst b with
      | .fail w => .failOf w
      | .ok w fwd dst b' =>
        let dst := (dst.set (scan + 1) (packWords tag a')).set (scan + 2) (packWords b' c)
        .okOf w fwd dst 0
  else if tag == ExprTag.lam || tag == ExprTag.forallE then
    match copyId gcBase w fwd dst c with
    | .fail w => .failOf w
    | .ok w fwd dst c' =>
      match copyId gcBase w fwd dst d with
      | .fail w => .failOf w
      | .ok w fwd dst d' =>
        let dst := (dst.set (scan + 2) (packWords b c')).set (scan + 3) (packWords d' e)
        .okOf w fwd dst 0
  else if tag == ExprTag.letE then
    match copyId gcBase w fwd dst b with
    | .fail w => .failOf w
    | .ok w fwd dst b' =>
      match copyId gcBase w fwd dst c with
      | .fail w => .failOf w
      | .ok w fwd dst c' =>
        match copyId gcBase w fwd dst d with
        | .fail w => .failOf w
        | .ok w fwd dst d' =>
          let dst := (dst.set (scan + 2) (packWords b' c')).set (scan + 3) (packWords d' e)
          .okOf w fwd dst 0
  else if tag == ExprTag.mdata then
    match copyId gcBase w fwd dst a with
    | .fail w => .failOf w
    | .ok w fwd dst a' =>
      let dst := dst.set (scan + 1) (packWords tag a')
      .okOf w fwd dst 0
  else if tag == ExprTag.proj then
    match copyId gcBase w fwd dst c with
    | .fail w => .failOf w
    | .ok w fwd dst c' =>
      let dst := dst.set (scan + 2) (packWords b c')
      .okOf w fwd dst 0
  else .okOf w fwd dst 0

def cheney (gcBase : UInt64) (w : LinU64Vec) (fwd : LinU32Buf) (dst : LinU64Vec)
    (scan fuel : UInt64) : CopyRes :=
  if scan >= dst.len then .okOf w fwd dst 0 else
  if _h : fuel = 0 then fwd.freeThen (dst.freeThen (.failOf w)) else
  match scanNode gcBase w fwd dst scan with
  | .fail w => .failOf w
  | .ok w fwd dst _ => cheney gcBase w fwd dst (scan + 4) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

@[inline] def remapOne (gcBase : UInt64) (fwd : LinU32Buf) (cond : Bool) (id : UInt32) :
    LinU32Buf × UInt32 :=
  if !cond || id == NONE_ID || id < LOCAL_BIT then (fwd, id) else
  let idx := (id &&& ID_MASK).toUInt64
  if idx < gcBase then (fwd, id) else
  let rel := idx - gcBase
  if rel >= fwd.len then (fwd, id) else
  let entry := fwd.get rel
  (fwd, if entry == 0 then id else LOCAL_BIT ||| (gcBase.toUInt32 + entry - 1))

def remapSlice (gcBase : UInt64) (fwd : LinU32Buf) (u : LinU32Vec) (off fuel : UInt64) :
    LinU32Buf × LinU32Vec :=
  if _h : fuel = 0 then (fwd, u) else
  if off >= u.len then (fwd, u) else
  let (fwd, id') := remapOne gcBase fwd true (u.get off)
  remapSlice gcBase fwd (u.set off id') (off + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

@[noinline] def pairBU (fwd : LinU32Buf) (u : LinU32Vec) : LinU32Buf × LinU32Vec := (fwd, u)

def remapJobSlices (gcBase : UInt64) (fwd : LinU32Buf) (u : LinU32Vec)
    (k a b c d e : UInt32) : LinU32Buf × LinU32Vec :=
  if k == Work.head || k == Work.argument then
    remapSlice gcBase fwd u a.toUInt64 b.toUInt64
  else if k >= Work.telescope && k <= Work.body then
    let (fwd, u) := remapSlice gcBase fwd u a.toUInt64 e.toUInt64
    if c != ExprTag.forallE then
      remapSlice gcBase fwd u (a.toUInt64 + 2 * b.toUInt64) e.toUInt64
    else pairBU fwd u
  else if k == Work.args then
    let (fwd, u) := remapSlice gcBase fwd u a.toUInt64 c.toUInt64
    remapSlice gcBase fwd u b.toUInt64 c.toUInt64
  else if k == Work.binding || k == Work.bindNext then
    remapSlice gcBase fwd u d.toUInt64 e.toUInt64
  else if k == Whnf.afterAppHead || k == Whnf.afterRecMajor then
    remapSlice gcBase fwd u d.toUInt64 e.toUInt64
  else if k == Whnf.afterQuot then
    remapSlice gcBase fwd u c.toUInt64 d.toUInt64
  else pairBU fwd u

def remapJob (gcBase : UInt64) (fwd : LinU32Buf) (u : LinU32Vec) (j : Work.Job) :
    LinU32Buf × LinU32Vec × Work.Job :=
  let k := j.kind
  let (fwd, a) := remapOne gcBase fwd (hasA k) j.a
  let (fwd, b) := remapOne gcBase fwd (hasB k) j.b
  let (fwd, c) := remapOne gcBase fwd (hasC k) j.c
  let (fwd, d) := remapOne gcBase fwd (hasD k) j.d
  let (fwd, f) := remapOne gcBase fwd (hasF k) j.f
  let (fwd, g) := remapOne gcBase fwd (hasG k) j.g
  let (fwd, u) := remapJobSlices gcBase fwd u k j.a j.b j.c j.d j.e
  (fwd, u, {j with a, b, c, d, f, g})

def remapFrames (gcBase : UInt64) (fwd : LinU32Buf) (u : LinU32Vec) (ptr : UInt32)
    (fuel : UInt64) : LinU32Buf × LinU32Vec :=
  if ptr == NONE_ID then (fwd, u) else
  if _h : fuel = 0 then (fwd, u) else
  let pos := ptr.toUInt64
  if pos + 10 >= u.len then (fwd, u) else
  let prev := u.get pos
  let k := u.get (pos + 1)
  let a0 := u.get (pos + 4)
  let b0 := u.get (pos + 5)
  let c0 := u.get (pos + 6)
  let d0 := u.get (pos + 7)
  let e0 := u.get (pos + 8)
  let f0 := u.get (pos + 9)
  let g0 := u.get (pos + 10)
  let (fwd, a) := remapOne gcBase fwd (hasA k) a0
  let (fwd, b) := remapOne gcBase fwd (hasB k) b0
  let (fwd, c) := remapOne gcBase fwd (hasC k) c0
  let (fwd, d) := remapOne gcBase fwd (hasD k) d0
  let (fwd, f) := remapOne gcBase fwd (hasF k) f0
  let (fwd, g) := remapOne gcBase fwd (hasG k) g0
  let u := (((((u.set (pos + 4) a).set (pos + 5) b).set (pos + 6) c).set (pos + 7) d).set (pos + 9) f).set (pos + 10) g
  let (fwd, u) := remapJobSlices gcBase fwd u k a0 b0 c0 d0 e0
  remapFrames gcBase fwd u prev (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def remapLocals (gcBase : UInt64) (fwd : LinU32Buf) (l : LinU32Vec) (off fuel : UInt64) :
    LinU32Buf × LinU32Vec :=
  if _h : fuel = 0 then (fwd, l) else
  if off + 3 >= l.len then (fwd, l) else
  let (fwd, ty) := remapOne gcBase fwd true (l.get (off + 2))
  let (fwd, val) := remapOne gcBase fwd true (l.get (off + 3))
  remapLocals gcBase fwd ((l.set (off + 2) ty).set (off + 3) val) (off + 4) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def copyBack (w dst : LinU64Vec) (dstOff srcOff fuel : UInt64) : LinU64Vec × LinU64Vec :=
  if _h : fuel = 0 then (w, dst) else
  copyBack (w.set dstOff (dst.get srcOff)) dst (dstOff + 1) (srcOff + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

inductive SlabTraceRes where
  | ok (w : LinU64Vec) (slab : LinU64Buf) (fwd : LinU32Buf) (dst : LinU64Vec)
  | fail (w : LinU64Vec) (slab : LinU64Buf)

@[noinline] def SlabTraceRes.okOf (w : LinU64Vec) (slab : LinU64Buf) (fwd : LinU32Buf)
    (dst : LinU64Vec) : SlabTraceRes :=
  .ok w slab fwd dst

@[noinline] def SlabTraceRes.failOf (w : LinU64Vec) (slab : LinU64Buf) : SlabTraceRes :=
  .fail w slab

def traceSlabMemo (gcBase : UInt64) (w : LinU64Vec) (slab : LinU64Buf) (fwd : LinU32Buf)
    (dst : LinU64Vec) (oldMg : UInt32) (table : UInt64) (i fuel nNew : UInt64) : SlabTraceRes :=
  if _h : fuel = 0 then .okOf w slab fwd dst else
  if dst.len >= memoSoftCap then .okOf w slab fwd dst else
  let p := 2 * Arena.cacheN * table + 2 * i
  let k := slab.get p
  if highWord k != oldMg then traceSlabMemo gcBase w slab fwd dst oldMg table (i + 1) (fuel - 1) nNew else
  let val := slab.get (p + 1)
  let e := if table == 3 then highWord val else k.toUInt32
  let r := val.toUInt32
  if table == 3 && e == r then traceSlabMemo gcBase w slab fwd dst oldMg table (i + 1) (fuel - 1) nNew else
  let scan0 := dst.len
  match copyId gcBase w fwd dst e with
  | .fail w => .failOf w slab
  | .ok w fwd dst _ =>
    match copyId gcBase w fwd dst r with
    | .fail w => .failOf w slab
    | .ok w fwd dst _ =>
      match cheney gcBase w fwd dst scan0 (nNew + 1) with
      | .fail w => .failOf w slab
      | .ok w fwd dst _ => traceSlabMemo gcBase w slab fwd dst oldMg table (i + 1) (fuel - 1) nNew
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

@[inline] def isLive (gcBase : UInt64) (fwd : LinU32Buf) (id : UInt32) : LinU32Buf × Bool :=
  if id == NONE_ID || id < LOCAL_BIT then (fwd, true) else
  let idx := (id &&& ID_MASK).toUInt64
  if idx < gcBase then (fwd, true) else
  let rel := idx - gcBase
  (fwd, rel < fwd.len && fwd.get rel != 0)

def remapSlabMemo (gcBase : UInt64) (fwd : LinU32Buf) (slab : LinU64Buf)
    (oldMg newMg : UInt32) (table i fuel : UInt64) : LinU32Buf × LinU64Buf :=
  if _h : fuel = 0 then (fwd, slab) else
  let p := 2 * Arena.cacheN * table + 2 * i
  let k := slab.get p
  if highWord k != oldMg then remapSlabMemo gcBase fwd slab oldMg newMg table (i + 1) (fuel - 1) else
  let val := slab.get (p + 1)
  let e := if table == 3 then highWord val else k.toUInt32
  let r := val.toUInt32
  let (fwd, liveE) := isLive gcBase fwd e
  let (fwd, liveR) := isLive gcBase fwd r
  if !liveE || !liveR then remapSlabMemo gcBase fwd slab oldMg newMg table (i + 1) (fuel - 1) else
  let (fwd, e') := remapOne gcBase fwd true e
  let (fwd, r') := remapOne gcBase fwd true r
  let nk := packWords (if table == 3 then k.toUInt32 else e') newMg
  let nv := if table == 3 then packWords r' e' else r'.toUInt64
  let (slab, slot) := Arena.mapSlot slab table nk
  let slab := (slab.set slot nk).set (slot + 1) nv
  remapSlabMemo gcBase fwd slab oldMg newMg table (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def reseedCons (gcBase : UInt64) (dst : LinU64Vec) (slab : LinU64Buf) (cg : UInt32)
    (idx fuel : UInt64) : LinU64Vec × LinU64Buf :=
  if _h : fuel = 0 then (dst, slab) else
  let p := idx * 4
  let hdr := dst.get p
  let x := dst.get (p + 1)
  let y := dst.get (p + 2)
  let tag := x.toUInt32
  let b := y.toUInt32
  let slab :=
    if !(tag == ExprTag.const && b >= LOCAL_BIT) then
      let slot := Arena.consBase + ((hdr.toUInt32 ^^^ (tag * 0x9e3779b1)).toUInt64 &&& (Arena.consN - 1))
      slab.set slot (packWords (gcBase.toUInt32 + idx.toUInt32) cg)
    else slab
  reseedCons gcBase dst slab cg (idx + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

@[noinline] def maybeCompact (s : TcState) (top : UInt32) (job : Work.Job)
    (gcMarks : UInt64) (gcNext : UInt32) : TcState × Work.Job × UInt32 :=
  let gcBase := gcMarks.toUInt32.toUInt64
  let localsBase := (highWord gcMarks).toUInt64
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, job, gcNext)
  | .live arena levels nats =>
    match arena.storage with
    | .exhausted => ({s with storage := .live LocalArena.exhausted levels nats}, job, gcNext)
    | .live w u l slab =>
      let curNodes := w.len >>> 2
      if curNodes < gcNext.toUInt64 || curNodes <= gcBase then
        let arena := {arena with storage := LocalArena.rejoin w u l slab}
        ({s with storage := .live arena levels nats}, job, gcNext)
      else
        let nNew := curNodes - gcBase
        match LinU32Buf.allocTag 50 nNew with
        | none =>
          let arena := {arena with storage := LocalArena.rejoin w u l slab}
          ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
        | some fwd =>
          match LinU64Vec.allocTag 51 (65536 * 4) with
          | none =>
            let arena := {arena with storage := LocalArena.rejoin w u l slab}
            fwd.freeThen ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
          | some dst =>
            -- Phase 1: trace all hard roots (job, stack frames, locals[localsBase..]) read-only on w/u/l
            match traceFields gcBase w u fwd dst job.kind job.a job.b job.c job.d job.e job.f job.g with
            | .fail w u =>
              let arena := {arena with storage := LocalArena.rejoin w u l slab}
              ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
            | .ok w u fwd dst =>
              let frameFuel := u.len / 11 + 1
              match traceFrames gcBase w u fwd dst top frameFuel with
              | .fail w u =>
                let arena := {arena with storage := LocalArena.rejoin w u l slab}
                ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
              | .ok w u fwd dst =>
                let locFuel := if l.len > localsBase then (l.len - localsBase) >>> 2 else 0
                match traceLocals gcBase w l fwd dst localsBase locFuel with
                | .fail w l =>
                  let arena := {arena with storage := LocalArena.rejoin w u l slab}
                  ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
                | .ok w l fwd dst =>
                  -- Phase 2a: Cheney BFS over hard roots
                  match cheney gcBase w fwd dst 0 (nNew + 1) with
                  | .fail w =>
                    let arena := {arena with storage := LocalArena.rejoin w u l slab}
                    ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
                  | .ok w fwd dst _ =>
                    -- Phase 2b: soft-root retention for Memo.full (table 3, e != r) and Memo.unfold (table 4)
                    let oldMg := arena.cacheGen
                    let oldCg := arena.consGen
                    let keepMemo := oldMg + 1 != 0 && oldCg + 1 != 0
                    let softRes : SlabTraceRes :=
                      if keepMemo then
                        match traceSlabMemo gcBase w slab fwd dst oldMg 3 0 Arena.cacheN nNew with
                        | .fail w slab => SlabTraceRes.failOf w slab
                        | .ok w slab fwd dst =>
                          traceSlabMemo gcBase w slab fwd dst oldMg 4 0 Arena.cacheN nNew
                      else SlabTraceRes.okOf w slab fwd dst
                    match softRes with
                    | .fail w slab =>
                      let arena := {arena with storage := LocalArena.rejoin w u l slab}
                      ({s with storage := .live arena levels nats}, job, (curNodes + threshold).toUInt32)
                    | .ok w slab fwd dst =>
                      -- Phase 3: infallible commit
                      let liveWords := dst.len
                      let liveNodes := liveWords >>> 2
                      let (w, dst) := copyBack w dst (gcBase * 4) 0 liveWords
                      let w := w.truncate (gcBase * 4 + liveWords)
                      let (fwd, u, job') := remapJob gcBase fwd u job
                      let (fwd, u) := remapFrames gcBase fwd u top frameFuel
                      let (fwd, l) := remapLocals gcBase fwd l localsBase locFuel
                      let (fwd, dst, slab, cg, mg) :=
                        if keepMemo then
                          let cg := oldCg + 1
                          let mg := oldMg + 1
                          let (fwd, slab) := remapSlabMemo gcBase fwd slab oldMg mg 3 0 Arena.cacheN
                          let (fwd, slab) := remapSlabMemo gcBase fwd slab oldMg mg 4 0 Arena.cacheN
                          let (dst, slab) := reseedCons gcBase dst slab cg 0 liveNodes
                          (fwd, dst, slab, cg, mg)
                        else
                          let (slab, cg) := LocalArena.advance slab oldCg
                          let (slab, mg) := LocalArena.advance slab oldMg
                          (fwd, dst, slab, cg, mg)
                      let arena := {arena with storage := LocalArena.rejoin w u l slab, consCache := packWords cg mg}
                      let nextGap := if liveNodes > threshold then liveNodes else threshold
                      let nextLimit := (gcBase + liveNodes + nextGap).toUInt32
                      fwd.freeThen (dst.freeThen ({s with storage := .live arena levels nats}, job', nextLimit))

end RegionGc

set_option wf.preprocess false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in

mutual

def runTc (v : EnvView) (s : TcState) (top : UInt32) (job : Work.Job) (only : Bool)
    (bound steps gcMarks : UInt64) (gcNext : UInt32) : Result :=
  if _hs : steps = 0 then (s, NONE_ID) else
  let up := job.kind == Work.returned
  if up && top == NONE_ID then (s, job.a) else
  if gcMarks != RegionGc.disabled && !s.inSpec && (steps &&& 16383) == 0 then
    let (s, job, gcNext) := RegionGc.maybeCompact s top job gcMarks gcNext
    runTc v s top job only bound (steps-1) gcMarks gcNext
  else
  let (s, top, task) := if up then Work.pop s top else (s, top, job)
  if _hle : task.fuel ≤ bound then
    let (s, top, next) :=
      if !up && s.inSpec && s.specHit then
        Work.done s top (if task.kind >= Work.equal && task.kind < Whnf.whnfEnter then 0 else NONE_ID)
      else if task.kind >= Whnf.whnfEnter then stepWhnf v s top task job.a task.fuel
      else if task.kind == Work.returned then Work.done s NONE_ID NONE_ID
      else if task.kind == Work.memo then
        let (s, ty) := record s (if only then Memo.inferOnly else Memo.inferChecked) task.a job.a
        Work.done s top ty
      else if task.kind == Work.release then Work.done (releaseArgs s task.a task.b) top job.a
      else if task.kind == Work.scope then Work.done (restore s (packWords task.a task.b)) top job.a
      else if task.kind == Work.infer then Work.enterInfer v s top task.a only task.fuel
      else if task.kind == Work.telescope then Work.enterTel v s top task only
      else if task.kind == Work.projection then
        let node := {invalid with tag := ExprTag.proj, a := task.a, b := task.b, c := task.c}
        let (s, ty) := finishProj v s node job.a task.fuel
        Work.done s top ty
      else if task.kind == Work.head then
        if only then
          let (s, ty) := pendingSpine v s job.a task.a task.b 0 task.fuel
          Work.done s top ty
        else checkSpine v s top (if up then job.a else task.c) task.a task.b task.fuel
      else if task.kind == Work.argument then finishArg v s top task job.a task.fuel
      else if task.kind < Work.equal then finishTel v s top task job.a task.fuel
      else if task.kind == Work.core || task.kind == Work.delta then
        if task.fuel < 2 then Work.done s top 0 else
        let (s, top, next) := Work.quick v s top task.a task.b (task.fuel-2)
        if next.kind == Work.unknown then
          (s, top, {task with kind := Work.unknown, fuel := task.fuel-1, c := task.kind})
        else Work.move s top next
      else if task.kind == Work.unknown then
        if task.c == Work.core then
          let (s, step) := coreAfterQuick v s task.a task.b task.fuel
          Work.continueEq s top task.fuel step
        else
          let (s, step) := deltaAfterQuick v s task.a task.b task.fuel
          match step with
          | some step => Work.continueEq s top task.fuel step
          | none => (s, top, {task with kind := Work.deltaPair, fuel := task.fuel-1})
      else if task.kind == Work.deltaPair then enterDelta v s top task.a task.b task.fuel
      else if task.kind == Work.heads then enterHeads v s top task.a task.b task.fuel
      else if task.kind == Work.reduced then enterReduced v s top task.a task.b task.fuel
      else if task.kind == Work.fallback then
        if job.a == 1 then Work.done s top 1 else
        let (s, ok) := compareEta v s task.a task.b task.fuel
        Work.verdict s top ok
      else if task.kind == Work.unfold then
        if job.a == 1 then Work.done s top 1 else
        let rank := packWords task.c task.d
        let (s, step) := unfoldPair v s task.a task.b rank rank task.fuel
        Work.continueEq s top (task.fuel+3) step
      else Work.eqSimple v s top task (!up || job.a == 1)
    runTc v s top next only bound (steps-1) gcMarks gcNext
  else (s, NONE_ID)
termination_by (bound.toNat, steps.toNat+1)
decreasing_by
  all_goals first | exact Work.below _hle | exact Prod.Lex.right _ (Nat.succ_lt_succ (pred64_lt _hs))

/-- Inference-only mode assumes a well-typed input. In checking mode
every binder is validated before its entry becomes visible. -/
def inferType (v : EnvView) (s : TcState) (e : UInt32) (inferOnly : Bool) (fuel : UInt64) : Result :=
  let (s, gm, gn) := RegionGc.mark s
  runTc v s NONE_ID (Work.inferJob e fuel) inferOnly fuel Arena.walkSteps gm gn
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def inferNode (v : EnvView) (s : TcState) (e : UInt32) (t : ExprNode) (only : Bool) (fuel : UInt64) : Result :=
  let (s, top, next) := Work.enterNode v s NONE_ID e t only fuel
  runTc v s top next only fuel Arena.walkSteps RegionGc.disabled 0

@[noinline] def checkSpine (v : EnvView) (s : TcState) (top ty off len : UInt32) (fuel : UInt64) : Work.Move :=
  if ty == NONE_ID || len == 0 then Work.done s top ty else
  if _hf : fuel = 0 then Work.done s top NONE_ID else
  let (s, pi) := ensurePi v s ty (fuel-1)
  if pi == NONE_ID then Work.done s top NONE_ID else
  let (s, arg) := get s off
  Work.descend s top {kind := Work.argument, fuel, a := off, b := len, c := pi, d := arg}
    (Work.inferJob arg (fuel-1))
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

@[noinline] def finishArg (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job) (ty : UInt32)
    (fuel : UInt64) : Work.Move :=
  if _hf : fuel = 0 then Work.done s top NONE_ID else
  if ty == NONE_ID then Work.done s top NONE_ID else
  let (s, pi) := inspect v s task.c
  let (s, eager) := eagerArg v s task.d fuel
  let old := s.eagerReduce
  let (s, ok) := isDefEq v (s.setEager (old || eager)) ty pi.c (fuel-1)
  let s := s.setEager old
  if !ok then Work.done s top NONE_ID else
  let (s, next) := inst v s pi.d task.d fuel
  (s, top, {kind := Work.head, fuel := fuel-1, a := task.a+1, b := task.b-1, c := next})
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def pendingSpine (v : EnvView) (s : TcState) (ty off len pending : UInt32)
    (fuel : UInt64) : Result :=
  if ty == NONE_ID then (s, NONE_ID) else
  if pending == len then instMany v s ty off pending fuel else
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, t) := inspect v s ty
  if t.tag == ExprTag.forallE then pendingSpine v s t.d off len (pending+1) (fuel-1) else
  let (s, ty) := instMany v s ty off pending fuel
  let (s, pi) := ensurePi v s ty (fuel-1)
  if pi == NONE_ID then (s, NONE_ID) else
  let (s, p) := inspect v s pi
  pendingSpine v s p.d (off+pending) (len-pending) 1 (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def inferSpine (v : EnvView) (s : TcState) (ty off len pending : UInt32) (only : Bool)
    (fuel : UInt64) : Result :=
  if only then pendingSpine v s ty off len pending fuel else
  runTc v s NONE_ID {kind := Work.head, fuel, a := off, b := len, c := ty} false fuel Arena.walkSteps RegionGc.disabled 0

def ensureSort (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, r) := whnf v s e (fuel-1)
  let (s, t) := inspect v s r
  (s, if t.tag == ExprTag.sort then r else NONE_ID)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def ensurePi (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, r) := whnf v s e (fuel-1)
  let (s, t) := inspect v s r
  (s, if t.tag == ExprTag.forallE then r else NONE_ID)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def typeLevel (v : EnvView) (s : TcState) (e : UInt32) (only : Bool) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, ty) := inferType v s e only (fuel-1)
  let (s, r) := ensureSort v s ty (fuel-1)
  let (s, t) := inspect v s r
  (s, if r == NONE_ID then NONE_ID else t.a)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def isProp (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  let (s, u) := typeLevel v s e true (fuel-1)
  equiv v s u 0
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def binderLevel (v : EnvView) (s : TcState) (ty val tag : UInt32) (only : Bool) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  if only && tag != ExprTag.forallE then (s, 0) else
  let (s, u) := typeLevel v s ty only (fuel-1)
  if u == NONE_ID || tag != ExprTag.letE then result s u else
  let (s, vt) := inferType v s val false (fuel-1)
  let (s, ok) := isDefEq v s vt ty (fuel-1)
  (s, if ok then u else NONE_ID)

def inferTelescope (v : EnvView) (s : TcState) (tel : Telescope) (e i : UInt32) (only : Bool) (fuel : UInt64) : Result :=
  runTc v s NONE_ID (Work.telJob Work.telescope fuel tel e i) only fuel Arena.walkSteps RegionGc.disabled 0

@[noinline] def finishTel (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job) (res : UInt32)
    (fuel : UInt64) : Work.Move :=
  if _hf : fuel = 0 then Work.done s top NONE_ID else
  let tel : Telescope := ⟨task.a, task.b, task.c⟩
  if task.kind == Work.value then
    let (s, ok) := isDefEq v s res task.f (fuel-1)
    if !ok then Work.done s top NONE_ID else
    Work.openBinder v s top tel task.d task.e task.f task.g 0 (fuel+1)
  else if task.kind == Work.domain || tel.tag == ExprTag.forallE then
    let (s, sort) := ensureSort v s res (fuel-1)
    let (s, node) := inspect v s sort
    if sort == NONE_ID || node.a == NONE_ID then Work.done s top NONE_ID else
    if task.kind == Work.body then
      let (s, ty) := foldPi v s (tel.off+2*tel.size) node.a tel.size.toUInt64
      Work.done s top ty
    else if tel.tag == ExprTag.letE then
      Work.descend s top {task with kind := Work.value, fuel := fuel+1} (Work.inferJob task.g fuel)
    else Work.openBinder v s top tel task.d task.e task.f task.g node.a (fuel+2)
  else
    if res == NONE_ID then Work.done s top NONE_ID else
    let (s, ty) := cheapBeta v s res fuel
    let (s, closed) := closeMany v s ty (tel.off+tel.size) tel.size fuel
    let (s, ty) := wrapBinders v s tel closed tel.size.toUInt64
    Work.done s top ty
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def inferProj (v : EnvView) (s : TcState) (t : ExprNode) (only : Bool) (fuel : UInt64) : Result :=
  if fuel == 0 then (s, NONE_ID) else
  let (s, ty) := inferType v s t.c only (fuel-1)
  finishProj v s t ty fuel

@[noinline] def finishProj (v : EnvView) (s : TcState) (t : ExprNode) (ty : UInt32) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, ty) := whnf v s ty (fuel-1)
  let (s, h, off, len) := collect v s ty fuel
  let (s, head) := inspect v s h
  if head.tag != ExprTag.const || head.a != t.a then (s, NONE_ID) else
  let (s, found) := lookupVisible v s t.a
  match found with
  | none => (s, NONE_ID)
  | some d =>
    if !hasFlag d InductFlags.hasProjections || d.metaB != len || d.metaA != 0 then (s, NONE_ID) else
    let (s, cfound) := ctorOf v s d
    match cfound with
    | none => (s, NONE_ID)
    | some c =>
      if t.b >= c.metaA then (s, NONE_ID) else
      let (s, r) := specialize v s c head c.typeExprId fuel
      let (s, r) := applyParams v s r off len (fuel-1)
      projectType v s r t 0 (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def applyParams (v : EnvView) (s : TcState) (ty off len : UInt32) (fuel : UInt64) : Result :=
  if len == 0 then (s, ty) else
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, pi) := ensurePi v s ty (fuel-1)
  if pi == NONE_ID then (s, NONE_ID) else
  let (s, t) := inspect v s pi
  let (s, x) := get s off
  let (s, r) := inst v s t.d x fuel
  applyParams v s r (off+1) (len-1) (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def projectType (v : EnvView) (s : TcState) (ty : UInt32) (p : ExprNode) (i : UInt32)
    (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, pi) := ensurePi v s ty (fuel-1)
  if pi == NONE_ID then (s, NONE_ID) else
  let (s, t) := inspect v s pi
  if i == p.b then (s, t.c) else
  let (s, b) := inspect v s t.d
  if !hdrHasLooseBVars b.hdr then projectType v s t.d p (i+1) (fuel-1) else
  let (s, x) := proj v s p.a i p.c
  let (s, r) := inst v s t.d x fuel
  projectType v s r p (i+1) (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))


@[noinline] def stepWhnf (v : EnvView) (s : TcState) (top : UInt32) (task : Work.Job)
    (val : UInt32) (fuel : UInt64) : Work.Move :=
  if task.kind == Whnf.memoFull then
    let (s, r) := recordWhnf s .full task.b task.a val
    Work.done s top r
  else if task.kind == Whnf.memoCore then
    let (s, r) := recordWhnf s .core task.b task.a val
    Work.done s top r
  else if _hf : fuel = 0 then
    if task.kind == Whnf.afterAppHead || task.kind == Whnf.afterRecMajor then
      Work.done (releaseArgs s task.d task.e) top NONE_ID
    else if task.kind == Whnf.afterQuot then
      Work.done (releaseArgs s task.c task.d) top NONE_ID
    else Work.done s top NONE_ID
  else
  match Whnf.dispatchPure v s top task val fuel with
  | .move m => m
  | .needAppCtor s ind d head obj idx k =>
    let cr := (task.b &&& 1) != 0
    let cp := (task.b &&& 2) != 0
    let (s, m) := toConstructor v s ind obj k cr cp (fuel - 1)
    if m != obj then
      let (s, r) := applyRule v s ⟨task.a, head, task.d, task.e⟩ d m idx fuel
      Whnf.finishCore (releaseArgs s task.d task.e) top task.a r task.b fuel
    else
      let frame : Work.Job :=
        {kind := Whnf.afterRecMajor, fuel := fuel - 1, a := task.a, b := task.b,
         c := val, d := task.d, e := task.e, f := idx}
      let next : Work.Job :=
        if cr then {kind := Whnf.coreEnter, fuel := fuel - 1, a := obj, b := task.b &&& 3}
        else {kind := Whnf.whnfEnter, fuel := fuel - 1, a := obj}
      Work.descend s top frame next
  | .needRecCtor s ind d head m idx =>
    let cr := (task.b &&& 1) != 0
    let cp := (task.b &&& 2) != 0
    let (s, m) := toConstructor v s ind m false cr cp (fuel - 1)
    let (s, r) := applyRule v s ⟨task.a, head, task.d, task.e⟩ d m idx fuel
    Whnf.finishCore (releaseArgs s task.d task.e) top task.a r task.b fuel
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def whnf (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  let (s, gm, gn) := RegionGc.mark s
  runTc v s NONE_ID {kind := Whnf.whnfEnter, fuel, a := e} false fuel Arena.walkSteps gm gn
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def reduceNat (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  let (s, gm, gn) := RegionGc.mark s
  runTc v s NONE_ID {kind := Whnf.natTry, fuel, a := e, b := 0} false fuel Arena.walkSteps gm gn
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def whnfCore (v : EnvView) (s : TcState) (e : UInt32) (cheapRec cheapProj : Bool) (fuel : UInt64) : Result :=
  let (s, gm, gn) := RegionGc.mark s
  runTc v s NONE_ID {kind := Whnf.coreEnter, fuel, a := e, b := Whnf.packFlags cheapRec cheapProj false}
    false fuel Arena.walkSteps gm gn
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def coreStep (v : EnvView) (s : TcState) (e : UInt32) (cr cp : Bool) (fuel : UInt64) : Result :=
  runTc v s NONE_ID {kind := Whnf.coreStep, fuel, a := e, b := Whnf.packFlags cr cp true, c := 0}
    false fuel Arena.walkSteps RegionGc.disabled 0
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def premise (v : EnvView) (s : TcState) (e : UInt32) (cheap cr cp : Bool) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  if cheap then whnfCore v s e cr cp (fuel-1) else whnf v s e (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def toConstructor (v : EnvView) (s : TcState) (d : ConstRec) (e : UInt32) (k cr cp : Bool) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  if !k && !hasFlag d InductFlags.hasEta then (s, e) else
  let (s, h, _) := spine v s e fuel
  let (s, t) := inspect v s h
  let (s, ctor) := if t.tag == ExprTag.const then
      let (s, found) := lookupVisible v s t.a
      match found with
      | none => (s, false)
      | some c => (s, c.kind == ConstKind.ctor)
    else (s, false)
  if !k && ctor then (s, e) else
  let (s, ty) := inferType v s e true (fuel-1)
  let (s, ty) := premise v s ty cr cr cp (fuel-1)
  if ty == NONE_ID then (s, NONE_ID) else
  let (s, r) := constructorFor v s d ty e k fuel
  if !k || r == e || r == NONE_ID then result s r else
  let (s, ty') := inferType v s r true (fuel-1)
  let (s, ok) := isDefEq v s ty ty' (fuel-1)
  (s, if ok then r else e)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))


/-- The pair tables are symmetric. Do not close the relation under
transitivity, since the decision procedure is incomplete. -/
def isDefEq (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  let (s, gm, gn) := RegionGc.mark s
  let (s, res) := runTc v s NONE_ID (Work.eqJob t u fuel) false fuel Arena.walkSteps gm gn
  (s, res == 1)
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def quickIsDefEq (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : TcState × Option Bool :=
  let (s, top, job) := Work.quick v s NONE_ID t u fuel
  if job.kind == Work.unknown then (s, none) else
  let (s, res) := runTc v s top job false fuel Arena.walkSteps RegionGc.disabled 0
  (s, some (res == 1))
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def isDefEqBinding (v : EnvView) (s : TcState) (t u tag off i : UInt32) (fuel : UInt64) : Decision :=
  let job : Work.Job := {kind := Work.binding, fuel, a := t, b := u, c := tag, d := off, e := i}
  let (s, res) := runTc v s NONE_ID job false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

def defEqLoop (v : EnvView) (s : TcState) (t u : UInt32) (delta : Bool) (fuel : UInt64) : Decision :=
  let kind := if delta then Work.delta else Work.core
  let (s, res) := runTc v s NONE_ID {kind, fuel, a := t, b := u} false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

def defEqCore (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : EqResult :=
  if fuel == 0 then (s, .done false) else
  let (s, quick) := quickIsDefEq v s t u (fuel-1)
  match quick with
  | some ok => (s, .done ok)
  | none => coreAfterQuick v s t u fuel

@[noinline] def coreAfterQuick (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : EqResult :=
  if _hf : fuel = 0 then (s, .done false) else
  let (s, x) := inspect v s t
  let (s, y) := inspect v s u
  if (!hdrHasFVar x.hdr || s.eagerReduce) && isConst v y WellKnown.Bool_true then
    let (s, r) := whnf v s t (fuel-1)
    let (s, z) := inspect v s r
    if isConst v z WellKnown.Bool_true then (s, .done true)
    else isDefEqProofIrrel v s t u (fuel-1)
  else isDefEqProofIrrel v s t u (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def isDefEqProofIrrel (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : EqResult :=
  if _hf : fuel = 0 then (s, .done false) else
  let (s, a) := inferType v s t true (fuel-1)
  let (s, proof) := isProp v s a (fuel-1)
  if proof then
    let (s, b) := inferType v s u true (fuel-1)
    restartEq s a b
  else
    let (s, x) := whnfCore v s t false true (fuel-1)
    let (s, y) := whnfCore v s u false true (fuel-1)
    (s, .delta x y)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def lazyDeltaReduction (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : EqResult :=
  if fuel == 0 then (s, .done false) else
  let (s, quick) := quickIsDefEq v s t u (fuel-1)
  match quick with
  | some ok => (s, .done ok)
  | none =>
    let (s, step) := deltaAfterQuick v s t u fuel
    match step with
    | some step => (s, step)
    | none => deltaStep v s t u (fuel-1)

@[noinline] def deltaAfterQuick (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) :
    TcState × Option EqStep :=
  if _hf : fuel = 0 then (s, some (.done false)) else
  let (s, x) := inspect v s t
  let (s, y) := inspect v s u
  let (s, offset) := isDefEqOffset v s x y
  match offset with
  | some next => Work.deltaResult s (some next)
  | none =>
    if s.eagerReduce || ((!hdrHasFVar x.hdr && !hdrHasFVar y.hdr) && (isNumeral v x || isNumeral v y)) then
      let (s, a) := reduceNat v s t (fuel-1)
      if a != t then
        let (s, step) := restartEq s a u
        Work.deltaResult s (some step)
      else
        let (s, b) := reduceNat v s u (fuel-1)
        if b == u then Work.deltaResult s none else
        let (s, step) := restartEq s t b
        Work.deltaResult s (some step)
    else Work.deltaResult s none
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def deltaStep (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : EqResult :=
  if fuel == 0 then (s, .done false) else
  let (s, r, h) := deltaInfo v s t fuel
  let (s, q, k) := deltaInfo v s u fuel
  if r == 0 && q == 0 then
    let (s, ok) := compareHeads v s t u (fuel-1)
    (s, .done ok)
  else reduceDeltaPair v s t u h k r q (fuel-1)

def sameRankApps (t u h k : UInt32) (r q : UInt64) : Bool :=
  r == q && r > 1 && r < 0x100000002 && t != h && u != k

@[noinline] def enterDelta (v : EnvView) (s : TcState) (top t u : UInt32) (fuel : UInt64) : Work.Move :=
  if _hf : fuel = 0 then Work.done s top 0 else
  let (s, r, h) := deltaInfo v s t fuel
  let (s, q, k) := deltaInfo v s u fuel
  if r == 0 && q == 0 then (s, top, {kind := Work.heads, fuel := fuel-1, a := t, b := u})
  else if sameRankApps t u h k r q then
    let (s, ok) := tryDeltaArgs v s t u h k (fuel-1)
    if ok then Work.done s top 1 else
    let (s, step) := unfoldPair v s t u r q (fuel-1)
    Work.continueEq s top (fuel+1) step
  else
    let (s, step) := reduceDeltaPair v s t u h k r q (fuel-1)
    Work.continueEq s top (fuel+1) step
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

-- Both ordinary comparisons and comparisons under a projection take
-- the same lazy step. In particular, try congruence before unfolding
-- two applications of the same regular definition.
def reduceDeltaPair (v : EnvView) (s : TcState) (t u h k : UInt32) (r q fuel : UInt64) : EqResult :=
  if _hf : fuel = 0 then (s, .done false) else
  if r == 0 then
    let (s, a) := tryUnfoldProjApp v s t h (fuel-1)
    if a != t then (s, .delta a u) else unfoldPair v s t u r q (fuel-1)
  else if q == 0 then
    let (s, b) := tryUnfoldProjApp v s u k (fuel-1)
    if b != u then (s, .delta t b) else unfoldPair v s t u r q (fuel-1)
  else if sameRankApps t u h k r q then
    let (s, ok) := tryDeltaArgs v s t u h k (fuel-1)
    if ok then (s, .done true) else unfoldPair v s t u r q (fuel-1)
  else unfoldPair v s t u r q (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def tryDeltaArgs (v : EnvView) (s : TcState) (t u h k : UInt32) (fuel : UInt64) : Decision :=
  let wasSpec := s.inSpec
  let wasHit := s.specHit
  let prevBudget := s.specBudget
  if wasSpec && (wasHit || prevBudget == 0) then (s, false) else
  let limit : UInt64 := if wasSpec then prevBudget - 1 else 256
  let (s, top, job) := Work.tryArgs v (s.setSpec true false limit) NONE_ID t u h k fuel
  let (s, res) := runTc v s top job false fuel Arena.walkSteps RegionGc.disabled 0
  let rem := s.specBudget
  let hit := s.specHit
  let s := s.setSpec wasSpec (wasHit || (wasSpec && hit)) (if wasSpec then rem else prevBudget)
  (s, res == 1)
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

def tryProjApp (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  let (s, h, lh) := spine v s t fuel
  let (s, k, lk) := spine v s u fuel
  if lh == 0 || lh != lk then (s, false) else
  let (s, hx) := inspect v s h
  let (s, ky) := inspect v s k
  if hx.tag != ExprTag.proj || ky.tag != ExprTag.proj || hx.a != ky.a || hx.b != ky.b then
    (s, false)
  else
    let wasSpec := s.inSpec
    let wasHit := s.specHit
    let prevBudget := s.specBudget
    if wasSpec && (wasHit || prevBudget == 0) then (s, false) else
    let limit : UInt64 := if wasSpec then prevBudget - 1 else 256
    let (s, top, job) := Work.enterApp v (s.setSpec true false limit) NONE_ID t u fuel
    let (s, res) := runTc v s top job false fuel Arena.walkSteps RegionGc.disabled 0
    let rem := s.specBudget
    let hit := s.specHit
    let s := s.setSpec wasSpec (wasHit || (wasSpec && hit)) (if wasSpec then rem else prevBudget)
    (s, res == 1)
termination_by (fuel.toNat, UInt64.size+1)
decreasing_by exact Prod.Lex.right _ (Nat.succ_lt_succ Arena.walkSteps.toNat_lt)

-- Only a projection on the other side takes priority over unfolding a definition.
def tryUnfoldProjApp (v : EnvView) (s : TcState) (e h : UInt32) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  let (s, head) := inspect v s h
  if head.tag == ExprTag.proj then whnfCore v s e false false (fuel-1) else result s e
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def unfoldPair (v : EnvView) (s : TcState) (t u : UInt32) (r q : UInt64) (fuel : UInt64) : EqResult :=
  if _hf : fuel = 0 then (s, .done false) else
  let (s, uL, uR) :=
    if r == q then
      let (s, mL) := isMagicNatHead v s t fuel
      let (s, mR) := isMagicNatHead v s u fuel
      if mL != mR then (s, !mL, !mR) else (s, true, true)
    else (s, decide (r >= q), decide (q >= r))
  let (s, x) := inspect v s t
  let (s, y) := inspect v s u
  let closed := !hdrHasFVar x.hdr && !hdrHasFVar y.hdr
  let (s, na) := if uL && closed then reduceNat v s t (fuel-1) else (s, t)
  if na != t then restartEq s na u else
  let (s, nb) := if uR && closed then reduceNat v s u (fuel-1) else (s, u)
  if nb != u then restartEq s t nb else
  let (s, a) := unfoldIf v s t uL (fuel-1)
  let (s, b) := unfoldIf v s u uR (fuel-1)
  (s, .delta a b)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def unfoldIf (v : EnvView) (s : TcState) (e : UInt32) (yes : Bool) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  if !yes then (s, e) else
  let (s, x) := unfoldDefinition v s e fuel
  whnfCore v s x false true (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def compareHeads (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  let (s, res) := runTc v s NONE_ID {kind := Work.heads, fuel, a := t, b := u} false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

@[noinline] def enterHeads (v : EnvView) (s : TcState) (top t u : UInt32) (fuel : UInt64) : Work.Move :=
  if _hf : fuel = 0 then Work.done s top 0 else
  let (s, x) := inspect v s t
  let (s, y) := inspect v s u
  let (s, ok) :=
    if x.a == y.a && x.tag == ExprTag.const && y.tag == ExprTag.const then constEq v s x y
    else if x.tag == ExprTag.proj && y.tag == ExprTag.proj && x.a == y.a && x.b == y.b then
      lazyDeltaProjReduction v s x.c y.c x.a x.b (fuel-1)
    else if x.tag == ExprTag.app && y.tag == ExprTag.app then
      tryProjApp v s t u (fuel-1)
    else negative s
  if ok then Work.done s top 1 else
  (s, top, {kind := Work.reduced, fuel := fuel-1, a := t, b := u})
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def lazyDeltaProjReduction (v : EnvView) (s : TcState) (t u name idx : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  if t == u then (s, true) else
  let (s, r, h) := deltaInfo v s t fuel
  let (s, q, k) := deltaInfo v s u fuel
  if r != 0 || q != 0 then
    let (s, step) := reduceDeltaPair v s t u h k r q (fuel-1)
    match step with
    | .done ok => (s, ok)
    | .delta a b =>
      let (s, eq) := quickIsDefEq v s a b (fuel-1)
      match eq with
      | some ok => (s, ok)
      | none => lazyDeltaProjReduction v s a b name idx (fuel-1)
    | .restart a b => isDefEq v s a b (fuel-1)
  else
    let (s, a) := projection v s NONE_ID t name idx fuel
    let (s, b) := projection v s NONE_ID u name idx fuel
    if a != NONE_ID && b != NONE_ID then isDefEq v s a b (fuel-1)
    else isDefEq v s t u (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def isDefEqArgs (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  let job : Work.Job := {kind := Work.reverseArgs, fuel, a := t, b := u}
  let (s, res) := runTc v s NONE_ID job false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

def compareArgs (v : EnvView) (s : TcState) (a b len : UInt32) (fuel : UInt64) : Decision :=
  let job : Work.Job := {kind := Work.args, fuel, a, b, c := len}
  let (s, res) := runTc v s NONE_ID job false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

def isDefEqApp (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  let (s, top, job) := Work.enterApp v s NONE_ID t u fuel
  let (s, res) := runTc v s top job false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

def compareReduced (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  let job : Work.Job := {kind := Work.reduced, fuel, a := t, b := u}
  let (s, res) := runTc v s NONE_ID job false fuel Arena.walkSteps RegionGc.disabled 0
  (s, res == 1)

@[noinline] def enterReduced (v : EnvView) (s : TcState) (top t u : UInt32) (fuel : UInt64) : Work.Move :=
  if _hf : fuel = 0 then Work.done s top 0 else
  let (s, a) := whnfCore v s t false false (fuel-1)
  let (s, b) := whnfCore v s u false false (fuel-1)
  if a != t || b != u then (s, top, Work.eqJob a b (fuel-1)) else
  let frame : Work.Job := {kind := Work.fallback, fuel, a := t, b := u}
  let (s, top) := Work.pushJob s top frame
  if top == NONE_ID then Work.done s top NONE_ID else
  Work.enterApp v s top t u (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

@[noinline] def compareEta (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  let (s, ok) := tryEtaExpansion v s t u (fuel-1)
  if ok then (s, true) else
  let (s, ok) := tryEtaExpansion v s u t (fuel-1)
  if ok then (s, true) else
  let (s, ok) := tryEtaStruct v s t u (fuel-1)
  if ok then (s, true) else
  let (s, ok) := tryEtaStruct v s u t (fuel-1)
  if ok then (s, true) else isDefEqUnitLike v s t u (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))


def tryEtaExpansion (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  let (s, x) := inspect v s t
  if x.tag == ExprTag.lam then
    let (s, ty) := inferType v s u true (fuel-1)
    let (s, pi) := ensurePi v s ty (fuel-1)
    if pi == NONE_ID then (s, false) else
    let (s, p) := inspect v s pi
    let (s, b) := bound s
    let (s, body) := app v s u b
    let (s, lam) := binary v s ExprTag.lam p.a p.b p.c body
    isDefEq v s t lam (fuel-1)
  else
    let (s, h, count) := spine v s u fuel
    let (s, f) := inspect v s h
    if f.tag != ExprTag.const then (s, false) else
    let (s, found) := lookupVisible v s f.a
    match found with
    | none => (s, false)
    | some d =>
      if d.kind != ConstKind.recursor then (s, false) else
      let idx := v.readInductAux (d.extraOff+3)
      if count > idx then (s, false) else
      let (s, indFound) := lookupVisible v s d.valExprId
      match indFound with
      | none => (s, false)
      | some ind =>
        if !hasFlag d InductFlags.isK && !hasFlag ind InductFlags.hasEta then (s, false) else
        let (s, mark) := save s
        let (s, ty) := inferType v s u true (fuel-1)
        let (s, r) := etaRec v s u ty (idx+1-count) (fuel-1)
        isDefEq v (restore s mark) t r (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

/-- Expand through the missing major premise only if the resulting iota
step succeeds. Close each fresh variable before leaving its binder. -/
def etaRec (v : EnvView) (s : TcState) (u ty len : UInt32) (fuel : UInt64) : Result :=
  if _hf : fuel = 0 then (s, NONE_ID) else
  if len == 0 then
    let (s, r) := coreStep v s u false false (fuel-1)
    result s (if r == u then NONE_ID else r)
  else
    let (s, pi) := ensurePi v s ty (fuel-1)
    if pi == NONE_ID then (s, NONE_ID) else
    let (s, p) := inspect v s pi
    let (s, x) := push s p.c NONE_ID p.b
    let (s, b) := app v s u x
    if b == NONE_ID then (s, NONE_ID) else
    let (s, next) := inst v s p.d x fuel
    let (s, body) := etaRec v s b next (len-1) (fuel-1)
    if body == NONE_ID then (s, NONE_ID) else
    let (s, f) := inspect v s x
    let (s, body) := closeOne v s body f.a fuel
    binary v s ExprTag.lam p.a p.b p.c body
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def tryEtaStruct (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  let (s, h, count) := spine v s u fuel
  let (s, f) := inspect v s h
  if f.tag != ExprTag.const then (s, false) else
  let (s, found) := lookupVisible v s f.a
  match found with
  | none => (s, false)
  | some d =>
    if d.kind != ConstKind.ctor || count > d.metaB + d.metaA then (s, false) else
    let (s, indFound) := lookupVisible v s d.valExprId
    match indFound with
    | none => (s, false)
    | some ind =>
      if !hasFlag ind InductFlags.hasEta then (s, false) else
      let (s, a) := inferType v s t true (fuel-1)
      let (s, b) := inferType v s u true (fuel-1)
      let (s, ok) := isDefEq v s a b (fuel-1)
      if !ok then (s, false) else
      let (s, mark) := save s
      let (s, ok) := etaCtor v s t u b d (d.metaB+d.metaA-count) (fuel-1)
      (restore s mark, ok)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def etaCtor (v : EnvView) (s : TcState) (t u ty : UInt32) (d : ConstRec) (left : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  if left == 0 then
    let (s, head, off, len) := collect v s u fuel
    if head == NONE_ID || len != d.metaB+d.metaA then (s, false) else
    etaFields v s t d (off+d.metaB) 0 (fuel-1)
  else
    let (s, pi) := ensurePi v s ty (fuel-1)
    if pi == NONE_ID then (s, false) else
    let (s, p) := inspect v s pi
    let (s, x) := push s p.c NONE_ID p.b
    let (s, a) := app v s t x
    let (s, b) := app v s u x
    let (s, r) := inst v s p.d x fuel
    if a == NONE_ID || b == NONE_ID || r == NONE_ID then (s, false) else
    etaCtor v s a b r d (left-1) (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def etaFields (v : EnvView) (s : TcState) (t : UInt32) (d : ConstRec) (off i : UInt32) (fuel : UInt64) : Decision :=
  if i == d.metaA then (s, true) else
  if _hf : fuel = 0 then (s, false) else
  let (s, p) := proj v s d.valExprId i t
  let (s, x) := get s (off+i)
  let (s, ok) := isDefEq v s p x (fuel-1)
  if ok then etaFields v s t d off (i+1) (fuel-1) else negative s
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def isDefEqUnitLike (v : EnvView) (s : TcState) (t u : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  let (s, a) := inferType v s t true (fuel-1)
  let (s, a) := whnf v s a (fuel-1)
  let (s, ok) := isUnitLike v s a (fuel-1)
  if !ok then (s, false) else
  let (s, b) := inferType v s u true (fuel-1)
  isDefEq v s a b (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def isUnitLike (v : EnvView) (s : TcState) (ty : UInt32) (fuel : UInt64) : Decision :=
  if ty == NONE_ID then (s, false) else
  if _hf : fuel = 0 then (s, false) else
  let (s, hit) := cached s .unitLike ty
  if hit != NONE_ID then (s, hit == 1) else
  let (s, mark) := save s
  let (s, ok) := unitCore v s ty (fuel-1)
  if s.specHit then (restore s mark, false) else
  let (s, r) := record (restore s mark) .unitLike ty (if ok then 1 else 0)
  (s, r == 1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def unitCore (v : EnvView) (s : TcState) (ty : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (s, false) else
  let (s, r) := whnf v s ty (fuel-1)
  let (s, t) := inspect v s r
  if t.tag == ExprTag.forallE then
    let (s, x) := push s t.c NONE_ID t.b
    let (s, b) := inst v s t.d x fuel
    unitCore v s b (fuel-1)
  else
    let (s, h, off, len) := collect v s r fuel
    let (s, f) := inspect v s h
    if f.tag != ExprTag.const then (s, false) else
    let (s, found) := lookupVisible v s f.a
    match found with
    | none => (s, false)
    | some d =>
      if !hasFlag d InductFlags.hasEta || len != d.metaB then (s, false) else
      let (s, cfound) := ctorOf v s d
      match cfound with
      | none => (s, false)
      | some c =>
        let (s, ct) := specialize v s c f c.typeExprId fuel
        let (s, ct) := applyParams v s ct off len (fuel-1)
        unitFields v s ct c.metaA (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

def unitFields (v : EnvView) (s : TcState) (ty len : UInt32) (fuel : UInt64) : Decision :=
  if ty == NONE_ID then (s, false) else
  if len == 0 then (s, true) else
  if _hf : fuel = 0 then (s, false) else
  let (s, pi) := ensurePi v s ty (fuel-1)
  if pi == NONE_ID then (s, false) else
  let (s, t) := inspect v s pi
  let (s, proof) := isProp v s t.c (fuel-1)
  if proof then
    let (s, x) := push s t.c NONE_ID t.b
    let (s, b) := inst v s t.d x fuel
    unitFields v s b (len-1) (fuel-1)
  else
    let (s, ok) := isUnitLike v s t.c (fuel-1)
    if !ok then (s, false) else
    let (s, x) := push s t.c NONE_ID t.b
    let (s, b) := inst v s t.d x fuel
    unitFields v s b (len-1) (fuel-1)
termination_by (fuel.toNat, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (LambekStd.pred64_lt (by assumption))

end

/-- Check in the current context. Callers building inductive types can
keep the current local declarations and universe parameters in scope. -/
def checkTypeIsSort (v : EnvView) (s : TcState) (typeExprId : UInt32) (fuel : UInt64) : Decision :=
  let (s, u) := typeLevel v s typeExprId false fuel
  (s, u != NONE_ID)

/-- Start a new generation before changing the visibility bound. -/
def checkDeclType (v : EnvView) (s : TcState) (declIdx typeExprId lparamsOff lparamsLen : UInt32)
    (allowUnsafe : Bool) (fuel : UInt64) : Result :=
  let s := s.beginDecl declIdx lparamsOff lparamsLen allowUnsafe
  if typeExprId >= v.numExprs || lparamsOff.toUInt64+lparamsLen.toUInt64 > v.numAuxU32.toUInt64 then
    (s, NONE_ID)
  else typeLevel v s typeExprId false fuel

def checkAxiom (v : EnvView) (s : TcState) (declIdx typeExprId lparamsOff lparamsLen : UInt32)
    (allowUnsafe : Bool) (fuel : UInt64) : Decision :=
  let (s, u) := checkDeclType v s declIdx typeExprId lparamsOff lparamsLen allowUnsafe fuel
  (s, u != NONE_ID)

/-- The signature and value share one generation and the same strict
declaration bound. No inferred-only entry discharges a checking request. -/
def checkDefnOrThm (v : EnvView) (s : TcState) (declIdx typeExprId valExprId lparamsOff lparamsLen : UInt32)
    (allowUnsafe mustBeProp : Bool) (fuel : UInt64) : Decision :=
  let (s, u) := checkDeclType v s declIdx typeExprId lparamsOff lparamsLen allowUnsafe fuel
  if u == NONE_ID || valExprId >= v.numExprs then (s, false) else
  let (s, ok) := if mustBeProp then equiv v s u 0 else (s, true)
  if !ok then (s, false) else
  let (s, inferred) := inferType v s valExprId false fuel
  isDefEq v s inferred typeExprId fuel

end TypeChecker
end LambekKernel
