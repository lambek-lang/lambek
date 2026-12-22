import LambekKernel.Sha256
import LambekKernel.KexpParse

namespace LambekKernel.AxiomCheck
open LambekStd Kexp

private def strip (view : EnvView) (id : UInt32) (fuel : UInt64) : ExprRec :=
  if fuel = 0 then ⟨NONE_ID,0,0,0,0,0⟩ else
  let node := view.readExpr id
  if node.tag == ExprTag.mdata then strip view node.a (fuel-1) else node
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def expr (view : EnvView) (id : UInt32) : ExprRec :=
  strip view id (id.toUInt64+1)

private def isVar (view : EnvView) (id idx : UInt32) : Bool :=
  let node := expr view id
  node.tag == ExprTag.bvar && node.a == idx && node.b == 0

private def isPropSort (view : EnvView) (id : UInt32) : Bool :=
  let node := expr view id
  node.tag == ExprTag.sort && node.a == 0

private def isParam (view : EnvView) (id param : UInt32) : Bool :=
  let level := view.readLevel id
  level.tag == LevelTag.param && level.a == param

private def sortBinder (view : EnvView) (binder : ExprRec) (param : UInt32) : Bool :=
  if binder.tag != ExprTag.forallE then false else
  let dom := expr view binder.c
  dom.tag == ExprTag.sort && isParam view dom.a param

private def constantAt (view : EnvView) (head : ExprRec) (name param : UInt32) : Bool :=
  head.tag == ExprTag.const && head.a == name && head.c == 1 &&
    isParam view (view.readAuxU32 head.b) param

private def varBinder (view : EnvView) (binder : ExprRec) (idx : UInt32) : Bool :=
  binder.tag == ExprTag.forallE && isVar view binder.c idx

private def propBinder (view : EnvView) (binder : ExprRec) : Bool :=
  binder.tag == ExprTag.forallE && isPropSort view binder.c

private def relation (view : EnvView) (id : UInt32) : Bool :=
  let lhs := expr view id
  if !varBinder view lhs 0 then false else
  let rhs := expr view lhs.d
  varBinder view rhs 1 && isPropSort view rhs.d

private structure Family where
  typeId : UInt32
  ctorName : UInt32
  ctorType : UInt32
  param : UInt32

private def singleton (view : EnvView) (name universes params indices fields : UInt32) :
    Option Family := do
  let ind ← view.findConst name
  if ind.kind != ConstKind.induct || ind.lparamsLen != universes || ind.metaA != indices ||
      ind.metaB != params || ind.extraLen != 1 then none else
  let owner := view.readDecl ind.declIdx
  if owner.kind != DeclKind.induct || owner.metaA != 0 || owner.metaB != 1 ||
      owner.nameId != name || owner.typeExprId != params || owner.lparamsLen != universes then
    none
  else
    let ctorName := view.readInductAux ind.extraOff
    let ctor ← view.findConst ctorName
    if ctor.kind != ConstKind.ctor || ctor.valExprId != name || ctor.declIdx != ind.declIdx ||
        ctor.metaA != fields || ctor.metaB != params || ctor.lparamsLen != universes then none
    else
      let param := if universes == 0 then NONE_ID else view.readAuxU32 owner.lparamsOff
      return ⟨ind.typeExprId, ctorName, ctor.typeExprId, param⟩

private def checkEq (view : EnvView) : Bool := Id.run do
  let eq := view.readWellKnown WellKnown.Eq
  let some family := singleton view eq 1 2 1 0 | return false
  let ty := expr view family.typeId
  let ctor := expr view family.ctorType
  if family.ctorName != view.readWellKnown WellKnown.Eq_refl ||
      !sortBinder view ty family.param || !relation view ty.d ||
      !sortBinder view ctor family.param then return false
  let arg := expr view ctor.d
  if !varBinder view arg 0 then return false
  let rhs := expr view arg.d
  if rhs.tag != ExprTag.app || !isVar view rhs.b 0 then return false
  let lhs := expr view rhs.a
  if lhs.tag != ExprTag.app || !isVar view lhs.b 0 then return false
  let base := expr view lhs.a
  return base.tag == ExprTag.app && isVar view base.b 1 && constantAt view (expr view base.a) eq family.param

private def iffName : ByteArray := "Iff".toUTF8
private def iffIntro : ByteArray := "Iff.intro".toUTF8
private def nonemptyName : ByteArray := "Nonempty".toUTF8
private def nonemptyIntro : ByteArray := "Nonempty.intro".toUTF8

private def binaryHead (view : EnvView) (id first second : UInt32) : Option ExprRec :=
  let rhs := expr view id
  if rhs.tag != ExprTag.app || !isVar view rhs.b second then none else
  let lhs := expr view rhs.a
  if lhs.tag != ExprTag.app || !isVar view lhs.b first then none else some (expr view lhs.a)

private def twoProps (view : EnvView) (id : UInt32) : Option ExprRec :=
  let first := expr view id
  if !propBinder view first then none else
  let second := expr view first.d
  if !propBinder view second then none else some (expr view second.d)

private def implication (view : EnvView) (id dom cod : UInt32) : Bool :=
  let arrow := expr view id
  varBinder view arrow dom && isVar view arrow.d cod

private def checkIff (view : EnvView) (head : ExprRec) : Bool := Id.run do
  if head.tag != ExprTag.const || head.c != 0 ||
      !view.matchStrName head.a (RoBytes.ofByteArray iffName) then return false
  let some family := singleton view head.a 0 2 0 2 | return false
  let some result := twoProps view family.typeId | return false
  let some mp := twoProps view family.ctorType | return false
  if !view.matchStrName family.ctorName (RoBytes.ofByteArray iffIntro) ||
      result.tag != ExprTag.sort || result.a != 0 || mp.tag != ExprTag.forallE ||
      !implication view mp.c 1 1 then return false
  let mpr := expr view mp.d
  if mpr.tag != ExprTag.forallE || !implication view mpr.c 1 3 then return false
  let some target := binaryHead view mpr.d 3 2 | return false
  return target.tag == ExprTag.const && target.a == head.a && target.c == 0

private def checkPropext (view : EnvView) (decl : DeclRec) : Bool := Id.run do
  if decl.lparamsLen != 0 || !checkEq view then return false
  let some proof := twoProps view decl.typeExprId | return false
  if proof.tag != ExprTag.forallE then return false
  let some iff := binaryHead view proof.c 1 0 | return false
  let some base := binaryHead view proof.d 2 1 | return false
  if !checkIff view iff || base.tag != ExprTag.app || !isPropSort view base.b then return false
  let head := expr view base.a
  if head.tag != ExprTag.const || head.a != view.readWellKnown WellKnown.Eq || head.c != 1 then
    return false
  let level := view.readLevel (view.readAuxU32 head.b)
  return level.tag == LevelTag.succ && level.a == 0

private def checkNonempty (view : EnvView) (name : UInt32) : Bool := Id.run do
  if !view.matchStrName name (RoBytes.ofByteArray nonemptyName) then return false
  let some family := singleton view name 1 1 0 1 | return false
  let ty := expr view family.typeId
  let ctor := expr view family.ctorType
  if !view.matchStrName family.ctorName (RoBytes.ofByteArray nonemptyIntro) ||
      !sortBinder view ty family.param || !isPropSort view ty.d ||
      !sortBinder view ctor family.param then return false
  let arg := expr view ctor.d
  if !varBinder view arg 0 then return false
  let target := expr view arg.d
  return target.tag == ExprTag.app && isVar view target.b 1 &&
    constantAt view (expr view target.a) name family.param

private def checkChoice (view : EnvView) (decl : DeclRec) : Bool :=
  if decl.lparamsLen != 1 then false else
  let param := view.readAuxU32 decl.lparamsOff
  let alpha := expr view decl.typeExprId
  if !sortBinder view alpha param then false else
  let proof := expr view alpha.d
  if proof.tag != ExprTag.forallE || !isVar view proof.d 1 then false else
  let dom := expr view proof.c
  if dom.tag != ExprTag.app || !isVar view dom.b 0 then false else
  let head := expr view dom.a
  constantAt view head head.a param && checkNonempty view head.a

private def quotApp (view : EnvView) (id name param : UInt32) : Bool := Id.run do
  let some head := binaryHead view id 4 3 | return false
  return constantAt view head name param

private def quotMk (view : EnvView) (id arg param : UInt32) : Bool :=
  let node := expr view id
  node.tag == ExprTag.app && isVar view node.b arg &&
    quotApp view node.a (view.readWellKnown WellKnown.Quot_mk) param

private def checkSound (view : EnvView) (decl : DeclRec) : Bool := Id.run do
  if decl.lparamsLen != 1 || !checkEq view then return false
  let quot := view.readWellKnown WellKnown.Quot
  let some prim := view.findConst quot | return false
  let some mk := view.findConst (view.readWellKnown WellKnown.Quot_mk) | return false
  if prim.kind != ConstKind.quot || mk.kind != ConstKind.quot || prim.metaA != 0 ||
      mk.metaA != 1 || prim.declIdx != mk.declIdx then return false
  let param := view.readAuxU32 decl.lparamsOff
  let alpha := expr view decl.typeExprId
  if !sortBinder view alpha param then return false
  let rel := expr view alpha.d
  if rel.tag != ExprTag.forallE || !relation view rel.c then return false
  let first := expr view rel.d
  if !varBinder view first 1 then return false
  let second := expr view first.d
  if !varBinder view second 2 then return false
  let proof := expr view second.d
  if proof.tag != ExprTag.forallE then return false
  let some pred := binaryHead view proof.c 1 0 | return false
  if pred.tag != ExprTag.bvar || pred.a != 2 || pred.b != 0 then return false
  let rhs := expr view proof.d
  if rhs.tag != ExprTag.app || !quotMk view rhs.b 1 param then return false
  let lhs := expr view rhs.a
  if lhs.tag != ExprTag.app || !quotMk view lhs.b 2 param then return false
  let base := expr view lhs.a
  return base.tag == ExprTag.app && quotApp view base.b quot param &&
    constantAt view (expr view base.a) (view.readWellKnown WellKnown.Eq) param

def checkAllowedAxiom (view : EnvView) (decl : DeclRec) : Bool :=
  if decl.kind != DeclKind.ax || decl.metaA != 0 || decl.nameId == NONE_ID then false
  else if decl.nameId == view.readWellKnown WellKnown.propext then checkPropext view decl
  else if decl.nameId == view.readWellKnown WellKnown.Quot_sound then checkSound view decl
  else if decl.nameId == view.readWellKnown WellKnown.Classical_choice then checkChoice view decl
  else false

private def searchName (view : EnvView) (name : RoBytes) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  let id := view.numNames - fuel.toUInt32
  if view.matchStrName id name then id else searchName view name (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def findNameIdByStr (view : EnvView) (name : RoBytes) : UInt32 :=
  if view.numNames <= 1 then NONE_ID else searchName view name (view.numNames.toUInt64 - 1)

def findConstByStr (view : EnvView) (name : RoBytes) : Option ConstRec :=
  let id := findNameIdByStr view name
  if id == NONE_ID then none else view.findConst id

namespace Closure
open Sha256

private def pool (view : EnvView) (state : State) (off len : UInt32) : State :=
  updateRo (updateU32LE state len) view.ro (view.bytePoolOff + off.toUInt64) len.toUInt64

private def qualified (view : EnvView) (state : State) (id : UInt32) (fuel : UInt64) : State :=
  if fuel = 0 then updateByte state 0 else
  if id == 0 then updateByte state 0 else
  let part := view.readName id
  let state := updateByte state part.tag.toUInt8
  let state := if part.tag == NameTag.num then updateU32LE (updateU32LE state part.a) part.b
    else pool view state part.a part.b
  qualified view state part.parent (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def putName (view : EnvView) (state : State) (id : UInt32) : State :=
  qualified view (updateByte state 0x40) id id.toUInt64

private def putDigest (state : State) (digest : Digest) : State :=
  let state := updateU32LE (updateU32LE state digest.h0) digest.h1
  let state := updateU32LE (updateU32LE state digest.h2) digest.h3
  let state := updateU32LE (updateU32LE state digest.h4) digest.h5
  updateU32LE (updateU32LE state digest.h6) digest.h7

private def paramIndex (view : EnvView) (name off idx : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  if view.readAuxU32 (off+idx) == name then idx else paramIndex view name off (idx+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

-- The sparse index survives resets. Only rows in this declaration's
-- active prefix with the exact key and generation can be hits.
private structure Cache where
  visitGen : UInt32
  index : LinU32Buf
  rows : LinU32Vec

@[noinline] private def Cache.rejoin (visitGen : UInt32) (index : LinU32Buf) (rows : LinU32Vec) : Cache :=
  ⟨visitGen, index, rows⟩

private def Cache.reset (cache : Cache) : Cache :=
  let ⟨gen, index, rows⟩ := cache
  ⟨gen+1, index, rows.clear⟩

-- Mark at enqueue time. FIFO first occurrence is independent of expression
-- sharing, even when several constructors refer to the same mutual block.
private structure Queue where
  seen : LinU32Buf
  ids : LinU32Vec

@[noinline] private def Queue.rejoin (seen : LinU32Buf) (ids : LinU32Vec) : Queue :=
  ⟨seen, ids⟩

private def Queue.freeThen {α : Type} (q : Queue) (result : α) : α :=
  let ⟨seen, ids⟩ := q
  seen.freeThen (ids.freeThen result)

private def Queue.add (q : Queue) (view : EnvView) (name : UInt32) : Option Queue :=
  if name == 0 || name >= view.numNames then q.freeThen none else
  match view.findConst name with
  | none => q.freeThen none
  | some c =>
    let ⟨seen, ids⟩ := q
    let idx := c.declIdx.toUInt64
    if c.declIdx >= view.numDecls then seen.freeThen (ids.freeThen none)
    else if seen.get idx != 0 then some (Queue.rejoin seen ids)
    else some (Queue.rejoin (seen.set idx 1) (ids.push c.declIdx))

private structure Walk where
  cache : Cache
  tasks : LinU64Vec
  pending : Queue

@[noinline] private def Walk.rejoin (cache : Cache) (tasks : LinU64Vec) (pending : Queue) : Walk :=
  ⟨cache, tasks, pending⟩

private def Cache.freeThen {α : Type} (cache : Cache) (result : α) : α :=
  let ⟨_, index, rows⟩ := cache
  index.freeThen (rows.freeThen result)

private def Walk.freeThen {α : Type} (walk : Walk) (result : α) : α :=
  let ⟨cache, tasks, pending⟩ := walk
  cache.freeThen (tasks.freeThen (pending.freeThen result))

private def cacheSlot (view : EnvView) (key : UInt32) : UInt64 :=
  if key < LOCAL_BIT then key.toUInt64 else view.numExprs.toUInt64 + (key-LOCAL_BIT).toUInt64

private def Cache.contains (cache : Cache) (slot : UInt64) (key : UInt32) : Cache × Bool :=
  let ⟨gen, index, rows⟩ := cache
  let pos := 10 * (index.get slot).toUInt64
  let found := pos < rows.len && rows.get pos == key && rows.get (pos+1) == gen
  (Cache.rejoin gen index rows, found)

private def Cache.read (cache : Cache) (view : EnvView) (key : UInt32) : Cache × Digest :=
  let ⟨gen, index, rows⟩ := cache
  let pos := 10 * (index.get (cacheSlot view key)).toUInt64
  let digest := ⟨rows.get (pos+2), rows.get (pos+3), rows.get (pos+4), rows.get (pos+5),
    rows.get (pos+6), rows.get (pos+7), rows.get (pos+8), rows.get (pos+9)⟩
  (Cache.rejoin gen index rows, digest)

private def Cache.save (cache : Cache) (slot : UInt64) (key : UInt32) (digest : Digest) :
    Option Cache :=
  let ⟨gen, index, rows⟩ := cache
  match rows.reserve 10 with
  | none => index.freeThen none
  | some rows =>
    let index := index.set slot (rows.len / 10).toUInt32
    let rows := ((((rows.push key).push gen).push digest.h0).push digest.h1).push digest.h2
    let rows := ((rows.push digest.h3).push digest.h4).push digest.h5
    some ⟨gen, index, (rows.push digest.h6).push digest.h7⟩

private structure Children where
  count : UInt32 := 0
  first : UInt32 := 0
  second : UInt32 := 0
  third : UInt32 := 0
  universeList : Bool := false

private def children (view : EnvView) (key : UInt32) : Children :=
  if key >= LOCAL_BIT then
    let level := view.readLevel (key-LOCAL_BIT)
    if level.tag == LevelTag.succ then { count := 1, first := LOCAL_BIT + level.a }
    else if level.tag == LevelTag.max || level.tag == LevelTag.imax then
      { count := 2, first := LOCAL_BIT + level.a, second := LOCAL_BIT + level.b }
    else {}
  else
    let node := view.readExpr key
    if node.tag == ExprTag.sort then { count := 1, first := LOCAL_BIT + node.a }
    else if node.tag == ExprTag.const then { count := node.c, first := node.b, universeList := true }
    else if node.tag == ExprTag.app then { count := 2, first := node.a, second := node.b }
    else if node.tag == ExprTag.lam || node.tag == ExprTag.forallE then
      { count := 2, first := node.c, second := node.d }
    else if node.tag == ExprTag.letE then ⟨3,node.b,node.c,node.d,false⟩
    else if node.tag == ExprTag.mdata then { count := 1, first := node.a }
    else if node.tag == ExprTag.proj then { count := 1, first := node.c }
    else {}

private def child (view : EnvView) (kids : Children) (idx : UInt32) : UInt32 :=
  if kids.universeList then LOCAL_BIT + view.readAuxU32 (kids.first+idx)
  else if idx == 0 then kids.first else if idx == 1 then kids.second else kids.third

private def schedule (view : EnvView) (tasks : LinU64Vec) (kids : Children) (fuel : UInt64) :
    LinU64Vec :=
  if fuel = 0 then tasks else
  let key := child view kids (fuel-1).toUInt32
  schedule view (tasks.push key.toUInt64) kids (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def foldChildren (view : EnvView) (cache : Cache) (state : State) (kids : Children)
    (fuel : UInt64) : Cache × Digest :=
  if fuel = 0 then (cache, finish state) else
  let (cache, digest) := cache.read view (child view kids (kids.count-fuel.toUInt32))
  foldChildren view cache (putDigest state digest) kids (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def levelPrefix (view : EnvView) (decl : DeclRec) (level : LevelRec) : Option State :=
  let state := updateByte init (0x10 + level.tag.toUInt8)
  if level.tag == LevelTag.param then
    let idx := paramIndex view level.a decl.lparamsOff 0 decl.lparamsLen.toUInt64
    if idx == NONE_ID then none else some (updateU32LE state idx)
  else if level.tag <= LevelTag.imax then some state else none

private def exprPrefix (view : EnvView) (node : ExprRec) : Option (State × UInt32) :=
  let state := updateByte init (0x20 + node.tag.toUInt8)
  if node.tag == ExprTag.bvar then some (updateU32LE (updateU32LE state node.a) node.b, 0)
  else if node.tag == ExprTag.const || node.tag == ExprTag.proj then
    let word := if node.tag == ExprTag.const then node.c else node.b
    if node.a == 0 || node.a >= view.numNames then none else
    some (updateU32LE (putName view state node.a) word, node.a)
  else if node.tag == ExprTag.lam || node.tag == ExprTag.forallE || node.tag == ExprTag.letE then
    let info := if node.tag == ExprTag.letE then node.e else node.b
    some (updateU32LE (updateU32LE state 0) info, 0)
  else if node.tag == ExprTag.litNat || node.tag == ExprTag.litStr || node.tag == ExprTag.litByteArray then
    let slot := if node.tag == ExprTag.litNat then WellKnown.Nat
      else if node.tag == ExprTag.litStr then WellKnown.String else WellKnown.ByteArray
    let id := view.readWellKnown slot
    if id == 0 || id == NONE_ID then none else some (pool view state node.a node.b, id)
  else if node.tag == ExprTag.sort || node.tag == ExprTag.app then some (state, 0)
  else none

private def complete (view : EnvView) (decl : DeclRec) (cache : Cache) (key : UInt32) :
    Option (Cache × Digest × UInt32) :=
  let kids := children view key
  if key >= LOCAL_BIT then
    match levelPrefix view decl (view.readLevel (key-LOCAL_BIT)) with
    | none => cache.freeThen none
    | some state =>
      let (cache, digest) := foldChildren view cache state kids kids.count.toUInt64
      some (cache, digest, 0)
  else
    let node := view.readExpr key
    if node.tag == ExprTag.mdata then
      let (cache, digest) := cache.read view node.a
      some (cache, digest, 0)
    else
      match exprPrefix view node with
      | none => cache.freeThen none
      | some (state, dep) =>
        let (cache, digest) := foldChildren view cache state kids kids.count.toUInt64
        some (cache, digest, dep)

private inductive StepResult where
  | done (walk : Walk)
  | cont (walk : Walk)
  | fail

private def step (view : EnvView) (decl : DeclRec) (walk : Walk) : StepResult :=
  let ⟨cache, tasks, pending⟩ := walk
  if tasks.len == 0 then .done (Walk.rejoin cache tasks pending) else
  let pos := tasks.len-1
  let task := tasks.get pos
  let tasks := tasks.truncate pos
  let key := task.toUInt32
  let slot := cacheSlot view key
  if task >>> 32 != 0 then
    match complete view decl cache key with
    | none => tasks.freeThen (pending.freeThen .fail)
    | some (cache, digest, dep) =>
      match cache.save slot key digest with
      | none => tasks.freeThen (pending.freeThen .fail)
      | some cache =>
        match (if dep == 0 then some pending else pending.add view dep) with
        | none => cache.freeThen (tasks.freeThen .fail)
        | some pending => .cont ⟨cache, tasks, pending⟩
  else
    let (cache, hit) := cache.contains slot key
    if hit then .cont ⟨cache, tasks, pending⟩ else
    let kids := children view key
    let count := kids.count.toUInt64
    match tasks.reserve (1+count) with
    | none => cache.freeThen (pending.freeThen .fail)
    | some tasks => .cont ⟨cache, schedule view (tasks.push (task + 0x100000000)) kids count, pending⟩

-- Each expression and level is expanded at most once per declaration.
-- A constant can carry up to numAuxU32 level edges, other nodes at most
-- three children. Include both enter and leave steps plus the final pop.
private def walkFuel (view : EnvView) : UInt64 :=
  1 + view.numExprs.toUInt64 * (5 + view.numAuxU32.toUInt64) + 4 * view.numLevels.toUInt64

private def postorder (view : EnvView) (decl : DeclRec) (walk : Walk) (fuel : UInt64) : Option Walk :=
  if fuel = 0 then walk.freeThen none else
  match step view decl walk with
  | .done walk => some walk
  | .cont walk => postorder view decl walk (fuel-1)
  | .fail => none
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private abbrev Output := Option (Walk × State)

private def putExpr (view : EnvView) (decl : DeclRec) (walk : Walk) (state : State) (id : UInt32) :
    Output := do
  let ⟨cache, tasks, pending⟩ := walk
  let ⟨cache, tasks, pending⟩ ← postorder view decl ⟨cache, tasks.push id.toUInt64, pending⟩
    (walkFuel view)
  let (cache, digest) := cache.read view id
  return (⟨cache, tasks, pending⟩, putDigest state digest)

-- Encode a mutual block in source order. The offsets themselves belong to
-- the transport, while all names, arities and signatures belong to the hash.
private def signatures (view : EnvView) (decl : DeclRec) (walk : Walk) (state : State)
    (off : UInt32) (fuel : UInt64) : Output :=
  if fuel = 0 then some (walk, state) else
  let state := putName view state (view.readAuxU32 off)
  match putExpr view decl walk state (view.readAuxU32 (off+1)) with
  | none => none
  | some (walk, state) => signatures view decl walk state (off+2) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def families (view : EnvView) (decl : DeclRec) (walk : Walk) (state : State)
    (off : UInt32) (fuel : UInt64) : Output :=
  if fuel = 0 then some (walk, state) else
  let state := putName view state (view.readAuxU32 off)
  match putExpr view decl walk state (view.readAuxU32 (off+1)) with
  | none => none
  | some (walk, state) =>
    let count := view.readAuxU32 (off+3)
    match signatures view decl walk (updateU32LE state count) (view.readAuxU32 (off+2)) count.toUInt64 with
    | none => none
    | some (walk, state) => families view decl walk state (off+4) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def putDecl (view : EnvView) (decl : DeclRec) (walk : Walk) (state : State) : Output :=
  let state := putName view (updateByte state (0x50 + decl.kind.toUInt8)) decl.nameId
  let state := updateU32LE (updateU32LE (updateU32LE state decl.lparamsLen) decl.metaA) decl.metaB
  if decl.kind == DeclKind.induct then
    families view decl walk (updateU32LE state decl.typeExprId) decl.valExprId decl.metaB.toUInt64
  else if decl.kind == DeclKind.ax || decl.kind == DeclKind.quot then
    putExpr view decl walk state decl.typeExprId
  else if decl.kind == DeclKind.defn || decl.kind == DeclKind.thm || decl.kind == DeclKind.opaqueDecl then
    match putExpr view decl walk state decl.typeExprId with
    | none => none
    | some (walk, state) => putExpr view decl walk state decl.valExprId
  else walk.freeThen none

private def drain (view : EnvView) (walk : Walk) (state : State) (pos fuel : UInt64) : Option Digest :=
  let ⟨cache, tasks, pending⟩ := walk
  let ⟨seen, ids⟩ := pending
  if pos == ids.len then
    cache.freeThen (tasks.freeThen (seen.freeThen (ids.freeThen (some (finish state)))))
  else if fuel = 0 then
    cache.freeThen (tasks.freeThen (seen.freeThen (ids.freeThen none)))
  else
  let decl := view.readDecl (ids.get pos)
  match putDecl view decl (Walk.rejoin cache.reset tasks (Queue.rejoin seen ids)) state with
  | none => none
  | some (walk, state) => drain view walk state (pos+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def start (view : EnvView) (queue : Queue) (state : State) : Option Digest :=
  match LinU32Buf.allocTag 601 (view.numExprs.toUInt64 + view.numLevels.toUInt64) with
  | none => queue.freeThen none
  | some index =>
    match LinU32Vec.allocTag 602 160 with
    | none => index.freeThen (queue.freeThen none)
    | some rows =>
      match LinU64Vec.allocTag 603 16 with
      | none => rows.freeThen (index.freeThen (queue.freeThen none))
      | some tasks =>
        drain view ⟨⟨0, index.fill 0, rows⟩, tasks, queue⟩ state 0 view.numDecls.toUInt64

-- Bind the ordered list of root names as well as the deduplicated declarations.
-- In particular, swapping two constructors of one inductive changes the digest.
private def seed (view : EnvView) (roots : LinU32Vec) (queue : Queue) (state : State)
    (fuel : UInt64) : LinU32Vec × Option Digest :=
  if fuel = 0 then (roots, start view queue state) else
  let id := roots.get (roots.len-fuel)
  match queue.add view id with
  | none => (roots, none)
  | some queue => seed view roots queue (putName view state id) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

end Closure

open Closure

def hashDeclClosure (view : EnvView) (roots : LinU32Vec) : LinU32Vec × Option Sha256.Digest :=
  let n := if view.numDecls == 0 then 1 else view.numDecls.toUInt64
  let state := Sha256.updateU64LE (Sha256.updateByte Sha256.init 0x60) roots.len
  match LinU32Buf.allocTag 604 n with
  | none => (roots, none)
  | some seen =>
    match LinU32Vec.allocTag 605 n with
    | none => seen.freeThen (roots, none)
    | some ids => seed view roots ⟨seen.fill 0, ids⟩ state roots.len

def hashSingleClosure (view : EnvView) (rootNameId : UInt32) : Option Sha256.Digest :=
  match LinU32Vec.allocTag 606 1 with
  | none => none
  | some roots =>
    let (roots, result) := hashDeclClosure view (roots.push rootNameId)
    roots.freeThen result

-- Lean 4.36.0 Init, hashSingleClosure with each indicated root.
-- Digest words are in SHA-256 display order.
private def pinned (slot : UInt32) : Option Sha256.Digest :=
  if slot == WellKnown.Nat then
    some ⟨0x1e22ac46, 0x00a3d9b2, 0x3be06e57, 0xeac5cf4b, 0x24c56686, 0xb42a68d5, 0x2a484bc0, 0x92950cda⟩
  else if slot == WellKnown.Nat_zero then
    some ⟨0x824e329a, 0x9ea24f29, 0xc6ab2b63, 0x0702bdda, 0xcd4e4a8d, 0x207af845, 0xaa25da01, 0x289fd6a4⟩
  else if slot == WellKnown.Nat_succ then
    some ⟨0x59df2b75, 0x78dfadd5, 0xb9da4424, 0x40b2eda4, 0x2909f263, 0x2066fc18, 0x4b368b56, 0xd6e08c02⟩
  else if slot == WellKnown.Nat_add then
    some ⟨0x29fff50f, 0xa00abdd8, 0x42367a9c, 0xdbf35c88, 0x326ae47f, 0x0c9696e3, 0xa236999f, 0xf40dbe1f⟩
  else if slot == WellKnown.Nat_sub then
    some ⟨0x6181c07e, 0x55f140a0, 0x3ccc3c1e, 0x88370fed, 0xcf5155e4, 0x95725115, 0x35860048, 0x67f05274⟩
  else if slot == WellKnown.Nat_mul then
    some ⟨0xe25a5f39, 0xb4dcca41, 0xda276721, 0x4e2bcb0e, 0x54c12754, 0x1b04fe4c, 0x312cbb24, 0xdb73cf68⟩
  else if slot == WellKnown.Nat_pow then
    some ⟨0xb8047319, 0xe622b741, 0x952b06ed, 0x1935750f, 0x2b57ca5d, 0x4bcb6ea3, 0xe9df79a9, 0x1572ee1c⟩
  else if slot == WellKnown.Nat_gcd then
    some ⟨0x6e660562, 0x6bbb2365, 0x48b6a277, 0xcbb79e53, 0xca791728, 0x416ef628, 0x7d79d4a9, 0xe9cdcd7b⟩
  else if slot == WellKnown.Nat_mod then
    some ⟨0x83e3c151, 0xa82ef461, 0xc6088517, 0xc1529256, 0x389363f9, 0x16a6a84d, 0xd60a0fb8, 0x05e77a95⟩
  else if slot == WellKnown.Nat_div then
    some ⟨0x34102baa, 0xd3eee455, 0xf571e903, 0x51f56b01, 0x30f8123f, 0x713bcabf, 0x7010ca9a, 0xbe351365⟩
  else if slot == WellKnown.Nat_beq then
    some ⟨0x7c95de54, 0xed2627f7, 0xe0849c69, 0x04bd4301, 0x512f7261, 0x6d59876a, 0x55b96106, 0xcc4f9202⟩
  else if slot == WellKnown.Nat_ble then
    some ⟨0x42aec098, 0xd6fe9dd2, 0x251d72c1, 0x9d5de446, 0xa6abefc4, 0x295b23be, 0x0f68e5ae, 0xc9bc30e5⟩
  else if slot == WellKnown.Nat_land then
    some ⟨0x44795423, 0x30509ba6, 0x7d72fe2a, 0x496264fb, 0x6d63b8a3, 0xf2264147, 0x0fea0966, 0x47a11f3a⟩
  else if slot == WellKnown.Nat_lor then
    some ⟨0x74fdf2ac, 0x1568ce9a, 0x6d8ed233, 0x5a1e24b0, 0xda1e23e2, 0xf96795fb, 0x38fdc104, 0x3fb2b34f⟩
  else if slot == WellKnown.Nat_xor then
    some ⟨0x4ea4912b, 0xf0f71b00, 0xdd202153, 0xb80083f6, 0xfb78f179, 0x6d0d9786, 0xd29472d3, 0x71211d47⟩
  else if slot == WellKnown.Nat_shiftLeft then
    some ⟨0x774226c5, 0x4d4cf2f6, 0x6070f7de, 0x5305e673, 0x4854b438, 0x1e5bdbca, 0x567ac6f3, 0x45859e1e⟩
  else if slot == WellKnown.Nat_shiftRight then
    some ⟨0x4fc3d009, 0x0ec2945b, 0x6aa50267, 0x11b87bd5, 0x5a6d0ade, 0x9cb50af7, 0xd9236ce1, 0xa91f9e1f⟩
  else if slot == WellKnown.Bool then
    some ⟨0xceb9ff76, 0x3c75e4a8, 0x23a089b8, 0x32ac0759, 0x407216f5, 0x4b44b764, 0x4ca0d1ab, 0xfea6b137⟩
  else if slot == WellKnown.Bool_false then
    some ⟨0x72fe2d5d, 0xd895bafb, 0x7c1d4020, 0x774683ed, 0x00e1f2e5, 0x4aa4e45c, 0x80c1646e, 0xe4b1116c⟩
  else if slot == WellKnown.Bool_true then
    some ⟨0x3e6d0a9f, 0x2cd80c0a, 0xf5bcb1b5, 0xbaf9ecd3, 0xa706d04b, 0x38752093, 0x0a5dc84c, 0xb706527b⟩
  else if slot == WellKnown.String then
    some ⟨0x5ba19d9e, 0xe8b15760, 0x733a4449, 0x92d43b87, 0xf6affe47, 0xa7c88a4c, 0x286bef03, 0xed13b9e7⟩
  else if slot == WellKnown.String_ofByteArray then
    some ⟨0x9bad0e26, 0xd915c8ea, 0xd928a601, 0x52f6b76a, 0xde07fa1d, 0x9153d472, 0xea16f33a, 0x22ca557a⟩
  else if slot == WellKnown.ByteArray then
    some ⟨0x5227dfc9, 0x50f8b1d8, 0x803e37db, 0x35f0d26b, 0x0f08377d, 0x37fe6a40, 0x78f7ee1f, 0x6deae3e2⟩
  else if slot == WellKnown.ByteArray_mk then
    some ⟨0x203adc4d, 0xd0b945c2, 0x822aa6b8, 0xfe97ab66, 0x83e47ff0, 0x66e2dfa0, 0x9ffb0e0e, 0x4ae68fcd⟩
  else if slot == WellKnown.ByteArray_size then
    some ⟨0xce8dc51c, 0xee24ece0, 0x06296284, 0xb2065d0b, 0x2b1f1fb3, 0x60bec2b0, 0x7760d84a, 0x531df130⟩
  else if slot == WellKnown.Array then
    some ⟨0xcd16eced, 0x41045030, 0x16057f3a, 0x3495c451, 0x3f719522, 0xec10a984, 0x9130986a, 0x46b5eb9e⟩
  else if slot == WellKnown.Array_mk then
    some ⟨0x8170d770, 0xcd9224af, 0x974dde56, 0x7f1a1705, 0x345d467a, 0x43a589c0, 0x740a2808, 0xf21379cd⟩
  else if slot == WellKnown.List then
    some ⟨0xde85dd67, 0x7911094c, 0xa0b5a4d6, 0xe0a57b4d, 0x765c9403, 0xc6832a83, 0x127e2755, 0xb39f98c1⟩
  else if slot == WellKnown.List_nil then
    some ⟨0x0b23a49b, 0x3e50b810, 0x3a7fc2f1, 0x77384239, 0x54805a85, 0x225ea135, 0xf532773f, 0x71b7814a⟩
  else if slot == WellKnown.List_cons then
    some ⟨0xd42bb78b, 0x40aebab1, 0x213caf7d, 0x75e0b735, 0x7aa46b74, 0xbfb0d937, 0xb0757119, 0x8fa48bb2⟩
  else if slot == WellKnown.UInt8 then
    some ⟨0xd6be290c, 0x8637220a, 0xd39d091d, 0x956748fa, 0xc6ebbe96, 0x36915011, 0xfe5f61cc, 0x8342cf3e⟩
  else if slot == WellKnown.UInt8_ofNat then
    some ⟨0x9196b29b, 0xab1165fe, 0xf58cd81a, 0x65d0bc19, 0x1a14148b, 0xd3f7d34d, 0x44ca2fc8, 0x329fe387⟩
  else if slot == WellKnown.eagerReduce then
    some ⟨0x9ff1242f, 0x9530de39, 0x59fbc6ae, 0xec29f237, 0xf929e457, 0x7331e4a4, 0x53c65214, 0xaac49209⟩
  else none

private def verifySlots (view : EnvView) (fuel : UInt64) : Bool :=
  if fuel = 0 then true else
  let slot := WellKnown.eagerReduce + 1 - fuel.toUInt32
  let id := view.readWellKnown slot
  let ok := if id == NONE_ID || (view.findConst id).isNone then true
    else match pinned slot with
      | none => false
      | some expected => hashSingleClosure view id == some expected
  if ok then verifySlots view (fuel-1) else false
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def bang : ByteArray := "ByteArray.getAsNat!".toUTF8

/-- In Lean 4.36.0 neither ByteArray getter is declared by Init. Reject
both before dispatching to any of the pinned reducer definitions. -/
def checkMagicReducers (view : EnvView) : Bool :=
  let getter := view.readWellKnown WellKnown.ByteArray_getAsNat
  if getter != NONE_ID && (view.findConst getter).isSome then false
  else if (findConstByStr view (RoBytes.ofByteArray bang)).isSome then false
  else verifySlots view (WellKnown.eagerReduce + 1 - WellKnown.Nat).toUInt64

/- Test fixtures only. Feed the structural parser actual KEXP records, then
supply the primitive and inductive constant records normally added in phase one.
A failed parse or seal fails even a negative guard. -/
namespace Tests

private def fixture (names : List (UInt32 × String)) (aux : List UInt32)
    (levels : List LevelRec) (nodes : List ExprRec) (decls : List DeclRec)
    (extra : List ConstRec := []) (ctors : List UInt32 := []) : Option EnvView := do
  let nb := names.foldl (fun n item => n + item.2.utf8ByteSize) 0
  let nn := names.length + 1
  let layout := sectionOffsets nn levels.length nodes.length decls.length nb aux.length
  let mut b ← LinBuf.alloc layout.fileSize.toUInt64
  for x in [magic, version, 0, 0, nn.toUInt32, levels.length.toUInt32, nodes.length.toUInt32,
      decls.length.toUInt32, nb.toUInt32, aux.length.toUInt32] do
    b := b.writeU32LE x
  b := ((b.writeU64LE 0).writeU64LE 0).writeU64LE (layout.fileSize.toUInt64-64)
  for (_, s) in names do
    b := b.copyFromRo (RoBytes.ofByteArray s.toUTF8) 0 s.utf8ByteSize.toUInt64
  b := Phase1Env.pad b (layout.auxU32Pool.toUInt64-b.len)
  for x in aux do b := b.writeU32LE x
  b := Phase1Env.pad b (layout.names.toUInt64+16-b.len)
  let mut off := 0
  for (p, s) in names do
    for x in [NameTag.str, p, off, s.utf8ByteSize.toUInt32] do b := b.writeU32LE x
    off := off + s.utf8ByteSize.toUInt32
  for l in levels do
    for x in [l.tag, l.a, l.b, 0] do b := b.writeU32LE x
  for e in nodes do
    for x in [e.tag, e.a, e.b, e.c, e.d, e.e] do b := b.writeU32LE x
  for d in decls do
    for x in [d.kind, d.nameId, d.lparamsOff, d.lparamsLen, d.typeExprId, d.valExprId,
        d.metaA, d.metaB] do b := b.writeU32LE x
  let (src, hdrs, cs, wk) ← KexpParse.parseKexpTrusted b.toRoBytes
  let mut env ← Phase1Env.ofParsed src hdrs.toRoBytes cs wk
  for c in extra do env ← env.addConst c
  for name in ctors do env ← env.addInductAux name
  return EnvView.ofRoBytes (← env.sealToLinBuf).toRoBytes

private def sortE (id : UInt32) : ExprRec := ⟨ExprTag.sort,id,0,0,0,0⟩
private def bv (i : UInt32) : ExprRec := ⟨ExprTag.bvar,i,0,0,0,0⟩
private def app (f a : UInt32) : ExprRec := ⟨ExprTag.app,f,a,0,0,0⟩
private def pi (a b : UInt32) (info := BinderTag.explicit) : ExprRec := ⟨ExprTag.forallE,0,info,a,b,0⟩
private def ref (id : UInt32) (n : UInt32 := 0) (off : UInt32 := 0) : ExprRec :=
  ⟨ExprTag.const,id,off,n,0,0⟩
private def ax (name ty : UInt32) (n : UInt32 := 0) : DeclRec := ⟨DeclKind.ax,name,0,n,ty,0,0,0⟩
private def zero : LevelRec := ⟨LevelTag.zero,0,0⟩
private def one : LevelRec := ⟨LevelTag.succ,0,0⟩

private inductive Change where
  | canonical | propext | extraRefl | iff | nonempty | choice
  deriving BEq

private def axioms (change : Change) : Option EnvView :=
  let nc := if change == .extraRefl then 2 else 1
  let iffTy := if change == .iff then 16 else 17
  let neCtor := if change == .nonempty then 36 else 40
  let impl := BinderTag.implicit
  fixture [(0,"u"),(0,"Eq"),(2,"refl"),(0,"Iff"),(4,"intro"),(0,"Nonempty"),(6,"intro"),
      (0,"Quot"),(8,"mk"),(0,"propext"),(8,"sound"),(0,"Classical"),(12,"choice"),(2,"other")]
    [1,2, 2,9,14,nc, 4,iffTy,18,1, 6,36,20,1, 3,15,14,15, 5,26, 7,neCtor]
    [zero,⟨LevelTag.param,1,0⟩,one]
    [sortE 0,sortE 1,bv 0,bv 1,bv 2,bv 3,bv 4,
     -- 7–15: α → α → Prop, Eq and Eq.refl
     pi 3 0,pi 2 7,pi 1 8 impl,ref 2 1,app 10 3,app 11 2,app 12 2,pi 2 13,pi 1 14 impl,
     -- 16–26: Iff and Iff.intro
     pi 0 0,pi 0 16,pi 3 3,pi 3 5,ref 4,app 20 5,app 21 4,pi 19 22,pi 18 23,
     pi 0 24 impl,pi 0 25 impl,
     -- 27–35: propext
     app 20 3,app 27 2,ref 2 1 1,app 29 0,app 30 4,app 31 3,pi 28 32,pi 0 33 impl,pi 0 34 impl,
     -- 36–43: Nonempty, Nonempty.intro and Classical.choice
     pi 1 0,ref 6 1,app 37 3,pi 2 38,pi 1 39 impl,app 37 2,pi 41 3,pi 1 42 impl,
     -- 44–61: Quot.sound, then the types of Quot and Quot.mk
     app 4 3,app 44 2,ref 8 1,app 46 6,app 47 5,ref 9 1,app 49 6,app 50 5,app 51 4,
     app 51 3,app 10 48,app 54 52,app 55 53,pi 45 56,pi 4 57 impl,pi 3 58 impl,
     pi 8 59 impl,pi 1 60 impl,pi 8 1,pi 1 62 impl,app 46 4,app 64 3,pi 3 65,pi 8 66,pi 1 67 impl]
    [⟨5,2,0,1,2,2,0,1⟩,⟨5,4,0,0,2,6,0,1⟩,⟨5,6,0,1,1,10,0,1⟩,⟨4,8,0,1,63,0,0,0⟩,
     ax 10 (if change == .propext then 0 else 35),ax 11 61 1,if change == .choice then ax 13 0 else ax 13 43 1]
    ([⟨5,0,2,0,1,9,NONE_ID,1,2,0,nc,0⟩,⟨6,0,3,0,1,15,2,0,2,0,0,0⟩,
      ⟨5,1,4,0,0,iffTy,NONE_ID,0,2,nc,1,0⟩,⟨6,1,5,0,0,26,4,2,2,0,0,0⟩,
      ⟨5,2,6,0,1,36,NONE_ID,0,1,nc+1,1,0⟩,⟨6,2,7,0,1,neCtor,6,1,1,0,0,0⟩,
      ⟨4,3,8,0,1,63,NONE_ID,0,0,0,0,0⟩,⟨4,3,9,0,1,68,NONE_ID,1,0,0,0,0⟩] ++
      if nc == 2 then [⟨6,0,14,0,1,15,2,0,2,1,0,0⟩] else [])
    (if nc == 2 then [3,14,5,7] else [3,5,7])

private def allowed (change : Change) (idx : UInt32) : Option Bool := do
  let v ← axioms change
  return checkAllowedAxiom v (v.readDecl idx)

#guard allowed .canonical 4 == some true
#guard allowed .canonical 5 == some true
#guard allowed .canonical 6 == some true
#guard allowed .propext 4 == some false
#guard allowed .extraRefl 4 == some false
#guard allowed .extraRefl 5 == some false
#guard allowed .iff 4 == some false
#guard allowed .nonempty 6 == some false
#guard allowed .choice 6 == some false

private def poly (binder param : UInt32) (metadata edit : Bool) : Option Sha256.Digest := do
  let v ← fixture [(0,"F"),(0,"x"),(0,"y"),(0,"u"),(0,"v")] [param]
    [zero,⟨LevelTag.param,param,0⟩]
    [sortE 1,sortE 0,⟨ExprTag.forallE,binder,0,0,if edit then 1 else 0,0⟩,
     ⟨ExprTag.mdata,2,0,0,0,0⟩] [ax 1 (if metadata then 3 else 2) 1]
  hashSingleClosure v 1

#guard Id.run do
  let some base := poly 2 4 false false | return false
  let some renamed := poly 3 4 false false | return false
  let some renamedLevel := poly 2 5 false false | return false
  let some wrapped := poly 2 4 true false | return false
  let some changed := poly 2 4 false true | return false
  return base.beq renamed && base.beq renamedLevel && base.beq wrapped && !base.beq changed

private def missing (e : ExprRec) : Bool := Id.run do
  let some v := fixture [(0,"F"),(0,"absent")] [] [zero] [sortE 0,e] [ax 1 1] | return false
  return (hashSingleClosure v 1).isNone && (hashSingleClosure v 2).isNone &&
    (hashSingleClosure v NONE_ID).isNone

#guard missing (ref 2)
#guard missing ⟨ExprTag.proj,2,0,0,0,0⟩
#guard missing ⟨ExprTag.litNat,0,0,0,0,1⟩
#guard missing ⟨ExprTag.litStr,0,0,0,0,0⟩
#guard missing ⟨ExprTag.litByteArray,0,0,0,0,0⟩

-- Two declarations share Sort u. In the second one u can instead refer
-- to index 1. Its digest must be computed in that declaration's scope.
private def pairHash (swap : Bool) : Option Sha256.Digest := do
  let v ← fixture [(0,"A"),(0,"B"),(0,"u"),(0,"v")] [3,4,4,3] [zero,⟨LevelTag.param,3,0⟩]
    [sortE 1] [ax 1 0 2,⟨DeclKind.ax,2,if swap then 2 else 0,2,0,0,0,0⟩]
  let roots ← LinU32Vec.alloc 2
  let (roots, result) := hashDeclClosure v ((roots.push 1).push 2)
  if roots.len != 2 || roots.get 0 != 1 || roots.get 1 != 2 then roots.freeThen none
  else roots.freeThen result

#guard Id.run do
  let some a := pairHash false | return false
  let some b := pairHash true | return false
  return a != b

private def natView (spoof : Bool) : Option EnvView :=
  -- Keep both names and the arity, but substitute Type for Nat in the
  -- domain of succ in the negative case.
  fixture [(0,"Nat"),(1,"zero"),(1,"succ")] [1,0,4,2,2,1,3,2]
    [zero,one] [sortE 1,ref 1,pi (if spoof then 0 else 1) 1]
    [⟨DeclKind.induct,1,0,0,0,0,0,1⟩]
    [⟨5,0,1,0,0,0,NONE_ID,0,0,0,2,0⟩,⟨6,0,2,0,0,1,1,0,0,0,0,0⟩,
     ⟨6,0,3,0,0,2,1,1,0,1,0,0⟩] [2,3]

#guard (natView false).map checkMagicReducers == some true
#guard (natView true).map checkMagicReducers == some false

private def forbidden (component : String) : Option Bool := do
  let v ← fixture [(0,"ByteArray"),(1,component)] [] [zero] [sortE 0] [ax 2 0]
  return checkMagicReducers v

#guard forbidden "getAsNat" == some false
#guard forbidden "getAsNat!" == some false

end Tests

end LambekKernel.AxiomCheck
