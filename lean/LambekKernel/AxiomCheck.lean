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

private def isOne (view : EnvView) (id : UInt32) : Bool :=
  let level := view.readLevel id
  level.tag == LevelTag.succ && level.a == 0

private def isMaxOneParam (view : EnvView) (id param : UInt32) : Bool :=
  let level := view.readLevel id
  level.tag == LevelTag.max &&
    ((isOne view level.a && isParam view level.b param) ||
     (isParam view level.a param && isOne view level.b))

private def isTypeSort (view : EnvView) (id : UInt32) : Bool :=
  let node := expr view id
  node.tag == ExprTag.sort && isOne view node.a

private def isConst0 (view : EnvView) (id name : UInt32) : Bool :=
  let node := expr view id
  node.tag == ExprTag.const && node.a == name && node.c == 0

private def isSuccParam (view : EnvView) (id param : UInt32) : Bool :=
  let level := view.readLevel id
  level.tag == LevelTag.succ && isParam view level.a param

private def sortBinder (view : EnvView) (binder : ExprRec) (param : UInt32) : Bool :=
  if binder.tag != ExprTag.forallE then false else
  let dom := expr view binder.c
  dom.tag == ExprTag.sort && isParam view dom.a param

private def typeBinder (view : EnvView) (binder : ExprRec) (param : UInt32) : Bool :=
  if binder.tag != ExprTag.forallE then false else
  let dom := expr view binder.c
  dom.tag == ExprTag.sort && isSuccParam view dom.a param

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
  let eqHead := expr view base.a
  return base.tag == ExprTag.app && quotApp view base.b quot param &&
    eqHead.tag == ExprTag.const && eqHead.a == view.readWellKnown WellKnown.Eq &&
    eqHead.c == 1 && isMaxOneParam view (view.readAuxU32 eqHead.b) param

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

@[inline] private def putDigest (state : State) (digest : Digest) : State :=
  Sha256.updateDigestLE state digest

private def paramIndex (view : EnvView) (name off idx : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  if view.readAuxU32 (off+idx) == name then idx else paramIndex view name off (idx+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

-- Compact generation-stamped open-addressing hash table for active declaration
-- digests. Avoids O(numExprs) zero-fill allocation on large libraries like mathlib
-- while resetting in O(1) per declaration and preserving exact digest results.
private structure Cache where
  visitGen : UInt32
  index : LinU64Buf
  rows : LinU32Vec

@[noinline] private def Cache.rejoin (visitGen : UInt32) (index : LinU64Buf) (rows : LinU32Vec) : Cache :=
  ⟨visitGen, index, rows⟩

private def Cache.reset (cache : Cache) : Cache :=
  let ⟨gen, index, rows⟩ := cache
  if gen + 1 == 0 then ⟨1, index.fill 0, rows.clear⟩
  else ⟨gen + 1, index, rows.clear⟩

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

@[inline] private def cacheHash (key : UInt32) (mask : UInt64) : UInt64 :=
  let x := key.toUInt64 * 0x9e3779b185ebca87
  (x ^^^ (x >>> 32)) &&& mask

private def cacheProbe (index : LinU64Buf) (rows : LinU32Vec) (gen key : UInt32)
    (slot mask fuel : UInt64) : LinU64Buf × LinU32Vec × UInt64 × UInt64 :=
  if fuel = 0 then (index, rows, slot, 0) else
  let w := index.get slot
  if (w >>> 32).toUInt32 != gen then (index, rows, slot, 0) else
  let rowIdx1 := w.toUInt32.toUInt64
  let pos := 10 * (rowIdx1 - 1)
  if rows.get pos == key then (index, rows, slot, rowIdx1)
  else cacheProbe index rows gen key ((slot + 1) &&& mask) mask (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def cacheInsertOnly (index : LinU64Buf) (gen : UInt32) (rowIdx1 : UInt32)
    (slot mask fuel : UInt64) : LinU64Buf :=
  if fuel = 0 then index else
  let w := index.get slot
  if (w >>> 32).toUInt32 != gen then
    index.set slot (rowIdx1.toUInt64 ||| (gen.toUInt64 <<< 32))
  else cacheInsertOnly index gen rowIdx1 ((slot + 1) &&& mask) mask (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def cacheRehashLoop (index : LinU64Buf) (rows : LinU32Vec) (gen : UInt32)
    (i count mask : UInt64) : LinU64Buf × LinU32Vec :=
  if count = 0 then (index, rows) else
  let key := rows.get (10 * i)
  let slot := cacheHash key mask
  let index := cacheInsertOnly index gen (i + 1).toUInt32 slot mask (mask + 1)
  cacheRehashLoop index rows gen (i + 1) (count - 1) mask
termination_by count.toNat
decreasing_by exact pred64_lt (by assumption)

private def cacheSlot (_view : EnvView) (key : UInt32) : UInt64 := key.toUInt64

private def Cache.contains (cache : Cache) (_slot : UInt64) (key : UInt32) : Cache × Bool :=
  let ⟨gen, index, rows⟩ := cache
  let mask := index.len - 1
  let (index, rows, _, hit) := cacheProbe index rows gen key (cacheHash key mask) mask index.len
  (Cache.rejoin gen index rows, hit != 0)

private def Cache.read (cache : Cache) (_view : EnvView) (key : UInt32) : Cache × Digest :=
  let ⟨gen, index, rows⟩ := cache
  let mask := index.len - 1
  let (index, rows, _, hit) := cacheProbe index rows gen key (cacheHash key mask) mask index.len
  let pos := if hit == 0 then 0 else 10 * (hit - 1)
  let digest := ⟨rows.get (pos+2), rows.get (pos+3), rows.get (pos+4), rows.get (pos+5),
    rows.get (pos+6), rows.get (pos+7), rows.get (pos+8), rows.get (pos+9)⟩
  (Cache.rejoin gen index rows, digest)

private def Cache.save (cache : Cache) (_slot : UInt64) (key : UInt32) (digest : Digest) :
    Option Cache :=
  let ⟨gen, index, rows⟩ := cache
  let used := rows.len / 10
  let grown : Option (LinU64Buf × LinU32Vec) :=
    if (used + 1) * 2 < index.len then some (index, rows)
    else
      let newCap := index.len * 2
      match LinU64Buf.allocTag 601 newCap with
      | none => index.freeThen (rows.freeThen none)
      | some fresh =>
        let (fresh, rows) := cacheRehashLoop (fresh.fill 0) rows gen 0 used (newCap - 1)
        index.freeThen (some (fresh, rows))
  match grown with
  | none => none
  | some (index, rows) =>
    match rows.reserve 10 with
    | none => index.freeThen none
    | some rows =>
      let rowIdx1 := (rows.len / 10 + 1).toUInt32
      let mask := index.len - 1
      let (index, rows, slot, _) := cacheProbe index rows gen key (cacheHash key mask) mask index.len
      let index := index.set slot (rowIdx1.toUInt64 ||| (gen.toUInt64 <<< 32))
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
    let info := if node.tag == ExprTag.letE then node.e else 0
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
  let state := updateU32LE (putName view state (view.readAuxU32 off)) (view.readAuxU32 (off+4))
  match putExpr view decl walk state (view.readAuxU32 (off+1)) with
  | none => none
  | some (walk, state) =>
    let count := view.readAuxU32 (off+3)
    match signatures view decl walk (updateU32LE state count) (view.readAuxU32 (off+2)) count.toUInt64 with
    | none => none
    | some (walk, state) => families view decl walk state (off+5) (fuel-1)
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
  match LinU64Buf.allocTag 601 4096 with
  | none => queue.freeThen none
  | some index =>
    match LinU32Vec.allocTag 602 160 with
    | none => index.freeThen (queue.freeThen none)
    | some rows =>
      match LinU64Vec.allocTag 603 16 with
      | none => rows.freeThen (index.freeThen (queue.freeThen none))
      | some tasks =>
        drain view ⟨⟨1, index.fill 0, rows⟩, tasks, queue⟩ state 0 view.numDecls.toUInt64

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

-- Multi-root closure hashing session that memoizes each declaration's root
-- expression digests and deduplicated dependency list once across all roots.
private def completeKeep (view : EnvView) (decl : DeclRec) (cache : Cache) (key : UInt32) :
    Cache × Option (Digest × UInt32) :=
  let kids := children view key
  if key >= LOCAL_BIT then
    match levelPrefix view decl (view.readLevel (key-LOCAL_BIT)) with
    | none => (cache, none)
    | some state =>
      let (cache, digest) := foldChildren view cache state kids kids.count.toUInt64
      (cache, some (digest, 0))
  else
    let node := view.readExpr key
    if node.tag == ExprTag.mdata then
      let (cache, digest) := cache.read view node.a
      (cache, some (digest, 0))
    else
      match exprPrefix view node with
      | none => (cache, none)
      | some (state, dep) =>
        let (cache, digest) := foldChildren view cache state kids kids.count.toUInt64
        (cache, some (digest, dep))

private structure DeclCache where
  declState : LinU32Buf
  declMeta : LinU32Vec
  digPool : LinU32Vec
  depPool : LinU32Vec
  depSeen : LinU32Buf

@[noinline] private def DeclCache.rejoin (declState : LinU32Buf)
    (declMeta digPool depPool : LinU32Vec) (depSeen : LinU32Buf) : DeclCache :=
  ⟨declState, declMeta, digPool, depPool, depSeen⟩

private def DeclCache.freeThen {α : Type} (dc : DeclCache) (r : α) : α :=
  let ⟨ds, dm, dg, dp, dseen⟩ := dc
  ds.freeThen (dm.freeThen (dg.freeThen (dp.freeThen (dseen.freeThen r))))

private structure SlotQueue where
  slotGen : UInt32
  slotSeen : LinU32Buf
  ids : LinU32Vec

@[noinline] private def SlotQueue.rejoin (slotGen : UInt32) (slotSeen : LinU32Buf)
    (ids : LinU32Vec) : SlotQueue :=
  ⟨slotGen, slotSeen, ids⟩

private def SlotQueue.freeThen {α : Type} (q : SlotQueue) (r : α) : α :=
  let ⟨_, s, i⟩ := q
  s.freeThen (i.freeThen r)

private structure CollectState where
  cache : Cache
  tasks : LinU64Vec
  depSeen : LinU32Buf
  depPool : LinU32Vec

@[noinline] private def CollectState.rejoin (cache : Cache) (tasks : LinU64Vec)
    (depSeen : LinU32Buf) (depPool : LinU32Vec) : CollectState :=
  ⟨cache, tasks, depSeen, depPool⟩

private inductive CollectStep where
  | done (cs : CollectState)
  | cont (cs : CollectState)
  | bad (cs : CollectState)
  | oom

private def stepCollect (view : EnvView) (decl : DeclRec) (depGen : UInt32)
    (cs : CollectState) : CollectStep :=
  let ⟨cache, tasks, depSeen, depPool⟩ := cs
  if tasks.len == 0 then .done (CollectState.rejoin cache tasks depSeen depPool) else
  let pos := tasks.len - 1
  let task := tasks.get pos
  let tasks := tasks.truncate pos
  let key := task.toUInt32
  let slot := cacheSlot view key
  if task >>> 32 != 0 then
    let (cache, res) := completeKeep view decl cache key
    match res with
    | none => .bad (CollectState.rejoin cache tasks depSeen depPool)
    | some (digest, dep) =>
      match cache.save slot key digest with
      | none => tasks.freeThen (depSeen.freeThen (depPool.freeThen .oom))
      | some cache =>
        if dep == 0 then .cont (CollectState.rejoin cache tasks depSeen depPool)
        else if dep >= view.numNames then .bad (CollectState.rejoin cache tasks depSeen depPool)
        else
          match view.findConst dep with
          | none => .bad (CollectState.rejoin cache tasks depSeen depPool)
          | some c =>
            if c.declIdx >= view.numDecls then .bad (CollectState.rejoin cache tasks depSeen depPool)
            else if depSeen.get c.declIdx.toUInt64 == depGen then
              .cont (CollectState.rejoin cache tasks depSeen depPool)
            else
              match depPool.reserve 1 with
              | none => cache.freeThen (tasks.freeThen (depSeen.freeThen .oom))
              | some depPool =>
                .cont (CollectState.rejoin cache tasks (depSeen.set c.declIdx.toUInt64 depGen)
                  (depPool.push c.declIdx))
  else
    let (cache, hit) := cache.contains slot key
    if hit then .cont (CollectState.rejoin cache tasks depSeen depPool) else
    let kids := children view key
    let count := kids.count.toUInt64
    match tasks.reserve (1 + count) with
    | none => cache.freeThen (depSeen.freeThen (depPool.freeThen .oom))
    | some tasks =>
      .cont (CollectState.rejoin cache (schedule view (tasks.push (task + 0x100000000)) kids count)
        depSeen depPool)

private inductive CollectPostRes where
  | done (cs : CollectState)
  | bad (cs : CollectState)
  | oom

@[noinline] private def CollectPostRes.doneOf (cs : CollectState) : CollectPostRes := .done cs
@[noinline] private def CollectPostRes.badOf (cs : CollectState) : CollectPostRes := .bad cs

private def postorderCollect (view : EnvView) (decl : DeclRec) (depGen : UInt32)
    (cs : CollectState) (fuel : UInt64) : CollectPostRes :=
  if fuel = 0 then CollectPostRes.badOf cs else
  match stepCollect view decl depGen cs with
  | .done cs1 => CollectPostRes.doneOf cs1
  | .cont cs1 => postorderCollect view decl depGen cs1 (fuel-1)
  | .bad cs1 => CollectPostRes.badOf cs1
  | .oom => .oom
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private inductive CollectExprRes where
  | ok (cs : CollectState) (digPool : LinU32Vec)
  | bad (cs : CollectState) (digPool : LinU32Vec)
  | oom

@[noinline] private def CollectExprRes.okOf (cs : CollectState) (digPool : LinU32Vec) :
    CollectExprRes := .ok cs digPool

@[noinline] private def CollectExprRes.badOf (cs : CollectState) (digPool : LinU32Vec) :
    CollectExprRes := .bad cs digPool

@[noinline] private def collectExpr (view : EnvView) (decl : DeclRec) (depGen : UInt32)
    (cs : CollectState) (digPool : LinU32Vec) (id : UInt32) : CollectExprRes :=
  let ⟨cache, tasks, depSeen, depPool⟩ := cs
  let tasks := tasks.truncate 0
  match tasks.reserve 1 with
  | none => cache.freeThen (depSeen.freeThen (depPool.freeThen (digPool.freeThen .oom)))
  | some tasks =>
    match postorderCollect view decl depGen ⟨cache, tasks.push id.toUInt64, depSeen, depPool⟩
        (walkFuel view) with
    | .oom => digPool.freeThen .oom
    | .bad cs1 => CollectExprRes.badOf cs1 digPool
    | .done ⟨cache1, tasks1, depSeen1, depPool1⟩ =>
      let (cache1, d) := cache1.read view id
      match digPool.reserve 8 with
      | none => cache1.freeThen (tasks1.freeThen (depSeen1.freeThen (depPool1.freeThen .oom)))
      | some digPool =>
        let digPool := (((digPool.push d.h0).push d.h1).push d.h2).push d.h3
        let digPool := (((digPool.push d.h4).push d.h5).push d.h6).push d.h7
        CollectExprRes.okOf (CollectState.rejoin cache1 tasks1 depSeen1 depPool1) digPool

private def collectSignatures (view : EnvView) (decl : DeclRec) (depGen : UInt32)
    (cs : CollectState) (digPool : LinU32Vec) (off : UInt32) (fuel : UInt64) : CollectExprRes :=
  if fuel = 0 then CollectExprRes.okOf cs digPool else
  match collectExpr view decl depGen cs digPool (view.readAuxU32 (off+1)) with
  | .oom => .oom
  | .bad cs1 digPool1 => CollectExprRes.badOf cs1 digPool1
  | .ok cs1 digPool1 => collectSignatures view decl depGen cs1 digPool1 (off+2) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def collectFamilies (view : EnvView) (decl : DeclRec) (depGen : UInt32)
    (cs : CollectState) (digPool : LinU32Vec) (off : UInt32) (fuel : UInt64) : CollectExprRes :=
  if fuel = 0 then CollectExprRes.okOf cs digPool else
  match collectExpr view decl depGen cs digPool (view.readAuxU32 (off+1)) with
  | .oom => .oom
  | .bad cs1 digPool1 => CollectExprRes.badOf cs1 digPool1
  | .ok cs1 digPool1 =>
    let count := view.readAuxU32 (off+3)
    match collectSignatures view decl depGen cs1 digPool1 (view.readAuxU32 (off+2)) count.toUInt64 with
    | .oom => .oom
    | .bad cs2 digPool2 => CollectExprRes.badOf cs2 digPool2
    | .ok cs2 digPool2 => collectFamilies view decl depGen cs2 digPool2 (off+5) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] private def collectDeclRoots (view : EnvView) (decl : DeclRec) (depGen : UInt32)
    (cs : CollectState) (digPool : LinU32Vec) : CollectExprRes :=
  if decl.kind == DeclKind.induct then
    collectFamilies view decl depGen cs digPool decl.valExprId decl.metaB.toUInt64
  else if decl.kind == DeclKind.ax || decl.kind == DeclKind.quot then
    collectExpr view decl depGen cs digPool decl.typeExprId
  else if decl.kind == DeclKind.defn || decl.kind == DeclKind.thm ||
      decl.kind == DeclKind.opaqueDecl then
    match collectExpr view decl depGen cs digPool decl.typeExprId with
    | .oom => .oom
    | .bad cs1 digPool1 => CollectExprRes.badOf cs1 digPool1
    | .ok cs1 digPool1 => collectExpr view decl depGen cs1 digPool1 decl.valExprId
  else CollectExprRes.badOf cs digPool

private def computeDecl (view : EnvView) (dIdx : UInt32) (cache : Cache) (tasks : LinU64Vec)
    (dc : DeclCache) : Option (Cache × LinU64Vec × DeclCache × Bool) :=
  let ⟨declState, declMeta, digPool, depPool, depSeen⟩ := dc
  let decl := view.readDecl dIdx
  let digOff := digPool.len
  let depOff := depPool.len
  let depGen := dIdx + 1
  let cs := CollectState.rejoin cache.reset tasks depSeen depPool
  match collectDeclRoots view decl depGen cs digPool with
  | .oom => declState.freeThen (declMeta.freeThen none)
  | .bad ⟨cache1, tasks1, depSeen1, depPool1⟩ digPool1 =>
    let declState := declState.set dIdx.toUInt64 1
    let dc := DeclCache.rejoin declState declMeta (digPool1.truncate digOff)
      (depPool1.truncate depOff) depSeen1
    some (cache1, tasks1.truncate 0, dc, false)
  | .ok ⟨cache1, tasks1, depSeen1, depPool1⟩ digPool1 =>
    let depLen := depPool1.len - depOff
    if digOff > 0xffffffff || depOff > 0xffffffff || depLen > 0xffffffff then
      let declState := declState.set dIdx.toUInt64 1
      let dc := DeclCache.rejoin declState declMeta (digPool1.truncate digOff)
        (depPool1.truncate depOff) depSeen1
      some (cache1, tasks1.truncate 0, dc, false)
    else
      match declMeta.reserve 3 with
      | none =>
        cache1.freeThen (tasks1.freeThen (declState.freeThen (digPool1.freeThen
          (depPool1.freeThen (depSeen1.freeThen none)))))
      | some declMeta =>
        let metaIdx := (declMeta.len / 3).toUInt32
        let declMeta := ((declMeta.push digOff.toUInt32).push depOff.toUInt32).push depLen.toUInt32
        let declState := declState.set dIdx.toUInt64 (metaIdx + 2)
        let dc := DeclCache.rejoin declState declMeta digPool1 depPool1 depSeen1
        some (cache1, tasks1.truncate 0, dc, true)

@[inline] private def putPooledDigest (state : State) (digPool : LinU32Vec) (off : UInt64) : State :=
  putDigest state ⟨digPool.get off, digPool.get (off+1), digPool.get (off+2), digPool.get (off+3),
    digPool.get (off+4), digPool.get (off+5), digPool.get (off+6), digPool.get (off+7)⟩

private def replaySignatures (view : EnvView) (state : State) (digPool : LinU32Vec)
    (off : UInt32) (digPos fuel : UInt64) : LinU32Vec × State × UInt64 :=
  if fuel = 0 then (digPool, state, digPos) else
  let state := putName view state (view.readAuxU32 off)
  let state := putPooledDigest state digPool digPos
  replaySignatures view state digPool (off+2) (digPos+8) (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def replayFamilies (view : EnvView) (state : State) (digPool : LinU32Vec)
    (off : UInt32) (digPos fuel : UInt64) : LinU32Vec × State × UInt64 :=
  if fuel = 0 then (digPool, state, digPos) else
  let state := updateU32LE (putName view state (view.readAuxU32 off)) (view.readAuxU32 (off+4))
  let state := putPooledDigest state digPool digPos
  let count := view.readAuxU32 (off+3)
  let (digPool, state, digPos) := replaySignatures view (updateU32LE state count) digPool
    (view.readAuxU32 (off+2)) (digPos+8) count.toUInt64
  replayFamilies view state digPool (off+5) digPos (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def replayDecl (view : EnvView) (decl : DeclRec) (state : State) (digPool : LinU32Vec)
    (digOff : UInt64) : LinU32Vec × State :=
  let state := putName view (updateByte state (0x50 + decl.kind.toUInt8)) decl.nameId
  let state := updateU32LE (updateU32LE (updateU32LE state decl.lparamsLen) decl.metaA) decl.metaB
  if decl.kind == DeclKind.induct then
    let (digPool, state, _) := replayFamilies view (updateU32LE state decl.typeExprId) digPool
      decl.valExprId digOff decl.metaB.toUInt64
    (digPool, state)
  else if decl.kind == DeclKind.ax || decl.kind == DeclKind.quot then
    (digPool, putPooledDigest state digPool digOff)
  else
    let state := putPooledDigest state digPool digOff
    (digPool, putPooledDigest state digPool (digOff+8))

private def enqueueDeps (depPool : LinU32Vec) (q : SlotQueue) (pos fuel : UInt64) :
    Option (LinU32Vec × SlotQueue) :=
  if fuel = 0 then some (depPool, q) else
  let di := depPool.get pos
  let ⟨gen, seen, ids⟩ := q
  if seen.get di.toUInt64 == gen then
    enqueueDeps depPool (SlotQueue.rejoin gen seen ids) (pos+1) (fuel-1)
  else
    match ids.reserve 1 with
    | none => depPool.freeThen (seen.freeThen none)
    | some ids =>
      enqueueDeps depPool (SlotQueue.rejoin gen (seen.set di.toUInt64 gen) (ids.push di))
        (pos+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private structure Session where
  cache : Cache
  tasks : LinU64Vec
  decls : DeclCache
  queue : SlotQueue

@[noinline] private def Session.rejoin (cache : Cache) (tasks : LinU64Vec) (decls : DeclCache)
    (queue : SlotQueue) : Session :=
  ⟨cache, tasks, decls, queue⟩

private def Session.freeThen {α : Type} (s : Session) (r : α) : α :=
  let ⟨c, t, d, q⟩ := s
  c.freeThen (t.freeThen (d.freeThen (q.freeThen r)))

private def Session.alloc (view : EnvView) : Option Session :=
  let nDecls := if view.numDecls == 0 then 1 else view.numDecls.toUInt64
  match LinU64Buf.allocTag 601 4096 with
  | none => none
  | some index =>
    match LinU32Vec.allocTag 602 160 with
    | none => index.freeThen none
    | some rows =>
      match LinU64Vec.allocTag 603 16 with
      | none => rows.freeThen (index.freeThen none)
      | some tasks =>
        match LinU32Buf.allocTag 607 nDecls with
        | none => tasks.freeThen (rows.freeThen (index.freeThen none))
        | some declState =>
          match LinU32Vec.allocTag 608 256 with
          | none => declState.freeThen (tasks.freeThen (rows.freeThen (index.freeThen none)))
          | some declMeta =>
            match LinU32Vec.allocTag 609 512 with
            | none =>
              declMeta.freeThen (declState.freeThen (tasks.freeThen (rows.freeThen (index.freeThen none))))
            | some digPool =>
              match LinU32Vec.allocTag 610 512 with
              | none =>
                digPool.freeThen (declMeta.freeThen (declState.freeThen (tasks.freeThen
                  (rows.freeThen (index.freeThen none)))))
              | some depPool =>
                match LinU32Buf.allocTag 611 nDecls with
                | none =>
                  depPool.freeThen (digPool.freeThen (declMeta.freeThen (declState.freeThen
                    (tasks.freeThen (rows.freeThen (index.freeThen none))))))
                | some depSeen =>
                  match LinU32Buf.allocTag 604 nDecls with
                  | none =>
                    depSeen.freeThen (depPool.freeThen (digPool.freeThen (declMeta.freeThen
                      (declState.freeThen (tasks.freeThen (rows.freeThen (index.freeThen none)))))))
                  | some slotSeen =>
                    match LinU32Vec.allocTag 605 256 with
                    | none =>
                      slotSeen.freeThen (depSeen.freeThen (depPool.freeThen (digPool.freeThen
                        (declMeta.freeThen (declState.freeThen (tasks.freeThen
                          (rows.freeThen (index.freeThen none))))))))
                    | some ids =>
                      some ⟨⟨1, index.fill 0, rows⟩, tasks,
                        ⟨declState.fill 0, declMeta, digPool, depPool, depSeen.fill 0⟩,
                        ⟨0, slotSeen.fill 0, ids⟩⟩

@[noinline] private def ensureDecl (view : EnvView) (dIdx tag : UInt32) (cache : Cache)
    (tasks : LinU64Vec) (dc : DeclCache) : Option (Cache × LinU64Vec × DeclCache × Bool) :=
  if tag != 0 then some (cache, tasks, dc, true)
  else computeDecl view dIdx cache tasks dc

private def drainSession (view : EnvView) (s : Session) (state : State) (pos fuel : UInt64) :
    Option (Session × Option Digest) :=
  let ⟨cache, tasks, decls, ⟨gen, slotSeen, ids⟩⟩ := s
  if pos == ids.len then
    some (Session.rejoin cache tasks decls (SlotQueue.rejoin gen slotSeen ids), some (finish state))
  else if fuel = 0 then
    some (Session.rejoin cache tasks decls (SlotQueue.rejoin gen slotSeen ids), none)
  else
    let dIdx := ids.get pos
    let q := SlotQueue.rejoin gen slotSeen ids
    let ⟨declState, declMeta, digPool, depPool, depSeen⟩ := decls
    let tag := declState.get dIdx.toUInt64
    let dc := DeclCache.rejoin declState declMeta digPool depPool depSeen
    if tag == 1 then
      some (Session.rejoin cache tasks dc q, none)
    else
      match ensureDecl view dIdx tag cache tasks dc with
      | none => q.freeThen none
      | some (cache, tasks, dc, ok) =>
        if !ok then some (Session.rejoin cache tasks dc q, none) else
        let ⟨declState, declMeta, digPool, depPool, depSeen⟩ := dc
        let tag := declState.get dIdx.toUInt64
        let metaPos := 3 * (tag - 2).toUInt64
        let digOff := (declMeta.get metaPos).toUInt64
        let depOff := (declMeta.get (metaPos + 1)).toUInt64
        let depLen := (declMeta.get (metaPos + 2)).toUInt64
        let (digPool, state) := replayDecl view (view.readDecl dIdx) state digPool digOff
        match enqueueDeps depPool q depOff depLen with
        | none =>
          cache.freeThen (tasks.freeThen (declState.freeThen (declMeta.freeThen
            (digPool.freeThen (depSeen.freeThen none)))))
        | some (depPool, q) =>
          let dc := DeclCache.rejoin declState declMeta digPool depPool depSeen
          drainSession view (Session.rejoin cache tasks dc q) state (pos + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def Session.hashSingle (s : Session) (view : EnvView) (rootNameId : UInt32) :
    Option (Session × Option Digest) :=
  if rootNameId == 0 || rootNameId >= view.numNames then some (s, none) else
  match view.findConst rootNameId with
  | none => some (s, none)
  | some c =>
    if c.declIdx >= view.numDecls then some (s, none) else
    let ⟨cache, tasks, decls, ⟨slotGen, slotSeen, ids⟩⟩ := s
    let gen := slotGen + 1
    match ids.clear.reserve 1 with
    | none => cache.freeThen (tasks.freeThen (decls.freeThen (slotSeen.freeThen none)))
    | some ids =>
      let q := SlotQueue.rejoin gen (slotSeen.set c.declIdx.toUInt64 gen) (ids.push c.declIdx)
      let state := putName view (Sha256.updateU64LE (Sha256.updateByte Sha256.init 0x60) 1) rootNameId
      drainSession view (Session.rejoin cache tasks decls q) state 0 view.numDecls.toUInt64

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

-- Lean 4.38.0-rc2 Init, hashSingleClosure with each indicated root.
-- Digest words are in SHA-256 display order.
private def pinned (slot : UInt32) : Option Sha256.Digest :=
  if slot == WellKnown.Nat then
    some ⟨0xc49a38e0, 0xf9e823d6, 0x2d5d7a65, 0xe9cf680c, 0x6afa3ba5, 0xc889b5be, 0x4ed52443, 0xbd25dde3⟩
  else if slot == WellKnown.Nat_zero then
    some ⟨0x3e2bc767, 0xa5020bec, 0x2ae6f18d, 0x02f85799, 0xf859f4bb, 0xfbdabb24, 0x426284a6, 0x4f6bc9eb⟩
  else if slot == WellKnown.Nat_succ then
    some ⟨0x48a6c4d8, 0xfb3a92ac, 0x3af1bf8b, 0xf2a8e1fb, 0xba27c454, 0xa14e52f0, 0xb160b3e2, 0xa6068ae8⟩
  else if slot == WellKnown.Nat_add then
    some ⟨0xeda04eb8, 0x06acd65b, 0xf32a148d, 0x3bc8d07a, 0x05f9290d, 0x937106e9, 0x8d16b80d, 0x38fd410f⟩
  else if slot == WellKnown.Nat_sub then
    some ⟨0x4799243b, 0xd3334c93, 0x10768b07, 0x07cc0129, 0xe4b15f2d, 0xec029b77, 0x7226c2de, 0xe4e9e469⟩
  else if slot == WellKnown.Nat_mul then
    some ⟨0x4aaebca3, 0xb8cc583e, 0x0065047f, 0x7673b19a, 0x5f70ca36, 0x9a0ba386, 0x953d3551, 0xb6c98a67⟩
  else if slot == WellKnown.Nat_pow then
    some ⟨0xfdc7134d, 0x503a84b9, 0x1cd83e39, 0x7b579115, 0x062d61fa, 0xc4174870, 0x304bb536, 0x1936ec54⟩
  else if slot == WellKnown.Nat_gcd then
    some ⟨0xc24ac2e9, 0xd0cecb7c, 0x35c020e2, 0xbc2f4dfd, 0x63342842, 0xa030494e, 0x8e0b4eb1, 0xf8fa433f⟩
  else if slot == WellKnown.Nat_mod then
    some ⟨0x68d7a714, 0x04a195ca, 0x0c594a14, 0x807e4059, 0x3211dbbf, 0xb29b0839, 0xd43bfbf9, 0x56bb0324⟩
  else if slot == WellKnown.Nat_div then
    some ⟨0x78222799, 0x765c6c80, 0x5e5e8a3c, 0xc770cb3e, 0x8bf42a38, 0x66a87237, 0xb9faea2f, 0x8e7a0b7b⟩
  else if slot == WellKnown.Nat_beq then
    some ⟨0x63913c2a, 0xf3ee54c8, 0xc78ca9b4, 0x6c55bfd8, 0xeeaceba7, 0x570a85d8, 0x59a105f2, 0x6c585d80⟩
  else if slot == WellKnown.Nat_ble then
    some ⟨0xafb135d5, 0xf099a8c9, 0x68a1f102, 0x333f848c, 0xdf12501a, 0x0533560a, 0x3be9b47f, 0xa795c4aa⟩
  else if slot == WellKnown.Nat_land then
    some ⟨0x31180eea, 0x8f01b22e, 0xb993f3c7, 0x511e79d5, 0x2679b88c, 0x240865a2, 0x22d8da04, 0x4ae42b04⟩
  else if slot == WellKnown.Nat_lor then
    some ⟨0x2e0623c7, 0xfded0899, 0x5736e1ad, 0x2e8c764b, 0x81678ea0, 0x6b2ddf18, 0x8e16f813, 0x0e348d9d⟩
  else if slot == WellKnown.Nat_xor then
    some ⟨0xfb614208, 0x3e552998, 0x91b73ba4, 0x3caf1baa, 0xf7912e3d, 0x5c259d24, 0x7aa16d76, 0xaf124bf1⟩
  else if slot == WellKnown.Nat_shiftLeft then
    some ⟨0x632bc978, 0x16cbde5e, 0x8969f70d, 0x3a616512, 0x33ca098f, 0x3a58e086, 0x7ce112cf, 0xf53517cf⟩
  else if slot == WellKnown.Nat_shiftRight then
    some ⟨0x3428c63b, 0xe78a946f, 0x4bf9d6dd, 0x90587113, 0x0b866cf1, 0x405c91e3, 0xe3250221, 0x1744e1aa⟩
  else if slot == WellKnown.Bool then
    some ⟨0x18eddd71, 0x4c02eecc, 0xc84803f6, 0xbad1c724, 0x879bf194, 0xecd9fe81, 0x509a91ac, 0xaa278b67⟩
  else if slot == WellKnown.Bool_false then
    some ⟨0xb79854d1, 0xda5966d6, 0x5c0ac649, 0xb3f46886, 0xdde3d799, 0xa52c0415, 0xf6d09fda, 0x826e0d58⟩
  else if slot == WellKnown.Bool_true then
    some ⟨0x9b23dd73, 0xcee2d564, 0xd800f459, 0xe5d57a28, 0xe9ad6ecc, 0xecb74638, 0x72a77bda, 0xede6bcb7⟩
  else if slot == WellKnown.String then
    some ⟨0xab114b69, 0xbda41e90, 0xb60ffe1c, 0x765a2e4a, 0x771ce5dd, 0xbf4eea58, 0x05ffef68, 0xbf914fce⟩
  else if slot == WellKnown.String_ofByteArray then
    some ⟨0x24425126, 0x0d657159, 0x85c75b47, 0x09ca145f, 0x421c125f, 0xcbf1cc7c, 0x88b75b86, 0xe6607b59⟩
  else if slot == WellKnown.ByteArray then
    some ⟨0x897352eb, 0x35e4a959, 0x6dd3609f, 0x7e54e7fd, 0x42aece53, 0x897c8700, 0xe67c6cc5, 0x4c76ce8c⟩
  else if slot == WellKnown.ByteArray_mk then
    some ⟨0xe61afe88, 0x2beb0404, 0xd92953cd, 0x7d831c6c, 0x519843f6, 0xf9ea1800, 0xb2a8f7c0, 0x8bc29870⟩
  else if slot == WellKnown.ByteArray_size then
    some ⟨0x5b7e47dc, 0xe722aec4, 0x4eaf95da, 0xeeefe5b3, 0x9f3d394c, 0xb38ce9dd, 0x63a9cda9, 0xf38c2e6d⟩
  else if slot == WellKnown.ByteArray_getAsNat then
    some ⟨0x504a65e3, 0x54adead4, 0xe14b645c, 0xfa8f2f58, 0xaa78ca08, 0x86b08d1c, 0x92a287cb, 0xcf8cda6e⟩
  else if slot == WellKnown.Array then
    some ⟨0x6c230f39, 0x44b5e710, 0x6d5f75b6, 0x7113b567, 0x3bf4c75e, 0x515e2ca9, 0xd2d6239c, 0x0314f471⟩
  else if slot == WellKnown.Array_mk then
    some ⟨0xd584b1f3, 0xe9cd7fa7, 0x91983339, 0x7cc2e089, 0xfdb3815c, 0x406971c6, 0x4ec066d2, 0x2f39bf83⟩
  else if slot == WellKnown.List then
    some ⟨0x4f8aa3fb, 0x29aab61c, 0x67d71476, 0x64f6fe0f, 0x161e0e07, 0xe7548e94, 0xe7b6477a, 0x25e23b8e⟩
  else if slot == WellKnown.List_nil then
    some ⟨0x9ee7acc5, 0xa6f9020f, 0x5c540eb1, 0xbf60e4e3, 0x279bd45c, 0x5425f3cb, 0x46b19af7, 0xd46a2a13⟩
  else if slot == WellKnown.List_cons then
    some ⟨0x8baaa703, 0xd53ced09, 0x555b77e8, 0x8a1d2538, 0xc8012a2e, 0x2cc6efb8, 0x2475690d, 0xdda0c27e⟩
  else if slot == WellKnown.UInt8 then
    some ⟨0x360d0d58, 0x0a383ce3, 0xbe5c1b9f, 0xcf0c1a99, 0x2089b91c, 0xf66b74d7, 0xca9874fd, 0xea7177de⟩
  else if slot == WellKnown.UInt8_ofNat then
    some ⟨0x872b6e28, 0x3154a39b, 0x0f3d08c6, 0x1ca64d74, 0x4047f507, 0x1d8e3e29, 0x63efd641, 0xafd6be53⟩
  else if slot == WellKnown.eagerReduce then
    some ⟨0x5838fd63, 0xbac601cf, 0x747406df, 0x7c44adc3, 0x8f17b562, 0x55f694c1, 0xa7d0dbd2, 0x9bb4974a⟩
  else none

-- Lean 4.38.0-rc1 overrides (used by the Lean Kernel Arena corpus).
private def pinnedRc1 (slot : UInt32) : Option Sha256.Digest :=
  if slot == WellKnown.Nat_gcd then
    some ⟨0xf3fdc509, 0x8f702d48, 0x3babdb79, 0xbe7860e1, 0xb3d3f760, 0xe89a94da, 0x8124c40f, 0xa582d500⟩
  else if slot == WellKnown.Nat_mod then
    some ⟨0x62bccecb, 0xf04f1156, 0x634499da, 0x9fe188c5, 0x7605a83f, 0x822ce89c, 0x88028857, 0xd4e62b78⟩
  else if slot == WellKnown.Nat_div then
    some ⟨0x9bd48a1c, 0x85dab621, 0xa072ec69, 0x3d6c941a, 0x887995d1, 0xdb9d2b04, 0x52d67de6, 0x3947cb43⟩
  else if slot == WellKnown.Nat_land then
    some ⟨0x567411b4, 0x2b684bc9, 0xb64b93e4, 0x75fef79a, 0x2ab7b9bb, 0xf88fcb03, 0x73838f63, 0x9b992b0b⟩
  else if slot == WellKnown.Nat_lor then
    some ⟨0x7720d5b5, 0xd98af632, 0x9385e914, 0x8f8e2d64, 0xbdb7a275, 0x8922fab3, 0x1b283475, 0xdaa7d442⟩
  else if slot == WellKnown.Nat_xor then
    some ⟨0x1880c559, 0xa4a2b0ed, 0xa954cea1, 0x2d9cdd25, 0xedcef509, 0x3cb9a576, 0xb66632b9, 0x4b1ba83f⟩
  else if slot == WellKnown.Nat_shiftRight then
    some ⟨0x735c6e90, 0xbe35650e, 0xe5719a6d, 0x515209d4, 0xc3e3a88f, 0xa73ccf2a, 0x6ef47ab7, 0xf167eff8⟩
  else if slot == WellKnown.String then
    some ⟨0x84186bce, 0x19ebed26, 0xea0172e3, 0x0edf8070, 0x89d31219, 0x45eb8e2a, 0x250f60b1, 0x980ad1de⟩
  else if slot == WellKnown.String_ofByteArray then
    some ⟨0xe03a9e63, 0xeb994c22, 0x4281aef8, 0x0bca3056, 0x93efb0bc, 0x2175c593, 0xb4071240, 0x32a9ea3d⟩
  else if slot == WellKnown.UInt8_ofNat then
    some ⟨0x8a705951, 0x29fb795f, 0xaf9d869a, 0x0ddeae7d, 0x3c4ac8bd, 0xaeb954bd, 0xf36f9905, 0xfb306d6b⟩
  else none

private def pinnedMatches (slot : UInt32) (digest : Sha256.Digest) : Bool :=
  (match pinned slot with | some d => digest.beq d | none => false) ||
  (match pinnedRc1 slot with | some d => digest.beq d | none => false)

private def isSafeConst (view : EnvView) (c : ConstRec) : Bool :=
  if c.kind == ConstKind.defn then c.metaA >>> 8 == safetySafe
  else if c.kind == ConstKind.ax || c.kind == ConstKind.opaqueDecl then c.metaA == 0
  else if c.kind >= ConstKind.induct && c.declIdx < view.numDecls then
    let d := view.readDecl c.declIdx
    d.kind != DeclKind.induct || d.metaA == 0
  else true

private def validNat (view : EnvView) : Bool := Id.run do
  let nat := view.readWellKnown WellKnown.Nat
  let zero := view.readWellKnown WellKnown.Nat_zero
  let succ := view.readWellKnown WellKnown.Nat_succ
  if nat == NONE_ID || zero == NONE_ID || succ == NONE_ID then return false
  let some ind := view.findConst nat | return false
  if ind.kind != ConstKind.induct || !isSafeConst view ind || ind.lparamsLen != 0 ||
      ind.metaA != 0 || ind.metaB != 0 || ind.extraLen != 2 || !isTypeSort view ind.typeExprId then
    return false
  let owner := view.readDecl ind.declIdx
  if owner.kind != DeclKind.induct || owner.metaA != 0 || owner.metaB != 1 || owner.nameId != nat then
    return false
  if view.readInductAux ind.extraOff != zero || view.readInductAux (ind.extraOff+1) != succ then
    return false
  let some cz := view.findConst zero | return false
  let some cs := view.findConst succ | return false
  if cz.kind != ConstKind.ctor || cz.valExprId != nat || cz.declIdx != ind.declIdx ||
      cz.metaA != 0 || cz.metaB != 0 || cz.extraOff != 0 || !isConst0 view cz.typeExprId nat then
    return false
  if cs.kind != ConstKind.ctor || cs.valExprId != nat || cs.declIdx != ind.declIdx ||
      cs.metaA != 1 || cs.metaB != 0 || cs.extraOff != 1 then
    return false
  let sTy := expr view cs.typeExprId
  return sTy.tag == ExprTag.forallE && isConst0 view sTy.c nat && isConst0 view sTy.d nat

private def validBool (view : EnvView) : Bool := Id.run do
  let bool := view.readWellKnown WellKnown.Bool
  let bFalse := view.readWellKnown WellKnown.Bool_false
  let bTrue := view.readWellKnown WellKnown.Bool_true
  if bool == NONE_ID || bFalse == NONE_ID || bTrue == NONE_ID then return false
  let some ind := view.findConst bool | return false
  if ind.kind != ConstKind.induct || !isSafeConst view ind || ind.lparamsLen != 0 ||
      ind.metaA != 0 || ind.metaB != 0 || ind.extraLen != 2 || !isTypeSort view ind.typeExprId then
    return false
  let owner := view.readDecl ind.declIdx
  if owner.kind != DeclKind.induct || owner.metaA != 0 || owner.metaB != 1 || owner.nameId != bool then
    return false
  if view.readInductAux ind.extraOff != bFalse || view.readInductAux (ind.extraOff+1) != bTrue then
    return false
  let some cf := view.findConst bFalse | return false
  let some ct := view.findConst bTrue | return false
  return cf.kind == ConstKind.ctor && cf.valExprId == bool && cf.declIdx == ind.declIdx &&
    cf.metaA == 0 && cf.metaB == 0 && cf.extraOff == 0 && isConst0 view cf.typeExprId bool &&
    ct.kind == ConstKind.ctor && ct.valExprId == bool && ct.declIdx == ind.declIdx &&
    ct.metaA == 0 && ct.metaB == 0 && ct.extraOff == 1 && isConst0 view ct.typeExprId bool

private def isConstAt0 (view : EnvView) (id name : UInt32) : Bool :=
  let n := expr view id
  n.tag == ExprTag.const && n.a == name && n.c == 1 && view.readAuxU32 n.b == 0

private def validByteArray (view : EnvView) : Bool := Id.run do
  let ba := view.readWellKnown WellKnown.ByteArray
  let baMk := view.readWellKnown WellKnown.ByteArray_mk
  let arr := view.readWellKnown WellKnown.Array
  let arrMk := view.readWellKnown WellKnown.Array_mk
  let lst := view.readWellKnown WellKnown.List
  let nil := view.readWellKnown WellKnown.List_nil
  let cons := view.readWellKnown WellKnown.List_cons
  let u8 := view.readWellKnown WellKnown.UInt8
  let u8OfNat := view.readWellKnown WellKnown.UInt8_ofNat
  let nat := view.readWellKnown WellKnown.Nat
  if ba == NONE_ID || baMk == NONE_ID || arr == NONE_ID || arrMk == NONE_ID ||
      lst == NONE_ID || nil == NONE_ID || cons == NONE_ID || u8 == NONE_ID ||
      u8OfNat == NONE_ID || nat == NONE_ID then return false
  let some fam := singleton view ba 0 0 0 1 | return false
  let some baInd := view.findConst ba | return false
  if fam.ctorName != baMk || !isTypeSort view fam.typeId ||
      baInd.inductFlags &&& InductFlags.hasProjections == 0 then return false
  let mkTy := expr view fam.ctorType
  if mkTy.tag != ExprTag.forallE || !isConst0 view mkTy.d ba then return false
  let dom := expr view mkTy.c
  if dom.tag != ExprTag.app || !isConstAt0 view dom.a arr || !isConst0 view dom.b u8 then
    return false
  let some arrFam := singleton view arr 1 1 0 1 | return false
  if arrFam.ctorName != arrMk then return false
  let arrTy := expr view arrFam.typeId
  let arrCod := expr view arrTy.d
  if !typeBinder view arrTy arrFam.param || arrCod.tag != ExprTag.sort ||
      !isSuccParam view arrCod.a arrFam.param then return false
  let arrMkTy := expr view arrFam.ctorType
  if !typeBinder view arrMkTy arrFam.param then return false
  let arrMkF := expr view arrMkTy.d
  if arrMkF.tag != ExprTag.forallE then return false
  let arrMkDom := expr view arrMkF.c
  let arrMkCod := expr view arrMkF.d
  if arrMkDom.tag != ExprTag.app || !constantAt view (expr view arrMkDom.a) lst arrFam.param ||
      !isVar view arrMkDom.b 0 then return false
  if arrMkCod.tag != ExprTag.app || !constantAt view (expr view arrMkCod.a) arr arrFam.param ||
      !isVar view arrMkCod.b 1 then return false
  let some lstInd := view.findConst lst | return false
  if lstInd.kind != ConstKind.induct || !isSafeConst view lstInd || lstInd.lparamsLen != 1 ||
      lstInd.metaA != 0 || lstInd.metaB != 1 || lstInd.extraLen != 2 then return false
  let lstOwner := view.readDecl lstInd.declIdx
  if lstOwner.kind != DeclKind.induct || lstOwner.metaA != 0 || lstOwner.metaB != 1 ||
      lstOwner.nameId != lst || lstOwner.lparamsLen != 1 then return false
  let lstParam := view.readAuxU32 lstOwner.lparamsOff
  let lstTy := expr view lstInd.typeExprId
  let lstCod := expr view lstTy.d
  if !typeBinder view lstTy lstParam || lstCod.tag != ExprTag.sort ||
      !isSuccParam view lstCod.a lstParam then return false
  if view.readInductAux lstInd.extraOff != nil || view.readInductAux (lstInd.extraOff+1) != cons then
    return false
  let some cNil := view.findConst nil | return false
  let some cCons := view.findConst cons | return false
  if cNil.kind != ConstKind.ctor || cNil.valExprId != lst || cNil.declIdx != lstInd.declIdx ||
      cNil.metaA != 0 || cNil.metaB != 1 || cNil.extraOff != 0 then return false
  let nilTy := expr view cNil.typeExprId
  let nilCod := expr view nilTy.d
  if !typeBinder view nilTy lstParam || nilCod.tag != ExprTag.app ||
      !constantAt view (expr view nilCod.a) lst lstParam || !isVar view nilCod.b 0 then
    return false
  if cCons.kind != ConstKind.ctor || cCons.valExprId != lst || cCons.declIdx != lstInd.declIdx ||
      cCons.metaA != 2 || cCons.metaB != 1 || cCons.extraOff != 1 then return false
  let consTy := expr view cCons.typeExprId
  if !typeBinder view consTy lstParam then return false
  let consH := expr view consTy.d
  if !varBinder view consH 0 then return false
  let consT := expr view consH.d
  if consT.tag != ExprTag.forallE then return false
  let consTDom := expr view consT.c
  let consTCod := expr view consT.d
  if consTDom.tag != ExprTag.app || !constantAt view (expr view consTDom.a) lst lstParam ||
      !isVar view consTDom.b 1 then return false
  if consTCod.tag != ExprTag.app || !constantAt view (expr view consTCod.a) lst lstParam ||
      !isVar view consTCod.b 2 then return false
  let some u8c := view.findConst u8 | return false
  let some ofc := view.findConst u8OfNat | return false
  if !isSafeConst view u8c || u8c.lparamsLen != 0 || !isSafeConst view ofc || ofc.lparamsLen != 0 then
    return false
  let ofTy := expr view ofc.typeExprId
  return ofTy.tag == ExprTag.forallE && isConst0 view ofTy.c nat && isConst0 view ofTy.d u8

private def validString (view : EnvView) : Bool := Id.run do
  let str := view.readWellKnown WellKnown.String
  let ofBa := view.readWellKnown WellKnown.String_ofByteArray
  let ba := view.readWellKnown WellKnown.ByteArray
  if str == NONE_ID || ofBa == NONE_ID || ba == NONE_ID then return false
  let some fam := singleton view str 0 0 0 2 | return false
  let some strInd := view.findConst str | return false
  if fam.ctorName != ofBa || !isTypeSort view fam.typeId ||
      strInd.inductFlags &&& InductFlags.hasProjections == 0 then return false
  let f0 := expr view fam.ctorType
  if f0.tag != ExprTag.forallE || !isConst0 view f0.c ba then return false
  let f1 := expr view f0.d
  return f1.tag == ExprTag.forallE && isConst0 view f1.d str

private def bitOf (slot : UInt32) (ok : Bool) : UInt64 :=
  if ok then (1 : UInt64) <<< slot.toUInt64 else 0

private def isHashMaskSlot (slot : UInt32) (natOk boolOk baOk strOk : Bool) : Bool :=
  if slot == WellKnown.String then strOk
  else if slot >= WellKnown.Nat_add && slot <= WellKnown.Nat_shiftRight then
    natOk && (if slot == WellKnown.Nat_beq || slot == WellKnown.Nat_ble then boolOk else true)
  else if slot == WellKnown.ByteArray_size || slot == WellKnown.ByteArray_getAsNat then baOk
  else slot == WellKnown.eagerReduce

private def needsSlotHash (view : EnvView) (strict natOk boolOk baOk strOk : Bool)
    (slot : UInt32) : Bool :=
  if !(strict || isHashMaskSlot slot natOk boolOk baOk strOk) then false else
  let id := view.readWellKnown slot
  id != NONE_ID && (view.findConst id).isSome

private def anyNeedsHash (view : EnvView) (strict natOk boolOk baOk strOk : Bool)
    (fuel : UInt64) : Bool :=
  if fuel = 0 then false else
  let slot := WellKnown.eagerReduce + 1 - fuel.toUInt32
  if needsSlotHash view strict natOk boolOk baOk strOk slot then true
  else anyNeedsHash view strict natOk boolOk baOk strOk (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def magicLoop (view : EnvView) (strict natOk boolOk baOk strOk : Bool)
    (s : Session) (mask : UInt64) (fuel : UInt64) : Bool × UInt64 :=
  if fuel = 0 then s.freeThen (true, mask) else
  let slot := WellKnown.eagerReduce + 1 - fuel.toUInt32
  if !needsSlotHash view strict natOk boolOk baOk strOk slot then
    magicLoop view strict natOk boolOk baOk strOk s mask (fuel-1)
  else
    let id := view.readWellKnown slot
    match s.hashSingle view id with
    | none => if strict then (false, 0) else (true, mask)
    | some (s, digOpt) =>
      if strict then
        let ok :=
          match pinned slot, digOpt with
          | some expected, some got => expected.beq got
          | _, _ => false
        if !ok then s.freeThen (false, 0) else
        let mask := mask ||| bitOf slot (isHashMaskSlot slot natOk boolOk baOk strOk)
        magicLoop view strict natOk boolOk baOk strOk s mask (fuel-1)
      else
        let ok :=
          match digOpt with
          | some got => pinnedMatches slot got
          | none => false
        let mask := mask ||| bitOf slot ok
        magicLoop view strict natOk boolOk baOk strOk s mask (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

private def noBang : ByteArray := "ByteArray.getAsNat".toUTF8

/-- Verify all policy-required magic reducers and compute the per-slot mask of
cryptographically or structurally verified literal types and native reducers in
one shared closure-hashing pass. -/
def verifyAndComputeMagicMask (view : EnvView) : Bool × UInt64 :=
  let strict := view.policyFlags != policyAllowAll
  if strict && (findConstByStr view (RoBytes.ofByteArray noBang)).isSome then (false, 0) else
  let natOk := validNat view
  let boolOk := validBool view
  let baOk := natOk && validByteArray view
  let strOk := baOk && validString view
  let base := bitOf WellKnown.Nat natOk ||| bitOf WellKnown.Nat_succ natOk |||
    bitOf WellKnown.Bool boolOk ||| bitOf WellKnown.ByteArray baOk
  let total := (WellKnown.eagerReduce + 1 - WellKnown.Nat).toUInt64
  if !anyNeedsHash view strict natOk boolOk baOk strOk total then (true, base) else
  match Session.alloc view with
  | none => if strict then (false, 0) else (true, base)
  | some s => magicLoop view strict natOk boolOk baOk strOk s base total

private def needsSlotHashFiltered (view : EnvView) (strict natOk boolOk baOk strOk : Bool)
    (tried : UInt64) (maxDeclIdx : UInt32) (slot : UInt32) : Bool :=
  if (tried &&& ((1 : UInt64) <<< slot.toUInt64)) != 0 then false
  else if !(strict || isHashMaskSlot slot natOk boolOk baOk strOk) then false
  else
    let id := view.readWellKnown slot
    if id == NONE_ID then false
    else match view.findConst id with
      | none => false
      | some c => c.declIdx < maxDeclIdx

private def anyNeedsHashFiltered (view : EnvView) (strict natOk boolOk baOk strOk : Bool)
    (tried : UInt64) (maxDeclIdx : UInt32) (fuel : UInt64) : Bool :=
  if fuel = 0 then false else
  let slot := WellKnown.eagerReduce + 1 - fuel.toUInt32
  if needsSlotHashFiltered view strict natOk boolOk baOk strOk tried maxDeclIdx slot then true
  else anyNeedsHashFiltered view strict natOk boolOk baOk strOk tried maxDeclIdx (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

private def magicLoopInc (view : EnvView) (natOk boolOk baOk strOk : Bool)
    (s : Session) (mask tried : UInt64) (maxDeclIdx : UInt32) (fuel : UInt64) : UInt64 × UInt64 :=
  if fuel = 0 then s.freeThen (mask, tried) else
  let slot := WellKnown.eagerReduce + 1 - fuel.toUInt32
  if !needsSlotHashFiltered view false natOk boolOk baOk strOk tried maxDeclIdx slot then
    magicLoopInc view natOk boolOk baOk strOk s mask tried maxDeclIdx (fuel-1)
  else
    let id := view.readWellKnown slot
    let bit := (1 : UInt64) <<< slot.toUInt64
    match s.hashSingle view id with
    | none => (mask, tried)
    | some (s, digOpt) =>
      match digOpt with
      | none =>
        magicLoopInc view natOk boolOk baOk strOk s mask tried maxDeclIdx (fuel-1)
      | some got =>
        let ok := pinnedMatches slot got
        magicLoopInc view natOk boolOk baOk strOk s (mask ||| bitOf slot ok) (tried ||| bit) maxDeclIdx (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

/-- Incrementally verify newly available magic reducer slots with `declIdx < maxDeclIdx`
once per session. Because Phase 1 processes declarations in increasing order, every
transitive dependency of a constant with `declIdx < maxDeclIdx` is already published,
so each slot is hashed at most once across the entire Phase 1 + Phase 2 run. -/
def updateMagicMask (view : EnvView) (mask tried : UInt64) (maxDeclIdx : UInt32 := view.numDecls) :
    UInt64 × UInt64 :=
  let natOk := validNat view
  let boolOk := validBool view
  let baOk := natOk && validByteArray view
  let strOk := baOk && validString view
  let base := bitOf WellKnown.Nat natOk ||| bitOf WellKnown.Nat_succ natOk |||
    bitOf WellKnown.Bool boolOk ||| bitOf WellKnown.ByteArray baOk
  let mask := mask ||| base
  let total := (WellKnown.eagerReduce + 1 - WellKnown.Nat).toUInt64
  if !anyNeedsHashFiltered view false natOk boolOk baOk strOk tried maxDeclIdx total then (mask, tried) else
  match Session.alloc view with
  | none => (mask, tried)
  | some s => magicLoopInc view natOk boolOk baOk strOk s mask tried maxDeclIdx total

/-- Phase 2 verification reusing already-verified magic slots from Phase 1 under
policyAllowAll, while still running full strict pin checks under strict policies. -/
def verifyAndUpdateMagicMask (view : EnvView) (mask tried : UInt64) : Bool × UInt64 :=
  if view.policyFlags != policyAllowAll then verifyAndComputeMagicMask view
  else
    let (mask, _) := updateMagicMask view mask tried view.numDecls
    (true, mask)

/-- Structural verification of literal types only (zero SHA-256 cost),
suitable for Phase 1 wavefront checks. -/
def computeBaseMagicMask (view : EnvView) : UInt64 :=
  let natOk := validNat view
  let boolOk := validBool view
  let baOk := natOk && validByteArray view
  bitOf WellKnown.Nat natOk ||| bitOf WellKnown.Nat_succ natOk |||
    bitOf WellKnown.Bool boolOk ||| bitOf WellKnown.ByteArray baOk

/-- Compute the per-slot mask of cryptographically or structurally verified
literal types and native reducers. Unverified slots stay disabled so evaluation
falls back to definitional reduction rather than trusting a forged prelude. -/
def computeMagicMask (view : EnvView) : UInt64 :=
  let natOk := validNat view
  let boolOk := validBool view
  let baOk := natOk && validByteArray view
  let strOk := baOk && validString view
  let base := bitOf WellKnown.Nat natOk ||| bitOf WellKnown.Nat_succ natOk |||
    bitOf WellKnown.Bool boolOk ||| bitOf WellKnown.ByteArray baOk
  let total := (WellKnown.eagerReduce + 1 - WellKnown.Nat).toUInt64
  if !anyNeedsHash view false natOk boolOk baOk strOk total then base else
  match Session.alloc view with
  | none => base
  | some s => (magicLoop view false natOk boolOk baOk strOk s base total).2

/-- Under strict policies pin every declared Init magic reducer to Lean 4.38.0-rc2.
Under policyAllowAll defer to computeMagicMask so custom/unpinned preludes fall back
to definitional reduction while forged reducers can never fire. -/
def checkMagicReducers (view : EnvView) : Bool :=
  (verifyAndComputeMagicMask view).1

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
  let eqFl := InductFlags.isK ||| InductFlags.hasLargeElim
  let iffFl := InductFlags.hasProjections ||| InductFlags.hasEta ||| InductFlags.hasLargeElim
  let neFl := InductFlags.isImpredicative
  fixture [(0,"u"),(0,"Eq"),(2,"refl"),(0,"Iff"),(4,"intro"),(0,"Nonempty"),(6,"intro"),
      (0,"Quot"),(8,"mk"),(0,"propext"),(8,"sound"),(0,"Classical"),(12,"choice"),(2,"other")]
    [1,2, 2,9,17,nc,eqFl, 4,iffTy,21,1,iffFl, 6,36,23,1,neFl, 3,15,14,15, 5,26, 7,neCtor, 3]
    [zero,⟨LevelTag.param,1,0⟩,one,⟨LevelTag.max,2,1⟩]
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
     -- 44–70: Quot.sound, then the types of Quot and Quot.mk
     app 4 3,app 44 2,ref 8 1,app 46 6,app 47 5,ref 9 1,app 49 6,app 50 5,app 51 4,
     app 51 3,ref 2 1 25,app 54 48,app 55 52,app 56 53,pi 45 57,pi 4 58 impl,pi 3 59 impl,
     pi 8 60 impl,pi 1 61 impl,sortE 3,pi 8 63,pi 1 64 impl,app 46 4,app 66 3,pi 3 67,
     pi 8 68,pi 1 69 impl]
    [⟨5,2,0,1,2,2,0,1⟩,⟨5,4,0,0,2,7,0,1⟩,⟨5,6,0,1,1,12,0,1⟩,⟨4,8,0,1,65,0,0,0⟩,
     ax 10 (if change == .propext then 0 else 35),ax 11 62 1,if change == .choice then ax 13 0 else ax 13 43 1]
    ([⟨5,0,2,0,1,9,NONE_ID,1,2,0,nc,eqFl⟩,⟨6,0,3,0,1,15,2,0,2,0,0,0⟩,
      ⟨5,1,4,0,0,iffTy,NONE_ID,0,2,nc,1,iffFl⟩,⟨6,1,5,0,0,26,4,2,2,0,0,0⟩,
      ⟨5,2,6,0,1,36,NONE_ID,0,1,nc+1,1,neFl⟩,⟨6,2,7,0,1,neCtor,6,1,1,0,0,0⟩,
      ⟨4,3,8,0,1,65,NONE_ID,0,0,0,0,0⟩,⟨4,3,9,0,1,70,NONE_ID,1,0,0,0,0⟩] ++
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

private def poly (binder param : UInt32) (metadata edit : Bool) (info : UInt32 := 0) : Option Sha256.Digest := do
  let v ← fixture [(0,"F"),(0,"x"),(0,"y"),(0,"u"),(0,"v")] [param]
    [zero,⟨LevelTag.param,param,0⟩]
    [sortE 1,sortE 0,⟨ExprTag.forallE,binder,info,0,if edit then 1 else 0,0⟩,
     ⟨ExprTag.mdata,2,0,0,0,0⟩] [ax 1 (if metadata then 3 else 2) 1]
  hashSingleClosure v 1

#guard Id.run do
  let some base := poly 2 4 false false | return false
  let some renamed := poly 3 4 false false | return false
  let some renamedLevel := poly 2 5 false false | return false
  let some wrapped := poly 2 4 true false | return false
  let some reinfo := poly 2 4 false false BinderTag.instImplicit | return false
  let some changed := poly 2 4 false true | return false
  return base.beq renamed && base.beq renamedLevel && base.beq wrapped && base.beq reinfo && !base.beq changed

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
  fixture [(0,"Nat"),(1,"zero"),(1,"succ")] [1,0,5,2,InductFlags.hasLargeElim,2,1,3,2]
    [zero,one] [sortE 1,ref 1,pi (if spoof then 0 else 1) 1]
    [⟨DeclKind.induct,1,0,0,0,0,0,1⟩]
    [⟨5,0,1,0,0,0,NONE_ID,0,0,0,2,InductFlags.hasLargeElim⟩,⟨6,0,2,0,0,1,1,0,0,0,0,0⟩,
     ⟨6,0,3,0,0,2,1,1,0,1,0,0⟩] [2,3]

#guard (natView false).map (fun v => (computeMagicMask v &&& (1 <<< WellKnown.Nat.toUInt64)) != 0) == some true
#guard (natView true).map (fun v => (computeMagicMask v &&& (1 <<< WellKnown.Nat.toUInt64)) != 0) == some false

private def forbidden (component : String) : Option Bool := do
  let v ← fixture [(0,"ByteArray"),(1,component)] [] [zero] [sortE 0] [ax 2 0]
  return checkMagicReducers v

#guard forbidden "getAsNat" == some false

end Tests

end LambekKernel.AxiomCheck
