import LambekKexp.KexpEmit

namespace LambekKexp
open LambekKernel LambekKernel.Kexp LambekStd

private structure Source where
  data : RoBytes
  layout : KexpParse.Sections

private def readSource (input : ByteArray) (label : String) : Except String Source := do
  let data := RoBytes.ofByteArray input
  let some layout := KexpParse.sections data (verifyDigest := true)
    | throw s!"{label}: invalid KEXP header, sections or digest"
  unless (KexpParse.parseKexpTrusted data).isSome do
    throw s!"{label}: invalid KEXP tables"
  return ⟨data, layout⟩

private abbrev Ids := Array UInt32

private def Source.bytes (src : Source) (off len : UInt32) : ByteArray :=
  (src.data.slice (headerSize.toUInt64 + off.toUInt64) len.toUInt64).toByteArray

private def Source.aux (src : Source) (index : Nat) : UInt32 :=
  src.data.readU32LE (src.layout.aux + 4 * index.toUInt64)

private def Source.remapSlice (src : Source) (ids : Ids) (off len : UInt32) : Array UInt32 := Id.run do
  let mut result := Array.emptyWithCapacity len.toNat
  for index in [off.toNat:off.toNat + len.toNat] do
    result := result.push ids[(src.aux index).toNat]!
  return result

private def Source.names (src : Source) (builder : KexpBuilder) : KexpBuilder × Ids := Id.run do
  let mut ids := #[0]
  let mut result := builder
  for index in [1:src.layout.nn.toNat] do
    let pos := src.layout.names + nameRecSize.toUInt64 * index.toUInt64
    let tag := src.data.readU32LE pos
    let parent := ids[(src.data.readU32LE (pos+4)).toNat]!
    let first := src.data.readU32LE (pos+8)
    let second := src.data.readU32LE (pos+12)
    let (next, id) := if tag == NameTag.num then
        result.addName (.num parent (join64 first second))
      else
        let (packed, off) := result.addBytes (src.bytes first second)
        packed.addName (if tag == NameTag.str then .str parent off second else .numBig parent off second)
    result := next
    ids := ids.push id
  return (result, ids)

private def Source.levels (src : Source) (builder : KexpBuilder) (names : Ids) :
    KexpBuilder × Ids := Id.run do
  let mut ids := #[0]
  let mut result := builder
  for index in [1:src.layout.nl.toNat] do
    let pos := src.layout.levels + levelRecSize.toUInt64 * index.toUInt64
    let tag := src.data.readU32LE pos
    let left := (src.data.readU32LE (pos+4)).toNat
    let right := (src.data.readU32LE (pos+8)).toNat
    let entry : LevelEntry :=
      if tag == LevelTag.param then .param names[left]!
      else if tag == LevelTag.succ then .succ ids[left]!
      else if tag == LevelTag.max then .max ids[left]! ids[right]!
      else .imax ids[left]! ids[right]!
    let (next, id) := result.addLevel entry
    result := next
    ids := ids.push id
  return (result, ids)

private def Source.expr (src : Source) (builder : KexpBuilder) (names levels exprs : Ids)
    (pos : UInt64) : KexpBuilder × UInt32 :=
  let tag := src.data.readU32LE pos
  let first := src.data.readU32LE (pos+4)
  let second := src.data.readU32LE (pos+8)
  let third := src.data.readU32LE (pos+12)
  let fourth := src.data.readU32LE (pos+16)
  if tag == ExprTag.bvar then builder.addExpr (.bvar (join64 first second))
  else if tag == ExprTag.sort then builder.addExpr (.sort levels[first.toNat]!)
  else if tag == ExprTag.const then
    builder.addConst names[first.toNat]! (src.remapSlice levels second third)
  else if tag == ExprTag.app then builder.addExpr (.app exprs[first.toNat]! exprs[second.toNat]!)
  else if tag == ExprTag.lam || tag == ExprTag.forallE then
    let name := names[first.toNat]!
    let domain := exprs[third.toNat]!
    let body := exprs[fourth.toNat]!
    builder.addExpr (if tag == ExprTag.lam then .lam name second domain body
      else .forallE name second domain body)
  else if tag == ExprTag.letE then
    builder.addExpr (.letE names[first.toNat]! exprs[second.toNat]! exprs[third.toNat]!
      exprs[fourth.toNat]! (src.data.readU32LE (pos+20) == 1))
  else if tag == ExprTag.mdata then builder.addExpr (.mdata exprs[first.toNat]!)
  else if tag == ExprTag.proj then
    builder.addExpr (.proj names[first.toNat]! second exprs[third.toNat]!)
  else
    let (builder, off) := builder.addBytes (src.bytes first second)
    builder.addExpr (if tag == ExprTag.litNat then .litNat off second
      else if tag == ExprTag.litStr then .litStr off second else .litByteArray off second)

private def Source.exprs (src : Source) (builder : KexpBuilder) (names levels : Ids) :
    KexpBuilder × Ids := Id.run do
  let mut ids := Array.emptyWithCapacity src.layout.ne.toNat
  let mut result := builder
  for index in [:src.layout.ne.toNat] do
    let pos := src.layout.exprs + exprRecSize.toUInt64 * index.toUInt64
    let (next, id) := src.expr result names levels ids pos
    result := next
    ids := ids.push id
  return (result, ids)

private def Source.inductType (src : Source) (names exprs : Ids) (pos : Nat) : InductType := Id.run do
  let start := (src.aux (pos+2)).toNat
  let mut ctors := #[]
  for index in [:(src.aux (pos+3)).toNat] do
    let ctor := start + ctorWords * index
    ctors := ctors.push (names[(src.aux ctor).toNat]!, exprs[(src.aux (ctor+1)).toNat]!)
  return ⟨names[(src.aux pos).toNat]!, exprs[(src.aux (pos+1)).toNat]!, ctors, src.aux (pos+4)⟩

private def Source.decl (src : Source) (builder : KexpBuilder) (names exprs : Ids)
    (pos : UInt64) : KexpBuilder := Id.run do
  let kind := src.data.readU32LE pos
  let name := names[(src.data.readU32LE (pos+4)).toNat]!
  let params := src.remapSlice names (src.data.readU32LE (pos+8)) (src.data.readU32LE (pos+12))
  let typeId := src.data.readU32LE (pos+16)
  let value := src.data.readU32LE (pos+20)
  let metaA := src.data.readU32LE (pos+24)
  let metaB := src.data.readU32LE (pos+28)
  if kind == DeclKind.induct then
    let first := src.inductType names exprs value.toNat
    let mut rest := #[]
    for index in [1:metaB.toNat] do
      rest := rest.push (src.inductType names exprs (value.toNat + inductTypeWords * index))
    return builder.addInduct first rest typeId params (metaA == 1)
  let valId := if kind == DeclKind.ax || kind == DeclKind.quot then 0 else exprs[value.toNat]!
  return builder.addDecl kind name params exprs[typeId.toNat]! valId metaA metaB

private abbrev Declared := Std.HashSet UInt32

private def register (declared : Declared) (name : UInt32) : Except String Declared := do
  if declared.contains name then throw s!"conflicting KEXP declarations for name ID {name}"
  return declared.insert name

private def registerDecl (builder : KexpBuilder) (declared : Declared) (entry : DeclEntry) :
    Except String (KexpBuilder × Declared) := do
  let mut result := builder
  let mut seen := declared
  if entry.kind == DeclKind.induct then
    for index in [:entry.metaB.toNat] do
      let pos := entry.valExprId.toNat + inductTypeWords * index
      let name := result.aux[pos]!
      seen ← register seen name
      let (next, recName) := result.addStrName name "rec"
      result := next
      seen ← register seen recName
      let start := result.aux[pos+2]!.toNat
      for ctor in [:result.aux[pos+3]!.toNat] do
        seen ← register seen result.aux[start + ctorWords * ctor]!
  else
    seen ← register seen entry.name
    if entry.kind == DeclKind.quot then
      let (next, quot) := result.addStrName 0 "Quot"
      if quot != entry.name then throw "invalid KEXP Quot declaration name"
      result := next
      for part in #["mk", "lift", "ind"] do
        let (next, child) := result.addStrName quot part
        result := next
        seen ← register seen child
  return (result, seen)

private def Source.append (src : Source) (builder : KexpBuilder) (declared : Declared) :
    Except String (KexpBuilder × Declared) := do
  let (builder, names) := src.names builder
  let (builder, levels) := src.levels builder names
  let (builder, exprs) := src.exprs builder names levels
  let mut result := builder
  let mut seen := declared
  for index in [:src.layout.nd.toNat] do
    let pos := src.layout.decls + declRecSize.toUInt64 * index.toUInt64
    let count := result.decls.size
    result := src.decl result names exprs pos
    if result.decls.size != count then
      let (next, registered) ← registerDecl result seen result.decls.back!
      result := next
      seen := registered
  if result.names.size > 0x80000000 || result.levels.size > 0x80000000 ||
      result.exprs.size > 0x80000000 || result.decls.size > 0xffffffff ||
      result.bytes.size > 0xffffffff || result.aux.size > 0xffffffff then
    throw "merged tables exceed KEXP v1 limits"
  return (result, seen)

def mergeKexp (base delta : ByteArray) (policy : UInt32) : Except String ByteArray := do
  if policy > policyConstructive then throw "invalid KEXP policy"
  let (builder, declared) ← (← readSource base "base").append .init ∅
  let (merged, _) ← (← readSource delta "delta").append builder declared
  return merged.finish policy

end LambekKexp
