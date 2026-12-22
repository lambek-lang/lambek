import LambekExtract.Model
import LambekSpec.Syntax
import LambekSpec.Verify

namespace LambekExtract
open LambekSpec

structure Layouts where
  schema : Schema := []
  packs : PackTable := []
deriving Repr

/-- Use exactly the declaration indices and predicates used by verifyProg. -/
def validateLayouts (schema : Schema) (packs : PackTable) (ww : WordWidth := .w64) :
    Except String Unit := do
  let some env := Verify.index {
    wordWidth := ww, schema, packs, sigs := [], statics := [], externs := [],
    funcs := [], main := 0 }
    | throw "duplicate layout ID or cyclic/missing pack dependency"
  unless Verify.schemaOK env do throw "container layout rejected by Verify.schemaOK"
  unless Verify.packsOK env do throw "register pack rejected by Verify.packsOK"

namespace Layout

private def roundUp (x a : Nat) := (x + a - 1) / a * a

private def gap (start stop : Nat) : List (Nat × Nat) :=
  if start < stop then [(start, stop - start)] else []

private def elem? (ww : WordWidth) (schema : Schema) : FoTy → Option (List (ElemTy DeclPool))
  | .arena _ => some [.bits (.int ww.intWidth)]
  | .scalar .u64 =>
    if ww == .w32 then some [.bits (.int .u32), .bits (.int .u32)]
    else some [.bits (.int .u64)]
  | .scalar s => some [.bits (.int s.width)]
  | .adt i => (schema.lookup? i).map fun _ => [.data i]
  | _ => none

/-- Each arm starts immediately after the tag. A pad is (offset, length). -/
private def container (ww : WordWidth) (schema : Schema) (a : FoAdt) : Option ContainerLayout := do
  let w : IntWidth := if a.ctors.length ≤ 256 then .u8 else .u16
  let tag := if a.ctors.length == 1 then 0 else w.byteWidth
  let mut alignment := max 1 tag
  let mut extent := 1
  let mut arms := []
  for c in a.ctors do
    let mut pos := tag
    let mut fields := []
    let mut pads := []
    for t in c.retained do
      let es ← elem? ww schema t
      for e in es do
        let align ← e.align? ww schema
        let off := roundUp pos align
        alignment := max alignment align
        fields := FieldLayout.mk off e :: fields
        pads := gap pos off ++ pads
        pos := off + (← e.byteSize? ww schema)
    extent := max extent pos
    arms := (fields.reverse, pads, pos) :: arms
  let byteSize := roundUp extent alignment
  return { byteSize, align := alignment, disc := if tag == 0 then .unit else .tag 0 w
           arms := arms.reverse.map fun (fs,ps,endPos) =>
             ⟨fs, (gap endPos byteSize ++ ps).reverse⟩ }

private structure ArmState where
  arm : PackArm := { valTypes := [] }
  pools : Nat := 0

/-- Read-only ranges borrow a pool parameter. Owned buffers bind a fresh cell
and three endpoints. The initialized prefix and uninitialized spare partition
the allocation, including when either range is empty. -/
private def buffer (s : ArmState) (kind : HandleKind) : ArmState := Id.run do
  let a := s.arm
  let q := a.existsQuant
  let i := q.pos.length
  let lo := PosExpr.var i
  let mid := PosExpr.var (i+1)
  let hi := PosExpr.var (i+2)
  let w : IntWidth := match kind with
    | .linU16Buf => .u16
    | .linU32Buf => .u32
    | _ => .u8
  let e : ElemTy PackPool := .bits (.int w) (decide (w = .u8))
  if kind == .roMap then
    let r := q.pools.length
    return { s with arm := { a with
      existsQuant := { q with pools := r :: q.pools, pos := i :: (i+1) :: q.pos }
      valTypes := a.valTypes ++ [.ptr e (.pool (.local r)) lo mid, .len 1 lo mid]
      hiddenCaps := a.hiddenCaps ++ [.poolCap (.local r) (.share .one) (.ro true)] } }
  if kind == .roBytes then
    return { pools := s.pools + 1, arm := { a with
      existsQuant := { q with pos := i :: (i+1) :: q.pos }
      valTypes := a.valTypes ++ [.ptr e (.pool (.param s.pools)) lo mid, .len 1 lo mid] } }
  let c := q.cells.length
  let stride := w.byteWidth
  return { s with arm := { a with
    existsQuant := { q with cells := c :: q.cells, pos := i :: (i+1) :: (i+2) :: q.pos }
    valTypes := a.valTypes ++ [.ptr e (.cell c) lo hi, .len stride lo mid, .len stride mid hi]
    hiddenCaps := a.hiddenCaps ++ [.base c lo hi, .mem e c lo mid Verify.full,
      .mem e c mid hi .uninit] } }

private def addField (ww : WordWidth) (packs : PackTable) (s : ArmState) (t : FoTy) : ArmState := Id.run do
  let a := s.arm
  match t with
  | .erased | .handle .ioToken => return s
  | .arena _ =>
    return { s with arm := { a with valTypes := a.valTypes ++ [.bits (.int ww.intWidth)] } }
  | .scalar .u64 =>
    let vs := if ww == .w32 then [.bits (.int .u32), .bits (.int .u32)] else [.bits (.int .u64)]
    return { s with arm := { a with valTypes := a.valTypes ++ vs } }
  | .scalar ty =>
    return { s with arm := { a with valTypes := a.valTypes ++ [.bits (.int ty.width)] } }
  | .simd128 | .simd256 =>
    let w := if t == .simd128 then SimdWidth.v128 else .v256
    return { s with arm := { a with valTypes := a.valTypes ++ [.bits (.vec ⟨w,.u8⟩)] } }
  | .handle (.feat f) =>
    return { s with arm := { a with hiddenCaps := a.hiddenCaps ++ [.feat f] } }
  | .handle k => return buffer s k
  | .adt id =>
    -- A processed one-arm type with no register values or capabilities
    -- contributes the empty tensor and needs no PackDecl.
    let some sub := packs.lookup? id | return s
    let q := a.existsQuant
    let pv := q.packs.length
    let ps := (List.range sub.poolArity).map fun i => PackPool.param (s.pools + i)
    let tag := if sub.disc = .tag then [ValTy.packTag id ps pv] else []
    let slots := (List.range sub.slotCount).map fun i => ValTy.packSlot id ps pv i
    let caps := if sub.isCopy then [] else [CapTy.packCap id ps pv]
    return { pools := s.pools + sub.poolArity, arm := { a with
      existsQuant := { q with packs := pv :: q.packs }
      valTypes := a.valTypes ++ tag ++ slots
      hiddenCaps := a.hiddenCaps ++ caps } }

private def packDisc (packs : PackTable) (arms : List PackArm) : PackDisc := Id.run do
  if let [_] := arms then return .unit
  if let [a,b] := arms then
    let some index := Verify.Table.make packs | return .tag
    for (v,i) in b.valTypes.zipIdx do
      if i ≥ a.valTypes.length && Verify.slotHasNiche index true packs.length v then
        return .nicheNull i
  return .tag

private def pack (ww : WordWidth) (packs : PackTable) (a : FoAdt) : Option PackDecl := do
  let mut arms := []
  let mut poolArity := 0
  let mut slotCount := 0
  for c in a.ctors do
    let s := c.fields.foldl (addField ww packs) { pools := poolArity }
    poolArity := s.pools
    slotCount := max slotCount s.arm.valTypes.length
    arms := s.arm :: arms
  arms := arms.reverse
  let disc := packDisc packs arms
  if disc = .unit && slotCount == 0 && arms.all (·.hiddenCaps.isEmpty) then none
  else some { poolArity, disc, slotCount, arms }

private def dependencies (a : FoAdt) : List Nat :=
  a.ctors.flatMap fun c => c.fields.filterMap fun
    | .adt i => some i
    | _ => none

end Layout

/-- Both tables use the original FoProg ADT IDs, even for forward references.
Only pure data has a container. A one-arm zero-slot type has no register pack. -/
def computeLayouts (adts : Array FoAdt) (arena : Bool := false) (ww : WordWidth := .w64) :
    Except String Layouts := do
  -- In arena mode ADTs describe heap records only. No recursive expansion
  -- into the schema or register packs is needed.
  if arena then return {}
  let graph := adts.toList.zipIdx.map fun (a,i) => (i, Layout.dependencies a)
  for (i,deps) in graph do
    if deps.any (· ≥ adts.size) then throw s!"{adts[i]!.name} has a missing ADT dependency"
  let some order := Verify.order graph
    | throw "recursive unboxed ADT requires an arena, index or pool"
  let mut schema := []
  let mut packs := []
  for i in order do
    let a := adts[i]!
    if a.ctors.isEmpty then throw s!"{a.name} has no arms, erase Empty before layout"
    if a.ctors.length > 65536 then throw s!"{a.name} exceeds the 16-bit tag range"
    -- Slice products are open tensors over the function's universal
    -- interval. Only the independent payload can have a closed layout.
    if a.ctors.any (·.fields.contains (.handle .mutU64Slice)) then continue
    if let some cl := Layout.container ww schema a then schema := (i,cl) :: schema
    if let some pd := Layout.pack ww packs a then packs := (i,pd) :: packs
  validateLayouts schema packs ww
  return ⟨schema,packs⟩

end LambekExtract
