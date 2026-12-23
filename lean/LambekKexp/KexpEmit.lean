import Std
import LambekKernel.KexpParse

namespace LambekKexp
open LambekKernel LambekKernel.Kexp LambekStd

inductive NameEntry where
  | anonymous
  | str (parent off len : UInt32)
  | num (parent : UInt32) (value : UInt64)
  | numBig (parent off len : UInt32)
  deriving BEq, Hashable

inductive LevelEntry where
  | zero
  | succ (child : UInt32)
  | max (left right : UInt32)
  | imax (left right : UInt32)
  | param (name : UInt32)
  deriving BEq, Hashable

inductive ExprEntry where
  | bvar (index : UInt64)
  | sort (level : UInt32)
  | const (name off len : UInt32)
  | app (fn arg : UInt32)
  | lam (name binder domain body : UInt32)
  | forallE (name binder domain body : UInt32)
  | letE (name type value body : UInt32) (nonDep : Bool)
  | litNat (off len : UInt32)
  | litStr (off len : UInt32)
  | litByteArray (off len : UInt32)
  | mdata (inner : UInt32)
  | proj (name index obj : UInt32)
  deriving BEq, Hashable

structure DeclEntry where
  kind : UInt32
  name : UInt32
  lparamsOff : UInt32
  lparamsLen : UInt32
  typeExprId : UInt32
  valExprId : UInt32
  metaA : UInt32
  metaB : UInt32
  deriving BEq, Hashable, Inhabited

structure InductType where
  name : UInt32
  typeExprId : UInt32
  ctors : Array (UInt32 × UInt32)
  flags : UInt32 := 0

structure KexpBuilder where
  bytes : ByteArray := .empty
  aux : Array UInt32 := #[]
  names : Array NameEntry := #[.anonymous]
  levels : Array LevelEntry := #[.zero]
  exprs : Array ExprEntry := #[]
  decls : Array DeclEntry := #[]
  byteOffsets : Std.HashMap ByteArray UInt32 := ∅
  auxOffsets : Std.HashMap (Array UInt32) UInt32 := ∅
  nameIds : Std.HashMap NameEntry UInt32 := {(.anonymous, 0)}
  levelIds : Std.HashMap LevelEntry UInt32 := {(.zero, 0)}
  exprIds : Std.HashMap ExprEntry UInt32 := ∅
  declIds : Std.HashMap DeclEntry UInt32 := ∅

namespace KexpBuilder

def init : KexpBuilder := {}

def addBytes (builder : KexpBuilder) (data : ByteArray) : KexpBuilder × UInt32 :=
  if data.isEmpty then (builder, 0) else
  match builder.byteOffsets[data]? with
  | some off => (builder, off)
  | none =>
    let off := builder.bytes.size.toUInt32
    ({builder with bytes := builder.bytes ++ data,
                   byteOffsets := builder.byteOffsets.insert data off}, off)

def addAux (builder : KexpBuilder) (words : Array UInt32) : KexpBuilder × UInt32 :=
  if words.isEmpty then (builder, 0) else
  match builder.auxOffsets[words]? with
  | some off => (builder, off)
  | none =>
    let off := builder.aux.size.toUInt32
    ({builder with aux := builder.aux ++ words,
                   auxOffsets := builder.auxOffsets.insert words off}, off)

def addName (builder : KexpBuilder) (entry : NameEntry) : KexpBuilder × UInt32 :=
  match builder.nameIds[entry]? with
  | some id => (builder, id)
  | none =>
    let id := builder.names.size.toUInt32
    ({builder with names := builder.names.push entry, nameIds := builder.nameIds.insert entry id}, id)

def addStrName (builder : KexpBuilder) (parent : UInt32) (part : String) : KexpBuilder × UInt32 :=
  let (builder, off) := builder.addBytes part.toUTF8
  builder.addName (.str parent off part.utf8ByteSize.toUInt32)

private def natBytes (value : Nat) : ByteArray := Id.run do
  if value == 0 then return .empty
  let size := value.log2 / 8 + 1
  let mut data := ByteArray.emptyWithCapacity size
  for index in [:size] do
    data := data.push (value >>> (8 * index)).toUInt8
  return data

def addLeanName (builder : KexpBuilder) : Lean.Name → KexpBuilder × UInt32
  | .anonymous => (builder, 0)
  | .str parent part =>
    let (builder, id) := builder.addLeanName parent
    builder.addStrName id part
  | .num parent value =>
    let (builder, id) := builder.addLeanName parent
    if value < 2^64 then builder.addName (.num id value.toUInt64) else
    let data := natBytes value
    let (builder, off) := builder.addBytes data
    builder.addName (.numBig id off data.size.toUInt32)

def addLevel (builder : KexpBuilder) (entry : LevelEntry) : KexpBuilder × UInt32 :=
  match builder.levelIds[entry]? with
  | some id => (builder, id)
  | none =>
    let id := builder.levels.size.toUInt32
    ({builder with levels := builder.levels.push entry, levelIds := builder.levelIds.insert entry id}, id)

def addExpr (builder : KexpBuilder) (entry : ExprEntry) : KexpBuilder × UInt32 :=
  match builder.exprIds[entry]? with
  | some id => (builder, id)
  | none =>
    let id := builder.exprs.size.toUInt32
    ({builder with exprs := builder.exprs.push entry, exprIds := builder.exprIds.insert entry id}, id)

def addConst (builder : KexpBuilder) (name : UInt32) (levels : Array UInt32 := #[]) :
    KexpBuilder × UInt32 :=
  let (builder, off) := builder.addAux levels
  builder.addExpr (.const name off levels.size.toUInt32)

def addLitNat (builder : KexpBuilder) (value : Nat) : KexpBuilder × UInt32 :=
  let data := natBytes value
  let (builder, off) := builder.addBytes data
  builder.addExpr (.litNat off data.size.toUInt32)

def addLitStr (builder : KexpBuilder) (value : String) : KexpBuilder × UInt32 :=
  let (builder, off) := builder.addBytes value.toUTF8
  builder.addExpr (.litStr off value.utf8ByteSize.toUInt32)

def addLitByteArray (builder : KexpBuilder) (value : ByteArray) : KexpBuilder × UInt32 :=
  let (builder, off) := builder.addBytes value
  builder.addExpr (.litByteArray off value.size.toUInt32)

def addDecl (builder : KexpBuilder) (kind name : UInt32) (lparams : Array UInt32)
    (typeExprId valExprId metaA metaB : UInt32) : KexpBuilder :=
  let (builder, off) := builder.addAux lparams
  let entry : DeclEntry := ⟨kind, name, off, lparams.size.toUInt32, typeExprId, valExprId, metaA, metaB⟩
  if builder.declIds.contains entry then builder else
  let id := builder.decls.size.toUInt32
  {builder with decls := builder.decls.push entry, declIds := builder.declIds.insert entry id}

def addAxiom (builder : KexpBuilder) (name typeExprId : UInt32) (lparams : Array UInt32 := #[])
    (isUnsafe := false) : KexpBuilder :=
  builder.addDecl DeclKind.ax name lparams typeExprId 0 isUnsafe.toUInt32 0

def addDefn (builder : KexpBuilder) (name typeExprId valExprId : UInt32)
    (lparams : Array UInt32 := #[]) (hint := hintRegular) (safety := safetySafe)
    (height : UInt32 := 1) : KexpBuilder :=
  builder.addDecl DeclKind.defn name lparams typeExprId valExprId (hint ||| (safety <<< safetyShift))
    (if hint == hintRegular then height else 0)

def addThm (builder : KexpBuilder) (name typeExprId valExprId : UInt32)
    (lparams : Array UInt32 := #[]) : KexpBuilder :=
  builder.addDecl DeclKind.thm name lparams typeExprId valExprId 0 0

def addOpaque (builder : KexpBuilder) (name typeExprId valExprId : UInt32)
    (lparams : Array UInt32 := #[]) (isUnsafe := false) : KexpBuilder :=
  builder.addDecl DeclKind.opaqueDecl name lparams typeExprId valExprId isUnsafe.toUInt32 0

def addQuot (builder : KexpBuilder) (typeExprId : UInt32) (lparams : Array UInt32 := #[]) :
    KexpBuilder :=
  let (builder, name) := builder.addStrName 0 "Quot"
  builder.addDecl DeclKind.quot name lparams typeExprId 0 0 0

def addInduct (builder : KexpBuilder) (first : InductType) (rest : Array InductType := #[])
    (numParams : UInt32 := 0) (lparams : Array UInt32 := #[]) (isUnsafe := false) : KexpBuilder := Id.run do
  let mut result := builder
  let mut types := #[]
  for member in #[first] ++ rest do
    let ctors := member.ctors.foldl (fun words ctor => (words.push ctor.1).push ctor.2) #[]
    let (next, off) := result.addAux ctors
    result := next
    types := types ++ #[member.name, member.typeExprId, off, member.ctors.size.toUInt32, member.flags]
  let (packed, off) := result.addAux types
  return packed.addDecl DeclKind.induct first.name lparams numParams off isUnsafe.toUInt32
    (rest.size + 1).toUInt32

private def four (out : LinBuf) (first second third fourth : UInt32) : LinBuf :=
  (((out.writeU32LE first).writeU32LE second).writeU32LE third).writeU32LE fourth

private def writeName (out : LinBuf) : NameEntry → LinBuf
  | .anonymous => four out NameTag.anonymous 0 0 0
  | .str parent off len => four out NameTag.str parent off len
  | .num parent value => four out NameTag.num parent (lo64 value) (hi64 value)
  | .numBig parent off len => four out NameTag.numBig parent off len

private def writeLevel (out : LinBuf) : LevelEntry → LinBuf
  | .zero => four out LevelTag.zero 0 0 0
  | .succ child => four out LevelTag.succ child 0 0
  | .max left right => four out LevelTag.max left right 0
  | .imax left right => four out LevelTag.imax left right 0
  | .param name => four out LevelTag.param name 0 0

private def writeExpr (pool : RoBytes) (out : LinBuf) (entry : ExprEntry) : LinBuf :=
  let emit := fun tag first second third fourth fifth =>
    ((four out tag first second third).writeU32LE fourth).writeU32LE fifth
  match entry with
  | .bvar index => emit ExprTag.bvar (lo64 index) (hi64 index) 0 0 0
  | .sort level => emit ExprTag.sort level 0 0 0 0
  | .const name off len => emit ExprTag.const name off len 0 0
  | .app fn arg => emit ExprTag.app fn arg 0 0 0
  | .lam name binder domain body => emit ExprTag.lam name binder domain body 0
  | .forallE name binder domain body => emit ExprTag.forallE name binder domain body 0
  | .letE name type value body nonDep => emit ExprTag.letE name type value body nonDep.toUInt32
  | .litNat off len =>
    let value := if len ≤ 8 then KexpParse.lowBytes pool off.toUInt64 len.toUInt64 0 else 0
    if len ≤ 8 && value.toNat < smallNatLimit then
      emit ExprTag.litNat off len (lo64 value) (hi64 value) 1
    else emit ExprTag.litNat off len 0 0 0
  | .litStr off len => emit ExprTag.litStr off len 0 0 0
  | .litByteArray off len => emit ExprTag.litByteArray off len 0 0 0
  | .mdata inner => emit ExprTag.mdata inner 0 0 0 0
  | .proj name index obj => emit ExprTag.proj name index obj 0 0

private def writeDecl (out : LinBuf) (entry : DeclEntry) : LinBuf :=
  let out := four out entry.kind entry.name entry.lparamsOff entry.lparamsLen
  four out entry.typeExprId entry.valExprId entry.metaA entry.metaB

private def pad (out : LinBuf) : LinBuf := Id.run do
  let mut result := out
  for _ in [out.data.size:align8 out.data.size] do result := result.push 0
  return result

def finish (builder : KexpBuilder) (policy : UInt32) (parentHash : UInt64 := 0) : ByteArray := Id.run do
  let layout := sectionOffsets builder.names.size builder.levels.size builder.exprs.size
    builder.decls.size builder.bytes.size builder.aux.size
  let out : LinBuf := ⟨.emptyWithCapacity layout.fileSize, layout.fileSize.toUInt64⟩
  let out := four out magic version policy (if parentHash == 0 then 0 else hasParentHash)
  let out := four out builder.names.size.toUInt32 builder.levels.size.toUInt32
    builder.exprs.size.toUInt32 builder.decls.size.toUInt32
  let out := (out.writeU32LE builder.bytes.size.toUInt32).writeU32LE builder.aux.size.toUInt32
  let out := ((out.writeU64LE 0).writeU64LE parentHash).writeU64LE (layout.fileSize - headerSize).toUInt64
  let out := pad {out with data := out.data ++ builder.bytes}
  let out := pad (builder.aux.foldl LinBuf.writeU32LE out)
  let out := builder.names.foldl writeName out
  let out := builder.levels.foldl writeLevel out
  let out := builder.exprs.foldl (writeExpr (.ofByteArray builder.bytes)) out
  let mut data := (builder.decls.foldl writeDecl out).data
  let digest := putLeU64 (fnv1a64 data headerSize)
  for byte in digest, index in [Header.sliceHash:Header.parentHash] do
    data := data.set! index byte
  return data

end KexpBuilder

def encodeExpect (policy : UInt32) (builder : KexpBuilder) (typeExprId : UInt32) : ByteArray :=
  let (builder, name) := builder.addStrName 0 "_expect"
  let target := {builder with decls := #[], declIds := ∅}
  (target.addAxiom name typeExprId).finish policy

end LambekKexp
