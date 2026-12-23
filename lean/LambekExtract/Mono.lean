import LambekExtract.Loader
import LambekExtract.Linear

namespace LambekExtract
open Lean Compiler LCNF

namespace Mono

private def head (t : Expr) := t.getAppFn.constName?.getD .anonymous

private def scalar? : Name → Option ScalarTy
  | `UInt8 => some .u8
  | `UInt16 => some .u16
  | `UInt32 => some .u32
  | `UInt64 => some .u64
  | `Bool => some .bool
  | _ => none

/-- Only the fixed-width primitive families and the opaque library boundary.
Canonicalize instance wrappers to the same intrinsic as the explicit operation. -/
def intrinsic? (n : Name) : Option Name := Id.run do
  if (`LambekStd).isPrefixOf n then return some n
  if [`Bool.and,`Bool.or,`Bool.not,`Bool.xor,`Bool.decEq,`Bool.beq].contains n then
    return some n
  if n == `instDecidableNot then return some `Bool.not
  if n == `instDecidableAnd then return some `Bool.and
  if n == `instDecidableOr then return some `Bool.or
  if n == `instDecidableIff then return some `Bool.beq
  for ty in [`UInt8,`UInt16,`UInt32,`UInt64,`Bool] do
    for (rel,op) in [("Eq","decEq"),("Lt","decLt"),("Le","decLe"),
                     ("LT","decLt"),("LE","decLe")] do
      if n == ("instDecidable" ++ rel ++ ty.toString).toName then return some (.str ty op)
  if ![`UInt8,`UInt16,`UInt32,`UInt64].contains n.getPrefix then return none
  let .str _ op := n | return none
  if ["add","sub","mul","div","mod","neg","land","lor","xor","shiftLeft","shiftRight",
      "complement","toUInt8","toUInt16","toUInt32","toUInt64","decEq","decLt","decLe",
      "beq","blt","ble","compare"].contains op then return some n
  return none

/- Arena specialization separates the static spine (types, dictionaries,
function symbols and partial applications) from its runtime leaves. A local
function site identifies its code and lexical type substitution only. -/
private inductive Target where
  | global (name : Name) (levels : List Level)
  | lifted (site : Nat)
deriving BEq, Hashable, Inhabited

private inductive Actual where
  | type (t : Expr)
  | erased
  | data (id : Nat) (source : Expr)
  | fn (target : Target) (args : List Actual)
  | dict (name : Name) (fields : List Actual)
deriving BEq, Hashable, Inhabited

private structure Site where
  name : Name
  decl : FunDecl .pure
  subst : List (FVarId × Expr)
  captures : List FVarId
deriving Inhabited

private structure World where
  arena : Bool := false
  ww : LambekSpec.WordWidth := .w64
  sites : Array Site := #[]
  siteIds : Std.HashMap (Target × FVarId × List (FVarId × Expr)) Nat := {}
  instances : Std.HashMap (Target × List Actual) Nat := {}
  types : Std.HashMap Expr Nat := {}
  adts : Array FoAdt := #[]
  keys : Std.HashMap (Name × List Level × List Expr) Nat := {}
  funcs : Array FoFunc := #[]
  next : Nat := 0

private abbrev M := StateT World CoreM

private def fresh : M Nat := do
  let i := (← get).next
  modify fun s => { s with next := i+1 }
  return i

private def adt (i : Nat) : M FoAdt := do
  let some a := (← get).adts[i]? | throwError "unknown ADT {i}"
  return a

private def ctorFields (t : Expr) (n : Name) : CoreM (List Expr) := do
  let .ctorInfo c ← getConstInfo n | throwError "expected constructor {n}"
  let raw := c.type.instantiateLevelParams c.levelParams t.getAppFn.constLevels!
  let ty ← Meta.MetaM.run' (toLCNFType raw)
  let mut ty ← instantiateForall ty (t.getAppArgs.take c.numParams)
  let mut fs := []
  for _ in [:c.numFields] do
    let .forallE _ dom body _ := ty.headBeta | throwError "invalid constructor {n}"
    fs := dom.headBeta :: fs
    ty := body.instantiate1 anyExpr
  return fs.reverse

/-- ST.Out carries an erased Void state. For EStateM the error must be
impossible and the state must be the erased IO world. -/
private def payload? (t : Expr) : Option Expr := do
  match head t, t.getAppArgs.toList with
  | `ST.Out, [_,a] => return a
  | `EStateM.Result, [e,w,a] =>
    guard (e.isConstOf `Empty && w.isConstOf `IO.RealWorld)
    return a
  | _, _ => none

-- RealWorld is opaque and can become lcAny in .base. Recover it only
-- where the source signature supplies the missing type.
private def restoreWorld (t raw : Expr) : Expr := Id.run do
  if t.isAny && raw.isConstOf `IO.RealWorld then return raw
  if t.isAppOf `EStateM.Result && raw.isAppOf `EStateM.Result then
    if let [e,w,a] := t.getAppArgs.toList then
      if w.isAny && raw.getAppArgs[1]?.any (·.isConstOf `IO.RealWorld) then
        return mkApp3 t.getAppFn e (mkConst `IO.RealWorld) a
  return t

/-- Instantiate type constructors such as m in List (m α) throughout the
type. Borrow annotations are irrelevant to the arena representation. -/
private partial def arenaType (ty : Expr) : Expr :=
  let t := ty.consumeMData.headBeta
  if t.isApp then mkAppN t.getAppFn (t.getAppArgs.map arenaType) else t

private partial def shape (ty : Expr) (path : List Expr := []) : M FoTy := do
  let arena := (← get).arena
  let t := if arena then arenaType ty else ty.consumeMData.headBeta
  let n := head t
  if t.isErased || t.isVoid || isTypeFormerType t ||
      [`Unit,`PUnit,`Empty,`PEmpty,`ST.Internal.Void,`IO.RealWorld].contains n then return .erased
  if t.isForall || t.isLambda then throwError "higher-order function type {t}"
  if let some k := handleKind? n then return .handle k
  if let some s := scalar? n then return .scalar s
  if n == `LambekStd.Simd128 then return .simd128
  if n == `LambekStd.Simd256 then return .simd256
  if n == `Decidable then return .scalar .bool
  if let some a := payload? t then return ← shape a path
  if arena then
    match n with
    | `Nat => return .arena .nat
    | `Int => return .arena .int
    | `Char => return .scalar .u32
    | `USize => return .scalar (if (← get).ww == .w32 then .u32 else .u64)
    | `String => return .arena .string
    | `ByteArray => return .arena .byteArray
    | `Array =>
      let some a := t.getAppArgs[0]? | throwError "missing Array element type"
      let elem ← shape a path
      let ww := (← get).ww
      return .arena (.array (match elem with
        | .arena k => some k
        | .scalar .u64 => if ww == .w32 then some .u64 else none
        | _ => none))
    | _ => pure ()
  if [`Nat,`String,`Array,`ByteArray].contains n then throwError "unsupported runtime type {t}"
  if t.isAny || t.isFVar then throwError "unresolved runtime type {t}"
  if let some i := (← get).types[t]? then return if arena then .arena (.adt i) else .adt i
  if path.contains t then throwError "recursive unboxed ADT {t} requires an arena or index"
  let some info ← getInductiveInfo? n | throwError "unsupported first-order type {t}"
  if info.isRec && !arena then throwError "recursive unboxed ADT {t} requires an arena or index"
  if info.ctors.isEmpty then return .erased
  let slot := (← get).adts.size
  if arena then
    if info.isRec && path.any (fun a => head a == n && a.getAppArgs.all fun arg =>
        t.getAppArgs.any fun b => (b.find? (· == arg)).isSome) then
      throwError "non-regular recursive type {t}"
    modify fun s => { s with types := s.types.insert t slot, adts := s.adts.push default }
  let ctors ← info.ctors.mapM fun name => do
    let fields ← (← ctorFields t name).mapM fun f => shape f (t :: path)
    return FoCtor.mk name fields
  let i := (← get).adts.size
  let decl := FoAdt.mk n (t.getAppArgs.toList.map toString) ctors
  if arena then
    modify fun s => { s with adts := s.adts.set! slot decl }
    return .arena (.adt slot)
  modify fun s => { s with adts := s.adts.push decl, types := s.types.insert t i }
  return .adt i

private def literal : LitValue → CoreM FoLit
  | .nat v => pure (.nat v)
  | .uint8 v => pure (.uint8 v)
  | .uint16 v => pure (.uint16 v)
  | .uint32 v => pure (.uint32 v)
  | .uint64 v => pure (.uint64 v)
  | .str _ => throwError "unsupported runtime String literal"
  | .byteArray _ => throwError "unsupported runtime ByteArray literal"
  | .usize _ => throwError "unsupported USize literal"

private def ofNat (n : Name) (v : Nat) : CoreM FoLit := do
  match n with
  | `UInt8 => return .uint8 (UInt8.ofNat v)
  | `UInt16 => return .uint16 (UInt16.ofNat v)
  | `UInt32 => return .uint32 (UInt32.ofNat v)
  | `UInt64 => return .uint64 (UInt64.ofNat v)
  | _ => throwError "unsupported Nat conversion to {n}"

private def variables (args : Array (Arg .pure)) :=
  args.toList.filterMap fun | .fvar v => some v | _ => none

private def tableType (t : Expr) := t.isAppOf `Array || t.isConstOf `ByteArray

/-- Interpret the closed literal fragment only. Never execute arbitrary code
from the module being extracted, or turn a dynamic push into a static value. -/
private partial def tableLiteral (t : Expr) (code : Code .pure)
    (nums : Std.HashMap FVarId FoLit := {}) (arrays : Std.HashMap FVarId (List FoLit) := {}) :
    CoreM FoRhs := do
  match code with
  | .let d k =>
    match d.value with
    | .lit (.str str) => tableLiteral t k (nums.insert d.fvarId (.string str)) arrays
    | .lit (.byteArray bs) =>
      tableLiteral t k nums (arrays.insert d.fvarId (bs.data.toList.reverse.map FoLit.uint8))
    | .lit l => tableLiteral t k (nums.insert d.fvarId (← literal l)) arrays
    | .const n _ args =>
      match n, variables args with
      | `Array.mkEmpty, [size] | `Array.emptyWithCapacity, [size] =>
        unless nums.contains size do throwError "non-constant Array capacity"
        tableLiteral t k nums (arrays.insert d.fvarId [])
      | `Array.empty, [] | `ByteArray.empty, [] => tableLiteral t k nums (arrays.insert d.fvarId [])
      | `Array.push, [a,x] | `ByteArray.push, [a,x] =>
        let some xs := arrays[a]? | throwError "non-static Array"
        let some v := nums[x]? | throwError "non-static Array element"
        tableLiteral t k nums (arrays.insert d.fvarId (v::xs))
      | `String.toUTF8, [a] | `String.toByteArray, [a] =>
        let some (.string str) := nums[a]? | throwError "expected a literal UTF-8 table"
        let bytes := str.toUTF8.toList.reverse.map FoLit.uint8
        tableLiteral t k nums (arrays.insert d.fvarId bytes)
      | `ByteArray.mk, [a] =>
        let some xs := arrays[a]? | throwError "non-static ByteArray"
        tableLiteral t k nums (arrays.insert d.fvarId xs)
      | _, _ => throwError "unsupported static table operation {n}"
    | _ => throwError "non-literal Array or ByteArray binding"
  | .return v =>
    let some rev := arrays[v]? | throwError "non-static Array or ByteArray result"
    let xs := rev.reverse
    if t.isConstOf `ByteArray then
      return .staticBytes (← xs.mapM fun | .uint8 b => pure b | _ => throwError "expected UInt8")
    match t.getAppArgs[0]?.map head with
    | some `UInt16 =>
      return .staticU16s (← xs.mapM fun | .uint16 b => pure b | _ => throwError "expected UInt16")
    | some `UInt32 =>
      return .staticU32s (← xs.mapM fun | .uint32 b => pure b | _ => throwError "expected UInt32")
    | _ => throwError "unsupported static table type {t}"
  | _ => throwError "non-literal Array or ByteArray computation"

private def staticTable (d : Decl .pure) : CoreM FoRhs := do
  unless d.params.isEmpty do throwError "{d.name} has a non-static Array or ByteArray result"
  let .code c := d.value | throwError "{d.name} is an opaque table"
  try tableLiteral d.type c catch ex => throwError "{d.name}: {ex.toMessageData}"

private structure Local where
  id : Nat
  ty : FoTy
  source : Expr

private structure Context where
  owner : Target := .global .anonymous []
  staticArgs : Std.HashMap FVarId Actual := {}
  -- Extra arguments to apply on every return path, e.g. StateT's state.
  pending : List Actual := []
  subst : List (FVarId × Expr)
  path : List Name
  result : Expr
  retTy : FoTy
  vars : Std.HashMap FVarId Local := {}
  jumps : Std.HashMap FVarId (Nat × List FoTy) := {}
  workers : Std.HashMap FVarId (Name × List Level) := {}
  literals : Std.HashMap FVarId Nat := {}
  emptyScruts : Std.HashMap FVarId FoRhs := {}

private def Context.inst (ctx : Context) (t : Expr) : Expr :=
  (t.replaceFVars (ctx.subst.toArray.map fun p => mkFVar p.1)
    (ctx.subst.toArray.map Prod.snd)).headBeta

private def Context.lookup (ctx : Context) (x : FVarId) : M Local := do
  if ctx.literals.contains x then throwError "unsupported runtime Nat, expected a fixed-width conversion"
  let some v := ctx.vars[x]? | throwError "unbound LCNF variable {x.name}"
  return v

private def Context.bind (ctx : Context) (x : FVarId) (v : Local) :=
  { ctx with vars := ctx.vars.insert x v }

private abbrev Params := List (Nat × FoTy)

/-- A case consumes the sum, but an arm made entirely of copyable fields
can reconstruct it. Keep the recipe lexical, including across nested cases. -/
private def Context.arm (ctx : Context) (x : FVarId) (id k : Nat) (ps : Params) : M Context := do
  let adts := (← get).adts
  if ps.any (fun p => Linear.isLinearTy adts p.2) || !Linear.isLinearTy adts (.adt id) then
    return { ctx with emptyScruts := ctx.emptyScruts.erase x }
  return { ctx with emptyScruts := ctx.emptyScruts.insert x (.ctor id k (ps.map Prod.fst)) }

/-- Collect fresh constructor bindings for one instruction only. Even two
arguments of the same call must receive distinct linear values. -/
private abbrev Uses := StateT (List (Nat × FoTy × FoRhs)) M

private def Context.operand (ctx : Context) (x : FVarId) : Uses Local := do
  let v ← ctx.lookup x
  let some ctor := ctx.emptyScruts[x]? | return v
  let id ← fresh
  modify fun bindings => (id,v.ty,ctor) :: bindings
  return { v with id }

private def withUses (op : Uses α) (k : α → M FoExpr) : M FoExpr := do
  let (v,bindings) ← op.run []
  let body ← k v
  return bindings.foldl (fun e (id,ty,r) => .letVal id ty r e) body

private def bindParams (ctx : Context) (ps : Array (Param .pure)) (raw : Expr := anyExpr) :
    M (Context × Params) := do
  let mut scope := ctx
  let mut params := []
  let mut signature := raw
  for p in ps do
    let mut t := ctx.inst p.type
    if let .forallE _ dom body _ := signature then
      t := restoreWorld t dom
      signature := body.instantiate1 (ctx.inst p.toExpr)
    let ty ← shape t
    let id ← fresh
    scope := scope.bind p.fvarId ⟨id,ty,t⟩
    if ty != .erased then params := (id,ty) :: params
  return (scope, params.reverse)

private def arguments (ctx : Context) (args : Array (Arg .pure)) : Uses Params := do
  let xs ← (variables args).mapM fun x => ctx.operand x
  return (xs.filter (·.ty != .erased)).map fun v => (v.id,v.ty)

private def checked (label : Name) (xs : Params) (expected : List FoTy) : M (List Nat) := do
  unless xs.map Prod.snd == expected do
    throwError "{label}: expected {repr expected}, got {repr (xs.map Prod.snd)}"
  return xs.map Prod.fst

private def alias (value : Local) (ty : FoTy) : M FoRhs := do
  if ty == .erased then return .erased
  unless value.ty == ty do throwError "invalid first-order alias {repr value.ty} to {repr ty}"
  return .var value.id

private def project (v : Local) (n : Name) (i : Nat) (ty : FoTy) : M FoRhs := do
  if (← get).arena && i == 0 then
    match n with
    | `Array => return .intrinsic `Array.toList [v.id]
    | `ByteArray => return .intrinsic `ByteArray.data [v.id]
    | `String => return .intrinsic `String.toByteArray [v.id]
    | `Char => return ← alias v ty
    | _ => pure ()
  if n == `Decidable || n == `ST.Out then
    if i == 0 then return ← alias v ty
    if ty == .erased then return .erased
  if v.ty == .simd128 && ty == .scalar .u64 && i < 2 then
    return .intrinsic (if i == 0 then `LambekStd.Simd128.lo else `LambekStd.Simd128.hi) [v.id]
  if let .handle kind := v.ty then
    if handleKind? n == some kind && (ty matches .scalar _) then
      if let some info := getStructureInfo? (← getEnv) n then
        if let some proj := info.getProjFn? i then return .intrinsic proj [v.id]
    throwError "unsupported projection {n}.{i} on opaque handle"
  let some id := (match v.ty with
    | .adt id | .arena (.adt id) => some id
    | _ => none)
    | throwError "unsupported projection {n}.{i} on {v.source}"
  let a ← adt id
  let [c] := a.ctors | throwError "projection on non-record {n}"
  unless a.name == n && c.fields[i]? == some ty do throwError "invalid projection {n}.{i}"
  if ty == .erased then return .erased
  let some j := c.fieldMap.lookup i | throwError "missing field {n}.{i}"
  return .proj id 0 j v.id

private def construct (ctx : Context) (ci : ConstructorVal) (args : Array (Arg .pure))
    (t : Expr) (ty : FoTy) : Uses FoRhs := do
  let n := ci.name
  if ci.induct == `Bool then return .lit (.bool (n == `Bool.true))
  let fields : Array (Arg .pure) := args.extract ci.numParams args.size
  if (payload? t).isSome || ci.induct == `Decidable then
    if n == `EStateM.Result.error then throwError "impossible Empty error constructor"
    if ty == .erased then return .erased
    let some (Arg.fvar x) := fields[0]? | throwError "missing payload for {n}"
    return ← alias (← ctx.operand x) ty
  if ty == .erased then return .erased
  let .adt id := ty | throwError "unsupported constructor {n} for {t}"
  let some c := (← adt id).ctors[ci.cidx]? | throwError "invalid constructor {n}"
  unless c.name == n && fields.size == c.fields.length do throwError "invalid fields for {n}"
  return .ctor id ci.cidx (← checked n (← arguments ctx fields) c.retained)

/-- Tags distinguish pure calls through LCNF common subexpression elimination.
Expose the ordinary allocation to both ownership checking and code generation. -/
private def intrinsicRhs (op : Name) (ps : Params) : M FoRhs := do
  if op.getString! == "allocTag" && (handleKind? op.getPrefix).any (·.owned) then
    let [(_, .scalar .u64), (n, .scalar .u64)] := ps | throwError "invalid arguments to {op}"
    return .intrinsic (.str op.getPrefix "alloc") [n]
  return .intrinsic op (ps.map Prod.fst)

private def signatureResult (d : Decl .pure) (ctx : Context) (raw : Expr) : CoreM Expr := do
  let xs := d.params.map fun p => ctx.inst p.toExpr
  let ret ← instantiateForall d.type xs
  let mut source := raw
  for x in xs do
    let .forallE _ _ b _ := source | break
    source := b.instantiate1 x
  return restoreWorld ret.headBeta source

private def letType (ctx : Context) (d : LetDecl .pure) : M Expr := do
  let t := ctx.inst d.type
  if t.isAppOf `EStateM.Result || t.isAny then
    if let .const n _ args := d.value then
      if n == `EStateM.Result.ok then
        if let some (.fvar x) := args.back? then
          let state ← ctx.lookup x
          if state.source.isConstOf `IO.RealWorld then
            return restoreWorld t (mkApp3 t.getAppFn anyExpr state.source anyExpr)
      if let some ci := (← getEnv).find? n then
        let mut raw := ci.type
        for arg in args do
          let .forallE _ _ body _ := raw | break
          raw := body.instantiate1 (ctx.inst arg.toExpr)
        return restoreWorld t raw
  return t

-- Only known dictionaries are static. A record containing an arbitrary
-- function is not a dictionary and must still fail first-order shaping.
private def dictionary (n : Name) : Bool :=
  [`BEq,`Ord,`LT,`LE,`Inhabited,`Nonempty,`ToString,`Repr,`Append,`HAppend,
   `Add,`HAdd,`Sub,`HSub,`Mul,`HMul,`Div,`HDiv,`Mod,`HMod,`Pow,`HPow,`Neg,
   `NatCast,`IntCast,`OfNat,`GetElem,`GetElem?,`EmptyCollection,`Membership,`ForIn,`ForIn',
   `Monad,`Applicative,`Pure,`Bind,`Functor,`Seq,`SeqLeft,`SeqRight,`MonadLift,
   `MonadLiftT,`MonadState,`MonadStateOf,`MonadExcept,`MonadExceptOf,
   `String.Slice.Pattern.ForwardPattern].contains n

/-- Only primitive first-order operations terminate specialization here.
In particular, callbacks such as Array.modify are ordinary LCNF calls. -/
private def arenaIntrinsic? (n : Name) : Option Name := Id.run do
  if let some op := intrinsic? n then return some op
  if n == `String.Internal.append then return some `String.append
  if n == `String.toListImpl then return some `String.toList
  if n == `Nat.reprFast then return some `Nat.repr
  if [`getObjTagNat,`System.Platform.getNumBits,`List.toArray,`outOfBounds,`panicCore,
      `String.Slice.Pattern.Internal.memcmpStr].contains n then
    return some n
  let .str ns op := n | return none
  let ops := match ns with
    | `Nat => ["zero","succ","add","sub","mul","div","mod","pow","land","lor","xor",
        "shiftLeft","shiftRight","log2","testBit","beq","ble","blt","decEq","decLe",
        "decLt","gcd","repr","toUInt8","toUInt16","toUInt32","toUInt64","toUSize"]
    | `Int => ["ofNat","negSucc","natAbs","toNat","add","sub","mul","tdiv","tmod",
        "ediv","emod","neg","ble","blt","beq","decEq","decLe","decLt","repr"]
    | `String => ["mk","ofList","toList","append","toUTF8","toByteArray","utf8ByteSize",
        "beq","decEq","length","isEmpty","push","ofByteArray"]
    | `Char => ["mk","ofNat","ofNatAux","toNat","decEq","decLe","decLt","beq"]
    | `USize => ["ofNat","ofNatLT","toNat","add","sub","mul","div","mod","decEq","decLt",
        "decLe","beq","repr","toUInt64","toUInt32","shiftLeft","shiftRight"]
    | `UInt8 | `UInt16 | `UInt32 | `UInt64 => ["ofNat","ofNatLT","toNat","toUSize"]
    | `Array | `ByteArray => ["empty","emptyWithCapacity","mkEmpty","mk","size","usize",
        "push","get","getInternal","get!","get!Internal","uget","getD","get?","set","uset",
        "set!","setIfInBounds","replicate","extract","append","toList","reverse","copySlice",
        "swap","swapIfInBounds","pop","data"]
    | _ => []
  if ops.contains op then return some n
  return none

private def Context.actual (ctx : Context) (x : FVarId) : M Actual := do
  if let some a := ctx.staticArgs[x]? then return a
  if let some t := ctx.subst.lookup x then return .type t
  let v ← ctx.lookup x
  return if v.ty == .erased then .erased else .data v.id v.source

private def Context.actuals (ctx : Context) (args : Array (Arg .pure)) : M (List Actual) :=
  args.toList.mapM fun
    | .type t => pure (.type (arenaType (ctx.inst t)))
    | .erased => pure .erased
    | .fvar x => ctx.actual x

private def Context.bindActual (ctx : Context) (x : FVarId) (a : Actual) : M Context := do
  match a with
  | .type t => return { ctx with subst := (x,t)::ctx.subst }
  | .data id t => return ctx.bind x ⟨id,← shape t,t⟩
  | .erased => return ctx.bind x ⟨← fresh,.erased,erasedExpr⟩
  | _ => return { ctx with staticArgs := ctx.staticArgs.insert x a }

private def liftLocal (ctx : Context) (f : FunDecl .pure) : M Context := do
  -- Saved LCNF normalizes FVarIds independently per declaration. Reuse
  -- the lexical site across specializations, never the captured values.
  let key := (ctx.owner,f.fvarId,ctx.subst)
  if let some i := (← get).siteIds[key]? then
    let site := (← get).sites[i]!
    return ← ctx.bindActual f.fvarId (.fn (.lifted i) (← site.captures.mapM ctx.actual))
  let used := f.collectUsed
  let captures := (ctx.vars.keys ++ ctx.staticArgs.keys).filter used.contains
    |>.mergeSort (fun a b => Name.lt a.name b.name)
  let i := (← get).sites.size
  let name := Name.num (.str (ctx.path.headD .anonymous) "_lambda") i
  let site : Site := ⟨name,f,ctx.subst,captures⟩
  modify fun s => { s with sites := s.sites.push site, siteIds := s.siteIds.insert key i }
  ctx.bindActual f.fvarId (.fn (.lifted i) (← captures.mapM ctx.actual))

/-- Renumber just the dynamic leaves in parameter order. Thus the same
specialization accepts different values of the same captured variables. -/
private partial def numberLeaves : Actual → StateM (Array (Nat × Expr)) Actual
  | .data id t => do
    let i := (← get).size
    modify (·.push (id,t))
    return .data i t
  | .fn f args => return .fn f (← args.mapM numberLeaves)
  | .dict n fields => return .dict n (← fields.mapM numberLeaves)
  | a => pure a

private structure Template where
  target : Target
  name : Name
  params : List FVarId
  code : Code .pure
  subst : List (FVarId × Expr) := []
  recursive : Bool := false
deriving Inhabited

private def template (target : Target) : M Template := do
  match target with
  | .lifted i =>
    let s := (← get).sites[i]!
    return { target, name := s.name, params := s.captures ++ s.decl.params.toList.map Param.fvarId,
             subst := s.subst, code := s.decl.value }
  | .global n us =>
    let d ← getBaseDecl n
    let .code code := d.value | throwError "unsupported arena external {n}"
    return { target, name := n, params := d.params.toList.map Param.fvarId, recursive := d.recursive,
             code := code.instantiateValueLevelParams d.levelParams us }

/-- Repeated nesting of the same lexical lambda on a recursive edge
would require an unbounded environment. Passing a closure unchanged
has already hit the signature cache before reaching this check. -/
private partial def nestedCapture (sites : List Nat) : Actual → Bool
  | .fn (.lifted i) args => sites.contains i || args.any (nestedCapture (i::sites))
  | .fn _ args | .dict _ args => args.any (nestedCapture sites)
  | _ => false

private def enter (d : Template) (args : List Actual) (path : List Name)
    (t : Expr) (ty : FoTy) : M Context := do
  if path.contains d.name && args.any (nestedCapture []) then
    throwError "recursive closure growth at {d.name}"
  if path.length ≥ (← readThe Core.Context).maxRecDepth then
    throwError "specialization depth exceeded at {d.name}"
  if d.params.length > args.length then
    throwError "{d.name}: expected {d.params.length} arguments, got {args.length}"
  let mut ctx : Context := { owner := d.target, subst := d.subst, path := d.name :: path,
                             result := t, retTy := ty }
  for x in d.params, a in args do ctx ← ctx.bindActual x a
  return { ctx with pending := args.drop d.params.length }

private def emitData (t : Expr) (rhs : FoRhs) : Uses Actual := do
  let ty ← shape t
  let id ← fresh
  modify fun bs => (id,ty,rhs)::bs
  return if ty == .erased then .erased else .data id t

private def runtimeArgs (args : List Actual) : M Params := do
  let mut ps := []
  for a in args do
    match a with
    | .data id t => ps := (id,← shape t)::ps
    | .type _ | .erased => pure ()
    | _ => throwError "static closure or dictionary escaped into runtime data"
  return ps.reverse

private def arenaCtor (ci : ConstructorVal) (t : Expr) (args : List Actual) : Uses Actual := do
  let fields := args.drop ci.numParams
  if dictionary ci.induct then return .dict ci.induct fields
  if ci.induct == `Bool then return ← emitData t (.lit (.bool (ci.name == `Bool.true)))
  if ci.induct == `Decidable || (payload? t).isSome then
    let some a := fields.head? | throwError "missing payload for {ci.name}"
    return a
  let ty ← shape t
  if ty == .erased then return .erased
  let .arena (.adt id) := ty | throwError "unsupported arena constructor {ci.name} for {t}"
  let some c := (← adt id).ctors[ci.cidx]? | throwError "unknown constructor {ci.name}"
  unless ci.name == c.name && fields.length == c.fields.length do
    throwError "invalid constructor fields for {ci.name}"
  emitData t (.ctor id ci.cidx (← checked ci.name (← runtimeArgs fields) c.retained))

mutual
/-- Publish each first-order signature before visiting its body. The key
contains no caller variable IDs, including inside local functions. -/
private partial def specializeArena (path : List Name) (target : Target)
    (args : List Actual) (t : Expr) : M (Nat × List Nat) := do
  let (formal,leaves) := (args.mapM numberLeaves).run #[]
  let key := (target,formal)
  let ids := leaves.toList.map Prod.fst
  let retTy ← shape t
  if let some id := (← get).instances[key]? then
    let f := (← get).funcs[id]!
    unless f.retTy == retTy do throwError "result mismatch for {f.origName} at {t}"
    return (id,ids)
  let d ← template target
  try
    let params ← leaves.toList.zipIdx.mapM fun ((_,src),i) => do pure (i,← shape src)
    modify fun w => { w with next := max w.next leaves.size }
    let ctx ← enter d formal path t retTy
    let id := (← get).funcs.size
    let f : FoFunc := ⟨id,d.name,s!"{d.name.toString.replace "." "_"}_{id}",
      params,retTy,.unreachable,d.recursive⟩
    modify fun w => { w with instances := w.instances.insert key id, funcs := w.funcs.push f }
    let body ← lower ctx d.code
    modify fun w => { w with funcs := w.funcs.set! id { f with body } }
    return (id,ids)
  catch ex => throwError "{d.name}: {ex.toMessageData}"

/-- Evaluate the straight-line introduction form of a dictionary. Its
fields may be partial applications, other dictionaries or data (default).
Only the latter can emit bindings in the caller's continuation. -/
private partial def staticBody (ctx : Context) (code : Code .pure) : Uses Actual := do
  match code with
  | .return x => ctx.actual x
  | .fun f k => staticBody (← liftLocal ctx f) k
  | .let d k =>
    let a ← arenaLet ctx d
    staticBody (← ctx.bindActual d.fvarId a) k
  | _ => throwError "dynamic choice of function or dictionary in {ctx.path.headD .anonymous}"

private partial def applyArena (ctx : Context) (t : Expr) (target : Target)
    (args : List Actual) : Uses Actual := do
  if t.isForall then return .fn target args
  if let .global n _ := target then
    if n == `LambekStd.withArenaMark || n == `LambekStd.withArenaCompact then
      let [_,_,x,.fn callback captured] := args | throwError "expected a static {n} callback"
      let ty ← shape t
      let compact := n == `LambekStd.withArenaCompact && (ty matches .arena _)
      if !compact && (Linear.Arena.exitPacks (← getThe World).adts [] [] ty).isNone then
        throwError "{n} result {t} contains an arena reference"
      let (id,xs) ← specializeArena ctx.path callback (captured ++ [x]) t
      return ← emitData t (if compact then .arenaCompact id xs else .arenaMark id xs)
    -- Lean's mapMUnsafe and mapFinIdxMUnsafe use a uniform Array NonScalar
    -- with a transformed prefix and an unread suffix. The next uget reads
    -- the input element type, even after a uset changes the prefix.
    if let .type elem :: .data _ src :: _ := args then
      if elem.isConstOf `NonScalar && src.isAppOf `Array && [`Array.uget,`Array.uset].contains n then
        let out := if n == `Array.uget then src.appArg! else src
        return ← emitData out (← intrinsicRhs n (← runtimeArgs args))
    if let some op := arenaIntrinsic? n then
      -- Inhabited contributes its default to checked array operations.
      let args := args.map fun | .dict `Inhabited [a] => a | a => a
      return ← emitData t (← intrinsicRhs op (← runtimeArgs args))
    if let some (.ctorInfo ci) := (← getEnv).find? n then
      return ← arenaCtor ci t args
    if n == `Decidable.decide then
      let some a := args.getLast? | throwError "invalid Decidable.decide"
      return a
  if dictionary (head t) then
    let d ← template target
    return ← staticBody (← enter d args ctx.path t .erased) d.code
  let (id,xs) ← specializeArena ctx.path target args t
  emitData t (.call id xs)

private partial def arenaLet (ctx : Context) (d : LetDecl .pure) : Uses Actual := do
  let t := arenaType (ctx.inst d.type)
  match d.value with
  | .lit (.str s) => emitData t (.lit (.string s))
  | .lit (.usize v) => emitData t (.lit (.uint64 v))
  | .lit l => emitData t (.lit (← literal l))
  | .erased =>
    unless (← shape t) == .erased do throwError "erased binding at runtime type {t}"
    return .erased
  | .const n us args => applyArena ctx t (.global n us) (← ctx.actuals args)
  | .fvar x args =>
    let a ← ctx.actual x
    if args.isEmpty then return a
    let .fn f captured := a | throwError "dynamic function application of {x.name}"
    applyArena ctx t f (captured ++ (← ctx.actuals args))
  | .proj n i x =>
    if let .dict cls fields ← ctx.actual x then
      unless cls == n do throwError "expected {n} dictionary, got {cls}"
      let some a := fields[i]? | throwError "invalid dictionary projection {n}.{i}"
      return a
    let v ← ctx.lookup x
    emitData t (← project v n i (← shape t))

private partial def specialize (path : List Name) (d : Decl .pure)
    (us : List Level) (ts : List Expr) : M Nat := do
  let n := d.name
  let key := (n,us,ts)
  if let some id := (← get).keys[key]? then return id
  if path.contains n then throwError "unsupported polymorphic recursion at {n}"
  try
    let d := { d with type := d.instantiateTypeLevelParams us,
                      params := d.instantiateParamsLevelParams us }
    let typeParams := d.params.toList.filter fun p => isTypeFormerType p.type
    unless typeParams.length == ts.length do throwError "unresolved type parameters"
    for t in ts do discard <| shape t
    let subst := (typeParams.map Param.fvarId).zip ts
    let raw := ((← getEnv).find? n).map ConstantInfo.type |>.getD d.type
    let ctx : Context := { subst, path := n::path, result := d.type, retTy := .erased }
    let result ← signatureResult d ctx raw
    let retTy ← if tableType result then pure (.handle .roBytes) else shape result
    let (ctx,params) ← bindParams { ctx with result, retTy } d.params raw
    -- Publish the signature before traversing the body to close recursive calls.
    let id := (← get).funcs.size
    let f : FoFunc := ⟨id,n,s!"{n.toString.replace "." "_"}_{id}",params,retTy,
                      .unreachable,d.recursive⟩
    modify fun w => { w with keys := w.keys.insert key id, funcs := w.funcs.push f }
    let body ← if tableType result then do
        let v ← fresh
        pure (FoExpr.letVal v retTy (← staticTable d) (.ret v))
      else if let some op := intrinsic? n then do
        let v ← fresh
        pure (FoExpr.letVal v retTy (← intrinsicRhs op params) (.ret v))
      else do
        let .code code := d.value | throwError "unsupported opaque or external function"
        lower ctx (code.instantiateValueLevelParams d.levelParams us)
    modify fun w => { w with funcs := w.funcs.set! id { f with body } }
    return id
  catch ex => throwError "{n}: {ex.toMessageData}"

private partial def rhs (ctx : Context) (t : Expr) (ty : FoTy) (value : LetValue .pure) :
    Uses FoRhs := do
  match value with
  | .lit l => return .lit (← literal l)
  | .erased =>
    unless ty == .erased do throwError "erased binding at runtime type {t}"
    return .erased
  | .fvar x args =>
    unless args.isEmpty do throwError "higher-order application of {x.name}"
    return ← alias (← ctx.operand x) ty
  | .proj n i x => return ← project (← ctx.operand x) n i ty
  | .const n us args =>
    if tableType t then
      unless args.isEmpty do throwError "non-static {t} from {n}"
      return ← staticTable (← getBaseDecl n)
    if (scalar? n.getPrefix).isSome && ["ofNat","ofNatLT"].contains n.getString! then
      let [x] := variables args | throwError "{n} requires a constant Nat"
      let some v := ctx.literals[x]? | throwError "{n} requires a constant Nat"
      return .lit (← ofNat n.getPrefix v)
    if n == `LambekStd.Simd128.alignr then
      let [a,b,x] := variables args | throwError "{n}: expected two vectors and an immediate"
      let some imm := ctx.literals[x]? | throwError "{n}: expected a literal Nat"
      unless 0 < imm && imm < 16 do throwError "{n}: expected an offset in 1..15"
      return .alignr imm (← ctx.operand a).id (← ctx.operand b).id
    if [`LambekStd.Par.forkJoin2,`LambekStd.Par.forkJoin2Work,
        `LambekStd.LinU64Vec.withMutSlice,`LambekStd.Par.forkJoin2Mut].contains n then
      let some (Arg.fvar ref) := args[0]? | throwError "{n}: expected a static worker"
      let some (fn,levels) := ctx.workers[ref]? | throwError "{n}: expected a static worker"
      let id ← specialize ctx.path (← getBaseDecl fn) levels []
      let worker := (← getThe World).funcs[id]!
      let u := FoTy.scalar .u64
      if n == `LambekStd.LinU64Vec.withMutSlice then
        let [v,a] ← checked n (← arguments ctx (args.extract 1 args.size))
            [.handle .linU64Vec,u] | throwError "{n}: invalid arguments"
        return .withMutSlice id v a
      if n == `LambekStd.Par.forkJoin2Mut then
        let [s,m,a,b] ← checked n (← arguments ctx (args.extract 1 args.size))
            [.handle .mutU64Slice,u,u,u] | throwError "{n}: invalid arguments"
        return .forkJoin2Mut id s m a b
      if n == `LambekStd.Par.forkJoin2Work then
        let r := FoTy.handle .roBytes
        let c := FoTy.handle .sharedCounter
        let [a,b,d,k,l,h,l',h'] ← checked n (← arguments ctx (args.extract 1 args.size))
            [r,r,r,c,u,u,u,u] | throwError "{n}: invalid arguments"
        return .forkJoin2Work id a b d k l h l' h'
      unless worker.params.map Prod.snd == [.handle .roBytes,u,u] && worker.retTy == u do
        throwError "forkJoin2: invalid worker signature for {fn}"
      let [r,l,h,l',h'] ← checked n (← arguments ctx (args.extract 1 args.size))
          [.handle .roBytes,u,u,u,u] | throwError "forkJoin2: invalid ranges"
      return .forkJoin2 id r l h l' h'
    if let some op := intrinsic? n then
      return ← intrinsicRhs op (← arguments ctx args)
    if let some (.ctorInfo ci) := (← getEnv).find? n then
      return ← construct ctx ci args t ty
    if n == `Decidable.decide then
      let [x] := variables args | throwError "invalid Decidable.decide"
      return ← alias (← ctx.operand x) ty
    let d ← getBaseDecl n
    unless args.size == d.params.size do throwError "higher-order or partial call to {n}"
    let ts := (d.params.toList.zip args.toList).filterMap fun (p,a) =>
      if isTypeFormerType p.type then some (ctx.inst a.toExpr) else none
    let id ← specialize ctx.path d us ts
    let callee := (← getThe World).funcs[id]!
    unless callee.retTy == ty do throwError "result type mismatch calling {n}"
    return .call id (← checked n (← arguments ctx args) (callee.params.map Prod.snd))

private partial def lower (ctx : Context) (code : Code .pure) : M FoExpr := do
  match code with
  | .return x => withUses (do
    if ctx.pending.isEmpty then return ← ctx.operand x
    let .fn f captured ← ctx.actual x | throwError "expected a statically known function result"
    match ← applyArena ctx ctx.result f (captured ++ ctx.pending) with
    | .data id t => return Local.mk id (← shape t) t
    | .erased => return Local.mk (← fresh) .erased erasedExpr
    | _ => throwError "residual higher-order return") fun v => do
    unless Linear.returnMatches (← get).adts v.ty ctx.retTy do
      throwError "expected {ctx.result}, got {v.source}"
    if v.ty == .erased then
      let id ← fresh
      return .letVal id .erased .erased (.ret id)
    return .ret v.id
  | .unreach _ => return .unreachable
  | .fun f k =>
    unless (← get).arena do throwError "non-inlined closure {f.binderName}"
    lower (← liftLocal ctx f) k
  | .jp j k =>
    let id ← fresh
    let (scope,ps) ← bindParams ctx j.params
    let jumps := ctx.jumps.insert j.fvarId (id,ps.map Prod.snd)
    return .letJp id ps (← lower scope j.value) (← lower { ctx with jumps } k)
  | .jmp j args =>
    let some (id,tys) := ctx.jumps[j]? | throwError "unknown join point {j.name}"
    withUses (arguments ctx args) fun xs => do
      return .jmp id (← checked j.name xs tys)
  | .let d k =>
    if (← get).arena then
      return ← withUses (arenaLet ctx d) fun a => do lower (← ctx.bindActual d.fvarId a) k
    if let .lit (.nat v) := d.value then
      return ← lower { ctx with literals := ctx.literals.insert d.fvarId v } k
    let t ← letType ctx d
    if t.isForall then
      let .const fn levels #[] := d.value
        | throwError "higher-order closure {d.binderName}, forkJoin2 requires a static worker"
      return ← lower { ctx with workers := ctx.workers.insert d.fvarId (fn,levels) } k
    let ty ← if tableType t then do
        unless d.value matches .const _ _ #[] do throwError "non-static runtime {t}"
        pure (FoTy.handle .roBytes)
      else shape t
    withUses (rhs ctx t ty d.value) fun op => do
      let id ← fresh
      let body ← lower (ctx.bind d.fvarId ⟨id,ty,t⟩) k
      return .letVal id ty op body
  | .cases cs => withUses (ctx.operand cs.discr) fun v => do
    if (← getThe World).arena &&
        [`Decidable,`Array,`ByteArray,`Char,`String].contains cs.typeName then
      for alt in cs.alts do
        if let .alt name ps body := alt then
          let (scope,[(id,ty)]) ← bindParams ctx ps | throwError "invalid pattern {name}"
          return .letVal id ty (← project v cs.typeName 0 ty) (← lower scope body)
        if let .default body := alt then return ← lower ctx body
      return .unreachable
    if let some payload := payload? v.source then
      let name := if cs.typeName == `ST.Out then `ST.Out.mk else `EStateM.Result.ok
      for alt in cs.alts do
        if let .alt ctor ps body := alt then
          if ctor != name then continue
          let [x,w] := ps.toList | throwError "invalid payload pattern {ctor}"
          let scope := ctx.bind x.fvarId { v with source := payload }
          let world := if cs.typeName == `ST.Out then erasedExpr else mkConst `IO.RealWorld
          return ← lower (scope.bind w.fvarId ⟨← fresh,.erased,world⟩) body
      for alt in cs.alts do
        if let .default body := alt then return ← lower ctx body
      return .unreachable
    let mut alts := []
    let mut fallback := none
    for alt in cs.alts do
      match alt with
      | .default body =>
        let mut scope := ctx
        if let some id := (match v.ty with | .adt i | .arena (.adt i) => some i | _ => none) then
          let covered := cs.alts.toList.filterMap fun | .alt n .. => some n | _ => none
          let rest := (← adt id).ctors.zipIdx.filter fun (c,_) => !covered.contains c.name
          if let [(c,k)] := rest then
            if c.fields.isEmpty then scope ← ctx.arm cs.discr id k []
        fallback := some (← lower scope body)
      | .alt name ps body =>
        let .ctorInfo ci ← getConstInfo name | throwError "unknown case {name}"
        let (initial,params) ← bindParams ctx ps
        let mut scope := initial
        match v.ty with
        | .adt id | .arena (.adt id) =>
          let some ctor := (← adt id).ctors[ci.cidx]? | throwError "invalid case {name}"
          unless ctor.name == name && ctor.retained == params.map Prod.snd do
            throwError "field mismatch in case {name}"
          scope ← scope.arm cs.discr id ci.cidx params
        | .arena .nat =>
          let fields := if ci.cidx == 0 then [] else [FoTy.arena .nat]
          unless ci.induct == `Nat && params.map Prod.snd == fields do
            throwError "invalid Nat case {name}"
        | .arena .int =>
          unless ci.induct == `Int && params.map Prod.snd == [.arena .nat] do
            throwError "invalid Int case {name}"
        | .scalar .bool =>
          unless ci.induct == `Bool do throwError "invalid Boolean case {name}"
        | .erased =>
          unless params.isEmpty do throwError "unexpected runtime fields in {name}"
          return ← lower scope body
        | _ => throwError "unsupported cases on {v.source}"
        alts := FoAlt.alt ci.cidx params (← lower scope body) :: alts
    if v.ty == .erased then return fallback.getD .unreachable
    return .cases v.id v.ty alts.reverse fallback
end

private def arenaRoot (d : Decl .pure) : M Nat := do
  let ctx : Context := { subst := [], path := [], result := d.type, retTy := .erased }
  let (ctx,params) ← bindParams ctx d.params
  let t ← signatureResult d ctx d.type
  if let some op := arenaIntrinsic? d.name then
    let ty ← shape t
    let v ← fresh
    let body := FoExpr.letVal v ty (← intrinsicRhs op params) (.ret v)
    let f : FoFunc := ⟨0,d.name,s!"{d.name.toString.replace "." "_"}_0",params,ty,body,false⟩
    modify fun w => { w with funcs := w.funcs.push f }
    return 0
  let args ← d.params.toList.mapM fun p => ctx.actual p.fvarId
  return (← specializeArena [] (.global d.name (d.levelParams.map mkLevelParam)) args t).1

def run (root : Name) (arena : Bool := false) (ww : LambekSpec.WordWidth := .w64) : CoreM FoProg := do
  let d ← getBaseDecl root
  if arena then
    let (entry,w) ← (arenaRoot d).run { arena := true, ww }
    return ⟨entry,w.adts,w.funcs⟩
  let (entry,w) ← (specialize [] d (d.levelParams.map mkLevelParam) []).run { ww }
  return ⟨entry,w.adts,w.funcs⟩

end Mono

def monomorphize (root : Name) (arena : Bool := false) (ww : LambekSpec.WordWidth := .w64) :
    CoreM (Except String FoProg) := do
  try return .ok (← Mono.run root arena ww)
  catch ex =>
    let msg ← ex.toMessageData.toString
    return .error (if msg.startsWith root.toString then msg else s!"{root}: {msg}")

end LambekExtract
