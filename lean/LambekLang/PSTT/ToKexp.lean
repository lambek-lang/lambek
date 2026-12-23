import LambekLang.PSTT.ToKexpProof

namespace LambekLang.PSTT.ToKexp
open Lean LambekKexp LambekKernel.Kexp

private def flags : PolicyFloor → UInt32
  | .none => policyNoAxioms
  | .propext => policyStrictPropext
  | .constructive => policyConstructive
  | .std => policyStdAxioms

def root (g : CheckedModule) (h : Ast.GhostHeader) : Res Context := do
  let mut ctx : Context := { globals := g }
  for (x, b) in h.typeParams do
    if ctx.tvars.contains x || !(b.isNone || b == some "Type" || b == some "Inhabited") then
      throw "invalid type parameter"
    ctx := { ctx with tvars := x :: ctx.tvars }
    if b == some "Inhabited" then ctx := { ctx with inhabited := ctx.inhabited ++ [x] }
  return ctx

def parameters (h : Ast.GhostHeader) : List (E × E) :=
  h.typeParams.flatMap fun (x, b) =>
    let param := (tv x, mkSort Level.one)
    if b == some "Inhabited" then [param, (inst x, mkApp (one `Nonempty) (tv x))] else [param]

private def bindType (args : List (E × E)) (t : E) :=
  args.foldr (fun (x, u) v => mkForall .anonymous .default u (v.abstract #[x])) t

private def types (xs : List E) := xs.map fun x => (x, mkSort Level.one)

def usedCarriers (es : List E) := carriers.filter fun x => es.any (·.containsFVar x.fvarId!)

private def issue (e : Env) (h : Ast.GhostHeader) (args : List (E × E)) (t v : E)
    (thm : Bool) : Emit Env := do
  let xs := usedCarriers (t :: v :: args.map Prod.snd)
  let bs := types xs ++ parameters h ++ args
  declare (declName e h.name) (bindType bs t) (bs.foldr (fun (x, u) b => lam x u b) v) thm
  return { e with extra := (h.name, xs) :: e.extra }

private def enumDecl (e : Env) (d : EnumSig) : Emit Env := do
  let g := e.ctx.globals
  let mut fields := #[]
  for (n, ts) in d.ctors do
    if fields.any (fun (k, _) => k == n) then throw "duplicate constructor"
    for t in ts do
      checkTy e.ctx t
      unless t.sortOf == .type do throw "invalid enum field"
    fields := fields.push (n, ts.map (ty e))
  let xs := usedCarriers (fields.toList.flatMap Prod.snd)
  let args := types xs
  let name := declName e d.name
  let result := mkAppN (c name) xs.toArray
  let mut ctors := #[]
  for (n, ts) in fields do
    -- Lean quantifies inductive parameters implicitly on constructors.
    let t := args.foldr (fun (x,u) v => mkForall .anonymous .implicit u (v.abstract #[x]))
      (ts.foldr arr result)
    ctors := ctors.push (← nameId (ctorName e d.name n), ← encode t)
  let info : InductType := ⟨← nameId name, ← encode (bindType args (mkSort Level.one)), ctors,
    InductFlags.hasLargeElim⟩
  modify (·.addInduct info #[] xs.length.toUInt32)
  return ⟨{ globals := { g with enums := g.enums ++ [d] } }, (d.name, xs) :: e.extra, none⟩

private def quotDecl (e : Env) (q : QuotDecl) : Emit Env := do
  let g := e.ctx.globals
  let ctx ← root g q.header
  let sub := q.header.typeParams.map fun (x, _) => (x, Ty.tvar x)
  let inner := { e with ctx }
  let u := ty inner q.base
  let relE ← quotRelExpr inner q sub
  let xs := usedCarriers [u, relE]
  let bs := types xs ++ parameters q.header
  let qName := declName e q.header.name
  declare qName (bindType bs (mkSort Level.one))
    (bs.foldr (fun (x, dom) b => lam x dom b) (mkApp2 (one `Quot) u relE)) false
  let qTy := mkAppN (c qName) (bs.map Prod.fst).toArray
  declare (qName.str "mk") (bindType bs (arr u qTy))
    (bs.foldr (fun (x, dom) b => lam x dom b) (mkApp2 (one `Quot.mk) u relE)) false
  return ⟨{ globals := { g with quots := g.quots ++ [q] } }, (q.header.name, xs) :: e.extra, none⟩

/-- The standalone linker and Lean VC printer share these exact declarations.
    A witness gives elimination into Nonempty, never a choice of representative. -/
structure SubobjDefs where
  xs : List E
  body : E
  mkType : E
  mkBody : E
  nonempty : Option (E × E)

def subobjDefs (e : Env) (d : SubobjDecl) : Res SubobjDefs := do
  let ctx ← root e.ctx.globals d.header
  Check.subobject ctx d
  let inner := { e with ctx }
  let u := ty inner d.base
  let p ← term inner d.pred
  let pred := mkLambda .anonymous .default u p
  let xs := usedCarriers [u,pred]
  let args := (xs ++ (parameters d.header).map Prod.fst).toArray
  let name := declName e d.header.name
  let t := mkAppN (c name) args
  let mkType := mkForall .anonymous .default u (arr p t)
  let mut nonempty := none
  if let some n := d.witness then
    let ts := d.header.typeParams.map fun (x, _) => Ty.tvar x
    let h ← proofRefExpr inner n ts
    let goal := mkApp (one `Nonempty) t
    let pair := mkApp2 (mkAppN (c (name.str "mk")) args) (mkBVar 1) (mkBVar 0)
    let k := mkLambda .anonymous .default u (mkLambda .anonymous .default p
      (mkApp2 (one `Nonempty.intro) t pair))
    nonempty := some (goal, mkApp5 (one `Exists.elim) u pred goal h k)
  return ⟨xs, mkApp2 (one `Subtype) u pred, mkType, mkApp2 (one `Subtype.mk) u pred, nonempty⟩

private def subobjDecl (e : Env) (d : SubobjDecl) : Emit Env := do
  let defs ← subobjDefs e d
  let name := declName e d.header.name
  let bs := types defs.xs ++ parameters d.header
  let bind := fun body => bs.foldr (fun (x,u) b => lam x u b) body
  declare name (bindType bs (mkSort Level.one)) (bind defs.body) false
  declare (name.str "mk") (bindType bs defs.mkType) (bind defs.mkBody) false
  if let some (t,v) := defs.nonempty then
    declare (name.str "nonempty") (bindType bs t) (bind v) true
  let g := e.ctx.globals
  return ⟨{ globals := { g with subobjs := g.subobjs ++ [d] } }, (d.header.name,defs.xs) :: e.extra, none⟩

def specExpr (e : Env) (d : CheckedSpec) : Res E := do
  let g := e.ctx.globals
  match d.kind, d.result with
  | .func, .val _ | .prop, .val .prop | .largeProp, .large => pure ()
  | _, _ => throw "spec result does not match declaration kind"
  let mut ctx ← root g d.header
  for (x, t) in d.params do ctx ← ctx.bindVar x t
  if let .val t := d.result then checkTy ctx t
  let checkGlobals := if d.recParam.isSome then { g with specs := g.specs ++ [d] } else g
  Check.checkTerm { ctx with globals := checkGlobals } [] d.body
  d.body.require d.result
  match d.recParam with
    | none => term { e with ctx } d.body
    | some idx => compileRecSpec { e with ctx := { ctx with globals := checkGlobals } } d idx

private def specDecl (e : Env) (d : CheckedSpec) : Emit Env := do
  let g := e.ctx.globals
  let args := d.params.map fun (x, t) => (localVar x, ty e t)
  let body ← specExpr e d
  let next ← issue e d.header args (ty e (asTy d.result)) body false
  return { next with ctx := { globals := { g with specs := g.specs ++ [d] } } }

private def proofDecl (e : Env) (d : CheckedProof) (importedSyms : List String) :
    Emit (Env × PolicyFloor) := do
  let g := e.ctx.globals
  let ctx ← root g d.header
  Check.formula ctx d.statement
  let inner := { e with ctx }
  if let some (_, sym) := d.external then
    unless importedSyms.contains sym do throw s!"unclosed proof {d.header.name} (missing imported {sym})"
    let extName := sym.toName
    let typeArgsArr := (parameters d.header).map Prod.fst |>.toArray
    let statement ← term inner d.statement
    let xs := usedCarriers [statement]
    let body := mkAppN (c extName) (xs.toArray ++ typeArgsArr)
    let next ← issue e d.header [] statement body true
    let globals := { g with proofs := g.proofs ++ [{ d with pending := false }] }
    return ({ next with ctx := { globals } }, .std)
  if d.pending then throw s!"unclosed proof {d.header.name}"
  Check.expect ctx d.term d.statement
  let floor ← Check.checkClosed ctx d.term
  let next ← issue e d.header [] (← term inner d.statement) (← proof 512 inner d.term) true
  let globals := { g with proofs := g.proofs ++ [{ d with floor }] }
  return ({ next with ctx := { globals } }, floor)

/-- Replay against the emitted prefix in source dependency order. Never trust
    a cached policy or let a forward reference or open obligation become a declaration. -/
private def build (m : CheckedModule) (importedSyms : List String := []) : Emit PolicyFloor := do
  unless m.wordBits == 32 || m.wordBits == 64 do throw "invalid word width"
  let names := m.enums.map (·.name) ++ m.aliases.map (·.header.name) ++
    m.subobjs.map (·.header.name) ++ m.quots.map (·.header.name) ++ m.specs.map (·.header.name) ++ m.proofs.map (·.header.name)
  if names.eraseDups.length != names.length then throw "duplicate declaration"
  let mut e : Env := ⟨{ globals := { pkg := m.pkg, wordBits := m.wordBits } }, [], none⟩
  let mut policy := PolicyFloor.none
  let baseOrder :=
    m.enums.map (fun d => DeclRef.enum d.name) ++
    m.aliases.map (fun d => DeclRef.alias d.header.name) ++
    m.subobjs.map (fun d => DeclRef.subobj d.header.name) ++
    m.quots.map (fun d => DeclRef.quot d.header.name) ++
    m.specs.map (fun d => DeclRef.spec d.header.name) ++
    m.proofs.map (fun d => DeclRef.proof d.header.name)
  let order := m.order ++ baseOrder.filter (!m.order.contains ·)
  for refItem in order do
    match refItem with
    | .enum n =>
      let some d := m.enums.find? (·.name == n) | throw s!"missing enum {n}"
      e ← enumDecl e d
    | .alias n =>
      let some d := m.aliases.find? (·.header.name == n) | throw s!"missing alias {n}"
      checkTy (← root e.ctx.globals d.header) d.body
    | .subobj n =>
      let some d := m.subobjs.find? (·.header.name == n) | throw s!"missing subobject {n}"
      e ← subobjDecl e d
      policy := policy.join (termFloor e.ctx d.pred)
    | .quot n =>
      let some q := m.quots.find? (·.header.name == n) | throw s!"missing quotient {n}"
      e ← quotDecl e q
    | .spec n =>
      let some d := m.specs.find? (·.header.name == n) | throw s!"missing spec {n}"
      e ← specDecl e d
      policy := policy.join d.floor
    | .proof n =>
      let some d := m.proofs.find? (·.header.name == n) | throw s!"missing proof {n}"
      let (next, floor) ← proofDecl e d importedSyms
      policy := policy.join floor
      e := next
  return policy

/-- Name interning assigns new names monotonically. Include auxiliary Init
    closures only for modules whose terms reference them. -/
private def uses (b : KexpBuilder) (names : List Name) :=
  names.any fun n => (b.addLeanName n).2.toNat < b.names.size

private def emitDeltaCore (m : CheckedModule) (importedSyms : List String := []) :
    Except String (ByteArray × PolicyFloor) := do
  let (floor, b) ← build m importedSyms .init
  let policy := flags floor
  let mut bytes := b.finish policy
  if !m.subobjs.isEmpty then bytes ← mergeKexp subobjSlice bytes policy
  if uses b [``Support.mapNonempty, ``Support.prodNonempty] then bytes ← mergeKexp nonemptySlice bytes policy
  if uses b [`instDecidableEqList, `Option.instDecidableEq, `instDecidableEqProd,
      `instDecidableEqPUnit, `instDecidableIff] then
    bytes ← mergeKexp decisionSlice bytes policy
  if uses b [`Int.decEq, `Int.toNat, `Int.emod, `Int.tmod, `Int.shiftLeft, `Int.shiftRight] then
    bytes ← mergeKexp intSlice bytes policy
  if uses b [``Support.leTrans, ``Support.ltTrans, ``Support.ltLe, ``Support.leLt] then
    bytes ← mergeKexp orderSlice bytes policy
  if uses b [``Support.natLtAddOne, ``Support.natSubOneLt, ``Support.natLeSubOneOfLt,
      ``Support.natSubLtSubLeft, ``Support.natSubLtSubRight, ``Support.natSubLeSubLeft,
      ``Support.natSubLeSubRight, ``Support.u64AddToNatEq, ``Support.u64SubToNatEq,
      ``Support.u32AddToNatEq, ``Support.u32SubToNatEq, ``Support.u64NeZeroPos,
      ``Support.u32NeZeroPos] then
    bytes ← mergeKexp wordArithSlice bytes policy
  if uses b [`List.Perm, `List.Perm.refl, `List.Perm.symm, `List.Perm.trans,
      `List.Perm.append, ``Quot.commute, ``Quot.length, ``Quot.nonempty] then
    bytes ← mergeKexp Quot.permSlice bytes policy
  let needQuot := !m.quots.isEmpty || uses b [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound, ``Quot.effective]
  let needEff := uses b [``Quot.effective]
  let needFunExt := uses b [``Support.funExt]
  match floor with
  | .none =>
    if needQuot then bytes ← mergeKexp Quot.primitiveSlice bytes policy
  | .propext =>
    if needEff then bytes ← mergeKexp Quot.exactSlice bytes policy
    else if needQuot then
      bytes ← mergeKexp Quot.primitiveSlice bytes policy
      bytes ← mergeKexp propExtSlice bytes policy
    else bytes ← mergeKexp propExtSlice bytes policy
  | .constructive =>
    if needEff then bytes ← mergeKexp Quot.constructiveFullSlice bytes policy
    if needFunExt then bytes ← mergeKexp funExtSlice bytes policy
    if !needEff && !needFunExt then bytes ← mergeKexp Quot.soundSlice bytes policy
  | .std =>
    if importedSyms.isEmpty then throw "external proof in closed module"
    if needEff then bytes ← mergeKexp Quot.constructiveFullSlice bytes policy
    if needFunExt then bytes ← mergeKexp funExtSlice bytes policy
    if !needEff && !needFunExt && needQuot then bytes ← mergeKexp Quot.soundSlice bytes policy
  return (bytes, floor)

def emitDelta (m : CheckedModule) : Except String (ByteArray × PolicyFloor) :=
  emitDeltaCore m []

def emitStandalone (baseKexp : ByteArray) (m : CheckedModule) :
    Except String (ByteArray × PolicyFloor) := do
  let (delta, floor) ← emitDelta m
  return (← mergeKexp baseKexp delta (flags floor), floor)

private def readName (src : LambekStd.RoBytes) (sec : LambekKernel.KexpParse.Sections) :
    Nat → UInt32 → String
  | 0, _ => ""
  | f + 1, id =>
    if id == 0 || id.toNat >= sec.nn.toNat then "" else
    let pos := sec.names + nameRecSize.toUInt64 * id.toUInt64
    let tag := src.readU32LE pos
    let parent := src.readU32LE (pos + 4)
    let first := src.readU32LE (pos + 8)
    let second := src.readU32LE (pos + 12)
    let p := readName src sec f parent
    let part :=
      if tag == NameTag.str then
        let bs := (src.slice (headerSize.toUInt64 + first.toUInt64) second.toUInt64).toByteArray
        String.fromUTF8! bs
      else if tag == NameTag.num then
        toString (first.toNat ||| (second.toNat <<< 32))
      else ""
    if p.isEmpty then part else p ++ "." ++ part

/-- Use the same anonymous binder encoding as MfInitRoots and encode.
    Definition heights are elaborator hints, not part of the type or value.
    Canonicalize them only for this module's generated regular definitions.
    The merger interns the resulting DAG, including all universe arguments,
    de Bruijn indices, binder flags and inductive signatures. addDecl skips
    only identical records. register rejects every other name collision. -/
private def canonicalImport (m : CheckedModule) (data : ByteArray) :
    Except String (ByteArray × List String) := do
  let src := LambekStd.RoBytes.ofByteArray data
  let some sec := LambekKernel.KexpParse.sections src (verifyDigest := true)
    | throw "invalid imported KEXP header or digest"
  unless (LambekKernel.KexpParse.parseKexpTrusted src).isSome do
    throw "invalid imported KEXP tables"
  let defs := m.specs.map (·.header.name) ++
    (m.subobjs.flatMap fun d => [d.header.name, d.header.name ++ ".mk"]) ++ m.quots.flatMap fun q =>
    [q.header.name, q.header.name ++ ".mk"]
  let names := defs.map fun n => s!"PSTT.{m.pkg}.{n}"
  let mut out := #[]
  let mut bytes := data
  for i in [:sec.ne.toNat] do
    let pos := sec.exprs + exprRecSize.toUInt64 * i.toUInt64
    let tag := src.readU32LE pos
    if tag == ExprTag.lam || tag == ExprTag.forallE || tag == ExprTag.letE then
      for j in [4:8] do bytes := bytes.set! (pos.toNat + j) 0
  for i in [:sec.nd.toNat] do
    let pos := sec.decls + declRecSize.toUInt64 * i.toUInt64
    let n := readName src sec 64 (src.readU32LE (pos + 4))
    out := out.push n
    if names.contains n && src.readU32LE pos == DeclKind.defn &&
        src.readU32LE (pos + 24) == (hintRegular ||| (safetySafe <<< safetyShift)) then
      for v in LambekStd.putLeU32 1, j in [28:32] do bytes := bytes.set! (pos.toNat + j) v
  let digest := LambekStd.putLeU64 (fnv1a64 bytes headerSize)
  for v in digest, i in [Header.sliceHash:Header.parentHash] do bytes := bytes.set! i v
  return (bytes, out.toList)

/-- Close external proofs by linking one or more externally compiled `.kexp` files
    into the standalone bundle. LambekKernel re-verifies all imported proofs and types. -/
def emitStandaloneWithImports (baseKexp : ByteArray) (imports : List ByteArray) (m : CheckedModule) :
    Except String (ByteArray × PolicyFloor) := do
  if imports.isEmpty then return ← emitStandalone baseKexp m
  let linked ← imports.mapM (canonicalImport m)
  let syms := linked.flatMap Prod.snd
  let (delta, floor) ← emitDeltaCore m syms
  let pol := flags floor
  let mut acc := baseKexp
  for (imp, _) in linked do
    acc ← mergeKexp acc imp pol
  acc ← mergeKexp acc delta pol
  return (acc, floor)

end LambekLang.PSTT.ToKexp
