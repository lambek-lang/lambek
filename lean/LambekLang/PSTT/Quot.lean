import LambekLang.PSTT.QuotProof

/-!
Standalone quotient fragment. Both input paths use the same ordered checker.
Use `equiv(reflName,symmName,transName)` for earlier proofs, or the prelude
bundles `perm_is_equiv` and `eq_is_equiv`. A unary lift takes a function, a
Respects theorem and a quotient argument. The binary form takes two arguments
and a theorem quantified over x, x', y, y', R x x', R y y', in that order.
-/
namespace LambekLang.PSTT.Quot
open Lean ToKexp LambekKexp LambekKernel.Kexp
open Ast (GhostHeader GhostTy GhostExpr)

private def reserved (s : Scope) (n : String) : Bool :=
  (Ty.base n).isSome || (s.find n).isSome ||
  ["Seq","List","Opt","Perm","Eq","append","len","true","false","quot_lift",
   "quot_ind","quot_exact","quot_sound","perm_append_comm","perm_append",
   "length_respects","nonempty_respects","perm_is_equiv","eq_is_equiv"].contains n

private def context (s : Scope) (h : GhostHeader) (args : Ast.GhostParams) : Res Scope := do
  discard <| ident h.name
  if reserved s h.name then throw s!"duplicate or reserved name {h.name}"
  let mut ctx := s
  for (x,k) in h.typeParams do
    discard <| ident x
    unless (k.isNone || k == some "Set") && !reserved s x && x != h.name &&
        !ctx.tvars.contains x do throw "expected fresh Set parameter"
    ctx := {ctx with tvars := ctx.tvars ++ [x]}
  for (x,a) in args do ctx ← ctx.bind x (← ctx.resolve a)
  return ctx

private def relation (s : Scope) (base : Ty) (r : GhostTy) : Res E := do
  let .named n args := r | throw "expected a closed binary predicate"
  let ts ← args.mapM s.resolve
  unless ts.all (·.sortOf == .set) do throw "relation arguments must be Sets"
  if n == "Perm" then
    let .seq t := base | throw "Perm requires Seq"
    unless ts.isEmpty || ts == [t] do throw "wrong Perm parameter"
    return mkApp (zero `List.Perm) (s.typeOf t)
  if n == "Eq" then
    unless ts.isEmpty || ts == [base] do throw "wrong Eq parameter"
    return mkApp (one `Eq) (s.typeOf base)
  let some d := s.specs.find? (·.header.name == n) | throw "unknown relation"
  let [(_,a),(_,b)] := d.params | throw "relation arity"
  unless d.result == .val .prop do throw "relation must return Prop_s"
  let sub ← matchType (← matchType [] a base) b base
  let us ← orderedArgs d.header sub
  unless ts.isEmpty || ts == us do throw "relation parameter mismatch"
  return mkAppN (c (s.sym n)) (us.map s.typeOf).toArray

private def equivalence (s : Scope) (base : Ty) (r : E) (w : Option GhostExpr) :
    Res (List E) := do
  let t := s.typeOf base
  match w with
  | some (.var "perm_is_equiv") =>
    let .seq a := base | throw "expected Seq carrier"
    let u := s.typeOf a
    expect s r (mkApp (zero `List.Perm) u)
    return [mkApp (zero `List.Perm.refl) u,mkApp (zero `List.Perm.symm) u,
      mkApp (zero `List.Perm.trans) u]
  | some (.var "eq_is_equiv") =>
    expect s r (mkApp (one `Eq) t)
    return [mkApp (one `Eq.refl) t,mkApp (one `Eq.symm) t,mkApp (one `Eq.trans) t]
  | some (.app (.var "equiv") [.var i,.var j,.var k]) =>
    let a := localVar "a"
    let b := localVar "b"
    let d := localVar "d"
    let ab := mkApp2 r a b
    let refl ← s.witness i (pi [(a,t)] (mkApp2 r a a))
    let symm ← s.witness j (pi [(a,t),(b,t)] (arr ab (mkApp2 r b a)))
    let trans ← s.witness k (pi [(a,t),(b,t),(d,t)]
      (arr ab (arr (mkApp2 r b d) (mkApp2 r a d))))
    return [refl,symm,trans]
  | _ => throw "expected reflexivity, symmetry and transitivity proofs"

private def quotientDecl (s : Scope) (h : GhostHeader) (a r : GhostTy)
    (w : Option GhostExpr) : Res Scope := do
  let ctx ← context s h []
  let base ← ctx.resolve a
  unless base.sortOf == .set do throw "quotient carrier must be a Set"
  let u := ctx.typeOf base
  let rel ← relation ctx base r
  let laws ← equivalence ctx base rel w
  let bs := ctx.types
  let q := mkAppN (c (s.sym h.name)) (bs.map Prod.fst).toArray
  let next ← s.add h.name bs (mkSort .one) (mkApp2 (one `Quot) u rel)
  let out ← next.add (h.name ++ ".mk") bs (arr u q) (mkApp2 (one `Quot.mk) u rel)
  let d : Family := ⟨h,base,lams bs rel,laws.map (lams bs)⟩
  return {out with families := d :: s.families}

private def definition (s : Scope) (ctx : Scope) (h : GhostHeader) (k : Kind)
    (body : GhostExpr) : Res Scope := do
  let v ← expr 128 ctx body (some k)
  let out ← s.add h.name (ctx.types ++ ctx.params) (ctx.typeOf (asTy k)) v.code
  return {out with specs := ⟨h,ctx.vars.reverse,k⟩ :: s.specs}

private def declaration (s : Scope) : Ast.SpecDecl → Res Scope
  | .quot h a r w => quotientDecl s h a r w
  | .func h ps t body => do
    let ctx ← context s h ps
    definition s ctx h (.val (← ctx.resolve t)) body
  | .prop h ps large body => do
    definition s (← context s h ps) h (.formula large) body
  | .proof h ps contract (.steps body) => do
    let mut ctx ← context s h ps
    let mut bs := ctx.types ++ ctx.params
    for (name,p) in contract.requires do
      let x := name.getD ("#req" ++ toString bs.length)
      if name.isSome then discard <| ident x
      if (ctx.facts.lookup x).isSome || (ctx.vars.lookup x).isSome then throw "duplicate assumption"
      let v ← expr 128 ctx p (some .large)
      ctx := {ctx with facts := (x,v.code) :: ctx.facts}
      bs := bs ++ [(localVar x,v.code)]
    let [p] := contract.ensures | throw "expected one quotient conclusion"
    let goal ← expr 128 ctx p (some .large)
    let proof ← steps 128 ctx goal body
    s.add h.name bs goal.code proof true
  | _ => throw "unsupported or open declaration in quotient module"

def ofAst (m : Ast.Module) : Res QuotModule := do
  unless m.funcs.isEmpty do throw "standalone quotient module expects ghost declarations"
  return ⟨m.pkg,m.specs⟩

def parseModule (src : String) : Res QuotModule := do ofAst (← LambekLang.parse src)

def checkModule (m : QuotModule) : Res Scope := do
  let mut s : Scope := {pkg := m.pkg}
  for d in m.decls do s ← declaration s d
  return s

def Scope.floor (s : Scope) := s.entries.foldl (fun p e => p.join e.floor) PolicyFloor.none

private def flags : PolicyFloor → UInt32
  | .none => policyNoAxioms
  | .propext => policyStrictPropext
  | .constructive => policyConstructive
  | .std => policyStdAxioms

private def encodeAll (s : Scope) : Emit Unit := do
  for d in s.entries.reverse do declare d.name d.type d.body d.theoremDecl

private def binarySlice : ByteArray :=
  psttSlice%[Quot, Quot.sound, LambekLang.PSTT.Support.funExt]

def emitDelta (m : QuotModule) : Res (ByteArray × PolicyFloor) := do
  let s ← checkModule m
  let floor := s.floor
  let policy := flags floor
  let (_,builder) ← encodeAll s .init
  let names := s.entries.flatMap fun d => d.body.getUsedConstants.toList
  let mut bytes := builder.finish policy
  if names.any ([``commute,`List.Perm.append,``length,``nonempty].contains ·) then
    bytes ← mergeKexp permSlice bytes policy
  if names.contains ``effective then bytes ← mergeKexp exactSlice bytes policy
  if names.contains ``Support.funExt then bytes ← mergeKexp binarySlice bytes policy
  else if names.contains `Quot.sound then bytes ← mergeKexp soundSlice bytes policy
  else if !s.families.isEmpty && !names.contains ``effective then
    bytes ← mergeKexp primitiveSlice bytes policy
  return (bytes,floor)

def emitStandalone (base : ByteArray) (m : QuotModule) : Res (ByteArray × PolicyFloor) := do
  let (bytes,floor) ← emitDelta m
  return (← mergeKexp base bytes (flags floor),floor)

def compile (base : ByteArray) (m : Ast.Module) : Res (ByteArray × PolicyFloor) := do
  emitStandalone base (← ofAst m)

end LambekLang.PSTT.Quot
