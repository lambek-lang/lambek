import LambekLang.PSTT.QuotSupport
import LambekLang.PSTT.ToKexpTerm
import LambekLang.PSTT.CheckExpr
import LambekLang.Parser

namespace LambekLang.PSTT.Quot
open Lean ToKexp

/-- Raw input, in visibility order. There is no escape hatch for CIC terms,
    prechecked signatures or caller-supplied policy annotations. -/
structure QuotModule where
  pkg : String
  decls : List Ast.SpecDecl

structure Entry where
  name : Name
  type : E
  body : E
  theoremDecl : Bool
  floor : PolicyFloor

structure Family where
  header : Ast.GhostHeader
  base : Ty
  relation : E
  laws : List E

structure Signature where
  header : Ast.GhostHeader
  params : Params
  result : Kind

structure Scope where
  pkg : String
  entries : List Entry := []
  families : List Family := []
  specs : List Signature := []
  tvars : List String := []
  vars : Params := []
  facts : List (String × E) := []

def Scope.sym (s : Scope) (n : String) : Name := (.str `PSTT s.pkg : Name) ++ n.toName

def Scope.find (s : Scope) (n : String) := s.entries.find? (·.name == s.sym n)

def Scope.bind (s : Scope) (x : String) (t : Ty) : Res Scope := do
  discard <| ident x
  if (s.vars.lookup x).isSome || (s.facts.lookup x).isSome || ["true","false"].contains x then
    throw s!"invalid binder {x}"
  return {s with vars := (x,t) :: s.vars}

def Scope.resolve (s : Scope) (a : Ast.GhostTy) : Res Ty := do
  let t ← (show Res Ty from match a with
    | .arrow x y => return .arrow (← s.resolve x) (← s.resolve y)
    | .prod x y => return .prod (← s.resolve x) (← s.resolve y)
    | .named n args => do
      let ts ← args.mapM s.resolve
      if ts.isEmpty then
        if s.tvars.contains n then return .tvar n
        if let some t := Ty.base n then
          if t == .poolMap || t == .worldPerm then throw "open memory carrier"
          return t
      if let [t] := ts then
        if n == "Seq" || n == "List" then return .seq t
        if n == "Opt" then return .opt t
      let some d := s.families.find? (·.header.name == n) | throw s!"unknown type {n}"
      unless ts.length == d.header.typeParams.length do throw "quotient arity"
      return .data n ts)
  unless t.sort?.isSome do throw "invalid Set argument or arrow"
  return t

def Scope.typeOf (s : Scope) : Ty → E
  | .data n ts => mkAppN (c (s.sym n)) (ts.map s.typeOf).toArray
  | .seq t => mkApp (zero `List) (s.typeOf t)
  | .opt t => mkApp (zero `Option) (s.typeOf t)
  | .arrow x y => arr (s.typeOf x) (s.typeOf y)
  | .prod x y => mkApp2 (c `Prod [.zero,.zero]) (s.typeOf x) (s.typeOf y)
  | t => ty ⟨{},[]⟩ t

abbrev Binders := List (E × E)
def pi (xs : Binders) (b : E) :=
  xs.foldr (fun (x,t) e => mkForall .anonymous .default t (e.abstract #[x])) b
def lams (xs : Binders) (b : E) := xs.foldr (fun (x,t) e => lam x t e) b
def Scope.types (s : Scope) : Binders := s.tvars.map fun n => (tv n,mkSort .one)
def Scope.params (s : Scope) : Binders := s.vars.reverse.map fun (x,t) => (localVar x,s.typeOf t)

def equality (t a b : E) := mkApp3 (one `Eq) t a b
def eqParts (p : E) : Res (E × E × E) := do
  let #[t,a,b] := p.getAppArgs | throw "expected equality"
  unless p.isAppOf `Eq do throw "expected equality"
  return (t,a,b)

/-- Policy is the join over actual CIC dependencies, including type and
    proof arguments. Quot is a primitive declaration, independent of sound. -/
def Scope.add (s : Scope) (n : String) (bs : Binders) (t v : E) (thm := false) : Res Scope := do
  let type := pi bs t
  let body := lams bs v
  if type.hasFVar || body.hasFVar || type.hasLooseBVars || body.hasLooseBVars then
    throw "unclosed quotient declaration"
  let mut floor := PolicyFloor.none
  for k in type.getUsedConstants ++ body.getUsedConstants do
    if k == `Quot.sound || k == ``Support.funExt then floor := .constructive
    if k == ``effective || k == `propext then floor := floor.join .propext
    if let some d := s.entries.find? (·.name == k) then floor := floor.join d.floor
  return {s with entries := ⟨s.sym n,type,body,thm,floor⟩ :: s.entries}

/-- Conversion only unfolds the already checked prefix. In particular a lift
    reduces on a constructor, never by assuming its argument has a section. -/
def whnf (s : Scope) (fuel : Nat) (e : E) : Res E := do
  match fuel with
  | 0 => throw "conversion depth exceeded"
  | f+1 =>
    let head := e.getAppFn
    if head.isLambda && e.isApp then return ← whnf s f e.headBeta
    if let .const n _ := head then
      if let some d := s.entries.find? (·.name == n) then
        if !d.theoremDecl then return ← whnf s f (mkAppN d.body e.getAppArgs)
      if n == `Quot.lift && e.getAppNumArgs >= 6 then
        let args := e.getAppArgs
        let q ← whnf s f args[5]!
        if q.isAppOfArity `Quot.mk 3 then
          return ← whnf s f (mkAppN (mkApp args[3]! q.appArg!) (args.extract 6 args.size))
    return e

private def compareTerms (s : Scope) (fuel budget : Nat) (lhs rhs : E) : Res Nat := do
  if budget == 0 then throw "conversion size exceeded"
  if lhs == rhs then return budget - 1
  match fuel with
  | 0 => throw "conversion depth exceeded"
  | f+1 =>
    let a ← whnf s 128 lhs
    let b ← whnf s 128 rhs
    if a == b then return budget - 1
    match a,b with
    | .app u x,.app v y | .lam _ u x _,.lam _ v y _ | .forallE _ u x _,.forallE _ v y _ =>
      compareTerms s f (← compareTerms s f (budget-1) u v) x y
    | _,_ => throw "quotient conversion failed"

def expect (s : Scope) (a b : E) : Res Unit := discard (compareTerms s 128 16384 a b)

structure Value where
  kind : Kind
  code : E

def Value.ty (v : Value) : Res Ty := do
  let .val t := v.kind | throw "large formula in value position"
  return t

def Value.check (v : Value) (hint : Option Kind) : Res Value := do
  if let some k := hint then
    unless k == v.kind || (k == .large && v.kind.isProp) do throw "quotient type or sort mismatch"
  return v

structure Instance where
  ty : Ty
  base : Ty
  carrier : E
  rel : E
  laws : List E

def Scope.family (s : Scope) (t : Ty) : Res Instance := do
  let .data n ts := t | throw "expected quotient"
  let some d := s.families.find? (·.header.name == n) | throw "unknown quotient"
  let sub := (d.header.typeParams.map Prod.fst).zip ts
  let base := d.base.inst sub
  let xs := (ts.map s.typeOf).toArray
  return ⟨t,base,s.typeOf base,(mkAppN d.relation xs).headBeta,
    d.laws.map fun h => (mkAppN h xs).headBeta⟩

def Instance.mkRep (q : Instance) (a : E) := mkApp3 (one `Quot.mk) q.carrier q.rel a

def matchType (sub : Params) (t u : Ty) : Res Params := do
  match t,u with
  | .data n ts,.data m us =>
    unless n == m && ts.length == us.length do throw "quotient mismatch"
    let mut r := sub
    for a in ts, b in us do r ← matchType r a b
    return r
  | .seq a,.seq b | .opt a,.opt b => matchType sub a b
  | .arrow a b,.arrow x y | .prod a b,.prod x y => matchType (← matchType sub a x) b y
  | _,_ => specialize sub t u

def resolved (sub : Params) : Ty → Option Ty
  | .data n ts => return .data n (← ts.mapM (resolved sub))
  | .seq a => return .seq (← resolved sub a)
  | .opt a => return .opt (← resolved sub a)
  | .arrow a b => return .arrow (← resolved sub a) (← resolved sub b)
  | .prod a b => return .prod (← resolved sub a) (← resolved sub b)
  | t => fixedType sub t

/-- Specialize an earlier proof at the enclosing Set parameters. -/
def Scope.witness (s : Scope) (n : String) (target : E) : Res E := do
  let some d := s.find n | throw s!"unknown proof {n}"
  unless d.theoremDecl do throw "expected a theorem"
  let mut h := c d.name
  let mut t := d.type
  for x in s.tvars do
    if !t.isForall || t.bindingDomain! != mkSort .one then break
    h := mkApp h (tv x)
    t := t.bindingBody!.instantiate1 (tv x)
  expect s t target
  return h

end LambekLang.PSTT.Quot
