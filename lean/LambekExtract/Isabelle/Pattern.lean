import LambekExtract.Isabelle.Mono

namespace LambekExtract.Isabelle.Pattern
open Thingol Mono

/-- All source binders have been renamed. Only constructors introduce a split,
    and the position in the arm list is the canonical constructor index. -/
inductive Tree where
  | var (v : String) (ty : Ty)
  | apply (op : Op) (xs : List Tree) (ty : Ty)
  | bind (v : String) (val body : Tree)
  | split (v : String) (ty : Ty) (arms : List (Subst × Tree)) (ret : Ty)
deriving Inhabited

def Tree.ty : Tree → Ty
  | .var _ t | .apply _ _ t | .split _ _ _ t => t
  | .bind _ _ b => b.ty

private abbrev Names := List (String × String)
private structure Row where
  ps : List Pat
  body : Expr
  env : Names

private abbrev M := StateT Nat E

-- The wire is ASCII. Generated identifiers cannot capture a source variable.
private def fresh : M String := do
  let i ← get
  set (i+1)
  return s!"δ{i}"

private def alias (env : Names) (v : Option String) (x : String) : Names :=
  match v with
  | some n => (n,x)::env
  | none => env

mutual
private partial def compile (ts : Types) (env : Names) (e : Expr) : M Tree := do
  match e with
  | .var v t =>
    let some x := env.lookup v | throw s!"unbound pattern variable {v}"
    return .var x t
  | .apply op args t => return .apply op (← args.mapM (compile ts env)) t
  | .letE v a b =>
    let x ← fresh
    return .bind x (← compile ts env a) (← compile ts (alias env v x) b)
  | .matrix xs clauses ret =>
    let mut cols := []
    let mut lets := []
    for x in xs do
      let val ← compile ts env x
      if let .var n t := val then
        cols := (n,t)::cols
      else
        let n ← fresh
        cols := (n,x.ty)::cols
        lets := (n,val)::lets
    let rows := clauses.map fun (ps,b) => Row.mk ps b env
    let body ← matrix ts cols.reverse rows ret
    return lets.foldl (fun b (v,a) => .bind v a b) body

private partial def matrix (ts : Types) (cols : Subst) (rows : List Row) (ret : Ty) : M Tree := do
  let first :: _ := rows | throw "non-exhaustive match"
  if first.ps.all (· matches .bind _) then
    let mut env := first.env
    for (pat,(x,_)) in first.ps.zip cols do
      let .bind v := pat | throw "invalid irrefutable pattern"
      env := alias env v x
    return ← compile ts env first.body
  let (x,t) :: rest := cols | throw "pattern matrix has excess columns"
  if rows.all (fun r => r.ps.head? matches some (.bind _)) then
    let next ← rows.mapM fun r => do
      let .bind v :: ps := r.ps | throw "invalid pattern matrix"
      return Row.mk ps r.body (alias r.env v x)
    return ← matrix ts rest next ret
  let cs := (← ts.lookup t).arms
  if cs.isEmpty then throw s!"cannot scrutinize {repr t}"
  let mut arms := []
  for (c,k) in cs.zipIdx do
    let fields ← c.fields.mapM fun a => do return (← fresh,a)
    let mut next := []
    for r in rows do
      match r.ps with
      | .ctor j args :: ps =>
        if k == j then
          unless args.length == fields.length do throw s!"wrong pattern arity for {c.name}"
          next := { r with ps := args ++ ps } :: next
      | .bind v :: ps =>
        next := Row.mk (List.replicate fields.length (.bind none) ++ ps) r.body (alias r.env v x) :: next
      | [] => throw "invalid pattern matrix"
    if next.isEmpty then throw s!"non-exhaustive match, missing {c.name}"
    let body ← matrix ts (fields ++ rest) next.reverse ret
    if t == unitTy then return body
    arms := (fields,body) :: arms
  return .split x t arms.reverse ret
end

def decisionTree (ts : Types) (f : Func) : E Tree := do
  let env := f.params.map fun (v,_) => (v,v)
  return ((← (compile ts env f.body).run 0).1)

end LambekExtract.Isabelle.Pattern
