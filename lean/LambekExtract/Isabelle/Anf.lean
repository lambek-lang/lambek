import LambekExtract.Isabelle.Pattern
import LambekExtract.Linear

namespace LambekExtract.Isabelle.Anf
open Thingol Mono Pattern

/- Token obligations are checked on source types, including those nested inside
   products and sums. A subtree reports exactly the free resources it consumes. -/
private def combine (xs ys : List String) : E (List String) := do
  if let some v := xs.find? ys.contains then throw s!"duplicated io_token in {v}"
  return xs ++ ys

private def close (ts : Types) (bs : Subst) (used : List String) : E (List String) := do
  let mut free := used
  for (v,t) in bs do
    if (← ts.lookup t).hasToken then
      unless free.contains v do throw s!"dropped io_token in {v}"
      free := free.erase v
  return free

private partial def tokens (ts : Types) : Tree → E (List String)
  | .var v t => do return if (← ts.lookup t).hasToken then [v] else []
  | .apply _ xs _ => do
    let mut used := []
    for x in xs do used ← combine used (← tokens ts x)
    return used
  | .bind v val body => do
    combine (← tokens ts val) (← close ts [(v,val.ty)] (← tokens ts body))
  | .split v t arms _ => do
    let mut exit := none
    for (fields,body) in arms do
      let used ← close ts fields (← tokens ts body)
      if let some prior := exit then
        unless used.length == prior.length && used.all prior.contains do
          throw "io_token obligations differ across branches"
      exit := some used
    let some used := exit | throw "empty split"
    combine (if (← ts.lookup t).hasToken then [v] else []) used

private structure Access where
  reads : List String := []
  moves : List String := []
  effect : Bool := false
deriving Inhabited

private def Access.merge (a b : Access) : Access :=
  ⟨a.reads ++ b.reads,a.moves ++ b.moves,a.effect || b.effect⟩

private structure Context where
  ts : Types
  funcs : Array Func
  ids : List (String × Nat) := []
  emptyScruts : List (String × FoRhs) := []

private def Context.shape (ctx : Context) (t : Ty) : E FoTy := do
  return (← ctx.ts.lookup t).shape

private def Context.idOf (ctx : Context) (v : String) : E Nat := do
  let some i := ctx.ids.lookup v | throw s!"unbound variable {v}"
  return i

private def accessVar (ctx : Context) (v : String) (t : Ty) (borrow : Bool) : E Access := do
  if !Linear.isLinearTy ctx.ts.adts (← ctx.shape t) then return {}
  return if borrow then { reads := [v] } else { moves := [v] }

private partial def access (ctx : Context) (borrow : Bool) : Tree → E Access
  | .var v t => accessVar ctx v t borrow
  | .bind _ val b => do return (← access ctx false val).merge (← access ctx borrow b)
  | .split v t arms _ => do
    let mut acc ← accessVar ctx v t false
    for (_,b) in arms do acc := acc.merge (← access ctx borrow b)
    return acc
  | .apply op xs _ => do
    let (read,effect) := match op with
      | .prim n => (Linear.isBorrow n,n.getPrefix == `LambekStd.Io || n == `LambekStd.SharedCounter.fetchAdd)
      | .call f | .fork f _ | .withMutSlice f | .forkJoin2Mut f => (false,ctx.funcs[f]!.effect)
      | _ => (false,false)
    let mut acc : Access := { effect }
    for x in xs do acc := acc.merge (← access ctx read x)
    return acc

/-- Stable Kahn ordering. Each operand retains its original ABI position. -/
private def order (ctx : Context) (args : List Tree) : E (List Nat) := do
  let mut pending := (← args.mapM (access ctx false)).zipIdx
  let mut result := []
  for _ in args do
    let some (_,i) := pending.find? fun (a,i) =>
      !pending.any fun (b,j) => i != j &&
        (b.reads.any a.moves.contains || (a.effect && b.effect && j < i))
      | throw "cyclic sibling borrow/move or effect dependencies"
    pending := pending.eraseP (·.2 == i)
    result := i :: result
  return result.reverse

private abbrev M := StateT Nat E
private abbrev K := Nat → M FoExpr
private abbrev Binds := List (Nat × FoTy)

/-- FoExpr variables and joins inhabit the same ID space in IRBuilder. -/
private def fresh : M Nat := do
  let id ← get
  set (id+1)
  return id

private def bindMany (ctx : Context) (xs : Subst) : M (Context × Binds) := do
  let mut scope := ctx
  let mut ps := []
  for (v,t) in xs do
    let id ← fresh
    let ty ← ctx.shape t
    scope := { scope with ids := (v,id)::scope.ids }
    if ty != .erased then ps := (id,ty)::ps
  return (scope,ps.reverse)

private def emit (ty : FoTy) (rhs : FoRhs) (k : K) : M FoExpr := do
  let v ← fresh
  return .letVal v ty rhs (← k v)

private def operand (ctx : Context) (x : String) (ty : FoTy) (k : K) : M FoExpr := do
  if let some ctor := ctx.emptyScruts.lookup x then return ← emit ty ctor k
  if ty == .erased then return ← emit ty .erased k
  k (← ctx.idOf x)

private def rhs (t : Ty) (ty : FoTy) (op : Op) (xs : List Nat) : E FoRhs := do
  match op with
  | .value r => return r
  | .call f => return .call f xs
  | .prim n => return .intrinsic n xs
  | .withMutSlice f =>
    let [v,a] := xs | throw "invalid lin_u64_vec_with_mut_slice arguments"
    return .withMutSlice f v a
  | .forkJoin2Mut f =>
    let [s,m,a,b] := xs | throw "invalid fork_join2_mut arguments"
    return .forkJoin2Mut f s m a b
  | .fork f false =>
    let [r,l,h,a,b] := xs | throw "invalid fork_join2 arguments"
    return .forkJoin2 f r l h a b
  | .fork f true =>
    let [x,y,z,c,l,h,a,b] := xs | throw "invalid fork_join2_work arguments"
    return .forkJoin2Work f x y z c l h a b
  | .ctor k =>
    if t == boolTy then return .lit (.bool (k == 1))
    if t == unitTy then return .erased
    if let .con "LambekStd.io_res" [_] := t then
      if ty == .erased then return .erased
      let [v] := xs | throw "invalid LambekStd.io_res.IoRes payload"
      return .var v
    let .adt id := ty | throw "expected ADT constructor"
    return .ctor id k xs

private def ret : K := fun v => pure (.ret v)

mutual
private partial def lower (ctx : Context) (inTail : Bool) (x : Tree) (k : K) : M FoExpr := do
  match x with
  | .var v t => operand ctx v (← ctx.shape t) k
  | .apply op args t =>
    let ty ← ctx.shape t
    let indices ← order ctx args
    arguments ctx args indices [] fun xs => do
      let r ← rhs t ty op xs
      if inTail then return ← emit ty r ret
      emit ty r k
  | .bind v a b =>
    let body := fun id => lower { ctx with ids := (v,id)::ctx.ids } inTail b k
    let ty ← ctx.shape a.ty
    -- An explicit Let of an owned variable transfers it at the binding site.
    if (a matches .var ..) && Linear.isLinearTy ctx.ts.adts ty then
      return ← lower ctx false a fun id => emit ty (.var id) body
    lower ctx false a body
  | .split v t arms result =>
    let ty ← ctx.shape t
    if let .con "LambekStd.io_res" [payload] := t then
      let [([(a,atTy),(tok,tokTy)],body)] := arms | throw "invalid LambekStd.io_res.IoRes pattern"
      unless atTy == payload && tokTy == token do throw "invalid LambekStd.io_res.IoRes fields"
      let tid ← fresh
      let ids := (a,← ctx.idOf v)::(tok,tid)::ctx.ids
      return ← lower { ctx with ids } inTail body k
    operand ctx v ty fun id => do
      if let .adt i := ty then
        if let [(fields,b)] := arms then
          let [ctor] := ctx.ts.adts[i]!.ctors | throw "invalid record pattern"
          let (scope,ps) ← bindMany ctx fields
          let body ← lower scope inTail b k
          return (ctor.fieldMap.zip ps).foldr (fun ((_,j),(y,a)) e =>
            .letVal y a (.proj i 0 j id) e) body
      if inTail then return ← split ctx v id ty arms true ret
      let jp ← fresh
      let r ← fresh
      let rt ← ctx.shape result
      let ps := if rt == .erased then [] else [(r,rt)]
      let jump : K := fun y => pure (.jmp jp (if rt == .erased then [] else [y]))
      let target ← if rt == .erased then emit rt .erased k else k r
      return .letJp jp ps target (← split ctx v id ty arms false jump)

private partial def arguments (ctx : Context) (args : List Tree) (indices : List Nat)
    (vals : List (Nat × Nat)) (k : List Nat → M FoExpr) : M FoExpr := do
  match indices with
  | [] =>
    let mut xs := []
    for (arg,i) in args.zipIdx do
      if (← ctx.shape arg.ty) != .erased then
        let some v := vals.lookup i | throw "missing argument"
        xs := v::xs
    k xs.reverse
  | i::rest => lower ctx false args[i]! fun v => arguments ctx args rest ((i,v)::vals) k

private partial def split (ctx : Context) (x : String) (id : Nat) (ty : FoTy)
    (arms : List (Subst × Tree)) (inTail : Bool) (k : K) : M FoExpr := do
  let mut alts := []
  for ((bs,b),j) in arms.zipIdx do
    let (env,ps) ← bindMany ctx bs
    let mut scope := env
    if let .adt i := ty then
      if Linear.isLinearTy ctx.ts.adts ty && !ps.any (fun (_,a) => Linear.isLinearTy ctx.ts.adts a) then
        let ctor := FoRhs.ctor i j (ps.map Prod.fst)
        scope := { env with emptyScruts := (x,ctor)::env.emptyScruts }
    let body ← lower scope inTail b k
    alts := FoAlt.alt j ps body :: alts
  return .cases id ty alts.reverse none
end

private def function (ctx : Context) (f : Func) (id : Nat) : M FoFunc := do
  let tree ← decisionTree ctx.ts f
  let used ← tokens ctx.ts tree
  unless (← close ctx.ts f.params used).isEmpty do throw "unbound io_token"
  let (scope,params) ← bindMany ctx f.params
  let body ← lower scope true tree ret
  return { id, origName := f.name.toName, mangledName := s!"{f.name}_{id}", params,
           retTy := ← ctx.shape f.ret, body, isRecursive := f.recursive }

def program (ts : Types) (fs : Array Func) : E FoProg := do
  let ctx : Context := { ts, funcs := fs }
  let mut funcs := #[]
  let mut next := 0
  for f in fs do
    let (fn,n) ← ((function ctx f funcs.size).run next).mapError fun msg => s!"{f.name}: {msg}"
    funcs := funcs.push fn
    next := n
  return { entry := 0, adts := ts.adts, funcs }

end LambekExtract.Isabelle.Anf
