import LambekLang.DataOps

namespace LambekLang.Data
open LambekSpec
open Ast (Tokens Quant Binding)

private structure Case where
  label : String
  ns : List String
  bs : List Binding
  cs : List String
  body : List Ast.Stmt
  vs : List Nat
  ds : List Nat
  noms : Quant := []

private def casesOf (s : State) (body : List Ast.Stmt) : Result (List Case) := do
  let mut nv := s.ctx.vs.size
  let mut nc := s.ctx.cs.size
  let mut arms := #[]
  for .node cmd r b in body do
    let .arm label ns bs := cmd | throw "expected case"
    let cs ← capNames r.cap
    arms := arms.push (Case.mk label ns bs cs b (List.range' nv bs.length) (List.range' nc cs.length) [])
    nv := nv + bs.length
    nc := nc + cs.length
  return arms.toList

private def prepare (s : State) (xs : List Case) (expected : List (String × List String)) :
    Result (List (Case × NomQuant)) := do
  unless xs.length == expected.length do throw "wrong number of cases"
  (xs.zip expected).zipIdx.mapM fun ((a,(label,sorts)),i) => do
    unless a.label == label || a.label == toString i do throw s!"expected case {label}"
    let (noms,q) ← fresh s sorts a.ns
    return ({ a with noms }, q)

private def condition (s : State) (op : String) (is : List Tokens) (vs cs : List Nat)
    (xs : List Case) : Result (NarrowCond × List Case) := do
  let v := s.ctx.vs.size
  let c := s.ctx.cs.size
  let pos := s.ctx.names.pos.length
  let binary := fun a b sa sb => prepare s xs [(a,sa),(b,sb)]
  match op,is,vs,cs with
  | "br_nz",[],[x],[] =>
    return (.brNz x v,(← binary "Nonzero" "Zero" [] []).map Prod.fst)
  | "br_div_len",[[n]],[x],[] =>
    return (.brDivLen x (← number n) v,(← binary "Divisible" "Remainder" [] []).map Prod.fst)
  | "br_uncons_len",[],[x],[] =>
    return (.brUnconsLen x pos v (v+1) (v+2),(← binary "Empty" "Cons" [] ["Pos"]).map Prod.fst)
  | "alloc_cell",_,[size,align],[] | "br_alloc_cell",_,[size,align],[] =>
    let a ← match is with
      | [[n]] => number n
      | [] => pure 1
      | _ => throw "expected minimum alignment"
    let arms ← binary "Some" "None" allocSorts []
    return (.brAllocCell size align a s.ctx.names.noms.cell.length pos (pos+1) v (v+1) (v+2) c (c+1),
      arms.map Prod.fst)
  | "br_open_pack",[t],_,_ =>
    let (k,ps,pack,pd) ← packInfo s t
    let pv ← packageId s vs cs
    let (tag,slots) ← splitTag pd vs
    let arms ← prepare s xs (pack.arms.map fun a => (a.name,a.quant.map Prod.snd))
    let specs := (arms.zip pack.arms).map fun ((a,q),arm) =>
      OpenPackArmSpec.mk q (a.vs.take arm.vals.length) (a.vs.drop arm.vals.length) a.ds
    return (.brOpenPack k ps pv tag slots (← oneCap cs) specs, arms.map Prod.fst)
  | "br_match",[t],[p,o],[cap] =>
    let (k,_,d) ← layoutInfo s t
    let layouts := ordered d
    let arms ← prepare s xs (layouts.map fun a => (a.name,[]))
    let specs ← match s.ctx.val p with
      | some (.ptr _ (.cell _) ..) => do
        let ss ← (xs.zip layouts).mapM fun (a,l) => do
          let tag::ds := a.ds | throw "missing tag capability"
          return MatchArmSpec.mk tag (ds.take l.fields.length) (ds.drop l.fields.length)
        pure (MatchArmSpecs.cell ss)
      | some (.ptr _ (.pool ..) ..) => do
        let ss ← (xs.zip layouts).mapM fun (a,l) => do
          unless a.vs.length == l.fields.length*2 do throw "expected pointer and witness per field"
          return (List.range' (a.vs.headD 0) l.fields.length 2).map fun r => (r,r+1)
        pure (.pool ss)
      | _ => throw "expected variant pointer"
    return (.brMatch k p o cap specs,arms.map Prod.fst)
  | _,_,_,_ => throw s!"invalid branch {op}"

private def wrap (s : State) (e : Expr) := s.frames.foldl (fun tail f => f tail) e

mutual
private partial def statements (xs : List Ast.Stmt) : M Expr := do
  let .node cmd r body :: tail := xs | throw "expected return"
  match cmd with
  | .bind bs e => statement bs e r.cap; statements tail
  | .eval e => statement [] e r.cap; statements tail
  | .test e =>
    unless r.cap.isEmpty do throw "unexpected condition rail"
    let x ← eval e
    let no ← match tail with
      | [.node .otherwise rr b] => do
        unless rr.cap.isEmpty do throw "unexpected else rail"
        pure b
      | _ => pure tail
    let s ← get
    let plain := fun b => Case.mk "" [] [] [] b [] [] s.noms
    branches (.brSwitch x 1) [plain no,plain body]
  | _ =>
    unless tail.isEmpty do throw "statement after terminator"
    let (cs,[]) ← rail (← get) r.cap | throw "unexpected outputs on terminator"
    match cmd with
    | .ret es =>
      let vs ← es.mapM eval
      return wrap (← get) (.ret vs cs {})
    | .inspect (.op op is args [] []) =>
      let vs ← args.mapM eval
      let s ← get
      let (cond,arms) ← condition s op is vs cs (← casesOf s body)
      branches cond arms
    | _ => throw "expected LIR branch or return"

/-- Reserve all arm ports first, then activate one alternative at a time.
    Unwind restores lexical visibility without recycling dense SSA IDs. -/
private partial def branches (cond : NarrowCond) (arms : List Case) : M Expr := do
  let s ← get
  let (base,specs) ← require (Verify.narrow s.env s.ctx arms.length cond) s!"invalid branch {repr cond}"
  unless specs.length == arms.length do throw "wrong branch arity"
  let mut ctx ← require (specs.foldlM Verify.reserve base) "invalid branch binders"
  let mut bodies := #[]
  for (a,spec) in arms.zip specs do
    let active ← require (Verify.activate ctx spec) "invalid branch scope"
    let localState := { s with ctx := active, noms := a.noms, frames := [] }
    set (← bindNames localState a.bs (spec.vs.map Prod.fst) a.cs (spec.cs.map Prod.fst))
    bodies := bodies.push (← statements a.body)
    ctx := (← get).ctx.unwind ctx.toScope ctx.undo
  set { s with ctx }
  return wrap s (.branch cond bodies.toList)
end

/-- Only signatures are consulted by Verify.resolve and mkFnPtr. Collect
    them before any bodies so that forward references have the same rules. -/
private def header (t : Tables) (f : Ast.FnDecl) (id : Nat) : Result (Func × List String) := do
  let (sig,cs) ← signature t ⟨f.name,f.quant,f.params,f.results,f.rail.cap⟩
  let vs := sig.paramVals.zipIdx.map Prod.swap
  let caps := sig.paramCaps.zipIdx.map Prod.swap
  return ({ id, quant := sig.quant, paramVals := vs, paramCaps := caps, retVals := sig.retVals,
            retCaps := sig.retCaps, body := .ret [] [] {}, numVals := vs.length,
            numCaps := caps.length+1, numPacks := sig.quant.forallNoms.pack.length },cs)

private def function (t : Tables) (env : Verify.Env) (f : Ast.FnDecl) (h : Func)
    (cs : List String) : Result Func := do
  let names ← require h.quant.scope? "invalid function scope"
  let ctx ← require (Verify.bindPorts env { names := names.addNom .stack 0, nextPack := h.numPacks }
    h.paramVals h.paramCaps {}) "invalid parameters"
  let ctx ← require (ctx.bindC ctx.cs.size (.stackTop 0 0)) "invalid stack"
  distinct (cs ++ ["top"])
  let s : State := ⟨t,env,ctx,f.quant,(f.params.map Prod.fst).zipIdx,(cs ++ ["top"]).zipIdx,[]⟩
  let (body,out) ← (statements f.body).run s
  return { h with body, numVals := out.ctx.vs.size, numCaps := out.ctx.cs.size, numPacks := out.ctx.nextPack }

def program (m : Ast.Module) (main : Nat) : Result Prog := do
  let (t,p) ← declarations m main
  let hs ← m.funcs.zipIdx.mapM fun (f,i) => (header t f i).mapError (f.name ++ ": " ++ ·)
  let env ← require (Verify.index { p with funcs := hs.map Prod.fst }) "invalid declaration index"
  let funcs ← (m.funcs.zip hs).mapM fun (f,(h,cs)) =>
    (function t env f h cs).mapError (f.name ++ ": " ++ ·)
  let p := { p with funcs }
  if let .error e := verifyProg p then
    for (fn,f) in funcs.zip m.funcs do
      unless verifyFunc p fn do throw s!"{e}: {f.name}"
    throw e
  return p

end LambekLang.Data
