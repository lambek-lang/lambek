import LambekLang.PSTT.CheckExpr
import LambekLang.Lexer

namespace LambekLang.PSTT.Check
open Ast (Tokens)

private def runtimeTy (c : Context) : Ast.Ty → Res Ty
  | .unit => pure .unit
  | .u64 | .idx _ => pure .u64
  | .u32 => pure .u32
  | .slice r => pure (.data ("Slice@" ++ r) [.u32])
  | .named n =>
    if n.startsWith "Ptr@" then pure (.data n [.u32]) else resolveTy c (.named n [])

private def resultTy (c : Context) : List Ast.Ty → Res Ty
  | [] => pure .unit
  | [t] => runtimeTy c t
  | t::ts => return .prod (← runtimeTy c t) (← resultTy c ts)

private def share (q : Tokens) : Res Tokens := do
  match q with
  | ["1"] => return q
  | [a,"/",b] =>
    let some n := a.toNat? | throw "invalid numerator"
    let some d := b.toNat? | throw "invalid denominator"
    unless 0 < n && n <= d && d &&& (d-1) == 0 do throw "invalid dyadic share"
    return if n == d then ["1"] else q
  | [x] =>
    if x.toNat?.isSome then throw "invalid share"
    discard <| ident x
    return q
  | _ => throw "invalid share"

private def elem (c : Context) (name : String) : Res Ty := do
  let t ← resolveTy c (.named name [])
  unless t.sortOf == .set do throw "invalid capability element"
  return t

private def capability (c : Context) (ts : Tokens) : Res Capability := do
  if ts == ["IoWait"] then return ⟨.unique, .unit, ""⟩
  let head :: "[" :: body := ts | throw "expected capability declaration"
  unless body.getLast? == some "]" do throw "unterminated capability"
  let parts := head.splitOn "@"
  let r := parts[1]?.getD ""
  let body := body.dropLast
  match parts.headD "",body.splitOn ";" with
  | "Mem",[mode,[a]] =>
    let t := Ty.seq (← elem c a)
    match mode with
    | ["Unique"] => return ⟨.unique,t,r⟩
    | ["Uninit"] => return ⟨.uninit,t,r⟩
    | "Read"::q => return ⟨.read (← share q),t,r⟩
    | _ => throw "unknown memory regime"
  | "Atomic",[q,[a]] => return ⟨.atomic (← share q),← elem c a,r⟩
  | "Pool",[["1"]] => return ⟨.pool,.poolMap,r⟩
  | "PoolRo",[q] => return ⟨.read (← share q),.poolMap,r⟩
  | "Box",[[a]] => return ⟨.unique,← elem c a,r⟩
  | "Vec",[[a]] | "Array",[[a]] => return ⟨.unique,.seq (← elem c a),r⟩
  | "Wand",_ =>
    match body with
    | [a,",",b] | [_,"[","Unique",";",a,"]",",","Box","[",b,"]"] =>
      return ⟨.wand,.arrow (← elem c a) (← elem c b),r⟩
    | _ => throw "expected Wand input and output types"
  | _,_ => throw s!"unsupported capability {head}"

private def parseCaps (c : Context) (ts : Tokens) (inputs : Caps) : Res Caps := do
  if ts == ["(",")"] || ts == ["Unit"] then return []
  let mut caps := []
  for group in comma ts do
    let x::rest := group | throw "empty capability"
    discard <| ident x
    if (caps.lookup x).isSome then throw "duplicate capability"
    let mut cap ← match rest with
      | ":" :: t => capability c t
      | [] => do
        let some cap := inputs.lookup x | throw "unknown output capability"
        pure cap
      | _ => throw "expected capability type"
    if cap.region.isEmpty then cap := { cap with region := x }
    caps := (x,cap) :: caps
  return caps.reverse

private def consume (caps : Caps) (names : Tokens) : Caps :=
  caps.map fun (x,cap) =>
    (x, if names.contains x then { cap with regime := .consumed } else cap)

def snapshots (c : Context) (fn : Ast.FnDecl) : Res Snapshots := do
  let mut vars := []
  for (x,t) in fn.params do
    if x == "result" || (vars.lookup x).isSome then throw "invalid runtime binder"
    vars := (x,← runtimeTy c t) :: vars
  let rails := fn.rail.cap.splitOn "->"
  unless rails.length <= 2 do throw "invalid capability boundary"
  let entry ← parseCaps c (rails.headD []) []
  let mut exitCaps := entry
  if let some out := rails[1]? then
    let outputs ← match out,entry with
      | [x],[(_,cap)] => do
        if x == "Unit" then pure []
        else pure [(← ident x,cap)]
      | _,_ => parseCaps c out entry
    exitCaps := outputs ++ (consume entry (entry.map Prod.fst)).filter fun (x,_) =>
      (outputs.lookup x).isNone
  return { entry, current := exitCaps, inputs := vars, result := some (← resultTy c fn.results) }

private def runtimeExpr (c : Context) (fs : List Ast.FnDecl) : Ast.Expr → Res Ty
  | .var x => do
    let some t := c.vars.lookup x | throw s!"unknown local {x}"
    return t
  | .lit _ => pure .u64
  | .str _ => pure (.seq .u8)
  | .get .. => pure .u32
  | .bin op a _ =>
    if ["<","<=","=="].contains op then pure .bool else runtimeExpr c fs a
  | .call "write_stdout" _ => pure .u64
  | .call n _ => do
    if let some t := Ty.base n then return t
    let some fn := fs.find? (·.name == n) | throw s!"unknown runtime call {n}"
    resultTy c fn.results

private def localBinding (c : Context) (fs : List Ast.FnDecl) (b : Ast.Binding)
    (e : Ast.Expr) : Res (String × Ty) := do
  if let some t := b.2 then return (b.1,← runtimeTy c t)
  return (b.1,← runtimeExpr c fs e)

private def annotation (c : Context) : Ast.Annotation → Res CheckedAnnotation
  | .invariant p => return .invariant (← propExpr c p)
  | .decreases e => do
    let v ← infer 128 c e
    checkTerm c [] v
    unless (← v.ty).numeric do throw "expected numeric measure"
    return .decreases v
  | .unreachable reason => do
    if let .named n := reason then
      unless c.globals.proofs.any (·.header.name == n) do throw s!"unresolved unreachable proof {n}"
    return .unreachable reason

private def scan (fuel : Nat) (c : Context) (fs : List Ast.FnDecl) (path : List Nat)
    (ss : List Ast.Stmt) (caps : Caps) : Res (Array Site × Caps) := do
  match fuel with
  | 0 => throw "statement nesting limit"
  | f+1 =>
    let mut ctx := c
    let mut live := caps
    let mut sites := #[]
    for (.node cmd rail body,i) in ss.zipIdx do
      let here := path ++ [i]
      let mut localCtx := ctx
      let mut localCaps := live
      match cmd with
      | .ghost _ => throw "contract must be first"
      | .bind b e => ctx := { ctx with vars := (← localBinding ctx fs b e) :: ctx.vars }
      | .loop args =>
        for (b,e) in args do
          localCtx := { localCtx with vars := (← localBinding ctx fs b e) :: localCtx.vars }
      | .narrow b .. => localCtx := { ctx with vars := (b.1,.u64) :: ctx.vars }
      | .arm (some p) =>
        if let [_,",",m] := rail.cap then
          localCaps := (m,⟨.unique,.seq .u32,p⟩) :: live
          localCtx := { ctx with vars := (p,.data ("Slice@" ++ p) [.u32]) :: ctx.vars }
      | .eval (.call n _) =>
        if n == "free" || n.startsWith "free_" then live := consume live rail.cap
      | _ => pure ()
      let some s := ctx.snapshots | throw "missing function entry"
      localCtx := { localCtx with snapshots := some { s with current := localCaps } }
      for ann in rail.spec do
        match cmd,ann with
        | .otherwise,.unreachable _ | .loop _,.invariant _ | .loop _,.decreases _ => pure ()
        | _,_ => throw "misplaced annotation"
        sites := sites.push (Site.mk here localCtx.vars localCaps (← annotation localCtx ann))
      if !body.isEmpty then
        let (nested,after) ← scan f localCtx fs here body localCaps
        sites := sites ++ nested
        for (x,cap) in after do
          if cap.regime == .consumed then live := consume live [x]
    return (sites,live)

def checkFunc (c : Context) (fs : List Ast.FnDecl) (fn : Ast.FnDecl) : Res CheckedFunc := do
  let s ← snapshots c fn
  let (k,body) := match fn.body with
    | .node (.ghost k) _ [] :: tail => (k,tail)
    | _ => (default,fn.body)
  let pre := { c with vars := s.inputs,
                            snapshots := some { s with current := s.entry, result := none, atEntry := true } }
  let loopCtx := { c with vars := s.inputs,
                            snapshots := some { s with current := s.entry, result := none, allowOld := true } }
  let (sites,live) ← scan 128 loopCtx fs [] body s.entry
  let mut exitCaps := s.current
  for (x,cap) in live do
    if cap.regime == .consumed then exitCaps := consume exitCaps [x]
  let post := { s with current := exitCaps, allowOld := true }
  let (req,ens) ← contract pre { c with vars := s.inputs, snapshots := some post } k
  return ⟨fn.name,post,req,ens,sites.toList⟩

end LambekLang.PSTT.Check
