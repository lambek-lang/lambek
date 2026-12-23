import LambekLang.PSTT.CheckExpr
import LambekLang.Lexer

namespace LambekLang.PSTT.Check
open Ast (Tokens)

private partial def runtimeTy (c : Context) : Ast.Ty → Res Ty
  | .unit => pure .unit
  | .bool => pure .bool
  | .u8 => pure .u8
  | .u16 => pure .u16
  | .u32 => pure .u32
  | .u64 | .idx _ => pure .u64
  | .slice r elem => return .data ("Slice@" ++ r) [← runtimeTy c elem]
  | .named "NzU64" => pure (.data "NzU64" [])
  | .applied head _ =>
    if ["Ptr","Len","Idx","Cut","IsOne","EqPos","LtPos","Align","FnPtr"].contains
        ((head.splitOn "@").headD "") then pure (.data head [])
    else throw s!"unknown runtime type {head}"
  | .named n => throw s!"unknown runtime type {n}"

private def resultTy (c : Context) : List Ast.Ty → Res Ty
  | [] => pure .unit
  | [t] => runtimeTy c t
  | t :: ts => return .prod (← runtimeTy c t) (← resultTy c ts)

private def runtimeCast (n : String) : Option Ty :=
  [("U8", Ty.u8), ("U16", .u16), ("U32", .u32), ("U64", .u64)].lookup n

private def checkExprBoundary (gs scope : List String) : Ast.Expr → Res Unit
  | .var x => do
    if gs.contains x && !scope.contains x then throw s!"ghost reference at runtime: {x}"
  | .get p i => do
    for x in [p,i] do
      if gs.contains x && !scope.contains x then throw s!"ghost reference at runtime: {x}"
  | .unary _ a => checkExprBoundary gs scope a
  | .op f _ args zs _ => do
    if gs.contains f then throw s!"ghost reference at runtime: {f}"
    for a in args do checkExprBoundary gs scope a
    for a in zs do checkExprBoundary gs scope a
  | .call f args => do
    if gs.contains f || ((Ty.base f).isSome && (runtimeCast f).isNone) then
      throw s!"ghost reference at runtime: {f}"
    for a in args do checkExprBoundary gs scope a
  | .bin op a b => do
    if op == "/" || op == "%" then throw s!"unsupported runtime operator {op}"
    checkExprBoundary gs scope a
    checkExprBoundary gs scope b
  | _ => pure ()

private partial def checkBodyBoundary (gs env : List String) (ss : List Ast.Stmt) : Res Unit := do
  let mut scope := env
  for .node cmd _ body in ss do
    for (_, t) in cmd.bindings do
      if let some ty := t then discard <| runtimeTy {} ty
    cmd.expressions.forM (checkExprBoundary gs scope)
    let inner := cmd.bindings.map Prod.fst ++ scope
    checkBodyBoundary gs inner body
    if cmd matches .bind .. then scope := inner

/-- Check the runtime projection even when proof checking is disabled. Local
    runtime binders may shadow ghost values. Types never resolve via ghost scope. -/
def runtimeBoundary (m : Ast.Module) : Res Unit := do
  let names := m.specs.flatMap fun
    | .inductiveDecl h cs => h.name :: cs.map Prod.fst
    | .subobj h .. | .typeAlias h .. | .quot h .. | .func h .. | .prop h .. | .proof h .. => [h.name]
  let gs := names.removeAll (m.funcs.map (·.name))
  for f in m.funcs do
    for t in f.params.map Prod.snd ++ f.results do discard <| runtimeTy {} t
    checkBodyBoundary gs (f.params.map Prod.fst) f.body

private def share (q : Tokens) : Res Tokens := do
  match q with
  | ["1"] => return q
  | [a, "/", b] =>
    let some n := a.toNat? | throw "invalid numerator"
    let some d := b.toNat? | throw "invalid denominator"
    unless 0 < n && n <= d && d &&& (d - 1) == 0 do throw "invalid dyadic share"
    return if n == d then ["1"] else q
  | [x] =>
    if x.toNat?.isSome then throw "invalid share"
    discard <| ident x
    return q
  | _ => throw "invalid share"

private def elem (c : Context) (name : String) : Res Ty := do
  let t ← resolveTy c (.named name [])
  unless t.sortOf == .type do throw "invalid capability element"
  return t

private def capability (c : Context) (ts : Tokens) : Res Capability := do
  if ts == ["IoWait"] then return ⟨.unique, .unit, ""⟩
  let head :: "[" :: body := ts | throw "expected capability declaration"
  unless body.getLast? == some "]" do throw "unterminated capability"
  let parts := head.splitOn "@"
  let r := parts[1]?.getD ""
  let body := body.dropLast
  match parts.headD "", body.splitOn ";" with
  | "Memory", [mode, [a]] =>
    let t := Ty.seq (← elem c a)
    match mode with
    | ["Unique"] => return ⟨.unique, t, r⟩
    | ["Uninit"] => return ⟨.uninit, t, r⟩
    | "Read" :: q => return ⟨.read (← share q), t, r⟩
    | _ => throw "unknown memory regime"
  | "Atomic", [q, [a]] => return ⟨.atomic (← share q), ← elem c a, r⟩
  | "Pool", [["1"]] => return ⟨.pool, .poolMap, r⟩
  | "PoolRo", [q] => return ⟨.read (← share q), .poolMap, r⟩
  | "Box", [[a]] => return ⟨.unique, ← elem c a, r⟩
  | "Vec", [[a]] | "Array", [[a]] => return ⟨.unique, .seq (← elem c a), r⟩
  | "Wand", _ =>
    match body with
    | [a, ",", b] | [_, "[", "Unique", ";", a, "]", ",", "Box", "[", b, "]"] =>
      return ⟨.wand, .arrow (← elem c a) (← elem c b), r⟩
    | _ => throw "expected Wand input and output types"
  | _, _ => throw s!"unsupported capability {head}"

private def parseCaps (c : Context) (ts : Tokens) (inputs : Caps) : Res Caps := do
  if ts == ["(", ")"] || ts == ["Unit"] then return []
  let mut caps := []
  for group in comma ts do
    let x :: rest := group | throw "empty capability"
    discard <| ident x
    if (caps.lookup x).isSome then throw "duplicate capability"
    let mut cap ← match rest with
      | ":" :: t => capability c t
      | [] => do
        let some cap := inputs.lookup x | throw "unknown output capability"
        pure cap
      | _ => throw "expected capability type"
    if cap.region.isEmpty then cap := { cap with region := x }
    caps := (x, cap) :: caps
  return caps.reverse

private def consume (caps : Caps) (names : Tokens) : Caps :=
  caps.map fun (x, cap) =>
    (x, if names.contains x then { cap with regime := .consumed } else cap)

def snapshots (c : Context) (fn : Ast.FnDecl) : Res Snapshots := do
  let mut vars := []
  for (x, t) in fn.params do
    if x == "result" || (vars.lookup x).isSome then throw "invalid runtime binder"
    vars := (x, ← runtimeTy c t) :: vars
  let rails := fn.rail.cap.splitOn "->"
  unless rails.length <= 2 do throw "invalid capability boundary"
  let entry ← parseCaps c (rails.headD []) []
  let mut exitCaps := entry
  if let some out := rails[1]? then
    let outputs ← match out, entry with
      | [x], [(_, cap)] => do
        if x == "Unit" then pure []
        else pure [(← ident x, cap)]
      | _, _ => parseCaps c out entry
    exitCaps := outputs ++ (consume entry (entry.map Prod.fst)).filter fun (x, _) =>
      (outputs.lookup x).isNone
  return { entry, current := exitCaps, inputs := vars, result := some (← resultTy c fn.results) }

private def runtimeExpr (c : Context) (fs : List Ast.FnDecl) : Ast.Expr → Res Ty
  | .var x => do
    let some t := c.vars.lookup x | throw s!"unknown local {x}"
    return t
  | .lit _ => pure .u64
  | .boolLit _ => pure .bool
  | .str _ => pure (.seq .u8)
  | .get .. => pure .u32
  | .unary "!" _ => pure .bool
  | .unary _ a => runtimeExpr c fs a
  | .bin op a _ =>
    if op == "/" || op == "%" then throw s!"unsupported runtime operator {op}" else
    if ["<", "<=", ">", ">=", "==", "!="].contains op then pure .bool else runtimeExpr c fs a
  | .op n .. => throw s!"unsupported data operation in contract: {n}"
  | .call "write_stdout" _ => pure .u64
  | .call n _ => do
    if let some t := runtimeCast n then return t
    let some fn := fs.find? (·.name == n) | throw s!"unknown runtime call {n}"
    resultTy c fn.results

private def localBinding (c : Context) (fs : List Ast.FnDecl) (b : Ast.Binding)
    (e : Ast.Expr) : Res (String × Ty) := do
  if let some t := b.2 then return (b.1, ← runtimeTy c t)
  return (b.1, ← runtimeExpr c fs e)

private def proofHead : Ast.GhostExpr → Option String
  | .var n => some n
  | .app fn _ => proofHead fn
  | .field obj _ => proofHead obj
  | _ => none

private def annotation (c : Context) (reqLabels : List String) : Ast.Annotation → Res CheckedAnnotation
  | .invariant p => return .invariant (← propExpr c p)
  | .decreases e => do
    let v ← infer 128 c e
    checkTerm c [] v
    unless (← v.ty).numeric do throw "expected numeric measure"
    return .decreases v
  | .unreachable reason => do
    if let .proof e := reason then
      let some n := proofHead e | throw "invalid unreachable justification"
      unless c.globals.proofs.any (·.header.name == n) ||
          (Prelude.lookup n).isSome || reqLabels.contains n do
        throw s!"unresolved unreachable proof {n}"
    return .unreachable reason
  | .requires .. | .ensures .. => throw "requires/ensures only allowed on fn header"

private def scan (fuel : Nat) (c : Context) (fs : List Ast.FnDecl) (reqLabels : List String)
    (path : List Nat) (ss : List Ast.Stmt) (caps : Caps)
    (loopNames : List String := []) (indexArms := false) : Res (Array Site × Caps) := do
  match fuel with
  | 0 => throw "statement nesting limit"
  | f+1 =>
    let mut ctx := c
    let mut live := caps
    let mut sites := #[]
    for (.node cmd rail body, i) in ss.zipIdx do
      let here := path ++ [i]
      let mut localCtx := ctx
      let mut localCaps := live
      let mut innerLoop := loopNames
      match cmd with
      | .bind [b] e => ctx := { ctx with vars := (← localBinding ctx fs b e) :: ctx.vars }
      | .loop args =>
        innerLoop := args.map (·.1.1)
        for (b, e) in args do
          localCtx := { localCtx with vars := (← localBinding ctx fs b e) :: localCtx.vars }
      | .next args => Ast.checkContinue loopNames args
      | .inspect (.call "check_index" [_, .var p]) => discard <| Ast.indexMatch p body
      | .arm "Some" [] [(p,_)] =>
        if indexArms then
          localCtx := { localCtx with vars := (p, .u64) :: localCtx.vars }
        else if let [_, ",", m] := rail.cap then
          localCaps := (m, ⟨.unique, .seq .u32, p⟩) :: live
          localCtx := { localCtx with vars := (p, .data ("Slice@" ++ p) [.u32]) :: localCtx.vars }
      | .eval (.call n _) =>
        if n == "free" || n.startsWith "free_" then live := consume live rail.cap
      | _ => pure ()
      let some s := ctx.snapshots | throw "missing function entry"
      localCtx := { localCtx with snapshots := some { s with current := localCaps } }
      for ann in rail.spec do
        match cmd, ann with
        | .arm "None" [] [], .unreachable _ => unless indexArms do throw "expected check_index arm"
        | .otherwise, .unreachable _ | .loop _, .invariant _ | .loop _, .decreases _ => pure ()
        | _, _ => throw "misplaced annotation"
        sites := sites.push (Site.mk here localCtx.vars localCaps (← annotation localCtx reqLabels ann))
      if !body.isEmpty then
        let (nested, after) ← scan f localCtx fs reqLabels here body localCaps innerLoop
          (cmd matches .inspect (.call "check_index" [_, .var _]))
        sites := sites ++ nested
        for (x, cap) in after do
          if cap.regime == .consumed then live := consume live [x]
    return (sites, live)

private partial def annotated : Ast.Stmt → Bool
  | .node _ r body => !r.spec.isEmpty || body.any annotated

/-- With no function obligations the LIR verifier checks the entire data
    module. Never suppress a precondition at a call or an annotated site. -/
def lirOnly (m : Ast.Module) : Bool :=
  m.isData && m.funcs.all fun f => f.rail.spec.isEmpty && !f.body.any annotated

def checkFunc (c : Context) (fs : List Ast.FnDecl) (fn : Ast.FnDecl) : Res CheckedFunc := do
  let s ← snapshots c fn
  let k := fn.contract
  let reqLabels := k.requires.filterMap Prod.fst
  let pre := { c with vars := s.inputs,
                      snapshots := some { s with current := s.entry, result := none, atEntry := true } }
  let loopCtx := { c with vars := s.inputs,
                          snapshots := some { s with current := s.entry, result := none, allowOld := true } }
  let (sites, live) ← scan 128 loopCtx fs reqLabels [] fn.body s.entry
  let mut exitCaps := s.current
  for (x, cap) in live do
    if cap.regime == .consumed then exitCaps := consume exitCaps [x]
  let post := { s with current := exitCaps, allowOld := true }
  let (req, ens) ← contract pre { c with vars := s.inputs, snapshots := some post } k
  return ⟨fn.name, post, req, ens, sites.toList⟩

end LambekLang.PSTT.Check
