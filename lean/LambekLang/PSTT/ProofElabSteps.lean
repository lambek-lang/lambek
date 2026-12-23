import LambekLang.PSTT.ProofElabJust

namespace LambekLang.PSTT.ProofElab
open Check
open Ast (GhostExpr ProofStep Pattern)

abbrev Arms := List (List Pattern × List ProofStep)
abbrev Binders := List (String × Term)

def introduce (c : Context) (p : Term) (xs : List String) : Res (Context × Term × Binders) := do
  let mut ctx := c
  let mut q := p
  let mut stack := []
  for x in xs do
    let name := if x == "_" then "#anon" ++ toString (ctx.vars.length + ctx.facts.length) else x
    stack := (name, q) :: stack
    (ctx, q) ← intro ctx q name
  return (ctx, q, stack)

def wrapLams (stack : Binders) (body : CoreProofTerm) : CoreProofTerm := Id.run do
  let mut p := body
  for (x, q) in stack do p := prove q (.lam x) [p]
  return p

def asType : GhostExpr → Res Ast.GhostTy
  | .var n => return .named n []
  | .binary "->" a b => return .arrow (← asType a) (← asType b)
  | .binary "*" a b => return .prod (← asType a) (← asType b)
  | .index (.var n) a => return .named n [← asType a]
  | _ => throw "expected a type in forall introduction"

def patternVars (ps : List Pattern) : Res (List String) := do
  let mut xs := #[]
  for p in ps do
    match p with
    | .ctor n [] => xs := xs.push n
    | _ => throw "expected constructor field binder"
  return xs.toList

def ctorName : String → String
  | "Nil" | "empty" => "nil" | "Cons" => "cons"
  | "some" => "Some" | "none" => "None"
  | "inl" | "left" => "Left" | "inr" | "right" => "Right"
  | x => x

structure Branch where
  goal : Term
  names : List String
  body : List ProofStep

structure Cases where
  rule : Rule
  major : List CoreProofTerm
  branches : List Branch

def casePlan (c : Context) (g : Term) (a : GhostExpr) (rest : List GhostExpr)
    (arms : Arms) : Res Cases := do
  let mut goals := #[]
  let mut major := []
  let mut rule := Rule.orElim
  let mut isQuot := false
  let isFact := match a with
    | .var x | .app (.var x) _ =>
      (c.facts.lookup x).isSome || c.globals.proofs.any (·.header.name == x)
    | _ => false
  if isFact then
    let h ← reference 128 c a
    let (l, r) ← sides c "||" (← conclusion h)
    major := [h]
    goals := #[("Left", 1, form "->" l g), ("Right", 1, form "->" r g)]
  else
    let scrut ← infer 128 c a
    let t ← scrut.ty
    match t with
    | .quot .. =>
      isQuot := true
      rule := .quotInd scrut
      goals := #[("#quot", 1, ← quotCaseGoal c g scrut)]
    | _ =>
      rule ← match t with
        | .bool => pure (.boolCases scrut)
        | .opt _ => pure (.optCases scrut)
        | .seq _ => pure (.listCases scrut)
        | .data .. => pure (.enumCases scrut)
        | _ => throw "unsupported match type"
      for (n, ts) in ← constructors c t do
        goals := goals.push (n, ts.length, ← caseGoal c g scrut n)
  let mut branches := #[]
  let mut count := 0
  for (n, arity, q) in goals do
    let mut group := #[]
    let mut names := none
    for (ps, body) in arms do
      if ps.length != rest.length + 1 then throw "pattern arity"
      if isQuot then
        let .quot (.ctor x []) :: tail := ps | throw "expected [representative] pattern"
        if names.isSome && names != some [x] then throw "inconsistent quotient binder"
        names := some [x]
        group := group.push (tail, body)
        count := count + 1
      else
        let .ctor name args :: tail := ps | throw "expected constructor pattern"
        if n == name || n == ctorName name then
          let xs ← patternVars args
          if arity != xs.length || (names.isSome && names != some xs) then
            throw "inconsistent constructor field binders"
          names := some xs
          group := group.push (tail, body)
          count := count + 1
    let some xs := names | throw s!"missing case {n}"
    if rest.isEmpty then
      let [(_, body)] := group.toList | throw "duplicate case"
      branches := branches.push (Branch.mk q xs body)
    else branches := branches.push ⟨q, xs, [.cases rest group.toList]⟩
  unless count == arms.length do throw "unexpected case"
  return ⟨rule, major, branches.toList⟩

def inductionPlan (c : Context) (p : Term) (x : String) (ys : List String) (arms : Arms) :
    Res (Context × Cases) := do
  let plan ← recursion c p x ys
  let nat := plan.fields == 1
  let mut base := none
  let mut step := none
  for (ps, body) in arms do
    match ps with
    | [.lit 0] => if nat then base := some body
    | [.ctor n args] =>
      if !nat && ctorName n == "nil" && args.isEmpty then base := some body
      if (nat && n == "succ") || (!nat && ctorName n == "cons") then
        let xs ← patternVars args
        unless xs.length == plan.fields + 1 do throw "invalid induction binders"
        step := some (xs, body)
    | _ => throw "invalid induction pattern"
  let some b := base | throw "missing base"
  let some (xs, s) := step | throw "missing step"
  unless arms.length == 2 do throw "unexpected induction arm"
  return (plan.ctx, ⟨plan.rule, [], [⟨plan.base, ys, b⟩, ⟨plan.step, xs ++ ys, s⟩]⟩)

def branchPlan (c : Context) (g : Term) (step : ProofStep) : Res (Context × Cases) := do
  match step with
  | .induction x ys arms => inductionPlan c g x ys arms
  | .cases (a :: rest) arms => return (c, ← casePlan c g a rest arms)
  | .casesIf h e l r =>
    let cond := asCondition (← infer 128 c e)
    checkCond c cond
    let xs := [h.getD "_"]
    return (c, ⟨.decIf cond, [], [⟨form "->" cond g, xs, l⟩, ⟨form "->" (neg cond) g, xs, r⟩]⟩)
  | .split l r =>
    let (op, a, b) ← relation c g
    if op == "<->" then
      return (c, ⟨.iffIntro, [], [⟨form "->" a b, [], l⟩, ⟨form "->" b a, [], r⟩]⟩)
    unless op == "&&" do throw "expected conjunction"
    return (c, ⟨.andIntro, [], [⟨a, [], l⟩, ⟨b, [], r⟩]⟩)
  | _ => throw "invalid branching step"

private def steps (fuel : Nat) (c : Context) (g : Term) (ss : List ProofStep) :
    Res CoreProofTerm := do
  match fuel, ss with
  | 0, _ => throw "proof nesting limit"
  | _, [] => throw "missing conclusion"
  | f+1, s :: tail =>
    match s with
    | .assert e =>
      let name := "#assert" ++ toString c.facts.length
      steps f c g (.haveFact name e .auto :: tail)
    | .haveFact x e j =>
      let p ← propExpr c e
      let h ← justify c p j
      let k ← steps f (← c.assume x p) g tail
      return prove g (.letIn x) [h, k]
    | .assume x e =>
      let (ctx, q) ← intro c g x
      if let some t := ctx.vars.lookup x then
        unless (← resolveTy c (← asType e)) == t do throw "assumption type mismatch"
      else
        let some fact := ctx.facts.lookup x | throw "missing premise"
        defEq c fact (← propExpr c e)
      return prove g (.lam x) [← steps f ctx q tail]
    | .obtain [x, h] e =>
      let major ← reference 128 c e
      let .mk (.quant false t) _ [b] ← reduce c 128 (← conclusion major) | throw "expected Exists"
      let (ctx, q, stack) ← introduce c (quant true t (form "->" b g)) [x, h]
      return prove g .exElim [major, wrapLams stack (← steps f ctx q tail)]
    | .obtain .. => throw "expected witness and hypothesis"
    | _ =>
      unless tail.isEmpty do throw "steps after conclusion"
      match s with
      | .showGoal e j =>
        let q ← match e, ← reduce c 128 g with
          | .binary "==" a b, .mk (.prim "==") _ [x, _] => do
            let lhs ← infer 128 c a (some x.kind)
            let rhs ← infer 128 c b (some x.kind)
            prim c "==" [lhs, rhs]
          | _, _ => propExpr c e
        defEq c g q
        justify c q j
      | .calc a links =>
        let k ← calculation c a links
        expect c k g
        return k
      | _ =>
        let (ctx, plan) ← branchPlan c g s
        let mut ps := plan.major.toArray
        for br in plan.branches do
          let (localCtx, q, stack) ← introduce ctx br.goal br.names
          ps := ps.push (wrapLams stack (← steps f localCtx q br.body))
        return prove g plan.rule ps.toList

def elaborate (c : Context) (goal : Term) (body : List ProofStep) :
    Res (CoreProofTerm × Audit) := do
  formula c goal
  let k ← steps 256 c goal body
  expect c k goal
  return (k, ← checkProofTerm c k)

end LambekLang.PSTT.ProofElab
