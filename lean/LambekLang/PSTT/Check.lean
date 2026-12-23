import LambekLang.PSTT.CheckRules
import LambekLang.PSTT.CheckContracts
import LambekLang.PSTT.Prelude

namespace LambekLang.PSTT.Check

structure Audit where
  floor : PolicyFloor := .none
  pending : Bool := false
deriving Inhabited

def Audit.join (a b : Audit) : Audit := ⟨a.floor.join b.floor, a.pending || b.pending⟩

def expect (c : Context) (p : CoreProofTerm) (goal : Term) : Res Unit := do
  defEq c (← conclusion p) goal

def checkEquality (c : Context) (goal : Term) (r : Rule) (ps : List CoreProofTerm) :
    Res Audit := do
  match r, ps with
  | .eqRefl, [] =>
    let (a, b) ← sides c "==" goal
    defEq c a b
  | .ifPos cond a b, [h] | .ifNeg cond a b, [h] =>
    let e := Term.prim "if" (.val (← a.ty)) [cond, a, b]
    checkTerm c [] e
    let pos := r matches .ifPos ..
    expect c h (if pos then cond else neg cond)
    defEq c goal (eqn e (if pos then a else b))
  | .eqSymm, [h] =>
    let (a, b) ← sides c "==" (← conclusion h)
    defEq c goal (eqn b a)
  | .eqTrans, [h, k] | .trans, [h, k] =>
    if r matches .eqTrans then
      discard <| sides c "==" (← conclusion h)
      discard <| sides c "==" (← conclusion k)
    defEq c goal (← combine c (← conclusion h) (← conclusion k))
  | .eqSubst rev, [h, k] =>
    discard <| sides c "==" (← conclusion h)
    expect c k (← rewrite c goal (← conclusion h) rev)
  | .congrArg fn, [h] =>
    checkTerm c [] fn
    let (a, b) ← sides c "==" (← conclusion h)
    defEq c goal (eqn (← prim c "app" [fn, a]) (← prim c "app" [fn, b]))
  | .subobjExt, [h] | .propExt, [h] | .funExt, [h] =>
    let (rule, target) ← extGoal c goal
    expect c h target
    match r, rule with
    | .subobjExt, .subobjExt => return {}
    | .propExt, .propExt => return { floor := .propext }
    | .funExt, .funExt => return { floor := .constructive }
    | _, _ => throw "incorrect extensionality rule"
  | .quotSound, [h] =>
    let (q, sub, _, a, b) ← quotEndpoints c goal
    expect c h (quotRelProp q sub a b)
    return { floor := .constructive }
  | .quotExact, [h] =>
    let (q, sub, _, a, b) ← quotEndpoints c (← conclusion h)
    defEq c goal (quotRelProp q sub a b)
    return { floor := .propext }
  | _, _ => throw "invalid rule or premise count"
  return {}

def checkLogic (c : Context) (goal : Term) (r : Rule) (ps : List CoreProofTerm) :
    Res Audit := do
  match r, ps with
  | .trueIntro, [] => defEq c goal (truth true)
  | .andIntro, [h, k] =>
    defEq c goal (form "&&" (← conclusion h) (← conclusion k))
  | .andLeft, [h] | .andRight, [h] =>
    let (a, b) ← sides c "&&" (← conclusion h)
    defEq c goal (if r matches .andLeft then a else b)
  | .orInl, [h] | .orInr, [h] =>
    let (a, b) ← sides c "||" goal
    expect c h (if r matches .orInl then a else b)
  | .orElim, [h, l, r] =>
    let (a, b) ← sides c "||" (← conclusion h)
    expect c l (form "->" a goal)
    expect c r (form "->" b goal)
  | .exIntro w, [h] =>
    checkTerm c [] w
    let .mk (.quant false t) _ [b] ← reduce c 128 goal | throw "expected Exists"
    w.require (.val t)
    expect c h (Term.openAt w 0 b)
  | .exElim, [h, k] =>
    let .mk (.quant false t) _ [b] ← reduce c 128 (← conclusion h) | throw "expected Exists"
    expect c k (quant true t (form "->" b goal))
  | .iffIntro, [h, k] =>
    let (a, b) ← sides c "<->" goal
    expect c h (form "->" a b)
    expect c k (form "->" b a)
  | .iffMp, [h, k] | .iffMpr, [h, k] =>
    let (a, b) ← sides c "<->" (← conclusion h)
    if r matches .iffMp then expect c k a; defEq c goal b
    else expect c k b; defEq c goal a
  | .app (some arg), [h] =>
    checkTerm c [] arg
    let .mk (.quant true t) _ [b] ← reduce c 128 (← conclusion h) | throw "expected forall"
    arg.require (.val t)
    defEq c goal (Term.openAt arg 0 b)
  | .app none, [h, k] =>
    let (a, b) ← sides c "->" (← conclusion h)
    expect c k a
    defEq c goal b
  | .decIf cond, [l, r] =>
    formula c cond
    checkCond c cond
    expect c l (form "->" cond goal)
    expect c r (form "->" (neg cond) goal)
  | .boolCases e, _ | .optCases e, _ | .listCases e, _ | .enumCases e, _ =>
    checkTerm c [] e
    let t ← e.ty
    match r, t with
    | .boolCases _, .bool | .optCases _, .opt _ | .listCases _, .seq _ | .enumCases _, .data .. => pure ()
    | _, _ => throw "wrong recursor"
    let cs ← constructors c t
    unless cs.length == ps.length do throw "incomplete match"
    for (name, _) in cs, branch in ps do expect c branch (← caseGoal c goal e name)
  | .quotInd e, [h] =>
    checkTerm c [] e
    expect c h (← quotCaseGoal c goal e)
  | _, _ => return ← checkEquality c goal r ps
  return {}

def checkLeaf (c : Context) (p : Term) (r : Rule) (ps : List CoreProofTerm) : Res Audit := do
  match r, ps with
  | .subobjProp a, [] =>
    checkTerm c [] a
    defEq c p (← subobjProp c a)
    return { floor := termFloor c a }
  | .var x, [] =>
    let some q := c.facts.lookup x | throw s!"unknown hypothesis {x}"
    defEq c p q
  | .lemmaRef x ts, [] =>
    let some d := c.globals.proofs.find? (·.header.name == x) | throw "unknown theorem"
    let s ← typeArgs c d.header ts
    defEq c p (d.statement.inst s [])
    return ⟨d.floor, d.pending⟩
  | .preludeRef x ts, [] =>
    let some d := Prelude.lookup x | throw "unknown prelude theorem"
    let s ← typeArgs c d.header ts
    defEq c p (d.statement.inst s [])
  | .byDecide, [] => decideGoal c p
  | .byAutoPlaceholder, [] => return { pending := true }
  | .unfoldDef n, [k] =>
    unless p.calls n && c.globals.specs.any (·.header.name == n) do throw "definition absent from goal"
    expect c k (← reduce c 128 p)
  | _, _ => return ← checkLogic c p r ps
  return {}

/-- Replay under a lexical context. Only an explicit external declaration can
    authorize a foreign reference, and only at the root of that declaration. -/
def replay (fuel : Nat) (c : Context) (term : CoreProofTerm)
    (external : Option (Ast.Prover × String) := none) : Res Audit := do
  match fuel with
  | 0 => throw "proof nesting limit"
  | f+1 =>
    let .node g r ps := term
    let goalFloor ← match g with
      | .value t => checkTy c t; pure PolicyFloor.none
      | .proves p => formula c p; pure (termFloor c p)
    if let some target := external then
      let .externRef prover symbol := r | throw "expected external proof"
      unless ps.isEmpty && !symbol.isEmpty && target == (prover, symbol) && (g matches .proves _) do
        throw "external reference mismatch"
      return { floor := .std, pending := true }
    if let .falseElim := r then
      let [h] := ps | throw "False elimination needs one premise"
      expect c h (truth false)
      return ({ floor := goalFloor } : Audit).join (← replay f c h)
    let .proves p := g | throw "only False can eliminate into Type or LargeType"
    let a ← match r, ps with
      | .lam x, [k] =>
        let (ctx, q) ← intro c p x
        expect ctx k q
        replay f ctx k
      | .letIn x, [h, k] =>
        let a ← replay f c h
        let ctx ← c.assume x (← conclusion h)
        expect ctx k p
        return ({ floor := goalFloor } : Audit).join (a.join (← replay f ctx k))
      | .natRec x ys, [l, h] | .listRec x ys, [l, h] =>
        let plan ← recursion c p x ys
        unless (r matches .natRec ..) == (plan.rule matches .natRec ..) do throw "wrong induction rule"
        expect plan.ctx l plan.base
        expect plan.ctx h plan.step
        return ({ floor := goalFloor } : Audit).join ((← replay f plan.ctx l).join (← replay f plan.ctx h))
      | _, _ =>
        let mut a : Audit := {}
        for k in ps do a := a.join (← replay f c k)
        return ({ floor := goalFloor } : Audit).join (a.join (← checkLeaf c p r ps))
    return ({ floor := goalFloor } : Audit).join a

/-- Pending nodes are typed obligations. Certificate consumers must require
    a closed audit after replacing automation and importing external proofs. -/
def checkProofTerm (c : Context) (term : CoreProofTerm)
    (external : Option (Ast.Prover × String) := none) : Res Audit :=
  replay 512 c term external

def checkClosed (c : Context) (term : CoreProofTerm) : Res PolicyFloor := do
  let a ← checkProofTerm c term
  if a.pending then throw "undischarged proof obligation"
  return a.floor

/-- Irrelevance compares inhabitants of one proposition, never the truth
    values of two different propositions. -/
def proofEq (c : Context) (a b : CoreProofTerm) : Res Unit := do
  discard <| checkClosed c a
  discard <| checkClosed c b
  defEq c (← conclusion a) (← conclusion b)

end LambekLang.PSTT.Check
