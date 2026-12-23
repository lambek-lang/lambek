import LambekLang.PSTT.Check

namespace LambekLang.PSTT.ProofElab
open Check
open Ast (GhostExpr Justification)

private def inferPoly (c : Context) (h : Ast.GhostHeader) (params : List Ty)
    (args : List GhostExpr) : Res (Params × List Ty) := do
  let mut s := []
  if !h.typeParams.isEmpty then
    for t in params, e in args do
      let v ← infer 128 c e ((fixedType s t).map Kind.val)
      s ← specialize s t (← v.ty)
  let ts ← orderedArgs h s
  discard <| typeArgs c h ts
  return (s, ts)

private def collectForallTys : Term → List Ty
  | .mk (.quant true t) _ [b] => t :: collectForallTys b
  | _ => []

def theoremRef (c : Context) (name : String) (args : List GhostExpr) : Res CoreProofTerm := do
  if let some p := c.facts.lookup name then return prove p (.var name)
  if let some d := c.globals.proofs.find? (·.header.name == name) then
    let (s, ts) ← inferPoly c d.header (d.params.map Prod.snd) args
    return prove (d.statement.inst s []) (.lemmaRef name ts)
  if let some d := Prelude.lookup name then
    let (s, ts) ← inferPoly c d.header (collectForallTys d.statement) args
    return prove (d.statement.inst s []) (.preludeRef name ts)
  throw s!"unknown proof {name}"

def reference (fuel : Nat) (c : Context) (e : GhostExpr) : Res CoreProofTerm := do
  match fuel with
  | 0 => throw "proof reference nesting limit"
  | f+1 =>
    match e with
    | .var n => theoremRef c n []
    | .field obj "prop" =>
      let a ← infer 128 c obj
      return prove (← subobjProp c a) (.subobjProp a)
    | .field obj side =>
      let h ← reference f c obj
      let (a, b) ← sides c "&&" (← conclusion h)
      if side == "left" then return prove a .andLeft [h]
      if side == "right" then return prove b .andRight [h]
      throw "unknown projection"
    | .app fn args =>
      let mut h ← match fn with
        | .var n => theoremRef c n args
        | _ => reference f c fn
      for a in args do
        match ← reduce c 128 (← conclusion h) with
        | .mk (.quant true t) _ [b] =>
          let v ← infer 128 c a (some (.val t))
          h := prove (Term.openAt v 0 b) (.app (some v)) [h]
        | .mk (.prim "->") _ [p, q] =>
          let k ← reference f c a
          expect c k p
          h := prove q (.app none) [h, k]
        | _ => throw "too many proof arguments"
      return h
    | _ => throw "expected a proof reference"

def finish (c : Context) (p : Term) (defer : Bool := false) : Res CoreProofTerm := do
  let q ← reduce c 128 p
  if q == truth true then return prove p .trueIntro
  if let .mk (.prim "==") _ [a, b] := q then
    if a == b then return prove p .eqRefl
  for (x, r) in c.facts do
    if (← reduce c 128 r) == q then return prove p (.var x)
  if defer then return prove p .byAutoPlaceholder
  throw "goal did not close by conversion or assumption"

def extProof (c : Context) (p : Term) (pf : Option GhostExpr) : Res CoreProofTerm := do
  if let some e := pf then
    if let .ok _ := quotEndpoints c p then
      let (q, sub, _, a, b) ← quotEndpoints c p
      let h ← reference 128 c e
      expect c h (quotRelProp q sub a b)
      return prove p .quotSound [h]
  let (r, q) ← extGoal c p
  if let some e := pf then return prove p r [← reference 128 c e]
  for (x, fact) in c.facts do
    if (← reduce c 128 fact) == (← reduce c 128 q) then
      return prove p r [prove fact (.var x)]
  if let .mk (.prim "<->") _ [a, b] := q then
    if a == b then
      let h := prove (form "->" a a) (.lam "#id") [prove a (.var "#id")]
      return prove p r [prove q .iffIntro [h, h]]
  if let .mk (.quant true _) _ _ := q then
    let (ctx, goal) ← intro c q "#ext"
    return prove p r [prove q (.lam "#ext") [← finish ctx goal true]]
  return prove p r [← finish c q true]

def rewrites (c : Context) (p : Term) (rules : List (Bool × GhostExpr)) :
    Res CoreProofTerm := do
  let mut q := p
  let mut frames := #[]
  for (rev, e) in rules do
    let h ← reference 128 c e
    let fact ← conclusion h
    let (op, _, _) ← relation c fact
    let r := if op == "<->" then (if rev then Rule.iffMp else .iffMpr) else .eqSubst rev
    frames := frames.push (q, r, h)
    q ← rewrite c q fact rev
  let mut k ← finish c q
  for (goal, r, h) in frames.reverse do k := prove goal r [h, k]
  return k

def justify (c : Context) (goal : Term) (j : Justification) : Res CoreProofTerm := do
  match j with
  | .exact (.app (.field (.var "Exists") "intro") [a, pf]) =>
    let .mk (.quant false t) _ [b] ← reduce c 128 goal | throw "expected Exists"
    let v ← infer 128 c a (some (.val t))
    let p := Term.openAt v 0 b
    let h ← match pf with
      | .var "decide" => pure (prove p .byDecide)
      | .var "auto" => finish c p true
      | _ => reference 128 c pf
    return prove goal (.exIntro v) [h]
  | .exact (.app (.field (.var "Quotient") "sound") [e]) =>
    let (q, sub, _, a, b) ← quotEndpoints c goal
    let h ← reference 128 c e
    expect c h (quotRelProp q sub a b)
    return prove goal .quotSound [h]
  | .exact (.app (.field (.var "Quotient") "exact") [e]) =>
    let h ← reference 128 c e
    let (q, sub, _, a, b) ← quotEndpoints c (← conclusion h)
    defEq c goal (quotRelProp q sub a b)
    return prove goal .quotExact [h]
  | .exact (.app (.field (.var "Quotient") "induction") [scrutE, .lam [x] bodyE]) =>
    let scrut ← infer 128 c scrutE
    let qGoal ← quotCaseGoal c goal scrut
    let (ctx, bodyGoal) ← intro c qGoal x
    let bodyPf ← reference 128 ctx bodyE
    expect ctx bodyPf bodyGoal
    return prove goal (.quotInd scrut) [prove qGoal (.lam x) [bodyPf]]
  | .exact e =>
    let h ← reference 128 c e
    let q ← reduce c 128 (← conclusion h)
    if q == truth false && goal != q then return prove goal .falseElim [h]
    expect c h goal
    return h
  | .refl => return prove goal .eqRefl
  | .symm e => return prove goal .eqSymm [← reference 128 c e]
  | .unfold n => return prove goal (.unfoldDef n) [← finish c (← reduce c 128 goal)]
  | .rw rs => rewrites c goal rs
  | .ext pf => extProof c goal pf
  | .auto => return ← finish c goal true
  | .decide => return prove goal .byDecide

def calculation (c : Context) (lhs : GhostExpr)
    (links : List (String × GhostExpr × Justification)) : Res CoreProofTerm := do
  let mut a := lhs
  let mut chain := none
  for (op, b, j) in links do
    unless ["==", "<", "<=", "->", "<->"].contains op do throw "invalid chain operator"
    let q ← propExpr c (.binary op a b)
    let k ← justify c q j
    if let some h := chain then
      let p ← conclusion h
      let r := if op == "==" && (← relation c p).1 == "==" then Rule.eqTrans else .trans
      chain := some (prove (← combine c p q) r [h, k])
    else chain := some k
    a := b
  let some h := chain | throw "empty chain"
  return h

end LambekLang.PSTT.ProofElab
