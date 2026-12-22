import LambekLang.PSTT.QuotExpr

namespace LambekLang.PSTT.Quot
open Lean ToKexp
open Ast (GhostExpr ProofStep Justification)

/-- Recover the relation from the nominal type before reducing its endpoints.
    Checking only the carrier here would conflate distinct setoids. -/
private def endpoints (s : Scope) (eq : E) : Res (E × E × E × E × List E) := do
  let (t,l,r) ← eqParts (← whnf s 128 eq)
  let some d := s.families.find? (fun q => t.isAppOf (s.sym q.header.name))
    | throw "expected quotient equality"
  let ts := t.getAppArgs
  let x ← whnf s 128 l
  let y ← whnf s 128 r
  unless x.isAppOfArity `Quot.mk 3 && y.isAppOfArity `Quot.mk 3 do
    throw "quotient equality needs representatives"
  let rel := (mkAppN d.relation ts).headBeta
  expect s x.appFn!.appArg! rel
  expect s y.appFn!.appArg! rel
  return (x.getAppArgs[0]!,rel,x.appArg!,y.appArg!,d.laws.map fun h => (mkAppN h ts).headBeta)

private def permLemma (s : Scope) (xs ys : GhostExpr) (rest : List GhostExpr) (p : E) :
    Res E := do
  let a ← expr 128 s xs
  let .seq t ← a.ty | throw "expected sequence"
  let b ← expr 128 s ys (some a.kind)
  let u := s.typeOf t
  let r := mkApp (zero `List.Perm) u
  let app := mkApp (zero `List.append) u
  match rest with
  | [] =>
    expect s p (mkApp2 r (mkApp2 app a.code b.code) (mkApp2 app b.code a.code))
    return mkApp3 (c ``commute) u a.code b.code
  | [zs,ws,.var h,.var k] =>
    let z ← expr 128 s zs (some a.kind)
    let w ← expr 128 s ws (some a.kind)
    let some ph := s.facts.lookup h | throw "missing first permutation"
    let some pk := s.facts.lookup k | throw "missing second permutation"
    expect s ph (mkApp2 r a.code b.code)
    expect s pk (mkApp2 r z.code w.code)
    expect s p (mkApp2 r (mkApp2 app a.code z.code) (mkApp2 app b.code w.code))
    return mkApp7 (zero `List.Perm.append) u a.code b.code z.code w.code (localVar h) (localVar k)
  | _ => throw "invalid permutation arguments"

private def reference (s : Scope) (n : String) (args : List GhostExpr) (p : E) : Res E := do
  let some d := s.find n | throw s!"unknown proof {n}"
  unless d.theoremDecl do throw "expected theorem"
  let mut h := c d.name
  let mut t := d.type
  for x in s.tvars do
    if !t.isForall || t.bindingDomain! != mkSort .one then break
    h := mkApp h (tv x)
    t := t.bindingBody!.instantiate1 (tv x)
  for a in args do
    unless t.isForall do throw "too many proof arguments"
    let dom := t.bindingDomain!
    let v ← (show Res E from do
      if let .var k := a then
        if let some fact := s.facts.lookup k then
          expect s fact dom
          return localVar k
      let x ← expr 128 s a
      expect s (s.typeOf (← x.ty)) dom
      return x.code)
    h := mkApp h v
    t := t.bindingBody!.instantiate1 v
  expect s t p
  return h

def proofExpr (fuel : Nat) (s : Scope) (p : E) (e : GhostExpr) : Res E := do
  match fuel with
  | 0 => throw "proof nesting limit"
  | f+1 =>
    match e with
    | .var n =>
      if let some h := s.facts.lookup n then
        expect s h p
        return localVar n
      s.witness n p
    | .app (.var "perm_append_comm") [a,b] => permLemma s a b [] p
    | .app (.var "perm_append") [a,b,x,y,h,k] => permLemma s a b [x,y,h,k] p
    | .app (.var "quot_sound") [h] =>
      let (t,r,a,b,_) ← endpoints s p
      let hr ← proofExpr f s (mkApp2 r a b) h
      return mkApp5 (one `Quot.sound) t r a b hr
    | .app (.var "quot_exact") [.var h] =>
      let some eq := s.facts.lookup h | throw "expected equality proof"
      let (t,r,a,b,laws) ← endpoints s eq
      expect s p (mkApp2 r a b)
      return mkAppN (c ``effective) (#[t,r] ++ laws.toArray ++ #[a,b,localVar h])
    | .app (.var "quot_ind") [.var n,.lam [x] body] =>
      let some t := s.vars.lookup n | throw "unknown scrutinee"
      let q ← s.family t
      let motive := lam (localVar n) (s.typeOf t) p
      let goal := mkApp motive (q.mkRep (localVar x))
      let branch ← proofExpr f (← s.bind x q.base) goal.headBeta body
      return mkApp5 (one `Quot.ind) q.carrier q.rel motive
        (lam (localVar x) q.carrier branch) (localVar n)
    | .app (.var n) args => reference s n args p
    | _ => throw "unsupported proof expression"

private def justify (s : Scope) (p : E) (why : Justification) : Res E := do
  match why with
  | .exact h => proofExpr 128 s p h
  | .ext (some h) => proofExpr 128 s p (.app (.var "quot_sound") [h])
  | .symm h =>
    let (t,a,b) ← eqParts (← whnf s 128 p)
    return mkApp4 (one `Eq.symm) t b a (← proofExpr 128 s (equality t b a) h)
  | .refl | .unfold _ =>
    if let .unfold n := why then
      unless s.specs.any (·.header.name == n) && p.getUsedConstants.contains (s.sym n) do
        throw "unfold requires a definition in the goal"
    let (t,a,b) ← eqParts (← whnf s 128 p)
    expect s a b
    return mkApp2 (one `Eq.refl) t a
  | _ => throw "missing or unsupported justification"

private def calcProof (s : Scope) (p : E) (lhs : GhostExpr)
    (links : List (String × GhostExpr × Justification)) : Res E := do
  let (u,a,b) ← eqParts (← whnf s 128 p)
  let x ← expr 128 s lhs
  expect s u (s.typeOf (← x.ty))
  expect s a x.code
  let mut prev := x.code
  let mut proof := none
  for (op,rhs,why) in links do
    unless op == "==" do throw "expected equality link"
    let y ← expr 128 s rhs (some x.kind)
    let h ← justify s (equality u prev y.code) why
    proof := some (match proof with
      | none => h
      | some k => mkApp6 (one `Eq.trans) u x.code prev y.code k h)
    prev := y.code
  expect s prev b
  let some h := proof | throw "empty calculation"
  return h

/-- Each column abstracts its own occurrence in the goal after the previous
    substitutions. Facts outside the match stay in their lexical scope. -/
def steps (fuel : Nat) (s : Scope) (goal : Value) (body : List ProofStep) : Res E := do
  unless goal.kind.isProp do throw "quot_ind requires Prop_s or Prop_l"
  match fuel with
  | 0 => throw "proof nesting limit"
  | f+1 =>
    match body with
    | [.showGoal e why] =>
      let p ← expr 128 s e (some .large)
      expect s goal.code p.code
      justify s p.code why
    | [.calc lhs links] => calcProof s goal.code lhs links
    | [.cases terms [(pats,branch)]] =>
      unless terms.length == pats.length && !terms.isEmpty do throw "quotient match arity"
      let mut ctx := s
      let mut p := goal.code
      let mut frames := []
      for e in terms, pat in pats do
        let .var n := e | throw "expected a quotient variable"
        let some t := s.vars.lookup n | throw "unknown scrutinee"
        let q ← s.family t
        let .quot (.ctor x []) := pat | throw "expected [representative]"
        ctx ← ctx.bind x q.base
        let motive := lam (localVar n) (s.typeOf t) p
        frames := (q,n,x,motive) :: frames
        p := (mkApp motive (q.mkRep (localVar x))).headBeta
      let mut h ← steps f ctx {goal with code := p} branch
      for (q,n,x,motive) in frames do
        h := mkApp5 (one `Quot.ind) q.carrier q.rel motive
          (lam (localVar x) q.carrier h) (localVar n)
      return h
    | _ => throw "expected a closed quotient proof"

end LambekLang.PSTT.Quot
