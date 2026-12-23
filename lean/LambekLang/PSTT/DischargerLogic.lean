import LambekLang.PSTT.DischargerRules

namespace LambekLang.PSTT.Discharger

private inductive Step where
  | rewrite (h : Proof)
  | split (p : Term)

private def different (c : Context) (db : DB) (i j : Term) : Option Proof := do
  let p := eqn i j
  if let some h := known c.globals.wordBits db (neg p) then return h
  let q := eqn j i
  let h ← find db (neg q)
  let x := fresh c
  return prove (neg p) (.lam x) [prove (truth false) (.app none)
    [h,prove q .eqSymm [prove p (.var x)]]]

private def readStep (c : Context) (db : DB) (op : String) (xs i v j : Term) :
    Res (Option Step) := do
  let t ← v.ty
  let generic := op == "get?"
  let types := if generic then [t] else []
  let suffix := match t with
    | .nat => "_nat" | .u32 => "_u32" | .u64 => "_u64" | _ => ""
  if !generic && suffix.isEmpty then return none
  let bits := c.globals.wordBits
  if let some same := known bits db (eqn i j) then
    let len := Term.prim "len" (.val .nat) [xs]
    let some h := known bits db (lt i len) | return none
    let name := if generic then "Seq.getElem?_set_eq" else "Seq.index_set_eq" ++ suffix
    let read ← useLemma name [xs,i,v] [h] types
    if i == j then return some (.rewrite read)
    -- Transport only the read index. Global substitution could change xs or v.
    let .mk _ _ [lhs,rhs] ← Check.conclusion read | throw "bad read signature"
    let .mk _ k [updated,_] := lhs | throw "bad read term"
    let access := Term.prim op k [updated,j]
    let body := Term.prim op k [updated,.mk (.bound 0) (.val .nat) []]
    let fn := Term.mk (.lam .nat) (.val (.arrow .nat (← lhs.ty))) [body]
    let atIndex := prove (eqn lhs access) (.congrArg fn) [same]
    return some (.rewrite (prove (eqn access rhs) .eqTrans
      [prove (eqn access lhs) .eqSymm [atIndex],read]))
  if let some h := different c db i j then
    let name := if generic then "Seq.getElem?_set_ne" else "Seq.index_set_ne" ++ suffix
    return some (.rewrite (← useLemma name [xs,i,j,v] [h] types))
  return some (.split (eqn i j))

private def nextStep (c : Context) (db : DB) (goal : Term) : Res (Option Step) := do
  for e in ← collect #[] goal do
    match e with
    | .mk (.prim "if") (.val _) [p,a,b] =>
      if let some h := known c.globals.wordBits db p then
        return some (.rewrite (prove (eqn e a) (.ifPos p a b) [h]))
      if let some h := known c.globals.wordBits db (neg p) then
        return some (.rewrite (prove (eqn e b) (.ifNeg p a b) [h]))
      return some (.split p)
    | .mk (.prim op) _ [.mk (.prim "set") _ [xs,i,v],j] =>
      if op == "index" || op == "get?" then
        if let some step ← readStep c db op xs i v j then return some step
    | _ => pure ()
  return none

private def immediate (bits : Nat) (db : DB) (p : Term) : Option Proof := do
  if let some h := known bits db p then return h
  for (q,h) in db do
    if let .mk (.prim "==") _ [x,y] := q then
      let target := Term.replace x (some y) 0 p
      if target != p then
        if let some k := find db target then return prove p (.eqSubst false) [h,k]
  if let .mk (.prim "||") _ [a,b] := p then
    if let some h := known bits db a then return prove p .orInl [h]
    if let some h := known bits db b then return prove p .orInr [h]
  none

/-- Structural introductions followed by finite forward closure. A split
    commits to both branches. No branch or instantiation is retried. -/
private def solve (fuel splits : Nat) (c : Context) (goal : Term) : Res Proof := do
  match fuel with
  | 0 => throw "auto depth limit"
  | f+1 =>
    let bits := c.globals.wordBits
    let base ← seed c
    if let some h := immediate bits base goal then return h
    match goal with
    | .mk (.quant false .nat) _ [b] =>
      -- Equality and order endpoints, and their successors, give a finite
      -- set of closed candidates. Only a checked proof introduces Exists.
      for t in (← collect #[lit 0] b) do
        if let .mk (.lit n) (.val .nat) [] := t then
          for v in [t, lit (n+1)] do
            if let some h := known bits base (Term.openAt v 0 b) then
              return prove goal (.exIntro v) [h]
    | .mk (.quant true _) .. | .mk (.prim "->") .. =>
      let x := fresh c
      let (ctx,p) ← Check.intro c goal x
      return prove goal (.lam x) [← solve f splits ctx p]
    | .mk (.prim "&&") _ [a,b] =>
      return prove goal .andIntro [← solve f splits c a,← solve f splits c b]
    | .mk (.prim "<->") _ [a,b] =>
      return prove goal .iffIntro [← solve f splits c (imp a b),← solve f splits c (imp b a)]
    | _ => pure ()
    let db ← saturate bits base (← terms base goal) goal
    if let some h := immediate bits db goal then return h
    if let some h ← contradiction db then return prove goal .falseElim [h]
    let step ← nextStep c db goal
    if let some (.rewrite h) := step then
      let p ← Check.rewrite c goal (← Check.conclusion h) false
      return prove goal (.eqSubst false) [h,← solve f splits c p]
    if splits == 0 then throw "auto case limit"
    for (p,h) in db do
      if let .mk (.prim "||") _ [a,b] := p then
        if (find db a).isNone && (find db b).isNone then
          return prove goal .orElim [h,← solve f (splits-1) c (imp a goal),
            ← solve f (splits-1) c (imp b goal)]
    let mut cond := none
    if let some (.split p) := step then cond := some p
    if let .mk (.prim "||") _ [a,_] := goal then
      if cond.isNone && decidableFormula a && (find db (neg a)).isNone then cond := some a
    if let some p := cond then
      checkCond c p
      return prove goal (.decIf p) [← solve f (splits-1) c (imp p goal),
        ← solve f (splits-1) c (imp (neg p) goal)]
    throw "auto could not derive the goal"

def closed (c : Context) (h : Proof) : Res Unit := do
  unless (← Check.checkClosed c h) == .none do throw "auto requires policy none"

def dischargeGoal (c : Context) (goal : PropExpr) : Res CoreProofTerm := do
  Check.formula c goal
  let .node _ r ps ← solve 96 6 c (← reduce c 128 goal)
  let h := prove goal r ps
  closed c h
  return h

end LambekLang.PSTT.Discharger
