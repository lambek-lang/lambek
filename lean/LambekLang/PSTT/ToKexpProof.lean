import LambekLang.PSTT.ToKexpTerm

namespace LambekLang.PSTT.ToKexp
open Lean Check

private def prelude (e : Env) (n : String) (ts : List Ty) : Res E := do
  let some d := Prelude.lookup n | throw "unknown prelude entry"
  let name := d.leanName.toName
  if n.startsWith "Seq.index_set_" then
    let .mk (.quant true (.seq a)) _ _ := d.statement | throw "invalid scalar specialization"
    let u := ty e a
    let args := [localVar "xs",localVar "i"] ++ (if n.startsWith "Seq.index_set_ne_" then
      [localVar "j"] else []) ++ [localVar "v"]
    let doms := ty e (.seq a) :: List.replicate (args.length - 2) (c `Nat) ++ [u]
    let app := mkAppN (zero name) ((u :: args) ++ [defaultVal e a]).toArray
    return (args.zip doms).foldr (fun (x,t) b => lam x t b) app
  return if ts.isEmpty then c name else mkAppN (zero name) (ts.map (ty e)).toArray

private def pair (e : Env) (op : String) (p : Term) : Res (E × E) := do
  let (a,b) ← sides e.ctx op p
  return (← term e a, ← term e b)

private def equality (e : Env) (p : Term) : Res (E × E × E) := do
  let (a,b) ← sides e.ctx "==" p
  return (ty e (← a.ty), ← term e a, ← term e b)

private def motive (e : Env) (x p : Term) : Res E := do
  return mkLambda .anonymous .default (ty e (← x.ty)) (← term e (Term.replace x none 0 p))

private def existsPred (e : Env) (p : Term) : Res (E × E) := do
  let .mk (.quant false t) _ [b] ← reduce e.ctx 128 p | throw "expected existential"
  return (ty e t,mkLambda .anonymous .default (ty e t) (← term e b))

private def ordered (e : Env) (r s : String) (t : Ty) (a b d h k : E) : E := Id.run do
  let first := r == "<"
  let last := s == "<"
  let x := magnitude e t a
  let y := magnitude e t b
  let z := magnitude e t d
  if !signed t && t != .int then
    let n := if first then (if last then `Nat.lt_trans else `Nat.lt_of_lt_of_le)
      else (if last then `Nat.lt_of_le_of_lt else `Nat.le_trans)
    return mkApp5 (c n) x y z h k
  let n := if first then (if last then ``Support.ltTrans else ``Support.ltLe)
    else (if last then ``Support.leLt else ``Support.leTrans)
  -- Signed word order is equality of the Int comparison bit to true.
  let reflect := fun lt a b v =>
    let p := order e .int lt a b false
    mkApp3 (c `of_decide_eq_true) p (order e .int lt a b true) v
  if t == .int then return mkApp5 (c n) x y z h k
  let result := mkApp5 (c n) x y z (reflect r x y h) (reflect s y z k)
  let op := if first || last then "<" else "<="
  return mkApp3 (c `decide_eq_true) (order e .int op x z false) (order e .int op x z true) result

private def chain (e : Env) (p q : Term) (h k : E) : Res E := do
  let (r,x,y) ← relation e.ctx p
  let (s,_,z) ← relation e.ctx q
  let a ← term e x
  let b ← term e y
  let d ← term e z
  if r == "==" || s == "==" then
    let u := ty e (← y.ty)
    if r == s then return mkApp6 (one `Eq.trans) u a b d h k
    -- Abstract just the middle endpoint, even if both endpoints coincide.
    let v := Term.mk (.bound 0) y.kind []
    let body ← if r == "==" then prim e.ctx s [v,z] else prim e.ctx r [x,v]
    let m := mkLambda .anonymous .default u (← term e body)
    if r == "==" then
      return mkApp6 (one `Eq.subst) u m b a (mkApp4 (one `Eq.symm) u a b h) k
    return mkApp6 (one `Eq.subst) u m b d k h
  if r == "<" || r == "<=" then return ordered e r s (← x.ty) a b d h k
  let f := if r == "->" then h else mkApp3 (c `Iff.mp) a b h
  let g := if s == "->" then k else mkApp3 (c `Iff.mp) b d k
  let compose := fun t l m => mkLambda .anonymous .default t (mkApp m (mkApp l (mkBVar 0)))
  let forward := compose a f g
  if r == "->" || s == "->" then return forward
  let back := compose d (mkApp3 (c `Iff.mpr) b d k) (mkApp3 (c `Iff.mpr) a b h)
  return mkApp4 (c `Iff.intro) a d forward back

private def casesProof (e : Env) (p x : Term) (hs : List E) : Res E := do
  let m ← motive e x p
  let a ← term e x
  match ← x.ty with
  | .seq t => return mkAppN (c `List.casesOn [.zero,.zero]) (ty e t :: m :: a :: hs).toArray
  | .opt t => return mkAppN (c `Option.rec [.zero,.zero]) ((ty e t :: m :: hs) ++ [a]).toArray
  | .bool => return mkAppN (zero `Bool.rec) ((m :: hs) ++ [a]).toArray
  | .data n [] =>
    return mkAppN (zero ((declName e n).str "rec")) (extraArgs e n ++ (m :: hs) ++ [a]).toArray
  | _ => throw "invalid cases"

private def inductionProof (e : Env) (p : Term) (x : String) (ys : List String) (l h : E) :
    Res E := do
  let some t := e.ctx.vars.lookup x | throw "missing induction variable"
  let gen ← ys.mapM fun y => do
    let some u := e.ctx.vars.lookup y | throw "missing generalization"
    pure (y,u)
  let m ← motive e (.var x t) (close gen [] p)
  let recFn := match t with
    | .seq u => mkApp (c `List.rec [.zero,.zero]) (ty e u)
    | _ => zero `Nat.rec
  return mkAppN (mkApp4 recFn m l h (localVar x)) (ys.map localVar).toArray

private def step (e : Env) (p : Term) (r : Rule) (ps : List CoreProofTerm) (hs : List E) :
    Res E := do
  let first := match ps with
    | h::_ => conclusion h
    | [] => throw "missing premise"
  match r,hs with
  | .var n,[] => return localVar n
  | .lemmaRef n ts,[] =>
    let some d := e.ctx.globals.proofs.find? (·.header.name == n) | throw "unknown theorem"
    return mkAppN (ref e n) (arguments e d.header ts)
  | .preludeRef n ts,[] => prelude e n ts
  | .app (some a),[h] => return mkApp h (← term e a)
  | .app none,[h,k] => return mkApp h k
  | .unfoldDef _,[h] => return h
  | .eqRefl,[] =>
    let (u,a,_) ← equality e p
    return mkApp2 (one `Eq.refl) u a
  | .eqSymm,[h] =>
    let (u,a,b) ← equality e (← first)
    return mkApp4 (one `Eq.symm) u a b h
  | .eqTrans,[h,k] | .trans,[h,k] =>
    let [_,q] := ps | throw "invalid chain"
    chain e (← first) (← conclusion q) h k
  | .eqSubst rev,[h,k] =>
    let (a,b) ← sides e.ctx "==" (← first)
    let (l,r) := if rev then (b,a) else (a,b)
    let m ← motive e l (← reduce e.ctx 128 p)
    let u := ty e (← l.ty)
    let x ← term e l
    let y ← term e r
    let eq := if rev then h else mkApp4 (one `Eq.symm) u x y h
    return mkApp6 (one `Eq.subst) u m y x eq k
  | .congrArg fn,[h] =>
    let (u,a,b) ← equality e (← first)
    let .arrow _ t ← fn.ty | throw "expected function"
    return mkApp6 (c `congrArg [.one,.one]) u (ty e t) a b (← term e fn) h
  | .ifPos q a b,[h] | .ifNeg q a b,[h] =>
    let n := if r matches .ifPos .. then `LambekKexp.MfInitBase.ite_pos
      else `LambekKexp.MfInitBase.ite_neg
    return mkApp6 (one n) (ty e (← a.ty)) (← term e q) (← decision e q) (← term e a) (← term e b) h
  | .trueIntro,[] => return c `True.intro
  | .andIntro,[h,k] | .iffIntro,[h,k] =>
    let conj := r matches .andIntro
    let (a,b) ← pair e (if conj then "&&" else "<->") p
    return mkApp4 (c (if conj then `And.intro else `Iff.intro)) a b h k
  | .andLeft,[h] | .andRight,[h] =>
    let (a,b) ← pair e "&&" (← first)
    return mkApp3 (c (if r matches .andLeft then `And.left else `And.right)) a b h
  | .orInl,[h] | .orInr,[h] =>
    let (a,b) ← pair e "||" p
    return mkApp3 (c (if r matches .orInl then `Or.inl else `Or.inr)) a b h
  | .orElim,[h,l,k] =>
    let (a,b) ← pair e "||" (← first)
    return mkApp6 (c `Or.elim) a b (← term e p) h l k
  | .exIntro w,[h] =>
    let (u,b) ← existsPred e p
    return mkApp4 (one `Exists.intro) u b (← term e w) h
  | .exElim,[h,k] =>
    let (u,b) ← existsPred e (← first)
    return mkApp5 (one `Exists.elim) u b (← term e p) h k
  | .iffMp,[h,k] | .iffMpr,[h,k] =>
    let (a,b) ← pair e "<->" (← first)
    return mkApp4 (c (if r matches .iffMp then `Iff.mp else `Iff.mpr)) a b h k
  | .propExt,[h] =>
    let (a,b) ← pair e "==" p
    return mkApp3 (c `propext) a b h
  | .funExt,[h] =>
    let (f,g) ← sides e.ctx "==" p
    let .arrow a b ← f.ty | throw "expected arrow"
    return mkApp5 (c ``Support.funExt) (ty e a) (ty e b) (← term e f) (← term e g) h
  | .boolCases x,_ | .optCases x,_ | .listCases x,_ | .enumCases x,_ => casesProof e p x hs
  | .decIf q,[l,h] =>
    return mkApp5 (zero `Decidable.byCases) (← term e q) (← term e p) (← decision e q) l h
  | .byDecide,[] =>
    let q ← term e p
    let d ← decision e p
    let bit := mkApp2 (c `Decidable.decide) q d
    let refl := mkApp2 (one `Eq.refl) (c `Bool) (c `Bool.true)
    let m := mkLambda `b .default (c `Bool) (mkApp2 (c `Bool.Reflects) (mkBVar 0) q)
    return mkApp6 (one `Eq.subst) (c `Bool) m bit (c `Bool.true) refl
      (mkApp2 (c `Decidable.reflects_decide) q d)
  | .byAutoPlaceholder,_ | .externRef ..,_ => throw "unclosed proof"
  | _,_ => throw "invalid rule or arity"

def proof (fuel : Nat) (e : Env) (pf : CoreProofTerm) : Res E := do
  match fuel with
  | 0 => throw "proof nesting limit"
  | f+1 =>
    let .node g r ps := pf
    if let .falseElim := r then
      let [h] := ps | throw "missing contradiction"
      let v ← proof f e h
      match g with
      | .proves p => return mkApp2 (zero `False.elim) (← term e p) v
      | .value t => return mkApp2 (one `False.elim) (ty e t) v
    let .proves p := g | throw "expected proposition"
    match r,ps with
    | .lam x,[k] =>
      let (ctx,_) ← intro e.ctx p x
      let u ← match ctx.vars.lookup x with
        | some t => pure (ty e t)
        | none => do
          let some q := ctx.facts.lookup x | throw "missing assumption"
          term e q
      return lam (localVar x) u (← proof f { e with ctx } k)
    | .letIn x,[h,k] =>
      let q ← conclusion h
      let ctx ← e.ctx.assume x q
      let v ← proof f e h
      let body ← proof f { e with ctx } k
      return .letE .anonymous (← term e q) v (body.abstract #[localVar x]) false
    | .natRec x ys,[l,h] | .listRec x ys,[l,h] =>
      let inner := { e with ctx := (← recursion e.ctx p x ys).ctx }
      inductionProof e p x ys (← proof f inner l) (← proof f inner h)
    | _,_ => step e p r ps (← ps.mapM (proof f e))

end LambekLang.PSTT.ToKexp
