import LambekLang.PSTT.CheckTerm

namespace LambekLang.PSTT
open Ast (GhostExpr)

/-- Left-to-right matching of declared Set parameters, with no search. -/
def specialize (s : Params) (formal actual : Ty) : Res Params := do
  match formal,actual with
  | .tvar x, t =>
    unless t.sortOf == .set do throw "polymorphism requires a Set"
    if let some prev := s.lookup x then
      unless prev == t do throw "inconsistent type arguments"
      return s
    return (x,t) :: s
  | .seq a,.seq b | .opt a,.opt b => specialize s a b
  | .prod a b,.prod x y | .arrow a b,.arrow x y => specialize (← specialize s a x) b y
  | a,b =>
    unless a == b do throw "argument type mismatch"
    return s

def fixedType (s : Params) : Ty → Option Ty
  | .tvar x => s.lookup x
  | .seq t => return .seq (← fixedType s t)
  | .opt t => return .opt (← fixedType s t)
  | .prod a b => return .prod (← fixedType s a) (← fixedType s b)
  | .arrow a b => return .arrow (← fixedType s a) (← fixedType s b)
  | t => some t

def orderedArgs (h : Ast.GhostHeader) (s : Params) : Res (List Ty) := do
  let mut ts := #[]
  for (x,_) in h.typeParams do
    let some t := s.lookup x | throw s!"cannot infer Set argument {x}"
    ts := ts.push t
  return ts.toList

def asCondition (p : Term) : Term :=
  if p.kind == .val .bool then eqn p (.mk (.ctor "true") (.val .bool) []) else p

def argHint (op : String) (prev : List Term) (expected : Option Kind) : Option Kind := do
  if let [a] := prev then
    if op == "append" then return a.kind
    if ["index","get?","take","drop","slice","set"].contains op then return .val .nat
    if op == "cons" then return .val (.seq (← a.ty.toOption))
  if let [a,_] := prev then
    if op == "slice" then return .val .nat
    if op == "set" then
      let .seq t ← a.ty.toOption | none
      return .val t
  if let some (.val (.seq t)) := expected then
    if op == "cons" then return .val t
    if ["append","take","drop","set","slice"].contains op then return .val (.seq t)
  if let some (.val (.opt t)) := expected then
    if op == "Some" then return .val t
  none

def applyBuiltin (c : Context) (name : String) (es : List Term) (hint : Option Kind) :
    Res Term := do
  let n := if name == "empty" then "nil" else name
  let n := if n == "nat" || n == "toNat" then "Nat" else n
  let mut target := hint
  match n, es with
  | "succ", _ => target := some (.val .nat)
  | "Some", [a] => target := some (.val (.opt (← a.ty)))
  | "cons", [a,_] => target := some (.val (.seq (← a.ty)))
  | _, _ => pure ()
  if let some (.val t) := target then
    if let some cs := (constructors c t).toOption then
      if let some fields := cs.lookup n then
        checkArgs es fields
        return .mk (.ctor n) (.val t) es
  for d in c.globals.enums do
    if let some fields := d.ctors.lookup n then
      checkArgs es fields
      return .mk (.ctor n) (.val (.data d.name [])) es
  prim c n es hint

def infer (fuel : Nat) (c : Context) (e : GhostExpr) (hint : Option Kind := none) :
    Res Term := do
  match fuel with
  | 0 => throw "expression nesting limit"
  | f+1 =>
    let out ← (show Res Term from match e with
      | .lit n => do
        let t := match hint with | some (.val t) => t | _ => Ty.nat
        unless t.numeric do throw "numeric literal at non-numeric type"
        return .mk (.lit n) (.val t) []
      | .var x => do
        if let some t := c.vars.lookup x then
          if let some s := c.snapshots then
            if s.atEntry && (s.inputs.lookup x).isSome then return .mk (.input x) (.val t) []
          return .var x t
        if c.globals.specs.any (·.header.name == x) then return ← infer f c (.app e []) hint
        applyBuiltin c x [] hint
      | .result => do
        let some t := c.snapshots.bind (·.result) | throw "result outside ensures"
        return .var "result" t
      | .old a => do
        let some s := c.snapshots | throw "old outside func"
        unless s.allowOld do throw "old outside postcondition or loop"
        let entry := { s with atEntry := true, result := none, allowOld := false }
        let v ← infer f { c with snapshots := some entry, vars := s.inputs } a hint
        return v
      | .val (.var x) target => do
        let some s := c.snapshots | throw "val outside func"
        let es ← match target with
          | none => pure []
          | some a => do pure [← infer f c a]
        let t ← checkProjection c x s.atEntry false es
        return .mk (.snapshot x s.atEntry false) (.val t) es
      | .put (.var x) => do
        let some s := c.snapshots | throw "put outside func"
        let t ← checkProjection c x s.atEntry true []
        return .mk (.snapshot x s.atEntry true) (.val t) []
      | .val .. | .put .. => throw "expected a capability name"
      | .quot _ => throw "quotient proofs require PSTT.Quot"
      | .quant all x t b => do
        let a ← resolveTy c t
        let body ← infer f (← c.bindVar x a) b (some .large)
        binder (.quant all a) (Term.replace (.var x a) none 0 body)
      | .lam (x::xs) b => do
        let some (.val (.arrow t u)) := hint | throw "lambda requires expected arrow"
        let rest := if xs.isEmpty then b else GhostExpr.lam xs b
        let body ← infer f (← c.bindVar x t) rest (some (.val u))
        binder (.lam t) (Term.replace (.var x t) none 0 body)
      | .lam [] _ => throw "empty lambda"
      | .ite p a b => do
        let cond ← infer f c p
        let yes ← infer f c a hint
        let no ← infer f c b (if yes.kind.isProp then some .large else some yes.kind)
        prim c "if" [asCondition cond,yes,no]
      | .unary op a => do
        let v ← infer f c a hint
        prim c op [v]
      | .binary op a b => do
        let cmp := ["==","!=","<",">","<=",">="].contains op
        let logic := ["->","<->","&&","||"].contains op
        let mut h := if cmp then none else hint
        if ["->","<->"].contains op || (logic && hint.any Kind.isProp) then h := some .large
        if (a matches .lit _ | .lam .. | .var "true" | .var "false") &&
            !(b matches .lit _ | .lam ..) && !logic then
          let y ← infer f c b h
          return ← prim c op [← infer f c a (some y.kind),y]
        let x ← infer f c a h
        let y ← infer f c b (if logic && x.kind.isProp then some .large else some x.kind)
        prim c op [x,y]
      | .field obj n => do applyBuiltin c n [← infer f c obj] hint
      | .index obj idx => do prim c "index" [← infer f c obj,← infer f c idx (some (.val .nat))]
      | .app (.field obj n) args => do
        let mut es := #[← infer f c obj]
        for a in args do es := es.push (← infer f c a (argHint n es.toList hint))
        applyBuiltin c n es.toList hint
      | .app fn args => do
        if let .var n := fn then
          if (c.vars.lookup n).isNone then
            if let some d := c.globals.specs.find? (·.header.name == n) then
              unless args.length == d.params.length do throw "spec arity"
              let mut s := []
              let mut es := #[]
              for a in args, (_,t) in d.params do
                let v ← infer f c a ((fixedType s t).map Kind.val)
                s ← specialize s t (← v.ty)
                es := es.push v
              return ← call c n (← orderedArgs d.header s) es.toList
            let mut es := #[]
            for a in args do
              es := es.push (← infer f c a (argHint n es.toList hint))
            return ← applyBuiltin c n es.toList hint
        let mut fnTerm ← infer f c fn
        for a in args do
          let .arrow t _ ← fnTerm.ty | throw "application of non-function"
          fnTerm ← prim c "app" [fnTerm,← infer f c a (some (.val t))]
        return fnTerm)
    if let some k := hint then out.require k
    return out

def propExpr (c : Context) (e : GhostExpr) : Res Term := do
  let p ← infer 128 c e (some .large)
  Check.formula c p
  return p

def contract (c : Context) (post : Context) (k : Ast.Contract) : Res (Facts × List Term) := do
  let mut ctx := c
  let mut req := #[]
  for (h,p) in k.requires do
    let x := h.getD ("#req" ++ toString req.size)
    let q ← propExpr c p
    ctx ← ctx.assume x q
    req := req.push (x,q)
  return (req.toList, ← k.ensures.mapM (propExpr post))

end LambekLang.PSTT
