import LambekLang.PSTT.CheckTerm

namespace LambekLang.PSTT
open Ast (GhostExpr Pattern)

/-- Left-to-right matching of declared Type parameters, with no search. -/
def specialize (s : Params) (formal actual : Ty) : Res Params := do
  match formal, actual with
  | .tvar x, t =>
    unless t.sortOf == .type do throw "polymorphism requires a Type"
    if let some prev := s.lookup x then
      unless prev == t do throw "inconsistent type arguments"
      return s
    return (x, t) :: s
  | .seq a, .seq b | .opt a, .opt b => specialize s a b
  | .subobj n ts _, .subobj m us _ | .quot n ts, .quot m us =>
    unless n == m && ts.length == us.length do throw s!"argument type mismatch: expected {n}, got {m}"
    let mut r := s
    for a in ts, b in us do r ← specialize r a b
    return r
  | .prod a b, .prod x y | .arrow a b, .arrow x y => specialize (← specialize s a x) b y
  | a, b =>
    unless a == b do throw "argument type mismatch"
    return s

def fixedType (s : Params) : Ty → Option Ty
  | .tvar x => s.lookup x
  | .seq t => return .seq (← fixedType s t)
  | .opt t => return .opt (← fixedType s t)
  | .subobj n ts l => return .subobj n (← ts.mapM (fixedType s)) l
  | .quot n ts => return .quot n (← ts.mapM (fixedType s))
  | .prod a b => return .prod (← fixedType s a) (← fixedType s b)
  | .arrow a b => return .arrow (← fixedType s a) (← fixedType s b)
  | t => some t

def orderedArgs (h : Ast.GhostHeader) (s : Params) : Res (List Ty) := do
  let mut ts := #[]
  for (x, _) in h.typeParams do
    let some t := s.lookup x | throw s!"cannot infer Type argument {x}"
    ts := ts.push t
  return ts.toList

def asCondition (p : Term) : Term :=
  if p.kind == .val .bool then eqn p (.mk (.ctor "true") (.val .bool) []) else p

def argHint (op : String) (prev : List Term) (expected : Option Kind) : Option Kind := do
  if let [a] := prev then
    if op == "append" || op == "Permutation" || op == "Perm" then return a.kind
    if ["index", "get?", "take", "drop", "slice", "set"].contains op then return .val .nat
    if op == "cons" then return .val (.seq (← a.ty.toOption))
  if let [a, _] := prev then
    if op == "slice" then return .val .nat
    if op == "set" then
      let .seq t ← a.ty.toOption | none
      return .val t
  if let some (.val (.seq t)) := expected then
    if op == "cons" then return .val t
    if ["append", "take", "drop", "set", "slice"].contains op then return .val (.seq t)
  if let some (.val (.opt t)) := expected then
    if op == "Some" then return .val t
  none

def applyBuiltin (c : Context) (name : String) (es : List Term) (hint : Option Kind) :
    Res Term := do
  let n := if name == "empty" then "nil" else name
  let n := if n == "nat" || n == "toNat" then "Nat" else n
  let n := if n == "Permutation" then "Perm" else n
  let mut target := hint
  match n, es with
  | "succ", _ => target := some (.val .nat)
  | "Some", [a] => target := some (.val (.opt (← a.ty)))
  | "cons", [a, _] => target := some (.val (.seq (← a.ty)))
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

private def mkQuotTerm (c : Context) (qName : String) (rep : Term) (hint : Option Kind) : Res Term := do
  let some q := c.globals.quots.find? (·.header.name == qName) | throw s!"unknown quotient {qName}"
  let mut sub ← specialize [] q.base (← rep.ty)
  if let some (.val (.quot m ts)) := hint then
    sub ← specialize sub (.quot qName (q.header.typeParams.map fun p => .tvar p.1)) (.quot m ts)
  let ts ← orderedArgs q.header sub
  let (_, _, baseTy) ← quotLookup c qName ts
  rep.require (.val baseTy)
  return .mk (.quotMk qName ts) (.val (.quot qName ts)) [rep]

private def matchCtorName : String → String
  | "Nil" | "empty" => "nil" | "Cons" => "cons"
  | "some" => "Some" | "none" => "None"
  | x => x

private def patFieldVars (ps : List Pattern) : Res (List String) := do
  let mut xs := #[]
  for p in ps do
    match p with
    | .ctor n [] => xs := xs.push n
    | _ => throw "expected constructor field binder in match"
  return xs.toList

private def proofName : GhostExpr → Option String
  | .var n => some n
  | .field a n => return (← proofName a) ++ "." ++ n
  | _ => none

private def forallTypes : Term → List Ty
  | .mk (.quant true t) _ [b] => t :: forallTypes b
  | _ => []

private def witness (c : Context) (inferArg : GhostExpr → Option Kind → Res Term)
    (p : Term) (pf : GhostExpr) : Res (SubobjWitness × List Term) := do
  match pf with
  | .var "auto" =>
    for (x,q) in c.facts do
      if (defEq c q p).isOk then return (.hyp x, [])
    return (.decide, [])
  | .var "decide" => return (.decide, [])
  | .var x => return (.hyp x, [])
  | .app fn args =>
    let some n := proofName fn | throw "expected theorem name"
    let (h, formal) ← match c.globals.proofs.find? (·.header.name == n) with
      | some d => pure (d.header, d.params.map Prod.snd)
      | none => do
        let some d := Prelude.lookup n | throw s!"unknown theorem {n}"
        pure (d.header, forallTypes d.statement)
    let mut sub := []
    let mut vs := #[]
    for a in args, t in formal do
      let v ← inferArg a ((fixedType sub t).map Kind.val)
      sub ← specialize sub t (← v.ty)
      vs := vs.push v
    let hs ← (args.drop formal.length).mapM fun
      | .var x => pure x
      | _ => throw "expected hypothesis argument"
    return (.lemma n (← orderedArgs h sub) hs, vs.toList)
  | _ => throw "expected subobject witness"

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
        let some s := c.snapshots | throw "old outside fn"
        unless s.allowOld do throw "old outside postcondition or loop"
        let entry := { s with atEntry := true, result := none, allowOld := false }
        let v ← infer f { c with snapshots := some entry, vars := s.inputs } a hint
        return v
      | .val (.var x) target => do
        let some s := c.snapshots | throw "value outside fn"
        let es ← match target with
          | none => pure []
          | some a => do pure [← infer f c a]
        let t ← checkProjection c x s.atEntry false es
        return .mk (.snapshot x s.atEntry false) (.val t) es
      | .put (.var x) => do
        let some s := c.snapshots | throw "put outside fn"
        let t ← checkProjection c x s.atEntry true []
        return .mk (.snapshot x s.atEntry true) (.val t) []
      | .val .. | .put .. => throw "expected a capability name"
      | .quot rep => do
        let some (.val (.quot qName ts)) := hint | throw "brackets require an expected quotient type"
        let (_, _, baseTy) ← quotLookup c qName ts
        let v ← infer f c rep (some (.val baseTy))
        mkQuotTerm c qName v hint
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
      | .cases scrut arms => do
        let sv ← infer f c scrut
        let st ← sv.ty
        let ctors ← constructors c st
        let mut armMap : List (String × List String × GhostExpr) := []
        for (pat, body) in arms do
          let (cname, xs) ← match pat with
            | .lit 0 =>
              unless st == .nat do throw "0 pattern requires Nat"
              pure ("zero", [])
            | .ctor n ps => pure (matchCtorName n, ← patFieldVars ps)
            | _ => throw "unsupported match pattern in expression"
          if (armMap.lookup cname).isSome then throw s!"duplicate match case {cname}"
          armMap := (cname, (xs, body)) :: armMap
        unless armMap.length == ctors.length do throw "incomplete match expression"
        let mut resKind := hint
        let mut compiled : Array Term := #[]
        for (cname, fields) in ctors do
          let some (xs, body) := armMap.lookup cname | throw s!"missing match case {cname}"
          unless xs.length == fields.length do throw s!"wrong constructor arity for {cname}"
          let mut localCtx := c
          let mut binders : Params := []
          for x in xs, ft in fields do
            localCtx ← localCtx.bindVar x ft
            binders := binders ++ [(x, ft)]
          let bv ← infer f localCtx body resKind
          match resKind with
          | none => resKind := some bv.kind
          | some k =>
            if bv.kind == .large && k.isProp then resKind := some .large
            else bv.require k
          compiled := compiled.push (abstractVars binders bv)
        let some finalKind := resKind | throw "empty match expression"
        let cs := ctors.map fun (n, fs) => (n, fs.length)
        return .mk (.matchExpr st cs) finalKind (sv :: compiled.toList)
      | .ite p a b => do
        let cond ← infer f c p
        let yes ← infer f c a hint
        let no ← infer f c b (if yes.kind.isProp then some .large else some yes.kind)
        prim c "if" [asCondition cond, yes, no]
      | .unary op a => do
        let v ← infer f c a hint
        prim c op [v]
      | .binary op a b => do
        let cmp := ["==", "!=", "<", ">", "<=", ">="].contains op
        let logic := ["->", "<->", "&&", "||"].contains op
        let mut h := if cmp then none else hint
        if ["->", "<->"].contains op || (logic && hint.any Kind.isProp) then h := some .large
        if (a matches .lit _ | .lam .. | .quot _ | .var "true" | .var "false") &&
            !(b matches .lit _ | .lam .. | .quot _) && !logic then
          let y ← infer f c b h
          return ← prim c op [← infer f c a (some y.kind), y]
        let x ← infer f c a h
        let y ← infer f c b (if logic && x.kind.isProp then some .large else some x.kind)
        prim c op [x, y]
      | .app (.field (.var "Quotient") "lift") (fn :: .var resp :: qArgs) => do
        let some (.val result) := hint | throw "Quotient.lift requires an expected Type or LargeType"
        let (qName, ts, baseTy, codTy, inputs, binary) ← (show Res (String × List Ty × Ty × Ty × List Term × Bool) from do
          match qArgs with
          | [] =>
            let .arrow (.quot qName ts) cod := result | throw "expected function from quotient"
            let (_, _, baseTy) ← quotLookup c qName ts
            return (qName, ts, baseTy, cod, [], false)
          | a :: rest =>
            let va ← infer f c a
            let .quot qName ts ← va.ty | throw "Quotient.lift argument must be a quotient"
            let (_, _, baseTy) ← quotLookup c qName ts
            match rest with
            | [] => return (qName, ts, baseTy, result, [va], false)
            | [b] =>
              let vb ← infer f c b (some (.val (.quot qName ts)))
              return (qName, ts, baseTy, result, [va, vb], true)
            | _ => throw "wrong Quotient.lift arity")
        let fnTy := if binary then Ty.arrow baseTy (.arrow baseTy codTy) else Ty.arrow baseTy codTy
        let fnExpr := match fn with
          | .var n =>
            if (c.vars.lookup n).isNone then
              let names := if binary then ["#ql", "#qr"] else ["#qrep"]
              GhostExpr.lam names (.app (.var n) (names.map GhostExpr.var))
            else fn
          | _ => fn
        let vFn ← infer f c fnExpr (some (.val fnTy))
        let k ← checkQuotLift c qName ts resp binary (vFn :: inputs)
        return .mk (.quotLift qName ts resp binary) k (vFn :: inputs)
      | .app (.field (.var "Quotient") "lift") _ => throw "Quotient.lift requires a Respects theorem"
      | .app (.field (.var "Quotient") "induction") _ => throw "Quotient.induction requires a proposition motive"
      | .app (.field (.var n) "mk") [a, pf] => do
        let some d := c.globals.subobjs.find? (·.header.name == n) | throw s!"unknown subobject {n}"
        let mut sub := []
        if let some (.val (.subobj m ts _)) := hint then
          if m == n then sub ← typeArgs c d.header ts
        let v ← infer f c a ((fixedType sub d.base).map Kind.val)
        sub ← specialize sub d.base (← v.ty)
        let t := Ty.subobj n (← orderedArgs d.header sub) d.large
        let (_, pred) ← subobjParts c t
        let (w, args) ← witness c (infer f c · ·) (Term.openAt v 0 pred) pf
        return .mk (.subobjMk w) (.val t) (v :: args)
      | .field obj "val" => do subobjVal c (← infer f c obj)
      | .app (.field (.var qName) "mk") [a] => do
        if let some q := c.globals.quots.find? (·.header.name == qName) then
          let repHint := match hint with
            | some (.val (.quot m ts)) =>
              if m == qName && ts.length == q.header.typeParams.length then
                some (.val (q.base.inst ((q.header.typeParams.map Prod.fst).zip ts)))
              else none
            | _ => none
          let v ← infer f c a repHint
          return ← mkQuotTerm c qName v hint
        let obj ← infer f c (.var qName)
        let arg ← infer f c a (argHint "mk" [obj] hint)
        applyBuiltin c "mk" [obj, arg] hint
      | .field obj n => do applyBuiltin c n [← infer f c obj] hint
      | .index obj idx => do prim c "index" [← infer f c obj, ← infer f c idx (some (.val .nat))]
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
              for a in args, (_, t) in d.params do
                let h := (fixedType s t).map Kind.val
                let v ← match a, t, h with
                  | .quot r, .quot qName _, none => do
                    let rv ← infer f c r
                    mkQuotTerm c qName rv none
                  | _, _, _ => infer f c a h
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
          fnTerm ← prim c "app" [fnTerm, ← infer f c a (some (.val t))]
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
  for (h, p) in k.requires do
    let x := h.getD ("#req" ++ toString req.size)
    let q ← propExpr c p
    ctx ← ctx.assume x q
    req := req.push (x, q)
  return (req.toList, ← k.ensures.mapM (propExpr post))

end LambekLang.PSTT
