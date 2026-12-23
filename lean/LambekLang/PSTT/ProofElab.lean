import LambekLang.PSTT.ProofElabSteps

namespace LambekLang.PSTT

namespace ProofElab

private def taken (m : CheckedModule) (n : String) : Bool :=
  (Ty.base n).isSome ||
  ["Sequence", "Option", "Permutation", "Eq", "Quotient", "Type", "LargeType",
   "LargeProposition", "Inhabited", "result", "true", "false"].contains n ||
  m.enums.any (fun d => d.name == n || (d.ctors.lookup n).isSome) ||
  m.quots.any (·.header.name == n) ||
  m.specs.any (·.header.name == n) || m.aliases.any (·.header.name == n) ||
  m.proofs.any (·.header.name == n)

private def header (m : CheckedModule) (h : Ast.GhostHeader) : Res Context := do
  if taken m h.name then throw s!"duplicate or reserved declaration {h.name}"
  let mut c : Context := { globals := m }
  for (x, b) in h.typeParams do
    if taken m x || c.tvars.contains x then throw "invalid type parameter"
    unless b.isNone || b == some "Type" || b == some "Inhabited" do
      throw "only Type parameters are allowed"
    c := { c with tvars := x :: c.tvars }
    if b == some "Inhabited" then c := { c with inhabited := c.inhabited ++ [x] }
  return c

private def parameters (c : Context) (args : Ast.GhostParams) : Res Context := do
  let mut ctx := c
  for (x, t) in args do
    discard <| ident x
    ctx ← ctx.bindVar x (← resolveTy c t)
  return ctx

mutual
/-- Check whether every self-call to `name` structurally decreases on parameter `k`
    (with root variable `rootVar`) via a `matchExpr` constructor subterm. -/
private def structuralOk (c : Context) (name : String) (tvars : List Ty) (k : Nat)
    (rootVar : String) (subterms : List Nat) : Term → Bool
  | .mk (.lam _) _ [b] =>
    structuralOk c name tvars k rootVar (subterms.map (· + 1)) b
  | .mk (.quant ..) _ [b] =>
    structuralOk c name tvars k rootVar (subterms.map (· + 1)) b
  | .mk (.matchExpr st cs) _ (scrut :: arms) =>
    structuralOk c name tvars k rootVar subterms scrut &&
    let isTarget := match scrut with
      | .mk (.var x) _ [] => x == rootVar
      | .mk (.bound i) _ [] => subterms.contains i
      | _ => false
    let ctors := (constructors c st).toOption.getD []
    structuralArms c name tvars k rootVar subterms st isTarget (cs.zip ctors) arms
  | .mk (.call fn ts) _ args =>
    structuralList c name tvars k rootVar subterms args &&
    (fn != name || (ts == tvars && match args[k]? with
      | some (.mk (.bound i) _ []) => subterms.contains i
      | _ => false))
  | .mk _ _ es => structuralList c name tvars k rootVar subterms es
termination_by e => sizeOf e

private def structuralList (c : Context) (name : String) (tvars : List Ty) (k : Nat)
    (rootVar : String) (subterms : List Nat) (es : List Term) : Bool :=
  match es with
  | [] => true
  | a :: as =>
    structuralOk c name tvars k rootVar subterms a &&
    structuralList c name tvars k rootVar subterms as
termination_by sizeOf es

private def structuralArms (c : Context) (name : String) (tvars : List Ty) (k : Nat)
    (rootVar : String) (subterms : List Nat) (st : Ty) (isTarget : Bool)
    (metaList : List ((String × Nat) × (String × List Ty))) (arms : List Term) : Bool :=
  match metaList, arms with
  | [], [] => true
  | ((_, arity), (_, fieldTys)) :: restM, arm :: restA =>
    let shifted := subterms.map (· + arity)
    let added := if !isTarget then [] else
      (fieldTys.zipIdx).filterMap fun (ft, j) => if ft == st then some j else none
    structuralOk c name tvars k rootVar (added ++ shifted) arm &&
    structuralArms c name tvars k rootVar subterms st isTarget restM restA
  | _, _ => false
termination_by sizeOf arms
end

private def isInductiveParam : Ty → Bool
  | .nat | .seq _ | .opt _ | .bool | .data _ [] => true
  | _ => false

private def findRecParam (c : Context) (name : String) (tvars : List Ty) (ps : Params)
    (body : Term) : Res Nat := do
  for ((x, t), k) in ps.zipIdx do
    if isInductiveParam t && structuralOk c name tvars k x [] body then
      return k
  throw "recursive definition must structurally decrease on an inductive parameter"

private partial def mentionsVar (n : String) : Ast.GhostExpr → Bool
  | .var x => x == n
  | .app fn args => mentionsVar n fn || args.any (mentionsVar n)
  | .field o _ => mentionsVar n o
  | .index o i => mentionsVar n o || mentionsVar n i
  | .quot r | .old r | .put r | .unary _ r => mentionsVar n r
  | .val c t => mentionsVar n c || t.any (mentionsVar n)
  | .binary _ a b => mentionsVar n a || mentionsVar n b
  | .quant _ _ _ b => mentionsVar n b
  | .ite p a b => mentionsVar n p || mentionsVar n a || mentionsVar n b
  | .lam _ b => mentionsVar n b
  | .cases s arms => mentionsVar n s || arms.any (fun (_, b) => mentionsVar n b)
  | _ => false

private def checkSpec (m : CheckedModule) (h : Ast.GhostHeader) (args : Ast.GhostParams)
    (kind : SpecKind) (result : Option Ast.GhostTy) (body : Ast.GhostExpr) : Res CheckedModule := do
  let root ← header m h
  let c ← parameters root args
  let ps := c.vars.reverse
  let k ← match result with
    | some t => do pure (Kind.val (← resolveTy c t))
    | none => pure (.formula (kind == .largeProp))
  let isSelfRec := mentionsVar h.name body
  if isSelfRec then
    let stub : CheckedSpec := ⟨kind, h, ps, k, truth true, some 0, .none⟩
    let recCtx : Context := { c with globals := { m with specs := m.specs ++ [stub] } }
    let v ← infer 128 recCtx body (some k)
    let tvars := h.typeParams.map fun (x, _) => Ty.tvar x
    let idx ← findRecParam recCtx h.name tvars ps v
    let realStub : CheckedSpec := ⟨kind, h, ps, k, v, some idx, .none⟩
    let checkCtx : Context := { c with globals := { m with specs := m.specs ++ [realStub] } }
    Check.checkTerm checkCtx [] v
    v.require k
    let fl := termFloor checkCtx v
    return { m with specs := m.specs ++ [⟨kind, h, ps, k, v, some idx, fl⟩] }
  let v ← infer 128 c body (some k)
  Check.checkTerm c [] v
  v.require k
  let fl := termFloor c v
  return { m with specs := m.specs ++ [⟨kind, h, ps, k, v, none, fl⟩] }

private def checkQuotRel (c : Context) (base : Ty) (r : Ast.GhostTy) : Res QuotRel := do
  let .named n args := r | throw "expected a closed binary relation"
  let ts ← args.mapM (resolveTy c)
  unless ts.all (·.sortOf == .type) do throw "relation arguments must be Types"
  if n == "Permutation" then
    let .seq elem := base | throw "Permutation requires Sequence carrier"
    unless ts.isEmpty || ts == [elem] do throw "wrong Permutation parameter"
    return .perm elem
  if n == "Eq" then
    unless ts.isEmpty || ts == [base] do throw "wrong Eq parameter"
    return .eq base
  let some d := c.globals.specs.find? (·.header.name == n) | throw s!"unknown relation {n}"
  let [(_, a), (_, b)] := d.params | throw "relation arity must be 2"
  unless d.result == .val .prop do throw "quotient relation must return Proposition (small)"
  let sub ← specialize (← specialize [] a base) b base
  let us ← orderedArgs d.header sub
  unless ts.isEmpty || ts == us do throw "relation parameter mismatch"
  return .spec n us

private def checkEquivProof (c : Context) (q : QuotDecl) (tvs : List Ty) (eq : Ast.QuotEquiv) : Res Unit := do
  let sub := (q.header.typeParams.map Prod.fst).zip tvs
  match eq with
  | .bundle "perm_is_equiv" =>
    unless q.rel matches .perm _ do throw "perm_is_equiv requires Permutation relation"
  | .bundle "eq_is_equiv" =>
    unless q.rel matches .eq _ do throw "eq_is_equiv requires Eq relation"
  | .bundle other => throw s!"unknown equivalence bundle {other}"
  | .laws rName sName tName =>
    let a := Term.var "#ea" q.base
    let b := Term.var "#eb" q.base
    let d := Term.var "#ed" q.base
    let rab := quotRelProp q sub a b
    let reflExp := close [("#ea", q.base)] [] (quotRelProp q sub a a)
    let symmExp := close [("#ea", q.base), ("#eb", q.base)] [("#h1", rab)] (quotRelProp q sub b a)
    let transExp := close [("#ea", q.base), ("#eb", q.base), ("#ed", q.base)]
      [("#h1", rab), ("#h2", quotRelProp q sub b d)] (quotRelProp q sub a d)
    let (rStmt, _, _) ← lookupProofStmt c rName tvs
    let (sStmt, _, _) ← lookupProofStmt c sName tvs
    let (tStmt, _, _) ← lookupProofStmt c tName tvs
    defEq c rStmt reflExp
    defEq c sStmt symmExp
    defEq c tStmt transExp

private def checkQuot (m : CheckedModule) (h : Ast.GhostHeader) (baseTy relTy : Ast.GhostTy)
    (eq : Ast.QuotEquiv) : Res CheckedModule := do
  let c ← header m h
  let base ← resolveTy c baseTy
  unless base.sortOf == .type do throw "quotient carrier must be a Type"
  let rel ← checkQuotRel c base relTy
  let q : QuotDecl := ⟨h, base, rel, eq⟩
  let tvs := h.typeParams.map fun (x, _) => Ty.tvar x
  checkEquivProof c q tvs eq
  return { m with quots := m.quots ++ [q] }

private def checkEnum (m : CheckedModule) (h : Ast.GhostHeader)
    (ctors : List (String × List Ast.GhostTy)) : Res CheckedModule := do
  if taken m h.name then throw s!"duplicate or reserved enum {h.name}"
  let c : Context := { globals := m }
  let mut seen := [h.name]
  let mut checked := #[]
  for (cname, fieldTys) in ctors do
    if seen.contains cname || taken m cname then throw s!"invalid constructor name {cname}"
    seen := cname :: seen
    let mut fs := #[]
    for ft in fieldTys do
      let t ← resolveTy c ft
      unless t.sortOf == .type do throw "enum fields must be Types"
      fs := fs.push t
    checked := checked.push (cname, fs.toList)
  return { m with enums := m.enums ++ [⟨h.name, checked.toList⟩] }

def checkTheorem (m : CheckedModule) (h : Ast.GhostHeader) (args : Ast.GhostParams)
    (k : Ast.Contract) (body : Ast.ProofBody) : Res CheckedProof := do
  let root ← header m h
  let c ← parameters root args
  let (req, ens) ← contract c c k
  if ens.isEmpty then throw "proof requires a conclusion"
  let params := c.vars.reverse
  let goal := conjunction ens
  let statement := close params req goal
  Check.formula root statement
  let (term, ext) ← match body with
    | .external prover symbol => do
      if prover == .isabelle && root.tvars.length != root.inhabited.length then
        throw "Isabelle requires Inhabited on every type parameter"
      pure (prove statement (.externRef prover symbol), some (prover, symbol))
    | .steps ss => do
      let ctx := { c with facts := req.reverse }
      let (pf, _) ← elaborate ctx goal ss
      let mut term := pf
      let mut q := goal
      for (x, p) in req.reverse do
        q := form "->" p q
        term := prove q (.lam x) [term]
      for (x, t) in params.reverse do
        q := forallVar x t q
        term := prove q (.lam x) [term]
      pure (term, none)
  let a ← Check.checkProofTerm root term ext
  Check.expect root term statement
  return ⟨h, params, req, ens, statement, term, a.floor, a.pending, ext, root.inhabited⟩

def declaration (m : CheckedModule) : Ast.SpecDecl → Res CheckedModule
  | .enumDecl h ctors => do
    let out ← checkEnum m h ctors
    return { out with order := out.order ++ [.enum h.name] }
  | .typeAlias h large body => do
    let t ← resolveTy (← header m h) body
    if !large && t.sortOf != .type then
      throw "large type requires ## large type"
    return { m with aliases := m.aliases ++ [⟨h, large, t⟩], order := m.order ++ [.alias h.name] }
  | .quot h base rel eq => do
    let out ← checkQuot m h base rel eq
    return { out with order := out.order ++ [.quot h.name] }
  | .func h ps t body => do
    let out ← checkSpec m h ps .func (some t) body
    return { out with order := out.order ++ [.spec h.name] }
  | .prop h ps large body => do
    let out ← checkSpec m h ps (if large then .largeProp else .prop) none body
    return { out with order := out.order ++ [.spec h.name] }
  | .proof h ps k body => do
    let thm ← checkTheorem m h ps k body
    return { m with proofs := m.proofs ++ [thm], order := m.order ++ [.proof h.name] }

end ProofElab

def checkModule (m : Ast.Module) (enums : List EnumSig := []) (wordBits : Nat := 64) :
    Res CheckedModule := do
  unless wordBits == 32 || wordBits == 64 do throw "invalid word width"
  let mut out : CheckedModule := { pkg := m.pkg, wordBits }
  for d in enums do
    if ProofElab.taken out d.name then throw "duplicate enum"
    let mut names := [d.name]
    for (n, ts) in d.ctors do
      if names.contains n || ProofElab.taken out n then throw "invalid constructor name"
      names := n :: names
      for t in ts do
        checkTy { globals := out } t
        unless t.sortOf == .type do throw "enum fields must be Types"
    out := { out with enums := out.enums ++ [d], order := out.order ++ [.enum d.name] }
  for d in m.specs do out ← ProofElab.declaration out d
  for fn in m.funcs do
    let checked ← Check.checkFunc { globals := out } m.funcs fn
    out := { out with funcs := out.funcs ++ [checked] }
  return out

end LambekLang.PSTT
