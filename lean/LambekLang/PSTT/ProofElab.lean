import LambekLang.PSTT.ProofElabSteps

namespace LambekLang.PSTT

namespace ProofElab

private def taken (m : CheckedModule) (n : String) : Bool :=
  (Ty.base n).isSome || ["Seq","List","Opt","result","true","false"].contains n ||
  m.enums.any (fun d => d.name == n || (d.ctors.lookup n).isSome) ||
  m.specs.any (·.header.name == n) || m.aliases.any (·.header.name == n) ||
  m.proofs.any (·.header.name == n)

private def header (m : CheckedModule) (h : Ast.GhostHeader) : Res Context := do
  if taken m h.name then throw s!"duplicate or reserved declaration {h.name}"
  let mut c : Context := { globals := m }
  for (x,b) in h.typeParams do
    if taken m x || c.tvars.contains x then throw "invalid type parameter"
    unless b.isNone || b == some "Set" || b == some "Inhabited" do
      throw "only Set parameters are allowed"
    c := { c with tvars := x :: c.tvars }
    if b == some "Inhabited" then c := { c with inhabited := c.inhabited ++ [x] }
  return c

private def parameters (c : Context) (args : Ast.GhostParams) : Res Context := do
  let mut ctx := c
  for (x,t) in args do
    discard <| ident x
    ctx ← ctx.bindVar x (← resolveTy c t)
  return ctx

private def checkSpec (m : CheckedModule) (h : Ast.GhostHeader) (args : Ast.GhostParams)
    (kind : SpecKind) (result : Option Ast.GhostTy) (body : Ast.GhostExpr) : Res CheckedModule := do
  let c ← parameters (← header m h) args
  let k ← match result with
    | some t => do pure (Kind.val (← resolveTy c t))
    | none => pure (.formula (kind == .largeProp))
  let v ← infer 128 c body (some k)
  Check.checkTerm c [] v
  v.require k
  return { m with specs := m.specs ++ [⟨kind,h,c.vars.reverse,k,v⟩] }

def checkTheorem (m : CheckedModule) (h : Ast.GhostHeader) (args : Ast.GhostParams)
    (k : Ast.Contract) (body : Ast.ProofBody) : Res CheckedProof := do
  let root ← header m h
  let c ← parameters root args
  let (req,ens) ← contract c c k
  if ens.isEmpty then throw "proof requires a conclusion"
  let params := c.vars.reverse
  let goal := conjunction ens
  let statement := close params req goal
  Check.formula root statement
  let (term,ext) ← match body with
    | .external prover symbol => do
      if prover == .isabelle && root.tvars.length != root.inhabited.length then
        throw "Isabelle requires Inhabited on every type parameter"
      pure (prove statement (.externRef prover symbol),some (prover,symbol))
    | .steps ss => do
      let ctx := { c with facts := req.reverse }
      let (pf,_) ← elaborate ctx goal ss
      let mut term := pf
      let mut q := goal
      for (x,p) in req.reverse do
        q := form "->" p q
        term := prove q (.lam x) [term]
      for (x,t) in params.reverse do
        q := forallVar x t q
        term := prove q (.lam x) [term]
      pure (term,none)
  let a ← Check.checkProofTerm root term ext
  Check.expect root term statement
  return ⟨h,params,req,ens,statement,term,a.floor,a.pending,ext,root.inhabited⟩

def declaration (m : CheckedModule) : Ast.SpecDecl → Res CheckedModule
  | .typeAlias h body => do
    let t ← resolveTy (← header m h) body
    return { m with aliases := m.aliases ++ [⟨h,t⟩] }
  | .func h ps t body => checkSpec m h ps .func (some t) body
  | .prop h ps large body => checkSpec m h ps (if large then .largeProp else .prop) none body
  | .proof h ps k body => do
    let thm ← checkTheorem m h ps k body
    return { m with proofs := m.proofs ++ [thm] }
  | .quot .. => throw "quotient proofs require PSTT.Quot"

end ProofElab

/-- Constructor signatures come from the nominal data environment. The T3a
    grammar itself only needs ordinary constructor patterns and named types. -/
def checkModule (m : Ast.Module) (enums : List EnumSig := []) (wordBits : Nat := 64) :
    Res CheckedModule := do
  unless wordBits == 32 || wordBits == 64 do throw "invalid word width"
  let mut out : CheckedModule := { pkg := m.pkg, wordBits }
  for d in enums do
    if ProofElab.taken out d.name then throw "duplicate enum"
    let mut names := [d.name]
    for (n,ts) in d.ctors do
      if names.contains n || ProofElab.taken out n then throw "invalid constructor name"
      names := n :: names
      for t in ts do
        checkTy { globals := out } t
        unless t.sortOf == .set do throw "enum fields must be Sets"
    out := { out with enums := out.enums ++ [d] }
  for d in m.specs do out ← ProofElab.declaration out d
  for fn in m.funcs do
    let checked ← Check.checkFunc { globals := out } m.funcs fn
    out := { out with funcs := out.funcs ++ [checked] }
  return out

end LambekLang.PSTT
