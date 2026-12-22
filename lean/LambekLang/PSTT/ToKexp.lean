import LambekLang.PSTT.ToKexpProof

namespace LambekLang.PSTT.ToKexp
open Lean LambekKexp LambekKernel.Kexp

private def flags : PolicyFloor → UInt32
  | .none => policyNoAxioms
  | .propext => policyStrictPropext
  | .constructive => policyConstructive
  | .std => policyStdAxioms

private def root (g : CheckedModule) (h : Ast.GhostHeader) : Res Context := do
  let mut ctx : Context := {globals := g}
  for (x,b) in h.typeParams do
    if ctx.tvars.contains x || !(b.isNone || b == some "Set" || b == some "Inhabited") then
      throw "invalid type parameter"
    ctx := {ctx with tvars := x :: ctx.tvars}
    if b == some "Inhabited" then ctx := {ctx with inhabited := ctx.inhabited ++ [x]}
  return ctx

private def parameters (h : Ast.GhostHeader) : List (E × E) :=
  h.typeParams.flatMap fun (x,b) =>
    let param := (tv x,mkSort Level.one)
    if b == some "Inhabited" then [param,(inst x,mkApp (one `Nonempty) (tv x))] else [param]

private def bindType (args : List (E × E)) (t : E) :=
  args.foldr (fun (x,u) v => mkForall .anonymous .default u (v.abstract #[x])) t

private def types (xs : List E) := xs.map fun x => (x,mkSort Level.one)

private def issue (e : Env) (h : Ast.GhostHeader) (args : List (E × E)) (t v : E)
    (thm : Bool) : Emit Env := do
  let xs := carriers.filter fun x => #[t,v].any (·.containsFVar x.fvarId!) ||
    args.any (fun (_,u) => u.containsFVar x.fvarId!)
  let bs := types xs ++ parameters h ++ args
  declare (declName e h.name) (bindType bs t) (bs.foldr (fun (x,u) b => lam x u b) v) thm
  return {e with extra := (h.name,xs) :: e.extra}

private def enumDecl (e : Env) (d : EnumSig) : Emit Env := do
  let g := e.ctx.globals
  let mut fields := #[]
  for (n,ts) in d.ctors do
    if fields.any (fun (k,_) => k == n) then throw "duplicate constructor"
    for t in ts do
      checkTy e.ctx t
      unless t.sortOf == .set do throw "invalid enum field"
    fields := fields.push (n,ts.map (ty e))
  let xs := carriers.filter fun x => fields.any fun (_,ts) => ts.any (·.containsFVar x.fvarId!)
  let args := types xs
  let name := declName e d.name
  let result := mkAppN (c name) xs.toArray
  let mut ctors := #[]
  for (n,ts) in fields do
    let t := bindType args (ts.foldr arr result)
    ctors := ctors.push (← nameId (ctorName e d.name n), ← encode t)
  let info : InductType := ⟨← nameId name, ← encode (bindType args (mkSort Level.one)), ctors⟩
  modify (·.addInduct info #[] xs.length.toUInt32)
  return ⟨{globals := {g with enums := g.enums ++ [d]}}, (d.name,xs) :: e.extra⟩

private def specDecl (e : Env) (d : CheckedSpec) : Emit Env := do
  let g := e.ctx.globals
  match d.kind,d.result with
  | .func,.val _ | .prop,.val .prop | .largeProp,.large => pure ()
  | _,_ => throw "spec result does not match declaration kind"
  let mut ctx ← root g d.header
  for (x,t) in d.params do ctx ← ctx.bindVar x t
  if let .val t := d.result then checkTy ctx t
  Check.checkTerm ctx [] d.body
  d.body.require d.result
  let args := d.params.map fun (x,t) => (localVar x,ty e t)
  let body ← term {e with ctx} d.body
  let next ← issue e d.header args (ty e (asTy d.result)) body false
  return {next with ctx := {globals := {g with specs := g.specs ++ [d]}}}

private def proofDecl (e : Env) (d : CheckedProof) : Emit (Env × PolicyFloor) := do
  if d.external.isSome || d.pending then throw s!"unclosed proof {d.header.name}"
  let g := e.ctx.globals
  let ctx ← root g d.header
  Check.formula ctx d.statement
  Check.expect ctx d.term d.statement
  let floor ← Check.checkClosed ctx d.term
  let inner := {e with ctx}
  let next ← issue e d.header [] (← term inner d.statement) (← proof 512 inner d.term) true
  let globals := {g with proofs := g.proofs ++ [{d with floor}]}
  return ({next with ctx := {globals}},floor)

/-- Replay against the emitted prefix. Never trust a cached policy or let
a forward reference, open obligation or external stub become a declaration. -/
private def build (m : CheckedModule) : Emit PolicyFloor := do
  unless m.wordBits == 32 || m.wordBits == 64 do throw "invalid word width"
  let names := m.enums.map (·.name) ++ m.aliases.map (·.header.name) ++
    m.specs.map (·.header.name) ++ m.proofs.map (·.header.name)
  if names.eraseDups.length != names.length then throw "duplicate declaration"
  let mut e : Env := ⟨{globals := {pkg := m.pkg, wordBits := m.wordBits}},[]⟩
  for d in m.enums do e ← enumDecl e d
  for d in m.aliases do checkTy (← root e.ctx.globals d.header) d.body
  for d in m.specs do e ← specDecl e d
  let mut policy := PolicyFloor.none
  for d in m.proofs do
    let (next,floor) ← proofDecl e d
    policy := policy.join floor
    e := next
  return policy

/-- Name interning assigns new names monotonically. Include auxiliary Init
closures only for modules whose terms reference them. -/
private def uses (b : KexpBuilder) (names : List Name) :=
  names.any fun n => (b.addLeanName n).2.toNat < b.names.size

def emitDelta (m : CheckedModule) : Except String (ByteArray × PolicyFloor) := do
  let (floor,b) ← build m .init
  let policy := flags floor
  let mut bytes := b.finish policy
  if uses b [`instDecidableEqList,`Option.instDecidableEq,`instDecidableEqProd,
      `instDecidableEqPUnit,`instDecidableIff] then
    bytes ← mergeKexp decisionSlice bytes policy
  if uses b [`Int.decEq,`Int.toNat,`Int.emod,`Int.tmod,`Int.shiftLeft,`Int.shiftRight] then
    bytes ← mergeKexp intSlice bytes policy
  if uses b [``Support.leTrans,``Support.ltTrans,``Support.ltLe,``Support.leLt] then
    bytes ← mergeKexp orderSlice bytes policy
  match floor with
  | .none => pure ()
  | .propext => bytes ← mergeKexp propExtSlice bytes policy
  | .constructive => bytes ← mergeKexp funExtSlice bytes policy
  | .std => throw "external proof in closed module"
  return (bytes,floor)

def emitStandalone (baseKexp : ByteArray) (m : CheckedModule) :
    Except String (ByteArray × PolicyFloor) := do
  let (delta,floor) ← emitDelta m
  return (← mergeKexp baseKexp delta (flags floor),floor)

end LambekLang.PSTT.ToKexp
