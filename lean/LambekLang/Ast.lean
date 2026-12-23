namespace LambekLang.Ast

abbrev Tokens := List String

inductive GhostTy where
  | named (name : String) (args : List GhostTy)
  | prod (left right : GhostTy)
  | arrow (dom cod : GhostTy)
deriving BEq, Inhabited

abbrev GhostParams := List (String × GhostTy)

inductive Pattern where
  | ctor (name : String) (args : List Pattern)
  | quot (rep : Pattern)
  | lit (value : Nat)
deriving BEq, Inhabited

inductive GhostExpr where
  | var (name : String)
  | lit (n : Nat)
  | result
  | val (cap : GhostExpr) (target : Option GhostExpr)
  | old (e : GhostExpr)
  | put (wand : GhostExpr)
  | field (obj : GhostExpr) (name : String)
  | index (obj idx : GhostExpr)
  | app (fn : GhostExpr) (args : List GhostExpr)
  | quot (rep : GhostExpr)
  | unary (op : String) (e : GhostExpr)
  | binary (op : String) (lhs rhs : GhostExpr)
  | quant (universal : Bool) (x : String) (ty : GhostTy) (body : GhostExpr)
  | ite (cond yes no : GhostExpr)
  | lam (args : List String) (body : GhostExpr)
  | cases (scrut : GhostExpr) (arms : List (Pattern × GhostExpr))
deriving BEq, Inhabited

structure Contract where
  requires : List (Option String × GhostExpr) := []
  ensures : List GhostExpr := []
deriving BEq, Inhabited

inductive Justification where
  | exact (proof : GhostExpr)
  | refl | symm (proof : GhostExpr) | unfold (name : String)
  | rw (rules : List (Bool × GhostExpr)) -- true reverses the equality
  | ext (proof : Option GhostExpr)
  | auto | decide
deriving BEq, Inhabited

inductive ProofStep where
  | haveFact (name : String) (prop : GhostExpr) (why : Justification)
  | assert (prop : GhostExpr)
  | assume (name : String) (typeOrProp : GhostExpr)
  | obtain (names : List String) (fromTerm : GhostExpr)
  | split (left right : List ProofStep)
  | showGoal (prop : GhostExpr) (why : Justification)
  | casesIf (hyp : Option String) (cond : GhostExpr) (yes no : List ProofStep)
  | cases (terms : List GhostExpr) (arms : List (List Pattern × List ProofStep))
  | induction (var : String) (generalized : List String) (arms : List (List Pattern × List ProofStep))
  | calc (lhs : GhostExpr) (links : List (String × GhostExpr × Justification))
deriving BEq, Inhabited

inductive Prover where
  | lean | isabelle
deriving BEq, Inhabited

inductive ProofBody where
  | steps (body : List ProofStep)
  | external (prover : Prover) (symbol : String)
deriving BEq, Inhabited

structure GhostHeader where
  isPublic : Bool
  name : String
  typeParams : List (String × Option String)
deriving BEq, Inhabited

inductive QuotEquiv where
  | bundle (name : String)
  | laws (refl symm trans : String)
deriving BEq, Inhabited

inductive SpecDecl where
  | inductiveDecl (header : GhostHeader) (ctors : List (String × List GhostTy))
  | typeAlias (header : GhostHeader) (large : Bool) (body : GhostTy)
  | subobj (header : GhostHeader) (large : Bool) (base : GhostTy) (pred : GhostExpr) (witness : Option String)
  | quot (header : GhostHeader) (base relation : GhostTy) (equiv : QuotEquiv)
  | prop (header : GhostHeader) (params : GhostParams) (large : Bool) (body : GhostExpr)
  | func (header : GhostHeader) (params : GhostParams) (result : GhostTy) (body : GhostExpr)
  | proof (header : GhostHeader) (params : GhostParams) (contract : Contract) (body : ProofBody)
deriving BEq, Inhabited

inductive DeadReason where
  | auto
  | proof (expr : GhostExpr)
deriving BEq, Inhabited

inductive Annotation where
  | requires (label : Option String) (prop : GhostExpr)
  | ensures (prop : GhostExpr)
  | invariant (prop : GhostExpr)
  | decreases (measure : GhostExpr)
  | unreachable (reason : DeadReason)
deriving BEq, Inhabited

structure Rail where
  cap : Tokens := []
  spec : List Annotation := []
deriving BEq, Inhabited

inductive Ty where
  | u8 | u16 | u32 | u64 | bool | unit
  | named (name : String)
  | applied (head : String) (args : Tokens)
  | slice (region : String) (elem : Ty)
  | idx (owner : String)
deriving BEq, Inhabited, Repr

inductive Expr where
  | var (name : String)
  | lit (n : Nat)
  | boolLit (b : Bool)
  | str (value : String)
  | call (name : String) (args : List Expr)
  | op (name : String) (indices : List Tokens) (args zero : List Expr) (wits : List Tokens)
  | get (ptr idx : String)
  | unary (op : String) (arg : Expr)
  | bin (op : String) (lhs rhs : Expr)
deriving BEq, Inhabited

abbrev Binding := String × Option Ty
inductive Cmd where
  | bind (lhs : List Binding) (rhs : Expr)
  | store (ptr idx : String) (rhs : Expr)
  | eval (e : Expr)
  | ret (es : List Expr)
  | next (args : List (String × Expr))
  | loop (args : List (Binding × Expr))
  | test (cond : Expr)
  | otherwise
  | inspect (e : Expr)
  | arm (label : String) (noms : List String) (args : List Binding)
deriving BEq, Inhabited

def Cmd.expressions : Cmd → List Expr
  | .store p i e => [.get p i, e]
  | .bind _ e | .eval e | .test e | .inspect e => [e]
  | .ret es => es
  | .next xs => xs.map Prod.snd
  | .loop xs => xs.map Prod.snd
  | _ => []

def Cmd.bindings : Cmd → List Binding
  | .bind bs _ | .arm _ _ bs => bs
  | .loop xs => xs.map Prod.fst
  | _ => []

inductive Stmt where
  | node (cmd : Cmd) (rail : Rail) (body : List Stmt)
deriving BEq, Inhabited

/-- Preserve source indices of the two branches for annotation lookup. -/
structure IndexMatch where
  binder : Binding
  hit : List Stmt
  miss : List Stmt
  missRail : Rail
  hitIdx : Nat
  missIdx : Nat

def indexMatch (p : String) (arms : List Stmt) : Except String IndexMatch := do
  let (hits, misses) := arms.zipIdx.partition fun (a, _) => a matches .node (.arm "Some" ..) ..
  let [(.node (.arm "Some" [] [b]) sr yes, i)] := hits | throw "expected case Some(i)"
  let [(.node (.arm "None" [] []) nr no, j)] := misses | throw "expected case None"
  unless sr == {} && nr.cap.isEmpty && !b.2.any (· != .idx p) do throw "invalid check_index arm"
  return ⟨b, yes, no, nr, i, j⟩

def checkContinue (names : List String) (args : List (String × Expr)) : Except String Unit := do
  if names.isEmpty then throw "continue outside loop"
  unless args.map Prod.fst == names do throw "continue bindings must match loop header in order"

abbrev Quant := List (String × String)
abbrev Fields := List (String × Ty)

structure LayoutArm where
  name : String
  tag : Nat
  fields : List (String × Nat × Ty)
deriving BEq, Inhabited

structure Layout where
  name : String
  pools : Quant
  align : Nat
  size : Nat
  disc : Tokens
  arms : List LayoutArm
deriving BEq, Inhabited

structure PackArm where
  name : String
  quant : Quant
  vals : Fields
  zero : Fields
  caps : Tokens
deriving BEq, Inhabited

structure Pack where
  name : String
  copy : Bool
  pools : Quant
  disc : Tokens
  slots : Nat
  send : Bool
  sync : Bool
  arms : List PackArm
deriving BEq, Inhabited

structure Signature where
  name : String
  quant : Quant
  params : Fields
  results : List Ty
  caps : Tokens
deriving BEq, Inhabited

structure Foreign where
  cc : String
  sig : Signature
  stack : Nat
deriving BEq, Inhabited

structure Static where
  name : String
  align : Nat
  elem : Ty
  hex : String
  relocs : List Tokens
deriving BEq, Inhabited

structure FnDecl where
  publicFn : Bool
  name : String
  regions : List String := []
  quant : Quant := []
  params : List (String × Ty)
  results : List Ty
  rail : Rail
  body : List Stmt
deriving BEq, Inhabited

def FnDecl.result (f : FnDecl) : Ty := f.results.headD .unit

def FnDecl.contract (f : FnDecl) : Contract := Id.run do
  let mut req := #[]
  let mut ens := #[]
  for ann in f.rail.spec do
    match ann with
    | .requires h p => req := req.push (h, p)
    | .ensures p => ens := ens.push p
    | _ => pure ()
  return ⟨req.toList, ens.toList⟩

/-- Infer universally quantified regions in order of first appearance from
    runtime parameters and capability rails when explicit binders are elided. -/
def FnDecl.effectiveRegions (f : FnDecl) : List String := Id.run do
  if !f.quant.isEmpty then return []
  if !f.regions.isEmpty then return f.regions
  let mut out : Array String := #[]
  let add := fun (arr : Array String) (r : String) =>
    if r.isEmpty || r == "static" || arr.contains r then arr else arr.push r
  for (_, t) in f.params do
    match t with
    | .slice r _ => out := add out r
    | .named n =>
      if let [_, r] := n.splitOn "@" then out := add out r
    | _ => pure ()
  for tok in f.rail.cap do
    if let [head, r] := tok.splitOn "@" then
      if ["Memory", "Atomic", "Pool", "PoolRo"].contains head then
        out := add out r
  return out.toList

def FnDecl.region (f : FnDecl) : Option String := f.effectiveRegions.head?

structure Module where
  pkg : String
  specs : List SpecDecl
  funcs : List FnDecl
  layouts : List Layout := []
  packs : List Pack := []
  sigs : List Signature := []
  statics : List Static := []
  externs : List Foreign := []
deriving BEq, Inhabited

def dataOps := ["slt","sle","sar","sext","div_nz","rem_nz","sdiv_nz","srem_nz",
  "br_nz","call_indirect","push_stack","pop_stack","free_cell","uncast_mem","drop_mem",
  "br_uncons_len","cast_pos_val","split_fields","pad_uninit","uninit_pad","load","store",
  "put","take","static_cap","drop_imm","one_len","ptr_split","alloc_cell"]

partial def Expr.isData : Expr → Bool
  | .op .. => true
  | .call f args => dataOps.contains f || args.any Expr.isData
  | .bin _ a b => a.isData || b.isData
  | .unary _ a => a.isData
  | _ => false

partial def Stmt.isData : Stmt → Bool
  | .node c _ body => (c matches .bind (_::_::_) _) || c.expressions.any Expr.isData || body.any Stmt.isData

def FnDecl.isData (f : FnDecl) : Bool :=
  !f.quant.isEmpty || f.results.length > 1 || f.body.any Stmt.isData ||
  (f.params.map Prod.snd ++ f.results).any (fun t => t == .named "NzU64" || t matches .applied ..)

def Module.isData (m : Module) : Bool :=
  !m.layouts.isEmpty || !m.packs.isEmpty || !m.sigs.isEmpty || !m.statics.isEmpty ||
  !m.externs.isEmpty || m.funcs.any FnDecl.isData

def Rail.strip (r : Rail) (caps : Bool) : Rail := if caps then {} else { cap := r.cap }

partial def stripBody (caps : Bool) (xs : List Stmt) : List Stmt :=
  xs.map fun
    | .node c r b => .node c (r.strip caps) (stripBody caps b)

def strip (m : Module) (caps : Bool) : Module :=
  { m with specs := []
           packs := if caps then m.packs.map fun p =>
             { p with arms := p.arms.map fun a => { a with caps := [] } } else m.packs
           sigs := if caps then m.sigs.map (fun s => { s with caps := [] }) else m.sigs
           externs := if caps then m.externs.map fun e =>
             { e with sig := { e.sig with caps := [] } } else m.externs
           funcs := m.funcs.map fun f =>
    { f with rail := f.rail.strip caps, body := stripBody caps f.body } }

def stripSpec (m : Module) := strip m false
def stripCapAndSpec (m : Module) := strip m true
end LambekLang.Ast
