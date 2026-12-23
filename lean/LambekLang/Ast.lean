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
  | slice (region : String) (elem : Ty)
  | idx (owner : String)
deriving BEq, Inhabited, Repr

inductive Expr where
  | var (name : String)
  | lit (n : Nat)
  | boolLit (b : Bool)
  | str (value : String)
  | call (name : String) (args : List Expr)
  | get (ptr idx : String)
  | unary (op : String) (arg : Expr)
  | bin (op : String) (lhs rhs : Expr)
deriving BEq, Inhabited

abbrev Binding := String × Option Ty
inductive Cmd where
  | bind (lhs : Binding) (rhs : Expr)
  | store (ptr idx : String) (rhs : Expr)
  | eval (e : Expr)
  | ret (e : Option Expr)
  | next (args : List Expr)
  | loop (args : List (Binding × Expr))
  | test (cond : Expr)
  | narrow (i : Binding) (cur : Expr) (ptr : String)
  | otherwise
  | inspect (e : Expr)
  | arm (binder : Option String)
deriving BEq, Inhabited

def Cmd.expressions : Cmd → List Expr
  | .store p i e => [.get p i, e]
  | .bind _ e | .eval e | .ret (some e) | .test e | .inspect e => [e]
  | .next es => es
  | .loop xs => xs.map Prod.snd
  | .narrow _ e p => [e, .var p]
  | _ => []

def Cmd.bindings : Cmd → List Binding
  | .bind b _ | .narrow b .. => [b]
  | .loop xs => xs.map Prod.fst
  | .arm (some x) => [(x, none)]
  | _ => []

inductive Stmt where
  | node (cmd : Cmd) (rail : Rail) (body : List Stmt)
deriving BEq, Inhabited

structure FnDecl where
  publicFn : Bool
  name : String
  regions : List String := []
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
deriving BEq, Inhabited

def Rail.strip (r : Rail) (caps : Bool) : Rail := if caps then {} else { cap := r.cap }

partial def stripBody (caps : Bool) (xs : List Stmt) : List Stmt :=
  xs.map fun
    | .node c r b => .node c (r.strip caps) (stripBody caps b)

def strip (m : Module) (caps : Bool) : Module :=
  { m with specs := [], funcs := m.funcs.map fun f =>
    { f with rail := f.rail.strip caps, body := stripBody caps f.body } }

def stripSpec (m : Module) := strip m false
def stripCapAndSpec (m : Module) := strip m true
end LambekLang.Ast
