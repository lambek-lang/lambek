import LambekLang.Ast

namespace LambekLang.PSTT

inductive «Sort» where
  | type | proposition | largeType | largeProposition
deriving BEq, Inhabited

inductive Ty where
  | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64 | usize
  | bool | unit | nat | int | poolMap | worldPerm | prop
  | tvar (name : String)
  | data (name : String) (params : List Ty)
  | subobj (name : String) (params : List Ty) (large : Bool)
  | quot (name : String) (params : List Ty)
  | seq (elem : Ty) | opt (elem : Ty)
  | arrow (dom cod : Ty) | prod (left right : Ty)
deriving BEq, Inhabited

/-- Only .type and .largeType are type sorts. A malformed raw former has no sort. -/
def Ty.sort? : Ty → Option «Sort»
  | .subobj _ _ large => some (if large then .largeType else .type)
  | .prop => some .largeType
  | .seq t | .opt t => if t.sort? == some .type then some .type else none
  | .data _ ts | .quot _ ts => if ts.all (fun t => t.sort? == some .type) then some .type else none
  | .arrow a b => if a.sort? == some .type then b.sort? else none
  | .prod a b => do
    let x ← a.sort?
    let y ← b.sort?
    return if x == .type && y == .type then .type else .largeType
  | _ => some .type

/-- On checked types. Raw input must pass sort? before entering the context. -/
def Ty.sortOf (t : Ty) : «Sort» := t.sort?.getD .largeProposition

/-- A large formula has no first-class type, even though its erasure is Prop. -/
inductive Kind where
  | val (ty : Ty)
  | large
deriving BEq, Inhabited

def Kind.isProp (k : Kind) := k == .val .prop || k == .large
def Kind.formula (large : Bool) : Kind := if large then .large else .val .prop

/-- The value arguments of a lemma are ordinary children of the constructor,
    so all binder operations act on them just as they do on the representative. -/
inductive SubobjWitness where
  | decide
  | hyp (name : String)
  | lemma (name : String) (types : List Ty) (premises : List String)
deriving BEq, Inhabited

inductive Op where
  | var (name : String) | bound (index : Nat) | lit (n : Nat)
  | prim (name : String)
  | call (name : String) (types : List Ty)
  | ctor (name : String)
  | lam (ty : Ty) | quant (all : Bool) (ty : Ty)
  | subobjMk (witness : SubobjWitness)
  | subobjVal
  | quotMk (name : String) (types : List Ty)
  | quotLift (name : String) (types : List Ty) (respects : String) (binary : Bool)
  | matchExpr (scrutTy : Ty) (ctors : List (String × Nat))
  | input (name : String) -- function entry even when shadowed by a loop header
  | snapshot (name : String) (entry put : Bool)
deriving BEq, Inhabited

/-- Locally nameless. Lambda, quantifier, and match-arm bodies bind indices.
    Small formulas are terms of type Proposition. Proofs never occur inside terms. -/
inductive Term where
  | mk (op : Op) (kind : Kind) (args : List Term)
deriving BEq, Inhabited

def Term.kind : Term → Kind | .mk _ k _ => k
def Term.var (x : String) (t : Ty) : Term := .mk (.var x) (.val t) []
def Term.prim (op : String) (k : Kind) (args : List Term) : Term := .mk (.prim op) k args
abbrev PropExpr := Term
abbrev Params := List (String × Ty)
abbrev Facts := List (String × PropExpr)

inductive PolicyFloor where
  | none | propext | constructive | std
deriving BEq, Inhabited

def PolicyFloor.join : PolicyFloor → PolicyFloor → PolicyFloor
  | .std, _ | _, .std => .std
  | .constructive, _ | _, .constructive => .constructive
  | .propext, _ | _, .propext => .propext
  | _, _ => .none

inductive Goal where
  | proves (p : PropExpr)
  | value (ty : Ty)
deriving BEq, Inhabited

def Goal.sortOf : Goal → «Sort»
  | .proves p => if p.kind == .large then .largeProposition else .proposition
  | .value t => t.sortOf

/-- Closed instruction set. Premises, including intermediate conclusions, are
    stored in order on the enclosing node. No implicit term or type arguments. -/
inductive Rule where
  | var (name : String)
  | lemmaRef (name : String) (types : List Ty)
  | preludeRef (name : String) (types : List Ty)
  | app (arg : Option Term) -- none for modus ponens
  | lam (name : String)
  | letIn (name : String)
  | eqRefl | eqSymm | eqTrans | eqSubst (reverse : Bool) | congrArg (fn : Term)
  | ifPos (cond a b : Term)
  | ifNeg (cond a b : Term)
  | andIntro | andLeft | andRight | orInl | orInr | orElim
  | exIntro (witness : Term) | exElim
  | falseElim | trueIntro | iffIntro | iffMp | iffMpr
  | propExt | funExt | natRec (x : String) (generalize : List String)
  | listRec (x : String) (generalize : List String)
  | boolCases (term : Term) | optCases (term : Term) | listCases (term : Term)
  | enumCases (term : Term)
  | subobjProp (term : Term) | subobjExt
  | quotInd (term : Term) | quotSound | quotExact
  | decIf (cond : Term)
  | byAutoPlaceholder | byDecide
  | externRef (prover : Ast.Prover) (symbol : String)
  | unfoldDef (name : String)
  | trans -- ordered, implication and equivalence chains
deriving Inhabited

inductive CoreProofTerm where
  | node (goal : Goal) (rule : Rule) (premises : List CoreProofTerm)
deriving Inhabited

def CoreProofTerm.goal : CoreProofTerm → Goal | .node g .. => g
def prove (p : Term) (r : Rule) (ps : List CoreProofTerm := []) : CoreProofTerm :=
  .node (.proves p) r ps

inductive SpecKind where
  | func | prop | largeProp
deriving BEq, Inhabited

structure CheckedSpec where
  kind : SpecKind
  header : Ast.GhostHeader
  params : Params
  result : Kind
  body : Term
  recParam : Option Nat := none
  floor : PolicyFloor := .none

structure Alias where
  header : Ast.GhostHeader
  large : Bool := false
  body : Ty

inductive QuotRel where
  | perm (elem : Ty)
  | eq (base : Ty)
  | spec (name : String) (types : List Ty)
deriving BEq, Inhabited

structure QuotDecl where
  header : Ast.GhostHeader
  base : Ty
  rel : QuotRel
  equiv : Ast.QuotEquiv
deriving BEq, Inhabited

structure SubobjDecl where
  header : Ast.GhostHeader
  large : Bool
  base : Ty
  pred : Term -- bound 0 ranges over base, including LargeType carriers
  witness : Option String
deriving BEq, Inhabited

structure CheckedProof where
  header : Ast.GhostHeader
  params : Params
  requires : Facts
  ensures : List PropExpr
  statement : PropExpr
  term : CoreProofTerm
  floor : PolicyFloor
  pending : Bool
  external : Option (Ast.Prover × String)
  inhabited : List String

inductive Regime where
  | unique | uninit | read (q : Ast.Tokens) | pool | atomic (q : Ast.Tokens)
  | wand | consumed
deriving BEq, Inhabited

structure Capability where
  regime : Regime
  ty : Ty
  region : String := ""
deriving Inhabited

abbrev Caps := List (String × Capability)

structure Snapshots where
  entry : Caps := []
  current : Caps := []
  inputs : Params := []
  result : Option Ty := none
  allowOld : Bool := false
  atEntry : Bool := false
deriving Inhabited

inductive CheckedAnnotation where
  | invariant (p : PropExpr)
  | decreases (measure : Term)
  | unreachable (reason : Ast.DeadReason)

structure Site where
  path : List Nat
  locals : Params
  caps : Caps
  annotation : CheckedAnnotation

structure CheckedFunc where
  name : String
  snapshots : Snapshots
  requires : Facts
  ensures : List PropExpr
  sites : List Site

structure EnumSig where
  name : String
  ctors : List (String × List Ty)

inductive DeclRef where
  | enum (name : String)
  | alias (name : String)
  | subobj (name : String)
  | quot (name : String)
  | spec (name : String)
  | proof (name : String)
deriving BEq, Inhabited

structure CheckedModule where
  pkg : String := ""
  enums : List EnumSig := []
  aliases : List Alias := []
  subobjs : List SubobjDecl := []
  quots : List QuotDecl := []
  specs : List CheckedSpec := []
  proofs : List CheckedProof := []
  funcs : List CheckedFunc := []
  order : List DeclRef := []
  wordBits : Nat := 64
deriving Inhabited

structure Context where
  globals : CheckedModule := {}
  tvars : List String := []
  inhabited : List String := []
  vars : Params := []
  facts : Facts := []
  snapshots : Option Snapshots := none
deriving Inhabited

end LambekLang.PSTT
