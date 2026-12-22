import LambekLang.PSTT.Syntax

namespace LambekLang.PSTT
abbrev Res := Except String

def Ty.numeric (t : Ty) : Bool :=
  [.u8,.u16,.u32,.u64,.i8,.i16,.i32,.i64,.usize,.nat,.int].contains t

def Ty.base : String → Option Ty
  | "U8" => some .u8 | "U16" => some .u16 | "U32" => some .u32 | "U64" => some .u64
  | "I8" => some .i8 | "I16" => some .i16 | "I32" => some .i32 | "I64" => some .i64
  | "Usize" => some .usize | "Bool" => some .bool | "Nat" => some .nat | "Int" => some .int
  | "Unit" => some .unit | "Prop" => some .prop
  | "PoolMap" => some .poolMap | "WorldPerm" => some .worldPerm
  | _ => none

def Ty.inst (s : Params) : Ty → Ty
  | .tvar x => (s.lookup x).getD (.tvar x)
  | .seq t => .seq (t.inst s)
  | .opt t => .opt (t.inst s)
  | .data n ts => .data n (ts.map (Ty.inst s))
  | .arrow a b => .arrow (a.inst s) (b.inst s)
  | .prod a b => .prod (a.inst s) (b.inst s)
  | t => t

def Kind.inst (s : Params) : Kind → Kind
  | .val t => .val (t.inst s)
  | .large => .large

def Ty.known (c : Context) : Ty → Bool
  | .tvar x => c.tvars.contains x
  | .data n ts => ts.isEmpty && c.globals.enums.any (·.name == n)
  | .seq t | .opt t => t.known c
  | .arrow a b | .prod a b => a.known c && b.known c
  | _ => true

def checkTy (c : Context) (t : Ty) : Res Unit := do
  unless t.sort?.isSome && t.known c do throw "ill-formed type or non-Set argument"

def typeArgs (c : Context) (h : Ast.GhostHeader) (args : List Ty) : Res Params := do
  unless args.length == h.typeParams.length do throw "wrong number of type arguments"
  let mut out := #[]
  for (x,b) in h.typeParams, t in args do
    checkTy c t
    unless t.sortOf == .set do throw "type argument must be a Set"
    if b == some "Inhabited" then
      if let .tvar v := t then
        unless c.inhabited.contains v do throw "missing Inhabited constraint"
      else unless t.numeric || t == .bool || t == .unit || (t matches .seq _ | .opt _) do
        throw "missing nonempty witness"
    out := out.push (x,t)
  return out.toList

def resolveTy (c : Context) (e : Ast.GhostTy) : Res Ty := do
  let t ← (show Res Ty from match e with
    | .arrow a b => do pure (Ty.arrow (← resolveTy c a) (← resolveTy c b))
    | .prod a b => do pure (Ty.prod (← resolveTy c a) (← resolveTy c b))
    | .named n args => do
      let ts ← args.mapM (resolveTy c)
      if ts.isEmpty then
        if let some t := Ty.base n then return t
        if c.tvars.contains n then return .tvar n
        if c.globals.enums.any (·.name == n) then return .data n []
      if let [t] := ts then
        if n == "Seq" || n == "List" then return .seq t
        if n == "Opt" then return .opt t
      let some d := c.globals.aliases.find? (·.header.name == n) | throw s!"unknown type {n}"
      return d.body.inst (← typeArgs c d.header ts))
  checkTy c t
  return t

def Term.ty (e : Term) : Res Ty := do
  let .val t := e.kind | throw "large proposition cannot inhabit Prop"
  return t

def Term.require (e : Term) (k : Kind) : Res Unit := do
  unless e.kind == k || (k == .large && e.kind.isProp) do throw "type or proposition size mismatch"

def form (op : String) (a b : Term) : Term :=
  .prim op (.formula (a.kind == .large || b.kind == .large)) [a,b]
def eqn (a b : Term) : Term :=
  .prim "==" (.formula (match a.kind with
    | .val t => t != .prop && t.sortOf == .col
    | _ => true)) [a,b]
def truth (b : Bool) : Term := .prim (if b then "true" else "false") (.val .prop) []
def neg (a : Term) := form "->" a (truth false)
def quant (all : Bool) (t : Ty) (body : Term) : Term :=
  .mk (.quant all t) (.formula (t.sortOf == .col || body.kind == .large)) [body]

def Op.depth : Op → Nat | .lam _ | .quant .. => 1 | _ => 0
def Op.inst (s : Params) : Op → Op
  | .lam t => .lam (t.inst s)
  | .quant b t => .quant b (t.inst s)
  | .call n ts => .call n (ts.map (Ty.inst s))
  | op => op

def Term.shift (amount depth : Nat) : Term → Term
  | .mk (.bound i) k [] => .mk (.bound (if i >= depth then i+amount else i)) k []
  | .mk op k es => .mk op k (es.map (Term.shift amount (depth + op.depth)))

/-- Simultaneous substitution of arguments and type parameters. Shift ambient
    indices when unfolding a call beneath another binder. -/
def Term.instAux (s : Params) (vs : Facts) (depth : Nat) : Term → Term
  | .mk (.var x) k [] =>
    match vs.lookup x with
    | some arg => if depth == 0 then arg else arg.shift depth 0
    | none => .mk (.var x) (k.inst s) []
  | .mk op k es => .mk (op.inst s) (k.inst s) (es.map (Term.instAux s vs (depth + op.depth)))

def Term.inst (s : Params) (vs : Facts) (e : Term) : Term := instAux s vs 0 e

def Term.openAt (arg : Term) (depth : Nat) : Term → Term
  | .mk (.bound i) k [] =>
    if i == depth then (if depth == 0 then arg else arg.shift depth 0)
    else .mk (.bound (if i > depth then i-1 else i)) k []
  | .mk op k es => .mk op k (es.map (Term.openAt arg (depth + op.depth)))

/-- Both sides of a rewrite are closed with respect to the surrounding binders.
    With no replacement this abstracts the selected term into a new binder. -/
def Term.replace (lhs : Term) (rhs : Option Term) (depth : Nat) : Term → Term
  | e@(.mk op k es) =>
    if e == lhs then rhs.getD (.mk (.bound depth) k [])
    else .mk op k (es.map (Term.replace lhs rhs (depth + op.depth)))

def Term.containsOp (key : Op) : Term → Bool
  | .mk op _ es => op == key || es.any (Term.containsOp key)

def Term.calls (name : String) : Term → Bool
  | .mk op _ es =>
    (match op with | .call n _ => n == name | _ => false) || es.any (Term.calls name)

def Term.uses (i : Nat) : Term → Bool
  | .mk op _ es => op == .bound i || es.any (Term.uses (i + op.depth))

def forallVar (x : String) (t : Ty) (p : Term) :=
  quant true t (Term.replace (.var x t) none 0 p)

def close (params : Params) (req : Facts) (p : Term) : Term := Id.run do
  let mut body := p
  for (_,q) in req.reverse do body := form "->" q body
  for (x,t) in params.reverse do body := forallVar x t body
  return body

def conjunction (ps : List Term) : Term :=
  match ps with
  | [] => truth true
  | [p] => p
  | p :: qs => form "&&" p (conjunction qs)

def unfoldCall (c : Context) (n : String) (ts : List Ty) (es : List Term) : Res Term := do
  let some d := c.globals.specs.find? (·.header.name == n) | throw "undefined spec"
  let s ← typeArgs c d.header ts
  return d.body.inst s ((d.params.map Prod.fst).zip es)

/-- Share the node budget across siblings. Bounding only the depth of a
    definition chain would allow exponential expansion through duplication. -/
private def reduceAux (c : Context) (fuel remaining : Nat) (e : Term) : Res (Term × Nat) := do
  if remaining == 0 then throw "conversion size exceeded"
  match fuel with
  | 0 => throw "conversion depth exceeded"
  | f+1 =>
    let .mk op k args := e
    let mut budget := remaining - 1
    let mut children := #[]
    for arg in args do
      let (child,left) ← reduceAux c f budget arg
      children := children.push child
      budget := left
    let es := children.toList
    match op, es with
    | .call n ts, _ => reduceAux c f budget (← unfoldCall c n ts es)
    | .prim "app", [.mk (.lam _) _ [body], a] => reduceAux c f budget (Term.openAt a 0 body)
    | .lam _, [.mk (.prim "app") _ [fn,.mk (.bound 0) _ []]] =>
      if !fn.uses 0 then return (Term.openAt (truth true) 0 fn,budget)
      return (.mk op k es,budget)
    | _, _ => return (.mk op k es,budget)

def reduce (c : Context) (fuel : Nat) (e : Term) : Res Term := do
  return (← reduceAux c fuel 16384 e).1

def defEq (c : Context) (a b : Term) : Res Unit := do
  if a == b then return
  unless (← reduce c 128 a) == (← reduce c 128 b) do throw "definitional equality failed"

def Context.fresh (c : Context) (x : String) : Res Unit := do
  if x.isEmpty || ["result","true","false"].contains x ||
      (c.vars.lookup x).isSome || (c.facts.lookup x).isSome then throw s!"invalid binder {x}"

def Context.bindVar (c : Context) (x : String) (t : Ty) : Res Context := do
  c.fresh x
  checkTy c t
  return { c with vars := (x,t) :: c.vars }

def Context.assume (c : Context) (x : String) (p : Term) : Res Context := do
  c.fresh x
  p.require .large
  return { c with facts := (x,p) :: c.facts }

end LambekLang.PSTT
