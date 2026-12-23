import LambekLang.PSTT.Syntax

namespace LambekLang.PSTT
abbrev Res := Except String

def Ty.numeric (t : Ty) : Bool :=
  [.u8, .u16, .u32, .u64, .i8, .i16, .i32, .i64, .usize, .nat, .int].contains t

def Ty.base : String → Option Ty
  | "U8" => some .u8 | "U16" => some .u16 | "U32" => some .u32 | "U64" => some .u64
  | "I8" => some .i8 | "I16" => some .i16 | "I32" => some .i32 | "I64" => some .i64
  | "Usize" => some .usize | "Bool" => some .bool | "Nat" => some .nat | "Int" => some .int
  | "Unit" => some .unit | "Proposition" => some .prop
  | "PoolMap" => some .poolMap | "WorldPerm" => some .worldPerm
  | _ => none

def Ty.inst (s : Params) : Ty → Ty
  | .tvar x => (s.lookup x).getD (.tvar x)
  | .seq t => .seq (t.inst s)
  | .opt t => .opt (t.inst s)
  | .data n ts => .data n (ts.map (Ty.inst s))
  | .subobj n ts l => .subobj n (ts.map (Ty.inst s)) l
  | .quot n ts => .quot n (ts.map (Ty.inst s))
  | .arrow a b => .arrow (a.inst s) (b.inst s)
  | .prod a b => .prod (a.inst s) (b.inst s)
  | t => t

def Kind.inst (s : Params) : Kind → Kind
  | .val t => .val (t.inst s)
  | .large => .large

def Ty.isInhabited (c : Context) (fuel : Nat := 16) : Ty → Bool
  | .tvar v => c.inhabited.contains v
  | .seq _ | .opt _ | .bool | .unit => true
  | .subobj n ts l =>
    match fuel with
    | 0 => false
    | f + 1 =>
      (c.globals.subobjs.find? (·.header.name == n)).any fun d =>
        d.large == l && d.witness.isSome && d.header.typeParams.length == ts.length &&
          (d.header.typeParams.zip ts).all fun ((_, b), t) =>
            t.sortOf == .type && (b != some "Inhabited" || t.isInhabited c f)
  | .quot n ts =>
    match fuel with
    | 0 => false
    | f + 1 =>
      (c.globals.quots.find? (·.header.name == n)).any fun q =>
        let sub := (q.header.typeParams.map Prod.fst).zip ts
        (q.base.inst sub).isInhabited c f
  | .prod a b => a.isInhabited c fuel && b.isInhabited c fuel
  | t => t.numeric

def Ty.known (c : Context) : Ty → Bool
  | .tvar x => c.tvars.contains x
  | .data n ts => ts.isEmpty && c.globals.enums.any (·.name == n)
  | .subobj n ts l =>
    (c.globals.subobjs.find? (·.header.name == n)).any fun d =>
      d.large == l && d.header.typeParams.length == ts.length &&
      ts.all (fun t => t.sortOf == .type && t.known c) &&
      (d.header.typeParams.zip ts).all fun ((_, b), t) => b != some "Inhabited" || t.isInhabited c
  | .quot n ts =>
    (c.globals.quots.find? (·.header.name == n)).any fun q =>
      q.header.typeParams.length == ts.length && ts.all (Ty.known c)
  | .seq t | .opt t => t.known c
  | .arrow a b | .prod a b => a.known c && b.known c
  | _ => true

def checkTy (c : Context) (t : Ty) : Res Unit := do
  unless t.sort?.isSome && t.known c do throw "ill-formed type or non-Type argument"

def typeArgs (c : Context) (h : Ast.GhostHeader) (args : List Ty) : Res Params := do
  unless args.length == h.typeParams.length do throw "wrong number of type arguments"
  let mut out := #[]
  for (x, b) in h.typeParams, t in args do
    checkTy c t
    unless t.sortOf == .type do throw "type argument must be a Type"
    if b == some "Inhabited" then
      unless t.isInhabited c do
        throw (if t matches .tvar _ then "missing Inhabited constraint" else "missing nonempty witness")
    out := out.push (x, t)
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
        if n == "Sequence" then return .seq t
        if n == "Option" then return .opt t
      if let some d := c.globals.subobjs.find? (·.header.name == n) then
        discard <| typeArgs c d.header ts
        return .subobj n ts d.large
      if let some q := c.globals.quots.find? (·.header.name == n) then
        discard <| typeArgs c q.header ts
        return .quot n ts
      let some d := c.globals.aliases.find? (·.header.name == n) | throw s!"unknown type {n}"
      return d.body.inst (← typeArgs c d.header ts))
  checkTy c t
  return t

def Term.ty (e : Term) : Res Ty := do
  let .val t := e.kind | throw "large proposition cannot inhabit Proposition"
  return t

def Term.require (e : Term) (k : Kind) : Res Unit := do
  unless e.kind == k || (k == .large && e.kind.isProp) do throw "type or proposition size mismatch"

def form (op : String) (a b : Term) : Term :=
  .prim op (.formula (a.kind == .large || b.kind == .large)) [a, b]
def eqn (a b : Term) : Term :=
  .prim "==" (.formula (match a.kind with
    | .val t => t != .prop && t.sortOf == .largeType
    | _ => true)) [a, b]
def truth (b : Bool) : Term := .prim (if b then "true" else "false") (.val .prop) []
def neg (a : Term) := form "->" a (truth false)
def quant (all : Bool) (t : Ty) (body : Term) : Term :=
  .mk (.quant all t) (.formula (t.sortOf == .largeType || body.kind == .large)) [body]

def Op.childDepth : Op → Nat → Nat
  | .lam _, _ | .quant .., _ => 1
  | .matchExpr _ cs, idx => if idx == 0 then 0 else (cs[idx - 1]?.map Prod.snd).getD 0
  | _, _ => 0

def Op.depth : Op → Nat | .lam _ | .quant .. => 1 | _ => 0

def Op.inst (s : Params) : Op → Op
  | .lam t => .lam (t.inst s)
  | .quant b t => .quant b (t.inst s)
  | .call n ts => .call n (ts.map (Ty.inst s))
  | .subobjMk (.lemma n ts hs) => .subobjMk (.lemma n (ts.map (Ty.inst s)) hs)
  | .quotMk n ts => .quotMk n (ts.map (Ty.inst s))
  | .quotLift n ts r b => .quotLift n (ts.map (Ty.inst s)) r b
  | .matchExpr t cs => .matchExpr (t.inst s) cs
  | op => op

mutual
def Term.shift (amount depth : Nat) : Term → Term
  | .mk (.bound i) k [] => .mk (.bound (if i >= depth then i + amount else i)) k []
  | .mk op k es => .mk op k (shiftList amount depth op 0 es)

private def shiftList (amount depth : Nat) (op : Op) (idx : Nat) : List Term → List Term
  | [] => []
  | a :: as => Term.shift amount (depth + op.childDepth idx) a :: shiftList amount depth op (idx + 1) as
end

mutual
/-- Simultaneous substitution of arguments and type parameters. Shift ambient
    indices when unfolding a call beneath another binder. -/
def Term.instAux (s : Params) (vs : Facts) (depth : Nat) : Term → Term
  | .mk (.var x) k [] =>
    match vs.lookup x with
    | some arg => if depth == 0 then arg else arg.shift depth 0
    | none => .mk (.var x) (k.inst s) []
  | .mk op k es => .mk (op.inst s) (k.inst s) (instList s vs depth op 0 es)

private def instList (s : Params) (vs : Facts) (depth : Nat) (op : Op) (idx : Nat) : List Term → List Term
  | [] => []
  | a :: as => Term.instAux s vs (depth + op.childDepth idx) a :: instList s vs depth op (idx + 1) as
end

def Term.inst (s : Params) (vs : Facts) (e : Term) : Term := instAux s vs 0 e

mutual
def Term.openAt (arg : Term) (depth : Nat) : Term → Term
  | .mk (.bound i) k [] =>
    if i == depth then (if depth == 0 then arg else arg.shift depth 0)
    else .mk (.bound (if i > depth then i - 1 else i)) k []
  | .mk op k es => .mk op k (openList arg depth op 0 es)

private def openList (arg : Term) (depth : Nat) (op : Op) (idx : Nat) : List Term → List Term
  | [] => []
  | a :: as => Term.openAt arg (depth + op.childDepth idx) a :: openList arg depth op (idx + 1) as
end

mutual
/-- Both sides of a rewrite are closed with respect to the surrounding binders.
    With no replacement this abstracts the selected term into a new binder. -/
def Term.replace (lhs : Term) (rhs : Option Term) (depth : Nat) : Term → Term
  | e@(.mk op k es) =>
    if e == lhs then rhs.getD (.mk (.bound depth) k [])
    else .mk op k (replaceList lhs rhs depth op 0 es)

private def replaceList (lhs : Term) (rhs : Option Term) (depth : Nat) (op : Op) (idx : Nat) : List Term → List Term
  | [] => []
  | a :: as => Term.replace lhs rhs (depth + op.childDepth idx) a :: replaceList lhs rhs depth op (idx + 1) as
end

/-- Abstract a list of free variables `[x0, x1, ...]` so `x0` becomes `bound 0`,
    `x1` becomes `bound 1`, etc. -/
def abstractVars (vars : Params) (body : Term) : Term :=
  vars.foldr (fun (x, t) acc => Term.replace (.var x t) none 0 (acc.shift 1 0)) body

mutual
/-- Simultaneous capture-avoiding opening of `bound 0 .. bound (args.length - 1)`. -/
def openManyAux (args : List Term) (depth : Nat) : Term → Term
  | .mk (.bound i) k [] =>
    if i >= depth then
      let idx := i - depth
      if h : idx < args.length then
        let arg := args[idx]
        if depth == 0 then arg else arg.shift depth 0
      else .mk (.bound (i - args.length)) k []
    else .mk (.bound i) k []
  | .mk op k es => .mk op k (openManyList args depth op 0 es)

private def openManyList (args : List Term) (depth : Nat) (op : Op) (idx : Nat) : List Term → List Term
  | [] => []
  | a :: as => openManyAux args (depth + op.childDepth idx) a :: openManyList args depth op (idx + 1) as
end

def openMany (args : List Term) (body : Term) : Term :=
  if args.isEmpty then body else openManyAux args 0 body

def Term.containsOp (key : Op) : Term → Bool
  | .mk op _ es => op == key || es.any (Term.containsOp key)

def Term.calls (name : String) : Term → Bool
  | .mk op _ es =>
    (match op with | .call n _ => n == name | _ => false) || es.any (Term.calls name)

mutual
def Term.uses (i : Nat) : Term → Bool
  | .mk op _ es => op == .bound i || usesList i op 0 es

private def usesList (i : Nat) (op : Op) (idx : Nat) : List Term → Bool
  | [] => false
  | a :: as => Term.uses (i + op.childDepth idx) a || usesList i op (idx + 1) as
end

def forallVar (x : String) (t : Ty) (p : Term) :=
  quant true t (Term.replace (.var x t) none 0 p)

def close (params : Params) (req : Facts) (p : Term) : Term := Id.run do
  let mut body := p
  for (_, q) in req.reverse do body := form "->" q body
  for (x, t) in params.reverse do body := forallVar x t body
  return body

def conjunction (ps : List Term) : Term :=
  match ps with
  | [] => truth true
  | [p] => p
  | p :: qs => form "&&" p (conjunction qs)

def subobjParts (c : Context) (t : Ty) : Res (Ty × Term) := do
  let .subobj n ts l := t | throw "expected a subobject"
  let some d := c.globals.subobjs.find? (·.header.name == n) | throw s!"unknown subobject {n}"
  unless d.large == l do throw "subobject sort mismatch"
  let sub ← typeArgs c d.header ts
  return (d.base.inst sub, d.pred.inst sub [])

def subobjVal (c : Context) (a : Term) : Res Term := do
  let (base, _) ← subobjParts c (← a.ty)
  return .mk .subobjVal (.val base) [a]

def subobjProp (c : Context) (a : Term) : Res Term := do
  let (_, pred) ← subobjParts c (← a.ty)
  return Term.openAt (← subobjVal c a) 0 pred

def quotLookup (c : Context) (name : String) (ts : List Ty) : Res (QuotDecl × Params × Ty) := do
  let some q := c.globals.quots.find? (·.header.name == name) | throw s!"unknown quotient {name}"
  let sub ← typeArgs c q.header ts
  return (q, sub, q.base.inst sub)

def quotRelProp (q : QuotDecl) (sub : Params) (a b : Term) : Term :=
  match q.rel with
  | .perm _ => Term.prim "Perm" (.val .prop) [a, b]
  | .eq _ => eqn a b
  | .spec n ts => .mk (.call n (ts.map (Ty.inst sub))) (.val .prop) [a, b]

def unfoldCall (c : Context) (n : String) (ts : List Ty) (es : List Term) : Res Term := do
  let some d := c.globals.specs.find? (·.header.name == n) | throw "undefined spec"
  let s ← typeArgs c d.header ts
  return d.body.inst s ((d.params.map Prod.fst).zip es)

private def isCtorHead : Term → Bool
  | .mk (.ctor _) _ _ => true
  | .mk (.lit _) (.val .nat) [] => true
  | _ => false

private def ctorParts : Term → Option (String × List Term)
  | .mk (.ctor n) _ xs => some (n, xs)
  | .mk (.lit 0) (.val .nat) [] => some ("zero", [])
  | .mk (.lit (n + 1)) (.val .nat) [] => some ("succ", [.mk (.lit n) (.val .nat) []])
  | _ => none

/-- Share the node budget across siblings. Recursive definitions only unfold
    when their decreasing argument is in constructor head form (iota-reduction),
    and quotient lifts beta-reduce on representatives. -/
private def reduceAux (c : Context) (fuel remaining : Nat) (e : Term) : Res (Term × Nat) := do
  if remaining == 0 then throw "conversion size exceeded"
  match fuel with
  | 0 => throw "conversion depth exceeded"
  | f+1 =>
    let .mk op k args := e
    let mut budget := remaining - 1
    let mut children := #[]
    for arg in args do
      let (child, left) ← reduceAux c f budget arg
      children := children.push child
      budget := left
    let es := children.toList
    match op, es with
    | .call n ts, _ =>
      let some d := c.globals.specs.find? (·.header.name == n) | throw "undefined spec"
      let shouldUnfold := match d.recParam with
        | none => true
        | some idx => (es[idx]?).any isCtorHead
      if shouldUnfold then
        reduceAux c f budget (← unfoldCall c n ts es)
      else
        return (.mk op k es, budget)
    | .matchExpr _ cs, scrut :: arms =>
      if let some (cname, cargs) := ctorParts scrut then
        if let some idx := cs.findIdx? (·.1 == cname) then
          if let some branch := arms[idx]? then
            return ← reduceAux c f budget (openMany cargs branch)
      return (.mk op k es, budget)
    | .subobjVal, [.mk (.subobjMk _) _ (a :: _)] => return (a, budget)
    | .quotLift qName ts _ false, [fn, .mk (.quotMk mName _) _ [rep]] =>
      if qName == mName then
        let _ ← quotLookup c qName ts
        return ← reduceAux c f budget (Term.prim "app" k [fn, rep])
      return (.mk op k es, budget)
    | .quotLift qName ts _ true, [fn, .mk (.quotMk m1 _) _ [a], .mk (.quotMk m2 _) _ [b]] =>
      if qName == m1 && qName == m2 then
        let (_, _, baseTy) ← quotLookup c qName ts
        let retTy ← Term.ty (.mk op k es)
        let row := Term.prim "app" (.val (.arrow baseTy retTy)) [fn, a]
        return ← reduceAux c f budget (Term.prim "app" k [row, b])
      return (.mk op k es, budget)
    | .prim "app", [.mk (.lam _) _ [body], a] => reduceAux c f budget (Term.openAt a 0 body)
    | .lam _, [.mk (.prim "app") _ [fn, .mk (.bound 0) _ []]] =>
      if !fn.uses 0 then return (Term.openAt (truth true) 0 fn, budget)
      return (.mk op k es, budget)
    | _, _ => return (.mk op k es, budget)

def reduce (c : Context) (fuel : Nat) (e : Term) : Res Term := do
  return (← reduceAux c fuel 16384 e).1

def defEq (c : Context) (a b : Term) : Res Unit := do
  if a == b then return
  unless (← reduce c 128 a) == (← reduce c 128 b) do throw "definitional equality failed"

def Context.fresh (c : Context) (x : String) : Res Unit := do
  if x.isEmpty || ["result", "true", "false"].contains x ||
      (c.vars.lookup x).isSome || (c.facts.lookup x).isSome then throw s!"invalid binder {x}"

def Context.bindVar (c : Context) (x : String) (t : Ty) : Res Context := do
  c.fresh x
  checkTy c t
  return { c with vars := (x, t) :: c.vars }

def Context.assume (c : Context) (x : String) (p : Term) : Res Context := do
  c.fresh x
  p.require .large
  return { c with facts := (x, p) :: c.facts }

end LambekLang.PSTT
