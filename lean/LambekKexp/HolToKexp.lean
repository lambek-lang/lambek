import LambekKexp.HolPrelude

/-! OpenTheory articles v5/v6. The open terms below are Lean expressions with
locally nameless binders. A HOL variable is interned by (name, type), so
abstract/instantiate and simultaneous substitution preserve alpha equivalence
even when two types become identical. Only closed declarations reach KEXP. -/
namespace LambekKexp.OpenTheory
open Lean LambekKernel.Kexp

private abbrev E := Expr
private def c (n : Name) := mkConst n
private def poly (n : Name) := mkConst n [Level.one]
private def prop := mkSort Level.zero
private def ind := c `Hol.Ind
private def arr (a b : E) := mkForall `_x .default a b
private def eqn (t a b : E) := mkApp3 (poly `Eq) t a b
private def refl (t x : E) := mkApp2 (poly `Eq.refl) t x
private def ne (t : E) := mkApp (poly `Nonempty) t
private def tv (s : String) := mkFVar ⟨.str `T s⟩
private def lam (x t b : E) := mkLambda `x .default t (b.abstract #[x])
private def auxVar (i : Nat) := mkFVar ⟨.num `aux i⟩

private def witness : E → E
  | .fvar ⟨.str _ s⟩ => mkFVar ⟨.str `H s⟩
  | .forallE _ a b _ => mkApp3 (c `Hol.funNE) a b (witness b)
  | .sort _ => c `Hol.boolNE
  | t =>
    if t == ind then c `Hol.indNE
    else mkAppN (c (t.getAppFn.constName!.str "inhabited")) t.getAppArgs

private def args (ts : List E) := (ts.flatMap fun t => [t, witness t]).toArray
private def params (ts : List E) := ts.flatMap fun t => [(t, mkSort Level.one), (witness t, ne t)]

private def free (e : E) (acc : List E := []) : List E :=
  if !e.hasFVar then acc else
  match e with
  | .fvar _ => if acc.contains e then acc else e :: acc
  | .app f x | .lam _ f x _ | .forallE _ f x _ => free f (free x acc)
  | _ => acc

private def inClass (k : Name) (x : E) := x.fvarId!.name.getPrefix == k
private def types (e : E) := (free e).filter (inClass `T)

private structure Term where
  ty : E
  e : E

private structure Proof where
  hyps : List E
  goal : E
  val : E

private structure Scheme where
  ts : List E
  ty : E
  body : E

private inductive Obj where
  | num (k : Int)
  | name (n : String)
  | list (xs : List Obj)
  | op (n : String)
  | ty (t : E)
  | con (n : String)
  | var (v : Term)
  | term (t : Term)
  | proof (p : Proof)

private structure VM where
  v6 : Bool
  stack : List Obj := []
  dict : Std.HashMap Int Obj := ∅
  arity : Std.HashMap String Nat := ∅
  consts : Std.HashMap String Scheme := ∅
  vars : Std.HashMap (String × E) E := ∅
  info : Std.HashMap E (String × E) := ∅
  hypotheses : Std.HashMap E E := ∅
  builder : KexpBuilder := .init
  exports : Nat := 0

private abbrev M := StateT VM (Except String)

private def variableId (s : String) (t : E) : M E := do
  if let some x := (← get).vars[(s,t)]? then return x
  let x := mkFVar ⟨.num `V (← get).vars.size⟩
  modify fun m => {m with vars := m.vars.insert (s,t) x, info := m.info.insert x (s,t)}
  return x

private def hyp (p : E) : M E := do
  if let some x := (← get).hypotheses[p]? then return x
  let x := mkFVar ⟨.num `P (← get).hypotheses.size⟩
  modify fun m => {m with hypotheses := m.hypotheses.insert p x}
  return x

private def push (x : Obj) : M Unit := modify fun m => {m with stack := x :: m.stack}

private def pop : M Obj := do
  let x :: xs := (← get).stack | throw "stack underflow"
  modify fun m => {m with stack := xs}
  return x

private def term : M Term := do
  let .term t ← pop | throw "expected term"
  return t

private def proof : M Proof := do
  let .proof p ← pop | throw "expected theorem"
  return p

private def emit (n : Name) (bs : List (E × E)) (ty val : E) (thm := false) : M E := do
  let mut t := ty
  let mut v := val
  for (x,a) in bs.reverse do
    t := mkForall `x .default a (t.abstract #[x])
    v := lam x a v
  let (_, b) ← HolPrelude.declare n t v thm [] (← get).builder
  modify fun m => {m with builder := b}
  return mkAppN (c n) (bs.map Prod.fst).toArray

-- An eliminated intermediate formula can mention variables absent from the
-- sequent. Instantiate those by inhabitants, never by fresh assumptions.
private def specialize (e : E) (vs ts : List E) : M E := do
  let mut r := e
  for x in free e do
    if inClass `V x && !vs.contains x then
      let some (_,t) := (← get).info[x]? | throw "unknown free variable"
      r := r.replaceFVars #[x] #[mkApp2 (poly `Classical.choice) t (witness t)]
  for x in free r do
    if let .str k s := x.fvarId!.name then
      if (k == `T || k == `H) && !ts.contains (tv s) then
        r := r.replaceFVars (args [tv s]) (args [prop])
  return r

-- Factor the proof DAG at rule boundaries so dictionary references reuse
-- declarations and substitutions instantiate an already checked sequent.
private def save (hs : List E) (goal val : E) (exported := false) : M Unit := do
  let hs := hs.eraseDups
  let fv := hs.foldr (fun e z => free e z) (free goal)
  let vs := fv.filter (inClass `V)
  let mut ts := fv.filter (inClass `T)
  let mut bs := []
  for x in vs do
    let some (_,t) := (← get).info[x]? | throw "missing variable type"
    ts := (ts ++ types t).eraseDups
    bs := bs ++ [(x,t)]
  for p in hs do bs := bs ++ [(← hyp p,p)]
  let m ← get
  let n := if exported then Name.str `Hol s!"thm_{m.exports}"
    else Name.str `Hol s!"step_{m.builder.decls.size}"
  let v ← emit n (params ts ++ bs) goal (← specialize val vs ts) true
  if exported then modify fun m => {m with exports := m.exports + 1}
  else push (.proof ⟨hs,goal,v⟩)

private def destEq : E → M (E × E × E)
  | .app (.app (.app (.const `Eq _) t) x) y => pure (t,x,y)
  | _ => throw "expected equality"

private def applyTerm (f x : Term) : M Term := do
  let .forallE _ a b _ := f.ty | throw "application of non-function"
  unless a == x.ty do throw "argument type mismatch"
  return ⟨b, mkApp f.e x.e⟩

private def absProof (x : Term) (p : Proof) : M Unit := do
  if p.hyps.any (·.containsFVar x.e.fvarId!) then throw "variable free in hypotheses"
  let (t,a,b) ← destEq p.goal
  let l := lam x.e x.ty a
  let r := lam x.e x.ty b
  save p.hyps (eqn (arr x.ty t) l r) (mkApp5 (c `Hol.funext) x.ty t l r (lam x.e x.ty p.val))

private def binary (cmd : String) (p q : Proof) : M Unit := do
  let hs := p.hyps ++ q.hyps
  if cmd == "proveHyp" then
    return ← save (p.hyps ++ q.hyps.erase p.goal) q.goal
      (q.val.replaceFVars #[← hyp p.goal] #[p.val])
  if cmd == "deductAntisym" then
    return ← save (p.hyps.erase q.goal ++ q.hyps.erase p.goal) (eqn prop p.goal q.goal)
      (mkApp4 (c `Hol.antisym) p.goal q.goal (lam (← hyp q.goal) q.goal p.val)
        (lam (← hyp p.goal) p.goal q.val))
  let (t,a,b) ← destEq p.goal
  if cmd == "eqMp" then
    unless t == prop && a == q.goal do throw "eqMp premise mismatch"
    return ← save hs b (mkApp4 (mkConst `Eq.mp [.zero]) a b p.val q.val)
  let (u,x,y) ← destEq q.goal
  if cmd == "trans" then
    unless b == x && t == u do throw "trans middle term mismatch"
    return ← save hs (eqn t a y) (mkApp6 (poly `Eq.trans) t a b y p.val q.val)
  let l ← applyTerm ⟨t,a⟩ ⟨u,x⟩
  save hs (eqn l.ty l.e (mkApp b y))
    (mkApp8 (mkConst `congr [.one,.one]) u l.ty a b x y p.val q.val)


private def builtin (s : String) (t : E) : Option E := do
  let binaryBool := arr prop (arr prop prop)
  match s, t with
  | "=", .forallE _ a _ _ =>
    guard (t == arr a (arr a prop))
    return mkApp (poly `Eq) a
  | "select", .forallE _ _ a _ | "Data.Bool.select", .forallE _ _ a _ =>
    guard (t == arr (arr a prop) a)
    return mkApp2 (c `Hol.select) a (witness a)
  | "!", .forallE _ (.forallE _ a _ _) _ _ | "Data.Bool.!", .forallE _ (.forallE _ a _ _) _ _ =>
    guard (t == arr (arr a prop) prop)
    return mkApp (c `Hol.all) a
  | "?", .forallE _ (.forallE _ a _ _) _ _ | "Data.Bool.?", .forallE _ (.forallE _ a _ _) _ _ =>
    guard (t == arr (arr a prop) prop)
    return mkApp (poly `Exists) a
  | "Function.injective", .forallE _ (.forallE _ a b _) r _
  | "Function.surjective", .forallE _ (.forallE _ a b _) r _ =>
    guard (r == prop)
    return mkApp2 (c (if s == "Function.injective" then `Hol.inj else `Hol.surj)) a b
  | _, _ =>
    let (a,n) ← match s with
      | "T" | "Data.Bool.T" => some (prop, `True)
      | "F" | "Data.Bool.F" => some (prop, `False)
      | "~" | "Data.Bool.~" => some (arr prop prop, `Not)
      | "==>" | "Data.Bool.==>" => some (binaryBool, `Hol.imp)
      | "\\\\/" | "Data.Bool.\\\\/" => some (binaryBool, `Or)
      | "/\\\\" | "Data.Bool./\\\\" => some (binaryBool, `And)
      | "Hol.zero" => some (ind, `Hol.Ind.zero)
      | "Hol.succ" => some (arr ind ind, `Hol.Ind.succ)
      | _ => none
    guard (t == a)
    return c n

-- Collect candidate instances, then compare the entire instantiated type
-- (including repeated parameters and implicit inhabitance arguments).
private def matchTy (a b : E) (acc : List (E × E)) : List (E × E) :=
  match a, b with
  | .fvar _, _ => if inClass `T a then (a,b) :: acc else acc
  | .forallE _ d r _, .forallE _ e s _ | .app d r, .app e s =>
    matchTy d e (matchTy r s acc)
  | _, _ => acc

private def constant (s : String) (t : E) : M Term := do
  if let some d := (← get).consts[s]? then
    let inst := matchTy d.ty t []
    let some ts := d.ts.mapM (fun x => inst.lookup x) | throw "missing type argument"
    let sub := fun (e : E) => e.replaceFVars (args d.ts) (args ts)
    unless sub d.ty == t do throw "constant type mismatch"
    return ⟨t,sub d.body⟩
  let some e := builtin s t | throw s!"unknown or ill-typed constant {s}"
  return ⟨t,e⟩

private def register (s : String) (d : Scheme) : M Unit := do
  if s == "=" || (← get).consts.contains s then throw s!"duplicate constant {s}"
  modify fun m => {m with consts := m.consts.insert s d}

private def define (s : String) (t : Term) : M E := do
  let ts := types t.ty
  unless (free t.e).all (fun x => (args ts).contains x) do throw "open or ambiguous definition"
  let body ← emit (.str `Hol.Const s) (params ts) t.ty t.e
  register s ⟨ts,t.ty,body⟩
  return body

private def defineList (xs : List Obj) (p : Proof) : M Unit := do
  let mut vs := #[]
  let mut cs := #[]
  let mut ns := []
  let mut hs := p.hyps
  for x in xs do
    let .list [.name s,.var v] := x | throw "bad constant/variable pair"
    if vs.contains v.e then throw "duplicate variable"
    let some h := hs.find? (fun h => match h with
      | .app (.app (.app (.const `Eq _) _) l) _ => l == v.e
      | _ => false) | throw "missing equation"
    let (t,_,r) ← destEq h
    let body ← define s ⟨t,r⟩
    vs := vs.push v.e |>.push (← hyp h)
    cs := cs.push body |>.push (refl t r)
    ns := .con s :: ns
    hs := hs.erase h
  unless hs.isEmpty && (free p.goal).all (fun x => !inClass `V x || vs.contains x) do
    throw "invalid definition list"
  push (.list ns.reverse)
  save [] (p.goal.replaceFVars vs cs) (p.val.replaceFVars vs cs)

private def typeName (s : String) := Name.str `Hol.Types s

private def arity (s : String) : M (Option Nat) := do
  match s with
  | "bool" | "ind" => return some 0
  | "->" => return some 2
  | _ => return (← get).arity[s]?

private def opType (s : String) (xs : List Obj) : M E := do
  let some ts := xs.mapM (fun | .ty a => some a | _ => none) | throw "expected type arguments"
  unless (← arity s) == some ts.length do throw s!"unknown type operator or wrong arity: {s}"
  match s,ts with
  | "bool",_ => return prop
  | "ind",_ => return ind
  | "->",[a,b] => return arr a b
  | _,_ => return mkAppN (c (typeName s)) (args ts)

private def globalName (s : String) : Bool := Id.run do
  let mut esc := false
  for ch in s.toList do
    if !esc && ch == '.' then return false
    esc := !esc && ch == '\\'
  return true

-- Recover the representation type from the witness, including lambda and
-- polymorphic witnesses. Type arguments in the constant spine are explicit.
private def termType (ctx : List E) (e : E) : M E := do
  let xs := e.getAppArgs
  if let .const (.str `Hol.Const s) _ := e.getAppFn then
    let some d := (← get).consts[s]? | throw "missing signature"
    if xs.size == 2 * d.ts.length then return d.ty.replaceFVars (args d.ts) xs
  match e with
  | .fvar _ =>
    let some (_,t) := (← get).info[e]? | throw "unknown witness"
    return t
  | .bvar i =>
    let some t := ctx[i]? | throw "loose witness"
    return t
  | .lam _ t b _ => return arr t (← termType (t :: ctx) b)
  | .const `True _ | .const `False _ => return prop
  | .const `Not _ => return arr prop prop
  | .const `And _ | .const `Or _ | .const `Hol.imp _ => return arr prop (arr prop prop)
  | .const `Hol.Ind.zero _ => return ind
  | .const `Hol.Ind.succ _ => return arr ind ind
  | .app (.const `Eq _) t => return arr t (arr t prop)
  | .app (.const `Hol.all _) t | .app (.const `Exists _) t => return arr (arr t prop) prop
  | .app (.app (.const `Hol.select _) t) _ => return arr (arr t prop) t
  | .app (.app (.const `Hol.inj _) a) b | .app (.app (.const `Hol.surj _) a) b =>
    return arr (arr a b) prop
  | .app f _ =>
    let .forallE _ _ t _ ← termType ctx f | throw "bad witness application"
    return t
  | _ => throw "invalid witness"

private def defineType (s absName repName : String) (xs : List Obj) (p : Proof) : M Unit := do
  let .app pred w := p.goal | throw "expected predicate application"
  let a ← termType [] w
  if !p.hyps.isEmpty || (← arity s).isSome then throw "invalid type definition"
  let some ts := xs.mapM (fun | .name n => if globalName n then some (tv n) else none | _ => none)
    | throw "expected type parameter names"
  let allTypes := (types pred ++ types a).eraseDups
  unless ts.length == allTypes.length && allTypes.all ts.contains &&
      !(free pred).any (inClass `V) do throw "open predicate or invalid parameters"
  let n := typeName s
  let bs := params ts
  let ex ← specialize (mkApp4 (poly `Exists.intro) a pred w p.val) [] ts
  let h ← emit (n.str "exists") bs (mkApp2 (poly `Exists) a pred) ex true
  let t ← emit n bs (mkSort Level.one) (mkApp2 (c `Hol.typedef) a pred)
  let _ ← emit (n.str "inhabited") bs (ne t) (mkApp3 (c `Hol.subtypeNE) a pred h) true
  let abs ← emit (.str `Hol.Const absName) bs (arr a t) (mkApp3 (c `Hol.abs) a pred h)
  let rep ← emit (.str `Hol.Const repName) bs (arr t a) (mkApp2 (c `Hol.rep) a pred)
  register absName ⟨ts, arr a t, abs⟩
  register repName ⟨ts, arr t a, rep⟩
  modify fun m => {m with arity := m.arity.insert s ts.length}
  push (.op s)
  push (.con absName)
  push (.con repName)
  let x ← variableId "a" t
  let r ← variableId "r" a
  let lhs := mkApp abs (mkApp rep x)
  let rhs := eqn a (mkApp rep (mkApp abs r)) r
  let px := mkApp pred r
  let ar := mkApp4 (c `Hol.abs_rep) a pred h x
  let ra := mkApp3 (c `propext) px rhs (mkApp4 (c `Hol.rep_abs) a pred h r)
  if (← get).v6 then
    absProof ⟨t,x⟩ ⟨[],eqn t lhs x,ar⟩
    absProof ⟨a,r⟩ ⟨[],eqn prop rhs px,mkApp4 (poly `Eq.symm) prop px rhs ra⟩
  else
    save [] (eqn t lhs x) ar
    save [] (eqn prop px rhs) ra


private def subst (obj : Obj) (p : Proof) : M Unit := do
  let .list [.list tys,.list terms] := obj | throw "expected substitution pair"
  let mut fromT := []
  let mut toT := []
  for item in tys do
    let .list [.name n,.ty t] := item | throw "bad type substitution"
    if !globalName n || fromT.contains (tv n) then throw "invalid type variable"
    fromT := tv n :: fromT
    toT := t :: toT
  let mut src := args fromT
  let mut dst := args toT
  for x in free p.val do
    if let some (s,t) := (← get).info[x]? then
      let y ← variableId s (t.replaceFVars (args fromT) (args toT))
      src := src.push x
      dst := dst.push y
  let mut vs := #[]
  let mut es := #[]
  for item in terms do
    let .list [.var v,.term t] := item | throw "bad term substitution"
    if vs.contains v.e || v.ty != t.ty then throw "invalid term substitution"
    vs := vs.push v.e
    es := es.push t.e
  let sub := fun (e : E) => (e.replaceFVars src dst).replaceFVars vs es
  let hs := p.hyps.map sub
  let old ← p.hyps.mapM hyp
  let new ← hs.mapM hyp
  save hs (sub p.goal) ((sub p.val).replaceFVars old.toArray new.toArray)

private def forallHol (x t p : E) := mkApp2 (c `Hol.all) t (lam x t p)
private def implies (p q : E) := mkApp2 (c `Hol.imp) p q

-- Imports are proof search over fixed schemas. No article command can emit
-- a primitive declaration, even if a name resembles a prelude declaration.
private def discharge (hs : List E) (g : E) : M E := do
  let f := auxVar 0
  let x := auxVar 1
  let ft := arr ind ind
  let inf := mkApp2 (poly `Exists) ft (lam f ft (mkApp2 (c `And)
    (mkApp3 (c `Hol.inj) ind ind f) (mkApp (c `Not) (mkApp3 (c `Hol.surj) ind ind f))))
  if g == inf then return c `Hol.infinity
  if let .app (.app (.const `Hol.all _) (.forallE _ a b _)) _ := g then
    let t := arr a b
    if g == forallHol f t (eqn t (lam x a (mkApp f x)) f) then
      return mkApp2 (c `Hol.eta) a b
    let choice := mkApp2 (c `Hol.select) a (witness a)
    if b == prop && g == forallHol f t (forallHol x a
        (implies (mkApp f x) (mkApp f (mkApp choice f)))) then
      return mkApp2 (c `Hol.select_spec) a (witness a)
  if let .app (.app (.const `Or _) p) (.app (.const `Not _) q) := g then
    if p == q then return mkApp (c `Hol.em) p
  if let .app (.app (.app (.const `Eq _) (.forallE _ a b _)) l) r := g then
    if l == lam x a (mkApp r x) then return mkApp3 (c `Hol.eta) a b r
  let (premise,target) := match g with
    | .app (.app (.const `Hol.imp _) u) v => (some u,v)
    | _ => (none,g)
  if let .app p (.app (.app (.app (.const `Hol.select _) a) h) q) := target then
    for u in (if premise.isSome then premise.toList else hs) do
      if let .app r y := u then
        if p == q && p == r && h == witness a then
          let pf := mkApp4 (c `Hol.select_spec) a h p y
          if premise.isSome then return pf
          return mkApp pf (← hyp u)
  throw "unrecognized axiom"

private def sequent (exported : Bool) : M Unit := do
  let g ← term
  let .list xs ← pop | throw "expected hypothesis list"
  let mut hs := []
  for x in xs do
    let .term t := x | throw "expected hypothesis"
    unless t.ty == prop do throw "non-boolean hypothesis"
    if exported && hs.contains t.e then throw "duplicate hypothesis"
    hs := t.e :: hs
  unless g.ty == prop do throw "non-boolean conclusion"
  if exported then
    let p ← proof
    unless p.goal == g.e && p.hyps.all hs.contains do throw "export mismatch"
    save hs.reverse g.e p.val true
  else save hs g.e (← discharge hs g.e)

-- Names are kept in canonical escaped form, retaining the distinction
-- between a namespace separator and a literal dot in a component.
private def parseName (line : String) : M String := do
  unless line.length ≥ 2 && line.endsWith "\"" do throw "unterminated name"
  let s := ((line.drop 1).dropEnd 1).toString
  let mut esc := false
  for ch in s.toList do
    if esc then
      unless ['.', '"', '\\'].contains ch do throw "invalid escape"
      esc := false
    else if ch == '"' then throw "unescaped quote"
    else esc := ch == '\\'
  if esc then throw "trailing escape"
  return s

private def name (global := false) : M String := do
  let .name s ← pop | throw "expected name"
  if global && !globalName s then throw "qualified variable"
  return s

private def step (cmd : String) : M Unit := do
  if cmd.startsWith "\"" then return ← push (.name (← parseName cmd))
  if let some k := cmd.toInt? then
    unless toString k == cmd do throw "invalid integer"
    return ← push (.num k)
  if !(← get).v6 && ["defineConstList","hdTl","pragma","proveHyp","sym","trans"].contains cmd then
    throw "requires article version 6"
  match cmd with
  | "pop" | "pragma" => discard pop
  | "nil" => push (.list [])
  | "cons" =>
    let .list xs ← pop | throw "expected list"
    push (.list ((← pop) :: xs))
  | "hdTl" =>
    let .list (x :: xs) ← pop | throw "expected nonempty list"
    push x
    push (.list xs)
  | "def" | "ref" | "remove" =>
    let .num k ← pop | throw "expected dictionary key"
    if cmd == "def" then
      let x ← pop
      modify fun m => {m with dict := m.dict.insert k x}
      push x
    else
      let some x := (← get).dict[k]? | throw "unknown dictionary key"
      if cmd == "remove" then modify fun m => {m with dict := m.dict.erase k}
      push x
  | "typeOp" => push (.op (← name))
  | "const" => push (.con (← name))
  | "varType" => push (.ty (tv (← name true)))
  | "opType" =>
    let .list xs ← pop | throw "expected type list"
    let .op n ← pop | throw "expected operator"
    push (.ty (← opType n xs))
  | "var" | "constTerm" =>
    let .ty t ← pop | throw "expected type"
    if cmd == "var" then push (.var ⟨t, ← variableId (← name true) t⟩)
    else
      let .con s ← pop | throw "expected constant"
      push (.term (← constant s t))
  | "varTerm" =>
    let .var v ← pop | throw "expected variable"
    push (.term v)
  | "appTerm" =>
    let x ← term
    push (.term (← applyTerm (← term) x))
  | "absTerm" =>
    let b ← term
    let .var v ← pop | throw "expected binder"
    push (.term ⟨arr v.ty b.ty,lam v.e v.ty b.e⟩)
  | "assume" =>
    let t ← term
    unless t.ty == prop do throw "non-boolean assumption"
    save [t.e] t.e (← hyp t.e)
  | "refl" =>
    let t ← term
    save [] (eqn t.ty t.e t.e) (refl t.ty t.e)
  | "betaConv" =>
    let t ← term
    let .app (.lam _ _ b _) x := t.e | throw "expected beta redex"
    save [] (eqn t.ty t.e (b.instantiate1 x)) (refl t.ty t.e)
  | "absThm" =>
    let p ← proof
    let .var v ← pop | throw "expected binder"
    absProof v p
  | "sym" =>
    let p ← proof
    let (t,x,y) ← destEq p.goal
    save p.hyps (eqn t y x) (mkApp4 (poly `Eq.symm) t x y p.val)
  | "proveHyp" | "deductAntisym" | "eqMp" | "appThm" | "trans" =>
    let q ← proof
    binary cmd (← proof) q
  | "defineConst" =>
    let t ← term
    let s ← name
    let x ← define s t
    push (.con s)
    save [] (eqn t.ty x t.e) (refl t.ty t.e)
  | "defineConstList" =>
    let p ← proof
    let .list xs ← pop | throw "expected constant list"
    defineList xs p
  | "defineTypeOp" =>
    let p ← proof
    let .list xs ← pop | throw "expected parameters"
    let rep ← name
    let abs ← name
    defineType (← name) abs rep xs p
  | "subst" =>
    let p ← proof
    subst (← pop) p
  | "thm" | "axiom" => sequent (cmd == "thm")
  | _ => throw s!"unknown command {cmd}"

private def run (src : String) : Except String VM := do
  let lines := (src.splitOn "\n").zipIdx.filterMap fun (line,i) =>
    let s := line.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then none else some (s,i+1)
  let (v6,cmds) ← match lines with
    | ("6",_) :: ("version",_) :: rest => pure (true,rest)
    | ("5",_) :: ("version",_) :: rest => pure (false,rest)
    | _ :: ("version",_) :: _ => throw "unsupported version"
    | _ => pure (false,lines)
  let mut m : VM := {v6}
  for (cmd,line) in cmds do
    match step cmd m with
    | .error msg => throw s!"line {line} ({cmd}): {msg}"
    | .ok (_,next) => m := next
  return m

end LambekKexp.OpenTheory

namespace LambekKexp
open LambekKernel.Kexp

/-- Compile a self-contained article. Unresolved imports are errors. There
is deliberately no mode that turns an import into a trusted declaration. -/
def compileOpenTheory (src : String) : Except String ByteArray := do
  let m ← OpenTheory.run src
  mergeKexp HolPrelude.bytes (m.builder.finish policyStdAxioms) policyStdAxioms

def compileOpenTheoryFile (input output : System.FilePath) : IO Unit := do
  match compileOpenTheory (← IO.FS.readFile input) with
  | .error msg => throw (IO.userError msg)
  | .ok data => IO.FS.writeBinFile output data

end LambekKexp


namespace LambekKexp.OpenTheory.Tests

-- Compact command fragments expanded to the one-command-per-line format.
private def article (s : String) (v6 := true) :=
  (if v6 then "6\nversion\n" else "") ++ s.replace " " "\n"

private def ok (s : String) (v6 := true) :=
  (run (article s v6)).toOption.isSome

private def boolTy := "\"bool\" typeOp nil opType"
private def fn (a b : String) := s!"\"->\" typeOp {a} {b} nil cons cons opType"
private def v (n t : String) := s!"\"{n}\" {t} var"
private def p := v "p" boolTy ++ " varTerm"
private def α := "\"A\" varType"
private def x := v "x" α
private def y := v "y" "\"B\" varType"
private def ident := s!"{x} {x} varTerm absTerm"
private def singletonList (a : String) := s!"{a} nil cons"
private def pair (a b : String) := s!"{a} {b} nil cons cons"
private def eq (t a b : String) :=
  s!"\"=\" const {fn t (fn t boolTy)} constTerm {a} appTerm {b} appTerm"
private def exportP := s!"{p} assume {singletonList p} {p} thm"

#guard ok exportP
#guard ok s!"{p} assume {p} assume deductAntisym {p} assume eqMp {singletonList p} {p} thm"
#guard ok s!"{p} assume {p} assume proveHyp {singletonList p} {p} thm"
#guard ok s!"{p} refl sym {p} refl trans nil {eq boolTy p p} thm"
#guard ok s!"{x} {x} varTerm refl absThm {x} varTerm refl appThm"
#guard ok s!"{ident} {x} varTerm appTerm betaConv"
#guard ok s!"\"id\" {ident} defineConst pop {fn boolTy boolTy} constTerm {p} appTerm"
#guard ok s!"\"K\" {x} {y} {x} varTerm absTerm absTerm defineConst"

private def compose :=
  let f := v "f" (fn "\"B\" varType" "\"C\" varType")
  let g := v "g" (fn α "\"B\" varType")
  s!"{f} {g} {x} {f} varTerm {g} varTerm {x} varTerm appTerm appTerm absTerm absTerm absTerm"
#guard ok s!"\"compose\" {compose} defineConst"
private def sub :=
  pair (singletonList (pair "\"A\"" boolTy)) (singletonList (pair (v "x" boolTy) p))
#guard ok s!"{sub} {x} varTerm refl subst nil {eq boolTy p p} thm"
-- x : A becomes p : bool underneath a binder also named p. The free p
-- must survive, and the export may rename the binder to q.
private def capture :=
  let before := s!"{v "p" boolTy} {x} varTerm absTerm"
  let after := s!"{v "q" boolTy} {p} absTerm"
  s!"{sub} {before} refl subst nil {eq (fn boolTy boolTy) after after} thm"
#guard ok capture
private def defs := singletonList (pair "\"id2\"" (v "f" (fn α α)))
#guard ok s!"{defs} {eq (fn α α) (v "f" (fn α α) ++ " varTerm") ident} assume defineConstList"

-- The witness theorem is (fun x => x = x) p, obtained by reversing beta.
private def subset :=
  let a := v "a" boolTy
  let body := eq boolTy (a ++ " varTerm") (a ++ " varTerm")
  s!"\"One\" \"abs\" \"rep\" nil {a} {body} absTerm {p} appTerm betaConv sym {p} refl eqMp defineTypeOp"
#guard ok subset
#guard !ok s!"\"Old\" \"abs\" \"rep\" nil {p} refl defineTypeOp" false
#guard ok s!"\"Old\" \"abs\" \"rep\" \"A\" nil cons {ident} refl defineTypeOp" false
#guard ok s!"{singletonList p} hdTl pop -1 def pop -1 remove pragma"
private def em := s!"\"\\\\/\" const {fn boolTy (fn boolTy boolTy)} constTerm {p} appTerm " ++
  s!"\"~\" const {fn boolTy boolTy} constTerm {p} appTerm appTerm"
#guard ok s!"nil {em} axiom nil {em} thm"
private def pred := v "P" (fn α boolTy) ++ " varTerm"
private def chosen := s!"\"select\" const {fn (fn α boolTy) α} constTerm {pred} appTerm"
#guard ok s!"{singletonList (pred ++ " " ++ x ++ " varTerm appTerm")} {pred} {chosen} appTerm axiom"
#guard !ok s!"nil {p} axiom"
#guard !ok "appTerm"
#guard !ok "nil hdTl"
#guard !ok s!"{ident} {p} appTerm"
#guard !ok s!"{p} assume nil {p} thm"
#guard !ok s!"{p} refl {v "q" boolTy} varTerm assume eqMp"
#guard !ok s!"{p} refl {v "q" boolTy} varTerm refl trans"
#guard !ok s!"{p} assume {pair p p} {p} thm"
#guard !ok "6 version"
#guard !ok "1 ref"
#guard !ok s!"{v "p" boolTy} {eq boolTy p p} assume absThm"
#guard !ok s!"\"bad\" {p} defineConst"
#guard !ok s!"{p} refl sym" false
#guard !ok "\"bad\\q\""
#guard Id.run do
  let .ok b := compileOpenTheory (article (subset ++ " " ++ exportP)) | return false
  return (LambekKernel.parseKexp (.ofByteArray b)).isSome

end LambekKexp.OpenTheory.Tests
