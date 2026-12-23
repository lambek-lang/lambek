import LambekLang.PSTT.CheckExpr

namespace LambekLang.PSTT.Check

def conclusion (p : CoreProofTerm) : Res Term := do
  let .proves t := p.goal | throw "elimination requires a proposition"
  return t

def relation (c : Context) (p : Term) : Res (String × Term × Term) := do
  let .mk (.prim op) _ [a, b] ← reduce c 128 p | throw "expected a binary relation"
  return (op, a, b)

def sides (c : Context) (op : String) (p : Term) : Res (Term × Term) := do
  let (r, a, b) ← relation c p
  unless op == r do throw s!"expected {op}"
  return (a, b)

def combine (c : Context) (p q : Term) : Res Term := do
  let (r, a, b) ← relation c p
  let (s, x, y) ← relation c q
  defEq c b x
  let op ← if r == "==" then pure s else if s == "==" then pure r
    else if ["<", "<="].contains r && ["<", "<="].contains s then
      pure (if r == "<" || s == "<" then "<" else "<=")
    else if ["->", "<->"].contains r && ["->", "<->"].contains s then
      pure (if r == "->" || s == "->" then "->" else "<->")
    else throw "non-transitive chain"
  unless ["==", "<", "<=", "->", "<->"].contains op do throw "invalid chain operator"
  prim c op [a, y]

def rewrite (c : Context) (goal rule : Term) (rev : Bool) : Res Term := do
  let (op, a, b) ← relation c rule
  let (lhs, rhs) := if rev then (b, a) else (a, b)
  let g ← reduce c 128 goal
  if op == "<->" then
    defEq c g lhs
    return rhs
  unless op == "==" do throw "expected equality or equivalence"
  let next := Term.replace lhs (some rhs) 0 g
  if next == g && lhs != rhs then throw "rewrite did not match"
  return next

def extGoal (c : Context) (p : Term) : Res (Rule × Term) := do
  let (a, b) ← sides c "==" p
  match ← a.ty with
  | .prop => return (.propExt, form "<->" a b)
  | .arrow t u =>
    let x := Term.mk (.bound 0) (.val t) []
    let body := eqn (.prim "app" (.val u) [a, x]) (.prim "app" (.val u) [b, x])
    return (.funExt, quant true t body)
  | _ => throw "expected equality of propositions or functions"

def quotEndpoints (c : Context) (eq : Term) : Res (QuotDecl × Params × List Ty × Term × Term) := do
  let (a, b) ← sides c "==" eq
  let .quot qName ts ← a.ty | throw "expected quotient equality"
  let (q, sub, _) ← quotLookup c qName ts
  let .mk (.quotMk m1 _) _ [x] ← reduce c 128 a | throw "quotient equality needs representatives"
  let .mk (.quotMk m2 _) _ [y] ← reduce c 128 b | throw "quotient equality needs representatives"
  unless m1 == qName && m2 == qName do throw "quotient family mismatch"
  return (q, sub, ts, x, y)

def quotCaseGoal (c : Context) (goal scrut : Term) : Res Term := do
  let .quot qName ts ← scrut.ty | throw "expected quotient"
  let (_, _, baseTy) ← quotLookup c qName ts
  let x := "#qrep"
  c.fresh x
  let rep := Term.mk (.quotMk qName ts) (.val (.quot qName ts)) [Term.var x baseTy]
  return close [(x, baseTy)] [] (Term.replace scrut (some rep) 0 goal)

def intro (c : Context) (p : Term) (x : String) : Res (Context × Term) := do
  match ← reduce c 128 p with
  | .mk (.quant true t) _ [body] =>
    return (← c.bindVar x t, Term.openAt (.var x t) 0 body)
  | .mk (.prim "->") _ [a, b] => return (← c.assume x a, b)
  | _ => throw "expected forall or implication"

def caseGoal (c : Context) (goal scrut : Term) (name : String) : Res Term := do
  let t ← scrut.ty
  let some ts := (← constructors c t).lookup name | throw "invalid constructor pattern"
  let mut ps := #[]
  let mut args := #[]
  for a in ts do
    let x := "#field" ++ toString ps.size
    c.fresh x
    ps := ps.push (x, a)
    args := args.push (Term.var x a)
  let ctor := Term.mk (.ctor name) (.val t) args.toList
  return close ps.toList [] (Term.replace scrut (some ctor) 0 goal)

structure RecPlan where
  ctx : Context
  base : Term
  step : Term
  fields : Nat
  rule : Rule

def recursion (c : Context) (goal : Term) (x : String) (ys : List String) : Res RecPlan := do
  let some t := c.vars.lookup x | throw "invalid induction variable"
  let mut ctx := c
  let mut gen := #[]
  for y in ys do
    let some u := ctx.vars.lookup y | throw "invalid generalization"
    if x == y then throw "cannot generalize induction variable"
    gen := gen.push (y, u)
    ctx := { ctx with
      vars := ctx.vars.filter (·.1 != y)
      facts := ctx.facts.filter fun (_, p) => !p.containsOp (.var y) }
  let v := Term.var x t
  let motive := close gen.toList [] goal
  let (base, step, fields, rule) ← match t with
    | .nat => pure (Term.mk (.lit 0) (.val .nat) [], "succ", [("#tail", t)], Rule.natRec x ys)
    | .seq a => pure (.mk (.ctor "nil") (.val t) [], "cons", [("#head", a), ("#tail", t)], .listRec x ys)
    | _ => throw "induction requires Nat or Sequence"
  for (n, _) in fields do c.fresh n
  let next := Term.mk (.ctor step) (.val t) (fields.map fun (n, u) => .var n u)
  let ih := Term.replace v (some (.var "#tail" t)) 0 motive
  let branch := close fields [("#ih", ih)] (Term.replace v (some next) 0 motive)
  return ⟨ctx, Term.replace v (some base) 0 motive, branch, fields.length, rule⟩

def width (bits : Nat) : Ty → Nat
  | .u8 | .i8 => 8 | .u16 | .i16 => 16 | .u32 | .i32 => 32 | .u64 | .i64 => 64
  | .usize => bits
  | _ => 0

def wrap (bits : Nat) (t : Ty) (n : Nat) : Nat :=
  let w := width bits t
  if w == 0 then n else n % (2^w)

/-- Closed reflection fragment. Unsupported operations do not yield evidence. -/
def ground (bits : Nat) : Term → Option Nat
  | .mk (.lit n) (.val t) [] => some (wrap bits t n)
  | .mk (.ctor "true") _ [] | .mk (.prim "true") _ [] => some 1
  | .mk (.ctor "false") _ [] | .mk (.prim "false") _ [] => some 0
  | .mk (.ctor "succ") _ [a] => return (← ground bits a) + 1
  | .mk (.prim op) (.val t) [a] => do
    let x ← ground bits a
    if op == "!" then return 1 - x
    let u ← a.ty.toOption
    if op == "-" && width bits u > 0 then return wrap bits t (2^width bits u - x)
    if Ty.base op != some t then none
    else
      if [Ty.i8, .i16, .i32, .i64].contains u && x >= 2^(width bits u - 1) then none
      else return wrap bits t x
  | .mk (.prim op) (.val t) [a, b] => do
    let x ← ground bits a
    let y ← ground bits b
    let u ← a.ty.toOption
    let signed := [Ty.i8, .i16, .i32, .i64].contains u
    let sign := if signed then 2^(width bits u - 1) else 0
    let l := wrap bits u (x + sign)
    let r := wrap bits u (y + sign)
    match op with
    | "==" | "<->" => return if x == y then 1 else 0
    | "<" => return if l < r then 1 else 0
    | ">" => return if l > r then 1 else 0
    | "<=" => return if l <= r then 1 else 0
    | ">=" => return if l >= r then 1 else 0
    | "&&" => return min x y
    | "||" => return max x y
    | "->" => return if x <= y then 1 else 0
    | "+" => return wrap bits t (x + y)
    | "*" => return wrap bits t (x * y)
    | "/" => if signed then none else return x / y
    | "%" => if signed then none else return x % y
    | "<<" => if t == .nat && y <= 1024 then return x * 2^y else none
    | ">>" => if t == .nat && y <= 1024 then return x / 2^y else none
    | "-" =>
      if t == .int && y > x then none
      else return wrap bits t (x + (if width bits t == 0 then 0 else 2^width bits t) - y)
    | _ => none
  | _ => none

def decideGoal (c : Context) (p : Term) : Res Unit := do
  let q ← reduce c 128 p
  unless decidableFormula q && ground c.globals.wordBits q == some 1 do
    throw "decide requires a true closed decidable goal"

end LambekLang.PSTT.Check
