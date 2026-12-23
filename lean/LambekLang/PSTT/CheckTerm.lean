import LambekLang.PSTT.CheckBase
import LambekLang.PSTT.Prelude

namespace LambekLang.PSTT

def constructors (c : Context) (t : Ty) : Res (List (String × List Ty)) := do
  match t with
  | .seq a => return [("nil", []), ("cons", [a, t])]
  | .opt a => return [("None", []), ("Some", [a])]
  | .bool => return [("false", []), ("true", [])]
  | .nat => return [("zero", []), ("succ", [.nat])]
  | .data n [] =>
    let some d := c.globals.enums.find? (·.name == n) | throw "unknown enum"
    return d.ctors
  | _ => throw "expected inductive data"

private def validSelfCalls (name : String) (ts : List Ty) (idx : Nat) (child : Term) : Term → Bool
  | .mk op _ args =>
    (match op with
     | .call n us => n != name || (us == ts && args[idx]? == some child)
     | _ => true) && args.all (validSelfCalls name ts idx child)

/-- The single IH of Nat.rec / List.rec is available only in the step arm
    and only at the immediate predecessor / tail. Open that field with a
    fresh variable so nested binders cannot change its identity. -/
def structuralParam (c : Context) (name : String) (ts : List Ty) (ps : Params)
    (body : Term) : Res Nat := do
  let err := "recursive definition must structurally decrease by a top-level match on Nat or Sequence"
  let .mk (.matchExpr t _) _ [.mk (.var x) _ [], base, step] := body | throw err
  unless t == .nat || (t matches .seq _) do throw err
  let some (_, idx) := ps.zipIdx.find? (·.1 == (x,t)) | throw err
  let [_, (_, fields)] ← constructors c t | throw err
  let vs := fields.zipIdx.map fun (ft, j) => Term.var s!"#rec_{j}" ft
  let some child := vs.getLast? | throw err
  if base.calls name || !validSelfCalls name ts idx child (openMany vs step) then throw err
  return idx

def checkArgs (es : List Term) (ts : List Ty) : Res Unit := do
  unless es.length == ts.length do throw "wrong arity"
  for e in es, t in ts do e.require (.val t)

def decidableTy : Ty → Bool
  | .seq t | .opt t => decidableTy t
  | .prod a b => decidableTy a && decidableTy b
  | t => t.numeric || t == .bool || t == .unit

def decidableFormula : Term → Bool
  | .mk (.prim op) _ [] => op == "true" || op == "false"
  | .mk (.prim op) _ [a, b] =>
    if ["&&", "||", "->", "<->"].contains op then decidableFormula a && decidableFormula b
    else ["==", "<", "<=", ">", ">="].contains op && a.ty.toOption.any decidableTy
  | _ => false

def checkCond (c : Context) (p : Term) : Res Unit := do
  p.require .large
  unless decidableFormula (← reduce c 128 p) do throw "no constructive decision procedure"

def checkProjection (c : Context) (x : String) (entry put : Bool) (args : List Term) : Res Ty := do
  let some s := c.snapshots | throw "snapshot outside fn"
  let caps := if entry then s.entry else s.current
  let some cap := caps.lookup x | throw s!"unknown capability {x}"
  match cap.regime with
  | .uninit => throw "value on Uninit"
  | .consumed => throw "value on consumed capability"
  | .atomic q => unless q == ["1"] do throw "value on shared atomic"
  | _ => pure ()
  unless put == (cap.regime == .wand) do throw "invalid wand projection"
  if args.isEmpty then return cap.ty
  let p ← match args with
    | [.mk (.var p) _ []] | [.mk (.input p) _ []] => pure p
    | _ => throw "expected a pointer or slice"
  unless cap.regime == .pool || (cap.regime matches .read _) do throw "expected read or pool"
  let some t := s.inputs.lookup p | throw "unknown snapshot target"
  match t with
  | .data region [a] =>
    unless region == "Slice@" ++ cap.region || region == "Ptr@" ++ cap.region do
      throw "snapshot region mismatch"
    if let .seq b := cap.ty then
      unless b == a do throw "snapshot element mismatch"
    return if region.startsWith "Slice@" then .seq a else a
  | _ => throw "invalid snapshot target"

def seqPrim (op : String) (t : Ty) (args : List Term) : Res Ty := do
  let .seq a := t | throw "expected Sequence"
  match op with
  | "len" => checkArgs args []; return .nat
  | "get?" => checkArgs args [.nat]; return .opt a
  | "index" =>
    checkArgs args [.nat]
    unless a.numeric || a == .bool do throw "use get? for generic elements"
    return a
  | "append" => checkArgs args [t]; return t
  | "take" | "drop" => checkArgs args [.nat]; return t
  | "slice" => checkArgs args [.nat, .nat]; return t
  | "set" => checkArgs args [.nat, a]; return t
  | _ => throw s!"unknown sequence operation {op}"

def prim (c : Context) (op : String) (args : List Term) (hint : Option Kind := none) :
    Res Term := do
  match op, args with
  | "true", [] | "false", [] =>
    if hint == some (.val .bool) then return .mk (.ctor op) (.val .bool) []
    return .prim op (.val .prop) []
  | "app", [f, a] =>
    let .arrow t u ← f.ty | throw "expected function"
    a.require (.val t)
    return .prim op (.val u) args
  | "if", [p, a, b] =>
    checkCond c p
    if a.kind.isProp && b.kind.isProp then
      return .prim op (.formula (p.kind == .large || a.kind == .large || b.kind == .large)) args
    b.require a.kind
    return .prim op a.kind args
  | "Perm", [a, b] =>
    let .seq u ← a.ty | throw "Permutation requires Sequence"
    b.require (.val (.seq u))
    return .prim "Perm" (.val .prop) args
  | "==", [a, b] | "!=", [a, b] =>
    b.require (.val (← a.ty))
    return if op == "==" then eqn a b else neg (eqn a b)
  | "&&", [a, b] | "||", [a, b] | "->", [a, b] | "<->", [a, b] =>
    if a.kind == .val .bool && (op == "&&" || op == "||") then
      b.require (.val .bool)
      return .prim op (.val .bool) args
    a.require .large
    b.require .large
    return form op a b
  | "!", [a] =>
    if a.kind == .val .bool then return .prim op a.kind args
    a.require .large
    return neg a
  | "-", [a] =>
    unless (← a.ty).numeric do throw "expected number"
    return .prim op a.kind args
  | "fst", [a] | "snd", [a] =>
    let .prod t u ← a.ty | throw "expected product"
    return .prim op (.val (if op == "fst" then t else u)) args
  | "pair", [a, b] => return .prim op (.val (.prod (← a.ty) (← b.ty))) args
  | _, [a, b] =>
    if ["+", "-", "*", "/", "%", ">>", "<<", "<", "<=", ">", ">="].contains op then
      unless (← a.ty).numeric do throw "expected numeric operands"
      b.require a.kind
      let k := if ["<", "<=", ">", ">="].contains op then Kind.val .prop else a.kind
      return .prim op k args
  | _, [a] =>
    if let some t := Ty.base op then
      unless t.numeric && (← a.ty).numeric do throw "invalid conversion"
      return .prim op (.val t) args
  | _, _ => pure ()
  let a :: rest := args | throw s!"unknown primitive {op}"
  return .prim op (.val (← seqPrim op (← a.ty) rest)) args

def call (c : Context) (n : String) (ts : List Ty) (es : List Term) : Res Term := do
  let some d := c.globals.specs.find? (·.header.name == n) | throw s!"undefined spec {n}"
  let s ← typeArgs c d.header ts
  checkArgs es (d.params.map fun (_, t) => t.inst s)
  return .mk (.call n ts) (d.result.inst s) es

def binder (op : Op) (body : Term) : Res Term := do
  match op with
  | .lam t =>
    unless t.sortOf == .type do throw "lambda domain must be a Type"
    return .mk op (.val (.arrow t (← body.ty))) [body]
  | .quant all t =>
    body.require .large
    return quant all t body
  | _ => throw "invalid binder"

/-- Look up a proof statement (user theorem or prelude lemma) specialized at `ts`. -/
def lookupProofStmt (c : Context) (name : String) (ts : List Ty) : Res (PropExpr × PolicyFloor × Bool) := do
  if let some d := c.globals.proofs.find? (·.header.name == name) then
    let s ← typeArgs c d.header ts
    return (d.statement.inst s [], d.floor, d.pending)
  if let some d := Prelude.lookup name then
    let s ← typeArgs c d.header ts
    return (d.statement.inst s [], .none, false)
  throw s!"unknown Respects proof {name}"

/-- Expected Respects proposition for a unary or binary quotient lift. -/
def respectsTarget (q : QuotDecl) (sub : Params) (baseTy retTy : Ty) (fn : Term) (binary : Bool) : PropExpr :=
  if !binary then
    let x := Term.var "#qx" baseTy
    let y := Term.var "#qy" baseTy
    let fx := Term.prim "app" (.val retTy) [fn, x]
    let fy := Term.prim "app" (.val retTy) [fn, y]
    close [("#qx", baseTy), ("#qy", baseTy)] [("#hr", quotRelProp q sub x y)] (eqn fx fy)
  else
    let a := Term.var "#qa" baseTy
    let b := Term.var "#qb" baseTy
    let x := Term.var "#qx" baseTy
    let y := Term.var "#qy" baseTy
    let row := fun u => Term.prim "app" (.val (.arrow baseTy retTy)) [fn, u]
    let fax := Term.prim "app" (.val retTy) [row a, x]
    let fby := Term.prim "app" (.val retTy) [row b, y]
    close [("#qa", baseTy), ("#qb", baseTy), ("#qx", baseTy), ("#qy", baseTy)]
      [("#h1", quotRelProp q sub a b), ("#h2", quotRelProp q sub x y)] (eqn fax fby)

mutual
/-- Compute the axiom policy floor of a checked term (from specs and quotient lifts). -/
def termFloor (c : Context) : Term → PolicyFloor
  | .mk op _ es =>
    let child := termFloorList c es
    let own : PolicyFloor := match op with
      | .call n _ =>
        match c.globals.specs.find? (fun d => d.header.name == n) with
        | some d => d.floor
        | none => .none
      | .subobjMk (.lemma n ..) =>
        ((c.globals.proofs.find? (·.header.name == n)).map (·.floor)).getD .none
      | .quotLift _ _ resp binary =>
        let rFloor : PolicyFloor := match c.globals.proofs.find? (fun d => d.header.name == resp) with
          | some d => d.floor
          | none => .none
        (if binary then PolicyFloor.constructive else PolicyFloor.none).join rFloor
      | _ => .none
    own.join child

private def termFloorList (c : Context) : List Term → PolicyFloor
  | [] => .none
  | a :: as => (termFloor c a).join (termFloorList c as)
end

def checkQuotLift (c : Context) (qName : String) (ts : List Ty) (resp : String) (binary : Bool)
    (es : List Term) : Res Kind := do
  let (q, sub, baseTy) ← quotLookup c qName ts
  let qTy := Ty.quot qName ts
  let fn :: inputs := es | throw "Quotient.lift requires a function"
  let retTy ← if binary then do
      let [a, b] := inputs | throw "binary Quotient.lift requires two quotient arguments"
      a.require (.val qTy)
      b.require (.val qTy)
      let .arrow d1 (.arrow d2 r) ← fn.ty | throw "binary Quotient.lift requires binary function"
      unless d1 == baseTy && d2 == baseTy do throw "Quotient.lift carrier mismatch"
      pure r
    else do
      let .arrow d r ← fn.ty | throw "Quotient.lift requires a function on carrier"
      unless d == baseTy do throw "Quotient.lift carrier mismatch"
      match inputs with
      | [] => pure (.arrow qTy r)
      | [a] => a.require (.val qTy); pure r
      | _ => throw "wrong Quotient.lift arity"
  let codTy := if !binary && inputs.isEmpty then
      match retTy with | .arrow _ r => r | r => r
    else retTy
  let (stmt, _, _) ← lookupProofStmt c resp ts
  let expected := respectsTarget q sub baseTy codTy fn binary
  defEq c stmt expected
  return .val retTy

namespace Check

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

def checkWitness (c : Context) (p : Term) (w : SubobjWitness) (args : List Term) : Res Unit := do
  let hyp := fun x => show Res Term from do
    let some q := c.facts.lookup x | throw s!"unknown hypothesis {x}"
    return q
  match w, args with
  | .decide, [] => decideGoal c p
  | .hyp x, [] => defEq c (← hyp x) p
  | .lemma n ts hs, _ =>
    let (stmt, _, pending) ← lookupProofStmt c n ts
    if pending then throw s!"unclosed constructor proof {n}"
    let mut q := stmt
    for v in args do
      let .mk (.quant true t) _ [b] := q | throw "expected a value parameter"
      v.require (.val t)
      q := Term.openAt v 0 b
    for x in hs do
      let .mk (.prim "->") _ [a,b] := q | throw "expected an implication"
      defEq c (← hyp x) a
      q := b
    defEq c q p
  | _, _ => throw "unexpected witness arguments"

mutual
/-- Recompute every annotation, including those inside motives supplied by callers. -/
def checkTerm (c : Context) (bound : List Ty) : Term → Res Unit
  | e@(.mk (.lam t) _ [b]) => do
    checkTy c t
    checkTerm c (t :: bound) b
    unless (← binder (.lam t) b) == e do throw "invalid binder type"
  | e@(.mk (.quant all t) _ [b]) => do
    checkTy c t
    checkTerm c (t :: bound) b
    unless (← binder (.quant all t) b) == e do throw "invalid binder type"
  | .mk (.matchExpr scrutTy cs) k (scrut :: arms) => do
    checkTy c scrutTy
    checkTerm c bound scrut
    scrut.require (.val scrutTy)
    let ctors ← constructors c scrutTy
    unless cs == ctors.map (fun (n, fs) => (n, fs.length)) && arms.length == ctors.length do
      throw "invalid match expression branches"
    checkArms c bound k ctors arms
  | e@(.mk op k es) => do
    checkTermList c bound es
    match op, es with
    | .input x, [] =>
      let some s := c.snapshots | throw "input outside fn"
      unless (s.inputs.lookup x).map Kind.val == some k do throw "invalid entry variable"
    | .var x, [] =>
      let t := if x == "result" then c.snapshots.bind (·.result) else c.vars.lookup x
      unless t.map Kind.val == some k do throw "unknown variable or type mismatch"
    | .bound i, [] =>
      unless bound[i]?.map Kind.val == some k do throw "loose index or type mismatch"
    | .lit _, [] => unless (← e.ty).numeric do throw "invalid literal"
    | .prim n, _ =>
      unless (← prim c n es (some k)) == e do throw "invalid primitive"
    | .call n ts, _ =>
      unless (← call c n ts es) == e do throw "invalid call"
    | .ctor n, _ =>
      let t ← e.ty
      checkTy c t
      let some fields := (← constructors c t).lookup n | throw "invalid constructor"
      checkArgs es fields
    | .subobjMk wit, a :: args =>
      let (base, pred) ← subobjParts c (← e.ty)
      a.require (.val base)
      checkWitness c (Term.openAt a 0 pred) wit args
    | .subobjVal, [a] =>
      unless (← subobjVal c a) == e do throw "invalid subobject projection"
    | .quotMk qName ts, [rep] =>
      let (_, _, baseTy) ← quotLookup c qName ts
      rep.require (.val baseTy)
      unless k == .val (.quot qName ts) do throw "invalid quotient constructor type"
    | .quotLift qName ts resp binary, _ =>
      let expected ← checkQuotLift c qName ts resp binary es
      unless k == expected do throw "invalid Quotient.lift type"
    | .snapshot x entry put, _ =>
      unless k == .val (← checkProjection c x entry put es) do throw "invalid projection"
    | _, _ => throw "invalid term structure"
termination_by e => sizeOf e

private def checkTermList (c : Context) (bound : List Ty) (es : List Term) : Res Unit :=
  match es with
  | [] => pure ()
  | a :: as => do checkTerm c bound a; checkTermList c bound as
termination_by sizeOf es

private def checkArms (c : Context) (bound : List Ty) (k : Kind)
    (ctors : List (String × List Ty)) (arms : List Term) : Res Unit :=
  match ctors, arms with
  | [], [] => pure ()
  | (_, fields) :: cs, arm :: rest => do
    checkTerm c (fields ++ bound) arm
    arm.require k
    checkArms c bound k cs rest
  | _, _ => throw "invalid match expression branches"
termination_by sizeOf arms
end

def formula (c : Context) (p : Term) : Res Unit := do
  checkTerm c [] p
  p.require .large

def subobject (c : Context) (d : SubobjDecl) : Res Unit := do
  checkTy c d.base
  checkTerm c [d.base] d.pred
  d.pred.require .large
  if !d.large && (d.base.sortOf != .type || d.pred.kind != .val .prop) then
    throw "small subobject requires Type and Proposition"
  if let some n := d.witness then
    let some thm := c.globals.proofs.find? (·.header.name == n) | throw s!"unknown witness theorem {n}"
    if thm.pending then throw s!"unclosed witness theorem {n}"
    let sub ← typeArgs c thm.header (d.header.typeParams.map fun (x, _) => .tvar x)
    defEq c (thm.statement.inst sub []) (quant false d.base d.pred)

end Check
end LambekLang.PSTT
