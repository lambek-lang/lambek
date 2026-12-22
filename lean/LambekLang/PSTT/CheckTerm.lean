import LambekLang.PSTT.CheckBase

namespace LambekLang.PSTT

def constructors (c : Context) (t : Ty) : Res (List (String × List Ty)) := do
  match t with
  | .seq a => return [("nil",[]),("cons",[a,t])]
  | .opt a => return [("None",[]),("Some",[a])]
  | .bool => return [("false",[]),("true",[])]
  | .nat => return [("zero",[]),("succ",[.nat])]
  | .data n [] =>
    let some d := c.globals.enums.find? (·.name == n) | throw "unknown enum"
    return d.ctors
  | _ => throw "expected inductive data"

def checkArgs (es : List Term) (ts : List Ty) : Res Unit := do
  unless es.length == ts.length do throw "wrong arity"
  for e in es, t in ts do e.require (.val t)

def decidableTy : Ty → Bool
  | .seq t | .opt t => decidableTy t
  | .prod a b => decidableTy a && decidableTy b
  | t => t.numeric || t == .bool || t == .unit

def decidableFormula : Term → Bool
  | .mk (.prim op) _ [] => op == "true" || op == "false"
  | .mk (.prim op) _ [a,b] =>
    if ["&&","||","->","<->"].contains op then decidableFormula a && decidableFormula b
    else ["==","<","<=",">",">="].contains op && a.ty.toOption.any decidableTy
  | _ => false

def checkCond (c : Context) (p : Term) : Res Unit := do
  p.require .large
  unless decidableFormula (← reduce c 128 p) do throw "no constructive decision procedure"

def checkProjection (c : Context) (x : String) (entry put : Bool) (args : List Term) : Res Ty := do
  let some s := c.snapshots | throw "snapshot outside func"
  let caps := if entry then s.entry else s.current
  let some cap := caps.lookup x | throw s!"unknown capability {x}"
  match cap.regime with
  | .uninit => throw "val on Uninit"
  | .consumed => throw "val on consumed capability"
  | .atomic q => unless q == ["1"] do throw "val on shared atomic"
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
  let .seq a := t | throw "expected Seq"
  match op with
  | "len" => checkArgs args []; return .nat
  | "get?" => checkArgs args [.nat]; return .opt a
  | "index" =>
    checkArgs args [.nat]
    unless a.numeric || a == .bool do throw "use get? for generic elements"
    return a
  | "append" => checkArgs args [t]; return t
  | "take" | "drop" => checkArgs args [.nat]; return t
  | "slice" => checkArgs args [.nat,.nat]; return t
  | "set" => checkArgs args [.nat,a]; return t
  | _ => throw s!"unknown sequence operation {op}"

def prim (c : Context) (op : String) (args : List Term) (hint : Option Kind := none) :
    Res Term := do
  match op, args with
  | "true", [] | "false", [] =>
    if hint == some (.val .bool) then return .mk (.ctor op) (.val .bool) []
    return .prim op (.val .prop) []
  | "app", [f,a] =>
    let .arrow t u ← f.ty | throw "expected function"
    a.require (.val t)
    return .prim op (.val u) args
  | "if", [p,a,b] =>
    checkCond c p
    if a.kind.isProp && b.kind.isProp then
      return .prim op (.formula (p.kind == .large || a.kind == .large || b.kind == .large)) args
    b.require a.kind
    return .prim op a.kind args
  | "==", [a,b] | "!=", [a,b] =>
    b.require (.val (← a.ty))
    return if op == "==" then eqn a b else neg (eqn a b)
  | "&&", [a,b] | "||", [a,b] | "->", [a,b] | "<->", [a,b] =>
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
  | "pair", [a,b] => return .prim op (.val (.prod (← a.ty) (← b.ty))) args
  | _, [a,b] =>
    if ["+","-","*","/","%",">>","<<","<","<=",">",">="].contains op then
      unless (← a.ty).numeric do throw "expected numeric operands"
      b.require a.kind
      let k := if ["<","<=",">",">="].contains op then Kind.val .prop else a.kind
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
  checkArgs es (d.params.map fun (_,t) => t.inst s)
  return .mk (.call n ts) (d.result.inst s) es

def binder (op : Op) (body : Term) : Res Term := do
  match op with
  | .lam t =>
    unless t.sortOf == .set do throw "lambda domain must be a Set"
    return .mk op (.val (.arrow t (← body.ty))) [body]
  | .quant all t =>
    body.require .large
    return quant all t body
  | _ => throw "invalid binder"

namespace Check

/-- Recompute every annotation, including those inside motives supplied by callers. -/
def checkTerm (c : Context) (bound : List Ty) (e : Term) : Res Unit := do
  match e with
  | .mk op k es =>
    let mut bs := bound
    match op with
    | .lam t | .quant _ t => checkTy c t; bs := t :: bs
    | _ => pure ()
    for a in es do checkTerm c bs a
    match op, es with
    | .input x, [] =>
      let some s := c.snapshots | throw "input outside function"
      unless (s.inputs.lookup x).map Kind.val == some k do throw "invalid entry variable"
    | .var x, [] =>
      let t := if x == "result" then c.snapshots.bind (·.result) else c.vars.lookup x
      unless t.map Kind.val == some k do throw "unknown variable or type mismatch"
    | .bound i, [] =>
      unless bs[i]?.map Kind.val == some k do throw "loose index or type mismatch"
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
    | .lam _, [b] | .quant .., [b] =>
      unless (← binder op b) == e do throw "invalid binder type"
    | .snapshot x entry put, _ =>
      unless k == .val (← checkProjection c x entry put es) do throw "invalid projection"
    | _, _ => throw "invalid term structure"

def formula (c : Context) (p : Term) : Res Unit := do
  checkTerm c [] p
  p.require .large

end Check
end LambekLang.PSTT
