import LambekLang.PSTT.ToKexpEncode
import LambekLang.PSTT.Check

namespace LambekLang.PSTT.ToKexp
open Lean

abbrev E := Expr
def c (n : Name) (us : List Level := []) := mkConst n us
def one (n : Name) := c n [.one]
def zero (n : Name) := c n [.zero]
def prop := mkSort Level.zero
def arr (a b : E) := mkForall .anonymous .default a (b.liftLooseBVars 0 1)
def constFn (a b : E) := mkLambda .anonymous .default a (b.liftLooseBVars 0 1)
def lam (x t b : E) := mkLambda .anonymous .default t (b.abstract #[x])
def localVar (s : String) := mkFVar ⟨.str `v s⟩
def tv (s : String) := mkFVar ⟨.str `T s⟩
def inst (s : String) := mkFVar ⟨.str `H s⟩
def carriers := [mkFVar ⟨`WorldPerm⟩, mkFVar ⟨`PoolMap⟩]

/-- Abstract over the ambient memory carriers wherever they occur. Closed
logic proofs have no access to the implementation of a permission map. -/
structure Env where
  ctx : Context
  extra : List (String × List E) := []

def declName (e : Env) (s : String) := Name.str (.str `PSTT e.ctx.globals.pkg) s
def extraArgs (e : Env) (n : String) := (e.extra.lookup n).getD []
def ref (e : Env) (n : String) := mkAppN (c (declName e n)) (extraArgs e n).toArray
def ctorName (e : Env) (n k : String) := (declName e n).str ("C_" ++ k)

def asTy : Kind → Ty | .large => .prop | .val t => t

def signed (t : Ty) := [Ty.i8,.i16,.i32,.i64].contains t
def width (e : Env) := Check.width e.ctx.globals.wordBits
def scalar (e : Env) : Ty → Name
  | .nat => `Nat | .int => `Int | .unit => `Unit | .bool => `Bool
  | t => .mkSimple ((if signed t then "Int" else "UInt") ++ toString (width e t))

def ty (e : Env) : Ty → E
  | .prop => prop
  | .tvar x => tv x
  | .poolMap => mkFVar ⟨`PoolMap⟩
  | .worldPerm => mkFVar ⟨`WorldPerm⟩
  | .data n _ => ref e n
  | .arrow a b => arr (ty e a) (ty e b)
  | .prod a b => mkApp2 (c `Prod [.zero,.zero]) (ty e a) (ty e b)
  | .seq t => mkApp (zero `List) (ty e t)
  | .opt t => mkApp (zero `Option) (ty e t)
  | t => c (scalar e t)

def fromNat (e : Env) (t : Ty) (x : E) :=
  if t == .nat then x else mkApp (c ((scalar e t).str "ofNat")) x

def defaultVal (e : Env) : Ty → E
  | .bool => c `Bool.false
  | .unit => c `Unit.unit
  | .seq t => mkApp (zero `List.nil) (ty e t)
  | .opt t => mkApp (zero `Option.none) (ty e t)
  | t => fromNat e t (mkRawNatLit 0)

def arguments (e : Env) (h : Ast.GhostHeader) (ts : List Ty) : Array E := Id.run do
  let mut args := #[]
  for (_,b) in h.typeParams, t in ts do
    args := args.push (ty e t)
    if b == some "Inhabited" then
      args := args.push (match t with
        | .tvar x => inst x
        | _ => mkApp2 (one `Nonempty.intro) (ty e t) (defaultVal e t))
  return args

def magnitude (e : Env) (t : Ty) (x : E) :=
  if t == .int || t == .nat then x
  else mkApp (c ((scalar e t).str (if signed t then "toInt" else "toNat"))) x

private def castInt (e : Env) (t : Ty) (x : E) : E := Id.run do
  if t == .int then return x
  if t == .nat then return mkApp (c `Int.toNat) x
  let n := mkBVar 0
  let pos := mkLambda `n .default (c `Nat) (fromNat e t n)
  let neg := mkLambda `n .default (c `Nat) (mkApp2 (c ((scalar e t).str "sub"))
    (defaultVal e t) (fromNat e t (mkApp (c `Nat.succ) n)))
  return mkApp4 (one `Int.rec) (constFn (c `Int) (ty e t)) pos neg x

private def convert (e : Env) (a t : Ty) (x : E) :=
  if a == t then x else
  let v := magnitude e a x
  if signed a || a == .int then castInt e t v else fromNat e t v

private def arithmetic (e : Env) (t : Ty) (op : String) (x y : E) : Res E := do
  let n := scalar e t
  if let some f := [("+","add"),("-","sub"),("*","mul")].lookup op then
    return mkApp2 (c (n.str f)) x y
  let some f := [("/","div"),("%","mod"),(">>","shr"),("<<","shl")].lookup op
    | throw s!"unknown arithmetic operation {op}"
  let w := width e t
  if w != 0 && !signed t then
    return mkApp2 (c ((`LambekKexp.MfInitBase ++ n).str f)) x y
  let a := magnitude e t x
  let b := magnitude e t y
  let result ← match f with
    | "div" | "mod" => pure (mkApp2 (c (if t == .nat then Name.str `Nat f
        else Name.str `Int ((if t == .int then "e" else "t") ++ f))) a b)
    | _ =>
      let count := if signed t then
          let u := Name.mkSimple ("UInt" ++ toString w)
          let bits := mkApp (c (n.str ("to" ++ u.toString))) y
          mkApp2 (c `Nat.mod) (mkApp (c (u.str "toNat")) bits) (mkRawNatLit w)
        else convert e t .nat y
      let base := if t == .nat then `Nat else `Int
      pure (mkApp2 (c (base.str (if f == "shr" then "shiftRight" else "shiftLeft"))) a count)
  return if signed t then castInt e t result else result

def order (e : Env) (t : Ty) (op : String) (x y : E) (dec : Bool) : E :=
  let (a,b) := if op == ">" || op == ">=" then (y,x) else (x,y)
  let lt := op == "<" || op == ">"
  let f := if dec then (if lt then "decLt" else "decLe") else (if lt then "lt" else "le")
  -- Unsigned order is definitionally the order of the underlying naturals.
  if signed t || t == .int || t == .nat || (dec && width e t >= 32) then
    mkApp2 (c ((scalar e t).str f)) a b
  else mkApp2 (c (Name.str `Nat f)) (magnitude e t a) (magnitude e t b)

private def eqDecision (e : Env) : Ty → E
  | .seq t => mkApp2 (zero `instDecidableEqList) (ty e t) (eqDecision e t)
  | .opt t => mkApp2 (zero `Option.instDecidableEq) (ty e t) (eqDecision e t)
  | .prod a b => mkApp4 (c `instDecidableEqProd [.zero,.zero]) (ty e a) (ty e b)
      (eqDecision e a) (eqDecision e b)
  | .unit => one `instDecidableEqPUnit
  | t => c ((scalar e t).str "decEq")

private def synth (e : Env) (emit : Term → Res E) : Term → Res E
  | .mk (.prim "true") _ [] => pure (mkApp2 (c `Decidable.isTrue) (c `True) (c `True.intro))
  | .mk (.prim "false") _ [] => pure (mkApp2 (c `Decidable.isFalse) (c `False)
      (mkLambda `h .default (c `False) (mkBVar 0)))
  | .mk (.prim op) _ [a,b] => do
    let x ← emit a
    let y ← emit b
    if op == "==" then return mkApp2 (eqDecision e (← a.ty)) x y
    if ["<","<=",">",">="].contains op then return order e (← a.ty) op x y true
    let l ← synth e emit a
    if op == "->" && b == truth false then return mkApp2 (c `instDecidableNot) x l
    let r ← synth e emit b
    if op == "->" then return mkApp4 (c `forall_prop_decidable) x (constFn x y) l (constFn x r)
    let some n := [("&&",`instDecidableAnd),("||",`instDecidableOr),("<->",`instDecidableIff)].lookup op
      | throw "no decision procedure"
    return mkApp4 (c n) x y l r
  | _ => throw "no decision procedure"

private def sequence (e : Env) (a : Ty) (op : String) (xs : List E) : Res E := do
  let .seq t := a | throw "expected sequence"
  let u := ty e t
  match op,xs with
  | "len",[s] => return mkApp2 (zero `List.length) u s
  | "append",[s,v] => return mkApp3 (zero `List.append) u s v
  | "take",[s,i] | "drop",[s,i] => return mkApp3 (zero (.str `List op)) u i s
  | "slice",[s,i,j] =>
    return mkApp3 (zero `List.take) u (mkApp2 (c `Nat.sub) j i) (mkApp3 (zero `List.drop) u i s)
  | "set",[s,i,v] => return mkApp4 (zero `List.set) u s i v
  | "get?",[s,i] => return mkApp3 (zero `LambekKexp.MfInitBase.Seq.getElem?) u s i
  | "index",[s,i] => return mkApp4 (zero `LambekKexp.MfInitBase.Seq.getD) u s i (defaultVal e t)
  | _,_ => throw s!"invalid sequence operation {op}"

private def primitive (e : Env) (op : String) (a t : Ty) (xs : List E) : Res E := do
  match op,xs with
  | "true",[] => return c `True
  | "false",[] => return c `False
  | "app",[f,x] => return mkApp f x
  | "==",[x,y] => return mkApp3 (one `Eq) (ty e a) x y
  | "&&",[x,y] => return mkApp2 (c (if t == .bool then `Bool.and else `And)) x y
  | "||",[x,y] => return mkApp2 (c (if t == .bool then `Bool.or else `Or)) x y
  | "!",[x] => return mkApp (c `Bool.not) x
  | "->",[x,y] => return arr x y
  | "<->",[x,y] => return mkApp2 (c `Iff) x y
  | "pair",[x,y] =>
    let .prod l r := t | throw "expected product"
    return mkApp4 (c `Prod.mk [.zero,.zero]) (ty e l) (ty e r) x y
  | "fst",[x] | "snd",[x] =>
    let .prod l r := a | throw "expected product"
    return mkApp3 (c (.str `Prod op) [.zero,.zero]) (ty e l) (ty e r) x
  | "-",[x] => arithmetic e a "-" (defaultVal e a) x
  | _,_ =>
    if a matches .seq _ then return ← sequence e a op xs
    if let [x] := xs then return convert e a t x
    let [x,y] := xs | throw "invalid primitive"
    if ["<","<=",">",">="].contains op then return order e a op x y false
    arithmetic e a op x y

private def ctor (e : Env) (t : Ty) (n : String) : Res E := do
  match t with
  | .seq a => return mkApp (zero (.str `List n)) (ty e a)
  | .opt a => return mkApp (zero (.str `Option n.toLower)) (ty e a)
  | .data s [] => return mkAppN (c (ctorName e s n)) (extraArgs e s).toArray
  | .bool | .nat => return c ((scalar e t).str n)
  | _ => throw "invalid constructor"

private def compile (e : Env) (fuel : Nat) (p : Term) : Res E := do
  match fuel with
  | 0 => throw "term nesting limit"
  | f+1 =>
    let .mk op k es := p
    let t := asTy k
    let xs ← es.mapM (compile e f)
    match op,xs with
    | .var n,[] => return localVar n
    | .bound i,[] => return mkBVar i
    | .lit n,[] => return fromNat e t (mkRawNatLit n)
    | .call n ts,_ =>
      let some d := e.ctx.globals.specs.find? (·.header.name == n) | throw "unknown spec"
      return mkAppN (ref e n) (arguments e d.header ts ++ xs.toArray)
    | .ctor n,_ => return mkAppN (← ctor e t n) xs.toArray
    | .lam a,[b] => return mkLambda .anonymous .default (ty e a) b
    | .quant true a,[b] => return mkForall .anonymous .default (ty e a) b
    | .quant false a,[b] =>
      return mkApp2 (one `Exists) (ty e a) (mkLambda .anonymous .default (ty e a) b)
    | .prim "if",[q,x,y] =>
      let cond :: _ := es | throw "missing condition"
      let dec ← synth e (compile e f) (← reduce e.ctx 128 cond)
      return mkApp5 (one `ite) (ty e t) q dec x y
    | .prim n,_ => primitive e n (es.head?.map (asTy ·.kind) |>.getD t) t xs
    | _,_ => throw "open or malformed term"

def term (e : Env) := compile e 1024
def decision (e : Env) (p : Term) : Res E := do
  synth e (term e) (← reduce e.ctx 128 p)

end LambekLang.PSTT.ToKexp
