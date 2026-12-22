import LambekLang.PSTT.QuotBase

namespace LambekLang.PSTT.Quot
open Lean ToKexp
open Ast (GhostExpr)

private def liftFn (q : Instance) (target fn respect : E) :=
  mkApp5 (c `Quot.lift [.one,.one]) q.carrier q.rel target fn respect

private def aux (n : String) := mkFVar ⟨.str `quotAux n⟩

private def lengthWitness (s : Scope) (q : Instance) (n : String) (target : Ty) (fn : E) : Res E := do
  let .seq t := q.base | throw "length expects a sequence"
  let u := s.typeOf t
  expect s q.rel (mkApp (zero `List.Perm) u)
  let x := aux "xs"
  let len := mkApp2 (zero `List.length) u x
  let isLen := n == "length_respects"
  unless target == (if isLen then Ty.nat else Ty.prop) do throw "wrong lift codomain"
  expect s (mkApp fn x) (if isLen then len else arr (equality (c `Nat) len (mkRawNatLit 0)) (c `False))
  return mkApp (c (if isLen then ``length else ``nonempty)) u

private def unaryLift (s : Scope) (q : Instance) (t : Ty) (fn : E) (n : String) : Res E := do
  let x := aux "x"
  let y := aux "y"
  let u := s.typeOf t
  let target := pi [(x,q.carrier),(y,q.carrier)]
    (arr (mkApp2 q.rel x y) (equality u (mkApp fn x) (mkApp fn y)))
  let h ← if n == "length_respects" || n == "nonempty_respects" then
      lengthWitness s q n t fn
    else s.witness n target
  return liftFn q u fn h

/-- Derive the binary operation from two unary lifts. Row equality follows
    pointwise by quotient induction, so the data never depend on a section. -/
private def binaryLift (s : Scope) (q : Instance) (t : Ty) (fn : E) (n : String) : Res E := do
  let [refl,_,_] := q.laws | throw "missing reflexivity"
  let a := aux "a"
  let b := aux "b"
  let x := aux "x"
  let y := aux "y"
  let h := aux "h"
  let k := aux "k"
  let z := aux "z"
  let u := s.typeOf t
  let d := q.carrier
  let v := s.typeOf q.ty
  let hab := mkApp2 q.rel a b
  let hxy := mkApp2 q.rel x y
  let target := pi [(a,d),(b,d),(x,d),(y,d)]
    (arr hab (arr hxy (equality u (mkApp2 fn a x) (mkApp2 fn b y))))
  let w ← s.witness n target
  let inner := lams [(x,d),(y,d),(k,hxy)] (mkApp6 w a a x y (mkApp refl a) k)
  let row := lam a d (liftFn q u (mkApp fn a) inner)
  let left := mkApp row a
  let right := mkApp row b
  let motive := lam z v (equality u (mkApp left z) (mkApp right z))
  let step := lam x d (mkApp6 w a b x x h (mkApp refl x))
  let pointwise := mkApp4 (one `Quot.ind) d q.rel motive step
  let outer := lams [(a,d),(b,d),(h,hab)] (mkApp5 (c ``Support.funExt) v u left right pointwise)
  return liftFn q (arr v u) row outer

private def make (s : Scope) (n : String) (a : Value) (hint : Option Kind) : Res Value := do
  let some d := s.families.find? (·.header.name == n) | throw "unknown constructor"
  let mut sub ← matchType [] d.base (← a.ty)
  if let some (.val (.data m ts)) := hint then
    sub ← matchType sub (.data n (d.header.typeParams.map fun p => .tvar p.1)) (.data m ts)
  let ts ← orderedArgs d.header sub
  let mk := mkAppN (c (s.sym (n ++ ".mk"))) (ts.map s.typeOf).toArray
  return ⟨.val (.data n ts),mkApp mk a.code⟩

private def binary (s : Scope) (op : String) (a b : Value) : Res Value := do
  if op == "->" then
    unless a.kind.isProp && b.kind.isProp do throw "expected formulas"
    return ⟨.formula (a.kind == .large || b.kind == .large),arr a.code b.code⟩
  let t ← a.ty
  unless a.kind == b.kind do throw "different operand types"
  match op with
  | "==" =>
    return ⟨.formula (t != .prop && t.sortOf == .col),equality (s.typeOf t) a.code b.code⟩
  | "append" | "Perm" =>
    let .seq u := t | throw "expected sequence"
    let k := if op == "append" then a.kind else .val .prop
    let fn := zero (if op == "append" then `List.append else `List.Perm)
    return ⟨k,mkApp3 fn (s.typeOf u) a.code b.code⟩
  | _ => throw s!"unsupported operator {op}"

private def appSig (s : Scope) (n : String) : Res Signature := do
  let some d := s.specs.find? (·.header.name == n) | throw s!"unknown spec {n}"
  return d

/-- Brackets are checked only after a nominal expected type is available.
    In a polymorphic call the formal quotient head fixes that name while
    the representative determines the remaining Set parameters. -/
def expr (fuel : Nat) (s : Scope) (e : GhostExpr) (hint : Option Kind := none) : Res Value := do
  match fuel with
  | 0 => throw "expression nesting limit"
  | f+1 =>
    let v ← (show Res Value from match e with
      | .var "true" => return ⟨.val .prop,c `True⟩
      | .var "false" => return ⟨.val .prop,c `False⟩
      | .var x => do
        let some t := s.vars.lookup x | throw s!"unknown variable {x}"
        return ⟨.val t,localVar x⟩
      | .lit n => return ⟨.val .nat,mkRawNatLit n⟩
      | .quot a => do
        let some (.val (.data n ts)) := hint | throw "brackets require an expected quotient"
        let q ← s.family (.data n ts)
        make s n (← expr f s a (some (.val q.base))) hint
      | .app (.field (.var n) "mk") [a] => do make s n (← expr f s a) hint
      | .binary op a b => do
        if op == "==" && (a matches .quot _) then
          let y ← expr f s b
          return ← binary s op (← expr f s a (some y.kind)) y
        let x ← expr f s a
        binary s op x (← expr f s b (if op == "->" then some .large else some x.kind))
      | .app (.var "Eq") [a,b] => expr f s (.binary "==" a b) hint
      | .app (.var "Perm") [a,b] => expr f s (.binary "Perm" a b) hint
      | .app (.var "append") [a,b] => expr f s (.binary "append" a b) hint
      | .field a "len" | .app (.var "len") [a] => do
        let x ← expr f s a
        let .seq t ← x.ty | throw "length expects a sequence"
        return ⟨.val .nat,mkApp2 (zero `List.length) (s.typeOf t) x.code⟩
      | .quant true x t b => do
        let u ← s.resolve t
        let p ← expr f (← s.bind x u) b (some .large)
        return ⟨.formula (u.sortOf == .col || p.kind == .large),
          pi [(localVar x,s.typeOf u)] p.code⟩
      | .lam (x::xs) body => do
        let some (.val (.arrow a b)) := hint | throw "lambda requires expected arrow"
        let arg := if xs.isEmpty then body else GhostExpr.lam xs body
        let y ← expr f (← s.bind x a) arg (some (.val b))
        return ⟨.val (.arrow a b),lam (localVar x) (s.typeOf a) y.code⟩
      | .app (.var "quot_lift") (fn :: .var h :: args) => do
        let some (.val result) := hint | throw "lift requires a Set or Col result"
        let (q,t,inputs) ← (show Res (Instance × Ty × List E) from do
          match args with
          | [] =>
            let .arrow dom cod := result | throw "expected a function on a quotient"
            return (← s.family dom,cod,[])
          | a :: rest =>
            let x ← expr f s a
            let q ← s.family (← x.ty)
            match rest with
            | [] => return (q,result,[x.code])
            | [b] => return (q,result,[x.code,(← expr f s b (some x.kind)).code])
            | _ => throw "wrong quotient lift arity")
        let mut dom := Ty.arrow q.base t
        if inputs.length == 2 then dom := .arrow q.base dom
        let body ← (show Res GhostExpr from do
          if let .var n := fn then
            if (s.vars.lookup n).isNone then
              let names := if inputs.length == 2 then ["_left","_right"] else ["_rep"]
              return .lam names (.app (.var n) (names.map GhostExpr.var))
          return fn)
        let g ← expr f s body (some (.val dom))
        let lifted ← if inputs.length == 2 then binaryLift s q t g.code h
          else unaryLift s q t g.code h
        return ⟨.val result,mkAppN lifted inputs.toArray⟩
      | .app (.var n) args => do
        if n == "quot_ind" then throw "quot_ind requires a proposition motive"
        if n == "quot_lift" then throw "quot_lift requires a Respects theorem"
        if let some t := s.vars.lookup n then
          let mut fn := localVar n
          let mut u := t
          for a in args do
            let .arrow dom cod := u | throw "expected function"
            fn := mkApp fn (← expr f s a (some (.val dom))).code
            u := cod
          return ⟨.val u,fn⟩
        let d ← appSig s n
        unless d.params.length == args.length do throw "wrong spec arity"
        let mut sub := []
        let mut values := #[]
        for a in args, (_,t) in d.params do
          let h := (resolved sub t).map Kind.val
          let x ← match a,t,h with
            | .quot r,.data m _,none => do make s m (← expr f s r) none
            | _,_,_ => expr f s a h
          sub ← matchType sub t (← x.ty)
          values := values.push x.code
        let ts ← orderedArgs d.header sub
        return ⟨d.result.inst sub,mkAppN (c (s.sym n)) ((ts.map s.typeOf).toArray ++ values)⟩
      | _ => throw "unsupported quotient expression")
    v.check hint

end LambekLang.PSTT.Quot
