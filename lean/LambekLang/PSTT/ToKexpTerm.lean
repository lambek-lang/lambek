import LambekLang.PSTT.QuotSupport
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

structure RecTarget where
  specName : String
  recIdx : Nat
  recVar : String
  ihExpr : E

/-- Abstract over the ambient memory carriers wherever they occur. Closed
logic proofs have no access to the implementation of a permission map. -/
structure Env where
  ctx : Context
  extra : List (String × List E) := []
  recTarget : Option RecTarget := none

def declName (e : Env) (s : String) := Name.str (`PSTT ++ e.ctx.globals.pkg.toName) s
def extraArgs (e : Env) (n : String) := (e.extra.lookup n).getD []
def ref (e : Env) (n : String) := mkAppN (c (declName e n)) (extraArgs e n).toArray
def ctorName (e : Env) (n k : String) := (declName e n).str ("C_" ++ k)

def asTy : Kind → Ty | .large => .prop | .val t => t

def signed (t : Ty) := [Ty.i8, .i16, .i32, .i64].contains t
def width (e : Env) := Check.width e.ctx.globals.wordBits
def scalar (e : Env) : Ty → Name
  | .nat => `Nat | .int => `Int | .unit => `Unit | .bool => `Bool
  | t => .mkSimple ((if signed t then "Int" else "UInt") ++ toString (width e t))

def fromNat (e : Env) (t : Ty) (x : E) :=
  if t == .nat then x else mkApp (c ((scalar e t).str "ofNat")) x

def defaultVal (e : Env) (t : Ty) : E :=
  if t == .bool then c `Bool.false else fromNat e t (mkRawNatLit 0)

private def typeArguments (h : Ast.GhostHeader) (args : List (E × Option E)) : Array E := Id.run do
  let mut out := #[]
  for (_, b) in h.typeParams, (u, proof) in args do
    out := out.push u
    if b == some "Inhabited" then out := out ++ proof.toArray
  return out

/-- Nonempty evidence lives in Prop. In particular there is no operation
    extracting a chosen value from a subobject existence theorem. -/
private def typeInfo (e : Env) (fuel : Nat) (t : Ty) : E × Option E :=
  let intro := fun u a => mkApp2 (one `Nonempty.intro) u a
  let plain := fun (u : E) => (u, none)
  match t with
  | .prop => plain prop
  | .tvar x => (tv x, some (inst x))
  | .poolMap => plain (mkFVar ⟨`PoolMap⟩)
  | .worldPerm => plain (mkFVar ⟨`WorldPerm⟩)
  | .data n _ => plain (ref e n)
  | .subobj n ts _ =>
    let args := ts.map (typeInfo e fuel)
    let decl := e.ctx.globals.subobjs.find? (·.header.name == n)
    let params := (extraArgs e n).toArray ++ (decl.map fun d => typeArguments d.header args).getD #[]
    let proof := decl.bind (·.witness) |>.map fun _ => mkAppN (c ((declName e n).str "nonempty")) params
    (mkAppN (c (declName e n)) params, proof)
  | .quot n ts =>
    let params := (extraArgs e n ++ ts.map fun a => (typeInfo e fuel a).1).toArray
    let u := mkAppN (c (declName e n)) params
    (u, do
      match fuel, e.ctx.globals.quots.find? (·.header.name == n) with
      | f+1, some q =>
        let (base, h) := typeInfo e f (q.base.inst ((q.header.typeParams.map Prod.fst).zip ts))
        let mk := mkAppN (c ((declName e n).str "mk")) params
        return mkApp4 (c ``Support.mapNonempty) base u mk (← h)
      | _, _ => none)
  | .arrow a b => plain (arr (typeInfo e fuel a).1 (typeInfo e fuel b).1)
  | .prod a b =>
    let (u, hu) := typeInfo e fuel a
    let (v, hv) := typeInfo e fuel b
    (mkApp2 (c `Prod [.zero, .zero]) u v, do return mkApp4 (c ``Support.prodNonempty) u v (← hu) (← hv))
  | .seq a | .opt a =>
    let seq := t matches .seq _
    let v := (typeInfo e fuel a).1
    let u := mkApp (zero (if seq then `List else `Option)) v
    (u, some (intro u (mkApp (zero (if seq then `List.nil else `Option.none)) v)))
  | .unit => (c `Unit, some (intro (c `Unit) (c `Unit.unit)))
  | _ =>
    let u := c (scalar e t)
    (u, some (intro u (defaultVal e t)))
termination_by (fuel, sizeOf t)

def ty (e : Env) (t : Ty) := (typeInfo e 16 t).1

def arguments (e : Env) (h : Ast.GhostHeader) (ts : List Ty) :=
  typeArguments h (ts.map (typeInfo e 16))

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
  if let some f := [("+", "add"), ("-", "sub"), ("*", "mul")].lookup op then
    return mkApp2 (c (n.str f)) x y
  let some f := [("/", "div"), ("%", "mod"), (">>", "shr"), ("<<", "shl")].lookup op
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
  let (a, b) := if op == ">" || op == ">=" then (y, x) else (x, y)
  let lt := op == "<" || op == ">"
  let f := if dec then (if lt then "decLt" else "decLe") else (if lt then "lt" else "le")
  if signed t || t == .int || t == .nat || (dec && width e t >= 32) then
    mkApp2 (c ((scalar e t).str f)) a b
  else mkApp2 (c (Name.str `Nat f)) (magnitude e t a) (magnitude e t b)

private def eqDecision (e : Env) : Ty → E
  | .seq t => mkApp2 (zero `instDecidableEqList) (ty e t) (eqDecision e t)
  | .opt t => mkApp2 (zero `Option.instDecidableEq) (ty e t) (eqDecision e t)
  | .prod a b => mkApp4 (c `instDecidableEqProd [.zero, .zero]) (ty e a) (ty e b)
      (eqDecision e a) (eqDecision e b)
  | .unit => one `instDecidableEqPUnit
  | t => c ((scalar e t).str "decEq")

private def synth (e : Env) (emit : Term → Res E) : Term → Res E
  | .mk (.prim "true") _ [] => pure (mkApp2 (c `Decidable.isTrue) (c `True) (c `True.intro))
  | .mk (.prim "false") _ [] => pure (mkApp2 (c `Decidable.isFalse) (c `False)
      (mkLambda `h .default (c `False) (mkBVar 0)))
  | .mk (.prim op) _ [a, b] => do
    let x ← emit a
    let y ← emit b
    if op == "==" then return mkApp2 (eqDecision e (← a.ty)) x y
    if ["<", "<=", ">", ">="].contains op then return order e (← a.ty) op x y true
    let l ← synth e emit a
    if op == "->" && b == truth false then return mkApp2 (c `instDecidableNot) x l
    let r ← synth e emit b
    if op == "->" then return mkApp4 (c `forall_prop_decidable) x (constFn x y) l (constFn x r)
    let some n := [("&&", `instDecidableAnd), ("||", `instDecidableOr), ("<->", `instDecidableIff)].lookup op
      | throw "no decision procedure"
    return mkApp4 (c n) x y l r
  | _ => throw "no decision procedure"

private def sequence (e : Env) (a : Ty) (op : String) (xs : List E) : Res E := do
  let .seq t := a | throw "expected Sequence"
  let u := ty e t
  match op, xs with
  | "len", [s] => return mkApp2 (zero `List.length) u s
  | "append", [s, v] => return mkApp3 (zero `List.append) u s v
  | "take", [s, i] | "drop", [s, i] => return mkApp3 (zero (.str `List op)) u i s
  | "slice", [s, i, j] =>
    return mkApp3 (zero `List.take) u (mkApp2 (c `Nat.sub) j i) (mkApp3 (zero `List.drop) u i s)
  | "set", [s, i, v] => return mkApp4 (zero `List.set) u s i v
  | "get?", [s, i] => return mkApp3 (zero `LambekKexp.MfInitBase.Seq.getElem?) u s i
  | "index", [s, i] => return mkApp4 (zero `LambekKexp.MfInitBase.Seq.getD) u s i (defaultVal e t)
  | _, _ => throw s!"invalid sequence operation {op}"

private def primitive (e : Env) (op : String) (a t : Ty) (xs : List E) : Res E := do
  match op, xs with
  | "true", [] => return c `True
  | "false", [] => return c `False
  | "app", [f, x] => return mkApp f x
  | "Perm", [x, y] =>
    let .seq elem := a | throw "expected Sequence for Permutation"
    return mkApp3 (zero `List.Perm) (ty e elem) x y
  | "==", [x, y] => return mkApp3 (one `Eq) (ty e a) x y
  | "&&", [x, y] => return mkApp2 (c (if t == .bool then `Bool.and else `And)) x y
  | "||", [x, y] => return mkApp2 (c (if t == .bool then `Bool.or else `Or)) x y
  | "!", [x] => return mkApp (c `Bool.not) x
  | "->", [x, y] => return arr x y
  | "<->", [x, y] => return mkApp2 (c `Iff) x y
  | "pair", [x, y] =>
    let .prod l r := t | throw "expected product"
    return mkApp4 (c `Prod.mk [.zero, .zero]) (ty e l) (ty e r) x y
  | "fst", [x] | "snd", [x] =>
    let .prod l r := a | throw "expected product"
    return mkApp3 (c (.str `Prod op) [.zero, .zero]) (ty e l) (ty e r) x
  | "-", [x] => arithmetic e a "-" (defaultVal e a) x
  | _, _ =>
    if a matches .seq _ then return ← sequence e a op xs
    if let [x] := xs then return convert e a t x
    let [x, y] := xs | throw "invalid primitive"
    if ["<", "<=", ">", ">="].contains op then return order e a op x y false
    arithmetic e a op x y

private def ctor (e : Env) (t : Ty) (n : String) : Res E := do
  match t with
  | .seq a => return mkApp (zero (.str `List n)) (ty e a)
  | .opt a => return mkApp (zero (.str `Option n.toLower)) (ty e a)
  | .data s [] => return mkAppN (c (ctorName e s n)) (extraArgs e s).toArray
  | .bool | .nat => return c ((scalar e t).str n)
  | _ => throw "invalid constructor"

def quotRelExpr (e : Env) (q : QuotDecl) (sub : Params) : Res E := do
  match q.rel with
  | .perm elem => return mkApp (zero `List.Perm) (ty e (elem.inst sub))
  | .eq base => return mkApp (one `Eq) (ty e (base.inst sub))
  | .spec n ts =>
    let some d := e.ctx.globals.specs.find? (·.header.name == n) | throw s!"unknown relation {n}"
    return mkAppN (ref e n) (arguments e d.header (ts.map (Ty.inst sub)))

def proofRefExpr (e : Env) (name : String) (ts : List Ty) : Res E := do
  if let some d := e.ctx.globals.proofs.find? (·.header.name == name) then
    return mkAppN (ref e name) (arguments e d.header ts)
  if let some d := Prelude.lookup name then
    let lname := d.leanName.toName
    if name.startsWith "Seq.index_set_" then
      let .mk (.quant true (.seq a)) _ _ := d.statement | throw "invalid scalar specialization"
      let u := ty e a
      let args := [localVar "xs", localVar "i"] ++
        (if name.startsWith "Seq.index_set_ne_" then [localVar "j"] else []) ++ [localVar "v"]
      let doms := ty e (.seq a) :: List.replicate (args.length - 2) (c `Nat) ++ [u]
      let app := mkAppN (zero lname) ((u :: args) ++ [defaultVal e a]).toArray
      return (args.zip doms).foldr (fun (x, t) b => lam x t b) app
    let base := if ts.isEmpty || d.leanName.startsWith "LambekLang.PSTT.Quot." then c lname else zero lname
    return mkAppN base (ts.map (ty e)).toArray
  throw s!"unknown proof {name}"

def quotEquivExprs (e : Env) (q : QuotDecl) (ts : List Ty) : Res (E × E × E) := do
  let sub := (q.header.typeParams.map Prod.fst).zip ts
  match q.equiv with
  | .bundle "perm_is_equiv" =>
    let .perm elem := q.rel | throw "expected Permutation"
    let u := ty e (elem.inst sub)
    return (mkApp (zero `List.Perm.refl) u, mkApp (zero `List.Perm.symm) u, mkApp (zero `List.Perm.trans) u)
  | .bundle "eq_is_equiv" =>
    let u := ty e (q.base.inst sub)
    return (mkApp (one `Eq.refl) u, mkApp (one `Eq.symm) u, mkApp (one `Eq.trans) u)
  | .laws r s t =>
    return (← proofRefExpr e r ts, ← proofRefExpr e s ts, ← proofRefExpr e t ts)
  | _ => throw "invalid quotient equivalence"

private def compileQuotLift (e : Env) (qName : String) (ts : List Ty) (resp : String)
    (binary : Bool) (retTy : Ty) (fnE : E) (inputs : List E) : Res E := do
  let (q, sub, baseTy) ← quotLookup e.ctx qName ts
  let carrier := ty e baseTy
  let relE ← quotRelExpr e q sub
  let w ← proofRefExpr e resp ts
  let lift1 := fun target f h => mkApp5 (c `Quot.lift [.one, .one]) carrier relE target f h
  if !binary then
    let codTy := if inputs.isEmpty then match retTy with | .arrow _ r => r | r => r else retTy
    return mkAppN (lift1 (ty e codTy) fnE w) inputs.toArray
  let (reflE, _, _) ← quotEquivExprs e q ts
  let u := ty e retTy
  let v := ty e (.quot qName ts)
  let a := mkFVar ⟨.str `qLift "a"⟩
  let b := mkFVar ⟨.str `qLift "b"⟩
  let x := mkFVar ⟨.str `qLift "x"⟩
  let y := mkFVar ⟨.str `qLift "y"⟩
  let h := mkFVar ⟨.str `qLift "h"⟩
  let k := mkFVar ⟨.str `qLift "k"⟩
  let z := mkFVar ⟨.str `qLift "z"⟩
  let hab := mkApp2 relE a b
  let hxy := mkApp2 relE x y
  let inner := lam x carrier (lam y carrier (lam k hxy (mkApp6 w a a x y (mkApp reflE a) k)))
  let row := lam a carrier (lift1 u (mkApp fnE a) inner)
  let left := mkApp row a
  let right := mkApp row b
  let motive := lam z v (mkApp3 (one `Eq) u (mkApp left z) (mkApp right z))
  let step := lam x carrier (mkApp6 w a b x x h (mkApp reflE x))
  let pointwise := mkApp4 (one `Quot.ind) carrier relE motive step
  let outer := lam a carrier (lam b carrier (lam h hab (mkApp5 (c ``Support.funExt) v u left right pointwise)))
  return mkAppN (lift1 (arr v u) row outer) inputs.toArray

private def applyRecursor (e : Env) (scrutTy : Ty) (motive : E) (armEs : List E) (scrutE : E) : Res E := do
  match scrutTy with
  | .nat =>
    let [zE, sE] := armEs | throw "invalid Nat match"
    return mkApp4 (c `Nat.rec [.one]) motive zE sE scrutE
  | .seq u =>
    let [nE, cE] := armEs | throw "invalid Sequence match"
    return mkApp5 (c `List.rec [.one, .zero]) (ty e u) motive nE cE scrutE
  | .opt u =>
    let [nE, sE] := armEs | throw "invalid Option match"
    return mkApp5 (c `Option.rec [.one, .zero]) (ty e u) motive nE sE scrutE
  | .bool =>
    let [fE, tE] := armEs | throw "invalid Bool match"
    return mkApp4 (c `Bool.rec [.one]) motive fE tE scrutE
  | .data n [] =>
    return mkAppN (c ((declName e n).str "rec") [.one])
      (extraArgs e n ++ [motive] ++ armEs ++ [scrutE]).toArray
  | _ => throw "unsupported match type in ToKexp"

def decideProof (q d : E) : E := Id.run do
    let bit := mkApp2 (c `Decidable.decide) q d
    let refl := mkApp2 (one `Eq.refl) (c `Bool) (c `Bool.true)
    let m := mkLambda `b .default (c `Bool) (mkApp2 (c `Bool.Reflects) (mkBVar 0) q)
    return mkApp6 (one `Eq.subst) (c `Bool) m bit (c `Bool.true) refl
      (mkApp2 (c `Decidable.reflects_decide) q d)

private def compile (e : Env) (fuel : Nat) (p : Term) : Res E := do
  match fuel with
  | 0 => throw "term nesting limit"
  | f + 1 =>
    let .mk op k es := p
    let t := asTy k
    match op, es with
    | .matchExpr scrutTy _, scrut :: arms =>
      let scrutE ← compile e f scrut
      let ctors ← constructors e.ctx scrutTy
      let retE := ty e t
      let motive := constFn (ty e scrutTy) retE
      let mut armEs := #[]
      for ((_, fieldTys), i) in ctors.zipIdx, arm in arms do
        let vs := fieldTys.zipIdx.map fun (ft, j) => (s!"#m_{f}_{i}_{j}", ft)
        let opened := openMany (vs.map fun (x, ft) => Term.var x ft) arm
        let mut innerCtx := e.ctx
        for (x, ft) in vs do innerCtx := { innerCtx with vars := (x, ft) :: innerCtx.vars }
        let mut bodyE ← compile { e with ctx := innerCtx } f opened
        -- Nat.rec and List.rec pass an IH parameter on their recursive constructor.
        if (scrutTy == .nat && i == 1) || ((scrutTy matches .seq _) && i == 1) then
          let ih := mkFVar ⟨.str `mIh (toString f)⟩
          bodyE := lam ih retE bodyE
        bodyE := vs.foldr (fun (x, ft) acc => lam (localVar x) (ty e ft) acc) bodyE
        armEs := armEs.push bodyE
      applyRecursor e scrutTy motive armEs.toList scrutE
    | .call n ts, _ =>
      if let some rt := e.recTarget then
        if n == rt.specName then
          let some (.mk (.var v) _ []) := es[rt.recIdx]? | throw "non-structural recursive call in ToKexp"
          unless v == rt.recVar do throw "unexpected recursive argument in ToKexp"
          let mut otherEs := #[]
          for (a, idx) in es.zipIdx do
            if idx != rt.recIdx then otherEs := otherEs.push (← compile e f a)
          return mkAppN rt.ihExpr otherEs
      let xs ← es.mapM (compile e f)
      let some d := e.ctx.globals.specs.find? (·.header.name == n) | throw "unknown spec"
      return mkAppN (ref e n) (arguments e d.header ts ++ xs.toArray)
    | _, _ =>
      let xs ← es.mapM (compile e f)
      match op, xs with
      | .var n, [] => return localVar n
      | .bound i, [] => return mkBVar i
      | .lit n, [] => return fromNat e t (mkRawNatLit n)
      | .ctor n, _ => return mkAppN (← ctor e t n) xs.toArray
      | .subobjMk wit, a :: vs =>
        let .subobj n ts _ := t | throw "expected subobject"
        let some d := e.ctx.globals.subobjs.find? (·.header.name == n) | throw "unknown subobject"
        let params := (extraArgs e n).toArray ++ arguments e d.header ts
        let mk := mkAppN (c ((declName e n).str "mk")) params
        let pf ← match wit with
          | .hyp x => pure (localVar x)
          | .lemma name us hs => do
            pure (mkAppN (← proofRefExpr e name us) (vs ++ hs.map localVar).toArray)
          | .decide => do
            let (_, pred) ← subobjParts e.ctx t
            let some v := es.head? | throw "missing representative"
            let q ← reduce e.ctx 128 (Term.openAt v 0 pred)
            pure (decideProof (← compile e f q) (← synth e (compile e f) q))
        return mkApp2 mk a pf
      | .subobjVal, [a] =>
        let [v] := es | throw "missing subobject"
        let (base, pred) ← subobjParts e.ctx (← v.ty)
        let u := ty e base
        return mkApp3 (one `Subtype.val) u (mkLambda .anonymous .default u (← compile e f pred)) a
      | .quotMk qName ts, [repE] =>
        let mkFn := mkAppN (c ((declName e qName).str "mk")) (extraArgs e qName ++ ts.map (ty e)).toArray
        return mkApp mkFn repE
      | .quotLift qName ts resp binary, fnE :: inputs =>
        compileQuotLift e qName ts resp binary t fnE inputs
      | .lam a, [b] => return mkLambda .anonymous .default (ty e a) b
      | .quant true a, [b] => return mkForall .anonymous .default (ty e a) b
      | .quant false a, [b] =>
        return mkApp2 (one `Exists) (ty e a) (mkLambda .anonymous .default (ty e a) b)
      | .prim "if", [q, x, y] =>
        let cond :: _ := es | throw "missing condition"
        let dec ← synth e (compile e f) (← reduce e.ctx 128 cond)
        return mkApp5 (one `ite) (ty e t) q dec x y
      | .prim n, _ => primitive e n (es.head?.map (asTy ·.kind) |>.getD t) t xs
      | _, _ => throw "open or malformed term"

def term (e : Env) := compile e 1024

def subobjExpr (e : Env) (t : Ty) : Res (E × E) := do
  let (base, pred) ← subobjParts e.ctx t
  let u := ty e base
  return (u, mkLambda .anonymous .default u (← term e pred))

/-- Compile a structurally recursive `CheckedSpec` directly to `Nat.rec`/`List.rec`/etc.
    at `PolicyFloor.none` by generalizing non-recursive parameters into the motive. -/
def compileRecSpec (e : Env) (d : CheckedSpec) (recIdx : Nat) : Res E := do
  let ts := d.header.typeParams.map fun (x, _) => Ty.tvar x
  unless (← structuralParam e.ctx d.header.name ts d.params d.body) == recIdx do
    throw "invalid decreasing parameter"
  let some (recName, recTy) := d.params[recIdx]? | throw "invalid recParam"
  let otherParams := (d.params.zipIdx).filterMap fun (p, i) => if i == recIdx then none else some p
  let retE := ty e (asTy d.result)
  let otherRet := otherParams.foldr (fun (_, t) acc => arr (ty e t) acc) retE
  let motive := constFn (ty e recTy) otherRet
  let .mk (.matchExpr scrutTy _) _ (.mk (.var sv) _ [] :: arms) := d.body
    | throw "recursive definition body must be a top-level match on the decreasing parameter"
  unless sv == recName && scrutTy == recTy do throw "recursive match must scrutinize decreasing parameter"
  let ctors ← constructors e.ctx recTy
  let mut armEs := #[]
  for ((_, fieldTys), i) in ctors.zipIdx, arm in arms do
    let vs := fieldTys.zipIdx.map fun (ft, j) => (s!"#rec_{i}_{j}", ft)
    let opened := openMany (vs.map fun (x, ft) => Term.var x ft) arm
    let mut innerCtx := e.ctx
    for (x, ft) in vs do innerCtx := { innerCtx with vars := (x, ft) :: innerCtx.vars }
    let hasIh := (recTy == .nat && i == 1) || ((recTy matches .seq _) && i == 1)
    let ihVar := mkFVar ⟨.str `recIh (toString i)⟩
    let recField? := (vs.zip fieldTys).findSome? fun ((x, _), ft) => if ft == recTy then some x else none
    let eInner : Env :=
      if hasIh then
        match recField? with
        | some rf => { e with ctx := innerCtx, recTarget := some ⟨d.header.name, recIdx, rf, ihVar⟩ }
        | none => { e with ctx := innerCtx }
      else { e with ctx := innerCtx }
    let mut bodyE ← compile eInner 1024 opened
    bodyE := otherParams.foldr (fun (x, ft) acc => lam (localVar x) (ty e ft) acc) bodyE
    if hasIh then bodyE := lam ihVar otherRet bodyE
    bodyE := vs.foldr (fun (x, ft) acc => lam (localVar x) (ty e ft) acc) bodyE
    armEs := armEs.push bodyE
  let recCall ← applyRecursor e recTy motive armEs.toList (localVar recName)
  return mkAppN recCall (otherParams.map (fun (x, _) => localVar x)).toArray

def decision (e : Env) (p : Term) : Res E := do
  synth e (term e) (← reduce e.ctx 128 p)

end LambekLang.PSTT.ToKexp
