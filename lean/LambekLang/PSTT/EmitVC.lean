import LambekKexp.MfInitBase
import LambekLang.Lexer
import LambekLang.PSTT.LeanTerm

/-! External theorem interfaces. The checked statement already closes value
parameters and hypotheses. Only the rank-one type telescope remains outside.
Lean declarations use the same `PSTT.<pkg>.*` namespace as `ToKexp` so externally
proved `.kexp` artifacts link directly via `--import-kexp`. -/
namespace LambekLang.PSTT
namespace VC

private structure Target where
  hol : Bool
  bits : Nat
  pkg : String
  env : ToKexp.Env := { ctx := {} }
  unavailable : List (String × String) := []

private def signed (t : Ty) := [Ty.i8, .i16, .i32, .i64].contains t
private def arg (s : String) := " " ++ s
private def par (s : String) := "(" ++ s ++ ")"
private def tv (d : Target) (x : String) :=
  if d.hol then "'t" ++ x else if x.toList.head?.any Char.isUpper then "_" ++ x else "_ty_" ++ x
private def localName (d : Target) (x : String) := (if d.hol then "v_" else "_v_") ++ x
private def bound (d : Target) (i : Nat) := (if d.hol then "b" else "_b") ++ toString i
private def annot (d : Target) (x t : String) := par (x ++ (if d.hol then " :: " else " : ") ++ t)

private def carrierArgs (d : Target) (n : String) :=
  String.join ((ToKexp.extraArgs d.env n).map fun x => arg (freeName x.fvarId!))

private def carrierBinders (xs : List Lean.Expr) :=
  String.join (xs.map fun x => s!" ({freeName x.fvarId!} : Type)")

private def ty (d : Target) (t : Ty) : Res String := do
  let h := d.hol
  match t with
  | .tvar x => return tv d x
  | .nat => return if h then "nat" else "Nat"
  | .int => return if h then "int" else "Int"
  | .bool => return if h then "bool" else "Bool"
  | .unit => return if h then "unit" else "Unit"
  | .prop => return if h then "bool" else "Prop"
  | .seq a | .opt a =>
    let b ← ty d a
    let seq := t matches .seq _
    if h then return par (b ++ (if seq then " list" else " option"))
    return par ((if seq then "List " else "Option ") ++ b)
  | .prod a b => return par ((← ty d a) ++ (if h then " * " else " × ") ++ (← ty d b))
  | .arrow a b => return par ((← ty d a) ++ (if h then " => " else " → ") ++ (← ty d b))
  | .data n [] =>
    if let some msg := d.unavailable.lookup n then throw msg
    if h then return "Data_" ++ n
    let args := carrierArgs d n
    let name := s!"PSTT.{d.pkg}.{n}"
    return if args.isEmpty then name else par (name ++ args)
  | .subobj n ts _ =>
    if !h then return ← leanTerm 0 (ToKexp.ty d.env t)
    let args ← ts.mapM (ty d)
    let ps := if args.isEmpty then "" else par (String.intercalate ", " args) ++ " "
    return par (ps ++ "Data_" ++ n)
  | .quot n ts =>
    if h then throw "Isabelle/HOL VC export for quotients is not supported yet"
    let mut s := s!"PSTT.{d.pkg}.{n}" ++ carrierArgs d n
    for u in ts do s := s ++ arg (← ty d u)
    return if ts.isEmpty && (carrierArgs d n).isEmpty then s else par s
  | .worldPerm =>
    if h then throw "Isabelle/HOL cannot represent HProp over WorldPerm"
    return "WorldPerm"
  | .poolMap =>
    if h then throw "Isabelle/HOL cannot represent PoolMap"
    return "PoolMap"
  | .data .. => throw "unsupported parameterized data"
  | _ =>
    let w := toString (Check.width d.bits t)
    return if h then par (w ++ " word") else (if signed t then "Int" else "UInt") ++ w

private def asTy : Kind → Ty | .large => .prop | .val t => t

private def castNum (d : Target) (a b : Ty) (x : String) : Res String := do
  if a == b then return x
  let z := signed a || a == .int
  let fromTy ← ty d a
  let v := if a == .nat || a == .int then x else
    if d.hol then par ((if z then "sint " else "unat ") ++ x)
    else par (fromTy ++ (if z then ".toInt " else ".toNat ") ++ x)
  if b == .nat then return if z then par ((if d.hol then "nat " else "Int.toNat ") ++ v) else v
  if b == .int then return if z then v else par ((if d.hol then "int " else "Int.ofNat ") ++ v)
  let t ← ty d b
  if d.hol then return annot d ((if z then "word_of_int " else "word_of_nat ") ++ v) t
  return par (t ++ (if z then ".ofInt " else ".ofNat ") ++ v)

private def binary (d : Target) (a : Ty) (op x y : String) : Res String := do
  let h := d.hol
  let w := Check.width d.bits a
  let shift := op == "<<" || op == ">>"
  if !h && w != 0 && !signed a then
    if let some f := [("/", "div"), ("%", "mod"), ("<<", "shl"), (">>", "shr")].lookup op then
      return s!"(LambekKexp.MfInitBase.{← ty d a}.{f} {x} {y})"
  if h && signed a && ["<", "<=", ">", ">="].contains op then
    return s!"(sint {x} {op} sint {y})"
  if h && (op == "/" || op == "%") then
    if a == .int then
      return if op == "/" then s!"(sgn {y} * ({x} div abs {y}))" else s!"({x} mod abs {y})"
    if signed a then
      let r := if op == "/" then "sgn i * sgn j * (abs i div abs j)"
               else "sgn i * (abs i mod abs j)"
      return annot d s!"(let i = sint {x}; j = sint {y} in word_of_int ({r}))" (← ty d a)
  if shift then
    let n ← if w == 0 then castNum d a .nat y else pure y
    if h then
      let k := if w == 0 then n else s!"(unat {y} mod {w})"
      if signed a && op == ">>" then return s!"(signed_drop_bit {k} {x})"
      return par ((if op == "<<" then "push_bit " else "drop_bit ") ++ k ++ arg x)
    return par (x ++ (if op == "<<" then " <<< " else " >>> ") ++ n)
  let table := if h then [("&&", "&"), ("||", "|"), ("->", "-->"), ("<->", "="), ("/", "div"), ("%", "mod")]
    else if a == .bool then [] else [("&&", "∧"), ("||", "∨"), ("->", "→"), ("<->", "↔")]
  unless ["==", "<", "<=", ">", ">=", "&&", "||", "->", "<->", "+", "-", "*", "/", "%"].contains op do
    throw s!"unsupported VC operator {op}"
  let sym := if op == "==" then "=" else (table.lookup op).getD op
  return s!"({x} {sym} {y})"

private def primText (d : Target) (op : String) (a t : Ty) (xs : List String) : Res String := do
  let h := d.hol
  match op, xs with
  | "true", [] => return "True"
  | "false", [] => return "False"
  | "Perm", [x, y] => return if h then s!"(mset {x} = mset {y})" else s!"(List.Perm {x} {y})"
  | "if", [p, x, y] => return s!"(if {p} then {x} else {y})"
  | "!", [x] => return if h then s!"(~ {x})" else s!"(!{x})"
  | "-", [x] => return annot d s!"(0 - {x})" (← ty d t)
  | "fst", [x] | "snd", [x] => return par ((if h then "" else "Prod.") ++ op ++ arg x)
  | "pair", [x, y] => return s!"({x}, {y})"
  | "app", [x, y] => return s!"({x} {y})"
  | "len", [x] => return if h then s!"(length {x})" else s!"(List.length {x})"
  | "append", [x, y] => return if h then s!"({x} @ {y})" else s!"(List.append {x} {y})"
  | "take", [x, i] | "drop", [x, i] => return par ((if h then "" else "List.") ++ op ++ arg i ++ arg x)
  | "slice", [x, i, j] =>
    return if h then s!"(take ({j} - {i}) (drop {i} {x}))" else s!"(List.take ({j} - {i}) (List.drop {i} {x}))"
  | "set", [x, i, v] => return if h then s!"(list_update {x} {i} {v})" else s!"(List.set {x} {i} {v})"
  | "get?", [x, i] | "index", [x, i] =>
    let opt := op == "get?"
    let z := if t == .bool then (if h then "False" else "false") else "0"
    if h then
      let v := if opt then "Some (xs ! i)" else "xs ! i"
      return s!"(let xs = {x}; i = {i} in if i < length xs then {v} else {if opt then "None" else z})"
    let f := "LambekKexp.MfInitBase.Seq."
    return if opt then s!"({f}getElem? {x} {i})" else s!"({f}getD {x} {i} {z})"
  | _, [x] => if Ty.base op == some t then castNum d a t x else throw "unsupported VC conversion"
  | _, [x, y] => binary d a op x y
  | _, _ => throw s!"unsupported VC primitive {op}"

private def ctor (d : Target) (t : Ty) (n : String) : String :=
  match t with
  | .data name _ => if d.hol then "C_" ++ n else s!"PSTT.{d.pkg}.{name}.C_{n}"
  | .seq _ => if d.hol then (if n == "nil" then "Nil" else "Cons") else "List." ++ n
  | .opt _ => if d.hol then n else "Option." ++ n.toLower
  | .nat => if d.hol then (if n == "zero" then "0" else "Suc") else "Nat." ++ n
  | _ => if d.hol then n.capitalize else n

private def render (d : Target) (fuel depth : Nat) (e : Term) : Res String := do
  match fuel with
  | 0 => throw "VC term nesting limit"
  | f + 1 =>
    let .mk op k es := e
    let t := asTy k
    match op, es with
    | .subobjMk _, a :: _ =>
      if !d.hol then return ← leanTerm depth (← ToKexp.term d.env e)
      let .subobj n .. := t | throw "expected a subobject"
      return par ("Abs_Data_" ++ n ++ arg (← render d f depth a))
    | .subobjVal, [a] =>
      if !d.hol then return ← leanTerm depth (← ToKexp.term d.env e)
      let .subobj n .. ← a.ty | throw "expected a subobject"
      return par ("Rep_Data_" ++ n ++ arg (← render d f depth a))
    | .quotLift .., _ =>
      if d.hol then throw "Isabelle/HOL VC export for Quotient.lift is unsupported"
      leanTerm depth (← ToKexp.term d.env e)
    | .matchExpr scrutTy cs, scrut :: arms =>
      let sv ← render d f depth scrut
      let mut casesStr := ""
      for ((cname, arity), i) in cs.zipIdx, arm in arms do
        let mut patVars := ""
        for j in [:arity] do patVars := patVars ++ " " ++ bound d (depth + arity - j - 1)
        let bv ← render d f (depth + arity) arm
        let cStr := ctor d scrutTy cname
        if d.hol then
          let sep := if i == 0 then "" else " | "
          casesStr := casesStr ++ s!"{sep}{cStr}{patVars} => {bv}"
        else
          casesStr := casesStr ++ s!" | {cStr}{patVars} => {bv}"
      return if d.hol then s!"(case {sv} of {casesStr})" else s!"(match {sv} with{casesStr})"
    | _, _ =>
      let xs ← es.mapM (render d f (depth + op.depth))
      match op, xs with
      | .var n, _ => return localName d n
      | .bound i, _ => return bound d (depth - i - 1)
      | .lit n, _ => return annot d (toString n) (← ty d t)
      | .prim n, _ =>
        let a := match es with | [] => t | e :: _ => asTy e.kind
        primText d n a t xs
      | .ctor n, _ =>
        let mut name := ctor d t n
        if let .data k _ := t then
          if !d.hol then name := "@" ++ name ++ carrierArgs d k
        return annot d (name ++ String.join (xs.map arg)) (← ty d t)
      | .call n ts, _ =>
        let mut s := if d.hol then "spec_" ++ n else s!"PSTT.{d.pkg}.{n}"
        if !d.hol then
          s := s ++ carrierArgs d n
          let some spec := d.env.ctx.globals.specs.find? (·.header.name == n) | throw "unknown VC spec"
          for u in ToKexp.arguments d.env spec.header ts do s := s ++ arg (← leanTerm 0 u)
        return par (s ++ String.join (xs.map arg))
      | .quotMk qName ts, [rep] =>
        if d.hol then throw "Isabelle/HOL VC export for quotients is not supported yet"
        let mut s := s!"PSTT.{d.pkg}.{qName}.mk" ++ carrierArgs d qName
        for u in ts do s := s ++ arg (← ty d u)
        return par (s ++ arg rep)
      | .lam a, [body] | .quant _ a, [body] =>
        let (q, sep) := match op with
          | .quant all _ => if d.hol then (if all then "ALL " else "EX ", ". ")
                            else (if all then "∀ " else "∃ ", ", ")
          | _ => if d.hol then ("% ", ". ") else ("fun ", " => ")
        let x := bound d depth
        let b ← ty d a
        let name := if d.hol then x ++ "::" ++ b else annot d x b
        return par (q ++ name ++ sep ++ body)
      | _, _ => throw "invalid VC binder or program snapshot"

private def binders (d : Target) (hdr : Ast.GhostHeader) (instances := false) : String := Id.run do
  let mut out := ""
  for (x, c) in hdr.typeParams do
    let n := tv d x
    out := out ++ s!" ({n} : Type 0)"
    if c == some "Inhabited" then
      out := out ++ (if instances then s!" [_inst_{x} : Nonempty {n}]" else s!" (_inst_{x} : Nonempty {n})")
  return out

private def spec (d : Target) (s : CheckedSpec) : Res String := do
  let name := "spec_" ++ s.header.name
  let mut args := ""
  let mut sig := ""
  for (x, t) in s.params do
    let n := localName d x
    let a ← ty d t
    sig := sig ++ a ++ " => "
    args := args ++ arg n
  let t ← ty d (asTy s.result)
  let body ← render d 1024 0 s.body
  let kw := if s.recParam.isSome then "fun" else "definition"
  return s!"{kw} {name} :: \"{sig}{t}\" where\n  \"{name}{args} = {body}\"\n\n"

private def enumDef (d : Target) (e : EnumSig) : Res String := do
  discard <| ident e.name
  let mut cs := #[]
  for (n, ts) in e.ctors do
    let c := "C_" ++ (← ident n)
    let fs ← ts.mapM (ty d)
    if d.hol then cs := cs.push (c ++ String.join (fs.map fun a => s!" \"{a}\""))
    else if fs.isEmpty then cs := cs.push c
    else cs := cs.push (c ++ " : " ++ String.intercalate " → " (fs ++ [s!"PSTT.{d.pkg}.{e.name}" ++ carrierArgs d e.name]))
  if d.hol then
    if cs.isEmpty then throw "Isabelle/HOL requires nonempty enums"
    return s!"datatype Data_{e.name} = {String.intercalate " | " cs.toList}\n\n"
  let bs := carrierBinders (ToKexp.extraArgs d.env e.name)
  return s!"inductive PSTT.{d.pkg}.{e.name}{bs} : Type where\n" ++ String.join (cs.toList.map (s!"  | {·}\n"))

private def typedef (d : Target) (s : SubobjDecl) : Res String := do
  let some w := s.witness | throw s!"Isabelle/HOL typedef {s.header.name} requires a witness"
  let m := d.env.ctx.globals
  Check.subobject (← ToKexp.root m s.header) s
  let some thm := m.proofs.find? (·.header.name == w) | throw s!"unknown witness theorem {w}"
  let vs := s.header.typeParams.map fun p => tv d p.1
  let args := if vs.isEmpty then "" else par (String.intercalate ", " vs) ++ " "
  let base ← ty d s.base
  let pred ← render d 1024 0 (Term.openAt (.var "x" s.base) 0 s.pred)
  let defs := m.specs.filterMap fun v =>
    if s.pred.calls v.header.name && v.recParam.isNone then some ("spec_" ++ v.header.name ++ "_def") else none
  let simp := if defs.isEmpty then "" else " simp: " ++ String.intercalate " " defs
  let mut proof := s!"by (auto{simp})"
  if let .node _ (.exIntro a) _ := thm.term then
    let sub := (thm.header.typeParams.map Prod.fst).zip (s.header.typeParams.map fun (x,_) => Ty.tvar x)
    let v ← render d 1024 0 (a.inst sub [])
    proof := s!"by (rule exI[where x=\"{v}\"], auto{simp})"
  return s!"typedef {args}Data_{s.header.name} = \"\{v_x :: {base}. {pred}}\"\n  {proof}\n\n"

private structure SourceDecl where
  name : Lean.Name
  text : String
  deps : Array Lean.Name := #[]
  always : Bool := false

/-- Process declarations in source order. The reverse dependency walk keeps
    the interface independent of unused proofs and other provers' goals. -/
private def declarations (m : CheckedModule) (hol : Bool) (proofs : List CheckedProof) :
    Res (Target × String) := do
  let pkg := if m.pkg.isEmpty then "Lambek" else m.pkg
  let mut d : Target := { hol, bits := m.wordBits, pkg, env := { ctx := { globals := m } } }
  let mut decls : List SourceDecl := []
  let mut terms := proofs.map (·.statement)
  if hol then
    terms := m.subobjs.map (·.pred) ++ terms
    for s in m.specs.reverse do
      if terms.any (·.calls s.header.name) then terms := s.body :: terms
  for item in m.order do
    let e := d.env
    let extend := fun n xs => {d with env := {e with extra := (n,xs) :: e.extra}}
    match item with
    | .enum n =>
      let some v := m.enums.find? (·.name == n) | throw s!"missing inductive {n}"
      let xs := ToKexp.usedCarriers (v.ctors.flatMap fun p => p.2.map (ToKexp.ty e))
      if !hol then d := extend n xs
      match enumDef d v with
      | .ok text => decls := ⟨ToKexp.declName e n, text ++ "\n", #[], true⟩ :: decls
      | .error msg =>
        if !hol then throw msg
        d := { d with unavailable := (n,msg) :: d.unavailable }
    | .alias n =>
      let some a := m.aliases.find? (·.header.name == n) | throw s!"missing alias {n}"
      let .ok t := ty d a.body | continue
      let mut text := ""
      if hol then
        let vs := a.header.typeParams.map fun p => tv d p.1
        let args := if vs.isEmpty then "" else par (String.intercalate ", " vs) ++ " "
        text := s!"type_synonym {args}Alias_{n} = \"{t}\"\n"
      else
        let bs := carrierBinders (ToKexp.usedCarriers [ToKexp.ty e a.body])
        text := s!"abbrev Alias_{n}{bs}{binders d a.header} := {t}\n"
      decls := ⟨ToKexp.declName e n,text,#[],true⟩ :: decls
    | .subobj n =>
      let some s := m.subobjs.find? (·.header.name == n) | throw s!"missing subobject {n}"
      let name := ToKexp.declName e n
      if hol then
        decls := ⟨name, ← typedef d s, #[], true⟩ :: decls
        continue
      let defs ← ToKexp.subobjDefs e s
      d := extend n defs.xs
      let bs := carrierBinders defs.xs ++ binders d s.header
      let mut text := s!"def {name}{bs} : Type := {← leanTerm 0 defs.body}\n" ++
        s!"def {name}.mk{bs} : {← leanTerm 0 defs.mkType} := {← leanTerm 0 defs.mkBody}\n"
      let mut deps := defs.body.getUsedConstants
      if let some (t,v) := defs.nonempty then
        text := text ++ s!"theorem {name}.nonempty{bs} : {← leanTerm 0 t} := {← leanTerm 0 v}\n"
        deps := deps ++ v.getUsedConstants
      decls := ⟨name,text ++ "\n",deps,true⟩ :: decls
    | .quot n =>
      if hol then continue
      let some q := m.quots.find? (·.header.name == n) | throw s!"missing quotient {n}"
      let sub := q.header.typeParams.map fun (x, _) => (x, Ty.tvar x)
      let rel ← ToKexp.quotRelExpr e q sub
      let u := ToKexp.ty e q.base
      let xs := ToKexp.usedCarriers [u,rel]
      d := extend n xs
      let bs := carrierBinders xs ++ binders d q.header
      let name := ToKexp.declName e n
      let args := carrierArgs d n ++ String.join ((ToKexp.parameters q.header).map fun (x,_) =>
        arg (freeName x.fvarId!))
      let params := s!"{← leanTerm 0 u} {← leanTerm 0 rel}"
      let text := s!"def {name}{bs} : Type := @Quot {params}\n" ++
        s!"def {name}.mk{bs} : {← ty d q.base} → {name}{args} := @Quot.mk {params}\n\n"
      decls := ⟨name,text,rel.getUsedConstants,true⟩ :: decls
    | .spec n =>
      let some s := m.specs.find? (·.header.name == n) | throw s!"missing spec {n}"
      let name := ToKexp.declName e n
      if hol then
        if terms.any (·.calls n) then decls := ⟨name,← spec d s,#[],true⟩ :: decls
        continue
      let body ← ToKexp.specExpr e s
      let xs := ToKexp.usedCarriers (body :: ToKexp.ty e (asTy s.result) ::
        s.params.map fun p => ToKexp.ty e p.2)
      d := extend n xs
      let mut args := carrierBinders xs ++ binders d s.header
      for (x,t) in s.params do args := args ++ arg (annot d (localName d x) (← ty d t))
      let text := s!"def {name}{args} : {← ty d (asTy s.result)} :=\n  {← leanTerm 0 body}\n\n"
      decls := ⟨name,text,body.getUsedConstants,false⟩ :: decls
    | .proof n =>
      if hol then continue
      let some p := m.proofs.find? (·.header.name == n) | throw s!"missing proof {n}"
      let inner := {e with ctx := ← ToKexp.root m p.header}
      let statement ← ToKexp.term inner p.statement
      if p.pending || p.external.isSome then
        d := extend n (ToKexp.usedCarriers [statement])
        continue
      let body ← ToKexp.proof 512 inner p.term
      let xs := ToKexp.usedCarriers [statement,body]
      d := extend n xs
      let name := ToKexp.declName e n
      let args := carrierBinders xs ++ binders d p.header
      let text := s!"theorem {name}{args} : {← leanTerm 0 statement} :=\n  {← leanTerm 0 body}\n\n"
      decls := ⟨name,text,statement.getUsedConstants ++ body.getUsedConstants,false⟩ :: decls
  let mut used := #[]
  if !hol then
    for p in proofs do
      let e := {d.env with ctx := ← ToKexp.root m p.header}
      used := used ++ (← ToKexp.term e p.statement).getUsedConstants
  let mut out := ""
  for decl in decls do
    if decl.always || used.contains decl.name then
      out := decl.text ++ out
      used := used ++ decl.deps
  return (d, out)

private def valid (s : String) := !s.isEmpty && (s.splitOn ".").all fun x =>
  x.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    x.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'')

private def file (m : CheckedModule) (hol : Bool) : Res (Option String) := do
  let prover : Ast.Prover := if hol then .isabelle else .lean
  let proofs := m.proofs.filter fun p => p.external.any (·.1 == prover)
  if proofs.isEmpty then return none
  let (d, decls) ← declarations m hol proofs
  let mut fields := ""
  let mut goals := ""
  let mut names := []
  let pkg := if m.pkg.isEmpty then "Lambek" else m.pkg.replace "." "_"
  let ns := (if pkg.startsWith "_" then "Pkg" else "") ++ pkg ++ "_VC"
  for p in proofs do
    let some (_, sym) := p.external | continue
    unless valid sym do throw s!"invalid external symbol for {p.header.name}"
    let label := if hol then sym.replace "." "_" else sym
    if names.contains label then throw s!"duplicate external symbol {label}"
    names := label :: names
    if hol then
      for (x, c) in p.header.typeParams do
        unless c == some "Inhabited" && p.inhabited.contains x do
          throw s!"Isabelle requires Inhabited (Nonempty) for {x} in {sym}"
    let env := {d.env with ctx := ← ToKexp.root m p.header}
    let body ← render {d with env} 1024 0 p.statement
    if hol then
      goals := goals ++ s!"(* {sym} *)\nlemma \"{label}\": \"{body}\"\n  oops\n\n"
    else
      let name := p.header.name ++ "_stmt"
      let n := if ["spec_", "Data_", "Alias_"].any (name.startsWith ·) then "Goal.vc_" ++ name else name
      let bs := carrierBinders (ToKexp.extraArgs d.env p.header.name) ++ binders d p.header true
      let q := if bs.isEmpty then "" else s!"∀{bs}, "
      goals := goals ++ s!"-- theorem {sym} : {ns}.{n}\ndef {n} : Prop :=\n  {q}{body}\n\n"
      fields := fields ++ s!"  prove_{p.header.name} : {n}\n"
  if hol then
    let text := decls ++ goals
    let word := if text.contains " word)" then " \"HOL-Library.Word\"" else ""
    return some s!"theory {ns}\n  imports Main{word}\nbegin\n\n{text}end\n"
  let support := if !m.quots.isEmpty then "import LambekLang.PSTT.QuotSupport\n"
    else if decls.contains "LambekLang.PSTT.Support." || goals.contains "LambekLang.PSTT.Support." then
      "import LambekLang.PSTT.ToKexpSupport\n"
    else ""
  return some s!"import LambekKexp.MfInitBase\n{support}\nnoncomputable section\n\n{decls}namespace {ns}\n\n{goals}structure LeanVCObligations : Prop where\n{fields}\nend {ns}\n"

end VC

def emitLeanVC (m : CheckedModule) : Except String String := do
  return (← VC.file m false).getD ""

def emitIsabelleVC (m : CheckedModule) : Except String String := do
  return (← VC.file m true).getD ""

def emitAllVCs (m : CheckedModule) : Except String (Option String × Option String) := do
  return (← VC.file m false, ← VC.file m true)

end LambekLang.PSTT
