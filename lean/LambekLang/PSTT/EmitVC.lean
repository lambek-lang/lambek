import LambekKexp.MfInitBase
import LambekLang.Lexer
import LambekLang.PSTT.CheckRules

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
  unavailable : List (String × String) := []

private def signed (t : Ty) := [Ty.i8, .i16, .i32, .i64].contains t
private def arg (s : String) := " " ++ s
private def par (s : String) := "(" ++ s ++ ")"
private def tv (d : Target) (x : String) :=
  if d.hol then "'t" ++ x else if x.toList.head?.any Char.isUpper then "_" ++ x else "_ty_" ++ x
private def localName (d : Target) (x : String) := (if d.hol then "v_" else "_v_") ++ x
private def bound (d : Target) (i : Nat) := (if d.hol then "b" else "_b") ++ toString i
private def annot (d : Target) (x t : String) := par (x ++ (if d.hol then " :: " else " : ") ++ t)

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
    return if h then "Data_" ++ n else s!"PSTT.{d.pkg}.{n}"
  | .quot n ts =>
    if h then throw "Isabelle/HOL VC export for quotients is not supported yet"
    let mut s := s!"PSTT.{d.pkg}.{n}"
    for u in ts do s := s ++ arg (← ty d u)
    return if ts.isEmpty then s else par s
  | .worldPerm =>
    if h then throw "Isabelle/HOL cannot represent HProp over WorldPerm"
    return "LambekSpec.WorldPerm"
  | .poolMap | .data .. => throw "unsupported VC type (PoolMap or parameterized data)"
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
    | .matchExpr scrutTy cs, scrut :: arms =>
      let sv ← render d f depth scrut
      let mut casesStr := ""
      for ((cname, arity), i) in cs.zipIdx, arm in arms do
        let mut patVars := ""
        for j in [:arity] do patVars := patVars ++ " " ++ bound d (depth + j)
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
      | .ctor n, _ => return annot d (ctor d t n ++ String.join (xs.map arg)) (← ty d t)
      | .call n ts, _ =>
        let mut s := if d.hol then "spec_" ++ n else s!"PSTT.{d.pkg}.{n}"
        if !d.hol then
          for u in ts do s := s ++ arg (← ty d u)
        return par (s ++ String.join (xs.map arg))
      | .quotMk qName ts, [rep] =>
        if d.hol then throw "Isabelle/HOL VC export for quotients is not supported yet"
        let mut s := s!"PSTT.{d.pkg}.{qName}.mk"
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

private def binders (d : Target) (hdr : Ast.GhostHeader) : String := Id.run do
  let mut out := ""
  for (x, c) in hdr.typeParams do
    let n := tv d x
    out := out ++ s!" ({n} : Type 0)"
    if c == some "Inhabited" then out := out ++ s!" [Nonempty {n}]"
  return out

private def spec (d : Target) (s : CheckedSpec) : Res String := do
  let name := if d.hol then "spec_" ++ s.header.name else s!"PSTT.{d.pkg}.{s.header.name}"
  let mut args := if d.hol then "" else binders d s.header
  let mut sig := ""
  for (x, t) in s.params do
    let n := localName d x
    let a ← ty d t
    if d.hol then sig := sig ++ a ++ " => "
    args := args ++ arg (if d.hol then n else annot d n a)
  let t ← ty d (asTy s.result)
  let body ← render d 1024 0 s.body
  if d.hol then
    let kw := if s.recParam.isSome then "fun" else "definition"
    return s!"{kw} {name} :: \"{sig}{t}\" where\n  \"{name}{args} = {body}\"\n\n"
  let attr := if s.recParam.isSome then "" else "@[reducible] "
  return s!"{attr}def {name}{args} : {t} :=\n  {body}\n\n"

private def enumDef (d : Target) (e : EnumSig) : Res String := do
  discard <| ident e.name
  let mut cs := #[]
  for (n, ts) in e.ctors do
    let c := "C_" ++ (← ident n)
    let fs ← ts.mapM (ty d)
    if d.hol then cs := cs.push (c ++ String.join (fs.map fun a => s!" \"{a}\""))
    else if fs.isEmpty then cs := cs.push c
    else cs := cs.push (c ++ " : " ++ String.intercalate " → " (fs ++ [s!"PSTT.{d.pkg}.{e.name}"]))
  if d.hol then
    if cs.isEmpty then throw "Isabelle/HOL requires nonempty enums"
    return s!"datatype Data_{e.name} = {String.intercalate " | " cs.toList}\n\n"
  return s!"inductive PSTT.{d.pkg}.{e.name} where\n" ++ String.join (cs.toList.map (s!"  | {·}\n"))

private def declarations (m : CheckedModule) (hol : Bool) : Target × String := Id.run do
  let pkg := if m.pkg.isEmpty then "Lambek" else m.pkg
  let mut d : Target := { hol, bits := m.wordBits, pkg }
  let mut out := ""
  for e in m.enums do
    match enumDef d e with
    | .ok text => out := out ++ text
    | .error msg => d := { d with unavailable := (e.name, msg) :: d.unavailable }
  for a in m.aliases do
    let .ok t := ty d a.body | continue
    let n := "Alias_" ++ a.header.name
    if d.hol then
      let vs := a.header.typeParams.map fun p => tv d p.1
      let args := if vs.isEmpty then "" else par (String.intercalate ", " vs) ++ " "
      out := out ++ s!"type_synonym {args}{n} = \"{t}\"\n"
    else out := out ++ s!"abbrev {n}{binders d a.header} := {t}\n"
  return (d, out)

private def support (d : Target) (m : CheckedModule) (roots : List Term) : Res String := do
  let mut terms := roots
  let mut defs := []
  for s in m.specs.reverse do
    if terms.any (·.calls s.header.name) then
      terms := s.body :: terms
      defs := (← spec d s) :: defs
  return String.join defs

private def valid (s : String) := !s.isEmpty && (s.splitOn ".").all fun x =>
  x.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    x.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'')

private def file (m : CheckedModule) (hol : Bool) : Res (Option String) := do
  let prover : Ast.Prover := if hol then .isabelle else .lean
  let proofs := m.proofs.filter fun p => p.external.any (·.1 == prover)
  if proofs.isEmpty then return none
  let (d, decls) := declarations m hol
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
    let body ← render d 1024 0 p.statement
    if hol then
      goals := goals ++ s!"(* {sym} *)\nlemma \"{label}\": \"{body}\"\n  oops\n\n"
    else
      let name := p.header.name ++ "_stmt"
      let n := if ["spec_", "Data_", "Alias_"].any (name.startsWith ·) then "Goal.vc_" ++ name else name
      let bs := binders d p.header
      let q := if bs.isEmpty then "" else s!"∀{bs}, "
      goals := goals ++ s!"-- theorem {sym} : {ns}.{n}\ndef {n} : Prop :=\n  {q}{body}\n\n"
      fields := fields ++ s!"  prove_{p.header.name} : {n}\n"
  if hol then
    let text := decls ++ (← support d m (proofs.map (·.statement))) ++ goals
    let word := if text.contains " word)" then " \"HOL-Library.Word\"" else ""
    return some s!"theory {ns}\n  imports Main{word}\nbegin\n\n{text}end\n"
  let sup ← support d m (proofs.map (·.statement))
  let bodyText := decls ++ sup ++ goals
  let pcm := if bodyText.contains "LambekSpec.WorldPerm" then "import LambekSpec.PCM\n" else ""
  return some s!"import LambekKexp.MfInitBase\n{pcm}\n{sup}namespace {ns}\n\n{decls}{goals}structure LeanVCObligations : Prop where\n{fields}\nend {ns}\n"

end VC

def emitLeanVC (m : CheckedModule) : Except String String := do
  return (← VC.file m false).getD ""

def emitIsabelleVC (m : CheckedModule) : Except String String := do
  return (← VC.file m true).getD ""

def emitAllVCs (m : CheckedModule) : Except String (Option String × Option String) := do
  return (← VC.file m false, ← VC.file m true)

end LambekLang.PSTT
