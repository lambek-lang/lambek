import LambekLang.Lexer

namespace LambekLang
open Ast

namespace Ghost

private partial def typeExpr (minPrec := 0) : P GhostTy := do
  let mut t ← if (← peek) == "(" then between "(" ")" (typeExpr 0) else do
    let x ← name
    let ts ← if (← peek) == "[" then between "[" "]" (many1 (typeExpr 0)) else pure []
    pure (GhostTy.named x ts)
  if minPrec <= 2 && (← eat "*") then t := .prod t (← typeExpr 2)
  if minPrec <= 1 && (← eat "->") then t := .arrow t (← typeExpr 1)
  return t

partial def term (minPrec := 0) : P GhostExpr := do
  let mut e : GhostExpr ← match ← peek with
    | "(" => between "(" ")" (term 0)
    | "[" => do pure (.quot (← between "[" "]" (term 0)))
    | "!" | "-" => do pure (.unary (← pop) (← term 9))
    | "if" => do
      let c ← need "if" *> term 0
      let yes ← need "then" *> term 0
      pure (.ite c yes (← need "else" *> term 0))
    | "fn" => do
      let xs ← need "fn" *> args name
      pure (.lam xs (← need "=>" *> term 0))
    | "forall" | "exists" => do
      let all := (← pop) == "forall"
      pure (.quant all (← namedBinder) (← typeExpr) (← need "," *> term 0))
    | "result" => do need "result"; pure (.result)
    | "val" | "put" | "old" => do
      match ← pop, ← args (term 0) with
      | "val", [c] => pure (.val c none)
      | "val", [c,x] => pure (.val c (some x))
      | "put", [w] => pure (.put w)
      | "old", [x] => pure (.old x)
      | op, _ => throw s!"invalid arguments to {op}"
    | t => do
      if let some n := t.toNat? then discard pop; pure (.lit n)
      else pure (.var (← name))
  repeat
    match ← peek with
    | "." =>
      need "."
      let x ← name
      e := .field e (if ← eat "?" then x ++ "?" else x)
    | "(" => e := .app e (← args (term 0))
    | "[" => e := .index e (← between "[" "]" (term 0))
    | op =>
      let p := precedence op
      if p == 0 || p < minPrec then break
      discard pop
      e := .binary op e (← term (if p <= 2 then p else p+1))
  return e

def contract : P Contract := do
  let mut req := #[]
  let mut ens := #[]
  while ← eat "requires" do
    req := req.push (← label, ← term)
    discard (eat ";")
  while ← eat "ensures" do
    ens := ens.push (← term)
    discard (eat ";")
  return ⟨req.toList,ens.toList⟩

private def justification : P Justification := do
  need "by"
  match ← peek with
  | "auto" => need "auto"; return .auto
  | "decide" => need "decide"; return .decide
  | "refl" => need "refl"; return .refl
  | "unfold" => need "unfold"; return .unfold (← name)
  | "symm" => need "symm"; return .symm (← between "(" ")" (term 0))
  | "ext" =>
    need "ext"
    let pf ← if (← peek) == "(" then some <$> between "(" ")" (term 0) else pure none
    return .ext pf
  | "rw" =>
    need "rw"
    return .rw (← between "[" "]" (many1 do return (← eat "<-", ← term)))
  | _ =>
    let e ← term 9
    unless e matches .var _ | .app .. | .field .. do throw "expected hypothesis or lemma"
    return .exact e

private partial def pattern : P Pattern := do
  if (← peek) == "[" then return .quot (← between "[" "]" pattern)
  if let some n := (← peek).toNat? then discard pop; return .lit n
  let x ← name
  let ps ← if (← peek) == "(" then args pattern else pure []
  return .ctor x ps

private def calculation : P ProofStep := do
  need "{"
  let .binary op lhs rhs ← term | throw "expected initial calc relation"
  let relations := ["==","<=","<","->","<->"]
  unless relations.contains op do throw "invalid calc relation"
  let mut links := #[(op,rhs,← justification)]
  discard (eat ";")
  while relations.contains (← peek) do
    links := links.push (← pop, ← term, ← justification)
    discard (eat ";")
  need "}"
  return .calc lhs links.toList

mutual
private partial def steps : P (List ProofStep) := do
  let mut xs := #[]
  while !["case","}"].contains (← peek) do
    let step : ProofStep ← match ← pop with
      | "have" => do pure (.haveFact (← namedBinder) (← term) (← justification))
      | "assert" => do pure (.assert (← term))
      | "assume" => do pure (.assume (← namedBinder) (← term))
      | "obtain" => do pure (.obtain (← many1 name) (← need "from" *> term 0))
      | "split" => do pure (.split (← between "{" "}" steps) (← between "{" "}" steps))
      | "show" => do pure (.showGoal (← term) (← justification))
      | "if" => do
        let h ← label
        let c ← term
        let yes ← between "{" "}" steps
        need "else"
        pure (.casesIf h c yes (← between "{" "}" steps))
      | "match" => do pure (.cases (← many1 (term 0)) (← casesBlock))
      | "induction" => do
        let x ← name
        let ys ← if ← eat "generalizing" then many1 name else pure []
        pure (.induction x ys (← casesBlock))
      | "calc" => calculation
      | t => throw s!"expected proof step, got {t}"
    xs := xs.push step
    discard (eat ";")
  return xs.toList

private partial def casesBlock : P (List (List Pattern × List ProofStep)) := do
  need "{"
  let mut arms := #[]
  while ← eat "case" do
    arms := arms.push (← many1 pattern, ← need "=>" *> steps)
  need "}"
  return arms.toList
end

private def proofBody : P ProofBody := do
  unless ← eat "extern" do return .steps (← steps)
  let prover ← match ← pop with
    | "lean" => pure Prover.lean
    | "isabelle" => pure Prover.isabelle
    | _ => throw "expected lean or isabelle"
  let sym ← quotedSymbol
  discard (eat ";")
  return .external prover sym

def declaration : P SpecDecl := do
  let pub ← eat "pub"
  let kind ← if ← eat "proof" then pure "proof" else need "spec" *> pop
  let large := kind == "large"
  if large then need "prop"
  let h : GhostHeader := ⟨pub,← name,← typeParams⟩
  if kind == "type" then return .typeAlias h (← definitionBody (typeExpr 0))
  if kind == "quot" then
    let base ← need ":=" *> typeExpr 0
    let rel ← need "/" *> typeExpr 0
    let mut equiv := none
    if ← eat "{" then
      equiv := some (← need "proof" *> need "equiv" *> need ":=" *> term 0 <* need "}")
    return .quot h base rel equiv
  let groups ← args do
    let ns ← many1 name <* need ":"
    let t ← typeExpr
    return ns.map (·,t)
  let ps := groups.flatten
  match kind with
  | "proof" =>
    return .proof h ps (← need "{" *> contract) (← proofBody <* need "}")
  | "prop" | "large" =>
    if ← eat ":" then need "Prop"
    return .prop h ps large (← definitionBody (term 0))
  | "func" =>
    unless ← eat ":" do need "->"
    return .func h ps (← typeExpr) (← definitionBody (term 0))
  | _ => throw s!"unknown spec declaration {kind}"

private def annotations (c : Cmd) : P (List Annotation) := do
  if ← eat "unreachable" then
    unless c == .otherwise do throw "unreachable requires else"
    need "by"
    let x ← name
    return [.unreachable (if x == "auto" then .auto else .named x)]
  let mut xs := #[]
  while (← peek) != "" do
    unless c matches .loop _ do throw "expected loop for invariant or decreases"
    match ← pop with
    | "invariant" => xs := xs.push (.invariant (← term))
    | "decreases" => xs := xs.push (.decreases (← term))
    | _ => throw "expected invariant or decreases"
    discard (eat ";")
  return xs.toList

def rail (c : Cmd) (r : RailTokens) : Result Rail := do
  return ⟨r.cap, ← run (annotations c) r.spec⟩
end Ghost

private def ty : Tokens → Result Ty
  | ["U64"] => pure .u64 | ["U32"] => pure .u32 | ["Unit"] => pure .unit
  | [x] => do return .named (← ident x)
  | [s,"[","U32","]"] => do
    unless s.startsWith "Slice@" do throw "expected Slice@region"
    return .slice (← ident (s.drop 6).toString)
  | ["Idx","[",p,"]"] => do return .idx (← ident p)
  | ts => throw s!"invalid type {ts}"

private def binding : Tokens → Result Binding
  | [x] => do return (← ident x, none)
  | x :: ":" :: ts => do return (← ident x, some (← ty ts))
  | ts => throw s!"invalid binding {ts}"

private def params (ts : Tokens) : Result (List (String × Ty)) := do
  let mut out := #[]
  let mut pending := #[]
  if ts.isEmpty then return []
  for group in ts.splitOn "," do
    let (x,t) ← binding group
    pending := pending.push x
    if let some a := t then
      out := out ++ pending.map (·, a)
      pending := #[]
  unless pending.isEmpty do throw "missing parameter type"
  return out.toList

private def unescapeChars : List Char → Result (List Char)
  | [] => pure []
  | '\\' :: 'n' :: cs => ('\n' :: ·) <$> unescapeChars cs
  | '\\' :: 'r' :: cs => ('\r' :: ·) <$> unescapeChars cs
  | '\\' :: 't' :: cs => ('\t' :: ·) <$> unescapeChars cs
  | '\\' :: '0' :: cs => ('\x00' :: ·) <$> unescapeChars cs
  | '\\' :: '\\' :: cs => ('\\' :: ·) <$> unescapeChars cs
  | '\\' :: '"' :: cs => ('"' :: ·) <$> unescapeChars cs
  | '\\' :: c :: _ => throw s!"unsupported string escape \\{c}"
  | ['\\'] => throw "unterminated string escape"
  | c :: cs => (c :: ·) <$> unescapeChars cs

private def unescapeString (tok : String) : Result String := do
  unless tok.startsWith "\"" && tok.endsWith "\"" && tok.length >= 2 do
    throw s!"invalid string literal {tok}"
  let inner := ((tok.drop 1).dropEnd 1).toString
  return String.ofList (← unescapeChars inner.toList)

partial def expr (ts : Tokens) : Result Expr := do
  for ops in [["==","<","<="],[">>"],["+","-"],["*"]] do
    if let r :: [op] :: left@(_ :: _) := (splitAtTop ts ops).reverse then
      return .bin op (← expr left.reverse.flatten) (← expr r)
  match ts with
  | [x] =>
    if x.startsWith "\"" && x.endsWith "\"" && x.length >= 2 then
      return .str (← unescapeString x)
    if let some n := x.toNat? then
      if n >= 2^64 then throw "integer exceeds U64"
      return .lit n
    return .var (← ident x)
  | [p,"[",i,"]"] | ["slice_get","[","U32","]","(",p,",",i,")"] =>
    return .get (← ident p) (← ident i)
  | "(" :: rest => if rest.getLast? == some ")" then expr rest.dropLast else throw "expected )"
  | f :: "(" :: rest =>
    unless rest.getLast? == some ")" do throw "expected )"
    return .call (← ident f) (← (comma rest.dropLast).mapM expr)
  | _ => throw s!"expected expression, got {ts}"

private def loopArgs (ts : Tokens) : Result (List (Binding × Expr)) := do
  if let [lhs,rhs] := ts.splitOn ":=" then
    let bs ← (comma lhs).mapM binding
    let es ← (comma rhs).mapM expr
    unless bs.length == es.length && !bs.isEmpty do throw "loop arity"
    return bs.zip es
  (comma ts).mapM fun group => do
    let [lhs,rhs] := group.splitOn "=" | throw "expected loop initializer"
    return (← binding lhs, ← expr rhs)

private def command (ts : Tokens) : Result Cmd := do
  if ts.getLast? == some "{" then
    match ts.dropLast with
    | ["else"] => return .otherwise
    | "for" :: rest => return .loop (← loopArgs rest)
    | "match" :: rest => return .inspect (← expr rest)
    | "if" :: "Some" :: "(" :: rest =>
      let [pat,rhs] := rest.splitOn ":=" | throw "expected Some(i) := lt_idx(cur, p)"
      unless pat.getLast? == some ")" do throw "expected )"
      let .call "lt_idx" [cur,.var p] ← expr rhs | throw "expected lt_idx(cur, p)"
      return .narrow (← binding pat.dropLast) cur p
    | "if" :: rest => return .test (← expr rest)
    | _ => throw s!"invalid block {ts}"
  match ts with
  | ["case","None","=>"] => return .arm none
  | ["case","Some","(",p,")","=>"] => return .arm (some (← ident p))
  | ["return"] => return .ret none
  | "return" :: rest => return .ret (some (← expr rest))
  | p :: "[" :: i :: "]" :: "=" :: rest => return .store (← ident p) (← ident i) (← expr rest)
  | _ =>
    if let [lhs,rhs] := ts.splitOn ":=" then return .bind (← binding lhs) (← expr rhs)
    let e ← expr ts
    if let .call "continue" args := e then return .next args
    return .eval e

partial def block (ls : List Line) (arm := false) : Result (List Stmt × List Line) := do
  let mut rest := ls
  let mut xs := #[]
  repeat
    let l :: tail := rest | throw "missing }"
    if arm && ["case","}"].contains (l.code.headD "") then return (xs.toList,rest)
    rest := tail
    if l.ghost then
      let spec ← Ghost.run (Ghost.need "spec" *> Ghost.between "{" "}" Ghost.contract) l.code
      xs := xs.push (.node (.ghost spec) {} [])
      continue
    if l.code == ["}"] then
      if l.rail != {} then throw "unexpected rail after }"
      return (xs.toList,tail)
    let c ← command l.code
    let isArm := l.code.head? == some "case"
    let (body,next) ← if isArm || l.code.getLast? == some "{" then block tail isArm else pure ([],tail)
    xs := xs.push (.node c (← Ghost.rail c l.rail) body)
    rest := next
  throw "unfinished block"

def parse (src : String) (explicit := false) : Result Ast.Module := do
  let l :: ls ← rows (← lex src) | throw "missing package"
  let ["package",pkg] := l.code | throw "expected package"
  discard <| (pkg.splitOn ".").mapM ident
  if l.rail != {} then throw "unexpected package rail"
  let mut fs := #[]
  let mut specs := #[]
  let mut rest := ls
  while !rest.isEmpty do
    let l :: tail := rest | throw "expected declaration"
    rest := tail
    if l.ghost then specs := specs.push (← Ghost.run Ghost.declaration l.code); continue
    let pub := l.code.head? == some "pub"
    let "func" :: name :: ts := l.code.drop (if pub then 1 else 0) | throw s!"expected function {l.code}"
    let (region,ts) ← match ts with
      | "[" :: r :: "]" :: rs => do
        unless r.startsWith "'" do throw "expected region binder"
        pure (some (← ident (r.drop 1).toString),rs)
      | _ => pure (none,ts)
    let "(" :: ts := ts | throw "expected ("
    let [args,res] := ts.splitOn ")" | throw "expected )"
    let results ← match res with
      | ["{"] => pure []
      | "->" :: ts => do
        unless ts.getLast? == some "{" do throw "expected { after result type"
        ts.dropLast.splitOn "," |>.mapM ty
      | _ => throw "expected -> or { after )"
    unless l.rail.spec.isEmpty do throw "expected spec block inside function"
    if explicit && !args.isEmpty && (comma args).any (!·.contains ":") then throw "grouped parameters in .lbkc"
    let (body,next) ← block tail
    fs := fs.push ⟨pub, ← ident name, region, ← params args, results, { cap := l.rail.cap }, body⟩
    rest := next
  return ⟨pkg,specs.toList,fs.toList⟩

private def runtimeTokens (s : String) : Result Tokens := do
  return (← lex s).flatMap fun l => if l.ghost then [] else l.code

def checkErasure (src : String) : Result Unit := do
  let m ← parse src
  unless (← parse (eraseSpec src)) == stripSpec m do throw "spec erasure changed AST"
  let bare := eraseCap src
  unless (← parse bare) == stripCapAndSpec m do throw "cap erasure changed AST"
  unless (← runtimeTokens bare) == (← runtimeTokens src) do throw "runtime token mismatch"
end LambekLang
