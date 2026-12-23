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

private partial def pattern : P Pattern := do
  if (← peek) == "[" then return .quot (← between "[" "]" pattern)
  if let some n := (← peek).toNat? then discard pop; return .lit n
  let x ← name
  let ps ← if (← peek) == "(" then args pattern else pure []
  return .ctor x ps

private def isParenBinder : P Bool := do
  skipNL
  match ← get with
  | "(" :: x :: ":" :: _ => return (ident x).isOk
  | _ => return false

/-- Parse quantifier binders: either one or more `(x: T)` groups (allowing one-liners),
    or a single unparenthesized `x: T` terminated by a newline. -/
private def quantBinders : P (List (String × GhostTy)) := do
  if ← isParenBinder then
    let mut bs := #[]
    while ← isParenBinder do
      need "("
      let x ← namedBinder
      let t ← typeExpr 0
      need ")"
      bs := bs.push (x, t)
    return bs.toList
  let x ← namedBinder
  let t ← typeExpr 0
  unless ← eatNL do throw "expected newline or (name: Type) after quantifier binder"
  return [(x, t)]

mutual
partial def term (minPrec := 0) : P GhostExpr := do
  let mut e : GhostExpr ← match ← peek with
    | "(" => between "(" ")" (term 0)
    | "[" => do pure (.quot (← between "[" "]" (term 0)))
    | "!" | "-" => do pure (.unary (← pop) (← term 9))
    | "if" => do
      let c ← need "if" *> term 0
      let yes ← need "then" *> term 0
      pure (.ite c yes (← need "else" *> term 0))
    | "match" => do
      need "match"
      let scrut ← term 0
      let arms ← between "{" "}" do
        let mut xs := #[]
        while ← eat "case" do
          let p ← pattern
          need "=>"
          let b ← term 0
          xs := xs.push (p, b)
        if xs.isEmpty then throw "expected at least one match case"
        return xs.toList
      pure (.cases scrut arms)
    | "fn" => do
      let xs ← need "fn" *> args name
      pure (.lam xs (← need "=>" *> term 0))
    | "forall" | "exists" => do
      let all := (← pop) == "forall"
      let bs ← quantBinders
      let body ← term 0
      pure (bs.foldr (fun (x, t) acc => .quant all x t acc) body)
    | "result" => do need "result"; pure (.result)
    | "value" | "put" | "old" => do
      match ← pop, ← args (term 0) with
      | "value", [c] => pure (.val c none)
      | "value", [c, x] => pure (.val c (some x))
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
end

def contract : P Contract := do
  let mut req := #[]
  let mut ens := #[]
  while ← eat "requires" do
    req := req.push (← label, ← term)
    discard (eat ";")
  while ← eat "ensures" do
    ens := ens.push (← term)
    discard (eat ";")
  return ⟨req.toList, ens.toList⟩

private def justification : P Justification := do
  need "by"
  match ← peek with
  | "auto" => need "auto"; return .auto
  | "decide" => need "decide"; return .decide
  | "reflexivity" => need "reflexivity"; return .refl
  | "unfold" => need "unfold"; return .unfold (← name)
  | "symmetry" => need "symmetry"; return .symm (← between "(" ")" (term 0))
  | "extensionality" =>
    need "extensionality"
    let pf ← if (← peek) == "(" then some <$> between "(" ")" (term 0) else pure none
    return .ext pf
  | "rewrite" =>
    need "rewrite"
    return .rw (← between "[" "]" (many1 do return (← eat "<-", ← term)))
  | _ =>
    let e ← term 9
    unless e matches .var _ | .app .. | .field .. do throw "expected hypothesis or lemma"
    return .exact e

private def calculation : P ProofStep := do
  need "{"
  let .binary op lhs rhs ← term | throw "expected initial chain relation"
  let relations := ["==", "<=", "<", "->", "<->"]
  unless relations.contains op do throw "invalid chain relation"
  let mut links := #[(op, rhs, ← justification)]
  discard (eat ";")
  while relations.contains (← peek) do
    links := links.push (← pop, ← term, ← justification)
    discard (eat ";")
  need "}"
  return .calc lhs links.toList

mutual
private partial def steps : P (List ProofStep) := do
  let mut xs := #[]
  while !["case", "}"].contains (← peek) do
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
      | "chain" => calculation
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

private def unpackedParams : P GhostParams :=
  args do
    let x ← namedBinder
    let t ← typeExpr 0
    return (x, t)

private def enumCtors : P (List (String × List GhostTy)) :=
  between "{" "}" do
    let mut cs := #[]
    while (← peek) != "}" do
      let ctor ← name
      let fields ← if (← peek) == "(" then args (typeExpr 0) else pure []
      cs := cs.push (ctor, fields)
      discard (eat ",")
    return cs.toList

private def quotBody : P (GhostTy × GhostTy × QuotEquiv) :=
  between "{" "}" do
    need "base"
    let base ← typeExpr 0
    discard (eat ";")
    need "by"
    let rel ← typeExpr 0
    discard (eat ";")
    let eq ← if ← eat "equivalence" then
        QuotEquiv.bundle <$> name
      else
        need "reflexive"
        let r ← name
        discard (eat ";")
        need "symmetric"
        let s ← name
        discard (eat ";")
        need "transitive"
        let t ← name
        pure (.laws r s t)
    discard (eat ";")
    return (base, rel, eq)

def declaration : P SpecDecl := do
  let pub ← eat "pub"
  let large ← eat "large"
  let kind ← pop
  let h : GhostHeader := ⟨pub, ← name, ← typeParams⟩
  match large, kind with
  | false, "inductive" =>
    unless h.typeParams.isEmpty do throw "inductive type parameters are not yet supported"
    return .inductiveDecl h (← enumCtors)
  | _, "alias" =>
    need ":="
    return .typeAlias h large (← typeExpr 0)
  | false, "quotient" =>
    let (base, rel, eq) ← quotBody
    return .quot h base rel eq
  | _, "proposition" =>
    let ps ← if (← peek) == "(" then unpackedParams else pure []
    return .prop h ps large (← between "{" "}" (term 0))
  | false, "definition" =>
    let ps ← if (← peek) == "(" then unpackedParams else pure []
    need "->"
    let ret ← typeExpr 0
    return .func h ps ret (← between "{" "}" (term 0))
  | false, "proof" =>
    let ps ← if (← peek) == "(" then unpackedParams else pure []
    return .proof h ps (← need "{" *> contract) (← proofBody <* need "}")
  | true, _ => throw s!"large only applies to alias or proposition, got {kind}"
  | false, _ => throw s!"unknown ghost declaration {kind}"

private def fnAnnotations : P (List Annotation) := do
  let mut xs := #[]
  while (← peek) != "" do
    match ← pop with
    | "requires" => xs := xs.push (.requires (← label) (← term 0))
    | "ensures" => xs := xs.push (.ensures (← term 0))
    | k => throw s!"expected requires or ensures on fn rail, got {k}"
    discard (eat ";")
  return xs.toList

private def stmtAnnotations (c : Cmd) : P (List Annotation) := do
  if ← eat "unreachable" then
    unless c == .otherwise do throw "unreachable requires else"
    need "by"
    if ← eat "auto" then return [.unreachable .auto]
    let e ← term 9
    unless e matches .var _ | .app .. | .field .. do throw "expected hypothesis or lemma"
    return [.unreachable (.proof e)]
  let mut xs := #[]
  while (← peek) != "" do
    unless c matches .loop _ do throw "expected loop for invariant or decreases"
    match ← pop with
    | "invariant" => xs := xs.push (.invariant (← term 0))
    | "decreases" => xs := xs.push (.decreases (← term 0))
    | _ => throw "expected invariant or decreases"
    discard (eat ";")
  return xs.toList

def fnRail (r : RailTokens) : Result Rail := do
  return ⟨r.cap, ← run fnAnnotations r.spec⟩

def rail (c : Cmd) (r : RailTokens) : Result Rail := do
  return ⟨r.cap, ← run (stmtAnnotations c) r.spec⟩

end Ghost

private partial def ty : Tokens → Result Ty
  | ["U8"] => pure .u8 | ["U16"] => pure .u16 | ["U32"] => pure .u32 | ["U64"] => pure .u64
  | ["Bool"] => pure .bool | ["Unit"] => pure .unit
  | [x] => do return .named (← ident x)
  | s :: "[" :: rest => do
    unless rest.getLast? == some "]" do throw s!"invalid type {s :: "[" :: rest}"
    let inner := rest.dropLast
    if s == "Index" then
      let [p] := inner | throw s!"invalid Index type {inner}"
      return .idx (← ident p)
    unless s.startsWith "Slice@" do throw s!"expected Slice@region, got {s}"
    return .slice (← ident (s.drop 6).toString) (← ty inner)
  | ts => throw s!"invalid type {ts}"

private def binding : Tokens → Result Binding
  | [x] => do return (← ident x, none)
  | x :: ":" :: ts => do return (← ident x, some (← ty ts))
  | ts => throw s!"invalid binding {ts}"

/-- Unpacked parameter list: every parameter must declare its own type. -/
private def params (ts : Tokens) : Result (List (String × Ty)) := do
  if ts.isEmpty then return []
  (comma ts).mapM fun group => do
    let (x, some t) ← binding group | throw s!"missing parameter type in {group}"
    return (x, t)

private def regionParams (ts : Tokens) : Result (List String) := do
  if ts.isEmpty then return []
  (comma ts).mapM fun
    | [r, ":", "Region"] => ident r
    | group => throw s!"expected name: Region, got {group}"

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
  for ops in [["==", "!=", "<", "<=", ">", ">="], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]] do
    if let r :: [op] :: left@(_ :: _) := (splitAtTop ts ops).reverse then
      return .bin op (← expr left.reverse.flatten) (← expr r)
  match ts with
  | [x] =>
    if x == "true" then return .boolLit true
    if x == "false" then return .boolLit false
    if x.startsWith "\"" && x.endsWith "\"" && x.length >= 2 then
      return .str (← unescapeString x)
    if let some n := x.toNat? then
      if n >= 2^64 then throw "integer exceeds U64"
      return .lit n
    return .var (← ident x)
  | "!" :: rest => return .unary "!" (← expr rest)
  | [p, "[", i, "]"] => return .get (← ident p) (← ident i)
  | "slice_get" :: "[" :: _ :: "]" :: "(" :: rest =>
    unless rest.getLast? == some ")" do throw "expected )"
    let [[p], [i]] := comma rest.dropLast | throw "expected slice_get[T](p, i)"
    return .get (← ident p) (← ident i)
  | "(" :: rest => if rest.getLast? == some ")" then expr rest.dropLast else throw "expected )"
  | f :: "(" :: rest =>
    unless rest.getLast? == some ")" do throw "expected )"
    return .call (← ident f) (← (comma rest.dropLast).mapM expr)
  | _ => throw s!"expected expression, got {ts}"

private def loopArgs (ts : Tokens) : Result (List (Binding × Expr)) := do
  let groups := comma ts
  if groups.isEmpty then throw "expected loop initializer"
  groups.mapM fun group => do
    let [lhs, rhs] := group.splitOn ":=" | throw "expected loop binding name := expr"
    return (← binding lhs, ← expr rhs)

private def command (ts : Tokens) : Result Cmd := do
  if ts.getLast? == some "{" then
    match ts.dropLast with
    | ["else"] => return .otherwise
    | "for" :: rest => return .loop (← loopArgs rest)
    | "match" :: rest => return .inspect (← expr rest)
    | "if" :: "Some" :: "(" :: rest =>
      let [pat, rhs] := rest.splitOn ":=" | throw "expected Some(i) := check_index(cur, p)"
      unless pat.getLast? == some ")" do throw "expected )"
      let .call "check_index" [cur, .var p] ← expr rhs | throw "expected check_index(cur, p)"
      return .narrow (← binding pat.dropLast) cur p
    | "if" :: rest => return .test (← expr rest)
    | _ => throw s!"invalid block {ts}"
  match ts with
  | ["case", "None", "=>"] => return .arm none
  | ["case", "Some", "(", p, ")", "=>"] => return .arm (some (← ident p))
  | ["return"] => return .ret none
  | "return" :: rest => return .ret (some (← expr rest))
  | p :: "[" :: i :: "]" :: "=" :: rest => return .store (← ident p) (← ident i) (← expr rest)
  | _ =>
    if let [lhs, rhs] := ts.splitOn ":=" then return .bind (← binding lhs) (← expr rhs)
    let e ← expr ts
    if let .call "continue" args := e then return .next args
    return .eval e

partial def block (ls : List Line) (arm := false) : Result (List Stmt × List Line) := do
  let mut rest := ls
  let mut xs := #[]
  repeat
    let l :: tail := rest | throw "missing }"
    if l.topGhost then throw "unexpected top-level ## inside block"
    if arm && ["case", "}"].contains (l.code.headD "") then return (xs.toList, rest)
    rest := tail
    if l.code == ["}"] then
      if l.rail != {} then throw "unexpected rail after }"
      return (xs.toList, tail)
    let c ← command l.code
    let isArm := l.code.head? == some "case"
    let (body, next) ← if isArm || l.code.getLast? == some "{" then block tail isArm else pure ([], tail)
    xs := xs.push (.node c (← Ghost.rail c l.rail) body)
    rest := next
  throw "unfinished block"

/-- Collect one single-line alias or a balanced braced declaration. -/
private def takeGhostDecl (ls : List Line) : Result (Tokens × List Line) := do
  let mut rest := ls
  let mut acc : Array String := #[]
  let mut depth : Int := 0
  let mut opened := false
  while !rest.isEmpty do
    let l :: tail := rest | break
    if !l.topGhost then break
    rest := tail
    if acc.isEmpty then
      let head := l.rail.spec.dropWhile fun t => t == "pub" || t == "large"
      if head.head? == some "alias" then return (l.rail.spec, rest)
    if !acc.isEmpty then acc := acc.push "\n"
    for t in l.rail.spec do
      acc := acc.push t
      if t == "{" then depth := depth + 1; opened := true
      else if t == "}" then
        depth := depth - 1
        if depth < 0 then throw "unmatched } in ## declaration"
    if opened && depth == 0 then
      return (acc.toList, rest)
  throw "unclosed ## declaration (expected { ... })"

def parse (src : String) (explicit := false) : Result Ast.Module := do
  let l :: ls ← rows (← lex src) | throw "missing package"
  let ["package", pkg] := l.code | throw "expected package"
  discard <| (pkg.splitOn ".").mapM ident
  if l.rail != {} then throw "unexpected package rail"
  let mut fs := #[]
  let mut specs := #[]
  let mut rest := ls
  while !rest.isEmpty do
    let l :: tail := rest | throw "expected declaration"
    if l.topGhost then
      let (toks, next) ← takeGhostDecl rest
      specs := specs.push (← Ghost.run Ghost.declaration toks)
      rest := next
      continue
    rest := tail
    let pub := l.code.head? == some "pub"
    let "fn" :: name :: ts := l.code.drop (if pub then 1 else 0) | throw s!"expected fn {l.code}"
    let (regions, ts) ← match ts with
      | "[" :: rs => do
        let (regToks, "]" :: after) := rs.span (· != "]") | throw "expected ]"
        pure (← regionParams regToks, after)
      | _ => pure ([], ts)
    let "(" :: ts := ts | throw "expected ("
    let (args, ")" :: res) := ts.span (· != ")") | throw "expected )"
    let results ← match res with
      | ["{"] => pure []
      | "->" :: ts => do
        unless ts.getLast? == some "{" do throw "expected { after result type"
        let retToks := ts.dropLast
        if retToks.isEmpty then throw "expected result type after ->"
        (comma retToks).mapM ty
      | _ => throw "expected -> or { after )"
    let rail ← Ghost.fnRail l.rail
    let (body, next) ← block tail
    let fn : FnDecl := ⟨pub, ← ident name, regions, ← params args, results, rail, body⟩
    if explicit && fn.regions.isEmpty && !fn.effectiveRegions.isEmpty then
      throw "elided region binder in .lbkc"
    fs := fs.push fn
    rest := next
  return ⟨pkg, specs.toList, fs.toList⟩

private def runtimeTokens (s : String) : Result Tokens := do
  return (← lex s).flatMap (·.code)

def checkErasure (src : String) : Result Unit := do
  let m ← parse src
  unless (← parse (eraseSpec src)) == stripSpec m do throw "spec erasure changed AST"
  let bare := eraseCap src
  unless (← parse bare) == stripCapAndSpec m do throw "cap erasure changed AST"
  unless (← runtimeTokens bare) == (← runtimeTokens src) do throw "runtime token mismatch"
end LambekLang
