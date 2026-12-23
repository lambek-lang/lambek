import LambekLang.Lexer

namespace LambekLang
open Ast

namespace Ghost

private partial def typeExpr (minPrec := 0) : P GhostTy := do
  let mut t ← if (← peek) == "(" then between "(" ")" (typeExpr 0) else do
    let x ← name
    if x == "LargeProposition" then throw "LargeProposition is only a definition result sort"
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

/-- Only an identifier list can form a lambda header. Lookahead leaves
    the cursor untouched on grouping and nested applications. -/
private def lambdaHead : P Bool := do
  let ts ← get
  match (args name <* need "=>").run ts with
  | .ok (xs, _) => return !xs.isEmpty
  | .error _ => return false

mutual
partial def term (minPrec := 0) : P GhostExpr := do
  let mut e : GhostExpr ← match ← peek with
    | "(" => do
      if ← lambdaHead then
        let xs ← args name
        pure (.lam xs (← need "=>" *> term 0))
      else between "(" ")" (term 0)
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

private def quotBody : P QuotEquiv :=
  between "{" "}" do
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
    return eq

private def typeSort : P Bool := do
  if ← eat "LargeType" then return true
  need "Type"
  return false

def declaration : P SpecDecl := do
  let pub ← eat "pub"
  let kind ← pop
  let h : GhostHeader := ⟨pub, ← name, ← typeParams⟩
  match kind with
  | "inductive" =>
    unless h.typeParams.isEmpty do throw "inductive type parameters are not yet supported"
    return .inductiveDecl h (← enumCtors)
  | "def" =>
    let hasParams := (← peek) == "("
    let ps ← if hasParams then unpackedParams else pure []
    need ":"
    if !hasParams && ["Type", "LargeType"].contains (← peek) then
      let large ← typeSort
      return .typeAlias h large (← need ":=" *> typeExpr 0)
    if ← eat "LargeProposition" then return .prop h ps true (← need ":=" *> term 0)
    let ret ← typeExpr 0
    let body ← need ":=" *> term 0
    if ret == .named "Proposition" [] then return .prop h ps false body
    return .func h ps ret body
  | "quotient" =>
    let base ← need ":=" *> typeExpr 0
    let rel ← need "by" *> typeExpr 0
    return .quot h base rel (← quotBody)
  | "subobject" =>
    let large ← need ":" *> typeSort
    let base ← need ":=" *> typeExpr 0
    let pred ← need "where" *> term 0
    unless pred matches .lam [_] _ | .var _ do throw "expected unary predicate"
    let wit ← if (← peek) == "{" then some <$> between "{" "}" (need "witness" *> name) else pure none
    return .subobj h large base pred wit
  | "theorem" =>
    let ps ← if (← peek) == "(" then unpackedParams else pure []
    return .proof h ps (← contract) (← between "{" "}" proofBody)
  | _ => throw s!"unknown ghost declaration {kind}"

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
    unless c matches .otherwise | .arm .. do throw "unreachable requires case or else"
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

partial def ty : Tokens → Result Ty
  | ["U8"] => pure .u8 | ["U16"] => pure .u16 | ["U32"] => pure .u32 | ["U64"] => pure .u64
  | ["Bool"] => pure .bool | ["Unit"] => pure .unit
  | [x] => do return .named (← ident x)
  | s :: "[" :: rest => do
    unless rest.getLast? == some "]" do throw s!"invalid type {s :: "[" :: rest}"
    let inner := rest.dropLast
    if s == "Index" then
      let [p] := inner | throw s!"invalid Index type {inner}"
      return .idx (← ident p)
    unless s.startsWith "Slice@" do return .applied s inner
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

/-- The lexer has already checked delimiter kinds and nesting. -/
private def group (left : String) (ts : Tokens) : Result (Tokens × Tokens) := do
  unless ts.head? == some left do throw s!"expected {left}, got {ts}"
  let mut depth := 0
  for (t,i) in ts.zipIdx do
    if t == "(" || t == "[" then depth := depth + 1
    if t == ")" || t == "]" then
      depth := depth - 1
      if depth == 0 then return ((ts.take i).drop 1, ts.drop (i+1))
  throw "unclosed group"

private def clause (key left : String) (ts : Tokens) : Result (Tokens × Tokens) :=
  if ts.head? == some key then group left (ts.drop 1) else pure ([], ts)

private def optionalGroup (left : String) (ts : Tokens) : Result (Tokens × Tokens) :=
  if ts.head? == some left then group left ts else pure ([], ts)

private def tupleItems (ts : Tokens) : Result (List Tokens) := do
  if ts.head? == some "(" then
    let (inner, rest) ← group "(" ts
    if rest.isEmpty then return comma inner
  return comma ts

private def quantifiers (ts : Tokens) : Result (Quant × Tokens) := do
  let (qs, tail) ← optionalGroup "[" ts
  let q ← (comma qs).mapM fun
    | [x,":",sort] => do return (← ident x, ← ident sort)
    | g => throw s!"expected name: sort, got {g}"
  return (q, tail)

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
  if let f :: rest := ts then
    if (dataOps.contains f && rest.head? == some "(") ||
        (rest.head? == some "[" && f != "slice_get" &&
          (f == "static_ptr" || rest.contains "(")) then
      let (is, rest) ← optionalGroup "[" rest
      let (args, rest) ← if f == "static_ptr" then optionalGroup "(" rest else group "(" rest
      let (zs, rest) ← clause "zero" "(" rest
      let (ws, []) ← clause "wits" "[" rest | throw s!"unexpected {f} suffix"
      return .op (← ident f) (comma is) (← (comma args).mapM expr) (← (comma zs).mapM expr) (comma ws)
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
    | "if" :: rest =>
      if rest.contains ":=" then throw "expected a condition"
      return .test (← expr rest)
    | _ => throw s!"invalid block {ts}"
  match ts with
  | "case" :: label :: rest =>
    let (noms, rest) ← optionalGroup "[" rest
    let (bs, ["=>"]) ← optionalGroup "(" rest | throw "expected case pattern =>"
    let ns ← (comma noms).mapM fun
      | [x] => ident x
      | _ => throw "expected nominal binder"
    return .arm label ns (← (comma bs).mapM binding)
  | "continue" :: rest =>
    let (inner, []) ← group "(" rest | throw "unexpected continue suffix"
    return .next (← (comma inner).mapM fun
      | x :: ":=" :: rhs => do return (← ident x, ← expr rhs)
      | _ => throw "expected continue(name := expression, ...)")
  | "return" :: rest => return .ret (← (← tupleItems rest).mapM expr)
  | p :: "[" :: i :: "]" :: "=" :: rest => return .store (← ident p) (← ident i) (← expr rest)
  | _ =>
    if let [lhs, [":="], rhs] := splitAtTop ts [":="] then
      let bs ← (← tupleItems lhs).mapM binding
      if bs.isEmpty then throw "expected binding"
      return .bind bs (← expr rhs)
    let e ← expr ts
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

private def takeGhostDecl (ls : List Line) : Result (Tokens × List Line) := do
  let mut rest := ls
  let mut acc : Array String := #[]
  let mut depth : Int := 0
  let head := (ls.head?.map (·.rail.spec)).getD []
  let isDef := (head.dropWhile (· == "pub")).head? == some "def"
  let starters := ["pub", "def", "inductive", "quotient", "subobject", "theorem"]
  while !rest.isEmpty do
    let l :: tail := rest | break
    if !l.topGhost then break
    if !acc.isEmpty then
      if isDef && l.afterGap then break
      if depth == 0 && starters.contains (l.rail.spec.headD "") then break
      acc := acc.push "\n"
    rest := tail
    for t in l.rail.spec do
      acc := acc.push t
      if t == "{" then depth := depth + 1
      if t == "}" then depth := depth - 1
      if depth < 0 then throw "unmatched } in ## declaration"
  if depth != 0 then throw "unclosed ## declaration"
  return (acc.toList, rest)

private def natTok (x : String) : Result Nat := do
  let some n := x.toNat? | throw s!"expected natural number, got {x}"
  return n

private def fieldList (ls : List Line) : Result (List (String × Nat × Ty) × List Line) := do
  let mut fs := #[]
  let mut rest := ls
  repeat
    let l :: tail := rest | throw "missing layout }"
    rest := tail
    unless l.rail == {} do throw "unexpected field rail"
    if l.code == ["}"] then return (fs.toList, tail)
    let ts := if l.code.getLast? == some "," then l.code.dropLast else l.code
    for g in comma ts do
      let x :: ":" :: field := g | throw s!"expected name: type at offset, got {g}"
      let off :: "at" :: t := field.reverse | throw "expected at offset"
      fs := fs.push (← ident x, ← natTok off, ← ty t.reverse)
  throw "unfinished fields"

private def layoutDecl (name : String) (ts : Tokens) (ls : List Line) :
    Result (Layout × List Line) := do
  let (q, rest) ← quantifiers ts
  let "align" :: a :: "size" :: n :: ds := rest | throw "expected align A size N"
  let disc ← match ds with
    | ["{"] | ["by","unit","{"] => pure ["unit"]
    | "by" :: d => do
      unless d.getLast? == some "{" do throw "missing layout {"
      unless d.dropLast matches ["tag", _, "at", _] | ["niche_zero", "at", _] do
        throw "expected tag type at offset or niche_zero at offset"
      pure d.dropLast
    | _ => throw "invalid layout discriminant"
  let mut arms := #[]
  let mut rest := ls
  if disc == ["unit"] then
    let (fs, tail) ← fieldList rest
    arms := arms.push (LayoutArm.mk "" 0 fs)
    rest := tail
  else
    repeat
      let l :: tail := rest | throw "missing layout }"
      unless l.rail == {} do throw "unexpected layout arm rail"
      rest := tail
      if l.code == ["}"] then break
      let [x,"=",i,"{"] := l.code | throw "expected variant = tag {"
      let (fs, tail) ← fieldList rest
      arms := arms.push ⟨← ident x, ← natTok i, fs⟩
      rest := tail
  return (⟨← ident name, q, ← natTok a, ← natTok n, disc, arms.toList⟩, rest)

private def packDecl (copy : Bool) (ts : Tokens) (ls : List Line) :
    Result (Pack × List Line) := do
  let name :: ts := ts | throw "expected pack name"
  let (q, "by" :: ts) ← quantifiers ts | throw "expected pack discriminant"
  let (disc, "slots" :: n :: flags) := ts.span (· != "slots") | throw "expected slots N"
  unless flags.getLast? == some "{" && flags.dropLast.all (["nosend","nosync"].contains ·) &&
      flags.eraseDups == flags do throw "expected optional nosend/nosync and {"
  let mut arms := #[]
  let mut rest := ls
  repeat
    let l :: tail := rest | throw "missing pack }"
    rest := tail
    unless l.rail.spec.isEmpty do throw "unexpected pack arm specification"
    if l.code == ["}"] then break
    let x :: ts := l.code | throw "expected pack arm"
    let (ex, ts) ← quantifiers ts
    let (vs, ts) ← group "(" ts
    let (zs, ts) ← clause "zero" "(" ts
    unless ts.isEmpty || ts == [","] do throw s!"unexpected pack arm suffix {ts}"
    arms := arms.push (Ast.PackArm.mk (← ident x) ex (← params vs) (← params zs) l.rail.cap)
  return (⟨← ident name, copy, q, disc, ← natTok n, !flags.contains "nosend",
            !flags.contains "nosync", arms.toList⟩, rest)

private def signatureDecl (ts caps : Tokens) : Result (Signature × Tokens) := do
  let name :: rest := ts | throw "expected signature name"
  let (q, rest) ← quantifiers rest
  let (ps, "->" :: rest) ← group "(" rest | throw "expected ->"
  let (rs, tail) ← if rest.head? == some "(" then group "(" rest else do
    let (ts, tail) := rest.span (· != "stack")
    discard <| ty ts
    pure (ts, tail)
  let args ← (comma ps).zipIdx.mapM fun (g,i) => do
    if let x :: ":" :: t := g then return (← ident x, ← ty t)
    return (s!"arg{i}", ← ty g)
  return (⟨← ident name, q, args, ← (comma rs).mapM ty, caps⟩, tail)

private def staticDecl (ts : Tokens) : Result Static := do
  let name :: "align" :: a :: ":" :: rest := ts | throw "expected static name align A : type"
  let (t, "=" :: "bytes" :: hex :: rest) := rest.span (· != "=") | throw "expected = bytes"
  let (rs, []) ← clause "relocs" "(" rest | throw "unexpected static suffix"
  return ⟨← ident name, ← natTok a, ← ty t, ← unescapeString hex, comma rs⟩

private def foreignDecl (ts caps : Tokens) : Result Foreign := do
  let (cc, ts) ← match ts with
    | "fn" :: ts | "\"sysv\"" :: "fn" :: ts => pure ("sysv",ts)
    | "\"bare\"" :: "fn" :: ts => pure ("bare",ts)
    | _ => throw "expected extern fn with optional sysv or bare convention"
  let (sig, rest) ← signatureDecl ts caps
  let n ← match rest with
    | [] => pure 0
    | ["stack",n] => natTok n
    | _ => throw "expected stack N"
  return ⟨cc,sig,n⟩

def parse (src : String) (explicit := false) : Result Ast.Module := do
  let l :: ls ← rows (← lex src) | throw "missing package"
  let ["package", pkg] := l.code | throw "expected package"
  discard <| (pkg.splitOn ".").mapM ident
  if l.rail != {} then throw "unexpected package rail"
  let mut m : Ast.Module := { pkg, specs := [], funcs := [] }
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
    let kind := l.code.headD ""
    if ["layout","copy","pack","sig","static","extern"].contains kind then
      unless l.rail.spec.isEmpty && (["sig","extern"].contains kind || l.rail.cap.isEmpty) do
        throw s!"unexpected {kind} rail"
      match l.code with
      | "layout" :: n :: ts =>
        let (d, next) ← layoutDecl n ts tail
        rest := next
        m := { m with layouts := m.layouts ++ [d] }
      | "pack" :: ts | "copy" :: "pack" :: ts =>
        let (d, next) ← packDecl (kind == "copy") ts tail
        rest := next
        m := { m with packs := m.packs ++ [d] }
      | "sig" :: ts =>
        let (d, []) ← signatureDecl ts l.rail.cap | throw "unexpected signature suffix"
        m := { m with sigs := m.sigs ++ [d] }
      | "static" :: ts => m := { m with statics := m.statics ++ [← staticDecl ts] }
      | "extern" :: ts => m := { m with externs := m.externs ++ [← foreignDecl ts l.rail.cap] }
      | _ => throw s!"invalid {kind} declaration"
      continue
    let pub := l.code.head? == some "pub"
    let "fn" :: name :: ts := l.code.drop (if pub then 1 else 0) | throw s!"expected fn {l.code}"
    let (qs, ts) ← quantifiers ts
    let (rs, quant) := qs.partition (·.2 == "Region")
    if !rs.isEmpty && !quant.isEmpty then throw "cannot mix Region and LIR binders"
    let regions := rs.map Prod.fst
    let "(" :: ts := ts | throw "expected ("
    let (args, ")" :: res) := ts.span (· != ")") | throw "expected )"
    let inlineBrace := res.getLast? == some "{"
    let mut railTokens := l.rail
    let mut lines := tail
    if inlineBrace then
      unless railTokens.spec.isEmpty do throw "function contracts must precede {"
    else
      while lines.head?.any (·.topGhost) do
        let some line := lines.head? | throw "expected contract"
        let sep := if railTokens.spec.isEmpty then [] else ["\n"]
        railTokens := { railTokens with spec := railTokens.spec ++ sep ++ line.rail.spec }
        lines := lines.drop 1
      let brace :: after := lines | throw "expected {"
      unless brace.code == ["{"] && brace.rail.spec.isEmpty do throw "expected {"
      unless brace.rail.cap.isEmpty do
        unless railTokens.cap.isEmpty do throw "duplicate function capability rail"
        railTokens := { railTokens with cap := brace.rail.cap }
      lines := after
    let results ← match (if inlineBrace then res.dropLast else res) with
      | [] => pure []
      | "->" :: ts => do
        let retToks := ts
        if retToks.isEmpty then throw "expected result type after ->"
        (← tupleItems retToks).mapM ty
      | _ => throw "expected -> or { after )"
    let rail ← Ghost.fnRail railTokens
    let (body, next) ← block lines
    let fn : FnDecl := ⟨pub, ← ident name, regions, quant, ← params args, results, rail, body⟩
    if explicit && fn.regions.isEmpty && !fn.effectiveRegions.isEmpty then
      throw "elided region binder in .lbkc"
    fs := fs.push fn
    rest := next
  return { m with specs := specs.toList, funcs := fs.toList }

private def runtimeTokens (s : String) : Result Tokens := do
  return (← lex s).flatMap (·.code)

def checkErasure (src : String) : Result Unit := do
  let m ← parse src
  unless (← parse (eraseSpec src)) == stripSpec m do throw "spec erasure changed AST"
  let bare := eraseCap src
  unless (← parse bare) == stripCapAndSpec m do throw "cap erasure changed AST"
  unless (← runtimeTokens bare) == (← runtimeTokens src) do throw "runtime token mismatch"
end LambekLang
