import LambekLang.Ast

namespace LambekLang
open Ast

abbrev Result := Except String

structure RailTokens where
  cap : Tokens := []
  spec : Tokens := []
deriving BEq, Inhabited

structure Line where
  code : Tokens
  rail : RailTokens := {}
  topGhost : Bool := false
  afterGap : Bool := false
  runtime : String := ""
  noSpec : String := ""
deriving Inhabited

private def wordChar (specCol : Bool) (c : Char) : Bool :=
  c.isAlphanum || c == '_' || (!specCol && (c == '@' || c == '.'))

/-- Stateless single-line 3-column scanner:
    column 0 = runtime code, column 1 (#) = capabilities, column 2 (##) = erased pSTT specs/proofs. -/
private def scanLine (s : String) : Result Line := do
  let cs := s.toList.toArray
  let mut parts : Array (Array String) := #[#[], #[], #[]]
  let mut k := 0
  let mut stack := []
  let mut i := 0
  let mut runtime := s
  let mut noSpec := s
  while i < cs.size do
    let j := i
    let c := cs[i]!
    i := i + 1
    let pair := String.ofList [c, cs[i]?.getD ' ']
    if pair == "//" then
      let before := (s.take j).toString.trimAsciiEnd.toString
      if k == 0 then runtime := before; noSpec := before
      else if k == 1 then noSpec := before
      break
    if c.isWhitespace then continue
    if c == '#' then
      if k == 2 then throw "misplaced rail"
      if !stack.isEmpty then throw "unbalanced delimiters before rail"
      let next := if pair == "##" then 2 else 1
      if k >= next || (k == 1 && parts[1]!.isEmpty) then throw "misplaced rail"
      let before := (s.take j).toString.trimAsciiEnd.toString
      if k == 0 then runtime := before
      if next == 2 then noSpec := before; i := i + 1
      k := next
      continue
    let specCol := k == 2
    if c == '"' then
      while i < cs.size && cs[i]! != '"' do
        i := i + (if cs[i]! == '\\' then 2 else 1)
      if i >= cs.size then throw "unterminated string"
      i := i + 1
    else if pair == ".." then i := i + 1
    else if wordChar specCol c then
      while i < cs.size && wordChar specCol cs[i]! do
        if cs[i]! == '.' && cs[i+1]? == some '.' then break
        i := i + 1
    else if pair == "<-" && cs[i+1]? == some '>' then i := i + 2
    else if [":=", "<-", "->", "=>", "==", "!=", "<=", ">=", "<<", ">>", "&&", "||"].contains pair then
      i := i + 1
    else if specCol then pure ()
    else if c == '(' || c == '[' then stack := (if c == '(' then ')' else ']') :: stack
    else if c == ')' || c == ']' then
      if stack.head? != some c then throw "mismatched delimiter"
      stack := stack.drop 1
    else if c == '{' || c == '}' then
      if k != 0 || !stack.isEmpty then throw "brace must precede rails"
    let tok := String.ofList (cs.extract j i).toList
    parts := parts.modify k (·.push tok)
  if !stack.isEmpty then throw "unclosed delimiter"
  if k == 1 && parts[1]!.isEmpty then throw "empty rail"
  if k == 2 && parts[2]!.isEmpty && (!parts[0]!.isEmpty || !parts[1]!.isEmpty) then
    throw "empty rail"
  let code := parts[0]!.toList
  if code.head? == some "case" && k > 0 && code.getLast? != some "=>" then
    throw "railed case body must start on next line"
  return { code, rail := ⟨parts[1]!.toList, parts[2]!.toList⟩, runtime, noSpec }

def lex (src : String) : Result (List Line) := do
  let mut out := #[]
  for (s, n) in (src.splitOn "\n").zipIdx do
    let l ← (scanLine s).mapError fun e => s!"line {n+1}: {e}"
    out := out.push l
  return out.toList

private def erase (s : String) (caps : Bool) : String :=
  match lex s with
  | .error _ => s
  | .ok ls => String.intercalate "\n" (ls.filterMap fun l =>
      if l.code.isEmpty && (caps || l.rail.cap.isEmpty) then none
      else some (if caps then l.runtime else l.noSpec))

def eraseSpec (s : String) := erase s false
def eraseCap (s : String) := erase s true

/-- Split inline blocks at structural delimiters and classify pure `##` lines
    by runtime brace depth: depth 0 = top-level ghost line, depth > 0 = in-function rail. -/
def rows (ls : List Line) : Result (List Line) := do
  let mut out : Array Line := #[]
  let mut rdepth : Nat := 0
  let mut gap := false
  for l in ls do
    if l.code.isEmpty && l.rail.cap.isEmpty then
      if l.rail.spec.isEmpty then
        gap := true
        continue
      if rdepth == 0 then
        out := out.push { code := [], rail := l.rail, topGhost := true, afterGap := gap }
        gap := false
      else
        let some prev := out.back? | throw "orphan rail"
        unless !prev.topGhost && prev.code != ["}"] do
          throw "rail cannot follow closing brace"
        let spec := if prev.rail.spec.isEmpty then l.rail.spec else prev.rail.spec ++ ["\n"] ++ l.rail.spec
        out := out.modify (out.size - 1) fun x => { x with rail := { x.rail with spec } }
      continue
    gap := false
    if l.code.isEmpty && !l.rail.cap.isEmpty then
      let some prev := out.back? | throw "orphan rail"
      unless !prev.topGhost && (prev.code.getLast? == some "{" || (prev.code.dropWhile (· == "pub")).head? == some "fn") do
        throw "rail must follow a block opener"
      if prev.rail != {} then throw "misplaced capability rail"
      out := out.modify (out.size - 1) fun x => { x with rail := l.rail }
      continue
    let mut part := #[]
    for (t, i) in l.code.zipIdx do
      if t == "," && i > 0 && l.code[i-1]? == some "}" then continue
      if t == "}" then
        if !part.isEmpty then
          out := out.push { code := part.toList }
          part := #[]
        if rdepth == 0 then throw "unmatched }"
        rdepth := rdepth - 1
        out := out.push { code := ["}"] }
      else
        part := part.push t
        if t == "{" then
          rdepth := rdepth + 1
          out := out.push { code := part.toList }
          part := #[]
        else if t == "=>" then
          out := out.push { code := part.toList }
          part := #[]
    if !part.isEmpty then out := out.push { code := part.toList }
    if l.rail != {} then
      let some prev := out.back? | throw "orphan rail"
      if prev.code == ["}"] then throw "unexpected rail after }"
      let spec := if prev.rail.spec.isEmpty then l.rail.spec
                  else if l.rail.spec.isEmpty then prev.rail.spec
                  else prev.rail.spec ++ ["\n"] ++ l.rail.spec
      let rail := RailTokens.mk (prev.rail.cap ++ l.rail.cap) spec
      out := out.modify (out.size - 1) fun x => { x with rail }
  if rdepth != 0 then throw "unclosed runtime brace"
  return out.toList

def ident (s : String) : Result String := do
  unless s.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    s.toList.all (fun c => c.isAlphanum || c == '_') do throw s!"expected identifier, got {s}"
  return s

/- A cursor over one ghost declaration or annotation. Newline tokens "\n" are
   skipped automatically by peek/pop/eat/need, but observable via atNewline/eatNL. -/
namespace Ghost
abbrev P := StateT Tokens Result

def skipNL : P Unit := do
  let mut ts ← get
  while ts.head? == some "\n" do ts := ts.drop 1
  set ts

def atNewline : P Bool := do
  return (← get).head? == some "\n"

def eatNL : P Bool := do
  if (← get).head? != some "\n" then return false
  skipNL
  return true

def run (p : P α) (ts : Tokens) : Result α := do
  let (a, rest) ← (do let x ← p; skipNL; return x).run ts
  unless rest.isEmpty do throw s!"unexpected tokens {rest}"
  return a

def peek : P String := do
  return ((← get).dropWhile (· == "\n")).headD ""

def pop : P String := do
  skipNL
  let x :: xs ← get | throw "unexpected end of specification"
  set xs
  return x

def eat (t : String) : P Bool := do
  if (← peek) != t then return false
  discard pop
  return true

def need (t : String) : P Unit := do
  unless ← eat t do throw s!"expected {t}, got {← peek}"

def name : P String := do
  let x ← pop
  if x == "fn" then throw "fn is reserved for runtime functions"
  liftM (ident x)

def label : P (Option String) := do
  skipNL
  if (← get)[1]? != some ":" then return none
  let x ← name
  need ":"
  return some x

def many1 (p : P α) : P (List α) := do
  let mut xs := #[← p]
  while ← eat "," do xs := xs.push (← p)
  return xs.toList

def between (left right : String) (p : P α) : P α := do
  need left
  let x ← p
  need right
  return x

def args (p : P α) : P (List α) :=
  between "(" ")" do if (← peek) == ")" then return [] else many1 p

def namedBinder : P String := name <* need ":"

def typeParams : P (List (String × Option String)) := do
  if (← peek) != "[" then return []
  between "[" "]" <| many1 do
    let a ← name
    let t ← if ← eat ":" then some <$> name else pure none
    return (a, t)

def quotedSymbol : P String := do
  let sym ← pop
  unless sym.startsWith "\"" && sym.endsWith "\"" do throw "expected quoted symbol"
  return ((sym.drop 1).dropEnd 1).toString

def precedence : String → Nat
  | "<->" => 1 | "->" => 2 | "||" => 3 | "&&" => 4
  | "==" | "!=" | "<" | "<=" | ">" | ">=" => 5
  | "<<" | ">>" => 6 | "+" | "-" => 7 | "*" | "/" | "%" => 8
  | _ => 0

end Ghost

def splitAtTop (ts ops : Tokens) : List Tokens := Id.run do
  let mut depth := 0
  let mut acc := #[]
  let mut part := #[]
  for t in ts do
    if depth == 0 && ops.contains t then
      acc := (acc.push part.toList).push [t]
      part := #[]
    else
      if t == "(" || t == "[" then depth := depth + 1
      if t == ")" || t == "]" then depth := depth - 1
      part := part.push t
  return (acc.push part.toList).toList

def comma (ts : Tokens) :=
  if ts.isEmpty then [] else (splitAtTop ts [","]).filter (· != [","])

end LambekLang
