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
  ghost : Bool := false
  runtime : String := ""
  noSpec : String := ""
deriving Inhabited

private def wordChar (ghost : Bool) (c : Char) :=
  c.isAlphanum || "_@'".toList.contains c || (!ghost && c == '.')

/-- Stop at a change between runtime and ghost syntax, even if a function
    and its contract share a line. Only runtime spans survive erasure. -/
private def scan (s : String) (depth : Nat) (more : Bool) : Result (Line × Nat × String) := do
  let cs := s.toList.toArray
  let mut parts : Array (Array String) := #[#[], #[], #[]]
  let mut ghost := more || depth > 0
  let mut level := depth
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
    if pair == "//" then break
    if c.isWhitespace then continue
    if c == '#' then
      if ghost then throw "rail inside specification"
      if !stack.isEmpty then throw "unbalanced delimiters before rail"
      let next := if pair == "##" then 2 else 1
      if k >= next || (k == 1 && parts[1]!.isEmpty) then throw "misplaced rail"
      let before := (s.take j).toString.trimAsciiEnd.toString
      if k == 0 then runtime := before
      if next == 2 then noSpec := before; i := i + 1
      k := next
      continue
    let logic := ghost || k == 2
    if c == '"' then
      while i < cs.size && cs[i]! != '"' do
        i := i + (if cs[i]! == '\\' then 2 else 1)
      if i >= cs.size then throw "unterminated string"
      i := i + 1
    else if wordChar logic c then
      while i < cs.size && wordChar logic cs[i]! do i := i + 1
    else if pair == "<-" && cs[i+1]? == some '>' then i := i + 2
    else if [":=", "<-", "->", "=>", "==", "!=", "<=", ">=", "<<", ">>", "&&", "||"].contains pair then
      i := i + 1
    else if ghost then pure () -- Delimiters can span lines. The grammar checks matching pairs.
    else if c == '(' || c == '[' then stack := (if c == '(' then ')' else ']') :: stack
    else if c == ')' || c == ']' then
      if stack.head? != some c then throw "mismatched delimiter"
      stack := stack.drop 1
    else if c == '{' || c == '}' then
      if k != 0 || !stack.isEmpty then throw "brace must precede rails"
    let tok := String.ofList (cs.extract j i).toList
    if !ghost && k == 0 && tok == "spec" && parts[0]!.back? == some "{" then
      let before := (s.take j).toString
      return ({ code := parts[0]!.toList, runtime := before, noSpec := before },0,(s.drop j).toString)
    if k == 0 && (tok == "proof" || tok == "spec") && (parts[0]!.isEmpty || parts[0]! == #["pub"]) then
      ghost := true
    parts := parts.modify k (·.push tok)
    if ghost && tok == "{" then level := level + 1
    if ghost && tok == "}" then
      if level == 0 then throw "unmatched ghost brace"
      level := level - 1
      if level == 0 then
        return ({ code := parts[0]!.toList, ghost := true },0,(s.drop i).toString)
  if !stack.isEmpty then throw "unclosed delimiter"
  if k > 0 && parts[k]!.isEmpty then throw "empty rail"
  let code := parts[0]!.toList
  if code.head? == some "case" && k > 0 && code.getLast? != some "=>" then
    throw "railed case body must start on next line"
  return ({ code, rail := ⟨parts[1]!.toList, parts[2]!.toList⟩, ghost, runtime, noSpec },level,"")

/-- Collapse a braced declaration into one ghost row. Only the first physical
    line of an unbraced definition may request one continuation line. -/
def lex (src : String) : Result (List Line) := do
  let mut out := #[]
  let mut depth := 0
  let mut more := false
  let mut pending := #[]
  for (s, n) in (src.splitOn "\n").zipIdx do
    let mut rest := s
    repeat
      let continued := more || depth > 0
      let (l,d,next) ← (scan rest depth more).mapError fun e => s!"line {n+1}: {e}"
      depth := d
      more := !continued && l.ghost && depth == 0 && l.code.getLast? == some ":="
      if l.ghost then
        pending := pending ++ l.code.toArray
        if !more && depth == 0 then
          out := out.push { code := pending.toList, ghost := true }
          pending := #[]
      else out := out.push l
      if next.isEmpty then break
      rest := next
  if depth != 0 || more then throw "unfinished specification"
  return out.toList

private def erase (s : String) (caps : Bool) : String :=
  match lex s with
  | .error _ => s
  | .ok ls => String.intercalate "\n" (ls.filterMap fun l =>
      if l.ghost then none else some (if caps then l.runtime else l.noSpec))

def eraseSpec (s : String) := erase s false
def eraseCap (s : String) := erase s true

/-- Split inline blocks at structural delimiters. Only the last fragment owns the rails. -/
def rows (ls : List Line) : Result (List Line) := do
  let mut out : Array Line := #[]
  for l in ls do
    if l.ghost then out := out.push l; continue
    let start := out.size
    let mut part := #[]
    for t in l.code do
      if t == "}" && !part.isEmpty then
        out := out.push { code := part.toList }
        part := #[]
      part := part.push t
      if ["{","}","=>"].contains t then
        out := out.push { code := part.toList }
        part := #[]
    if !part.isEmpty then out := out.push { code := part.toList }
    if l.rail != {} then
      let some prev := out.back? | throw "orphan rail"
      if start == out.size then
        unless prev.code.getLast? == some "{" && !prev.ghost do throw "rail must follow a block opener"
        if !l.rail.cap.isEmpty && prev.rail != {} then throw "misplaced capability rail"
      let rail := RailTokens.mk (prev.rail.cap ++ l.rail.cap) (prev.rail.spec ++ l.rail.spec)
      out := out.modify (out.size-1) fun x => { x with rail }
  return out.toList

def ident (s : String) : Result String := do
  unless s.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    s.toList.all (fun c => c.isAlphanum || c == '_') do throw s!"expected identifier, got {s}"
  return s

/- A cursor over one ghost declaration or annotation. -/
namespace Ghost
abbrev P := StateT Tokens Result

def run (p : P α) (ts : Tokens) : Result α := do
  let (a,rest) ← p.run ts
  unless rest.isEmpty do throw s!"unexpected tokens {rest}"
  return a

def peek : P String := do return (← get).headD ""
def pop : P String := do
  let x :: xs ← get | throw "unexpected end of specification"
  set xs
  return x
def eat (t : String) : P Bool := do
  if (← peek) != t then return false
  discard pop
  return true
def need (t : String) : P Unit := do
  unless ← eat t do throw s!"expected {t}, got {← peek}"
def name : P String := do liftM (ident (← pop))
def label : P (Option String) := do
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
    return (a,t)

def quotedSymbol : P String := do
  let sym ← pop
  unless sym.startsWith "\"" && sym.endsWith "\"" do throw "expected quoted symbol"
  return ((sym.drop 1).dropEnd 1).toString

def definitionBody (p : P α) : P α := do
  if ← eat ":=" then return ← p
  between "{" "}" p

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
