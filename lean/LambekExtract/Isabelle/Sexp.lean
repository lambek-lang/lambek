namespace LambekExtract.Isabelle

inductive Sexp where
  | atom (a : String)
  | str (s : String)
  | int (i : Int)
  | list (xs : List Sexp)
deriving BEq, Repr, Inhabited

namespace Sexp

private inductive Mode where
  | normal | quoted | escape
deriving BEq

private structure Parser where
  line : Nat := 1
  col : Nat := 1
  mode : Mode := .normal
  token : String := ""
  rev : List Sexp := []
  frames : List (Nat × Nat × List Sexp) := []

private def Parser.flush (p : Parser) : Parser :=
  if p.token.isEmpty then p else
  let value := match p.token.toInt? with
    | some n => int n
    | none => atom p.token
  { p with token := "", rev := value :: p.rev }

private def Parser.step (p : Parser) (c : Char) : Except String Parser := do
  if c.toNat > 127 then throw "non-ASCII character"
  match p.mode with
  | .escape =>
    let e ← match c with
      | '\\' | '"' => pure c
      | 'n' => pure '\n'
      | 'r' => pure '\r'
      | 't' => pure '\t'
      | _ => throw "invalid string escape"
    return { p with token := p.token.push e, mode := .quoted }
  | .quoted =>
    if c == '\\' then return { p with mode := .escape }
    if c == '"' then return { p with token := "", mode := .normal, rev := str p.token :: p.rev }
    if c.toNat < 32 || c.toNat == 127 then throw "unescaped control character"
    return { p with token := p.token.push c }
  | .normal =>
    if c.isWhitespace then return p.flush
    if c.toNat < 32 || c.toNat == 127 then throw "invalid control character"
    match c with
    | '(' => return { p with token := "", rev := [], frames := (p.line,p.col,p.flush.rev) :: p.frames }
    | ')' =>
      let (_,_,outer) :: fs := p.frames | throw "unexpected ')'"
      return { p with token := "", frames := fs, rev := list p.flush.rev.reverse :: outer }
    | '"' => return { p.flush with mode := .quoted }
    | _ => return { p with token := p.token.push c }

/-- One pass over the characters. Parentheses use an explicit stack of reversed siblings. -/
def parse (src : String) : Except String Sexp := do
  let mut p : Parser := {}
  for c in src.toList do
    let q ← (p.step c).mapError fun msg => s!"{p.line}:{p.col}: {msg}"
    p := if c == '\n' then { q with line := q.line + 1, col := 1 } else { q with col := q.col + 1 }
  if p.mode != .normal then throw s!"{p.line}:{p.col}: unterminated string or escape"
  if let (l,c,_) :: _ := p.frames then throw s!"{l}:{c}: unclosed '('"
  let [x] := p.flush.rev | throw s!"{p.line}:{p.col}: expected exactly one expression"
  return x

end Sexp
end LambekExtract.Isabelle
