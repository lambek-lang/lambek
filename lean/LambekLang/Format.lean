import LambekLang.Parser
namespace LambekLang
open Ast

private def join := String.intercalate ", "
private def showTy : Ty → String
  | .u64 => "U64" | .u32 => "U32" | .unit => "Unit"
  | .named x => x
  | .slice c => s!"Slice@{c}[U32]" | .idx p => s!"Idx[{p}]"

private def typed (x : String) (t : Ty) := x ++ ": " ++ showTy t

private def escapeString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | '\x00' => "\\0"
    | '\\' => "\\\\"
    | '"' => "\\\""
    | c => c.toString) ++ "\""

partial def showExpr (full : Bool) (e : Expr) (nested := false) : String :=
  match e with
  | .var x => x
  | .lit n => toString n
  | .str s => escapeString s
  | .call f args => f ++ "(" ++ join (args.map (showExpr full ·)) ++ ")"
  | .get p i => if full then s!"slice_get[U32]({p}, {i})" else s!"{p}[{i}]"
  | .bin op x y =>
    let s := s!"{showExpr full x true} {op} {showExpr full y true}"
    if nested then "(" ++ s ++ ")" else s

def memDecl (c x : String) : Tokens := [x,":","Mem@" ++ c,"[","Unique",";","U32","]"]
def ioDecl (x : String) : Tokens := [x,":","IoWait"]

private def capLeft (ts : Tokens) : Tokens :=
  (ts.splitOn "->").headD []

def fnMem (f : FnDecl) : String :=
  match (comma (capLeft f.rail.cap)).findSome? fun
    | x :: ":" :: head :: "[" :: _ => if head.startsWith "Mem@" then some x else none
    | _ => none with
  | some x => x
  | none => ""

def fnIo (f : FnDecl) : String :=
  match (comma (capLeft f.rail.cap)).findSome? fun
    | [x, ":", "IoWait"] => some x
    | _ => none with
  | some x => x
  | none => ""

private def tokens (ts : Tokens) : String := Id.run do
  let mut s := ""
  let mut prev := ""
  for t in ts do
    if !s.isEmpty && !t.startsWith "." && !["[","("].contains prev && ![",",":",";","[","]","(",")"].contains t then
      s := s ++ " "
    s := s ++ t
    prev := t
  return s

private def indent (n : Nat) := String.ofList (List.replicate (4*n) ' ')
private def parens (s : String) := "(" ++ s ++ ")"

private partial def ghostTy : GhostTy → String
  | .named x [] => x
  | .named x ts => x ++ "[" ++ join (ts.map ghostTy) ++ "]"
  | .prod a b => parens (ghostTy a ++ " * " ++ ghostTy b)
  | .arrow a b => parens (ghostTy a ++ " -> " ++ ghostTy b)

private partial def ghost (e : GhostExpr) (minPrec := 0) : String :=
  let sub := fun x => ghost x 0
  let wrap := fun p s => if p < minPrec then parens s else s
  match e with
  | .var x => x
  | .lit n => toString n
  | .result => "result"
  | .old x => "old" ++ parens (sub x)
  | .val c t => "val" ++ parens (join ((c :: t.toList).map sub))
  | .put x => "put" ++ parens (sub x)
  | .field x f => ghost x 10 ++ "." ++ f
  | .index x i => ghost x 10 ++ "[" ++ sub i ++ "]"
  | .app f xs => ghost f 10 ++ parens (join (xs.map sub))
  | .quot x => "[" ++ sub x ++ "]"
  | .unary op x => wrap 9 (op ++ ghost x 9)
  | .binary op x y =>
    let p := Ghost.precedence op
    let l := ghost x (if p <= 2 then p+1 else p)
    let r := ghost y (if p <= 2 then p else p+1)
    wrap p (l ++ " " ++ op ++ " " ++ r)
  | .quant all x t b =>
    wrap 0 ((if all then "forall " else "exists ") ++ x ++ ": " ++ ghostTy t ++ ", " ++ sub b)
  | .ite c a b => wrap 0 s!"if {sub c} then {sub a} else {sub b}"
  | .lam xs b => wrap 0 ("fn" ++ parens (join xs) ++ " => " ++ sub b)

private def labelText (h : Option String) := (h.map (· ++ ": ")).getD ""
private def contractText (n : Nat) (c : Contract) :=
  String.join (c.requires.map fun (h,e) => indent n ++ "requires " ++ labelText h ++ ghost e ++ "\n") ++
  String.join (c.ensures.map fun e => indent n ++ "ensures " ++ ghost e ++ "\n")

private def why : Justification → String
  | .exact e => ghost e
  | .auto => "auto" | .refl => "refl" | .decide => "decide"
  | .symm e => "symm" ++ parens (ghost e)
  | .unfold x => "unfold " ++ x
  | .ext e => "ext" ++ (e.map fun x => parens (ghost x)).getD ""
  | .rw rs => "rw [" ++ join (rs.map fun (rev,e) => (if rev then "<- " else "") ++ ghost e) ++ "]"

private partial def pat : Pattern → String
  | .lit n => toString n
  | .quot p => "[" ++ pat p ++ "]"
  | .ctor x [] => x
  | .ctor x ps => x ++ parens (join (ps.map pat))

private partial def proofText (n : Nat) (steps : List ProofStep) : String :=
  let pad := indent n
  let block := fun xs => "{\n" ++ proofText (n+1) xs ++ pad ++ "}"
  let arms := fun (xs : List (List Pattern × List ProofStep)) =>
    "{\n" ++ String.join (xs.map fun (ps,ss) =>
      pad ++ "case " ++ join (ps.map pat) ++ " =>\n" ++ proofText (n+1) ss) ++ pad ++ "}"
  String.join (steps.map fun s => pad ++ (match s with
    | .haveFact h e j => s!"have {h}: {ghost e} by {why j}"
    | .assert e => "assert " ++ ghost e
    | .assume x e => s!"assume {x}: {ghost e}"
    | .obtain xs e => s!"obtain {join xs} from {ghost e}"
    | .split l r => s!"split {block l} {block r}"
    | .showGoal e j => s!"show {ghost e} by {why j}"
    | .casesIf h e a b => s!"if {labelText h}{ghost e} {block a} else {block b}"
    | .cases es cs => "match " ++ join (es.map (ghost ·)) ++ " " ++ arms cs
    | .induction x ys cs => "induction " ++ x ++
        (if ys.isEmpty then "" else " generalizing " ++ join ys) ++ " " ++ arms cs
    | .calc lhs links =>
      "calc {\n" ++ String.join (links.zipIdx.map fun ((op,e,j),i) =>
        indent (n+1) ++ (if i == 0 then ghost lhs 10 ++ " " else "") ++
          s!"{op} {ghost e 10} by {why j}\n") ++ pad ++ "}") ++ "\n")

private def headerText (kind : String) (h : GhostHeader) :=
  (if h.isPublic then "pub " else "") ++ kind ++ " " ++ h.name ++
    (if h.typeParams.isEmpty then "" else "[" ++
      join (h.typeParams.map fun (x,t) => x ++ (t.map (": " ++ ·)).getD "") ++ "]")

private def arguments (ps : GhostParams) :=
  parens (join (ps.map fun (x,t) => x ++ ": " ++ ghostTy t))

private def specText : SpecDecl → String
  | .prop h ps large b =>
    headerText (if large then "spec large prop" else "spec prop") h ++ arguments ps ++ " : Prop := " ++ ghost b
  | .func h ps t b => headerText "spec func" h ++ arguments ps ++ " : " ++ ghostTy t ++ " := " ++ ghost b
  | .typeAlias h t => headerText "spec type" h ++ " := " ++ ghostTy t
  | .quot h t r eq => headerText "spec quot" h ++ " := " ++ ghostTy t ++ " / " ++ ghostTy r ++
    (eq.map fun e => " { proof equiv := " ++ ghost e ++ " }").getD ""
  | .proof h ps c b =>
    let body := match b with
      | .steps ss => proofText 1 ss
      | .external p sym => "    extern " ++ (if p == .lean then "lean" else "isabelle") ++ " \"" ++ sym ++ "\"\n"
    headerText "proof" h ++ arguments ps ++ " {\n" ++ contractText 1 c ++ body ++ "}"

private def annotation : Annotation → String
  | .invariant e => "invariant " ++ ghost e
  | .decreases e => "decreases " ++ ghost e
  | .unreachable .auto => "unreachable by auto"
  | .unreachable (.named x) => "unreachable by " ++ x

private def rails (cap : Tokens) (spec : List Annotation) :=
  (if cap.isEmpty then "" else "  # " ++ tokens cap) ++
  (if spec.isEmpty then "" else "  ## " ++ String.intercalate "; " (spec.map annotation))

partial def usesMem (m : Ast.Module) : Expr → Bool
  | .get .. => true
  | .bin _ a b => usesMem m a || usesMem m b
  | .call f args => m.funcs.any (fun g => g.name == f && g.region.isSome) || args.any (usesMem m)
  | _ => false

partial def usesIo (m : Ast.Module) : Expr → Bool
  | .bin _ a b => usesIo m a || usesIo m b
  | .call f args =>
    f == "write_stdout" || m.funcs.any (fun g => g.name == f && !(fnIo g).isEmpty) || args.any (usesIo m)
  | _ => false

private def joinComma : List Tokens → Tokens
  | [] => []
  | x :: rest => rest.foldl (fun acc y => acc ++ [","] ++ y) x

def capForm (m : Ast.Module) (owner region ioOwner : String) (c : Cmd) : Tokens :=
  let active := (if owner.isEmpty then [] else [[owner]]) ++ (if ioOwner.isEmpty then [] else [[ioOwner]])
  if active.isEmpty then [] else
  match c with
  | .loop _ =>
    let lhs := (if owner.isEmpty then [] else [if region.isEmpty then [owner] else memDecl region owner]) ++
               (if ioOwner.isEmpty then [] else [ioDecl ioOwner])
    joinComma lhs ++ ["="] ++ joinComma active
  | .next _ | .ret _ => joinComma active
  | .store _ _ rhs =>
    let used := (if owner.isEmpty then [] else [[owner]]) ++
                (if !ioOwner.isEmpty && usesIo m rhs then [[ioOwner]] else [])
    if used.isEmpty then [] else joinComma used ++ ["->"] ++ joinComma used
  | .bind _ e | .eval e | .test e | .narrow _ e _ =>
    let used := (if !owner.isEmpty && usesMem m e then [[owner]] else []) ++
                (if !ioOwner.isEmpty && usesIo m e then [[ioOwner]] else [])
    if used.isEmpty then [] else joinComma used ++ ["->"] ++ joinComma used
  | _ => []

def capShortForm (m : Ast.Module) (owner ioOwner : String) (c : Cmd) : Tokens :=
  let active := (if owner.isEmpty then [] else [[owner]]) ++ (if ioOwner.isEmpty then [] else [[ioOwner]])
  if active.isEmpty then [] else
  match c with
  | .loop _ | .next _ | .ret _ => joinComma active
  | .store _ _ rhs =>
    let used := (if owner.isEmpty then [] else [[owner]]) ++
                (if !ioOwner.isEmpty && usesIo m rhs then [[ioOwner]] else [])
    joinComma used
  | .bind _ e | .eval e | .test e | .narrow _ e _ =>
    let used := (if !owner.isEmpty && usesMem m e then [[owner]] else []) ++
                (if !ioOwner.isEmpty && usesIo m e then [[ioOwner]] else [])
    joinComma used
  | _ => []

private def rhsType (m : Ast.Module) (env : List (String × Ty)) : Expr → Ty
  | .bin _ a _ => rhsType m env a
  | .get .. | .call "U32" _ => .u32
  | .call "write_stdout" _ => .u64
  | .var x => (env.lookup x).getD .u64
  | .call f _ => ((m.funcs.find? (·.name == f)).map (·.result)).getD .u64
  | _ => .u64

private partial def bodyText (m : Ast.Module) (full : Bool) (depth : Nat) (region own ioOwn : String)
    (env : List (String × Ty)) (xs : List Stmt) : String := Id.run do
  let mut locals := env
  let mut owner := own
  let mut out := ""
  let fmt := fun e => showExpr full e
  for .node c r body in xs do
    if let .ghost spec := c then
      out := out ++ indent depth ++ "spec {\n" ++ contractText (depth+1) spec ++ indent depth ++ "}\n"
      continue
    let mut cap := if full then capForm m owner region ioOwn c else []
    let mut subOwner := owner
    let mut inner := locals
    let mut block := false
    let mut arm := false
    let head ← match c with
      | .bind (x,_) e => do
        let t := rhsType m locals e
        locals := (x,t) :: locals
        pure ((if full then typed x t else x) ++ " := " ++ fmt e)
      | .store p i e => pure s!"{p}[{i}] = {fmt e}"
      | .eval e@(.call "free_u32_buf" _) => do cap := r.cap; owner := ""; pure (fmt e)
      | .eval e => pure (fmt e)
      | .ret e => pure ("return" ++ (e.map (" " ++ fmt ·)).getD "")
      | .next args => pure ("continue(" ++ join (args.map fmt) ++ ")")
      | .loop args => do
        block := true
        let bs := args.map fun ((x,_),e) => (x,rhsType m locals e)
        inner := bs ++ locals
        let hdr := if full then join ((bs.zip args).map fun ((x,t),(_,e)) => typed x t ++ " = " ++ fmt e)
          else join (bs.map Prod.fst) ++ " := " ++ join (args.map (fmt ·.2))
        pure ("for " ++ hdr)
      | .narrow (i,_) cur p => do
        block := true
        inner := (i,.idx p) :: locals
        let b := if full then typed i (.idx p) else i
        pure s!"if Some({b}) := lt_idx({fmt cur}, {p})"
      | .test e => do block := true; pure ("if " ++ fmt e)
      | .otherwise => do block := true; pure "else"
      | .inspect e => do block := true; pure ("match " ++ fmt e)
      | .arm a => do
        arm := true
        cap := r.cap
        subOwner := cap.getLast?.getD owner
        pure ("case " ++ (a.map (fun p => s!"Some({p})")).getD "None" ++ " =>")
      | .ghost _ => pure ""
    let pad := indent (if arm then depth-1 else depth)
    out := (if c == .otherwise then (out.dropEnd 1).toString ++ " " else out ++ pad) ++ head ++
      (if block then " {" else "") ++ rails cap r.spec ++ "\n"
    if block || arm then
      out := out ++ bodyText m full (if arm then depth else depth+1) region subOwner ioOwn inner body
    if block then out := out ++ pad ++ "}\n"
  return out

private def render (m : Ast.Module) (full : Bool) : String := Id.run do
  let mut out := "package " ++ m.pkg ++ "\n"
  if !m.specs.isEmpty then out := out ++ "\n" ++ String.intercalate "\n" (m.specs.map specText) ++ "\n"
  for f in m.funcs do
    let c := f.region.getD ""
    let memOwn := fnMem f
    let ioOwn := fnIo f
    let caps := joinComma ((if c.isEmpty then [] else [memDecl c memOwn]) ++
                           (if ioOwn.isEmpty then [] else [ioDecl ioOwn]))
    let args := join (f.params.zipIdx.map fun ((x,t),i) =>
      if !full && (f.params[i+1]?).any (·.2 == t) then x else typed x t)
    out := out ++ "\n" ++ (if f.publicFn then "pub " else "") ++ "func " ++ f.name ++
      (if c.isEmpty then "" else "['" ++ c ++ "]") ++ "(" ++ args ++ ")" ++
      (if f.results.isEmpty then "" else " -> " ++ join (f.results.map showTy)) ++ " {" ++
      rails (if full && !caps.isEmpty then caps ++ ["->"] ++ caps else caps) f.rail.spec ++ "\n" ++
      bodyText m full 1 c memOwn ioOwn f.params f.body ++ "}\n"
  return out

def formatExpand (m : Ast.Module) := render m true
def formatClean (m : Ast.Module) := render m false
end LambekLang
