import LambekLang.Parser
namespace LambekLang
open Ast

private def join := String.intercalate ", "
private def tokens (ts : Tokens) : String := Id.run do
  let mut s := ""
  let mut prev := ""
  for t in ts do
    if !s.isEmpty && !t.startsWith "." && !["[", "(", "..", "+"].contains prev && !["+", ",", ":", ";", "[", "]", "(", ")"].contains t then
      s := s ++ " "
    s := s ++ t
    prev := t
  return s

private def brackets (xs : List String) := if xs.isEmpty then "" else "[" ++ join xs ++ "]"

private partial def showTy : Ty → String
  | .u8 => "U8" | .u16 => "U16" | .u32 => "U32" | .u64 => "U64"
  | .bool => "Bool" | .unit => "Unit"
  | .named x => x
  | .applied h args => h ++ "[" ++ tokens args ++ "]"
  | .slice c elem => s!"Slice@{c}[{showTy elem}]"
  | .idx p => s!"Index[{p}]"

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
  | .boolLit b => if b then "true" else "false"
  | .str s => escapeString s
  | .call f args => f ++ "(" ++ join (args.map (showExpr full ·)) ++ ")"
  | .op f is args zs ws =>
    f ++ brackets (is.map tokens) ++
      (if f == "static_ptr" && args.isEmpty then "" else "(" ++ join (args.map (showExpr full ·)) ++ ")") ++
      (if zs.isEmpty then "" else " zero(" ++ join (zs.map (showExpr full ·)) ++ ")") ++
      (if ws.isEmpty then "" else " wits" ++ brackets (ws.map tokens))
  | .get p i => if full then s!"slice_get[U32]({p}, {i})" else s!"{p}[{i}]"
  | .unary op x => op ++ showExpr full x true
  | .bin op x y =>
    let s := s!"{showExpr full x true} {op} {showExpr full y true}"
    if nested then "(" ++ s ++ ")" else s

def memDecl (c x : String) (elem := "U32") : Tokens := [x, ":", "Memory@" ++ c, "[", "Unique", ";", elem, "]"]
def ioDecl (x : String) : Tokens := [x, ":", "IoWait"]

private def capLeft (ts : Tokens) : Tokens :=
  (ts.splitOn "->").headD []

def fnMem (f : FnDecl) : String :=
  match (comma (capLeft f.rail.cap)).findSome? fun
    | x :: ":" :: head :: "[" :: _ => if head.startsWith "Memory@" then some x else none
    | _ => none with
  | some x => x
  | none => ""

def fnIo (f : FnDecl) : String :=
  match (comma (capLeft f.rail.cap)).findSome? fun
    | [x, ":", "IoWait"] => some x
    | _ => none with
  | some x => x
  | none => ""

private def indent (n : Nat) := String.ofList (List.replicate (4*n) ' ')
private def parens (s : String) := "(" ++ s ++ ")"

private partial def ghostTy : GhostTy → String
  | .named x [] => x
  | .named x ts => x ++ "[" ++ join (ts.map ghostTy) ++ "]"
  | .prod a b => parens (ghostTy a ++ " * " ++ ghostTy b)
  | .arrow a b => parens (ghostTy a ++ " -> " ++ ghostTy b)

private partial def pat : Pattern → String
  | .lit n => toString n
  | .quot p => "[" ++ pat p ++ "]"
  | .ctor x [] => x
  | .ctor x ps => x ++ parens (join (ps.map pat))

private partial def ghost (e : GhostExpr) (minPrec := 0) : String :=
  let sub := fun x => ghost x 0
  let wrap := fun p s => if p < minPrec then parens s else s
  match e with
  | .var x => x
  | .lit n => toString n
  | .result => "result"
  | .old x => "old" ++ parens (sub x)
  | .val c t => "value" ++ parens (join ((c :: t.toList).map sub))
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
    wrap 0 ((if all then "forall (" else "exists (") ++ x ++ ": " ++ ghostTy t ++ ") " ++ sub b)
  | .ite c a b => wrap 0 s!"if {sub c} then {sub a} else {sub b}"
  | .lam xs b => wrap 0 (parens (join xs) ++ " => " ++ sub b)
  | .cases scrut arms =>
    let body := String.intercalate " " (arms.map fun (p, b) => s!"case {pat p} => {sub b}")
    wrap 0 s!"match {sub scrut} \{ {body} }"

private def labelText (h : Option String) := (h.map (· ++ ": ")).getD ""

private def why : Justification → String
  | .exact e => ghost e
  | .auto => "auto" | .refl => "reflexivity" | .decide => "decide"
  | .symm e => "symmetry" ++ parens (ghost e)
  | .unfold x => "unfold " ++ x
  | .ext e => "extensionality" ++ (e.map fun x => parens (ghost x)).getD ""
  | .rw rs => "rewrite [" ++ join (rs.map fun (rev, e) => (if rev then "<- " else "") ++ ghost e) ++ "]"

private def prefixGhost (lines : List String) : String :=
  String.join (lines.map fun l => "## " ++ l ++ "\n")

private partial def proofLines (n : Nat) (steps : List ProofStep) : List String :=
  let pad := indent n
  let block := fun xs => ["{"] ++ proofLines (n+1) xs ++ [pad ++ "}"]
  let arms := fun (xs : List (List Pattern × List ProofStep)) =>
    ["{"] ++ (xs.flatMap fun (ps, ss) =>
      [pad ++ "case " ++ join (ps.map pat) ++ " =>"] ++ proofLines (n+1) ss) ++ [pad ++ "}"]
  steps.flatMap fun s =>
    match s with
    | .haveFact h e j => [pad ++ s!"have {h}: {ghost e} by {why j}"]
    | .assert e => [pad ++ "assert " ++ ghost e]
    | .assume x e => [pad ++ s!"assume {x}: {ghost e}"]
    | .obtain xs e => [pad ++ s!"obtain {join xs} from {ghost e}"]
    | .split l r =>
      let ls := block l
      let rs := block r
      [pad ++ "split " ++ ls.headD "{"] ++ (ls.drop 1).dropLast ++ [pad ++ "} " ++ rs.headD "{"] ++ rs.drop 1
    | .showGoal e j => [pad ++ s!"show {ghost e} by {why j}"]
    | .casesIf h e a b =>
      let ys := block a
      let ns := block b
      [pad ++ s!"if {labelText h}{ghost e} " ++ ys.headD "{"] ++
        (ys.drop 1).dropLast ++
        [pad ++ "} else " ++ ns.headD "{"] ++ ns.drop 1
    | .cases es cs =>
      let body := arms cs
      [pad ++ "match " ++ join (es.map (ghost ·)) ++ " " ++ body.headD "{"] ++ body.drop 1
    | .induction x ys cs =>
      let body := arms cs
      let hdr := "induction " ++ x ++ (if ys.isEmpty then "" else " generalizing " ++ join ys)
      [pad ++ hdr ++ " " ++ body.headD "{"] ++ body.drop 1
    | .calc lhs links =>
      [pad ++ "chain {"] ++
      (links.zipIdx.map fun ((op, e, j), i) =>
        indent (n+1) ++ (if i == 0 then ghost lhs 10 ++ " " else "") ++
          s!"{op} {ghost e 10} by {why j}") ++
      [pad ++ "}"]

private def headerText (kind : String) (h : GhostHeader) :=
  (if h.isPublic then "pub " else "") ++ kind ++ " " ++ h.name ++
    (if h.typeParams.isEmpty then "" else "[" ++
      join (h.typeParams.map fun (x, t) => x ++ (t.map (": " ++ ·)).getD "") ++ "]")

private def arguments (ps : GhostParams) :=
  if ps.isEmpty then "" else parens (join (ps.map fun (x, t) => x ++ ": " ++ ghostTy t))

private def specText : SpecDecl → String
  | .inductiveDecl h cs =>
    let items := cs.map fun (c, fs) =>
      indent 1 ++ c ++ (if fs.isEmpty then "" else parens (join (fs.map ghostTy)))
    prefixGhost ([headerText "inductive" h ++ " {"] ++ items ++ ["}"])
  | .typeAlias h large t =>
    prefixGhost [headerText "def" h ++ (if large then ": LargeType" else ": Type") ++ " := " ++ ghostTy t]
  | .quot h base rel eq =>
    let eqLines := match eq with
      | .bundle n => [indent 1 ++ "equivalence " ++ n]
      | .laws r s t => [indent 1 ++ "reflexive " ++ r, indent 1 ++ "symmetric " ++ s, indent 1 ++ "transitive " ++ t]
    prefixGhost ([headerText "quotient" h ++ " := " ++ ghostTy base ++ " by " ++ ghostTy rel ++ " {"] ++ eqLines ++ ["}"])
  | .subobj h large base pred witness =>
    let head := headerText "subobject" h ++ (if large then ": LargeType" else ": Type") ++
      " := " ++ ghostTy base ++ " where " ++ ghost pred
    prefixGhost (match witness with
      | none => [head]
      | some n => [head ++ " {", indent 1 ++ "witness " ++ n, "}"])
  | .prop h ps large b =>
    prefixGhost [headerText "def" h ++ arguments ps ++
      (if large then ": LargeProposition" else ": Proposition") ++ " := " ++ ghost b]
  | .func h ps t b =>
    prefixGhost [headerText "def" h ++ arguments ps ++ ": " ++ ghostTy t ++ " := " ++ ghost b]
  | .proof h ps c b =>
    let reqs := c.requires.map fun (l, e) => indent 1 ++ "requires " ++ labelText l ++ ghost e
    let enss := c.ensures.map fun e => indent 1 ++ "ensures " ++ ghost e
    let body := match b with
      | .steps ss => proofLines 1 ss
      | .external p sym => [indent 1 ++ "extern " ++ (if p == .lean then "lean" else "isabelle") ++ " \"" ++ sym ++ "\""]
    prefixGhost ([headerText "theorem" h ++ arguments ps] ++ reqs ++ enss ++ ["{"] ++ body ++ ["}"])

private def annotation : Annotation → String
  | .requires h e => "requires " ++ labelText h ++ ghost e
  | .ensures e => "ensures " ++ ghost e
  | .invariant e => "invariant " ++ ghost e
  | .decreases e => "decreases " ++ ghost e
  | .unreachable .auto => "unreachable by auto"
  | .unreachable (.proof e) => "unreachable by " ++ ghost e

private def capRail (cap : Tokens) :=
  if cap.isEmpty then "" else "  # " ++ tokens cap

private def stackedSpec (depth : Nat) (spec : List Annotation) : String :=
  String.join (spec.map fun a => indent depth ++ "## " ++ annotation a ++ "\n")

partial def usesMem (m : Ast.Module) : Expr → Bool
  | .get .. => true
  | .unary _ a => usesMem m a
  | .bin _ a b => usesMem m a || usesMem m b
  | .call f args => m.funcs.any (fun g => g.name == f && g.region.isSome) || args.any (usesMem m)
  | _ => false

partial def usesIo (m : Ast.Module) : Expr → Bool
  | .unary _ a => usesIo m a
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
  | .bind _ e | .eval e | .test e | .inspect e =>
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
  | .bind _ e | .eval e | .test e | .inspect e =>
    let used := (if !owner.isEmpty && usesMem m e then [[owner]] else []) ++
                (if !ioOwner.isEmpty && usesIo m e then [[ioOwner]] else [])
    joinComma used
  | _ => []

private def rhsType (m : Ast.Module) (env : List (String × Ty)) : Expr → Ty
  | .boolLit _ => .bool
  | .unary "!" _ => .bool
  | .bin op a _ =>
    if ["==", "!=", "<", "<=", ">", ">="].contains op then .bool else rhsType m env a
  | .get .. | .call "U32" _ => .u32
  | .call "U8" _ => .u8
  | .call "U16" _ => .u16
  | .call "write_stdout" _ => .u64
  | .var x => (env.lookup x).getD .u64
  | .call f _ => ((m.funcs.find? (·.name == f)).map (·.result)).getD .u64
  | _ => .u64

private def fieldsText (fs : Fields) := parens (join (fs.map fun (x,t) => typed x t))
private def quantText (q : Quant) := brackets (q.map fun (x,t) => x ++ ": " ++ t)
private def tupleText (xs : List String) := if xs.length == 1 then join xs else parens (join xs)
private def sigText (s : Signature) :=
  s.name ++ quantText s.quant ++ fieldsText s.params ++ " -> " ++ tupleText (s.results.map showTy)

private def tables (m : Ast.Module) : String := Id.run do
  let mut out := ""
  for s in m.sigs do out := out ++ "\nsig " ++ sigText s ++ capRail s.caps ++ "\n"
  for p in m.packs do
    out := out ++ "\n" ++ (if p.copy then "copy " else "") ++ "pack " ++ p.name ++ quantText p.pools ++
      s!" by {tokens p.disc} slots {p.slots}" ++ (if p.send then "" else " nosend") ++
      (if p.sync then "" else " nosync") ++ " {\n"
    for a in p.arms do
      out := out ++ indent 1 ++ a.name ++ quantText a.quant ++ fieldsText a.vals ++
        (if a.zero.isEmpty then "" else " zero" ++ fieldsText a.zero) ++ capRail a.caps ++ "\n"
    out := out ++ "}\n"
  for d in m.layouts do
    let disc := match d.disc with
      | ["unit"] => ""
      | ts => " by " ++ tokens ts
    out := out ++ "\nlayout " ++ d.name ++ quantText d.pools ++ s!" align {d.align} size {d.size}" ++
      disc ++ " {\n"
    for a in d.arms do
      let fs := a.fields.map fun (x,n,t) => s!"{x}: {showTy t} at {n}"
      if d.disc == ["unit"] then
        for f in fs do out := out ++ indent 1 ++ f ++ ",\n"
      else
        out := out ++ indent 1 ++ s!"{a.name} = {a.tag} " ++ "{" ++
          (if fs.isEmpty then "" else " " ++ join fs ++ " ") ++ "}\n"
    out := out ++ "}\n"
  for d in m.statics do
    out := out ++ s!"\nstatic {d.name} align {d.align} : {showTy d.elem} = bytes " ++ escapeString d.hex ++
      (if d.relocs.isEmpty then "" else " relocs " ++ parens (join (d.relocs.map tokens))) ++ "\n"
  for d in m.externs do
    out := out ++ "\nextern " ++ escapeString d.cc ++ " fn " ++ sigText d.sig ++
      (if d.stack == 0 then "" else s!" stack {d.stack}") ++ capRail d.sig.caps ++ "\n"
  return out

private def bindingText (b : Binding) := (b.2.map (typed b.1)).getD b.1

private partial def bodyText (m : Ast.Module) (full dataMode : Bool) (depth : Nat) (region own ioOwn : String)
    (env : List (String × Ty)) (xs : List Stmt) (indexOwner : Option String := none) : String := Id.run do
  let mut locals := env
  let mut owner := own
  let mut out := ""
  let fmt := fun e => showExpr full e
  for .node c r body in xs do
    let mut cap := if dataMode then r.cap else if full then capForm m owner region ioOwn c else []
    let mut subOwner := owner
    let mut inner := locals
    let mut block := false
    let mut arm := false
    let head ← match c with
      | .bind bs e => do
        match dataMode,bs with
        | false,[(x,explicitTy)] =>
          let t := explicitTy.getD (rhsType m locals e)
          locals := (x, t) :: locals
          pure ((if full then typed x t else x) ++ " := " ++ fmt e)
        | _,_ => pure (tupleText (bs.map bindingText) ++ " := " ++ fmt e)
      | .store p i e => pure s!"{p}[{i}] = {fmt e}"
      | .eval e@(.call "free_u32_buf" _) => do cap := r.cap; owner := ""; pure (fmt e)
      | .eval e => pure (fmt e)
      | .ret es => pure ("return" ++ if es.isEmpty then "" else " " ++ tupleText (es.map fmt))
      | .next args => pure ("continue(" ++ join (args.map fun (x,e) => x ++ " := " ++ fmt e) ++ ")")
      | .loop args => do
        block := true
        let bs := args.map fun ((x, explicitTy), e) => (x, explicitTy.getD (rhsType m locals e))
        inner := bs ++ locals
        let hdr := join ((bs.zip args).map fun ((x, t), (_, e)) =>
          (if full then typed x t else x) ++ " := " ++ fmt e)
        pure ("for " ++ hdr)
      | .test e => do block := true; pure ("if " ++ fmt e)
      | .otherwise => do block := true; pure "else"
      | .inspect e => do block := true; pure ("match " ++ fmt e)
      | .arm label ns bs => do
        arm := true
        cap := r.cap
        subOwner := cap.getLast?.getD owner
        let bs := match indexOwner, label, bs with
          | some p, "Some", [(i,_)] => [(i, if full then some (Ty.idx p) else none)]
          | _, _, _ => bs
        pure ("case " ++ label ++ brackets ns ++
          (if bs.isEmpty then "" else parens (join (bs.map bindingText))) ++ " =>")
    let pad := indent (if arm then depth-1 else depth)
    let inlineSpec := if !block && !r.spec.isEmpty then "  ## " ++ String.intercalate "; " (r.spec.map annotation) else ""
    out := (if c == .otherwise then (out.dropEnd 1).toString ++ " " else out ++ pad) ++ head ++
      (if block then " {" else "") ++ capRail cap ++ inlineSpec ++ "\n"
    if block && !r.spec.isEmpty then
      out := out ++ stackedSpec (depth + 1) r.spec
    if block || arm then
      let nextOwner := match c with
        | .inspect (.call "check_index" [_, .var p]) => some p
        | _ => none
      out := out ++ bodyText m full dataMode (if arm then depth else depth+1) region subOwner ioOwn inner body nextOwner
    if block then out := out ++ pad ++ "}\n"
  return out

private def render (m : Ast.Module) (full : Bool) : String := Id.run do
  let mut out := "package " ++ m.pkg ++ "\n"
  if !m.specs.isEmpty then out := out ++ "\n" ++ String.intercalate "\n" (m.specs.map specText)
  out := out ++ tables m
  let dataMode := m.isData
  for f in m.funcs do
    let regs := f.effectiveRegions
    let c := regs.headD ""
    let memOwn := fnMem f
    let ioOwn := fnIo f
    let caps := joinComma ((if c.isEmpty then [] else [memDecl c memOwn]) ++
                           (if ioOwn.isEmpty then [] else [ioDecl ioOwn]))
    let regText := if !f.quant.isEmpty then quantText f.quant else if full && !regs.isEmpty then
        "[" ++ join (regs.map (· ++ ": Region")) ++ "]"
      else ""
    let args := join (f.params.map fun (x, t) => typed x t)
    out := out ++ "\n" ++ (if f.publicFn then "pub " else "") ++ "fn " ++ f.name ++
      regText ++ "(" ++ args ++ ")" ++
      (if f.results.isEmpty then "" else " -> " ++ tupleText (f.results.map showTy)) ++
      (if f.rail.spec.isEmpty then " {" else "") ++
      capRail (if dataMode then f.rail.cap else if full && !caps.isEmpty then caps ++ ["->"] ++ caps else caps) ++ "\n" ++
      (if f.rail.spec.isEmpty then "" else stackedSpec 1 f.rail.spec ++ "{\n") ++
      bodyText m full dataMode 1 c memOwn ioOwn f.params f.body ++ "}\n"
  return out

def formatExpand (m : Ast.Module) := render m true
def formatClean (m : Ast.Module) := render m false
end LambekLang
