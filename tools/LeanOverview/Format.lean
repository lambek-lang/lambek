import Lean
import LeanOverview.Env

namespace LeanOverview
open Lean Meta PrettyPrinter

def ppOpts : Options :=
  Options.empty
    |>.setBool `pp.proofs false
    |>.setBool `pp.unicode.fun true
    |>.setBool `pp.explicit false
    |>.setBool `pp.universes false
    |>.setBool `pp.fieldNotation true

/-- Format a declaration name, stripping a common root prefix when present. -/
def shortName (rootPrefix : Name) (n : Name) : String :=
  let s := n.toString
  if rootPrefix.isAnonymous then s
  else
    let pref := rootPrefix.toString ++ "."
    if s.startsWith pref then (s.drop pref.length).toString else s

/-- Format a concise source location tag, e.g. `PCM.lean:L349-L355`. -/
def formatLoc (srcPath : Option System.FilePath) (modName : Name) (lr : Option (Nat × Nat)) : String :=
  let fileLabel := match srcPath with
    | some p => p.fileName.getD (modName.toString ++ ".lean")
    | none   => modName.toString
  match lr with
  | some (s, e) => if s == e then s!"{fileLabel}:L{s}" else s!"{fileLabel}:L{s}-L{e}"
  | none        => fileLabel

private def countLeadingSpaces (s : String) : Nat :=
  s.toList.takeWhile (· == ' ') |>.length

/-- Clean and dedent multi-line docstring text without truncating its content. -/
def dedentDocLines (s : String) : List String :=
  let raw := s.splitOn "\n" |>.map (fun l => l.trimAsciiEnd.toString)
  let trimmedFront := raw.dropWhile (·.trimAscii.toString.isEmpty)
  let trimmed := (trimmedFront.reverse.dropWhile (·.trimAscii.toString.isEmpty)).reverse
  match trimmed with
  | [] => []
  | [one] => [one.trimAscii.toString]
  | first :: rest =>
    let nonEmptyRest := rest.filter (fun l => !l.trimAscii.toString.isEmpty)
    let minIndent := nonEmptyRest.foldl (init := 1000000) fun acc l =>
      min acc (countLeadingSpaces l)
    let shift := if minIndent == 1000000 then 0 else minIndent
    let cleanFirst := first.trimAscii.toString
    let cleanRest := rest.map fun l =>
      if l.trimAscii.toString.isEmpty then ""
      else (l.drop shift).toString
    cleanFirst :: cleanRest

/-- Render a full Lean docstring (`/-- ... -/`) without truncation, indented by `indent`. -/
def formatDocComment (doc : String) (indent : String := "") : String :=
  let lines := dedentDocLines doc
  match lines with
  | [] => ""
  | [single] =>
    if single.length + indent.length + 7 <= 105 && !(hasSubstr single "-/") then
      s!"{indent}/-- {single} -/"
    else
      s!"{indent}/--\n{indent}{single}\n{indent}-/"
  | _ =>
    let body := "\n".intercalate (lines.map fun l => if l.isEmpty then "" else indent ++ l)
    s!"{indent}/--\n{body}\n{indent}-/"

/-- Normalize Markdown heading levels inside a `/-! ... -/` section docstring so they nest
cleanly beneath the surrounding page heading (`minLevel = 3` under `## Types`, or `2` in
`--source-order` mode). -/
def normalizeSectionDoc (doc : String) (minLevel : Nat := 3) : String :=
  let lines := dedentDocLines doc
  let rec go (inFence : Bool) : List String → List String
    | [] => []
    | l :: rest =>
      let tr := l.trimAscii.toString
      if tr.startsWith "```" then
        l :: go (!inFence) rest
      else if inFence then
        l :: go inFence rest
      else
        let hashes := l.toList.takeWhile (· == '#') |>.length
        let after := (l.drop hashes).toString
        if 1 <= hashes && hashes <= 6 && after.startsWith " " then
          let newLvl :=
            if hashes <= 2 then minLevel
            else min (minLevel + (hashes - 2)) 6
          let prefixHashes := String.ofList (List.replicate newLvl '#')
          (prefixHashes ++ after) :: go inFence rest
        else
          l :: go inFence rest
  "\n".intercalate (go false lines)

/-- Read a line range (1-based, inclusive) from a `.lean` source file. `maxLines = 0` means unlimited. -/
def readSourceSnippet (path : System.FilePath) (startLine endLine : Nat) (maxLines : Nat := 45) : IO (Option String) := do
  if !(← path.pathExists) then return none
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n" |>.toArray
  if startLine == 0 || startLine > lines.size then return none
  let lo := startLine - 1
  let hi := min lines.size (max startLine endLine)
  let total := hi - lo
  let takeN := if maxLines == 0 then total else min total maxLines
  let slice := lines.extract lo (lo + takeN)
  let body := "\n".intercalate slice.toList
  if maxLines > 0 && total > maxLines then
    return some (body ++ s!"\n  -- ... ({total - maxLines} more lines)")
  else
    return some body

/-- Strip a leading `/-- ... -/` block from source lines when `--no-doc` is requested. -/
private def stripLeadingDocBlock (lines : List String) : List String :=
  let trimmed := lines.dropWhile (·.trimAscii.toString.isEmpty)
  match trimmed with
  | [] => []
  | first :: rest =>
    if first.trimAscii.toString.startsWith "/--" then
      if hasSubstr first "-/" then
        rest.dropWhile (·.trimAscii.toString.isEmpty)
      else
        let rec dropUntilClose : List String → List String
          | [] => []
          | l :: ls =>
            if hasSubstr l "-/" then ls.dropWhile (·.trimAscii.toString.isEmpty)
            else dropUntilClose ls
        dropUntilClose rest
    else
      trimmed

/-- Read a declaration's verbatim source text (1-based inclusive line range), preserving inline
comments and full docstrings (unless `includeDoc = false`). `maxLines = 0` means unlimited. -/
def readDeclSource
    (path : System.FilePath)
    (startLine endLine : Nat)
    (maxLines : Nat := 200)
    (includeDoc : Bool := true) : IO (Option String) := do
  if !(← path.pathExists) then return none
  let content ← IO.FS.readFile path
  let allLines := content.splitOn "\n" |>.toArray
  if startLine == 0 || startLine > allLines.size then return none
  let lo := startLine - 1
  let hi := min allLines.size (max startLine endLine)
  let rawList := (allLines.extract lo hi).toList
  let cleaned0 := if includeDoc then rawList else stripLeadingDocBlock rawList
  let cleaned1 := cleaned0.dropWhile (·.trimAscii.toString.isEmpty)
  let cleaned := (cleaned1.reverse.dropWhile (·.trimAscii.toString.isEmpty)).reverse
  if cleaned.isEmpty then return none
  let total := cleaned.length
  let takeN := if maxLines == 0 then total else min total maxLines
  let taken := cleaned.take takeN
  let body := "\n".intercalate (taken.map fun l => l.trimAsciiEnd.toString)
  if maxLines > 0 && total > maxLines then
    return some (body ++ s!"\n  -- ... ({total - maxLines} more lines)")
  else
    return some body

/-- Pretty-print a declaration's type signature via `MetaM`. -/
def ppDeclSignature (n : Name) (width : Nat := 100) : MetaM String := do
  withOptions (fun _ => ppOpts) do
    let fwi ← ppSignature n
    return (fwi.fmt.pretty width).trimAscii.toString

/-- Pretty-print an expression in the current local context via `MetaM`. -/
def ppExprClean (e : Expr) (width : Nat := 100) : MetaM String := do
  withOptions (fun _ => ppOpts) do
    let fmt ← PrettyPrinter.ppExpr e
    return (fmt.pretty width).trimAscii.toString

/-- Fetch the full docstring of a declaration (or constructor / structure field), if any. -/
def getDeclDoc? (env : Environment) (n : Name) : IO (Option String) := do
  match ← findDocString? env n with
  | none => return none
  | some s =>
    let trimmed := s.trimAscii.toString
    if trimmed.isEmpty then return none else return some trimmed

/-- Format a compact one-line representation by collapsing simple wrapped lines, while
preserving newlines inside layout-sensitive `do` or `match` blocks. -/
def compactMultiline (s : String) (indent : String := "  ") : String :=
  let layoutSensitive :=
    hasSubstr s "do\n" || hasSubstr s "do " || hasSubstr s "match " || hasSubstr s "\n  | "
  let lines := s.splitOn "\n"
  match lines with
  | [] => ""
  | [single] => single
  | first :: rest =>
    if layoutSensitive then
      first ++ "\n" ++ "\n".intercalate (rest.map fun l => indent ++ l)
    else
      let joined := first ++ " " ++ " ".intercalate (rest.map fun l => l.trimAscii.toString)
      if joined.length <= 105 then joined
      else first ++ "\n" ++ "\n".intercalate (rest.map fun l => indent ++ l)

/-- Format the concise default-value expression for a structure field, if a default function exists. -/
private def formatFieldDefault? (env : Environment) (structName fieldName : Name) : MetaM (Option String) := do
  let some defFn := getDefaultFnForField? env structName fieldName | return none
  match env.find? defFn with
  | some (.defnInfo di) =>
    try
      let valStr ← lambdaTelescope di.value fun _ body => do
        let unwrapped := if body.isAppOfArity ``id 2 then body.appArg! else body
        ppExprClean unwrapped 60
      if valStr.length <= 50 && !(valStr.contains '\n') then
        return some valStr
      else
        return none
    catch _ => return none
  | _ => return none

/-- Format a structure/class with its parent list, field docstrings, types, and default values. -/
def formatStructureDecl
    (n : Name)
    (kind : DeclKind)
    (width : Nat := 100)
    (includeDoc : Bool := true) : MetaM String := do
  let env ← getEnv
  let sig ← ppDeclSignature n width
  let kw := if kind == .class_ then "class" else "structure"
  let .inductInfo iv ← getConstInfo n | return s!"{kw} {sig}"
  let some si := getStructureInfo? env n | return s!"{kw} {sig}"
  let parents := si.parentInfo.toList.map (fun pi => pi.structName.toString)
  let extStr := if parents.isEmpty then "" else s!" extends {", ".intercalate parents}"
  let mut lines : Array String := #[s!"{kw} {sig}{extStr}"]
  for fieldName in si.fieldNames do
    if let some fi := si.fieldInfo.find? (fun f => f.fieldName == fieldName) then
      if fi.subobject?.isSome then continue
      if includeDoc then
        let fDoc? ← match ← getDeclDoc? env fi.projFn with
          | some d => pure (some d)
          | none   => getDeclDoc? env (n ++ fieldName)
        if let some doc := fDoc? then
          let dc := formatDocComment doc "  "
          if !dc.isEmpty then
            lines := lines.push dc
      try
        let pInfo ← getConstInfo fi.projFn
        let defVal? ← formatFieldDefault? env n fieldName
        let fieldStr ← forallBoundedTelescope pInfo.type (some (iv.numParams + 1)) fun _ body => do
          let tyStr ← ppExprClean body (width - 4)
          let suffix := match defVal? with
            | some v => s!" := {v}"
            | none   => ""
          return compactMultiline s!"{fieldName} : {tyStr}{suffix}" "    "
        lines := lines.push s!"  {fieldStr}"
      catch _ =>
        lines := lines.push s!"  {fieldName} : <...>"
  return "\n".intercalate lines.toList

private def wrapBinder (bi : BinderInfo) (inner : String) : String :=
  match bi with
  | .default        => s!"({inner})"
  | .implicit       => s!"\{{inner}}"
  | .strictImplicit => s!"⦃{inner}⦄"
  | .instImplicit   => s!"[{inner}]"

private def isUserNamed (n : Name) : Bool :=
  !n.isAnonymous && !n.hasMacroScopes

private structure CtorBinderInfo where
  fvarId : FVarId
  name : Name
  bi : BinderInfo
  isOpt : Bool
  baseTy : Expr
  defVal? : Option Expr
  deriving Inhabited

/-- Wrap a sequence of constructor tokens cleanly to `width` columns. -/
private def wrapCtorTokens (head : String) (tokens : Array String) (width : Nat) (contIndent : String := "      ") : String :=
  Id.run do
    let mut lines : Array String := #[]
    let mut cur := head
    for tok in tokens do
      if tok.contains '\n' then
        let tLines := tok.splitOn "\n"
        match tLines with
        | [] => pure ()
        | first :: rest =>
          if cur.length + 1 + first.length <= width then
            cur := cur ++ " " ++ first
          else
            lines := lines.push cur
            cur := contIndent ++ first
          for rl in rest do
            lines := lines.push cur
            cur := contIndent ++ "  " ++ rl
      else
        if cur.length + 1 + tok.length <= width then
          cur := cur ++ " " ++ tok
        else
          lines := lines.push cur
          cur := contIndent ++ tok
    lines := lines.push cur
    return "\n".intercalate lines.toList

/-- Format one inductive constructor, preserving user-authored binder names, implicit brackets,
default arguments (`optParam`), and grouping adjacent identically-typed parameters. -/
private def formatCtorDecl (ctorShort : String) (ctorBody : Expr) (width : Nat) : MetaM String := do
  forallTelescope ctorBody fun fvars retTy => do
    if fvars.isEmpty then
      let retStr ← ppExprClean retTy (width - 4)
      return compactMultiline s!"  | {ctorShort} : {retStr}" "    "
    let mut infos : Array CtorBinderInfo := #[]
    for fv in fvars do
      let ld ← fv.fvarId!.getDecl
      let (isOpt, baseTy, defVal?) :=
        match ld.type.getAppFnArgs with
        | (``optParam, #[t, v]) => (true, t, some v)
        | _                     => (false, ld.type, none)
      infos := infos.push {
        fvarId := fv.fvarId!
        name := ld.userName
        bi := ld.binderInfo
        isOpt := isOpt
        baseTy := baseTy
        defVal? := defVal?
      }
    -- Determine the last binder that must be printed explicitly (named, non-default bi, optParam, or dependent).
    let mut lastExplicit : Option Nat := none
    for i in [:infos.size] do
      let info := infos[i]!
      let mut isDep := retTy.containsFVar info.fvarId
      if !isDep then
        for j in [i + 1 : infos.size] do
          if infos[j]!.baseTy.containsFVar info.fvarId then
            isDep := true
            break
      if info.bi != .default || info.isOpt || isUserNamed info.name || isDep then
        lastExplicit := some i
    let splitIdx := match lastExplicit with
      | some idx => idx + 1
      | none     => 0
    -- Format explicit binder prefix, grouping consecutive identically-typed named binders.
    let mut binderTokens : Array String := #[]
    let mut i : Nat := 0
    while i < splitIdx do
      let info := infos[i]!
      let tyStr ← ppExprClean info.baseTy (width - 10)
      if info.isOpt then
        let defStr ← match info.defVal? with
          | some v => ppExprClean v (width - 10)
          | none   => pure "_"
        let nm := if isUserNamed info.name then info.name.toString else "_"
        binderTokens := binderTokens.push (wrapBinder info.bi s!"{nm} : {tyStr} := {defStr}")
        i := i + 1
      else if info.bi == .instImplicit && !(isUserNamed info.name) then
        binderTokens := binderTokens.push s!"[{tyStr}]"
        i := i + 1
      else if !(isUserNamed info.name) then
        binderTokens := binderTokens.push (wrapBinder info.bi s!"_ : {tyStr}")
        i := i + 1
      else
        let mut names : Array String := #[info.name.toString]
        let mut j := i + 1
        if !(tyStr.contains '\n') then
          while j < splitIdx do
            let nxt := infos[j]!
            if nxt.bi == info.bi && !nxt.isOpt && isUserNamed nxt.name then
              let nxtTyStr ← ppExprClean nxt.baseTy (width - 10)
              if nxtTyStr == tyStr then
                names := names.push nxt.name.toString
                j := j + 1
              else
                break
            else
              break
        let nmList := " ".intercalate names.toList
        binderTokens := binderTokens.push (wrapBinder info.bi s!"{nmList} : {tyStr}")
        i := j
    -- Format trailing anonymous arrow suffix + return type.
    let mut arrowParts : Array String := #[]
    for k in [splitIdx : infos.size] do
      let tStr ← ppExprClean infos[k]!.baseTy (width - 8)
      let wrapped := if hasSubstr tStr " → " && !(tStr.startsWith "(") then s!"({tStr})" else tStr
      arrowParts := arrowParts.push wrapped
    let retStr ← ppExprClean retTy (width - 8)
    arrowParts := arrowParts.push retStr
    let rhs := " → ".intercalate arrowParts.toList
    if binderTokens.isEmpty then
      return compactMultiline s!"  | {ctorShort} : {rhs}" "    "
    else
      let allTokens := binderTokens.push s!": {rhs}"
      return wrapCtorTokens s!"  | {ctorShort}" allTokens width

/-- Format an inductive type with its constructor docstrings, binder names, and default arguments. -/
def formatInductiveDecl
    (n : Name)
    (width : Nat := 100)
    (includeDoc : Bool := true) : MetaM String := do
  let env ← getEnv
  let sig ← ppDeclSignature n width
  let .inductInfo iv ← getConstInfo n | return s!"inductive {sig}"
  let mut lines : Array String := #[s!"inductive {sig}"]
  for ctor in iv.ctors do
    if includeDoc then
      if let some doc ← getDeclDoc? env ctor then
        let dc := formatDocComment doc "  "
        if !dc.isEmpty then
          lines := lines.push dc
    try
      let cInfo ← getConstInfo ctor
      let ctorShort := match ctor with
        | .str _ base => base
        | _ => ctor.toString
      let ctorStr ← forallBoundedTelescope cInfo.type (some iv.numParams) fun _ body =>
        formatCtorDecl ctorShort body width
      lines := lines.push ctorStr
    catch _ =>
      lines := lines.push s!"  | {ctor}"
  return "\n".intercalate lines.toList

/-- Format any user declaration in clean signature-only form (proofs/bodies stripped). -/
def formatDeclClean
    (n : Name)
    (kind : DeclKind)
    (showAbbrevRhs : Bool := true)
    (width : Nat := 100)
    (includeDoc : Bool := true) : MetaM String := do
  match kind with
  | .class_ | .structure_ => formatStructureDecl n kind width includeDoc
  | .inductive_ => formatInductiveDecl n width includeDoc
  | _ =>
    let sig ← ppDeclSignature n width
    let kw := match kind with
      | .predicate => "def"
      | .abbrev_   => "abbrev"
      | .def_      => "def"
      | .instance_ => "instance"
      | .theorem_  => "theorem"
      | .opaque_   => "opaque"
      | .axiom_    => "axiom"
      | _          => "def"
    let base := compactMultiline s!"{kw} {sig}" "  "
    if kind == .abbrev_ && showAbbrevRhs then
      match (← getEnv).find? n with
      | some (.defnInfo di) =>
        try
          let rhs ← lambdaTelescope di.value fun _ body => ppExprClean body width
          let rhsLines := rhs.splitOn "\n"
          if rhsLines.length == 1 && rhs.length <= 140 then
            return s!"{base} := {rhs}"
          else if rhsLines.length <= 6 && rhs.length <= 360 then
            let indented := "\n".intercalate (rhsLines.map fun l => "  " ++ l)
            return s!"{base} :=\n{indented}"
          else
            return base
        catch _ => return base
      | _ => return base
    else
      return base

/-- Run a `MetaM` computation inside `CoreM` with a clean local namespace context. -/
def runMeta (act : MetaM α) (openNs : Name := .anonymous) : CoreM α := do
  let openDecls := if openNs.isAnonymous then [] else [OpenDecl.simple openNs []]
  withTheReader Core.Context (fun ctx => { ctx with currNamespace := openNs, openDecls := openDecls }) do
    act.run' {} {}

end LeanOverview
