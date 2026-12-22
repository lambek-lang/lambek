import Lean

namespace LeanOverview
open Lean

inductive DeclKind where
  | class_
  | structure_
  | inductive_
  | predicate
  | abbrev_
  | def_
  | instance_
  | theorem_
  | opaque_
  | axiom_
  deriving BEq, Repr

def DeclKind.label : DeclKind → String
  | .class_     => "class"
  | .structure_ => "structure"
  | .inductive_ => "inductive"
  | .predicate  => "pred"
  | .abbrev_    => "abbrev"
  | .def_       => "def"
  | .instance_  => "instance"
  | .theorem_   => "theorem"
  | .opaque_    => "opaque"
  | .axiom_     => "axiom"

def DeclKind.isTypeDecl : DeclKind → Bool
  | .class_ | .structure_ | .inductive_ => true
  | _ => false

def DeclKind.isDefLike : DeclKind → Bool
  | .predicate | .abbrev_ | .def_ | .instance_ | .opaque_ => true
  | _ => false

structure DeclSummary where
  name : Name
  userName : Name
  modName : Name
  kind : DeclKind
  lineRange : Option (Nat × Nat)
  isPrivate : Bool
  isBoilerplateInstance : Bool

structure ModuleDocEntry where
  line : Nat
  doc : String

structure ModuleSummary where
  name : Name
  modIdx : ModuleIdx
  sourcePath : Option System.FilePath
  docSummary : String
  fullDoc : String
  sectionDocs : Array ModuleDocEntry
  localImports : Array Name
  layer : Nat
  decls : Array DeclSummary

/-- Check whether `n` matches any of the configured namespace/module prefixes. -/
def matchesPrefixes (prefixes : List Name) (n : Name) : Bool :=
  if prefixes.isEmpty then true
  else prefixes.any fun p => p == n || p.isPrefixOf n

/-- Peel all leading `forallE` binders and check if the result sort is `Prop`. -/
def isPropReturnType : Expr → Bool
  | .forallE _ _ body _ => isPropReturnType body
  | .sort .zero         => true
  | _                   => false

/-- Peel all leading `forallE` binders and check if the result is a `Sort` (a type family). -/
def isTypeFamily : Expr → Bool
  | .forallE _ _ body _ => isTypeFamily body
  | .sort _             => true
  | _                   => false

/-- Identify standard `deriving`-generated instance names that add noise to overviews. -/
def isBoilerplateInstanceName (n : Name) : Bool :=
  let s := match n with
    | .str _ base => base
    | _ => n.toString
  s.startsWith "instDecidableEq" ||
  s.startsWith "instRepr" ||
  s.startsWith "instBEq" ||
  s.startsWith "instInhabited" ||
  s.startsWith "instHashable" ||
  s.startsWith "instToString" ||
  s.startsWith "instOrd" ||
  s.startsWith "instLT" ||
  s.startsWith "instLE" ||
  s.startsWith "instLawfulBEq"

/-- Check whether `needle` occurs as a substring of `haystack`. -/
def hasSubstr (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

/-- Identify `deriving` sub-helpers like `instReprFoo.repr` or `instDecidableEqFoo.decEq`. -/
def isDerivedHelper (env : Environment) (n : Name) : Bool :=
  match n with
  | .str parent child =>
    let isHelperSuffix := child == "decEq" || child == "repr" || child == "beq" ||
      child == "hash" || child == "toString" || child == "compare"
    isHelperSuffix && (isBoilerplateInstanceName parent ||
      (env.find? parent).isSome && (hasSubstr parent.toString ".inst" ||
        (match parent with | .str _ b => b.startsWith "inst" | _ => false)))
  | _ => false

/-- Check if a constant in `env` is a human-authored declaration worth showing in an overview. -/
def isUserDecl (env : Environment) (ci : ConstantInfo) (includePrivate : Bool := false) : Bool :=
  let n := ci.name
  if !includePrivate && isPrivateName n then false
  else if n.isInternal then false
  else if isAuxRecursor env n || isNoConfusion env n ||
          Meta.isMatcherCore env n || env.isProjectionFn n then false
  else if isDerivedHelper env n then false
  else
    match ci with
    | .ctorInfo _ | .recInfo _ | .quotInfo _ => false
    | _ =>
      -- Compiler-generated auxiliaries (`.ctorIdx`, `.sizeOf_spec`, `.eq_def`, `.match_1`,
      -- `._proof_1`, `._unsafe_rec`, etc.) carry no declaration range in the `.olean`.
      (declRangeExt.find? env n).isSome

def classifyDecl (env : Environment) (ci : ConstantInfo) : CoreM DeclKind := do
  let n := ci.name
  match ci with
  | .inductInfo _ =>
    if isClass env n then return .class_
    else if isStructure env n then return .structure_
    else return .inductive_
  | .thmInfo _ => return .theorem_
  | .axiomInfo _ => return .axiom_
  | .opaqueInfo _ => return .opaque_
  | .defnInfo di =>
    if ← Meta.isInstance n then
      return .instance_
    else if isPropReturnType di.type then
      return .predicate
    else if ← isReducible n then
      return .abbrev_
    else
      return .def_
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => return .def_

def getLineRange (env : Environment) (n : Name) : Option (Nat × Nat) :=
  (declRangeExt.find? env n).map fun dr => (dr.range.pos.line, dr.range.endPos.line)

def firstMeaningfulLine (s : String) : String :=
  let lines := s.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (fun l => !l.isEmpty)
  match lines with
  | [] => ""
  | l :: rest =>
    -- If the first line is a `# Heading` and there is a body sentence, keep the heading cleanly.
    let stripped := if l.startsWith "# " then (l.drop 2).toString.trimAscii.toString else l
    if stripped.length > 100 then (stripped.take 97).toString ++ "..."
    else
      let _ := rest
      stripped

/-- Extract the top-of-file module header (if any precedes the first declaration) together
with all remaining `/-! ... -/` section docstrings and their 1-based start lines. -/
def getModuleDocParts (env : Environment) (modName : Name) (firstDeclLine : Nat) :
    String × String × Array ModuleDocEntry :=
  match getModuleDoc? env modName with
  | none => ("", "", #[])
  | some docs =>
    let entries : Array ModuleDocEntry :=
      docs.filterMap (fun d =>
        let txt := d.doc.trimAscii.toString
        if txt.isEmpty then none
        else some { line := d.declarationRange.pos.line, doc := txt })
      |>.qsort (fun a b => a.line < b.line)
    match entries[0]? with
    | none => ("", "", #[])
    | some first =>
      if first.line < firstDeclLine then
        (firstMeaningfulLine first.doc, first.doc, entries.extract 1 entries.size)
      else
        ("", "", entries)

/-- Try to find the `.lean` source file for `modName` under a list of candidate source roots. -/
def findSourceFile (srcRoots : List System.FilePath) (modName : Name) : IO (Option System.FilePath) := do
  for root in srcRoots do
    let p := modToFilePath root modName "lean"
    if ← p.pathExists then
      return some p
  return none

/-- Resolve the Lean sysroot matching the project's `lean-toolchain` (so invoking the binary
from a subdirectory still picks the matching toolchain rather than elan's global default). -/
def resolveSysroot : IO System.FilePath := do
  if let some s ← IO.getEnv "LEAN_SYSROOT" then
    if !s.isEmpty then return System.FilePath.mk s
  let cwd ← IO.currentDir
  let appProj := (← IO.appDir) / ".." / ".." / ".."
  for dir in [cwd, appProj] do
    if ← (dir / "lean-toolchain").pathExists then
      let out ← IO.Process.output {
        cmd := "lean"
        args := #["--print-prefix"]
        cwd := some dir
      }
      if out.exitCode == 0 then
        let p := out.stdout.trimAscii.toString
        if !p.isEmpty then return System.FilePath.mk p
  findSysroot

/-- Configure Lean's search path and load one or more compiled modules from `.olean` files. -/
unsafe def loadModules (modules : List Name) (extraLibs : List System.FilePath := []) : IO Environment := do
  enableInitializersExecution
  let root ← resolveSysroot
  initSearchPath root
  let appLib := (← IO.appDir) / ".." / "lib" / "lean"
  let cwd ← IO.currentDir
  let candidates : List System.FilePath :=
    extraLibs ++
    [appLib,
     cwd / ".lake" / "build" / "lib" / "lean",
     cwd]
  let mut existing : List System.FilePath := []
  for c in candidates do
    if ← c.pathExists then
      existing := existing ++ [c]
  searchPathRef.modify fun sp => existing ++ sp
  let imports := modules.toArray.map fun m => ({ module := m, importAll := true } : Import)
  importModules imports {} (loadExts := true) (level := .private)

/-- Run a `CoreM` action against an already-loaded `Environment`. -/
def runCore (env : Environment) (act : CoreM α) (currNs : Name := .anonymous) : IO α := do
  let ctx : Core.Context := {
    fileName := "<lean-overview>"
    fileMap := default
    currNamespace := currNs
    maxHeartbeats := 0
  }
  let (res, _) ← act.toIO ctx { env }
  return res

/-- Compute bottom-up topological layers for `targetMods` based on direct local imports. -/
def topoOrderModules (env : Environment) (targetMods : Array Name) : Array (Name × Nat × Array Name) := Id.run do
  let mut targetSet : NameSet := {}
  for m in targetMods do
    targetSet := targetSet.insert m
  -- Collect direct local imports for each module.
  let mut importsMap : NameMap (Array Name) := {}
  for m in targetMods do
    match env.getModuleIdx? m with
    | none => importsMap := importsMap.insert m #[]
    | some idx =>
      let mdata := env.header.moduleData[idx.toNat]!
      let mut loc : Array Name := #[]
      for imp in mdata.imports do
        if targetSet.contains imp.module && imp.module != m && !loc.contains imp.module then
          loc := loc.push imp.module
      importsMap := importsMap.insert m (loc.qsort fun a b => a.toString < b.toString)
  -- Iterative relaxation to compute layer = 0 if no local imports, else 1 + max(import layer).
  let mut layerMap : NameMap Nat := {}
  for m in targetMods do
    layerMap := layerMap.insert m 0
  for _ in [:targetMods.size + 1] do
    let mut changed := false
    for m in targetMods do
      let imps := importsMap.find? m |>.getD #[]
      let mut mx := 0
      for imp in imps do
        let l := (layerMap.find? imp |>.getD 0) + 1
        if l > mx then mx := l
      let cur := layerMap.find? m |>.getD 0
      if mx > cur then
        layerMap := layerMap.insert m mx
        changed := true
    if !changed then break
  let mut result : Array (Name × Nat × Array Name) := #[]
  for m in targetMods do
    let l := layerMap.find? m |>.getD 0
    let imps := importsMap.find? m |>.getD #[]
    result := result.push (m, l, imps)
  return result.qsort fun a b =>
    if a.2.1 != b.2.1 then a.2.1 < b.2.1 else a.1.toString < b.1.toString

/-- Discover candidate `.lean` source roots relative to the working directory and binary. -/
def defaultSourceRoots (extra : List System.FilePath := []) : IO (List System.FilePath) := do
  let cwd ← IO.currentDir
  let appParent := (← IO.appDir) / ".." / ".." / ".."
  let candidates := extra ++ [cwd / "lean", cwd, appParent]
  let mut out : List System.FilePath := []
  for c in candidates do
    if ← c.pathExists then
      out := out ++ [c]
  return out

/-- Collect structured module & declaration summaries for all matching modules in `env`. -/
def collectModuleSummaries
    (env : Environment)
    (prefixes : List Name)
    (explicitMods : List Name)
    (allMods : Bool := false)
    (includePrivate : Bool := false)
    (includeInstances : Bool := false)
    (srcRoots : List System.FilePath := []) : CoreM (Array ModuleSummary) := do
  let mut selected : Array Name := #[]
  for m in env.header.moduleNames do
    let keep :=
      if allMods then true
      else if !prefixes.isEmpty then matchesPrefixes prefixes m
      else explicitMods.contains m || explicitMods.any fun em => em.isPrefixOf m
    if keep then
      selected := selected.push m
  let ordered := topoOrderModules env selected
  let mut summaries : Array ModuleSummary := #[]
  for (modName, layer, localImports) in ordered do
    let some idx := env.getModuleIdx? modName | continue
    let mdata := env.header.moduleData[idx.toNat]!
    let srcPath ← findSourceFile srcRoots modName
    let mut decls : Array DeclSummary := #[]
    for ci in mdata.constants do
      if !isUserDecl env ci includePrivate then continue
      let kind ← classifyDecl env ci
      let userName := (privateToUserName? ci.name).getD ci.name
      let isBoiler := kind == .instance_ && isBoilerplateInstanceName userName
      if isBoiler && !includeInstances then continue
      decls := decls.push {
        name := ci.name
        userName := userName
        modName := modName
        kind := kind
        lineRange := getLineRange env ci.name
        isPrivate := isPrivateName ci.name
        isBoilerplateInstance := isBoiler
      }
    let sortedDecls := decls.qsort fun a b =>
      let la := a.lineRange.map (·.1) |>.getD 1000000000
      let lb := b.lineRange.map (·.1) |>.getD 1000000000
      if la != lb then la < lb else a.userName.toString < b.userName.toString
    let firstDeclLine := sortedDecls[0]?.bind (·.lineRange) |>.map (·.1) |>.getD 1000000000
    let (docSum, fullDoc, sectionDocs) := getModuleDocParts env modName firstDeclLine
    summaries := summaries.push {
      name := modName
      modIdx := idx
      sourcePath := srcPath
      docSummary := docSum
      fullDoc := fullDoc
      sectionDocs := sectionDocs
      localImports := localImports
      layer := layer
      decls := sortedDecls
    }
  return summaries

/-- Look up the defining module name for a constant `n` in `env`. -/
def definingModule? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

end LeanOverview
