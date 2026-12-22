import Lean
import LeanOverview.Env
import LeanOverview.Format

namespace LeanOverview
open Lean Meta

structure IndexConfig where
  prefixes : List Name := []
  explicitMods : List Name := []
  allMods : Bool := false
  checkAxioms : Bool := false
  includePrivate : Bool := false
  includeInstances : Bool := false
  srcRoots : List System.FilePath := []

structure IfaceConfig where
  prefixes : List Name := []
  explicitMods : List Name := []
  allMods : Bool := false
  includePrivate : Bool := false
  includeInstances : Bool := false
  includeDoc : Bool := true
  includePredBodies : Bool := true
  maxPredLines : Nat := 200
  includeDefBodies : Bool := false
  maxDefLines : Nat := 120
  sourceOrder : Bool := false
  typesOnly : Bool := false
  defsOnly : Bool := false
  thmsOnly : Bool := false
  nameFilter : Option String := none
  outDir : Option System.FilePath := none
  srcRoots : List System.FilePath := []

structure TcbConfig where
  targets : List Name := []
  prefixes : List Name := []
  opaques : List Name := []
  includeBodies : Bool := false
  compact : Bool := false
  includeInstances : Bool := false
  maxBodyLines : Nat := 40
  srcRoots : List System.FilePath := []

structure DepsConfig where
  target : Name
  prefixes : List Name := []
  explicitMods : List Name := []
  allMods : Bool := false
  usedBy : Bool := false
  includeProofs : Bool := false
  maxDepth : Nat := 2
  includePrivate : Bool := false
  srcRoots : List System.FilePath := []

private def commonRootNs (prefixes : List Name) (explicitMods : List Name) : Name :=
  match prefixes with
  | [p] => p.getRoot
  | _ =>
    match explicitMods with
    | m :: _ => m.getRoot
    | [] => .anonymous

private def formatAxiomList (axs : Array Name) : String :=
  let sorted := axs.qsort fun a b => a.toString < b.toString
  if sorted.isEmpty then "none (axiom-free)"
  else "[" ++ ", ".intercalate (sorted.toList.map (·.toString)) ++ "]"

private def hasNonConstructiveAxiom (axs : Array Name) : Bool :=
  axs.any fun a => a != ``propext

/-! ## 1. `index`: Module Dependency Layers & Declaration Inventory -/

def renderIndex (env : Environment) (cfg : IndexConfig) : CoreM String := do
  let mods ← collectModuleSummaries env cfg.prefixes cfg.explicitMods cfg.allMods
    cfg.includePrivate cfg.includeInstances cfg.srcRoots
  let rootNs := commonRootNs cfg.prefixes cfg.explicitMods
  let mut totalTypes := 0
  let mut totalPreds := 0
  let mut totalDefs := 0
  let mut totalThms := 0
  let mut maxLayer := 0
  for m in mods do
    if m.layer > maxLayer then maxLayer := m.layer
    for d in m.decls do
      if d.kind.isTypeDecl then totalTypes := totalTypes + 1
      else if d.kind == .predicate then totalPreds := totalPreds + 1
      else if d.kind.isDefLike then totalDefs := totalDefs + 1
      else if d.kind == .theorem_ then totalThms := totalThms + 1

  let mut out : Array String := #[]
  let title := if cfg.prefixes.isEmpty then
      ", ".intercalate (cfg.explicitMods.map (·.toString))
    else
      ", ".intercalate (cfg.prefixes.map (·.toString))
  out := out.push s!"# Lean Overview Index — `{title}`"
  out := out.push ""
  out := out.push s!"- **Modules:** {mods.size} (across {maxLayer + 1} dependency layers, bottom-up)"
  out := out.push s!"- **Public declarations:** {totalTypes} types, {totalPreds} predicates, {totalDefs} defs, {totalThms} theorems"

  if cfg.checkAxioms then
    let mut axiomCounts : NameMap Nat := {}
    let mut audited := 0
    for m in mods do
      for d in m.decls do
        let axs ← collectAxioms d.name
        audited := audited + 1
        for a in axs do
          let prev := axiomCounts.find? a |>.getD 0
          axiomCounts := axiomCounts.insert a (prev + 1)
    let pairs := axiomCounts.toList.mergeSort (fun a b => a.1.toString < b.1.toString)
    let axSummary := if pairs.isEmpty then "none (100% axiom-free)"
      else ", ".intercalate (pairs.map fun (a, c) => s!"`{a}` ({c})")
    out := out.push s!"- **Axioms used across {audited} declarations:** {axSummary}"

  out := out.push ""
  out := out.push "## Dependency Layers (Bottom-Up)"
  out := out.push ""
  for l in [:maxLayer + 1] do
    let inLayer := mods.filter (·.layer == l) |>.map fun m => shortName rootNs m.name
    if !inLayer.isEmpty then
      out := out.push s!"- **L{l}:** {", ".intercalate (inLayer.toList.map fun s => s!"`{s}`")}"

  out := out.push ""
  out := out.push "## Modules"
  out := out.push ""
  out := out.push "| Layer | Module | Types | Preds | Defs | Thms | Direct Local Imports | Summary |"
  out := out.push "|---:|---|---:|---:|---:|---:|---|---|"
  for m in mods do
    let mut nTypes := 0
    let mut nPreds := 0
    let mut nDefs := 0
    let mut nThms := 0
    for d in m.decls do
      if d.kind.isTypeDecl then nTypes := nTypes + 1
      else if d.kind == .predicate then nPreds := nPreds + 1
      else if d.kind.isDefLike then nDefs := nDefs + 1
      else if d.kind == .theorem_ then nThms := nThms + 1
    let imps := if m.localImports.isEmpty then "—"
      else ", ".intercalate (m.localImports.toList.map fun i => s!"`{shortName rootNs i}`")
    let doc := (m.docSummary.replace "|" "\\|")
    let mLabel := shortName rootNs m.name
    out := out.push s!"| L{m.layer} | `{mLabel}` | {nTypes} | {nPreds} | {nDefs} | {nThms} | {imps} | {doc} |"

  return "\n".intercalate out.toList ++ "\n"

/-! ## 2. `iface`: Proof-Stripped Module Interface Summaries -/

private def declMatchesFilter (d : DeclSummary) (cfg : IfaceConfig) : Bool :=
  let kindOk :=
    if cfg.typesOnly then d.kind.isTypeDecl
    else if cfg.defsOnly then d.kind.isDefLike
    else if cfg.thmsOnly then d.kind == .theorem_ || d.kind == .axiom_
    else true
  let nameOk := match cfg.nameFilter with
    | none => true
    | some sub => hasSubstr d.userName.toString sub
  kindOk && nameOk

private def shouldInlineSource (d : DeclSummary) (cfg : IfaceConfig) : Option Nat :=
  if d.kind == .predicate && cfg.includePredBodies then
    some cfg.maxPredLines
  else if (d.kind == .def_ || d.kind == .abbrev_ || d.kind == .instance_) && cfg.includeDefBodies then
    some cfg.maxDefLines
  else
    none

private def attachSectionDocs
    (filtered : Array DeclSummary)
    (sectionDocs : Array ModuleDocEntry)
    (hasFilter : Bool) : NameMap (Array ModuleDocEntry) × Array ModuleDocEntry := Id.run do
  let mut attached : NameMap (Array ModuleDocEntry) := {}
  let mut trailing : Array ModuleDocEntry := #[]
  for sec in sectionDocs do
    let target? := filtered.find? fun d =>
      match d.lineRange with
      | some (s, _) => s >= sec.line
      | none        => false
    match target? with
    | some d =>
      let prev := attached.find? d.name |>.getD #[]
      -- When filtering a subset of declarations, keep only the closest enclosing section doc
      -- rather than piling unrelated earlier section headings onto the first matched item.
      let next := if hasFilter then #[sec] else prev.push sec
      attached := attached.insert d.name next
    | none =>
      trailing := trailing.push sec
  return (attached, trailing)

def renderSingleModuleIface
    (env : Environment)
    (m : ModuleSummary)
    (cfg : IfaceConfig)
    (rootNs : Name) : CoreM String := do
  let filtered := m.decls.filter (declMatchesFilter · cfg)
  let mut out : Array String := #[]
  let cwd ← IO.currentDir
  let cwdPrefix := cwd.toString ++ "/"
  let fileTag := match m.sourcePath with
    | some p =>
      let ps := p.toString
      let rel := if ps.startsWith cwdPrefix then (ps.drop cwdPrefix.length).toString else ps
      s!" (`{rel}`)"
    | none   => ""
  out := out.push s!"# `{m.name}`{fileTag}"
  out := out.push ""
  if !m.localImports.isEmpty then
    let imps := ", ".intercalate (m.localImports.toList.map fun i => s!"`{shortName rootNs i}`")
    out := out.push s!"- **Layer:** L{m.layer} · **Local imports:** {imps}"
  else
    out := out.push s!"- **Layer:** L{m.layer} · **Local imports:** none"

  let types := filtered.filter (·.kind.isTypeDecl)
  let preds := filtered.filter (·.kind == .predicate)
  let defs  := filtered.filter (fun d => d.kind.isDefLike && d.kind != .predicate)
  let thms  := filtered.filter (fun d => d.kind == .theorem_ || d.kind == .axiom_)
  out := out.push s!"- **Declarations shown:** {types.size} types, {preds.size} predicates, {defs.size} defs, {thms.size} theorems"

  if cfg.includeDoc && !m.fullDoc.isEmpty then
    out := out.push ""
    out := out.push m.fullDoc

  let hasFilter := cfg.typesOnly || cfg.defsOnly || cfg.thmsOnly || cfg.nameFilter.isSome
  let (attachedSecs, trailingSecs) :=
    if cfg.includeDoc then attachSectionDocs filtered m.sectionDocs hasFilter else ({}, #[])

  let emitDeclLines (d : DeclSummary) : CoreM (Array String) := do
    let loc := formatLoc m.sourcePath d.modName d.lineRange
    let mut lines : Array String := #[]
    if let some maxLines := shouldInlineSource d cfg then
      let src? ← match m.sourcePath, d.lineRange with
        | some p, some (s, e) => readDeclSource p s e maxLines cfg.includeDoc
        | _, _                => pure none
      if let some srcBody := src? then
        lines := lines.push s!"-- {loc} · {d.userName}"
        lines := lines.push srcBody
        return lines
    if cfg.includeDoc then
      if let some doc ← getDeclDoc? env d.name then
        let dc := formatDocComment doc
        if !dc.isEmpty then
          lines := lines.push dc
    let formatted ← try
      runMeta (formatDeclClean d.name d.kind (showAbbrevRhs := true) (includeDoc := cfg.includeDoc)) rootNs
    catch _ =>
      pure s!"{d.kind.label} {d.userName}"
    let privTag := if d.isPrivate then "private " else ""
    lines := lines.push s!"-- {loc}"
    lines := lines.push s!"{privTag}{formatted}"
    return lines

  let emitItems (items : Array DeclSummary) (secMinLevel : Nat) : CoreM (Array String) := do
    let mut lines : Array String := #[]
    let mut inFence := false
    for d in items do
      let secs := attachedSecs.find? d.name |>.getD #[]
      if !secs.isEmpty then
        if inFence then
          lines := lines.push "```"
          lines := lines.push ""
          inFence := false
        for sec in secs do
          let norm := normalizeSectionDoc sec.doc secMinLevel
          if !norm.isEmpty then
            lines := lines.push norm
            lines := lines.push ""
      if !inFence then
        lines := lines.push "```lean"
        inFence := true
      lines := lines ++ (← emitDeclLines d)
    if inFence then
      lines := lines.push "```"
    return lines

  let emitSection (heading : String) (items : Array DeclSummary) : CoreM (Array String) := do
    if items.isEmpty then return #[]
    let mut lines : Array String := #["", s!"## {heading} ({items.size})", ""]
    lines := lines ++ (← emitItems items 3)
    return lines

  if cfg.sourceOrder then
    if !filtered.isEmpty then
      out := out.push ""
      out := out ++ (← emitItems filtered 2)
  else
    out := out ++ (← emitSection "Types" types)
    out := out ++ (← emitSection "Predicates" preds)
    out := out ++ (← emitSection "Definitions" defs)
    out := out ++ (← emitSection "Theorems" thms)

  if cfg.includeDoc && !hasFilter && !trailingSecs.isEmpty then
    out := out.push ""
    out := out.push "## Module Notes"
    out := out.push ""
    for sec in trailingSecs do
      let norm := normalizeSectionDoc sec.doc (if cfg.sourceOrder then 2 else 3)
      if !norm.isEmpty then
        out := out.push norm
        out := out.push ""

  return "\n".intercalate out.toList ++ "\n"

def renderIface (env : Environment) (cfg : IfaceConfig) : CoreM String := do
  let mods ← collectModuleSummaries env cfg.prefixes cfg.explicitMods cfg.allMods
    cfg.includePrivate cfg.includeInstances cfg.srcRoots
  let rootNs := commonRootNs cfg.prefixes cfg.explicitMods
  match cfg.outDir with
  | some dir =>
    IO.FS.createDirAll dir
    let indexMd ← renderIndex env {
      prefixes := cfg.prefixes
      explicitMods := cfg.explicitMods
      allMods := cfg.allMods
      includePrivate := cfg.includePrivate
      includeInstances := cfg.includeInstances
      srcRoots := cfg.srcRoots
    }
    IO.FS.writeFile (dir / "INDEX.md") indexMd
    let mut written := 0
    for m in mods do
      let md ← renderSingleModuleIface env m cfg rootNs
      let fname := (m.name.toString.replace "." "_") ++ ".md"
      IO.FS.writeFile (dir / fname) md
      written := written + 1
    return s!"Wrote INDEX.md and {written} module interface files to {dir}\n"
  | none =>
    let mut parts : Array String := #[]
    for m in mods do
      let filtered := m.decls.filter (declMatchesFilter · cfg)
      if cfg.nameFilter.isSome && filtered.isEmpty then continue
      parts := parts.push (← renderSingleModuleIface env m cfg rootNs)
    if parts.isEmpty then
      return "No matching declarations found.\n"
    return "\n---\n\n".intercalate parts.toList

/-! ## 3. `tcb`: Semantic TCB / Statement-Cone Extractor -/

/-- Resolve a raw constant reference (ctor, projection, recursor) to its semantic root constant(s). -/
private def resolveSemanticRefs (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some (.ctorInfo cv) => #[cv.induct]
  | some (.recInfo rv) => rv.all.toArray
  | some _ =>
    match env.getProjectionFnInfo? n with
    | some pinfo =>
      match env.find? pinfo.ctorName with
      | some (.ctorInfo cv) => #[cv.induct]
      | _ => #[n]
    | none => #[n]

/-- Is `n` a compiler-internal helper we should expand through without surfacing as a TCB item? -/
private def isTransparentHelper (env : Environment) (n : Name) : Bool :=
  let isCtorIdx := match n with
    | .str _ "ctorIdx" | .str _ "toCtorIdx" => true
    | _ => false
  n.isInternal ||
  isCtorIdx ||
  isAuxRecursor env n ||
  isNoConfusion env n ||
  Meta.isMatcherCore env n ||
  isDerivedHelper env n

structure TcbResult where
  localTypes : Array Name
  localPreds : Array Name
  localDefs : Array Name
  localOpaques : Array Name
  localInstances : Array Name
  localThmRefs : Array Name
  directAxioms : Array Name
  externalConsts : Array Name

/-- Walk the transitive semantic TCB cone starting from the *types* of `targets` (never their proofs). -/
def computeTcbCone (env : Environment) (targets : List Name) (prefixes : List Name)
    (opaques : List Name := []) : CoreM TcbResult := do
  let mut opaqueSet : NameSet := {}
  for o in opaques do opaqueSet := opaqueSet.insert o
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[]
  let enqueue (q : Array Name) (vis : NameSet) (raw : Name) : Array Name × NameSet :=
    let roots := resolveSemanticRefs env raw
    roots.foldl (init := (q, vis)) fun (qAcc, vAcc) r =>
      if vAcc.contains r then (qAcc, vAcc) else (qAcc.push r, vAcc.insert r)

  -- Seed strictly from the target declarations' TYPES (and value if the target itself is a def).
  for t in targets do
    let some ci := env.find? t | throwError "unknown declaration: {t}"
    visited := visited.insert t
    for c in ci.type.getUsedConstants do
      let (q', v') := enqueue queue visited c
      queue := q'; visited := v'
    match ci with
    | .defnInfo di =>
      for c in di.value.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'
    | _ => pure ()

  let mut localTypes : Array Name := #[]
  let mut localPreds : Array Name := #[]
  let mut localDefs : Array Name := #[]
  let mut localOpaques : Array Name := #[]
  let mut localInstances : Array Name := #[]
  let mut localThmRefs : Array Name := #[]
  let mut directAxioms : Array Name := #[]
  let mut externalConsts : Array Name := #[]

  let mut head : Nat := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    let some ci := env.find? cur | continue
    let modName := definingModule? env cur |>.getD .anonymous
    let isLocal := matchesPrefixes prefixes modName || matchesPrefixes prefixes ((privateToUserName? cur).getD cur)

    if !isLocal then
      match ci with
      | .axiomInfo _ => directAxioms := directAxioms.push cur
      | .ctorInfo _ | .recInfo _ => pure ()
      | _ =>
        if !isTransparentHelper env cur && !isPrivateName cur && cur.getRoot != `Lean then
          externalConsts := externalConsts.push cur
      continue

    -- User-marked opaque implementation: expand only its type, not its body.
    if opaqueSet.contains cur then
      for c in ci.type.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'
      localOpaques := localOpaques.push cur
      continue

    -- Local declaration: expand dependencies according to its semantic role.
    match ci with
    | .axiomInfo ai =>
      directAxioms := directAxioms.push cur
      for c in ai.type.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'

    | .thmInfo _ =>
      -- Proof-irrelevant! Do NOT expand proof value.
      if !isTransparentHelper env cur then
        localThmRefs := localThmRefs.push cur

    | .inductInfo iv =>
      if !isTransparentHelper env cur then
        localTypes := localTypes.push cur
      for c in iv.type.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'
      for ctor in iv.ctors do
        if let some cInfo := env.find? ctor then
          for c in cInfo.type.getUsedConstants do
            let (q', v') := enqueue queue visited c
            queue := q'; visited := v'

    | .defnInfo di =>
      -- Specification definition: BOTH type and body define its meaning!
      for c in di.type.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'
      for c in di.value.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'
      if !isTransparentHelper env cur then
        let kind ← classifyDecl env ci
        if kind == .instance_ then
          localInstances := localInstances.push cur
        else if kind == .predicate then
          localPreds := localPreds.push cur
        else
          localDefs := localDefs.push cur

    | .opaqueInfo oi =>
      for c in oi.type.getUsedConstants do
        let (q', v') := enqueue queue visited c
        queue := q'; visited := v'
      if !isTransparentHelper env cur then
        localDefs := localDefs.push cur

    | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()

  return {
    localTypes, localPreds, localDefs, localOpaques, localInstances,
    localThmRefs, directAxioms, externalConsts
  }

def renderTcb (env : Environment) (cfg : TcbConfig) : CoreM String := do
  if cfg.targets.isEmpty then
    throwError "tcb requires at least one --decl <Name>"
  let prefixes := if cfg.prefixes.isEmpty then
      cfg.targets.map (·.getRoot) |>.eraseDups
    else cfg.prefixes
  let rootNs := match prefixes with | [p] => p.getRoot | _ => .anonymous
  let res ← computeTcbCone env cfg.targets prefixes cfg.opaques

  -- Order TCB modules using the FULL project module import DAG so transitive layers are accurate.
  let allLocal := res.localTypes ++ res.localPreds ++ res.localDefs ++ res.localOpaques ++
    (if cfg.includeInstances then res.localInstances else #[])
  let mut modSet : NameSet := {}
  for n in allLocal do
    if let some m := definingModule? env n then
      modSet := modSet.insert m
  let allPrefixMods := env.header.moduleNames.filter fun m => matchesPrefixes prefixes m
  let fullOrdered := topoOrderModules env allPrefixMods
  let orderedMods := fullOrdered.filter fun (m, _, _) => modSet.contains m
  let mut modRank : NameMap Nat := {}
  for i in [:orderedMods.size] do
    modRank := modRank.insert orderedMods[i]!.1 i

  let sortByModAndLine (arr : Array Name) : Array Name :=
    arr.qsort fun a b =>
      let ma := definingModule? env a |>.getD .anonymous
      let mb := definingModule? env b |>.getD .anonymous
      let ra := modRank.find? ma |>.getD 1000000
      let rb := modRank.find? mb |>.getD 1000000
      if ra != rb then ra < rb
      else
        let la := (getLineRange env a).map (·.1) |>.getD 1000000
        let lb := (getLineRange env b).map (·.1) |>.getD 1000000
        if la != lb then la < lb else a.toString < b.toString

  let sortedTypes   := sortByModAndLine res.localTypes
  let sortedPreds   := sortByModAndLine res.localPreds
  let sortedDefs    := sortByModAndLine res.localDefs
  let sortedOpaques := sortByModAndLine res.localOpaques
  let sortedInsts   := sortByModAndLine res.localInstances

  let mut out : Array String := #[]
  out := out.push "# Semantic TCB & Statement Cone"
  out := out.push ""
  out := out.push "## Target Theorem(s)"
  out := out.push ""

  for t in cfg.targets do
    let some ci := env.find? t | throwError "unknown declaration: {t}"
    let kind ← classifyDecl env ci
    let modName := definingModule? env t |>.getD .anonymous
    let srcPath ← findSourceFile cfg.srcRoots modName
    let loc := formatLoc srcPath modName (getLineRange env t)
    let axs ← collectAxioms t
    let axWarn := if hasNonConstructiveAxiom axs then " ⚠️" else ""
    let sig ← runMeta (formatDeclClean t kind) rootNs
    out := out.push s!"- **`{t}`** (`{loc}`)"
    out := out.push s!"  - **Proof axioms:** `{formatAxiomList axs}`{axWarn}"
    out := out.push "```lean"
    out := out.push sig
    out := out.push "```"

  out := out.push ""
  out := out.push "## TCB Surface Summary"
  out := out.push ""
  out := out.push (s!"- **Project TCB declarations to audit:** {sortedTypes.size} types, {sortedPreds.size} predicates, {sortedDefs.size} definitions" ++
    (if sortedOpaques.isEmpty then "" else s!", {sortedOpaques.size} opaque black-box") ++
    (if sortedInsts.isEmpty then "" else s!" (+ {sortedInsts.size} typeclass instances)"))
  out := out.push (s!"- **Modules in TCB cone ({orderedMods.size}, bottom-up):** " ++
    ", ".intercalate (orderedMods.toList.map fun (m, _, _) => s!"`{shortName rootNs m}`"))
  if !sortedOpaques.isEmpty then
    out := out.push (s!"- **Opaque (body not expanded):** " ++
      ", ".intercalate (sortedOpaques.toList.map fun n => s!"`{shortName rootNs n}`"))
  if !res.directAxioms.isEmpty then
    out := out.push s!"- **Direct axioms in statement cone:** {", ".intercalate (res.directAxioms.toList.map fun a => s!"`{a}`")}"
  if !res.localThmRefs.isEmpty then
    out := out.push (s!"- **Proof-irrelevant theorem witnesses in types ({res.localThmRefs.size}, not expanded):** " ++
      ", ".intercalate (res.localThmRefs.toList.take 12 |>.map fun n => s!"`{shortName rootNs n}`"))

  let emitTcbBucket (heading : String) (items : Array Name) (showBody : Bool) : CoreM (Array String) := do
    if items.isEmpty then return #[]
    let mut lines : Array String := #["", s!"## {heading} ({items.size})", ""]
    let mut curMod : Name := .anonymous
    for n in items do
      let modName := definingModule? env n |>.getD .anonymous
      let srcPath ← findSourceFile cfg.srcRoots modName
      if modName != curMod then
        curMod := modName
        lines := lines.push s!"### `{shortName rootNs modName}`"
        lines := lines.push ""
      let some ci := env.find? n | continue
      let kind ← classifyDecl env ci
      let lr := getLineRange env n
      let loc := formatLoc srcPath modName lr
      let userName := (privateToUserName? n).getD n
      let privTag := if isPrivateName n then " *(private)*" else ""
      lines := lines.push s!"- **`{shortName rootNs userName}`** `{kind.label}`{privTag} — `{loc}`"
      if cfg.compact then
        continue
      if showBody then
        match srcPath, lr with
        | some p, some (s, e) =>
          if let some snippet ← readSourceSnippet p s e cfg.maxBodyLines then
            lines := lines.push "```lean"
            lines := lines.push snippet
            lines := lines.push "```"
          else
            let sig ← runMeta (formatDeclClean n kind) rootNs
            lines := lines.push "```lean"
            lines := lines.push sig
            lines := lines.push "```"
        | _, _ =>
          let sig ← runMeta (formatDeclClean n kind) rootNs
          lines := lines.push "```lean"
          lines := lines.push sig
          lines := lines.push "```"
      else if kind.isTypeDecl then
        let sig ← runMeta (formatDeclClean n kind (includeDoc := true)) rootNs
        lines := lines.push "```lean"
        if let some doc ← getDeclDoc? env n then
          let dc := formatDocComment doc
          if !dc.isEmpty then lines := lines.push dc
        lines := lines.push sig
        lines := lines.push "```"
      else
        let sig ← runMeta (formatDeclClean n kind (showAbbrevRhs := true) (includeDoc := true)) rootNs
        lines := lines.push s!"  `{sig.replace "\n" " "}`"
    return lines

  out := out ++ (← emitTcbBucket "TCB Data Types" sortedTypes false)
  out := out ++ (← emitTcbBucket "TCB Specification Predicates" sortedPreds cfg.includeBodies)
  out := out ++ (← emitTcbBucket "TCB Specification Definitions" sortedDefs cfg.includeBodies)
  if !sortedOpaques.isEmpty then
    out := out ++ (← emitTcbBucket "Opaque Black-Box Declarations (Bodies Excluded)" sortedOpaques false)
  if cfg.includeInstances then
    out := out ++ (← emitTcbBucket "TCB Typeclass Instances" sortedInsts false)

  if !res.externalConsts.isEmpty then
    let extSorted := res.externalConsts.qsort (fun a b => a.toString < b.toString)
    out := out.push ""
    out := out.push s!"## External / Core Primitives ({extSorted.size})"
    out := out.push ""
    out := out.push (", ".intercalate (extSorted.toList.map fun n => s!"`{n}`"))

  return "\n".intercalate out.toList ++ "\n"

/-! ## 4. `deps`: Declaration-Level Dependency Slice (`uses` / `used-by`) -/

private def directSemanticUses (env : Environment) (n : Name) (includeProofs : Bool) : NameSet := Id.run do
  let some ci := env.find? n | return {}
  let mut raw : Array Name := ci.type.getUsedConstants
  match ci with
  | .inductInfo iv =>
    for ctor in iv.ctors do
      if let some cInfo := env.find? ctor then
        raw := raw ++ cInfo.type.getUsedConstants
  | .defnInfo di =>
    raw := raw ++ di.value.getUsedConstants
  | .thmInfo ti =>
    if includeProofs then
      raw := raw ++ ti.value.getUsedConstants
  | _ => pure ()
  -- Also expand one level through compiler-internal matchers/helpers so real uses appear.
  let mut out : NameSet := {}
  let mut work : Array Name := raw
  let mut seen : NameSet := ({} : NameSet).insert n
  let mut i : Nat := 0
  while i < work.size do
    let c := work[i]!
    i := i + 1
    if seen.contains c then continue
    seen := seen.insert c
    for r in resolveSemanticRefs env c do
      if r == n then continue
      if isTransparentHelper env r then
        if let some (.defnInfo di) := env.find? r then
          for sub in di.value.getUsedConstants do
            if !seen.contains sub then work := work.push sub
      else
        out := out.insert r
  return out

def renderDeps (env : Environment) (cfg : DepsConfig) : CoreM String := do
  let some targetInfo := env.find? cfg.target | throwError "unknown declaration: {cfg.target}"
  let rootNs := commonRootNs cfg.prefixes (if cfg.explicitMods.isEmpty then [cfg.target.getRoot] else cfg.explicitMods)
  let prefixes := if cfg.prefixes.isEmpty then [cfg.target.getRoot] else cfg.prefixes
  let targetMod := definingModule? env cfg.target |>.getD .anonymous
  let targetSrc ← findSourceFile cfg.srcRoots targetMod
  let targetKind ← classifyDecl env targetInfo

  let mut out : Array String := #[]
  out := out.push s!"# Declaration Dependencies — `{cfg.target}`"
  out := out.push ""
  out := out.push s!"- **Kind:** `{targetKind.label}` · **Location:** `{formatLoc targetSrc targetMod (getLineRange env cfg.target)}`"
  out := out.push s!"- **Direction:** `{if cfg.usedBy then "used-by" else "uses"}` · **Proof edges:** `{cfg.includeProofs}`"
  out := out.push ""

  if !cfg.usedBy then
    -- BFS up to `maxDepth` in the forward `uses` direction.
    let mut visited : NameSet := ({} : NameSet).insert cfg.target
    let mut frontier : Array Name := #[cfg.target]
    for depth in [1 : cfg.maxDepth + 1] do
      let mut nextLocal : Array Name := #[]
      let mut nextExt : Array Name := #[]
      for cur in frontier do
        let uses := directSemanticUses env cur cfg.includeProofs
        for u in uses.toArray do
          if visited.contains u then continue
          visited := visited.insert u
          let uMod := definingModule? env u |>.getD .anonymous
          let uUser := (privateToUserName? u).getD u
          if matchesPrefixes prefixes uMod || matchesPrefixes prefixes uUser then
            nextLocal := nextLocal.push u
          else
            nextExt := nextExt.push u
      let sortedLocal := nextLocal.qsort fun a b => a.toString < b.toString
      out := out.push s!"## Depth {depth} ({sortedLocal.size} local, {nextExt.size} external)"
      out := out.push ""
      for u in sortedLocal do
        let some ui := env.find? u | continue
        let k ← classifyDecl env ui
        let uMod := definingModule? env u |>.getD .anonymous
        let uSrc ← findSourceFile cfg.srcRoots uMod
        let loc := formatLoc uSrc uMod (getLineRange env u)
        out := out.push s!"- `{shortName rootNs ((privateToUserName? u).getD u)}` `{k.label}` (`{loc}`)"
      if !nextExt.isEmpty && depth == 1 then
        let extSorted := nextExt.qsort (fun a b => a.toString < b.toString)
        out := out.push s!"- *External:* {", ".intercalate (extSorted.toList.map fun n => s!"`{n}`")}"
      out := out.push ""
      frontier := sortedLocal
      if frontier.isEmpty then break
  else
    -- Reverse scan: find every user declaration in selected modules whose type (or body/proof) mentions `cfg.target`.
    let mods ← collectModuleSummaries env prefixes cfg.explicitMods cfg.allMods
      cfg.includePrivate false cfg.srcRoots
    let mut inType : Array DeclSummary := #[]
    let mut inBodyOnly : Array DeclSummary := #[]
    for m in mods do
      for d in m.decls do
        if d.name == cfg.target then continue
        let typeUses := directSemanticUses env d.name false
        if typeUses.contains cfg.target then
          inType := inType.push d
        else if cfg.includeProofs then
          let allUses := directSemanticUses env d.name true
          if allUses.contains cfg.target then
            inBodyOnly := inBodyOnly.push d
    out := out.push s!"## Referenced in Type/Definition ({inType.size})"
    out := out.push ""
    for d in inType do
      let srcPath ← findSourceFile cfg.srcRoots d.modName
      let loc := formatLoc srcPath d.modName d.lineRange
      out := out.push s!"- `{shortName rootNs d.userName}` `{d.kind.label}` (`{loc}`)"
    if cfg.includeProofs then
      out := out.push ""
      out := out.push s!"## Referenced in Proof Only ({inBodyOnly.size})"
      out := out.push ""
      for d in inBodyOnly do
        let srcPath ← findSourceFile cfg.srcRoots d.modName
        let loc := formatLoc srcPath d.modName d.lineRange
        out := out.push s!"- `{shortName rootNs d.userName}` `{d.kind.label}` (`{loc}`)"
    out := out.push ""

  return "\n".intercalate out.toList ++ "\n"

end LeanOverview
