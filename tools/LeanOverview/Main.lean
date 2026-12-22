import Lean
import LeanOverview.Env
import LeanOverview.Format
import LeanOverview.Analysis

open Lean LeanOverview

private def usageText : String :=
  "usage: lean-overview <command> <Module...> [options]\n" ++
  "\n" ++
  "Commands:\n" ++
  "  index <Module...>          Bottom-up module dependency layers & declaration counts\n" ++
  "  iface <Module...>          Proof-stripped module interface summary (types, preds, defs, theorems)\n" ++
  "  tcb   <Module...> --decl N Semantic TCB & statement-cone audit for target theorem(s)\n" ++
  "  deps  <Module...> --decl N Declaration dependency slice (uses / --used-by)\n" ++
  "\n" ++
  "Common options:\n" ++
  "  --prefix <Name>            Limit local scope to namespace/module prefix (repeatable)\n" ++
  "  --all-modules              Include all transitively imported modules\n" ++
  "  --lib <Dir>                Additional .olean search directory (repeatable)\n" ++
  "  --src-root <Dir>           Additional .lean source root for file/line resolution (repeatable)\n" ++
  "  --include-private          Include private declarations\n" ++
  "  --include-instances        Include boilerplate typeclass instances (DecidableEq, Repr, ...)\n" ++
  "  -o <File>                  Write output to file instead of stdout\n" ++
  "\n" ++
  "Command-specific options:\n" ++
  "  index: --axioms            Audit axioms used across all listed declarations\n" ++
  "  iface: --types-only | --defs-only | --thms-only | --filter <Substr> | --no-doc | --out-dir <Dir>\n" ++
  "         --no-pred-bodies | --max-pred-lines <N> | --def-bodies | --max-def-lines <N> | --source-order\n" ++
  "  tcb:   --decl <Name> (repeatable) | --opaque <Name> (repeatable) | --compact | --bodies | --max-body-lines <N>\n" ++
  "  deps:  --decl <Name> | --used-by | --proofs | --depth <N>\n"

private structure CliArgs where
  cmd : String := ""
  modules : List Name := []
  prefixes : List Name := []
  decls : List Name := []
  opaques : List Name := []
  extraLibs : List System.FilePath := []
  extraSrcRoots : List System.FilePath := []
  outFile : Option System.FilePath := none
  outDir : Option System.FilePath := none
  allMods : Bool := false
  checkAxioms : Bool := false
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
  includeBodies : Bool := false
  compact : Bool := false
  maxBodyLines : Nat := 40
  usedBy : Bool := false
  includeProofs : Bool := false
  maxDepth : Nat := 2

private def parseName (s : String) : Name :=
  s.toName

private def parseOpts (args : List String) (acc : CliArgs) : Except String CliArgs :=
  match args with
  | [] => .ok acc
  | "--prefix" :: p :: rest =>
    parseOpts rest { acc with prefixes := acc.prefixes ++ [parseName p] }
  | "--decl" :: d :: rest =>
    parseOpts rest { acc with decls := acc.decls ++ [parseName d] }
  | "--opaque" :: o :: rest =>
    parseOpts rest { acc with opaques := acc.opaques ++ [parseName o] }
  | "--lib" :: dir :: rest =>
    parseOpts rest { acc with extraLibs := acc.extraLibs ++ [System.FilePath.mk dir] }
  | "--src-root" :: dir :: rest =>
    parseOpts rest { acc with extraSrcRoots := acc.extraSrcRoots ++ [System.FilePath.mk dir] }
  | "-o" :: f :: rest =>
    parseOpts rest { acc with outFile := some (System.FilePath.mk f) }
  | "--out-dir" :: d :: rest =>
    parseOpts rest { acc with outDir := some (System.FilePath.mk d) }
  | "--filter" :: sub :: rest =>
    parseOpts rest { acc with nameFilter := some sub }
  | "--max-body-lines" :: nStr :: rest =>
    match nStr.toNat? with
    | some n => parseOpts rest { acc with maxBodyLines := n }
    | none   => .error s!"invalid integer for --max-body-lines: {nStr}"
  | "--max-pred-lines" :: nStr :: rest =>
    match nStr.toNat? with
    | some n => parseOpts rest { acc with maxPredLines := n }
    | none   => .error s!"invalid integer for --max-pred-lines: {nStr}"
  | "--max-def-lines" :: nStr :: rest =>
    match nStr.toNat? with
    | some n => parseOpts rest { acc with maxDefLines := n }
    | none   => .error s!"invalid integer for --max-def-lines: {nStr}"
  | "--no-pred-bodies" :: rest =>
    parseOpts rest { acc with includePredBodies := false }
  | "--def-bodies" :: rest =>
    parseOpts rest { acc with includeDefBodies := true }
  | "--source-order" :: rest =>
    parseOpts rest { acc with sourceOrder := true }
  | "--depth" :: nStr :: rest =>
    match nStr.toNat? with
    | some n => parseOpts rest { acc with maxDepth := n }
    | none   => .error s!"invalid integer for --depth: {nStr}"
  | "--all-modules" :: rest =>
    parseOpts rest { acc with allMods := true }
  | "--axioms" :: rest =>
    parseOpts rest { acc with checkAxioms := true }
  | "--include-private" :: rest =>
    parseOpts rest { acc with includePrivate := true }
  | "--include-instances" :: rest =>
    parseOpts rest { acc with includeInstances := true }
  | "--no-doc" :: rest =>
    parseOpts rest { acc with includeDoc := false }
  | "--types-only" :: rest =>
    parseOpts rest { acc with typesOnly := true }
  | "--defs-only" :: rest =>
    parseOpts rest { acc with defsOnly := true }
  | "--thms-only" :: rest =>
    parseOpts rest { acc with thmsOnly := true }
  | "--bodies" :: rest =>
    parseOpts rest { acc with includeBodies := true }
  | "--compact" :: rest =>
    parseOpts rest { acc with compact := true }
  | "--used-by" :: rest =>
    parseOpts rest { acc with usedBy := true }
  | "--proofs" :: rest =>
    parseOpts rest { acc with includeProofs := true }
  | arg :: rest =>
    if arg.startsWith "-" then
      .error s!"unknown option: {arg}\n\n{usageText}"
    else
      parseOpts rest { acc with modules := acc.modules ++ [parseName arg] }

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["-h"] | ["--help"] | ["help"] =>
    IO.print usageText
    return 0
  | cmd :: rest =>
    try
      let parsed ← IO.ofExcept (parseOpts rest { cmd := cmd })
      if parsed.modules.isEmpty then
        throw <| IO.userError s!"missing <Module...> argument\n\n{usageText}"
      let env ← loadModules parsed.modules parsed.extraLibs
      let srcRoots ← defaultSourceRoots parsed.extraSrcRoots
      let output ← runCore env do
        match cmd with
        | "index" =>
          renderIndex env {
            prefixes := parsed.prefixes
            explicitMods := parsed.modules
            allMods := parsed.allMods
            checkAxioms := parsed.checkAxioms
            includePrivate := parsed.includePrivate
            includeInstances := parsed.includeInstances
            srcRoots := srcRoots
          }
        | "iface" =>
          renderIface env {
            prefixes := parsed.prefixes
            explicitMods := parsed.modules
            allMods := parsed.allMods
            includePrivate := parsed.includePrivate
            includeInstances := parsed.includeInstances
            includeDoc := parsed.includeDoc
            includePredBodies := parsed.includePredBodies
            maxPredLines := parsed.maxPredLines
            includeDefBodies := parsed.includeDefBodies
            maxDefLines := parsed.maxDefLines
            sourceOrder := parsed.sourceOrder
            typesOnly := parsed.typesOnly
            defsOnly := parsed.defsOnly
            thmsOnly := parsed.thmsOnly
            nameFilter := parsed.nameFilter
            outDir := parsed.outDir
            srcRoots := srcRoots
          }
        | "tcb" =>
          renderTcb env {
            targets := parsed.decls
            prefixes := parsed.prefixes
            opaques := parsed.opaques
            includeBodies := parsed.includeBodies
            compact := parsed.compact
            includeInstances := parsed.includeInstances
            maxBodyLines := parsed.maxBodyLines
            srcRoots := srcRoots
          }
        | "deps" =>
          match parsed.decls with
          | [target] =>
            renderDeps env {
              target := target
              prefixes := parsed.prefixes
              explicitMods := parsed.modules
              allMods := parsed.allMods
              usedBy := parsed.usedBy
              includeProofs := parsed.includeProofs
              maxDepth := parsed.maxDepth
              includePrivate := parsed.includePrivate
              srcRoots := srcRoots
            }
          | [] => throwError "deps requires --decl <Name>"
          | _  => throwError "deps accepts a single --decl <Name>"
        | _ =>
          throwError "unknown command '{cmd}'\n\n{usageText}"
      match parsed.outFile with
      | some f => IO.FS.writeFile f output
      | none   => IO.print output
      return 0
    catch e =>
      IO.eprintln s!"lean-overview: {e}"
      return 1
