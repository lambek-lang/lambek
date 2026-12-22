import Lean.Elab.Import
import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.ToDecl

namespace LambekExtract
open Lean Compiler LCNF

/-- Run only through saveBase. The next phase discards the type arguments. -/
def getBaseDecl (n : Name) : CoreM (Decl .pure) := do
  if let some d ← getBaseDecl? n then return d
  let _ ← getConstInfo n
  CompilerM.run do
    let mut ds := #[← toDecl n]
    for p in builtinPassManager.basePasses do
      if h : p.phase = .base then
        if h' : p.phaseOut = .base then
          let out ← p.run (h.symm ▸ ds)
          ds := cast (congrArg (fun ph : Phase => Array (Decl ph.toPurity)) h') out
      if p.name == `saveBase then break
  let some d ← getBaseDecl? n | throwError "no LCNF .base body for {n}"
  return d

private def runModule (mod : Name) (act : CoreM α) : IO α := do
  let env ← importModules #[{ module := mod, importAll := true }] {}
    (loadExts := false) (level := .private)
  let ctx : Core.Context := { fileName := mod.toString, fileMap := default }
  return (← act.toIO ctx { env }).1

/-- Resolve ordinary compiled imports through Lean's search path. Compile
missing sibling modules with the same source root and a temporary output
tree, in dependency order. Lean diagnoses all other import failures. -/
private partial def compileFile (root dir tmp : System.FilePath) (paths : SearchPath)
    (src dest : System.FilePath) (parents : List Name) : IO Unit := do
  let (imports,_,_) ← Elab.parseImports (← IO.FS.readFile src) src.toString
  for imp in imports do
    let n := imp.module
    if (← paths.findModuleWithExt "olean" n).isSome then continue
    let sibling := modToFilePath dir n "lean"
    if !(← sibling.pathExists) then continue
    if parents.contains n then throw <| IO.userError s!"cyclic import {n}"
    compileFile root dir tmp paths sibling (modToFilePath tmp n "olean") (n::parents)
  if let some parent := dest.parent then IO.FS.createDirAll parent
  let out ← IO.Process.output {
    cmd := (root / "bin" / "lean").toString
    args := #["-j1", "-R", dir.toString, "-o", dest.toString, src.toString]
    env := #[("LEAN_PATH", some (System.SearchPath.toString paths))] }
  if out.exitCode != 0 then throw <| IO.userError (out.stdout ++ out.stderr)

def getInductiveInfo? (n : Name) : CoreM (Option InductiveVal) := do
  let some (.inductInfo info) := (← getEnv).find? n | return none
  return some info

private def withPaths (extra : SearchPath) (run : System.FilePath → IO α) : IO α := do
  let previous ← searchPathRef.get
  try
    let root ← findSysroot
    initSearchPath root
    searchPathRef.modify fun paths => extra ++ [⟨".lake/build/lib/lean"⟩] ++ paths
    run root
  finally
    searchPathRef.set previous

def loadModule (mod : Name) (extraPaths : List System.FilePath := []) (act : CoreM α) : IO α :=
  withPaths extraPaths fun _ => runModule mod act

def loadFile (path : System.FilePath) (extraPaths : List System.FilePath := [])
    (act : CoreM α) : IO α :=
  withPaths extraPaths fun root => do
    let src ← IO.FS.realPath path
    let dir := src.parent.getD "."
    let name := src.fileStem.getD "Input"
    IO.FS.withTempDir fun tmp => do
      let paths := tmp :: dir :: (← searchPathRef.get)
      compileFile root dir tmp paths src (tmp / (name ++ ".olean")) [name.toName]
      searchPathRef.set paths
      runModule (.str .anonymous name) act

end LambekExtract
