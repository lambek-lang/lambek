import LambekExtract.Mono
import LambekExtract.ArenaRuntime
import LambekExtract.ArenaRuntime32
import LambekExtract.Isabelle.Frontend
import LambekText.PrintLirt
import LambekEmit.EmitLLVM

namespace LambekExtract

inductive EmitKind where
  | lirt
  | llvm

/-- Index the configuration by extraction mode so the four positional
renderer arguments remain independent of the front end. -/
structure ExtractConfig (arena : Bool := false) where
  entry : Lean.Name
  opt : Bool := false
  emit : EmitKind := .lirt
  arch : LambekEmit.TargetArch := .x86_64
  wordWidth : LambekSpec.WordWidth := .w64

def ExtractConfig.arena {mode : Bool} (_ : ExtractConfig mode) : Bool := mode

def extractProgWithNames (entry : Lean.Name) (opt : Bool := false) (arena : Bool := false)
    (ww : LambekSpec.WordWidth := .w64) :
    Lean.CoreM (Except String (LambekSpec.Prog × LambekText.DebugNames)) := do
  if arena then
    let source ← monomorphize entry true ww
    let rtMod := if ww == .w32 then `LambekExtract.ArenaRuntime32 else `LambekExtract.ArenaRuntime
    let rtRoot := if ww == .w32 then ``ArenaRuntime32.exports else ``ArenaRuntime.exports
    let helpers ← loadModule rtMod [] (monomorphize rtRoot false ww)
    return do
      let (p, names) ← buildArenaProgWithNames (← source) (← helpers) ww
      if !opt then return (p, names)
      let q := LambekSpec.Passes.fullOptProg p
      LambekSpec.verifyProg q
      return (q, names)
  return (← monomorphize entry false ww).bind (buildVerifiedProgWithNames · opt ww)

def extractProg (entry : Lean.Name) (opt : Bool := false) (arena : Bool := false)
    (ww : LambekSpec.WordWidth := .w64) :
    Lean.CoreM (Except String LambekSpec.Prog) :=
  return (← extractProgWithNames entry opt arena ww).map Prod.fst

def extractFromThingolWithNames (path : System.FilePath) (entry? : Option String) (opt : Bool) :
    IO (Except String (List (Lean.Name × LambekSpec.Prog × LambekText.DebugNames))) := do
  try return buildThingolProgsWithNames (← IO.FS.readFile path) entry? opt
  catch err => return .error err.toString

def extractFromThingol (path : System.FilePath) (entry? : Option String) (opt : Bool) :
    IO (Except String (List (Lean.Name × LambekSpec.Prog))) := do
  try return buildThingolProgs (← IO.FS.readFile path) entry? opt
  catch err => return .error err.toString

def renderOutput {arena : Bool} (cfg : ExtractConfig arena) (prog : LambekSpec.Prog)
    (names : LambekText.DebugNames := {}) : Except String String :=
  match cfg.emit with
  | .lirt => .ok (LambekText.printLirt prog names)
  | .llvm => LambekEmit.emitLLVM prog cfg.arch

private def extract {arena : Bool} (cfg : ExtractConfig arena) : Lean.CoreM (Except String String) := do
  return (← extractProgWithNames cfg.entry cfg.opt arena cfg.wordWidth).bind fun (p, names) =>
    renderOutput cfg p names

def extractFromModule {arena : Bool} (mod : Lean.Name) (extraPaths : List System.FilePath)
    (cfg : ExtractConfig arena) : IO (Except String String) := do
  try loadModule mod extraPaths (extract cfg)
  catch err => return .error err.toString

def extractFromFile {arena : Bool} (path : System.FilePath) (extraPaths : List System.FilePath)
    (cfg : ExtractConfig arena) : IO (Except String String) := do
  try loadFile path extraPaths (extract cfg)
  catch err => return .error err.toString

end LambekExtract
