import LambekExtract.Emit
import LambekSpec.CodecBin

namespace LambekExtract

private def usage := "Usage: lambek_extract <source> [options]\n" ++
  "  (--module <ModName> | --file <Path.lean>) --entry <DeclName>\n" ++
  "  --thingol <Path.thingol> [--entry <ConstName>] (use --out /dev/null to check all entries)\n" ++
  "  [--emit lirt|lirb|ll] [--arch x86_64|aarch64] [--word-width w64|w32] [--opt] [--out <Path>] [--lean-path <Dir>]...\n" ++
  "  [--arena] (Lean sources only)\n" ++
  "Defaults to lirt on stdout, w64 word width, and x86_64 for LLVM. Search includes .lake/build/lib/lean."

private inductive Source where
  | mod (name : Lean.Name)
  | file (path : System.FilePath)
  | thingol (path : System.FilePath)

private inductive Format where
  | text (kind : EmitKind)
  | lirb

private structure Options where
  src : Option Source := none
  entry : Option String := none
  opt : Bool := false
  arena : Bool := false
  format : Format := .text .lirt
  arch : LambekEmit.TargetArch := .x86_64
  wordWidth : LambekSpec.WordWidth := .w64
  out : Option System.FilePath := none
  paths : List System.FilePath := []
  seen : List String := []

private def parse (o : Options) : List String → Except String Options
  | [] => do
    if o.src.isNone then throw "expected --module, --file or --thingol"
    return o
  | "--arena" :: rest => do
    if o.arena then throw "duplicate --arena"
    parse { o with arena := true } rest
  | "--opt" :: rest => do
    if o.opt then throw "duplicate --opt"
    parse { o with opt := true } rest
  | flag :: rest => do
    unless ["--module","--file","--thingol","--entry","--emit","--arch","--word-width","--out","--lean-path"].contains flag do
      throw s!"unknown argument {flag}"
    let v :: tail := rest | throw s!"missing value for {flag}"
    if v.isEmpty || v.startsWith "-" then throw s!"missing value for {flag}"
    if flag != "--lean-path" && o.seen.contains flag then throw s!"duplicate {flag}"
    if ["--module","--file","--thingol"].contains flag && o.src.isSome then
      throw "choose exactly one of --module, --file or --thingol"
    let o := { o with seen := flag :: o.seen }
    let next ← match flag, v with
      | "--module", _ => pure { o with src := some (.mod v.toName) }
      | "--file", _ => pure { o with src := some (.file v) }
      | "--thingol", _ => pure { o with src := some (.thingol v) }
      | "--entry", _ => pure { o with entry := some v }
      | "--emit", "lirt" => pure { o with format := .text .lirt }
      | "--emit", "lirb" => pure { o with format := .lirb }
      | "--emit", "ll" => pure { o with format := .text .llvm }
      | "--arch", "x86_64" => pure { o with arch := .x86_64 }
      | "--arch", "aarch64" => pure { o with arch := .aarch64 }
      | "--word-width", "w64" => pure { o with wordWidth := .w64 }
      | "--word-width", "w32" => pure { o with wordWidth := .w32 }
      | "--out", _ => pure { o with out := some v }
      | "--lean-path", _ => pure { o with paths := v :: o.paths }
      | _, _ => throw s!"invalid value for {flag}: {v}"
    parse next tail

def run (args : List String) : IO Unit := do
  if args.contains "-h" || args.contains "--help" then return ← IO.println usage
  let opts ← IO.ofExcept (parse {} args)
  if opts.arena && (opts.src matches some (.thingol _)) then
    throw (IO.userError "--arena requires a Lean source")
  let leanSource := fun (load : Lean.CoreM (Except String (LambekSpec.Prog × LambekText.DebugNames)) →
      IO (Except String (LambekSpec.Prog × LambekText.DebugNames))) => do
    let some name := opts.entry | throw (IO.userError "missing --entry")
    let entry := name.toName
    let (prog, names) ← IO.ofExcept (← load (extractProgWithNames entry opts.opt opts.arena opts.wordWidth))
    pure [(entry, prog, names)]
  let programs ← match opts.src with
    | some (.thingol path) => IO.ofExcept (← extractFromThingolWithNames path opts.entry opts.opt)
    | some (.mod mod) => leanSource (loadModule mod opts.paths.reverse)
    | some (.file path) => leanSource (loadFile path opts.paths.reverse)
    | none => throw (IO.userError usage)
  let [(entry, prog, names)] := programs | do
    if opts.out == some "/dev/null" then return
    throw (IO.userError "multiple Thingol entries, select one with --entry <ConstName>")
  let output ← match opts.format with
    | .lirb => pure (LambekSpec.CodecBin.encodeProg prog)
    | .text kind => do
      let cfg : ExtractConfig := ⟨entry, opts.opt, kind, opts.arch, opts.wordWidth⟩
      pure (← IO.ofExcept (renderOutput cfg prog names)).toUTF8
  match opts.out with
  | none => (← IO.getStdout).write output
  | some path => IO.FS.writeBinFile path output

end LambekExtract

def main (args : List String) : IO UInt32 := do
  try
    LambekExtract.run args
    return 0
  catch err =>
    IO.eprintln s!"lambek_extract: {err}"
    return 1
