import LambekBackend.EmitWasm
import LambekOracles.CodecBinFast
import LambekText.ReadProg
import LambekSpec.Passes.OptPipeline

namespace LambekEmit.Wasm

private def usage := "Usage: lambek_wasm [--no-opt] [--unsafe-unchecked-cert-plan <file>] -o <out.wasm> <in.lirt|in.lirb>"

private def parseCert (s : String) : Except String (List (LambekSpec.FuncId × List Nat × Nat)) := do
  let mut out := #[]
  for (line, i) in (s.splitOn "\n").zipIdx do
    let row := ((line.splitOn "#").headD "").splitToList Char.isWhitespace |>.filter (!·.isEmpty)
    if row.isEmpty then continue
    let err := s!"invalid certificate site on line {i + 1}"
    let [fn, path, arm] := row | throw err
    let some f := fn.toNat? | throw err
    let some a := arm.toNat? | throw err
    let some steps := if path == "-" then some [] else (path.splitOn ",").mapM String.toNat?
      | throw err
    out := out.push (f, steps, a)
  return out.toList

private def parseArgs (opt : Bool) (cert : Option String) :
    List String → Option (Bool × Option String × String × String)
  | "--no-opt" :: rest => if opt then parseArgs false cert rest else none
  | "--unsafe-unchecked-cert-plan" :: file :: rest =>
    if cert.isNone && !file.startsWith "-" then parseArgs opt (some file) rest else none
  | ["-o", out, src] => some (opt, cert, out, src)
  | _ => none

def run (args : List String) : IO Unit := do
  if args == ["-h"] || args == ["--help"] then return ← IO.println usage
  if args.contains "--cert-plan" then
    throw (IO.userError "use lambek build --cert-plan FILE --cert-decl NAME --kernel-bin BIN with --cert-mod or --cert-kexp for checked erasure")
  let some (opt, certFile, out, src) := parseArgs true none args | throw (IO.userError usage)
  if out.startsWith "-" || src.startsWith "-" then throw (IO.userError usage)
  if out == src then throw (IO.userError "input and output paths coincide")
  let p ← LambekText.readProgFile src LambekOracles.CodecBinFast.decodeProgBytes
  let cert ← match certFile with
    | none => pure []
    | some path => IO.ofExcept (parseCert (← IO.FS.readFile path))
  let (p, cert) ← if opt then do
    IO.ofExcept (LambekSpec.verifyProg p)
    pure (LambekSpec.Passes.fullOptWithPlan p cert)
  else
    pure (p, cert)
  let bytes ← IO.ofExcept (LambekBackend.emitWasm p cert)
  IO.FS.writeBinFile out ⟨bytes.toArray⟩

end LambekEmit.Wasm

def main (args : List String) : IO UInt32 := do
  try
    LambekEmit.Wasm.run args
    return 0
  catch err =>
    IO.eprintln s!"lambek_wasm: {err}"
    return 1
