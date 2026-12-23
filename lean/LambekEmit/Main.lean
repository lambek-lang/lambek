import LambekOracles.CodecBinFast
import LambekOracles.ParCompile
import LambekText.ReadProg
import LambekEmit.EmitLLVM

namespace LambekEmit

private def usage := "Usage: lambek_llvm <input.lirt|input.lirb> --target x86_64|aarch64|arm64-darwin [-o <out.ll>] [--opt] [-j N|--jobs N] [--unsafe-unchecked-cert-plan <file>]\n" ++
  "  --opt runs the verified LambekSpec.Passes.fullOptProg pass before LLVM IR emission."

private def parseCert (s : String) : Except String CertLivePlan := do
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

private def options (arch : Option TargetArch) (out : Option String) (opt : Bool)
    (cert : Option String) (jobs : Option Nat) :
    List String → Option (TargetArch × Option String × Bool × Option String × Nat)
  | [] => arch.map (·, out, opt, cert, jobs.getD 1)
  | "--target" :: name :: rest => do
    guard arch.isNone
    let a ← match name with
      | "x86_64" => some TargetArch.x86_64
      | "aarch64" => some TargetArch.aarch64
      | "arm64-darwin" | "aarch64-darwin" => some TargetArch.aarch64Darwin
      | _ => none
    options (some a) out opt cert jobs rest
  | "-o" :: file :: rest => do
    guard (out.isNone && !file.startsWith "-")
    options arch (some file) opt cert jobs rest
  | "--opt" :: rest => do guard (!opt); options arch out true cert jobs rest
  | "-j" :: n :: rest | "--jobs" :: n :: rest => do
    guard jobs.isNone
    let count ← (LambekOracles.ParCompile.parseJobs n).toOption
    options arch out opt cert (some count) rest
  | "--unsafe-unchecked-cert-plan" :: file :: rest => do
    guard (cert.isNone && !file.startsWith "-")
    options arch out opt (some file) jobs rest
  | _ => none

def run (args : List String) : IO Unit := do
  if args == ["-h"] || args == ["--help"] then return ← IO.println usage
  if args.contains "--cert-plan" then
    throw (IO.userError "use lambek build --cert-plan FILE --cert-decl NAME --kernel-bin BIN with --cert-mod or --cert-kexp for checked erasure")
  let src :: rest := args | throw (IO.userError usage)
  let some (arch, out, opt, certFile, jobs) := options none none false none none rest
    | throw (IO.userError usage)
  let p ← LambekText.readProgFile src LambekOracles.CodecBinFast.decodeProgBytes
  let cert ← match certFile with
    | none => pure []
    | some path => IO.ofExcept (parseCert (← IO.FS.readFile path))
  let (p, cert) ← if opt then
    IO.ofExcept (LambekOracles.ParCompile.optimize jobs p cert)
  else
    pure (p, cert)
  let ir ← IO.ofExcept (emitLLVM p arch cert)
  match out with
  | some file => IO.FS.writeFile file ir
  | none => IO.print ir

end LambekEmit

def main (args : List String) : IO UInt32 := do
  try
    LambekEmit.run args
    return 0
  catch err =>
    IO.eprintln s!"lambek_llvm: {err}"
    return 1
