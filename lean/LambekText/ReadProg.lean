import LambekText.ParseLirt
import LambekSpec.CodecBin

namespace LambekText
open LambekSpec

/-- Select the wire format by extension. Backends can supply their cursor decoder.
Keep verification separate so the VM can also run raw programs. -/
def readProgFile (path : System.FilePath)
    (decode : ByteArray → Except String Prog := CodecBin.decodeProg) : IO Prog := do
  match path.extension with
  | some "lirt" =>
    let some text := String.fromUTF8? (← IO.FS.readBinFile path)
      | throw (IO.userError s!"{path}: invalid UTF-8 LIRT")
    IO.ofExcept (parseLirt text)
  | some "lirb" => IO.ofExcept (decode (← IO.FS.readBinFile path))
  | _ => throw (IO.userError s!"{path}: expected .lirt or .lirb input")

end LambekText
