import LambekStd.LinBuf
import LambekStd.Io

namespace Hello
open LambekStd

def greeting : ByteArray := "Hello, world! (Lean 4)\n".toUTF8

def writeStdout (r : RoBytes) : BaseIO Bool := do
  let some buf := LinBuf.alloc r.len | return false
  let (buf, ok) ← Io.writeAllStdout (buf.copyFromRo r 0 r.len)
  return buf.freeThen ok

def runMain : BaseIO UInt64 := do
  if ← writeStdout (RoBytes.ofByteArray greeting) then return 0 else return 1

end Hello
