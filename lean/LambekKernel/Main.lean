import LambekKernel.Cli
import LambekKernel.EnvCheck
import LambekStd.Io

namespace LambekKernel.Main
open LambekStd EnvCheck

def lkrnMagic : UInt32 := 0x4e524b4c

def checkStdin (src : RoBytes) (threadsLog2 : UInt32) : Verdict :=
  checkKexp src threadsLog2 ⟨RoBytes.empty, RoBytes.empty, RoBytes.empty, none, false⟩

def benchLoop (src : RoBytes) (threadsLog2 : UInt32) (iters lastDecls : UInt64) :
    UInt64 × UInt64 :=
  if iters = 0 then (0, lastDecls) else
  let ⟨rc, nd, _⟩ := checkStdin src threadsLog2
  if rc != 0 then (rc, nd) else
  benchLoop src threadsLog2 (iters - 1) nd
termination_by iters.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] def checkKexpBuf (b : LinBuf) (off : UInt64) (threadsLog2 : UInt32) :
    UInt64 × UInt64 :=
  let src := b.toRoBytes
  let v := checkStdin (src.slice off (src.len-off)) threadsLog2
  (v.rc, v.count)

@[noinline] def benchRepeated (b : LinBuf) (threadsLog2 iters : UInt32) :
    UInt64 × UInt64 :=
  let input := b.toRoBytes
  benchLoop (input.slice 16 (input.len-16)) threadsLog2 iters.toUInt64 0

def handleInput (b : LinBuf) (threads : Option UInt32) : BaseIO UInt64 := do
  if b.len >= 16 && b.readU32LE 0 == lkrnMagic then
    let mode := b.readU32LE 4
    let threadsLog2 := b.readU32LE 8
    let iters := b.readU32LE 12
    if threadsLog2 > 3 || mode > 1 then return b.freeThen 3
    let threadsLog2 := threads.getD threadsLog2
    if mode == 0 then
      let (rc, _) := checkKexpBuf b 16 threadsLog2
      return rc
    let t0 ← Io.monoNanos
    let (rc, nd) := if iters <= 1 then checkKexpBuf b 16 threadsLog2 else
      benchRepeated b threadsLog2 iters
    if rc != 0 then return rc
    let t1 ← Io.monoNanos
    Io.emitU64 (t1 - t0)
    Io.emitU64 nd
    return 0
  else
    let (rc, _) := checkKexpBuf b 0 (threads.getD 0)
    return rc

def runStdin (threads : Option UInt32) : BaseIO UInt64 := do
  match ← Io.readAllStdin 4294967312 with
  | none => return 3
  | some b => handleInput b threads

def runMain : BaseIO UInt64 := do
  let argc ← Io.argc
  if argc <= 1 then return ← runStdin none
  -- A lone thread selector applies to the stdin protocol, including LKRN frames.
  if argc == 3 then
    let some flag ← Cli.argument 1 | return 3
    if Cli.eqBytes flag.toRoBytes (RoBytes.ofByteArray Cli.threadsArg) then
      let some value ← Cli.argument 2 | return 3
      let t := Cli.threads value.toRoBytes
      if t > 3 then return 3
      return ← runStdin (some t)
  Cli.run argc

end LambekKernel.Main

def main : IO UInt32 := do
  let rc ← LambekKernel.Main.runMain
  return rc.toUInt32
