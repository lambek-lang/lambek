import LambekZip.Zlib
import LambekZip.ZlibEnc
import LambekStd.Io

namespace LambekZip.Main
open LambekStd

private def decode (mode : UInt8) (src : RoBytes) (cap : UInt64) : Option LinBuf :=
  if mode = 0 then inflateRaw src cap
  else if mode = 1 then inflateZlib src cap
  else inflateGzip src cap

private def decodeInto (mode : UInt8) (src : RoBytes) (cap : UInt64)
    (sc : InflateScratch) (out : LinBuf) : InflateResult :=
  if mode = 0 then inflateRawInto src cap sc out
  else if mode = 1 then inflateZlibInto src cap sc out
  else inflateGzipInto src cap sc out

private def encode (mode : UInt8) (src : RoBytes) (level : UInt64) : Option LinBuf :=
  if mode = 0 then deflateRaw src level
  else if mode = 1 then deflateZlib src level
  else deflateGzip src level

private def encodeInto (mode : UInt8) (src : RoBytes) (level : UInt64)
    (sc : DeflateScratch) (out : LinBuf) : Deflate.Into :=
  if mode = 0 then deflateRawInto src level sc out
  else if mode = 1 then deflateZlibInto src level sc out
  else deflateGzipInto src level sc out

private def benchmarkDecodeLoop (mode : UInt8) (src : RoBytes) (n last : UInt64)
    (sc : InflateScratch) (out : LinBuf) : Option UInt64 :=
  if n = 0 then sc.freeThen (out.freeThen (some last)) else
  match decodeInto mode src 67108864 sc out with
  | none => none
  | some (sc, out) =>
    let len := out.len
    benchmarkDecodeLoop mode src (n-1) len sc out
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def benchmarkEncodeLoop (mode : UInt8) (src : RoBytes) (level n last : UInt64)
    (sc : DeflateScratch) (out : LinBuf) : Option UInt64 :=
  if n = 0 then sc.freeThen (out.freeThen (some last)) else
  match encodeInto mode src level sc out with
  | none => none
  | some (sc, out) =>
    let len := out.len
    benchmarkEncodeLoop mode src level (n-1) len sc out
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def writeResult (res : Option LinBuf) : BaseIO UInt64 := do
  match res with
  | none => return 1
  | some out =>
    let (out, ok) ← Io.writeAllStdout out
    return out.freeThen (if ok then 0 else 2)

private def benchDecode (mode : UInt8) (src : RoBytes) (iters : UInt64) : BaseIO UInt64 := do
  match InflateScratch.alloc () with
  | none => return 2
  | some sc =>
    match LinBuf.alloc 67108864 with
    | none => return sc.freeThen 2
    | some out =>
      let some (sc, out) := decodeInto mode src 67108864 sc out | return 1
      let start ← Io.monoNanos
      match benchmarkDecodeLoop mode src iters 0 sc out with
      | none => return 1
      | some len =>
        let stop ← Io.monoNanos
        Io.emitU64 (stop - start)
        Io.emitU64 len
        return 0

private def benchEncode (mode : UInt8) (src : RoBytes) (level iters : UInt64) : BaseIO UInt64 := do
  match DeflateScratch.alloc () with
  | none => return 2
  | some sc =>
    match LinBuf.alloc (Deflate.capacity src) with
    | none => return sc.freeThen 2
    | some out =>
      let some (sc, out) := encodeInto mode src level sc out | return 1
      let start ← Io.monoNanos
      match benchmarkEncodeLoop mode src level iters 0 sc out with
      | none => return 1
      | some len =>
        let stop ← Io.monoNanos
        Io.emitU64 (stop - start)
        Io.emitU64 len
        return 0

private def request (b : LinBuf) : BaseIO UInt64 := do
  if b.len < 8 then return b.freeThen 2
  -- Transfer the input cell to the function-local read-only pool.
  let input := b.toRoBytes
  -- The three reserved bytes above the mode must be zero.
  let mode := input.readU32LE 0
  let param := (input.readU32LE 4).toUInt64
  let src := input.slice 8 (input.len - 8)
  if mode ≤ 2 then
    let cap := if param = 0 then 67108864 else param
    writeResult (decode mode.toUInt8 src cap)
  else if mode ≤ 5 then
    if param > 9 then return 2
    writeResult (encode (mode - 3).toUInt8 src param)
  else if mode ≥ 16 && mode ≤ 18 then
    let iters := if param = 0 then 1 else param
    benchDecode (mode - 16).toUInt8 src iters
  else if mode ≥ 19 && mode ≤ 21 then
    -- Benchmark encoding reserves the high byte for the level (0 defaults to 6).
    let level := param >>> 24
    if level > 9 then return 2
    let rawIters := param &&& 0x00FFFFFF
    let iters := if rawIters = 0 then 1 else rawIters
    benchEncode (mode - 19).toUInt8 src level iters
  else
    return 2

def runMain : BaseIO UInt64 := do
  match ← Io.readAllStdin 134217728 with
  | none => return 2
  | some b => request b

end LambekZip.Main

def main : IO UInt32 := do
  let rc ← LambekZip.Main.runMain
  return rc.toUInt32
