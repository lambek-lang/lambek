import LambekStd.LinBuf

/-! Pure byte-oriented world transitions and their executable host interface. -/
namespace LambekStd

/-- Owned file mapping. Only the host model materializes a ByteArray. -/
structure RoMap where
  private mk ::
  private bytes : RoBytes

@[noinline] def RoMap.asRoBytes (m : RoMap) : RoBytes := m.bytes
@[noinline] opaque RoMap.close (_ : RoMap) : BaseIO UInt64 := pure 0

namespace Io

def errorCode : UInt64 := UInt64.ofNat (2^64 - 1)

-- The Linux command line is NUL separated, including argv[0].
private opaque args : BaseIO (List (List UInt8)) := do
  match ← (IO.FS.readBinFile "/proc/self/cmdline").toBaseIO with
  | .error _ => return []
  | .ok data => return (data.toList.splitOn 0).dropLast

opaque argc : BaseIO UInt64 := do return (← args).length.toUInt64

private def copyString (dst : LinBuf) (maxLen : UInt64) (src : ByteArray) : LinBuf × UInt64 :=
  if src.size > (min dst.cap maxLen).toNat then (dst, errorCode)
  else (⟨src, dst.cap⟩, src.size.toUInt64)

opaque argv (idx : UInt64) (dst : LinBuf) (maxLen : UInt64) : BaseIO (LinBuf × UInt64) := do
  let some bytes := (← args)[idx.toNat]? | return (dst, errorCode)
  return copyString dst maxLen bytes.toByteArray

opaque getenv (name : RoBytes) (dst : LinBuf) (maxLen : UInt64) : BaseIO (LinBuf × UInt64) := do
  let some key := String.fromUTF8? name.data | return (dst, errorCode)
  if key.isEmpty || key.contains '\x00' || key.contains '=' then return (dst, errorCode)
  let some value ← IO.getEnv key | return (dst, errorCode)
  return copyString dst maxLen value.toUTF8

opaque mmapRo (path : RoBytes) : BaseIO (Option RoMap) := do
  if path.len == 0 || path.len >= 4096 then return none
  let some filename := String.fromUTF8? path.data | return none
  if filename.contains '\x00' then return none
  match ← (IO.FS.readBinFile filename).toBaseIO with
  | .error _ => return none
  | .ok data => return some ⟨⟨data⟩⟩

opaque readFd (fd : UInt64) (b : LinBuf) (maxLen : UInt64) : BaseIO (LinBuf × UInt64) := do
  if fd != 0 then return (b, errorCode)
  let n := min maxLen.toNat (b.cap.toNat - b.data.size)
  if n == 0 then return (b, 0)
  let stdin ← IO.getStdin
  match ← (stdin.read (USize.ofNat n)).toBaseIO with
  | .error _ => return (b, errorCode)
  | .ok bytes =>
    if bytes.size > n then return (b, errorCode)
    let count := UInt64.ofNat bytes.size
    return (⟨b.data ++ bytes, b.cap⟩, count)

opaque writeFd (fd : UInt64) (b : LinBuf) (off len : UInt64) : BaseIO (LinBuf × UInt64) := do
  let stop := off.toNat + len.toNat
  if stop > b.data.size then return (b, errorCode)
  if fd != 1 && fd != 2 then return (b, errorCode)
  let stream ← if fd == 1 then IO.getStdout else IO.getStderr
  let bytes := b.data.extract off.toNat stop
  match ← (stream.write bytes).toBaseIO with
  | .error _ => return (b, errorCode)
  | .ok () =>
    match ← stream.flush.toBaseIO with
    | .error _ => return (b, errorCode)
    | .ok () => return (b, len)

/-- Each successful, nonempty read consumes at least one byte of the limit.
Reaching the limit leaves the rest of the stream unread. -/
private def readAllWith [Monad m] (read : LinBuf → UInt64 → m (LinBuf × UInt64))
    (maxBytes : UInt64) : m (Option LinBuf) := do
  if maxBytes == 0 then return none
  let chunk := min maxBytes 65536
  let some initial := LinBuf.alloc chunk | return none
  let mut b := initial
  for _ in [:maxBytes.toNat] do
    let remaining := maxBytes - b.len
    if remaining == 0 then break
    let request := min remaining chunk
    let some dst := b.reserve request | return none
    let (next, n) ← read dst request
    if n == errorCode then
      return next.freeThen none
    b := next
    if n == 0 then break
  return some b

/-- Retry short writes. Zero progress before the end is a failure. -/
private def writeAllWith [Monad m] (write : LinBuf → UInt64 → UInt64 → m (LinBuf × UInt64))
    (b : LinBuf) : m (LinBuf × Bool) := do
  let total := b.len
  let mut buf := b
  let mut off : UInt64 := 0
  for _ in [:total.toNat] do
    let remaining := total - off
    let (next, n) ← write buf off remaining
    if n == 0 || n == errorCode || n > remaining then return (next, false)
    buf := next
    off := off + n
    if off == total then break
  return (buf, off == total)

def readAllStdin (maxBytes : UInt64) : BaseIO (Option LinBuf) :=
  readAllWith (readFd 0) maxBytes

def writeAllStdout (b : LinBuf) : BaseIO (LinBuf × Bool) :=
  writeAllWith (writeFd 1) b

/-- Process inputs are byte strings, including argv[0]. The file lookup
returns the contents of a successful mapping. Stream limits model short
transfers, with `none` for an I/O error. -/
structure World where
  args : List ByteArray := []
  env : List (ByteArray × ByteArray) := []
  files : ByteArray → Option ByteArray := fun _ => none
  stdin : List UInt8 := []
  stdout : List UInt8 := []
  stderr : List UInt8 := []
  readLimit : Option UInt64 := some 0xffffffffffffffff
  writeLimit : Option UInt64 := some 0xffffffffffffffff

namespace World

def argc (w : World) : UInt64 := w.args.length.toUInt64

def argv (w : World) (idx : UInt64) (dst : LinBuf) (maxLen : UInt64) : LinBuf × UInt64 :=
  match w.args[idx.toNat]? with
  | none => (dst, errorCode)
  | some bytes => copyString dst maxLen bytes

def getenv (w : World) (name : RoBytes) (dst : LinBuf) (maxLen : UInt64) : LinBuf × UInt64 :=
  if name.data.size == 0 || name.toList.contains 0 || name.toList.contains 61 then (dst, errorCode)
  else match w.env.find? (fun entry => entry.1 == name.data) with
    | none => (dst, errorCode)
    | some (_, value) => copyString dst maxLen value

def mmapRo (w : World) (path : RoBytes) : Option RoMap := do
  if path.data.size == 0 || path.data.size >= 4096 || path.toList.contains 0 then return ← none
  return ⟨⟨← w.files path.data⟩⟩

def readFd (w : World) (fd : UInt64) (b : LinBuf) (maxLen : UInt64) :
    (LinBuf × UInt64) × World := Id.run do
  if fd != 0 then return ((b, errorCode), w)
  let request := min maxLen.toNat (b.cap.toNat - b.data.size)
  if request == 0 then return ((b, 0), w)
  let some limit := w.readLimit | return ((b, errorCode), w)
  let n := min request limit.toNat
  let bytes := (w.stdin.take n).toByteArray
  return ((⟨b.data ++ bytes, b.cap⟩, bytes.size.toUInt64), { w with stdin := w.stdin.drop n })

def writeFd (w : World) (fd : UInt64) (b : LinBuf) (off len : UInt64) :
    (LinBuf × UInt64) × World := Id.run do
  if (fd != 1 && fd != 2) || off.toNat + len.toNat > b.data.size then return ((b, errorCode), w)
  let some limit := w.writeLimit | return ((b, errorCode), w)
  let n := min len limit
  let bytes := (b.data.extract off.toNat (off.toNat + n.toNat)).toList
  if fd == 1 then return ((b, n), { w with stdout := w.stdout ++ bytes })
  return ((b, n), { w with stderr := w.stderr ++ bytes })

def readAllStdin (w : World) (maxBytes : UInt64) : Option LinBuf × World :=
  (readAllWith (m := StateM World) (fun b n w => w.readFd 0 b n) maxBytes).run w

def writeAllStdout (w : World) (b : LinBuf) : (LinBuf × Bool) × World :=
  (writeAllWith (m := StateM World) (fun b i n w => w.writeFd 1 b i n) b).run w

end World

opaque monoNanos : BaseIO UInt64 := do
  return UInt64.ofNat (← IO.monoNanosNow)

opaque emitU64 (v : UInt64) : BaseIO Unit := do
  let _ ← (IO.println v).toBaseIO
  pure ()

end Io
end LambekStd
