import LambekStd.BitOps
import LambekStd.Io
import LambekStd.LinArray
import LambekStd.LinVec
import LambekStd.Par

namespace LambekStd.Tests

open BitOps

private def top : UInt64 := 0x8000000000000000
private def allOnes : UInt64 := 0xffffffffffffffff

-- Check kernel reduction separately from the executable host defaults.
example : Simd.probeAvx512On {} = none := rfl
example : Simd.probeAvx512On { avx512 := true } = some ⟨⟩ := rfl

example : True := by
  fail_if_success have : Simd.probeAvx512 = some ⟨⟩ := rfl
  fail_if_success have : Simd.probeAvx512.isSome = true := by decide
  fail_if_success have : Simd.probeAvx512.isSome = true := by decide +kernel
  fail_if_success have : Simd.probeAvx512 ≠ none := by intro h; contradiction
  fail_if_success have : LinBuf.alloc 16 ≠ none := by intro h; contradiction
  fail_if_success have : (LinBuf.alloc 16).isSome = true := rfl
  fail_if_success have : (LinBuf.allocTag 1 16).isSome = true := rfl
  fail_if_success have : ((⟨ByteArray.empty, 1⟩ : LinBuf).reserve 2).isSome = true := rfl
  fail_if_success have : (SharedCounter.alloc 0).isSome = true := rfl
  fail_if_success have : SharedCounter.fetchAdd ⟨1⟩ 2 = (⟨3⟩, 1) := rfl
  fail_if_success
    have : ∀ (f : RoBytes → RoBytes → RoBytes → SharedCounter → UInt64 → UInt64 → SharedCounter × UInt64)
        (a b d : RoBytes) (c : SharedCounter) (i j k l : UInt64),
        Par.forkJoin2Work f a b d c i j k l =
        (let (c, x) := f a b d c i j
         let (c, y) := f a b d c k l
         (c, x, y)) := by intros; rfl
  trivial

example : Io.argc = Io.argc := by
  fail_if_success unfold Io.argc
  rfl

example (m : RoMap) : m.close = m.close := by
  fail_if_success unfold RoMap.close
  rfl

example : Par.Interleaving 0 [(0, 2), (5, 1)] [(2, 3)] 6 :=
  .left (.right (.left (.done _)))
example : Par.Interleaving 0 [(3, 2), (5, 1)] [(0, 3)] 6 :=
  .right (.left (.left (.done _)))

-- A representable request can fail, even though the host accepts it.
example (h : allowAlloc (.buffer none 16) = false) : LinBuf.alloc 16 = none := by
  change (if (16 : UInt64) = 0 ∨ allowAlloc (.buffer none 16) = false then none
    else some (⟨ByteArray.emptyWithCapacity 16, 16⟩ : LinBuf)) = none
  exact ite_eq_left (.inr h)

example (h : allowAlloc (.grow 1 2) = false) :
    (⟨ByteArray.empty, 1⟩ : LinBuf).reserve 2 = none := by
  change (if allowAlloc (.grow 1 2) then some (⟨ByteArray.empty, 2⟩ : LinBuf) else none) = none
  rw [h]
  rfl

example (b : LinBuf) (n : UInt64) (h : b.data.size + n.toNat ≤ b.cap.toNat) :
    b.reserve n = some b := LinBuf.reserve_of_fits h

example {b b' : LinBuf} {n : UInt64} (h : b.reserve n = some b') :
    b'.data = b.data ∧ b.data.size + n.toNat ≤ b'.cap.toNat := LinBuf.reserve_spec h

#guard Simd.probeAvx512.isSome && Simd.probePclmul.isSome && Simd.probeAvx2.isSome &&
  Simd.probeVpclmul.isSome && Simd.probeSsse3.isSome && Simd.probeVnni.isSome && Simd.probeNeon.isSome

def worldIO : Bool := Id.run do
  let key := RoBytes.ofList [75]
  let bytes := [5,6].toByteArray
  let w : Io.World := {
    args := [bytes], env := [(key.data, bytes)]
    files := fun path => if path == key.data then some bytes else none
    stdin := [1,2,3,4], readLimit := some 1, writeLimit := some 1 }
  let dst : LinBuf := ⟨ByteArray.empty, 2⟩
  let (arg, n) := w.argv 0 dst 2
  unless w.argc == 1 && n == 2 && arg.data == bytes && (w.argv 1 dst 2).2 == Io.errorCode &&
      (w.argv 0 dst 1).2 == Io.errorCode && (w.getenv key dst 2).1.data == bytes &&
      (w.getenv RoBytes.empty dst 2).2 == Io.errorCode do return false
  let some m := w.mmapRo key | return false
  unless m.asRoBytes.data == bytes && (w.mmapRo (RoBytes.ofList [75,0])).isNone do return false
  let (some b, w) := w.readAllStdin 3 | return false
  let ((b, ok), w) := w.writeAllStdout b
  let ((b, n), w) := w.writeFd 2 b 1 2
  let broken := { w with readLimit := none, writeLimit := some 0 }
  return ok && b.toList == [1,2,3] && w.stdin == [4] && w.stdout == [1,2,3] &&
    w.stderr == [2] && n == 1 && (w.writeFd 1 b 2 2).1.2 == Io.errorCode &&
    (w.readFd 1 dst 1).1.2 == Io.errorCode && (broken.readFd 0 dst 1).1.2 == Io.errorCode &&
    !(broken.writeAllStdout b).1.2

#guard worldIO

def reads : Bool :=
  let b := RoBytes.ofList [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
  b.len == 16 && b.getByte 15 == 16 && b.getByte 16 == 0 &&
  b.readU16LE 0 == 0x0201 && b.readU16LE 1 == 0x0302 &&
  b.readU16LE 14 == 0x100f && b.readU16LE 15 == 0 &&
  b.readU32LE 0 == 0x04030201 && b.readU32LE 1 == 0x05040302 &&
  b.readU32LE 12 == 0x100f0e0d && b.readU32LE 13 == 0 &&
  b.readU64LE 0 == 0x0807060504030201 && b.readU64LE 1 == 0x0908070605040302 &&
  b.readU64LE 8 == 0x100f0e0d0c0b0a09 && b.readU64LE 9 == 0 &&
  b.readU64LE allOnes == 0 && (b.slice 14 allOnes).toList == [15,16] &&
  (b.slice allOnes 2).toList == [] && RoBytes.empty.readU16LE 0 == 0

def writes : Bool := Id.run do
  if (LinBuf.alloc 0).isSome then return false
  let some a := LinBuf.alloc 5 | return false
  let b := (a.push 1).writeU32LE 0x05040302
  unless a.len == 0 && b.len == 5 && b.toList == [1,2,3,4,5] do return false
  unless (b.push 9).toList == b.toList && (b.writeU32LE 9).toList == b.toList &&
      (b.writeU64LE 9).toList == b.toList && (b.reserve allOnes).isNone do return false
  let some c := b.reserve 8 | return false
  unless c.cap >= 13 && c.toList == b.toList do return false
  let d := c.writeU64LE 0x0d0c0b0a09080706
  let e := (d.setByte 2 42).setByte 13 99
  return d.toList == [1,2,3,4,5,6,7,8,9,10,11,12,13] &&
    d.readU16LE 0 == 0x0201 && d.readU32LE 1 == 0x05040302 &&
    d.readU64LE 5 == 0x0d0c0b0a09080706 && d.readU64LE 6 == 0 &&
    d.toRoBytes.readU64LE 5 == 0x0d0c0b0a09080706 &&
    (c.writeU16LE 0x0706).toList == [1,2,3,4,5,6,7] &&
    e.len == 13 && e.getByte 2 == 42 && e.getByte 3 == 4 && e.getByte 13 == 0 &&
    e.clear.len == 0 && e.clear.cap == e.cap

def byteFill : Bool := Id.run do
  let some b := LinBuf.alloc 4 | return false
  let b := b.fill 7
  unless b.len == 0 && b.spare == 4 && b.getByte 0 == 0 do return false
  let b := ((b.push 1).push 2).fill 0xff
  unless b.len == 2 && b.cap == 4 && b.spare == 2 && b.toList == [255,255] &&
      b.getByte 2 == 0 do return false
  let b := ((b.push 3).push 4).fill 0x80
  return b.len == 4 && b.cap == 4 && b.spare == 0 && b.toList == [128,128,128,128] &&
    (b.fill 0).toList == [0,0,0,0]

def swaps : Bool := Id.run do
  let xs := #[top,22,allOnes]
  let a : LinU64Buf := ⟨xs⟩
  let s : MutU64Slice := ⟨xs⟩
  for (i,j,want) in [(0,2,#[allOnes,22,top]), (2,1,#[top,allOnes,22]),
                     (1,1,xs), (3,1,xs), (0,3,xs), (allOnes,0,xs), (2,allOnes,xs)] do
    let b := a.swap i j
    let t := s.swap i j
    unless b.len == 3 && t.len == 3 && b.data == want && t.data == want do return false
  return true

def copies : Bool := Id.run do
  let src := RoBytes.ofList [9,1,2,3,8]
  let some a := LinBuf.alloc 12 | return false
  let b := (a.push 0).copyFromRo src 1 3
  let full := b.extendWithin 3 8
  return b.toList == [0,1,2,3] && (b.copyFromRo src 4 2).toList == b.toList &&
    (full.copyFromRo src 0 1).toList == full.toList &&
    (b.extendWithin 4 2).toList == [0,1,2,3,0,1] &&
    (b.extendWithin 1 5).toList == [0,1,2,3,3,3,3,3,3] &&
    full.toList == [0,1,2,3,1,2,3,1,2,3,1,2] &&
    full.toList == lz77ExtendList b.toList 3 8 &&
    (b.extendWithin 0 2).toList == b.toList && (b.extendWithin 5 1).toList == b.toList &&
    (b.extendWithin 1 9).toList == b.toList && (b.extendWithin 2 0).toList == b.toList

def tables : Bool := Id.run do
  if (LinU16Buf.alloc 0).isSome || (LinU32Buf.alloc 0).isSome then return false
  if (LinU16Buf.alloc top).isSome || (LinU32Buf.alloc (top >>> 1)).isSome then return false
  let some a := LinU16Buf.alloc 3 | return false
  let some b := LinU32Buf.alloc 2 | return false
  if a.freeThen (b.freeThen 42) != 42 then return false
  let c := (a.set 2 0xabcd).set 3 5
  let d := (b.set 0 0xdeadbeef).set allOnes 5
  return a.len == 3 && a.get 2 == 0 && c.get 2 == 0xabcd && c.get 3 == 0 &&
    c.get 1 == 0 && (c.fill 7).get 2 == 7 && (c.fill 7).get 3 == 0 &&
    b.len == 2 && b.get 0 == 0 && d.get 0 == 0xdeadbeef && d.get 1 == 0 &&
    (d.fill 0xffffffff).get 0 == 0xffffffff && (d.fill 3).get 1 == 3 && d.get allOnes == 0

def kernelTables : Bool := Id.run do
  let limit := top >>> 2
  if (LinU64Buf.alloc 0).isSome || (LinU64Buf.alloc limit).isSome then return false
  let some t := LinU64Buf.allocTag 42 3 | return false
  unless t.len == 3 && t.get 0 == 0 do return false
  let t := ((t.fill top).set 1 allOnes).set 3 11
  unless t.get 0 == top && t.get 1 == allOnes && t.get 3 == 0 && t.freeThen 7 == 7 do
    return false
  if (LinU32Vec.alloc 0).isSome || (LinU32Vec.alloc (top >>> 1)).isSome then return false
  let some a := LinU32Vec.allocTag 0 2 | return false
  unless a.len == 0 && a.spare == 2 && a.cap == 2 do return false
  let a := ((a.push 0xffffffff).push 2).push 3
  unless a.len == 2 && a.get 0 == 0xffffffff && a.get 2 == 0 && (a.reserve allOnes).isNone do
    return false
  let some a := a.reserve 1 | return false
  let a := ((a.set 1 11).set 2 17).truncate 3
  unless a.len == 2 && a.cap == 4 && a.get 1 == 11 && a.get 2 == 0 do return false
  let a := a.truncate 1
  unless a.len == 1 && a.get 1 == 0 && a.spare == 3 && (a.push 12).get 1 == 12 do return false
  let a := a.clear
  unless a.cap == 4 && a.len == 0 && a.get 0 == 0 && (a.push 9).get 0 == 9 do return false
  let some a := a.reserve 13 | return false
  unless a.freeThen a.spare == 13 do return false
  if (LinU64Vec.alloc 0).isSome || (LinU64Vec.alloc limit).isSome then return false
  let some a := LinU64Vec.allocTag 0 2 | return false
  unless a.len == 0 && a.spare == 2 && a.cap == 2 do return false
  let a := ((a.push allOnes).push 2).push 3
  unless a.len == 2 && a.get 0 == allOnes && a.get 2 == 0 && (a.reserve allOnes).isNone do
    return false
  let some a := a.reserve 1 | return false
  let a := ((a.set 1 11).set 2 17).truncate 3
  unless a.len == 2 && a.cap == 4 && a.get 1 == 11 && a.get 2 == 0 do return false
  let a := a.truncate 1
  unless a.len == 1 && a.get 1 == 0 && a.spare == 3 && (a.push 12).get 1 == 12 do return false
  let a := a.clear
  unless a.cap == 4 && a.len == 0 && a.get 0 == 0 && (a.push 9).get 0 == 9 do return false
  let some a := a.reserve 13 | return false
  unless a.freeThen a.spare == 13 do return false
  let f := fun (r : RoBytes) (i j : UInt64) => (r.getByte i).toUInt64 + j
  return Par.forkJoin2 f (RoBytes.ofList [1,2]) 0 11 1 17 == (12,19)

def counterWork : Bool := Id.run do
  let some c := SharedCounter.alloc allOnes | return false
  let (c, old) := c.fetchAdd 2
  unless old == allOnes && c.val == 1 do return false
  let f := fun (a b d : RoBytes) (c : SharedCounter) (i n : UInt64) =>
    let (c, x) := c.fetchAdd n
    (c, x + (a.getByte i).toUInt64 + (b.getByte i).toUInt64 + (d.getByte i).toUInt64)
  let a := RoBytes.ofList [1,2]
  let (c, x, y) := Par.forkJoin2Work f a a (RoBytes.ofList [3,4]) c 0 7 1 11
  return c.freeThen (x == 6 && y == 16 && c.val == 19)

def bits : Bool :=
  clz32 0 == 32 && ctz32 0 == 32 && clz32 1 == 31 && ctz32 1 == 0 &&
  clz32 0x80000000 == 0 && ctz32 0x80000000 == 31 &&
  clz64 0 == 64 && ctz64 0 == 64 && clz64 1 == 63 && ctz64 1 == 0 &&
  clz64 top == 0 && ctz64 top == 63 && clz64 allOnes == 0 && ctz64 allOnes == 0 &&
  bswap16 0x1234 == 0x3412 && bswap32 0x01020304 == 0x04030201 &&
  bswap64 0x123456789abcdef0 == 0xf0debc9a78563412 &&
  umulhi64 allOnes allOnes == allOnes - 1 && umulhi64 top 2 == 1 &&
  umulhi64 0 allOnes == 0 && smulhi64 allOnes allOnes == 0 &&
  smulhi64 allOnes 7 == allOnes && smulhi64 top top == 0x4000000000000000 &&
  smulhi64 top 3 == allOnes - 1 && bitReverse 0 7 == 0 && bitReverse 5 0x33 == 25 &&
  bitReverse 32 1 == 0x80000000 && bitReverse 0xffffffff 1 == 0

def slices : Bool :=
  let b : LinU64Vec := ⟨#[1,2,3], 8, 3⟩
  let put := fun (s : MutU64Slice) x => (s.set s.len 99).set 0 (x + s.len + s.get s.len)
  let split := fun s k => Par.forkJoin2Mut put s k 10 20
  let a := b.withMutSlice split 1
  let t := (b.truncate 1).withMutSlice split allOnes
  let bad := b.withMutSlice (fun _ _ => ⟨#[]⟩) 0
  a.data == #[11,22,3] && a.cap == 8 && t.data == #[11,2,3] && t.len == 1 &&
    (b.clear.withMutSlice split 0).len == 0 && bad.data == b.data

#guard slices
#guard reads
#guard writes
#guard byteFill
#guard swaps
#guard copies
#guard tables
#guard kernelTables
#guard counterWork
#guard bits

def streams : IO Bool := do
  let input ← IO.mkRef ({ data := [1,2,3,4,5].toByteArray } : IO.FS.Stream.Buffer)
  let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let some a ← IO.withStdin (.ofBuffer input) (Io.readAllStdin 3) | return false
  let (b, ok) ← IO.withStdout (.ofBuffer output) (Io.writeAllStdout a)
  let (c, n) ← IO.withStderr (.ofBuffer err) (Io.writeFd 2 b 1 2)
  let (d, badOff) ← Io.writeFd 1 c allOnes 2
  let (e, badFd) ← Io.readFd 1 d 1
  let some f := e.reserve 1 | return false
  let (g, got) ← IO.withStdin (.ofBuffer input) (Io.readFd 0 f 1)
  let some rest ← IO.withStdin (.ofBuffer input) (Io.readAllStdin 20) | return false
  return ok && n == 2 && (← output.get).data.toList == [1,2,3] &&
    (← err.get).data.toList == [2,3] && badOff == Io.errorCode && badFd == Io.errorCode &&
    got == 1 && g.toList == [1,2,3,4] && rest.toList == [5]

def streamErrors : IO Bool := do
  let sink ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let broken := { IO.FS.Stream.ofBuffer sink with
    read := fun _ => throw (IO.userError "read failed")
    write := fun _ => throw (IO.userError "write failed") }
  let some a := LinBuf.alloc 2 | return false
  let (b, r) ← IO.withStdin broken (Io.readFd 0 (a.push 42) 1)
  let (c, w) ← IO.withStdout broken (Io.writeFd 1 b 0 1)
  let (d, badFd) ← Io.writeFd 3 c 0 1
  let (e, ok) ← IO.withStdout broken (Io.writeAllStdout d)
  let result ← IO.withStdin broken (Io.readAllStdin 1)
  let full := e.push 7
  let (unchanged, n) ← IO.withStdin broken (Io.readFd 0 full 100)
  return r == Io.errorCode && w == Io.errorCode && badFd == Io.errorCode && !ok &&
    result.isNone && n == 0 && unchanged.toList == [42,7]

end LambekStd.Tests

open LambekStd.Tests in
def main : IO Unit := do
  unless reads do throw (IO.userError "RoBytes reads")
  unless writes do throw (IO.userError "LinBuf writes")
  unless byteFill do throw (IO.userError "LinBuf fill")
  unless swaps do throw (IO.userError "U64 buffer and slice swaps")
  unless copies do throw (IO.userError "LinBuf copies and overlap")
  unless tables do throw (IO.userError "scalar tables")
  unless kernelTables do throw (IO.userError "kernel tables and fork-join")
  unless counterWork do throw (IO.userError "counter work queue")
  unless bits do throw (IO.userError "bit operations")
  unless ← streams do throw (IO.userError "stream I/O")
  unless ← streamErrors do throw (IO.userError "stream errors")
  IO.println "LambekStd tests passed"
