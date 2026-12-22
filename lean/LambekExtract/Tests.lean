import LambekExtract.TestExpr
import LambekStd.BitOps
import LambekStd.Io
import LambekStd.LinArray
import LambekStd.LinBufStep
import LambekStd.LinVec
import LambekStd.Par
import LambekExtract.IRBuilder
import LambekExtract.Mono
import LambekSpec.Passes.Pipeline
import LambekVM.VM

namespace LambekExtract.Tests
open LambekStd

partial def sum (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else sum (n - 1) (acc + n)

@[noinline] def arith (x y : UInt64) : UInt64 :=
  let a := x.toUInt8 * 13 + 251
  let b := x.toUInt16 - 1000
  let c := x.toUInt32 * 33 + a.toUInt32
  (x / y) + (x % y) + a.toUInt64 + b.toUInt64 + c.toUInt64

def entryArithBitOps : BaseIO UInt64 := do
  let n := sum 24 0
  let x := 0xfedcba9876543210 + n
  Io.emitU64 n
  Io.emitU64 (arith x 17)
  Io.emitU64 (arith x 0)
  Io.emitU64 (BitOps.clz32 n.toUInt32).toUInt64
  Io.emitU64 (BitOps.ctz32 x.toUInt32).toUInt64
  Io.emitU64 (BitOps.clz64 0)
  Io.emitU64 (BitOps.ctz64 n)
  Io.emitU64 (BitOps.bswap16 x.toUInt16).toUInt64
  Io.emitU64 (BitOps.bswap32 x.toUInt32).toUInt64
  Io.emitU64 (BitOps.bswap64 x)
  Io.emitU64 (BitOps.umulhi64 x n)
  Io.emitU64 (BitOps.smulhi64 x n)
  Io.emitU64 (BitOps.bitReverse 13 x.toUInt32).toUInt64
  return n % 127

def table : ByteArray := ⟨#[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,255]⟩

@[noinline] def wide (r : RoBytes) (i : UInt64) : BaseIO Unit := do
  Io.emitU64 (r.readU16LE i).toUInt64
  Io.emitU64 (r.readU32LE i).toUInt64
  Io.emitU64 (r.readU64LE i)

def entryStaticRoWide : BaseIO UInt64 := do
  let r := RoBytes.ofByteArray table
  wide r 0
  wide r 1
  wide r 8
  wide r 12
  wide r 14
  wide r 15
  wide r 17
  let s := r.slice 3 8
  wide s 0
  wide s 1
  return s.len

@[noinline] def arrays (n : UInt64) : UInt64 :=
  match LinU16Buf.alloc n with
  | none => 0
  | some a =>
    let a := (a.fill 0xabcd).set 1 0x1234
    let x := (a.get 0).toUInt64 + (a.get 1).toUInt64
    a.freeThen (match LinU32Buf.alloc n with
      | none => 0
      | some b =>
        let b := (b.fill 0x12345678).set 2 0xabcdef01
        b.freeThen (x + (b.get 0).toUInt64 + (b.get 2).toUInt64))

@[noinline] def grow (b : LinBuf) : Option LinBuf :=
  let b := (b.push 97).writeU32LE 0x04030201
  let b := b.writeU64LE 0x1122334455667788
  b.reserve 32

def entryLinBufSpare : BaseIO UInt64 := do
  let some b := LinBuf.alloc 4 | return 101
  Io.emitU64 b.spare
  let b := b.push 97
  Io.emitU64 b.spare
  let some b := b.reserve 3 | return 102
  Io.emitU64 b.spare
  let some b := b.reserve 4 | return 103
  Io.emitU64 b.spare
  let b := b.push 98
  Io.emitU64 b.spare
  let some b := b.reserve 20 | return 104
  Io.emitU64 b.spare
  Io.emitU64 (b.getByte 0).toUInt64
  Io.emitU64 (b.getByte 1).toUInt64
  let some b := b.reserve 0xffffffffffffffff | return 0
  return b.freeThen 105

def entryLinBufFill : BaseIO UInt64 := do
  let some b := LinBuf.alloc 4 | return 101
  let b := b.fill 7
  Io.emitU64 b.len
  Io.emitU64 b.spare
  let b := ((b.push 1).push 2).fill 0xff
  Io.emitU64 b.len
  Io.emitU64 b.spare
  Io.emitU64 (b.readU16LE 0).toUInt64
  Io.emitU64 (b.getByte 2).toUInt64
  let b := ((b.push 3).push 4).fill 0x80
  Io.emitU64 b.len
  Io.emitU64 b.cap
  Io.emitU64 b.spare
  Io.emitU64 (b.readU32LE 0).toUInt64
  let b := b.fill 0
  Io.emitU64 (b.freeThen (b.readU32LE 0).toUInt64)
  return 0

@[noinline] def swapTable (a : LinU64Buf) (i j : UInt64) : LinU64Buf := a.swap i j

def entryU64Swap : BaseIO UInt64 := do
  let some a := LinU64Buf.alloc 3 | return 101
  let a := ((a.set 0 0x8000000000000000).set 1 22).set 2 33
  let a := swapTable a 0 2
  let a := swapTable a 2 1
  let a := swapTable a 1 1
  let a := swapTable a 3 1
  let a := swapTable a 0 0xffffffffffffffff
  Io.emitU64 a.len
  Io.emitU64 (a.get 0)
  Io.emitU64 (a.get 1)
  Io.emitU64 (a.freeThen (a.get 2))
  return 0

@[noinline] def swapSlice (s : MutU64Slice) (i : UInt64) : MutU64Slice :=
  let s := s.swap i 2
  let s := s.swap 2 1
  let s := s.swap 1 1
  let s := s.swap 0xffffffffffffffff 1
  s.swap i s.len

def entrySliceSwap : BaseIO UInt64 := do
  let some v := LinU64Vec.alloc 5 | return 101
  let v := ((v.push 0x8000000000000000).push 22).push 33
  let v := v.withMutSlice swapSlice 0
  Io.emitU64 v.len
  Io.emitU64 v.spare
  Io.emitU64 (v.get 0)
  Io.emitU64 (v.get 1)
  Io.emitU64 (v.freeThen (v.get 2))
  return 0

def pushOption (x : Option LinBuf) : Option LinBuf :=
  match x with
  | none => none
  | some b => some (b.push 17)

def pushPair (x : Option (LinBuf × LinU32Buf)) : Option (LinBuf × LinU32Buf) :=
  match x with
  | none => none
  | some (b,a) => some (b.push 23, a.set 0 31)

def recoverOption (x : Option LinBuf) (skip : Bool) : Option LinBuf :=
  match x with
  | none => if skip then none else LinBuf.allocTag 73 4
  | some b => some (b.push 19)

def optionBuffers (n : UInt64) (skip : Bool) : UInt64 :=
  let pair : Option (LinBuf × LinU32Buf) := match recoverOption (pushOption (LinBuf.alloc n)) skip with
    | none => none
    | some b =>
      match LinU32Buf.alloc 4 with
      | none => b.freeThen none
      | some a => some (b,a)
  match pushPair pair with
  | none => 0
  | some (b,a) => b.freeThen (a.freeThen (b.len + (a.get 0).toUInt64))

-- Both allocations remain live through writes to the same index.
def taggedTables : UInt64 :=
  match LinU32Buf.allocTag 0 16 with
  | none => 0
  | some a =>
    match LinU32Buf.allocTag 1 16 with
    | none => a.freeThen 0
    | some b =>
      let a := a.set 5 41
      let b := b.set 5 59
      a.freeThen (b.freeThen ((a.get 5).toUInt64 * 100 + (b.get 5).toUInt64))

def entryLinBufLz77 : BaseIO UInt64 := do
  Io.emitU64 (arrays 4)
  Io.emitU64 taggedTables
  Io.emitU64 (optionBuffers 0 true)
  Io.emitU64 (optionBuffers 0 false)
  Io.emitU64 (optionBuffers 4 true)
  let some b := LinBuf.alloc 13 | return 101
  let some b := grow b | return 102
  let b := b.setByte 0 42
  Io.emitU64 (b.getByte 0).toUInt64
  Io.emitU64 (b.getByte 4).toUInt64
  Io.emitU64 (b.getByte 12).toUInt64
  let b := (b.clear.push 65).extendWithin 1 9
  let b := b.copyFromRo (RoBytes.ofByteArray table) 1 11
  let b := b.extendWithin 3 13
  let r := b.toRoBytes
  Io.emitU64 (r.readU64LE 2)
  Io.emitU64 (r.readU64LE 10)
  Io.emitU64 (r.readU64LE 21)
  Io.emitU64 (r.readU64LE 26)
  return r.len

def seedMatch (b : LinBuf) : LinBuf :=
  let b := b.writeU64LE 0x0807060504030201
  let b := b.writeU64LE 0x100f0e0d0c0b0a09
  let b := b.writeU64LE 0x1817161514131211
  b.writeU64LE 0x201f1e1d1c1b1a19

partial def emitMatch (r : RoBytes) (i : UInt64) : BaseIO UInt64 := do
  if i == r.len then return i
  Io.emitU64 (r.getByte i).toUInt64
  emitMatch r (i + 1)

@[noinline] def extendSlackCase (dist count spare : UInt64) : BaseIO UInt64 := do
  let some b := LinBuf.alloc (32 + spare) | return 101
  let b := (seedMatch b).extendWithin dist count
  Io.emitU64 b.spare
  emitMatch b.toRoBytes 0

-- The native entry ABI is nullary. The VM also drives the same function
-- directly with every combination of distance, count and spare below.
def entryExtendSlack : BaseIO UInt64 := do
  let _ ← extendSlackCase 8 7 23
  let _ ← extendSlackCase 9 15 31
  let _ ← extendSlackCase 13 33 49
  extendSlackCase 4 17 33

def history : ByteArray :=
  ⟨#[17,48,79,110,141,172,203,234,9,40,71,102,133,164,195,226,
     1,32,63,94,125,156,187,218,249,24,55,86,117,148,179,210,
     241,16,47,78,109,140,171,202,233,8,39,70,101,132,163,194,
     225,0,31,62,93,124,155,186,217,248,23,54,85,116,147,178,
     209,240,15,46,77]⟩

@[noinline] def matchCase (len dist count spare : UInt64) : BaseIO UInt64 := do
  let some b := LinBuf.alloc (len + spare) | return 101
  let b := b.copyFromRo (RoBytes.ofByteArray history) 1 len
  let b := b.extendWithin dist count
  Io.emitU64 b.spare
  emitMatch b.toRoBytes 0

@[noinline] def copyHistCase (width dist count spare : UInt64) : BaseIO UInt64 := do
  let some b := LinBuf.alloc (32 + spare) | return 101
  let b := seedMatch b
  let b := if width == 16 then b.copyHist16 dist count else b.copyHist32 dist count
  Io.emitU64 b.spare
  emitMatch b.toRoBytes 0

@[noinline] def vectorPair (x : Simd128) : Option (Simd128 × Simd128) :=
  if x.bitmaskU8 == 0 then none else some (x, x.alignr (Simd128.splatU8 170) 7)

@[noinline] def polynomial (p : FeatPclmul) (x y : Simd128) : UInt64 :=
  let lo := (Simd128.clmul00 p x y).xor (Simd128.clmul01 p x y)
  let hi := (Simd128.clmul10 p x y).xor (Simd128.clmul11 p x y)
  (lo.xor hi).loU64 + hi.hiU64

@[noinline] def runPolynomial (p : Option FeatPclmul) (x y : Simd128) : UInt64 :=
  match p with
  | none => 77
  | some t => polynomial t x y + polynomial t y x

@[noinline] def portable (r : RoBytes) (i : UInt64) : UInt64 :=
  let a := r.readSimd128 i
  let b := Simd128.fromU32x4 0xff00ff00 0x0102 0x08050302 0x0f111003
  let c := Simd128.select b (a.permute b) (b.andnot a)
  let d := (a.dot4U8 b).addU32 (c.dot4I8 a)
  let e := (a.widenU8ToU16Lo.usubSatU16 b.widenU8ToU16Hi).mulU16 (Simd128.splatU16 513)
  let f := (e.shlU16 3).narrowU16ToU8Sat (e.shrU16 5)
  let g := (d.shrU32 7).narrowU32ToU16 (d.shlU32 33)
  let h := (g.xor f).addU16 (b.umulhiU16 a)
  let u := BitOps.popcnt32 (BitOps.select32 i.toUInt32 h.extractU32_1 d.extractU32_3)
  let v := BitOps.popcnt64 (BitOps.select64 i h.hi a.lo)
  let s := u.toUInt64 + v + (a.eqU8 b).bitmaskU8 + d.hsumU32.toUInt64
  match vectorPair a with
  | none => s
  | some (l,r) => s + (l.xor h).lo + r.hi

@[noinline] def table128 (n : UInt64) : UInt64 :=
  match LinU16Buf.alloc n with
  | none => 0
  | some a =>
    let a := (a.fill 40000).set 3 12
    let x := (a.readSimd128 1).usubSatU16 (Simd128.splatU16 32768)
    let a := (a.writeSimd128 1 x).writeSimd128 n x
    a.freeThen ((a.get 1).toUInt64 + (a.get 3).toUInt64 + (a.readSimd128 n).lo)

@[noinline] def table256 (t : FeatAvx2) (n : UInt64) : UInt64 :=
  match LinU16Buf.alloc n with
  | none => 0
  | some a =>
    let a := (a.fill 62000).set 12 4
    let x := Simd256.usubSatU16 t (a.readSimd256 t 1) (Simd256.splatU16 t 32768)
    let a := (a.writeSimd256 t 1 x).writeSimd256 t n x
    a.freeThen ((a.get 5).toUInt64 + (a.get 12).toUInt64 +
      Simd256.extractU64_3 t (a.readSimd256 t n))

@[noinline] def wideVectors (t : FeatAvx2) (r : RoBytes) (i : UInt64) : UInt64 :=
  let a := r.readSimd256 t i
  let b := Simd256.fromSimd128x2 t (r.readSimd128 (i+16)) (r.readSimd128 i)
  let idx := Simd256.fromU64x4 t 0x03051f19 0x02113344 0x03041516 0x00010203
  let x := Simd256.permute t a idx
  let y := Simd256.dot4U8 t x b
  let z := Simd256.addU32 t y (Simd256.widenU16ToU32Hi t (Simd256.widenU8ToU16Hi t a))
  let m := Simd256.eqU8 t x y
  let v := Simd256.select t m b z
  let s := Simd256.bitmaskU8 t m + (Simd256.hsumU32 t v).toUInt64 +
    (Simd256.extractU32_7 t v).toUInt64 + table256 t 17
  match LinBuf.alloc 33 with
  | none => 0
  | some buf =>
    let buf := ((buf.push 91).writeSimd256 t v).writeSimd256 t a
    let q := buf.readSimd256 t 1
    let val := buf.freeThen (s + Simd256.extractU64_2 t q + Simd256.extractU64_0 t (buf.readSimd256 t 2))
    match Simd.probeVpclmul with
    | none => val
    | some p =>
      let lo := Simd256.xor t (Simd256.clmul00 t p a b) (Simd256.clmul01 t p a b)
      let hi := Simd256.xor t (Simd256.clmul10 t p a b) (Simd256.clmul11 t p a b)
      val + Simd256.extractU64_0 t lo + Simd256.extractU64_3 t hi

def baseline (r : RoBytes) (i : UInt64) : UInt64 :=
  match LinBuf.alloc 17 with
  | none => 0
  | some b =>
    let x := r.readSimd128 i
    let b := ((b.push 5).writeSimd128 x).writeSimd128 x
    b.freeThen ((b.readSimd128 1).hi + (b.readSimd128 2).lo + portable r i + table128 9)

def simdCase (i : UInt64) : UInt64 :=
  let r := RoBytes.ofByteArray history
  let x := r.readSimd128 i
  let p := Simd.probePclmul
  let crc := runPolynomial p x (Simd128.fromU64x2 i 13) + runPolynomial p x x
  let a := match Simd.probeSsse3 with | some _ => (1 : UInt64) | none => 0
  let b := match Simd.probeNeon with | some _ => (2 : UInt64) | none => 0
  let c := match Simd.probeVnni with | some _ => (4 : UInt64) | none => 0
  let v := match Simd.probeAvx2 with
    | none => 41
    | some t => wideVectors t r i + wideVectors t r (i+1)
  baseline r i + crc + v + a + b + c

structure Point where
  x : UInt32
  y : UInt16

structure Sample where
  point : Point
  weight : UInt64

inductive Command where
  | skip
  | add (v : UInt64)
  | plot (s : Sample)

@[noinline] def command (i : UInt64) : Command :=
  if i == 0 then .skip
  else if i == 1 then .add 19
  else .plot ⟨⟨i.toUInt32, 7⟩, 11⟩

partial def foldCommands (i acc : UInt64) : UInt64 :=
  let v := match command i with
    | .skip => 0
    | .add n => n
    | .plot s => (s.point.x.toUInt64 + s.point.y.toUInt64) * s.weight
  let next := acc * 3 + v
  if i == 0 then next else foldCommands (i - 1) next

def entryMultiArmAdt : BaseIO UInt64 := do
  let result := foldCommands 5 1
  Io.emitU64 result
  return result % 251

partial def checksum (r : RoBytes) (i acc : UInt64) : UInt64 :=
  if i == r.len then acc else checksum r (i + 1) (acc * 33 + (r.getByte i).toUInt64)

def entryIoEcho : BaseIO UInt64 := do
  let some input ← Io.readAllStdin 16 | return 103
  let some out := LinBuf.alloc 16 | return input.freeThen 104
  let r := input.toRoBytes
  let out := out.copyFromRo r 0 r.len
  let (out, ok) ← Io.writeAllStdout out
  let code := out.freeThen (if ok then 0 else 105 : UInt64)
  Io.emitU64 (checksum r 0 0)
  let time ← Io.monoNanos
  Io.emitU64 (if time == 0 then 0 else 1)
  return code

def resetArena (a : LinU32Vec) (b : LinU64Vec) (n : UInt64) : LinU32Vec × LinU64Vec :=
  (a.clear, b.truncate n)

def entryTyped : BaseIO UInt64 := do
  let some t := LinU64Buf.allocTag 0 3 | return 101
  Io.emitU64 (t.get 0)
  let t := ((t.fill 0xabcdef0123456789).set 1 43).set 3 55
  Io.emitU64 t.len
  Io.emitU64 (t.get 2)
  Io.emitU64 (t.get 3)
  Io.emitU64 (t.freeThen (t.get 1))
  let some a := LinU32Vec.allocTag 32 2 | return 102
  Io.emitU64 a.spare
  let a := ((a.push 0xdeadbeef).push 11).push 99
  let some a := a.reserve 0 | return 103
  let some a := a.reserve 1 | return 104
  Io.emitU64 a.cap
  let a := ((a.push 71).set 1 23).set 3 91
  Io.emitU64 (a.get 0).toUInt64
  Io.emitU64 (a.get 1).toUInt64
  let some a := a.reserve 12 | return 105
  Io.emitU64 a.cap
  let a := a.truncate 20
  Io.emitU64 (a.get 2).toUInt64
  let a := a.truncate 1
  Io.emitU64 a.len
  Io.emitU64 a.spare
  Io.emitU64 (a.get 1).toUInt64
  let a := a.push 81
  Io.emitU64 (a.get 0).toUInt64
  Io.emitU64 (a.get 1).toUInt64
  let a := a.clear
  Io.emitU64 a.len
  Io.emitU64 a.cap
  Io.emitU64 (a.get 0).toUInt64
  let a := a.push 99
  Io.emitU64 (a.freeThen (a.get 0).toUInt64)
  let some a := LinU64Vec.allocTag 64 2 | return 102
  Io.emitU64 a.spare
  let a := ((a.push 0xfedcba9876543210).push 11).push 99
  let some a := a.reserve 0 | return 103
  let some a := a.reserve 1 | return 104
  Io.emitU64 a.cap
  let a := ((a.push 71).set 1 23).set 3 91
  Io.emitU64 (a.get 0)
  Io.emitU64 (a.get 1)
  let some a := a.reserve 12 | return 105
  Io.emitU64 a.cap
  let a := a.truncate 20
  Io.emitU64 (a.get 2)
  let a := a.truncate 1
  Io.emitU64 a.len
  Io.emitU64 a.spare
  Io.emitU64 (a.get 1)
  let a := a.push 81
  Io.emitU64 (a.get 0)
  Io.emitU64 (a.get 1)
  let a := a.clear
  Io.emitU64 a.len
  Io.emitU64 a.cap
  Io.emitU64 (a.get 0)
  let a := a.push 99
  Io.emitU64 (a.freeThen (a.get 0))
  let some a := LinU32Vec.alloc 1 | return 106
  let some a := a.reserve 0x4000000000000000 | return 0
  return a.freeThen 107

namespace Slice

@[noinline] def putFirst (s : MutU64Slice) (x : UInt64) : MutU64Slice :=
  let n := s.len
  let y := s.get n
  let s := s.set n 99
  s.set 0 (x + n + y)

@[noinline] def edge (s : MutU64Slice) (mid : UInt64) : MutU64Slice :=
  Par.forkJoin2Mut putFirst s mid 10 20

def edges : UInt64 :=
  match LinU64Vec.alloc 4 with
  | none => 101
  | some v =>
    let v := v.withMutSlice edge 0
    let v := (v.push 2).withMutSlice edge 9
    let a := v.get 0
    let v := ((v.push 3).push 4).withMutSlice edge 1
    let b := v.get 0 + v.get 1 + v.get 2
    let v := (v.truncate 1).withMutSlice edge 0
    let ok := a == 11 && b == 37 && v.get 0 == 21 && v.len == 1 && v.cap == 4
    v.freeThen (if ok then 0 else 102)

/-- Hoare partition with an exclusive upper cursor. -/
partial def partition (s : MutU64Slice) (lo hi pivot : UInt64) : MutU64Slice × UInt64 :=
  if lo < hi then
    let x := s.get lo
    let j := hi - 1
    let y := s.get j
    if x < pivot then partition s (lo + 1) hi pivot
    else if pivot < y then partition s lo j pivot
    else if lo < j then partition ((s.set lo y).set j x) (lo + 1) j pivot
    else (s,hi)
  else (s,lo)

partial def insert (s : MutU64Slice) (i x : UInt64) : MutU64Slice :=
  if 0 < i then
    let y := s.get (i - 1)
    if x < y then insert (s.set i y) (i - 1) x else s.set i x
  else s.set 0 x

partial def smallSort (s : MutU64Slice) (i : UInt64) : MutU64Slice :=
  if i < s.len then smallSort (insert s i (s.get i)) (i + 1) else s

@[noinline] def quicksort (s : MutU64Slice) (depth : UInt64) : MutU64Slice :=
  if _h : 0 < depth then
    let n := s.len
    if 1 < n then
      let pivot := s.get ((n - 1) / 2)
      let (s,k) := partition s 0 n pivot
      Par.forkJoin2Mut quicksort s k (depth - 1) (depth - 1)
    else s
  else smallSort s 1
termination_by depth.toNat
decreasing_by
  all_goals
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le depth 1 _h] at *
    omega

partial def fill (v : LinU64Vec) (i n : UInt64) : LinU64Vec :=
  if i < n then fill (v.push ((i * 2053 + 3) % n)) (i + 1) n else v

-- For powers of two the input is a permutation of [0,n). Check every
-- element as well as the exact sum, before reducing to a process status.
partial def checkSorted (v : LinU64Vec) (i acc expected : UInt64) : UInt64 :=
  if i < v.len then
    let x := v.get i
    if x == i then checkSorted v (i + 1) (acc + x) expected else v.freeThen 103
  else v.freeThen (if acc == expected then 0 else 104)

def sortTest (n depth expected : UInt64) : UInt64 :=
  match LinU64Vec.alloc n with
  | none => 105
  | some v =>
    let v := (fill v 0 n).withMutSlice quicksort depth
    if v.len == n then checkSorted v 0 0 expected else v.freeThen 106

def small : UInt64 := sortTest 4 2 6
def large : UInt64 := sortTest 4096 4 8386560

def badAlias (s : MutU64Slice) (i : UInt64) := (s.set i 0).set i (s.get i)
def badLeak (s : MutU64Slice) := s.len
def badPack (s : MutU64Slice) := some s
def badClosure (s : MutU64Slice) (n : UInt64) :=
  Par.forkJoin2Mut (fun t x => t.set 0 (x + n)) s n 1 2

end Slice

def scan (r : RoBytes) (i hi : UInt64) : UInt64 :=
  if i < hi then (r.getByte i).toUInt64 + scan r (i+1) hi else 0
termination_by hi.toNat - i.toNat
decreasing_by
  have := hi.toNat_lt
  simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] def worker (r : RoBytes) (lo hi : UInt64) : UInt64 :=
  if _valid : lo < hi then
    if 4 < hi - lo then
      let mid := lo + (hi - lo) / 2
      let (x,y) := Par.forkJoin2 worker r lo mid mid hi
      x + y
    else scan r lo hi
  else 0
termination_by hi.toNat - lo.toNat
decreasing_by
  all_goals
    have := hi.toNat_lt
    have le : lo ≤ hi := UInt64.le_of_lt _valid
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_div,
      UInt64.toNat_sub_of_le hi lo le] at *
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

@[noinline] def staticPair (r : RoBytes) : UInt64 × UInt64 :=
  Par.forkJoin2 scan r 0 4 12 16

-- The entry obtains sync transitively through calls to worker and staticPair.
def entryParallel : BaseIO UInt64 := do
  let some b := LinBuf.alloc 16 | return 101
  let b := (b.writeU64LE 0x0807060504030201).writeU64LE 0x100f0e0d0c0b0a09
  let r := b.toRoBytes
  Io.emitU64 (worker r 0 r.len)
  Io.emitU64 (r.getByte 15).toUInt64
  let (x,y) := staticPair (RoBytes.ofByteArray table)
  Io.emitU64 x
  Io.emitU64 y
  return 0

-- Every claim covers two adjacent bytes. Fuel bounds the sequential
-- reference even for a wrapping counter. A leaf stops on its first miss.
@[noinline] def claim (c : SharedCounter) : SharedCounter × UInt64 :=
  c.fetchAdd 2

def chunks (a b d : RoBytes) (c : SharedCounter) (fuel acc : UInt64) :
    SharedCounter × UInt64 :=
  if _h : 0 < fuel then
    let (c,i) := claim c
    if i < a.len then
      let j := i + 1
      let sum := (a.getByte i).toUInt64 + (b.getByte i).toUInt64 + (d.getByte i).toUInt64 +
        (a.getByte j).toUInt64 + (b.getByte j).toUInt64 + (d.getByte j).toUInt64
      chunks a b d c (fuel - 1) (acc + sum)
    else (c,acc)
  else (c,acc)
termination_by fuel.toNat
decreasing_by
  simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le fuel 1 _h] at *
  omega

@[noinline] def work (a b d : RoBytes) (c : SharedCounter) (depth fuel : UInt64) :
    SharedCounter × UInt64 :=
  if _h : 0 < depth then
    let (c,x,y) := Par.forkJoin2Work work a b d c (depth - 1) fuel (depth - 1) fuel
    (c,x+y)
  else chunks a b d c fuel 0
termination_by depth.toNat
decreasing_by
  all_goals
    simp [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le depth 1 _h] at *
    omega

def entryWork : BaseIO UInt64 := do
  let some x := LinBuf.allocTag 1 16 | return 101
  let some y := LinBuf.allocTag 2 16 | return x.freeThen 102
  let some z := LinBuf.allocTag 3 16 | return x.freeThen (y.freeThen 103)
  let some c := SharedCounter.alloc 0 | return x.freeThen (y.freeThen (z.freeThen 104))
  let a := ((x.writeU64LE 0x0807060504030201).writeU64LE 0x100f0e0d0c0b0a09).toRoBytes
  let b := ((y.writeU64LE 0x1817161514131211).writeU64LE 0x201f1e1d1c1b1a19).toRoBytes
  let d := ((z.writeU64LE 0x2827262524232221).writeU64LE 0x302f2e2d2c2b2a29).toRoBytes
  let (c,total) := work a b d c 2 9
  let (c,n) := c.fetchAdd 0
  Io.emitU64 total
  Io.emitU64 (c.freeThen n)
  return 0

def entryWorkAlias : BaseIO UInt64 := do
  let some x := LinBuf.alloc 16 | return 101
  let some c := SharedCounter.alloc 2 | return x.freeThen 102
  let a := ((x.writeU64LE 0x0807060504030201).writeU64LE 0x100f0e0d0c0b0a09).toRoBytes
  let (c,x,y) := Par.forkJoin2Work work a a (RoBytes.ofByteArray table) c 1 9 1 9
  let (c,n) := c.fetchAdd 1
  Io.emitU64 (x+y)
  Io.emitU64 (c.freeThen n)
  return 0

def badCounterAlias (c : SharedCounter) := (c,c)
def badCounterLeak (c : SharedCounter) (keep : Bool) : UInt64 :=
  if keep then c.freeThen 1 else 0

@[noinline] def badWorkerFreeWorker (_ _ _ : RoBytes) (c : SharedCounter) (l h : UInt64) :
    SharedCounter × UInt64 :=
  match SharedCounter.alloc l with
  | none => (c,l)
  | some other => c.freeThen (other,h)

def badWorkerFree (r : RoBytes) (c : SharedCounter) :=
  Par.forkJoin2Work badWorkerFreeWorker r r r c 0 1 1 2

def badCapture (r : RoBytes) (n : UInt64) : UInt64 × UInt64 :=
  Par.forkJoin2 (fun a l h => scan a l h + n) r 0 1 1 2

def badU64Buf (a : LinU64Buf) := (a,a)
def badU32Vec (a : LinU32Vec) := (a,a)
def badU64Vec (a : LinU64Vec) := (a,a)

@[noinline] def consume (a b : LinBuf) : UInt64 := a.freeThen (b.freeThen 0)

def badAlias (b : LinBuf) : UInt64 := consume b b
def badLeak (b : LinBuf) (keep : Bool) : UInt64 :=
  if keep then b.freeThen 1 else 0
def badUseAfterMove (b : LinBuf) : UInt64 :=
  let moved := b.push 42
  moved.freeThen (b.getByte 0).toUInt64
-- With unconditional none, Lean simplifies the entire match to the identity.
-- Keep the case split so the some arm really does reuse a moved scrutinee.
def badSomeReuse (x : Option LinBuf) (skip : Bool) : Option LinBuf :=
  match x with
  | none => if skip then none else LinBuf.alloc 4
  | some _ => x
def badEscapeRo : RoBytes :=
  match LinBuf.alloc 1 with
  | none => RoBytes.empty
  | some b => b.toRoBytes
def badHigherOrder (f : UInt64 → UInt64) : UInt64 := f 1
def badRuntimeNat (n : Nat) : Nat := n + 1

open LambekSpec

private def fillSwapCases : List (Lean.Name × List UInt64) :=
  let swapped : List UInt64 := [33,0x8000000000000000,22]
  [(``entryLinBufFill,[0,4,2,2,65535,0,4,4,0,0x80808080,0]),
   (``entryU64Swap,3 :: swapped), (``entrySliceSwap,3 :: 2 :: swapped)]

private def testFillSwap (entry : Lean.Name) (expected : List UInt64) (fo : FoProg) : IO Unit := do
  let p ← IO.ofExcept (buildProg fo (← IO.ofExcept (computeLayouts fo.adts)))
  let fill := entry == ``entryLinBufFill
  if !fill then
    let ltIdx := countNodes (· matches .branch (.brLtIdx ..) _)
    let [helper] := p.funcs.filter (fun f => f.id != p.main && ltIdx f.body != 0)
      | throw (IO.userError s!"{entry}: expected one swap helper")
    let count := ltIdx helper.body
    unless countNodes (· matches .branch (.brLt ..) _) helper.body == 2 * count &&
        countNodes (· matches .step (.mem (.splitIdxPos ..)) _) helper.body == 2 * count do
      throw (IO.userError s!"{entry}: expected two bounds checks and one suffix split per strict arm")
  for prog in [p,Passes.optProg p] do
    IO.ofExcept (verifyProg prog)
    let run := LambekVM.runSolo prog [] {trace := true}
    unless run.outcome == some (.halted [.word 0] expected []) && run.liveHeapBlocks == 0 do
      throw (IO.userError s!"{entry}: {repr run.outcome}, leaks {run.liveHeapBlocks}")
    let stores := run.events.filterMap fun e => match e.action with
      | .ordStore _ off width _ => some (off,width)
      | _ => none
    if fill then
      -- Four pushes interleaved with fills of lengths 0, 2, 4 and 4.
      unless stores == [0,1,0,1,2,3,0,1,2,3,0,1,2,3].map (·,1) do
        throw (IO.userError s!"unexpected byte stores {stores}")
    else
      let loads := run.events.filterMap fun e => match e.action with
        | .ordLoad _ off width => some (off,width)
        | _ => none
      -- Two exchanges, three no-ops, then three reads for the result.
      let init := if entry == ``entryU64Swap then [0,8,16,0,8,16] else [0,8,16]
      unless stores == (init ++ [0,16,8,16]).map (·,8) &&
          loads == [0,16,8,16,0,8,16].map (·,8) do
        throw (IO.userError s!"{entry}: unexpected loads {loads}, stores {stores}")

private def checkGrow (p : Prog) : Except String Unit := do
  let some entry := p.lookupFunc? p.main | throw "missing entry"
  let [helper] := p.funcs.filter (·.id != p.main) | throw "expected one linbuf_grow"
  let [.packCap pid [] _] := helper.retCaps | throw "missing growth result capability"
  let some pack := p.packs.lookup? pid | throw "missing growth result pack"
  unless pack.disc == .nicheNull 0 && pack.slotCount == 3 && pack.arms.length == 2 do
    throw "expected a three-slot nullable LinBuf"
  let some env := Verify.index p | throw "invalid declaration table"
  let some (_,calls) := Verify.checkFunc env entry | throw "invalid reserve caller"
  unless calls == List.replicate 4 helper.id do throw "reserve sites did not share linbuf_grow"
  let allocs := countNodes (· matches .branch (.brAllocCell ..) _)
  let loops := countNodes (· matches .loop ..)
  if countNodes (· matches .step (.pure (.alu .sub) ..) _) entry.body != 0 then
    throw "spare should project the existing length"
  unless allocs entry.body == 1 && allocs helper.body == 1 &&
      loops entry.body == 0 && loops helper.body != 0 do
    throw "expected the growth allocation and copy loops only in linbuf_grow"
  let run := LambekVM.runSolo p [] { trace := true }
  let expected := ConcOutcome.halted [.word 0] [4,3,3,7,6,20,97,98] []
  unless run.outcome == some expected && run.liveHeapBlocks == 0 do
    throw s!"unexpected reserve execution {repr run.outcome}, live blocks {run.liveHeapBlocks}"
  unless run.events.countP (·.action == .call) == 3 do
    throw "expected the exact-fit reserve to skip linbuf_grow"

private def testGrow (fo : FoProg) : IO Unit := do
  let layouts ← IO.ofExcept (computeLayouts fo.adts)
  let p ← IO.ofExcept (buildProg fo layouts)
  unless p.packs.length == layouts.packs.length + 1 && (p.packs.lookup? fo.adts.size).isSome do
    throw (IO.userError "expected one fresh growth pack")
  for prog in [p, Passes.optProg p] do
    IO.ofExcept (verifyProg prog)
    IO.ofExcept (checkGrow prog)
  IO.println "PASS LinBuf.spare and four reserve sites share one linbuf_grow"
  IO.println "PASS verified and optimized ConcMachine runs, exact output and zero live heap blocks"

private def checkExtend (p : Prog) (len dist count spare : UInt64) : Except String Unit := do
  let some b := LinBuf.alloc (len + spare) | throw "missing match buffer"
  let ref := (b.copyFromRo (RoBytes.ofByteArray history) 1 len).extendWithin dist count
  let expected := ConcOutcome.halted [.word ref.len] (ref.spare :: ref.toList.map UInt8.toUInt64) []
  let run := LambekVM.runSolo p [.word len,.word dist,.word count,.word spare] {trace := true}
  let args := s!"len={len}, dist={dist}, count={count}, spare={spare}"
  unless run.outcome == some expected && run.liveHeapBlocks == 0 do
    throw s!"{args}, got {repr run.outcome}, live blocks {run.liveHeapBlocks}, {repr run.error}"
  -- Check the unaligned pool copy as well as each match store, including slack.
  let stores := run.events.filterMap fun e => match e.action with
    | .ordStore _ off width _ => some (off,width)
    | _ => none
  let chunks := fun (start size num : Nat) => (List.range num).map fun i => (start + size*i,size)
  let l := len.toNat
  let seed := chunks 0 16 (l/16) ++ chunks (l/16*16) 8 (l%16/8) ++ chunks (l/8*8) 1 (l%8)
  let exactWide := dist >= 8 || dist == 1 || dist == 2 || dist == 4
  let n := ref.len.toNat - l
  let words := if exactWide then n / 8 else 0
  -- With 40 spare bytes beyond the match, extendWithin writes batches
  -- of five words or rotates a 16-byte pattern for short distances.
  let wanted := seed ++ (if n + 40 ≤ spare.toNat && dist >= 16 then chunks l 8 (5*((n+39)/40))
    else if n + 40 ≤ spare.toNat && l >= 16 then chunks l 16 ((n+15)/16)
    else chunks l 8 words ++ chunks (l+8*words) 1 (n-8*words))
  unless stores == wanted do throw s!"{args}, unexpected stores {stores}"

private def testExtendSlack (fo : FoProg) : IO Unit := do
  let p ← IO.ofExcept (buildProg fo (← IO.ofExcept (computeLayouts fo.adts)))
  for prog in [p, Passes.optProg p] do
    IO.ofExcept (verifyProg prog)
    for dist in [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,31,32,33,64] do
      for (len,count,slack) in [(dist,7,16),(max dist 16,16,15),(max dist 19,17,16),
                                 (max dist 31,33,0),(max dist 32,65,16),(67,49,32),
                                 (dist,33,40),(max dist 16,65,40)] do
        IO.ofExcept (checkExtend prog len dist count (count+slack))
    for (dist,count,spare) in [(0,9,25),(33,9,25),(8,0,16),(8,9,8),(8,9,24),
                               (8,0xffffffffffffffff,32),(13,258,274),(2,33,274),
                               (8,41,80),(8,41,81),(7,17,56),(7,17,57)] do
      IO.ofExcept (checkExtend prog 32 dist count spare)
  IO.println "PASS 168 tight and slack matches plus 12 boundary cases before and after optimization"
  IO.println "PASS exact match bytes, lengths, spare and store widths, zero live heap blocks"

private def testCopyHist (fo : FoProg) : IO Unit := do
  let p ← IO.ofExcept (buildProg fo (← IO.ofExcept (computeLayouts fo.adts)))
  for prog in [p, Passes.optProg p] do
    IO.ofExcept (verifyProg prog)
    for w in [16,32] do
      for (dist,count,spare) in [(w,0,w),(w,1,w),(w,w,w),(32,w-1,w+1),(31,7,w),
                                 (w-1,1,w),(33,w,w),(w,w+1,w),(w,1,w-1)] do
        let some b := LinBuf.alloc (32 + spare) | throw (IO.userError "missing history buffer")
        let b := seedMatch b
        let ref := if w == 16 then b.copyHist16 dist count else b.copyHist32 dist count
        let expected := ConcOutcome.halted [.word ref.len] (ref.spare :: ref.toList.map UInt8.toUInt64) []
        let run := LambekVM.runSolo prog [.word w,.word dist,.word count,.word spare] {trace := true}
        let stores := run.events.filterMap fun e => match e.action with
          | .ordStore _ off width _ => if off >= 32 then some (off,width) else none
          | _ => none
        let fit := count ≤ w && w ≤ dist && dist ≤ 32 && w ≤ spare
        let wanted := if fit then [(32,16)] ++ (if w == 32 then [(48,16)] else []) else []
        unless run.outcome == some expected && run.liveHeapBlocks == 0 && stores == wanted do
          throw (IO.userError s!"copyHist{w} dist={dist} count={count} spare={spare}, stores={stores}, got {repr run.outcome}")
  IO.println "PASS copyHist16 and copyHist32 bytes, spare, store widths and unchanged misses"

private def testSimd (fo : FoProg) : IO Unit := do
  let p ← IO.ofExcept (buildProg fo (← IO.ofExcept (computeLayouts fo.adts)))
  for prog in [p,Passes.optProg p] do
    IO.ofExcept (verifyProg prog)
    let some types := collectProgTypes prog | throw (IO.userError "missing SIMD types")
    let some fast := fo.funcs.find? (·.origName == ``wideVectors) | throw (IO.userError "no fast path")
    let some fn := prog.lookupFunc? fast.id | throw (IO.userError "missing fast path")
    unless fn.paramCaps.any (fun (_,c) => c == .feat .avx2) do
      throw (IO.userError "missing AVX2 parameter")
    for enabled in [false,true] do
      for i in [0,1,37,38,53,54,0xffffffffffffffff] do
        let some s := initConcState prog [.word i] (LambekVM.initCodeAddrs prog)
          | throw (IO.userError "SIMD initialization failed")
        let out := runSteps prog types zeroMmio noExtern 65536 {s with caps := fun _ => enabled}
          (List.replicate 10000 {})
        let ref := if enabled then simdCase i else baseline (RoBytes.ofByteArray history) i + 154 + 41
        unless out.outcome == some (.halted [.word ref] [] []) &&
            !out.heap.raw.blocks.any (fun b => b.alive && !b.isStatic && !b.isStack) do
          throw (IO.userError s!"SIMD caps={enabled} i={i}, expected {ref}, got {repr out.outcome}")
  IO.println "PASS SIMD, feature packs, scalar bit ops and vector memory with features on and off"

-- Keep a single imported environment for all of the machine fixtures.
def testMachine : IO Unit := loadModule `LambekExtract.Tests [] do
  testSimd (← IO.ofExcept (← monomorphize ``simdCase))
  testGrow (← IO.ofExcept (← monomorphize ``entryLinBufSpare))
  for (entry,expected) in fillSwapCases do
    testFillSwap entry expected (← IO.ofExcept (← monomorphize entry))
  IO.println "PASS byte fill and disjoint buffer and slice swaps, verified before and after optimization"
  testExtendSlack (← IO.ofExcept (← monomorphize ``matchCase))
  testCopyHist (← IO.ofExcept (← monomorphize ``copyHistCase))

namespace Arena

mutual
  inductive Tree where
    | leaf (n : Nat)
    | branch (l r : Tree)
    | many (xs : Forest)
  inductive Forest where
    | nil
    | cons (x : Tree) (xs : Forest)
end

mutual
  def weight : Tree → Nat
    | .leaf n => n
    | .branch l r => weight l + weight r
    | .many xs => total xs
  def total : Forest → Nat
    | .nil => 0
    | .cons t ts => weight t + total ts
end

@[noinline, nospecialize] def twice (f : Nat → Nat) (x : Nat) := f (f x)

@[noinline] def traverse (xs : List Tree) (inc : Nat) : Except String Nat := do
  let ns := xs.map fun t => twice (fun x => x+inc) (weight t)
  let some pivot := ns.find? (· > 6) | throw "no pivot"
  let ys ← ns.mapM fun x => if x == 0 then .error "zero" else .ok (x*pivot)
  if ys.any (· == 0) || !ys.all (· < 1000) then throw "bounds"
  let count := Id.run do
    let mut n := 0
    for x in ys do n := n+x
    return n
  return count + ys.foldl (· + ·) 0

def trees : UInt64 :=
  let t := Tree.branch (.leaf 2) (.leaf 3)
  let f := Tree.many (.cons t (.cons (.leaf 7) .nil))
  match traverse [t,f,.leaf 1] 2, traverse [] 1 with
  | .ok n, .error "no pivot" => if n == 540 then 0 else 41
  | _, _ => 42

@[noinline] def arithmetic (d k : Nat) (x y : Int) : UInt64 :=
  let a := 2^k
  let b := (2^64 - 1 : Nat)
  let q := a / d
  let z := a*b + q
  if b + 1 != 2^64 || UInt64.ofNat b != 0xffffffffffffffff || UInt64.ofNat (b+1) != 0 then 51
  else if a.log2 != k || !a.testBit k || a.testBit (k-1) || q*d+a%d != a then 52
  else if z / b != a + q/b || z % b != q % b || (z <<< 71) >>> 71 != z then 53
  else if ((z ^^^ a) ^^^ a) != z || (a ||| b) &&& b != b || Nat.gcd (a*d) (a*2) != a then 54
  else if x.emod y != 2 || x.ediv y != -4 || x.tdiv y != -3 || x.tmod y != -3 then 55
  else if x.ediv (-y) != 4 || x.emod (-y) != 2 || (x*y-x).natAbs != 72 then 56
  else if x.toNat != 0 || (-x+y).toNat != 23 || Int.negSucc a + Int.ofNat a != -1 then 57
  else if (a / 0 != 0) || (a % 0 != a) || x.emod 0 != x || x.ediv 0 != 0 then 58
  else 0

def big : UInt64 := arithmetic 37 80 (-18) 5

@[noinline] def buildArrays (n : Nat) : Array Nat × ByteArray := Id.run do
  let mut a := #[]
  let mut b := ByteArray.empty
  for i in [:n] do
    a := a.push (i+1)
    b := b.push (UInt8.ofNat i)
  return (a,b)

def arrays : UInt64 :=
  let (a,b) := buildArrays 5000
  let a' := ((a.set! 4096 23).setIfInBounds 1 32).modify 1 (· + 9)
  let b' := b.set! 4096 91
  let c := a'.extract 15 4211 ++ a.extract 99 104
  let d := b'.extract 63 4997 ++ b.extract 10 101
  let e := b.copySlice 37 d 120 4000
  let r := Array.replicate 5000 42
  if a.size != 5000 || b.size != 5000 || a[4096]! != 4097 || b[4096]! != 0 then 61
  else if a'[4096]! != 23 || b'[4096]! != 91 || a'[1]! != 41 || a[1]! != 2 then 62
  else if c.size != 4201 || c[4081]! != 23 || c[4200]! != 104 || c.pop.size != 4200 then 63
  else if d.size != 5025 || d[4033]! != 91 || d[5024]! != 100 || e[4033]! != 110 then 64
  else if e[119]! != d[119]! || e[4120]! != d[4120]! || e[120]! != 37 then 65
  else if r.size != 5000 || r[4999]! != 42 || c.getD 9999 73 != 73 then 66
  else if (a.extract 0 3).reverse.toList != [3,2,1] || (b.extract 0 3).toList != [0,1,2] then 67
  else 0

@[noinline] def formatText (n : Nat) (i : Int) (s : String) := s!"{s}:{n}:{i}"
def strings : UInt64 :=
  let s := String.ofList ['λ','☃','🐈']
  let t := formatText (2^80) (-17) s
  let b := s.toUTF8
  if t != "λ☃🐈:1208925819614629174706176:-17" || !t.startsWith s then 71
  else if s.length != 3 || s.utf8ByteSize != 9 || b.size != 9 || b[8]! != 136 then 72
  else if s.toList != ['λ','☃','🐈'] || s.push '!' != s ++ "!" || s.isEmpty then 73
  else 0

@[noinline] def sample (count : Nat) : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [.bits (.int .u64)],
    retCaps := [], numVals := count, numCaps := 1, numPacks := 0,
    body := .step (.pure (.const .u64 42) [] 0) (.ret [0] [] {}) }
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [f], main := 0 }

def compiler : UInt64 :=
  match verifyProg (sample 1), verifyProg (sample 2) with
  | .ok (), .error "invalid function" => 0
  | .ok (), _ => 81
  | _, _ => 82

@[noinline] def scratch (x : UInt64) := List.replicate 64 x

private def markLoop (outer : List UInt64) : Nat → UInt64 → UInt64
  | 0, acc => if outer == [11,22] && acc == 110000 then 0 else 91
  | n+1, acc =>
    let next := withArenaMark acc fun a =>
      let xs := scratch (outer.headD 0)
      a + xs.getLast?.getD 0
    markLoop outer n next

def marks : UInt64 := markLoop [11,22] 10000 0

def markProduct : UInt64 :=
  match LinBuf.alloc 8 with
  | none => 92
  | some b =>
    let (b,n) := withArenaMark b fun buf =>
      let xs := scratch 41
      (buf.push (xs.headD 0).toUInt8, xs.getLast?.getD 0)
    let x := b.getByte 0
    b.freeThen (if x == 41 && n == 41 then 0 else 93)

def badMark (x : UInt64) := withArenaMark x fun a => some (a, [a])

-- Build fresh data behind garbage so stale indices cannot satisfy the
-- checks by pointing at the same layout after a rewind.
@[noinline] def compactPayload (n : Nat) :=
  let (ns,bs) := buildArrays n
  let z := 2^80 + ns[16]!
  let leaf := Tree.leaf z
  let tree := Tree.many (.cons (.branch leaf (.leaf n)) .nil)
  let a := (Array.replicate 513 (some tree)).set! 17 none
  let raw := (Array.replicate 35 (0xfffffffffffffffe : UInt64)).set! 16 24
  (z, Int.negSucc z, "λ☃🐈".push '!', bs, raw, #[a], ns)

def compactData : UInt64 :=
  let pairs := withArenaCompact (#[10,20,30] : Array UInt64) fun xs => xs.zipIdx
  let n := withArenaCompact (1031 : UInt64) fun x => (scratch x).headD 0
  let (z,i,s,b,raw,trees',ns) := withArenaCompact n.toNat compactPayload
  let bigNat := 2^80 + 17
  if pairs[2]! != (30,2) then 117
  else if z != bigNat || i != -(Int.ofNat bigNat + 1) || s != "λ☃🐈!" then 101
  else if b.size != 1031 || b[63]! != 63 || b[1024]! != 0 || b[1030]! != 6 then 102
  else if raw.size != 35 || raw[16]! != 24 || raw[34]! != 0xfffffffffffffffe then 103
  else if ns[1024]! != 1025 || ns[1030]! != 1031 then 104
  else
    let a := trees'[0]!
    if a.size != 513 || a[17]!.isSome then 105 else
    match a[512]! with
    | some tree => if weight tree == bigNat + 1031 then 0 else 106
    | none => 107

-- Returning an old root without allocating takes the fast path. The second
-- callback creates garbage and a new cons whose tail must stay shared.
def compactSmall : UInt64 :=
  let xs := withArenaCompact [11,22] fun (ys : List UInt64) => ys
  let zs := withArenaCompact xs fun ys => (scratch 33).headD 0 :: ys
  if zs == [33,11,22] && xs == [11,22] then 0 else 108

-- A capability-bearing product is linked as a register pack. No arena
-- pointer crosses this exit, so the scalar rewind rule still applies.
def compactProduct : UInt64 :=
  match LinBuf.alloc 8 with
  | none => 112
  | some buf =>
    let (b,x) := withArenaCompact buf fun v =>
      let n := (scratch 42).headD 0
      (v.push n.toUInt8,n)
    let y := b.getByte 0
    b.freeThen (if x == 42 && y == 42 then 0 else 113)

@[noinline] def largeList (x : UInt64) := List.replicate 20000 x

def compactLong : UInt64 :=
  let xs := withArenaCompact 7 largeList
  if xs.length == 20000 && xs.foldl (· + ·) 0 == 140000 then 0 else 109

private def compactLoop : Nat → List UInt64 → UInt64
  | 0, xs => if xs.length == 4352 && xs.headD 0 == 257 && xs.getLast?.getD 0 == 1 then 0 else 110
  | n+1, xs =>
    let ys := withArenaCompact xs fun prev =>
      let dead := List.replicate 4096 (prev.headD 0 + 1)
      dead.getLast?.getD 0 :: prev
    compactLoop n ys

-- Over 24 MiB of dead cons cells, plus a shared prefix of at least 96 KiB
-- on every iteration. Neither may accumulate across the compact exits.
def compactBounded : UInt64 := compactLoop 256 (List.replicate 4096 1)

-- A replicated value shares subtrees in the source. Its expanded copy
-- needs more capacity than the original arena when appended.
def compactReplicate : UInt64 :=
  let a := withArenaCompact (8193 : Nat) fun n => Array.replicate n (some (n, n+1))
  if a.size == 8193 && a[8192]! == some (8193,8194) then 0 else 111

private def compactCases := [(``compactSmall,compactSmall), (``compactProduct,compactProduct),
  (``compactData,compactData),
  (``compactLong,compactLong), (``compactBounded,compactBounded), (``compactReplicate,compactReplicate)]

-- Probe the extracted growth policy directly. The Lean vector model
-- specifies the capacity bounds but uses doubling at every size.
@[noinline] def grownWords (cap extra : UInt64) : UInt64 :=
  match LinU64Vec.alloc cap with
  | none => 0
  | some v =>
    match v.reserve extra with
    | none => 0
    | some w =>
      let size := w.cap
      w.freeThen size

def vecGrowth : UInt64 :=
  if grownWords 4194303 4194304 != 8388606 then 114
  else if grownWords 4194304 4194305 != 5242880 then 115
  else if grownWords 4194305 6000000 != 6000000 then 116
  else 0

-- Use the compiled extractor here so the large recursive cases do not
-- retain a second Lean environment alongside the interpreter.
private def extractArena (entry : Lean.Name) (flags : Array String) (path : System.FilePath) :
    IO Unit := do
  discard <| IO.Process.run {
    cmd := ".lake/build/bin/lambek_extract"
    args := flags ++ #["--module","LambekExtract.Tests","--entry",entry.toString,
                       "--emit","lirb","--out",path.toString] }

def testCompact : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "compact.lirb"
  for (entry,ref) in compactCases do
    unless ref == 0 do throw (IO.userError s!"{entry} failed in Lean with code {ref}")
    for flags in [#["--arena"],#["--arena","--opt"]] do
      extractArena entry flags path
      let info ← IO.Process.run {
        cmd := ".lake/build/bin/lambek", args := #["verify",path.toString] }
      unless info.contains "solo=true" do throw (IO.userError s!"{entry} {info}")
    IO.println s!"PASS {entry} verified solo before and after optimization"

/-- Run with `lean --run lean/LambekExtract/Tests.lean arena` in the Lake
environment after building the extractor and both backends. Each extraction
checks the generated program before writing LIRB, including after --opt. -/
def testTargets : IO Unit := IO.FS.withTempDir fun dir => do
  let bin := ".lake/build/bin/"
  let input := "hello λLambek\n"
  let bytes := RoBytes.ofByteArray input.toUTF8
  let echo := input ++ s!"{checksum bytes 0 0}\n1\n"
  let rejected ← IO.Process.output {
    cmd := bin ++ "lambek_extract"
    args := #["--arena","--module","LambekExtract.Tests","--entry",(``badMark).toString,
              "--emit","lirb","--out",(dir / "bad.lirb").toString] }
  unless rejected.exitCode != 0 && rejected.stderr.contains "contains an arena reference" do
    throw (IO.userError s!"expected an arena escape diagnostic, got {rejected.stderr}")
  for (entry,ref) in compactCases ++ [(``vecGrowth,0), (``marks,marks), (``markProduct,markProduct), (``trees,trees), (``big,big), (``arrays,arrays), (``strings,strings),
                      (``entryIoEcho,0), (``compiler,compiler)] do
    unless ref == 0 do throw (IO.userError s!"{entry} failed in Lean with code {ref}")
    let isEcho := entry == ``entryIoEcho
    let expected := if isEcho then echo else ""
    let lirb := dir / "test.lirb"
    for opt in [false,true] do
      let flags := if opt then #["--arena","--opt"] else #["--arena"]
      extractArena entry flags lirb
      for arch in ["x86_64","aarch64","wasm"] do
        let out := (dir / arch).toString
        let args := #["-o",out,lirb.toString]
        let run : IO.Process.SpawnArgs ← if arch == "wasm" then do
            discard <| IO.Process.run { cmd := bin ++ "lambek_wasm", args }
            pure { cmd := "wasmtime", args := #[out] }
          else do
            discard <| IO.Process.run {
              cmd := bin ++ "lambek_native"
              args := #["-j","4","--arch",arch] ++ args }
            discard <| IO.Process.run { cmd := "chmod", args := #["u+x",out] }
            -- Only the initial arena fits. This also forces compactSmall
            -- through the temporary allocation failure path.
            pure (if arch == "x86_64" && (entry == ``marks || entry == ``compactSmall) then
                    { cmd := "timeout", args := #["10","prlimit","--data=16384","--",out] }
                  else if arch == "x86_64" && (entry == ``compactLong || entry == ``compactBounded) then
                    { cmd := "timeout", args := #["20","prlimit","--data=2097152","--stack=262144","--",out] }
                  else if arch == "x86_64" then { cmd := out }
                  else { cmd := "qemu-aarch64-static", args := #[out] })
        let result ← IO.Process.output run (if isEcho then some input else none)
        unless result.exitCode == ref.toUInt32 && result.stdout == expected do
          throw (IO.userError s!"{entry} {flags} {arch} exited {result.exitCode}, stdout {repr result.stdout}, stderr {result.stderr}")
      IO.println s!"PASS {entry} {flags} {(← lirb.metadata).byteSize} bytes, x86_64, aarch64, wasm"

end Arena

end LambekExtract.Tests

open LambekExtract.Tests

def main (args : List String) : IO UInt32 := do
  if args == ["arena"] then
    Arena.testTargets
    return 0
  if args.isEmpty then
    Arena.testCompact
    testMachine
    return 0
  let result ← match args with
    | ["entryArithBitOps"] => entryArithBitOps
    | ["entryStaticRoWide"] => entryStaticRoWide
    | ["entryLinBufLz77"] => entryLinBufLz77
    | ["entryExtendSlack"] => entryExtendSlack
    | ["entryLinBufSpare"] => entryLinBufSpare
    | ["entryLinBufFill"] => entryLinBufFill
    | ["entryU64Swap"] => entryU64Swap
    | ["entrySliceSwap"] => entrySliceSwap
    | ["entryMultiArmAdt"] => entryMultiArmAdt
    | ["entryTyped"] => entryTyped
    | ["entryParallel"] => entryParallel
    | ["entryWork"] => entryWork
    | ["entryWorkAlias"] => entryWorkAlias
    | ["entryIoEcho"] => entryIoEcho
    | ["trees"] => pure Arena.trees
    | ["big"] => pure Arena.big
    | ["arrays"] => pure Arena.arrays
    | ["strings"] => pure Arena.strings
    | ["compiler"] => pure Arena.compiler
    | _ => throw (IO.userError "expected one positive fixture name")
  return result.toUInt32
