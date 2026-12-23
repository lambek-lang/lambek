import LambekKernel.Env

namespace LambekKernel.Sha256
open LambekStd

structure Digest where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

def Digest.beq (lhs rhs : Digest) : Bool :=
  lhs.h0 == rhs.h0 && lhs.h1 == rhs.h1 && lhs.h2 == rhs.h2 && lhs.h3 == rhs.h3 &&
  lhs.h4 == rhs.h4 && lhs.h5 == rhs.h5 && lhs.h6 == rhs.h6 && lhs.h7 == rhs.h7

instance : BEq Digest := ⟨Digest.beq⟩

private def hexWord (src : RoBytes) (pos fuel : UInt64) (acc : UInt32) : Option UInt32 :=
  if fuel = 0 then some acc else
  let ch := (src.getByte pos).toUInt32
  let digit := if 48 <= ch && ch <= 57 then ch - 48
    else if 65 <= ch && ch <= 70 then ch - 55
    else if 97 <= ch && ch <= 102 then ch - 87 else 16
  if digit == 16 then none else hexWord src (pos+1) (fuel-1) ((acc <<< 4) ||| digit)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def Digest.parseHex (src : RoBytes) : Option Digest := do
  if src.len != 64 then none else
  return ⟨← hexWord src 0 8 0, ← hexWord src 8 8 0, ← hexWord src 16 8 0, ← hexWord src 24 8 0,
          ← hexWord src 32 8 0, ← hexWord src 40 8 0, ← hexWord src 48 8 0, ← hexWord src 56 8 0⟩

structure Block where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

structure State where
  hash : Digest
  block : Block
  totalBytes : UInt64

private def emptyBlock : Block := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def init : State :=
  ⟨⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩, emptyBlock, 0⟩

private def roundConstants : ByteArray := ⟨#[
  0x98, 0x2f, 0x8a, 0x42, 0x91, 0x44, 0x37, 0x71, 0xcf, 0xfb, 0xc0, 0xb5, 0xa5, 0xdb, 0xb5, 0xe9,
  0x5b, 0xc2, 0x56, 0x39, 0xf1, 0x11, 0xf1, 0x59, 0xa4, 0x82, 0x3f, 0x92, 0xd5, 0x5e, 0x1c, 0xab,
  0x98, 0xaa, 0x07, 0xd8, 0x01, 0x5b, 0x83, 0x12, 0xbe, 0x85, 0x31, 0x24, 0xc3, 0x7d, 0x0c, 0x55,
  0x74, 0x5d, 0xbe, 0x72, 0xfe, 0xb1, 0xde, 0x80, 0xa7, 0x06, 0xdc, 0x9b, 0x74, 0xf1, 0x9b, 0xc1,
  0xc1, 0x69, 0x9b, 0xe4, 0x86, 0x47, 0xbe, 0xef, 0xc6, 0x9d, 0xc1, 0x0f, 0xcc, 0xa1, 0x0c, 0x24,
  0x6f, 0x2c, 0xe9, 0x2d, 0xaa, 0x84, 0x74, 0x4a, 0xdc, 0xa9, 0xb0, 0x5c, 0xda, 0x88, 0xf9, 0x76,
  0x52, 0x51, 0x3e, 0x98, 0x6d, 0xc6, 0x31, 0xa8, 0xc8, 0x27, 0x03, 0xb0, 0xc7, 0x7f, 0x59, 0xbf,
  0xf3, 0x0b, 0xe0, 0xc6, 0x47, 0x91, 0xa7, 0xd5, 0x51, 0x63, 0xca, 0x06, 0x67, 0x29, 0x29, 0x14,
  0x85, 0x0a, 0xb7, 0x27, 0x38, 0x21, 0x1b, 0x2e, 0xfc, 0x6d, 0x2c, 0x4d, 0x13, 0x0d, 0x38, 0x53,
  0x54, 0x73, 0x0a, 0x65, 0xbb, 0x0a, 0x6a, 0x76, 0x2e, 0xc9, 0xc2, 0x81, 0x85, 0x2c, 0x72, 0x92,
  0xa1, 0xe8, 0xbf, 0xa2, 0x4b, 0x66, 0x1a, 0xa8, 0x70, 0x8b, 0x4b, 0xc2, 0xa3, 0x51, 0x6c, 0xc7,
  0x19, 0xe8, 0x92, 0xd1, 0x24, 0x06, 0x99, 0xd6, 0x85, 0x35, 0x0e, 0xf4, 0x70, 0xa0, 0x6a, 0x10,
  0x16, 0xc1, 0xa4, 0x19, 0x08, 0x6c, 0x37, 0x1e, 0x4c, 0x77, 0x48, 0x27, 0xb5, 0xbc, 0xb0, 0x34,
  0xb3, 0x0c, 0x1c, 0x39, 0x4a, 0xaa, 0xd8, 0x4e, 0x4f, 0xca, 0x9c, 0x5b, 0xf3, 0x6f, 0x2e, 0x68,
  0xee, 0x82, 0x8f, 0x74, 0x6f, 0x63, 0xa5, 0x78, 0x14, 0x78, 0xc8, 0x84, 0x08, 0x02, 0xc7, 0x8c,
  0xfa, 0xff, 0xbe, 0x90, 0xeb, 0x6c, 0x50, 0xa4, 0xf7, 0xa3, 0xf9, 0xbe, 0xf2, 0x78, 0x71, 0xc6]⟩

@[inline] private def rotate (word shift : UInt32) : UInt32 :=
  (word >>> shift) ||| (word <<< (32-shift))

@[inline] private def advance (win : Block) (word : UInt32) : Block :=
  ⟨win.w1, win.w2, win.w3, win.w4, win.w5, win.w6, win.w7, win.w8,
   win.w9, win.w10, win.w11, win.w12, win.w13, win.w14, win.w15, word⟩

private def rounds (win : Block) (work : Digest) (fuel : UInt64) : Digest :=
  if fuel = 0 then work else
  let key := (RoBytes.ofByteArray roundConstants).readU32LE (4 * (64-fuel))
  let sigma0 := rotate win.w1 7 ^^^ rotate win.w1 18 ^^^ (win.w1 >>> 3)
  let sigma1 := rotate win.w14 17 ^^^ rotate win.w14 19 ^^^ (win.w14 >>> 10)
  let next := win.w0 + sigma0 + win.w9 + sigma1
  let sum0 := rotate work.h0 2 ^^^ rotate work.h0 13 ^^^ rotate work.h0 22
  let sum1 := rotate work.h4 6 ^^^ rotate work.h4 11 ^^^ rotate work.h4 25
  let choose := work.h6 ^^^ (work.h4 &&& (work.h5 ^^^ work.h6))
  let majority := (work.h0 &&& work.h1) ^^^ ((work.h0 ^^^ work.h1) &&& work.h2)
  let tmp := work.h7 + sum1 + choose + key + win.w0
  rounds (advance win next) ⟨tmp + sum0 + majority, work.h0, work.h1, work.h2,
    work.h3 + tmp, work.h4, work.h5, work.h6⟩ (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] private def compress (hash : Digest) (block : Block) : Digest :=
  let work := rounds block hash 64
  ⟨hash.h0 + work.h0, hash.h1 + work.h1, hash.h2 + work.h2, hash.h3 + work.h3,
   hash.h4 + work.h4, hash.h5 + work.h5, hash.h6 + work.h6, hash.h7 + work.h7⟩

@[inline] private def bswap32 (word : UInt32) : UInt32 :=
  ((word &&& (0xff : UInt32)) <<< 24) ||| ((word &&& (0xff00 : UInt32)) <<< 8) |||
  ((word >>> 8) &&& (0xff00 : UInt32)) ||| (word >>> 24)

@[inline] private def updateWordBE (state : State) (word : UInt32) : State :=
  let block := advance state.block word
  let count := state.totalBytes + 4
  if count &&& 63 == 0 then ⟨compress state.hash block, emptyBlock, count⟩
  else ⟨state.hash, block, count⟩

@[inline] def updateByte (state : State) (byte : UInt8) : State :=
  let block := if state.totalBytes &&& 3 == 0 then advance state.block byte.toUInt32
    else { state.block with w15 := (state.block.w15 <<< 8) ||| byte.toUInt32 }
  let count := state.totalBytes + 1
  if count &&& 63 == 0 then ⟨compress state.hash block, emptyBlock, count⟩
  else ⟨state.hash, block, count⟩

@[noinline] private def updateWordBEUnaligned (state : State) (be : UInt32) (rem : UInt64) : State :=
  if rem == 0 then updateWordBE state be
  else if rem == 1 then
    let block := { state.block with w15 := (state.block.w15 <<< 24) ||| (be >>> 8) }
    let count3 := state.totalBytes + 3
    if count3 &&& 63 == 0 then
      ⟨compress state.hash block, advance emptyBlock (be &&& 0xff), count3 + 1⟩
    else ⟨state.hash, advance block (be &&& 0xff), count3 + 1⟩
  else if rem == 2 then
    let block := { state.block with w15 := (state.block.w15 <<< 16) ||| (be >>> 16) }
    let count2 := state.totalBytes + 2
    if count2 &&& 63 == 0 then
      ⟨compress state.hash block, advance emptyBlock (be &&& 0xffff), count2 + 2⟩
    else ⟨state.hash, advance block (be &&& 0xffff), count2 + 2⟩
  else
    let block := { state.block with w15 := (state.block.w15 <<< 8) ||| (be >>> 24) }
    let count1 := state.totalBytes + 1
    if count1 &&& 63 == 0 then
      ⟨compress state.hash block, advance emptyBlock (be &&& 0xffffff), count1 + 3⟩
    else ⟨state.hash, advance block (be &&& 0xffffff), count1 + 3⟩

def updateU32LE (state : State) (word : UInt32) : State :=
  updateWordBEUnaligned state (bswap32 word) (state.totalBytes &&& 3)

def updateU64LE (state : State) (word : UInt64) : State :=
  let rem := state.totalBytes &&& 3
  let state := updateWordBEUnaligned state (bswap32 word.toUInt32) rem
  updateWordBEUnaligned state (bswap32 (word >>> 32).toUInt32) rem

@[noinline] def updateDigestLE (state : State) (d : Digest) : State :=
  let rem := state.totalBytes &&& 3
  let state := updateWordBEUnaligned state (bswap32 d.h0) rem
  let state := updateWordBEUnaligned state (bswap32 d.h1) rem
  let state := updateWordBEUnaligned state (bswap32 d.h2) rem
  let state := updateWordBEUnaligned state (bswap32 d.h3) rem
  let state := updateWordBEUnaligned state (bswap32 d.h4) rem
  let state := updateWordBEUnaligned state (bswap32 d.h5) rem
  let state := updateWordBEUnaligned state (bswap32 d.h6) rem
  updateWordBEUnaligned state (bswap32 d.h7) rem

def updateRo (state : State) (src : RoBytes) (off len : UInt64) : State :=
  if len = 0 then state else updateRo (updateByte state (src.getByte off)) src (off+1) (len-1)
termination_by len.toNat
decreasing_by exact pred64_lt (by assumption)

private def updateLinBuf (state : State) (b : LinBuf) (off len : UInt64) : LinBuf × State :=
  if len = 0 then (b, state) else
  let byte := b.getByte off
  updateLinBuf (updateByte state byte) b (off + 1) (len - 1)
termination_by len.toNat
decreasing_by exact pred64_lt (by assumption)

private def padWords (state : State) (words : UInt64) : State :=
  if words = 0 then state else padWords (updateWordBE state 0) (words-1)
termination_by words.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] def finish (state : State) : Digest :=
  let count := state.totalBytes
  let bits := count * 8
  let state := updateByte state 128
  let rem := (119 - (count &&& 63)) &&& 63
  let align := rem &&& 3
  let state :=
    if align == 0 then state
    else if align == 1 then updateByte state 0
    else if align == 2 then updateByte (updateByte state 0) 0
    else updateByte (updateByte (updateByte state 0) 0) 0
  let state := padWords state (rem >>> 2)
  let state := updateWordBE state (bits >>> 32).toUInt32
  (updateWordBE state bits.toUInt32).hash

def hashRo (src : RoBytes) : Digest := finish (updateRo init src 0 src.len)

@[noinline] def hashLinBuf (b : LinBuf) : LinBuf × Digest :=
  let (b, st) := updateLinBuf init b 0 b.len
  (b, finish st)

private def vector (msg expected : String) : Bool :=
  match Digest.parseHex (RoBytes.ofByteArray expected.toUTF8) with
  | none => false
  | some digest => digest.beq (hashRo (RoBytes.ofByteArray msg.toUTF8))

#guard vector "" "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard vector "abc" "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard vector "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard vector ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
  "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
#guard (finish (updateU64LE (updateU32LE init 0x64636261) 0x6c6b6a6968676665)).beq
  (hashRo (RoBytes.ofByteArray "abcdefghijkl".toUTF8))
-- Test unaligned updateU32LE and updateDigestLE across all 4 byte alignments and 64-byte boundaries
#guard Id.run do
  let d : Digest := ⟨0x64636261, 0x68676665, 0x6c6b6a69, 0x706f6e6d,
                     0x74737271, 0x78777675, 0x32317a79, 0x36353433⟩
  let payload := "abcdefghijklmnopqrstuvwxyz123456"
  for pfx in ["", "A", "AB", "ABC",
              "01234567890123456789012345678901234567890123456789012345",
              "012345678901234567890123456789012345678901234567890123456",
              "0123456789012345678901234567890123456789012345678901234567",
              "01234567890123456789012345678901234567890123456789012345678",
              "012345678901234567890123456789012345678901234567890123456789012",
              "0123456789012345678901234567890123456789012345678901234567890123"] do
    let s1 := updateDigestLE (updateRo init (RoBytes.ofByteArray pfx.toUTF8) 0 pfx.utf8ByteSize.toUInt64) d
    let s2 := hashRo (RoBytes.ofByteArray (pfx ++ payload).toUTF8)
    if !(finish s1).beq s2 then return false
  return true
#guard (Digest.parseHex (RoBytes.ofByteArray
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ag".toUTF8)).isNone

end LambekKernel.Sha256
