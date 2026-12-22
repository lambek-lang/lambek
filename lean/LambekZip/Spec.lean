import LambekZip.ChecksumSpec
import LambekZip.HuffmanSpec

/-! List semantics for DEFLATE, zlib and gzip. A bit reader returns the
unconsumed suffix. Only the block layer converts it back to a byte offset. -/

namespace LambekZip

def bytesToBits (bs : List UInt8) : List Bool :=
  bs.flatMap fun b => (List.range 8).map b.toNat.testBit

def takeBits (n : Nat) (bits : List Bool) : Option (Nat × List Bool) := do
  let front := bits.take n
  guard (front.length = n)
  return (bitsToNat front, bits.drop n)

def alignToByte (bitPos : Nat) : Nat := (bitPos + 7) / 8 * 8

/-- RFC 1951 §3.2.5. Reserved symbols have no base or extra bits. -/
def lenBase (code : Nat) : Option (Nat × Nat) :=
  if code < 257 then none else
    [(3,0), (4,0), (5,0), (6,0), (7,0), (8,0), (9,0), (10,0),
     (11,1), (13,1), (15,1), (17,1), (19,2), (23,2), (27,2), (31,2),
     (35,3), (43,3), (51,3), (59,3), (67,4), (83,4), (99,4), (115,4),
     (131,5), (163,5), (195,5), (227,5), (258,0)][code - 257]?

def distBase (code : Nat) : Option (Nat × Nat) :=
  [(1,0), (2,0), (3,0), (4,0), (5,1), (7,1), (9,2), (13,2),
   (17,3), (25,3), (33,4), (49,4), (65,5), (97,5), (129,6), (193,6),
   (257,7), (385,7), (513,8), (769,8), (1025,9), (1537,9), (2049,10),
   (3073,10), (4097,11), (6145,11), (8193,12), (12289,12),
   (16385,13), (24577,13)][code]?

def codeLenOrder : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- Each new byte immediately becomes part of the readable history. -/
def lz77ExtendList (out : List UInt8) (dist count : Nat) : Option (List UInt8) :=
  if 0 < dist ∧ dist ≤ out.length then
    match count with
    | 0 => some out
    | n+1 =>
      lz77ExtendList (out ++ [out[out.length - dist]?.getD 0]) dist n
  else none

theorem lz77ExtendList_zero {out : List UInt8} {dist : Nat}
    (h : 0 < dist ∧ dist ≤ out.length) : lz77ExtendList out dist 0 = some out := by
  rw [lz77ExtendList, ite_eq_left h]

theorem lz77ExtendList_succ {out : List UInt8} {dist n : Nat}
    (h : 0 < dist ∧ dist ≤ out.length) :
    lz77ExtendList out dist (n+1) =
      lz77ExtendList (out ++ [out[out.length - dist]?.getD 0]) dist n := by
  rw [lz77ExtendList, ite_eq_left h]

theorem lz77ExtendList_invalid {out : List UInt8} {dist count : Nat}
    (h : ¬(0 < dist ∧ dist ≤ out.length)) : lz77ExtendList out dist count = none := by
  rw [lz77ExtendList.eq_def, ite_eq_right h]

/-- A copy can be split at any byte, including inside an overlapping run. -/
theorem lz77ExtendList_add (out : List UInt8) (dist m n : Nat) :
    lz77ExtendList out dist (m + n) =
      (lz77ExtendList out dist m).bind (fun mid => lz77ExtendList mid dist n) := by
  induction m generalizing out with
  | zero =>
    rw [Nat.zero_add]
    by_cases h : 0 < dist ∧ dist ≤ out.length
    · rw [lz77ExtendList_zero h]; rfl
    · rw [lz77ExtendList_invalid h, lz77ExtendList_invalid h]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    by_cases h : 0 < dist ∧ dist ≤ out.length
    · rw [lz77ExtendList_succ h, lz77ExtendList_succ h, ih]
    · rw [lz77ExtendList_invalid h, lz77ExtendList_invalid h]; rfl

theorem lz77ExtendList_length {out result : List UInt8} {dist count : Nat}
    (h : lz77ExtendList out dist count = some result) :
    result.length = out.length + count := by
  induction count generalizing out with
  | zero =>
    rw [lz77ExtendList] at h
    split at h
    · cases h; rfl
    · contradiction
  | succ n ih =>
    rw [lz77ExtendList] at h
    split at h
    · have he := ih h
      rw [List.length_append, List.length_singleton, Nat.add_right_comm, Nat.add_assoc] at he
      exact he
    · contradiction

def readSymbol (t : CanonicalTable) (bits : List Bool) : Option (Nat × List Bool) := do
  let (sym, len) ← decodeSymbolSpec t bits
  return (sym, bits.drop len)

def readExtra (base width : Nat) (bits : List Bool) : Option (Nat × List Bool) := do
  let (extra, rest) ← takeBits width bits
  return (base + extra, rest)

def readCodeLengths : List Nat → List Nat → List Bool → Option (List Nat × List Bool)
  | [], lengths, bits => some (lengths, bits)
  | idx :: indices, lengths, bits => do
    let (n, rest) ← takeBits 3 bits
    readCodeLengths indices (lengths.set idx n) rest

def readRun (sym : Nat) (prev : Option Nat) (bits : List Bool) :
    Option (Nat × Nat × List Bool) := do
  if sym ≤ 15 then return (sym, 1, bits)
  let (value, base, width) ← match sym with
    | 16 => do pure (← prev, 3, 2)
    | 17 => some (0, 3, 3)
    | 18 => some (0, 11, 7)
    | _ => none
  let (count, rest) ← readExtra base width bits
  return (value, count, rest)

/-- §3.2.7 specifies one sequence. A repeat may straddle the alphabet split
but cannot run past the combined end. Every run consumes at least one slot. -/
def expandLengths (t : CanonicalTable) (total : Nat) :
    Nat → List Nat → List Bool → Option (List Nat × List Bool)
  | 0, _, _ => none
  | fuel+1, rev, bits => do
    if rev.length = total then return (rev.reverse, bits)
    let (sym, bits) ← readSymbol t bits
    let (value, count, rest) ← readRun sym rev.head? bits
    guard (rev.length + count ≤ total)
    expandLengths t total fuel (List.replicate count value ++ rev) rest

def dynamicTables (bits : List Bool) : Option (CanonicalTable × CanonicalTable × List Bool) := do
  let (nlit, bits) ← readExtra 257 5 bits
  guard (nlit ≤ 286)
  let (ndist, bits) ← readExtra 1 5 bits
  let (ncl, bits) ← readExtra 4 4 bits
  let (cl, bits) ← readCodeLengths (codeLenOrder.take ncl) (List.replicate 19 0) bits
  guard (kraftSum cl = 2^maxCodeBits)
  let ct ← buildCanonicalTable cl
  let total := nlit + ndist
  let (lengths, bits) ← expandLengths ct total (total + 1) [] bits
  let (ll, dd) := lengths.splitAt nlit
  guard (ll.getD 256 0 ≠ 0)
  let lit ← buildCanonicalTable ll
  let dist ← buildCanonicalTable dd
  return (lit, dist, bits)

def readMatch (dist : CanonicalTable) (sym window : Nat) (bits : List Bool)
    (out : List UInt8) : Option (List UInt8 × List Bool) := do
  let (base, width) ← lenBase sym
  let (count, bits) ← readExtra base width bits
  let (dsym, bits) ← readSymbol dist bits
  let (base, width) ← distBase dsym
  let (distance, bits) ← readExtra base width bits
  guard (distance ≤ window)
  let out ← lz77ExtendList out distance count
  return (out, bits)

def compressedBlock (lit dist : CanonicalTable) (window : Nat) :
    Nat → List UInt8 → List Bool → Option (List UInt8 × List Bool)
  | 0, _, _ => none
  | fuel+1, out, bits => do
    let (sym, bits) ← readSymbol lit bits
    if sym = 256 then return (out, bits)
    if sym < 256 then
      compressedBlock lit dist window fuel (out ++ [UInt8.ofNat sym]) bits
    else
      let (out, rest) ← readMatch dist sym window bits out
      compressedBlock lit dist window fuel out rest

def readStoredBytes : Nat → List UInt8 → List Bool → Option (List UInt8 × List Bool)
  | 0, rev, bits => some (rev.reverse, bits)
  | n+1, rev, bits => do
    let (byte, bits) ← takeBits 8 bits
    readStoredBytes n (UInt8.ofNat byte :: rev) bits

def storedBlock (pos : Nat) (out : List UInt8) (bits : List Bool) :
    Option (List UInt8 × List Bool) := do
  let (len, bits) ← takeBits 16 (bits.drop (alignToByte pos - pos))
  let (nlen, bits) ← takeBits 16 bits
  guard (len ^^^ nlen = 0xFFFF)
  let (chunk, rest) ← readStoredBytes len [] bits
  return (out ++ chunk, rest)

def decodeBlock (kind total window : Nat) (out : List UInt8) (bits : List Bool) :
    Option (List UInt8 × List Bool) := do
  match kind with
  | 0 => storedBlock (total - bits.length) out bits
  | 1 =>
    let lit ← buildCanonicalTable fixedLitLenLengths
    let dist ← buildCanonicalTable fixedDistLengths
    compressedBlock lit dist window (bits.length + 1) out bits
  | 2 =>
    let (lit, dist, rest) ← dynamicTables bits
    compressedBlock lit dist window (rest.length + 1) out rest
  | _ => none

-- Each block consumes a three-bit header. Inside compressedBlock each
-- literal, match or end marker consumes a code of positive length.
def inflateBlocks (total window : Nat) :
    Nat → List UInt8 → List Bool → Option (List UInt8 × Nat)
  | 0, _, _ => none
  | fuel+1, out, bits => do
    let (last, bits) ← takeBits 1 bits
    let (kind, bits) ← takeBits 2 bits
    let (out, rest) ← decodeBlock kind total window out bits
    if last = 1 then return (out, alignToByte (total - rest.length) / 8)
    inflateBlocks total window fuel out rest

/-- The byte offset is relative to the beginning of the DEFLATE stream.
Trailing wrapper data remains available to the caller. -/
def inflateRawList (bs : List UInt8) (window : Nat := 32768) : Option (List UInt8 × Nat) :=
  let total := bs.length * 8
  inflateBlocks total window (total + 1) [] (bytesToBits bs)

def inflateRawSpec (bs : ByteArray) : Option ByteArray := do
  let (out, _) ← inflateRawList bs.toList
  return out.toByteArray

def wordLE (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)))

/-- RFC 1950. Decode one stream without a preset dictionary, enforcing
the declared history window. Bytes after ADLER32 are outside the stream. -/
def zlibSpec (bs : ByteArray) : Option ByteArray := do
  let cmf :: flg :: payload := bs.toList | none
  let cinfo := cmf.toNat / 16
  guard (cmf.toNat % 16 = 8 ∧ cinfo ≤ 7)
  guard ((cmf.toNat * 256 + flg.toNat) % 31 = 0)
  guard (flg.toNat &&& 32 = 0)
  let (out, used) ← inflateRawList payload (2^(cinfo + 8))
  let a :: b :: c :: d :: _ := payload.drop used | none
  guard (wordLE d c b a = adler32Spec out)
  return out.toByteArray

def skipExtra : List UInt8 → Option (List UInt8)
  | a :: b :: bs => do
    let size := a.toNat + 256 * b.toNat
    guard (size ≤ bs.length)
    return bs.drop size
  | _ => none

def skipZString (bs : List UInt8) : Option (List UInt8) :=
  (bs.dropWhile (·.toNat != 0)).tail?

def gzipHeader (bs : List UInt8) : Option (List UInt8) := do
  let id1 :: id2 :: cm :: flg :: _ :: _ :: _ :: _ :: _ :: _ :: rest := bs | none
  guard (id1 = 0x1f ∧ id2 = 0x8b ∧ cm = 8 ∧ flg.toNat &&& 0xE0 = 0)
  let rest ← if flg.toNat.testBit 2 then skipExtra rest else some rest
  let rest ← if flg.toNat.testBit 3 then skipZString rest else some rest
  let rest ← if flg.toNat.testBit 4 then skipZString rest else some rest
  if flg.toNat.testBit 1 then
    let a :: b :: payload := rest | none
    let header := bs.take (bs.length - rest.length)
    guard ((crc32Spec header).toNat % 65536 = a.toNat + 256 * b.toNat)
    return payload
  return rest

def gzipMember (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let payload ← gzipHeader bs
  let (out, used) ← inflateRawList payload
  let a :: b :: c :: d :: e :: f :: g :: h :: rest := payload.drop used | none
  guard (wordLE a b c d = crc32Spec out)
  guard (wordLE e f g h = UInt32.ofNat out.length)
  return (out, rest)

def gzipMembers : Nat → List UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | fuel+1, bs, out => do
    let (chunk, rest) ← gzipMember bs
    if rest.isEmpty then return out ++ chunk
    gzipMembers fuel rest (out ++ chunk)

/-- RFC 1952 §2.2. One or more members, each with a fresh history and checksum. -/
def gzipSpec (bs : ByteArray) : Option ByteArray := do
  let out ← gzipMembers bs.size bs.toList []
  return out.toByteArray

-- Compile-time conformance checks using stored and fixed streams from zlib.
-- The fixed payload contains a match longer than its distance.
private def storedZlib : List UInt8 := [120,1,1,3,0,252,255,97,98,99,2,77,1,39]
private def fixedZlib : List UInt8 := [120,1,75,76,74,132,66,0,20,250,3,208]
private def storedGzip : List UInt8 :=
  [31,139,8,0,0,0,0,0,4,3,1,3,0,252,255,97,98,99,194,65,36,53,3,0,0,0]
private def fixedGzip : List UInt8 :=
  [31,139,8,0,0,0,0,0,4,3,75,76,74,132,66,0,155,126,155,152,10,0,0,0]
private def optionalGzip : List UInt8 :=
  [31,139,8,31,0,0,0,0,0,3,5,0,65,66,1,0,7,97,0,98,0,105,132] ++ storedGzip.drop 10

#guard zlibSpec storedZlib.toByteArray == some "abc".toUTF8
#guard zlibSpec fixedZlib.toByteArray == some "ababababab".toUTF8
#guard gzipSpec storedGzip.toByteArray == some "abc".toUTF8
#guard gzipSpec fixedGzip.toByteArray == some "ababababab".toUTF8
#guard gzipSpec (optionalGzip ++ fixedGzip).toByteArray == some "abcababababab".toUTF8
#guard inflateRawList [13,194,1,13,0,0,0,130,176,172,64,255,14,186,63,80,74,77,206,96] ==
  some ("caabbaccbbbcbababbcaa".toUTF8.toList, 20)

-- A run of three ones crosses into the distance tree. Four would overrun it.
#guard inflateRawList [5,193,5,1,0,0,0,0,144,255,171,133] == some ([255], 12)
#guard (inflateRawList [5,193,5,1,0,0,0,0,144,255,171,149]).isNone
-- Just the end marker and an unused distance alphabet.
#guard inflateRawList [5,192,1,5,0,0,0,0,160,255,175,3] == some ([], 12)
#guard (inflateRawList [7]).isNone
#guard (inflateRawList [1,0,0,0,0]).isNone
#guard (lz77ExtendList [1] 2 3).isNone
#guard (zlibSpec (storedZlib.set 1 0).toByteArray).isNone
#guard (zlibSpec (storedZlib.set 1 32).toByteArray).isNone
#guard (zlibSpec (storedZlib.set 13 0).toByteArray).isNone
#guard (gzipSpec (storedGzip.set 3 32).toByteArray).isNone
#guard (gzipSpec (optionalGzip.set 21 0).toByteArray).isNone
#guard (gzipSpec (storedGzip.set 18 0).toByteArray).isNone
#guard (gzipSpec (storedGzip.set 22 0).toByteArray).isNone
#guard (gzipSpec storedGzip.dropLast.toByteArray).isNone

end LambekZip
