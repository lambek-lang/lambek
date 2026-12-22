import LambekStd.Simd

namespace LambekStd

structure RoBytes where
  data : ByteArray

namespace RoBytes

def ofByteArray (data : ByteArray) : RoBytes := ⟨data⟩
def toByteArray (b : RoBytes) : ByteArray := b.data
def ofList (xs : List UInt8) : RoBytes := ⟨xs.toByteArray⟩
def toList (b : RoBytes) : List UInt8 := b.data.toList
def empty : RoBytes := ⟨ByteArray.empty⟩
def len (b : RoBytes) : UInt64 := UInt64.ofNat b.data.size

def slice (b : RoBytes) (off len : UInt64) : RoBytes :=
  ⟨b.data.extract off.toNat (off.toNat + len.toNat)⟩

private def byteAt (b : RoBytes) (i : Nat) : UInt8 :=
  if h : i < b.data.size then b.data[i] else 0

def getByte (b : RoBytes) (off : UInt64) : UInt8 := byteAt b off.toNat

theorem len_eq (b : RoBytes) : b.len = UInt64.ofNat b.data.size := rfl

@[simp] theorem toList_ofList (xs : List UInt8) : (ofList xs).toList = xs := by
  simp only [ofList, toList, toList_eq, List.toList_data_toByteArray]

theorem toList_slice (b : RoBytes) (off n : UInt64) :
    (b.slice off n).toList = (b.toList.drop off.toNat).take n.toNat :=
  toList_extract ..

theorem getByte_eq_of_lt (b : RoBytes) (off : UInt64) (h : off.toNat < b.data.size) :
    b.getByte off = b.data.data[off.toNat] := by
  simp only [getByte, byteAt, dite_eq_left h, ByteArray.getElem_eq_getElem_data]

theorem getByte_oob (b : RoBytes) (off : UInt64) (h : b.data.size ≤ off.toNat) :
    b.getByte off = 0 := by
  simp [getByte, byteAt, Nat.not_lt.mpr h]

private theorem getByte_add (b : RoBytes) (off k : UInt64) {n : Nat}
    (hs : b.data.size < 2^64) (h : off.toNat + n ≤ b.data.size) (hk : k.toNat ≤ n) :
    b.getByte (off + k) = byteAt b (off.toNat + k.toNat) := by
  have ht := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hk off.toNat) h) hs
  rw [getByte, UInt64.toNat_add, Nat.mod_eq_of_lt ht]

def readU16LE (b : RoBytes) (off : UInt64) : UInt16 :=
  if off.toNat + 2 ≤ b.data.size then
    leU16 (byteAt b off.toNat) (byteAt b (off.toNat + 1))
  else 0

theorem readU16LE_eq_of_le (b : RoBytes) (off : UInt64)
    (hs : b.data.size < 2^64) (h : off.toNat + 2 ≤ b.data.size) :
    b.readU16LE off =
      leU16 (b.getByte off) (b.getByte (off + 1)) := by
  rw [readU16LE, ite_eq_left h,
      getByte_add b off 1 hs h (by decide)]
  rfl

theorem readU16LE_oob (b : RoBytes) (off : UInt64) (h : b.data.size < off.toNat + 2) :
    b.readU16LE off = 0 := by
  rw [readU16LE, ite_eq_right (Nat.not_le.mpr h)]

def readU32LE (b : RoBytes) (off : UInt64) : UInt32 :=
  if off.toNat + 4 ≤ b.data.size then
    leU32 (byteAt b off.toNat) (byteAt b (off.toNat + 1)) (byteAt b (off.toNat + 2))
          (byteAt b (off.toNat + 3))
  else 0

theorem readU32LE_eq_of_le (b : RoBytes) (off : UInt64)
    (hs : b.data.size < 2^64) (h : off.toNat + 4 ≤ b.data.size) :
    b.readU32LE off =
      leU32 (b.getByte off) (b.getByte (off + 1)) (b.getByte (off + 2))
          (b.getByte (off + 3)) := by
  rw [readU32LE, ite_eq_left h,
      getByte_add b off 1 hs h (by decide),
      getByte_add b off 2 hs h (by decide),
      getByte_add b off 3 hs h (by decide)]
  rfl

theorem readU32LE_oob (b : RoBytes) (off : UInt64) (h : b.data.size < off.toNat + 4) :
    b.readU32LE off = 0 := by
  rw [readU32LE, ite_eq_right (Nat.not_le.mpr h)]

def readU64LE (b : RoBytes) (off : UInt64) : UInt64 :=
  if off.toNat + 8 ≤ b.data.size then
    leU64 (byteAt b off.toNat) (byteAt b (off.toNat + 1)) (byteAt b (off.toNat + 2))
          (byteAt b (off.toNat + 3)) (byteAt b (off.toNat + 4)) (byteAt b (off.toNat + 5))
          (byteAt b (off.toNat + 6)) (byteAt b (off.toNat + 7))
  else 0

theorem readU64LE_eq_of_le (b : RoBytes) (off : UInt64)
    (hs : b.data.size < 2^64) (h : off.toNat + 8 ≤ b.data.size) :
    b.readU64LE off =
      leU64 (b.getByte off) (b.getByte (off + 1)) (b.getByte (off + 2))
          (b.getByte (off + 3)) (b.getByte (off + 4)) (b.getByte (off + 5))
          (b.getByte (off + 6)) (b.getByte (off + 7)) := by
  rw [readU64LE, ite_eq_left h,
      getByte_add b off 1 hs h (by decide),
      getByte_add b off 2 hs h (by decide),
      getByte_add b off 3 hs h (by decide),
      getByte_add b off 4 hs h (by decide),
      getByte_add b off 5 hs h (by decide),
      getByte_add b off 6 hs h (by decide),
      getByte_add b off 7 hs h (by decide)]
  rfl

theorem readU64LE_oob (b : RoBytes) (off : UInt64) (h : b.data.size < off.toNat + 8) :
    b.readU64LE off = 0 := by
  rw [readU64LE, ite_eq_right (Nat.not_le.mpr h)]

/-- A partial vector is out of bounds, including when its low word fits. -/
def readSimd128 (r : RoBytes) (off : UInt64) : Simd128 :=
  if off.toNat + 16 ≤ r.data.size then ⟨r.readU64LE off, r.readU64LE (off+8)⟩
  else Simd128.zero

def readSimd256 (tok : FeatAvx2) (r : RoBytes) (off : UInt64) : Simd256 :=
  if off.toNat + 32 ≤ r.data.size then
    Simd256.fromSimd128x2 tok (r.readSimd128 off) (r.readSimd128 (off+16))
  else Simd256.zero tok

/-- Single-bounds-check contiguous read of four 128-bit vectors (64 bytes). -/
def readSimd128x4 (r : RoBytes) (off : UInt64) :
    (Simd128 × Simd128) × (Simd128 × Simd128) :=
  if off.toNat + 64 ≤ r.data.size then
    ((r.readSimd128 off, r.readSimd128 (off+16)),
     (r.readSimd128 (off+32), r.readSimd128 (off+48)))
  else ((Simd128.zero, Simd128.zero), (Simd128.zero, Simd128.zero))

/-- Single-bounds-check contiguous read of two 256-bit vectors (64 bytes). -/
def readSimd256x2 (tok : FeatAvx2) (r : RoBytes) (off : UInt64) :
    Simd256 × Simd256 :=
  if off.toNat + 64 ≤ r.data.size then
    (r.readSimd256 tok off, r.readSimd256 tok (off+32))
  else (Simd256.zero tok, Simd256.zero tok)

theorem readSimd256_eq (tok : FeatAvx2) (r : RoBytes) (off : UInt64)
    (h : off.toNat + 32 ≤ r.data.size) :
    r.readSimd256 tok off = Simd256.fromSimd128x2 tok (r.readSimd128 off) (r.readSimd128 (off+16)) := by
  rw [readSimd256, ite_eq_left h]

def readSimd512 (tok : FeatAvx512) (r : RoBytes) (off : UInt64) : Simd512 :=
  if off.toNat + 64 ≤ r.data.size then
    Simd512.fromSimd128x4 tok (r.readSimd128 off) (r.readSimd128 (off+16))
      (r.readSimd128 (off+32)) (r.readSimd128 (off+48))
  else Simd512.zero tok

theorem readSimd512_eq (tok : FeatAvx512) (r : RoBytes) (off : UInt64)
    (h : off.toNat + 64 ≤ r.data.size) :
    r.readSimd512 tok off = Simd512.fromSimd128x4 tok (r.readSimd128 off) (r.readSimd128 (off+16))
      (r.readSimd128 (off+32)) (r.readSimd128 (off+48)) := by
  rw [readSimd512, ite_eq_left h]

def readSimd256x4 (tok : FeatAvx2) (r : RoBytes) (off : UInt64) :
    (Simd256 × Simd256) × (Simd256 × Simd256) :=
  if off.toNat + 128 ≤ r.data.size then
    ((r.readSimd256 tok off, r.readSimd256 tok (off+32)),
     (r.readSimd256 tok (off+64), r.readSimd256 tok (off+96)))
  else
    let z := Simd256.zero tok
    ((z,z),(z,z))

theorem readSimd256x4_eq (tok : FeatAvx2) (r : RoBytes) (off : UInt64)
    (h : off.toNat + 128 ≤ r.data.size) :
    r.readSimd256x4 tok off =
      ((r.readSimd256 tok off, r.readSimd256 tok (off+32)),
       (r.readSimd256 tok (off+64), r.readSimd256 tok (off+96))) := by
  rw [readSimd256x4, ite_eq_left h]

def readSimd512x4 (tok : FeatAvx512) (r : RoBytes) (off : UInt64) :
    (Simd512 × Simd512) × (Simd512 × Simd512) :=
  if off.toNat + 256 ≤ r.data.size then
    ((r.readSimd512 tok off, r.readSimd512 tok (off+64)),
     (r.readSimd512 tok (off+128), r.readSimd512 tok (off+192)))
  else
    let z := Simd512.zero tok
    ((z,z),(z,z))

theorem readSimd512x4_eq (tok : FeatAvx512) (r : RoBytes) (off : UInt64)
    (h : off.toNat + 256 ≤ r.data.size) :
    r.readSimd512x4 tok off =
      ((r.readSimd512 tok off, r.readSimd512 tok (off+64)),
       (r.readSimd512 tok (off+128), r.readSimd512 tok (off+192))) := by
  rw [readSimd512x4, ite_eq_left h]

theorem readSimd128x4_eq (r : RoBytes) (off : UInt64) (h : off.toNat + 64 ≤ r.data.size) :
    r.readSimd128x4 off =
      ((r.readSimd128 off, r.readSimd128 (off+16)),
       (r.readSimd128 (off+32), r.readSimd128 (off+48))) := by
  rw [readSimd128x4, ite_eq_left h]

theorem readSimd256x2_eq (tok : FeatAvx2) (r : RoBytes) (off : UInt64)
    (h : off.toNat + 64 ≤ r.data.size) :
    r.readSimd256x2 tok off = (r.readSimd256 tok off, r.readSimd256 tok (off+32)) := by
  rw [readSimd256x2, ite_eq_left h]

theorem readSimd128_eq (r : RoBytes) (off : UInt64) (h : off.toNat + 16 ≤ r.data.size) :
    r.readSimd128 off = ⟨r.readU64LE off, r.readU64LE (off+8)⟩ := by
  rw [readSimd128, ite_eq_left h]

theorem readSimd128_oob (r : RoBytes) (off : UInt64) (h : r.data.size < off.toNat + 16) :
    r.readSimd128 off = Simd128.zero := by rw [readSimd128, ite_eq_right (Nat.not_le.mpr h)]

end RoBytes
end LambekStd
