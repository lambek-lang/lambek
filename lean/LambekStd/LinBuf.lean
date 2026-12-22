import LambekStd.RoBytes

namespace LambekStd

/-- Each new byte can itself serve as the source of a later byte. -/
def lz77ExtendList (xs : List UInt8) (dist : Nat) : Nat → List UInt8
  | 0 => xs
  | n+1 => lz77ExtendList (xs ++ [xs[xs.length - dist]?.getD 0]) dist n

/-- Bridge to a checked decoder model that rejects invalid distances.
The two premises are its zero and successor equations on valid histories. -/
theorem lz77ExtendList_eq_some (model : List UInt8 → Nat → Nat → Option (List UInt8))
    (zero : ∀ {xs : List UInt8} {d : Nat}, 0 < d ∧ d ≤ xs.length → model xs d 0 = some xs)
    (step : ∀ {xs : List UInt8} {d n : Nat}, 0 < d ∧ d ≤ xs.length →
      model xs d (n+1) =
        model (xs ++ [xs[xs.length - d]?.getD 0]) d n)
    {xs : List UInt8} {d : Nat} (n : Nat) (h : 0 < d ∧ d ≤ xs.length) :
    model xs d n = some (lz77ExtendList xs d n) := by
  induction n generalizing xs with
  | zero => exact zero h
  | succ n ih =>
    rw [step h, lz77ExtendList]
    apply ih
    exact ⟨h.1, by rw [List.length_append]; exact Nat.le_trans h.2 (Nat.le_add_right ..)⟩

structure LinBuf where
  data : ByteArray
  cap : UInt64

/-- Distinguish requests even when their byte counts coincide. -/
inductive AllocRequest where
  | buffer (tag : Option UInt64) (cap : UInt64)
  | grow (oldCap newCap : UInt64)
  | array (elemBytes : Nat) (tag : Option UInt64) (len : UInt64)
  | vec (elemBytes : Nat) (tag : Option UInt64) (cap : UInt64)
  | vecGrow (elemBytes : Nat) (oldCap newCap : UInt64)
  | counter (init : UInt64)

/-- The host reference accepts valid requests. Allocation success is an
unknown input in proofs, including for representable sizes. -/
opaque allowAlloc (_ : AllocRequest) : Bool := true

namespace LinBuf

def Wf (b : LinBuf) : Prop := b.data.size ≤ b.cap.toNat ∧ b.cap.toNat < 2^64

def len (b : LinBuf) : UInt64 := UInt64.ofNat b.data.size
def spare (b : LinBuf) : UInt64 := b.cap - b.len
def getByte (b : LinBuf) (off : UInt64) : UInt8 := b.data[off.toNat]?.getD 0
def toList (b : LinBuf) : List UInt8 := b.data.toList
def toRoBytes (b : LinBuf) : RoBytes := ⟨b.data⟩
def readU16LE (b : LinBuf) (off : UInt64) : UInt16 := b.toRoBytes.readU16LE off
def readU32LE (b : LinBuf) (off : UInt64) : UInt32 := b.toRoBytes.readU32LE off
def readU64LE (b : LinBuf) (off : UInt64) : UInt64 := b.toRoBytes.readU64LE off
def free (_ : LinBuf) : Unit := ()
@[noinline] def freeThen {α : Type} (_ : LinBuf) (x : α) : α := x

@[simp] theorem freeThen_eq (b : LinBuf) (x : α) : b.freeThen x = x := rfl

private def allocWith (tag : Option UInt64) (cap : UInt64) : Option LinBuf :=
  if cap = 0 ∨ allowAlloc (.buffer tag cap) = false then none
  else some ⟨ByteArray.emptyWithCapacity cap.toNat, cap⟩

def alloc (cap : UInt64) : Option LinBuf := allocWith none cap

/-- Distinct tags keep equal-size allocations separate until extraction. -/
@[noinline] def allocTag (tag n : UInt64) : Option LinBuf := allocWith (some tag) n

def clear (b : LinBuf) : LinBuf := ⟨ByteArray.emptyWithCapacity b.cap.toNat, b.cap⟩

/-- Saturating the doubling step keeps the result representable without
truncating the request. -/
private theorem growth_bounds (cap need : Nat) (h : need < 2^64) :
    let next := max need (min (2 * cap) (2^64 - 1))
    need ≤ next ∧ next < 2^64 := by
  dsimp only
  rw [Nat.max_def]
  split
  · refine ⟨by assumption, ?_⟩
    rw [Nat.min_def]
    split
    · exact Nat.lt_of_le_of_lt (by assumption) (by decide : 2^64 - 1 < 2^64)
    · decide
  · exact ⟨Nat.le_refl _, h⟩

def reserve (b : LinBuf) (extra : UInt64) : Option LinBuf :=
  let need := b.data.size + extra.toNat
  if need ≤ b.cap.toNat then some b
  else if h : need < 2^64 then
    let cap := UInt64.ofNatLT _ (growth_bounds b.cap.toNat need h).2
    if allowAlloc (.grow b.cap cap) then some ⟨b.data, cap⟩ else none
  else none

def push (b : LinBuf) (v : UInt8) : LinBuf :=
  if b.data.size < b.cap.toNat then ⟨b.data.push v, b.cap⟩ else b

def setByte (b : LinBuf) (off : UInt64) (v : UInt8) : LinBuf :=
  if off.toNat < b.data.size then ⟨b.data.set! off.toNat v, b.cap⟩ else b

/-- Overwrite the initialized prefix without extending it into spare capacity. -/
def fill (b : LinBuf) (v : UInt8) : LinBuf :=
  ⟨⟨Array.replicate b.data.size v⟩, b.cap⟩

private def append16 (a : ByteArray) (v : UInt16) : ByteArray :=
  (a.push (lo16 v)).push (hi16 v)

private def append32 (a : ByteArray) (v : UInt32) : ByteArray :=
  append16 (append16 a (lo32 v)) (hi32 v)

def writeU16LE (b : LinBuf) (v : UInt16) : LinBuf :=
  if b.data.size + 2 ≤ b.cap.toNat then ⟨append16 b.data v, b.cap⟩ else b

def writeU32LE (b : LinBuf) (v : UInt32) : LinBuf :=
  if b.data.size + 4 ≤ b.cap.toNat then ⟨append32 b.data v, b.cap⟩ else b

def writeU64LE (b : LinBuf) (v : UInt64) : LinBuf :=
  if b.data.size + 8 ≤ b.cap.toNat then
    ⟨append32 (append32 b.data (lo64 v)) (hi64 v), b.cap⟩
  else b

def readSimd128 (b : LinBuf) (off : UInt64) := b.toRoBytes.readSimd128 off

def readSimd256 (tok : FeatAvx2) (b : LinBuf) (off : UInt64) :=
  b.toRoBytes.readSimd256 tok off

def readSimd128x4 (b : LinBuf) (off : UInt64) :=
  b.toRoBytes.readSimd128x4 off

def readSimd256x2 (tok : FeatAvx2) (b : LinBuf) (off : UInt64) :=
  b.toRoBytes.readSimd256x2 tok off

def readSimd256x4 (tok : FeatAvx2) (b : LinBuf) (off : UInt64) :=
  b.toRoBytes.readSimd256x4 tok off

def readSimd512 (tok : FeatAvx512) (b : LinBuf) (off : UInt64) :=
  b.toRoBytes.readSimd512 tok off

def readSimd512x4 (tok : FeatAvx512) (b : LinBuf) (off : UInt64) :=
  b.toRoBytes.readSimd512x4 tok off

/-- Like writeU64LE, vector writes append atomically with respect to capacity. -/
def writeSimd128 (b : LinBuf) (v : Simd128) : LinBuf :=
  if b.data.size + 16 ≤ b.cap.toNat then (b.writeU64LE v.lo).writeU64LE v.hi else b

def writeSimd256 (_ : FeatAvx2) (b : LinBuf) (v : Simd256) : LinBuf :=
  if b.data.size + 32 ≤ b.cap.toNat then
    (b.writeSimd128 ⟨v.w0,v.w1⟩).writeSimd128 ⟨v.w2,v.w3⟩
  else b

def writeSimd512 (t : FeatAvx512) (b : LinBuf) (v : Simd512) : LinBuf :=
  if b.data.size + 64 ≤ b.cap.toNat then
    let b := (b.writeSimd128 (Simd512.lane0 t v)).writeSimd128 (Simd512.lane1 t v)
    (b.writeSimd128 (Simd512.lane2 t v)).writeSimd128 (Simd512.lane3 t v)
  else b

theorem readSimd128_eq (b : LinBuf) (off : UInt64) (h : off.toNat + 16 ≤ b.data.size) :
    b.readSimd128 off = ⟨b.readU64LE off, b.readU64LE (off+8)⟩ :=
  RoBytes.readSimd128_eq b.toRoBytes off h

def copyFromRo (dst : LinBuf) (src : RoBytes) (srcOff count : UInt64) : LinBuf :=
  let stop := srcOff.toNat + count.toNat
  if stop ≤ src.data.size ∧ dst.data.size + count.toNat ≤ dst.cap.toNat then
    ⟨dst.data ++ src.data.extract srcOff.toNat stop, dst.cap⟩
  else dst

private def extend (a : ByteArray) (d : Nat) : Nat → ByteArray
  | 0 => a
  | n+1 => extend (a.push (a[a.size - d]?.getD 0)) d n

def extendWithin (b : LinBuf) (dist count : UInt64) : LinBuf :=
  if 1 ≤ dist.toNat ∧ dist.toNat ≤ b.data.size ∧ b.data.size + count.toNat ≤ b.cap.toNat then
    ⟨extend b.data dist.toNat count.toNat, b.cap⟩
  else b

-- Keep executable reads on the packed array. Expose its backing array only in proofs.
private theorem getElem?_data (a : ByteArray) (i : Nat) : a[i]? = a.data[i]? := rfl

private theorem fill_size (b : LinBuf) (v : UInt8) : (b.fill v).data.size = b.data.size :=
  Array.size_replicate ..

@[simp] theorem fill_len (b : LinBuf) (v : UInt8) : (b.fill v).len = b.len := by
  rw [len, fill_size]; rfl

@[simp] theorem fill_cap (b : LinBuf) (v : UInt8) : (b.fill v).cap = b.cap := rfl

theorem fill_getByte (b : LinBuf) (i : UInt64) (v : UInt8) (hi : i.toNat < b.data.size) :
    (b.fill v).getByte i = v := by
  simp [getByte, getElem?_data, fill, hi]

theorem fill_wf {b : LinBuf} (hb : b.Wf) (v : UInt8) : (b.fill v).Wf := by
  rw [Wf, fill_size, fill_cap]
  exact hb

theorem len_toNat {b : LinBuf} (hb : b.Wf) : b.len.toNat = b.data.size :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hb.1 hb.2)

theorem spare_toNat {b : LinBuf} (hb : b.Wf) : b.spare.toNat = b.cap.toNat - b.data.size := by
  have le : b.len ≤ b.cap := by
    rw [UInt64.le_iff_toNat_le, len_toNat hb]
    exact hb.1
  rw [spare, UInt64.toNat_sub_of_le _ _ le, len_toNat hb]

theorem getByte_eq_of_lt (b : LinBuf) (off : UInt64) (h : off.toNat < b.data.size) :
    b.getByte off = b.data.data[off.toNat] := by
  rw [getByte, getElem?_data, Array.getElem?_eq_getElem h]
  rfl

theorem toRoBytes_getByte (b : LinBuf) (off : UInt64) :
    b.toRoBytes.getByte off = b.getByte off := by
  by_cases h : off.toNat < b.data.size
  · rw [RoBytes.getByte_eq_of_lt _ _ h, getByte_eq_of_lt _ _ h]; rfl
  · rw [RoBytes.getByte_oob _ _ (Nat.not_lt.mp h), getByte, getElem?_data,
      Array.getElem?_eq_none (Nat.not_lt.mp h)]
    rfl

theorem readU16LE_eq_of_le (b : LinBuf) (off : UInt64)
    (hs : b.data.size < 2^64) (h : off.toNat + 2 ≤ b.data.size) :
    b.readU16LE off = leU16 (b.getByte off) (b.getByte (off + 1)) := by
  simpa only [readU16LE, toRoBytes_getByte] using RoBytes.readU16LE_eq_of_le b.toRoBytes off hs h

theorem readU32LE_eq_of_le (b : LinBuf) (off : UInt64)
    (hs : b.data.size < 2^64) (h : off.toNat + 4 ≤ b.data.size) :
    b.readU32LE off =
      leU32 (b.getByte off) (b.getByte (off + 1)) (b.getByte (off + 2)) (b.getByte (off + 3)) := by
  simpa only [readU32LE, toRoBytes_getByte] using RoBytes.readU32LE_eq_of_le b.toRoBytes off hs h

theorem readU64LE_eq_of_le (b : LinBuf) (off : UInt64)
    (hs : b.data.size < 2^64) (h : off.toNat + 8 ≤ b.data.size) :
    b.readU64LE off =
      leU64 (b.getByte off) (b.getByte (off + 1)) (b.getByte (off + 2)) (b.getByte (off + 3))
            (b.getByte (off + 4)) (b.getByte (off + 5)) (b.getByte (off + 6)) (b.getByte (off + 7)) := by
  simpa only [readU64LE, toRoBytes_getByte] using RoBytes.readU64LE_eq_of_le b.toRoBytes off hs h

theorem writeU16LE_wf {b : LinBuf} (hb : b.Wf) (v : UInt16) : (b.writeU16LE v).Wf := by
  unfold writeU16LE
  split
  · rename_i h
    exact ⟨by simpa only [append16, ByteArray.size_push] using h, b.cap.toNat_lt⟩
  · exact hb

theorem writeU16LE_toList {b : LinBuf} (v : UInt16) (h : b.data.size + 2 ≤ b.cap.toNat) :
    (b.writeU16LE v).toList = b.toList ++ putLeU16 v := by
  rw [writeU16LE, ite_eq_left h]
  simp only [toList, append16, toList_push, putLeU16, List.append_assoc, List.cons_append,
    List.nil_append]

theorem alloc_zero : alloc 0 = none := rfl

private theorem allocWith_spec {tag : Option UInt64} {cap : UInt64} {b : LinBuf}
    (h : allocWith tag cap = some b) :
    0 < b.cap.toNat ∧ b.Wf ∧ b.data = ByteArray.empty := by
  unfold allocWith at h
  split at h
  · contradiction
  · rename_i valid
    cases Option.some.inj h
    have h0 : cap.toNat ≠ 0 := fun hz => valid (.inl (UInt64.toNat_inj.mp hz))
    exact ⟨Nat.pos_of_ne_zero h0, ⟨Nat.zero_le _, cap.toNat_lt⟩, rfl⟩

theorem alloc_pos {cap : UInt64} {b : LinBuf} (h : alloc cap = some b) : 0 < b.cap.toNat :=
  (allocWith_spec (tag := none) (cap := cap) h).1

theorem alloc_wf {cap : UInt64} {b : LinBuf} (h : alloc cap = some b) : b.Wf :=
  (allocWith_spec (tag := none) (cap := cap) h).2.1

theorem alloc_toList {cap : UInt64} {b : LinBuf} (h : alloc cap = some b) :
    b.toList = [] := by
  rw [toList, (allocWith_spec (tag := none) (cap := cap) h).2.2]
  exact ByteArray.toList_empty

theorem allocTag_spec {tag cap : UInt64} {b : LinBuf} (h : allocTag tag cap = some b) :
    0 < b.cap.toNat ∧ b.Wf ∧ b.data = ByteArray.empty :=
  allocWith_spec (tag := some tag) (cap := cap) h

theorem clear_wf (b : LinBuf) : b.clear.Wf := ⟨Nat.zero_le _, b.cap.toNat_lt⟩

@[simp] theorem clear_toList (b : LinBuf) : b.clear.toList = [] := ByteArray.toList_empty

theorem reserve_spec {b b' : LinBuf} {extra : UInt64} (h : b.reserve extra = some b') :
    b'.data = b.data ∧ b.data.size + extra.toNat ≤ b'.cap.toNat := by
  unfold reserve at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, by assumption⟩
  · split at h
    · rename_i hneed
      split at h <;> try contradiction
      cases Option.some.inj h
      exact ⟨rfl, (growth_bounds b.cap.toNat _ hneed).1⟩
    · contradiction

theorem reserve_data {b b' : LinBuf} {extra : UInt64} (h : b.reserve extra = some b') :
    b'.data = b.data := (reserve_spec h).1

theorem reserve_toList {b b' : LinBuf} {extra : UInt64} (h : b.reserve extra = some b') :
    b'.toList = b.toList := congrArg ByteArray.toList (reserve_data h)

theorem reserve_spare {b b' : LinBuf} {extra : UInt64} (h : b.reserve extra = some b') :
    extra.toNat ≤ b'.cap.toNat - b'.data.size := by
  rw [reserve_data h]
  have cancel (n m : Nat) : n + m - n = m := by
    induction n with
    | zero => rw [Nat.zero_add, Nat.sub_zero]
    | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]
  have room := Nat.sub_le_sub_right (reserve_spec h).2 b.data.size
  rw [cancel] at room
  exact room

theorem reserve_wf {b b' : LinBuf} {extra : UInt64} (h : b.reserve extra = some b') :
    b'.Wf := by
  constructor
  · rw [reserve_data h]
    exact Nat.le_of_add_right_le (reserve_spec h).2
  · exact b'.cap.toNat_lt

theorem reserve_of_fits {b : LinBuf} {extra : UInt64}
    (h : b.data.size + extra.toNat ≤ b.cap.toNat) : b.reserve extra = some b := by
  exact ite_eq_left h

theorem reserve_of_overflow {b : LinBuf} {extra : UInt64}
    (h : 2^64 ≤ b.data.size + extra.toNat) : b.reserve extra = none := by
  have large := Nat.lt_of_lt_of_le b.cap.toNat_lt h
  unfold reserve
  dsimp only
  rw [ite_eq_right (Nat.not_le.mpr large), dite_eq_right (Nat.not_lt.mpr h)]

theorem push_wf {b : LinBuf} (hb : b.Wf) (v : UInt8) : (b.push v).Wf := by
  unfold push
  split
  · rename_i h
    exact ⟨by simpa only [ByteArray.size_push] using Nat.lt_iff_add_one_le.mp h, b.cap.toNat_lt⟩
  · exact hb

theorem push_toList (b : LinBuf) (v : UInt8) (h : b.data.size < b.cap.toNat) :
    (b.push v).toList = b.toList ++ [v] := by
  simp only [push, ite_eq_left h, toList, toList_push]

theorem setByte_wf {b : LinBuf} (hb : b.Wf) (off : UInt64) (v : UInt8) :
    (b.setByte off v).Wf := by
  unfold setByte
  split
  · simpa only [Wf, ByteArray.size_set!] using hb
  · exact hb

theorem writeU32LE_wf {b : LinBuf} (hb : b.Wf) (v : UInt32) :
    (b.writeU32LE v).Wf := by
  unfold writeU32LE
  split
  · rename_i h
    exact ⟨by simpa only [append32, append16, ByteArray.size_push] using h, b.cap.toNat_lt⟩
  · exact hb

theorem writeU32LE_toList (b : LinBuf) (v : UInt32) (h : b.data.size + 4 ≤ b.cap.toNat) :
    (b.writeU32LE v).toList = b.toList ++ putLeU32 v := by
  simp [writeU32LE, h, toList, append32, append16, putLeU32, putLeU16]

theorem writeU64LE_wf {b : LinBuf} (hb : b.Wf) (v : UInt64) :
    (b.writeU64LE v).Wf := by
  unfold writeU64LE
  split
  · rename_i h
    exact ⟨by simpa only [append32, append16, ByteArray.size_push] using h, b.cap.toNat_lt⟩
  · exact hb

theorem writeU64LE_toList (b : LinBuf) (v : UInt64) (h : b.data.size + 8 ≤ b.cap.toNat) :
    (b.writeU64LE v).toList = b.toList ++ putLeU64 v := by
  simp [writeU64LE, h, toList, append32, append16, putLeU64, putLeU32, putLeU16]

theorem copyFromRo_wf {b : LinBuf} (hb : b.Wf) (src : RoBytes) (off count : UInt64) :
    (b.copyFromRo src off count).Wf := by
  unfold copyFromRo
  dsimp only
  split
  · rename_i h
    exact ⟨by simpa only [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left h.1,
      Nat.add_sub_cancel_left] using h.2, b.cap.toNat_lt⟩
  · exact hb

theorem copyFromRo_toList (b : LinBuf) (src : RoBytes) (off count : UInt64)
    (hs : off.toNat + count.toNat ≤ src.data.size)
    (hc : b.data.size + count.toNat ≤ b.cap.toNat) :
    (b.copyFromRo src off count).toList =
      b.toList ++ (src.toList.drop off.toNat).take count.toNat := by
  simp only [copyFromRo, hs, hc, and_self, ite_true, toList, toList_append, toList_extract,
    RoBytes.toList]

private theorem extend_size (a : ByteArray) (d n : Nat) :
    (extend a d n).size = a.size + n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [extend, ih, ByteArray.size_push, Nat.add_right_comm]; rfl

private theorem extend_list (a : ByteArray) (d n : Nat) :
    (extend a d n).toList = lz77ExtendList a.toList d n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [extend, ih, toList_push, getElem?_data, lz77ExtendList, toList_size]
    simp only [toList_eq, Array.getElem?_toList]

private theorem extend_prefix (a : ByteArray) (d n i : Nat) (hi : i < a.size) :
    (extend a d n).data[i]? = a.data[i]? := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [extend, ih _ (by rw [ByteArray.size_push]; exact Nat.lt_succ_of_lt hi),
      ByteArray.data_push, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

/-- At step zero both indices lie in the prefix retained by the remaining
iterations. For the successor step the first push shifts the starting size. -/
private theorem extend_step (a : ByteArray) (d n j : Nat)
    (hd : 1 ≤ d) (ha : d ≤ a.size) (hj : j < n) :
    (extend a d n).data[a.size + j]? = (extend a d n).data[a.size + j - d]? := by
  induction n generalizing a j with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [extend]
    cases j with
    | zero =>
      have hi := Nat.sub_lt_self hd ha
      rw [getElem?_data, Nat.add_zero, extend_prefix _ d n _ (by rw [ByteArray.size_push]; exact Nat.lt_succ_self _),
        extend_prefix _ d n _ (by rw [ByteArray.size_push]; exact Nat.lt_succ_of_lt hi),
        ByteArray.data_push, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
      exact Array.getElem?_push_size
    | succ j =>
      have hs := ih (a.push (a.data[a.size - d]?.getD 0)) j
        (by rw [ByteArray.size_push]; exact Nat.le_succ_of_le ha) (Nat.lt_of_succ_lt_succ hj)
      rw [ByteArray.size_push, Nat.add_right_comm] at hs
      exact hs

theorem extendWithin_wf {b : LinBuf} (hb : b.Wf) (dist count : UInt64) :
    (b.extendWithin dist count).Wf := by
  unfold extendWithin
  split
  · rename_i h
    exact ⟨by simpa only [extend_size] using h.2.2, b.cap.toNat_lt⟩
  · exact hb

theorem extendWithin_invalid (b : LinBuf) (dist count : UInt64)
    (h : ¬ (1 ≤ dist.toNat ∧ dist.toNat ≤ b.data.size ∧
      b.data.size + count.toNat ≤ b.cap.toNat)) :
    b.extendWithin dist count = b := by rw [extendWithin, ite_eq_right h]

theorem extendWithin_prefix (b : LinBuf) (dist count i : UInt64) (hi : i.toNat < b.data.size) :
    (b.extendWithin dist count).getByte i = b.getByte i := by
  unfold extendWithin
  split
  · simp only [getByte, getElem?_data, extend_prefix _ _ _ _ hi]
  · rfl

section
variable (b : LinBuf) (dist count : UInt64)
  (hd : 1 ≤ dist.toNat) (ha : dist.toNat ≤ b.data.size)
  (hc : b.data.size + count.toNat ≤ b.cap.toNat)
include hd ha hc

theorem extendWithin_len :
    (b.extendWithin dist count).data.size = b.data.size + count.toNat := by
  rw [extendWithin, ite_eq_left ⟨hd, ha, hc⟩]
  exact extend_size ..

theorem extendWithin_toList :
    (b.extendWithin dist count).toList = lz77ExtendList b.toList dist.toNat count.toNat := by
  rw [extendWithin, ite_eq_left ⟨hd, ha, hc⟩]
  exact extend_list ..

theorem extendWithin_step (j : Nat) (hj : j < count.toNat) :
    (b.extendWithin dist count).data.data[b.data.size + j]'(by
      rw [ByteArray.size_data, extendWithin_len b dist count hd ha hc]
      exact Nat.add_lt_add_left hj _) =
    (b.extendWithin dist count).data.data[b.data.size + j - dist.toNat]'(by
      rw [ByteArray.size_data, extendWithin_len b dist count hd ha hc]
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.add_lt_add_left hj _)) := by
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem,
    extendWithin, ite_eq_left ⟨hd, ha, hc⟩]
  exact extend_step _ _ _ _ hd ha hj

end
end LinBuf
end LambekStd
