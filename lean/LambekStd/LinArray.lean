import LambekStd.LinBuf

/-! Fixed-length scalar tables with a monomorphic interface for extraction. -/
namespace LambekStd

structure LinU16Buf where
  data : Array UInt16

namespace LinU16Buf

def alloc (len : UInt64) : Option LinU16Buf :=
  if len = 0 ∨ len.toNat * 2 ≥ 2^64 ∨ allowAlloc (.array 2 none len) = false then none
  else some ⟨Array.replicate len.toNat 0⟩

/-- Distinct tags keep equal-size allocations separate until extraction. -/
@[noinline] def allocTag (tag n : UInt64) : Option LinU16Buf :=
  if n = 0 ∨ n.toNat * 2 ≥ 2^64 ∨ allowAlloc (.array 2 (some tag) n) = false then none
  else some ⟨Array.replicate n.toNat 0⟩

def free (_ : LinU16Buf) : Unit := ()
@[noinline] def freeThen {α : Type} (_ : LinU16Buf) (x : α) : α := x
@[simp] theorem freeThen_eq (a : LinU16Buf) (x : α) : a.freeThen x = x := rfl
def len (a : LinU16Buf) : UInt64 := UInt64.ofNat a.data.size
def get (a : LinU16Buf) (idx : UInt64) : UInt16 := a.data[idx.toNat]?.getD 0

def set (a : LinU16Buf) (idx : UInt64) (v : UInt16) : LinU16Buf :=
  ⟨a.data.setIfInBounds idx.toNat v⟩

def fill (a : LinU16Buf) (v : UInt16) : LinU16Buf := ⟨Array.replicate a.data.size v⟩

theorem alloc_zero : alloc 0 = none := rfl

theorem alloc_len {n : UInt64} {a : LinU16Buf} (h : alloc n = some a) : a.len = n := by
  unfold alloc at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp [len]

theorem alloc_get {n : UInt64} {a : LinU16Buf} (h : alloc n = some a) (i : UInt64) :
    a.get i = 0 := by
  unfold alloc at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp only [get, Array.getElem?_replicate]
    split <;> rfl

theorem allocTag_len {tag n : UInt64} {a : LinU16Buf} (h : allocTag tag n = some a) : a.len = n := by
  unfold allocTag at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp [len]

theorem allocTag_get {tag n : UInt64} {a : LinU16Buf} (h : allocTag tag n = some a) (i : UInt64) :
    a.get i = 0 := by
  unfold allocTag at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp only [get, Array.getElem?_replicate]
    split <;> rfl

@[simp] theorem set_len (a : LinU16Buf) (i : UInt64) (v : UInt16) :
    (a.set i v).len = a.len := by simp [set, len]

theorem get_set_same (a : LinU16Buf) (i : UInt64) (v : UInt16) (hi : i.toNat < a.data.size) :
    (a.set i v).get i = v := by
  simp [get, set, hi]

theorem get_set_ne (a : LinU16Buf) (i j : UInt64) (v : UInt16) (h : i ≠ j) :
    (a.set i v).get j = a.get j := by
  have hn : i.toNat ≠ j.toNat := fun he => h (UInt64.toNat_inj.mp he)
  simp only [get, set, Array.getElem?_setIfInBounds_ne hn]

@[simp] theorem fill_len (a : LinU16Buf) (v : UInt16) : (a.fill v).len = a.len := by
  simp [fill, len]

theorem fill_get (a : LinU16Buf) (i : UInt64) (v : UInt16) (hi : i.toNat < a.data.size) :
    (a.fill v).get i = v := by simp [get, fill, hi]

/-- Offsets count UInt16 elements. The entire window must be initialized. -/
private def blockAt (b : LinU16Buf) (start : Nat) : Simd128 :=
  Simd128.wrap (Simd.pack (2^16) 8 fun i => (b.data[start+i]?.getD 0).toNat)

def readSimd128 (b : LinU16Buf) (off : UInt64) : Simd128 :=
  if off.toNat + 8 ≤ b.data.size then blockAt b off.toNat else Simd128.zero

def readSimd256 (tok : FeatAvx2) (b : LinU16Buf) (off : UInt64) : Simd256 :=
  if off.toNat + 16 ≤ b.data.size then
    Simd256.fromSimd128x2 tok (blockAt b off.toNat) (blockAt b (off.toNat+8))
  else Simd256.zero tok

private def setBlock (b : LinU16Buf) (start : Nat) (v : Simd128) : LinU16Buf :=
  ⟨(List.range 8).foldl (fun a i =>
    a.setIfInBounds (start+i) (UInt16.ofNat (v.lane .u16 i))) b.data⟩

def writeSimd128 (b : LinU16Buf) (off : UInt64) (v : Simd128) : LinU16Buf :=
  if off.toNat + 8 ≤ b.data.size then setBlock b off.toNat v else b

def writeSimd256 (_ : FeatAvx2) (b : LinU16Buf) (off : UInt64) (v : Simd256) : LinU16Buf :=
  if off.toNat + 16 ≤ b.data.size then
    setBlock (setBlock b off.toNat ⟨v.w0,v.w1⟩) (off.toNat+8) ⟨v.w2,v.w3⟩
  else b

theorem readSimd128_lane (b : LinU16Buf) (off : UInt64) (h : off.toNat + 8 ≤ b.data.size)
    (i : Nat) (hi : i < 8) :
    (b.readSimd128 off).lane .u16 i = (b.data[off.toNat+i]?.getD 0).toNat := by
  rw [readSimd128, ite_eq_left h, blockAt]
  exact (Simd128.lane_tab .u16 (fun j => (b.data[off.toNat+j]?.getD 0).toNat) i hi).trans
    (Nat.mod_eq_of_lt (UInt16.toNat_lt _))

end LinU16Buf

structure LinU32Buf where
  data : Array UInt32

namespace LinU32Buf

def alloc (len : UInt64) : Option LinU32Buf :=
  if len = 0 ∨ len.toNat * 4 ≥ 2^64 ∨ allowAlloc (.array 4 none len) = false then none
  else some ⟨Array.replicate len.toNat 0⟩

/-- Distinct tags keep equal-size allocations separate until extraction. -/
@[noinline] def allocTag (tag n : UInt64) : Option LinU32Buf :=
  if n = 0 ∨ n.toNat * 4 ≥ 2^64 ∨ allowAlloc (.array 4 (some tag) n) = false then none
  else some ⟨Array.replicate n.toNat 0⟩

def free (_ : LinU32Buf) : Unit := ()
@[noinline] def freeThen {α : Type} (_ : LinU32Buf) (x : α) : α := x
@[simp] theorem freeThen_eq (a : LinU32Buf) (x : α) : a.freeThen x = x := rfl
def len (a : LinU32Buf) : UInt64 := UInt64.ofNat a.data.size
def get (a : LinU32Buf) (idx : UInt64) : UInt32 := a.data[idx.toNat]?.getD 0

def set (a : LinU32Buf) (idx : UInt64) (v : UInt32) : LinU32Buf :=
  ⟨a.data.setIfInBounds idx.toNat v⟩

def fill (a : LinU32Buf) (v : UInt32) : LinU32Buf := ⟨Array.replicate a.data.size v⟩

theorem alloc_zero : alloc 0 = none := rfl

theorem alloc_len {n : UInt64} {a : LinU32Buf} (h : alloc n = some a) : a.len = n := by
  unfold alloc at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp [len]

theorem alloc_get {n : UInt64} {a : LinU32Buf} (h : alloc n = some a) (i : UInt64) :
    a.get i = 0 := by
  unfold alloc at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp only [get, Array.getElem?_replicate]
    split <;> rfl

theorem allocTag_len {tag n : UInt64} {a : LinU32Buf} (h : allocTag tag n = some a) : a.len = n := by
  unfold allocTag at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp [len]

theorem allocTag_get {tag n : UInt64} {a : LinU32Buf} (h : allocTag tag n = some a) (i : UInt64) :
    a.get i = 0 := by
  unfold allocTag at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp only [get, Array.getElem?_replicate]
    split <;> rfl

@[simp] theorem set_len (a : LinU32Buf) (i : UInt64) (v : UInt32) :
    (a.set i v).len = a.len := by simp [set, len]

theorem get_set_same (a : LinU32Buf) (i : UInt64) (v : UInt32) (hi : i.toNat < a.data.size) :
    (a.set i v).get i = v := by
  simp [get, set, hi]

theorem get_set_ne (a : LinU32Buf) (i j : UInt64) (v : UInt32) (h : i ≠ j) :
    (a.set i v).get j = a.get j := by
  have hn : i.toNat ≠ j.toNat := fun he => h (UInt64.toNat_inj.mp he)
  simp only [get, set, Array.getElem?_setIfInBounds_ne hn]

@[simp] theorem fill_len (a : LinU32Buf) (v : UInt32) : (a.fill v).len = a.len := by
  simp [fill, len]

theorem fill_get (a : LinU32Buf) (i : UInt64) (v : UInt32) (hi : i.toNat < a.data.size) :
    (a.fill v).get i = v := by simp [get, fill, hi]

end LinU32Buf

structure LinU64Buf where
  data : Array UInt64

namespace LinU64Buf

def alloc (len : UInt64) : Option LinU64Buf :=
  if len = 0 ∨ len.toNat * 8 ≥ 2^64 ∨ allowAlloc (.array 8 none len) = false then none
  else some ⟨Array.replicate len.toNat 0⟩

/-- Distinct tags keep equal-size allocations separate until extraction. -/
@[noinline] def allocTag (tag n : UInt64) : Option LinU64Buf :=
  if n = 0 ∨ n.toNat * 8 ≥ 2^64 ∨ allowAlloc (.array 8 (some tag) n) = false then none
  else some ⟨Array.replicate n.toNat 0⟩

def free (_ : LinU64Buf) : Unit := ()
@[noinline] def freeThen {α : Type} (_ : LinU64Buf) (x : α) : α := x
@[simp] theorem freeThen_eq (a : LinU64Buf) (x : α) : a.freeThen x = x := rfl
def len (a : LinU64Buf) : UInt64 := UInt64.ofNat a.data.size
def get (a : LinU64Buf) (idx : UInt64) : UInt64 := a.data[idx.toNat]?.getD 0

def set (a : LinU64Buf) (idx : UInt64) (v : UInt64) : LinU64Buf :=
  ⟨a.data.setIfInBounds idx.toNat v⟩

def fill (a : LinU64Buf) (v : UInt64) : LinU64Buf := ⟨Array.replicate a.data.size v⟩

private theorem inBounds {a : LinU64Buf} {i : UInt64} (h : i < a.len) :
    i.toNat < a.data.size :=
  Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) UInt64.toNat_ofNat_le

def swap (a : LinU64Buf) (i j : UInt64) : LinU64Buf :=
  if h : i < a.len ∧ j < a.len ∧ i ≠ j then
    ⟨a.data.swap i.toNat j.toNat (inBounds h.1) (inBounds h.2.1)⟩
  else a

@[simp] theorem swap_len (a : LinU64Buf) (i j : UInt64) : (a.swap i j).len = a.len := by
  unfold swap
  split <;> simp [len]

theorem swap_get_i (a : LinU64Buf) (i j : UInt64) (hi : i < a.len) (hj : j < a.len) :
    (a.swap i j).get i = a.get j := by
  by_cases h : i = j
  · subst j; simp [swap]
  have ne : j.toNat ≠ i.toNat := fun e => h (UInt64.toNat_inj.mp e.symm)
  rw [swap, dite_eq_left ⟨hi,hj,h⟩, get, get, Array.getElem?_swap, ite_eq_right ne, ite_eq_left rfl,
    Array.getElem?_eq_getElem (inBounds hj)]

theorem swap_get_j (a : LinU64Buf) (i j : UInt64) (hi : i < a.len) (hj : j < a.len) :
    (a.swap i j).get j = a.get i := by
  by_cases h : i = j
  · subst j; simp [swap]
  rw [swap, dite_eq_left ⟨hi,hj,h⟩, get, get, Array.getElem?_swap, ite_eq_left rfl,
    Array.getElem?_eq_getElem (inBounds hi)]

theorem swap_get_other (a : LinU64Buf) (i j k : UInt64) (hi : k ≠ i) (hj : k ≠ j) :
    (a.swap i j).get k = a.get k := by
  have ni : i.toNat ≠ k.toNat := fun e => hi (UInt64.toNat_inj.mp e.symm)
  have nj : j.toNat ≠ k.toNat := fun e => hj (UInt64.toNat_inj.mp e.symm)
  unfold swap
  split
  · rw [get, get, Array.getElem?_swap, ite_eq_right nj, ite_eq_right ni]
  · rfl

theorem alloc_zero : alloc 0 = none := rfl

theorem alloc_len {n : UInt64} {a : LinU64Buf} (h : alloc n = some a) : a.len = n := by
  unfold alloc at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp [len]

theorem alloc_get {n : UInt64} {a : LinU64Buf} (h : alloc n = some a) (i : UInt64) :
    a.get i = 0 := by
  unfold alloc at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp only [get, Array.getElem?_replicate]
    split <;> rfl

theorem allocTag_len {tag n : UInt64} {a : LinU64Buf} (h : allocTag tag n = some a) : a.len = n := by
  unfold allocTag at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp [len]

theorem allocTag_get {tag n : UInt64} {a : LinU64Buf} (h : allocTag tag n = some a) (i : UInt64) :
    a.get i = 0 := by
  unfold allocTag at h
  split at h
  · contradiction
  · cases Option.some.inj h
    simp only [get, Array.getElem?_replicate]
    split <;> rfl

@[simp] theorem set_len (a : LinU64Buf) (i : UInt64) (v : UInt64) :
    (a.set i v).len = a.len := by simp [set, len]

theorem get_set_same (a : LinU64Buf) (i : UInt64) (v : UInt64) (hi : i.toNat < a.data.size) :
    (a.set i v).get i = v := by
  simp [get, set, hi]

theorem get_set_ne (a : LinU64Buf) (i j : UInt64) (v : UInt64) (h : i ≠ j) :
    (a.set i v).get j = a.get j := by
  have hn : i.toNat ≠ j.toNat := fun he => h (UInt64.toNat_inj.mp he)
  simp only [get, set, Array.getElem?_setIfInBounds_ne hn]

@[simp] theorem fill_len (a : LinU64Buf) (v : UInt64) : (a.fill v).len = a.len := by
  simp [fill, len]

theorem fill_get (a : LinU64Buf) (i : UInt64) (v : UInt64) (hi : i.toNat < a.data.size) :
    (a.fill v).get i = v := by simp [get, fill, hi]

end LinU64Buf

end LambekStd
