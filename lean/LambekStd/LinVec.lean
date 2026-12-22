import LambekStd.LinArray

namespace LambekStd

/-! The reference array retains its high-water mark. Only the first `used`
elements are observable. Clearing and truncating change just that bound,
and a push overwrites the next slot before making it visible again. -/
namespace LinVec

def capacity (limit : Nat) (cap : UInt64) (used : Nat) (extra : UInt64) : Option UInt64 :=
  let need := used + extra.toNat
  if need ≤ limit then some (UInt64.ofNat
    (if need ≤ cap.toNat then cap.toNat else max need (min (2 * cap.toNat) limit)))
  else none

theorem capacity_spec {limit used : Nat} {cap extra out : UInt64}
    (hc : cap.toNat ≤ limit) (hl : limit < 2^64)
    (h : capacity limit cap used extra = some out) :
    used + extra.toNat ≤ out.toNat ∧ out.toNat ≤ limit := by
  unfold capacity at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    split
    · simp [*]
    · have hmax : max (used + extra.toNat) (min (2 * cap.toNat) limit) ≤ limit :=
        Nat.max_le.mpr ⟨by assumption, Nat.min_le_right ..⟩
      rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hmax hl)]
      exact ⟨Nat.le_max_left .., hmax⟩
  · contradiction

def writeNext (data : Array α) (used : Nat) (v : α) : Array α :=
  if used < data.size then data.setIfInBounds used v else data.push v

theorem writeNext_spec (data : Array α) (used : Nat) (v : α) (h : used ≤ data.size) :
    used + 1 ≤ (writeNext data used v).size ∧ (writeNext data used v)[used]? = some v := by
  unfold writeNext
  split
  · rename_i lt
    simp [lt]
    exact lt
  · have eq : used = data.size := Nat.le_antisymm h (Nat.le_of_not_lt (by assumption))
    simp [eq]

end LinVec

structure LinU32Vec where
  data : Array UInt32
  cap : UInt64
  used : Nat := data.size

namespace LinU32Vec

def maxCap : Nat := (2^64 - 1) / 4
def Wf (b : LinU32Vec) : Prop :=
  b.used ≤ b.data.size ∧ b.used ≤ b.cap.toNat ∧ b.cap.toNat ≤ maxCap

def alloc (cap : UInt64) : Option LinU32Vec :=
  if cap = 0 ∨ cap.toNat > maxCap ∨ allowAlloc (.vec 4 none cap) = false then none
  else some ⟨#[], cap, 0⟩

@[noinline] def allocTag (tag n : UInt64) : Option LinU32Vec :=
  if n = 0 ∨ n.toNat > maxCap ∨ allowAlloc (.vec 4 (some tag) n) = false then none
  else some ⟨#[], n, 0⟩
def free (_ : LinU32Vec) : Unit := ()
@[noinline] def freeThen {α : Type} (_ : LinU32Vec) (x : α) : α := x
@[simp] theorem freeThen_eq (b : LinU32Vec) (x : α) : b.freeThen x = x := rfl

def len (b : LinU32Vec) : UInt64 := UInt64.ofNat b.used
def spare (b : LinU32Vec) : UInt64 := b.cap - b.len
def clear (b : LinU32Vec) : LinU32Vec := { b with used := 0 }
def truncate (b : LinU32Vec) (newLen : UInt64) : LinU32Vec :=
  { b with used := min newLen.toNat b.used }

def reserve (b : LinU32Vec) (extra : UInt64) : Option LinU32Vec := do
  let cap ← LinVec.capacity maxCap b.cap b.used extra
  if b.cap < cap ∧ allowAlloc (.vecGrow 4 b.cap cap) = false then none
  else return { b with cap }

def push (b : LinU32Vec) (v : UInt32) : LinU32Vec :=
  if b.used < b.cap.toNat then ⟨LinVec.writeNext b.data b.used v, b.cap, b.used + 1⟩ else b

def get (b : LinU32Vec) (idx : UInt64) : UInt32 :=
  if idx.toNat < b.used then b.data[idx.toNat]?.getD 0 else 0

def set (b : LinU32Vec) (idx : UInt64) (v : UInt32) : LinU32Vec :=
  if idx.toNat < b.used then { b with data := b.data.setIfInBounds idx.toNat v } else b

theorem alloc_zero : alloc 0 = none := rfl

theorem alloc_spec {n : UInt64} {b : LinU32Vec} (h : alloc n = some b) :
    b.Wf ∧ b.len = 0 ∧ b.spare = n := by
  unfold alloc at h
  split at h
  · contradiction
  · rename_i valid
    cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, Nat.zero_le _, Nat.le_of_not_lt fun h => valid (.inr (.inl h))⟩,
      rfl, UInt64.sub_zero _⟩

theorem allocTag_spec {tag n : UInt64} {b : LinU32Vec} (h : allocTag tag n = some b) :
    b.Wf ∧ b.len = 0 ∧ b.spare = n := by
  unfold allocTag at h
  split at h
  · contradiction
  · rename_i valid
    cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, Nat.zero_le _, Nat.le_of_not_lt fun h => valid (.inr (.inl h))⟩,
      rfl, UInt64.sub_zero _⟩

theorem alloc_len {n : UInt64} {b : LinU32Vec} (h : alloc n = some b) : b.len = 0 :=
  (alloc_spec h).2.1

theorem alloc_spare {n : UInt64} {b : LinU32Vec} (h : alloc n = some b) : b.spare = n :=
  (alloc_spec h).2.2

theorem alloc_wf {n : UInt64} {b : LinU32Vec} (h : alloc n = some b) : b.Wf :=
  (alloc_spec h).1

theorem len_toNat {b : LinU32Vec} (h : b.Wf) : b.len.toNat = b.used :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h.2.1 b.cap.toNat_lt)

@[simp] theorem clear_len (b : LinU32Vec) : b.clear.len = 0 := rfl
@[simp] theorem clear_cap (b : LinU32Vec) : b.clear.cap = b.cap := rfl
theorem clear_wf {b : LinU32Vec} (h : b.Wf) : b.clear.Wf :=
  ⟨Nat.zero_le _, Nat.zero_le _, h.2.2⟩

theorem truncate_wf {b : LinU32Vec} (h : b.Wf) (n : UInt64) : (b.truncate n).Wf :=
  ⟨Nat.le_trans (Nat.min_le_right ..) h.1, Nat.le_trans (Nat.min_le_right ..) h.2.1, h.2.2⟩

theorem truncate_len {b : LinU32Vec} (h : b.Wf) (n : UInt64) :
    (b.truncate n).len = min n b.len := by
  apply UInt64.toNat_inj.mp
  rw [len_toNat (truncate_wf h n), show min n b.len = (if n ≤ b.len then n else b.len) from rfl]
  simp only [truncate, UInt64.le_iff_toNat_le, len_toNat h, Nat.min_def]
  split <;> first | rfl | exact (len_toNat h).symm

theorem push_len (b : LinU32Vec) (v : UInt32) (h : b.used < b.cap.toNat) :
    (b.push v).len = b.len + 1 := by
  rw [push, ite_eq_left h, len, len, UInt64.ofNat_add]
  rfl

theorem push_wf {b : LinU32Vec} (h : b.Wf) (v : UInt32) : (b.push v).Wf := by
  unfold push
  split
  · exact ⟨(LinVec.writeNext_spec _ _ v h.1).1, by assumption, h.2.2⟩
  · exact h

theorem push_get_last {b : LinU32Vec} (h : b.Wf) (v : UInt32) (room : b.used < b.cap.toNat) :
    (b.push v).get b.len = v := by
  simp [push, room, get, len_toNat h, (LinVec.writeNext_spec _ _ v h.1).2]

theorem set_wf {b : LinU32Vec} (h : b.Wf) (i : UInt64) (v : UInt32) : (b.set i v).Wf := by
  unfold set
  split
  · simpa only [Wf, Array.size_setIfInBounds] using h
  · exact h

@[simp] theorem set_len (b : LinU32Vec) (i : UInt64) (v : UInt32) : (b.set i v).len = b.len := by
  unfold set
  split <;> rfl

theorem get_set_same {b : LinU32Vec} (h : b.Wf) (i : UInt64) (v : UInt32) (hi : i.toNat < b.used) :
    (b.set i v).get i = v := by
  simp [get, set, hi, Nat.lt_of_lt_of_le hi h.1]

theorem get_set_ne (b : LinU32Vec) (i j : UInt64) (v : UInt32) (h : i ≠ j) :
    (b.set i v).get j = b.get j := by
  have hn : i.toNat ≠ j.toNat := fun he => h (UInt64.toNat_inj.mp he)
  unfold set
  split <;> simp only [get, Array.getElem?_setIfInBounds_ne hn]

theorem reserve_spec {b b' : LinU32Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') :
    b'.Wf ∧ b'.data = b.data ∧ b'.used = b.used ∧ b.used + extra.toNat ≤ b'.cap.toNat := by
  unfold reserve at ok
  cases hc : LinVec.capacity maxCap b.cap b.used extra with
  | none => simp [hc] at ok
  | some cap =>
    simp only [hc, bind, Option.bind] at ok
    split at ok
    · contradiction
    · cases Option.some.inj ok
      have hc' := LinVec.capacity_spec h.2.2 (by decide) hc
      exact ⟨⟨h.1, Nat.le_of_add_right_le hc'.1, hc'.2⟩, rfl, rfl, hc'.1⟩

theorem reserve_wf {b b' : LinU32Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') : b'.Wf := (reserve_spec h ok).1

theorem reserve_spare {b b' : LinU32Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') : extra ≤ b'.spare := by
  obtain ⟨wf, _, used, room⟩ := reserve_spec h ok
  have le : b'.len ≤ b'.cap := by
    rw [UInt64.le_iff_toNat_le, len_toNat wf]
    exact wf.2.1
  rw [UInt64.le_iff_toNat_le, spare, UInt64.toNat_sub_of_le _ _ le, len_toNat wf, used]
  exact Nat.le_sub_of_add_le' room

theorem reserve_get {b b' : LinU32Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') (i : UInt64) : b'.get i = b.get i := by
  obtain ⟨_, data, used, _⟩ := reserve_spec h ok
  rw [get, get, data, used]

theorem truncate_get (b : LinU32Vec) (n i : UInt64) (hi : i < n) :
    (b.truncate n).get i = b.get i := by
  simp [get, truncate, Nat.lt_min, UInt64.lt_iff_toNat_lt.mp hi]

theorem push_full (b : LinU32Vec) (v : UInt32) (full : b.used = b.cap.toNat) :
    b.push v = b := by simp [push, full]

end LinU32Vec

/-- Only the initialized interval is visible to a scoped worker. -/
structure MutU64Slice where
  data : Array UInt64

namespace MutU64Slice

@[noinline] def len (s : MutU64Slice) : UInt64 := s.data.size.toUInt64

@[noinline] def get (s : MutU64Slice) (i : UInt64) : UInt64 :=
  if h : i.toNat < s.data.size then s.data[i.toNat] else 0

@[noinline] def set (s : MutU64Slice) (i v : UInt64) : MutU64Slice :=
  if h : i.toNat < s.data.size then ⟨s.data.set i.toNat v h⟩ else s

/-- The worker sees exactly its initialized array, with slice-relative indices. -/
@[noinline] def swap (s : MutU64Slice) (i j : UInt64) : MutU64Slice :=
  ⟨((LinU64Buf.mk s.data).swap i j).data⟩

private theorem get_eq (s : MutU64Slice) (i : UInt64) :
    s.get i = (LinU64Buf.mk s.data).get i := by
  simp only [get, LinU64Buf.get, getElem?_def]
  split <;> rfl

@[simp] theorem swap_len (s : MutU64Slice) (i j : UInt64) : (s.swap i j).len = s.len :=
  LinU64Buf.swap_len ⟨s.data⟩ i j

theorem swap_get_i (s : MutU64Slice) (i j : UInt64) (hi : i < s.len) (hj : j < s.len) :
    (s.swap i j).get i = s.get j := by
  rw [get_eq, get_eq]
  exact LinU64Buf.swap_get_i ⟨s.data⟩ i j hi hj

theorem swap_get_j (s : MutU64Slice) (i j : UInt64) (hi : i < s.len) (hj : j < s.len) :
    (s.swap i j).get j = s.get i := by
  rw [get_eq, get_eq]
  exact LinU64Buf.swap_get_j ⟨s.data⟩ i j hi hj

theorem swap_get_other (s : MutU64Slice) (i j k : UInt64) (hi : k ≠ i) (hj : k ≠ j) :
    (s.swap i j).get k = s.get k := by
  rw [get_eq, get_eq]
  exact LinU64Buf.swap_get_other ⟨s.data⟩ i j k hi hj

@[simp] theorem len_set (s : MutU64Slice) (i v : UInt64) : (s.set i v).len = s.len := by
  unfold set
  split <;> simp [len]

@[simp] theorem get_set (s : MutU64Slice) (i v : UInt64) (h : i.toNat < s.data.size) :
    (s.set i v).get i = v := by simp [set, get, h]

end MutU64Slice

structure LinU64Vec where
  data : Array UInt64
  cap : UInt64
  used : Nat := data.size

namespace LinU64Vec

/-- After clear/truncate the backing array may contain an inaccessible suffix. -/
@[noinline] def withMutSlice (f : MutU64Slice → UInt64 → MutU64Slice) (v : LinU64Vec)
    (arg : UInt64) : LinU64Vec :=
  if v.used == v.data.size then
    let s := f ⟨v.data⟩ arg
    if s.data.size == v.data.size then { v with data := s.data } else v
  else
    let s := f ⟨v.data.extract 0 v.used⟩ arg
    if s.data.size == v.used then
      { v with data := s.data ++ v.data.extract v.used v.data.size }
    else v

@[simp] theorem withMutSlice_cap (f : MutU64Slice → UInt64 → MutU64Slice) (v : LinU64Vec)
    (arg : UInt64) : (v.withMutSlice f arg).cap = v.cap := by
  simp only [withMutSlice]
  split <;> split <;> rfl

@[simp] theorem withMutSlice_used (f : MutU64Slice → UInt64 → MutU64Slice) (v : LinU64Vec)
    (arg : UInt64) : (v.withMutSlice f arg).used = v.used := by
  simp only [withMutSlice]
  split <;> split <;> rfl

def maxCap : Nat := (2^64 - 1) / 8
def Wf (b : LinU64Vec) : Prop :=
  b.used ≤ b.data.size ∧ b.used ≤ b.cap.toNat ∧ b.cap.toNat ≤ maxCap

theorem withMutSlice_wf (f : MutU64Slice → UInt64 → MutU64Slice) {v : LinU64Vec}
    (h : v.Wf) (arg : UInt64) : (v.withMutSlice f arg).Wf := by
  simp only [Wf, withMutSlice_used, withMutSlice_cap]
  refine ⟨?_, h.2⟩
  simp only [withMutSlice, beq_iff_eq]
  split <;> split
  · simpa only [*] using h.1
  · exact h.1
  · simp [*]
  · exact h.1

def alloc (cap : UInt64) : Option LinU64Vec :=
  if cap = 0 ∨ cap.toNat > maxCap ∨ allowAlloc (.vec 8 none cap) = false then none
  else some ⟨#[], cap, 0⟩

@[noinline] def allocTag (tag n : UInt64) : Option LinU64Vec :=
  if n = 0 ∨ n.toNat > maxCap ∨ allowAlloc (.vec 8 (some tag) n) = false then none
  else some ⟨#[], n, 0⟩
def free (_ : LinU64Vec) : Unit := ()
@[noinline] def freeThen {α : Type} (_ : LinU64Vec) (x : α) : α := x
@[simp] theorem freeThen_eq (b : LinU64Vec) (x : α) : b.freeThen x = x := rfl

def len (b : LinU64Vec) : UInt64 := UInt64.ofNat b.used
def spare (b : LinU64Vec) : UInt64 := b.cap - b.len
def clear (b : LinU64Vec) : LinU64Vec := { b with used := 0 }
def truncate (b : LinU64Vec) (newLen : UInt64) : LinU64Vec :=
  { b with used := min newLen.toNat b.used }

def reserve (b : LinU64Vec) (extra : UInt64) : Option LinU64Vec := do
  let cap ← LinVec.capacity maxCap b.cap b.used extra
  if b.cap < cap ∧ allowAlloc (.vecGrow 8 b.cap cap) = false then none
  else return { b with cap }

def push (b : LinU64Vec) (v : UInt64) : LinU64Vec :=
  if b.used < b.cap.toNat then ⟨LinVec.writeNext b.data b.used v, b.cap, b.used + 1⟩ else b

def get (b : LinU64Vec) (idx : UInt64) : UInt64 :=
  if idx.toNat < b.used then b.data[idx.toNat]?.getD 0 else 0

def set (b : LinU64Vec) (idx : UInt64) (v : UInt64) : LinU64Vec :=
  if idx.toNat < b.used then { b with data := b.data.setIfInBounds idx.toNat v } else b

theorem alloc_zero : alloc 0 = none := rfl

theorem alloc_spec {n : UInt64} {b : LinU64Vec} (h : alloc n = some b) :
    b.Wf ∧ b.len = 0 ∧ b.spare = n := by
  unfold alloc at h
  split at h
  · contradiction
  · rename_i valid
    cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, Nat.zero_le _, Nat.le_of_not_lt fun h => valid (.inr (.inl h))⟩,
      rfl, UInt64.sub_zero _⟩

theorem allocTag_spec {tag n : UInt64} {b : LinU64Vec} (h : allocTag tag n = some b) :
    b.Wf ∧ b.len = 0 ∧ b.spare = n := by
  unfold allocTag at h
  split at h
  · contradiction
  · rename_i valid
    cases Option.some.inj h
    exact ⟨⟨Nat.le_refl _, Nat.zero_le _, Nat.le_of_not_lt fun h => valid (.inr (.inl h))⟩,
      rfl, UInt64.sub_zero _⟩

theorem alloc_len {n : UInt64} {b : LinU64Vec} (h : alloc n = some b) : b.len = 0 :=
  (alloc_spec h).2.1

theorem alloc_spare {n : UInt64} {b : LinU64Vec} (h : alloc n = some b) : b.spare = n :=
  (alloc_spec h).2.2

theorem alloc_wf {n : UInt64} {b : LinU64Vec} (h : alloc n = some b) : b.Wf :=
  (alloc_spec h).1

theorem len_toNat {b : LinU64Vec} (h : b.Wf) : b.len.toNat = b.used :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h.2.1 b.cap.toNat_lt)

@[simp] theorem clear_len (b : LinU64Vec) : b.clear.len = 0 := rfl
@[simp] theorem clear_cap (b : LinU64Vec) : b.clear.cap = b.cap := rfl
theorem clear_wf {b : LinU64Vec} (h : b.Wf) : b.clear.Wf :=
  ⟨Nat.zero_le _, Nat.zero_le _, h.2.2⟩

theorem truncate_wf {b : LinU64Vec} (h : b.Wf) (n : UInt64) : (b.truncate n).Wf :=
  ⟨Nat.le_trans (Nat.min_le_right ..) h.1, Nat.le_trans (Nat.min_le_right ..) h.2.1, h.2.2⟩

theorem truncate_len {b : LinU64Vec} (h : b.Wf) (n : UInt64) :
    (b.truncate n).len = min n b.len := by
  apply UInt64.toNat_inj.mp
  rw [len_toNat (truncate_wf h n), show min n b.len = (if n ≤ b.len then n else b.len) from rfl]
  simp only [truncate, UInt64.le_iff_toNat_le, len_toNat h, Nat.min_def]
  split <;> first | rfl | exact (len_toNat h).symm

theorem push_len (b : LinU64Vec) (v : UInt64) (h : b.used < b.cap.toNat) :
    (b.push v).len = b.len + 1 := by
  rw [push, ite_eq_left h, len, len, UInt64.ofNat_add]
  rfl

theorem push_wf {b : LinU64Vec} (h : b.Wf) (v : UInt64) : (b.push v).Wf := by
  unfold push
  split
  · exact ⟨(LinVec.writeNext_spec _ _ v h.1).1, by assumption, h.2.2⟩
  · exact h

theorem push_get_last {b : LinU64Vec} (h : b.Wf) (v : UInt64) (room : b.used < b.cap.toNat) :
    (b.push v).get b.len = v := by
  simp [push, room, get, len_toNat h, (LinVec.writeNext_spec _ _ v h.1).2]

theorem set_wf {b : LinU64Vec} (h : b.Wf) (i : UInt64) (v : UInt64) : (b.set i v).Wf := by
  unfold set
  split
  · simpa only [Wf, Array.size_setIfInBounds] using h
  · exact h

@[simp] theorem set_len (b : LinU64Vec) (i : UInt64) (v : UInt64) : (b.set i v).len = b.len := by
  unfold set
  split <;> rfl

theorem get_set_same {b : LinU64Vec} (h : b.Wf) (i : UInt64) (v : UInt64) (hi : i.toNat < b.used) :
    (b.set i v).get i = v := by
  simp [get, set, hi, Nat.lt_of_lt_of_le hi h.1]

theorem get_set_ne (b : LinU64Vec) (i j : UInt64) (v : UInt64) (h : i ≠ j) :
    (b.set i v).get j = b.get j := by
  have hn : i.toNat ≠ j.toNat := fun he => h (UInt64.toNat_inj.mp he)
  unfold set
  split <;> simp only [get, Array.getElem?_setIfInBounds_ne hn]

theorem reserve_spec {b b' : LinU64Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') :
    b'.Wf ∧ b'.data = b.data ∧ b'.used = b.used ∧ b.used + extra.toNat ≤ b'.cap.toNat := by
  unfold reserve at ok
  cases hc : LinVec.capacity maxCap b.cap b.used extra with
  | none => simp [hc] at ok
  | some cap =>
    simp only [hc, bind, Option.bind] at ok
    split at ok
    · contradiction
    · cases Option.some.inj ok
      have hc' := LinVec.capacity_spec h.2.2 (by decide) hc
      exact ⟨⟨h.1, Nat.le_of_add_right_le hc'.1, hc'.2⟩, rfl, rfl, hc'.1⟩

theorem reserve_wf {b b' : LinU64Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') : b'.Wf := (reserve_spec h ok).1

theorem reserve_spare {b b' : LinU64Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') : extra ≤ b'.spare := by
  obtain ⟨wf, _, used, room⟩ := reserve_spec h ok
  have le : b'.len ≤ b'.cap := by
    rw [UInt64.le_iff_toNat_le, len_toNat wf]
    exact wf.2.1
  rw [UInt64.le_iff_toNat_le, spare, UInt64.toNat_sub_of_le _ _ le, len_toNat wf, used]
  exact Nat.le_sub_of_add_le' room

theorem reserve_get {b b' : LinU64Vec} {extra : UInt64} (h : b.Wf)
    (ok : b.reserve extra = some b') (i : UInt64) : b'.get i = b.get i := by
  obtain ⟨_, data, used, _⟩ := reserve_spec h ok
  rw [get, get, data, used]

theorem truncate_get (b : LinU64Vec) (n i : UInt64) (hi : i < n) :
    (b.truncate n).get i = b.get i := by
  simp [get, truncate, Nat.lt_min, UInt64.lt_iff_toNat_lt.mp hi]

theorem push_full (b : LinU64Vec) (v : UInt64) (full : b.used = b.cap.toNat) :
    b.push v = b := by simp [push, full]

end LinU64Vec

end LambekStd
