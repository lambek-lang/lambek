import LambekStd.LinBuf

namespace LambekStd.LinBuf

/-- Append up to two little-endian literals and then a non-overlapping history
match. Reserve room for the entire 32-byte transfer even for a zero run. -/
@[noinline] def writeStep (b : LinBuf) (low : UInt16) (count run dist : UInt64) : LinBuf :=
  if count ≤ 2 && run ≤ 32 && 32 ≤ dist && dist ≤ b.len + count && count + 32 ≤ b.spare then
    let b1 :=
      if count = 0 then b
      else if count = 1 then b.push low.toUInt8
      else (b.push low.toUInt8).push (low >>> 8).toUInt8
    ⟨ByteArray.mk (b1.data.toList ++
      (b1.data.toList.drop (b1.data.size - dist.toNat)).take run.toNat).toArray, b.cap⟩
  else b

/-- Copy the first `run` bytes of a 32-byte window entirely inside initialized
history. Leave the buffer unchanged if either window or the run does not fit. -/
@[noinline] def copyHist32 (b : LinBuf) (dist run : UInt64) : LinBuf :=
  if run ≤ 32 && 32 ≤ dist && dist ≤ b.len && 32 ≤ b.spare then
    ⟨ByteArray.mk (b.data.toList ++
      (b.data.toList.drop (b.data.size - dist.toNat)).take run.toNat).toArray, b.cap⟩
  else b

/-- Copy the first `run` bytes of a 16-byte window entirely inside initialized
history. Leave the buffer unchanged if either window or the run does not fit. -/
@[noinline] def copyHist16 (b : LinBuf) (dist run : UInt64) : LinBuf :=
  if run ≤ 16 && 16 ≤ dist && dist ≤ b.len && 16 ≤ b.spare then
    ⟨ByteArray.mk (b.data.toList ++
      (b.data.toList.drop (b.data.size - dist.toNat)).take run.toNat).toArray, b.cap⟩
  else b

def litBytes (low : UInt16) (count : Nat) : List UInt8 :=
  if count = 0 then [] else if count = 1 then [low.toUInt8]
  else [low.toUInt8, (low >>> 8).toUInt8]

theorem litBytes_length (low : UInt16) {count : Nat} (hc : count ≤ 2) :
    (litBytes low count).length = count := by
  rcases Nat.le_or_eq_of_le_succ hc with h | rfl
  · rcases Nat.le_or_eq_of_le_succ h with h | rfl
    · rw [Nat.eq_zero_of_le_zero h]; rfl
    · rfl
  · rfl

/-- With no overlap, each recursive LZ77 read is still in the original list. -/
theorem lz77ExtendList_eq_append_take (xs : List UInt8) {d r : Nat}
    (hr : r ≤ d) (hd : d ≤ xs.length) :
    lz77ExtendList xs d r = xs ++ (xs.drop (xs.length - d)).take r := by
  induction r generalizing xs with
  | zero => rw [lz77ExtendList, List.take_zero, List.append_nil]
  | succ r ih =>
    have hp : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
    have hi := Nat.sub_lt (Nat.lt_of_lt_of_le hp hd) hp
    have ht : r ≤ (xs.drop (xs.length - d + 1)).length := by
      rw [List.length_drop, ← Nat.sub_sub, Nat.sub_sub_self hd]
      exact Nat.le_sub_of_add_le hr
    rw [lz77ExtendList, ih _ (Nat.le_of_succ_le hr) (by
      rw [List.length_append]; exact Nat.le_trans hd (Nat.le_add_right ..)),
      List.length_append, List.length_singleton, Nat.sub_add_comm hd,
      List.drop_append_of_le_length hi, List.take_append_of_le_length ht,
      List.drop_eq_getElem_cons hi, List.take_succ_cons, List.getElem?_eq_getElem hi,
      List.append_assoc]
    rfl

theorem take_eq_lz77_drop (xs : List UInt8) {d r : Nat} (hr : r ≤ d) (hd : d ≤ xs.length) :
    (xs.drop (xs.length - d)).take r = (lz77ExtendList xs d r).drop xs.length := by
  rw [lz77ExtendList_eq_append_take xs hr hd, List.drop_left]

private theorem history_length (xs : List UInt8) {d r : Nat} (hr : r ≤ d) (hd : d ≤ xs.length) :
    (xs ++ (xs.drop (xs.length - d)).take r).length = xs.length + r := by
  rw [List.length_append, List.length_take, List.length_drop, Nat.sub_sub_self hd,
    Nat.min_eq_left hr]

private theorem list_length (b : LinBuf) : b.toList.length = b.data.size := toList_size _

private theorem list_mk (xs : List UInt8) (cap : UInt64) :
    (LinBuf.mk (ByteArray.mk xs.toArray) cap).toList = xs := by
  rw [toList, toList_eq]

section
variable {b : LinBuf} (hb : b.Wf) {dist run : UInt64}
  (hr : run ≤ 32) (hd : 32 ≤ dist) (ha : dist ≤ b.len) (hs : 32 ≤ b.spare)
include hr hd ha hs

theorem copyHist32_toList :
    (b.copyHist32 dist run).toList =
      b.toList ++ (b.toList.drop (b.toList.length - dist.toNat)).take run.toNat := by
  simp only [copyHist32, hr, hd, ha, hs, decide_true, Bool.and_self, ite_true, list_mk, list_length]
  rfl

include hb

theorem copyHist32_eq_lz77 :
    (b.copyHist32 dist run).toList = lz77ExtendList b.toList dist.toNat run.toNat := by
  have h : run.toNat ≤ dist.toNat := Nat.le_trans hr hd
  rw [copyHist32_toList hr hd ha hs, lz77ExtendList_eq_append_take _ h]
  rw [list_length, ← len_toNat hb]; exact ha

theorem copyHist32_len :
    (b.copyHist32 dist run).data.size = b.data.size + run.toNat := by
  have h : run.toNat ≤ dist.toNat := Nat.le_trans hr hd
  rw [← list_length, copyHist32_toList hr hd ha hs, history_length _ h, list_length]
  rw [list_length, ← len_toNat hb]; exact ha

end

theorem copyHist32_wf {b : LinBuf} (hb : b.Wf) (dist run : UInt64) :
    (b.copyHist32 dist run).Wf := by
  have cap : (b.copyHist32 dist run).cap = b.cap := by unfold copyHist32; split <;> rfl
  rw [Wf, cap]
  refine ⟨?_, hb.2⟩
  by_cases h : (run ≤ 32 && 32 ≤ dist && dist ≤ b.len && 32 ≤ b.spare) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hd⟩, ha⟩, hs⟩ := h
    rw [copyHist32_len hb hr hd ha hs, ← Nat.le_sub_iff_add_le' hb.1, ← spare_toNat hb]
    exact Nat.le_trans hr hs
  · rw [copyHist32, ite_eq_right h]; exact hb.1

section
variable {b : LinBuf} (hb : b.Wf) {dist run : UInt64}
  (hr : run ≤ 16) (hd : 16 ≤ dist) (ha : dist ≤ b.len) (hs : 16 ≤ b.spare)
include hr hd ha hs

theorem copyHist16_toList :
    (b.copyHist16 dist run).toList =
      b.toList ++ (b.toList.drop (b.toList.length - dist.toNat)).take run.toNat := by
  simp only [copyHist16, hr, hd, ha, hs, decide_true, Bool.and_self, ite_true, list_mk, list_length]
  rfl

include hb

theorem copyHist16_eq_lz77 :
    (b.copyHist16 dist run).toList = lz77ExtendList b.toList dist.toNat run.toNat := by
  have h : run.toNat ≤ dist.toNat := Nat.le_trans hr hd
  rw [copyHist16_toList hr hd ha hs, lz77ExtendList_eq_append_take _ h]
  rw [list_length, ← len_toNat hb]; exact ha

theorem copyHist16_len :
    (b.copyHist16 dist run).data.size = b.data.size + run.toNat := by
  have h : run.toNat ≤ dist.toNat := Nat.le_trans hr hd
  rw [← list_length, copyHist16_toList hr hd ha hs, history_length _ h, list_length]
  rw [list_length, ← len_toNat hb]; exact ha

end

theorem copyHist16_wf {b : LinBuf} (hb : b.Wf) (dist run : UInt64) :
    (b.copyHist16 dist run).Wf := by
  have cap : (b.copyHist16 dist run).cap = b.cap := by unfold copyHist16; split <;> rfl
  rw [Wf, cap]
  refine ⟨?_, hb.2⟩
  by_cases h : (run ≤ 16 && 16 ≤ dist && dist ≤ b.len && 16 ≤ b.spare) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hd⟩, ha⟩, hs⟩ := h
    rw [copyHist16_len hb hr hd ha hs, ← Nat.le_sub_iff_add_le' hb.1, ← spare_toNat hb]
    exact Nat.le_trans hr hs
  · rw [copyHist16, ite_eq_right h]; exact hb.1

section
variable {b : LinBuf} (hb : b.Wf) (low : UInt16) {count run dist : UInt64}
  (hc : count ≤ 2) (hr : run ≤ 32) (hd : 32 ≤ dist)
  (ha : dist ≤ b.len + count) (hs : count + 32 ≤ b.spare)
include hb hc hs

/-- The spare check also rules out wraparound in the post-literal length. -/
private theorem step_room : b.data.size + count.toNat + 32 ≤ b.cap.toNat := by
  have h : count.toNat + 32 < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (show count.toNat ≤ 2 from hc) 32) (by decide)
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt h, spare_toNat hb] at hs
  rw [Nat.add_assoc]
  exact (Nat.le_sub_iff_add_le' hb.1).mp hs

private theorem literals_toList :
    (if count = 0 then b else if count = 1 then b.push low.toUInt8
     else (b.push low.toUInt8).push (low >>> 8).toUInt8).toList =
      b.toList ++ litBytes low count.toNat := by
  have room : b.data.size + 2 ≤ b.cap.toNat :=
    Nat.le_trans (Nat.add_le_add (Nat.le_add_right ..) (by decide : 2 ≤ 32)) (step_room hb hc hs)
  have h : b.data.size < b.cap.toNat := Nat.le_trans (Nat.le_succ _) room
  have h' : (b.push low.toUInt8).data.size < (b.push low.toUInt8).cap.toNat := by
    simp only [push, ite_eq_left h, ByteArray.size_push]
    exact room
  simp only [litBytes, ← UInt64.toNat_zero, ← UInt64.toNat_one, UInt64.toNat_inj]
  split
  · rw [List.append_nil]
  · split
    · exact push_toList _ _ h
    · rw [push_toList _ _ h', push_toList _ _ h, List.append_assoc]; rfl

include ha

private theorem step_dist :
    dist.toNat ≤ (b.toList ++ litBytes low count.toNat).length := by
  have h := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) (step_room hb hc hs)) hb.2
  rw [List.length_append, list_length, litBytes_length low (count := count.toNat) hc]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, len_toNat hb, Nat.mod_eq_of_lt h] at ha
  exact ha

include hr hd

theorem writeStep_toList :
    (b.writeStep low count run dist).toList =
      let xs := b.toList ++ litBytes low count.toNat
      xs ++ (xs.drop (xs.length - dist.toNat)).take run.toNat := by
  simp only [writeStep, hc, hr, hd, ha, hs, decide_true, Bool.and_self, ite_true, list_mk]
  rw [← literals_toList hb low hc hs, list_length]
  rfl

theorem writeStep_eq_lz77 :
    (b.writeStep low count run dist).toList =
      lz77ExtendList (b.toList ++ litBytes low count.toNat) dist.toNat run.toNat := by
  rw [writeStep_toList hb low hc hr hd ha hs,
    lz77ExtendList_eq_append_take _ (show run.toNat ≤ dist.toNat from Nat.le_trans hr hd)
      (step_dist hb low hc ha hs)]

theorem writeStep_len :
    (b.writeStep low count run dist).data.size = b.data.size + count.toNat + run.toNat := by
  have h : run.toNat ≤ dist.toNat := Nat.le_trans hr hd
  rw [← list_length, writeStep_toList hb low hc hr hd ha hs,
    history_length _ h (step_dist hb low hc ha hs), List.length_append, list_length,
    litBytes_length low (count := count.toNat) hc]

omit hr in
theorem writeStep_zero_run :
    (b.writeStep low count 0 dist).toList = b.toList ++ litBytes low count.toNat := by
  rw [writeStep_eq_lz77 hb low hc (by decide) hd ha hs]; rfl

end

theorem writeStep_wf {b : LinBuf} (hb : b.Wf) (low : UInt16) (count run dist : UInt64) :
    (b.writeStep low count run dist).Wf := by
  have cap : (b.writeStep low count run dist).cap = b.cap := by unfold writeStep; split <;> rfl
  rw [Wf, cap]
  refine ⟨?_, hb.2⟩
  by_cases h : (count ≤ 2 && run ≤ 32 && 32 ≤ dist && dist ≤ b.len + count &&
      count + 32 ≤ b.spare) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hc, hr⟩, hd⟩, ha⟩, hs⟩ := h
    rw [writeStep_len hb low hc hr hd ha hs]
    exact Nat.le_trans (Nat.add_le_add_left hr _) (step_room hb hc hs)
  · rw [writeStep, ite_eq_right h]; exact hb.1

end LambekStd.LinBuf
