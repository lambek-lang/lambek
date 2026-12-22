import Init

/-! Little-endian words are pairs of half-width digits, low digit first. -/
namespace LambekStd

/-- Run a computation whose result is independent of its temporary arena suffix. -/
@[noinline] def withArenaMark {α β : Type} (x : α) (f : α → β) : β := f x

/-- Retain the reachable result and reclaim the temporary arena suffix. -/
@[noinline] def withArenaCompact {α β : Type} (x : α) (f : α → β) : β := f x

private theorem toList_loop (b : ByteArray) (n i : Nat) (r : List UInt8)
    (h : i + n = b.size) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  induction n generalizing i r with
  | zero =>
    change i = b.size at h
    rw [ByteArray.toList.loop, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq h.symm))]
    simp [show i = b.size from h]
  | succ n ih =>
    have hi : i < b.size := by rw [← h]; exact Nat.lt_add_of_pos_right (Nat.succ_pos n)
    have hl : i < b.data.toList.length := by simpa using hi
    have hg : b.get! i = b.data[i] := by
      change b.data[i]! = _
      exact getElem!_pos b.data i hi
    rw [ByteArray.toList.loop, ite_eq_left hi, ih _ _ (by rw [Nat.add_right_comm]; exact h),
        List.drop_eq_getElem_cons hl, Array.getElem_toList, hg]
    simp

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  simpa only [ByteArray.toList, List.reverse_nil, List.nil_append, List.drop_zero] using
    toList_loop b b.size 0 [] (Nat.zero_add _)

@[simp] theorem toList_size (b : ByteArray) : b.toList.length = b.size := by
  rw [toList_eq, Array.length_toList, ByteArray.size_data]

theorem getElem_toList (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.toList[i]'(by simpa using h) = b.data[i] := by
  simp only [toList_eq, Array.getElem_toList]

@[simp] theorem toList_push (b : ByteArray) (v : UInt8) :
    (b.push v).toList = b.toList ++ [v] := by
  rw [toList_eq, ByteArray.data_push, Array.toList_push, toList_eq]

@[simp] theorem toList_append (a b : ByteArray) :
    (a ++ b).toList = a.toList ++ b.toList := by
  simp only [toList_eq, ByteArray.toList_data_append]

theorem toList_extract (b : ByteArray) (i n : Nat) :
    (b.extract i (i + n)).toList = (b.toList.drop i).take n := by
  simp only [toList_eq, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left]

private theorem pair_lt {x y m : Nat} (hx : x < m) (hy : y < m) :
    x + m * y < m * m := by
  rw [Nat.add_comm]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hy)

def leU16 (a b : UInt8) : UInt16 :=
  UInt16.ofNat (a.toNat + (2^8) * b.toNat)

def lo16 (x : UInt16) : UInt8 := UInt8.ofNat x.toNat
def hi16 (x : UInt16) : UInt8 := UInt8.ofNat (x.toNat / (2^8))

theorem leU16_toNat (a b : UInt8) :
    (leU16 a b).toNat = a.toNat + (2^8) * b.toNat :=
  UInt16.toNat_ofNat_of_lt' (pair_lt a.toNat_lt b.toNat_lt)

@[simp] theorem lo16_leU16 (a b : UInt8) : lo16 (leU16 a b) = a := by
  apply UInt8.toNat_inj.mp
  rw [lo16, UInt8.toNat_ofNat', leU16_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.toNat_lt]

@[simp] theorem hi16_leU16 (a b : UInt8) : hi16 (leU16 a b) = b := by
  rw [hi16, leU16_toNat, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a.toNat_lt,
    Nat.zero_add, UInt8.ofNat_toNat]

@[simp] theorem leU16_lo_hi (x : UInt16) : leU16 (lo16 x) (hi16 x) = x := by
  have hd : x.toNat / (2^8) < UInt8.size :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr x.toNat_lt
  rw [leU16, lo16, hi16, UInt8.toNat_ofNat', UInt8.toNat_ofNat_of_lt' hd,
    Nat.mod_add_div, UInt16.ofNat_toNat]

def join32 (a b : UInt16) : UInt32 :=
  UInt32.ofNat (a.toNat + (2^16) * b.toNat)

def lo32 (x : UInt32) : UInt16 := UInt16.ofNat x.toNat
def hi32 (x : UInt32) : UInt16 := UInt16.ofNat (x.toNat / (2^16))

theorem join32_toNat (a b : UInt16) :
    (join32 a b).toNat = a.toNat + (2^16) * b.toNat :=
  UInt32.toNat_ofNat_of_lt' (pair_lt a.toNat_lt b.toNat_lt)

@[simp] theorem lo32_join32 (a b : UInt16) : lo32 (join32 a b) = a := by
  apply UInt16.toNat_inj.mp
  rw [lo32, UInt16.toNat_ofNat', join32_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.toNat_lt]

@[simp] theorem hi32_join32 (a b : UInt16) : hi32 (join32 a b) = b := by
  rw [hi32, join32_toNat, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a.toNat_lt,
    Nat.zero_add, UInt16.ofNat_toNat]

@[simp] theorem join32_lo_hi (x : UInt32) : join32 (lo32 x) (hi32 x) = x := by
  have hd : x.toNat / (2^16) < UInt16.size :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr x.toNat_lt
  rw [join32, lo32, hi32, UInt16.toNat_ofNat', UInt16.toNat_ofNat_of_lt' hd,
    Nat.mod_add_div, UInt32.ofNat_toNat]

def join64 (a b : UInt32) : UInt64 :=
  UInt64.ofNat (a.toNat + (2^32) * b.toNat)

def lo64 (x : UInt64) : UInt32 := UInt32.ofNat x.toNat
def hi64 (x : UInt64) : UInt32 := UInt32.ofNat (x.toNat / (2^32))

theorem join64_toNat (a b : UInt32) :
    (join64 a b).toNat = a.toNat + (2^32) * b.toNat :=
  UInt64.toNat_ofNat_of_lt' (pair_lt a.toNat_lt b.toNat_lt)

@[simp] theorem lo64_join64 (a b : UInt32) : lo64 (join64 a b) = a := by
  apply UInt32.toNat_inj.mp
  rw [lo64, UInt32.toNat_ofNat', join64_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.toNat_lt]

@[simp] theorem hi64_join64 (a b : UInt32) : hi64 (join64 a b) = b := by
  rw [hi64, join64_toNat, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a.toNat_lt,
    Nat.zero_add, UInt32.ofNat_toNat]

@[simp] theorem join64_lo_hi (x : UInt64) : join64 (lo64 x) (hi64 x) = x := by
  have hd : x.toNat / (2^32) < UInt32.size :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr x.toNat_lt
  rw [join64, lo64, hi64, UInt32.toNat_ofNat', UInt32.toNat_ofNat_of_lt' hd,
    Nat.mod_add_div, UInt64.ofNat_toNat]

def leU32 (a b c d : UInt8) : UInt32 := join32 (leU16 a b) (leU16 c d)

def leU64 (a b c d e f g h : UInt8) : UInt64 :=
  join64 (leU32 a b c d) (leU32 e f g h)

def putLeU16 (x : UInt16) : List UInt8 := [lo16 x, hi16 x]
def putLeU32 (x : UInt32) : List UInt8 := putLeU16 (lo32 x) ++ putLeU16 (hi32 x)
def putLeU64 (x : UInt64) : List UInt8 := putLeU32 (lo64 x) ++ putLeU32 (hi64 x)

@[simp] theorem length_putLeU16 (x : UInt16) : (putLeU16 x).length = 2 := rfl

@[simp] theorem putLeU16_leU16 (a b : UInt8) :
    putLeU16 (leU16 a b) = [a, b] := by
  simp [putLeU16]

theorem leU16_putLeU16 (x : UInt16) :
    leU16 (putLeU16 x)[0] (putLeU16 x)[1] = x := by
  exact leU16_lo_hi x

@[simp] theorem length_putLeU32 (x : UInt32) : (putLeU32 x).length = 4 := rfl

@[simp] theorem putLeU32_leU32 (a b c d : UInt8) :
    putLeU32 (leU32 a b c d) = [a, b, c, d] := by
  simp [putLeU32, leU32]

theorem leU32_putLeU32 (x : UInt32) :
    leU32 (putLeU32 x)[0] (putLeU32 x)[1] (putLeU32 x)[2] (putLeU32 x)[3] = x := by
  unfold leU32
  exact (congr (congrArg join32 (leU16_putLeU16 (lo32 x)))
    (leU16_putLeU16 (hi32 x))).trans (join32_lo_hi x)

@[simp] theorem length_putLeU64 (x : UInt64) : (putLeU64 x).length = 8 := rfl

@[simp] theorem putLeU64_leU64 (a b c d e f g h : UInt8) :
    putLeU64 (leU64 a b c d e f g h) = [a, b, c, d, e, f, g, h] := by
  simp [putLeU64, leU64]

theorem leU64_putLeU64 (x : UInt64) :
    leU64 (putLeU64 x)[0] (putLeU64 x)[1] (putLeU64 x)[2] (putLeU64 x)[3]
          (putLeU64 x)[4] (putLeU64 x)[5] (putLeU64 x)[6] (putLeU64 x)[7] = x := by
  unfold leU64
  exact (congr (congrArg join64 (leU32_putLeU32 (lo64 x)))
    (leU32_putLeU32 (hi64 x))).trans (join64_lo_hi x)

end LambekStd
