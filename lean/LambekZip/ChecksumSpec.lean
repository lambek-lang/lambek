import LambekStd.Simd

/-! Byte-wise reference checksums and their block and table refinements. -/

namespace LambekZip

def adlerMod : Nat := 65521

def adlerStep (s1 s2 : Nat) (b : UInt8) : Nat × Nat :=
  let a := (s1 + b.toNat) % adlerMod
  (a, (s2 + a) % adlerMod)

def adlerUpdateSpec (s1 s2 : Nat) (bs : List UInt8) : Nat × Nat :=
  bs.foldl (fun s => adlerStep s.1 s.2) (s1, s2)

def adler32Spec (bs : List UInt8) : UInt32 :=
  let (a, b) := adlerUpdateSpec 1 0 bs
  UInt32.ofNat (b * 65536 + a)

theorem adlerUpdateSpec_append (s1 s2 : Nat) (xs ys : List UInt8) :
    adlerUpdateSpec s1 s2 (xs ++ ys) =
      let (a, b) := adlerUpdateSpec s1 s2 xs
      adlerUpdateSpec a b ys := by
  unfold adlerUpdateSpec
  rw [List.foldl_append]

def adlerChunkRaw (s1 s2 : Nat) : List UInt8 → Nat × Nat
  | [] => (s1, s2)
  | b :: bs => adlerChunkRaw (s1 + b.toNat) (s2 + (s1 + b.toNat)) bs

theorem adlerChunkRaw_mod_eq (s1 s2 : Nat) (bs : List UInt8) :
    let (a, b) := adlerChunkRaw s1 s2 bs
    (a % 65521, b % 65521) = adlerUpdateSpec (s1 % 65521) (s2 % 65521) bs := by
  induction bs generalizing s1 s2 with
  | nil => rfl
  | cons x xs ih =>
    rw [adlerChunkRaw]
    refine (ih _ _).trans ?_
    simp only [adlerUpdateSpec, List.foldl_cons, adlerStep, adlerMod,
      Nat.mod_add_mod, Nat.add_mod_mod]

-- Twice the worst-case second sum, avoiding division in the induction.
def twiceBound (k : Nat) := 131040 + k * (131295 + k * 255)

theorem twiceBound_step (k : Nat) :
    twiceBound k + 2 * (65520 + (k + 1) * 255) = twiceBound (k + 1) := by
  unfold twiceBound
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  rw [Nat.mul_left_comm 2 k, Nat.two_mul 255, Nat.mul_add,
    show 131295 = 2 * 65520 + 255 by decide, Nat.mul_add k (2 * 65520) 255]
  ac_rfl

theorem raw_bound (bs : List UInt8) (k s1 s2 : Nat)
    (h1 : s1 ≤ 65520 + k * 255) (h2 : 2 * s2 ≤ twiceBound k) :
    (adlerChunkRaw s1 s2 bs).1 ≤ 65520 + (k + bs.length) * 255 ∧
    2 * (adlerChunkRaw s1 s2 bs).2 ≤ twiceBound (k + bs.length) := by
  induction bs generalizing k s1 s2 with
  | nil => exact ⟨h1, h2⟩
  | cons b bs ih =>
    have ha : s1 + b.toNat ≤ 65520 + (k + 1) * 255 := by
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add h1 (Nat.le_of_lt_succ b.toNat_lt)
    have hb := Nat.add_le_add h2 (Nat.mul_le_mul_left 2 ha)
    rw [twiceBound_step, ← Nat.mul_add] at hb
    rw [adlerChunkRaw, List.length_cons, ← Nat.add_assoc k, Nat.add_right_comm k]
    exact ih _ _ _ ha hb

/-- Applies also to every prefix of a chunk of at most 5552 bytes. -/
theorem adlerChunkRaw_bound {s1 s2 : Nat} {bs : List UInt8}
    (h1 : s1 < 65521) (h2 : s2 < 65521) (hn : bs.length ≤ 5552) :
    (adlerChunkRaw s1 s2 bs).1 < 2^32 ∧ (adlerChunkRaw s1 s2 bs).2 < 2^32 := by
  have ⟨ha, hb⟩ := raw_bound bs 0 s1 s2 (Nat.le_of_lt_succ h1)
    (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h2))
  rw [Nat.zero_add] at ha hb
  have h := Nat.mul_le_mul_right 255 hn
  have h' : twiceBound bs.length ≤ twiceBound 5552 :=
    Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.add_le_add_left h _)) _
  have lt : 2 * (adlerChunkRaw s1 s2 bs).2 < 2 * 2^32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hb h') (by decide)
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.add_le_add_left h _)) (by decide),
    Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt lt (Nat.mul_le_mul_left 2 ge)⟩

theorem adlerChunkRaw_prefix_bound {s1 s2 : Nat} {bs : List UInt8}
    (h1 : s1 < 65521) (h2 : s2 < 65521) (hn : bs.length ≤ 5552) (i : Nat) :
    (adlerChunkRaw s1 s2 (bs.take i)).1 < 2^32 ∧
    (adlerChunkRaw s1 s2 (bs.take i)).2 < 2^32 :=
  adlerChunkRaw_bound h1 h2 (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right ..) hn)

def crc32Poly : UInt32 := 0xEDB88320

def crc32BitStep (crc : UInt32) : UInt32 :=
  if (crc &&& 1) ≠ 0 then (crc >>> 1) ^^^ crc32Poly else crc >>> 1

def crc32Steps : Nat → UInt32 → UInt32
  | 0, c => c
  | n+1, c => crc32Steps n (crc32BitStep c)

def crc32ByteSpec (crc : UInt32) (b : UInt8) : UInt32 :=
  crc32Steps 8 (crc ^^^ b.toUInt32)

def crc32UpdateSpec (crc : UInt32) (bs : List UInt8) : UInt32 :=
  bs.foldl crc32ByteSpec crc

def crc32Spec (bs : List UInt8) : UInt32 :=
  crc32UpdateSpec 0xFFFFFFFF bs ^^^ 0xFFFFFFFF

theorem crc32UpdateSpec_append (crc : UInt32) (xs ys : List UInt8) :
    crc32UpdateSpec crc (xs ++ ys) = crc32UpdateSpec (crc32UpdateSpec crc xs) ys :=
  List.foldl_append

/-- A UInt8 indexes precisely the 256 possible remainders. -/
def crc32TableEntry (i : UInt8) : UInt32 := crc32Steps 8 i.toUInt32

def crc32Table : Array UInt32 :=
  (List.ofFn fun i : Fin 256 => crc32TableEntry (UInt8.ofNat i.val)).toArray

theorem crc32Table_get (i : UInt8) : crc32Table[i.toNat]? = some (crc32TableEntry i) := by
  rw [crc32Table, List.getElem?_toArray, List.getElem?_ofFn, dite_eq_left i.toNat_lt]
  exact congrArg (fun x => some (crc32TableEntry x)) UInt8.ofNat_toNat

def crc32ByteTable (crc : UInt32) (b : UInt8) : UInt32 :=
  (crc >>> 8) ^^^ crc32TableEntry ((crc ^^^ b.toUInt32).toUInt8)

theorem cancelXor (x y : Nat) : x ^^^ y ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

-- Equal feedback bits select the same polynomial, which cancels in the difference.
theorem crcStep_diff (x y : UInt32) (h : (x.toNat ^^^ y.toNat) % 2 = 0) :
    (crc32BitStep x).toNat ^^^ (crc32BitStep y).toNat = (x.toNat ^^^ y.toNat) / 2 := by
  have hl : x &&& 1 = y &&& 1 := by
    apply UInt32.toNat.inj
    rw [UInt32.toNat_and, UInt32.toNat_and]
    change x.toNat &&& 1 = y.toNat &&& 1
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
    change x.toNat % 2^1 = y.toNat % 2^1
    change (x.toNat ^^^ y.toNat) % 2^1 = 0 at h
    rw [Nat.xor_mod_two_pow] at h
    rw [← cancelXor (x.toNat % 2^1) (y.toNat % 2^1), h, Nat.zero_xor]
  unfold crc32BitStep
  rw [hl, Nat.xor_div_two]
  split
  · rw [UInt32.toNat_xor, UInt32.toNat_xor, Nat.xor_assoc, Nat.xor_comm crc32Poly.toNat,
        cancelXor]
    simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  · rfl

theorem crc32Steps_diff (n : Nat) (x y : UInt32)
    (h : 2^n ∣ (x.toNat ^^^ y.toNat)) :
    (crc32Steps n x).toNat ^^^ (crc32Steps n y).toNat = (x.toNat ^^^ y.toNat) / 2^n := by
  induction n generalizing x y with
  | zero => rw [Nat.pow_zero, Nat.div_one]; rfl
  | succ n ih =>
    rw [Nat.pow_succ'] at h
    have hs := crcStep_diff x y (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) h))
    rw [crc32Steps, crc32Steps, ih, hs, Nat.div_div_eq_div_mul, Nat.pow_succ']
    rw [hs]
    exact Nat.dvd_div_of_mul_dvd h

theorem crc32ByteTable_eq_spec (crc : UInt32) (b : UInt8) :
    crc32ByteTable crc b = crc32ByteSpec crc b := by
  let x := crc ^^^ b.toUInt32
  let y := x.toUInt8.toUInt32
  have hy : y.toNat = x.toNat % 2^8 := rfl
  have h : 2^8 ∣ (x.toNat ^^^ y.toNat) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.xor_mod_two_pow, hy, Nat.mod_mod, Nat.xor_self]
  have hd := crc32Steps_diff 8 x y h
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (show y.toNat < 2^8 from x.toUInt8.toNat_lt),
      Nat.xor_zero, show x.toNat = crc.toNat ^^^ b.toNat by
        rw [show x = crc ^^^ b.toUInt32 from rfl, UInt32.toNat_xor, UInt8.toNat_toUInt32],
      Nat.xor_div_two_pow, Nat.div_eq_of_lt b.toNat_lt, Nat.xor_zero] at hd
  apply UInt32.toNat.inj
  rw [crc32ByteTable, UInt32.toNat_xor, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  change crc.toNat / 2^8 ^^^ (crc32Steps 8 y).toNat = (crc32Steps 8 x).toNat
  rw [← hd, cancelXor]

theorem crc32Table_fold_eq_spec (crc : UInt32) (bs : List UInt8) :
    bs.foldl crc32ByteTable crc = crc32UpdateSpec crc bs := by
  induction bs generalizing crc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, crc32ByteTable_eq_spec, ih]
    rfl

/-- Slice k advances the byte remainder through k further zero bytes. -/
def crc32SliceEntry : Nat → UInt8 → UInt32
  | 0, i => crc32TableEntry i
  | k+1, i =>
    let prev := crc32SliceEntry k i
    (prev >>> 8) ^^^ crc32TableEntry prev.toUInt8

theorem crc32SliceEntry_succ (k : Nat) (i : UInt8) :
    crc32SliceEntry (k+1) i = crc32ByteTable (crc32SliceEntry k i) 0 := by
  rw [crc32SliceEntry, crc32ByteTable, show (0 : UInt8).toUInt32 = 0 from rfl, UInt32.xor_zero]

theorem crc32LowBit (x : UInt32) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj (a := x &&& 1) (b := 1),
    UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_zero, Nat.and_one_is_mod]
  exact Nat.mod_two_eq_zero_or_one _

theorem crc32BitStep_xor (x y : UInt32) :
    crc32BitStep (x ^^^ y) = crc32BitStep x ^^^ crc32BitStep y := by
  have mask : (x ^^^ y) &&& 1 = (x &&& 1) ^^^ (y &&& 1) := by
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_and, UInt32.toNat_xor, Nat.and_xor_distrib_right]
  unfold crc32BitStep
  rw [mask, UInt32.shiftRight_xor]
  rcases crc32LowBit x with hx | hx <;> rcases crc32LowBit y with hy | hy <;>
    simp [hx, hy, UInt32.xor_assoc]
  · rw [UInt32.xor_comm crc32Poly]
  · rw [← UInt32.xor_assoc crc32Poly, UInt32.xor_comm crc32Poly,
      UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]

theorem crc32Steps_xor (n : Nat) (x y : UInt32) :
    crc32Steps n (x ^^^ y) = crc32Steps n x ^^^ crc32Steps n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [crc32Steps, crc32BitStep_xor, ih]; rfl

theorem crc32ByteTable_xor (x y : UInt32) :
    crc32ByteTable (x ^^^ y) 0 = crc32ByteTable x 0 ^^^ crc32ByteTable y 0 := by
  simp only [crc32ByteTable_eq_spec, crc32ByteSpec, show (0 : UInt8).toUInt32 = 0 from rfl,
    UInt32.xor_zero, crc32Steps_xor]

theorem crc32ByteTable_byte (x : UInt32) (b : UInt8) :
    crc32ByteTable x b = crc32ByteTable (x ^^^ b.toUInt32) 0 := by
  rw [crc32ByteTable_eq_spec, crc32ByteTable_eq_spec, crc32ByteSpec, crc32ByteSpec,
    show (0 : UInt8).toUInt32 = 0 from rfl, UInt32.xor_zero]

/-- The linear map induced by appending k zero bytes. -/
def crc32Delay : Nat → UInt32 → UInt32
  | 0, x => x
  | k+1, x => crc32ByteTable (crc32Delay k x) 0

theorem crc32Delay_xor (k : Nat) (x y : UInt32) :
    crc32Delay k (x ^^^ y) = crc32Delay k x ^^^ crc32Delay k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [crc32Delay, ih, crc32ByteTable_xor]; rfl

theorem crc32Delay_step (k : Nat) (x : UInt32) (b : UInt8) :
    crc32Delay k (crc32ByteTable x b) =
      crc32Delay (k+1) x ^^^ crc32SliceEntry k b := by
  induction k with
  | zero =>
    rw [crc32ByteTable_byte, crc32ByteTable_xor]
    have h : crc32ByteTable b.toUInt32 0 = crc32TableEntry b := by
      rw [crc32ByteTable_eq_spec, crc32ByteSpec, show (0 : UInt8).toUInt32 = 0 from rfl,
        UInt32.xor_zero]; rfl
    rw [h]; rfl
  | succ k ih =>
    rw [crc32Delay, ih, crc32ByteTable_xor, crc32SliceEntry_succ]
    rfl

theorem crc32Delay_digit (k : Nat) (x : UInt32) :
    crc32Delay (k+1) x = crc32Delay k (x >>> 8) ^^^ crc32SliceEntry k x.toUInt8 := by
  induction k with
  | zero =>
    change crc32ByteTable x 0 = _
    rw [crc32ByteTable, show (0 : UInt8).toUInt32 = 0 from rfl, UInt32.xor_zero]; rfl
  | succ k ih =>
    rw [crc32Delay, ih, crc32ByteTable_xor, crc32SliceEntry_succ]
    rfl

def crc32Slice4 (k : Nat) (x : UInt32) : UInt32 :=
  crc32SliceEntry (k+3) x.toUInt8 ^^^ crc32SliceEntry (k+2) (x >>> 8).toUInt8 ^^^
  crc32SliceEntry (k+1) (x >>> 16).toUInt8 ^^^ crc32SliceEntry k (x >>> 24).toUInt8

theorem crc32Delay_four (k : Nat) (x : UInt32) :
    crc32Delay (k+4) x = crc32Slice4 k x := by
  have h16 : x >>> 8 >>> 8 = x >>> 16 := by
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rfl
  have h24 : x >>> 16 >>> 8 = x >>> 24 := by
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rfl
  have h32 : x >>> 24 >>> 8 = 0 := by
    apply UInt32.toNat.inj
    simp only [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt x.toNat_lt
  have hz : crc32Delay k 0 = 0 := by
    have e := crc32Delay_xor k 0 0
    rw [UInt32.xor_self, UInt32.xor_self] at e
    exact e
  rw [crc32Delay_digit, UInt32.xor_comm, crc32Delay_digit, h16,
    UInt32.xor_comm (crc32Delay _ _), crc32Delay_digit, h24,
    UInt32.xor_comm (crc32Delay _ _), crc32Delay_digit, h32, hz, UInt32.zero_xor]
  simp only [crc32Slice4, UInt32.xor_assoc]

open LambekStd

theorem checksumDigit (x m n : Nat) (hm : 0 < m) :
    x % (m*n) / m % n = x / m % n := by
  conv => rhs; lhs; lhs; rw [← Nat.mod_add_div x (m*n)]
  rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left]

theorem checksumBytes32 (x : UInt32) :
    [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8] =
      putLeU32 x := by
  have hi : x.toNat / 2^16 < UInt16.size :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr x.toNat_lt
  simp only [putLeU32, putLeU16, List.cons_append, List.nil_append, List.cons.injEq,
    and_true, ← UInt8.toNat_inj, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, lo16, hi16, lo32, hi32, UInt8.toNat_ofNat',
    UInt16.toNat_ofNat_of_lt' hi, UInt16.toNat_ofNat', Nat.div_div_eq_div_mul]
  change x.toNat % 256 = x.toNat % (256*256) % 256 ∧
    x.toNat / 256 % 256 = x.toNat % (256*256) / 256 % 256 ∧ _
  rw [Nat.mod_mul_right_mod, checksumDigit _ _ _ (by decide)]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem checksumBytes64 (w : UInt64) :
    [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
      (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] =
      putLeU64 w := by
  have digit (x m n : Nat) (hm : 0 < m) (hn : 256 ∣ n) :
      x % (m*n) / m % 256 = x / m % 256 := by
    rw [← Nat.mod_mod_of_dvd (_ / m) hn, checksumDigit x m n hm, Nat.mod_mod_of_dvd _ hn]
  have hi : w.toNat / 2^32 < UInt32.size :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr w.toNat_lt
  rw [putLeU64, ← checksumBytes32, ← checksumBytes32]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, ← UInt8.toNat_inj,
    UInt64.toNat_toUInt8, UInt32.toNat_toUInt8, UInt64.toNat_shiftRight, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, lo64, hi64, UInt32.toNat_ofNat_of_lt' hi, UInt32.toNat_ofNat',
    Nat.div_div_eq_div_mul]
  exact ⟨(Nat.mod_mod_of_dvd w.toNat (Nat.pow_dvd_pow 2 (show 8 ≤ 32 by decide))).symm,
    (digit w.toNat (2^8) (2^24) (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 (show 8 ≤ 24 by decide))).symm,
    (digit w.toNat (2^16) (2^16) (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 (show 8 ≤ 16 by decide))).symm,
    (digit w.toNat (2^24) (2^8) (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 (show 8 ≤ 8 by decide))).symm, rfl, rfl, rfl, rfl⟩

theorem crc32Delay_update4 (k : Nat) (x : UInt32) (a b c d : UInt8) :
    crc32Delay k (crc32UpdateSpec x [a,b,c,d]) =
      crc32Delay (k+4) (x ^^^ leU32 a b c d) := by
  have digits := (checksumBytes32 (leU32 a b c d)).trans (putLeU32_leU32 ..)
  simp only [List.cons.injEq, and_true] at digits
  rw [← crc32Table_fold_eq_spec, crc32Delay_xor, crc32Delay_four k (leU32 ..)]
  simp only [List.foldl_cons, List.foldl_nil, crc32Delay_step, crc32Slice4,
    digits.1, digits.2.1, digits.2.2.1, digits.2.2.2, UInt32.xor_assoc]

def crc32Slice8 (c : UInt32) (w : UInt64) : UInt32 :=
  crc32Slice4 4 (c ^^^ w.toUInt32) ^^^ crc32Slice4 0 (w >>> 32).toUInt32

theorem checksumHi64 (w : UInt64) : (w >>> 32).toUInt32 = hi64 w := by
  apply UInt32.toNat.inj
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem crc32Slice8_eq_spec (c : UInt32) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    crc32Slice8 c (leU64 b0 b1 b2 b3 b4 b5 b6 b7) =
      crc32UpdateSpec c [b0,b1,b2,b3,b4,b5,b6,b7] := by
  rw [crc32Slice8, checksumHi64, show ∀ w : UInt64, w.toUInt32 = lo64 w from fun _ => rfl,
    leU64, lo64_join64, hi64_join64]
  change _ = crc32Delay 0 (crc32UpdateSpec c ([b0,b1,b2,b3] ++ [b4,b5,b6,b7]))
  rw [crc32UpdateSpec_append, crc32Delay_update4, crc32Delay_xor, crc32Delay_update4,
    crc32Delay_four, crc32Delay_four]

example : adler32Spec "Wikipedia".toUTF8.toList = 0x11E60398 := by decide +kernel
example : crc32Spec "123456789".toUTF8.toList = 0xCBF43926 := by decide +kernel

/-- Two linear maps over F₂ agree if they agree on the 64 monomials.
Extend the low-bit truncation one coordinate at a time. -/
theorem xorBasis64 (f g : UInt64 → UInt32)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (basis : ∀ j < 64, f (UInt64.ofNat (2^j)) = g (UInt64.ofNat (2^j)))
    (w : UInt64) : f w = g w := by
  let low := fun n => UInt64.ofNat (w.toNat % 2^n)
  have step (n : Nat) : low (n+1) =
      low n ^^^ (if w.toNat.testBit n then UInt64.ofNat (2^n) else 0) := by
    have splitBits : w.toNat % 2^(n+1) = w.toNat % 2^n ^^^
        (if w.toNat.testBit n then 2^n else 0) := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : n = i
      · subst i
        cases h : w.toNat.testBit n <;> simp [Nat.testBit_mod_two_pow,h]
      · have lt : i < n+1 ↔ i < n := by constructor <;> omega
        split <;> simp [Nat.testBit_mod_two_pow,lt,e]
    unfold low
    rw [splitBits]
    split <;> apply UInt64.toNat.inj <;>
      simp only [UInt64.toNat_xor, UInt64.toNat_ofNat', UInt64.toNat_zero,
        Nat.xor_mod_two_pow, Nat.xor_zero]
  have eq (n : Nat) (hn : n ≤ 64) : f (low n) = g (low n) := by
    induction n with
    | zero =>
      have a := hf w w
      have b := hg w w
      simp only [UInt64.xor_self, UInt32.xor_self] at a b
      simpa [low,Nat.mod_one] using a.trans b.symm
    | succ n ih =>
      rw [step]
      split
      · rw [hf,hg,ih (by omega),basis n hn]
      · rw [UInt64.xor_zero,ih (by omega)]
  simpa only [low,Nat.mod_eq_of_lt w.toNat_lt,UInt64.ofNat_toNat] using eq 64 (by decide)

/-- CRC of one little-endian vector, with no initial or final complement. -/
def crcLane (w : UInt64) : UInt32 :=
  crc32Delay 8 w.toUInt32 ^^^ crc32Delay 4 (w >>> 32).toUInt32

def crcVec (v : Simd128) : UInt32 :=
  crc32Delay 8 (crcLane v.lo) ^^^ crcLane v.hi


private theorem xorSwap (a b c d : UInt32) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [UInt32.xor_assoc, ← UInt32.xor_assoc b, UInt32.xor_comm b, UInt32.xor_assoc c,
    UInt32.xor_assoc]

theorem crcLane_xor (x y : UInt64) : crcLane (x ^^^ y) = crcLane x ^^^ crcLane y := by
  simp only [crcLane,UInt64.shiftRight_xor,UInt64.toUInt32_xor,crc32Delay_xor]
  exact xorSwap ..

theorem crcVec_parts (x y : Simd128) :
    crcVec ⟨x.lo ^^^ y.lo,x.hi ^^^ y.hi⟩ = crcVec x ^^^ crcVec y := by
  simp only [crcVec,crcLane_xor,crc32Delay_xor]
  exact xorSwap ..

theorem crcMul_xor (k : Nat) (x y : UInt64) :
    crcVec (Simd128.wrap (LambekSpec.clProduct (x ^^^ y).toNat 64 k)) =
    crcVec (Simd128.wrap (LambekSpec.clProduct x.toNat 64 k)) ^^^
    crcVec (Simd128.wrap (LambekSpec.clProduct y.toNat 64 k)) := by
  have cast (a b : Nat) : UInt64.ofNat (a ^^^ b) = UInt64.ofNat a ^^^ UInt64.ofNat b := by
    apply UInt64.toNat.inj
    simp only [UInt64.toNat_xor,UInt64.toNat_ofNat',Nat.xor_mod_two_pow]
  rw [UInt64.toNat_xor,Simd.clProduct_xor,← crcVec_parts]
  simp only [Simd128.wrap,Nat.xor_div_two_pow,cast]

theorem checksumDiv (x a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    x % (a*b) / a = x / a % b := by
  have lt := (Nat.div_lt_iff_lt_mul ha).mpr (show x % (a*b) < b*a by
    rw [Nat.mul_comm b]; exact Nat.mod_lt _ (Nat.mul_pos ha hb))
  exact (Nat.mod_eq_of_lt lt).symm.trans (checksumDigit _ _ _ ha)

private theorem xorBits (n x y : Nat) :
    LambekSpec.laneBitsWith (· ^^ ·) n x y = (x ^^^ y) % 2^n := by
  induction n generalizing x y with
  | zero => simp [LambekSpec.laneBitsWith,Nat.mod_one]
  | succ n ih =>
    have bit : (decide (x % 2 = 1) ^^ decide (y % 2 = 1)).toNat = (x ^^^ y) % 2 := by
      rw [← Nat.testBit_zero,← Nat.testBit_zero,← Nat.testBit_xor,Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with h | h <;> rw [h] <;> rfl
    rw [LambekSpec.laneBitsWith,ih,bit,← Nat.xor_div_two,Nat.pow_succ',
      ← checksumDiv _ 2 (2^n) (by decide) (Nat.two_pow_pos _),← Nat.mod_mul_right_mod (x ^^^ y) 2 (2^n),Nat.mod_add_div]

theorem simdByteLt (v : Simd128) (i : Nat) :
    (v.lane .u8 i) < 2^8 := Nat.mod_lt _ (by decide : 0 < 2^8)

private theorem bitsBound (v : Simd128) : v.bits < 2^128 := by
  unfold Simd128.bits
  change _ < 2^64 * 2^64
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right v.lo.toNat_lt _)
    (by rw [Nat.add_comm,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ v.hi.toNat_lt)

private theorem bitsXor (x y : Simd128) : (x.xor y).bits = x.bits ^^^ y.bits := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 128
  · have j : i/8 < 16 := by omega
    have lane : (x.xor y).lane .u8 (i/8) = x.lane .u8 (i/8) ^^^ y.lane .u8 (i/8) := by
      refine (Simd128.lane_tab .u8 (fun r => LambekSpec.laneBitsWith (· ^^ ·) 8
        (UInt64.ofNat (x.lane .u8 r)).toNat (UInt64.ofNat (y.lane .u8 r)).toNat) _ j).trans ?_
      change LambekSpec.laneBitsWith (· ^^ ·) 8 (UInt64.ofNat (x.lane .u8 (i/8))).toNat
        (UInt64.ofNat (y.lane .u8 (i/8))).toNat % 2^8 = _
      have cast (v : Simd128) := UInt64.toNat_ofNat_of_lt'
        (Nat.lt_trans (simdByteLt v (i/8)) (by decide : 2^8 < UInt64.size))
      rw [cast,cast,xorBits,Nat.mod_mod,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow
        (simdByteLt ..) (simdByteLt ..))]
    have bit (v : Simd128) : (v.lane .u8 (i/8)).testBit (i%8) = v.bits.testBit i := by
      change (v.bits / (2^8)^(i/8) % 2^8).testBit _ = _
      rw [Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt i (by decide : 0 < 8)),
        Bool.true_and,← Nat.pow_mul,Nat.testBit_div_two_pow,Nat.mod_add_div]
    rw [Nat.testBit_xor,← bit,← bit x,← bit y,lane,Nat.testBit_xor]
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitsBound _) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (bitsBound x) (bitsBound y)) le)]

theorem crcVec_xor (x y : Simd128) :
    crcVec (x.xor y) = crcVec x ^^^ crcVec y := by
  have lo (v : Simd128) : v.bits % 2^64 = v.lo.toNat := by
    rw [Simd128.bits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.lo.toNat_lt]
  have hi (v : Simd128) : v.bits / 2^64 = v.hi.toNat := by
    rw [Simd128.bits,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt v.lo.toNat_lt,
      Nat.zero_add]
  rw [← crcVec_parts]
  apply congrArg crcVec
  apply Simd128.mk.injEq _ _ _ _ |>.mpr
  change (x.xor y).lo = _ ∧ (x.xor y).hi = _
  constructor <;> apply UInt64.toNat.inj
  · rw [← lo,bitsXor,Nat.xor_mod_two_pow,lo,lo,UInt64.toNat_xor]
  · rw [← hi,bitsXor,Nat.xor_div_two_pow,hi,hi,UInt64.toNat_xor]

end LambekZip
