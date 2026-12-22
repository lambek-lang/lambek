import LambekStd.LinBuf
import LambekZip.Spec

/-! LSB-first DEFLATE output. The low bits of the accumulator follow the
bytes in the owned buffer. A field of at most 32 bits needs at most one
word store, even when it straddles a word boundary. -/

namespace LambekZip
open LambekStd

structure BitWriter where
  out : LinBuf
  bitBuf : UInt64
  bitCount : UInt64

namespace BitWriter

def freeThen {α : Type} (w : BitWriter) (x : α) : α :=
  match w with
  | ⟨out, _, _⟩ => out.freeThen x

def init (cap : UInt64) : Option BitWriter :=
  match LinBuf.alloc (if cap = 0 then 1 else cap) with
  | none => none
  | some out => some ⟨out, 0, 0⟩

-- Specialize the reservation policy before extraction, so the fast path
-- contains only the wide store and its intrinsic capacity check.
@[macro_inline] def reserveWord (out : LinBuf) (fast : Bool) : Option LinBuf :=
  if fast then some out else out.reserve 4

@[macro_inline] def writeField (w : BitWriter) (val nbits : UInt64) (fast : Bool) : Option BitWriter :=
  match w with
  | ⟨out, buf, count⟩ =>
    let v := val &&& ((1 <<< nbits) - 1)
    let word := buf ||| (v <<< count)
    let total := count + nbits
    if total < 32 then some ⟨out, word, total⟩
    else
      match reserveWord out fast with
      | none => none
      | some dst => some ⟨dst.writeU32LE word.toUInt32, word >>> 32, total - 32⟩

/-- Append the low `nbits` bits. The caller supplies a width in 0..32. -/
def writeBits (w : BitWriter) (val nbits : UInt64) : Option BitWriter :=
  w.writeField val nbits false

/-- Same width contract as `writeBits`. Reserve four spare bytes per possible
word store before entering the loop. -/
def writeBitsFast (w : BitWriter) (val nbits : UInt64) : Option BitWriter :=
  w.writeField val nbits true

def flushOne (w : BitWriter) : Option BitWriter :=
  if w.bitCount < 8 then some w
  else
    match w.out.reserve 1 with
    | none => none
    | some dst => some ⟨dst.push w.bitBuf.toUInt8, w.bitBuf >>> 8, w.bitCount - 8⟩

/-- Fewer than 32 pending bits means at most three complete bytes. -/
def flushBytes (w : BitWriter) : Option BitWriter :=
  match w.flushOne with
  | none => none
  | some a =>
    match a.flushOne with
    | none => none
    | some b => b.flushOne

def alignByte (w : BitWriter) : Option BitWriter :=
  match w.flushBytes with
  | none => none
  | some ⟨out, buf, count⟩ =>
    if count = 0 then some ⟨out, 0, 0⟩
    else
      match out.reserve 1 with
      | none => none
      | some dst => some ⟨dst.push buf.toUInt8, 0, 0⟩

/-- Direct writes require an empty accumulator. -/
def reserveAligned (w : BitWriter) (len : UInt64) : Option LinBuf :=
  match w with
  | ⟨out, _, count⟩ =>
    if count = 0 then out.reserve len else out.freeThen none

def writeByte (w : BitWriter) (b : UInt8) : Option BitWriter :=
  match w.reserveAligned 1 with
  | none => none
  | some dst => some ⟨dst.push b, 0, 0⟩

def writeU16LE (w : BitWriter) (v : UInt16) : Option BitWriter :=
  match w.reserveAligned 2 with
  | none => none
  | some dst => some ⟨dst.writeU16LE v, 0, 0⟩

def writeU32LE (w : BitWriter) (v : UInt32) : Option BitWriter :=
  match w.reserveAligned 4 with
  | none => none
  | some dst => some ⟨dst.writeU32LE v, 0, 0⟩

def swap16 (v : UInt16) : UInt16 :=
  (v >>> 8).toUInt8.toUInt16 ||| (v.toUInt8.toUInt16 <<< 8)

def swap32 (v : UInt32) : UInt32 :=
  (swap16 (v >>> 16).toUInt16).toUInt32 ||| ((swap16 v.toUInt16).toUInt32 <<< 16)

def writeU32BE (w : BitWriter) (v : UInt32) : Option BitWriter :=
  w.writeU32LE (swap32 v)

def writeRoSlice (w : BitWriter) (src : RoBytes) (off len : UInt64) : Option BitWriter :=
  if off ≤ src.len then
    if len ≤ src.len - off then
      match w.reserveAligned len with
      | none => none
      | some dst => some ⟨dst.copyFromRo src off len, 0, 0⟩
    else w.freeThen none
  else w.freeThen none

def finish (w : BitWriter) : Option LinBuf :=
  match w.alignByte with
  | none => none
  | some ⟨out, _, _⟩ => some out

end BitWriter

/-! Bit windows and the reader. -/

def natToBits (n x : Nat) : List Bool := (List.range n).map x.testBit

@[simp] theorem natToBits_length (n x : Nat) : (natToBits n x).length = n := by
  simp [natToBits]

theorem natToBits_byte (b : UInt8) : natToBits 8 b.toNat = bytesToBits [b] := by
  simp [bytesToBits, natToBits]

theorem bytesToBits_append (a b : List UInt8) :
    bytesToBits (a ++ b) = bytesToBits a ++ bytesToBits b :=
  List.flatMap_append

theorem bytesToBits_length (bs : List UInt8) : (bytesToBits bs).length = bs.length * 8 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [show b :: bs = [b] ++ bs from rfl, bytesToBits_append, ← natToBits_byte,
      List.length_append, natToBits_length, ih, List.length_append, Nat.add_mul, List.length_singleton, Nat.one_mul]

/-- Dividing a truncated word selects the next radix digit. -/
theorem mod_div_digit (x a b : Nat) : x % (a*b) / a = x / a % b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.div_zero, Nat.div_zero, Nat.zero_mod]
  have split : x % (a*b) = x % a + a * (x / a % b) := by
    apply Nat.add_right_cancel (m := a*b*(x/(a*b)))
    rw [Nat.mod_add_div, ← Nat.div_div_eq_div_mul, Nat.add_assoc, Nat.mul_assoc,
      ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]
  rw [split, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (Nat.mod_lt x ha), Nat.zero_add]

theorem mask_mod (x n : Nat) : x &&& (2^n - 1) = x % 2^n := by
  have mask (i : Nat) : (2^n - 1).testBit i = decide (i < n) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      have e : 2^(n+1) - 1 = 1 + 2 * (2^n - 1) := by
        rw [Nat.pow_succ']
        have := Nat.two_pow_pos n
        omega
      rw [e]
      cases i with
      | zero => rw [Nat.testBit_zero, Nat.add_mul_mod_self_left]; simp
      | succ i =>
        rw [Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (by decide), Nat.zero_add, ih]
        simp only [Nat.succ_lt_succ_iff]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, mask, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem bitsToNat_natToBits (n x : Nat) : bitsToNat (natToBits n x) = x % 2^n := by
  unfold natToBits
  induction n generalizing x with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, bitsToNat]
    have tail : (List.range n).map (x.testBit ∘ Nat.succ) =
        (List.range n).map (x / 2).testBit := by
      apply List.map_congr_left
      exact fun _ _ => Nat.testBit_succ ..
    have low : (decide (x % 2 = 1)).toNat = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide
    rw [tail, ih, Nat.pow_succ', ← mod_div_digit, Nat.testBit_zero,
      low, ← Nat.mod_mul_right_mod x 2 (2^n), Nat.mod_add_div]

theorem takeBits_append_natToBits_mod (n x : Nat) (rest : List Bool) :
    takeBits n (natToBits n x ++ rest) = some (x % 2^n, rest) := by
  simp [takeBits, guard, List.take_left' (natToBits_length n x),
    List.drop_left' (natToBits_length n x), bitsToNat_natToBits]

theorem takeBits_append_natToBits {n x : Nat} (rest : List Bool) (hx : x < 2^n) :
    takeBits n (natToBits n x ++ rest) = some (x, rest) := by
  rw [takeBits_append_natToBits_mod, Nat.mod_eq_of_lt hx]

theorem natToBits_mod (n x : Nat) : natToBits n (x % 2^n) = natToBits n x := by
  apply List.map_congr_left
  intro i hi
  rw [Nat.testBit_mod_two_pow, decide_eq_true (List.mem_range.mp hi), Bool.true_and]

theorem natToBits_split (n m x : Nat) :
    natToBits (n + m) x = natToBits n x ++ natToBits m (x / 2^n) := by
  unfold natToBits
  rw [List.range_add, List.map_append, List.map_map, ← Nat.shiftRight_eq_div_pow]
  apply congrArg (_ ++ ·)
  apply List.map_congr_left
  exact fun _ _ => (Nat.testBit_shiftRight _).symm

theorem natToBits_join {n : Nat} (m : Nat) {x : Nat} (y : Nat) (hx : x < 2^n) :
    natToBits (n + m) (x + 2^n * y) = natToBits n x ++ natToBits m y := by
  rw [natToBits_split, ← natToBits_mod n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem bytesToBits_putLeU16 (v : UInt16) :
    bytesToBits (putLeU16 v) = natToBits 16 v.toNat := by
  rw [← leU16_lo_hi v, putLeU16_leU16, leU16_toNat, natToBits_join (n := 8) 8 _ (lo16 v).toNat_lt,
    natToBits_byte, natToBits_byte]
  exact bytesToBits_append [lo16 v] [hi16 v]

theorem bytesToBits_putLeU32 (v : UInt32) :
    bytesToBits (putLeU32 v) = natToBits 32 v.toNat := by
  rw [putLeU32, bytesToBits_append, bytesToBits_putLeU16, bytesToBits_putLeU16,
    ← natToBits_join (n := 16) 16 _ (lo32 v).toNat_lt, ← join32_toNat, join32_lo_hi]

namespace BitWriter

def Wf (w : BitWriter) : Prop :=
  w.out.Wf ∧ w.bitCount.toNat < 32 ∧ w.bitBuf.toNat < 2 ^ w.bitCount.toNat

def bits (w : BitWriter) : List Bool :=
  bytesToBits w.out.toList ++ natToBits w.bitCount.toNat w.bitBuf.toNat

theorem bits_of_aligned {w : BitWriter} (h : w.bitCount = 0) :
    w.bits = bytesToBits w.out.toList := by
  simp [bits, h, natToBits]

theorem empty_wf {out : LinBuf} (h : out.Wf) : (BitWriter.mk out 0 0).Wf :=
  ⟨h, show 0 < 32 by decide, show 0 < 2^0 by decide⟩

theorem init_spec {cap : UInt64} {w : BitWriter} (h : init cap = some w) :
    w.Wf ∧ w.bits = [] ∧ w.bitCount = 0 ∧ w.bitBuf = 0 := by
  unfold init at h
  split at h
  · contradiction
  · rename_i out he
    cases Option.some.inj h
    refine ⟨empty_wf (LinBuf.alloc_wf he), ?_, rfl, rfl⟩
    rw [bits_of_aligned rfl]
    change bytesToBits out.toList = []
    rw [LinBuf.alloc_toList he]
    rfl

theorem init_wf {cap : UInt64} {w : BitWriter} (h : init cap = some w) : w.Wf :=
  (init_spec h).1

theorem init_bits {cap : UInt64} {w : BitWriter} (h : init cap = some w) : w.bits = [] :=
  (init_spec h).2.1

theorem init_bitCount {cap : UInt64} {w : BitWriter} (h : init cap = some w) :
    w.bitCount = 0 := (init_spec h).2.2.1

theorem reserve_space {out dst : LinBuf} {n : UInt64} (h : out.reserve n = some dst) :
    dst.data.size + n.toNat ≤ dst.cap.toNat := by
  rw [LinBuf.reserve_data h]
  exact (LinBuf.reserve_spec h).2

theorem reserveWord_spec {out dst : LinBuf} {fast : Bool} (hw : out.Wf)
    (hs : fast = true → out.data.size + 4 ≤ out.cap.toNat)
    (h : reserveWord out fast = some dst) :
    dst.Wf ∧ dst.toList = out.toList ∧ dst.data.size + 4 ≤ dst.cap.toNat := by
  unfold reserveWord at h
  split at h
  · cases Option.some.inj h
    exact ⟨hw, rfl, hs (by assumption)⟩
  · exact ⟨LinBuf.reserve_wf h, LinBuf.reserve_toList h, reserve_space h⟩

theorem mask_value (v n : UInt64) (hn : n.toNat ≤ 32) :
    (v &&& ((1 <<< n) - 1)).toNat = v.toNat % 2^n.toNat := by
  have hn' : n.toNat < 64 := Nat.lt_of_le_of_lt hn (by decide)
  have he : ((1 : UInt64) <<< n).toNat = 2^n.toNat := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hn', Nat.shiftLeft_eq, UInt64.toNat_one,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) hn')]
  have hm : 1 ≤ (1 : UInt64) <<< n := by
    rw [UInt64.le_iff_toNat_le, he, UInt64.toNat_one]
    exact Nat.pow_pos (by decide)
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hm, he, UInt64.toNat_one,
    mask_mod]

/-- Disjoint fields form a radix pair. Both the shift and the addition of
widths fit, including a full-width field following 31 pending bits. -/
theorem pack_spec (x c v n : UInt64) (hc : c.toNat < 32) (hx : x.toNat < 2^c.toNat)
    (hn : n.toNat ≤ 32) :
    let word := x ||| ((v &&& ((1 <<< n) - 1)) <<< c)
    let total := c + n
    total.toNat < 64 ∧ word.toNat < 2^total.toNat ∧
      natToBits total.toNat word.toNat =
        natToBits c.toNat x.toNat ++ natToBits n.toNat v.toNat := by
  have ht : c.toNat + n.toNat < 64 := Nat.add_lt_add_of_lt_of_le hc hn
  have hv := Nat.mod_lt v.toNat (Nat.pow_pos (a := 2) (n := n.toNat) (by decide))
  have hs : 2^c.toNat * (v.toNat % 2^n.toNat) < 2^64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (by decide)))
      (by rw [← Nat.pow_add]; exact Nat.pow_lt_pow_of_lt (by decide) ht)
  dsimp only
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans ht (by decide)),
    UInt64.toNat_or, UInt64.toNat_shiftLeft, mask_value _ _ hn,
    Nat.mod_eq_of_lt (Nat.lt_trans hc (show 32 < 64 by decide)), Nat.shiftLeft_eq,
    Nat.mul_comm _ (2^c.toNat), Nat.mod_eq_of_lt hs, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm _ x.toNat]
  refine ⟨ht, ?_, ?_⟩
  · rw [Nat.pow_add, Nat.add_comm]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv)
  · rw [natToBits_join _ _ hx, natToBits_mod]

/-- Moving a low digit into the byte prefix preserves the entire stream.
Used for both the 32-bit store and the final byte stores. -/
theorem drain_spec {out dst : LinBuf} {word total k : UInt64}
    (hd : dst.Wf) (hk : k ≤ total) (hwidth : k.toNat < 64)
    (ht : total.toNat < 32 + k.toNat) (hx : word.toNat < 2^total.toNat)
    (he : bytesToBits dst.toList =
      bytesToBits out.toList ++ natToBits k.toNat word.toNat) :
    let w := BitWriter.mk dst (word >>> k) (total - k)
    w.Wf ∧ w.bits = bytesToBits out.toList ++ natToBits total.toNat word.toNat := by
  have le := UInt64.le_iff_toNat_le.mp hk
  simp only [Wf, bits, UInt64.toNat_sub_of_le _ _ hk, UInt64.toNat_shiftRight,
    Nat.mod_eq_of_lt hwidth, Nat.shiftRight_eq_div_pow]
  refine ⟨⟨hd, Nat.lt_of_add_lt_add_right (n := k.toNat) (by rw [Nat.sub_add_cancel le]; exact ht), ?_⟩, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel le]
    exact hx
  · rw [he, List.append_assoc, ← natToBits_split, Nat.add_sub_of_le le]

theorem writeField_spec {w w' : BitWriter} {val nbits : UInt64} {fast : Bool}
    (hw : w.Wf) (hn : nbits.toNat ≤ 32)
    (hs : fast = true → w.out.data.size + 4 ≤ w.out.cap.toNat)
    (h : w.writeField val nbits fast = some w') :
    w'.Wf ∧ w'.bits = w.bits ++ natToBits nbits.toNat val.toNat := by
  rcases w with ⟨out, x, c⟩
  let word := x ||| ((val &&& ((1 <<< nbits) - 1)) <<< c)
  let total := c + nbits
  obtain ⟨ht, hx, he⟩ := pack_spec x c val nbits hw.2.1 hw.2.2 hn
  change (if total < 32 then some ⟨out, word, total⟩ else
    match reserveWord out fast with
    | none => none
    | some dst => some ⟨dst.writeU32LE word.toUInt32, word >>> 32, total - 32⟩) = some w' at h
  simp only [bits, List.append_assoc, ← he]
  split at h
  · rename_i lt
    cases Option.some.inj h
    exact ⟨⟨hw.1, UInt64.lt_iff_toNat_lt.mp lt, hx⟩, rfl⟩
  · rename_i ge
    split at h
    · contradiction
    · rename_i dst hr
      cases Option.some.inj h
      obtain ⟨hd, hl, space⟩ := reserveWord_spec hw.1 hs hr
      apply drain_spec (LinBuf.writeU32LE_wf hd word.toUInt32) (UInt64.not_lt.mp ge)
        (by decide) ht hx
      rw [LinBuf.writeU32LE_toList _ _ space, hl, bytesToBits_append, bytesToBits_putLeU32,
        UInt64.toNat_toUInt32, natToBits_mod]
      <;> rfl

section Fields
variable {w w' : BitWriter} {val nbits : UInt64}

theorem writeBits_wf (hw : w.Wf) (hn : nbits.toNat ≤ 32)
    (h : w.writeBits val nbits = some w') : w'.Wf :=
  (writeField_spec (fast := false) hw hn (by intro h; contradiction) h).1

theorem writeBits_bits (hw : w.Wf) (hn : nbits.toNat ≤ 32)
    (h : w.writeBits val nbits = some w') :
    w'.bits = w.bits ++ natToBits nbits.toNat val.toNat :=
  (writeField_spec (fast := false) hw hn (by intro h; contradiction) h).2

/-- Pre-reservation makes the two operations identical, including capacity. -/
theorem writeBitsFast_eq_writeBits (w : BitWriter) (val nbits : UInt64)
    (hs : w.out.data.size + 4 ≤ w.out.cap.toNat) :
    w.writeBitsFast val nbits = w.writeBits val nbits := by
  have hr : w.out.reserve 4 = some w.out := by
    unfold LinBuf.reserve
    exact ite_eq_left hs
  cases w
  simp only [writeBitsFast, writeBits, writeField, reserveWord, Bool.false_eq_true,
    ite_true, ite_false, hr]

theorem writeBitsFast_wf (hw : w.Wf) (hn : nbits.toNat ≤ 32)
    (hs : w.out.data.size + 4 ≤ w.out.cap.toNat)
    (h : w.writeBitsFast val nbits = some w') : w'.Wf :=
  (writeField_spec (fast := true) hw hn (fun _ => hs) h).1

theorem writeBitsFast_bits (hw : w.Wf) (hn : nbits.toNat ≤ 32)
    (hs : w.out.data.size + 4 ≤ w.out.cap.toNat)
    (h : w.writeBitsFast val nbits = some w') :
    w'.bits = w.bits ++ natToBits nbits.toNat val.toNat :=
  (writeField_spec (fast := true) hw hn (fun _ => hs) h).2

end Fields

theorem flushOne_spec {w w' : BitWriter} (limit : Nat) (hl : 8 ≤ limit)
    (hw : w.Wf) (hc : w.bitCount.toNat < limit + 8) (h : w.flushOne = some w') :
    w'.Wf ∧ w'.bits = w.bits ∧ w'.bitCount.toNat < limit := by
  rcases w with ⟨out, x, c⟩
  simp only [flushOne] at h
  split at h
  · rename_i lt
    cases Option.some.inj h
    exact ⟨hw, rfl, Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp lt) hl⟩
  · rename_i ge
    have le := UInt64.not_lt.mp ge
    split at h
    · contradiction
    · rename_i dst hr
      cases Option.some.inj h
      have hd := drain_spec (out := out) (word := x)
        (LinBuf.push_wf (LinBuf.reserve_wf hr) x.toUInt8) le (by decide)
        (Nat.lt_trans hw.2.1 (by decide)) hw.2.2 (by
          rw [LinBuf.push_toList _ _ (reserve_space hr), LinBuf.reserve_toList hr,
            bytesToBits_append, ← natToBits_byte, UInt64.toNat_toUInt8, natToBits_mod]
          <;> rfl)
      refine ⟨hd.1, hd.2, ?_⟩
      change (c - 8).toNat < limit
      rw [UInt64.toNat_sub_of_le _ _ le]
      apply Nat.lt_of_add_lt_add_right (n := (8 : UInt64).toNat)
      rw [Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp le)]
      exact hc

theorem flushBytes_spec {w w' : BitWriter} (hw : w.Wf) (h : w.flushBytes = some w') :
    w'.Wf ∧ w'.bits = w.bits ∧ w'.bitCount.toNat < 8 := by
  unfold flushBytes at h
  split at h
  · contradiction
  · rename_i a ha
    obtain ⟨wa, ea, ca⟩ := flushOne_spec 24 (by decide) hw hw.2.1 ha
    split at h
    · contradiction
    · rename_i b hb
      obtain ⟨wb, eb, cb⟩ := flushOne_spec 16 (by decide) wa ca hb
      obtain ⟨wc, ec, cc⟩ := flushOne_spec 8 (by decide) wb cb h
      exact ⟨wc, ec.trans (eb.trans ea), cc⟩

theorem flushBytes_wf {w w' : BitWriter} (hw : w.Wf) (h : w.flushBytes = some w') :
    w'.Wf := (flushBytes_spec hw h).1

theorem flushBytes_bits {w w' : BitWriter} (hw : w.Wf) (h : w.flushBytes = some w') :
    w'.bits = w.bits := (flushBytes_spec hw h).2.1

theorem padding_size (n c : Nat) (hc : c < 8) :
    alignToByte (n * 8 + c) - (n * 8 + c) = if c = 0 then 0 else 8 - c := by
  rw [alignToByte, Nat.add_assoc, Nat.mul_comm n, Nat.mul_add_div (by decide),
    Nat.add_mul, Nat.mul_comm n, Nat.add_sub_add_left]
  split
  · subst c; rfl
  · rename_i hn
    have e : (c + 7) / 8 = 1 :=
      Nat.div_eq_of_lt_le (Nat.add_le_add_right (Nat.pos_of_ne_zero hn) 7)
        (Nat.lt_trans (Nat.add_lt_add_right hc 7) (by decide))
    rw [e]

theorem pad_low_byte {c x : Nat} (hc : c < 8) (hx : x < 2^c) :
    natToBits 8 x = natToBits c x ++ List.replicate (8 - c) false := by
  have hz : natToBits (8 - c) 0 = List.replicate (8 - c) false := by
    rw [← List.length_range (n := 8 - c), ← List.map_const']
    rw [List.length_range]
    apply List.map_congr_left
    intro i _
    simp
  have he := natToBits_split c (8 - c) x
  rw [Nat.add_sub_of_le (Nat.le_of_lt hc), Nat.div_eq_of_lt hx, hz] at he
  exact he

theorem alignByte_spec {w w' : BitWriter} (hw : w.Wf) (h : w.alignByte = some w') :
    w'.Wf ∧ w'.bitCount = 0 ∧ w'.bitBuf = 0 ∧
      w'.bits = w.bits ++ List.replicate (alignToByte w.bits.length - w.bits.length) false := by
  unfold alignByte at h
  split at h
  · contradiction
  · rename_i out x c hf
    obtain ⟨ha, he, hc⟩ := flushBytes_spec hw hf
    rw [← he]
    simp only [bits, List.length_append, bytesToBits_length, natToBits_length,
      padding_size _ _ hc]
    split at h
    · rename_i hz
      cases Option.some.inj h
      refine ⟨empty_wf ha.1, rfl, rfl, ?_⟩
      simp [hz, natToBits]
    · rename_i hn
      have hn' : c.toNat ≠ 0 := fun e => hn (UInt64.toNat_inj.mp e)
      split at h
      · contradiction
      · rename_i dst hr
        cases Option.some.inj h
        refine ⟨empty_wf (LinBuf.push_wf (LinBuf.reserve_wf hr) _), rfl, rfl, ?_⟩
        simp only [LinBuf.push_toList _ _ (reserve_space hr), LinBuf.reserve_toList hr,
          bytesToBits_append, ← natToBits_byte, UInt64.toNat_toUInt8, natToBits_mod,
          pad_low_byte hc ha.2.2, ite_eq_right hn', List.append_assoc]
        simp [natToBits]

theorem alignByte_wf {w w' : BitWriter} (hw : w.Wf) (h : w.alignByte = some w') :
    w'.Wf := (alignByte_spec hw h).1

theorem alignByte_bits {w w' : BitWriter} (hw : w.Wf) (h : w.alignByte = some w') :
    w'.bits = w.bits ++ List.replicate (alignToByte w.bits.length - w.bits.length) false :=
  (alignByte_spec hw h).2.2.2

theorem finish_spec {w : BitWriter} {out : LinBuf} (hw : w.Wf) (h : w.finish = some out) :
    out.Wf ∧ bytesToBits out.toList =
      w.bits ++ List.replicate (alignToByte w.bits.length - w.bits.length) false := by
  unfold finish at h
  split at h
  · contradiction
  · rename_i dst x c he
    cases Option.some.inj h
    obtain ⟨hd, hz, _, hb⟩ := alignByte_spec hw he
    rw [bits_of_aligned hz] at hb
    exact ⟨hd.1, hb⟩

theorem finish_wf {w : BitWriter} {out : LinBuf} (hw : w.Wf) (h : w.finish = some out) :
    out.Wf := (finish_spec hw h).1

theorem finish_bits {w : BitWriter} {out : LinBuf} (hw : w.Wf) (h : w.finish = some out) :
    bytesToBits out.toList =
      w.bits ++ List.replicate (alignToByte w.bits.length - w.bits.length) false :=
  (finish_spec hw h).2

/-- Read the last field from the actual bytes, starting at the previous
stream length. The reader leaves exactly the final padding. -/
theorem takeBits_of_finish {w w' : BitWriter} {val nbits : UInt64} {out : LinBuf}
    (hw : w.Wf) (hn : nbits.toNat ≤ 32)
    (h : w.writeBits val nbits = some w') (hf : w'.finish = some out) :
    takeBits nbits.toNat ((bytesToBits out.toList).drop w.bits.length) =
      some (val.toNat % 2^nbits.toNat,
        List.replicate (alignToByte w'.bits.length - w'.bits.length) false) := by
  rw [finish_bits (writeBits_wf hw hn h) hf, writeBits_bits hw hn h,
    List.append_assoc, List.drop_left, takeBits_append_natToBits_mod]

/-! Aligned writes. Success witnesses alignment on entry and exit. -/

structure Appended (w w' : BitWriter) (bs : List UInt8) : Prop where
  aligned : w.bitCount = 0
  wf : w'.Wf
  count : w'.bitCount = 0
  buf : w'.bitBuf = 0
  toList : w'.out.toList = w.out.toList ++ bs

theorem Appended.bits {w w' : BitWriter} {bs : List UInt8} (h : Appended w w' bs) :
    w'.bits = w.bits ++ bytesToBits bs := by
  rw [bits_of_aligned h.count, bits_of_aligned h.aligned, h.toList, bytesToBits_append]

theorem reserveAligned_spec {w : BitWriter} {n : UInt64} {dst : LinBuf}
    (h : w.reserveAligned n = some dst) :
    w.bitCount = 0 ∧ dst.Wf ∧ dst.toList = w.out.toList ∧
      dst.data.size + n.toNat ≤ dst.cap.toNat := by
  rcases w with ⟨out, x, c⟩
  simp only [reserveAligned, LinBuf.freeThen_eq] at h
  split at h
  · exact ⟨by assumption, LinBuf.reserve_wf h, LinBuf.reserve_toList h,
      reserve_space h⟩
  · contradiction

section Aligned
variable {w w' : BitWriter}

theorem writeByte_spec {b : UInt8} (h : w.writeByte b = some w') : Appended w w' [b] := by
  unfold writeByte at h
  split at h
  · contradiction
  · rename_i dst hr
    cases Option.some.inj h
    obtain ⟨hz, hd, he, hs⟩ := reserveAligned_spec hr
    refine ⟨hz, empty_wf (LinBuf.push_wf hd _), rfl, rfl, ?_⟩
    exact (LinBuf.push_toList dst b hs).trans (congrArg (· ++ [b]) he)

theorem writeByte_bits {b : UInt8} (h : w.writeByte b = some w') :
    w'.bits = w.bits ++ natToBits 8 b.toNat := by
  rw [natToBits_byte]
  exact (writeByte_spec h).bits

theorem writeU16LE_spec {v : UInt16} (h : w.writeU16LE v = some w') :
    Appended w w' (putLeU16 v) := by
  unfold writeU16LE at h
  split at h
  · contradiction
  · rename_i dst hr
    cases Option.some.inj h
    obtain ⟨hz, hd, he, hs⟩ := reserveAligned_spec hr
    refine ⟨hz, empty_wf (LinBuf.writeU16LE_wf hd _), rfl, rfl, ?_⟩
    exact (LinBuf.writeU16LE_toList v hs).trans (congrArg (· ++ putLeU16 v) he)

theorem writeU16LE_toList {v : UInt16} (h : w.writeU16LE v = some w') :
    w'.out.toList = w.out.toList ++ putLeU16 v := (writeU16LE_spec h).toList

theorem writeU16LE_bits {v : UInt16} (h : w.writeU16LE v = some w') :
    w'.bits = w.bits ++ natToBits 16 v.toNat := by
  rw [← bytesToBits_putLeU16]
  exact (writeU16LE_spec h).bits

theorem writeU32LE_spec {v : UInt32} (h : w.writeU32LE v = some w') :
    Appended w w' (putLeU32 v) := by
  unfold writeU32LE at h
  split at h
  · contradiction
  · rename_i dst hr
    cases Option.some.inj h
    obtain ⟨hz, hd, he, hs⟩ := reserveAligned_spec hr
    refine ⟨hz, empty_wf (LinBuf.writeU32LE_wf hd _), rfl, rfl, ?_⟩
    exact (LinBuf.writeU32LE_toList dst v hs).trans (congrArg (· ++ putLeU32 v) he)

theorem writeU32LE_toList {v : UInt32} (h : w.writeU32LE v = some w') :
    w'.out.toList = w.out.toList ++ putLeU32 v := (writeU32LE_spec h).toList

theorem writeU32LE_bits {v : UInt32} (h : w.writeU32LE v = some w') :
    w'.bits = w.bits ++ natToBits 32 v.toNat := by
  rw [← bytesToBits_putLeU32]
  exact (writeU32LE_spec h).bits

theorem swap16_eq (v : UInt16) : swap16 v = leU16 (hi16 v) (lo16 v) := by
  have hh : (v >>> 8).toUInt8 = hi16 v := by
    apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hl : v.toUInt8 = lo16 v := rfl
  apply UInt16.toNat_inj.mp
  rw [swap16, hh, hl, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16,
    UInt8.toNat_toUInt16, Nat.shiftLeft_eq, leU16_toNat]
  change (hi16 v).toNat ||| ((lo16 v).toNat * 2^8 % 2^16) = _
  have lt : 2^8 * (lo16 v).toNat < 2^16 :=
    Nat.mul_lt_mul_of_pos_left (lo16 v).toNat_lt (by decide : 0 < 2^8)
  rw [Nat.mul_comm, Nat.mod_eq_of_lt lt, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (hi16 v).toNat_lt, Nat.add_comm]

theorem swap32_eq (v : UInt32) :
    swap32 v = join32 (swap16 (hi32 v)) (swap16 (lo32 v)) := by
  have hh : (v >>> 16).toUInt16 = hi32 v := by
    apply UInt16.toNat_inj.mp
    rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hl : v.toUInt16 = lo32 v := rfl
  apply UInt32.toNat_inj.mp
  rw [swap32, hh, hl, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32,
    UInt16.toNat_toUInt32, Nat.shiftLeft_eq, join32_toNat]
  change (swap16 (hi32 v)).toNat ||| ((swap16 (lo32 v)).toNat * 2^16 % 2^32) = _
  have lt : 2^16 * (swap16 (lo32 v)).toNat < 2^32 :=
    Nat.mul_lt_mul_of_pos_left (swap16 (lo32 v)).toNat_lt (by decide : 0 < 2^16)
  rw [Nat.mul_comm, Nat.mod_eq_of_lt lt, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (swap16 (hi32 v)).toNat_lt, Nat.add_comm]

theorem swap32_bytes (v : UInt32) : putLeU32 (swap32 v) = (putLeU32 v).reverse := by
  simp [swap32_eq, swap16_eq, putLeU32, putLeU16]

theorem writeU32BE_spec {v : UInt32} (h : w.writeU32BE v = some w') :
    Appended w w' (putLeU32 v).reverse := by
  rw [← swap32_bytes]
  exact writeU32LE_spec h

theorem writeU32BE_toList {v : UInt32} (h : w.writeU32BE v = some w') :
    w'.out.toList = w.out.toList ++ (putLeU32 v).reverse := (writeU32BE_spec h).toList

theorem wordLE_putLeU32 (v : UInt32) :
    wordLE (putLeU32 v)[0] (putLeU32 v)[1] (putLeU32 v)[2] (putLeU32 v)[3] = v := by
  refine Eq.trans ?_ (leU32_putLeU32 v)
  unfold wordLE leU32 join32
  rw [leU16_toNat, leU16_toNat, Nat.mul_add 256, ← Nat.mul_assoc, ← Nat.add_assoc]

private theorem extract_bytes (b : ByteArray) (i n : Nat) (h : i + n ≤ b.size) :
    (b.extract i (i+n)).toList = (b.toList.drop i).take n := by
  have loop (xs acc : Array UInt8) (j k : Nat) (hk : j + k ≤ xs.size) :
      (Array.extract.loop xs k j acc).toList = acc.toList ++ (xs.toList.drop j).take k := by
    induction k generalizing j acc with
    | zero => rw [Array.extract_loop_zero, List.take_zero, List.append_nil]
    | succ k ih =>
      have lt : j < xs.size := by omega
      rw [Array.extract_loop_succ lt, ih _ _ (by omega), Array.toList_push,
        List.append_assoc, List.drop_eq_getElem_cons (by simpa using lt : j < xs.toList.length),
        List.take_succ_cons, Array.getElem_toList]
      rfl
  rw [toList_eq, ByteArray.data_extract, toList_eq b]
  unfold Array.extract
  change (Array.extract.loop b.data (min (i+n) b.data.size - i) i _).toList = _
  rw [ByteArray.size_data, Nat.min_eq_left h, Nat.add_sub_cancel_left,
    loop _ _ _ _ (by rw [ByteArray.size_data]; exact h)]
  rfl

theorem writeRoSlice_spec {src : RoBytes} {off len : UInt64}
    (h : w.writeRoSlice src off len = some w') :
    Appended w w' ((src.toList.drop off.toNat).take len.toNat) ∧
      off.toNat + len.toNat ≤ src.data.size := by
  unfold writeRoSlice at h
  split at h
  · rename_i ho
    split at h
    · rename_i hl
      have hs : off.toNat + len.toNat ≤ src.data.size := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ ho] at hl
        apply Nat.le_trans (Nat.add_le_of_le_sub' (UInt64.le_iff_toNat_le.mp ho) hl)
        rw [RoBytes.len, UInt64.toNat_ofNat']
        exact Nat.mod_le ..
      split at h
      · contradiction
      · rename_i dst hr
        cases Option.some.inj h
        obtain ⟨hz, hd, he, space⟩ := reserveAligned_spec hr
        refine ⟨⟨hz, empty_wf (LinBuf.copyFromRo_wf hd _ _ _), rfl, rfl, ?_⟩, hs⟩
        rw [← he]
        simp only [LinBuf.copyFromRo, hs, space, and_self, ite_true, LinBuf.toList,
          toList_append, extract_bytes _ _ _ hs, RoBytes.toList]
    · contradiction
  · contradiction

theorem writeRoSlice_toList {src : RoBytes} {off len : UInt64}
    (h : w.writeRoSlice src off len = some w') :
    w'.out.toList = w.out.toList ++ (src.toList.drop off.toNat).take len.toNat :=
  (writeRoSlice_spec h).1.toList

end Aligned

/-! Stored blocks. The reader keeps the existing output history and
returns the exact suffix, including any subsequent DEFLATE blocks. -/

theorem readStoredBytes_append (raw rev : List UInt8) (rest : List Bool) :
    readStoredBytes raw.length rev (bytesToBits raw ++ rest) =
      some (rev.reverse ++ raw, rest) := by
  induction raw generalizing rev with
  | nil => simp [readStoredBytes, bytesToBits]
  | cons b bs ih =>
    rw [List.length_cons, readStoredBytes, show b :: bs = [b] ++ bs from rfl,
      bytesToBits_append, ← natToBits_byte, List.append_assoc,
      takeBits_append_natToBits (n := 8) _ b.toNat_lt]
    simp [ih]

theorem storedBlock_append (pos : Nat) (history raw : List UInt8) (rest : List Bool)
    (len : UInt16) (hlen : raw.length = len.toNat) :
    storedBlock pos history
      (List.replicate (alignToByte pos - pos) false ++
        (natToBits 16 len.toNat ++ (natToBits 16 (len ^^^ 0xffff).toNat ++
          (bytesToBits raw ++ rest)))) = some (history ++ raw, rest) := by
  have inv : len.toNat ^^^ (len ^^^ 0xffff).toNat = 0xffff := by
    rw [UInt16.toNat_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    <;> rfl
  have hr := readStoredBytes_append raw [] rest
  rw [hlen] at hr
  rw [storedBlock, List.drop_left' List.length_replicate,
    takeBits_append_natToBits (n := 16) _ len.toNat_lt]
  simp only [Option.bind_eq_bind, Option.bind_some, takeBits_append_natToBits
    (n := 16) _ (len ^^^ 0xffff).toNat_lt, guard, inv, ite_true, hr]
  <;> rfl

/-- A three-bit header packs BFINAL in the low bit and BTYPE=00 above it.
Read both fields from the actual output, then run the specification's
stored-block reader at the absolute position just after the header. -/
theorem decodeStoredBlock_of_writeStored
    {w header aligned size inv result : BitWriter} {last off len : UInt64} {src : RoBytes}
    (hw : w.Wf) (hlast : last.toNat < 2) (hlen : len.toNat < 2^16)
    (hh : w.writeBits last 3 = some header)
    (ha : header.alignByte = some aligned)
    (hs : aligned.writeU16LE len.toUInt16 = some size)
    (hi : size.writeU16LE (len.toUInt16 ^^^ 0xffff) = some inv)
    (hr : inv.writeRoSlice src off len = some result)
    (history : List UInt8) (rest : List Bool) :
    (do
      let (flag, bs) ← takeBits 1 ((result.bits ++ rest).drop w.bits.length)
      let (kind, bs) ← takeBits 2 bs
      guard (kind = 0)
      let (out, tail) ← storedBlock (w.bits.length + 3) history bs
      return (flag, out, tail)) =
      some (last.toNat, history ++ (src.toList.drop off.toNat).take len.toNat, rest) := by
  obtain ⟨app, bound⟩ := writeRoSlice_spec hr
  have rawLen : ((src.toList.drop off.toNat).take len.toNat).length = len.toUInt16.toNat := by
    rw [List.length_take, List.length_drop, RoBytes.toList, toList_size,
      Nat.min_eq_left (Nat.le_sub_of_add_le' bound), UInt64.toNat_toUInt16, Nat.mod_eq_of_lt hlen]
  have hw' := writeBits_wf hw (by decide : (3 : UInt64).toNat ≤ 32) hh
  have hb : header.bits = w.bits ++ natToBits 3 last.toNat :=
    writeBits_bits hw (by decide : (3 : UInt64).toNat ≤ 32) hh
  have hp : header.bits.length = w.bits.length + 3 := by
    rw [hb, List.length_append, natToBits_length]
  have ht : natToBits 3 last.toNat = natToBits 1 last.toNat ++ natToBits 2 0 := by
    rw [natToBits_split 1 2, Nat.div_eq_of_lt hlast]
  rw [app.bits, writeU16LE_bits hi, writeU16LE_bits hs, alignByte_bits hw' ha, hp, hb, ht]
  simp only [List.append_assoc, List.drop_left,
    takeBits_append_natToBits (n := 1) _ hlast, Option.bind_eq_bind, Option.bind_some,
    takeBits_append_natToBits (n := 2) _ (by decide : 0 < 2^2), guard, ite_true,
    storedBlock_append _ _ _ _ _ rawLen]
  <;> rfl

end BitWriter
end LambekZip
