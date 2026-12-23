import LambekZip.Huffman
import LambekZip.HuffmanEnc

/-! Reusable DEFLATE decoding tables. The low byte of a step is itself the
shift operand (UInt64 shifts reduce the count modulo 64). A total of 128
always transfers control to the canonical decoder, even for an empty tree. -/

namespace LambekZip
open LambekStd

def STEP_NUMBER : UInt8 := 128
def STEP_AWAY : UInt16 := 128
def STEP_SHORT : UInt64 := 32
def STEP_MIN_DIST : UInt16 := 32
def BACK_OFF : UInt64 := 4096
def DIST_OFF : UInt64 := 610

@[inline] def mkStep (low base : UInt16) (before count run : UInt8) : UInt64 :=
  before.toUInt64 + (count.toUInt64 <<< 8) + (run.toUInt64 <<< 16) +
    (base.toUInt64 <<< 32) + (low.toUInt64 <<< 48)

@[inline] def stepLow (s : UInt64) := (s >>> 48).toUInt16
@[inline] def stepBase (s : UInt64) := (s >>> 32) &&& 65535
@[inline] def stepRun (s : UInt64) := (s >>> 16) &&& 255
@[inline] def stepCount (s : UInt64) := (s >>> 8) &&& 255
@[inline] def stepBefore (s : UInt64) := s &&& 255
@[inline] def stepNumber (s word : UInt64) := stepBase s + ((word >>> s) &&& (s >>> 48))
@[inline] def mkLiteralStep (low : UInt16) (count : UInt8) := mkStep low STEP_AWAY 63 count 0

private theorem packed (l d : UInt16) (b c r : UInt8) :
    (mkStep l d b c r).toNat = b.toNat + c.toNat * 256 + r.toNat * 65536 +
      d.toNat * 4294967296 + l.toNat * 281474976710656 := by
  simp only [mkStep, UInt64.toNat_add, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq,
    UInt8.toNat_toUInt64, UInt16.toNat_toUInt64, Nat.reduceMod, Nat.reducePow, UInt64.reduceToNat]
  have := b.toNat_lt; have := c.toNat_lt; have := r.toNat_lt
  have := d.toNat_lt; have := l.toNat_lt
  omega

variable (l d : UInt16) (b c r : UInt8)

private theorem highStep : (mkStep l d b c r >>> 48).toNat = l.toNat := by
  rw [UInt64.toNat_shiftRight, packed, Nat.shiftRight_eq_div_pow]
  change _ / 281474976710656 = _
  have := b.toNat_lt; have := c.toNat_lt; have := r.toNat_lt
  have := d.toNat_lt; have := l.toNat_lt
  omega

@[simp] theorem stepLow_mkStep : stepLow (mkStep l d b c r) = l := by
  apply UInt16.toNat_inj.mp
  rw [stepLow, UInt64.toNat_toUInt16, highStep, Nat.mod_eq_of_lt l.toNat_lt]

@[simp] theorem stepBase_mkStep : stepBase (mkStep l d b c r) = d.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [stepBase, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    packed, UInt16.toNat_toUInt64]
  change _ / 4294967296 &&& (2^16-1) = _
  rw [lowMask]
  have := b.toNat_lt; have := c.toNat_lt; have := r.toNat_lt
  have := d.toNat_lt; have := l.toNat_lt
  omega

@[simp] theorem stepRun_mkStep : stepRun (mkStep l d b c r) = r.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [stepRun, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    packed, UInt8.toNat_toUInt64]
  change _ / 65536 &&& (2^8-1) = _
  rw [lowMask]
  have := b.toNat_lt; have := c.toNat_lt; have := r.toNat_lt
  have := d.toNat_lt; have := l.toNat_lt
  omega

@[simp] theorem stepCount_mkStep : stepCount (mkStep l d b c r) = c.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [stepCount, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    packed, UInt8.toNat_toUInt64]
  change _ / 256 &&& (2^8-1) = _
  rw [lowMask]
  have := b.toNat_lt; have := c.toNat_lt; have := r.toNat_lt
  have := d.toNat_lt; have := l.toNat_lt
  omega

@[simp] theorem stepBefore_mkStep : stepBefore (mkStep l d b c r) = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [stepBefore, UInt64.toNat_and, packed, UInt8.toNat_toUInt64]
  change _ &&& (2^8-1) = _
  rw [lowMask]
  have := b.toNat_lt; have := c.toNat_lt; have := r.toNat_lt
  have := d.toNat_lt; have := l.toNat_lt
  omega

theorem stepNumber_mkStep (w : UInt64) (hb : b.toNat < 64) :
    (stepNumber (mkStep l d b c r) w).toNat =
      d.toNat + (w.toNat / 2^b.toNat &&& l.toNat) := by
  rw [stepNumber, stepBase_mkStep, UInt64.toNat_add, UInt16.toNat_toUInt64,
    UInt64.toNat_and, highStep, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    packed, show (b.toNat + c.toNat * 256 + r.toNat * 65536 + d.toNat * 4294967296 +
      l.toNat * 281474976710656) % 64 = b.toNat by omega, Nat.mod_eq_of_lt]
  have := @Nat.and_le_right (w.toNat / 2^b.toNat) l.toNat
  have := l.toNat_lt; have := d.toNat_lt
  omega

theorem stepNumber_mkLiteralStep (w : UInt64) :
    stepNumber (mkLiteralStep l c) w = 128 ∨ stepNumber (mkLiteralStep l c) w = 129 := by
  have h := stepNumber_mkStep l STEP_AWAY 63 c 0 w (by decide)
  have := @Nat.and_le_left (w.toNat / 2^63) l.toNat
  change (stepNumber (mkLiteralStep l c) w).toNat = 128 + (w.toNat / 2^63 &&& l.toNat) at h
  simp only [← UInt64.toNat_inj, UInt64.reduceToNat]
  have := w.toNat_lt
  omega

/-- EOB occurs once per block. Bound the main table by both the remaining
input and one bit beyond EOB. A missing EOB is rejected by buildCode. -/
@[inline] def dynamicMost (remIn eob : UInt64) : UInt64 :=
  let limit := if remIn < 500 then 9 else if remIn < 1500 then 10 else
    if remIn < 4000 then 11 else (12 : UInt64)
  if eob ≤ 1 then 2 else if eob < limit then eob+1 else limit

-- The back mask is the main mask shifted right by two. Width zero
-- leaves just the escape entry for the canonical decoder.
@[inline] def backMost (most : UInt64) := if most < 2 then 0 else most-2

theorem backMost_nat (most : UInt64) : (backMost most).toNat = most.toNat - 2 := by
  unfold backMost
  split
  · rename_i h
    exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt (show most.toNat < 2 from h))).symm
  · rename_i h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h)

private def initWords (t : LinBuf) (n : UInt64) : LinBuf :=
  if n = 0 then t else initWords (t.writeU64LE 0x8080808080808080) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def initTotals5120 (t : LinBuf) := initWords t 640

local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _
local instance : LawfulBEq Nat where
  rfl := Nat.beq_refl _
  eq_of_beq := Nat.eq_of_beq_eq_true

/- Code records start at 0 and 610. Each has first[17], firstCode[17],
sorted[capacity], words[capacity]. The spare cells 708..723 serve first
as a histogram and then as per-width insertion ranks. After both codes
are built, the entire tail 708..767 is available to the main table. -/
@[inline] def codeCapacity (base : UInt64) : UInt64 := if base = 0 then 288 else 32
@[inline] def firstAt (a : LinU16Buf) (base width : UInt64) :=
  (a.get (base + width)).toUInt64
@[inline] def firstCodeAt (a : LinU16Buf) (base width : UInt64) :=
  (a.get (base + 17 + width)).toUInt64
@[inline] def symbolAt (a : LinU16Buf) (base i : UInt64) :=
  (a.get (base + 34 + i)).toUInt64
@[inline] def codeWordAt (a : LinU16Buf) (base i : UInt64) :=
  (a.get (base + 34 + codeCapacity base + i)).toUInt64

private def zeroRanks (a : LinU16Buf) (n : UInt64) : LinU16Buf :=
  if n = 0 then a else zeroRanks (a.set (707+n) 0) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def countWidths (lens a : LinU16Buf) (off n : UInt64) :
    LinU16Buf × LinU16Buf × Bool :=
  if n = 0 then (lens,a,true) else
  let w := (lens.get off).toUInt64
  if 15 < w then (lens,a,false) else
  let i := 708+w
  countWidths lens (a.set i (a.get i + 1)) (off+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

private def indexWidths (a : LinU16Buf) (base w start code : UInt64) :
    LinU16Buf × UInt64 × UInt64 :=
  let a := (a.set (base+w) start.toUInt16).set (base+17+w) code.toUInt16
  if w < 16 then
    let k := if w = 0 then 0 else (a.get (708+w)).toUInt64
    indexWidths (a.set (708+w) 0) base (w+1) (start+k) ((code+k)*2)
  else (a,start,code)
termination_by 16 - w.toNat
decreasing_by
  have h : w.toNat < 16 := (by assumption : w < 16)
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

private def scatterCodes (lens a : LinU16Buf) (base off n sym : UInt64) :
    LinU16Buf × LinU16Buf :=
  if n = 0 then (lens,a) else
  let w := (lens.get off).toUInt64
  if w = 0 then scatterCodes lens a base (off+1) (n-1) (sym+1) else
  let rank := a.get (708+w)
  let i := firstAt a base w + rank.toUInt64
  let x := firstCodeAt a base w + rank.toUInt64
  let rev := BitOps.bitReverse w.toUInt32 x.toUInt32
  let a := (a.set (708+w) (rank+1)).set (base+34+i) sym.toUInt16
  scatterCodes lens (a.set (base+34+codeCapacity base+i) rev.toUInt16) base (off+1) (n-1) (sym+1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- Keep Mono from returning the already destructured countWidths tuple.
@[noinline] private def rejectCode (lens a : LinU16Buf) := (lens,a,false)

/-- At base 0, strict selects the code-length alphabet, otherwise require EOB.
The distance alphabet uses base 610. The untruncated level-16 frontier is
twice the Kraft sum. Its stored UInt16 residue is never used for lookup. -/
def buildCode (lens a : LinU16Buf) (base off n : UInt64) (strict : Bool) :
    LinU16Buf × LinU16Buf × Bool :=
  let (lens,a,ok) := countWidths lens (zeroRanks a 16) off n
  if ok then
    let ones := a.get 709
    let (a,used,limit) := indexWidths a base 0 0 0
    if (limit = 65536 || (!strict && (used = 0 || (used = 1 && ones = 1)))) &&
        (strict || base != 0 || (256 < n && lens.get (off+256) != 0)) then
      let (lens,a) := scatterCodes lens a base off n 0
      (lens,a,true)
    else (lens,a,false)
  else rejectCode lens a

@[inline] def packFound (sym width : UInt64) := (sym <<< 8) + width

private def findWidth (a : LinU16Buf) (base rev count w : UInt64) : LinU16Buf × UInt64 :=
  if w < 16 then
    if count < w then (a,0) else
    let x := rev >>> (15-w)
    let first := firstAt a base w
    let k := x - firstCodeAt a base w
    if k < firstAt a base (w+1) - first then (a,packFound (symbolAt a base (first+k)) w)
    else findWidth a base rev count (w+1)
  else (a,0)
termination_by 16 - w.toNat
decreasing_by
  have h : w.toNat < 16 := (by assumption : w < 16)
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Linear form for the block decoder. Low byte is the length, zero means miss. -/
def codeFindInto (a : LinU16Buf) (base bb count : UInt64) :=
  findWidth a base (BitOps.bitReverse 15 bb.toUInt32).toUInt64 count 1

theorem codeFindInto_fst (a : LinU16Buf) (base bb count : UInt64) :
    (codeFindInto a base bb count).1 = a := by
  unfold codeFindInto
  generalize (1 : UInt64) = w
  fun_induction findWidth <;> first | rfl | assumption

/-- Last-use form. -/
def codeFind (a : LinU16Buf) (base bb count : UInt64) : UInt64 :=
  let (a,result) := codeFindInto a base bb count
  a.freeThen result

namespace StepProof

def read16 (a : LinU16Buf) (i : Nat) := (a.data[i]?.getD 0).toNat
theorem read_get (a : LinU16Buf) (i : UInt64) : (a.get i).toNat = read16 a i.toNat := rfl
@[simp] theorem size_set (a : LinU16Buf) (i : UInt64) (v : UInt16) :
    (a.set i v).data.size = a.data.size := by simp [LinU16Buf.set]

theorem read_set {a : LinU16Buf} {i : UInt64} {v : UInt16} (hi : i.toNat < a.data.size)
    (j : Nat) : read16 (a.set i v) j = if j = i.toNat then v.toNat else read16 a j := by
  by_cases e : j = i.toNat
  · subst j; simp [read16,LinU16Buf.set,hi]
  · simp only [read16,LinU16Buf.set,Array.getElem?_setIfInBounds_ne (Ne.symm e),ite_eq_right e]

def Frame (a z : LinU16Buf) (base : Nat) :=
  z.data.size = a.data.size ∧ ∀ j, j < base → read16 z j = read16 a j

theorem Frame.refl (a n) : Frame a a n := ⟨rfl,fun _ _ => rfl⟩
theorem Frame.trans {a z u n} (h : Frame a z n) (k : Frame z u n) : Frame a u n :=
  ⟨k.1.trans h.1,fun j hj => (k.2 j hj).trans (h.2 j hj)⟩
theorem Frame.set {a z n} (h : Frame a z n) {i : UInt64} {v : UInt16}
    (hi : n ≤ i.toNat) : Frame a (z.set i v) n := by
  refine ⟨by rw [size_set,h.1],fun j hj => ?_⟩
  rw [← h.2 j hj]
  simp only [read16, LinU16Buf.set, Array.getElem?_setIfInBounds_ne (by omega : i.toNat ≠ j)]

theorem zero_ok {a : LinU16Buf} (sz : 768 ≤ a.data.size) (n : UInt64) (hn : n.toNat ≤ 16) :
    Frame a (zeroRanks a n) 708 ∧ ∀ j, read16 (zeroRanks a n) (708+j) =
      if j < n.toNat then 0 else read16 a (708+j) := by
  rw [zeroRanks]
  split
  · rename_i h; subst n; exact ⟨.refl ..,fun _ => by simp⟩
  rename_i h
  have hp := pred64_nat h
  have e : (707+n).toNat = 707+n.toNat := by simp only [UInt64.toNat_add,UInt64.reduceToNat]; omega
  obtain ⟨f,g⟩ := zero_ok (a := a.set (707+n) 0) (by simpa) (n-1) (by omega)
  refine ⟨((Frame.refl ..).set (i := 707+n) (by omega)).trans f,fun j => ?_⟩
  rw [g,read_set (by omega),UInt16.toNat_zero]
  split <;> split <;> first | rfl | omega | split <;> first | rfl | omega
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def Bounded (xs : List Nat) := ∀ j ∈ xs, j ≤ 15

theorem count_ok {lens a : LinU16Buf} {off n : UInt64} {xs ys : List Nat}
    (hw : Widths lens off.toNat ys) (hn : n.toNat = ys.length)
    (sz : 768 ≤ a.data.size) (le : xs.length + ys.length ≤ 288)
    (init : ∀ j, j ≤ 15 → read16 a (708+j) = xs.count j) :
    let (l,z,ok) := countWidths lens a off n
    l = lens ∧ Frame a z 708 ∧ (ok = true ↔ Bounded ys) ∧
    (ok = true → ∀ j, j ≤ 15 → read16 z (708+j) = (xs++ys).count j) := by
  induction ys generalizing a off n xs with
  | nil =>
    have e : n = 0 := UInt64.toNat_inj.mp hn
    rw [countWidths,ite_eq_left e]
    exact ⟨rfl,.refl ..,by simp [Bounded],by simpa⟩
  | cons y ys ih =>
    rw [List.length_cons] at hn le
    have ne : n ≠ 0 := fun h => by subst n; exact Nat.zero_ne_add_one _ hn
    have hn' := pred64_nat ne
    have h := hw.1
    rw [List.length_cons] at h
    obtain ⟨get,tail⟩ := widths_cons hw
    rw [UInt64.ofNat_toNat] at get
    have step : (off+1).toNat = off.toNat+1 := by rw [UInt64.toNat_add,UInt64.toNat_one];omega
    rw [← step] at tail
    let w := (lens.get off).toUInt64
    have ew : w.toNat = y := get
    rw [countWidths,ite_eq_right ne]
    dsimp only
    split
    · rename_i gt
      have hy : 15 < w.toNat := gt
      exact ⟨rfl,.refl ..,by simp [Bounded, show ¬ y ≤ 15 by omega],by simp⟩
    rename_i ng
    have hy : w.toNat ≤ 15 := UInt64.not_lt.mp ng
    let i := 708+w
    have ei : i.toNat = 708+y := by unfold i; simp only [UInt64.toNat_add,UInt64.reduceToNat];omega
    have ct : ∀ j, j ≤ 15 → read16 (a.set i (a.get i + 1)) (708+j) = (xs++[y]).count j := by
      intro j hj
      rw [read_set (by omega),ei,UInt16.toNat_add,UInt16.toNat_one,read_get,ei,
        init y (by omega),init j hj,List.count_append,List.count_singleton]
      have : xs.count y ≤ xs.length := List.count_le_length
      by_cases e : j = y
      · subst j; simp; omega
      · simp [e,Ne.symm e]
    obtain ⟨eq,f,v,g⟩ := ih (n := n-1) (xs := xs++[y]) tail (by omega) (by simp [sz]) (by simp;omega) ct
    exact ⟨eq,((Frame.refl ..).set (i := i) (by omega)).trans f,by
      rw [v]; simp [Bounded,show y ≤ 15 by omega],by simpa using g⟩

def start (xs : List Nat) : Nat → Nat
  | 0 => 0
  | w+1 => start xs w + blCount xs w

theorem start_cons (x : Nat) (xs : List Nat) (w : Nat) :
    start (x::xs) w = start xs w + if 0 < x ∧ x < w then 1 else 0 := by
  induction w with
  | zero => simp [start]
  | succ w ih =>
    rw [start,start,ih,blCount,blCount,List.count_cons]
    by_cases e : x = w
    · subst x; by_cases h : w = 0
      · subst w; simp
      · simp [Nat.pos_of_ne_zero h,Nat.lt_irrefl,h,Nat.add_assoc]
    simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,↓reduceIte]
    split <;> split <;> split <;> omega

theorem start_filter (xs : List Nat) (w : Nat) :
    start xs w = (xs.filter fun x => decide (0 < x ∧ x < w)).length := by
  induction xs with
  | nil => induction w <;> simp_all [start,blCount]
  | cons x xs ih =>
    simp only [start_cons,ih,List.filter_cons,decide_eq_true_eq]
    split <;> simp

theorem start_mono (xs : List Nat) {i j : Nat} (h : i ≤ j) : start xs i ≤ start xs j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start]; omega

theorem start_le (xs : List Nat) (i : Nat) : start xs i ≤ xs.length := by
  rw [start_filter]; exact List.length_filter_le ..

def Layout (a : LinU16Buf) (base : Nat) (xs : List Nat) (w : Nat) :=
  (∀ j, j < w → read16 a (base+j) = start xs j ∧
    read16 a (base+17+j) = nextCode xs j % 65536) ∧
  ∀ j, j < 16 → read16 a (708+j) = if j < w then 0 else xs.count j

theorem index_ok {a : LinU16Buf} {base w : UInt64} {xs : List Nat}
    (sz : 768 ≤ a.data.size) (hb : base.toNat ≤ 610) (le : xs.length ≤ 288)
    (hw : w.toNat ≤ 16) (init : Layout a base.toNat xs w.toNat) :
    let (z,k,u) := indexWidths a base w (.ofNat (start xs w.toNat)) (.ofNat (nextCode xs w.toNat))
    Frame a z base.toNat ∧ Layout z base.toNat xs 17 ∧
    k = .ofNat (start xs 16) ∧ u = .ofNat (nextCode xs 16) := by
  let i := base+w
  let j := base+17+w
  have ei : i.toNat = base.toNat+w.toNat := by unfold i;rw [UInt64.toNat_add];omega
  have ej : j.toNat = base.toNat+17+w.toNat := by
    unfold j; simp only [UInt64.toNat_add,UInt64.reduceToNat];omega
  let z := (a.set i (UInt64.ofNat (start xs w.toNat)).toUInt16).set j
    (UInt64.ofNat (nextCode xs w.toNat)).toUInt16
  have f : Frame a z base.toNat :=
    ((Frame.refl ..).set (i := i) (by omega)).set (i := j) (by omega)
  have read : ∀ t, read16 z t = if t = j.toNat then nextCode xs w.toNat % 65536
      else if t = i.toNat then start xs w.toNat else read16 a t := by
    intro t
    unfold z
    rw [read_set (by rw [size_set];omega),read_set (by omega)]
    have := start_le xs w.toNat
    simp only [UInt64.toNat_toUInt16,UInt64.toNat_ofNat']
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 16 ≤ 64)),
      Nat.mod_eq_of_lt (by omega : start xs w.toNat < 2^64), Nat.mod_eq_of_lt (by omega : start xs w.toNat < 2^16)]
  have hd : ∀ t, t < w.toNat+1 → read16 z (base.toNat+t) = start xs t ∧
      read16 z (base.toNat+17+t) = nextCode xs t % 65536 := by
    intro t ht
    rw [read,read,ite_eq_right (by omega : base.toNat+t ≠ j.toNat)]
    by_cases h : t = w.toNat
    · subst t;rw [← ei,← ej,ite_eq_left rfl,ite_eq_left rfl];exact ⟨rfl,rfl⟩
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact init.1 t (by omega)
  have hr : ∀ t, t < 16 → read16 z (708+t) = if t < w.toNat then 0 else xs.count t := by
    intro t ht
    rw [read,ite_eq_right (by omega),ite_eq_right (by omega),init.2 _ ht]
  rw [indexWidths]
  dsimp only
  split
  · rename_i h
    have lt : w.toNat < 16 := h
    have e : (w+1).toNat = w.toNat+1 := by rw [UInt64.toNat_add,UInt64.toNat_one];omega
    have er : (708+w).toNat = 708+w.toNat := by simp only [UInt64.toNat_add,UInt64.reduceToNat];omega
    have ek : (if w = 0 then 0 else (z.get (708+w)).toUInt64) =
        UInt64.ofNat (blCount xs w.toNat) := by
      apply UInt64.toNat_inj.mp
      by_cases ze : w = 0
      · subst w; rfl
      have nz : w.toNat ≠ 0 := fun q => ze (UInt64.toNat_inj.mp q)
      have : xs.count w.toNat ≤ xs.length := List.count_le_length
      rw [ite_eq_right ze,UInt16.toNat_toUInt64,read_get,er,hr _ lt,ite_eq_right (Nat.lt_irrefl _),
        blCount,ite_eq_right nz,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    let y := z.set (708+w) 0
    have lay : Layout y base.toNat xs (w+1).toNat := by
      rw [e]
      have hsz := f.1
      constructor
      · intro t ht
        unfold y
        rw [read_set (a := z) (by omega), read_set (a := z) (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        exact hd t ht
      · intro t ht
        unfold y
        rw [read_set (by omega),hr _ ht,UInt16.toNat_zero]
        split <;> split <;> first | rfl | omega | split <;> first | rfl | omega
    have ih := index_ok (a := y) (by rw [show y.data.size = a.data.size by simp [y,f.1]];exact sz)
      hb le (by omega) lay
    rw [e,start,nextCode,UInt64.ofNat_mul,UInt64.ofNat_add,UInt64.ofNat_add,← ek] at ih
    obtain ⟨frame,rest⟩ := ih
    exact ⟨(f.set (i := 708+w) (by omega)).trans frame,rest⟩
  · rename_i h
    have eq : w.toNat = 16 := Nat.le_antisymm hw (UInt64.not_lt.mp h)
    rw [eq] at hd hr
    exact ⟨f,⟨hd,fun t ht => by rw [hr t ht,ite_eq_left ht,ite_eq_left (by omega)]⟩,
      by rw [eq],by rw [eq]⟩
termination_by 16 - w.toNat
decreasing_by omega

def cap (base : Nat) := if base = 0 then 288 else 32
def Fits (base : Nat) (xs : List Nat) := (base = 0 ∨ base = 610) ∧ xs.length ≤ cap base

theorem Fits.bounds {base xs} (h : Fits base xs) :
    base + 34 + cap base + cap base ≤ 708 ∧ cap base ≤ 288 ∧ xs.length ≤ cap base := by
  rcases h with ⟨rfl|rfl,h⟩ <;> exact ⟨by decide,by decide,h⟩

theorem capacity_eq (base : UInt64) : (codeCapacity base).toNat = cap base.toNat := by
  by_cases e : base = 0
  · subst base; rfl
  · rw [codeCapacity,ite_eq_right e,cap,ite_eq_right (fun (h : base.toNat = 0) => e (UInt64.toNat_inj.mp h))]; rfl

def Headers (a : LinU16Buf) (base : Nat) (xs : List Nat) :=
  ∀ j, j ≤ 16 → read16 a (base+j) = start xs j ∧
    read16 a (base+17+j) = nextCode xs j % 65536

def Row (a : LinU16Buf) (base : Nat) (xs : List Nat) (w k : Nat) :=
  let i := start xs w + k
  let s := read16 a (base+34+i)
  let v := read16 a (base+34+cap base+i)
  v = bitReverseNat w (nextCode xs w + k) ∧ Code.mk s w v ∈ HuffEnc.canonical xs

def FitTree (xs : List Nat) := HuffEnc.frontier xs 15 ≤ 2^15

theorem bounds {xs w} (hf : FitTree xs) (hp : 0 < w) (hm : w ≤ 15) :
    nextCode xs w + xs.count w ≤ 2^w ∧ 2^w ≤ 32768 ∧
    start xs (w+1) = start xs w + xs.count w := by
  have fit := HuffEnc.frontier_fit hf hm
  simp only [HuffEnc.frontier,blCount,ite_eq_right (Nat.ne_of_gt hp)] at fit
  exact ⟨fit,Nat.pow_le_pow_right (by decide) hm,by rw [start,blCount,ite_eq_right (Nat.ne_of_gt hp)]⟩

structure Partial (a : LinU16Buf) (base : Nat) (xs ys ns : List Nat) : Prop where
  size : 768 ≤ a.data.size
  head : Headers a base xs
  nlen : ns.length = 16
  ranks : ∀ j, 0 < j → j ≤ 15 →
    let k := read16 a (708+j)
    k + ys.count j = xs.count j ∧ ns.getD j 0 = nextCode xs j + k ∧
      ∀ t, t < k → Row a base xs j t

theorem disjoint {xs : List Nat} {w k j t : Nat}
    (p : 0 < w) (q : 0 < j) (hk : k < xs.count w) (ht : t < xs.count j)
    (e : start xs w+k = start xs j+t) : w = j ∧ k = t := by
  have sep : ∀ u v, 0 < u → u < v → start xs u + xs.count u ≤ start xs v := by
    intro u v hu huv
    have := start_mono xs huv
    rw [start,blCount,ite_eq_right (Nat.ne_of_gt hu)] at this
    exact this
  rcases Nat.lt_trichotomy w j with lt|eq|gt
  · have := sep w j p lt; omega
  · subst j;omega
  · have := sep j w q gt;omega

theorem partial_add {a z : LinU16Buf} {base xs ys ns w sym}
    (h : Partial a base xs (w::ys) ns) (fits : Fits base xs)
    (hp : 0 < w) (hm : w ≤ 15)
    (mem : Code.mk sym w (bitReverseNat w (ns.getD w 0)) ∈ HuffEnc.canonical xs)
    (sz : z.data.size = a.data.size)
    (upd : ∀ j, read16 z j =
      if j = base+34+cap base+(start xs w+read16 a (708+w)) then bitReverseNat w (ns.getD w 0)
      else if j = base+34+(start xs w+read16 a (708+w)) then sym
      else if j = 708+w then read16 a (708+w)+1 else read16 a j) :
    Partial z base xs ys (ns.set w (ns.getD w 0+1)) := by
  obtain ⟨space,_,len⟩ := fits.bounds
  have rank := h.ranks w hp hm
  dsimp only at rank
  rw [List.count_cons_self] at rank
  have bound : start xs w+read16 a (708+w) < cap base := by
    have := start_le xs (w+1)
    rw [start,blCount,ite_eq_right (Nat.ne_of_gt hp)] at this
    omega
  refine ⟨by rw [sz];exact h.size,fun j hj => ?_,by rw [List.length_set,h.nlen],fun j p m => ?_⟩
  · have same : ∀ t, t < base+34 → read16 z t = read16 a t := by
      intro t ht;rw [upd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [same _ (by omega),same _ (by omega)]
    exact h.head _ hj
  dsimp only
  have rj := h.ranks j p m
  dsimp only at rj
  have get : (ns.set w (ns.getD w 0+1)).getD j 0 =
      if w = j then ns.getD w 0+1 else ns.getD j 0 := by
    have := h.nlen
    simp only [List.getD_eq_getElem?_getD,List.getElem?_set,ite_eq_left (by omega : w < ns.length)]
    split <;> rfl
  rw [upd,ite_eq_right (by omega),ite_eq_right (by omega),get]
  have rk : (if 708+j = 708+w then read16 a (708+w)+1 else read16 a (708+j)) +
      ys.count j = xs.count j ∧
      (if w = j then ns.getD w 0+1 else ns.getD j 0) = nextCode xs j +
      (if 708+j = 708+w then read16 a (708+w)+1 else read16 a (708+j)) := by
    by_cases e : w = j
    · subst j; simp only [↓reduceIte];omega
    rw [List.count_cons,beq_eq_false_iff_ne.mpr e] at rj
    simp only [Bool.false_eq_true,↓reduceIte] at rj
    rw [ite_eq_right (by omega),ite_eq_right e];omega
  refine ⟨rk.1,rk.2,fun t ht => ?_⟩
  have lt : t < xs.count j := by omega
  have lim : start xs j+t < cap base := by
    have := start_le xs (j+1)
    rw [start,blCount,ite_eq_right (Nat.ne_of_gt p)] at this
    omega
  unfold Row
  dsimp only
  by_cases e : start xs w+read16 a (708+w) = start xs j+t
  · obtain ⟨rfl,rfl⟩ := disjoint hp p (by omega) lt e
    rw [upd,ite_eq_left rfl,upd,ite_eq_right (by omega),ite_eq_left rfl,← rank.2.1]
    exact ⟨rfl,mem⟩
  have old : t < read16 a (708+j) := by
    split at ht
    · have : j = w := by omega
      subst j;omega
    · exact ht
  rw [upd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    upd,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  exact rj.2.2 t old

theorem first_eq {a xs} {base : UInt64} (h : Headers a base.toNat xs) (hb : base.toNat ≤ 610)
    {w : UInt64} (hw : w.toNat ≤ 16) : (firstAt a base w).toNat = start xs w.toNat := by
  rw [firstAt,UInt16.toNat_toUInt64,read_get,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  exact (h _ hw).1

theorem code_eq {a xs} {base : UInt64} (h : Headers a base.toNat xs) (hb : base.toNat ≤ 610)
    (hf : FitTree xs) {w : UInt64} (p : 0 < w.toNat) (m : w.toNat ≤ 15) :
    (firstCodeAt a base w).toNat = nextCode xs w.toNat := by
  have := bounds hf p m
  have e : (base+17+w).toNat = base.toNat+17+w.toNat := by
    simp only [UInt64.toNat_add,UInt64.reduceToNat];omega
  rw [firstCodeAt,UInt16.toNat_toUInt64,read_get,e,(h _ (by omega)).2,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 800000 in
theorem scatter_ok {a lens : LinU16Buf} {base off n sym : UInt64} {xs ys ns}
    (hw : Widths lens off.toNat ys) (hn : n.toNat = ys.length)
    (fits : Fits base.toNat xs) (hf : FitTree xs)
    (hb : Bounded ys) (hs : sym.toNat + ys.length ≤ 288)
    (h : Partial a base.toNat xs ys ns)
    (sub : ∀ c ∈ assignments ys ns sym.toNat, c ∈ HuffEnc.canonical xs) :
    let (l,z) := scatterCodes lens a base off n sym
    l = lens ∧ Frame a z base.toNat ∧ Headers z base.toNat xs ∧
      ∀ w, 0 < w → w ≤ 15 → ∀ k, k < xs.count w → Row z base.toNat xs w k := by
  induction ys generalizing a off n sym ns with
  | nil =>
    have e : n = 0 := UInt64.toNat_inj.mp hn
    rw [scatterCodes,ite_eq_left e]
    refine ⟨rfl,.refl ..,h.head,fun w p m k hk => ?_⟩
    have r := h.ranks w p m
    simp only [List.count_nil,Nat.add_zero] at r
    exact r.2.2 k (by omega)
  | cons y ys ih =>
    rw [List.length_cons] at hn hs
    have ne : n ≠ 0 := fun q => by subst n;exact Nat.zero_ne_add_one _ hn
    have ne' := pred64_nat ne
    have ho := hw.1
    rw [List.length_cons] at ho
    obtain ⟨get,tail⟩ := widths_cons hw
    rw [UInt64.ofNat_toNat] at get
    have eo : (off+1).toNat = off.toNat+1 := by rw [UInt64.toNat_add,UInt64.toNat_one];omega
    have es : (sym+1).toNat = sym.toNat+1 := by rw [UInt64.toNat_add,UInt64.toNat_one];omega
    rw [← eo] at tail
    let w := (lens.get off).toUInt64
    have ew : w.toNat = y := get
    have m := hb y (.head _)
    have ht : Bounded ys := fun j hj => hb j (.tail _ hj)
    rw [assignments_cons,← es] at sub
    rw [scatterCodes.eq_1 lens a base off n sym,ite_eq_right ne]
    dsimp only
    split
    · rename_i hz
      have hy : y = 0 := ew.symm.trans (congrArg UInt64.toNat hz)
      rw [ite_eq_left hy] at sub
      refine ih (a := a) (ns := ns) (off := off+1) (sym := sym+1) (n := n-1) tail (by omega) ht (by omega) ⟨h.size,h.head,h.nlen,fun j p u => ?_⟩ sub
      simpa [hy,List.count_cons,Nat.ne_of_lt p] using h.ranks j p u
    rename_i nz
    have p : 0 < y := Nat.pos_of_ne_zero fun eq => nz (UInt64.toNat_inj.mp (ew.trans eq))
    rw [ite_eq_right (Nat.ne_of_gt p)] at sub
    obtain ⟨space,small,len⟩ := fits.bounds
    have hnbase : base.toNat ≤ 610 := by rcases fits.1 with h|h <;> omega
    obtain ⟨bound,pow,plus⟩ := bounds hf p m
    have rk := h.ranks y p m
    dsimp only at rk
    rw [List.count_cons_self] at rk
    have sn := start_le xs (y+1)
    let rank := a.get (708+w)
    let i := firstAt a base w + rank.toUInt64
    let x := firstCodeAt a base w + rank.toUInt64
    let rev := BitOps.bitReverse w.toUInt32 x.toUInt32
    let z := ((a.set (708+w) (rank+1)).set (base+34+i) sym.toUInt16).set
      (base+34+codeCapacity base+i) rev.toUInt16
    have er : (708+w).toNat = 708+y := by simp only [UInt64.toNat_add,UInt64.reduceToNat];omega
    have kr : rank.toNat = read16 a (708+y) := by unfold rank;rw [read_get,er]
    have ei : i.toNat = start xs y + read16 a (708+y) := by
      unfold i
      rw [UInt64.toNat_add,first_eq h.head hnbase (by omega),ew,UInt16.toNat_toUInt64,kr]
      omega
    have ex : x.toNat = ns.getD y 0 := by
      unfold x
      rw [UInt64.toNat_add,code_eq h.head hnbase hf (by omega) (by omega),ew,UInt16.toNat_toUInt64,kr]
      omega
    have ev : rev.toUInt16.toNat = bitReverseNat y (ns.getD y 0) := by
      have et : w.toUInt32.toNat = y := by rw [UInt64.toNat_toUInt32];omega
      have := HuffEnc.reversed_lt y (ns.getD y 0)
      unfold rev
      rw [UInt32.toNat_toUInt16,BitOps.bitReverse_toNat _ _ (by omega),et,UInt64.toNat_toUInt32,
        ex,rev_eq _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
    have ea : (base+34+i).toNat = base.toNat+34+i.toNat := by
      simp only [UInt64.toNat_add,UInt64.reduceToNat];omega
    have eb : (base+34+codeCapacity base+i).toNat =
        base.toNat+34+cap base.toNat+i.toNat := by
      simp only [UInt64.toNat_add,UInt64.reduceToNat,capacity_eq];omega
    have f : Frame a z base.toNat :=
      (((Frame.refl ..).set (i := 708+w) (by omega)).set (i := base+34+i) (by omega)).set
        (i := base+34+codeCapacity base+i) (by omega)
    have hz := partial_add h fits p m (sub _ (.head _)) f.1 (by
      intro j
      have sz := h.size
      unfold z
      rw [read_set (by simp only [size_set];omega),read_set (by rw [size_set];omega),
        read_set (by omega),ea,eb,ei,er,ev,UInt64.toNat_toUInt16,Nat.mod_eq_of_lt (by omega),
        UInt16.toNat_add,UInt16.toNat_one,kr,Nat.mod_eq_of_lt (by omega)])
    obtain ⟨eq,f',rest⟩ := ih (off := off+1) (sym := sym+1) (n := n-1) tail (by omega) ht (by omega) hz (fun c hc => sub c (.tail _ hc))
    exact ⟨eq,f.trans f',rest⟩

theorem active {xs : List Nat} (hb : Bounded xs) :
    start xs 16 = (xs.filter (· != 0)).length ∧ xs.count 1 = (xs.filter (· != 0)).count 1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => hb j (.tail _ hj))
    have hx : x < 16 := Nat.lt_succ_of_le (hb x (.head _))
    rw [start_cons,a,List.count_cons,b]
    by_cases hz : x = 0
    · subst x;simp
    · simp [hz,hx,Nat.pos_of_ne_zero hz,List.count_cons]

theorem limit_le (xs : List Nat) (hb : Bounded xs) : kraftSum xs ≤ xs.length * 32768 := by
  rw [← HuffEnc.frontier_sum xs hb]
  clear hb
  generalize he : xs.reverse = ys
  rw [← List.reverse_reverse xs,he]
  clear xs he
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons x ys ih =>
    rw [List.reverse_cons]
    rw [HuffEnc.frontier_add,List.length_append,List.length_singleton,Nat.succ_mul]
    have : 2^(15-x) ≤ 32768 := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    exact Nat.add_le_add ih (by split;exact this;exact Nat.zero_le _)

theorem kraft_iff {xs : List Nat} (hb : Bounded xs) (strict : Bool) :
    (kraftSum xs = 32768 ∨ (strict = false ∧
       (start xs 16 = 0 ∨ (start xs 16 = 1 ∧ xs.count 1 = 1)))) ↔
      validKraft xs = true ∧ (strict = true → kraftSum xs = 32768) := by
  obtain ⟨len,ones⟩ := active hb
  have one : ∀ l : List Nat, l.length = 1 ∧ l.count 1 = 1 ↔ l = [1] := by
    intro l
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
      by_cases e : x = 1
      · rw [e]
      · simp [e] at k
    · rintro rfl;decide
  have all : xs.all (· ≤ maxCodeBits) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hb x hx))
  simp only [len,ones,one,List.length_eq_zero_iff,HuffEnc.zero_filter,validKraft,
    all,Bool.true_and,Bool.or_eq_true,beq_iff_eq]
  change (kraftSum xs = 32768 ∨ _) ↔ ((kraftSum xs = 32768 ∨ _) ∨ _) ∧ _
  cases strict <;> simp only [Bool.true_eq_false,Bool.false_eq_true, false_implies, true_implies, and_true,
    true_and, false_and, or_false]
  · rw [or_assoc,or_comm (a := xs.all (· == 0) = true)]
  · exact ⟨fun h => ⟨.inl (.inl h),h⟩,fun h => h.2⟩

theorem kraft_bound {xs : List Nat} (hv : validKraft xs = true) : kraftSum xs ≤ 32768 := by
  have h := (Bool.and_eq_true_iff.mp hv).2
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|h
  · exact Nat.le_of_eq h
  · rw [← filterKraft,h];decide
  · rw [← filterKraft,(HuffEnc.zero_filter _).mpr h];decide

end StepProof
open StepProof

structure CodeValid (a : LinU16Buf) (base : Nat) (xs : List Nat) : Prop where
  fits : Fits base xs
  valid : validKraft xs = true
  tree : FitTree xs
  built : buildCanonicalTable xs = some (HuffEnc.canonical xs)
  head : Headers a base xs
  rows : ∀ w, 0 < w → w ≤ 15 → ∀ k, k < xs.count w → Row a base xs w k

def CodeAllowed (xs : List Nat) (base : Nat) (strict : Bool) :=
  validKraft xs = true ∧ (strict = true → kraftSum xs = 32768) ∧
    (strict = true ∨ base ≠ 0 ∨ xs.getD 256 0 ≠ 0)

private theorem gate_iff {a lens : LinU16Buf} {base off n used limit : UInt64} {xs : List Nat}
    (strict : Bool) (hw : Widths lens off.toNat xs) (hn : n.toNat = xs.length)
    (le : xs.length ≤ 288) (hb : Bounded xs) (ones : (a.get 709).toNat = xs.count 1)
    (uk : used = .ofNat (start xs 16)) (lim : limit = .ofNat (nextCode xs 16)) :
    ((limit = 65536 || (!strict && (used = 0 || (used = 1 && a.get 709 = 1)))) &&
       (strict || base != 0 || (256 < n && lens.get (off+256) != 0))) = true ↔
      CodeAllowed xs base.toNat strict := by
  have lu : limit.toNat = kraftSum xs * 2 := by
    have := limit_le xs hb
    rw [lim,UInt64.toNat_ofNat',nextCode,← HuffEnc.frontier_sum xs hb,Nat.mod_eq_of_lt]
    change HuffEnc.frontier xs 15 * 2 < 2^64
    rw [HuffEnc.frontier_sum xs hb];omega
  have ku : used.toNat = start xs 16 := by
    have := start_le xs 16
    rw [uk,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have he : (256 < n ∧ lens.get (off+256) ≠ 0) ↔ xs.getD 256 0 ≠ 0 := by
    by_cases h : 256 < xs.length
    · have eq := hw.2 256 h
      rw [UInt64.ofNat_add,UInt64.ofNat_toNat] at eq
      change (lens.get (off+256)).toNat = _ at eq
      have gt : 256 < n := UInt64.lt_iff_toNat_lt.mpr (by simp [hn,h])
      rw [and_iff_right gt,← eq]
      exact not_congr UInt16.toNat_inj.symm
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
      have ng : ¬ (256 : UInt64) < n := fun p => h (hn ▸ UInt64.lt_iff_toNat_lt.mp p)
      simp [ng]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,bne_iff_ne,he]
  rw [show (limit = 65536) ↔ kraftSum xs = 32768 by
        rw [← UInt64.toNat_inj];simp only [UInt64.reduceToNat];omega,
      show (used = 0) ↔ start xs 16 = 0 by rw [← UInt64.toNat_inj,ku];rfl,
      show (used = 1) ↔ start xs 16 = 1 by rw [← UInt64.toNat_inj,ku];rfl,
      show (a.get 709 = 1) ↔ xs.count 1 = 1 by rw [← UInt16.toNat_inj,ones];rfl,
      kraft_iff hb,show (base ≠ 0) ↔ base.toNat ≠ 0 from not_congr UInt64.toNat_inj.symm,or_assoc,and_assoc]
  rfl

theorem buildCode_sound {lens a l z : LinU16Buf} {base off n : UInt64} {xs : List Nat}
    {strict ok : Bool} (sz : 768 ≤ a.data.size) (fits : Fits base.toNat xs)
    (hw : Widths lens off.toNat xs) (hn : n.toNat = xs.length)
    (eq : buildCode lens a base off n strict = (l,z,ok)) :
    l = lens ∧ Frame a z base.toNat ∧ (ok = true ↔ CodeAllowed xs base.toNat strict) ∧
      (ok = true → CodeValid z base.toNat xs) := by
  obtain ⟨_,small,len⟩ := fits.bounds
  have le : xs.length ≤ 288 := by omega
  have hb : base.toNat ≤ 610 := by rcases fits.1 with h|h <;> omega
  obtain ⟨f0,g0⟩ := zero_ok sz 16 (by decide)
  have hc := count_ok (xs := []) (a := zeroRanks a 16) hw hn (by rw [f0.1];exact sz)
    (by simpa) (fun j hj => by rw [g0,ite_eq_left (by change j < 16;omega)];rfl)
  unfold buildCode at eq
  cases ec : countWidths lens (zeroRanks a 16) off n with
  | mk l' pair =>
    obtain ⟨c,good⟩ := pair
    rw [ec] at eq hc
    obtain ⟨elens,f1,v1,cnt⟩ := hc
    subst l'
    have f : Frame a c base.toNat := ⟨f1.1.trans f0.1,fun j hj => (f0.trans f1).2 j (by omega)⟩
    dsimp only at eq
    split at eq
    · rename_i good'
      have bounded := v1.mp good'
      specialize cnt good'
      rw [List.nil_append] at cnt
      have hi := index_ok (a := c) (xs := xs) (w := 0) (by rw [f.1];exact sz) hb le
        (by decide) ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),
          fun j hj => by rw [UInt64.toNat_zero,ite_eq_right (Nat.not_lt_zero _),cnt _ (by omega)]⟩
      rw [show UInt64.ofNat (start xs (0 : UInt64).toNat) = 0 from rfl,
        show UInt64.ofNat (nextCode xs (0 : UInt64).toNat) = 0 from rfl] at hi
      cases ei : indexWidths c base 0 0 0 with
      | mk u pair =>
        obtain ⟨k,t⟩ := pair
        rw [ei] at hi eq
        obtain ⟨fi,lay,uk,lim⟩ := hi
        have gate := gate_iff strict hw hn le bounded (base := base) (a := c) (cnt 1 (by decide)) uk lim
        dsimp only at eq
        split at eq
        · rename_i accept
          have allow := gate.mp accept
          have bound := kraft_bound allow.1
          have ft : FitTree xs := by unfold FitTree;rw [HuffEnc.frontier_sum xs bounded];exact bound
          have init : Partial u base.toNat xs xs (HuffEnc.cursors xs) := by
            refine ⟨by rw [fi.1,f.1];exact sz,fun j hj => lay.1 j (by omega),by simp [HuffEnc.cursors],fun j p m => ?_⟩
            simp only [lay.2 _ (by omega : j < 16),ite_eq_left (by omega : j < 17),
              HuffEnc.cursors,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range
                (by omega : j < 16),Option.map_some,Option.getD_some,Nat.zero_add,Nat.add_zero]
            exact ⟨trivial,trivial,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
          have hs := scatter_ok (sym := 0) hw hn fits ft bounded (by change 0+xs.length ≤ 288;omega)
            init (fun _ h => h)
          cases es : scatterCodes lens u base off n 0 with
          | mk q r =>
            rw [es] at eq hs
            cases eq
            obtain ⟨el,fs,hd,rows⟩ := hs
            exact ⟨el,(f.trans fi).trans fs,iff_of_true rfl allow,fun _ =>
              ⟨fits,allow.1,ft,HuffEnc.canonical_ok allow.1 bound (by omega),hd,rows⟩⟩
        · rename_i reject;cases eq
          exact ⟨rfl,f.trans fi,⟨by simp,fun h => False.elim (reject (gate.mpr h))⟩,
            by simp⟩
    · rename_i bad;unfold rejectCode at eq;cases eq
      refine ⟨rfl,f,⟨by simp,fun h => False.elim (bad (v1.mpr ?_))⟩,by simp⟩
      exact fun j hj => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.1).1 j hj)

namespace StepProof

theorem rev_drop (n k x : Nat) :
    BitOps.bitReverseNat (k+n) x % 2^n = BitOps.bitReverseNat n (x / 2^k) := by
  induction k generalizing x with
  | zero => simp only [Nat.zero_add,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt (BitOps.bitReverseNat_lt ..)]
  | succ k ih =>
    rw [Nat.succ_add,BitOps.bitReverseNat,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm _ (2^n),
      Nat.mul_add_mod,ih,Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem rev_small {n x : Nat} (h : x < 2^32) (m : n ≤ 32) :
    BitOps.bitReverseNat n x = bitReverseNat n x := by
  have := rev_eq n x m
  rw [Nat.mod_eq_of_lt h] at this
  exact this

theorem rev_lookup {bb w : UInt64} (m : w.toNat ≤ 15) :
    let x := ((BitOps.bitReverse 15 bb.toUInt32).toUInt64 >>> (15-w)).toNat
    x < 2^w.toNat ∧ bitReverseNat w.toNat x = bb.toNat % 2^w.toNat := by
  let v := bb.toNat % 2^15
  have hv : v < 2^15 := Nat.mod_lt _ (by decide)
  have he : BitOps.bitReverseNat 15 bb.toUInt32.toNat = BitOps.bitReverseNat 15 v := by
    have revmod : ∀ n j y, n ≤ j → BitOps.bitReverseNat n (y % 2^j) = BitOps.bitReverseNat n y := by
      intro n
      induction n with
      | zero => intros;rfl
      | succ n ih =>
        rintro (_|j) y h
        · contradiction
        rw [BitOps.bitReverseNat,BitOps.bitReverseNat,Nat.pow_succ',
          Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..),modDiv,ih _ _ (by omega)]
    rw [UInt64.toNat_toUInt32,revmod _ _ _ (by decide)]
    exact (revmod 15 15 bb.toNat (by decide)).symm
  have sub : (15-w).toNat = 15-w.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by exact m)];rfl
  dsimp only
  rw [UInt64.toNat_shiftRight,sub,Nat.mod_eq_of_lt (by omega : 15-w.toNat < 64),
    Nat.shiftRight_eq_div_pow,UInt32.toNat_toUInt64,BitOps.bitReverse_toNat _ _ (by decide),show (15 : UInt32).toNat = 15 from rfl,he]
  have lt : BitOps.bitReverseNat 15 v / 2^(15-w.toNat) < 2^w.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.add_sub_of_le m]
    exact BitOps.bitReverseNat_lt ..
  have pow : 2^w.toNat ≤ 32768 := Nat.pow_le_pow_right (by decide) m
  have root := rev_drop w.toNat (15-w.toNat) (BitOps.bitReverseNat 15 v)
  rw [Nat.sub_add_cancel m,reverse_twice _ _ hv] at root
  unfold v at root lt ⊢
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 m)] at root
  exact ⟨lt,(rev_small (by omega) (by omega)).symm.trans root.symm⟩

theorem interval {a base xs c} (h : CodeValid a base xs) (hc : c ∈ HuffEnc.canonical xs) :
    0 < c.len ∧ c.len ≤ 15 ∧ c.sym < 320 ∧
    ∃ x, nextCode xs c.len ≤ x ∧ x < nextCode xs c.len + xs.count c.len ∧
      c.rev = bitReverseNat c.len x := by
  have get : ∀ j, j ≤ 15 → (HuffEnc.cursors xs).getD j 0 = nextCode xs j := by
    intro j hj
    rw [HuffEnc.cursors,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega)]
    rfl
  have hb : Bounded xs := fun l hl =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.valid).1 l hl)
  obtain ⟨_,small,len⟩ := h.fits.bounds
  have r := (HuffEnc.assigned_range (ns := HuffEnc.cursors xs) (i := 0)
    (by simp [HuffEnc.cursors]) hb (by omega) (fun j p m => by
      rw [get j m];exact (bounds h.tree p m).1)).1 c hc
  unfold HuffEnc.InRange at r
  rwa [get _ r.2.1] at r

structure Hit (xs : List Nat) (word n : Nat) (c : Code) : Prop where
  mem : c ∈ HuffEnc.canonical xs
  avail : c.len ≤ n
  low : word % 2^c.len = c.rev

def Search (xs : List Nat) (word n w : Nat) (r : UInt64) :=
  (r = 0 ∧ ∀ c, Hit xs word n c → c.len < w) ∨
    ∃ c, Hit xs word n c ∧ r = packFound (.ofNat c.sym) (.ofNat c.len)

private theorem testRank {x first k : UInt64} {size : Nat}
    (hx : x.toNat ≤ 32768) (hf : first.toNat + size ≤ 32768)
    (hk : k = x - first) :
    (k.toNat < size ↔ first.toNat ≤ x.toNat ∧ x.toNat < first.toNat + size) ∧
    (k.toNat < size → first.toNat + k.toNat = x.toNat) := by
  rw [hk,UInt64.toNat_sub]; omega

set_option maxHeartbeats 600000 in
theorem search_ok {a xs} {base : UInt64} (h : CodeValid a base.toNat xs)
    (bb count w : UInt64) (p : 0 < w.toNat) :
    let t := findWidth a base (BitOps.bitReverse 15 bb.toUInt32).toUInt64 count w
    t.1 = a ∧ Search xs bb.toNat count.toNat w.toNat t.2 := by
  dsimp only
  rw [findWidth]
  split
  · rename_i lt
    have m : w.toNat ≤ 15 := Nat.le_of_lt_succ lt
    split
    · rename_i stop
      have : count.toNat < w.toNat := stop
      exact ⟨rfl,.inl ⟨rfl,fun _ hit => Nat.lt_of_le_of_lt hit.avail this⟩⟩
    rename_i more
    have enough : w.toNat ≤ count.toNat := UInt64.not_lt.mp more
    let x := (BitOps.bitReverse 15 bb.toUInt32).toUInt64 >>> (15-w)
    let k := x - firstCodeAt a base w
    have hb : base.toNat ≤ 610 := by rcases h.fits.1 with e|e <;> omega
    obtain ⟨fit,pow,plus⟩ := bounds h.tree p m
    obtain ⟨hx,rev⟩ := rev_lookup (bb := bb) m
    change x.toNat < _ at hx
    have en : (w+1).toNat = w.toNat+1 := by rw [UInt64.toNat_add,UInt64.toNat_one];omega
    have diff : (firstAt a base (w+1) - firstAt a base w).toNat = xs.count w.toNat := by
      have := start_le xs (w.toNat+1)
      obtain ⟨_,small,len⟩ := h.fits.bounds
      rw [UInt64.toNat_sub,first_eq h.head hb (by omega),first_eq h.head hb (by omega),en,plus]
      omega
    have test := testRank (size := xs.count w.toNat) (k := k) (x := x)
      (first := firstCodeAt a base w) (by omega) (by rw [code_eq h.head hb h.tree p m];omega) rfl
    rw [code_eq h.head hb h.tree p m] at test
    dsimp only
    simp only [UInt64.lt_iff_toNat_lt,diff]
    split
    · rename_i good
      change k.toNat < _ at good
      have id := test.2 good
      obtain ⟨eq,mem⟩ := h.rows _ p m _ good
      rw [id,show bitReverseNat w.toNat x.toNat = _ from rev] at eq
      rw [eq] at mem
      let i := firstAt a base w + k
      have ei : (base+34+i).toNat = base.toNat+34+(start xs w.toNat+k.toNat) := by
        have := start_le xs w.toNat
        obtain ⟨_,small,len⟩ := h.fits.bounds
        simp only [i,UInt64.toNat_add,UInt64.reduceToNat,first_eq h.head hb (by omega : w.toNat ≤ 16)]
        omega
      refine ⟨rfl,.inr ⟨_,⟨mem,enough,rfl⟩,?_⟩⟩
      dsimp only
      rw [UInt64.ofNat_toNat,← ei,← read_get,← UInt16.toNat_toUInt64,UInt64.ofNat_toNat]
      rfl
    · rename_i bad
      have recStep := search_ok h bb count (w+1) (by omega)
      dsimp only at recStep
      obtain ⟨same,miss|hit⟩ := recStep
      · refine ⟨same,.inl ⟨miss.1,fun c hc => ?_⟩⟩
        have := miss.2 c hc
        apply Nat.lt_of_not_ge
        intro he
        have ew : c.len = w.toNat := by omega
        obtain ⟨_,_,_,y,lo,hi,hy⟩ := interval h hc.mem
        have low := hc.low
        rw [ew] at lo hi hy low
        rw [← low,← rev] at hy
        have ey : x.toNat = y := HuffEnc.rev_inj hx (by omega) hy
        exact bad (test.1.mpr (by omega))
      · exact ⟨same,.inr hit⟩
  · rename_i stop
    have ge : 16 ≤ w.toNat := UInt64.not_lt.mp stop
    refine ⟨rfl,.inl ⟨rfl,fun c hc => ?_⟩⟩
    have := (interval h hc.mem).2.1
    omega
termination_by 16 - w.toNat
decreasing_by omega

def packSpec (x : Option (Nat × Nat)) : UInt64 :=
  match x with
  | none => 0
  | some (s,w) => packFound (.ofNat s) (.ofNat w)

end StepProof

/-- Only the available low bits matter. A short reader may have arbitrary
high bits, and a long reader need only supply the first fifteen. -/
theorem codeFindInto_eq_decodeSymbolSpec {a xs} {base bb count : UInt64} {bits : List Bool}
    (h : CodeValid a base.toNat xs)
    (hn : min 15 count.toNat = min 15 bits.length)
    (hw : bb.toNat % 2^(min 15 count.toNat) = bitsToNat bits % 2^(min 15 count.toNat)) :
    codeFindInto a base bb count = (a,packSpec (decodeSymbolSpec (HuffEnc.canonical xs) bits)) := by
  have low : ∀ j, j ≤ min 15 count.toNat → bb.toNat % 2^j = bitsToNat bits % 2^j := by
    intro j hj
    have dvd := Nat.pow_dvd_pow 2 hj
    rw [← Nat.mod_mod_of_dvd bb.toNat dvd,hw,Nat.mod_mod_of_dvd _ dvd]
  have hs := search_ok h bb count 1 (by decide)
  unfold codeFindInto
  generalize findWidth .. = pair at hs ⊢
  obtain ⟨a',r⟩ := pair
  dsimp only at hs
  obtain ⟨rfl,miss|⟨c,hit,eq⟩⟩ := hs
  · have no : findCode (HuffEnc.canonical xs) (bits.take maxCodeBits).length
        (bitsToNat (bits.take maxCodeBits)) = none := by
      apply List.find?_eq_none.mpr
      intro c hc e
      simp only [decide_eq_true_eq,List.length_take,bitsToNat_take,maxCodeBits,← hn] at e
      have hi := Nat.le_min.mp e.1
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi.1),← low _ e.1] at e
      exact Nat.not_lt_of_ge (interval h hc).1 (miss.2 c ⟨hc,hi.2,e.2⟩)
    rw [miss.1,decodeSymbolSpec]; dsimp only; rw [no]; rfl
  · have le := Nat.le_min.mpr (And.intro (interval h hit.mem).2.1 hit.avail)
    have ok := decodeSymbolSpec_hit (bits := bits) (built_prefixFree h.built) hit.mem
      (Nat.le_min.mp (hn ▸ le : c.len ≤ min 15 bits.length)).2
      (by rw [bitsToNat_take,← low _ le,hit.low])
    rw [eq,ok];rfl

theorem codeFind_eq_decodeSymbolSpec {a xs} {base bb count : UInt64} {bits : List Bool}
    (h : CodeValid a base.toNat xs)
    (hn : min 15 count.toNat = min 15 bits.length)
    (hw : bb.toNat % 2^(min 15 count.toNat) = bitsToNat bits % 2^(min 15 count.toNat)) :
    codeFind a base bb count = packSpec (decodeSymbolSpec (HuffEnc.canonical xs) bits) := by
  rw [codeFind,codeFindInto_eq_decodeSymbolSpec h hn hw];rfl

/- A recipe contains the total byte, the packed step, and the number of
index bits that selected it. Extra bits used by stepNumber are deliberately
absent from that last width. The pointwise recipe API remains available
for individual queries. Forward construction reads the sorted rows directly. -/
abbrev Recipe := UInt8 × UInt64 × UInt64

@[inline] def foundWidth (x : UInt64) := x % 256
@[inline] def foundSym (x : UInt64) := x >>> 8
@[inline] def fieldMask (n : UInt64) := (1 <<< n) - 1
@[inline] def payloadBase (p : UInt32) := (p.toUInt64 >>> 8).toUInt16

@[inline] def numberRecipe (p : UInt32) (before width : UInt64) (run : UInt8) : Recipe :=
  let extra := p.toUInt8.toUInt64
  let tag := if run = 0 then STEP_NUMBER else 0
  (tag + (before+extra).toUInt8,
    mkStep (fieldMask extra).toUInt16 (payloadBase p) before.toUInt8 0 run, width)

@[inline] def putBack (found most : UInt64) : Recipe :=
  let w := foundWidth found
  let sym := foundSym found
  if w = 0 || 29 < sym then (128,0,most)
  else numberRecipe (Alphabet.dist.payload sym) w w 0

@[inline] def putPairs (lit w next most : UInt64) : Recipe :=
  let n := foundWidth next
  let sym := foundSym next
  if n = 0 || 255 < sym then (w.toUInt8,mkLiteralStep lit.toUInt16 1,most)
  else ((w+n).toUInt8,mkLiteralStep (lit + sym * 256).toUInt16 2,w+n)

def putLiterals (a : LinU16Buf) (i most lit w : UInt64) : LinU16Buf × Recipe :=
  if w = most then (a,w.toUInt8,mkLiteralStep lit.toUInt16 1,w) else
  let (a,next) := codeFindInto a 0 (i >>> w) (most-w)
  (a,putPairs lit w next most)

@[inline] def putMatches (p : UInt32) (w most used run next : UInt64) : Recipe :=
  let n := foundWidth next
  let sym := foundSym next
  if n = 0 || 29 < sym then numberRecipe p w most 0 else
  let d := Alphabet.dist.payload sym
  if payloadBase d < STEP_MIN_DIST then numberRecipe p w (used+n) 0
  else numberRecipe d (used+n) (used+n) run.toUInt8

def putLengths (a : LinU16Buf) (i most sym w : UInt64) : LinU16Buf × Recipe :=
  let p := Alphabet.lit.payload sym
  let extra := p.toUInt8.toUInt64
  let used := w+extra
  if most ≤ used || STEP_SHORT < (payloadBase p).toUInt64 then (a,numberRecipe p w w 0) else
  let run := (payloadBase p).toUInt64 + ((i >>> w) &&& fieldMask extra)
  if STEP_SHORT < run then (a,numberRecipe p w used 0) else
  let (a,next) := codeFindInto a DIST_OFF (i >>> used) (most-used)
  (a,putMatches p w most used run next)

def mainRecipe (a : LinU16Buf) (i most : UInt64) : LinU16Buf × Recipe :=
  let (a,x) := codeFindInto a 0 i most
  let w := foundWidth x
  let sym := foundSym x
  if w = 0 then (a,128,0,most) else
  if sym < 256 then putLiterals a i most sym w else
  if sym = 256 || 285 < sym then (a,128,0,w) else
  putLengths a i most sym w

def widenTotals (t : LinBuf) (pos stride stop : UInt64) (v : UInt8) : LinBuf :=
  if pos < stop then
    let t := t.setByte pos v
    let next := pos+stride
    if pos < next then widenTotals t next stride stop v else t
  else t
termination_by stop.toNat - pos.toNat
decreasing_by
  have h : pos.toNat < stop.toNat := by assumption
  have h' : pos.toNat < (pos+stride).toNat := by assumption
  omega

def widenSteps (s : LinU64Buf) (pos stride stop v : UInt64) : LinU64Buf :=
  if pos < stop then
    let s := s.set pos v
    let next := pos+stride
    if pos < next then widenSteps s next stride stop v else s
  else s
termination_by stop.toNat - pos.toNat
decreasing_by
  have h : pos.toNat < stop.toNat := by assumption
  have h' : pos.toNat < (pos+stride).toNat := by assumption
  omega

def recipeAt (a : LinU16Buf) (back : Bool) (i most : UInt64) : LinU16Buf × Recipe :=
  if back then
    let (a,x) := codeFindInto a DIST_OFF i most
    (a,putBack x most)
  else mainRecipe a i most

private theorem advanceIndex {i stop : UInt64} (h : i < stop) :
    (i+1).toNat = i.toNat+1 := by
  have : i.toNat < stop.toNat := h
  have := stop.toNat_lt
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

private theorem advanceLt {i stop : UInt64} (h : i < stop) :
    stop.toNat - (i+1).toNat < stop.toNat - i.toNat := by
  have : i.toNat < stop.toNat := h
  rw [advanceIndex h];omega

-- Each level doubles an initialized prefix into the adjacent disjoint
-- slice. Keep the two loops separate. The checked exit keeps the loop
-- intact until LLVM can vectorize the contiguous copy. The scalar path
-- retains pointwise semantics for a short or wrapped UInt64 length.
private def copyTotals (a : LinBuf) (sz dst stop : UInt64) : LinBuf :=
  if dst < stop then
    copyTotals (a.setByte dst (a.getByte (dst-sz))) sz (dst+1) stop
  else a
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

private def doubleTotals (a : LinBuf) (sz dst stop : UInt64) : LinBuf :=
  if dst < stop then
    if dst < a.len && dst-sz < a.len then
      doubleTotals (a.setByte dst (a.getByte (dst-sz))) sz (dst+1) stop
    else copyTotals a sz dst stop
  else a
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

def widenTotalsContig (a : LinBuf) (off sz : UInt64) :=
  let dst := off+sz
  let stop := dst+sz
  if stop ≤ a.len then doubleTotals a sz dst stop else copyTotals a sz dst stop

private def copySteps (a : LinU64Buf) (sz dst stop : UInt64) : LinU64Buf :=
  if dst < stop then
    copySteps (a.set dst (a.get (dst-sz))) sz (dst+1) stop
  else a
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

private def doubleSteps (a : LinU64Buf) (sz dst stop : UInt64) : LinU64Buf :=
  if dst < stop then
    if dst < a.len && dst-sz < a.len then
      doubleSteps (a.set dst (a.get (dst-sz))) sz (dst+1) stop
    else copySteps a sz dst stop
  else a
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

def widenStepsContig (a : LinU64Buf) (off sz : UInt64) :=
  let dst := off+sz
  let stop := dst+sz
  if stop ≤ a.len then doubleSteps a sz dst stop else copySteps a sz dst stop

private abbrev Tables := LinU16Buf × LinBuf × LinU64Buf

@[inline] private def writeEntry (t : LinBuf) (s : LinU64Buf) (i : UInt64) (r : Recipe) :=
  (t.setByte i r.1,s.set i r.2.1)

private def backRows (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b k stop : UInt64) : Tables :=
  if k < stop then
    let sym := symbolAt a DIST_OFF k
    if sym < 30 then
      let i := BACK_OFF + codeWordAt a DIST_OFF k
      let z := writeEntry t s i (numberRecipe (Alphabet.dist.payload sym) b b 0)
      backRows a z.1 z.2 b (k+1) stop
    else backRows a t s b (k+1) stop
  else (a,t,s)
termination_by stop.toNat - k.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private def backLevels (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf) (most prev : UInt64) : Tables :=
  if prev < most then
    let b := prev+1
    let sz := 1 <<< prev
    let z := backRows a (widenTotalsContig t BACK_OFF sz) (widenStepsContig s BACK_OFF sz)
      b (firstAt a DIST_OFF b) (firstAt a DIST_OFF (b+1))
    backLevels z.1 z.2.1 z.2.2 most b
  else (a,t,s)
termination_by most.toNat - prev.toNat
decreasing_by exact advanceLt (by assumption)

def fillBack (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf) (most : UInt64) :=
  backLevels a (t.setByte BACK_OFF 128) s most 0

-- scatterCodes has finished with the histogram. Each of the 30 possible
-- lengths 3..32 now needs one word and two bytes (bit width, run length).
@[inline] private def runIndex (r : UInt64) := 708 + 2*r

private def expandRuns (a : LinU16Buf) (word b used base x stop count : UInt64) :
    LinU16Buf × UInt64 :=
  if x < stop then
    if STEP_SHORT < base+x then (a,count) else
    if count < 30 then
      let i := runIndex count
      let a := a.set i (word + (x <<< b)).toUInt16
      let a := a.set (i+1) (used * 256 + (base+x)).toUInt16
      expandRuns a word b used base (x+1) stop (count+1)
    else (a,count)
  else (a,count)
termination_by stop.toNat - x.toNat
decreasing_by exact advanceLt (by assumption)

private abbrev WithCount := LinU16Buf × LinBuf × LinU64Buf × UInt64

private def lengthRows (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b most k stop count : UInt64) : WithCount :=
  if k < stop then
    let sym := symbolAt a 0 k
    if 256 < sym && sym < 286 then
      let p := Alphabet.lit.payload sym
      let word := codeWordAt a 0 k
      let z := writeEntry t s word (numberRecipe p b b 0)
      let extra := p.toUInt8.toUInt64
      let used := b + extra
      let base := (payloadBase p).toUInt64
      if used < most && base ≤ STEP_SHORT then
        let r := expandRuns a word b used base 0 (1 <<< extra) count
        lengthRows r.1 z.1 z.2 b most (k+1) stop r.2
      else lengthRows a z.1 z.2 b most (k+1) stop count
    else lengthRows a t s b most (k+1) stop count
  else (a,t,s,count)
termination_by stop.toNat - k.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private def literalRows (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b k stop : UInt64) : WithCount :=
  if k < stop then
    let sym := symbolAt a 0 k
    if sym < 256 then
      let z := writeEntry t s (codeWordAt a 0 k) (b.toUInt8,mkLiteralStep sym.toUInt16 1,b)
      literalRows a z.1 z.2 b (k+1) stop
    else (a,t,s,k)
  else (a,t,s,k)
termination_by stop.toNat - k.toNat
decreasing_by exact advanceLt (by assumption)

-- Within a width the literals precede EOB and lengths. Stop at the first
-- nonliteral, so no additional endpoint array is required.
private def pairLow (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b w second sym₂ k stop : UInt64) : Tables :=
  if k < stop then
    let sym := symbolAt a 0 k
    if sym < 256 then
      let i := codeWordAt a 0 k + (second <<< w)
      let z := writeEntry t s i (b.toUInt8,mkLiteralStep (sym + sym₂*256).toUInt16 2,b)
      pairLow a z.1 z.2 b w second sym₂ (k+1) stop
    else (a,t,s)
  else (a,t,s)
termination_by stop.toNat - k.toNat
decreasing_by exact advanceLt (by assumption)

private def pairHigh (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b w k stop : UInt64) : Tables :=
  if k < stop then
    let sym := symbolAt a 0 k
    if sym < 256 then
      let z := pairLow a t s b w (codeWordAt a 0 k) sym (firstAt a 0 w) (firstAt a 0 (w+1))
      pairHigh z.1 z.2.1 z.2.2 b w (k+1) stop
    else (a,t,s)
  else (a,t,s)
termination_by stop.toNat - k.toNat
decreasing_by exact advanceLt (by assumption)

private def pairWidths (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf) (b w : UInt64) : Tables :=
  if w < b then
    let n := b-w
    let z := pairHigh a t s b w (firstAt a 0 n) (firstAt a 0 (n+1))
    pairWidths z.1 z.2.1 z.2.2 b (w+1)
  else (a,t,s)
termination_by b.toNat - w.toNat
decreasing_by exact advanceLt (by assumption)

private def distanceRows (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b word used bytes k stop : UInt64) : Tables :=
  if k < stop then
    let sym := symbolAt a DIST_OFF k
    if sym < 30 then
      let p := Alphabet.dist.payload sym
      if STEP_MIN_DIST ≤ payloadBase p then
        let i := word + (codeWordAt a DIST_OFF k <<< used)
        let z := writeEntry t s i (numberRecipe p b b bytes.toUInt8)
        distanceRows a z.1 z.2 b word used bytes (k+1) stop
      else distanceRows a t s b word used bytes (k+1) stop
    else distanceRows a t s b word used bytes (k+1) stop
  else (a,t,s)
termination_by stop.toNat - k.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private def matchRuns (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (b r count : UInt64) : Tables :=
  if r < count then
    let i := runIndex r
    let packed := (a.get (i+1)).toUInt64
    let used := packed >>> 8
    if used < b then
      let n := b-used
      let z := distanceRows a t s b (a.get i).toUInt64 used (packed % 256)
        (firstAt a DIST_OFF n) (firstAt a DIST_OFF (n+1))
      matchRuns z.1 z.2.1 z.2.2 b (r+1) count
    else matchRuns a t s b (r+1) count
  else (a,t,s)
termination_by count.toNat - r.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private def mainLevels (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (most prev count : UInt64) : Tables :=
  if prev < most then
    let b := prev+1
    let sz := 1 <<< prev
    let stop := firstAt a 0 (b+1)
    let l := literalRows a (widenTotalsContig t 0 sz) (widenStepsContig s 0 sz)
      b (firstAt a 0 b) stop
    let z := lengthRows l.1 l.2.1 l.2.2.1 b most l.2.2.2 stop count
    let p := pairWidths z.1 z.2.1 z.2.2.1 b 1
    let m := matchRuns p.1 p.2.1 p.2.2 b 0 z.2.2.2
    mainLevels m.1 m.2.1 m.2.2 most b z.2.2.2
  else (a,t,s)
termination_by most.toNat - prev.toNat
decreasing_by exact advanceLt (by assumption)

def fillMain (a : LinU16Buf) (t : LinBuf) (s : LinU64Buf) (most : UInt64) :=
  mainLevels a (t.setByte 0 128) s most 0 0

/-- The scratch arrays are reusable across blocks. Lengths are contiguous,
with the distance lengths immediately following the literal lengths.
Totals must already have 5120 initialized bytes (initTotals5120). -/
def buildStepTables (lens a : LinU16Buf) (t : LinBuf) (s : LinU64Buf)
    (nl nd most : UInt64) : LinU16Buf × LinU16Buf × LinBuf × LinU64Buf × Bool :=
  let (lens,a,ok) := buildCode lens a 0 0 nl false
  if !ok then (lens,a,t,s,false) else
  let (lens,a,ok) := buildCode lens a DIST_OFF nl nd false
  if !ok then (lens,a,t,s,false) else
  -- Explicit projections avoid reducing the entire fill loop when the
  -- kernel checks the product eliminator against its eta expansion.
  let b := fillBack a t s (backMost most)
  let m := fillMain b.1 b.2.1 b.2.2 most
  (lens,m.1,m.2.1,m.2.2,true)

def buildFixedStepTables (lens a : LinU16Buf) (t : LinBuf) (s : LinU64Buf) :=
  let lens := fillLengths lens 0 144 8
  let lens := fillLengths lens 144 112 9
  let lens := fillLengths lens 256 24 7
  let lens := fillLengths lens 280 8 8
  let lens := fillLengths lens 288 32 5
  buildStepTables lens a t s 288 32 12

def Covered (p d stop j : UInt64) :=
  p.toNat ≤ j.toNat ∧ j.toNat < stop.toNat ∧ j.toNat % d.toNat = p.toNat % d.toNat

private theorem nextCover {p d stop j : UInt64}
    (add : (p+d).toNat = p.toNat+d.toNat) (lt : p.toNat < stop.toNat) :
    Covered p d stop j ↔ Covered (p+d) d stop j ∨ p = j := by
  unfold Covered
  rw [add,Nat.add_mod_right,← UInt64.toNat_inj]
  constructor
  · rintro ⟨le,h,e⟩
    by_cases q : p.toNat+d.toNat ≤ j.toNat
    · exact .inl ⟨q,h,e⟩
    right
    have : (j.toNat-p.toNat) % d.toNat = 0 := by
      have m := Nat.mod_add_div j.toNat d.toNat
      rw [e] at m
      have f := Nat.mod_add_div p.toNat d.toNat
      conv => lhs; arg 1; rw [← f,← m]
      rw [Nat.add_sub_add_left,← Nat.mul_sub,Nat.mul_mod_right]
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rintro (⟨_,_,eq⟩|e)
    · exact ⟨by omega,by omega,eq⟩
    · rw [← e];exact ⟨Nat.le_refl _,lt,rfl⟩

private theorem set_total (t : LinBuf) (p j : UInt64) (v : UInt8)
    (hp : p.toNat < t.data.size) (hj : j.toNat < t.data.size) :
    (t.setByte p v).getByte j = if p = j then v else t.getByte j := by
  simp only [LinBuf.setByte,ite_eq_left hp,LinBuf.getByte,getElem?_pos t.data j.toNat hj,
    getElem?_pos (t.data.set! p.toNat v) j.toNat (show j.toNat < (t.data.set! p.toNat v).size by simpa),
    Option.getD_some,ByteArray.getElem_set! _ _ _ _ hp hj,UInt64.toNat_inj]

private theorem set_step (s : LinU64Buf) (p j v : UInt64) (hp : p.toNat < s.data.size) :
    (s.set p v).get j = if p = j then v else s.get j := by
  split
  · subst j; exact LinU64Buf.get_set_same _ _ _ hp
  · exact LinU64Buf.get_set_ne _ _ _ _ (by assumption)

open scoped Classical in
theorem widenTotals_preserves (b : LinBuf) (p d stop : UInt64) (v : UInt8)
    (hs : stop.toNat ≤ b.data.size) (safe : stop.toNat + d.toNat ≤ 2^64)
    (pos : 0 < d.toNat) :
    let z := widenTotals b p d stop v
    z.data.size = b.data.size ∧ ∀ j : UInt64, j.toNat < b.data.size →
      z.getByte j = if Covered p d stop j then v else b.getByte j := by
  classical
  rw [widenTotals]
  split
  · rename_i h
    have lt : p.toNat < stop.toNat := h
    have add : (p+d).toNat = p.toNat+d.toNat := by rw [UInt64.toNat_add];omega
    have inc : p < p+d := UInt64.lt_iff_toNat_lt.mpr (by omega)
    dsimp only
    rw [ite_eq_left inc]
    have sz : (b.setByte p v).data.size = b.data.size := by
      simp [LinBuf.setByte,show p.toNat < b.data.size by omega]
    obtain ⟨size,read⟩ := widenTotals_preserves (b.setByte p v) (p+d) d stop v
      (by omega) safe pos
    refine ⟨size.trans sz,fun j hj => ?_⟩
    rw [read j (by omega),set_total b p j v (by omega) hj]
    by_cases c : Covered (p+d) d stop j <;> simp [nextCover add lt,c]
  · rename_i h
    have ge : stop.toNat ≤ p.toNat := UInt64.not_lt.mp h
    exact ⟨rfl,fun j _ => (ite_eq_right (fun (c : Covered p d stop j) => by
      have := c.1;have := c.2.1;omega)).symm⟩
termination_by stop.toNat - p.toNat
decreasing_by omega

open scoped Classical in
theorem widenSteps_preserves (b : LinU64Buf) (p d stop : UInt64) (v : UInt64)
    (hs : stop.toNat ≤ b.data.size) (safe : stop.toNat + d.toNat ≤ 2^64)
    (pos : 0 < d.toNat) :
    let z := widenSteps b p d stop v
    z.data.size = b.data.size ∧ ∀ j : UInt64, j.toNat < b.data.size →
      z.get j = if Covered p d stop j then v else b.get j := by
  classical
  rw [widenSteps]
  split
  · rename_i h
    have lt : p.toNat < stop.toNat := h
    have add : (p+d).toNat = p.toNat+d.toNat := by rw [UInt64.toNat_add];omega
    have inc : p < p+d := UInt64.lt_iff_toNat_lt.mpr (by omega)
    dsimp only
    rw [ite_eq_left inc]
    have sz : (b.set p v).data.size = b.data.size := by
      simp [LinU64Buf.set]
    obtain ⟨size,read⟩ := widenSteps_preserves (b.set p v) (p+d) d stop v
      (by omega) safe pos
    refine ⟨size.trans sz,fun j hj => ?_⟩
    rw [read j (by omega),set_step b p j v (by omega)]
    by_cases c : Covered (p+d) d stop j <;> simp [nextCover add lt,c]
  · rename_i h
    have ge : stop.toNat ≤ p.toNat := UInt64.not_lt.mp h
    exact ⟨rfl,fun j _ => (ite_eq_right (fun (c : Covered p d stop j) => by
      have := c.1;have := c.2.1;omega)).symm⟩
termination_by stop.toNat - p.toNat
decreasing_by omega

def Digits (x off n : Nat) := x / 2^off % 2^n

/-- Only consumed bits have to be present in the input. The table index
may have been formed from a longer, partially padded machine word. -/
def Window (word : UInt64) (bits : List Bool) (n : Nat) :=
  n ≤ bits.length ∧ bitsToNat bits % 2^n = word.toNat % 2^n

namespace StepProof

theorem digits_eq {x y k off n : Nat} (e : x % 2^k = y % 2^k) (le : off+n ≤ k) :
    Digits x off n = Digits y off n := by
  have t := congrArg (· % 2^(off+n)) e
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le),
    Nat.pow_add] at t
  unfold Digits
  rw [← modDiv,← modDiv,t]

theorem drop_bits (bs : List Bool) (n : Nat) :
    bitsToNat (bs.drop n) = bitsToNat bs / 2^n := by
  induction n generalizing bs with
  | zero => simp
  | succ n ih =>
    cases bs with
    | nil => simp [bitsToNat]
    | cons b bs =>
      have lt : b.toNat < 2 := by cases b <;> decide
      rw [List.drop_succ_cons,ih,bitsToNat,Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lt,Nat.zero_add]

def Token (xs : List Nat) (i off sym n : Nat) :=
  0 < n ∧ Code.mk sym n (Digits i off n) ∈ HuffEnc.canonical xs

theorem Token.read {xs i off sym n k word bits total}
    (h : Token xs i off sym n) (pf : prefixFree (HuffEnc.canonical xs) = true)
    (win : Window word bits total) (eq : word.toNat % 2^k = i % 2^k)
    (hk : off+n ≤ k) (ht : off+n ≤ total) :
    readSymbol (HuffEnc.canonical xs) (bits.drop off) = some (sym,bits.drop (off+n)) := by
  have len := win.1
  have e := decodeSymbolSpec_hit (bits := bits.drop off) pf h.2
    (by simp only [List.length_drop];omega) (by
      rw [bitsToNat_take,drop_bits]
      exact (digits_eq win.2 ht).trans (digits_eq eq hk))
  simp only [readSymbol,e,Option.bind_eq_bind,Option.bind,List.drop_drop,pure]

theorem extra_read {word bits total off n} (win : Window word bits total) (ht : off+n ≤ total)
    (base : Nat) : readExtra base n (bits.drop off) =
      some (base + Digits word.toNat off n,bits.drop (off+n)) := by
  have len := win.1
  have d : bitsToNat ((bits.drop off).take n) = Digits word.toNat off n := by
    rw [bitsToNat_take,drop_bits];exact digits_eq win.2 ht
  simp [readExtra,takeBits,d,guard,List.length_drop,show n ≤ bits.length-off by omega]

/-- View the result of a bounded lookup as a token at an arbitrary bit
offset. The interval proof also rules out overflow of the packed result. -/
theorem lookup_token {a xs} {base i off most : UInt64} (h : CodeValid a base.toNat xs)
    (bound : most.toNat ≤ 12) (le : off.toNat ≤ most.toNat) :
    let r := codeFindInto a base (i >>> off) (most-off)
    r.1 = a ∧ (foundWidth r.2 = 0 ∨
      (Token xs i.toNat off.toNat (foundSym r.2).toNat (foundWidth r.2).toNat ∧
        off.toNat + (foundWidth r.2).toNat ≤ most.toNat)) := by
  have hs := search_ok h (i >>> off) (most-off) 1 (by decide)
  unfold codeFindInto
  dsimp only at hs ⊢
  refine ⟨hs.1,?_⟩
  rcases hs.2 with ⟨miss,_⟩|⟨c,hit,e⟩
  · rw [miss];exact .inl rfl
  obtain ⟨p,m,s,_⟩ := interval h hit.mem
  have avail := hit.avail
  rw [UInt64.toNat_sub_of_le _ _ le] at avail
  have low := hit.low
  rw [UInt64.toNat_shiftRight,Nat.mod_eq_of_lt (by omega : off.toNat < 64),
    Nat.shiftRight_eq_div_pow] at low
  let v := packFound (.ofNat c.sym) (.ofNat c.len)
  have val : v.toNat = c.sym*256 + c.len := by
    simp only [v,packFound,UInt64.toNat_add,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat',
      UInt64.reduceToNat,Nat.shiftLeft_eq,Nat.reduceMod,Nat.reducePow]
    omega
  have width : (foundWidth v).toNat = c.len := by
    rw [foundWidth,UInt64.toNat_mod,val];change _ % 256 = _;omega
  have sym : (foundSym v).toNat = c.sym := by
    rw [foundSym,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,val];change _ / 256 = _;omega
  right
  change _ = v at e
  rw [e,width,sym]
  refine ⟨⟨p,?_⟩,by omega⟩
  unfold Digits
  rw [low];exact hit.mem

theorem lookup_start {a xs} {base i most : UInt64} (h : CodeValid a base.toNat xs)
    (bound : most.toNat ≤ 12) :
    let r := codeFindInto a base i most
    r.1 = a ∧ (foundWidth r.2 = 0 ∨
      (Token xs i.toNat 0 (foundSym r.2).toNat (foundWidth r.2).toNat ∧
        (foundWidth r.2).toNat ≤ most.toNat)) := by
  simpa using lookup_token (i := i) (off := 0) h bound (Nat.zero_le _)

def Good (P : UInt64 → UInt8 → UInt64 → Prop) (i most : UInt64) (r : Recipe) :=
  r.2.2.toNat ≤ most.toNat ∧ ∀ word : UInt64,
    word.toNat % 2^r.2.2.toNat = i.toNat % 2^r.2.2.toNat → P word r.1 r.2.1

theorem Good.weaken {P i most r w} (h : Good P i most r)
    (lo : r.2.2.toNat ≤ UInt64.toNat w) (hi : w.toNat ≤ most.toNat) :
    Good P i most (r.1,r.2.1,w) := by
  refine ⟨hi,fun word eq => h.2 word ?_⟩
  dsimp only at eq
  rw [← Nat.mod_mod_of_dvd word.toNat (Nat.pow_dvd_pow 2 lo),eq,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lo)]

end StepProof

/-- The two reads on the right hand side of Spec.readMatch, with their
precise intermediate and final suffixes. -/
def FieldRead (xs : List Nat) (spec : Nat → Option (Nat × Nat))
    (bits : List Bool) (off stop value : Nat) :=
  ∃ sym n base extra, 0 < n ∧ stop = off+n+extra ∧
    readSymbol (HuffEnc.canonical xs) (bits.drop off) = some (sym,bits.drop (off+n)) ∧
    spec sym = some (base,extra) ∧
    readExtra base extra (bits.drop (off+n)) = some (value,bits.drop stop)

def Distance (ds : List Nat) (word step : UInt64) (off stop : Nat) :=
  off < stop ∧ stop ≤ off+25 ∧ 1 ≤ (stepNumber step word).toNat ∧
  (stepNumber step word).toNat ≤ 32768 ∧
  ∀ bits, Window word bits stop →
    FieldRead ds distBase bits off stop (stepNumber step word).toNat

def BackEntry (ds : List Nat) (word : UInt64) (total : UInt8) (step : UInt64) :=
  total = 128 ∨ (128 < total.toNat ∧ total.toNat ≤ 151 ∧ Distance ds word step 0 (total.toNat-128))

def Literals (ls : List Nat) (bits : List Bool) (stop : Nat) (step : UInt64) :=
  let v := (stepLow step).toNat
  (stepCount step = 1 ∧ v < 256 ∧
    readSymbol (HuffEnc.canonical ls) bits = some (v,bits.drop stop)) ∨
  (stepCount step = 2 ∧ ∃ n, 0 < n ∧ n < stop ∧
    readSymbol (HuffEnc.canonical ls) bits = some (v%256,bits.drop n) ∧
    readSymbol (HuffEnc.canonical ls) (bits.drop n) = some (v/256,bits.drop stop))

/-- A tagged length consumes just the length field. An untagged step
is either one or two literal bytes, or a complete guarded match. -/
def MainEntry (ls ds : List Nat) (word : UInt64) (total : UInt8) (step : UInt64) :=
  total = 128 ∨
  (128 < total.toNat ∧ total.toNat ≤ 145 ∧
    3 ≤ (stepNumber step word).toNat ∧ (stepNumber step word).toNat ≤ 258 ∧
    ∀ bits, Window word bits (total.toNat-128) →
      FieldRead ls lenBase bits 0 (total.toNat-128) (stepNumber step word).toNat) ∨
  (0 < total.toNat ∧ total.toNat ≤ 25 ∧ (stepCount step).toNat ≤ 2 ∧
    (stepRun step).toNat ≤ 32 ∧ 32 ≤ (stepBase step).toNat ∧
    ((stepRun step = 0 ∧ (stepNumber step word = 128 ∨ stepNumber step word = 129) ∧
      ∀ bits, Window word bits total.toNat → Literals ls bits total.toNat step) ∨
     (stepCount step = 0 ∧ 3 ≤ (stepRun step).toNat ∧
      ∃ used, Distance ds word step used total.toNat ∧
        ∀ bits, Window word bits total.toNat →
          FieldRead ls lenBase bits 0 used (stepRun step).toNat)))

namespace StepProof

structure Payload (spec : Nat → Option (Nat × Nat)) (sym : Nat) (p : UInt32)
    (lo hi limit : Nat) : Prop where
  valid : spec sym = some ((payloadBase p).toNat,p.toUInt8.toNat)
  lower : lo ≤ (payloadBase p).toNat
  upper : (payloadBase p).toNat + 2^p.toUInt8.toNat ≤ hi+1
  width : p.toUInt8.toNat ≤ limit

theorem payload_eq (g : Alphabet) (sym : UInt64) (h : g.value sym.toNat < 2^24) :
    (payloadBase (g.payload sym)).toNat = g.value sym.toNat / 256 ∧
      (g.payload sym).toUInt8.toNat = g.value sym.toNat % 256 := by
  rw [Alphabet.payload_eq,payloadBase,UInt64.toNat_toUInt16,UInt64.toNat_shiftRight,
    UInt32.toNat_toUInt64,UInt32.toNat_toUInt8,UInt32.toNat_ofNat',Nat.shiftRight_eq_div_pow]
  change _ / 256 % 65536 = _ ∧ _ % 256 = _
  omega

theorem dist_payload {sym : UInt64} (h : sym.toNat < 30) :
    Payload distBase sym.toNat (Alphabet.dist.payload sym) 1 32768 13 := by
  obtain ⟨eq,lo,hi,m⟩ := distances_valid ⟨sym.toNat,h⟩
  obtain ⟨b,e⟩ := payload_eq .dist sym (Alphabet.value_lt _ (by omega))
  constructor <;> simp only [b,e]
  · exact eq
  · exact lo
  · have := Nat.pow_le_pow_right (n := 2) (by decide) m
    change Alphabet.dist.value sym.toNat / 256 ≤ 24577 at hi
    change 2^(Alphabet.dist.value sym.toNat % 256) ≤ 8192 at this
    omega
  · exact m

theorem len_payload {sym : UInt64} (lo : 256 < sym.toNat) (hi : sym.toNat ≤ 285) :
    Payload lenBase sym.toNat (Alphabet.lit.payload sym) 3 258 5 := by
  obtain ⟨eq,l,m,u⟩ := valid_lit lo hi
  obtain ⟨b,e⟩ := payload_eq .lit sym (Alphabet.value_lt _ (by omega))
  constructor <;> simp only [b,e]
  · exact eq
  · exact l
  · exact u
  · exact m

theorem mask_nat {e : UInt64} (h : e.toNat ≤ 13) :
    (fieldMask e).toNat = 2^e.toNat - 1 ∧ (fieldMask e).toNat < 65536 := by
  have pow := pow_shift (x := e) (by omega)
  have := Nat.two_pow_pos e.toNat
  have : 2^e.toNat ≤ 8192 := Nat.pow_le_pow_right (by decide) h
  rw [fieldMask,UInt64.toNat_sub,UInt64.toNat_one,pow];omega

theorem shifted {word w e : UInt64} (hw : w.toNat ≤ 12) (he : e.toNat ≤ 13) :
    ((word >>> w) &&& fieldMask e).toNat = Digits word.toNat w.toNat e.toNat := by
  rw [UInt64.toNat_and,UInt64.toNat_shiftRight,Nat.mod_eq_of_lt (by omega : w.toNat < 64),
    Nat.shiftRight_eq_div_pow,(mask_nat he).1,lowMask];rfl

theorem number_fields (word : UInt64) {p : UInt32} {w width : UInt64} (run : UInt8)
    (hw : w.toNat ≤ 12) (he : p.toUInt8.toNat ≤ 13) :
    let r := numberRecipe p w width run
    r.1.toNat = (if run = 0 then 128 else 0) + (w.toNat+p.toUInt8.toNat) ∧
    stepCount r.2.1 = 0 ∧ stepRun r.2.1 = run.toUInt64 ∧
    stepBase r.2.1 = (payloadBase p).toUInt64 ∧
    (stepNumber r.2.1 word).toNat =
      (payloadBase p).toNat + Digits word.toNat w.toNat p.toUInt8.toNat := by
  have wb : w.toUInt8.toNat = w.toNat := by rw [UInt64.toNat_toUInt8];omega
  obtain ⟨mask,small⟩ := mask_nat (e := p.toUInt8.toUInt64) he
  have mask16 : (fieldMask p.toUInt8.toUInt64).toUInt16.toNat = 2^p.toUInt8.toNat-1 := by
    rw [UInt64.toNat_toUInt16,Nat.mod_eq_of_lt small,mask,UInt8.toNat_toUInt64]
  simp only [numberRecipe,stepCount_mkStep,stepRun_mkStep,stepBase_mkStep,
    stepNumber_mkStep _ _ _ _ _ word (by omega : w.toUInt8.toNat < 64),
    mask16,lowMask,wb]
  refine ⟨?_,rfl,trivial,trivial,rfl⟩
  rw [UInt8.toNat_add,UInt64.toNat_toUInt8,UInt64.toNat_add,UInt8.toNat_toUInt64]
  split <;> simp only [STEP_NUMBER,UInt8.reduceToNat] <;> omega

theorem field_read {xs i off sym n k word bits total spec p lo hi limit}
    (tok : Token xs i off sym n) (pf : prefixFree (HuffEnc.canonical xs) = true)
    (pl : Payload spec sym p lo hi limit)
    (win : Window word bits total) (eq : word.toNat % 2^k = i % 2^k)
    (hk : off+n ≤ k) (ht : off+n+p.toUInt8.toNat ≤ total) :
    FieldRead xs spec bits off (off+n+p.toUInt8.toNat)
      ((payloadBase p).toNat + Digits word.toNat (off+n) p.toUInt8.toNat) :=
  ⟨sym,n,_,_,tok.1,rfl,tok.read pf win eq hk (by omega),pl.valid,extra_read win ht _⟩

theorem Payload.range {spec sym p lo hi limit} (h : Payload spec sym p lo hi limit) (word off) :
    let x := (payloadBase p).toNat + Digits word off p.toUInt8.toNat
    lo ≤ x ∧ x ≤ hi := by
  have := h.lower
  have := h.upper
  have := Nat.mod_lt (word / 2^off) (Nat.two_pow_pos p.toUInt8.toNat)
  dsimp only [Digits];omega

theorem distance_read {ds i off sym n k stop p} {word step : UInt64}
    (tok : Token ds i off sym n) (pf : prefixFree (HuffEnc.canonical ds) = true)
    (pl : Payload distBase sym p 1 32768 13)
    (eq : word.toNat % 2^k = i % 2^k) (hk : off+n ≤ k) (hn : n ≤ 12)
    (hs : stop = off+n+p.toUInt8.toNat)
    (hv : (stepNumber step word).toNat =
      (payloadBase p).toNat + Digits word.toNat (off+n) p.toUInt8.toNat) :
    Distance ds word step off stop := by
  have := tok.1
  have := pl.width
  unfold Distance
  rw [hv,hs]
  exact ⟨by omega,by omega,(pl.range ..).1,(pl.range ..).2,
    fun _ win => field_read tok pf pl win eq hk (Nat.le_refl _)⟩

theorem putBack_sound {ds} {i x : UInt64} (pf : prefixFree (HuffEnc.canonical ds) = true)
    (hit : foundWidth x = 0 ∨
      (Token ds i.toNat 0 (foundSym x).toNat (foundWidth x).toNat ∧ (foundWidth x).toNat ≤ 10)) :
    Good (BackEntry ds) i 10 (putBack x 10) := by
  unfold putBack
  dsimp only
  split
  · exact ⟨Nat.le_refl _,fun _ _ => .inl rfl⟩
  rename_i h
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at h
  obtain ⟨tok,m⟩ := hit.resolve_left h.1
  have pl := dist_payload (sym := foundSym x) (by have : (foundSym x).toNat ≤ 29 := UInt64.not_lt.mp h.2;omega)
  have := tok.1
  have := pl.width
  refine ⟨m,fun word eq => .inr ?_⟩
  obtain ⟨tot,_,_,_,val⟩ := number_fields word (w := foundWidth x) (width := foundWidth x)
    0 (by omega) pl.width
  rw [ite_eq_left rfl] at tot
  refine ⟨by rw [tot];omega,by rw [tot];omega,
    distance_read tok pf pl eq (by simp [numberRecipe]) (by omega) ?_ ?_⟩
  · rw [tot,Nat.zero_add];omega
  · rw [Nat.zero_add];exact val

theorem length_good {ls ds sym p} {i most w width : UInt64} (pf : prefixFree (HuffEnc.canonical ls) = true)
    (bound : most.toNat ≤ 12) (tok : Token ls i.toNat 0 sym w.toNat)
    (pl : Payload lenBase sym p 3 258 5) (lo : w.toNat ≤ width.toNat)
    (hi : width.toNat ≤ most.toNat) :
    Good (MainEntry ls ds) i most (numberRecipe p w width 0) := by
  have := tok.1
  have := pl.width
  refine ⟨hi,fun word eq => .inr (.inl ?_)⟩
  obtain ⟨tot,_,_,_,val⟩ := number_fields word (w := w) (width := width) (p := p) 0
    (by omega) (by omega)
  rw [ite_eq_left rfl] at tot
  rw [tot,val,Nat.add_sub_cancel_left]
  refine ⟨by omega,by omega,(pl.range ..).1,(pl.range ..).2,fun bits win => ?_⟩
  simpa only [Nat.zero_add] using field_read tok pf pl win eq (by simpa) (by simp)

theorem literal_good {ls ds} {i most w lit width : UInt64} (pf : prefixFree (HuffEnc.canonical ls) = true)
    (bound : most.toNat ≤ 12) (tok : Token ls i.toNat 0 lit.toNat w.toNat)
    (small : lit.toNat < 256) (lo : w.toNat ≤ width.toNat) (hi : width.toNat ≤ most.toNat) :
    Good (MainEntry ls ds) i most (w.toUInt8,mkLiteralStep lit.toUInt16 1,width) := by
  have := tok.1
  have we : w.toUInt8.toNat = w.toNat := by rw [UInt64.toNat_toUInt8];omega
  refine ⟨hi,fun word eq => .inr (.inr ?_)⟩
  dsimp only
  rw [we]
  refine ⟨by omega,by omega,?_,?_,?_,.inl ⟨?_,stepNumber_mkLiteralStep ..,fun bits win => ?_⟩⟩
  all_goals simp only [mkLiteralStep,stepRun_mkStep,stepBase_mkStep,stepCount_mkStep] <;> try decide
  left
  rw [stepLow_mkStep,UInt64.toNat_toUInt16,Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [stepCount_mkStep];rfl,small,by simpa using tok.read pf win eq (by simpa) (by simp)⟩

theorem putPairs_sound {ls ds} {i most w lit x : UInt64} (pf : prefixFree (HuffEnc.canonical ls) = true)
    (bound : most.toNat ≤ 12) (tok : Token ls i.toNat 0 lit.toNat w.toNat)
    (small : lit.toNat < 256) (le : w.toNat ≤ most.toNat)
    (hit : foundWidth x = 0 ∨
      (Token ls i.toNat w.toNat (foundSym x).toNat (foundWidth x).toNat ∧
        w.toNat + (foundWidth x).toNat ≤ most.toNat)) :
    Good (MainEntry ls ds) i most (putPairs lit w x most) := by
  unfold putPairs
  dsimp only
  split
  · exact literal_good pf bound tok small le (Nat.le_refl _)
  rename_i h
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at h
  obtain ⟨next,m⟩ := hit.resolve_left h.1
  have p := tok.1
  have q := next.1
  have lim : (foundSym x).toNat ≤ 255 := UInt64.not_lt.mp h.2
  have add : (w+foundWidth x).toNat = w.toNat+(foundWidth x).toNat := by rw [UInt64.toNat_add];omega
  have we : (w+foundWidth x).toUInt8.toNat = (w+foundWidth x).toNat := by rw [UInt64.toNat_toUInt8];omega
  refine ⟨add ▸ m,fun word eq => .inr (.inr ?_)⟩
  dsimp only at eq ⊢
  rw [we,add]
  rw [add] at eq
  refine ⟨by omega,by omega,?_,?_,?_,.inl ⟨?_,stepNumber_mkLiteralStep ..,fun bits win => ?_⟩⟩
  all_goals simp only [mkLiteralStep,stepRun_mkStep,stepBase_mkStep,stepCount_mkStep] <;> try decide
  have pair : (lit + foundSym x * 256).toUInt16.toNat = lit.toNat + (foundSym x).toNat * 256 := by
    simp only [UInt64.toNat_toUInt16,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat];omega
  right
  refine ⟨by rw [stepCount_mkStep];rfl,w.toNat,p,by omega,?_,?_⟩
  · rw [stepLow_mkStep,pair,
      show (lit.toNat + (foundSym x).toNat * 256) % 256 = lit.toNat by omega]
    simpa using tok.read pf win eq (by omega) (by omega)
  · rw [stepLow_mkStep,pair,
      show (lit.toNat + (foundSym x).toNat * 256) / 256 = (foundSym x).toNat by omega]
    exact next.read pf win eq (Nat.le_refl _) (Nat.le_refl _)

theorem putLiterals_sound {a ls ds} {i most w lit : UInt64}
    (h : CodeValid a 0 ls) (bound : most.toNat ≤ 12)
    (tok : Token ls i.toNat 0 lit.toNat w.toNat)
    (small : lit.toNat < 256) (le : w.toNat ≤ most.toNat) :
    let r := putLiterals a i most lit w
    r.1 = a ∧ Good (MainEntry ls ds) i most r.2 := by
  have pf := built_prefixFree h.built
  unfold putLiterals
  dsimp only
  split
  · exact ⟨rfl,literal_good pf bound tok small (Nat.le_refl _) le⟩
  have hs := lookup_token (base := 0) (i := i) (off := w) h bound le
  cases e : codeFindInto a 0 (i >>> w) (most-w) with
  | mk z x =>
    rw [e] at hs
    exact ⟨hs.1,putPairs_sound pf bound tok small le hs.2⟩

set_option maxHeartbeats 500000 in
theorem putMatches_sound {ls ds sym p} {i most w used run x : UInt64}
    (pf : prefixFree (HuffEnc.canonical ls) = true)
    (df : prefixFree (HuffEnc.canonical ds) = true)
    (bound : most.toNat ≤ 12) (tok : Token ls i.toNat 0 sym w.toNat)
    (pl : Payload lenBase sym p 3 258 5)
    (u : used.toNat = w.toNat+p.toUInt8.toNat) (lt : used.toNat < most.toNat)
    (er : run.toNat = (payloadBase p).toNat + Digits i.toNat w.toNat p.toUInt8.toNat)
    (short : run.toNat ≤ 32)
    (hit : foundWidth x = 0 ∨
      (Token ds i.toNat used.toNat (foundSym x).toNat (foundWidth x).toNat ∧
        used.toNat + (foundWidth x).toNat ≤ most.toNat)) :
    Good (MainEntry ls ds) i most (putMatches p w most used run x) := by
  unfold putMatches
  dsimp only
  split
  · exact length_good pf bound tok pl (by omega) (Nat.le_refl _)
  rename_i h
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at h
  obtain ⟨dt,m⟩ := hit.resolve_left h.1
  have dpl := dist_payload (sym := foundSym x) (by
    have : (foundSym x).toNat ≤ 29 := UInt64.not_lt.mp h.2;omega)
  have add : (used+foundWidth x).toNat = used.toNat+(foundWidth x).toNat := by rw [UInt64.toNat_add];omega
  have le : (used+foundWidth x).toNat ≤ most.toNat := by omega
  split
  · exact length_good pf bound tok pl (by omega) le
  rename_i g
  have guard : 32 ≤ (payloadBase (Alphabet.dist.payload (foundSym x))).toNat := UInt16.not_lt.mp g
  have low := (pl.range i.toNat w.toNat).1
  have rn : run.toUInt8.toNat = run.toNat := by rw [UInt64.toNat_toUInt8];omega
  have nz : run.toUInt8 ≠ 0 := fun e => by have := congrArg UInt8.toNat e;rw [UInt8.toNat_zero] at this;omega
  refine ⟨le,fun word eq => .inr (.inr ?_)⟩
  obtain ⟨tot,c,r,b,v⟩ := number_fields word (w := used+foundWidth x) (width := used+foundWidth x)
    run.toUInt8 (by omega) dpl.width
  rw [ite_eq_right nz,Nat.zero_add,add] at tot
  rw [add] at v
  change word.toNat % 2^(used+foundWidth x).toNat = i.toNat % 2^(used+foundWidth x).toNat at eq
  have e : word.toNat % 2^(used.toNat+(foundWidth x).toNat) =
      i.toNat % 2^(used.toNat+(foundWidth x).toNat) := by simpa only [add] using eq
  have dist := distance_read dt df dpl e (Nat.le_refl _) (by omega) tot v
  rw [c,r,b,UInt8.toNat_toUInt64,rn,UInt16.toNat_toUInt64]
  have := dpl.width
  have := dt.1
  refine ⟨by omega,by omega,by decide,short,guard,.inr ⟨rfl,by omega,used.toNat,dist,fun bits win => ?_⟩⟩
  have read := field_read tok pf pl win e (by omega) (by omega)
  rw [Nat.zero_add,← u,digits_eq e (by omega : w.toNat+p.toUInt8.toNat ≤ _),← er] at read
  exact read

theorem putLengths_sound {a ls ds} {i most sym w : UInt64}
    (h : CodeValid a 0 ls) (d : CodeValid a 610 ds) (bound : most.toNat ≤ 12)
    (tok : Token ls i.toNat 0 sym.toNat w.toNat) (le : w.toNat ≤ most.toNat)
    (lo : 256 < sym.toNat) (hi : sym.toNat ≤ 285) :
    let r := putLengths a i most sym w
    r.1 = a ∧ Good (MainEntry ls ds) i most r.2 := by
  let p := Alphabet.lit.payload sym
  let e := p.toUInt8.toUInt64
  let u := w+e
  let run := (payloadBase p).toUInt64 + ((i >>> w) &&& fieldMask e)
  have pl := len_payload lo hi
  have pf := built_prefixFree h.built
  have ex : e.toNat = p.toUInt8.toNat := UInt8.toNat_toUInt64 _
  have small : p.toUInt8.toNat ≤ 5 := pl.width
  have eu : u.toNat = w.toNat+p.toUInt8.toNat := by unfold u;rw [UInt64.toNat_add];omega
  unfold putLengths
  dsimp only
  split
  · exact ⟨rfl,length_good pf bound tok pl (Nat.le_refl _) le⟩
  rename_i more
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at more
  have lt : u.toNat < most.toNat := UInt64.not_le.mp more.1
  split
  · exact ⟨rfl,length_good pf bound tok pl (by omega : w.toNat ≤ u.toNat) (Nat.le_of_lt lt)⟩
  rename_i short
  have er : run.toNat = (payloadBase p).toNat + Digits i.toNat w.toNat p.toUInt8.toNat := by
    have up : _ ≤ 258 := (pl.range i.toNat w.toNat).2
    unfold run
    rw [UInt64.toNat_add,UInt16.toNat_toUInt64,shifted (by omega) (by omega),ex,Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt up (by decide)
  have hs := lookup_token (base := DIST_OFF) (i := i) (off := u) d bound (Nat.le_of_lt lt)
  cases eq : codeFindInto a DIST_OFF (i >>> (w+(Alphabet.lit.payload sym).toUInt8.toUInt64))
      (most-(w+(Alphabet.lit.payload sym).toUInt8.toUInt64)) with
  | mk z x =>
    change codeFindInto a DIST_OFF (i >>> u) (most-u) = _ at eq
    rw [eq] at hs
    exact ⟨hs.1,putMatches_sound pf (built_prefixFree d.built) bound tok pl eu lt er
      (UInt64.not_lt.mp short) hs.2⟩

theorem main_good {a ls ds} {i most : UInt64}
    (h : CodeValid a 0 ls) (d : CodeValid a 610 ds) (bound : most.toNat ≤ 12) :
    let r := mainRecipe a i most
    r.1 = a ∧ Good (MainEntry ls ds) i most r.2 := by
  have hs := lookup_start (base := 0) (i := i) h bound
  unfold mainRecipe
  cases e : codeFindInto a 0 i most with
  | mk z x =>
    rw [e] at hs
    dsimp only at hs ⊢
    obtain ⟨rfl,hit⟩ := hs
    split
    · exact ⟨rfl,Nat.le_refl _,fun _ _ => .inl rfl⟩
    rename_i nz
    obtain ⟨tok,le⟩ := hit.resolve_left nz
    split
    · rename_i lit
      exact putLiterals_sound h bound tok lit le
    rename_i large
    split
    · exact ⟨rfl,le,fun _ _ => .inl rfl⟩
    rename_i len
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at len
    have ge : 256 ≤ (foundSym x).toNat := UInt64.not_lt.mp large
    have ne : (foundSym x).toNat ≠ 256 := fun eq => len.1 (UInt64.toNat_inj.mp eq)
    exact putLengths_sound h d bound tok le (by omega) (UInt64.not_lt.mp len.2)

end StepProof

def Slots (P : UInt64 → UInt8 → UInt64 → Prop) (off most : Nat) (t : LinBuf) (s : LinU64Buf) :=
  ∀ word : UInt64, let j := UInt64.ofNat (off + word.toNat % 2^most)
                  P word (t.getByte j) (s.get j)

def BackTableSound (ds : List Nat) (most : Nat) (t : LinBuf) (s : LinU64Buf) :=
  Slots (BackEntry ds) 4096 most t s

def MainTableSound (ls ds : List Nat) (most : Nat) (t : LinBuf) (s : LinU64Buf) :=
  Slots (MainEntry ls ds) 0 most t s

namespace StepProof

structure State (P : UInt64 → UInt8 → UInt64 → Prop) (off most : Nat)
    (t₀ : LinBuf) (s₀ : LinU64Buf) (t : LinBuf) (s : LinU64Buf) : Prop where
  bytes : t.data.size = t₀.data.size
  words : s.data.size = s₀.data.size
  slots : Slots P off most t s
  outside : ∀ j : UInt64, j.toNat < 5120 → (j.toNat < off ∨ off+2^most ≤ j.toNat) →
    t.getByte j = t₀.getByte j ∧ s.get j = s₀.get j

theorem State.start {P off most t s} (h : Slots P off most t s) :
    State P off most t s t s := ⟨rfl,rfl,h,fun _ _ _ => ⟨rfl,rfl⟩⟩

set_option maxHeartbeats 600000 in
theorem State.write {P t₀ s₀ t s} {off most stop i : UInt64} {r : Recipe}
    (st : State P off.toNat most.toNat t₀ s₀ t s)
    (ts : 5120 ≤ t₀.data.size) (ss : 5120 ≤ s₀.data.size)
    (bound : most.toNat ≤ 12) (endPos : stop.toNat = 2^most.toNat)
    (room : off.toNat+stop.toNat ≤ 5120) (align : 2^most.toNat ∣ off.toNat)
    (hi : i.toNat < stop.toNat) (good : Good P i most r) :
    State P off.toNat most.toNat t₀ s₀
      (widenTotals t (off+i) (1 <<< r.2.2) (off+stop) r.1)
      (widenSteps s (off+i) (1 <<< r.2.2) (off+stop) r.2.1) := by
  have endEq : (off+stop).toNat = off.toNat+stop.toNat := by rw [UInt64.toNat_add];omega
  have startEq : (off+i).toNat = off.toNat+i.toNat := by rw [UInt64.toNat_add];omega
  have w := good.1
  have stride := pow_shift (x := r.2.2) (by omega)
  have dvd := Nat.pow_dvd_pow 2 w
  have aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dvd align)
  have pos := Nat.two_pow_pos r.2.2.toNat
  have le : 2^r.2.2.toNat ≤ 4096 := Nat.pow_le_pow_right (by decide) (by omega : r.2.2.toNat ≤ 12)
  have tb := st.bytes
  have sb := st.words
  obtain ⟨zt,rt⟩ := widenTotals_preserves t (off+i) (1 <<< r.2.2) (off+stop) r.1
    (by omega) (by omega) (by omega)
  obtain ⟨zs,rs⟩ := widenSteps_preserves s (off+i) (1 <<< r.2.2) (off+stop) r.2.1
    (by omega) (by omega) (by omega)
  refine ⟨zt.trans tb,zs.trans sb,fun word => ?_,fun j hj out => ?_⟩
  · let j := UInt64.ofNat (off.toNat + word.toNat % 2^most.toNat)
    have lt := Nat.mod_lt word.toNat (Nat.two_pow_pos most.toNat)
    have ej : j.toNat = off.toNat + word.toNat % 2^most.toNat := by
      unfold j;rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [rt j (by omega),rs j (by omega)]
    split
    · rename_i cov
      have e := cov.2.2
      rw [ej,startEq,stride,Nat.add_mod,Nat.add_mod off.toNat i.toNat,
        aligned,Nat.zero_add,Nat.zero_add,Nat.mod_mod_of_dvd _ dvd,Nat.mod_mod,Nat.mod_mod] at e
      exact good.2 word e
    · exact st.slots word
  · rw [rt j (by omega),rs j (by omega)]
    split
    · rename_i cov
      have := cov.1;have := cov.2.1;omega
    · exact st.outside j hj out

end StepProof

private theorem doubleTotals_eq (a : LinBuf) (sz dst stop : UInt64) :
    doubleTotals a sz dst stop = copyTotals a sz dst stop := by
  rw [doubleTotals]
  split
  · rename_i h
    split
    · rw [copyTotals,ite_eq_left h]
      exact doubleTotals_eq ..
    · rfl
  · rename_i h
    rw [copyTotals,ite_eq_right h]
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

private theorem widenTotals_eq (a : LinBuf) (off sz : UInt64) :
    widenTotalsContig a off sz = copyTotals a sz (off+sz) (off+sz+sz) := by
  unfold widenTotalsContig
  dsimp only
  split
  · exact doubleTotals_eq _ _ _ _
  · rfl

private theorem doubleSteps_eq (a : LinU64Buf) (sz dst stop : UInt64) :
    doubleSteps a sz dst stop = copySteps a sz dst stop := by
  rw [doubleSteps]
  split
  · rename_i h
    split
    · rw [copySteps,ite_eq_left h]
      exact doubleSteps_eq ..
    · rfl
  · rename_i h
    rw [copySteps,ite_eq_right h]
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

private theorem widenSteps_eq (a : LinU64Buf) (off sz : UInt64) :
    widenStepsContig a off sz = copySteps a sz (off+sz) (off+sz+sz) := by
  unfold widenStepsContig
  dsimp only
  split
  · exact doubleSteps_eq _ _ _ _
  · rfl

private def mirror (sz dst stop j : UInt64) :=
  if dst.toNat ≤ j.toNat ∧ j.toNat < stop.toNat then j-sz else j

private theorem copyTotals_ok (a : LinBuf) (sz dst stop : UInt64)
    (lo : sz.toNat ≤ dst.toNat) (hi : stop.toNat ≤ a.data.size) (gap : stop.toNat ≤ dst.toNat+sz.toNat) :
    let z := copyTotals a sz dst stop
    z.data.size = a.data.size ∧ ∀ j : UInt64, j.toNat < a.data.size →
      z.getByte j = a.getByte (mirror sz dst stop j) := by
  rw [copyTotals]
  split
  · rename_i h
    have lt := UInt64.lt_iff_toNat_lt.mp h
    have inc := advanceIndex h
    let u := a.setByte dst (a.getByte (dst-sz))
    have same : u.data.size = a.data.size := by simp [u,LinBuf.setByte,show dst.toNat < a.data.size by omega]
    obtain ⟨eq,rd⟩ := copyTotals_ok u sz (dst+1) stop (by omega) (by omega) (by omega)
    refine ⟨eq.trans same,fun j hj => ?_⟩
    rw [rd j (by omega)]
    unfold u mirror
    split
    · rename_i m
      have sub := UInt64.toNat_sub_of_le j sz (UInt64.le_iff_toNat_le.mpr (by omega))
      rw [set_total _ _ _ _ (by omega) (by omega)]
      simp only [← UInt64.toNat_inj]
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    · rw [set_total _ _ _ _ (by omega) hj]
      simp only [← UInt64.toNat_inj]
      split
      · rename_i e; rw [UInt64.toNat_inj.mp e,ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
  · rename_i h
    refine ⟨rfl,fun j _ => ?_⟩
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
    rw [mirror,ite_eq_right (by omega)]
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

private theorem copySteps_ok (a : LinU64Buf) (sz dst stop : UInt64)
    (lo : sz.toNat ≤ dst.toNat) (hi : stop.toNat ≤ a.data.size) (gap : stop.toNat ≤ dst.toNat+sz.toNat) :
    let z := copySteps a sz dst stop
    z.data.size = a.data.size ∧ ∀ j : UInt64, j.toNat < a.data.size →
      z.get j = a.get (mirror sz dst stop j) := by
  rw [copySteps]
  split
  · rename_i h
    have lt := UInt64.lt_iff_toNat_lt.mp h
    have inc := advanceIndex h
    let u := a.set dst (a.get (dst-sz))
    have same : u.data.size = a.data.size := by simp [u,LinU64Buf.set]
    obtain ⟨eq,rd⟩ := copySteps_ok u sz (dst+1) stop (by omega) (by omega) (by omega)
    refine ⟨eq.trans same,fun j hj => ?_⟩
    rw [rd j (by omega)]
    unfold u mirror
    split
    · rename_i m
      have sub := UInt64.toNat_sub_of_le j sz (UInt64.le_iff_toNat_le.mpr (by omega))
      rw [set_step _ _ _ _ (by omega)]
      simp only [← UInt64.toNat_inj]
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    · rw [set_step _ _ _ _ (by omega)]
      simp only [← UInt64.toNat_inj]
      split
      · rename_i e; rw [UInt64.toNat_inj.mp e,ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]
  · rename_i h
    refine ⟨rfl,fun j _ => ?_⟩
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
    rw [mirror,ite_eq_right (by omega)]
termination_by stop.toNat - dst.toNat
decreasing_by exact advanceLt (by assumption)

private structure Track (P : UInt64 → UInt8 → UInt64 → Prop) (off b : UInt64)
    (t₀ : LinBuf) (s₀ : LinU64Buf) (t : LinBuf) (s : LinU64Buf)
    : Prop extends State P off.toNat b.toNat t₀ s₀ t s where
  ts : 5120 ≤ t.data.size
  ss : 5120 ≤ s.data.size
  room : off.toNat + 2^b.toNat ≤ 5120

private theorem seed {P : UInt64 → UInt8 → UInt64 → Prop} {off : UInt64} {t : LinBuf} {s : LinU64Buf}
    (ts : 5120 ≤ t.data.size) (ss : 5120 ≤ s.data.size)
    (room : off.toNat < 5120) (fallback : ∀ w v, P w 128 v) :
    Track P off 0 t s (t.setByte off 128) s := by
  have eq : (t.setByte off 128).data.size = t.data.size := by simp [LinBuf.setByte,show off.toNat < t.data.size by omega]
  refine ⟨⟨eq,rfl,fun word => ?_,fun j hj out => ?_⟩,by omega,ss,by simp;omega⟩
  · simp only [UInt64.toNat_zero,Nat.pow_zero,Nat.mod_one,Nat.add_zero,UInt64.ofNat_toNat]
    rw [set_total _ _ _ _ (by omega) (by omega),ite_eq_left rfl]
    exact fallback _ _
  · simp only [UInt64.toNat_zero,Nat.pow_zero] at out
    rw [set_total _ _ _ _ (by omega) (by omega),ite_eq_right (fun e => by have := UInt64.toNat_inj.mpr e;omega)]
    exact ⟨rfl,rfl⟩

private theorem grow {P off prev t₀ s₀ t s}
    (st : Track P off prev t₀ s₀ t s) (hm : prev.toNat < 12)
    (room : off.toNat + 2^(prev.toNat+1) ≤ 5120) :
    Track P off (prev+1) t₀ s₀ (widenTotalsContig t off (1 <<< prev))
      (widenStepsContig s off (1 <<< prev)) := by
  let sz : UInt64 := 1 <<< prev
  have power : sz.toNat = 2^prev.toNat := pow_shift (by omega)
  have inc : (prev+1).toNat = prev.toNat+1 := advanceIndex (stop := 12) hm
  have pos := Nat.two_pow_pos prev.toNat
  rw [Nat.pow_succ] at room
  have mid : (off+sz).toNat = off.toNat+sz.toNat := by rw [UInt64.toNat_add];omega
  have stop : (off+sz+sz).toNat = off.toNat+sz.toNat+sz.toNat := by rw [UInt64.toNat_add];omega
  have := st.ts
  have := st.ss
  obtain ⟨et,rt⟩ := copyTotals_ok t sz (off+sz) (off+sz+sz) (by omega) (by omega) (by omega)
  obtain ⟨es,rs⟩ := copySteps_ok s sz (off+sz) (off+sz+sz) (by omega) (by omega) (by omega)
  rw [widenTotals_eq t off sz,widenSteps_eq s off sz]
  refine ⟨⟨et.trans st.bytes,es.trans st.words,fun word => ?_,fun j hj out => ?_⟩,
    et.symm ▸ st.ts,es.symm ▸ st.ss,by rw [inc,Nat.pow_succ];exact room⟩
  · let x := word.toNat % 2^(prev+1).toNat
    let j := UInt64.ofNat (off.toNat+x)
    have small : x < sz.toNat*2 := by
      unfold x;rw [inc,Nat.pow_succ,← power];exact Nat.mod_lt _ (by omega)
    have ej : j.toNat = off.toNat+x := by unfold j;rw [UInt64.toNat_ofNat'];omega
    have low : word.toNat % 2^prev.toNat = x % sz.toNat := by
      unfold x;rw [power,inc,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    have idx : mirror sz (off+sz) (off+sz+sz) j = .ofNat (off.toNat+word.toNat % 2^prev.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [low,UInt64.toNat_ofNat',mirror]
      split
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),Nat.mod_eq_sub_mod (by omega : sz.toNat ≤ x),Nat.mod_eq_of_lt (by omega : x-sz.toNat < sz.toNat)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : x < sz.toNat)];omega
    dsimp only
    rw [rt j (by omega),rs j (by omega),idx]
    exact st.slots word
  · rw [inc,Nat.pow_succ] at out
    rw [rt j (by omega),rs j (by omega),mirror,ite_eq_right (by omega)]
    exact st.outside j hj (by omega)

private theorem storeEntry {P off b t₀ s₀ t s r} {i : UInt64}
    (st : Track P off b t₀ s₀ t s) (hi : i.toNat < 2^b.toNat)
    (good : Good P i b r) :
    let z := writeEntry t s (off+i) r
    Track P off b t₀ s₀ z.1 z.2 := by
  have := st.ts
  have := st.ss
  have := st.room
  have ep : (off+i).toNat = off.toNat+i.toNat := by rw [UInt64.toNat_add];omega
  have et : (t.setByte (off+i) r.1).data.size = t.data.size := by
    rw [LinBuf.setByte,ite_eq_left (by omega)];simp
  have es : (s.set (off+i) r.2.1).data.size = s.data.size := by simp [LinU64Buf.set]
  refine ⟨⟨et.trans st.bytes,es.trans st.words,fun word => ?_,fun j hj out => ?_⟩,
    et.symm ▸ st.ts,es.symm ▸ st.ss,st.room⟩
  · let j := UInt64.ofNat (off.toNat + word.toNat % 2^b.toNat)
    have lt := Nat.mod_lt word.toNat (Nat.two_pow_pos b.toNat)
    have ej : j.toNat = off.toNat + word.toNat % 2^b.toNat := by unfold j;rw [UInt64.toNat_ofNat'];omega
    dsimp only [writeEntry]
    rw [set_total _ _ j _ (by omega) (by omega),set_step _ _ j _ (by omega)]
    simp only [← UInt64.toNat_inj]
    split
    · apply good.2
      have e : word.toNat % 2^b.toNat = i.toNat := by omega
      rw [← Nat.mod_mod_of_dvd word.toNat (Nat.pow_dvd_pow 2 good.1),e]
    · exact st.slots word
  · dsimp only [writeEntry]
    rw [set_total _ _ j _ (by omega) (by omega),set_step _ _ j _ (by omega)]
    have ne : off+i ≠ j := fun e => by have := UInt64.toNat_inj.mpr e;omega
    rw [ite_eq_right ne,ite_eq_right ne]
    exact st.outside j hj out

private structure Span (xs : List Nat) (w k stop : UInt64) : Prop where
  pos : 0 < w.toNat
  width : w.toNat ≤ 12
  lo : start xs w.toNat ≤ k.toNat
  hi : stop.toNat = start xs (w.toNat+1)

private theorem spanStart {a xs} {base w : UInt64} (h : CodeValid a base.toNat xs)
    (p : 0 < w.toNat) (m : w.toNat ≤ 12) :
    Span xs w (firstAt a base w) (firstAt a base (w+1)) := by
  have bb : base.toNat ≤ 610 := by rcases h.fits.1 with e|e <;> omega
  have inc : (w+1).toNat = w.toNat+1 := advanceIndex (stop := 13) (show w.toNat < 13 by omega)
  exact ⟨p,m,by rw [first_eq h.head bb (by omega)];exact Nat.le_refl _,
    (first_eq h.head bb (by omega)).trans (by rw [inc])⟩

private theorem nextSpan {xs w k stop} (r : Span xs w k stop) (lt : k < stop) :
    Span xs w (k+1) stop := ⟨r.pos,r.width,by have := r.lo;rw [advanceIndex lt];omega,r.hi⟩

private def Canon (xs : List Nat) (w word sym : UInt64) :=
  word.toNat < 2^w.toNat ∧ Token xs word.toNat 0 sym.toNat w.toNat

private theorem canonicalRow {a xs} {base w k stop : UInt64} (h : CodeValid a base.toNat xs)
    (r : Span xs w k stop) (lt : k < stop) :
    Canon xs w (codeWordAt a base k) (symbolAt a base k) := by
  have m := r.width
  have hi := r.hi
  have lo := r.lo
  have lt' := UInt64.lt_iff_toNat_lt.mp lt
  have le := start_le xs (w.toNat+1)
  obtain ⟨bb,c,l⟩ := h.fits.bounds
  have e := (bounds h.tree r.pos (by omega)).2.2
  have row := h.rows w.toNat r.pos (by omega) (k.toNat - start xs w.toNat) (by omega)
  simp only [Row,Nat.add_sub_of_le lo] at row
  have small : read16 a (base.toNat+34+cap base.toNat+k.toNat) < 2^w.toNat := by
    rw [row.1];exact HuffEnc.reversed_lt ..
  have sw : (symbolAt a base k).toNat = read16 a (base.toNat+34+k.toNat) := by
    simp only [symbolAt,UInt16.toNat_toUInt64,read_get,UInt64.toNat_add,UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have cw : (codeWordAt a base k).toNat = read16 a (base.toNat+34+cap base.toNat+k.toNat) := by
    simp only [codeWordAt,UInt16.toNat_toUInt64,read_get,UInt64.toNat_add,UInt64.reduceToNat,capacity_eq]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [cw];exact small,r.pos,?_⟩
  rw [sw,cw,Digits,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt small]
  exact row.2

-- Concatenation is injective on the product of these two finite intervals.
private theorem joinWords {x y w n b : UInt64}
    (hx : x.toNat < 2^w.toNat) (hy : y.toNat < 2^n.toNat)
    (sum : b.toNat = w.toNat+n.toNat) (bound : b.toNat ≤ 12) :
    let i := x + (y <<< w)
    i.toNat < 2^b.toNat ∧ i.toNat % 2^w.toNat = x.toNat ∧ i.toNat / 2^w.toNat = y.toNat := by
  have hi : x.toNat + y.toNat*2^w.toNat < 2^b.toNat := by
    rw [sum,Nat.add_comm w.toNat,Nat.pow_add]
    have := Nat.mul_le_mul_right (2^w.toNat) hy
    rw [Nat.succ_mul] at this
    omega
  have : 2^b.toNat ≤ 4096 := Nat.pow_le_pow_right (by decide) bound
  have val : (x + (y <<< w)).toNat = x.toNat + y.toNat*2^w.toNat := by
    rw [UInt64.toNat_add,UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt (by omega : w.toNat < 64),
      Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [val,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hx,Nat.zero_add]
  exact ⟨hi,rfl,rfl⟩

private theorem backGood {ds} {b i sym : UInt64}
    (pf : prefixFree (HuffEnc.canonical ds) = true)
    (tok : Token ds i.toNat 0 sym.toNat b.toNat) (m : b.toNat ≤ 10) (lt : sym < 30) :
    Good (BackEntry ds) i b (numberRecipe (Alphabet.dist.payload sym) b b 0) := by
  have pl := dist_payload (sym := sym) lt
  have := tok.1
  have := pl.width
  refine ⟨Nat.le_refl _,fun word eq => .inr ?_⟩
  obtain ⟨tot,_,_,_,val⟩ := number_fields word (w := b) (width := b) 0 (by omega) pl.width
  rw [ite_eq_left rfl] at tot
  refine ⟨by rw [tot];omega,by rw [tot];omega,
    distance_read tok pf pl eq (by simp [numberRecipe]) (by omega) ?_ ?_⟩
  · rw [tot,Nat.zero_add];omega
  · rw [Nat.zero_add];exact val

private theorem backRows_ok {a ds b k stop t₀ s₀ t s}
    (d : CodeValid a 610 ds) (r : Span ds b k stop) (m : b.toNat ≤ 10)
    (st : Track (BackEntry ds) BACK_OFF b t₀ s₀ t s) :
    let z := backRows a t s b k stop
    z.1 = a ∧ Track (BackEntry ds) BACK_OFF b t₀ s₀ z.2.1 z.2.2 := by
  rw [backRows]
  split
  · rename_i lt
    have row := canonicalRow (base := DIST_OFF) d r lt
    dsimp only
    split
    · rename_i small
      exact backRows_ok d (nextSpan r lt) m (storeEntry st row.1
        (backGood (built_prefixFree d.built) row.2 m small))
    · exact backRows_ok d (nextSpan r lt) m st
  · exact ⟨rfl,st⟩
termination_by stop.toNat - k.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private theorem backLevels_ok {a ds t₀ s₀ t s} {most prev : UInt64}
    (d : CodeValid a 610 ds) (bound : most.toNat ≤ 10) (le : prev.toNat ≤ most.toNat)
    (st : Track (BackEntry ds) BACK_OFF prev t₀ s₀ t s) :
    let z := backLevels a t s most prev
    z.1 = a ∧ Track (BackEntry ds) BACK_OFF most t₀ s₀ z.2.1 z.2.2 := by
  rw [backLevels]
  split
  · rename_i lt
    have p : prev.toNat < most.toNat := lt
    have inc := advanceIndex lt
    have room : 2^(prev.toNat+1) ≤ 1024 := Nat.pow_le_pow_right (by decide)
      (by omega : prev.toNat+1 ≤ 10)
    have wide := grow st (by omega) (by change 4096+_ ≤ 5120;omega)
    have row := backRows_ok d (spanStart (base := DIST_OFF) (w := prev+1) d
      (by omega) (by omega)) (by omega) wide
    have res := backLevels_ok (row.1.symm ▸ d) (prev := prev+1) bound (by omega) row.2
    exact ⟨res.1.trans row.1,res.2⟩
  · rename_i ge
    have eq : prev = most := UInt64.le_antisymm le (UInt64.not_lt.mp ge)
    exact ⟨rfl,eq ▸ st⟩
termination_by most.toNat - prev.toNat
decreasing_by all_goals exact advanceLt (by assumption)

def Blank (t : LinBuf) (off n : Nat) :=
  ∀ j, j < n → t.getByte (.ofNat (off+j)) = 128

private theorem fillBackFromAny {a ds a'} {most : UInt64} {t t' : LinBuf} {s s' : LinU64Buf}
    (bound : most.toNat ≤ 10) (h : CodeValid a 610 ds) (ts : 5120 ≤ t.data.size) (ss : 5120 ≤ s.data.size)
    (eq : fillBack a t s most = (a',t',s')) :
    a' = a ∧ t'.data.size = t.data.size ∧ s'.data.size = s.data.size ∧
    BackTableSound ds most.toNat t' s' ∧ (Blank t 0 4096 → Blank t' 0 4096) := by
  have init := seed (P := BackEntry ds) (off := BACK_OFF) ts ss (by decide) (fun _ _ => .inl rfl)
  have ok := backLevels_ok h bound (Nat.zero_le _) init
  unfold fillBack at eq
  rw [eq] at ok
  refine ⟨ok.1,ok.2.bytes,ok.2.words,ok.2.slots,fun old j hj => ?_⟩
  have ej : (UInt64.ofNat (0+j)).toNat = j := by rw [UInt64.toNat_ofNat'];omega
  exact (ok.2.outside (.ofNat (0+j)) (by omega) (.inl (by change _ < 4096;omega))).1.trans (old j hj)

theorem fillBack_sound {a ds a'} {most : UInt64} {t t' : LinBuf} {s s' : LinU64Buf}
    (bound : most.toNat ≤ 10) (h : CodeValid a 610 ds) (ts : 5120 ≤ t.data.size) (ss : 5120 ≤ s.data.size)
    (_blank : Blank t 4096 1024) (eq : fillBack a t s most = (a',t',s')) :
    a' = a ∧ t'.data.size = t.data.size ∧ s'.data.size = s.data.size ∧
    BackTableSound ds most.toNat t' s' ∧ (Blank t 0 4096 → Blank t' 0 4096) := by
  exact fillBackFromAny bound h ts ss eq

private abbrev MainState (ls ds : List Nat) (b : UInt64) := Track (MainEntry ls ds) 0 b

private theorem mainStore {ls ds b t₀ s₀ t s r} {i : UInt64}
    (st : MainState ls ds b t₀ s₀ t s) (hi : i.toNat < 2^b.toNat)
    (good : Good (MainEntry ls ds) i b r) :
    let z := writeEntry t s i r
    MainState ls ds b t₀ s₀ z.1 z.2 := by
  simpa only [UInt64.zero_add] using storeEntry st hi good

private theorem pairGood {ls ds} {x y w n b lit sym : UInt64}
    (pf : prefixFree (HuffEnc.canonical ls) = true)
    (a : Canon ls w x lit) (d : Canon ls n y sym)
    (small : lit.toNat < 256) (lim : sym.toNat < 256)
    (sum : b.toNat = w.toNat+n.toNat) (bound : b.toNat ≤ 12) :
    let i := x + (y <<< w)
    i.toNat < 2^b.toNat ∧ Good (MainEntry ls ds) i b
      (b.toUInt8,mkLiteralStep (lit+sym*256).toUInt16 2,b) := by
  let i := x + (y <<< w)
  obtain ⟨hi,lo,up⟩ := joinWords a.1 d.1 sum bound
  have tok : Token ls i.toNat 0 lit.toNat w.toNat := by
    unfold Token Digits;rw [Nat.pow_zero,Nat.div_one,lo,← Nat.mod_eq_of_lt a.1]
    simpa only [Token,Digits,Nat.pow_zero,Nat.div_one] using a.2
  have next : Token ls i.toNat w.toNat sym.toNat n.toNat := by
    unfold Token Digits;rw [up];simpa only [Token,Digits,Nat.pow_zero,Nat.div_one] using d.2
  have p := tok.1
  have q := next.1
  have we : b.toUInt8.toNat = b.toNat := by rw [UInt64.toNat_toUInt8];omega
  refine ⟨hi,Nat.le_refl _,fun word eq => .inr (.inr ?_)⟩
  dsimp only at eq ⊢
  rw [we]
  refine ⟨by omega,by omega,?_,?_,?_,.inl ⟨?_,stepNumber_mkLiteralStep ..,fun bits win => ?_⟩⟩
  all_goals simp only [mkLiteralStep,stepRun_mkStep,stepBase_mkStep,stepCount_mkStep] <;> try decide
  have pair : (lit+sym*256).toUInt16.toNat = lit.toNat+sym.toNat*256 := by
    simp only [UInt64.toNat_toUInt16,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat];omega
  right
  refine ⟨by rw [stepCount_mkStep];rfl,w.toNat,p,by omega,?_,?_⟩
  · rw [stepLow_mkStep,pair,show (lit.toNat+sym.toNat*256)%256 = lit.toNat by omega]
    simpa using tok.read pf win eq (by omega) (by omega)
  · rw [stepLow_mkStep,pair,show (lit.toNat+sym.toNat*256)/256 = sym.toNat by omega, sum]
    exact next.read pf win eq (by omega) (by omega)

private theorem pairLow_ok {a ls ds t₀ s₀ t s w n y sym k stop} {b : UInt64}
    (h : CodeValid a 0 ls) (r : Span ls w k stop)
    (second : Canon ls n y sym) (lim : sym.toNat < 256)
    (sum : b.toNat = w.toNat+n.toNat) (bound : b.toNat ≤ 12)
    (st : MainState ls ds b t₀ s₀ t s) :
    let z := pairLow a t s b w y sym k stop
    z.1 = a ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2 := by
  rw [pairLow]
  split
  · rename_i lt
    dsimp only
    split
    · rename_i small
      have ok := pairGood (ds := ds) (built_prefixFree h.built)
        (canonicalRow (base := 0) h r lt) second small lim sum bound
      exact pairLow_ok h (nextSpan r lt) second lim sum bound (mainStore st ok.1 ok.2)
    · exact ⟨rfl,st⟩
  · exact ⟨rfl,st⟩
termination_by stop.toNat - k.toNat
decreasing_by exact advanceLt (by assumption)

private theorem pairHigh_ok {a ls ds t₀ s₀ t s n k stop} {b w : UInt64}
    (h : CodeValid a 0 ls) (r : Span ls n k stop) (pos : 0 < w.toNat)
    (sum : b.toNat = w.toNat+n.toNat) (bound : b.toNat ≤ 12)
    (st : MainState ls ds b t₀ s₀ t s) :
    let z := pairHigh a t s b w k stop
    z.1 = a ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2 := by
  rw [pairHigh]
  split
  · rename_i lt
    dsimp only
    split
    · rename_i small
      have row := pairLow_ok h (spanStart (base := 0) h pos (by omega))
        (canonicalRow (base := 0) h r lt) small sum bound st
      have res := pairHigh_ok (row.1.symm ▸ h) (nextSpan r lt) pos sum bound row.2
      exact ⟨res.1.trans row.1,res.2⟩
    · exact ⟨rfl,st⟩
  · exact ⟨rfl,st⟩
termination_by stop.toNat - k.toNat
decreasing_by exact advanceLt (by assumption)

private theorem pairWidths_ok {a ls ds t₀ s₀ t s} {b w : UInt64}
    (h : CodeValid a 0 ls) (pos : 0 < w.toNat) (bound : b.toNat ≤ 12)
    (st : MainState ls ds b t₀ s₀ t s) :
    let z := pairWidths a t s b w
    z.1 = a ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2 := by
  rw [pairWidths]
  split
  · rename_i lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    have sub := UInt64.toNat_sub_of_le b w (UInt64.le_of_lt lt)
    have row := pairHigh_ok h (spanStart (base := 0) (w := b-w) h (by omega) (by omega))
      pos (by omega) bound st
    have res := pairWidths_ok (row.1.symm ▸ h) (w := w+1) (by rw [advanceIndex lt];omega) bound row.2
    exact ⟨res.1.trans row.1,res.2⟩
  · exact ⟨rfl,st⟩
termination_by b.toNat - w.toNat
decreasing_by exact advanceLt (by assumption)

private theorem preserved {a z base xs} (h : CodeValid a base xs) (f : Frame a z 708) :
    CodeValid z base xs := by
  obtain ⟨bb,c,l⟩ := h.fits.bounds
  refine ⟨h.fits,h.valid,h.tree,h.built,fun j hj => ?_,fun w p m k hk => ?_⟩
  · rw [f.2 _ (by omega),f.2 _ (by omega)]
    exact h.head j hj
  · have le := start_le xs (w+1)
    rw [(bounds h.tree p m).2.2] at le
    unfold Row
    dsimp only
    rw [f.2 _ (by omega),f.2 _ (by omega)]
    exact h.rows w p m k hk

-- A scratch record certifies a complete length field, including extra
-- bits. No facts about the distribution or uniqueness of runs are needed.
private structure Short (ls : List Nat) (x used bytes : Nat) : Prop where
  fits : x < 2^used
  width : used ≤ 12
  lower : 3 ≤ bytes
  upper : bytes ≤ 32
  read : ∀ {word bits total}, Window word bits total → used ≤ total →
    word.toNat % 2^used = x → FieldRead ls lenBase bits 0 used bytes

private structure Bank (ls : List Nat) (a₀ a : LinU16Buf) (count : UInt64) : Prop where
  frame : Frame a₀ a 708
  size : 768 ≤ a.data.size
  limit : count.toNat ≤ 30
  records : ∀ r : UInt64, r < count →
    let i := 708 + 2*r.toNat
    Short ls (read16 a i) (read16 a (i+1) / 256) (read16 a (i+1) % 256)

private theorem pushRun {ls a₀ a count} {x used bytes : UInt64}
    (bank : Bank ls a₀ a count) (lt : count < 30)
    (ok : Short ls x.toNat used.toNat bytes.toNat) :
    Bank ls a₀ ((a.set (runIndex count) x.toUInt16).set (runIndex count+1)
      (used*256+bytes).toUInt16) (count+1) := by
  have n : count.toNat < 30 := lt
  have inc := advanceIndex lt
  have i : (runIndex count).toNat = 708+2*count.toNat := by
    simp only [runIndex,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat];omega
  have j : (runIndex count+1).toNat = 708+2*count.toNat+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one];omega
  have sz := bank.size
  have hx := ok.fits
  have := ok.upper
  have := ok.width
  have : 2^used.toNat ≤ 4096 := Nat.pow_le_pow_right (by decide) ok.width
  have pack : (used*256+bytes).toUInt16.toNat = used.toNat*256+bytes.toNat := by
    simp only [UInt64.toNat_toUInt16,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat];omega
  refine ⟨(bank.frame.set (by omega)).set (by omega),by rw [size_set,size_set];exact sz,by omega,?_⟩
  intro r hr
  have rr := UInt64.lt_iff_toNat_lt.mp hr
  dsimp only
  simp only [read_set (a := a.set (runIndex count) x.toUInt16) (i := runIndex count+1) (by rw [size_set];omega),
    read_set (a := a) (i := runIndex count) (by omega),i,j]
  by_cases e : r.toNat = count.toNat
  · simp only [e,ite_eq_right (by omega : 708+2*count.toNat ≠ 708+2*count.toNat+1),
      ↓reduceIte,pack,UInt64.toNat_toUInt16,Nat.mod_eq_of_lt (by omega : x.toNat < 65536)]
    rw [show (used.toNat*256+bytes.toNat)/256 = used.toNat by omega,
      show (used.toNat*256+bytes.toNat)%256 = bytes.toNat by omega]
    exact ok
  · repeat' first | rw [ite_eq_right (by omega)]
    exact bank.records r (UInt64.lt_iff_toNat_lt.mpr (by omega))

private theorem shortRun {ls p} {sym : UInt64} {word w used x : UInt64}
    (pf : prefixFree (HuffEnc.canonical ls) = true) (c : Canon ls w word sym)
    (pl : Payload lenBase sym.toNat p 3 258 5)
    (sum : used.toNat = w.toNat+p.toUInt8.toNat) (bound : used.toNat ≤ 12)
    (lt : x < 1 <<< p.toUInt8.toUInt64) (small : ¬ STEP_SHORT < (payloadBase p).toUInt64+x) :
    Short ls (word+(x <<< w)).toNat used.toNat ((payloadBase p).toUInt64+x).toNat := by
  have xe : x.toNat < 2^p.toUInt8.toUInt64.toNat := by
    rw [← pow_shift (by rw [UInt8.toNat_toUInt64];have := pl.width;omega)]
    exact lt
  obtain ⟨fit,lo,hi⟩ := joinWords c.1 xe sum bound
  have xl : x.toNat < 32 := Nat.lt_of_lt_of_le xe
    (Nat.pow_le_pow_right (n := 2) (by decide) (show p.toUInt8.toUInt64.toNat ≤ 5 from pl.width))
  have base := (payloadBase p).toNat_lt
  have run : ((payloadBase p).toUInt64+x).toNat = (payloadBase p).toNat+x.toNat := by
    rw [UInt64.toNat_add,UInt16.toNat_toUInt64];omega
  have := pl.lower
  refine ⟨fit,bound,by omega,UInt64.not_lt.mp small,?_⟩
  intro input bits total win le eq
  have low : input.toNat % 2^w.toNat = word.toNat % 2^w.toNat := by
    rw [← Nat.mod_mod_of_dvd input.toNat (Nat.pow_dvd_pow 2 (by omega : w.toNat ≤ used.toNat)),
      eq,lo,Nat.mod_eq_of_lt c.1]
  have high : Digits input.toNat w.toNat p.toUInt8.toNat = x.toNat := by
    rw [Digits,← modDiv,← Nat.pow_add,← sum,eq,hi]
  have rd := field_read c.2 pf pl win low (by simp) (by omega)
  rw [Nat.zero_add,← sum,high,← run] at rd
  exact rd

private theorem expandRuns_ok {ls a₀ a count} {word w used base x stop : UInt64}
    (bank : Bank ls a₀ a count)
    (valid : ∀ v, v < stop → ¬ STEP_SHORT < base+v →
      Short ls (word+(v <<< w)).toNat used.toNat (base+v).toNat) :
    let z := expandRuns a word w used base x stop count
    Bank ls a₀ z.1 z.2 := by
  rw [expandRuns]
  split
  · rename_i lt
    split
    · exact bank
    rename_i le
    split
    · rename_i room
      exact expandRuns_ok (x := x+1) (pushRun bank room (valid x lt le)) valid
    · exact bank
  · exact bank
termination_by stop.toNat - x.toNat
decreasing_by exact advanceLt (by assumption)

private theorem literalRows_ok {a ls ds t₀ s₀ t s b k stop}
    (h : CodeValid a 0 ls) (r : Span ls b k stop)
    (st : MainState ls ds b t₀ s₀ t s) :
    let z := literalRows a t s b k stop
    z.1 = a ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2.1 ∧ Span ls b z.2.2.2 stop := by
  rw [literalRows]
  split
  · rename_i lt
    dsimp only
    split
    · rename_i small
      have row := canonicalRow (base := 0) h r lt
      exact literalRows_ok h (nextSpan r lt) (mainStore st row.1
        (literal_good (built_prefixFree h.built) r.width row.2 small (Nat.le_refl _) (Nat.le_refl _)))
    · exact ⟨rfl,st,r⟩
  · exact ⟨rfl,st,r⟩
termination_by stop.toNat - k.toNat
decreasing_by exact advanceLt (by assumption)

private theorem lengthRows_ok {a₀ a ls ds t₀ s₀ t s b k stop count} {most : UInt64}
    (h : CodeValid a₀ 0 ls) (r : Span ls b k stop) (bound : most.toNat ≤ 12)
    (bank : Bank ls a₀ a count) (st : MainState ls ds b t₀ s₀ t s) :
    let z := lengthRows a t s b most k stop count
    Bank ls a₀ z.1 z.2.2.2 ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2.1 := by
  rw [lengthRows]
  split
  · rename_i lt
    dsimp only
    split
    · rename_i guard
      simp only [Bool.and_eq_true,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat] at guard
      have row := canonicalRow (base := 0) (preserved h bank.frame) r lt
      have pl := len_payload (sym := symbolAt a 0 k) guard.1 (by omega)
      have pf := built_prefixFree h.built
      have upd := mainStore st row.1 (length_good pf r.width row.2 pl (Nat.le_refl _) (Nat.le_refl _))
      split
      · rename_i ok
        have used := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)
        have add : (b+(Alphabet.lit.payload (symbolAt a 0 k)).toUInt8.toUInt64).toNat =
            b.toNat + (Alphabet.lit.payload (symbolAt a 0 k)).toUInt8.toNat := by
          have := r.width
          have := pl.width
          rw [UInt64.toNat_add,UInt8.toNat_toUInt64];omega
        have next := expandRuns_ok (x := 0) bank
          (fun v => shortRun (x := v) pf row pl add (by omega))
        exact lengthRows_ok h (nextSpan r lt) bound next upd
      · exact lengthRows_ok h (nextSpan r lt) bound bank upd
    · exact lengthRows_ok h (nextSpan r lt) bound bank st
  · exact ⟨bank,st⟩
termination_by stop.toNat - k.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private theorem matchGood {ls ds} {x used bytes sym y n b : UInt64}
    (pf : prefixFree (HuffEnc.canonical ds) = true)
    (run : Short ls x.toNat used.toNat bytes.toNat)
    (d : Canon ds n y sym) (lim : sym < 30)
    (guard : STEP_MIN_DIST ≤ payloadBase (Alphabet.dist.payload sym))
    (sum : b.toNat = used.toNat+n.toNat) (bound : b.toNat ≤ 12) :
    let i := x + (y <<< used)
    i.toNat < 2^b.toNat ∧ Good (MainEntry ls ds) i b
      (numberRecipe (Alphabet.dist.payload sym) b b bytes.toUInt8) := by
  let i := x + (y <<< used)
  obtain ⟨hi,lo,up⟩ := joinWords run.fits d.1 sum bound
  have dt : Token ds i.toNat used.toNat sym.toNat n.toNat := by
    unfold Token Digits;rw [up];simpa only [Token,Digits,Nat.pow_zero,Nat.div_one] using d.2
  have pl := dist_payload (sym := sym) lim
  have := dt.1
  have := pl.width
  have := run.lower
  have := run.upper
  have rn : bytes.toUInt8.toNat = bytes.toNat := by rw [UInt64.toNat_toUInt8];omega
  have nz : bytes.toUInt8 ≠ 0 := fun e => by rw [e,UInt8.toNat_zero] at rn;omega
  refine ⟨hi,Nat.le_refl _,fun word eq => .inr (.inr ?_)⟩
  change word.toNat % 2^b.toNat = i.toNat % 2^b.toNat at eq
  obtain ⟨tot,c,r,base,v⟩ := number_fields word (w := b) (width := b) bytes.toUInt8 bound pl.width
  rw [ite_eq_right nz,Nat.zero_add,sum] at tot
  rw [sum] at v
  have dist := distance_read dt pf pl eq (by omega) (by omega) tot v
  rw [c,r,base,UInt8.toNat_toUInt64,rn,UInt16.toNat_toUInt64]
  refine ⟨by omega,by omega,by decide,run.upper,guard,.inr
    ⟨rfl,run.lower,used.toNat,dist,fun bits win => run.read win (by omega) ?_⟩⟩
  have dvd := Nat.pow_dvd_pow 2 (by omega : used.toNat ≤ b.toNat)
  rw [← Nat.mod_mod_of_dvd word.toNat dvd,eq,Nat.mod_mod_of_dvd _ dvd,lo]

private theorem distanceRows_ok {a ls ds t₀ s₀ t s n k stop} {b x used bytes : UInt64}
    (d : CodeValid a 610 ds) (r : Span ds n k stop)
    (run : Short ls x.toNat used.toNat bytes.toNat)
    (sum : b.toNat = used.toNat+n.toNat) (bound : b.toNat ≤ 12)
    (st : MainState ls ds b t₀ s₀ t s) :
    let z := distanceRows a t s b x used bytes k stop
    z.1 = a ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2 := by
  rw [distanceRows]
  split
  · rename_i lt
    dsimp only
    split
    · rename_i small
      split
      · rename_i guard
        have ok := matchGood (built_prefixFree d.built) run
          (canonicalRow (base := DIST_OFF) d r lt) small guard sum bound
        exact distanceRows_ok d (nextSpan r lt) run sum bound (mainStore st ok.1 ok.2)
      · exact distanceRows_ok d (nextSpan r lt) run sum bound st
    · exact distanceRows_ok d (nextSpan r lt) run sum bound st
  · exact ⟨rfl,st⟩
termination_by stop.toNat - k.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private theorem unpackRun {a₀ a ls count r} (bank : Bank ls a₀ a count) (lt : r < count) :
    let i := runIndex r
    let packed := (a.get (i+1)).toUInt64
    Short ls (a.get i).toUInt64.toNat (packed >>> 8).toNat (packed % 256).toNat := by
  have ok := bank.records r lt
  have small : r.toNat < 30 := by
    have rr := UInt64.lt_iff_toNat_lt.mp lt
    have := bank.limit
    omega
  have i : (runIndex r).toNat = 708+2*r.toNat := by
    simp only [runIndex,UInt64.toNat_add,UInt64.toNat_mul,UInt64.reduceToNat];omega
  have j : (runIndex r+1).toNat = 708+2*r.toNat+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one];omega
  dsimp only
  rw [UInt64.toNat_shiftRight,UInt64.toNat_mod,Nat.shiftRight_eq_div_pow]
  simp only [UInt16.toNat_toUInt64,read_get,j,i]
  exact ok

private theorem matchRuns_ok {a₀ a ls ds t₀ s₀ t s count} {b r : UInt64}
    (d : CodeValid a 610 ds) (bank : Bank ls a₀ a count) (bound : b.toNat ≤ 12)
    (st : MainState ls ds b t₀ s₀ t s) :
    let z := matchRuns a t s b r count
    z.1 = a ∧ MainState ls ds b t₀ s₀ z.2.1 z.2.2 := by
  rw [matchRuns]
  split
  · rename_i lt
    dsimp only
    split
    · rename_i go
      have := UInt64.lt_iff_toNat_lt.mp go
      have sub := UInt64.toNat_sub_of_le b _ (UInt64.le_of_lt go)
      have row := distanceRows_ok d (spanStart (base := DIST_OFF) (w := b-((a.get (runIndex r+1)).toUInt64 >>> 8)) d
        (by omega) (by omega)) (unpackRun bank lt) (by omega) bound st
      have res := matchRuns_ok (r := r+1) (row.1.symm ▸ d) (row.1.symm ▸ bank) bound row.2
      exact ⟨res.1.trans row.1,res.2⟩
    · exact matchRuns_ok (r := r+1) d bank bound st
  · exact ⟨rfl,st⟩
termination_by count.toNat - r.toNat
decreasing_by all_goals exact advanceLt (by assumption)

private theorem mainLevels_ok {a₀ a ls ds t₀ s₀ t s count} {most prev : UInt64}
    (h : CodeValid a₀ 0 ls) (d : CodeValid a₀ 610 ds)
    (bound : most.toNat ≤ 12) (le : prev.toNat ≤ most.toNat)
    (bank : Bank ls a₀ a count) (st : MainState ls ds prev t₀ s₀ t s) :
    let z := mainLevels a t s most prev count
    Frame a₀ z.1 708 ∧ MainState ls ds most t₀ s₀ z.2.1 z.2.2 := by
  rw [mainLevels]
  split
  · rename_i lt
    have := UInt64.lt_iff_toNat_lt.mp lt
    have inc := advanceIndex lt
    have room : 2^(prev.toNat+1) ≤ 4096 := Nat.pow_le_pow_right (by decide)
      (by omega : prev.toNat+1 ≤ 12)
    have wide := grow st (by omega) (by rw [UInt64.toNat_zero];omega)
    have lit := preserved h bank.frame
    have l := literalRows_ok lit (spanStart (base := 0) (w := prev+1) lit
      (by omega) (by omega)) wide
    have z := lengthRows_ok h l.2.2 bound (l.1.symm ▸ bank) l.2.1
    have p := pairWidths_ok (preserved h z.1.frame) (w := 1) (by decide) (by omega) z.2
    have m := matchRuns_ok (r := 0) (preserved d (p.1.symm ▸ z.1.frame))
      (p.1.symm ▸ z.1) (by omega) p.2
    exact mainLevels_ok h d bound (by omega) (m.1.symm ▸ p.1.symm ▸ z.1) m.2
  · rename_i ge
    have eq := UInt64.toNat_inj.mp (Nat.le_antisymm le (UInt64.not_lt.mp ge))
    exact ⟨bank.frame,eq ▸ st⟩
termination_by most.toNat - prev.toNat
decreasing_by exact advanceLt (by assumption)

theorem fillMain_sound {a ls ds a'} {t t' : LinBuf} {s s' : LinU64Buf} {most : UInt64}
    (h : CodeValid a 0 ls) (d : CodeValid a 610 ds) (sz : 768 ≤ a.data.size)
    (ts : 5120 ≤ t.data.size) (ss : 5120 ≤ s.data.size) (bound : most.toNat ≤ 12)
    (eq : fillMain a t s most = (a',t',s')) :
    Frame a a' 708 ∧ t'.data.size = t.data.size ∧ s'.data.size = s.data.size ∧
    MainTableSound ls ds most.toNat t' s' ∧
    (BackTableSound ds (most.toNat-2) t s → BackTableSound ds (most.toNat-2) t' s') := by
  have empty : Bank ls a a 0 :=
    ⟨Frame.refl ..,sz,by decide,fun r lt => False.elim (Nat.not_lt_zero r.toNat lt)⟩
  have init := seed (P := MainEntry ls ds) (off := 0) ts ss (by decide) (fun _ _ => .inl rfl)
  have res := mainLevels_ok h d bound (Nat.zero_le _) empty init
  unfold fillMain at eq
  rw [eq] at res
  obtain ⟨frame,st⟩ := res
  refine ⟨frame,st.bytes,st.words,st.slots,fun old word => ?_⟩
  have le : 2^most.toNat ≤ 4096 := Nat.pow_le_pow_right (by decide) bound
  have cap : 2^(most.toNat-2) ≤ 1024 := Nat.pow_le_pow_right (by decide) (by omega : most.toNat-2 ≤ 10)
  have := Nat.mod_lt word.toNat (Nat.two_pow_pos (most.toNat-2))
  let j := UInt64.ofNat (4096 + word.toNat % 2^(most.toNat-2))
  have ej : j.toNat = 4096 + word.toNat % 2^(most.toNat-2) := by unfold j;rw [UInt64.toNat_ofNat'];omega
  obtain ⟨et,es⟩ := st.outside j (by omega) (.inr (by rw [UInt64.toNat_zero];omega))
  dsimp only at et es ⊢
  rw [et,es]
  exact old word

theorem CodeValid.frame {a b xs} (h : CodeValid a 0 xs) (f : Frame a b 610) : CodeValid b 0 xs := by
  refine ⟨h.fits,h.valid,h.tree,h.built,fun j hj => ?_,fun w p m k hk => ?_⟩
  · rw [f.2 _ (by omega),f.2 _ (by omega)]
    exact h.head j hj
  · have le := start_le xs (w+1)
    rw [(bounds h.tree p m).2.2] at le
    have size : xs.length ≤ 288 := h.fits.2
    unfold Row
    dsimp only
    rw [f.2 _ (by change 0+34+288+_ < 610;omega),f.2 _ (by omega)]
    exact h.rows w p m k hk

structure StepTablesSound (ls ds : List Nat) (most : Nat) (a : LinU16Buf)
    (t : LinBuf) (s : LinU64Buf) : Prop where
  codes : 768 ≤ a.data.size
  totals : 5120 ≤ t.data.size
  steps : 5120 ≤ s.data.size
  lit : CodeValid a 0 ls
  dist : CodeValid a 610 ds
  main : MainTableSound ls ds most t s
  back : BackTableSound ds (most-2) t s

theorem buildStepTables_sound {lens a l z : LinU16Buf} {t u : LinBuf} {s v : LinU64Buf}
    {nl nd most : UInt64} {ls ds : List Nat} {ok : Bool}
    (sz : 768 ≤ a.data.size) (ts : 5120 ≤ t.data.size) (ss : 5120 ≤ s.data.size)
    (bound : most.toNat ≤ 12)
    (ll : Widths lens 0 ls) (dd : Widths lens nl.toNat ds)
    (hl : nl.toNat = ls.length) (hd : nd.toNat = ds.length)
    (sl : ls.length ≤ 288) (sd : ds.length ≤ 32)
    (eq : buildStepTables lens a t s nl nd most = (l,z,u,v,ok)) :
    l = lens ∧ (ok = true ↔ CodeAllowed ls 0 false ∧ CodeAllowed ds 610 false) ∧
      (ok = true → StepTablesSound ls ds most.toNat z u v) := by
  unfold buildStepTables at eq
  cases e : buildCode lens a 0 0 nl false with
  | mk l₁ pair =>
    obtain ⟨a₁,ok₁⟩ := pair
    rw [e] at eq
    obtain ⟨rfl,f,iff₁,v₁⟩ := buildCode_sound sz ⟨.inl rfl,sl⟩ ll hl e
    cases ok₁ with
    | false =>
      cases eq
      exact ⟨rfl,⟨by simp,fun h => iff₁.mpr h.1⟩,by simp⟩
    | true =>
      have sz₁ : 768 ≤ a₁.data.size := by rw [f.1];exact sz
      simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at eq
      cases ed : buildCode l₁ a₁ DIST_OFF nl nd false with
      | mk l₂ pair =>
        obtain ⟨a₂,ok₂⟩ := pair
        rw [ed] at eq
        obtain ⟨same,g,iff₂,v₂⟩ := buildCode_sound sz₁ ⟨.inr rfl,sd⟩ dd hd ed
        subst l₂
        have gate := iff₁.mp rfl
        by_cases yes : ok₂ = true
        · have lit := (v₁ rfl).frame g
          have dist := v₂ yes
          have size : 768 ≤ a₂.data.size := by rw [g.1];exact sz₁
          simp only [yes,Bool.not_true,Bool.false_eq_true,↓reduceIte] at eq
          cases eb : fillBack a₂ t s (backMost most) with
          | mk a₃ pair =>
            obtain ⟨t₁,s₁⟩ := pair
            rw [eb] at eq
            obtain ⟨same,st,sv,back,_⟩ := fillBackFromAny (by rw [backMost_nat];omega) dist ts ss eb
            rw [backMost_nat] at back
            subst a₃
            dsimp only at eq
            cases em : fillMain a₂ t₁ s₁ most with
            | mk a₄ pair =>
              obtain ⟨t₂,s₂⟩ := pair
              rw [em] at eq
              dsimp only at eq
              cases eq
              obtain ⟨frame,tt,ww,main,keep⟩ := fillMain_sound lit dist size (by omega) (by omega)
                bound em
              exact ⟨rfl,iff_of_true rfl ⟨gate,iff₂.mp yes⟩,fun _ =>
                ⟨by rw [frame.1];exact size,by omega,by omega,preserved lit frame,
                  preserved dist frame,main,keep back⟩⟩
        · simp only [Bool.eq_false_iff.mpr yes,Bool.not_false,↓reduceIte] at eq
          cases eq
          exact ⟨rfl,⟨by simp,fun h => False.elim (yes (iff₂.mpr h.2))⟩,by simp⟩

private theorem split_widths {a xs ys} (h : Widths a 0 (xs ++ ys)) :
    Widths a 0 xs ∧ Widths a xs.length ys := by
  have le := h.1
  rw [List.length_append] at le
  refine ⟨⟨by omega,fun j hj => ?_⟩,by omega,fun j hj => ?_⟩
  · rw [h.2 j (by rw [List.length_append];omega),List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj];rfl
  · have eq := h.2 (xs.length+j) (by rw [List.length_append];omega)
    rw [Nat.zero_add,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left] at eq
    exact eq

theorem buildFixedStepTables_sound {lens a l z : LinU16Buf} {t u : LinBuf} {s v : LinU64Buf}
    {ok : Bool} (scratch : 320 ≤ lens.data.size)
    (sz : 768 ≤ a.data.size) (ts : 5120 ≤ t.data.size) (ss : 5120 ≤ s.data.size)
    (eq : buildFixedStepTables lens a t s = (l,z,u,v,ok)) :
    ok = true ∧ StepTablesSound fixedLitLenLengths fixedDistLengths 12 z u v := by
  have ⟨h₁,s₁⟩ := widths_fill_range (widths_empty lens) 0 144 8 rfl
    (Nat.le_trans (by decide : (0 : UInt64).toNat+(144 : UInt64).toNat ≤ 320) scratch) (by decide)
  rw [List.nil_append] at h₁
  have ⟨h₂,s₂⟩ := widths_fill_range h₁ 144 112 9 (by simp)
    (by rw [s₁];exact Nat.le_trans (by decide) scratch) (by decide)
  have ⟨h₃,s₃⟩ := widths_fill_range h₂ 256 24 7
    (by simp only [List.length_append,List.length_replicate];rfl)
    (by rw [s₂,s₁];exact Nat.le_trans (by decide) scratch) (by decide)
  have ⟨h₄,s₄⟩ := widths_fill_range h₃ 280 8 8
    (by simp only [List.length_append,List.length_replicate];rfl)
    (by rw [s₃,s₂,s₁];exact Nat.le_trans (by decide) scratch) (by decide)
  have ⟨h₅,_⟩ := widths_fill_range h₄ 288 32 5
    (by simp only [List.length_append,List.length_replicate];rfl)
    (by rw [s₄,s₃,s₂,s₁];exact Nat.le_trans (by decide) scratch) (by decide)
  obtain ⟨ll,dd⟩ := split_widths (xs := fixedLitLenLengths) (ys := fixedDistLengths) h₅
  have hl : (288 : UInt64).toNat = fixedLitLenLengths.length := by
    simp only [fixedLitLenLengths,List.length_append,List.length_replicate];rfl
  have hd : (32 : UInt64).toNat = fixedDistLengths.length := by simp [fixedDistLengths]
  rw [← hl] at dd
  unfold buildFixedStepTables at eq
  obtain ⟨_,gate,valid⟩ := buildStepTables_sound sz ts ss (by decide) ll dd hl hd
    (by rw [← hl];decide) (by rw [← hd];decide) eq
  have good := gate.mpr ⟨⟨fixedLitLenLengths_valid,by simp,.inr (.inr (by decide +kernel))⟩,
    ⟨fixedDistLengths_valid,by simp,.inr (.inl (by decide))⟩⟩
  exact ⟨good,valid good⟩

theorem BackEntry.reserved {ds word total step sym n}
    (h : BackEntry ds word total step)
    (dec : decodeSymbolSpec (HuffEnc.canonical ds) (natToBits 64 word.toNat) = some (sym,n))
    (reserved : sym = 30 ∨ sym = 31) : total = 128 := by
  rcases h with sentinel|⟨_,le,dist⟩
  · exact sentinel
  have win : Window word (natToBits 64 word.toNat) (total.toNat-128) := by
    refine ⟨by rw [natToBits_length];omega,?_⟩
    rw [bitsToNat_natToBits,Nat.mod_eq_of_lt word.toNat_lt]
  obtain ⟨d,w,b,e,_,_,read,field,_⟩ := dist.2.2.2.2 _ win
  simp only [List.drop_zero,readSymbol,dec,Option.bind_eq_bind,Option.bind,pure,
    Option.some.injEq,Prod.mk.injEq] at read
  rw [← read.1] at field
  have invalid : distBase sym = none := by rcases reserved with rfl|rfl <;> rfl
  rw [invalid] at field
  cases field

theorem MainEntry.fast_bounds {ls ds word total step}
    (h : MainEntry ls ds word total step) (fast : total.toNat < 128) :
    0 < total.toNat ∧ total.toNat ≤ 25 ∧ (stepCount step).toNat ≤ 2 ∧
    (stepRun step).toNat ≤ 32 ∧ 32 ≤ (stepBase step).toNat := by
  rcases h with rfl|⟨gt,_⟩|⟨p,m,c,r,b,_⟩
  · contradiction
  · omega
  · exact ⟨p,m,c,r,b⟩

/-- A fused step performs exactly one length symbol and readMatch.
The window and history checks still belong to the consumer. -/
theorem MainEntry.fused {ls ds word total step bits}
    (h : MainEntry ls ds word total step) (fast : total.toNat < 128)
    (run : stepRun step ≠ 0) (win : Window word bits total.toNat)
    (window : Nat) (out : List UInt8) :
    ∃ sym rest, 256 < sym ∧
      readSymbol (HuffEnc.canonical ls) bits = some (sym,rest) ∧
      readMatch (HuffEnc.canonical ds) sym window rest out = (do
        let distance := (stepNumber step word).toNat
        guard (distance ≤ window)
        let result ← lz77ExtendList out distance (stepRun step).toNat
        return (result,bits.drop total.toNat)) := by
  rcases h with rfl|⟨gt,_⟩|⟨_,_,_,_,_,⟨zero,_⟩|⟨_,_,used,dist,len⟩⟩
  · contradiction
  · omega
  · contradiction
  obtain ⟨sym,n,b,e,_,_,read,field,extra⟩ := len bits win
  obtain ⟨d,m,v,k,_,_,rd,base,de⟩ := dist.2.2.2.2 bits win
  rw [List.drop_zero,Nat.zero_add] at read
  rw [Nat.zero_add] at extra
  have gt : 256 < sym := by
    apply Nat.lt_of_not_ge
    intro le
    rw [lenBase,ite_eq_left (show sym < 257 by omega)] at field
    contradiction
  refine ⟨sym,_,gt,read,?_⟩
  simp only [readMatch,field,extra,rd,base,de,Option.bind_eq_bind,Option.bind]

private theorem init_size (t : LinBuf) (n : UInt64) (room : t.data.size+n.toNat*8 ≤ t.cap.toNat) :
    (initWords t n).data.size = t.data.size+n.toNat*8 ∧ (initWords t n).cap = t.cap := by
  rw [initWords]
  split
  · subst n;simp
  rename_i nz
  have pred := pred64_nat nz
  have fit : t.data.size+8 ≤ t.cap.toNat := by omega
  let v : UInt64 := 0x8080808080808080
  have cap : (t.writeU64LE v).cap = t.cap := by simp [LinBuf.writeU64LE,fit]
  have size : (t.writeU64LE v).data.size = t.data.size+8 := by
    have e := congrArg List.length (t.writeU64LE_toList v fit)
    rw [List.length_append,show (putLeU64 v).length = 8 from rfl] at e
    simpa [LinBuf.toList] using e
  obtain ⟨len,eq⟩ := init_size (t.writeU64LE v) (n-1) (by rw [size,cap];omega)
  rw [size] at len
  exact ⟨len.trans (by omega),eq.trans cap⟩
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

theorem initTotals5120_size {t : LinBuf} (empty : t.data.size = 0) (room : 5120 ≤ t.cap.toNat) :
    (initTotals5120 t).data.size = 5120 ∧ (initTotals5120 t).cap = t.cap := by
  have e := init_size t 640 (by rw [empty];exact room)
  rw [empty] at e
  exact e

end LambekZip
