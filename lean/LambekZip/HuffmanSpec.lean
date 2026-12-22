import Init

/-! Canonical DEFLATE codes and their flat, two-read representation. -/

namespace LambekZip

def maxCodeBits : Nat := 15
def rootBits : Nat := 9
def subBits : Nat := maxCodeBits - rootBits

def bitReverseNat : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 * 2^n + bitReverseNat n (x / 2)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

-- Splitting a window at a radix boundary, by two Euclidean divisions.
private theorem splitWindow {x a b : Nat} : x % (a * b) = x % a + a * (x / a % b) := by
  apply Nat.add_right_cancel (m := a * b * (x / (a * b)))
  rw [Nat.mod_add_div, ← Nat.div_div_eq_div_mul, Nat.add_assoc, Nat.mul_assoc,
    ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]

theorem bitsToNat_take (n : Nat) (bs : List Bool) :
    bitsToNat (bs.take n) = bitsToNat bs % 2^n := by
  induction n generalizing bs with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ n ih =>
    cases bs with
    | nil => simp [bitsToNat]
    | cons b bs =>
      have hb : b.toNat < 2 := by cases b <;> decide
      rw [List.take_succ_cons, bitsToNat, bitsToNat, ih, Nat.pow_succ', splitWindow,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
        Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, Nat.zero_add]

def kraftSum (lengths : List Nat) : Nat :=
  lengths.foldl (fun k n => if n = 0 then k else k + 2^(maxCodeBits - n)) 0

/-- Complete trees, the one-bit singleton and the unused distance alphabet.
The dynamic header imposes the stronger requirements of each alphabet. -/
def validKraft (lengths : List Nat) : Bool :=
  lengths.all (· ≤ maxCodeBits) &&
    (kraftSum lengths == 2^maxCodeBits ||
      (lengths.filter (· != 0) == [1]) || lengths.all (· == 0))

def blCount (lengths : List Nat) (n : Nat) : Nat :=
  if n = 0 then 0 else lengths.count n

def nextCode (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (nextCode lengths n + blCount lengths n) * 2

def assignCodes (next : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | n :: ns =>
    if n = 0 then (0, 0) :: assignCodes next ns
    else
      let code := next.getD n 0
      (n, bitReverseNat n code) :: assignCodes (next.set n (code + 1)) ns

/-- In symbol order, each pair is (length, reversed code). Unused slots are (0, 0). -/
def buildCanonicalCodes (lengths : List Nat) : Option (List (Nat × Nat)) :=
  if validKraft lengths then
    some (assignCodes ((List.range (maxCodeBits + 1)).map (nextCode lengths)) lengths)
  else none

structure Code where
  sym : Nat
  len : Nat
  rev : Nat
  deriving DecidableEq, Repr

abbrev CanonicalTable := List Code

/-- A shorter word cannot be the low bits of another word. Checking this
invariant once also makes the lookup proof independent of assignment order. -/
def prefixFree (t : CanonicalTable) : Bool :=
  t.all fun a =>
    decide (0 < a.len ∧ a.len ≤ maxCodeBits ∧ a.sym < 2^24) &&
    t.all fun b => decide (a.len ≤ b.len → b.rev % 2^a.len = a.rev → b = a)

def buildCanonicalTable (lengths : List Nat) : Option CanonicalTable := do
  let pairs ← buildCanonicalCodes lengths
  let t : CanonicalTable := pairs.zipIdx.filterMap fun ((n, rev), sym) =>
    if n = 0 then none else some ⟨sym, n, rev⟩
  if prefixFree t then some t else none

theorem built_prefixFree {ls t} (h : buildCanonicalTable ls = some t) :
    prefixFree t = true := by
  unfold buildCanonicalTable at h
  cases hp : buildCanonicalCodes ls with
  | none => rw [hp] at h; contradiction
  | some pairs =>
    simp only [Option.bind_eq_bind, hp, Option.bind] at h
    split at h
    · cases h; assumption
    · contradiction

private theorem codeBounds {t a} (ht : prefixFree t = true) (ha : a ∈ t) :
    0 < a.len ∧ a.len ≤ maxCodeBits ∧ a.sym < 2^24 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht a ha)).1

private theorem uniquePrefix {t a b} (ht : prefixFree t = true) (ha : a ∈ t) (hb : b ∈ t)
    (hle : a.len ≤ b.len) (he : b.rev % 2^a.len = a.rev) : b = a := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht a ha)).2
  exact of_decide_eq_true (List.all_eq_true.mp h b hb) hle he

private theorem lowBits {m n : Nat} (w : Nat) (h : m ≤ n) :
    w % 2^n % 2^m = w % 2^m :=
  Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 h)

theorem prefixFree_unique {t a b w} (ht : prefixFree t = true) (ha : a ∈ t) (hb : b ∈ t)
    (ea : w % 2^a.len = a.rev) (eb : w % 2^b.len = b.rev) : b = a := by
  cases Nat.le_total a.len b.len with
  | inl h => exact uniquePrefix ht ha hb h (by rw [← eb, lowBits w h, ea])
  | inr h => exact (uniquePrefix ht hb ha h (by rw [← ea, lowBits w h, eb])).symm

def findCode (t : CanonicalTable) (available window : Nat) : Option Code :=
  t.find? fun a => decide (a.len ≤ available ∧ window % 2^a.len = a.rev)

/-- Read only the first 15 bits. A short final window cannot supply missing bits. -/
def decodeSymbolSpec (t : CanonicalTable) (bits : List Bool) : Option (Nat × Nat) :=
  let front := bits.take maxCodeBits
  (findCode t front.length (bitsToNat front)).map fun a => (a.sym, a.len)

private theorem findCode_hit {t a w n} (ht : prefixFree t = true) (ha : a ∈ t)
    (hn : a.len ≤ n) (hw : w % 2^a.len = a.rev) : findCode t n w = some a := by
  unfold findCode
  cases h : List.find? _ t with
  | none =>
    exact False.elim (List.find?_eq_none.mp h a ha (decide_eq_true ⟨hn, hw⟩))
  | some b =>
    have hb := List.mem_of_find?_eq_some h
    have he := List.find?_some h
    simp only [decide_eq_true_eq] at he
    rw [prefixFree_unique ht ha hb hw he.2]

theorem decodeSymbolSpec_hit {t a bits} (ht : prefixFree t = true) (ha : a ∈ t)
    (hn : a.len ≤ bits.length) (hw : bitsToNat (bits.take a.len) = a.rev) :
    decodeSymbolSpec t bits = some (a.sym, a.len) := by
  have hl := (codeBounds ht ha).2.1
  unfold decodeSymbolSpec
  rw [bitsToNat_take] at hw
  simp only [List.length_take, bitsToNat_take]
  rw [findCode_hit ht ha (Nat.le_min.mpr ⟨hl, hn⟩) (by rw [lowBits _ hl, hw])]
  rfl

def fixedLitLenLengths : List Nat :=
  List.replicate 144 8 ++ List.replicate 112 9 ++ List.replicate 24 7 ++ List.replicate 8 8

def fixedDistLengths : List Nat := List.replicate 32 5

theorem fixedLitLenLengths_valid : validKraft fixedLitLenLengths = true := by decide +kernel
theorem fixedDistLengths_valid : validKraft fixedDistLengths = true := by decide +kernel

/- Flat UInt32 ABI. Bits 8..31 hold a symbol or an absolute word offset.
Bit 7 marks a pointer. Bits 0..6 hold the total leaf length or subtable
width. Zero is invalid. Each occupied long prefix owns 64 consecutive words. -/
abbrev TwoLevelTable := Array UInt32

def packEntry (tag payload : Nat) : UInt32 := UInt32.ofNat (256 * payload + tag)

def entryTag (word : UInt32) : Nat := word.toNat % 256
def entryPayload (word : UInt32) : Nat := word.toNat / 256

def unpackLeaf (word : UInt32) : Option (Nat × Nat) :=
  if 0 < entryTag word ∧ entryTag word ≤ maxCodeBits then
    some (entryPayload word, entryTag word)
  else none

private theorem slot_lt {k j width count : Nat} (hk : k < count) (hj : j < width) :
    width * k + j < width * count := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hk

theorem unpackEntry_packEntry {tag payload : Nat} (ht : tag < 256) (hp : payload < 2^24) :
    entryTag (packEntry tag payload) = tag ∧ entryPayload (packEntry tag payload) = payload := by
  have hw : 256 * payload + tag < 2^32 := slot_lt hp ht
  unfold entryTag entryPayload packEntry
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw, Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
    Nat.mul_add_div (by decide), Nat.div_eq_of_lt ht, Nat.add_zero]
  exact ⟨rfl, rfl⟩

def rootCount := 2^rootBits
def subCount := 2^subBits

def longRoots (t : CanonicalTable) : List Nat :=
  (List.range rootCount).filter fun r =>
    t.any fun a => decide (rootBits < a.len ∧ a.rev % rootCount = r)

def leafWord (t : CanonicalTable) (n w : Nat) : UInt32 :=
  match findCode t n w with
  | none => 0
  | some a => packEntry a.len a.sym

def subOffset (k : Nat) := rootCount + subCount * k

private def tableWord (t : CanonicalTable) (roots : List Nat) (i : Nat) : UInt32 :=
  if i < rootCount then
    if roots.contains i then packEntry (128 + subBits) (subOffset (roots.idxOf i))
    else leafWord t rootBits i
  else
    let j := i - rootCount
    let r := roots.getD (j / subCount) 0
    leafWord t maxCodeBits (r + rootCount * (j % subCount))

def flattenTable (t : CanonicalTable) : TwoLevelTable :=
  let roots := longRoots t
  (List.ofFn fun i : Fin (subOffset roots.length) => tableWord t roots i.val).toArray

def buildTwoLevelSpec (lengths : List Nat) : Option TwoLevelTable :=
  (buildCanonicalTable lengths).map flattenTable

/-- The caller checks the returned length against available input before consuming it. -/
def lookupTwoLevelSpec (tbl : TwoLevelTable) (window : Nat) : Option (Nat × Nat) := do
  let root ← tbl[window % rootCount]?
  if entryTag root = 128 + subBits then
    let leaf ← tbl[entryPayload root + window / rootCount % subCount]?
    unpackLeaf leaf
  else unpackLeaf root

private theorem readRoot (t : CanonicalTable) (w : Nat) :
    (flattenTable t)[w % rootCount]? =
      some (if (longRoots t).contains (w % rootCount) then
        packEntry (128 + subBits) (subOffset ((longRoots t).idxOf (w % rootCount)))
      else leafWord t rootBits (w % rootCount)) := by
  have hr : w % rootCount < rootCount := Nat.mod_lt _ (by decide)
  have hi : w % rootCount < subOffset (longRoots t).length :=
    Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)
  simp only [flattenTable, List.getElem?_toArray, List.getElem?_ofFn, dite_eq_left hi,
    tableWord, ite_eq_left hr]

-- Use the direct natural-number equality laws for root indices.
local instance : LawfulBEq Nat where
  rfl := Nat.beq_refl _
  eq_of_beq := Nat.eq_of_beq_eq_true

private theorem rootIndex_lt {rs : List Nat} {r : Nat} (h : r ∈ rs) :
    rs.idxOf r < rs.length := by
  induction rs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a rs ih =>
    rw [List.idxOf_cons, List.length_cons]
    split
    · exact Nat.zero_lt_succ _
    · rename_i ne
      apply Nat.succ_lt_succ
      apply ih
      cases List.mem_cons.mp h with
      | inl he => subst a; exact False.elim (ne (Nat.beq_refl r))
      | inr hm => exact hm

private theorem readIndex {rs : List Nat} {r : Nat} (h : r ∈ rs) :
    rs.getD (rs.idxOf r) 0 = r := by
  have hi := rootIndex_lt h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  rfl

private theorem readSub (t : CanonicalTable) (w : Nat) (h : w % rootCount ∈ longRoots t) :
    (flattenTable t)[subOffset ((longRoots t).idxOf (w % rootCount)) +
      w / rootCount % subCount]? = some (leafWord t maxCodeBits (w % 2^maxCodeBits)) := by
  let k := (longRoots t).idxOf (w % rootCount)
  let j := w / rootCount % subCount
  have hk : k < (longRoots t).length := rootIndex_lt h
  have hj : j < subCount := Nat.mod_lt _ (by decide)
  have hi := Nat.add_lt_add_left (slot_lt hk hj) rootCount
  have hn := Nat.not_lt_of_ge (Nat.le_add_right rootCount (subCount * k + j))
  change (flattenTable t)[rootCount + subCount * k + j]? = _
  rw [Nat.add_assoc, flattenTable, List.getElem?_toArray, List.getElem?_ofFn]
  simp only [subOffset, dite_eq_left hi, tableWord, ite_eq_right hn, Nat.add_sub_cancel_left,
    Nat.mul_add_div (show 0 < subCount by decide), Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [show 2^maxCodeBits = rootCount * subCount from rfl, splitWindow]
  have he : (longRoots t).getD k 0 = w % rootCount := readIndex h
  rw [he]

private theorem offset_fits {t r} (h : r ∈ longRoots t) :
    subOffset ((longRoots t).idxOf r) < 2^24 := by
  have hl : (longRoots t).length ≤ rootCount := by
    unfold longRoots
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have hk := Nat.le_trans (Nat.le_of_lt (rootIndex_lt h)) hl
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left subCount hk) rootCount)
    (by decide)

private theorem longRoot_iff (t : CanonicalTable) (w : Nat) :
    w % rootCount ∈ longRoots t ↔
      ∃ b ∈ t, rootBits < b.len ∧ b.rev % rootCount = w % rootCount := by
  have hr : w % rootCount < rootCount := Nat.mod_lt _ (by decide)
  simp only [longRoots, List.mem_filter, List.mem_range, hr, true_and, List.any_eq_true,
    decide_eq_true_eq]

private theorem longRoot_match {t a w} (ht : prefixFree t = true) (ha : a ∈ t)
    (hw : w % 2^a.len = a.rev) : w % rootCount ∈ longRoots t ↔ rootBits < a.len := by
  rw [longRoot_iff]
  constructor
  · rintro ⟨b, hb, hl, he⟩
    by_cases h : rootBits < a.len
    · exact h
    have le := Nat.le_of_not_gt h
    have eq : b.rev % 2^a.len = a.rev := by
      rw [← lowBits b.rev le, ← hw]
      unfold rootCount at he
      rw [he, lowBits w le]
    rw [uniquePrefix ht ha hb (Nat.le_trans le (Nat.le_of_lt hl)) eq] at hl
    exact hl
  · intro h
    exact ⟨a, ha, h, by rw [← hw, rootCount, lowBits w (Nat.le_of_lt h)]⟩

theorem lookupTwoLevelSpec_hit {t a w} (ht : prefixFree t = true) (ha : a ∈ t)
    (hw : w % 2^a.len = a.rev) :
    lookupTwoLevelSpec (flattenTable t) w = some (a.sym, a.len) := by
  obtain ⟨hp, hl, hs⟩ := codeBounds ht ha
  have htag : a.len < 128 + subBits := Nat.lt_of_le_of_lt hl (by decide)
  obtain ⟨h₁, h₂⟩ := unpackEntry_packEntry (Nat.lt_trans htag (by decide)) hs
  have leaf : unpackLeaf (packEntry a.len a.sym) = some (a.sym, a.len) := by
    simp only [unpackLeaf, h₁, h₂, hp, hl, and_self, ite_true]
  unfold lookupTwoLevelSpec
  rw [readRoot]
  by_cases hc : (longRoots t).contains (w % rootCount) = true
  · have h := List.contains_iff_mem.mp hc
    obtain ⟨pt, po⟩ := unpackEntry_packEntry (show 128 + subBits < 256 by decide) (offset_fits h)
    have hit := findCode_hit ht ha hl (show w % 2^maxCodeBits % 2^a.len = a.rev by
      rw [lowBits w hl, hw])
    simp only [ite_eq_left hc, Option.bind_eq_bind, Option.bind, pt, ite_true, po, readSub t w h,
      leafWord, hit, leaf]
  · have le := Nat.le_of_not_gt (mt (longRoot_match ht ha hw).mpr (mt List.contains_iff_mem.mpr hc))
    have hit := findCode_hit ht ha le (show w % rootCount % 2^a.len = a.rev by
      rw [rootCount, lowBits w le, hw])
    simp only [ite_eq_right hc, leafWord, hit, Option.bind_eq_bind, Option.bind, h₁,
      ite_eq_right (Nat.ne_of_lt htag), leaf]

/-- Every matching canonical entry decodes in both representations, even
when fewer than 15 bits remain or the window contains arbitrary higher bits. -/
theorem lookupTwoLevelSpec_eq_decodeSymbolSpec {lengths tbl t a bits}
    (hb : buildTwoLevelSpec lengths = some tbl) (hc : buildCanonicalTable lengths = some t)
    (ha : a ∈ t) (hn : a.len ≤ bits.length) (hw : bitsToNat (bits.take a.len) = a.rev) :
    lookupTwoLevelSpec tbl (bitsToNat bits) = some (a.sym, a.len) ∧
    lookupTwoLevelSpec tbl (bitsToNat bits) = decodeSymbolSpec t bits := by
  rw [buildTwoLevelSpec, hc, Option.map_some] at hb
  have he := Option.some.inj hb
  rw [← he]
  have ht := built_prefixFree hc
  have hd := decodeSymbolSpec_hit ht ha hn hw
  rw [bitsToNat_take] at hw
  have hit := lookupTwoLevelSpec_hit ht ha hw
  exact ⟨hit, hit.trans hd.symm⟩

-- A full comb has one leaf at each depth and two at depth 15.
#guard (buildTwoLevelSpec ((List.range 15).map (· + 1) ++ [15])).bind
  (lookupTwoLevelSpec · 32767) == some (15, 15)
#guard (buildTwoLevelSpec fixedLitLenLengths).bind (lookupTwoLevelSpec · 0) == some (256, 7)
#guard (buildTwoLevelSpec [1]).bind (lookupTwoLevelSpec · 1) == none

end LambekZip
