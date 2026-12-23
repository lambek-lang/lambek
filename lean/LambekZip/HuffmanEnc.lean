import LambekStd.LinArray
import LambekStd.BitOps
import LambekZip.BitWriter

/-! Canonical DEFLATE emission. Linear buffers move through the computation.
List views and code interval certificates are used only in proofs. -/
namespace LambekZip
open LambekStd

-- Use the primitive Nat equality proof for the list operations in the spec.
local instance : ReflBEq Nat where
  rfl := Nat.beq_refl _

local instance : LawfulBEq Nat where
  rfl := Nat.beq_refl _
  eq_of_beq := Nat.eq_of_beq_eq_true

namespace HuffEnc

theorem pred64_nat {n : UInt64} (h : n ≠ 0) : (n-1).toNat + 1 = n.toNat := by
  have hp : 1 ≤ n.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by exact hp), UInt64.toNat_one, Nat.sub_add_cancel hp]

theorem pred64_lt {n : UInt64} (h : n ≠ 0) : (n - 1).toNat < n.toNat := by
  have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by exact p)]
  exact Nat.sub_lt p Nat.zero_lt_one

/-- Turn the histogram into the first code of each width in place. -/
def firstCodes (counts : LinU32Buf) (i : UInt64) (code : UInt32) : LinU32Buf :=
  if i < 16 then
    let next := (code + counts.get i) * 2
    firstCodes (counts.set i code) (i+1) next
  else counts
termination_by 16 - i.toNat
decreasing_by
  have h : i.toNat < 16 := by exact (by assumption : i < 16)
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

def histogram (lengths : LinU16Buf) (counts : LinU32Buf)
    (i n : UInt64) (sum active : UInt32) (strict : Bool) :
    Option (LinU16Buf × LinU32Buf) :=
  if n = 0 then
    if sum = 32768 || (!strict && (active = 0 || (active = 1 && sum = 16384))) then
      some (lengths, counts)
    else lengths.freeThen (counts.freeThen none)
  else
    let len := (lengths.get i).toUInt64
    if 15 < len then lengths.freeThen (counts.freeThen none)
    else if len = 0 then histogram lengths counts (i+1) (n-1) sum active strict
    else
      let c := counts.get len
      histogram lengths (counts.set len (c+1)) (i+1) (n-1)
        (sum + (1 <<< (15-len.toUInt32))) (active+1) strict
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- Shared histogram and cursor invariants follow the decoder's buffer model.
abbrev cell (a : LinU32Buf) (i : Nat) : UInt32 := a.data[i]?.getD 0

theorem get_cell (a : LinU32Buf) (i : UInt64) : a.get i = cell a i.toNat := rfl

theorem set_cell (a : LinU32Buf) (i : UInt64) (v : UInt32)
    (hi : i.toNat < a.data.size) (j : Nat) :
    cell (a.set i v) j = if j = i.toNat then v else cell a j := by
  by_cases h : j = i.toNat
  · subst j; simp [cell, LinU32Buf.set, hi]
  · simp only [cell, LinU32Buf.set, Array.getElem?_setIfInBounds_ne (Ne.symm h), ite_eq_right h]

/-- Relate widths to the consecutive alphabet in the input buffer. -/
def Widths (a : LinU16Buf) (off : Nat) (xs : List Nat) : Prop :=
  off + xs.length < 2^64 ∧ ∀ j, j < xs.length →
    (a.get (UInt64.ofNat (off+j))).toNat = xs.getD j 0

theorem widths_cons {a : LinU16Buf} {off x xs} (h : Widths a off (x :: xs)) :
    (a.get (UInt64.ofNat off)).toNat = x ∧ Widths a (off+1) xs := by
  obtain ⟨le,k⟩ := h
  rw [List.length_cons] at le
  refine ⟨k 0 (Nat.succ_pos _),by omega,fun j hj => ?_⟩
  rw [Nat.add_right_comm, Nat.add_assoc]
  exact k (j+1) (Nat.succ_lt_succ hj)

def Counts (t : LinU32Buf) (xs : List Nat) :=
  t.data.size = 16 ∧ ∀ j, 0 < j → j ≤ 15 → cell t j = .ofNat (xs.count j)

def Hist (t : LinU32Buf) (xs : List Nat) (sum active : UInt32) :=
  Counts t xs ∧ sum.toNat = kraftSum xs ∧
  active.toNat = (xs.filter (· != 0)).length ∧
  (∀ x ∈ xs, x ≤ 15) ∧
  sum.toNat ≤ xs.length * 32768

theorem hist_zero {t xs s k} (h : Hist t xs s k) :
    Hist t (xs ++ [0]) s k := by
  obtain ⟨⟨sz,c⟩,he,hk,hb,hs⟩ := h
  refine ⟨⟨sz,fun j hj hm => ?_⟩,?_,?_,?_,?_⟩
  · rw [c j hj hm]
    simp [List.count_append, Nat.ne_of_lt hj]
  · simpa [kraftSum] using he
  · simpa using hk
  · simp [or_imp]; exact fun x => ⟨hb x,by omega⟩
  · rw [List.length_append]; exact Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem hist_add {t xs s k} {l : UInt64} (h : Hist t xs s k)
    (hl : 0 < l.toNat) (hm : l.toNat ≤ 15) (hn : xs.length < 320) :
    Hist (t.set l (t.get l + 1)) (xs ++ [l.toNat])
      (s + (1 <<< (15-l.toUInt32))) (k+1) := by
  obtain ⟨⟨sz,c⟩,he,hk,hb,hs⟩ := h
  have hnz := Nat.ne_of_gt hl
  have ep : (1 <<< (15-l.toUInt32) : UInt32).toNat = 2^(15-l.toNat) := by
    have q : l.toUInt32.toNat = l.toNat := by rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_sub_of_le 15 _ (by exact (show l.toUInt32.toNat ≤ 15 by omega)), q, Nat.shiftLeft_eq, UInt32.toNat_one, Nat.one_mul]
    change 2^((15-l.toNat)%32) % 2^32 = _
    rw [Nat.mod_eq_of_lt (by omega : 15-l.toNat < 32), Nat.mod_eq_of_lt]
    exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
  have bound : 2^(15-l.toNat) ≤ 32768 := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have add : (s + (1 <<< (15-l.toUInt32))).toNat = s.toNat + 2^(15-l.toNat) := by
    rw [UInt32.toNat_add, ep, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by simp [LinU32Buf.set,sz],fun j hj hj' => ?_⟩,?_,?_,?_,?_⟩
  · rw [set_cell _ _ _ (by omega), get_cell, c _ hl hm, c _ hj hj', List.count_append,
      List.count_singleton, UInt32.ofNat_add]
    by_cases h : j = l.toNat
    · subst j; simp
    · simp [h, Ne.symm h]
  · rw [add,he]; simp [kraftSum,hnz,maxCodeBits]
  · have := List.length_filter_le (fun x : Nat => x != 0) xs
    rw [UInt32.toNat_add,UInt32.toNat_one,Nat.mod_eq_of_lt (by omega),hk]
    simp [hnz]
  · simp [or_imp]; exact fun x => ⟨hb x,by omega⟩
  · rw [add,List.length_append,List.length_singleton,Nat.succ_mul]; exact Nat.add_le_add hs bound

theorem filterKraft (xs : List Nat) :
    kraftSum (xs.filter (· != 0)) = kraftSum xs := by
  unfold kraftSum
  suffices ∀ z, (xs.filter (· != 0)).foldl (fun k n => if n = 0 then k else k + 2^(maxCodeBits-n)) z =
      xs.foldl (fun k n => if n = 0 then k else k + 2^(maxCodeBits-n)) z from this 0
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro z
    by_cases h : x = 0 <;> simp [h,ih]

theorem zero_filter (xs : List Nat) :
    xs.filter (· != 0) = [] ↔ xs.all (· == 0) = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = 0 <;> simp [h,ih]

theorem valid_hist {t xs s k strict} (h : Hist t xs s k)
    (ok : (s = 32768 || (!strict && (k = 0 || (k = 1 && s = 16384)))) = true) :
    validKraft xs = true ∧ (strict = true → kraftSum xs = 32768) := by
  obtain ⟨_,he,hk,hb,_⟩ := h
  have all : xs.all (· ≤ maxCodeBits) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hb x hx))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
  simp only [validKraft,all,Bool.true_and,Bool.or_eq_true,beq_iff_eq]
  rcases ok with rfl|⟨rfl,hk'⟩
  · exact ⟨.inl (.inl he.symm), fun _ => he.symm⟩
  refine ⟨?_,by simp⟩
  rcases hk' with rfl|⟨rfl,rfl⟩
  · right
    exact (zero_filter _).mp (List.length_eq_zero_iff.mp hk.symm)
  · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hk.symm
    rw [← filterKraft, hx] at he
    have hn : x ≠ 0 := by intro e; subst x; contradiction
    simp only [kraftSum,List.foldl_cons,ite_eq_right hn,Nat.zero_add,List.foldl_nil] at he
    have hl : 2^14 = 2^(15-x) := he
    have h1 := Nat.le_of_not_gt fun h : 15-x < 14 =>
      Nat.ne_of_gt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h) hl
    have h2 := Nat.le_of_not_gt fun h : 14 < 15-x =>
      Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h) hl
    rw [show x = 1 by omega] at hx
    exact .inl (.inr hx)

theorem histogram_sound {a b : LinU16Buf} {t u : LinU32Buf} {i n : UInt64} {s k : UInt32} {strict : Bool}
    {xs ys : List Nat} (h : histogram a t i n s k strict = some (b,u))
    (hv : Widths a i.toNat ys) (hn : n.toNat = ys.length) (ht : Hist t xs s k)
    (hm : xs.length+ys.length ≤ 320) :
    b = a ∧ Counts u (xs++ys) ∧ validKraft (xs++ys) = true ∧
    (strict = true → kraftSum (xs++ys) = 32768) := by
  induction ys generalizing t i n s k xs with
  | nil =>
    have en : n = 0 := UInt64.toNat_inj.mp hn
    rw [histogram,ite_eq_left en] at h
    split at h
    · rename_i ok
      cases h
      rw [List.append_nil]
      have v := valid_hist ht ok
      exact ⟨rfl,ht.1,v.1,v.2⟩
    · contradiction
  | cons y ys ih =>
    rw [List.length_cons] at hn hm
    have ne : n ≠ 0 := fun h => by subst n; exact Nat.zero_ne_add_one _ hn
    have e := pred64_nat ne
    have hi : (i+1).toNat = i.toNat+1 := by
      have hh := hv.1
      rw [List.length_cons] at hh
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨eq,tail⟩ := widths_cons hv
    rw [UInt64.ofNat_toNat] at eq
    rw [← hi] at tail
    let l := (a.get i).toUInt64
    have ly : l.toNat = y := by rw [show l = (a.get i).toUInt64 from rfl,UInt16.toNat_toUInt64,eq]
    rw [histogram,ite_eq_right ne] at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i le
    have hl : l.toNat ≤ 15 := UInt64.not_lt.mp le
    rw [show xs ++ y :: ys = (xs ++ [y]) ++ ys by simp]
    split at h
    · rename_i hz
      have ey : y = 0 := ly.symm.trans (congrArg UInt64.toNat hz)
      rw [ey]
      exact ih h tail (by omega) (hist_zero ht) (by simp; omega)
    · rename_i nz
      have hp : 0 < l.toNat := Nat.pos_of_ne_zero fun eq => nz (UInt64.toNat_inj.mp eq)
      rw [← ly]
      exact ih h tail (by omega) (hist_add ht hp hl (by omega)) (by simp; omega)

def Next (t : LinU32Buf) (ns : List Nat) :=
  t.data.size = 16 ∧ ns.length = 16 ∧
  ∀ j, 0 < j → j ≤ 15 → cell t j = .ofNat (ns.getD j 0)

theorem next_set {a ns} {i : UInt64} (hn : Next a ns) (hi : 0 < i.toNat) (hm : i.toNat ≤ 15) :
    Next (a.set i (a.get i + 1)) (ns.set i.toNat (ns.getD i.toNat 0+1)) := by
  obtain ⟨sz,len,k⟩ := hn
  refine ⟨by simp [LinU32Buf.set,sz], by simp [len],fun j hj hj' => ?_⟩
  rw [set_cell _ _ _ (by omega),get_cell,k _ hi hm,k _ hj hj']
  simp only [List.getD_eq_getElem?_getD,List.getElem?_set,ite_eq_left (by omega : i.toNat < ns.length)]
  by_cases h : j = i.toNat
  · subst j; simp [UInt32.ofNat_add]
  · simp [h, Ne.symm h]

theorem firstCodes_sound (xs : List Nat) (a : LinU32Buf) (i : UInt64)
    (hi : 0 < i.toNat) (sz : a.data.size = 16)
    (hc : ∀ j, 0 < j → j ≤ 15 → cell a j = .ofNat
      (if j < i.toNat then nextCode xs j else xs.count j)) :
    Next (firstCodes a i (.ofNat (nextCode xs i.toNat)))
      ((List.range 16).map (nextCode xs)) := by
  rw [firstCodes]
  split
  · rename_i h
    have h' : i.toNat < 16 := h
    have e : (i+1).toNat = i.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    have step : (UInt32.ofNat (nextCode xs i.toNat) + a.get i)*2 =
        UInt32.ofNat (nextCode xs (i+1).toNat) := by
      rw [e,nextCode,blCount,ite_eq_right (Nat.ne_of_gt hi),get_cell,hc _ hi (by omega),
        ite_eq_right (Nat.lt_irrefl _),UInt32.ofNat_mul,UInt32.ofNat_add]
      rfl
    dsimp only
    rw [step]
    apply firstCodes_sound xs _ _ (by omega) (by simp [LinU32Buf.set,sz])
    intro j hj hm
    rw [set_cell _ _ _ (by omega),hc _ hj hm,e]
    split <;> split <;> first | subst j; rfl | omega | split <;> first | rfl | omega
  · rename_i h
    have h' : 16 ≤ i.toNat := UInt64.not_lt.mp h
    refine ⟨sz, by simp, fun j hj hm => ?_⟩
    rw [hc _ hj hm,ite_eq_left (by omega),List.getD_eq_getElem?_getD,
      List.getElem?_map,List.getElem?_range (by omega)]
    rfl
termination_by 16 - i.toNat
decreasing_by omega

abbrev assignments (xs ns : List Nat) (i : Nat) : CanonicalTable :=
  ((assignCodes ns xs).zipIdx i).filterMap fun ((n, rev), sym) =>
    if n = 0 then none else some ⟨sym,n,rev⟩

theorem assignments_cons (l i : Nat) (xs ns : List Nat) :
    assignments (l::xs) ns i =
    if l = 0 then assignments xs ns (i+1) else
      ⟨i,l,bitReverseNat l (ns.getD l 0)⟩ ::
        assignments xs (ns.set l (ns.getD l 0+1)) (i+1) := by
  have ha : assignCodes ns (l::xs) =
      if l = 0 then (0,0) :: assignCodes ns xs
      else (l,bitReverseNat l (ns.getD l 0)) :: assignCodes (ns.set l (ns.getD l 0+1)) xs :=
    by rfl
  unfold assignments
  rw [ha]
  by_cases h : l = 0 <;> simp [h]

theorem rev_eq (l x : Nat) (hl : l ≤ 32) :
    BitOps.bitReverseNat l (x % 2^32) = bitReverseNat l x := by
  suffices ∀ m, l ≤ m → BitOps.bitReverseNat l (x % 2^m) = bitReverseNat l x from this _ hl
  clear hl
  induction l generalizing x with
  | zero => intros; rfl
  | succ l ih =>
    rintro (_|m) h
    · contradiction
    rw [BitOps.bitReverseNat,bitReverseNat,Nat.pow_succ',Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..),
      mod_div_digit,ih _ _ (Nat.le_of_succ_le_succ h)]

theorem rev_word {l : UInt64} {t ns} (hi : 0 < l.toNat) (hm : l.toNat ≤ 15)
    (ht : Next t ns) :
    (BitOps.bitReverse l.toUInt32 (t.get l)).toUInt64.toNat =
      bitReverseNat l.toNat (ns.getD l.toNat 0) := by
  have el : l.toUInt32.toNat = l.toNat := by rw [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_toUInt64, BitOps.bitReverse_toNat _ _ (by omega),el,get_cell,ht.2.2 _ hi hm,
    UInt32.toNat_ofNat',rev_eq _ _ (by omega)]

/- At level l the occupied interval ends at frontier xs l. Scaling to
a deeper level preserves separation, including when a level is empty. -/
abbrev frontier (xs : List Nat) (l : Nat) := nextCode xs l + blCount xs l

theorem frontier_add (xs : List Nat) (x l : Nat) :
    frontier (xs ++ [x]) l = frontier xs l +
      (if 0 < x ∧ x ≤ l then 2^(l-x) else 0) := by
  induction l with
  | zero =>
    rw [ite_eq_right (fun h => Nat.not_lt_of_ge h.2 h.1)]
    rfl
  | succ l ih =>
    change frontier (xs ++ [x]) l * 2 + blCount _ _ =
      frontier xs l * 2 + blCount _ _ + _
    rw [ih]
    by_cases h : x = l+1
    · subst x
      simp [frontier,blCount, List.count_append, Nat.add_assoc, Nat.not_succ_le_self]
    have eq : blCount (xs ++ [x]) (l+1) = blCount xs (l+1) := by
      simp [blCount, List.count_append, h]
    rw [eq]
    by_cases hx : 0 < x ∧ x ≤ l
    · rw [ite_eq_left hx, ite_eq_left (And.intro hx.1 (Nat.le_succ_of_le hx.2)), show l+1-x = l-x+1 by omega, Nat.pow_succ]
      omega
    · rw [ite_eq_right hx, ite_eq_right (fun p => hx ⟨p.1,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne p.2 h)⟩)]
      omega

theorem frontier_sum (xs : List Nat) (hb : ∀ x ∈ xs, x ≤ 15) :
    frontier xs 15 = kraftSum xs := by
  generalize he : xs.reverse = ys
  rw [← List.reverse_reverse xs, he] at hb ⊢
  clear he xs
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons] at hb ⊢
    have hx := hb x (by simp)
    rw [frontier_add, ih (fun y hy => hb y (by simp [hy]))]
    by_cases hz : x = 0
    · simp [hz,kraftSum]
    · simp [kraftSum,hz,Nat.pos_of_ne_zero hz,hx,maxCodeBits]

theorem separate (xs : List Nat) {i j : Nat} (h : i < j) :
    frontier xs i * 2^(j-i) ≤ nextCode xs j := by
  induction j with
  | zero => contradiction
  | succ j ih =>
    change _ ≤ frontier xs j * 2
    rw [show j+1-i = j-i+1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|lt
    · simp [e]
    exact Nat.le_trans (ih lt) (Nat.le_add_right ..)

theorem frontier_fit {xs : List Nat} (hf : frontier xs 15 ≤ 2^15)
    {i : Nat} (hi : i ≤ 15) : frontier xs i ≤ 2^i := by
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · exact hf
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (15-i))
  rw [← Nat.pow_add, Nat.add_sub_of_le hi]
  exact Nat.le_trans (separate xs lt) (Nat.le_trans (Nat.le_add_right ..) hf)

theorem reversed_lt (l x : Nat) : bitReverseNat l x < 2^l := by
  induction l generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ l ih =>
    rw [bitReverseNat, Nat.pow_succ, Nat.mul_two]
    have h := Nat.mod_lt x (by decide : 0 < 2)
    apply Nat.add_lt_add_of_le_of_lt _ (ih _)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^l) (Nat.le_of_lt_succ h)

theorem rev_inj {l x y : Nat} (hx : x < 2^l) (hy : y < 2^l)
    (e : bitReverseNat l x = bitReverseNat l y) : x = y := by
  induction l generalizing x y with
  | zero => simp at hx hy; omega
  | succ l ih =>
    rw [bitReverseNat,bitReverseNat] at e
    have low := congrArg (· % 2^l) e
    rw [Nat.mul_comm (x%2), Nat.mul_comm (y%2), Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (reversed_lt ..), Nat.mod_eq_of_lt (reversed_lt ..)] at low
    have high := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos l)
      (Nat.add_right_cancel (e.trans (congrArg (_ + ·) low.symm)))
    rw [Nat.pow_succ] at hx hy
    have eq := ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy) low
    omega

theorem rev_prefix {i j x y : Nat} (h : i ≤ j) (hx : x < 2^i) (hy : y < 2^j)
    (e : bitReverseNat j y % 2^i = bitReverseNat i x) : y / 2^(j-i) = x := by
  induction j generalizing y with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp at hx hy
    simp [hx,hy]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · rw [Nat.mod_eq_of_lt (reversed_lt ..)] at e
      simpa using rev_inj hy hx e
    have le := Nat.le_of_lt_succ lt
    rw [bitReverseNat,Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 le) _),Nat.zero_add,Nat.mod_mod] at e
    rw [show j+1-i = j-i+1 by omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rw [Nat.pow_succ] at hy
    exact ih le ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy) e

def InRange (widths ns : List Nat) (a : Code) : Prop :=
  0 < a.len ∧ a.len ≤ 15 ∧ a.sym < 320 ∧
  ∃ x, ns.getD a.len 0 ≤ x ∧ x < ns.getD a.len 0 + widths.count a.len ∧
    a.rev = bitReverseNat a.len x

theorem assigned_range {xs ns : List Nat} {i : Nat} (sz : ns.length = 16)
    (hb : ∀ l ∈ xs, l ≤ 15) (hi : i + xs.length ≤ 320)
    (fit : ∀ j, 0 < j → j ≤ 15 → ns.getD j 0 + xs.count j ≤ 2^j) :
    (∀ a ∈ assignments xs ns i, InRange xs ns a) ∧
    (∀ a ∈ assignments xs ns i, ∀ b ∈ assignments xs ns i,
      a.len = b.len → a.rev = b.rev → a = b) := by
  induction xs generalizing ns i with
  | nil => simp [assignments,assignCodes]
  | cons l xs ih =>
    rw [assignments_cons]
    rw [List.length_cons] at hi
    have hl := hb l (.head _)
    have ht := fun y hy => hb y (List.mem_cons_of_mem l hy)
    split
    · rename_i hz
      obtain ⟨r,u⟩ := ih (i := i+1) sz ht (by omega) (by
        intro j p m; have := fit j p m; rw [List.count_cons] at this; split at this <;> omega)
      refine ⟨fun a ha => ?_,u⟩
      obtain ⟨p,m,s,x,lo,up,e⟩ := r a ha
      exact ⟨p,m,s,x,lo,by rw [List.count_cons]; split <;> omega,e⟩
    · rename_i nz
      have get : ∀ j, (ns.set l (ns.getD l 0+1)).getD j 0 =
          if l = j then ns.getD l 0+1 else ns.getD j 0 := by
        intro j
        simp only [List.getD_eq_getElem?_getD,List.getElem?_set,
          ite_eq_left (by omega : l < ns.length)]
        by_cases e : l = j
        · simp [e]
        · simp [e]
      obtain ⟨r,u⟩ := ih (i := i+1) (ns := ns.set l (ns.getD l 0+1)) (by simp [sz]) ht (by omega) (by
        intro j p m
        have := fit j p m
        rw [get]
        rw [List.count_cons] at this
        by_cases eq : l = j <;> simp [eq] at this ⊢ <;> omega)
      have different : ∀ b ∈ assignments xs (ns.set l (ns.getD l 0+1)) (i+1),
          l = b.len → bitReverseNat l (ns.getD l 0) ≠ b.rev := by
        intro b hb' len e
        obtain ⟨p,m,_,x,lo,up,rev⟩ := r b hb'
        rw [get,ite_eq_left len] at lo up
        rw [← len] at up
        rw [rev,← len] at e
        have bound := fit l (Nat.pos_of_ne_zero nz) hl
        rw [List.count_cons_self] at bound
        have := rev_inj (by omega) (by omega) e
        omega
      constructor
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨Nat.pos_of_ne_zero nz,hl,by dsimp; omega,ns.getD l 0, Nat.le_refl _,
            by simp,rfl⟩
        obtain ⟨p,m,s,x,lo,up,e⟩ := r a ha
        rw [get] at lo up
        refine ⟨p,m,s,x,?_,?_,e⟩
        · by_cases eq : l = a.len <;> simp [eq] at lo ⊢ <;> omega
        · rw [List.count_cons]
          by_cases eq : l = a.len <;> simp [eq] at up ⊢ <;> omega
      · intro a ha b hb' len rev
        rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb' with rfl|hb'
        · rfl
        · exact False.elim (different b hb' len rev)
        · exact False.elim (different a ha len.symm rev.symm)
        · exact u a ha b hb' len rev

def cursors (xs : List Nat) := (List.range 16).map (nextCode xs)
def canonical (xs : List Nat) := assignments xs (cursors xs) 0

theorem canonical_ok {xs : List Nat} (valid : validKraft xs = true)
    (bound : kraftSum xs ≤ 32768) (size : xs.length ≤ 320) :
    buildCanonicalTable xs = some (canonical xs) := by
  have hb : ∀ l ∈ xs, l ≤ 15 := fun l hl =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 l hl)
  have get : ∀ j, j ≤ 15 → (cursors xs).getD j 0 = nextCode xs j := by
    intro j hj
    rw [cursors,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega)]
    rfl
  have fit : ∀ j, 0 < j → j ≤ 15 → (cursors xs).getD j 0 + xs.count j ≤ 2^j := by
    intro j p m
    rw [get j m, ← show blCount xs j = xs.count j by simp [blCount,Nat.ne_of_gt p]]
    exact frontier_fit (by rw [frontier_sum xs hb]; exact bound) m
  have ⟨r,u⟩ := assigned_range (ns := cursors xs) (i := 0) (by simp [cursors]) hb
    (by simpa using size) fit
  have pf : prefixFree (canonical xs) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨p,m,s,x,lo,up,e⟩ := r a ha
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨p,m,by omega⟩,List.all_eq_true.mpr ?_⟩
    intro b hb'
    obtain ⟨q,n,_,y,ly,uy,f⟩ := r b hb'
    apply decide_eq_true
    intro le eq
    have hx := Nat.lt_of_lt_of_le up (fit _ p m)
    have hy := Nat.lt_of_lt_of_le uy (fit _ q n)
    rw [e,f] at eq
    rcases Nat.eq_or_lt_of_le le with same|lt
    · rw [same,Nat.mod_eq_of_lt (reversed_lt ..)] at eq
      exact u b hb' a ha same.symm (by rw [e,f,same,eq])
    have pre := rev_prefix (Nat.le_of_lt lt) hx hy eq
    rw [get _ m, ← show blCount xs a.len = xs.count a.len by simp [blCount,Nat.ne_of_gt p]] at up
    rw [get _ n] at ly
    have low := Nat.le_trans (separate xs lt) ly
    have : frontier xs a.len ≤ x := pre ▸ (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr low
    exact False.elim (Nat.not_le_of_lt up this)
  simp only [buildCanonicalTable,buildCanonicalCodes,valid,ite_true,Option.bind_eq_bind,Option.bind]
  change (if prefixFree (canonical xs) then some (canonical xs) else none) = _
  rw [ite_eq_left pf]

theorem hit {ct a} (pf : prefixFree ct = true) (mem : a ∈ ct)
    (lt : a.rev < 2^a.len) (rest : List Bool) :
    readSymbol ct (natToBits a.len a.rev ++ rest) = some (a.sym,rest) := by
  have eq : bitsToNat ((natToBits a.len a.rev ++ rest).take a.len) = a.rev := by
    simp [bitsToNat_natToBits,Nat.mod_eq_of_lt lt]
  unfold readSymbol
  rw [decodeSymbolSpec_hit pf mem (by simp) eq]
  simp

structure Book where
  lens : LinU16Buf
  codes : LinU32Buf

structure Counters where
  buf : LinU32Buf
  size : buf.data.size = 16

structure Work where
  tree : LinU32Buf
  counts : Counters
  runs : LinU32Buf
  freq : LinU32Buf
  cl : Book
  lit : Book
  dist : Book

def Book.freeThen {α : Type} (b : Book) (x : α) : α :=
  let ⟨l,c⟩ := b
  l.freeThen (c.freeThen x)

def Work.freeThen {α : Type} (wk : Work) (x : α) : α :=
  let ⟨a,c,r,f,t,l,d⟩ := wk
  a.freeThen (c.buf.freeThen (r.freeThen (f.freeThen
    (t.freeThen (l.freeThen (d.freeThen x))))))

def bookAlloc (n : UInt64) : Option Book :=
  match LinU16Buf.alloc n with
  | none => none
  | some l =>
    match LinU32Buf.alloc n with
    | none => l.freeThen none
    | some c => some ⟨l,c⟩

def countersAlloc (_ : Unit) : Option Counters :=
  match h : LinU32Buf.alloc 16 with
  | none => none
  | some c => some ⟨c,by
    unfold LinU32Buf.alloc at h
    split at h <;> try contradiction
    cases h
    simp⟩

/-- Allocate the workspace around existing literal and distance widths. -/
def workWith (ll dl : LinU16Buf) : Option Work :=
  match LinU32Buf.alloc 286 with
  | none => ll.freeThen (dl.freeThen none)
  | some lt =>
    match LinU32Buf.alloc 30 with
    | none => ll.freeThen (lt.freeThen (dl.freeThen none))
    | some dt =>
      let lit : Book := ⟨ll,lt⟩
      let dist : Book := ⟨dl,dt⟩
      match LinU32Buf.alloc 1446 with
      | none => lit.freeThen (dist.freeThen none)
      | some a =>
        match LinU32Buf.alloc 316 with
        | none => a.freeThen (lit.freeThen (dist.freeThen none))
        | some r =>
          match LinU32Buf.alloc 19 with
          | none => r.freeThen (a.freeThen (lit.freeThen (dist.freeThen none)))
          | some f =>
            match bookAlloc 19 with
            | none => f.freeThen (r.freeThen (a.freeThen (lit.freeThen (dist.freeThen none))))
            | some c =>
              match countersAlloc () with
              | none => c.freeThen (f.freeThen (r.freeThen (a.freeThen (lit.freeThen (dist.freeThen none)))))
              | some k => some ⟨a,k,r,f,c,lit,dist⟩

theorem workWith_lens {ll dl wk} (h : workWith ll dl = some wk) :
    wk.lit.lens = ll ∧ wk.dist.lens = dl := by
  unfold workWith at h
  repeat' first | contradiction | split at h | dsimp only at h
  cases h
  exact ⟨rfl,rfl⟩

def workAlloc (_ : Unit) : Option Work :=
  match LinU16Buf.alloc 286 with
  | none => none
  | some l =>
    match LinU16Buf.alloc 30 with
    | none => l.freeThen none
    | some d => workWith l d

def entries (a : LinU16Buf) (codes tbl : LinU32Buf) (i n : UInt64) :
    LinU32Buf × Book :=
  if n = 0 then (codes,⟨a,tbl⟩) else
  let l := (a.get i).toUInt64
  if l = 0 then entries a codes tbl (i+1) (n-1)
  else
    let code := codes.get l
    let rev := BitOps.bitReverse l.toUInt32 code
    entries a (codes.set l (code+1)) (tbl.set i (256*rev+l.toUInt32)) (i+1) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def Stored (t : LinU32Buf) (ct : CanonicalTable) (j l : Nat) : Prop :=
  ∃ v, v < 2^l ∧ Code.mk j l v ∈ ct ∧ cell t j = packEntry l v

theorem entries_ok {a : LinU16Buf} {b : Book} {codes t k : LinU32Buf} {i n : UInt64} {xs ns : List Nat}
    (h : entries a codes t i n = (k,b)) (hv : Widths a i.toNat xs)
    (hn : n.toNat = xs.length) (ht : Next codes ns) (sz : i.toNat + xs.length ≤ t.data.size)
    (hl : ∀ x ∈ xs, x ≤ 15) :
    k.data.size = 16 ∧ b.lens = a ∧ (∀ j, j < i.toNat → cell b.codes j = cell t j) ∧
    ∀ j, j < xs.length → xs.getD j 0 ≠ 0 →
      Stored b.codes (assignments xs ns i.toNat) (i.toNat+j) (xs.getD j 0) := by
  induction xs generalizing codes t i n ns with
  | nil =>
    rw [entries,ite_eq_left (show n = 0 from UInt64.toNat_inj.mp hn)] at h
    cases h
    exact ⟨ht.1,rfl,fun _ _ => rfl,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | cons x xs ih =>
    rw [List.length_cons] at hn sz
    have ne : n ≠ 0 := fun h => by subst n; exact Nat.zero_ne_add_one _ hn
    have en := pred64_nat ne
    have ei : (i+1).toNat = i.toNat+1 := by
      have hh := hv.1
      rw [List.length_cons] at hh
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨eq,tail⟩ := widths_cons hv
    rw [UInt64.ofNat_toNat] at eq
    rw [← ei] at tail
    let l := (a.get i).toUInt64
    have el : l.toNat = x := (UInt16.toNat_toUInt64 _).trans eq
    have le : l.toNat ≤ 15 := el ▸ hl x (.head _)
    have rest := fun y hy => hl y (List.mem_cons_of_mem x hy)
    rw [assignments_cons]
    rw [entries,ite_eq_right ne] at h
    dsimp only at h
    split at h
    · rename_i hz
      have ex : x = 0 := el.symm.trans (congrArg UInt64.toNat hz)
      obtain ⟨size,e,k,r⟩ := ih h tail (by omega) ht (by omega) rest
      rw [ite_eq_left ex,← ei]
      refine ⟨size,e,fun j hj => k j (by omega),?_⟩
      rintro (_|j) hj p
      · exact False.elim (p ex)
      rw [Nat.add_comm j 1,← Nat.add_assoc,← ei,Nat.one_add]
      exact r j (Nat.lt_of_succ_lt_succ hj) p
    · rename_i nz
      have hp : 0 < l.toNat := Nat.pos_of_ne_zero fun eq => nz (UInt64.toNat_inj.mp eq)
      obtain ⟨size,e,k,r⟩ := ih h tail (by omega) (next_set ht hp le)
        (by simp only [LinU32Buf.set,Array.size_setIfInBounds]; omega) rest
      have ev := rev_word hp le ht
      rw [UInt32.toNat_toUInt64] at ev
      rw [← el,ite_eq_right (Nat.ne_of_gt hp),← ei]
      refine ⟨size,e,fun j hj => ?_,?_⟩
      · rw [k j (by omega), set_cell _ _ _ (by omega), ite_eq_right (by omega)]
      rintro (_|j) hj p
      · refine ⟨_,reversed_lt _ _,.head _,?_⟩
        change cell b.codes i.toNat = packEntry l.toNat (bitReverseNat l.toNat (ns.getD l.toNat 0))
        rw [k _ (by omega),set_cell _ _ _ (by omega),ite_eq_left rfl,packEntry,
          UInt32.ofNat_add,UInt32.ofNat_mul,← ev,UInt32.ofNat_toNat]
        rfl
      obtain ⟨v,lt,mem,word⟩ := r j (Nat.lt_of_succ_lt_succ hj) p
      rw [Nat.add_comm j 1,← Nat.add_assoc,← ei,Nat.one_add]
      exact ⟨v,lt,.tail _ mem,word⟩

end HuffEnc

open HuffEnc

def toNatList (a : LinU16Buf) (n : UInt64) :=
  (List.range n.toNat).map fun i => (a.get (UInt64.ofNat i)).toNat

namespace HuffEnc

@[simp] theorem view_length (a n) : (toNatList a n).length = n.toNat := by simp [toNatList]

theorem view (a n) : Widths a 0 (toNatList a n) := by
  refine ⟨by simpa using n.toNat_lt,fun j hj => ?_⟩
  rw [view_length] at hj
  rw [Nat.zero_add,toNatList,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hj]
  rfl

structure Certified (a : LinU16Buf) (n : UInt64) (t : LinU32Buf) (strict : Bool) : Prop where
  table : buildCanonicalTable (toNatList a n) = some (canonical (toNatList a n))
  full : strict = true → kraftSum (toNatList a n) = 32768
  lookup : ∀ j : UInt64, j < n → (a.get j).toNat ≠ 0 →
    Stored t (canonical (toNatList a n)) j.toNat (a.get j).toNat

def buildBook (a : LinU16Buf) (t c : LinU32Buf) (n : UInt64) (strict : Bool) :
    Option (LinU32Buf × Book) :=
  if n > 320 || n > a.len || n > t.len then a.freeThen (t.freeThen (c.freeThen none)) else
  match histogram a (c.fill 0) 0 n 0 0 strict with
  | none => t.freeThen none
  | some (l,u) => some (entries l (firstCodes u 1 0) t 0 n)

theorem buildBook_ok {a t c n strict u b} (sz : c.data.size = 16)
    (h : buildBook a t c n strict = some (u,b)) :
    u.data.size = 16 ∧ b.lens = a ∧ Certified a n b.codes strict ∧
      ∀ x ∈ toNatList a n, x ≤ 15 := by
  unfold buildBook at h
  split at h <;> try contradiction
  rename_i size
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at size
  have hm : (toNatList a n).length ≤ 320 := by
    rw [view_length]; exact UInt64.not_lt.mp size.1.1
  have ht : Hist (c.fill 0) [] 0 0 := by
    refine ⟨⟨by simp [LinU32Buf.fill,sz],fun j _ hj => ?_⟩,rfl,rfl,by simp,Nat.le_refl _⟩
    simp [cell,LinU32Buf.fill,sz,show j < 16 by omega]
  split at h <;> try contradiction
  rename_i lens v hh
  have hv := view a n
  have hn := (view_length a n).symm
  obtain ⟨heq,cnt,valid,full⟩ := histogram_sound hh hv hn ht (by simpa using hm)
  subst lens
  simp only [List.nil_append] at cnt valid full
  have hb : ∀ x ∈ toNatList a n, x ≤ 15 := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 x hx)
  have nx := firstCodes_sound (toNatList a n) v 1 (by decide) cnt.1 (by
    intro j hj hj'
    rw [ite_eq_right (by exact Nat.not_lt_of_ge hj), cnt.2 _ hj hj'])
  have le : n.toNat ≤ t.len.toNat := UInt64.not_lt.mp size.2
  have space : n.toNat ≤ t.data.size := Nat.le_trans le (Nat.mod_le _ _)
  have ⟨sz',eq',_,k⟩ := entries_ok (ns := cursors (toNatList a n)) (Option.some.inj h) hv hn nx
    (by rw [view_length,UInt64.toNat_zero,Nat.zero_add]; exact space) hb
  refine ⟨sz',eq',⟨canonical_ok valid ?_ hm,full,?_⟩,hb⟩
  · have ok := (Bool.and_eq_true_iff.mp valid).2
    simp only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with (e|e)|e
    · exact Nat.le_of_eq e
    · rw [← filterKraft,e]; decide
    · rw [← filterKraft, (zero_filter _).mpr e]; decide
  · intro j hj p
    have lt : j.toNat < (toNatList a n).length := by rw [view_length]; exact hj
    have val := hv.2 _ lt
    rw [Nat.zero_add,UInt64.ofNat_toNat] at val
    have stored := k _ lt (val ▸ p)
    rw [← val] at stored
    change Stored _ _ (0+j.toNat) _ at stored
    rw [Nat.zero_add] at stored
    exact stored

def certify (b : Book) (k : Counters) (n : UInt64) (strict : Bool) :
    Option (Book × Counters) :=
  let ⟨l,t⟩ := b
  let ⟨c,sz⟩ := k
  match h : buildBook l t c n strict with
  | none => none
  | some (u,b) => some (b,⟨u,(buildBook_ok sz h).1⟩)

def Good (b : Book) (n : UInt64) (strict : Bool) : Prop :=
  Certified b.lens n b.codes strict ∧ ∀ x ∈ toNatList b.lens n, x ≤ 15

theorem certify_ok {b k n strict b' k'} (h : certify b k n strict = some (b',k')) :
    b'.lens = b.lens ∧ Good b' n strict := by
  obtain ⟨l,t⟩ := b
  obtain ⟨c,sz⟩ := k
  unfold certify at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i u a he
  cases h
  obtain ⟨_,eq,cert,bound⟩ := buildBook_ok sz he
  exact ⟨eq,by unfold Good; rw [eq]; exact ⟨cert,bound⟩⟩

def build (a : LinU16Buf) (n : UInt64) (strict : Bool) : Option (LinU16Buf × LinU32Buf) :=
  if n > 320 then a.freeThen none else
  match countersAlloc () with
  | none => a.freeThen none
  | some k =>
    match LinU32Buf.alloc n with
    | none => a.freeThen (k.buf.freeThen none)
    | some t =>
      match certify ⟨a,t⟩ k n strict with
      | none => none
      | some (b,k) => k.buf.freeThen (some (b.lens,b.codes))

theorem build_ok {a b t n strict} (h : build a n strict = some (b,t)) :
    b = a ∧ Certified a n t strict := by
  unfold build at h
  repeat' first | contradiction | split at h
  rename_i book k he
  simp only [LinU32Buf.freeThen_eq] at h
  cases h
  obtain ⟨eq,ok,_⟩ := certify_ok he
  exact ⟨eq,by rw [eq] at ok; exact ok⟩

end HuffEnc

def buildEncTableStrict (lengths : LinU16Buf) (numSyms : UInt64) :=
  HuffEnc.build lengths numSyms true

def buildEncTable (lengths : LinU16Buf) (numSyms : UInt64) :=
  HuffEnc.build lengths numSyms false

theorem buildEncTable_sound {a b : LinU16Buf} {n : UInt64} {t : LinU32Buf} {ct : CanonicalTable}
    (h : buildEncTable a n = some (b,t))
    (hc : buildCanonicalTable (toNatList a n) = some ct) (sym : UInt64) (hs : sym < n)
    (hl : 0 < (a.get sym).toNat) :
    b = a ∧ ∃ v, let l := (a.get sym).toNat
                v < 2^l ∧ t.get sym = packEntry l v ∧ Code.mk sym.toNat l v ∈ ct ∧
                ∀ rest, readSymbol ct (natToBits l v ++ rest) = some (sym.toNat,rest) := by
  obtain ⟨eq,cert⟩ := build_ok (strict := false) h
  rw [cert.table] at hc
  cases hc
  obtain ⟨v,lt,mem,word⟩ := cert.lookup sym hs (Nat.ne_of_gt hl)
  exact ⟨eq,v,lt,word,mem,
    hit (a := ⟨sym.toNat, (a.get sym).toNat, v⟩) (built_prefixFree cert.table) mem lt⟩

theorem buildEncTableStrict_sound {a b : LinU16Buf} {n : UInt64} {t : LinU32Buf} {ct : CanonicalTable}
    (h : buildEncTableStrict a n = some (b,t))
    (hc : buildCanonicalTable (toNatList a n) = some ct) (sym : UInt64) (hs : sym < n)
    (hl : 0 < (a.get sym).toNat) :
    b = a ∧ kraftSum (toNatList a n) = 32768 ∧
    ∃ v, let l := (a.get sym).toNat
         v < 2^l ∧ t.get sym = packEntry l v ∧ Code.mk sym.toNat l v ∈ ct ∧
         ∀ rest, readSymbol ct (natToBits l v ++ rest) = some (sym.toNat,rest) := by
  obtain ⟨eq,cert⟩ := build_ok (strict := true) h
  rw [cert.table] at hc
  cases hc
  obtain ⟨v,lt,mem,word⟩ := cert.lookup sym hs (Nat.ne_of_gt hl)
  exact ⟨eq,cert.full rfl,v,lt,word,mem,
    hit (a := ⟨sym.toNat, (a.get sym).toNat, v⟩) (built_prefixFree cert.table) mem lt⟩

namespace HuffEnc

@[inline] def writeEntry (w : BitWriter) (entry : UInt32) :=
  w.writeBits (entry >>> 8).toUInt64 (entry &&& 255).toUInt64

theorem entry_ok {w w' : BitWriter} {entry : UInt32} {l v : Nat}
    (hw : w.Wf) (word : entry = packEntry l v) (lt : v < 2^l) (hl : l ≤ 15)
    (h : writeEntry w entry = some w') :
    w'.Wf ∧ w'.bits = w.bits ++ natToBits l v := by
  obtain ⟨tag,pay⟩ := unpackEntry_packEntry (tag := l) (payload := v) (by omega)
    (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
  have el : (entry &&& 255).toUInt64.toNat = l := by
    rw [word,UInt32.toNat_toUInt64,UInt32.toNat_and]
    change _ &&& (2^8 - 1) = _
    rw [mask_mod]
    exact tag
  have ev : (entry >>> 8).toUInt64.toNat = v := by
    rw [word,UInt32.toNat_toUInt64,UInt32.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
    exact pay
  unfold writeEntry at h
  have le : (entry &&& 255).toUInt64.toNat ≤ 32 := by omega
  exact ⟨BitWriter.writeBits_wf hw le h,by rw [BitWriter.writeBits_bits hw le h,el,ev]⟩

end HuffEnc

@[inline] def writeSym (w : BitWriter) (tbl : LinU32Buf) (sym : UInt64) : Option BitWriter :=
  writeEntry w (tbl.get sym)

theorem writeSym_sound {w w' : BitWriter} {t : LinU32Buf} {sym : UInt64} {l v : Nat}
    {ct : CanonicalTable} (hw : w.Wf) (word : t.get sym = packEntry l v)
    (mem : Code.mk sym.toNat l v ∈ ct) (pf : prefixFree ct = true)
    (lt : v < 2^l) (hl : 1 ≤ l ∧ l ≤ 15) (h : writeSym w t sym = some w') :
    w'.bits = w.bits ++ natToBits l v ∧
    ∀ rest, readSymbol ct (natToBits l v ++ rest) = some (sym.toNat,rest) :=
  ⟨(entry_ok hw word lt hl.2 h).2,hit (a := ⟨sym.toNat,l,v⟩) pf mem lt⟩

/-! ## Fixed alphabets (RFC 1951 §3.2.6) -/

def fixedLitLenEncBytes : ByteArray := ByteArray.mk #[
  8, 12, 0, 0, 8, 140, 0, 0, 8, 76, 0, 0, 8, 204, 0, 0, 8, 44, 0, 0, 8, 172, 0, 0,
  8, 108, 0, 0, 8, 236, 0, 0, 8, 28, 0, 0, 8, 156, 0, 0, 8, 92, 0, 0, 8, 220, 0, 0,
  8, 60, 0, 0, 8, 188, 0, 0, 8, 124, 0, 0, 8, 252, 0, 0, 8, 2, 0, 0, 8, 130, 0, 0,
  8, 66, 0, 0, 8, 194, 0, 0, 8, 34, 0, 0, 8, 162, 0, 0, 8, 98, 0, 0, 8, 226, 0, 0,
  8, 18, 0, 0, 8, 146, 0, 0, 8, 82, 0, 0, 8, 210, 0, 0, 8, 50, 0, 0, 8, 178, 0, 0,
  8, 114, 0, 0, 8, 242, 0, 0, 8, 10, 0, 0, 8, 138, 0, 0, 8, 74, 0, 0, 8, 202, 0, 0,
  8, 42, 0, 0, 8, 170, 0, 0, 8, 106, 0, 0, 8, 234, 0, 0, 8, 26, 0, 0, 8, 154, 0, 0,
  8, 90, 0, 0, 8, 218, 0, 0, 8, 58, 0, 0, 8, 186, 0, 0, 8, 122, 0, 0, 8, 250, 0, 0,
  8, 6, 0, 0, 8, 134, 0, 0, 8, 70, 0, 0, 8, 198, 0, 0, 8, 38, 0, 0, 8, 166, 0, 0,
  8, 102, 0, 0, 8, 230, 0, 0, 8, 22, 0, 0, 8, 150, 0, 0, 8, 86, 0, 0, 8, 214, 0, 0,
  8, 54, 0, 0, 8, 182, 0, 0, 8, 118, 0, 0, 8, 246, 0, 0, 8, 14, 0, 0, 8, 142, 0, 0,
  8, 78, 0, 0, 8, 206, 0, 0, 8, 46, 0, 0, 8, 174, 0, 0, 8, 110, 0, 0, 8, 238, 0, 0,
  8, 30, 0, 0, 8, 158, 0, 0, 8, 94, 0, 0, 8, 222, 0, 0, 8, 62, 0, 0, 8, 190, 0, 0,
  8, 126, 0, 0, 8, 254, 0, 0, 8, 1, 0, 0, 8, 129, 0, 0, 8, 65, 0, 0, 8, 193, 0, 0,
  8, 33, 0, 0, 8, 161, 0, 0, 8, 97, 0, 0, 8, 225, 0, 0, 8, 17, 0, 0, 8, 145, 0, 0,
  8, 81, 0, 0, 8, 209, 0, 0, 8, 49, 0, 0, 8, 177, 0, 0, 8, 113, 0, 0, 8, 241, 0, 0,
  8, 9, 0, 0, 8, 137, 0, 0, 8, 73, 0, 0, 8, 201, 0, 0, 8, 41, 0, 0, 8, 169, 0, 0,
  8, 105, 0, 0, 8, 233, 0, 0, 8, 25, 0, 0, 8, 153, 0, 0, 8, 89, 0, 0, 8, 217, 0, 0,
  8, 57, 0, 0, 8, 185, 0, 0, 8, 121, 0, 0, 8, 249, 0, 0, 8, 5, 0, 0, 8, 133, 0, 0,
  8, 69, 0, 0, 8, 197, 0, 0, 8, 37, 0, 0, 8, 165, 0, 0, 8, 101, 0, 0, 8, 229, 0, 0,
  8, 21, 0, 0, 8, 149, 0, 0, 8, 85, 0, 0, 8, 213, 0, 0, 8, 53, 0, 0, 8, 181, 0, 0,
  8, 117, 0, 0, 8, 245, 0, 0, 8, 13, 0, 0, 8, 141, 0, 0, 8, 77, 0, 0, 8, 205, 0, 0,
  8, 45, 0, 0, 8, 173, 0, 0, 8, 109, 0, 0, 8, 237, 0, 0, 8, 29, 0, 0, 8, 157, 0, 0,
  8, 93, 0, 0, 8, 221, 0, 0, 8, 61, 0, 0, 8, 189, 0, 0, 8, 125, 0, 0, 8, 253, 0, 0,
  9, 19, 0, 0, 9, 19, 1, 0, 9, 147, 0, 0, 9, 147, 1, 0, 9, 83, 0, 0, 9, 83, 1, 0,
  9, 211, 0, 0, 9, 211, 1, 0, 9, 51, 0, 0, 9, 51, 1, 0, 9, 179, 0, 0, 9, 179, 1, 0,
  9, 115, 0, 0, 9, 115, 1, 0, 9, 243, 0, 0, 9, 243, 1, 0, 9, 11, 0, 0, 9, 11, 1, 0,
  9, 139, 0, 0, 9, 139, 1, 0, 9, 75, 0, 0, 9, 75, 1, 0, 9, 203, 0, 0, 9, 203, 1, 0,
  9, 43, 0, 0, 9, 43, 1, 0, 9, 171, 0, 0, 9, 171, 1, 0, 9, 107, 0, 0, 9, 107, 1, 0,
  9, 235, 0, 0, 9, 235, 1, 0, 9, 27, 0, 0, 9, 27, 1, 0, 9, 155, 0, 0, 9, 155, 1, 0,
  9, 91, 0, 0, 9, 91, 1, 0, 9, 219, 0, 0, 9, 219, 1, 0, 9, 59, 0, 0, 9, 59, 1, 0,
  9, 187, 0, 0, 9, 187, 1, 0, 9, 123, 0, 0, 9, 123, 1, 0, 9, 251, 0, 0, 9, 251, 1, 0,
  9, 7, 0, 0, 9, 7, 1, 0, 9, 135, 0, 0, 9, 135, 1, 0, 9, 71, 0, 0, 9, 71, 1, 0,
  9, 199, 0, 0, 9, 199, 1, 0, 9, 39, 0, 0, 9, 39, 1, 0, 9, 167, 0, 0, 9, 167, 1, 0,
  9, 103, 0, 0, 9, 103, 1, 0, 9, 231, 0, 0, 9, 231, 1, 0, 9, 23, 0, 0, 9, 23, 1, 0,
  9, 151, 0, 0, 9, 151, 1, 0, 9, 87, 0, 0, 9, 87, 1, 0, 9, 215, 0, 0, 9, 215, 1, 0,
  9, 55, 0, 0, 9, 55, 1, 0, 9, 183, 0, 0, 9, 183, 1, 0, 9, 119, 0, 0, 9, 119, 1, 0,
  9, 247, 0, 0, 9, 247, 1, 0, 9, 15, 0, 0, 9, 15, 1, 0, 9, 143, 0, 0, 9, 143, 1, 0,
  9, 79, 0, 0, 9, 79, 1, 0, 9, 207, 0, 0, 9, 207, 1, 0, 9, 47, 0, 0, 9, 47, 1, 0,
  9, 175, 0, 0, 9, 175, 1, 0, 9, 111, 0, 0, 9, 111, 1, 0, 9, 239, 0, 0, 9, 239, 1, 0,
  9, 31, 0, 0, 9, 31, 1, 0, 9, 159, 0, 0, 9, 159, 1, 0, 9, 95, 0, 0, 9, 95, 1, 0,
  9, 223, 0, 0, 9, 223, 1, 0, 9, 63, 0, 0, 9, 63, 1, 0, 9, 191, 0, 0, 9, 191, 1, 0,
  9, 127, 0, 0, 9, 127, 1, 0, 9, 255, 0, 0, 9, 255, 1, 0, 7, 0, 0, 0, 7, 64, 0, 0,
  7, 32, 0, 0, 7, 96, 0, 0, 7, 16, 0, 0, 7, 80, 0, 0, 7, 48, 0, 0, 7, 112, 0, 0,
  7, 8, 0, 0, 7, 72, 0, 0, 7, 40, 0, 0, 7, 104, 0, 0, 7, 24, 0, 0, 7, 88, 0, 0,
  7, 56, 0, 0, 7, 120, 0, 0, 7, 4, 0, 0, 7, 68, 0, 0, 7, 36, 0, 0, 7, 100, 0, 0,
  7, 20, 0, 0, 7, 84, 0, 0, 7, 52, 0, 0, 7, 116, 0, 0, 8, 3, 0, 0, 8, 131, 0, 0,
  8, 67, 0, 0, 8, 195, 0, 0, 8, 35, 0, 0, 8, 163, 0, 0, 8, 99, 0, 0, 8, 227, 0, 0]

def fixedDistEncBytes : ByteArray := ByteArray.mk #[
  5, 0, 0, 0, 5, 16, 0, 0, 5, 8, 0, 0, 5, 24, 0, 0, 5, 4, 0, 0, 5, 20, 0, 0,
  5, 12, 0, 0, 5, 28, 0, 0, 5, 2, 0, 0, 5, 18, 0, 0, 5, 10, 0, 0, 5, 26, 0, 0,
  5, 6, 0, 0, 5, 22, 0, 0, 5, 14, 0, 0, 5, 30, 0, 0, 5, 1, 0, 0, 5, 17, 0, 0,
  5, 9, 0, 0, 5, 25, 0, 0, 5, 5, 0, 0, 5, 21, 0, 0, 5, 13, 0, 0, 5, 29, 0, 0,
  5, 3, 0, 0, 5, 19, 0, 0, 5, 11, 0, 0, 5, 27, 0, 0, 5, 7, 0, 0, 5, 23, 0, 0,
  5, 15, 0, 0, 5, 31, 0, 0]

@[inline] def writeFixedLitLen (w : BitWriter) (sym : UInt64) : Option BitWriter :=
  writeEntry w ((RoBytes.ofByteArray fixedLitLenEncBytes).readU32LE (sym*4))

@[inline] def writeFixedDist (w : BitWriter) (dsym : UInt64) : Option BitWriter :=
  writeEntry w ((RoBytes.ofByteArray fixedDistEncBytes).readU32LE (dsym*4))

def fixedLitLenTable := canonical fixedLitLenLengths
def fixedDistTable := canonical fixedDistLengths

theorem fixedLitLen_built : buildCanonicalTable fixedLitLenLengths = some fixedLitLenTable :=
  canonical_ok fixedLitLenLengths_valid (by decide +kernel) (by decide +kernel)

theorem fixedDist_built : buildCanonicalTable fixedDistLengths = some fixedDistTable :=
  canonical_ok fixedDistLengths_valid (by decide +kernel) (by decide +kernel)

namespace HuffEnc

/-- Scan the bytes and widths in lockstep. Only the sixteen cursors persist. -/
def scanFixed (ns : List Nat) : List Nat → List UInt8 → Bool
  | [], [] => true
  | l::ls, a::b::c::d::bs =>
    let x := ns.getD l 0
    l != 0 && l ≤ 15 &&
      (a.toNat + 256*b.toNat + 65536*(c.toNat + 256*d.toNat) ==
        256 * bitReverseNat l x + l) &&
      scanFixed (ns.set l (x+1)) ls bs
  | _, _ => false

theorem fixedStart (ls) : cursors ls =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].map (nextCode ls) := rfl

theorem distScan : scanFixed (cursors fixedDistLengths) fixedDistLengths
    fixedDistEncBytes.data.toList = true := by
  rw [fixedStart]
  decide +kernel

theorem litScan : scanFixed (cursors fixedLitLenLengths) fixedLitLenLengths
    fixedLitLenEncBytes.data.toList = true := by
  rw [fixedStart]
  decide +kernel

def firstLE (bs : List UInt8) : UInt32 :=
  leU32 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)

theorem scan_sound {ls ns bs} (ok : scanFixed ns ls bs = true) (i j : Nat)
    (hj : j < ls.length) :
    ∃ l v, l ≤ 15 ∧ v < 2^l ∧ Code.mk (i+j) l v ∈ assignments ls ns i ∧
      firstLE (bs.drop (j*4)) = packEntry l v := by
  induction ls generalizing ns bs i j with
  | nil => contradiction
  | cons l ls ih =>
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => contradiction
    | a::b::c::d::bs =>
      rw [scanFixed] at ok
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at ok
      obtain ⟨⟨⟨nz,le⟩,eq⟩,tail⟩ := ok
      rw [assignments_cons,ite_eq_right nz]
      cases j with
      | zero =>
        refine ⟨l,_,le,reversed_lt ..,.head _,?_⟩
        change leU32 a b c d = packEntry l _
        rw [packEntry,← eq]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat', ← show (leU32 a b c d).toNat =
          a.toNat + 256*b.toNat + 65536*(c.toNat + 256*d.toNat) by
            rw [leU32,join32_toNat,leU16_toNat,leU16_toNat]]
        exact (Nat.mod_eq_of_lt (leU32 a b c d).toNat_lt).symm
      | succ j =>
        obtain ⟨l',v,le',lt,mem,word⟩ := ih tail (i+1) j (Nat.lt_of_succ_lt_succ hj)
        rw [Nat.succ_mul, Nat.add_comm j 1, ← Nat.add_assoc]
        exact ⟨l',v,le',lt,.tail _ mem,word⟩

theorem read_first (b : RoBytes) (i : UInt64) (hs : b.data.size < 2^64) (hi : i.toNat+4 ≤ b.data.size) :
    b.readU32LE i = firstLE (b.data.data.toList.drop i.toNat) := by
  rw [RoBytes.readU32LE_eq_of_le _ _ hs hi]
  have e (k : Nat) (hk : k < 4) :
      (b.data.data.toList.drop i.toNat).getD k 0 =
      b.data.data[i.toNat+k]'(by rw [ByteArray.size_data]; omega) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_drop,List.getElem?_eq_getElem
      (by rw [Array.length_toList,ByteArray.size_data]; omega),Array.getElem_toList]
    rfl
  rw [firstLE,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  have add (k : UInt64) (hk : k.toNat ≤ 3) : (i+k).toNat = i.toNat+k.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have e1 : (i+1).toNat = i.toNat+1 := add 1 (by decide)
  have e2 : (i+2).toNat = i.toNat+2 := add 2 (by decide)
  have e3 : (i+3).toNat = i.toNat+3 := add 3 (by decide)
  rw [RoBytes.getByte_eq_of_lt _ _ (by omega),RoBytes.getByte_eq_of_lt _ _ (by omega),
    RoBytes.getByte_eq_of_lt _ _ (by omega),RoBytes.getByte_eq_of_lt _ _ (by omega)]
  simp only [e1,e2,e3,Nat.add_zero]

theorem fixed_lookup {ls : List Nat} {b : ByteArray} {n : Nat}
    (ok : scanFixed (cursors ls) ls b.data.toList = true)
    (len : ls.length = n) (size : b.size = n*4) (small : n ≤ 288)
    {s : UInt64} (hs : s.toNat < n) :
    ∃ l v, l ≤ 15 ∧ v < 2^l ∧ Code.mk s.toNat l v ∈ canonical ls ∧
      (RoBytes.ofByteArray b).readU32LE (s*4) = packEntry l v := by
  obtain ⟨l,v,le,lt,mem,word⟩ := scan_sound ok 0 s.toNat (by omega)
  rw [Nat.zero_add] at mem
  have off : (s*4).toNat = s.toNat*4 := by
    rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (by change s.toNat*4 < 2^64; omega)]
    rfl
  have sz : (RoBytes.ofByteArray b).data.size = n*4 := size
  have e := read_first (RoBytes.ofByteArray b) (s*4) (by omega) (by omega)
  rw [off] at e
  exact ⟨l,v,le,lt,mem,e.trans word⟩

theorem fixed_decode {ls : List Nat} {b : ByteArray} {n : Nat}
    (built : buildCanonicalTable ls = some (canonical ls))
    (ok : scanFixed (cursors ls) ls b.data.toList = true)
    (len : ls.length = n) (size : b.size = n*4) (small : n ≤ 288)
    {w w' : BitWriter} {s : UInt64} (hw : w.Wf) (hs : s.toNat < n)
    (h : writeEntry w ((RoBytes.ofByteArray b).readU32LE (s*4)) = some w') :
    ∃ bits, w'.bits = w.bits ++ bits ∧
      ∀ rest, readSymbol (canonical ls) (bits ++ rest) = some (s.toNat,rest) := by
  obtain ⟨l,v,le,lt,mem,word⟩ := fixed_lookup ok len size small hs
  exact ⟨natToBits l v,(entry_ok hw word lt le h).2,
    hit (a := ⟨s.toNat,l,v⟩) (built_prefixFree built) mem lt⟩

end HuffEnc

theorem fixedLitLen_decode {w w' : BitWriter} {sym : UInt64} (hw : w.Wf) (hs : sym < 286)
    (h : writeFixedLitLen w sym = some w') :
    ∃ bits, w'.bits = w.bits ++ bits ∧
      ∀ rest, readSymbol fixedLitLenTable (bits ++ rest) = some (sym.toNat,rest) :=
  fixed_decode (n := 288) fixedLitLen_built litScan (by decide +kernel) (by decide +kernel)
    (by decide) hw (Nat.lt_trans (show sym.toNat < 286 from hs) (by decide)) h

theorem fixedDist_decode {w w' : BitWriter} {sym : UInt64} (hw : w.Wf) (hs : sym < 30)
    (h : writeFixedDist w sym = some w') :
    ∃ bits, w'.bits = w.bits ++ bits ∧
      ∀ rest, readSymbol fixedDistTable (bits ++ rest) = some (sym.toNat,rest) :=
  fixed_decode (n := 32) fixedDist_built distScan (by decide +kernel) (by decide +kernel)
    (by decide) hw (Nat.lt_trans (show sym.toNat < 30 from hs) (by decide)) h

/-! ## Length-limited Huffman construction

The scratch buffer contains sorted symbol numbers, two 32-bit planes for
node weights (a sum of 286 frequencies fits in 41 bits), then 16 counts.
A popped node's low word becomes its parent and finally its depth. -/
namespace HuffEnc

def insertLeaf (a : LinU32Buf) (k : UInt64) (sym freq : UInt32) : LinU32Buf :=
  if k = 0 then (a.set 0 sym).set 286 freq else
  let prev := a.get (286 + (k-1))
  if freq < prev then
    let s := a.get (k-1)
    insertLeaf ((a.set k s).set (286+k) prev) (k-1) sym freq
  else (a.set k sym).set (286+k) freq
termination_by k.toNat
decreasing_by exact pred64_lt (by assumption)

def collect (f a : LinU32Buf) (i n k : UInt64) : LinU32Buf × LinU32Buf × UInt64 :=
  if n = 0 then (f,a,k) else
  let freq := f.get i
  if freq = 0 then collect f a (i+1) (n-1) k
  else collect f (insertLeaf a k i.toUInt32 freq) (i+1) (n-1) (k+1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

theorem collect_freqs {f a i n k g b m} (h : collect f a i n k = (g,b,m)) : g = f := by
  rw [collect] at h
  split at h
  · cases h; rfl
  dsimp only at h
  split at h <;> exact collect_freqs h
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[inline] def weight (a : LinU32Buf) (i : UInt64) : UInt64 :=
  (a.get (286+i)).toUInt64 + (a.get (858+i)).toUInt64 * 4294967296

/-- Queue heads are the next leaf and the next internal node. -/
@[inline] def popNode (a : LinU32Buf) (k leaf node parent : UInt64) :
    LinU32Buf × UInt64 × UInt64 × UInt64 :=
  if leaf < k && (node = parent || weight a leaf ≤ weight a node) then
    let w := weight a leaf
    (a.set (286+leaf) parent.toUInt32, leaf+1, node, w)
  else
    let w := weight a node
    (a.set (286+node) parent.toUInt32, leaf, node+1, w)

def mergeTree (a : LinU32Buf) (k leaf node parent left : UInt64) : LinU32Buf :=
  if left = 0 then a.set (286+(parent-1)) 0 else
  let (a,leaf,node,x) := popNode a k leaf node parent
  let (a,leaf,node,y) := popNode a k leaf node parent
  let w := x+y
  let a := (a.set (286+parent) w.toUInt32).set (858+parent) (w / 4294967296).toUInt32
  mergeTree a k leaf node (parent+1) (left-1)
termination_by left.toNat
decreasing_by exact pred64_lt (by assumption)

def countDepths (a : LinU32Buf) (k limit n sum : UInt64) : LinU32Buf × UInt64 :=
  if n = 0 then (a,sum) else
  let i := n-1
  let parent := (a.get (286+i)).toUInt64
  let depth := (a.get (286+parent)).toUInt64 + 1
  if i < k then
    let l := if depth > limit then limit else depth
    let c := a.get (1430+l)
    countDepths (a.set (1430+l) (c+1)) k limit i (sum + (1 <<< (limit-l)))
  else countDepths (a.set (286+i) depth.toUInt32) k limit i sum
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

/-- Move one leaf at a time, starting at the deepest eligible level.
After overshooting, the smallest occupied unit divides the deficit. -/
def balance (a : LinU32Buf) (limit level sum target fuel : UInt64) : LinU32Buf :=
  if sum = target then a else
  if fuel = 0 then a else
  let c := a.get (1430+level)
  if c = 0 then balance a limit (level-1) sum target (fuel-1)
  else if sum > target then
    let d := a.get (1431+level)
    let a := (a.set (1430+level) (c-1)).set (1431+level) (d+1)
    let sum := sum - (1 <<< (limit-level-1))
    balance a limit (if sum > target then limit-1 else limit) sum target (fuel-1)
  else
    let d := a.get (1429+level)
    let a := (a.set (1430+level) (c-1)).set (1429+level) (d+1)
    balance a limit limit (sum + (1 <<< (limit-level))) target (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def assignDepths (a : LinU32Buf) (lens : LinU16Buf) (level i count fuel : UInt64) :
    LinU32Buf × LinU16Buf :=
  if fuel = 0 then (a,lens) else
  if count = 0 then
    if level = 1 then (a,lens) else
    let c := (a.get (1429+level)).toUInt64
    assignDepths a lens (level-1) i c (fuel-1)
  else
    let s := (a.get i).toUInt64
    assignDepths a (lens.set s level.toUInt16) level (i+1) (count-1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

/-- Produce candidate widths in caller-owned scratch. If the active alphabet
cannot fit, the zero widths fail the coverage check. -/
def lengths (freq a : LinU32Buf) (lens : LinU16Buf) (n limit : UInt64) (strict : Bool) :
    LinU32Buf × LinU32Buf × LinU16Buf :=
  let (f,a,k) := collect freq (a.fill 0) 0 n 0
  let lens := lens.fill 0
  (f, if k > 1 <<< limit then (a,lens)
      else if k = 0 then (a,if strict then (lens.set 0 1).set 1 1 else lens)
      else if k = 1 then
        let s := (a.get 0).toUInt64
        let lens := lens.set s 1
        (a,if strict then lens.set (if s = 0 then 1 else 0) 1 else lens)
      else
        let a := mergeTree a k 0 k k (k-1)
        let (a,sum) := countDepths a k limit (2*k-2) 0
        let a := balance a limit (limit-1) sum (1 <<< limit) (k*limit*limit*2)
        let c := (a.get (1430+limit)).toUInt64
        assignDepths a lens limit 0 c (k+limit))

theorem lengths_freqs {f t l n m strict g u a}
    (h : lengths f t l n m strict = (g,u,a)) : g = f := by
  unfold lengths at h
  generalize he : collect f (t.fill 0) 0 n 0 = p at h
  obtain ⟨f',b,k⟩ := p
  exact (Prod.mk.inj h).1.symm.trans (collect_freqs he)

def checkActive (f : LinU32Buf) (a : LinU16Buf) (n m : UInt64) :
    LinU32Buf × LinU16Buf × Bool :=
  if n = 0 then (f,a,true) else
  let i := n-1
  let l := (a.get i).toUInt64
  if f.get i = 0 || (1 ≤ l && l ≤ m) then checkActive f a i m
  else (f,a,false)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def Coverage (f : LinU32Buf) (a : LinU16Buf) (n m : UInt64) : Prop :=
  ∀ i : UInt64, i < n → 0 < f.get i → 1 ≤ (a.get i).toNat ∧ (a.get i).toNat ≤ m.toNat

theorem check_ok {f a n m g b} (h : checkActive f a n m = (g,b,true)) :
    g = f ∧ b = a ∧ Coverage f a n m := by
  rw [checkActive] at h
  split at h
  · rename_i hz
    cases h
    subst n
    exact ⟨rfl,rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  rename_i nz
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨rfl,rfl,c⟩ := check_ok h
    refine ⟨rfl,rfl,fun i hi hp => ?_⟩
    have := pred64_nat nz
    have lt : i.toNat < n.toNat := hi
    by_cases he : i.toNat = (n-1).toNat
    · have eq := UInt64.toNat_inj.mp he
      subst i
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases ok with e|⟨lo,up⟩
      · rw [e] at hp; exact False.elim (Nat.lt_irrefl _ hp)
      rw [← UInt16.toNat_toUInt64]
      exact ⟨lo,up⟩
    exact c i (show i.toNat < (n-1).toNat by omega) hp
  · cases h
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

end HuffEnc

def allActiveCovered (freqs : LinU32Buf) (lengths : LinU16Buf) (n maxBits : UInt64) : Bool :=
  let (f,a,ok) := checkActive freqs lengths n maxBits
  f.freeThen (a.freeThen ok)

theorem allActiveCovered_sound {f a n m} (h : allActiveCovered f a n m = true) :
    Coverage f a n m := by
  unfold allActiveCovered at h
  generalize he : checkActive f a n m = p at h
  obtain ⟨g,b,ok⟩ := p
  have eq : ok = true := h
  subst ok
  exact (check_ok he).2.2

/-- Check the width and coverage contract when building into existing buffers.
The block cost model uses the unchecked candidates and certifies only the selected books. -/
def buildCodeLengthsInto (freqs tree : LinU32Buf) (lens : LinU16Buf)
    (n maxBits : UInt64) (strict : Bool) : Option (LinU32Buf × LinU32Buf × LinU16Buf) :=
  if n > 286 || n > freqs.len || n > lens.len || tree.len < 1446 ||
      maxBits = 0 || maxBits > 15 || (strict && n < 2) then
    freqs.freeThen (tree.freeThen (lens.freeThen none))
  else
    let (f,tree,lens) := lengths freqs tree lens n maxBits strict
    let (f,lens,ok) := checkActive f lens n maxBits
    if ok then some (f,tree,lens) else f.freeThen (tree.freeThen (lens.freeThen none))

theorem buildCodeLengthsInto_sound {f tree lens n m strict g u a}
    (h : buildCodeLengthsInto f tree lens n m strict = some (g,u,a)) :
    g = f ∧ Coverage f a n m := by
  unfold buildCodeLengthsInto at h
  split at h <;> try contradiction
  generalize he : lengths f tree lens n m strict = p at h
  obtain ⟨v,t,b⟩ := p
  have same := lengths_freqs he
  subst v
  dsimp only at h
  generalize hc : checkActive f b n m = q at h
  obtain ⟨f',a',ok⟩ := q
  dsimp only at h
  split at h
  · rename_i e
    subst ok
    cases h
    obtain ⟨eq,rfl,c⟩ := check_ok hc
    exact ⟨eq,c⟩
  · contradiction

def buildCodeLengths (freqs : LinU32Buf) (n maxBits : UInt64) (strict : Bool) :
    Option (LinU32Buf × LinU16Buf) :=
  if n > 286 then freqs.freeThen none else
  match LinU32Buf.alloc 1446 with
  | none => freqs.freeThen none
  | some tree =>
    match LinU16Buf.alloc (if n = 0 then 1 else n) with
    | none => freqs.freeThen (tree.freeThen none)
    | some lens =>
      match buildCodeLengthsInto freqs tree lens n maxBits strict with
      | none => none
      | some (f,t,l) => t.freeThen (some (f,l))

theorem buildCodeLengths_sound {f n m strict g a}
    (h : buildCodeLengths f n m strict = some (g,a)) :
    g = f ∧ Coverage f a n m := by
  unfold buildCodeLengths at h
  repeat' first | contradiction | split at h
  rename_i he
  simp only [LinU32Buf.freeThen_eq] at h
  cases h
  exact buildCodeLengthsInto_sound he

/-! ## Dynamic header (RFC 1951 §3.2.7)

Runs may cross the literal/distance boundary. -/
namespace HuffEnc

@[inline] def lenAt (a b : LinU16Buf) (split i : UInt64) : UInt64 :=
  if i < split then (a.get i).toUInt64 else (b.get (i-split)).toUInt64

def runSize (a b : LinU16Buf) (split i n x fuel acc : UInt64) :
    LinU16Buf × LinU16Buf × UInt64 :=
  if fuel = 0 then (a,b,acc) else
  if n = 0 then (a,b,acc) else
  if lenAt a b split i = x then runSize a b split (i+1) (n-1) x (fuel-1) (acc+1)
  else (a,b,acc)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

structure Token where
  sym : UInt64
  extra : UInt64
  width : UInt64
  count : UInt64

def chooseRun (x count : UInt64) : Token :=
  if count < 3 then ⟨x,0,0,1⟩
  else if x = 0 then
    if count < 11 then ⟨17,count-3,3,count⟩ else ⟨18,count-11,7,count⟩
  else ⟨16,count-3,2,count⟩

def runLimit (x prev : UInt64) : UInt64 :=
  if x = 0 then 138 else if x = prev then 6 else 0

theorem run_same {a b s i n x f k a' b' c}
    (h : runSize a b s i n x f k = (a',b',c)) : a' = a ∧ b' = b := by
  rw [runSize] at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  split at h
  · exact run_same h
  · cases h; exact ⟨rfl,rfl⟩
termination_by f.toNat
decreasing_by exact pred64_lt (by assumption)

def Slice (a b : LinU16Buf) (s i : UInt64) (xs : List Nat) : Prop :=
  ∀ j, j < xs.length → (lenAt a b s (i + UInt64.ofNat j)).toNat = xs.getD j 0

theorem slice_start (a b : LinU16Buf) (s d : UInt64) (small : s.toNat+d.toNat ≤ 316) : Slice a b s 0 (toNatList a s ++ toNatList b d) := by
  intro j hj
  rw [List.length_append,view_length,view_length] at hj
  have ej : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by change j < 2^64; omega)
  by_cases h : j < s.toNat
  · rw [UInt64.zero_add,lenAt,ite_eq_left (show UInt64.ofNat j < s by
        change (UInt64.ofNat j).toNat < s.toNat; rw [ej]; exact h),
        UInt16.toNat_toUInt64,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using h)]
    simpa only [Nat.zero_add,List.getD_eq_getElem?_getD] using (view a s).2 j (by simpa using h)
  · rw [UInt64.zero_add,lenAt,ite_eq_right (by
        intro lt
        have le : (UInt64.ofNat j).toNat < s.toNat := lt
        rw [ej] at le; contradiction)]
    rw [UInt16.toNat_toUInt64,List.getD_eq_getElem?_getD,List.getElem?_append_right
      (by rw [view_length]; omega),view_length]
    have eq : UInt64.ofNat j - s = UInt64.ofNat (j-s.toNat) := by
      rw [UInt64.ofNat_sub (by omega), UInt64.ofNat_toNat]
    rw [eq]
    simpa only [Nat.zero_add,List.getD_eq_getElem?_getD] using
      (view b d).2 (j-s.toNat) (by rw [view_length]; omega)

theorem slice_tail {a b s i xs ys} {c : UInt64} (h : Slice a b s i (xs++ys))
    (l : c.toNat = xs.length) : Slice a b s (i+c) ys := by
  intro j hj
  have e := h (xs.length+j) (by rw [List.length_append]; omega)
  rw [UInt64.ofNat_add,← l,UInt64.ofNat_toNat,← UInt64.add_assoc] at e
  rw [e,l,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left]
  rfl

theorem run_ok {a b s i n x f k c xs}
    (h : runSize a b s i n x f k = (a,b,c)) (sl : Slice a b s i xs)
    (len : n.toNat = xs.length) (small : k.toNat + f.toNat ≤ 138) :
    k.toNat ≤ c.toNat ∧ c.toNat ≤ k.toNat + f.toNat ∧
    ∃ ys, xs = List.replicate (c.toNat-k.toNat) x.toNat ++ ys := by
  rw [runSize] at h
  split at h
  · cases h; exact ⟨Nat.le_refl _,Nat.le_add_right ..,xs,by simp⟩
  rename_i nz
  split at h
  · cases h; exact ⟨Nat.le_refl _,Nat.le_add_right ..,xs,by simp⟩
  rename_i nn
  split at h
  · rename_i eq
    have nf := pred64_nat nz
    have ne := pred64_nat nn
    have nk : (k+1).toNat = k.toNat+1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    cases xs with
    | nil => exact False.elim (nn (UInt64.toNat_inj.mp len))
    | cons hd tl =>
      rw [List.length_cons] at len
      have e := sl 0 (Nat.succ_pos _)
      change (lenAt a b s (i+0)).toNat = hd at e
      rw [UInt64.add_zero,eq] at e
      have tail : Slice a b s (i+1) tl := slice_tail (xs := [hd]) sl rfl
      obtain ⟨lo,up,ys,rfl⟩ := run_ok h tail (by omega) (by omega)
      refine ⟨by omega,by omega,ys,?_⟩
      rw [show c.toNat-k.toNat = c.toNat-(k+1).toNat+1 by omega,List.replicate_succ,e]
      rfl
  · cases h; exact ⟨Nat.le_refl _,Nat.le_add_right ..,xs,by simp⟩
termination_by f.toNat
decreasing_by exact pred64_lt (by assumption)

theorem read_field {v base width : Nat} (lt : v < 2^width) (rest : List Bool) :
    readExtra base width (natToBits width v ++ rest) = some (base+v,rest) := by
  simp only [readExtra,takeBits_append_natToBits rest lt,Option.bind_eq_bind,Option.bind,pure]

def Represents (t : Token) (prev : Option Nat) (x : Nat) (xs : List Nat) : Prop :=
  t.sym.toNat < 19 ∧ t.width.toNat ≤ 7 ∧ 0 < t.count.toNat ∧
  (∃ ys, xs = List.replicate t.count.toNat x ++ ys) ∧
  ∀ rest, readRun t.sym.toNat prev (natToBits t.width.toNat t.extra.toNat ++ rest) =
    some (x,t.count.toNat,rest)

theorem readRun_16 (v : Nat) (bs : List Bool) :
    readRun 16 (some v) bs = (readExtra 3 2 bs).bind fun (k, rest) => some (v, k, rest) := rfl
theorem readRun_17 (prev : Option Nat) (bs : List Bool) :
    readRun 17 prev bs = (readExtra 3 3 bs).bind fun (k, rest) => some (0, k, rest) := rfl
theorem readRun_18 (prev : Option Nat) (bs : List Bool) :
    readRun 18 prev bs = (readExtra 11 7 bs).bind fun (k, rest) => some (0, k, rest) := rfl

theorem represents {x c p : UInt64} {prev : Option Nat} {xs : List Nat}
    (first : ∃ ys, xs = x.toNat :: ys) (small : x.toNat ≤ 15) (hp : prev.getD 16 = p.toNat)
    (hc : c.toNat ≤ (runLimit x p).toNat)
    (hs : ∃ ys, xs = List.replicate c.toNat x.toNat ++ ys) :
    Represents (chooseRun x c) prev x.toNat xs := by
  unfold chooseRun
  split
  · obtain ⟨ys,e⟩ := first
    refine ⟨Nat.lt_of_le_of_lt small (by decide),show (0 : UInt64).toNat ≤ 7 by decide,
      show 0 < (1 : UInt64).toNat by decide,⟨ys,e⟩,fun rest => ?_⟩
    dsimp only
    rw [show natToBits (0 : UInt64).toNat (0 : UInt64).toNat = [] from rfl, List.nil_append,
      readRun, ite_eq_left small]
    · rfl
    all_goals omega
  rename_i ge
  have lo : 3 ≤ c.toNat := UInt64.not_lt.mp ge
  have sub : (c-3).toNat = c.toNat-3 := UInt64.toNat_sub_of_le _ _ lo
  split
  · rename_i zero
    subst x
    have bound : c.toNat ≤ 138 := hc
    split
    · rename_i h
      have hi : c.toNat < 11 := h
      refine ⟨show (17 : UInt64).toNat < 19 by decide,show (3 : UInt64).toNat ≤ 7 by decide,
        show 0 < c.toNat by omega,hs,fun rest => ?_⟩
      dsimp only
      rw [show (17 : UInt64).toNat = 17 from rfl, show (3 : UInt64).toNat = 3 from rfl,
        show (0 : UInt64).toNat = 0 from rfl, readRun_17, read_field (by omega)]
      simp only [Option.bind,sub,Nat.add_sub_of_le lo]
    · rename_i h
      have hi : 11 ≤ c.toNat := UInt64.not_lt.mp h
      have sub' : (c-11).toNat = c.toNat-11 := UInt64.toNat_sub_of_le _ _ hi
      refine ⟨show (18 : UInt64).toNat < 19 by decide,show (7 : UInt64).toNat ≤ 7 by decide,
        show 0 < c.toNat by omega,hs,fun rest => ?_⟩
      dsimp only
      rw [show (18 : UInt64).toNat = 18 from rfl, show (7 : UInt64).toNat = 7 from rfl,
        show (0 : UInt64).toNat = 0 from rfl, readRun_18, read_field (by omega)]
      simp only [Option.bind,sub',Nat.add_sub_of_le hi]
  · rename_i nz
    rw [runLimit,ite_eq_right nz] at hc
    split at hc
    · rename_i same
      subst p
      have hi : c.toNat ≤ 6 := hc
      have ep : prev = some x.toNat := by
        cases prev with
        | none => change 16 = _ at hp; omega
        | some y => exact congrArg some hp
      subst prev
      refine ⟨show (16 : UInt64).toNat < 19 by decide,show (2 : UInt64).toNat ≤ 7 by decide,
        show 0 < c.toNat by omega,hs,fun rest => ?_⟩
      dsimp only
      rw [show (16 : UInt64).toNat = 16 from rfl, show (2 : UInt64).toNat = 2 from rfl,
        readRun_16, read_field (by omega)]
      simp only [Option.bind,sub,Nat.add_sub_of_le lo]
    · exact False.elim (Nat.not_lt_of_ge (show c.toNat ≤ 0 from hc) (by omega))

/- Store tokens from the high end of the buffer downwards. The next free
   index is also the fuel. Each word holds a symbol, a width and extra bits. -/
@[inline] def packToken (t : Token) : UInt32 :=
  t.sym.toUInt32 + 32 * (t.width.toUInt32 + 8 * t.extra.toUInt32)

@[inline] def tokenSym (v : UInt32) := (v % 32).toUInt64
@[inline] def tokenWidth (v : UInt32) := (v / 32 % 8).toUInt64
@[inline] def tokenExtra (v : UInt32) := (v / 256).toUInt64

theorem unpack_token {t : Token} {prev x xs} (r : Represents t prev x xs)
    (e : t.extra.toNat ≤ 138) :
    tokenSym (packToken t) = t.sym ∧ tokenWidth (packToken t) = t.width ∧
    tokenExtra (packToken t) = t.extra := by
  have hs := r.1
  have hw := r.2.1
  have eq : (packToken t).toNat = t.sym.toNat + 32 * (t.width.toNat + 8 * t.extra.toNat) := by
    simp only [packToken,UInt32.toNat_add,UInt32.toNat_mul,UInt64.toNat_toUInt32,
      UInt32.reduceToNat]
    omega
  simp only [tokenSym,tokenWidth,tokenExtra,← UInt64.toNat_inj,UInt32.toNat_toUInt64,
    UInt32.toNat_mod,UInt32.toNat_div,UInt32.reduceToNat,eq]
  exact ⟨by omega,by omega,by omega⟩

structure Runs where
  lit : LinU16Buf
  dist : LinU16Buf
  freqs : LinU32Buf
  words : LinU32Buf
  stop : UInt64

def tokenize (a b : LinU16Buf) (f buf : LinU32Buf) (s i n p fuel : UInt64) : Runs :=
  if n = 0 then ⟨a,b,f,buf,fuel⟩ else
  if fuel = 0 then ⟨a,b,f,buf,0⟩ else
  let x := lenAt a b s i
  let (a,b,c) := runSize a b s i n x (runLimit x p) 0
  let t := chooseRun x c
  let k := f.get t.sym
  tokenize a b (f.set t.sym (k+1)) (buf.set (fuel-1) (packToken t))
    s (i+t.count) (n-t.count) x (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

inductive Stream (buf : LinU32Buf) (stop : UInt64) :
    UInt64 → Option Nat → List Nat → Prop where
  | done {prev} : Stream buf stop stop prev []
  | step {j prev x xs ys t} (nz : j ≠ 0) (ne : j ≠ stop) (word : buf.get (j-1) = packToken t)
      (extra : t.extra.toNat ≤ 138) (rep : Represents t prev x xs)
      (seq : xs = List.replicate t.count.toNat x ++ ys)
      (tail : Stream buf stop (j-1) (some x) ys) : Stream buf stop j prev xs

theorem choose_extra {x c : UInt64} (h : c.toNat ≤ 138) :
    (chooseRun x c).extra.toNat ≤ 138 := by
  unfold chooseRun
  split
  · exact Nat.zero_le _
  rename_i lo
  have le := UInt64.not_lt.mp lo
  split
  · split
    · exact Nat.le_trans (Nat.le_of_eq (UInt64.toNat_sub_of_le c 3 le)) (Nat.le_trans (Nat.sub_le ..) h)
    · rename_i hi
      exact Nat.le_trans (Nat.le_of_eq (UInt64.toNat_sub_of_le c 11 (UInt64.not_lt.mp hi))) (Nat.le_trans (Nat.sub_le ..) h)
  · exact Nat.le_trans (Nat.le_of_eq (UInt64.toNat_sub_of_le c 3 le)) (Nat.le_trans (Nat.sub_le ..) h)

theorem next_run {a b s i n p c prev xs}
    (h : runSize a b s i n (lenAt a b s i) (runLimit (lenAt a b s i) p) 0 = (a,b,c))
    (sl : Slice a b s i xs) (len : n.toNat = xs.length) (nz : n ≠ 0)
    (small : ∀ x ∈ xs, x ≤ 15) (hp : prev.getD 16 = p.toNat) :
    let x := lenAt a b s i
    let t := chooseRun x c
    t.extra.toNat ≤ 138 ∧ Represents t prev x.toNat xs := by
  let x := lenAt a b s i
  have lim : (runLimit x p).toNat ≤ 138 := by unfold runLimit; split <;> first | decide | split <;> decide
  obtain ⟨_,le,ys,e⟩ := run_ok h sl len (by simpa using lim)
  rw [UInt64.toNat_zero,Nat.zero_add] at le
  rw [UInt64.toNat_zero,Nat.sub_zero] at e
  cases xs with
  | nil => exact False.elim (nz (UInt64.toNat_inj.mp len))
  | cons y zs =>
    have hd := sl 0 (Nat.succ_pos _)
    rw [show UInt64.ofNat 0 = 0 from rfl,UInt64.add_zero] at hd
    have eq : x.toNat = y := hd
    subst y
    exact ⟨choose_extra (Nat.le_trans le lim),represents ⟨zs,rfl⟩ (small _ (.head _)) hp le ⟨ys,e⟩⟩

theorem tokenize_ok {a b f buf s i n p fuel r xs} {prev : Option Nat}
    (h : tokenize a b f buf s i n p fuel = r)
    (sl : Slice a b s i xs) (len : n.toNat = xs.length)
    (small : ∀ x ∈ xs, x ≤ 15) (hp : prev.getD 16 = p.toNat)
    (enough : n.toNat ≤ fuel.toNat) (space : fuel.toNat ≤ buf.data.size) :
    r.lit = a ∧ r.dist = b ∧ r.stop.toNat ≤ fuel.toNat ∧
    (∀ j : UInt64, fuel ≤ j → r.words.get j = buf.get j) ∧
    Stream r.words r.stop fuel prev xs := by
  rw [tokenize] at h
  split at h
  · rename_i hz
    subst r n
    have e : xs = [] := List.length_eq_zero_iff.mp len.symm
    subst xs
    exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ => rfl,.done⟩
  rename_i nz
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun e => nz (UInt64.toNat_inj.mp e)
  have nf : fuel ≠ 0 := by intro e; subst fuel; exact Nat.not_lt_of_ge enough pos
  rw [ite_eq_right nf] at h
  let x := lenAt a b s i
  dsimp only at h
  generalize he : runSize a b s i n x (runLimit x p) 0 = q at h
  obtain ⟨u,v,c⟩ := q
  obtain ⟨rfl,rfl⟩ := run_same he
  let t := chooseRun x c
  obtain ⟨ex,rep⟩ := next_run he sl len nz small hp
  obtain ⟨ys,seq⟩ : ∃ ys, xs = List.replicate t.count.toNat x.toNat ++ ys := rep.2.2.2.1
  have lt : 0 < t.count.toNat := rep.2.2.1
  have eq : n.toNat = t.count.toNat + ys.length := by
    rw [len,seq,List.length_append,List.length_replicate]
  have dec : (n-t.count).toNat = ys.length := by
    rw [UInt64.toNat_sub_of_le _ _ (by exact (show t.count.toNat ≤ n.toNat by omega))]
    omega
  have rem : Slice u v s (i+t.count) ys :=
    slice_tail (seq ▸ sl) List.length_replicate.symm
  have sm : ∀ y ∈ ys, y ≤ 15 := fun y hy => small y (by rw [seq]; exact List.mem_append_right _ hy)
  have pred := pred64_nat nf
  obtain ⟨ha,hb,le,keep,tail⟩ := tokenize_ok (n := n-t.count) (prev := some x.toNat) h rem dec sm rfl
    (by omega) (by simp only [LinU32Buf.set,Array.size_setIfInBounds]; omega)
  refine ⟨ha,hb,by omega,?_,.step (t := t) nf (by intro e; rw [← e] at le; omega) ?_ ex rep seq tail⟩
  · intro j hj
    have hj' : fuel.toNat ≤ j.toNat := hj
    rw [keep j (by exact (show (fuel-1).toNat ≤ j.toNat by omega)),
      LinU32Buf.get_set_ne _ _ _ _ (by intro e; rw [e] at pred; omega)]
  · rw [keep _ (UInt64.le_refl _),LinU32Buf.get_set_same _ _ _ (by omega)]
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def writeExtra (w : BitWriter) (v width : UInt64) : Option BitWriter :=
  if width = 0 then some w else w.writeBits v width

theorem extra_ok {w w' : BitWriter} {v width : UInt64} (hw : w.Wf)
    (le : width.toNat ≤ 7) (h : writeExtra w v width = some w') :
    w'.Wf ∧ w'.bits = w.bits ++ natToBits width.toNat v.toNat := by
  unfold writeExtra at h
  split at h
  · rename_i e
    subst width
    cases h
    exact ⟨hw,(List.append_nil _).symm⟩
  · exact ⟨BitWriter.writeBits_wf hw (by omega) h,BitWriter.writeBits_bits hw (by omega) h⟩

abbrev RunOut := Option (BitWriter × LinU32Buf × Book)

def writeRuns (w : BitWriter) (buf tbl : LinU32Buf) (cl : LinU16Buf)
    (j stop : UInt64) : RunOut :=
  if j = stop then some (w,buf,⟨cl,tbl⟩) else
  if j = 0 then w.freeThen (buf.freeThen (tbl.freeThen (cl.freeThen none))) else
  let word := buf.get (j-1)
  let sym := tokenSym word
  if cl.get sym = 0 then
    w.freeThen (buf.freeThen (tbl.freeThen (cl.freeThen none)))
  else
    match writeSym w tbl sym with
    | none => buf.freeThen (tbl.freeThen (cl.freeThen none))
    | some w =>
      match writeExtra w (tokenExtra word) (tokenWidth word) with
      | none => buf.freeThen (tbl.freeThen (cl.freeThen none))
      | some w => writeRuns w buf tbl cl (j-1) stop
termination_by j.toNat
decreasing_by exact pred64_lt (by assumption)

theorem expand_step {ct total k rev bits mid rest sym x n}
    (lt : rev.length < total) (le : rev.length+n ≤ total)
    (hs : readSymbol ct bits = some (sym,mid))
    (hr : readRun sym rev.head? mid = some (x,n,rest)) :
    expandLengths ct total (k+1) rev bits =
      expandLengths ct total k (List.replicate n x ++ rev) rest := by
  simp only [expandLengths,ite_eq_right (Nat.ne_of_lt lt),hs,hr,Option.bind_eq_bind,
    Option.bind,guard,ite_eq_left le,pure]

theorem stream_ok {w w' : BitWriter} {buf tbl cl j stop xs prev} {rev : List Nat} {total k : Nat}
    (cert : Certified cl 19 tbl true) (hw : w.Wf)
    (st : Stream buf stop j prev xs) (hp : rev.head? = prev)
    (len : rev.length + xs.length = total) (fuel : xs.length < k)
    {r b} (h : writeRuns w buf tbl cl j stop = some (w',r,b)) :
    w'.Wf ∧ ∃ bits, w'.bits = w.bits ++ bits ∧ ∀ rest,
      expandLengths (canonical (toNatList cl 19)) total k rev (bits ++ rest) =
        some (rev.reverse ++ xs,rest) := by
  induction st generalizing w rev k with
  | done =>
    rw [writeRuns,ite_eq_left rfl] at h
    cases h
    cases k with
    | zero => contradiction
    | succ k =>
      rw [List.length_nil,Nat.add_zero] at len
      exact ⟨hw,[],(List.append_nil _).symm,fun rest => by
        rw [expandLengths,ite_eq_left len,List.append_nil]; rfl⟩
  | @step j prev x xs ys t nz ne word ex rep seq tail ih =>
    obtain ⟨es,ew,ee⟩ := unpack_token rep ex
    rw [writeRuns,ite_eq_right ne,ite_eq_right nz] at h
    simp only [word,es,ew,ee] at h
    split at h <;> try contradiction
    rename_i active
    have pos : (cl.get t.sym).toNat ≠ 0 := fun e => active (UInt16.toNat_inj.mp e)
    obtain ⟨v,lt,mem,entry⟩ := cert.lookup t.sym rep.1 pos
    have check := List.all_eq_true.mp (built_prefixFree cert.table) _ mem
    have bound := (of_decide_eq_true (Bool.and_eq_true_iff.mp check).1).2.1
    split at h <;> try contradiction
    rename_i w₁ hs
    obtain ⟨hw₁,hb₁⟩ := entry_ok hw entry lt bound hs
    split at h <;> try contradiction
    rename_i w₂ he
    obtain ⟨hw₂,hb₂⟩ := extra_ok hw₁ rep.2.1 he
    let l := (cl.get t.sym).toNat
    have sym := hit (a := ⟨t.sym.toNat,l,v⟩) (built_prefixFree cert.table) mem lt
    have run := rep.2.2.2.2
    rw [← hp] at run
    have cnt := rep.2.2.1
    rw [seq,List.length_append,List.length_replicate] at len fuel
    cases k with
    | zero => contradiction
    | succ k =>
      let rev' := List.replicate t.count.toNat x ++ rev
      have head : rev'.head? = some x := by
        unfold rev'
        rw [← Nat.succ_pred_eq_of_pos cnt,List.replicate_succ]; rfl
      obtain ⟨wf,bs,wb,rd⟩ := ih hw₂ head
        (by unfold rev'; rw [List.length_append,List.length_replicate]; omega) (k := k) (by omega) h
      refine ⟨wf,natToBits l v ++ natToBits t.width.toNat t.extra.toNat ++ bs,?_,fun rest => ?_⟩
      · rw [wb,hb₂,hb₁,List.append_assoc,List.append_assoc,List.append_assoc]
      · rw [List.append_assoc,List.append_assoc,
          expand_step (total := total) (rev := rev) (by omega) (by omega)
            (sym (natToBits t.width.toNat t.extra.toNat ++ (bs ++ rest))) (run (bs ++ rest)),rd]
        simp only [rev',List.reverse_append,List.reverse_replicate,List.append_assoc,seq]

def orderBytes : ByteArray := ByteArray.mk #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

@[inline] def orderAt (i : UInt64) : UInt64 :=
  ((RoBytes.ofByteArray orderBytes).getByte i).toUInt64

theorem order_ok {i : UInt64} (h : i.toNat < 19) :
    codeLenOrder[i.toNat]? = some (orderAt i).toNat := by
  have check : ∀ j : Fin 19, codeLenOrder[j.val]? =
      some (orderAt (UInt64.ofNat j.val)).toNat := by decide +kernel
  simpa only [UInt64.ofNat_toNat] using check ⟨i.toNat,h⟩

def trim (cl : LinU16Buf) (n : UInt64) : LinU16Buf × UInt64 :=
  if n ≤ 4 then (cl,n) else
  if cl.get (orderAt (n-1)) = 0 then trim cl (n-1) else (cl,n)
termination_by n.toNat
decreasing_by exact pred64_lt (by intro h; subst n; contradiction)

theorem trim_ok {cl cl' n m} (h : trim cl n = (cl',m))
    (lo : 4 ≤ n.toNat) (hi : n.toNat ≤ 19) :
    cl' = cl ∧ 4 ≤ m.toNat ∧ m.toNat ≤ 19 ∧
    ∀ j ∈ codeLenOrder.take n.toNat, j ∉ codeLenOrder.take m.toNat →
      cl.get (UInt64.ofNat j) = 0 := by
  rw [trim] at h
  split at h
  · cases h; exact ⟨rfl,lo,hi,fun _ hj hn => False.elim (hn hj)⟩
  rename_i gt
  have lt : 4 < n.toNat := UInt64.not_le.mp gt
  have nz : n ≠ 0 := by intro e; subst n; contradiction
  have dec := pred64_nat nz
  split at h
  · rename_i hz
    obtain ⟨rfl,l,u,ih⟩ := trim_ok h (by omega) (by omega)
    refine ⟨rfl,l,u,fun j hj hn => ?_⟩
    rw [← dec,List.take_add_one,order_ok (by omega),List.mem_append] at hj
    rcases hj with hj|hj
    · exact ih j hj hn
    · have eq : j = (orderAt (n-1)).toNat := List.mem_singleton.mp hj
      rw [eq,UInt64.ofNat_toNat]; exact hz
  · cases h; exact ⟨rfl,lo,hi,fun _ hj hn => False.elim (hn hj)⟩
termination_by n.toNat
decreasing_by exact pred64_lt nz

/-- Entries outside the remaining permutation already match the target. -/
def Filled (cl : LinU16Buf) (indices xs : List Nat) : Prop :=
  xs.length = 19 ∧ ∀ j, j < 19 → j ∉ indices →
    xs[j]? = some (cl.get (UInt64.ofNat j)).toNat

theorem trim_start {cl cl' m} (h : trim cl 19 = (cl',m)) :
    cl' = cl ∧ 4 ≤ m.toNat ∧ m.toNat ≤ 19 ∧
    Filled cl (codeLenOrder.take m.toNat) (List.replicate 19 0) := by
  obtain ⟨eq,lo,hi,z⟩ := trim_ok h (by decide) (by decide)
  have covers : ∀ i : Fin 19, i.val ∈ codeLenOrder.take (19 : UInt64).toNat := by decide +kernel
  refine ⟨eq,lo,hi,List.length_replicate,fun j hj hn => ?_⟩
  rw [z _ (covers ⟨j,hj⟩) hn,List.getElem?_replicate,ite_eq_left hj]; rfl

theorem fill_one {cl js xs} {j : UInt64} (f : Filled cl (j.toNat :: js) xs) :
    Filled cl js (xs.set j.toNat (cl.get j).toNat) := by
  refine ⟨by rw [List.length_set,f.1],fun i hi hn => ?_⟩
  rw [List.getElem?_set]
  by_cases e : j.toNat = i
  · subst i
    simp [UInt64.ofNat_toNat, f.1,hi]
  · simp [e,f.2 i hi (by simp [Ne.symm e,hn])]

theorem fill_end {cl xs} (h : Filled cl [] xs) : xs = toNatList cl 19 := by
  apply List.ext_getElem (by rw [h.1,view_length]; rfl)
  intro j hj hk
  have he := h.2 j (by rwa [h.1] at hj) (by simp)
  have hv := (view cl 19).2 j hk
  rw [Nat.zero_add,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk] at hv
  rw [List.getElem?_eq_getElem hj] at he
  exact (Option.some.inj he).trans hv

def writeWidths (w : BitWriter) (cl : LinU16Buf) (i n : UInt64) :
    Option (BitWriter × LinU16Buf) :=
  if n = 0 then some (w,cl) else
  let v := (cl.get (orderAt i)).toUInt64
  if 7 < v then w.freeThen (cl.freeThen none) else
  match w.writeBits v 3 with
  | none => cl.freeThen none
  | some w => writeWidths w cl (i+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

theorem read_width {v : Nat} {j : Nat} {js xs : List Nat} (lt : v < 8) (bs : List Bool) :
    readCodeLengths (j :: js) xs (natToBits 3 v ++ bs) =
    readCodeLengths js (xs.set j v) bs := by
  rw [readCodeLengths,takeBits_append_natToBits bs lt]; rfl

theorem widths_ok {w w' : BitWriter} {cl cl' i n xs}
    (hw : w.Wf) (h : writeWidths w cl i n = some (w',cl'))
    (hi : i.toNat+n.toNat ≤ 19)
    (f : Filled cl ((codeLenOrder.drop i.toNat).take n.toNat) xs) :
    cl' = cl ∧ w'.Wf ∧ ∃ bits, w'.bits = w.bits ++ bits ∧ ∀ rest,
      readCodeLengths ((codeLenOrder.drop i.toNat).take n.toNat) xs (bits ++ rest) =
        some (toNatList cl 19,rest) := by
  rw [writeWidths] at h
  split at h
  · rename_i e
    subst n
    cases h
    exact ⟨rfl,hw,[],(List.append_nil _).symm,fun rest => by rw [← fill_end f]; rfl⟩
  rename_i nz
  have dec := pred64_nat nz
  have inc : (i+1).toNat = i.toNat+1 := by
    rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (order_ok (i := i) (by omega))
  rw [List.drop_eq_getElem_cons lt,eq,← dec,List.take_succ_cons] at f ⊢
  dsimp only at h
  split at h <;> try contradiction
  rename_i le
  have bound : (cl.get (orderAt i)).toUInt64.toNat ≤ 7 := UInt64.not_lt.mp le
  split at h <;> try contradiction
  rename_i u hu
  have three : (3 : UInt64).toNat ≤ 32 := by decide
  obtain ⟨same,wf,bs,e,rd⟩ := widths_ok (BitWriter.writeBits_wf hw three hu) h
    (by omega) (xs := xs.set (orderAt i).toNat (cl.get (orderAt i)).toNat)
    (by rw [inc]; exact fill_one f)
  rw [inc] at rd
  rw [UInt16.toNat_toUInt64] at bound
  refine ⟨same,wf,natToBits 3 (cl.get (orderAt i)).toNat ++ bs,?_,fun rest => ?_⟩
  · rw [e,BitWriter.writeBits_bits hw three hu,UInt16.toNat_toUInt64,List.append_assoc]; rfl
  · rw [List.append_assoc,read_width (by omega),rd]
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Establish the writer invariant even for a caller supplying a raw record. -/
def prepare (w : BitWriter) : Option BitWriter :=
  match w with
  | ⟨out,buf,count⟩ =>
    if count < 32 && buf < (1 <<< count) then
      match out.reserve 4 with
      | none => none
      | some out => some ⟨out,buf,count⟩
    else out.freeThen none

theorem prepare_ok {w v : BitWriter} (h : prepare w = some v) : v.Wf ∧ v.bits = w.bits := by
  obtain ⟨out,buf,count⟩ := w
  simp only [prepare] at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have hc : count.toNat < 32 := ok.1
    have hb : buf.toNat < ((1 : UInt64) <<< count).toNat := ok.2
    have lt : count.toNat < 64 := by omega
    rw [UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt lt,Nat.shiftLeft_eq,UInt64.toNat_one,
      Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) lt)] at hb
    split at h <;> try contradiction
    rename_i dst hr
    cases h
    refine ⟨⟨LinBuf.reserve_wf hr,hc,hb⟩,?_⟩
    simp only [BitWriter.bits,LinBuf.reserve_toList hr]
  · contradiction

def writeCounts (w : BitWriter) (s d m : UInt64) : Option BitWriter :=
  match w.writeBits (s-257) 5 with
  | none => none
  | some w =>
    match w.writeBits (d-1) 5 with
    | none => none
    | some w => w.writeBits (m-4) 4

def countsBits (s d m : Nat) :=
  natToBits 5 (s-257) ++ (natToBits 5 (d-1) ++ natToBits 4 (m-4))

theorem counts_ok {w v : BitWriter} {s d m : UInt64}
    (hw : w.Wf) (hs : 257 ≤ s.toNat) (hd : 1 ≤ d.toNat) (hm : 4 ≤ m.toNat)
    (h : writeCounts w s d m = some v) :
    v.Wf ∧ v.bits = w.bits ++ countsBits s.toNat d.toNat m.toNat := by
  unfold writeCounts at h
  split at h <;> try contradiction
  rename_i u hu
  split at h <;> try contradiction
  rename_i z hz
  have five : (5 : UInt64).toNat ≤ 32 := by decide
  have four : (4 : UInt64).toNat ≤ 32 := by decide
  have wu := BitWriter.writeBits_wf hw five hu
  have wz := BitWriter.writeBits_wf wu five hz
  refine ⟨BitWriter.writeBits_wf wz four h,?_⟩
  rw [BitWriter.writeBits_bits wz four h,BitWriter.writeBits_bits wu five hz,
    BitWriter.writeBits_bits hw five hu,UInt64.toNat_sub_of_le s 257 hs,
    UInt64.toNat_sub_of_le d 1 hd,UInt64.toNat_sub_of_le m 4 hm,
    List.append_assoc,List.append_assoc]
  rfl

theorem read_count {n base width : Nat} (lo : base ≤ n) (hi : n-base < 2^width)
    (rest : List Bool) :
    readExtra base width (natToBits width (n-base) ++ rest) = some (n,rest) := by
  rw [read_field hi,Nat.add_sub_of_le lo]

structure Alphabets (a b : LinU16Buf) (s d : UInt64) : Prop where
  sLo : 257 ≤ s.toNat
  sHi : s.toNat ≤ 286
  dLo : 1 ≤ d.toNat
  dHi : d.toNat ≤ 30
  eob : (toNatList a s).getD 256 0 ≠ 0
  lit : buildCanonicalTable (toNatList a s) = some (canonical (toNatList a s))
  dist : buildCanonicalTable (toNatList b d) = some (canonical (toNatList b d))
  bound : ∀ x ∈ toNatList a s ++ toNatList b d, x ≤ 15

theorem dynamic_ok {s d m : Nat} {xs ys cl : List Nat} {ct lit dist : CanonicalTable}
    {bs cs ds es fs rest : List Bool}
    (hs : readExtra 257 5 bs = some (s,cs)) (hi : s ≤ 286)
    (hd : readExtra 1 5 cs = some (d,ds)) (hm : readExtra 4 4 ds = some (m,es))
    (hw : readCodeLengths (codeLenOrder.take m) (List.replicate 19 0) es = some (cl,fs))
    (full : kraftSum cl = 2^maxCodeBits) (hc : buildCanonicalTable cl = some ct)
    (hr : expandLengths ct (s+d) (s+d+1) [] fs = some (xs++ys,rest))
    (len : xs.length = s) (eob : xs.getD 256 0 ≠ 0)
    (hl : buildCanonicalTable xs = some lit) (hb : buildCanonicalTable ys = some dist) :
    dynamicTables bs = some (lit,dist,rest) := by
  have split : (xs++ys).splitAt s = (xs,ys) := by
    rw [List.splitAt_eq,← len,List.take_left,List.drop_left]
  simp only [dynamicTables,hs,hd,hm,hw,hc,hr,split,hl,hb,Option.bind_eq_bind,Option.bind,
    guard,ite_eq_left hi,ite_eq_left full,ite_eq_left eob,pure]

-- Price the dynamic block before committing any bits. Retain its three
-- width arrays for emission if the block planner selects this mode.
def weighted (f : LinU32Buf) (l : LinU16Buf) (n acc : UInt64) :
    LinU32Buf × LinU16Buf × UInt64 :=
  if n = 0 then (f,l,acc) else
  let j := n-1
  weighted f l j (acc + (f.get j).toUInt64 * (l.get j).toUInt64)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def priceDynamic (wk : Work) (lf df : LinU32Buf) (extra : UInt64) :
    Work × LinU32Buf × LinU32Buf × UInt64 :=
  let ⟨a,k,r,f,⟨cl,ct⟩,⟨l,lt⟩,⟨d,dt⟩⟩ := wk
  let (lf,a,l) := lengths lf a l 286 15 false
  let (df,a,d) := lengths df a d 30 15 false
  let ⟨l,d,f,r,_⟩ := tokenize l d (f.fill 0) r 286 0 316 16 316
  let (f,a,cl) := lengths f a cl 19 7 true
  let (cl,m) := trim cl 19
  let bits := 3+14+m*3+extra+(f.get 16).toUInt64*2+(f.get 17).toUInt64*3+(f.get 18).toUInt64*7
  let (f,cl,bits) := weighted f cl 19 bits
  let (lf,l,bits) := weighted lf l 286 bits
  let (df,d,bits) := weighted df d 30 bits
  (⟨a,k,r,f,⟨cl,ct⟩,⟨l,lt⟩,⟨d,dt⟩⟩,lf,df,bits)

def Written (w v : BitWriter) (a b : LinU16Buf) (s d : UInt64) : Prop :=
  ∃ bits, v.bits = w.bits ++ bits ∧ ∀ rest, dynamicTables (bits ++ rest) =
    some (canonical (toNatList a s),canonical (toNatList b d),rest)

def headerBody (w : BitWriter) (buf : LinU32Buf) (b : Book) (s d stop : UInt64) : RunOut :=
  let ⟨cl,tbl⟩ := b
  let (cl,m) := trim cl 19
  match writeCounts w s d m with
  | none => cl.freeThen (tbl.freeThen (buf.freeThen none))
  | some w =>
    match writeWidths w cl 0 m with
    | none => tbl.freeThen (buf.freeThen none)
    | some (w,cl) => writeRuns w buf tbl cl (s+d) stop

theorem headerBody_ok {w v : BitWriter} {a b s d buf stop book r q'}
    (hw : w.Wf) (ok : Alphabets a b s d) (good : Good book 19 true)
    (st : Stream buf stop (s+d) none (toNatList a s ++ toNatList b d))
    (h : headerBody w buf book s d stop = some (v,r,q')) : v.Wf ∧ Written w v a b s d := by
  obtain ⟨lens,tbl⟩ := book
  have cert : Certified lens 19 tbl true := good.1
  unfold headerBody at h
  dsimp only at h
  generalize he : trim lens 19 = q at h
  obtain ⟨c,m⟩ := q
  obtain ⟨eq,lo,hi,fill⟩ := trim_start he
  subst c
  dsimp only at h
  split at h <;> try contradiction
  rename_i u hu
  obtain ⟨wu,bu⟩ := counts_ok hw ok.sLo ok.dLo lo hu
  split at h <;> try contradiction
  rename_i z c hz
  obtain ⟨eq,wz,ws,bz,rd⟩ := widths_ok wu hz (by simpa using hi) fill
  subst c
  obtain ⟨wf,ts,bv,rt⟩ := stream_ok (rev := []) (total := s.toNat+d.toNat)
    (k := s.toNat+d.toNat+1) cert wz st rfl (by simp) (by simp) h
  refine ⟨wf,countsBits s.toNat d.toNat m.toNat ++ ws ++ ts,?_,fun rest => ?_⟩
  · simp only [bv,bz,bu,List.append_assoc]
  · simp only [countsBits,List.append_assoc]
    have sl := ok.sHi
    have dl := ok.dHi
    exact dynamic_ok (xs := toNatList a s) (ys := toNatList b d)
      (read_count ok.sLo (by omega) _) sl (read_count ok.dLo (by omega) _)
      (read_count lo (by omega) _) (rd (ts ++ rest)) (cert.full rfl) cert.table (rt rest)
      (view_length a s) ok.eob ok.lit ok.dist

/-- Emit a dynamic header with caller-owned scratch. A priced block already
has code-length widths. All three alphabets are checked before emission. -/
def writeDynamicHeaderInto (w : BitWriter) (wk : Work) (s d : UInt64) (priced : Bool) :
    Option (BitWriter × Work) :=
  if s < 257 || 286 < s || d < 1 || 30 < d then w.freeThen (wk.freeThen none) else
  let ⟨a,k,r,f,c,l,dist⟩ := wk
  if r.len < s+d then
    w.freeThen (a.freeThen (k.buf.freeThen (r.freeThen (f.freeThen
      (c.freeThen (l.freeThen (dist.freeThen none)))))))
  else match certify l k s false with
  | none => w.freeThen (a.freeThen (r.freeThen (f.freeThen (c.freeThen (dist.freeThen none)))))
  | some (l,k) =>
    match certify dist k d false with
    | none => w.freeThen (a.freeThen (r.freeThen (f.freeThen (c.freeThen (l.freeThen none)))))
    | some (dist,k) =>
      let ⟨ll,lt⟩ := l
      let ⟨dl,dt⟩ := dist
      if ll.get 256 = 0 then
        w.freeThen (a.freeThen (k.buf.freeThen (r.freeThen (f.freeThen (c.freeThen
          (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none)))))))))
      else
        let ⟨ll,dl,f,r,stop⟩ := tokenize ll dl (f.fill 0) r s 0 (s+d) 16 (s+d)
        let ⟨cl,ct⟩ := c
        let (f,a,cl) := if priced then (f,a,cl) else lengths f a cl 19 7 true
        match certify ⟨cl,ct⟩ k 19 true with
        | none => w.freeThen (a.freeThen (r.freeThen (f.freeThen
            (ll.freeThen (lt.freeThen (dl.freeThen (dt.freeThen none)))))))
        | some (c,k) =>
          match headerBody w r c s d stop with
          | none => a.freeThen (k.buf.freeThen (f.freeThen (ll.freeThen (lt.freeThen
              (dl.freeThen (dt.freeThen none))))))
          | some (w,r,c) => some (w,⟨a,k,r,f,c,⟨ll,lt⟩,⟨dl,dt⟩⟩)

theorem writeDynamicHeaderInto_sound {w v : BitWriter} {wk q s d priced} (hw : w.Wf)
    (h : writeDynamicHeaderInto w wk s d priced = some (v,q)) :
    v.Wf ∧ q.lit.lens = wk.lit.lens ∧ q.dist.lens = wk.dist.lens ∧
    Good q.lit s false ∧ Good q.dist d false ∧ Written w v q.lit.lens q.dist.lens s d := by
  obtain ⟨a,k,r,f,⟨cl,ct⟩,l,dist⟩ := wk
  unfold writeDynamicHeaderInto at h
  split at h <;> try contradiction
  rename_i limits
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at limits
  obtain ⟨⟨⟨sl,su⟩,dl⟩,du⟩ := limits
  have lo : 257 ≤ s.toNat := UInt64.not_lt.mp sl
  have hi : s.toNat ≤ 286 := UInt64.not_lt.mp su
  have dh : d.toNat ≤ 30 := UInt64.not_lt.mp du
  have sum : (s+d).toNat = s.toNat + d.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  dsimp only at h
  split at h <;> try contradiction
  rename_i space
  split at h <;> try contradiction
  rename_i lit k₁ hl
  obtain ⟨el,gl⟩ := certify_ok hl
  split at h <;> try contradiction
  rename_i dst k₂ hd
  obtain ⟨ed,gd⟩ := certify_ok hd
  obtain ⟨ll,lt⟩ := lit
  obtain ⟨dd,dt⟩ := dst
  dsimp only at h
  split at h <;> try contradiction
  rename_i ok
  have room : (s+d).toNat ≤ r.data.size :=
    Nat.le_trans (show (s+d).toNat ≤ r.len.toNat from UInt64.not_lt.mp space) (Nat.mod_le _ _)
  have alph : Alphabets ll dd s d := by
    refine ⟨lo,hi,UInt64.not_lt.mp dl,dh,?_,gl.1.table,gd.1.table,
      fun x hx => (List.mem_append.mp hx).elim (gl.2 x) (gd.2 x)⟩
    have e := (view ll s).2 256 (by rw [view_length]; omega)
    rw [← e]
    exact fun z => ok (UInt16.toNat_inj.mp z)
  generalize he : tokenize ll dd (f.fill 0) r s 0 (s+d) 16 (s+d) = runs at h
  obtain ⟨ea,eb,_,_,st⟩ := tokenize_ok (prev := none) he (slice_start ll dd s d (by omega))
    (by rw [List.length_append,view_length,view_length,sum]) alph.bound rfl (Nat.le_refl _) room
  obtain ⟨ll',dd',freq,buf,stop⟩ := runs
  dsimp only at h ea eb st
  subst ll' dd'
  generalize (if priced then (freq,a,cl) else lengths freq a cl 19 7 true) = p at h
  obtain ⟨f',tree,lens⟩ := p
  dsimp only at h
  split at h <;> try contradiction
  rename_i c k₃ hc
  split at h <;> try contradiction
  rename_i u r' c' hu
  cases h
  obtain ⟨wf,wr⟩ := headerBody_ok hw alph (certify_ok hc).2 st hu
  exact ⟨wf,el,ed,gl,gd,wr⟩

end HuffEnc

/-- Write the dynamic portion after BTYPE. Both alphabets are returned unchanged. -/
def writeDynamicHeader (w : BitWriter) (litLens : LinU16Buf) (hlit : UInt64)
    (distLens : LinU16Buf) (hdist : UInt64) :
    Option (BitWriter × LinU16Buf × LinU16Buf) :=
  match prepare w with
  | none => litLens.freeThen (distLens.freeThen none)
  | some w =>
    match workWith litLens distLens with
    | none => w.freeThen none
    | some wk =>
      match writeDynamicHeaderInto w wk hlit hdist false with
      | none => none
      | some (v,⟨a,k,r,f,c,⟨ll,lt⟩,⟨dl,dt⟩⟩) =>
        a.freeThen (k.buf.freeThen (r.freeThen (f.freeThen (c.freeThen
          (lt.freeThen (dt.freeThen (some (v,ll,dl))))))))

theorem writeDynamicHeader_sound
    {w w' : BitWriter} {litLens litLens' distLens distLens' : LinU16Buf} {hlit hdist : UInt64}
    (h : writeDynamicHeader w litLens hlit distLens hdist = some (w', litLens', distLens')) :
    litLens' = litLens ∧ distLens' = distLens ∧
    ∃ headerBits litCT distCT,
      w'.bits = w.bits ++ headerBits ∧
      buildCanonicalTable (toNatList litLens hlit) = some litCT ∧
      buildCanonicalTable (toNatList distLens hdist) = some distCT ∧
      ∀ rest, dynamicTables (headerBits ++ rest) = some (litCT, distCT, rest) := by
  unfold writeDynamicHeader at h
  split at h <;> try contradiction
  rename_i u hu
  obtain ⟨wf,bits⟩ := prepare_ok hu
  split at h <;> try contradiction
  rename_i wk hk
  obtain ⟨rfl,rfl⟩ := workWith_lens hk
  split at h <;> try contradiction
  rename_i he
  obtain ⟨_,ea,eb,gl,gd,bs,e,rd⟩ := writeDynamicHeaderInto_sound wf he
  simp only [Book.freeThen, LinU16Buf.freeThen_eq, LinU32Buf.freeThen_eq] at h
  cases h
  rw [bits] at e
  refine ⟨ea,eb,bs,_,_,e,?_,?_,rd⟩
  · rw [← ea]; exact gl.1.table
  · rw [← eb]; exact gd.1.table

end LambekZip
