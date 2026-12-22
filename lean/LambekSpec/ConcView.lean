import LambekSpec.Base
import LambekSpec.PCM

/-! Byte views form the finite-support product of the max monoid. The PCM
representation omits zeros, so the semilattice equations hold by equality. -/
namespace LambekSpec

structure MaxNat where
  val : Nat
deriving DecidableEq

instance : PCM MaxNat where
  unit := ⟨0⟩
  op x y := some ⟨max x.val y.val⟩
  op_comm x y := by rw [Nat.max_comm]
  op_assoc x y z := by
    change some (MaxNat.mk (max (max _ _) _)) = some (MaxNat.mk (max _ (max _ _)))
    rw [Nat.max_assoc]
  op_unit_left x := by dsimp; rw [Nat.zero_max]

abbrev View := SortedFinMap (Loc × Nat) MaxNat

namespace View

def empty : View := SortedFinMap.empty
def get (v : View) (k : Loc × Nat) : Nat := (v.lookup k).val
def singleton (k : Loc × Nat) (ts : Nat) : View := SortedFinMap.singleton k ⟨ts⟩
def le (a b : View) : Prop := ∀ k, a.get k ≤ b.get k
def join (a b : View) : View := (a.merge? b).getD empty

private theorem monoKey (l : Loc) {i j : Nat} (lt : i < j) :
    LinOrd.lt (l,i) (l,j) := .inr ⟨rfl,lt⟩

/-- A constant timestamp on the half-open byte interval [off, off + n). -/
def range (l : Loc) (off n ts : Nat) : View :=
  SortedFinMap.range (Prod.mk l) (monoKey l) off (off+n) ⟨ts⟩

def joinRange (v : View) (l : Loc) (off n ts : Nat) : View := v.join (range l off n ts)

def maxRange (v : View) (l : Loc) (off : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (v.get (l,off)) (maxRange v l (off+1) n)

theorem ext {a b : View} (eq : ∀ k, a.get k = b.get k) : a = b := by
  apply SortedFinMap.ext
  intro k
  have e := eq k
  unfold get at e
  exact congrArg MaxNat.mk e

theorem get_empty (k) : empty.get k = 0 := rfl

theorem get_singleton (k : Loc × Nat) (ts : Nat) : (singleton k ts).get k = ts :=
  congrArg MaxNat.val (SortedFinMap.lookup_singleton_eq k (MaxNat.mk ts))

theorem get_singleton_ne {k k' : Loc × Nat} (ne : k' ≠ k) (ts : Nat) :
    (singleton k ts).get k' = 0 :=
  congrArg MaxNat.val (SortedFinMap.lookup_singleton_ne ne (MaxNat.mk ts))

/-- The pointwise maximum is total, so merging views always succeeds. -/
theorem merge?_join (a b : View) : a.merge? b = some (a.join b) := by
  unfold join
  cases h : a.merge? b with
  | none =>
    obtain ⟨_,bad⟩ := SortedFinMap.merge?_eq_none_elim h
    contradiction
  | some c => rfl

theorem get_join (a b : View) (k) : (a.join b).get k = max (a.get k) (b.get k) :=
  congrArg MaxNat.val (Option.some.inj (SortedFinMap.lookup_merge? (merge?_join a b) k)).symm

theorem get_range_in {l off n ts i : Nat} (lo : off ≤ i) (hi : i < off+n) :
    (range l off n ts).get (l,i) = ts :=
  congrArg MaxNat.val (SortedFinMap.lookup_range_in (Prod.mk l) (monoKey l) lo hi (MaxNat.mk ts))

theorem get_range_out {l off n ts : Nat} {k : Loc × Nat}
    (out : ∀ i, off ≤ i → i < off+n → k ≠ (l,i)) : (range l off n ts).get k = 0 :=
  congrArg MaxNat.val (SortedFinMap.lookup_range_out (Prod.mk l) (monoKey l) out (MaxNat.mk ts))

theorem singleton_le {k : Loc × Nat} {ts : Nat} {a : View} :
    (singleton k ts).le a ↔ ts ≤ a.get k := by
  constructor
  · intro h
    have hk := h k
    rw [get_singleton] at hk
    exact hk
  · intro h i
    by_cases e : i = k
    · subst i
      rw [get_singleton]
      exact h
    rw [get_singleton_ne e]
    exact Nat.zero_le _

theorem refl (a : View) : a.le a := fun _ => Nat.le_refl _
theorem trans {a b c : View} (ab : a.le b) (bc : b.le c) : a.le c :=
  fun k => Nat.le_trans (ab k) (bc k)
theorem antisymm {a b : View} (ab : a.le b) (ba : b.le a) : a = b :=
  ext fun k => Nat.le_antisymm (ab k) (ba k)
theorem bot (a : View) : empty.le a := fun _ => Nat.zero_le _
theorem left (a b : View) : a.le (a.join b) := by
  intro k; rw [get_join]; exact Nat.le_max_left _ _
theorem right (a b : View) : b.le (a.join b) := by
  intro k; rw [get_join]; exact Nat.le_max_right _ _
theorem lub {a b c : View} (x : a.le c) (y : b.le c) : (a.join b).le c := by
  intro k; rw [get_join]; exact Nat.max_le.mpr ⟨x k,y k⟩
theorem join_comm (a b : View) : a.join b = b.join a :=
  antisymm (lub (right _ _) (left _ _)) (lub (right _ _) (left _ _))
theorem join_assoc (a b c : View) : (a.join b).join c = a.join (b.join c) := by
  apply ext; intro k; simp only [get_join, Nat.max_assoc]
theorem absorb {a b : View} (h : b.le a) : a.join b = a :=
  antisymm (lub (refl _) h) (left _ _)
theorem join_self (a : View) : a.join a = a := absorb (refl _)
theorem join_empty (a : View) : a.join empty = a := absorb (bot _)
theorem joinRange_le (a : View) (l off n ts) : a.le (a.joinRange l off n ts) := left _ _

theorem join_mono {a b c d : View} (ac : a.le c) (bd : b.le d) :
    (a.join b).le (c.join d) :=
  lub (trans ac (left c d)) (trans bd (right c d))

theorem join_mono_left {a b : View} (h : a.le b) (c : View) :
    (a.join c).le (b.join c) := join_mono h (refl c)

theorem join_mono_right (a : View) {b c : View} (h : b.le c) :
    (a.join b).le (a.join c) := join_mono (refl a) h

theorem range_mono (l off n : Nat) {s t : Nat} (h : s ≤ t) :
    (range l off n s).le (range l off n t) := by
  intro k
  simp only [get, range, SortedFinMap.lookup_range]
  split
  · exact h
  · exact Nat.le_refl _

theorem joinRange_mono {a b : View} (ab : a.le b) (l off n : Nat) {s t : Nat} (h : s ≤ t) :
    (a.joinRange l off n s).le (b.joinRange l off n t) :=
  join_mono ab (range_mono l off n h)

theorem empty_join (a : View) : empty.join a = a := (join_comm _ _).trans (join_empty a)

theorem le_iff_join_eq {a b : View} : a.le b ↔ a.join b = b := by
  constructor
  · intro h
    exact (join_comm _ _).trans (absorb h)
  · intro h
    exact h ▸ left a b

theorem maxRange_mono {a b : View} (h : a.le b) (l off n : Nat) :
    a.maxRange l off n ≤ b.maxRange l off n := by
  induction n generalizing off with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    dsimp only [maxRange]
    exact Nat.max_le.mpr ⟨Nat.le_trans (h _) (Nat.le_max_left _ _),
      Nat.le_trans (ih _) (Nat.le_max_right _ _)⟩

-- Keep the short names used by the concurrency proofs as well as the order API.
theorem le_refl (a : View) : a.le a := refl a
theorem le_trans {a b c : View} (ab : a.le b) (bc : b.le c) : a.le c := trans ab bc
theorem le_antisymm {a b : View} (ab : a.le b) (ba : b.le a) : a = b := antisymm ab ba
theorem le_join_left (a b : View) : a.le (a.join b) := left a b
theorem le_join_right (a b : View) : b.le (a.join b) := right a b
theorem join_le {a b c : View} (ac : a.le c) (bc : b.le c) : (a.join b).le c := lub ac bc
theorem join_idem (a : View) : a.join a = a := join_self a

end View
end LambekSpec
