/-! Standalone pSTT arithmetic and finite sequences. Emit this module's
public interface with the generator in LambekKexp.MfInitRoots. -/
namespace LambekKexp.MfInitBase

-- As in evalAluOp, reduce the shift count modulo the bit width *before*
-- shifting. Conversion back to the word type truncates the result.
def UInt8.div (a b : UInt8) := UInt8.ofNat (a.toNat / b.toNat)
def UInt8.mod (a b : UInt8) := UInt8.ofNat (a.toNat % b.toNat)
def UInt8.shr (a b : UInt8) := UInt8.ofNat (a.toNat >>> (b.toNat % 8))
def UInt8.shl (a b : UInt8) := UInt8.ofNat (a.toNat <<< (b.toNat % 8))

def UInt16.div (a b : UInt16) := UInt16.ofNat (a.toNat / b.toNat)
def UInt16.mod (a b : UInt16) := UInt16.ofNat (a.toNat % b.toNat)
def UInt16.shr (a b : UInt16) := UInt16.ofNat (a.toNat >>> (b.toNat % 16))
def UInt16.shl (a b : UInt16) := UInt16.ofNat (a.toNat <<< (b.toNat % 16))

def UInt32.div (a b : UInt32) := UInt32.ofNat (a.toNat / b.toNat)
def UInt32.mod (a b : UInt32) := UInt32.ofNat (a.toNat % b.toNat)
def UInt32.shr (a b : UInt32) := UInt32.ofNat (a.toNat >>> (b.toNat % 32))
def UInt32.shl (a b : UInt32) := UInt32.ofNat (a.toNat <<< (b.toNat % 32))

def UInt64.div (a b : UInt64) := UInt64.ofNat (a.toNat / b.toNat)
def UInt64.mod (a b : UInt64) := UInt64.ofNat (a.toNat % b.toNat)
def UInt64.shr (a b : UInt64) := UInt64.ofNat (a.toNat >>> (b.toNat % 64))
def UInt64.shl (a b : UInt64) := UInt64.ofNat (a.toNat <<< (b.toNat % 64))

-- Prove bounds on the fuel-indexed recursions directly. This avoids
-- unfolding division or remainder through propositional equalities.
private theorem divGo_le (k : Nat) (hk : 0 < k) (fuel x : Nat) (h : x < fuel) :
    Nat.div.go k hk fuel x h ≤ x := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    rw [Nat.div.go]
    split
    next le =>
      exact Nat.lt_of_le_of_lt (ih _ (Nat.div_rec_fuel_lemma hk le h))
        (Nat.div_rec_lemma ⟨hk,le⟩)
    next => exact Nat.zero_le _

theorem Nat.div_le_self (x k : Nat) : x / k ≤ x := by
  change Nat.div x k ≤ x
  unfold Nat.div
  split
  next hk => exact divGo_le k hk _ x (Nat.lt_succ_self _)
  next => exact Nat.zero_le _

private theorem modGo_le (k : Nat) (hk : 0 < k) (fuel x : Nat) (h : x < fuel) :
    Nat.modCore.go k hk fuel x h ≤ x := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    rw [Nat.modCore.go]
    split
    next le =>
      exact Nat.le_trans (ih _ (Nat.div_rec_fuel_lemma hk le h)) (Nat.sub_le x k)
    next => exact Nat.le_refl _

theorem Nat.mod_le (x k : Nat) : x % k ≤ x := by
  change Nat.mod x k ≤ x
  cases x with
  | zero => exact Nat.le_refl _
  | succ x =>
    rw [Nat.mod]
    split
    · unfold Nat.modCore
      split
      next hk => exact modGo_le k hk _ _ (Nat.lt_succ_self _)
      next => exact Nat.le_refl _
    · exact Nat.le_refl _

theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left h

theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right h

theorem Nat.lt_add_right {a b c : Nat} (h : a < b) : a < b + c :=
  _root_.Nat.lt_add_right c h

theorem Nat.le_of_lt {a b : Nat} (h : a < b) : a ≤ b := _root_.Nat.le_of_lt h

theorem Nat.succ_le_of_lt {a b : Nat} (h : a < b) : a + 1 ≤ b := h

theorem Nat.lt_irrefl (x : Nat) : ¬ (x < x) := _root_.Nat.lt_irrefl x

theorem Nat.not_lt_of_le {a b : Nat} (h : b ≤ a) : ¬ (a < b) :=
  _root_.Nat.not_lt_of_le h

theorem Nat.eq_of_le_of_le {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Nat.le_antisymm h1 h2

-- Cancel one successor on each side, then recover the converse from
-- the additive witness of m ≤ n.
theorem Nat.add_sub_cancel (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.succ_sub_succ_eq_sub (n + m) m).trans ih

theorem Nat.sub_add_cancel {n m : Nat} (h : m ≤ n) : n - m + m = n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm m k, Nat.add_sub_cancel]

theorem Nat.div_lt_of_lt {i n k : Nat} (h : i < n) : i / k < n :=
  Nat.lt_of_le_of_lt (Nat.div_le_self i k) h

-- One division step contributes 1, strictly less than the k subtracted.
theorem Nat.div_lt_self {x k : Nat} (hx : 0 < x) (hk : 1 < k) : x / k < x := by
  change Nat.div x k < x
  unfold Nat.div
  split
  next pos =>
    rw [Nat.div.go]
    split
    next le =>
      have bound := divGo_le k pos _ _ (Nat.div_rec_fuel_lemma pos le (Nat.lt_succ_self x))
      exact Nat.lt_of_le_of_lt (Nat.succ_le_succ bound)
        (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hk (x - k)) (Nat.sub_add_cancel le))
    next => exact hx
  next => exact hx

theorem Nat.bsearch_mid {lo hi : Nat} (h : lo < hi) : lo + (hi - lo) / 2 < hi := by
  have sum : lo + (hi - lo) = hi :=
    (Nat.add_comm _ _).trans (Nat.sub_add_cancel (Nat.le_of_lt h))
  have pos : 0 < hi - lo := Nat.lt_of_add_lt_add_left (n := lo) (Nat.lt_of_lt_of_eq h sum.symm)
  exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.div_lt_self pos (Nat.lt_succ_self 1)) lo) sum

theorem Nat.mod_lt {x k : Nat} (hk : 0 < k) : x % k < k := _root_.Nat.mod_lt x hk

private theorem mod_eq_of_lt {x k : Nat} (h : x < k) : x % k = x := by
  change Nat.mod x k = x
  cases x with
  | zero => rfl
  | succ x => rw [Nat.mod, ite_eq_right (Nat.not_le_of_lt h)]

private theorem shr_le (x k : Nat) : x >>> k ≤ x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.div_le_self (x >>> k) 2) ih

-- The underlying Fin value of ofNat is definitionally n % (2 ^ width).
theorem UInt32.toNat_lt (x : UInt32) : x.toNat < 2 ^ 32 := _root_.UInt32.toNat_lt x
theorem UInt64.toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := _root_.UInt64.toNat_lt x

theorem UInt32.toNat_ofNat_le (n : Nat) : (UInt32.ofNat n).toNat ≤ n := Nat.mod_le n (2 ^ 32)
theorem UInt64.toNat_ofNat_le (n : Nat) : (UInt64.ofNat n).toNat ≤ n := Nat.mod_le n (2 ^ 64)

theorem UInt32.toNat_ofNat_eq {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n :=
  mod_eq_of_lt h

theorem UInt64.toNat_ofNat_eq {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  mod_eq_of_lt h

theorem UInt32.shr_toNat_le (a b : UInt32) : (UInt32.shr a b).toNat ≤ a.toNat :=
  Nat.le_trans (UInt32.toNat_ofNat_le _) (shr_le a.toNat (b.toNat % 32))

theorem UInt64.shr_toNat_le (a b : UInt64) : (UInt64.shr a b).toNat ≤ a.toNat :=
  Nat.le_trans (UInt64.toNat_ofNat_le _) (shr_le a.toNat (b.toNat % 64))

theorem UInt32.div_toNat_le (a b : UInt32) : (UInt32.div a b).toNat ≤ a.toNat :=
  Nat.le_trans (UInt32.toNat_ofNat_le _) (Nat.div_le_self a.toNat b.toNat)

theorem UInt64.div_toNat_le (a b : UInt64) : (UInt64.div a b).toNat ≤ a.toNat :=
  Nat.le_trans (UInt64.toNat_ofNat_le _) (Nat.div_le_self a.toNat b.toNat)

theorem UInt64.shr_one_eq (a : UInt64) :
    (UInt64.shr a (UInt64.ofNat 1)).toNat = a.toNat / 2 :=
  UInt64.toNat_ofNat_eq (Nat.div_lt_of_lt (UInt64.toNat_lt a))

theorem UInt32.toNat_ofUInt64_le (x : UInt64) :
    (UInt32.ofNat x.toNat).toNat ≤ x.toNat :=
  UInt32.toNat_ofNat_le x.toNat

theorem UInt32.toNat_ofUInt64_eq {x : UInt64} (h : x.toNat < 2 ^ 32) :
    (UInt32.ofNat x.toNat).toNat = x.toNat :=
  UInt32.toNat_ofNat_eq h

theorem UInt64.toNat_ofUInt32_eq (x : UInt32) :
    (UInt64.ofNat x.toNat).toNat = x.toNat :=
  UInt64.toNat_ofNat_eq (Nat.lt_trans (UInt32.toNat_lt x) (by decide))

namespace Seq
variable {α : Type u}

-- Lean's standard optional indexing instance depends on propext. Use
-- structural reads so even the out-of-range case needs no inhabitant.
def getElem? : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: xs, i+1 => getElem? xs i

def getD (xs : List α) (i : Nat) (fallback : α) : α :=
  (getElem? xs i).getD fallback

theorem nil_append (xs : List α) : [] ++ xs = xs := rfl

theorem append_nil (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

theorem append_assoc (xs ys zs : List α) : xs ++ ys ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

theorem length_append (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem length_set (xs : List α) (i : Nat) (v : α) : (xs.set i v).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i)

theorem getElem?_set_eq (xs : List α) (i : Nat) (v : α) (h : i < xs.length) :
    getElem? (xs.set i v) i = some v := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem getElem?_set_ne (xs : List α) (i j : Nat) (v : α) (h : i ≠ j) :
    getElem? (xs.set i v) j = getElem? xs j := by
  induction xs generalizing i j with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i <;> cases j
    · exact False.elim (h rfl)
    · rfl
    · rfl
    · exact ih _ _ fun e => h (congrArg Nat.succ e)

theorem getD_set_eq (xs : List α) (i : Nat) (v d : α) (h : i < xs.length) :
    getD (xs.set i v) i d = v :=
  congrArg (fun o => Option.getD o d) (getElem?_set_eq xs i v h)

theorem getD_set_ne (xs : List α) (i j : Nat) (v d : α) (h : i ≠ j) :
    getD (xs.set i v) j d = getD xs j d :=
  congrArg (fun o => Option.getD o d) (getElem?_set_ne xs i j v h)

end Seq
end LambekKexp.MfInitBase
