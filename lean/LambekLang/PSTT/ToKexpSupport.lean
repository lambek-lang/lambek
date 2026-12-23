import Init

/-! Small closed proofs for the standalone slice. Integer order in Init is
defined via subtraction. Reduce it to natural order on the two constructors
so that transitivity does not import extensionality. -/
namespace LambekLang.PSTT.Support

theorem mapNonempty (A B : Type) (f : A → B) : Nonempty A → Nonempty B
  | ⟨a⟩ => ⟨f a⟩

theorem prodNonempty (A B : Type) : Nonempty A → Nonempty B → Nonempty (A × B)
  | ⟨a⟩, ⟨b⟩ => ⟨(a,b)⟩

theorem funExt (A B : Type) (f g : A → B) (h : ∀ x, f x = g x) : f = g :=
  let R (u v : A → B) := ∀ x, u x = v x
  let eval (q : Quot R) (x : A) :=
    Quot.lift (fun u => u x) (fun _ _ e => e x) q
  congrArg eval (Quot.sound (r := R) h)

private theorem subZero {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a h)
    | succ b => exact (Nat.succ_sub_succ_eq_sub a b).trans (ih (Nat.le_of_succ_le_succ h))

private theorem subNonneg (a b : Nat) : Int.NonNeg (Int.subNatNat b a) ↔ a ≤ b := by
  constructor
  · intro h
    cases e : a - b with
    | zero => exact Nat.le_of_sub_eq_zero e
    | succ k =>
      have bad : Int.NonNeg (.negSucc k) := Eq.subst (Int.subNatNat_of_sub_eq_succ e) h
      cases bad
  · intro h
    exact Eq.subst (Int.subNatNat_of_sub_eq_zero (subZero h)).symm (Int.NonNeg.mk _)

private theorem posLE (a b : Nat) : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := by
  cases a with
  | zero => exact ⟨fun _ => Nat.zero_le b,fun _ => Int.NonNeg.mk _⟩
  | succ a => exact subNonneg _ _

private theorem negLE (a b : Nat) : Int.negSucc a ≤ Int.negSucc b ↔ b ≤ a :=
  ⟨fun h => Nat.le_of_succ_le_succ ((subNonneg (b+1) (a+1)).mp h),
   fun h => (subNonneg (b+1) (a+1)).mpr (Nat.succ_le_succ h)⟩

private theorem mixed (a b : Nat) : Int.negSucc a ≤ Int.ofNat b := Int.NonNeg.mk _

private theorem impossible (a b : Nat) (h : Int.ofNat a ≤ Int.negSucc b) : False := by
  cases a with
  | zero => change Int.NonNeg (.negSucc b) at h; cases h
  | succ a => change Int.NonNeg (.negSucc (b + a).succ) at h; cases h

theorem leTrans (a b c : Int) (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c
  · exact (posLE _ _).mpr (Nat.le_trans ((posLE _ _).mp h) ((posLE _ _).mp k))
  · exact False.elim (impossible _ _ k)
  · exact False.elim (impossible _ _ h)
  · exact False.elim (impossible _ _ h)
  · exact mixed _ _
  · exact False.elim (impossible _ _ k)
  · exact mixed _ _
  · exact (negLE _ _).mpr (Nat.le_trans ((negLE _ _).mp k) ((negLE _ _).mp h))

private theorem succMono (a b : Int) (h : a ≤ b) : a + 1 ≤ b + 1 := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => exact (posLE _ _).mpr (Nat.succ_le_succ ((posLE _ _).mp h))
    | negSucc b => exact False.elim (impossible _ _ h)
  | negSucc a =>
    cases b with
    | ofNat b =>
      cases a with
      | zero => exact (posLE _ _).mpr (Nat.zero_le _)
      | succ a => exact mixed a _
    | negSucc b =>
      have k := (negLE _ _).mp h
      cases b with
      | zero =>
        cases a with
        | zero => exact (posLE 0 0).mpr (Nat.le_refl _)
        | succ a => exact mixed a 0
      | succ b =>
        cases a with
        | zero => exact False.elim (Nat.not_lt_zero b k)
        | succ a => exact (negLE a b).mpr (Nat.le_of_succ_le_succ k)

theorem ltLe (a b c : Int) (h : a < b) (k : b ≤ c) : a < c := leTrans (a+1) b c h k
theorem leLt (a b c : Int) (h : a ≤ b) (k : b < c) : a < c :=
  leTrans (a+1) (b+1) c (succMono a b h) k

theorem ltTrans (a b c : Int) (h : a < b) (k : b < c) : a < c := by
  have step : b ≤ b + 1 := by
    cases b with
    | ofNat b => exact (posLE _ _).mpr (Nat.le_succ b)
    | negSucc b =>
      cases b with
      | zero => exact mixed 0 0
      | succ b => exact (negLE (b+1) b).mpr (Nat.le_succ b)
  exact ltLe a b c h (leTrans b (b+1) c step k)

private theorem subAddCancel {n m : Nat} (h : m ≤ n) : n - m + m = n := by
  induction m generalizing n with
  | zero => exact Nat.add_zero (n - 0)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero m h)
    | succ n =>
      exact Eq.trans (congrArg (· + (m + 1)) (Nat.succ_sub_succ_eq_sub n m))
        (congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h)))

private theorem modEqOfLt {x k : Nat} (h : x < k) : x % k = x := by
  change Nat.mod x k = x
  cases x with
  | zero => rfl
  | succ x =>
    rw [Nat.mod]
    exact ite_eq_right (Nat.not_le_of_lt h)

private theorem addSubCancel (x k : Nat) : x + k - k = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact Eq.trans (Nat.succ_sub_succ_eq_sub (x + k) k) ih

private theorem addModEqOfLt {x k : Nat} (hx : x < k) : (k + x) % k = x := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  change Nat.mod (k + x) k = x
  have hle : k ≤ k + x := Nat.le_add_right k x
  have hpos : 0 < k + x := Nat.lt_of_lt_of_le hk hle
  cases eq : k + x with
  | zero => exact False.elim (Nat.not_lt_zero 0 (Eq.subst eq hpos))
  | succ m =>
    rw [Nat.mod, ite_eq_left (Eq.subst eq hle)]
    unfold Nat.modCore
    rw [dite_eq_left hk, Nat.modCore.go, dite_eq_left (Eq.subst eq hle)]
    have subEq : m + 1 - k = x := by
      have s1 : m + 1 = x + k := Eq.trans eq.symm (Nat.add_comm k x)
      rw [s1]
      exact addSubCancel x k
    have goEq : ∀ (f : Nat) (y : Nat) (hy : y < f) (hylt : y < k), Nat.modCore.go k hk f y hy = y := by
      intro f y hy hylt
      cases f with
      | zero => exact False.elim (Nat.not_lt_zero y hy)
      | succ f =>
        rw [Nat.modCore.go, dite_eq_right (Nat.not_le_of_lt hylt)]
    have hlt : m + 1 - k < k := Eq.subst (motive := fun z => z < k) subEq.symm hx
    exact Eq.trans (goEq _ _ _ hlt) subEq

theorem natLtAddOne (a : Nat) : a < a + 1 :=
  Nat.le_refl (a + 1)

theorem natSubOneLt (a : Nat) (h : 0 < a) : a - 1 < a :=
  Nat.sub_lt h (Nat.zero_lt_succ 0)

theorem natLeSubOneOfLt (a b : Nat) (h : a < b) : a ≤ b - 1 := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero a h)
  | succ b => exact Nat.le_of_succ_le_succ h

theorem natSubLeSubLeft (k m n : Nat) (h : m ≤ n) : k - n ≤ k - m := by
  induction k generalizing m n with
  | zero =>
    rw [Nat.zero_sub, Nat.zero_sub]
    exact Nat.le_refl 0
  | succ k ih =>
    cases m with
    | zero => exact Nat.sub_le (k + 1) n
    | succ m =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero m h)
      | succ n =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih m n (Nat.le_of_succ_le_succ h)

theorem natSubLeSubRight (k m n : Nat) (h : m ≤ n) : m - k ≤ n - k :=
  Nat.sub_le_sub_right h k

theorem natSubLtSubLeft (k m n : Nat) (h : k < m) (h2 : k < n) : m - n < m - k := by
  induction k generalizing m n with
  | zero =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero 0 h)
    | succ m =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero 0 h2)
      | succ n =>
        rw [Nat.succ_sub_succ_eq_sub]
        exact Nat.lt_of_le_of_lt (Nat.sub_le m n) (Nat.lt_succ_self m)
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ m =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ h2)
      | succ n =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih m n (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h2)

theorem natSubLtSubRight (k m n : Nat) (h : k ≤ m) (h2 : m < n) : m - k < n - k := by
  induction k generalizing m n with
  | zero => exact h2
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ h2)
      | succ n =>
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
        exact ih m n (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ h2)

theorem u64AddToNatEq (a b : UInt64) (h : a.toNat + b.toNat < 18446744073709551616) :
    (UInt64.add a b).toNat = a.toNat + b.toNat :=
  modEqOfLt h

theorem u64SubToNatEq (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (UInt64.sub a b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 18446744073709551616 := a.toBitVec.isLt
  have hb : b.toNat < 18446744073709551616 := b.toBitVec.isLt
  have eq1 : (18446744073709551616 - b.toNat) + a.toNat = 18446744073709551616 + (a.toNat - b.toNat) := by
    have s1 : a.toNat = (a.toNat - b.toNat) + b.toNat := (subAddCancel h).symm
    calc
      (18446744073709551616 - b.toNat) + a.toNat
          = a.toNat + (18446744073709551616 - b.toNat) := Nat.add_comm _ _
      _ = ((a.toNat - b.toNat) + b.toNat) + (18446744073709551616 - b.toNat) := by rw [← s1]
      _ = (a.toNat - b.toNat) + (b.toNat + (18446744073709551616 - b.toNat)) := Nat.add_assoc _ _ _
      _ = (a.toNat - b.toNat) + 18446744073709551616 := by
        rw [Nat.add_comm b.toNat, subAddCancel (Nat.le_of_lt hb)]
      _ = 18446744073709551616 + (a.toNat - b.toNat) := Nat.add_comm _ _
  have hlt : a.toNat - b.toNat < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
  exact Eq.trans (congrArg (· % 18446744073709551616) eq1) (addModEqOfLt hlt)

theorem u32AddToNatEq (a b : UInt32) (h : a.toNat + b.toNat < 4294967296) :
    (UInt32.add a b).toNat = a.toNat + b.toNat :=
  modEqOfLt h

theorem u32SubToNatEq (a b : UInt32) (h : b.toNat ≤ a.toNat) :
    (UInt32.sub a b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have eq1 : (4294967296 - b.toNat) + a.toNat = 4294967296 + (a.toNat - b.toNat) := by
    have s1 : a.toNat = (a.toNat - b.toNat) + b.toNat := (subAddCancel h).symm
    calc
      (4294967296 - b.toNat) + a.toNat
          = a.toNat + (4294967296 - b.toNat) := Nat.add_comm _ _
      _ = ((a.toNat - b.toNat) + b.toNat) + (4294967296 - b.toNat) := by rw [← s1]
      _ = (a.toNat - b.toNat) + (b.toNat + (4294967296 - b.toNat)) := Nat.add_assoc _ _ _
      _ = (a.toNat - b.toNat) + 4294967296 := by
        rw [Nat.add_comm b.toNat, subAddCancel (Nat.le_of_lt hb)]
      _ = 4294967296 + (a.toNat - b.toNat) := Nat.add_comm _ _
  have hlt : a.toNat - b.toNat < 4294967296 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
  exact Eq.trans (congrArg (· % 4294967296) eq1) (addModEqOfLt hlt)

theorem u64NeZeroPos (a : UInt64) (h : ¬ (a = UInt64.ofNat 0)) : 0 < a.toNat := by
  cases a with
  | ofBitVec bv =>
    cases bv with
    | ofFin fin =>
      cases fin with
      | mk val isLt =>
        cases val with
        | zero => exact False.elim (h rfl)
        | succ k => exact Nat.zero_lt_succ k

theorem u32NeZeroPos (a : UInt32) (h : ¬ (a = UInt32.ofNat 0)) : 0 < a.toNat := by
  cases a with
  | ofBitVec bv =>
    cases bv with
    | ofFin fin =>
      cases fin with
      | mk val isLt =>
        cases val with
        | zero => exact False.elim (h rfl)
        | succ k => exact Nat.zero_lt_succ k

end LambekLang.PSTT.Support
