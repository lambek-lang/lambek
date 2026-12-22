import Init

/-! Small closed proofs for the standalone slice. Integer order in Init is
defined via subtraction. Reduce it to natural order on the two constructors
so that transitivity does not import extensionality. -/
namespace LambekLang.PSTT.Support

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

end LambekLang.PSTT.Support
