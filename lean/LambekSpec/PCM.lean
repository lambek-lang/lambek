import LambekSpec.Base

/-!
# LambekIR separation algebra

A world is a finite map of permissions with pointwise partial composition.
Positive dyadics account for fractional authority. The separate immutable
element is idempotent, so cancellation is local to cancellative entries.
-/

namespace LambekSpec

/-! ## 0. Pure Constructive Helpers (Option, List, Nat, Int) -/

theorem option_map_bind {α β γ : Type} (o : Option α) (f : α → β) (g : β → Option γ) :
    (o.map f >>= g) = (o >>= fun x => g (f x)) := by
  cases o <;> rfl

theorem option_bind_map {α β γ : Type} (o : Option α) (g : α → Option β) (f : β → γ) :
    (o >>= fun x => (g x).map f) = (o >>= g).map f := by
  cases o <;> rfl

private theorem pairwise_singleton' {α : Type} {r : α → α → Prop} (x : α) :
    [x].Pairwise r :=
  .cons (fun _ h => nomatch h) .nil

theorem mem_map_elim {α β : Type} {f : α → β} {l : List α} {y : β}
    (h : y ∈ l.map f) : ∃ x, x ∈ l ∧ f x = y := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    cases List.mem_cons.mp h with
    | inl heq => exact ⟨a, List.mem_cons_self, heq.symm⟩
    | inr hmem =>
      obtain ⟨x, hx, hfx⟩ := ih hmem
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mem_map_of_mem {α β : Type} (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ∈ xs.map f
  | [], _, h => nomatch h
  | a :: rs, _, h => by
    cases List.mem_cons.mp h with
    | inl e => subst e; exact List.mem_cons_self
    | inr hr => exact List.mem_cons_of_mem (f a) (mem_map_of_mem f hr)

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (Nat.zero_lt_succ 1)

private theorem two_pow_ge_two {k : Nat} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ m =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ m := two_pow_pos m
    calc 2 = 1 * 2 := (Nat.one_mul 2).symm
      _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 h1

private theorem two_pow_mod_two {k : Nat} (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ m =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rfl

private theorem mod_two_eq_one_of_ne_zero {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 :=
  match Nat.mod_two_eq_zero_or_one n with
  | .inl h0 => absurd h0 h
  | .inr h1 => h1

private theorem nat_pos_of_odd {n : Nat} (h : n % 2 = 1) : 0 < n := by
  cases n with
  | zero => contradiction
  | succ _ => exact Nat.zero_lt_succ _

private theorem nat_div2_mul2 {n : Nat} (h : n % 2 = 0) : n / 2 * 2 = n := by
  have hdm := Nat.div_add_mod n 2
  rw [h, Nat.add_zero, Nat.mul_comm] at hdm
  exact hdm

private theorem nat_div2_pos {n : Nat} (hpos : 0 < n) (heven : n % 2 = 0) : 0 < n / 2 := by
  cases n with
  | zero => exact absurd hpos (Nat.lt_irrefl 0)
  | succ m =>
    cases m with
    | zero => contradiction
    | succ k => exact Nat.div_pos (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) (Nat.zero_lt_succ 1)

private theorem nat_div2_le_pred {n fuel : Nat} (hpos : 0 < n) (heven : n % 2 = 0)
    (hle : n ≤ fuel + 1) : n / 2 ≤ fuel := by
  have hdpos : 1 ≤ n / 2 := nat_div2_pos hpos heven
  have h2 : n / 2 + n / 2 = n := by
    have hm := nat_div2_mul2 heven
    rw [Nat.mul_succ, Nat.mul_one] at hm
    exact hm
  have hstep : n / 2 + 1 ≤ fuel + 1 :=
    Nat.le_trans (Nat.add_le_add_left hdpos (n / 2)) (h2.symm ▸ hle)
  exact Nat.le_of_succ_le_succ hstep

private theorem int_sub_add_sub (a b c : Int) : (b - a) + (c - b) = c - a := by
  rw [Int.add_comm (b - a) (c - b)]
  calc (c - b) + (b - a) = ((c - b) + b) - a := (Int.add_sub_assoc (c - b) b a).symm
    _ = c - a := by rw [Int.sub_add_cancel]

private theorem int_toNat_sub_add {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a).toNat + (c - b).toNat = (c - a).toNat := by
  have h1 : 0 ≤ b - a := Int.sub_nonneg.mpr hab
  have h2 : 0 ≤ c - b := Int.sub_nonneg.mpr hbc
  have h3 : 0 ≤ c - a := Int.sub_nonneg.mpr (Int.le_trans hab hbc)
  apply Int.ofNat.inj
  change ((b - a).toNat : Int) + ((c - b).toNat : Int) = ((c - a).toNat : Int)
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3, int_sub_add_sub]

private theorem int_toNat_sub_pos {a b : Int} (h : a < b) : 1 ≤ (b - a).toNat := by
  have hpos : (0 : Int) < b - a := Int.sub_pos.mpr h
  have hnn : 0 ≤ b - a := Int.le_of_lt hpos
  have hlt : ((0 : Nat) : Int) < ((b - a).toNat : Int) := by
    rw [Int.toNat_of_nonneg hnn]; exact hpos
  exact Int.ofNat_lt.mp hlt

private theorem int_toNat_sub_sub_one {e E : Int} (h : e ≤ E) :
    (E - (e - 1)).toNat = (E - e).toNat + 1 := by
  have hnn : 0 ≤ E - e := Int.sub_nonneg.mpr h
  have hnn1 : 0 ≤ E - (e - 1) := Int.sub_nonneg.mpr (Int.le_trans (Int.sub_le_self e (Int.natCast_nonneg 1)) h)
  apply Int.ofNat.inj
  change ((E - (e - 1)).toNat : Int) = ((E - e).toNat : Int) + 1
  rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, ← Int.add_assoc, ← Int.sub_eq_add_neg]

private theorem int_eq_of_toNat_sub_eq {a b E : Int} (ha : a ≤ E) (hb : b ≤ E)
    (h : (E - a).toNat = (E - b).toNat) : a = b := by
  have hsub : E - a = E - b := by
    rw [← Int.toNat_of_nonneg (Int.sub_nonneg.mpr ha),
        ← Int.toNat_of_nonneg (Int.sub_nonneg.mpr hb), h]
  have hadd : (E - a) + a = (E - b) + a := congrArg (· + a) hsub
  rw [Int.sub_add_cancel] at hadd
  have hadd2 : E + b = ((E - b) + a) + b := congrArg (· + b) hadd
  rw [Int.add_assoc, Int.add_comm a b, ← Int.add_assoc, Int.sub_add_cancel] at hadd2
  exact (Int.add_left_cancel hadd2).symm

private theorem int_sub_sub_add_cancel (a b c : Int) : a + b - (a + c) = b - c := by
  rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_comm a b,
      Int.add_assoc b a (-a), Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg]

private theorem int_eq_of_not_lt {a b : Int} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b :=
  match Int.lt_trichotomy a b with
  | .inl h => absurd h h1
  | .inr (.inl h) => h
  | .inr (.inr h) => absurd h h2

theorem nat_eq_of_not_lt {a b : Nat} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b :=
  match Nat.lt_trichotomy a b with
  | .inl h => absurd h h1
  | .inr (.inl h) => h
  | .inr (.inr h) => absurd h h2

private theorem option_map_some {α β : Type} {o : Option α} {f : α → β} {y : β}
    (h : o.map f = some y) : ∃ x, o = some x ∧ f x = y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, Option.some.inj h⟩

theorem option_bind_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => contradiction
  | some x => exact ⟨x, rfl, h⟩

/-! ## 1. Partial Commutative Monoids & Frame-Preserving Updates -/

/-- A Partial Commutative Monoid (Separation Algebra).
    Global cancellation is omitted so idempotent `Perm.imm` is a lawful element. -/
class PCM (α : Type u) where
  unit         : α
  op           : α → α → Option α
  op_comm      : ∀ a b, op a b = op b a
  op_assoc     : ∀ a b c, (op a b >>= fun ab => op ab c) = (op b c >>= fun bc => op a bc)
  op_unit_left : ∀ a, op unit a = some a

/-- Mixin for globally cancellative PCMs. -/
class CancellativePCM (α : Type u) extends PCM α where
  op_cancel : ∀ a b c r, op a c = some r → op b c = some r → a = b

namespace PCM

variable {α : Type u} [PCM α]

theorem op_unit_right (a : α) : op a unit = some a := by
  rw [op_comm, op_unit_left]

def Compat (a b : α) : Prop := (op a b).isSome

def Exclusive (a : α) : Prop := ∀ b r, op a b = some r → b = unit

def FPU (a b : α) : Prop :=
  ∀ f r, op a f = some r → ∃ r', op b f = some r'

theorem fpu_of_exclusive {a b : α} (ha : Exclusive a) : FPU a b := by
  intro f r h
  have hf : f = unit := ha f r h
  subst hf
  exact ⟨b, op_unit_right b⟩

theorem fpu_refl (a : α) : FPU a a := fun _ r h => ⟨r, h⟩

theorem fpu_trans {a b c : α} (hab : FPU a b) (hbc : FPU b c) : FPU a c := by
  intro f r h
  obtain ⟨r', h'⟩ := hab f r h
  exact hbc f r' h'

theorem compat_comm {a b : α} : Compat a b ↔ Compat b a := by
  unfold Compat; rw [op_comm]

theorem compat_unit_left (a : α) : Compat unit a := by
  unfold Compat; rw [op_unit_left]; rfl

theorem compat_unit_right (a : α) : Compat a unit := by
  unfold Compat; rw [op_unit_right]; rfl

theorem op_assoc_right {a b c ab total : α}
    (h1 : op a b = some ab) (h2 : op ab c = some total) :
    ∃ bc, op b c = some bc ∧ op a bc = some total := by
  have hass := op_assoc a b c
  rw [h1] at hass
  change op ab c = (op b c >>= fun bc => op a bc) at hass
  rw [h2] at hass
  cases hbc : op b c with
  | none => rw [hbc] at hass; contradiction
  | some bc =>
    rw [hbc] at hass
    exact ⟨bc, rfl, hass.symm⟩

theorem op_assoc_left {a b c bc total : α}
    (h1 : op b c = some bc) (h2 : op a bc = some total) :
    ∃ ab, op a b = some ab ∧ op ab c = some total := by
  rw [op_comm] at h1 h2
  obtain ⟨ab, h1', h2'⟩ := op_assoc_right h1 h2
  rw [op_comm] at h1' h2'
  exact ⟨ab, h1', h2'⟩

theorem fpu_frame {a b c ac : α} (hab : FPU a b) (hac : op a c = some ac) :
    ∃ bc, op b c = some bc ∧ FPU ac bc := by
  obtain ⟨bc, hbc⟩ := hab c ac hac
  refine ⟨bc, hbc, fun f r h => ?_⟩
  obtain ⟨cf, hcf, hacf⟩ := op_assoc_right hac h
  obtain ⟨r', hbcf⟩ := hab cf r hacf
  obtain ⟨bc', hbc', hbc'f⟩ := op_assoc_left hcf hbcf
  rw [hbc] at hbc'
  injection hbc' with hEq
  subst hEq
  exact ⟨r', hbc'f⟩

private def pairOpt {α β : Type u} : Option α → Option β → Option (α × β)
  | some a, some b => some (a, b)
  | _, _           => none

private theorem pairOpt_bind {α β γ δ : Type u}
    (oa : Option α) (ob : Option β) (fa : α → Option γ) (fb : β → Option δ) :
    (pairOpt oa ob >>= fun p => pairOpt (fa p.1) (fb p.2)) =
      pairOpt (oa >>= fa) (ob >>= fb) := by
  cases oa with
  | none => cases ob <;> rfl
  | some a =>
    cases ob with
    | none => change none = pairOpt (fa a) none; cases fa a <;> rfl
    | some b => rfl

instance instPCMProd {α β : Type u} [PCM α] [PCM β] : PCM (α × β) where
  unit := (PCM.unit, PCM.unit)
  op x y := pairOpt (PCM.op x.1 y.1) (PCM.op x.2 y.2)
  op_comm x y := by
    rw [PCM.op_comm x.1 y.1, PCM.op_comm x.2 y.2]
  op_assoc x y z := by
    change (pairOpt (PCM.op x.1 y.1) (PCM.op x.2 y.2) >>= fun xy =>
      pairOpt (PCM.op xy.1 z.1) (PCM.op xy.2 z.2)) =
      (pairOpt (PCM.op y.1 z.1) (PCM.op y.2 z.2) >>= fun yz =>
      pairOpt (PCM.op x.1 yz.1) (PCM.op x.2 yz.2))
    rw [pairOpt_bind (PCM.op x.1 y.1) (PCM.op x.2 y.2) (fun a => PCM.op a z.1) (fun b => PCM.op b z.2),
        pairOpt_bind (PCM.op y.1 z.1) (PCM.op y.2 z.2) (fun a => PCM.op x.1 a) (fun b => PCM.op x.2 b),
        PCM.op_assoc, PCM.op_assoc]
  op_unit_left x := by
    change pairOpt (PCM.op PCM.unit x.1) (PCM.op PCM.unit x.2) = some x
    rw [PCM.op_unit_left x.1, PCM.op_unit_left x.2]; rfl

end PCM

/-! ## 2. Positive Dyadic Semiring (`PosDyadicCoeff`) & Shares (`PosDyadic`) -/

/-- Canonical positive reduced dyadic rational `num / 2 ^ exp` (unbounded above, supporting
    variable coefficients such as `2 · v` via negative `exp`, e.g. `2 = ⟨1, -1, rfl⟩`).
    Forms the total commutative cancellative semiring `(𝔻₊, +, ·, 1)`. -/
structure PosDyadicCoeff where
  num : Nat
  exp : Int
  odd : num % 2 = 1
deriving DecidableEq

instance : Repr PosDyadicCoeff where
  reprPrec c _ :=
    if 0 ≤ c.exp then s!"{c.num}/2^{c.exp.toNat}"
    else s!"{c.num}*2^{(-c.exp).toNat}"

namespace PosDyadicCoeff

def one : PosDyadicCoeff := ⟨1, 0, rfl⟩

def half (c : PosDyadicCoeff) : PosDyadicCoeff := ⟨c.num, c.exp + 1, c.odd⟩

def double (c : PosDyadicCoeff) : PosDyadicCoeff := ⟨c.num, c.exp - 1, c.odd⟩

theorem num_pos (c : PosDyadicCoeff) : 0 < c.num := nat_pos_of_odd c.odd

theorem ext {a b : PosDyadicCoeff} (hn : a.num = b.num) (he : a.exp = b.exp) : a = b := by
  cases a; cases b
  dsimp only at hn he
  subst hn; subst he; rfl

/-- Numerator of `c` scaled to common denominator `2 ^ E` (valid for `c.exp ≤ E`). -/
def scaleTo (c : PosDyadicCoeff) (E : Int) : Nat :=
  c.num * 2 ^ (E - c.exp).toNat

theorem scaleTo_pos (c : PosDyadicCoeff) (E : Int) : 0 < c.scaleTo E :=
  Nat.mul_pos c.num_pos (two_pow_pos _)

theorem scaleTo_shift (c : PosDyadicCoeff) {E1 E2 : Int} (h1 : c.exp ≤ E1) (h2 : E1 ≤ E2) :
    c.scaleTo E2 = c.scaleTo E1 * 2 ^ (E2 - E1).toNat := by
  unfold scaleTo
  rw [← int_toNat_sub_add h1 h2, Nat.pow_add, Nat.mul_assoc]

/-- Canonical uniqueness: equal scaled numerators at any common denominator `E ≥ a.exp, b.exp`
    imply propositional equality `a = b`. -/
theorem eq_of_scaleTo_eq {a b : PosDyadicCoeff} {E : Int}
    (ha : a.exp ≤ E) (hb : b.exp ≤ E) (h : a.scaleTo E = b.scaleTo E) : a = b := by
  unfold scaleTo at h
  generalize hka : (E - a.exp).toNat = ka at h
  generalize hkb : (E - b.exp).toNat = kb at h
  cases Nat.lt_trichotomy ka kb with
  | inl hlt =>
    have hsplit : kb = ka + (kb - ka) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
    rw [hsplit, Nat.pow_add, ← Nat.mul_assoc] at h
    have hmul : a.num = b.num * 2 ^ (kb - ka) := by
      have h' : a.num * 2 ^ ka = (b.num * 2 ^ (kb - ka)) * 2 ^ ka := by
        rw [h, Nat.mul_assoc, Nat.mul_comm (2 ^ ka) (2 ^ (kb - ka)), ← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right (two_pow_pos ka) h'
    have heven : (2 ^ (kb - ka)) % 2 = 0 := two_pow_mod_two (Nat.sub_pos_of_lt hlt)
    have haodd := a.odd
    rw [hmul, Nat.mul_mod, heven, Nat.mul_zero] at haodd
    contradiction
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq] at h
      have hnum : a.num = b.num := Nat.eq_of_mul_eq_mul_right (two_pow_pos kb) h
      have hexp : a.exp = b.exp := int_eq_of_toNat_sub_eq ha hb (hka.trans (heq.trans hkb.symm))
      exact ext hnum hexp
    | inr hgt =>
      have hsplit : ka = kb + (ka - kb) := (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
      rw [hsplit, Nat.pow_add, ← Nat.mul_assoc] at h
      have hmul : b.num = a.num * 2 ^ (ka - kb) := by
        have h' : (a.num * 2 ^ (ka - kb)) * 2 ^ kb = b.num * 2 ^ kb := by
          rw [← h, Nat.mul_assoc, Nat.mul_comm (2 ^ (ka - kb)) (2 ^ kb), ← Nat.mul_assoc]
        exact (Nat.eq_of_mul_eq_mul_right (two_pow_pos kb) h').symm
      have heven : (2 ^ (ka - kb)) % 2 = 0 := two_pow_mod_two (Nat.sub_pos_of_lt hgt)
      have hbodd := b.odd
      rw [hmul, Nat.mul_mod, heven, Nat.mul_zero] at hbodd
      contradiction

/-- Strip all factors of 2 from `n > 0` by structural recursion on fuel `fuel ≥ n`,
    decreasing the denominator exponent `e` by 1 per factor of 2. -/
def stripTwosFuel : Nat → Nat → Int → PosDyadicCoeff
  | 0, _, e => ⟨1, e, rfl⟩
  | fuel + 1, n, e =>
    if h : n % 2 = 0 then stripTwosFuel fuel (n / 2) (e - 1)
    else ⟨n, e, mod_two_eq_one_of_ne_zero h⟩

def stripTwos (n : Nat) (e : Int) : PosDyadicCoeff :=
  stripTwosFuel n n e

theorem stripTwosFuel_exp_le (fuel n : Nat) (e : Int) (hn : 0 < n) (hle : n ≤ fuel) :
    (stripTwosFuel fuel n e).exp ≤ e := by
  induction fuel generalizing n e with
  | zero => exact absurd (Nat.lt_of_lt_of_le hn hle) (Nat.lt_irrefl 0)
  | succ f ih =>
    unfold stripTwosFuel
    split
    · rename_i heven
      have hsub := ih (n / 2) (e - 1) (nat_div2_pos hn heven) (nat_div2_le_pred hn heven hle)
      exact Int.le_trans hsub (Int.sub_le_self e (Int.natCast_nonneg 1))
    · exact Int.le_refl e

theorem stripTwos_exp_le (n : Nat) (e : Int) (hn : 0 < n) :
    (stripTwos n e).exp ≤ e :=
  stripTwosFuel_exp_le n n e hn (Nat.le_refl n)

theorem scaleTo_stripTwosFuel (fuel n : Nat) (e E : Int)
    (hn : 0 < n) (hle : n ≤ fuel) (he : e ≤ E) :
    (stripTwosFuel fuel n e).scaleTo E = n * 2 ^ (E - e).toNat := by
  induction fuel generalizing n e with
  | zero => exact absurd (Nat.lt_of_lt_of_le hn hle) (Nat.lt_irrefl 0)
  | succ f ih =>
    unfold stripTwosFuel
    split
    · rename_i heven
      have he1 : e - 1 ≤ E := Int.le_trans (Int.sub_le_self e (Int.natCast_nonneg 1)) he
      rw [ih (n / 2) (e - 1) (nat_div2_pos hn heven) (nat_div2_le_pred hn heven hle) he1]
      rw [int_toNat_sub_sub_one he, Nat.pow_succ]
      calc n / 2 * (2 ^ (E - e).toNat * 2)
          = (n / 2 * 2) * 2 ^ (E - e).toNat := by
            rw [Nat.mul_comm (2 ^ (E - e).toNat) 2, ← Nat.mul_assoc]
        _ = n * 2 ^ (E - e).toNat := by rw [nat_div2_mul2 heven]
    · rfl

theorem scaleTo_stripTwos (n : Nat) (e E : Int) (hn : 0 < n) (he : e ≤ E) :
    (stripTwos n e).scaleTo E = n * 2 ^ (E - e).toNat :=
  scaleTo_stripTwosFuel n n e E hn (Nat.le_refl n) he

/-- Total addition on positive dyadics: zero normalization when exponents differ. -/
def add (a b : PosDyadicCoeff) : PosDyadicCoeff :=
  if hlt : a.exp < b.exp then
    ⟨a.num * 2 ^ (b.exp - a.exp).toNat + b.num, b.exp, by
      have heven : (2 ^ (b.exp - a.exp).toNat) % 2 = 0 := two_pow_mod_two (int_toNat_sub_pos hlt)
      rw [Nat.add_mod, Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, b.odd]⟩
  else if hgt : b.exp < a.exp then
    ⟨a.num + b.num * 2 ^ (a.exp - b.exp).toNat, a.exp, by
      have heven : (2 ^ (a.exp - b.exp).toNat) % 2 = 0 := two_pow_mod_two (int_toNat_sub_pos hgt)
      rw [Nat.add_mod, Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, a.odd]⟩
  else
    stripTwos (a.num + b.num) a.exp

theorem add_exp_le (a b : PosDyadicCoeff) : (a.add b).exp ≤ max a.exp b.exp := by
  unfold add
  split
  · exact Int.le_max_right a.exp b.exp
  · split
    · exact Int.le_max_left a.exp b.exp
    · exact Int.le_trans (stripTwos_exp_le (a.num + b.num) a.exp (Nat.lt_of_lt_of_le a.num_pos (Nat.le_add_right _ _)))
        (Int.le_max_left a.exp b.exp)

theorem scaleTo_add (a b : PosDyadicCoeff) {E : Int} (ha : a.exp ≤ E) (hb : b.exp ≤ E) :
    (a.add b).scaleTo E = a.scaleTo E + b.scaleTo E := by
  unfold add
  split
  · rename_i hlt
    unfold scaleTo
    dsimp only
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, int_toNat_sub_add (Int.le_of_lt hlt) hb]
  · split
    · rename_i _ hgt
      unfold scaleTo
      dsimp only
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, int_toNat_sub_add (Int.le_of_lt hgt) ha]
    · rename_i h1 h2
      have heq : a.exp = b.exp := int_eq_of_not_lt h1 h2
      have hpos : 0 < a.num + b.num := Nat.lt_of_lt_of_le a.num_pos (Nat.le_add_right _ _)
      rw [scaleTo_stripTwos (a.num + b.num) a.exp E hpos ha]
      unfold scaleTo
      rw [heq, Nat.add_mul]

/-- Total multiplication on positive dyadics: always zero-normalization (`odd * odd = odd`). -/
def mul (a b : PosDyadicCoeff) : PosDyadicCoeff :=
  ⟨a.num * b.num, a.exp + b.exp, by rw [Nat.mul_mod, a.odd, b.odd]⟩

theorem scaleTo_mul (a b : PosDyadicCoeff) (Eb : Int) :
    (a.mul b).scaleTo (a.exp + Eb) = a.num * b.scaleTo Eb := by
  unfold mul scaleTo
  dsimp only
  rw [int_sub_sub_add_cancel, Nat.mul_assoc]

theorem add_comm (a b : PosDyadicCoeff) : a.add b = b.add a := by
  let E := max a.exp b.exp
  have ha : a.exp ≤ E := Int.le_max_left a.exp b.exp
  have hb : b.exp ≤ E := Int.le_max_right a.exp b.exp
  have hab : (a.add b).exp ≤ E := add_exp_le a b
  have hba : (b.add a).exp ≤ E := Int.le_trans (add_exp_le b a) (Int.max_le.mpr ⟨hb, ha⟩)
  apply eq_of_scaleTo_eq hab hba
  rw [scaleTo_add a b ha hb, scaleTo_add b a hb ha, Nat.add_comm]

theorem add_assoc (a b c : PosDyadicCoeff) : (a.add b).add c = a.add (b.add c) := by
  let E := max (max a.exp b.exp) c.exp
  have habM : max a.exp b.exp ≤ E := Int.le_max_left _ _
  have ha : a.exp ≤ E := Int.le_trans (Int.le_max_left _ _) habM
  have hb : b.exp ≤ E := Int.le_trans (Int.le_max_right _ _) habM
  have hc : c.exp ≤ E := Int.le_max_right _ _
  have hab : (a.add b).exp ≤ E := Int.le_trans (add_exp_le a b) habM
  have hbc : (b.add c).exp ≤ E := Int.le_trans (add_exp_le b c) (Int.max_le.mpr ⟨hb, hc⟩)
  have hl : ((a.add b).add c).exp ≤ E := Int.le_trans (add_exp_le (a.add b) c) (Int.max_le.mpr ⟨hab, hc⟩)
  have hr : (a.add (b.add c)).exp ≤ E := Int.le_trans (add_exp_le a (b.add c)) (Int.max_le.mpr ⟨ha, hbc⟩)
  apply eq_of_scaleTo_eq hl hr
  rw [scaleTo_add (a.add b) c hab hc, scaleTo_add a b ha hb,
      scaleTo_add a (b.add c) ha hbc, scaleTo_add b c hb hc, Nat.add_assoc]

theorem add_cancel {a b c : PosDyadicCoeff} (h : a.add c = b.add c) : a = b := by
  let E := max (max a.exp b.exp) c.exp
  have habM : max a.exp b.exp ≤ E := Int.le_max_left _ _
  have ha : a.exp ≤ E := Int.le_trans (Int.le_max_left _ _) habM
  have hb : b.exp ≤ E := Int.le_trans (Int.le_max_right _ _) habM
  have hc : c.exp ≤ E := Int.le_max_right _ _
  have hsc := congrArg (fun x => x.scaleTo E) h
  rw [scaleTo_add a c ha hc, scaleTo_add b c hb hc] at hsc
  exact eq_of_scaleTo_eq ha hb (Nat.add_right_cancel hsc)

theorem half_add_half (c : PosDyadicCoeff) : c.half.add c.half = c := by
  let E := c.exp + 1
  have hc : c.exp ≤ E := Int.le_add_of_nonneg_right (Int.natCast_nonneg 1)
  have hh : c.half.exp ≤ E := Int.le_refl E
  have hsum : (c.half.add c.half).exp ≤ E :=
    Int.le_trans (add_exp_le c.half c.half) (Int.max_le.mpr ⟨hh, hh⟩)
  apply eq_of_scaleTo_eq hsum hc
  rw [scaleTo_add c.half c.half hh hh]
  unfold half scaleTo
  dsimp only
  have h0 : (c.exp + 1 - (c.exp + 1)).toNat = 0 := by rw [Int.sub_self]; rfl
  have h1 : (c.exp + 1 - c.exp).toNat = 1 := by
    rw [Int.add_comm, Int.add_sub_cancel]; rfl
  rw [h0, h1, Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.mul_succ, Nat.mul_one]

theorem mul_one_left (a : PosDyadicCoeff) : one.mul a = a :=
  ext (Nat.one_mul a.num) (Int.zero_add a.exp)

theorem mul_one_right (a : PosDyadicCoeff) : a.mul one = a :=
  ext (Nat.mul_one a.num) (Int.add_zero a.exp)

theorem mul_comm (a b : PosDyadicCoeff) : a.mul b = b.mul a :=
  ext (Nat.mul_comm a.num b.num) (Int.add_comm a.exp b.exp)

theorem mul_assoc (a b c : PosDyadicCoeff) : (a.mul b).mul c = a.mul (b.mul c) :=
  ext (Nat.mul_assoc a.num b.num c.num) (Int.add_assoc a.exp b.exp c.exp)

theorem mul_add (a b c : PosDyadicCoeff) : a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  let Eb := max b.exp c.exp
  let E := a.exp + Eb
  have hb : b.exp ≤ Eb := Int.le_max_left b.exp c.exp
  have hc : c.exp ≤ Eb := Int.le_max_right b.exp c.exp
  have hbc : (b.add c).exp ≤ Eb := add_exp_le b c
  have hl : (a.mul (b.add c)).exp ≤ E := Int.add_le_add_left hbc a.exp
  have hab : (a.mul b).exp ≤ E := Int.add_le_add_left hb a.exp
  have hac : (a.mul c).exp ≤ E := Int.add_le_add_left hc a.exp
  have hr : ((a.mul b).add (a.mul c)).exp ≤ E :=
    Int.le_trans (add_exp_le (a.mul b) (a.mul c)) (Int.max_le.mpr ⟨hab, hac⟩)
  apply eq_of_scaleTo_eq hl hr
  rw [scaleTo_mul a (b.add c) Eb, scaleTo_add b c hb hc, Nat.mul_add,
      scaleTo_add (a.mul b) (a.mul c) hab hac, scaleTo_mul a b Eb, scaleTo_mul a c Eb]

theorem add_mul (a b c : PosDyadicCoeff) : (a.add b).mul c = (a.mul c).add (b.mul c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

/-- Order on positive dyadic rationals (`a ≤ b`). -/
def le (a b : PosDyadicCoeff) : Prop :=
  a.scaleTo (max a.exp b.exp) ≤ b.scaleTo (max a.exp b.exp)

theorem le_refl (a : PosDyadicCoeff) : a.le a := Nat.le_refl _

theorem le_iff_scaleTo {a b : PosDyadicCoeff} {E : Int} (ha : a.exp ≤ E) (hb : b.exp ≤ E) :
    a.le b ↔ a.scaleTo E ≤ b.scaleTo E := by
  unfold le
  let M := max a.exp b.exp
  have hM : M ≤ E := Int.max_le.mpr ⟨ha, hb⟩
  have haM : a.exp ≤ M := Int.le_max_left a.exp b.exp
  have hbM : b.exp ≤ M := Int.le_max_right a.exp b.exp
  rw [scaleTo_shift a haM hM, scaleTo_shift b hbM hM]
  have hpos : 0 < 2 ^ (E - M).toNat := two_pow_pos _
  exact ⟨fun h => Nat.mul_le_mul_right _ h, fun h => Nat.le_of_mul_le_mul_right h hpos⟩

theorem le_trans {a b c : PosDyadicCoeff} (hab : a.le b) (hbc : b.le c) : a.le c := by
  let E := max (max a.exp b.exp) c.exp
  have habM : max a.exp b.exp ≤ E := Int.le_max_left _ _
  have ha : a.exp ≤ E := Int.le_trans (Int.le_max_left _ _) habM
  have hb : b.exp ≤ E := Int.le_trans (Int.le_max_right _ _) habM
  have hc : c.exp ≤ E := Int.le_max_right _ _
  rw [le_iff_scaleTo ha hc]
  exact Nat.le_trans ((le_iff_scaleTo ha hb).mp hab) ((le_iff_scaleTo hb hc).mp hbc)

theorem le_add_left (a b : PosDyadicCoeff) : a.le (a.add b) := by
  let E := max a.exp b.exp
  have ha : a.exp ≤ E := Int.le_max_left _ _
  have hb : b.exp ≤ E := Int.le_max_right _ _
  have hab : (a.add b).exp ≤ E := add_exp_le a b
  rw [le_iff_scaleTo ha hab, scaleTo_add a b ha hb]
  exact Nat.le_add_right _ _

theorem le_add_right (a b : PosDyadicCoeff) : b.le (a.add b) := by
  rw [add_comm]; exact le_add_left b a

theorem not_add_le_left (a b : PosDyadicCoeff) : ¬ (a.add b).le a := by
  let E := max a.exp b.exp
  have ha : a.exp ≤ E := Int.le_max_left _ _
  have hb : b.exp ≤ E := Int.le_max_right _ _
  have hab : (a.add b).exp ≤ E := add_exp_le a b
  rw [le_iff_scaleTo hab ha, scaleTo_add a b ha hb]
  intro hle
  have hpos := scaleTo_pos b E
  have hlt : a.scaleTo E < a.scaleTo E + b.scaleTo E := Nat.lt_add_of_pos_right hpos
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)

theorem not_add_le_right (a b : PosDyadicCoeff) : ¬ (a.add b).le b := by
  rw [add_comm]; exact not_add_le_left b a

theorem le_add_le_add {a1 a2 b1 b2 : PosDyadicCoeff} (h1 : a1.le b1) (h2 : a2.le b2) :
    (a1.add a2).le (b1.add b2) := by
  let E := max (max a1.exp a2.exp) (max b1.exp b2.exp)
  have hA : max a1.exp a2.exp ≤ E := Int.le_max_left _ _
  have hB : max b1.exp b2.exp ≤ E := Int.le_max_right _ _
  have ha1 : a1.exp ≤ E := Int.le_trans (Int.le_max_left _ _) hA
  have ha2 : a2.exp ≤ E := Int.le_trans (Int.le_max_right _ _) hA
  have hb1 : b1.exp ≤ E := Int.le_trans (Int.le_max_left _ _) hB
  have hb2 : b2.exp ≤ E := Int.le_trans (Int.le_max_right _ _) hB
  have ha12 : (a1.add a2).exp ≤ E := Int.le_trans (add_exp_le a1 a2) hA
  have hb12 : (b1.add b2).exp ≤ E := Int.le_trans (add_exp_le b1 b2) hB
  rw [le_iff_scaleTo ha12 hb12, scaleTo_add a1 a2 ha1 ha2, scaleTo_add b1 b2 hb1 hb2]
  exact Nat.add_le_add ((le_iff_scaleTo ha1 hb1).mp h1) ((le_iff_scaleTo ha2 hb2).mp h2)

theorem le_mul_right (c : PosDyadicCoeff) {a b : PosDyadicCoeff} (hab : a.le b) :
    (c.mul a).le (c.mul b) := by
  let Eb := max a.exp b.exp
  have ha : a.exp ≤ Eb := Int.le_max_left a.exp b.exp
  have hb : b.exp ≤ Eb := Int.le_max_right a.exp b.exp
  have hca : (c.mul a).exp ≤ c.exp + Eb := Int.add_le_add_left ha c.exp
  have hcb : (c.mul b).exp ≤ c.exp + Eb := Int.add_le_add_left hb c.exp
  rw [le_iff_scaleTo hca hcb, scaleTo_mul c a Eb, scaleTo_mul c b Eb]
  exact Nat.mul_le_mul_left c.num ((le_iff_scaleTo ha hb).mp hab)

theorem le_one_iff (c : PosDyadicCoeff) : c.le one ↔ 0 ≤ c.exp ∧ c.num ≤ 2 ^ c.exp.toNat := by
  unfold le one scaleTo
  dsimp only
  by_cases h0 : 0 ≤ c.exp
  · rw [Int.max_eq_left h0, Int.sub_self, Int.sub_zero]
    have h0' : (0 : Int).toNat = 0 := rfl
    rw [h0', Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact ⟨fun h => ⟨h0, h⟩, fun ⟨_, h⟩ => h⟩
  · have hlt : c.exp < 0 := Int.not_le.mp h0
    rw [Int.max_eq_right (Int.le_of_lt hlt), Int.sub_self]
    have hpow : 2 ≤ 2 ^ (0 - c.exp).toNat := two_pow_ge_two (int_toNat_sub_pos hlt)
    have hgt : 2 ≤ c.num * 2 ^ (0 - c.exp).toNat :=
      Nat.le_trans (by rw [Nat.one_mul]; exact hpow) (Nat.mul_le_mul_right _ c.num_pos)
    constructor
    · intro h
      have h1 : 1 * 2 ^ (0 : Int).toNat = 1 := rfl
      rw [h1] at h
      exact absurd (Nat.le_trans hgt h) (Nat.not_succ_le_self 1)
    · intro ⟨h', _⟩; exact absurd h' h0

end PosDyadicCoeff

/-- Canonical positive dyadic rational in `(0, 1]`: `num / 2 ^ exp` with `num` odd and `num ≤ 2 ^ exp`. -/
structure PosDyadic where
  num : Nat
  exp : Nat
  odd : num % 2 = 1
  le  : num ≤ 2 ^ exp
deriving DecidableEq

instance : Repr PosDyadic where
  reprPrec d _ := s!"{d.num}/2^{d.exp}"

namespace PosDyadic

def one : PosDyadic := ⟨1, 0, rfl, Nat.le_refl 1⟩

def half (d : PosDyadic) : PosDyadic :=
  ⟨d.num, d.exp + 1, d.odd, by
    rw [Nat.pow_succ]
    exact Nat.le_trans d.le (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ 1))⟩

def halfOne : PosDyadic := one.half

def split (d : PosDyadic) : PosDyadic × PosDyadic := (d.half, d.half)

def mul (a b : PosDyadic) : PosDyadic :=
  ⟨a.num * b.num, a.exp + b.exp,
   by rw [Nat.mul_mod, a.odd, b.odd],
   by rw [Nat.pow_add]; exact Nat.mul_le_mul a.le b.le⟩

def toCoeff (d : PosDyadic) : PosDyadicCoeff :=
  ⟨d.num, Int.ofNat d.exp, d.odd⟩

def ofCoeff? (c : PosDyadicCoeff) : Option PosDyadic :=
  if 0 ≤ c.exp then
    if hle : c.num ≤ 2 ^ c.exp.toNat then
      some ⟨c.num, c.exp.toNat, c.odd, hle⟩
    else
      none
  else
    none

theorem ext {a b : PosDyadic} (hn : a.num = b.num) (he : a.exp = b.exp) : a = b := by
  cases a; cases b
  dsimp only at hn he
  subst hn; subst he; rfl

theorem toCoeff_inj {a b : PosDyadic} (h : a.toCoeff = b.toCoeff) : a = b := by
  cases a; cases b
  unfold toCoeff at h
  injection h with hn he
  have he' := Int.ofNat.inj he
  subst hn; subst he'; rfl

theorem toCoeff_one : one.toCoeff = PosDyadicCoeff.one := rfl

theorem toCoeff_half (d : PosDyadic) : d.half.toCoeff = d.toCoeff.half :=
  PosDyadicCoeff.ext rfl rfl

theorem toCoeff_mul (a b : PosDyadic) : (a.mul b).toCoeff = a.toCoeff.mul b.toCoeff :=
  PosDyadicCoeff.ext rfl rfl

theorem toCoeff_le_one (d : PosDyadic) : d.toCoeff.le PosDyadicCoeff.one :=
  (PosDyadicCoeff.le_one_iff d.toCoeff).mpr ⟨Int.natCast_nonneg d.exp, d.le⟩

theorem ofCoeff?_eq_some_iff {c : PosDyadicCoeff} {d : PosDyadic} :
    ofCoeff? c = some d ↔ c = d.toCoeff := by
  unfold ofCoeff?
  constructor
  · intro h
    split at h
    · rename_i h0
      split at h
      · rename_i hle
        injection h with hEq
        subst hEq
        exact PosDyadicCoeff.ext rfl (Int.toNat_of_nonneg h0).symm
      · contradiction
    · contradiction
  · intro h
    subst h
    have h0 : 0 ≤ d.toCoeff.exp := Int.natCast_nonneg d.exp
    have hle : d.toCoeff.num ≤ 2 ^ d.toCoeff.exp.toNat := d.le
    simp only [h0, hle, ↓reduceIte, ↓reduceDIte]
    rfl

theorem ofCoeff?_toCoeff (d : PosDyadic) : ofCoeff? d.toCoeff = some d :=
  ofCoeff?_eq_some_iff.mpr rfl

theorem ofCoeff?_eq_none_iff {c : PosDyadicCoeff} :
    ofCoeff? c = none ↔ ¬ c.le PosDyadicCoeff.one := by
  rw [PosDyadicCoeff.le_one_iff]
  unfold ofCoeff?
  split
  · rename_i h0
    split
    · rename_i hle
      exact ⟨fun h => by contradiction, fun h => absurd ⟨h0, hle⟩ h⟩
    · rename_i hle
      exact ⟨fun _ ⟨_, h⟩ => hle h, fun _ => rfl⟩
  · rename_i h0
    exact ⟨fun _ ⟨h, _⟩ => h0 h, fun _ => rfl⟩

/-- Partial addition on `(0, 1]`: returns `some (a + b)` iff `a + b ≤ 1`. -/
def add? (a b : PosDyadic) : Option PosDyadic :=
  ofCoeff? (a.toCoeff.add b.toCoeff)

theorem add?_eq_some_iff {a b c : PosDyadic} :
    a.add? b = some c ↔ a.toCoeff.add b.toCoeff = c.toCoeff :=
  ofCoeff?_eq_some_iff

theorem add?_eq_none_iff {a b : PosDyadic} :
    a.add? b = none ↔ ¬ (a.toCoeff.add b.toCoeff).le PosDyadicCoeff.one :=
  ofCoeff?_eq_none_iff

theorem add?_comm (a b : PosDyadic) : a.add? b = b.add? a := by
  unfold add?
  rw [PosDyadicCoeff.add_comm]

private theorem add?_bind_left (a b c : PosDyadic) :
    (a.add? b >>= fun ab => ab.add? c) = ofCoeff? ((a.toCoeff.add b.toCoeff).add c.toCoeff) := by
  cases hab : a.add? b with
  | some ab =>
    have hc := add?_eq_some_iff.mp hab
    change ab.add? c = _
    unfold add?
    rw [hc]
  | none =>
    change none = _
    have hgt := add?_eq_none_iff.mp hab
    symm
    exact ofCoeff?_eq_none_iff.mpr fun hle =>
      hgt (PosDyadicCoeff.le_trans (PosDyadicCoeff.le_add_left _ _) hle)

private theorem add?_bind_right (a b c : PosDyadic) :
    (b.add? c >>= fun bc => a.add? bc) = ofCoeff? (a.toCoeff.add (b.toCoeff.add c.toCoeff)) := by
  cases hbc : b.add? c with
  | some bc =>
    have hc := add?_eq_some_iff.mp hbc
    change a.add? bc = _
    unfold add?
    rw [hc]
  | none =>
    change none = _
    have hgt := add?_eq_none_iff.mp hbc
    symm
    exact ofCoeff?_eq_none_iff.mpr fun hle =>
      hgt (PosDyadicCoeff.le_trans (PosDyadicCoeff.le_add_right _ _) hle)

theorem add?_assoc (a b c : PosDyadic) :
    (a.add? b >>= fun ab => ab.add? c) = (b.add? c >>= fun bc => a.add? bc) := by
  rw [add?_bind_left, add?_bind_right, PosDyadicCoeff.add_assoc]

theorem add?_cancel {a b c r : PosDyadic}
    (hac : a.add? c = some r) (hbc : b.add? c = some r) : a = b := by
  have h1 := add?_eq_some_iff.mp hac
  have h2 := add?_eq_some_iff.mp hbc
  exact toCoeff_inj (PosDyadicCoeff.add_cancel (h1.trans h2.symm))

theorem add?_ne_right (a b : PosDyadic) : a.add? b ≠ some b := by
  intro h
  have hc := add?_eq_some_iff.mp h
  have hle : (a.toCoeff.add b.toCoeff).le b.toCoeff := by
    rw [hc]; exact PosDyadicCoeff.le_refl _
  exact PosDyadicCoeff.not_add_le_right a.toCoeff b.toCoeff hle

theorem add?_ne_left (a b : PosDyadic) : a.add? b ≠ some a := by
  rw [add?_comm]; exact add?_ne_right b a

theorem split_add? (d : PosDyadic) : (d.split).1.add? (d.split).2 = some d := by
  unfold split add?
  rw [toCoeff_half, PosDyadicCoeff.half_add_half, ofCoeff?_toCoeff]

theorem one_exclusive (b : PosDyadic) : one.add? b = none :=
  add?_eq_none_iff.mpr (PosDyadicCoeff.not_add_le_left PosDyadicCoeff.one b.toCoeff)

theorem mul_one_left (a : PosDyadic) : one.mul a = a :=
  ext (Nat.one_mul a.num) (Nat.zero_add a.exp)

theorem mul_one_right (a : PosDyadic) : a.mul one = a :=
  ext (Nat.mul_one a.num) (Nat.add_zero a.exp)

theorem mul_comm (a b : PosDyadic) : a.mul b = b.mul a :=
  ext (Nat.mul_comm a.num b.num) (Nat.add_comm a.exp b.exp)

theorem mul_assoc (a b c : PosDyadic) : (a.mul b).mul c = a.mul (b.mul c) :=
  ext (Nat.mul_assoc a.num b.num c.num) (Nat.add_assoc a.exp b.exp c.exp)

theorem mul_split (a b : PosDyadic) :
    (a.mul b).split = (a.mul b.split.1, a.mul b.split.2) := by
  have h : (a.mul b).half = a.mul b.half := ext rfl (Nat.add_assoc a.exp b.exp 1)
  exact Prod.ext h h

theorem mul_add? (a : PosDyadic) {b c bc : PosDyadic} (h : b.add? c = some bc) :
    (a.mul b).add? (a.mul c) = some (a.mul bc) := by
  rw [add?_eq_some_iff] at h ⊢
  rw [toCoeff_mul, toCoeff_mul, toCoeff_mul, ← PosDyadicCoeff.mul_add, h]

/-- Positive subtraction on `PosDyadicCoeff`: `some c` iff `b < a` (with `b + c = a`). -/
def coeffSub? (a b : PosDyadicCoeff) : Option PosDyadicCoeff :=
  let E := max a.exp b.exp
  let na := a.scaleTo E
  let nb := b.scaleTo E
  if nb < na then some (PosDyadicCoeff.stripTwos (na - nb) E)
  else none

theorem coeffSub?_some_iff {a b c : PosDyadicCoeff} :
    coeffSub? a b = some c ↔ b.add c = a := by
  unfold coeffSub?
  let E := max a.exp b.exp
  have haE : a.exp ≤ E := Int.le_max_left a.exp b.exp
  have hbE : b.exp ≤ E := Int.le_max_right a.exp b.exp
  constructor
  · intro h
    dsimp only at h
    split at h
    · rename_i hlt
      injection h with hc; subst hc
      have hpos : 0 < a.scaleTo E - b.scaleTo E := Nat.sub_pos_of_lt hlt
      have hcE : (PosDyadicCoeff.stripTwos (a.scaleTo E - b.scaleTo E) E).exp ≤ E :=
        PosDyadicCoeff.stripTwos_exp_le _ E hpos
      have hbcE : (b.add (PosDyadicCoeff.stripTwos (a.scaleTo E - b.scaleTo E) E)).exp ≤ E :=
        Int.le_trans (PosDyadicCoeff.add_exp_le _ _) (Int.max_le.mpr ⟨hbE, hcE⟩)
      apply PosDyadicCoeff.eq_of_scaleTo_eq hbcE haE
      rw [PosDyadicCoeff.scaleTo_add _ _ hbE hcE,
          PosDyadicCoeff.scaleTo_stripTwos _ E E hpos (Int.le_refl E)]
      have hsub0 : (E - E).toNat = 0 := by rw [Int.sub_self]; rfl
      rw [hsub0, Nat.pow_zero, Nat.mul_one, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    · contradiction
  · intro hadd
    let E0 := max E c.exp
    have hE0 : E ≤ E0 := Int.le_max_left E c.exp
    have hc0 : c.exp ≤ E0 := Int.le_max_right E c.exp
    have ha0 : a.exp ≤ E0 := Int.le_trans haE hE0
    have hb0 : b.exp ≤ E0 := Int.le_trans hbE hE0
    have hsc : b.scaleTo E0 + c.scaleTo E0 = a.scaleTo E0 := by
      rw [← PosDyadicCoeff.scaleTo_add b c hb0 hc0, hadd]
    have hlt0 : b.scaleTo E0 < a.scaleTo E0 := by
      rw [← hsc]
      exact Nat.lt_add_of_pos_right (PosDyadicCoeff.scaleTo_pos c E0)
    rw [PosDyadicCoeff.scaleTo_shift b hbE hE0, PosDyadicCoeff.scaleTo_shift a haE hE0] at hlt0
    have hlt : b.scaleTo E < a.scaleTo E :=
      match Nat.lt_or_ge (b.scaleTo E) (a.scaleTo E) with
      | .inl h => h
      | .inr hge =>
        absurd (Nat.lt_of_lt_of_le hlt0 (Nat.mul_le_mul_right (2 ^ (E0 - E).toNat) hge)) (Nat.lt_irrefl _)
    dsimp only
    split
    · apply congrArg some
      have hpos : 0 < a.scaleTo E - b.scaleTo E := Nat.sub_pos_of_lt hlt
      have hc'E : (PosDyadicCoeff.stripTwos (a.scaleTo E - b.scaleTo E) E).exp ≤ E :=
        PosDyadicCoeff.stripTwos_exp_le _ E hpos
      have hbc'E : (b.add (PosDyadicCoeff.stripTwos (a.scaleTo E - b.scaleTo E) E)).exp ≤ E :=
        Int.le_trans (PosDyadicCoeff.add_exp_le _ _) (Int.max_le.mpr ⟨hbE, hc'E⟩)
      have hbc' : b.add (PosDyadicCoeff.stripTwos (a.scaleTo E - b.scaleTo E) E) = a := by
        apply PosDyadicCoeff.eq_of_scaleTo_eq hbc'E haE
        rw [PosDyadicCoeff.scaleTo_add _ _ hbE hc'E,
            PosDyadicCoeff.scaleTo_stripTwos _ E E hpos (Int.le_refl E)]
        have hsub0 : (E - E).toNat = 0 := by rw [Int.sub_self]; rfl
        rw [hsub0, Nat.pow_zero, Nat.mul_one, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hcomm : (PosDyadicCoeff.stripTwos (a.scaleTo E - b.scaleTo E) E).add b = c.add b := by
        rw [PosDyadicCoeff.add_comm _ b, PosDyadicCoeff.add_comm c b, hbc', hadd]
      exact PosDyadicCoeff.add_cancel hcomm
    · rename_i hnot
      exact absurd hlt hnot

/-- Positive subtraction `a - b`: returns `some c` iff `b < a` (with `b.add? c = some a`),
    and `none` iff `a ≤ b` (representing `0` / `Perm.empty` when `a = b`). -/
def sub? (a b : PosDyadic) : Option PosDyadic :=
  coeffSub? a.toCoeff b.toCoeff >>= ofCoeff?

theorem sub?_some_iff {a b c : PosDyadic} :
    a.sub? b = some c ↔ b.add? c = some a := by
  unfold sub?
  constructor
  · intro h
    obtain ⟨c0, hsub, hof⟩ := option_bind_some h
    have hc0 : c0 = c.toCoeff := ofCoeff?_eq_some_iff.mp hof
    subst hc0
    exact add?_eq_some_iff.mpr (coeffSub?_some_iff.mp hsub)
  · intro h
    have hadd := add?_eq_some_iff.mp h
    rw [coeffSub?_some_iff.mpr hadd]
    exact ofCoeff?_toCoeff c

theorem sub?_none_of_eq (a : PosDyadic) : a.sub? a = none := by
  cases h : a.sub? a with
  | none => rfl
  | some c => exact absurd (sub?_some_iff.mp h) (add?_ne_left a c)

theorem sub?_one_add? {d c : PosDyadic} (h : one.sub? d = some c) :
    d.add? c = some one :=
  sub?_some_iff.mp h

end PosDyadic

/-! ## 3. Canonical Sorted Linear Share Expressions (`ShareExpr`) -/

/-- Canonical non-empty sorted dyadic linear form `d0 + Σ c_i · v_i` (zero is unrepresentable). -/
structure ShareExpr where
  const    : Option PosDyadic
  terms    : List (Nat × PosDyadicCoeff)
  sorted   : terms.Pairwise (fun a b => a.1 < b.1)
  nonempty : const.isSome ∨ terms ≠ []
deriving Repr

instance : DecidableEq ShareExpr := fun a b =>
  match decEq a.const b.const, decEq a.terms b.terms with
  | isTrue h1, isTrue h2 =>
    isTrue (by cases a; cases b; dsimp only at h1 h2; subst h1; subst h2; rfl)
  | isFalse h1, _ => isFalse (fun h => h1 (congrArg ShareExpr.const h))
  | _, isFalse h2 => isFalse (fun h => h2 (congrArg ShareExpr.terms h))

namespace ShareExpr

theorem ext {a b : ShareExpr} (hc : a.const = b.const) (ht : a.terms = b.terms) : a = b := by
  cases a; cases b
  dsimp only at hc ht
  subst hc; subst ht; rfl

def constExpr (d : PosDyadic) : ShareExpr :=
  ⟨some d, [], .nil, Or.inl rfl⟩

def one : ShareExpr := constExpr .one

/-- Canonical constant `1/2` share expression (`ShareExpr.constExpr PosDyadic.halfOne`). -/
def half : ShareExpr := constExpr PosDyadic.halfOne

def varExpr (v : Nat) : ShareExpr :=
  ⟨none, [(v, PosDyadicCoeff.one)], pairwise_singleton' _, Or.inr (fun h => nomatch h)⟩

/-- Total commutative monoid addition on `Option PosDyadicCoeff` (`none` = 0). -/
def addOptCoeff : Option PosDyadicCoeff → Option PosDyadicCoeff → Option PosDyadicCoeff
  | none, y => y
  | x, none => x
  | some x, some y => some (x.add y)

theorem addOptCoeff_none_right (x : Option PosDyadicCoeff) : addOptCoeff x none = x := by
  cases x <;> rfl

theorem addOptCoeff_comm (x y : Option PosDyadicCoeff) : addOptCoeff x y = addOptCoeff y x := by
  cases x <;> cases y <;> first | rfl | exact congrArg some (PosDyadicCoeff.add_comm _ _)

theorem addOptCoeff_assoc (x y z : Option PosDyadicCoeff) :
    addOptCoeff (addOptCoeff x y) z = addOptCoeff x (addOptCoeff y z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg some (PosDyadicCoeff.add_assoc _ _ _)

theorem addOptCoeff_map_mul (c : PosDyadicCoeff) (x y : Option PosDyadicCoeff) :
    (addOptCoeff x y).map c.mul = addOptCoeff (x.map c.mul) (y.map c.mul) := by
  cases x <;> cases y <;> first | rfl | exact congrArg some (PosDyadicCoeff.mul_add c _ _)

def evalTerms (ts : List (Nat × PosDyadicCoeff)) (env : Nat → PosDyadic) : Option PosDyadicCoeff :=
  match ts with
  | [] => none
  | (v, c) :: rest => addOptCoeff (some (c.mul (env v).toCoeff)) (evalTerms rest env)

def evalOptCoeff (e : ShareExpr) (env : Nat → PosDyadic) : Option PosDyadicCoeff :=
  addOptCoeff (e.const.map PosDyadic.toCoeff) (evalTerms e.terms env)

theorem evalTerms_isSome_of_ne_nil {ts : List (Nat × PosDyadicCoeff)} (hne : ts ≠ [])
    (env : Nat → PosDyadic) : ∃ x, evalTerms ts env = some x := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons p rest =>
    cases h : evalTerms rest env with
    | none => exact ⟨p.2.mul (env p.1).toCoeff, by unfold evalTerms; rw [h]; rfl⟩
    | some y => exact ⟨(p.2.mul (env p.1).toCoeff).add y, by unfold evalTerms; rw [h]; rfl⟩

theorem evalOptCoeff_isSome (e : ShareExpr) (env : Nat → PosDyadic) :
    ∃ x, e.evalOptCoeff env = some x := by
  unfold evalOptCoeff
  cases e.nonempty with
  | inl hconst =>
    cases hc : e.const with
    | none => rw [hc] at hconst; contradiction
    | some d =>
      cases ht : evalTerms e.terms env with
      | none => exact ⟨d.toCoeff, rfl⟩
      | some y => exact ⟨d.toCoeff.add y, rfl⟩
  | inr hterms =>
    obtain ⟨y, hy⟩ := evalTerms_isSome_of_ne_nil hterms env
    rw [hy]
    cases e.const with
    | none => exact ⟨y, rfl⟩
    | some d => exact ⟨d.toCoeff.add y, rfl⟩

/-- Evaluate a `ShareExpr` under an assignment `env : Nat → PosDyadic`, returning `none` if `> 1`. -/
def eval (e : ShareExpr) (env : Nat → PosDyadic) : Option PosDyadic :=
  e.evalOptCoeff env >>= PosDyadic.ofCoeff?

theorem eval_constExpr (d : PosDyadic) (env : Nat → PosDyadic) :
    (constExpr d).eval env = some d :=
  PosDyadic.ofCoeff?_toCoeff d

theorem eval_varExpr (v : Nat) (env : Nat → PosDyadic) :
    (varExpr v).eval env = some (env v) := by
  unfold eval evalOptCoeff varExpr evalTerms addOptCoeff
  dsimp only
  rw [PosDyadicCoeff.mul_one_left]
  exact PosDyadic.ofCoeff?_toCoeff (env v)

/-- Purely structural helper for merging two strictly sorted positive-coefficient term lists. -/
def mergeTermsAux (rec1 : List (Nat × PosDyadicCoeff) → List (Nat × PosDyadicCoeff))
    (v1 : Nat) (c1 : PosDyadicCoeff) (t1 : List (Nat × PosDyadicCoeff)) :
    List (Nat × PosDyadicCoeff) → List (Nat × PosDyadicCoeff)
  | [] => (v1, c1) :: t1
  | (v2, c2) :: t2 =>
    if v1 < v2 then (v1, c1) :: rec1 ((v2, c2) :: t2)
    else if v2 < v1 then (v2, c2) :: mergeTermsAux rec1 v1 c1 t1 t2
    else (v1, c1.add c2) :: rec1 t2

def mergeTerms : List (Nat × PosDyadicCoeff) → List (Nat × PosDyadicCoeff) → List (Nat × PosDyadicCoeff)
  | [], l2 => l2
  | (v1, c1) :: t1, l2 => mergeTermsAux (mergeTerms t1) v1 c1 t1 l2

theorem mergeTerms_nil_right (l1 : List (Nat × PosDyadicCoeff)) : mergeTerms l1 [] = l1 := by
  cases l1 <;> rfl

theorem mergeTerms_mem_fst (l1 l2 : List (Nat × PosDyadicCoeff)) :
    ∀ p ∈ mergeTerms l1 l2, (∃ c, (p.1, c) ∈ l1) ∨ (∃ c, (p.1, c) ∈ l2) := by
  induction l1 generalizing l2 with
  | nil => exact fun p hp => Or.inr ⟨p.2, hp⟩
  | cons a t1 ih1 =>
    rcases a with ⟨v1, c1⟩
    induction l2 with
    | nil => exact fun p hp => Or.inl ⟨p.2, hp⟩
    | cons b t2 ih2 =>
      rcases b with ⟨v2, c2⟩
      intro p hp
      change p ∈ mergeTermsAux (mergeTerms t1) v1 c1 t1 ((v2, c2) :: t2) at hp
      unfold mergeTermsAux at hp
      split at hp
      · cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact Or.inl ⟨c1, List.mem_cons_self⟩
        | inr hmem =>
          rcases ih1 ((v2, c2) :: t2) p hmem with ⟨c, hc⟩ | h
          · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc⟩
          · exact Or.inr h
      · split at hp
        · cases List.mem_cons.mp hp with
          | inl heq => subst heq; exact Or.inr ⟨c2, List.mem_cons_self⟩
          | inr hmem =>
            rcases ih2 p hmem with h | ⟨c, hc⟩
            · exact Or.inl h
            · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc⟩
        · cases List.mem_cons.mp hp with
          | inl heq => subst heq; exact Or.inl ⟨c1, List.mem_cons_self⟩
          | inr hmem =>
            rcases ih1 t2 p hmem with ⟨c, hc⟩ | ⟨c, hc⟩
            · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc⟩
            · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc⟩

theorem mergeTerms_sorted {l1 l2 : List (Nat × PosDyadicCoeff)}
    (h1 : l1.Pairwise (fun a b => a.1 < b.1))
    (h2 : l2.Pairwise (fun a b => a.1 < b.1)) :
    (mergeTerms l1 l2).Pairwise (fun a b => a.1 < b.1) := by
  induction l1 generalizing l2 with
  | nil => exact h2
  | cons a t1 ih1 =>
    rcases a with ⟨v1, c1⟩
    obtain ⟨ht1_lt, ht1⟩ := List.pairwise_cons.mp h1
    induction l2 with
    | nil => exact h1
    | cons b t2 ih2 =>
      rcases b with ⟨v2, c2⟩
      obtain ⟨ht2_lt, ht2⟩ := List.pairwise_cons.mp h2
      change (mergeTermsAux (mergeTerms t1) v1 c1 t1 ((v2, c2) :: t2)).Pairwise _
      unfold mergeTermsAux
      split
      · rename_i hlt
        apply List.pairwise_cons.mpr
        refine ⟨fun p hp => ?_, ih1 ht1 h2⟩
        rcases mergeTerms_mem_fst t1 ((v2, c2) :: t2) p hp with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact ht1_lt (p.1, c) hc
        · cases List.mem_cons.mp hc with
          | inl heq => exact (congrArg Prod.fst heq).symm ▸ hlt
          | inr hmem => exact Nat.lt_trans hlt (ht2_lt (p.1, c) hmem)
      · split
        · rename_i _ hgt
          apply List.pairwise_cons.mpr
          refine ⟨fun p hp => ?_, ih2 ht2⟩
          rcases mergeTerms_mem_fst ((v1, c1) :: t1) t2 p hp with ⟨c, hc⟩ | ⟨c, hc⟩
          · cases List.mem_cons.mp hc with
            | inl heq => exact (congrArg Prod.fst heq).symm ▸ hgt
            | inr hmem => exact Nat.lt_trans hgt (ht1_lt (p.1, c) hmem)
          · exact ht2_lt (p.1, c) hc
        · rename_i hn1 hn2
          have hv : v1 = v2 := nat_eq_of_not_lt hn1 hn2
          apply List.pairwise_cons.mpr
          refine ⟨fun p hp => ?_, ih1 ht1 ht2⟩
          rcases mergeTerms_mem_fst t1 t2 p hp with ⟨c, hc⟩ | ⟨c, hc⟩
          · exact ht1_lt (p.1, c) hc
          · exact hv.symm ▸ ht2_lt (p.1, c) hc

theorem mergeTerms_ne_nil {l1 l2 : List (Nat × PosDyadicCoeff)} (h : l1 ≠ [] ∨ l2 ≠ []) :
    mergeTerms l1 l2 ≠ [] := by
  cases l1 with
  | nil =>
    cases l2 with
    | nil => cases h with | inl h1 => exact absurd rfl h1 | inr h2 => exact absurd rfl h2
    | cons _ _ => intro hc; contradiction
  | cons a t1 =>
    rcases a with ⟨v1, c1⟩
    cases l2 with
    | nil => intro hc; contradiction
    | cons b t2 =>
      rcases b with ⟨v2, c2⟩
      change mergeTermsAux (mergeTerms t1) v1 c1 t1 ((v2, c2) :: t2) ≠ []
      unfold mergeTermsAux
      split
      · intro hc; contradiction
      · split <;> (intro hc; contradiction)

theorem mergeTerms_comm (l1 l2 : List (Nat × PosDyadicCoeff)) :
    mergeTerms l1 l2 = mergeTerms l2 l1 := by
  induction l1 generalizing l2 with
  | nil => exact (mergeTerms_nil_right l2).symm
  | cons a t1 ih1 =>
    rcases a with ⟨v1, c1⟩
    induction l2 with
    | nil => rfl
    | cons b t2 ih2 =>
      rcases b with ⟨v2, c2⟩
      change mergeTermsAux (mergeTerms t1) v1 c1 t1 ((v2, c2) :: t2) =
             mergeTermsAux (mergeTerms t2) v2 c2 t2 ((v1, c1) :: t1)
      unfold mergeTermsAux
      by_cases h1 : v1 < v2
      · have h2 : ¬ v2 < v1 := fun h => Nat.lt_irrefl v1 (Nat.lt_trans h1 h)
        simp only [h1, h2, ↓reduceIte]
        exact congrArg ((v1, c1) :: ·) (ih1 ((v2, c2) :: t2))
      · by_cases h2 : v2 < v1
        · simp only [h1, h2, ↓reduceIte]
          exact congrArg ((v2, c2) :: ·) ih2
        · have hv : v1 = v2 := nat_eq_of_not_lt h1 h2
          subst hv
          simp only [h1, ↓reduceIte, PosDyadicCoeff.add_comm c1 c2]
          exact congrArg ((v1, c2.add c1) :: ·) (ih1 t2)

theorem evalTerms_mergeTerms (l1 l2 : List (Nat × PosDyadicCoeff)) (env : Nat → PosDyadic) :
    evalTerms (mergeTerms l1 l2) env = addOptCoeff (evalTerms l1 env) (evalTerms l2 env) := by
  induction l1 generalizing l2 with
  | nil => rfl
  | cons a t1 ih1 =>
    rcases a with ⟨v1, c1⟩
    induction l2 with
    | nil => exact (addOptCoeff_none_right _).symm
    | cons b t2 ih2 =>
      rcases b with ⟨v2, c2⟩
      change evalTerms (mergeTermsAux (mergeTerms t1) v1 c1 t1 ((v2, c2) :: t2)) env = _
      unfold mergeTermsAux
      split
      · change addOptCoeff (some (c1.mul (env v1).toCoeff)) (evalTerms (mergeTerms t1 ((v2, c2) :: t2)) env) = _
        rw [ih1 ((v2, c2) :: t2), ← addOptCoeff_assoc]
        rfl
      · split
        · change addOptCoeff (some (c2.mul (env v2).toCoeff)) (evalTerms (mergeTerms ((v1, c1) :: t1) t2) env) = _
          rw [ih2, addOptCoeff_comm (some (c2.mul (env v2).toCoeff)),
              addOptCoeff_assoc, addOptCoeff_comm (evalTerms t2 env)]
          rfl
        · rename_i hn1 hn2
          have hv : v1 = v2 := nat_eq_of_not_lt hn1 hn2
          subst hv
          change addOptCoeff (some ((c1.add c2).mul (env v1).toCoeff)) (evalTerms (mergeTerms t1 t2) env) = _
          rw [ih1 t2, PosDyadicCoeff.add_mul]
          change addOptCoeff (addOptCoeff (some (c1.mul (env v1).toCoeff)) (some (c2.mul (env v1).toCoeff)))
                             (addOptCoeff (evalTerms t1 env) (evalTerms t2 env)) =
                 addOptCoeff (addOptCoeff (some (c1.mul (env v1).toCoeff)) (evalTerms t1 env))
                             (addOptCoeff (some (c2.mul (env v1).toCoeff)) (evalTerms t2 env))
          rw [addOptCoeff_assoc, ← addOptCoeff_assoc (some (c2.mul (env v1).toCoeff)),
              addOptCoeff_comm (some (c2.mul (env v1).toCoeff)) (evalTerms t1 env),
              addOptCoeff_assoc, ← addOptCoeff_assoc]

def addConst? : Option PosDyadic → Option PosDyadic → Option (Option PosDyadic)
  | none, y => some y
  | x, none => some x
  | some x, some y => (x.add? y).map some

/-- Partial addition of two canonical `ShareExpr`s; returns `none` if the constant sum exceeds `1`. -/
def add? (a b : ShareExpr) : Option ShareExpr :=
  match h : addConst? a.const b.const with
  | none => none
  | some c =>
    some ⟨c, mergeTerms a.terms b.terms,
          mergeTerms_sorted a.sorted b.sorted, by
            cases a.nonempty with
            | inl ha =>
              cases ha' : a.const with
              | none => rw [ha'] at ha; contradiction
              | some da =>
                cases hb' : b.const with
                | none =>
                  rw [ha', hb'] at h
                  injection h with hc
                  subst hc; exact Or.inl rfl
                | some db =>
                  rw [ha', hb'] at h
                  unfold addConst? at h; dsimp only at h
                  cases hadd : da.add? db with
                  | none => rw [hadd] at h; contradiction
                  | some dab =>
                    rw [hadd] at h
                    injection h with hc
                    subst hc; exact Or.inl rfl
            | inr hat => exact Or.inr (mergeTerms_ne_nil (Or.inl hat))⟩

theorem add?_comm (a b : ShareExpr) : a.add? b = b.add? a := by
  have hconst : addConst? a.const b.const = addConst? b.const a.const := by
    cases a.const <;> cases b.const <;> first | rfl | exact congrArg (Option.map some) (PosDyadic.add?_comm _ _)
  unfold add?
  split
  · rename_i h1
    split
    · rfl
    · rename_i c2 h2; rw [hconst, h2] at h1; contradiction
  · rename_i c1 h1
    split
    · rename_i h2; rw [hconst, h2] at h1; contradiction
    · rename_i c2 h2
      rw [hconst, h2] at h1
      injection h1 with hceq
      subst hceq
      exact congrArg some (ext rfl (mergeTerms_comm a.terms b.terms))

theorem evalOptCoeff_add? {a b ab : ShareExpr} (h : a.add? b = some ab) (env : Nat → PosDyadic) :
    ab.evalOptCoeff env = addOptCoeff (a.evalOptCoeff env) (b.evalOptCoeff env) := by
  unfold add? at h
  split at h
  · contradiction
  · rename_i c hc
    injection h with hab
    subst hab
    have hcm : c.map PosDyadic.toCoeff =
        addOptCoeff (a.const.map PosDyadic.toCoeff) (b.const.map PosDyadic.toCoeff) := by
      cases ha : a.const with
      | none =>
        rw [ha] at hc
        cases hb : b.const with
        | none => rw [hb] at hc; injection hc with h'; subst h'; rfl
        | some db => rw [hb] at hc; injection hc with h'; subst h'; rfl
      | some da =>
        rw [ha] at hc
        cases hb : b.const with
        | none => rw [hb] at hc; injection hc with h'; subst h'; rfl
        | some db =>
          rw [hb] at hc
          unfold addConst? at hc; dsimp only at hc
          cases hadd : da.add? db with
          | none => rw [hadd] at hc; contradiction
          | some dab =>
            rw [hadd] at hc
            injection hc with h'; subst h'
            exact congrArg some (PosDyadic.add?_eq_some_iff.mp hadd).symm
    unfold evalOptCoeff
    dsimp only
    rw [hcm, evalTerms_mergeTerms]
    rw [addOptCoeff_assoc, ← addOptCoeff_assoc (b.const.map PosDyadic.toCoeff),
        addOptCoeff_comm (b.const.map PosDyadic.toCoeff) (evalTerms a.terms env),
        addOptCoeff_assoc, ← addOptCoeff_assoc]

theorem eval_add? {a b ab : ShareExpr} (h : a.add? b = some ab) (env : Nat → PosDyadic) :
    ab.eval env = (a.eval env >>= fun da => b.eval env >>= fun db => da.add? db) := by
  obtain ⟨xa, hxa⟩ := a.evalOptCoeff_isSome env
  obtain ⟨xb, hxb⟩ := b.evalOptCoeff_isSome env
  have hxab : ab.evalOptCoeff env = some (xa.add xb) := by
    rw [evalOptCoeff_add? h env, hxa, hxb]; rfl
  unfold eval
  rw [hxab, hxa, hxb]
  change PosDyadic.ofCoeff? (xa.add xb) = (PosDyadic.ofCoeff? xa >>= fun da => PosDyadic.ofCoeff? xb >>= fun db => da.add? db)
  cases ha : PosDyadic.ofCoeff? xa with
  | none =>
    have hgt := PosDyadic.ofCoeff?_eq_none_iff.mp ha
    exact PosDyadic.ofCoeff?_eq_none_iff.mpr fun hle =>
      hgt (PosDyadicCoeff.le_trans (PosDyadicCoeff.le_add_left xa xb) hle)
  | some da =>
    have hda := PosDyadic.ofCoeff?_eq_some_iff.mp ha
    cases hb : PosDyadic.ofCoeff? xb with
    | none =>
      have hgt := PosDyadic.ofCoeff?_eq_none_iff.mp hb
      exact PosDyadic.ofCoeff?_eq_none_iff.mpr fun hle =>
        hgt (PosDyadicCoeff.le_trans (PosDyadicCoeff.le_add_right xa xb) hle)
    | some db =>
      have hdb := PosDyadic.ofCoeff?_eq_some_iff.mp hb
      change PosDyadic.ofCoeff? (xa.add xb) = da.add? db
      unfold PosDyadic.add?
      rw [hda, hdb]

theorem eval_add?_bind (a b : ShareExpr) (env : Nat → PosDyadic) :
    (a.add? b >>= fun ab => ab.eval env) =
      (a.eval env >>= fun da => b.eval env >>= fun db => da.add? db) := by
  cases hab : a.add? b with
  | some ab => exact eval_add? hab env
  | none =>
    change none = _
    unfold add? at hab
    split at hab
    · rename_i hconst
      cases ha : a.const with
      | none => rw [ha] at hconst; contradiction
      | some ca =>
        cases hb : b.const with
        | none => rw [ha, hb] at hconst; contradiction
        | some cb =>
          rw [ha, hb] at hconst
          unfold addConst? at hconst; dsimp only at hconst
          cases hcc : ca.add? cb with
          | some cab => rw [hcc] at hconst; contradiction
          | none =>
            have hgt := PosDyadic.add?_eq_none_iff.mp hcc
            obtain ⟨xa, hxa⟩ := a.evalOptCoeff_isSome env
            obtain ⟨xb, hxb⟩ := b.evalOptCoeff_isSome env
            have hca_le : ca.toCoeff.le xa := by
              unfold evalOptCoeff at hxa; rw [ha] at hxa
              cases ht : evalTerms a.terms env with
              | none =>
                rw [ht] at hxa; injection hxa with hx; subst hx; exact PosDyadicCoeff.le_refl _
              | some y =>
                rw [ht] at hxa; injection hxa with hx; subst hx; exact PosDyadicCoeff.le_add_left _ _
            have hcb_le : cb.toCoeff.le xb := by
              unfold evalOptCoeff at hxb; rw [hb] at hxb
              cases ht : evalTerms b.terms env with
              | none =>
                rw [ht] at hxb; injection hxb with hx; subst hx; exact PosDyadicCoeff.le_refl _
              | some y =>
                rw [ht] at hxb; injection hxb with hx; subst hx; exact PosDyadicCoeff.le_add_left _ _
            unfold eval
            rw [hxa, hxb]
            change none = (PosDyadic.ofCoeff? xa >>= fun da => PosDyadic.ofCoeff? xb >>= fun db => da.add? db)
            cases hoa : PosDyadic.ofCoeff? xa with
            | none => rfl
            | some da =>
              cases hob : PosDyadic.ofCoeff? xb with
              | none => rfl
              | some db =>
                change none = da.add? db
                have hda := PosDyadic.ofCoeff?_eq_some_iff.mp hoa
                have hdb := PosDyadic.ofCoeff?_eq_some_iff.mp hob
                symm
                apply PosDyadic.add?_eq_none_iff.mpr
                intro hle
                rw [← hda, ← hdb] at hle
                exact hgt (PosDyadicCoeff.le_trans (PosDyadicCoeff.le_add_le_add hca_le hcb_le) hle)
    · contradiction

def scaleTerms (c : PosDyadicCoeff) (ts : List (Nat × PosDyadicCoeff)) : List (Nat × PosDyadicCoeff) :=
  ts.map fun (v, k) => (v, c.mul k)

theorem scaleTerms_sorted (c : PosDyadicCoeff) {ts : List (Nat × PosDyadicCoeff)}
    (hs : ts.Pairwise (fun a b => a.1 < b.1)) :
    (scaleTerms c ts).Pairwise (fun a b => a.1 < b.1) := by
  induction ts with
  | nil => exact .nil
  | cons p rest ih =>
    obtain ⟨hlt, hrest⟩ := List.pairwise_cons.mp hs
    apply List.pairwise_cons.mpr
    refine ⟨fun q hq => ?_, ih hrest⟩
    obtain ⟨r, hr, hfr⟩ := mem_map_elim hq
    subst hfr
    exact hlt r hr

theorem evalTerms_scaleTerms (c : PosDyadicCoeff) (ts : List (Nat × PosDyadicCoeff))
    (env : Nat → PosDyadic) :
    evalTerms (scaleTerms c ts) env = (evalTerms ts env).map c.mul := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    change addOptCoeff (some ((c.mul p.2).mul (env p.1).toCoeff)) (evalTerms (scaleTerms c rest) env) =
      (addOptCoeff (some (p.2.mul (env p.1).toCoeff)) (evalTerms rest env)).map c.mul
    rw [ih, addOptCoeff_map_mul, PosDyadicCoeff.mul_assoc]
    rfl

/-- Scale a `ShareExpr` by a positive dyadic share `d ∈ (0, 1]`. Always total. -/
def scale (d : PosDyadic) (e : ShareExpr) : ShareExpr :=
  ⟨e.const.map d.mul, scaleTerms d.toCoeff e.terms,
   scaleTerms_sorted d.toCoeff e.sorted, by
     cases e.nonempty with
     | inl hc =>
       cases h : e.const with
       | none => rw [h] at hc; contradiction
       | some _ => exact Or.inl rfl
     | inr ht =>
       exact Or.inr fun hm => ht (by
         cases h : e.terms with
         | nil => rfl
         | cons _ _ => rw [h] at hm; contradiction)⟩

theorem evalOptCoeff_scale (d : PosDyadic) (e : ShareExpr) (env : Nat → PosDyadic) :
    (e.scale d).evalOptCoeff env = (e.evalOptCoeff env).map d.toCoeff.mul := by
  unfold scale evalOptCoeff
  dsimp only
  rw [evalTerms_scaleTerms, addOptCoeff_map_mul]
  cases e.const with
  | none => rfl
  | some c =>
    change addOptCoeff (some (d.mul c).toCoeff) _ = addOptCoeff (some (d.toCoeff.mul c.toCoeff)) _
    rw [PosDyadic.toCoeff_mul]

theorem eval_scale (d : PosDyadic) (e : ShareExpr) (env : Nat → PosDyadic)
    {v : PosDyadic} (h : e.eval env = some v) :
    (e.scale d).eval env = some (d.mul v) := by
  obtain ⟨x, hx⟩ := e.evalOptCoeff_isSome env
  unfold eval at h ⊢
  rw [hx] at h
  have hxv := PosDyadic.ofCoeff?_eq_some_iff.mp h
  rw [evalOptCoeff_scale, hx, hxv]
  change PosDyadic.ofCoeff? (d.toCoeff.mul v.toCoeff) = some (d.mul v)
  rw [← PosDyadic.toCoeff_mul, PosDyadic.ofCoeff?_toCoeff]

def scaleConst? (c : PosDyadicCoeff) : Option PosDyadic → Option (Option PosDyadic)
  | none => some none
  | some d => (PosDyadic.ofCoeff? (c.mul d.toCoeff)).map some

def scaleCoeff? (c : PosDyadicCoeff) (e : ShareExpr) : Option ShareExpr :=
  match h : scaleConst? c e.const with
  | none => none
  | some c' =>
    some ⟨c', scaleTerms c e.terms, scaleTerms_sorted c e.sorted, by
      cases e.nonempty with
      | inl hc =>
        cases hec : e.const with
        | none => rw [hec] at hc; contradiction
        | some d =>
          rw [hec] at h
          unfold scaleConst? at h; dsimp only at h
          cases hm : PosDyadic.ofCoeff? (c.mul d.toCoeff) with
          | none => rw [hm] at h; contradiction
          | some d' =>
            rw [hm] at h
            injection h with h'
            subst h'; exact Or.inl rfl
      | inr ht =>
        exact Or.inr fun hm => ht (by
          cases h' : e.terms with
          | nil => rfl
          | cons _ _ => rw [h'] at hm; contradiction)⟩

theorem evalOptCoeff_scaleCoeff? {c : PosDyadicCoeff} {e e' : ShareExpr}
    (h : scaleCoeff? c e = some e') (env : Nat → PosDyadic) :
    e'.evalOptCoeff env = (e.evalOptCoeff env).map c.mul := by
  unfold scaleCoeff? at h
  split at h
  · contradiction
  · rename_i c' hc
    injection h with he'
    subst he'
    unfold evalOptCoeff
    dsimp only
    rw [evalTerms_scaleTerms, addOptCoeff_map_mul]
    cases hec : e.const with
    | none => rw [hec] at hc; injection hc with h'; subst h'; rfl
    | some d =>
      rw [hec] at hc
      unfold scaleConst? at hc; dsimp only at hc
      cases hm : PosDyadic.ofCoeff? (c.mul d.toCoeff) with
      | none => rw [hm] at hc; contradiction
      | some d' =>
        rw [hm] at hc
        injection hc with h'
        subst h'
        have hd' := (PosDyadic.ofCoeff?_eq_some_iff.mp hm).symm
        change addOptCoeff (some d'.toCoeff) _ = addOptCoeff (some (c.mul d.toCoeff)) _
        rw [hd']

def substTerms (σ : Nat → ShareExpr) : List (Nat × PosDyadicCoeff) → Option (Option ShareExpr)
  | [] => some none
  | (v, c) :: rest =>
    match scaleCoeff? c (σ v) with
    | none => none
    | some scaled =>
      match substTerms σ rest with
      | none => none
      | some none => some (some scaled)
      | some (some r) => (scaled.add? r).map some

/-- Substitute share variables according to `σ : Nat → ShareExpr`; returns `none` if any
    constant term overflows `1`. -/
def subst (σ : Nat → ShareExpr) (e : ShareExpr) : Option ShareExpr :=
  match e.const with
  | none => substTerms σ e.terms >>= id
  | some d =>
    match substTerms σ e.terms with
    | none => none
    | some none => some (constExpr d)
    | some (some r) => (constExpr d).add? r

/-- Whether share variable `s` occurs in `e`. -/
def mentions (s : Nat) (e : ShareExpr) : Bool :=
  e.terms.any (fun p => decide (p.1 = s))

/-- Whether every share variable occurring in `e` belongs to `allowed`. -/
def varsIn (allowed : List Nat) (e : ShareExpr) : Bool :=
  e.terms.all (fun p => allowed.any (fun s => decide (p.1 = s)))

private theorem mem_of_any_decide_eq {l : List Nat} {x : Nat}
    (h : l.any (fun s => decide (x = s)) = true) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    unfold List.any at h
    cases (Bool.or_eq_true _ _).mp h with
    | inl ha =>
      have heq : x = a := of_decide_eq_true ha
      subst heq; exact List.mem_cons_self
    | inr hr => exact List.mem_cons_of_mem a (ih hr)

private theorem terms_mem_of_all_any {allowed : List Nat}
    {ts : List (Nat × PosDyadicCoeff)} {v : Nat}
    (hall : ts.all (fun p => allowed.any (fun s => decide (p.1 = s))) = true)
    (hany : ts.any (fun p => decide (p.1 = v)) = true) : v ∈ allowed := by
  induction ts with
  | nil => cases hany
  | cons p rest ih =>
    unfold List.all at hall
    have ⟨hp, hrest⟩ := (Bool.and_eq_true _ _).mp hall
    unfold List.any at hany
    cases (Bool.or_eq_true _ _).mp hany with
    | inl heq =>
      have hv : p.1 = v := of_decide_eq_true heq
      subst hv; exact mem_of_any_decide_eq hp
    | inr htail => exact ih hrest htail

theorem mem_of_varsIn {allowed : List Nat} {e : ShareExpr} {v : Nat}
    (h : e.varsIn allowed = true) (hm : e.mentions v = true) : v ∈ allowed :=
  terms_mem_of_all_any h hm

private theorem evalTerms_congr {ts : List (Nat × PosDyadicCoeff)} {env1 env2 : Nat → PosDyadic}
    (h : ∀ v, ts.any (fun p => decide (p.1 = v)) = true → env1 v = env2 v) :
    evalTerms ts env1 = evalTerms ts env2 := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    have hv : env1 v = env2 v := h v (by unfold List.any; simp only [decide_true, Bool.true_or])
    have hrest : ∀ u, rest.any (fun q => decide (q.1 = u)) = true → env1 u = env2 u := by
      intro u hu
      exact h u (by unfold List.any; rw [hu, Bool.or_true])
    unfold evalTerms
    rw [hv, ih hrest]

theorem eval_congr {e : ShareExpr} {env1 env2 : Nat → PosDyadic}
    (h : ∀ v, e.mentions v = true → env1 v = env2 v) :
    e.eval env1 = e.eval env2 := by
  unfold eval evalOptCoeff
  rw [evalTerms_congr h]

private theorem evalOptCoeff_substTerms_of_mentions {σ : Nat → ShareExpr}
    {ts : List (Nat × PosDyadicCoeff)} {res : Option ShareExpr}
    (hs : substTerms σ ts = some res)
    {env env' : Nat → PosDyadic}
    (hσ : ∀ v, ts.any (fun p => decide (p.1 = v)) = true → (σ v).eval env = some (env' v)) :
    (res >>= fun r => r.evalOptCoeff env) = evalTerms ts env' := by
  induction ts generalizing res with
  | nil =>
    injection hs with hres
    subst hres; rfl
  | cons p rest ih =>
    obtain ⟨v, c⟩ := p
    unfold substTerms at hs
    cases hsc : scaleCoeff? c (σ v) with
    | none => rw [hsc] at hs; contradiction
    | some scaled =>
      rw [hsc] at hs
      cases hrr : substTerms σ rest with
      | none => rw [hrr] at hs; contradiction
      | some restRes =>
        rw [hrr] at hs
        have hσv_eval : (σ v).eval env = some (env' v) :=
          hσ v (by unfold List.any; simp only [decide_true, Bool.true_or])
        have hσRest : ∀ u, rest.any (fun q => decide (q.1 = u)) = true → (σ u).eval env = some (env' u) := by
          intro u hu
          exact hσ u (by unfold List.any; rw [hu, Bool.or_true])
        have hσv : (σ v).evalOptCoeff env = some (env' v).toCoeff := by
          obtain ⟨x, hx⟩ := (σ v).evalOptCoeff_isSome env
          unfold eval at hσv_eval
          rw [hx] at hσv_eval
          rw [hx, PosDyadic.ofCoeff?_eq_some_iff.mp hσv_eval]
        have hscaled : scaled.evalOptCoeff env = some (c.mul (env' v).toCoeff) := by
          rw [evalOptCoeff_scaleCoeff? hsc env, hσv]; rfl
        cases restRes with
        | none =>
          injection hs with hres
          subst hres
          have hrest := ih hrr hσRest
          change none = evalTerms rest env' at hrest
          change scaled.evalOptCoeff env = addOptCoeff (some (c.mul (env' v).toCoeff)) (evalTerms rest env')
          rw [← hrest, hscaled]
          rfl
        | some r =>
          dsimp only at hs
          cases hadd : scaled.add? r with
          | none => rw [hadd] at hs; contradiction
          | some sr =>
            rw [hadd] at hs
            injection hs with hres
            subst hres
            have hrest := ih hrr hσRest
            change r.evalOptCoeff env = evalTerms rest env' at hrest
            change sr.evalOptCoeff env = addOptCoeff (some (c.mul (env' v).toCoeff)) (evalTerms rest env')
            rw [evalOptCoeff_add? hadd env, hscaled, hrest]

theorem eval_subst_of_mentions {σ : Nat → ShareExpr} {e e' : ShareExpr}
    {env env' : Nat → PosDyadic}
    (hσ : ∀ v, e.mentions v = true → (σ v).eval env = some (env' v))
    (hs : e.subst σ = some e') :
    e'.eval env = e.eval env' := by
  unfold subst at hs
  cases hc : e.const with
  | none =>
    rw [hc] at hs
    cases hst : substTerms σ e.terms with
    | none => rw [hst] at hs; contradiction
    | some opt =>
      rw [hst] at hs
      change opt = some e' at hs
      subst hs
      have hts := evalOptCoeff_substTerms_of_mentions hst hσ
      change e'.evalOptCoeff env = evalTerms e.terms env' at hts
      unfold eval
      rw [hts]
      unfold evalOptCoeff
      rw [hc]
      rfl
  | some d =>
    rw [hc] at hs
    cases hst : substTerms σ e.terms with
    | none => rw [hst] at hs; contradiction
    | some opt =>
      rw [hst] at hs
      cases opt with
      | none =>
        injection hs with he'
        subst he'
        have hts := evalOptCoeff_substTerms_of_mentions hst hσ
        change none = evalTerms e.terms env' at hts
        unfold eval evalOptCoeff constExpr
        rw [hc, ← hts]
        rfl
      | some r =>
        have hts := evalOptCoeff_substTerms_of_mentions hst hσ
        change r.evalOptCoeff env = evalTerms e.terms env' at hts
        have hcoeff := evalOptCoeff_add? hs env
        unfold eval
        rw [hcoeff]
        change (addOptCoeff (some d.toCoeff) (r.evalOptCoeff env) >>= PosDyadic.ofCoeff?) =
               (addOptCoeff (e.const.map PosDyadic.toCoeff) (evalTerms e.terms env') >>= PosDyadic.ofCoeff?)
        rw [hc, hts]
        rfl

theorem eval_subst {σ : Nat → ShareExpr} {e e' : ShareExpr}
    {env env' : Nat → PosDyadic}
    (hσ : ∀ v, (σ v).eval env = some (env' v))
    (hs : e.subst σ = some e') :
    e'.eval env = e.eval env' :=
  eval_subst_of_mentions (fun v _ => hσ v) hs

private theorem evalTerms_mono {ts : List (Nat × PosDyadicCoeff)}
    {env1 env2 : Nat → PosDyadic}
    (henv : ∀ v, (env1 v).toCoeff.le (env2 v).toCoeff)
    {x1 x2 : PosDyadicCoeff}
    (h1 : evalTerms ts env1 = some x1) (h2 : evalTerms ts env2 = some x2) :
    x1.le x2 := by
  induction ts generalizing x1 x2 with
  | nil => cases h1
  | cons p rest ih =>
    rcases p with ⟨v, c⟩
    have hcv : (c.mul (env1 v).toCoeff).le (c.mul (env2 v).toCoeff) :=
      PosDyadicCoeff.le_mul_right c (henv v)
    cases rest with
    | nil =>
      unfold evalTerms at h1 h2
      dsimp only [addOptCoeff] at h1 h2
      injection h1 with e1; injection h2 with e2
      subst e1 e2; exact hcv
    | cons q qs =>
      obtain ⟨y1, hy1⟩ := evalTerms_isSome_of_ne_nil (ts := q :: qs) (fun h => nomatch h) env1
      obtain ⟨y2, hy2⟩ := evalTerms_isSome_of_ne_nil (ts := q :: qs) (fun h => nomatch h) env2
      unfold evalTerms at h1 h2
      rw [hy1] at h1; rw [hy2] at h2
      dsimp only [addOptCoeff] at h1 h2
      injection h1 with e1; injection h2 with e2
      subst e1 e2
      exact PosDyadicCoeff.le_add_le_add hcv (ih hy1 hy2)

theorem evalOptCoeff_mono (e : ShareExpr) {env1 env2 : Nat → PosDyadic}
    (henv : ∀ v, (env1 v).toCoeff.le (env2 v).toCoeff)
    {x1 x2 : PosDyadicCoeff}
    (h1 : e.evalOptCoeff env1 = some x1) (h2 : e.evalOptCoeff env2 = some x2) :
    x1.le x2 := by
  unfold evalOptCoeff at h1 h2
  cases ht : e.terms with
  | nil =>
    rw [ht] at h1 h2
    dsimp only [evalTerms] at h1 h2
    rw [addOptCoeff_none_right] at h1 h2
    rw [h1] at h2
    injection h2 with heq; subst heq
    exact PosDyadicCoeff.le_refl _
  | cons q qs =>
    rw [ht] at h1 h2
    obtain ⟨y1, hy1⟩ := evalTerms_isSome_of_ne_nil (ts := q :: qs) (fun h => nomatch h) env1
    obtain ⟨y2, hy2⟩ := evalTerms_isSome_of_ne_nil (ts := q :: qs) (fun h => nomatch h) env2
    rw [hy1] at h1; rw [hy2] at h2
    have hy : y1.le y2 := evalTerms_mono henv hy1 hy2
    cases hc : e.const with
    | none =>
      rw [hc] at h1 h2
      dsimp only [Option.map, addOptCoeff] at h1 h2
      injection h1 with e1; injection h2 with e2
      subst e1 e2; exact hy
    | some d =>
      rw [hc] at h1 h2
      dsimp only [Option.map, addOptCoeff] at h1 h2
      injection h1 with e1; injection h2 with e2
      subst e1 e2
      exact PosDyadicCoeff.le_add_le_add (PosDyadicCoeff.le_refl _) hy

/-- `e` evaluates to `some d` in every share environment `env : Nat → PosDyadic`
    iff it evaluates to `some _` at the maximum environment `fun _ => PosDyadic.one`. -/
def isAlwaysTotal (e : ShareExpr) : Bool :=
  (e.eval (fun _ => PosDyadic.one)).isSome

theorem eval_of_isAlwaysTotal {e : ShareExpr} (ht : e.isAlwaysTotal = true)
    (env : Nat → PosDyadic) : ∃ d : PosDyadic, e.eval env = some d := by
  unfold isAlwaysTotal at ht
  cases hev1 : e.eval (fun _ => PosDyadic.one) with
  | none => rw [hev1] at ht; contradiction
  | some d1 =>
    obtain ⟨x1, hx1⟩ := e.evalOptCoeff_isSome (fun _ => PosDyadic.one)
    obtain ⟨x, hx⟩ := e.evalOptCoeff_isSome env
    unfold eval at hev1
    rw [hx1] at hev1
    have hx1eq : x1 = d1.toCoeff := PosDyadic.ofCoeff?_eq_some_iff.mp hev1
    have hx1le : x1.le PosDyadicCoeff.one := hx1eq ▸ d1.toCoeff_le_one
    have hle : x.le PosDyadicCoeff.one :=
      PosDyadicCoeff.le_trans
        (evalOptCoeff_mono e (fun v => (env v).toCoeff_le_one) hx hx1)
        hx1le
    unfold eval
    rw [hx]
    cases hof : PosDyadic.ofCoeff? x with
    | some d => exact ⟨d, hof⟩
    | none => exact absurd hle (PosDyadic.ofCoeff?_eq_none_iff.mp hof)

private def termExpr (v : Nat) (c : PosDyadicCoeff) : ShareExpr :=
  ⟨none, [(v, c)], pairwise_singleton' _, Or.inr (fun h => nomatch h)⟩

private theorem scaleCoeff?_varExpr (c : PosDyadicCoeff) (v : Nat) :
    scaleCoeff? c (varExpr v) = some (termExpr v c) := by
  unfold scaleCoeff? varExpr termExpr
  dsimp only [scaleConst?]
  apply congrArg some
  apply ext
  · rfl
  · unfold scaleTerms
    dsimp only [List.map]
    rw [PosDyadicCoeff.mul_one_right]

private theorem substTerms_varExpr_cons (v : Nat) (c : PosDyadicCoeff)
    (rest : List (Nat × PosDyadicCoeff))
    (hs : ((v, c) :: rest).Pairwise (fun a b => a.1 < b.1)) :
    substTerms varExpr ((v, c) :: rest) =
      some (some ⟨none, (v, c) :: rest, hs, Or.inr (fun h => nomatch h)⟩) := by
  induction rest generalizing v c with
  | nil =>
    unfold substTerms
    rw [scaleCoeff?_varExpr]
    dsimp only [substTerms]
    exact congrArg (fun x => some (some x)) (ext rfl rfl)
  | cons q qs ih =>
    rcases q with ⟨v2, c2⟩
    obtain ⟨hltAll, hrest⟩ := List.pairwise_cons.mp hs
    have hv : v < v2 := hltAll (v2, c2) List.mem_cons_self
    unfold substTerms
    rw [scaleCoeff?_varExpr, ih v2 c2 hrest]
    dsimp only
    unfold add?
    dsimp only [termExpr, addConst?]
    apply congrArg (fun x => some (some x))
    apply ext
    · rfl
    · change mergeTermsAux (mergeTerms []) v c [] ((v2, c2) :: qs) = (v, c) :: (v2, c2) :: qs
      unfold mergeTermsAux
      simp only [hv, ↓reduceIte]
      rfl

theorem subst_varExpr (e : ShareExpr) : e.subst varExpr = some e := by
  unfold subst
  cases hc : e.const with
  | none =>
    cases ht : e.terms with
    | nil =>
      cases e.nonempty with
      | inl h => rw [hc] at h; contradiction
      | inr h => exact absurd ht h
    | cons p rest =>
      rcases p with ⟨v, c⟩
      have hs : ((v, c) :: rest).Pairwise (fun a b => a.1 < b.1) := ht ▸ e.sorted
      rw [substTerms_varExpr_cons v c rest hs]
      exact congrArg some (ext hc.symm ht.symm)
  | some d =>
    cases ht : e.terms with
    | nil =>
      dsimp only [substTerms]
      exact congrArg some (ext hc.symm ht.symm)
    | cons p rest =>
      rcases p with ⟨v, c⟩
      have hs : ((v, c) :: rest).Pairwise (fun a b => a.1 < b.1) := ht ▸ e.sorted
      rw [substTerms_varExpr_cons v c rest hs]
      dsimp only
      unfold add?
      dsimp only [constExpr, addConst?, mergeTerms]
      exact congrArg some (ext hc.symm ht.symm)

end ShareExpr

/-! ## 4. Per-Key Permission PCM (`Perm`) -/

/-- Per-key permission element:
    - `empty`  : absent (PCM identity),
    - `uninit` : exclusive uninitialized / live-pool tombstone authority,
    - `share d`: cancellative positive dyadic fractional permission (`share 1` = exclusive r/w),
    - `atomic d (baseOff, width)`: cancellative fraction of exactly this atomic object,
    - `imm`    : idempotent immutable `.rodata` / `dead[r]` authority (`imm • imm = imm`). -/
inductive Perm where
  | empty
  | uninit
  | share (d : PosDyadic)
  | atomic (d : PosDyadic) (object : Nat × Nat := (0, 1))
  | imm
deriving DecidableEq

instance : Repr Perm where
  reprPrec p _ :=
    match p with
    | .empty   => "empty"
    | .uninit  => "uninit"
    | .share d => s!"share({repr d})"
    | .atomic d k => s!"atomic({repr d},{k})"
    | .imm     => "imm"

namespace Perm

/-- Only ordinary shares and immutable bytes authorize ordinary reads. -/
def isReadable : Perm → Bool
  | .share _ | .imm => true
  | _ => false

theorem isReadable_atomic (d : PosDyadic) {k : Nat × Nat} :
    (atomic d k).isReadable = false := rfl

def op : Perm → Perm → Option Perm
  | .empty, x              => some x
  | x, .empty              => some x
  | .share d1, .share d2   => (d1.add? d2).map .share
  | .atomic d1 a, .atomic d2 b => if a = b then (d1.add? d2).map (atomic · a) else none
  | .imm, .imm             => some .imm
  | _, _                   => none

instance instPCM : PCM Perm where
  unit := .empty
  op := op
  op_comm := fun a b => by
    cases a <;> cases b <;> try rfl
    · exact congrArg (Option.map _) (PosDyadic.add?_comm _ _)
    rename_i x a y b
    by_cases e : a = b
    · subst b; simp only [op, ↓reduceIte, PosDyadic.add?_comm x y]
    · simp only [op, e, Ne.symm e, ↓reduceIte]
  op_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;>
      first
        | rfl
        | (rename_i d1 d2 d3; dsimp only [op]; rw [option_map_bind, option_map_bind, option_bind_map, option_bind_map];
           exact congrArg (Option.map _) (PosDyadic.add?_assoc d1 d2 d3))
        | (dsimp only [op]; rw [option_map_bind]
           first | exact Option.bind_fun_none _ | exact (Option.bind_fun_none _).symm)
        | skip
    case atomic.atomic.atomic x a y b z c =>
      by_cases ab : a = b
      · subst b
        by_cases ac : a = c
        · subst c
          have assoc := congrArg (Option.map (atomic · a)) (PosDyadic.add?_assoc x y z)
          cases xy : x.add? y <;> cases yz : y.add? z <;>
            rw [xy,yz] at assoc <;>
            simp only [op, ↓reduceIte, xy, yz, Option.map_none, Option.map_some,
              Option.bind_eq_bind, Option.bind_some, Option.bind_none] <;> exact assoc
        · cases xy : x.add? y <;>
            simp only [op, ↓reduceIte, ac, xy, Option.map_none, Option.map_some,
              Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      · by_cases bc : b = c
        · subst c
          cases yz : y.add? z <;>
            simp only [op, ↓reduceIte, ab, yz, Option.map_none, Option.map_some,
              Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        · simp only [op, ab, bc, ↓reduceIte]; rfl
    all_goals
      simp only [op, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      try split
      all_goals
        first
        | rfl
        | (rw [option_map_bind]; first | exact Option.bind_fun_none _ | exact (Option.bind_fun_none _).symm)
        | (rename_i d1 d2; cases d1.add? d2 <;> rfl)
        | (rename_i d1 _ d2 _ _; cases d1.add? d2 <;> rfl)
        | (rename_i d1 _ d2 _ _ _; cases d1.add? d2 <;> rfl)
  op_unit_left := fun a => by cases a <;> rfl

theorem op_empty_left (x : Perm) : PCM.op Perm.empty x = some x :=
  PCM.op_unit_left x

theorem op_empty_right (x : Perm) : PCM.op x Perm.empty = some x :=
  PCM.op_unit_right x

theorem exclusive_share_one : PCM.Exclusive (Perm.share PosDyadic.one) := by
  intro b r h
  cases b with
  | empty => rfl
  | uninit => contradiction
  | share d =>
    change (PosDyadic.one.add? d).map Perm.share = some r at h
    rw [PosDyadic.one_exclusive] at h
    contradiction
  | atomic _ _ | imm => contradiction

theorem exclusive_atomic_one {k : Nat × Nat} : PCM.Exclusive (Perm.atomic .one k) := by
  intro b r h
  cases b with
  | empty => rfl
  | atomic d b =>
    change op (atomic .one k) (atomic d b) = some r at h
    simp only [op, PosDyadic.one_exclusive, Option.map_none, ite_self] at h
    contradiction
  | uninit | share _ | imm => contradiction

private theorem exclusive_compat {p q : Perm} (hp : PCM.Exclusive p) :
    PCM.Compat p q ↔ q = .empty := by
  constructor
  · intro h
    unfold PCM.Compat at h
    cases hr : PCM.op p q with
    | none => rw [hr] at h; cases h
    | some r => exact hp q r hr
  · intro h; subst q; exact PCM.compat_unit_right p

theorem share_one_compat {p : Perm} : PCM.Compat (Perm.share .one) p ↔ p = .empty :=
  exclusive_compat exclusive_share_one

theorem atomic_one_compat {k : Nat × Nat} {p : Perm} :
    PCM.Compat (Perm.atomic .one k) p ↔ p = .empty :=
  exclusive_compat exclusive_atomic_one

theorem exclusive_uninit : PCM.Exclusive Perm.uninit := by
  intro b r h
  cases b <;> first | rfl | contradiction

theorem imm_idem : PCM.op Perm.imm Perm.imm = some Perm.imm := rfl

theorem share_split_op (d : PosDyadic) :
    PCM.op (Perm.share d.split.1) (Perm.share d.split.2) = some (Perm.share d) := by
  change (d.split.1.add? d.split.2).map Perm.share = some (Perm.share d)
  rw [PosDyadic.split_add?]; rfl

theorem atomic_split_op (d : PosDyadic) {k : Nat × Nat} :
    PCM.op (Perm.atomic d.split.1 k) (Perm.atomic d.split.2 k) = some (Perm.atomic d k) := by
  change op (atomic d.split.1 k) (atomic d.split.2 k) = some (atomic d k)
  simp only [op, ↓reduceIte, PosDyadic.split_add?, Option.map_some]

/-- In either mode, a successful sum has an empty summand or two positive
    fractions of that mode. Positivity rules out cancellation against empty. -/
private theorem fraction_cancel (mk : PosDyadic → Perm)
    (inj : ∀ {x y}, mk x = mk y → x = y) {a b r : Perm} {d : PosDyadic}
    (shape : ∀ p, PCM.op p (mk d) = some r →
      (p = .empty ∧ mk d = r) ∨ ∃ x y, p = mk x ∧ x.add? d = some y ∧ mk y = r)
    (ha : PCM.op a (mk d) = some r) (hb : PCM.op b (mk d) = some r) : a = b := by
  rcases shape a ha with ⟨rfl, ea⟩ | ⟨x, u, rfl, hx, ea⟩ <;>
    rcases shape b hb with ⟨rfl, eb⟩ | ⟨y, v, rfl, hy, eb⟩
  · rfl
  · cases inj (eb.trans ea.symm)
    exact absurd hy (PosDyadic.add?_ne_right _ _)
  · cases inj (ea.trans eb.symm)
    exact absurd hx (PosDyadic.add?_ne_right _ _)
  · cases inj (ea.trans eb.symm)
    exact congrArg mk (PosDyadic.add?_cancel hx hy)

theorem share_cancel {a b : Perm} {d : PosDyadic} {r : Perm}
    (hac : PCM.op a (.share d) = some r) (hbc : PCM.op b (.share d) = some r) : a = b := by
  refine fraction_cancel share share.inj ?_ hac hbc
  intro p h
  cases p with
  | empty => exact Or.inl ⟨rfl, Option.some.inj h⟩
  | share x =>
    change (x.add? d).map share = some r at h
    obtain ⟨y, hy, e⟩ := option_map_some h
    exact Or.inr ⟨x, y, rfl, hy, e⟩
  | uninit | atomic _ _ | imm => cases h

theorem atomic_cancel {k : Nat × Nat} {a b : Perm} {d : PosDyadic} {r : Perm}
    (hac : PCM.op a (.atomic d k) = some r) (hbc : PCM.op b (.atomic d k) = some r) : a = b := by
  refine fraction_cancel (atomic · k) (fun e => (atomic.inj e).1) ?_ hac hbc
  intro p h
  cases p with
  | empty => exact Or.inl ⟨rfl, Option.some.inj h⟩
  | atomic x b =>
    change op (atomic x b) (atomic d k) = some r at h
    simp only [op] at h
    split at h <;> try contradiction
    subst b
    obtain ⟨y, hy, e⟩ := option_map_some h
    exact Or.inr ⟨x, y, rfl, hy, e⟩
  | uninit | share _ | imm => cases h

theorem uninit_cancel {a b r : Perm}
    (hac : PCM.op a .uninit = some r) (hbc : PCM.op b .uninit = some r) : a = b := by
  rw [PCM.op_comm] at hac hbc
  rw [exclusive_uninit a r hac, exclusive_uninit b r hbc]

/-- Predicate characterizing cancellative permission elements (everything except idempotent `imm`). -/
def IsCancel : Perm → Prop
  | .imm => False
  | _    => True

theorem op_cancel_of_isCancel {a b c r : Perm} (hc : c.IsCancel)
    (hac : PCM.op a c = some r) (hbc : PCM.op b c = some r) : a = b := by
  cases c with
  | empty =>
    rw [op_empty_right] at hac hbc
    exact Option.some.inj (hac.trans hbc.symm)
  | uninit => exact uninit_cancel hac hbc
  | share d => exact share_cancel hac hbc
  | atomic d _ => exact atomic_cancel hac hbc
  | imm => exact False.elim hc

theorem fpu_uninit_to_share_one : PCM.FPU Perm.uninit (Perm.share PosDyadic.one) :=
  PCM.fpu_of_exclusive exclusive_uninit

theorem fpu_share_one_to_uninit : PCM.FPU (Perm.share PosDyadic.one) Perm.uninit :=
  PCM.fpu_of_exclusive exclusive_share_one

theorem fpu_share_one_to_atomic_one {k : Nat × Nat} : PCM.FPU (Perm.share .one) (Perm.atomic .one k) :=
  PCM.fpu_of_exclusive exclusive_share_one

theorem fpu_atomic_one_to_share_one {k : Nat × Nat} : PCM.FPU (Perm.atomic .one k) (Perm.share .one) :=
  PCM.fpu_of_exclusive exclusive_atomic_one

theorem fpu_share_one_to_imm : PCM.FPU (Perm.share .one) Perm.imm :=
  PCM.fpu_of_exclusive exclusive_share_one

theorem fpu_uninit_to_imm : PCM.FPU Perm.uninit Perm.imm :=
  PCM.fpu_of_exclusive exclusive_uninit

end Perm

theorem perm_op_share_left {d : PosDyadic} {q r : Perm}
    (hop : PCM.op (Perm.share d) q = some r) :
    ∃ d', r = Perm.share d' := by
  cases q with
  | empty => exact ⟨d, (Option.some.inj hop).symm⟩
  | share d2 =>
    change (d.add? d2).map Perm.share = some r at hop
    obtain ⟨d', _, e⟩ := option_map_some hop
    exact ⟨d', e.symm⟩
  | atomic _ _ | imm | uninit => cases hop

theorem perm_op_atomic_left {k : Nat × Nat} {d : PosDyadic} {q r : Perm}
    (hop : PCM.op (Perm.atomic d k) q = some r) :
    ∃ d', r = Perm.atomic d' k := by
  cases q with
  | empty => exact ⟨d, (Option.some.inj hop).symm⟩
  | atomic d2 b =>
    change Perm.op (.atomic d k) (.atomic d2 b) = some r at hop
    simp only [Perm.op] at hop
    split at hop <;> try contradiction
    obtain ⟨d', _, e⟩ := option_map_some hop
    exact ⟨d', e.symm⟩
  | share _ | imm | uninit => cases hop

theorem perm_op_imm_left {q r : Perm}
    (hop : PCM.op Perm.imm q = some r) :
    r = Perm.imm := by
  cases q with
  | empty | imm => injection hop with e; exact e.symm
  | share _ | atomic _ _ | uninit => cases hop

/-- Ordinary shares exclude competing full writes when retained in a frame. -/
def Perm.isProtected (p : Perm) : Bool := p.isReadable

/-- Atomic bytes are observable across runs without granting ordinary read
    access or guaranteeing temporal stability. -/
def Perm.isObservable : Perm → Bool
  | .atomic _ _ => true
  | p => p.isReadable

def ProtectedPerm (p : Perm) : Prop := p.isProtected = true
def ObservablePerm (p : Perm) : Prop := p.isObservable = true

theorem observable_atomic (d : PosDyadic) {k : Nat × Nat} :
    ObservablePerm (.atomic d k) := rfl

theorem not_protected_atomic (d : PosDyadic) {k : Nat × Nat} :
    ¬ ProtectedPerm (.atomic d k) :=
  fun h => nomatch h

theorem ProtectedPerm.toObservable {p : Perm} (hp : ProtectedPerm p) : ObservablePerm p := by
  cases p <;> first | exact hp | rfl

/-! ## 5. Explicit Constructive Strict Total Order (`LinOrd`) & `Key` -/

/-- Explicit constructive strict total order (irreflexive, transitive, trichotomous, decidable). -/
class LinOrd (α : Type u) where
  lt            : α → α → Prop
  decLt         : DecidableRel lt
  lt_irrefl     : ∀ a, ¬ lt a a
  lt_trans      : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a

instance instDecidableLt {α : Type u} [LinOrd α] : DecidableRel (LinOrd.lt (α := α)) :=
  LinOrd.decLt

namespace LinOrd

variable {α : Type u} [LinOrd α]

theorem lt_asymm {a b : α} (h : lt a b) : ¬ lt b a :=
  fun h' => lt_irrefl a (lt_trans h h')

theorem ne_of_lt {a b : α} (h : lt a b) : a ≠ b :=
  fun hEq => lt_irrefl a (hEq ▸ h)

theorem eq_of_not_lt_of_not_lt {a b : α} (h1 : ¬ lt a b) (h2 : ¬ lt b a) : a = b :=
  match lt_trichotomy a b with
  | .inl h => absurd h h1
  | .inr (.inl h) => h
  | .inr (.inr h) => absurd h h2

def cmp (a b : α) : Ordering :=
  if lt a b then .lt else if lt b a then .gt else .eq

instance : LinOrd Nat where
  lt := (· < ·)
  decLt := inferInstance
  lt_irrefl := Nat.lt_irrefl
  lt_trans := Nat.lt_trans
  lt_trichotomy := Nat.lt_trichotomy

/-- Lexicographic strict total order on products. -/
instance instProd {α β : Type u} [LinOrd α] [LinOrd β] : LinOrd (α × β) where
  lt p q := LinOrd.lt p.1 q.1 ∨ (p.1 = q.1 ∧ LinOrd.lt p.2 q.2)
  decLt p q :=
    if h1 : LinOrd.lt p.1 q.1 then isTrue (Or.inl h1)
    else if h2 : LinOrd.lt q.1 p.1 then
      isFalse (by rintro (hl | ⟨heq, _⟩); exact h1 hl; exact LinOrd.lt_irrefl _ (heq ▸ h2))
    else
      have heq : p.1 = q.1 := LinOrd.eq_of_not_lt_of_not_lt h1 h2
      if h3 : LinOrd.lt p.2 q.2 then isTrue (Or.inr ⟨heq, h3⟩)
      else isFalse (by rintro (hl | ⟨_, hr⟩); exact h1 hl; exact h3 hr)
  lt_irrefl := fun p h => by
    rcases h with hl | ⟨_, hr⟩
    · exact LinOrd.lt_irrefl p.1 hl
    · exact LinOrd.lt_irrefl p.2 hr
  lt_trans := fun {a b c} hab hbc => by
    rcases hab with h1 | ⟨he1, h2⟩ <;> rcases hbc with h3 | ⟨he2, h4⟩
    · exact Or.inl (LinOrd.lt_trans h1 h3)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h3)
    · exact Or.inr ⟨he1.trans he2, LinOrd.lt_trans h2 h4⟩
  lt_trichotomy := fun a b => by
    cases LinOrd.lt_trichotomy a.1 b.1 with
    | inl h => exact Or.inl (Or.inl h)
    | inr hrest =>
      cases hrest with
      | inl heq1 =>
        cases LinOrd.lt_trichotomy a.2 b.2 with
        | inl h2 => exact Or.inl (Or.inr ⟨heq1, h2⟩)
        | inr hrest2 =>
          cases hrest2 with
          | inl heq2 => exact Or.inr (Or.inl (Prod.ext heq1 heq2))
          | inr h2 => exact Or.inr (Or.inr (Or.inr ⟨heq1.symm, h2⟩))
      | inr h => exact Or.inr (Or.inr (Or.inl h))

/-- Coproduct strict total order on `Sum K1 K2` (`inl` strictly precedes `inr`). -/
instance instLinOrdSum {K1 K2 : Type u} [LinOrd K1] [LinOrd K2] : LinOrd (Sum K1 K2) where
  lt x y :=
    match x, y with
    | .inl a, .inl b => LinOrd.lt a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr a, .inr b => LinOrd.lt a b
  decLt x y :=
    match x, y with
    | .inl a, .inl b => LinOrd.decLt a b
    | .inl _, .inr _ => isTrue trivial
    | .inr _, .inl _ => isFalse id
    | .inr a, .inr b => LinOrd.decLt a b
  lt_irrefl x h := by
    cases x with
    | inl a => exact LinOrd.lt_irrefl a h
    | inr a => exact LinOrd.lt_irrefl a h
  lt_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;>
      first
        | exact LinOrd.lt_trans hab hbc
        | trivial
        | exact False.elim hab
        | exact False.elim hbc
  lt_trichotomy a b := by
    cases a with
    | inl x =>
      cases b with
      | inr _ => exact Or.inl trivial
      | inl y =>
        cases LinOrd.lt_trichotomy x y with
        | inl h => exact Or.inl h
        | inr hr =>
          cases hr with
          | inl e => exact Or.inr (Or.inl (congrArg Sum.inl e))
          | inr h => exact Or.inr (Or.inr h)
    | inr x =>
      cases b with
      | inl _ => exact Or.inr (Or.inr trivial)
      | inr y =>
        cases LinOrd.lt_trichotomy x y with
        | inl h => exact Or.inl h
        | inr hr =>
          cases hr with
          | inl e => exact Or.inr (Or.inl (congrArg Sum.inr e))
          | inr h => exact Or.inr (Or.inr h)

/-- Pull back a `LinOrd` along an injection. -/
@[instance_reducible] def ofInjective {α β : Type u} [LinOrd β] (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) : LinOrd α where
  lt a b := LinOrd.lt (f a) (f b)
  decLt a b := LinOrd.decLt (f a) (f b)
  lt_irrefl a := LinOrd.lt_irrefl (f a)
  lt_trans h1 h2 := LinOrd.lt_trans h1 h2
  lt_trichotomy a b :=
    match LinOrd.lt_trichotomy (f a) (f b) with
    | .inl h => .inl h
    | .inr (.inl h) => .inr (.inl (hinj a b h))
    | .inr (.inr h) => .inr (.inr h)

end LinOrd

/-- Keys distinguish resources by kind before comparing their indices.
Each activation gets its own stack watermark, even within a single thread. -/
inductive Key where
  | slot         (ℓ off : Nat)
  | baseOwn      (ℓ : Nat)
  | poolCap      (r : Nat)
  | poolDead     (r : Nat)
  | reclaim      (r ℓ off : Nat)
  | brand        (r : Nat)
  | effect       (e : EffectKind) (tid : Nat := 0)
  | feat         (f : IsaFeat)
  | opaqueCap    (oid tag : Nat)
  | stackTop     (tid frameId : Nat)
  | stackFrame   (ℓ : Nat)
  | threadHandle (tid : Nat)
deriving DecidableEq, Repr

namespace Key

private def effectIndex : EffectKind → Nat
  | .io => 0
  | .exit => 1
  | .mmio => 2
  | .tau => 3
  | .sync => 4

private def featIndex : IsaFeat → Nat
  | .cx16 => 0
  | .avx2 => 1
  | .fma3 => 2
  | .avx512 => 3
  | .neon => 4
  | .ssse3 => 5
  | .pclmul => 6
  | .vpclmul => 7
  | .vnni => 8
  | .popcnt => 9

def toTuple : Key → Nat × Nat × Nat × Nat
  | .slot ℓ off      => (0, ℓ, off, 0)
  | .baseOwn ℓ       => (1, ℓ, 0, 0)
  | .poolCap r       => (2, r, 0, 0)
  | .poolDead r      => (3, r, 0, 0)
  | .reclaim r ℓ off => (4, r, ℓ, off)
  | .brand r         => (5, r, 0, 0)
  | .effect e tid    => (6, effectIndex e, tid, 0)
  | .feat f          => (7, featIndex f, 0, 0)
  | .opaqueCap o t   => (8, o, t, 0)
  | .stackTop tid i  => (9, tid, i, 0)
  | .stackFrame ℓ    => (10, ℓ, 0, 0)
  | .threadHandle t  => (11, t, 0, 0)

def ofTuple? : Nat × Nat × Nat × Nat → Option Key
  | (0, ℓ, off, 0)   => some (.slot ℓ off)
  | (1, ℓ, 0, 0)     => some (.baseOwn ℓ)
  | (2, r, 0, 0)     => some (.poolCap r)
  | (3, r, 0, 0)     => some (.poolDead r)
  | (4, r, ℓ, off)   => some (.reclaim r ℓ off)
  | (5, r, 0, 0)     => some (.brand r)
  | (6, 0, t, 0)     => some (.effect .io t)
  | (6, 1, t, 0)     => some (.effect .exit t)
  | (6, 2, t, 0)     => some (.effect .mmio t)
  | (6, 3, t, 0)     => some (.effect .tau t)
  | (6, 4, t, 0)     => some (.effect .sync t)
  | (7, 0, 0, 0)     => some (.feat .cx16)
  | (7, 1, 0, 0)     => some (.feat .avx2)
  | (7, 2, 0, 0)     => some (.feat .fma3)
  | (7, 3, 0, 0)     => some (.feat .avx512)
  | (7, 4, 0, 0)     => some (.feat .neon)
  | (7, 5, 0, 0)     => some (.feat .ssse3)
  | (7, 6, 0, 0)     => some (.feat .pclmul)
  | (7, 7, 0, 0)     => some (.feat .vpclmul)
  | (7, 8, 0, 0)     => some (.feat .vnni)
  | (7, 9, 0, 0)     => some (.feat .popcnt)
  | (8, o, t, 0)     => some (.opaqueCap o t)
  | (9, t, i, 0)     => some (.stackTop t i)
  | (10, ℓ, 0, 0)    => some (.stackFrame ℓ)
  | (11, t, 0, 0)    => some (.threadHandle t)
  | _                => none

theorem ofTuple?_toTuple (k : Key) : ofTuple? k.toTuple = some k := by
  cases k with
  | effect e _ => cases e <;> rfl
  | feat f => cases f <;> rfl
  | _ => rfl

theorem toTuple_injective (a b : Key) (h : a.toTuple = b.toTuple) : a = b := by
  have h1 : ofTuple? a.toTuple = ofTuple? b.toTuple := congrArg ofTuple? h
  rw [ofTuple?_toTuple, ofTuple?_toTuple] at h1
  exact Option.some.inj h1

instance instLinOrd : LinOrd Key :=
  LinOrd.ofInjective toTuple toTuple_injective

theorem stackTop_disjoint {tid1 tid2 f1 f2 : Nat} (h : (tid1, f1) ≠ (tid2, f2)) :
    stackTop tid1 f1 ≠ stackTop tid2 f2 := by
  intro e
  obtain ⟨rfl, rfl⟩ := stackTop.inj e
  exact h rfl

theorem effect_disjoint {e₁ e₂ : EffectKind} {t₁ t₂ : Nat} (h : (e₁, t₁) ≠ (e₂, t₂)) :
    effect e₁ t₁ ≠ effect e₂ t₂ := by
  intro e
  obtain ⟨rfl, rfl⟩ := effect.inj e
  exact h rfl

theorem feat_disjoint {a b : IsaFeat} (h : a ≠ b) : feat a ≠ feat b :=
  fun e => h (feat.inj e)

instance instOrd : Ord Key where
  compare := LinOrd.cmp

theorem slot_strictMono (ℓ : Nat) {i j : Nat} (h : i < j) :
    LinOrd.lt (Key.slot ℓ i) (Key.slot ℓ j) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩

theorem reclaim_strictMono (r ℓ : Nat) {i j : Nat} (h : i < j) :
    LinOrd.lt (Key.reclaim r ℓ i) (Key.reclaim r ℓ j) :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩

end Key

/-! ## 6. Canonical Constructive `SortedFinMap` PCM -/

/-- Canonical finite map `K → V` represented as a strictly ascending association list with
    no `PCM.unit` entries stored. Yields propositional `=` for all PCM laws in pure CIC. -/
structure SortedFinMap (K V : Type) [LinOrd K] [PCM V] [DecidableEq V] where
  entries : List (K × V)
  sorted  : entries.Pairwise (fun a b => LinOrd.lt a.1 b.1)
  noEmpty : ∀ p ∈ entries, p.2 ≠ PCM.unit

instance {K V : Type} [DecidableEq K] [LinOrd K] [PCM V] [DecidableEq V] :
    DecidableEq (SortedFinMap K V) := fun a b =>
  match decEq a.entries b.entries with
  | isTrue h => isTrue (by cases a; cases b; dsimp only at h; subst h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg SortedFinMap.entries heq))

namespace SortedFinMap

variable {K V : Type} [LinOrd K] [PCM V] [DecidableEq V]

def empty : SortedFinMap K V :=
  ⟨[], .nil, fun _ h => nomatch h⟩

def singleton (k : K) (v : V) : SortedFinMap K V :=
  if h : v = PCM.unit then empty
  else ⟨[(k, v)], pairwise_singleton' _, fun p hp => by
    cases List.mem_cons.mp hp with
    | inl heq => subst heq; exact h
    | inr hnil => exact nomatch hnil⟩

/-- Lookup on a strictly sorted association list, defaulting to `PCM.unit`. -/
def lookupList : List (K × V) → K → V
  | [], _ => PCM.unit
  | (k', v) :: rest, k =>
    if LinOrd.lt k' k then lookupList rest k
    else if LinOrd.lt k k' then PCM.unit
    else v

def lookup (m : SortedFinMap K V) (k : K) : V :=
  lookupList m.entries k

omit [DecidableEq V] in
theorem lookupList_lt_head {k k' : K} {v : V} {rest : List (K × V)} (hlt : LinOrd.lt k k') :
    lookupList ((k', v) :: rest) k = PCM.unit := by
  have hn : ¬ LinOrd.lt k' k := LinOrd.lt_asymm hlt
  change (if LinOrd.lt k' k then lookupList rest k else if LinOrd.lt k k' then PCM.unit else v) = PCM.unit
  simp only [hn, hlt, ↓reduceIte]

omit [DecidableEq V] in
theorem lookupList_eq_head (k : K) (v : V) (rest : List (K × V)) :
    lookupList ((k, v) :: rest) k = v := by
  have hn : ¬ LinOrd.lt k k := LinOrd.lt_irrefl k
  change (if LinOrd.lt k k then lookupList rest k else if LinOrd.lt k k then PCM.unit else v) = v
  simp only [hn, ↓reduceIte]

omit [DecidableEq V] in
theorem lookupList_gt_head {k k' : K} {v : V} {rest : List (K × V)} (hgt : LinOrd.lt k' k) :
    lookupList ((k', v) :: rest) k = lookupList rest k := by
  change (if LinOrd.lt k' k then lookupList rest k else if LinOrd.lt k k' then PCM.unit else v) = lookupList rest k
  simp only [hgt, ↓reduceIte]

omit [DecidableEq V] in
theorem lookupList_of_lt_all {k : K} {l : List (K × V)}
    (h : ∀ p ∈ l, LinOrd.lt k p.1) : lookupList l k = PCM.unit := by
  cases l with
  | nil => rfl
  | cons p rest => exact lookupList_lt_head (h p List.mem_cons_self)

omit [DecidableEq V] in
theorem lookupList_of_le_all {k k0 : K} {l : List (K × V)}
    (hkle : LinOrd.lt k k0 ∨ k = k0) (hall : ∀ p ∈ l, LinOrd.lt k0 p.1) :
    lookupList l k = PCM.unit :=
  lookupList_of_lt_all fun p hp =>
    match hkle with
    | .inl hlt => LinOrd.lt_trans hlt (hall p hp)
    | .inr heq => heq ▸ hall p hp

omit [DecidableEq V] in
/-- Two canonical sorted maps with identical
    lookups have propositionally identical entry lists. -/
theorem entries_eq_of_lookup_eq :
    ∀ (l1 l2 : List (K × V)),
      l1.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      l2.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (∀ p ∈ l1, p.2 ≠ PCM.unit) →
      (∀ p ∈ l2, p.2 ≠ PCM.unit) →
      (∀ k, lookupList l1 k = lookupList l2 k) →
      l1 = l2
  | [], [], _, _, _, _, _ => rfl
  | [], (k2, v2) :: t2, _, _, _, hne2, h => by
    have hk := h k2
    rw [lookupList_eq_head] at hk
    exact absurd hk.symm (hne2 (k2, v2) List.mem_cons_self)
  | (k1, v1) :: t1, [], _, _, hne1, _, h => by
    have hk := h k1
    rw [lookupList_eq_head] at hk
    exact absurd hk (hne1 (k1, v1) List.mem_cons_self)
  | (k1, v1) :: t1, (k2, v2) :: t2, hs1, hs2, hne1, hne2, h => by
    obtain ⟨hlt1, hst1⟩ := List.pairwise_cons.mp hs1
    obtain ⟨hlt2, hst2⟩ := List.pairwise_cons.mp hs2
    cases LinOrd.lt_trichotomy k1 k2 with
    | inl hlt =>
      have hk := h k1
      rw [lookupList_eq_head, lookupList_lt_head hlt] at hk
      exact absurd hk (hne1 (k1, v1) List.mem_cons_self)
    | inr hrest =>
      cases hrest with
      | inr hgt =>
        have hk := h k2
        rw [lookupList_lt_head hgt, lookupList_eq_head] at hk
        exact absurd hk.symm (hne2 (k2, v2) List.mem_cons_self)
      | inl heq =>
        subst heq
        have hv : v1 = v2 := by
          have hk := h k1
          rw [lookupList_eq_head, lookupList_eq_head] at hk
          exact hk
        subst hv
        have ht : t1 = t2 := entries_eq_of_lookup_eq t1 t2 hst1 hst2
          (fun p hp => hne1 p (List.mem_cons_of_mem _ hp))
          (fun p hp => hne2 p (List.mem_cons_of_mem _ hp))
          fun k => by
            cases LinOrd.lt_trichotomy k1 k with
            | inl hgt =>
              have hk := h k
              rw [lookupList_gt_head hgt, lookupList_gt_head hgt] at hk
              exact hk
            | inr hle =>
              have hle' : LinOrd.lt k k1 ∨ k = k1 := by
                cases hle with
                | inl e => exact Or.inr e.symm
                | inr lt => exact Or.inl lt
              rw [lookupList_of_le_all hle' hlt1, lookupList_of_le_all hle' hlt2]
        rw [ht]

theorem ext {a b : SortedFinMap K V} (h : ∀ k, a.lookup k = b.lookup k) : a = b := by
  cases a; cases b
  have he := entries_eq_of_lookup_eq _ _ ‹_› ‹_› ‹_› ‹_› h
  subst he; rfl

theorem lookup_empty (k : K) : (empty : SortedFinMap K V).lookup k = PCM.unit := rfl

theorem lookup_singleton_eq (k : K) (v : V) : (singleton k v).lookup k = v := by
  unfold singleton lookup
  split
  · rename_i hv; exact hv.symm
  · exact lookupList_eq_head k v []

theorem lookup_singleton_ne {k k' : K} (hne : k' ≠ k) (v : V) :
    (singleton k v).lookup k' = PCM.unit := by
  unfold singleton lookup
  split
  · rfl
  · cases LinOrd.lt_trichotomy k' k with
    | inl hlt => exact lookupList_lt_head hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact absurd heq hne
      | inr hgt => rw [lookupList_gt_head hgt]; rfl

theorem lookup_singleton [DecidableEq K] (k k' : K) (v : V) :
    (singleton k v).lookup k' = if k' = k then v else PCM.unit := by
  by_cases h : k' = k
  · subst h; simp only [↓reduceIte]; exact lookup_singleton_eq k' v
  · simp only [h, ↓reduceIte]; exact lookup_singleton_ne h v

/-- Purely structural pointwise PCM merge of two strictly sorted association lists,
    dropping any combined entries that equal `PCM.unit`. -/
def mergeListAux (rec1 : List (K × V) → Option (List (K × V)))
    (k1 : K) (v1 : V) (t1 : List (K × V)) : List (K × V) → Option (List (K × V))
  | [] => some ((k1, v1) :: t1)
  | (k2, v2) :: t2 =>
    if LinOrd.lt k1 k2 then
      (rec1 ((k2, v2) :: t2)).map ((k1, v1) :: ·)
    else if LinOrd.lt k2 k1 then
      (mergeListAux rec1 k1 v1 t1 t2).map ((k2, v2) :: ·)
    else
      match PCM.op v1 v2 with
      | none => none
      | some v =>
        if v = PCM.unit then rec1 t2
        else (rec1 t2).map ((k1, v) :: ·)

def mergeList? : List (K × V) → List (K × V) → Option (List (K × V))
  | [], l2 => some l2
  | (k1, v1) :: t1, l2 => mergeListAux (mergeList? t1) k1 v1 t1 l2

/-- Unified specification proved in a single structural pass over `mergeList?`. -/
private structure MergeSpec (l1 l2 l : List (K × V)) : Prop where
  mem_keys : ∀ p ∈ l, (∃ v1, (p.1, v1) ∈ l1) ∨ (∃ v2, (p.1, v2) ∈ l2)
  sorted   : l.Pairwise (fun a b => LinOrd.lt a.1 b.1)
  noEmpty  : ∀ p ∈ l, p.2 ≠ PCM.unit
  lookup   : ∀ k, PCM.op (lookupList l1 k) (lookupList l2 k) = some (lookupList l k)

private theorem mergeList?_spec (l1 l2 : List (K × V))
    (hs1 : l1.Pairwise (fun a b => LinOrd.lt a.1 b.1))
    (hs2 : l2.Pairwise (fun a b => LinOrd.lt a.1 b.1))
    (hne1 : ∀ p ∈ l1, p.2 ≠ PCM.unit)
    (hne2 : ∀ p ∈ l2, p.2 ≠ PCM.unit) :
    match mergeList? l1 l2 with
    | none   => ∃ k, PCM.op (lookupList l1 k) (lookupList l2 k) = none
    | some l => MergeSpec l1 l2 l := by
  induction l1 generalizing l2 with
  | nil =>
    exact ⟨fun p hp => Or.inr ⟨p.2, hp⟩, hs2, hne2, fun k => PCM.op_unit_left _⟩
  | cons a t1 ih1 =>
    rcases a with ⟨k1, v1⟩
    obtain ⟨hlt1, hst1⟩ := List.pairwise_cons.mp hs1
    have hnet1 : ∀ p ∈ t1, p.2 ≠ PCM.unit := fun p hp => hne1 p (List.mem_cons_of_mem _ hp)
    have hv1 : v1 ≠ PCM.unit := hne1 (k1, v1) List.mem_cons_self
    induction l2 with
    | nil =>
      exact ⟨fun p hp => Or.inl ⟨p.2, hp⟩, hs1, hne1, fun k => PCM.op_unit_right _⟩
    | cons b t2 ih2 =>
      rcases b with ⟨k2, v2⟩
      obtain ⟨hlt2, hst2⟩ := List.pairwise_cons.mp hs2
      have hnet2 : ∀ p ∈ t2, p.2 ≠ PCM.unit := fun p hp => hne2 p (List.mem_cons_of_mem _ hp)
      have hv2 : v2 ≠ PCM.unit := hne2 (k2, v2) List.mem_cons_self
      change match mergeListAux (mergeList? t1) k1 v1 t1 ((k2, v2) :: t2) with | none => _ | some _ => _
      unfold mergeListAux
      by_cases hlt : LinOrd.lt k1 k2
      · simp only [hlt, ↓reduceIte]
        have hrec := ih1 ((k2, v2) :: t2) hst1 hs2 hnet1 hne2
        cases hm : mergeList? t1 ((k2, v2) :: t2) with
        | none =>
          rw [hm] at hrec
          obtain ⟨k, hk⟩ := hrec
          have hgt : LinOrd.lt k1 k := by
            cases LinOrd.lt_trichotomy k1 k with
            | inl h => exact h
            | inr hle =>
              have hle' : LinOrd.lt k k1 ∨ k = k1 := by
                cases hle with | inl e => exact Or.inr e.symm | inr lt => exact Or.inl lt
              rw [lookupList_of_le_all hle' hlt1, PCM.op_unit_left] at hk
              contradiction
          exact ⟨k, by rw [lookupList_gt_head hgt]; exact hk⟩
        | some rest =>
          rw [hm] at hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p hp
            cases List.mem_cons.mp hp with
            | inl heq => subst heq; exact Or.inl ⟨v1, List.mem_cons_self⟩
            | inr hmem =>
              rcases hrec.mem_keys p hmem with ⟨v, hv⟩ | h
              · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv⟩
              · exact Or.inr h
          · apply List.pairwise_cons.mpr
            refine ⟨fun p hp => ?_, hrec.sorted⟩
            rcases hrec.mem_keys p hp with ⟨v, hv⟩ | ⟨v, hv⟩
            · exact hlt1 (p.1, v) hv
            · cases List.mem_cons.mp hv with
              | inl heq => exact (congrArg Prod.fst heq).symm ▸ hlt
              | inr hmem => exact LinOrd.lt_trans hlt (hlt2 (p.1, v) hmem)
          · intro p hp
            cases List.mem_cons.mp hp with
            | inl heq => subst heq; exact hv1
            | inr hmem => exact hrec.noEmpty p hmem
          · intro k
            cases LinOrd.lt_trichotomy k k1 with
            | inl hlt_k =>
              rw [lookupList_lt_head hlt_k, lookupList_lt_head (LinOrd.lt_trans hlt_k hlt),
                  lookupList_lt_head hlt_k]
              exact PCM.op_unit_left _
            | inr hrest =>
              cases hrest with
              | inl heq =>
                subst heq
                rw [lookupList_eq_head, lookupList_lt_head hlt, lookupList_eq_head]
                exact PCM.op_unit_right _
              | inr hgt =>
                rw [lookupList_gt_head hgt, lookupList_gt_head hgt]
                exact hrec.lookup k
      · by_cases hgt : LinOrd.lt k2 k1
        · simp only [hlt, hgt, ↓reduceIte]
          have hrec := ih2 hst2 hnet2
          change match mergeListAux (mergeList? t1) k1 v1 t1 t2 with | none => _ | some _ => _ at hrec
          cases hm : mergeListAux (mergeList? t1) k1 v1 t1 t2 with
          | none =>
            rw [hm] at hrec
            obtain ⟨k, hk⟩ := hrec
            have hgt_k : LinOrd.lt k2 k := by
              cases LinOrd.lt_trichotomy k2 k with
              | inl h => exact h
              | inr hle =>
                have hle' : LinOrd.lt k k2 ∨ k = k2 := by
                  cases hle with | inl e => exact Or.inr e.symm | inr lt => exact Or.inl lt
                rw [lookupList_of_le_all hle' hlt2, PCM.op_unit_right] at hk
                contradiction
            exact ⟨k, by rw [lookupList_gt_head hgt_k]; exact hk⟩
          | some rest =>
            rw [hm] at hrec
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p hp
              cases List.mem_cons.mp hp with
              | inl heq => subst heq; exact Or.inr ⟨v2, List.mem_cons_self⟩
              | inr hmem =>
                rcases hrec.mem_keys p hmem with h | ⟨v, hv⟩
                · exact Or.inl h
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
            · apply List.pairwise_cons.mpr
              refine ⟨fun p hp => ?_, hrec.sorted⟩
              rcases hrec.mem_keys p hp with ⟨v, hv⟩ | ⟨v, hv⟩
              · cases List.mem_cons.mp hv with
                | inl heq => exact (congrArg Prod.fst heq).symm ▸ hgt
                | inr hmem => exact LinOrd.lt_trans hgt (hlt1 (p.1, v) hmem)
              · exact hlt2 (p.1, v) hv
            · intro p hp
              cases List.mem_cons.mp hp with
              | inl heq => subst heq; exact hv2
              | inr hmem => exact hrec.noEmpty p hmem
            · intro k
              cases LinOrd.lt_trichotomy k k2 with
              | inl hlt_k =>
                rw [lookupList_lt_head (LinOrd.lt_trans hlt_k hgt), lookupList_lt_head hlt_k,
                    lookupList_lt_head hlt_k]
                exact PCM.op_unit_left _
              | inr hrest =>
                cases hrest with
                | inl heq =>
                  subst heq
                  rw [lookupList_lt_head hgt, lookupList_eq_head, lookupList_eq_head]
                  exact PCM.op_unit_left _
                | inr hgt_k =>
                  rw [lookupList_gt_head hgt_k, lookupList_gt_head hgt_k]
                  exact hrec.lookup k
        · simp only [hlt, hgt, ↓reduceIte]
          have hk : k1 = k2 := LinOrd.eq_of_not_lt_of_not_lt hlt hgt
          subst hk
          cases hop : PCM.op v1 v2 with
          | none =>
            exact ⟨k1, by rw [lookupList_eq_head, lookupList_eq_head]; exact hop⟩
          | some v =>
            have hrec := ih1 t2 hst1 hst2 hnet1 hnet2
            cases hm : mergeList? t1 t2 with
            | none =>
              rw [hm] at hrec
              obtain ⟨k, hk⟩ := hrec
              have hgt' : LinOrd.lt k1 k := by
                cases LinOrd.lt_trichotomy k1 k with
                | inl h => exact h
                | inr hle =>
                  have hle' : LinOrd.lt k k1 ∨ k = k1 := by
                    cases hle with | inl e => exact Or.inr e.symm | inr lt => exact Or.inl lt
                  rw [lookupList_of_le_all hle' hlt1, PCM.op_unit_left] at hk
                  contradiction
              by_cases hv : v = PCM.unit <;> simp only [hv, ↓reduceIte] <;>
                exact ⟨k, by rw [lookupList_gt_head hgt', lookupList_gt_head hgt']; exact hk⟩
            | some rest =>
              rw [hm] at hrec
              have hall : ∀ p ∈ rest, LinOrd.lt k1 p.1 := fun p hp =>
                match hrec.mem_keys p hp with
                | .inl ⟨w, hw⟩ => hlt1 (p.1, w) hw
                | .inr ⟨w, hw⟩ => hlt2 (p.1, w) hw
              by_cases hvunit : v = PCM.unit
              · simp only [hvunit, ↓reduceIte]
                subst hvunit
                refine ⟨?_, hrec.sorted, hrec.noEmpty, ?_⟩
                · intro p hp
                  rcases hrec.mem_keys p hp with ⟨w, hw⟩ | ⟨w, hw⟩
                  · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw⟩
                  · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw⟩
                · intro k
                  cases LinOrd.lt_trichotomy k k1 with
                  | inl hlt_k =>
                    rw [lookupList_lt_head hlt_k, lookupList_lt_head hlt_k,
                        lookupList_of_le_all (Or.inl hlt_k) hall]
                    exact PCM.op_unit_left _
                  | inr hrest =>
                    cases hrest with
                    | inl heq =>
                      subst heq
                      rw [lookupList_eq_head, lookupList_eq_head,
                          lookupList_of_le_all (Or.inr rfl) hall]
                      exact hop
                    | inr hgt_k =>
                      rw [lookupList_gt_head hgt_k, lookupList_gt_head hgt_k]
                      exact hrec.lookup k
              · simp only [hvunit, ↓reduceIte]
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro p hp
                  cases List.mem_cons.mp hp with
                  | inl heq => subst heq; exact Or.inl ⟨v1, List.mem_cons_self⟩
                  | inr hmem =>
                    rcases hrec.mem_keys p hmem with ⟨w, hw⟩ | ⟨w, hw⟩
                    · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw⟩
                    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw⟩
                · exact List.pairwise_cons.mpr ⟨hall, hrec.sorted⟩
                · intro p hp
                  cases List.mem_cons.mp hp with
                  | inl heq => subst heq; exact hvunit
                  | inr hmem => exact hrec.noEmpty p hmem
                · intro k
                  cases LinOrd.lt_trichotomy k k1 with
                  | inl hlt_k =>
                    rw [lookupList_lt_head hlt_k, lookupList_lt_head hlt_k, lookupList_lt_head hlt_k]
                    exact PCM.op_unit_left _
                  | inr hrest =>
                    cases hrest with
                    | inl heq =>
                      subst heq
                      rw [lookupList_eq_head, lookupList_eq_head, lookupList_eq_head]
                      exact hop
                    | inr hgt_k =>
                      rw [lookupList_gt_head hgt_k, lookupList_gt_head hgt_k, lookupList_gt_head hgt_k]
                      exact hrec.lookup k

def merge? (a b : SortedFinMap K V) : Option (SortedFinMap K V) :=
  match h : mergeList? a.entries b.entries with
  | none => none
  | some l =>
    have hsp : MergeSpec a.entries b.entries l := by
      have hspec := mergeList?_spec a.entries b.entries a.sorted b.sorted a.noEmpty b.noEmpty
      rw [h] at hspec; exact hspec
    some ⟨l, hsp.sorted, hsp.noEmpty⟩

theorem lookup_merge? {a b c : SortedFinMap K V} (h : merge? a b = some c) (k : K) :
    PCM.op (a.lookup k) (b.lookup k) = some (c.lookup k) := by
  unfold merge? at h
  split at h
  · contradiction
  · rename_i l hl
    injection h with hc
    subst hc
    have hspec := mergeList?_spec a.entries b.entries a.sorted b.sorted a.noEmpty b.noEmpty
    rw [hl] at hspec
    exact hspec.lookup k

theorem merge?_eq_none_elim {a b : SortedFinMap K V} (h : merge? a b = none) :
    ∃ k, PCM.op (a.lookup k) (b.lookup k) = none := by
  unfold merge? at h
  split at h
  · rename_i hl
    have hspec := mergeList?_spec a.entries b.entries a.sorted b.sorted a.noEmpty b.noEmpty
    rw [hl] at hspec
    exact hspec
  · contradiction

instance instPCM : PCM (SortedFinMap K V) where
  unit := empty
  op := merge?
  op_comm := fun a b => by
    cases h1 : merge? a b with
    | some c1 =>
      cases h2 : merge? b a with
      | some c2 =>
        apply congrArg some
        apply ext
        intro k
        have hk1 := lookup_merge? h1 k
        have hk2 := lookup_merge? h2 k
        rw [PCM.op_comm] at hk1
        exact Option.some.inj (hk1.symm.trans hk2)
      | none =>
        obtain ⟨k, hk⟩ := merge?_eq_none_elim h2
        have hk1 := lookup_merge? h1 k
        rw [PCM.op_comm, hk] at hk1
        contradiction
    | none =>
      cases h2 : merge? b a with
      | none => rfl
      | some c2 =>
        obtain ⟨k, hk⟩ := merge?_eq_none_elim h1
        have hk2 := lookup_merge? h2 k
        rw [PCM.op_comm, hk] at hk2
        contradiction
  op_assoc := fun a b c => by
    cases hab : merge? a b with
    | none =>
      change none = (merge? b c >>= fun bc => merge? a bc)
      cases hbc : merge? b c with
      | none => rfl
      | some bc =>
        change none = merge? a bc
        cases ha_bc : merge? a bc with
        | none => rfl
        | some r =>
          obtain ⟨k, hk⟩ := merge?_eq_none_elim hab
          have h1 := lookup_merge? hbc k
          have h2 := lookup_merge? ha_bc k
          have hass := PCM.op_assoc (a.lookup k) (b.lookup k) (c.lookup k)
          rw [hk, h1] at hass
          change none = PCM.op (a.lookup k) (bc.lookup k) at hass
          rw [h2] at hass
          contradiction
    | some ab =>
      change merge? ab c = (merge? b c >>= fun bc => merge? a bc)
      cases hab_c : merge? ab c with
      | none =>
        cases hbc : merge? b c with
        | none => rfl
        | some bc =>
          change none = merge? a bc
          cases ha_bc : merge? a bc with
          | none => rfl
          | some r =>
            obtain ⟨k, hk⟩ := merge?_eq_none_elim hab_c
            have h1 := lookup_merge? hab k
            have h2 := lookup_merge? hbc k
            have h3 := lookup_merge? ha_bc k
            have hass := PCM.op_assoc (a.lookup k) (b.lookup k) (c.lookup k)
            rw [h1, h2] at hass
            change PCM.op (ab.lookup k) (c.lookup k) = PCM.op (a.lookup k) (bc.lookup k) at hass
            rw [hk, h3] at hass
            contradiction
      | some r1 =>
        cases hbc : merge? b c with
        | none =>
          obtain ⟨k, hk⟩ := merge?_eq_none_elim hbc
          have h1 := lookup_merge? hab k
          have h2 := lookup_merge? hab_c k
          have hass := PCM.op_assoc (a.lookup k) (b.lookup k) (c.lookup k)
          rw [h1, hk] at hass
          change PCM.op (ab.lookup k) (c.lookup k) = none at hass
          rw [h2] at hass
          contradiction
        | some bc =>
          change some r1 = merge? a bc
          cases ha_bc : merge? a bc with
          | none =>
            obtain ⟨k, hk⟩ := merge?_eq_none_elim ha_bc
            have h1 := lookup_merge? hab k
            have h2 := lookup_merge? hab_c k
            have h3 := lookup_merge? hbc k
            have hass := PCM.op_assoc (a.lookup k) (b.lookup k) (c.lookup k)
            rw [h1, h3] at hass
            change PCM.op (ab.lookup k) (c.lookup k) = PCM.op (a.lookup k) (bc.lookup k) at hass
            rw [h2, hk] at hass
            contradiction
          | some r2 =>
            apply congrArg some
            apply ext
            intro k
            have h1 := lookup_merge? hab k
            have h2 := lookup_merge? hab_c k
            have h3 := lookup_merge? hbc k
            have h4 := lookup_merge? ha_bc k
            have hass := PCM.op_assoc (a.lookup k) (b.lookup k) (c.lookup k)
            rw [h1, h3] at hass
            change PCM.op (ab.lookup k) (c.lookup k) = PCM.op (a.lookup k) (bc.lookup k) at hass
            rw [h2, h4] at hass
            exact Option.some.inj hass
  op_unit_left := fun a => by
    unfold merge? empty
    cases a
    rfl

theorem op_lookup {a b c : SortedFinMap K V} (h : PCM.op a b = some c) (k : K) :
    PCM.op (a.lookup k) (b.lookup k) = some (c.lookup k) :=
  lookup_merge? h k

theorem op_eq_none_iff {a b : SortedFinMap K V} :
    PCM.op a b = none ↔ ∃ k, PCM.op (a.lookup k) (b.lookup k) = none := by
  constructor
  · exact merge?_eq_none_elim
  · rintro ⟨k, hk⟩
    cases hm : PCM.op a b with
    | none => rfl
    | some c =>
      have h := op_lookup hm k
      rw [hk] at h
      contradiction

theorem compat_iff_lookup {a b : SortedFinMap K V} :
    PCM.Compat a b ↔ ∀ k, PCM.Compat (a.lookup k) (b.lookup k) := by
  unfold PCM.Compat
  constructor
  · intro h k
    cases hm : PCM.op a b with
    | none => rw [hm] at h; contradiction
    | some c => rw [op_lookup hm k]; rfl
  · intro h
    cases hm : PCM.op a b with
    | some _ => rfl
    | none =>
      obtain ⟨k, hk⟩ := op_eq_none_iff.mp hm
      have hk' := h k
      rw [hk] at hk'; contradiction

theorem fpu_singleton {k : K} {v1 v2 : V} (hv : PCM.FPU v1 v2) :
    PCM.FPU (singleton k v1) (singleton k v2) := by
  intro f r h
  cases h2 : merge? (singleton k v2) f with
  | some r' => exact ⟨r', h2⟩
  | none =>
    obtain ⟨k', hk'⟩ := merge?_eq_none_elim h2
    cases LinOrd.lt_trichotomy k' k with
    | inl hlt =>
      rw [lookup_singleton_ne (LinOrd.ne_of_lt hlt), PCM.op_unit_left] at hk'
      contradiction
    | inr hrest =>
      cases hrest with
      | inr hgt =>
        rw [lookup_singleton_ne (LinOrd.ne_of_lt hgt).symm, PCM.op_unit_left] at hk'
        contradiction
      | inl heq =>
        subst heq
        rw [lookup_singleton_eq] at hk'
        have h1 := op_lookup h k'
        rw [lookup_singleton_eq] at h1
        obtain ⟨rv', hrv'⟩ := hv (f.lookup k') (r.lookup k') h1
        rw [hk'] at hrv'
        contradiction

theorem exclusive_singleton {k : K} {v : V} (hv : PCM.Exclusive v)
    {f r : SortedFinMap K V} (h : PCM.op (singleton k v) f = some r) :
    f.lookup k = PCM.unit := by
  have hk := op_lookup h k
  rw [lookup_singleton_eq] at hk
  exact hv (f.lookup k) (r.lookup k) hk

theorem op_singleton_same (k : K) {v1 v2 v : V} (h : PCM.op v1 v2 = some v) :
    PCM.op (singleton k v1) (singleton k v2) = some (singleton k v) := by
  cases hm : PCM.op (singleton k v1) (singleton k v2) with
  | none =>
    obtain ⟨k', hk'⟩ := op_eq_none_iff.mp hm
    cases LinOrd.lt_trichotomy k' k with
    | inl hlt =>
      rw [lookup_singleton_ne (LinOrd.ne_of_lt hlt), PCM.op_unit_left] at hk'
      contradiction
    | inr hrest =>
      cases hrest with
      | inr hgt =>
        rw [lookup_singleton_ne (LinOrd.ne_of_lt hgt).symm, PCM.op_unit_left] at hk'
        contradiction
      | inl heq =>
        subst heq
        rw [lookup_singleton_eq, lookup_singleton_eq, h] at hk'
        contradiction
  | some c =>
    apply congrArg some
    apply ext
    intro k'
    have hk := op_lookup hm k'
    cases LinOrd.lt_trichotomy k' k with
    | inl hlt =>
      have hne := LinOrd.ne_of_lt hlt
      rw [lookup_singleton_ne hne, lookup_singleton_ne hne, PCM.op_unit_left] at hk
      rw [lookup_singleton_ne hne]
      exact (Option.some.inj hk).symm
    | inr hrest =>
      cases hrest with
      | inr hgt =>
        have hne := (LinOrd.ne_of_lt hgt).symm
        rw [lookup_singleton_ne hne, lookup_singleton_ne hne, PCM.op_unit_left] at hk
        rw [lookup_singleton_ne hne]
        exact (Option.some.inj hk).symm
      | inl heq =>
        subst heq
        rw [lookup_singleton_eq, lookup_singleton_eq, h] at hk
        rw [lookup_singleton_eq]
        exact (Option.some.inj hk).symm

theorem lookup_cancel_at {a b c r : SortedFinMap K V} {k : K}
    (hcancel : ∀ x y z, PCM.op x (c.lookup k) = some z → PCM.op y (c.lookup k) = some z → x = y)
    (hac : PCM.op a c = some r) (hbc : PCM.op b c = some r) :
    a.lookup k = b.lookup k :=
  hcancel (a.lookup k) (b.lookup k) (r.lookup k) (op_lookup hac k) (op_lookup hbc k)

/-! ### Contiguous Strictly-Monotone Range Builders -/

/-- Build ascending entries `[(mkKey lo, v), ..., (mkKey (lo + n - 1), v)]`. -/
def rangeEntries (mkKey : Nat → K) (lo : Nat) : Nat → V → List (K × V)
  | 0, _     => []
  | n + 1, v => (mkKey lo, v) :: rangeEntries mkKey (lo + 1) n v

omit [LinOrd K] [PCM V] [DecidableEq V] in
theorem rangeEntries_mem (mkKey : Nat → K) (lo n : Nat) (v : V) {p : K × V}
    (hp : p ∈ rangeEntries mkKey lo n v) :
    ∃ i, lo ≤ i ∧ i < lo + n ∧ p = (mkKey i, v) := by
  induction n generalizing lo with
  | zero => exact nomatch hp
  | succ m ih =>
    cases List.mem_cons.mp hp with
    | inl heq =>
      exact ⟨lo, Nat.le_refl lo, Nat.lt_of_lt_of_le (Nat.lt_succ_self lo)
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) lo), heq⟩
    | inr hmem =>
      obtain ⟨i, h1, h2, hp'⟩ := ih (lo + 1) hmem
      have hsum : lo + 1 + m = lo + (m + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 m]
      exact ⟨i, Nat.le_trans (Nat.le_succ lo) h1, hsum ▸ h2, hp'⟩

omit [PCM V] [DecidableEq V] in
theorem rangeEntries_sorted (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo n : Nat) (v : V) :
    (rangeEntries mkKey lo n v).Pairwise (fun a b => LinOrd.lt a.1 b.1) := by
  induction n generalizing lo with
  | zero => exact .nil
  | succ m ih =>
    apply List.pairwise_cons.mpr
    refine ⟨fun p hp => ?_, ih (lo + 1)⟩
    obtain ⟨i, h1, _, hp'⟩ := rangeEntries_mem mkKey (lo + 1) m v hp
    subst hp'
    exact hmono (Nat.lt_of_lt_of_le (Nat.lt_succ_self lo) h1)

omit [LinOrd K] [DecidableEq V] in
theorem rangeEntries_noEmpty (mkKey : Nat → K) (lo n : Nat) {v : V} (hv : v ≠ PCM.unit) :
    ∀ p ∈ rangeEntries mkKey lo n v, p.2 ≠ PCM.unit := by
  intro p hp
  obtain ⟨_, _, _, rfl⟩ := rangeEntries_mem mkKey lo n v hp
  exact hv

/-- Constructive membership check for `k ∈ { mkKey i | lo ≤ i < lo + n }`. -/
def inRange (mkKey : Nat → K) (lo : Nat) : Nat → K → Bool
  | 0, _     => false
  | n + 1, k =>
    if LinOrd.lt (mkKey lo) k then inRange mkKey (lo + 1) n k
    else if LinOrd.lt k (mkKey lo) then false
    else true

omit [DecidableEq V] in
theorem lookupList_rangeEntries (mkKey : Nat → K) (lo n : Nat) (v : V) (k : K) :
    lookupList (rangeEntries mkKey lo n v) k = if inRange mkKey lo n k then v else PCM.unit := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    unfold rangeEntries lookupList inRange
    split
    · exact ih (lo + 1)
    · split <;> rfl

omit [PCM V] [DecidableEq V] in
theorem inRange_eq_true_iff (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo n : Nat) (k : K) :
    inRange mkKey lo n k = true ↔ ∃ i, lo ≤ i ∧ i < lo + n ∧ k = mkKey i := by
  induction n generalizing lo with
  | zero =>
    constructor
    · intro h; contradiction
    · rintro ⟨i, h1, h2, _⟩
      rw [Nat.add_zero] at h2
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl lo)
  | succ m ih =>
    have hsum : lo + 1 + m = lo + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
    unfold inRange
    split
    · rename_i hlt
      rw [ih (lo + 1)]
      constructor
      · rintro ⟨i, h1, h2, rfl⟩
        exact ⟨i, Nat.le_trans (Nat.le_succ lo) h1, hsum ▸ h2, rfl⟩
      · rintro ⟨i, h1, h2, rfl⟩
        have hne : lo ≠ i := fun h => by subst h; exact LinOrd.lt_irrefl _ hlt
        exact ⟨i, Nat.lt_of_le_of_ne h1 hne, hsum.symm ▸ h2, rfl⟩
    · split
      · rename_i _ hlt
        constructor
        · intro h; contradiction
        · rintro ⟨i, h1, _, rfl⟩
          cases Nat.eq_or_lt_of_le h1 with
          | inl heq => subst heq; exact False.elim (LinOrd.lt_irrefl _ hlt)
          | inr hgt => exact False.elim (LinOrd.lt_asymm (hmono hgt) hlt)
      · rename_i h1 h2
        have heq : k = mkKey lo := (LinOrd.eq_of_not_lt_of_not_lt h1 h2).symm
        exact ⟨fun _ => ⟨lo, Nat.le_refl lo, Nat.lt_of_lt_of_le (Nat.lt_succ_self lo)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) lo), heq⟩, fun _ => rfl⟩

/-- Contiguous byte/index range `[lo, hi)` mapped uniformly to `v`. -/
def range (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo hi : Nat) (v : V) : SortedFinMap K V :=
  if h : v = PCM.unit then empty
  else ⟨rangeEntries mkKey lo (hi - lo) v,
        rangeEntries_sorted mkKey hmono lo (hi - lo) v,
        rangeEntries_noEmpty mkKey lo (hi - lo) h⟩

theorem lookup_range (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo hi : Nat) (v : V) (k : K) :
    (range mkKey hmono lo hi v).lookup k = if inRange mkKey lo (hi - lo) k then v else PCM.unit := by
  unfold range lookup
  split
  · rename_i hv; subst hv; split <;> rfl
  · exact lookupList_rangeEntries mkKey lo (hi - lo) v k

theorem lookup_range_in (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    {lo hi i : Nat} (h1 : lo ≤ i) (h2 : i < hi) (v : V) :
    (range mkKey hmono lo hi v).lookup (mkKey i) = v := by
  rw [lookup_range]
  have hle : lo ≤ hi := Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)
  have hin : inRange mkKey lo (hi - lo) (mkKey i) = true :=
    (inRange_eq_true_iff mkKey hmono lo (hi - lo) (mkKey i)).mpr
      ⟨i, h1, (Nat.add_sub_of_le hle).symm ▸ h2, rfl⟩
  rw [hin]; rfl

theorem lookup_range_out (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    {lo hi : Nat} {k : K} (hout : ∀ i, lo ≤ i → i < hi → k ≠ mkKey i) (v : V) :
    (range mkKey hmono lo hi v).lookup k = PCM.unit := by
  rw [lookup_range]
  cases hin : inRange mkKey lo (hi - lo) k with
  | false => rfl
  | true =>
    obtain ⟨i, h1, h2, rfl⟩ := (inRange_eq_true_iff mkKey hmono lo (hi - lo) k).mp hin
    have hlt_hi : i < hi := by
      cases Nat.le_total lo hi with
      | inl hle => rwa [Nat.add_sub_of_le hle] at h2
      | inr hge =>
        have h0 : hi - lo = 0 := Nat.sub_eq_zero_of_le hge
        rw [h0, Nat.add_zero] at h2
        exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl lo)
    exact absurd rfl (hout i h1 hlt_hi)

theorem range_empty (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (p : Nat) (v : V) :
    range mkKey hmono p p v = empty := by
  unfold range empty
  split
  · rfl
  · have h0 : p - p = 0 := Nat.sub_self p
    apply ext
    intro k
    change lookupList (rangeEntries mkKey p (p - p) v) k = PCM.unit
    rw [h0]; rfl

theorem range_singleton (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo : Nat) (v : V) :
    range mkKey hmono lo (lo + 1) v = singleton (mkKey lo) v := by
  unfold range singleton
  split
  · rfl
  · have h1 : (lo + 1) - lo = 1 := by rw [Nat.add_comm, Nat.add_sub_cancel]
    apply ext
    intro k
    change lookupList (rangeEntries mkKey lo (lo + 1 - lo) v) k = lookupList [(mkKey lo, v)] k
    rw [h1]; rfl

private theorem mergeList?_rangeEntries_split (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo n1 n2 : Nat) (v : V) :
    mergeList? (rangeEntries mkKey lo n1 v) (rangeEntries mkKey (lo + n1) n2 v) =
      some (rangeEntries mkKey lo (n1 + n2) v) := by
  induction n1 generalizing lo with
  | zero => rw [Nat.add_zero, Nat.zero_add]; rfl
  | succ m ih =>
    cases n2 with
    | zero => rw [Nat.add_zero]; rfl
    | succ k =>
      change mergeListAux (mergeList? (rangeEntries mkKey (lo + 1) m v))
               (mkKey lo) v (rangeEntries mkKey (lo + 1) m v)
               ((mkKey (lo + (m + 1)), v) :: rangeEntries mkKey (lo + (m + 1) + 1) k v) = _
      unfold mergeListAux
      have hlt : LinOrd.lt (mkKey lo) (mkKey (lo + (m + 1))) :=
        hmono (Nat.lt_of_lt_of_le (Nat.lt_succ_self lo)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) lo))
      simp only [hlt, ↓reduceIte]
      have harg : lo + (m + 1) = (lo + 1) + m := by rw [Nat.add_assoc, Nat.add_comm 1 m]
      have hrec : mergeList? (rangeEntries mkKey (lo + 1) m v)
            (rangeEntries mkKey (lo + (m + 1)) (k + 1) v) =
          some (rangeEntries mkKey (lo + 1) (m + (k + 1)) v) := by
        rw [harg]; exact ih (lo + 1)
      change (mergeList? (rangeEntries mkKey (lo + 1) m v)
                (rangeEntries mkKey (lo + (m + 1)) (k + 1) v)).map ((mkKey lo, v) :: ·) = _
      rw [hrec]
      have hlen : m + (k + 1) + 1 = (m + 1) + (k + 1) := by
        rw [Nat.add_assoc, Nat.add_comm (k + 1) 1, ← Nat.add_assoc]
      change some ((mkKey lo, v) :: rangeEntries mkKey (lo + 1) (m + (k + 1)) v) =
             some (rangeEntries mkKey lo ((m + 1) + (k + 1)) v)
      rw [← hlen]; rfl

/-- Horizontal range separation: `[lo, mid) • [mid, hi) = [lo, hi)` for `lo ≤ mid ≤ hi`. -/
theorem range_split (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (v : V) :
    PCM.op (range mkKey hmono lo mid v) (range mkKey hmono mid hi v) =
      some (range mkKey hmono lo hi v) := by
  by_cases hv : v = PCM.unit
  · subst hv
    simp only [range, ↓reduceDIte]
    exact PCM.op_unit_left (empty : SortedFinMap K V)
  · change merge? (range mkKey hmono lo mid v) (range mkKey hmono mid hi v) = _
    unfold merge?
    have hmid : lo + (mid - lo) = mid := Nat.add_sub_of_le h1
    have hlen : (mid - lo) + (hi - mid) = hi - lo := by
      have hadd := Nat.add_sub_of_le (Nat.le_trans h1 h2)
      have h3 : lo + ((mid - lo) + (hi - mid)) = lo + (hi - lo) := by
        rw [← Nat.add_assoc, hmid, Nat.add_sub_of_le h2, hadd]
      exact Nat.add_left_cancel h3
    have hml : mergeList? (range mkKey hmono lo mid v).entries (range mkKey hmono mid hi v).entries =
        some (rangeEntries mkKey lo (hi - lo) v) := by
      simp only [range, hv, ↓reduceDIte]
      have hsp := mergeList?_rangeEntries_split mkKey hmono lo (mid - lo) (hi - mid) v
      rw [hmid, hlen] at hsp
      exact hsp
    split
    · rename_i hnone; rw [hml] at hnone; contradiction
    · rename_i l hl
      rw [hml] at hl
      injection hl with hlEq
      apply congrArg some
      apply ext
      intro k
      change lookupList l k = (range mkKey hmono lo hi v).lookup k
      rw [← hlEq]
      simp only [range, lookup, hv, ↓reduceDIte]

private theorem mergeList?_rangeEntries_op (mkKey : Nat → K) (lo n : Nat)
    {v1 v2 v : V} (hop : PCM.op v1 v2 = some v) :
    mergeList? (rangeEntries mkKey lo n v1) (rangeEntries mkKey lo n v2) =
      some (if v = PCM.unit then [] else rangeEntries mkKey lo n v) := by
  induction n generalizing lo with
  | zero => split <;> rfl
  | succ m ih =>
    change mergeListAux (mergeList? (rangeEntries mkKey (lo + 1) m v1))
             (mkKey lo) v1 (rangeEntries mkKey (lo + 1) m v1)
             ((mkKey lo, v2) :: rangeEntries mkKey (lo + 1) m v2) = _
    unfold mergeListAux
    have hirr : ¬ LinOrd.lt (mkKey lo) (mkKey lo) := LinOrd.lt_irrefl _
    simp only [hirr, ↓reduceIte, hop]
    by_cases hv : v = PCM.unit
    · simp only [hv, ↓reduceIte]
      have hrec := ih (lo + 1)
      simp only [hv, ↓reduceIte] at hrec
      exact hrec
    · simp only [hv, ↓reduceIte]
      have hrec := ih (lo + 1)
      simp only [hv, ↓reduceIte] at hrec
      rw [hrec]
      rfl

/-- Vertical share separation: `[lo, hi)@v1 • [lo, hi)@v2 = [lo, hi)@(v1 • v2)`. -/
theorem range_op (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo hi : Nat) {v1 v2 v : V} (hop : PCM.op v1 v2 = some v) :
    PCM.op (range mkKey hmono lo hi v1) (range mkKey hmono lo hi v2) =
      some (range mkKey hmono lo hi v) := by
  by_cases hv1 : v1 = PCM.unit
  · subst hv1
    rw [PCM.op_unit_left] at hop
    injection hop with hv2; subst hv2
    simp only [range, ↓reduceDIte]
    exact PCM.op_unit_left _
  · by_cases hv2 : v2 = PCM.unit
    · subst hv2
      rw [PCM.op_unit_right] at hop
      injection hop with hv1'; subst hv1'
      simp only [range, ↓reduceDIte]
      exact PCM.op_unit_right _
    · change merge? (range mkKey hmono lo hi v1) (range mkKey hmono lo hi v2) = _
      unfold merge?
      have hml : mergeList? (range mkKey hmono lo hi v1).entries (range mkKey hmono lo hi v2).entries =
          some (if v = PCM.unit then [] else rangeEntries mkKey lo (hi - lo) v) := by
        simp only [range, hv1, hv2, ↓reduceDIte]
        exact mergeList?_rangeEntries_op mkKey lo (hi - lo) hop
      split
      · rename_i hnone; rw [hml] at hnone; contradiction
      · rename_i l hl
        rw [hml] at hl
        injection hl with hlEq
        apply congrArg some
        apply ext
        intro k
        change lookupList l k = (range mkKey hmono lo hi v).lookup k
        rw [← hlEq]
        by_cases hv : v = PCM.unit
        · subst hv
          simp only [range, lookup, empty, ↓reduceIte, ↓reduceDIte]
        · simp only [range, lookup, hv, ↓reduceIte, ↓reduceDIte]

/-- Range-wide frame-preserving update lifted from `PCM.FPU v1 v2`. -/
theorem range_fpu (mkKey : Nat → K)
    (hmono : ∀ {i j}, i < j → LinOrd.lt (mkKey i) (mkKey j))
    (lo hi : Nat) {v1 v2 : V} (hv : PCM.FPU v1 v2) :
    PCM.FPU (range mkKey hmono lo hi v1) (range mkKey hmono lo hi v2) := by
  intro f r h
  cases h2 : merge? (range mkKey hmono lo hi v2) f with
  | some r' => exact ⟨r', h2⟩
  | none =>
    obtain ⟨k, hk⟩ := merge?_eq_none_elim h2
    rw [lookup_range] at hk
    cases hin : inRange mkKey lo (hi - lo) k with
    | false =>
      rw [hin] at hk
      change PCM.op PCM.unit (f.lookup k) = none at hk
      rw [PCM.op_unit_left] at hk
      contradiction
    | true =>
      rw [hin] at hk
      change PCM.op v2 (f.lookup k) = none at hk
      have h1 := op_lookup h k
      rw [lookup_range, hin] at h1
      change PCM.op v1 (f.lookup k) = some (r.lookup k) at h1
      obtain ⟨rv', hrv'⟩ := hv (f.lookup k) (r.lookup k) h1
      rw [hk] at hrv'
      contradiction

end SortedFinMap

/-! ## 6b. Canonical `SortedMap` for arbitrary values -/

/-- Canonical strictly ascending association map `K → Option V` without any `[PCM V]`
    or `[DecidableEq K]` constraint (preserves `0`-valued or non-PCM entries cleanly). -/
structure SortedMap (K V : Type) [LinOrd K] where
  entries : List (K × V)
  sorted  : entries.Pairwise (fun a b => LinOrd.lt a.1 b.1)

instance {K V : Type} [DecidableEq K] [DecidableEq V] [LinOrd K] :
    DecidableEq (SortedMap K V) := fun a b =>
  match decEq a.entries b.entries with
  | isTrue h => isTrue (by cases a; cases b; dsimp only at h; subst h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg SortedMap.entries heq))

instance {K V : Type} [Repr K] [Repr V] [LinOrd K] : Repr (SortedMap K V) where
  reprPrec m p := reprPrec m.entries p

namespace SortedMap

variable {K V W : Type} [LinOrd K]

def empty : SortedMap K V := ⟨[], .nil⟩

def findList? : List (K × V) → K → Option V
  | [], _ => none
  | (k', v) :: rest, k =>
    if LinOrd.lt k' k then findList? rest k
    else if LinOrd.lt k k' then none
    else some v

def find? (m : SortedMap K V) (k : K) : Option V :=
  findList? m.entries k

private theorem findList?_lt_head {k k' : K} {v : V} {rest : List (K × V)} (hlt : LinOrd.lt k k') :
    findList? ((k', v) :: rest) k = none := by
  have hn : ¬ LinOrd.lt k' k := LinOrd.lt_asymm hlt
  change (if LinOrd.lt k' k then findList? rest k else if LinOrd.lt k k' then none else some v) = none
  simp only [hn, hlt, ↓reduceIte]

private theorem findList?_eq_head (k : K) (v : V) (rest : List (K × V)) :
    findList? ((k, v) :: rest) k = some v := by
  have hn : ¬ LinOrd.lt k k := LinOrd.lt_irrefl k
  change (if LinOrd.lt k k then findList? rest k else if LinOrd.lt k k then none else some v) = some v
  simp only [hn, ↓reduceIte]

private theorem findList?_gt_head {k k' : K} {v : V} {rest : List (K × V)} (hgt : LinOrd.lt k' k) :
    findList? ((k', v) :: rest) k = findList? rest k := by
  change (if LinOrd.lt k' k then findList? rest k else if LinOrd.lt k k' then none else some v) = findList? rest k
  simp only [hgt, ↓reduceIte]

private theorem findList?_of_lt_all {k : K} {l : List (K × V)}
    (h : ∀ p ∈ l, LinOrd.lt k p.1) : findList? l k = none := by
  cases l with
  | nil => rfl
  | cons p rest => exact findList?_lt_head (h p List.mem_cons_self)

private theorem entries_ext_of_findList? :
    ∀ {l1 l2 : List (K × V)},
      l1.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      l2.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (∀ k, findList? l1 k = findList? l2 k) →
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], (k2, v2) :: r2, _, _, heq => by
    have hk := heq k2; rw [findList?_eq_head] at hk; cases hk
  | (k1, v1) :: r1, [], _, _, heq => by
    have hk := heq k1; rw [findList?_eq_head] at hk; cases hk
  | (k1, v1) :: r1, (k2, v2) :: r2, hs1, hs2, heq => by
    cases hs1 with
    | cons hlt1 hr1 =>
      cases hs2 with
      | cons hlt2 hr2 =>
        cases LinOrd.lt_trichotomy k1 k2 with
        | inl hlt =>
          have hk := heq k1
          rw [findList?_eq_head, findList?_lt_head hlt] at hk; cases hk
        | inr hrest =>
          cases hrest with
          | inr hgt =>
            have hk := heq k2
            rw [findList?_lt_head hgt, findList?_eq_head] at hk; cases hk
          | inl hkEq =>
            subst hkEq
            have hv : v1 = v2 := by
              have hk := heq k1
              rw [findList?_eq_head, findList?_eq_head] at hk
              exact Option.some.inj hk
            subst hv
            congr 1
            apply entries_ext_of_findList? hr1 hr2
            intro k
            cases LinOrd.lt_trichotomy k k1 with
            | inl hlt =>
              rw [findList?_of_lt_all (fun p hp => LinOrd.lt_trans hlt (hlt1 p hp)),
                  findList?_of_lt_all (fun p hp => LinOrd.lt_trans hlt (hlt2 p hp))]
            | inr hr =>
              cases hr with
              | inl e =>
                subst e
                rw [findList?_of_lt_all hlt1, findList?_of_lt_all hlt2]
              | inr hgt =>
                have hk := heq k
                rw [findList?_gt_head hgt, findList?_gt_head hgt] at hk
                exact hk

theorem ext {a b : SortedMap K V} (h : ∀ k, a.find? k = b.find? k) : a = b := by
  cases a; cases b
  have he := entries_ext_of_findList? ‹_› ‹_› h
  subst he; rfl

theorem find?_empty (k : K) : (empty : SortedMap K V).find? k = none := rfl

def insertList (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if LinOrd.lt k' k then (k', v') :: insertList k v rest
    else if LinOrd.lt k k' then (k, v) :: (k', v') :: rest
    else (k, v) :: rest

private theorem mem_insertList_key {k : K} {v : V} :
    ∀ {l : List (K × V)} {p : K × V}, p ∈ insertList k v l → p.1 = k ∨ ∃ v0, (p.1, v0) ∈ l
  | [], p, hp => by
    cases List.mem_cons.mp hp with
    | inl e => subst e; exact Or.inl rfl
    | inr h => cases h
  | (k', v') :: rest, p, hp => by
    unfold insertList at hp
    split at hp
    · cases List.mem_cons.mp hp with
      | inl e => subst e; exact Or.inr ⟨v', List.mem_cons_self⟩
      | inr hm =>
        cases mem_insertList_key hm with
        | inl e => exact Or.inl e
        | inr h => obtain ⟨v0, hv0⟩ := h; exact Or.inr ⟨v0, List.mem_cons_of_mem _ hv0⟩
    · split at hp
      · cases List.mem_cons.mp hp with
        | inl e => subst e; exact Or.inl rfl
        | inr hm => exact Or.inr ⟨p.2, hm⟩
      · cases List.mem_cons.mp hp with
        | inl e => subst e; exact Or.inl rfl
        | inr hm => exact Or.inr ⟨p.2, List.mem_cons_of_mem _ hm⟩

private theorem insertList_sorted (k : K) (v : V) :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (insertList k v l).Pairwise (fun a b => LinOrd.lt a.1 b.1)
  | [], _ => pairwise_singleton' _
  | (k', v') :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      unfold insertList
      split
      · rename_i hgt
        refine .cons ?_ (insertList_sorted k v hr)
        intro p hp
        cases mem_insertList_key hp with
        | inl e => exact e ▸ hgt
        | inr h => obtain ⟨v0, hv0⟩ := h; exact hlt (p.1, v0) hv0
      · split
        · rename_i _ hlt'
          refine .cons ?_ (.cons hlt hr)
          intro p hp
          cases List.mem_cons.mp hp with
          | inl e => subst e; exact hlt'
          | inr hm => exact LinOrd.lt_trans hlt' (hlt p hm)
        · rename_i h1 h2
          have heq : k' = k := LinOrd.eq_of_not_lt_of_not_lt h1 h2
          subst heq
          exact .cons hlt hr

def insert (m : SortedMap K V) (k : K) (v : V) : SortedMap K V :=
  ⟨insertList k v m.entries, insertList_sorted k v m.sorted⟩

private theorem findList?_insertList_same (k : K) (v : V) :
    ∀ (l : List (K × V)), findList? (insertList k v l) k = some v
  | [] => findList?_eq_head k v []
  | (k', v') :: rest => by
    unfold insertList
    split
    · rename_i hgt
      rw [findList?_gt_head hgt]; exact findList?_insertList_same k v rest
    · split
      · exact findList?_eq_head k v _
      · exact findList?_eq_head k v _

private theorem findList?_insertList_ne {k k0 : K} (v : V) (hne : k0 ≠ k) :
    ∀ (l : List (K × V)), findList? (insertList k v l) k0 = findList? l k0
  | [] => by
    unfold insertList
    cases LinOrd.lt_trichotomy k0 k with
    | inl hlt => exact findList?_lt_head hlt
    | inr hr =>
      cases hr with
      | inl e => exact absurd e hne
      | inr hgt => exact findList?_gt_head hgt
  | (k', v') :: rest => by
    unfold insertList
    split
    · rename_i hgt
      cases LinOrd.lt_trichotomy k' k0 with
      | inl h1 => rw [findList?_gt_head h1, findList?_gt_head h1]; exact findList?_insertList_ne v hne rest
      | inr hr =>
        cases hr with
        | inl e => subst e; rw [findList?_eq_head, findList?_eq_head]
        | inr h2 => rw [findList?_lt_head h2, findList?_lt_head h2]
    · split
      · rename_i _ hlt'
        cases LinOrd.lt_trichotomy k0 k with
        | inl h1 => rw [findList?_lt_head h1, findList?_lt_head (LinOrd.lt_trans h1 hlt')]
        | inr hr =>
          cases hr with
          | inl e => exact absurd e hne
          | inr h2 => rw [findList?_gt_head h2]
      · rename_i h1 h2
        have heq : k' = k := LinOrd.eq_of_not_lt_of_not_lt h1 h2
        subst heq
        cases LinOrd.lt_trichotomy k0 k' with
        | inl hlt0 => rw [findList?_lt_head hlt0, findList?_lt_head hlt0]
        | inr hr =>
          cases hr with
          | inl e => exact absurd e hne
          | inr hgt0 => rw [findList?_gt_head hgt0, findList?_gt_head hgt0]

theorem find?_insert_same (m : SortedMap K V) (k : K) (v : V) :
    (m.insert k v).find? k = some v :=
  findList?_insertList_same k v m.entries

theorem find?_insert_ne (m : SortedMap K V) {k k0 : K} (v : V) (hne : k0 ≠ k) :
    (m.insert k v).find? k0 = m.find? k0 :=
  findList?_insertList_ne v hne m.entries

def eraseList (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (k', v') :: rest =>
    if LinOrd.lt k' k then (k', v') :: eraseList k rest
    else if LinOrd.lt k k' then (k', v') :: rest
    else rest

private theorem mem_eraseList_sub {k : K} :
    ∀ {l : List (K × V)} {p : K × V}, p ∈ eraseList k l → p ∈ l
  | [], _, h => nomatch h
  | (k', v') :: rest, p, hp => by
    unfold eraseList at hp
    split at hp
    · cases List.mem_cons.mp hp with
      | inl e => subst e; exact List.mem_cons_self
      | inr hm => exact List.mem_cons_of_mem _ (mem_eraseList_sub hm)
    · split at hp
      · exact hp
      · exact List.mem_cons_of_mem _ hp

private theorem eraseList_sorted (k : K) :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (eraseList k l).Pairwise (fun a b => LinOrd.lt a.1 b.1)
  | [], _ => .nil
  | (k', v') :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      unfold eraseList
      split
      · exact .cons (fun p hp => hlt p (mem_eraseList_sub hp)) (eraseList_sorted k hr)
      · split
        · exact .cons hlt hr
        · exact hr

def erase (m : SortedMap K V) (k : K) : SortedMap K V :=
  ⟨eraseList k m.entries, eraseList_sorted k m.sorted⟩

private theorem findList?_eraseList_same (k : K) :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      findList? (eraseList k l) k = none
  | [], _ => rfl
  | (k', v') :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      unfold eraseList
      split
      · rename_i hgt
        rw [findList?_gt_head hgt]; exact findList?_eraseList_same k hr
      · split
        · rename_i _ hlt'
          exact findList?_lt_head hlt'
        · rename_i h1 h2
          have heq : k' = k := LinOrd.eq_of_not_lt_of_not_lt h1 h2
          subst heq
          exact findList?_of_lt_all hlt

private theorem findList?_eraseList_ne {k k0 : K} (hne : k0 ≠ k) :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      findList? (eraseList k l) k0 = findList? l k0
  | [], _ => rfl
  | (k', v') :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      unfold eraseList
      split
      · rename_i hgt
        cases LinOrd.lt_trichotomy k' k0 with
        | inl h1 => rw [findList?_gt_head h1, findList?_gt_head h1]; exact findList?_eraseList_ne hne hr
        | inr hr' =>
          cases hr' with
          | inl e => subst e; rw [findList?_eq_head, findList?_eq_head]
          | inr h2 => rw [findList?_lt_head h2, findList?_lt_head h2]
      · split
        · rfl
        · rename_i h1 h2
          have heq : k' = k := LinOrd.eq_of_not_lt_of_not_lt h1 h2
          subst heq
          cases LinOrd.lt_trichotomy k0 k' with
          | inl hlt0 =>
            rw [findList?_lt_head hlt0]
            exact findList?_of_lt_all (fun p hp => LinOrd.lt_trans hlt0 (hlt p hp))
          | inr hr' =>
            cases hr' with
            | inl e => exact absurd e hne
            | inr hgt0 => rw [findList?_gt_head hgt0]

theorem find?_erase_same (m : SortedMap K V) (k : K) :
    (m.erase k).find? k = none :=
  findList?_eraseList_same k m.sorted

theorem find?_erase_ne (m : SortedMap K V) {k k0 : K} (hne : k0 ≠ k) :
    (m.erase k).find? k0 = m.find? k0 :=
  findList?_eraseList_ne hne m.sorted

def mapWithKeyList (f : K → V → W) : List (K × V) → List (K × W)
  | [] => []
  | (k, v) :: rest => (k, f k v) :: mapWithKeyList f rest

omit [LinOrd K] in
private theorem mem_mapWithKeyList_key {f : K → V → W} :
    ∀ {l : List (K × V)} {p : K × W}, p ∈ mapWithKeyList f l → ∃ v, (p.1, v) ∈ l
  | [], _, hp => nomatch hp
  | (k, v) :: rest, p, hp => by
    cases List.mem_cons.mp hp with
    | inl e => subst e; exact ⟨v, List.mem_cons_self⟩
    | inr hm =>
      obtain ⟨v0, hv0⟩ := mem_mapWithKeyList_key hm
      exact ⟨v0, List.mem_cons_of_mem _ hv0⟩

private theorem mapWithKeyList_sorted (f : K → V → W) :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (mapWithKeyList f l).Pairwise (fun a b => LinOrd.lt a.1 b.1)
  | [], _ => .nil
  | (k, v) :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      refine .cons ?_ (mapWithKeyList_sorted f hr)
      intro p hp
      obtain ⟨v0, hv0⟩ := mem_mapWithKeyList_key hp
      exact hlt (p.1, v0) hv0

def mapWithKey (f : K → V → W) (m : SortedMap K V) : SortedMap K W :=
  ⟨mapWithKeyList f m.entries, mapWithKeyList_sorted f m.sorted⟩

def mapVals (f : V → W) (m : SortedMap K V) : SortedMap K W :=
  m.mapWithKey (fun _ v => f v)

def dom (m : SortedMap K V) : List K :=
  m.entries.map Prod.fst

private theorem findList?_mapWithKeyList (f : K → V → W) (k : K) :
    ∀ (l : List (K × V)), findList? (mapWithKeyList f l) k = (findList? l k).map (f k)
  | [] => rfl
  | (k', v) :: rest => by
    unfold mapWithKeyList findList?
    split
    · exact findList?_mapWithKeyList f k rest
    · split
      · rfl
      · rename_i h1 h2
        have heq : k' = k := LinOrd.eq_of_not_lt_of_not_lt h1 h2
        subst heq
        rfl

theorem find?_mapWithKey (f : K → V → W) (m : SortedMap K V) (k : K) :
    (m.mapWithKey f).find? k = (m.find? k).map (f k) :=
  findList?_mapWithKeyList f k m.entries

theorem find?_mapVals (f : V → W) (m : SortedMap K V) (k : K) :
    (m.mapVals f).find? k = (m.find? k).map f :=
  findList?_mapWithKeyList (fun _ v => f v) k m.entries

private theorem findList?_eq_some_iff_mem {k : K} {v : V} :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (findList? l k = some v ↔ (k, v) ∈ l)
  | [], _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | (k', v') :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      cases LinOrd.lt_trichotomy k' k with
      | inl hgt =>
        rw [findList?_gt_head hgt, findList?_eq_some_iff_mem hr]
        constructor
        · exact List.mem_cons_of_mem _
        · intro hm
          cases List.mem_cons.mp hm with
          | inl heq =>
            have hk : k = k' := congrArg Prod.fst heq
            subst hk
            exact absurd hgt (LinOrd.lt_irrefl _)
          | inr h => exact h
      | inr hrest =>
        cases hrest with
        | inl heq =>
          subst heq
          rw [findList?_eq_head]
          constructor
          · intro h
            have hv : v' = v := Option.some.inj h
            subst hv
            exact List.mem_cons_self
          · intro hm
            cases List.mem_cons.mp hm with
            | inl h =>
              have hv : v = v' := congrArg Prod.snd h
              subst hv; rfl
            | inr h => exact absurd (hlt (k', v) h) (LinOrd.lt_irrefl _)
        | inr hlt' =>
          rw [findList?_lt_head hlt']
          constructor
          · intro h; cases h
          · intro hm
            cases List.mem_cons.mp hm with
            | inl h =>
              have hk : k = k' := congrArg Prod.fst h
              subst hk
              exact absurd hlt' (LinOrd.lt_irrefl _)
            | inr h =>
              exact absurd (LinOrd.lt_trans hlt' (hlt (k, v) h)) (LinOrd.lt_irrefl _)

theorem find?_eq_some_iff_mem (m : SortedMap K V) (k : K) (v : V) :
    m.find? k = some v ↔ (k, v) ∈ m.entries :=
  findList?_eq_some_iff_mem m.sorted

omit [LinOrd K] in
private theorem mem_map_fst_iff {k : K} :
    ∀ {l : List (K × V)}, k ∈ l.map Prod.fst ↔ ∃ v, (k, v) ∈ l
  | [] => ⟨(fun h => nomatch h), (fun ⟨_, h⟩ => nomatch h)⟩
  | (k', v') :: rest => by
    constructor
    · intro hm
      cases List.mem_cons.mp hm with
      | inl heq => subst heq; exact ⟨v', List.mem_cons_self⟩
      | inr hr =>
        obtain ⟨v, hv⟩ := mem_map_fst_iff.mp hr
        exact ⟨v, List.mem_cons_of_mem _ hv⟩
    · rintro ⟨v, hv⟩
      cases List.mem_cons.mp hv with
      | inl heq =>
        have hk : k = k' := congrArg Prod.fst heq
        subst hk; exact List.mem_cons_self
      | inr hr =>
        exact List.mem_cons_of_mem _ (mem_map_fst_iff.mpr ⟨v, hr⟩)

theorem mem_dom_iff (m : SortedMap K V) (k : K) :
    k ∈ m.dom ↔ (m.find? k).isSome = true := by
  constructor
  · intro hm
    obtain ⟨v, hv⟩ := mem_map_fst_iff.mp hm
    rw [(find?_eq_some_iff_mem m k v).mpr hv]
    rfl
  · intro hs
    cases hf : m.find? k with
    | none => rw [hf] at hs; cases hs
    | some v =>
      exact mem_map_fst_iff.mpr ⟨v, (find?_eq_some_iff_mem m k v).mp hf⟩

omit [LinOrd K] in
private theorem map_fst_mapWithKeyList (f : K → V → W) :
    ∀ (l : List (K × V)), (mapWithKeyList f l).map Prod.fst = l.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (map_fst_mapWithKeyList f rest)

theorem dom_mapWithKey (f : K → V → W) (m : SortedMap K V) :
    (m.mapWithKey f).dom = m.dom :=
  map_fst_mapWithKeyList f m.entries

private theorem dom_sorted_aux :
    ∀ {l : List (K × V)}, l.Pairwise (fun a b => LinOrd.lt a.1 b.1) →
      (l.map Prod.fst).Pairwise LinOrd.lt
  | [], _ => .nil
  | (_, _) :: rest, hs => by
    cases hs with
    | cons hlt hr =>
      refine .cons ?_ (dom_sorted_aux hr)
      intro k' hk'
      obtain ⟨v, hv⟩ := mem_map_fst_iff.mp hk'
      exact hlt (k', v) hv

theorem dom_sorted (m : SortedMap K V) : m.dom.Pairwise LinOrd.lt :=
  dom_sorted_aux m.sorted

theorem insert_insert_same (m : SortedMap K V) (k : K) (v1 v2 : V) :
    (m.insert k v1).insert k v2 = m.insert k v2 := by
  apply ext
  intro k0
  cases LinOrd.lt_trichotomy k0 k with
  | inl hlt =>
    have hne := LinOrd.ne_of_lt hlt
    rw [find?_insert_ne _ _ hne, find?_insert_ne _ _ hne, find?_insert_ne _ _ hne]
  | inr hr =>
    cases hr with
    | inl heq => subst heq; rw [find?_insert_same, find?_insert_same]
    | inr hgt =>
      have hne := (LinOrd.ne_of_lt hgt).symm
      rw [find?_insert_ne _ _ hne, find?_insert_ne _ _ hne, find?_insert_ne _ _ hne]

theorem insert_insert_comm (m : SortedMap K V) {k1 k2 : K} (hne : k1 ≠ k2) (v1 v2 : V) :
    (m.insert k1 v1).insert k2 v2 = (m.insert k2 v2).insert k1 v1 := by
  apply ext
  intro k0
  cases LinOrd.lt_trichotomy k0 k1 with
  | inl hlt1 =>
    have hne1 := LinOrd.ne_of_lt hlt1
    cases LinOrd.lt_trichotomy k0 k2 with
    | inl hlt2 =>
      have hne2 := LinOrd.ne_of_lt hlt2
      rw [find?_insert_ne _ _ hne2, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne2]
    | inr hr2 =>
      cases hr2 with
      | inl e2 => subst e2; rw [find?_insert_same, find?_insert_ne _ _ hne1, find?_insert_same]
      | inr hgt2 =>
        have hne2 := (LinOrd.ne_of_lt hgt2).symm
        rw [find?_insert_ne _ _ hne2, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne2]
  | inr hr1 =>
    cases hr1 with
    | inl e1 => subst e1; rw [find?_insert_ne _ _ hne, find?_insert_same, find?_insert_same]
    | inr hgt1 =>
      have hne1 := (LinOrd.ne_of_lt hgt1).symm
      cases LinOrd.lt_trichotomy k0 k2 with
      | inl hlt2 =>
        have hne2 := LinOrd.ne_of_lt hlt2
        rw [find?_insert_ne _ _ hne2, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne2]
      | inr hr2 =>
        cases hr2 with
        | inl e2 => subst e2; rw [find?_insert_same, find?_insert_ne _ _ hne1, find?_insert_same]
        | inr hgt2 =>
          have hne2 := (LinOrd.ne_of_lt hgt2).symm
          rw [find?_insert_ne _ _ hne2, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne1, find?_insert_ne _ _ hne2]

theorem erase_insert_same (m : SortedMap K V) (k : K) (v : V) :
    (m.insert k v).erase k = m.erase k := by
  apply ext
  intro k0
  cases LinOrd.lt_trichotomy k0 k with
  | inl hlt =>
    have hne := LinOrd.ne_of_lt hlt
    rw [find?_erase_ne _ hne, find?_insert_ne _ _ hne, find?_erase_ne _ hne]
  | inr hr =>
    cases hr with
    | inl heq => subst heq; rw [find?_erase_same, find?_erase_same]
    | inr hgt =>
      have hne := (LinOrd.ne_of_lt hgt).symm
      rw [find?_erase_ne _ hne, find?_insert_ne _ _ hne, find?_erase_ne _ hne]

end SortedMap

/-! ## 7. Unified World Permission PCM (`WorldPerm`) -/

/-- Pointwise permissions over all LambekIR resources. -/
abbrev WorldPerm := SortedFinMap Key Perm

namespace WorldPerm

def empty : WorldPerm := SortedFinMap.empty

def slotPerm (ℓ off : Nat) (p : Perm) : WorldPerm :=
  SortedFinMap.singleton (.slot ℓ off) p

def slotRange (ℓ lo hi : Nat) (p : Perm) : WorldPerm :=
  SortedFinMap.range (Key.slot ℓ) (Key.slot_strictMono ℓ) lo hi p

def basePerm (ℓ : Nat) : WorldPerm :=
  SortedFinMap.singleton (.baseOwn ℓ) (.share .one)

def poolCapPerm (r : Nat) (p : Perm) : WorldPerm :=
  SortedFinMap.singleton (.poolCap r) p

def poolDeadPerm (r : Nat) (p : Perm) : WorldPerm :=
  SortedFinMap.singleton (.poolDead r) p

def reclaimPerm (r ℓ off : Nat) : WorldPerm :=
  SortedFinMap.singleton (.reclaim r ℓ off) (.share .one)

def reclaimRange (r ℓ lo hi : Nat) : WorldPerm :=
  SortedFinMap.range (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ) lo hi (.share .one)

def brandPerm (r : Nat) : WorldPerm :=
  SortedFinMap.singleton (.brand r) (.share .one)

def effectPerm (e : EffectKind) (tid : Nat := 0) : WorldPerm :=
  SortedFinMap.singleton (.effect e tid) (.share .one)

def featPerm (f : IsaFeat) : WorldPerm :=
  SortedFinMap.singleton (.feat f) .imm

def opaquePerm (oid tag : Nat) (p : Perm) : WorldPerm :=
  SortedFinMap.singleton (.opaqueCap oid tag) p

def stackTopPerm (tid frameId : Nat) : WorldPerm :=
  SortedFinMap.singleton (.stackTop tid frameId) (.share .one)

def stackFramePerm (ℓ : Loc) : WorldPerm :=
  SortedFinMap.singleton (.stackFrame ℓ) (.share .one)

def threadHandlePerm (tid : Nat) : WorldPerm :=
  SortedFinMap.singleton (.threadHandle tid) (.share .one)

/-! ### Byte-Range Laws (`slotRange` and `reclaimRange`) -/

theorem lookup_slotRange_eq (ℓ lo hi off : Nat) (p : Perm) :
    (slotRange ℓ lo hi p).lookup (.slot ℓ off) = if lo ≤ off ∧ off < hi then p else .empty := by
  by_cases h : lo ≤ off ∧ off < hi
  · simp only [h, and_self, ↓reduceIte]
    exact SortedFinMap.lookup_range_in (Key.slot ℓ) (Key.slot_strictMono ℓ) h.1 h.2 p
  · simp only [h, ↓reduceIte]
    exact SortedFinMap.lookup_range_out (Key.slot ℓ) (Key.slot_strictMono ℓ)
      (fun i h1 h2 heq => by injection heq with _ ho; subst ho; exact h ⟨h1, h2⟩) p

theorem lookup_slotRange_ne {ℓ lo hi : Nat} {p : Perm} {k : Key}
    (hk : ∀ off, lo ≤ off → off < hi → k ≠ .slot ℓ off) :
    (slotRange ℓ lo hi p).lookup k = .empty :=
  SortedFinMap.lookup_range_out (Key.slot ℓ) (Key.slot_strictMono ℓ) hk p

theorem lookup_reclaimRange_eq (r ℓ lo hi off : Nat) :
    (reclaimRange r ℓ lo hi).lookup (.reclaim r ℓ off) =
      if lo ≤ off ∧ off < hi then .share .one else .empty := by
  by_cases h : lo ≤ off ∧ off < hi
  · simp only [h, and_self, ↓reduceIte]
    exact SortedFinMap.lookup_range_in (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ) h.1 h.2 (Perm.share .one)
  · simp only [h, ↓reduceIte]
    exact SortedFinMap.lookup_range_out (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ)
      (fun i h1 h2 heq => by injection heq with _ _ ho; subst ho; exact h ⟨h1, h2⟩) (Perm.share .one)

theorem lookup_reclaimRange_ne {r ℓ lo hi : Nat} {k : Key}
    (hk : ∀ off, lo ≤ off → off < hi → k ≠ .reclaim r ℓ off) :
    (reclaimRange r ℓ lo hi).lookup k = .empty :=
  SortedFinMap.lookup_range_out (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ) hk (Perm.share .one)

theorem slotRange_empty (ℓ p : Nat) (m : Perm) : slotRange ℓ p p m = empty :=
  SortedFinMap.range_empty (Key.slot ℓ) (Key.slot_strictMono ℓ) p m

theorem slotRange_singleton (ℓ off : Nat) (m : Perm) :
    slotRange ℓ off (off + 1) m = slotPerm ℓ off m :=
  SortedFinMap.range_singleton (Key.slot ℓ) (Key.slot_strictMono ℓ) off m

theorem slotRange_split {ℓ lo mid hi : Nat} {m : Perm} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    PCM.op (slotRange ℓ lo mid m) (slotRange ℓ mid hi m) = some (slotRange ℓ lo hi m) :=
  SortedFinMap.range_split (Key.slot ℓ) (Key.slot_strictMono ℓ) h1 h2 m

theorem slotRange_op {ℓ lo hi : Nat} {m1 m2 m : Perm} (h : PCM.op m1 m2 = some m) :
    PCM.op (slotRange ℓ lo hi m1) (slotRange ℓ lo hi m2) = some (slotRange ℓ lo hi m) :=
  SortedFinMap.range_op (Key.slot ℓ) (Key.slot_strictMono ℓ) lo hi h

theorem slotRange_fpu_uninit_to_share_one (ℓ lo hi : Nat) :
    PCM.FPU (slotRange ℓ lo hi .uninit) (slotRange ℓ lo hi (.share .one)) :=
  SortedFinMap.range_fpu (Key.slot ℓ) (Key.slot_strictMono ℓ) lo hi Perm.fpu_uninit_to_share_one

theorem slotRange_fpu_share_one_to_uninit (ℓ lo hi : Nat) :
    PCM.FPU (slotRange ℓ lo hi (.share .one)) (slotRange ℓ lo hi .uninit) :=
  SortedFinMap.range_fpu (Key.slot ℓ) (Key.slot_strictMono ℓ) lo hi Perm.fpu_share_one_to_uninit

theorem reclaimRange_empty (r ℓ p : Nat) : reclaimRange r ℓ p p = empty :=
  SortedFinMap.range_empty (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ) p (Perm.share .one)

theorem reclaimRange_singleton (r ℓ off : Nat) :
    reclaimRange r ℓ off (off + 1) = reclaimPerm r ℓ off :=
  SortedFinMap.range_singleton (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ) off (Perm.share .one)

theorem reclaimRange_split {r ℓ lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    PCM.op (reclaimRange r ℓ lo mid) (reclaimRange r ℓ mid hi) = some (reclaimRange r ℓ lo hi) :=
  SortedFinMap.range_split (Key.reclaim r ℓ) (Key.reclaim_strictMono r ℓ) h1 h2 (Perm.share .one)

/-! ### Exclusivity, Idempotence, Cancellation & FPU Laws -/

theorem poolCap_one_exclusive (r : Nat) {f tot : WorldPerm}
    (h : PCM.op (poolCapPerm r (.share .one)) f = some tot) :
    f.lookup (.poolCap r) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem poolCap_split_op (r : Nat) (d : PosDyadic) :
    PCM.op (poolCapPerm r (.share d.split.1)) (poolCapPerm r (.share d.split.2)) =
      some (poolCapPerm r (.share d)) :=
  SortedFinMap.op_singleton_same (Key.poolCap r) (Perm.share_split_op d)

theorem poolCap_imm_idem (r : Nat) :
    PCM.op (poolCapPerm r .imm) (poolCapPerm r .imm) = some (poolCapPerm r .imm) :=
  SortedFinMap.op_singleton_same (Key.poolCap r) Perm.imm_idem

theorem poolCap_one_fpu (r : Nat) (p : Perm) :
    PCM.FPU (poolCapPerm r (.share .one)) (poolCapPerm r p) :=
  SortedFinMap.fpu_singleton (PCM.fpu_of_exclusive Perm.exclusive_share_one)

theorem poolDead_uninit_to_imm (r : Nat) :
    PCM.FPU (poolDeadPerm r .uninit) (poolDeadPerm r .imm) :=
  SortedFinMap.fpu_singleton Perm.fpu_uninit_to_imm

theorem poolDead_uninit_exclusive (r : Nat) {f tot : WorldPerm}
    (h : PCM.op (poolDeadPerm r .uninit) f = some tot) :
    f.lookup (.poolDead r) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_uninit h

theorem poolDead_imm_idem (r : Nat) :
    PCM.op (poolDeadPerm r .imm) (poolDeadPerm r .imm) = some (poolDeadPerm r .imm) :=
  SortedFinMap.op_singleton_same (Key.poolDead r) Perm.imm_idem

theorem poolDead_uninit_disj_imm (r : Nat) :
    PCM.op (poolDeadPerm r .uninit) (poolDeadPerm r .imm) = none :=
  SortedFinMap.op_eq_none_iff.mpr ⟨.poolDead r, by
    unfold poolDeadPerm
    rw [SortedFinMap.lookup_singleton_eq, SortedFinMap.lookup_singleton_eq]; rfl⟩

theorem slotPerm_uninit_to_share_one (ℓ off : Nat) :
    PCM.FPU (slotPerm ℓ off .uninit) (slotPerm ℓ off (.share .one)) :=
  SortedFinMap.fpu_singleton Perm.fpu_uninit_to_share_one

theorem slotPerm_share_one_to_uninit (ℓ off : Nat) :
    PCM.FPU (slotPerm ℓ off (.share .one)) (slotPerm ℓ off .uninit) :=
  SortedFinMap.fpu_singleton Perm.fpu_share_one_to_uninit

theorem slotPerm_share_one_exclusive (ℓ off : Nat) {f tot : WorldPerm}
    (h : PCM.op (slotPerm ℓ off (.share .one)) f = some tot) :
    f.lookup (.slot ℓ off) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem slotPerm_uninit_exclusive (ℓ off : Nat) {f tot : WorldPerm}
    (h : PCM.op (slotPerm ℓ off .uninit) f = some tot) :
    f.lookup (.slot ℓ off) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_uninit h

theorem basePerm_exclusive (ℓ : Nat) {f tot : WorldPerm}
    (h : PCM.op (basePerm ℓ) f = some tot) :
    f.lookup (.baseOwn ℓ) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem reclaimPerm_exclusive (r ℓ off : Nat) {f tot : WorldPerm}
    (h : PCM.op (reclaimPerm r ℓ off) f = some tot) :
    f.lookup (.reclaim r ℓ off) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem brandPerm_exclusive (r : Nat) {f tot : WorldPerm}
    (h : PCM.op (brandPerm r) f = some tot) :
    f.lookup (.brand r) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem effectPerm_exclusive {e : EffectKind} {tid : Nat} {f tot : WorldPerm}
    (h : PCM.op (effectPerm e tid) f = some tot) : f.lookup (.effect e tid) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem stackTopPerm_exclusive {tid frameId : Nat} {f tot : WorldPerm}
    (h : PCM.op (stackTopPerm tid frameId) f = some tot) :
    f.lookup (.stackTop tid frameId) = .empty :=
  SortedFinMap.exclusive_singleton Perm.exclusive_share_one h

theorem featPerm_idem (f : IsaFeat) :
    PCM.op (featPerm f) (featPerm f) = some (featPerm f) :=
  SortedFinMap.op_singleton_same (Key.feat f) Perm.imm_idem

theorem singleton_disjoint {a b : Key} (h : a ≠ b) (p q : Perm) :
    PCM.Compat (SortedFinMap.singleton a p) (SortedFinMap.singleton b q) := by
  apply SortedFinMap.compat_iff_lookup.mpr
  intro k
  by_cases hk : k = a
  · subst k
    rw [SortedFinMap.lookup_singleton_ne h]
    exact PCM.compat_unit_right _
  · rw [SortedFinMap.lookup_singleton_ne hk]
    exact PCM.compat_unit_left _

theorem effectPerm_disjoint {e₁ e₂ : EffectKind} {t₁ t₂ : Nat} (h : (e₁, t₁) ≠ (e₂, t₂)) :
    PCM.Compat (effectPerm e₁ t₁) (effectPerm e₂ t₂) :=
  singleton_disjoint (Key.effect_disjoint h) _ _

theorem stackTopPerm_disjoint {t₁ t₂ f₁ f₂ : Nat} (h : (t₁, f₁) ≠ (t₂, f₂)) :
    PCM.Compat (stackTopPerm t₁ f₁) (stackTopPerm t₂ f₂) :=
  singleton_disjoint (Key.stackTop_disjoint h) _ _

theorem featPerm_disjoint {a b : IsaFeat} (h : a ≠ b) :
    PCM.Compat (featPerm a) (featPerm b) :=
  singleton_disjoint (Key.feat_disjoint h) _ _

theorem lookup_cancel_of_isCancel {a b c r : WorldPerm} {k : Key}
    (hc : (c.lookup k).IsCancel)
    (hac : PCM.op a c = some r) (hbc : PCM.op b c = some r) :
    a.lookup k = b.lookup k :=
  SortedFinMap.lookup_cancel_at (fun _ _ _ => Perm.op_cancel_of_isCancel hc) hac hbc

end WorldPerm

end LambekSpec
