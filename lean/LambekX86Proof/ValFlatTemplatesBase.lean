import LambekX86Proof.ValFlatProof

/-! Arithmetic and scalar invariants for the checked x86 lowering. -/
namespace LambekX86Proof.Flat
open LambekBackend LambekSpec

/-- The extra multiplier bit gives an approximation from above.
The error on a word-sized dividend is strictly below one unit of
the scaled remainder, even at the largest possible dividend. -/
private theorem reciprocal {a B n M t : Nat} (small : a < B) (pos : 0 < n)
    (scale : 0 < t) (lo : B*t ≤ M*n) (hi : M*n ≤ B*t + t) :
    a * M / (B*t) = a / n := by
  apply Nat.div_eq_of_lt_le
  · calc
      _ ≤ a / n * (M*n) := Nat.mul_le_mul_left _ lo
      _ = a / n * n * M := by rw [Nat.mul_comm M, Nat.mul_assoc]
      _ ≤ a * M := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  have last : a+1 ≤ (a/n+1)*n := by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ a pos
  calc
    _ = a * (M*n) := Nat.mul_assoc ..
    _ ≤ a * (B*t + t) := Nat.mul_le_mul_left _ hi
    _ < (a+1) * (B*t) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right small scale) _
    _ ≤ (a/n+1)*n * (B*t) := Nat.mul_le_mul_right _ last
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm n, ← Nat.mul_assoc]

private theorem magnitude_lt (sign : Bool) (x : UInt64) :
    ISel.magnitude .w64 sign x < 2^64 := by
  have bound := x.toNat_lt
  simp [ISel.magnitude, show WordWidth.w64.maxAddr = 2^64 by decide,
    show WordWidth.w64.halfAddr = 2^63 by decide]
  split <;> omega

private theorem high {a : Nat} (ha : a < 2^64) (m : UInt64) :
    (evalAluOp .umulhi .u64 (UInt64.ofNat a) m).toNat = a*m.toNat / 2^64 ∧
    a*m.toNat / 2^64 ≤ a := by
  have hm := m.toNat_lt
  have le : a*m.toNat / 2^64 ≤ a := by
    calc
      _ ≤ a * 2^64 / 2^64 := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt hm))
      _ = a := Nat.mul_div_cancel _ (by decide)
  refine ⟨?_,le⟩
  have h := Nat.lt_of_le_of_lt le ha
  change (a % 2^64 % 2^64 * (m.toNat % 2^64) / 2^64) % 2^64 % 2^64 = _
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt h]

private theorem halfDifference {a h k : Nat} (le : h ≤ a) :
    ((a-h)/2 + h) >>> k = (a+h) / 2^(k+1) := by
  have eq : (a-h)/2 + h = (a+h)/2 := by omega
  rw [Nat.shiftRight_eq_div_pow,eq,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2]

variable {d m k : UInt64} {signed : Bool}

theorem divConstValid_quotient (valid : divConstValid d m k signed = true) (x : UInt64) :
    let a := ISel.magnitude .w64 signed x
    let h := (evalAluOp .umulhi .u64 (UInt64.ofNat a) m).toNat
    (if k.toNat == 0 then a else ((a-h)/2+h) >>> (k.toNat-1)) =
      a / ISel.magnitude .w64 signed d := by
  simp only [divConstValid,validDivConst,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨_,pos,one,lo,hi,_⟩ := valid
  have small := magnitude_lt signed x
  obtain ⟨prod,le⟩ := high small m
  have result := reciprocal small pos (Nat.pow_pos (by decide)) lo hi
  dsimp only
  cases e : k.toNat with
  | zero => rw [one e,Nat.div_one]; rfl
  | succ j =>
    rw [e] at result
    rw [prod]
    change ((_ - _) / 2 + _) >>> j = _
    rw [halfDifference le, ← result, ← Nat.div_div_eq_div_mul, Nat.mul_add,
      Nat.add_comm (_ * 2^64), Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]

/-- The sign correction uses the dividend's sign alone for remainder.
The wrapped minimum divided by minus one has the same magnitude formula. -/
theorem divConstValid_eval (valid : divConstValid d m k signed = true) (rem : Bool) (x : UInt64) :
    ISel.evalDivConst .w64 d m k rem signed x = evalDivNz .w64 rem signed x d := by
  have q := divConstValid_quotient valid x
  unfold ISel.evalDivConst
  dsimp only [WordWidth.intWidth] at q ⊢
  rw [q, Nat.mul_comm (_ / _), ← Nat.mod_eq_sub_mul_div]
  cases signed with
  | false =>
    have a := Nat.lt_of_le_of_lt (Nat.mod_le x.toNat d.toNat) x.toNat_lt
    have b := Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat d.toNat) x.toNat_lt
    cases rem <;> simp [evalDivNz, ISel.magnitude, show WordWidth.w64.maxAddr = 2^64 by decide,
      Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
  | true =>
    simp only [evalDivNz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : x.toNat = WordWidth.w64.halfAddr ∧ d.toNat = WordWidth.w64.maxAddr - 1
    · rw [ite_eq_left h]
      unfold ISel.magnitude
      rw [h.1,h.2]
      cases rem <;> decide
    · rw [ite_eq_right h]
      cases rem <;> simp [ISel.magnitude]

open RegAlloc

variable {v : ElfView} {p : MSSAProg} {f : MSSAFunc} {e : MSSAExpr}

theorem scalarFunc (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs) :
    f.classes.all (fun c => c.all (· == .gpr)) = true ∧
    (∀ x q, (x,AllocLoc.remat q) ∈ f.alloc → immutableRemat q = true) ∧
    Verify.unique (joinIds f.body) = true ∧ checkScalarExpr p f.body = true := by
  have h := List.all_eq_true.mp (checkFlatX86_scalar ok) f hf
  simp only [checkScalarFunc,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨classes,alloc⟩,_⟩,_⟩,_⟩,expr⟩ := h
  exact ⟨classes,fun x q mem => alloc (x,.remat q) mem,
    checkAlloc_unique_joinIds (checkFlatX86_alloc ok) hf,expr⟩

theorem scalarFeats (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs) :
    f.feats = [] ∧ f.abi.args.all (·.cls == .gpr) = true ∧ f.abi.rets.all (·.cls == .gpr) = true := by
  have h := List.all_eq_true.mp (checkFlatX86_scalar ok) f hf
  simp only [checkScalarFunc,Bool.and_eq_true,List.isEmpty_iff] at h
  exact ⟨h.1.1.1.2,h.1.1.2,h.1.2⟩

theorem scalarClass (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs) (x : Nat) :
    cls f.classes x = .gpr := by
  have h := (scalarFunc ok hf).1
  unfold cls
  cases hx : f.classes[x]? with
  | none => rfl
  | some c =>
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    have t := Array.all_eq_true.mp h x bound
    cases hc : f.classes[x] with
    | none => rfl
    | some r => rw [hc] at t; exact eq_of_beq (show (r == VClass.gpr) = true from t)

private theorem fromHomes {x loc} {xs : List (Nat × AllocLoc)} {a : Homes}
    (h : (xs.foldl (fun t (i,l) => t.setIfInBounds i (some l)) a)[x]?.join = some loc) :
    a[x]?.join = some loc ∨ (x,loc) ∈ xs := by
  induction xs generalizing a with
  | nil => exact .inl h
  | cons hd xs ih =>
    obtain ⟨i,l⟩ := hd
    rcases ih h with prev | mem
    · by_cases eq : x = i
      · subst i
        by_cases bound : x < a.size
        · simp [Array.setIfInBounds,bound] at prev
          exact .inr (by simp [prev])
        · simp [Array.setIfInBounds,bound] at prev
      · exact .inl (by rw [Array.getElem?_setIfInBounds_ne (Ne.symm eq)] at prev; exact prev)
    · exact .inr (.tail _ mem)

theorem homeMember {x loc} (found : (homes f)[x]?.join = some loc) :
    (x,loc) ∈ f.alloc := by
  rcases fromHomes found with empty | mem
  · simp [Array.getElem?_replicate] at empty
    split at empty <;> contradiction
  exact mem

theorem scalarHome (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs) {x : MVReg} {q}
    (found : (homes f)[x]?.join = some (AllocLoc.remat q)) : immutableRemat q = true :=
  (scalarFunc ok hf).2.1 _ _ (homeMember found)

theorem scalarStable (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs)
    (s : MSSACore) (pt : Point) (dst : MVReg) : Stable s f pt dst := by
  intro val i _ q home
  have h := scalarHome ok hf home
  cases q <;> first | rfl | contradiction

/-- A path in the unmarked expression tree. -/
inductive Inside (e : MSSAExpr) : MSSAExpr → Prop where
  | here : Inside e e
  | step {n i} : Inside e n → Inside e (.step i n)
  | call {n t xs ds a} : Inside e n → Inside e (.call t xs ds a n)
  | join {n t ds} : Inside e n → Inside e (.join t ds n)
  | loop {n xs ps} : Inside e n → Inside e (.loop xs ps n)
  | jpLeft {j ps b n} : Inside e b → Inside e (.jp j ps b n)
  | jpRight {j ps b n} : Inside e n → Inside e (.jp j ps b n)
  | spawnLeft {t xs d b n} : Inside e b → Inside e (.spawn t xs d b n)
  | spawnRight {t xs d b n} : Inside e n → Inside e (.spawn t xs d b n)
  | arm {q es b} : b ∈ es → Inside e b → Inside e (.branch q es)

theorem scalarInside (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs)
    (path : Inside e f.body) : checkScalarExpr p e = true := by
  suffices ∀ g, Inside e g → checkScalarExpr p g = true → checkScalarExpr p e = true from
    this _ path (scalarFunc ok hf).2.2.2
  intro g sub
  induction sub with
  | here => exact id
  | @step n i _ ih => intro h; exact ih (Bool.and_eq_true_iff.mp h).2
  | @call n t _ _ _ _ ih =>
    intro h; cases t <;> first | exact ih (Bool.and_eq_true_iff.mp h).2 | cases h
  | jpLeft _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  | jpRight _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | spawnLeft _ _ | spawnRight _ _ | join _ _ => intro h; cases h
  | loop _ ih => exact ih
  | @arm q es b mem _ ih =>
    intro h
    apply ih
    change checkScalarArms p es = true at h
    induction mem with
    | head => exact (Bool.and_eq_true_iff.mp h).1
    | tail _ _ rest => exact rest (Bool.and_eq_true_iff.mp h).2

section
variable (ok : checkFlatX86 v p = true) (hf : f ∈ p.funcs)
include ok hf

theorem scalarJoinIds : Verify.unique (joinIds f.body) = true :=
  checkAlloc_unique_joinIds (checkFlatX86_alloc ok) hf

theorem scalarDivConst {x dst rem}
    (path : Inside (.step (.divConst d m k rem signed x dst) e) f.body) :
    divConstValid d m k signed = true :=
  (Bool.and_eq_true_iff.mp (scalarInside ok hf path)).1

theorem scalarStackAlloc {id n a dst}
    (path : Inside (.step (.stackAlloc id n a dst) e) f.body) :
    Verify.pow2 a = true :=
  (Bool.and_eq_true_iff.mp (scalarInside ok hf path)).1

theorem scalarIndirect {x xs ds a}
    (path : Inside (.call (.indirect x) xs ds a e) f.body ∨
      Inside (.call (.closure x) xs ds a e) f.body ∨
      Inside (.tailCall (.indirect x) xs a) f.body ∨
      Inside (.tailCall (.closure x) xs a) f.body) :
    indirectTargetOK p xs a = true := by
  rcases path with h|h|h|h
  · exact (Bool.and_eq_true_iff.mp (scalarInside ok hf h)).1
  · exact (Bool.and_eq_true_iff.mp (scalarInside ok hf h)).1
  · exact scalarInside ok hf h
  · exact scalarInside ok hf h

end

theorem indirectABI {a xs} (valid : indirectTargetOK p xs a = true) (hf : f ∈ p.funcs)
    (arity : f.params.length = xs.length) : f.abi = a := by
  have h := List.all_eq_true.mp valid f hf
  simp [arity] at h
  exact h

end LambekX86Proof.Flat
