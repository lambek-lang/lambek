import LambekX86Proof.ValFlatAnchoredContinuity

/-! Scalar expression lowering only appends instructions, also when a
join binder is printed later than its continuation. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower

variable {s t : Out} {c : Ctx} {m : MSSAProg} {env : Scope} {e : MSSAExpr}

theorem Keeps.expression (valid : checkScalarExpr m e = true)
    (ok : NativeLower.expr c env s e = .ok t) : Keeps s t := by
  induction e using MSSAExpr.rec (motive_2 := fun es =>
    checkScalarArms m es = true → ∀ {c env s ls t}, NativeLower.arms c env s ls es = .ok t →
      Keeps s t) generalizing c env s t
  case nil _ c env s ls t ok =>
    rw [NativeLower.arms] at ok
    cases ok
    exact .same rfl rfl rfl
  case cons a es one rest valid c env s ls t ok =>
    cases ls with
    | nil => rw [NativeLower.arms] at ok <;> first | contradiction | simp
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,first,last⟩ := bindResult ok
      obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp valid
      exact ((Keeps.start s l).trans (one h first)).trans (rest hs last)
  case spawn | join => contradiction
  all_goals
    rw [NativeLower.expr] at ok
    obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
    apply (Keeps.entered atSite).trans
    dsimp only at run
  case step ih =>
    obtain ⟨_,step,tail⟩ := bindResult run
    obtain ⟨single,more⟩ := Bool.and_eq_true_iff.mp valid
    exact (Keeps.stepped single step).trans (ih more tail)
  case call k xs ds abi n ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have validNext : checkScalarExpr m n = true := by
      cases k <;> first | exact (Bool.and_eq_true_iff.mp valid).2 | contradiction
    exact (Keeps.emit u _).trans (ih validNext run)
  case jp body cont =>
    obtain ⟨_,next,run⟩ := bindResult run
    obtain ⟨⟨_,_⟩,binder,run⟩ := bindResult run
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
    have later := (cont b next).trans ((Keeps.start _ _).trans ((Keeps.entered binder).trans (body a run)))
    exact Keeps.trans (.same rfl rfl rfl) later
  case loop ih =>
    obtain ⟨moves,_,body⟩ := bindResult run
    let o := u.emit (moves ++ [jumpTo d u.fresh])
    have pre := (Keeps.emit u (moves ++ [jumpTo d u.fresh])).trans (Keeps.start o u.fresh)
    cases h : d.arch <;> simp only [h] at body
    all_goals
      apply pre.trans
      have later := ih valid body
      apply Keeps.trans _ later
      first | exact .same rfl rfl rfl | exact .more rfl rfl [.align16] rfl
  case branch ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have later := ih valid run
    apply Keeps.trans _ later
    exact .more rfl rfl _ rfl
  case jmp | contLoop =>
    split at run <;> try contradiction
    exact Keeps.transfer run
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,run⟩ := bindResult run
      | split at run
    all_goals
      cases Except.ok.inj run
      exact .emit _ _

end LambekX86Proof.Flat.Stitch.Listing
