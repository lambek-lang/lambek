import LambekX86Proof.ValMachBranch
import LambekX86Proof.ValMachCert

/-! Recover the checked successor from either a normal branch or a
certificate-pruned branch, including the reversed binary case. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

variable {c : Ctx} {u z : Cursor} {q : NarrowCond} {i j : Nat}
  {es : List Expr} {ms : List MSSAExpr} {e : Expr} {m : MSSAExpr}

theorem armCount (chk : checkArms c u q i es ms none = some z) : ms.length = es.length := by
  induction es generalizing i ms u with
  | nil => cases ms <;> first | rfl | cases chk
  | cons e es ih =>
    cases ms with
    | nil => cases chk
    | cons m ms =>
      rw [checkArms] at chk
      dsimp only [Option.any,Option.isSome,Bool.false_eq_true,↓reduceIte] at chk
      obtain ⟨⟨t,v⟩,_,chk⟩ := option_bind_some chk
      obtain ⟨_,_,chk⟩ := option_bind_some chk
      exact congrArg Nat.succ (ih chk)

theorem pruned (chk : checkArms c u q i es [m] (some (i+j)) = some z)
    (pick : listGet es j = some e) :
    ∃ t v, c.entry u q (i+j) true = some (t,v) ∧ checkExpr (t.child (i+j)) v e m = some z := by
  induction es generalizing i j with
  | nil => cases pick
  | cons a es ih =>
    rw [checkArms] at chk
    cases j with
    | zero =>
      cases pick
      simp only [Nat.add_zero,Option.any,Option.isSome,bne_self_eq_false,Bool.false_eq_true,
        ↓reduceIte] at chk
      obtain ⟨⟨t,v⟩,entry,chk⟩ := option_bind_some chk
      obtain ⟨b,body,eq⟩ := option_bind_some chk
      cases eq
      exact ⟨t,v,entry,body⟩
    | succ j =>
      have ne : i + j.succ ≠ i := by omega
      simp only [Option.any,bne_iff_ne] at chk
      rw [ite_eq_left ne] at chk
      rw [show i + j.succ = i+1+j by omega] at chk ⊢
      exact ih (i := i+1) (j := j) chk pick

end LambekX86Proof.ValMach
