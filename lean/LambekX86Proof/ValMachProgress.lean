import LambekX86Proof.ValMachCursor

/-! A successful validation never reuses a temporary in a sibling. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

def Advances (e : Expr) := ∀ {c u m z}, checkExpr c u e m = some z → u.tmp ≤ z.tmp
def AdvancesArms (es : List Expr) := ∀ {c u q i ms live z},
  checkArms c u q i es ms live = some z → u.tmp ≤ z.tmp

theorem advanceStep {e : Expr} {i : Instr} (next : Advances e) : Advances (.step i e) := by
  intro c u m z ok
  rw [checkExpr.eq_def] at ok
  dsimp only at ok
  split at ok
  · obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
    cases me <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    exact next ok
  split at ok
  · obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
    cases me <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    exact next ok
  obtain ⟨⟨_,_⟩,step,ok⟩ := option_bind_some ok
  exact Nat.le_trans (stepCursor step) (next ok)

theorem advanceBranch {es : List Expr} {q : NarrowCond}
    (arms : AdvancesArms es) : Advances (.branch q es) := by
  intro c u m z ok
  rw [checkExpr.eq_def] at ok
  dsimp only at ok
  split at ok
  · exact arms (u := {u with used := u.used+1}) ok
  split at ok
  · obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
    cases me <;> try contradiction
    rename_i _ _ rest _
    cases rest <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    exact arms ok
  obtain ⟨⟨_,_,_⟩,test,ok⟩ := option_bind_some ok
  obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
  cases me <;> try contradiction
  iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
  exact Nat.le_trans (testCursor test) (arms ok)

theorem advanceCons {e : Expr} {es : List Expr} (head : Advances e)
    (tail : AdvancesArms es) : AdvancesArms (e::es) := by
  intro c u q i ms live z ok
  cases ms with
  | nil => cases ok
  | cons m ms =>
    rw [checkArms] at ok
    split at ok
    · exact tail ok
    obtain ⟨⟨_,_⟩,entry,ok⟩ := option_bind_some ok
    obtain ⟨_,checked,ok⟩ := option_bind_some ok
    have le := Nat.le_trans (entryCursor entry) (head checked)
    split at ok
    · cases ok; exact le
    exact Nat.le_trans le (tail ok)

theorem advances (e : Expr) : Advances e := by
  induction e using Expr.rec (motive_2 := AdvancesArms) with
  | step _ _ next => exact advanceStep next
  | branch _ _ arms => exact advanceBranch arms
  | cons _ _ head tail => exact advanceCons head tail
  | nil =>
    intro c u q i ms live z ok
    cases ms <;> cases live <;> cases ok
    exact Nat.le_refl _
  | loop _ _ _ _ _ _ _ body =>
    intro c u m z ok
    rw [checkExpr] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
      cases me <;> try contradiction
      obtain ⟨_,_,ok⟩ := option_bind_some ok
      exact body ok
    exact body ok
  | jp _ _ _ _ _ _ body cont =>
    intro c u m z ok
    rw [checkExpr] at ok
    obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
    cases me <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,checked,ok⟩ := option_bind_some ok
    exact Nat.le_trans (body checked) (cont ok)
  | call _ _ _ _ _ _ _ _ body =>
    intro c u m z ok
    rw [checkExpr] at ok
    obtain ⟨⟨_,me⟩,_,ok⟩ := option_bind_some ok
    cases me <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    exact body ok
  | jmp | contLoop | tailCall | ret | exit | trap | threadJoin =>
    intro c u m z ok
    rw [checkExpr] at ok <;> try (intros; contradiction)
    obtain ⟨⟨_,_⟩,_,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    exact Nat.le_refl _

end LambekX86Proof.ValMach
