import LambekX86Proof.ValFlatAnchoredArity

namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

variable {n : Nat}

theorem Names.node {key : Nat} {p : Point} {bs : List RegAlloc.Tree} (le : n ≤ key)
    (bounds : Sized n (.node p bs)) (out : Names key p.liveOut) :
    Names key (RegAlloc.Tree.node p bs).input :=
  Names.input (fun _ h => Nat.lt_of_lt_of_le (bounds.1.uses _ h) le) out

theorem Names.binder {key : Nat} {ps : MPorts} {b : RegAlloc.Tree}
    (names : Names key b.input) : Names key (binder ps b).input := by
  refine Names.input ?_ names
  intro _ h
  contradiction

mutual
theorem Names.expression {env : RegAlloc.Env} (e : MSSAExpr) (le : n ≤ env.key)
    (targets : Targets env) (bounds : Sized n (analyze env e))
    (valid : checkScalarExpr m e = true) : Names env.key (analyze env e).input := by
  cases e <;> try contradiction
  all_goals rw [analyze.eq_def] at bounds ⊢
  case step op e =>
    exact node le bounds (expression e le targets bounds.2.1 (Bool.and_eq_true_iff.mp valid).2)
  case call k xs ds a e =>
    have ok : checkScalarExpr m e = true := by
      cases k <;> first | contradiction | exact (Bool.and_eq_true_iff.mp valid).2
    exact node le bounds (expression e le targets bounds.2.1 ok)
  case jp j ps b e =>
    have names := expression b le targets bounds.2.2.1.2.1 (Bool.and_eq_true_iff.mp valid).1
    have nested := targets.join (Names.binder (ps := ps) names) j ps
    exact node le bounds (expression (env := _) e (by exact le) nested bounds.2.1 (Bool.and_eq_true_iff.mp valid).2)
  case loop xs ps b =>
    exact node le bounds (expression b (Nat.le_succ_of_le le)
      (targets.more ps) bounds.2.1 valid).erase
  case branch q es => exact node le bounds (branches es le targets bounds.2 valid)
  case jmp j xs =>
    apply node le bounds
    unfold transfer
    split
    · exact nil
    exact targets.joins _ _ (by assumption)
  case contLoop xs =>
    apply node le bounds
    dsimp only
    unfold transfer
    split
    · exact nil
    exact targets.loop _ (by assumption)
  all_goals exact node le bounds nil

theorem Names.branches {env : RegAlloc.Env} (es : List MSSAExpr) (le : n ≤ env.key)
    (targets : Targets env) (bounds : SizedArms n (analyzeArms env es))
    (valid : checkScalarArms m es = true) :
    Names env.key ((analyzeArms env es).foldr (fun b t => unionLive b.input t) []) := by
  cases es with
  | nil => rw [analyzeArms]; exact nil
  | cons e es =>
    rw [analyzeArms] at bounds ⊢
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp valid
    exact (expression e le targets bounds.1 one).merge (branches es le targets bounds.2 rest)
end

end LambekX86Proof.Flat.Stitch.Live
