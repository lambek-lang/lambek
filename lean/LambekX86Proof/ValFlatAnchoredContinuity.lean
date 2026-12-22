import LambekX86Proof.ValFlatAnchoredPrefix

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower

variable {s t u : Out} {c : Ctx} {i : MSSAInstr} {m : MSSAProg} {env : Scope} {e : MSSAExpr}

theorem Keeps.more (blocks : t.blocks = s.blocks) (label : t.label = s.label)
    (ys : Code) (rev : t.rev = ys.reverseAux s.rev) : Keeps s t :=
  (Keeps.emit s ys).trans (Keeps.same blocks label rev)

theorem Keeps.stepped (valid : checkScalarInstr i = true)
    (ok : NativeLower.step c s i = .ok t) : Keeps s t := by
  unfold NativeLower.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  repeat' first
    | contradiction
    | obtain ⟨_,_,ok⟩ := bindResult ok
    | split at ok
  all_goals
    cases Except.ok.inj ok
    first
    | exact .same rfl rfl rfl
    | exact Keeps.trans (Keeps.emit s _) (Keeps.emit _ _)
    | exact Keeps.trans (Keeps.emit s _) ((Keeps.emit _ _).trans
        ((Keeps.start _ _).trans ((Keeps.emit _ _).trans (.more rfl rfl _ rfl))))
    | simp_all only [checkScalarInstr,Bool.false_eq_true]

theorem Keeps.transfer {l ps xs} (ok : transferCode c env s l ps xs = .ok t) :
    Keeps s t := by
  unfold transferCode at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,endEq⟩ := bindResult ok
  cases Except.ok.inj endEq
  exact .emit _ _

end LambekX86Proof.Flat.Stitch.Listing
