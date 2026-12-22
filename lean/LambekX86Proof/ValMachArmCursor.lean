import LambekX86Proof.ValMachCurrent
import LambekX86Proof.ValMachProgress

/-! The selected arm starts after all earlier machine temporaries, even
when predicate fusion reversed the physical successor list. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

variable {c : Ctx} {u z : Cursor} {q : NarrowCond} {i j : Nat}
  {es : List Expr} {ms : List MSSAExpr} {e : Expr} {m : MSSAExpr}

def FromCursor (start : Nat) (c : Ctx) (q : NarrowCond) (j : Nat) (erased : Bool) (e : Expr) (m : MSSAExpr) :=
  ∃ u t v z, start ≤ Cursor.tmp u ∧ c.entry u q j erased = some (t,v) ∧ checkExpr (t.child j) v e m = some z

theorem armFrom (chk : checkArms c u q i es ms none = some z)
    (pick : listGet es j = some e) :
    ∃ m, listGet ms j = some m ∧ FromCursor u.tmp c q (i+j) false e m := by
  induction es generalizing i ms u j with
  | nil => cases pick
  | cons a es ih =>
    cases ms with
    | nil => cases chk
    | cons m ms =>
      rw [checkArms] at chk
      dsimp only [Option.any,Option.isSome,Bool.false_eq_true,↓reduceIte] at chk
      obtain ⟨⟨t,v⟩,entry,chk⟩ := option_bind_some chk
      obtain ⟨b,body,more⟩ := option_bind_some chk
      cases j with
      | zero =>
        cases pick
        exact ⟨m,rfl,u,t,v,b,Nat.le_refl _,entry,body⟩
      | succ j =>
        rw [show i + j.succ = i+1+j by omega]
        obtain ⟨_,atM,_,_,_,_,le,run,ok⟩ := ih (j := j) more pick
        exact ⟨_,atM,_,_,_,_,Nat.le_trans (entryCursor entry) (Nat.le_trans (advances a body) le),run,ok⟩

private theorem flipIndex (len : ms.length = 2) (pick : listGet ms.reverse j = some m) :
    listGet ms (1-j) = some m := by
  match ms with
  | [x,y] =>
    match j with
    | 0 => exact pick
    | 1 => exact pick
    | _+2 => cases pick
  | [] | [_] | _::_::_::_ => simp at len

theorem dispatchFrom {s : MSSACore} {v : Values} {cond actual : MachCond} {rev : Bool}
    (regs : Available c v s) (facts : Facts c v)
    (swap : c.permutation cond actual = some rev) (len : (!rev || es.length == 2) = true)
    (arms : checkArms c u q 0 es (if rev then ms.reverse else ms) none = some z)
    (pred : condition v cond = some j) (pick : listGet es j = some e) :
    ∃ k m, evalMachCond s actual = some k ∧ listGet ms k = some m ∧ FromCursor u.tmp c q j false e m := by
  obtain ⟨m,get,checked⟩ := armFrom arms pick
  rw [Nat.zero_add] at checked
  rw [facts.permutation regs swap,pred,Option.map_some]
  refine ⟨_,m,rfl,?_,checked⟩
  cases rev
  · exact get
  · have eq := armCount arms
    simp only [↓reduceIte,List.length_reverse] at eq
    exact flipIndex (eq.trans (by simpa using len)) get

theorem Current.widen {p types a r s x low high next}
    (h : Current p types a r s c x low high) (le : high ≤ next) :
    Current p types a r s c x low next :=
  ⟨⟨h.aliases,h.bound,h.words,h.routed,h.supply.widen le⟩,h.safe,h.table,h.run,h.mmio,h.quiet,
    h.stack,h.roots,h.range,h.caps⟩

end LambekX86Proof.ValMach
