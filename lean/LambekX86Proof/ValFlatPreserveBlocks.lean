import LambekX86Proof.ValFlatPreserveSite

/-! Block order before forwarding. Once a block has been committed,
subsequent invocations of the lowerer leave it unchanged. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

def Extends (s t : Out) := s.blocks.toList <+: t.blocks.toList

variable {s t u : Out} {c d : Ctx} {env : Scope} {e : MSSAExpr}

theorem Extends.trans (a : Extends s t) (b : Extends t u) : Extends s u :=
  List.IsPrefix.trans a b

theorem Extends.same (eq : t.blocks = s.blocks) : Extends s t := by
  unfold Extends
  rw [eq]
  exact ⟨[],by simp⟩

theorem Extends.start (s : Out) (l : Nat) : Extends s (s.start l) := by
  unfold Extends
  simp only [Out.start,Array.toList_push]
  exact ⟨_,rfl⟩

theorem bindResult {α β} {x : Except String α} {k : α → Except String β} {b : β}
    (ok : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

theorem enterPoint {c : Ctx} (ok : NativeLower.enter d s = .ok (c,t)) :
    ∃ pt saves, d.points[s.site]? = some pt ∧ pt.site = s.site ∧
      temporaries d.abi d.f.classes d.h pt = some (c.ins,c.outs) ∧
      protect d s.site true = .ok saves ∧ t = {s.emit saves with site := s.site+1} := by
  unfold NativeLower.enter at ok
  split at ok <;> try contradiction
  rename_i pt hit
  by_cases index : pt.site = s.site
  case neg => simp only [ite_eq_left (bne_iff_ne.mpr index)] at ok; contradiction
  simp only [index,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at ok
  split at ok <;> try contradiction
  rename_i ins outs hints
  obtain ⟨saves,save,done⟩ := bindResult ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
  exact ⟨pt,saves,hit,index,hints,save,rfl⟩

theorem Extends.entered (ok : NativeLower.enter c s = .ok (d,t)) : Extends s t := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := enterPoint ok
  exact .same rfl

theorem Extends.stepped {i} (ok : NativeLower.step c s i = .ok t) : Extends s t := by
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
    first | exact .same rfl | unfold Extends; simp only [Out.start,Out.emit,Array.toList_push]; exact ⟨_,rfl⟩

end LambekX86Proof.Flat.Stitch
