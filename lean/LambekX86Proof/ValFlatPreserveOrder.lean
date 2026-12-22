import LambekX86Proof.ValFlatPreserveBlocks

namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower

variable {s t u : Out} {c : Ctx} {env : Scope} {e : MSSAExpr}

private theorem transfer {l ps xs} (ok : transferCode c env s l ps xs = .ok t) :
    Extends s t := by
  unfold transferCode at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,endEq⟩ := bindResult ok
  cases Except.ok.inj endEq
  exact .same rfl

theorem Extends.expression (ok : NativeLower.expr c env s e = .ok t) : Extends s t := by
  induction e using MSSAExpr.rec (motive_2 := fun es =>
    ∀ {c env s ls t}, NativeLower.arms c env s ls es = .ok t → Extends s t)
    generalizing c env s t
  case nil c env s ls t ok =>
    rw [NativeLower.arms] at ok
    cases ok
    exact .same rfl
  case cons a es one rest c env s ls t ok =>
    cases ls with
    | nil => rw [NativeLower.arms] at ok <;> first | contradiction | simp
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,first,last⟩ := bindResult ok
      exact ((Extends.start s l).trans (one first)).trans (rest last)
  all_goals
    rw [NativeLower.expr] at ok
    obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
    apply (Extends.entered atSite).trans
    dsimp only at run
  case step ih =>
    obtain ⟨_,step,tail⟩ := bindResult run
    exact (Extends.stepped step).trans (ih tail)
  case call ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have more := ih run
    exact Extends.trans (.same rfl) more
  case spawn left right =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨⟨_,_⟩,binder,run⟩ := bindResult run
    dsimp only at run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,body,tail⟩ := bindResult run
    exact Extends.trans (.same rfl) ((Extends.entered binder).trans
      (Extends.trans (.same rfl) ((left body).trans
        ((Extends.start ..).trans (right tail)))))
  case join ih =>
    obtain ⟨_,_,tail⟩ := bindResult run
    have more := ih tail
    exact Extends.trans (.same rfl) more
  case jp body cont =>
    obtain ⟨_,next,run⟩ := bindResult run
    obtain ⟨⟨_,_⟩,binder,run⟩ := bindResult run
    exact Extends.trans (.same rfl) ((cont next).trans ((Extends.start ..).trans
      ((Extends.entered binder).trans (body run))))
  case loop ih =>
    obtain ⟨moves,_,body⟩ := bindResult run
    have start := Extends.start (u.emit (moves ++ [jumpTo d u.fresh])) u.fresh
    cases h : d.arch <;> simp only [h] at body
    all_goals
      have more := ih body
      exact Extends.trans (.same rfl) (start.trans (Extends.trans (.same rfl) more))
  case branch ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have more := ih run
    exact Extends.trans (.same rfl) more
  case jmp | contLoop =>
    split at run <;> try contradiction
    exact transfer run
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,run⟩ := bindResult run
      | split at run
    all_goals
      cases Except.ok.inj run
      exact .same rfl

/-- The last block of a recursive lowering is either the final block
of the function or the block flushed by the next label. -/
def Committed (t : Out) (bs : List NativeBlock) :=
  bs = completed t ∨ ∃ l, (t.start l).blocks.toList <+: bs

variable {bs : List NativeBlock}

theorem Committed.prefix (done : Committed t bs) : t.blocks.toList <+: bs := by
  rcases done with rfl | ⟨l,pre⟩
  · simp only [completed,Array.toList_push]
    exact ⟨_,rfl⟩
  exact List.IsPrefix.trans (Extends.start t l) pre

theorem Committed.before {l} (done : Committed t bs) (later : Extends (s.start l) t) :
    Committed s bs :=
  .inr ⟨l,List.IsPrefix.trans later done.prefix⟩

theorem Committed.arms {ls es} (done : Committed t bs)
    (ok : NativeLower.arms c env s ls es = .ok t) : Committed s bs := by
  induction es generalizing ls s with
  | nil =>
    rw [NativeLower.arms] at ok
    cases ok
    exact done
  | cons e es ih =>
    cases ls with
    | nil => rw [NativeLower.arms] at ok <;> first | contradiction | simp
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,first,last⟩ := bindResult ok
      exact (ih last).before (.expression first)

end LambekX86Proof.Flat.Stitch
