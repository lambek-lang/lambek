import LambekX86Proof.EndToEndSoloStruct
import LambekX86Proof.EndToEndSoloMemory
import LambekX86Proof.EndToEndSoloRules

namespace LambekX86Proof
open LambekSpec LambekSpec.Passes
namespace Sequential.Algebra
open AlgOpt

private theorem defaultEdit {x : Option Edit} {e} (ok : Good x) (h : Valid e) :
    Valid (x.getD e) := by
  cases x with
  | none => exact h
  | some => exact ok _ rfl

private theorem action {i} (ok : I i) (s : Facts) (ww ft base) :
    Code (s.action ww ft base i).1 := by
  unfold Facts.action
  dsimp only
  split
  all_goals try exact push (wireI _ ok) nil
  split
  · exact push (wireI _ ok) nil
  split
  · exact nil
  split
  · exact nil
  rename_i is hit
  change Valid (.code is)
  rw [← hit]
  split
  next =>
    rename_i eq
    split
    · exact True.intro
    · rw [eq]; exact push rfl nil
  all_goals
    refine defaultEdit ?_ (push rfl nil)
    refine alt ?_ (rule _ _ _ _ _ _ _ _)
    split
    · exact either (emit (push rfl nil)) absent
    exact absent

private theorem hoisted {e} (safe : S e) (h : Hoist) (ok : Code h.rev) :
    Code (hoist h e).1.rev ∧ S (hoist h e).2 := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ h : Hoist, Code h.rev →
      Code (hoistArms h es).1.rev ∧ A (hoistArms h es).2) generalizing h with
  | step i e ih =>
    obtain ⟨good,tail⟩ := step.mp safe
    obtain ⟨t,b⟩ := ih tail h ok
    cases i <;> simp only [hoist]
    case pure =>
      split
      · split
        · exact ih tail _ (push rfl ok)
        exact ⟨t,step.mpr ⟨good,b⟩⟩
      exact ⟨t,step.mpr ⟨good,b⟩⟩
    all_goals exact ⟨t,step.mpr ⟨good,b⟩⟩
  | call _ _ _ _ _ _ _ _ ih =>
    obtain ⟨t,b⟩ := ih (call.mp safe) h ok
    exact ⟨t,call.mpr b⟩
  | jp _ _ _ _ _ _ a b =>
    obtain ⟨t,x⟩ := a (jp.mp safe).1 h ok
    obtain ⟨u,y⟩ := b (jp.mp safe).2 _ t
    exact ⟨u,jp.mpr ⟨x,y⟩⟩
  | branch _ _ ih =>
    obtain ⟨t,b⟩ := ih (branch.mp safe).2 h ok
    exact ⟨t,branch.mpr ⟨(branch.mp safe).1,b⟩⟩
  | threadJoin => exact (joined safe).elim
  | nil a _ t => exact ⟨t,a⟩
  | cons _ _ a b arms _ t =>
    obtain ⟨u,x⟩ := a (cons.mp arms).1 _ t
    obtain ⟨v,y⟩ := b (cons.mp arms).2 _ u
    exact ⟨v,cons.mpr ⟨x,y⟩⟩
  | _ => exact ⟨ok,safe⟩

private theorem extend {acc} (stk : Spine acc) {is} :
    Code is → Spine (match is with
      | [] => acc
      | [j] => .step j :: acc
      | _ => .steps is :: acc) := by
  intro code
  split
  · exact @stk
  · intro e h; exact stk (step.mpr ⟨code _ (.head _),h⟩)
  intro e h; exact stk (steps code h)

private theorem rewritten {e} (safe : S e) (ww ft base s acc) (stk : Spine acc) :
    S (rewriteAux ww ft base s acc e) := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ s k i,
      A (rewriteArms ww ft base s k i es)) generalizing s acc with
  | step i e ih =>
    rw [rewriteAux]
    apply ih (step.mp safe).2
    intro e h
    exact extend stk (action (step.mp safe).1 s ww ft base) h
  | branch k es ih =>
    rw [rewriteAux]; apply stk
    obtain ⟨cond,arms⟩ := branch.mp safe
    cases get : Option.bind _ _ with
    | none => exact branch.mpr ⟨wireB _ cond,ih arms _ _ _⟩
    | some =>
      obtain ⟨_,_,hit⟩ := option_bind_some get
      exact choose (ih arms _ _ _) hit
  | jp _ _ _ _ _ _ a b =>
    rw [rewriteAux]
    exact stk (jp.mpr ⟨a (jp.mp safe).1 _ _ empty,b (jp.mp safe).2 _ _ empty⟩)
  | loop _ _ _ _ _ _ _ ih =>
    rw [rewriteAux]; apply stk
    apply steps
    · intro i m
      exact (hoisted (ih (loop.mp safe) _ _ empty) _ nil).1 i (List.mem_reverse.mp m)
    exact loop.mpr (hoisted (ih (loop.mp safe) _ _ empty) _ nil).2
  | call _ _ _ _ _ _ _ _ ih =>
    rw [rewriteAux]
    exact ih (call.mp safe) _ _ (fun h => stk (call.mpr h))
  | threadJoin => exact (joined safe).elim
  | nil h _ _ _ => exact h
  | cons _ _ a b h _ _ _ => exact cons.mpr ⟨a (cons.mp h).1 _ _ empty,b (cons.mp h).2 _ _ _⟩
  | _ => rw [rewriteAux]; exact stk ⟨rfl,rfl⟩

private theorem sink {i e} (ok : I i) (safe : S e) (d) :
    ∀ x, sinkOne i d e = some x → S x := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ xs, sinkArm i d es = some xs → A xs) with
  | step j e ih =>
    intro x h
    rw [sinkOne] at h
    iterate 2 obtain ⟨_,hit,h⟩ := option_bind_some h
    cases h
    exact step.mpr ⟨(step.mp safe).1,ih (step.mp safe).2 _ hit⟩
  | branch k es ih =>
    intro x h
    rw [sinkOne] at h
    iterate 2 obtain ⟨_,hit,h⟩ := option_bind_some h
    cases h
    exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2 _ hit⟩
  | cons e es a b arms xs h =>
    obtain ⟨x,y⟩ := cons.mp arms
    rw [sinkArm] at h
    split at h
    · obtain ⟨_,_,h⟩ := option_bind_some h
      cases h
      apply cons.mpr
      cases eq : sinkOne i d e with
      | none => exact ⟨step.mpr ⟨ok,x⟩,y⟩
      | some => exact ⟨a x _ eq,y⟩
    obtain ⟨_,hit,h⟩ := option_bind_some h
    cases h
    exact cons.mpr ⟨x,b y _ hit⟩
  | nil _ _ h => cases h
  | _ => intro x h; cases h

private theorem safeIf {b : Prop} [Decidable b] {x y : Expr}
    (l : S x) (r : S y) : S (if b then x else y) := by split <;> assumption

private theorem sunk {e} (safe : S e) : S (sinkPure e) := by
  induction e using Expr.rec (motive_2 := fun es => A es → A (sinkArms es)) with
  | step i e ih =>
    obtain ⟨ok,h⟩ := step.mp safe
    have tail := ih h
    cases i <;> simp only [sinkPure]
    case pure =>
      refine safeIf tail (safeIf ?_ (step.mpr ⟨ok,tail⟩))
      cases eq : sinkOne _ _ _ with
      | some => exact sink ok tail _ _ eq
      | none => exact step.mpr ⟨ok,tail⟩
    all_goals exact step.mpr ⟨ok,tail⟩
  | branch _ _ ih => exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2⟩
  | jp _ _ _ _ _ _ a b => exact jp.mpr ⟨a (jp.mp safe).1,b (jp.mp safe).2⟩
  | loop _ _ _ _ _ _ _ ih => exact loop.mpr (ih (loop.mp safe))
  | call _ _ _ _ _ _ _ _ ih => exact call.mpr (ih (call.mp safe))
  | threadJoin => exact (joined safe).elim
  | nil h => exact h
  | cons _ _ a b h => exact cons.mpr ⟨a (cons.mp h).1,b (cons.mp h).2⟩
  | _ => exact safe

private theorem draftSafe {p} (all : All p) (src) : All (draftIn p src) := by
  cases src with
  | none => exact all
  | some ts =>
    intro g m
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp m
    split
    · exact compacted (dce (sunk (rewritten (all _ mem) _ _ _ _ _ empty)) _ _)
    exact all _ mem

theorem algebra {p} (all : All p) : All (algOptProg p) :=
  algValidate all (draftSafe all (collectProgTypes p)) _ rfl

end Sequential.Algebra

namespace Sequential

theorem memory {p} (all : All p) : All (concMemOptProg p) := by
  have mid := memValidate all (Memory.draftSafe all true) _ rfl
  have goal := Memory.draftSafe all false
  unfold concMemOptProg MemOptConc.Replay.run MemOptConc.Replay.runWith
  dsimp only
  split
  · exact all
  split
  · exact mid
  split
  · exact mid
  split
  · exact memValidate mid goal _ rfl
  exact memValidate all goal _ rfl

theorem localPhase {p} (all : All p) : All (localOptProg p) := by
  intro f m
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
  exact renamed (dce (propagate (all _ ma) _ _) _ _)

end Sequential
open Sequential

theorem fullOptProg_solo {p : Prog} (solo : Solo.Program p) : Solo.Program (fullOptProg p) := by
  have frame := structural (structural (all_iff.mpr solo) .frame) .frame
  have structureSafe := structural (structural (structural frame .inlineLeaf) .rotate) .unfold
  exact all_iff.mp (Algebra.algebra (memory (localPhase structureSafe)))

end LambekX86Proof
