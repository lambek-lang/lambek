import LambekX86Proof.EndToEndSoloBase

namespace LambekX86Proof.Sequential.Memory
open LambekSpec LambekSpec.Passes StructOpt MemOptConc

private def Optional (op : Option Instr) := ∀ i, op = some i → I i

private theorem add {op e} (a : Optional op) (b : S e) : S (prepend op e) := by
  cases op with
  | none => exact b
  | some i => exact step.mpr ⟨a i rfl,b⟩

private theorem actionSafe {i} (ok : I i) (ft plain s e) :
    Optional (action ft plain s i e).1 := by
  unfold action
  dsimp only
  split
  all_goals
    try split
    all_goals
      intro v hit
      cases hit <;> first | exact wireI _ ok | rfl

private theorem evidenceSafe {e} (safe : S e) (ft w ev) : S (evidence ft w ev e) := by
  unfold evidence
  split
  · exact safe
  split
  · exact jp.mpr ⟨⟨rfl,rfl⟩,safe⟩
  exact safe

private theorem selected {p ft fresh s k es f} (ok : select p ft fresh s k es = some f) :
    Optional f.before := by
  unfold select at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> cases ok <;> intro i h <;> cases h <;> rfl
  · iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; intro i h; cases h
  · obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    obtain ⟨⟨res,_⟩,scan,ok⟩ := option_bind_some ok
    dsimp only at ok
    cases res with
    | none =>
      iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
      cases ok; intro i h; cases h
    | some res =>
      cases ok
      generalize (s.witnesses.get _).getD [] = xs at scan
      induction xs with
      | nil => rw [List.forIn_nil] at scan; cases scan
      | cons a xs ih =>
        rw [List.forIn_cons] at scan
        repeat' first | split at scan | exact ih scan |
          (simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some] at scan;
           first | exact ih scan | (cases scan; intro i h; cases h <;> rfl))
  · obtain ⟨⟨_,_,_⟩,_,ok⟩ := option_bind_some ok
    dsimp only at ok
    split at ok
    · rename_i hit _
      cases ok; cases hit <;> intro i h <;> cases h
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> try contradiction
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; intro i h; cases h

private theorem hoisted (ft s inner vs cs ds ts b) :
    Optional ((hoist ft s inner vs cs ds ts b).getD (none,inner)).1 := by
  cases h : hoist ft s inner vs cs ds ts b with
  | none => intro i e; cases e
  | some pair =>
    unfold hoist at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h <;> try contradiction
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    repeat' first | dsimp only at h | split at h | (obtain ⟨_,_,h⟩ := option_bind_some h) |
      (cases h; intro i hit; cases hit <;> rfl)

private theorem rewritten {e} (safe : S e) (p ft plain n s acc) (stk : Spine acc) :
    S (rewriteAux p ft plain n s acc e) := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ s k i,
      A (rewriteArms p ft plain n s k i es)) generalizing s acc with
  | step i e ih =>
    rw [rewriteAux]
    apply ih (step.mp safe).2
    dsimp only
    split
    · rename_i hit
      exact fun h => stk (step.mpr ⟨actionSafe (step.mp safe).1 _ _ _ _ _ hit,h⟩)
    exact stk
  | branch k es ih =>
    rw [rewriteAux]; apply stk
    obtain ⟨cond,arms⟩ := branch.mp safe
    dsimp only
    split
    · rename_i hit
      apply evidenceSafe
      apply add (selected hit)
      cases h : listGet _ _ with
      | none => exact safe
      | some => exact choose (ih arms _ _ _) h
    exact branch.mpr ⟨wireB _ cond,ih arms _ _ _⟩
  | jp _ _ _ _ _ _ a b =>
    rw [rewriteAux]
    exact stk (jp.mpr ⟨a (jp.mp safe).1 _ _ empty,b (jp.mp safe).2 _ _ empty⟩)
  | loop _ _ _ _ _ _ _ ih =>
    rw [rewriteAux]
    exact stk (add (hoisted _ _ _ _ _ _ _ _) (loop.mpr (ih (loop.mp safe) _ _ empty)))
  | call target _ _ _ _ _ _ _ ih =>
    cases target <;> rw [rewriteAux] <;>
      first | exact ih (call.mp safe) _ _ (fun h => stk (call.mpr h)) | simp
  | threadJoin => exact (joined safe).elim
  | nil h _ _ _ => exact h
  | cons _ _ a b h _ _ _ => exact cons.mpr ⟨a (cons.mp h).1 _ _ empty,b (cons.mp h).2 _ _ _⟩
  | _ => rw [rewriteAux]; exact stk ⟨rfl,rfl⟩

theorem draftSafe {p} (all : All p) (probes) : All (MemOptConc.draft p (probes := probes)) := by
  unfold MemOptConc.draft
  split
  · intro f m
    obtain ⟨g,mem,rfl⟩ := List.mem_map.mp m
    split
    · exact all _ mem
    cases h : preflight _ _ _ _ _ _ with
    | none => exact all _ mem
    | some a =>
      unfold preflight at h
      iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
      cases h
      exact compacted (rewritten (all _ mem) _ _ _ _ _ _ empty)
  exact all

end LambekX86Proof.Sequential.Memory
