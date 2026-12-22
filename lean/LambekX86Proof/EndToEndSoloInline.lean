import LambekX86Proof.EndToEndSoloBase

namespace LambekX86Proof.Sequential
open LambekSpec LambekSpec.Passes StructOpt

private theorem after {k : Return} {i} (h : S k.next) : S (k.afterStep i).next := by
  unfold Return.afterStep; split <;> exact h

private theorem header {k : Return} {ρ ps cs vs ks u} (h : S k.next)
    (ok : k.header ρ ps cs = some (vs,ks,u)) : S u.next := by
  iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok; exact h

private theorem spliceSafe {e} (safe : S e) (ρ) (k : Return) (n x m) (next : S k.next)
    (ok : splice ρ k n e = some (x,m)) : S x := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ ρ (k : Return) n xs m,
      S k.next → spliceArms ρ k n es = some (xs,m) → A xs)
      generalizing ρ k n x m with
  | step _ _ ih =>
    rw [splice] at ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := option_bind_some ok
    cases eq
    exact step.mpr ⟨wireI _ (step.mp safe).1,ih (step.mp safe).2 _ _ _ _ _ (after next) hit⟩
  | branch _ _ ih =>
    rw [splice] at ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := option_bind_some ok
    cases eq
    exact branch.mpr ⟨wireB _ (branch.mp safe).1,ih (branch.mp safe).2 _ _ _ _ _ next hit⟩
  | jp _ _ _ _ _ _ a rhs =>
    rw [splice] at ok
    obtain ⟨⟨_,_,_⟩,head,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,left,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,right,ok⟩ := option_bind_some ok
    cases ok
    exact jp.mpr ⟨a (jp.mp safe).1 _ _ _ _ _ (header next head) left,
      rhs (jp.mp safe).2 _ _ _ _ _ next right⟩
  | loop _ _ _ _ _ _ _ ih =>
    rw [splice] at ok
    obtain ⟨⟨_,_,_⟩,head,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact loop.mpr (ih (loop.mp safe) _ _ _ _ _ (header next head) hit)
  | ret =>
    rw [splice] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · unfold Opening.exit at ok
        split at ok <;> try contradiction
        obtain ⟨_,_,ok⟩ := option_bind_some ok
        cases ok; exact ⟨rfl,rfl⟩
      cases ok; exact ⟨rfl,rfl⟩
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; exact normal next _ _ _ empty
  | nil h _ _ _ _ _ _ hit =>

    cases hit; exact h
  | cons _ _ a b h _ _ _ _ _ tail hit =>

    rw [spliceArms] at hit
    obtain ⟨⟨_,_⟩,left,hit⟩ := option_bind_some hit
    obtain ⟨⟨_,_⟩,right,hit⟩ := option_bind_some hit
    cases hit
    exact cons.mpr ⟨a (cons.mp h).1 _ _ _ _ _ tail left,b (cons.mp h).2 _ _ _ _ _ tail right⟩
  | _ => simp only [splice] at ok; cases ok <;> exact ⟨rfl,rfl⟩

private theorem opening {p x ds es q e a} (safe : S e)
    (ok : opening? p x ds es q e = some a) : S a.next := by
  unfold opening? at ok
  split at ok <;> try contradiction
  iterate 5 obtain ⟨_,_,ok⟩ := option_bind_some ok
  cases ok
  exact (step.mp safe).2

private theorem betaSafe {g : Func} {live vs cs ds es σ q next b env ctx out post}
    (body : S g.body) (tail : S next)
    (ok : beta g live vs cs ds es σ q next b (opening? env ctx ds es q next) =
      some (out,post)) : S out := by
  unfold beta at ok
  iterate 5 obtain ⟨_,_,ok⟩ := option_bind_some ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok
  · obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact spliceSafe body _ _ _ _ _ tail hit
  split at ok
  · rename_i h
    obtain ⟨_,suf,ok⟩ := option_bind_some ok
    cases suf
    obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok
    exact jp.mpr ⟨normal (opening tail h) _ _ _ empty,spliceSafe body _ _ _ _ _ tail hit⟩
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,suf,ok⟩ := option_bind_some ok
  cases suf
  obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
  cases ok
  exact jp.mpr ⟨normal tail _ _ _ empty,spliceSafe body _ _ _ _ _ tail hit⟩

private theorem inlineSafe {p : Verify.Env} (all : ∀ i g, p.functions.get i = some g → S g.body)
    {e} (safe : S e) (f x b out n y) (ok : inlineExpr p f x b e = some (out,n,y)) : S out := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ x b out n y specs,
      inlineArms p f x b es specs = some (out,n,y) → A out)
      generalizing x b out n y with
  | step _ _ ih =>
    rw [inlineExpr] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact step.mpr ⟨(step.mp safe).1,ih (step.mp safe).2 _ _ _ _ _ hit⟩
  | branch _ _ ih =>
    rw [inlineExpr] at ok
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2 _ _ _ _ _ _ hit⟩
  | call _ _ _ _ _ _ _ _ ih =>
    rw [inlineExpr] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,hit,ok⟩ := option_bind_some ok
    have tail := ih (call.mp safe) _ _ _ _ _ hit
    dsimp only at ok
    repeat' first | split at ok | (cases ok; exact call.mpr tail) |
      (rename_i found _ _ _ run; cases ok; exact betaSafe (all _ _ found) tail run)
  | jp _ _ _ _ _ _ a rhs =>
    rw [inlineExpr] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,left,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,right,ok⟩ := option_bind_some ok
    cases ok
    exact jp.mpr ⟨a (jp.mp safe).1 _ _ _ _ _ left,rhs (jp.mp safe).2 _ _ _ _ _ right⟩
  | loop _ _ _ _ _ _ _ ih =>
    rw [inlineExpr] at ok
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact loop.mpr (ih (loop.mp safe) _ _ _ _ _ hit)
  | threadJoin => exact (joined safe).elim
  | nil h _ _ _ _ _ specs hit =>
    cases specs <;> cases hit; exact h
  | cons _ _ a b h _ _ _ _ _ specs hit =>
    cases specs with
    | nil => cases hit
    | cons =>
      rw [inlineArms] at hit
      obtain ⟨_,_,hit⟩ := option_bind_some hit
      obtain ⟨⟨_,_,_⟩,left,hit⟩ := option_bind_some hit
      obtain ⟨⟨_,_,_⟩,right,hit⟩ := option_bind_some hit
      cases hit
      exact cons.mpr ⟨a (cons.mp h).1 _ _ _ _ _ left,b (cons.mp h).2 _ _ _ _ _ _ right⟩
  | _ => cases ok; exact safe

theorem expandSafe {p env f g} (all : All p) (index : Verify.index p = some env)
    (safe : S f.body) (ok : expandIn env f = some g) : S g.body := by
  unfold expandIn at ok
  iterate 4 obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨⟨_,_,_⟩,hit,ok⟩ := option_bind_some ok
  cases ok
  apply compacted
  refine inlineSafe ?_ safe _ _ _ _ _ _ hit
  intro i g h
  rw [Verify.index_functions index] at h
  exact all _ (List.mem_of_find?_eq_some h)

end LambekX86Proof.Sequential
