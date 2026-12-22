import LambekX86Proof.EndToEndSoloBase

namespace LambekX86Proof.Sequential
open LambekSpec LambekSpec.Passes StructOpt

private theorem clone {e} (safe : S e) (ρ js dom n x m)
    (ok : cloneExit ρ js dom n e = some (x,m)) : S x := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ ρ js dom n xs m,
      cloneExitArms ρ js dom n es = some (xs,m) → A xs)
      generalizing ρ js dom n x m with
  | step _ _ ih =>
    rw [cloneExit] at ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := option_bind_some ok
    cases eq
    exact step.mpr ⟨wireI _ (step.mp safe).1,ih (step.mp safe).2 _ _ _ _ _ _ hit⟩
  | branch _ _ ih =>
    rw [cloneExit] at ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := option_bind_some ok
    cases eq
    exact branch.mpr ⟨wireB _ (branch.mp safe).1,ih (branch.mp safe).2 _ _ _ _ _ _ hit⟩
  | jp _ _ _ _ _ _ a b =>
    rw [cloneExit] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,left,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,right,ok⟩ := option_bind_some ok
    cases ok
    exact jp.mpr ⟨a (jp.mp safe).1 _ _ _ _ _ _ left,b (jp.mp safe).2 _ _ _ _ _ _ right⟩
  | loop _ _ _ _ _ _ _ ih =>
    rw [cloneExit] at ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact loop.mpr (ih (loop.mp safe) _ _ _ _ _ _ hit)
  | call _ _ _ _ _ _ _ _ ih =>
    rw [cloneExit] at ok
    obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact call.mpr (ih (call.mp safe) _ _ _ _ _ _ hit)
  | threadJoin => exact (joined safe).elim
  | nil h _ _ _ _ _ _ hit =>

    cases hit; exact h
  | cons _ _ a b h _ _ _ _ _ _ hit =>

    rw [cloneExitArms] at hit
    obtain ⟨⟨_,_⟩,left,hit⟩ := option_bind_some hit
    obtain ⟨⟨_,_⟩,right,hit⟩ := option_bind_some hit
    cases hit
    exact cons.mpr ⟨a (cons.mp h).1 _ _ _ _ _ _ left,b (cons.mp h).2 _ _ _ _ _ _ right⟩
  | _ => rw [cloneExit] at ok; cases ok; exact ⟨rfl,rfl⟩

private theorem test {e h} (safe : S e) (hit : peelTest e = some h) :
    B h.cond ∧ S h.left ∧ S h.right := by
  induction e using Expr.rec (motive_2 := fun _ => True) generalizing h with
  | step i e ih =>
    unfold peelTest at hit
    split at hit <;> try contradiction
    rename_i same; cases same
    obtain ⟨_,prev,hit⟩ := option_bind_some hit
    cases hit
    have result := ih (step.mp safe).2 prev
    exact result
  | branch =>
    unfold peelTest at hit
    split at hit <;> try contradiction
    rename_i same; cases same
    split at hit <;> cases hit <;>
      exact ⟨(branch.mp safe).1,(branch.mp safe).2 _ (.head _),(branch.mp safe).2 _ (.tail _ (.head _))⟩
  | nil | cons => trivial
  | _ => cases hit

private def Tests (gs : List GuardStep) := ∀ g ∈ gs, S g.out ∧ B g.test.cond

private theorem peel {e} (safe : S e) (d n) :
    S (peelGuards d n e).body ∧ Tests (peelGuards d n e).tests := by
  induction d generalizing e n with
  | zero => exact ⟨safe,fun _ m => nomatch m⟩
  | succ d ih =>
    rw [peelGuards]
    simp only [Id.run,pure]
    split <;> try exact ⟨safe,by simp [Tests]⟩
    rename_i h hit
    obtain ⟨cond,left,right⟩ := test safe hit
    split <;> try exact ⟨safe,by simp [Tests]⟩
    obtain ⟨body,rest⟩ := ih (e := if (backs h.right).isEmpty then h.left else h.right)
      (by split <;> assumption) (n - cost (GuardStep.mk h (backs h.right).isEmpty).out)
    generalize he : (if (backs h.right).isEmpty then h.left else h.right) = nxt at body rest ⊢
    split <;> try exact ⟨safe,by simp [Tests]⟩
    refine ⟨body,?_⟩
    intro g m
    rcases List.mem_cons.mp m with rfl | later
    · exact ⟨by unfold GuardStep.out; split <;> assumption,cond⟩
    exact rest _ later

private theorem tests {gs onBody ρ n x m} (safe : S onBody) (all : Tests gs)
    (ok : cloneTests ρ onBody n gs = some (x,m)) : S x := by
  induction gs generalizing n x m with
  | nil => cases ok; exact safe
  | cons g gs ih =>
    rw [cloneTests] at ok
    obtain ⟨⟨out,_⟩,left,ok⟩ := option_bind_some ok
    obtain ⟨⟨next,_⟩,right,ok⟩ := option_bind_some ok
    cases ok
    obtain ⟨h,cond⟩ := all g (.head _)
    have a := clone h _ _ _ _ _ _ left
    have b := ih (fun _ m => all _ (.tail _ m)) right
    have arms : A (if g.bodyFirst then [next,out] else [out,next]) := by
      split <;> simp [A,a,b]
    have branchOk := branch.mpr ⟨wireB ρ cond,arms⟩
    generalize g.test.pre = pre
    induction pre with
    | nil => exact branchOk
    | cons hd _ prev => exact step.mpr ⟨rfl,prev⟩

private theorem guardSafe {g : LoopGuard} {vs cs w e n x m} (all : Tests g.chain.tests)
    (safe : S e) (hit : cloneGuard g vs cs w e n = some (x,m)) : S x := by
  unfold cloneGuard at hit
  refine tests ?_ all hit
  cases e <;> first | exact safe | exact loop.mpr (loop.mp safe) | exact ⟨rfl,rfl⟩

private theorem slide {e} (safe : S e) (g n x m)
    (edge : ∀ vs cs w n a b, BackEdit.apply g vs cs w n = some (a,b) → S a)
    (ok : slideBacks g n e = some (x,m)) : S x := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ n xs m,
      slideArms g n es = some (xs,m) → A xs) generalizing n x m with
  | step _ _ ih =>
    rw [slideBacks] at ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := option_bind_some ok
    cases eq; exact step.mpr ⟨(step.mp safe).1,ih (step.mp safe).2 _ _ _ hit⟩
  | branch _ _ ih =>
    rw [slideBacks] at ok
    obtain ⟨⟨_,_⟩,hit,eq⟩ := option_bind_some ok
    cases eq; exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2 _ _ _ hit⟩
  | jp _ _ _ _ _ _ a b =>
    rw [slideBacks] at ok
    obtain ⟨⟨_,_⟩,left,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,right,ok⟩ := option_bind_some ok
    cases ok; exact jp.mpr ⟨a (jp.mp safe).1 _ _ _ left,b (jp.mp safe).2 _ _ _ right⟩
  | call _ _ _ _ _ _ _ _ ih =>
    rw [slideBacks] at ok
    obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok; exact call.mpr (ih (call.mp safe) _ _ _ hit)
  | threadJoin => exact (joined safe).elim
  | contLoop => exact edge _ _ _ _ _ _ ok
  | nil h _ _ _ hit => cases hit; exact h
  | cons _ _ a b h _ _ _ hit =>

    rw [slideArms] at hit
    obtain ⟨⟨_,_⟩,left,hit⟩ := option_bind_some hit
    obtain ⟨⟨_,_⟩,right,hit⟩ := option_bind_some hit
    cases hit; exact cons.mpr ⟨a (cons.mp h).1 _ _ _ left,b (cons.mp h).2 _ _ _ right⟩
  | _ => cases ok; exact safe

private theorem rotatePath {vs ks w ps cs q b n x m} (safe : S b)
    (ok : rotateChain vs ks w ps cs q b n = some (x,m)) : S x := by
  unfold rotateChain at ok
  obtain ⟨chain,h,ok⟩ := option_bind_some ok
  obtain ⟨⟨_,_⟩,path,ok⟩ := option_bind_some ok
  obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
  cases ok
  unfold peelGuardChain at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  have orig : S (guardPrefix b) := by
    unfold guardPrefix
    split <;> first | exact safe | split <;> first | exact safe | exact (jp.mp safe).2
  obtain ⟨body,all⟩ := peel orig 8 24
  have news := slide body (.slide ⟨peelGuards 8 24 (guardPrefix b),ps.map Prod.fst,cs.map Prod.fst⟩) _ _ _ (fun vs ks w _ _ _ e =>
    guardSafe (e := .contLoop vs ks w) all ⟨rfl,rfl⟩ e) path
  exact guardSafe all (loop.mpr news) hit

private theorem rotated {vs ks w ps cs q b n x m} (safe : S b)
    (ok : rotateLoop vs ks w ps cs q b n = some (x,m)) : S x := by
  unfold rotateLoop at ok
  split at ok
  · iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,out,ok⟩ := option_bind_some ok
    obtain ⟨⟨_,_⟩,hit,ok⟩ := option_bind_some ok
    cases ok
    exact jp.mpr ⟨clone (jp.mp safe).1 _ _ _ _ _ _ out,
      rotatePath (plugSafe (jp.mp safe).2 _ _ (fun _ _ _ _ => ⟨rfl,rfl⟩)) hit⟩
  exact rotatePath safe ok

private theorem copied {vs cs b n x m} (safe : S b)
    (ok : unfoldOnce vs cs b b n = some (x,m)) : S x :=
  slide safe (.copy vs cs b) _ _ _ (fun _ _ _ _ _ _ hit => clone safe _ _ _ _ _ _ hit) ok

private theorem unfolded {vs ks w ps cs q b n x m} (safe : S b)
    (ok : unfoldLoop vs ks w ps cs q b n = some (x,m)) : S x := by
  unfold unfoldLoop at ok
  iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨⟨_,_⟩,one,ok⟩ := option_bind_some ok
  dsimp only at ok
  split at ok <;> obtain ⟨⟨_,_⟩,two,ok⟩ := option_bind_some ok <;> cases ok <;> apply loop.mpr
  · exact copied (copied safe one) two
  cases two; exact copied safe one

private theorem loops {e} (safe : S e) (copies n) : S (loopExpr copies n e).1 := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ n, A (loopArms copies n es).1)
      generalizing n with
  | step _ _ ih => exact step.mpr ⟨(step.mp safe).1,ih (step.mp safe).2 _⟩
  | branch _ _ ih => exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2 _⟩
  | call _ _ _ _ _ _ _ _ ih => exact call.mpr (ih (call.mp safe) _)
  | jp _ _ _ _ _ _ a b => exact jp.mpr ⟨a (jp.mp safe).1 _,b (jp.mp safe).2 _⟩
  | loop _ _ _ _ _ _ _ ih =>
    have body := ih (loop.mp safe) n
    rw [loopExpr]; dsimp only
    split
    · cases h : unfoldLoop _ _ _ _ _ _ _ _ with
      | none => exact loop.mpr body
      | some a => exact unfolded body h
    cases h : rotateLoop _ _ _ _ _ _ _ _ with
    | none => exact loop.mpr body
    | some a => exact rotated body h
  | threadJoin => exact (joined safe).elim
  | nil h _ => exact h
  | cons _ _ a b h _ => exact cons.mpr ⟨a (cons.mp h).1 _,b (cons.mp h).2 _⟩
  | _ => exact safe

theorem editSafe {f : Func} {copies g} (safe : S f.body) (hit : editLoops copies f = some g) :
    S g.body := by
  unfold editLoops at hit
  iterate 2 obtain ⟨_,_,hit⟩ := option_bind_some hit
  cases hit
  exact compacted (loops safe _ _)

end LambekX86Proof.Sequential
