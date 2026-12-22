import LambekX86Proof.ValFlatAnchoredDefs

/-! The recipe traversal is in syntax order, whereas the allocator
numbers the continuation before a join binder. Membership is sufficient
to relate the two because the allocation check enforces unique binders. -/
namespace LambekX86Proof.Flat.Stitch.Defs
open LambekBackend RegAlloc LambekSpec

variable {x : MVReg} {q : RematRecipe} {i : MSSAInstr} {env : RegAlloc.Env}
  {e : MSSAExpr} {es : List MSSAExpr} {rs : RoRematSpec}

theorem recipeDef (r : i.recipe = some (x,q)) : x ∈ i.defs := by
  unfold MSSAInstr.recipe at r
  split at r <;> cases r <;> exact .head _

mutual
theorem append (e : MSSAExpr) (rs : RoRematSpec) : e.recipes rs = e.recipes ++ rs := by
  cases e with
  | step i n =>
    rw [MSSAExpr.recipes,MSSAExpr.recipes,append n,List.append_assoc]
  | call k xs ds a n | join _ _ n | loop _ _ n =>
    rw [MSSAExpr.recipes,MSSAExpr.recipes,append n]
  | jp _ _ b n | spawn _ _ _ b n =>
    rw [MSSAExpr.recipes,MSSAExpr.recipes,append b,append n,append b n.recipes,List.append_assoc]
  | branch q es => rw [MSSAExpr.recipes,MSSAExpr.recipes,appendArms es]
  | _ => simp only [MSSAExpr.recipes,List.nil_append]

theorem appendArms (es : List MSSAExpr) (rs : RoRematSpec) :
    armRecipes es rs = armRecipes es [] ++ rs := by
  cases es with
  | nil => rfl
  | cons e es =>
    rw [armRecipes,armRecipes,append e,appendArms es,append e (armRecipes es []),List.append_assoc]
end

def Domain (xs : List Nat) (rs : RoRematSpec) :=
  ∀ x q, (x,q) ∈ rs → x ∈ xs

mutual
theorem domainOf (c : RegAlloc.Env) (e : MSSAExpr) : Domain (tree (analyze c e)) e.recipes := by
  intro x q hit
  cases e with
  | step i n =>
    rw [MSSAExpr.recipes] at hit
    rw [analyze.eq_def,tree,forest,forest,List.append_nil]
    rcases List.mem_append.mp hit with now|later
    · exact List.mem_append_left _ (recipeDef (by simpa using now))
    exact List.mem_append_right _ (domainOf c n _ _ later)
  | call _ _ _ _ n | join _ _ n =>
    rw [MSSAExpr.recipes] at hit
    rw [analyze,tree,forest,forest,List.append_nil]
    exact List.mem_append_right _ (domainOf c n _ _ hit)
  | loop _ _ n =>
    rw [MSSAExpr.recipes] at hit
    rw [analyze,tree,forest,forest,List.append_nil]
    exact List.mem_append_right _ (domainOf _ n _ _ hit)
  | jp _ _ b n =>
    rw [MSSAExpr.recipes,append b] at hit
    rw [analyze,tree,forest,forest,forest,List.append_nil,binder,tree,forest,forest,List.append_nil]
    apply List.mem_append_right
    rcases List.mem_append.mp hit with body|next
    · exact List.mem_append_right _ (List.mem_append_right _ (domainOf c b _ _ body))
    exact List.mem_append_left _ (domainOf _ n _ _ next)
  | spawn _ _ _ b n =>
    rw [MSSAExpr.recipes,append b] at hit
    rw [analyze,tree,forest,forest,forest,List.append_nil,tree,forest,forest,List.append_nil]
    apply List.mem_append_right
    rcases List.mem_append.mp hit with body|next
    · exact List.mem_append_left _ (List.mem_append_right _ (domainOf c b _ _ body))
    exact List.mem_append_right _ (domainOf c n _ _ next)
  | branch _ es =>
    rw [MSSAExpr.recipes] at hit
    rw [analyze,tree]
    exact List.mem_append_right _ (domainArms c es _ _ hit)
  | _ => simp [MSSAExpr.recipes] at hit

theorem domainArms (c : RegAlloc.Env) (es : List MSSAExpr) :
    Domain (forest (analyzeArms c es)) (armRecipes es []) := by
  intro x q hit
  cases es with
  | nil => contradiction
  | cons e es =>
    rw [armRecipes,append] at hit
    rw [analyzeArms,forest]
    exact List.mem_append.mpr ((List.mem_append.mp hit).imp
      (domainOf c e _ _) (domainArms c es _ _))
end
end LambekX86Proof.Flat.Stitch.Defs
