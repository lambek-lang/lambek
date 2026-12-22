import LambekX86Proof.ValFlatAnchoredRecipes

/-! Localize the function-wide rematerialization check to each binder.
Parameters, call results and transfer destinations cannot be recipes. -/
namespace LambekX86Proof.Flat.Stitch.Defs
open LambekBackend RegAlloc LambekSpec

structure Bound (f : MSSAFunc) (xs : List Nat) (rs : RoRematSpec) : Prop where
  unique : xs.Nodup
  remat : ∀ x ∈ xs, ∀ q, (homes f)[x]?.join = some (.remat q) → (x,q) ∈ rs

abbrev Scope (f : MSSAFunc) (c : RegAlloc.Env) (e : MSSAExpr) :=
  Bound f (tree (analyze c e)) e.recipes

variable {f : MSSAFunc} {c : RegAlloc.Env} {xs ys : List Nat} {ps qs : RoRematSpec}
  {e b n : MSSAExpr} {es : List MSSAExpr} {ds : MPorts} {i : MSSAInstr}

theorem Bound.left (ok : Bound f (xs ++ ys) (ps ++ qs)) (right : Domain ys qs) :
    Bound f xs ps := by
  obtain ⟨nd,_,diff⟩ := List.nodup_append.mp ok.unique
  refine ⟨nd,?_⟩
  intro x mem q atHome
  exact (List.mem_append.mp (ok.remat x (List.mem_append_left _ mem) q atHome)).resolve_right
    (fun h => diff x mem x (right _ _ h) rfl)

theorem Bound.right (ok : Bound f (xs ++ ys) (ps ++ qs)) (left : Domain xs ps) :
    Bound f ys qs := by
  obtain ⟨_,nd,diff⟩ := List.nodup_append.mp ok.unique
  refine ⟨nd,?_⟩
  intro x mem q atHome
  exact (List.mem_append.mp (ok.remat x (List.mem_append_right _ mem) q atHome)).resolve_left
    (fun h => diff x (left _ _ h) x mem rfl)

theorem split (ok : Bound f (xs ++ tree (analyze c e)) e.recipes) :
    Bound f xs [] ∧ Scope f c e := by
  change Bound f (xs ++ tree (analyze c e)) ([] ++ e.recipes) at ok
  exact ⟨ok.left (domainOf _ _),ok.right (by intro x q h; contradiction)⟩

theorem initial {view : ElfView} {m : MSSAProg} (ok : checkFlatX86 view m = true)
    (mem : f ∈ m.funcs) :
    Bound f (f.params.map Prod.fst) [] ∧ Scope f (envFor m.arch f) f.body :=
  split ⟨distinct ok mem,fun _ _ _ hit => origin ok mem hit⟩

theorem stepped (ok : Scope f c (.step i n)) :
    Bound f i.defs i.recipe.toList ∧ Scope f c n := by
  unfold Scope at ok
  rw [analyze.eq_def,tree,forest,forest,List.append_nil,MSSAExpr.recipes] at ok
  exact ⟨ok.left (domainOf _ _),ok.right (fun _ _ h => recipeDef (by simpa using h))⟩

theorem called {k args outs abi} (ok : Scope f c (.call k args outs abi n)) :
    Bound f outs [] ∧ Scope f c n := by
  unfold Scope at ok
  rw [analyze,tree,forest,forest,List.append_nil,MSSAExpr.recipes] at ok
  exact split ok

theorem looped {args} (ok : Scope f c (.loop args ds b)) :
    Bound f (ds.map Prod.fst) [] ∧
      Scope f {c with key := c.key+1, back := some ⟨ds,[c.key]⟩} b := by
  unfold Scope at ok
  rw [analyze,tree,forest,forest,List.append_nil,MSSAExpr.recipes] at ok
  exact split ok

theorem joined {j} (ok : Scope f c (.jp j ds b n)) :
    Bound f (ds.map Prod.fst) [] ∧ Scope f c b ∧
      Scope f {c with joins := c.joins.put j ⟨ds,(binder ds (analyze c b)).input⟩} n := by
  let next := {c with joins := c.joins.put j ⟨ds,(binder ds (analyze c b)).input⟩}
  unfold Scope at ok
  rw [analyze,tree,forest,forest,forest,List.append_nil,binder,tree,forest,forest,
    List.append_nil,MSSAExpr.recipes,append b] at ok
  have swap : Bound f (tree (analyze next n) ++ (ds.map Prod.fst ++ tree (analyze c b)))
      (n.recipes ++ b.recipes) := by
    refine ⟨ok.unique,fun x hit q get => ?_⟩
    exact List.mem_append.mpr (List.mem_append.mp (ok.remat x hit q get)).symm
  obtain ⟨params,body⟩ := split (swap.right (domainOf _ _))
  exact ⟨params,body,swap.left (fun _ _ h => List.mem_append_right _ (domainOf c b _ _ h))⟩

theorem arm (ok : Bound f (forest (analyzeArms c es)) (armRecipes es []))
    (hit : e ∈ es) : Scope f c e := by
  induction es with
  | nil => contradiction
  | cons a es ih =>
    rw [analyzeArms,forest,armRecipes,append] at ok
    rcases List.mem_cons.mp hit with rfl|mem
    · exact ok.left (domainArms _ _)
    exact ih (ok.right (domainOf _ _)) mem

theorem branched {q} (ok : Scope f c (.branch q es)) (hit : e ∈ es) :
    Scope f c e := by
  unfold Scope at ok
  rw [analyze,tree,MSSAExpr.recipes] at ok
  exact arm ok hit

end LambekX86Proof.Flat.Stitch.Defs
