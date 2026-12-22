import LambekX86Proof.ValFlatAnchoredOutput
import LambekSpec.VerifyProps

/-! Recover the domain and uniqueness of binders by erasing the liveness
annotations of numbered points. -/
namespace LambekX86Proof.Flat.Stitch.Defs
open LambekBackend RegAlloc LambekSpec
open Verify.Table

mutual
def tree : RegAlloc.Tree → List MVReg
  | .node pt cs => pt.defs ++ forest cs

def forest : List RegAlloc.Tree → List MVReg
  | [] => []
  | b::bs => tree b ++ forest bs
end

mutual
theorem numbered (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat)
    (acc : Array Point) (b : RegAlloc.Tree) :
    (numberTree env rs locked depth acc b).toList.flatMap Point.defs =
      acc.toList.flatMap Point.defs ++ tree b := by
  cases b with
  | node p cs =>
    rw [numberTree.eq_def]
    dsimp only
    rw [arms,Array.toList_push,List.flatMap_append,List.append_assoc,tree]
    simp only [List.flatMap_singleton]

theorem arms (env : Captures) (rs : List Nat) (locked split : Bool)
    (depth : Nat) (acc : Array Point) (cs : List RegAlloc.Tree) :
    (numberArms env rs locked split depth acc cs).toList.flatMap Point.defs =
      acc.toList.flatMap Point.defs ++ forest cs := by
  cases cs with
  | nil => simp only [numberArms,forest,List.append_nil]
  | cons b bs =>
    rw [numberArms]
    rw [arms,numbered,List.append_assoc,forest]
end

theorem domain (arch : ArchId) (f : MSSAFunc) :
    (liveness arch f).flatMap Point.defs =
      f.params.map Prod.fst ++ tree (analyze (envFor arch f) f.body) := by
  unfold liveness
  dsimp only
  rw [numbered,tree,forest,forest]
  simp

theorem unique {xs : List Nat} (ok : Verify.unique xs = true) : xs.Nodup := by
  obtain ⟨_,made⟩ := Option.isSome_iff_exists.mp ok
  simpa [Function.comp_def] using make_keys_unique made

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc}
  {x : MVReg} {q : RematRecipe}

theorem fromFold {rs : RoRematSpec} {t : Verify.Table RematRecipe}
    (get : (rs.foldl (fun t (x,q) => t.put x q) t).get x = some q) :
    t.get x = some q ∨ (x,q) ∈ rs := by
  induction rs generalizing t with
  | nil => exact .inl get
  | cons p rs ih =>
    obtain ⟨u,v⟩ := p
    rw [List.foldl_cons] at get
    rcases ih get with new|mem
    · by_cases eq : x = u
      · subst u
        rw [get_put_same] at new
        cases new
        exact .inr (.head _)
      exact .inl ((get_put_ne _ _ eq).symm.trans new)
    exact .inr (.tail _ mem)

theorem checked (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs) :
    V3.valid m.arch fn (liveness m.arch fn) (homes fn) = true := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checkFlatX86_alloc ok)).2 fn member
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1

theorem origin (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (home : (homes fn)[x]?.join = some (.remat q)) : (x,q) ∈ fn.body.recipes := by
  have v3 := checked ok member
  simp only [V3.valid,Bool.and_eq_true] at v3
  have hit := List.all_eq_true.mp v3.1.1.2 _ (homeMember home)
  have get := eq_of_beq (Bool.and_eq_true_iff.mp hit).1
  rw [eq_of_beq v3.1.1.1.2] at get
  rcases fromFold get with empty|mem
  · rw [Verify.Table.get,Verify.Table.read] at empty
    contradiction
  exact (List.mem_filter.mp mem).1

theorem distinct (ok : checkFlatX86 view m = true) (member : fn ∈ m.funcs) :
    (fn.params.map Prod.fst ++ tree (analyze (envFor m.arch fn) fn.body)).Nodup := by
  rw [← domain]
  have v3 := checked ok member
  simp only [V3.valid,Bool.and_eq_true] at v3
  exact unique v3.1.1.1.1.1.1.1.1.2

end LambekX86Proof.Flat.Stitch.Defs
