import LambekX86Proof.ValFlatAnchoredSubstitute

/-! Eliminate the scope table after checking. All real uses and definitions
are below the first formal loop variable. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

structure Small (n : Nat) (p : Point) : Prop where
  valid : p.valid = true
  uses : Ranged n p.uses
  defs : Ranged n p.defs

mutual
def Sized (n : Nat) : RegAlloc.Tree → Prop
  | .node p bs => Small n p ∧ SizedArms n bs

def SizedArms (n : Nat) : List RegAlloc.Tree → Prop
  | [] => True
  | b::bs => Sized n b ∧ SizedArms n bs
end

abbrev ScopeTable := Verify.Table Unit

def BelowKey (n : Nat) (t : ScopeTable) := ∀ i, (t.get i).isSome → i < n

variable {n : Nat} {cs : Classes} {xs : List Nat} {t : ScopeTable}

theorem BelowKey.extend (h : BelowKey n t) (range : Ranged n xs) :
    BelowKey n (xs.foldl (fun u x => u.put x ()) t) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih =>
    refine ih ?_ (fun u mem => range _ (.tail _ mem))
    intro i hit
    by_cases eq : i = x
    · exact eq.symm ▸ range x (.head _)
    rw [Verify.Table.get_put_ne _ _ eq] at hit
    exact h i hit

mutual
theorem sized {t : ScopeTable} {b : RegAlloc.Tree} (h : BelowKey cs.size t)
    (ok : V3.scopedTree cs t b = true) : Sized cs.size b := by
  cases b with
  | node p bs =>
    rw [V3.scopedTree] at ok
    simp only [Bool.and_eq_true,List.all_eq_true] at ok
    obtain ⟨⟨⟨valid,uses⟩,defs⟩,arms⟩ := ok
    have range : Ranged cs.size p.defs := by
      intro i mem
      have some := defs i mem
      cases eq : cs[i]? with
      | none => rw [eq] at some; contradiction
      | some => obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp eq; exact lt
    exact ⟨⟨valid,fun i mem => h i (uses i mem),range⟩,sizedArms (h.extend range) arms⟩

theorem sizedArms {t : ScopeTable} {bs : List RegAlloc.Tree} (h : BelowKey cs.size t)
    (ok : V3.scopedArms cs t bs = true) : SizedArms cs.size bs := by
  cases bs with
  | nil => trivial
  | cons b bs =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨sized h left,sizedArms h right⟩
end

theorem checked {m : MSSAProg} {fn : MSSAFunc} (alloc : checkAlloc m = true)
    (mem : fn ∈ m.funcs) : Sized fn.classes.size (analyze (envFor m.arch fn) fn.body) := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp alloc).2 _ mem
  have v3 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [V3.valid,Bool.and_eq_true] at v3
  have scope : V3.scopeOK m.arch fn = true := v3.1.1.1.1.1.1.1.1.1
  unfold V3.scopeOK at scope
  have bound : BelowKey fn.classes.size .nil := by
    intro i h
    rw [nilGet] at h
    contradiction
  exact (sized bound scope).2.1

def Clear (n : Nat) (env : Captures) := ∀ x, x < n → env.get x = none

theorem Clear.put {env : Captures} {k : Nat} (h : Clear n env) (le : n ≤ k) :
    Clear n (env.put k xs) := by
  intro i lt
  rw [Verify.Table.get_put_ne _ _ (show i ≠ k by omega),h i lt]

end LambekX86Proof.Flat.Stitch.Live
