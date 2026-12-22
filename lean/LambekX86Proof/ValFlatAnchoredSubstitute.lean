import LambekX86Proof.ValFlatAnchoredNumber

/-! Membership semantics of liveness substitution. Formal variables for
loop captures sit above the entire domain of actual register classes. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc LambekSpec

def fill (env : Captures) (xs : List Nat) := match env with
  | .nil => xs
  | _ => xs.foldr (fun x t => match env.get x with
    | some vs => unionLive vs t
    | none => if t.contains x then t else x::t) []

def resolve (env : Captures) (x : Nat) := (env.get x).getD [x]

def Ranged (n : Nat) (xs : List Nat) := ∀ x ∈ xs, x < n

variable {env : Captures} {xs ys : List Nat} {n k i x : Nat}

theorem nilGet {α : Type} (x : Nat) : (Verify.Table.nil : Verify.Table α).get x = none := by
  unfold Verify.Table.get
  cases (x+1).log2 <;> rfl

theorem union (x : Nat) (xs ys : List Nat) :
    x ∈ unionLive xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  simp only [unionLive,List.mem_append,List.mem_filter,Bool.not_eq_true']
  by_cases h : x ∈ xs <;> simp [h]

theorem member : x ∈ fill env xs ↔ ∃ z ∈ xs, x ∈ resolve env z := by
  cases env
  · simp [fill,resolve,nilGet]
  all_goals
    simp only [fill]
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.foldr_cons]
      split
      · rename_i vs eq
        rw [union,ih]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,resolve,eq,
          Option.getD_some]
      · rename_i eq
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
        rw [← ih]
        unfold resolve
        rw [eq,Option.getD_none,List.mem_singleton]
        split
        · rename_i hit
          exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ List.contains_iff_mem.mp hit) id⟩
        exact List.mem_cons

end LambekX86Proof.Flat.Stitch.Live
