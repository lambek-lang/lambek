import LambekX86Proof.ValMachMeasureInfo
import LambekX86Proof.ValMachUnpack

/-! Locating the consecutive value and witness destinations of an arm
inside the interval reserved for all siblings. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {x y : Ctx} {a : Arm} {arms : List Arm} {k i : Nat} {t : V}
  {ds zs : List Nat}

theorem armInterval (atA : listGet arms k = some a)
    (full : ∀ a ∈ arms, a.shared = false) (fold : arms.foldlM reserve x = some y)
    (ids : a.vs.map Prod.fst = ds ++ zs) :
    ∃ n, x.vs.size ≤ n ∧ n + ds.length + zs.length ≤ y.vs.size ∧
      Segment (frontier n) (frontier (n + ds.length)) ds ∧
      Segment (frontier (n + ds.length)) (frontier (n + ds.length + zs.length)) zs := by
  induction arms generalizing k x with
  | nil => cases k <;> cases atA
  | cons u us ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨b,head,tail⟩ := option_bind_some fold
    obtain ⟨names,size⟩ := reserveNames head (full u (.head _))
    cases k with
    | succ k =>
      obtain ⟨n,lo,rest⟩ := ih (k := k) atA (fun a m => full a (.tail _ m)) tail
      exact ⟨n,Nat.le_trans (reserve_inv head).1.vs lo,rest⟩
    | zero =>
      cases atA
      have len := congrArg List.length ids
      rw [List.length_map,List.length_append] at len
      rw [ids,len,← List.range'_append,Nat.one_mul] at names
      have lengths : ds.length = (List.range' x.vs.size ds.length).length := by simp
      obtain ⟨left,right⟩ := List.append_inj names lengths
      refine ⟨x.vs.size,Nat.le_refl _,?_,⟨?_,?_,rfl⟩,⟨?_,?_,rfl⟩⟩
      · rw [Nat.add_assoc,← len,← size]
        exact reserveSize tail
      · rw [frontier_size]; exact left
      · simp only [frontier_size]
      · rw [frontier_size]; exact right
      · simp only [frontier_size]

end LambekX86Proof.ValMach
