import LambekX86Proof.ValFlatAnchoredIo

/-! Freeing a dynamic allocation removes exactly one live mapping.
Stack colours and the private frame retain their addresses. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {h g : RawHeap} {l i : Nat} {b : AllocBlock} {map : HeapMap} {v y : V}
  {base len : U64} {xs : Colours} {fr : NativeLower.Frame} {ss : MSSASlots}
  {top sp frameBytes lo hi : Nat} {fp : Footprint}

structure BlockRelease (h g : RawHeap) (l : Nat) (map : HeapMap) (base len : U64) : Prop where
  free : h.freeBlock l = some g
  entry : map l = some (base,len)
  dynamic : ∃ c, Live h l c ∧ c.isStack = false ∧ c.isStatic = false

namespace BlockRelease
variable (step : BlockRelease h g l map base len)
include step

theorem other (ne : i ≠ l) : g.getBlock i = h.getBlock i := by
  have done := step.free
  unfold RawHeap.freeBlock at done
  split at done <;> try contradiction
  rename_i a ha
  split at done <;> try contradiction
  cases done
  have loc := RawHeap.loc_of_find ha
  exact RawHeap.find_other (b := {a with alive := false})
    (fun eq => ne (eq.symm.trans loc)) _

theorem prior (live : Live g i b) : Live h i b ∧ map.put l none i = map i := by
  have ne : i ≠ l := by
    rintro rfl
    have done := step.free
    unfold RawHeap.freeBlock at done
    split at done <;> try contradiction
    rename_i c hit
    split at done <;> try contradiction
    cases done
    have loc := RawHeap.loc_of_find hit
    have eq := RawHeap.find_replace hit {c with alive := false} loc
    cases Option.some.inj (live.1.symm.trans eq)
    exact Bool.false_ne_true live.2
  exact ⟨⟨(step.other ne).symm.trans live.1,live.2⟩,ite_eq_right ne⟩

theorem locals (old : Locals xs fr sp h ss) : Locals xs fr sp g ss := by
  refine ⟨old.unique,?_⟩
  intro k i cost mem
  obtain ⟨p,c,get,live,stack,rest⟩ := old.slot _ _ _ mem
  have ne : i ≠ l := by
    rintro rfl
    obtain ⟨z,other,notStack,_⟩ := step.dynamic
    cases Option.some.inj (live.1.symm.trans other.1)
    exact Bool.false_ne_true (notStack.symm.trans stack)
  exact ⟨p,c,get,⟨(step.other ne).trans live.1,live.2⟩,stack,rest⟩

theorem isolated (old : Isolated sp frameBytes h map ss) :
    Isolated sp frameBytes g (map.put l none) ss := by
  intro i b live
  obtain ⟨before,eq⟩ := step.prior live
  rw [eq]
  exact old _ _ before

theorem vacant (old : Vacant h map lo hi) : Vacant g (map.put l none) lo hi := by
  intro i b live
  obtain ⟨before,eq⟩ := step.prior live
  rw [eq]
  exact old _ _ before

theorem protectedRange (old : Protected h map lo hi) : Protected g (map.put l none) lo hi := by
  intro i b live writable
  obtain ⟨before,eq⟩ := step.prior live
  rw [eq]
  exact old _ _ before writable

theorem apart (old : Protected h map lo (lo+hi)) : RuntimeWP.Outside base len lo hi := by
  obtain ⟨c,live,_,writable⟩ := step.dynamic
  intro k lt mem
  have hit := old _ _ live writable (lo+k) (by rw [step.entry]; exact mem)
  omega

theorem part (old : Partition h map sp top v) (same : y.kernel.stack.low = v.kernel.stack.low) :
    Partition g (map.put l none) sp top y := by
  intro i b live
  obtain ⟨before,eq⟩ := step.prior live
  rw [eq,same]
  exact old _ _ before

theorem stack (old : Partition h map sp top v) (left : v.kernel.stack.low * pageBytes ≤ lo)
    (right : lo + hi ≤ top) : RuntimeWP.Outside base len lo hi := by
  obtain ⟨c,live,notStack,_⟩ := step.dynamic
  have bounds := old _ _ live
  rw [notStack,ite_eq_right (by decide : false ≠ true),step.entry] at bounds
  intro k lt mem
  have := bounds.2 (lo+k) mem
  omega

theorem bottom (old : Partition h map sp top v) (bound : v.kernel.stack.low * pageBytes < top) :
    (PageRange.of base len).contains v.kernel.stack.low = false := by
  rw [← Bool.not_eq_true]
  intro hit
  have mem : v.kernel.stack.low ∈ (PageRange.of base len).toList := by
    simpa [PageRange.contains,SoloMM.mem] using hit
  apply step.stack old (Nat.le_refl _) (hi := 1) bound 0 (by decide)
  rw [Nat.add_zero,Nat.mul_div_cancel _ (by decide : 0 < pageBytes)]
  exact mem

end BlockRelease
end LambekX86Proof.Flat.Stitch
