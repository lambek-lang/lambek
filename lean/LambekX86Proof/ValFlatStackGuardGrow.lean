import LambekX86Proof.ValFlatStackGuard

/-! A mapped floor has rights even if the image includes unreadable vVAR pages. -/
namespace LambekX86Proof.Flat.Stitch.StackGuard
open X86 X86.User X86.User.Linux RuntimeWP StackFault

variable {v y : V} {fp : Footprint} {first page : Nat}

/-- If there is a mapping below the stack, its highest page is readable.
The successor of a vVAR page is still in the mapped vDSO range. -/
theorem growBound (g : StackGuard v) (heap : HeapReady v)
    (may : v.kernel.mayGrowTo page) {q : Nat} (lt : q < v.kernel.stack.low)
    (hit : (v.kernel.pages.get q).isSome) : q + v.kernel.boot.guard < page := by
  have below := g.belowFloor lt hit
  rcases floorCases v with zero | ⟨r,eq,low,mapped⟩
  · omega
  have next : r+1 < v.kernel.stack.low := by
    have := g.gap _ low mapped
    have := g.guardPos
    omega
  obtain ⟨m,found⟩ := Option.isSome_iff_exists.mp mapped
  obtain ⟨read,rights⟩ := g.readable _ _ found low
  have ok := read.resolve_right fun mem => by
    have impossible := g.belowFloor next (heap.vdso _ mem)
    omega
  have guarded : (v.kernel.pages.get (v.kernel.stackFloor-1)).any (fun b =>
      b.readable && (v.kernel.rightsExact.get (v.kernel.stackFloor-1) ||
        v.kernel.initialFrames.contains b.frame)) = true := by
    rw [eq,Nat.add_sub_cancel,found]
    exact Bool.and_eq_true_iff.mpr ⟨ok,Bool.or_eq_true_iff.mpr rights⟩
  have bound := (Bool.and_eq_true_iff.mp may).2
  simp only [guarded,g.clear,Bool.and_self,ite_true,leb_iff] at bound
  omega

private theorem cover {α : Type} (p : PageRange) (f : Nat → α) (t : Table Nat α) (q : Nat) :
    (p.cover f t).get q = if p.first ≤ q ∧ q < p.stop then f q else t.get q := by
  change (if p.first ≤ᵇ q && q <ᵇ p.stop then f q else t.get q) = _
  simp

theorem grow (g : StackGuard v) (heap : HeapReady v) (r : Growth fp v y first page) :
    StackGuard y := by
  have low := r.same.2.2.2
  have below := r.below
  have before (j : Nat) (lt : j < page) : y.kernel.pages.get j = v.kernel.pages.get j :=
    (r.pages j).trans (ite_eq_right (fun h => Nat.not_le.mpr lt h.1))
  have fork : ∀ j, y.kernel.forkAdvice.get j = ⟨false,false⟩ := by
    intro j
    rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false,cover,
      g.noForkAdvice,ite_self]
  have boot : y.kernel.boot = v.kernel.boot := by
    rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false]
  refine ⟨by rw [boot]; exact g.guardPos,?_,?_,fork,ofReserve r.remaining,?_,?_,?_⟩
  · rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact g.noMaybe
  · rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false,g.noRemap,List.map_nil]
  · intro j lt last
    obtain ⟨absent,hit⟩ := (ends fork j).mp last
    have next : j+1 < page := by
      have mapped := stackMapped (ofReserve r.remaining)
      obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp mapped
      have ne : j+1 ≠ y.kernel.stack.low := fun h => by rw [h,eq] at absent; contradiction
      omega
    rw [before _ next] at absent
    rw [before _ (by omega)] at hit
    rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact g.complete j (by omega) ((ends g.noForkAdvice j).mpr ⟨absent,hit⟩)
  · intro j m found lt
    have small : j < page := by omega
    rw [before j small] at found
    have old := g.readable j m found (by omega)
    rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false,cover,
      PageRange.span,Nat.not_le.mpr small,false_and]
    exact old
  · intro j lt hit
    rw [before j (by omega)] at hit
    rw [low,boot]
    exact g.growBound heap r.may (by omega) hit

end LambekX86Proof.Flat.Stitch.StackGuard
