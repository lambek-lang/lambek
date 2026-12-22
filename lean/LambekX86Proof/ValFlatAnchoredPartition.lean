import LambekX86Proof.ValFlatAnchoredStableHeap

/-! No mapped block below the stack can be crossed by stack growth.
Use the same separation for the runtime buffer and for child frames. -/
namespace LambekX86Proof.Flat.Stitch
open LambekSpec LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault

variable {fp : Footprint} {v y z : V} {first top cursor i page sp lo hi : Nat}
  {map : HeapMap} {h g : RawHeap} {b : AllocBlock}

def Sweep (v y : V) :=
  ∀ j, j < v.kernel.stack.low → v.kernel.pages.get j ≠ none →
    j < y.kernel.stack.low ∧ y.kernel.pages.get j ≠ none

theorem Sweep.refl (v : V) : Sweep v v := fun _ lt mapped => ⟨lt,mapped⟩

theorem Sweep.trans (a : Sweep v y) (b : Sweep y z) : Sweep v z :=
  fun j lt mapped => let old := a j lt mapped; b _ old.1 old.2

theorem Sweep.grow (step : Growth fp v y first page) : Sweep v y := by
  intro j lt mapped
  rw [step.same.2.2.2,step.keepPage mapped]
  exact ⟨Nat.lt_of_not_ge (fun ge => mapped (step.free _ ge lt)),mapped⟩

theorem StackWrite.sweep {p word} (write : StackWrite fp v y first top cursor p word) :
    Sweep v y := by
  obtain ⟨u,path,rfl⟩ := write.path
  rcases path with rfl|step
  · exact .refl _
  exact Sweep.grow (y := u) step

theorem Stores.sweep (stores : Stores fp first top cursor lo hi v y) : Sweep v y := by
  induction stores with
  | refl => exact .refl _
  | cons _ _ head _ ih => exact head.sweep.trans ih

theorem WriteResult.sweep {w x value t}
    (result : WriteResult fp v first top cursor g map w x value t t y) : Sweep v y := by
  obtain ⟨u,path,rfl⟩ := result.2.2.2.2
  rcases path with rfl|step
  · exact .refl _
  exact Sweep.grow (y := u) step

def Partition (h : RawHeap) (map : HeapMap) (sp top : Nat) (v : V) : Prop :=
  ∀ i b, Live h i b →
    if b.isStack then
      map i = none ∧ sp ≤ b.baseAddr ∧ b.baseAddr + max 1 b.size ≤ top
    else
      0 < b.size ∧ ∀ j, HeapMap.holds b (map i) j →
        j < v.kernel.stack.low * pageBytes ∨ top ≤ j

namespace Partition
variable (part : Partition h map sp top v)
include part

theorem sweep (heap : PendingHeapRel fp v cursor top h map) (step : Sweep v y) :
    Partition h map sp top y := by
  intro i b live
  have old := part i b live
  split
  · rename_i stack
    exact (ite_eq_left stack).mp old
  rename_i normal
  rw [ite_eq_right normal] at old
  refine ⟨old.1,fun j held => (old.2 j held).imp_left fun lt => ?_⟩
  rcases heap.cell i b live with cell|pending
  · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < pageBytes)).mp
      (step (j/pageBytes) ((Nat.div_lt_iff_lt_mul (by decide : 0 < pageBytes)).mpr lt)
        (cell.mapped _ held)).1
  exact (normal pending.2.stack).elim

theorem vacant (heap : PendingHeapRel fp v cursor top h map) (guarded : StackGuard v)
    (near : v.kernel.stack.low * pageBytes ≤ lo + pageBytes) (bound : sp ≤ top) :
    Vacant h map lo sp := by
  intro i b live j held
  have old := part i b live
  split at old
  · rw [old.1] at held
    exact .inr (Nat.le_trans old.2.1 held.1)
  rename_i normal
  rcases old.2 _ held with lt|high
  · rcases heap.cell i b live with cell|pending
    · have := guarded.gap (j/pageBytes) (by unfold pageBytes at *; omega)
        (Option.isSome_iff_ne_none.mpr (cell.mapped j held))
      have := guarded.guardPos
      unfold pageBytes at *
      omega
    exact (normal pending.2.stack).elim
  exact .inr (Nat.le_trans bound high)

theorem change (edit : Replacement h g) : Partition g map sp top v := by
  intro i b live
  obtain ⟨c,prior,base,size,stack,_⟩ := edit.old i b live
  have old := part i c prior
  rw [stack,base,size] at old
  split at old <;> rename_i eq
  · rwa [ite_eq_left eq]
  rw [ite_eq_right eq]
  refine ⟨old.1,fun j held => old.2 j ?_⟩
  cases e : map i <;> simpa only [e,HeapMap.holds,base,size] using held

theorem down (bound : lo ≤ sp) : Partition h map lo top v := by
  intro i b live
  have old := part i b live
  split at old <;> rename_i eq
  · rw [ite_eq_left eq]
    exact ⟨old.1,Nat.le_trans bound old.2.1,old.2.2⟩
  rw [ite_eq_right eq]
  exact old

theorem push {addr n al l}
    (step : h.allocBlock .w64 addr n al true = some (l,g)) (fresh : map l = none)
    (left : sp ≤ addr) (right : addr + max 1 n ≤ top) :
    Partition g map sp top v := by
  intro i c live
  obtain ⟨_,rfl,_,get⟩ := RawHeap.alloc_fresh step
  by_cases atLoc : i = h.nextLoc
  · subst i
    cases Option.some.inj (live.1.symm.trans get)
    exact ⟨fresh,left,right⟩
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  have found := live.1
  unfold RawHeap.getBlock at found
  rw [RawHeap.findBlock,ite_eq_right (Ne.symm atLoc)] at found
  exact part _ _ ⟨found,live.2⟩

end Partition
end LambekX86Proof.Flat.Stitch
