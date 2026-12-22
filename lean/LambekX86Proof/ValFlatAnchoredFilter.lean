import LambekX86Proof.ValFlatAnchoredStores
import LambekX86Proof.ValFlatAnchoredEmit

/-! The filter for anonymous allocation is fixed at exec. -/
namespace LambekX86Proof.Flat.Stitch
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault

variable {fp : Footprint} {v y : V} {first top cursor lo hi page : Nat}
  {p word : U64}

theorem growthFilter (step : Growth fp v y first page) :
    (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp := by
  rw [step.result]; rfl

theorem StackWrite.filter (write : StackWrite fp v y first top cursor p word) :
    (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp := by
  obtain ⟨mid,path,rfl⟩ := write.path
  rcases path with rfl|step
  · rfl
  exact growthFilter (y := mid) step

theorem Stores.filter (seq : Stores fp first top cursor lo hi v y) :
    (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp := by
  induction seq with
  | refl => rfl
  | cons _ _ head _ ih => exact ih.trans head.filter

theorem WriteResult.filter {w x value t g map}
    (result : WriteResult fp v first top cursor g map w x value t t y) :
    (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp := by
  obtain ⟨u,path,rfl⟩ := result.2.2.2.2
  rcases path with rfl|step
  · rfl
  exact growthFilter (y := u) step

theorem Output.Writes.filter (seq : Output.Writes fp first p v y) :
    (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp := by
  induction seq with
  | refl => rfl
  | grow _ step ih => exact (growthFilter step).trans ih
  | put _ _ _ _ _ ih => exact ih

end LambekX86Proof.Flat.Stitch
