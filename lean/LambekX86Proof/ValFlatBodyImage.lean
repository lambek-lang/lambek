import LambekX86Proof.ValFlatBodyEntry

/-! Address facts common to both entry paths. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {fn : MSSAFunc} {v : V}

private theorem checkedEnd {fn off data ss}
    (checked : checkSites view l fn off data ss = true) : fn.stop ≤ off + data.length := by
  induction ss generalizing off data with
  | nil =>
    simp [checkSites] at checked
    rw [checked]; omega
  | cons site ss ih =>
    simp only [checkSites,Bool.and_eq_true,beq_iff_eq,List.length_take] at checked
    have := ih checked.2
    rw [List.length_drop] at this
    have := checked.1.1.2
    omega

theorem Run.textBounds (r : Run view l m) (id off : Nat)
    (hit : (id,off) ∈ textOffsets m l) : view.entryOff + off < view.textBytes.length := by
  obtain ⟨f,mem,eq⟩ := List.mem_map.mp hit
  have dst := List.mem_of_mem_take mem
  have ok := (checkFlatX86_checked r.valid r.layout).2.2 _ dst
  have bound := checkedEnd (Bool.and_eq_true_iff.mp ok).2
  rw [List.length_drop] at bound
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed r.layout
  have lt := (Ctrl.label_limits (placed.lookup dst).2).1
  rw [← (Prod.mk.inj eq).2]
  omega

theorem rawCode (ok : checkFlatX86 view m = true) (layout : flatLayout view m = some l) :
    l.heap.codeAddrs = (textOffsets m l).map fun (id,off) =>
      (id,0 + view.baseVaddr + (view.entryOff + off)) := by
  have h := initCode (checkFlatX86_data ok layout).1
  exact h.trans (by simp [textOffsets,origin,Function.comp_def,Nat.add_assoc])

private theorem blankHeap {image : Prog} {code start h}
    (noData : image.statics = [])
    (hit : RawHeap.initStaticHeap image code start = some h) :
    h.blocks = [] ∧ h.staticLocs = [] := by
  unfold RawHeap.initStaticHeap at hit
  rw [noData] at hit
  split at hit
  · contradiction
  rename_i g eq
  have empty : some ({codeAddrs := code} : RawHeap) = some g := eq
  cases empty
  split at hit <;> cases hit
  exact ⟨rfl,rfl⟩

theorem Run.Main.emptyData (main : r.Main fn t) (noData : m.statics = []) :
    AddressRel view 0 ⟨textOffsets m l,[]⟩ l.heap ∧
    AddressRel view r.base ⟨textOffsets m l,[]⟩ t.heap ∧
    (∀ i b, ¬ Live t.heap i b) ∧ HeapRel r.fp v t.heap (fun _ => none) := by
  have raw := (checkFlatX86_data r.valid r.layout).1
  have rawEmpty := (blankHeap noData raw).2
  obtain ⟨_,init⟩ := main.init
  have empty : t.heap.blocks = [] ∧ t.heap.staticLocs = [] := by
    simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
    obtain ⟨_,_,_,_,_,heap,_,_,rfl⟩ := init
    exact blankHeap noData heap
  have noneLive : ∀ i b, ¬ Live t.heap i b := by
    intro i b live
    have h := live.1
    rw [RawHeap.getBlock,empty.1,RawHeap.findBlock] at h
    contradiction
  refine ⟨⟨rawCode r.valid r.layout,r.textBounds,?_,?_⟩,
    ⟨initialCode main.init,r.textBounds,?_,?_⟩,noneLive,
    ⟨fun i b h => (noneLive i b h).elim,fun i b h => (noneLive i b h).elim,
      fun _ h => (h rfl).elim⟩⟩
  · intro _ _ hit; rw [rawEmpty] at hit; contradiction
  · intro _ _ hit; contradiction
  · intro _ _ hit; rw [empty.2] at hit; contradiction
  · intro _ _ hit; contradiction

end LambekX86Proof.Flat.Stitch
