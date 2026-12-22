import LambekX86Proof.ValFlatStackFaultSignal
import LambekX86Proof.ValFlatStackFaultGrowth

/-! Eager Linux handling of a write to a free page below the stack. -/
namespace LambekX86Proof.Flat.StackFault
open X86 X86.User X86.User.Linux RuntimeWP

variable {ω : Type} {W : World interface ω} {f : Footprint} {goal : TraceSpec interface}
  {Q : UserRegs → V → Prop} {u : UserRegs} {v : V} {i first : Nat} {S : Scope} {sp : U64}

/-- Distinguish a free stack gap from an intervening live mapping. -/
structure Gap (v : V) (sp : U64) : Prop where
  below : pageOf sp < v.kernel.stack.low
  sure : v.kernel.surelyFree (pageOf sp)
  free : ∀ j, pageOf sp ≤ j → j < v.kernel.stack.low → v.kernel.pages.get j = none

theorem Gap.absent (gap : Gap v sp) : v.kernel.pages.get (pageOf sp) = none :=
  gap.free _ (Nat.le_refl _) gap.below

theorem Gap.lookup (gap : Gap v sp) : v.kernel.space.lookup .write sp.toNat = none := by
  unfold AddressSpace.lookup
  change Option.map _ (Option.filter _ (Option.map _ (v.kernel.pages.get (pageOf sp)))) = _
  rw [gap.absent]
  rfl

theorem Gap.guard (gap : Gap v sp) (no : v.kernel.triesToGrow (pageOf sp) = false) :
    v.kernel.mustFault .write sp = true := by
  have may : v.kernel.mayGrowTo (pageOf sp) = false := by
    simpa only [MmState.triesToGrow, gap.sure, Bool.and_true] using no
  have lookup : v.kernel.pages.space.lookup .write sp.toNat = none := gap.lookup
  simp [MmState.mustFault,lookup,gap.sure,may]

/-- UserAnswer.unpromised is impossible in either case. -/
theorem Gap.noMayReach (gap : Gap v sp) (a : PAddr) :
    ¬ S.linux.MayReach v.kernel .write sp a := by
  rintro ⟨_,bad⟩
  change unpromised .any v.kernel .write sp = .unspecified at bad
  cases grow : v.kernel.triesToGrow (pageOf sp)
  · simp [unpromised,grow,gap.guard grow] at bad
    split at bad <;> contradiction
  · simp [unpromised,grow] at bad

private theorem below_wp (plain : v.kernel.Plain i) (empty : v.kernel.pending = [])
    (gap : Gap v sp) (r : Reserve f v first) (grow : v.kernel.triesToGrow (pageOf sp))
    (dies : goal.post v.trace (.killed SIGSEGV))
    (again : ∀ y, Growth f v y first (pageOf sp) → Resumed Q u y) :
    KernelProgWp f S.linux W goal i Q (faultBelowStack .any i u sp .write v.kernel) [] v := by
  have may := (Bool.and_eq_true_iff.mp grow).1
  refine fun _ _ => ?_
  simp only [empty,List.any_nil,Bool.and_false,Bool.false_eq_true,ite_false]
  refine fun _ _ => ?_
  simp only [KernelProg.bind,show Allocator.any.demandPaged = false from rfl, Bool.false_eq_true,ite_false]
  split
  · exact signalPageFault_wp (mm := v.kernel.mm) plain empty (by simp [MmState.pastEof,gap.absent]) dies
  let y := {v with kernel.mm := extendStack (pageOf sp) v.kernel.mm}
  have grew : Growth f v y first (pageOf sp) := ⟨r,gap.below,gap.free,may,rfl⟩
  have idle : y.kernel.Plain i := by
    simp only [y,extendStack,may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact {plain with }
  refine change_wp (x := y.kernel) rfl ⟨rfl,switchTo_kept rfl rfl rfl⟩ ?_
  simp only [show (AccessKind.write == .execute) = false from rfl, Bool.false_eq_true, ite_false]
  split
  · have eq := grew.pages (pageOf sp)
    obtain ⟨_,mapped⟩ := r.gained (pageOf sp)
    rw [ite_eq_left ⟨Nat.le_refl _,gap.below⟩,mapped] at eq
    refine signalPageFault_wp (v := y) idle empty ?_ dies
    change y.kernel.pastEof .write (pageOf sp) = false
    rw [MmState.pastEof,eq]
    exact Bool.and_false _
  · exact resume_wp idle rfl (again y grew)

theorem pageFault_wp {cause : PageFaultCause} (plain : v.kernel.Plain i)
    (empty : v.kernel.pending = []) (gap : Gap v sp) (r : Reserve f v first)
    (dies : goal.post v.trace (.killed SIGSEGV))
    (again : ∀ y, Growth f v y first (pageOf sp) → Resumed Q u y) :
    KernelProgWp f S.linux W goal i Q
      (S.linux.enter i u (.fault (.pageFault sp ⟨.write,.user,.b64⟩ cause))) [] v := by
  refine paging_wp rfl (get_wp rfl ?_)
  simp only [gap.lookup]
  cases grow : v.kernel.triesToGrow (pageOf sp)
  · rw [gap.guard grow]
    exact signalPageFault_wp (mm := v.kernel.mm) plain empty (by simp [MmState.pastEof,gap.absent]) dies
  · exact below_wp plain empty gap r grow dies again

end LambekX86Proof.Flat.StackFault
