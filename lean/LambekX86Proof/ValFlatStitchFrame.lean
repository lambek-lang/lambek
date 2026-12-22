import LambekX86Proof.ValFlatStitchCuts

/-! Distinguish the address range reserved by SUB and AND from the pages
Linux has actually mapped. Only a memory access can extend the latter. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault

structure StackPages (fp : Footprint) (v : V) (first top : Nat) : Prop where
  low : top ≤ taskSize
  mapped : Scratch fp v (v.kernel.stack.low * pageBytes) top
  apart : v.kernel.space.Apart
  reserve : Reserve fp v first
  empty : v.kernel.pending = []

variable {view : ElfView} {base first top : Nat} {fp : Footprint} {v y : V} {launch : Launch}
  {sp value : U64} {b c : IntRegs}

theorem StackPages.loaded (u : Start.LoadedStack view base first fp v top launch) :
    StackPages fp v first top :=
  ⟨u.low,u.stack,u.apart,u.reserve,u.empty⟩

theorem StackPages.grow {page} (old : StackPages fp v first top)
    (growth : Growth fp v y first page) : StackPages fp y first top := by
  refine ⟨old.low,?_,growth.apart old.apart,growth.remaining,?_⟩
  · rw [growth.same.2.2.2]
    exact growth.scratch old.mapped
  · rw [growth.result]
    exact old.empty

theorem StackPages.store (old : StackPages fp v first top) (sp value : U64) :
    StackPages fp (storeAt v sp value) first top :=
  ⟨old.low,old.mapped.changeMem _,old.apart,old.reserve.store _ _,old.empty⟩

theorem StackPages.stored (old : StackPages fp v first top)
    (probe : Probe fp v first top sp)
    (written : Stored fp v first top sp value b c y) :
    StackPages fp y first top ∧ y.kernel.stack.low * pageBytes ≤ sp.toNat ∧ y.trace = v.trace := by
  obtain ⟨z,h,rfl,rfl,_,pt⟩ := written
  rcases h with rfl | grew
  · refine ⟨old.store ..,?_,rfl⟩
    obtain ⟨_,found,_⟩ := pt.head
    obtain ⟨m,hit,_⟩ := lookupPage (v := z) found
    change z.kernel.stack.low * pageBytes ≤ sp.toNat
    apply Nat.le_of_not_gt
    intro lt
    rw [(probe.unmapped lt).1.absent] at hit
    contradiction
  · refine ⟨(old.grow grew).store ..,?_,grew.same.2.1⟩
    change z.kernel.stack.low * pageBytes ≤ sp.toNat
    rw [grew.same.2.2.2]
    exact Nat.div_mul_le_self sp.toNat pageBytes

/-- Only need a gap at addresses below the current low water mark.
There is no bound here on the number of pages crossed. -/
theorem StackPages.probe (pages : StackPages fp v first top)
    (align : sp.toNat % 8 = 0) (fits : sp.toNat + 8 ≤ top)
    (gap : sp.toNat < v.kernel.stack.low * pageBytes → Gap v sp) :
    Probe fp v first top sp := by
  have bound := pages.low
  unfold taskSize pageBytes at bound
  exact ⟨by omega,align,fits,pages.mapped,pages.apart,fun h => ⟨gap h,pages.reserve,pages.empty⟩⟩

/-- The gap condition needed for a one-page displacement. -/
def GuardPage (v : V) : Prop :=
  ∀ p : U64, p.toNat < 2^47 → pageOf p + 1 = v.kernel.stack.low → Gap v p

theorem initialGuard {ω : Type} {h} {s : Closed interface State ω} {x : ProcessImage}
    (image : InitialImage view base h launch s x) : GuardPage s.machine.view := by
  intro p low adj
  apply Start.initialGap image low
  rw [image.machine] at adj
  exact adj

theorem GuardPage.probe (guarded : GuardPage v) (pages : StackPages fp v first top)
    (align : sp.toNat % 8 = 0) (fits : sp.toNat + 8 ≤ top)
    (within : v.kernel.stack.low * pageBytes ≤ sp.toNat + pageBytes) :
    Probe fp v first top sp := by
  refine pages.probe align fits fun lt => guarded _ ?_ ?_
  · have := pages.low
    unfold taskSize pageBytes at this
    omega
  · unfold pageOf
    unfold pageBytes at *
    omega

/-- At the lowest aligned main entry RBP can be saved on the mapped
page. Every nonempty downward reservation immediately reaches the guard
page, even when the frame is smaller than one page. -/
theorem noFrameYet (guarded : GuardPage v)
    (low : v.kernel.stack.low * pageBytes ≤ taskSize)
    {start bytes pad : Nat} (nonempty : 0 < bytes)
    (endAt : start + bytes + pad = v.kernel.stack.low * pageBytes)
    (small : bytes + pad ≤ pageBytes) :
    ¬ Scratch fp v start (start + bytes) := by
  intro mapped
  let p := Bits.ofNat 64 start
  have bound : start < 2^47 := by unfold taskSize pageBytes at *; omega
  have eq : p.toNat = start := Nat.mod_eq_of_lt (by omega)
  have gap := guarded p (by omega) (by unfold pageOf; rw [eq]; unfold pageBytes at *; omega)
  obtain ⟨_,read,_⟩ := mapped start (Nat.le_refl _) (by omega)
  obtain ⟨_,found,_⟩ := read.head
  obtain ⟨_,hit,_⟩ := lookupPage (v := v) found
  have miss := gap.absent
  unfold pageOf at miss
  rw [eq] at miss
  rw [miss] at hit
  contradiction

end LambekX86Proof.Flat.Stitch
