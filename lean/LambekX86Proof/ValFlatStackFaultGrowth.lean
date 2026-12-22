import LambekX86Proof.FlatStackRelHeap
import LambekX86Proof.RuntimeImage
import X86User.Proofs.Reach

/-! The stack gets its frames from the range set aside at exec, below
nextFrame. Spare for future mmap allocations alone does not cover them. -/
namespace LambekX86Proof.Flat.StackFault
open X86 X86.User X86.User.Linux RuntimeWP

variable {v y : V} {f : Footprint} {first page : Nat}

/-- Each page below low has a dedicated unused frame. -/
structure Reserve (f : Footprint) (v : V) (first : Nat) : Prop where
  bound : first + v.kernel.stack.low ≤ v.kernel.nextFrame
  unused : ∀ j m, v.kernel.pages.get j = some m →
    m.frame < first ∨ first + v.kernel.stack.low ≤ m.frame
  zeros : ∀ a, first ≤ a / pageBytes → a / pageBytes < first + v.kernel.stack.low →
    v.mem.get a = 0#8 ∧ f.allows .write a
  frames : ∃ n, v.kernel.stack.frames = [⟨first,n⟩] ∧ v.kernel.stack.low ≤ n
  gained : ∀ j, ∃ exec, v.kernel.gainedPage j = some ⟨first+j,true,true,exec,.normal⟩

theorem Reserve.initial {ω : Type} {s : Closed interface State ω} {x : ProcessImage}
    {view base h launch} (i : InitialImage view base h launch s x) :
    Reserve s.machine.view.kernel.space.footprint s.machine.view x.frames := by
  rw [i.machine]
  have positive : 0 < launch.mappedPages := by
    have loads := i.valid.loads
    simp only [loadable, Launch.valid, Bool.and_eq_true, ltb_iff] at loads
    simp only [Launch.mappedPages, stackExpand, pageBytes] at loads ⊢
    omega
  have above := i.valid.stackSize.2.2.1
  have lt : x.stackLow * pageBytes < x.stackTop := by unfold pageBytes at *; omega
  obtain ⟨a,m⟩ := i.valid.stack _ (Nat.le_refl _) lt
  rw [Nat.mul_div_cancel _ (by decide : 0 < pageBytes)] at m
  have small := i.valid.unused.1 _ _ m
  change a < x.frames at small
  refine ⟨Nat.le_refl _,fun j p eq => .inl (i.valid.unused.1 j p eq),?_,⟨_,rfl,Nat.le_refl _⟩,?_⟩
  · intro p hi _
    refine ⟨i.valid.unused.2 p (by unfold pageBytes at *; omega),trivial,?_⟩
    rintro ⟨⟨la,found⟩,_⟩
    obtain ⟨_,eq,rfl⟩ := lookupPage (v := (x.machine h.boot launch).view) found
    have := i.valid.unused.1 _ _ eq
    unfold pageBytes at *
    omega
  · intro j
    let z := x.state h.boot launch
    have stack : z.isStack z.stack.low = true := by
      simp [z, ProcessImage.state, MmState.isStack, PageRange.contains,
        MmState.loadedOrGained, m, pagesFor, pageBytes,PageRange.stop]
      unfold pageBytes at lt
      omega
    change ∃ exec, z.gainedPage j = _
    rw [MmState.gainedPage, ite_eq_left stack, MmState.rightsAt]
    change ∃ exec, Option.map _ (some (⟨x.frames,x.stackLow⟩ : FrameRange)) = _
    have mapped : z.pages.get z.stack.low = _ := m
    rw [mapped]
    refine ⟨x.program.elf.executableStack,?_⟩
    cases x.program.elf.executableStack <;>
      simp [UserPage.rights, mappingOf, flagIf, has, PROT_READ, PROT_WRITE, PROT_EXEC, PROT_NONE]

theorem Reserve.store (r : Reserve f v first) (la : Nat) (bs : List Byte) :
    Reserve f {v with mem := v.kernel.space.store v.mem la bs} first := by
  refine {r with zeros := ?_}
  intro p lo hi
  obtain ⟨zero,w⟩ := r.zeros p lo hi
  refine ⟨?_,w⟩
  change (v.kernel.space.store v.mem la bs).get p = _
  rw [AddressSpace.store, Contents.get_write, written_outside, zero]
  intro inside
  obtain ⟨_,_,found⟩ := AddressSpace.mem_loc (mem_of_zip inside)
  obtain ⟨_,eq,rfl⟩ := lookupPage (v := v) found
  have := r.unused _ _ eq
  change _ < first + v.kernel.stack.low at hi
  unfold pageBytes at *
  omega

/-- No mapping between the faulting page and the old stack is replaced. -/
structure Growth (f : Footprint) (v y : V) (first page : Nat) : Prop where
  reserve : Reserve f v first
  below : page < v.kernel.stack.low
  free : ∀ j, page ≤ j → j < v.kernel.stack.low → v.kernel.pages.get j = none
  may : v.kernel.mayGrowTo page
  result : y = {v with kernel.mm := extendStack page v.kernel.mm}

namespace Growth
variable (r : Growth f v y first page)
include r

theorem pages (j : Nat) : y.kernel.pages.get j =
    if page ≤ j ∧ j < v.kernel.stack.low then v.kernel.gainedPage j else v.kernel.pages.get j :=
  r.result.symm ▸ extendStack_pages r.may j

theorem same : y.mem = v.mem ∧ y.trace = v.trace ∧ y.kernel.nextFrame = v.kernel.nextFrame ∧
    y.kernel.stack.low = page := by
  rw [r.result]
  simp only [extendStack, r.may, Bool.not_true, Bool.false_eq_true, ite_false]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem keepPage {j} (mapped : v.kernel.pages.get j ≠ none) :
    y.kernel.pages.get j = v.kernel.pages.get j := by
  rw [r.pages, ite_eq_right (fun h => mapped (r.free _ h.1 h.2))]

theorem keep {kind la bs} (held : PointsTo v.kernel.space f v.mem kind la bs) :
    PointsTo y.kernel.space f y.mem kind la bs := by
  refine ⟨fun k b atK => ?_⟩
  obtain ⟨a,found,value,allow⟩ := held.byte k b atK
  obtain ⟨m,eq,_⟩ := lookupPage (v := v) found
  have samePage := r.keepPage (Option.ne_none_iff_exists'.mpr ⟨m,eq⟩)
  refine ⟨a,?_,r.same.1.symm ▸ value,allow⟩
  unfold AddressSpace.lookup
  rw [show y.kernel.space.get ((la+k)/pageBytes) = v.kernel.space.get ((la+k)/pageBytes)
    from congrArg (Option.map UserPage.promised) samePage]
  exact found

theorem code {view base} (old : Code view base f v) : Code view base f y :=
  ⟨r.keep old.text,old.low⟩

theorem spare (old : Spare f v) : Spare f y := by
  unfold Spare
  rw [r.same.2.2.1]
  exact old

theorem heapRel {h m} (old : HeapRel f v h m) : HeapRel f y h m := by
  apply old.move
  intro l b live
  refine ⟨?_,?_,fun j hj => r.keepPage ((old.cell l b live).mapped j hj),fun _ => r.keep⟩
  · rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false]
    rfl
  · rw [r.result]

theorem heap (old : HeapReady v) : HeapReady y := by
  refine ⟨?_,fun j hj => ?_,?_,?_⟩
  · rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact {old.toQuiet with }
  · have eq : y.kernel.vdso = v.kernel.vdso := by rw [r.result]
    rw [eq] at hj
    have mapped := old.vdso j hj
    rw [r.keepPage (Option.isSome_iff_ne_none.mp mapped)]
    exact mapped
  · intro j m h
    rw [r.same.2.2.1]
    rw [r.pages] at h
    split at h
    · rename_i within
      obtain ⟨_,eq⟩ := r.reserve.gained j
      rw [eq] at h
      cases h
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left within.2 _) r.reserve.bound
    · exact old.bounded _ _ h
  · rw [r.same.1,r.same.2.2.1]
    exact old.zeros

private theorem lookup {kind la p} (found : y.kernel.space.lookup kind la = some p) :
    (p = first * pageBytes + la ∧ first ≤ p/pageBytes ∧
      p/pageBytes < first + v.kernel.stack.low) ∨
    ((p/pageBytes < first ∨ first + v.kernel.stack.low ≤ p/pageBytes) ∧
      v.kernel.space.lookup kind la = some p) := by
  obtain ⟨m,hm,eq⟩ := lookupPage (v := y) found
  rw [r.pages] at hm
  split at hm
  · rename_i h
    obtain ⟨_,gained⟩ := r.reserve.gained (la / pageBytes)
    rw [gained] at hm
    cases hm
    change p = (first + la/pageBytes)*pageBytes + la%pageBytes at eq
    left
    subst p
    simp only [PAddr, pageBytes] at *
    omega
  · rename_i h
    have := r.reserve.unused _ _ hm
    subst p
    refine .inr ⟨by simp only [PAddr, pageBytes] at *; omega,?_⟩
    have samePage : y.kernel.space.get (la/pageBytes) = v.kernel.space.get (la/pageBytes) :=
      congrArg (Option.map UserPage.promised) ((r.pages _).trans (ite_eq_right h))
    unfold AddressSpace.lookup at found
    rw [samePage] at found
    exact found

theorem apart (old : v.kernel.space.Apart) : y.kernel.space.Apart := by
  intro k k' a b p left right
  rcases r.lookup left with ⟨eq,lo,hi⟩ | ⟨out,found⟩ <;>
    rcases r.lookup right with ⟨eq',lo',hi'⟩ | ⟨out',found'⟩
  · exact Nat.add_left_cancel (eq.symm.trans eq')
  · exact (out'.elim (Nat.not_lt.mpr lo) (Nat.not_le.mpr hi)).elim
  · exact (out.elim (Nat.not_lt.mpr lo') (Nat.not_le.mpr hi')).elim
  · exact old _ _ _ _ _ found found'

theorem zero {j : Nat} (lo : page*pageBytes ≤ j) (hi : j < v.kernel.stack.low*pageBytes) :
    PointsTo y.kernel.space f y.mem .read j [0#8] ∧
    PointsTo y.kernel.space f y.mem .write j [0#8] := by
  let p := (first + j/pageBytes)*pageBytes + j%pageBytes
  obtain ⟨exec,eq⟩ := r.reserve.gained (j/pageBytes)
  have span : page ≤ j/pageBytes ∧ j/pageBytes < v.kernel.stack.low := by
    unfold pageBytes at *
    omega
  have mapped := ((r.pages _).trans (ite_eq_left span)).trans eq
  have read : y.kernel.space.lookup .read j = some p := by
    unfold AddressSpace.lookup
    change Option.map _ (Option.filter _ (Option.map _ (y.kernel.pages.get (j/pageBytes)))) = _
    rw [mapped]
    rfl
  have write : y.kernel.space.lookup .write j = some p := by
    unfold AddressSpace.lookup
    change Option.map _ (Option.filter _ (Option.map _ (y.kernel.pages.get (j/pageBytes)))) = _
    rw [mapped]
    rfl
  obtain ⟨value,writable⟩ := r.reserve.zeros p (by unfold p pageBytes at *; omega)
    (by unfold p pageBytes at *; omega)
  rw [r.same.1]
  exact ⟨.cons read value writable.1 .nil, .cons write value writable .nil⟩

theorem scratch {top : Nat} (old : Scratch f v (v.kernel.stack.low*pageBytes) top) :
    Scratch f y (page*pageBytes) top := by
  intro j lo hi
  by_cases lt : j < v.kernel.stack.low*pageBytes
  · exact ⟨_, r.zero lo lt⟩
  obtain ⟨b,rd,wr⟩ := old j (Nat.le_of_not_gt lt) hi
  exact ⟨b,r.keep rd,r.keep wr⟩

/-- Re-establish the reserve for the next probe, including after a
multi-page extension. -/
theorem remaining : Reserve f y first := by
  obtain ⟨n,frames,le⟩ := r.reserve.frames
  have below := r.below
  have top : v.kernel.stack.low < v.kernel.stack.top := by
    have := r.may
    simp only [MmState.mayGrowTo,Bool.and_eq_true,ltb_iff] at this
    exact this.1.1.1.2
  have newLow := r.same.2.2.2
  have unchanged : y.kernel.stack.frames = v.kernel.stack.frames ∧
      y.kernel.stack.top = v.kernel.stack.top := by
    rw [r.result]
    simp only [extendStack,r.may,Bool.not_true,Bool.false_eq_true,ite_false]
    exact ⟨trivial,trivial⟩
  have kept := unchanged.1.trans frames
  refine ⟨?_,?_,?_,⟨n,kept,by omega⟩,?_⟩
  · rw [newLow,r.same.2.2.1]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt below) _) r.reserve.bound
  · intro j m h
    rw [r.pages] at h
    split at h
    · rename_i span
      obtain ⟨_,eq⟩ := r.reserve.gained j
      rw [eq] at h
      cases h
      rw [newLow]
      exact .inr (Nat.add_le_add_left span.1 _)
    · have := r.reserve.unused j m h
      omega
  · intro a lo hi
    rw [r.same.1]
    exact r.reserve.zeros a lo (by omega)
  · intro j
    obtain ⟨ex,eq⟩ := r.reserve.gained page
    have mapped := ((r.pages page).trans (ite_eq_left ⟨Nat.le_refl _,below⟩)).trans eq
    have stack : y.kernel.isStack y.kernel.stack.low = true := by
      simp [MmState.isStack,MmState.loadedOrGained,PageRange.contains,PageRange.stop,
        newLow,kept,unchanged.2,mapped]
      omega
    rw [MmState.gainedPage,ite_eq_left stack,MmState.rightsAt,newLow,mapped,kept]
    refine ⟨ex,?_⟩
    cases ex <;>
      simp [UserPage.rights,mappingOf,flagIf,has,PROT_READ,PROT_WRITE,PROT_EXEC,PROT_NONE]

end Growth
end LambekX86Proof.Flat.StackFault
