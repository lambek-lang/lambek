import LambekX86Proof.AluWP
import X86Demo.ProofInfra.Proofs.Trace

/-! Facts about the memory manager between opening and closing a Solo remapping. -/
namespace LambekX86Proof.SoloMM
open X86 X86.User X86.User.Linux

theorem mem {p : PageRange} {q : Nat} :
    q ∈ p.toList ↔ p.first ≤ q ∧ q < p.stop := by
  rw [PageRange.toList,List.mem_range']
  unfold PageRange.stop
  constructor
  · rintro ⟨k,lt,rfl⟩
    omega
  · intro h
    exact ⟨q - p.first,by omega,by omega⟩

theorem getSet {α : Type} (p : PageRange) (f : Nat → α) (t : Table Nat α) (q : Nat) :
    (p.set f t).get q = if q ∈ p.toList then f q else t.get q := by
  unfold PageRange.set
  generalize p.toList = l
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,ih,Table.get_set']
    by_cases h : q = j <;> simp [h]

/-- A page table alone need not determine the range passed to unmap.
Keep the actual edit, including its endpoint update. -/
structure Facts (x y : MmState) : Prop where
  boot : y.boot = x.boot
  maybeMapped : y.maybeMapped = x.maybeMapped
  remapping : y.remapping = x.remapping
  initialFrames : y.initialFrames = x.initialFrames
  stackTop : y.stack.top = x.stack.top
  rights : ∀ q, y.pages.get q = x.pages.get q → y.rightsExact.get q = x.rightsExact.get q
  advice : ∀ q, x.forkAdvice.get q = ⟨false,false⟩ → y.forkAdvice.get q = ⟨false,false⟩
  stable : (y.pages.get x.stack.low).isSome →
    y.stack.low = x.stack.low ∧ y.stack.frames = x.stack.frames
  same : y.pages = x.pages → y.runEnds = x.runEnds
  removed : (∀ q, x.pages.get q = none → y.pages.get q = none) →
    (y.pages = x.pages ∧ y.runEnds = x.runEnds) ∨ ∃ p, y.pages = (unmap p x).pages ∧ y.runEnds = (unmap p x).runEnds

theorem unchanged {x y : MmState} (boot : y.boot = x.boot)
    (maybe : y.maybeMapped = x.maybeMapped) (remap : y.remapping = x.remapping)
    (init : y.initialFrames = x.initialFrames) (top : y.stack.top = x.stack.top)
    (rights : y.rightsExact = x.rightsExact) (fork : y.forkAdvice = x.forkAdvice)
    (low : y.stack.low = x.stack.low) (frames : y.stack.frames = x.stack.frames)
    (ends : y.runEnds = x.runEnds) (pages : y.pages = x.pages) : Facts x y :=
  ⟨boot,maybe,remap,init,top,fun _ _ => by rw [rights],fun _ h => by rw [fork]; exact h,
    fun _ => ⟨low,frames⟩,fun _ => ends,fun _ => .inl ⟨pages,ends⟩⟩

private theorem filterFalse (l : List Nat) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all

theorem fresh {x y : MmState} {p : PageRange}
    (boot : y.boot = x.boot) (maybe : y.maybeMapped = x.maybeMapped)
    (remap : y.remapping = x.remapping) (init : y.initialFrames = x.initialFrames)
    (top : y.stack.top = x.stack.top)
    (rights : y.rightsExact = p.set (fun _ => true) x.rightsExact)
    (fork : y.forkAdvice = p.set (fun _ => ⟨false,false⟩) x.forkAdvice)
    (low : y.stack.low = x.stack.low) (frames : y.stack.frames = x.stack.frames)
    (ends : y.runEnds = (mapFresh p 3#64 x).runEnds)
    (free : ∀ j ∈ p.toList, x.pages.get j = none)
    (mapped : ∀ j ∈ p.toList, (y.pages.get j).isSome)
    (outside : ∀ j, j ∉ p.toList → y.pages.get j = x.pages.get j) : Facts x y := by
  have empty (no : ∀ j, x.pages.get j = none → y.pages.get j = none) :
      y.runEnds = x.runEnds := by
    have nil : p.toList = [] := List.eq_nil_iff_forall_not_mem.mpr fun j h =>
      (Option.isSome_iff_ne_none.mp (mapped j h)) (no j (free j h))
    rw [ends]
    simp only [mapFresh,setForkAdvice,setRightsExact,PageRange.set,updatePages,
      updateTotals,nil,List.foldl_nil,runEndsAfter,MmState.endsRun,bne_self_eq_false,
      filterFalse]
  refine ⟨boot,maybe,remap,init,top,?_,?_,fun _ => ⟨low,frames⟩,
    fun eq => empty (by rw [eq]; exact fun _ => id),fun h => .inl ⟨Table.ext _ _ fun j => outside j (fun hj =>
      Option.isSome_iff_ne_none.mp (mapped j hj) (h j (free j hj))),empty h⟩⟩
  · intro q eq
    rw [rights,getSet,ite_eq_right]
    intro h
    exact Option.isSome_iff_ne_none.mp (mapped q h) (eq.trans (free q h))
  · intro q h
    rw [fork,getSet,h,ite_self]

theorem unmapFacts (x : MmState) (p : PageRange) :
    Facts x (liftStack p.contains (unmap p x)) := by
  have same (eq : (unmap p x).pages = x.pages) : (unmap p x).runEnds = x.runEnds := by
    change runEndsAfter p x {x with pages := (unmap p x).pages} = _
    simp [runEndsAfter,MmState.endsRun,eq,filterFalse]
  have no (removed : p.contains x.stack.low = true) :
      (unmap p x).pages.get x.stack.low = none := by
    change (p.set (fun _ => none) x.pages).get _ = _
    rw [getSet,ite_eq_left]
    simpa [mem,PageRange.contains] using removed
  simp only [liftStack]
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ => id,fun _ => ⟨rfl,rfl⟩,
      same,fun _ => .inr ⟨p,rfl,rfl⟩⟩
  rename_i h
  have hit : p.contains x.stack.low = true := by
    simp at h
    exact h.1
  split <;> refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ => id,fun mapped => ?_,
    same,fun _ => .inr ⟨p,rfl,rfl⟩⟩ <;>
    exact False.elim (Option.isSome_iff_ne_none.mp mapped (no hit))

end LambekX86Proof.SoloMM
