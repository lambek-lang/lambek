import LambekX86Proof.ValFlatAnchoredInitial
import LambekX86Proof.ValFlatAnchoredStep

/-! The last byte of the runtime BSS witnesses a mapped page below the
stack. A guard separates that page from every checked reservation. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl StackFault

structure ImageBelow (endBss : Nat) (v : V) : Prop where
  before : endBss ≤ v.kernel.stack.low * pageBytes
  mapped : (v.kernel.pages.get ((endBss-1)/pageBytes)).isSome

variable {view : ElfView} {base first top e : Nat} {fp : Footprint} {launch : Launch}
  {a b : IntRegs} {v y : V} {c : Alu.Context} {bp sp word : U64}

namespace ImageBelow

theorem loaded (u : Start.LoadedStack view base first fp v top launch) :
    ImageBelow (base+view.bssVaddr+32) v := by
  obtain ⟨_,rd,_⟩ := u.bss (base+view.bssVaddr+32-1) (by omega) (by omega)
  obtain ⟨_,found,_⟩ := rd.head
  obtain ⟨_,hit,_⟩ := lookupPage (v := v) found
  exact ⟨u.before,by rw [hit]; rfl⟩

theorem gap (old : ImageBelow e v) (guarded : StackGuard v) (pos : 0 < e) :
    e + pageBytes ≤ v.kernel.stack.low * pageBytes := by
  have bound := old.before
  have sep := guarded.gap _ (by unfold pageBytes at *; omega) old.mapped
  have := guarded.guardPos
  unfold pageBytes at *
  omega

theorem grow {page} (old : ImageBelow e v) (pos : 0 < e) (g : Growth fp v y first page) :
    ImageBelow e y := by
  have ne := Option.isSome_iff_ne_none.mp old.mapped
  refine ⟨?_,by rw [g.keepPage ne]; exact old.mapped⟩
  rw [g.same.2.2.2]
  have bound := old.before
  apply Nat.le_of_not_gt
  intro bad
  exact ne (g.free _ (by unfold pageBytes at *; omega) (by unfold pageBytes at *; omega))

theorem prologue (old : ImageBelow e v) (p : Prologue c a v bp b y) :
    ImageBelow e y := by
  rw [p.store]
  unfold pushed
  split
  · exact {old with }
  exact old

theorem call (old : ImageBelow e v) (pos : 0 < e) (done : CallResult c first top v sp word y) :
    ImageBelow e y := by
  obtain ⟨z,path,rfl⟩ := done.written
  rcases path with rfl | grew
  · exact {old with }
  exact {old.grow pos grew with }

end ImageBelow

theorem Prologue.low (p : Prologue c a v bp b y) :
    y.kernel.stack.low = v.kernel.stack.low := by
  rw [p.store]
  unfold pushed
  split <;> rfl

theorem Prologue.pages (p : Prologue c a v bp b y) (pages : StackPages c.fp v first top) :
    StackPages c.fp y first top := by
  rw [p.store]
  unfold pushed
  split
  · exact pages.store ..
  exact pages

theorem Prologue.preserve (p : Prologue c a v bp b y) (apart : v.kernel.space.Apart) :
    Below c.fp v y bp.toNat ∧ Above c.fp v y (bp.toNat+8) := by
  rw [p.store]
  unfold pushed
  split
  · exact ⟨fun lo h => h.store_outside apart (.inl lo),
      fun hi h => h.store_outside apart (.inr (by rw [toBytes8]; exact hi))⟩
  exact ⟨fun _ h => h,fun _ h => h⟩

end LambekX86Proof.Flat.Stitch
