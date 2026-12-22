import LambekX86Proof.ValFlatAnchoredLayout

/-! Live stack blocks use distinct colours of this activation. Their
actual lengths may be smaller than the shared frame reservations. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower LambekSpec
open _root_.X86

def offsetOf (fr : Frame) (k : Nat) := (fr.stack.lookup k).getD 0

structure Locals (xs : Colours) (fr : Frame) (sp : Nat) (h : RawHeap) (ss : MSSASlots) : Prop where
  unique : (ss.map Prod.fst).Nodup
  slot : ∀ k l cost, (k,l,cost) ∈ ss → ∃ off b,
    fr.stack.lookup k = some off ∧ Live h l b ∧ b.isStack = true ∧
    b.baseAddr = sp+off ∧ cost = rawPaddedStackBytes b.size b.align ∧
    Covers xs k b.size b.align ∧ Verify.pow2 b.align = true

namespace Locals
variable {xs : Colours} {fr : Frame} {sp : Nat} {h g : RawHeap} {ss : MSSASlots}
  {k l n a off cost : Nat}

theorem nil : Locals xs fr sp h [] :=
  ⟨List.nodup_nil,fun _ _ _ mem => nomatch mem⟩

theorem push (old : Locals xs fr sp h ss) (get : fr.stack.lookup k = some off)
    (cover : Covers xs k n a) (pow : Verify.pow2 a = true) (unused : ss.lookup k = none)
    (step : h.allocBlock .w64 (sp+off) n a true = some (l,g)) :
    Locals xs fr sp g ((k,l,rawPaddedStackBytes n a)::ss) := by
  constructor
  · refine List.nodup_cons.mpr ⟨?_,old.unique⟩
    intro hit
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp hit
    exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp unused x mem)) eq.symm
  intro i j c hit
  rcases List.mem_cons.mp hit with now|later
  · cases now
    exact ⟨_,_,get,⟨(RawHeap.alloc_fresh step).2.2.2,rfl⟩,rfl,rfl,rfl,cover,pow⟩
  obtain ⟨p,b,find,live,rest⟩ := old.slot i j c later
  exact ⟨p,b,find,⟨RawHeap.alloc_preserves step live.1,live.2⟩,rest⟩

theorem apart (old : Locals xs fr sp h ss) (sep : LocalLayout.Separate xs fr.stack)
    (get : fr.stack.lookup k = some off) (cover : Covers xs k n a) (unused : ss.lookup k = none)
    {j sz} (hit : (j,l,sz) ∈ ss) {b} (live : Live h l b) :
    sp + off + max 1 n ≤ b.baseAddr ∨ b.baseAddr + max 1 b.size ≤ sp + off := by
  obtain ⟨p,c,find,prev,_,eq,_,oldCover,_⟩ := old.slot _ _ _ hit
  cases Option.some.inj (prev.1.symm.trans live.1)
  have ne : k ≠ j := bne_iff_ne.mp (List.lookup_eq_none_iff.mp unused _ hit)
  have := sep.slots cover oldCover ne get find
  rw [eq]
  rw [Nat.add_assoc,Nat.add_assoc sp p]
  exact this.imp (Nat.add_le_add_left · sp) (Nat.add_le_add_left · sp)

theorem pop (old : Locals xs fr sp h ((k,l,cost)::ss))
    (sep : LocalLayout.Separate xs fr.stack)
    (keep : ∀ j b, Live h j b → j ≠ l → Live g j b) :
    Locals xs fr sp g ss := by
  obtain ⟨miss,nd⟩ := List.nodup_cons.mp old.unique
  obtain ⟨off,b,get,live,_,addr,_,cover,_⟩ := old.slot k l cost (.head _)
  refine ⟨nd,?_⟩
  intro j u c hit
  obtain ⟨p,z,find,prev,st,eq,sz,other,pow⟩ := old.slot j u c (.tail _ hit)
  refine ⟨p,z,find,keep _ _ prev ?_,st,eq,sz,other,pow⟩
  rintro rfl
  cases Option.some.inj (prev.1.symm.trans live.1)
  have ne : k ≠ j := fun e => miss (List.mem_map.mpr ⟨_,hit,e.symm⟩)
  have := sep.slots cover other ne get find
  have same : sp + off = sp + p := addr.symm.trans eq
  omega

theorem bounds (old : Locals xs fr sp h ss)
    (layout : LocalLayout.Room xs 0 fr.spec.bytes fr.spec.align fr.stack)
    (sep : LocalLayout.Separate xs fr.stack)
    (size : fr.spec.bytes ≤ pageBytes) (align : fr.spec.bytes ≠ 0 → fr.spec.align ≤ pageBytes) :
    localCost ss ≤ 8192*fr.spec.bytes := by
  have data (x) (mem : x ∈ ss) :
      ∃ (b : AllocBlock), fr.stack.lookup x.1 = some (offsetOf fr x.1) ∧
        Covers xs x.1 b.size b.align ∧ offsetOf fr x.1 + max 1 b.size ≤ fr.spec.bytes ∧
        x.2.2 ≤ 8192 := by
    obtain ⟨k,l,c⟩ := x
    obtain ⟨p,b,get,_,_,_,eq,cover,pow⟩ := old.slot _ _ _ mem
    obtain ⟨q,find,_,hi,_,al⟩ := layout.slot cover pow
    cases Option.some.inj (find.symm.trans get)
    rw [show offsetOf fr (k,l,c).1 = p by simp [offsetOf,get]]
    exact ⟨b,get,cover,hi,eq.symm ▸ paddedBound (by omega) (Nat.le_trans al (align (by omega)))⟩
  apply localCost.bound (offsetOf fr)
  · have unique := old.unique
    rw [List.Nodup,List.pairwise_map] at unique ⊢
    refine unique.imp_of_mem ?_
    intro x y hx hy ne eq
    obtain ⟨_,gx,cx,_⟩ := data x hx
    obtain ⟨_,gy,cy,_⟩ := data y hy
    have := sep.slots cx cy ne gx gy
    omega
  · intro x hit
    obtain ⟨_,_,_,hi,_⟩ := data x hit
    omega
  · intro x hit
    obtain ⟨_,_,_,_,small⟩ := data x hit
    exact small

end Locals
end LambekX86Proof.Flat.Stitch
