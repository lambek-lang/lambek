import LambekX86Proof.ValFlatAnchoredIo
import LambekX86Proof.ValFlatTemplatesMemStub

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {h g : RawHeap} {map : HeapMap} {v y : V}
  {p base len n a : U64} {xs : Colours} {fr : NativeLower.Frame} {ss : MSSASlots}
  {top sp frameBytes lo hi first : Nat} {fp : Footprint}

structure BlockAlloc (fp : Footprint) (v y : V) (h g : RawHeap) (p base len n a : U64) : Prop where
  step : h.allocBlock .w64 p.toNat n.toNat a.toNat false = some (h.nextLoc,g)
  positive : 0 < n.toNat
  alloc : Allocation fp v y p base len n a
  mapped : Mapped v y p base len

namespace BlockAlloc
variable (add : BlockAlloc fp v y h g p base len n a)
include add

theorem low : p.toNat + n.toNat ≤ 2^47 := by
  obtain ⟨_,_,fresh,_⟩ := add.mapped
  have limit := fresh.low
  simp only [PageRange.stop,PageRange.of,pageOf,pagesFor,userPages,pageBytes] at limit
  have := add.alloc.payloadEnd
  have aligned : base.toNat % 4096 = 0 := by
    simpa [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth] using fresh.aligned
  omega

theorem prior {i b} (live : Live g i b) (ne : i ≠ h.nextLoc) : Live h i b := by
  have step := add.step
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  have hit := live.1
  unfold RawHeap.getBlock at hit
  rw [RawHeap.findBlock,ite_eq_right (Ne.symm ne)] at hit
  exact ⟨hit,live.2⟩

theorem locals (old : Locals xs fr sp h ss) : Locals xs fr sp g ss := by
  refine ⟨old.unique,?_⟩
  intro k i cost mem
  obtain ⟨off,b,slot,live,rest⟩ := old.slot _ _ _ mem
  exact ⟨off,b,slot,⟨RawHeap.alloc_preserves add.step live.1,live.2⟩,rest⟩

theorem part (old : Partition h map sp top v) (pages : StackPages fp v first top) :
    Partition g (map.put h.nextLoc (some (base,len))) sp top y := by
  obtain ⟨_,_,fresh,rfl⟩ := add.mapped
  intro i b live
  by_cases eq : i = h.nextLoc
  · subst i
    cases Option.some.inj (live.1.symm.trans (RawHeap.alloc_fresh add.step).2.2.2)
    rw [HeapMap.put,ite_eq_left rfl]
    refine ⟨add.positive,?_⟩
    intro j hit
    change j < _ * pageBytes ∨ top ≤ j
    rw [show (RuntimeWP.install _ p base len).kernel.stack.low = v.kernel.stack.low
      from fresh.stackLow]
    by_cases lt : j < v.kernel.stack.low * pageBytes
    · exact .inl lt
    refine .inr (Nat.le_of_not_gt fun below => ?_)
    obtain ⟨_,rd,_⟩ := pages.mapped _ (Nat.le_of_not_gt lt) below
    obtain ⟨_,found,_⟩ := rd.head
    obtain ⟨_,get,_⟩ := lookupPage (v := v) found
    rw [fresh.free _ hit] at get; contradiction
  rw [HeapMap.put,ite_eq_right eq,show (RuntimeWP.install _ p base len).kernel.stack.low =
    v.kernel.stack.low from fresh.stackLow]
  exact old _ _ (add.prior live eq)

theorem isolated (old : Isolated sp frameBytes h map ss)
    (part : Partition g (map.put h.nextLoc (some (base,len))) sp top y)
    (heap : HeapRel fp y g (map.put h.nextLoc (some (base,len))))
    (left : y.kernel.stack.low * pageBytes < sp) (right : sp+frameBytes ≤ top) :
    Isolated sp frameBytes g (map.put h.nextLoc (some (base,len))) ss := by
  intro i b live
  by_cases eq : i = h.nextLoc
  · subst i
    have place := part _ _ live
    have stack : b.isStack = false := by
      cases Option.some.inj (live.1.symm.trans (RawHeap.alloc_fresh add.step).2.2.2)
      rfl
    rw [stack,ite_eq_right (by decide : false ≠ true)] at place
    refine .inl ⟨?_,fun j hit => by have := place.2 j hit; omega⟩
    by_cases before : b.baseAddr+b.size ≤ sp
    · exact .inr before
    let j := max (sp-1) b.baseAddr
    have fromBase : b.baseAddr ≤ j := Nat.le_max_right ..
    have lower : sp-1 ≤ j := Nat.le_max_left ..
    have upper : j < b.baseAddr + b.size :=
      Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_not_ge before),Nat.lt_add_of_pos_right place.1⟩
    have hit := (heap.cell _ _ live).area (j-b.baseAddr) (by omega)
    rw [Nat.add_sub_of_le fromBase] at hit
    have := place.2 j hit
    unfold j at *
    omega
  rw [HeapMap.put,ite_eq_right eq]
  exact old _ _ (add.prior live eq)

theorem safe (old : Protected h map lo (lo+hi)) (apart : RuntimeWP.Outside base len lo hi) :
    Protected g (map.put h.nextLoc (some (base,len))) lo (lo+hi) := by
  intro i b live writable j held
  by_cases eq : i = h.nextLoc
  · rw [HeapMap.put,ite_eq_left eq] at held
    by_cases left : j < lo
    · exact .inl left
    refine .inr (Nat.le_of_not_gt fun right => apart (j-lo) (by omega) ?_)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt left)]
    exact held
  rw [HeapMap.put,ite_eq_right eq] at held
  exact old _ _ (add.prior live eq) writable j held

end BlockAlloc

theorem BlockAlloc.resident {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
    (add : BlockAlloc r.fp v y h g p base len n a) (old : Resident r v h map)
    (code : Code view r.base r.fp v) (below : ImageBelow (r.base+view.bssVaddr+32) v) :
    Resident r y g (map.put h.nextLoc (some (base,len))) := by
  refine ⟨add.safe old.text (add.alloc.frame code.text).1,add.safe old.bss ?_,?_⟩
  · intro k lt hit
    obtain ⟨_,_,fresh,_⟩ := add.mapped
    have eq : k = 0 := by omega
    rw [eq,Nat.add_zero] at hit
    exact Option.isSome_iff_ne_none.mp below.mapped (fresh.free _ hit)
  intro file addr bs hit
  obtain ⟨before,protectedRO,held⟩ := old.ro _ _ _ hit
  obtain ⟨apart,keep⟩ := add.alloc.frame held
  exact ⟨before,add.safe protectedRO apart,keep⟩
end LambekX86Proof.Flat.Stitch
