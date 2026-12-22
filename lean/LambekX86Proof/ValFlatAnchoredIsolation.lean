import LambekX86Proof.ValFlatAnchoredIndex

namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower LambekSpec

namespace Isolated
variable {sp bytes k l addr n a c off : Nat} {ss : MSSASlots} {h g : RawHeap}
  {map : HeapMap} {bs : List UInt8}

theorem push (free : Isolated sp bytes h map ss)
    (step : h.allocBlock .w64 addr n a true = some (l,g)) :
    Isolated sp bytes g map ((k,l,c)::ss) := by
  obtain ⟨_,rfl,_,_⟩ := RawHeap.alloc_fresh step
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  intro i b live
  by_cases eq : i = h.nextLoc
  · subst i; exact .inr ⟨k,c,.head _⟩
  have hit := live.1
  unfold RawHeap.getBlock at hit
  rw [RawHeap.findBlock,ite_eq_right (Ne.symm eq)] at hit
  rcases free i b ⟨hit,live.2⟩ with prior | ⟨key,cost,mem⟩
  · exact .inl prior
  exact .inr ⟨key,cost,.tail _ mem⟩

theorem pop (free : Isolated sp bytes h map ((k,l,c)::ss))
    (step : h.freeBlock l = some g) : Isolated sp bytes g map ss := by
  unfold RawHeap.freeBlock at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  cases step
  intro i z live
  have idEq := RawHeap.loc_of_find get
  let dead := {b with alive := false}
  have ne : i ≠ l := by
    rintro rfl
    have eq := Option.some.inj (live.1.symm.trans (RawHeap.find_replace get dead idEq))
    exact Bool.false_ne_true (eq ▸ live.2 : dead.alive = true)
  have old : Live h i z := ⟨(RawHeap.find_other (b := dead)
    (fun eq => ne (eq.symm.trans idEq)) _).symm.trans live.1,live.2⟩
  rcases free _ _ old with prior|⟨j,d,mem⟩
  · exact .inl prior
  rcases List.mem_cons.mp mem with now|later
  · cases now; exact (ne rfl).elim
  exact .inr ⟨j,d,later⟩

theorem write (free : Isolated sp bytes h map ss) (step : h.writeBytes l off bs = some g) :
    Isolated sp bytes g map ss := by
  unfold RawHeap.writeBytes at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  rename_i ok
  cases step
  intro i z live
  have idEq := RawHeap.loc_of_find get
  let patched := {b with bytes := RawHeap.patch b.bytes off bs}
  by_cases eq : i = l
  · subst i
    have eq := Option.some.inj (live.1.symm.trans (RawHeap.find_replace get patched idEq))
    subst z
    rcases free l b ⟨get,ok.1⟩ with prior|localSlot
    · refine .inl ⟨prior.1,?_⟩
      intro j
      have same : HeapMap.holds patched (map l) j = HeapMap.holds b (map l) j := by
        cases map l <;> rfl
      rw [same]
      exact prior.2 j
    exact .inr localSlot
  exact free _ _ ⟨(RawHeap.find_other (b := patched)
    (fun e => eq (e.symm.trans idEq)) _).symm.trans live.1,live.2⟩

end Isolated

theorem Locals.write {sp l off : Nat} {ss : MSSASlots} {h g : RawHeap}
    {xs : Colours} {fr : Frame} {bs : List UInt8}
    (locals : Locals xs fr sp h ss) (step : h.writeBytes l off bs = some g) :
    Locals xs fr sp g ss := by
  unfold RawHeap.writeBytes at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  cases step
  refine ⟨locals.unique,?_⟩
  intro k i cost mem
  obtain ⟨p,z,slot,live,stack,addr,sz,cover,pow⟩ := locals.slot _ _ _ mem
  have idEq := RawHeap.loc_of_find get
  let patched := {b with bytes := RawHeap.patch b.bytes off bs}
  by_cases eq : i = l
  · subst i
    cases Option.some.inj (live.1.symm.trans get)
    exact ⟨p,patched,slot,⟨RawHeap.find_replace get patched idEq,live.2⟩,stack,addr,sz,cover,pow⟩
  exact ⟨p,z,slot,⟨(RawHeap.find_other (b := patched)
    (fun e => eq (e.symm.trans idEq)) _).trans live.1,live.2⟩,stack,addr,sz,cover,pow⟩

end LambekX86Proof.Flat.Stitch
