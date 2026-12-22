import LambekX86Proof.ValFlatAnchoredChange

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}

/-- Every live stack block belongs to this activation or is on the other
side of the caller's stack pointer. This includes zero-sized blocks. -/
def Coverage (limit : Nat) (h : RawHeap) (ss : MSSASlots) :=
  ∀ i b, Live h i b → b.isStack = true → limit ≤ b.baseAddr ∨ ∃ k cost, (k,i,cost) ∈ ss

theorem Coverage.replace (old : Coverage limit h ss) (change : Replacement h g) :
    Coverage limit g ss := by
  intro i b live stack
  obtain ⟨c,prior,base,_,st,_⟩ := change.old i b live
  rw [← base]
  exact old i c prior (st.trans stack)

theorem allocatedPrior {stack : Bool}
    (step : h.allocBlock .w64 addr n al stack = some (k,g)) (live : Live g i b) :
    Live h i b ∨ (i = k ∧ b.isStack = stack ∧ b.baseAddr = addr ∧ b.size = n) := by
  obtain ⟨_,rfl,_,_⟩ := RawHeap.alloc_fresh step
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  by_cases eq : i = h.nextLoc
  · subst i
    have get := live.1
    unfold RawHeap.getBlock at get
    rw [RawHeap.findBlock,ite_eq_left rfl] at get
    cases get
    exact .inr ⟨rfl,rfl,rfl,rfl⟩
  have get := live.1
  unfold RawHeap.getBlock at get
  rw [RawHeap.findBlock,ite_eq_right (Ne.symm eq)] at get
  exact .inl ⟨get,live.2⟩

theorem Coverage.push {loc : Nat} (old : Coverage limit h ss)
    (step : h.allocBlock .w64 addr n al true = some (loc,g)) :
    Coverage limit g ((k,loc,cost)::ss) := by
  intro i b live stack
  rcases allocatedPrior step live with prior|⟨rfl,_⟩
  · rcases old i b prior stack with hi|⟨p,c,mem⟩
    · exact .inl hi
    exact .inr ⟨p,c,.tail _ mem⟩
  exact .inr ⟨_,_,.head _⟩

theorem Coverage.pop {loc : Nat} (old : Coverage limit h ((k,loc,cost)::ss))
    (step : h.freeBlock loc = some g) : Coverage limit g ss := by
  have kept := old.replace (Replacement.free step)
  intro i b live stack
  rcases kept i b live stack with hi|⟨p,c,mem⟩
  · exact .inl hi
  rcases List.mem_cons.mp mem with eq|later
  · cases eq
    unfold RawHeap.freeBlock at step
    split at step <;> try contradiction
    rename_i z get
    split at step <;> try contradiction
    cases step
    have atLoc := RawHeap.loc_of_find get
    have eq := RawHeap.find_replace get {z with alive := false} atLoc
    cases Option.some.inj (live.1.symm.trans eq)
    exact (Bool.false_ne_true live.2).elim
  exact .inr ⟨p,c,later⟩

theorem Coverage.alloc (old : Coverage limit core.heap core.stackSlots)
    (size align minA d : Nat) :
    let t := core.alloc size align minA d
    Coverage limit t.heap t.stackSlots := by
  unfold MSSACore.alloc
  dsimp only [Id.run]
  split <;> try exact old
  split <;> try exact old
  rename_i loc g step
  intro i b live stack
  rcases allocatedPrior step live with prior|⟨_,no,_⟩
  · exact old _ _ prior stack
  exact (Bool.false_ne_true (no.symm.trans stack)).elim

end LambekX86Proof.Flat.Stitch
