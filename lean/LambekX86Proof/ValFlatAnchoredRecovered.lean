import LambekX86Proof.ValFlatAnchoredContinuations

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}

variable {cursor first nbytes : Nat}

theorem Coverage.partition (cover : Coverage limit h [])
    (part : Partition h map sp top v) (le : low ≤ limit) : Partition h map low top v := by
  intro i b live
  have p := part i b live
  split
  · rename_i stack
    rw [ite_eq_left stack] at p
    have hi := (cover i b live stack).resolve_right (by rintro ⟨_,_,hit⟩; cases hit)
    exact ⟨p.1,Nat.le_trans le hi,p.2.2⟩
  rename_i normal
  rwa [ite_eq_right normal] at p

theorem Partition.isolated (part : Partition h map sp top v)
    (heap : PendingHeapRel fp v cursor top h map)
    (guarded : StackGuard v)
    (near : v.kernel.stack.low * pageBytes ≤ sp + pageBytes)
    (room : sp < top) (right : sp+nbytes ≤ top) (cover : Coverage limit h ss)
    (high : sp+nbytes ≤ limit) : Isolated sp nbytes h map ss := by
  intro i b live
  have p := part i b live
  split at p
  · rename_i stack
    rcases cover _ _ live stack with hi|hit
    · refine .inl ⟨.inl (Nat.le_trans high hi),?_⟩
      rw [p.1]
      exact fun _ held => .inr (Nat.le_trans (Nat.le_trans high hi) held.1)
    exact .inr hit
  rename_i normal
  have no : ∀ j, HeapMap.holds b (map i) j → j < sp ∨ sp+nbytes ≤ j := by
    intro j held
    rcases p.2 j held with lt|hi
    · rcases heap.cell _ _ live with cell|pending
      · have := guarded.gap (j/pageBytes) (by unfold pageBytes at *; omega)
          (Option.isSome_iff_ne_none.mpr (cell.mapped _ held))
        have := guarded.guardPos
        unfold pageBytes at *
        omega
      exact (normal pending.2.stack).elim
    exact .inr (Nat.le_trans right hi)
  refine .inl ⟨?_,no⟩
  rcases heap.cell _ _ live with cell|pending
  · by_cases before : b.baseAddr+b.size ≤ sp
    · exact .inr before
    let j := max sp b.baseAddr
    have fromBase : b.baseAddr ≤ j := Nat.le_max_right ..
    have lower : sp ≤ j := Nat.le_max_left ..
    have upper : j < b.baseAddr + b.size :=
      Nat.max_lt.mpr ⟨Nat.lt_of_not_ge before,Nat.lt_add_of_pos_right p.1⟩
    have hit := cell.area (j-b.baseAddr) (by omega)
    rw [Nat.add_sub_of_le fromBase] at hit
    have hi := (p.2 _ hit).resolve_left (by
      intro lt
      have := guarded.gap (j/pageBytes) (by unfold pageBytes at *; omega)
        (Option.isSome_iff_ne_none.mpr (cell.mapped _ hit))
      have := guarded.guardPos
      unfold pageBytes at *
      omega)
    unfold j at hi
    omega
  exact (normal pending.2.stack).elim

end LambekX86Proof.Flat.Stitch
