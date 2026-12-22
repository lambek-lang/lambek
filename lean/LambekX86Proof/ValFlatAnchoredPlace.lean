import LambekX86Proof.ValFlatAnchoredLocals

/-! Derive the exact local allocation choice from the lowering plan and
the separation of the activation from its caller and external mappings. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

def Outside (sp bytes : Nat) (b : AllocBlock) (e : HeapMap.Entry) :=
  (sp + bytes ≤ b.baseAddr ∨ b.baseAddr + b.size ≤ sp) ∧
  ∀ j, HeapMap.holds b e j → j < sp ∨ sp + bytes ≤ j

def Isolated (sp bytes : Nat) (h : RawHeap) (map : HeapMap) (ss : MSSASlots) :=
  ∀ l b, Live h l b → Outside sp bytes b (map l) ∨ ∃ k cost, (k,l,cost) ∈ ss

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base sp top cursor : Nat}
  {fp : Footprint} {v : V} {s : MSSAState} {map : HeapMap}
  {fn : MSSAFunc} {fr : Frame} {k n a d off : Nat} {next : MSSAExpr}

theorem Locals.outside {xs : Colours}
    (locals : Locals xs fr sp s.heap s.stackSlots)
    (heap : PendingHeapRel fp v cursor top s.heap map)
    (free : Isolated sp fr.spec.bytes s.heap map s.stackSlots)
    (sep : LocalLayout.Separate xs fr.stack)
    (get : fr.stack.lookup k = some off) (cover : Covers xs k n a)
    (fits : off + max 1 n ≤ fr.spec.bytes) (unused : s.stackSlots.lookup k = none) :
    ∀ j b, Live s.heap j b → Outside (sp+off) n b (map j) := by
  intro j b live
  rcases free _ _ live with ⟨prior,held⟩|⟨key,cost,mem⟩
  · constructor
    · rcases prior with lo|hi
      · exact .inl (Nat.le_trans (by omega : sp+off+n ≤ sp+fr.spec.bytes) lo)
      exact .inr (Nat.le_trans hi (Nat.le_add_right ..))
    intro p hit
    have := held p hit
    omega
  have apart := locals.apart sep get cover unused mem live
  obtain ⟨_,_,_,prev,stack,_⟩ := locals.slot _ _ _ mem
  cases Option.some.inj (prev.1.symm.trans live.1)
  have noMap : map j = none := by
    rcases heap.cell _ _ live with cell|pending
    · exact Option.not_isSome_iff_eq_none.mp (by simp [cell.dynamic,stack])
    exact pending.1
  have disjoint : sp+off+n ≤ b.baseAddr ∨ b.baseAddr+b.size ≤ sp+off :=
    apart.imp (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right ..) _))
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right ..) _))
  refine ⟨disjoint,?_⟩
  rw [noMap]
  intro p hit
  change b.baseAddr ≤ p ∧ p < b.baseAddr + b.size at hit
  rcases disjoint with hi|lo
  · exact .inr (Nat.le_trans hi hit.1)
  exact .inl (Nat.lt_of_lt_of_le hit.2 lo)

theorem Reached.placeLocal (path : Reached view l m base s) (safe : Safe view l m base)
    (valid : checkFlatX86 view m = true) (member : fn ∈ m.funcs)
    (plan : frame m.arch fn (requirements m fn) = .ok fr)
    (live : s.status = .running) (expr : s.expr = .step (.stackAlloc k n a d) next)
    (inside : Inside (.step (.stackAlloc k n a d) next) fn.body)
    (bound : s.nextAddr ≤ 2^47) (usage : Usage s.toMSSACore sp top)
    (small : fr.spec.bytes ≤ pageBytes) (align : fr.spec.bytes ≠ 0 → fr.spec.align ≤ pageBytes)
    (power : fr.spec.align.isPowerOfTwo) (pad : fr.spec.bytes ≠ 0 → sp % fr.spec.align = 0)
    (pos : 0 < sp) (lo : cursor ≤ sp) (hi : sp+fr.spec.bytes ≤ top)
    (locals : Locals (requirements m fn).stack fr sp s.heap s.stackSlots)
    (heap : PendingHeapRel fp v cursor top s.heap map)
    (free : Isolated sp fr.spec.bytes s.heap map s.stackSlots)
    (idx : Mem.Indexed s.heap) (fresh : s.heap.getBlock s.heap.nextLoc = none) :
    ∃ off g, fr.stack.lookup k = some off ∧
      s.heap.allocBlock .w64 (sp+off) n a true = some (s.heap.nextLoc,g) ∧
      Edge m (after s (Mem.pushed s.toMSSACore k n a d (sp+off) g) next []) s ∧
      PendingHeapRel fp v cursor top g map ∧
      Locals (requirements m fn).stack fr sp g
        ((k,s.heap.nextLoc,rawPaddedStackBytes n a)::s.stackSlots) ∧
      ValRel g (.ptr s.heap.nextLoc 0) (Bits.ofNat 64 (sp+off)) := by
  have arch := (checkFlatX86_iff.mp valid).1
  have pow := scalarStackAlloc valid member inside
  have cover := stackCovers arch inside
  obtain ⟨room,sep⟩ := LocalLayout.fromFrame arch plan
  obtain ⟨p,get,_,fits,aligned,al⟩ := room.slot cover pow
  have addr := Mem.alignedSlot pow power al (pad (by omega)) aligned
  have sz : n ≤ pageBytes := by omega
  have le := Nat.le_trans al (align (by omega))
  have space := usage.push sz le
  have unused := path.unusedColour safe live expr bound sz le space
  have apart := locals.outside heap free sep get cover fits unused
  obtain ⟨g,alloc,edge,rel,ptr⟩ := path.localEdge safe live expr bound sz le space heap
    idx fresh pow addr (by omega) (by omega) (by omega) usage.low
    (fun j b l => (apart j b l).2) (fun j b l => (apart j b l).1)
  exact ⟨p,g,get,alloc,edge,rel,locals.push get cover pow unused alloc,ptr⟩

end LambekX86Proof.Flat.Stitch
