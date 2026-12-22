import LambekX86Proof.ValFlatAnchoredStack

/-! A default placement detects reuse of a live colour independently of
the physical placement. Commit only the latter to the replay stream. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec HeapMap
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {s : MSSAState} {k n al d : Nat} {next : MSSAExpr}

theorem Reached.unusedColour (path : Reached view l m base s) (safe : Safe view l m base)
    (live : s.status = .running) (expr : s.expr = .step (.stackAlloc k n al d) next)
    (bound : s.nextAddr ≤ 2^47) (size : n ≤ pageBytes) (align : al ≤ pageBytes)
    (space : s.stackUsed + rawPaddedStackBytes n al ≤ WordWidth.w64.maxAddr) :
    s.stackSlots.lookup k = none := by
  have place : MSSAPlacementOK (install s (selecting s {})) := by
    change MSSAPlacementOK {s with choices := selecting s {}}
    simp [MSSAPlacementOK,expr,MSSACore.choice,selecting]
  obtain ⟨_,_,step,_⟩ := path.allocate safe live expr trivial {} place
  have small : rawPaddedStackBytes s.nextAddr al + n < WordWidth.w64.maxAddr := by
    have := Nat.div_mul_le_self (s.nextAddr+al-1) al
    change rawPaddedStackBytes s.nextAddr al + n < 2^64
    apply Nat.lt_of_le_of_lt (Nat.add_le_add_right this n)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans (Nat.sub_le _ _)
      (Nat.add_le_add bound align)) size) (by decide)
  change stepMSSAInstr (machine m) (Mem.choose s.toMSSACore {}) _ = _ at step
  rw [stepMSSAInstr,MSSACore.push,Mem.choose_here] at step
  cases eq : s.stackSlots.lookup k with
  | none => rfl
  | some entry =>
    simp [Mem.choose,eq,show ¬s.stackUsed + rawPaddedStackBytes n al >
      WordWidth.w64.maxAddr from Nat.not_lt.mpr space, Nat.not_le.mpr small,
      guard] at step
    contradiction

variable {addr cursor top : Nat} {fp : Footprint} {v : V} {map : HeapMap}

theorem Reached.localEdge (path : Reached view l m base s) (safe : Safe view l m base)
    (live : s.status = .running) (expr : s.expr = .step (.stackAlloc k n al d) next)
    (bound : s.nextAddr ≤ 2^47) (size : n ≤ pageBytes) (align : al ≤ pageBytes)
    (space : s.stackUsed + rawPaddedStackBytes n al ≤ WordWidth.w64.maxAddr)
    (rel : PendingHeapRel fp v cursor top s.heap map)
    (idx : Mem.Indexed s.heap) (fresh : s.heap.getBlock s.heap.nextLoc = none)
    (pow : Verify.pow2 al = true) (aligned : addr % al = 0)
    (pos : 0 < addr) (lower : cursor ≤ addr) (upper : addr+n ≤ top) (low : top ≤ 2^47)
    (sep : ∀ l b, Live s.heap l b → ∀ j, holds b (map l) j → j < addr ∨ addr+n ≤ j)
    (vacant : ∀ l b, Live s.heap l b → addr+n ≤ b.baseAddr ∨ b.baseAddr+b.size ≤ addr) :
    ∃ g, s.heap.allocBlock .w64 addr n al true = some (s.heap.nextLoc,g) ∧
      Edge m (after s (Mem.pushed s.toMSSACore k n al d addr g) next []) s ∧
      PendingHeapRel fp v cursor top g map ∧
      ValRel g (.ptr s.heap.nextLoc 0) (Bits.ofNat 64 addr) := by
  have unused := path.unusedColour safe live expr bound size align space
  have small : addr+n < WordWidth.w64.maxAddr := by change _ < 2^64; omega
  obtain ⟨g,step⟩ := Mem.allocBlock idx fresh pos pow aligned small vacant true
  refine ⟨g,step,Edge.allocation live expr {allocAddr := some addr} ?_ trivial live,
    rel.push step lower upper sep,?_⟩
  · change stepMSSAInstr (machine m) (Mem.choose s.toMSSACore {allocAddr := some addr}) _ = _
    rw [stepMSSAInstr,MSSACore.push,Mem.choose_here]
    simp only [Option.getD_some,Mem.choose,Bool.or_eq_true,decide_eq_true_eq]
    split
    · rename_i bad
      rcases bad with bad|bad
      · exact False.elim (Nat.not_lt.mpr space (of_decide_eq_true bad))
      exact False.elim (Nat.not_le.mpr small bad)
    simp only [unused,step]
    rfl
  · unfold ValRel
    rw [mssaBits,(RawHeap.alloc_fresh step).2.2.2]
    rfl

theorem Reached.freeEdge (path : Reached view l m base s) (safe : Safe view l m base)
    (live : s.status = .running) (expr : s.expr = .step (.stackFree k) next)
    (rel : PendingHeapRel fp v cursor top s.heap map) :
    ∃ loc sz rest g, s.stackSlots = (k,loc,sz)::rest ∧ s.heap.freeBlock loc = some g ∧
      Edge m (after s {s.toMSSACore with
        heap := g, stackSlots := rest,
        stackUsed := s.stackUsed-sz} next []) s ∧ PendingHeapRel fp v cursor top g map ∧
      ∀ l b, Live s.heap l b → l ≠ loc → Live g l b := by
  obtain ⟨u,log,step,edge⟩ := path.ordinary safe live expr (fun h => h)
  rw [stepMSSAInstr,MSSACore.pop] at step
  split at step <;> try contradiction
  rename_i j loc sz rest slots
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,⟨b,get,_,check,g,free,rfl⟩,rfl,rfl⟩ := step
  simp [guard] at check
  obtain ⟨rfl,stack⟩ := check
  refine ⟨loc,sz,rest,g,slots,free,edge,rel.pop free ?_⟩
  intro c hc
  cases Option.some.inj (get.symm.trans hc.1)
  exact stack

end LambekX86Proof.Flat.Stitch
