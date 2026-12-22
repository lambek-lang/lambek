import LambekX86Proof.ValFlatAnchoredCoverage

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}

theorem Coverage.pushed {cap : Nat} (old : Coverage limit core.heap core.stackSlots)
    (step : core.push cap k n al i = some dst) : Coverage limit dst.heap dst.stackSlots := by
  unfold MSSACore.push at step
  dsimp only at step
  split at step
  · cases step; exact old
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨⟨loc,g⟩,alloc,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact old.push alloc

theorem Coverage.popped (old : Coverage limit core.heap core.stackSlots)
    (step : core.pop k = some dst) : Coverage limit dst.heap dst.stackSlots := by
  unfold MSSACore.pop at step
  split at step <;> try contradiction
  rename_i key loc cost rest eq
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,free,rfl⟩ := step
  rw [eq] at old
  exact old.pop free

theorem Coverage.freed (old : Coverage limit core.heap core.stackSlots)
    (step : core.free i = some dst) : Coverage limit dst.heap dst.stackSlots := by
  unfold MSSACore.free at step
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  split at done <;> try contradiction
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
  obtain ⟨_,_,_,_,_,free,rfl⟩ := done
  exact old.replace (Replacement.free free)

theorem Coverage.instr (old : Coverage limit core.heap core.stackSlots)
    (step : stepMSSAInstr machine' core op = some (dst,log)) :
    Coverage limit dst.heap dst.stackSlots := by
  cases op <;> try contradiction
  all_goals
    simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
      Prod.mk.injEq] at step
    repeat' obtain ⟨_,_,step⟩ := step
    try subst dst
    try exact old
  all_goals
    try contradiction
  case store =>
    split at step <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,write,rfl,rfl⟩ := step
    exact old.replace (Replacement.write write)
  case stackAlloc h => exact old.pushed h
  case stackFree h => exact old.popped h
  case freeCell h => exact old.freed h
  case allocCell => exact old.alloc _ _ _ _

theorem Edge.coverage (edge : Edge m t s) (live : s.status = .running)
    (expr : s.expr = .step op e) (old : Coverage limit s.heap s.stackSlots) :
    Coverage limit t.heap t.stackSlots := by
  have step := edge.replay t.choices (fun _ _ => rfl)
  let a := install s t.choices
  have status : a.status = .running := live
  have eq : a.expr = .step op e := expr
  change stepMSSA (machine m) a = some (install t t.choices) at step
  rw [stepMSSA,status] at step
  obtain ⟨⟨dst,log⟩,run,same⟩ := Option.map_eq_some_iff.mp step
  rw [MSSACore.transition,eq] at run
  obtain ⟨⟨d,xs⟩,instr,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  have result := Coverage.instr (core := a.toMSSACore) old instr
  exact (show Coverage limit (install t t.choices).heap (install t t.choices).stackSlots from
    by rw [← same]; exact result)

end LambekX86Proof.Flat.Stitch
