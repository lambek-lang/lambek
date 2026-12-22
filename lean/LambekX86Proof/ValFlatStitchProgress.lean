import LambekX86Proof.ValFlatStitchStep

/-! Recover the virtual transition consumed by a template. A stack
allocation consults progress only after installing its physical address. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {s t : MSSAState} {i : MSSAInstr} {next : MSSAExpr}

theorem Reached.select (path : Reached view l m base s) (choice : RawChoice) :
    Reached view l m base (install s (selecting s choice)) := by
  intro cs ext
  exact path cs fun k lt => (ext k lt).trans (ite_eq_right (Nat.ne_of_lt lt))

private theorem instruction (run : s.status = .running) (expr : s.expr = .step i next)
    (step : MSSAStep (machine m) s t) :
    ∃ core log, stepMSSAInstr (machine m) s.toMSSACore i = some (core,log) ∧
      t = after s core next log := by
  simp only [MSSAStep,stepMSSA,run,MSSACore.transition,expr,bind,pure,
    Option.map_eq_some_iff,Option.bind_eq_some_iff,Option.some.injEq] at step
  obtain ⟨_,⟨⟨core,log⟩,ok,rfl⟩,rfl⟩ := step
  exact ⟨core,log,ok,rfl⟩

variable (path : Reached view l m base s) (safe : Safe view l m base)
  (run : s.status = .running)
include path safe run

theorem Reached.ordinary (expr : s.expr = .step i next) (ordinary : ¬Replay.UsesChoice i) :
    ∃ core log, stepMSSAInstr (machine m) s.toMSSACore i = some (core,log) ∧
      Edge m (after s core next log) s := by
  have placement : MSSAPlacementOK s := by
    rw [MSSAPlacementOK,expr]
    cases i <;> first | trivial | exact (ordinary trivial).elim
  obtain ⟨_,_,step⟩ := path.progress safe run placement
  obtain ⟨core,log,ok,_⟩ := instruction run expr step
  exact ⟨core,log,ok,Edge.instr run expr ok ordinary⟩

theorem Reached.allocate (expr : s.expr = .step i next) (query : Replay.UsesChoice i)
    (choice : RawChoice) (place : MSSAPlacementOK (install s (selecting s choice))) :
    let source := install s (selecting s choice)
    ∃ core log, stepMSSAInstr (machine m) source.toMSSACore i = some (core,log) ∧
      (core.status = .running → Edge m (after s core next log) s) := by
  obtain ⟨_,_,step⟩ := (path.select choice).progress safe run place
  obtain ⟨core,log,ok,_⟩ := instruction (s := install s (selecting s choice)) run expr step
  exact ⟨core,log,ok,Edge.allocation run expr choice ok query⟩

theorem Reached.control (control : ∀ i e, s.expr ≠ .step i e) :
    s.expr ≠ .trap ∧ ∃ core, s.control (machine m) = some core ∧
      Edge m ⟨core,s.ioLog,s.mmioLog⟩ s := by
  have placement : MSSAPlacementOK s := by
    cases expr : s.expr <;> first | exact (control _ _ expr).elim | simp [MSSAPlacementOK,expr]
  obtain ⟨ok,t,step⟩ := path.progress safe run placement
  have edge := Edge.ordinary step (by
    rintro ⟨i,e,eq,_⟩
    exact control _ _ eq)
  have notStep : s.transition (machine m) = (do return (← s.control (machine m),[])) := by
    unfold MSSACore.transition
    split
    · exact (control _ _ (by assumption)).elim
    rfl
  simp only [MSSAStep,stepMSSA,run,notStep,bind,pure,Option.map_eq_some_iff,
    Option.bind_eq_some_iff,Option.some.injEq] at step
  obtain ⟨_,⟨core,ok',rfl⟩,rfl⟩ := step
  exact ⟨ok,core,ok',by simpa only [List.append_nil] using edge⟩

theorem Reached.branch {q arms} (expr : s.expr = .branch q arms) :
    ∃ arm body, evalMachCond s.toMSSACore q = some arm ∧ listGet arms arm = some body ∧
      Edge m {s with expr := body} s := by
  obtain ⟨_,_,ok,edge⟩ := path.control safe run (by simp [expr])
  simp only [MSSACore.control,expr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,test,_,hit,rfl⟩ := ok
  exact ⟨_,_,test,hit,edge⟩

theorem Reached.exit {x} (expr : s.expr = .exit x) :
    ∃ w, s.word x = some w ∧ Edge m {s with status := .exited w} s := by
  obtain ⟨_,_,ok,edge⟩ := path.control safe run (by simp [expr])
  simp only [MSSACore.control,expr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,word,rfl⟩ := ok
  exact ⟨_,word,by rw [expr]; exact edge⟩

theorem Reached.returnRoot {x xs ports} (expr : s.expr = .ret (x :: xs) ports)
    (root : s.callStack = []) :
    s.stackSlots = [] ∧ ∃ w words, s.word x = some w ∧ xs.mapM s.word = some words ∧
      Edge m {s with status := .halted (.word w :: words.map RawVal.word)} s := by
  obtain ⟨_,_,ok,edge⟩ := path.control safe run (by simp [expr])
  simp only [MSSACore.control,expr,MSSACore.resume,root,List.mapM_cons,bind,pure,
    Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,empty,_,⟨_,word,_,words,rfl⟩,rfl⟩ := ok
  simp [guard] at empty
  exact ⟨empty,_,_,word,words,by rw [expr,root]; exact edge⟩

end LambekX86Proof.Flat.Stitch
