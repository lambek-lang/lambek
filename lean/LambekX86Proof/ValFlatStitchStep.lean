import LambekX86Proof.ValFlatStitchEdges

/-! Lift the single-instruction results of the templates to cut edges.
The instruction may select a new stream at the current allocation index.
A stack push that traps without consuming the choice is excluded. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

variable {m : MSSAProg} {s : MSSAState} {u : MSSACore} {i : MSSAInstr}
  {next : MSSAExpr} {log : List UInt64}

def after (s : MSSAState) (u : MSSACore) (next : MSSAExpr) (log : List UInt64) : MSSAState :=
  ⟨{u with expr := next},s.ioLog ++ log,s.mmioLog⟩

theorem Edge.instr (run : s.status = .running) (expr : s.expr = .step i next)
    (step : stepMSSAInstr (machine m) s.toMSSACore i = some (u,log))
    (ordinary : ¬ Replay.UsesChoice i) : Edge m (after s u next log) s := by
  apply Edge.ordinary (instrStep run expr step)
  rintro ⟨j,n,eq,query⟩
  rw [expr] at eq
  cases eq
  exact ordinary query

def selecting (s : MSSAState) (choice : RawChoice) : Stream :=
  fun k => if k = s.attempts then choice else s.choices k

private theorem alloc_count (core : MSSACore) (n al minA d : Nat) :
    (core.alloc n al minA d).choices = core.choices ∧
    (core.alloc n al minA d).attempts = core.attempts + 1 := by
  simp only [MSSACore.alloc,Id.run,pure]
  split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩

private theorem push_count {core : MSSACore} {limit k n al d : Nat}
    (ok : core.push limit k n al d = some u) (live : u.status = .running) :
    u.choices = core.choices ∧ u.attempts = core.attempts + 1 := by
  unfold MSSACore.push at ok
  dsimp only at ok
  split at ok
  · cases ok
    contradiction
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := ok
  exact ⟨rfl,rfl⟩

private theorem consumed {core : MSSACore}
    (step : stepMSSAInstr (machine m) core i = some (u,log))
    (query : Replay.UsesChoice i) (live : u.status = .running) :
    u.choices = core.choices ∧ u.attempts = core.attempts + 1 := by
  cases i <;> try exact False.elim query
  case stackAlloc =>
    simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
      Prod.mk.injEq] at step
    obtain ⟨_,ok,rfl,_⟩ := step
    exact push_count ok live
  case allocCell =>
    simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,
      Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    exact alloc_count ..

theorem Edge.allocation (run : s.status = .running) (expr : s.expr = .step i next)
    (choice : RawChoice)
    (step : stepMSSAInstr (machine m) (install s (selecting s choice)).toMSSACore i =
      some (u,log)) (query : Replay.UsesChoice i) (live : u.status = .running) :
    Edge m (after s u next log) s := by
  obtain ⟨same,count⟩ := consumed step query live
  exact Edge.commit (cs := selecting s choice)
    (instrStep (s := install s (selecting s choice)) run expr step)
    (fun _ lt => ite_eq_right (Nat.ne_of_lt lt)) same count

end LambekX86Proof.Flat.Stitch
