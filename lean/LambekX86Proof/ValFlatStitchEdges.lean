import LambekX86Proof.ValFlatStitchReplay

/-! Ordinary instructions keep the stream. Allocation instructions commit
one more entry, which can be chosen after observing the physical result. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

namespace Replay
variable {a : MSSAMachine} {s t : MSSACore}

structure Same (s t : MSSACore) : Prop where
  choices : t.choices = s.choices
  count : t.attempts = s.attempts

private theorem enter {m k xs} (ok : s.enter m k xs = some t) : Same s t := by
  cases k <;> simp only [MSSACore.enter,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    at ok <;> try contradiction
  all_goals
    repeat obtain ⟨_,_,ok⟩ := ok
    exact ⟨rfl,rfl⟩

private theorem jump {target xs} (ok : s.jump target xs = some t) : Same s t := by
  simp only [MSSACore.jump,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl⟩

private theorem resume {xs} (ok : s.resume xs = some t) : Same s t := by
  simp only [MSSACore.resume,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  all_goals
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    repeat obtain ⟨_,_,ok⟩ := ok
    exact ⟨rfl,rfl⟩

private theorem control (ok : s.control a = some t) : Same s t := by
  unfold MSSACore.control at ok
  split at ok <;> try contradiction
  case h_1 =>
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok
    · cases ok; exact ⟨rfl,rfl⟩
    · have h := enter ok; exact ⟨h.choices,h.count⟩
  case h_4 =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    have h := jump ok
    exact ⟨h.choices,h.count⟩
  case h_5 =>
    have h := jump ok
    exact ⟨h.choices,h.count⟩
  case h_8 => exact resume ok
  all_goals
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    repeat obtain ⟨_,_,ok⟩ := ok
    first | exact enter ok | exact jump ok | exact ⟨rfl,rfl⟩

private theorem instruction {i log} (step : stepMSSAInstr a s i = some (t,log))
    (ordinary : ¬ UsesChoice i) : Same s t := by
  cases i <;> simp only [stepMSSAInstr,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq] at step <;> try contradiction
  all_goals
    first | exact (ordinary trivial).elim | skip
    repeat (apply Exists.elim step; clear step; intro _ step; obtain ⟨heq,step⟩ := step)
    try obtain ⟨rfl,_⟩ := step
    try exact ⟨rfl,rfl⟩
  case stackFree =>
    unfold MSSACore.pop at heq
    split at heq <;> try contradiction
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at heq
    obtain ⟨_,_,_,_,_,_,rfl⟩ := heq
    exact ⟨rfl,rfl⟩
  case freeCell =>
    simp only [MSSACore.free,bind,pure,Option.bind_eq_some_iff] at heq
    obtain ⟨_,_,_,_,h⟩ := heq
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  case store =>
    split at step <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,rfl,_⟩ := step
    exact ⟨rfl,rfl⟩

theorem same {u w : MSSAState} (ok : MSSAStep a u w)
    (ordinary : ¬ Queries u.toMSSACore) : Same u.toMSSACore w.toMSSACore := by
  unfold MSSAStep stepMSSA at ok
  split at ok <;> try contradiction
  obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold MSSACore.transition at h
  split at h
  · rename_i expr
    obtain ⟨⟨_,_⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    have eq := instruction hi (fun used => ordinary ⟨_,_,expr,used⟩)
    exact ⟨eq.choices,eq.count⟩
  · obtain ⟨_,hc,rest⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj rest
    exact control hc

end Replay

variable {m : MSSAProg} {s t : MSSAState} {cs : Stream}

/-- A step at which the virtual machine never consults the allocator. -/
theorem Edge.ordinary (step : MSSAStep (machine m) s t)
    (no : ¬ Replay.Queries s.toMSSACore) : Edge m t s := by
  have eq := Replay.same step no
  exact ⟨Nat.le_of_eq eq.count.symm,fun k _ => congrFun eq.choices k,
    fun _ _ => Replay.step step (fun q => (no q).elim)⟩

theorem Edge.commit (step : MSSAStep (machine m) (install s cs) t)
    (prior : Agrees s cs) (copy : t.choices = cs) (count : t.attempts = s.attempts + 1) :
    Edge m t s := by
  refine ⟨by omega,copy.symm ▸ prior,fun f ext => ?_⟩
  exact Replay.step (u := install s cs) (w := t) (cs := f) step fun _ => (ext s.attempts (by omega)).trans (congrFun copy s.attempts)

end LambekX86Proof.Flat.Stitch
