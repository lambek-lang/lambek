import LambekX86Proof.EndToEndBenchDataSmall

namespace LambekX86Proof.EndToEndBench
open LambekSpec RawMachine

-- The fragment used by fib has neither calls nor stack allocations.
-- A loop back edge can only resume a body from the same fragment.
private inductive Free : Expr → Prop where
  | pure : Free e → Free (.step (.pure op args d) e)
  | emit : Free e → Free (.step (.effect (.ioEmit r k)) e)
  | loop : Free e → Free (.loop args caps w vs cs q e)
  | again : Free (.contLoop args caps w)
  | branch : Free a → Free b → Free (.branch (.brNz r d) [a,b])
  | done : Free (.ret vs cs w)

private def Inv (s : RawState) :=
  Free s.expr ∧ s.callStack = [] ∧
  ∀ t, s.loopTarget = some t → Free t.2

private theorem jumpInv {s : RawState} {target : List VReg × Expr} {rs u}
    (calls : s.callStack = []) (loops : ∀ t, s.loopTarget = some t → Free t.2)
    (body : Free target.2) (ok : jump s target rs = some u) :
    Inv u ∧ u.status = s.status := by
  simp only [jump, RawMachine.bind, Option.bind_eq_bind,Option.bind_eq_some_iff, Option.pure_def] at ok
  obtain ⟨_,_,_,_,eq⟩ := ok
  cases eq
  exact ⟨⟨body,calls,loops⟩,rfl⟩

private theorem stepInv {p rt lim c s u}
    (inv : Inv s) (live : s.status = .running)
    (ok : stepRaw p rt zeroMmio noRawExtern lim c s = .ok u) :
    u.status ≠ .trapped ∧ (u.status = .running → Inv u) := by
  obtain ⟨body,calls,loops⟩ := inv
  rw [stepRaw,live] at ok
  cases go : transition p rt zeroMmio noRawExtern lim c s with
  | none => rw [go] at ok; contradiction
  | some y =>
    rw [go] at ok
    cases ok
    unfold transition at go
    cases get : rt.get s.funcId with
    | none => rw [get] at go; contradiction
    | some t =>
      rw [get] at go
      generalize pc : s.expr = e at body go
      cases body with
      | pure tail =>
        simp only [Option.bind_some, Option.bind_eq_bind,Option.bind_eq_some_iff, Option.map_eq_some_iff,
          Option.pure_def, Option.some.injEq] at go
        obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := go
        exact ⟨by simp [put,live], fun _ => ⟨tail,calls,loops⟩⟩
      | emit tail =>
        simp only [Option.bind_some,effect,Option.bind_eq_bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq] at go
        obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := go
        exact ⟨by simp [live], fun _ => ⟨tail,calls,loops⟩⟩
      | loop body =>
        simp only [Option.bind_eq_bind,Option.bind_some] at go
        obtain ⟨next,st⟩ := jumpInv (s := {s with loopTarget := some (_,_)}) calls
          (by intro t h; cases h; exact body) body go
        exact ⟨by rw [st]; simp [live], fun _ => next⟩
      | again =>
        simp only [Option.bind_some, Option.bind_eq_bind,Option.bind_eq_some_iff] at go
        obtain ⟨t,found,j⟩ := go
        obtain ⟨next,st⟩ := jumpInv calls loops (loops t found) j
        exact ⟨by rw [st,live]; decide,fun _ => next⟩
      | done =>
        simp only [Option.bind_some, resume, calls, Option.bind_eq_bind,Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at go
        obtain ⟨_,_,_,_,rfl⟩ := go
        exact ⟨by simp, by simp⟩
      | branch a b =>
        simp only [Option.bind_some, Option.bind_eq_bind,Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at go
        obtain ⟨⟨i,z⟩,narrowed,e,chosen,rfl⟩ := go
        have same : z.status = s.status ∧ z.callStack = s.callStack ∧ z.loopTarget = s.loopTarget := by
          simp only [narrow,Option.bind_eq_bind,Option.bind_eq_some_iff] at narrowed
          obtain ⟨_,_,_,_,hit⟩ := narrowed
          split at hit <;> try contradiction
          all_goals unfold binary at hit; split at hit <;> cases hit <;> exact ⟨rfl,rfl,rfl⟩
        have arm : Free e := by
          match i with
          | 0 => cases chosen; exact a
          | 1 => cases chosen; exact b
          | _+2 => contradiction
        exact ⟨by simp [same.1,live], fun _ =>
          ⟨arm,same.2.1.trans calls,fun t h => loops t (same.2.2.symm.trans h)⟩⟩

private theorem runInv {p rt lim s} (cs) (inv : Inv s)
    (live : (runRaw p rt zeroMmio noRawExtern lim cs s).status = .running) :
    Inv (runRaw p rt zeroMmio noRawExtern lim cs s) := by
  induction cs generalizing s with
  | nil => exact inv
  | cons c cs ih =>
    rw [runRaw] at live ⊢
    split
    case h_2 => exact inv
    rename_i hs
    rw [hs] at live
    dsimp only at live
    split
    case h_2 => exact inv
    rename_i u step
    rw [step] at live
    dsimp only at live
    apply ih _ live
    apply (stepInv inv hs step).2
    cases cs with
    | nil => exact live
    | cons =>
      rw [runRaw] at live
      by_cases run : u.status = .running
      · exact run
      split at live <;> contradiction

theorem fibSafe : RawNoOverflow fib := by
  apply RawNoOverflow.of_raw
  intro rt r start cs c y
  obtain ⟨_,_,_,code,addr,_,init⟩ := start
  have inv : Inv r := by
    simp only [initRawState,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at init
    obtain ⟨_,_,f,get,_,_,_,_,rfl⟩ := init
    have lookup : fib.lookupFunc? fib.main = some (fib.funcs.head (by decide)) := by decide +kernel
    rw [lookup] at get
    cases get
    refine ⟨?_,rfl,by simp⟩
    exact .pure (.pure (.pure (.loop (.branch (.branch (.pure (.pure .again)) .again) (.emit .done)))))
  intro x running step trap
  exact False.elim ((stepInv (runInv cs inv running) running step).1 trap)

end LambekX86Proof.EndToEndBench
