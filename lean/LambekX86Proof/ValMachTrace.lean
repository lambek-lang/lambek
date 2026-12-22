import LambekX86Proof.ValMachReplay

/-! Synchronize blocks at individual output events. Neither side has to
execute the same number of instructions between two events. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekProof

variable {m : Machine} {a : MSSAMachine} {r y z : RawState} {s t : MSSAState}
  {R : RawState → MSSAState → Prop} {k : Nat}

inductive Trail (m : Machine) : RawState → RawState → Prop where
  | refl {r : RawState} : Trail m r r
  | cons {r y z : RawState} {c : RawChoice} : Advance m r y c → y.ioLog.length ≤ r.ioLog.length + 1 →
      Trail m y z → Trail m r z

theorem Trail.snoc {c} (path : Trail m r y) (step : Advance m y z c)
    (len : z.ioLog.length ≤ y.ioLog.length + 1) : Trail m r z := by
  induction path with
  | refl => exact .cons step len .refl
  | cons head bound _ ih => exact .cons head bound (ih step len)

theorem Trail.log (path : Trail m r y) : r.ioLog <+: y.ioLog := by
  induction path with
  | refl => exact List.prefix_refl _
  | cons head _ _ ih => exact head.log.trans ih

private theorem one {i : MSSAInstr} {x u out} (step : stepMSSAInstr a x i = some (u,out)) :
    out.length ≤ 1 := by
  unfold stepMSSAInstr at step
  dsimp only at step
  split at step <;> try contradiction
  all_goals
    repeat obtain ⟨_,_,step⟩ := option_bind_some step
    try split at step
    all_goals
      repeat obtain ⟨_,_,step⟩ := option_bind_some step
      cases step <;> simp

theorem outputBound (step : MSSAStep a s t) : t.ioLog.length ≤ s.ioLog.length + 1 := by
  unfold MSSAStep stepMSSA at step
  split at step <;> try contradiction
  obtain ⟨⟨_,out⟩,go,rfl⟩ := Option.map_eq_some_iff.mp step
  change (s.ioLog ++ out).length ≤ s.ioLog.length + 1
  rw [List.length_append]
  apply Nat.add_le_add_left
  unfold MSSACore.transition at go
  split at go
  · obtain ⟨⟨_,_⟩,act,eq⟩ := option_bind_some go
    cases eq
    exact one act
  obtain ⟨_,_,eq⟩ := option_bind_some go
  cases eq
  decide

theorem stepRunning (step : MSSAStep a s t) : s.status = .running := by
  unfold MSSAStep stepMSSA at step
  split at step <;> first | assumption | contradiction

theorem Trail.silent (path : Trail m r y) (io : r.ioLog = s.ioLog)
    (run : s.status = .running) (tail : Replay m a R y s k) : Replay m a R r s k := by
  induction path with
  | refl => exact tail
  | cons head _ rest ih =>
    have back := rest.log
    rw [tail.observed.log,← io] at back
    have eq := head.log.eq_of_length (Nat.le_antisymm head.log.length_le back.length_le)
    exact .source (running head.live run io head.quiet) head (ih (eq.symm.trans io) tail)

private theorem samePrefix {xs ys zs : List UInt64} (h : xs <+: zs) (g : ys <+: zs)
    (eq : xs.length = ys.length) : xs = ys := by
  rw [List.prefix_iff_eq_take.mp h,eq,← List.prefix_iff_eq_take.mp g]

theorem Trail.zip (raw : Trail m r y) (mach : MSSAStar a s t)
    (io : r.ioLog = s.ioLog) (run : t.status = .running)
    (live : y.status = .running) (tail : Replay m a R y t k) :
    ∃ j, Replay m a R r s j := by
  induction mach generalizing r with
  | refl => exact ⟨_,raw.silent io run tail⟩
  | @cons s u t step rest ih =>
    have trace := mssaStep_ioLog_prefix step
    have suffix := mssaStar_ioLog_prefix rest
    have runningS := stepRunning step
    have bump := outputBound step
    by_cases same : s.ioLog = u.ioLog
    · obtain ⟨j,next⟩ := ih raw (io.trans same) run tail
      have obs : Observed r s := by
        cases raw with
        | refl => exact running live runningS io tail.observed.mmio
        | cons head => exact running head.live runningS io head.quiet
      exact ⟨j+1,.target obs step next⟩
    have inc : s.ioLog.length < u.ioLog.length :=
      Nat.lt_of_le_of_ne trace.length_le (fun eq => same (trace.eq_of_length eq))
    rw [← tail.observed.log] at suffix
    have align {x} (path : Trail m x y) (eq : x.ioLog = s.ioLog) :
        ∃ j, Replay m a R x s j := by
      induction path with
      | refl =>
        have le := suffix.length_le
        rw [eq] at le
        omega
      | @cons x z y c head bound restRaw more =>
        have obs := running head.live runningS eq head.quiet
        by_cases eq' : x.ioLog = z.ioLog
        · obtain ⟨j,p⟩ := more live ih raw tail suffix (eq'.symm.trans eq)
          exact ⟨j,.source obs head p⟩
        have lt := Nat.lt_of_le_of_ne head.log.length_le (fun e => eq' (head.log.eq_of_length e))
        rw [eq] at lt bound
        have matchLog := samePrefix restRaw.log suffix (by omega)
        obtain ⟨_,next⟩ := ih restRaw matchLog run tail
        exact ⟨0,.sync obs head step next⟩
    exact align raw io

end LambekX86Proof.ValMach
