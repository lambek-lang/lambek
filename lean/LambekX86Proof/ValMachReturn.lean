import LambekX86Proof.ValMachTrace

/-! Replay a completed block ending in the return to the external caller. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekProof
open LambekBackend.ValMach (checkExpr Ctx)

variable {m : Machine} {a : MSSAMachine} {R : RawState → MSSAState → Prop}
  {r : RawState} {s t : MSSAState} {k : Nat}

theorem Replay.prepend (path : MSSAStar a s t) (io : r.ioLog = s.ioLog)
    (raw : r.status = .running) (tail : Replay m a R r t k) :
    ∃ j, Replay m a R r s j := by
  induction path with
  | refl => exact ⟨_,tail⟩
  | @cons s u t step rest ih =>
    have run : s.status = .running := by
      unfold MSSAStep stepMSSA at step
      split at step <;> first | assumption | contradiction
    have le := mssaStep_ioLog_prefix step
    have back := mssaStar_ioLog_prefix rest
    rw [← tail.observed.log,io] at back
    have eq := le.eq_of_length (Nat.le_antisymm le.length_le back.length_le)
    obtain ⟨j,p⟩ := ih (io.trans eq) tail
    exact ⟨j+1,.target (running raw run io tail.observed.mmio) step p⟩

theorem topReturn {p : Prog} {types : RawProgTypes} {limit c xs cs witnesses v} {abi : CallABI}
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (regs : Available c v t.toMSSACore)
    (storage : Storage c.frames.size r t.toMSSACore)
    (empty : c.frames.size = 0)
    (rawFrames : r.callStack = []) (machineFrames : t.callStack = [])
    (ready : c.available (c.live xs) = true) (rep : Represents c v r xs)
    (rpc : r.expr = .ret xs cs witnesses) (pc : t.expr = .ret (c.live xs) abi)
    (ty : types.get r.funcId = some c.ft) (width : p.wordWidth = .w64)
    (closed : p.hasExtern = false) (safe : Safe p types r)
    (run : t.status = .running) (io : r.ioLog = t.ioLog)
    (mmio : r.mmioLog = []) (noEvents : t.mmioLog = []) :
    Replay (source p types limit) a R r t 0 := by
  have raw := storage.status.symm.trans run
  have ok : Placement p r {} := by unfold Placement; rw [rpc]; trivial
  obtain ⟨y,step,_⟩ := safe.step closed raw limit ok
  have orig := step
  rw [RawMachine.transition,rpc,ty] at step
  dsimp only [Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨vs,get,back⟩ := option_bind_some step
  obtain ⟨endRaw,go,result⟩ := resume storage empty rawFrames machineFrames regs ready rep get
  rw [width,endRaw] at back
  cases back
  let ws := (c.live xs).map v
  let u : MSSAState := ⟨halted t.toMSSACore ws,t.ioLog,t.mmioLog⟩
  have act : MSSAStep a t u := by
    simp only [MSSAStep,stepMSSA,run,MSSACore.transition,pc,MSSACore.control,go,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,List.append_nil]
    rfl
  have stopped : u.status ≠ .running := by intro h; cases h
  have obs : Observed {r with status := .halted vs} u := by
    refine ⟨(by intro h; cases h),mmio,io,fun h => False.elim (stopped h),?_⟩
    intro o done
    rw [result]
    change some (.halted (ws.map RawVal.word) t.ioLog t.mmioLog) = some o at done
    rw [io,mmio,← noEvents]
    exact done
  exact .edge (running raw run io mmio) (c := {}) ⟨raw,orig,mmio,List.prefix_refl _⟩
    act (terminal _ _ obs stopped)

theorem Schedule.context {W : Type} {model : Model W} {v c w b d z e}
    (sc : Schedule model v c w b d z e) :
    d.ft = c.ft ∧ d.runtime = c.runtime ∧ d.reg = c.reg := by
  induction sc with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | step _ _ _ ih => exact ih

end LambekX86Proof.ValMach
