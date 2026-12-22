import LambekX86Proof.ValMachScratch
import LambekX86Proof.ValMachBatch

/-! Scheduling preserves materialized operands, including private names
for which the source register file offers no equality witness. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s t m : MSSAState} {c d f : Ctx} {r : RawState}
  {x : Verify.Ctx} {low high : Nat} {b : MSSAExpr}

def Retains (c : Ctx) (s t : MSSAState) :=
  ∀ i, c.ready.get i = some () → t.toMSSACore.word i = s.toMSSACore.word i

theorem Retains.refl (c s) : Retains c s s := fun _ _ => rfl

theorem Retains.trans (before : Retains c s t) (after : Retains d t m)
    (keep : ∀ i, c.ready.get i = some () → d.ready.get i = some ()) :
    Retains c s m :=
  fun i hit => (after i (keep i hit)).trans (before i hit)

theorem Retains.available {v} (h : Retains c s t) (av : Available c v s.toMSSACore) :
    Available c v t.toMSSACore := fun i hit => (h i hit).trans (av i hit)

theorem Schedule.keepsFacts {W} {m : Model W} {v w b t e} (sc : Schedule m v c w b d t e) :
    d.facts = c.facts := by
  induction sc with
  | stop => rfl
  | step _ _ _ ih => exact ih

theorem Supply.boundary (h : Supply a s c r x low high)
    (words : ∃ v, WordEnv r v) (lag : Lag c.frames.size r s.toMSSACore)
    (run : s.status = .running) (chk : c.flush s.expr = some (d,b)) :
    ∃ t, ToControl a s t ∧ t.expr = b ∧ t.status = .running ∧ r.ioLog = t.ioLog ∧
      t.loopTarget = s.loopTarget ∧ t.joins = s.joins ∧ t.callStack = s.callStack ∧
      Retains c s t ∧ Storage d.frames.size r t.toMSSACore ∧
      ∀ e, Supply a {t with expr := e} d r x low high := by
  obtain ⟨v,hv⟩ := words
  obtain ⟨w,_,real⟩ := h.realize v hv.scoped
  obtain ⟨num,block⟩ := real.equations
  have sched := block.scan chk
  obtain ⟨t,path,done,runT,atT,av⟩ := sched.boundary rfl run rfl real.available
  have io : r.ioLog = t.ioLog := (congrArg MSSAState.ioLog atT).symm
  have store : Storage d.frames.size r t.toMSSACore :=
    ⟨congrArg (fun u : MSSAState => u.heap) atT,congrArg (fun u : MSSAState => u.nextAddr) atT,
      congrArg (fun u : MSSAState => u.stackUsed) atT,by rw [sched.frames]; exact lag.levels,
      congrArg (fun u : MSSAState => u.stackSlots) atT,runT.trans (run.symm.trans lag.status)⟩
  have loop := congrArg (fun u : MSSAState => u.loopTarget) atT
  have joins := congrArg (fun u : MSSAState => u.joins) atT
  have calls := congrArg (fun u : MSSAState => u.callStack) atT
  refine ⟨t,path,done,runT,io,loop,joins,calls,
    fun i hit => (av i (sched.ready i hit)).trans
    (real.available i hit).symm,store,fun e => ⟨h.fits,h.room,?_⟩⟩
  intro u sc
  obtain ⟨z,fill,old⟩ := h.realize u sc
  obtain ⟨n,before⟩ := old.equations
  have sched' := before.scan chk
  obtain ⟨_,other,_,_,_,ready⟩ := sched'.boundary rfl run rfl old.available
  cases path.unique other
  have st : Storage d.frames.size r ({t with expr := e} : MSSAState).toMSSACore := {store with}
  refine ⟨z,fill,old.tracked.replace sched.keepsFacts sched.frames rfl (.refl _),⟨t.attempts,?_⟩,ready⟩
  rw [st.shadow io]
  exact (sched'.reset before.facts).2.2

end LambekX86Proof.ValMach
