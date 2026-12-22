import LambekX86Proof.ValMachFresh

/-! Interpretation of an output barrier. The virtual machine state's
log records the source output expected at the end of the schedule. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def withLog (s : MSSAState) (log : List UInt64) := {s with ioLog := log}

theorem emitEvent (a : MSSAMachine) (v : Values) (s : MSSAState) (r k : Nat) :
    Event (model a v) v false ⟨s,k⟩ (.ioEmit r)
      ⟨withLog s (s.ioLog ++ [v r]),k+1⟩ := by
  refine ⟨?_,by intro h; contradiction,rfl⟩
  change Emits _ _ _ _ _
  intro t atT read
  change Inputs _ _ [r] at read
  have act : stepMSSAInstr a t.toMSSACore (.ioEmit r) = some (t.toMSSACore,[v r]) := by
    rw [stepMSSAInstr,read r (.head _)]
    rfl
  refine ⟨_,_,act,?_,⟨(fun _ h => nomatch h),fun _ _ h => h⟩,rfl⟩
  change erase t = erase s at atT
  exact congrArg (fun u => withLog u (u.ioLog ++ [v r])) atT

theorem emitObligation {b : MSSAState} (a : MSSAMachine) (v : Values) (s : MSSAState) (c : Ctx) (r : Nat) :
    Obligation (model a v) v (Within b) c (finish s c) (.ioEmit r)
      (finish (withLog s (s.ioLog ++ [v r])) (c.add (.ioEmit r))) := by
  refine ⟨by intros; contradiction,trivial,by intro h; contradiction,?_⟩
  intro _
  refine ⟨_,⟨emitEvent a v s r c.epoch,(fun h => h),fun _ => rfl⟩,?_⟩
  unfold finish Ctx.add chain marker
  dsimp only [MSSAInstr.defs]
  split
  · exact ⟨markerEvent ..,(fun h => h),fun _ => rfl⟩
  rfl

def emit (r : RawState) (e : Expr) (w : UInt64) :=
  {r with expr := e, ioLog := r.ioLog ++ [w]}

end LambekX86Proof.ValMach
