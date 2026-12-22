import LambekX86Proof.ValMachSlot

/-! A function address can move within an epoch or be omitted. Its value
is determined by the code map installed at entry. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {v : Values} {s : MSSAState} {r : RawState} {a : MSSAMachine} {c : Ctx}
  {d fn n : Nat}

theorem LocalOp.code (mapEq : r.heap.codeAddrs = s.heap.codeAddrs) (get : s.heap.codeAddrs.lookup fn = some n)
    (eq : v d = UInt64.ofNat n) : LocalOp a s c r v (.fnAddr fn d) := by
  refine ⟨(fun tr facts => tr.regular facts trivial (by intro _ _ he; cases he) (by intro _ _ _ _ he; cases he)),?_⟩
  intro num
  have event (w : World) (ok : Within s w) :
      Event (model a v) v false w (.fnAddr fn d) w := by
    refine ⟨?_,fun _ => rfl,rfl⟩
    apply emitsWord (d := d) rfl
    intro u same _
    have map : u.heap.codeAddrs = w.state.heap.codeAddrs :=
      by have h := congrArg (fun t : MSSAState => t.heap.codeAddrs) same; exact h
    rw [stepMSSAInstr,map,ok.1,get,eq]
    rfl
  have epoch := quietEpoch c (.fnAddr fn d) rfl
  refine ⟨?_,trivial,?_,?_⟩
  · intro j hd
    cases hd
    refine ⟨?_,by intros; contradiction,by intros; contradiction,by intros; contradiction⟩
    intro _ h; cases h; rfl
  · intro delayed
    refine ⟨?_,fun w ok _ _ => event w ok⟩
    have no : chain c (.fnAddr fn d) = false := by
      simp only [delay,Bool.and_eq_true] at delayed
      simpa using delayed.1.2
    rw [finish,epoch,no]
    rfl
  · intro now
    refine ⟨_,⟨event (finish (shadow s r num) c) ⟨mapEq,rfl⟩,(fun h => h),fun _ => rfl⟩,?_⟩
    have yes : chain c (.fnAddr fn d) = true := by
      simpa [delay,MSSAInstr.defs,MSSAInstr.pureRemovable] using now
    rw [ite_eq_left yes]
    rw [finish,finish,epoch,yes]
    exact ⟨markerEvent ..,(fun h => h),fun _ => rfl⟩

end LambekX86Proof.ValMach
