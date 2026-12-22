import LambekX86Proof.ValMachBatch

/-! Address formation is movable inside an epoch. Its result uses live
stack colours and the immutable block addresses at the definition. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {v : Values} {s : MSSAState} {r : RawState} {a : MSSAMachine} {c : Ctx}
  {d id l : Nat} {mode : AddrMode} {w : UInt64}

def Resolves (v : Values) (r : RawState) (mode : AddrMode) (w : UInt64) : Prop :=
  ∀ t : MSSACore, t.stackSlots = colours r.hwStack →
    t.heap.staticLocs = r.heap.staticLocs →
    (∀ l, mssaBits t.heap (.ptr l 0) = mssaBits r.heap (.ptr l 0)) →
    Inputs v t mode.regs → evalAddr t mode = some w

theorem LocalOp.lea
    (shape : ShapeAt v r.heap (v d) (c.fact (.leaAddr mode d)))
    (resolved : Resolves v r mode (v d)) :
    LocalOp a s c r v (.leaAddr mode d) := by
  constructor
  · intro tr _
    apply tr.add
    intro j hd
    cases hd
    exact shape
  intro num
  have event (z : World) (ok : z.view = (finish (shadow s r num) c).view) :
      Event (model a v) v false z (.leaAddr mode d) z := by
    refine ⟨?_,fun _ => rfl,rfl⟩
    apply emitsWord (d := d) rfl
    intro u same inputs
    have slots : u.stackSlots = z.state.stackSlots := by
      have h := congrArg (fun t : MSSAState => t.stackSlots) same
      exact h
    have heap : u.heap = z.state.heap := by
      have h := congrArg (fun t : MSSAState => t.heap) same
      exact h
    obtain ⟨stack,static,bases⟩ := And.imp_right Prod.mk.inj (Prod.mk.inj ok)
    have addr := resolved u.toMSSACore (slots.trans stack)
      (by rw [heap]; exact static) (fun k => by rw [heap]; exact congrFun bases k)
      (fun j mem => inputs j (List.mem_append_left _ mem))
    rw [stepMSSAInstr,addr]
    rfl
  have epoch := quietEpoch c (.leaAddr mode d) rfl
  refine ⟨?_,trivial,?_,?_⟩
  · intro j hd
    cases hd
    refine ⟨?_,(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),(by intros; rename_i h; cases h)⟩
    intro _ h; cases h; rfl
  · intro delayed
    refine ⟨?_,fun z _ _ same => event z same⟩
    have no : chain c (.leaAddr mode d) = false := by
      simp only [delay,Bool.and_eq_true] at delayed
      simpa using delayed.1.2
    rw [finish,epoch,no]
    rfl
  · intro now
    refine ⟨_,⟨event (finish (shadow s r num) c) rfl,(fun h => h),fun _ => rfl⟩,?_⟩
    have yes : chain c (.leaAddr mode d) = true := by
      simpa [delay,MSSAInstr.defs,MSSAInstr.pureRemovable] using now
    rw [ite_eq_left yes,finish,finish,epoch,yes]
    exact ⟨markerEvent ..,(fun h => h),fun _ => rfl⟩

theorem LocalOp.static (loc : r.heap.staticLocs.lookup id = some l)
    (bits : mssaBits r.heap (.ptr l 0) = some w) (dst : v d = w) :
    LocalOp a s c r v (.leaAddr (.ripStatic id 0) d) := by
  apply LocalOp.lea
  · change ShapeAt _ _ _ (.leaAddr (.ripStatic id 0) d)
    refine ⟨(by intros; rename_i h; cases h),(by intros; rename_i h; cases h),?_,(by intros; rename_i h; cases h),(by intros; rename_i h; cases h)⟩
    intro _ _ _ eq
    cases eq
    exact ⟨l,w,loc,bits,by rw [dst,show mssaImm 0 = 0 from rfl,UInt64.add_zero]⟩
  intro t _ statics bases _
  rw [evalAddr,statics,loc]
  simp only [Option.bind_eq_bind,Option.bind_some,bases,bits,show mssaImm 0 = 0 from rfl,
    UInt64.add_zero,dst]
  rfl

end LambekX86Proof.ValMach
