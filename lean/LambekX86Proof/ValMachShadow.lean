import LambekX86Proof.ValMachStack
import LambekX86Proof.ValMachHeap

/-! The scheduler starts from the actual machine state. Pending effects
lead to the source heap, stack and log. The allocation choice cursor is
internal to the machine and is recovered at a control boundary. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

def shadow (s : MSSAState) (r : RawState) (n : Nat) : MSSAState :=
  {s with heap := r.heap, nextAddr := r.nextAddr, stackUsed := r.stackUsed,
          stackSlots := colours r.hwStack, ioLog := r.ioLog, attempts := n}

structure Lag (depth : Nat) (r : RawState) (s : MSSACore) : Prop where
  heap : Extends s.heap r.heap
  levels : depth = r.hwStack.length
  status : s.status = r.status

variable {depth : Nat} {s : MSSAState} {r : RawState} {t : MSSACore}

theorem Storage.lag (h : Storage depth r t) : Lag depth r t :=
  ⟨by rw [h.heap]; exact .refl _,h.levels,h.status⟩

theorem Storage.shadow (h : Storage depth r s.toMSSACore)
    (log : r.ioLog = s.ioLog) : ValMach.shadow s r s.attempts = s := by
  unfold ValMach.shadow
  rw [← h.heap,← h.next,← h.used,← h.slots,log]

theorem Lag.current (h : Lag depth r s.toMSSACore) (n) :
    Storage depth r (shadow s r n).toMSSACore :=
  ⟨rfl,rfl,rfl,h.levels,rfl,h.status⟩

end LambekX86Proof.ValMach
