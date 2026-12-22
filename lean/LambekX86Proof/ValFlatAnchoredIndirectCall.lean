import LambekX86Proof.ValFlatAnchoredTailSetup

namespace LambekX86Proof.Flat.StackFault
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {env : Sem.Env} {r : Regs} {cfg : UserConfig} {sp : U64}

/-- In the scalar user configuration the shadow stack is disabled.
Consequently both CALL forms use the same return-address write even
when a relative CALL would have a zero displacement. -/
theorem pushReturnSame (o : Ordinary cfg r) (flag : Bool) (check : Sem Unit) :
    Insn.pushReturn .b64 flag check env r = Insn.pushReturn .b64 true check env r := by
  have off : r.shadowActive = false := by
    rw [Regs.shadowActive,Regs.shadowEnabled,o.enforcement]
    exact congrArg (· && !r.in8086Mode) (Bool.and_false _)
  unfold Insn.pushReturn
  rw [bind_done (show Sem.regs env r = .ret (r,r) from rfl) rfl,
    bind_done (show Sem.regs env r = .ret (r,r) from rfl) rfl]
  simp only [off,Bool.and_false]

theorem indirect (o : Ordinary cfg r) (aligned : sp.toNat % 8 = 0)
    (low : sp.toNat < 2^47) (rsp : r.gpr.get .rsp = sp + 8#64)
    (valid : (r.gpr.get .r11).toNat < 2^47) :
    WriteAt sp ((Instr.branch (.callIndirect .tracked .b64 (.reg (.low .r11)))).dispatch env r) := by
  let d := r.gpr.get .r11 - r.rip
  have addr : r.rip+d = r.gpr.get .r11 := by unfold d; rw [BitVec.add_comm,BitVec.sub_add_cancel]
  have call : WriteAt sp (Insn.callTo .b64 (r.rip+d) (d != 0#64) env r) :=
    StackFault.call o aligned low rsp (by rw [addr]; exact valid)
  rw [addr] at call
  have same : Insn.callTo .b64 (r.gpr.get .r11) (d != 0#64) env r =
      Insn.callTo .b64 (r.gpr.get .r11) true env r := by
    unfold Insn.callTo
    have aux (x y : Sem Unit) (k : Unit → Sem Unit) (eq : x env r = y env r) :
        (x >>= k) env r = (y >>= k) env r := congrArg (fun t => Prog.bind t _) eq
    exact aux _ _ _ (pushReturnSame o _ _)
  rw [same] at call
  exact call.bind

end LambekX86Proof.Flat.StackFault
