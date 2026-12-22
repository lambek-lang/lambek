import LambekX86Proof.ValFlatAnchoredBuffer

namespace LambekX86Proof.Flat.Stitch.Output
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP StackFault

variable {view : ElfView} {imgBase off n first top : Nat} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface} {sp ptr : U64} {Q : Post} {initial : V} {tail : List Byte}

theorem pushByte (ready : ReadyHost e h A launch W) {src : RegImm .b8}
    (ins : At view off n (.move (.mov .b8 (.mem (addr .rsi 0) src))))
    (rip : a.rip = pc view imgBase off) (dst : a.gpr.get .rsi = ptr - 1#64)
    (buf : Buffer view imgBase f first top initial v sp ptr tail) (space : tail.length < 32)
    {digit : Byte} (val : WpEnv.operand a.gpr src = digit)
    (dies : goal.post initial.trace (.killed SIGSEGV))
    (k : ∀ w, Buffer view imgBase f first top initial w sp (ptr - 1#64) (digit :: tail) →
      LinuxBlock h.config f W goal Q {a with rip := pc view imgBase (off + n)} w) :
    LinuxBlock h.config f W goal Q a v := by
  let j := (ptr - 1#64).toNat
  have room := buf.stack
  have low := Nat.le_trans buf.fits buf.reservation.pages.low
  have finish := buf.finish
  have succ : j + 1 = ptr.toNat := by
    have pos : 1 ≤ ptr.toNat := by omega
    change (ptr - 1#64).toNat + 1 = ptr.toNat
    simp only [Bits.toNat, BitVec.toNat_sub, BitVec.toNat_ofNat] at pos ⊢
    omega
  have start : sp.toNat - 32 ≤ j := by omega
  have endp : j+1 ≤ top := Nat.le_trans (by omega) buf.fits
  have whereAt : WpEnv.scalarAddr {a with rip := pc view imgBase (off+n)}
      (.regs (some .rsi) none) 0 = ptr - 1#64 := by
    rw [WpEnv.scalarAddr_base]; exact (BitVec.add_zero _).trans dst
  have small : j < 2 ^ 47 := by unfold taskSize pageBytes at low; omega
  have mapped : ∀ u, Buffer view imgBase f first top initial u sp ptr tail →
      u.kernel.stack.low * pageBytes ≤ j →
      Step h.config f W goal a u (LinuxBlock h.config f W goal Q) := by
    intro u old bound
    have apart := old.reservation.pages.apart
    obtain ⟨_,read,write⟩ := old.reservation.pages.mapped j bound endp
    refine .compute (ins.fetch old.code rip ready rfl) fun _ _ _ plain restart =>
      .storeMem plain restart (.inl rfl) whereAt small .b8 src (Nat.mod_one _) write rfl (k _ ?_)
    have one : (WpEnv.operand a.gpr src).toBytes = [digit] := by
      rw [val]
      simp [Bits.toBytes, Bits.lane, Bits.slice, Bits.zext, List.range_succ]
    change Buffer _ _ _ _ _ _ {u with mem := u.kernel.space.store u.mem j (WpEnv.operand a.gpr src).toBytes} _ _ _
    rw [one]
    refine ⟨⟨old.code.text.store_outside apart (.inl (Nat.le_trans old.below start)),
      old.code.low⟩, old.below, room, old.fits, ?_, ?_,
      old.path.put start (by omega) apart digit,old.reservation.bytes _ _,bound⟩
    · rw [List.length_cons]; change j + _ = _; omega
    · have head := read.store (bytes := [digit]) write apart (Nat.le_refl _)
      have rest := old.data.store_outside (more := [digit]) apart (.inr (Nat.le_of_eq succ))
      exact PointsTo.append (bytes := [digit]) head (succ.symm ▸ rest)
  by_cases miss : j < v.kernel.stack.low * pageBytes
  · have step := FirstWrite.advance (sp := ptr-1#64) (w := .b8) buf.reservation start endp miss
      (buf.path.trace.symm ▸ dies) (ins.fetch buf.code rip ready rfl) (.inl rfl) whereAt
      (fun y grew => mapped y (buf.grow grew) (by
        rw [grew.same.2.2.2]; exact Nat.div_mul_le_self j pageBytes))
    exact .step (step.thenBlock fun _ _ h => h) fun _ _ h => h
  exact .step (.ofStep (mapped _ buf (Nat.le_of_not_gt miss))) fun _ _ h => h

end LambekX86Proof.Flat.Stitch.Output
