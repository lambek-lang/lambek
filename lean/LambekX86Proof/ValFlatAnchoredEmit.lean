import LambekX86Proof.ValFlatAnchoredOutputByte

/-! Decimal formatting from RuntimeIo, with Linux retry continuations
for each store and the stronger postcondition of the write loop. -/
namespace LambekX86Proof.Flat.Stitch.Output
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP StackFault

variable {view : ElfView} {imgBase n first top : Nat} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface} {sp ptr target : U64} {Q : Post} {initial : V} {tail : List Byte}
private theorem liftBlock (h : Block cfg f W goal (LinuxBlock cfg f W goal Q) a v) :
    LinuxBlock cfg f W goal Q a v := (LinuxBlock.ofBlock h).seq fun _ _ tail => tail


private theorem digitValue (n : Nat) :
    Bits.zext 8 (WpEnv.writeback .b8 (Bits.ofNat 64 (n%10))
      (Bits.zext 8 (Bits.ofNat 64 (n%10)) + 48#8)) = Bits.ofNat 8 (48 + n%10) := by
  have cases : n%10 = 0 ∨ n%10 = 1 ∨ n%10 = 2 ∨ n%10 = 3 ∨ n%10 = 4 ∨ n%10 = 5 ∨
      n%10 = 6 ∨ n%10 = 7 ∨ n%10 = 8 ∨ n%10 = 9 := by omega
  rcases cases with c|c|c|c|c|c|c|c|c|c <;> rw [c] <;> rfl

private theorem digits (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 467 (ioEmit.drop 5) = true)
    (rip : a.rip = pc view imgBase 467) (rsp : a.gpr.get .rsp = sp - 32#64)
    (rcx : a.gpr.get .rcx = 10#64) (rsi : a.gpr.get .rsi = ptr)
    (rax : a.gpr.get .rax = Bits.ofNat 64 n) (small : n < 2 ^ 64)
    (buf : Buffer view imgBase f first top initial v sp ptr tail)
    (dies : goal.post initial.trace (.killed SIGSEGV))
    (fuel : Nat) (space : tail.length + fuel < 32) (fits : n < 10^(fuel+1))
    (k : ∀ (b : IntRegs) w p, b.rip = pc view imgBase 485 → b.gpr.get .rsp = sp - 32#64 →
      b.gpr.get .rsi = p → Buffer view imgBase f first top initial w sp p (decimalInto n tail) →
      (decimalInto n tail) ≠ [] → PreservesCallee a b → LinuxBlock h.config f W goal Q b w) :
    LinuxBlock h.config f W goal Q a v := by
  induction n using Nat.strongRecOn generalizing a ptr v tail fuel with
  | ind n ih =>
    obtain ⟨clearAt, more⟩ := checkScript_cons.mp bytes
    obtain ⟨divide, more⟩ := checkScript_cons.mp more
    obtain ⟨ascii, more⟩ := checkScript_cons.mp more
    obtain ⟨dec, more⟩ := checkScript_cons.mp more
    obtain ⟨store, more⟩ := checkScript_cons.mp more
    obtain ⟨test, more⟩ := checkScript_cons.mp more
    obtain ⟨again, more⟩ := checkScript_cons.mp more
    have wide : (0#64 ++ a.gpr.get .rax).toNat = n := by
      rw [rax]; simp [Bits.ofNat, Nat.mod_eq_of_lt small]
    have low : (pc view imgBase 485 + -18#64).toNat < 2^47 := by
      rw [show pc view imgBase 485 + -18#64 = _ from pc_back view imgBase 467 18]
      exact At.low (n := 1) clearAt buf.code
    have short : n / 10 < 2 ^ 64 := by omega
    refine .sets (clearAt.fetch buf.code rip ready rfl) .xor32 fun _ =>
      .compute (divide.fetch buf.code rfl ready rfl) fun _ _ _ _ _ =>
      .divWide (n := n) wide rcx (by decide) short fun _ =>
      .sets (ascii.fetch buf.code rfl ready rfl) (.aluScalar .add .b8 .rdx (.imm 48)) fun _ =>
      .compute (dec.fetch buf.code rfl ready rfl) fun _ _ _ _ _ =>
      .unary .dec .b64 .rsi (pushByte ready store rfl (congrArg (· - 1#64) rsi)
        buf (by omega) (digitValue n) dies fun w next => ?_)
    refine .compute (test.fetch next.code rfl ready rfl) fun _ _ _ _ _ =>
      .test .b64 .rax (.reg (.low .rax)) fun flags z _ _ _ => ?_
    let q := Bits.ofNat 64 (n/10)
    change flags.zf = (q &&& q == 0#64) at z
    rw [BitVec.and_self] at z
    have zero : q = 0#64 ↔ n < 10 := by
      simp only [q, Bits.ofNat, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
      omega
    refine .compute (again.fetch next.code rfl ready rfl) fun _ _ _ _ _ =>
      .jccOf (congrArg Bool.not z) low (fun more => ?_) (fun done => ?_)
    · have large : ¬ n < 10 := mt zero.mpr (by simpa using more)
      rw [decimalInto, ite_eq_right large] at k
      cases fuel with
      | zero => exact False.elim (large fits)
      | succ fuel =>
        rw [Nat.pow_succ] at fits
        exact ih (n/10) (by omega) (pc_back view imgBase 467 18) rsp rcx
          (congrArg (· - 1#64) rsi) rfl short next fuel (by simp; omega) (by omega)
          fun b w p r s l buf ne kept => k b w p r s l buf ne (.trans
            (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) kept)
    · have last : n < 10 := zero.mp (by simpa using done)
      rw [decimalInto, ite_eq_left last] at k
      exact k _ w _ rfl rsp (congrArg (· - 1#64) rsi) next (List.cons_ne_nil _ _)
        (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)

/-- `rt_io_emit` writes exactly the decimal representation and a newline.
The 32-byte local buffer is below the return address. -/
theorem emit (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 447 ioEmit = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 447) (rsp : a.gpr.get .rsp = sp)
    (slot : ReturnSlot f v sp target) (x : UInt64) (arg : a.gpr.get .rdi = x.toBitVec)
    (fits : sp.toNat ≤ top) (stack : 32 ≤ sp.toNat)
    (pages : StackPages f v first top) (mapped : v.kernel.stack.low * pageBytes ≤ sp.toNat)
    (guarded : StackGuard v) (dies : goal.post v.trace (.killed SIGSEGV))
    (below : imgBase + view.baseVaddr + view.textBytes.length ≤ sp.toNat - 32)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ (b : IntRegs) (y : V), b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      Code view imgBase f y → Above f v y sp.toNat →
      PreservesCallee a b → (∃ u, Writes f first sp v u ∧ Sent f u y ∧
        y.mem = u.mem ∧ Reservation f u first top (sp.toNat-32) ∧
        u.kernel.stack.low*pageBytes ≤ sp.toNat) → (∃ tr, soloTraceOk tr = true ∧ y.trace = v.trace ++ tr) →
      output 1#64 y.trace = output 1#64 v.trace ++ formatU64Decimal x → LinuxBlock h.config f W goal Q b y) :
    LinuxBlock h.config f W goal Q a v := by
  obtain ⟨reserve, more⟩ := checkScript_cons.mp bytes
  obtain ⟨lea, more⟩ := checkScript_cons.mp more
  obtain ⟨newline, more⟩ := checkScript_cons.mp more
  obtain ⟨mov, more⟩ := checkScript_cons.mp more
  obtain ⟨ten, more⟩ := checkScript_cons.mp more
  have low := Nat.le_trans fits pages.low
  have res : Reservation f v first top (sp.toNat-32) := by
    by_cases ok : v.kernel.stack.low * pageBytes ≤ sp.toNat-32
    · exact .mapped pages ok
    exact ⟨pages,.inr ⟨Nat.lt_of_not_ge ok,by unfold pageBytes at *; omega,guarded.guardPage⟩⟩
  have empty : Buffer view imgBase f first top v v sp sp [] :=
    ⟨code,below,stack,fits,rfl,.nil,.refl,res,mapped⟩
  have dst : a.gpr.get .rsp - 32#64 + 31#64 = sp - 1#64 := by
    rw [rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have val : a.gpr.get .rdi = Bits.ofNat 64 x.toNat := arg.trans
    (BitVec.ofNat_toNat 64 x.toBitVec).symm
  refine .compute (reserve.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .subRsp 32 (.compute (lea.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .leaBase (pushByte ready newline rfl dst empty (by decide) (digit := 10#8) rfl dies fun w first =>
    .compute (mov.fetch first.code rfl ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rax (.reg (.low .rdi)) (.sets (ten.fetch first.code rfl ready rfl)
    .movImm32 fun _ => digits ready more rfl (congrArg (· - 32#64) rsp) rfl dst val
    x.toBitVec.isLt first dies 19 (by decide) (Nat.lt_trans x.toBitVec.isLt (by decide))
    fun b y ptr here stackAt p buf nonempty digitsRegs => ?_)))
  have ab : PreservesCallee a b := .trans
    (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) digitsRegs
  have tail : checkScript view 485 (ioEmit.drop 12) = true :=
    (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp
      (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp more).2).2).2).2).2).2).2
  obtain ⟨top, tail⟩ := checkScript_cons.mp tail
  obtain ⟨sub, tail⟩ := checkScript_cons.mp tail
  obtain ⟨one, tail⟩ := checkScript_cons.mp tail
  have endp := buf.finish
  have count : (sp - ptr).toNat = (decimalInto x.toNat [10#8]).length := by
    have le : ptr.toNat ≤ sp.toNat := by omega
    change BitVec.toNat (sp - ptr) = _
    rw [BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using le)]
    unfold Bits.toNat at endp
    omega
  have diff : b.gpr.get .rsp + 32#64 - b.gpr.get .rsi = sp - ptr := by
    rw [p, stackAt, BitVec.sub_add_cancel]
  have saved : ReturnSlot f y sp target := { slot with held := buf.path.frame (Nat.le_refl _) slot.held }
  refine .compute (top.fetch buf.code here ready rfl) fun _ _ _ _ _ =>
    .leaBase (.sets (sub.fetch buf.code rfl ready rfl)
      (.aluScalar .sub .b64 .rdx (.reg (.low .rsi))) fun _ =>
    .sets (one.fetch buf.code rfl ready rfl) .movImm32 fun _ =>
    liftBlock (sendLoop ready tail buf.code rfl stackAt saved rfl p diff buf.data count
      (count.symm ▸ List.length_pos_iff.mpr nonempty) (by rw [count, endp]; exact low) ?_ ?_))
  · rw [buf.path.trace]; exact permit
  · intro c z retAt rspAt loopRegs same mem tr out
    rw [buf.path.trace] at tr out
    refine k c z retAt rspAt ⟨?_, buf.code.low⟩ ?_
      (ab.trans (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) loopRegs))
      ⟨y,buf.path,same,mem,buf.reservation,Nat.le_trans buf.mapped (by omega)⟩ tr out
    · rw [same.space, mem]; exact buf.code.text
    · intro kind la bs lo held
      rw [same.space, mem]; exact buf.path.frame lo held

end LambekX86Proof.Flat.Stitch.Output
