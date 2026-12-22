import LambekX86Proof.ValFlatAnchoredUnmap
import LambekX86Proof.RuntimeExitFree

/-! The free-cell stub of RuntimeExitFree with the exact pending queue. -/
namespace LambekX86Proof.Flat.Stitch.Memory
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}
variable {sp target ptr base len : U64} {Q : Post} {y : V}

private theorem doUnmap (ready : ReadyHost e h A launch W)
    (ins : At view 444 2 (.far .syscall)) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 444) (nr : a.gpr.get .rax = 11#64)
    (addr : a.gpr.get .rdi = base) (size : a.gpr.get .rsi = len)
    (hdr : Header f v ptr base len) (heap : HeapReady v)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 .munmap v)
    (k : ∀ b y result, Returns a (pc view imgBase 446) result b → PreservesCallee a b → MemoryPost 0 v y → y.kernel.pending = v.kernel.pending →
      (Released v y base len result ∨ Refused 0 .munmap v y result) →
      Block h.config f W goal Q b y) : Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ t => t)
  intro σ p x after
  refine .call (ins.fetch code rip ready rfl) fun u rcx r11 plain idle entry => ?_
  have regs : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have anyHost : ReadyHost e h .any launch W := { ready with allocator := validAllocator_any }
  refine Memory.munmap_wp anyHost idle heap.toQuiet filter (regs ▸ nr) (regs ▸ addr) (regs ▸ size)
    hdr.nonzero hdr.positive hdr.aligned hdr.inside hdr.spare permit ?_
  exact fun result y post pending out => Program.back plain post.plain entry fun b back =>
    after b y (k b y result back (.back back) post pending out)

theorem rt_free_cell (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 426 freeCell = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 426) (rsp : a.gpr.get .rsp = sp)
    (slot : ReturnSlot f v sp target) (arg : a.gpr.get .rdi = ptr)
    (heap : HeapReady v) (filter : (v.kernel.task 0).seccomp = launch.seccomp)
    (permit : Notices goal 0 .munmap v)
    (valid : ptr ≠ 0#64 → Header f v ptr base len ∧
      RuntimeWP.Outside base len (imgBase + view.baseVaddr) view.textBytes.length ∧
      RuntimeWP.Outside base len sp.toNat target.toBytes.length)
    (null : ∀ b : IntRegs, ptr = 0#64 → b.rip = target → b.gpr.get .rsp = sp + 8#64 → PreservesCallee a b → Q b v)
    (freed : ∀ (b : IntRegs) y result, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = result → PreservesCallee a b → MemoryPost 0 v y → y.kernel.pending = v.kernel.pending → HeapReady y →
      (Released v y base len result ∨ Refused 0 .munmap v y result) → Q b y) :
    Block h.config f W goal Q a v := by
  obtain ⟨test, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨jump, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨size, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨baseAt, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨number, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨enter, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨leave, _⟩ := checkScript_cons.mp bytes
  refine .compute (test.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .test .b64 .rdi (.reg (.low .rdi)) fun flags z _ _ _ => ?_
  change flags.zf = (a.gpr.get .rdi &&& a.gpr.get .rdi == 0#64) at z
  rw [BitVec.and_self, arg] at z
  have dest : pc view imgBase 431 + 15#64 = pc view imgBase 446 := pc_add view imgBase 431 15
  have low : (pc view imgBase 431 + 15#64).toNat < 2 ^ 47 := by
    rw [dest]
    exact At.low (n := 0) leave code
  refine .compute (jump.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf z low (fun eq => ?_) (fun ne => ?_)
  · exact doRetCallee ready leave code dest rsp slot (null _ (beq_iff_eq.mp eq) rfl rfl)
  obtain ⟨hdr, text, stack⟩ := valid (beq_eq_false_iff_ne.mp ne)
  refine .compute (size.fetch code rfl ready rfl) fun _ _ _ plain restart =>
    .loadMem plain restart (.inl rfl) ?_ hdr.sizeLow .b64 hdr.sizeAlign hdr.size ?_
  · rw [WpEnv.scalarAddr_base]
    exact congrArg (· + -8#64) arg
  refine .compute (baseAt.fetch code rfl ready rfl) fun _ _ _ plain restart =>
    .loadMem plain restart (.inl rfl) ?_ hdr.addrLow .b64 hdr.addrAlign hdr.addr ?_
  · rw [WpEnv.scalarAddr_base]
    exact congrArg (· + -16#64) arg
  refine .sets (number.fetch code rfl ready rfl) .movImm32 fun _ =>
    doUnmap ready enter code rfl rfl rfl rfl hdr heap filter permit fun b y result back keptRegs post pending out => ?_
  have kept : Code view imgBase f y := ⟨unmapFrame post out code.text text, code.low⟩
  have saved : ReturnSlot f y sp target := { slot with held := unmapFrame post out slot.held stack }
  exact doRetCallee ready leave kept back.rip (back.kept rsp rfl) saved
    fun retRegs => freed _ _ result rfl rfl back.rax
      ((PreservesCallee.trans (a := a) (by
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) keptRegs).trans retRegs) post pending (heap.afterUnmap post hdr.spare out) out

end LambekX86Proof.Flat.Stitch.Memory
