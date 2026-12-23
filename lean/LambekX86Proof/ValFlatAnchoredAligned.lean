import LambekX86Proof.ValFlatAnchoredMap
import LambekX86Proof.RuntimeAlloc

/-! The allocation script of RuntimeAlloc, retaining the pending queue
through both branches of the syscall and the two header stores. -/

namespace LambekX86Proof.Flat.Stitch.Memory
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {size align : U64}

private theorem doMap (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 358 (allocAligned.drop 12) = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 358) (length : a.gpr.get .rdi = len)
    (heap : HeapReady v) (filter : (v.kernel.task 0).seccomp = launch.seccomp)
    (pos : len ≠ 0#64) (permit : Notices goal 0 .mmap v)
    (k : ∀ (b : IntRegs) y base, b.rip = pc view imgBase 391 → b.gpr.get .rsp = a.gpr.get .rsp →
      b.gpr.get .rsi = len → b.gpr.get .rax = base → PreservesCallee a b → MemoryPost 0 v y → y.kernel.pending = v.kernel.pending →
      (Fresh v y base len ∨ Refused 0 .mmap v y base) → Block h.config f W goal Q b y) :
    Block h.config f W goal Q a v := by
  obtain ⟨mov, more⟩ := checkScript_cons.mp bytes
  obtain ⟨zero, more⟩ := checkScript_cons.mp more
  obtain ⟨prot, more⟩ := checkScript_cons.mp more
  obtain ⟨mode, more⟩ := checkScript_cons.mp more
  obtain ⟨fd, more⟩ := checkScript_cons.mp more
  obtain ⟨offset, more⟩ := checkScript_cons.mp more
  obtain ⟨nr, more⟩ := checkScript_cons.mp more
  obtain ⟨enter, more⟩ := checkScript_cons.mp more
  refine .compute (mov.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rsi (.reg (.low .rdi)) (.sets (zero.fetch code rfl ready rfl) .xor32 fun _ =>
    .sets (prot.fetch code rfl ready rfl) .movImm32 fun _ =>
    .sets (mode.fetch code rfl ready rfl) .movImm32 fun _ =>
    .compute (fd.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .r8 (.imm (-1)) (.sets (offset.fetch code rfl ready rfl) .xor32 fun _ =>
    .sets (nr.fetch code rfl ready rfl) .movImm32 fun _ =>
    .step (P := Block h.config f W goal Q) ?_ (fun _ _ t => t)))
  intro σ p x after
  refine .call (enter.fetch code rfl ready rfl) fun u rcx r11 plain idle entry => ?_
  have args : syscallArgs u = [0#64, a.gpr.get .rdi, 3#64, 34#64, -1#64, 0#64] :=
    congrArg (fun r : IntRegs => [r.gpr.get .rdi, r.gpr.get .rsi, r.gpr.get .rdx,
      r.gpr.get .r10, r.gpr.get .r8, r.gpr.get .r9]) entry
  rw [length] at args
  have anyHost : ReadyHost e h .any launch W := {ready with allocator := validAllocator_any}
  refine mmap_wp anyHost idle heap filter (congrArg (fun r : IntRegs => r.gpr.get .rax) entry)
    args pos permit ?_
  exact fun base y post pending out => Program.back plain post.plain entry fun b back =>
    after b y (k b y base back.rip (back.kept (g := .rsp) rfl rfl)
      (back.kept length rfl) back.rax
      (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) (.back back)) post pending out)

private theorem allocationSuccess (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 400 (allocAligned.drop 23) = true)
    (code : Code view imgBase f v) (slot : ReturnSlot f v sp target)
    (heap : HeapReady v) (apart : v.kernel.space.Apart) (spare : Spare f v)
    (new : Fresh v y base len) (post : MemoryPost 0 v y)
    (pending : y.kernel.pending = v.kernel.pending)
    (power : align.toNat.IsPowerOfTwo) (length : len.toNat = size.toNat + 16 + align.toNat)
    (rip : a.rip = pc view imgBase 400) (rsp : a.gpr.get .rsp = sp)
    (rax : a.gpr.get .rax = base) (rsi : a.gpr.get .rsi = len) (rdx : a.gpr.get .rdx = align)
    (k : ∀ (b : IntRegs) w p, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = p → Allocation f v w p base len size align → PreservesCallee a b → Spare f w →
      w.kernel.pending = v.kernel.pending → Mapped v w p base len → Q b w) :
    Block h.config f W goal Q a y := by
  obtain ⟨lea, more⟩ := checkScript_cons.mp bytes
  obtain ⟨neg, more⟩ := checkScript_cons.mp more
  obtain ⟨mask, more⟩ := checkScript_cons.mp more
  obtain ⟨putBase, more⟩ := checkScript_cons.mp more
  obtain ⟨putLen, more⟩ := checkScript_cons.mp more
  obtain ⟨mov, more⟩ := checkScript_cons.mp more
  obtain ⟨leave, more⟩ := checkScript_cons.mp more
  let p := payload base align
  obtain ⟨pw, lw, frame, alloc⟩ := installHeader heap apart spare new post power length (ptr := p) rfl
  have mapped : Code view imgBase f y := ⟨mapFrame post (.inl new) code.text, code.low⟩
  have mid : Code view imgBase f (storeAt y (p + -16#64) base) := ⟨frame code.text, code.low⟩
  have final : Code view imgBase f (RuntimeWP.install y p base len) := ⟨(alloc.frame code.text).2, code.low⟩
  have saved : ReturnSlot f (RuntimeWP.install y p base len) sp target :=
    {slot with held := (alloc.frame slot.held).2}
  have ptrEq : (a.gpr.get .rax + (a.gpr.get .rdx <<< 0) + 15#64) &&& -(a.gpr.get .rdx) = p := by
    rw [rax, rdx, BitVec.shiftLeft_zero]; rfl
  refine .compute (lea.fetch mapped rip ready rfl) fun _ _ _ _ _ =>
    .leaSib (.compute (neg.fetch mapped rfl ready rfl) fun _ _ _ _ _ =>
    .unary .neg .b64 .rdx (.sets (mask.fetch mapped rfl ready rfl)
    (.aluScalar .and .b64 .rcx (.reg (.low .rdx))) fun _ => ?_))
  refine .compute (putBase.fetch mapped rfl ready rfl) fun _ _ _ plain restart =>
    .storeMem plain restart (.inl rfl) ?_ alloc.header.addrLow .b64 (.reg (.low .rax))
      alloc.header.addrAlign pw rfl ?_
  · rw [WpEnv.scalarAddr_base]; exact congrArg (· + -16#64) ptrEq
  have eq₁ : a.gpr.get .rax = base := rax
  have eq₂ : a.gpr.get .rsi = len := rsi
  change Block _ _ _ _ _ _ (storeAt y (p + -16#64) (a.gpr.get .rax))
  rw [eq₁] at ptrEq ⊢
  refine .compute (putLen.fetch mid rfl ready rfl) fun _ _ _ plain restart =>
    .storeMem plain restart (.inl rfl) ?_ alloc.header.sizeLow .b64 (.reg (.low .rsi))
      alloc.header.sizeAlign lw rfl ?_
  · rw [WpEnv.scalarAddr_base]; exact congrArg (· + -8#64) ptrEq
  change Block _ _ _ _ _ _ (storeAt (storeAt y (p + -16#64) base) (p + -8#64) (a.gpr.get .rsi))
  rw [eq₂]
  exact .compute (mov.fetch final rfl ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rax (.reg (.low .rcx)) (doRet ready leave final rfl rsp saved
      (k _ _ p rfl rfl ptrEq alloc
        (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) (spareAfter (y := y) spare post)
        pending ⟨y, post, new, rfl⟩))

private theorem allocFail (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 423 (allocAligned.drop 30) = true)
    (code : Code view imgBase f v) (slot : ReturnSlot f v sp target)
    (rip : a.rip = pc view imgBase 423) (rsp : a.gpr.get .rsp = sp)
    (k : ∀ b : IntRegs, b.rip = target → b.gpr.get .rsp = sp + 8#64 → b.gpr.get .rax = 0#64 →
      PreservesCallee a b → Q b v) :
    Block h.config f W goal Q a v := by
  obtain ⟨zero, tail⟩ := checkScript_cons.mp bytes
  exact .sets (zero.fetch code rip ready rfl) .xor32 fun _ =>
    doRet ready (checkScript_cons.mp tail).1 code rfl rsp slot
      (k _ rfl rfl rfl (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl))

private theorem errnoBranch (x : U64) (f : Flags) :
    Cond.aboveOrEqual.holds (compareFlags x (-4095#64) f) = isErrno x := by
  rw [Cond.holds, WpEnv.cmp_cf, BitVec.ult_eq_decide, isErrno]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, leb_iff]
  rfl

private theorem resumeAllocation (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 327 allocAligned = true) (code : Code view imgBase f v)
    (slot : ReturnSlot f v sp target) (heap : HeapReady v) (apart : v.kernel.space.Apart)
    (spare : Spare f v) (post : MemoryPost 0 v y)
    (pending : y.kernel.pending = v.kernel.pending) (out : Fresh v y base len ∨ Refused 0 .mmap v y base)
    (power : align.toNat.IsPowerOfTwo) (length : len.toNat = size.toNat + 16 + align.toNat)
    (rip : a.rip = pc view imgBase 392) (rsp : a.gpr.get .rsp = sp)
    (rax : a.gpr.get .rax = base) (rsi : a.gpr.get .rsi = len) (rdx : a.gpr.get .rdx = align)
    (fail : ∀ b : IntRegs, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = 0#64 → Refused 0 .mmap v y base → PreservesCallee a b → Q b y)
    (success : ∀ (b : IntRegs) w p, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = p → Allocation f v w p base len size align → PreservesCallee a b → Spare f w →
      w.kernel.pending = v.kernel.pending → Mapped v w p base len → Q b w) :
    Block h.config f W goal Q a y := by
  have tail : checkScript view 392 (allocAligned.drop 21) = true := suffix_ok 21 bytes
  obtain ⟨cmp, more⟩ := checkScript_cons.mp tail
  obtain ⟨jae, more⟩ := checkScript_cons.mp more
  have mapped : Code view imgBase f y := ⟨mapFrame post out code.text, code.low⟩
  have saved : ReturnSlot f y sp target := {slot with held := mapFrame post out slot.held}
  have bad : checkScript view 423 (allocAligned.drop 30) = true := suffix_ok 30 bytes
  have low : (pc view imgBase 400 + 23#64).toNat < 2^47 := by
    rw [show pc view imgBase 400 + 23#64 = _ from pc_add view imgBase 400 23]
    exact At.low (n := 1) (checkScript_cons.mp bad).1 code
  have check := (errnoBranch (a.gpr.get .rax) a.flags).trans (congrArg isErrno rax)
  refine .compute (cmp.fetch mapped rip ready rfl) fun _ _ _ _ _ =>
    .cmp .b64 .rax (.imm (-4095)) (.compute (jae.fetch mapped rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf check low (fun err => ?_) (fun good => ?_))
  · have refused := out.resolve_left fun fresh => Bool.false_ne_true (fresh.ok.symm.trans err)
    exact allocFail ready bad mapped saved (pc_add _ _ 400 23) rsp fun b back sp' zero =>
      fail b back sp' zero refused
  · have fresh := out.resolve_right fun refused => Bool.false_ne_true (good.symm.trans refused.1)
    exact allocationSuccess ready more code slot heap apart spare fresh post pending power length
      rfl rsp rax rsi rdx success

theorem rt_alloc_aligned (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 327 allocAligned = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 327) (rsp : a.gpr.get .rsp = sp)
    (arg : a.gpr.get .rdi = size) (al : a.gpr.get .rsi = align)
    (slot : ReturnSlot f v sp target) {tmp old} (scratch : Slot f v tmp old)
    (room : tmp.toNat + 8 = sp.toNat)
    (below : imgBase + view.baseVaddr + view.textBytes.length ≤ tmp.toNat)
    (heap : HeapReady v) (apart : v.kernel.space.Apart) (spare : Spare f v)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 .mmap v)
    (invalid : ∀ b : IntRegs, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = 0#64 → ¬ RequestOK size align → PreservesCallee a b → Q b v)
    (fail : ∀ (b : IntRegs) y base, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = 0#64 → MemoryPost 0 (storeAt v tmp align) y →
      y.kernel.pending = v.kernel.pending → Refused 0 .mmap (storeAt v tmp align) y base → PreservesCallee a b →
      HeapReady y → y.kernel.space.Apart → Spare f y → Q b y)
    (success : ∀ (b : IntRegs) y p base, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = p → Allocation f (storeAt v tmp align) y p base
        (size + 16#64 + align) size align → PreservesCallee a b → Spare f y →
      RequestOK size align → y.kernel.pending = v.kernel.pending →
      Mapped (storeAt v tmp align) y p base (size + 16#64 + align) → Q b y) : Block h.config f W goal Q a v := by
  have bad : checkScript view 423 (allocAligned.drop 30) = true := suffix_ok 30 bytes
  have low := At.low (n := 1) (checkScript_cons.mp bad).1 code
  refine validateRequest ready bytes code rip arg al low (fun b here stack no kept =>
    allocFail ready bad code slot here (stack.trans rsp) fun c exit sp' zero ret =>
      invalid c exit sp' zero no (kept.trans ret)) fun b here stack length alignAt good kept => ?_
  have eq : tmp + 8#64 = sp := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    change (tmp.toNat + 8) % 2^64 = sp.toNat
    rw [room, Nat.mod_eq_of_lt sp.isLt]
  let w := storeAt v tmp align
  have c : Code view imgBase f w := ⟨code.text.store_outside apart (.inl below), code.low⟩
  have retSlot : ReturnSlot f w sp target :=
    {slot with held := slot.held.store_outside apart (.inr (by rw [toBytes8, room]; exact Nat.le_refl _))}
  have push : checkScript view 357 (allocAligned.drop 11) = true := suffix_ok 11 bytes
  obtain ⟨save, more⟩ := checkScript_cons.mp push
  have lenEq : (size + 16#64 + align).toNat = size.toNat + 16 + align.toNat := by
    have := good.2.2
    unfold Bits.toNat at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have pos : size + 16#64 + align ≠ 0#64 := by
    intro z; rw [z] at lenEq; change 0 = _ at lenEq; omega
  refine .compute (save.fetch code here ready rfl) fun _ _ _ plain restart =>
    .push plain restart scratch.aligned scratch.low (stack.trans (rsp.trans eq.symm))
      scratch.write scratch.size ?_
  change Block _ _ _ _ _ _ (storeAt v tmp (b.gpr.get .rsi))
  rw [alignAt]
  have hw : HeapReady w := storeHeap heap _ _
  refine doMap ready more c rfl length hw filter pos permit fun d y base atPop sp' rsi rax mappedRegs post pending out => ?_
  have before : PreservesCallee a d :=
    kept.trans (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) mappedRegs)
  have pop : checkScript view 391 (allocAligned.drop 20) = true := suffix_ok 20 bytes
  have saved := mapFrame (v := w) post out (scratch.saved apart align)
  have mapped : Code view imgBase f y := ⟨mapFrame post out c.text, c.low⟩
  exact .compute ((checkScript_cons.mp pop).1.fetch mapped atPop ready rfl) fun _ _ _ pl rs =>
    .pop pl rs scratch.aligned scratch.low sp' saved
      (resumeAllocation ready bytes c retSlot hw apart spare post pending out good.2.1 lenEq rfl eq rax rsi rfl
        (fun b exit ret' zero refused regs => fail b _ _ exit ret' zero post pending refused
          (before.trans (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) regs))
          (hw.afterMap post out) (by
            have same : y.kernel.space = w.kernel.space :=
              congrArg (fun pages => pages.space) refused.2.1
            rw [same]; exact apart) (spareAfter (v := w) (y := y) spare post))
        (fun b w p exit ret' result alloc regs rest => success b w p _ exit ret' result alloc
          (before.trans (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) regs)) rest good))

end LambekX86Proof.Flat.Stitch.Memory
