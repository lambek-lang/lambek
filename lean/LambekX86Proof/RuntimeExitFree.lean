import LambekX86Proof.RuntimeDecode

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

/-- The exit stub has no returning edge. UD2 is outside both fetches. -/
structure ExitCode (view : ElfView) : Prop where
  number : At view 318 5 (.move (.mov .b32 (.reg (.low .rax) (.imm 231#32))))
  enter : At view 323 2 (.far .syscall)

theorem rt_exit (ready : ReadyHost e h A launch W) (bytes : ExitCode view)
    (code : Code view imgBase f v) (rip : a.rip = pc view imgBase 318)
    (post : goal.post v.trace (.exited ((a.gpr.get .rdi).slice 0 8))) (Q : Post) :
    Block h.config f W goal Q a v := by
  refine .sets (bytes.number.fetch code rip ready rfl) .movImm32 fun flags => ?_
  refine .step (P := fun _ _ => False) ?_ (fun _ _ h => h.elim)
  intro σ p y _
  exact Program.Steps.exit (bytes.enter.fetch code rfl ready rfl) rfl post

variable {sp target ptr base len : U64} {Q : Post} {y : V}

/-- The caller owns a readable, naturally aligned return slot. -/
structure ReturnSlot (f : Footprint) (v : V) (sp target : U64) : Prop where
  aligned : sp.toNat % 8 = 0
  low : sp.toNat < 2 ^ 47
  held : PointsTo v.kernel.space f v.mem .read sp.toNat target.toBytes
  valid : target.toNat < 2 ^ 47

def CalleeSaved (g : Gpr) : Prop :=
  g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15

def PreservesCallee (a b : IntRegs) : Prop :=
  ∀ g, CalleeSaved g → b.gpr.get g = a.gpr.get g

theorem PreservesCallee.refl (a : IntRegs) : PreservesCallee a a := fun _ _ => rfl

theorem PreservesCallee.trans {b c : IntRegs} (ab : PreservesCallee a b)
    (bc : PreservesCallee b c) : PreservesCallee a c :=
  fun g hg => (bc g hg).trans (ab g hg)

theorem PreservesCallee.set_caller {g : Gpr} (hg : ¬ CalleeSaved g) (x : U64) :
    PreservesCallee a (a.set g x) := by
  intro r hr
  have ne : r ≠ g := fun eq => hg (eq ▸ hr)
  simp [IntRegs.set, Table.get_set', ne]

theorem PreservesCallee.back {b : IntRegs} {next result : U64}
    (ret : Returns a next result b) : PreservesCallee a b := by
  intro g hg
  apply ret.kept rfl
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem doRetCallee (ready : ReadyHost e h A launch W) (ins : At view off 1 ret.2)
    (code : Code view imgBase f v) (rip : a.rip = pc view imgBase off)
    (rsp : a.gpr.get .rsp = sp) (slot : ReturnSlot f v sp target)
    (out : PreservesCallee a { a.set .rsp (sp + 8#64) with rip := target } →
      Q { a.set .rsp (sp + 8#64) with rip := target } v) :
    Block h.config f W goal Q a v :=
  .compute (ins.fetch code rip ready rfl) fun _ _ _ plain restarts =>
    .ret plain restarts slot.aligned slot.low rsp slot.held slot.valid (.done (out (by
      rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)))

theorem doRet (ready : ReadyHost e h A launch W) (ins : At view off 1 ret.2)
    (code : Code view imgBase f v) (rip : a.rip = pc view imgBase off)
    (rsp : a.gpr.get .rsp = sp) (slot : ReturnSlot f v sp target)
    (out : Q { a.set .rsp (sp + 8#64) with rip := target } v) :
    Block h.config f W goal Q a v :=
  doRetCallee ready ins code rip rsp slot fun _ => out

def Outside (base len : U64) (la size : Nat) : Prop :=
  ∀ k, k < size → (la + k) / pageBytes ∉ (PageRange.of base len).toList

/-- On refusal the entire mapping remains. On success every byte on
a page outside the rounded interval retains its permissions and contents. -/
theorem unmapFrame {result : U64} (post : MemoryPost 0 v y)
    (out : Released v y base len result ∨ Refused 0 .munmap v y result)
    {la kind bs} (held : PointsTo v.kernel.space f v.mem kind la bs)
    (apart : Outside base len la bs.length) :
    PointsTo y.kernel.space f y.mem kind la bs := by
  refine ⟨fun k b atK => ?_⟩
  obtain ⟨a, found, value, allow⟩ := held.byte k b atK
  have keep : y.kernel.pages.get ((la+k)/pageBytes) = v.kernel.pages.get ((la+k)/pageBytes) := by
    rcases out with ok | err
    · rw [ok.2.2, ite_eq_right (apart k (List.getElem?_eq_some_iff.mp atK).1)]
    · rw [err.2.1]
  refine ⟨a, ?_, post.mem.symm ▸ value, allow⟩
  unfold AddressSpace.lookup
  have eq : y.kernel.space.get ((la+k)/pageBytes) = v.kernel.space.get ((la+k)/pageBytes) :=
    congrArg (fun m => Option.map UserPage.promised m) keep
  rw [eq]
  exact found

structure Header (f : Footprint) (v : V) (ptr base len : U64) : Prop where
  nonzero : base ≠ 0#64
  positive : len ≠ 0#64
  aligned : misaligned base = false
  inside : v.kernel.inSpace (.of base len)
  spare : (PageRange.of base len).disjoint v.kernel.vdso
  addrLow : (ptr + -16#64).toNat < 2 ^ 47
  sizeLow : (ptr + -8#64).toNat < 2 ^ 47
  addrAlign : (ptr + -16#64).toNat % 8 = 0
  sizeAlign : (ptr + -8#64).toNat % 8 = 0
  addr : PointsTo v.kernel.space f v.mem .read (ptr + -16#64).toNat base.toBytes
  size : PointsTo v.kernel.space f v.mem .read (ptr + -8#64).toNat len.toBytes

private theorem doUnmap (ready : ReadyHost e h A launch W)
    (ins : At view 444 2 (.far .syscall)) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 444) (nr : a.gpr.get .rax = 11#64)
    (addr : a.gpr.get .rdi = base) (size : a.gpr.get .rsi = len)
    (hdr : Header f v ptr base len) (heap : HeapReady v)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) (permit : Notices goal 0 .munmap v)
    (k : ∀ b y result, Returns a (pc view imgBase 446) result b → PreservesCallee a b → MemoryPost 0 v y →
      (Released v y base len result ∨ Refused 0 .munmap v y result) →
      Block h.config f W goal Q b y) : Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ t => t)
  intro σ p x after
  refine .call (ins.fetch code rip ready rfl) fun u rcx r11 plain idle entry => ?_
  have regs : u.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  have anyHost : ReadyHost e h .any launch W := { ready with allocator := validAllocator_any }
  refine munmap_wp anyHost idle heap.toQuiet filter (regs ▸ nr) (regs ▸ addr) (regs ▸ size)
    hdr.nonzero hdr.positive hdr.aligned hdr.inside hdr.spare permit ?_
  exact fun result y post out => Program.back plain post.plain entry fun b back =>
    after b y (k b y result back (.back back) post out)

theorem At.low (ins : At view off (n+1) i) (code : Code view imgBase f v) :
    (pc view imgBase off).toNat < 2 ^ 47 := by
  have len := ins.1
  rw [List.length_take, List.length_drop] at len
  have bound := code.low
  unfold pc Bits.ofNat Bits.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega

theorem pc_add (view : ElfView) (imgBase x y : Nat) :
    pc view imgBase x + Bits.ofNat 64 y = pc view imgBase (x + y) := by
  simp only [pc, Bits.ofNat, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]

/-- A null argument returns directly. The header grants authority to
release exactly the pages covering the original allocation. -/
theorem rt_free_cell (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 426 freeCell = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 426) (rsp : a.gpr.get .rsp = sp)
    (slot : ReturnSlot f v sp target) (arg : a.gpr.get .rdi = ptr)
    (heap : HeapReady v) (filter : (v.kernel.task 0).seccomp = launch.seccomp)
    (permit : Notices goal 0 .munmap v)
    (valid : ptr ≠ 0#64 → Header f v ptr base len ∧
      Outside base len (imgBase + view.baseVaddr) view.textBytes.length ∧
      Outside base len sp.toNat target.toBytes.length)
    (null : ∀ b : IntRegs, ptr = 0#64 → b.rip = target → b.gpr.get .rsp = sp + 8#64 → PreservesCallee a b → Q b v)
    (freed : ∀ (b : IntRegs) y result, b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      b.gpr.get .rax = result → PreservesCallee a b → MemoryPost 0 v y → HeapReady y →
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
    doUnmap ready enter code rfl rfl rfl rfl hdr heap filter permit fun b y result back keptRegs post out => ?_
  have kept : Code view imgBase f y := ⟨unmapFrame post out code.text text, code.low⟩
  have saved : ReturnSlot f y sp target := { slot with held := unmapFrame post out slot.held stack }
  exact doRetCallee ready leave kept back.rip (back.kept rsp rfl) saved
    fun retRegs => freed _ _ result rfl rfl back.rax
      ((PreservesCallee.trans (a := a) (by
        rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) keptRegs).trans retRegs) post (heap.afterUnmap post hdr.spare out) out

def storeAt (v : V) (atPtr word : U64) : V :=
  {v with mem := v.kernel.space.store v.mem atPtr.toNat word.toBytes}

theorem toBytes8 (x : U64) : x.toBytes.length = 8 := by simp [Bits.toBytes]

theorem suffix_ok (idx : Nat) {s : Script} (ok : checkScript view off s = true) :
    checkScript view (off + ((s.take idx).map Prod.fst).sum) (s.drop idx) = true :=
  (checkScript_append.mp (show checkScript view off (s.take idx ++ s.drop idx) = true by
    rwa [List.take_append_drop])).2

structure Slot (f : Footprint) (v : V) (atPtr : U64) (old : List Byte) : Prop where
  low : atPtr.toNat < 2 ^ 47
  aligned : atPtr.toNat % 8 = 0
  read : PointsTo v.kernel.space f v.mem .read atPtr.toNat old
  write : PointsTo v.kernel.space f v.mem .write atPtr.toNat old
  size : old.length = 8

theorem Slot.saved {old} (slot : Slot f v ptr old) (apart : v.kernel.space.Apart) (value : U64) :
    PointsTo v.kernel.space f (storeAt v ptr value).mem .read ptr.toNat value.toBytes := by
  have full := slot.read.store (bytes := value.toBytes) slot.write apart
    (by rw [slot.size, toBytes8]; exact Nat.le_refl _)
  exact full.left

end LambekX86Proof.RuntimeWP
