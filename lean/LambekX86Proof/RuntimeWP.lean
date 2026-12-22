import LambekX86Proof.RuntimeScripts
import LambekX86Proof.RuntimeFrame
import X86Demo.ProofInfra.Proofs.Adequate
import X86User.Proofs.Load

/-! Solo runtime proofs over the linked text and the loader's chosen bias. -/
namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

/-- Obtain a real start even for worlds initialized only at PID 1. -/
theorem starts {elf : List Byte} (ready : ReadyHost e h A launch W)
    (ok : checkElfLayout elf = some view) : ∃ s, Start h W (.ofList elf) launch s := by
  obtain ⟨w, initial⟩ := ready.world.initial
  obtain ⟨s, start, _⟩ := startExists ω h W (.ofList elf) launch 1#64 w ready.host.settings
    (checkElfLayout_loadable ok ready.launchValid) (by decide) initial
  exact ⟨s, start⟩

theorem correct_of_layout {elf : List Byte} (ready : ReadyHost e h A launch W)
    (ok : checkElfLayout elf = some view)
    (run : ∀ s imgBase, InitialLayout view imgBase h launch s → W.Reachable s.trace s.world →
      Total scalarIsa h.config (kernel A .alone) W s (fun _ => goal.post)) :
    Correct x86Isa h A .alone W (.ofList elf) launch (fun _ => goal.post) := by
  refine ⟨starts ready ok, fun s start => scalarIsa_lift_total ?_⟩
  obtain ⟨base, layout⟩ := checkElfLayout_start ready ok start
  exact run s base layout ⟨_, _, start.world, start.trace.symm ▸ .start⟩

/-- Reify the branching of a block in the index of the Linux program.
The index decreases even along edges with arbitrary flags or short writes. -/
private inductive Execution (config : UserConfig) (f : Footprint)
    (W : World interface ω) (goal : TraceSpec interface) : IntRegs → V → Type
  | step {a : IntRegs} {v : V} (P : Post) (head : Step config f W goal a v P)
      (tail : ∀ b y, P b y → Execution config f W goal b y) : Execution config f W goal a v

private def program (config : UserConfig) (f : Footprint)
    (W : World interface ω) (goal : TraceSpec interface) :
    Program (Σ a v, Execution config f W goal a v) where
  scope := .alone
  At x b y := x.1 = b ∧ x.2.1 = y
  Next
    | ⟨_, _, .step _ _ tail⟩, z => ∃ b y proof, z = ⟨b, y, tail b y proof⟩

private theorem execution {config : UserConfig}
    (block : Block config f W goal (fun _ _ => False) a v) :
    Nonempty (Execution config f W goal a v) := by
  induction block with
  | done bad => contradiction
  | step first _ ih => exact ⟨.step _ first fun b y q => Classical.choice (ih b y q)⟩

private theorem ends {config : UserConfig} (t : Execution config f W goal a v) :
    ((program config f W goal).plan 0).Ends ⟨a, v, t⟩ := by
  induction t with
  | step _ _ _ ih => exact .step fun _ ⟨_, _, _, eq⟩ => eq ▸ ih ..

theorem total_of_block {s : Closed interface State ω} {u : UserRegs}
    (ready : ReadyHost e h A launch W) (valid : f.Valid) (alone : Alone f s 0 v)
    (thread : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0)
    (allowed : goal.allowed v.trace) (seen : W.Reachable s.trace s.world)
    (eager : ¬ goal.mayWait) (block : Block h.config f W goal (fun _ _ => False) (intRegs u) v) :
    Total scalarIsa h.config (kernel .any .alone) W s (fun _ => goal.post) := by
  obtain ⟨tree⟩ := execution block
  let p := program h.config f W goal
  refine (adequate _ _ _ _ scalarIsa h.config f p.scope.linux W goal (p.plan 0)
    s 0 ⟨_, _, tree⟩ u v (Program.follows valid ready.world.passive ?_) alone thread
    ⟨plain, idle, rfl, rfl⟩ allowed seen).2.2 eager (ends tree)
  rintro ⟨_, _, _, head, tail⟩ _ _ ⟨rfl, rfl⟩
  exact head _ _ _ fun b y q => ⟨⟨b, y, tail b y q⟩, ⟨_, _, _, rfl⟩, rfl, rfl⟩

def liveGoal : TraceSpec interface where
  allowed tr := soloTraceOk tr = true
  post tr status := soloTraceOk tr = true ∧ output 1#64 tr = formatU64Decimal 42 ∧
    status = .exited 7#8
  mayWait := False

structure LiveCode (view : ElfView) : Prop where
  main : checkScript view 1417 mainCode = true
  alloc : checkScript view 327 allocAligned = true
  free : checkScript view 426 freeCell = true
  emit : checkScript view 447 ioEmit = true

private theorem backTo (view : ElfView) (imgBase x y : Nat) :
    pc view imgBase (x+y) + -Bits.ofNat 64 y = pc view imgBase x := by
  rw [← pc_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

variable {top : Nat} {saved ptr base len : U64}

private theorem emit42 (ready : ReadyHost e h .any launch W) (bytes : LiveCode view)
    (m : MainFrame view imgBase f v top saved)
    (rip : a.rip = pc view imgBase 1441) (rsp : a.gpr.get .rsp = stackAt top 16) :
    Block h.config f W liveGoal (MainPost view imgBase f top liveGoal) a v := by
  have more : checkScript view 1441 (mainCode.drop 6) = true := suffix_ok 6 bytes.main
  obtain ⟨arg, more⟩ := checkScript_cons.mp more
  obtain ⟨call, more⟩ := checkScript_cons.mp more
  obtain ⟨seven, more⟩ := checkScript_cons.mp more
  obtain ⟨pop, more⟩ := checkScript_cons.mp more
  obtain ⟨leave, _⟩ := checkScript_cons.mp more
  have entry := At.low (n := 3) (checkScript_cons.mp bytes.emit).1 m.code
  have next := m.push 16 (by decide) (pc view imgBase 1451)
  have span := m.below
  have low := m.low
  have loc := m.addr (16+8)
  obtain ⟨_, tmp⟩ := m.slot 16 (by decide)
  refine .sets (arg.fetch m.code rip ready rfl) .movImm32 fun _ =>
    doCall ready m.toStackRoom call rfl rsp (by decide) (At.low (n := 4) seven m.code)
      (backTo view imgBase 447 1004) entry fun b here stack rdi _ _ slot =>
    .seq (P := Block h.config f W liveGoal (MainPost view imgBase f top liveGoal))
      (rt_io_emit ready bytes.emit next.code here stack slot 42 rdi
        (by omega) (by omega) ?_ next.apart (by omega)
        (fun _ ok => soloTraceOk_append next.silent.1 ok) ?_) (fun _ _ proof => proof)
  · intro j lo hi
    exact next.room j (by omega) (by omega)
  intro c y back restored code keep _ _ _ trace written
  obtain ⟨tr, ok, eq⟩ := trace
  have good : soloTraceOk y.trace = true := by rw [eq]; exact soloTraceOk_append next.silent.1 ok
  have out : output 1#64 y.trace = formatU64Decimal 42 := by
    rw [written, next.silent.2, List.nil_append]
  have retSlot : ReturnSlot f y (stackAt top 8) (pc view imgBase 63) :=
    {next.retSlot with held := keep (by rw [m.addr, m.addr]; omega) next.retSlot.held}
  have popAt := restored.trans (m.up 16 (by decide))
  exact .sets (seven.fetch code back ready rfl) .movImm32 fun _ =>
    .compute (pop.fetch code rfl ready rfl) fun _ _ _ pl rs =>
    .pop pl rs tmp.aligned tmp.low popAt (keep (by rw [m.addr, m.addr]; omega) next.rbx)
      (doRet ready leave code rfl (m.up 8 (by decide)) retSlot
        ⟨rfl, m.up 0 (by decide), code, good, out, rfl⟩)

private theorem freeThenEmit (ready : ReadyHost e h .any launch W) (bytes : LiveCode view)
    (m : MainFrame view imgBase f v top saved)
    (rip : a.rip = pc view imgBase 1433) (rsp : a.gpr.get .rsp = stackAt top 16)
    (rax : a.gpr.get .rax = ptr) (heap : HeapReady v)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp)
    (sep : Separate view imgBase top base len)
    (header : ptr ≠ 0#64 → Header f v ptr base len ∧ base.toNat + 16 ≤ ptr.toNat ∧
      ptr.toNat ≤ base.toNat + len.toNat) :
    Block h.config f W liveGoal (MainPost view imgBase f top liveGoal) a v := by
  have more : checkScript view 1433 (mainCode.drop 4) = true := suffix_ok 4 bytes.main
  obtain ⟨mov, more⟩ := checkScript_cons.mp more
  obtain ⟨call, more⟩ := checkScript_cons.mp more
  have low := At.low (n := 4) (checkScript_cons.mp more).1 m.code
  have entry := At.low (n := 2) (checkScript_cons.mp bytes.free).1 m.code
  let retPc := pc view imgBase 1441
  let w := storeAt v (stackAt top 24) retPc
  have next : MainFrame view imgBase f w top saved := m.push 16 (by decide) retPc
  have span := m.below
  have stackSep : Outside base len (stackAt top 24).toNat retPc.toBytes.length := by
    rw [m.addr, toBytes8]
    exact sep.slice (by omega) (by omega)
  have kept (nz : ptr ≠ 0#64) : Header f w ptr base len := by
    obtain ⟨hdr, l, r⟩ := header nz
    obtain ⟨first, second⟩ := addressBounds l
    -- The mapping is disjoint from every stack page used by main.
    have above {p : U64} (inside : p.toNat / pageBytes ∈ (PageRange.of base len).toList)
        (al : p.toNat % 8 = 0) : p.toNat + 8 ≤ (stackAt top 24).toNat ∨
          (stackAt top 24).toNat + retPc.toBytes.length ≤ p.toNat := by
      have ne : p.toNat ≠ (stackAt top 24).toNat := by
        intro eq
        rw [eq] at inside
        exact stackSep 0 (by rw [toBytes8]; decide) inside
      have aligned := m.aligned
      rw [m.addr] at ne ⊢
      rw [toBytes8]
      omega
    have inside {p : U64} (l : base.toNat ≤ p.toNat) (r : p.toNat < base.toNat + len.toNat) :
        p.toNat / pageBytes ∈ (PageRange.of base len).toList := by
      have al : base.toNat % 4096 = 0 := by
        simpa [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth]
          using hdr.aligned
      simp only [PageRange.toList, PageRange.of, pageOf, pagesFor, pageBytes, List.mem_range']
      exact ⟨p.toNat/4096 - base.toNat/4096, by omega, by omega⟩
    refine {hdr with addr := hdr.addr.store_outside m.apart ?_,
                     size := hdr.size.store_outside m.apart ?_}
    · rw [toBytes8]; exact above (inside (by omega) (by omega)) hdr.addrAlign
    · rw [toBytes8]; exact above (inside (by omega) (by omega)) hdr.sizeAlign
  refine .compute (mov.fetch m.code rip ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rdi (.reg (.low .rax))
      (doCall ready m.toStackRoom call rfl rsp (by decide) low (backTo view imgBase 426 1015)
        entry fun b here stack rdi _ _ slot =>
      .seq (P := Block h.config f W liveGoal (MainPost view imgBase f top liveGoal))
        (rt_free_cell ready bytes.free next.code here stack slot (rdi.trans rax)
          (storeHeap heap _ _) filter (fun _ _ _ => soloTraceOk_append next.silent.1 rfl)
          (fun nz => ⟨kept nz, sep.text, stackSep⟩)
          (fun _ _ back rest _ => emit42 ready bytes next back (rest.trans (m.up 16 (by decide))))
          (fun _ _ _ back rest _ _ post _ out =>
            emit42 ready bytes (next.unmap sep post out) back (rest.trans (m.up 16 (by decide)))))
        (fun _ _ proof => proof))

private theorem emptyRange (view : ElfView) (imgBase top : Nat) :
    Separate view imgBase top 0#64 0#64 := by
  constructor <;> intro k _ h <;> contradiction

private theorem allocThenFree (ready : ReadyHost e h .any launch W) (bytes : LiveCode view)
    (m : MainFrame view imgBase f v top saved)
    (rip : a.rip = pc view imgBase 1428) (rsp : a.gpr.get .rsp = stackAt top 16)
    (size : a.gpr.get .rdi = 16#64) (align : a.gpr.get .rsi = 16#64)
    (heap : HeapReady v) (spare : Spare f v)
    (filter : (v.kernel.task 0).seccomp = launch.seccomp) :
    Block h.config f W liveGoal (MainPost view imgBase f top liveGoal) a v := by
  have more : checkScript view 1428 (mainCode.drop 3) = true := suffix_ok 3 bytes.main
  obtain ⟨call, more⟩ := checkScript_cons.mp more
  have low := At.low (n := 2) (checkScript_cons.mp more).1 m.code
  have entry := At.low (n := 2) (checkScript_cons.mp bytes.alloc).1 m.code
  let retPc := pc view imgBase 1433
  let w := storeAt v (stackAt top 24) retPc
  have next : MainFrame view imgBase f w top saved := m.push 16 (by decide) retPc
  obtain ⟨_, tmp⟩ := next.slot 32 (by decide)
  have span := m.below
  have room : (stackAt top 32).toNat + 8 = (stackAt top 24).toNat := by rw [m.addr, m.addr]; omega
  have pushed : MainFrame view imgBase f (storeAt w (stackAt top 32) 16#64) top saved :=
    next.push 24 (by decide) 16#64
  have hw : HeapReady w := storeHeap heap _ _
  have valid : RequestOK 16#64 16#64 := ⟨by decide, ⟨4, rfl⟩, by decide⟩
  refine doCall ready m.toStackRoom call rip rsp (by decide) low (backTo view imgBase 327 1106)
    entry fun b here stack rdi rsi _ slot =>
    .seq (P := Block h.config f W liveGoal (MainPost view imgBase f top liveGoal))
      (rt_alloc_aligned ready bytes.alloc next.code here stack (rdi.trans size) (rsi.trans align)
        slot tmp room (next.above 32 (by decide)) hw next.apart spare filter
        (fun _ _ _ => soloTraceOk_append next.silent.1 rfl)
        (fun _ _ _ _ bad _ => (bad valid).elim) ?_ ?_) (fun _ _ proof => proof)
  · intro c y result back restored null post err _ heap' _ _
    exact freeThenEmit ready bytes (pushed.failed post err) back (restored.trans (m.up 16 (by decide)))
      null heap' ((congrArg (·.seccomp) post.task).trans filter) (emptyRange _ _ _)
      (fun nz => (nz rfl).elim)
  · intro c y p base back restored val alloc _ _ _
    obtain ⟨mapped, sep⟩ := pushed.mapped alloc
    exact freeThenEmit ready bytes mapped back (restored.trans (m.up 16 (by decide)))
      val alloc.heap (alloc.filter.trans filter) sep fun _ =>
      ⟨alloc.header, alloc.payloadLow, Nat.le_trans (Nat.le_add_right _ _) alloc.payloadEnd⟩

/-- Both branches meet at the free stub. A refused map passes null, and
a granted map passes the aligned payload with its two-word header. -/
theorem liveMainWP (ready : ReadyHost e h .any launch W) (bytes : LiveCode view)
    (rip : a.rip = pc view imgBase 1417) (rsp : a.gpr.get .rsp = stackAt top 8)
    (u : Entry view imgBase f v top launch)
    (slot : ReturnSlot f v (stackAt top 8) (pc view imgBase 63)) :
    Block h.config f W liveGoal (MainPost view imgBase f top liveGoal) a v := by
  obtain ⟨push, more⟩ := checkScript_cons.mp bytes.main
  obtain ⟨size, more⟩ := checkScript_cons.mp more
  obtain ⟨align, _⟩ := checkScript_cons.mp more
  have held := u.aboveStore 8 (by decide) (a.gpr.get .rbx) (Nat.le_refl _) slot.held
  have silent : Silent v := by unfold Silent; rw [u.silent]; exact ⟨rfl, rfl⟩
  refine doPush ready u.toStackRoom push rip rsp (by decide) fun b next stack room rbx =>
    .sets (size.fetch room.code next ready rfl) .movImm32 fun _ =>
    .sets (align.fetch room.code rfl ready rfl) .movImm32 fun _ =>
    allocThenFree ready bytes ⟨room, {slot with held}, rbx, silent⟩ rfl stack rfl rfl
      (storeHeap u.heap _ _) u.spare u.filter

private theorem runImage {s : Closed interface State ω} {x : ProcessImage}
    (ready : ReadyHost e h .any launch W) (outputOpen : 1 ∈ launch.descriptors)
    (stackRoom : 56 ≤ launch.stackBytes) (i : InitialImage view imgBase h launch s x)
    (seen : W.Reachable s.trace s.world)
    (start : checkScript view 0 (startup view 1417) = true)
    (feats : checkScript view 71 (initFeats view) = true)
    (exit : ExitCode view) (bytes : LiveCode view) :
    Total scalarIsa h.config (kernel .any .alone) W s (fun _ => liveGoal.post) := by
  have u := initialEntry i stackRoom
  have rip : (intRegs x.regs).rip = pc view imgBase 0 := by
    change x.regs.rip = _
    rw [i.rip, pc, Nat.add_zero]
  have rsp : (intRegs x.regs).gpr.get .rsp = stackAt x.rsp 0 :=
    (BitVec.ofNat_toNat 64 (x.regs.gpr.get .rsp)).symm
  have low := At.low (n := 0) (checkScript_cons.mp bytes.main).1 u.code
  exact total_of_block (goal := liveGoal) ready AddressSpace.footprint_valid
    (i.alone s.kernel.space.footprint) i.ready i.plain (i.kernelPlain outputOpen) rfl seen id
    (startWP ready start feats exit u rip rsp i.argc low fun _ _ here stack init slot =>
      liveMainWP ready bytes here stack init slot)

/-- The exact initial stack requirement is three saved words and 32 bytes
of decimal scratch space. The alignment instruction leaves entry RSP unchanged. -/
theorem liveCorrect {e h launch ω} {W : World interface ω}
    (ready : ReadyHost e h .any launch W)
    (outputOpen : 1 ∈ launch.descriptors)
    (stackRoom : 56 ≤ launch.stackBytes) :
    Correct x86Isa h .any .alone W (.ofList liveElf) launch
      (fun _ tr status => soloTraceOk tr = true ∧
        output 1#64 tr = formatU64Decimal 42 ∧ status = .exited 7#8) := by
  refine correct_of_layout (goal := liveGoal) ready liveLayout ?_
  rintro s imgBase ⟨x, i⟩ seen
  exact runImage ready outputOpen stackRoom i seen liveStart liveInitFeats liveExit
    ⟨liveMainDecoded, liveAlloc, liveFree, liveIo⟩

theorem liveCorrect_matches {e h launch ω} {W : World interface ω}
    (ready : ReadyHost e h .any launch W)
    (outputOpen : 1 ∈ launch.descriptors)
    (stackRoom : 56 ≤ launch.stackBytes)
    {p : LambekSpec.Prog} (run : RawRunOutcome p [42] 7) :
    Correct x86Isa h .any .alone W (.ofList liveElf) launch
      (fun _ tr status => MatchesOrResourceAbort p tr status) := by
  obtain ⟨existsStart, all⟩ := liveCorrect ready outputOpen stackRoom
  refine ⟨existsStart, fun s start => ?_⟩
  obtain ⟨⟨defined, result⟩, ends⟩ := all s start
  refine ⟨⟨defined, fun t status reach done => ?_⟩, ends⟩
  obtain ⟨ok, out, eq⟩ := result t status reach done
  exact .inl ⟨[42], 7, run, ok, by simpa only [formatIoLog, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] using out, eq⟩

end LambekX86Proof.RuntimeWP
