import LambekX86Proof.RuntimeImage
import LambekX86Proof.RuntimeAlign
import LambekX86Proof.RuntimeFeats

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {top : Nat}

private theorem ripAddress (view : ElfView) (imgBase slot next : Nat) :
    pc view imgBase next + (Bits.ofNat 64 (view.bssVaddr + slot) -
      Bits.ofNat 64 (view.baseVaddr + view.entryOff + next)) =
      Bits.ofNat 64 (imgBase + view.bssVaddr + slot) := by
  have eq : pc view imgBase next =
      Bits.ofNat 64 imgBase + Bits.ofNat 64 (view.baseVaddr + view.entryOff + next) := by
    simp only [pc, Bits.ofNat, BitVec.ofNat_add, BitVec.add_assoc]
  rw [eq, BitVec.add_assoc, BitVec.add_comm (Bits.ofNat 64 (view.baseVaddr + view.entryOff + next)),
    BitVec.sub_add_cancel, Bits.ofNat, Bits.ofNat, ← BitVec.ofNat_add, Nat.add_assoc]

/-- RIP-relative stores can change the BSS but preserve the entire stack. -/
private theorem putBss (ready : ReadyHost e h A launch W)
    (u : Entry view imgBase f v top launch) {g : Gpr} {slot : Nat}
    (ins : At view off 7 (put g (ripSlot view slot (off+7))))
    (rip : a.rip = pc view imgBase off) (ok : slot % 8 = 0 ∧ slot+8 ≤ 32)
    (k : ∀ w, Entry view imgBase f w top launch → Above f v w (top-56) →
      Block h.config f W goal Q {a with rip := pc view imgBase (off+7)} w) :
    Block h.config f W goal Q a v := by
  let p := Bits.ofNat 64 (imgBase + view.bssVaddr + slot)
  have low := u.low
  unfold taskSize pageBytes at low
  have before := u.before
  have eq : p.toNat = imgBase + view.bssVaddr + slot := Nat.mod_eq_of_lt (by omega)
  have al := u.alignedBss
  have above := u.after
  obtain ⟨_, size, _, write⟩ := u.bss.slotBytes (j := p.toNat) 8 (by omega) (by omega)
  refine .compute (ins.fetch u.code rip ready rfl) fun _ _ _ pl rs =>
    .storeRip pl rs (ripAddress view imgBase slot (off+7)) ?_ ?_ write size
      (k _ (u.store p _ (by omega)) ?_)
  · change p.toNat % 8 = 0; omega
  · change p.toNat < 2 ^ 47; omega
  intro kind la bs lo held
  exact held.store_outside u.apart (.inr (by rw [toBytes8]; change p.toNat + 8 ≤ la; omega))

private theorem earlierLow (code : Code view imgBase f v) {j}
    (ins : At view off (n+1) i) (le : j ≤ off) : (pc view imgBase j).toNat < 2^47 := by
  have len := ins.1
  rw [List.length_take, List.length_drop] at len
  have := code.low
  unfold pc Bits.ofNat Bits.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega

theorem rt_init_feats (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true)
    (u : Entry view imgBase f v top launch) (rip : a.rip = pc view imgBase 71)
    (rsp : a.gpr.get .rsp = stackAt top 8) (slot : ReturnSlot f v (stackAt top 8) target)
    (k : ∀ (b : IntRegs) w, b.rip = target → b.gpr.get .rsp = stackAt top 0 →
      b.gpr.get .rbx = a.gpr.get .rbx → Entry view imgBase f w top launch →
      Block h.config f W goal Q b w) : Block h.config f W goal Q a v := by
  have more := suffix_ok 55 bytes
  simp only [initFeats, flag, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reduceAdd, show (Gpr.rcx == Gpr.r10) = false from rfl,
    show (Gpr.r10 == Gpr.r10) = true from rfl, Bool.false_eq_true, ↓reduceIte] at more
  obtain ⟨write, more⟩ := checkScript_cons.mp more
  obtain ⟨pop, more⟩ := checkScript_cons.mp more
  obtain ⟨leave, _⟩ := checkScript_cons.mp more
  have low := fun j le => earlierLow (n := 6) (j := j) u.code write le
  have next := u.store (stackAt top 16) (a.gpr.get .rbx) (u.above _ (by decide))
  have saved := u.aboveStore 8 (by decide) (a.gpr.get .rbx) (Nat.le_refl _) slot.held
  obtain ⟨_, tmp⟩ := u.slot 16 (by decide)
  refine doPush ready u.toStackRoom (checkScript_cons.mp bytes).1 rip rsp (by decide)
    fun b here stack _ rbx =>
    probeFeatures ready bytes next.code low here fun c finish sp =>
    putBss ready next write finish (by decide) fun w final frame => ?_
  have hi (d : Nat) (le : d ≤ 56) : top-56 ≤ (stackAt top d).toNat := by rw [u.addr]; omega
  have retSlot : ReturnSlot f w (stackAt top 8) target :=
    {slot with held := frame (hi 8 (by decide)) saved}
  exact .compute (pop.fetch final.code rfl ready rfl) fun _ _ _ pl rs =>
    .pop pl rs tmp.aligned tmp.low (sp.trans stack) (frame (hi 16 (by decide)) rbx)
      (Block.seq (P := Block h.config f W goal Q) (doRet ready leave final.code rfl
        (u.up 8 (by decide)) retSlot (k _ w rfl (u.up 0 (by decide)) rfl final))
          (fun _ _ proof => proof))

/-- The modeled Linux rule registers the barrier. No continuation tests RAX. -/
private theorem barrier (ready : ReadyHost e h .any launch W)
    (u : Entry view imgBase f v top launch)
    (ins : At view 56 2 (.far .syscall)) (rip : a.rip = pc view imgBase 56)
    (nr : a.gpr.get .rax = 324#64) (cmd : a.gpr.get .rdi = 16#64)
    (flags : a.gpr.get .rsi = 0#64)
    (k : ∀ (b : IntRegs) w, b.rip = pc view imgBase 58 → b.gpr.get .rsp = a.gpr.get .rsp →
      Entry view imgBase f w top launch → Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ proof => proof)
  intro σ p x after
  refine .call (ins.fetch u.code rip ready rfl) fun user rcx r11 plain idle entry => ?_
  have regs : user.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  refine membarrier_wp ready idle u.filter (regs ▸ nr) (regs ▸ cmd) (regs ▸ flags) ?_
  let y := {v with kernel.barriers := 8 :: v.kernel.barriers}
  have next : Entry view imgBase f y top launch :=
    {u with toStackRoom := {u.toStackRoom with code := {u.code with }},
            heap := {u.heap with toQuiet := {u.heap.toQuiet with }}}
  exact Program.back plain {idle with } entry fun b back =>
    after b y (k b y back.rip (back.kept (g := .rsp) rfl rfl) next)

private theorem alignStack (u : Entry view imgBase f v top launch)
    (rsp : a.gpr.get .rsp = stackAt top 0) : a.gpr.get .rsp &&& -16#64 = stackAt top 0 := by
  rw [rsp]
  apply BitVec.eq_of_toNat_eq
  have eq := roundDown (stackAt top 0) 16#64 ⟨4, rfl⟩
  change _ + (stackAt top 0).toNat % 16 = _ at eq
  have al : (stackAt top 0).toNat % 16 = 0 := by rw [u.addr]; exact u.aligned
  rw [al, Nat.add_zero] at eq
  exact eq

variable {main : Nat}

private theorem prologue (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true)
    (u : Entry view imgBase f v top launch) (rip : a.rip = pc view imgBase 0)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (argc : PointsTo v.kernel.space f v.mem .read top (Bits.ofNat 64 launch.args.length).toBytes)
    (k : ∀ (b : IntRegs) w, b.rip = pc view imgBase 39 → b.gpr.get .rsp = stackAt top 0 →
      Entry view imgBase f w top launch → Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  obtain ⟨load, more⟩ := checkScript_cons.mp bytes
  obtain ⟨count, more⟩ := checkScript_cons.mp more
  obtain ⟨argv, more⟩ := checkScript_cons.mp more
  obtain ⟨args, more⟩ := checkScript_cons.mp more
  obtain ⟨envp, more⟩ := checkScript_cons.mp more
  obtain ⟨env, more⟩ := checkScript_cons.mp more
  obtain ⟨align, _⟩ := checkScript_cons.mp more
  have low := u.low
  unfold taskSize pageBytes at low
  have al := u.aligned
  have exactAddr : (stackAt top 0).toNat = top := u.addr _
  rw [← exactAddr] at argc
  refine .compute (load.fetch u.code rip ready rfl) fun _ _ _ pl rs =>
    .loadMem pl rs (.inr rfl) ?_ (by omega) .b64 ?_ argc
      (putBss ready u count rfl (by decide) fun _ first _ =>
      .compute (argv.fetch first.code rfl ready rfl) fun _ _ _ _ _ =>
      .leaBase (putBss ready first args rfl (by decide) fun _ second _ =>
      .compute (envp.fetch second.code rfl ready rfl) fun _ _ _ _ _ =>
      .leaSib (putBss ready second env rfl (by decide) fun _ third _ =>
      .sets (align.fetch third.code rfl ready rfl) (.aluScalar .and .b64 .rsp (.imm (-16)))
        fun _ => k _ _ rfl (alignStack u rsp) third)))
  · rw [WpEnv.scalarAddr_base]; exact (BitVec.add_zero _).trans rsp
  · change (stackAt top 0).toNat % 8 = 0; omega

def MainPost (view : ElfView) (imgBase : Nat) (f : Footprint) (top : Nat)
    (goal : TraceSpec interface) : Post := fun b y =>
  b.rip = pc view imgBase 63 ∧ b.gpr.get .rsp = stackAt top 0 ∧ Code view imgBase f y ∧
  goal.post y.trace (.exited ((b.gpr.get .rax).slice 0 8))

/-- Continuation after SYS_membarrier. This also covers a refusal such as
ENOSYS with the incoming memory and kernel state. RAX is unconstrained. -/
theorem afterBarrier (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true) (exit : ExitCode view)
    (u : Entry view imgBase f v top launch) (rip : a.rip = pc view imgBase 58)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (valid : (pc view imgBase main).toNat < 2 ^ 47)
    (run : ∀ (b : IntRegs) w, b.rip = pc view imgBase main → b.gpr.get .rsp = stackAt top 8 →
      Entry view imgBase f w top launch → ReturnSlot f w (stackAt top 8) (pc view imgBase 63) →
      Block h.config f W goal (MainPost view imgBase f top goal) b w) :
    Block h.config f W goal Q a v := by
  have more : checkScript view 58 ((startup view main).drop 12) = true := suffix_ok 12 bytes
  obtain ⟨invoke, more⟩ := checkScript_cons.mp more
  obtain ⟨mov, more⟩ := checkScript_cons.mp more
  obtain ⟨jump, _⟩ := checkScript_cons.mp more
  have low := fun j le => earlierLow (n := 4) (j := j) u.code exit.number le
  have dest : pc view imgBase 63 + (Bits.ofNat 64 main - 63) = pc view imgBase main := by
    change pc view imgBase 63 + (Bits.ofNat 64 main - 63#64) = _
    rw [← show pc view imgBase 0 + 63#64 = pc view imgBase 63 from pc_add _ _ 0 63,
      BitVec.add_assoc, BitVec.add_comm 63#64, BitVec.sub_add_cancel, pc_add, Nat.zero_add]
  refine doCall ready u.toStackRoom invoke rip rsp (by decide)
      (low 63 (by decide)) dest valid fun b start sp _ _ _ retSlot =>
    .seq (run b _ start sp (u.store _ _ (u.above 8 (by decide))) retSlot) ?_
  rintro c y ⟨atMov, _, code, out⟩
  have jumpLow : (pc view imgBase 71 + 247#64).toNat < 2^47 := by
    rw [show pc view imgBase 71 + 247#64 = _ from pc_add view imgBase 71 247]
    exact low _ (by decide)
  exact .compute (mov.fetch code atMov ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rdi (.reg (.low .rax)) (.compute (jump.fetch code rfl ready rfl)
      fun _ _ _ _ _ => .jmp jumpLow (rt_exit ready exit code (pc_add _ _ 71 247) out Q))

theorem startWP (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true)
    (feats : checkScript view 71 (initFeats view) = true) (exit : ExitCode view)
    (u : Entry view imgBase f v top launch) (rip : a.rip = pc view imgBase 0)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (argc : PointsTo v.kernel.space f v.mem .read top (Bits.ofNat 64 launch.args.length).toBytes)
    (valid : (pc view imgBase main).toNat < 2 ^ 47)
    (run : ∀ (b : IntRegs) w, b.rip = pc view imgBase main → b.gpr.get .rsp = stackAt top 8 →
      Entry view imgBase f w top launch → ReturnSlot f w (stackAt top 8) (pc view imgBase 63) →
      Block h.config f W goal (MainPost view imgBase f top goal) b w) :
    Block h.config f W goal Q a v := by
  have more : checkScript view 39 ((startup view main).drop 7) = true := suffix_ok 7 bytes
  obtain ⟨call, more⟩ := checkScript_cons.mp more
  obtain ⟨cmd, more⟩ := checkScript_cons.mp more
  obtain ⟨clearAt, more⟩ := checkScript_cons.mp more
  obtain ⟨nr, more⟩ := checkScript_cons.mp more
  obtain ⟨sysAt, more⟩ := checkScript_cons.mp more
  have low := fun j le => earlierLow (n := 4) (j := j) u.code exit.number le
  refine prologue ready bytes u rip rsp argc fun _ first here stack started =>
    doCall ready started.toStackRoom call here stack (by decide) (low 44 (by decide))
      (pc_add _ _ 44 27) (low 71 (by decide)) fun _ atInit sp _ _ _ slot =>
    rt_init_feats ready feats (started.store _ _ (started.above 8 (by decide))) atInit sp slot
      fun _ _ back restored _ init =>
    .sets (cmd.fetch init.code back ready rfl) .movImm32 fun _ =>
    .sets (clearAt.fetch init.code rfl ready rfl) .xor32 fun _ =>
    .sets (nr.fetch init.code rfl ready rfl) .movImm32 fun _ =>
    barrier ready init sysAt rfl rfl rfl rfl fun _ _ next same called =>
    afterBarrier ready bytes exit called next (same.trans restored) valid run

end LambekX86Proof.RuntimeWP
