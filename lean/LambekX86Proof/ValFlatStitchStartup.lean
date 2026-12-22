import LambekX86Proof.ValFlatStackGuardInitial
import LambekX86Proof.ValFlatStackGuardGrow
import LambekX86Proof.ValFlatStackGuardReserve

/-! Startup keeps the Linux guard invariant across the first call, including growth. -/
namespace LambekX86Proof.Flat.Stitch.Startup
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP StackFault Start

def Frontier (v : V) (top : Nat) : Prop :=
  GuardPage v ∨ v.kernel.stack.low * pageBytes + pageBytes ≤ top

theorem frontier {v : V} (g : StackGuard v) (top : Nat) : Frontier v top := .inl g.guardPage

variable {view : ElfView} {imgBase off n first top : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface} {Q : Post} {target : U64}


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
    (u : LoadedStack view imgBase first f v top launch) {g : Gpr} {slot : Nat}
    (ins : At view off 7 (put g (ripSlot view slot (off+7))))
    (rip : a.rip = pc view imgBase off) (ok : slot % 8 = 0 ∧ slot+8 ≤ 32)
    (k : ∀ w, LoadedStack view imgBase first f w top launch → w.kernel = v.kernel → Above f v w (v.kernel.stack.low * pageBytes) →
      Block h.config f W goal Q {a with rip := pc view imgBase (off+7)} w) :
    Block h.config f W goal Q a v := by
  let p := Bits.ofNat 64 (imgBase + view.bssVaddr + slot)
  have low := u.low
  unfold taskSize pageBytes at low
  have before := Nat.le_trans u.before u.above
  have eq : p.toNat = imgBase + view.bssVaddr + slot := Nat.mod_eq_of_lt (by omega)
  have al := u.alignedBss
  have above := u.after
  obtain ⟨_, size, _, write⟩ := u.bss.slotBytes (j := p.toNat) 8 (by omega) (by omega)
  refine .compute (ins.fetch u.code rip ready rfl) fun _ _ _ pl rs =>
    .storeRip pl rs (ripAddress view imgBase slot (off+7)) ?_ ?_ write size
      (k _ (u.write p _ (by omega)) rfl ?_)
  · change p.toNat % 8 = 0; omega
  · change p.toNat < 2 ^ 47; omega
  intro kind la bs lo held
  have := u.before
  exact held.store_outside u.apart (.inr (by rw [toBytes8]; change p.toNat + 8 ≤ la; omega))

private theorem earlierLow (code : Code view imgBase f v) {j}
    (ins : At view off (n+1) i) (le : j ≤ off) : (pc view imgBase j).toNat < 2^47 := by
  have len := ins.1
  rw [List.length_take, List.length_drop] at len
  have := code.low
  unfold pc Bits.ofNat Bits.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt] <;> omega

private theorem alignStack (u : LoadedStack view imgBase first f v top launch)
    (rsp : a.gpr.get .rsp = stackAt top 0) : a.gpr.get .rsp &&& -16#64 = stackAt top 0 := by
  rw [rsp]
  apply BitVec.eq_of_toNat_eq
  have eq := roundDown (stackAt top 0) 16#64 ⟨4, rfl⟩
  change _ + (stackAt top 0).toNat % 16 = _ at eq
  have al : (stackAt top 0).toNat % 16 = 0 := by rw [u.addr]; exact u.aligned
  rw [al, Nat.add_zero] at eq
  exact eq

variable {main : Nat}

theorem prologue (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true)
    (u : LoadedStack view imgBase first f v top launch) (rip : a.rip = pc view imgBase 0)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (argc : PointsTo v.kernel.space f v.mem .read top (Bits.ofNat 64 launch.args.length).toBytes)
    (k : ∀ (b : IntRegs) w, b.rip = pc view imgBase 39 → b.gpr.get .rsp = stackAt top 0 →
      w.kernel = v.kernel → LoadedStack view imgBase first f w top launch →
      Block h.config f W goal Q b w) :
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
      (putBss ready u count rfl (by decide) fun _ first eq₁ _ =>
      .compute (argv.fetch first.code rfl ready rfl) fun _ _ _ _ _ =>
      .leaBase (putBss ready first args rfl (by decide) fun _ second eq₂ _ =>
      .compute (envp.fetch second.code rfl ready rfl) fun _ _ _ _ _ =>
      .leaSib (putBss ready second env rfl (by decide) fun _ third eq₃ _ =>
      .sets (align.fetch third.code rfl ready rfl) (.aluScalar .and .b64 .rsp (.imm (-16)))
        fun _ => k _ _ rfl (alignStack u rsp) (eq₃.trans (eq₂.trans eq₁)) third)))
  · rw [WpEnv.scalarAddr_base]; exact (BitVec.add_zero _).trans rsp
  · change (stackAt top 0).toNat % 8 = 0; omega

private theorem features (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true)
    (u : LoadedStack view imgBase first f v top launch) (room : v.kernel.stack.low * pageBytes + 16 ≤ top)
    (rip : a.rip = pc view imgBase 71)
    (rsp : a.gpr.get .rsp = stackAt top 8) (slot : ReturnSlot f v (stackAt top 8) target)
    (k : ∀ (b : IntRegs) w, b.rip = target → b.gpr.get .rsp = stackAt top 0 →
      (w.kernel.stack.low * pageBytes + 16 ≤ top) → LoadedStack view imgBase first f w top launch → w.kernel = v.kernel →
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
  have bound : v.kernel.stack.low * pageBytes ≤ (stackAt top 16).toNat :=
    (u.addr 16).symm ▸ Nat.le_sub_of_add_le room
  have next := u.write (stackAt top 16) (a.gpr.get .rbx)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) u.before) bound)
  have saved := slot.held.store_outside (more := (a.gpr.get .rbx).toBytes)
    (start := (stackAt top 16).toNat) u.apart (.inr (by rw [u.addr,u.addr,toBytes8]; omega))
  obtain ⟨_,tmp⟩ := u.slot 16 room (by decide)
  have rbx := tmp.saved u.apart (a.gpr.get .rbx)
  have ins : At view 71 1 (.stack (.push .b64 (.reg (.low .rbx)))) :=
    (checkScript_cons.mp bytes).1
  refine .compute (ins.fetch u.code rip ready rfl) fun _ _ _ pl rs =>
    .push pl rs tmp.aligned tmp.low (rsp.trans (u.up 8 (by decide)).symm) tmp.write tmp.size
      (probeFeatures ready bytes next.code low rfl fun c finish sp =>
        putBss ready next write finish (by decide) fun w final same frame => ?_)
  have hi : v.kernel.stack.low * pageBytes ≤ (stackAt top 8).toNat := by
    rw [u.addr]
    exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) room)
  have retSlot : ReturnSlot f w (stackAt top 8) target :=
    {slot with held := frame hi saved}
  exact .compute (pop.fetch final.code rfl ready rfl) fun _ _ _ pl rs =>
    .pop pl rs tmp.aligned tmp.low sp (frame bound rbx)
      (Block.seq (P := Block h.config f W goal Q) (doRet ready leave final.code rfl
        (u.up 8 (by decide)) retSlot (k _ w rfl (u.up 0 (by decide)) (by rw [same]; exact room) final same)) (fun _ _ proof => proof))

private theorem barrier (ready : ReadyHost e h .any launch W)
    (u : LoadedStack view imgBase first f v top launch)
    (ins : At view 56 2 (.far .syscall)) (rip : a.rip = pc view imgBase 56)
    (nr : a.gpr.get .rax = 324#64) (cmd : a.gpr.get .rdi = 16#64)
    (flags : a.gpr.get .rsi = 0#64)
    (k : ∀ (b : IntRegs) w, b.rip = pc view imgBase 58 → b.gpr.get .rsp = a.gpr.get .rsp →
      w.kernel = {v.kernel with barriers := 8 :: v.kernel.barriers} → LoadedStack view imgBase first f w top launch → Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ proof => proof)
  intro σ p x after
  refine .call (ins.fetch u.code rip ready rfl) fun user rcx r11 plain idle entry => ?_
  have regs : user.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  refine membarrier_wp ready idle u.filter (regs ▸ nr) (regs ▸ cmd) (regs ▸ flags) ?_
  let y := {v with kernel.barriers := 8 :: v.kernel.barriers}
  have next : LoadedStack view imgBase first f y top launch :=
    { u with
      code := {u.code with }
      heap := {u.heap with toQuiet := {u.heap.toQuiet with }}
      reserve := {u.reserve with }
      gap := fun h => {u.gap h with } }
  exact Program.back plain {idle with } entry fun b back =>
    after b y (k b y back.rip (back.kept (g := .rsp) rfl rfl) rfl next)


private theorem enterMain (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true) (exit : ExitCode view)
    (u : LoadedStack view imgBase first f v top launch) (room : v.kernel.stack.low * pageBytes + 16 ≤ top)
    (rip : a.rip = pc view imgBase 58)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (valid : (pc view imgBase main).toNat < 2 ^ 47)
    (run : ∀ (b : IntRegs) w, b.rip = pc view imgBase main → b.gpr.get .rsp = stackAt top 8 →
      w.kernel.stack.low * pageBytes + 16 ≤ top →
      LoadedStack view imgBase first f w top launch → ReturnSlot f w (stackAt top 8) (pc view imgBase 63) → w.kernel = v.kernel →
      Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  have more : checkScript view 58 ((startup view main).drop 12) = true := suffix_ok 12 bytes
  obtain ⟨invoke, _⟩ := checkScript_cons.mp more
  have low := fun j le => earlierLow (n := 4) (j := j) u.code exit.number le
  have dest : pc view imgBase 63 + (Bits.ofNat 64 main - 63) = pc view imgBase main := by
    change pc view imgBase 63 + (Bits.ofNat 64 main - 63#64) = _
    rw [← show pc view imgBase 0 + 63#64 = pc view imgBase 63 from pc_add _ _ 0 63,
      BitVec.add_assoc, BitVec.add_comm 63#64, BitVec.sub_add_cancel, pc_add, Nat.zero_add]
  obtain ⟨_,slot⟩ := u.slot 8 room (by decide)
  have before : imgBase + view.bssVaddr ≤ (stackAt top 8).toNat := by
    rw [u.addr]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) u.before)
      (Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) room))
  refine .compute (invoke.fetch u.code rip ready rfl) fun _ _ _ pl rs =>
    .call pl rs slot.aligned slot.low (rsp.trans (u.up 0 (by decide)).symm) slot.write slot.size
      (by rw [dest]; exact valid)
      (run _ _ dest rfl room (u.write _ _ before)
        ⟨slot.aligned,slot.low,slot.saved u.apart _,low 63 (by decide)⟩ rfl)


private theorem afterCall (beforeCall : StackGuard v) (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true)
    (feats : checkScript view 71 (initFeats view) = true) (exit : ExitCode view)
    (u : LoadedStack view imgBase first f v top launch)
    (valid : (pc view imgBase main).toNat < 2 ^ 47)
    (run : ∀ (b : IntRegs) (w : V), b.rip = pc view imgBase main → b.gpr.get .rsp = stackAt top 8 →
      w.kernel.stack.low * pageBytes + 16 ≤ top →
      LoadedStack view imgBase first f w top launch → ReturnSlot f w (stackAt top 8) (pc view imgBase 63) → StackGuard w →
      Block h.config f W goal Q b w)
    {b y} (out : Stored f v first top (stackAt top 8) (pc view imgBase 44)
      {a.set .rsp (stackAt top 8) with rip := pc view imgBase 44 + 27#64} b y) :
    Block h.config f W goal Q b y := by
  obtain ⟨z,path,rfl,rfl,_,held⟩ := out
  have guard : StackGuard z := path.elim (fun eq => eq.symm ▸ beforeCall)
    (beforeCall.grow u.heap)
  have started : LoadedStack view imgBase first f z top launch := by
    rcases path with rfl | grew
    · exact u
    exact u.grow grew
  have above := started.above
  have lt : z.kernel.stack.low * pageBytes < top := by
    apply Nat.lt_of_le_of_ne above
    intro eq
    have gap := started.gap eq.symm
    obtain ⟨_,found,_⟩ := held.head
    obtain ⟨_,mapped,_⟩ := lookupPage (v := z) found
    rw [gap.absent] at mapped
    contradiction
  have room := positiveRoom lt started.aligned
  have before : imgBase + view.bssVaddr ≤ (stackAt top 8).toNat := by
    rw [started.addr]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) started.before)
      (Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) room))
  have more : checkScript view 39 ((startup view main).drop 7) = true := suffix_ok 7 bytes
  obtain ⟨_,more⟩ := checkScript_cons.mp more
  obtain ⟨cmd,more⟩ := checkScript_cons.mp more
  obtain ⟨clearAt,more⟩ := checkScript_cons.mp more
  obtain ⟨nr,more⟩ := checkScript_cons.mp more
  obtain ⟨sysAt,_⟩ := checkScript_cons.mp more
  exact features ready feats (started.write _ _ before) room (pc_add _ _ 44 27) rfl
    ⟨u.probe.aligned,u.probe.low,held,earlierLow (n := 4) u.code exit.number (by decide)⟩
    fun _ w back restored slots init ker =>
    .sets (cmd.fetch init.code back ready rfl) .movImm32 fun _ =>
    .sets (clearAt.fetch init.code rfl ready rfl) .xor32 fun _ =>
    .sets (nr.fetch init.code rfl ready rfl) .movImm32 fun _ =>
    barrier ready init sysAt rfl rfl rfl rfl fun _ _ next same eq called =>
    enterMain ready bytes exit called (by rw [eq]; exact slots) next (same.trans restored) valid
      fun t y ip sp room state ret last =>
        run t y ip sp room state ret ((guard.barriers (8 :: z.kernel.barriers)).kernel (by
          rw [last,eq,ker]
          rfl))

open LambekBackend

theorem start {l : FlatLayout} {m : MSSAProg}
    {s : Closed interface State ω} {x : ProcessImage}
    (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (ready : ReadyHost e h .any launch W) (image : InitialImage view imgBase h launch s x)
    (safe : Safe view l m imgBase) :
    LinuxBlock h.config s.kernel.space.footprint W (Flat.goal view l m imgBase)
      (fun b y => MainEntry view l imgBase x.frames x.rsp launch s.kernel.space.footprint b y ∧
        StackGuard y) (intRegs x.regs) s.machine.view := by
  obtain ⟨entry,feats,exit⟩ := stubs ok eq
  have u := LoadedStack.initial image
  have rip : (intRegs x.regs).rip = pc view imgBase 0 := by
    change x.regs.rip = _
    rw [image.rip,pc,Nat.add_zero]
  have rsp : (intRegs x.regs).gpr.get .rsp = stackAt x.rsp 0 :=
    (BitVec.ofNat_toNat 64 (x.regs.gpr.get .rsp)).symm
  have more : checkScript view 39 ((startup view l.mainOff).drop 7) = true := suffix_ok 7 entry
  have invoke : At view 39 5 (.branch (.call .b64 27)) := (checkScript_cons.mp more).1
  let pre : Post := fun b y => b.rip = pc view imgBase 39 ∧ b.gpr.get .rsp = stackAt x.rsp 0 ∧
    y.kernel = s.machine.view.kernel ∧
    LoadedStack view imgBase x.frames s.kernel.space.footprint y x.rsp launch
  refine (LinuxBlock.ofBlock (prologue (Q := pre) ready entry u rip rsp image.argc
    (fun _ _ ip sp kern loaded => .done ⟨ip,sp,kern,loaded⟩))).seq ?_
  rintro b y ⟨here,stack,kern,started⟩
  have target : (pc view imgBase (39+5) + 27#64).toNat < 2^47 := by
    rw [show pc view imgBase (39+5) + 27#64 = pc view imgBase 71 from pc_add _ _ 44 27]
    exact At.low (checkScript_cons.mp feats).1 started.code
  have gp : StackGuard y := (StackGuard.initial image ready).kernel kern
  obtain ⟨t,init⟩ := safe.1 (fun _ => {})
  have blank : TraceRel y t.ioLog := by
    simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := init
    unfold TraceRel
    rw [started.silent]
    exact ⟨rfl,rfl⟩
  refine access (call_or_fault started.probe
    (Reached.abort (Reached.initial (view := view) (l := l) (m := m) (base := imgBase)
      (s := t) ⟨_,init⟩) blank) (invoke.fetch started.code here ready rfl)
    (stack.trans (started.up 0 (by decide)).symm) target) fun _ _ out =>
    .ofBlock (afterCall (a := b) gp ready entry feats exit started (entryLow ok eq started.code)
      (fun _ _ ip sp room state ret guard => .done ⟨⟨ip,sp,room,state,ret⟩,guard⟩) out)

end LambekX86Proof.Flat.Stitch.Startup
