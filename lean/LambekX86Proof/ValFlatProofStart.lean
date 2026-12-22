import LambekX86Proof.ValFlatBlock

/-! Framed variant of RuntimeStart. Stop immediately after the call to main.
This allows either a finite postcondition or a cut for a cyclic proof.
Retain the read-only segment and the entire mapped stack across the probe. -/
namespace LambekX86Proof.Flat.Start
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP

variable {view : ElfView} {imgBase off n bottom top : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface} {Q : Post} {target : U64}

structure Framed (view : ElfView) (imgBase bottom : Nat) (f : Footprint)
    (v : V) (top : Nat) (launch : Launch) : Prop extends Entry view imgBase f v top launch where
  stack : Scratch f v bottom top
  ro : ∀ off addr bs, view.roRange = some (off,addr,bs) →
    addr + bs.length ≤ view.bssVaddr ∧
    PointsTo v.kernel.space f v.mem .read (imgBase + addr) bs

theorem Framed.write (u : Framed view imgBase bottom f v top launch) (p w : U64)
    (above : imgBase + view.bssVaddr ≤ p.toNat) :
    Framed view imgBase bottom f (storeAt v p w) top launch := by
  refine ⟨u.toEntry.store p w (Nat.le_trans u.after above), u.stack.changeMem _, ?_⟩
  intro off addr bs eq
  obtain ⟨le,held⟩ := u.ro _ _ _ eq
  exact ⟨le,held.store_outside u.apart (.inl (by omega))⟩

theorem Framed.stackWrite (u : Framed view imgBase bottom f v top launch)
    (depth : Nat) (le : depth ≤ 56) (w : U64) :
    Framed view imgBase bottom f (storeAt v (stackAt top depth) w) top launch :=
  u.write _ w (by rw [u.addr]; have := u.before; omega)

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
    (u : Framed view imgBase bottom f v top launch) {g : Gpr} {slot : Nat}
    (ins : At view off 7 (put g (ripSlot view slot (off+7))))
    (rip : a.rip = pc view imgBase off) (ok : slot % 8 = 0 ∧ slot+8 ≤ 32)
    (k : ∀ w, Framed view imgBase bottom f w top launch → Above f v w (top-56) →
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
      (k _ (u.write p _ (by omega)) ?_)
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

theorem framedFeats (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true)
    (u : Framed view imgBase bottom f v top launch) (rip : a.rip = pc view imgBase 71)
    (rsp : a.gpr.get .rsp = stackAt top 8) (slot : ReturnSlot f v (stackAt top 8) target)
    (k : ∀ (b : IntRegs) w, b.rip = target → b.gpr.get .rsp = stackAt top 0 →
      b.gpr.get .rbx = a.gpr.get .rbx → Framed view imgBase bottom f w top launch →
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
  have next := u.stackWrite 16 (by decide) (a.gpr.get .rbx)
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
    (u : Framed view imgBase bottom f v top launch)
    (ins : At view 56 2 (.far .syscall)) (rip : a.rip = pc view imgBase 56)
    (nr : a.gpr.get .rax = 324#64) (cmd : a.gpr.get .rdi = 16#64)
    (flags : a.gpr.get .rsi = 0#64)
    (k : ∀ (b : IntRegs) w, b.rip = pc view imgBase 58 → b.gpr.get .rsp = a.gpr.get .rsp →
      Framed view imgBase bottom f w top launch → Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ proof => proof)
  intro σ p x after
  refine .call (ins.fetch u.code rip ready rfl) fun user rcx r11 plain idle entry => ?_
  have regs : user.gpr = (a.gpr.set .rcx rcx).set .r11 r11 := congrArg IntRegs.gpr entry
  refine membarrier_wp ready idle u.filter (regs ▸ nr) (regs ▸ cmd) (regs ▸ flags) ?_
  let y := {v with kernel.barriers := 8 :: v.kernel.barriers}
  have next : Framed view imgBase bottom f y top launch :=
    { u with toEntry := {u.toEntry with
        toStackRoom := {u.toStackRoom with code := {u.code with }},
        heap := {u.heap with toQuiet := {u.heap.toQuiet with }}} }
  exact Program.back plain {idle with } entry fun b back =>
    after b y (k b y back.rip (back.kept (g := .rsp) rfl rfl) next)

private theorem alignStack (u : Framed view imgBase bottom f v top launch)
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
    (u : Framed view imgBase bottom f v top launch) (rip : a.rip = pc view imgBase 0)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (argc : PointsTo v.kernel.space f v.mem .read top (Bits.ofNat 64 launch.args.length).toBytes)
    (k : ∀ (b : IntRegs) w, b.rip = pc view imgBase 39 → b.gpr.get .rsp = stackAt top 0 →
      Framed view imgBase bottom f w top launch → Block h.config f W goal Q b w) :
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

private theorem enterMain (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true) (exit : ExitCode view)
    (u : Framed view imgBase bottom f v top launch) (rip : a.rip = pc view imgBase 58)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (valid : (pc view imgBase main).toNat < 2 ^ 47)
    (run : ∀ (b : IntRegs) w, b.rip = pc view imgBase main → b.gpr.get .rsp = stackAt top 8 →
      Framed view imgBase bottom f w top launch → ReturnSlot f w (stackAt top 8) (pc view imgBase 63) →
      Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  have more : checkScript view 58 ((startup view main).drop 12) = true := suffix_ok 12 bytes
  obtain ⟨invoke, _⟩ := checkScript_cons.mp more
  have low := fun j le => earlierLow (n := 4) (j := j) u.code exit.number le
  have dest : pc view imgBase 63 + (Bits.ofNat 64 main - 63) = pc view imgBase main := by
    change pc view imgBase 63 + (Bits.ofNat 64 main - 63#64) = _
    rw [← show pc view imgBase 0 + 63#64 = pc view imgBase 63 from pc_add _ _ 0 63,
      BitVec.add_assoc, BitVec.add_comm 63#64, BitVec.sub_add_cancel, pc_add, Nat.zero_add]
  refine doCall ready u.toStackRoom invoke rip rsp (by decide)
      (low 63 (by decide)) dest valid fun b start sp _ _ _ retSlot =>
    run b _ start sp (u.stackWrite 8 (by decide) _) retSlot

theorem startToMain (ready : ReadyHost e h .any launch W)
    (bytes : checkScript view 0 (startup view main) = true)
    (feats : checkScript view 71 (initFeats view) = true) (exit : ExitCode view)
    (u : Framed view imgBase bottom f v top launch) (rip : a.rip = pc view imgBase 0)
    (rsp : a.gpr.get .rsp = stackAt top 0)
    (argc : PointsTo v.kernel.space f v.mem .read top (Bits.ofNat 64 launch.args.length).toBytes)
    (valid : (pc view imgBase main).toNat < 2 ^ 47)
    (run : ∀ (b : IntRegs) w, b.rip = pc view imgBase main → b.gpr.get .rsp = stackAt top 8 →
      Framed view imgBase bottom f w top launch → ReturnSlot f w (stackAt top 8) (pc view imgBase 63) →
      Block h.config f W goal Q b w) :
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
    framedFeats ready feats (started.stackWrite 8 (by decide) _) atInit sp slot
      fun _ _ back restored _ init =>
    .sets (cmd.fetch init.code back ready rfl) .movImm32 fun _ =>
    .sets (clearAt.fetch init.code rfl ready rfl) .xor32 fun _ =>
    .sets (nr.fetch init.code rfl ready rfl) .movImm32 fun _ =>
    barrier ready init sysAt rfl rfl rfl rfl fun _ _ next same called =>
    enterMain ready bytes exit called next (same.trans restored) valid run

variable {s : Closed interface State ω} {x : ProcessImage}

/-- Use the actual stack mapping, even if the guaranteed launch budget
is smaller. Scratch ownership extends to the bottom of the mapped pages. -/
theorem Framed.initial (i : InitialImage view imgBase h launch s x)
    (room : x.stackLow * pageBytes + 56 ≤ x.rsp) :
    Framed view imgBase (x.stackLow * pageBytes) s.kernel.space.footprint
      s.machine.view x.rsp launch := by
  obtain ⟨layout, laid⟩ := i.stack
  obtain ⟨_, read⟩ := laid.holdsArgBlock
  have nz : 0 < (Stack.argBlock layout.stringsAddr launch.args launch.env x.auxv).length := by
    simp [Stack.argBlock, toBytes8]; omega
  have atZero := (read 0 nz).trans (List.getElem?_eq_getElem nz)
  have hi : x.rsp < x.stackTop := by
    change (if (Bits.ofNat 64 (x.rsp + 0)).toNat <ᵇ x.stackTop then _ else none) = some _ at atZero
    have h := (Option.ite_none_right_eq_some.mp atZero).1
    rw [Nat.add_zero, ProcessImage.rsp, Bits.ofNat, Bits.toNat, BitVec.ofNat_toNat] at h
    exact ltb_iff.mp h
  have stack : Scratch s.kernel.space.footprint s.machine.view
      (x.stackLow * pageBytes) x.rsp := by
    change Scratch s.machine.kernel.space.footprint s.machine.view _ _
    rw [i.machine]
    have apart := i.apart
    change s.machine.kernel.space.Apart at apart
    rw [i.machine] at apart
    intro j lo lt
    have mapped := i.valid.stack j lo (Nat.lt_trans lt hi)
    obtain ⟨a, read, r⟩ := mapped.address (kind := .read) apart rfl
    obtain ⟨b, write, w⟩ := mapped.address (kind := .write) apart rfl
    cases AddressSpace.address_unique read write
    exact ⟨x.contents.get a, .cons read rfl r .nil, .cons write rfl w .nil⟩
  have low : x.rsp ≤ taskSize := by
    obtain ⟨_,found⟩ := i.valid.stack x.rsp (Nat.le_trans (Nat.le_add_right _ _) room) hi
    have := i.valid.low _ (Option.isSome_iff_exists.mpr ⟨_,found⟩)
    unfold taskSize pageBytes userPages at *
    omega
  refine ⟨?_,stack,fun off addr bs eq => ⟨(i.parsed.data off addr bs eq).2.2.2.2.2.2,
    i.ro off addr bs eq⟩⟩
  have after : imgBase + view.baseVaddr + view.textBytes.length ≤ imgBase + view.bssVaddr := by
    rw [i.parsed.size, Nat.add_assoc]
    exact Nat.add_le_add_left i.parsed.afterText _
  have before := i.belowStack
  have heap := initialHeap i
  refine ⟨⟨⟨i.text, i.low⟩, i.apart, i.rsp, low, by omega, fun j lo lt => stack j (Nat.le_trans (Nat.le_sub_of_add_le room) lo) lt⟩,
    heap, initialSpare _ heap, ?_, rfl, ?_, ?_, after, by omega⟩
  · rw [i.machine]; rfl
  · intro j lo lt
    let k := j - (imgBase + view.bssVaddr)
    have eq : imgBase + view.bssVaddr + k = j := by unfold k; omega
    have atK : (List.replicate 32 0#8)[k]? = some 0#8 := by
      rw [List.getElem?_replicate, ite_eq_left (show k < 32 by unfold k; omega)]
    obtain ⟨a, r, val, allow⟩ := i.readBss.byte k _ atK
    obtain ⟨b, w, val', perm⟩ := i.writeBss.byte k _ atK
    rw [eq] at r w
    exact ⟨_, .cons r val allow .nil, .cons w val' perm .nil⟩
  · have := i.aligned
    have := i.parsed.aligned
    unfold pageBytes at *
    omega

private def smallLaunch : Launch :=
  ⟨[], List.replicate 422 [], [], 12288#64, [], 0, 0, fun _ _ => none,
    .ofList [], false, [1], false, none, [], false⟩

/-- Validity of a launch does not imply the stack premise of initialEntry. -/
theorem shortStack {e h launch} {ω : Type} {W : World interface ω}
    (ready : ReadyHost e h .any launch W) :
    ∃ l, ReadyHost e h .any l W ∧ 1 ∈ l.descriptors ∧ l.stackBytes < 56 := by
  have facts : smallLaunch.valid = true ∧ smallLaunch.stackBytes = 37 := by decide +kernel
  exact ⟨smallLaunch, ⟨ready.host,ready.allocator,facts.1,fun _ _ _ => rfl,ready.world⟩,
    .head _, by rw [facts.2]; decide⟩

end LambekX86Proof.Flat.Start
