import LambekX86Proof.ValFlatStackGuard

/-! The write loop of RuntimeIo, with the additional kernel facts
needed for the next stack fault. Retain them across short writes. -/
namespace LambekX86Proof.Flat.Stitch.Output
open X86 X86.User X86.User.Linux X86.Insn RuntimeWP StackFault

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

structure Sent (f : Footprint) (v y : V) : Prop extends IoFrame f v y where
  stack : y.kernel.stack = v.kernel.stack
  pending : y.kernel.pending = v.kernel.pending
  reserve : ∀ first, Reserve f v first → Reserve f y first
  guard : StackGuard v → StackGuard y

theorem Sent.trans {z : V} (h : Sent f v y) (k : Sent f y z) : Sent f v z :=
  ⟨h.toIoFrame.trans k.toIoFrame,k.stack.trans h.stack,k.pending.trans h.pending,
    fun j => k.reserve j ∘ h.reserve j,k.guard ∘ h.guard⟩

/- Specialization of X86.User.Linux.write_wp from X86Demo/ProofInfra/Proofs/Calls.lean
   (Copyright 2026 Anthropic PBC, Apache-2.0). A reliable reply carries no
   signal, so the kernel resumes with the original pending queue. -/
private theorem quietWrite {S : Scope} {u : UserRegs} {i : Nat} {fd start count : U64}
    {bytes : List Byte} {P : UserRegs → View interface State → Prop}
    (t : Transfer u.gpr 1#64 fd start count) (plain : v.kernel.Plain i)
    (found : v.kernel.Has i fd.toNat)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (size : count.toNat = bytes.length)
    (x : Exchange W goal i (.syscall .write [.value fd, .input bytes, .value count] false)
      (Linux.Sent bytes.length) v fun a after =>
        a.signal = none ∧ (after.kernel.Plain i → Resumed P (returned u a.result) after)) :
    KernelProgWp f S.linux W goal i P (syscall .any S i u) [] v := by
  refine systemCall_wp t.rax plain.unfiltered.1 rfl ?_
  obtain ⟨number, rfl, rfl, rfl, low⟩ := t
  rw [dispatch, callNumber, number]
  refine toWord_wp (perform_wp (use := .inCounted 2) (size ▸ refuses_held buffer :) ?_)
  erw [send_write low (plain.inherited _) found, size]
  have granted := (grants_one (S := S) buffer).pin (pins := []) rfl
  refine borrow_wp buffer ?_
  rw [List.append_nil, KernelProg.bind_assoc]
  refine handOver_wp plain granted rfl x fits_sent ?_
  rintro reply ⟨_, _, _⟩ _ rfl rfl ⟨quiet, post⟩
  show KernelProgWp _ _ _ _ _ _ (((forM _ (Option.toList _)).bind _).bind _) _ _
  rw [quiet]
  exact finish_wp (v := ⟨_, _, _⟩) plain granted (post plain)

/-- A successful write keeps the memory view and advances the trace by
the accepted prefix. Deschedule and resume through the Linux rule. -/
private theorem send (ready : ReadyHost e h A launch W)
    (ins : At view 503 2 (.far .syscall)) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 503) {bs : List Byte}
    (args : Transfer a.gpr 1#64 1#64 ptr len)
    (held : PointsTo v.kernel.space f v.mem .read ptr.toNat bs)
    (count : len.toNat = bs.length) (pos : 0 < len.toNat)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ b (y : V) n, Returns a (pc view imgBase 505) n b → 0 < n.toNat → n.toNat ≤ len.toNat →
      PreservesCallee a b → Sent f v y → y.mem = v.mem →
      (∃ tr, soloTraceOk tr = true ∧ y.trace = v.trace ++ tr) →
      output 1#64 y.trace = output 1#64 v.trace ++ bs.take n.toNat →
      Block h.config f W goal Q b y) : Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ t => t)
  intro σ p x after
  refine .call (ins.fetch code rip ready rfl) fun _ _ _ plain idle entry => ?_
  have anyHost : ReadyHost e h .any launch W := { ready with allocator := validAllocator_any }
  let q := Request.syscall .write [.value 1#64, .input bs, .value len] false
  have more : bs ≠ [] := List.length_pos_iff.mp (count ▸ pos)
  have transfer : transfers writeCalls 1#64 q = true := by
    change (true && bs.length != 0) = true
    simp [more]
  have ask : soloTraceOk [.request 0 q] = true :=
    Bool.and_eq_true_iff.mpr ⟨isSoloEvent_of_transfer transfer, rfl⟩
  refine quietWrite (args.call entry) idle idle.output held count ⟨permit _ ask, fun w _ =>
    (anyHost.world.due w 0 _ transfer).imp_right Or.inr, fun w _ _ =>
      anyHost.world.offered w 0 _ _ more count, ?_⟩
  rintro a sent ⟨w, w', _, reply⟩
  have ⟨moved, quiet⟩ := anyHost.world.reliable w 0 q a w' transfer reply
  change (a.result == 0#64 || isErrno a.result) = false at moved
  change a.signal = none at quiet
  obtain ⟨nz, ok⟩ := Bool.or_eq_false_iff.mp moved
  have trace : soloTraceOk [.request 0 q, .reply 0 q a] = true :=
    Bool.and_eq_true_iff.mpr ⟨isSoloEvent_of_transfer transfer,
      Bool.and_eq_true_iff.mpr ⟨isSoloEvent_of_transfer transfer, rfl⟩⟩
  have added : (v.answered 0 q a).trace = v.trace ++ [.request 0 q, .reply 0 q a] :=
    List.append_assoc v.trace [.request 0 q] [.reply 0 q a]
  have bound := sent.most.resolve_left (by simp [ok])
  refine ⟨added.symm ▸ permit _ trace, quiet, fun idle =>
    Program.back plain idle entry fun b back => after b _ (k b _ a.result back ?_
      (count.symm ▸ bound) (.back back) ⟨⟨rfl, rfl, rfl, rfl, rfl, fun heap => {heap with
        toQuiet := {heap.toQuiet with }}, id, id⟩, rfl, rfl, fun _ h => {h with }, fun h => {h with }⟩ rfl ⟨_, trace, added⟩
      (output_answered.trans ?_))⟩
  · simp [← BitVec.toNat_inj] at nz
    exact Nat.pos_of_ne_zero nz
  · rw [taken_write, ok]
    rfl

theorem pc_back (view : ElfView) (imgBase x y : Nat) :
    pc view imgBase (x + y) + -Bits.ofNat 64 y = pc view imgBase x := by
  rw [← pc_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

variable {n64 : U64}

private theorem sendAdvance (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 505 (ioEmit.drop 17) = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 505) (rax : a.gpr.get .rax = n64)
    (rsi : a.gpr.get .rsi = ptr) (rdx : a.gpr.get .rdx = len)
    (pos : 0 < n64.toNat) (small : n64.toNat < 2 ^ 63)
    (low : (pc view imgBase 498).toNat < 2 ^ 47)
    (k : ∀ b : IntRegs, b.gpr.get .rsi = ptr + n64 → b.gpr.get .rdx = len - n64 →
      b.gpr.get .rdi = a.gpr.get .rdi → b.gpr.get .rsp = a.gpr.get .rsp →
      PreservesCallee a b →
      ((len = n64 ∧ b.rip = pc view imgBase 524) ∨ (len ≠ n64 ∧ b.rip = pc view imgBase 498)) →
      Block h.config f W goal Q b v) : Block h.config f W goal Q a v := by
  obtain ⟨cmp, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨retry, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨test, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨stop, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨add, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨sub, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨again, bytes⟩ := checkScript_cons.mp bytes
  obtain ⟨finish, bytes⟩ := checkScript_cons.mp bytes
  have nz : n64 ≠ 0#64 := by intro eq; rw [eq] at pos; exact (Nat.lt_irrefl 0) pos
  have intr : n64 ≠ -4#64 := by intro eq; rw [eq] at small; exact (by decide : ¬ (-4#64).toNat < 2^63) small
  have sg : Bits.msb n64 = false := by
    change n64.getLsbD 63 = false
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    exact decide_eq_false (Nat.not_le.mpr small)
  have short : pc view imgBase 511 + -13#64 = pc view imgBase 498 := pc_back view imgBase 498 13
  have long : pc view imgBase 524 + -26#64 = pc view imgBase 498 := pc_back view imgBase 498 26
  have done : pc view imgBase 516 + 8#64 = pc view imgBase 524 := pc_add view imgBase 516 8
  have lowS : (pc view imgBase 511 + -13#64).toNat < 2 ^ 47 := by rw [short]; exact low
  have lowL : (pc view imgBase 524 + -26#64).toNat < 2 ^ 47 := by rw [long]; exact low
  have lowD : (pc view imgBase 516 + 8#64).toNat < 2 ^ 47 := by
    rw [done]
    exact At.low (n := 3) finish code
  refine .compute (cmp.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .cmp .b64 .rax (.imm (-4)) ?_
  have neq : (compareFlags (a.gpr.get .rax) (-4#64) a.flags).zf = false := by
    rw [WpEnv.cmp_zf, rax, beq_eq_false_iff_ne.mpr intr]
  refine .compute (retry.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf neq lowS (fun bad => Bool.false_ne_true bad |>.elim) fun _ => ?_
  refine .compute (test.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .test .b64 .rax (.reg (.low .rax)) fun flags z _ sign ov => ?_
  change flags.zf = (a.gpr.get .rax &&& a.gpr.get .rax == 0#64) at z
  change flags.sf = Bits.msb (a.gpr.get .rax &&& a.gpr.get .rax) at sign
  have cont : Cond.lessOrEqual.holds flags = false := by
    simp [Cond.holds, z, sign, rax, ov, nz, sg]
  refine .compute (stop.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf cont lowD (fun bad => Bool.false_ne_true bad |>.elim) fun _ => ?_
  refine .sets (add.fetch code rfl ready rfl) (.aluScalar .add .b64 .rsi (.reg (.low .rax))) fun f' =>
    .compute (sub.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .alu .sub .b64 .rdx (.reg (.low .rax)) fun _ => ?_
  have taken : (!(compareFlags (a.gpr.get .rdx) (a.gpr.get .rax) f').zf) = (!(len == n64)) := by
    rw [WpEnv.cmp_zf, rdx, rax]
  have addEq : a.gpr.get .rsi + a.gpr.get .rax = ptr + n64 := by rw [rsi, rax]
  have subEq : a.gpr.get .rdx - a.gpr.get .rax = len - n64 := by rw [rdx, rax]
  refine .compute (again.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf taken lowL (fun ne => ?_) (fun eq => ?_)
  · exact k _ addEq subEq rfl rfl (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)
      (.inr ⟨by simpa using ne, long⟩)
  · exact k _ addEq subEq rfl rfl (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)
      (.inl ⟨by simpa using eq, rfl⟩)

theorem sendLoop (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 498 (ioEmit.drop 15) = true)
    (code : Code view imgBase f v) (rip : a.rip = pc view imgBase 498)
    (rsp : a.gpr.get .rsp = sp - 32#64) (slot : ReturnSlot f v sp target)
    (fd : a.gpr.get .rdi = 1#64) (rsi : a.gpr.get .rsi = ptr) (rdx : a.gpr.get .rdx = len)
    {bs : List Byte} (held : PointsTo v.kernel.space f v.mem .read ptr.toNat bs)
    (count : len.toNat = bs.length) (pos : 0 < len.toNat) (endp : ptr.toNat + len.toNat ≤ taskSize)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ (b : IntRegs) (y : V), b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      PreservesCallee a b → Sent f v y → y.mem = v.mem →
      (∃ tr, soloTraceOk tr = true ∧ y.trace = v.trace ++ tr) →
      output 1#64 y.trace = output 1#64 v.trace ++ bs → Q b y) :
    Block h.config f W goal Q a v := by
  induction fuel : len.toNat using Nat.strongRecOn generalizing a v ptr len bs with
  | ind _ ih =>
    obtain ⟨nr, more⟩ := checkScript_cons.mp bytes
    obtain ⟨call, rest⟩ := checkScript_cons.mp more
    have low := At.low (n := 4) nr code
    have start := Nat.le_trans (Nat.le_add_right _ _) endp
    refine .sets (nr.fetch code rip ready rfl) .movImm32 fun _ =>
      send ready call code rfl ⟨rfl, ?_, rsi, rdx, start⟩ held count pos permit
        fun b y n back positive bound kept same mem tr out => ?_
    · exact congrArg Param.int.truncate fd
    have next : Code view imgBase f y := ⟨by rw [same.space, mem]; exact code.text, code.low⟩
    have saved : ReturnSlot f y sp target := { slot with held := by rw [same.space, mem]; exact slot.held }
    have small : n.toNat < 2^63 := by unfold taskSize pageBytes at endp; omega
    refine sendAdvance ready rest next back.rip back.rax (back.kept rsi rfl) (back.kept rdx rfl)
      positive small low fun c p l d s advance branch => ?_
    have ac : PreservesCallee a c :=
      .trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) (kept.trans advance)
    have stack := s.trans (back.kept rsp rfl)
    rcases branch with ⟨eq, atEnd⟩ | ⟨ne, again⟩
    · have full : bs.length ≤ n.toNat := by rw [← count, eq]; exact Nat.le_refl _
      rw [List.take_of_length_le full] at out
      obtain ⟨finish, tail⟩ := checkScript_cons.mp
        (show checkScript view 524 (ioEmit.drop 24) = true from
          (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp
            (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp
              (checkScript_cons.mp rest).2).2).2).2).2).2).2)
      have restored : c.gpr.get .rsp + 32#64 = sp := by rw [stack, BitVec.sub_add_cancel]
      exact .compute (finish.fetch next atEnd ready rfl) fun _ _ _ _ _ =>
        .addRsp 32 (doRet ready (checkScript_cons.mp tail).1 next rfl restored saved
          (k _ y rfl rfl (ac.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl)) same mem tr out))
    · have diff : len.toNat ≠ n.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq)
      have sub : (len - n).toNat = len.toNat - n.toNat :=
        BitVec.toNat_sub_of_not_usubOverflow (by simpa [BitVec.usubOverflow] using bound)
      have add : (ptr + n).toNat = ptr.toNat + n.toNat :=
        Nat.mod_eq_of_lt (by unfold taskSize pageBytes at endp; unfold Bits.toNat at endp bound; omega)
      obtain ⟨t, ok, trace⟩ := tr
      refine ih (len.toNat - n.toNat) (by omega) next again stack saved
        (d.trans (back.kept fd rfl)) p l (bs := bs.drop n.toNat) ?_ ?_ ?_ ?_ ?_ ?_ sub
      · rw [same.space, mem, add]; exact held.drop _
      · rw [sub, List.length_drop, count]
      · rw [sub]; omega
      · rw [sub, add]; omega
      · intro u good
        rw [trace, List.append_assoc]
        exact permit _ (soloTraceOk_append ok good)
      · rintro b' y' ret' sp' regs' space' mem' ⟨u, good, tr'⟩ out'
        refine k b' y' ret' sp' (ac.trans regs') (same.trans space') (mem'.trans mem)
          ⟨_, soloTraceOk_append ok good, by rw [tr', trace, List.append_assoc]⟩ ?_
        rw [out', out, List.append_assoc, List.take_append_drop]


end LambekX86Proof.Flat.Stitch.Output
