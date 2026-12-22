import LambekX86Proof.RuntimeMap

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

/-- A write may change pending signals. Preserve the heap and policy
needed for subsequent calls even across a sequence of short writes. -/
structure IoFrame (f : Footprint) (v y : V) : Prop where
  space : y.kernel.space = v.kernel.space
  pages : y.kernel.pages = v.kernel.pages
  limits : y.kernel.spacePages = v.kernel.spacePages
  vdso : y.kernel.vdso = v.kernel.vdso
  filter : (y.kernel.task 0).seccomp = (v.kernel.task 0).seccomp
  heap : HeapReady v → HeapReady y
  spare : Spare f v → Spare f y
  apart : v.kernel.space.Apart → y.kernel.space.Apart

theorem IoFrame.trans {z : V} (h : IoFrame f v y) (k : IoFrame f y z) : IoFrame f v z :=
  ⟨k.space.trans h.space, k.pages.trans h.pages, k.limits.trans h.limits, k.vdso.trans h.vdso,
    k.filter.trans h.filter, k.heap ∘ h.heap, k.spare ∘ h.spare, k.apart ∘ h.apart⟩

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
      PreservesCallee a b → IoFrame f v y → y.mem = v.mem →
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
  refine write_wp (args.call entry) idle idle.output held count ⟨permit _ ask, fun w _ =>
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
  refine ⟨added.symm ▸ permit _ trace, by simp [quiet], fun pending idle =>
    Program.back plain idle entry fun b back => after b _ (k b _ a.result back ?_
      (count.symm ▸ bound) (.back back) ⟨rfl, rfl, rfl, rfl, rfl, fun heap => {heap with
        toQuiet := {heap.toQuiet with }}, id, id⟩ rfl ⟨_, trace, added⟩
      (output_answered.trans ?_))⟩
  · simp [← BitVec.toNat_inj] at nz
    exact Nat.pos_of_ne_zero nz
  · rw [taken_write, ok]
    rfl

private theorem pc_back (view : ElfView) (imgBase x y : Nat) :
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

private theorem sendLoop (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 498 (ioEmit.drop 15) = true)
    (code : Code view imgBase f v) (rip : a.rip = pc view imgBase 498)
    (rsp : a.gpr.get .rsp = sp - 32#64) (slot : ReturnSlot f v sp target)
    (fd : a.gpr.get .rdi = 1#64) (rsi : a.gpr.get .rsi = ptr) (rdx : a.gpr.get .rdx = len)
    {bs : List Byte} (held : PointsTo v.kernel.space f v.mem .read ptr.toNat bs)
    (count : len.toNat = bs.length) (pos : 0 < len.toNat) (endp : ptr.toNat + len.toNat ≤ taskSize)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ (b : IntRegs) (y : V), b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      PreservesCallee a b → IoFrame f v y → y.mem = v.mem →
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

/-- Stack bytes that can be used as scratch without touching the caller. -/
def Scratch (f : Footprint) (v : V) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∃ b : Byte,
    PointsTo v.kernel.space f v.mem .read j [b] ∧ PointsTo v.kernel.space f v.mem .write j [b]

def Above (f : Footprint) (v w : V) (lo : Nat) : Prop :=
  ∀ {kind la bs}, lo ≤ la → PointsTo v.kernel.space f v.mem kind la bs →
    PointsTo w.kernel.space f w.mem kind la bs

def Below (f : Footprint) (v w : V) (hi : Nat) : Prop :=
  ∀ {kind la bs}, la + List.length bs ≤ hi → PointsTo v.kernel.space f v.mem kind la bs →
    PointsTo w.kernel.space f w.mem kind la bs

structure Buffer (view : ElfView) (imgBase : Nat) (f : Footprint) (initial v : V)
    (sp ptr : U64) (tail : List Byte) : Prop where
  code : Code view imgBase f v
  below : imgBase + view.baseVaddr + view.textBytes.length ≤ sp.toNat - 32
  apart : v.kernel.space.Apart
  stack : 32 ≤ sp.toNat
  low : sp.toNat ≤ taskSize
  finish : ptr.toNat + tail.length = sp.toNat
  data : PointsTo v.kernel.space f v.mem .read ptr.toNat tail
  room : Scratch f v (sp.toNat - 32) ptr.toNat
  frame : Above f initial v sp.toNat
  lower : Below f initial v (sp.toNat - 32)
  io : IoFrame f initial v
  trace : v.trace = initial.trace

variable {initial : V} {tail : List Byte}

private theorem pushByte (ready : ReadyHost e h A launch W) {src : RegImm .b8}
    (ins : At view off n (.move (.mov .b8 (.mem (addr .rsi 0) src))))
    (rip : a.rip = pc view imgBase off) (dst : a.gpr.get .rsi = ptr - 1#64)
    (buf : Buffer view imgBase f initial v sp ptr tail) (space : tail.length < 32)
    {digit : Byte} (val : WpEnv.operand a.gpr src = digit)
    (k : ∀ w, Buffer view imgBase f initial w sp (ptr - 1#64) (digit :: tail) →
      Block h.config f W goal Q {a with rip := pc view imgBase (off + n)} w) :
    Block h.config f W goal Q a v := by
  let j := (ptr - 1#64).toNat
  have room := buf.stack
  have low := buf.low
  have finish := buf.finish
  have succ : j + 1 = ptr.toNat := by
    have pos : 1 ≤ ptr.toNat := by omega
    change (ptr - 1#64).toNat + 1 = ptr.toNat
    simp only [Bits.toNat, BitVec.toNat_sub, BitVec.toNat_ofNat] at pos ⊢
    omega
  have start : sp.toNat - 32 ≤ j := by omega
  obtain ⟨old, read, write⟩ := buf.room j start (by omega)
  have whereAt : WpEnv.scalarAddr {a with rip := pc view imgBase (off+n)}
      (.regs (some .rsi) none) 0 = ptr - 1#64 := by
    rw [WpEnv.scalarAddr_base]; exact (BitVec.add_zero _).trans dst
  have small : j < 2 ^ 47 := by unfold taskSize pageBytes at low; omega
  refine .compute (ins.fetch buf.code rip ready rfl) fun _ _ _ plain restart =>
    .storeMem plain restart (.inl rfl) whereAt small .b8 src (Nat.mod_one _) write rfl (k _ ?_)
  have one : (WpEnv.operand a.gpr src).toBytes = [digit] := by
    rw [val]
    simp [Bits.toBytes, Bits.lane, Bits.slice, Bits.zext, List.range_succ]
  change Buffer _ _ _ _ { v with mem := v.kernel.space.store v.mem j (WpEnv.operand a.gpr src).toBytes } _ _ _
  rw [one]
  refine ⟨⟨buf.code.text.store_outside buf.apart (.inl (Nat.le_trans buf.below start)),
    buf.code.low⟩, buf.below, buf.apart, room, low, ?_, ?_, ?_, ?_, ?_, buf.io.trans
      ⟨rfl, rfl, rfl, rfl, rfl, fun h => storeHeap h _ _, id, id⟩, buf.trace⟩
  · rw [List.length_cons]; change j + _ = _; omega
  · have head := read.store (bytes := [digit]) write buf.apart (Nat.le_refl _)
    have rest := buf.data.store_outside (more := [digit]) buf.apart (.inr (Nat.le_of_eq succ))
    exact PointsTo.append (bytes := [digit]) head (succ.symm ▸ rest)
  · intro j' lo hi
    obtain ⟨b, r, w⟩ := buf.room j' lo (by change j' < j at hi; omega)
    exact ⟨b, r.store_outside buf.apart (.inl hi), w.store_outside buf.apart (.inl hi)⟩
  · intro kind la bs hla held
    exact (buf.frame hla held).store_outside buf.apart (.inr (by change j + 1 ≤ la; omega))

  · intro kind la bs hla held
    exact (buf.lower hla held).store_outside buf.apart (.inl (Nat.le_trans hla start))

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
    (buf : Buffer view imgBase f initial v sp ptr tail)
    (fuel : Nat) (space : tail.length + fuel < 32) (fits : n < 10^(fuel+1))
    (k : ∀ (b : IntRegs) w p, b.rip = pc view imgBase 485 → b.gpr.get .rsp = sp - 32#64 →
      b.gpr.get .rsi = p → Buffer view imgBase f initial w sp p (decimalInto n tail) →
      (decimalInto n tail) ≠ [] → PreservesCallee a b → Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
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
        buf (by omega) (digitValue n) fun w next => ?_)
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
theorem rt_io_emit (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 447 ioEmit = true) (code : Code view imgBase f v)
    (rip : a.rip = pc view imgBase 447) (rsp : a.gpr.get .rsp = sp)
    (slot : ReturnSlot f v sp target) (x : UInt64) (arg : a.gpr.get .rdi = x.toBitVec)
    (low : sp.toNat ≤ taskSize) (stack : 32 ≤ sp.toNat)
    (room : Scratch f v (sp.toNat - 32) sp.toNat) (apart : v.kernel.space.Apart)
    (below : imgBase + view.baseVaddr + view.textBytes.length ≤ sp.toNat - 32)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ (b : IntRegs) (y : V), b.rip = target → b.gpr.get .rsp = sp + 8#64 →
      Code view imgBase f y → Above f v y sp.toNat → Below f v y (sp.toNat - 32) →
      PreservesCallee a b → IoFrame f v y → (∃ tr, soloTraceOk tr = true ∧ y.trace = v.trace ++ tr) →
      output 1#64 y.trace = output 1#64 v.trace ++ formatU64Decimal x → Q b y) :
    Block h.config f W goal Q a v := by
  obtain ⟨reserve, more⟩ := checkScript_cons.mp bytes
  obtain ⟨lea, more⟩ := checkScript_cons.mp more
  obtain ⟨newline, more⟩ := checkScript_cons.mp more
  obtain ⟨mov, more⟩ := checkScript_cons.mp more
  obtain ⟨ten, more⟩ := checkScript_cons.mp more
  have empty : Buffer view imgBase f v v sp sp [] :=
    ⟨code, below, apart, stack, low, rfl, .nil, room, fun _ h => h, fun _ h => h,
      ⟨rfl, rfl, rfl, rfl, rfl, id, id, id⟩, rfl⟩
  have dst : a.gpr.get .rsp - 32#64 + 31#64 = sp - 1#64 := by
    rw [rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have val : a.gpr.get .rdi = Bits.ofNat 64 x.toNat := arg.trans
    (BitVec.ofNat_toNat 64 x.toBitVec).symm
  refine .compute (reserve.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .subRsp 32 (.compute (lea.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .leaBase (pushByte ready newline rfl dst empty (by decide) (digit := 10#8) rfl fun w first =>
    .compute (mov.fetch first.code rfl ready rfl) fun _ _ _ _ _ =>
    .movScalar .b64 .rax (.reg (.low .rdi)) (.sets (ten.fetch first.code rfl ready rfl)
    .movImm32 fun _ => digits ready more rfl (congrArg (· - 32#64) rsp) rfl dst val
    x.toBitVec.isLt first 19 (by decide) (Nat.lt_trans x.toBitVec.isLt (by decide))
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
  have saved : ReturnSlot f y sp target := { slot with held := buf.frame (Nat.le_refl _) slot.held }
  refine .compute (top.fetch buf.code here ready rfl) fun _ _ _ _ _ =>
    .leaBase (.sets (sub.fetch buf.code rfl ready rfl)
      (.aluScalar .sub .b64 .rdx (.reg (.low .rsi))) fun _ =>
    .sets (one.fetch buf.code rfl ready rfl) .movImm32 fun _ =>
    sendLoop ready tail buf.code rfl stackAt saved rfl p diff buf.data count
      (count.symm ▸ List.length_pos_iff.mpr nonempty) (by rw [count, endp]; exact low) ?_ ?_)
  · rw [buf.trace]; exact permit
  · intro c z retAt rspAt loopRegs same mem tr out
    rw [buf.trace] at tr out
    refine k c z retAt rspAt ⟨?_, buf.code.low⟩ ?_ ?_
      (ab.trans (.trans (by rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl) loopRegs)) (buf.io.trans same) tr out
    · rw [same.space, mem]; exact buf.code.text
    · intro kind la bs lo held
      rw [same.space, mem]; exact buf.frame lo held
    · intro kind la bs hi held
      rw [same.space, mem]; exact buf.lower hi held

end LambekX86Proof.RuntimeWP
