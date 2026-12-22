import LambekX86Proof.RuntimeExitFree

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

open WpEnv

/-- CPUID is evaluated at the current CPU, with an ordinary initial state. -/
private theorem probe (ready : ReadyHost e h A launch W) (code : Code view imgBase f v)
    (ins : At view off 2 (.system .cpuid)) (rip : a.rip = pc view imgBase off)
    {leaf : Nat} (eax : (lowBitsOf .b32 a.gpr .rax).toNat = leaf)
    (known : leaf = 0 ∨ leaf = 1 ∨ leaf = 7)
    (present : ∀ j, leaf ≤ (h.config.cfg.cpu j).lastLeaf 0)
    (k : ∀ j hidden, (∀ g ∈ hidden, MayHide leaf
      (subleafFor leaf (lowBitsOf .b32 a.gpr .rcx).toNat) g) →
      Block h.config f W goal Q (cpuidRegs {a with rip := pc view imgBase (off+2)}
        (List.foldl CpuidResult.without (featureLeaf (h.config.cfg.cpu j) h.config leaf
          (subleafFor leaf (lowBitsOf .b32 a.gpr .rcx).toNat)) hidden)) v) :
    Block h.config f W goal Q a v := by
  refine .step (P := Block h.config f W goal Q) ?_ (fun _ _ t => t)
  intro σ p x after
  refine .compute (ins.fetch code rip ready rfl) fun _ j _ o _ _ => ?_
  exact .cpuid ready.host.config ⟨j, rfl⟩ o eax rfl known (present j)
    fun hidden ok => after _ _ (k j hidden ok)

private theorem zeroLeaf {hidden : List Feature} (ok : ∀ g ∈ hidden, MayHide 0 0 g) :
    hidden = [] := by
  cases hidden with
  | nil => rfl
  | cons g gs =>
    have ⟨mem, eq, _⟩ := ok g (.head _)
    change g ∈ [Feature.speedStep, .monitor, .mwait, .nx, .turbo, .rdseed, .hle, .rtm,
      .hle, .rtm] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

private theorem narrow (x : Bits 32) : Bits.zext 32 (Bits.zext 64 x) = x := by
  simp [Bits.zext]

private theorem enabledBit (x : Bits 32)
    (eq : (x &&& 0x18000000#32) = 0x18000000#32) : x.bit 27 = true := by
  have bit := congrArg (fun y : Bits 32 => y.getLsbD 27) eq
  simpa [Bits.bit] using bit

private theorem mark (ready : ReadyHost e h A launch W) (code : Code view imgBase f v)
    {g bit mask n size} {more : Script}
    (bytes : checkScript view off ((n, testI g bit) :: jcc .equal (Bits.ofNat 64 size) ::
      (size, opI .or .b32 .r8 mask) :: more) = true)
    (rip : a.rip = pc view imgBase off)
    (bound : (pc view imgBase (off+n+2+size)).toNat < 2^47)
    (k : ∀ b : IntRegs, b.rip = pc view imgBase (off+n+2+size) →
      b.gpr.get .rsp = a.gpr.get .rsp → b.gpr.get .r9 = a.gpr.get .r9 →
      b.gpr.get .rcx = a.gpr.get .rcx → Block h.config f W goal Q b v) :
    Block h.config f W goal Q a v := by
  obtain ⟨t, more⟩ := checkScript_cons.mp bytes
  obtain ⟨j, more⟩ := checkScript_cons.mp more
  obtain ⟨m, _⟩ := checkScript_cons.mp more
  rw [← pc_add] at bound
  exact .compute (t.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .test .b32 g (.imm bit) fun _ _ _ _ _ =>
    .compute (j.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jcc bound (fun _ => k _ (pc_add _ _ _ _) rfl rfl rfl) fun _ =>
    .sets (m.fetch code rfl ready rfl) (.aluScalar .or .b32 .r8 (.imm mask))
      fun _ => k _ rfl rfl rfl rfl

private theorem jumpLow (low : ∀ j, j ≤ 285 → (pc view imgBase j).toNat < 2^47)
    (x d : Nat) (le : x+d ≤ 285) : (pc view imgBase x + Bits.ofNat 64 d).toNat < 2^47 := by
  rw [pc_add]; exact low _ le

private theorem avx512 (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true) (code : Code view imgBase f v)
    (low : ∀ j, j ≤ 285 → (pc view imgBase j).toNat < 2^47)
    (rip : a.rip = pc view imgBase 236)
    (k : ∀ b : IntRegs, b.rip = pc view imgBase 285 → b.gpr.get .rsp = a.gpr.get .rsp →
      Block h.config f W goal Q b v) : Block h.config f W goal Q a v := by
  have more := suffix_ok 45 bytes
  simp only [initFeats, flag, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reduceAdd, show (Gpr.rcx == Gpr.r10) = false from rfl,
    show (Gpr.r10 == Gpr.r10) = true from rfl, Bool.false_eq_true, ↓reduceIte] at more
  obtain ⟨maskX, more⟩ := checkScript_cons.mp more
  obtain ⟨cmpX, more⟩ := checkScript_cons.mp more
  obtain ⟨jumpX, more⟩ := checkScript_cons.mp more
  obtain ⟨maskB, more⟩ := checkScript_cons.mp more
  obtain ⟨cmpB, more⟩ := checkScript_cons.mp more
  obtain ⟨jumpB, more⟩ := checkScript_cons.mp more
  obtain ⟨setBit, more⟩ := checkScript_cons.mp more
  have endLow := low 285 (by decide)
  refine .sets (maskX.fetch code rip ready rfl) (.aluScalar .and .b32 .r11 (.imm 230)) fun _ =>
    .compute (cmpX.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .cmp .b32 .r11 (.imm 230) (.compute (jumpX.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jcc (jumpLow low 252 33 (by decide)) (fun _ => k _ (pc_add _ _ 252 33) rfl)
    fun _ => ?_)
  refine .sets (maskB.fetch code rfl ready rfl) (.aluScalar .and .b32 .rbx (.imm 0xc0010000)) fun _ =>
    .compute (cmpB.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .cmp .b32 .rbx (.imm 0xc0010000) (.compute (jumpB.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jcc (jumpLow low 266 19 (by decide)) (fun _ => k _ (pc_add _ _ 266 19) rfl)
    fun _ => .sets (setBit.fetch code rfl ready rfl) (.aluScalar .or .b32 .r8 (.imm 8)) fun _ =>
    mark ready code more rfl endLow fun b eq sp _ _ => k b eq sp)

private theorem leafSeven (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true) (code : Code view imgBase f v)
    (low : ∀ j, j ≤ 285 → (pc view imgBase j).toNat < 2^47)
    (rip : a.rip = pc view imgBase 194)
    (limit : ∀ j, (lowBitsOf .b32 a.gpr .r9).toNat = (h.config.cfg.cpu j).lastLeaf 0)
    (k : ∀ b : IntRegs, b.rip = pc view imgBase 285 → b.gpr.get .rsp = a.gpr.get .rsp →
      Block h.config f W goal Q b v) : Block h.config f W goal Q a v := by
  have more := suffix_ok 34 bytes
  simp only [initFeats, flag, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reduceAdd, show (Gpr.rcx == Gpr.r10) = false from rfl,
    show (Gpr.r10 == Gpr.r10) = true from rfl, Bool.false_eq_true, ↓reduceIte] at more
  obtain ⟨cmp, more⟩ := checkScript_cons.mp more
  obtain ⟨jump, more⟩ := checkScript_cons.mp more
  obtain ⟨seven, more⟩ := checkScript_cons.mp more
  obtain ⟨clearAt, more⟩ := checkScript_cons.mp more
  obtain ⟨cpu, more⟩ := checkScript_cons.mp more
  obtain ⟨t, more⟩ := checkScript_cons.mp more
  obtain ⟨skip, more⟩ := checkScript_cons.mp more
  obtain ⟨orAt, more⟩ := checkScript_cons.mp more
  have last : ∀ b : IntRegs, b.rip = pc view imgBase 236 → b.gpr.get .rsp = a.gpr.get .rsp →
      Block h.config f W goal Q b v :=
    fun b here same => avx512 ready bytes code low here fun c eq sp => k c eq (sp.trans same)
  refine .compute (cmp.fetch code rip ready rfl) fun _ _ _ _ _ =>
    .cmp .b32 .r9 (.imm 7) (.compute (jump.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf (cmp_cf (lowBitsOf .b32 a.gpr .r9) 7#32 a.flags)
      (jumpLow low 200 85 (by decide))
      (fun _ => k _ (pc_add _ _ 200 85) rfl) fun ge => ?_)
  have present (j) : 7 ≤ (h.config.cfg.cpu j).lastLeaf 0 := by
    rw [← limit, Bits.toNat]
    rw [BitVec.ult_eq_decide] at ge
    exact Nat.le_of_not_gt (of_decide_eq_false ge)
  refine .sets (seven.fetch code rfl ready rfl) .movImm32 fun _ =>
    .sets (clearAt.fetch code rfl ready rfl) .xor32 fun _ =>
    probe ready code cpu rfl rfl (.inr (.inr rfl)) present fun _ _ _ =>
    .compute (t.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .test .b32 .rbx (.imm 32) fun _ _ _ _ _ =>
    .compute (skip.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jcc (jumpLow low 217 19 (by decide))
      (fun _ => last _ (pc_add _ _ 217 19) rfl) fun _ =>
    .sets (orAt.fetch code rfl ready rfl) (.aluScalar .or .b32 .r8 (.imm 2)) fun _ =>
    mark ready code more rfl (low 236 (by decide)) fun b eq sp _ _ => last b eq sp

private theorem guardXsave (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true) (code : Code view imgBase f v)
    (low : ∀ j, j ≤ 285 → (pc view imgBase j).toNat < 2^47)
    (rip : a.rip = pc view imgBase 151)
    (limit : ∀ j, (lowBitsOf .b32 a.gpr .r9).toNat = (h.config.cfg.cpu j).lastLeaf 0)
    (os : (lowBitsOf .b32 a.gpr .rcx).bit 27 = h.osxsave)
    (k : ∀ b : IntRegs, b.rip = pc view imgBase 285 → b.gpr.get .rsp = a.gpr.get .rsp →
      Block h.config f W goal Q b v) : Block h.config f W goal Q a v := by
  have more := suffix_ok 22 bytes
  simp only [initFeats, flag, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reduceAdd, show (Gpr.rcx == Gpr.r10) = false from rfl,
    show (Gpr.r10 == Gpr.r10) = true from rfl, Bool.false_eq_true, ↓reduceIte] at more
  obtain ⟨mask, more⟩ := checkScript_cons.mp more
  obtain ⟨cmp, more⟩ := checkScript_cons.mp more
  obtain ⟨jump, more⟩ := checkScript_cons.mp more
  obtain ⟨clearAt, more⟩ := checkScript_cons.mp more
  obtain ⟨readX, more⟩ := checkScript_cons.mp more
  obtain ⟨save, more⟩ := checkScript_cons.mp more
  obtain ⟨maskX, more⟩ := checkScript_cons.mp more
  obtain ⟨cmpX, more⟩ := checkScript_cons.mp more
  obtain ⟨jumpX, more⟩ := checkScript_cons.mp more
  let bits := lowBitsOf .b32 a.gpr .rcx &&& 0x18000000#32
  refine .sets (mask.fetch code rip ready rfl) (.aluScalar .and .b32 .rcx (.imm 0x18000000))
    fun flags => .compute (cmp.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .cmp .b32 .rcx (.imm 0x18000000) (.compute (jump.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jccOf (congrArg Bool.not (cmp_zf (Bits.zext 32 (Bits.zext 64 bits)) 0x18000000#32 flags))
      (jumpLow low 165 120 (by decide)) (fun _ => k _ (pc_add _ _ 165 120) rfl) fun pass => ?_)
  rw [narrow] at pass
  have enabled : h.osxsave = true := os.symm.trans (enabledBit _ (by simpa using pass))
  refine .sets (clearAt.fetch code rfl ready rfl) .xor32 fun _ =>
    .compute (readX.fetch code rfl ready enabled) fun _ _ _ _ _ =>
    .xgetbv enabled rfl (.sets (save.fetch code rfl ready rfl) .mov32 fun _ =>
    .sets (maskX.fetch code rfl ready rfl) (.aluScalar .and .b32 .rax (.imm 6)) fun _ =>
    .compute (cmpX.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .cmp .b32 .rax (.imm 6) (.compute (jumpX.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jcc (jumpLow low 181 104 (by decide)) (fun _ => k _ (pc_add _ _ 181 104) rfl) fun _ =>
    mark ready code more rfl (low 194 (by decide)) fun b here sp r9 _ =>
    leafSeven ready bytes code low here ?_ fun c eq stack => k c eq (stack.trans sp)))
  intro j
  change (Bits.zext 32 (b.gpr.get .r9)).toNat = _
  rw [r9]
  exact limit j

private theorem basicFlags (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true) (code : Code view imgBase f v)
    (low : ∀ j, j ≤ 285 → (pc view imgBase j).toNat < 2^47)
    (rip : a.rip = pc view imgBase 100)
    (k : ∀ b : IntRegs, b.rip = pc view imgBase 151 → b.gpr.get .rsp = a.gpr.get .rsp →
      b.gpr.get .r9 = a.gpr.get .r9 → b.gpr.get .rcx = a.gpr.get .rcx →
      Block h.config f W goal Q b v) : Block h.config f W goal Q a v := by
  have more := suffix_ok 10 bytes
  simp only [initFeats, flag, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reduceAdd, show (Gpr.rcx == Gpr.r10) = false from rfl,
    show (Gpr.r10 == Gpr.r10) = true from rfl, Bool.false_eq_true, ↓reduceIte] at more
  refine mark ready code more rip (low 112 (by decide)) fun _ at1 sp1 r1 c1 => ?_
  have t := (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp more).2).2).2
  refine mark ready code t at1 (low 124 (by decide)) fun _ at2 sp2 r2 c2 => ?_
  have u := (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp t).2).2).2
  refine mark ready code u at2 (low 136 (by decide)) fun _ at3 sp3 r3 c3 => ?_
  have w := (checkScript_cons.mp (checkScript_cons.mp (checkScript_cons.mp u).2).2).2
  exact mark ready code w at3 (low 151 (by decide)) fun b here sp r c =>
    k b here (sp.trans (sp3.trans (sp2.trans sp1))) (r.trans (r3.trans (r2.trans r1)))
      (c.trans (c3.trans (c2.trans c1)))

theorem probeFeatures (ready : ReadyHost e h A launch W)
    (bytes : checkScript view 71 (initFeats view) = true) (code : Code view imgBase f v)
    (low : ∀ j, j ≤ 285 → (pc view imgBase j).toNat < 2^47)
    (rip : a.rip = pc view imgBase 72)
    (k : ∀ b : IntRegs, b.rip = pc view imgBase 285 → b.gpr.get .rsp = a.gpr.get .rsp →
      Block h.config f W goal Q b v) : Block h.config f W goal Q a v := by
  have more := suffix_ok 1 bytes
  simp only [initFeats, flag, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reduceAdd, show (Gpr.rcx == Gpr.r10) = false from rfl,
    show (Gpr.r10 == Gpr.r10) = true from rfl, Bool.false_eq_true, ↓reduceIte] at more
  obtain ⟨zero8, more⟩ := checkScript_cons.mp more
  obtain ⟨zero0, more⟩ := checkScript_cons.mp more
  obtain ⟨cpu0, more⟩ := checkScript_cons.mp more
  obtain ⟨test, more⟩ := checkScript_cons.mp more
  obtain ⟨jump, more⟩ := checkScript_cons.mp more
  obtain ⟨save, more⟩ := checkScript_cons.mp more
  obtain ⟨one, more⟩ := checkScript_cons.mp more
  obtain ⟨cpu1, more⟩ := checkScript_cons.mp more
  obtain ⟨save1, more⟩ := checkScript_cons.mp more
  refine .sets (zero8.fetch code rip ready rfl) .xor32 fun _ =>
    .sets (zero0.fetch code rfl ready rfl) .xor32 fun _ =>
    probe ready code cpu0 rfl (leaf := 0) rfl (.inl rfl) (fun _ => Nat.zero_le _)
      fun j hidden ok => ?_
  cases zeroLeaf ok
  refine .compute (test.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .test .b32 .rax (.reg (.low .rax)) fun _ _ _ _ _ =>
    .compute (jump.fetch code rfl ready rfl) fun _ _ _ _ _ =>
    .jcc (jumpLow low 87 198 (by decide)) (fun _ => k _ (pc_add _ _ 87 198) rfl) fun _ =>
    .sets (save.fetch code rfl ready rfl) .mov32 fun _ =>
    .sets (one.fetch code rfl ready rfl) .movImm32 fun _ =>
    probe ready code cpu1 rfl (leaf := 1) rfl (.inr (.inl rfl))
      (leaf1_present ready.host.config) fun l hidden keep =>
    .sets (save1.fetch code rfl ready rfl) .mov32 fun _ =>
    basicFlags ready bytes code low rfl fun b here sp r9 rcx =>
    guardXsave ready bytes code low here ?_ ?_ fun c eq stack => k c eq (stack.trans sp)
  · intro i
    change (Bits.zext 32 (b.gpr.get .r9)).toNat = _
    rw [r9]
    let m := ((h.config.cfg.cpu j).cpuid 0 0).eax
    change (Bits.zext 32 (Bits.zext 64 (Bits.zext 32 (Bits.zext 64 m)))).toNat = _
    rw [narrow, narrow]
    exact basicLimit_eq ready.host.config j i
  · change (Bits.zext 32 (b.gpr.get .rcx)).bit 27 = _
    rw [rcx]
    let x := (hidden.foldl CpuidResult.without
      (featureLeaf (h.config.cfg.cpu l) h.config 1 0)).ecx
    change (Bits.zext 32 (Bits.zext 64 x)).bit 27 = _
    rw [narrow]
    exact leaf1_osxsave (c := h.config.cfg.cpu l) (h := h.config) (sub := 0) keep

end LambekX86Proof.RuntimeWP
