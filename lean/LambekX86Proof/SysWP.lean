import LambekX86Proof.ValFlatStackGuardSys
import X86Demo.ProofInfra.Proofs.Trace

/-! Feature discovery and Linux calls used by the Solo runtime. -/
namespace X86.User.WpEnv
open Insn

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {Q : IntRegs → Contents → Prop}

theorem Computes.xgetbv (enabled : s.config.osxsave = true)
    (index : lowBitsOf .b32 a.gpr .rcx = 0#32)
    (k : let v := s.config.xcr0.toBits
         Q ((a.set .rax (Bits.zext 64 (v.slice 0 32))).set .rdx (Bits.zext 64 (v.slice 32 32))) x.mem) :
    s.Computes (.state .xgetbv) a x Q := by
  rintro r o rfl
  have os := o.system.osxsave.trans enabled
  have enter : (Instr.state .xgetbv).unit.enter s.env r = .ret ((), r) := by
    change r.cr4.osxsave = true at os
    change Sem.udIf (!r.cr4.osxsave) s.env r = _
    rw [os]
    rfl
  refine .bind (.done enter (.bind (.done rfl ?_)))
  change s.Runs (execXgetbv (lowBitsOf .b32 (intRegs r.user).gpr .rcx) >>= _) _ _ _
  rw [index]
  dsimp only at k
  rw [← o.system.xcr0.1] at k
  exact ⟨rfl, _, rfl, k⟩

private theorem fixedSwitch (m : MsrSwitch) (known : m ∈ .fewLeaves :: MsrSwitch.kernelOnlyCpuid)
    (c : CpuModel) (r : Regs) :
    (PlatformMsr.listed c r m.reg).all (fun rule => !rule.volatile.bit m.bit) = true := by
  simp only [MsrSwitch.kernelOnlyCpuid, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl <;> unfold PlatformMsr.listed <;> split
  all_goals first | rfl | skip
  case inl.isFalse =>
    change (!(c.asReported.bitsFor [(3, .thermalMonitor), (16, .speedStep), (23, .xtpr),
      (38, .turbo)]).bit 22) = true
    simp [CpuModel.bitsFor, Bits.ofFlags, Bits.setBit, Bits.splice, Bits.zext, Bits.bit]
  case inr.inr.isTrue =>
    have eq : (PlatformMsr.common.find? fun row => row.2.any (·.contains AmdMsr.hwcr)) = none := by rfl
    simp only [AmdMsr.table, List.find?_append, eq]
    simp [AmdMsr.switches, MsrRange.one, MsrRange.contains,
      AmdMsr.hwcr, AmdMsr.patchLevel, AmdMsr.sevStatus, AmdMsr.osvw, AmdMsr.ppinCtl, AmdMsr.syscfg]
    change (0#64).getLsbD 35 = false
    simp
  all_goals
    simp only [AmdMsr.table, List.find?_append]
    unfold AmdMsr.workarounds
    split <;> first | rfl | (split <;> rfl)

private theorem Runs.disturbMask {bits v P}
    (k : ∀ t : U64, P (v ^^^ (t &&& bits)) r x) :
    s.Runs (disturb bits v) r x P := by
  unfold disturb
  split
  · exact (show P v r x by simpa using k 0#64)
  · exact ⟨trivial, fun _ _ => k _⟩

private theorem Runs.held {idx : Bits 32} {P} (safe : idx.toNat ≠ IntelMsr.featureControl)
    (k : ∀ a, s.config.admitsMsr idx a → P a r x) :
    s.Runs (PlatformMsr.held idx) r x P := ⟨safe, k⟩

private def switches := MsrSwitch.fewLeaves :: MsrSwitch.kernelOnlyCpuid

private theorem Runs.switch {m : MsrSwitch} {P}
    (safe : (Bits.ofNat 32 m.reg).toNat ≠ IntelMsr.featureControl)
    (metrics : (MsrRange.mk IntelMsr.perfGlobalCtrl IntelMsr.perfGlobalStatusSet).contains
      (Bits.ofNat 32 m.reg).toNat = false)
    (k : ∀ b, (m ∈ switches → (s.env.cpu.lacksMsr (Bits.ofNat 32 m.reg) ||
        (s.config.fixedMsr (Bits.ofNat 32 m.reg)).any fun y =>
          y.mask.bit m.bit && y.value.bit m.bit != m.value) = true → b = false) → P b r x) :
    s.Runs m.applies r x P := by
  refine .bind (.bind (.done rfl (.bind ?_)))
  unfold PlatformMsr.described
  simp only [metrics, Bool.false_eq_true, ↓reduceIte]
  refine .done rfl ?_
  cases listed : PlatformMsr.listed s.env.cpu r (Bits.ofNat 32 m.reg).toNat with
  | none => exact k false fun _ _ => rfl
  | some rule =>
    cases lacks : s.env.cpu.lacksMsr (Bits.ofNat 32 m.reg)
    case true => exact k false fun _ _ => rfl
    refine .bind (.held safe fun held admits => ?_)
    refine .bind (.bind (.disturbMask fun t => ?_))
    refine .done rfl (.done rfl (.done rfl (k _ ?_)))
    intro known unrestricted
    have fixed := fixedSwitch m known s.env.cpu r
    have facts : m.reg < 2 ^ 32 ∧ m.value = true := by
      simp [switches, MsrSwitch.kernelOnlyCpuid] at known
      rcases known with rfl | rfl | rfl <;> decide
    rw [show (Bits.ofNat 32 m.reg).toNat = m.reg from Nat.mod_eq_of_lt facts.1] at listed
    rw [listed] at fixed
    change (!rule.volatile.bit m.bit) = true at fixed
    rw [lacks, Bool.false_or, Option.any_eq_true] at unrestricted
    obtain ⟨y, eq, ok⟩ := unrestricted
    simp only [UserConfig.admitsMsr, eq, Option.all_some, Option.any_eq_true, beq_iff_eq] at admits
    obtain ⟨w, rfl, mask⟩ := admits
    have bit := congrArg (fun z : U64 => z.getLsbD m.bit) mask
    simp [Bits.bit, facts.2] at fixed ok
    simp [ok] at bit
    simp [Bits.bit, MsrRule.accepting, facts.2, fixed, bit]

private def safeMsr (m : MsrSwitch) : Bool :=
  let n := (Bits.ofNat 32 m.reg).toNat
  n != IntelMsr.featureControl &&
    !(MsrRange.mk IntelMsr.perfGlobalCtrl IntelMsr.perfGlobalStatusSet).contains n

private theorem Runs.clear {m : MsrSwitch} {P} {e} (valid : s.config.Valid e)
    (cpu : ∃ j, s.env.cpu = s.config.cfg.cpu j) (known : m ∈ switches) (k : P false r x) :
    s.Runs m.applies r x P := by
  obtain ⟨j, eq⟩ := cpu
  have safe := List.all_eq_true.mp (show switches.all safeMsr = true by decide) m known
  simp [safeMsr] at safe
  refine .switch safe.1 safe.2 fun b off => ?_
  rw [off known (by rw [eq]; exact List.all_eq_true.mp (valid.cpuid j) m known)]
  exact k

/-- Only the switches for features of this leaf and subleaf can clear bits. -/
def MayHide (leaf sub : Nat) (f : Feature) : Prop :=
  f ∈ MsrSwitch.hidden.flatMap Prod.snd ∧ f.leaf = leaf ∧ f.subleaf = sub

private theorem Runs.masks {rows : List (MsrSwitch × List Feature)} {leaf sub P}
    (known : ∀ row ∈ rows, row ∈ MsrSwitch.hidden)
    (k : ∀ ys : List (List Feature), (∀ f ∈ ys.flatten, MayHide leaf sub f) → P ys r x) :
    s.Runs (Sem.mapM (hiddenIn leaf sub) rows) r x P := by
  induction rows generalizing P with
  | nil => exact k [] (by simp)
  | cons row rest ih =>
    have mem := known row (.head _)
    have safe := List.all_eq_true.mp (show MsrSwitch.hidden.all (safeMsr ·.1) = true by decide) row mem
    simp [safeMsr] at safe
    refine .bind ?_
    suffices ∀ fs, (∀ f ∈ fs, MayHide leaf sub f) →
        s.Runs (do let bs ← Sem.mapM (hiddenIn leaf sub) rest; pure (fs :: bs)) r x P by
      unfold hiddenIn
      refine .bind (.done rfl ?_)
      have finish (b : Bool) : ∀ f ∈ (if b then row.2.filter
          (fun f => f.leaf == leaf && f.subleaf == sub) else []), MayHide leaf sub f := by
        cases b
        · simp
        intro f hf
        simp at hf
        exact ⟨List.mem_flatMap.mpr ⟨_, mem, hf.1⟩, hf.2⟩
      split
      · exact .bind (.switch safe.1 safe.2 fun b _ => this _ (finish b))
      · exact this _ (finish false)
    intro fs ok
    refine .bind (ih (fun _ h => known _ (.tail _ h)) fun ys good => ?_)
    exact k (fs :: ys) (by simpa only [List.flatten_cons, List.forall_mem_append] using And.intro ok good)

def cpuidRegs (a : IntRegs) (v : CpuidResult) : IntRegs :=
  (((a.set .rax (Bits.zext 64 v.eax)).set .rbx (Bits.zext 64 v.ebx)).set
    .rcx (Bits.zext 64 v.ecx)).set .rdx (Bits.zext 64 v.edx)

def featureLeaf (c : CpuModel) (h : UserConfig) (leaf sub : Nat) : CpuidResult :=
  let v := c.cpuid leaf sub
  if leaf == 1 then { v with ecx := v.ecx.setBit 27 h.osxsave }
  else if leaf == 7 && sub == 0 then { v with ecx := v.ecx.setBit 4 h.xcr0.pkru }
  else v

theorem leaf1_osxsave {c h sub hidden}
    (ok : ∀ f ∈ hidden, MayHide 1 sub f) :
    (List.foldl CpuidResult.without (featureLeaf c h 1 sub) hidden).ecx.bit 27 = h.osxsave := by
  have keep (v : CpuidResult) (f : Feature) (hf : MayHide 1 sub f) :
      (v.without f).ecx.bit 27 = v.ecx.bit 27 := by
    have mem : f ∈ [Feature.speedStep, .monitor, .mwait, .nx, .turbo, .rdseed, .hle, .rtm,
      .hle, .rtm] := hf.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | skip
    all_goals simp [CpuidResult.without, Feature.speedStep, Feature.monitor, Bits.bit, Bits.setBit,
      Bits.splice, Bits.zext]
  have same (v : CpuidResult) : (hidden.foldl CpuidResult.without v).ecx.bit 27 = v.ecx.bit 27 := by
    induction hidden generalizing v with
    | nil => rfl
    | cons f fs ih => exact (ih (fun _ h => ok _ (.tail _ h)) _).trans (keep v f (ok _ (.head _)))
  rw [same]
  simp [featureLeaf, Bits.bit, Bits.setBit, Bits.splice, Bits.zext, Bits.slice, Bits.ofBool,
    Bits.ofNat]
  <;> cases h.osxsave <;> simp

private theorem Runs.feature {leaf ecx : Nat} {e P} (valid : s.config.Valid e)
    (cpu : ∃ j, s.env.cpu = s.config.cfg.cpu j) (o : Ordinary s.config r)
    (probe : leaf = 0 ∨ leaf = 1 ∨ leaf = 7)
    (present : leaf ≤ s.env.cpu.lastLeaf 0)
    (k : ∀ hidden : List Feature, (∀ f ∈ hidden, MayHide leaf (subleafFor leaf ecx) f) →
      P (hidden.foldl CpuidResult.without
        (featureLeaf s.env.cpu s.config leaf (subleafFor leaf ecx))) r x) :
    s.Runs (cpuidLeaf leaf ecx) r x P := by
  have last : s.env.cpu.lastLeaf leaf = s.env.cpu.lastLeaf 0 := by
    rcases probe with rfl | rfl | rfl <;> rfl
  have five : (leaf == 5) = false := by simp; omega
  have lt : (s.env.cpu.lastLeaf 0 <ᵇ leaf) = false := by rw [← Bool.not_eq_true, ltb_iff]; omega
  unfold cpuidLeaf
  refine .bind (.done rfl ?_)
  simp only [lt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine .bind (.clear valid cpu (.head _) ?_)
  simp only [five, Bool.false_eq_true, ↓reduceIte, last, lt]
  refine .bind (.done rfl ?_)
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split
  · have eq := eq_of_beq (by assumption : (leaf == 0) = true)
    subst leaf
    refine .done rfl ?_
    simpa [CpuModel.lastLeaf, featureLeaf, subleafFor, wholeLeaves, Bits.ofNat, CpuModel.vendorLeaf]
      using k [] (by simp)
  · have mode : hiddenByMode leaf s.env r = .ret ([], r) := by
      rcases probe with rfl | rfl | rfl <;> rfl
    refine .bind (.done mode (.bind (.masks (fun _ h => h) fun ys ok => ?_)))
    have eq : cpuidDynamic s.env.cpu r leaf (subleafFor leaf ecx) =
        featureLeaf s.env.cpu s.config leaf (subleafFor leaf ecx) := by
      rcases probe with rfl | rfl | rfl
      · contradiction
      · exact congrArg (fun b =>
          { s.env.cpu.modelLeaf with ecx := s.env.cpu.modelLeaf.ecx.setBit 27 b }) o.system.osxsave
      · unfold cpuidDynamic featureLeaf
        rw [show r.cr4.pke = _ from o.system.xcr0.2]
        simp only [Feature.osxsave, Feature.ospke, Feature.aesKeyLocker, saveLeaf,
          reduceCtorEq, ↓reduceIte]
        <;> first | rfl | (split <;> rfl)
    rw [← eq] at k
    exact k _ ok

private theorem Runs.serialize {P} (ring : s.env.start.inUserMode = true) (k : P () r x) :
    s.Runs Sem.serialize r x P := by
  have drop : ∀ Q : Unit → Regs → InstrState → Prop, Q () r x → s.Runs Sem.discardPrefetch r x Q :=
    fun _ rest => ⟨trivial, rfl, fun _ => rest⟩
  have fence : ∀ Q : Unit → Regs → InstrState → Prop, Q () r x → s.Runs (Sem.fence .drain) r x Q :=
    fun _ rest => ⟨trivial, rest⟩
  refine .bind (fence _ (.bind (drop _ (.bind (.done rfl ?_)))))
  rw [ring]
  exact k

/-- The guarded probe of leaf 7 can use leaf 0 even after migration. -/
theorem basicLimit_eq {h : UserConfig} {e} (valid : h.Valid e) (j k) :
    (h.cfg.cpu j).lastLeaf 0 = (h.cfg.cpu k).lastLeaf 0 := by
  exact congrArg (fun l : List CpuidResult => ((l[3]?).map (·.eax.toNat)).getD 0)
    (valid.homogeneous j k 0)

/-- Every covered CPU reports FPU in the first basic feature leaf. -/
theorem leaf1_present {h : UserConfig} {e} (valid : h.Valid e) (j) :
    1 ≤ (h.cfg.cpu j).lastLeaf 0 := by
  have features := valid.config.covered j
  unfold CpuModel.covered at features
  simp only [Bool.and_eq_true_iff] at features
  have fpu := List.all_eq_true.mp features.1.1.1.2 Feature.fpu (.head _)
  apply Nat.le_of_not_gt
  intro small
  have zero := valid.config.nothingBeyondLastLeaf j 1 0 .edx small
  change (((h.cfg.cpu j).cpuid 1 0).get .edx).bit 0 = true at fpu
  rw [zero] at fpu
  contradiction

/-- The runtime probes basic leaves only. The leaf-0 limit guards leaf 7.
Masking is quantified over features from the actual MSR switch table. -/
theorem Computes.cpuid {e} (valid : s.config.Valid e)
    (cpu : ∃ j, s.env.cpu = s.config.cfg.cpu j) (start : Ordinary s.config s.env.start)
    {leaf ecx : Nat} (eax : (lowBitsOf .b32 a.gpr .rax).toNat = leaf)
    (count : (lowBitsOf .b32 a.gpr .rcx).toNat = ecx)
    (probe : leaf = 0 ∨ leaf = 1 ∨ leaf = 7)
    (present : leaf ≤ s.env.cpu.lastLeaf 0)
    (k : ∀ hidden : List Feature, (∀ f ∈ hidden, MayHide leaf (subleafFor leaf ecx) f) →
      Q (cpuidRegs a (hidden.foldl CpuidResult.without
        (featureLeaf s.env.cpu s.config leaf (subleafFor leaf ecx)))) x.mem) :
    s.Computes (.system .cpuid) a x Q := by
  rintro r o rfl
  subst leaf ecx
  have ring : s.env.start.inUserMode = true := by
    change (s.env.start.system.cpl == ring3) = true
    exact beq_iff_eq.mpr start.system.ring3
  have allowed : ∀ P : Bool → Regs → InstrState → Prop,
      P false r x → s.Runs (MsrSwitch.anyApplies MsrSwitch.kernelOnlyCpuid) r x P := by
    intro P rest
    exact .bind (.bind (.clear valid cpu (.tail _ (.head _)) (.bind (.bind
      (.clear valid cpu (.tail _ (.tail _ (.head _))) rest)))))
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  have check : ∀ P : Unit → Regs → InstrState → Prop, P () r x → s.Runs (Sem.gpIf false) r x P :=
    fun _ h => h
  refine .when (fun _ => .bind (allowed _ (check _ ?_))) (fun _ => ?_)
  all_goals
    refine .bind (.done rfl (.bind (.done rfl (.bind (.feature valid cpu o probe present
      fun ys good => ?_)))))
    exact .bind (.serialize ring ⟨rfl, _, rfl, k ys good⟩)

end X86.User.WpEnv

namespace LambekX86Proof
open X86 X86.User X86.User.Linux

variable {ω : Type} {W : World interface ω} {goal : TraceSpec interface} {f : Footprint}
    {i : Nat} {S : Scope} {u : UserRegs} {v : View interface State}
    {Q : UserRegs → View interface State → Prop} {A : Allocator} {e h launch}

private theorem independent (number : u.gpr.get .rax = 231#64 ∨ u.gpr.get .rax = 1#64) :
    syscall A S i u = syscall .any S i u := by
  have other : (callNumber u == Sysno.restart_syscall.number) = false := by
    rcases number with eq | eq <;> rw [callNumber, eq] <;> rfl
  have same : dispatch A S i u = dispatch .any S i u := by
    rcases number with eq | eq <;> rw [dispatch, dispatch, callNumber, eq] <;> rfl
  simp only [syscall, other, Bool.false_eq_true, ↓reduceIte, same]

theorem exit_group_wp (plain : v.kernel.Plain i) (number : u.gpr.get .rax = 231#64)
    (post : goal.post v.trace (.exited ((u.gpr.get .rdi).slice 0 8))) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  rw [independent (.inl number)]
  exact exitGroup_wp plain number post

/-- Describe just the new trace segment so an earlier allocator notice
does not prevent a later write. Plain supplies the open descriptor. -/
theorem stdout_wp {start count : U64} {bytes : List Byte}
    (ready : ReadyHost e h A launch W) (plain : v.kernel.Plain i)
    (args : Transfer u.gpr 1#64 1#64 start count)
    (buffer : PointsTo v.kernel.space f v.mem .read start.toNat bytes)
    (size : count.toNat = bytes.length) (positive : 0 < count.toNat)
    (permit : ∀ tr, soloTraceOk tr = true → goal.allowed (v.trace ++ tr))
    (k : ∀ result : U64, 0 < result.toNat → result.toNat ≤ count.toNat → isErrno result = false →
      ∀ after : View interface State, after.kernel.Plain i → after.kernel.mm = v.kernel.mm →
      after.kernel.task i = v.kernel.task i → after.kernel.vdsoMap = v.kernel.vdsoMap →
      after.mem = v.mem → (∃ tr, soloTraceOk tr = true ∧ after.trace = v.trace ++ tr) →
      output 1#64 after.trace = output 1#64 v.trace ++ bytes.take result.toNat →
      Resumed Q (returned u result) after) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  rw [independent (.inr args.rax)]
  let q := Request.syscall .write [.value 1#64, .input bytes, .value count] false
  have more : bytes ≠ [] := List.length_pos_iff.mp (size ▸ positive)
  have transfer : transfers writeCalls 1#64 q = true := by
    change (true && bytes.length != 0) = true
    simp [more]
  have ask : soloTraceOk [.request i q] = true :=
    Bool.and_eq_true_iff.mpr ⟨isSoloEvent_of_transfer transfer, rfl⟩
  refine write_wp args plain plain.output buffer size ⟨permit _ ask, fun w _ =>
    (ready.world.due w i _ transfer).imp_right Or.inr, fun w _ _ =>
      ready.world.offered w i _ _ more size, ?_⟩
  rintro a sent ⟨w, w', _, reply⟩
  have ⟨moved, quiet⟩ := ready.world.reliable w i q a w' transfer reply
  change (a.result == 0#64 || isErrno a.result) = false at moved
  change a.signal = none at quiet
  obtain ⟨nz, ok⟩ := Bool.or_eq_false_iff.mp moved
  have trace : soloTraceOk [.request i q, .reply i q a] = true :=
    Bool.and_eq_true_iff.mpr ⟨isSoloEvent_of_transfer transfer,
      Bool.and_eq_true_iff.mpr ⟨isSoloEvent_of_transfer transfer, rfl⟩⟩
  have added : (v.answered i q a).trace = v.trace ++ [.request i q, .reply i q a] :=
    List.append_assoc v.trace [.request i q] [.reply i q a]
  have bound := sent.most.resolve_left (by simp [ok])
  refine ⟨added.symm ▸ permit _ trace, by simp [quiet], fun pending idle =>
    k a.result ?_ (size.symm ▸ bound) ok _ idle rfl rfl rfl rfl ⟨_, trace, added⟩
      (output_answered.trans ?_)⟩
  · simp [← BitVec.toNat_inj] at nz
    exact Nat.pos_of_ne_zero nz
  · rw [taken_write, ok]
    rfl

private theorem passing {n : U64} (number : u.gpr.get .rax = n)
    (passes : ∀ args, (v.kernel.task i).seccomp (n.field 0 32) args = none)
    (other : (n.field 0 32 == Sysno.restart_syscall.number) = false)
    (wp : KernelProgWp f S.linux W goal i Q (dispatch A S i u) [] v) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine get_wp rfl ?_
  simp only [callNumber, number, other, passes]
  exact wp

theorem membarrier_wp (ready : ReadyHost e h A launch W) (plain : v.kernel.Plain i)
    (filter : (v.kernel.task i).seccomp = launch.seccomp)
    (number : u.gpr.get .rax = 324#64) (cmd : u.gpr.get .rdi = 16#64)
    (flags : u.gpr.get .rsi = 0#64)
    (k : Resumed Q (returned u 0#64) { v with kernel.barriers := 8 :: v.kernel.barriers }) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine passing number (filter ▸ ready.passes .membarrier (by simp [soloSyscalls])) rfl ?_
  rw [dispatch, callNumber, number]
  change KernelProgWp _ _ _ _ _ _ ((toWord (membarrier ((u.gpr.get .rdi).field 0 32)
    ((u.gpr.get .rsi).field 0 32))).bind (syscallReturn i u)) [] v
  rw [cmd, flags]
  exact ⟨⟨rfl, id⟩, ⟨rfl, id⟩, ⟨rfl, fun _ => switchTo_alone plain.stores.2⟩,
    finish_wp (v := { v with kernel.barriers := 8 :: v.kernel.barriers }) { plain with } rfl k⟩

/-! Memory calls run under Linux's checkedRequest interpreter. A Solo
process has no outstanding vDSO seeds, fault expectations or file mappings. -/
structure Quiet (x : State) : Prop where
  alone : x.alone = true
  seeds : x.seeds = []
  faults : x.expectedFaults = []
  files : x.files = []

private theorem Quiet.checked {x : State} (q : Quiet x) :
    (x.seeds.all (fun s => s.2.all (x.seed · == some s.1)) &&
      x.expectedFaults.all (x.bufferMustFault ·.2)) = true := by rw [q.seeds, q.faults]; rfl

abbrev V := View interface State

private inductive Walk (goal : TraceSpec interface) (i : Nat)
    (P : U64 → V → Prop) : M U64 → V → Prop
  | done {a v} (k : P a v) : Walk goal i P (.ret a) v
  | error {n v} (k : P (negErrno n) v) : Walk goal i P (.exit (.fail n)) v
  | update {g : State → State} {k : State → M U64} {v : V}
      (ok : Quiet (g v.kernel))
      (rest : Walk goal i P (k v.kernel) { v with kernel := g v.kernel }) :
      Walk goal i P (.ask (.getModify g) k) v
  | choice {c : KernelChoice} {k : c.Ans → M U64} {v : V} (ok : Quiet v.kernel)
      (rest : ∀ a, c.allows a → Walk goal i P (k a) v) :
      Walk goal i P (.ask (.choose c) k) v
  | notice {n : Notice} {k : Unit → M U64} {v : V} (ok : Quiet v.kernel)
      (allowed : goal.allowed (v.note (.notice i n)).trace)
      (rest : Walk goal i P (k ()) (v.note (.notice i n))) :
      Walk goal i P (.ask (.notify n) k) v

private def closeMap (i : Nat) (x : State) : State :=
  { x with remapping := x.remapping.filter (·.1 != (x.task i).tid) }

private def finishMap (i : Nat) (u : UserRegs) (c : M U64) :=
  (toWord (changingSpace (ensuring c (modifyState (closeMap i))))).bind (syscallReturn i u)

private def afterMap (i : Nat) (Q : UserRegs → V → Prop) (u : UserRegs) (a : U64) (v : V) : Prop :=
  let y := { v with kernel := closeMap i v.kernel }
  Quiet v.kernel ∧ y.kernel.Plain i ∧ Resumed Q (returned u a) y

private theorem Walk.sound {c : M U64} (w : Walk goal i (afterMap i Q u) c v) :
    KernelProgWp f S.linux W goal i Q (finishMap i u c) [] v := by
  induction w with
  | done k | error k =>
    obtain ⟨q, plain, post⟩ := k
    refine ⟨⟨rfl, fun _ => switchTo_alone q.alone⟩, ⟨rfl, id⟩, ?_⟩
    rename_i a t
    have qc : Quiet (closeMap i t.kernel) := { q with }
    simp only [KernelProg.bind, qc.checked, demand, ↓reduceIte]
    exact finish_wp (pins := []) plain rfl post
  | update ok _ ih =>
    refine ⟨⟨rfl, fun _ => switchTo_alone ok.alone⟩, ⟨rfl, id⟩, ?_⟩
    simp only [KernelProg.bind, ok.checked, demand, ↓reduceIte]
    exact ih
  | choice ok _ ih =>
    intro a fits
    refine ⟨⟨rfl, id⟩, ?_⟩
    simp only [KernelProg.bind, ok.checked, demand, ↓reduceIte]
    exact ih a fits
  | notice ok allowed _ ih =>
    refine ⟨allowed, ⟨rfl, id⟩, ?_⟩
    simp only [View.note, KernelProg.bind, ok.checked, demand, ↓reduceIte]
    exact ih

private theorem foldPage (p : PageRange) (f : Nat → Option UserPage → Option UserPage)
    (m : PageMap) (j : Nat) :
    (p.toList.foldl (fun (t : PageMap) n => t.set n (f n (t.get n))) m).get j =
      if j ∈ p.toList then f j (m.get j) else m.get j := by
  have nd : p.toList.Nodup := List.nodup_range' ..
  generalize p.toList = l at *
  induction l generalizing m with
  | nil => simp
  | cons n rest ih =>
    rw [List.foldl_cons, ih _ (List.nodup_cons.mp nd).2, Table.get_set']
    by_cases h : j = n
    · simp [h, (List.nodup_cons.mp nd).1]
    · simp [h]

private def marked (p : PageRange) (m : MmState) :=
  setPageState p [.normal] .inTransition (mapFresh p 3#64 m)

private theorem freshPages (p : PageRange) (m : MmState) (j : Nat) :
    (setPageState p [.inTransition] .normal (marked p m)).pages.get j =
      if j ∈ p.toList then some (mappingOf 3#64 (m.nextFrame + j - p.first) .normal)
      else m.pages.get j := by
  have edit (x : MmState) (old new : PageState) :
      (setPageState p [old] new x).pages.get j =
        if j ∈ p.toList then (x.pages.get j).map fun u =>
          { u with state := if [old].contains u.state then new else u.state }
        else x.pages.get j :=
    foldPage p (fun _ y => y.map fun (u : UserPage) =>
      { u with state := if [old].contains u.state then new else u.state }) x.pages j
  have fresh : (mapFresh p 3#64 m).pages.get j =
      if j ∈ p.toList then some (mappingOf 3#64 (m.nextFrame + j - p.first) .normal)
      else m.pages.get j :=
    foldPage p (fun n _ => some (mappingOf 3#64 (m.nextFrame + n - p.first) .normal)) m.pages j
  rw [edit, marked, edit, fresh]
  split <;> rfl

private theorem droppedPages (p : PageRange) (m : MmState) (j : Nat) :
    (liftStack p.contains (unmap p m)).pages.get j =
      if j ∈ p.toList then none else m.pages.get j := by
  have eq := foldPage p (fun _ _ => none) m.pages j
  have same : (liftStack p.contains (unmap p m)).pages = (unmap p m).pages := by
    simp only [liftStack]
    split <;> first | rfl | (split <;> rfl)
  rw [same]
  exact eq

private def grantedMm (w : AllocRequest) (give : PageRange → MmState → MmState)
    (x : MmState) (p : PageRange) :=
  { splitStack w.splits (liftStack w.removed.contains (give p x)) with
    allocHistory := (w, some p) :: x.allocHistory }

private def refusedMm (w : AllocRequest) (x : MmState) :=
  { splitStack w.splits x with allocHistory := (w, none) :: x.allocHistory }

private theorem Walk.alloc {P hint limit} {w : AllocRequest}
    {give : PageRange → MmState → MmState} {k : AllocResult → M U64}
    (q : Quiet v.kernel)
    (notice : ∀ n, goal.allowed (v.trace ++ [.notice i (w.refusal v.kernel.mm n)]))
    (grant : ∀ first p, w.outcome v.kernel (.allow first) = some p →
      let y := { v with kernel.mm := grantedMm w give v.kernel.mm p }
      Quiet y.kernel ∧ Walk goal i P (k (.granted v.kernel.mm p)) y)
    (deny : ∀ err : Option Errno, Walk goal i P (k (.refused v.kernel.mm err))
      { v with
        kernel.mm := refusedMm w v.kernel.mm
        trace := withNotice i v.trace (err.map (w.refusal v.kernel.mm)) }) :
    Walk goal i P ((allocate A hint limit (fun _ => w) give).bind k) v := by
  refine .choice q fun a _ => ?_
  have step {g : State → State} {next : State → M U64} :
      (Quiet (g v.kernel) ∧ Walk goal i P (next v.kernel) { v with kernel := g v.kernel }) →
      Walk goal i P (.ask (.getModify g) next) v := fun h => .update h.1 h.2
  apply step
  simp only [settle, KernelProg.bind]
  cases answer : A.answer v.kernel w a with
  | allow first =>
    cases h : w.outcome v.kernel (.allow first) with
    | none => exact ⟨{ q with }, deny none⟩
    | some p =>
      simp only [releaseFileMaps, q.files]
      exact grant first p h
  | refuse n =>
    exact ⟨{ q with }, .notice { q with } (notice n) (deny (some n))⟩

/-- The unused physical frames already contain zeros. Anonymous mmap
installs translations to these frames without writing physical memory. -/
structure HeapReady (v : View interface State) : Prop extends Quiet v.kernel where
  vdso : ∀ j ∈ v.kernel.vdso.toList, (v.kernel.pages.get j).isSome
  bounded : ∀ j m, v.kernel.pages.get j = some m → m.frame < v.kernel.nextFrame
  zeros : ∀ a, v.kernel.nextFrame * pageBytes ≤ a → v.mem.get a = 0#8

structure MemoryPost (i : Nat) (v y : View interface State) : Prop where
  quiet : Quiet y.kernel
  plain : y.kernel.Plain i
  task : y.kernel.task i = v.kernel.task i
  vdso : y.kernel.vdso = v.kernel.vdso
  space : y.kernel.spacePages = v.kernel.spacePages
  mem : y.mem = v.mem
  next : v.kernel.nextFrame ≤ y.kernel.nextFrame
  boot : y.kernel.boot = v.kernel.boot
  maybeMapped : y.kernel.maybeMapped = v.kernel.maybeMapped
  remapping : v.kernel.remapping = [] → y.kernel.remapping = []
  initialFrames : y.kernel.initialFrames = v.kernel.initialFrames
  stackTop : y.kernel.stack.top = v.kernel.stack.top
  rightsBelow : ∀ q, y.kernel.pages.get q = v.kernel.pages.get q →
    y.kernel.rightsExact.get q = v.kernel.rightsExact.get q
  forkAdvice : ∀ q, v.kernel.forkAdvice.get q = ⟨false,false⟩ →
    y.kernel.forkAdvice.get q = ⟨false,false⟩
  /-- An already absent bottom can move under liftStack even with identical pages. -/
  refusedMM : y.kernel.pages = v.kernel.pages → (v.kernel.pages.get v.kernel.stack.low).isSome →
    y.kernel.stack.low = v.kernel.stack.low ∧ y.kernel.stack.frames = v.kernel.stack.frames ∧
    y.kernel.runEnds = v.kernel.runEnds
  unmapMM : ∀ p : PageRange, (∀ j, y.kernel.pages.get j =
      if j ∈ p.toList then none else v.kernel.pages.get j) →
    p.contains v.kernel.stack.low = false → (v.kernel.pages.get v.kernel.stack.low).isSome →
    y.kernel.stack.low = v.kernel.stack.low ∧ y.kernel.stack.frames = v.kernel.stack.frames ∧
    ((y.kernel.pages = v.kernel.pages ∧ y.kernel.runEnds = v.kernel.runEnds) ∨
      ∃ r, y.kernel.pages = (unmap r v.kernel.mm).pages ∧
        y.kernel.runEnds = (unmap r v.kernel.mm).runEnds)

def Refused (i : Nat) (call : Sysno) (v y : View interface State) (a : U64) : Prop :=
  isErrno a = true ∧ y.kernel.pages = v.kernel.pages ∧
  (y.trace = v.trace ∨ ∃ m r n, y.trace = v.trace ++ [.notice i (.allocRefused (.call call) m r n)])

structure Fresh (v y : View interface State) (a len : U64) : Prop where
  ok : isErrno a = false
  aligned : misaligned a = false
  nonzero : a ≠ 0#64
  inside : y.kernel.inSpace (.of a len)
  low : (PageRange.of a len).stop ≤ userPages
  spare : (PageRange.of a len).disjoint y.kernel.vdso
  silent : y.trace = v.trace
  free : ∀ j ∈ (PageRange.of a len).toList, v.kernel.pages.get j = none
  next : y.kernel.nextFrame = v.kernel.nextFrame + pagesFor len.toNat
  pages : ∀ j, y.kernel.pages.get j = if j ∈ (PageRange.of a len).toList then
      some (mappingOf 3#64 (v.kernel.nextFrame + j - pageOf a) .normal) else v.kernel.pages.get j
  bytes : ∀ b, a.toNat ≤ b → b < a.toNat + len.toNat → ∃ loc,
    y.kernel.space.lookup .read b = some loc ∧ y.kernel.space.lookup .write b = some loc ∧
    y.mem.get loc = 0#8
  stackLow : y.kernel.stack.low = v.kernel.stack.low
  stackFrames : y.kernel.stack.frames = v.kernel.stack.frames
  rightsExact : ∀ j ∈ (PageRange.of a len).toList, y.kernel.rightsExact.get j = true
  sparesGap : v.kernel.isStack v.kernel.stack.low = true →
    v.kernel.clearBelowStack v.kernel.stack.low = true →
    (PageRange.of a len).disjoint (.span (v.kernel.stack.low - v.kernel.boot.guard)
      v.kernel.stack.low) = true ∨ pageOf a < v.kernel.stackFloor
  runEnds : y.kernel.runEnds = (mapFresh (PageRange.of a len) 3#64 v.kernel.mm).runEnds

def Released (v y : View interface State) (a len result : U64) : Prop :=
  result = 0#64 ∧ y.trace = v.trace ∧ ∀ j, y.kernel.pages.get j =
    if j ∈ (PageRange.of a len).toList then none else v.kernel.pages.get j

private theorem validErrorWord (n : Errno)
    (ok : n ∈ [ENOMEM, EACCES, EPERM, EAGAIN]) : isErrno (negErrno n) = true := by
  simp at ok
  rcases ok with rfl | rfl | rfl | rfl <;> decide

private theorem filteredError {n : Errno} {others : List Errno} (err : Option Errno)
    (usual : n ∈ [ENOMEM, EACCES, EPERM, EAGAIN])
    (good : ∀ e ∈ others, e ∈ [ENOMEM, EACCES, EPERM, EAGAIN]) :
    isErrno (negErrno ((err.filter others.contains).getD n)) = true := by
  apply validErrorWord
  cases h : err.filter others.contains with
  | none => exact usual
  | some e => exact good e (by simpa using (Option.filter_eq_some_iff.mp h).2)

private theorem member {p : PageRange} {j} :
    j ∈ p.toList ↔ p.first ≤ j ∧ j < p.first + p.count := by
  rw [PageRange.toList, List.mem_range']
  constructor
  · rintro ⟨k, lt, rfl⟩
    omega
  · intro h
    exact ⟨j - p.first, by omega, by omega⟩

private theorem freshOfFit {y : V} {p : PageRange} {len : U64}
    (heap : HeapReady v) (post : MemoryPost i v y)
    (count : p.count = pagesFor len.toNat) (inside : v.kernel.inSpace p)
    (low : p.stop ≤ userPages)
    (free : ∀ j ∈ p.toList, v.kernel.pages.get j = none)
    (stackLow : y.kernel.stack.low = v.kernel.stack.low)
    (frames : y.kernel.stack.frames = v.kernel.stack.frames)
    (rights : y.kernel.rightsExact = p.set (fun _ => true) v.kernel.rightsExact)
    (gap : v.kernel.isStack v.kernel.stack.low = true →
      v.kernel.clearBelowStack v.kernel.stack.low = true →
      p.disjoint (.span (v.kernel.stack.low - v.kernel.boot.guard) v.kernel.stack.low) = true ∨
      p.first < v.kernel.stackFloor)
    (ends : y.kernel.runEnds = (mapFresh p 3#64 v.kernel.mm).runEnds)
    (silent : y.trace = v.trace) (next : y.kernel.nextFrame = v.kernel.nextFrame + p.count)
    (pages : ∀ j, y.kernel.pages.get j = if j ∈ p.toList then
      some (mappingOf 3#64 (v.kernel.nextFrame + j - p.first) .normal) else v.kernel.pages.get j) :
    Fresh v y p.address len := by
  have bounds := inside
  simp [State.inSpace, PageRange.valid, PageRange.stop, maxPages] at bounds
  have base : p.address.toNat = p.first * 4096 := Nat.mod_eq_of_lt (by unfold pageBytes; omega)
  have first : pageOf p.address = p.first := by unfold pageOf pageBytes; rw [base]; omega
  have eq : PageRange.of p.address len = p := by simp [PageRange.of, first, ← count]
  refine ⟨?_, ?_, ?_, ?_, by rw [eq]; exact low, ?_, silent, by rw [eq]; exact free, by rw [← count]; exact next, ?_, ?_,
    stackLow,frames,?_,by rw [eq,first]; exact gap,by rw [eq]; exact ends⟩
  · rw [isErrno, ← Bool.not_eq_true, leb_iff, base]
    unfold MAX_ERRNO
    omega
  · simp [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth,
      show BitVec.toNat p.address = p.first * 4096 from base]
  · intro h
    rw [h] at base
    simp at base
    omega
  · rw [eq, State.inSpace, post.space]
    exact inside
  · rw [eq, post.vdso, PageRange.disjoint, leb_iff]
    apply Classical.byContradiction
    intro bad
    let j := max p.first v.kernel.vdso.first
    have mem : j ∈ p.toList ∧ j ∈ v.kernel.vdso.toList := by
      unfold PageRange.stop at bad
      simp only [member, j]
      omega
    have some := heap.vdso j mem.2
    rw [free j mem.1] at some
    contradiction
  · rw [eq, first]
    exact pages
  · intro b lo hi
    have mem : b / pageBytes ∈ p.toList := by
      simp only [member, pageBytes]
      unfold pagesFor pageBytes at count
      omega
    have found := pages (b / pageBytes)
    rw [ite_eq_left mem] at found
    have lookup : y.kernel.space.get (b / pageBytes) =
        some (mappingOf 3#64 (v.kernel.nextFrame + b / pageBytes - p.first) .normal).promised :=
      congrArg (Option.map UserPage.promised) found
    unfold AddressSpace.lookup
    rw [lookup, post.mem]
    refine ⟨_, rfl, rfl, heap.zeros _ ?_⟩
    change v.kernel.nextFrame * 4096 ≤ (v.kernel.nextFrame + b / 4096 - p.first) * 4096 + b % 4096
    omega
  · rw [eq,rights]
    intro j hj
    rw [SoloMM.getSet,ite_eq_left hj]

private def opened (v : V) (i : Nat) (p : PageRange) : V :=
  { v with kernel.remapping := ((v.kernel.task i).tid, v.kernel.clip p) :: v.kernel.remapping }

private theorem remap_wp {p : PageRange} {c : M U64} (q : Quiet v.kernel)
    (w : Walk goal i (afterMap i Q u) c (opened v i p)) :
    KernelProgWp f S.linux W goal i Q
      ((toWord (remapping i (fun _ => p) c)).bind (syscallReturn i u)) [] v := by
  refine ⟨⟨rfl, fun _ => switchTo_alone q.alone⟩, ⟨rfl, id⟩, ?_⟩
  have check : Quiet (opened v i p).kernel := { q with }
  have good := check.checked
  unfold opened at good
  simp only [KernelProg.bind, demand, good, ↓reduceIte]
  exact w.sound

private def closed (y : V) (i : Nat) : V := { y with kernel := closeMap i y.kernel }

private theorem memoryPost {y : V} {p : PageRange} (plain : v.kernel.Plain i) (q : Quiet v.kernel)
    (same : y.kernel = { v.kernel with mm := y.kernel.mm })
    (mem : y.mem = v.mem) (quiet : Quiet y.kernel)
    (space : y.kernel.spacePages = v.kernel.spacePages)
    (next : v.kernel.nextFrame ≤ y.kernel.nextFrame)
    (facts : SoloMM.Facts (opened v i p).kernel.mm y.kernel.mm) :
    MemoryPost i v (closed y i) := by
  refine ⟨{ quiet with }, ?_, ?_, ?_, space, mem, next,facts.boot,facts.maybeMapped,?_,
    facts.initialFrames,facts.stackTop,facts.rights,facts.advice,?_,?_⟩
  case refine_5 =>
    intro eq mapped
    change y.kernel.pages = _ at eq
    have kept := facts.stable (by rw [eq]; exact mapped)
    exact ⟨kept.1,kept.2,facts.same eq⟩
  case refine_6 =>
    intro r pages miss mapped
    change ∀ j, y.kernel.pages.get j = _ at pages
    have outside : v.kernel.stack.low ∉ r.toList := by
      rw [← Bool.not_eq_true] at miss
      simpa [SoloMM.mem,PageRange.contains] using miss
    have kept := facts.stable (by
      change (y.kernel.pages.get v.kernel.stack.low).isSome = true
      rw [pages,ite_eq_right outside]
      exact mapped)
    refine ⟨kept.1,kept.2,facts.removed ?_⟩
    intro j absent
    rw [pages]
    split <;> first | rfl | exact absent
  case refine_4 =>
    intro empty
    have tid : (y.kernel.task i).tid = (v.kernel.task i).tid := by
      generalize y.kernel.mm = m at same
      rw [same]
      rfl
    change y.kernel.remapping.filter (·.1 != (y.kernel.task i).tid) = []
    rw [facts.remapping,tid]
    change (((v.kernel.task i).tid, v.kernel.clip p) :: v.kernel.remapping).filter _ = []
    simp [empty]
  all_goals
    generalize hy : y.kernel.mm = m at same
    have files : m.files = v.kernel.files := hy ▸ quiet.files.trans q.files.symm
    unfold closed
    rw [same]
  · refine { plain with unseen := ?_ }
    simpa only [State.exitObservable, MmState.writesFiles, State.alone, closeMap, files] using plain.unseen
  · rfl
  · rfl

def Notices (goal : TraceSpec interface) (i : Nat) (call : Sysno) (v : V) :=
  ∀ m r n, goal.allowed (v.trace ++ [.notice i (.allocRefused (.call call) m r n)])

def MapK (i : Nat) (Q : UserRegs → V → Prop) (u : UserRegs) (v : V) (len : U64) :=
  ∀ a y, MemoryPost i v y → (Fresh v y a len ∨ Refused i .mmap v y a) → Resumed Q (returned u a) y

private theorem Walk.populate {P a len} (q : Quiet v.kernel) (ok : P a v) :
    Walk goal i P ((demandCopiesStay (.of a len)).bind fun _ => .ret a) v := by
  refine .update q (.update q ?_)
  simp only [KernelProg.bind, pure, q.files]
  exact .done ok

private theorem Walk.mapWithinZeros {args : List U64} {len : U64}
    (heap : HeapReady v) (plain : v.kernel.Plain i) (permit : Notices goal i .mmap v)
    (k : MapK i Q u v len) :
    let t := opened v i nowhere
    let hint := PageRange.of 0#64 len
    let c := mapWithin A ⟨.mmap, args⟩ (some (t.kernel.roomFor hint)) hint 3#64 (fun _ => ENOMEM)
    Walk goal i (afterMap i Q u) (populating len c) t := by
  intro t hint c
  let w := AllocRequest.map ⟨.mmap, args⟩ nowhere nowhere hint (some (t.kernel.roomFor hint))
  have qt : Quiet t.kernel := { heap.toQuiet with }
  simp only [c, populating, mapWithin, allocateIn, bind, KernelProg.bind_assoc]
  refine .alloc (w := w) (give := marked) qt (fun _ => permit _ _ _) ?_ ?_
  · intro first p outcome z
    let y := { z with kernel.mm := setPageState p [.inTransition] .normal z.kernel.mm }
    rw [AllocRequest.outcome] at outcome
    obtain ⟨eq, fits⟩ := Option.filter_eq_some_iff.mp outcome
    have place : p = ⟨first, hint.count⟩ := (Option.some.inj eq).symm
    have inRoom := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).1).1).1
    have low : p.stop ≤ userPages := by
      have roomEq : t.kernel.roomFor hint = anywhere := by
        simp [State.roomFor, State.isHigh, hint, PageRange.of, pageOf, userPages]
      dsimp only [w, AllocRequest.inRoom] at inRoom
      rw [roomEq] at inRoom
      have leStop : p.stop ≤ anywhere.stop := by
        simpa [leb_iff] using (Bool.and_eq_true_iff.mp inRoom).2
      simp [anywhere, PageRange.stop, userPages] at leStop ⊢
      omega
    have free := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).1).1).2
    have exactFit : v.kernel.inSpace p ∧ ∀ j ∈ p.toList, v.kernel.pages.get j = none := by
      change State.fits t.kernel (if p.first == hint.first then [nowhere, nowhere] else []) p = true at free
      unfold State.fits at free
      refine ⟨(Bool.and_eq_true_iff.mp free).1, fun j mem => ?_⟩
      have empty := List.all_eq_true.mp (Bool.and_eq_true_iff.mp free).2 j mem
      change t.kernel.pages.get j = none
      split at empty <;> simpa [nowhere, PageRange.contains, PageRange.stop] using empty
    have lift : liftStack nowhere.contains (marked p t.kernel.mm) = marked p t.kernel.mm := by
      simp [liftStack, nowhere, PageRange.contains, PageRange.stop]
    have state : z.kernel.mm = { splitStack nowhere (marked p t.kernel.mm) with
        allocHistory := (w, some p) :: t.kernel.allocHistory } := by
      change { splitStack nowhere (liftStack nowhere.contains (marked p t.kernel.mm)) with
        allocHistory := (w, some p) :: t.kernel.allocHistory } = _
      rw [lift]
    have quiet : Quiet z.kernel := by
      refine ⟨qt.alone, qt.seeds, ?_, ?_⟩
      · change z.kernel.mm.expectedFaults = []
        rw [state]
        exact qt.faults
      · change z.kernel.mm.files = []
        rw [state]
        exact qt.files
    have count : z.kernel.nextFrame = v.kernel.nextFrame + p.count := by
      change z.kernel.mm.nextFrame = _
      rw [state]
      rfl
    have space : z.kernel.spacePages = v.kernel.spacePages := by
      change (if z.kernel.mm.boot.la57 then maxPages else userPages) = _
      rw [state]
      rfl
    have gap : v.kernel.isStack v.kernel.stack.low = true →
        v.kernel.clearBelowStack v.kernel.stack.low = true →
        p.disjoint (.span (v.kernel.stack.low - v.kernel.boot.guard) v.kernel.stack.low) = true ∨
        p.first < v.kernel.stackFloor := by
      intro stack clear
      have positive := ltb_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp exactFit.1).1).1
      have spares := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).1).2
      change t.kernel.isStack t.kernel.stack.low = true at stack
      change t.kernel.clearBelowStack t.kernel.stack.low = true at clear
      simp [w,AllocRequest.sparesGap,nowhere,Nat.ne_of_gt positive,stack,clear,ltb_iff] at spares
      exact spares
    have pages (j : Nat) : y.kernel.pages.get j = if j ∈ p.toList then
        some (mappingOf 3#64 (v.kernel.nextFrame + j - p.first) .normal) else v.kernel.pages.get j := by
      change (setPageState p [.inTransition] .normal z.kernel.mm).pages.get j = _
      rw [state]
      exact freshPages p t.kernel.mm j
    have facts : SoloMM.Facts t.kernel.mm y.kernel.mm := by
      refine SoloMM.fresh (p := p) (x := t.kernel.mm) (y := y.kernel.mm)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ exactFit.2 ?_ ?_
      all_goals first | (dsimp only [y]; rw [state]; rfl) | skip
      · intro j hj
        rw [pages,ite_eq_left hj]; rfl
      · intro j hj
        exact (pages j).trans (ite_eq_right hj)
    have post := memoryPost (p := nowhere) (y := y) plain heap.toQuiet rfl rfl { quiet with } space
      (count.symm ▸ Nat.le_add_right _ _) facts
    refine ⟨quiet, .update (g := onMm (setPageState p [.inTransition] .normal)) { quiet with }
      (.populate (a := p.address) (len := len) (v := y) { quiet with } ?_)⟩
    refine ⟨{ quiet with }, post.plain, k _ _ post (.inl
      (freshOfFit heap post (congrArg PageRange.count place) exactFit.1 low exactFit.2
        (by change z.kernel.mm.stack.low = _; rw [state]; rfl)
        (by change z.kernel.mm.stack.frames = _; rw [state]; rfl)
        (by change z.kernel.mm.rightsExact = _; rw [state]; rfl) gap
        (by change z.kernel.mm.runEnds = _; rw [state]; rfl) rfl count pages))⟩
  · intro err
    let y := { t with
      kernel.mm := refusedMm w t.kernel.mm
      trace := withNotice i t.trace (err.map (w.refusal t.kernel.mm)) }
    have post := memoryPost (p := nowhere) (y := y) plain heap.toQuiet rfl rfl { qt with } rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine .error ⟨{ qt with }, post.plain, k _ _ post (.inr ⟨?_, rfl, ?_⟩)⟩
    · apply filteredError err (by simp)
      simp [MmState.mapErrors, mapDenied]
      split <;> simp <;> grind
    · cases err
      · exact .inl rfl
      · exact .inr ⟨_, _, _, rfl⟩

private theorem bindReturn {α : Type} (c : M α) : c.bind KernelProg.ret = c := by
  induction c with
  | ret | exit => rfl
  | ask q k ih => exact congrArg (KernelProg.ask q) (funext ih)

/-- The stub passes the unrounded allocation length. PageRange.of rounds it up. -/
theorem mmap_wp {len : U64} (ready : ReadyHost e h A launch W)
    (plain : v.kernel.Plain i) (heap : HeapReady v)
    (filter : (v.kernel.task i).seccomp = launch.seccomp)
    (number : u.gpr.get .rax = 9#64)
    (args : syscallArgs u = [0#64, len, 3#64, 34#64, -1#64, 0#64]) (pos : len ≠ 0#64)
    (permit : Notices goal i .mmap v) (k : MapK i Q u v len) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine passing number (filter ▸ ready.passes .mmap (by simp [soloSyscalls])) rfl ?_
  rw [dispatch, callNumber, number]
  let cause := SyscallArgs.mk .mmap (syscallArgs u)
  change KernelProgWp _ _ _ _ _ _ ((toWord (remapping i
      (fun _ => if has ((syscallArgs u).getD 3 0#64) MAP_FIXED then
        PageRange.of ((syscallArgs u).getD 0 0#64) ((syscallArgs u).getD 1 0#64) else nowhere)
      (populating ((syscallArgs u).getD 1 0#64) (mmap A cause
        ((syscallArgs u).getD 0 0#64) ((syscallArgs u).getD 1 0#64) ((syscallArgs u).getD 2 0#64)
        ((syscallArgs u).getD 3 0#64) ((syscallArgs u).getD 4 0#64) ((syscallArgs u).getD 5 0#64)
        )))).bind (syscallReturn i u)) [] v
  rw [args]
  simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    show has 34#64 MAP_FIXED = false by decide, Bool.false_eq_true, ↓reduceIte]
  refine remap_wp (i := i) (u := u) (p := nowhere)
    (c := populating len (mmap A cause 0#64 len 3#64 34#64 (-1#64) 0#64))
    heap.toQuiet ?_
  let t := opened v i nowhere
  have qt : Quiet t.kernel := { heap.toQuiet with }
  change Walk _ _ _ (populating len ((mapAnonymous A cause 34#64 0#64 len 3#64).bind KernelProg.ret)) t
  rw [bindReturn]
  refine .update qt ?_
  let huge := !t.kernel.isHigh (.of 0#64 len) && tooLarge len
  let c := mapWithin A cause (some (t.kernel.roomFor (.of 0#64 len))) (.of 0#64 len) 3#64
    (fun _ => ENOMEM)
  change Walk _ _ _ (populating len ((Linux.when (len == 0#64) (failAmong EINVAL mapDenied)).bind
    fun _ => (Linux.when huge (failAmong ENOMEM mapDenied)).bind fun _ => c)) t
  rw [beq_eq_false_iff_ne.mpr pos]
  cases huge
  · exact .mapWithinZeros heap plain permit k
  · refine .choice qt fun n allowed => .error ?_
    have post := memoryPost (p := nowhere) (y := t) plain heap.toQuiet rfl rfl qt rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine ⟨qt, post.plain, k _ _ post (.inr ⟨validErrorWord _ ?_, rfl, .inl rfl⟩)⟩
    change (ENOMEM :: mapDenied).contains n = true at allowed
    simp [mapDenied] at allowed
    simp
    grind

def UnmapK (i : Nat) (Q : UserRegs → V → Prop) (u : UserRegs) (v : V) (a len : U64) :=
  ∀ result y, MemoryPost i v y → (Released v y a len result ∨ Refused i .munmap v y result) →
    Resumed Q (returned u result) y

private theorem liftFacts (x : MmState) (p : PageRange) :
    let y := liftStack p.contains (unmap p x)
    y.expectedFaults = x.expectedFaults ∧ y.files = x.files ∧
    y.boot = x.boot ∧ x.nextFrame ≤ y.nextFrame := by
  simp only [liftStack]
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

private theorem Walk.unmapGrant {a len : U64} {args : List U64}
    (q : Quiet v.kernel) (plain : v.kernel.Plain i) (permit : Notices goal i .munmap v)
    (k : UnmapK i Q u v a len) (unseen : Bool) :
    let p := PageRange.of a len
    let t := opened v i p
    Walk goal i (afterMap i Q u)
      (returnZero (grantOrFail A (.unmap ⟨.munmap, args⟩ p) (t.kernel.changeError p)
        (if unseen then [ENOMEM, EPERM] else [ENOMEM]) (unmap p))) t := by
  intro p t
  let w := AllocRequest.unmap ⟨.munmap, args⟩ p
  have qt : Quiet t.kernel := { q with }
  simp only [returnZero, grantOrFail, allocateAt, bind, KernelProg.bind_assoc]
  refine .alloc (w := w) (give := fun _ => unmap p) qt (fun _ => permit _ _ _) ?_ ?_
  · intro _ _ _ y
    have facts := liftFacts t.kernel.mm p
    have quiet : Quiet y.kernel := ⟨q.alone, q.seeds, facts.1.trans q.faults, facts.2.1.trans q.files⟩
    have space : y.kernel.spacePages = v.kernel.spacePages :=
      congrArg (fun b : Boot => if b.la57 then maxPages else userPages) facts.2.2.1
    have edit := SoloMM.unmapFacts t.kernel.mm p
    have post := memoryPost (p := p) (y := y) plain q rfl rfl quiet space facts.2.2.2
      ⟨edit.boot,edit.maybeMapped,edit.remapping,edit.initialFrames,edit.stackTop,
        edit.rights,edit.advice,edit.stable,edit.same,edit.removed⟩
    exact ⟨quiet, .done ⟨quiet, post.plain, k _ _ post (.inl
      ⟨rfl, rfl, droppedPages p t.kernel.mm⟩)⟩⟩
  · intro err
    let y := { t with
      kernel.mm := refusedMm w t.kernel.mm
      trace := withNotice i t.trace (err.map (w.refusal t.kernel.mm)) }
    have post := memoryPost (p := p) (y := y) plain q rfl rfl { qt with } rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine .error ⟨{ qt with }, post.plain, k _ _ post (.inr ⟨?_, rfl, ?_⟩)⟩
    · apply filteredError err
      · unfold MmState.changeError
        split <;> simp
      · split <;> simp <;> grind
    · cases err
      · exact .inl rfl
      · exact .inr ⟨_, _, _, rfl⟩

private theorem Walk.unmap {a len : U64} {args : List U64}
    (q : Quiet v.kernel) (plain : v.kernel.Plain i) (permit : Notices goal i .munmap v)
    (k : UnmapK i Q u v a len) (nz : a ≠ 0#64) (pos : len ≠ 0#64)
    (aligned : misaligned a = false) (inside : v.kernel.inSpace (.of a len))
    (spare : (PageRange.of a len).disjoint v.kernel.vdso) :
    Walk goal i (afterMap i Q u) (returnZero (munmap A ⟨.munmap, args⟩ a len))
      (opened v i (.of a len)) := by
  let p := PageRange.of a len
  let t := opened v i p
  have qt : Quiet t.kernel := { q with }
  have bounds : p.valid ∧ p.stop < v.kernel.spacePages := by
    simpa [State.inSpace] using inside
  have fits : (t.kernel.spacePages ≤ᵇ p.stop) = false := by
    rw [← Bool.not_eq_true, leb_iff]
    exact Nat.not_le.mpr bounds.2
  have small : p.wraps = false := by
    have low := (Bool.and_eq_true_iff.mp bounds.1).2
    rw [ltb_iff, maxPages] at low
    rw [PageRange.wraps, ← Bool.not_eq_true, leb_iff, pageBytes]
    omega
  have clip : t.kernel.clip p = p := by
    have le : p.count ≤ t.kernel.spacePages - 1 - p.first := by
      have h : p.first + p.count < t.kernel.spacePages := bounds.2
      omega
    rw [State.clip, Nat.min_eq_left le]
  have lt : Bits.ult (0#64) len = true := by
    simp [← BitVec.toNat_inj] at pos
    exact decide_eq_true (Nat.pos_of_ne_zero pos)
  have nonempty : (p.count != 0) = true := by
    have positive : 0 < len.toNat := of_decide_eq_true lt
    change (pagesFor len.toNat != 0) = true
    simp [pagesFor, pageBytes]
    omega
  have keep : p.disjoint t.kernel.vdso = true := spare
  unfold p at fits small clip nonempty keep
  change Walk _ _ _ _ t
  refine .update qt ?_
  simp only [KernelProg.bind, beq_eq_false_iff_ne.mpr pos, beq_eq_false_iff_ne.mpr nz,
    flagIf, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.sub_zero, Bool.false_or,
    fits, lt, failIf, Linux.when, onPages, aligned, small, bind, pure]
  refine .update qt ?_
  simp only [KernelProg.bind, clip, nonempty, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  refine .update qt ?_
  simp only [KernelProg.bind, keep, demand, ↓reduceIte, pure]
  refine .update qt ?_
  simp only [KernelProg.bind, pure]
  cases empty : (PageRange.of a len).toList.all t.kernel.mm.surelyUnmapped
  · rw [KernelProg.bind_assoc]
    exact .unmapGrant (A := A) (args := args) q plain permit k
      (p.toList.any fun page => (t.kernel.pages.get page).isNone && !t.kernel.surelyUnmapped page)
  · have post := memoryPost (p := p) (y := t) plain q rfl rfl qt rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine .done ⟨qt, post.plain, k _ _ post (.inl ⟨rfl, rfl, ?_⟩)⟩
    intro j
    split
    · have h := List.all_eq_true.mp empty j (by assumption)
      exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    · rfl

/-- The saved base and length select exactly the original pages. The
allocator can refuse the release even when every page is still mapped. -/
theorem munmap_wp {a len : U64} (ready : ReadyHost e h A launch W)
    (plain : v.kernel.Plain i) (q : Quiet v.kernel)
    (filter : (v.kernel.task i).seccomp = launch.seccomp)
    (number : u.gpr.get .rax = 11#64) (addr : u.gpr.get .rdi = a) (size : u.gpr.get .rsi = len)
    (nz : a ≠ 0#64) (pos : len ≠ 0#64) (aligned : misaligned a = false)
    (inside : v.kernel.inSpace (.of a len)) (spare : (PageRange.of a len).disjoint v.kernel.vdso)
    (permit : Notices goal i .munmap v) (k : UnmapK i Q u v a len) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine passing number (filter ▸ ready.passes .munmap (by simp [soloSyscalls])) rfl ?_
  rw [dispatch, callNumber, number]
  let cause := SyscallArgs.mk .munmap (syscallArgs u)
  change KernelProgWp _ _ _ _ _ _ ((toWord ((endBeforeUnmapping i
      (.of (u.gpr.get .rdi) (u.gpr.get .rsi))).bind fun _ =>
    remapping i (fun _ => .of (u.gpr.get .rdi) (u.gpr.get .rsi))
      (returnZero (munmap A cause (u.gpr.get .rdi) (u.gpr.get .rsi))))).bind
        (syscallReturn i u)) [] v
  rw [addr, size]
  have alive : v.kernel.dying = false := by simp [ThreadGroup.dying, plain.alive]
  refine ⟨⟨rfl, id⟩, ?_⟩
  simp only [KernelProg.bind, alive, Bool.false_and, Linux.when, Bool.false_eq_true, ↓reduceIte]
  exact remap_wp q (.unmap q plain permit k nz pos aligned inside spare)

/-- The demo uses Scope.linux for its WP. With eager paging the same
proof applies to the actual kernel entry, including growingStack. -/
theorem syscall_entry_wp (valid : ValidAllocator A)
    (wp : KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v) :
    KernelProgWp f (kernel A S) W goal i Q ((kernel A S).enter i u .syscall) [] v := by
  have space : (kernel A S).space = S.linux.space := by
    funext x
    change residentSpace A x = x.space
    rw [residentSpace, show A.demandPaged = false from valid]
    rfl
  change KernelProgWp _ _ _ _ _ _ (touchingBuffers A (syscall A S i u)) [] v
  rw [touchingBuffers, show A.demandPaged = false from valid, ite_eq_right (show ¬false = true by decide)]
  have w := paging_wp (S := S) (v := v) (pins := []) rfl wp
  generalize growingStack [] (syscall A S i u) = c at w ⊢
  suffices ∀ c pins v, KernelProgWp f S.linux W goal i Q c pins v →
      KernelProgWp f (kernel A S) W goal i Q c pins v from this _ _ _ w
  intro t
  induction t with
  | ret => exact fun _ _ h => h
  | exit e => cases e <;> exact fun _ _ h => h
  | ask req k ih =>
    intro pins t h
    rw [KernelProgWp] at h ⊢
    rw [space]
    have same : ∀ P, KernelWp f S.linux W goal i pins t req P →
        KernelWp f (kernel A S) W goal i pins t req P := by
      intro P
      cases req <;> simp only [KernelWp, View.Grants, View.Keeps, View.Intact, View.loc, space] <;>
        exact fun h => h
    exact same _ (KernelWp.mono h fun a y h => ih a _ y h)

/-- Re-establish the frame bound and zero tail for a subsequent allocation. -/
private theorem HeapReady.advance {y : V} (heap : HeapReady v) (post : MemoryPost i v y)
    (keep : ∀ j ∈ v.kernel.vdso.toList, y.kernel.pages.get j = v.kernel.pages.get j)
    (bound : ∀ j m, y.kernel.pages.get j = some m → m.frame < y.kernel.nextFrame) :
    HeapReady y := by
  refine ⟨post.quiet, ?_, bound, ?_⟩
  · rw [post.vdso]
    intro j mem
    rw [keep j mem]
    exact heap.vdso j mem
  · intro a large
    rw [post.mem]
    exact heap.zeros _ (Nat.le_trans (Nat.mul_le_mul_right _ post.next) large)

theorem HeapReady.afterMap {y : V} {a len} (heap : HeapReady v) (post : MemoryPost i v y)
    (result : Fresh v y a len ∨ Refused i .mmap v y a) : HeapReady y := by
  apply heap.advance post
  · intro j mem
    rcases result with fresh | refused
    · rw [fresh.pages, ite_eq_right]
      intro new
      have some := heap.vdso j mem
      rw [fresh.free j new] at some
      contradiction
    · rw [refused.2.1]
  · intro j m h
    rcases result with fresh | refused
    · rw [fresh.pages] at h
      split at h
      · cases h
        rw [fresh.next]
        have hj := member.mp (by assumption : j ∈ (PageRange.of a len).toList)
        change v.kernel.nextFrame + j - pageOf a < _
        unfold PageRange.of at hj
        dsimp only at hj
        omega
      · exact Nat.lt_of_lt_of_le (heap.bounded j m h) post.next
    · rw [refused.2.1] at h
      exact Nat.lt_of_lt_of_le (heap.bounded j m h) post.next

theorem HeapReady.afterUnmap {y : V} {a len result} (heap : HeapReady v) (post : MemoryPost i v y)
    (spare : (PageRange.of a len).disjoint v.kernel.vdso)
    (out : Released v y a len result ∨ Refused i .munmap v y result) : HeapReady y := by
  apply heap.advance post
  · intro j mem
    rcases out with ok | refused
    · rw [ok.2.2, ite_eq_right]
      intro hit
      rw [PageRange.disjoint, leb_iff] at spare
      rw [member] at mem hit
      unfold PageRange.stop at spare
      omega
    · rw [refused.2.1]
  · intro j m h
    apply Nat.lt_of_lt_of_le (heap.bounded j m _) post.next
    rcases out with ok | refused
    · rw [ok.2.2] at h
      split at h <;> first | contradiction | exact h
    · rwa [refused.2.1] at h

end LambekX86Proof
