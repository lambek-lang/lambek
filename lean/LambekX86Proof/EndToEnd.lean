import LambekX86Proof.EndToEndInput
import LambekX86Proof.EndToEndOpt
import LambekX86Proof.EndToEndSolo
import LambekX86Proof.ValMachProof
import LambekX86Proof.ValFlatSound

/-! Composition at the Linux process boundary. The simulation parameter is
local to the checked image for concrete verification. The compiler theorem
quantifies over it because the compiler hides the allocated program. -/
namespace LambekX86Proof
open LambekSpec LambekSpec.Passes LambekBackend LambekProof
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

variable {p q : Prog} {m : MSSAProg} {plan : LambekBackend.CertLivePlan} {view : ElfView}
  {elf : List Byte} {ω : Type} {W : World interface ω} {e h launch}

private theorem validated (ver : verifyProg q = .ok ()) (solo : Solo.Program q)
    (closed : q.hasExtern = false) (cert : ClosedDeadArmBundle q plan)
    (mach : checkMach q m plan = true) : SoloRefines q m := by
  cases plan with
  | nil => exact checkMach_sound_plain ver solo closed mach
  | cons => exact checkMach_sound ver solo closed cert mach

section Raw
variable (ver : verifyProg q = .ok ()) (solo : Solo.Program q) (closed : q.hasExtern = false)
  (cert : ClosedDeadArmBundle q plan) (entry : entryOK q = true)
  (mach : checkMach q m plan = true) (traps : mssaNoTrap m = true)
  (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true)
  (sim : FlatSim view m) (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ver solo closed cert entry mach traps parsed flat sim ready stdout

theorem verify_concrete_elf_raw_partial_of_flat :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort q) := by
  obtain ⟨_,layout,_⟩ := checkFlatX86_layout flat
  exact FlatSim.rawPartial layout parsed ready stdout (validated ver solo closed cert mach)
    (.of_entryOK ver entry) (fun _ _ image =>
      ⟨.of_checks ver solo closed entry mach flat layout image,.of_mssaNoTrap traps⟩) sim

theorem verify_concrete_elf_raw_correct_of_flat (term : RawTerminates q) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort q) := by
  obtain ⟨_,layout,_⟩ := checkFlatX86_layout flat
  exact FlatSim.rawCorrect layout parsed ready stdout (validated ver solo closed cert mach)
    (.of_entryOK ver entry) (fun _ _ image =>
      ⟨.of_checks ver solo closed entry mach flat layout image,.of_mssaNoTrap traps⟩) sim term

end Raw

section PlainRaw
variable (ver : verifyProg q = .ok ()) (solo : Solo.Program q) (closed : q.hasExtern = false)
  (entry : entryOK q = true)
  (mach : checkMach q m [] = true) (traps : mssaNoTrap m = true)
  (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true)
  (sim : FlatSim view m) (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ver solo closed entry mach traps parsed flat sim ready stdout

theorem verify_concrete_elf_raw_plain_partial_of_flat :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort q) := by
  obtain ⟨_,layout,_⟩ := checkFlatX86_layout flat
  exact FlatSim.rawPartial layout parsed ready stdout (checkMach_sound_plain ver solo closed mach)
    (.of_entryOK ver entry) (fun _ _ image =>
      ⟨.of_checks ver solo closed entry mach flat layout image,.of_mssaNoTrap traps⟩) sim

theorem verify_concrete_elf_raw_plain_correct_of_flat (term : RawTerminates q) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort q) := by
  obtain ⟨_,layout,_⟩ := checkFlatX86_layout flat
  exact FlatSim.rawCorrect layout parsed ready stdout (checkMach_sound_plain ver solo closed mach)
    (.of_entryOK ver entry) (fun _ _ image =>
      ⟨.of_checks ver solo closed entry mach flat layout image,.of_mssaNoTrap traps⟩) sim term

end PlainRaw

variable (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
  (hnoovf : RawNoOverflow p) (cert : ClosedDeadArmBundle (fullOptProg p) plan)

section Optimized
variable (entry : entryOK p = true) (mach : checkMach (fullOptProg p) m plan = true)
  (traps : mssaNoTrap m = true) (parsed : checkElfLayout elf = some view)
  (flat : checkFlatX86 view m = true) (sim : FlatSim view m)
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ver solo closed hnoovf cert entry mach traps parsed flat sim ready stdout

theorem verify_concrete_elf_partial_of_flat :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨existsStart,all⟩ := verify_concrete_elf_raw_partial_of_flat
    (fullOptProg_verify ver) cert.1 (fullOptProg_noExtern closed) cert
    (entryOK_fullOptProg.mp entry) mach traps parsed flat sim ready stdout
  refine ⟨existsStart,fun s start => ?_⟩
  obtain ⟨defined,post⟩ := all s start
  exact ⟨defined,fun t status reach done =>
    MatchesOrResourceAbort_of_fullOptProg ver solo closed entry hnoovf (post t status reach done)⟩

theorem verify_concrete_elf_correct_of_flat (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨existsStart,all⟩ := verify_concrete_elf_raw_correct_of_flat
    (fullOptProg_verify ver) cert.1 (fullOptProg_noExtern closed) cert
    (entryOK_fullOptProg.mp entry) mach traps parsed flat sim ready stdout
    (RawTerminates_fullOptProg_of_solo ver solo closed entry hnoovf cert.1 term)
  refine ⟨existsStart,fun s start => ?_⟩
  obtain ⟨⟨defined,post⟩,ends⟩ := all s start
  exact ⟨⟨defined,fun t status reach done =>
    MatchesOrResourceAbort_of_fullOptProg ver solo closed entry hnoovf (post t status reach done)⟩,ends⟩

end Optimized

section PlainOptimized
variable (entry : entryOK p = true) (mach : checkMach (fullOptProg p) m [] = true)
  (traps : mssaNoTrap m = true) (parsed : checkElfLayout elf = some view)
  (flat : checkFlatX86 view m = true) (sim : FlatSim view m)
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ver solo closed hnoovf entry mach traps parsed flat sim ready stdout

theorem verify_concrete_elf_plain_partial_of_flat :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨existsStart,all⟩ := verify_concrete_elf_raw_plain_partial_of_flat
    (fullOptProg_verify ver) (fullOptProg_solo solo) (fullOptProg_noExtern closed)
    (entryOK_fullOptProg.mp entry) mach traps parsed flat sim ready stdout
  refine ⟨existsStart,fun s start => ?_⟩
  obtain ⟨defined,post⟩ := all s start
  exact ⟨defined,fun t status reach done =>
    MatchesOrResourceAbort_of_fullOptProg ver solo closed entry hnoovf (post t status reach done)⟩

theorem verify_concrete_elf_plain_correct_of_flat (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨existsStart,all⟩ := verify_concrete_elf_raw_plain_correct_of_flat
    (fullOptProg_verify ver) (fullOptProg_solo solo) (fullOptProg_noExtern closed)
    (entryOK_fullOptProg.mp entry) mach traps parsed flat sim ready stdout
    (RawTerminates_fullOptProg_of_solo ver solo closed entry hnoovf (fullOptProg_solo solo) term)
  refine ⟨existsStart,fun s start => ?_⟩
  obtain ⟨⟨defined,post⟩,ends⟩ := all s start
  exact ⟨⟨defined,fun t status reach done =>
    MatchesOrResourceAbort_of_fullOptProg ver solo closed entry hnoovf (post t status reach done)⟩,ends⟩

end PlainOptimized

theorem compileNativeElfRaw_checks (success : compileNativeElfRaw q plan = .ok elf) :
    entryOK q = true ∧ ∃ m view, checkMach q m plan = true ∧ mssaNoTrap m = true ∧
      checkElfLayout elf = some view ∧ checkFlatX86 view m = true := by
  unfold compileNativeElfRaw at success
  repeat split at success <;> try contradiction
  cases success
  exact ⟨by assumption,_,_,by assumption,by assumption,by assumption,by assumption⟩

section Compiler
variable (success : compileNativeElfCertified p plan = .ok elf)
  (sound : ∀ view m, checkFlatX86 view m = true → FlatSim view m)
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ver solo closed hnoovf cert success sound ready stdout

theorem lambek_native_elf_partial_of_flat :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨entry,_,_,mach,traps,parsed,flat⟩ := compileNativeElfRaw_checks
    (q := fullOptProg p) (plan := plan) success
  exact verify_concrete_elf_partial_of_flat ver solo closed hnoovf cert
    (entryOK_fullOptProg.mpr entry) mach traps parsed flat (sound _ _ flat) ready stdout

theorem lambek_native_elf_correct_of_flat (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨entry,_,_,mach,traps,parsed,flat⟩ := compileNativeElfRaw_checks
    (q := fullOptProg p) (plan := plan) success
  exact verify_concrete_elf_correct_of_flat ver solo closed hnoovf cert
    (entryOK_fullOptProg.mpr entry) mach traps parsed flat (sound _ _ flat) ready stdout term

end Compiler

section PlainCompiler
variable (success : compileNativeElfCertified p [] = .ok elf)
  (sound : ∀ view m, checkFlatX86 view m = true → FlatSim view m)
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ver solo closed hnoovf success sound ready stdout

theorem lambek_native_elf_plain_partial_of_flat :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨entry,_,_,mach,traps,parsed,flat⟩ := compileNativeElfRaw_checks
    (q := fullOptProg p) (plan := []) success
  exact verify_concrete_elf_plain_partial_of_flat ver solo closed hnoovf
    (entryOK_fullOptProg.mpr entry) mach traps parsed flat (sound _ _ flat) ready stdout

theorem lambek_native_elf_plain_correct_of_flat (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) := by
  obtain ⟨entry,_,_,mach,traps,parsed,flat⟩ := compileNativeElfRaw_checks
    (q := fullOptProg p) (plan := []) success
  exact verify_concrete_elf_plain_correct_of_flat ver solo closed hnoovf
    (entryOK_fullOptProg.mpr entry) mach traps parsed flat (sound _ _ flat) ready stdout term

end PlainCompiler

/-! Unconditional Stop 2 theorems discharging `FlatSim` via `checkFlatX86_sound`. -/
section Unconditional
variable (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ready stdout

theorem verify_concrete_elf_raw_partial
    (ver : verifyProg q = .ok ()) (solo : Solo.Program q) (closed : q.hasExtern = false)
    (cert : ClosedDeadArmBundle q plan) (entry : entryOK q = true)
    (mach : checkMach q m plan = true) (traps : mssaNoTrap m = true)
    (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort q) :=
  verify_concrete_elf_raw_partial_of_flat ver solo closed cert entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout

theorem verify_concrete_elf_raw_correct
    (ver : verifyProg q = .ok ()) (solo : Solo.Program q) (closed : q.hasExtern = false)
    (cert : ClosedDeadArmBundle q plan) (entry : entryOK q = true)
    (mach : checkMach q m plan = true) (traps : mssaNoTrap m = true)
    (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true)
    (term : RawTerminates q) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort q) :=
  verify_concrete_elf_raw_correct_of_flat ver solo closed cert entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout term

theorem verify_concrete_elf_raw_plain_partial
    (ver : verifyProg q = .ok ()) (solo : Solo.Program q) (closed : q.hasExtern = false)
    (entry : entryOK q = true) (mach : checkMach q m [] = true) (traps : mssaNoTrap m = true)
    (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort q) :=
  verify_concrete_elf_raw_plain_partial_of_flat ver solo closed entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout

theorem verify_concrete_elf_raw_plain_correct
    (ver : verifyProg q = .ok ()) (solo : Solo.Program q) (closed : q.hasExtern = false)
    (entry : entryOK q = true) (mach : checkMach q m [] = true) (traps : mssaNoTrap m = true)
    (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true)
    (term : RawTerminates q) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort q) :=
  verify_concrete_elf_raw_plain_correct_of_flat ver solo closed entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout term

theorem verify_concrete_elf_partial
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (cert : ClosedDeadArmBundle (fullOptProg p) plan)
    (entry : entryOK p = true) (mach : checkMach (fullOptProg p) m plan = true)
    (traps : mssaNoTrap m = true) (parsed : checkElfLayout elf = some view)
    (flat : checkFlatX86 view m = true) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) :=
  verify_concrete_elf_partial_of_flat ver solo closed hnoovf cert entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout

theorem verify_concrete_elf_correct
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (cert : ClosedDeadArmBundle (fullOptProg p) plan)
    (entry : entryOK p = true) (mach : checkMach (fullOptProg p) m plan = true)
    (traps : mssaNoTrap m = true) (parsed : checkElfLayout elf = some view)
    (flat : checkFlatX86 view m = true) (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) :=
  verify_concrete_elf_correct_of_flat ver solo closed hnoovf cert entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout term

theorem verify_concrete_elf_plain_partial
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (entry : entryOK p = true)
    (mach : checkMach (fullOptProg p) m [] = true) (traps : mssaNoTrap m = true)
    (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) :=
  verify_concrete_elf_plain_partial_of_flat ver solo closed hnoovf entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout

theorem verify_concrete_elf_plain_correct
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (entry : entryOK p = true)
    (mach : checkMach (fullOptProg p) m [] = true) (traps : mssaNoTrap m = true)
    (parsed : checkElfLayout elf = some view) (flat : checkFlatX86 view m = true)
    (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) :=
  verify_concrete_elf_plain_correct_of_flat ver solo closed hnoovf entry mach traps parsed flat
    (checkFlatX86_sound flat) ready stdout term

theorem lambek_native_elf_partial
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (cert : ClosedDeadArmBundle (fullOptProg p) plan)
    (success : compileNativeElfCertified p plan = .ok elf) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) :=
  lambek_native_elf_partial_of_flat ver solo closed hnoovf cert success
    (fun _ _ => checkFlatX86_sound) ready stdout

theorem lambek_native_elf_correct
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (cert : ClosedDeadArmBundle (fullOptProg p) plan)
    (success : compileNativeElfCertified p plan = .ok elf) (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) :=
  lambek_native_elf_correct_of_flat ver solo closed hnoovf cert success
    (fun _ _ => checkFlatX86_sound) ready stdout term

theorem lambek_native_elf_plain_partial
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (success : compileNativeElfCertified p [] = .ok elf) :
    (∃ s, Start h W (.ofList elf) launch s) ∧
    ∀ s, Start h W (.ofList elf) launch s → Partial x86Isa h.config (kernel .any .alone) W s
      (fun _ => MatchesOrResourceAbort p) :=
  lambek_native_elf_plain_partial_of_flat ver solo closed hnoovf success
    (fun _ _ => checkFlatX86_sound) ready stdout

theorem lambek_native_elf_plain_correct
    (ver : verifyProg p = .ok ()) (solo : Solo.Program p) (closed : p.hasExtern = false)
    (hnoovf : RawNoOverflow p) (success : compileNativeElfCertified p [] = .ok elf)
    (term : RawTerminates p) :
    Correct x86Isa h .any .alone W (.ofList elf) launch (fun _ => MatchesOrResourceAbort p) :=
  lambek_native_elf_plain_correct_of_flat ver solo closed hnoovf success
    (fun _ _ => checkFlatX86_sound) ready stdout term

end Unconditional
end LambekX86Proof
