import LambekX86Proof.EndToEndBenchCore
import LambekX86Proof.EndToEndBenchFib
import LambekX86Proof.EndToEndBenchDataHeap
import LambekX86Proof.EndToEndBenchDataBitops
import LambekX86Proof.EndToEndBenchDataForest

namespace LambekX86Proof.EndToEndBench
open LambekSpec LambekBackend LambekProof
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

def plan : CertLivePlan := [(2,[0,0],0)]
def transported := (Passes.fullOptWithPlan forest plan).2

-- Check the complete ELF snapshots against both compiler paths. The kernel
-- proofs consume no result from the command evaluator.
private def images (p : Prog) (unoptimized optimized : List Byte) : Bool :=
  (compileNativeElfRaw p).toOption == some unoptimized &&
    (compileNativeElfCertified p).toOption == some optimized

#guard images fib fibRawElf fibOptElf
#guard images stack_align32 stack_align32RawElf stack_align32OptElf
#guard images vtable vtableRawElf vtableRawElf
#guard images box boxRawElf boxRawElf
#guard (compileNativeElfRaw option_box).isOk && (compileNativeElfCertified option_box).isOk
#guard (compileNativeElfRaw array).isOk && (compileNativeElfCertified array).isOk
#guard (compileNativeElfRaw bitops_mulhi).isOk && (compileNativeElfCertified bitops_mulhi).isOk
#guard (compileNativeElfRaw forest plan).isOk && (compileNativeElfCertified forest transported).isOk

private theorem boxSource : Source box := by sourceOK
private theorem optionSource : Source option_box := by sourceOK
private theorem arraySource : Source array := by sourceOK
private theorem forestSource : Source forest := by sourceOK

-- At 500 instructions the bitops verifier is too large for a single replay.
-- Raw success supplies verification. Certified success checks the optimized input.
private theorem bitsSource (ver : verifyProg bitops_mulhi = .ok ()) : Source bitops_mulhi :=
  ⟨ver, by constructor <;> decide +kernel, rfl⟩

variable {ω : Type} {W : World interface ω} {e h launch} {elf : List Byte}
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ready stdout

theorem box_raw_elf_partial (ok : compileNativeElfRaw box [] = .ok elf) :
    Parity box elf h launch W :=
  rawOutput ready stdout boxSource ok

theorem box_opt_elf_partial (ov : RawNoOverflow box)
    (ok : compileNativeElfCertified box [] = .ok elf) : Parity box elf h launch W :=
  optOutput ready stdout boxSource ov ok

theorem option_box_raw_elf_partial (ok : compileNativeElfRaw option_box [] = .ok elf) :
    Parity option_box elf h launch W :=
  rawOutput ready stdout optionSource ok

theorem option_box_opt_elf_partial (ov : RawNoOverflow option_box)
    (ok : compileNativeElfCertified option_box [] = .ok elf) : Parity option_box elf h launch W :=
  optOutput ready stdout optionSource ov ok

theorem array_raw_elf_partial (ok : compileNativeElfRaw array [] = .ok elf) :
    Parity array elf h launch W :=
  rawOutput ready stdout arraySource ok

theorem array_opt_elf_partial (ov : RawNoOverflow array)
    (ok : compileNativeElfCertified array [] = .ok elf) : Parity array elf h launch W :=
  optOutput ready stdout arraySource ov ok

theorem bitops_mulhi_raw_elf_partial (ok : compileNativeElfRaw bitops_mulhi [] = .ok elf) :
    Parity bitops_mulhi elf h launch W :=
  rawOutput ready stdout (bitsSource (inputOK ok)) ok

theorem bitops_mulhi_opt_elf_partial (ver : verifyProg bitops_mulhi = .ok ())
    (ov : RawNoOverflow bitops_mulhi)
    (ok : compileNativeElfCertified bitops_mulhi [] = .ok elf) : Parity bitops_mulhi elf h launch W :=
  optOutput ready stdout (bitsSource ver) ov ok

theorem lbk_forest_raw_elf_partial (cert : ClosedDeadArmBundle forest plan)
    (ok : compileNativeElfRaw forest plan = .ok elf) : Parity forest elf h launch W := by
  obtain ⟨entry,_,_,mach,traps,layout,flat⟩ := compileNativeElfRaw_checks ok
  exact verify_concrete_elf_raw_partial ready stdout cert.verifyProg cert.1 cert.2.1 cert
    entry mach traps layout flat

theorem lbk_forest_opt_elf_partial (ov : RawNoOverflow forest)
    (cert : ClosedDeadArmBundle (Passes.fullOptProg forest) transported)
    (ok : compileNativeElfCertified forest transported = .ok elf) : Parity forest elf h launch W :=
  lambek_native_elf_partial ready stdout forestSource.1 forestSource.2.1 forestSource.2.2 ov cert ok

end LambekX86Proof.EndToEndBench
