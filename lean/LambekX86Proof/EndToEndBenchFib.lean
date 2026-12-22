import LambekX86Proof.EndToEndBenchFibSafety
import LambekX86Proof.EndToEndBenchStackSafety
import LambekX86Proof.EndToEndBenchFibRaw
import LambekX86Proof.EndToEndBenchFibOpt
import LambekX86Proof.EndToEndBenchStack
import LambekX86Proof.EndToEndBenchVtable

namespace LambekX86Proof.EndToEndBench
open LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux

private theorem fibSource : Source fib := by sourceOK
private theorem stackSource : Source stack_align32 := by sourceOK
private theorem tableSource : Source vtable := by sourceOK

variable {ω : Type} {W : World interface ω} {e h launch}
  (ready : ReadyHost e h .any launch W) (stdout : 1 ∈ launch.descriptors)
include ready stdout

-- A fixture-specific observation proof can replace the general optimizer
-- theorem when no uniform bound on the placement choices is available.
private theorem transport {p q : Prog} {elf : List Byte} (src : Source p)
    (eq : Passes.fullOptProg p = q) (ok : Validated q elf)
    (lift : ∀ {tr status}, MatchesOrResourceAbort q tr status → MatchesOrResourceAbort p tr status) :
    Parity p elf h launch W := by
  have dst : Source q := eq ▸ (show Source (Passes.fullOptProg p) from
    ⟨Passes.fullOptProg_verify src.1, fullOptProg_solo src.2.1, fullOptProg_noExtern src.2.2⟩)
  obtain ⟨existsStart, all⟩ := raw ready stdout dst ok
  refine ⟨existsStart, fun s start => ?_⟩
  obtain ⟨defined, post⟩ := all s start
  exact ⟨defined, fun t status reach done => lift (post t status reach done)⟩

theorem fib_raw_elf_partial : Parity fib fibRawElf h launch W :=
  raw ready stdout fibSource fibChecked

theorem fib_opt_elf_partial : Parity fib fibOptElf h launch W :=
  opt ready stdout fibSource fibSafe (by decide +kernel) fibOptChecked

theorem stack_align32_raw_elf_partial : Parity stack_align32 stack_align32RawElf h launch W :=
  raw ready stdout stackSource stack_align32Checked

theorem stack_align32_opt_elf_partial :
    Parity stack_align32 stack_align32OptElf h launch W :=
  transport ready stdout stackSource (by decide +kernel) stack_align32OptChecked Stack.transfer

theorem vtable_raw_elf_partial : Parity vtable vtableRawElf h launch W :=
  raw ready stdout tableSource vtableChecked

-- Optimization is the identity here. Transport the checked image directly
-- so there is no need for the stack-shrinking side condition.
theorem vtable_opt_elf_partial : Parity vtable vtableRawElf h launch W :=
  transport ready stdout tableSource (by decide +kernel) vtableChecked (fun h => h)

end LambekX86Proof.EndToEndBench
