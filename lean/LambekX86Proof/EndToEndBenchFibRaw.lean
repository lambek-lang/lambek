import LambekX86Proof.EndToEndBenchRuntime
import LambekX86Proof.EndToEndBenchDataSmall

namespace LambekX86Proof.EndToEndBench

theorem fibChecked : Validated fib fibRawElf := by
  replaySmall 1817 24 0 using (pieStubs (by decide +kernel) rfl rfl rfl)

end LambekX86Proof.EndToEndBench
