import LambekX86Proof.EndToEndBenchRuntime
import LambekX86Proof.EndToEndBenchDataSmall

namespace LambekX86Proof.EndToEndBench

theorem fibOptChecked : Validated fibOpt fibOptElf := by
  replaySmall 1865 24 0 using (pieStubs (by decide +kernel) rfl rfl rfl)

end LambekX86Proof.EndToEndBench
