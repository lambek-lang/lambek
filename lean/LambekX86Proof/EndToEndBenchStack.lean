import LambekX86Proof.EndToEndBenchRuntime
import LambekX86Proof.EndToEndBenchDataSmall

namespace LambekX86Proof.EndToEndBench

theorem stack_align32Checked : Validated stack_align32 stack_align32RawElf := by
  replaySmall 1753 24 0 using (pieStubs (by decide +kernel) rfl rfl rfl)

theorem stack_align32OptChecked : Validated stack_align32Opt stack_align32OptElf := by
  replaySmall 1737 24 0 using (pieStubs (by decide +kernel) rfl rfl rfl)

end LambekX86Proof.EndToEndBench
