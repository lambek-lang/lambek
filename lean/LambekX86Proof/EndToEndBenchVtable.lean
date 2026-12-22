import LambekX86Proof.EndToEndBenchDataElf
import LambekX86Proof.EndToEndBenchDataSmall

namespace LambekX86Proof.EndToEndBench

-- This image has a static relocation and a read-only load segment.
-- Its BSS displacements differ from the position-independent images.
private theorem fixedStubs : RuntimeWP.checkStubs (expected vtableRawElf 1801) 1417 = true := by
  simp only [RuntimeWP.checkStubs, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · decide +kernel
  · iterate 3 (apply splitCode _ _ _ 16; · decide +kernel)
    decide +kernel
  · decide +kernel
  · apply splitCode _ _ _ 16 <;> decide +kernel
  · decide +kernel
  · apply splitCode _ _ _ 12 <;> decide +kernel

theorem vtableChecked : Validated vtable vtableRawElf := by
  replaySmall 1801 24 0 using fixedStubs

end LambekX86Proof.EndToEndBench
