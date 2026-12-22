import LambekX86Proof.EndToEndBenchDataElf

namespace LambekX86Proof.EndToEndBench
open RuntimeWP

-- The PIEs have different ELF headers and user code. The scripts only read
-- the first 540 runtime bytes and use the same relative BSS addresses.
private def prefixBytes (v : ElfView) := (v.textBytes.drop v.entryOff).take 540

private theorem scriptOfPrefix {v w : ElfView} (same : prefixBytes v = prefixBytes w)
    (s : Script) (off : Nat) (bound : off + (s.map Prod.fst).sum ≤ 540) :
    checkScript v off s = checkScript w off s := by
  induction s generalizing off with
  | nil => rfl
  | cons pair more ih =>
    obtain ⟨n,i⟩ := pair
    simp only [List.map_cons, List.sum_cons] at bound
    have eq := congrArg (fun bs => (bs.drop off).take n) same
    simp only [prefixBytes, List.drop_take, List.take_take,
      Nat.min_eq_left (show n ≤ 540 - off by omega), List.drop_drop] at eq
    rw [checkScript, checkScript, ih _ (by omega)]
    unfold accepts
    rw [eq]

private def reference := expected fibRawElf 1817

private theorem referenceOK : checkStubs reference 1417 = true := by
  simp only [checkStubs, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · decide +kernel
  · iterate 3 (apply splitCode _ _ _ 16; · decide +kernel)
    decide +kernel
  · decide +kernel
  · apply splitCode _ _ _ 16 <;> decide +kernel
  · decide +kernel
  · apply splitCode _ _ _ 12 <;> decide +kernel

theorem pieStubs {v : ElfView} (same : prefixBytes v = prefixBytes reference)
    (base : v.baseVaddr = reference.baseVaddr) (entry : v.entryOff = reference.entryOff)
    (bss : v.bssVaddr = reference.bssVaddr) : checkStubs v 1417 = true := by
  have a : startup v 1417 = startup reference 1417 := by simp only [startup,ripSlot,base,entry,bss]
  have b : initFeats v = initFeats reference := by simp only [initFeats,ripSlot,base,entry,bss]
  unfold checkStubs
  rw [a,b]
  iterate 6 rw [scriptOfPrefix same _ _ (by decide +kernel)]
  exact referenceOK

end LambekX86Proof.EndToEndBench
