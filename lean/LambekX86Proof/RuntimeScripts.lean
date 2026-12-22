import LambekX86Proof.RuntimeLayout

/-! Solo runtime proofs over the linked text and the loader's chosen bias. -/
namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

def mainCode : Script :=
  [(1, .stack (.push .b64 (.reg (.low .rbx)))), (5, imm .rdi 16), (5, imm .rsi 16),
   (5, .branch (.call .b64 (-1106))), (3, movR .b64 .rdi .rax), (5, .branch (.call .b64 (-1015))),
   (5, imm .rdi 42), (5, .branch (.call .b64 (-1004))), (5, imm .rax 7),
   (1, .stack (.pop .b64 (.reg (.low .rbx)))), ret]

private def linked : ElfView := ⟨true, 288, 0, liveTextLiteral, none, 4096, 1458, []⟩

private theorem sameText (v w : ElfView)
    (same : v.textBytes.drop v.entryOff = w.textBytes.drop w.entryOff)
    (off : Nat) (script : Script) : checkScript v off script = checkScript w off script := by
  induction script generalizing off with
  | nil => simp only [checkScript]
  | cons pair _ ih =>
    obtain ⟨n, i⟩ := pair
    rw [checkScript, checkScript, ih]
    simp only [accepts, ← List.drop_drop, same]

private theorem certificate (off : Nat) (script : Script) :
    checkScript liveView off script = checkScript linked off script :=
  sameText liveView linked (liveText_eq.trans (List.drop_zero.symm)) off script

private theorem slots : ripSlot liveView = ripSlot linked := by
  funext slot next
  unfold ripSlot
  rw [liveFacts.1, liveFacts.2.1]
  rfl

private theorem splitCode (s : Script) (atIndex : Nat) (off : Nat)
    (first : checkScript linked off (s.take atIndex) = true)
    (rest : checkScript linked (off + ((s.take atIndex).map Prod.fst).sum)
      (s.drop atIndex) = true) : checkScript linked off s = true := by
  have both := checkScript_append.mpr ⟨first, rest⟩
  rwa [List.take_append_drop] at both

theorem liveStart : checkScript liveView 0 (startup liveView 1417) = true := by
  rw [certificate, startup, slots]
  decide +kernel

theorem liveInitFeats : checkScript liveView 71 (initFeats liveView) = true := by
  rw [certificate, initFeats, slots]
  change checkScript linked 71 (initFeats linked) = true
  apply splitCode _ 16
  · decide +kernel
  apply splitCode _ 16
  · decide +kernel
  apply splitCode _ 16
  · decide +kernel
  decide +kernel

theorem liveExitBytes :
    checkScript liveView 318 [(5, imm .rax 231), sys, (2, .move .ud2)] = true := by
  rw [certificate]
  decide +kernel

theorem liveExit : ExitCode liveView :=
  have ok := checkScript_cons.mp liveExitBytes
  ⟨ok.1, (checkScript_cons.mp ok.2).1⟩

theorem liveAlloc : checkScript liveView 327 allocAligned = true := by
  rw [certificate]
  apply splitCode _ 16 <;> decide +kernel

theorem liveFree : checkScript liveView 426 freeCell = true := by
  rw [certificate]
  decide +kernel

theorem liveIo : checkScript liveView 447 ioEmit = true := by
  rw [certificate]
  apply splitCode _ 12 <;> decide +kernel

theorem liveMainDecoded : checkScript liveView 1417 mainCode = true := by
  rw [certificate]
  decide +kernel

theorem liveDecoded : checkStubs liveView 1417 = true ∧ checkScript liveView 1417 mainCode = true := by
  simp only [checkStubs, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨liveStart, liveInitFeats⟩, liveExitBytes⟩, liveAlloc⟩, liveFree⟩, liveIo⟩, liveMainDecoded⟩

end LambekX86Proof.RuntimeWP
