import LambekX86Proof.RuntimeLive

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

private theorem present {o : Option ElfView} (ok : o.any snapshot = true) : o.isSome = true := by
  cases o <;> first | rfl | contradiction

private theorem getLayout {o : Option ElfView} (ok : o.isSome = true) : o = some (o.get ok) :=
  (Option.some_get ok).symm

private theorem facts {o : Option ElfView} {v : ElfView} (ok : o.any snapshot = true)
    (eq : o = some v) : v.baseVaddr + v.entryOff = 288 ∧ v.bssVaddr = 4096 ∧
      v.textBytes.drop v.entryOff = liveTextLiteral := by
  rw [eq] at ok
  simpa only [Option.any_some, snapshot, Bool.and_eq_true, beq_iff_eq, and_assoc] using ok

theorem liveParsed : (checkElfLayout liveElf).isSome = true := by
  exact present checked

def liveView : ElfView := (checkElfLayout liveElf).get liveParsed

theorem liveLayout : checkElfLayout liveElf = some liveView := getLayout liveParsed

theorem liveFacts :
    liveView.baseVaddr + liveView.entryOff = 288 ∧ liveView.bssVaddr = 4096 ∧
    liveView.textBytes.drop liveView.entryOff = liveTextLiteral :=
  facts checked liveLayout

theorem liveText_eq : liveView.textBytes.drop liveView.entryOff = liveTextLiteral :=
  liveFacts.2.2

end LambekX86Proof.RuntimeWP
