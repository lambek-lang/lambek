import LambekX86Proof.ValFlatBodyAlu
import LambekX86Proof.ValFlatBodyBranch
import LambekX86Proof.ValFlatBodyMem
import LambekX86Proof.ValFlatAnchoredTransfers

namespace LambekX86Proof
open LambekBackend Flat.Stitch

/-- The remaining obligation is preservation from each reachable body
cut. Startup, the initial prologue, both observations and termination are
discharged by the composition theorem. -/
theorem checkFlatX86_sound_of_preservation {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true)
    (preserve : ∀ l, flatLayout view m = some l →
      ∀ r : Run view l m, ∃ active, r.Preserved active) : FlatSim view m :=
  checkFlatX86_sound_of_linuxBlocks ok fun l eq => linuxBlocks ok eq (preserve l eq)

/-- Transfer obligations after the checked startup prologues and at
ordinary body points. The active relation may record the state of
suspended calls in addition to the current allocation point. -/
theorem checkFlatX86_sound_of_transfers {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true)
    (transfers : ∀ l, flatLayout view m = some l →
      ∀ r : Run view l m, ∃ inv, r.Transfers inv) : FlatSim view m := by
  apply checkFlatX86_sound_of_preservation ok
  intro l eq r
  obtain ⟨inv,h⟩ := transfers l eq r
  exact ⟨r.Active inv,h.preserved⟩

/-- Original body rule with the page bound supplied by the validator. -/
theorem checkFlatX86_sound_of_body {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true)
    (direct : ∀ l, ∀ r : Run view l m, ∀ t a v, Reached view l m r.base t →
      r.Direct t a v → r.Fragment r.ActiveRel t a v)
    (indirect : ∀ l, ∀ r : Run view l m, ∀ t a v, Reached view l m r.base t →
      r.Indirect t a v → r.block (r.resume r.ActiveRel t) a v)
    (body : ∀ l, ∀ r : Run view l m, ∀ t a v, Reached view l m r.base t →
      r.BodyCut t a v → t.expr ≠ .trap → r.Fragment r.ActiveRel t a v) :
    FlatSim view m :=
  checkFlatX86_sound_of_preservation ok fun l _ r =>
    ⟨r.ActiveRel,Run.preserved_of_body (fun f mem _ => r.small f mem)
      (direct l r) (indirect l r) (body l r)⟩

/-- Every ELF accepted by the flat x86 validator simulates its MSSA program. -/
theorem checkFlatX86_sound {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true) : FlatSim view m :=
  checkFlatX86_sound_of_anchored ok fun _ _ r => ⟨activeAt r, transfers r⟩

end LambekX86Proof
