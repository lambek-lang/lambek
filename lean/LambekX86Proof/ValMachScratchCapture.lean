import LambekX86Proof.ValMachScratchBoundary

/-! Entering a lexical target restores the earlier equations. Physical
registers which held temporary results at that point are protected by
the scheduling freshness check. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {c t : Ctx}

def ReadyRoots (c : Ctx) :=
  ∀ k j : Nat, c.frames[k]? = some j → c.ready.get j = some ()

theorem ReadyRoots.extend (h : ReadyRoots c) (same : t.frames = c.frames)
    (keep : ∀ i, c.ready.get i = some () → t.ready.get i = some ()) :
    ReadyRoots t := by
  intro k j get
  exact keep _ (h k j (same ▸ get))

theorem ReadyRoots.insert {j}
    (h : ReadyRoots c) (same : t.frames = c.frames.push j)
    (keep : ∀ i, c.ready.get i = some () → t.ready.get i = some ())
    (add : t.ready.get j = some ()) : ReadyRoots t := by
  intro k i get
  rw [same,Array.getElem?_push] at get
  split at get
  · cases get; exact add
  exact keep _ (h k i get)

theorem ReadyRoots.pop (h : ReadyRoots c) (same : t.frames = c.frames.pop)
    (ready : t.ready = c.ready) : ReadyRoots t := by
  intro k j get
  rw [same,Array.getElem?_pop] at get
  split at get <;> try contradiction
  rw [ready]
  exact h k j get

end LambekX86Proof.ValMach
