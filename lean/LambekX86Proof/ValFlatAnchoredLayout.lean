import LambekX86Proof.ValFlatAnchoredOffsets

namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower LambekSpec

namespace LocalLayout

variable {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {r : Needs}
  {xs : Colours} {start stop align : Nat} {t : Table}

theorem extract (plan : frame .x86_64 fn r = .ok fr) :
    ∃ (s z : State), forIn r.stack s place = .ok z ∧ fr.stack = z.2 ∧
      z.1.bytes ≤ fr.spec.bytes ∧ z.1.align = fr.spec.align := by
  rw [frame] at plan
  dsimp only at plan
  split at plan
  · contradiction
  simp only [pure_bind] at plan
  obtain ⟨_,_,a⟩ := Alu.bindOk plan
  obtain ⟨_,_,b⟩ := Alu.bindOk a
  obtain ⟨z,run,last⟩ := Alu.bindOk b
  split at last
  · contradiction
  cases last
  exact ⟨_,z,run,rfl,Alu.align_ge _ _ (by decide),rfl⟩

theorem fromFrame (arch : m.arch = .x86_64)
    (plan : frame m.arch fn (requirements m fn) = .ok fr) :
    Room (requirements m fn).stack 0 fr.spec.bytes fr.spec.align fr.stack ∧
      Separate (requirements m fn).stack fr.stack := by
  rw [arch] at plan
  obtain ⟨s,z,run,eq,lo,al⟩ := extract plan
  rw [eq,← al]
  have nd := stackColours arch fn
  refine ⟨?_,separate run nd⟩
  intro k n a hit
  obtain ⟨off,get,_,fits,pow,pad,le⟩ := room run nd k n a hit
  exact ⟨off,get,Nat.zero_le _,Nat.le_trans fits lo,pow,pad,le⟩

theorem Room.slot {k n a} (layout : Room xs start stop align t)
    (cover : Covers xs k n a) (pow : Verify.pow2 a = true) :
    ∃ off, t.lookup k = some off ∧ start ≤ off ∧ off + max 1 n ≤ stop ∧
      off % a = 0 ∧ a ≤ align := by
  obtain ⟨u,v,mem,size,al⟩ := cover
  obtain ⟨off,get,lo,hi,power,pad,le⟩ := layout _ _ _ mem
  refine ⟨off,get,lo,by omega,?_,by omega⟩
  exact Mem.alignedSlot (top := off) (off := 0) pow ((Mem.pow2_iff _).mp power) al pad
    (Nat.zero_mod _)

theorem Separate.slots {k n a j u b p q} (sep : Separate xs t)
    (left : Covers xs k n a) (right : Covers xs j u b) (ne : k ≠ j)
    (first : t.lookup k = some p) (second : t.lookup j = some q) :
    p + max 1 n ≤ q ∨ q + max 1 u ≤ p := by
  obtain ⟨_,_,hit,sz,_⟩ := left
  obtain ⟨_,_,hit',sz',_⟩ := right
  have := sep _ _ _ hit _ _ _ hit' ne _ _ first second
  omega

end LocalLayout
end LambekX86Proof.Flat.Stitch
