import LambekX86Proof.ValFlatAnchoredSources
import LambekX86Proof.ValFlatAnchoredStores

/-! The interval below the local slots belongs to the implementation.
A store there cannot overwrite even a pending byte of a live block. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {m : MSSAProg} {s : MSSAState} {fn : MSSAFunc} {fr : NativeLower.Frame}
  {sp cursor first top start low stop lo hi : Nat} {map : HeapMap} {fp : Footprint} {v y : V}

def Vacant (h : RawHeap) (map : HeapMap) (lo hi : Nat) :=
  ∀ i b, Live h i b → ∀ j, HeapMap.holds b (map i) j → j < lo ∨ hi ≤ j

theorem Area.privateStores (area : Area m fn fr sp cursor top fp v map s)
    (bounds : Spill.Bounds fn fr start low stop)
    (writes : Stores fp first top cursor lo hi v y)
    (free : Vacant s.heap map lo sp) (right : hi ≤ sp+stop) : Area m fn fr sp cursor top fp y map s := by
  refine {area with heap := writes.pending area.heap ?_}
  intro i b live j held
  rcases area.free _ _ live with out|⟨k,cost,mem⟩
  · have := out.2 _ held
    have gap := free _ _ live _ held
    have := bounds.hi
    omega
  obtain ⟨off,_,get,atLoc,stack,base,_⟩ := area.locals.slot _ _ _ mem
  cases Option.some.inj (atLoc.1.symm.trans live.1)
  have noMap : map i = none := by
    rcases area.heap.cell _ _ live with cell|pending
    · exact Option.not_isSome_iff_eq_none.mp (by simp [cell.dynamic,stack])
    exact pending.1
  rw [noMap] at held
  change b.baseAddr ≤ j ∧ j < b.baseAddr + b.size at held
  have := bounds.locals _ _ get
  exact .inr (Nat.le_trans right (Nat.le_trans (Nat.add_le_add_left this sp) (base ▸ held.1)))

namespace Spill
variable {a : IntRegs} {k off : Nat} {z : U64} {ww : SimdWidth}

structure Patch (fp : Footprint) (first top cursor : Nat) (fr : NativeLower.Frame)
    (sp k : Nat) (z : U64) (v y : V) : Prop where
  write : ∃ off p, fr.spills[k]? = some off ∧ p.toNat = sp+off ∧
    StackWrite fp v y first top cursor p z

variable (patch : Patch fp first top cursor fr sp k z v y)
include patch

theorem Patch.result : HomeRel fp y a s.toMSSACore fr sp z (.spill k .gpr ww) := by
  obtain ⟨n,p,hit,eq,write⟩ := patch.write
  exact ⟨n,hit,eq ▸ write.held⟩

theorem Patch.stores (bounds : Bounds fn fr start low stop) :
    Stores fp first top cursor (sp+low) (sp+stop) v y := by
  obtain ⟨n,p,hit,eq,write⟩ := patch.write
  obtain ⟨left,_,right⟩ := bounds.bank.word _ _ hit
  exact .cons (by rw [eq]; omega) (by rw [eq]; omega) write .refl

theorem Patch.preserved {w : U64} {l : AllocLoc} (distinct : SpillLayout fr)
    (old : HomeRel fp v a s.toMSSACore fr sp w l)
    (ne : ∀ i cl width, l = .spill i cl width → k ≠ i) :
    HomeRel fp y a s.toMSSACore fr sp w l := by
  cases l with
  | reg r => cases r <;> exact old
  | remat => exact old
  | spill i bank size =>
    cases bank with
    | vec => contradiction
    | gpr =>
      obtain ⟨n,p,hit,eq,write⟩ := patch.write
      obtain ⟨j,get,word⟩ := old
      refine ⟨j,get,?_⟩
      rcases distinct k i n j hit get (ne i _ _ rfl) with left|right
      · exact write.above (by rw [eq]; omega) word
      exact write.below (by rw [eq,toBytes8]; omega) word

end Spill
end LambekX86Proof.Flat.Stitch
