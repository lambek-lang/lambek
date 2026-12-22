import LambekX86Proof.ValFlatAnchoredPrivate

/-! Block replacement preserves the machine representation of every old
pointer, including pointers into a block whose lifetime has just ended. -/
namespace LambekX86Proof.Flat.Stitch
open LambekSpec LambekBackend
open _root_.X86.User

variable {h g : RawHeap} {l off addr n a lo hi : Nat} {xs : List UInt8}
  {b : AllocBlock} {map : HeapMap} {st : Bool}

def KeepsBits (h g : RawHeap) : Prop :=
  ∀ i c, h.getBlock i = some c → ∃ d, g.getBlock i = some d ∧
    d.baseAddr = c.baseAddr ∧ d.size = c.size

theorem KeepsBits.val (same : KeepsBits h g) (x : RawVal) (z : U64)
    (old : ValRel h x z) : ValRel g x z := by
  cases x with
  | ptr i k =>
    unfold ValRel mssaBits at old ⊢
    cases hit : h.getBlock i with
    | none => simp [hit] at old
    | some c =>
      obtain ⟨d,get,base,size⟩ := same i c hit
      simp only [hit,get,bind,Option.bind_some,base,size] at old ⊢
      exact old
  | _ => exact old

theorem KeepsBits.alloc (step : h.allocBlock .w64 addr n a st = some (l,g)) :
    KeepsBits h g := fun _ c hit => ⟨c,RawHeap.alloc_preserves step hit,rfl,rfl⟩

structure Replacement (h g : RawHeap) : Prop where
  bits : KeepsBits h g
  old : ∀ i c, Live g i c → ∃ d, Live h i d ∧ d.baseAddr = c.baseAddr ∧
    d.size = c.size ∧ d.isStack = c.isStack ∧ d.isStatic = c.isStatic

namespace Replacement

theorem change (hit : h.getBlock l = some b) (alive : b.alive = true)
    (bs : List (Option UInt8)) (flag : Bool) :
    Replacement h {h with blocks := RawHeap.replace {b with bytes := bs, alive := flag} h.blocks} := by
  let d := {b with bytes := bs, alive := flag}
  have eq := RawHeap.loc_of_find hit
  constructor
  · intro i c found
    by_cases atLoc : i = l
    · subst i
      cases Option.some.inj (found.symm.trans hit)
      exact ⟨d,RawHeap.find_replace hit d eq,rfl,rfl⟩
    exact ⟨c,(RawHeap.find_other (b := d)
      (fun e => atLoc (e.symm.trans eq)) _).trans found,rfl,rfl⟩
  intro i c live
  by_cases atLoc : i = l
  · subst i
    cases Option.some.inj (live.1.symm.trans (RawHeap.find_replace hit d eq))
    exact ⟨b,⟨hit,alive⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨c,⟨(RawHeap.find_other (b := d)
    (fun e => atLoc (e.symm.trans eq)) _).symm.trans live.1,live.2⟩,rfl,rfl,rfl,rfl⟩

theorem write (step : h.writeBytes l off xs = some g) : Replacement h g := by
  unfold RawHeap.writeBytes at step
  split at step <;> try contradiction
  rename_i c hit
  split at step <;> try contradiction
  rename_i ok
  cases step
  exact change hit ok.1 _ _

theorem free (step : h.freeBlock l = some g) : Replacement h g := by
  unfold RawHeap.freeBlock at step
  split at step <;> try contradiction
  rename_i c hit
  split at step <;> try contradiction
  rename_i ok
  cases step
  exact change hit ok.1 _ _

theorem vacant (edit : Replacement h g) (empty : Vacant h map lo hi) :
    Vacant g map lo hi := by
  intro i c live j held
  obtain ⟨d,old,base,size,_⟩ := edit.old i c live
  apply empty i d old j
  cases e : map i <;> simpa only [e,HeapMap.holds,base,size] using held

end Replacement

theorem Vacant.push (empty : Vacant h map lo hi)
    (step : h.allocBlock .w64 addr n a true = some (l,g))
    (fresh : map l = none) (above : hi ≤ addr ∨ addr+n ≤ lo) : Vacant g map lo hi := by
  intro i c live j held
  obtain ⟨_,rfl,_,get⟩ := RawHeap.alloc_fresh step
  by_cases atLoc : i = h.nextLoc
  · subst i
    cases Option.some.inj (live.1.symm.trans get)
    rw [fresh] at held
    change addr ≤ j ∧ j < addr + n at held
    omega
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  have found := live.1
  unfold RawHeap.getBlock at found
  rw [RawHeap.findBlock,ite_eq_right (Ne.symm atLoc)] at found
  exact empty _ _ ⟨found,live.2⟩ _ held

end LambekX86Proof.Flat.Stitch
