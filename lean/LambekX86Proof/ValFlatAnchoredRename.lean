import LambekX86Proof.ValFlatAnchoredSpill
import LambekX86Proof.ValFlatTemplatesMemParallel

/-! Scheduling is independent of the embedding of spill colours in
the frame. The pre-layout and post-layout lists break the same cycles. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower

structure Emb where
  offset : Nat → Nat
  inj : Function.Injective offset

def place {base stop : Nat} {slots : Array Nat} (b : Spill.Bank base stop slots) : Emb where
  offset i := slots[i]?.getD (stop+i)
  inj := by
    intro i j eq
    cases l : slots[i]? <;> cases r : slots[j]? <;> simp only [l,r,Option.getD] at eq
    · omega
    · have := b.word _ _ r; omega
    · have := b.word _ _ l; omega
    by_cases ne : i = j
    · exact ne
    have := b.separate _ _ _ _ l r ne
    omega

abbrev Pair := HomeSlot × HomeSlot
namespace Emb
variable (e : Emb)

def slot : HomeSlot → HomeSlot
  | .mem i => .mem (e.offset i)
  | r => r

def pair (p : Pair) : Pair := (e.slot p.1,e.slot p.2)
def move (m : HomeMove) : HomeMove := (e.slot m.1,e.slot m.2.1,m.2.2)

theorem eq (a b : HomeSlot) : e.slot a = e.slot b ↔ a = b := by
  cases a <;> cases b <;> simp [slot,e.inj.eq_iff]

theorem same (a : HomeSlot) : e.slot a = .temp ↔ a = .temp := e.eq a .temp

private theorem erase (a : Pair) (ms : List Pair) :
    (ms.map e.pair).erase (e.pair a) = (ms.erase a).map e.pair := by
  induction ms with
  | nil => rfl
  | cons b bs ih =>
    have h : e.pair b = e.pair a ↔ b = a := by
      obtain ⟨x,y⟩ := a; obtain ⟨z,w⟩ := b
      simp [pair,eq]
    simp only [List.map_cons,List.erase_cons,beq_iff_eq,h,ih]
    split <;> rfl

private theorem find (ms ps : List Pair) :
    (ms.map e.pair).find? (Copies.sink (ps.map e.pair)) =
    (ms.find? (Copies.sink ps)).map e.pair := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    have hit : (e.pair a).2 ∈ (ps.map e.pair).map Prod.fst ↔ a.2 ∈ ps.map Prod.fst := by
      simp only [List.map_map,List.mem_map,Function.comp_apply,pair,eq]
    simp only [List.map_cons,List.find?_cons,ih,Copies.sink,hit]
    split <;> rfl

theorem schedule (n : Nat) (ms : List Pair) :
    Copies.schedule .temp n (ms.map e.pair) = (Copies.schedule .temp n ms).map e.pair := by
  induction n generalizing ms with
  | zero => rfl
  | succ n ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      have path := e.find (m::ms) (m::ms)
      rw [List.map_cons] at path
      rw [List.map_cons,Copies.schedule,Copies.schedule,path]
      cases (m::ms).find? (Copies.sink (m::ms)) with
      | some a =>
        simp only [Option.map_some,List.map_cons]
        rw [← List.map_cons,e.erase,ih]
      | none =>
        have redirect : (ms.map e.pair).map (Copies.redirect (e.pair m).2 .temp) =
            (ms.map (Copies.redirect m.2 .temp)).map e.pair := by
          rw [List.map_map,List.map_map]
          apply List.map_congr_left
          intro a _
          simp only [Function.comp_apply,pair,Copies.redirect,eq]
          split <;> rfl
        simp only [Option.map_none,redirect,ih]
        simp only [show (e.pair m).1 = (e.pair m).2 ↔ m.1 = m.2 from e.eq _ _]
        split <;> rfl

end Emb
end LambekX86Proof.Flat.Stitch.Copy
