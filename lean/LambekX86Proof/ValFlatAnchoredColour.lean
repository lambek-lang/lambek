import LambekX86Proof.ValFlatAnchoredUsage

/-! A colour's storage requirement grows monotonically across the
whole expression tree. Size and alignment are independent maxima. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower

abbrev Colours := List (Nat × Nat × Nat)

def Covers (xs : Colours) (k n a : Nat) : Prop :=
  ∃ m b, (k,m,b) ∈ xs ∧ n ≤ m ∧ a ≤ b

structure ColourGrowth (xs ys : Colours) : Prop where
  unique : (xs.map Prod.fst).Nodup → (ys.map Prod.fst).Nodup
  grow : ∀ k n a, Covers xs k n a → Covers ys k n a

namespace ColourGrowth

variable {xs ys zs : Colours}

theorem refl (xs : Colours) : ColourGrowth xs xs := ⟨id,fun _ _ _ => id⟩

theorem trans (h : ColourGrowth xs ys) (g : ColourGrowth ys zs) : ColourGrowth xs zs :=
  ⟨g.unique ∘ h.unique,fun k n a => g.grow k n a ∘ h.grow k n a⟩

abbrev addColour (k n a : Nat) (xs : Colours) :=
  (Needs.step {stack := xs} .x86_64 (.stackAlloc k n a 0)).stack

theorem reserveColour (k n a : Nat) (xs : Colours) :
    let ys := addColour k n a xs
    ColourGrowth xs ys ∧ Covers ys k n a ∧
      ∀ j ∈ ys.map Prod.fst, j = k ∨ j ∈ xs.map Prod.fst := by
  induction xs with
  | nil =>
    rw [show addColour k n a [] = [(k,n,a)] from rfl]
    exact ⟨⟨by simp,fun _ _ _ h => by
      obtain ⟨_,_,hit,_⟩ := h; contradiction⟩,
      ⟨n,a,.head _,Nat.le_refl _,Nat.le_refl _⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,m,b⟩ := x
    obtain ⟨ext,⟨u,v,mem,size,align⟩,keys⟩ := ih
    rw [show addColour k n a ((j,m,b)::xs) =
      (if j == k then (k,max n m,max a b)::xs else (j,m,b)::addColour k n a xs) from rfl]
    split
    · rename_i eq
      have := eq_of_beq eq
      subst j
      refine ⟨⟨by simp,?_⟩,⟨_,_,.head _,Nat.le_max_left ..,Nat.le_max_left ..⟩,?_⟩
      · rintro l i d ⟨p,q,hit,lo,al⟩
        rcases List.mem_cons.mp hit with now|later
        · cases now
          exact ⟨_,_,.head _,Nat.le_trans lo (Nat.le_max_right ..),
            Nat.le_trans al (Nat.le_max_right ..)⟩
        exact ⟨p,q,.tail _ later,lo,al⟩
      · exact fun _ h => .inr h
    · rename_i ne
      refine ⟨⟨?_,?_⟩,⟨u,v,.tail _ mem,size,align⟩,?_⟩
      · simp only [List.map_cons,List.nodup_cons]
        rintro ⟨miss,nd⟩
        exact ⟨fun h => (keys j h).elim (fun e => ne (beq_iff_eq.mpr e)) miss,ext.unique nd⟩
      · rintro l i d ⟨p,q,hit,lo,al⟩
        rcases List.mem_cons.mp hit with now|later
        · cases now; exact ⟨_,_,.head _,lo,al⟩
        obtain ⟨r,s,incl,sz,al'⟩ := ext.grow l i d ⟨p,q,later,lo,al⟩
        exact ⟨r,s,.tail _ incl,sz,al'⟩
      · intro l hit
        rcases List.mem_cons.mp hit with here|later
        · exact .inr (List.mem_cons.mpr (.inl here))
        exact (keys l later).imp_right (List.Mem.tail _)

end ColourGrowth
end LambekX86Proof.Flat.Stitch
