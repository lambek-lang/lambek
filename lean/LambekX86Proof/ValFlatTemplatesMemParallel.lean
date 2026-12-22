import LambekX86Proof.ValFlatTemplatesMemSchedule

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


open NativeLower (HomeMove HomeSlot)
variable {ms : List HomeMove} {ρ σ : Values}

def pairs (ms : List HomeMove) : Copies.Moves HomeSlot :=
  ms.map fun x => (x.1,x.2.1)

theorem pairsPerm (ms : List HomeMove) :
    (homePairs ms).Perm ((pairs ms).filter (fun x => x.1 != x.2)) := by
  let mem := fun x : HomeMove => match x.2.1 with | .mem _ => true | _ => false
  let cut := ms.filter fun x => x.1 != x.2.1
  unfold homePairs
  simp only [List.partition_eq_filter_filter]
  rw [pairs,List.filter_map]
  exact (List.filter_append_perm mem cut).map (fun x => (x.1,x.2.1))

theorem pairsSubset : (homePairs ms).map Prod.snd ⊆ (pairs ms).map Prod.snd := by
  intro d hd
  obtain ⟨m,hit,rfl⟩ := List.mem_map.mp hd
  exact List.mem_map.mpr ⟨m,(List.mem_filter.mp ((pairsPerm ms).mem_iff.mp hit)).1,rfl⟩

theorem pairsNodup (nd : ((pairs ms).map Prod.snd).Nodup) :
    ((homePairs ms).map Prod.snd).Nodup :=
  ((pairsPerm ms).symm.map Prod.snd).nodup
    (nd.sublist (List.filter_sublist.map Prod.snd))

private theorem uniqueDest {xs : Copies.Moves HomeSlot} {x y : HomeSlot × HomeSlot}
    (nd : (xs.map Prod.snd).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (eq : x.2 = y.2) : x = y := by
  induction xs with
  | nil => contradiction
  | cons m ms ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl|left <;> rcases List.mem_cons.mp hy with rfl|right
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,right,eq.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,left,eq⟩))
    exact ih tail left right

/-- Recover the full parallel assignment, including identity moves
deleted before scheduling and the original order of the destinations. -/
theorem parallel (nd : ((pairs ms).map Prod.snd).Nodup)
    (fresh : .temp ∉ (pairs ms).map Prod.snd)
    (run : Copies.Correct .temp (homePairs ms) ρ σ) :
    Copies.Correct .temp (pairs ms) ρ σ := by
  constructor
  · intro m hit
    by_cases same : m.1 = m.2
    · rw [same]
      apply run.2 m.2 (fun eq => fresh (List.mem_map.mpr ⟨_,hit,eq⟩))
      intro bad
      obtain ⟨t,mem,eq⟩ := List.mem_map.mp bad
      obtain ⟨inside,diff⟩ := List.mem_filter.mp ((pairsPerm ms).mem_iff.mp mem)
      cases uniqueDest nd inside hit eq
      exact bne_iff_ne.mp diff same
    exact run.1 m ((pairsPerm ms).mem_iff.mpr (List.mem_filter.mpr ⟨hit,bne_iff_ne.mpr same⟩))
  exact fun r ne absent => run.2 r ne (fun hit => absent (pairsSubset hit))

end LambekX86Proof.Flat.Mem
