import LambekX86Proof.ValFlatAnchoredSchedule
import LambekX86Proof.ValFlatAnchoredHints

/-! A sink need only read an initialized source. When there is no
sink, every destination is a source and the old temporary is dead.
Memory destinations precede all register destinations. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower

open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

def Normal (low stop : Nat) : HomeSlot → Prop
  | .reg r => Hint.Allowed r
  | .mem n => low ≤ n ∧ n % 8 = 0 ∧ n+8 ≤ stop
  | _ => False

def OnStack : HomeSlot → Bool
  | .mem _ => true
  | _ => false

def Sorted (ps : List Pair) :=
  ps.Pairwise fun a b => OnStack b.2 = true → OnStack a.2 = true

private theorem pairwise {R : HomeMove → HomeMove → Prop} {xs : List HomeMove}
    (h : ∀ a ∈ xs, ∀ b ∈ xs, R a b) : xs.Pairwise R := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (fun b hb => h a (.head _) b (.tail _ hb))
      (ih fun b hb c hc => h b (.tail _ hb) c (.tail _ hc))

theorem sorted (ms : List HomeMove) : Sorted (Mem.homePairs ms) := by
  let edges := ms.filter fun m => m.1 != m.2.1
  let pred := fun a : HomeMove => OnStack a.2.1
  change Sorted (((edges.partition pred).1 ++ (edges.partition pred).2).map fun m => (m.1,m.2.1))
  rw [List.partition_eq_filter_filter,Sorted,List.pairwise_map,List.pairwise_append]
  have left : ∀ a ∈ edges.filter pred, OnStack a.2.1 = true :=
    fun a h => (List.mem_filter.mp h).2
  have right : ∀ b ∈ edges.filter (Bool.not ∘ pred), OnStack b.2.1 ≠ true :=
    fun b h e => by
      have flip : (!OnStack b.2.1) = true := (List.mem_filter.mp h).2
      simp [e] at flip
  refine ⟨?_,?_,fun a ha _ _ _ => left a ha⟩
  · exact (pairwise fun _ ha _ _ _ => left _ ha)
  exact (pairwise fun _ _ _ hb h => False.elim (right _ hb h))

abbrev Values := HomeSlot → U64 → Prop

structure Graph (low stop : Nat) (ps : List Pair) (ρ : Values) : Prop where
  src : ∀ x ∈ ps.map Prod.fst, (Normal low stop x ∨ x = .temp) ∧ ∃ v, ρ x v
  dst : ∀ x ∈ ps.map Prod.snd, Normal low stop x
  unique : (ps.map Prod.snd).Nodup
  sorted : Sorted ps

variable {low stop : Nat} {ρ : Values} {ps : List Pair} {a : Pair}

theorem Normal.ne {x : HomeSlot} (h : Normal low stop x) : x ≠ .temp := by
  rintro rfl; exact h

theorem Graph.pop (g : Graph low stop ps ρ) (hit : ps.find? (Copies.sink ps) = some a) :
    Graph low stop (ps.erase a) (Copies.write a.1 a.2 ρ) := by
  have sink := List.find?_some hit
  have miss : a.2 ∉ ps.map Prod.fst := of_decide_eq_true sink
  refine ⟨?_,fun x h => g.dst x (List.erase_sublist.map Prod.snd |>.subset h),
    g.unique.sublist (List.erase_sublist.map Prod.snd),g.sorted.sublist List.erase_sublist⟩
  intro x h
  have inside := (List.erase_sublist.map Prod.fst).subset h
  rw [Copies.write,ite_eq_right (show x ≠ a.2 from fun e => miss (e ▸ inside))]
  exact g.src x inside

theorem Graph.cycle (g : Graph low stop ps ρ) (h : ps.find? (Copies.sink ps) = none) :
    ps.map Prod.snd ⊆ ps.map Prod.fst ∧ .temp ∉ ps.map Prod.fst := by
  have sub : ps.map Prod.snd ⊆ ps.map Prod.fst := by
    intro x hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    by_cases has : p.2 ∈ ps.map Prod.fst
    · exact has
    exact False.elim (List.find?_eq_none.mp h p hp (decide_eq_true has))
  refine ⟨sub,fun hit => ?_⟩
  have nd := List.nodup_cons.mpr ⟨fun h => (g.dst .temp h).ne rfl,g.unique⟩
  have count := nd.length_le_of_subset (show .temp :: ps.map Prod.snd ⊆ ps.map Prod.fst from by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact hit
    exact sub mem)
  simp only [List.length_cons,List.length_map] at count
  omega

def redirected (a : Pair) (ps : List Pair) := ps.map (Copies.redirect a.2 .temp)

theorem Graph.cut (g : Graph low stop (a::ps) ρ) (free : .temp ∉ (a::ps).map Prod.fst) :
    Graph low stop (redirected a ps)
      (Copies.write a.1 a.2 (Copies.write a.2 .temp ρ)) := by
  have dst := g.dst a.2 (.head _)
  have eq : (redirected a ps).map Prod.snd = ps.map Prod.snd := by
    rw [redirected,List.map_map]; rfl
  refine ⟨?_,fun x h => g.dst x (.tail _ (eq ▸ h)),eq.symm ▸ (List.nodup_cons.mp g.unique).2,?_⟩
  · intro x hit
    rw [redirected,List.map_map] at hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hit
    simp only [Function.comp_apply,Copies.redirect]
    obtain ⟨normal,v,read⟩ := g.src p.1 (.tail _ (List.mem_map_of_mem hp))
    split
    · rename_i same
      refine ⟨.inr rfl,v,?_⟩
      rw [Copies.write,ite_eq_right (Ne.symm dst.ne),Copies.write,ite_eq_left rfl,← same]
      exact read
    rename_i diff
    refine ⟨normal,?_⟩
    have miss : p.1 ≠ .temp := fun e => free (.tail _ (List.mem_map.mpr ⟨p,hp,e⟩))
    rw [Copies.write,ite_eq_right diff,Copies.write,ite_eq_right miss]
    exact ⟨v,read⟩
  rw [Sorted,redirected,List.pairwise_map]
  exact (List.pairwise_cons.mp g.sorted).2

end LambekX86Proof.Flat.Stitch.Copy
