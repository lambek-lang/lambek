import LambekX86Proof.ValFlatAnchoredOrder

/-! The temporary carries a value only while it is a remaining
source. If that value resides in R11, all destinations are registers. -/
namespace LambekX86Proof.Flat.Stitch.Copy
open LambekBackend NativeLower

open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

abbrev r11 := HomeSlot.reg (.x86Gpr .r11)
def Spare (t : HomeSlot) := t = .temp ∨ t = r11

variable {low stop : Nat} {ρ σ : Values} {ps : List Pair} {a : Pair} {t s d : HomeSlot}

def Carry (t : HomeSlot) (ps : List Pair) :=
  .temp ∈ ps.map Prod.fst → Spare t ∧
    (t = r11 → ∀ d ∈ ps.map Prod.snd, OnStack d = false)

def use (t s : HomeSlot) := if s = .temp then t else s

inductive Trace (low stop : Nat) :
    Values → HomeSlot → Prop → List HomeMove → Values → Prop where
  | done {ρ t live} : Trace low stop ρ t live [] ρ
  | move {ρ σ s d t live next ms}
      (src : Normal low stop s ∨ s = .temp ∧ live ∧ Spare t)
      (dst : Normal low stop d)
      (read : ∃ v, ρ s v)
      (keep : next → live ∧ Spare t ∧ (t = r11 → OnStack d = false))
      (rest : Trace low stop (Copies.write s d ρ) t next ms σ) :
      Trace low stop ρ t live ((use t s,d,.gpr)::ms) σ
  | save {ρ σ s t live ms}
      (src : Normal low stop s) (read : ∃ v, ρ s v)
      (rest : Trace low stop (Copies.write s .temp ρ) (temp s) True ms σ) :
      Trace low stop ρ t live ((s,temp s,.gpr)::ms) σ

theorem Normal.spare (h : Normal low stop s) :
    Spare (temp s) ∧ (temp s = r11 → OnStack s = false) := by
  cases s with
  | reg r =>
    obtain ⟨x,rfl,_⟩ := h
    exact ⟨.inr rfl,fun _ => rfl⟩
  | mem => exact ⟨.inl rfl,fun e => nomatch e⟩
  | _ => contradiction

theorem Carry.subset (c : Carry t ps) {qs : List Pair} (sub : qs.Sublist ps) :
    Carry t qs := by
  intro hit
  obtain ⟨tmp,rest⟩ := c ((sub.map Prod.fst).subset hit)
  exact ⟨tmp,fun eq _ mem => rest eq _ ((sub.map Prod.snd).subset mem)⟩

theorem Graph.redirect (g : Graph low stop (a::ps) ρ) :
    Carry (temp a.2) (redirected a ps) := by
  intro _
  have dst := g.dst a.2 (.head _)
  refine ⟨dst.spare.1,fun eq x hx => ?_⟩
  rw [redirected,List.map_map] at hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have before := (List.pairwise_cons.mp g.sorted).1 p hp
  have neg := dst.spare.2 eq
  change OnStack p.2 = false
  cases test : OnStack p.2
  · rfl
  rw [before test] at neg
  contradiction

theorem Graph.trace (n : Nat) (len : ps.length = n)
    (g : Graph low stop ps ρ) (carry : Carry t ps) :
    Trace low stop ρ t (.temp ∈ ps.map Prod.fst)
      (expand t (Copies.schedule .temp n ps)) (Copies.run (Copies.schedule .temp n ps) ρ) := by
  induction n generalizing ps ρ t with
  | zero => exact .done
  | succ n ih =>
    cases ps with
    | nil => exact .done
    | cons a ps =>
      rw [Copies.schedule]
      cases find : (a::ps).find? (Copies.sink (a::ps)) with
      | some b =>
        obtain ⟨s,d⟩ := b
        have hit := List.mem_of_find?_eq_some find
        have src := g.src s (List.mem_map_of_mem hit)
        have dst := g.dst d (List.mem_map_of_mem hit)
        have perm := List.perm_cons_erase hit
        have count := Nat.succ.inj (perm.length_eq.symm.trans len)
        simp only [expand,dst.ne,↓reduceIte,Copies.run]
        refine .move ?_ dst src.2 ?_ (ih count (g.pop find) (carry.subset List.erase_sublist))
        · rcases src.1 with h | rfl
          · exact .inl h
          have live := List.mem_map_of_mem (f := Prod.fst) hit
          exact .inr ⟨rfl,live,(carry live).1⟩
        intro next
        have live := (List.erase_sublist.map Prod.fst).subset next
        exact ⟨live,(carry live).1,fun eq => (carry live).2 eq d (List.mem_map_of_mem hit)⟩
      | none =>
        obtain ⟨s,d⟩ := a
        obtain ⟨sub,free⟩ := g.cycle find
        have dst := g.dst d (.head _)
        have head : s ≠ .temp := fun e => free (List.mem_cons.mpr (.inl e.symm))
        have norm := (g.src s (.head _)).1.resolve_right head
        have val := (g.src s (.head _)).2
        have count := Nat.succ.inj len
        dsimp only
        by_cases same : s = d
        · rw [ite_eq_left same]
          have rest : Graph low stop ps ρ :=
            ⟨fun x h => g.src x (.tail _ h),fun x h => g.dst x (.tail _ h),
              (List.nodup_cons.mp g.unique).2,(List.pairwise_cons.mp g.sorted).2⟩
          have tail := ih count rest (carry.subset (List.sublist_cons_self ..))
          have no : .temp ∉ ps.map Prod.fst := fun h => free (.tail _ h)
          simp only [no,free] at tail ⊢
          exact tail
        simp only [same,expand,dst.ne,head,↓reduceIte,Copies.run]
        refine .save dst (g.src d (sub (.head _))).2 ?_
        have size : (redirected (s,d) ps).length = n := by simpa [redirected] using count
        conv => arg 6; arg 1; arg 1; rw [← show use (temp d) s = s by simp [use,head]]
        refine Trace.move (s := s) (.inl norm) dst ?_ (fun _ => ⟨True.intro,dst.spare⟩)
          (ih size (g.cut free) g.redirect)
        rwa [Copies.write,ite_eq_right head]

end LambekX86Proof.Flat.Stitch.Copy
