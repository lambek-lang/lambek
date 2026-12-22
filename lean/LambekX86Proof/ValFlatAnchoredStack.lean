import LambekX86Proof.ValFlatAnchoredHeap
import LambekX86Proof.ValFlatPreserveAccess
import LambekX86Proof.ValFlatTemplatesMemStack

/-! Local lifetimes and private stack stores before the first page fault. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec HeapMap
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {fp : Footprint} {v y : V} {cursor top loc n al addr first : Nat}
  {heap g : RawHeap} {m : HeapMap} {p word : U64}

namespace PendingHeapRel

theorem push (rel : PendingHeapRel fp v cursor top heap m)
    (step : heap.allocBlock .w64 addr n al true = some (loc,g))
    (lower : cursor ≤ addr) (upper : addr+n ≤ top)
    (sep : ∀ l b, Live heap l b → ∀ j, holds b (m l) j → j < addr ∨ addr+n ≤ j) :
    PendingHeapRel fp v cursor top g m := by
  obtain ⟨fresh,rfl,_,new⟩ := RawHeap.alloc_fresh step
  have absent : m heap.nextLoc = none := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,live⟩ := rel.domain _ ne
    cases fresh.symm.trans live.1
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  let b : AllocBlock := ⟨heap.nextLoc,addr,n,al,List.replicate n none,false,true,true⟩
  let t := {heap with blocks := b::heap.blocks, nextLoc := heap.nextLoc+1}
  have same (l) (ne : l ≠ heap.nextLoc) : t.getBlock l = heap.getBlock l := by
    change RawHeap.findBlock l (b::heap.blocks) = _
    rw [RawHeap.findBlock,ite_eq_right (show b.loc ≠ l from Ne.symm ne)]
    rfl
  have old {l c} (hc : Live t l c) (ne : l ≠ heap.nextLoc) : Live heap l c :=
    ⟨(same _ ne).symm.trans hc.1,hc.2⟩
  have here {c} (hc : Live t heap.nextLoc c) : c = b := Option.some.inj (hc.1.symm.trans new)
  have apart {l c j} (hc : Live heap l c) (hit : holds c (m l) j) :
      ¬ holds b (m heap.nextLoc) j := by
    rw [absent]
    change ¬ (addr ≤ j ∧ j < addr+n)
    have := sep l c hc j hit
    omega
  change PendingHeapRel fp v cursor top t m
  constructor
  · intro l c hc
    by_cases ne : l = heap.nextLoc
    · subst l
      rw [here hc]
      exact .inr ⟨absent,rfl,List.length_replicate,lower,upper,KnownBytes.fresh n⟩
    exact rel.cell l c (old hc ne)
  · intro l c hc k z hz ne j x y
    by_cases eq : l = heap.nextLoc
    · subst l; rw [here hc] at x; exact apart (old hz (Ne.symm ne)) y x
    by_cases eq' : k = heap.nextLoc
    · subst k; rw [here hz] at y; exact apart (old hc eq) x y
    exact rel.disjoint l c (old hc eq) k z (old hz eq') ne j x y
  · intro l hn
    obtain ⟨c,hc⟩ := rel.domain l hn
    exact ⟨c,(same l (fun eq => hn (eq ▸ absent))).trans hc.1,hc.2⟩

theorem pop (rel : PendingHeapRel fp v cursor top heap m)
    (step : heap.freeBlock loc = some g) (stack : ∀ b, Live heap loc b → b.isStack = true) :
    PendingHeapRel fp v cursor top g m ∧ ∀ l b, Live heap l b → l ≠ loc → Live g l b := by
  have absent : m loc = none := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨b,hb⟩ := rel.domain loc ne
    have dyn := ((rel.cell loc b hb).resolve_right (fun h => ne h.1)).dynamic
    simp [stack b hb,ne] at dyn
  unfold RawHeap.freeBlock at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  cases step
  let dead := {b with alive := false}
  let t := {heap with blocks := RawHeap.replace dead heap.blocks}
  have idEq := RawHeap.loc_of_find get
  have same (k) (ne : k ≠ loc) : t.getBlock k = heap.getBlock k :=
    RawHeap.find_other (b := dead) (fun eq => ne (eq.symm.trans idEq)) _
  have old {k c} (hc : Live t k c) : Live heap k c := by
    have ne : k ≠ loc := by
      intro eq
      subst k
      have eq := Option.some.inj (hc.1.symm.trans (RawHeap.find_replace get dead idEq))
      exact Bool.false_ne_true (eq ▸ hc.2 : dead.alive = true)
    exact ⟨(same _ ne).symm.trans hc.1,hc.2⟩
  refine ⟨⟨fun _ _ hc => rel.cell _ _ (old hc),
    fun _ _ hc _ _ hd => rel.disjoint _ _ (old hc) _ _ (old hd),?_⟩,
    fun k _ hc ne => ⟨(same k ne).trans hc.1,hc.2⟩⟩
  intro k hk
  obtain ⟨c,hc⟩ := rel.domain k hk
  exact ⟨c,(same k (fun eq => hk (eq ▸ absent))).trans hc.1,hc.2⟩

theorem scratch (rel : PendingHeapRel fp v cursor top heap m) (apart : v.kernel.space.Apart)
    {bs : List Byte}
    (sep : ∀ l b, Live heap l b → ∀ j, holds b (m l) j → j < addr ∨ addr+bs.length ≤ j) :
    PendingHeapRel fp {v with mem := v.kernel.space.store v.mem addr bs} cursor top heap m := by
  refine ⟨?_,rel.disjoint,rel.domain⟩
  intro l b live
  have frame {kind start old} (cov : Covers b (m l) start (List.length old))
      (held : PointsTo v.kernel.space fp v.mem kind start old) :
      PointsTo v.kernel.space fp (v.kernel.space.store v.mem addr bs) kind start old := by
    by_cases empty : old = []
    · rw [empty]; exact .nil
    by_cases zero : bs = []
    · subst bs; exact held
    have := List.length_pos_iff.mpr zero
    have := List.length_pos_iff.mpr empty
    apply held.store_outside apart
    by_cases left : start + old.length ≤ addr
    · exact .inl left
    have bound := sep l b live _ (cov (addr-start) (by omega))
    omega
  rcases rel.cell l b live with cell | ⟨eq,s⟩
  · exact .inl (cell.move ⟨rfl,rfl,fun _ _ => rfl,frame⟩)
  refine .inr ⟨eq,{s with known := ?_}⟩
  intro i w get
  apply frame _ (s.known i w get)
  have bound := List.getElem?_eq_some_iff.mp get
  rw [eq]
  intro j hj
  change j < 1 at hj
  have lt := bound.choose
  rw [s.size] at lt
  change b.baseAddr ≤ b.baseAddr+i+j ∧ b.baseAddr+i+j < b.baseAddr+b.size
  have zero : j = 0 := by omega
  rw [zero,Nat.add_zero]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩

end PendingHeapRel

theorem StackWrite.pending (write : StackWrite fp v y first top cursor p word)
    (rel : PendingHeapRel fp v cursor top heap m)
    (sep : ∀ l b, Live heap l b → ∀ j, holds b (m l) j → j < p.toNat ∨ p.toNat+8 ≤ j) :
    PendingHeapRel fp y cursor top heap m := by
  obtain ⟨z,path,rfl⟩ := write.path
  have mid := path.elim (fun eq => eq.symm ▸ rel : z = v → PendingHeapRel fp z cursor top heap m)
    rel.grow
  apply mid.scratch write.reservation.pages.apart
  rw [toBytes8]
  exact sep

theorem StackWrite.guard (write : StackWrite fp v y first top cursor p word)
    (guarded : StackGuard v) (ready : HeapReady v) : StackGuard y := by
  obtain ⟨z,path,rfl⟩ := write.path
  rcases path with rfl | grew
  · exact guarded.store _ _
  exact (guarded.grow ready grew).store _ _

end LambekX86Proof.Flat.Stitch
