import LambekX86Proof.ValFlatAnchoredLocalFree
import LambekX86Proof.ValFlatAnchoredEmit

namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {s : MSSAState}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {v y : V} {fp : Footprint}
  {sp cursor first top e : Nat} {map : HeapMap} {h : RawHeap} {ptr : U64}

theorem Statics.positive (main : r.Main fn s) {i b} (get : s.heap.getBlock i = some b) :
    0 < b.size := by
  have dir := (state main).2.1
  obtain ⟨_,_,_,id,find⟩ := dir.2.2 _ (BlockIndex.member get)
  obtain ⟨decl,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (dir.2.1 _ _ find))
  rw [RawHeap.loc_of_find get] at find
  have ok := (linkFacts r.layout).1 _ mem
  obtain ⟨_,init⟩ := main.init
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
  obtain ⟨_,_,_,_,_,heap,_,_,rfl⟩ := init
  exact nonzero (parts heap).2.2 mem ok find get

theorem Partition.initial (main : r.Main fn s) (below : ImageBelow (r.base+view.bssVaddr+32) v) :
    Partition s.heap (fun _ => none) sp top v := by
  intro i b live
  have stack := ((Statics.state main).2.1.2.2 _ (BlockIndex.member live.1)).2.1
  rw [stack,ite_eq_right (by decide : false ≠ true)]
  refine ⟨Statics.positive main live.1,fun j held => .inl ?_⟩
  have bound := Statics.before main live.1
  have := below.before
  change b.baseAddr ≤ j ∧ j < b.baseAddr+b.size at held
  exact Nat.lt_of_lt_of_le held.2 (Nat.le_trans bound (by omega))

theorem Partition.rebase (part : Partition h map sp top v)
    (heap : PendingHeapRel fp v cursor top h map) :
    PendingHeapRel fp v sp top h map := by
  refine ⟨?_,heap.disjoint,heap.domain⟩
  intro i b live
  rcases heap.cell i b live with ok|⟨eq,stack⟩
  · exact .inl ok
  have pos := part i b live
  rw [ite_eq_left stack.stack] at pos
  exact .inr ⟨eq,{stack with lower := pos.2.1}⟩

theorem Partition.full (part : Partition h map sp top v)
    (heap : PendingHeapRel fp v cursor top h map) (pages : StackPages fp v first top)
    (low : v.kernel.stack.low * pageBytes ≤ sp) : HeapRel fp v h map :=
  (part.rebase heap).mapped fun j lo => pages.mapped j (Nat.le_trans low lo)

theorem Partition.empty (part : Partition h map sp top v)
    (pages : StackPages fp v first top) (low : v.kernel.stack.low * pageBytes ≤ sp) :
    ∀ i b, Live h i b → b.size = 0 → v.kernel.pages.get (b.baseAddr / pageBytes) ≠ none := by
  intro i b live zero
  have old := part i b live
  split at old
  · obtain ⟨_,lo,hi⟩ := old
    obtain ⟨_,rd,_⟩ := pages.mapped b.baseAddr (Nat.le_trans low lo) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by apply Nat.lt_of_lt_of_le (by decide : 0 < 1); exact Nat.le_max_left ..)) hi)
    obtain ⟨_,found,_⟩ := rd.head
    obtain ⟨_,get,_⟩ := lookupPage (v := v) found
    rw [get]; simp
  exact (Nat.ne_of_gt old.1 zero).elim

theorem Output.Writes.sweep (writes : Output.Writes fp first ptr v y) : Sweep v y := by
  induction writes with
  | refl => exact .refl _
  | grow _ step ih => exact ih.trans (.grow step)
  | put _ _ _ _ _ ih => exact ih

namespace Output.Sent
variable (io : Sent fp v y)
include io

theorem sweep : Sweep v y := by
  intro j lt held
  rw [io.stack,io.pages]
  exact ⟨lt,held⟩

theorem belowImage (old : ImageBelow e v) : ImageBelow e y := by
  constructor
  · rw [io.stack]; exact old.before
  rw [io.pages]; exact old.mapped

theorem stackPages (old : StackPages fp v first top) : StackPages fp y first top := by
  refine ⟨old.low,?_,io.apart old.apart,io.reserve _ old.reserve,io.pending.trans old.empty⟩
  rw [io.stack]
  intro j lo hi
  have same := old.mapped.changeMem y.mem
  unfold Scratch at same
  obtain ⟨b,read,write⟩ := same j lo hi
  exact ⟨b,by rw [io.space]; exact read,by rw [io.space]; exact write⟩

theorem fullHeap (same : y.mem = v.mem) (old : HeapRel fp v h map) : HeapRel fp y h map := by
  apply old.move
  intro i b live
  refine ⟨io.limits,io.vdso,fun _ _ => by rw [io.pages],?_⟩
  intro kind addr bs _ held
  rw [io.space,same]
  exact held

end Output.Sent
end LambekX86Proof.Flat.Stitch
