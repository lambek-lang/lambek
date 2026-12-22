import LambekX86Proof.ValFlatAnchoredImage

/-! Initial static blocks lie wholly below the BSS. This bound is valid
even for the initial allocation cursor of an empty static heap. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {fn : MSSAFunc} {v : V}

namespace Statics

theorem roStart (r : Run view l m) : l.roAddr ≤ view.bssVaddr := by
  cases statics : m.statics with
  | cons s ss =>
    have mem : s ∈ m.statics := statics.symm ▸ List.mem_cons_self
    obtain ⟨init,link,ro⟩ := checkFlatX86_data r.valid r.layout
    have size := (shape (parts init).2.1).2.1
    obtain ⟨i,b,pre,bs,post,find,get,_,rel,eq⟩ := data link
      (fun _ _ h => (size _ (BlockIndex.member h)).2) _ mem
    have pos := nonzero (parts init).2.2 mem ((linkFacts r.layout).1 _ mem) find get
    have nz : 0 < l.roBytes.length := by
      rw [eq,List.length_append,List.length_append,rel.length,(size _ (BlockIndex.member get)).2]
      omega
    have range : view.roRange = some (l.roOff,l.roAddr,l.roBytes) := by
      rw [ro]; simp [FlatLayout.roRange,List.ne_nil_of_length_pos nz]
    exact Nat.le_trans (Nat.le_add_right ..) (r.image.parsed.data _ _ _ range).2.2.2.2.2.2
  | nil =>
    obtain ⟨_,_,_,_,run⟩ := flatLayout_lower r.layout
    simp only [link,Option.ite_none_right_eq_some,Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at run
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := run
    simp only [statics,List.foldl_nil,align,NativeLower.alignUp]
    have := r.image.parsed.afterText
    have := r.image.parsed.aligned
    unfold pageBytes at this
    have hv := r.image.parsed.base
    split at hv <;> omega

theorem state (main : r.Main fn t) :
    t.heap.wellFormed .w64 = true ∧ Directory t.heap (m.statics.map StaticDecl.id).reverse ∧
    t.nextAddr = RawMachine.highWater t.heap (r.base+l.roAddr) ∧
    t.caps = (fun _ => false) ∧ t.joins = .empty ∧ t.loopTarget = none := by
  obtain ⟨_,init⟩ := main.init
  simp only [initMSSAStateWith,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
  obtain ⟨_,_,_,_,_,heap,_,_,rfl⟩ := init
  exact ⟨(parts heap).2.1,directory heap,rfl,rfl,rfl,rfl⟩

theorem before (main : r.Main fn t) {i b} (get : t.heap.getBlock i = some b) :
    b.baseAddr + b.size ≤ r.base + view.bssVaddr := by
  obtain ⟨_,_,_,id,find⟩ := (state main).2.1.2.2 _ (BlockIndex.member get)
  rw [RawHeap.loc_of_find get] at find
  obtain ⟨_,_,_,_,_,_,range,live,_,addr,endp,_⟩ := (loaded main).statics _ _ find
  cases Option.some.inj (live.1.symm.trans get)
  have := (r.image.parsed.data _ _ _ range).2.2.2.2.2.2
  rw [addr,Nat.add_assoc,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left endp _) this) _

theorem indexed (main : r.Main fn t) : BlockIndex t.heap := by
  obtain ⟨keys,all,_⟩ := shape (state main).1
  refine ⟨keys,fun _ h => (all _ h).1,?_⟩
  intro b mem
  have bound := before main (BlockIndex.indexedOf (h := t.heap) keys b mem)
  exact Nat.le_trans bound (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_lt r.image.bssLow))

theorem cursor (main : r.Main fn t) : t.nextAddr ≤ 2^47 := by
  rw [(state main).2.2.1]
  apply (indexed main).highWater
  have := roStart r
  have := r.image.bssLow
  omega

theorem initialHeap (main : r.Main fn t)
    (read : ∀ file addr bs, view.roRange = some (file,addr,bs) →
      PointsTo v.kernel.space r.fp v.mem .read (r.base + addr) bs) :
    HeapRel r.fp v t.heap (fun _ => none) := by
  obtain ⟨wf,dir,_⟩ := state main
  obtain ⟨_,valid,disjoint⟩ := shape wf
  refine ⟨?_,?_,fun _ ne => (ne rfl).elim⟩
  · intro i b live
    have mem := BlockIndex.member live.1
    obtain ⟨st,stack,_,id,found⟩ := dir.2.2 _ mem
    rw [RawHeap.loc_of_find live.1] at found
    obtain ⟨_,n,file,addr,bs,_,range,h,_,atBase,_,rel⟩ := (loaded main).statics _ _ found
    cases Option.some.inj (h.1.symm.trans live.1)
    have held := ((read file addr bs range).drop n).take b.size
    rw [← atBase] at held
    have len := (valid b mem).2
    refine ⟨len,⟨_,rel,held,fun static => by rw [st] at static; contradiction⟩,
      ?_,?_,by simp [st],by simp⟩
    · intro k lt
      exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩
    intro j hit
    change b.baseAddr ≤ j ∧ j < b.baseAddr + b.size at hit
    have eq : b.baseAddr + (j-b.baseAddr) = j := Nat.add_sub_of_le hit.1
    have valid : j-b.baseAddr < ((bs.drop n).take b.size).length := by
      rw [rel.length,len]
      exact Nat.lt_of_add_lt_add_left (by rw [eq]; exact hit.2)
    have pt := held.drop (j-b.baseAddr)
    rw [eq] at pt
    cases e : ((bs.drop n).take b.size).drop (j-b.baseAddr) with
    | nil =>
      have := congrArg List.length e
      rw [List.length_drop,List.length_nil] at this
      omega
    | cons x xs =>
      rw [e] at pt
      obtain ⟨_,h,_⟩ := pt.head
      obtain ⟨_,hit,_⟩ := lookupPage (v := v) h
      exact Option.ne_none_iff_exists'.mpr ⟨_,hit⟩
  intro i b live j c other ne p left right
  have diff : b.loc ≠ c.loc := by rw [RawHeap.loc_of_find live.1,RawHeap.loc_of_find other.1]; exact ne
  have := disjoint b (BlockIndex.member live.1) c (BlockIndex.member other.1) diff live.2 other.2
  change b.baseAddr ≤ p ∧ p < b.baseAddr + b.size at left
  change c.baseAddr ≤ p ∧ p < c.baseAddr + c.size at right
  exact this.elim (fun le => (Nat.not_lt.mpr (Nat.le_trans le right.1)) left.2)
    (fun le => (Nat.not_lt.mpr (Nat.le_trans le left.1)) right.2)

end Statics
end LambekX86Proof.Flat.Stitch
