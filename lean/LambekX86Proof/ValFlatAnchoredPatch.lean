import LambekX86Proof.ValFlatAnchoredStore

/-! Framing a mapped write, including a write into the mapped suffix of
a local whose uninitialized prefix still lies in the guard page. -/
namespace LambekX86Proof.Flat.Stitch
open LambekSpec HeapMap
open X86 X86.User X86.User.Linux RuntimeWP

variable {f : Footprint} {v : V} {cursor top addr off : Nat} {b : AllocBlock}
  {xs : List UInt8} {old : List Byte} {h g : RawHeap} {l : Nat} {m : HeapMap}

theorem KnownBytes.append {us vs}
    (left : KnownBytes f v addr us) (right : KnownBytes f v (addr+us.length) vs) :
    KnownBytes f v addr (us ++ vs) := by
  intro i w get
  by_cases lo : i < us.length
  · rw [List.getElem?_append_left lo] at get
    exact left _ _ get
  rw [List.getElem?_append_right (Nat.le_of_not_gt lo)] at get
  simpa only [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt lo)] using right _ _ get

theorem KnownBytes.stored (read : PointsTo v.kernel.space f v.mem .read addr old)
    (write : PointsTo v.kernel.space f v.mem .write addr old)
    (apart : v.kernel.space.Apart) (len : old.length = xs.length) :
    KnownBytes f {v with mem := v.kernel.space.store v.mem addr (xs.map UInt8.toBitVec)}
      addr (xs.map some) := by
  have data := (read.store (bytes := xs.map UInt8.toBitVec) write apart
    (by rw [List.length_map,len];exact Nat.le_refl _)).left
  intro i w hit
  rw [List.getElem?_map] at hit
  obtain ⟨_,eq,same⟩ := Option.map_eq_some_iff.mp hit
  cases Option.some.inj same
  obtain ⟨_,found,val,perm⟩ := data.byte i _ (by rw [List.getElem?_map,eq]; rfl)
  exact .cons found val perm .nil

theorem PendingStack.patch (s : PendingStack f v cursor top b)
    (read : PointsTo v.kernel.space f v.mem .read (b.baseAddr+off) old)
    (write : PointsTo v.kernel.space f v.mem .write (b.baseAddr+off) old)
    (apart : v.kernel.space.Apart) (len : old.length = xs.length)
    (bound : off + xs.length ≤ b.size) :
    PendingStack f {v with mem := v.kernel.space.store v.mem (b.baseAddr+off) (xs.map UInt8.toBitVec)} cursor top {b with bytes := RawHeap.patch b.bytes off xs} := by
  have pre : (b.bytes.take off).length = off := by rw [List.length_take,s.size]; omega
  refine ⟨s.stack,?_,s.lower,s.upper,?_⟩
  · simp only [RawHeap.patch,List.length_append,pre,List.length_map,List.length_drop,s.size]
    omega
  unfold RawHeap.patch
  refine KnownBytes.append ?_ ?_
  · intro i w hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [pre] at lt
    exact (s.known.take off i w hit).store_outside apart (.inl
      (by rw [List.length_singleton,Nat.add_assoc]; exact Nat.add_le_add_left lt _))
  rw [pre]
  refine KnownBytes.append (KnownBytes.stored read write apart len) ?_
  rw [List.length_map,Nat.add_assoc]
  intro i w hit
  exact (s.known.drop (off+xs.length) i w hit).store_outside apart
    (.inr (by rw [List.length_map,Nat.add_assoc]; exact Nat.le_add_right ..))

private theorem patchPoints {kind : AccessKind} {addr : Nat} {bs ys : List Byte}
    (read : PointsTo v.kernel.space f v.mem kind addr bs)
    (write : PointsTo v.kernel.space f v.mem .write addr bs)
    (apart : v.kernel.space.Apart) (bound : off + ys.length ≤ bs.length) :
    PointsTo v.kernel.space f (v.kernel.space.store v.mem (addr+off) ys) kind addr
      (bs.take off ++ (ys ++ bs.drop (off+ys.length))) := by
  have pre : (bs.take off).length = off := by rw [List.length_take]; omega
  apply PointsTo.append ((read.take off).store_outside apart (.inl (by omega)))
  rw [pre, ← List.drop_drop]
  exact (read.drop off).store (write.drop off) apart (by rw [List.length_drop]; omega)

private theorem patchCell {e : Entry} (r : Cell f v b e) (apart : v.kernel.space.Apart)
    (mutableBlock : b.isStatic = false) (bound : off + xs.length ≤ b.size) :
    Cell f {v with mem := v.kernel.space.store v.mem (b.baseAddr+off) (xs.map UInt8.toBitVec)}
      {b with bytes := RawHeap.patch b.bytes off xs} e := by
  obtain ⟨_, rep, read, write⟩ := r.payload
  have len := r.size
  have fit := rep.length
  have w := write mutableBlock
  refine ⟨?_, ⟨_, (rep.take off).append ((BytesRel.known xs).append (rep.drop (off+xs.length))),
    by simpa only [List.length_map] using patchPoints (off := off) (ys := xs.map UInt8.toBitVec) read w apart (by rw [List.length_map]; omega),
    fun _ => by simpa only [List.length_map] using patchPoints (off := off) (ys := xs.map UInt8.toBitVec) w w apart (by rw [List.length_map]; omega)⟩,
    r.area, r.mapped, r.dynamic, ?_⟩
  · simp only [RawHeap.patch, List.length_append, List.length_take, List.length_drop,
      List.length_map]; omega
  intro a n eq
  obtain ⟨ptr, hp, hdr, low, high⟩ := r.header a n eq
  obtain ⟨left, right⟩ := addressBounds low
  exact ⟨ptr, hp, {hdr with
    addr := hdr.addr.store_outside (start := b.baseAddr+off) apart (.inl (by rw [toBytes8, hp]; omega))
    size := hdr.size.store_outside (start := b.baseAddr+off) apart (.inl (by rw [toBytes8, hp]; omega))}, low, high⟩

namespace PendingHeapRel

theorem covers (r : PendingHeapRel f v cursor top h m) (live : Live h l b) :
    Covers b (m l) b.baseAddr b.size := by
  rcases r.cell l b live with cell | ⟨eq,_⟩
  · exact cell.area
  rw [eq]
  exact fun _ lt => ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩

theorem writeBytes (r : PendingHeapRel f v cursor top h m) (apart : v.kernel.space.Apart)
    (step : h.writeBytes l off xs = some g)
    (room : ∀ a, Live h l a → PendingStack f v cursor top a →
      Scratch f v (a.baseAddr+off) (a.baseAddr+off+xs.length)) :
    ∃ b, Live h l b ∧ (∃ old, List.length old = xs.length ∧
      PointsTo v.kernel.space f v.mem .write (b.baseAddr+off) old) ∧
      PendingHeapRel f {v with mem := v.kernel.space.store v.mem (b.baseAddr+off) (xs.map UInt8.toBitVec)} cursor top g m := by
  unfold RawHeap.writeBytes at step
  split at step
  · contradiction
  rename_i a ha
  split at step
  case isFalse => contradiction
  rename_i ok
  cases step
  have live : Live h l a := ⟨ha, ok.1⟩
  have loc := RawHeap.loc_of_find ha
  have area := r.covers live
  have bound := ok.2.2.1
  let new := {a with bytes := RawHeap.patch a.bytes off xs}
  let t := {h with blocks := RawHeap.replace new h.blocks}
  let y := {v with mem := v.kernel.space.store v.mem (a.baseAddr+off) (xs.map UInt8.toBitVec)}
  have update : (∃ old, List.length old = xs.length ∧
      PointsTo v.kernel.space f v.mem .write (a.baseAddr+off) old) ∧
      (Cell f y new (m l) ∨ (m l = none ∧ PendingStack f y cursor top new)) := by
    rcases r.cell l a live with cell | ⟨eq,s⟩
    · obtain ⟨_,rel,_,write⟩ := cell.payload
      refine ⟨⟨_,?_,((write ok.2.1).drop off).take xs.length⟩,
        .inl (patchCell cell apart ok.2.1 bound)⟩
      rw [List.length_take,List.length_drop,rel.length,cell.size]
      omega
    obtain ⟨bs,len,read,write⟩ := (room a live s).slotBytes xs.length
      (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨⟨bs,len,write⟩,.inr ⟨eq,s.patch read write apart len bound⟩⟩
  refine ⟨a,live,update.1,?_⟩
  have same (k) (ne : k ≠ l) : t.getBlock k = h.getBlock k :=
    RawHeap.find_other (b := new) (fun eq => ne (eq.symm.trans loc)) _
  have here : Live t l new := ⟨RawHeap.find_replace ha new loc, live.2⟩
  have old {k c} (hc : Live t k c) : ∃ d, Live h k d ∧
      ∀ j, holds c (m k) j → holds d (m k) j := by
    by_cases ne : k = l
    · subst k
      cases Option.some.inj (hc.1.symm.trans here.1)
      exact ⟨a, live, fun _ x => x⟩
    exact ⟨c, ⟨(same k ne).symm.trans hc.1, hc.2⟩, fun _ x => x⟩
  constructor
  · intro k c hc
    by_cases ne : k = l
    · subst k
      cases Option.some.inj (hc.1.symm.trans here.1)
      exact update.2
    have hc' : Live h k c := ⟨(same k ne).symm.trans hc.1, hc.2⟩
    have keep {kind addr bytes} (cov : Covers c (m k) addr (List.length bytes))
        (held : PointsTo v.kernel.space f v.mem kind addr bytes) :
        PointsTo y.kernel.space f y.mem kind addr bytes := by
      by_cases empty : bytes = []
      · rw [empty]; exact .nil
      by_cases zero : xs.length = 0
      · have nil := List.length_eq_zero_iff.mp zero
        simp only [y,nil,List.map_nil]
        exact held
      apply held.store_outside apart
      rw [List.length_map]
      have := List.length_pos_iff.mpr empty
      by_cases endLeft : addr + bytes.length ≤ a.baseAddr + off
      · exact .inl endLeft
      right
      apply Classical.byContradiction
      intro overlap
      have hit := cov (a.baseAddr+off-addr) (by omega)
      apply r.disjoint k c hc' l a live ne _ hit
      have eq : addr + (a.baseAddr+off-addr) =
          a.baseAddr + (addr + (a.baseAddr+off-addr) - a.baseAddr) := by omega
      rw [eq]
      exact area _ (by omega)
    rcases r.cell k c hc' with cell | ⟨eq,s⟩
    · exact .inl (cell.move ⟨rfl,rfl,fun _ _ => rfl,keep⟩)
    refine .inr ⟨eq,{s with known := ?_}⟩
    intro i w hit
    apply keep _ (s.known _ _ hit)
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [s.size] at lt
    intro j hj
    have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    rw [zero,Nat.add_zero]
    exact r.covers hc' _ lt
  · intro i u hu j w hw ne pos x z
    obtain ⟨_, hi, left⟩ := old hu
    obtain ⟨_, hj, right⟩ := old hw
    exact r.disjoint _ _ hi _ _ hj ne pos (left _ x) (right _ z)
  · intro k some
    by_cases ne : k = l
    · subst k; exact ⟨_, here⟩
    obtain ⟨_, hd⟩ := r.domain k some
    exact ⟨_, (same k ne).trans hd.1, hd.2⟩

end PendingHeapRel
end LambekX86Proof.Flat.Stitch
