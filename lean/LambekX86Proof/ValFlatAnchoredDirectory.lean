import LambekX86Proof.ValFlatAnchoredStatics

/-! Completeness of the static index after reservation and relocation. -/
namespace LambekX86Proof.Flat.Stitch.Statics
open LambekBackend LambekSpec

def Directory (h : RawHeap) (ids : List Nat) :=
  (h.staticLocs.map Prod.fst).Nodup ∧
  (∀ id l, h.staticLocs.lookup id = some l → id ∈ ids) ∧
  ∀ b ∈ h.blocks, b.isStatic = true ∧ b.isStack = false ∧ b.alive = true ∧
    ∃ id, h.staticLocs.lookup id = some b.loc

variable {h g : RawHeap} {ids : List Nat} {ss : List StaticDecl} {w : WordWidth}
  {pos : Nat} {xs : List AllocBlock} {b c : AllocBlock}

theorem Directory.reserve (prev : Directory h ids) (run : RawHeap.reserve w h pos ss = some g) :
    Directory g ((ss.map StaticDecl.id).reverse ++ ids) := by
  induction ss generalizing h pos ids with
  | nil => cases run; exact prev
  | cons s ss ih =>
    simp only [RawHeap.reserve,bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,check,_,_,rest⟩ := run
    simp [guard] at check
    have none : h.staticLocs.lookup s.id = none := by
      apply List.lookup_eq_none_iff.mpr
      rintro ⟨i,u⟩ mem
      exact bne_iff_ne.mpr (fun e => check.2 u (by rw [e]; exact mem))
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih _ rest
    refine ⟨List.nodup_cons.mpr ⟨?_,prev.1⟩,?_,?_⟩
    · intro hit
      obtain ⟨p,mem,eq⟩ := List.mem_map.mp hit
      exact bne_iff_ne.mp (List.lookup_eq_none_iff.mp none _ mem) eq.symm
    · intro id l lookup
      by_cases eq : id = s.id
      · exact List.mem_cons.mpr (.inl eq)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at lookup
      exact .tail _ (prev.2.1 _ _ lookup)
    intro b mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨rfl,rfl,rfl,s.id,by simp [List.lookup]⟩
    obtain ⟨st,stack,live,id,found⟩ := prev.2.2 b old
    have ne : id ≠ s.id := by rintro rfl; rw [none] at found; contradiction
    exact ⟨st,stack,live,id,by rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]; exact found⟩

private theorem replaced (mem : b ∈ RawHeap.replace c xs) : b = c ∨ b ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [RawHeap.replace] at mem
    split at mem
    · exact (List.mem_cons.mp mem).imp_right (List.Mem.tail _)
    rcases List.mem_cons.mp mem with now|later
    · exact .inr (List.mem_cons.mpr (.inl now))
    exact (ih later).imp_right (List.Mem.tail _)

theorem Directory.install (prev : Directory h ids) (run : RawHeap.install w h ss = some g) :
    Directory g ids := by
  induction ss generalizing h with
  | nil => cases run; exact prev
  | cons s ss ih =>
    simp only [RawHeap.install,bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,_,_,get,_,_,rest⟩ := run
    refine ih ?_ rest
    refine ⟨prev.1,prev.2.1,?_⟩
    intro b mem
    rcases replaced mem with rfl|old
    · have was := prev.2.2 _ (BlockIndex.member get)
      exact was
    exact prev.2.2 _ old

theorem directory {p : Prog} {code} (run : RawHeap.initStaticHeap p code pos = some h) :
    Directory h (p.statics.map StaticDecl.id).reverse := by
  obtain ⟨_,reserve,install⟩ := (parts run).1
  have empty : Directory {codeAddrs := code} [] :=
    ⟨List.nodup_nil,by simp,by simp⟩
  simpa only [List.append_nil] using (empty.reserve reserve).install install

abbrev okBlocks (w : WordWidth) (n : Nat) (bs : List AllocBlock) :=
  RawHeap.wellFormed w {blocks := bs, nextLoc := n}

theorem shape {n} (ok : okBlocks w n xs = true) :
    (xs.map AllocBlock.loc).Nodup ∧
    (∀ b ∈ xs, b.loc < n ∧ b.bytes.length = b.size) ∧
    ∀ b ∈ xs, ∀ c ∈ xs, b.loc ≠ c.loc → b.alive = true → c.alive = true →
      b.baseAddr+b.size ≤ c.baseAddr ∨ c.baseAddr+c.size ≤ b.baseAddr := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have eq : okBlocks w n (b::xs) =
        (b.loc < n && b.bytes.length == b.size && b.align > 0 &&
        0 < b.baseAddr && b.baseAddr % b.align == 0 && b.baseAddr + b.size < w.maxAddr &&
        (!b.isStatic || (b.alive && !b.isStack)) &&
        (xs.all fun a => a.loc != b.loc && (!a.alive || !b.alive ||
          a.baseAddr + a.size ≤ b.baseAddr || b.baseAddr + b.size ≤ a.baseAddr)) &&
        okBlocks w n xs) := rfl
    rw [eq] at ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨lt,len⟩,_⟩,_⟩,_⟩,_⟩,_⟩,each⟩,tail⟩ := ok
    obtain ⟨nd,valid,sep⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
    · intro hit
      obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
      exact (each _ mem).1 eq
    · intro a mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact ⟨lt,len⟩
      exact valid a old
    intro x left y right ne live alive
    rcases List.mem_cons.mp left with rfl|old <;> rcases List.mem_cons.mp right with rfl|prev
    · exact (ne rfl).elim
    · have h := (each _ prev).2
      simp [live,alive] at h
      exact h.symm
    · have h := (each _ old).2
      simpa [live,alive] using h
    exact sep _ old _ prev ne live alive

end LambekX86Proof.Flat.Stitch.Statics
