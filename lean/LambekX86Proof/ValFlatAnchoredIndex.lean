import LambekX86Proof.ValFlatAnchoredPlace
import LambekX86Proof.ValFlatAnchoredAccess

/-! Block identities persist after free. A pointer that survives in a
register therefore continues to denote exactly the same bits. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec

structure BlockIndex (h : RawHeap) : Prop where
  keys : (h.blocks.map AllocBlock.loc).Nodup
  next : ∀ b ∈ h.blocks, b.loc < h.nextLoc
  low : ∀ b ∈ h.blocks, b.baseAddr + b.size ≤ 2^47

namespace BlockIndex
variable {h g : RawHeap} {l addr n a off : Nat} {b : AllocBlock} {st : Bool}
  {xs : List AllocBlock} {bs : List UInt8}

theorem member (hit : RawHeap.findBlock l xs = some b) : b ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    rw [RawHeap.findBlock] at hit
    split at hit
    · cases hit; exact .head _
    exact .tail _ (ih hit)

theorem fresh (idx : BlockIndex h) : h.getBlock h.nextLoc = none := by
  cases eq : h.getBlock h.nextLoc with
  | none => rfl
  | some c =>
    have := idx.next _ (member eq)
    rw [RawHeap.loc_of_find eq] at this
    exact (Nat.lt_irrefl _ this).elim

theorem indexedOf (nd : (h.blocks.map AllocBlock.loc).Nodup) : Mem.Indexed h := by
  unfold Mem.Indexed RawHeap.getBlock
  generalize h.blocks = ys at nd ⊢
  induction ys with
  | nil => simp
  | cons x ys ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    intro b mem
    rw [RawHeap.findBlock]
    rcases List.mem_cons.mp mem with now|later
    · subst b; exact ite_eq_left rfl
    have ne : x.loc ≠ b.loc := fun eq => miss (List.mem_map.mpr ⟨b,later,eq.symm⟩)
    rw [ite_eq_right ne]
    exact ih tail _ later

theorem indexed (idx : BlockIndex h) : Mem.Indexed h := indexedOf idx.keys

theorem highWater (idx : BlockIndex h) (le : addr ≤ 2^47) :
    RawMachine.highWater h addr ≤ 2^47 := by
  have bound := idx.low
  unfold RawMachine.highWater
  generalize h.blocks = ys at bound ⊢
  induction ys generalizing addr with
  | nil => exact le
  | cons x ys ih =>
    exact ih (Nat.max_le.mpr ⟨le,bound x (.head _)⟩) (fun _ mem => bound _ (.tail _ mem))

theorem alloc (idx : BlockIndex h) (step : h.allocBlock .w64 addr n a st = some (l,g))
    (small : addr+n ≤ 2^47) : BlockIndex g := by
  unfold RawHeap.allocBlock at step
  split at step <;> try contradiction
  cases step
  constructor
  · refine List.nodup_cons.mpr ⟨?_,idx.keys⟩
    intro hit
    obtain ⟨b,mem,eq⟩ := List.mem_map.mp hit
    exact Nat.ne_of_lt (idx.next b mem) eq
  · intro b mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (idx.next _ old)
  · intro b mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact small
    exact idx.low _ old

private theorem keysReplace (xs : List AllocBlock) (c : AllocBlock) :
    (RawHeap.replace c xs).map AllocBlock.loc = xs.map AllocBlock.loc := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [RawHeap.replace]
    split
    · rename_i eq; simp [eq]
    simp only [List.map_cons,ih]

private theorem replaceMem (mem : b ∈ RawHeap.replace c xs) : b = c ∨ b ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [RawHeap.replace] at mem
    split at mem
    · exact (List.mem_cons.mp mem).imp_right (List.Mem.tail _)
    rcases List.mem_cons.mp mem with now|later
    · exact .inr (List.mem_cons.mpr (.inl now))
    exact (ih later).imp_right (List.Mem.tail _)

theorem replace (idx : BlockIndex h) (get : h.getBlock l = some b) {c : AllocBlock}
    (loc : c.loc = b.loc) (size : c.size = b.size) (base : c.baseAddr = b.baseAddr) :
    BlockIndex {h with blocks := RawHeap.replace c h.blocks} := by
  have mem := member get
  refine ⟨(keysReplace _ _).symm ▸ idx.keys,?_,?_⟩
  · intro z hit
    rcases replaceMem hit with rfl|old
    · rw [loc]; exact idx.next _ mem
    exact idx.next _ old
  · intro z hit
    rcases replaceMem hit with rfl|old
    · rw [base,size]; exact idx.low _ mem
    exact idx.low _ old

theorem write (idx : BlockIndex h) (step : h.writeBytes l off bs = some g) : BlockIndex g := by
  unfold RawHeap.writeBytes at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  cases step
  exact idx.replace get rfl rfl rfl

theorem free (idx : BlockIndex h) (step : h.freeBlock l = some g) : BlockIndex g := by
  unfold RawHeap.freeBlock at step
  split at step <;> try contradiction
  rename_i b get
  split at step <;> try contradiction
  cases step
  exact idx.replace get rfl rfl rfl

theorem loadLow {s : MSSACore} {w : IntWidth} {x y : UInt64}
    (idx : BlockIndex s.heap) (ok : s.load w x = some y) :
    x.toNat + (width w).bytes ≤ 2^47 := by
  obtain ⟨val,ptr,more⟩ := Option.bind_eq_some_iff.mp ok
  cases val <;> try contradiction
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp more
  unfold RawHeap.readBytes at read
  split at read <;> try contradiction
  rename_i b get
  split at read <;> try contradiction
  rename_i allowed
  rw [← Mem.resolved idx.indexed ptr ⟨get,allowed.1⟩,Nat.add_assoc,
    show (width w).bytes = w.byteWidth by cases w <;> rfl]
  exact Nat.le_trans (Nat.add_le_add_left allowed.2.1 _) (idx.low b (member get))

theorem storeLow {w : IntWidth} {x y : UInt64}
    (idx : BlockIndex h) (ptr : resolvePtr h x = some (.ptr l off))
    (ok : h.writeBytes l off (encodeWidth w y) = some g) :
    x.toNat + (width w).bytes ≤ 2^47 := by
  unfold RawHeap.writeBytes at ok
  split at ok <;> try contradiction
  rename_i b get
  split at ok <;> try contradiction
  rename_i allowed
  have bound := allowed.2.2.1
  rw [encodeWidth_length] at bound
  rw [← Mem.resolved idx.indexed ptr ⟨get,allowed.1⟩,Nat.add_assoc,
    show (width w).bytes = w.byteWidth by cases w <;> rfl]
  exact Nat.le_trans (Nat.add_le_add_left bound _) (idx.low b (member get))

end BlockIndex
end LambekX86Proof.Flat.Stitch
