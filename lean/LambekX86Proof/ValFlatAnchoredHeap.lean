import LambekX86Proof.ValFlatAnchoredScript

/-! A stack address can be computed before its first touch. Only bytes
that carry information require physical storage at this point. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec HeapMap
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault

def KnownBytes (f : Footprint) (v : V) (addr : Nat) (xs : List (Option UInt8)) : Prop :=
  ∀ i w, xs[i]? = some (some w) →
    PointsTo v.kernel.space f v.mem .read (addr+i) [w.toBitVec]

structure PendingStack (f : Footprint) (v : V) (cursor top : Nat) (b : AllocBlock) : Prop where
  stack : b.isStack = true
  size : b.bytes.length = b.size
  lower : cursor ≤ b.baseAddr
  upper : b.baseAddr + b.size ≤ top
  known : KnownBytes f v b.baseAddr b.bytes

structure PendingHeapRel (f : Footprint) (v : V) (cursor top : Nat)
    (h : RawHeap) (m : HeapMap) : Prop where
  cell : ∀ l b, Live h l b → Cell f v b (m l) ∨ (m l = none ∧ PendingStack f v cursor top b)
  disjoint : ∀ l b, Live h l b → ∀ k c, Live h k c → l ≠ k →
    ∀ j, holds b (m l) j → ¬ holds c (m k) j
  domain : ∀ l, m l ≠ none → ∃ b, Live h l b

variable {f : Footprint} {v y : V} {addr cursor top first page : Nat}
  {xs : List (Option UInt8)} {bs : List Byte} {b : AllocBlock} {h : RawHeap} {m : HeapMap}

namespace KnownBytes

theorem fresh (n : Nat) : KnownBytes f v addr (List.replicate n none) := by
  intro i w get
  simp [List.getElem?_replicate] at get

theorem tail {x} (known : KnownBytes f v addr (x :: xs)) : KnownBytes f v (addr+1) xs := by
  intro i w get
  rw [Nat.add_right_comm]
  exact known (i+1) w get

theorem drop (known : KnownBytes f v addr xs) (n : Nat) :
    KnownBytes f v (addr+n) (xs.drop n) := by
  intro i w get
  rw [List.getElem?_drop] at get
  rw [Nat.add_assoc]
  exact known _ w get

theorem take (known : KnownBytes f v addr xs) (n : Nat) :
    KnownBytes f v addr (xs.take n) := by
  intro i w get
  rw [List.getElem?_take] at get
  split at get
  · exact known _ _ get
  contradiction

theorem collect {ws : List UInt8} (known : KnownBytes f v addr xs)
    (ok : RawHeap.collect xs = some ws) :
    PointsTo v.kernel.space f v.mem .read addr (ws.map UInt8.toBitVec) := by
  induction xs generalizing addr ws with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    cases x with
    | none => contradiction
    | some w =>
      obtain ⟨ys,rest,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact (known 0 w rfl).append (ih known.tail rest)

theorem realize (known : KnownBytes f v addr xs) (size : bs.length = xs.length)
    (read : PointsTo v.kernel.space f v.mem .read addr bs) : BytesRel xs bs := by
  induction xs generalizing addr bs with
  | nil => cases List.length_eq_zero_iff.mp size; exact .nil
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons z zs =>
      refine .cons ?_ (ih known.tail (Nat.succ.inj size) (read.drop 1))
      rintro w rfl
      obtain ⟨_,u,p,_⟩ := read.head
      obtain ⟨_,q,e,_⟩ := (known 0 w rfl).head
      cases AddressSpace.address_unique u q
      exact p.symm.trans e

end KnownBytes

theorem PendingStack.realize (s : PendingStack f v cursor top b)
    (room : Scratch f v cursor top) : Cell f v b none := by
  obtain ⟨bs,len,read,write⟩ := room.slotBytes b.size s.lower s.upper
  refine ⟨s.size,⟨bs,s.known.realize (len.trans s.size.symm) read,read,fun _ => write⟩,
    fun k hk => ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩,?_,by simp [s.stack],by simp⟩
  intro j hit
  change b.baseAddr ≤ j ∧ j < b.baseAddr + b.size at hit
  obtain ⟨_,r,_⟩ := room j (Nat.le_trans s.lower hit.1) (Nat.lt_of_lt_of_le hit.2 s.upper)
  obtain ⟨_,found,_⟩ := r.head
  obtain ⟨_,eq,_⟩ := lookupPage (v := v) found
  exact Option.ne_none_iff_exists'.mpr ⟨_,eq⟩

namespace PendingHeapRel

theorem ofHeap (r : HeapRel f v h m) : PendingHeapRel f v cursor top h m :=
  ⟨fun l a live => .inl (r.cell l a live),r.disjoint,r.domain⟩

theorem mapped (r : PendingHeapRel f v cursor top h m) (room : Scratch f v cursor top) :
    HeapRel f v h m := by
  refine ⟨?_,r.disjoint,r.domain⟩
  intro l a live
  rcases r.cell l a live with cell | ⟨eq,s⟩
  · exact cell
  rw [eq]
  exact s.realize room

theorem readBytes {l off n : Nat} {ws : List UInt8}
    (r : PendingHeapRel f v cursor top h m) (rd : h.readBytes l off n = some ws) :
    ∃ a, Live h l a ∧ PointsTo v.kernel.space f v.mem .read (a.baseAddr+off)
      (ws.map UInt8.toBitVec) := by
  unfold RawHeap.readBytes at rd
  split at rd
  · contradiction
  rename_i a ha
  split at rd
  · rename_i ok
    refine ⟨a,⟨ha,ok.1⟩,?_⟩
    rcases r.cell l a ⟨ha,ok.1⟩ with cell | ⟨_,s⟩
    · obtain ⟨_,rel,read,_⟩ := cell.payload
      exact ((rel.drop off).take n).collect rd ▸ (read.drop off).take n
    exact ((s.known.drop off).take n).collect rd
  contradiction

theorem grow (r : PendingHeapRel f v cursor top h m)
    (growth : Growth f v y first page) : PendingHeapRel f y cursor top h m := by
  refine ⟨?_,r.disjoint,r.domain⟩
  intro l a live
  rcases r.cell l a live with cell | ⟨eq,s⟩
  · refine .inl (cell.move ⟨?_,?_,fun j hj => growth.keepPage (cell.mapped j hj),
      fun _ => growth.keep⟩)
    · rw [growth.result]
      simp only [extendStack,growth.may,Bool.not_true,Bool.false_eq_true,ite_false]
      rfl
    · rw [growth.result]
  exact .inr ⟨eq,{s with known := fun i w get => growth.keep (s.known i w get)}⟩

theorem touched (r : PendingHeapRel f v cursor top h m)
    (reserve : Reservation f v first top cursor) (growth : Growth f v y first page) :
    HeapRel f y h m := by
  apply (r.grow growth).mapped
  have bound : v.kernel.stack.low * pageBytes ≤ cursor + pageBytes := by
    rcases reserve.state with ok | wait
    · exact Nat.le_trans ok.1 (Nat.le_add_right ..)
    exact wait.near
  have low : y.kernel.stack.low * pageBytes ≤ cursor := by
    rw [growth.same.2.2.2]
    apply Nat.le_of_add_le_add_right
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ growth.below) bound
  exact fun j lo => (reserve.pages.grow growth).mapped j (Nat.le_trans low lo)

end PendingHeapRel
end LambekX86Proof.Flat.Stitch
