import LambekBackend.Native.MSSASem
import LambekX86Proof.RuntimeAlloc
import LambekX86Proof.RuntimeIo

namespace LambekX86Proof
open X86 X86.User X86.User.Linux LambekSpec LambekBackend RuntimeWP

/-- Only live dynamic locations have entries. The kernel may retain
additional mappings, including every refused release. -/
abbrev HeapMap := LambekSpec.Loc → Option (U64 × U64)

def ValRel (h : RawHeap) (x : RawVal) (word : U64) : Prop :=
  (mssaBits h x).map UInt64.toBitVec = some word

/-- Unknown bytes need storage, but have no prescribed value. -/
inductive BytesRel : List (Option UInt8) → List Byte → Prop
  | nil : BytesRel [] []
  | cons {x y xs ys} (ok : ∀ b, x = some b → y = b.toBitVec)
      (rest : BytesRel xs ys) : BytesRel (x::xs) (y::ys)

namespace BytesRel
variable {xs zs : List (Option UInt8)} {ys ws : List Byte}

theorem length (r : BytesRel xs ys) : ys.length = xs.length := by
  induction r <;> simp_all

theorem take (r : BytesRel xs ys) (n : Nat) : BytesRel (xs.take n) (ys.take n) := by
  induction r generalizing n with
  | nil => simp; exact .nil
  | cons ok _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons ok (ih n)

theorem drop (r : BytesRel xs ys) (n : Nat) : BytesRel (xs.drop n) (ys.drop n) := by
  induction r generalizing n with
  | nil => simp; exact .nil
  | cons ok rest ih => cases n with
    | zero => exact .cons ok rest
    | succ n => exact ih n

theorem append (r : BytesRel xs ys) (t : BytesRel zs ws) : BytesRel (xs ++ zs) (ys ++ ws) := by
  induction r with
  | nil => exact t
  | cons ok _ ih => exact .cons ok ih

theorem known (bs : List UInt8) : BytesRel (bs.map some) (bs.map UInt8.toBitVec) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact .cons (by intro x eq; cases eq; rfl) ih

theorem zeros (n : Nat) : BytesRel (List.replicate n none) (List.replicate n 0#8) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ, List.replicate_succ]; exact .cons (by simp) ih

theorem collect (r : BytesRel xs ys) {bs} (h : RawHeap.collect xs = some bs) :
    ys = bs.map UInt8.toBitVec := by
  induction r generalizing bs with
  | nil => cases h; rfl
  | @cons x y xs ys ok _ ih =>
    cases x with
    | none => contradiction
    | some b =>
      rw [RawHeap.collect] at h
      obtain ⟨_, eq, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.map_cons, ok b rfl, ih eq]

end BytesRel

namespace HeapMap

abbrev Entry := Option (U64 × U64)

def holds (b : AllocBlock) (e : Entry) (j : Nat) : Prop :=
  match e with
  | none => b.baseAddr ≤ j ∧ j < b.baseAddr + b.size
  | some (base,len) => j / pageBytes ∈ (PageRange.of base len).toList

def Covers (b : AllocBlock) (e : Entry) (la n : Nat) : Prop :=
  ∀ k, k < n → holds b e (la+k)

structure Cell (f : Footprint) (v : V) (b : AllocBlock) (e : Entry) : Prop where
  size : b.bytes.length = b.size
  payload : ∃ bs, BytesRel b.bytes bs ∧
    PointsTo v.kernel.space f v.mem .read b.baseAddr bs ∧
    (b.isStatic = false → PointsTo v.kernel.space f v.mem .write b.baseAddr bs)
  area : Covers b e b.baseAddr b.size
  mapped : ∀ j, holds b e j → v.kernel.pages.get (j / pageBytes) ≠ none
  dynamic : e.isSome = (!b.isStatic && !b.isStack)
  header : ∀ base len, e = some (base,len) → ∃ p : U64, b.baseAddr = p.toNat ∧
    Header f v p base len ∧ base.toNat + 16 ≤ p.toNat ∧ p.toNat + b.size ≤ base.toNat + len.toNat

variable {b c : AllocBlock} {e : Entry} {v y : V} {f : Footprint} {base len p : U64}

theorem inside (hdr : Header f v p base len) (j : Nat)
    (lo : base.toNat ≤ j) (hi : j < base.toNat + len.toNat) :
    j / pageBytes ∈ (PageRange.of base len).toList := by
  have aligned : base.toNat % 4096 = 0 := by
    simpa [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth]
      using hdr.aligned
  simp only [PageRange.toList, PageRange.of, pageOf, pagesFor, pageBytes, List.mem_range']
  exact ⟨j/4096 - base.toNat/4096, by omega, by omega⟩

structure Frame (f : Footprint) (v y : V) (b : AllocBlock) (e : Entry) : Prop where
  limits : y.kernel.spacePages = v.kernel.spacePages
  vdso : y.kernel.vdso = v.kernel.vdso
  pages : ∀ j, holds b e j → y.kernel.pages.get (j/pageBytes) = v.kernel.pages.get (j/pageBytes)
  keep : ∀ {kind la bs}, Covers b e la (List.length bs) →
    PointsTo v.kernel.space f v.mem kind la bs → PointsTo y.kernel.space f y.mem kind la bs

theorem Cell.move (r : Cell f v b e) (fr : Frame f v y b e) : Cell f y b e := by
  obtain ⟨bs, rel, read, write⟩ := r.payload
  have cov : Covers b e b.baseAddr bs.length := by rw [rel.length, r.size]; exact r.area
  refine {r with
    payload := ⟨bs, rel, fr.keep cov read, fun h => fr.keep cov (write h)⟩,
    mapped := fun j hj => (fr.pages j hj).symm ▸ r.mapped j hj, header := ?_}
  intro a n eq
  obtain ⟨p, hp, hdr, lo, hi⟩ := r.header a n eq
  obtain ⟨left, right⟩ := addressBounds lo
  refine ⟨p, hp, {hdr with
    inside := ?_, spare := ?_,
    addr := fr.keep ?_ hdr.addr, size := fr.keep ?_ hdr.size}, lo, hi⟩
  · rw [State.inSpace, fr.limits]; exact hdr.inside
  · rw [fr.vdso]; exact hdr.spare
  all_goals
    rw [toBytes8, eq]
    intro k hk
    exact inside hdr _ (by omega) (by omega)

end HeapMap
open HeapMap

def Live (h : RawHeap) (l : LambekSpec.Loc) (b : AllocBlock) := h.getBlock l = some b ∧ b.alive = true

structure HeapRel (f : Footprint) (v : V) (h : RawHeap) (m : HeapMap) : Prop where
  cell : ∀ l b, Live h l b → Cell f v b (m l)
  disjoint : ∀ l b, Live h l b → ∀ k c, Live h k c → l ≠ k →
    ∀ j, holds b (m l) j → ¬ holds c (m k) j
  domain : ∀ l, m l ≠ none → ∃ b, Live h l b

variable {f : Footprint} {v y : V} {h g : RawHeap} {m : HeapMap}
  {l off n : Nat} {xs : List UInt8} {b : AllocBlock} {p base len result : U64}

theorem HeapRel.readBytes (r : HeapRel f v h m) (rd : h.readBytes l off n = some xs) :
    ∃ b, Live h l b ∧ PointsTo v.kernel.space f v.mem .read (b.baseAddr+off)
      (xs.map UInt8.toBitVec) := by
  unfold RawHeap.readBytes at rd
  split at rd
  · contradiction
  rename_i a ha
  split at rd
  · rename_i ok
    obtain ⟨_, rel, read, _⟩ := (r.cell l a ⟨ha, ok.1⟩).payload
    exact ⟨a, ⟨ha, ok.1⟩, ((rel.drop off).take n).collect rd ▸ (read.drop off).take n⟩
  contradiction

theorem HeapRel.move (r : HeapRel f v h m)
    (fr : ∀ l b, Live h l b → HeapMap.Frame f v y b (m l)) : HeapRel f y h m :=
  { r with cell := fun k a ha => (r.cell k a ha).move (fr k a ha) }

theorem HeapRel.refused (r : HeapRel f v h m) (post : MemoryPost 0 v y)
    (err : Refused 0 .mmap v y result) : HeapRel f y h m :=
  r.move fun _ _ _ => ⟨post.space, post.vdso, fun _ _ => by rw [err.2.1],
    fun _ held => mapFrame (len := 0#64) post (.inr err) held⟩

/-- A store to scratch memory outside all live reservations. -/
theorem HeapRel.scratch (r : HeapRel f v h m) (apart : v.kernel.space.Apart)
    {la : Nat} {bs : List Byte}
    (disj : ∀ l b, Live h l b → ∀ j, holds b (m l) j → j < la ∨ la + bs.length ≤ j) :
    HeapRel f {v with mem := v.kernel.space.store v.mem la bs} h m := by
  apply r.move
  intro k a ha
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
  intro kind addr old cov held
  by_cases empty : old = []
  · rw [empty]; exact .nil
  by_cases zero : bs = []
  · subst bs; exact held
  have pos := List.length_pos_iff.mpr zero
  apply held.store_outside apart
  have := List.length_pos_iff.mpr empty
  by_cases left : addr + old.length ≤ la
  · exact .inl left
  have bound := disj k a ha _ (cov (la-addr) (by omega))
  omega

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

theorem HeapRel.writeBytes (r : HeapRel f v h m) (apart : v.kernel.space.Apart)
    (step : h.writeBytes l off xs = some g) :
    ∃ b, Live h l b ∧ (∃ old, List.length old = xs.length ∧
      PointsTo v.kernel.space f v.mem .write (b.baseAddr+off) old) ∧
      HeapRel f {v with mem := v.kernel.space.store v.mem (b.baseAddr+off) (xs.map UInt8.toBitVec)} g m := by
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
  have cell := r.cell l a live
  have bound := ok.2.2.1
  obtain ⟨bs, rel, _, write⟩ := cell.payload
  refine ⟨a, live, ⟨_, ?_, ((write ok.2.1).drop off).take xs.length⟩, ?_⟩
  · rw [List.length_take, List.length_drop, rel.length, cell.size]; omega
  let new := {a with bytes := RawHeap.patch a.bytes off xs}
  let t := {h with blocks := RawHeap.replace new h.blocks}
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
      exact patchCell cell apart ok.2.1 bound
    have hc' : Live h k c := ⟨(same k ne).symm.trans hc.1, hc.2⟩
    refine (r.cell k c hc').move ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
    intro kind addr bytes cov held
    by_cases empty : bytes = []
    · rw [empty]; exact .nil
    cases xs with
    | nil => exact held
    | cons x xs =>
      apply held.store_outside apart
      simp only [List.length_map, List.length_cons] at bound ⊢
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
      exact cell.area _ (by omega)
  · intro i u hu j w hw ne pos x z
    obtain ⟨_, hi, left⟩ := old hu
    obtain ⟨_, hj, right⟩ := old hw
    exact r.disjoint _ _ hi _ _ hj ne pos (left _ x) (right _ z)
  · intro k some
    by_cases ne : k = l
    · subst k; exact ⟨_, here⟩
    obtain ⟨_, hd⟩ := r.domain k some
    exact ⟨_, (same k ne).trans hd.1, hd.2⟩

def HeapMap.put (m : HeapMap) (l : Nat) (e : Entry) : HeapMap :=
  fun k => if k = l then e else m k

/-- Drop the location in both branches. A refused munmap leaves extra
pages in the kernel, with no remaining authority to use them. -/
theorem HeapRel.free (r : HeapRel f v h m) (step : h.freeBlock l = some g)
    (entry : m l = some (base,len)) (post : MemoryPost 0 v y)
    (out : Released v y base len result ∨ Refused 0 .munmap v y result) :
    HeapRel f y g (m.put l none) := by
  unfold RawHeap.freeBlock at step
  split at step
  case h_2 => contradiction
  rename_i a ha
  split at step
  case isFalse => contradiction
  rename_i ok
  cases step
  let dead := {a with alive := false}
  let t := {h with blocks := RawHeap.replace dead h.blocks}
  have loc := RawHeap.loc_of_find ha
  have same (k) (ne : k ≠ l) : t.getBlock k = h.getBlock k :=
    RawHeap.find_other (b := dead) (fun eq => ne (eq.symm.trans loc)) _
  have old {k c} (hc : Live t k c) : Live h k c ∧ m.put l none k = m k ∧ k ≠ l := by
    have ne : k ≠ l := by
      intro eq
      subst k
      have eq := Option.some.inj (hc.1.symm.trans (RawHeap.find_replace ha dead loc))
      exact Bool.false_ne_true (eq ▸ hc.2 : dead.alive = true)
    exact ⟨⟨(same k ne).symm.trans hc.1, hc.2⟩, ite_eq_right ne, ne⟩
  constructor
  · intro k c hc
    obtain ⟨before, eq, ne⟩ := old hc
    rw [eq]
    have outside (j) (hj : holds c (m k) j) : j/pageBytes ∉ (PageRange.of base len).toList := by
      have sep := r.disjoint _ _ before l a ⟨ha, ok.1⟩ ne j hj
      rw [entry] at sep
      exact sep
    refine (r.cell _ _ before).move ⟨post.space, post.vdso, ?_, ?_⟩
    · intro j hj
      rcases out with released | refused
      · rw [released.2.2, ite_eq_right (outside _ hj)]
      rw [refused.2.1]
    · exact fun cov held => unmapFrame post out held fun i hi => outside _ (cov i hi)
  · intro i u hu j w hw ne
    rw [(old hu).2.1, (old hw).2.1]
    exact r.disjoint _ _ (old hu).1 _ _ (old hw).1 ne
  · intro k hk
    by_cases ne : k = l
    · subst k; simp [HeapMap.put] at hk
    rw [HeapMap.put, ite_eq_right ne] at hk
    obtain ⟨c, hc⟩ := r.domain k hk
    exact ⟨c, (same k ne).trans hc.1, hc.2⟩

theorem HeapRel.alloc {size align : U64} (r : HeapRel f v h m)
    (step : h.allocBlock .w64 p.toNat size.toNat align.toNat false = some (l,g))
    (alloc : Allocation f v y p base len size align) (mapped : Mapped v y p base len) :
    HeapRel f y g (m.put l (some (base,len))) := by
  obtain ⟨z, post, fresh, rfl⟩ := mapped
  obtain ⟨_, rfl, _, new⟩ := RawHeap.alloc_fresh step
  unfold RawHeap.allocBlock at step
  split at step
  case isFalse => contradiction
  cases step
  let a : AllocBlock := ⟨h.nextLoc, p.toNat, size.toNat, align.toNat,
    List.replicate size.toNat none, false, false, true⟩
  let t := {h with blocks := a::h.blocks, nextLoc := h.nextLoc+1}
  let m' := m.put h.nextLoc (some (base,len))
  have here : m' h.nextLoc = some (base,len) := ite_eq_left rfl
  have same (k) (ne : k ≠ h.nextLoc) : t.getBlock k = h.getBlock k := by
    change RawHeap.findBlock k (a::h.blocks) = _
    rw [RawHeap.findBlock, ite_eq_right (show a.loc ≠ k from Ne.symm ne)]
    rfl
  have casesOf {k c} (hc : Live t k c) :
      (c = a ∧ m' k = some (base,len) ∧ k = h.nextLoc) ∨ (Live h k c ∧ m' k = m k) := by
    by_cases ne : k = h.nextLoc
    · subst k; exact .inl ⟨Option.some.inj (hc.1.symm.trans new), here, rfl⟩
    exact .inr ⟨⟨(same k ne).symm.trans hc.1, hc.2⟩, ite_eq_right ne⟩
  have sep {k c} (hc : Live h k c) (j) (hj : holds c (m k) j) :
      j/pageBytes ∉ (PageRange.of base len).toList :=
    fun hit => (r.cell k c hc).mapped j hj (fresh.free _ hit)
  change HeapRel f _ t m'
  constructor
  · intro k c hc
    rcases casesOf hc with ⟨rfl, eq, _⟩ | ⟨old, eq⟩
    · rw [eq]
      refine ⟨List.length_replicate, ⟨_, .zeros _, alloc.zeroed _ (.inl rfl),
        fun _ => alloc.zeroed _ (.inr rfl)⟩, ?_, ?_, rfl, ?_⟩
      · intro i hi
        have lo := alloc.payloadLow
        have endp := alloc.payloadEnd
        change i < size.toNat at hi
        exact inside alloc.header (p.toNat+i) (by omega) (by omega)
      · intro j hj
        change z.kernel.pages.get _ ≠ none
        change j/pageBytes ∈ (PageRange.of base len).toList at hj
        rw [fresh.pages, ite_eq_left hj]; exact nofun
      · intro b n eq
        cases eq
        exact ⟨_, rfl, alloc.header, alloc.payloadLow, alloc.payloadEnd⟩
    · rw [eq]
      refine (r.cell _ _ old).move ⟨post.space, post.vdso, ?_, fun _ held => (alloc.frame held).2⟩
      intro j hj
      exact (fresh.pages _).trans (ite_eq_right (sep old j hj))
  · intro i u hu j w hw ne pos x z
    rcases casesOf hu with ⟨_, eq, hi⟩ | ⟨old, eq⟩ <;>
      rcases casesOf hw with ⟨_, eq', hj⟩ | ⟨old', eq'⟩ <;> rw [eq] at x <;> rw [eq'] at z
    · exact ne (hi.trans hj.symm)
    · exact sep old' pos z x
    · exact sep old pos x z
    · exact r.disjoint _ _ old _ _ old' ne pos x z
  · intro k hk
    by_cases ne : k = h.nextLoc
    · subst k; exact ⟨a, new, rfl⟩
    rw [show m' k = m k from ite_eq_right ne] at hk
    obtain ⟨b, hb⟩ := r.domain k hk
    exact ⟨b, (same k ne).trans hb.1, hb.2⟩

end LambekX86Proof
