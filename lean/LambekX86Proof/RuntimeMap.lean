import LambekX86Proof.RuntimeExitFree

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {la loc : Nat} {kind : AccessKind} {bs : List Byte}

theorem lookupPage (found : v.kernel.space.lookup kind la = some loc) :
    ∃ page, v.kernel.pages.get (la / pageBytes) = some page ∧
      loc = page.frame * pageBytes + la % pageBytes := by
  obtain ⟨m, h, rfl⟩ := Option.map_eq_some_iff.mp found
  have mapped := Option.eq_some_of_filter_eq_some h
  change Option.map UserPage.promised (v.kernel.pages.get (la / pageBytes)) = some m at mapped
  obtain ⟨p, eq, rfl⟩ := Option.map_eq_some_iff.mp mapped
  exact ⟨p, eq, rfl⟩

theorem storeHeap (heap : HeapReady v) (la : Nat) (bs : List Byte) :
    HeapReady {v with mem := v.kernel.space.store v.mem la bs} := by
  refine {heap with zeros := ?_}
  intro p high
  change v.kernel.nextFrame * pageBytes ≤ p at high
  change (v.kernel.space.store v.mem la bs).get p = _
  rw [AddressSpace.store, Contents.get_write, written_outside]
  · exact heap.zeros _ high
  · intro inside
    obtain ⟨_, _, found⟩ := AddressSpace.mem_loc (mem_of_zip inside)
    obtain ⟨m, eq, rfl⟩ := lookupPage (v := v) found
    have := heap.bounded _ _ eq
    unfold pageBytes at *
    omega

theorem outsideFresh (new : Fresh v y base len)
    (held : PointsTo v.kernel.space f v.mem kind la bs) : Outside base len la bs.length := by
  intro k hk inside
  obtain ⟨_, found, _⟩ := held.at hk
  obtain ⟨_, eq, _⟩ := lookupPage (v := v) found
  rw [new.free _ inside] at eq
  contradiction

theorem mapFrame (post : MemoryPost 0 v y)
    (out : Fresh v y base len ∨ Refused 0 .mmap v y base)
    (held : PointsTo v.kernel.space f v.mem kind la bs) :
    PointsTo y.kernel.space f y.mem kind la bs := by
  refine ⟨fun k b atK => ?_⟩
  obtain ⟨a, found, value, allow⟩ := held.byte k b atK
  have keep : y.kernel.pages.get ((la+k)/pageBytes) = v.kernel.pages.get ((la+k)/pageBytes) := by
    rcases out with ok | err
    · rw [ok.pages, ite_eq_right (outsideFresh ok held k (List.getElem?_eq_some_iff.mp atK).1)]
    · rw [err.2.1]
  refine ⟨a, ?_, post.mem.symm ▸ value, allow⟩
  unfold AddressSpace.lookup
  have eq : y.kernel.space.get ((la+k)/pageBytes) = v.kernel.space.get ((la+k)/pageBytes) :=
    congrArg (fun m => Option.map UserPage.promised m) keep
  rw [eq]
  exact found

theorem mapLookup (heap : HeapReady v) (new : Fresh v y base len)
    (found : y.kernel.space.lookup kind la = some loc) :
    (v.kernel.nextFrame * pageBytes ≤ loc ∧
      loc + pageOf base * pageBytes = v.kernel.nextFrame * pageBytes + la) ∨
    (loc < v.kernel.nextFrame * pageBytes ∧ v.kernel.space.lookup kind la = some loc) := by
  obtain ⟨m, hm, eq⟩ := lookupPage (v := y) found
  rw [new.pages] at hm
  split at hm
  · rename_i mem
    cases hm
    change loc = (v.kernel.nextFrame + la / pageBytes - pageOf base) * pageBytes + la % pageBytes at eq
    obtain ⟨_, _, inPage⟩ := List.mem_range'.mp mem
    simp only [PageRange.of] at inPage
    left
    unfold pageBytes at *
    omega
  · rename_i out
    have := heap.bounded _ _ hm
    refine .inr ⟨by unfold pageBytes at *; omega, ?_⟩
    have same : y.kernel.space.get (la / pageBytes) = v.kernel.space.get (la / pageBytes) :=
      congrArg (Option.map UserPage.promised) ((new.pages _).trans (ite_eq_right out))
    unfold AddressSpace.lookup at found
    rw [same] at found
    exact found

theorem mapApart (heap : HeapReady v) (apart : v.kernel.space.Apart)
    (new : Fresh v y base len) : y.kernel.space.Apart := by
  intro kind kind' a b p left right
  rcases mapLookup heap new left with ⟨large, eq⟩ | ⟨small, old⟩ <;>
    rcases mapLookup heap new right with ⟨large', eq'⟩ | ⟨small', old'⟩
  · exact Nat.add_left_cancel (eq.symm.trans eq')
  · exact False.elim (Nat.not_lt.mpr large small')
  · exact False.elim (Nat.not_lt.mpr large' small)
  · exact apart _ _ _ _ _ old old'

def Spare (f : Footprint) (v : V) : Prop :=
  ∀ p, v.kernel.nextFrame * pageBytes ≤ p → f.allows .write p

theorem freshZeros (heap : HeapReady v) (spare : Spare f v) (new : Fresh v y base len)
    (lo : base.toNat ≤ la) (hi : la + n ≤ base.toNat + len.toNat)
    (access : kind = .read ∨ kind = .write) :
    PointsTo y.kernel.space f y.mem kind la (List.replicate n 0#8) := by
  refine ⟨fun k b atK => ?_⟩
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp atK
  simp only [List.length_replicate] at within
  rw [List.getElem_replicate] at eq
  obtain ⟨p, read, write, value⟩ := new.bytes (la+k) (by omega) (by omega)
  have ok : f.allows .write p := by
    rcases mapLookup heap new write with high | old
    · exact spare _ high.1
    obtain ⟨_, some, _⟩ := lookupPage (v := v) old.2
    have inside : (la + k) / pageBytes ∈ (PageRange.of base len).toList := by
      have aligned : base.toNat % 4096 = 0 := by
        simpa [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth]
          using new.aligned
      simp only [PageRange.toList, PageRange.of, pageOf, pagesFor, pageBytes, List.mem_range']
      exact ⟨(la+k)/4096 - base.toNat/4096, by omega, by omega⟩
    rw [new.free _ inside] at some
    contradiction
  rcases access with rfl | rfl
  · exact ⟨p, read, value.trans eq, ok.1⟩
  · exact ⟨p, write, value.trans eq, ok⟩

end LambekX86Proof.RuntimeWP
