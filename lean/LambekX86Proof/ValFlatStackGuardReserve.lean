import LambekX86Proof.ValFlatStackGuardMemory

/-! Mappings use fresh frames beyond the physical stack reserve. -/
namespace LambekX86Proof.Flat.StackFault.Reserve
open X86 X86.User X86.User.Linux RuntimeWP Stitch

variable {v y : V} {i first : Nat} {fp : Footprint} {a len result : U64}

private theorem bottom (r : Reserve fp v first) : (v.kernel.pages.get v.kernel.stack.low).isSome :=
  StackGuard.stackMapped (StackGuard.ofReserve r)

private theorem advance (r : Reserve fp v first) (post : MemoryPost i v y)
    (low : y.kernel.stack.low = v.kernel.stack.low)
    (frames : y.kernel.stack.frames = v.kernel.stack.frames)
    (keep : y.kernel.pages.get v.kernel.stack.low = v.kernel.pages.get v.kernel.stack.low)
    (fresh : ∀ j m, y.kernel.pages.get j = some m →
      v.kernel.pages.get j = some m ∨ v.kernel.nextFrame ≤ m.frame) :
    Reserve fp y first := by
  obtain ⟨n,eq,bound⟩ := r.frames
  refine ⟨by rw [low]; exact Nat.le_trans r.bound post.next,?_,?_,
    ⟨n,frames.trans eq,by rw [low]; exact bound⟩,?_⟩
  · rw [low]
    intro j m h
    rcases fresh j m h with old | new
    · exact r.unused j m old
    exact .inr (Nat.le_trans r.bound new)
  · rw [low,post.mem]
    exact r.zeros
  · intro j
    have same : y.kernel.gainedPage j = v.kernel.gainedPage j := by
      rw [MmState.gainedPage,MmState.gainedPage,StackGuard.stackKept post low frames keep,
        frames,MmState.rightsAt,MmState.rightsAt,low,keep]
    rw [same]
    exact r.gained j

private theorem unchanged (r : Reserve fp v first) (post : MemoryPost i v y)
    (eq : y.kernel.pages = v.kernel.pages) : Reserve fp y first := by
  obtain ⟨low,frames,_⟩ := post.refusedMM eq r.bottom
  apply r.advance post low frames (by rw [eq])
  rw [eq]
  exact fun _ _ h => .inl h

theorem mmap (r : Reserve fp v first) (post : MemoryPost i v y)
    (out : Fresh v y a len ∨ Refused i .mmap v y a) : Reserve fp y first := by
  rcases out with fresh | refused
  · apply r.advance post fresh.stackLow fresh.stackFrames
    · rw [fresh.pages,ite_eq_right]
      exact fun h => Option.isSome_iff_ne_none.mp r.bottom (fresh.free _ h)
    intro j m h
    rw [fresh.pages] at h
    split at h
    · rename_i mem
      cases h
      have le : pageOf a ≤ j := (SoloMM.mem.mp mem).1
      right
      change v.kernel.nextFrame ≤ v.kernel.nextFrame + j - pageOf a
      omega
    exact .inl h
  exact r.unchanged post refused.2.1

theorem munmap (r : Reserve fp v first) (post : MemoryPost i v y)
    (out : Released v y a len result ∨ Refused i .munmap v y result)
    (miss : (PageRange.of a len).contains v.kernel.stack.low = false) : Reserve fp y first := by
  rcases out with ok | refused
  · obtain ⟨low,frames,_⟩ := post.unmapMM _ ok.2.2 miss r.bottom
    apply r.advance post low frames
    · rw [ok.2.2,ite_eq_right (StackGuard.spareBottom miss)]
    intro j m h
    rw [ok.2.2] at h
    split at h
    · contradiction
    exact .inl h
  exact r.unchanged post refused.2.1

end LambekX86Proof.Flat.StackFault.Reserve
