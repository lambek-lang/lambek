import LambekX86Proof.ValFlatStackGuardRuns

/-! The anonymous allocator and release syscall preserve the stack bottom and guard. -/
namespace LambekX86Proof.Flat.Stitch.StackGuard
open X86 X86.User X86.User.Linux RuntimeWP StackFault

variable {v y : V} {i : Nat} {a len result : U64}

theorem stackKept (post : MemoryPost i v y)
    (low : y.kernel.stack.low = v.kernel.stack.low)
    (frames : y.kernel.stack.frames = v.kernel.stack.frames)
    (bottom : y.kernel.pages.get v.kernel.stack.low = v.kernel.pages.get v.kernel.stack.low) :
    y.kernel.isStack y.kernel.stack.low = v.kernel.isStack v.kernel.stack.low := by
  simp only [MmState.isStack,MainStack.pages,MmState.loadedOrGained,
    low,frames,bottom,post.stackTop,post.initialFrames]

theorem spareBottom {p : PageRange} (miss : p.contains v.kernel.stack.low = false) :
    v.kernel.stack.low ∉ p.toList := by
  rw [← Bool.not_eq_true] at miss
  simpa [PageRange.contains,SoloMM.mem] using miss

private theorem freshGap (g : StackGuard v) (fresh : Fresh v y a len)
    {j : Nat} (lt : j < v.kernel.stack.low) (mem : j ∈ (PageRange.of a len).toList) :
    j + v.kernel.boot.guard < v.kernel.stack.low := by
  have inside := SoloMM.mem.mp mem
  rcases fresh.sparesGap g.isStack (g.clear _) with apart | lower
  · rw [PageRange.disjoint,leb_iff] at apart
    simp only [PageRange.stop] at apart inside
    omega
  · rcases floorCases v with zero | ⟨r,eq,below,hit⟩
    · omega
    have gap := g.gap _ below hit
    have before : j < r := by
      apply Nat.lt_of_not_ge
      intro le
      have inside' : r ∈ (PageRange.of a len).toList :=
        SoloMM.mem.mpr ⟨show pageOf a ≤ r by omega,by omega⟩
      exact Option.isSome_iff_ne_none.mp hit (fresh.free r inside')
    omega

/-- Only new pages need new evidence of rights and separation. -/
private theorem preserve (g : StackGuard v) (post : MemoryPost i v y)
    (low : y.kernel.stack.low = v.kernel.stack.low)
    (frames : y.kernel.stack.frames = v.kernel.stack.frames)
    (bottom : y.kernel.pages.get v.kernel.stack.low = v.kernel.pages.get v.kernel.stack.low)
    (complete : ∀ j, j < v.kernel.stack.low → y.kernel.pages.get (j+1) = none →
      (y.kernel.pages.get j).isSome → j ∈ y.kernel.runEnds)
    (classify : ∀ j m, y.kernel.pages.get j = some m → j < v.kernel.stack.low →
      v.kernel.pages.get j = some m ∨ (m.readable = true ∧ y.kernel.rightsExact.get j = true ∧
        j + v.kernel.boot.guard < v.kernel.stack.low)) :
    StackGuard y := by
  have fork := fun j => post.forkAdvice j (g.noForkAdvice j)
  refine ⟨by rw [post.boot]; exact g.guardPos,post.maybeMapped.trans g.noMaybe,
    post.remapping g.noRemap,fork,(stackKept post low frames bottom).trans g.isStack,?_,?_,?_⟩
  · rw [low]
    intro j lt last
    exact (ends fork j).mp last |>.elim (complete j lt)
  · rw [low,post.vdso,post.initialFrames]
    intro j m h lt
    rcases classify j m h lt with old | ⟨read,exactRights,_⟩
    · rw [post.rightsBelow j (h.trans old.symm)]
      exact g.readable j m old lt
    exact ⟨.inl read,.inl exactRights⟩
  · rw [low,post.boot]
    intro j lt mapped
    obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp mapped
    rcases classify j m h lt with old | fresh
    · exact g.gap j lt (Option.isSome_iff_exists.mpr ⟨m,old⟩)
    exact fresh.2.2

private theorem unchanged (g : StackGuard v) (post : MemoryPost i v y)
    (eq : y.kernel.pages = v.kernel.pages) : StackGuard y := by
  obtain ⟨low,frames,run⟩ := post.refusedMM eq g.mapped
  apply g.preserve post low frames (by rw [eq])
  · rw [eq,run]
    exact fun j lt absent hit => g.complete j lt ((ends g.noForkAdvice j).mpr ⟨absent,hit⟩)
  · rw [eq]
    exact fun _ _ h _ => .inl h

theorem mmap (g : StackGuard v) (post : MemoryPost i v y)
    (out : Fresh v y a len ∨ Refused i .mmap v y a) : StackGuard y := by
  rcases out with fresh | refused
  · refine g.preserve post fresh.stackLow fresh.stackFrames ?_
      (fun _ => g.freshComplete fresh) ?_
    · rw [fresh.pages,ite_eq_right]
      exact fun h => Option.isSome_iff_ne_none.mp g.mapped (fresh.free _ h)
    · intro j m found lt
      rw [fresh.pages] at found
      split at found
      · rename_i mem
        cases found
        exact .inr ⟨rfl,fresh.rightsExact j mem,g.freshGap fresh lt mem⟩
      exact .inl found
  exact g.unchanged post refused.2.1

theorem munmap (g : StackGuard v) (post : MemoryPost i v y)
    (out : Released v y a len result ∨ Refused i .munmap v y result)
    (miss : (PageRange.of a len).contains v.kernel.stack.low = false) : StackGuard y := by
  rcases out with ok | refused
  · obtain ⟨low,frames,edit⟩ := post.unmapMM _ ok.2.2 miss g.mapped
    refine g.preserve post low frames ?_ (fun _ => g.unmapComplete edit) ?_
    · rw [ok.2.2,ite_eq_right (spareBottom miss)]
    · intro j m h _
      rw [ok.2.2] at h
      split at h
      · contradiction
      exact .inl h
  exact g.unchanged post refused.2.1

end LambekX86Proof.Flat.Stitch.StackGuard
