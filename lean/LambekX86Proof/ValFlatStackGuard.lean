import LambekX86Proof.ValFlatStitchFrame

/-! Persistent Linux state for a free guard below the current stack bottom. -/
namespace LambekX86Proof.Flat.Stitch
open X86 X86.User X86.User.Linux RuntimeWP StackFault

structure StackGuard (v : V) : Prop where
  guardPos : 0 < v.kernel.boot.guard
  noMaybe : v.kernel.maybeMapped = []
  noRemap : v.kernel.remapping = []
  noForkAdvice : ∀ q, v.kernel.forkAdvice.get q = ⟨false,false⟩
  isStack : v.kernel.isStack v.kernel.stack.low = true
  complete : ∀ q, q < v.kernel.stack.low → v.kernel.endsRun q = true → q ∈ v.kernel.runEnds
  readable : ∀ q m, v.kernel.pages.get q = some m → q < v.kernel.stack.low →
    (m.readable = true ∨ q + 1 ∈ v.kernel.vdso.toList) ∧
    (v.kernel.rightsExact.get q = true ∨ v.kernel.initialFrames.contains m.frame = true)
  gap : ∀ q, q < v.kernel.stack.low → (v.kernel.pages.get q).isSome →
    q + v.kernel.boot.guard < v.kernel.stack.low

namespace StackGuard
variable {v y : V} {q : Nat}

theorem kernel (g : StackGuard v) (eq : y.kernel = v.kernel) : StackGuard y := by
  constructor <;> rw [eq]
  · exact g.guardPos
  · exact g.noMaybe
  · exact g.noRemap
  · exact g.noForkAdvice
  · exact g.isStack
  · exact g.complete
  · exact g.readable
  · exact g.gap

theorem store (g : StackGuard v) (p w : U64) : StackGuard (storeAt v p w) := {g with }

theorem trace (g : StackGuard v) (e : Event interface) : StackGuard (v.note e) := {g with }

theorem barriers (g : StackGuard v) (bs : List Nat) :
    StackGuard {v with kernel.barriers := bs} := {g with }

theorem ofReserve {f first} (r : Reserve f v first) :
    v.kernel.isStack v.kernel.stack.low = true := by
  obtain ⟨_,eq⟩ := r.gained 0
  unfold MmState.gainedPage at eq
  split at eq
  · assumption
  contradiction

theorem stackMapped {x : MmState} (ok : x.isStack x.stack.low = true) :
    (x.pages.get x.stack.low).isSome := by
  simp only [MmState.isStack,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨_,m,h,_⟩ := ok
  rw [h]; rfl

theorem mapped (g : StackGuard v) : (v.kernel.pages.get v.kernel.stack.low).isSome :=
  stackMapped g.isStack

theorem clear (g : StackGuard v) (page : Nat) : v.kernel.clearBelowStack page = true := by
  rw [MmState.clearBelowStack,g.noMaybe]; rfl

theorem gapBelow (g : StackGuard v) {sp : U64} (low : sp.toNat < 2^47)
    (adj : pageOf sp + 1 = v.kernel.stack.low) : Gap v sp := by
  have lt : pageOf sp < v.kernel.stack.low := by omega
  have free : v.kernel.pages.get (pageOf sp) = none := by
    apply Option.not_isSome_iff_eq_none.mp
    intro hit
    have := g.gap _ lt hit
    have := g.guardPos
    omega
  refine ⟨lt,?_,fun j lo hi => by rw [show j = pageOf sp by omega]; exact free⟩
  have small : pageOf sp < maxPages := by unfold pageOf pageBytes maxPages; omega
  simp [MmState.surelyFree,MmState.surelyUnmapped,g.noMaybe,g.noRemap,
    PageRange.contains,free,small,show (v.kernel.stack.low ≤ᵇ pageOf sp) = false from decide_eq_false (Nat.not_le.mpr lt)]

theorem guardPage (g : StackGuard v) : GuardPage v := fun _ => g.gapBelow

theorem ends {x : MmState} (fork : ∀ j, x.forkAdvice.get j = ⟨false,false⟩) (j : Nat) :
    x.endsRun j = true ↔ x.pages.get (j+1) = none ∧ (x.pages.get j).isSome := by
  simp [MmState.endsRun,fork]

/-- Every mapping below the stack belongs to a run with a recorded last page. -/
theorem endpoint {q : Nat} (g : StackGuard v) (lt : q < v.kernel.stack.low)
    (hit : (v.kernel.pages.get q).isSome) :
    ∃ r ∈ v.kernel.runEnds, q ≤ r ∧ r < v.kernel.stack.low ∧ (v.kernel.pages.get r).isSome := by
  by_cases last : v.kernel.pages.get (q+1) = none
  · exact ⟨q,g.complete q lt ((ends g.noForkAdvice q).mpr ⟨last,hit⟩),Nat.le_refl _,lt,hit⟩
  have next : q+1 < v.kernel.stack.low := by
    have := g.gap _ lt hit
    have := g.guardPos
    omega
  obtain ⟨r,mem,le,below,mapped⟩ := g.endpoint next (Option.isSome_iff_ne_none.mpr last)
  exact ⟨r,mem,by omega,below,mapped⟩
termination_by v.kernel.stack.low - q
decreasing_by omega

private def higher (x : MmState) (floor j : Nat) :=
  if floor ≤ᵇ j && j <ᵇ x.stack.low && (x.pages.get j).isSome then j+1 else floor

private theorem scan (x : MmState) (l : List Nat) (n : Nat) :
    let floor := l.foldl (higher x) n
    n ≤ floor ∧
    (∀ j ∈ l, j < x.stack.low → (x.pages.get j).isSome → j < floor) ∧
    (floor = n ∨ ∃ j, floor = j+1 ∧ j < x.stack.low ∧ (x.pages.get j).isSome) := by
  induction l generalizing n with
  | nil => exact ⟨Nat.le_refl _,(fun _ h => nomatch h),.inl rfl⟩
  | cons j l ih =>
    obtain ⟨le,all,last⟩ := ih (higher x n j)
    dsimp only [List.foldl_cons] at *
    by_cases h : n ≤ j ∧ j < x.stack.low ∧ (x.pages.get j).isSome
    · have eq : higher x n j = j+1 := by simp [higher,h.1,h.2.1,h.2.2]
      rw [eq] at le all last ⊢
      refine ⟨by omega,?_,.inr (last.elim (fun e => ⟨j,e,h.2⟩) id)⟩
      intro k mem low hit
      rcases List.mem_cons.mp mem with rfl | m
      · exact le
      exact all k m low hit
    · have eq : higher x n j = n := by
        unfold higher
        rw [ite_eq_right]
        simpa only [Bool.and_eq_true,leb_iff,ltb_iff,and_assoc] using h
      rw [eq] at le all last ⊢
      refine ⟨le,?_,last⟩
      intro k mem low hit
      rcases List.mem_cons.mp mem with rfl | m
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge (fun ge => h ⟨ge,low,hit⟩)) le
      exact all k m low hit

theorem belowFloor (g : StackGuard v) (lt : q < v.kernel.stack.low)
    (hit : (v.kernel.pages.get q).isSome) : q < v.kernel.stackFloor := by
  obtain ⟨r,mem,le,low,mapped⟩ := g.endpoint lt hit
  exact Nat.lt_of_le_of_lt le ((scan v.kernel.mm ((v.kernel.stack.low-1)::v.kernel.runEnds)
    0).2.1 r (.tail _ mem) low mapped)

theorem floorCases (v : V) : v.kernel.stackFloor = 0 ∨
    ∃ r, v.kernel.stackFloor = r+1 ∧ r < v.kernel.stack.low ∧ (v.kernel.pages.get r).isSome :=
  (scan v.kernel.mm ((v.kernel.stack.low-1)::v.kernel.runEnds) 0).2.2

end StackGuard
end LambekX86Proof.Flat.Stitch
