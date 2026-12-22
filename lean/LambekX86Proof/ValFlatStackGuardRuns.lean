import LambekX86Proof.ValFlatStackGuard

/-! Completeness of Linux's incremental index of mapped runs. -/
namespace LambekX86Proof.Flat.Stitch.StackGuard
open X86 X86.User X86.User.Linux RuntimeWP

variable {v y : V} {q : Nat}

/-- The final predicate controls every edit. Even repeated edits cannot
erase an endpoint whose final predicate is true. -/
private theorem retain (x : MmState) (last : x.endsRun q = true) (changes old : List Nat)
    (mem : q ∈ changes ∨ q ∈ old) :
    q ∈ changes.foldl (fun l j => if x.endsRun j then j :: l else l.erase j) old := by
  induction changes generalizing old with
  | nil => exact mem.resolve_left (by simp)
  | cons j rest ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases eq : q = j
    · subst j
      right
      rw [ite_eq_left last]
      exact .head _
    have h : q ∈ rest ∨ q ∈ old := by simpa [eq] using mem
    refine h.imp_right fun inOld => ?_
    split
    · exact .tail _ inOld
    exact (List.mem_erase_of_ne eq).mpr inOld

private theorem update (g : StackGuard v) (p : PageRange)
    (f : Nat → Option UserPage) (low : q < v.kernel.stack.low)
    (absent : (p.set f v.kernel.pages).get (q+1) = none)
    (hit : ((p.set f v.kernel.pages).get q).isSome) :
    q ∈ (updatePages p (fun j _ => f j) v.kernel.mm).runEnds := by
  let x := {v.kernel.mm with pages := p.set f v.kernel.pages}
  have last : x.endsRun q = true := (ends (x := x) g.noForkAdvice q).mpr ⟨absent,hit⟩
  change q ∈ runEndsAfter p v.kernel.mm x
  unfold runEndsAfter
  apply retain x last
  by_cases old : v.kernel.endsRun q = true
  · exact .inr (g.complete q low old)
  left
  refine List.mem_filter.mpr ⟨?_,by rw [last]; simpa using old⟩
  rw [SoloMM.mem]
  apply Classical.byContradiction
  intro outside
  simp only [PageRange.stop] at outside
  have out : q ∉ p.toList := by rw [SoloMM.mem]; unfold PageRange.stop; omega
  have next : q+1 ∉ p.toList := by rw [SoloMM.mem]; unfold PageRange.stop; omega
  rw [SoloMM.getSet,ite_eq_right next] at absent
  rw [SoloMM.getSet,ite_eq_right out] at hit
  exact old ((ends g.noForkAdvice q).mpr ⟨absent,hit⟩)

private theorem freshRuns (g : StackGuard v) (p : PageRange) :
    (mapFresh p 3#64 v.kernel.mm).runEnds =
      (updatePages p (fun j _ =>
        some (mappingOf 3#64 (v.kernel.nextFrame + j - p.first) .normal)) v.kernel.mm).runEnds := by
  let t := updatePages p (fun j _ =>
    some (mappingOf 3#64 (v.kernel.nextFrame + j - p.first) .normal)) v.kernel.mm
  let x := setRightsExact p (fun _ => true) t
  have fork : p.set (fun _ => (⟨false,false⟩ : ForkAdvice)) x.forkAdvice = x.forkAdvice := by
    change p.set _ v.kernel.forkAdvice = v.kernel.forkAdvice
    apply Table.ext
    intro j
    rw [SoloMM.getSet,g.noForkAdvice,ite_self]
  change runEndsAfter p x {x with forkAdvice := p.set (fun _ => ⟨false,false⟩) x.forkAdvice} =
    x.runEnds
  rw [fork]
  have same : ∀ l : List Nat, l.filter (fun j => x.endsRun j != x.endsRun j) = [] :=
    fun l => List.filter_eq_nil_iff.mpr (by simp)
  change runEndsAfter p x x = _
  rw [runEndsAfter,same,List.foldl_nil]

theorem freshComplete {a len} (g : StackGuard v) (fresh : Fresh v y a len)
    (low : q < v.kernel.stack.low) (absent : y.kernel.pages.get (q+1) = none)
    (hit : (y.kernel.pages.get q).isSome) : q ∈ y.kernel.runEnds := by
  rw [fresh.runEnds,g.freshRuns]
  apply g.update _ _ low
  · rw [SoloMM.getSet]
    rw [fresh.pages] at absent
    exact absent
  · rw [SoloMM.getSet]
    rw [fresh.pages] at hit
    exact hit

theorem unmapComplete (g : StackGuard v)
    (edit : (y.kernel.pages = v.kernel.pages ∧ y.kernel.runEnds = v.kernel.runEnds) ∨
      ∃ p, y.kernel.pages = (unmap p v.kernel.mm).pages ∧
        y.kernel.runEnds = (unmap p v.kernel.mm).runEnds)
    (low : q < v.kernel.stack.low) (absent : y.kernel.pages.get (q+1) = none)
    (hit : (y.kernel.pages.get q).isSome) : q ∈ y.kernel.runEnds := by
  rcases edit with ⟨pages,runs⟩ | ⟨p,pages,runs⟩
  · rw [pages] at absent hit
    rw [runs]
    exact g.complete q low ((ends g.noForkAdvice q).mpr ⟨absent,hit⟩)
  rw [pages] at absent hit
  rw [runs]
  exact g.update p (fun _ => none) low absent hit

end LambekX86Proof.Flat.Stitch.StackGuard
