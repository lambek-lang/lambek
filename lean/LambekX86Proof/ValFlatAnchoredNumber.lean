import LambekX86Proof.ValFlatAnchoredStepSpan

/-! A shrink-wrap save is emitted only at the first site of a region.
Uniqueness follows from the array index assigned during numbering. -/
namespace LambekX86Proof.Flat.Stitch.Live
open LambekBackend RegAlloc

def Indexed (xs : Array Point) := ∀ p ∈ xs.toList, xs.toList[p.site]? = some p

variable {xs ys : Array Point} {p q : Point} {m : MSSAProg} {fn : MSSAFunc}

theorem Indexed.push (ok : Indexed xs) (eq : p.site = xs.size) : Indexed (xs.push p) := by
  intro u mem
  rw [Array.toList_push] at mem ⊢
  rcases List.mem_append.mp mem with old|new
  · have get := ok u old
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    rw [List.getElem?_append_left lt] <;> first | exact get | assumption
  cases List.mem_singleton.mp new
  rw [eq,List.getElem?_append_right (by simp)]
  simp

def More (xs ys : Array Point) := xs.toList <+: ys.toList ∧ (Indexed xs → Indexed ys)

theorem More.trans {zs : Array Point} (h : More xs ys) (k : More ys zs) : More xs zs :=
  ⟨List.IsPrefix.trans h.1 k.1,fun ok => k.2 (h.2 ok)⟩

theorem More.le (h : More xs ys) : xs.size ≤ ys.size := by
  simpa only [Array.length_toList] using List.IsPrefix.length_le h.1

theorem push (eq : p.site = xs.size) : More xs (xs.push p) :=
  ⟨by rw [Array.toList_push]; exact List.prefix_append .., fun ok => ok.push eq⟩

mutual
theorem tree (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat)
    (acc : Array Point) (b : RegAlloc.Tree) : More acc (numberTree env rs locked depth acc b) := by
  cases b with
  | node p cs =>
    rw [numberTree.eq_def]
    exact (push rfl).trans (arms ..)

theorem arms (env : Captures) (rs : List Nat) (locked split : Bool)
    (depth : Nat) (acc : Array Point) (cs : List RegAlloc.Tree) :
    More acc (numberArms env rs locked split depth acc cs) := by
  cases cs with
  | nil => rw [numberArms]; exact ⟨List.prefix_refl _,id⟩
  | cons b bs =>
    rw [numberArms]
    exact (tree ..).trans (arms ..)
end

theorem indexed {arch : ArchId} (mem : p ∈ liveness arch fn) : (liveness arch fn)[p.site]? = some p := by
  unfold liveness at mem ⊢
  exact (tree _ _ _ _ #[] _).2 (by simp [Indexed]) _ mem

theorem noSave (ok : verifySW m = true) (member : fn ∈ m.funcs)
    (mem : p ∈ liveness m.arch fn) (ne : p.regions.head? ≠ some p.site) :
    (fn.shrinkWrap.saves.lookup p.site).getD [] = [] := by
  cases eq : fn.shrinkWrap.saves.lookup p.site with
  | none => rfl
  | some rs =>
    have valid := List.all_eq_true.mp ok fn member
    simp only [SW.valid,Bool.and_eq_true] at valid
    have hit := List.all_eq_true.mp valid.1.1.2 _ (lookupMember eq)
    obtain ⟨q,mq,good⟩ := List.any_eq_true.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
    obtain ⟨same,region⟩ := Bool.and_eq_true_iff.mp good
    have get := indexed mq
    rw [beq_iff_eq.mp same,indexed mem] at get
    cases get
    exact (ne (beq_iff_eq.mp region)).elim

end LambekX86Proof.Flat.Stitch.Live
