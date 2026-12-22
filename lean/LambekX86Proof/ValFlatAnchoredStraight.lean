import LambekX86Proof.ValFlatAnchoredListing

/-! Forwarding only redirects branches, and fallthrough can edit at most
the last jump and the conditional branch immediately before it. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow

def Conditional : NativeInstr → Prop
  | .x (.jcc ..) | .a (.symCond ..) | .a (.symCbz ..) => True
  | _ => False

structure Plain (i : NativeInstr) : Prop where
  intel : Intel i
  unchanged : ∀ fn t n, redirect fn t n i = i
  ordinary : ∀ fn, localJump fn i = none
  straight : ¬ Conditional i

def Straight (xs : Code) := ∀ i ∈ xs, Plain i

variable {xs ys zs : Code} {i j : NativeInstr} {fn k : Nat}

theorem Straight.intel (h : Straight xs) : ∀ i ∈ xs, Intel i := fun i m => (h i m).intel

theorem Straight.append (x : Straight xs) (y : Straight ys) : Straight (xs ++ ys) :=
  fun i m => (List.mem_append.mp m).elim (x i) (y i)

theorem Straight.map (h : Straight xs) (fn : Nat) (t : Links) (n : Nat) :
    xs.map (redirect fn t n) = xs :=
  by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,(h i (.head _)).unchanged,ih (fun j m => h j (.tail _ m))]

private theorem shorter (pre : xs <+: ys ++ [i]) (no : i ∉ xs) : xs <+: ys := by
  have le : xs.length ≤ ys.length := by
    by_cases h : xs.length ≤ ys.length
    · exact h
    obtain ⟨tail,eq⟩ := pre
    have := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    have empty := List.eq_nil_of_length_eq_zero (show tail.length = 0 by omega)
    rw [empty,List.append_nil] at eq
    exact (no (by rw [eq]; simp)).elim
  rw [List.prefix_iff_eq_take,List.take_append_of_le_length le] at pre
  exact List.prefix_iff_eq_take.mpr pre

private theorem invert {tail : Code} {new : NativeInstr}
    (h : Straight xs) (pre : xs <+: ys) (eq : ys.reverse = i :: j :: tail)
    (jump : localJump fn i ≠ none) (branch : Conditional j) :
    xs <+: tail.reverseAux [new] := by
  have e := congrArg List.reverse eq
  rw [List.reverse_reverse,List.reverse_cons,List.reverse_cons] at e
  rw [e] at pre
  have first := shorter pre (fun m => jump ((h i m).ordinary fn))
  rw [List.reverseAux_eq]
  exact List.prefix_append_of_prefix (shorter first (fun m => (h j m).straight branch))

theorem Straight.fall (h : Straight xs) (pre : xs <+: ys) (fn next : Nat) :
    xs <+: fallthrough fn next ys := by
  rw [fall_eq]
  split
  · exact pre
  rename_i dest last
  obtain ⟨i,get,jump⟩ := Option.bind_eq_some_iff.mp last
  split
  · obtain ⟨rest,rfl⟩ := pre
    cases rest with
    | nil =>
      rw [List.append_nil] at get
      rw [(h i (List.mem_of_getLast? get)).ordinary fn] at jump
      contradiction
    | cons => rw [List.dropLast_append_cons]; exact List.prefix_append ..
  split
  all_goals try exact pre
  all_goals
    rename_i eq
    split
    · rw [← List.head?_reverse,eq,List.head?_cons] at get
      cases get
      refine invert (fn := fn) h pre eq ?_ trivial
      rw [jump]
      exact Option.some_ne_none _
    exact pre

theorem Straight.finish (h : Straight xs) (p : Ctrl.Plan) (pre : xs <+: ys) :
    xs <+: p.finish ys := by
  obtain ⟨rest,rfl⟩ := pre
  unfold Ctrl.Plan.finish Ctrl.Plan.map
  simp only [List.map_append,h.map]
  split
  · exact List.prefix_append ..
  exact h.fall (List.prefix_append ..) _ _

theorem noZero (fn fuel : Nat) (bs : List NativeBlock) :
    (bs.foldr (Flow.link fn fuel) (LambekSpec.Verify.Table.nil : Links)).get 0 = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons,Flow.link]
    split <;> try exact ih
    split <;> try exact ih
    dsimp only
    split <;> try exact ih
    rename_i no
    have ne : 0 ≠ b.id := by
      intro eq
      exact no (Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr eq.symm)))
    rw [LambekSpec.Verify.Table.get_put_ne _ _ ne]
    exact ih

theorem Straight.first {bs : List NativeBlock} (h : Straight xs) (fn : Nat) (rest : Code) :
    ∃ ys tail, forwardJumps fn (⟨0,xs ++ rest⟩::bs) = ⟨0,xs ++ ys⟩::tail := by
  let all := (⟨0,xs ++ rest⟩ : NativeBlock)::bs
  let t := links fn all
  let later := bs.foldr (emit fn t all.length) []
  let p : Ctrl.Plan := ⟨fn,t,all.length,later.head?.map NativeBlock.id⟩
  obtain ⟨ys,eq⟩ := h.finish p (List.prefix_append xs rest)
  refine ⟨ys,later,?_⟩
  rw [replay,List.foldr_cons,emit]
  have zero : (links fn (⟨0,xs ++ rest⟩ :: bs)).get 0 = none := noZero ..
  simp only [zero,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  rw [eq]
  unfold Ctrl.Plan.finish Ctrl.Plan.map
  dsimp only [p]
  change NativeBlock.mk 0 (match later.head? with
    | some next => fallthrough fn next.id ((xs ++ rest).map (redirect fn t all.length))
    | none => (xs ++ rest).map (redirect fn t all.length)) :: later = _
  cases later.head? <;> rfl

end LambekX86Proof.Flat.Stitch.Listing
