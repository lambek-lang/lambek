import LambekX86Proof.ValFlatUnalignedLocate

/-! A cut conserves the list of (physical address, operand byte index)
pairs. Rearrangement weakens equality to permutation, preserving both
coverage and the association of each byte with its position. -/
namespace X86.User.WpEnv.Unaligned
open Prog Physical
variable {s : WpEnv} {x : InstrState} {α : Type}

def indexed (p : Piece) := p.loc.zipIdx p.offset

def Covers (loc : Loc) (ps : List Piece) : Prop :=
  (ps.flatMap indexed).Perm loc.zipIdx

private theorem groupHead {f : Nat → Bool} {i : Nat} {xs : Loc} {g gs}
    (eq : groups f i xs = g :: gs) : g.1 = i := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [groups] at eq
    cases h : groups f (i+1) xs <;> cases b : f (i+1) <;> rw [h,b] at eq <;> cases eq <;> rfl

private theorem grouped (f : Nat → Bool) (xs : Loc) (i : Nat) :
    (groups f i xs).flatMap (fun g => g.2.zipIdx g.1) = xs.zipIdx i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [groups, List.zipIdx_cons, ← ih]
    cases eq : groups f (i+1) xs with
    | nil => rfl
    | cons g gs =>
      have atHead := groupHead eq
      cases f (i+1)
      · simp [Physical.join, atHead]
      · rfl

theorem cutCovers (f : Nat → Bool) (loc : Loc) : Covers loc (cut f ⟨0,loc⟩) := by
  unfold Covers cut
  rw [List.flatMap_map]
  exact (grouped _ loc 0) ▸ List.Perm.refl _

private theorem reorderPerm {passes : α → α → Bool} {xs : List α} {Q}
    (next : ∀ ys, ys.Perm xs → Q ys x) : s.Wp (reorder passes xs) x Q := by
  induction xs generalizing Q with
  | nil => exact next [] (.refl _)
  | cons a xs ih =>
    rw [reorder]
    refine .bind (ih fun ys perm => ?_)
    have insert (i) : (ys.take i ++ a :: ys.drop i).Perm (a :: xs) :=
      List.perm_middle.trans (.cons a (by rw [List.take_append_drop]; exact perm))
    rw [anyUpTo]
    split
    · exact next _ (insert _)
    exact ⟨trivial, fun i _ => next _ (insert i)⟩

private theorem shufflePerm {d} {xs : List α} {Q}
    (next : ∀ ys, ys.Perm xs → Q ys x) : s.Wp (shuffle d xs) x Q := by
  have branch (b : Bool) : s.Wp (if b then permute xs else pure xs) x Q := by
    cases b
    · exact next _ (.refl _)
    exact reorderPerm next
  rw [shuffle, reorders]
  split
  · exact branch false
  exact .bind (choice branch)

private theorem ordinaryGrain {store skew size Q} (next : ∀ f, Q f x) :
    s.Wp (grain .ordinary store skew size) x Q := by
  refine .bind (choice fun fine => ?_)
  cases fine
  · rw [showsIf]
    split
    · exact .bind (choice fun _ => next _)
    exact next _
  exact .bind (.bind (choice fun _ => next _))

theorem splitCovers {cpu store loc Q} (next : ∀ ps, Covers loc ps → Q ps x) :
    s.Wp (Physical.split cpu .ordinary store ⟨0,loc⟩) x Q := by
  have branch (tear : Bool) : s.Wp (if tear then do
      arrange .ordinary store (cut (← grain .ordinary store (lineOffset (loc.headD 0))
        loc.length) ⟨0,loc⟩)
    else pure [⟨0,loc⟩]) x Q := by
    cases tear
    · exact next _ (by simp [Covers,indexed])
    refine .bind (ordinaryGrain fun f => ?_)
    exact shufflePerm fun ps perm =>
      next ps ((perm.flatMap_right indexed).trans (cutCovers f loc))
  rw [Physical.split]
  dsimp only
  rw [tears]
  cases tearing cpu .ordinary (loc.headD 0) loc.length
  · exact branch false
  exact .bind (choice branch)

variable {loc : Loc} {ps : List Piece} {p : Piece}

theorem Covers.subset (cover : Covers loc ps) (mem : p ∈ ps) : p.loc ⊆ loc := by
  intro a ha
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem ha
  have hin : (a,p.offset+i) ∈ indexed p := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i,by simp [indexed,hi],by simp [indexed,eq]⟩
  have out := cover.mem_iff.mp (List.mem_flatMap.mpr ⟨p,mem,hin⟩)
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp out)

theorem Covers.offset (cover : Covers loc ps) {i : Nat} (lt : i < loc.length) :
    ∃ p ∈ ps, p.offset ≤ i ∧ i < p.offset + p.loc.length := by
  have hin : (loc[i],i) ∈ loc.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
  obtain ⟨p,mem,h⟩ := List.mem_flatMap.mp (cover.mem_iff.mpr hin)
  have ⟨lo,hi,_⟩ := List.mem_zipIdx h
  exact ⟨p,mem,lo,hi⟩

/-- The bytes requested by a store piece are the original lanes at
the indices of the cut. This also characterizes the bytes of a read. -/
theorem piecePlace {n : Nat} (v : Bits n) (p : Piece) :
    p.loc.place (v >>> (8*p.offset)) =
      (indexed p).map (fun z => (z.1, v.lane 8 z.2)) := by
  apply List.ext_getElem
  · simp [Loc.place,indexed]
  intro i hi hj
  simp only [Loc.place,indexed,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,Prod.mk.injEq,
    true_and]
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp [Bits.lane,Bits.slice,Bits.zext,BitVec.getLsbD_ushiftRight,Nat.mul_add,Nat.add_assoc]

end X86.User.WpEnv.Unaligned
