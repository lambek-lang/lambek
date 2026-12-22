import LambekX86Proof.ValFlatAnchoredTrail

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow Ctrl

structure Spot (c : Alu.Context) (bs : List NativeBlock) (label : Nat)
    (pre : Code) (off i rank hops : Nat) : Prop where
  book : Book c bs
  path : Trail c bs label off rank hops
  plain : Straight pre
  span : AtCode c off i pre

variable {c : Alu.Context} {bs front tail : List NativeBlock} {s : Out}
  {l off i j rank hops : Nat} {pre xs ys : Code}

theorem emptyAt (c : Alu.Context) (i : Nat) : AtCode c i i [] :=
  ⟨[],rfl,by intro before n op rest h; simp at h,rfl⟩

theorem Trail.atLabel (path : Trail c bs l off rank hops) (book : Book c bs) :
    Spot c bs l [] off off rank hops := ⟨book,path,by simp [Straight],emptyAt ..⟩

theorem Spot.advance (here : Spot c bs l pre off i rank hops) (plain : Straight xs)
    (seq : bs = front ++ ⟨l,pre ++ xs ++ ys⟩ :: tail) :
    ∃ j, AtCode c i j xs ∧ Spot c bs l (pre ++ xs) off j rank hops := by
  have straight := here.plain.append plain
  match hops with
  | 0 =>
    obtain ⟨_,_,span,_⟩ := here.path.kept here.book seq
    obtain ⟨rest,eq⟩ := straight.finish (planFor c.fn.native.id bs tail) (List.prefix_append _ ys)
    change pre ++ xs ++ rest = _ at eq
    rw [← eq] at span
    obtain ⟨j,whole,_⟩ := cut span
    obtain ⟨k,before,after⟩ := cut whole
    cases uniqueEnd here.span before
    exact ⟨j,after,here.book,here.path,straight,whole⟩
  | n+1 =>
    obtain ⟨op,k,eq,jump,_⟩ := here.path.skipped here.book seq
    have no : op ∉ pre ++ xs := fun h =>
      Option.some_ne_none _ (jump.symm.trans ((straight op h).ordinary _))
    change pre ++ xs ++ ys = [op] at eq
    have zero : pre ++ xs = [] := by
      cases h : pre ++ xs with
      | nil => rfl
      | cons a rest =>
        rw [h] at eq no
        cases (List.cons.inj eq).1
        exact (no (.head _)).elim
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp zero
    exact ⟨i,emptyAt ..,here.book,here.path,straight,here.span⟩

theorem Spot.linear (here : Spot c bs l pre off i rank hops) (plain : Straight xs)
    (seq : bs = front ++ ⟨l,pre ++ xs⟩ :: tail) :
    ∃ j, AtCode c i j xs := by
  rw [← List.append_nil (pre ++ xs)] at seq
  obtain ⟨_,span,_⟩ := here.advance plain seq
  exact ⟨_,span⟩

theorem Spot.kept (here : Spot c bs l pre off i rank 0)
    (seq : bs = front ++ ⟨l,pre ++ xs⟩ :: tail)
    (stable : ∀ p : Plan, p.fn = c.fn.native.id → p.finish (pre ++ xs) = pre ++ p.finish xs) :
    let p := planFor c.fn.native.id bs tail
    rank = tail.length ∧ ∃ j, AtCode c i j (p.finish xs) ∧ Layout c p j := by
  obtain ⟨rfl,j,span,layout⟩ := here.path.kept here.book seq
  rw [stable _ rfl] at span
  obtain ⟨k,before,rest⟩ := cut span
  cases uniqueEnd here.span before
  exact ⟨rfl,j,rest,layout⟩

theorem Spot.skipped (here : Spot c bs l pre off i rank (hops+1))
    (seq : bs = front ++ ⟨l,pre ++ xs⟩ :: tail) :
    pre = [] ∧ i = off ∧ ∃ op k, xs = [op] ∧ localJump c.fn.native.id op = some k ∧
      Trail c bs k off rank hops := by
  obtain ⟨op,k,eq,jump,later⟩ := here.path.skipped here.book seq
  change pre ++ xs = [op] at eq
  cases pre with
  | nil => exact ⟨rfl,here.span.empty,op,k,eq,jump,later⟩
  | cons a rest =>
    cases (List.cons.inj eq).1
    rw [(here.plain _ (.head _)).ordinary _] at jump
    contradiction

end LambekX86Proof.Flat.Stitch.Listing
