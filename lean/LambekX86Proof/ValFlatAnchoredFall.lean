import LambekX86Proof.ValFlatAnchoredSpot

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow Ctrl
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {bs tail pre : List NativeBlock} {c : Alu.Context} {i j k l off rank : Nat}
  {xs : NativeLower.Code} {v : V} {b : NativeBlock}

private theorem nextIn {fn : Nat}
    (next : (planFor fn bs tail).next = some k) :
    ∃ ys z zs, tail = ys ++ z :: zs ∧ z.id = k := by
  change (tail.foldr (emit fn (links fn bs) bs.length) []).head?.map NativeBlock.id = some k at next
  induction tail with
  | nil => contradiction
  | cons hd tail ih =>
    rw [List.foldr_cons,emit] at next
    split at next
    · obtain ⟨ys,z,zs,eq,id⟩ := ih next
      exact ⟨hd::ys,z,zs,congrArg (hd :: ·) eq,id⟩
    exact ⟨[],hd,tail,rfl,Option.some.inj next⟩

theorem fallTrail (seq : bs = pre ++ b :: tail)
    (next : (planFor c.fn.native.id bs tail).next =
      some ((planFor c.fn.native.id bs tail).dest k))
    (target : Target c ((planFor c.fn.native.id bs tail).dest k) off) :
    ∃ r h, r < tail.length ∧ Trail c bs k off r h := by
  let fn := c.fn.native.id
  let dest := (planFor fn bs tail).dest k
  obtain ⟨ys,z,zs,within,hid⟩ := nextIn next
  have full : bs = (pre ++ b::ys) ++ z::zs := by rw [seq,within,List.append_assoc]; rfl
  obtain ⟨chain,stop⟩ := normal fn bs k
  have extend {a d} (chain : Chain fn bs a d) (last : Trail c bs d off zs.length 0) :
      ∃ h, Trail c bs a off zs.length h := by
    induction chain with
    | refl => exact ⟨_,last⟩
    | step mem jump _ ih =>
      obtain ⟨_,t⟩ := ih last
      exact ⟨_,.skip mem jump t⟩
  have path : Trail c bs dest off zs.length 0 := by
    change z.id = dest at hid
    rw [← hid]
    exact .here full (by rw [hid]; exact stop) (by rw [hid]; exact target.1)
  obtain ⟨h,trail⟩ := extend chain path
  exact ⟨_,h,by rw [within,List.length_append,List.length_cons]; omega,trail⟩

theorem Straight.finishJump (plain : Straight xs) (p : Plan) (k : Nat) :
    p.finish (xs ++ [.x (.jmp (p.fn,k))]) =
      xs ++ (if p.next = some (p.dest k) then [] else [.x (.jmp (p.fn,p.dest k))]) := by
  simp only [Plan.finish,Plan.map,List.map_append,plain.map,List.map_cons,List.map_nil,jump_to]
  cases p.next with
  | none => simp [Plan.dest]
  | some d =>
    by_cases eq : p.dest k = d
    · subst d
      simp only [Plan.dest,drop_jump,↓reduceIte,List.append_nil]
    have jump : ((xs ++ [NativeInstr.x (.jmp (p.fn,p.dest k))]).getLast? >>= localJump p.fn) =
        some (p.dest k) := by
      rw [List.getLast?_append]
      change (if p.fn == p.fn then some (p.dest k) else none) = _
      simp
    dsimp only
    unfold Plan.dest at eq jump ⊢
    rw [fall_eq,jump]
    simp only [beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,↓reduceIte,Option.some.injEq,
      Ne.symm eq,List.reverse_append,List.reverse_singleton,List.singleton_append]
    split <;> first | rfl | contradiction | skip
    rename_i c f n rest rev
    have mem : NativeInstr.x (.jcc c (f,n)) ∈ xs := by
      apply List.mem_reverse.mp
      rw [(List.cons.inj rev).2]
      exact .head _
    exact ((plain _ mem).straight trivial).elim
    all_goals rename_i bad; cases bad

end LambekX86Proof.Flat.Stitch.Listing
