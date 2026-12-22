import LambekX86Proof.ValMachOffset

/-! Scratch registers occupy successive intervals of the validator
cursor. Sibling branches inherit the high water mark of earlier arms. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekBackend.ValMach

variable {c t : Ctx} {u z : Cursor} {q : NarrowCond} {i : Nat} {b : Bool}
  {e : Expr} {m : MSSAExpr} {a : MachCond}

theorem offsetCursor {p n s d} (ok : c.offset u p n s d = (t,z)) : u.tmp ≤ z.tmp := by
  unfold Ctx.offset at ok
  dsimp only at ok
  split at ok
  · cases ok; exact Nat.le_refl _
  let scale := scaledIndex c (c.reg n) s
  change (if [1,2,4,8].contains scale.2 then (c.add (.leaAddr (.sib (c.reg p) scale.1 scale.2 0) d),u)
    else ((c.add (.aluImm .mul .u64 (.ofNat s) (c.reg n) u.tmp)).add
      (.alu .add .u64 (c.reg p) u.tmp d),{u with tmp := u.tmp+1})) = (t,z) at ok
  split at ok <;> cases ok
  · exact Nat.le_refl _
  exact Nat.le_succ _

theorem stepCursor {instr} (ok : c.step u instr = some (t,z)) : u.tmp ≤ z.tmp := by
  cases instr with
  | pure =>
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok; exact Nat.le_refl _
  | ghost g => cases g <;> cases ok <;> exact Nat.le_refl _
  | effect op => cases op <;> cases ok <;> exact Nat.le_refl _
  | mem op =>
    cases op <;> rw [Ctx.step] at ok
    all_goals first
      | exact offsetCursor (Option.some.inj ok)
      | cases ok; exact Nat.le_refl _
      | cases ok; exact Nat.le_succ _
      | obtain ⟨_,_,ok⟩ := option_bind_some ok
        cases ok; exact Nat.le_refl _
      | iterate 3 obtain ⟨_,_,ok⟩ := option_bind_some ok
        cases ok; exact Nat.le_refl _
      | iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
        cases ok; exact Nat.le_refl _
      | skip
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    split at ok <;> try (cases ok; exact Nat.le_refl _)
    all_goals try split at ok
    all_goals cases ok <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

theorem entryCursor (ok : c.entry u q i b = some (t,z)) : u.tmp ≤ z.tmp := by
  cases b <;> cases q <;> simp only [Ctx.entry.eq_def,↓reduceIte,Bool.false_eq_true,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  all_goals try (obtain ⟨_,rfl⟩ := ok; exact Nat.le_refl _)
  all_goals try (obtain ⟨_,_,_,rfl⟩ := ok; exact Nat.le_refl _)
  all_goals try (obtain ⟨_,_,ok⟩ := ok; contradiction)
  all_goals try contradiction
  case true.brLtIdx =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
    cases h : (i == 1) <;> simp only [h,↓reduceIte,Bool.false_eq_true,Option.some.injEq,Prod.mk.injEq] at ok <;>
      rw [← ok.2] <;> exact Nat.le_add_right ..
  case false.brMatch | true.brMatch =>
    rename_i specs
    cases specs <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
    all_goals first
      | obtain ⟨_,rfl⟩ := ok; exact Nat.le_refl _
      | obtain ⟨_,_,_,_,_,_,_,rfl⟩ := ok; exact Nat.le_refl _
  all_goals try obtain ⟨_,_,ok⟩ := ok
  all_goals split at ok
  all_goals simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ok
  all_goals first
    | obtain ⟨_,rfl⟩ := ok; exact Nat.le_refl _
    | obtain ⟨_,_,_,rfl⟩ := ok; exact Nat.le_refl _

theorem testCursor (ok : c.test u q i = some (t,z,a)) : u.tmp ≤ z.tmp := by
  cases q <;> simp only [Ctx.test,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  all_goals try (obtain ⟨_,rfl,_⟩ := ok; first | exact Nat.le_refl _ | exact Nat.le_add_right ..)
  all_goals try contradiction
  all_goals obtain ⟨_,_,ok⟩ := ok
  all_goals try (obtain ⟨_,_,_,rfl,_⟩ := ok; exact Nat.le_refl _)
  all_goals split at ok
  all_goals try (obtain ⟨_,_,ok⟩ := option_bind_some ok)
  all_goals cases ok
  all_goals first | exact Nat.le_refl _ | exact Nat.le_succ _

end LambekX86Proof.ValMach
