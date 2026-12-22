import LambekBackend.Native.ValMach
import LambekSpec.VerifyProps

/-! Mask a single entry in a sparse table. Compare the path followed by
clearAt with the path of a singleton table, using the index laws. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify.Table
open LambekBackend.ValMach (Ctx)
open LambekSpec.Verify (Table)

variable {α : Type}

private theorem nilRead (j n) : Table.read (α := α) j n .nil = none := by cases n <;> rfl

theorem clearRead (j k n m) (t : Table α) :
    Table.read j m (Ctx.clearAt k n t) =
      if (Table.read j m (insertAt k () n .nil)).isSome then none else Table.read j m t := by
  induction n generalizing t m with
  | zero =>
    cases m <;> cases t <;> simp only [Ctx.clearAt,insertAt,Table.read,Option.isSome_some,
      Option.isSome_none,↓reduceIte,Bool.false_eq_true,ite_self,nilRead]
  | succ n ih =>
    cases m with
    | zero =>
      cases t <;> cases hb : k.testBit n <;>
        simp only [Ctx.clearAt,insertAt,Table.read,hb,↓reduceIte,Bool.false_eq_true,
          Option.isSome_none]
    | succ m =>
      cases t <;> cases ha : j.testBit m <;> cases hb : k.testBit n <;>
        simp only [Ctx.clearAt,insertAt,Table.read,ha,hb,↓reduceIte,Bool.false_eq_true,
          ih,Option.isSome_none,ite_self,nilRead]

theorem clearGet (t : Table α) (j k) :
    (Ctx.clear t k).get j = if j = k then none else t.get j := by
  unfold Ctx.clear Table.get
  rw [clearRead]
  change (if ((Table.nil.put k ()).get j).isSome then none else t.get j) = _
  by_cases eq : j = k
  · rw [eq,get_put_same,ite_eq_left (Eq.refl k)]; rfl
  rw [get_put_ne _ _ eq,ite_eq_right eq]
  simp only [Table.get,nilRead,Option.isSome_none,Bool.false_eq_true,↓reduceIte]

theorem independentRead (j k m) (t : Table MSSAInstr) :
    Table.read j m (Ctx.independent k t) =
      (Table.read j m t).filter fun op => !op.defs.contains k && !op.uses.contains k := by
  induction m generalizing t with
  | zero => cases t <;> rfl
  | succ m ih => cases t <;> cases ha : j.testBit m <;>
      simp only [Ctx.independent,Table.read,ha,↓reduceIte,Bool.false_eq_true,ih] <;> rfl

theorem forgetFact {c : Ctx} {j k : Nat} {op : MSSAInstr}
    (get : (c.forget k).facts.get j = some op) :
    j ≠ k ∧ c.facts.get j = some op ∧ k ∉ op.defs ∧ k ∉ op.uses := by
  change Table.read _ _ (Ctx.independent _ _) = _ at get
  rw [independentRead] at get
  change ((Ctx.clear c.facts k).get j).filter _ = _ at get
  rw [clearGet] at get
  split at get <;> try contradiction
  rename_i ne
  simp [Option.filter_eq_some_iff] at get
  exact ⟨ne,get.1,get.2⟩

end LambekX86Proof.ValMach
