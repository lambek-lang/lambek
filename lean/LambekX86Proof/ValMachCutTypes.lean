import LambekX86Proof.ValMachFrame

/-! Binding the prefix and suffix lengths at the cut. -/
namespace LambekX86Proof.ValMach
open LambekSpec

variable {a b m i n : Nat} {x y : Verify.Ctx} {env : Verify.Env}

theorem splitTypes (ok : Verify.memory env x (.splitCut a b m i n) = some y) :
    ∃ stride lo hi u, x.val n = some (.len stride lo hi) ∧ x.val i = some (.cut stride lo hi) ∧
      Defines x u a (.len stride lo (.var m)) ∧ Defines u y b (.len stride (.var m) hi) ∧
      y.val a = some (.len stride lo (.var m)) := by
  obtain ⟨t,get,ok⟩ := option_bind_some ok
  cases t <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,ok⟩ := option_bind_some ok
  obtain ⟨z,fresh,ok⟩ := option_bind_some ok
  let t := if x.stackPos.contains lo.baseVar || x.stackPos.contains hi.baseVar then
      {z with stackPos := m :: z.stackPos} else z
  have frame : Frame x t := by
    have old := Frame.fresh fresh
    unfold t
    split <;> exact {old with}
  change (t.bindV a (.len stride lo (.var m)) >>= fun u =>
    u.bindV b (.len stride (.var m) hi) >>= fun u' => some u') = some y at ok
  obtain ⟨u,first,ok⟩ := option_bind_some ok
  obtain ⟨_,last,result⟩ := option_bind_some ok
  cases result
  have head := (Defines.bind first).before frame
  have tail := Defines.bind last
  have ne : a ≠ b := by rw [tail.fresh,head.size]; omega
  exact ⟨_,_,_,u,get,of_decide_eq_true (guarded chk),head,tail,
    (Verify.Ctx.bindV_val_ne last ne).trans head.get⟩

end LambekX86Proof.ValMach
