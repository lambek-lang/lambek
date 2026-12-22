import LambekX86Proof.ValMachPackTypes
import LambekX86Proof.ValMachTyped

/-! The strict index bound justifies both subtractions in splitIndex. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a b d m j i n : Nat} {x y : Verify.Ctx} {env : Verify.Env} {r : RawState}
  {c : Ctx} {p : Prog} {f : Func} {e : Expr} {k w : UInt64}

theorem idxTypes (ok : Verify.memory env x (.splitIdxPos a b d m j i n) = some y) :
    ∃ stride lo hi, x.val n = some (.len stride lo hi) ∧ x.val i = some (.idx stride lo hi) ∧
      Segment x y [a,b,d] ∧ y.val a = some (.len stride lo (.var m)) ∧
      y.val b = some (.isOne stride (.var m) (.var j)) := by
  obtain ⟨t,get,ok⟩ := option_bind_some ok
  cases t <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,ok⟩ := option_bind_some ok
  obtain ⟨z,fresh,ok⟩ := option_bind_some ok
  let t := if x.stackPos.contains lo.baseVar || x.stackPos.contains hi.baseVar then
      {z with stackPos := m :: j :: z.stackPos} else z
  have frame : Frame x t := by
    have old := Frame.fresh fresh
    unfold t
    split <;> exact {old with}
  change t.bindVs [a,b,d] [.len stride lo (.var m), .isOne stride (.var m) (.var j),
    .len stride (.var j) hi] = some y at ok
  have seg := (Segment.bind ok).before frame
  have ids := seg.names
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,one,ok⟩ := option_bind_some ok
  obtain ⟨_,two,ok⟩ := option_bind_some ok
  obtain ⟨_,three,ok⟩ := option_bind_some ok
  cases ok
  refine ⟨_,_,_,get,of_decide_eq_true (guarded chk),seg,?_,?_⟩
  · rw [Verify.Ctx.bindV_val_ne three (by omega : a ≠ d),
      Verify.Ctx.bindV_val_ne two (by omega : a ≠ b)]
    exact Verify.Ctx.bindV_val_same one
  rw [Verify.Ctx.bindV_val_ne three (by omega : b ≠ d)]
  exact Verify.Ctx.bindV_val_same two

theorem Typed.indexBound (typed : Typed p r c env f x)
    (pc : r.expr = .step (.mem (.splitIdxPos a b d m j i n)) e)
    (cut : RawMachine.word r i = some k) (len : RawMachine.word r n = some w) :
    k.toNat < w.toNat := by
  obtain ⟨_,ok⟩ := typed.checked
  rw [pc,Verify.verifyExpr] at ok
  obtain ⟨_,act,_⟩ := option_bind_some ok
  rw [Verify.step] at act
  obtain ⟨_,_,_,tn,ti,_⟩ := idxTypes act
  obtain ⟨_,_,_,sat⟩ := typed.sat
  obtain ⟨v,hv,sv⟩ := sat _ _ ti
  obtain ⟨u,hu,su⟩ := sat _ _ tn
  rw [RawMachine.word,hv] at cut
  rw [RawMachine.word,hu] at len
  cases u <;> try contradiction
  cases v <;> try contradiction
  cases cut
  cases len
  obtain ⟨count,⟨b,hb,last,pos,_⟩,le⟩ := sv
  obtain ⟨_,first,last',_,_⟩ := su
  cases Option.some.inj (first.symm.trans hb)
  have same := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  subst count
  exact le

end LambekX86Proof.ValMach
