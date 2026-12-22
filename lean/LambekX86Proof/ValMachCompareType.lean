import LambekX86Proof.ValMachPackTypes
import LambekX86Proof.ValMachTyped

/-! The strict index bound justifies both subtractions in splitIndex. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a b d m j i n : Nat} {x y : Verify.Ctx} {env : Verify.Env} {r : RawState}
  {c : Ctx} {p : Prog} {f : Func} {e : Expr} {k w : UInt64}

def compareArms (rem stride j : Nat) (hi : PosExpr) : List Verify.Arm :=
  let arm : Verify.Arm := {vs := [(rem,.idx stride (.var j) hi)]}
  [arm,{},{arm with shared := true}]

variable {rem other count : Nat} {arms : List Verify.Arm}

theorem compareType (ok : Verify.narrow env x count (.brLtIdx i other n m j a b d rem) = some (y,arms)) :
    ∃ stride lo hi, x.val n = some (.len stride lo hi) ∧ x.val i = some (.idx stride lo hi) ∧
      x.val other = some (.idx stride lo hi) ∧ Segment x y [a,b,d] ∧
      arms = compareArms rem stride j hi ∧ y.val b = some (.isOne stride (.var m) (.var j)) := by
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
  obtain ⟨_,bind,ok⟩ := option_bind_some ok
  cases ok
  change t.bindVs [a,b,d] [.len stride lo (.var m), .isOne stride (.var m) (.var j),
    .len stride (.var j) hi] = some _ at bind
  have seg := (Segment.bind bind).before frame
  have ids := seg.names
  simp only [List.range'_succ,List.length_cons,List.length_nil,List.cons.injEq] at ids
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨_,two,bind⟩ := option_bind_some bind
  obtain ⟨_,three,bind⟩ := option_bind_some bind
  cases bind
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (guarded chk)
  refine ⟨_,_,_,get,of_decide_eq_true left,of_decide_eq_true right,seg,rfl,?_⟩
  rw [Verify.Ctx.bindV_val_ne three (by omega : b ≠ d)]
  exact Verify.Ctx.bindV_val_same two

end LambekX86Proof.ValMach
