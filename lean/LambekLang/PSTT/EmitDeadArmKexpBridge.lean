import LambekLang.PSTT.EmitDeadArmKexpRules
import LambekLang.PSTT.EmitDeadArmKexpExtract
import LambekLang.PSTT.ToKexpProof

namespace LambekLang.PSTT.EmitDeadArmKexp
open Lean LambekProof
local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩

/-- The arithmetic prelude packages a few Init lemmas under different
names. Use the same propositions from the proof base. The conditional
eliminators additionally permute their implicit arguments. -/
private def initLemma (e : E) : Option E := do
  let .const name us := e | none
  let ns := `LambekKexp.MfInitBase
  guard (ns.isPrefixOf name)
  let n := name.replacePrefix ns .anonymous
  if [`Nat.mod_le,`Nat.div_le_self,`Nat.succ_le_of_lt,`Nat.le_of_lt].contains n then
    return mkConst n us
  guard (n == `ite_pos || n == `ite_neg)
  let rule := if n == `ite_pos then ``ite_eq_left else ``ite_eq_right
  let α := ToKexp.localVar "type"
  let p := ToKexp.localVar "cond"
  let d := ToKexp.localVar "dec"
  let a := ToKexp.localVar "yes"
  let b := ToKexp.localVar "no"
  let h := ToKexp.localVar "proof"
  let hyp := if n == `ite_pos then p else mkApp (mkConst ``Not) p
  let args := [(α,mkSort 1),(p,mkSort 0),(d,mkApp (mkConst ``Decidable) p),(a,α),(b,α),(h,hyp)]
  return args.foldr (fun (x,t) z => ToKexp.lam x t z) (mkApp6 (mkConst rule us) p d h α a b)

/-- Discharge a first-order subgoal and specialize the resulting closed
proof at its free coordinates (first occurrence order), then its premises.
Only the specialized proof is supplied to the enclosing replay rule. -/
def specializeVC (v : ArithVC) (args : Array E) : Option E := do
  let term ← (dischargeArithVC v).toOption
  let h ← (ToKexp.proof 512 { ctx := {} } term).toOption
  let proof := h.replace initLemma
  guard (!proof.getUsedConstants.any (`LambekKexp.MfInitBase).isPrefixOf)
  return mkAppN proof args

/-- Each functional store preserves a pointwise upper bound by splitting
on index equality. The old read is justified at the quantified index. -/
def updateForest (buf idx val valid small : E) : Option E := do
  let i := ToKexp.localVar "index"
  let hi := ToKexp.localVar "inRange"
  let n := mkApp (mkConst ``AbsBuf.len) buf
  let old := mkApp2 (mkConst ``AbsBuf.get) buf i
  let v : ArithVC := ⟨[.lt (.var 0) (.var 1),.lt (.var 2) (.var 1)],
    .lt (.ite (.eq (.var 3) (.var 4)) (.var 0) (.var 2)) (.var 1)⟩
  let h ← specializeVC v #[val,n,old,i,idx,small,mkApp2 valid i hi]
  -- The ambient environment and hypothesis binders occur loose in the
  -- arguments. Lift them before introducing the two new binders.
  let t := mkApp2 (mkConst ``Nat.lt) i (n.liftLooseBVars 0 1)
  return ToKexp.lam i (mkConst ``Nat) (ToKexp.lam hi t (h.liftLooseBVars 0 2))

end LambekLang.PSTT.EmitDeadArmKexp
