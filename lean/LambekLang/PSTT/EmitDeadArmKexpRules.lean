import LambekProof.VCGenReplay
import LambekKexp.QuoteProg
import LambekLang.PSTT.ToKexpEncode

namespace LambekLang.PSTT.EmitDeadArmKexp
open Lean LambekSpec LambekProof Verify

local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩
deriving instance ToExpr for NomScope
deriving instance ToExpr for Ports
deriving instance ToExpr for Table
deriving instance ToExpr for Verify.Edit
deriving instance ToExpr for Verify.Scope
deriving instance ToExpr for Ctx
deriving instance ToExpr for Arm
deriving instance ToExpr for RawFuncTypes
deriving instance ToExpr for AExpr, APred
deriving instance ToExpr for ArithVC
deriving instance ToExpr for BufSpec
deriving instance ToExpr for FnSpecAnn
deriving instance ToExpr for LoopInvAnn
deriving instance ToExpr for LoopAnns
deriving instance ToExpr for DeadArmEntry
deriving instance ToExpr for VCGen.View
deriving instance ToExpr for VCGen.Val
deriving instance ToExpr for VCGen.Region
deriving instance ToExpr for VCGen.Store
deriving instance ToExpr for VCGenReplay.Leg

abbrev E := Lean.Expr

/-- Only theorem signatures are reflected at module build time. The running
emitter substitutes closed arguments into their de Bruijn telescopes. -/
private def levelCode : Level → Except String E
  | .zero => pure (mkConst ``Level.zero)
  | .succ u => return mkApp (mkConst ``Level.succ) (← levelCode u)
  | _ => throw "expected a closed numeral universe"

private def signature : E → Except String E
  | .const n us => do
    let mut ls := mkApp (mkConst ``List.nil [0]) (mkConst ``Level)
    for u in us.reverse do
      ls := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Level) (← levelCode u) ls
    return mkApp2 (mkConst ``mkConst) (toExpr n) ls
  | .app f x => return mkApp2 (mkConst ``mkApp) (← signature f) (← signature x)
  | .lit (.natVal n) => return mkApp (mkConst ``mkRawNatLit) (toExpr n)
  | .bvar i => return mkApp (mkConst ``mkBVar) (toExpr i)
  | .sort u => return mkApp (mkConst ``mkSort) (← levelCode u)
  | .mdata _ e => signature e
  | .lam _ t b _ =>
    return mkApp4 (mkConst ``mkLambda) (toExpr Name.anonymous) (mkConst ``BinderInfo.default)
      (← signature t) (← signature b)
  | .forallE _ t b _ =>
    -- Binder names and inferred argument markers are irrelevant for conversion.
    return mkApp4 (mkConst ``mkForall) (toExpr Name.anonymous) (mkConst ``BinderInfo.default)
      (← signature t) (← signature b)
  | e => throw s!"unsupported signature node {e}"

structure ReplayRule where
  name : Name
  type : E

elab "replayRule% " id:ident : term => do
  let n ← Elab.realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let .ok t := signature ci.type | throwError "cannot reflect {n}"
  return mkApp2 (mkConst ``ReplayRule.mk) (toExpr n) t

structure OutputState where
  root : Name
  builder : LambekKexp.KexpBuilder := .init
  proofs : List (ArithVC × E) := []

abbrev Emit := StateT OutputState (Except String)

def save (ty body : E) (thm := true) : Emit E := do
  let s ← get
  let n := s.root.str ("step" ++ toString s.builder.decls.size)
  let (_,builder) ← ToKexp.declare n ty body thm s.builder
  set {s with builder}
  return mkConst n

def reflArg := mkConst `_reflArg

def applyRule (rule : ReplayRule) (args : Array E) (inlineProof := false) : Emit E := do
  let mut ty := rule.type
  let mut actual := #[]
  for arg in args do
    let .forallE _ dom body _ := ty | throw s!"too many arguments to {rule.name}"
    if arg == reflArg then
      let some (t,_,rhs) := dom.eq? | throw s!"expected equality in {rule.name}"
      actual := actual.push (mkApp2 (mkConst ``Eq.refl [1]) (t.instantiateRev actual)
        (rhs.instantiateRev actual))
    else actual := actual.push arg
    ty := body
  let h := mkAppN (mkConst rule.name) actual
  if inlineProof then return h
  save (ty.instantiateRev actual) h

def requireSome {α : Type} (x : Option α) : Emit α := do
  let some v := x | throw "invalid verifier or VCGen transition"
  return v

end LambekLang.PSTT.EmitDeadArmKexp
