import LambekX86Proof.ValMachShape
import LambekX86Proof.ValMachScratchBoundary

/-! A switch introduces no new value ports. The selected arm either
continues the current block or starts a block after a materialized test. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr checkArms)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r : RawState} {s t : MSSAState}
  {c d : Ctx} {x y : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {e : Expr} {plan : CertLivePlan}
  {es : List Expr} {j n k : Nat}

theorem cleared {W} {m : Model W} {v w b t e} (sc : Schedule m v c w b d t e) :
    d.pending = .nil ∧ d.effects = [] ∧ d.epoch = 0 := by
  induction sc with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | step _ _ _ ih => exact ih

end LambekX86Proof.ValMach
