import LambekX86Proof.ValMachPredicate

/-! Combine the selected binary comparison with the representation change
of the arm binder, including a certified arm with no materialized test. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr checkArms)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r y : RawState} {s : MSSAState}
  {c t : Ctx} {x l : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {e : Expr} {plan : CertLivePlan}
  {es : List Expr} {j d k : Nat} {q : NarrowCond}

theorem Taken.change (take : Taken c r j d k y) (same : SameSite c t) : Taken t r j d k y := by
  unfold Taken refined Ctx.runtime at *
  rw [same.ft]
  exact take

theorem Taken.id (take : Taken c r j d k y) : y.funcId = r.funcId ∧ y.ioLog = r.ioLog := by
  rcases take with ⟨_,_,_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem SameSite.trans {b} (h : SameSite c t) (next : SameSite t b) : SameSite c b :=
  ⟨next.ft.trans h.ft,next.fid.trans h.fid,next.path.trans h.path,next.plan.trans h.plan,next.image.trans h.image⟩

end LambekX86Proof.ValMach
