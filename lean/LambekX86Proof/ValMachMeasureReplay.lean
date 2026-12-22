import LambekX86Proof.ValMachTest
import LambekX86Proof.ValMachArmBase
import LambekX86Proof.ValMachRefine
import LambekX86Proof.ValMachMeasureInfo

/-! Dispatch with a batch of new arm definitions. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr checkArms)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r y : RawState} {s : MSSAState}
  {c t : Ctx} {x l : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {e : Expr} {plan : CertLivePlan}
  {es : List Expr} {j d k : Nat} {q : NarrowCond}

def BranchInfo (p : Prog) (c : Ctx) (env : Verify.Env) (f : Func) (x : Verify.Ctx)
    (last : Verify.Ctx) (r : RawState) (q : NarrowCond) (es : List Expr) : Prop :=
  ∀ {k y e}, listGet es k = some e → RawMachine.narrow p c.ft {} r q = some (k,y) →
  e ∈ es ∧ ∃ (l b : Verify.Ctx), b.vs.size ≤ last.vs.size ∧ Verify.verifyExpr env f l e = some b ∧ targets l = targets x ∧
    (∀ ft, TypeReplay.CheckedExpr env f ft x (.branch q es) → TypeReplay.CheckedExpr env f ft l e) ∧
    y.funcId = r.funcId ∧ y.ioLog = r.ioLog ∧
    (∀ {t u z d erased}, SameSite c t → Aliases t r → ArmBase x l t → t.entry u q k erased = some (d,z) →
      z = u ∧ Batch x t r l d y) ∧
    TestInfo p c x r q (es.length-1) k

theorem Measure.branch (sh : Measure q j) (trace : Traced env f c x (.branch q es))
    (valid : Verify.verifyExpr env f x (.branch q es) = some l)
    (shape : ∀ e ∈ es, ScalarTree e) : BranchInfo p c env f x l r q es := by
  intro k y e get nar
  obtain ⟨mem,l',b,upper,lim,good,loop,armTrace⟩ := sh.info trace valid get shape
  obtain ⟨id,ioEq,arm,cond,test,pred⟩ := sh.step lim nar
  exact ⟨mem,l',b,upper,good,loop,armTrace,id,ioEq,fun same _ _ => arm same,plainTest ⟨cond,
    fun u => test u _,fun v _ => pred v⟩⟩

end LambekX86Proof.ValMach
