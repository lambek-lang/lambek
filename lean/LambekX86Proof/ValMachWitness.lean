import LambekX86Proof.ValMachMeasureReplay

/-! A successful binary predicate can introduce an erased proof.
The witness gets a source register, while neither edge needs a move. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {p : Prog} {x last : Verify.Ctx} {env : Verify.Env} {f : Func}
  {es : List Expr} {d : Nat} {q : NarrowCond} {c : Ctx} {r : RawState}

theorem witnessInfo {ty : Verify.V}
    (valid : Verify.verifyExpr env f x (.branch q es) = some last)
    (trace : Traced env f c x (.branch q es))
    (shape : ∀ e ∈ es, ScalarTree e)
    (nar : Verify.narrow env x es.length q = some (x,specs d ty))
    (zero : ty.isZeroSlot = true)
    (entry : ∀ {t : Ctx} {u k erased j}, t.entry u q k erased = some j → j = (t,u))
    (test : ∀ {k y}, RawMachine.narrow p c.ft {} r q = some (k,y) →
      ∃ flag, RawMachine.binary r flag d .zeroSlot = some (k,y) ∧
        TestInfo p c x r q (es.length-1) (MachCond.arm flag)) :
    BranchInfo p c env f x last r q es := by
  intro k y e get narrow
  obtain ⟨flag,run,cond⟩ := test narrow
  rw [Verify.verifyExpr] at valid
  obtain ⟨_,check,valid⟩ := option_bind_some valid
  rw [nar] at check
  cases check
  obtain ⟨_,fold,arms⟩ := option_bind_some valid
  obtain ⟨fresh,sz⟩ := specsReserve fold
  obtain ⟨mem,l,b,le,upper,good,loop,checkedAt⟩ :=
    (armsSize arms (fun e mem => (shape e mem).grows)).2 _ e get
  have tr := fun ft => fun h : TypeReplay.CheckedExpr env f ft x (.branch q es) =>
    checkedAt ft (branchTrace nar fold h)
  have hidden : c.runtime d = false := by
    obtain ⟨ft,eq,atTest⟩ := trace
    cases branchTrace nar fold atTest with
    | cons _ act body _ _ =>
      have hit := activateMember (i := d) (t := ty) act (.head _)
        (by rw [activateSize act,sz]; exact Nat.lt_succ_self _) (by simp)
      simp [Ctx.runtime,← eq,FuncTypes.toRaw_valTy,body.agrees.values _ _ hit,zero]
  rw [sz] at le
  have grow : x.vs.size ≤ l.vs.size := Nat.le_trans (Nat.le_of_eq fresh.symm) (Nat.le_of_lt le)
  cases flag <;> cases run <;>
    refine ⟨mem,l,b,upper,good,loop.trans (reserveLoop fold),tr,rfl,rfl,?_,cond⟩
  · intro t u z b erased _ _ _ en
    cases entry en
    exact ⟨rfl,Batch.grow r t grow⟩
  intro t u z b erased same _ _ en
  cases entry en
  refine ⟨rfl,Batch.proof (Nat.le_of_eq fresh.symm) le ?_⟩
  unfold Ctx.runtime
  rw [same.ft]
  exact hidden

end LambekX86Proof.ValMach
