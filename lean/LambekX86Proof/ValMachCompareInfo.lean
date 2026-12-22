import LambekX86Proof.ValMachComparePorts
import LambekX86Proof.ValMachMeasureInfo

/-! The three arms share the same prefix and singleton witness. The
first strict ordering reserves the name reused by the other ordering. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekSpec.Verify

variable {x y : Ctx} {env : Env} {f : Func} {es : List Expr} {e : Expr}
  {i j n a b pre one post rem k : Nat} {c : LambekBackend.ValMach.Ctx}

theorem compareInfo (trace : Traced env f c x (.branch (.brLtIdx i j n a b pre one post rem) es))
    (valid : verifyExpr env f x (.branch (.brLtIdx i j n a b pre one post rem) es) = some y)
    (pick : listGet es k = some e) (shape : ∀ a ∈ es, ScalarTree a) :
    e ∈ es ∧ ∃ (l z : Ctx), z.vs.size ≤ y.vs.size ∧ verifyExpr env f l e = some z ∧
      targets l = targets x ∧
      (∀ ft, TypeReplay.CheckedExpr env f ft x (.branch (.brLtIdx i j n a b pre one post rem) es) →
        TypeReplay.CheckedExpr env f ft l e) ∧ Positions x l pre one post rem ∧
      c.runtime one = false ∧ i < x.vs.size ∧ j < x.vs.size ∧ n < x.vs.size := by
  rw [verifyExpr] at valid
  obtain ⟨⟨mid,_⟩,nar,valid⟩ := option_bind_some valid
  obtain ⟨_,_,_,tn,ti,tj,seg,rfl,wit⟩ := compareType nar
  obtain ⟨_,fold,valid⟩ := option_bind_some valid
  obtain ⟨mem,l,z,le,upper,body,same,tr⟩ := (armsSize valid (fun e m => (shape e m).grows)).2 k e pick
  refine ⟨mem,l,z,upper,body,same.trans ((reserveLoop fold).trans seg.ctrl),
    fun ft h => tr ft (branchTrace nar fold h),?_,?_,valBound ti,valBound tj,valBound tn⟩
  · rw [compareArms,List.foldlM_cons] at fold
    obtain ⟨first,head,tail⟩ := option_bind_some fold
    obtain ⟨nr,sz⟩ := reserveNames head rfl
    change [rem] = [mid.vs.size] at nr
    have last : rem = mid.vs.size := (List.cons.inj nr).1
    change first.vs.size = mid.vs.size + 1 at sz
    have grow := reserveSize tail
    have names := seg.names
    have size := seg.size
    simp only [List.length_cons,List.length_nil,
      List.range'_succ,List.cons.injEq] at names size
    constructor <;> omega
  obtain ⟨ft,eq,src⟩ := trace
  obtain ⟨_,_,_,ok,agree,_⟩ := src.branch_inv
  rw [nar] at ok
  cases ok
  simp [LambekBackend.ValMach.Ctx.runtime,← eq,FuncTypes.toRaw_valTy,agree.values _ _ wit,
    ValTy.isZeroSlot]

end LambekX86Proof.ValMach
