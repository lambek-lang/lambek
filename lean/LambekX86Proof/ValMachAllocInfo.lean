import LambekX86Proof.ValMachMeasureInfo
import LambekX86Proof.ValMachAllocate

/-! Reservation and arm selection for fallible cell allocation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekBackend.ValMach (checkExpr checkArms)

variable {env : Env} {x last : Ctx} {es : List Expr} {e : Expr}
  {c : LambekBackend.ValMach.Ctx} {f : Func}
  {size align minA cell lo hi len ptr al mem base k : Nat}

theorem cellInfo
    (valid : verifyExpr env f x
      (.branch (.brAllocCell size align minA cell lo hi len ptr al mem base) es) = some last)
    (trace : Traced env f c x (.branch (.brAllocCell size align minA cell lo hi len ptr al mem base) es))
    (shape : ∀ a ∈ es, ScalarTree a) (pick : listGet es k = some e) :
    e ∈ es ∧ ∃ (l b : Ctx), b.vs.size ≤ last.vs.size ∧ verifyExpr env f l e = some b ∧
    targets l = targets x ∧
    (∀ ft, TypeReplay.CheckedExpr env f ft x
      (.branch (.brAllocCell size align minA cell lo hi len ptr al mem base) es) →
      TypeReplay.CheckedExpr env f ft l e) ∧
    x.vs.size ≤ l.vs.size ∧ size < x.vs.size ∧
    (k = 0 → ∃ z, Segment x z [len,ptr,al] ∧ z.vs.size ≤ l.vs.size ∧ c.runtime al = false) := by
  rw [verifyExpr] at valid
  obtain ⟨⟨_,_⟩,nar,valid⟩ := option_bind_some valid
  obtain ⟨nt,_,rfl,rfl⟩ := cellTypes nar
  obtain ⟨z,fold,valid⟩ := option_bind_some valid
  obtain ⟨names,sz⟩ := cellNames fold
  obtain ⟨memE,l,b,le,upper,body,same,tr⟩ := (armsSize valid (fun e m => (shape e m).grows)).2 k e pick
  have ctrl := same.trans (reserveLoop fold)
  rw [sz] at le
  refine ⟨memE,l,b,upper,body,ctrl,fun ft h => tr ft (branchTrace nar fold h),
    by omega,valBound nt,?_⟩
  intro eq
  subst k
  obtain ⟨ft,ty,checked⟩ := trace
  have checkedArms := branchTrace nar fold checked
  cases checkedArms with
  | cons _ act head _ _ =>
    cases pick
    have length := activateSize act
    have unique : [len,ptr,al].Nodup := by rw [names]; exact List.nodup_range' ..
    have bound : al < z.vs.size := by
      simp only [List.range'_succ,List.cons.injEq] at names
      omega
    have hit := activateMember (i := al) (t := .align cell (.var lo) minA) act
      (.tail _ (.tail _ (.head _))) (by rw [length]; exact bound) unique
    have zero : c.runtime al = false := by
      simp [LambekBackend.ValMach.Ctx.runtime,← ty,FuncTypes.toRaw_valTy,head.agrees.values _ _ hit]
      rfl
    exact ⟨z,⟨names,sz,reserveLoop fold⟩,by rw [sz]; exact le,zero⟩

theorem cellChecked {u z m}
    (chk : checkExpr c u (.branch (.brAllocCell size align minA cell lo hi len ptr al mem base) es)
      m = some z) (plain : c.certified = none) :
    ∃ t ms, c.flush m = some (t,.step (.allocCell (t.reg size) (t.reg align) minA ptr)
      (.branch (.testNz ptr) ms)) ∧ t.available [t.reg size,t.reg align] = true ∧
      t.ready.get ptr = none ∧ checkArms t u
        (.brAllocCell size align minA cell lo hi len ptr al mem base) 0 es ms none = some z := by
  rw [checkExpr,plain] at chk
  dsimp only at chk
  obtain ⟨⟨t,me⟩,flush,chk⟩ := option_bind_some chk
  cases me <;> try contradiction
  case step i rest =>
    cases rest <;> try contradiction
    obtain ⟨_,gd,chk⟩ := option_bind_some chk
    have ok := guarded gd
    simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
    rw [ok.1.1.1,ok.2] at flush
    exact ⟨_,_,flush,ok.1.1.2,ok.1.2,chk⟩

end LambekX86Proof.ValMach
