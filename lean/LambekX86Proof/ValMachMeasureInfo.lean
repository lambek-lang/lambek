import LambekX86Proof.ValMachMeasureStep
import LambekX86Proof.ValMachShape
import LambekX86Proof.ValMachPayload

/-! Connect the arm reservation to the type of the erased witness at
the chosen occurrence. The verifier may have checked earlier arms first. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify
open LambekSpec.TypeReplay

variable {env : Env} {x y : Ctx} {f : Func} {ft : FuncTypes}
  {j k : Nat} {q : NarrowCond} {es : List Expr} {e : Expr} {arms : List Arm}
  {c : LambekBackend.ValMach.Ctx}

theorem armContext (trace : CheckedArms env f ft x es arms) (pick : listGet es k = some e)
    (shape : ∀ a ∈ es, ScalarTree a) :
    ∃ a b l, listGet arms k = some a ∧ activate b a = some l ∧
      x.vs.size ≤ l.vs.size ∧ CheckedExpr env f ft l e := by
  induction es generalizing k x arms with
  | nil => cases k <;> cases pick
  | cons head es ih =>
    cases trace with
    | cons _ act body valid rest =>
      cases k with
      | zero =>
        cases pick
        exact ⟨_,_,_,rfl,act,Nat.le_of_eq (activateSize act).symm,body⟩
      | succ k =>
        obtain ⟨a,b,l,get,run,le,checked⟩ := ih (k := k) rest pick (fun t m => shape t (.tail _ m))
        have grow := (shape _ (.head _)).grows valid
        rw [activateSize act] at grow
        rw [unwindSize] at le
        exact ⟨a,b,l,get,run,Nat.le_trans grow le,checked⟩

theorem armUnique {a : Arm} (get : listGet arms k = some a)
    (nd : (arms.flatMap (fun t => t.vs.map Prod.fst)).Nodup) :
    (a.vs.map Prod.fst).Nodup := by
  induction arms generalizing k with
  | nil => cases k <;> cases get
  | cons t ts ih =>
    rw [List.flatMap_cons] at nd
    cases k with
    | zero => cases get; exact (List.nodup_append.mp nd).1
    | succ k => exact ih get (List.nodup_append.mp nd).2.1

theorem Measure.info (sh : Measure q j)
    (trace : Traced env f c x (.branch q es)) (valid : verifyExpr env f x (.branch q es) = some y)
    (pick : listGet es k = some e) (shape : ∀ a ∈ es, ScalarTree a) :
    e ∈ es ∧ ∃ (l b : Ctx), b.vs.size ≤ y.vs.size ∧ Limits q j k x l c ∧ verifyExpr env f l e = some b ∧ targets l = targets x ∧
      ∀ ft, CheckedExpr env f ft x (.branch q es) → CheckedExpr env f ft l e := by
  rw [verifyExpr] at valid
  obtain ⟨⟨_,arms⟩,nar,valid⟩ := option_bind_some valid
  obtain ⟨rfl,lt,pos,full,ids,heads⟩ := sh.types nar
  obtain ⟨a,fold,valid⟩ := option_bind_some valid
  obtain ⟨fresh,size⟩ := reserved fold full
  have nd : (arms.flatMap (fun t => t.vs.map Prod.fst)).Nodup := by
    rw [fresh]; exact List.nodup_range' ..
  rw [ids] at fresh size
  obtain ⟨mem,l,b,le,upper,body,same,tr⟩ := (armsSize valid (fun e m => (shape e m).grows)).2 k e pick
  refine ⟨mem,l,b,upper,⟨lt,pos,fresh,by rw [← size]; exact le,?_⟩,body,
    same.trans (reserveLoop fold),fun ft h => tr ft (branchTrace nar fold h)⟩
  intro i eq
  obtain ⟨ft,types,atBranch⟩ := trace
  obtain ⟨arm,start,ctx,hit,act,bound,child⟩ := armContext (branchTrace nar fold atBranch) pick shape
  obtain ⟨ty,ps,vs,zero⟩ := heads k arm i hit eq
  have unique := armUnique hit nd
  have inside : i ∈ names q := by
    rw [← ids]
    exact List.mem_flatMap.mpr ⟨arm,memOfGet hit,by rw [vs]; exact .head _⟩
  have upper : i < ctx.vs.size := by
    rw [size] at bound
    rw [fresh] at inside
    obtain ⟨j,hj,h⟩ := List.mem_range'.mp inside
    simp only [Nat.one_mul] at h
    apply Nat.lt_of_lt_of_le _ bound
    rw [h]
    omega
  have get := activateMember (i := i) (t := ty) act (by rw [vs]; exact .head _) upper unique
  have declared := child.agrees.values _ _ get
  simp [LambekBackend.ValMach.Ctx.runtime,← types,FuncTypes.toRaw_valTy,declared,zero]

end LambekX86Proof.ValMach
