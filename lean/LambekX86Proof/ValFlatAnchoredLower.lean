import LambekX86Proof.ValFlatTransferStart
import LambekX86Proof.ValFlatPreserveExpr

/-! Recover the exact single body and its entry site from Validator B. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

private theorem scalarStep (r : Needs) (i : MSSAInstr) (ok : checkScalarInstr i = true) :
    (r.step .x86_64 i).dispatchVnni = r.dispatchVnni := by
  cases i <;> try first | rfl | contradiction
  case unop op _ _ => cases op <;> rfl
  case divConst _ _ _ _ sign _ _ => cases sign <;> rfl

variable {m : MSSAProg} (cs : Classes) (h : Homes)

mutual
private theorem scalarNeeds (env : Scope) (r : Needs) (e : MSSAExpr)
    (ok : checkScalarExpr m e = true) :
    (needsIn .x86_64 env cs h r e).dispatchVnni = r.dispatchVnni := by
  cases e <;> try rfl
  case tailCall k xs a => cases k <;> rfl
  case ret xs a => rw [needsIn]; unfold Needs.ret; split <;> rfl
  case step i n =>
    obtain ⟨single,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [needsIn,scalarNeeds env _ n rest,scalarStep r i single]
  case call k xs ds a n =>
    have rest : checkScalarExpr m n = true := by
      cases k <;> first | exact (Bool.and_eq_true_iff.mp ok).2 | contradiction
    rw [needsIn,scalarNeeds env _ n rest]
    rfl
  case jp j ps b n =>
    obtain ⟨body,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [needsIn,scalarNeeds _ _ n rest,scalarNeeds _ _ b body]
  case loop xs ps b =>
    rw [needsIn,scalarNeeds _ _ b ok]
    rfl
  case branch q es => rw [needsIn]; exact scalarArmNeeds env r es ok
  all_goals contradiction

private theorem scalarArmNeeds (env : Scope) (r : Needs) (es : List MSSAExpr)
    (ok : checkScalarArms m es = true) :
    (armNeeds .x86_64 env cs h r es).dispatchVnni = r.dispatchVnni := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [armNeeds,scalarArmNeeds env _ es tail,scalarNeeds env _ e head]
end

variable {view : ElfView} {l : FlatLayout} {fn : MSSAFunc} {f : FlatFunc}

theorem scalarVersion (ok : checkFlatX86 view m = true) (src : fn ∈ m.funcs) :
    (requirements m fn).dispatchBmi2 m.arch fn = false ∧
    (requirements m fn).dispatchVnni = false := by
  constructor
  · simp [Needs.dispatchBmi2,MSSAFunc.hasBmi2,(scalarFeats ok src).1]
  unfold requirements needs
  rw [(checkFlatX86_iff.mp ok).1,scalarNeeds _ _ _ _ _ (scalarFunc ok src).2.2.2]

theorem scalarLower (ok : checkFlatX86 view m = true) (layout : flatLayout view m = some l)
    (src : fn ∈ m.funcs) (dst : f ∈ l.funcs) (id : f.native.id = fn.id) :
    ∃ fr c s entry out,
      frame m.arch fn (requirements m fn) = .ok fr ∧
      f.native.frame = fr.spec ∧
      NativeLower.enter (initialCtx m fn fr) (Out.emit {} (prologue .x86_64 fr)) = .ok (c,s) ∧
      receive c (fn.params.map Prod.fst) fn.abi.args .incoming = .ok entry ∧
      NativeLower.expr (initialCtx m fn fr) {} (s.emit (hiddenSlot fn fr ++ entry)) fn.body =
        .ok out ∧
      s.site = 1 ∧ s.localDotTest = false ∧
      out.site = (initialCtx m fn fr).points.size ∧
      f.native.blocks = forwardJumps fn.id (completed out) := by
  obtain ⟨bmi,vnni⟩ := scalarVersion ok src
  have arch := (checkFlatX86_iff.mp ok).1
  obtain ⟨fr,c,s,entry,out,plan,spec,entered,recv,body,count,blocks⟩ :=
    singleVersion (lowerFunction layout src dst id) arch bmi vnni (checkFlatX86_noAvx2 ok layout dst)
  rw [arch] at entered
  obtain ⟨_,_,_,_,_,_,rfl⟩ := enterPoint entered
  exact ⟨fr,c,_,entry,out,plan,spec,entered,recv,body,rfl,rfl,count,blocks⟩

end LambekX86Proof.Flat.Stitch
