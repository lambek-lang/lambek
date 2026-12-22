import LambekX86Proof.ValFlatAnchoredAssignments
import LambekX86Proof.ValFlatTemplatesAluFrame

/-! A scalar definition produces at most one save. Only a spill has a
physical write after the instruction itself. -/
namespace LambekX86Proof.Flat.Stitch.Hint
open LambekBackend RegAlloc

variable {view : ElfView} {m : MSSAProg} {pt : Point} {c : NativeLower.Ctx}
  {xs : NativeLower.Code} {x : Nat} {r : X86Reg} {fn : MSSAFunc}

abbrev saves (c : NativeLower.Ctx) :=
  NativeLower.concat c.outs fun (x,r) => NativeLower.saveCode c x r

theorem scalarSpill {k bank w}
    (ok : checkFlatX86 view m = true) (mem : fn ∈ m.funcs)
    (home : (homes fn)[x]?.join = some (.spill k bank w)) : bank = .gpr := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checkFlatX86_alloc ok)).2 fn mem
  have v3 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  simp only [V3.valid,Bool.and_eq_true] at v3
  have hit := List.all_eq_true.mp v3.1.1.2 _ (homeMember home)
  simp only [V3.homeOK,Bool.and_eq_true,beq_iff_eq,scalarClass ok mem] at hit
  exact hit.1

inductive Output (fn : MSSAFunc) (fr : NativeLower.Frame) (x : Nat) (r : X86Reg) :
    NativeLower.Code → Prop
  | resident (home : (homes fn)[x]?.join = some (.reg (.x86Gpr r))) : Output fn fr x r []
  | remat (q : RematRecipe) (home : (homes fn)[x]?.join = some (.remat q)) : Output fn fr x r []
  | spill (k off : Nat) (w : LambekSpec.SimdWidth) (home : (homes fn)[x]?.join = some (.spill k .gpr w))
      (atSlot : fr.spills[k]? = some off) :
      Output fn fr x r [.x (.storeMem .u64 .rsp off r)]

namespace Assignments
variable (asgn : Assignments c pt)
include asgn

theorem empty (skip : ∀ x ∈ pt.defs, regAt c.h x ≠ none) : c.outs = [] := by
  cases h : c.outs with
  | nil => rfl
  | cons pair tail =>
    obtain ⟨x,g⟩ := pair
    obtain ⟨hit,no,_⟩ := asgn.outputs.assigned x g (h ▸ List.Mem.head _)
    exact (skip _ hit no).elim

theorem noSave (defs : pt.defs = []) (lower : saves c = .ok xs) : xs = [] := by
  rw [saves,asgn.empty (by simp [defs])] at lower
  exact (Except.ok.inj lower).symm

theorem saved (ok : checkFlatX86 view m = true) (mem : c.f ∈ m.funcs)
    (defs : pt.defs = [x]) (reg : c.reg x true = .ok (.x86Gpr r))
    (lower : saves c = .ok xs) : Output c.f c.fr x r xs := by
  rw [NativeLower.Ctx.reg] at reg
  cases atReg : regAt c.h x with
  | some g =>
    rw [atReg] at reg
    cases reg
    have skip : ∀ u ∈ pt.defs, regAt c.h u ≠ none := by simp [defs,atReg]
    rw [saves,asgn.empty skip] at lower
    cases lower
    exact .resident (asgn.home ▸ resident atReg)
  | none =>
    obtain ⟨g,out⟩ := asgn.one _ defs atReg
    simp [atReg,out,pure,Except.pure] at reg
    subst g
    rw [saves,out,NativeLower.concat,List.mapM_cons] at lower
    obtain ⟨_,save,done⟩ := Alu.bindOk lower
    cases done
    dsimp only at save
    rw [NativeLower.saveCode] at save
    cases home : c.h[x]?.join with
    | none => rw [home] at save; contradiction
    | some loc =>
      rw [home] at save
      have slot : (homes c.f)[x]?.join = some loc := asgn.home ▸ home
      cases loc with
      | reg g => simp [regAt,home] at atReg
      | remat q => cases save; exact .remat q slot
      | spill k bank w =>
        cases scalarSpill ok mem slot
        obtain ⟨code,emit,more⟩ := Alu.bindOk save
        cases more
        obtain ⟨n,find,more⟩ := Alu.bindOk emit
        cases more
        apply Output.spill k n w slot
        change c.spill k = .ok n at find
        unfold NativeLower.Ctx.spill at find
        split at find <;> cases find; assumption

end Assignments
end LambekX86Proof.Flat.Stitch.Hint
