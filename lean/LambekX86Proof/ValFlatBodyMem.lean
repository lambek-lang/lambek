import LambekX86Proof.ValFlatBody
import LambekX86Proof.ValFlatTemplatesMem

/-! Recover the exact reload, operation and save sequence at a memory
or runtime site. The continuation starts on the same native block at
the next numbered MSSA expression. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc NativeLower

variable {m : MSSAProg} {fn : MSSAFunc} {fr : Frame} {avx : Bool}
  {ctx d : Ctx} {s start u : Out} {env : Scope} {op : MSSAInstr} {next : MSSAExpr}

theorem enteredTables (enter : NativeLower.enter ctx s = .ok (d,start)) :
    d.points = ctx.points ∧ d.h = ctx.h ∧ d.f = ctx.f ∧ d.fr = ctx.fr ∧ d.arch = ctx.arch ∧
    start.site = s.site+1 := by
  obtain ⟨_,_,hit,index,temps,_⟩ := enterPoint enter
  simp only [NativeLower.enter,hit,index,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    temps] at enter
  obtain ⟨_,_,endEq⟩ := bindResult enter
  obtain ⟨eq,rfl⟩ := Prod.mk.inj (Except.ok.inj endEq)
  rw [← eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem memoryParts (pos : Position m.arch fn (.step op next) s.site)
    (kind : Mem.Family op)
    (lower : NativeLower.expr {initialCtx m fn fr with avxActive := avx} env s
      (.step op next) = .ok u)
    (enter : NativeLower.enter {initialCtx m fn fr with avxActive := avx} s = .ok (d,start))
    (used : Mem.Materialized (Mem.clean d) op) :
    ∃ loads body stores avx',
      NativeLower.reloads (Mem.clean d) = .ok loads ∧
      NativeLower.simple (Mem.clean d) op = .ok body ∧ Mem.saves (Mem.clean d) = .ok stores ∧
      Position m.arch fn next start.site ∧
      NativeLower.expr {initialCtx m fn fr with avxActive := avx'} env
        (start.emit (loads ++ body ++ stores)) next = .ok u := by
  obtain ⟨pt,_,hit,site,_⟩ := enterPoint enter
  have indexed : (liveness m.arch fn)[s.site]? = some pt := by
    simpa only [initialCtx,List.getElem?_toArray] using hit
  obtain ⟨uses,defs,_,child⟩ := pos.step indexed
  obtain ⟨tables,_,_,_,_,number⟩ := enteredTables enter
  have point : d.points[start.site-1]? = some pt := by
    rw [tables,number,Nat.add_sub_cancel]
    exact hit
  have matchPt : (pt.site+1 != start.site || pt.defs != op.defs || pt.uses != op.uses) = false := by
    simp [site,number,defs,uses]
  rw [NativeLower.expr] at lower
  obtain ⟨⟨c,w⟩,atSite,run⟩ := bindResult lower
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (enter.symm.trans atSite))
  obtain ⟨out,step,rest⟩ := bindResult run
  obtain ⟨loads,body,stores,pre,middle,post,rfl⟩ :=
    Mem.stepParts kind used point matchPt step
  exact ⟨loads,body,stores,_,pre,middle,post,number.symm ▸ child,rest⟩

end LambekX86Proof.Flat.Stitch
