import LambekX86Proof.ValFlatAnchoredCursor

/-! Obtain the allocation point, exact template, byte span, and residual
script in a single inversion of a scalar step. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc Ctrl

variable {ctx : Alu.Context} {fn : MSSAFunc} {fr : Frame} {c : Ctx} {pt : Point}
  {bs : List NativeBlock} {s : Out} {e : MSSAExpr} {op : MSSAInstr}
  {env : Scope} {off i rank hops : Nat}

def savesAt (fn : MSSAFunc) (s : Out) := (fn.shrinkWrap.saves.lookup s.site).getD []

theorem Script.step (h : ContextOK ctx.prog fn fr c) (mem : fn ∈ ctx.prog.funcs)
    (get : (liveness ctx.prog.arch fn)[s.site]? = some pt)
    (ordinary : pt.ordinary = true) (uses : pt.uses = op.uses)
    (defs : pt.defs = op.defs) (fixedAt : pt.constraint = fixed .x86_64 op false)
    (here : Cursor ctx bs s off i rank hops) (valid : checkScalarExpr ctx.prog (.step op e) = true)
    (script : Script bs c env s (.step op e)) :
    ∃ d new t j k ys xs, ContextOK ctx.prog fn fr d ∧ ContextOK ctx.prog fn fr new ∧
      Ordinary ctx.prog d pt op ∧ sequence fr true (savesAt fn s) = .ok ys ∧
      Print d op xs ∧ AtCode ctx i j ys ∧ AtCode ctx j k xs ∧
      t.site = s.site+1 ∧ Cursor ctx bs t off k rank hops ∧ Script bs new env t e := by
  obtain ⟨single,more⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨out,run,done⟩ := script
  rw [expr] at run
  obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult run
  dsimp only at run
  obtain ⟨dh,scalar,temps,ys,save,rfl⟩ := h.enter get atSite
  obtain ⟨t,code,next⟩ := bindResult run
  have point := dh.ordinary mem (List.mem_of_getElem? get) ordinary temps
  have opAt : Ordinary ctx.prog d pt op := ⟨point,dh.arch,uses,defs,fixedAt⟩
  obtain ⟨xs,print,rfl⟩ := printed single dh.cold (scalar ordinary) code
  have plain := (line opAt single print).straight
  have saved := Straight.saves (Shrink.atSite (checkFlatX86_sw ctx.valid)
    (checkFlatX86_iff.mp ctx.valid).1 mem s.site) save
  obtain ⟨k,span,after⟩ := Cursor.advance
    (t := ({s.emit ys with site := s.site+1} : Out).emit xs) here (saved.append plain) rfl rfl
    (by simp only [Out.emit,List.reverseAux_eq,List.reverse_append,List.append_assoc])
    (Keeps.expression more next) done
  obtain ⟨j,before,body⟩ := cut span
  exact ⟨_,_,_,_,_,_,_,dh,h.wide _,opAt,save,print,before,body,rfl,after,out,next,done⟩

end LambekX86Proof.Flat.Stitch.Listing
