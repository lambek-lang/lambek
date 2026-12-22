import LambekX86Proof.ValMachCall

/-! Enter the callee with fresh register files. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {env : Verify.Env} {plan : CertLivePlan} {f : Func} {ft : RawFuncTypes}
  {x : Verify.Ctx} {r : RawState} {s : MSSACore}

def unbound (env : Verify.Env) (plan : CertLivePlan) (f : Func) (ft : RawFuncTypes) :=
  {initialCtx env plan f ft with ready := .nil}

theorem formals (entry : ConcInit.EntryCtx env f x)
    (trace : Traced env f (initialCtx env plan f ft) x f.body) :
    Parameters (unbound env plan f ft) {} f.paramVals x := by
  obtain ⟨_,_,_,ports,top⟩ := entry
  obtain ⟨_,fresh,ports⟩ := option_bind_some ports
  obtain ⟨_,_,ports⟩ := option_bind_some ports
  obtain ⟨_,vs,cs⟩ := option_bind_some ports
  have finish := (Verify.Ctx.bindC_inv top).2.2.1.trans (capSize cs)
  refine ⟨_,_,?_,finish.symm,vs,?_⟩
  · have eq := congrArg Verify.Ctx.vs (Verify.Ctx.fresh_inv fresh).2.2
    exact eq
  intro j ty mem
  apply trace.values
  rw [Verify.Ctx.val,finish]
  suffices ∀ {a b : Verify.Ctx} {ps : ValPorts},
      ps.foldlM (fun t p => t.bindV p.1 p.2) a = some b →
      (j,ty) ∈ ps → b.val j = some ty from this vs mem
  intro a b ps run
  induction ps generalizing a with
  | nil => intro m; cases m
  | cons p ps ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨t,put,rest⟩ := option_bind_some run
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · exact bindOld (Verify.Ctx.bindV_val_same put) rest
    exact ih rest m

theorem noRegisters (r : RawState) (s : MSSACore) :
    Registers {} (unbound env plan f ft) {r with regs := .empty} {s with regs := .empty} := by
  refine ⟨⟨?_,?_⟩,Bound.initial rfl,⟨fun _ => 0,?_⟩,.empty rfl rfl,(by intro j _ val get; cases get),?_⟩
  · intro j
    left
    simp only [Ctx.reg,unbound,initialCtx,Ctx.bind,tableNil]
    rfl
  · intro j hit; cases hit
  · intro j a hit; cases hit
  intro v _
  refine ⟨?_,?_⟩
  · have h := initialFacts (env := env) (plan := plan) (f := f) (ft := ft) v
    exact {h with}
  intro i hit
  change (Verify.Table.nil : Verify.Table Unit).get i = some () at hit
  rw [tableNil] at hit
  cases hit

theorem enterRegisters {vs ws bs rs ts}
    (entry : ConcInit.EntryCtx env f x)
    (trace : Traced env f (initialCtx env plan f ft) x f.body)
    (raw : RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some rs)
    (fits : Fits f.paramVals vs) (pair : Matching (vs.filter (· != .zeroSlot)) ws)
    (project : (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some bs)
    (bits : ws.mapM (mssaBits s.heap) = some bs)
    (bind : RawMachine.bindVals .empty ((ports f.paramVals).map Prod.fst) ws = some ts) :
    Registers x (initialCtx env plan f ft) {r with regs := rs} {s with regs := ts} :=
  (noRegisters r s).bind (formals entry trace) fits pair bits project raw bind

end LambekX86Proof.ValMach
