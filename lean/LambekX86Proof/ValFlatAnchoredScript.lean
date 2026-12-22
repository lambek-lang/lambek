import LambekX86Proof.ValFlatAnchoredEntry
import LambekX86Proof.ValFlatBody

/-! Synchronize site zero, the ABI input shuffle, and the first body point.
The nullary entry still has a shrink-wrap site even when it emits no saves. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {t : MSSAState} {fn : MSSAFunc} {f : FlatFunc}

theorem Run.Main.noArgs (main : r.Main fn t) : fn.abi.args = [] := by
  have abi := (checkAlloc_respects_abi (checkFlatX86_alloc r.valid)
    (List.mem_of_find?_eq_some main.found)).1
  simp only [V4.respectsABI,Bool.and_eq_true,beq_iff_eq] at abi
  have eq := congrArg CallABI.args abi.1.1.1.2
  rw [main.params,List.map_nil] at eq
  exact eq

def firstOut (fr : Frame) (fn : MSSAFunc) (saves : NativeLower.Code) : Out :=
  { rev := (prologue .x86_64 fr ++ saves ++ hiddenSlot fn fr).reverse, site := 1 }

theorem Run.Main.script (main : r.Main fn t) (dst : f ∈ l.funcs) (id : f.native.id = fn.id) :
    ∃ fr saves out,
      frame m.arch fn (requirements m fn) = .ok fr ∧
      f.native.frame = fr.spec ∧
      protect (initialCtx m fn fr) 0 true = .ok saves ∧
      NativeLower.expr (initialCtx m fn fr) {} (firstOut fr fn saves) t.expr = .ok out ∧
      out.site = (liveness m.arch fn).length ∧
      f.native.blocks = forwardJumps fn.id (completed out) ∧
      Position m.arch fn t.expr (firstOut fr fn saves).site := by
  obtain ⟨fr,c,s,args,out,plan,spec,entered,recv,body,_,_,count,blocks⟩ :=
    scalarLower r.valid r.layout (List.mem_of_find?_eq_some main.found) dst id
  rw [main.params,main.noArgs] at recv
  have empty : ([] : NativeLower.Code) = args := Except.ok.inj recv
  subst args
  obtain ⟨_,saves,_,_,_,protects,rfl⟩ := enterPoint entered
  refine ⟨fr,saves,out,plan,spec,protects,?_,?_,blocks,main.position⟩
  · rw [main.expr]
    simpa only [firstOut,Out.emit,List.reverseAux_eq,List.reverse_append,
      List.append_nil] using body
  · simpa only [initialCtx,List.size_toArray] using count

theorem scalarReturn {xs abi} (ok : checkFlatX86 view m = true) (src : fn ∈ m.funcs)
    (sub : Inside (.ret xs abi) fn.body) :
    abi = fn.abi ∧ xs.length = abi.rets.length := by
  have checked := (checkAlloc_respects_abi (checkFlatX86_alloc ok) src).1
  simp only [V4.respectsABI,Bool.and_eq_true] at checked
  have walk {e} (path : Inside (.ret xs abi) e) (h : V4.abiExpr m fn e = true) :
      V4.abiExpr m fn (.ret xs abi) = true := by
    induction path with
    | here => exact h
    | step _ ih => exact ih h
    | call _ ih | join _ ih | loop _ ih | jpRight _ ih | spawnRight _ ih =>
      exact ih (Bool.and_eq_true_iff.mp h).2
    | jpLeft _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    | spawnLeft _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    | arm hit _ ih =>
      apply ih
      change V4.abiArms m fn _ = true at h
      clear ih
      induction hit with
      | head => exact (Bool.and_eq_true_iff.mp h).1
      | tail _ _ rest => exact rest (Bool.and_eq_true_iff.mp h).2
  have ret := walk sub checked.1.1.2
  simp only [V4.abiExpr,Bool.and_eq_true,beq_iff_eq] at ret
  exact ⟨ret.1,by simpa only [valClasses,List.length_map] using congrArg List.length ret.2⟩

end LambekX86Proof.Flat.Stitch
