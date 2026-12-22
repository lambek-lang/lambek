import LambekX86Proof.ValFlatAnchoredPure
import LambekX86Proof.ValFlatTemplatesCtrlReload

/-! Reload, execute and commit in one checked slice. Its continuation
may start in the same byte position when the whole slice is erased. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j : Nat} {map : HeapMap} {op : MSSAInstr} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs ys loads : NativeLower.Code} {Q : Post}

theorem Hint.PointOK.reloads (ok : Hint.PointOK m c pt)
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (lower : NativeLower.reloads c = .ok loads)
    (span : AtCode (r.context f mem) i j loads) (ip : a.rip = pc view r.base i)
    (next : ∀ b : IntRegs, b.rip = pc view r.base j →
      Mem.Loaded s.toMSSACore c.ins a b → r.block Q b v) : r.block Q a v := by
  obtain ⟨_,_,_,bounds,_⟩ := Spill.checked r.valid ok.member old.current.area.plan
  have room := Nat.le_trans old.current.area.hi old.current.area.topLow
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  have addresses : Spill.Addresses a c.fr :=
    Spill.addresses bounds (by rw [old.rsp]; exact room)
      (by rw [old.rsp]; exact old.current.aligned)
  exact (LinuxBlock.ofBlock (Spill.reloads r.ready old.current.code ip
    (Statics.symbols old.current.image) addresses (ok.reload regs) ok.inputs.unique
    lower (Ctrl.window span) (Q := r.block Q) (fun b eq h => .done (next b eq h)))).seq
    (fun _ _ h => h)

theorem Ordinary.pipeline (ok : Ordinary m c pt op)
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step op n) (inside : Inside (.step op n) c.f.body)
    (family : Alu.PureInstr op) (one : ∃ d, op.defs = [d])
    (scope : Defs.Scope c.f env (.step op n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (pre : NativeLower.reloads c = .ok loads)
    (lower : NativeLower.simple c op = .ok xs) (save : Hint.saves c = .ok ys)
    (span : AtCode (r.context f mem) i j (loads ++ xs ++ ys)) (ip : a.rip = pc view r.base i)
    (next : ∀ t, Update s.toMSSACore op.defs t → Edge m (after s t n []) s →
      ∀ d z, AtPoint r c pt sp entry map pt.liveOut (after s t n []) d z →
      d.rip = pc view r.base j → Above r.fp v z (sp+c.fr.spec.bytes) →
      r.block Q d z) : r.block Q a v := by
  rw [List.append_assoc] at span
  obtain ⟨_,front,body⟩ := cut span
  exact ok.reloads old pre front ip fun _ hit loaded =>
    ok.pureStep path live expr inside family one scope old loaded lower save body hit next

end LambekX86Proof.Flat.Stitch
