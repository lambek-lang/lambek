import LambekX86Proof.ValFlatPreserveFrame

/-! Mapped template stores change memory but cannot discharge a
pending page. Only the Linux stack-access rule can extend the mapping. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

structure Ambient (fp : Footprint) (first top cursor : Nat) (log : List UInt64) (v : V) :
    Prop where
  reservation : Reservation fp v first top cursor
  ready : HeapReady v
  spare : Spare fp v
  trace : TraceRel v log

variable {fp : Footprint} {first top cursor : Nat} {log : List UInt64} {v y : V}

theorem Run.Physical.ambient {view l m} {r : Run view l m} {fn pt fr img root map t a}
    (p : r.Physical fn pt fr img root map t a v) :
    Ambient r.fp r.x.frames r.x.rsp ((a.gpr.get .rsp).toNat-headroom) t.ioLog v :=
  ⟨p.reservation,p.ready,p.spare,p.trace⟩

namespace Ambient
variable (before : Ambient fp first top cursor log v)
include before

theorem store (p w : U64) : Ambient fp first top cursor log (storeAt v p w) :=
  ⟨before.reservation.store ..,storeHeap before.ready _ _,before.spare,before.trace⟩

theorem changes {lo hi} (writes : Alu.Changes lo hi v y) :
    Ambient fp first top cursor log y := by
  induction writes with
  | refl => exact before
  | store _ _ _ _ ih => exact ih.store ..

theorem dirty {sp temp used} (writes : Alu.dirty sp temp used v y) :
    Ambient fp first top cursor log y := by
  unfold Alu.dirty at writes
  split at writes <;> exact before.changes writes

theorem branch {sp} (writes : Ctrl.Changes sp v y) :
    Ambient fp first top cursor log y := by
  induction writes with
  | refl => exact before
  | push => exact before.store ..
  | trans _ _ left right => exact right (left before)

theorem write {p word} (done : StackWrite fp v y first top cursor p word) :
    Ambient fp first top cursor log y := by
  refine ⟨done.reservation,done.ready before.ready,done.spare before.spare,?_⟩
  unfold TraceRel
  rw [done.trace]
  exact before.trace

end Ambient

namespace Run.Fragment
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {active : MSSAState → Post} {t : MSSAState} {a : IntRegs}

theorem control (path : Reached view l m r.base t) (live : t.status = .running)
    (ctrl : ∀ i e, t.expr ≠ .step i e)
    (template : ∀ core, t.control (machine m) = some core →
      Reached view l m r.base ⟨core,t.ioLog,t.mmioLog⟩ →
      r.block (r.Fragment active ⟨core,t.ioLog,t.mmioLog⟩) a v) :
    r.Fragment active t a v := by
  obtain ⟨_,core,ok,edge⟩ := path.control r.safe live ctrl
  exact Fragment.prepend (.single edge)
    (Fragment.seq (template core ok (path.step edge)) fun _ _ h => h)

/-- A Linux allocation supplies the address or refusal before the
corresponding virtual choice is committed. A trapped push is handled by
the terminal branch of the template. -/
theorem allocate {op next} (path : Reached view l m r.base t) (live : t.status = .running)
    (expr : t.expr = .step op next) (query : Replay.UsesChoice op)
    (choice : LambekSpec.RawChoice) (place : MSSAPlacementOK (install t (selecting t choice)))
    (template : ∀ core out, stepMSSAInstr (machine m) (install t (selecting t choice)).toMSSACore
        op = some (core,out) →
      (core.status = .running → Reached view l m r.base (after t core next out)) →
      (core.status = .running ∧ r.block (r.Fragment active (after t core next out)) a v) ∨
      LinuxAttempt r.h.config r.fp r.W r.spec a v
        (r.block (MainPost view r.base r.fp r.x.rsp r.spec))) :
    r.Fragment active t a v := by
  obtain ⟨core,out,ok,edge⟩ := path.allocate r.safe live expr query choice place
  rcases template core out ok (fun run => path.step (edge run)) with ⟨run,block⟩|done
  · exact Fragment.prepend (.single (edge run)) (Fragment.seq block fun _ _ h => h)
  exact Fragment.finish done

end Run.Fragment
end LambekX86Proof.Flat.Stitch
