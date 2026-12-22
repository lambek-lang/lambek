import LambekX86Proof.ValFlatAnchoredLocalAlloc

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j k : Nat} {map : HeapMap} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}

theorem Ordinary.localFree (ok : Ordinary m c pt (.stackFree k))
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.stackFree k) n)
    (scope : Defs.Scope c.f env (.step (.stackFree k) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (print : Print c (.stackFree k) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ loc sz rest g, s.stackSlots = (k,loc,sz)::rest → s.heap.freeBlock loc = some g →
      let u := after s {s.toMSSACore with
        heap := g, stackSlots := rest,
        stackUsed := s.stackUsed-sz} n []
      Edge m u s → ∀ e, AtPoint r c pt sp entry map pt.liveOut u e v →
      e.rip = pc view r.base j → r.block Q e v) : r.block Q a v := by
  obtain ⟨_,_,pre,lower,rfl⟩ := print.noOutput ok scope (fun h => h) rfl
  cases lower
  rw [List.append_nil] at span
  refine ok.reloads old pre span ip ?_
  intro b start loaded
  obtain ⟨loc,sz,rest,g,slots,step,edge,post⟩ :=
    old.current.area.release path r.safe ok.arch live expr
  let u := after s {s.toMSSACore with
    heap := g, stackSlots := rest,
    stackUsed := s.stackUsed-sz} n []
  have edit := Replacement.free step
  have cur : Current r c.f c.fr sp map u v := by
    refine {old.current with
      area := post
      resident := old.current.resident.replace edit
      part := old.current.part.change edit
      vacant := edit.vacant old.current.vacant
      image := imagePreserved old.current.image (.free step)
      ambient := {old.current.ambient with trace := ?_}}
    simpa [u,after] using old.current.ambient.trace
  have assigned : Alu.Assigned c (.stackFree k) u.toMSSACore b.gpr b.gpr :=
    ⟨by simp [MSSAInstr.defs],fun _ _ _ => rfl⟩
  have done := ok.afterHeap (t := u) (d := b) old loaded assigned cur (fun _ _ => rfl)
    edit.bits (.free step) (fun _ h => h)
  rw [throughAll ok.defs] at done
  exact next loc sz rest g slots step edge b done start

end LambekX86Proof.Flat.Stitch
