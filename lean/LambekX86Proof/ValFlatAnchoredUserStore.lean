import LambekX86Proof.ValFlatAnchoredAfterHeap

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {c : NativeLower.Ctx} {s : MSSAState} {entry a : IntRegs} {v : V}
  {sp i j d : Nat} {map : HeapMap} {n : MSSAExpr} {env : RegAlloc.Env}
  {f : FlatFunc} {mem : f ∈ l.funcs} {xs : NativeLower.Code} {Q : Post}
  {w : IntWidth} {mode : AddrMode} {info : AccessInfo}

theorem TextSafe.initial {fn : MSSAFunc} (main : r.Main fn s) :
    TextSafe r s.heap (fun _ => none) := by
  intro i b live writable
  have st := ((Statics.state main).2.1.2.2 _ (BlockIndex.member live.1)).1
  rw [st] at writable
  contradiction

theorem Ordinary.write (ok : Ordinary m c pt (.store w mode d info))
    (path : Reached view l m r.base s) (live : s.status = .running)
    (expr : s.expr = .step (.store w mode d info) n)
    (scope : Defs.Scope c.f env (.step (.store w mode d info) n))
    (old : AtPoint r c pt sp entry map pt.liveIn s a v)
    (safe : TextSafe r s.heap map)
    (print : Print c (.store w mode d info) xs)
    (span : AtCode (r.context f mem) i j xs) (ip : a.rip = pc view r.base i)
    (next : ∀ g, let t := after s {s.toMSSACore with heap := g} n []
      Edge m t s → (∃ i off bs, s.heap.writeBytes i off bs = some g) →
      Replacement s.heap g → TextSafe r g map →
      ∀ e z, AtPoint r c pt sp entry map pt.liveOut t e z →
      e.rip = pc view r.base j → Framed r.fp s.heap map v z →
      r.block Q e z) : r.block Q a v := by
  obtain ⟨_,_,pre,lower,rfl⟩ := print.noOutput ok scope (fun h => h) rfl
  obtain ⟨_,loads,work⟩ := cut span
  refine ok.reloads old pre loads ip ?_
  intro b start loaded
  have rsp : (b.gpr.get .rsp).toNat = sp := by rw [ok.preservedSP loaded,old.rsp]
  have regs : RegsRel r.fp v a s.toMSSACore c.f c.fr (a.gpr.get .rsp).toNat pt.liveIn :=
    old.rsp.symm ▸ old.regs
  have area := old.current.area
  have src : Mem.Sources view l r.base s.toMSSACore b c mode :=
    ok.sources regs loaded (old.rsp.symm ▸ area) old.current.image
      (fun _ h => by rw [ok.uses]; exact List.mem_append_left _ h)
  obtain ⟨dst,rd,free,val,found,read⟩ := ok.toAssignments.read regs loaded
    (x := d) (by rw [ok.uses]; exact List.mem_append_right _ (.head _))
  have good : reg dst ≠ .r10 ∧ reg dst ≠ .r11 :=
    ⟨fun h => free.1 (toX86Gpr_injective (s := .r10) h),
     fun h => free.2.1 (toX86Gpr_injective (s := .r11) h)⟩
  have ambient := old.current.ambient
  refine .step (Run.storeStep (fn := c.f) (map := map) path live (by rw [rsp]; exact area) old.current.code start
    (window work) expr ok.target src rd good (fun u hit => by
      cases Option.some.inj (found.symm.trans hit); exact read) lower
    ambient.reservation old.current.guard ambient.ready ambient.trace (Q := Q) ?_)
    (fun _ _ h => h)
  intro x value loc off g _ ptr _ write u edge t z rip kept result afterArea
  have edit := Replacement.write write
  have image := KeepsImage.write write
  have frame : Framed r.fp s.heap map v z := result.outside area.heap area.index.indexed ptr write
  have cur : Current r c.f c.fr sp map u z := by
    refine ⟨by rw [rsp] at afterArea; exact afterArea,edit.vacant old.current.vacant,old.current.aligned,
      old.current.floor,⟨frame safe old.current.code.text,old.current.code.low⟩,
      imagePreserved old.current.image image,result.below old.current.below (by omega),
      ?_,result.2.2.2.1,(old.current.part.sweep area.heap result.sweep).change edit,
      result.filter.trans old.current.filter,
      (old.current.resident.move (y := z) (fun _ safe => frame safe)).replace edit⟩
    simpa [u,after] using result.ambient ambient
  have assigned : Alu.Assigned c (.store w mode d info) u.toMSSACore b.gpr t.gpr := by
    refine ⟨(by simp [MSSAInstr.defs]),?_⟩
    intro g free _
    have both : g ≠ .r10 ∧ g ≠ .r11 := by simpa [Alu.scratchRegs] using free
    exact kept _ both.1 both.2
  have done := ok.afterHeap old loaded assigned cur (fun _ _ => rfl) edit.bits image frame
  rw [throughAll ok.defs] at done
  exact next g edge ⟨_,_,_,write⟩ edit (edit.protectedRange safe) t z done rip frame

end LambekX86Proof.Flat.Stitch
