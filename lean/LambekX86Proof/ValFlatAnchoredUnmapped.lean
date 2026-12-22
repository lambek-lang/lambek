import LambekX86Proof.ValFlatAnchoredBlockRelease
import LambekX86Proof.ValFlatAnchoredRelease
import LambekX86Proof.ValFlatStackGuardReserve
import LambekX86Proof.RuntimeAlloc

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl StackFault

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {s : MSSAState}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {v y z : V}
  {sp j loc e : Nat} {map : HeapMap} {p base len result : U64} {g : RawHeap} {n : MSSAExpr}

private theorem unmapApart {result : U64} (apart : v.kernel.space.Apart)
    (out : Released v y base len result ∨ Refused 0 .munmap v y result) : y.kernel.space.Apart := by
  have keep {kind la loc} (found : y.kernel.space.lookup kind la = some loc) :
      v.kernel.space.lookup kind la = some loc := by
    obtain ⟨_, present, _⟩ := lookupPage (v := y) found
    have same : y.kernel.pages.get (la/pageBytes) = v.kernel.pages.get (la/pageBytes) := by
      rcases out with ok|err
      · rw [ok.2.2] at present ⊢
        split at present <;> first | contradiction | exact ite_eq_right (by assumption)
      rw [err.2.1]
    have eq : y.kernel.space.get (la/pageBytes) = v.kernel.space.get (la/pageBytes) :=
      congrArg (Option.map UserPage.promised) same
    unfold AddressSpace.lookup at found
    rw [eq] at found
    exact found
  exact fun _ _ _ _ _ left right => apart _ _ _ _ _ (keep left) (keep right)

theorem Stub.unmap (stub : Stub r fn fr s map sp j v y p)
    (step : BlockRelease s.heap g loc map base len)
    (text : TextSafe r s.heap map) (bss : BssSafe (r.base+view.bssVaddr+32) s.heap map)
    (post : MemoryPost 0 y z) (pending : z.kernel.pending = y.kernel.pending)
    (heap : HeapReady z) (out : Released y z base len result ∨ Refused 0 .munmap y z result) :
    Current r fn fr sp (map.put loc none) (after s {s.toMSSACore with heap := g} n []) z ∧
    Interval r.fp v z sp r.x.rsp := by
  have cur := stub.current
  have area := cur.area
  have pages := cur.ambient.reservation.pages
  have bound : sp ≤ r.x.rsp := Nat.le_trans (Nat.le_add_right ..) area.hi
  have low := stub.write.accessed
  have addr := stub.addr
  have miss := step.bottom cur.part (by omega)
  have same : z.kernel.stack.low = y.kernel.stack.low := by
    rcases out with ok|refused
    · exact (post.unmapMM _ ok.2.2 miss cur.guard.mapped).1
    exact (post.refusedMM refused.2.1 cur.guard.mapped).1
  have keep : Interval r.fp y z (y.kernel.stack.low*pageBytes) r.x.rsp :=
    fun lo hi held => unmapFrame post out held (step.stack cur.part lo hi)
  have afterPages : StackPages r.fp z r.x.frames r.x.rsp := by
    refine ⟨pages.low,?_,unmapApart pages.apart out,pages.reserve.munmap post out miss,
      pending.trans pages.empty⟩
    rw [same]
    intro i le lt
    obtain ⟨b,rd,wr⟩ := pages.mapped i le lt
    exact ⟨b,keep le lt rd,keep le lt wr⟩
  have guard := cur.guard.munmap post out miss
  have reserve : Reservation r.fp z r.x.frames r.x.rsp (sp-headroom) := by
    by_cases ok : z.kernel.stack.low * pageBytes ≤ sp-headroom
    · exact .mapped afterPages ok
    refine ⟨afterPages,.inr ⟨Nat.lt_of_not_ge ok,?_,guard.guardPage⟩⟩
    rw [same]
    have small : headroom ≤ pageBytes := by decide
    omega
  have trace : TraceRel z s.ioLog := by
    rcases out with ok|refused
    · unfold TraceRel; rw [ok.2.1]; exact cur.ambient.trace
    exact cur.ambient.trace.refused (.inr rfl) refused
  have below : ImageBelow (r.base+view.bssVaddr+32) z := by
    refine ⟨by rw [same]; exact cur.below.before,?_⟩
    rcases out with released|denied
    · have safe := step.apart (hi := 1) bss 0 (by decide)
      rw [Nat.add_zero] at safe
      rw [released.2.2,ite_eq_right safe]
      exact cur.below.mapped
    rw [denied.2.1]
    exact cur.below.mapped
  refine ⟨⟨?_,step.vacant cur.vacant,cur.aligned,cur.floor,
    ⟨unmapFrame post out cur.code.text (step.apart text),cur.code.low⟩,
    imagePreserved cur.image (.free step.free),below,⟨reserve,heap,spareAfter cur.ambient.spare post,?_⟩,
    guard,step.part cur.part same,by rw [post.task]; exact cur.filter,
    ⟨step.protectedRange text,step.protectedRange bss,?_⟩⟩,?_⟩
  · exact {area with
      locals := step.locals area.locals
      heap := .ofHeap (stub.heap.free step.free step.entry post out)
      free := step.isolated area.free
      index := area.index.free step.free}
  · simpa [after] using trace
  · intro file addr bs hit
    obtain ⟨before,protectedRO,held⟩ := cur.resident.ro _ _ _ hit
    exact ⟨before,step.protectedRange protectedRO,unmapFrame post out held (step.apart protectedRO)⟩
  intro kind la bs lo hi held
  exact keep (by omega) hi (stub.write.above (by omega) held)

end LambekX86Proof.Flat.Stitch
