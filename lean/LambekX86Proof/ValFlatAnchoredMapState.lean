import LambekX86Proof.ValFlatAnchoredBlockAlloc
import LambekX86Proof.ValFlatAnchoredAligned
import LambekX86Proof.ValFlatStackGuardReserve

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl StackFault

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {s : MSSAState}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {v y z : V}
  {sp j d : Nat} {map : HeapMap} {p tmp base len size al : U64} {g : RawHeap} {n : MSSAExpr}

theorem Stub.temp (stub : Stub r fn fr s map sp j v y p) (aligned : sp % 16 = 0) :
    ∃ tmp old, Slot r.fp y tmp old ∧ tmp.toNat + 8 = p.toNat ∧
      r.base+view.baseVaddr+view.textBytes.length ≤ tmp.toNat := by
  have room := stub.bounds
  have addr := stub.addr
  have pages := stub.current.ambient.reservation.pages
  have top := stub.current.area.hi
  have low := stub.write.accessed
  have left : y.kernel.stack.low * pageBytes ≤ p.toNat-8 := by
    unfold pageBytes at *
    omega
  obtain ⟨bs,len,rd,wr⟩ := pages.mapped.slotBytes 8 left (by omega)
  have limit := stub.current.area.topLow
  let t := Bits.ofNat 64 (p.toNat-8)
  have eq : t.toNat = p.toNat-8 := Nat.mod_eq_of_lt (by omega)
  refine ⟨t,bs,⟨?_,?_,?_,?_,len⟩,?_,?_⟩ <;> rw [eq] <;> first | assumption | omega

theorem Stub.pushTemp (stub : Stub r fn fr s map sp j v y p)
    (room : tmp.toNat + 8 = p.toNat) (w : U64) :
    Current r fn fr sp map s (storeAt y tmp w) ∧ Above r.fp v (storeAt y tmp w) sp := by
  have cur := stub.current
  have apart := cur.ambient.reservation.pages.apart
  have addr := stub.addr
  have left : sp-headroom ≤ tmp.toNat := by unfold headroom; omega
  have full : HeapRel r.fp (storeAt y tmp w) s.heap map := by
    apply stub.heap.scratch apart
    intro i b live k held
    have := cur.vacant i b live k held
    rw [toBytes8]; omega
  refine ⟨{cur with
    below := {cur.below with}
    area := {cur.area with heap := .ofHeap full}
    code := ⟨cur.code.text.store_outside apart (.inl (Nat.le_trans cur.text left)),cur.code.low⟩
    resident := cur.resident.move (fun le _ held =>
      held.store_outside apart (.inl (by have := cur.floor; omega)))
    ambient := cur.ambient.store tmp w
    guard := cur.guard.store tmp w},?_⟩
  intro kind la bs lo held
  exact (stub.write.above (by omega) held).store_outside apart (.inr (by rw [toBytes8]; omega))

theorem Current.afterMap (cur : Current r fn fr sp map s v)
    (low : v.kernel.stack.low * pageBytes < sp)
    (post : MemoryPost 0 v y) (pending : y.kernel.pending = v.kernel.pending)
    (out : Fresh v y base len ∨ Refused 0 .mmap v y base) :
    Ambient r.fp r.x.frames r.x.rsp (sp-headroom) s.ioLog y ∧
    StackGuard y ∧ ImageBelow (r.base+view.bssVaddr+32) y ∧
    y.kernel.stack.low = v.kernel.stack.low := by
  have old := cur.ambient.reservation.pages
  have guard := cur.guard.mmap post out
  have same : y.kernel.stack.low = v.kernel.stack.low := by
    rcases out with ok|err
    · exact ok.stackLow
    exact (post.refusedMM err.2.1 cur.guard.mapped).1
  have pages : StackPages r.fp y r.x.frames r.x.rsp := by
    refine ⟨old.low,?_,?_,old.reserve.mmap post out,pending.trans old.empty⟩
    · rw [same]
      intro k left right
      obtain ⟨b,rd,wr⟩ := old.mapped k left right
      exact ⟨b,mapFrame post out rd,mapFrame post out wr⟩
    rcases out with ok|err
    · exact mapApart cur.ambient.ready old.apart ok
    rw [show y.kernel.space = v.kernel.space from congrArg (fun pages => pages.space) err.2.1]
    exact old.apart
  have reserve : Reservation r.fp y r.x.frames r.x.rsp (sp-headroom) := by
    by_cases ok : y.kernel.stack.low * pageBytes ≤ sp-headroom
    · exact .mapped pages ok
    refine ⟨pages,.inr ⟨Nat.lt_of_not_ge ok,?_,guard.guardPage⟩⟩
    rw [same]
    have small : headroom ≤ pageBytes := by decide
    omega
  refine ⟨⟨reserve,cur.ambient.ready.afterMap post out,spareAfter cur.ambient.spare post,?_⟩,
    guard,⟨by rw [same]; exact cur.below.before,?_⟩,same⟩
  · rcases out with ok|err
    · unfold TraceRel; rw [ok.silent]; exact cur.ambient.trace
    exact cur.ambient.trace.refused (.inl rfl) err
  rcases out with ok|err
  · rw [ok.pages,ite_eq_right (fun hit =>
      Option.isSome_iff_ne_none.mp cur.below.mapped (ok.free _ hit))]
    exact cur.below.mapped
  rw [err.2.1]; exact cur.below.mapped

theorem Current.refused (cur : Current r fn fr sp map s v) :
    Current r fn fr sp map (after s (Mem.refused s.toMSSACore d) n []) v := by
  refine {cur with area := {cur.area with},ambient := ?_}
  simpa [after] using cur.ambient

theorem Current.denied (cur : Current r fn fr sp map s v)
    (low : v.kernel.stack.low * pageBytes < sp)
    (post : MemoryPost 0 v y) (pending : y.kernel.pending = v.kernel.pending)
    (err : Refused 0 .mmap v y base) :
    Current r fn fr sp map (after s (Mem.refused s.toMSSACore d) n []) y := by
  have out : Fresh v y base 0#64 ∨ Refused 0 .mmap v y base := .inr err
  obtain ⟨ambient,guard,below,same⟩ := cur.afterMap low post pending out
  have full := cur.part.full cur.area.heap cur.ambient.reservation.pages (Nat.le_of_lt low)
  exact Current.refused (v := y) (s := s) {cur with
    area := {cur.area with heap := .ofHeap (full.refused post err)}
    code := ⟨mapFrame post out cur.code.text,cur.code.low⟩
    part := by intro i b live; rw [same]; exact cur.part _ _ live
    filter := by rw [post.task]; exact cur.filter
    resident := cur.resident.move fun _ _ held => mapFrame post out held
    ambient,guard,below}

theorem Current.added (cur : Current r fn fr sp map s v)
    (low : v.kernel.stack.low * pageBytes < sp)
    (add : BlockAlloc r.fp v y s.heap g p base len size al)
    (pending : y.kernel.pending = v.kernel.pending) :
    Current r fn fr sp (map.put s.heap.nextLoc (some (base,len)))
      (after s (Mem.allocated s.toMSSACore d size p g) n []) y := by
  have area := cur.area
  have pages := cur.ambient.reservation.pages
  have heap := (cur.part.full area.heap pages (Nat.le_of_lt low)).alloc add.step add.alloc add.mapped
  have part := add.part cur.part pages
  obtain ⟨z,post,fresh,rfl⟩ := add.mapped
  obtain ⟨ambient,guard,below,same⟩ := cur.afterMap low post pending (.inl fresh)
  have left : z.kernel.stack.low * pageBytes < sp := by rw [same]; exact low
  have guarded := (guard.store (p + -16#64) base).store (p + -8#64) len
  have empty := part.vacant (lo := sp-headroom) (.ofHeap (cursor := sp) heap) guarded
    (by change z.kernel.stack.low * pageBytes ≤ _; have : headroom ≤ pageBytes := (by decide); omega)
    (Nat.le_trans (Nat.le_add_right ..) area.hi)
  refine ⟨{area with
      locals := add.locals area.locals
      heap := .ofHeap heap
      free := add.isolated area.free part heap left area.hi
      index := area.index.alloc add.step add.low
      next := Nat.max_le.mpr ⟨area.next,add.low⟩},
    empty,cur.aligned,cur.floor,⟨(add.alloc.frame cur.code.text).2,cur.code.low⟩,
    imagePreserved cur.image (.alloc add.step),{below with},?_,guarded,part,add.alloc.filter.trans cur.filter,
    add.resident cur.resident cur.code cur.below⟩
  simpa [after,RuntimeWP.install] using (ambient.store (p + -16#64) base).store (p + -8#64) len

end LambekX86Proof.Flat.Stitch
