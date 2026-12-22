import LambekX86Proof.ValFlatAnchoredActivate

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}
variable {f : FlatFunc} {mem : f ∈ l.funcs} {a d : IntRegs} {bp : U64}

theorem Boundary.room (old : Boundary r h next log map p.toNat v)
    (aligned : p.toNat % 16 = 8) :
    PushSpace r.fp v (r.base+view.baseVaddr+view.textBytes.length) p := by
  let bp := Bits.ofNat 64 (p.toNat-8)
  have bound := old.bound
  have mapped := old.mapped
  have floor := old.below.before
  have small := old.topLow
  have eq : bp.toNat = p.toNat-8 := Nat.mod_eq_of_lt (by omega)
  have lo : v.kernel.stack.low * pageBytes ≤ bp.toNat := by unfold pageBytes at *; omega
  have hi : bp.toNat+8 ≤ r.x.rsp := by omega
  obtain ⟨bs,len,read,write⟩ := old.ambient.reservation.pages.mapped.slotBytes 8 lo hi
  refine ⟨bp,by omega,by omega,?_,bs,by omega,by omega,read,write,len⟩
  have := r.image.parsed.afterText
  rw [r.image.parsed.size]
  omega

theorem Boundary.origin (old : Boundary r h next log map (a.gpr.get .rsp).toNat v) :
    r.Origin a v :=
  ⟨old.ambient.reservation.pages,old.mapped,old.bound,old.below,old.ambient.ready,
    old.ambient.spare,fun f n bs eq =>
      ⟨(old.resident.ro f n bs eq).1,(old.resident.ro f n bs eq).2.2⟩⟩

theorem Boundary.prologue (old : Boundary r h next log map (a.gpr.get .rsp).toNat v)
    (guarded : StackGuard y) (prol : Prologue (r.context f mem) a v bp d y) :
    Boundary r h next log map (a.gpr.get .rsp).toNat y ∧
    Geometry f.native.frame (d.gpr.get .rsp).toNat (a.gpr.get .rsp).toNat ∧
    Above r.fp v y (a.gpr.get .rsp).toNat := by
  obtain ⟨origin,geom,_⟩ := old.origin.prologue prol guarded
  have pages := old.ambient.reservation.pages
  obtain ⟨below,above⟩ := prol.preserve pages.apart
  rw [prol.addr] at above
  have addr := prol.addr
  have pad := prol.aligned
  have mapped := old.mapped
  have bound := old.bound
  have floor := old.below.before
  have lo : v.kernel.stack.low * pageBytes ≤ bp.toNat := by unfold pageBytes at *; omega
  have free : PrivateRange h bp.toNat (bp.toNat+8) := by
    intro i b live stack j left _
    have hi := (old.coverage i b live stack).resolve_right (by rintro ⟨_,_,hit⟩; cases hit)
    exact .inr (Nat.le_trans (by omega) (Nat.le_trans hi left))
  have part := old.part
  have heap : PendingHeapRel r.fp y (a.gpr.get .rsp).toNat r.x.rsp h map := by
    rw [prol.store]
    unfold pushed
    split
    · apply (PendingHeapRel.ofHeap old.heap).scratch pages.apart
      rw [toBytes8]
      exact free.vacant part lo (by omega)
    exact .ofHeap old.heap
  have newPart : Partition h map ((a.gpr.get .rsp).toNat+8) r.x.rsp y := by
    unfold Partition
    rw [prol.low]
    exact part
  refine ⟨⟨newPart.full heap origin.pages (Nat.le_trans origin.mapped (Nat.le_add_right ..)),
    newPart,old.index,old.small,prol.code,old.image,origin.below,
    ⟨.mapped origin.pages origin.mapped,origin.ready,origin.spare,?_⟩,
    guarded,?_,old.resident.below (by omega) below,origin.mapped,bound⟩,geom,above⟩
  · unfold TraceRel
    rw [prol.trace]
    exact old.ambient.trace
  rw [prol.store]
  unfold pushed
  split <;> exact old.filter

end LambekX86Proof.Flat.Stitch
