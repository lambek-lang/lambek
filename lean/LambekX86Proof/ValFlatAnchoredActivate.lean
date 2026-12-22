import LambekX86Proof.ValFlatAnchoredBoundary
import LambekX86Proof.ValFlatAnchoredMaterial

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}
variable {cursor first ret next : Nat} {p target : U64}

theorem Boundary.store (old : Boundary r h next log map ret v)
    (writes : Stores r.fp r.x.frames r.x.rsp cursor low high v y)
    (res : Reservation r.fp v r.x.frames r.x.rsp cursor)
    (lo : v.kernel.stack.low * pageBytes ≤ low) (hi : high ≤ r.x.rsp) (priv : PrivateRange h low high) :
    Boundary r h next log map ret y := by
  have floor := old.below.before
  have mapped := old.mapped
  have vacancy := priv.vacant old.part (by omega) hi
  have heap : PendingHeapRel r.fp v cursor r.x.rsp h map := .ofHeap old.heap
  have part := old.part.sweep heap writes.sweep
  have near := Nat.le_trans (Abi.mapped writes) mapped
  obtain ⟨ambient,guard⟩ := writes.ambient {old.ambient with reservation := res} old.guard
  refine {old with
    heap := part.full (writes.pending heap vacancy) ambient.reservation.pages (Nat.le_trans near (Nat.le_add_right ..))
    part
    code := writes.code old.code ?_
    below := writes.image old.below (by omega)
    ambient := {ambient with reservation := .mapped ambient.reservation.pages near}
    guard
    filter := writes.filter.trans old.filter
    resident := old.resident.below (by omega) writes.keepBelow
    mapped := near}
  have := r.image.parsed.afterText
  rw [r.image.parsed.size]
  omega

theorem Boundary.activate (old : Boundary r s.heap s.nextAddr s.ioLog map ret v)
    (member : fn ∈ m.funcs)
    (plan : NativeLower.frame m.arch fn (requirements m fn) = .ok fr)
    (geom : Geometry fr.spec sp high)
    (bound : high+8 ≤ r.x.rsp) (mapped : ret ≤ high) (le : sp ≤ ret+8)
    (cover : Coverage (high+8) s.heap s.stackSlots)
    (locals : Locals (requirements m fn).stack fr sp s.heap s.stackSlots)
    (used : s.stackUsed = localCost s.stackSlots + savedCost s.callStack)
    (outer : savedCost s.callStack + 8192*high ≤ 8192*r.x.rsp) :
    Current r fn fr sp map s v := by
  have start := Nat.le_trans old.mapped mapped
  have endp := geom.hi
  have floor := geom.floor old.guard old.below (by omega) start
  have res := geom.reserve old.ambient.reservation.pages start old.guard
  have part := old.coverage.partition old.part le
  have heap : PendingHeapRel r.fp v (sp-headroom) r.x.rsp s.heap map := .ofHeap old.heap
  have vacant := part.vacant heap old.guard res.near (by omega)
  have sep := part.isolated heap old.guard (Nat.le_trans res.near (by omega))
    (by omega) (by omega : sp+fr.spec.bytes ≤ r.x.rsp) cover (by omega)
  have area : Area m fn fr sp (sp-headroom) r.x.rsp r.fp v map s :=
    ⟨member,plan,geom.small,geom.align,geom.power,geom.pad,by omega,Nat.sub_le ..,by omega,
      old.topLow,locals,heap,sep,old.index,old.small,used,by omega⟩
  exact ⟨area,vacant,geom.aligned,floor,old.code,old.image,old.below,
    {old.ambient with reservation := res},old.guard,part,old.filter,old.resident⟩

end LambekX86Proof.Flat.Stitch
