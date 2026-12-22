import LambekX86Proof.ValFlatAnchoredRecovered

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}

variable {cursor first ret next : Nat} {p target : U64}

theorem Reservation.near (res : Reservation fp v first top cursor) :
    v.kernel.stack.low * pageBytes ≤ cursor + pageBytes := by
  rcases res.state with mapped|pending
  · exact Nat.le_trans mapped.1 (Nat.le_add_right ..)
  exact pending.near

theorem Reservation.word (res : Reservation fp v first top cursor)
    (guarded : StackGuard v) (lo : cursor ≤ p.toNat) (slot : ReturnSlot fp v p target) :
    v.kernel.stack.low * pageBytes ≤ p.toNat := by
  have held := slot.held
  have len := toBytes8 target
  cases eq : target.toBytes with
  | nil => rw [eq] at len; contradiction
  | cons hd tl =>
    rw [eq] at held
    obtain ⟨_,found,_⟩ := held.head
    obtain ⟨_,hit,_⟩ := lookupPage (v := v) found
    apply Nat.le_of_not_gt
    intro miss
    have := guarded.gap (p.toNat/pageBytes) (by unfold pageBytes at *; omega)
      (by rw [hit]; rfl)
    have := guarded.guardPos
    have := res.near
    unfold pageBytes at *
    omega

/-- At a call boundary the machine has already written the return word.
All live stack objects are above it and hence fully mapped. -/
structure Boundary (r : Run view l m) (h : RawHeap) (next : Nat) (log : List UInt64)
    (map : HeapMap) (ret : Nat) (v : V) : Prop where
  heap : HeapRel r.fp v h map
  part : Partition h map (ret+8) r.x.rsp v
  index : BlockIndex h
  small : next ≤ 2^47
  code : Code view r.base r.fp v
  image : AddressRel view r.base (Statics.image m l) h
  below : ImageBelow (r.base+view.bssVaddr+32) v
  ambient : Ambient r.fp r.x.frames r.x.rsp ret log v
  guard : StackGuard v
  filter : (v.kernel.task 0).seccomp = r.launch.seccomp
  resident : Resident r v h map
  mapped : v.kernel.stack.low * pageBytes ≤ ret
  bound : ret+8 ≤ r.x.rsp

theorem Current.boundary (cur : Current r fn fr sp map s v)
    (mapped : v.kernel.stack.low * pageBytes ≤ ret)
    (bound : ret+8 ≤ r.x.rsp) (cover : Coverage (ret+8) s.heap []) :
    Boundary r s.heap s.nextAddr s.ioLog map ret v := by
  have part := cover.partition cur.part (Nat.le_refl _)
  have pages := cur.ambient.reservation.pages
  exact ⟨part.full cur.area.heap pages (by omega),part,cur.area.index,cur.area.next,
    cur.code,cur.image,cur.below,{cur.ambient with reservation := .mapped pages mapped},
    cur.guard,cur.filter,cur.resident,mapped,bound⟩

theorem Boundary.coverage (old : Boundary r h next log map ret v) : Coverage (ret+8) h [] := by
  intro i b live stack
  have part := old.part i b live
  rw [ite_eq_left stack] at part
  exact .inl part.2.1

theorem Boundary.topLow (old : Boundary r h next log map ret v) : r.x.rsp ≤ 2^47 := by
  have := old.ambient.reservation.pages.low
  unfold taskSize pageBytes at this
  omega


end LambekX86Proof.Flat.Stitch
