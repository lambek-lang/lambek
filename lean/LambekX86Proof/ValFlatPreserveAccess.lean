import LambekX86Proof.ValFlatPreserveStack
import LambekX86Proof.ValFlatStitchFragments

/-! Framing a stack write through the possible page fault and its retry.
The actual write can be a push, a save to a private slot, or a call. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP StackFault

structure StackWrite (fp : Footprint) (v y : V) (first top cursor : Nat) (p word : U64) :
    Prop where
  reservation : Reservation fp y first top cursor
  accessed : y.kernel.stack.low * pageBytes ≤ p.toNat
  mapped : p.toNat < v.kernel.stack.low * pageBytes → Scratch fp y cursor top
  trace : y.trace = v.trace
  held : PointsTo y.kernel.space fp y.mem .read p.toNat word.toBytes
  above : Above fp v y (p.toNat + 8)
  below : Below fp v y p.toNat
  path : ∃ z, (z = v ∨ Growth fp v z first (pageOf p)) ∧ y = storeAt z p word

variable {fp : Footprint} {v y : V} {first top cursor : Nat} {p word : U64}
  {a b d : IntRegs} {view : ElfView} {base : Nat}

theorem Reservation.write (r : Reservation fp v first top cursor)
    (request : Probe fp v first top p) (inside : cursor ≤ p.toNat)
    (write : Stored fp v first top p word b d y) :
    d = b ∧ StackWrite fp v y first top cursor p word := by
  obtain ⟨_,bound,trace⟩ := r.pages.stored request write
  have res := r.stored request inside write
  have mapped := fun miss => (r.touched request inside miss write).2
  obtain ⟨z,path,rfl,rfl,_,pt⟩ := write
  have apart := path.elim (fun h => h.symm ▸ r.pages.apart) (fun g => g.apart r.pages.apart)
  have keep : ∀ {kind la bs}, PointsTo v.kernel.space fp v.mem kind la bs →
      PointsTo z.kernel.space fp z.mem kind la bs := by
    intro kind la bs held
    rcases path with rfl | grew
    · exact held
    exact grew.keep held
  refine ⟨rfl,res,bound,mapped,trace,pt,?_,?_,z,path,rfl⟩
  · intro kind la bs hi held
    exact (keep held).store_outside apart (.inr (by rw [toBytes8]; exact hi))
  · intro kind la bs lo held
    exact (keep held).store_outside apart (.inl lo)

namespace StackWrite

variable (write : StackWrite fp v y first top cursor p word)
include write

theorem code (old : Code view base fp v)
    (above : base + view.baseVaddr + view.textBytes.length ≤ p.toNat) :
    Code view base fp y :=
  ⟨write.below above old.text,old.low⟩

theorem ready (old : HeapReady v) : HeapReady y := by
  obtain ⟨z,path,rfl⟩ := write.path
  apply storeHeap
  rcases path with rfl | grew
  · exact old
  exact grew.heap old

theorem spare (old : Spare fp v) : Spare fp y := by
  obtain ⟨z,path,rfl⟩ := write.path
  rcases path with rfl | grew
  · exact old
  exact grew.spare old

theorem heap {h : LambekSpec.RawHeap} {map : HeapMap} (old : HeapRel fp v h map)
    (sep : ∀ l c, Live h l c → ∀ j, HeapMap.holds c (map l) j → j < p.toNat ∨ p.toNat+8 ≤ j) :
    HeapRel fp y h map := by
  obtain ⟨z,path,rfl⟩ := write.path
  have mid : HeapRel fp z h map := by
    rcases path with rfl | grew
    · exact old
    exact grew.heapRel old
  apply mid.scratch write.reservation.pages.apart
  rw [toBytes8]
  exact sep

theorem ret {sp target} (old : ReturnSlot fp v sp target)
    (hi : p.toNat + 8 ≤ sp.toNat) : ReturnSlot fp y sp target :=
  {old with held := write.above hi old.held}

end StackWrite

namespace Run.Fragment

variable {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {active : MSSAState → Post}

theorem stack (res : Reservation r.fp v r.x.frames r.x.rsp cursor)
    (lo : cursor ≤ p.toNat) (hi : p.toNat + 8 ≤ r.x.rsp) (al : p.toNat % 8 = 0)
    (path : Reached view l m r.base t) (trace : TraceRel v t.ioLog)
    (access : Probe r.fp v r.x.frames r.x.rsp p → r.spec.post v.trace (.killed SIGSEGV) →
      StackAccess r.h.config r.fp r.W r.spec a v p
        (Stored r.fp v r.x.frames r.x.rsp p word b))
    (tail : ∀ z, StackWrite r.fp v z r.x.frames r.x.rsp cursor p word →
      TraceRel z t.ioLog → r.block (r.resume active t) b z) :
    r.Fragment active t a v := by
  have request := res.probe lo hi al
  refine Fragment.access (access request (path.abort trace)) ?_
  intro d z written
  obtain ⟨rfl,done⟩ := res.write request lo written
  apply tail _ done
  unfold TraceRel
  rw [done.trace]
  exact trace

end Run.Fragment
end LambekX86Proof.Flat.Stitch
