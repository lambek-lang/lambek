import LambekX86Proof.ValFlatAnchoredOrigin

/-! Private word stores can grow the stack. Record their interval so
that the same traversal frames the heap, the image and the caller. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl StackFault

inductive Stores (fp : Footprint) (first top cursor lo hi : Nat) : V → V → Prop
  | refl {v} : Stores fp first top cursor lo hi v v
  | cons {v y z} {p w : U64} (left : lo ≤ p.toNat) (right : p.toNat + 8 ≤ hi)
      (head : StackWrite fp v y first top cursor p w)
      (tail : Stores fp first top cursor lo hi y z) : Stores fp first top cursor lo hi v z

namespace Stores
variable {fp : Footprint} {first top cursor lo hi e : Nat} {v y z : V}
  {log : List UInt64} {h : LambekSpec.RawHeap} {map : HeapMap} {view : ElfView} {base : Nat}
  (s : Stores fp first top cursor lo hi v y)
include s

theorem trans (t : Stores fp first top cursor lo hi y z) :
    Stores fp first top cursor lo hi v z := by
  induction s with
  | refl => exact t
  | cons l r head _ ih => exact .cons l r head (ih t)

theorem keepBelow : Below fp v y lo := by
  induction s with
  | refl => exact fun _ h => h
  | cons l _ head _ ih => exact fun le h => ih le (head.below (Nat.le_trans le l) h)

theorem above : Above fp v y hi := by
  induction s with
  | refl => exact fun _ h => h
  | cons _ r head _ ih => exact fun le h => ih le (head.above (Nat.le_trans r le) h)

theorem image (old : ImageBelow e v) (pos : 0 < e) : ImageBelow e y := by
  induction s with
  | refl => exact old
  | cons _ _ head _ ih =>
    apply ih
    obtain ⟨mid,path,rfl⟩ := head.path
    rcases path with rfl | grew
    · exact {old with }
    exact {old.grow pos grew with }

theorem ambient (old : Ambient fp first top cursor log v) (guarded : StackGuard v) :
    Ambient fp first top cursor log y ∧ StackGuard y := by
  induction s with
  | refl => exact ⟨old,guarded⟩
  | cons _ _ head _ ih => exact ih (old.write head) (head.guard guarded old.ready)

theorem code (c : Code view base fp v) (le : base+view.baseVaddr+view.textBytes.length ≤ lo) :
    Code view base fp y := ⟨s.keepBelow le c.text,c.low⟩

theorem pending (old : PendingHeapRel fp v cursor top h map)
    (sep : ∀ l b, Live h l b → ∀ j, HeapMap.holds b (map l) j → j < lo ∨ hi ≤ j) :
    PendingHeapRel fp y cursor top h map := by
  induction s with
  | refl => exact old
  | cons l r head _ ih =>
    apply ih
    apply head.pending old
    intro k b live j hit
    exact (sep k b live j hit).imp (fun a => Nat.lt_of_lt_of_le a l) (Nat.le_trans r)

end Stores

namespace Run
variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {t : MSSAState}
  {f : FlatFunc} {mem : f ∈ l.funcs} {a : IntRegs} {v : V} {i j cursor off : Nat}
  {src : X86Reg} {Q : Post}

theorem storeWord (path : Reached view l m r.base t)
    (before : Ambient r.fp r.x.frames r.x.rsp cursor t.ioLog v)
    (code : Code view r.base r.fp v)
    (span : AtCode (r.context f mem) i j [.x (.storeMem .u64 .rsp off src)])
    (ip : a.rip = pc view r.base i) (lo : cursor ≤ (a.gpr.get .rsp).toNat + off)
    (hi : (a.gpr.get .rsp).toNat + off + 8 ≤ r.x.rsp)
    (al : ((a.gpr.get .rsp).toNat + off) % 8 = 0)
    (k : ∀ y, StackWrite r.fp v y r.x.frames r.x.rsp cursor
        (addrAt (a.gpr.get .rsp) off) (a.gpr.get (reg src)) →
      r.block Q {a with rip := pc view r.base j} y) : r.block Q a v := by
  have limit := before.reservation.pages.low
  unfold taskSize pageBytes at limit
  have eq : (addrAt (a.gpr.get .rsp) off).toNat = (a.gpr.get .rsp).toNat + off := by
    rw [addrAt,Bits.toNat,Bits.ofInt,Int.ofNat_eq_natCast,BitVec.ofInt_natCast,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((a.gpr.get .rsp).toNat + off%2^64)%2^64 = _
    omega
  rw [← eq] at lo hi al
  have request := before.reservation.probe lo hi al
  obtain ⟨_,ins,rfl⟩ := Ctrl.fixed (p := .storeMem .u64 .rsp off src) span rfl rfl
  have write := storeStack_or_fault (W := r.W) (src := reg src)
    (origin := .regs (some .rsp) none) (d := Bits.ofInt 64 (Int.ofNat off))
    request (path.abort before.trace) (ins.fetch code ip r.ready rfl) WpEnv.scalarAddr_base
  refine .step ((LinuxAdvance.ofStackAccess write).thenBlock ?_) (fun _ _ h => h)
  intro b y stored
  obtain ⟨rfl,done⟩ := before.reservation.write request lo stored
  exact k y done

end Run
end LambekX86Proof.Flat.Stitch
