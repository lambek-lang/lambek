import LambekX86Proof.ValFlatAnchoredOutside
import LambekX86Proof.ValFlatAnchoredOrigin

/-! Writable blocks cannot overlap the executable, jump tables or the
last BSS byte witnessing the gap below the stack. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m}
  {v y : V} {h g : RawHeap} {map : HeapMap} {lo hi sp offset size al loc : Nat}

def TextSafe (r : Run view l m) (h : RawHeap) (map : HeapMap) :=
  Protected h map (r.base+view.baseVaddr) (r.base+view.baseVaddr+view.textBytes.length)

def BssSafe (e : Nat) (h : RawHeap) (map : HeapMap) := Protected h map (e-1) (e-1+1)

structure Resident (r : Run view l m) (v : V) (h : RawHeap) (map : HeapMap) : Prop where
  text : TextSafe r h map
  bss : BssSafe (r.base+view.bssVaddr+32) h map
  ro : ∀ file addr bs, view.roRange = some (file,addr,bs) →
    addr + bs.length ≤ view.bssVaddr ∧
    Protected h map (r.base+addr) (r.base+addr+bs.length) ∧
    PointsTo v.kernel.space r.fp v.mem .read (r.base+addr) bs

theorem Resident.initial {t : MSSAState} {fn : MSSAFunc} {a : IntRegs}
    (main : r.Main fn t) (origin : r.Origin a v) :
    Resident r v t.heap (fun _ => none) := by
  have safe (a b : Nat) : Protected t.heap (fun _ => none) a b := by
    intro i block live writable
    have := ((Statics.state main).2.1.2.2 _ (BlockIndex.member live.1)).1
    rw [this] at writable
    contradiction
  exact ⟨safe _ _,safe _ _,fun f a bs eq =>
    ⟨(origin.ro f a bs eq).1,safe _ _,(origin.ro f a bs eq).2⟩⟩

namespace Resident
variable (old : Resident r v h map)
include old

theorem move (preserve : ∀ {addr bs}, addr + List.length bs ≤ r.base + view.bssVaddr →
    Protected h map addr (addr+List.length bs) →
    PointsTo v.kernel.space r.fp v.mem .read addr bs →
    PointsTo y.kernel.space r.fp y.mem .read addr bs) : Resident r y h map := by
  refine ⟨old.text,old.bss,?_⟩
  intro f a bs hit
  obtain ⟨before,safe,held⟩ := old.ro _ _ _ hit
  exact ⟨before,safe,preserve (by omega) safe held⟩

theorem below (bound : r.base+view.bssVaddr ≤ lo) (frame : Below r.fp v y lo) :
    Resident r y h map := old.move fun le _ => frame (Nat.le_trans le bound)

theorem replace (step : Replacement h g) : Resident r v g map := by
  refine ⟨step.protectedRange old.text,step.protectedRange old.bss,?_⟩
  intro f a bs hit
  obtain ⟨before,safe,held⟩ := old.ro _ _ _ hit
  exact ⟨before,step.protectedRange safe,held⟩

theorem push (floor : r.base+view.bssVaddr+32 ≤ sp)
    (step : h.allocBlock .w64 (sp+offset) size al true = some (loc,g))
    (fresh : map loc = none) : Resident r v g map := by
  have lift {a b} (bound : b ≤ sp) (safe : Protected h map a b) : Protected g map a b := by
    intro i c live wr j held
    obtain ⟨_,rfl,_,get⟩ := RawHeap.alloc_fresh step
    by_cases eq : i = h.nextLoc
    · subst i
      cases Option.some.inj (live.1.symm.trans get)
      rw [fresh] at held
      change sp+offset ≤ j ∧ j < sp+offset+size at held
      omega
    unfold RawHeap.allocBlock at step
    split at step <;> try contradiction
    cases step
    have hit := live.1
    unfold RawHeap.getBlock at hit
    rw [RawHeap.findBlock,ite_eq_right (Ne.symm eq)] at hit
    exact safe _ _ ⟨hit,live.2⟩ wr j held
  have text : r.base+view.baseVaddr+view.textBytes.length ≤ sp := by
    have := r.image.parsed.afterText
    rw [r.image.parsed.size]
    omega
  refine ⟨lift text old.text,lift (by omega) old.bss,?_⟩
  intro f a bs hit
  obtain ⟨before,safe,held⟩ := old.ro _ _ _ hit
  exact ⟨before,lift (by omega) safe,held⟩

end Resident
end LambekX86Proof.Flat.Stitch
