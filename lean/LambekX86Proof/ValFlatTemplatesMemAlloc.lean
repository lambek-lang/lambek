import LambekX86Proof.ValFlatTemplatesMemStack

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}
variable {c : NativeLower.Ctx} {xs : NativeLower.Code} {src : X86Reg}
  {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {m : HeapMap} {s : MSSAState} {sp : U64} {top : Nat} {b : IntRegs}

variable {size al ptr start len : U64} {u w : UInt64} {x z d minA limit : Nat}
  {core : MSSACore} {g : RawHeap} {y : V}

theorem freshPayload (heap : HeapRel fp v core.heap m)
    (idx : Indexed core.heap) (fresh : core.heap.getBlock core.heap.nextLoc = none)
    (empty : ∀ i b, Live core.heap i b → b.size = 0 →
      v.kernel.pages.get (b.baseAddr / pageBytes) ≠ none)
    (good : RequestOK size al)
    (alloc : Allocation fp v y ptr start len size al)
    (mapped : Mapped v y ptr start len) :
    ∃ g, core.heap.allocBlock .w64 ptr.toNat size.toNat al.toNat false =
      some (core.heap.nextLoc,g) := by
  obtain ⟨mid,_,new,_⟩ := mapped
  have lo := alloc.payloadLow
  have hi := alloc.payloadEnd
  have low := new.low
  simp only [PageRange.stop,PageRange.of,pageOf,pagesFor,userPages,pageBytes] at low
  refine allocBlock idx fresh (by omega) ((pow2_iff _).mpr good.2.1) alloc.aligned
    (by change _ < 2^64; omega) ?_ false
  intro i b live
  by_cases zero : b.size = 0
  · apply Classical.byContradiction
    intro no
    have : ptr.toNat < b.baseAddr + b.size := Nat.lt_of_not_ge (fun e => no (.inr e))
    exact empty i b live zero (new.free _ (HeapMap.inside alloc.header b.baseAddr
      (by omega) (by omega)))
  have positive := Nat.pos_of_ne_zero zero
  have cell := heap.cell i b live
  apply Classical.byContradiction
  intro bad
  let j := max ptr.toNat b.baseAddr
  have lowB : b.baseAddr ≤ j := Nat.le_max_right ..
  have lowP : ptr.toNat ≤ j := Nat.le_max_left ..
  have hiB : j < b.baseAddr + b.size := Nat.max_lt.mpr ⟨Nat.lt_of_not_ge (fun e => bad (.inr e)),Nat.lt_add_of_pos_right positive⟩
  have nz : 0 < size.toNat := Nat.pos_of_ne_zero (fun e => good.1 (BitVec.eq_of_toNat_eq e))
  have hiP : j < ptr.toNat + size.toNat := Nat.max_lt.mpr ⟨by omega,by omega⟩
  have cov : HeapMap.holds b (m i) j := by
    have eq : j = b.baseAddr + (j-b.baseAddr) := by omega
    rw [eq]
    exact cell.area _ (by omega)
  exact cell.mapped j cov (new.free _ (HeapMap.inside alloc.header j
    (by omega) (by omega)))

def allocated (s : MSSACore) (d : Nat) (size ptr : U64) (g : RawHeap) : MSSACore :=
  let t := choose s {allocSuccess := true,allocAddr := some ptr.toNat}
  {t.put d (.ptr s.heap.nextLoc 0) with
    heap := g, attempts := s.attempts+1,
    nextAddr := max s.nextAddr (ptr.toNat+size.toNat)}

def refused (s : MSSACore) (d : Nat) : MSSACore :=
  let t := choose s {allocSuccess := false}
  {t.put d (.word 0) with attempts := s.attempts+1}

theorem allocSuccess (size : core.word x = some u) (align : core.word z = some w)
    (pow : w.toNat.IsPowerOfTwo) (le : minA ≤ w.toNat)
    (step : core.heap.allocBlock .w64 ptr.toNat u.toNat w.toNat false =
      some (core.heap.nextLoc,g)) :
    stepMSSAInstr ⟨p,limit⟩ (choose core {allocSuccess := true,allocAddr := some ptr.toNat})
      (.allocCell x z minA d) = some (allocated core d u.toBitVec ptr g,[]) ∧
    ValRel g (.ptr core.heap.nextLoc 0) ptr := by
  constructor
  · have eq (choice : RawChoice) (x : Nat) : (choose core choice).word x = core.word x := rfl
    simp only [stepMSSAInstr,eq,size,align,bind,pure,Option.bind_some,MSSACore.alloc,
      choose_here,Option.getD_some,(pow2_iff _).mpr pow,decide_eq_true (show w.toNat ≥ minA from le),Bool.and_self,
      ↓reduceIte]
    simp only [choose,step]
    rfl
  · unfold ValRel
    rw [mssaBits,(RawHeap.alloc_fresh step).2.2.2]
    change some (UInt64.ofNat ptr.toNat).toBitVec = _
    rw [UInt64.toBitVec_ofNat',BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem allocFailure (size : core.word x = some u) (align : core.word z = some w) :
    stepMSSAInstr ⟨p,limit⟩ (choose core {allocSuccess := false}) (.allocCell x z minA d) =
      some (refused core d,[]) := by
  have eq (choice : RawChoice) (x : Nat) : (choose core choice).word x = core.word x := rfl
  simp only [stepMSSAInstr,eq,size,align,bind,pure,Option.bind_some,MSSACore.alloc,
    choose_here,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

end LambekX86Proof.Flat.Mem
