import LambekX86Proof.ValFlatTemplatesMemLocal
import LambekX86Proof.ValFlatTemplatesMemRuntime

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}


theorem indexedHeap {heap : RawHeap} {ww : WordWidth}
    (wf : heap.wellFormed ww = true) :
    Indexed heap ∧ heap.getBlock heap.nextLoc = none := by
  obtain ⟨xs,n,st,code⟩ := heap
  induction xs with
  | nil => exact ⟨(fun _ h => nomatch h),rfl⟩
  | cons b xs ih =>
    let tail := RawHeap.mk xs n st code
    change (_ && tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp wf
    repeat rw [Bool.and_eq_true] at first
    have lt : b.loc < n := of_decide_eq_true first.1.1.1.1.1.1.1
    obtain ⟨index,fresh⟩ := ih good
    constructor
    · intro t hit
      change (if b.loc = t.loc then some b else tail.getBlock t.loc) = some t
      cases hit with
      | head => rw [ite_eq_left rfl]
      | tail _ mem =>
        have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp first.2 t mem)).1
        rw [ite_eq_right (Ne.symm ne)]
        exact index _ mem
    change (if b.loc = n then some b else tail.getBlock n) = none
    rw [ite_eq_right (Nat.ne_of_lt lt)]
    exact fresh

variable {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point}
  {fr : NativeLower.Frame} {m : HeapMap} {s : MSSAState} {xs : NativeLower.Code}

theorem callSlots (win : Window view p l f i j xs)
    (spec : f.native.frame = fr.spec)
    (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
    (below : base + view.baseVaddr + view.textBytes.length ≤ (a.gpr.get .rsp).toNat - 16) :
    ∃ (sp tmp : U64) (old pad : List Byte), Slot fp v sp old ∧ Slot fp v tmp pad ∧
      sp.toNat + 8 = (a.gpr.get .rsp).toNat ∧ tmp.toNat+8 = sp.toNat ∧
      base + view.baseVaddr + view.textBytes.length ≤ tmp.toNat := by
  let top := (a.gpr.get .rsp).toNat
  have room : 24 ≤ top := rel.room.headroom
  have ar := Arena.ofRel win spec rel (by omega)
  have al : top % 8 = 0 := ar.aligned
  have low : top ≤ 2^47 := Nat.le_trans (Nat.le_add_right ..) ar.low
  have slot (d : Nat) (ok : d = 8 ∨ d = 16) :
      ∃ (sp : U64) (bs : List Byte), Slot fp v sp bs ∧ sp.toNat = top-d := by
    obtain ⟨bs,len,rd,wr⟩ := rel.room.pushes.slotBytes (j := top-d) 8
      (by change top-24 ≤ _; omega) (by change _ ≤ top; omega)
    have eq : (BitVec.ofNat 64 (top-d)).toNat = top-d := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact ⟨_,bs,⟨by rw [Bits.toNat,eq]; omega,by rw [Bits.toNat,eq]; omega,by rw [Bits.toNat,eq]; exact rd,
      by rw [Bits.toNat,eq]; exact wr,len⟩,eq⟩
  obtain ⟨sp,old,ret,eq⟩ := slot 8 (.inl rfl)
  obtain ⟨tmp,pad,save,eq'⟩ := slot 16 (.inr rfl)
  exact ⟨sp,tmp,old,pad,ret,save,by change _ = top; omega,by omega,by rw [eq']; exact below⟩

theorem symbolsStep {t : MSSAState} {mach : MSSAMachine}
    (image : AddressRel view base img s.heap)
    (syms : Symbols view l f base s.toMSSACore)
    (step : MSSAStep mach s t) :
    AddressRel view base img t.heap ∧ Symbols view l f base t.toMSSACore := by
  refine ⟨imagePreserved (s := s) (t := t) image (KeepsImage.step step),?_⟩
  intro q w eq target hit
  have imm : immutableRemat q = true := by
    rcases hit with ⟨_,rfl,_⟩|⟨_,_,rfl,_⟩ <;> rfl
  rw [immutableRemat_step image step imm] at eq
  exact syms q w eq target hit

end LambekX86Proof.Flat.Mem
