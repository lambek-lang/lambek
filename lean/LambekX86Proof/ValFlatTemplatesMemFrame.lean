import LambekX86Proof.ValFlatTemplatesMemStack
import LambekX86Proof.ValFlatTemplatesMemHome

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}


def slotsOK (frame : NativeFrame) (slots : List FrameSlot) (start : Nat) : Bool := Id.run do
  let mut last := start
  for s in slots do
    if s.align == 0 || frame.align%s.align != 0 || s.offset%s.align != 0 || s.offset < last then
      return false
    last := s.offset+s.size
  return last ≤ frame.bytes

structure LayoutOK (frame : NativeFrame) (slots : List FrameSlot) (start : Nat) : Prop where
  bound : start ≤ frame.bytes
  slot : ∀ s ∈ slots, start ≤ s.offset ∧ s.offset + s.size ≤ frame.bytes ∧
    0 < s.align ∧ frame.align % s.align = 0 ∧ s.offset % s.align = 0
  separate : ∀ s ∈ slots, ∀ t ∈ slots, s ≠ t →
    s.offset + s.size ≤ t.offset ∨ t.offset + t.size ≤ s.offset

theorem slotsLayout {frame slots start} (ok : slotsOK frame slots start = true) :
    LayoutOK frame slots start := by
  induction slots generalizing start with
  | nil =>
    change decide (start ≤ frame.bytes) = true at ok
    exact ⟨of_decide_eq_true ok,by simp,by simp⟩
  | cons s slots ih =>
    simp only [slotsOK,List.forIn_cons] at ok
    split at ok
    · contradiction
    rename_i good
    have tail := ih (start := s.offset+s.size) ok
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,not_or,Decidable.not_not,
      Nat.not_lt] at good
    have le : start ≤ s.offset := good.2
    refine ⟨by have := tail.bound; omega,?_,?_⟩
    · intro t hit
      rcases List.mem_cons.mp hit with rfl|mem
      · exact ⟨le,tail.bound,Nat.pos_of_ne_zero good.1.1.1,good.1.1.2,good.1.2⟩
      obtain ⟨lo,rest⟩ := tail.slot _ mem
      exact ⟨by omega,rest⟩
    intro x hx y hy ne
    rcases List.mem_cons.mp hx with rfl|left <;> rcases List.mem_cons.mp hy with rfl|right
    · exact False.elim (ne rfl)
    · exact .inl (tail.slot _ right).1
    · exact .inr (tail.slot _ left).1
    exact tail.separate _ left _ right ne

variable {xs : NativeLower.Code} {fr : NativeLower.Frame}

theorem checkedSlots (win : Window view p l f i j xs) (frame : f.native.frame = fr.spec) :
    16 ≤ fr.spec.align ∧ fr.spec.align.isPowerOfTwo ∧ LayoutOK fr.spec fr.spec.slots 0 := by
  have ok := (checkFlatX86_frame win.ok win.layout win.member).1
  rw [frame,V5.frameOK] at ok
  split at ok
  · contradiction
  rename_i align
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,not_or,Decidable.not_not,Nat.not_lt] at align
  have le : 16 ≤ fr.spec.align := align.1.1
  exact ⟨le,Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp ⟨by omega,align.1.2⟩,
    slotsLayout ok⟩

theorem Arena.ofRel {img : ImageOffsets} {root : U64} {fn : MSSAFunc} {pt : Point}
    {m : HeapMap} {s : MSSAState}
    (win : Window view p l f i j xs) (spec : f.native.frame = fr.spec)
    (rel : FlatStackRel view base img p fn pt fr root fp m s a v)
    (below : base + view.baseVaddr + view.textBytes.length ≤ (a.gpr.get .rsp).toNat) :
    Arena view base fp (a.gpr.get .rsp) fr.spec.bytes a v := by
  obtain ⟨_,_,frame,_⟩ := rel.stack.frames
  obtain ⟨le,power,_⟩ := checkedSlots win spec
  have endLow := frame.ret.low
  refine ⟨rel.code,rel.apart,rfl,?_,?_,below,frame.frame⟩
  · cases link : fr.link with
    | false =>
      rw [(frame.leaf link).2.1]
      have := frame.callerAlign
      omega
    | true =>
      have al := (frame.linked link).2.2.1
      have eq := alignedSlot (al := 8) (off := 0) (by decide) power (by omega) al rfl
      exact eq
  cases link : fr.link with
  | false => obtain ⟨zero,eq,_⟩ := frame.leaf link; rw [zero,eq]; omega
  | true => obtain ⟨bp,_,_,_,_,stop⟩ := frame.linked link; omega

end LambekX86Proof.Flat.Mem
