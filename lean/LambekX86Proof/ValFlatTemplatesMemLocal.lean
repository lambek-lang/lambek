import LambekX86Proof.ValFlatTemplatesMemFrame

namespace LambekX86Proof.Flat.Mem
open LambekBackend RegAlloc
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP


variable {view : ElfView} {p : MSSAProg} {l : FlatLayout} {f : FlatFunc}
  {base i j n : Nat} {fp : Footprint} {a : IntRegs} {v : V}
  {ω : Type} {W : World interface ω} {e h launch} {goal : TraceSpec interface} {Q : Post}

variable {state : MSSAState} {fn : MSSAFunc} {pt : Point} {fr : NativeLower.Frame}
  {img : ImageOffsets} {root : U64} {limit : Nat} {r : X86Reg} {m : HeapMap}
  {k d al : Nat} {slot : FrameSlot}

/-- Each live payload either lies in another frame slot, or its entire
mapped range lies outside this activation. Empty blocks are included. -/
def OtherBlocks (s : MSSACore) (m : HeapMap) (fr : NativeLower.Frame)
    (top : Nat) (slot : FrameSlot) :=
  ∀ l b, Live s.heap l b →
    (∃ t ∈ fr.spec.slots, t ≠ slot ∧ m l = none ∧
      b.baseAddr = top + t.offset ∧ b.size ≤ t.size) ∨
    ((b.baseAddr + b.size ≤ top ∨ top + fr.spec.bytes ≤ b.baseAddr) ∧
      ∀ j, HeapMap.holds b (m l) j → j < top ∨ top + fr.spec.bytes ≤ j)

theorem separateLocal {top : Nat} {s : MSSACore}
    (lay : LayoutOK fr.spec fr.spec.slots 0)
    (mem : slot ∈ fr.spec.slots) (sz : n ≤ slot.size)
    (others : OtherBlocks s m fr top slot) :
    (∀ l b, Live s.heap l b → ∀ j, HeapMap.holds b (m l) j →
      j < top+slot.offset ∨ top+slot.offset+n ≤ j) ∧
    (∀ l b, Live s.heap l b →
      top+slot.offset+n ≤ b.baseAddr ∨ b.baseAddr+b.size ≤ top+slot.offset) := by
  have bound := (lay.slot _ mem).2.1
  constructor
  · intro l b live j held
    rcases others l b live with ⟨t,hit,ne,none,eq,le⟩|⟨_,out⟩
    · have := lay.separate t hit slot mem ne
      rw [none] at held
      change b.baseAddr ≤ j ∧ j < b.baseAddr+b.size at held
      rw [eq] at held
      rcases this with before|after
      · exact .inl (Nat.lt_of_lt_of_le held.2 (by omega))
      · exact .inr (Nat.le_trans (by omega) held.1)
    have := out j held
    omega
  intro l b live
  rcases others l b live with ⟨t,hit,ne,_,eq,le⟩|⟨out,_⟩
  · have := lay.separate t hit slot mem ne
    rw [eq]
    rcases this with before|after
    · right; rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left le _) before) _
    · exact .inl (by omega)
  rcases out with left|right
  · exact .inr (Nat.le_trans left (Nat.le_add_right ..))
  · exact .inl (Nat.le_trans (by omega) right)

theorem stackAllocChecked {next} (ready : ReadyHost e h .any launch W)
    (rel : FlatStackRel view base img p fn pt fr root fp m state a v)
    (rip : a.rip = pc view base i)
    (path : Inside (.step (.stackAlloc k n al d) next) fn.body)
    (spec : f.native.frame = fr.spec)
    (lookup : fr.stack.lookup k = some slot.offset)
    (mem : slot ∈ fr.spec.slots) (sz : max 1 n ≤ slot.size)
    (align : slot.align.IsPowerOfTwo) (le : al ≤ slot.align)
    (win : Window view p l f i j [.x (.leaDisp r .rsp slot.offset)])
    (idx : Indexed state.heap) (fresh : state.heap.getBlock state.heap.nextLoc = none)
    (unused : state.stackSlots.lookup k = none)
    (space : state.stackUsed + rawPaddedStackBytes n al ≤ limit)
    (others : OtherBlocks state.toMSSACore m fr (a.gpr.get .rsp).toNat slot)
    (cont : let pos := (a.gpr.get .rsp).toNat+slot.offset
      ∀ g, fr.stack.lookup k = some slot.offset → let t := pushed state.toMSSACore k n al d pos g
      stepMSSAInstr ⟨p,limit⟩ (choose state.toMSSACore {allocAddr := some pos})
        (.stackAlloc k n al d) = some (t,[]) →
      HeapRel fp v g m → ValRel g (.ptr state.heap.nextLoc 0) (Bits.ofNat 64 pos) →
      (∀ i b, Live state.heap i b → Live g i b) →
      Block h.config fp W goal Q {a.set (reg r) (Bits.ofNat 64 pos) with rip := pc view base j} v) :
    Block h.config fp W goal Q a v := by
  obtain ⟨_,_,frame,_⟩ := rel.stack.frames
  obtain ⟨big,power,layout⟩ := checkedSlots win spec
  obtain ⟨_,bound,_,divides,aligned⟩ := layout.slot _ mem
  have enough := Nat.le_of_dvd (by omega : 0 < fr.spec.align) (Nat.dvd_of_mod_eq_zero divides)
  have link : fr.link = true := by
    cases eq : fr.link with
    | true => rfl
    | false => have := (frame.leaf eq).1; omega
  have pow := scalarStackAlloc win.ok frame.member path
  have off : slot.offset % al = 0 := alignedSlot (off := 0) pow align le aligned rfl
  obtain ⟨sep,vacant⟩ := separateLocal (n := n) layout mem (by omega) others
  exact stackAlloc ready rel rip path lookup win link power (Nat.le_trans le enough)
    off (by omega) idx fresh unused space sep vacant cont

end LambekX86Proof.Flat.Mem
