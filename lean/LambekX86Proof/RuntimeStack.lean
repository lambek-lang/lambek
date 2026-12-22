import LambekX86Proof.RuntimeIo
import LambekX86Proof.RuntimeMap

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {top d : Nat}

def stackAt (top d : Nat) := Bits.ofNat 64 (top-d)

structure StackRoom (view : ElfView) (imgBase : Nat) (f : Footprint) (v : V) (top : Nat) : Prop where
  code : Code view imgBase f v
  apart : v.kernel.space.Apart
  aligned : top % 16 = 0
  low : top ≤ taskSize
  below : imgBase + view.baseVaddr + view.textBytes.length + 56 ≤ top
  room : Scratch f v (top-56) top

theorem StackRoom.addr (s : StackRoom view imgBase f v top) (d : Nat) :
    (stackAt top d).toNat = top-d := by
  have := s.low
  unfold taskSize pageBytes at this
  exact Nat.mod_eq_of_lt (by omega)

theorem StackRoom.up (s : StackRoom view imgBase f v top) (d : Nat) (le : d+8 ≤ 56) :
    stackAt top (d+8) + 8#64 = stackAt top d := by
  have := s.below
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = BitVec.ofNat 64 _
  rw [← BitVec.ofNat_add, show top-(d+8)+8 = top-d by omega]

theorem Scratch.slotBytes {lo hi j : Nat} (s : Scratch f v lo hi) (n : Nat)
    (start : lo ≤ j) (stop : j+n ≤ hi) :
    ∃ bs : List Byte, bs.length = n ∧ PointsTo v.kernel.space f v.mem .read j bs ∧
      PointsTo v.kernel.space f v.mem .write j bs := by
  induction n generalizing j with
  | zero => exact ⟨[], rfl, .nil, .nil⟩
  | succ n ih =>
    obtain ⟨b, r, w⟩ := s j start (by omega)
    obtain ⟨bs, len, rs, ws⟩ := ih (j := j+1) (by omega) (by omega)
    exact ⟨b::bs, congrArg Nat.succ len, r.append rs, w.append ws⟩

theorem StackRoom.slot (s : StackRoom view imgBase f v top) (d : Nat)
    (ok : 8 ≤ d ∧ d ≤ 56 ∧ d%8 = 0) : ∃ bs, Slot f v (stackAt top d) bs := by
  have := s.below
  have al := s.aligned
  have low := s.low
  unfold taskSize pageBytes at low
  obtain ⟨bs, size, r, w⟩ := s.room.slotBytes (j := top-d) 8 (by omega) (by omega)
  exact ⟨bs, by constructor <;> first | exact size | rw [s.addr]; assumption | rw [s.addr]; omega⟩

theorem Scratch.changeMem {lo hi} (s : Scratch f v lo hi) (m : Contents) :
    Scratch f {v with mem := m} lo hi := by
  intro j l r
  obtain ⟨_, read, write⟩ := s j l r
  obtain ⟨a, found, _, allow⟩ := read.head
  obtain ⟨b, dest, _, perm⟩ := write.head
  cases AddressSpace.address_unique found dest
  exact ⟨m.get a, .cons found rfl allow .nil, .cons dest rfl perm .nil⟩

theorem StackRoom.store (s : StackRoom view imgBase f v top) (p word : U64)
    (above : imgBase + view.baseVaddr + view.textBytes.length ≤ p.toNat) :
    StackRoom view imgBase f (storeAt v p word) top :=
  {s with code := ⟨s.code.text.store_outside s.apart (.inl above), s.code.low⟩,
          room := s.room.changeMem _}

theorem StackRoom.above (s : StackRoom view imgBase f v top) (d : Nat) (le : d ≤ 56) :
    imgBase + view.baseVaddr + view.textBytes.length ≤ (stackAt top d).toNat := by
  rw [s.addr]
  have := s.below
  omega

/-- A direct call writes its own next RIP. The stack below and above the slot
remains available to the callee and its caller respectively. -/
theorem doCall (ready : ReadyHost e h A launch W) (s : StackRoom view imgBase f v top)
    {delta : U64} (ins : At view off 5 (.branch (.call .b64 delta)))
    (rip : a.rip = pc view imgBase off) (rsp : a.gpr.get .rsp = stackAt top d)
    (room : d+8 ≤ 56 ∧ d % 8 = 0)
    (retLow : (pc view imgBase (off+5)).toNat < 2^47)
    (dest : pc view imgBase (off+5) + delta = target) (low : target.toNat < 2^47)
    (k : let p := stackAt top (d+8)
         let w := storeAt v p (pc view imgBase (off+5))
         ∀ b : IntRegs, b.rip = target → b.gpr.get .rsp = p → b.gpr.get .rdi = a.gpr.get .rdi →
          b.gpr.get .rsi = a.gpr.get .rsi → StackRoom view imgBase f w top →
          ReturnSlot f w p (pc view imgBase (off+5)) → Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  obtain ⟨_, slot⟩ := s.slot (d+8) (by omega)
  have bound : (pc view imgBase (off+5) + delta).toNat < 2^47 := by rw [dest]; exact low
  exact .compute (ins.fetch s.code rip ready rfl) fun _ _ _ pl rs =>
    .call pl rs slot.aligned slot.low (rsp.trans (s.up d room.1).symm) slot.write slot.size
      bound (k _ dest rfl rfl rfl (s.store _ _ (s.above _ room.1))
        ⟨slot.aligned, slot.low, slot.saved s.apart _, retLow⟩)

theorem doPush (ready : ReadyHost e h A launch W) (s : StackRoom view imgBase f v top)
    (ins : At view off 1 (.stack (.push .b64 (.reg (.low .rbx)))))
    (rip : a.rip = pc view imgBase off) (rsp : a.gpr.get .rsp = stackAt top d)
    (room : d+8 ≤ 56 ∧ d % 8 = 0)
    (k : let p := stackAt top (d+8)
         let w := storeAt v p (a.gpr.get .rbx)
         ∀ b : IntRegs, b.rip = pc view imgBase (off+1) → b.gpr.get .rsp = p →
          StackRoom view imgBase f w top →
          PointsTo w.kernel.space f w.mem .read p.toNat (a.gpr.get .rbx).toBytes →
          Block h.config f W goal Q b w) :
    Block h.config f W goal Q a v := by
  obtain ⟨_, slot⟩ := s.slot (d+8) (by omega)
  exact .compute (ins.fetch s.code rip ready rfl) fun _ _ _ pl rs =>
    .push pl rs slot.aligned slot.low (rsp.trans (s.up d room.1).symm) slot.write slot.size
      (k _ rfl rfl (s.store _ _ (s.above _ room.1)) (slot.saved s.apart _))

theorem StackRoom.aboveStore (s : StackRoom view imgBase f v top) (d : Nat) (le : d+8 ≤ 56)
    (word : U64) : Above f v (storeAt v (stackAt top (d+8)) word) (stackAt top d).toNat := by
  intro kind la bs l held
  refine held.store_outside s.apart (.inr ?_)
  rw [s.addr] at l
  rw [s.addr, toBytes8]
  have := s.below
  omega

end LambekX86Proof.RuntimeWP
