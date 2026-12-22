import LambekX86Proof.RuntimeStack

namespace LambekX86Proof.RuntimeWP
open X86 X86.User X86.User.Linux X86.Insn

variable {view : ElfView} {imgBase off n : Nat} {i : Instr} {f : Footprint}
  {a : IntRegs} {v : V} {ω : Type} {W : World interface ω} {e h A launch}
  {goal : TraceSpec interface}

variable {sp target ptr base len : U64} {Q : Post} {y : V}

variable {top : Nat} {s : Closed interface State ω} {x : ProcessImage} {launch : Launch}

structure Entry (view : ElfView) (imgBase : Nat) (f : Footprint) (v : V)
    (top : Nat) (launch : Launch) : Prop extends StackRoom view imgBase f v top where
  heap : HeapReady v
  spare : Spare f v
  filter : (v.kernel.task 0).seccomp = launch.seccomp
  silent : v.trace = []
  bss : Scratch f v (imgBase + view.bssVaddr) (imgBase + view.bssVaddr + 32)
  alignedBss : (imgBase + view.bssVaddr) % 8 = 0
  after : imgBase + view.baseVaddr + view.textBytes.length ≤ imgBase + view.bssVaddr
  before : imgBase + view.bssVaddr + 32 ≤ top - 56

theorem Entry.store (u : Entry view imgBase f v top launch) (p word : U64)
    (above : imgBase + view.baseVaddr + view.textBytes.length ≤ p.toNat) :
    Entry view imgBase f (storeAt v p word) top launch :=
  {u with toStackRoom := u.toStackRoom.store p word above, heap := storeHeap u.heap _ _,
          bss := u.bss.changeMem _}

private theorem vdsoMapped {boot : Boot} (ok : x.HasVdso boot boot.vdsoFile) :
    ∀ j ∈ x.vdso.toList, (x.pages.get j).isSome := by
  intro j mem
  cases eq : boot.vdsoFile with
  | none =>
    rw [eq] at ok
    rw [ok.2.1] at mem
    contradiction
  | some lib =>
    rw [eq] at ok
    obtain ⟨page, l⟩ := ok
    obtain ⟨k, within, rfl⟩ := List.mem_range'.mp mem
    rw [Nat.one_mul]
    have hi := l.pages.2
    unfold PageRange.stop pagesFor pageBytes at hi
    by_cases small : x.vdso.first + k < page
    · obtain ⟨_, mapped⟩ := l.data _ (by omega) small
      rw [mapped]; rfl
    let i := (x.vdso.first + k - page)*4096
    obtain ⟨_, mapped⟩ := (l.image i (by unfold i; omega)).1
    rw [show (page * pageBytes + i) / pageBytes = x.vdso.first + k by
      unfold pageBytes i; omega] at mapped
    rw [mapped]; rfl

theorem initialHeap (i : InitialImage view imgBase h launch s x) : HeapReady s.machine.view := by
  rw [i.machine]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, vdsoMapped i.valid.vdso, ?_, ?_⟩
  · intro j m found
    exact Nat.lt_of_lt_of_le (i.valid.unused.1 j m found) (Nat.le_add_right _ _)
  · intro a large
    exact i.valid.unused.2 a (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) large)

theorem initialSpare (v : V) (heap : HeapReady v) : Spare v.kernel.space.footprint v := by
  intro p high
  refine ⟨trivial, ?_⟩
  rintro ⟨⟨la, found⟩, _⟩
  obtain ⟨_, eq, rfl⟩ := lookupPage (v := v) found
  have := heap.bounded _ _ eq
  unfold pageBytes at *
  omega

private theorem rspBounds (i : InitialImage view imgBase h launch s x) :
    x.rsp < x.stackTop ∧ x.rsp ≤ taskSize := by
  obtain ⟨layout, laid⟩ := i.stack
  obtain ⟨_, read⟩ := laid.holdsArgBlock
  have nz : 0 < (Stack.argBlock layout.stringsAddr launch.args launch.env x.auxv).length := by
    simp [Stack.argBlock, toBytes8]; omega
  have atZero := (read 0 nz).trans (List.getElem?_eq_getElem nz)
  have hi : x.rsp < x.stackTop := by
    change (if (Bits.ofNat 64 (x.rsp + 0)).toNat <ᵇ x.stackTop then _ else none) = some _ at atZero
    have h := (Option.ite_none_right_eq_some.mp atZero).1
    rw [Nat.add_zero, ProcessImage.rsp, Bits.ofNat, Bits.toNat, BitVec.ofNat_toNat] at h
    exact ltb_iff.mp h
  obtain ⟨_, found⟩ := i.valid.stack x.rsp (by
    have := i.valid.stackSize.2.1
    unfold pageBytes at *; omega) hi
  have := i.valid.low _ (Option.isSome_iff_exists.mpr ⟨_, found⟩)
  unfold taskSize pageBytes userPages at *
  exact ⟨hi, by omega⟩

private theorem initialScratch (i : InitialImage view imgBase h launch s x)
    (room : x.stackLow * pageBytes + 56 ≤ x.rsp) (hi : x.rsp < x.stackTop) :
    Scratch s.kernel.space.footprint s.machine.view (x.rsp - 56) x.rsp := by
  change Scratch s.machine.kernel.space.footprint s.machine.view _ _
  rw [i.machine]
  have apart := i.apart
  change s.machine.kernel.space.Apart at apart
  rw [i.machine] at apart
  intro j lo lt
  have mapped := i.valid.stack j (Nat.le_trans (Nat.le_sub_of_add_le room) lo) (Nat.lt_trans lt hi)
  obtain ⟨a, read, r⟩ := mapped.address (kind := .read) apart rfl
  obtain ⟨b, write, w⟩ := mapped.address (kind := .write) apart rfl
  cases AddressSpace.address_unique read write
  exact ⟨x.contents.get a, .cons read rfl r .nil, .cons write rfl w .nil⟩

theorem initialEntry (i : InitialImage view imgBase h launch s x)
    (room : 56 ≤ launch.stackBytes) :
    Entry view imgBase s.kernel.space.footprint s.machine.view x.rsp launch := by
  have stack : x.stackLow * pageBytes + 56 ≤ x.rsp := by
    have := i.valid.stackAbove
    have mapped := i.valid.stackSize.2.2.1
    unfold Launch.stackBytes pageBytes at *
    omega
  have after : imgBase + view.baseVaddr + view.textBytes.length ≤ imgBase + view.bssVaddr := by
    rw [i.parsed.size, Nat.add_assoc]
    exact Nat.add_le_add_left i.parsed.afterText _
  have before := i.belowStack
  obtain ⟨hi, low⟩ := rspBounds i
  have heap := initialHeap i
  refine ⟨⟨⟨i.text, i.low⟩, i.apart, i.rsp, low, by omega, initialScratch i stack hi⟩,
    heap, initialSpare _ heap, ?_, rfl, ?_, ?_, after, by omega⟩
  · rw [i.machine]; rfl
  · intro j lo lt
    let k := j - (imgBase + view.bssVaddr)
    have eq : imgBase + view.bssVaddr + k = j := by unfold k; omega
    have atK : (List.replicate 32 0#8)[k]? = some 0#8 := by
      rw [List.getElem?_replicate, ite_eq_left (show k < 32 by unfold k; omega)]
    obtain ⟨a, r, val, allow⟩ := i.readBss.byte k _ atK
    obtain ⟨b, w, val', perm⟩ := i.writeBss.byte k _ atK
    rw [eq] at r w
    exact ⟨_, .cons r val allow .nil, .cons w val' perm .nil⟩
  · have := i.aligned
    have := i.parsed.aligned
    unfold pageBytes at *
    omega

end LambekX86Proof.RuntimeWP
