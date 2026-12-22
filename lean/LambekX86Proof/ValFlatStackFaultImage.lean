import LambekX86Proof.ValFlatStackFaultRules

/-! Startup state before the first call. Track the real lower bound, even
when RSP is exactly at the start of the bottom page. -/
namespace LambekX86Proof.Flat.Start
open X86 X86.User X86.User.Linux RuntimeWP StackFault

variable {view : ElfView} {imgBase top first : Nat} {f : Footprint}
  {v y : V} {ω : Type} {h : Host} {launch : Launch}
  {s : Closed interface State ω} {x : ProcessImage}

structure LoadedStack (view : ElfView) (imgBase first : Nat) (f : Footprint)
    (v : V) (top : Nat) (launch : Launch) : Prop where
  code : Code view imgBase f v
  apart : v.kernel.space.Apart
  aligned : top % 16 = 0
  low : top ≤ taskSize
  above : v.kernel.stack.low * pageBytes ≤ top
  heap : HeapReady v
  spare : Spare f v
  filter : (v.kernel.task 0).seccomp = launch.seccomp
  silent : v.trace = []
  bss : Scratch f v (imgBase + view.bssVaddr) (imgBase + view.bssVaddr + 32)
  alignedBss : (imgBase + view.bssVaddr) % 8 = 0
  after : imgBase + view.baseVaddr + view.textBytes.length ≤ imgBase + view.bssVaddr
  before : imgBase + view.bssVaddr + 32 ≤ v.kernel.stack.low * pageBytes
  stack : Scratch f v (v.kernel.stack.low * pageBytes) top
  ro : ∀ off addr bs, view.roRange = some (off,addr,bs) →
    addr + bs.length ≤ view.bssVaddr ∧
    PointsTo v.kernel.space f v.mem .read (imgBase + addr) bs
  reserve : Reserve f v first
  empty : v.kernel.pending = []
  gap : top = v.kernel.stack.low * pageBytes → Gap v (stackAt top 8)

theorem initialGap (i : InitialImage view imgBase h launch s x) {sp : U64}
    (low : sp.toNat < 2 ^ 47) (below : pageOf sp + 1 = x.stackLow) :
    Gap s.machine.view sp := by
  have guard : 0 < h.boot.guard := by
    have := i.valid.settings
    simp only [Settings.valid,Bool.and_eq_true,ltb_iff] at this
    exact this.1.1.1.2
  have free : x.pages.get (pageOf sp) = none := by
    apply Option.not_isSome_iff_eq_none.mp
    intro mapped
    have := i.valid.stackRoom _ mapped (show pageOf sp < x.stackLow by omega)
    have := i.valid.stackSize.2.2.2.1
    omega
  rw [i.machine]
  have lt : pageOf sp < x.stackLow := by omega
  refine ⟨lt,?_,?_⟩
  · change (x.state h.boot launch).surelyFree _ = _
    have small : pageOf sp < maxPages := by unfold pageOf pageBytes maxPages; omega
    have test : (x.stackLow ≤ᵇ pageOf sp) = false := decide_eq_false (Nat.not_le.mpr lt)
    simp [MmState.surelyFree,MmState.surelyUnmapped,ProcessImage.state,PageRange.contains,
      free,small,test]
  · intro j lo hi
    change j < x.stackLow at hi
    rw [show j = pageOf sp by omega]
    exact free

theorem LoadedStack.initial (i : InitialImage view imgBase h launch s x) :
    LoadedStack view imgBase x.frames s.kernel.space.footprint s.machine.view x.rsp launch := by
  have room : x.stackLow * pageBytes ≤ x.rsp := by
    have := i.valid.stackSize.2.1
    unfold pageBytes at *
    omega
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
  have stack : Scratch s.kernel.space.footprint s.machine.view
      (x.stackLow * pageBytes) x.rsp := by
    change Scratch s.machine.kernel.space.footprint s.machine.view _ _
    rw [i.machine]
    have apart := i.apart
    change s.machine.kernel.space.Apart at apart
    rw [i.machine] at apart
    intro j lo lt
    have mapped := i.valid.stack j lo (Nat.lt_trans lt hi)
    obtain ⟨a, read, r⟩ := mapped.address (kind := .read) apart rfl
    obtain ⟨b, write, w⟩ := mapped.address (kind := .write) apart rfl
    cases AddressSpace.address_unique read write
    exact ⟨x.contents.get a, .cons read rfl r .nil, .cons write rfl w .nil⟩
  have low : x.rsp ≤ taskSize := by
    obtain ⟨_,found⟩ := i.valid.stack x.rsp room hi
    have := i.valid.low _ (Option.isSome_iff_exists.mpr ⟨_,found⟩)
    unfold taskSize pageBytes userPages at *
    omega
  have floor : s.machine.view.kernel.stack.low = x.stackLow := by rw [i.machine]; rfl
  have after : imgBase + view.baseVaddr + view.textBytes.length ≤ imgBase + view.bssVaddr := by
    rw [i.parsed.size, Nat.add_assoc]
    exact Nat.add_le_add_left i.parsed.afterText _
  have before := i.belowStack
  have heap := initialHeap i
  refine ⟨⟨i.text,i.low⟩,i.apart,i.rsp,low,floor.symm ▸ room,heap,initialSpare _ heap,
    ?_,rfl,?_,?_,after,floor.symm ▸ before,floor.symm ▸ stack,
    fun off addr bs eq => ⟨(i.parsed.data off addr bs eq).2.2.2.2.2.2,i.ro off addr bs eq⟩,
    Reserve.initial i,?_,?_⟩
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
  · rw [i.machine]; rfl
  · intro eq
    rw [floor] at eq
    unfold taskSize pageBytes at low
    have addr : (stackAt x.rsp 8).toNat = x.rsp-8 := Nat.mod_eq_of_lt (by omega)
    refine initialGap i (by omega) ?_
    unfold pageOf
    rw [addr]
    unfold pageBytes at *
    omega

namespace LoadedStack
variable (u : LoadedStack view imgBase first f v top launch)
include u

theorem addr (d : Nat) : (stackAt top d).toNat = top-d := by
  have := u.low
  unfold taskSize pageBytes at this
  exact Nat.mod_eq_of_lt (by omega)

theorem up (d : Nat) (le : d+8 ≤ 16) : stackAt top (d+8) + 8#64 = stackAt top d := by
  have := u.before
  have := u.above
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = BitVec.ofNat 64 _
  rw [← BitVec.ofNat_add, show top-(d+8)+8 = top-d by omega]

theorem probe : Probe f v first top (stackAt top 8) := by
  have := u.above
  have := u.before
  have low := u.low
  have := u.aligned
  have := u.addr 8
  unfold taskSize pageBytes at low
  refine ⟨by omega,by omega,by omega,u.stack,u.apart,fun h => ⟨u.gap ?_,u.reserve,u.empty⟩⟩
  unfold pageBytes at *
  omega

theorem framed (room : v.kernel.stack.low * pageBytes + 56 ≤ top) :
    Framed view imgBase (v.kernel.stack.low * pageBytes) f v top launch := by
  have := u.after
  have := u.before
  exact ⟨⟨⟨u.code,u.apart,u.aligned,u.low,by omega,fun j lo => u.stack j (Nat.le_trans (Nat.le_sub_of_add_le room) lo)⟩,
    u.heap,u.spare,u.filter,u.silent,u.bss,u.alignedBss,u.after,by omega⟩,u.stack,u.ro⟩

theorem write (p w : U64) (above : imgBase + view.bssVaddr ≤ p.toNat) :
    LoadedStack view imgBase first f (storeAt v p w) top launch := by
  refine { u with
    code := ⟨u.code.text.store_outside u.apart (.inl (Nat.le_trans u.after above)),u.code.low⟩
    heap := storeHeap u.heap _ _
    bss := u.bss.changeMem _
    stack := u.stack.changeMem _
    reserve := u.reserve.store _ _
    gap := fun h => {u.gap h with }
    ro := ?_ }
  intro off addr bs eq
  obtain ⟨le,held⟩ := u.ro _ _ _ eq
  exact ⟨le,held.store_outside u.apart (.inl (by omega))⟩

theorem grow (g : Growth f v y first (pageOf (stackAt top 8))) :
    LoadedStack view imgBase first f y top launch := by
  have floor := g.same.2.2.2
  have below := g.below
  have before := u.before
  have above := u.above
  have newRoom : y.kernel.stack.low * pageBytes < top := by
    rw [floor]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right below (by decide)) above
  refine ⟨g.code u.code,g.apart u.apart,u.aligned,u.low,Nat.le_of_lt newRoom,g.heap u.heap,g.spare u.spare,
    ?_,g.same.2.1.trans u.silent,?_,u.alignedBss,u.after,?_,floor.symm ▸ g.scratch u.stack,
    ?_,g.remaining,?_,fun h => (Nat.ne_of_lt newRoom h.symm).elim⟩
  · rw [g.result]; exact u.filter
  · intro j lo hi
    obtain ⟨b,rd,wr⟩ := u.bss j lo hi
    exact ⟨b,g.keep rd,g.keep wr⟩
  · let j := imgBase + view.bssVaddr + 31
    obtain ⟨_,rd,_⟩ := u.bss j (by unfold j;omega) (by unfold j;omega)
    obtain ⟨_,found,_⟩ := rd.head
    obtain ⟨_,mapped,_⟩ := lookupPage (v := v) found
    apply Classical.byContradiction
    intro bad
    rw [g.free _ (by unfold j pageBytes at *;omega) (by unfold j pageBytes at *;omega)] at mapped
    contradiction
  · intro off a bs eq
    obtain ⟨le,held⟩ := u.ro _ _ _ eq
    exact ⟨le,g.keep held⟩
  · rw [g.result]; exact u.empty

end LoadedStack
end LambekX86Proof.Flat.Start
