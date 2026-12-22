import LambekX86Proof.ValFlatStitchIndirect

/-! Derive alignment, the maximum displacement and separation from the
loaded image for stack accesses following the initial prologue. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl StackFault

variable {c : Context} {first top : Nat} {a b : IntRegs} {v y : V}

theorem checkedAlignment (c : Context) :
    let f := c.fn.native.frame
    f.bytes % 16 = 0 ∧ f.align.isPowerOfTwo ∧ 16 ∣ f.align := by
  have ok := (checkFlatX86_frame c.valid c.placed c.member).1
  rw [V5.frameOK] at ok
  split at ok
  · contradiction
  rename_i align
  simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,not_or,Decidable.not_not,Nat.not_lt] at align
  have le : 16 ≤ c.fn.native.frame.align := align.1.1
  have power := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mp
    (And.intro (by omega : c.fn.native.frame.align ≠ 0) align.1.2)
  refine ⟨align.2,power,?_⟩
  obtain ⟨k,eq⟩ := power
  rw [eq] at le ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^4 ≤ 2^k from le))

/-- The arithmetic bound does not require the reservation to be mapped.
The lower bound excludes wrapping the subtraction through zero. -/
theorem Body.bounds (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y)
    (enough : stackNeed c.fn.native ≤ top) :
    let sp := (b.gpr.get .rsp).toNat
    sp % 8 = 0 ∧ headroom ≤ sp ∧ sp+8 ≤ top ∧ top+headroom ≤ sp + stackNeed c.fn.native := by
  have stack := here.2.2.2.1
  have al := stack.aligned
  have link := (checkFlatX86_frame c.valid c.placed c.member).2
  have sp := entry.2.1
  have eq := here.1
  dsimp only
  rw [eq]
  unfold stackNeed at enough link ⊢
  unfold entered
  cases on : linked c.fn.native with
  | false =>
    rw [on] at enough
    simp only [show (entryFrame c.fn.native).link = false from on,Bool.false_eq_true,
      ↓reduceIte] at enough ⊢
    rw [sp,stack.addr]
    omega
  | true =>
    rw [on] at enough link
    simp only [show (entryFrame c.fn.native).link = true from on,↓reduceIte] at enough link ⊢
    rw [Table.get_set_self]
    obtain ⟨bytes,power,mult⟩ := checkedAlignment c
    have size : c.fn.native.frame.bytes ≤ (stackAt top 16).toNat := by rw [stack.addr]; omega
    obtain ⟨aligned,pad,padLe,endAt⟩ :=
      reserved_bounds (g := entryFrame c.fn.native) (bp := stackAt top 16) size
        (by rw [stack.addr]; omega) bytes power mult
        (show c.fn.native.frame.align < 2^64 by omega)
    rw [stack.addr] at endAt
    have atEight := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_trans mult (Nat.dvd_of_mod_eq_zero aligned)))
    change pad ≤ c.fn.native.frame.align - 16 at padLe
    change _ + c.fn.native.frame.bytes + pad = _ at endAt
    exact ⟨atEight,by omega,by omega,by omega⟩

theorem Body.above {p : U64} (here : Body c first top a v b y)
    (probe : Probe c.fp y first top p) :
    c.base + c.view.baseVaddr + c.view.textBytes.length ≤ p.toNat := by
  have stack := here.2.2.2.1
  have before := stack.before
  apply Nat.le_trans stack.after
  apply Nat.le_of_not_gt
  intro lt
  have gap := (probe.unmapped (by omega)).1
  let j := c.base+c.view.bssVaddr
  obtain ⟨_,rd,_⟩ := stack.bss j (Nat.le_refl _) (by unfold j; omega)
  obtain ⟨_,found,_⟩ := rd.head
  obtain ⟨_,hit,_⟩ := lookupPage (v := y) found
  rw [gap.free _ (Nat.div_le_div_right (Nat.le_of_lt lt)) (by unfold j pageBytes at *; omega)] at hit
  contradiction

theorem Body.slotBelow (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y) (small : stackNeed c.fn.native ≤ pageBytes)
    {d : Nat} (distance : 8 ≤ d ∧ d ≤ headroom ∧ d % 8 = 0) :
    let p := Bits.ofNat 64 ((b.gpr.get .rsp).toNat-d)
    p.toNat + d = (b.gpr.get .rsp).toNat ∧ Probe c.fp y first top p ∧
      c.base + c.view.baseVaddr + c.view.textBytes.length ≤ p.toNat := by
  have stack := here.2.2.2.1
  have high : pageBytes ≤ top := by
    have := stack.before
    have := stack.above
    unfold pageBytes at *
    omega
  obtain ⟨al,room,fits,le⟩ := here.bounds entry (Nat.le_trans small high)
  let p := Bits.ofNat 64 ((b.gpr.get .rsp).toNat-d)
  have eq : p.toNat = (b.gpr.get .rsp).toNat-d :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (b.gpr.get .rsp).isLt)
  have probe : Probe c.fp y first top p := here.probe (by omega) (by omega) (by omega)
  exact ⟨by change p.toNat + d = _; omega,probe,here.above probe⟩

end LambekX86Proof.Flat.Stitch
