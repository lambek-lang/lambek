import LambekX86Proof.ValFlatPreserve

/-! The wrapper enters the user function with an aligned pair of
stack words. The return address has been written, so the adjacent
frame pointer can be pushed on the same page. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

variable {c : Context} {first top : Nat} {a b : IntRegs} {v y z : V}
  {sp target : U64}

theorem Body.linkedAlignment (here : Body c first top a v b y)
    (small : stackNeed c.fn.native ≤ pageBytes) (link : linked c.fn.native = true) :
    (b.gpr.get .rsp).toNat % 16 = 0 := by
  have stack := here.2.2.2.1
  have bound : pageBytes ≤ top := by
    have := stack.before
    have := stack.above
    unfold pageBytes at *
    omega
  have enough := Nat.le_trans small bound
  simp only [stackNeed,link,↓reduceIte] at enough small
  have al := stack.aligned
  obtain ⟨bytes,power,mult⟩ := checkedAlignment c
  have size : c.fn.native.frame.bytes ≤ (stackAt top 16).toNat := by rw [stack.addr]; omega
  have aligned := (reserved_bounds (g := entryFrame c.fn.native) (bp := stackAt top 16)
    size (by rw [stack.addr]; omega) bytes power mult
    (by change c.fn.native.frame.align < _; unfold pageBytes at small; omega)).1
  rw [here.1]
  simp only [entered,show (entryFrame c.fn.native).link = true from link,
    ↓reduceIte,Table.get_set_self]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans mult (Nat.dvd_of_mod_eq_zero aligned))

def PushSpace (fp : Footprint) (v : V) (endText : Nat) (sp : U64) : Prop :=
  ∃ bp : U64, bp.toNat + 8 = sp.toNat ∧ bp.toNat % 16 = 0 ∧
    endText ≤ bp.toNat ∧ ∃ old, Slot fp v bp old

theorem Body.pushSpace (here : Body c first top a v b y)
    (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (small : stackNeed c.fn.native ≤ pageBytes) (link : linked c.fn.native = true)
    (offset : sp.toNat + 8 = (b.gpr.get .rsp).toNat)
    (done : CallResult c first top y sp target z) :
    PushSpace c.fp z (c.base + c.view.baseVaddr + c.view.textBytes.length) sp := by
  let bp := Bits.ofNat 64 ((b.gpr.get .rsp).toNat-16)
  obtain ⟨addr,probe,above⟩ := here.slotBelow entry small (d := 16) (by decide)
  change bp.toNat + 16 = _ at addr
  have align := here.linkedAlignment small link
  have aligned : bp.toNat % 16 = 0 := by omega
  have low : z.kernel.stack.low * pageBytes ≤ bp.toNat := by
    have h := done.above
    unfold pageBytes at *
    omega
  have fits := probe.fits
  obtain ⟨old,len,rd,wr⟩ := done.stack.mapped.slotBytes 8 low fits
  have smallAddr := done.slot.low
  exact ⟨bp,by omega,aligned,above,old,by omega,by omega,rd,wr,len⟩

end LambekX86Proof.Flat.Stitch
