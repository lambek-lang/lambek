import LambekX86Proof.ValFlatAnchoredFrontier

/-! A mapped return slot is sufficient for a one-page reservation,
including the optional frame link and the alignment adjustment. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl

structure Geometry (f : NativeFrame) (sp ret : Nat) : Prop where
  small : f.bytes ≤ pageBytes
  align : f.bytes ≠ 0 → f.align ≤ pageBytes
  power : f.align.IsPowerOfTwo
  pad : f.bytes ≠ 0 → sp % f.align = 0
  aligned : sp % 8 = 0
  hi : sp + f.bytes ≤ ret
  distance : ret + 8 + headroom ≤ sp + pageBytes

variable {c : Context} {v y : V} {a b : IntRegs} {bp : U64} {e first top : Nat}
  {fp : Footprint} {f : NativeFrame} {sp ret : Nat}

theorem Prologue.geometry (p : Prologue c a v bp b y)
    (low : pageBytes ≤ bp.toNat) :
    Geometry c.fn.native.frame (b.gpr.get .rsp).toNat (a.gpr.get .rsp).toNat := by
  obtain ⟨bytes,power,mult⟩ := checkedAlignment c
  have align := p.aligned
  have small := (checkFlatX86_page c.valid c.placed c.member).2
  rw [p.regs,← p.addr]
  unfold stackNeed at small
  unfold entered
  cases link : linked c.fn.native with
  | false =>
    have ok := (Bool.and_eq_true_iff.mp
      ((checkFlatX86_checked c.valid c.placed).2.2 _ c.member)).1
    simp only [frameOK,Bool.and_eq_true,Bool.or_eq_true,link,Bool.false_eq_true,
      false_or,beq_iff_eq] at ok
    have zero := ok.2.1
    simp only [show (entryFrame c.fn.native).link = false from link,Bool.false_eq_true,
      ↓reduceIte,← p.addr]
    refine ⟨by omega,fun nz => (nz zero).elim,power,fun nz => (nz zero).elim,
      by omega,by omega,?_⟩
    unfold headroom pageBytes
    omega
  | true =>
    rw [link] at small
    simp only [show (entryFrame c.fn.native).link = true from link,
      ↓reduceIte,Table.get_set_self] at small ⊢
    obtain ⟨aligned,pad,le,eq⟩ :=
      reserved_bounds (g := entryFrame c.fn.native) (bp := bp) (by
        change c.fn.native.frame.bytes ≤ _
        omega) align bytes power mult
        (show c.fn.native.frame.align < 2^64 by unfold pageBytes at *; omega)
    change pad ≤ c.fn.native.frame.align - 16 at le
    change _ + c.fn.native.frame.bytes + pad = _ at eq
    have al := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_trans mult (Nat.dvd_of_mod_eq_zero aligned)))
    exact ⟨by omega,fun _ => by omega,power,fun _ => aligned,al,by omega,by omega⟩

theorem Geometry.reserve (g : Geometry f sp ret)
    (pages : StackPages fp y first top) (mapped : y.kernel.stack.low * pageBytes ≤ ret)
    (guarded : StackGuard y) :
    Reservation fp y first top (sp-headroom) := by
  by_cases le : y.kernel.stack.low * pageBytes ≤ sp-headroom
  · exact .mapped pages le
  have := g.distance
  exact ⟨pages,.inr ⟨Nat.lt_of_not_ge le,by omega,guarded.guardPage⟩⟩

theorem Geometry.floor (g : Geometry f sp ret)
    (guarded : StackGuard y) (floor : ImageBelow e y) (pos : 0 < e)
    (mapped : y.kernel.stack.low * pageBytes ≤ ret) :
    e + headroom ≤ sp := by
  have := floor.gap guarded pos
  have := g.distance
  omega

end LambekX86Proof.Flat.Stitch
