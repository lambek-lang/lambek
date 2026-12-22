import LambekX86Proof.ValFlatStitchBounds

/-! Address reservation has two outcomes. The mapped case supplies scratch
space immediately. The other case records the missing page until the first
actual write. A blanket assumption of StackRoom would eliminate this case. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu Ctrl StackFault

variable {c : Context} {first top : Nat} {a b d : IntRegs} {v y z : V}
  {p word : U64} {fp : Footprint}

theorem gapNoScratch (gap : Gap y p) (inside : p.toNat < top) :
    ¬ Scratch fp y p.toNat top := by
  intro mapped
  obtain ⟨_,read,_⟩ := mapped _ (Nat.le_refl _) inside
  obtain ⟨_,found,_⟩ := read.head
  obtain ⟨_,hit,_⟩ := lookupPage (v := y) found
  rw [gap.absent] at hit
  contradiction

/-- Either every byte of the reservation is accessible, or the cursor
lies in the one-page gap and there is no such scratch region. -/
theorem Body.reservation (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y) (small : stackNeed c.fn.native ≤ pageBytes) :
    let cursor := (b.gpr.get .rsp).toNat-headroom
    Scratch c.fp y cursor top ∨
      (Gap y (Bits.ofNat 64 cursor) ∧ ¬Scratch c.fp y cursor (b.gpr.get .rsp).toNat) := by
  let addr := (b.gpr.get .rsp).toNat
  let q := Bits.ofNat 64 (addr-headroom)
  have eq : q.toNat = addr-headroom :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (b.gpr.get .rsp).isLt)
  obtain ⟨offset,probe,_⟩ := here.slotBelow entry small (d := headroom) (by decide)
  change q.toNat + headroom = addr at offset
  by_cases mapped : y.kernel.stack.low * pageBytes ≤ q.toNat
  · rw [eq] at mapped
    exact .inl fun j lo => probe.stack j (Nat.le_trans mapped lo)
  have gap := (probe.unmapped (Nat.lt_of_not_ge mapped)).1
  have lt : q.toNat < addr := offset ▸ Nat.lt_add_of_pos_right (by decide : 0 < headroom)
  have neg := gapNoScratch (fp := c.fp) (top := addr) (p := q) gap lt
  rw [eq] at neg
  exact .inr ⟨gap,neg⟩

/-- At the minimum aligned positive launch gap even a frameless leaf
cannot assume that the full transient push area is present. -/
theorem Body.minimum (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y) (small : stackNeed c.fn.native ≤ pageBytes)
    (minimum : top = y.kernel.stack.low * pageBytes + 16) :
    ¬Scratch c.fp y ((b.gpr.get .rsp).toNat-24) (b.gpr.get .rsp).toNat := by
  have stack := here.2.2.2.1
  have high : pageBytes ≤ top := by
    have := stack.before
    unfold pageBytes at *
    omega
  have fits := (here.bounds entry (Nat.le_trans small high)).2.2.1
  obtain ⟨offset,probe,_⟩ := here.slotBelow entry small (d := 24) (by decide)
  have gap := (probe.unmapped (by omega)).1
  have neg := gapNoScratch (fp := c.fp) (top := (b.gpr.get .rsp).toNat) gap (by omega)
  rwa [show (b.gpr.get .rsp).toNat-24 = _ from Nat.sub_eq_of_eq_add offset.symm]

theorem Body.noFlatStackRel {img fn pt fr root map state}
    (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y) (small : stackNeed c.fn.native ≤ pageBytes)
    (minimum : top = y.kernel.stack.low * pageBytes + 16) :
    ¬ FlatStackRel c.view c.base img c.prog fn pt fr root c.fp map state b y :=
  fun rel => here.minimum entry small minimum rel.room.pushes

private theorem newLow {k l addr cursor : Nat} (hit : k * pageBytes ≤ addr)
    (miss : addr < l * pageBytes) (near : l * pageBytes ≤ cursor + pageBytes) :
    k * pageBytes ≤ cursor := by
  have lt : k < l := Nat.lt_of_not_ge fun ge =>
    Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_right _ ge) hit) miss
  apply Nat.le_of_add_le_add_right
  rw [← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right pageBytes lt) near

/-- A successful write into the missing page maps the whole pending
reservation, including the part at smaller addresses than the write. -/
theorem pendingMapped {cursor : Nat} (pages : StackPages fp y first top)
    (requested : Probe fp y first top p)
    (missing : p.toNat < y.kernel.stack.low * pageBytes)
    (near : y.kernel.stack.low * pageBytes ≤ cursor + pageBytes)
    (written : Stored fp y first top p word b d z) :
    StackPages fp z first top ∧ Scratch fp z cursor top := by
  have after := (pages.stored requested written).1
  refine ⟨after,fun j lo => after.mapped j (Nat.le_trans ?_ lo)⟩
  exact newLow (pages.stored requested written).2.1 missing near

end LambekX86Proof.Flat.Stitch
