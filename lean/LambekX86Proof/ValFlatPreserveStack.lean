import LambekX86Proof.ValFlatStitchPending

/-! A stack reservation describes a byte interval. An access in the upper
part can succeed without mapping the lower part. Keep the guard until an
access reaches the missing page. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Alu StackFault

structure Pending (v : V) (cursor : Nat) : Prop where
  missing : cursor < v.kernel.stack.low * pageBytes
  near : v.kernel.stack.low * pageBytes ≤ cursor + pageBytes
  guardPage : GuardPage v

structure Reservation (fp : Footprint) (v : V) (first top cursor : Nat) : Prop where
  pages : StackPages fp v first top
  state : (v.kernel.stack.low * pageBytes ≤ cursor ∧ Scratch fp v cursor top) ∨ Pending v cursor

variable {fp : Footprint} {v y : V} {first top cursor : Nat} {p word : U64}
  {a b d : IntRegs} {c : Context}

theorem Body.reserve (entry : MainEntry c.view c.layout c.base first top c.launch c.fp a v)
    (here : Body c first top a v b y) (small : stackNeed c.fn.native ≤ pageBytes) :
    Reservation c.fp y first top ((b.gpr.get .rsp).toNat - headroom) := by
  have loaded := here.2.2.2.1
  refine ⟨StackPages.loaded loaded, ?_⟩
  by_cases mapped : y.kernel.stack.low * pageBytes ≤ (b.gpr.get .rsp).toNat - headroom
  · exact .inl ⟨mapped,fun j lo => loaded.stack j (Nat.le_trans mapped lo)⟩
  have high : pageBytes ≤ top := by
    have := loaded.before
    have := loaded.above
    unfold pageBytes at *
    omega
  obtain ⟨_,room,_,size⟩ := here.bounds entry (Nat.le_trans small high)
  have above := loaded.above
  have within : top ≤ (b.gpr.get .rsp).toNat - headroom + pageBytes := by omega
  exact .inr ⟨Nat.lt_of_not_ge mapped,by omega,here.stackGuard.guardPage⟩

namespace Reservation

theorem probe (r : Reservation fp v first top cursor)
    (lo : cursor ≤ p.toNat) (hi : p.toNat + 8 ≤ top) (al : p.toNat % 8 = 0) :
    Probe fp v first top p := by
  rcases r.state with mapped | pending
  · exact r.pages.probe al hi (fun lt => False.elim
      (Nat.not_lt.mpr (Nat.le_trans mapped.1 lo) lt))
  exact pending.guardPage.probe r.pages al hi
    (Nat.le_trans pending.near (Nat.add_le_add_right lo _))

theorem mapped (pages : StackPages fp v first top)
    (low : v.kernel.stack.low * pageBytes ≤ cursor) :
    Reservation fp v first top cursor :=
  ⟨pages,.inl ⟨low,fun j lo => pages.mapped j (Nat.le_trans low lo)⟩⟩

theorem shrink {next : Nat} (r : Reservation fp v first top cursor)
    (le : cursor ≤ next) : Reservation fp v first top next := by
  by_cases low : v.kernel.stack.low * pageBytes ≤ next
  · exact mapped r.pages low
  have wait := r.state.resolve_left (fun h => low (Nat.le_trans h.1 le))
  exact ⟨r.pages,.inr ⟨Nat.lt_of_not_ge low,
    Nat.le_trans wait.near (Nat.add_le_add_right le _),wait.guardPage⟩⟩

theorem store (r : Reservation fp v first top cursor) (p word : U64) :
    Reservation fp (storeAt v p word) first top cursor := by
  rcases r.state with ready | wait
  · exact mapped (r.pages.store ..) ready.1
  exact ⟨r.pages.store ..,.inr ⟨wait.missing,wait.near,
    fun q lo adj => {wait.guardPage q lo adj with }⟩⟩

/-- After a successful access below the old low water mark no gap
remains in this reservation. -/
theorem touched (r : Reservation fp v first top cursor)
    (request : Probe fp v first top p) (inside : cursor ≤ p.toNat)
    (miss : p.toNat < v.kernel.stack.low * pageBytes)
    (write : Stored fp v first top p word b d y) :
    Reservation fp y first top cursor ∧ Scratch fp y cursor top := by
  have wait := r.state.resolve_left (fun h => Nat.not_lt.mpr (Nat.le_trans h.1 inside) miss)
  obtain ⟨pages,room⟩ := pendingMapped r.pages request miss wait.near write
  have low := (r.pages.stored request write).2.1
  have lt : y.kernel.stack.low < v.kernel.stack.low :=
    Nat.lt_of_not_ge fun ge =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right _ ge) low) miss
  have bound : y.kernel.stack.low * pageBytes ≤ cursor := by
    apply Nat.le_of_add_le_add_right
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lt) wait.near
  exact ⟨⟨pages,.inl ⟨bound,room⟩⟩,room⟩

theorem stored (r : Reservation fp v first top cursor)
    (request : Probe fp v first top p) (inside : cursor ≤ p.toNat)
    (write : Stored fp v first top p word b d y) :
    Reservation fp y first top cursor := by
  by_cases miss : p.toNat < v.kernel.stack.low * pageBytes
  · exact (r.touched request inside miss write).1
  obtain ⟨z,path,_,rfl,_⟩ := write
  rcases path with rfl | grew
  · exact r.store ..
  have lt := grew.below
  unfold pageOf pageBytes at lt
  unfold pageBytes at miss
  omega

end Reservation
end LambekX86Proof.Flat.Stitch
