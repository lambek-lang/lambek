import LambekX86Proof.ValFlatAnchoredWalk

/-! The munmap cases of SysWP with preservation of the pending queue
on both the granted and refused paths. -/
namespace LambekX86Proof.Flat.Stitch.Memory
open X86 X86.User X86.User.Linux

variable {ω : Type} {W : World interface ω} {goal : TraceSpec interface} {f : Footprint}
    {i : Nat} {S : Scope} {u : UserRegs} {v : View interface State}
    {Q : UserRegs → View interface State → Prop} {A : Allocator} {e h launch}

def UnmapK (i : Nat) (Q : UserRegs → V → Prop) (u : UserRegs) (v : V) (a len : U64) :=
  ∀ result y, MemoryPost i v y → y.kernel.pending = v.kernel.pending → (Released v y a len result ∨ Refused i .munmap v y result) →
    Resumed Q (returned u result) y

private theorem liftFacts (x : MmState) (p : PageRange) :
    let y := liftStack p.contains (unmap p x)
    y.expectedFaults = x.expectedFaults ∧ y.files = x.files ∧
    y.boot = x.boot ∧ x.nextFrame ≤ y.nextFrame := by
  simp only [liftStack]
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

private theorem Walk.unmapGrant {a len : U64} {args : List U64}
    (q : Quiet v.kernel) (plain : v.kernel.Plain i) (permit : Notices goal i .munmap v)
    (k : UnmapK i Q u v a len) (unseen : Bool) :
    let p := PageRange.of a len
    let t := opened v i p
    Walk goal i (afterMap i Q u)
      (returnZero (grantOrFail A (.unmap ⟨.munmap, args⟩ p) (t.kernel.changeError p)
        (if unseen then [ENOMEM, EPERM] else [ENOMEM]) (unmap p))) t := by
  intro p t
  let w := AllocRequest.unmap ⟨.munmap, args⟩ p
  have qt : Quiet t.kernel := { q with }
  simp only [returnZero, grantOrFail, allocateAt, bind, KernelProg.bind_assoc]
  refine .alloc (w := w) (give := fun _ => unmap p) qt (fun _ => permit _ _ _) ?_ ?_
  · intro _ _ _ y
    have facts := liftFacts t.kernel.mm p
    have quiet : Quiet y.kernel := ⟨q.alone, q.seeds, facts.1.trans q.faults, facts.2.1.trans q.files⟩
    have space : y.kernel.spacePages = v.kernel.spacePages :=
      congrArg (fun b : Boot => if b.la57 then maxPages else userPages) facts.2.2.1
    have edit := SoloMM.unmapFacts t.kernel.mm p
    have post := memoryPost (p := p) (y := y) plain q rfl rfl quiet space facts.2.2.2
      ⟨edit.boot,edit.maybeMapped,edit.remapping,edit.initialFrames,edit.stackTop,
        edit.rights,edit.advice,edit.stable,edit.same,edit.removed⟩
    exact ⟨quiet, .done ⟨quiet, post.plain, k _ _ post rfl (.inl
      ⟨rfl, rfl, droppedPages p t.kernel.mm⟩)⟩⟩
  · intro err
    let y := { t with
      kernel.mm := refusedMm w t.kernel.mm
      trace := withNotice i t.trace (err.map (w.refusal t.kernel.mm)) }
    have post := memoryPost (p := p) (y := y) plain q rfl rfl { qt with } rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine .error ⟨{ qt with }, post.plain, k _ _ post rfl (.inr ⟨?_, rfl, ?_⟩)⟩
    · apply filteredError err
      · unfold MmState.changeError
        split <;> simp
      · split <;> simp <;> grind
    · cases err
      · exact .inl rfl
      · exact .inr ⟨_, _, _, rfl⟩

private theorem Walk.unmap {a len : U64} {args : List U64}
    (q : Quiet v.kernel) (plain : v.kernel.Plain i) (permit : Notices goal i .munmap v)
    (k : UnmapK i Q u v a len) (nz : a ≠ 0#64) (pos : len ≠ 0#64)
    (aligned : misaligned a = false) (inside : v.kernel.inSpace (.of a len))
    (spare : (PageRange.of a len).disjoint v.kernel.vdso) :
    Walk goal i (afterMap i Q u) (returnZero (munmap A ⟨.munmap, args⟩ a len))
      (opened v i (.of a len)) := by
  let p := PageRange.of a len
  let t := opened v i p
  have qt : Quiet t.kernel := { q with }
  have bounds : p.valid ∧ p.stop < v.kernel.spacePages := by
    simpa [State.inSpace] using inside
  have fits : (t.kernel.spacePages ≤ᵇ p.stop) = false := by
    rw [← Bool.not_eq_true, leb_iff]
    exact Nat.not_le.mpr bounds.2
  have small : p.wraps = false := by
    have low := (Bool.and_eq_true_iff.mp bounds.1).2
    rw [ltb_iff, maxPages] at low
    rw [PageRange.wraps, ← Bool.not_eq_true, leb_iff, pageBytes]
    omega
  have clip : t.kernel.clip p = p := by
    have le : p.count ≤ t.kernel.spacePages - 1 - p.first := by
      have h : p.first + p.count < t.kernel.spacePages := bounds.2
      omega
    rw [State.clip, Nat.min_eq_left le]
  have lt : Bits.ult (0#64) len = true := by
    simp [← BitVec.toNat_inj] at pos
    exact decide_eq_true (Nat.pos_of_ne_zero pos)
  have nonempty : (p.count != 0) = true := by
    have positive : 0 < len.toNat := of_decide_eq_true lt
    change (pagesFor len.toNat != 0) = true
    simp [pagesFor, pageBytes]
    omega
  have keep : p.disjoint t.kernel.vdso = true := spare
  unfold p at fits small clip nonempty keep
  change Walk _ _ _ _ t
  refine .update qt ?_
  simp only [KernelProg.bind, beq_eq_false_iff_ne.mpr pos, beq_eq_false_iff_ne.mpr nz,
    flagIf, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, BitVec.sub_zero, Bool.false_or,
    fits, lt, failIf, Linux.when, onPages, aligned, small, bind, pure]
  refine .update qt ?_
  simp only [KernelProg.bind, clip, nonempty, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  refine .update qt ?_
  simp only [KernelProg.bind, keep, demand, ↓reduceIte, pure]
  refine .update qt ?_
  simp only [KernelProg.bind, pure]
  cases empty : (PageRange.of a len).toList.all t.kernel.mm.surelyUnmapped
  · rw [KernelProg.bind_assoc]
    exact .unmapGrant (A := A) (args := args) q plain permit k
      (p.toList.any fun page => (t.kernel.pages.get page).isNone && !t.kernel.surelyUnmapped page)
  · have post := memoryPost (p := p) (y := t) plain q rfl rfl qt rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine .done ⟨qt, post.plain, k _ _ post rfl (.inl ⟨rfl, rfl, ?_⟩)⟩
    intro j
    split
    · have h := List.all_eq_true.mp empty j (by assumption)
      exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    · rfl

/-- The saved base and length select exactly the original pages. The
allocator can refuse the release even when every page is still mapped. -/
theorem munmap_wp {a len : U64} (ready : ReadyHost e h A launch W)
    (plain : v.kernel.Plain i) (q : Quiet v.kernel)
    (filter : (v.kernel.task i).seccomp = launch.seccomp)
    (number : u.gpr.get .rax = 11#64) (addr : u.gpr.get .rdi = a) (size : u.gpr.get .rsi = len)
    (nz : a ≠ 0#64) (pos : len ≠ 0#64) (aligned : misaligned a = false)
    (inside : v.kernel.inSpace (.of a len)) (spare : (PageRange.of a len).disjoint v.kernel.vdso)
    (permit : Notices goal i .munmap v) (k : UnmapK i Q u v a len) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine passing number (filter ▸ ready.passes .munmap (by simp [soloSyscalls])) rfl ?_
  rw [dispatch, callNumber, number]
  let cause := SyscallArgs.mk .munmap (syscallArgs u)
  change KernelProgWp _ _ _ _ _ _ ((toWord ((endBeforeUnmapping i
      (.of (u.gpr.get .rdi) (u.gpr.get .rsi))).bind fun _ =>
    remapping i (fun _ => .of (u.gpr.get .rdi) (u.gpr.get .rsi))
      (returnZero (munmap A cause (u.gpr.get .rdi) (u.gpr.get .rsi))))).bind
        (syscallReturn i u)) [] v
  rw [addr, size]
  have alive : v.kernel.dying = false := by simp [ThreadGroup.dying, plain.alive]
  refine ⟨⟨rfl, id⟩, ?_⟩
  simp only [KernelProg.bind, alive, Bool.false_and, Linux.when, Bool.false_eq_true, ↓reduceIte]
  exact remap_wp q (.unmap q plain permit k nz pos aligned inside spare)

end LambekX86Proof.Flat.Stitch.Memory
