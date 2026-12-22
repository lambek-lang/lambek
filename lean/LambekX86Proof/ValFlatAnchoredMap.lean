import LambekX86Proof.ValFlatAnchoredWalk

/-! The mmap cases of SysWP with the pending queue retained.
All writes to kernel state are confined to the memory manager. -/
namespace LambekX86Proof.Flat.Stitch.Memory
open X86 X86.User X86.User.Linux

variable {ω : Type} {W : World interface ω} {goal : TraceSpec interface} {f : Footprint}
    {i : Nat} {S : Scope} {u : UserRegs} {v : View interface State}
    {Q : UserRegs → View interface State → Prop} {A : Allocator} {e h launch}

private theorem freshOfFit {y : V} {p : PageRange} {len : U64}
    (heap : HeapReady v) (post : MemoryPost i v y)
    (count : p.count = pagesFor len.toNat) (inside : v.kernel.inSpace p)
    (low : p.stop ≤ userPages)
    (free : ∀ j ∈ p.toList, v.kernel.pages.get j = none)
    (stackLow : y.kernel.stack.low = v.kernel.stack.low)
    (frames : y.kernel.stack.frames = v.kernel.stack.frames)
    (rights : y.kernel.rightsExact = p.set (fun _ => true) v.kernel.rightsExact)
    (gap : v.kernel.isStack v.kernel.stack.low = true →
      v.kernel.clearBelowStack v.kernel.stack.low = true →
      p.disjoint (.span (v.kernel.stack.low - v.kernel.boot.guard) v.kernel.stack.low) = true ∨
      p.first < v.kernel.stackFloor)
    (ends : y.kernel.runEnds = (mapFresh p 3#64 v.kernel.mm).runEnds)
    (silent : y.trace = v.trace) (next : y.kernel.nextFrame = v.kernel.nextFrame + p.count)
    (pages : ∀ j, y.kernel.pages.get j = if j ∈ p.toList then
      some (mappingOf 3#64 (v.kernel.nextFrame + j - p.first) .normal) else v.kernel.pages.get j) :
    Fresh v y p.address len := by
  have bounds := inside
  simp [State.inSpace, PageRange.valid, PageRange.stop, maxPages] at bounds
  have base : p.address.toNat = p.first * 4096 := Nat.mod_eq_of_lt (by unfold pageBytes; omega)
  have first : pageOf p.address = p.first := by unfold pageOf pageBytes; rw [base]; omega
  have eq : PageRange.of p.address len = p := by simp [PageRange.of, first, ← count]
  refine ⟨?_, ?_, ?_, ?_, by rw [eq]; exact low, ?_, silent, by rw [eq]; exact free, by rw [← count]; exact next, ?_, ?_,
    stackLow,frames,?_,by rw [eq,first]; exact gap,by rw [eq]; exact ends⟩
  · rw [isErrno, ← Bool.not_eq_true, leb_iff, base]
    unfold MAX_ERRNO
    omega
  · simp [misaligned, Bits.field, Bits.slice, Bits.zext, Bits.toNat, BitVec.toNat_setWidth,
      show BitVec.toNat p.address = p.first * 4096 from base]
  · intro h
    rw [h] at base
    simp at base
    omega
  · rw [eq, State.inSpace, post.space]
    exact inside
  · rw [eq, post.vdso, PageRange.disjoint, leb_iff]
    apply Classical.byContradiction
    intro bad
    let j := max p.first v.kernel.vdso.first
    have mem : j ∈ p.toList ∧ j ∈ v.kernel.vdso.toList := by
      unfold PageRange.stop at bad
      simp only [member, j]
      omega
    have some := heap.vdso j mem.2
    rw [free j mem.1] at some
    contradiction
  · rw [eq, first]
    exact pages
  · intro b lo hi
    have mem : b / pageBytes ∈ p.toList := by
      simp only [member, pageBytes]
      unfold pagesFor pageBytes at count
      omega
    have found := pages (b / pageBytes)
    rw [ite_eq_left mem] at found
    have lookup : y.kernel.space.get (b / pageBytes) =
        some (mappingOf 3#64 (v.kernel.nextFrame + b / pageBytes - p.first) .normal).promised :=
      congrArg (Option.map UserPage.promised) found
    unfold AddressSpace.lookup
    rw [lookup, post.mem]
    refine ⟨_, rfl, rfl, heap.zeros _ ?_⟩
    change v.kernel.nextFrame * 4096 ≤ (v.kernel.nextFrame + b / 4096 - p.first) * 4096 + b % 4096
    omega
  · rw [eq,rights]
    intro j hj
    rw [SoloMM.getSet,ite_eq_left hj]

def MapK (i : Nat) (Q : UserRegs → V → Prop) (u : UserRegs) (v : V) (len : U64) :=
  ∀ a y, MemoryPost i v y → y.kernel.pending = v.kernel.pending → (Fresh v y a len ∨ Refused i .mmap v y a) → Resumed Q (returned u a) y

private theorem Walk.populate {P a len} (q : Quiet v.kernel) (ok : P a v) :
    Walk goal i P ((demandCopiesStay (.of a len)).bind fun _ => .ret a) v := by
  refine .update q (.update q ?_)
  simp only [KernelProg.bind, pure, q.files]
  exact .done ok

private theorem Walk.mapWithinZeros {args : List U64} {len : U64}
    (heap : HeapReady v) (plain : v.kernel.Plain i) (permit : Notices goal i .mmap v)
    (k : MapK i Q u v len) :
    let t := opened v i nowhere
    let hint := PageRange.of 0#64 len
    let c := mapWithin A ⟨.mmap, args⟩ (some (t.kernel.roomFor hint)) hint 3#64 (fun _ => ENOMEM)
    Walk goal i (afterMap i Q u) (populating len c) t := by
  intro t hint c
  let w := AllocRequest.map ⟨.mmap, args⟩ nowhere nowhere hint (some (t.kernel.roomFor hint))
  have qt : Quiet t.kernel := { heap.toQuiet with }
  simp only [c, populating, mapWithin, allocateIn, bind, KernelProg.bind_assoc]
  refine .alloc (w := w) (give := marked) qt (fun _ => permit _ _ _) ?_ ?_
  · intro first p outcome z
    let y := { z with kernel.mm := setPageState p [.inTransition] .normal z.kernel.mm }
    rw [AllocRequest.outcome] at outcome
    obtain ⟨eq, fits⟩ := Option.filter_eq_some_iff.mp outcome
    have place : p = ⟨first, hint.count⟩ := (Option.some.inj eq).symm
    have inRoom := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).1).1).1
    have low : p.stop ≤ userPages := by
      have roomEq : t.kernel.roomFor hint = anywhere := by
        simp [State.roomFor, State.isHigh, hint, PageRange.of, pageOf, userPages]
      dsimp only [w, AllocRequest.inRoom] at inRoom
      rw [roomEq] at inRoom
      have leStop : p.stop ≤ anywhere.stop := by
        simpa [leb_iff] using (Bool.and_eq_true_iff.mp inRoom).2
      simp [anywhere, PageRange.stop, userPages] at leStop ⊢
      omega
    have free := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).1).1).2
    have exactFit : v.kernel.inSpace p ∧ ∀ j ∈ p.toList, v.kernel.pages.get j = none := by
      change State.fits t.kernel (if p.first == hint.first then [nowhere, nowhere] else []) p = true at free
      unfold State.fits at free
      refine ⟨(Bool.and_eq_true_iff.mp free).1, fun j mem => ?_⟩
      have empty := List.all_eq_true.mp (Bool.and_eq_true_iff.mp free).2 j mem
      change t.kernel.pages.get j = none
      split at empty <;> simpa [nowhere, PageRange.contains, PageRange.stop] using empty
    have lift : liftStack nowhere.contains (marked p t.kernel.mm) = marked p t.kernel.mm := by
      simp [liftStack, nowhere, PageRange.contains, PageRange.stop]
    have state : z.kernel.mm = { splitStack nowhere (marked p t.kernel.mm) with
        allocHistory := (w, some p) :: t.kernel.allocHistory } := by
      change { splitStack nowhere (liftStack nowhere.contains (marked p t.kernel.mm)) with
        allocHistory := (w, some p) :: t.kernel.allocHistory } = _
      rw [lift]
    have quiet : Quiet z.kernel := by
      refine ⟨qt.alone, qt.seeds, ?_, ?_⟩
      · change z.kernel.mm.expectedFaults = []
        rw [state]
        exact qt.faults
      · change z.kernel.mm.files = []
        rw [state]
        exact qt.files
    have count : z.kernel.nextFrame = v.kernel.nextFrame + p.count := by
      change z.kernel.mm.nextFrame = _
      rw [state]
      rfl
    have space : z.kernel.spacePages = v.kernel.spacePages := by
      change (if z.kernel.mm.boot.la57 then maxPages else userPages) = _
      rw [state]
      rfl
    have gap : v.kernel.isStack v.kernel.stack.low = true →
        v.kernel.clearBelowStack v.kernel.stack.low = true →
        p.disjoint (.span (v.kernel.stack.low - v.kernel.boot.guard) v.kernel.stack.low) = true ∨
        p.first < v.kernel.stackFloor := by
      intro stack clear
      have positive := ltb_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp exactFit.1).1).1
      have spares := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fits).1).2
      change t.kernel.isStack t.kernel.stack.low = true at stack
      change t.kernel.clearBelowStack t.kernel.stack.low = true at clear
      simp [w,AllocRequest.sparesGap,nowhere,Nat.ne_of_gt positive,stack,clear,ltb_iff] at spares
      exact spares
    have pages (j : Nat) : y.kernel.pages.get j = if j ∈ p.toList then
        some (mappingOf 3#64 (v.kernel.nextFrame + j - p.first) .normal) else v.kernel.pages.get j := by
      change (setPageState p [.inTransition] .normal z.kernel.mm).pages.get j = _
      rw [state]
      exact freshPages p t.kernel.mm j
    have facts : SoloMM.Facts t.kernel.mm y.kernel.mm := by
      refine SoloMM.fresh (p := p) (x := t.kernel.mm) (y := y.kernel.mm)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ exactFit.2 ?_ ?_
      all_goals first | (dsimp only [y]; rw [state]; rfl) | skip
      · intro j hj
        rw [pages,ite_eq_left hj]; rfl
      · intro j hj
        exact (pages j).trans (ite_eq_right hj)
    have post := memoryPost (p := nowhere) (y := y) plain heap.toQuiet rfl rfl { quiet with } space
      (count.symm ▸ Nat.le_add_right _ _) facts
    refine ⟨quiet, .update (g := onMm (setPageState p [.inTransition] .normal)) { quiet with }
      (.populate (a := p.address) (len := len) (v := y) { quiet with } ?_)⟩
    refine ⟨{ quiet with }, post.plain, k _ _ post rfl (.inl
      (freshOfFit heap post (congrArg PageRange.count place) exactFit.1 low exactFit.2
        (by change z.kernel.mm.stack.low = _; rw [state]; rfl)
        (by change z.kernel.mm.stack.frames = _; rw [state]; rfl)
        (by change z.kernel.mm.rightsExact = _; rw [state]; rfl) gap
        (by change z.kernel.mm.runEnds = _; rw [state]; rfl) rfl count pages))⟩
  · intro err
    let y := { t with
      kernel.mm := refusedMm w t.kernel.mm
      trace := withNotice i t.trace (err.map (w.refusal t.kernel.mm)) }
    have post := memoryPost (p := nowhere) (y := y) plain heap.toQuiet rfl rfl { qt with } rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine .error ⟨{ qt with }, post.plain, k _ _ post rfl (.inr ⟨?_, rfl, ?_⟩)⟩
    · apply filteredError err (by simp)
      simp [MmState.mapErrors, mapDenied]
      split <;> simp <;> grind
    · cases err
      · exact .inl rfl
      · exact .inr ⟨_, _, _, rfl⟩

private theorem bindReturn {α : Type} (c : M α) : c.bind KernelProg.ret = c := by
  induction c with
  | ret | exit => rfl
  | ask q k ih => exact congrArg (KernelProg.ask q) (funext ih)

/-- The stub passes the unrounded allocation length. PageRange.of rounds it up. -/
theorem mmap_wp {len : U64} (ready : ReadyHost e h A launch W)
    (plain : v.kernel.Plain i) (heap : HeapReady v)
    (filter : (v.kernel.task i).seccomp = launch.seccomp)
    (number : u.gpr.get .rax = 9#64)
    (args : syscallArgs u = [0#64, len, 3#64, 34#64, -1#64, 0#64]) (pos : len ≠ 0#64)
    (permit : Notices goal i .mmap v) (k : MapK i Q u v len) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine passing number (filter ▸ ready.passes .mmap (by simp [soloSyscalls])) rfl ?_
  rw [dispatch, callNumber, number]
  let cause := SyscallArgs.mk .mmap (syscallArgs u)
  change KernelProgWp _ _ _ _ _ _ ((toWord (remapping i
      (fun _ => if has ((syscallArgs u).getD 3 0#64) MAP_FIXED then
        PageRange.of ((syscallArgs u).getD 0 0#64) ((syscallArgs u).getD 1 0#64) else nowhere)
      (populating ((syscallArgs u).getD 1 0#64) (mmap A cause
        ((syscallArgs u).getD 0 0#64) ((syscallArgs u).getD 1 0#64) ((syscallArgs u).getD 2 0#64)
        ((syscallArgs u).getD 3 0#64) ((syscallArgs u).getD 4 0#64) ((syscallArgs u).getD 5 0#64)
        )))).bind (syscallReturn i u)) [] v
  rw [args]
  simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    show has 34#64 MAP_FIXED = false by decide, Bool.false_eq_true, ↓reduceIte]
  refine remap_wp (i := i) (u := u) (p := nowhere)
    (c := populating len (mmap A cause 0#64 len 3#64 34#64 (-1#64) 0#64))
    heap.toQuiet ?_
  let t := opened v i nowhere
  have qt : Quiet t.kernel := { heap.toQuiet with }
  change Walk _ _ _ (populating len ((mapAnonymous A cause 34#64 0#64 len 3#64).bind KernelProg.ret)) t
  rw [bindReturn]
  refine .update qt ?_
  let huge := !t.kernel.isHigh (.of 0#64 len) && tooLarge len
  let c := mapWithin A cause (some (t.kernel.roomFor (.of 0#64 len))) (.of 0#64 len) 3#64
    (fun _ => ENOMEM)
  change Walk _ _ _ (populating len ((Linux.when (len == 0#64) (failAmong EINVAL mapDenied)).bind
    fun _ => (Linux.when huge (failAmong ENOMEM mapDenied)).bind fun _ => c)) t
  rw [beq_eq_false_iff_ne.mpr pos]
  cases huge
  · exact .mapWithinZeros heap plain permit k
  · refine .choice qt fun n allowed => .error ?_
    have post := memoryPost (p := nowhere) (y := t) plain heap.toQuiet rfl rfl qt rfl (Nat.le_refl _)
      (SoloMM.unchanged rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    refine ⟨qt, post.plain, k _ _ post rfl (.inr ⟨validErrorWord _ ?_, rfl, .inl rfl⟩)⟩
    change (ENOMEM :: mapDenied).contains n = true at allowed
    simp [mapDenied] at allowed
    simp
    grind


end LambekX86Proof.Flat.Stitch.Memory
