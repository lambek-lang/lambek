import LambekX86Proof.SysWP

/-! Checked memory-call interpreter shared by both strengthened rules.
The private Walk derivations in SysWP are specialized here to preserve
the signal queue up to the exact final kernel state. -/
namespace LambekX86Proof.Flat.Stitch.Memory
open X86 X86.User X86.User.Linux

variable {ω : Type} {W : World interface ω} {goal : TraceSpec interface} {f : Footprint}
    {i : Nat} {S : Scope} {u : UserRegs} {v : View interface State}
    {Q : UserRegs → View interface State → Prop} {A : Allocator} {e h launch}

theorem passing {n : U64} (number : u.gpr.get .rax = n)
    (passes : ∀ args, (v.kernel.task i).seccomp (n.field 0 32) args = none)
    (other : (n.field 0 32 == Sysno.restart_syscall.number) = false)
    (wp : KernelProgWp f S.linux W goal i Q (dispatch A S i u) [] v) :
    KernelProgWp f S.linux W goal i Q (syscall A S i u) [] v := by
  refine get_wp rfl ?_
  simp only [callNumber, number, other, passes]
  exact wp

theorem checked {x : State} (q : Quiet x) :
    (x.seeds.all (fun s => s.2.all (x.seed · == some s.1)) &&
      x.expectedFaults.all (x.bufferMustFault ·.2)) = true := by rw [q.seeds, q.faults]; rfl

inductive Walk (goal : TraceSpec interface) (i : Nat)
    (P : U64 → V → Prop) : M U64 → V → Prop
  | done {a v} (k : P a v) : Walk goal i P (.ret a) v
  | error {n v} (k : P (negErrno n) v) : Walk goal i P (.exit (.fail n)) v
  | update {g : State → State} {k : State → M U64} {v : V}
      (ok : Quiet (g v.kernel))
      (rest : Walk goal i P (k v.kernel) { v with kernel := g v.kernel }) :
      Walk goal i P (.ask (.getModify g) k) v
  | choice {c : KernelChoice} {k : c.Ans → M U64} {v : V} (ok : Quiet v.kernel)
      (rest : ∀ a, c.allows a → Walk goal i P (k a) v) :
      Walk goal i P (.ask (.choose c) k) v
  | notice {n : Notice} {k : Unit → M U64} {v : V} (ok : Quiet v.kernel)
      (allowed : goal.allowed (v.note (.notice i n)).trace)
      (rest : Walk goal i P (k ()) (v.note (.notice i n))) :
      Walk goal i P (.ask (.notify n) k) v

def closeMap (i : Nat) (x : State) : State :=
  { x with remapping := x.remapping.filter (·.1 != (x.task i).tid) }

def finishMap (i : Nat) (u : UserRegs) (c : M U64) :=
  (toWord (changingSpace (ensuring c (modifyState (closeMap i))))).bind (syscallReturn i u)

def afterMap (i : Nat) (Q : UserRegs → V → Prop) (u : UserRegs) (a : U64) (v : V) : Prop :=
  let y := { v with kernel := closeMap i v.kernel }
  Quiet v.kernel ∧ y.kernel.Plain i ∧ Resumed Q (returned u a) y

theorem Walk.sound {c : M U64} (w : Walk goal i (afterMap i Q u) c v) :
    KernelProgWp f S.linux W goal i Q (finishMap i u c) [] v := by
  induction w with
  | done k | error k =>
    obtain ⟨q, plain, post⟩ := k
    refine ⟨⟨rfl, fun _ => switchTo_alone q.alone⟩, ⟨rfl, id⟩, ?_⟩
    rename_i a t
    have qc : Quiet (closeMap i t.kernel) := { q with }
    simp only [KernelProg.bind, checked qc, demand, ↓reduceIte]
    exact finish_wp (pins := []) plain rfl post
  | update ok _ ih =>
    refine ⟨⟨rfl, fun _ => switchTo_alone ok.alone⟩, ⟨rfl, id⟩, ?_⟩
    simp only [KernelProg.bind, checked ok, demand, ↓reduceIte]
    exact ih
  | choice ok _ ih =>
    intro a fits
    refine ⟨⟨rfl, id⟩, ?_⟩
    simp only [KernelProg.bind, checked ok, demand, ↓reduceIte]
    exact ih a fits
  | notice ok allowed _ ih =>
    refine ⟨allowed, ⟨rfl, id⟩, ?_⟩
    simp only [View.note, KernelProg.bind, checked ok, demand, ↓reduceIte]
    exact ih

theorem foldPage (p : PageRange) (f : Nat → Option UserPage → Option UserPage)
    (m : PageMap) (j : Nat) :
    (p.toList.foldl (fun (t : PageMap) n => t.set n (f n (t.get n))) m).get j =
      if j ∈ p.toList then f j (m.get j) else m.get j := by
  have nd : p.toList.Nodup := List.nodup_range' ..
  generalize p.toList = l at *
  induction l generalizing m with
  | nil => simp
  | cons n rest ih =>
    rw [List.foldl_cons, ih _ (List.nodup_cons.mp nd).2, Table.get_set']
    by_cases h : j = n
    · simp [h, (List.nodup_cons.mp nd).1]
    · simp [h]

def marked (p : PageRange) (m : MmState) :=
  setPageState p [.normal] .inTransition (mapFresh p 3#64 m)

theorem freshPages (p : PageRange) (m : MmState) (j : Nat) :
    (setPageState p [.inTransition] .normal (marked p m)).pages.get j =
      if j ∈ p.toList then some (mappingOf 3#64 (m.nextFrame + j - p.first) .normal)
      else m.pages.get j := by
  have edit (x : MmState) (old new : PageState) :
      (setPageState p [old] new x).pages.get j =
        if j ∈ p.toList then (x.pages.get j).map fun u =>
          { u with state := if [old].contains u.state then new else u.state }
        else x.pages.get j :=
    foldPage p (fun _ y => y.map fun (u : UserPage) =>
      { u with state := if [old].contains u.state then new else u.state }) x.pages j
  have fresh : (mapFresh p 3#64 m).pages.get j =
      if j ∈ p.toList then some (mappingOf 3#64 (m.nextFrame + j - p.first) .normal)
      else m.pages.get j :=
    foldPage p (fun n _ => some (mappingOf 3#64 (m.nextFrame + n - p.first) .normal)) m.pages j
  rw [edit, marked, edit, fresh]
  split <;> rfl

theorem droppedPages (p : PageRange) (m : MmState) (j : Nat) :
    (liftStack p.contains (unmap p m)).pages.get j =
      if j ∈ p.toList then none else m.pages.get j := by
  have eq := foldPage p (fun _ _ => none) m.pages j
  have same : (liftStack p.contains (unmap p m)).pages = (unmap p m).pages := by
    simp only [liftStack]
    split <;> first | rfl | (split <;> rfl)
  rw [same]
  exact eq

def grantedMm (w : AllocRequest) (give : PageRange → MmState → MmState)
    (x : MmState) (p : PageRange) :=
  { splitStack w.splits (liftStack w.removed.contains (give p x)) with
    allocHistory := (w, some p) :: x.allocHistory }

def refusedMm (w : AllocRequest) (x : MmState) :=
  { splitStack w.splits x with allocHistory := (w, none) :: x.allocHistory }

theorem Walk.alloc {P hint limit} {w : AllocRequest}
    {give : PageRange → MmState → MmState} {k : AllocResult → M U64}
    (q : Quiet v.kernel)
    (notice : ∀ n, goal.allowed (v.trace ++ [.notice i (w.refusal v.kernel.mm n)]))
    (grant : ∀ first p, w.outcome v.kernel (.allow first) = some p →
      let y := { v with kernel.mm := grantedMm w give v.kernel.mm p }
      Quiet y.kernel ∧ Walk goal i P (k (.granted v.kernel.mm p)) y)
    (deny : ∀ err : Option Errno, Walk goal i P (k (.refused v.kernel.mm err))
      { v with
        kernel.mm := refusedMm w v.kernel.mm
        trace := withNotice i v.trace (err.map (w.refusal v.kernel.mm)) }) :
    Walk goal i P ((allocate A hint limit (fun _ => w) give).bind k) v := by
  refine .choice q fun a _ => ?_
  have step {g : State → State} {next : State → M U64} :
      (Quiet (g v.kernel) ∧ Walk goal i P (next v.kernel) { v with kernel := g v.kernel }) →
      Walk goal i P (.ask (.getModify g) next) v := fun h => .update h.1 h.2
  apply step
  simp only [settle, KernelProg.bind]
  cases answer : A.answer v.kernel w a with
  | allow first =>
    cases h : w.outcome v.kernel (.allow first) with
    | none => exact ⟨{ q with }, deny none⟩
    | some p =>
      simp only [releaseFileMaps, q.files]
      exact grant first p h
  | refuse n =>
    exact ⟨{ q with }, .notice { q with } (notice n) (deny (some n))⟩
theorem validErrorWord (n : Errno)
    (ok : n ∈ [ENOMEM, EACCES, EPERM, EAGAIN]) : isErrno (negErrno n) = true := by
  simp at ok
  rcases ok with rfl | rfl | rfl | rfl <;> decide

theorem filteredError {n : Errno} {others : List Errno} (err : Option Errno)
    (usual : n ∈ [ENOMEM, EACCES, EPERM, EAGAIN])
    (good : ∀ e ∈ others, e ∈ [ENOMEM, EACCES, EPERM, EAGAIN]) :
    isErrno (negErrno ((err.filter others.contains).getD n)) = true := by
  apply validErrorWord
  cases h : err.filter others.contains with
  | none => exact usual
  | some e => exact good e (by simpa using (Option.filter_eq_some_iff.mp h).2)

theorem member {p : PageRange} {j} :
    j ∈ p.toList ↔ p.first ≤ j ∧ j < p.first + p.count := by
  rw [PageRange.toList, List.mem_range']
  constructor
  · rintro ⟨k, lt, rfl⟩
    omega
  · intro h
    exact ⟨j - p.first, by omega, by omega⟩
def opened (v : V) (i : Nat) (p : PageRange) : V :=
  { v with kernel.remapping := ((v.kernel.task i).tid, v.kernel.clip p) :: v.kernel.remapping }

theorem remap_wp {p : PageRange} {c : M U64} (q : Quiet v.kernel)
    (w : Walk goal i (afterMap i Q u) c (opened v i p)) :
    KernelProgWp f S.linux W goal i Q
      ((toWord (remapping i (fun _ => p) c)).bind (syscallReturn i u)) [] v := by
  refine ⟨⟨rfl, fun _ => switchTo_alone q.alone⟩, ⟨rfl, id⟩, ?_⟩
  have check : Quiet (opened v i p).kernel := { q with }
  have good := checked check
  unfold opened at good
  simp only [KernelProg.bind, demand, good, ↓reduceIte]
  exact w.sound

def closed (y : V) (i : Nat) : V := { y with kernel := closeMap i y.kernel }

theorem memoryPost {y : V} {p : PageRange} (plain : v.kernel.Plain i) (q : Quiet v.kernel)
    (same : y.kernel = { v.kernel with mm := y.kernel.mm })
    (mem : y.mem = v.mem) (quiet : Quiet y.kernel)
    (space : y.kernel.spacePages = v.kernel.spacePages)
    (next : v.kernel.nextFrame ≤ y.kernel.nextFrame)
    (facts : SoloMM.Facts (opened v i p).kernel.mm y.kernel.mm) :
    MemoryPost i v (closed y i) := by
  refine ⟨{ quiet with }, ?_, ?_, ?_, space, mem, next,facts.boot,facts.maybeMapped,?_,
    facts.initialFrames,facts.stackTop,facts.rights,facts.advice,?_,?_⟩
  case refine_5 =>
    intro eq mapped
    change y.kernel.pages = _ at eq
    have kept := facts.stable (by rw [eq]; exact mapped)
    exact ⟨kept.1,kept.2,facts.same eq⟩
  case refine_6 =>
    intro r pages miss mapped
    change ∀ j, y.kernel.pages.get j = _ at pages
    have outside : v.kernel.stack.low ∉ r.toList := by
      rw [← Bool.not_eq_true] at miss
      simpa [SoloMM.mem,PageRange.contains] using miss
    have kept := facts.stable (by
      change (y.kernel.pages.get v.kernel.stack.low).isSome = true
      rw [pages,ite_eq_right outside]
      exact mapped)
    refine ⟨kept.1,kept.2,facts.removed ?_⟩
    intro j absent
    rw [pages]
    split <;> first | rfl | exact absent
  case refine_4 =>
    intro empty
    have tid : (y.kernel.task i).tid = (v.kernel.task i).tid := by
      generalize y.kernel.mm = m at same
      rw [same]
      rfl
    change y.kernel.remapping.filter (·.1 != (y.kernel.task i).tid) = []
    rw [facts.remapping,tid]
    change (((v.kernel.task i).tid, v.kernel.clip p) :: v.kernel.remapping).filter _ = []
    simp [empty]
  all_goals
    generalize hy : y.kernel.mm = m at same
    have files : m.files = v.kernel.files := hy ▸ quiet.files.trans q.files.symm
    unfold closed
    rw [same]
  · refine { plain with unseen := ?_ }
    simpa only [State.exitObservable, MmState.writesFiles, State.alone, closeMap, files] using plain.unseen
  · rfl
  · rfl


end LambekX86Proof.Flat.Stitch.Memory
