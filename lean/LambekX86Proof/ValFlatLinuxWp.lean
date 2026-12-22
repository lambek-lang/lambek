-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from X86Demo.ProofInfra, with the Linux translation rule.
import LambekX86Proof.ValFlatLinuxWpInstruction

/-! Safety by preservation and termination by the original fair-run Progress.passes. -/
namespace LambekX86Proof.Flat
open X86 X86.User
variable {I : Interface} {κ σ ω : Type}
variable {s t : Closed I κ ω}

namespace LinuxFollower
variable {T : LinuxFollower I κ σ ω} {x : σ} {d : Bool} {seen : Contents}

theorem Owes.covered {v thread} (owes : T.Owes x d v thread) :
    thread.Modelled T.K (T.K.viewOf T.i v.kernel) T.i := by
  cases thread with
  | absent => trivial
  | ready => trivial
  | running _ _ rest =>
    rw [owes.1]
    cases rest with
    | ret => exact owes.2.1
    | exit x => cases x <;> first | exact owes.2 | trivial
    | ask => exact .inl owes.2.1
  | inKernel _ rest =>
    rw [owes.2.1.2]
    have intact := Kernel.all_intact_reach owes.2.1.1
    cases rest with
    | ret => exact intact
    | exit how =>
      cases how with
      | fail | unmodelled => exact owes.2.2
      | thread => exact intact
    | ask q =>
      cases q with
      | choose => exact ⟨T.follows.answers _, intact⟩
      | rmw | exec => exact owes.2.2.elim
      | pinRead | pin | pinLoose | load | store =>
        exact Bool.and_eq_true_iff.2 ⟨(Bool.and_true _).trans
          (Kernel.accessible_reach (Bool.and_eq_true_iff.1 owes.2.2.1).1), intact⟩
      | _ => exact intact

theorem Holds.covered (holds : T.Holds x d s seen) : s.Modelled T.K T.W where
  machine.threads j := by
    by_cases own : j = T.i
    · exact own ▸ holds.owes.covered
    · exact holds.others j own ▸ trivial
  machine.raceFree i j _ apart := by
    by_cases own : j = T.i
    · rw [holds.others i (own ▸ apart)]
      rfl
    · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
      simp [not_races (holds.others j own) drained]
  describes j _ _ _ _ _ e := by
    cases holds.only e nofun
    exact ((holds.owing e).2.2.2 _ holds.after).1.1
  describesChange _ _ _ e := nomatch (holds.undisturbed _).symm.trans e
  promises.replies j _ _ _ _ _ e _ := by
    cases holds.only e nofun
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2]
    exact ((holds.owing e).2.2.2 _ holds.after).2.1
  promises.samples j _ _ x _ e := by
    cases holds.only e nofun
    cases x <;> exact (holds.owing e).2.2.elim
  promises.acts _ _ owes :=
    ⟨none, (T.follows.quiet.able _ _ owes).imp fun _ moves => ⟨moves, rfl⟩⟩
  defined _ _ _ _ moves := absurd moves (T.follows.quiet.still _ _ _ _)
  worldRaceFree _ _ _ _ moves := absurd moves (T.follows.quiet.still _ _ _ _)

theorem preserved : Preserved T.isa T.h T.K T.W T.goal fun s => ∃ x d, T.Inv x d s where
  covered := fun ⟨_, _, _, holds⟩ => holds.covered
  allowed := fun ⟨_, _, _, holds⟩ => holds.allowed
  running := fun ⟨_, _, _, holds⟩ => holds.running
  step := by
    intro s l t ⟨x, _, _, holds⟩ step
    obtain (finished | ⟨y, d, -, inv⟩) | ⟨d, inv⟩ := holds.step step
    · exact .inl finished
    · exact .inr ⟨y, d, inv⟩
    · exact .inr ⟨x, d, inv⟩

theorem Holds.waits (holds : T.Holds x d s seen) (waits : s.blocked T.K T.W T.i = true) :
    T.goal.mayWait := by
  unfold Closed.blocked at waits
  split at waits
  next e => exact holds.owing e
  next e =>
    rw [UserMachine.seenBy_eq (holds.owing e).2.1.2] at waits
    exact (holds.owing e).2.2.1.resolve_right (by simpa using waits)
  next e =>
    exact ((holds.owing e).2.2.2 _ holds.after).1.2.resolve_right fun due => by simp [due] at waits
  next => cases waits

theorem Holds.retired {u} (holds : T.Holds x false s seen) (ready : s.threads.get T.i = .ready u) :
    T.Past x s := by
  obtain ⟨y, next, here⟩ | ⟨delayed, -⟩ := holds.owing ready
  · have owes : T.Owes y true _ (.ready u) := .inr ⟨rfl, here⟩
    exact .inr ⟨y, true, next, seen, { holds with owes := ready ▸ owes }⟩
  · cases delayed

variable (eager : ¬ T.goal.mayWait)
include eager

def progress (x : σ) : Progress T.isa T.h T.K T.W T.i where
  Inv := T.Inv x
  Past := T.Past x
  other := by
    intro d s l t ⟨_, holds⟩ step other
    exact .inr (holds.idle step other)
  work := fun ⟨_, holds⟩ => holds.work
  retire := fun ⟨_, holds⟩ => holds.retire
  delay := fun ⟨_, holds⟩ => holds.delay
  retired := fun ⟨_, holds⟩ => holds.retired
  eager := fun ⟨_, holds⟩ waits => eager (holds.waits waits)

theorem finishes {r : Run T.isa T.h T.K T.W s} (fair : r.Fair) (ends : T.p.Ends x) {t}
    (inv : T.Inv x d (r.state t)) : ∃ u, (r.state u).status.isSome = true := by
  induction ends generalizing d t with
  | step _ ih =>
    obtain ⟨u, finished | ⟨y, _, next, inv⟩⟩ := (progress eager _).passes fair inv
    · exact ⟨u, finished.ended⟩
    · exact ih y next inv

end LinuxFollower

/-- A lone thread that follows a `Spec` meets the goal. -/
theorem linuxAdequate :
  ∀ (I : Interface) (κ σ ω : Type) (isa : Isa) (h : UserConfig) (f : Footprint)
    (K : Kernel I κ) (W : World I ω) (goal : TraceSpec I) (p : Spec I κ σ) (s : Closed I κ ω)
    (i : Nat) (x : σ) (u : UserRegs) (v : View I κ),
    LinuxRefines isa h f K W goal i p → Alone f s i v → s.threads.get i = .ready u → p.Inv x u v →
    goal.allowed v.trace → W.Reachable s.trace s.world →
    Always isa h K W s (fun _ => goal.allowed) ∧
      Partial isa h K W s (fun _ => goal.post) ∧
      (¬ goal.mayWait → p.Ends x → Total isa h K W s fun _ => goal.post) := by
  intro I κ σ ω isa h f K W goal p s i x u ⟨_, seen, _⟩ follows alone ready here allowed after
  cases alone.kernel
  cases alone.trace
  let T : LinuxFollower I κ σ ω := ⟨isa, h, f, K, W, goal, i, p, follows⟩
  have owes : T.Owes x true _ (.ready u) := .inr ⟨rfl, here⟩
  have inv : T.Inv x true s :=
    ⟨seen, alone.others, alone.running, alone.mem, allowed, after, ready ▸ owes⟩
  have partially := T.preserved.partially ⟨x, true, inv⟩
  refine ⟨T.preserved.always ⟨x, true, inv⟩, partially, fun eager ends => ⟨partially, ?_⟩⟩
  exact fun r fair => T.finishes eager fair ends (t := 0) (r.first.symm ▸ inv)

end LambekX86Proof.Flat

/-! One program point per hardware attempt, including a separate point
for the mapped instruction after growth. The client cut order need only
decrease between cuts, never on a paging delay. -/
namespace LambekX86Proof.Flat
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {ω σ : Type} {W : World interface ω} {e h launch}
  {s : Closed interface State ω} {x : ProcessImage} {fp : Footprint}
  {a : IntRegs} {v : V} {g : TraceSpec interface} {cfg : UserConfig}
  {p : Program σ} {P Q : Post}

theorem linuxFollows (valid : fp.Valid) (quiet : W.Passive)
    (steps : ∀ i a v, p.At i a v → LinuxInstruction cfg fp W g p i a v) :
    LinuxRefines scalarIsa cfg fp p.scope.linux W g 0 (p.plan 0) where
  valid := valid
  quiet := quiet
  answers := answerExists
  calm _ _ _ now := now.2.1.calm
  current _ _ _ now := switchTo_alone now.2.1.stores.2
  interrupt _ _ _ now := paging_wp rfl (interrupt_wp now.2.1 (Program.again now))
  instruction i r v j now := steps i _ v now.2.2 r j now rfl

def LinuxAttempt (cfg : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (a : IntRegs) (v : V) (Q : Post) : Prop :=
  ∀ σ (p : Program σ) i, p.scope = .alone →
    (∀ b y, Q b y → p.After i b y) → LinuxInstruction cfg fp W g p i a v

theorem LinuxAttempt.ofStep (step : Step cfg fp W g a v Q) :
    LinuxAttempt cfg fp W g a v Q :=
  fun σ p i scope k r j now eq mode settled =>
    .ofWp (Advance.ofStep step σ p i scope k r j now eq mode settled)

/-- A fragment can end immediately. Between two cuts there must also be
a leading attempt, which makes the cyclic invariant productive. -/
inductive LinuxBlock (cfg : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (Q : Post) : Post
  | done {a : IntRegs} {v : V} (out : Q a v) : LinuxBlock cfg fp W g Q a v
  | step {a : IntRegs} {v : V} {P : Post} (first : LinuxAttempt cfg fp W g a v P)
      (rest : ∀ b y, P b y → LinuxBlock cfg fp W g Q b y) : LinuxBlock cfg fp W g Q a v

theorem LinuxBlock.ofBlock (block : Block cfg fp W g Q a v) : LinuxBlock cfg fp W g Q a v := by
  induction block with
  | done out => exact .done out
  | step first _ ih => exact .step (.ofStep first) ih

theorem LinuxBlock.seq (first : LinuxBlock cfg fp W g P a v)
    (rest : ∀ b y, P b y → LinuxBlock cfg fp W g Q b y) : LinuxBlock cfg fp W g Q a v := by
  induction first with
  | done out => exact rest _ _ out
  | step head _ ih => exact .step head ih

theorem LinuxAdvance.thenBlock (head : LinuxAdvance cfg fp W g a v P)
    (rest : ∀ b y, P b y → LinuxBlock cfg fp W g Q b y) :
    LinuxAttempt cfg fp W g a v (LinuxBlock cfg fp W g Q) :=
  fun σ p i scope k => head σ p i scope (fun b y q => k b y (rest b y q))
    fun b y retry => k b y (.step (.ofStep retry) rest)

inductive LinuxTree (cfg : UserConfig) (fp : Footprint)
    (W : World interface ω) (g : TraceSpec interface) : IntRegs → V → Type
  | step {a : IntRegs} {v : V} (P : Post) (head : LinuxAttempt cfg fp W g a v P)
      (tail : ∀ b y, P b y → LinuxTree cfg fp W g b y) : LinuxTree cfg fp W g a v

private def treePlan (cfg : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) : Program (Σ a v, LinuxTree cfg fp W g a v) where
  scope := .alone
  At x b y := x.1 = b ∧ x.2.1 = y
  Next
    | ⟨_,_,.step _ _ tail⟩, z => ∃ b y proof, z = ⟨b,y,tail b y proof⟩

private theorem ends (t : LinuxTree cfg fp W g a v) :
    ((treePlan cfg fp W g).plan 0).Ends ⟨a,v,t⟩ := by
  induction t with
  | step _ _ _ ih => exact .step fun _ ⟨_,_,_,eq⟩ => eq ▸ ih ..

theorem LinuxBlock.tree (block : LinuxBlock cfg fp W g Q a v)
    (tail : ∀ b y, Q b y → Nonempty (LinuxTree cfg fp W g b y)) :
    Nonempty (LinuxTree cfg fp W g a v) := by
  induction block with
  | done out => exact tail _ _ out
  | step head _ ih => exact ⟨.step _ head fun b y q => Classical.choice (ih b y q)⟩

theorem totalOfLinuxTree {u : UserRegs}
    (ready : ReadyHost e h .any launch W) (valid : fp.Valid) (alone : Alone fp s 0 v)
    (thread : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0)
    (allowed : g.allowed v.trace) (seen : W.Reachable s.trace s.world)
    (eager : ¬ g.mayWait) (tree : Nonempty (LinuxTree h.config fp W g (intRegs u) v)) :
    Total scalarIsa h.config (kernel .any .alone) W s (fun _ => g.post) := by
  obtain ⟨t⟩ := tree
  let prog := treePlan h.config fp W g
  refine (linuxAdequate _ _ _ _ scalarIsa h.config fp prog.scope.linux W g (prog.plan 0)
    s 0 ⟨_,_,t⟩ u v (linuxFollows valid ready.world.passive ?_) alone thread
    ⟨plain,idle,rfl,rfl⟩ allowed seen).2.2 eager (ends t)
  rintro ⟨_,_,_,head,tail⟩ _ _ ⟨rfl,rfl⟩
  exact head _ _ _ rfl fun b y q => ⟨⟨b,y,tail b y q⟩,⟨_,_,_,rfl⟩,rfl,rfl⟩

def LinuxCuts (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (cfg : UserConfig) (fp : Footprint) (W : World interface ω)
    (a : IntRegs) (v : V) : Prop :=
  ∃ (ι : Type) (R : ι → ι → Prop) (atCut : ι → Post),
    LinuxBlock cfg fp W (goal view l m base) (fun b y => ∃ j, atCut j b y) a v ∧
    (∀ i b y, atCut i b y → LinuxAttempt cfg fp W (goal view l m base) b y
      (LinuxBlock cfg fp W (goal view l m base) (fun c z => ∃ j, R j i ∧ atCut j c z))) ∧
    (Terminates view l m base → ∀ i b y, atCut i b y → Acc R i)

theorem LinuxCuts.ofCuts (cuts : Cuts view l m base cfg fp W a v) :
    LinuxCuts view l m base cfg fp W a v := by
  obtain ⟨ι,R,atCut,first,next,down⟩ := cuts
  exact ⟨ι,R,atCut,.ofBlock first,fun i b y here =>
    (LinuxAdvance.ofAdvance (next i b y here)).thenBlock fun _ _ block => .ofBlock block,down⟩

theorem LinuxCuts.finite (cuts : LinuxCuts view l m base cfg fp W a v)
    (term : Terminates view l m base) :
    Nonempty (LinuxTree cfg fp W (goal view l m base) a v) := by
  obtain ⟨ι,R,atCut,first,next,down⟩ := cuts
  refine first.tree ?_
  rintro b y ⟨i,here⟩
  have acc := down term i b y here
  induction acc generalizing b y with
  | intro i _ ih =>
    exact ⟨.step _ (next i b y here) fun _ _ more =>
      Classical.choice (more.tree fun c z ⟨j,edge,cut⟩ => ih j edge c z cut)⟩

theorem partialOfLinuxCuts {u : UserRegs}
    (ready : ReadyHost e h .any launch W) (valid : fp.Valid) (alone : Alone fp s 0 v)
    (thread : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0)
    (allowed : (goal view l m base).allowed v.trace) (seen : W.Reachable s.trace s.world)
    (cuts : LinuxCuts view l m base h.config fp W (intRegs u) v) :
    Partial scalarIsa h.config (kernel .any .alone) W s (fun _ => (goal view l m base).post) := by
  obtain ⟨ι,R,atCut,first,next,_⟩ := cuts
  let g := goal view l m base
  let inv := LinuxBlock h.config fp W g (fun b y => ∃ j, atCut j b y)
  let prog : Program Unit := ⟨.alone,fun _ => inv,fun _ _ => True⟩
  refine (linuxAdequate _ _ _ _ scalarIsa h.config fp prog.scope.linux W g (prog.plan 0)
    s 0 () u v (linuxFollows valid ready.world.passive ?_) alone thread
    ⟨plain,idle,first⟩ allowed seen).2.1
  intro i b y block
  change LinuxBlock _ _ _ _ _ b y at block
  cases block with
  | step head tail => exact head _ prog i rfl fun _ _ q => ⟨(),trivial,tail _ _ q⟩
  | done here =>
    obtain ⟨j,here⟩ := here
    exact next j b y here _ prog i rfl fun _ _ more =>
      ⟨(),trivial,more.seq fun _ _ ⟨k,_,back⟩ => .done ⟨k,back⟩⟩

theorem LinuxCuts.startup_unconditional (ok : checkFlatX86 view m = true)
    (eq : flatLayout view m = some l) (ready : ReadyHost e h .any launch W)
    (image : InitialImage view base h launch s x) (safe : Safe view l m base)
    {ι : Type} (R : ι → ι → Prop) (atCut : ι → Post)
    (main : ∀ b y, MainEntry view l base x.frames x.rsp launch s.kernel.space.footprint b y →
      Block h.config s.kernel.space.footprint W (goal view l m base)
        (fun c z => ∃ j, atCut j c z) b y)
    (next : ∀ i b y, atCut i b y →
      LinuxAdvance h.config s.kernel.space.footprint W (goal view l m base) b y
        (Block h.config s.kernel.space.footprint W (goal view l m base) (fun c z =>
          MainPost view base s.kernel.space.footprint x.rsp (goal view l m base) c z ∨
          ∃ j, R j i ∧ atCut j c z)))
    (down : Terminates view l m base → ∀ i b y, atCut i b y → Acc R i) :
    LinuxCuts view l m base h.config s.kernel.space.footprint W (intRegs x.regs) s.machine.view := by
  refine ⟨ι,R,atCut,?_,?_,down⟩
  · refine (LinuxBlock.ofBlock (startupCut_fault ok eq ready image safe main)).seq ?_
    rintro b y ⟨access,_⟩
    exact .step ((LinuxAdvance.ofStackAccess access).thenBlock fun _ _ more => .ofBlock more)
      fun _ _ more => more
  intro i b y here
  refine (next i b y here).thenBlock fun _ _ more => .ofBlock (more.seq ?_)
  rintro c z (returned|again)
  · exact finishMain ok eq ready returned _
  exact .done again

/-- Flat.Blocks requires the demo Cuts, including MayMap quantification.
This interface exposes the two semantic conclusions at the same loader boundary. -/
def LinuxBlocks (view : ElfView) (l : FlatLayout) (m : MSSAProg) : Prop :=
  ∀ {ω : Type} {W : World interface ω} {e h launch base s x},
    ReadyHost e h .any launch W → 1 ∈ launch.descriptors →
    InitialImage view base h launch (ω := ω) s x → Safe view l m base →
    W.Reachable s.trace s.world →
    Partial scalarIsa h.config (kernel .any .alone) W s (fun _ => Matches view l m base) ∧
    (Terminates view l m base →
      Total scalarIsa h.config (kernel .any .alone) W s (fun _ => Matches view l m base))

theorem LinuxCuts.toBlocks
    (cuts : ∀ {ω : Type} {W : World interface ω} {e h launch base s x},
      ReadyHost e h .any launch W → 1 ∈ launch.descriptors →
      InitialImage view base h launch (ω := ω) s x → Safe view l m base →
      LinuxCuts view l m base h.config s.kernel.space.footprint W (intRegs x.regs) s.machine.view) :
    LinuxBlocks view l m := by
  intro ω W e h launch base s x ready outputOpen image safe seen
  have proof := cuts ready outputOpen image safe
  exact ⟨partialOfLinuxCuts ready AddressSpace.footprint_valid (image.alone _) image.ready
      image.plain (image.kernelPlain outputOpen) rfl seen proof,
    fun term => totalOfLinuxTree (g := goal view l m base) ready AddressSpace.footprint_valid
      (image.alone _) image.ready image.plain (image.kernelPlain outputOpen) rfl seen id
      (proof.finite term)⟩

end LambekX86Proof.Flat

namespace LambekX86Proof
open LambekBackend RuntimeWP

/-- Same FlatSim boundary as checkFlatX86_sound_of_blocks, with the Linux
instruction rule used before lifting to the full ISA. -/
theorem checkFlatX86_sound_of_linuxBlocks {view : ElfView} {m : MSSAProg}
    (ok : checkFlatX86 view m = true)
    (blocks : ∀ l, flatLayout view m = some l → Flat.LinuxBlocks view l m) : FlatSim view m := by
  obtain ⟨layout,placed,_⟩ := checkFlatX86_layout ok
  refine ⟨⟨layout,placed⟩,?_,?_⟩
  · intro l eq elf parsed ω e h launch W ready outputOpen
    refine ⟨starts ready parsed,fun s start => ?_⟩
    obtain ⟨base,x,image⟩ := checkElfLayout_start ready parsed start
    refine ⟨base,⟨x,image⟩,fun safe => scalarIsa_lift_partial ?_⟩
    exact (blocks l eq ready outputOpen image safe
      ⟨_,_,start.world,start.trace.symm ▸ .start⟩).1
  · intro l eq elf parsed ω e h launch W ready outputOpen
    refine ⟨starts ready parsed,fun s start => ?_⟩
    obtain ⟨base,x,image⟩ := checkElfLayout_start ready parsed start
    refine ⟨base,⟨x,image⟩,fun safe term => scalarIsa_lift_total ?_⟩
    exact (blocks l eq ready outputOpen image safe
      ⟨_,_,start.world,start.trace.symm ▸ .start⟩).2 term

end LambekX86Proof
