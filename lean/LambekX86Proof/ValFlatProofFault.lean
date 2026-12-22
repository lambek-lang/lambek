import LambekX86Proof.RuntimeWP

/-! A cut can occur immediately before an access below the current stack
mapping. Keep the actual Linux exception continuation available there.
Ordinary mapped accesses use the existing scalar WP library. -/
namespace LambekX86Proof.Flat
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {ω σ : Type} {W : World interface ω} {config : UserConfig}
  {fp : Footprint} {g : TraceSpec interface} {a : IntRegs} {v : V}
  {p : Program σ} {i : σ} {Q : Post}

/-- The instruction clause of Refines. A fault is sent to the Linux kernel
with the saved registers and memory of the faulting instruction. -/
def Instruction (config : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (p : Program σ) (i : σ) (a : IntRegs) (v : V) : Prop :=
  ∀ r : Regs, ∀ j, (p.plan 0).Inv i r.user v → intRegs r.user = a →
    ThreadMode config (p.scope.linux.hasTiles v.kernel 0) r.system → NothingPending r.hidden →
    Wp config (p.scope.linux.space v.kernel) fp
      ((p.plan 0).Done fp p.scope.linux W g 0 i v) ((p.plan 0).Raised fp p.scope.linux W g 0 i v)
      (scalarIsa (config.cfg.cpu j) r .instruction) ⟨r,v.mem,false⟩

/-- Specialize the instruction proof of Program.follows to one point.
This permits other points in the same plan to use a stack fault rule. -/
theorem Instruction.ordinary (steps : p.Steps lambekScalarSubset config fp W g 0 i a v) :
    Instruction config fp W g p i a v := by
  rintro r j now rfl mode settled
  rw [scalarIsa,isaWithin_plain mode.1.runsPlainly]
  let raised := (p.plan 0).Raised fp p.scope.linux W g 0 i v
  let env : WpEnv := ⟨config,v.kernel.space,fp,raised,config.cfg.cpu j,r⟩
  have o : Ordinary config r := ⟨now.1,mode.1,settled⟩
  have restarts : env.Restarts ⟨r,v.mem,false⟩ := fun _ _ cause granted =>
    paging_wp rfl (pageFault_wp (cause := cause) now.2.1 (Option.some_get granted).symm
      (Program.again now))
  have cycle {bytes insn next P} (code : Fetches lambekScalarSubset config fp
      (intRegs r.user) v bytes insn next) :=
    WpEnv.Wp.cycle (s := env) (Q := P) (code.inSubset _ o rfl) rfl o rfl code.low code.code
      (code.decodes j) restarts
  cases steps with
  | compute fetch run =>
    refine cycle fetch ?_
    refine (run _ _ r o rfl restarts _ (o.fetched _) (fetch.next ▸ rfl)).mono ?_
    rintro _ _ ⟨_,m,_⟩ ⟨rfl,b,rfl,y,next,there⟩
    exact ⟨now.1.noStep,Program.retire o.inUser
      ⟨rfl,⟨settled,.same _⟩,⟨rfl,rfl,now.1.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
      (.inl ⟨y,next,{now.1 with},now.2.1,there⟩)⟩
  | call fetch stay =>
    cases fetch.next
    refine cycle fetch ?_
    refine .systemCall (o.fetched _) fun _ _ _ => ⟨masked_tf _ now.1.noStep,o.called,?_⟩
    exact paging_wp rfl (stay _ _ _ {now.1 with} now.2.1 rfl)

theorem follows (valid : fp.Valid) (quiet : W.Passive)
    (steps : ∀ i a v, p.At i a v → Instruction config fp W g p i a v) :
    Refines scalarIsa config fp p.scope.linux W g 0 (p.plan 0) where
  valid := valid
  quiet := quiet
  answers := answerExists
  calm _ _ _ now := now.2.1.calm
  current _ _ _ now := switchTo_alone now.2.1.stores.2
  interrupt _ _ _ now := paging_wp rfl (interrupt_wp now.2.1 (Program.again now))
  instruction i r v j now := steps i _ v now.2.2 r j now rfl

def Advance (config : UserConfig) (fp : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (a : IntRegs) (v : V) (Q : Post) : Prop :=
  ∀ σ (p : Program σ) i, p.scope = .alone →
    (∀ b y, Q b y → p.After i b y) → Instruction config fp W g p i a v

theorem Advance.ofStep (step : Step config fp W g a v Q) : Advance config fp W g a v Q :=
  fun _ _ _ _ k => Instruction.ordinary (step _ _ _ k)

/-- For an access to an unmapped page the proof must discharge Raised.
The continuation includes every successful restart and the actual signal
delivery rule, with no assumption that the first fault terminates. -/
theorem Advance.compute {bytes insn next}
    (fetch : Fetches lambekScalarSubset config fp a v bytes insn next)
    (run : ∀ σ (p : Program σ) i, p.scope = .alone → ∀ r j,
      let env : WpEnv := ⟨config,v.kernel.space,fp,
        (p.plan 0).Raised fp p.scope.linux W g 0 i v,config.cfg.cpu j,r⟩
      (p.plan 0).Inv i r.user v → Ordinary config r → intRegs r.user = a →
      env.Restarts ⟨r,v.mem,false⟩ → (∀ b y, Q b y → p.After i b y) →
      env.Computes insn {a with rip := next} ⟨r,v.mem,false⟩
        fun b mem => p.After i b {v with mem := mem}) :
    Advance config fp W g a v Q := by
  rintro σ p i scope k r j now rfl mode settled
  rw [scalarIsa,isaWithin_plain mode.1.runsPlainly]
  let env : WpEnv := ⟨config,v.kernel.space,fp,(p.plan 0).Raised fp p.scope.linux W g 0 i v,
    config.cfg.cpu j,r⟩
  have o : Ordinary config r := ⟨now.1,mode.1,settled⟩
  have restarts : env.Restarts ⟨r,v.mem,false⟩ := fun _ _ cause granted =>
    paging_wp rfl (pageFault_wp (cause := cause) now.2.1 (Option.some_get granted).symm
      (Program.again now))
  refine WpEnv.Wp.cycle (s := env) (fetch.inSubset _ o rfl) rfl o rfl fetch.low fetch.code
    (fetch.decodes j) restarts ?_
  refine (run σ p i scope r j now o rfl restarts k _ (o.fetched _) (fetch.next ▸ rfl)).mono ?_
  rintro _ _ ⟨_,m,_⟩ ⟨rfl,b,rfl,y,next,there⟩
  exact ⟨now.1.noStep,Program.retire o.inUser
    ⟨rfl,⟨settled,.same _⟩,⟨rfl,rfl,now.1.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
    (.inl ⟨y,next,{now.1 with},now.2.1,there⟩)⟩

/-- An execution tree is allowed to branch on a growth decision. -/
inductive Tree (config : UserConfig) (fp : Footprint)
    (W : World interface ω) (g : TraceSpec interface) : IntRegs → V → Type
  | step {a : IntRegs} {v : V} (P : Post) (head : Advance config fp W g a v P)
      (tail : ∀ b y, P b y → Tree config fp W g b y) : Tree config fp W g a v

private def program (config : UserConfig) (fp : Footprint)
    (W : World interface ω) (g : TraceSpec interface) :
    Program (Σ a v, Tree config fp W g a v) where
  scope := .alone
  At x b y := x.1 = b ∧ x.2.1 = y
  Next
    | ⟨_,_,.step _ _ tail⟩, z => ∃ b y proof, z = ⟨b,y,tail b y proof⟩

private theorem ends (t : Tree config fp W g a v) :
    ((program config fp W g).plan 0).Ends ⟨a,v,t⟩ := by
  induction t with
  | step _ _ _ ih => exact .step fun _ ⟨_,_,_,eq⟩ => eq ▸ ih ..

theorem treeOfBlock (block : Block config fp W g Q a v)
    (tail : ∀ b y, Q b y → Nonempty (Tree config fp W g b y)) :
    Nonempty (Tree config fp W g a v) := by
  induction block with
  | done back => exact tail _ _ back
  | step first _ ih =>
    exact ⟨.step _ (.ofStep first) fun b y q => Classical.choice (ih b y q)⟩

theorem totalOfTree {s : Closed interface State ω} {u : UserRegs} {e h launch}
    (ready : ReadyHost e h .any launch W) (valid : fp.Valid) (alone : Alone fp s 0 v)
    (thread : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0)
    (allowed : g.allowed v.trace) (seen : W.Reachable s.trace s.world)
    (eager : ¬ g.mayWait) (tree : Nonempty (Tree h.config fp W g (intRegs u) v)) :
    Total scalarIsa h.config (kernel .any .alone) W s (fun _ => g.post) := by
  obtain ⟨t⟩ := tree
  let prog := program h.config fp W g
  refine (adequate _ _ _ _ scalarIsa h.config fp prog.scope.linux W g (prog.plan 0)
    s 0 ⟨_,_,t⟩ u v (follows valid ready.world.passive ?_) alone thread
    ⟨plain,idle,rfl,rfl⟩ allowed seen).2.2 eager (ends t)
  rintro ⟨_,_,_,head,tail⟩ _ _ ⟨rfl,rfl⟩
  exact head _ _ _ rfl fun b y q => ⟨⟨b,y,tail b y q⟩,⟨_,_,_,rfl⟩,rfl,rfl⟩

end LambekX86Proof.Flat
