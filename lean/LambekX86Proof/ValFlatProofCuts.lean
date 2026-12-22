import LambekX86Proof.ValFlatProofObs
import LambekX86Proof.ValFlatProofFault

namespace LambekX86Proof.Flat
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {ω : Type} {W : World interface ω} {e h launch}
  {s : Closed interface State ω} {x : ProcessImage} {fp : Footprint}
  {a : IntRegs} {v : V} {g : TraceSpec interface}

/-- A loop must take at least one hardware step between successive cuts.
Finite straight-line fragments may stop at an invariant cut or exit. -/
def Cyclic (config : UserConfig) (f : Footprint) (W : World interface ω)
    (g : TraceSpec interface) (a : IntRegs) (v : V) : Prop :=
  ∃ inv : Post, inv a v ∧ ∀ b y, inv b y →
    Advance config f W g b y (Block config f W g inv)

private def loopProgram (inv : Post) (config : UserConfig) (f : Footprint)
    (W : World interface ω) (g : TraceSpec interface) : Program Unit where
  scope := .alone
  At _ := Block config f W g inv
  Next _ _ := True

theorem partialOfCyclic (ready : ReadyHost e h .any launch W)
    (valid : fp.Valid) (alone : Alone fp s 0 v) {u : UserRegs}
    (thread : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0)
    (allowed : g.allowed v.trace) (seen : W.Reachable s.trace s.world)
    (cyc : Cyclic h.config fp W g (intRegs u) v) :
    Partial scalarIsa h.config (kernel .any .alone) W s (fun _ => g.post) := by
  obtain ⟨inv,start,next⟩ := cyc
  let prog := loopProgram inv h.config fp W g
  refine (adequate _ _ _ _ scalarIsa h.config fp prog.scope.linux W g (prog.plan 0)
    s 0 () u v (follows valid ready.world.passive ?_) alone thread
    ⟨plain,idle,Block.done start⟩ allowed seen).2.1
  intro i b y atCut
  change Block h.config fp W g inv b y at atCut
  cases atCut with
  | done back => exact next _ _ back _ prog i rfl fun _ _ block => ⟨(),trivial,block⟩
  | step head tail => exact Advance.ofStep head _ prog i rfl fun _ _ p => ⟨(),trivial,tail _ _ p⟩

theorem Cyclic.prepend {config inv}
    (cut : Block config fp W g inv a v)
    (resume : ∀ b y, inv b y → Advance config fp W g b y (Block config fp W g inv)) :
    Cyclic config fp W g a v := by
  refine ⟨Block config fp W g inv,cut,?_⟩
  intro b y block σ prog i scope more
  cases block with
  | done back => exact resume _ _ back σ prog i scope fun _ _ k => more _ _ (.done k)
  | step head tail => exact Advance.ofStep head σ prog i scope fun _ _ p => more _ _ (.done (tail _ _ p))

/-- If a cut is not accessible, choose one non-accessible successor at
each index. Choice occurs only in a proof about infinite executions. -/
private theorem access {α : Type} {R : α → α → Prop} {x : α}
    (finite : ∀ path : Nat → α, path 0 = x → (∀ n, R (path (n+1)) (path n)) → False) :
    Acc R x := by
  apply Classical.byContradiction
  intro bad
  let S := {y // ¬Acc R y}
  have next (y : S) : ∃ z : S, R z.val y.val := by
    apply Classical.byContradiction
    intro stuck
    exact y.property (.intro _ fun z edge => Classical.byContradiction fun nz =>
      stuck ⟨⟨z,nz⟩,edge⟩)
  let path : Nat → S := Nat.rec ⟨x,bad⟩ (fun _ y => (next y).choose)
  exact finite (fun n => (path n).val) rfl fun n => (next (path n)).choose_spec

/-- Cut indices can include a finite control phase and a prefix of allocation
choices. A branch of the cut graph has to yield a single MSSA path. -/
def Cuts (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (config : UserConfig) (fp : Footprint) (W : World interface ω)
    (a : IntRegs) (v : V) : Prop :=
  ∃ (ι : Type) (R : ι → ι → Prop) (atCut : ι → Post),
    Block config fp W (goal view l m base) (fun b y => ∃ j, atCut j b y) a v ∧
    (∀ i b y, atCut i b y → Advance config fp W (goal view l m base) b y
      (Block config fp W (goal view l m base) (fun c z => ∃ j, R j i ∧ atCut j c z))) ∧
    (Terminates view l m base → ∀ i b y, atCut i b y → Acc R i)

variable {config : UserConfig}

theorem Cuts.cyclic (cuts : Cuts view l m base config fp W a v) :
    Cyclic config fp W (goal view l m base) a v := by
  obtain ⟨ι,R,atCut,first,next,_⟩ := cuts
  refine Cyclic.prepend first ?_
  rintro b y ⟨i,here⟩ σ prog idx scope k
  exact next i b y here σ prog idx scope fun c z more =>
    k c z (more.seq fun _ _ ⟨j,_,cut⟩ => .done ⟨j,cut⟩)

theorem Cuts.finite (cuts : Cuts view l m base config fp W a v)
    (term : Terminates view l m base) :
    Nonempty (Tree config fp W (goal view l m base) a v) := by
  obtain ⟨ι,R,atCut,first,next,down⟩ := cuts
  refine treeOfBlock first ?_
  rintro b y ⟨i,here⟩
  have acc := down term i b y here
  induction acc generalizing b y with
  | intro i _ ih =>
    exact ⟨.step _ (next i b y here) fun _ _ more =>
      Classical.choice (treeOfBlock more fun c z ⟨j,edge,cut⟩ => ih j edge c z cut)⟩

/-- The straightforward instance for cuts that have fixed the choices
already. One fragment may consume multiple virtual instructions. -/
theorem Cuts.ofMSSA (rel : MSSAState → Post)
    (first : Block config fp W (goal view l m base) (fun b y => ∃ t, rel t b y) a v)
    (reachable : ∀ t b y, rel t b y → ∃ src, Initial view l m base src ∧
      MSSAStar ⟨m,LambekSpec.WordWidth.w64.maxAddr⟩ src t)
    (next : ∀ i b y, rel i b y → Advance config fp W (goal view l m base) b y
      (Block config fp W (goal view l m base) (fun c z =>
        ∃ j, Relation.TransGen (fun t s => MSSAStep ⟨m,LambekSpec.WordWidth.w64.maxAddr⟩ s t) j i ∧
          rel j c z))) :
    Cuts view l m base config fp W a v := by
  let R := fun t s => MSSAStep ⟨m,LambekSpec.WordWidth.w64.maxAddr⟩ s t
  refine ⟨MSSAState,Relation.TransGen R,rel,first,next,?_⟩
  intro term t b y here
  obtain ⟨src,init,path⟩ := reachable t b y here
  have acc : Acc R src := access fun f eq steps => term src init f ⟨eq,steps⟩
  suffices ∀ u w, MSSAStar ⟨m,LambekSpec.WordWidth.w64.maxAddr⟩ u w → Acc R u → Acc R w from
    (this src t path acc).transGen
  intro u w run
  induction run with
  | refl => exact id
  | cons step _ ih => exact fun st => ih (st.inv step)

/-- One family of cut invariants suffices for both adequacy theorems. -/
def Blocks (view : ElfView) (l : FlatLayout) (m : MSSAProg) : Prop :=
  ∀ {ω : Type} {W : World interface ω} {e h launch base s x},
    ReadyHost e h .any launch W → 1 ∈ launch.descriptors →
    InitialImage view base h launch (ω := ω) s x → Safe view l m base →
    Cuts view l m base h.config s.kernel.space.footprint W (intRegs x.regs) s.machine.view

end LambekX86Proof.Flat
