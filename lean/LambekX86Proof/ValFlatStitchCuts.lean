import LambekX86Proof.ValFlatStitchOrder
import LambekX86Proof.ValFlatLinuxWp

/-! A cut carries a virtual state and the physical invariant. The first
attempt makes a cycle productive. Any number of later instructions in the
same fragment can themselves encounter Linux stack faults. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {base : Nat}
  {ω : Type} {W : World interface ω} {e h launch}
  {s : Closed interface State ω} {x : ProcessImage} {fp : Footprint}
  {a : IntRegs} {v : V} {cfg : UserConfig} {P Q : Post} {g : TraceSpec interface}

theorem advance (head : LinuxAdvance cfg fp W g a v P)
    (tail : ∀ b y, P b y → LinuxBlock cfg fp W g Q b y) :
    LinuxBlock cfg fp W g Q a v :=
  .step (head.thenBlock tail) fun _ _ block => block

theorem access {sp : U64} (probe : StackAccess cfg fp W g a v sp P)
    (tail : ∀ b y, P b y → LinuxBlock cfg fp W g Q b y) :
    LinuxBlock cfg fp W g Q a v :=
  advance (.ofStackAccess probe) tail

def AtCut (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (rel : MSSAState → Post) (t : MSSAState) : Post := fun b y =>
  Reached view l m base t ∧ rel t b y

def Next (view : ElfView) (l : FlatLayout) (m : MSSAProg) (base : Nat)
    (fp : Footprint) (top : Nat) (rel : MSSAState → Post) (t : MSSAState) : Post :=
  fun b y => MainPost view base fp top (goal view l m base) b y ∨
    ∃ u, Progress m u t ∧ rel u b y

theorem Reached.more {t u : MSSAState} (path : Reached view l m base t)
    (edges : Progress m u t) : Reached view l m base u := by
  induction edges with
  | single e => exact path.step e
  | tail _ e ih => exact ih (path.step e)

theorem Reached.abort {t : MSSAState} (path : Reached view l m base t)
    (trace : TraceRel v t.ioLog) :
    (goal view l m base).post v.trace (.killed SIGSEGV) := by
  obtain ⟨_,init,reach⟩ := path.fixed
  exact stackAbort init reach trace

theorem cuts (ok : checkFlatX86 view m = true) (eq : flatLayout view m = some l)
    (ready : ReadyHost e h .any launch W) (rel : MSSAState → Post)
    (first : LinuxBlock h.config s.kernel.space.footprint W (goal view l m base)
      (fun c z => ∃ j, AtCut view l m base rel j c z) (intRegs x.regs) s.machine.view)
    (next : ∀ t b y, Reached view l m base t → rel t b y →
      LinuxAttempt h.config s.kernel.space.footprint W (goal view l m base) b y
        (LinuxBlock h.config s.kernel.space.footprint W (goal view l m base)
          (Next view l m base s.kernel.space.footprint x.rsp rel t))) :
    LinuxCuts view l m base h.config s.kernel.space.footprint W (intRegs x.regs) s.machine.view := by
  refine ⟨MSSAState,Progress m,AtCut view l m base rel,
    first,?_,fun term _ _ _ here => here.1.down term⟩
  rintro t b y ⟨path,here⟩ σ plan idx scope after
  refine next t b y path here σ plan idx scope fun c z more => after _ _ (more.seq ?_)
  rintro d w (returned|⟨u,edges,back⟩)
  · exact .ofBlock (finishMain ok eq ready returned _)
  exact .done ⟨u,edges,path.more edges,back⟩

end LambekX86Proof.Flat.Stitch
