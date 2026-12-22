import LambekX86Proof.ValMachShape

/-! A solo program has the structural induction principles needed for
replay, even under an erased arm. MMIO steps can occur syntactically
but cannot pass validation at a live program point. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

def scalarOp : Instr → Bool
  | .pure .. | .ghost .. | .effect (.ioEmit ..) => true
  | .mem (.putTag ..) | .mem (.ptrSplit ..) | .mem (.splitIdxPos ..)
  | .mem (.ptrField ..) | .mem (.staticPtr ..)
  | .mem (.load ..) | .mem (.store ..) | .mem (.take ..) | .mem (.put ..)
  | .mem (.lenJoin ..) | .mem (.lenBytes ..) | .mem (.zeroLen ..) | .mem (.oneLen ..)
  | .mem (.freeCell ..) | .mem (.pushStack ..) | .mem (.popStack ..) | .mem (.openPack ..) | .mem (.mkPack ..) | .mem (.splitCut ..) | .mem (.ptrJoin ..) | .mem (.mkClosure ..) | .mem (.mkFnPtr ..) => true
  | _ => false

def scalarCond : NarrowCond → Bool
  | .brMatch .. | .brLtIdx .. | .brAligned .. | .brPoolCastPod .. | .brAllocCell .. | .brAdj .. | .brHasFeat .. | .brOpenPack .. | .brSwitch .. | .brNz .. | .brLt .. | .brLe ..
  | .brUnconsLen .. | .brDivLen .. | .brTakeBytes .. => true
  | _ => false

theorem scalarStep {i e} (h : scalarOp i = true) (next : ScalarTree e) :
    ScalarTree (.step i e) := by
  cases i with
  | pure => exact .step next
  | ghost => exact .ghost next
  | effect op => cases op <;> first | contradiction | exact .output next
  | mem op =>
    cases op <;> try contradiction
    case putTag => exact .tag next
    case ptrSplit => exact .part next
    case splitIdxPos => exact .index next
    case ptrField => exact .field next
    case staticPtr => exact .staticPtr next
    case load | store | put | take => exact .data (by constructor) next
    case freeCell => exact .free next
    case pushStack => exact .push next
    case popStack => exact .pop next
    case openPack => exact .openPack next
    case mkPack => exact .make next
    case splitCut => exact .cut next
    all_goals exact .single (by constructor) next

theorem scalarBranch {q es} (h : scalarCond q = true) (arms : ∀ e ∈ es, ScalarTree e) :
    ScalarTree (.branch q es) := by
  cases q <;> try contradiction
  all_goals first
    | exact .compare arms
    | exact .discr arms
    | exact .openArms arms
    | exact .switch arms
    | exact .feature arms
    | exact .cell arms
    | exact .aligned arms
    | exact .pod arms
    | exact .adj arms
    | exact .refine (by constructor) arms
    | exact .measure (by constructor) arms

theorem soloTree (e : Expr) (solo : Solo.Safe e) : ScalarTree e := by
  induction e using Expr.rec (motive_2 := fun es =>
      Prog.usesArms .threads es = false → Prog.usesArms .atomics es = false →
        ∀ e ∈ es, ScalarTree e) with
  | step i e ih =>
    obtain ⟨threads,atoms⟩ := solo
    rw [Prog.uses,Bool.or_eq_false_iff] at threads atoms
    have next := ih ⟨threads.2,atoms.2⟩
    cases i with
    | pure => exact .step next
    | ghost => exact .ghost next
    | mem op => cases op <;> exact scalarStep rfl next
    | effect op =>
      have no := atoms.1
      cases op <;> first | contradiction | exact .output next | exact .mmioRead next | exact .mmioWrite next
  | call _ _ _ _ _ _ _ _ ih => exact .call (ih solo)
  | loop _ _ _ _ _ _ _ ih => exact .loop (ih solo)
  | threadJoin => have no := solo.1; contradiction
  | jp _ _ _ _ _ _ body cont =>
    obtain ⟨threads,atoms⟩ := solo
    simp only [Prog.uses,Bool.or_eq_false_iff] at threads atoms
    exact .join (body ⟨threads.2.1,atoms.2.1⟩) (cont ⟨threads.2.2,atoms.2.2⟩)
  | branch q es ih =>
    obtain ⟨threads,atoms⟩ := solo
    rw [Prog.uses,Bool.or_eq_false_iff] at threads atoms
    have no := threads.1
    apply scalarBranch _ (ih threads.2 atoms.2)
    cases q <;> first | rfl | contradiction
  | jmp => exact .jump
  | contLoop => exact .cont
  | tailCall => exact .tail
  | exit => exact .exit
  | ret => exact .ret
  | trap => exact .trap
  | nil _ _ _ mem => cases mem
  | cons _ _ ih tail threads atoms e mem =>
    rw [Prog.usesArms,Bool.or_eq_false_iff] at threads atoms
    rcases List.mem_cons.mp mem with rfl|m
    · exact ih ⟨threads.1,atoms.1⟩
    exact tail threads.2 atoms.2 e m

theorem soloBodies {p : Prog} (solo : Solo.Program p) : ∀ f ∈ p.funcs, ScalarTree f.body := by
  intro f mem
  apply soloTree
  obtain ⟨threads,atoms⟩ := solo
  simp only [Prog.usesThreads,Prog.usesAtomics,List.any_eq_false] at threads atoms
  exact ⟨Bool.eq_false_iff.mpr (threads f mem),Bool.eq_false_iff.mpr (atoms f mem)⟩

end LambekX86Proof.ValMach
