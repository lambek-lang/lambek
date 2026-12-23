import LambekX86Proof.EndToEndSignature

/-! Syntactic closure of Solo under substitution, renumbering and
rewriting. We track the two forbidden features even in dead arms. -/
namespace LambekX86Proof.Sequential
open LambekSpec LambekSpec.Passes StructOpt

abbrev S := Solo.Safe
def I (i : Instr) := Prog.detects .atomics (.step i (.trap 0)) = false
def B (b : NarrowCond) := Prog.detects .threads (.branch b []) = false
def A (es : List Expr) := ∀ e ∈ es, S e
def All (p : Prog) := ∀ f ∈ p.funcs, S f.body

theorem all_iff {p} : All p ↔ Solo.Program p := by
  simp only [All,S,Solo.Safe,Solo.Program,Prog.usesThreads,Prog.usesAtomics,
    List.any_eq_false,forall_and,Bool.not_eq_true]

theorem step {i e} : S (.step i e) ↔ I i ∧ S e := by
  simp only [S,Solo.Safe,Prog.uses,Bool.or_eq_false_iff]
  have same : (Prog.detects .atomics (.step i e) = false) = I i := by
    cases i with
    | ghost op => cases op <;> rfl
    | _ => rfl
  rw [same]
  change (false = false ∧ _) ∧ (I i ∧ _) ↔ _
  exact ⟨fun ⟨⟨_,x⟩,y,z⟩ => ⟨y,x,z⟩,fun ⟨y,x,z⟩ => ⟨⟨rfl,x⟩,y,z⟩⟩

theorem jp {j ps cs q b e} : S (.jp j ps cs q b e) ↔ S b ∧ S e := by
  simp [S,Solo.Safe,Prog.uses,Prog.detects,and_assoc,and_left_comm,and_comm]

theorem loop {vs ks w ps cs q e} : S (.loop vs ks w ps cs q e) ↔ S e := by
  simp [S,Solo.Safe,Prog.uses,Prog.detects]

theorem call {k vs cs ds ts σ q e} : S (.call k vs cs ds ts σ q e) ↔ S e := by
  simp [S,Solo.Safe,Prog.uses,Prog.detects]

theorem joined {i c ds ts q e} : ¬S (.threadJoin i c ds ts q e) := fun h => nomatch h.1

theorem cons {e es} : A (e::es) ↔ S e ∧ A es := by simp [A]

theorem branch {b es} : S (.branch b es) ↔ B b ∧ A es := by
  have arms : A es ↔ Prog.usesArms .threads es = false ∧ Prog.usesArms .atomics es = false := by
    induction es with
    | nil => exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ _ m => nomatch m⟩
    | cons e es ih =>
      rw [cons,ih]
      simp [S,Solo.Safe,Prog.usesArms,and_assoc,and_left_comm,and_comm]
  rw [arms]
  simp only [S,Solo.Safe,Prog.uses,Bool.or_eq_false_iff]
  have same : (Prog.detects .threads (.branch b es) = false) = B b := by cases b <;> rfl
  rw [same]
  change (B b ∧ _) ∧ (false = false ∧ _) ↔ _
  simp [and_assoc]

theorem wireI (ρ : Wires) {i} (h : I i) : I (ρ.instr i) := by
  cases i with
  | ghost g => cases g <;> first | exact h | rfl
  | effect x => cases x <;> first | exact h | rfl
  | _ => rfl

theorem wireB (ρ : Wires) {b} (h : B b) : B (ρ.narrow b) := by
  cases b <;> first | exact h | rfl

theorem renamed {f : Func} (h : S f.body) : S (renumberFunc f).body := by
  unfold renumberFunc
  dsimp only; split
  · exact h
  simp only [S,Solo.Safe,renumberExpr_uses]; exact h

theorem compacted {f e} (h : S e) : S (compact f e).body :=
  renamed (f := {f with body := e}) h

theorem choose {es i e} (h : A es) (get : listGet es i = some e) : S e :=
  h _ (getMem get)

theorem propagate {e} (safe : S e) (ww k) : S (pureProp ww k e) := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ ww k, A (pureArms ww k es))
      generalizing ww k with
  | step i e ih =>
    obtain ⟨ok,h⟩ := step.mp safe
    cases i <;> simp only [pureProp]
    case pure => split <;> exact step.mpr ⟨rfl,ih h _ _⟩
    all_goals exact step.mpr ⟨ok,ih h _ _⟩
  | branch b es ih =>
    obtain ⟨ok,h⟩ := branch.mp safe
    rw [pureProp]; dsimp only; split
    · rename_i get; obtain ⟨_,_,hit⟩ := option_bind_some get; exact choose (ih h _ _) hit
    exact branch.mpr ⟨ok,ih h _ _⟩
  | call _ _ _ _ _ _ _ _ ih => exact call.mpr (ih (call.mp safe) _ _)
  | loop _ _ _ _ _ _ _ ih => exact loop.mpr (ih (loop.mp safe) _ _)
  | jp _ _ _ _ _ _ a b => exact jp.mpr ⟨a (jp.mp safe).1 _ _,b (jp.mp safe).2 _ _⟩
  | threadJoin => exact (joined safe).elim
  | nil h _ _ => exact h
  | cons _ _ a b h _ _ => exact cons.mpr ⟨a (cons.mp h).1 _ _,b (cons.mp h).2 _ _⟩
  | _ => exact safe

theorem dce {e} (safe : S e) (clean live) : S (deadPureDCE clean live e).1 := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ c l, A (deadArms c l es).1)
      generalizing clean live with
  | step i e ih =>
    obtain ⟨ok,h⟩ := step.mp safe
    cases i <;> simp only [deadPureDCE]
    case pure =>
      split <;> split <;> first | exact ih h _ _ | exact step.mpr ⟨ok,ih h _ _⟩
    all_goals exact step.mpr ⟨ok,ih h _ _⟩
  | branch _ _ ih => exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2 _ _⟩
  | call _ _ _ _ _ _ _ _ ih => exact call.mpr (ih (call.mp safe) _ _)
  | loop _ _ _ _ _ _ _ ih => exact loop.mpr (ih (loop.mp safe) _ _)
  | jp _ _ _ _ _ _ a b => exact jp.mpr ⟨a (jp.mp safe).1 _ _,b (jp.mp safe).2 _ _⟩
  | threadJoin => exact (joined safe).elim
  | nil h _ _ => exact h
  | cons _ _ a b h _ _ => exact cons.mpr ⟨a (cons.mp h).1 _ _,b (cons.mp h).2 _ _⟩
  | _ => exact safe

def Spine (acc : List SpineFrame) := ∀ {e}, S e → S (unwindSpine acc e)

theorem empty : Spine [] := fun h => h

theorem steps {is : List Instr} (ok : ∀ i ∈ is, I i) {e} (h : S e) :
    S (is.foldr Expr.step e) := by
  induction is with
  | nil => exact h
  | cons i is ih => exact step.mpr ⟨ok _ (.head _),ih (fun _ m => ok _ (.tail _ m))⟩

theorem plugSafe {e} (safe : S e) (j edit)
    (ok : ∀ k vs cs w, S (JumpEdit.apply edit k vs cs w)) : S (plug j edit e) := by
  induction e using Expr.rec (motive_2 := fun es => A es → A (plugArms j edit es)) with
  | step _ _ ih => exact step.mpr ⟨(step.mp safe).1,ih (step.mp safe).2⟩
  | branch _ _ ih => exact branch.mpr ⟨(branch.mp safe).1,ih (branch.mp safe).2⟩
  | call _ _ _ _ _ _ _ _ ih => exact call.mpr (ih (call.mp safe))
  | loop _ _ _ _ _ _ _ ih => exact loop.mpr (ih (loop.mp safe))
  | jp _ _ _ _ _ _ a b =>
    rw [plug]; apply jp.mpr
    exact ⟨a (jp.mp safe).1,by split <;> first | exact (jp.mp safe).2 | exact b (jp.mp safe).2⟩
  | jmp => rw [plug]; split <;> first | exact ok _ _ _ _ | exact safe
  | threadJoin => exact (joined safe).elim
  | nil h => exact h
  | cons _ _ a b h => exact cons.mpr ⟨a (cons.mp h).1,b (cons.mp h).2⟩
  | _ => exact safe

theorem normal {e} (safe : S e) (ρ π acc) (stk : Spine acc) : S (normAux ρ π acc e) := by
  induction e using Expr.rec (motive_2 := fun es => A es → ∀ ρ π, A (normArms ρ π es))
      generalizing ρ π acc with
  | step _ _ ih =>
    rw [normAux]
    exact ih (step.mp safe).2 _ _ _ (fun h => stk (step.mpr ⟨wireI _ (step.mp safe).1,h⟩))
  | call _ _ _ _ _ _ _ _ ih =>
    rw [normAux]
    exact ih (call.mp safe) _ _ _ (fun h => stk (call.mpr h))
  | jp _ _ _ _ _ _ a b =>
    obtain ⟨x,y⟩ := jp.mp safe
    rw [normAux]; split
    · exact b y _ _ _ stk
    split
    · exact b y _ _ _ stk
    apply stk
    dsimp only
    split
    · exact b y _ _ _ empty
    split
    · exact plugSafe (b y _ _ _ empty) _ _ (fun _ _ _ _ => a x _ _ _ empty)
    exact jp.mpr ⟨a x _ _ _ empty,b y _ _ _ empty⟩
  | loop _ _ _ _ _ _ _ ih =>
    rw [normAux]; dsimp only; split
    · exact ih (loop.mp safe) _ _ _ stk
    exact stk (loop.mpr (ih (loop.mp safe) _ _ _ empty))
  | branch _ _ ih =>
    rw [normAux]
    exact stk (branch.mpr ⟨wireB _ (branch.mp safe).1,ih (branch.mp safe).2 _ _⟩)
  | threadJoin => exact (joined safe).elim
  | nil h _ _ => exact h
  | cons _ _ a b h _ _ => exact cons.mpr ⟨a (cons.mp h).1 _ _ _ empty,b (cons.mp h).2 _ _⟩
  | _ => rw [normAux]; exact stk ⟨rfl,rfl⟩

end LambekX86Proof.Sequential
