import LambekX86Proof.ValMachProof

/-! Executable characterization of the source fragment covered by the
replay theorem. This is separate from the backend validation decision. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend

mutual
def covered : Expr → Bool
  | .step i e => scalarOp i && covered e
  | .call _ _ _ _ _ _ _ e | .loop _ _ _ _ _ _ e => covered e
  | .jp _ _ _ _ b e => covered b && covered e
  | .branch q es => scalarCond q && coveredArms es
  | .threadJoin .. => false
  | .jmp .. | .contLoop .. | .tailCall .. | .exit .. | .trap .. | .ret .. => true

def coveredArms : List Expr → Bool
  | [] => true
  | e::es => covered e && coveredArms es
end

theorem covered_sound {e : Expr} (h : covered e = true) : ScalarTree e := by
  induction e using covered.induct
    (motive_2 := fun es => coveredArms es = true → ∀ e ∈ es, ScalarTree e) with
  | case1 _ _ ih =>
    obtain ⟨op,next⟩ := Bool.and_eq_true_iff.mp h
    exact scalarStep op (ih next)
  | case2 _ _ _ _ _ _ _ _ ih => exact .call (ih h)
  | case3 _ _ _ _ _ _ _ ih => exact .loop (ih h)
  | case4 _ _ _ _ _ _ left right =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact .join (left a) (right b)
  | case5 _ _ ih =>
    obtain ⟨q,ok⟩ := Bool.and_eq_true_iff.mp h
    exact scalarBranch q (ih ok)
  | case6 => contradiction
  | case7 => exact .jump
  | case8 => exact .cont
  | case9 => exact .tail
  | case12 => exact .ret
  | case10 => exact .exit
  | case11 => exact .trap
  | case13 _ _ mem => cases mem
  | case14 _ _ head tail h e mem =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp mem with rfl|m
    · exact head one
    exact tail rest e m

def coveredProg (p : Prog) := p.funcs.all fun f => covered f.body

theorem checkMach_sound_covered {p : Prog} {m : MSSAProg} {plan : CertLivePlan}
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false) (hcert : Certified p plan)
    (hchk : checkMach p m plan = true)
    (coverage : coveredProg p = true) : SoloRefines p m :=
  checkMach_sound_scalar hver hsolo hnoext hcert hchk fun f mem =>
    covered_sound (List.all_eq_true.mp coverage f mem)

end LambekX86Proof.ValMach
