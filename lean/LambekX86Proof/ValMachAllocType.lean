import LambekX86Proof.ValMachMeasure
import LambekX86Proof.ValMachTyped

/-! The success arm allocates three consecutive names. The refusal
arm reserves the same interval without activating it. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {env : Env} {x y : Ctx} {arms : List Arm} {es : List Expr}
  {p : Prog} {r : RawState} {c : LambekBackend.ValMach.Ctx} {f : Func}
  {size align minA cell lo hi len ptr al mem base n : Nat}

def cellArms (minA cell lo hi len ptr al mem base : Nat) : List Arm :=
  [{ q := {cells := [cell],pos := [lo,hi]}
     vs := [(len,.len 1 (.var lo) (.var hi)),(ptr,.ptr byte (.cell cell) (.var lo) (.var hi)),
       (al,.align cell (.var lo) minA)]
     cs := [(mem,.mem byte cell (.var lo) (.var hi) .uninit),(base,.base cell (.var lo) (.var hi))] },{}]

theorem cellTypes (ok : narrow env x n
    (.brAllocCell size align minA cell lo hi len ptr al mem base) = some (y,arms)) :
    x.val size = some .nz ∧ x.val align = some env.word ∧
    y = x ∧ arms = cellArms minA cell lo hi len ptr al mem base := by
  obtain ⟨_,gd,ok⟩ := option_bind_some ok
  cases ok
  obtain ⟨pair,a⟩ := Bool.and_eq_true_iff.mp (guarded gd)
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp pair).2,of_decide_eq_true a,rfl,rfl⟩

theorem Typed.cellInputs (ty : Typed p r c env f x)
    (pc : r.expr = .branch (.brAllocCell size align minA cell lo hi len ptr al mem base) es) :
    ∃ n a, RawMachine.word r size = some n ∧ RawMachine.word r align = some a := by
  obtain ⟨_,ok⟩ := ty.checked
  rw [pc,verifyExpr] at ok
  obtain ⟨⟨_,_⟩,nar,_⟩ := option_bind_some ok
  obtain ⟨nt,atp,_⟩ := cellTypes nar
  obtain ⟨_,_,_,sat⟩ := ty.sat
  obtain ⟨v,hv,sv⟩ := sat _ _ nt
  obtain ⟨w,hw,sw⟩ := sat _ _ atp
  cases v <;> try contradiction
  cases w <;> try contradiction
  rw [RawMachine.word,RawMachine.word,hv,hw]
  exact ⟨_,_,rfl,rfl⟩

theorem cellNames (fold : (cellArms minA cell lo hi len ptr al mem base).foldlM reserve x = some y) :
    [len,ptr,al] = List.range' x.vs.size 3 ∧ y.vs.size = x.vs.size + 3 :=
  reserved fold (by
    intro a m
    simp only [cellArms,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl <;> rfl)

end LambekX86Proof.ValMach
