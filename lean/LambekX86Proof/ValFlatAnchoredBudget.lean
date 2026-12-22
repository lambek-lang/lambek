import LambekX86Proof.ValFlatAnchoredSiteSave

/-! Synchronize the sizing traversal with the printed scope. During sizing
only the ports of a target are known. Its eventual label is immaterial. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

structure Fits (a b : Needs) : Prop where
  stage : a.stage ≤ b.stage
  arguments : a.outgoing ≤ b.outgoing
  results : a.results ≤ b.results
  target : a.indirect = true → b.indirect = true

structure Ports (a b : Scope) : Prop where
  joins : ∀ j, (a.joins.get j).map Prod.snd = (b.joins.get j).map Prod.snd
  loop : a.back.map Prod.snd = b.back.map Prod.snd

def Budget (m : MSSAProg) (fn : MSSAFunc) (labels : Scope) (e : MSSAExpr) :=
  ∃ env start, Ports env labels ∧
    Fits (needsIn .x86_64 env fn.classes (homes fn) start e) (requirements m fn)

variable {a b d : Needs} {m : MSSAProg} {fn : MSSAFunc} {labels env scope : Scope}
  {e n body : MSSAExpr} {ps : MPorts} {j : Nat} {xs : List Nat} {i : MSSAInstr}

namespace Fits

theorem refl (a : Needs) : Fits a a := ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩

theorem trans (x : Fits a b) (y : Fits b d) : Fits a d :=
  ⟨Nat.le_trans x.stage y.stage,Nat.le_trans x.arguments y.arguments,
    Nat.le_trans x.results y.results,y.target ∘ x.target⟩

theorem step (a : Needs) (i : MSSAInstr) : Fits a (a.step .x86_64 i) := by
  cases i <;> try exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩
  case fence kind => cases kind <;> exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩
  case unop op _ _ => cases op <;> exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩
  case divConst _ _ _ _ sign _ _ => cases sign <;> exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩

theorem transfer (a : Needs) (cs h xs ps) :
    Fits a (a.transfer .w64 cs h xs ps) :=
  ⟨Nat.le_max_left ..,Nat.le_refl _,Nat.le_refl _,id⟩

theorem call (a : Needs) (abi : CallABI) (ind : Bool) :
    Fits a ({a with indirect := a.indirect || ind}.call .x86_64 abi) :=
  ⟨Nat.le_refl _,Nat.le_max_left ..,Nat.le_max_left ..,fun h => by simp [Needs.call,h]⟩

theorem ret (a : Needs) (cs h xs abi) : Fits a (a.ret .w64 cs h xs abi) := by
  rw [Needs.ret]
  split
  · refine ⟨?_,Nat.le_refl _,Nat.le_refl _,id⟩
    dsimp only
    generalize a.stage = t
    induction xs generalizing t with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply Nat.le_trans _ (ih _)
      split <;> first | exact Nat.le_refl _ | exact Nat.le_max_left ..
  exact transfer ..

variable (cs : Classes) (h : Homes)

mutual
theorem tree (env : Scope) (a : Needs) (e : MSSAExpr) :
    Fits a (needsIn .x86_64 env cs h a e) := by
  cases e
  case trap => exact refl _
  case tailCall k xs abi =>
    cases k
    case extern => exact ⟨Nat.le_max_left ..,Nat.le_max_left ..,Nat.le_max_left ..,id⟩
    all_goals
      refine ⟨Nat.le_max_left ..,Nat.le_refl _,Nat.le_refl _,?_⟩
      intro yes
      simp [needsIn,yes]
  all_goals rw [needsIn]
  case step i n => exact (step a i).trans (tree env _ n)
  case call k xs _ abi n =>
    exact (call a abi _).trans ((transfer ..).trans (tree env _ n))
  case jp _ _ b n => exact (tree env _ b).trans (tree _ _ n)
  case loop _ _ b => exact (transfer ..).trans (tree _ _ b)
  case branch q es => exact arms env a es
  case ret xs abi => exact ret ..
  case spawn fn xs y l n =>
    apply trans _ (tree env _ n)
    apply trans _ (tree env _ l)
    exact ⟨Nat.le_max_left ..,Nat.le_refl _,Nat.le_refl _,id⟩
  case join _ _ n => apply trans _ (tree env _ n); exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩
  case jmp | contLoop => exact transfer ..
  all_goals exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,id⟩

theorem arms (env : Scope) (a : Needs) (es : List MSSAExpr) :
    Fits a (armNeeds .x86_64 env cs h a es) := by
  cases es with
  | nil => exact refl _
  | cons e es => rw [armNeeds]; exact (tree env a e).trans (arms env _ es)
end

end Fits
end LambekX86Proof.Flat.Stitch
