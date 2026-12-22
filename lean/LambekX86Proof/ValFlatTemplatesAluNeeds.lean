import LambekX86Proof.ValFlatTemplatesAluDispatch

namespace LambekX86Proof.Flat.Alu
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open LambekBackend.X86 (Atom)

open NativeLower (Needs Scope needsIn armNeeds)

theorem step_le (r : Needs) (i : MSSAInstr) : r.temp ≤ (r.step .x86_64 i).temp := by
  cases i <;> try exact Nat.le_refl _
  case fence kind => cases kind <;> exact Nat.le_refl _
  case unop op _ _ => cases op <;> first | exact Nat.le_refl _ | exact Nat.le_max_right ..
  case divConst _ _ _ _ sign _ _ => cases sign <;> first | exact Nat.le_refl _ | exact Nat.le_max_right ..
  all_goals exact Nat.le_max_right ..

variable (cs : RegAlloc.Classes) (h : RegAlloc.Homes)

mutual
theorem needs_le (env : NativeLower.Scope) (r : Needs) (e : MSSAExpr) :
    r.temp ≤ (needsIn .x86_64 env cs h r e).temp := by
  cases e <;> try exact Nat.le_refl _
  case tailCall k xs a => cases k <;> exact Nat.le_refl _
  all_goals rw [needsIn]
  case step i n => exact Nat.le_trans (step_le r i) (needs_le env _ n)
  case call k xs ds a n => apply Nat.le_trans _ (needs_le env _ n); exact Nat.le_refl _
  case spawn fn xs y l n =>
    apply Nat.le_trans _ (needs_le env _ n)
    apply Nat.le_trans _ (needs_le env _ l)
    exact Nat.le_refl _
  case join _ _ n => apply Nat.le_trans _ (needs_le env _ n); exact Nat.le_refl _
  case jp _ _ b n => exact Nat.le_trans (needs_le env _ b) (needs_le _ _ n)
  case loop _ _ b => apply Nat.le_trans _ (needs_le _ _ b); exact Nat.le_refl _
  case branch q es => exact arms_le env r es
  case ret xs a => unfold NativeLower.Needs.ret; split <;> exact Nat.le_refl _

theorem arms_le (env : NativeLower.Scope) (r : Needs) (es : List MSSAExpr) :
    r.temp ≤ (armNeeds .x86_64 env cs h r es).temp := by
  cases es with
  | nil => rw [armNeeds]; exact Nat.le_refl _
  | cons e es => rw [armNeeds]; exact Nat.le_trans (needs_le env r e) (arms_le env _ es)
end

theorem needs_temp {op : MSSAInstr} {n e : MSSAExpr} (yes : needsTemp op = true)
    (path : Inside (.step op n) e) (env : NativeLower.Scope) (r : Needs) :
    8 ≤ (needsIn .x86_64 env cs h r e).temp := by
  induction path generalizing env r with
  | here =>
    rw [needsIn]
    apply Nat.le_trans _ (needs_le ..)
    cases op <;> try contradiction
    rename_i _ _ _ _ sign _ _
    cases sign
    · contradiction
    exact Nat.le_max_left ..
  | step _ ih | call _ ih | join _ ih | loop _ ih | jpRight _ ih | spawnRight _ ih =>
    rw [needsIn]; exact ih _ _
  | jpLeft _ ih | spawnLeft _ ih => rw [needsIn]; exact Nat.le_trans (ih _ _) (needs_le ..)
  | arm mem _ ih =>
    rw [needsIn]
    induction mem generalizing r with
    | head => rw [armNeeds]; exact Nat.le_trans (ih env r) (arms_le ..)
    | tail _ _ rest => rw [armNeeds]; exact rest _

end LambekX86Proof.Flat.Alu
