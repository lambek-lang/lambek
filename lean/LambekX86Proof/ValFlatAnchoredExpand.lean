import LambekX86Proof.ValFlatAnchoredOutput
import LambekX86Proof.ValFlatAnchoredContinuity

/-! Expose exactly the three optimizations that bypass a normal scalar
template. Coalesced spill copies, dependency markers, and immutable
recipes can all yield empty code. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc

def pre (c : Ctx) : MSSAInstr → NativeLower.Result Code
  | .depPreserve .. => pure []
  | _ => reloads c

def remainder (c : Ctx) (s : Out) (i : MSSAInstr) : NativeLower.Result Out := do
  let part ← instr c i s.fresh
  let loads ← pre c i
  let s := s.emit (loads ++ part.pre)
  let s := if part.cycle.isEmpty then s else
    { ((s.emit [jumpTo c s.fresh]).start s.fresh).emit part.cycle with fresh := s.fresh+1 }
  return s.emit (← Hint.saves c)

variable {c : Ctx} {s t : Out} {i : MSSAInstr} {x d : Nat} {part : Fragment}

def Coalesced (c : Ctx) (i : MSSAInstr) :=
  ∃ x d k, (i = .movReg x d ∨ i = .slotCast x d) ∧
    homeSlot c.h x = some (.mem k) ∧ homeSlot c.h d = some (.mem k)

theorem copyCase (copy : i = .movReg x d ∨ i = .slotCast x d)
    (ok : (do
      if let (some (.mem src), some (.mem dst)) := (homeSlot c.h x,homeSlot c.h d) then
        if src == dst && cls c.f.classes x == cls c.f.classes d then return s
      remainder {c with liveVecs := []} s i) = .ok t) :
    (Coalesced c i ∧ t = s) ∨ remainder {c with liveVecs := []} s i = .ok t := by
  split at ok
  · rename_i src dst eq
    split at ok
    · rename_i good
      have same := eq_of_beq (Bool.and_eq_true_iff.mp good).1
      subst dst
      obtain ⟨left,right⟩ := Prod.mk.inj eq
      exact .inl ⟨⟨x,d,src,copy,left,right⟩,(Except.ok.inj ok).symm⟩
    exact .inr ok
  exact .inr ok

theorem unfoldStep (valid : checkScalarInstr i = true)
    (ok : NativeLower.step c s i = .ok t) :
    (Coalesced c i ∧ t = s) ∨ remainder {c with liveVecs := []} s i = .ok t := by
  unfold NativeLower.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases i <;> try contradiction
  case movReg x d _ => exact copyCase (x := x) (d := d) (.inl rfl) ok
  case slotCast x d _ => exact copyCase (x := x) (d := d) (.inr rfl) ok
  all_goals exact .inr ok

inductive Core (c : Ctx) (i : MSSAInstr) : Fragment → Prop
  | normal {xs} (lower : simple c i = .ok xs) : Core c i ⟨xs,[]⟩
  | erased {x q w} (made : i.recipe = some (x,q)) (home : c.h[x]?.join = some (.remat w)) :
      Core c i ⟨[],[]⟩

def fallback (c : Ctx) (i : MSSAInstr) : NativeLower.Result Fragment := do
  if let some (x,_) := i.recipe then
    if let some (.remat _) := c.h[x]?.join then return {}
  return {pre := ← simple c i}

theorem fallbackCase (ok : fallback c i = .ok part) : Core c i part := by
  unfold fallback at ok
  split at ok
  all_goals try split at ok
  all_goals try solve | cases ok; exact .erased (by assumption) (by assumption)
  all_goals
    obtain ⟨_,eq,more⟩ := bindResult ok
    cases more
    exact .normal eq

theorem core {label} (valid : checkScalarInstr i = true) (cold : c.bmi2 = false)
    (ok : instr c i label = .ok part) : Core c i part := by
  cases i <;> try contradiction
  case depPreserve => cases ok; exact .normal rfl
  case alu =>
    rw [instr] at ok
    split at ok
    · rename_i h; simp [cold] at h
    obtain ⟨_,eq,more⟩ := bindResult ok
    cases more
    exact .normal eq
  all_goals exact fallbackCase ok

end LambekX86Proof.Flat.Stitch.Listing
