import LambekX86Proof.ValMachSavedBank
import LambekX86Proof.ValMachSwitch

/-! Execute a machine jump by binding exactly the non-proof source
arguments. Sources are read before any destination register is changed. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {x y z : Verify.Ctx} {c t : Ctx} {r old next : RawState} {s m : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {ps : ValPorts}
  {xs : List VReg} {vs : List RawVal}

theorem Fits.length (h : Fits ps vs) :
    ((ports ps).map Prod.fst).length = (vs.filter (· != .zeroSlot)).length := by
  induction ps generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons pair ps ih =>
    obtain ⟨j,ty⟩ := pair
    cases vs with
    | nil => contradiction
    | cons val vs =>
      obtain ⟨head,more⟩ := h
      by_cases zero : ty.isZeroSlot = true
      · change (if ty.isZeroSlot then _ else _) at head
        rw [ite_eq_left zero] at head
        subst val
        simpa [ports,zero] using ih more
      change (if ty.isZeroSlot then _ else _) at head
      rw [ite_eq_right zero] at head
      rw [List.filter_cons_of_pos (by exact bne_iff_ne.mpr head)]
      simpa [ports,zero] using ih more

theorem bindExists {rs : RegEnv} (len : xs.length = vs.length) :
    ∃ ys, RawMachine.bindVals rs xs vs = some ys := by
  induction xs generalizing vs rs with
  | nil => cases vs <;> cases len; exact ⟨_,rfl⟩
  | cons i xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih (rs := rs.insert i v) (Nat.succ.inj len)

theorem mappedLength {α β : Type} {f : α → Option β} {as bs} (h : List.mapM f as = some bs) :
    as.length = bs.length := by
  induction as generalizing bs with
  | nil => cases h; rfl
  | cons i is ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,tail,h⟩ := option_bind_some h
    cases h
    exact congrArg Nat.succ (ih tail)

def loopCtx (c : Ctx) (ps : ValPorts) : Ctx :=
  { (c.bind ((ports ps).map Prod.fst)).child with loopFrames := some c.frames }

end LambekX86Proof.ValMach
