import LambekX86Proof.ValFlatAnchoredSpill

/-! No worker packet competes with the shared staging and result area.
The layout alignment of that area is always a multiple of one word. -/
namespace LambekX86Proof.Flat.Stitch.Spill
open LambekBackend NativeLower RegAlloc

def Shared (a : Needs) := a.packet = 0 ∧ a.resultAlign % 8 = 0

private theorem multiple {a b : Nat} (ha : a%8 = 0) (hb : b%8 = 0) :
    max a b % 8 = 0 := by omega

theorem slots (ss : List CallSlot) : slotAlignment .x86_64 ss % 8 = 0 := by
  unfold slotAlignment
  suffices ∀ n : Nat, n % 8 = 0 →
      ss.foldl (fun d s => match s with
        | .mem _ cl => max d (cl.abiBytes .w64)
        | _ => d) n % 8 = 0 from this _ rfl
  induction ss with
  | nil => exact fun _ h => h
  | cons s ss ih =>
    intro d div
    rw [List.foldl_cons]
    cases s with
    | reg => exact ih _ div
    | mem _ cl =>
      apply ih
      apply multiple div
      cases cl with
      | vec w => cases w <;> rfl
      | _ => rfl

variable {m : MSSAProg} {env : Scope} {cs : Classes} {h : Homes} {a : Needs}

theorem Shared.step (i : MSSAInstr) (old : Shared a) : Shared (a.step .x86_64 i) := by
  cases i <;> try exact old
  case fence kind => cases kind <;> exact old
  case unop op _ _ => cases op <;> exact old
  case divConst _ _ _ _ sign _ _ => cases sign <;> exact old

mutual
theorem Shared.tree {env : Scope} {a : Needs} {e : MSSAExpr} (valid : checkScalarExpr m e = true) (old : Shared a) :
    Shared (needsIn .x86_64 env cs h a e) := by
  cases e
  case spawn | join => cases valid
  case trap => exact old
  case tailCall k xs abi =>
    cases k <;> first | exact old | cases valid
  all_goals rw [needsIn]
  case step i n => exact tree (Bool.and_eq_true_iff.mp valid).2 (old.step i)
  case call k xs ds abi n =>
    have next : checkScalarExpr m n = true := by
      cases k <;> first | exact (Bool.and_eq_true_iff.mp valid).2 | cases valid
    exact tree next ⟨old.1,multiple old.2 (slots abi.rets)⟩
  case jp j ps b n =>
    have pair := Bool.and_eq_true_iff.mp valid
    exact tree pair.2 (tree pair.1 old)
  case loop => exact tree valid old
  case branch => exact arms valid old
  case ret xs abi => rw [Needs.ret]; split <;> exact old
  all_goals exact old

theorem Shared.arms {env : Scope} {a : Needs} {es : List MSSAExpr} (valid : checkScalarArms m es = true) (old : Shared a) :
    Shared (armNeeds .x86_64 env cs h a es) := by
  cases es with
  | nil => exact old
  | cons e es =>
    rw [armNeeds]
    have pair := Bool.and_eq_true_iff.mp valid
    exact arms pair.2 (tree pair.1 old)
end

theorem shared {view : ElfView} {fn : MSSAFunc} (ok : checkFlatX86 view m = true)
    (member : fn ∈ m.funcs) : Shared (requirements m fn) := by
  unfold requirements needs
  rw [(checkFlatX86_iff.mp ok).1]
  exact Shared.tree (scalarInside ok member .here) ⟨rfl,rfl⟩

end LambekX86Proof.Flat.Stitch.Spill
