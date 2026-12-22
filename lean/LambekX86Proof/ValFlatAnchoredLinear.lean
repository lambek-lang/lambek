import LambekX86Proof.ValFlatAnchoredStraight
import LambekX86Proof.ValFlatAnchoredScalar

/-! The forwarding pass leaves straight-line x86 lowering unchanged. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower RegAlloc

def regular : NativeInstr → Bool
  | .x (.jmp ..) | .x (.jcc ..) | .x (.jmpTable ..) | .x (.enterFrame ..)
  | .x (.pushReg .rbp) => false
  | .x _ | .xv _ | .xFeatLoad _ | .dep .. | .align16 => true
  | _ => false

def Linear (xs : Code) := xs.all regular = true

variable {xs ys : Code} {i : NativeInstr} {c : Ctx} {pt : Point} {x : Nat}
  {out : Bool} {r : NativeReg} {d a : X86Reg} {w : LambekSpec.SimdWidth}

theorem plain (ok : regular i = true) : Plain i := by
  cases i <;> try contradiction
  case x op =>
    cases op <;> try contradiction
    all_goals exact ⟨trivial,fun _ _ _ => rfl,fun _ => rfl,fun h => h.elim⟩
  all_goals exact ⟨trivial,fun _ _ _ => rfl,fun _ => rfl,fun h => h.elim⟩

theorem Linear.straight (h : Linear xs) : Straight xs :=
  fun _ m => plain (List.all_eq_true.mp h _ m)

theorem Linear.append (l : Linear xs) (r : Linear ys) : Linear (xs ++ ys) :=
  by simp only [Linear,List.all_append,Bool.and_eq_true] <;> exact ⟨l,r⟩

theorem Linear.ite {p : Prop} [Decidable p] (l : Linear xs) (r : Linear ys) :
    Linear (if p then xs else ys) := by split <;> assumption

theorem Linear.concat {α : Type} {ds : List α} {fn : α → NativeLower.Result Code}
    (h : ∀ d ∈ ds, ∀ zs, fn d = .ok zs → Linear zs)
    (ok : NativeLower.concat ds fn = .ok xs) : Linear xs := by
  obtain ⟨bs,done,last⟩ := bindResult ok
  clear ok
  cases last
  induction ds generalizing bs with
  | nil => cases done; rfl
  | cons d ds ih =>
    rw [List.mapM_cons] at done
    obtain ⟨zs,first,rest⟩ := bindResult done
    obtain ⟨ts,tail,last⟩ := bindResult rest
    cases last
    exact (h d (.head _) _ first).append (ih (fun u m => h u (.tail _ m)) _ tail)

theorem regX (asgn : Hint.Assignments c pt) (eq : c.reg x out = .ok r) :
    ∃ z, r = .x86Gpr z := by
  rw [Ctx.reg] at eq
  split at eq
  · cases eq
    obtain ⟨z,h,_⟩ := asgn.physical _ _ (by assumption)
    exact ⟨z,h⟩
  split at eq <;> try contradiction
  rename_i _ hit
  cases eq
  have good : Hint.Allowed r := by
    cases out
    · exact (asgn.inputs.assigned _ _ (lookupMember hit)).2.2.1
    exact (asgn.outputs.assigned _ _ (lookupMember hit)).2.2.1
  obtain ⟨z,h,_⟩ := good
  exact ⟨z,h⟩

theorem Linear.mov (ok : NativeLower.mov (.x86Gpr d) (.x86Gpr a) w = .ok xs) :
    Linear xs := by
  rw [NativeLower.mov] at ok
  split at ok <;> cases ok <;> rfl

theorem Linear.literal (z : X86Reg) (v : Nat) (w : LambekSpec.SimdWidth) :
    Linear (NativeLower.literal (.x86Gpr z) v w) := by
  rw [NativeLower.literal]
  repeat' first | rfl | split

end LambekX86Proof.Flat.Stitch.Listing
