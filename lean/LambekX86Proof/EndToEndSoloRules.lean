import LambekSpec.Passes.AlgOpt

namespace LambekX86Proof.Sequential.Algebra
open LambekSpec LambekSpec.Passes AlgOpt

def Code (xs : List Instr) :=
  ∀ i ∈ xs, Prog.detects .atomics (.step i (.trap 0)) = false
theorem nil : Code [] := fun _ h => nomatch h
theorem push {i xs} (h : Prog.detects .atomics (.step i (.trap 0)) = false) (t : Code xs) : Code (i::xs) := by
  intro v m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  exact t _ m

def Valid : Edit → Prop
  | .code xs => Code xs
  | .wire _ => True

def Good (x : Option Edit) := ∀ e, x = some e → Valid e

theorem absent : Good none := fun _ h => nomatch h
theorem emit {e} (h : Valid e) : Good (some e) := by
  intro _ eq; cases eq; exact h

theorem alt {x y} (a : Good x) (b : Good y) : Good (x <|> y) := by
  cases x with
  | none => exact b
  | some => exact a

private theorem bindSafe {α} {x : Option α} {f : α → Option Edit}
    (h : ∀ a, Good (f a)) : Good (x >>= f) := by
  cases x with
  | none => exact absent
  | some a => exact h a

private theorem guarded {b : Prop} [Decidable b] {x : Option Edit}
    (h : Good x) : Good (guard b >>= fun _ => x) := bindSafe (fun _ => h)

theorem either {b : Prop} [Decidable b] {x y : Option Edit}
    (a : Good x) (c : Good y) : Good (if b then x else y) := by
  by_cases h : b
  · rw [ite_eq_left h]; exact a
  rw [ite_eq_right h]; exact c

private theorem wire (a) : Good (some (.wire a)) := emit True.intro

private theorem lit {w v d} : Valid (.code [literal w v d]) := push rfl nil
private theorem binary {o a b d} : Valid (.code [alu o a b d]) := push rfl nil

private theorem reduced {base d w a k o} : Valid (strength base d w a k o) :=
  push rfl binary

private theorem power {ww base d a k rem} : Valid (signedPower ww base d a k rem) := by
  cases rem <;> (iterate 6 refine push rfl ?_)
  · exact binary
  · exact push rfl (push rfl binary)

-- A cached quotient yields a multiply/subtract pair. Both misses share
-- the same guarded power-of-two lowering.
private theorem division {s : Facts} {ww ft base d a b r sign} :
    Good (s.division ww ft base d a b r sign) := by
  unfold Facts.division
  apply either
  case' a =>
    split
    · exact emit (push rfl (push rfl binary))
  all_goals
    apply guarded
    apply bindSafe; intro
    apply bindSafe; intro
    apply guarded
    apply either
    · exact either (wire _) (guarded (emit lit))
    apply either (emit power)
    apply emit
    split <;> exact reduced

private theorem fuse {s : Facts} {base d a b w o} : Good (s.fuse base d a b w o) := by
  unfold Facts.fuse
  apply bindSafe
  rintro ⟨x,_,k⟩
  apply guarded
  apply either (wire _)
  apply emit
  split <;> exact reduced

private theorem right {s : Facts} {ft base d a b w o} : Good (s.right ft base d a b w o) := by
  unfold Facts.right
  apply guarded
  apply bindSafe; intro n
  have constant (v) : Good (if s.free a then some (.code [literal w v d]) else none) :=
    either (emit lit) absent
  cases o with
  | add | sub => exact either (wire _) fuse
  | mul =>
    apply either (constant _)
    apply either (wire _)
    apply bindSafe; intro k
    exact guarded (emit reduced)
  | and | or => exact either (constant _) (guarded (wire _))
  | xor | shl | shr | sar | ror | rol => exact guarded (wire _)
  | lt | le => exact guarded (constant _)
  | _ => exact absent

private theorem aluRule (s : Facts) (ww ft base d w o a b) :
    Good (s.rule ww ft base d w (.alu o) [a,b]) := by
  unfold Facts.rule
  apply either
  case c => exact either (emit lit) (alt right (either right absent))
  cases o with
  | and | or => exact wire _
  | eq | le | sle | sub | xor | lt | slt => exact guarded (emit lit)
  | _ => exact either (emit lit) (alt right (either right absent))

theorem rule (s : Facts) (ww ft base d w op rs) : Good (s.rule ww ft base d w op rs) := by
  unfold Facts.rule
  split
  · exact guarded (wire _)
  · exact guarded (wire _)
  · exact bindSafe (fun _ => wire _)
  · rename_i o a b; exact aluRule s ww ft base d w o a b
  · apply guarded
    apply either (wire _)
    apply bindSafe; intro
    exact either (guarded (wire _)) (guarded (wire _))
  · exact division
  · exact absent

end LambekX86Proof.Sequential.Algebra
