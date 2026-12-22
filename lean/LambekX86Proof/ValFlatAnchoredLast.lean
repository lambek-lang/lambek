import LambekX86Proof.ValFlatAnchoredLabels

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow

variable {c : Ctx} {n l m : Nat} {xs : Code} {labels : List Nat} {q : MachCond}

private theorem pair (arch : c.arch = .x86_64) (lt : l < n) (i : NativeInstr) :
    Ends n [i,jumpTo c l] := (Ends.jump arch lt).prefixOf [i]

private theorem triple (arch : c.arch = .x86_64) (lt : l < n) (i j : NativeInstr) :
    Ends n [i,j,jumpTo c l] := (Ends.jump arch lt).prefixOf [i,j]

theorem Ends.switch {x last}
    (arch : c.arch = .x86_64) (all : ∀ i ∈ l::labels, i < n)
    (ok : dispatch c (.switch x last) (l::labels) = .ok xs) : Ends n xs := by
  simp only [dispatch] at ok
  obtain ⟨r,_,ok⟩ := bindResult ok
  split at ok <;> try contradiction
  rename_i d hd
  split at ok
  · split at ok <;> try contradiction
    all_goals
      obtain ⟨table,t,ok⟩ := bindResult ok
      obtain ⟨_,_,eq⟩ := bindResult ok
      cases Except.ok.inj eq
      cases t
      apply Ends.prefixOf
      exact ⟨[],_,rfl,trivial,fun _ _ h => nomatch h⟩
  obtain ⟨_,_,eq⟩ := bindResult ok
  cases Except.ok.inj eq
  exact (Ends.jump arch (all d (List.mem_of_getElem? hd))).prefixOf _

theorem Ends.dispatch (arch : c.arch = .x86_64) (all : ∀ i ∈ labels, i < n)
    (ok : NativeLower.dispatch c q labels = .ok xs) : Ends n xs := by
  cases labels with
  | nil => contradiction
  | cons l labels =>
    have left := all l (.head _)
    cases q with
    | always =>
      simp only [NativeLower.dispatch] at ok
      cases ok
      exact Ends.jump arch left
    | switch => exact Ends.switch arch all ok
    | _ =>
      cases labels with
      | nil => contradiction
      | cons m tail =>
        have right := all m (.tail _ (.head _))
        simp only [NativeLower.dispatch] at ok
        repeat' first
          | contradiction
          | obtain ⟨_,_,ok⟩ := bindResult ok
          | split at ok
        all_goals
          cases Except.ok.inj ok
          repeat' first
            | exact Ends.jump arch right
            | exact Ends.jump arch left
            | exact pair arch left _
            | exact triple arch left _ _
            | apply Ends.prefixOf

end LambekX86Proof.Flat.Stitch.Listing
