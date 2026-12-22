import LambekX86Proof.ValFlatAnchoredScript

/-! Track a prefix of the current block while the emitter appends more
instructions or flushes at a label. Out.start can trim an ARM32, Thumb
or RISC-V branch, so record the architecture of each instruction in the prefix. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower

namespace Listing

def Intel : NativeInstr → Prop
  | .a32 _ | .t2 _ | .rv _ => False
  | _ => True

def Printed (s : Out) (xs : Code) (bs : List NativeBlock) :=
  ∃ rest tail, bs = s.blocks.toList ++ ⟨s.label,xs ++ rest⟩ :: tail

def Keeps (s t : Out) :=
  ∀ xs : Code, (∀ i ∈ xs, Intel i) → xs <+: s.rev.reverse →
    Printed s xs t.blocks.toList ∨
      t.blocks = s.blocks ∧ t.label = s.label ∧ xs <+: t.rev.reverse

variable {s t u : Out} {xs : Code} {bs : List NativeBlock} {c d : Ctx}

theorem Printed.more (pr : Printed s xs t.blocks.toList)
    (pre : t.blocks.toList <+: bs) : Printed s xs bs := by
  obtain ⟨ys,zs,h⟩ := pr
  obtain ⟨tail,rfl⟩ := pre
  exact ⟨ys,zs ++ tail,by rw [h]; simp⟩

theorem Keeps.extends (run : Keeps s t) : Extends s t := by
  rcases run [] (by simp) (by simp) with ⟨_,_,eq⟩|⟨eq,_⟩
  · exact ⟨_,eq.symm⟩
  exact .same eq

theorem Keeps.trans (a : Keeps s t) (b : Keeps t u) : Keeps s u := by
  intro xs arch pre
  rcases a xs arch pre with pr|⟨blocks,label,mid⟩
  · exact .inl (pr.more b.extends)
  rcases b xs arch mid with pr|⟨eq,h,p⟩
  · unfold Printed at pr
    rw [blocks,label] at pr
    exact .inl pr
  exact .inr ⟨eq.trans blocks,h.trans label,p⟩

theorem Keeps.same (blocks : t.blocks = s.blocks) (label : t.label = s.label)
    (rev : t.rev = s.rev) : Keeps s t :=
  fun _ _ pre => .inr ⟨blocks,label,rev.symm ▸ pre⟩

theorem Keeps.emit (s : Out) (ys : Code) : Keeps s (s.emit ys) := by
  intro xs _ pre
  refine .inr ⟨rfl,rfl,?_⟩
  simp only [Out.emit,List.reverseAux_eq,List.reverse_append,List.reverse_reverse]
  exact List.IsPrefix.trans pre ⟨_,rfl⟩

theorem Keeps.entered (ok : NativeLower.enter c s = .ok (d,t)) : Keeps s t := by
  obtain ⟨_,saves,_,_,_,_,rfl⟩ := enterPoint ok
  exact Keeps.trans (.emit s saves) (.same rfl rfl rfl)

theorem trimmed {i : NativeInstr} {rest : Code} (no : ¬ Intel i)
    (arch : ∀ a ∈ xs, Intel a) (pre : xs <+: (i::rest).reverse) :
    xs <+: rest.reverse := by
  rw [List.reverse_cons] at pre
  have le : xs.length ≤ rest.reverse.length := by
    by_cases h : xs.length ≤ rest.reverse.length
    · exact h
    obtain ⟨tail,eq⟩ := pre
    have := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    have empty := List.eq_nil_of_length_eq_zero (show tail.length = 0 by omega)
    rw [empty,List.append_nil] at eq
    exact (no (arch i (by rw [eq]; simp))).elim
  rw [List.prefix_iff_eq_take,List.take_append_of_le_length le] at pre
  exact List.prefix_iff_eq_take.mpr pre

theorem Keeps.start (s : Out) (l : Nat) : Keeps s (s.start l) := by
  intro xs arch pre
  left
  unfold Printed
  simp only [Out.start,Array.toList_push]
  suffices ∀ rev : Code, xs <+: rev.reverse →
      ∃ rest tail, s.blocks.toList ++ [⟨s.label,rev.reverse⟩] =
        s.blocks.toList ++ ⟨s.label,xs ++ rest⟩ :: tail by
    apply this
    split
    · rename_i _ _ eq
      rw [eq] at pre
      split
      · refine trimmed ?_ arch pre; exact fun h => h
      rw [eq]
      exact pre
    · rename_i _ _ eq
      rw [eq] at pre
      split
      · refine trimmed ?_ arch pre; exact fun h => h
      rw [eq]
      exact pre
    · rename_i _ _ eq
      rw [eq] at pre
      split
      · refine trimmed ?_ arch pre; exact fun h => h
      rw [eq]
      exact pre
    exact pre
  rintro rev ⟨tail,eq⟩
  exact ⟨tail,[],by rw [eq]⟩

theorem Keeps.printed (run : Keeps s t) (done : Committed t bs)
    (arch : ∀ a ∈ xs, Intel a) (pre : xs <+: s.rev.reverse) : Printed s xs bs := by
  rcases done with rfl|⟨l,h⟩
  · rcases run xs arch pre with pr|⟨blocks,label,rest,eq⟩
    · exact pr.more (Committed.prefix (.inl rfl))
    exact ⟨rest,[],by rw [completed,Array.toList_push,blocks,label,eq]⟩
  rcases (run.trans (.start t l)) xs arch pre with pr|⟨blocks,_⟩
  · exact pr.more h
  have le := List.IsPrefix.length_le run.extends
  have eq := congrArg Array.size blocks
  simp only [Out.start,Array.size_push,Array.length_toList] at le eq
  omega

end Listing
end LambekX86Proof.Flat.Stitch
