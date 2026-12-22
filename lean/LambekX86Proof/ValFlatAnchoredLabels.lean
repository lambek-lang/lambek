import LambekX86Proof.ValFlatAnchoredSupply
import LambekX86Proof.ValFlatTemplatesCtrlLabels

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow

def Final (n : Nat) (i : NativeInstr) :=
  (match i with | .a32 (.symBranch false (.label _)) | .t2 (.symBranch false (.label _)) | .rv (.symJal .x0 (.label _)) => False | _ => True) ∧ ∀ f k, localJump f i = some k → k < n

def Ends (n : Nat) (xs : Code) :=
  ∃ pre i, xs = pre ++ [i] ∧ Final n i

def Sealed (s : Out) := ∀ b ∈ s.blocks.toList, Ends s.fresh b.code
def Complete (s : Out) := Sealed s ∧ Ends s.fresh s.rev.reverse

structure Known (s : Out) (env : Scope) : Prop where
  joins : ∀ j k ps, env.joins.get j = some (k,ps) → k < s.fresh
  back : ∀ k ps, env.back = some (k,ps) → k < s.fresh

variable {s t : Out} {c d : Ctx} {env : Scope} {n k : Nat} {xs ys : Code} {i : NativeInstr}

theorem Ends.prefixOf (last : Ends n xs) (ys : Code) : Ends n (ys ++ xs) := by
  obtain ⟨pre,i,rfl,good⟩ := last
  exact ⟨ys ++ pre,i,(List.append_assoc ..).symm,good⟩

theorem Ends.more (last : Ends n xs) (le : n ≤ k) : Ends k xs := by
  obtain ⟨pre,i,rfl,intel,bound⟩ := last
  exact ⟨pre,i,rfl,intel,fun f l hit => Nat.lt_of_lt_of_le (bound f l hit) le⟩

theorem Ends.jump (arch : c.arch = .x86_64) (lt : k < n) :
    Ends n [jumpTo c k] := by
  rw [jumpTo,arch]
  refine ⟨[],_,rfl,trivial,?_⟩
  intro f j hit
  change (if c.f.id == f then some k else none) = some j at hit
  split at hit <;> first | contradiction | cases hit; exact lt

theorem Ends.ret (n) : Ends n (retCode .x86_64) :=
  ⟨[],_,rfl,trivial,fun _ _ h => nomatch h⟩

theorem Ends.trap (n) : Ends n (NativeLower.trap .x86_64) :=
  ⟨[],_,rfl,trivial,fun _ _ h => nomatch h⟩

theorem Ends.tail {target : MCallTarget} (n) (arch : c.arch = .x86_64)
    (internal : ∀ id, target ≠ .extern id)
    (ok : callCode c target true = .ok xs) : Ends n xs := by
  unfold callCode at ok
  rw [arch] at ok
  cases target with
  | extern id => exact (internal id rfl).elim
  | _ => cases ok; exact ⟨[],_,rfl,trivial,fun _ _ h => nomatch h⟩

theorem Sealed.mono (old : Sealed s) (blocks : t.blocks = s.blocks)
    (le : s.fresh ≤ t.fresh) : Sealed t := by
  intro b mem
  rw [blocks] at mem
  exact (old _ mem).more le

theorem Sealed.emit (old : Sealed s) (xs : Code) : Sealed (s.emit xs) := old

theorem Sealed.finish (old : Sealed s) (last : Ends s.fresh xs) : Complete (s.emit xs) := by
  refine ⟨old,?_⟩
  simp only [Out.emit,List.reverseAux_eq,List.reverse_append,List.reverse_reverse]
  exact last.prefixOf _

theorem Complete.start (done : Complete s) (l : Nat) : Sealed (s.start l) := by
  obtain ⟨pre,i,last,intel,bound⟩ := done.2
  have eq := congrArg List.reverse last
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_singleton,
    List.singleton_append] at eq
  have exactBlock : (s.start l).blocks = s.blocks.push ⟨s.label,s.rev.reverse⟩ := by
    simp only [Out.start,eq]
    split <;> first | rfl | rename_i he; cases he; exact False.elim intel
  intro b mem
  rw [exactBlock,Array.toList_push] at mem
  rcases List.mem_append.mp mem with old|here
  · exact done.1 _ old
  cases List.mem_singleton.mp here
  exact done.2

theorem Known.mono (old : Known s env) (le : s.fresh ≤ t.fresh) : Known t env :=
  ⟨fun j k ps hit => Nat.lt_of_lt_of_le (old.joins j k ps hit) le,
    fun k ps hit => Nat.lt_of_lt_of_le (old.back k ps hit) le⟩

theorem Known.jump (old : Known s env) (j ps) :
    Known {s with fresh := s.fresh+1} {env with joins := env.joins.put j (s.fresh,ps)} := by
  refine ⟨?_,fun k ps hit => Nat.lt_succ_of_lt (old.back _ _ hit)⟩
  intro a k args hit
  change (env.joins.put j (s.fresh,ps)).get a = some (k,args) at hit
  by_cases eq : a = j
  · rw [eq,LambekSpec.Verify.Table.get_put_same] at hit
    cases hit; exact Nat.lt_succ_self _
  rw [LambekSpec.Verify.Table.get_put_ne _ _ eq] at hit
  exact Nat.lt_succ_of_lt (old.joins _ _ _ hit)

theorem Complete.targets (done : Complete t) (supply : Supply t [])
    {f i j x} (mem : NativeBlock.mk i [x] ∈ completed t) (hit : localJump f x = some j) :
    j ∈ (completed t).map NativeBlock.id := by
  apply supply.complete.mem_iff.mpr
  apply List.mem_range.mpr
  have last : Ends t.fresh [x] := by
    simp only [completed,Array.toList_push,List.mem_append,List.mem_singleton] at mem
    rcases mem with a|eq
    · exact done.1 _ a
    have := congrArg NativeBlock.code eq
    change [x] = t.rev.reverse at this
    rw [this]; exact done.2
  obtain ⟨pre,z,eq,_,bound⟩ := last
  cases pre with
  | nil => cases eq; exact bound _ _ hit
  | cons => simp at eq

end LambekX86Proof.Flat.Stitch.Listing
