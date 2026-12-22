import LambekX86Proof.ValFlatAnchoredScript
import LambekX86Proof.ValFlatTemplatesCtrlSave

/-! The submitted shrink-wrap certificate forces every save to be a
callee-saved GPR, and every live path to save a register at most once. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc RuntimeWP Ctrl

namespace Shrink

variable {m : MSSAProg} {fn : MSSAFunc} {pt : Point} {i : Nat}

theorem unique {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  suffices ∀ n : Nat, ∀ ys : List α, ys.length ≤ n → ys.eraseDups.Nodup from
    this _ xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro ys le
    cases ys with
    | nil => exact List.nodup_nil
    | cons => simp at le
  | succ n ih =>
    intro ys le
    cases ys with
    | nil => exact List.nodup_nil
    | cons a ys =>
      rw [List.eraseDups_cons,List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups],ih _ ?_⟩
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_succ_le_succ le)

theorem wrote (fn : MSSAFunc) (pt : Point) :
    Callees (writes (targetABI .x86_64 fn.cc) fn.classes (homes fn) pt) := by
  have eq : ∃ regs : List NativeReg, writes (targetABI .x86_64 fn.cc) fn.classes (homes fn) pt =
      ((if pt.cross then [] else []) ++
        regs.filter (targetABI .x86_64 fn.cc).calleeSaved.contains).eraseDups := by
    refine ⟨_,rfl⟩
  obtain ⟨regs,eq⟩ := eq
  simp only [ite_self,List.nil_append] at eq
  rw [eq]
  intro x h
  have mem := List.contains_iff_mem.mp (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
  change x ∈ ([.x86Gpr .rbx,.x86Gpr .rbp,.x86Gpr .r12,.x86Gpr .r13,
    .x86Gpr .r14,.x86Gpr .r15] : List NativeReg) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl,by unfold CalleeSaved; decide⟩

theorem atSite (ok : verifySW m = true) (arch : m.arch = .x86_64)
    (member : fn ∈ m.funcs) (site : Nat) :
    Callees ((fn.shrinkWrap.saves.lookup site).getD []) := by
  have valid := List.all_eq_true.mp ok fn member
  rw [SW.valid,arch] at valid
  simp only [Bool.and_eq_true] at valid
  intro x h
  cases eq : fn.shrinkWrap.saves.lookup site with
  | none => rw [eq] at h; contradiction
  | some xs =>
    rw [eq] at h
    obtain ⟨_,_,parts,_⟩ := List.lookup_eq_some_iff.mp eq
    have mem : (site,xs) ∈ fn.shrinkWrap.saves := by rw [parts]; simp
    have check := List.all_eq_true.mp valid.1.1.2 _ mem
    have saved := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 x h
    obtain ⟨p,_,hit⟩ := List.any_eq_true.mp saved
    exact wrote fn p x (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hit).2)

theorem once (ok : verifySW m = true) (member : fn ∈ m.funcs)
    (point : pt ∈ liveness m.arch fn) : (SW.savedAt fn.shrinkWrap pt).Nodup := by
  have valid := List.all_eq_true.mp ok fn member
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 _ point
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
  exact eq ▸ unique (SW.savedAt fn.shrinkWrap pt)

mutual
private theorem treePrefix (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat)
    (acc : Array Point) (tree : RegAlloc.Tree) :
    acc.toList <+: (numberTree env rs locked depth acc tree).toList := by
  cases tree with
  | node p cs =>
    rw [numberTree.eq_def]
    apply List.IsPrefix.trans _ (armsPrefix ..)
    simp only [Array.toList_push]
    exact ⟨_,rfl⟩

private theorem armsPrefix (env : Captures) (rs : List Nat) (locked split : Bool)
    (depth : Nat) (acc : Array Point) (cs : List RegAlloc.Tree) :
    acc.toList <+: (numberArms env rs locked split depth acc cs).toList := by
  cases cs with
  | nil => rw [numberArms]; exact ⟨[],by simp⟩
  | cons b bs =>
    rw [numberArms]
    exact List.IsPrefix.trans (treePrefix ..) (armsPrefix ..)
end

def binder (arch : ArchId) (f : MSSAFunc) : Point :=
  let ds := f.params.map Prod.fst
  { defs := ds, liveOut := (analyze (envFor arch f) f.body).input,
    prefs := hints ds f.abi.args, regions := [0] }

theorem binder_mem (arch : ArchId) (f : MSSAFunc) : binder arch f ∈ liveness arch f := by
  unfold liveness
  dsimp only
  rw [numberTree.eq_def]
  refine List.IsPrefix.mem ?_ (armsPrefix ..)
  exact List.mem_singleton_self _

theorem initial (ok : verifySW m = true) (member : fn ∈ m.funcs) :
    ((fn.shrinkWrap.saves.lookup 0).getD []).Nodup := by
  simpa only [SW.savedAt,binder,List.reverse_singleton,List.flatMap_cons,
    List.flatMap_nil,List.append_nil] using once ok member (binder_mem m.arch fn)

end Shrink
end LambekX86Proof.Flat.Stitch
