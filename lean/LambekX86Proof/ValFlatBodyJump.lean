import LambekX86Proof.ValFlatBodySite

/-! A numbered jump site can only use the successful branch of
RegAlloc.transfer. A missing lexical target has valid = false, which is
ruled out by V3 even though the point table has been renumbered. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc

private def ValidPoints (ps : Array Point) := ∀ p ∈ ps.toList, p.valid = true

mutual
private theorem validTree {cs : Classes} {s : LambekSpec.Verify.Table Unit}
    (env : Captures) (rs : List Nat) (locked : Bool) (depth : Nat) (acc : Array Point)
    (start : ValidPoints acc) (tree : RegAlloc.Tree) (checked : V3.scopedTree cs s tree = true) :
    ValidPoints (numberTree env rs locked depth acc tree) := by
  cases tree with
  | node p bs =>
    rw [V3.scopedTree] at checked
    simp only [Bool.and_eq_true] at checked
    rw [numberTree.eq_def]
    refine validArms _ _ _ _ _ _ ?_ _ checked.2
    intro q h
    rw [Array.toList_push] at h
    rcases List.mem_append.mp h with old|here
    · exact start q old
    cases List.mem_singleton.mp here
    exact checked.1.1.1

private theorem validArms {cs : Classes} {s : LambekSpec.Verify.Table Unit}
    (env : Captures) (rs : List Nat) (locked split : Bool) (depth : Nat) (acc : Array Point)
    (start : ValidPoints acc) (bs : List RegAlloc.Tree) (checked : V3.scopedArms cs s bs = true) :
    ValidPoints (numberArms env rs locked split depth acc bs) := by
  cases bs with
  | nil => rw [numberArms]; exact start
  | cons b bs =>
    rw [V3.scopedArms,Bool.and_eq_true] at checked
    rw [numberArms]
    exact validArms _ _ _ _ _ _ (validTree _ _ _ _ _ start b checked.1) bs checked.2
end

variable {view : ElfView} {m : MSSAProg} {fn : MSSAFunc} {pt : Point} {i : Nat}

theorem allocV3 (alloc : checkAlloc m = true) (mem : fn ∈ m.funcs) :
    V3.valid m.arch fn (liveness m.arch fn) (homes fn) = true := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp alloc).2 fn mem
  simp only [V4.valid,Bool.and_eq_true] at checked
  exact checked.1.1.2

theorem allocScope (alloc : checkAlloc m = true) (mem : fn ∈ m.funcs) :
    V3.scopeOK m.arch fn = true := by
  have valid := allocV3 alloc mem
  simp only [V3.valid,Bool.and_eq_true] at valid
  exact valid.1.1.1.1.1.1.1.1.1

theorem pointValid (ok : checkFlatX86 view m = true) (mem : fn ∈ m.funcs)
    (point : (liveness m.arch fn)[i]? = some pt) : pt.valid = true := by
  have scope := allocScope (checkFlatX86_alloc ok) mem
  unfold V3.scopeOK at scope
  dsimp only at scope
  rw [V3.scopedTree] at scope
  have sub := (Bool.and_eq_true_iff.mp scope).2
  have all : ∀ p ∈ liveness m.arch fn, p.valid = true := by
    unfold liveness
    dsimp only
    apply validTree (s := .nil) (cs := fn.classes)
    · intro p h; simp at h
    rw [V3.scopedTree]
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp scope).1,sub⟩
  exact all pt (List.mem_of_getElem? point)

theorem Position.jmp {j xs} (pos : Position m.arch fn (.jmp j xs) i)
    (ok : checkFlatX86 view m = true) (mem : fn ∈ m.funcs)
    (point : (liveness m.arch fn)[i]? = some pt) : pt.uses = xs := by
  obtain ⟨_,env,_,_,hit,_,eq,uses,_,_,_,valid⟩ := pos.point
  cases Option.some.inj (hit.symm.trans point)
  have fine := valid.symm.trans (pointValid ok mem point)
  rw [analyze.eq_def] at eq
  cases eq
  cases h : env.joins.get j <;> rw [h] at fine uses
  · contradiction
  exact uses

theorem Position.contLoop {xs} (pos : Position m.arch fn (.contLoop xs) i)
    (ok : checkFlatX86 view m = true) (mem : fn ∈ m.funcs)
    (point : (liveness m.arch fn)[i]? = some pt) : pt.uses = xs := by
  obtain ⟨_,env,_,_,hit,_,eq,uses,_,_,_,valid⟩ := pos.point
  cases Option.some.inj (hit.symm.trans point)
  have fine := valid.symm.trans (pointValid ok mem point)
  rw [analyze.eq_def] at eq
  cases eq
  cases h : env.back <;> rw [h] at fine uses
  · contradiction
  exact uses

end LambekX86Proof.Flat.Stitch
