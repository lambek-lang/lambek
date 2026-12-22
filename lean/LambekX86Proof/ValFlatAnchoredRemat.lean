import LambekX86Proof.ValFlatAnchoredBinders
import LambekX86Proof.ValFlatAnchoredSave

namespace LambekX86Proof.Flat.Stitch.Defs
open LambekBackend RegAlloc LambekSpec

variable {view : ElfView} {m : MSSAProg} {f : MSSAFunc}
  {c : RegAlloc.Env} {i : MSSAInstr} {n : MSSAExpr} {s t : MSSACore}
  {x : MVReg} {q : RematRecipe} {log : List UInt64}

theorem Bound.impossible {xs : List Nat} (ok : Bound f xs []) (mem : x ∈ xs)
    (home : (homes f)[x]?.join = some (.remat q)) : False :=
  List.not_mem_nil (ok.remat x mem q home)

theorem replay (atDef : i.recipe = some (x,q)) (imm : immutableRemat q = true)
    (step : stepMSSAInstr (machine m) s i = some (t,log)) : recipe t q = t.word x := by
  unfold MSSAInstr.recipe at atDef
  split at atDef <;> cases atDef <;> try contradiction
  · cases step
    simp [recipe,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,mssaBits]
  · rename_i id
    cases get : s.heap.codeAddrs.lookup id with
    | none => rw [stepMSSAInstr,get] at step; contradiction
    | some a =>
      rw [stepMSSAInstr,get] at step
      cases step
      simp [recipe,MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,get,mssaBits]
  · rename_i id off
    cases get : evalAddr s (.ripStatic id off) with
    | none => rw [stepMSSAInstr,get] at step; contradiction
    | some a =>
      rw [stepMSSAInstr,get] at step
      cases step
      rw [recipe]
      change evalAddr s (.ripStatic id off) = _
      rw [get]
      simp [MSSACore.word,MSSACore.put,SortedMap.find?_insert_same,mssaBits]

theorem rematerialized (ok : checkFlatX86 view m = true) (member : f ∈ m.funcs)
    (scope : Scope f c (.step i n)) (mem : x ∈ i.defs)
    (step : stepMSSAInstr (machine m) s i = some (t,log))
    (home : (homes f)[x]?.join = some (.remat q)) : recipe t q = t.word x := by
  have found := (stepped scope).1.remat x mem q home
  exact replay (by simpa using found) (scalarHome ok member home) step

end LambekX86Proof.Flat.Stitch.Defs
