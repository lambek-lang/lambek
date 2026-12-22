import LambekX86Proof.ValMachPrefix

/-! Binding a runtime SSA name. The source slot may be a word or a
pointer. Its register projection supplies the equation for the target. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {x y : Verify.Ctx} {r : RawState} {s : MSSAState} {c : Ctx} {d : VReg} {e : Expr}
  {val : RawVal} {w : UInt64} {v : Values} {p : Prog} {types : RawProgTypes} {a : MSSAMachine}

theorem WordEnv.put (h : WordEnv r v) (bits : mssaBits r.heap val = some w) (d) :
    ∃ u, WordEnv (RawMachine.put r d val) u := by
  refine ⟨fun i => if i = d then w else v i,?_⟩
  intro i b hit
  change (r.regs.insert d val).find? i = some b at hit
  by_cases eq : i = d
  · subst i
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    exact .inl (by simpa only [RawMachine.put,↓reduceIte] using bits)
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  simpa only [RawMachine.put,eq,↓reduceIte] using h i b hit

theorem Scoped.put (fresh : d = x.vs.size) (le : d < y.vs.size)
    (out : Scoped (RawMachine.put r d val) y v) :
    Scoped r x v ∧ (mssaBits r.heap val = some (v d) ∨ val = .zeroSlot) := by
  refine ⟨?_,out _ le _ (SortedMap.find?_insert_same ..)⟩
  intro i lt b hit
  have ne : i ≠ d := by rw [fresh]; exact Nat.ne_of_lt lt
  apply out i (Nat.lt_trans (by rw [fresh]; exact lt) le)
  change (r.regs.insert d val).find? i = some b
  rw [SortedMap.find?_insert_ne _ _ ne,hit]

structure LocalOp (a : MSSAMachine) (s : MSSAState) (c : Ctx) (r : RawState)
    (v : Values) (i : MSSAInstr) : Prop where
  track : Tracks c v r → Facts c v → Tracks (c.add i) v r
  obligation : ∀ num, Obligation (model a v) v (Within s) c (finish (shadow s r num) c) i
    (finish (shadow s r num) (c.add i))

theorem Arithmetic.localOp {i} (h : Arithmetic v i) : LocalOp a s c r v i :=
  ⟨(fun tr facts => tr.regular facts h.equation h.regular (h.nostack a s)),fun _ => h.obligation⟩

end LambekX86Proof.ValMach
