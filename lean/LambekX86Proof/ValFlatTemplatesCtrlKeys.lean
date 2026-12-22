import LambekX86Proof.ValFlatTemplatesCtrlLink

namespace LambekX86Proof.Flat
open LambekBackend hiding Flags
open LambekSpec hiding Instr
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP
open Alu

namespace Ctrl
variable {c : Context} {t u : FileRegs} {f : Flags} {v : V} {Q : Post}
  {i j n dest : Nat} {a : IntRegs} {r : X86Reg}

namespace Link

private def Earlier (s : Acc) (pos : Nat) :=
  (s.2.2.map Prod.fst).Nodup ∧ ∀ x ∈ s.2.2.map Prod.fst, x < pos

private theorem scanSites {s z : Acc} {fn : FlatFunc} {ss : List FlatSite} {pos data}
    (mem : fn ∈ c.layout.funcs) (incl : ss ⊆ fn.sites)
    (check : checkSites c.view c.layout fn pos data ss = true)
    (before : Earlier s pos) (run : forIn ss s (step c.view fn) = some z) :
    Earlier z fn.stop := by
  induction ss generalizing s pos data with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    simp [checkSites] at check
    exact check ▸ before
  | cons x ss ih =>
    obtain ⟨_,_,_,decode⟩ := checkFlatX86_site c.valid c.placed mem (incl (.head _))
    have nonzero : x.len ≠ 0 := by
      intro zero
      rw [zero,List.take_zero] at decode
      contradiction
    simp only [checkSites,Bool.and_eq_true,beq_iff_eq] at check
    have eq := check.1.1.1
    rw [List.forIn_cons] at run
    have advance : ∃ y, step c.view fn x s = some (.yield y) ∧ Earlier y (pos+x.len) := by
      unfold step
      split
      · rename_i k ts matchOp
        cases data : tableBytes c.view fn (align s.1 4) ts with
        | none =>
          simp only [step,matchOp,data,bind,Option.bind_none] at run
          contradiction
        | some words =>
          simp only [data,bind,Option.bind_some,pure]
          refine ⟨_,rfl,?_⟩
          simp only [Earlier,List.map_cons,List.nodup_cons]
          refine ⟨⟨fun h => ?_,before.1⟩,?_⟩
          · have := before.2 _ h; omega
          intro off h
          rcases List.mem_cons.mp h with rfl | later
          · omega
          have := before.2 _ later
          omega
      · exact ⟨s,rfl,before.1,fun x mem => Nat.lt_of_lt_of_le (before.2 x mem) (Nat.le_add_right ..)⟩
    obtain ⟨y,hit,early⟩ := advance
    simp only [hit,bind,Option.bind_some] at run
    exact ih (fun _ h => incl (.tail _ h)) check.2 early run

private theorem scanFuncs {s z : Acc} {text start fs gs}
    (placed : Placed c.view text start fs gs) (incl : gs ⊆ c.layout.funcs)
    (before : Earlier s start) (run : forIn gs s (scan c.view) = some z) :
    (z.2.2.map Prod.fst).Nodup := by
  induction placed generalizing s with
  | done =>
    rw [List.forIn_nil] at run
    cases run
    exact before.1
  | @next off f fs g gs layout _ ih =>
    have eq : g.start = off := by
      unfold layoutFunc at layout
      simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at layout
      obtain ⟨_,_,_,_,_,_,rfl⟩ := layout
      rfl
    have member := incl (.head _)
    have check := (Bool.and_eq_true_iff.mp
      ((checkFlatX86_checked c.valid c.placed).2.2 g member)).2
    rw [List.forIn_cons] at run
    cases hit : forIn g.sites s (step c.view g) with
    | none => simp [scan,hit] at run
    | some y =>
      simp only [scan,hit,bind,pure,Option.bind_some] at run
      exact ih (fun _ h => incl (.tail _ h))
        (scanSites member (List.Subset.refl _) check (eq.symm ▸ before) hit) run

/-- Site lengths are positive, so each table key is fresh even across functions. -/
theorem unique_keys (c : Context) : (c.layout.tables.map Prod.fst).Nodup := by
  obtain ⟨_,_,placed,_⟩ := flatLayout_placed c.placed
  have run := (checkFlatX86_data c.valid c.placed).2.1
  let limit := (c.view.roRange.map fun r => r.2.2.length).getD 0
  change (do
    let data ← staticBytes c.layout.heap c.layout.roAddr limit c.prog.statics
    let out ← forIn c.layout.funcs (c.layout.roAddr+data.length,data.reverse,[]) (scan c.view)
    pure (out.2.2,out.2.1.reverse)) = some (c.layout.tables,c.layout.roBytes) at run
  simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨_,_,_,scanOk,keys,_⟩ := run
  rw [← keys]
  exact scanFuncs placed (List.Subset.refl _) (by simp [Earlier]) scanOk

end Link
end Ctrl
end LambekX86Proof.Flat
