import LambekX86Proof.ValMachShape
import LambekX86Proof.ValMachProgress

/-! The two name supplies meet exactly at numVals. The verifier's
reservation pass accounts for sibling arms even when selection is
certified to erase them. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekSpec.Verify

variable {p : Prog} {env : Env} {x y : Ctx} {f : Func} {ft : RawFuncTypes}
  {e : Expr} {es : List Expr} {arms : List Arm} {limit : Nat}

theorem rawSize (built : RawFuncTypes.build env f = some ft) : ft.vs.size = f.numVals := by
  unfold RawFuncTypes.build at built
  iterate 3 obtain ⟨_,_,built⟩ := option_bind_some built
  obtain ⟨⟨_,_⟩,_,built⟩ := option_bind_some built
  obtain ⟨_,gd,built⟩ := option_bind_some built
  cases built
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).1

theorem entrySize (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (mem : f ∈ p.funcs) (ctx : ConcInit.EntryCtx env f x)
    (ok : verifyExpr env f x f.body = some y) : y.vs.size = f.numVals := by
  obtain ⟨_,_,get,_,_,_,all⟩ := checked_program verified
  rw [idx] at get
  cases get
  have pick {fs graph} (run : List.mapM (checkFunc env) fs = some graph) (atF : f ∈ fs) :
      ∃ g, checkFunc env f = some g := by
    induction fs generalizing graph with
    | nil => cases atF
    | cons h fs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨g,head,run⟩ := option_bind_some run
      rcases List.mem_cons.mp atF with rfl|tail
      · exact ⟨g,head⟩
      obtain ⟨_,rest,_⟩ := option_bind_some run
      exact ih rest tail
  obtain ⟨_,run⟩ := pick all mem
  obtain ⟨_,_,scope,bind,token⟩ := ctx
  unfold checkFunc at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  rw [scope] at run
  dsimp only [Option.bind_eq_bind,Option.bind_some] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  simp only [bind,token,ok,Option.bind_some] at run
  obtain ⟨_,gd,_⟩ := option_bind_some run
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (guarded gd)).1).1

theorem armEnd {k} (valid : verifyArms env f x es arms = some y)
    (sh : ∀ b ∈ es, ScalarTree b)
    (pick : listGet es k = some e) :
    ∃ start last, verifyExpr env f start e = some last ∧ last.vs.size ≤ y.vs.size ∧
      ∀ types, TypeReplay.CheckedArms env f types x es arms →
        TypeReplay.CheckedExpr env f types start e := by
  induction es generalizing x k arms with
  | nil => cases k <;> cases pick
  | cons b es ih =>
    cases arms with
    | nil => cases valid
    | cons arm arms =>
      rw [verifyArms] at valid
      obtain ⟨l,act,valid⟩ := option_bind_some valid
      obtain ⟨z,body,more⟩ := option_bind_some valid
      have tail : ∀ a ∈ es, ScalarTree a := fun a m => sh a (.tail _ m)
      cases k with
      | zero =>
        cases pick
        have le := (armsSize more (fun a m => (tail a m).grows)).1
        rw [unwindSize] at le
        refine ⟨l,z,body,le,?_⟩
        intro types tr
        cases tr with
        | cons _ run checked _ _ =>
          rw [act] at run
          cases run
          exact checked
      | succ k =>
        obtain ⟨a,t,run,bound,checked⟩ := ih (k := k) more tail pick
        refine ⟨a,t,run,bound,?_⟩
        intro types tr
        cases tr with
        | cons _ start _ verified rest =>
          rw [act] at start
          cases start
          rw [body] at verified
          cases verified
          exact checked types rest

end LambekX86Proof.ValMach
