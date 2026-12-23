import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachUnpack

/-! Replay unit pack elimination using the actual verified payload
and the post-state types of the erased witnesses. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {r : RawState} {x y : Verify.Ctx} {c : Ctx} {xs ds : List Nat}
variable {p : Prog} {types : RawProgTypes} {s : MSSAState} {env : Verify.Env}
  {a : MSSAMachine} {f : Func} {e : Expr} {u last : Cursor}

variable {low : Nat}

theorem Current.openPack {k ps pv q tok zs cs}
    (h : Current p types a r s c x low u.tmp) (idx : Verify.index p = some env)
    (closed : p.hasExtern = false) (trace : Traced env f c x r.expr)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.openPack k ps pv q xs tok ds zs cs)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some last) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some last ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  obtain ⟨_,step,safe⟩ := h.safe.step closed h.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  obtain ⟨_,arm,_,get,arms,slots,proofs,input,zero⟩ := openTypes mem
  have legal := (Verify.Static.pack_valid idx (h.safe.packs idx) get).2 arm (by rw [arms]; exact .head _)
  have childTrace : Traced env f c x' e := by
    obtain ⟨ft,ty,tr⟩ := trace
    rw [pc] at tr
    obtain ⟨_,checked,_,child⟩ := tr.step_inv
    rw [act] at checked
    cases checked
    exact ⟨ft,ty,child⟩
  have live : ∀ j ∈ xs, j < x.vs.size ∧ c.runtime j = true := by
    intro j mem
    obtain ⟨_,hit,nz⟩ := input j mem
    exact ⟨valBound hit,by simp [Ctx.runtime,trace.values hit,nz]⟩
  have hidden : ∀ j ∈ zs, c.runtime j = false := by
    intro j mem
    obtain ⟨_,hit,z⟩ := zero legal j mem
    simp [Ctx.runtime,childTrace.values hit,z]
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨_,_⟩,select,next⟩ := option_bind_some chk
  cases select
  have go := step
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨out,run,result⟩ := option_bind_some go
  cases result
  obtain ⟨_,words⟩ := h.words
  have batch := Batch.unpack slots proofs words h.aliases live hidden run
  obtain ⟨_,_,bind⟩ := option_bind_some run
  obtain ⟨_,_,outEq⟩ := option_bind_some bind
  cases outEq
  refine ⟨_,_,_,rfl,(batch.current h (e := e) (Nat.le_trans (grows tail) bound) safe).descend 0,⟨h.raw,step,h.mmio,List.prefix_refl _⟩,
    Nat.le_succ _,tail,next,?_,fun _ _ loc => loc.step batch.same
      (choice := {}) ⟨h.raw,step,h.mmio,List.prefix_refl _⟩ pc rfl rfl⟩
  exact Flow.instr pc rfl rfl act (batch.cap.child 0) rfl rfl rfl rfl
    (proofs.ctrl.trans slots.ctrl) ((childTag _ _).trans batch.tag)

end LambekX86Proof.ValMach
