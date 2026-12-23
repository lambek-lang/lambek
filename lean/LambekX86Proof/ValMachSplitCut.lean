import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachCut

/-! Synchronize both definitions from splitCut with a single raw step. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor} {d : VReg}
  {op : MemOp} {a : MSSAMachine} {f : Func} {e : Expr}

variable {low : Nat}

theorem Current.splitCut {j b m i n}
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (trace : Traced env f c x r.expr)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.splitCut j b m i n)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have placement : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  obtain ⟨_,_,_,_,_,_,head,last,_⟩ := splitTypes mem
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  obtain ⟨k,read,run⟩ := option_bind_some run
  obtain ⟨w,len,run⟩ := option_bind_some run
  cases run
  cases result
  cases select
  obtain ⟨_,_,_,typed⟩ := h.safe.typed h.raw h.table
  have childTrace : Traced env f c x' e := by
    obtain ⟨ft,ty,tr⟩ := trace
    rw [pc] at tr
    obtain ⟨_,checked,_,child⟩ := tr.step_inv
    rw [act] at checked
    cases checked
    exact ⟨ft,ty,child⟩
  let out := RawMachine.put (RawMachine.put r j (.word k)) b (RawMachine.num (w.toNat-k.toNat))
  let ctx := (c.identity i j).add (.alu .sub .u64 (c.reg n) (c.reg i) b)
  have both : Batch x c r x' ctx out := Batch.cut mem childTrace read len (typed.cut pc read len)
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  refine ⟨_,_,_,rfl,(both.current h (e := e) (Nat.le_trans (grows tail) bound) safe).descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step both.same adv pc rfl rfl⟩
  refine Flow.instr (u := {out with expr := e}) pc rfl rfl act ?_ rfl rfl rfl rfl
    (last.control.trans head.control) ((childTag _ _).trans both.tag)
  rcases ValMach.child ctx 0 with same|same <;> rw [same] <;> exact {both.cap with}

end LambekX86Proof.ValMach
