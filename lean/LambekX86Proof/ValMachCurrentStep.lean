import LambekX86Proof.ValMachCurrent
import LambekX86Proof.ValMachShape

namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r : RawState} {s : MSSAState}
  {c t : Ctx} {x y : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {e : Expr} {low : Nat}

theorem Current.step {op args d}
    (h : Current p types a r s c x low u.tmp)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (pc : r.expr = .step (.pure op args d) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have ok : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨r',go,safe⟩ := h.safe.step closed h.raw a.stackLimit ok
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',bind,tail⟩ := option_bind_some valid
  have act := bind
  rw [Verify.step] at bind
  obtain ⟨ty,opType,bind⟩ := option_bind_some bind
  rw [pc,checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,v⟩,select,chk⟩ := option_bind_some chk
  rw [Ctx.step] at select
  obtain ⟨_,pick,eq⟩ := option_bind_some select
  cases eq
  rw [RawMachine.transition,pc,h.table,width] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,effect,out⟩ := option_bind_some go
  obtain ⟨_,eval,rfl⟩ := Option.map_eq_some_iff.mp effect
  have below := pureBound opType pick
  obtain ⟨w,i,rfl,rfl,defs,matchOp⟩ := pureEquation pick eval
  cases out
  have loop : targets x' = targets x := by
    obtain ⟨_,_,res⟩ := option_bind_some bind
    cases res
    rfl
  have fresh := (Verify.Ctx.bindV_inv bind).1
  have le : d < x'.vs.size := by rw [fresh,Verify.Ctx.bindV_size bind]; exact Nat.lt_succ_self _
  have line := Batch.slot (x := x) (c := c) (r := r) (val := .word w) (i := i)
    (Nat.le_of_eq fresh.symm) le rfl (.word defs) (fun v sc al bd dst => matchOp v (sc.uses al bd below) dst)
  refine ⟨_,_,_,rfl,(line.current h (e := e) (Nat.le_trans (grows tail) bound) safe).descend 0,⟨h.raw,step,h.mmio,List.prefix_refl _⟩,
    Nat.le_succ _,tail,chk,?_,fun _ _ loc => loc.step (sameAdd c i)
      (choice := {}) ⟨h.raw,step,h.mmio,List.prefix_refl _⟩ pc rfl rfl⟩
  refine Flow.instr (u := write r d w e) pc rfl rfl act ?_ rfl rfl rfl rfl loop ((childTag _ _).trans (addTag c i))
  exact Captures.install (addChild c i).1 fresh le rfl (.refl _) (addChild c i).2

theorem Current.output {j cap}
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (pc : r.expr = .step (.effect (.ioEmit j cap)) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c', r'.expr = e ∧ Current p types a r' s c' x low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some z ∧
      Flow env f x c r s x c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have ok : Placement p r {} := by unfold Placement; rw [pc]; trivial
  obtain ⟨r',go,safe⟩ := h.safe.step closed h.raw a.stackLimit ok
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨_,bind,tail⟩ := option_bind_some valid
  have act := bind
  rw [Verify.step,Verify.effects] at bind
  obtain ⟨_,test,bind⟩ := option_bind_some bind
  have lt : j < x.vs.size := valBound (of_decide_eq_true ((Bool.and_eq_true ..).mp (guarded test)).2)
  cases bind
  rw [pc,checkExpr] at chk <;> try (intros; contradiction)
  obtain ⟨⟨t,v⟩,select,chk⟩ := option_bind_some chk
  rw [Ctx.step] at select
  cases select
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,effect,out⟩ := option_bind_some go
  rw [RawMachine.effect] at effect
  obtain ⟨w,read,effect⟩ := option_bind_some effect
  cases effect
  cases out
  let i := MSSAInstr.ioEmit (c.reg j)
  refine ⟨emit r e w,(c.add i).child,rfl,?_,⟨h.raw,step,h.mmio,List.prefix_append ..⟩,
    by simp [emit],tail,chk,?_,fun _ _ loc => loc.step (sameAdd c i)
      (choice := {}) ⟨h.raw,step,h.mmio,List.prefix_append ..⟩ pc rfl rfl⟩
  case refine_2 =>
    refine Flow.instr (u := emit r e w) pc rfl rfl act ?_ rfl rfl rfl rfl rfl ((childTag _ _).trans (addTag c i))
    refine ⟨(addChild c i).1,Nat.le_refl _,fun _ _ => rfl,.refl _,?_⟩
    rw [(addChild c i).2]
    exact fun _ h => h
  obtain ⟨al,ft,ready,_⟩ := stable c i
  suffices Current p types a (emit r e w) s (c.add i) x low u.tmp from this.descend 0
  refine ⟨⟨h.aliases.change al ft rfl,h.bound.change al (Nat.le_refl _),h.words,
    (h.routed.add (op := i) (.noDefs rfl)).stay rfl rfl,h.supply.fits,h.supply.room,?_⟩,safe,h.table.trans (congrArg some ft.symm),h.run,h.mmio,h.quiet,
    {h.stack with levels := by rw [addFrames]; exact h.stack.levels},
    h.roots.extend (addFrames c i) (by rw [ready]; exact fun _ h => h),h.range,h.caps⟩
  intro v hv
  change Scoped r x v at hv
  obtain ⟨b,fill,real⟩ := h.supply.realize v hv
  obtain ⟨num,block⟩ := real.equations
  have act := emitObligation (b := s) a b (shadow s r num) c (c.reg j)
  rw [(fill.scoped h.supply.fits hv).word h.aliases h.bound read lt] at act
  refine ⟨b,fill,(real.tracked.noDefs (i := i) rfl).replace rfl rfl rfl (.refl _),⟨num,block.add act⟩,?_⟩
  intro l get
  rw [ready] at get
  exact real.available l get

end LambekX86Proof.ValMach
