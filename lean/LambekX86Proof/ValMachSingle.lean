import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachLengths
import LambekX86Proof.ValMachIdentity

/-! Synchronize a one-register memory-language operation. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor} {d : VReg}
  {op : MemOp} {a : MSSAMachine} {f : Func} {e : Expr}

variable {low : Nat}

theorem Current.slotWith {val w i high}
    (h : Current p types a r s c x low high)
    (fresh : d = x.vs.size) (le : d < y.vs.size) (lim : y.vs.size ≤ low)
    (bits : mssaBits r.heap val = some w)
    (safe : Safe p types {RawMachine.put r d val with expr := e})
    (route : ForPut x c r d val i)
    (eq : ∀ v, Scoped r x v → v d = w → LocalOp a s c r v i) :
    Current p types a {RawMachine.put r d val with expr := e} s (c.add i) y low high := by
  obtain ⟨_,hb⟩ := h.words
  obtain ⟨al,ft,ready,_⟩ := stable c i
  have nz : val ≠ .zeroSlot := by intro test; rw [test] at bits; cases bits
  have grow : x.vs.size ≤ y.vs.size := by rw [← fresh]; exact Nat.le_of_lt le
  have before := h.bound.new (i := d) (by rw [fresh]; exact Nat.le_refl _)
  have old : Aliases c (RawMachine.put r d val) := h.aliases.install h.bound fresh (a := val) rfl rfl (fun _ _ => rfl)
    (.inl before) (fun test => False.elim (nz test))
  refine ⟨⟨old.change al ft rfl,h.bound.change al grow,hb.put bits d,
    (h.routed.install (Nat.le_of_eq fresh.symm) le h.aliases route).stay rfl rfl,lim,h.supply.room,?_⟩,
    safe,h.table.trans (congrArg some ft.symm),h.run,h.mmio,h.quiet,
    {h.stack with levels := by rw [addFrames]; exact h.stack.levels},
    h.roots.extend (addFrames ..) (by rw [ready]; exact fun _ h => h),h.range.put (Nat.lt_of_lt_of_le le lim),h.caps⟩
  intro v hv
  obtain ⟨prev,dst⟩ := Scoped.put (r := r) (val := val) fresh le hv
  obtain ⟨w,fill,real⟩ := h.supply.realize v prev
  have same := (fill.source d (Nat.lt_of_lt_of_le le lim)).trans
    (Option.some.inj ((dst.resolve_right nz).symm.trans bits))
  have ext := real.add (eq w (fill.scoped h.supply.fits prev) same)
  exact ⟨w,fill,ext.tracked.replace rfl rfl rfl (.refl _),ext.equations,ext.available⟩

theorem Current.single
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (trace : Traced env f c x r.expr) (sh : Single op d)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem op) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      (c.step u (.mem op)).map (fun b => b.1.child) = some c' ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have placement : Placement p r {} := by unfold Placement; rw [pc]; cases sh <;> trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  obtain ⟨_,bind⟩ := sh.bind mem
  rw [pc,checkExpr] at chk
  case x_1 => cases sh <;> intros <;> rename_i impossible <;> cases impossible
  case x_2 => cases sh <;> intros <;> rename_i impossible <;> cases impossible
  have pair : ∃ t v, c.step u (.mem op) = some (t,v) ∧ checkExpr t.child v e s.expr = some z := by
    cases sh <;> (obtain ⟨⟨_,_⟩,select,next⟩ := option_bind_some chk; exact ⟨_,_,select,next⟩)
  obtain ⟨t,v,select,next⟩ := pair
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨_,run,result⟩ := option_bind_some go
  obtain ⟨_,words⟩ := h.words
  obtain ⟨val,w,i,rfl,bits,rfl,rfl,route,eq⟩ := sh.eq (a := a) h.stack.heap trace mem words h.aliases h.bound run select
  cases result
  have loop : targets x' = targets x := by
    obtain ⟨_,_,res⟩ := option_bind_some bind
    cases res
    rfl
  have fresh := (Verify.Ctx.bindV_inv bind).1
  have le : d < x'.vs.size := by rw [fresh,Verify.Ctx.bindV_size bind]; exact Nat.lt_succ_self _
  refine ⟨_,_,_,rfl,(h.slotWith fresh le (Nat.le_trans (grows tail) bound) bits safe route eq).descend 0,⟨h.raw,step,h.mmio,List.prefix_refl _⟩,
    Nat.le_succ _,tail,next,?_,by rw [select]; rfl,fun _ _ loc => loc.step (sameAdd c i)
      (choice := {}) ⟨h.raw,step,h.mmio,List.prefix_refl _⟩ pc rfl rfl⟩
  refine Flow.instr (u := {RawMachine.put r d val with expr := e}) pc rfl rfl act ?_
    rfl rfl rfl rfl loop ((childTag _ _).trans (addTag c i))
  exact Captures.install (addChild c i).1 fresh le rfl (.refl _) (addChild c i).2

end LambekX86Proof.ValMach
