import LambekX86Proof.ValMachCurrentStep
import LambekX86Proof.ValMachPopEvent
import LambekX86Proof.ValMachIdentity

/-! Return the current stack colour after a verified release. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c : Ctx} {u z : Cursor} {d : VReg}
  {op : MemOp} {a : MSSAMachine} {f : Func} {e : Expr}

theorem Tracks.pop {rest l n g} {v : Values} (tr : Tracks c v r) (more : Extends r.heap g)
    (levels : c.frames.size = r.hwStack.length) (slots : r.hwStack = (l,n)::rest) :
    Tracks (popCtx c) v {popped r g rest n with expr := e} := by
  constructor
  · intro j d hit
    change c.frames.pop[j]? = _ at hit
    rw [Array.getElem?_pop] at hit
    split at hit <;> try contradiction
    rename_i lt
    obtain ⟨k,size,slot,read⟩ := tr.roots _ _ hit
    rw [levels,slots,List.length_cons,Nat.add_sub_cancel] at lt
    rw [slots,colours,List.lookup_cons,show (j == rest.length) = false by simp [Nat.ne_of_lt lt]] at slot
    exact ⟨_,_,slot,more.bits read⟩
  intro j ins hit
  exact (tr.shape hit).more more

theorem Current.pop {low j i frame m dst}
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem (.popStack j i frame m dst)) e)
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
  have preserved := popFrame mem
  rw [pc,checkExpr] at chk
  case x_1 => intros; rename_i impossible; cases impossible
  case x_2 => intros; rename_i impossible; cases impossible
  obtain ⟨⟨t,v⟩,select,next⟩ := option_bind_some chk
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨out,run,result⟩ := option_bind_some go
  cases result
  rw [Ctx.step] at select
  obtain ⟨_,_,select⟩ := option_bind_some select
  cases select
  obtain ⟨l,n,rest,b,slots,get,stack,free,_,_,_,_,eq⟩ := released run
  let g := out.heap
  have more := Extends.free free
  let dstR := {popped r g rest n with expr := e}
  have same : SameSite c (popCtx c) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have adv : Advance (source p types a.stackLimit) r dstR {} := by
    rw [eq] at step
    exact ⟨h.raw,step,h.mmio,List.prefix_refl _⟩
  have le : x.vs.size ≤ x'.vs.size := by rw [preserved.vs]; exact Nat.le_refl _
  have ok : Current p types a dstR s (popCtx c) x' low u.tmp := by
    have size : (popCtx c).frames.size = dstR.hwStack.length := by
      change c.frames.pop.size = rest.length
      rw [Array.size_pop,h.stack.levels,slots,List.length_cons,Nat.add_sub_cancel]
    obtain ⟨w,env⟩ := h.words
    rw [eq] at safe
    refine ⟨⟨h.aliases.change rfl rfl rfl,h.bound.change rfl le,⟨w,?_⟩,
      (h.routed.add (op := .stackFree (c.frames.size-1)) (.noDefs rfl)).change le
        (fun _ _ => rfl) rfl rfl rfl rfl,Nat.le_trans (grows tail) bound,h.supply.room,?_⟩,safe,h.table,h.run,h.mmio,h.quiet,
      ⟨h.stack.heap.trans more,size,h.stack.status⟩,h.roots.pop rfl rfl,h.range,h.caps⟩
    · intro k val hit
      exact (env k val hit).imp_left more.bits
    intro v hv
    have old := hv.prior h.words more le (fun _ _ => rfl)
    obtain ⟨v',fill,real⟩ := h.supply.realize v old
    obtain ⟨num,block⟩ := real.equations
    have event := popEvent (a := a) (s := s) (c := c) (v := v') h.stack.levels slots get stack free num
    have endBlock := block.add event
    exact ⟨v',fill,real.tracked.pop more h.stack.levels slots,
      ⟨num,⟨{endBlock.facts with},endBlock.history,endBlock.bounded,endBlock.epoch⟩⟩,real.available⟩
  refine ⟨_,_,_,rfl,ok.descend 0,adv,Nat.le_succ _,tail,next,?_,
    fun _ _ loc => loc.step same adv pc rfl rfl⟩
  refine Flow.instr (u := dstR) pc rfl rfl act ?_ rfl rfl rfl rfl preserved.control
    ((childTag _ _).trans rfl)
  rcases ValMach.child (popCtx c) 0 with hit|hit <;> rw [hit] <;> exact ⟨rfl,le,fun _ _ => rfl,more,fun _ h => h⟩

end LambekX86Proof.ValMach
