import LambekX86Proof.ValMachCurrent
import LambekX86Proof.ValMachMakePack
import LambekX86Proof.ValMachCall
import LambekX86Proof.ValMachLoads
import LambekX86Proof.ValMachStores
import LambekX86Proof.ValMachIdentity

/-! Common simulation interface for the four typed transfer operations.
The proof consumes the heap geometry before executing the transfer. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {r out : RawState} {s : MSSAState}
  {env : Verify.Env} {x y : Verify.Ctx} {c t : Ctx} {u z : Cursor}
  {op : MemOp} {a : MSSAMachine} {f : Func} {e : Expr}

structure DataStep (x : Verify.Ctx) (c : Ctx) (r : RawState)
    (y : Verify.Ctx) (t : Ctx) (out : RawState) : Prop where
  same : SameSite c t
  tag : marks t = marks c
  ctrl : targets y = targets x
  cap : Captures x c r y t out
  state : {out with regs := r.regs,heap := r.heap} = r
  current : ∀ {p types a s e low high}, Current p types a r s c x low high → y.vs.size ≤ low →
    Safe p types {out with expr := e} → Current p types a {out with expr := e} s t y low high

theorem Batch.data (b : Batch x c r y t out) (ctrl : targets y = targets x) :
    DataStep x c r y t out := by
  refine ⟨b.same,b.tag,ctrl,b.cap,?_,fun h lim safe => b.current h lim safe⟩
  have eq := congrArg (fun q : RawState => {q with heap := r.heap}) b.state
  exact eq

theorem Stores.data {g} (b : Stores r x c t g) (f : Frame x y) :
    DataStep x c r y t {r with heap := g} := by
  have le : x.vs.size ≤ y.vs.size := by rw [f.vs]; exact Nat.le_refl _
  refine ⟨b.same,b.marks,f.control,⟨b.same.ft,le,fun _ _ => rfl,b.more,
    fun _ hit => b.ready ▸ hit⟩,rfl,?_⟩
  · intro p types a s e low high h lim safe
    obtain ⟨al,bd,words,rt,sup⟩ := b.run h.toLocal
    refine ⟨⟨al.change rfl rfl rfl,bd.change rfl le,words,rt.change le (fun _ _ => rfl) rfl rfl rfl rfl,lim,sup.room,?_⟩,safe,
      h.table.trans (congrArg some b.same.ft.symm),h.run,h.mmio,h.quiet,
      ⟨h.stack.heap.trans b.more,by rw [b.frames]; exact h.stack.levels,h.stack.status⟩,
      h.roots.extend b.frames (by rw [b.ready]; exact fun _ h => h),h.range,h.caps⟩
    intro v sc
    obtain ⟨w,fill,real⟩ := sup.realize v (sc.before le)
    exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩

theorem DataOp.step (sh : DataOp op) (width : p.wordWidth = .w64)
    (wf : r.heap.wellFormed .w64 = true)
    (valid : Verify.memory env x op = some y)
    (run : RawMachine.memory p c.ft a.stackLimit {} r op = some out)
    (select : c.step u (.mem op) = some (t,z)) :
    z = u ∧ DataStep x c r y t out := by
  cases sh <;> rw [RawMachine.memory,width] at run <;> rw [Verify.memory] at valid <;>
    (obtain ⟨⟨_,_,_,ctx⟩,acc,rest⟩ := option_bind_some valid
     obtain ⟨frame,_,_,_,live⟩ := addressFrame acc
     rw [Ctx.step] at select
     obtain ⟨_,transfer,eq⟩ := option_bind_some select
     cases eq
     refine ⟨rfl,?_⟩)
  case load | take =>
    have names := (dataOutSegment rest).before frame
    exact (readTransfer (valBound live) wf names run transfer).data names.ctrl
  case store | put =>
    obtain ⟨f,inputs⟩ := dataInFrame rest
    obtain ⟨eq,b⟩ := writeTransfer (valBound live) wf (by
      intro j m
      obtain ⟨_,ty,_⟩ := inputs j m
      rw [← frame.vs]
      exact valBound ty) run transfer
    exact eq.symm ▸ b.data (frame.trans f)

theorem Current.data {low}
    (h : Current p types a r s c x low u.tmp) (closed : p.hasExtern = false)
    (width : p.wordWidth = .w64)
    (sh : DataOp op)
    (bound : y.vs.size ≤ low) (grows : Grows env f e)
    (pc : r.expr = .step (.mem op) e)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ r' c' x', r'.expr = e ∧ Current p types a r' s c' x' low u.tmp ∧
      Advance (source p types a.stackLimit) r r' {} ∧ r'.ioLog.length ≤ r.ioLog.length + 1 ∧
      Verify.verifyExpr env f x' r'.expr = some y ∧
      checkExpr c' u r'.expr s.expr = some z ∧
      Flow env f x c r s x' c' r' s ∧
      ∀ plan lp, Located p types a.stackLimit plan r c lp → Located p types a.stackLimit plan r' c' lp := by
  have placement : Placement p r {} := by unfold Placement; rw [pc]; cases sh <;> trivial
  obtain ⟨_,go,safe⟩ := h.safe.step closed h.raw a.stackLimit placement
  have step := go
  rw [pc,Verify.verifyExpr] at valid
  obtain ⟨x',act,tail⟩ := option_bind_some valid
  have mem := act
  rw [Verify.step] at mem
  rw [pc,checkExpr] at chk
  case x_1 => cases sh <;> intros <;> rename_i impossible <;> cases impossible
  case x_2 => cases sh <;> intros <;> rename_i impossible <;> cases impossible
  have pair : ∃ t v, c.step u (.mem op) = some (t,v) ∧ checkExpr t.child v e s.expr = some z := by
    cases sh <;> (obtain ⟨⟨_,_⟩,select,next⟩ := option_bind_some chk; exact ⟨_,_,select,next⟩)
  obtain ⟨t,v,select,next⟩ := pair
  rw [RawMachine.transition,pc,h.table] at go
  dsimp only [Option.bind_eq_bind,Option.bind_some] at go
  obtain ⟨out,run,result⟩ := option_bind_some go
  have wf := h.safe.geometry
  rw [width] at wf
  obtain ⟨rfl,b⟩ := sh.step (a := a) width wf mem run select
  cases result
  have state := b.state
  have log : out.ioLog = r.ioLog := (by have eq := congrArg RawState.ioLog state; exact eq)
  have adv : Advance (source p types a.stackLimit) r {out with expr := e} {} :=
    ⟨h.raw,step,h.mmio,by rw [show ({out with expr := e} : RawState).ioLog = r.ioLog from log]; exact List.prefix_refl _⟩
  have id : out.funcId = r.funcId := (by have eq := congrArg RawState.funcId state; exact eq)
  refine ⟨_,_,_,rfl,(b.current (e := e) h (Nat.le_trans (grows tail) bound) safe).descend 0,adv,by rw [show ({out with expr := e} : RawState).ioLog = r.ioLog from log]; exact Nat.le_succ _,
    tail,next,?_,fun _ _ loc => loc.step b.same adv pc id rfl⟩
  exact Flow.instr pc rfl ((by have eq := congrArg RawState.callStack state; exact eq)) act (b.cap.child 0)
    id ((by have eq := congrArg RawState.loopTarget state; exact eq)) ((by have eq := congrArg RawState.joins state; exact eq))
    ((by have eq := congrArg RawState.joinLoops state; exact eq)) b.ctrl ((childTag _ _).trans b.tag)

end LambekX86Proof.ValMach
