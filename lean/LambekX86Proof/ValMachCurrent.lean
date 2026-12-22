import LambekX86Proof.ValMachOriginScan
import LambekX86Proof.ValMachSwitch
import LambekX86Proof.ValMachRetain

/-! Source state synchronized with the current pending block. low is
fixed for an activation. high advances at each temporary definition. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

structure Current (p : Prog) (types : RawProgTypes) (a : MSSAMachine) (r : RawState)
    (s : MSSAState) (c : Ctx) (x : Verify.Ctx) (low high : Nat) : Prop
    extends Local a r s c x low high where
  safe : Safe p types r
  table : types.get r.funcId = some c.ft
  run : s.status = .running
  mmio : r.mmioLog = []
  quiet : s.mmioLog = []
  stack : Lag c.frames.size r s.toMSSACore
  roots : ReadyRoots c
  range : RawRange r low
  caps : r.caps = s.caps

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {s : MSSAState}
  {c t : Ctx} {r out : RawState} {x y : Verify.Ctx} {low high next : Nat}
  {d : VReg} {e : Expr}

theorem Current.raw (h : Current p types a r s c x low high) : r.status = .running :=
  h.stack.status.symm.trans h.run

theorem Current.model (h : Current p types a r s c x low high) :
    ∃ v, WordEnv r v ∧ Realized a s c r v := by
  obtain ⟨v,hv⟩ := h.words
  obtain ⟨w,fill,real⟩ := h.supply.realize v hv.scoped
  refine ⟨w,?_,real⟩
  intro i val get
  rw [fill.source i (h.range i val get)]
  exact hv i val get

theorem Current.descend (h : Current p types a r s c x low high) (k) :
    Current p types a r s (c.child k) x low high := by
  rcases child c k with same|same <;> rw [same]
  · exact h
  refine ⟨⟨{h.aliases with},h.bound,h.words,{h.routed with},h.supply.fits,h.supply.room,?_⟩,h.safe,h.table,
    h.run,h.mmio,h.quiet,h.stack,h.roots,h.range,h.caps⟩
  intro v hv
  obtain ⟨w,fill,real⟩ := h.supply.realize v hv
  obtain ⟨num,b⟩ := real.equations
  exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),
    ⟨num,⟨{b.facts with},b.history,b.bounded,b.epoch⟩⟩,real.available⟩

theorem Batch.current (line : Batch x c r y t out)
    (h : Current p types a r s c x low high) (lim : y.vs.size ≤ low)
    (safe : Safe p types {out with expr := e}) :
    Current p types a {out with expr := e} s t y low high := by
  obtain ⟨al,bd,words,rt,sup⟩ := line.run lim h.toLocal
  have id := congrArg RawState.funcId line.state
  have mmio := congrArg RawState.mmioLog line.state
  have st : Lag c.frames.size {out with regs := r.regs} s.toMSSACore := line.state.symm ▸ h.stack
  refine ⟨⟨al.change rfl rfl rfl,bd,words,rt.stay rfl rfl,sup.fits,sup.room,?_⟩,safe,?_,h.run,
    mmio.trans h.mmio,h.quiet,{st with levels := by rw [line.frames]; exact st.levels},
    h.roots.extend line.frames line.cap.ready,line.range lim h.range,
    (congrArg RawState.caps line.state).trans h.caps⟩
  · intro v hv
    obtain ⟨w,fill,real⟩ := sup.realize v hv
    exact ⟨w,fill,real.tracked.replace rfl rfl rfl (.refl _),real.equations,real.available⟩
  change types.get out.funcId = _
  rw [show out.funcId = r.funcId from id,line.same.ft,h.table]

theorem Current.flush {b} (h : Current p types a r s c x low high)
    (chk : c.flush s.expr = some (t,b)) :
    ∃ m, ToControl a s m ∧ m.expr = b ∧ r.ioLog = m.ioLog ∧ SameSite c t ∧ t.reg = c.reg ∧
      m.loopTarget = s.loopTarget ∧ m.joins = s.joins ∧ m.callStack = s.callStack ∧
      marks t = marks c ∧ Captures x c r x t r ∧ Retains c s m ∧
      Storage t.frames.size r m.toMSSACore ∧
      ∀ e, Current p types a r {m with expr := e} t x low high := by
  obtain ⟨m,path,done,runT,io,loop,joins,calls,pres,store,after⟩ :=
    h.supply.boundary h.words h.stack h.run chk
  obtain ⟨_,_,real⟩ := h.model
  obtain ⟨_,block⟩ := real.equations
  have sched := block.scan chk
  obtain ⟨ft,aliases,_⟩ := sched.reset (s := m) block.facts
  have caps : r.caps = m.caps := by
    obtain ⟨_,other,_,_,atM,_⟩ := sched.boundary rfl h.run rfl real.available
    cases path.unique other
    exact h.caps.trans (congrArg (fun t : MSSAState => t.caps) atM).symm
  refine ⟨m,path,done,io,sameSchedule sched,sched.context.2.2,loop,joins,calls,sched.tag,
    ⟨ft,Nat.le_refl _,fun _ _ => rfl,.refl _,sched.ready⟩,pres,store,?_⟩
  intro e
  have quiet := (mssaStar_mmioLog_eq path.star).trans h.quiet
  exact ⟨⟨h.aliases.change aliases ft rfl,h.bound.change aliases (Nat.le_refl _),h.words,
    .reset (h.routed.flush (t := m) chk path) (cleared sched),after e⟩,
    h.safe,h.table.trans (congrArg some ft.symm),runT,h.mmio,quiet,{store.lag with},
    h.roots.extend sched.frames sched.ready,h.range,caps⟩

end LambekX86Proof.ValMach
