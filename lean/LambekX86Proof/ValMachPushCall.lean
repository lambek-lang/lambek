import LambekX86Proof.ValMachSuspend
import LambekX86Proof.ValMachTail

/-! Synchronize a call, including failure of the logical stack bound. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {c : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {x y : Verify.Ctx}
  {env : Verify.Env} {plan : CertLivePlan} {lp : Labels} {caller : Func}
  {R : RawState → MSSAState → Prop} {u z : Cursor} {abi : CallABI}
  {k h : CallTarget} {σ : CallSubst} {q : NomQuant}
  {xs ys cs ds es : List Nat} {e : Expr} {code : MSSAExpr}

def pushRaw (r : RawState) (ds : List Nat) (e : Expr) :=
  {r with callStack := rawSave r ds e :: r.callStack,
          stackUsed := r.stackUsed + rawCallFrameOverhead .w64}

def pushMach (s : MSSAState) (ds : List Nat) (code : MSSAExpr) :=
  {s with callStack := machSave s ds code :: s.callStack,
          stackUsed := s.stackUsed + rawCallFrameOverhead .w64}

theorem machCall (done : s.expr = .call k ys ds abi code) (internal : SoundnessControl.Entry.Internal k) :
    s.control a = if s.stackUsed + rawCallFrameOverhead .w64 > a.stackLimit
      then some {s.toMSSACore with status := .trapped}
      else (pushMach s ds code).enter a.prog k ys := by
  rw [MSSACore.control,done]
  cases k <;> try exact False.elim (internal _ rfl)
  all_goals dsimp only; split <;> first | rfl | rw [← done]; rfl

theorem rawCall (pc : r.expr = .call k xs cs ds es σ q e)
    (internal : SoundnessControl.Entry.Internal k) (width : p.wordWidth = .w64)
    (table : types.get r.funcId = some c.ft) :
    RawMachine.transition p types zeroMmio noRawExtern a.stackLimit {} r =
      if r.stackUsed + rawCallFrameOverhead .w64 > a.stackLimit then some {r with status := .trapped}
      else RawMachine.values r xs >>= RawMachine.enter p (pushRaw r ds e) k := by
  rw [RawMachine.transition,pc,table]
  dsimp only [Option.bind_eq_bind,Option.bind_some,RawMachine.call]
  rw [width]
  cases k <;> try exact False.elim (internal _ rfl)
  all_goals split <;> first | rfl | rw [← pc]; rfl

theorem Current.callEdge
    (program : Checked p a.prog plan env) (build : RawProgTypes.build p = some types)
    (now : Current p types a r s c x caller.numVals u.tmp) (stored : Storage c.frames.size r s.toMSSACore) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env caller r s lp)
    (back : Back p types plan env caller x c r s lp)
    (trace : Traced env caller c x r.expr)
    (io : r.ioLog = s.ioLog)
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (shape : ∀ f ∈ p.funcs, ScalarTree f.body)
    (pc : r.expr = .call k xs cs ds es σ q e) (cont : ScalarTree e)
    (bound : y.vs.size ≤ caller.numVals)
    (valid : Verify.verifyExpr env caller x r.expr = some y)
    (done : s.expr = .call h ys (c.live ds) abi code) (ok : CallOK c k xs h ys)
    (clean : c.pending = .nil ∧ c.effects = [] ∧ c.epoch = 0)
    (chk : checkExpr (c.bind (c.live ds)).child u e code = some z) :
    Replay (source p types a.stackLimit) a R r s 0 := by
  have rawStep := rawCall (a := a) pc ok.internal program.width now.table
  have machStep := machCall (a := a) done (ok.target.symm ▸ ok.internal)
  rw [stored.used] at machStep
  by_cases overflow : r.stackUsed + rawCallFrameOverhead .w64 > a.stackLimit
  · rw [ite_eq_left overflow] at rawStep machStep
    exact stop terminal (.inl rfl) now.raw now.run io now.mmio now.quiet rawStep machStep (by simp [done])
  rw [ite_eq_right overflow] at rawStep machStep
  obtain ⟨path,here⟩ := loc
  obtain ⟨sig,fs,resolve,saved⟩ := now.suspend stored here stack back trace clean pc cont bound valid chk
  have inv : Invoke k xs cs σ r.expr := by rw [pc]; exact .call
  obtain ⟨f,rs,called,ret⟩ := now.safe.called program.index now.table trace resolve now.raw inv ok.internal
  obtain ⟨g,found,checked⟩ := program.lookup called.lookup
  obtain ⟨_,params,ft,last,built,body⟩ := functionChecked checked
  obtain ⟨args,_,read,_⟩ := called.args
  let src := pushRaw r ds e
  let dst := pushMach s (c.live ds) code
  have enter : RawMachine.enter p src k args = some (landed src f rs) :=
    called.enter (stack := src.callStack) (used := src.stackUsed) read
  obtain ⟨_,transition,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have go := transition
  rw [rawStep,read,Option.bind_eq_bind,Option.bind_some,enter] at go
  cases go
  obtain ⟨v,words,real⟩ := now.model
  have regs := real.available
  have live := now.safe.liveCall now.table now.raw inv
  obtain ⟨vs,ws,bs,ts,raw,fit,bits,matchBits,pair,bind,mach⟩ :=
    ok.execute (s := dst.toMSSACore) called program.width now.safe.geometry stored.heap
      words now.aliases live regs now.routed.known found params
  let out : MSSAState := ⟨callee dst.toMSSACore f g ts,s.ioLog,s.mmioLog⟩
  have step : MSSAStep a s out := by
    rw [MSSAStep,stepMSSA,now.run]
    dsimp only
    rw [MSSACore.transition,done]
    rw [machStep,mach]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,
      List.append_nil]
    rfl
  refine .edge (running now.raw now.run io now.mmio) (c := {}) ⟨now.raw,transition,now.mmio,
    List.prefix_refl _⟩ step (active (g := f) _ _ ?_)
  have st : Storage c.frames.size src dst.toMSSACore :=
    {stored with used := congrArg (· + rawCallFrameOverhead .w64) stored.used}
  rw [← ret] at saved
  apply enterActive (r := src) (s := dst) program build shape called.lookup built body raw fit pair bits
    matchBits bind st now.run io now.mmio now.quiet now.caps safe saved
  have hit := here.reached.step {}
  have internal := ok.internal
  simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
    source,transition,Option.map_some,Option.getD_some,LambekProof.follow] at hit
  cases k <;> first | exact hit | exact False.elim (internal _ rfl)

theorem Current.call
    (program : Checked p a.prog plan env) (build : RawProgTypes.build p = some types)
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x caller.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env caller r s lp)
    (back : Back p types plan env caller x c r s lp)
    (trace : Traced env caller c x r.expr)
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (shape : ∀ f ∈ p.funcs, ScalarTree f.body)
    (pc : r.expr = .call k xs cs ds es σ q e) (cont : ScalarTree e)
    (bound : y.vs.size ≤ caller.numVals)
    (valid : Verify.verifyExpr env caller x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk
  obtain ⟨t,_,_,_,_,check,ok,body⟩ := callChecked chk
  obtain ⟨m,path,done,log,site,_,mach,saved,calls,tag,cap,pres,stored,reset⟩ := now.flush check
  have cur : Current p types a r m t x caller.numVals u.tmp := reset m.expr
  have here : Located p types a.stackLimit plan r t lp := by
    obtain ⟨path,l⟩ := loc
    refine ⟨path,l.reached,site.fid.trans l.fid,?_,?_,l.lookup,cur.table,site.image.trans l.image⟩
    · rw [site.plan,site.fid,l.sites]
    · rw [site.plan,site.path]; exact l.path
  have flow : Flow env caller x c r s x t r m := .reset site mach saved calls tag cap
  obtain ⟨_,_,real⟩ := now.model
  obtain ⟨_,block⟩ := real.equations
  have clean := cleared (block.scan check)
  exact trail.zip path.star io cur.run now.raw
    (cur.callEdge program build stored closed here (stack.next flow) (back.next flow pres) (flow.trace trace)
      log terminal active shape pc cont bound valid done ok clean body)

end LambekX86Proof.ValMach
