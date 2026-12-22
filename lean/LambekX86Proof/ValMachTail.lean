import LambekX86Proof.ValMachRange
import LambekX86Proof.ValMachFormals
import LambekX86Proof.ValMachContinue
import LambekX86Proof.ValMachLayout

/-! A tail call is a productive edge, even for mutual recursion. Reset the
lexical labels at the new function and retain the saved return addresses. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {c : Ctx} {r root : RawState} {s : MSSAState}
  {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {x : Verify.Ctx}
  {env : Verify.Env} {plan : CertLivePlan} {lp : Labels}
  {R : RawState → MSSAState → Prop} {u z : Cursor}
  {k h : CallTarget} {xs ys cs : List Nat} {σ : CallSubst} {w : ExistsWits} {abi : CallABI}

def landed (r : RawState) (f : Func) (rs : RegEnv) : RawState :=
  {r with funcId := f.id,expr := f.body,regs := rs,joins := .empty,
          joinLoops := .empty,loopTarget := none,hwStack := []}

theorem Prefix.entry {low} (h : Prefix p types a r s c x)
    (lim : x.vs.size ≤ low) (range : RawRange r low) (frames : c.frames = #[]) (caps : r.caps = s.caps) :
    Current p types a r s c x low low := by
  refine ⟨h.localState lim,h.safe,h.table,h.run,h.mmio,h.quiet,h.stack,?_,range,caps⟩
  intro i j hit
  rw [frames] at hit
  simp at hit

theorem enterActive {depth} {f : Func} {g : MSSAFunc} {ft last vs ws bs ts rs pcs}
    (program : Checked p a.prog plan env) (build : RawProgTypes.build p = some types)
    (shape : ∀ f ∈ p.funcs, ScalarTree f.body)
    (lookup : p.lookupFunc? f.id = some f)
    (built : RawFuncTypes.build env f = some ft)
    (body : checkExpr (initialCtx env plan f ft) ⟨f.numVals,0⟩ f.body g.body = some last)
    (raw : RawMachine.bindVals .empty (f.paramVals.map Prod.fst) vs = some rs)
    (fit : Fits f.paramVals vs) (pair : Matching (vs.filter (· != .zeroSlot)) ws)
    (bits : (vs.filter (· != .zeroSlot)).mapM (mssaBits r.heap) = some bs)
    (matchBits : ws.mapM (mssaBits s.heap) = some bs)
    (bind : RawMachine.bindVals .empty ((LambekBackend.ValMach.ports f.paramVals).map Prod.fst) ws = some ts)
    (st : Storage depth r s.toMSSACore)
    (run : s.status = .running) (io : r.ioLog = s.ioLog) (mmio : r.mmioLog = []) (quiet : s.mmioLog = []) (caps : r.caps = s.caps)
    (safe : Safe p types (landed r f rs))
    (stack : Chain p types plan env (layout f.retVals) r.heap r.callStack s.callStack pcs)
    (reach : CursorAt p types a.stackLimit (landed r f rs) [] {callers := pcs}) :
    Active p types a plan env f (landed r f rs) ⟨callee s.toMSSACore f g ts,s.ioLog,s.mmioLog⟩ := by
  let out : MSSAState := ⟨callee s.toMSSACore f g ts,s.ioLog,s.mmioLog⟩
  have mem : f ∈ p.funcs := List.mem_of_find?_eq_some lookup
  have table := lookupTypes program.index build mem built
  have ver : verifyProg p = .ok () := by
    obtain ⟨_,_,_,_,_,wf⟩ := safe
    exact wf.verified
  obtain ⟨ct,col⟩ := verifyProg_collectProgTypes ver
  obtain ⟨ft',y,get,entry,_,trace,verified⟩ := verifyProg_entry_agrees ver col program.index mem
  have same := collectRawProgTypes_agree col build f.id
  rw [table,get,Option.map_some] at same
  have tr : Traced env f (initialCtx env plan f ft) y f.body :=
    ⟨ft',(Option.some.inj same).symm,trace⟩
  have init := enterRegisters (r := {r with hwStack := []}) (s := s.toMSSACore) entry tr raw fit pair bits matchBits bind
  have start : Registers y (initialCtx env plan f ft) (landed r f rs) out.toMSSACore :=
    init.change rfl rfl rfl rfl rfl rfl
  have next : Prefix p types a (landed r f rs) out (initialCtx env plan f ft) y := by
    have saved : Storage 0 (landed r f rs) out.toMSSACore :=
      ⟨st.heap,st.next,st.used,rfl,rfl,st.status⟩
    refine ⟨safe,table,start.aliases,start.bound,start.words,run,mmio,quiet,saved.lag,start.tracked,.reset start.origin ⟨rfl,rfl,rfl⟩,
      ?_⟩
    intro w hw
    obtain ⟨facts,av⟩ := start.known w hw
    have eq : (landed r f rs).ioLog = out.ioLog := io
    refine ⟨out.attempts,?_⟩
    rw [saved.shadow eq]
    exact ⟨Block.empty facts rfl ⟨rfl,rfl⟩ rfl rfl rfl,av⟩
  obtain ⟨endCtx,ok⟩ := verified
  have upper := Nat.le_of_eq (entrySize ver program.index mem entry ok)
  have lim := Nat.le_trans ((shape _ mem).grows ok) upper
  have empty : RawRange {r with regs := .empty} f.numVals := by intro i v hit; cases hit
  have range := empty.params (formals entry tr) lim raw
  refine ⟨y,_,{callers := pcs},⟨f.numVals,0⟩,next.entry lim range rfl caps,io,?_,stack,
    .pack (.inr (.inl rfl)) ?_,tr,shape _ mem,⟨_,ok,upper⟩,last,body⟩
  · exact ⟨[],reach,rfl,rfl,fun _ => rfl,⟨f,lookup,rfl⟩,table,(Verify.index_sound program.index).prog⟩
  intro j t get
  rw [(ConcInit.entry_context entry).2.1,tableNil] at get
  cases get

variable {caller : Func} {y : Verify.Ctx}

theorem Current.tailEdge {high}
    (program : Checked p a.prog plan env) (build : RawProgTypes.build p = some types)
    (now : Current p types a r s c x caller.numVals high) (stored : Storage c.frames.size r s.toMSSACore) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env caller r s lp)
    (trace : Traced env caller c x r.expr)
    (valid : Verify.verifyExpr env caller x r.expr = some y)
    (io : r.ioLog = s.ioLog)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (shape : ∀ f ∈ p.funcs, ScalarTree f.body)
    (pc : r.expr = .tailCall k xs cs σ w)
    (done : s.expr = .tailCall h ys abi) (empty : c.frames.size = 0) (ok : CallOK c k xs h ys) :
    Replay (source p types a.stackLimit) a R r s 0 := by
  have storage : Storage 0 r s.toMSSACore := empty ▸ stored
  have inv : Invoke k xs cs σ r.expr := by rw [pc]; exact .tail
  have checked := valid
  rw [pc] at checked
  obtain ⟨sig,fs,resolve,layoutEq⟩ := tailResolve checked
  obtain ⟨f,rs,called,ret⟩ := now.safe.called program.index now.table trace resolve now.raw inv ok.internal
  obtain ⟨g,found,checked⟩ := program.lookup called.lookup
  obtain ⟨_,params,ft,last,built,body⟩ := functionChecked checked
  obtain ⟨args,_,read,_⟩ := called.args
  have enter : RawMachine.enter p r k args = some (landed r f rs) :=
    called.enter (stack := r.callStack) (used := r.stackUsed) read
  obtain ⟨_,transition,safe⟩ := now.safe.step closed now.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have go := transition
  rw [RawMachine.transition,pc,now.table] at go
  simp only [Option.bind_eq_bind,Option.bind_some,storage.empty.1,List.isEmpty_nil,
    guard,↓reduceIte,read,enter] at go
  cases go
  obtain ⟨v,words,real⟩ := now.model
  have regs := real.available
  have live := now.safe.liveCall now.table now.raw inv
  obtain ⟨vs,ws,bs,ts,raw,fit,bits,matchBits,pair,bind,mach⟩ :=
    ok.execute called program.width now.safe.geometry stored.heap words now.aliases live regs now.routed.known found params
  let out : MSSAState := ⟨callee s.toMSSACore f g ts,s.ioLog,s.mmioLog⟩
  have step : MSSAStep a s out := by
    rw [MSSAStep,stepMSSA,now.run]
    dsimp only
    rw [MSSACore.transition,done]
    simp only [MSSACore.control,done,storage.empty.2,List.isEmpty_nil,guard,↓reduceIte,
      Option.bind_eq_bind,Option.bind_some,mach,Option.pure_def,Option.map_some,List.append_nil]
    rfl
  refine .edge (running now.raw now.run io now.mmio) (c := {}) ⟨now.raw,transition,now.mmio,
    List.prefix_refl _⟩ step (active (g := f) _ _ ?_)
  have stack' : Stack p types plan env f r s lp :=
    stack.change (.refl _) rfl rfl rfl (by rw [ret,layoutEq])
  apply enterActive (pcs := lp.callers) program build shape called.lookup built body raw fit pair bits
    matchBits bind stored now.run io now.mmio now.quiet now.caps safe stack'
  obtain ⟨path,here⟩ := loc
  have hit := here.reached.step {}
  simp only [LambekProof.stepErased,now.raw,LambekProof.transitionErased,pc,
    source,transition,Option.map_some,Option.getD_some,LambekProof.follow] at hit
  exact hit

theorem Current.tail
    (program : Checked p a.prog plan env) (build : RawProgTypes.build p = some types)
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (now : Current p types a r s c x caller.numVals u.tmp) (closed : p.hasExtern = false)
    (loc : Located p types a.stackLimit plan r c lp)
    (stack : Stack p types plan env caller r s lp)
    (trace : Traced env caller c x r.expr)
    (valid : Verify.verifyExpr env caller x r.expr = some y)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (shape : ∀ f ∈ p.funcs, ScalarTree f.body)
    (pc : r.expr = .tailCall k xs cs σ w)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk
  obtain ⟨t,_,_,_,check,empty,ok⟩ := tailChecked chk
  obtain ⟨m,path,done,log,site,_,_,_,calls,_,_,_,stored,reset⟩ := now.flush check
  have cur : Current p types a r m t x caller.numVals u.tmp := reset m.expr
  have here : Located p types a.stackLimit plan r t lp := by
    obtain ⟨path,l⟩ := loc
    refine ⟨path,l.reached,site.fid.trans l.fid,?_,?_,l.lookup,cur.table,site.image.trans l.image⟩
    · rw [site.plan,site.fid,l.sites]
    · rw [site.plan,site.path]; exact l.path
  obtain ⟨ft,eq,tr⟩ := trace
  exact trail.zip path.star io cur.run now.raw
    (cur.tailEdge program build stored closed here (stack.change (.refl _) rfl calls rfl rfl)
      ⟨ft,eq.trans site.ft.symm,tr⟩ valid log active shape pc done empty (callOK ok))

end LambekX86Proof.ValMach
