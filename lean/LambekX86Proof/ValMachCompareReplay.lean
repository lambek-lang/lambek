import LambekX86Proof.ValMachComparePath
import LambekX86Proof.ValMachCurrentBranch
import LambekX86Proof.ValMachCurrentSplit
import LambekX86Proof.ValMachMakePack

/-! Replay the three-way index comparison. The retained test computes
both differences before dispatch. Its equality arm drops the last
definition, which lies strictly beyond all incoming ready source names. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r out : RawState} {s : MSSAState}
  {c : Ctx} {x l last : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {plan : CertLivePlan} {es : List Expr} {e : Expr}
  {i j n b d pre one post rem k low : Nat} {left right len : UInt64}

private theorem Current.retainedCompare
    (h : Current p types a r s c x low u.tmp)
    (chk : checkExpr c u (.branch (.brLtIdx i j n b d pre one post rem) es) s.expr = some z)
    (site : c.certified = none) (get : listGet es k = some e)
    (read : OrderReads x r i j n left right len)
    (go : Compared r left right len pre one post rem k out)
    (pos : Positions x l pre one post rem) (zero : c.runtime one = false)
    (lim : l.vs.size ≤ low) (safe : Safe p types {out with expr := e}) :
    ∃ m t ctx v stop, ToControl a s m ∧ r.ioLog = m.ioLog ∧ MSSAStep a m t ∧
      t.ioLog = m.ioLog ∧ t.loopTarget = s.loopTarget ∧ t.joins = s.joins ∧
      t.callStack = s.callStack ∧ SameSite c ctx ∧ marks ctx = marks c ∧
      Captures x c r l ctx out ∧ Retains c s t ∧
      Current p types a {out with expr := e} t ctx l low v.tmp ∧
      checkExpr (ctx.child k) v e t.expr = some stop := by
  let block := orderBlock c i j n pre post rem u.tmp
  let spec := sortedResult r left right len pre one post rem
  have stable : StableContext c block := orderStable
  have old : Local a spec s block l low (u.tmp+4) := h.toLocal.ordered lim read pos zero
  have test : c.test u (.brLtIdx i j n b d pre one post rem) (es.length-1) =
      some (block,{u with tmp := u.tmp+4},.compare3 (c.reg i) (c.reg j)) := rfl
  obtain ⟨t,actual,ms,rev,check,swap,count,checked⟩ := branchTested chk test site
  have lag : Lag block.frames.size spec s.toMSSACore := by rw [stable.frames]; exact {h.stack with}
  obtain ⟨m,path,branch,live,log,loop,saved,calls,pres,store,reset⟩ :=
    old.supply.boundary old.words lag h.run check
  obtain ⟨v,hv⟩ := old.words
  obtain ⟨w,fill,real⟩ := old.supply.realize v hv.scoped
  have made : RegisterExtension x l c r spec :=
    pos.full h.aliases h.bound h.words zero
  have sc := made.prior (fill.scoped lim hv.scoped) h.words
  have pred : condition w (.compare3 (c.reg i) (c.reg j)) = some k := by
    rw [condition,sc.word h.aliases h.bound read.left read.il,
      sc.word h.aliases h.bound read.right read.jl,go.arm]
    rfl
  obtain ⟨ready,facts⟩ := real.atControl h.run check path
  obtain ⟨index,body,act,pick,start,ctx,cur,stop,le,entry,ok⟩ :=
    dispatchFrom ready facts swap count checked pred get
  obtain ⟨_,eqs⟩ := real.equations
  have sched := eqs.scan check
  have same := stable.same.trans (sameSchedule sched)
  have frames := sched.frames.trans stable.frames
  obtain ⟨ft,aliases,_⟩ := sched.reset (s := m) eqs.facts
  have after : Local a spec m t l low (u.tmp+4) :=
    ⟨old.aliases.change aliases ft rfl,old.bound.change aliases (Nat.le_refl _),old.words,
      .reset (old.routed.flush check path) (cleared sched),reset m.expr⟩
  have fresh : c.ready.get rem ≠ some () := by
    intro hit
    have inRange := h.toLocal.bank.ready hit
    obtain ⟨_,_,_,_,_⟩ := pos
    omega
  have roots : ∀ i : Nat, t.frames[i]? ≠ some rem := by
    rw [frames]
    exact fun i hit => fresh (h.roots i rem hit)
  have ports := go.ports pos h.aliases h.bound h.words zero
  obtain ⟨bank,rfl,site',tag,fr,keep,pending,effects,epoch⟩ :=
    go.restore after.bank roots (ports.aliases.change (aliases.trans stable.aliases) same.ft rfl)
      ports.words entry
  have full := same.trans site'
  have cap : Captures x c r l ctx out := by
    refine ⟨full.ft,ports.cap.grows,ports.cap.regs,ports.cap.heap,?_⟩
    intro j hit
    exact keep j (by rintro rfl; exact fresh hit) (sched.ready j (by rw [stable.ready]; exact hit))
  let target := {m with expr := body}
  have step : MSSAStep a m target := by
    unfold target
    simp only [MSSAStep,stepMSSA,live,MSSACore.transition,branch,MSSACore.control,act,
      Option.bind_eq_bind,Option.bind_some,pick,Option.pure_def,Option.map_some,List.append_nil]
  have st : Storage ctx.frames.size {out with expr := e} target.toMSSACore := by
    have eq : Storage t.frames.size {out with regs := r.regs} m.toMSSACore := by
      rw [ports.state]; exact {store with}
    rw [fr]
    exact {eq with}
  have caps : r.caps = m.caps := by
    obtain ⟨_,other,_,_,atM,_⟩ := sched.boundary rfl h.run rfl real.available
    cases path.unique other
    exact h.caps.trans (congrArg (fun t : MSSAState => t.caps) atM).symm
  have clean := cleared sched
  have child : Current p types a {out with expr := e} target ctx l low (u.tmp+4) := by
    have id : out.funcId = r.funcId := (by have eq := congrArg RawState.funcId ports.state; exact eq)
    have armBank : Bank l ctx {out with expr := e} target.toMSSACore low (u.tmp+4) :=
      bank.change rfl rfl rfl rfl rfl rfl
    refine ⟨armBank.localState (s := target) ?_ st ?_,safe,?_,live,
      (congrArg RawState.mmioLog ports.state).trans h.mmio,
      (mssaStar_mmioLog_eq path.star).trans h.quiet,st.lag,h.roots.extend (fr.trans frames) cap.ready,
      ports.range lim h.range,(congrArg RawState.caps ports.state).trans caps⟩
    · exact ⟨pending.trans clean.1,effects.trans clean.2.1,epoch.trans clean.2.2⟩
    · exact (congrArg RawState.ioLog ports.state).trans log
    change types.get out.funcId = _
    rw [id,full.ft,h.table]
  exact ⟨m,target,ctx,_,stop,path,log,step,rfl,loop,saved,calls,full,
    tag.trans (sched.tag.trans stable.tag),cap,fun j hit => pres j (by rw [stable.ready]; exact hit),
    child.widen le,ok⟩

theorem Current.compare {low : Nat} {root : RawState} {lp : Labels}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (h : Current p types a r s c x low u.tmp)
    (closed : p.hasExtern = false)
    (here : Located p types a.stackLimit plan r c lp)
    (build : RawProgTypes.build p = some types) (cert : Certified p plan)
    (pc : r.expr = .branch (.brLtIdx i j n b d pre one post rem) es)
    (chk : checkExpr c u r.expr s.expr = some z)
    (bound : last.vs.size ≤ low) (sh : ∀ e ∈ es, ScalarTree e)
    (trace : Traced env f c x r.expr)
    (valid : Verify.verifyExpr env f x r.expr = some last)
    (next : ∀ {e root' y t ctx l} {b : Verify.Ctx} {u' : Cursor} {z'}, e ∈ es →
      Trail (source p types a.stackLimit) root' y → root'.ioLog = t.ioLog →
      Current p types a y t ctx l low u'.tmp → Retains c s t → b.vs.size ≤ low → Located p types a.stackLimit plan y ctx lp → y.expr = e →
      Flow env f x c r s l ctx y t →
      Verify.verifyExpr env f l y.expr = some b → checkExpr ctx u' y.expr t.expr = some z' →
      ∃ k, Replay (source p types a.stackLimit) a R root' t k) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk trace valid
  obtain ⟨_,step,safe⟩ := h.safe.step closed h.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have orig := step
  rw [RawMachine.transition,pc,h.table] at step
  dsimp only [Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨⟨k,y⟩,nar,step⟩ := option_bind_some step
  obtain ⟨e,get,out⟩ := option_bind_some step
  cases out
  obtain ⟨mem,l,endCtx,upper,good,loop,armTrace,pos,zero,il,jl,nl⟩ :=
    compareInfo trace valid get sh
  have endBound := Nat.le_trans upper bound
  have lim := Nat.le_trans ((sh e mem).grows good) endBound
  have inputs := nar
  rw [RawMachine.narrow] at inputs
  obtain ⟨left,lt,inputs⟩ := option_bind_some inputs
  obtain ⟨right,rt,inputs⟩ := option_bind_some inputs
  obtain ⟨len,sz,_⟩ := option_bind_some inputs
  obtain ⟨_,_,_,ty⟩ := h.safe.typed h.raw h.table
  obtain ⟨short,other⟩ := ty.bothBounds pc lt rt sz
  have read : OrderReads x r i j n left right len := ⟨lt,rt,sz,il,jl,nl,short,other⟩
  obtain ⟨arm,taken⟩ := cmpRun lt rt sz nar
  have go : Compared r left right len pre one post rem k y := ⟨arm,taken⟩
  have ports := go.ports pos h.aliases h.bound h.words zero
  have id : y.funcId = r.funcId := (by have eq := congrArg RawState.funcId ports.state; exact eq)
  have log : y.ioLog = r.ioLog := (by have eq := congrArg RawState.ioLog ports.state; exact eq)
  have adv : Advance (source p types a.stackLimit) r {y with expr := e} {} :=
    ⟨h.raw,orig,h.mmio,by change _ <+: y.ioLog; rw [log]; exact List.prefix_refl _⟩
  have progress {t : Ctx} {m : MSSAState} (cap : Captures x c r l t y)
      (mach : m.loopTarget = s.loopTarget) (saved : m.joins = s.joins)
      (calls : m.callStack = s.callStack) (tag : marks t = marks c) :
      Flow env f x c r s l (t.child k) {y with expr := e} m := by
    have raw := congrArg RawState.loopTarget ports.state
    have joins := congrArg RawState.joins ports.state
    have restore := congrArg RawState.joinLoops ports.state
    have stack := congrArg RawState.callStack ports.state
    refine ⟨cap.child k,id,raw,mach,joins,restore,saved,loop,(childTag _ _).trans tag,
      ⟨stack,calls⟩,?_⟩
    rintro ⟨ft,eq,tr⟩
    rw [pc] at tr
    exact ⟨ft,eq.trans (cap.child (e := e) k).ft.symm,armTrace ft tr⟩
  cases site : c.certified with
  | some idx =>
    obtain ⟨_,loc⟩ := here
    obtain ⟨_,eq,_⟩ := loc.live build cert h.raw pc site {}
    change RawMachine.narrow p c.ft {} r _ = _ at eq
    rw [nar] at eq
    cases eq
    rw [checkExpr.eq_def] at chk
    dsimp only at chk
    rw [site] at chk
    have lookup := pruned (i := 0) (j := k)
      (u := {u with used := u.used+1}) (q := .brLtIdx i j n b d pre one post rem)
      (c := c) (m := s.expr) (z := z) (by rw [Nat.zero_add]; exact chk) get
    rw [Nat.zero_add] at lookup
    obtain ⟨_,v,entry,body⟩ := lookup
    have line := go.pruned pos read zero entry
    have child := line.finish h lim (ports.range lim h.range) safe
    have here : Located p types a.stackLimit plan r c lp := ⟨_,loc⟩
    have more := trail.snoc adv (by change y.ioLog.length ≤ _; rw [log]; exact Nat.le_succ _)
    exact next (u' := v) mem more io (child.descend k) (.refl _ _) endBound
      (here.branch line.same h.raw pc nar get id) rfl
      (progress line.cap rfl rfl rfl line.tag) good body
  | none =>
    obtain ⟨m,t,ctx,v,_,path,sync,step,io',mach,saved,calls,same,tag,cap,pres,child,body⟩ :=
      h.retainedCompare chk site get read go pos zero lim safe
    obtain ⟨_,tail⟩ := next (t := t) (u' := v) (y := {y with expr := e}) mem .refl
      (log.trans (sync.trans io'.symm)) (child.descend k) pres endBound
      (here.branch same h.raw pc nar get id) rfl (progress cap mach saved calls tag) good body
    have live := stepRunning step
    exact trail.zip path.star io live h.raw (.sync (running h.raw live sync h.mmio) adv step tail)

end LambekX86Proof.ValMach
