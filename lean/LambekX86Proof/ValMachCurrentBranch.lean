import LambekX86Proof.ValMachArmCursor
import LambekX86Proof.ValMachMeasureReplay

/-! Synchronize branches after a computation with private temporaries. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr checkArms)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r y : RawState} {s : MSSAState}
  {c t : Ctx} {x l : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {e : Expr} {plan : CertLivePlan}
  {es : List Expr} {j d k : Nat} {q : NarrowCond}

theorem branchTested {d : Ctx} {v : Cursor} {cond : MachCond}
    (chk : checkExpr c u (.branch q es) s.expr = some z)
    (test : c.test u q (es.length-1) = some (d,v,cond))
    (no : c.certified = none) :
    ∃ t b ms rev, d.flush s.expr = some (t,.branch b ms) ∧
      t.permutation cond b = some rev ∧ (!rev || es.length == 2) = true ∧
      checkArms t v q 0 es (if rev then ms.reverse else ms) none = some z := by
  rw [checkExpr.eq_def,no] at chk
  dsimp only at chk
  split at chk
  · contradiction
  simp only [test,Option.bind_eq_bind,Option.bind_some] at chk
  obtain ⟨⟨_,b⟩,flush,chk⟩ := option_bind_some chk
  cases b <;> try contradiction
  obtain ⟨rev,swap,chk⟩ := option_bind_some chk
  obtain ⟨_,ok,arms⟩ := option_bind_some chk
  exact ⟨_,_,_,rev,flush,swap,guarded ok,arms⟩

theorem Current.batchBranch {low : Nat} {root : RawState} {lp : Labels}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (h : Current p types a r s c x low u.tmp)
    (closed : p.hasExtern = false) (here : Located p types a.stackLimit plan r c lp)
    (build : RawProgTypes.build p = some types) (cert : Certified p plan)
    (pc : r.expr = .branch q es)
    (chk : checkExpr c u r.expr s.expr = some z)
    {last : Verify.Ctx} (bound : last.vs.size ≤ low) (sh : ∀ e ∈ es, ScalarTree e)
    (info : BranchInfo p c env f x last r q es)
    (next : ∀ {e root' y t ctx l} {b : Verify.Ctx} {u' : Cursor} {z'}, e ∈ es →
      Trail (source p types a.stackLimit) root' y → root'.ioLog = t.ioLog →
      Current p types a y t ctx l low u'.tmp → Retains c s t → b.vs.size ≤ low → Located p types a.stackLimit plan y ctx lp → y.expr = e →
      Flow env f x c r s l ctx y t →
      Verify.verifyExpr env f l y.expr = some b → checkExpr ctx u' y.expr t.expr = some z' →
      ∃ k, Replay (source p types a.stackLimit) a R root' t k) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  rw [pc] at chk
  obtain ⟨_,step,safe⟩ := h.safe.step closed h.raw a.stackLimit (c := {})
    (by unfold Placement; rw [pc]; trivial)
  have orig := step
  rw [RawMachine.transition,pc,h.table] at step
  dsimp only [Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨⟨k,y⟩,nar,step⟩ := option_bind_some step
  obtain ⟨e,get,out⟩ := option_bind_some step
  cases out
  obtain ⟨mem,l',b,upper,good,loop,armTrace,id,ioEq,arm,tests⟩ := info get nar
  have endBound := Nat.le_trans upper bound
  have lim := Nat.le_trans ((sh e mem).grows good) endBound
  have progress {t d : Ctx} {m : MSSAState} (keep : Captures x c r x t r)
      (mach : m.loopTarget = s.loopTarget) (saved : m.joins = s.joins)
      (calls : m.callStack = s.callStack) (tag : marks t = marks c)
      (batch : Batch x t r l' d y) :
      Flow env f x c r s l' (d.child k) {y with expr := e} m := by
    have cap := keep.trans batch.cap
    refine ⟨?_,id,(by have eq := congrArg RawState.loopTarget batch.state; exact eq),mach,(by have eq := congrArg RawState.joins batch.state; exact eq),
      (by have eq := congrArg RawState.joinLoops batch.state; exact eq),saved,loop,(childTag _ _).trans (batch.tag.trans tag),
      ⟨(by have eq := congrArg RawState.callStack batch.state; exact eq),calls⟩,?_⟩
    · rcases ValMach.child d k with eq|eq <;> rw [eq] <;> exact {cap with}
    rintro ⟨ft,ty,tr⟩
    rw [pc] at tr
    refine ⟨ft,?_,armTrace ft tr⟩
    rcases ValMach.child d k with eq|eq <;> rw [eq] <;> exact ty.trans cap.ft.symm
  have adv : Advance (source p types a.stackLimit) r {y with expr := e} {} :=
    ⟨h.raw,orig,h.mmio,by change r.ioLog <+: y.ioLog; rw [ioEq]; exact List.prefix_refl _⟩
  cases site : c.certified with
  | some i =>
    obtain ⟨_,loc⟩ := here
    obtain ⟨_,eq,_⟩ := loc.live build cert h.raw pc site {}
    change RawMachine.narrow p c.ft {} r q = _ at eq
    rw [nar] at eq
    cases eq
    rw [checkExpr.eq_def,site] at chk
    dsimp only at chk
    have lookup := pruned (i := 0) (j := k)
      (u := {u with used := u.used+1}) (q := q) (c := c) (m := s.expr) (z := z)
      (by rw [Nat.zero_add]; exact chk) get
    rw [Nat.zero_add] at lookup
    obtain ⟨_,_,entry,body⟩ := lookup
    obtain ⟨rfl,batch⟩ := arm ⟨rfl,rfl,rfl,rfl,rfl⟩ h.aliases (h.armBase lim) entry
    have loc' : Located p types a.stackLimit plan r c lp := ⟨_,loc⟩
    have more := trail.snoc adv (by change y.ioLog.length ≤ _; rw [ioEq]; exact Nat.le_succ _)
    exact next (u' := {u with used := u.used+1}) mem more io ((batch.current h lim safe).descend k) (.refl _ _) endBound
      (loc'.branch batch.same h.raw pc nar get id) rfl
      (progress (Captures.refl ..) rfl rfl rfl rfl batch) good body
  | none =>
    obtain ⟨_,_,_,test,prior,capture,prev,cur,v,real,pred⟩ := tests (u := u) h
    obtain ⟨t,actual,ms,rev,check,swap,len,checked⟩ := branchTested chk test site
    obtain ⟨s',path,branch,log,same,_,sameLoop,saved,calls,tag,keep,pres,_,reset⟩ := cur.flush check
    obtain ⟨ready,facts⟩ := real.atControl cur.run check path
    obtain ⟨index,m,act,pick,_,_,_,_,le,entry,body⟩ :=
      dispatchFrom ready facts swap len checked pred get
    obtain ⟨rfl,batch⟩ := arm (prior.trans same) (reset m).aliases ((reset m).armBase lim) entry
    let u' := {s' with expr := m}
    have live : s'.status = .running := (reset m).run
    have go : MSSAStep a s' u' := by
      change evalMachCond s'.toMSSACore actual = some index at act
      unfold u'
      simp only [MSSAStep,stepMSSA,live,MSSACore.transition,branch,MSSACore.control,act,
        Option.bind_eq_bind,Option.bind_some,pick,Option.pure_def,Option.map_some,List.append_nil]
    have loc' := here.branch (prior.trans (same.trans batch.same)) h.raw pc nar get id
    have child := ((batch.current (reset m) lim safe).descend k).widen le
    obtain ⟨_,tail⟩ := next (t := u') (y := {y with expr := e}) mem .refl
      (ioEq.trans log) child (fun j hit => pres j (capture.ready j hit)) endBound loc' rfl (progress (m := u') (capture.trans keep) sameLoop saved calls (tag.trans prev) batch) good body
    exact trail.zip path.star io live h.raw (.sync (running h.raw live log h.mmio) adv go tail)

end LambekX86Proof.ValMach
