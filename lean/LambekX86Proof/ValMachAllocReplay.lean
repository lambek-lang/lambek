import LambekX86Proof.ValMachAllocStep
import LambekX86Proof.ValMachMakePack

/-! A matched allocation consumes exactly one choice, even on refusal.
The test edge then synchronizes the machines at the selected arm. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx Cursor checkExpr)

variable {p : Prog} {types : RawProgTypes} {a : MSSAMachine} {r : RawState} {s : MSSAState}
  {c : Ctx} {x last : Verify.Ctx} {u z : Cursor} {env : Verify.Env} {f : Func}
  {R : RawState → MSSAState → Prop} {plan : CertLivePlan} {es : List Expr}
  {size align minA cell lo hi len ptr al mem base : Nat}

theorem Current.allocCell {low : Nat} {root : RawState} {lp : Labels}
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (h : Current p types a r s c x low u.tmp)
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (here : Located p types a.stackLimit plan r c lp)
    (build : RawProgTypes.build p = some types) (cert : Certified p plan)
    (pc : r.expr = .branch (.brAllocCell size align minA cell lo hi len ptr al mem base) es)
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
  have plain : c.certified = none := by
    cases site : c.certified with
    | none => rfl
    | some i =>
      obtain ⟨_,loc⟩ := here
      obtain ⟨_,_,no⟩ := loc.live build cert h.raw pc site {}
      cases no
  rw [pc] at chk trace valid
  obtain ⟨d,ms,check,ready,fresh,arms⟩ := cellChecked chk plain
  obtain ⟨t,path,done,log,site,_,machine,saved,calls,tag,cap,pres,stored,reset⟩ := h.flush check
  have cur : Current p types a r t d x low u.tmp := reset t.expr
  obtain ⟨_,_,_,ty⟩ := h.safe.typed h.raw h.table
  obtain ⟨n,ar,read,arRead⟩ := ty.cellInputs pc
  let core := t.alloc n.toNat ar.toNat minA ptr
  obtain ⟨k,y,narrow,att⟩ := stored.allocate (ft := c.ft) width read arRead minA cell lo hi len ptr al mem base
  obtain ⟨_,step,safe⟩ := h.safe.step closed h.raw a.stackLimit (c := t.choice)
    (by unfold Placement; rw [pc]; trivial)
  have orig := step
  rw [RawMachine.transition,pc,h.table] at step
  simp only [narrow,Option.bind_eq_bind,Option.bind_some] at step
  obtain ⟨e,get,out⟩ := option_bind_some step
  cases out
  obtain ⟨m,hit,start,v,w,stop,le,entry,body⟩ := armFrom arms get
  rw [Nat.zero_add] at entry body
  obtain ⟨memE,l,b,upper,good,loop,armTrace,grow,live,make⟩ := cellInfo valid trace sh get
  have endBound := Nat.le_trans upper bound
  have lim := Nat.le_trans ((sh e memE).grows good) endBound
  have clear : d.pending = .nil ∧ d.effects = [] ∧ d.epoch = 0 := by
    obtain ⟨_,_,real⟩ := h.model
    obtain ⟨_,block⟩ := real.equations
    exact cleared (block.scan check)
  have birth : k = 0 → ∃ z, Segment x z [len,ptr,al] ∧ z.vs.size ≤ l.vs.size ∧ d.runtime al = false := by
    unfold Ctx.runtime
    rw [site.ft]
    exact make
  let target := atControl t core m
  obtain ⟨child,keep,holds,same,tag',rfl⟩ :=
    cur.cellEntry (att.atExpr m) stored log fresh lim grow birth clear read live entry safe
  have flow : Flow env f x c r s l (v.child k) {y with expr := e} target := by
    have old := cap.trans keep
    have src := att.raw
    have dst := att.mach
    refine ⟨old.child k,att.control,(by have eq := congrArg RawState.loopTarget src; exact eq),
      (by have eq := congrArg MSSACore.loopTarget dst; exact eq.trans machine),
      (by have eq := congrArg RawState.joins src; exact eq),
      (by have eq := congrArg RawState.joinLoops src; exact eq),
      (by have eq := congrArg MSSACore.joins dst; exact eq.trans saved),
      loop,(childTag _ _).trans (tag'.trans tag),⟨(by have eq := congrArg RawState.callStack src; exact eq),
        (by have eq := congrArg MSSACore.callStack dst; exact eq.trans calls)⟩,?_⟩
    rintro ⟨ft,ty,tr⟩
    rw [pc] at tr
    exact ⟨ft,ty.trans (old.child (e := e) k).ft.symm,armTrace ft tr⟩
  have loc := here.branch (site.trans same) h.raw pc narrow get att.control
  have adv : Advance (source p types a.stackLimit) r {y with expr := e} t.choice :=
    ⟨h.raw,orig,h.mmio,by change _ <+: y.ioLog; rw [att.log]; exact List.prefix_refl _⟩
  obtain ⟨_,tail⟩ := next (t := target) (y := {y with expr := e}) memE .refl
    (att.log.trans log) ((child.descend k).widen le) (pres.trans holds cap.ready) endBound loc rfl flow good body
  have one := cur.allocStep ready done read arRead
  have two : MSSAStep a (atControl t core (.branch (.testNz ptr) ms)) target := att.testStep cur.run hit
  exact trail.zip (mssaStar_trans path.star (.cons one (.refl _))) io (stepRunning two) h.raw
    (.sync (running h.raw (stepRunning two) log h.mmio) adv two tail)

end LambekX86Proof.ValMach
