import LambekX86Proof.ValMachMatch
import LambekX86Proof.ValMachPod
import LambekX86Proof.ValMachFree
import LambekX86Proof.ValMachAllocReplay
import LambekX86Proof.ValMachTag
import LambekX86Proof.ValMachFeature
import LambekX86Proof.ValMachAdj
import LambekX86Proof.ValMachCurrentSplit
import LambekX86Proof.ValMachCurrentTest
import LambekX86Proof.ValMachStatic
import LambekX86Proof.ValMachData
import LambekX86Proof.ValMachPush
import LambekX86Proof.ValMachPop
import LambekX86Proof.ValMachPackBranch
import LambekX86Proof.ValMachOpenPack
import LambekX86Proof.ValMachMakePack
import LambekX86Proof.ValMachSplitCut
import LambekX86Proof.ValMachSingle
import LambekX86Proof.ValMachMeasureReplay
import LambekX86Proof.ValMachErase
import LambekX86Proof.ValMachJoin
import LambekX86Proof.ValMachGhost
import LambekX86Proof.ValMachPushCall
import LambekX86Proof.ValMachResume
import LambekX86Proof.ValMachCompareReplay
import LambekX86Proof.ValMachSolo

/-! Program entry and the reduction to replay at a checked main body. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (checkExpr)

variable {p : Prog} {m : MSSAProg} {plan : CertLivePlan} {env : Verify.Env}
  {types : RawProgTypes} {r : RawState} {s : MSSAState} {limit : Nat}

structure Start (p : Prog) (m : MSSAProg) (plan : CertLivePlan) (env : Verify.Env)
    (types : RawProgTypes) (limit : Nat) (r : RawState) (s : MSSAState)
    (f : Func) (g : MSSAFunc) (ft : RawFuncTypes) (x : Verify.Ctx) : Prop where
  main : p.lookupFunc? p.main = some f
  frames : r.callStack = [] ∧ s.callStack = []
  joins : x.joins = .nil
  io : r.ioLog = s.ioLog
  raw : r.expr = f.body
  target : s.expr = g.body
  site : Site p types limit plan {raw := r} (initialCtx env plan f ft)
  initial : Prefix p types ⟨m,limit⟩ r s (initialCtx env plan f ft) x
  trace : Traced env f (initialCtx env plan f ft) x r.expr
  caps : r.caps = s.caps
  range : ∀ i a, r.regs.find? i = some a → i < x.vs.size
  valid : ∃ y, Verify.verifyExpr env f x r.expr = some y ∧ y.vs.size ≤ f.numVals
  checked : ∃ z, checkExpr (initialCtx env plan f ft) ⟨f.numVals,0⟩ r.expr s.expr = some z

theorem start {args : List UInt64} {code addr caps choices f log i w₀ w}
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (checked : Checked p m plan env)
    (build : RawProgTypes.build p = some types) (addresses : CodeAddrsOk p code)
    (main : p.lookupFunc? p.main = some f)
    (raw : initRawState p (args.map RawVal.word) code addr = some r)
    (entry : InitEntryOk p f (args.map RawVal.word) r.heap log i w₀ w) :
    ∃ s g ft x, initMSSAStateWith m args code addr choices caps = some s ∧
      Start p m plan env types limit {r with caps} s f g ft x := by
  obtain ⟨g,ok,initM⟩ := init checked main raw entry choices caps
  obtain ⟨_,_,ft,z,built,body⟩ := functionChecked ok
  have mem : f ∈ p.funcs := List.mem_of_find?_eq_some main
  have get := lookupTypes checked.index build mem built
  have site := Site.initial (limit := limit) (plan := plan) (env := env) raw main get caps checked.index
  have safe := Safe.init hver hsolo build addresses main raw entry caps
  obtain ⟨ct,col⟩ := verifyProg_collectProgTypes hver
  obtain ⟨ft',x,get',ctx,_,trace,verified⟩ := verifyProg_entry_agrees hver col checked.index mem
  have same := collectRawProgTypes_agree col build f.id
  rw [get,get',Option.map_some] at same
  obtain ⟨y,valid⟩ := verified
  have upper := Nat.le_of_eq (entrySize hver checked.index mem ctx valid)
  have bound := initBounds ctx main raw
  have words := initialWords raw
  have regs := initialRegs (g := g) (env := env) (plan := plan) (ft := ft)
    main raw entry choices caps
  refine ⟨_,g,ft,x,initM,?_⟩
  unfold initRawState at raw
  rw [main] at raw
  obtain ⟨_,_,raw⟩ := option_bind_some raw
  obtain ⟨_,eq,raw⟩ := option_bind_some raw
  cases eq
  iterate 2 obtain ⟨_,_,raw⟩ := option_bind_some raw
  cases raw
  refine ⟨main,⟨rfl,rfl⟩,(ConcInit.entry_context ctx).2.1,rfl,rfl,rfl,site,?_,⟨ft',(Option.some.inj same).symm,trace⟩,rfl,bound,⟨y,valid,upper⟩,⟨z,body⟩⟩
  refine ⟨safe,get,?_,Bound.initial rfl,⟨_,fun j a h => .inl (by rw [words j a h]; rfl)⟩,rfl,rfl,rfl,⟨.refl _,rfl,rfl⟩,.empty rfl rfl,.reset ?_ ⟨rfl,rfl,rfl⟩,?_⟩
  · constructor
    · intro j
      left
      simp only [LambekBackend.ValMach.Ctx.reg,initialCtx,LambekBackend.ValMach.Ctx.bind,tableNil]
      rfl
    · intro j hit
      have eq := words j _ hit
      cases eq
  · intro j _ val get
    have eq := words j val get
    rw [eq]
    exact .word
  intro v hv
  refine ⟨0,Block.empty (initialFacts v) rfl ⟨rfl,rfl⟩ rfl rfl rfl,?_⟩
  intro j hit
  obtain ⟨a,lookup,_⟩ := option_bind_some (regs j hit)
  have bits := hv j (bound j a lookup) a lookup
  exact Option.bind_eq_some_iff.mpr ⟨_,lookup,bits.resolve_right (by rw [words j a lookup]; intro eq; cases eq)⟩

def Complete (p : Prog) (m : MSSAProg) (plan : CertLivePlan) (env : Verify.Env) : Prop :=
  ∀ {types limit r s f g ft x}, RawProgTypes.build p = some types →
    Start p m plan env types limit r s f g ft x →
      ∃ R, Productive (source p types limit) ⟨m,limit⟩ R ∧ R r s

theorem refines_of_replay
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false) (hcert : Certified p plan)
    (hchk : checkMach p m plan = true)
    (replay : ∀ env, Checked p m plan env → p.hasExtern = false → Certified p plan →
      Complete p m plan env) : SoloRefines p m := by
  obtain ⟨env,program⟩ := checked hchk
  intro args code addr caps limit choices types r f build addresses main raw entry
  obtain ⟨_,_,_,_,entry⟩ := entry
  obtain ⟨s,g,ft,x,init,ready⟩ :=
    start (limit := limit) (choices := choices) (caps := caps) hver hsolo program
      build addresses main raw entry
  obtain ⟨R,prod,first⟩ := replay env program hnoext hcert build ready
  exact ⟨s,init,prod.refines first⟩

theorem Current.replay {root : RawState} {lp : Labels} {a : MSSAMachine} {x y : Verify.Ctx}
    {f : Func} {e : Expr} {c : LambekBackend.ValMach.Ctx} {u z : LambekBackend.ValMach.Cursor}
    {R : RawState → MSSAState → Prop}
    (build : RawProgTypes.build p = some types) (cert : Certified p plan)
    (loc : Located p types a.stackLimit plan r c lp)
    (trail : Trail (source p types a.stackLimit) root r) (io : root.ioLog = s.ioLog)
    (h : Current p types a r s c x f.numVals u.tmp)
    (width : p.wordWidth = .w64) (closed : p.hasExtern = false)
    (terminal : ∀ r t, Observed r t → t.status ≠ .running → R r t)
    (program : Checked p a.prog plan env)
    (shape : ∀ g ∈ p.funcs, ScalarTree g.body)
    (active : ∀ {g} r s, Active p types a plan env g r s → R r s)
    (stack : Stack p types plan env f r s lp)
    (back : Back p types plan env f x c r s lp) (trace : Traced env f c x r.expr)
    (scalar : ScalarTree e) (pc : r.expr = e)
    (bound : y.vs.size ≤ f.numVals)
    (valid : Verify.verifyExpr env f x r.expr = some y)
    (chk : checkExpr c u r.expr s.expr = some z) :
    ∃ k, Replay (source p types a.stackLimit) a R root s k := by
  induction scalar generalizing root r s c x u z y lp with
  | tail => exact h.tail program build trail io closed loc stack trace valid active shape pc chk
  | call cont _ =>
    exact h.call program build trail io closed loc stack back trace
      terminal active shape pc cont bound valid chk
  | jump => exact h.goto trail io closed loc stack back trace active pc valid chk
  | join shape cont _ _ => exact h.join trail io closed loc stack trace back active pc shape cont bound valid chk
  | cont => exact h.cont trail io closed loc stack back trace active pc valid chk
  | @loop xs cs w ps ks q e shape ih =>
    cases kept : LambekBackend.ValMach.atLoop (LambekBackend.ValMach.ports ps) s.expr with
    | true => exact h.kept trail io closed loc stack trace back active pc shape bound valid chk kept
    | false =>
      obtain ⟨_,_,_,body,next,advance,len,site,chain,parents,tr,verify,checked⟩ :=
        h.erase closed loc stack trace back pc bound shape.grows valid chk kept
      exact ih site (trail.snoc advance len) io next chain parents tr body bound verify checked
  | exit | trap =>
    obtain ⟨v,hv,real⟩ := h.model
    obtain ⟨_,b⟩ := real.equations
    refine stopBlock terminal trail io b real.available (hv.reads h.aliases) h.table h.raw h.run h.mmio
      h.quiet chk h.safe closed ?_
    first | exact .inl ⟨_,_,pc⟩ | exact .inr ⟨_,pc⟩
  | ret => exact h.resume trail io width closed loc stack trace terminal active pc valid chk
  | mmioRead | mmioWrite =>
    rw [pc,checkExpr] at chk <;> intros <;> contradiction
  | push childShape ih =>
    apply h.push trail io loc width closed trace bound childShape.grows pc valid chk
    intro out t d l site log child pres flow body verified checked
    exact ih site .refl log child (stack.next flow) (back.next flow pres) (flow.trace trace) body bound verified checked
  | free _ ih =>
    apply h.free trail io loc width closed pc valid chk
    intro out t d l site log child pres flow body verified checked
    exact ih site .refl log child (stack.next flow) (back.next flow pres) (flow.trace trace) body bound verified checked
  | pop childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.pop closed bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | part sh ih =>
    obtain ⟨_,_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.partition closed bound sh.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | index sh ih =>
    obtain ⟨_,_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.index trace closed bound sh.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | field childShape ih =>
    have img : c.p = p := by obtain ⟨_,site⟩ := loc; exact site.image
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.field closed trace img bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | staticPtr childShape ih =>
    have img : c.p = p := by obtain ⟨_,site⟩ := loc; exact site.image
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.staticPtr closed width img bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | tag sh ih =>
    have img : c.p = p := by obtain ⟨_,site⟩ := loc; exact site.image
    obtain ⟨_,_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.putTag img width closed bound sh.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | data sh childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.data closed width sh bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | single sh childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,_,site⟩ := h.single closed trace sh bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | cut childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.splitCut closed trace bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | make childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.make program.index closed trace bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | openPack childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.openPack program.index closed trace bound childShape.grows pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | ghost childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.ghost closed bound childShape.grows trace pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | output _ ih =>
    obtain ⟨_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.output closed pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | step childShape ih =>
    obtain ⟨_,_,_,body,next,advance,len,verify,checked,flow,site⟩ := h.step bound childShape.grows width closed pc valid chk
    exact ih (site _ _ loc) (trail.snoc advance len) io next (stack.next flow) (back.next flow (.refl _ _)) (flow.trace trace) body bound verify checked
  | openArms shape ih =>
    have heap := h.safe.geometry
    rw [width] at heap
    have img : c.p = p := by obtain ⟨_,site⟩ := loc; exact site.image
    apply h.batchBranch trail io closed loc build cert pc chk bound shape
      (packBranch img program.index heap h.safe h.words h.aliases (pc ▸ trace) (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | measure sh shape ih =>
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (sh.branch (pc ▸ trace) (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | refine sh shape ih =>
    apply h.batchBranch trail io closed loc build cert pc chk bound shape
      (refineInfo sh h.safe h.table h.raw pc (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | cell shape ih =>
    apply h.allocCell trail io width closed loc build cert pc chk bound shape trace valid
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | feature shape ih =>
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (featureInfo (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | discr shape ih =>
    have img : c.p = p := by obtain ⟨_,site⟩ := loc; exact site.image
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (matchInfo img program.index width h.safe h.raw h.table pc trace valid shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | compare shape ih =>
    apply h.compare trail io closed loc build cert pc chk bound shape trace valid
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | adj shape ih =>
    have heap := h.safe.geometry
    rw [width] at heap
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (adjInfo h.safe h.table h.raw pc heap trace valid shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | aligned shape ih =>
    have heap := h.safe.geometry
    rw [width] at heap
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (alignInfo heap (pc ▸ trace) (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | pod shape ih =>
    have img : c.p = p := by obtain ⟨_,site⟩ := loc; exact site.image
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (podInfo img program.index width h.safe h.words h.aliases (pc ▸ trace) (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'
  | switch shape ih =>
    apply h.batchBranch trail io closed loc build cert pc chk bound shape (switchInfo (pc ▸ valid) shape)
    intro e _ _ _ _ _ _ _ _ mem trail' io' prefix' pres lim loc' pc' flow valid' chk'
    exact ih e mem loc' trail' io' prefix' (stack.next flow) (back.next flow pres) (flow.trace trace) pc' lim valid' chk'

theorem completeScalarTree (cert : Certified p plan) (program : Checked p m plan env) (closed : p.hasExtern = false)
    (scalar : ∀ f ∈ p.funcs, ScalarTree f.body) :
    Complete p m plan env := by
  intro types limit root target f g ft x build st
  let R := fun r s => (∃ g, Active p types ⟨m,limit⟩ plan env g r s) ∨ (Observed r s ∧ s.status ≠ .running)
  obtain ⟨z,checked⟩ := st.checked
  obtain ⟨_,ok,upper⟩ := st.valid
  have tree : ScalarTree root.expr := st.raw.symm ▸ scalar f (List.mem_of_find?_eq_some st.main)
  have lim := Nat.le_trans (tree.grows ok) upper
  have range : RawRange root f.numVals := fun i val hit => Nat.lt_of_lt_of_le (st.range i val hit) lim
  refine ⟨R,?_,.inl ⟨f,x,_,{},⟨f.numVals,0⟩,st.initial.entry lim range rfl st.caps,st.io,⟨_,st.site⟩,by unfold Stack; rw [st.frames.1,st.frames.2]; exact .nil,.pack (.inr (.inl rfl)) ?_,st.trace,
    tree,⟨_,ok,upper⟩,z,checked⟩⟩
  intro r s rel
  rcases rel with ⟨_,_,_,_,_,h,io,loc,stack,back,tr,shape,⟨_,valid,bnd⟩,⟨_,chk⟩⟩|⟨obs,stop⟩
  · exact h.replay build cert loc .refl io program.width closed (fun _ _ h done => .inr ⟨h,done⟩)
      program scalar (fun _ _ act => .inl ⟨_,act⟩) stack back tr shape rfl bnd valid chk
  · exact ⟨0,.done obs stop⟩
  intro j t get
  rw [st.joins,tableNil] at get
  cases get

/-- Scalar entry programs, including arbitrary accepted scheduling, folding,
output effects, comparison fusion, conditional pruning, dead instruction
removal, ghost edits, constant-divisor lowering, joins and retained or erased loops,
and direct, indirect or closure calls and tail calls. -/
theorem checkMach_sound_scalar
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false) (hcert : Certified p plan)
    (hchk : checkMach p m plan = true)
    (scalar : ∀ f ∈ p.funcs, ScalarTree f.body) : SoloRefines p m :=
  refines_of_replay hver hsolo hnoext hcert hchk fun _ ck noExt _ =>
    completeScalarTree hcert ck noExt scalar

theorem checkMach_sound_scalar_plain
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false)
    (hchk : checkMach p m [] = true)
    (scalar : ∀ f ∈ p.funcs, ScalarTree f.body) : SoloRefines p m :=
  checkMach_sound_scalar hver hsolo hnoext (.inl rfl) hchk scalar

theorem checkMach_sound
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false) (hcert : LambekProof.ClosedDeadArmBundle p plan)
    (hchk : checkMach p m plan = true) : SoloRefines p m :=
  checkMach_sound_scalar hver hsolo hnoext (.inr hcert) hchk (soloBodies hsolo)

theorem checkMach_sound_plain
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false)
    (hchk : checkMach p m [] = true) : SoloRefines p m :=
  checkMach_sound_scalar_plain hver hsolo hnoext hchk (soloBodies hsolo)

end LambekX86Proof.ValMach

namespace LambekX86Proof
open LambekSpec LambekBackend

theorem checkMach_sound {p : Prog} {m : MSSAProg} {plan : CertLivePlan}
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false) (hcert : LambekProof.ClosedDeadArmBundle p plan)
    (hchk : checkMach p m plan = true) : SoloRefines p m :=
  ValMach.checkMach_sound hver hsolo hnoext hcert hchk

theorem checkMach_sound_plain {p : Prog} {m : MSSAProg}
    (hver : verifyProg p = .ok ()) (hsolo : Solo.Program p)
    (hnoext : p.hasExtern = false)
    (hchk : checkMach p m [] = true) : SoloRefines p m :=
  ValMach.checkMach_sound_plain hver hsolo hnoext hchk

end LambekX86Proof
