import LambekSpec.SoundnessMemPack

namespace LambekSpec

/-- Rely-guarantee contract for opaque external FFI calls.
Vacuously satisfied for every external oracle on a closed program. -/
def ExternContract (p : Prog) (types : ProgTypes) (ext : ExternOracle) : Prop :=
  p.hasExtern = true →
    ∀ (s : ConcState) (c : SchedChoice) (t : ThreadState) (id : Nat)
      (rs : List VReg) (cs : List CapVar) (ds : List VReg) (dcs : List CapVar)
      (σ : CallSubst) (q : NomQuant) (next : Expr) (mmio : MmioOracle) (limit : Nat),
      ConcStateWf p types s → AdmissibleChoice p s c →
      s.threads.find? c.tid = some t →
      t.expr = .call (.extern id) rs cs ds dcs σ q next →
      ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s'

theorem ExternContract.closed {p : Prog} {types : ProgTypes} {ext : ExternOracle}
    (h : p.hasExtern = false) : ExternContract p types ext :=
  fun e => False.elim (by rw [h] at e; cases e)

namespace SoundnessControl
open Verify TypeReplay

variable {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
  {t : ThreadState} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
  {env : Env} {g : ConcGhost} {a : ThreadGhost} {ft : FuncTypes}

def Sound (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (c : SchedChoice) :=
  ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s'

structure Active (p : Prog) (types : ProgTypes) (s : ConcState) (c : SchedChoice)
    (t : ThreadState) (env : Env) (g : ConcGhost) (a : ThreadGhost) (ft : FuncTypes) : Prop where
  wf : ConcStateWf p types s
  choice : AdmissibleChoice p s c
  get : s.threads.find? c.tid = some t
  idx : index p = some env
  valid : ConcGhost.Valid p types s env g
  ghost : g.threads.find? c.tid = some a
  tid : t.tid = c.tid
  bound : c.tid < s.nextTid
  live : t.completed = none
  unjoined : t.joined = false
  thread : ThreadWf p types env s g.log g.pools g.atoms t a
  act : SoundnessEffect.Active p types s.heap g.log g.pools g.atoms t a.toActivation
  ty : types.get t.funcId = some ft
  trace : CheckedExpr env a.func ft a.ctx t.expr
  check : ∃ z, verifyExpr env a.func a.ctx t.expr = some z
  ctrl : ControlMatches env a.func ft a.ctx a.inst t.joins t.joinLoops t.loopTarget
  frames : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms t) t.callStack a.saved
  ret : StackRetWf p t.tid (RetSpec.ofFunc a.func a.inst) a.rootRet a.saved
  prod : worldProduct (a.frameWorld :: a.saved.map (fun f => f.frameWorld)) = some a.threadWorld
  handles : HandleMatches env s g.threads a.toActivation
  saved : ∀ f ∈ a.saved, HandleMatches env s g.threads f.toActivation

theorem selectGiven (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) : ∃ a ft, Active p types s c t env g a ft := by
  have selected := choice
  obtain ⟨_,u,find,_,live,_,_⟩ := selected
  cases get.symm.trans find
  have rel := valid.threads _ (packLogExt_refl _) c.tid
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  cases ghost : g.threads.find? c.tid <;> rw [ghost] at rel
  · cases rel
  cases rel with
  | some pair =>
    obtain ⟨tid,bound,th,hm⟩ := pair
    have body := th.body
    unfold ThreadBodyWf at body
    rw [live] at body
    obtain ⟨uj,act,⟨ft,ty,tr,chk⟩,ctrl,fr,ret,prod⟩ := body
    exact ⟨_,ft,wf,choice,get,idx,valid,ghost,tid,bound,live,uj,th,act,ty,tr,chk,
      ctrl ft ty,fr,ret,prod,(hm live).1,(hm live).2⟩

theorem select (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) : ∃ env g a ft, Active p types s c t env g a ft := by
  obtain ⟨env,g,idx,valid⟩ := wf.model choice.1
  obtain ⟨a,ft,h⟩ := selectGiven wf choice get idx valid
  exact ⟨env,g,a,ft,h⟩

private def Witness (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (env : Env) (g : ConcGhost) (c : SchedChoice) :=
  ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev


private def Preserved (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (env : Env) (g : ConcGhost) (c : SchedChoice) :=
  ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev ∧ s'.heap = s.heap ∧
    ∀ m z, Prov.ProvInv p types env s g m z → s'.status = .running →
      Prov.ProvInv p types env s' g' m z

private theorem Preserved.forget (h : Preserved p types mmio ext limit s env g c) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨_,_,_,run,step,_⟩ := h
  exact ⟨_,_,_,run,step⟩

def Committed (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (env : Env) (g : ConcGhost) (c : SchedChoice)
    (u : ThreadState) (b : ThreadGhost) :=
  ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev ∧ s'.heap = s.heap ∧
    g'.pools = g.pools ∧ g'.atoms = g.atoms ∧ g'.log = g.log ∧
    s'.threads.find? c.tid = some u ∧ g'.threads.find? c.tid = some b ∧
    ∀ k, k ≠ c.tid → s'.threads.find? k = s.threads.find? k ∧
      g'.threads.find? k = g.threads.find? k ∨
      ∃ r, s'.threads.find? k = some r ∧ r.completed ≠ none ∧ r.joined = true

private theorem Committed.forget {u b} (h : Committed p types mmio ext limit s env g c u b) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨_,_,_,run,step,_⟩ := h
  exact ⟨_,_,_,run,step⟩

section
open Prov
variable {s' : ConcState} {g' : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap}

/-- Stack and handle tokens can change the global world. The new separation proof
provides the factor for every surviving frame and pool, including nested packages. -/
theorem controlFrame (act : Active p types s c t env g a ft)
    (inv : ProvInv p types env s g m z) (valid : ConcGhost.Valid p types s' env g')
    (heap : s'.heap = s.heap) (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (log : g'.log = g.log) :
    HeapFrame p s s' g g' m (fun w => Factor w g'.globalWorld) True := by
  have f := inv.sameHeapFrame (s' := s') (g' := g) act.wf.verified act.idx act.valid heap
    rfl rfl rfl (packLogExt_refl _)
  have safe : Factor (poolsW g) g'.globalWorld := by
    unfold poolsW
    rw [← pools,valid.separated.pools]
    exact ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩
  refine ⟨⟨f.schema,f.history,by rw [log]; exact packLogExt_refl _,pools,f.total,safe,
    f.roFactor,f.roots,f.unique,Factor.trans,fun h _ => h,f.stable,
    fun _ => f.byte trivial,fun _ => f.read trivial,?_,?_,f.times⟩,
    fun h => h,f.same,atoms,f.code,f.block,f.statics,f.back,f.both,f.realized,?_⟩
  · unfold RetainsOwned
    rw [heap,pools,atoms,log]
    exact fun _ _ h => h
  · unfold RetainsCaps Decoding.Resources
    rw [heap,pools,atoms,log]
    exact fun _ _ _ _ _ _ _ h => h
  unfold RetainsVisible
  rw [heap,pools,atoms,log]
  exact fun _ _ _ _ h => h

def Actor (p : Prog) (s : ConcState) (g : ConcGhost) (m : Placement.ByteMap)
    (k : Nat) (u : ThreadState) (b : ThreadGhost) :=
  (u.completed = none → RunningProvWithRet p s g m k u b) ∧
  ∀ vs, u.completed = some vs → u.joined = false → CompletedProv p s g m k u b vs

theorem actorMove {k u b} (valid : ConcGhost.Valid p types s' env g')
    (heap : s'.heap = s.heap) (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (log : g'.log = g.log) (gh : g'.threads.find? k = some b) (th : s'.threads.find? k = some u)
    (f : HeapFrame p s s' g g' m (fun w => Factor w g'.globalWorld) True)
    (old : Actor p s g m k u b) : Actor p s' g' m k u b := by
  obtain ⟨_,_,_,_,op⟩ := ConcStateWf.thread_disjoint_world valid gh
  have safe : Factor b.threadWorld g'.globalWorld := ⟨_,op⟩
  constructor
  · intro ready
    obtain ⟨⟨tags,frames⟩,ret⟩ := old.1 ready
    have rel := valid.threads _ (packLogExt_refl _) k
    unfold ConcGhost.ThreadAt at rel
    rw [th,gh] at rel
    obtain ⟨info⟩ := rel
    have body := info.2.2.1.body
    unfold ThreadBodyWf at body
    rw [ready,heap,log,pools,atoms] at body
    obtain ⟨_,wf,_,_,stack,_,prod⟩ := body
    obtain ⟨_,tail,join⟩ := option_bind_some prod
    rw [← info.1] at tags frames ⊢
    exact ⟨⟨f.activation wf tags (f.smaller ⟨_,join⟩ safe),
      f.saved stack frames tail (f.smaller ⟨_,(PCM.op_comm ..).trans join⟩ safe)⟩,ret⟩
  intro vs done waiting
  obtain ⟨⟨ex,vis,_,links,handles⟩,caps,vals⟩ := old.2 vs done waiting
  obtain ⟨vis',vals'⟩ := f.retVals vis vals
  have caps' := f.capList f.live caps safe
  exact ⟨⟨ex,vis',caps'.toCapListVis,fun c h => f.linked (links c h),handles⟩,caps',vals'⟩

private def Result (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (env : Env) (g : ConcGhost) (c : SchedChoice)
    (m : Placement.ByteMap) (z : Placement.MsgMap) :=
  ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev ∧ s'.heap = s.heap ∧
    (s'.status = .running → ProvInv p types env s' g' m z)

private theorem Preserved.result (h : Preserved p types mmio ext limit s env g c)
    (inv : ProvInv p types env s g m z) : Result p types mmio ext limit s env g c m z := by
  obtain ⟨_,_,_,run,step,heap,pres⟩ := h
  exact ⟨_,_,_,run,step,heap,pres _ _ inv⟩

private theorem Committed.lift {u b} (step : Committed p types mmio ext limit s env g c u b)
    (act : Active p types s c t env g a ft) (inv : ProvInv p types env s g m z)
    (tags : Actor p s g m c.tid u b) :
    Result p types mmio ext limit s env g c m z := by
  obtain ⟨s',ev,g',run,ghost,heap,pools,atoms,log,th,gh,other⟩ := step
  refine ⟨_,_,_,run,ghost,heap,fun running => ?_⟩
  have valid := ghost.valid' running
  have f := controlFrame act inv valid heap pools atoms log
  apply f.rebuild act.wf.verified act.idx act.valid valid inv
  intro k tg r hit get
  by_cases eq : k = c.tid
  · subst k
    cases gh.symm.trans hit
    cases th.symm.trans get
    exact .inr (actorMove valid heap pools atoms log gh th f tags)
  rcases other _ eq with ⟨te,ge⟩ | ⟨v,hv,done,joined⟩
  · exact .inl ⟨ge.symm.trans hit,te.symm.trans get⟩
  cases hv.symm.trans get
  exact .inr ⟨fun h => (done h).elim,fun _ _ h => by cases joined.symm.trans h⟩

theorem activeTags (act : Active p types s c t env g a ft)
    (inv : ProvInv p types env s g m z) : RunningProvWithRet p s g m t.tid t a := by
  rw [act.tid]
  obtain ⟨caps,vals,frames,ret⟩ := inv.threads _ _ _ act.ghost act.get act.live
  exact ⟨⟨⟨caps,vals⟩,frames⟩,ret⟩

end

private theorem Witness.sound (act : Active p types s c t env g a ft)
    (proof : Witness p types mmio ext limit s env g c) : Sound p types mmio ext limit s c := by
  obtain ⟨_,_,_,run,step⟩ := proof
  exact ⟨_,_,run,step.toStateWf act.wf.verified act.wf.collected act.idx⟩

def install (s : ConcState) (k : Nat) (u : ThreadState) :=
  {s with threads := s.threads.insert k u}

theorem Active.run (h : Active p types s c t env g a ft) {s₀ u ev}
    (run : Conc.transition p ft mmio ext limit s t c = some (s₀,u,ev)) :
    stepConc p types mmio ext limit s c = .ok (install s₀ c.tid u) ⟨c.tid,ev⟩ := by
  have ne : (c.tid != c.tid) = false := by
    change (!(c.tid == c.tid)) = false
    rw [nat_beq_self]; rfl
  rw [stepConc,h.choice.1,h.get]
  dsimp only
  rw [h.live,h.unjoined,h.tid,ne,h.ty]
  dsimp only
  rw [run]; rfl

theorem Active.terminal (h : Active p types s c t env g a ft) {s₀ u ev}
    (run : Conc.transition p ft mmio ext limit s t c = some (s₀,u,ev))
    (ok : s₀.status ≠ .stuck) (stop : s₀.status ≠ .running) :
    Sound p types mmio ext limit s c :=
  ⟨_,_,h.run run,h.wf.of_terminal ok stop⟩

private theorem Active.terminalPreserved (h : Active p types s c t env g a ft) {status u ev}
    (run : Conc.transition p ft mmio ext limit s t c = some ({s with status},u,ev))
    (ok : status ≠ .stuck) (stop : status ≠ .running)
    (kind : (∃ code, ev = .exit code) ∨ ev = .trap ∨ ev = .ret ∨ ev = .stackOverflow) :
    Preserved p types mmio ext limit s env g c := by
  refine ⟨_,_,g,h.run run,GhostStep.ofTerminal ok stop rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ ne => SortedMap.find?_insert_ne _ _ ne) rfl rfl (Nat.le_refl _)
    (h.valid.heap _ (packLogExt_refl _) h.valid.history).consistent.ordered,rfl,fun _ _ _ h => (stop h).elim⟩
  all_goals rcases kind with ⟨_,rfl⟩ | rfl | rfl | rfl
  all_goals solve
    | (intros; intro eq; cases eq)
    | (rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq)
    | (rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq)

private theorem exitPreserved (h : Active p types s c t env g a ft) {r k} (expr : t.expr = .exit r k) :
    Preserved p types mmio ext limit s env g c := by
  obtain ⟨z,chk⟩ := h.check
  rw [expr,verifyExpr] at chk
  obtain ⟨_,guarded,_⟩ := option_bind_some chk
  have hit : a.ctx.val r = some env.word := by
    by_cases e : a.ctx.val r = some env.word
    · exact e
    rw [Ctx.isV,decide_eq_false e] at guarded
    cases guarded
  obtain ⟨v,reg,sat,_⟩ := h.act.regsSat _ _ hit
  cases v with
  | word code =>
    have val : t.word r = some code := by rw [ThreadState.word,reg]; rfl
    apply h.terminalPreserved (status := .exited code) (u := t) (ev := .exit code)
    · rw [Conc.transition,expr]; dsimp only; rw [val]; rfl
    · intro e; cases e
    · intro e; cases e
    · exact .inl ⟨code,rfl⟩
  | _ => cases sat

private theorem exitGhost (h : Active p types s c t env g a ft) {r k} (expr : t.expr = .exit r k) :
    Witness p types mmio ext limit s env g c :=
  (exitPreserved h expr).forget

theorem exit_sound (h : Active p types s c t env g a ft) {r k} (expr : t.expr = .exit r k) :
    Sound p types mmio ext limit s c :=
  Witness.sound h (exitGhost h expr)

private theorem trapPreserved (h : Active p types s c t env g a ft) {k} (expr : t.expr = .trap k) :
    Preserved p types mmio ext limit s env g c := by
  apply h.terminalPreserved (status := .trapped) (u := t) (ev := .trap)
  · rw [Conc.transition,expr]; rfl
  · intro e; cases e
  · intro e; cases e
  · exact .inr (.inl rfl)

private theorem trapGhost (h : Active p types s c t env g a ft) {k} (expr : t.expr = .trap k) :
    Witness p types mmio ext limit s env g c :=
  (trapPreserved h expr).forget

theorem trap_sound (h : Active p types s c t env g a ft) {k} (expr : t.expr = .trap k) :
    Sound p types mmio ext limit s c :=
  Witness.sound h (trapGhost h expr)


/-! Every verifier edge records its array edits. We replay the primitive
operations, allowing the call graph accumulator to change independently. -/
namespace Checkpoint

private abbrev changeCalls (x : Ctx) (cs : List Nat) := {x with calls := cs}

private def Sim {α} (R : α → α → Prop) (a b : Option α) : Prop :=
  ∀ x, a = some x → ∃ y, b = some y ∧ R x y

private def Same (x y : Ctx) := ∃ cs, y = changeCalls x cs

private def Out (P : Ctx → Prop) (x y : Ctx) := P x ∧ Same x y

private theorem Sim.bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {a b : Option α} {k f : α → Option β} (h : Sim R a b)
    (tail : ∀ x y, R x y → Sim S (k x) (f y)) :
    Sim S (a >>= k) (b >>= f) := by
  intro z run
  obtain ⟨x,hx,hz⟩ := option_bind_some run
  obtain ⟨y,hy,rel⟩ := h _ hx
  rw [hy]
  exact tail x y rel _ hz

private theorem identical {α β : Type} {S : β → β → Prop}
    {a : Option α} {k f : α → Option β} (tail : ∀ x, Sim S (k x) (f x)) :
    Sim S (a >>= k) (a >>= f) := by
  intro z run
  obtain ⟨x,hx,hz⟩ := option_bind_some run
  rw [hx]
  exact tail x _ hz

private theorem ret {P : Ctx → Prop} {x : Ctx} {cs} (p : P x) :
    Sim (Out P) (some x) (some (changeCalls x cs)) :=
  fun _ h => by cases h; exact ⟨_,rfl,p,_,rfl⟩

private theorem dead {α} {R : α → α → Prop} {a} : Sim R none a :=
  fun _ h => nomatch h


private def Track (t x : Ctx) := Ctx.Recorded t x.arrays x.undo

variable {p : Env} {t x : Ctx} {cs : List Nat}

private theorem bindV (ok : Track t x) {i v} :
    Sim (Out (Track t)) (x.bindV i v) ((changeCalls x cs).bindV i v) := by
  intro y run
  refine ⟨_,?_,Ctx.Recorded.bindV ok run,cs,rfl⟩
  obtain ⟨_,h,eq⟩ := option_bind_some run
  cases eq
  unfold Ctx.bindV
  rw [show (changeCalls x cs).vs = x.vs from rfl,h]; rfl

private theorem bindC (ok : Track t x) {i c} :
    Sim (Out (Track t)) (x.bindC i c) ((changeCalls x cs).bindC i c) := by
  intro y run
  refine ⟨_,?_,Ctx.Recorded.bindC ok run,cs,rfl⟩
  obtain ⟨_,h,eq⟩ := option_bind_some run
  cases c <;> try (cases eq; unfold Ctx.bindC; rw [show (changeCalls x cs).cs = x.cs from rfl,h]; rfl)
  obtain ⟨_,g,eq⟩ := option_bind_some eq
  cases eq
  unfold Ctx.bindC
  rw [show (changeCalls x cs).cs = x.cs from rfl,h]
  change ((guard x.top.isNone : Option Unit) >>= _) = _
  rw [g]; rfl

private theorem fresh (ok : Track t x) {q} :
    Sim (Out (Track t)) (x.fresh q) ((changeCalls x cs).fresh q) := by
  unfold Ctx.fresh
  apply identical; intro
  apply identical; intro
  exact ret ok

private def Pair (P : Ctx → Prop) {α} (a b : α × Ctx) :=
  a.1 = b.1 ∧ Out P a.2 b.2

private theorem take {t x} (ok : Track t x) {i cs} :
    Sim (Pair (Track t)) (x.take i) ((changeCalls x cs).take i) := by
  rintro ⟨c,y⟩ get
  refine ⟨(c,changeCalls y cs),?_,rfl,Ctx.Recorded.take ok get,cs,rfl⟩
  obtain ⟨_,h,eq⟩ := option_bind_some get
  unfold Ctx.take
  change x.cap i >>= _ = _
  rw [h]; cases eq; rfl

private theorem useC {t x} (ok : Track t x) {i c cs} :
    Sim (Out (Track t)) (x.useC i c) ((changeCalls x cs).useC i c) := by
  intro y h
  obtain ⟨⟨a,z⟩,hz,eq,rest⟩ := take ok (cs := cs) _ (Ctx.useC_iff.mp h)
  change c = a at eq
  subst a
  exact ⟨z,Ctx.useC_iff.mpr hz,rest⟩

private theorem batch {α} {xs : List α} {P : Ctx → Prop} {x cs}
    {f : Ctx → α → Option Ctx} (ok : P x)
    (each : ∀ {y a cs}, P y → Sim (Out P) (f y a) (f (changeCalls y cs) a)) :
    Sim (Out P) (xs.foldlM f x) (xs.foldlM f (changeCalls x cs)) := by
  induction xs generalizing x cs with
  | nil => exact ret ok
  | cons a xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    apply Sim.bind (each ok)
    rintro y _ ⟨p,_,rfl⟩
    exact ih p

private theorem bindVs {t x} (ok : Track t x) {ids ts cs} :
    Sim (Out (Track t)) (x.bindVs ids ts) ((changeCalls x cs).bindVs ids ts) := by
  unfold Ctx.bindVs
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact bindV h

private theorem bindCs {t x} (ok : Track t x) {ids ts cs} :
    Sim (Out (Track t)) (x.bindCs ids ts) ((changeCalls x cs).bindCs ids ts) := by
  unfold Ctx.bindCs
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact bindC h

private theorem consume {t x} (ok : Track t x) {ids ts cs} :
    Sim (Out (Track t)) (x.consume ids ts) ((changeCalls x cs).consume ids ts) := by
  unfold Ctx.consume
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact useC h

private theorem divideSim (ok : Track t x) {ticket i a b u v} :
    Sim (Out (Track t)) (divide p x ticket i a b u v)
      (divide p (changeCalls x cs) ticket i a b u v) := by
  unfold divide
  apply Sim.bind (take ok)
  rintro ⟨c,y⟩ ⟨d,z⟩ ⟨eq,h,ns,hz⟩
  change c = d at eq
  change z = changeCalls y ns at hz
  change Track t y at h
  subst d z
  apply identical; intro
  apply identical; rintro ⟨_,_⟩
  apply identical; intro
  apply identical; intro
  apply Sim.bind (bindC h)
  rintro _ _ ⟨a,_,rfl⟩
  apply identical; intro
  exact bindC a


private theorem afterTake {α : Type} {S : α → α → Prop} {i}
    {k f : C × Ctx → Option α} (h : Track t x)
    (tail : ∀ c y ns, Track t y → Sim S (k (c,y)) (f (c,changeCalls y ns))) :
    Sim S (x.take i >>= k) ((changeCalls x cs).take i >>= f) := by
  apply Sim.bind (take h)
  rintro ⟨c,y⟩ ⟨d,z⟩ ⟨eq,h,ns,hz⟩
  change c = d at eq
  change z = changeCalls y ns at hz
  subst d z
  exact tail _ _ _ h

private theorem appendSim (ok : Track t x) {ticket i j k} :
    Sim (Out (Track t)) (appendMem p x ticket i j k)
      (appendMem p (changeCalls x cs) ticket i j k) := by
  unfold appendMem
  apply afterTake ok; intro _ _ _ h'
  apply afterTake h'; intro _ _ _ h
  apply identical; intro
  apply identical; rintro ⟨_,_⟩
  apply identical; rintro ⟨_,_⟩
  apply identical; intro
  apply identical; intro
  exact bindC h

private theorem after {α : Type} {S : α → α → Prop} {P : Ctx → Prop}
    {a b : Option Ctx} {k f : Ctx → Option α} (h : Sim (Out P) a b)
    (tail : ∀ y ns, P y → Sim S (k y) (f (changeCalls y ns))) :
    Sim S (a >>= k) (b >>= f) := by
  apply Sim.bind h
  rintro y _ ⟨ok,_,rfl⟩
  exact tail _ _ ok

private theorem phaseSim (ok : Track t x) {b r o i a j} :
    Sim (Out (Track t)) (phase p x b r o i a j)
      (phase p (changeCalls x cs) b r o i a j) := by
  unfold phase
  apply identical; intro v
  split
  · dsimp only
    split <;> apply identical <;> intro <;> apply identical <;> intro <;>
      apply identical <;> intro <;> apply identical <;> intro <;>
      apply after (useC ok) <;> intro _ _ h <;> exact bindC h
  · exact dead

private theorem castSim (ok : Track t x) {u dst ptr i j proofs} :
    Sim (Out (Track t)) (castMem p x u dst ptr i j proofs)
      (castMem p (changeCalls x cs) u dst ptr i j proofs) := by
  unfold castMem
  apply identical; intro
  split
  · apply afterTake ok; intro c _ _ a
    cases c <;> try exact dead
    apply identical; intro
    dsimp only
    split
    case' h_2 => apply identical; intro
    all_goals
      split
      · apply identical; intro
        apply identical; intro
        apply identical; intro
        apply after (bindV a); intro _ _ b
        exact bindC b
      · apply after (bindV a); intro _ _ b
        exact bindC b
  · exact dead

local macro "readArg" : tactic => `(tactic| (apply identical; intro))
local macro "matchArg" : tactic => `(tactic| (readArg; split <;> try exact dead))
local macro "takeArg" h:ident "as" z:ident : tactic =>
  `(tactic| (apply afterTake $h; intro c _ _ $z; cases c <;> try exact dead))

private theorem splitFieldsSim (ok : Track t x) {src o fs ds tag} :
    Sim (Out (Track t)) (splitFields p x src o fs ds tag)
      (splitFields p (changeCalls x cs) src o fs ds tag) := by
  unfold splitFields
  takeArg ok as h
  rename_i ty _ _ _ _
  cases ty <;> try exact dead
  iterate 4 readArg
  exact bindCs h

private theorem joinFieldsSim (ok : Track t x) {u c m fs ds o d ps tag} :
    Sim (Out (Track t)) (joinFields p x u c m fs ds o d ps tag)
      (joinFields p (changeCalls x cs) u c m fs ds o d ps tag) := by
  unfold joinFields
  matchArg
  iterate 4 readArg
  apply after (consume ok); intro _ _ h
  exact bindC h

private theorem ghostSim (ok : Track t x) (op : GhostOp) :
    Sim (Out (Track t)) (Verify.ghost p x op) (Verify.ghost p (changeCalls x cs) op) := by
  cases op <;> unfold Verify.ghost
  case memSplit | reclaimSplit => exact divideSim ok
  case joinMem | joinReclaim => exact appendSim ok
  case splitFields | splitUninitVariant => exact splitFieldsSim ok
  case joinFields | joinVariant => exact joinFieldsSim ok
  case promoteAtomic | demoteAtomic => exact phaseSim ok
  case castMem => exact castSim ok
  case castPosVal =>
    apply identical; rintro ⟨_,_⟩
    readArg; readArg; exact bindV ok
  case castPosCap =>
    apply identical; rintro ⟨_,_⟩
    apply afterTake ok; intro _ _ _ h
    apply identical; rintro ⟨_,_⟩
    readArg; exact bindC h
  case alignWeaken => matchArg; readArg; exact bindV ok
  case alignStep => matchArg; matchArg; readArg; exact bindV ok
  case splitCap =>
    apply afterTake ok; intro _ _ _ h
    iterate 5 readArg
    exact bindCs h
  case joinCap =>
    apply afterTake ok; intro _ _ _ h
    apply afterTake h; intro _ _ _ a
    iterate 5 readArg
    exact bindC a
  case dupImm =>
    apply afterTake ok; intro _ _ _ h
    readArg; exact bindCs h
  case dropImm =>
    apply afterTake ok; intro _ _ _ h
    readArg; exact ret h
  case uninitPad =>
    takeArg ok as h
    rename_i m
    cases m <;> try exact dead
    readArg; exact bindC h
  case poolDestroy =>
    takeArg ok as h
    rename_i m _
    cases m <;> try exact dead
    readArg; exact bindC h
  case dropTag | padUninit | dropMem | emptyMem | redeem =>
    takeArg ok as h
    readArg; exact bindC h
  case uncastMem _ _ k =>
    rcases k with _|⟨a,b⟩
    · matchArg; readArg; exact bindV ok
    · exact castSim ok
  case brandNew =>
    readArg; apply bindC; exact ok
  case dropBrand => takeArg ok as h; exact ret h
  case poolNew =>
    apply after (fresh ok); intro _ _ h
    exact bindC h
  case staticCap => exact bindC ok
  case deposit =>
    matchArg; takeArg ok as h
    readArg
    split
    · readArg
      apply after (bindV h); intro _ _ a
      exact bindC a
    · split <;> try exact dead
      readArg
      apply after (bindV h); intro _ _ a
      exact bindC a
  case reclaimUninit =>
    matchArg; takeArg ok as h
    rename_i _ _ _ _ m
    cases m <;> try exact dead
    readArg; exact bindC h

private theorem packOutSim (ok : Track t x) {pd k ps pv tag slots tok dep owner} :
    Sim (Out (Track t)) (packOut x pd k ps pv tag slots tok dep owner)
      (packOut (changeCalls x cs) pd k ps pv tag slots tok dep owner) := by
  unfold packOut
  readArg
  apply after (fresh ok); intro _ _ a
  apply after (batch a (f := fun z d => z.bindV d (.packTag k ps pv owner)) (fun h => bindV h)); intro _ _ b
  apply after (batch b (α := Nat × Nat) (f := fun z (d,i) => z.bindV d (.packSlot k ps pv i dep owner)) (by rintro _ ⟨_,_⟩ _ h; exact bindV h)); intro _ _ c
  exact batch c (fun h => bindC h)

private theorem dataOutSim (ok : Track t x) {ty ds pk dep owner} :
    Sim (Out (Track t)) (dataOut p x ty ds pk dep owner)
      (dataOut p (changeCalls x cs) ty ds pk dep owner) := by
  unfold dataOut
  split
  · exact bindVs ok
  · readArg; exact packOutSim ok
  · exact dead

private def PackPair (t : Ctx) (a b : List Bool × PackOwner PoolRef × Ctx) :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Out (Track t) a.2.2 b.2.2

private theorem packInSim (ok : Track t x) {pd k ps pv tag slots tok} :
    Sim (PackPair t) (packIn x pd k ps pv tag slots tok)
      (packIn (changeCalls x cs) pd k ps pv tag slots tok) := by
  unfold packIn
  readArg
  dsimp only [Ctx.val,Ctx.cap,changeCalls]
  split
  case' h_3 => cases tok <;> dsimp only <;> try exact dead
  all_goals
    split <;> try exact dead
    try (rename_i he; rw [he])
    readArg; readArg; readArg
    split
    · readArg
      apply after (batch ok (f := fun z c => z.useC c (.packCap k ps pv)) (fun h => useC h))
      intro _ _ a
      intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,a,_,rfl⟩
    · readArg
      try cases tok <;> try exact dead
      readArg
      intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,ok,_,rfl⟩

private theorem afterPack {α : Type} {S : α → α → Prop} {pd k ps pv tag slots tok}
    {f g : List Bool × PackOwner PoolRef × Ctx → Option α} (ok : Track t x)
    (tail : ∀ ds owner y ns, Track t y →
      Sim S (f (ds,owner,y)) (g (ds,owner,changeCalls y ns))) :
    Sim S (packIn x pd k ps pv tag slots tok >>= f)
      (packIn (changeCalls x cs) pd k ps pv tag slots tok >>= g) := by
  apply Sim.bind (packInSim ok)
  rintro ⟨ds,o,y⟩ ⟨es,u,z⟩ ⟨d,r,a,ns,s⟩
  change ds = es at d
  change o = u at r
  change z = changeCalls y ns at s
  subst es u z
  exact tail _ _ _ _ a

private theorem dataInSim (ok : Track t x) {ty vs tok} :
    Sim (Out (Track t)) (dataIn p x ty vs tok) (dataIn p (changeCalls x cs) ty vs tok) := by
  unfold dataIn
  split
  · readArg; exact ret ok
  · split <;> try exact dead
    matchArg; readArg
    apply afterPack ok; intro _ _ _ _ a
    readArg; exact ret a
  · exact dead

private theorem accessSim {α : Type} {S : α → α → Prop} {ptr one cap ts feat out write}
    {f g : E × Bool × PackOwner PoolRef × Ctx → Option α} (ok : Track t x)
    (tail : ∀ ty dep owner y ns, Track t y →
      Sim S (f (ty,dep,owner,y)) (g (ty,dep,owner,changeCalls y ns))) :
    Sim S (access p x ptr one cap ts feat out write >>= f)
      (access p (changeCalls x cs) ptr one cap ts feat out write >>= g) := by
  let R := fun (a b : E × Bool × PackOwner PoolRef × Ctx) =>
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ Out (Track t) a.2.2.2 b.2.2.2
  apply Sim.bind (R := R)
  · unfold access
    apply identical; rintro ⟨_,_,_,_⟩
    readArg; split
    · apply after (useC ok); intro _ _ a
      apply after (bindC a); intro _ _ b
      intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,rfl,b,_,rfl⟩
    · matchArg; readArg; intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,rfl,ok,_,rfl⟩
    · split
      · readArg; intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,rfl,ok,_,rfl⟩
      · split <;> readArg <;> intro _ he <;> cases he <;>
          exact ⟨_,rfl,rfl,rfl,rfl,ok,_,rfl⟩
    · exact dead
  rintro ⟨ty,d,o,y⟩ ⟨ty',d',o',z⟩ ⟨a,b,c,h,ns,s⟩
  change ty = ty' at a
  change d = d' at b
  change o = o' at c
  change z = changeCalls y ns at s
  subst ty' d' o' z
  exact tail _ _ _ _ _ h

private theorem allocSim (ok : Track t x) {c l h a len ptr al} :
    Sim (Out (Track t)) (alloc x c l h a len ptr al)
      (alloc (changeCalls x cs) c l h a len ptr al) := by
  unfold alloc; readArg
  apply after (fresh ok); intro _ _ b
  exact bindVs b

private theorem memorySim (ok : Track t x) (op : MemOp) :
    Sim (Out (Track t)) (memory p x op) (memory p (changeCalls x cs) op) := by
  cases op <;> unfold memory
  case load | take =>
    apply accessSim ok; intro _ _ _ _ _ h
    exact dataOutSim h
  case store | put =>
    apply accessSim ok; intro _ _ _ _ _ h
    exact dataInSim h
  case putTag =>
    matchArg; readArg; readArg
    apply after (useC ok); intro _ _ h
    exact bindC h
  case mkPack =>
    readArg; readArg; readArg
    apply identical; rintro ⟨_,_,_⟩
    readArg
    apply after (consume ok); intro _ _ h
    exact packOutSim h
  case openPack =>
    readArg; split <;> try exact dead
    apply afterPack ok; intro _ _ _ _ b
    dsimp only
    split
    case' h_1 => readArg
    all_goals
      apply identical; rintro ⟨_,_,_⟩
      apply after (fresh b); intro _ _ a
      apply after (bindVs a); intro _ _ d
      apply after (bindVs d); intro _ _ e
      exact bindCs e
  case splitCut | splitIdxPos =>
    matchArg; readArg
    apply after (fresh ok); intro y ns a
    dsimp only [changeCalls]
    split <;> apply bindVs <;> exact a
  case lenJoin => matchArg; matchArg; readArg; exact bindV ok
  case lenBytes => matchArg; readArg; exact bindV ok
  case oneLen => matchArg; exact bindV ok
  case zeroLen => readArg; matchArg <;> exact bindV ok
  case ptrSplit => matchArg; readArg; readArg; exact bindVs ok
  case ptrJoin => matchArg; matchArg; readArg; exact bindV ok
  case ptrField => apply identical; rintro ⟨_,_⟩; exact bindVs ok
  case pushStack =>
    readArg; takeArg ok as a
    apply after (allocSim a); intro _ _ b
    apply bindCs; exact b
  case popStack =>
    takeArg ok as a; readArg
    apply after (useC a); intro _ _ b
    apply after (useC b); intro _ _ c
    exact bindC c
  case freeCell => takeArg ok as a; readArg; exact useC a
  case staticPtr =>
    readArg
    apply after (fresh ok); intro _ _ h
    readArg; exact bindVs h
  case mkFnPtr => readArg; readArg; exact bindV ok
  case mkClosure =>
    unfold closure; matchArg; readArg; split <;> try exact dead
    readArg; split <;> try exact dead
    iterate 5 readArg
    split <;> try exact dead
    readArg; exact bindV ok

private theorem atomOutSim (ok : Track t x) {ty ds pk dep} :
    Sim (Out (Track t)) (atomOut p x ty ds pk dep)
      (atomOut p (changeCalls x cs) ty ds pk dep) := by
  unfold atomOut
  split
  · readArg; exact bindVs ok
  · exact dataOutSim ok

private theorem atomInEq (ok : Track t x) (ty vs) :
    atomIn p x ty vs = atomIn p (changeCalls x cs) ty vs := by
  unfold atomIn
  split
  · rfl
  · have f := dataInSim (p := p) (cs := cs) (ty := ty) (vs := vs) (tok := none) ok
    have r := dataInSim (p := p) (cs := x.calls) (ty := ty) (vs := vs) (tok := none)
      (show Track t (changeCalls x cs) from ok)
    cases a : dataIn p x ty vs none with
    | some y => obtain ⟨_,b,_⟩ := f _ a; rw [b]; rfl
    | none =>
      cases b : dataIn p (changeCalls x cs) ty vs none with
      | none => rfl
      | some z =>
        obtain ⟨y,c,_⟩ := r _ b
        change dataIn p x ty vs none = some y at c
        rw [a] at c; cases c

private theorem effectsSim (ok : Track t x) (op : EffectOp) :
    Sim (Out (Track t)) (effects p x op) (effects p (changeCalls x cs) op) := by
  cases op <;> unfold effects
  case ioEmit | mmioStore | cpuRelax => readArg; exact ret ok
  case mmioLoad => readArg; exact bindV ok
  case atomicLoad => readArg; readArg; exact atomOutSim ok
  case atomicStore =>
    readArg
    dsimp only
    rw [atomInEq (cs := cs) ok]
    readArg; exact ret ok
  case atomicRmw =>
    readArg; readArg
    exact batch ok (fun h => bindV h)
  case atomicCas =>
    readArg
    dsimp only
    rw [atomInEq (cs := cs) ok,atomInEq (cs := cs) ok]
    readArg
    apply after (atomOutSim ok); intro _ _ a
    exact bindV a
  case fence => readArg; readArg; exact bindVs ok
  case atomicWaitEq => readArg; readArg; exact ret ok


private theorem stepSim (ok : Track t x) (op : Instr) :
    Sim (Out (Track t)) (step p x op) (step p (changeCalls x cs) op) := by
  cases op <;> unfold step
  · readArg; exact bindV ok
  · exact ghostSim ok _
  · exact memorySim ok _
  · exact effectsSim ok _


private def ArmsOut (t : Ctx) (a b : Ctx × List Arm) :=
  a.2 = b.2 ∧ Out (Track t) a.1 b.1

private theorem armsRet {arms} (h : Track t x) :
    Sim (ArmsOut t) (some (x,arms)) (some (changeCalls x cs,arms)) :=
  fun _ eq => by cases eq; exact ⟨_,rfl,rfl,h,_,rfl⟩

private theorem openSim (ok : Track t x) {k ps pv tag slots tok specs} :
    Sim (ArmsOut t) (openArms p x k ps pv tag slots tok specs)
      (openArms p (changeCalls x cs) k ps pv tag slots tok specs) := by
  unfold openArms
  readArg; readArg
  apply afterPack ok; intro _ _ _ _ h
  readArg; exact armsRet h

private theorem matchSim (ok : Track t x) {u r o cap specs} :
    Sim (ArmsOut t) (matchArms p x u r o cap specs)
      (matchArms p (changeCalls x cs) u r o cap specs) := by
  unfold matchArms
  matchArg; readArg; readArg
  split
  · matchArg
    apply after (useC ok); intro _ _ h
    readArg; readArg; exact armsRet h
  · readArg; readArg; exact armsRet ok
  · exact dead

private theorem narrowSim (ok : Track t x) {n} (op : NarrowCond) :
    Sim (ArmsOut t) (narrow p x n op) (narrow p (changeCalls x cs) n op) := by
  cases op <;> unfold narrow
  case brHasFeat => exact armsRet ok
  case brSwitch | brLt | brLe | brDivLen | brTakeBytes | brAligned =>
    matchArg; readArg; exact armsRet ok
  case brNz => matchArg <;> first | exact armsRet ok | (readArg; exact armsRet ok)
  case brUnconsLen => matchArg; exact armsRet ok
  case brLtIdx =>
    matchArg; readArg
    apply after (fresh ok); intro _ _ h
    dsimp only [changeCalls]
    split <;> apply after (bindVs (t := t) _) <;>
      first | exact h | (intro _ _ a; exact armsRet a)
  case brAdj => matchArg; matchArg; readArg; exact armsRet ok
  case brPoolCastPod => matchArg; readArg; readArg; exact armsRet ok
  case brAllocCell => readArg; exact armsRet ok
  case brMatch => exact matchSim ok
  case brOpenPack => exact openSim ok
  case brSpawn => readArg; apply armsRet; exact ok

private theorem inputsSim (ok : Track t x) {sig vs ids σ} :
    Sim (Out (Track t)) (inputs x sig vs ids σ) (inputs (changeCalls x cs) sig vs ids σ) := by
  unfold inputs
  readArg; readArg; exact consume ok

private theorem outputsSim (ok : Track t x) {sig vs ids σ q} :
    Sim (Out (Track t)) (outputs x sig vs ids σ q)
      (outputs (changeCalls x cs) sig vs ids σ q) := by
  unfold outputs
  readArg
  apply after (fresh ok); intro _ _ h
  apply after (bindVs (t := t) _)
  · intro _ _ a; readArg; exact bindCs a
  exact h

private theorem callerSim (ok : Track t x) {target vs ids ds es σ q} :
    Sim (Out (Track t)) (caller p x target vs ids ds es σ q)
      (caller p (changeCalls x cs) target vs ids ds es σ q) := by
  unfold caller
  apply identical; rintro ⟨_,_⟩
  apply after (inputsSim ok); intro _ _ h
  apply outputsSim; exact h

private theorem bindPortsSim (ok : Track t x) {vs ids q tc tp} :
    Sim (Out (Track t)) (bindPorts p x vs ids q tc tp)
      (bindPorts p (changeCalls x cs) vs ids q tc tp) := by
  unfold bindPorts
  apply after (fresh ok); intro _ _ h
  readArg
  apply after (batch (P := Track t)
    (f := fun z (i,v) => z.bindV i v) (α := Nat × V) _ _)
  · intro _ _ a
    apply batch a; rintro _ ⟨_,_⟩ _ b; exact bindC b
  · exact h
  · rintro _ ⟨_,_⟩ _ b; exact bindV b

private def Copies (ls : List Arm) :=
  ∀ a ∈ ls, ∃ b ∈ ls, b.shared = false ∧ a.vs = b.vs ∧ a.cs = b.cs

private theorem plainCopies {ls : List Arm} (h : ∀ a ∈ ls, a.shared = false) : Copies ls :=
  fun a m => ⟨a,m,h a m,rfl,rfl⟩

private theorem mappedCopies {α : Type} {xs : List α} {ls : List Arm} {f : α → Option Arm}
    (run : xs.mapM f = some ls) (plain : ∀ x a, f x = some a → a.shared = false) :
    Copies ls := by
  apply plainCopies
  induction xs generalizing ls with
  | nil => cases run; exact fun _ no => nomatch no
  | cons x xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨a,h,run⟩ := option_bind_some run
    obtain ⟨_,r,run⟩ := option_bind_some run
    cases run
    intro b m
    rcases List.mem_cons.mp m with eq|m
    · subst b; exact plain _ _ h
    exact ih r _ m

private theorem armPlain {vs ts cs us q a} (h : armOf vs ts cs us q = some a) :
    a.shared = false := by
  obtain ⟨_,_,h⟩ := option_bind_some h; cases h; rfl

private theorem twoPlain {a b : Arm} (ha : a.shared = false) (hb : b.shared = false) :
    Copies [a,b] := by
  apply plainCopies
  intro u m
  rcases List.mem_cons.mp m with eq|m
  · subst u; exact ha
  rcases List.mem_cons.mp m with eq|m
  · subst u; exact hb
  cases m

theorem narrowCopies {n op y ls} (h : narrow p x n op = some (y,ls)) :
    Copies ls := by
  cases op <;> unfold narrow at h
  case brOpenPack =>
    unfold openArms at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨⟨_,_,_⟩,_,h⟩ := option_bind_some h
    obtain ⟨_,m,h⟩ := option_bind_some h
    cases h
    apply mappedCopies m
    rintro ⟨_,_⟩ _ ha
    dsimp only at ha
    split at ha
    case' h_1 => obtain ⟨_,_,ha⟩ := option_bind_some ha
    all_goals
      obtain ⟨⟨_,_,_⟩,_,ha⟩ := option_bind_some ha
      obtain ⟨_,_,ha⟩ := option_bind_some ha
      exact armPlain ha
  case brMatch =>
    unfold matchArms at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    dsimp only at h
    split at h <;> try cases h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h
    · obtain ⟨_,_,h⟩ := option_bind_some h
      split at h <;> try cases h
      iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,m,h⟩ := option_bind_some h
      cases h
      apply mappedCopies m
      rintro ⟨_,_⟩ _ ha
      obtain ⟨_,_,ha⟩ := option_bind_some ha
      exact armPlain ha
    · obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,m,h⟩ := option_bind_some h
      cases h
      apply mappedCopies m
      rintro ⟨_,_⟩ _ ha
      iterate 2 obtain ⟨_,_,ha⟩ := option_bind_some ha
      cases ha; rfl
    · cases h
  case brHasFeat => cases h; exact twoPlain rfl rfl
  case brSwitch =>
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h <;> try cases h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    exact plainCopies fun _ m => by rw [(List.mem_replicate.mp m).2]
  case brSpawn =>
    obtain ⟨_,spawned,h⟩ := option_bind_some h
    cases h
    iterate 5 obtain ⟨_,_,spawned⟩ := option_bind_some spawned
    cases spawned
    exact twoPlain rfl rfl
  case brLtIdx =>
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h <;> try cases h
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    intro a m
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨_,.head _,rfl,rfl,rfl⟩
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨_,.head _,rfl,rfl,rfl⟩
    cases m
  all_goals
    repeat' first
      | (obtain ⟨_,_,h⟩ := option_bind_some h)
      | (split at h)
      | (cases h <;> exact twoPlain rfl rfl)


def Blank {α : Type} (ar : Array (Option α)) (ps : List (Nat × α)) :=
  (ps.map Prod.fst).Nodup ∧ ∀ k ∈ ps.map Prod.fst, ar[k]? = some none

theorem reserveBlank {α : Type} {ar dst : Array (Option α)} {ps : List (Nat × α)}
    (run : ps.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none)
      ar = some dst) :
    Blank dst ps ∧ (∀ k ∈ ps.map Prod.fst, ar.size ≤ k) ∧
    ∀ k, k < ar.size → dst[k]? = ar[k]? := by
  induction ps generalizing ar with
  | nil => cases run; exact ⟨⟨.nil,fun _ m => nomatch m⟩,(fun _ m => nomatch m),fun _ _ => rfl⟩
  | cons a ps ih =>
    obtain ⟨k,v⟩ := a
    rw [List.foldlM_cons] at run
    obtain ⟨_,edge,rest⟩ := option_bind_some run
    obtain ⟨_,guarded,edge⟩ := option_bind_some edge
    cases edge
    have eq : ar.size = k := by
      cases h : ar.size == k with
      | false => rw [h] at guarded; cases guarded
      | true => exact Nat.beq_eq.mp h
    subst k
    obtain ⟨⟨nd,get⟩,bound,old⟩ := ih rest
    rw [Array.size_push] at bound old
    refine ⟨⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (bound _ m),nd⟩,?_⟩,?_,?_⟩
    · intro k m
      cases m with
      | head => rw [old _ (Nat.lt_succ_self _),Array.getElem?_push_size]
      | tail _ m => exact get _ m
    · intro k m
      cases m with
      | head => exact Nat.le_refl _
      | tail _ m => exact Nat.le_of_lt (bound _ m)
    intro k lt
    rw [old _ (Nat.lt_succ_of_lt lt),Array.getElem?_push_lt lt,Array.getElem?_eq_getElem lt]

private theorem Blank.extend {α : Type} {a b : Array (Option α)} {ps}
    (h : Blank a ps) (le : a.size ≤ b.size) (same : ∀ j, b.getD j none = a.getD j none) :
    Blank b ps := by
  refine ⟨h.1,fun k m => ?_⟩
  obtain ⟨lt,atK⟩ := Array.getElem?_eq_some_iff.mp (h.2 k m)
  have he := same k
  rw [Array.getD,dite_eq_left (Nat.lt_of_lt_of_le lt le),Array.getD,dite_eq_left lt] at he
  exact Array.getElem?_eq_some_iff.mpr ⟨_,he.trans atK⟩

def Space (x : Ctx) (a : Arm) := Blank x.vs a.vs ∧ Blank x.cs a.cs

private theorem Space.extend {x y a} (h : Space x a) (ex : Ctx.Extends x.arrays y.arrays) :
    Space y a := ⟨h.1.extend ex.vs ex.vals,h.2.extend ex.cs ex.caps⟩

private theorem reserveAll {xs : List Arm} {y} (run : xs.foldlM reserve x = some y) :
    Ctx.Extends x.arrays y.arrays ∧ y.undo = x.undo ∧
    ∀ a ∈ xs, a.shared = false → Space y a := by
  induction xs generalizing x with
  | nil => cases run; exact ⟨.refl _,rfl,fun _ m => nomatch m⟩
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨z,edge,run⟩ := option_bind_some run
    obtain ⟨ex,undo,tail⟩ := ih run
    obtain ⟨pre,_,eq,_⟩ := reserve_inv edge
    refine ⟨pre.trans ex,undo.trans eq,?_⟩
    intro b m plain
    cases m with
    | tail _ m => exact tail _ m plain
    | head =>
      apply Space.extend _ ex
      rw [reserve,plain,ite_eq_right (by decide)] at edge
      obtain ⟨_,_,edge⟩ := option_bind_some edge
      obtain ⟨_,v,edge⟩ := option_bind_some edge
      obtain ⟨_,w,edge⟩ := option_bind_some edge
      cases edge
      exact ⟨(reserveBlank v).1,(reserveBlank w).1⟩

private theorem undoSet {α : Type} {ar : Array (Option α)} {i} (e : ar[i]? = some none) (v : α) :
    (ar.setIfInBounds i (some v)).setIfInBounds i none = ar := by
  apply Array.ext (by rw [Array.size_setIfInBounds,Array.size_setIfInBounds])
  intro j l r
  apply Option.some.inj
  rw [← Array.getElem?_eq_getElem l,← Array.getElem?_eq_getElem r,
    Array.getElem?_setIfInBounds,Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
  by_cases eq : i = j
  · subst j; rw [ite_eq_left rfl,ite_eq_left r,e]
  rw [ite_eq_right eq,ite_eq_right eq]

theorem Blank.tail {α : Type} {ar : Array (Option α)} {i v ps}
    (h : Blank ar ((i,v)::ps)) : Blank (ar.setIfInBounds i (some v)) ps := by
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h.1
  refine ⟨nd,fun k m => ?_⟩
  rw [Array.getElem?_setIfInBounds,ite_eq_right (show i ≠ k by
    intro eq; subst k; exact fresh m)]
  exact h.2 k (.tail _ m)

private theorem activateTrack {a y} (space : Space x a) (run : activate x a = some y) :
    Track x y := by
  obtain ⟨ns,_,run⟩ := option_bind_some run
  obtain ⟨z,moves,run⟩ := option_bind_some run
  have move {u : Ctx} {xs : List Nat} (recorded : Track x u) (sp : Space u a)
      (steps : xs.foldlM (fun z i => do return (← z.take i).2) u = some z) :
      Track x z ∧ Space z a := by
    induction xs generalizing u with
    | nil => cases steps; exact ⟨recorded,sp⟩
    | cons k ks ih =>
      rw [List.foldlM_cons] at steps
      obtain ⟨_,edge,rest⟩ := option_bind_some steps
      obtain ⟨⟨cap,w⟩,op,edge⟩ := option_bind_some edge
      cases edge
      apply ih (Ctx.Recorded.take recorded op) _ rest
      refine ⟨by rw [Ctx.take_preserves_vs op]; exact sp.1,sp.2.1,fun j m => ?_⟩
      rw [(Ctx.take_inv op).2.1,Array.getElem?_setIfInBounds]
      split
      · rename_i eq; subst j; obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (sp.2.2 _ m); rw [ite_eq_left lt]
      exact sp.2.2 j m
  obtain ⟨recorded,sv,sc⟩ := move (u := {x with names := ns, stackPos := a.stackPos ++ x.stackPos, undo := []}) Ctx.Recorded.start space moves
  cases run
  let valStep := fun (z : Ctx) ((i,t) : Nat × V) =>
    let nonempty := match t with
      | .isOne _ l h | .idx _ l h | .ltPos l h => (l,h)::z.nonempty
      | _ => z.nonempty
    {z with vs := z.vs.setIfInBounds i (some t), undo := .val i :: z.undo, nonempty}
  let capStep := fun (z : Ctx) ((i,t) : Nat × C) =>
    {z with cs := z.cs.setIfInBounds i (some t), undo := .cap i none :: z.undo, live := z.live+1}
  have vals {u : Ctx} {ps} (r : Track x u) (sp : Blank u.vs ps) :
      Track x (ps.foldl valStep u) ∧ (ps.foldl valStep u).cs = u.cs := by
    induction ps generalizing u with
    | nil => exact ⟨r,rfl⟩
    | cons a ps ih =>
      obtain ⟨i,v⟩ := a
      have e := sp.2 i (.head _)
      apply ih (u := valStep u (i,v)) _ sp.tail
      unfold Track; dsimp only [valStep,Ctx.arrays]; apply Ctx.Recorded.val r
      · rw [Array.size_setIfInBounds]; obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp e; exact lt
      dsimp only [Ctx.restore,Ctx.arrays,valStep]
      rw [undoSet e]; exact .refl _
  have caps {u : Ctx} {ps} (r : Track x u) (sp : Blank u.cs ps) :
      Track x (ps.foldl capStep u) := by
    induction ps generalizing u with
    | nil => exact r
    | cons a ps ih =>
      obtain ⟨i,v⟩ := a
      have e := sp.2 i (.head _)
      apply ih (u := capStep u (i,v)) _ sp.tail
      unfold Track; dsimp only [capStep,Ctx.arrays]; apply Ctx.Recorded.cap r
      · rw [Array.size_setIfInBounds]; obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp e; exact lt
      dsimp only [Ctx.restore,Ctx.arrays,capStep]
      rw [undoSet e]; exact .refl _
  obtain ⟨r,eq⟩ := vals recorded sv
  exact caps (u := a.vs.foldl valStep z) r (by rw [eq]; exact sc)


private theorem transferTrack {y port vs ids w} (ok : Track t x)
    (run : transfer x port vs ids w = some y) : Track t y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,result,_⟩ := consume ok (cs := []) _ run
  exact result

private theorem completeTrack {y port vs ids w} (ok : Track t x)
    (run : complete x port vs ids w = some y) : Track t y := by
  obtain ⟨_,h,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact transferTrack ok h

private theorem tailTrack (ok : Track t x) {f y target vs ids σ w} (run : tail p f x target vs ids σ w = some y) :
    Track t y := by
  unfold tail at run
  dsimp only at run
  split at run
  · cases run
  obtain ⟨⟨sig,fs⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨z,ins,run⟩ := option_bind_some run
  obtain ⟨_,_,ins⟩ := option_bind_some ins
  obtain ⟨_,_,ins⟩ := option_bind_some ins
  obtain ⟨_,_,result,_⟩ := consume ok (cs := []) _ ins
  iterate 8 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact result



theorem portsTrack {y vs ids q tc tp}
    (bind : bindPorts p x vs ids q tc tp = some y) (ok : Track t x) : Track t y := by
  obtain ⟨_,_,h,_⟩ := bindPortsSim (cs := []) ok _ bind
  exact h

mutual
theorem recordExpr {f : Func} (e : Expr) {t x y : Ctx} (ok : Track t x)
    (run : verifyExpr p f x e = some y) : Track t y := by
  cases e <;> rw [verifyExpr] at run
  case step op next =>
    obtain ⟨_,edge,run⟩ := option_bind_some run
    obtain ⟨_,_,h,_⟩ := stepSim ok op (cs := []) _ edge
    exact recordExpr next h run
  case call _ _ _ _ _ _ _ next =>
    obtain ⟨_,edge,run⟩ := option_bind_some run
    obtain ⟨_,_,h,_⟩ := callerSim ok (cs := []) _ edge
    exact recordExpr next h run
  case threadJoin _ _ _ _ _ next =>
    obtain ⟨⟨c,z⟩,edge,run⟩ := option_bind_some run
    cases c <;> try cases run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,out,run⟩ := option_bind_some run
    have old : Track t z := Ctx.Recorded.take ok edge
    obtain ⟨_,_,h,_⟩ := outputsSim old (cs := []) _ out
    exact recordExpr next h run
  case jp _ _ _ _ body cont =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    obtain ⟨_,edge,run⟩ := option_bind_some run
    have h := portsTrack (t := x) bind Ctx.Recorded.start
    have r := recordExpr body h edge
    apply recordExpr cont _ run
    exact Ctx.Recorded.reserve ok (Ctx.Recorded.restore_all r (.refl _))
  case loop _ _ _ _ _ _ body =>
    obtain ⟨_,done,run⟩ := option_bind_some run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    have old := completeTrack ok done
    have h := portsTrack (t := t) bind old
    exact recordExpr body h run
  case branch cond arms =>
    obtain ⟨⟨z,ls⟩,n,run⟩ := option_bind_some run
    obtain ⟨u,res,run⟩ := option_bind_some run
    obtain ⟨_,_,_,hz,_⟩ := narrowSim ok cond (cs := []) _ n
    obtain ⟨ex,undo,slots⟩ := reserveAll res
    apply recordArms arms (x := u) _ _ run
    · unfold Track; rw [undo]; exact Ctx.Recorded.reserve hz ex
    intro a m
    obtain ⟨b,mb,plain,v,c⟩ := narrowCopies n a m
    unfold Space; rw [v,c]; exact slots b mb plain
  case jmp | contLoop =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact completeTrack ok run
  case tailCall => exact tailTrack ok run
  case ret =>
    obtain ⟨_,edge,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact transferTrack ok edge
  case exit | trap =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact Ctx.Recorded.take ok (Ctx.useC_iff.mp run)

private theorem recordArms {f : Func} (es : List Expr) {t x y : Ctx} {ls : List Arm}
    (ok : Track t x) (slots : ∀ a ∈ ls, Space x a)
    (run : verifyArms p f x es ls = some y) : Track t y := by
  cases es with
  | nil => cases ls <;> rw [verifyArms] at run <;> cases run; exact ok
  | cons e es =>
    cases ls with
    | nil => rw [verifyArms] at run <;> first | cases run | (intros; contradiction)
    | cons a ls =>
      rw [verifyArms] at run
      obtain ⟨_,act,run⟩ := option_bind_some run
      obtain ⟨z,edge,run⟩ := option_bind_some run
      have r := recordExpr e (activateTrack (slots _ (.head _)) act) edge
      have ex : Ctx.Extends x.arrays (z.unwind x.toScope x.undo).arrays :=
        Ctx.Recorded.restore_all r (.refl _)
      exact recordArms es (x := z.unwind x.toScope x.undo) (Ctx.Recorded.reserve ok ex)
        (fun _ m => Space.extend (slots _ (.tail _ m)) ex) run
end

theorem restore {f : Func} {y z : Ctx} {vs ids q tc tp body}
    (bind : bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []}
      vs ids q tc tp = some y)
    (run : verifyExpr p f y body = some z) (scope prev) :
    Ctx.Extends x.arrays (z.unwind scope prev).arrays := by
  have h := portsTrack (t := x) bind Ctx.Recorded.start
  exact Ctx.Recorded.restore_all (recordExpr body h run) (.refl _)

/-- All reservations are above the incoming capability floor, including the
second use of the shared result of a three-way index comparison. -/
private theorem levels {xs : List Arm} {y} (run : xs.foldlM reserve x = some y) :
    y.toScope = x.toScope ∧ ∀ a ∈ xs, a.shared = false →
      ∀ k ∈ a.cs.map Prod.fst, x.cs.size ≤ k := by
  induction xs generalizing x with
  | nil => cases run; exact ⟨rfl,fun _ m => nomatch m⟩
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨z,edge,run⟩ := option_bind_some run
    obtain ⟨eq,tail⟩ := ih run
    obtain ⟨ex,scope,_⟩ := reserve_inv edge
    refine ⟨eq.trans scope,?_⟩
    intro b m plain k hit
    cases m with
    | tail _ m => exact Nat.le_trans ex.cs (tail _ m plain _ hit)
    | head =>
      rw [reserve,plain,ite_eq_right (by decide)] at edge
      iterate 2 obtain ⟨_,_,edge⟩ := option_bind_some edge
      obtain ⟨_,cs,_⟩ := option_bind_some edge
      exact (reserveBlank cs).2.1 _ hit

structure Selected (p : Env) (f : Func) (ft : FuncTypes) (x : Ctx) (a : Arm)
    (u y : Ctx) (e : Expr) : Prop where
  arrays : Ctx.Extends x.arrays u.arrays
  scope : u.toScope = x.toScope
  space : Space u a
  lower : ∀ k ∈ a.cs.map Prod.fst, x.cs.size ≤ k
  edge : activate u a = some y
  trace : CheckedExpr p f ft y e
  check : ∃ z, verifyExpr p f y e = some z

private theorem atArm {f ft es ls n a} (tr : CheckedArms p f ft x es ls)
    (ex : Ctx.Extends t.arrays x.arrays) (sc : x.toScope = t.toScope)
    (slots : ∀ a ∈ ls, Space x a ∧ ∀ k ∈ a.cs.map Prod.fst, t.cs.size ≤ k)
    (hit : listGet ls n = some a) :
    ∃ u y e, listGet es n = some e ∧ Selected p f ft t a u y e := by
  induction n generalizing es ls x with
  | zero =>
    cases tr with
    | nil => cases hit
    | cons _ edge trace check _ =>
      cases hit
      exact ⟨_,_,_,rfl,ex,sc,(slots _ (.head _)).1,(slots _ (.head _)).2,edge,trace,_,check⟩
  | succ n ih =>
    cases tr with
    | nil => cases hit
    | @cons _ e _ _ _ _ z _ edge _ check tail =>
      have recd := recordExpr e (activateTrack (slots _ (.head _)).1 edge) check
      have ext : Ctx.Extends x.arrays (z.unwind x.toScope x.undo).arrays :=
        Ctx.Recorded.restore_all recd (.refl _)
      exact ih tail (ex.trans ext) sc (fun b m =>
        ⟨Space.extend (slots b (.tail _ m)).1 ext,(slots b (.tail _ m)).2⟩) hit

theorem selected {f ft es cond y ls n a}
    (tr : CheckedExpr p f ft x (.branch cond es))
    (run : narrow p x es.length cond = some (y,ls))
    (hit : listGet ls n = some a) :
    ∃ u z e, listGet es n = some e ∧ Selected p f ft y a u z e := by
  obtain ⟨_,_,_,r,_,rs,_,arms⟩ := tr.branch_inv
  cases r.symm.trans run
  obtain ⟨ex,_,space⟩ := reserveAll rs
  obtain ⟨sc,low⟩ := levels rs
  apply atArm arms ex sc _ hit
  intro b mem
  obtain ⟨d,m,no,vs,cs⟩ := narrowCopies run b mem
  unfold Space
  rw [vs,cs]
  exact ⟨space d m no,low d m no⟩

end Checkpoint

variable {x y : Ctx} {i : Inst}

theorem allOk {α : Type} {xs : List α} {P : α → Bool} (run : xs.all P = true) :
    ∀ a ∈ xs, P a = true := by
  intro a m
  induction m with
  | head => exact (Bool.and_eq_true_iff.mp run).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp run).2

theorem passed {b : Bool} {v} (h : (guard b : Option Unit) = some v) : b = true := by
  cases b <;> first | rfl | cases h

private theorem valuePorts {vs : ValPorts} (wf : CtxWf x)
    (ok : ∀ a ∈ vs, a.2.closedIn x.names = true)
    (run : vs.foldlM (fun z (k,v) => z.bindV k v) x = some y) :
    CtxWf y ∧ y.liveCaps = x.liveCaps ∧ y.joins = x.joins ∧ y.loop = x.loop ∧ y.names = x.names ∧
    (vs.map Prod.fst).Nodup ∧ (∀ r ∈ vs.map Prod.fst, x.vs.size ≤ r) ∧
    (∀ r v, (r,v) ∈ vs → y.val r = some v) ∧
    (∀ r v, x.val r = some v → y.val r = some v) ∧
    ∀ r v, y.val r = some v → (r,v) ∈ vs ∨ x.val r = some v := by
  induction vs generalizing x with
  | nil =>
    cases run
    exact ⟨wf,rfl,rfl,rfl,rfl,.nil,(fun _ m => nomatch m),(fun _ _ m => nomatch m),
      fun _ _ h => h,fun _ _ h => .inr h⟩
  | cons kv vs ih =>
    obtain ⟨k,v⟩ := kv
    rw [List.foldlM_cons] at run
    obtain ⟨z,h,hz⟩ := option_bind_some run
    have wz := Ctx.bindV_wf wf h (ok _ (.head _))
    have same : z.names = x.names ∧ z.joins = x.joins ∧ z.loop = x.loop := by
      obtain ⟨_,_,q⟩ := option_bind_some h
      cases q; exact ⟨rfl,rfl,rfl⟩
    obtain ⟨yw,c,j,l,n,nd,low,bound,prev,get⟩ :=
      ih wz (fun a m => by rw [same.1]; exact ok _ (.tail _ m)) hz
    obtain ⟨key,_,cs,fl,_⟩ := Ctx.bindV_inv h
    rw [Ctx.bindV_size h] at low
    subst k
    refine ⟨yw,?_,j.trans same.2.1,l.trans same.2.2,n.trans same.1,
      List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (low _ m),nd⟩,?_,?_,?_,?_⟩
    · rw [c]; unfold Ctx.liveCaps Ctx.cap; rw [fl,cs]
    · intro r m
      cases m with
      | head => exact Nat.le_refl _
      | tail _ m => exact Nat.le_of_lt (low _ m)
    · intro r t m
      cases m with
      | head => exact prev _ _ (Ctx.bindV_val_same h)
      | tail _ m => exact bound _ _ m
    · intro r t hr
      have ne : r ≠ x.vs.size := by
        intro e; subst r
        rw [Ctx.val,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_refl _)] at hr
        cases hr
      exact prev _ _ ((Ctx.bindV_val_ne h ne).trans hr)
    intro r t hr
    rcases get r t hr with mem | he
    · exact .inl (.tail _ mem)
    by_cases ne : r = x.vs.size
    · subst r; rw [Ctx.bindV_val_same h] at he; cases he; exact .inl (.head _)
    · exact .inr ((Ctx.bindV_val_ne h ne).symm.trans he)

private theorem capPorts {x y : Ctx} {cs : CapPorts} (wf : CtxWf x)
    (run : cs.foldlM (fun z (k,c) => z.bindC k c) x = some y) :
    CtxWf y ∧ y.liveCaps.Perm (cs ++ x.liveCaps) ∧ y.joins = x.joins ∧
      y.loop = x.loop ∧ y.vs = x.vs ∧ y.names = x.names := by
  induction cs generalizing x with
  | nil => cases run; exact ⟨wf,.refl _,rfl,rfl,rfl,rfl⟩
  | cons kc cs ih =>
    obtain ⟨k,c⟩ := kc
    rw [List.foldlM_cons] at run
    obtain ⟨z,h,hz⟩ := option_bind_some run
    obtain ⟨yw,perm,j,l,vs,n⟩ := ih (Ctx.bindC_wf wf h) hz
    rw [Ctx.bindC_liveCaps h wf.floor] at perm
    have same : z.joins = x.joins ∧ z.loop = x.loop ∧ z.names = x.names := by
      obtain ⟨_,_,q⟩ := option_bind_some h
      dsimp only at q
      split at q
      · obtain ⟨_,_,q⟩ := option_bind_some q
        cases q; exact ⟨rfl,rfl,rfl⟩
      · cases q; exact ⟨rfl,rfl,rfl⟩
    exact ⟨yw,perm.trans (List.perm_cons_append_cons _ (.refl _)).symm,
      j.trans same.1,l.trans same.2.1,vs.trans (Ctx.bindC_inv h).2.2.1,n.trans same.2.2⟩

theorem perms {xs ys : CapPorts} (h : xs.Perm ys) :
    (xs.map Prod.snd).Perm (ys.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap _ _ _
  | trans _ _ l r => exact .trans l r


private theorem targetBody {vs cs q tc tp f body}
    (wf : CtxWf x) (empty : x.liveCaps = [])
    (cl : ∀ r v, x.val r = some v → v.closedIn x.names = true)
    (bind : bindPorts env x vs cs q tc tp = some y)
    (trace : CheckedExpr env f ft y body) (chk : ∃ z, verifyExpr env f y body = some z) :
    TargetBody env f ft x (ports vs cs q tc tp) (vs.map Prod.fst,body) y ∧ y.loop = x.loop := by
  obtain ⟨u,fr,bind⟩ := option_bind_some bind
  obtain ⟨_,valid,bind⟩ := option_bind_some bind
  obtain ⟨v,hv,hc⟩ := option_bind_some bind
  let z := {u with names := {u.names with stackCells := tc ++ u.names.stackCells},
                   stackPos := tp ++ u.stackPos}
  have wz : CtxWf z := by
    have w := Ctx.fresh_wf wf fr
    exact ⟨w.floor,w.count,w.top,w.closed⟩
  have base : z.vs = x.vs ∧ z.liveCaps = x.liveCaps ∧ z.joins = x.joins ∧ z.loop = x.loop := by
    obtain ⟨_,_,a⟩ := option_bind_some fr
    obtain ⟨_,_,a⟩ := option_bind_some a
    cases a; exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨vo,co⟩ := Bool.and_eq_true_iff.mp (passed valid)
  have closed : ∀ a ∈ vs, a.2.closedIn z.names = true := by
    rintro ⟨r,t⟩ m; exact (Bool.and_eq_true_iff.mp (allOk vo _ m)).1
  obtain ⟨wv,lv,jv,ov,nv,nd,_,atV,old,get⟩ := valuePorts wz closed hv
  obtain ⟨wy,perm,jy,oy,vy,ny⟩ := capPorts wv hc
  rw [lv,base.2.1,empty,List.append_nil] at perm
  have vals (k) : y.val k = v.val k := by rw [Ctx.val,vy]; rfl
  have outer (k) : z.val k = x.val k := by rw [Ctx.val,base.1]; rfl
  have inc := ScopeIncl.fresh fr
  have sub : ScopeIncl x.names z.names := ⟨inc.noms,inc.pos,inc.shares⟩
  have wide0 := (SoundnessMemPack.Opening.scopeOf fr).1
  have wide : SoundnessMemPack.Opening.Wider x.names z.names := ⟨wide0.names,wide0.pos,wide0.shares⟩
  refine ⟨⟨vs,rfl,rfl,fun r t m => (vals r).trans (atV r t m),wy,perms perm,trace,chk,nd,?_,?_,
    fun r t h => (vals r).trans (old _ _ ((outer r).trans h)),?_,?_,jy.trans (jv.trans base.2.2.1)⟩,
    oy.trans (ov.trans base.2.2.2)⟩
  · intro r t h
    rw [ny,nv]
    rcases get _ _ ((vals r).symm.trans h) with m|hit
    · exact closed _ m
    exact wide.val (cl _ _ ((outer _).symm.trans hit))
  · intro k c h
    rw [ny,nv]
    exact (Bool.and_eq_true_iff.mp (allOk co (k,c) (perm.subset (Ctx.mem_liveCaps.mpr h)))).1
  · intro r t h ne
    rcases get _ _ ((vals r).symm.trans h) with m|hit
    · exact False.elim (ne (mem_map_of_mem Prod.fst m))
    have src := (outer _).symm.trans hit
    exact ⟨src,cl _ _ src⟩
  · refine ⟨u,fr,?_,?_⟩
    · rw [ny,nv]; exact ⟨id,id,id⟩
    rw [ny,nv]; exact sub

open SoundnessEffect (replaceGhost replace_find replace_sep)

private theorem updateHandles {u : ThreadState} {k} {b : Activation}
    (join : u.joined = false) (y i) (old : HandleMatches env s g.threads b) :
    HandleMatches env (install s k u) (replaceGhost g k y i).threads b := by
  intro r v fn σ cap
  obtain ⟨j,d,ag,sig,nom,get,ga,live,child,ret⟩ := old r v fn σ cap
  by_cases eq : j = k
  · subst j
    refine ⟨k,u,{ag with ctx := y,inst := i},sig,nom,SortedMap.find?_insert_same ..,?_,
      join,child,ret⟩
    rw [replace_find,ga,Option.map_some,ite_eq_left rfl]
  refine ⟨j,d,ag,sig,nom,(SortedMap.find?_insert_ne _ _ eq).trans get,?_,live,child,ret⟩
  rw [replace_find,ga,Option.map_some,ite_eq_right eq]

private theorem extendAct {h log l pools atoms tid frame fid regs cur eff stk b}
    (act : ActivationWf p types h log pools atoms tid frame fid regs cur eff stk b)
    (le : PackLogExt log l) :
    ActivationWf p types h l pools atoms tid frame fid regs cur eff stk b := by
  refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,act.realizes,?_,
    act.resources.mono_log le (fun _ z => z.mono_log le),act.linked,act.stack⟩
  intro r v get
  obtain ⟨_,hit,sat,vis⟩ := act.regsSat _ _ get
  exact ⟨_,hit,sat.mono_log le,vis.mono_log le⟩

private theorem extendFrames {h log l pools atoms fs gs}
    (frames : ListMatches (FrameWf p types env h log pools atoms t) fs gs)
    (le : PackLogExt log l) :
    ListMatches (FrameWf p types env h l pools atoms t) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact frames
  | cons f fs ih =>
    cases gs with
    | nil => exact frames
    | cons b gs =>
      obtain ⟨fr,tail⟩ := frames
      exact ⟨⟨extendAct fr.saved le,fr.control,fr.readable,fr.acquired,fr.resumedLink,fr.verified⟩,
        ih tail⟩

/-- Only the expression, lexical targets and register file change along local control edges. -/
def redirect (t : ThreadState) (e : Expr) (regs : RegEnv) (deps : RegDep t.acqView)
    (joins : SortedMap JoinId JoinTarget) (loops : SortedMap JoinId (Option JoinTarget))
    (loop : Option JoinTarget) :=
  {t with expr := e,regs,deps,joins,joinLoops := loops,loopTarget := loop}

private theorem Active.commitExact {e regs deps joins loops loop}
    (h : Active p types s c t env g a ft)
    (act : ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId regs
      t.curView (fun r => t.curView.join (deps.get r)) t.hwStack {a.toActivation with ctx := y, inst := i})
    (trace : CheckedExpr env a.func ft y e) (check : ∃ z, verifyExpr env a.func y e = some z)
    (ctrl : ControlMatches env a.func ft y i joins loops loop)
    (ret : StackRetWf p t.tid (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (hm : HandleMatches env s g.threads {a.toActivation with ctx := y,inst := i}) :
    GhostStep p types s env g c (install s c.tid (redirect t e regs deps joins loops loop))
      (replaceGhost g c.tid y i) ⟨c.tid,.pure⟩ := by
  let u := redirect t e regs deps joins loops loop
  let b := {a with ctx := y, inst := i}
  let g' := replaceGhost g c.tid y i
  have ga : g'.threads.find? c.tid = some b := by
    unfold g'
    rw [replace_find,h.ghost,
      Option.map_some,ite_eq_left rfl]
  have other {k} (ne : k ≠ c.tid) : g'.threads.find? k = g.threads.find? k := by
    unfold g'; rw [replace_find]
    cases g.threads.find? k <;> first | rfl | rw [Option.map_some,ite_eq_right ne]
  have transport (d) := updateHandles (k := c.tid) (g := g) (env := env) (s := s)
    (b := d) (u := u) h.unjoined y i
  have th : g'.threads = g.threads.insert c.tid b := by
    apply SortedMap.ext
    intro k
    by_cases eq : k = c.tid
    · subst k; rw [ga,SortedMap.find?_insert_same]
    rw [other eq,SortedMap.find?_insert_ne _ _ eq]
  refine GhostStep.ofSameWorld ?_ h.choice.1 h.ghost rfl
    (fun _ e => nomatch e) (fun _ e => nomatch e) (fun _ _ _ e => nomatch e)
    (fun _ _ _ _ e => nomatch e) (fun _ _ e => nomatch e) ?atomicW ?atomicR
    (fun _ _ _ _ _ e => nomatch e) rfl th rfl
    (fun _ _ => h.live) rfl rfl (packLogExt_refl _) rfl rfl (Nat.le_refl _)
    (h.valid.heap _ (packLogExt_refl _) h.valid.history).consistent.ordered
  case atomicW =>
    rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
  case atomicR =>
    rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
  have threads := SoundnessPureGhost.unchanged_valid h.valid (fun _ ne => other ne) transport
  refine ⟨h.valid.history,replace_sep h.valid.separated _ _ _,?_,?_,
    threads ?_ rfl rfl⟩
  · intro k obj msg look mem matchesObj
    rcases h.valid.atomicWitness k obj msg look mem matchesObj with ⟨j,v,bg,d,hv,hb,slot,ts,rel⟩ | loan
    · left
      by_cases eq : j = c.tid
      · subst j
        cases h.get.symm.trans hv
        cases h.ghost.symm.trans hb
        exact ⟨_,u,b,d,SortedMap.find?_insert_same ..,ga,slot,ts,rel⟩
      exact ⟨j,v,bg,d,(SortedMap.find?_insert_ne _ _ eq).trans hv,(other eq).trans hb,slot,ts,rel⟩
    exact .inr loan
  · intro l le ok
    have heap := h.valid.heap l le ok
    exact ⟨heap.toFreshKeys.insert (u := u) h.get rfl,heap.consistent,heap.code,heap.history,
      heap.heap,heap.loans,heap.atomic,heap.atomicSlots,heap.positive,heap.water,heap.fence,heap.sc,
      heap.sliceInitBound,heap.fieldOriginsBound,heap.featSound⟩
  · intro l le
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? _) _
    rw [SortedMap.find?_insert_same,ga]
    have v := h.thread.views
    refine .some ⟨h.tid,h.bound,⟨⟨v.release,v.current,v.acquire,v.readable⟩,h.thread.used,?_⟩,
      fun _ => ⟨transport _ hm,fun f m => transport _ (h.saved f m)⟩⟩
    unfold ThreadBodyWf
    rw [show u.completed = none from h.live]
    have fr : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms u) u.callStack b.saved := by
      have old := h.frames
      change ListMatches _ t.callStack a.saved
      generalize t.callStack = fs, a.saved = gs at old ⊢
      induction fs generalizing gs with
      | nil => cases gs <;> exact old
      | cons f fs ih =>
        cases gs with
        | nil => exact old
        | cons d gs =>
          obtain ⟨wf,rest⟩ := old
          exact ⟨⟨wf.saved,wf.control,wf.readable,wf.acquired,wf.resumedLink,wf.verified⟩,ih gs rest⟩
    refine ⟨h.unjoined,extendAct act le,⟨ft,h.ty,trace,check⟩,?_,extendFrames fr le,ret,h.prod⟩
    intro ft' ty
    cases h.ty.symm.trans ty
    exact ctrl


private theorem Active.commit {e regs deps joins loops loop}
    (h : Active p types s c t env g a ft)
    (run : Conc.transition p ft mmio ext limit s t c =
      some (s,redirect t e regs deps joins loops loop,.pure))
    (act : ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId regs
      t.curView (fun r => t.curView.join (deps.get r)) t.hwStack {a.toActivation with ctx := y, inst := i})
    (trace : CheckedExpr env a.func ft y e) (check : ∃ z, verifyExpr env a.func y e = some z)
    (ctrl : ControlMatches env a.func ft y i joins loops loop)
    (ret : StackRetWf p t.tid (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (hm : HandleMatches env s g.threads {a.toActivation with ctx := y,inst := i})
    (tags : ∀ m z, Prov.ProvInv p types env s g m z →
      Prov.ActivationProv p s g m t.tid t.frameId t.curView (fun r => t.curView.join (deps.get r))
        regs {a.toActivation with ctx := y,inst := i} ∧
      Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved) :
    Preserved p types mmio ext limit s env g c := by
  let u := redirect t e regs deps joins loops loop
  let b := {a with ctx := y,inst := i}
  let g' := replaceGhost g c.tid y i
  have ghost := h.commitExact act trace check ctrl ret hm
  refine ⟨_,_,g',h.run run,ghost,rfl,?_⟩
  intro m z inv live
  have f := inv.sameHeapFrame (s' := install s c.tid u) (g' := g') h.wf.verified h.idx h.valid
    rfl rfl rfl rfl (packLogExt_refl _)
  apply inv.ofSameHeap h.wf.verified h.idx h.valid (ghost.valid' live) rfl rfl rfl rfl (packLogExt_refl _)
  intro k tg r gh th
  by_cases eq : k = c.tid
  · subst k
    have ga : g'.threads.find? c.tid = some b := by
      unfold g'
      rw [replace_find,h.ghost,Option.map_some,ite_eq_left rfl]
    cases ga.symm.trans gh
    cases (show (install s c.tid u).threads.find? c.tid = some u from
      SortedMap.find?_insert_same ..).symm.trans th
    obtain ⟨av,sr⟩ := tags _ _ inv
    obtain ⟨_,tail,_⟩ := option_bind_some h.prod
    have actor : Actor p (install s c.tid u) g' m t.tid u b :=
      ⟨fun _ => ⟨⟨f.activation act av trivial,
        f.saved h.frames (activeTags h inv).1.2 tail trivial⟩,sr⟩,
        fun _ e => by cases h.live.symm.trans e⟩
    rw [h.tid] at actor
    exact .inr actor
  have other := ghost.other k eq (fun e => nomatch e) (fun e => nomatch e)
  exact .inl ⟨other.1.symm.trans gh,(SortedMap.find?_insert_ne _ _ eq).symm.trans th⟩

private def resetCaps (x : Ctx) : Ctx :=
  {x with floor := x.cs.size, top := none, live := 0, undo := []}

private theorem reset_empty (x : Ctx) : (resetCaps x).liveCaps = [] := by
  cases eq : (resetCaps x).liveCaps with
  | nil => rfl
  | cons a xs =>
    obtain ⟨k,c⟩ := a
    have cap := Ctx.mem_liveCaps.mp (show (k,c) ∈ (resetCaps x).liveCaps by rw [eq]; exact .head _)
    obtain ⟨le,lt⟩ := Ctx.cap_bounds cap
    exact False.elim (Nat.not_lt_of_ge le lt)

private theorem reset_wf (w : CtxWf x) : CtxWf (resetCaps x) := by
  refine ⟨Nat.le_refl _,by rw [reset_empty]; rfl,?_,w.closed⟩
  intro k
  constructor
  · intro e; cases e
  rintro ⟨le,d,sv,cap⟩
  exact False.elim (Nat.not_lt_of_ge le (Ctx.cap_bounds cap).2)

private theorem targetRebase {x x' y : Ctx} {f port target}
    (tb : TargetBody env f ft x port target y)
    (vs : x'.vs = x.vs) (ns : x'.names = x.names) (pk : x'.nextPack = x.nextPack)
    (js : x'.joins = x.joins) : TargetBody env f ft x' port target y := by
  obtain ⟨ps,a,b,c,d,e,g,h,k,l,m,n,o,⟨u,run,sub,inc⟩,j⟩ := tb
  refine ⟨ps,a,b,c,d,e,g,h,k,l,m,?_,?_,?_,j.trans js.symm⟩
  · intro r v hv; apply n; rw [Ctx.val,← vs]; exact hv
  · intro r v hv ne; rw [Ctx.val,vs,ns]; exact o _ _ hv ne
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  obtain ⟨_,ext,eq⟩ := option_bind_some run
  cases eq
  refine ⟨{x' with names := _, nextPack := x'.nextPack + port.ex.packs.length},?_,sub,?_⟩
  · unfold Ctx.fresh
    rw [pk,ns,guarded,ext]; rfl
  rw [ns]; exact inc

private theorem jpPreserved (h : Active p types s c t env g a ft) {j ps cs q body cont}
    (expr : t.expr = .jp j ps cs q body cont) : Preserved p types mmio ext limit s env g c := by
  have tr := h.trace
  obtain ⟨z,run⟩ := h.check
  rw [expr] at tr run
  obtain ⟨y,b,tc,tp,rfl,rfl,bind,_,trace,checked,agree,next⟩ := tr.jp_inv
  rw [verifyExpr] at run
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  have fresh : a.ctx.joins.get j = none := by
    have e := passed guarded
    cases hit : a.ctx.joins.get j <;> first | rfl | rw [hit] at e; cases e
  dsimp only at run
  rw [bind] at run
  obtain ⟨_,eq,run⟩ := option_bind_some run
  cases eq
  rw [checked] at run
  let port := ports ps cs q (if a.ctx.names.stackCells.isEmpty then [] else q.cells)
    (if a.ctx.stackPos.isEmpty then [] else q.pos)
  let new := {a.ctx with joins := a.ctx.joins.put j port}
  let dest := b.unwind new.toScope a.ctx.undo
  let target : JoinTarget := (ps.map Prod.fst,body)
  obtain ⟨tb,lp⟩ := targetBody (reset_wf h.act.context) (reset_empty _) h.act.valsClosed
    bind trace ⟨_,checked⟩
  have push := ControlMatches.pushJoin (j := j) (port := port) (target := target) h.ctrl fresh
    (targetRebase tb rfl rfl rfl rfl) lp
  have ex : Ctx.Extends a.ctx.arrays dest.arrays := Checkpoint.restore bind checked _ _
  have vals (k) : dest.val k = a.ctx.val k := ex.vals k
  have caps (k) : dest.cap k = a.ctx.cap k := by
    change (if k < a.ctx.floor then none else dest.arrays.2.getD k none) = _
    rw [ex.caps]; rfl
  have w : CtxWf new := ⟨h.act.context.floor,h.act.context.count,h.act.context.top,h.act.context.closed⟩
  have st : ScopeStep new a.inst dest a.inst :=
    ⟨fun r _ hit => (vals r).trans hit,.refl _,(InstStable.refl ..).keeps⟩
  apply h.commit (y := dest) (i := a.inst) (e := cont) (regs := t.regs) (deps := t.deps)
    (joins := t.joins.insert j target) (loops := t.joinLoops.insert j t.loopTarget)
    (loop := t.loopTarget) _ _ next ⟨z,run⟩ (.step push st rfl rfl) h.ret
  · intro k v fn σ get
    exact h.handles k v fn σ ((caps _).symm.trans get)
  · intro m z inv
    obtain ⟨⟨⟨tags,values⟩,_⟩,ret⟩ := activeTags h inv
    refine ⟨⟨?_,fun r v x hit => values r v x ((vals r).symm.trans hit)⟩,ret⟩
    dsimp only
    rw [Ctx.Extends.liveCaps (x := a.ctx) (y := dest) ex rfl]
    exact tags
  · rw [Conc.transition,expr]; rfl
  have old := h.act
  refine ⟨old.func,⟨ft,h.ty,agree⟩,Ctx.Extends.wf (x := new) (y := dest) ex rfl w,
    fun r v hit => old.valsClosed _ _ ((vals r).symm.trans hit),
    fun k c hit => old.capsClosed _ _ ((caps k).symm.trans hit),old.realizes,
    fun r v hit => old.regsSat _ _ ((vals r).symm.trans hit),?_,
    fun k c hit => old.linked _ _ ((caps k).symm.trans hit),?_,?_,?_⟩
  · have eq := Ctx.Extends.liveCaps (x := a.ctx) (y := dest) ex rfl
    dsimp only
    rw [eq]; exact old.resources
  · exact fun k _ _ hit => old.stack.1 _ _ _ ((caps k).symm.trans hit)
  · exact fun k _ _ _ _ _ _ _ _ hit => old.stack.2.1 _ _ _ _ _ _ _ _ _ ((caps k).symm.trans hit)
  intro d loc n get
  obtain ⟨k,c,l,u,al,prev,last,hit,nom⟩ := old.stack.2.2 _ _ _ get
  exact ⟨k,c,l,u,al,prev,last,(caps k).trans hit,nom⟩

private theorem jpGhost (h : Active p types s c t env g a ft) {j ps cs q body cont}
    (expr : t.expr = .jp j ps cs q body cont) : Witness p types mmio ext limit s env g c :=
  (jpPreserved h expr).forget

theorem jp_sound (h : Active p types s c t env g a ft) {j ps cs q body cont}
    (expr : t.expr = .jp j ps cs q body cont) : Sound p types mmio ext limit s c :=
  Witness.sound h (jpGhost h expr)


namespace Transfer
open SoundnessMemPack
variable {j : Inst} {σ : CallSubst} {w : ExistsWits} {h : ViewHeap}
  {cur eff : View} {tid frame : Nat}

private def overrideMap {α β : Type} (base : SortedMap Nat β) (f : α → Option β) :
    List (Nat × α) → SortedMap Nat β
  | [] => base
  | (n,a)::xs =>
    let tail := overrideMap base f xs
    match f a with
    | none => tail.erase n
    | some v => tail.insert n v

private theorem overridden {α β : Type} (base : SortedMap Nat β) (f : α → Option β)
    (xs : List (Nat × α)) (k : Nat) :
    (overrideMap base f xs).find? k =
      match xs.lookup k with | none => base.find? k | some a => f a := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨n,b⟩ := a
    rw [overrideMap,List.lookup_cons]
    by_cases eq : k = n
    · subst k; rw [nat_beq_self]; dsimp only
      cases f b with
      | none => exact SortedMap.find?_erase_same (overrideMap base f xs) n
      | some v => exact SortedMap.find?_insert_same (overrideMap base f xs) n v
    rw [show (k == n) = false from Bool.eq_false_iff.mpr (fun e => eq (Nat.beq_eq.mp e))]
    cases f b with
    | none => exact (SortedMap.find?_erase_ne _ eq).trans ih
    | some v => exact (SortedMap.find?_insert_ne _ _ eq).trans ih

def pull (i : Inst) (σ : CallSubst) : Inst :=
  ⟨⟨overrideMap i.noms.cell (i.evalNom .cell) σ.cells,
    overrideMap i.noms.pool i.poolId σ.pools,
    overrideMap i.noms.brand (i.evalNom .brand) σ.brands,
    overrideMap i.noms.pack (i.evalNom .pack) σ.packs,
    overrideMap i.noms.handle (i.evalNom .handle) σ.handles,i.noms.stack⟩,
    overrideMap i.pos i.evalPos σ.pos,overrideMap i.shares i.evalShare σ.shares⟩

theorem realizes (i : Inst) (w : ExistsWits) : i.Realizes (pull i w.toCallSubst) w.toCallSubst := by
  apply ExistsWits.realizes
  · intro c
    change i.evalNom .cell ((w.cells.lookup c).getD c) = (overrideMap _ _ w.cells).find? c
    rw [overridden]; cases w.cells.lookup c <;> rfl
  · intro c
    change i.evalNom .pack ((w.packs.lookup c).getD c) = (overrideMap _ _ w.packs).find? c
    rw [overridden]; cases w.packs.lookup c <;> rfl
  · intro c
    change i.evalNom .handle ((w.handles.lookup c).getD c) = (overrideMap _ _ w.handles).find? c
    rw [overridden]; cases w.handles.lookup c <;> rfl
  · intro c
    change i.poolId ((PoolRef.var c).subst w.pools) = (overrideMap _ _ w.pools).find? c
    rw [overridden,PoolRef.subst]; cases w.pools.lookup c <;> first | rfl | exact Inst.poolId_var ..
  · intro c
    change _ = (overrideMap i.pos i.evalPos w.pos).find? c
    rw [overridden]
    cases w.pos.lookup c with
    | some => rfl
    | none =>
      change i.evalPos (.var c) = _
      rw [Inst.evalPos]; dsimp only [PosExpr.baseVar]; cases i.pos.find? c <;> rfl
  · rfl
  · rfl

private theorem absent {α} {xs : List (Nat × α)} {k} (m : k ∉ xs.map Prod.fst) :
    xs.lookup k = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.lookup_cons]
    split
    · rename_i e; exact False.elim (m (List.mem_cons.mpr (.inl (Nat.beq_eq.mp e))))
    exact ih (fun h => m (.tail _ h))

theorem stable {base opened : Ctx} (fr : base.fresh w.domain = some opened) (i : Inst) :
    InstStable base.names i (pull i w.toCallSubst) := by
  have fresh := Opening.fresh fr
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · intro sort k m
    have ne := (fresh.names sort).2 k m
    cases sort <;> first | rfl | skip
    all_goals
      dsimp only [Inst.evalNom,pull,NomMap.get,ExistsWits.toCallSubst]
      rw [overridden,absent ne]
  intro k m
  change _ = (overrideMap i.pos i.evalPos w.pos).find? k
  rw [overridden,absent (fresh.positions.2 _ m)]

private theorem refAt {ps k pv e} (rel : i.Realizes j σ) :
    DomLogRefAt g.pools eff g.log i k (ps.map (PoolRef.subst σ.pools)) (σ.substPack pv) e ↔
      DomLogRefAt g.pools eff g.log j k ps pv e := by
  unfold DomLogRefAt; rw [rel.pack,rel.pools]

private theorem visibleSat {ty z} (vis : ValVisible p h g.pools g.atoms g.log i cur eff ty z)
    (sat : ConcValSat p h.raw g.pools g.log i ty z) : ValSat p h.raw g.log i ty z := by
  cases ty with
  | packSlot =>
    obtain ⟨e,ref,eq,_⟩ := vis
    exact ⟨e,ref.toLogRef,eq⟩
  | packTag =>
    cases z <;> try contradiction
    obtain ⟨e,ref,eq,_⟩ := vis
    exact ⟨e,ref.toLogRef,eq,(by obtain ⟨_,_,_,lt⟩ := sat; exact lt)⟩
  | _ => exact sat

theorem good {ty z} (rel : i.Realizes j σ) :
    GoodVal p g h i cur eff (σ.substVal ty) z ↔ GoodVal p g h j cur eff ty z := by
  have val := rel.valSat p h.raw g.log ty z
  suffices (GoodVal p g h i cur eff (σ.substVal ty) z ↔ GoodVal p g h j cur eff ty z) ∨
      (ValVisible p h g.pools g.atoms g.log i cur eff (σ.substVal ty) z ↔
        ValVisible p h g.pools g.atoms g.log j cur eff ty z) by
    rcases this with ok|vis
    · exact ok
    exact ⟨fun ⟨s,v⟩ => ⟨(val.mp (visibleSat v s)).toConc,vis.mp v⟩,
      fun ⟨s,v⟩ => ⟨(val.mpr (visibleSat v s)).toConc,vis.mpr v⟩⟩
  cases ty <;> try exact .inr Iff.rfl
  case closure pr sid idx xs =>
    left
    constructor
    · apply liftClosure (rel.poolId pr).symm
      intro r k mem
      obtain ⟨⟨q,n⟩,m,eq⟩ := mem_map_elim mem
      cases eq
      exact ⟨q,m,(rel.poolId q).symm⟩
    apply liftClosure (rel.poolId pr)
    intro r k mem
    exact ⟨_,mem_map_of_mem (fun z => (PoolRef.subst σ.pools z.1,z.2)) mem,rel.poolId r⟩
  case ptr ty own l u =>
    right
    cases own <;> cases z <;> try exact Iff.rfl
    rename_i pr dep loc off
    change (∃ pid stop et, i.poolId (pr.subst σ.pools) = some pid ∧
      i.evalPos (l.substPos σ.pos) = some off ∧ i.evalPos (u.substPos σ.pos) = some stop ∧
      resolveElem i.poolId (σ.substElem ty) = some et ∧ _) ↔ _
    rw [rel.poolId,rel.position,rel.position,rel.elem]; exact Iff.rfl
  case packTag k ps pv owner =>
    right
    cases owner <;> cases z <;> try exact Iff.rfl
    all_goals
      dsimp only [CallSubst.substVal,ValVisible,PackOwner.mapPool]
      apply exists_congr; intro e
      apply and_congr (refAt rel)
      first | exact Iff.rfl | (dsimp only [PackOwner.mapPool]; rw [rel.poolId])
  case packSlot k ps pv n dep owner =>
    right
    cases owner <;> dsimp only [CallSubst.substVal,ValVisible,PackOwner.mapPool]
    all_goals
      apply exists_congr; intro e
      apply and_congr (refAt rel)
      first | exact Iff.rfl | (dsimp only [PackOwner.mapPool]; rw [rel.poolId])


private theorem link {c d} (rel : i.Realizes j σ) (sub : σ.substCap c = some d) :
    CapLinked p.wordWidth h g.pools g.atoms i cur d ↔ CapLinked p.wordWidth h g.pools g.atoms j cur c := by
  cases c <;> rw [CallSubst.substCap] at sub
  case poolCap =>
    obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; dsimp only [CapLinked]; rw [rel.poolId]
  case poolDead =>
    cases sub; dsimp only [CapLinked]; rw [rel.poolId]
  case reclaim _ ty _ _ _ m =>
    obtain ⟨n,sm,sub⟩ := option_bind_some sub
    cases sub
    dsimp only [CapLinked]
    rw [rel.poolId,rel.range,rel.elem]
    apply exists_congr; intro pid
    apply exists_congr; intro pe
    apply exists_congr; intro et
    apply exists_congr; intro r
    have same := (rel.mode sm).2
    cases m <;> cases n <;> cases eq : pe.mode <;> try exact Iff.rfl
    all_goals solve
      | cases same.mp rfl
      | cases same.mpr rfl
      | (cases ty <;> try exact Iff.rfl <;> repeat apply and_congr Iff.rfl
         all_goals exact ⟨(fun h => nomatch h),fun h => nomatch h⟩)
  case atomic ty _ _ _ _ =>
    obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub
    dsimp only [CapLinked]
    rw [rel.range]
    cases ty <;> try exact Iff.rfl
    dsimp only [AtomicTy.mapPool]; rw [rel.pools]; exact Iff.rfl
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; exact Iff.rfl

private def Plain : C → Prop
  | .reclaim _ _ _ _ _ (.read _) => False
  | _ => True

private theorem plain {c d} (sub : σ.substCap c = some d) : Plain d ↔ Plain c := by
  cases c <;> rw [CallSubst.substCap] at sub
  case reclaim _ _ _ _ _ m =>
    cases m with
    | uninit => cases sub; exact Iff.rfl
    | read r =>
      change ((r.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases eq : r.subst σ.shares <;> rw [eq] at sub <;> cases sub
      exact Iff.rfl
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; exact Iff.rfl

abbrev Resource (p : Prog) (g : ConcGhost) (h : ViewHeap) :=
  CapVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)

private theorem flatBack {c d u} (rel : i.Realizes j σ) (sub : σ.substCap c = some d)
    (den : denoteFlatCap p.wordWidth i tid frame d = some u) (sat : FlatSat p h.raw i d)
    (lk : CapLinked p.wordWidth h g.pools g.atoms i cur d) (ok : Plain d) :
    Resource p g h tid frame cur j c u := by
  obtain ⟨e,eq⟩ := rel.flat p h.raw tid frame sub
  exact .flat (eq.symm.trans den) (e.mp sat) ((link rel sub).mp lk) ((plain sub).mp ok)

def Literal (p : Prog) : C → Prop
  | .mem t _ _ _ (.read m) | .reclaim _ t _ _ _ (.read m) =>
    t.isCopy p.schema p.packs = false → m = .share .one
  | _ => True

private theorem copyEq (σ : CallSubst) (p : Prog) (t : E) :
    (σ.substElem t).isCopy p.schema p.packs = t.isCopy p.schema p.packs := by
  cases t <;> rfl

theorem capBack {c d u} (rel : i.Realizes j σ) (sub : σ.substCap c = some d)
    (lit : Literal p c ∨ σ.shares = [])
    (sat : Resource p g h tid frame cur i d u) :
    Resource p g h tid frame cur j c u := by
  have flat := flatBack (p := p) (h := h) (g := g) (tid := tid) (frame := frame)
    (cur := cur) (u := u) rel sub
  have denEq := (rel.flat p h.raw tid frame sub).2
  cases c <;> rw [CallSubst.substCap] at sub
  case mem t c l hi m =>
    cases m with
    | uninit => cases sub; cases sat with | flat a b d e => exact flat a b d e
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares with
      | none => rw [hm] at sub; cases sub
      | some n =>
        rw [hm] at sub; cases sub
        have span := rel.span p h.raw t c l hi
        cases sat with
        | flat a b d e => exact flat a b d e
        | copy sp cp mode elems =>
          refine .copy ((span _ _).mp sp) ((copyEq _ _ _).symm.trans cp) ?_ elems
          rw [ByteRange.readWorld,← (rel.read hm).1]; exact mode
        | own sp lin elems op =>
          have nc := (copyEq σ p t).symm.trans lin
          have eq : m = .share .one := by
            rcases lit with lit|empty
            · exact lit nc
            rw [empty,ReadPerm.subst_nil] at hm; exact Option.some.inj hm
          subst m
          exact .own ((span _ _).mp sp) nc elems op
  case reclaim _ t c l hi m =>
    cases m with
    | uninit => cases sub; cases sat with | flat a b d e => exact flat a b d e
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares with
      | none => rw [hm] at sub; cases sub
      | some n =>
        rw [hm] at sub; cases sub
        have span := rel.span p h.raw t c l hi
        cases sat with
        | flat a b d e => exact flat a b d e
        | reclaimCopy den pid pe mode sp cp elems seen apart =>
          exact .reclaimCopy (denEq.symm.trans den) ((rel.poolId _).symm.trans pid)
            pe mode ((span _ _).mp sp) ((copyEq _ _ _).symm.trans cp) elems seen apart
        | reclaimOwn den pid pe mode sp lin elems seen vis =>
          have nc := (copyEq σ p t).symm.trans lin
          have eq : m = .share .one := by
            rcases lit with lit|empty
            · exact lit nc
            rw [empty,ReadPerm.subst_nil] at hm; exact Option.some.inj hm
          subst m
          exact .reclaimOwn (denEq.symm.trans den)
            ((rel.poolId _).symm.trans pid) pe mode ((span _ _).mp sp) nc elems seen vis
  case packCap =>
    cases sub
    cases sat with
    | flat a b d e => exact flat a b d e
    | packCap ref sat lin caps own => exact .packCap ((rel.logRef _ _ _ _ _).mp ref) sat lin caps own
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub
    cases sat with | flat a b d e => exact flat a b d e



-- Keep the tagged resource tree intact through substitution. In particular a
-- package keeps its original arm instantiation and recursive payload proof.
section
open Prov
variable {bm : Placement.ByteMap}

private theorem valTag {ty z} (rel : i.Realizes j σ) :
    ValProv p s g bm i cur eff (σ.substVal ty) z ↔ ValProv p s g bm j cur eff ty z := by
  cases ty <;> try exact Iff.rfl
  case closure pr sid idx xs =>
    constructor
    · apply SoundnessMemPack.closureTag (rel.poolId pr).symm
      intro r k mem
      obtain ⟨⟨q,n⟩,m,eq⟩ := mem_map_elim mem
      cases eq
      exact ⟨q,m,(rel.poolId q).symm⟩
    apply SoundnessMemPack.closureTag (rel.poolId pr)
    intro r k mem
    exact ⟨_,mem_map_of_mem (fun z => (PoolRef.subst σ.pools z.1,z.2)) mem,rel.poolId r⟩
  case ptr ty own l u =>
    cases own <;> cases z <;> try exact Iff.rfl
    rename_i pr dep loc off
    dsimp only [CallSubst.substVal,ValProv,ValProvWith]
    rw [← rel.poolId,← rel.position,← rel.position,← rel.elem]
    exact Iff.rfl
  case packTag k ps pv owner | packSlot k ps pv _ _ owner =>
    cases owner <;> cases z <;> try exact Iff.rfl
    all_goals
      dsimp only [CallSubst.substVal,ValProv,ValProvWith,PackOwner.mapPool]
      first | rw [← rel.pack,← rel.poolId] | rw [← rel.pack]
      exact Iff.rfl

private def Other : C → Prop
  | .mem _ _ _ _ (.read _) | .reclaim _ _ _ _ _ (.read _)
  | .tagTok _ _ _ _ _ _ _ (.read _) | .packCap .. => False
  | _ => True

private theorem otherEq {c d} (sub : σ.substCap c = some d) : Other d ↔ Other c := by
  cases c <;> rw [CallSubst.substCap] at sub
  case mem _ _ _ _ m | reclaim _ _ _ _ _ m | tagTok _ _ _ _ _ _ _ m =>
    cases m with
    | uninit => cases sub; exact Iff.rfl
    | read r =>
      change ((r.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases eq : r.subst σ.shares <;> rw [eq] at sub <;> cases sub
      exact Iff.rfl
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; exact Iff.rfl

private theorem otherTag {c u} (den : denoteFlatCap p.wordWidth i tid frame c = some u)
    (sat : FlatSat p s.heap.raw i c) (lk : CapLinked p.wordWidth s.heap g.pools g.atoms i cur c)
    (ok : Other c) : TagCapLive p s g bm tid frame cur i c u := by
  apply TagCapWith.other den sat lk
  cases c <;> try exact ok
  all_goals cases ‹MemPerm› <;> exact ok

private theorem tagBack {c d u} (rel : i.Realizes j σ) (sub : σ.substCap c = some d)
    (lit : Literal p c ∨ σ.shares = [])
    (sat : TagCapLive p s g bm tid frame cur i d u) :
    TagCapLive p s g bm tid frame cur j c u := by
  obtain ⟨eq,denEq⟩ := rel.flat p s.heap.raw tid frame sub
  have flat := fun den sat lk ok => otherTag (s := s) (g := g) (bm := bm) (cur := cur)
    (u := u) (denEq.symm.trans den) (eq.mp sat) ((link rel sub).mp lk) ((otherEq sub).mp ok)
  cases c <;> rw [CallSubst.substCap] at sub
  case mem t c l hi m =>
    cases m with
    | uninit => cases sub; cases sat with | other a b d e => exact flat a b d e
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares with
      | none => rw [hm] at sub; cases sub
      | some n =>
        rw [hm] at sub; cases sub
        have span := rel.span p s.heap.raw t c l hi
        cases sat with
        | other a b d e => exact flat a b d e
        | memCopy sp cp mode elems =>
          refine .memCopy ((span _ _).mp sp) ((copyEq _ _ _).symm.trans cp) ?_ elems
          rw [ByteRange.readWorld,← (rel.read hm).1]; exact mode
        | memOwn sp lin elems op =>
          have nc := (copyEq σ p t).symm.trans lin
          have eq : m = .share .one := by
            rcases lit with lit|empty
            · exact lit nc
            rw [empty,ReadPerm.subst_nil] at hm; exact Option.some.inj hm
          subst m
          exact .memOwn ((span _ _).mp sp) nc elems op
  case reclaim _ t c l hi m =>
    cases m with
    | uninit => cases sub; cases sat with | other a b d e => exact flat a b d e
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares with
      | none => rw [hm] at sub; cases sub
      | some n =>
        rw [hm] at sub; cases sub
        have span := rel.span p s.heap.raw t c l hi
        cases sat with
        | other a b d e => exact flat a b d e
        | reclaimCopy den pid pe mode sp cp elems seen apart =>
          exact .reclaimCopy (denEq.symm.trans den) ((rel.poolId _).symm.trans pid)
            pe mode ((span _ _).mp sp) ((copyEq _ _ _).symm.trans cp) elems seen apart
        | reclaimOwn den pid pe mode sp lin elems seen vis =>
          have nc := (copyEq σ p t).symm.trans lin
          have eq : m = .share .one := by
            rcases lit with lit|empty
            · exact lit nc
            rw [empty,ReadPerm.subst_nil] at hm; exact Option.some.inj hm
          subst m
          exact .reclaimOwn (denEq.symm.trans den)
            ((rel.poolId _).symm.trans pid) pe mode ((span _ _).mp sp) nc elems seen vis
  case tagTok k l c lo hi off n mode =>
    cases mode with
    | uninit => cases sub; cases sat with | other a b d e => exact flat a b d e
    | read m =>
      change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
      cases hm : m.subst σ.shares <;> rw [hm] at sub <;> cases sub
      cases sat with
      | other _ _ _ bad => cases bad
      | tag den fs lk br bytes pl =>
        exact .tag (denEq.symm.trans den) (eq.mp fs) trivial
          ((rel.range _ _ _).symm.trans br) bytes pl
  case packCap =>
    cases sub
    cases sat with
    | other a b d e => exact flat a b d e
    | pack ref sat lin caps own entry => exact .pack ((rel.logRef _ _ _ _ _).mp ref) sat lin caps own entry
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub
    cases sat with | other a b d e => exact flat a b d e


private theorem tagFwd {c d u} (rel : i.Realizes j σ) (sub : σ.substCap c = some d)
    (sat : TagCapLive p s g bm tid frame cur j c u) :
    TagCapLive p s g bm tid frame cur i d u := by
  obtain ⟨eq,denEq⟩ := rel.flat p s.heap.raw tid frame sub
  cases sat with
  | other den f lk ok =>
    apply otherTag (denEq.trans den) (eq.mpr f) ((link rel sub).mpr lk) ((otherEq sub).mpr ?_)
    cases c <;> try exact ok
    all_goals cases ‹MemPerm› <;> exact ok
  | @tag _ _ _ c l hi _ _ m _ _ den fs lk br bytes pl =>
    change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
    cases hm : m.subst σ.shares <;> rw [hm] at sub <;> cases sub
    exact .tag (denEq.trans den) (eq.mpr fs) trivial ((rel.range c l hi).trans br) bytes pl
  | @memCopy _ t c l hi m r et _ sp cp mode elems =>
    change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
    cases hm : m.subst σ.shares <;> rw [hm] at sub <;> cases sub
    refine .memCopy ((rel.span p s.heap.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans cp) ?_ elems
    rw [ByteRange.readWorld,(rel.read hm).1]; exact mode
  | @memOwn _ t c l hi _ _ _ _ sp lin elems op =>
    cases sub
    exact .memOwn ((rel.span p s.heap.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans lin) elems op
  | @reclaimCopy _ pr t c l hi m r et _ _ _ _ den pid pe mode sp cp elems seen apart =>
    change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
    cases hm : m.subst σ.shares <;> rw [hm] at sub <;> cases sub
    exact .reclaimCopy (denEq.trans den) ((rel.poolId _).trans pid) pe mode
      ((rel.span p s.heap.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans cp) elems seen apart
  | @reclaimOwn _ pr t c l hi _ _ _ _ _ _ _ _ den pid pe mode sp lin elems seen vis =>
    cases sub
    exact .reclaimOwn (denEq.trans den) ((rel.poolId _).trans pid) pe mode
      ((rel.span p s.heap.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans lin) elems seen vis
  | pack ref sat lin caps own entry =>
    cases sub
    exact .pack ((rel.logRef _ _ _ _ _).mpr ref) sat lin caps own entry


private theorem tagList {cs ds : List C} {world} (rel : i.Realizes j σ)
    (sub : cs.mapM σ.substCap = some ds) :
    (TagCapListLive p s g bm tid frame cur j cs world →
      TagCapListLive p s g bm tid frame cur i ds world) ∧
    ((∀ c ∈ cs, Literal p c ∨ σ.shares = []) →
      TagCapListLive p s g bm tid frame cur i ds world →
      TagCapListLive p s g bm tid frame cur j cs world) := by
  induction cs generalizing ds world with
  | nil =>
    cases sub
    exact ⟨fun h => by cases h; exact .nil,fun _ h => by cases h; exact .nil⟩
  | cons c cs ih =>
    rw [Verify.mapM_cons] at sub
    obtain ⟨d,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    cases sub
    constructor
    · intro tags
      cases tags with
      | cons a b op => exact .cons (tagFwd rel hd a) ((ih tl).1 b) op
    intro lit tags
    cases tags with
    | cons a b op =>
      exact .cons (tagBack rel hd (lit _ (.head _)) a) ((ih tl).2 (fun _ m => lit _ (.tail _ m)) b) op

private def Tagged (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (cur : View) (i : Inst) (vs : List V) (zs : List RawVal) (effs : List View) :=
  ListMatches (fun ty ve => ValProv p s g bm i cur ve.2 ty ve.1) vs (zs.zip effs)

private theorem substTags {vs zs effs} (rel : i.Realizes j σ) :
    Tagged p s g bm cur i (vs.map σ.substVal) zs effs ↔ Tagged p s g bm cur j vs zs effs := by
  unfold Tagged
  generalize zs.zip effs = xs
  induction vs generalizing xs with
  | nil => cases xs <;> exact Iff.rfl
  | cons v vs ih =>
    cases xs with
    | nil => exact Iff.rfl
    | cons x xs => exact and_congr (valTag rel) (ih xs)

private theorem readTags {rs vs zs} (args : x.args rs vs = true) (rd : rs.mapM t.regs.find? = some zs)
    (tags : ∀ r v z, x.val r = some v → t.regs.find? r = some z →
      ValProv p s g bm i t.curView (t.effView r) v z) :
    Tagged p s g bm t.curView i vs zs (rs.map t.effView) := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
  clear args
  induction rs generalizing vs zs with
  | nil => cases vs <;> cases rd <;> first | trivial | cases len
  | cons r rs ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
      rw [Verify.mapM_cons] at rd
      obtain ⟨_,get,rd⟩ := option_bind_some rd
      obtain ⟨_,run,rd⟩ := option_bind_some rd
      cases rd
      exact ⟨tags _ _ _ (of_decide_eq_true head) get,
        ih run (Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len))) tail⟩

end

private theorem lookupMap {α β} {xs : List (Nat × α)} (f : α → β) (k) :
    (xs.map (fun x => (x.1,f x.2))).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.lookup_cons,List.lookup_cons]
    cases a; dsimp only; split <;> first | exact ih | rfl

private theorem lookupShares {xs ys : List (Nat × ShareExpr)} (k)
    (sub : xs.mapM (fun (v,p) => do return (v,← substShare σ.shares p)) = some ys) :
    ys.lookup k = xs.lookup k >>= substShare σ.shares := by
  induction xs generalizing ys with
  | nil => cases sub; rfl
  | cons a xs ih =>
    obtain ⟨n,d⟩ := a
    rw [Verify.mapM_cons] at sub
    obtain ⟨_,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,eq,hd⟩ := option_bind_some hd
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    cases sub; cases hd
    rw [List.lookup_cons,List.lookup_cons]
    cases k == n <;> first | exact ih tl | exact eq.symm

private theorem agree {τ υ q ci} (rel : i.Realizes j σ)
    (sub : σ.substCall τ = some υ) :
    InstAgreesSubst i υ q ci ↔ InstAgreesSubst j τ q ci := by
  obtain ⟨ss,shares,sub⟩ := option_bind_some sub
  cases sub
  let act (s : NomSort) : s.Atom → s.Atom := match s with
    | .cell => σ.substCell
    | .pool => PoolRef.subst σ.pools
    | .brand => σ.substBrand
    | .pack => σ.substPack
    | .handle => σ.substHandle
    | .stack => id
  have nom (s : NomSort) (n) (a : s.Atom) (get : (τ.bindings s).lookup n = some a) :
      i.evalAtom s (act s a) = j.evalAtom s a := by
    cases s <;> first | exact rel.cell _ | exact rel.brand _ | exact rel.pack _ | exact rel.poolRef _ | exact rel.handle _ | cases get
  let dst : CallSubst := {
    cells := τ.cells.map fun (k,c) => (k,σ.substCell c)
    pools := τ.pools.map fun (k,r) => (k,r.subst σ.pools)
    brands := τ.brands.map fun (k,b) => (k,σ.substBrand b)
    packs := τ.packs.map fun (k,p) => (k,σ.substPack p)
    handles := τ.handles.map fun (k,h) => (k,σ.substHandle h)
    pos := τ.pos.map fun (k,p) => (k,p.substPos σ.pos)
    shares := ss }
  have names (s : NomSort) (k) : (dst.bindings s).lookup k = ((τ.bindings s).lookup k).map (act s) := by
    cases s <;> first | rfl | exact lookupMap _ _
  have pos (k) : dst.pos.lookup k = (τ.pos.lookup k).map (PosExpr.substPos σ.pos) := lookupMap _ _
  change InstAgreesSubst i dst q ci ↔ _
  constructor
  · intro h
    refine ⟨h.realizes,?_,?_,?_⟩
    · intro s n m
      obtain ⟨a,hit,eq⟩ := h.noms s n m
      rw [names] at hit
      cases get : (τ.bindings s).lookup n <;> rw [get] at hit <;> cases hit
      exact ⟨_,rfl,(nom _ _ _ get).symm.trans eq⟩
    · intro n m
      obtain ⟨e,hit,eq⟩ := h.pos n m
      rw [pos] at hit
      cases get : τ.pos.lookup n <;> rw [get] at hit <;> cases hit
      exact ⟨_,rfl,(rel.position _).symm.trans eq⟩
    intro n m
    obtain ⟨e,hit,eq⟩ := h.shares n m
    obtain ⟨_,get,sb⟩ := option_bind_some ((lookupShares n shares).symm.trans hit)
    exact ⟨_,get,(rel.share sb).symm.trans eq⟩
  intro h
  refine ⟨h.realizes,?_,?_,?_⟩
  · intro s n m
    obtain ⟨a,hit,eq⟩ := h.noms s n m
    exact ⟨act s a,by rw [names,hit]; rfl,(nom s n a hit).trans eq⟩
  · intro n m
    obtain ⟨e,hit,eq⟩ := h.pos n m
    exact ⟨_,by rw [pos,hit]; rfl,(rel.position e).trans eq⟩
  intro n m
  obtain ⟨e,hit,eq⟩ := h.shares n m
  have hs := lookupShares n shares
  rw [hit] at hs
  have existsShare {xs ys : List (Nat × ShareExpr)}
      (sb : xs.mapM (fun (v,p) => do return (v,← substShare σ.shares p)) = some ys)
      (get : xs.lookup n = some e) : ∃ d, substShare σ.shares e = some d := by
    induction xs generalizing ys with
    | nil => cases get
    | cons a xs ih =>
      obtain ⟨k,v⟩ := a
      rw [Verify.mapM_cons] at sb
      obtain ⟨_,hd,sb⟩ := option_bind_some sb
      obtain ⟨_,ed,_⟩ := option_bind_some hd
      obtain ⟨_,tl,_⟩ := option_bind_some sb
      rw [List.lookup_cons] at get
      split at get
      · cases get; exact ⟨_,ed⟩
      exact ih tl get
  obtain ⟨d,hd⟩ := existsShare shares hit
  exact ⟨d,hs.trans hd,(rel.share hd).trans eq⟩

private theorem handle {c d H} (rel : i.Realizes j σ) (sub : σ.substCap c = some d) :
    RetSpec.HandleSpec p H i d ↔ RetSpec.HandleSpec p H j c := by
  cases H <;> try exact Iff.rfl
  cases c <;> rw [CallSubst.substCap] at sub
  case threadHandle =>
    obtain ⟨_,edge,sub⟩ := option_bind_some sub
    cases sub
    dsimp only [RetSpec.HandleSpec]
    rw [rel.handle]
    apply exists_congr; intro
    apply exists_congr; intro
    apply exists_congr; intro
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (agree rel edge) Iff.rfl))
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; exact Iff.rfl


def ChildAt (env : Env) (s : ConcState) (g : ConcGhost) (tid fn : Nat) (i : Inst) :=
  ∃ t a sig, s.threads.find? tid = some t ∧ g.threads.find? tid = some a ∧
    t.joined = false ∧ child env fn = some sig ∧
    a.rootRet.vals = sig.retVals ∧ a.rootRet.caps = sig.retCaps ∧
    a.rootRet.ex = sig.quant.existsQuant ∧ a.rootRet.stripSync = true ∧ a.rootRet.inst = i

private theorem childSig {fn sig} (idx : index p = some env) (ch : child env fn = some sig) :
    ∃ f, p.lookupFunc? fn = some f ∧ sig.quant = f.quant := by
  obtain ⟨f,get,ch⟩ := option_bind_some ch
  obtain ⟨_,_,ch⟩ := option_bind_some ch
  cases ch
  exact ⟨f,(index_functions idx _).symm.trans get,rfl⟩

theorem handles {b : Activation} (idx : index p = some env) :
    HandleMatches env s g.threads b ↔
      ∀ c ∈ b.ctx.liveCaps.map Prod.snd, RetSpec.HandleSpec p (some (ChildAt env s g)) b.inst c := by
  constructor
  · intro hm c m
    cases c <;> try trivial
    obtain ⟨⟨k,c⟩,mem,e⟩ := mem_map_elim m
    dsimp only at e; subst c
    obtain ⟨tid,t,a,sig,nom,get,ga,live,ch,vs,cs,ex,strip,ag⟩ := hm _ _ _ _ (Ctx.mem_liveCaps.mp mem)
    obtain ⟨f,look,eq⟩ := childSig idx ch
    rw [eq] at ag
    exact ⟨tid,f,_,nom,look,ag,t,a,sig,get,ga,live,ch,vs,cs,ex,strip,rfl⟩
  intro hs k v fn σ cap
  have spec := hs (.threadHandle v fn σ) (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr cap))
  obtain ⟨tid,f,ci,nom,look,ag,t,a,sig,get,ga,live,ch,vs,cs,ex,strip,eq⟩ := spec
  obtain ⟨_,look',q⟩ := childSig idx ch
  cases look.symm.trans look'
  rw [← q,← eq] at ag
  exact ⟨tid,t,a,sig,nom,get,ga,live,ch,vs,cs,ex,strip,ag⟩

structure Caps (p : Prog) (g : ConcGhost) (h : ViewHeap) (tid frame : Nat) (cur : View)
    (i : Inst) (cs : List C) (u : WorldPerm) (H : Option (Nat → FuncId → Inst → Prop)) : Prop where
  resources : Resources p g h tid frame cur i cs u
  linked : ∀ c ∈ cs, CapLinked p.wordWidth h g.pools g.atoms i cur c
  handles : ∀ c ∈ cs, RetSpec.HandleSpec p H i c

variable {cs ds : List C} {world : WorldPerm} {H : Option (Nat → FuncId → Inst → Prop)}

theorem Caps.perm (cap : Caps p g h tid frame cur i cs world H) (perm : cs.Perm ds) :
    Caps p g h tid frame cur i ds world H :=
  ⟨CapListVis_perm perm cap.resources,fun _ m => cap.linked _ (perm.symm.subset m),
    fun _ m => cap.handles _ (perm.symm.subset m)⟩

theorem Caps.back (rel : i.Realizes j σ) (sub : cs.mapM σ.substCap = some ds)
    (lit : ∀ c ∈ cs, Literal p c ∨ σ.shares = [])
    (sat : Caps p g h tid frame cur i ds world H) : Caps p g h tid frame cur j cs world H := by
  induction cs generalizing ds world with
  | nil =>
    cases sub
    cases sat.resources
    exact ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩
  | cons c cs ih =>
    rw [Verify.mapM_cons] at sub
    obtain ⟨d,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    cases sub
    cases sat.resources with
    | cons res rest op =>
      have tail := ih tl (fun _ m => lit _ (.tail _ m))
        ⟨rest,fun _ m => sat.linked _ (.tail _ m),fun _ m => sat.handles _ (.tail _ m)⟩
      refine ⟨.cons (capBack rel hd (lit _ (.head _)) res) tail.resources op,?_,?_⟩
      · intro t m
        cases m with
        | head => exact (link rel hd).mp (sat.linked d (.head _))
        | tail _ m => exact tail.linked _ m
      intro t m
      cases m with
      | head => exact (handle rel hd).mp (sat.handles d (.head _))
      | tail _ m => exact tail.handles _ m

theorem activeCaps (a₀ : Active p types s c t env g a ft) :
    Caps p g s.heap t.tid t.frameId t.curView a.inst (a.ctx.liveCaps.map Prod.snd)
      a.frameWorld (some (ChildAt env s g)) := by
  refine ⟨a₀.act.resources,?_,(handles a₀.idx).mp a₀.handles⟩
  intro cap m
  obtain ⟨⟨k,d⟩,mem,eq⟩ := mem_map_elim m
  cases eq; exact a₀.act.linked k d (Ctx.mem_liveCaps.mp mem)

theorem subMem {α β : Type} {f : α → Option β} {xs ys} (run : List.mapM f xs = some ys) :
    (∀ a ∈ xs, ∃ b ∈ ys, f a = some b) ∧ (∀ b ∈ ys, ∃ a ∈ xs, f a = some b) := by
  induction xs generalizing ys with
  | nil => cases run; exact ⟨(fun _ m => nomatch m),fun _ m => nomatch m⟩
  | cons x xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,run⟩ := option_bind_some run
    cases run
    constructor
    · intro a m
      cases m with
      | head => exact ⟨_,.head _,hd⟩
      | tail _ m => obtain ⟨_,mem,eq⟩ := (ih tl).1 _ m; exact ⟨_,.tail _ mem,eq⟩
    intro b m
    cases m with
    | head => exact ⟨_,.head _,hd⟩
    | tail _ m => obtain ⟨_,mem,eq⟩ := (ih tl).2 _ m; exact ⟨_,.tail _ mem,eq⟩

theorem memCaps {c : C} : c ∈ x.liveCaps.map Prod.snd ↔ ∃ k, x.cap k = some c := by
  constructor
  · intro m
    obtain ⟨⟨k,d⟩,get,eq⟩ := mem_map_elim m
    cases eq; exact ⟨k,Ctx.mem_liveCaps.mp get⟩
  rintro ⟨_,get⟩; exact mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr get)

theorem stack {stk} (rel : i.Realizes j σ) (sub : cs.mapM σ.substCap = some ds)
    (dst : (y.liveCaps.map Prod.snd).Perm cs)
    (src : (x.liveCaps.map Prod.snd).Perm ds)
    (old : StackMatches i x stk) : StackMatches j y stk := by
  have prev {c} (k) (get : y.cap k = some c) :
      ∃ d ∈ ds, σ.substCap c = some d :=
    (subMem sub).1 _ (dst.subset (memCaps.mpr ⟨k,get⟩))
  refine ⟨?_,?_,?_⟩
  · intro k d v hit
    obtain ⟨_,m,e⟩ := prev k hit
    cases e
    obtain ⟨_,cap⟩ := memCaps.mp (src.symm.subset m)
    exact old.1 _ _ _ cap
  · intro k c l u d n al a b hit
    obtain ⟨_,m,e⟩ := prev k hit
    cases e
    obtain ⟨_,cap⟩ := memCaps.mp (src.symm.subset m)
    obtain ⟨loc,ev,get⟩ := old.2.1 _ _ _ _ _ _ _ _ _ cap
    exact ⟨loc,(rel.cell _).symm.trans ev,get⟩
  intro d loc n get
  obtain ⟨k,c,l,u,al,a,b,cap,ev⟩ := old.2.2 _ _ _ get
  obtain ⟨z,m,sub⟩ := (subMem sub).2 _ (src.subset (memCaps.mpr ⟨k,cap⟩))
  obtain ⟨r,hit⟩ := memCaps.mp (dst.symm.subset m)
  cases z <;> rw [CallSubst.substCap] at sub
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub <;>
      exact ⟨_,_,_,_,_,_,_,hit,(rel.cell _).symm.trans ev⟩


private theorem readArgs {rs ts} (act : Active p types s c t env g a ft)
    (args : a.ctx.args rs ts = true) : ∀ r ∈ rs, ∃ z, t.regs.find? r = some z := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
  clear args
  induction rs generalizing ts with
  | nil => exact fun _ m => nomatch m
  | cons r rs ih =>
    cases ts with
    | nil => cases len
    | cons v ts =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
      intro k m
      cases m with
      | head =>
        obtain ⟨_,reg,_⟩ := act.act.regsSat r v (of_decide_eq_true head)
        exact ⟨_,reg⟩
      | tail _ m => exact ih (Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len))) tail _ m

private theorem indexOfMem {α : Type} {x : α} {xs : List α} (m : x ∈ xs) :
    ∃ k : Nat, xs[k]? = some x := by
  induction m with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨k,e⟩ := ih; exact ⟨k+1,e⟩

private theorem transferred {rs ks z port}
    (wf : CtxWf x) (run : complete x port rs ks w = some z) :
    w.domain = port.ex ∧ x.args rs (port.vs.map w.substVal) = true ∧
    (∃ us, port.cs.mapM w.substCap = some us ∧ (x.liveCaps.map Prod.snd).Perm us) ∧
    CtxWf z ∧ z.liveCaps = [] ∧ z.vs = x.vs ∧ z.names = x.names ∧
    z.joins = x.joins ∧ z.loop = x.loop := by
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,done,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,pre,tr⟩ := option_bind_some tr
  obtain ⟨us,sub,con⟩ := option_bind_some tr
  obtain ⟨guarded,args⟩ := Bool.and_eq_true_iff.mp (passed pre)
  have ws := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guarded).1).1
  have eq := of_decide_eq_true (Bool.and_eq_true_iff.mp ws).1
  have wz := Ctx.consume_wf wf con
  have empty := List.eq_nil_of_length_eq_zero (wz.count.symm.trans (Nat.beq_eq.mp (passed done)))
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  rw [empty,List.append_nil] at perm
  have proj := perms perm
  rw [List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  refine ⟨eq,args,⟨us,sub,proj⟩,wz,empty,?_⟩
  obtain ⟨_,_,fold⟩ := option_bind_some con
  suffices ∀ (ps : CapPorts) (b d : Ctx),
      ps.foldlM (fun z (k,c) => z.useC k c) b = some d →
      d.vs = b.vs ∧ d.names = b.names ∧ d.joins = b.joins ∧ d.loop = b.loop from this _ _ _ fold
  intro ps
  induction ps with
  | nil => intro b d h; cases h; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a ps ih =>
    obtain ⟨k,c⟩ := a
    intro b d run
    rw [List.foldlM_cons] at run
    obtain ⟨u,use,tail⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some (Ctx.useC_iff.mp use)
    have endEq := ih _ _ tail
    cases eq; exact endEq

private theorem jump {rs ks port z base defInst target saved}
    (a₀ : Active p types s c t env g a ft)
    (run : complete a.ctx port rs ks w = some z)
    (tb : TargetBody env a.func ft base port target y)
    (lp : y.loop = base.loop)
    (prior : ScopeStep base defInst a.ctx a.inst)
    (bc : ControlMatches env a.func ft base defInst t.joins t.joinLoops saved)
    (edge : Conc.transition p ft mmio ext limit s t c =
      Conc.jump s {t with loopTarget := saved} target rs) :
    Preserved p types mmio ext limit s env g c := by
  obtain ⟨dom,args,⟨us,sub,src⟩,_⟩ := transferred a₀.act.context run
  obtain ⟨vs,tys,dsts,atV,wf,perm,tr,chk,nd,vc,cc,old,other,⟨opened,fr,_,incl⟩,js⟩ := tb
  rw [← dom] at fr
  let j := pull a.inst w.toCallSubst
  have rel := realizes a.inst w
  have st : InstStable base.names a.inst j := stable fr a.inst
  have step : ScopeStep base defInst y j := by
    refine ⟨old,incl,?_,?_,?_⟩
    · intro s n v m get; exact (st.noms s n m).symm.trans (prior.keeps.noms s n v m get)
    · intro n v m get; exact (st.pos n m).symm.trans (prior.keeps.pos n v m get)
    intro n m; exact (prior.keeps.shares n m).trans (st.shares n m)
  have ctrl := ControlMatches.step bc step js lp
  have ret := a₀.ret.refine (RetSpec.ofFunc_congr bc.valid
    ((step.keeps.params bc.params bc.realizes).symm.trans
      (prior.keeps.params bc.params bc.realizes)))
  have caps := (Caps.back rel sub (fun _ _ => .inr rfl) ((activeCaps a₀).perm src)).perm perm.symm
  have len : target.1.length = rs.length := by
    have eq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp args).1
    rw [tys,List.length_map,List.length_map] at eq
    rw [dsts,List.length_map,eq]
  obtain ⟨u,mv⟩ := movesExist len (readArgs a₀ args)
  obtain ⟨_,guarded,rest⟩ := option_bind_some mv
  obtain ⟨out,fold,_⟩ := option_bind_some rest
  let dep := (target.1.zip rs).foldl (Port.copyDep t) t.deps
  have moved := Port.fold (t := t) (ds := target.1) (vs := rs) (regs := t.regs) t.deps fold nd
  have transition : Conc.transition p ft mmio ext limit s t c =
      some (s,redirect t target.2 out dep t.joins t.joinLoops saved,.pure) := by
    rw [edge,Conc.jump,ThreadState.moves]
    dsimp only
    rw [guarded]
    change ((_ >>= _) >>= _) = _
    rw [fold]; rfl
  refine a₀.commit (i := j) transition ?_ tr chk ctrl ret ((handles a₀.idx).mpr caps.handles) ?tags
  case tags =>
    intro bm msgs inv
    obtain ⟨⟨⟨source,regTags⟩,_⟩,sr⟩ := activeTags a₀ inv
    have bound := (tagList rel sub).2 (fun _ _ => .inr rfl) (source.of_perm src)
    refine ⟨⟨bound.of_perm perm.symm,?_⟩,sr.refine (Prov.RetRefines.ofFunc_congr bc.valid
      ((step.keeps.params bc.params bc.realizes).symm.trans (prior.keeps.params bc.params bc.realizes)))⟩
    intro r v value hv getReg
    change y.val r = some v at hv
    letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
    by_cases contained : target.1.contains r = true
    · have mem : r ∈ target.1 := List.contains_iff_mem.mp contained
      rw [dsts] at mem
      obtain ⟨⟨d,b⟩,m,eq⟩ := mem_map_elim mem
      cases eq
      cases (atV d b m).symm.trans hv
      obtain ⟨k,hit⟩ := indexOfMem m
      have atK : (port.vs.map w.substVal)[k]? = some (w.substVal v) := by
        rw [tys,List.getElem?_map,List.getElem?_map,hit]; rfl
      obtain ⟨r,reg,get⟩ := argAt args atK
      obtain ⟨z,find,ok⟩ := a₀.act.regsSat _ _ get
      obtain ⟨savedV,savedD⟩ := moved.2 k d r (by rw [dsts,List.getElem?_map,hit]; rfl) reg
      cases (savedV.trans find).symm.trans getReg
      change Prov.ValProv p s g bm j t.curView (t.curView.join (dep.get d)) v value
      rw [show dep.get d = t.deps.get r from savedD]
      exact (valTag rel).mp (regTags _ _ _ get find)
    have mem : r ∉ target.1 := fun m => contained (List.contains_iff_mem.mpr m)
    obtain ⟨get,cl⟩ := other _ _ hv mem
    obtain ⟨z,find,sat,vis⟩ := a₀.act.regsSat _ _ (prior.vals _ _ get)
    obtain ⟨keptV,keptD⟩ := moved.1 _ mem
    cases (keptV.trans find).symm.trans getReg
    change Prov.ValProv p s g bm j t.curView (t.curView.join (dep.get r)) v value
    rw [show dep.get r = t.deps.get r from keptD]
    exact Prov.ValProv.rebase st cl (regTags _ _ _ (prior.vals _ _ get) find)
  refine ⟨a₀.act.func,⟨ft,a₀.ty,tr.agrees⟩,wf,vc,cc,ctrl.realizes,?_,caps.resources,?_,
    stack rel sub perm src a₀.act.stack⟩
  · intro r v hv
    change y.val r = some v at hv
    letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
    by_cases contained : target.1.contains r = true
    · have mem : r ∈ target.1 := List.contains_iff_mem.mp contained
      rw [dsts] at mem
      obtain ⟨⟨d,b⟩,m,eq⟩ := mem_map_elim mem
      cases eq
      cases (atV d b m).symm.trans hv
      obtain ⟨k,hit⟩ := indexOfMem m
      have atK : (port.vs.map w.substVal)[k]? = some (w.substVal v) := by
        rw [tys,List.getElem?_map,List.getElem?_map,hit]; rfl
      obtain ⟨r,reg,get⟩ := argAt args atK
      obtain ⟨z,find,ok⟩ := a₀.act.regsSat _ _ get
      obtain ⟨savedV,savedD⟩ := moved.2 k d r (by rw [dsts,List.getElem?_map,hit]; rfl) reg
      refine ⟨z,savedV.trans find,?_⟩
      change GoodVal p g s.heap j t.curView (t.curView.join (dep.get d)) v z
      rw [show dep.get d = t.deps.get r from savedD]
      exact (good rel).mp ok
    have mem : r ∉ target.1 := fun m => contained (List.contains_iff_mem.mpr m)
    obtain ⟨get,cl⟩ := other _ _ hv mem
    obtain ⟨z,find,sat,vis⟩ := a₀.act.regsSat _ _ (prior.vals _ _ get)
    obtain ⟨keptV,keptD⟩ := moved.1 _ mem
    refine ⟨z,keptV.trans find,?_⟩
    change GoodVal p g s.heap j t.curView (t.curView.join (dep.get r)) v z
    rw [show dep.get r = t.deps.get r from keptD]
    exact st.value cl sat vis
  exact fun k c hit => caps.linked _ (memCaps.mpr ⟨k,hit⟩)


end Transfer

private theorem jmpPreserved (h : Active p types s c t env g a ft) {j rs ks w}
    (expr : t.expr = .jmp j rs ks w) : Preserved p types mmio ext limit s env g c := by
  obtain ⟨z,run⟩ := h.check
  rw [expr,verifyExpr] at run
  obtain ⟨port,hit,done⟩ := option_bind_some run
  obtain ⟨target,saved,y,base,i,get,loop,tb,lp,prior,_,bc⟩ := h.ctrl.lookupJoin hit
  apply Transfer.jump h done tb lp prior bc
  rw [Conc.transition,expr]
  dsimp only
  rw [loop,get]; rfl

private theorem jmpGhost (h : Active p types s c t env g a ft) {j rs ks w}
    (expr : t.expr = .jmp j rs ks w) : Witness p types mmio ext limit s env g c :=
  (jmpPreserved h expr).forget

theorem jmp_sound (h : Active p types s c t env g a ft) {j rs ks w}
    (expr : t.expr = .jmp j rs ks w) : Sound p types mmio ext limit s c :=
  Witness.sound h (jmpGhost h expr)

private theorem contLoopPreserved (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .contLoop rs ks w) : Preserved p types mmio ext limit s env g c := by
  obtain ⟨z,run⟩ := h.check
  rw [expr,verifyExpr] at run
  obtain ⟨port,hit,done⟩ := option_bind_some run
  obtain ⟨target,y,base,i,get,tb,lp,prior,_,bc⟩ := h.ctrl.lookupLoop hit
  have st : ScopeStep {base with loop := some port} i a.ctx a.inst :=
    ⟨prior.vals,prior.names,prior.keeps⟩
  apply Transfer.jump h done (targetRebase (x' := {base with loop := some port}) tb rfl rfl rfl rfl)
    lp st bc
  rw [Conc.transition,expr]
  dsimp only
  rw [get]
  have same : {t with loopTarget := some target} = t := by rw [← get]
  rw [← expr,same]; rfl

private theorem contLoopGhost (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .contLoop rs ks w) : Witness p types mmio ext limit s env g c :=
  (contLoopPreserved h expr).forget

theorem contLoop_sound (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .contLoop rs ks w) : Sound p types mmio ext limit s c :=
  Witness.sound h (contLoopGhost h expr)

private theorem loopPreserved (h : Active p types s c t env g a ft) {rs ks w ps cs q body}
    (expr : t.expr = .loop rs ks w ps cs q body) : Preserved p types mmio ext limit s env g c := by
  have tr := h.trace
  obtain ⟨z,run⟩ := h.check
  rw [expr] at tr run
  obtain ⟨x,y,tc,tp,port,rfl,rfl,rfl,done,bind,_,trace⟩ := tr.loop_inv
  rw [verifyExpr] at run
  obtain ⟨_,done',run⟩ := option_bind_some run
  cases done.symm.trans done'
  obtain ⟨_,bind',run⟩ := option_bind_some run
  cases bind.symm.trans bind'
  obtain ⟨_,_,_,wf,empty,vs,ns,js,lp⟩ := Transfer.transferred h.act.context done
  let port := ports ps cs q
    (w.cells.filterMap fun (k,c) => if a.ctx.names.stackCells.contains c then some k else none)
    (w.pos.filterMap fun (k,e) => if a.ctx.stackPos.contains e.baseVar then some k else none)
  let base := {x with loop := some port}
  have wb : CtxWf base := ⟨wf.floor,wf.count,wf.top,wf.closed⟩
  have closed : ∀ r v, base.val r = some v → v.closedIn base.names = true := by
    intro r v hit
    change x.val r = some v at hit
    rw [Ctx.val,vs] at hit
    change v.closedIn x.names = true
    rw [ns]; exact h.act.valsClosed _ _ hit
  obtain ⟨tb,bl⟩ := targetBody wb empty closed bind trace ⟨z,run⟩
  have start := ControlMatches.step h.ctrl (ScopeStep.same (y := x) vs ns) js lp
  have bc := ControlMatches.setLoop start (targetRebase (x' := x) tb rfl rfl rfl rfl) bl
  apply Transfer.jump h done tb bl (ScopeStep.same vs.symm ns.symm) bc
  rw [Conc.transition,expr]

private theorem loopGhost (h : Active p types s c t env g a ft) {rs ks w ps cs q body}
    (expr : t.expr = .loop rs ks w ps cs q body) : Witness p types mmio ext limit s env g c :=
  (loopPreserved h expr).forget

theorem loop_sound (h : Active p types s c t env g a ft) {rs ks w ps cs q body}
    (expr : t.expr = .loop rs ks w ps cs q body) : Sound p types mmio ext limit s c :=
  Witness.sound h (loopGhost h expr)


namespace Transfer
open SoundnessMemPack
variable {j : Inst} {σ : CallSubst} {w : ExistsWits} {h : ViewHeap}
  {cur eff : View} {tid frame : Nat}
  {cs ds : List C} {world : WorldPerm} {H : Option (Nat → FuncId → Inst → Prop)}

theorem Caps.consume {ks} (old : Caps p g h tid frame cur i (x.liveCaps.map Prod.snd) world H)
    (con : x.consume ks cs = some y) :
    ∃ b rest, Caps p g h tid frame cur i cs b H ∧
      Caps p g h tid frame cur i (y.liveCaps.map Prod.snd) rest H ∧ PCM.op b rest = some world := by
  obtain ⟨b,rest,left,right,op⟩ := consumeResources con old.resources
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  have all := old.perm proj
  exact ⟨b,rest,⟨left,fun _ m => all.linked _ (List.mem_append_left _ m),
    fun _ m => all.handles _ (List.mem_append_left _ m)⟩,
    ⟨right,fun _ m => all.linked _ (List.mem_append_right _ m),
    fun _ m => all.handles _ (List.mem_append_right _ m)⟩,op⟩

theorem finish {ks stk} (wf : CtxWf x) (old : StackMatches i x stk)
    (all : Caps p g h tid frame cur i (x.liveCaps.map Prod.snd) world H)
    (con : x.consume ks cs = some y) (done : y.finish = true) :
    stk = [] ∧ ∃ b, Caps p g h tid frame cur i cs b H ∧
      PCM.op b (.stackTopPerm tid frame) = some world := by
  obtain ⟨count,top⟩ := Bool.and_eq_true_iff.mp done
  cases eq : y.top with
  | none => rw [eq] at top; cases top
  | some k =>
    rw [eq] at top
    have cap : y.cap k = some (.stackTop 0 0) := of_decide_eq_true top
    have mem := memCaps.mpr ⟨k,cap⟩
    obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
    have proj := perms perm
    rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
    obtain ⟨_,hit⟩ := memCaps.mp (proj.symm.subset (List.mem_append_right _ mem))
    have zero := old.1 _ _ _ hit
    obtain ⟨b,rest,sat,other,op⟩ := all.consume con
    have size : (y.liveCaps.map Prod.snd).length = 1 :=
      (List.length_map Prod.snd).trans ((Ctx.consume_wf wf con).count.symm.trans (Nat.beq_eq.mp count))
    have one : y.liveCaps.map Prod.snd = [.stackTop 0 0] := by
      generalize y.liveCaps.map Prod.snd = ls at mem size ⊢
      cases ls with
      | nil => cases size
      | cons c cs =>
        cases List.eq_nil_of_length_eq_zero (Nat.succ.inj size)
        cases mem with
        | head => rfl
        | tail _ m => cases m
    have r := other.resources
    rw [one] at r
    refine ⟨List.eq_nil_of_length_eq_zero zero.symm,b,sat,?_⟩
    cases r with
    | cons hd tl join =>
      cases tl
      cases hd with
      | flat d _ _ _ =>
        cases d
        cases (PCM.op_unit_right _).symm.trans join
        exact op

theorem readings {rs vs} (act : Active p types s c t env g a ft)
    (args : a.ctx.args rs vs = true) :
    ∃ zs, rs.mapM t.regs.find? = some zs ∧
      RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView a.inst vs zs (rs.map t.effView) := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
  clear args
  induction rs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],rfl,True.intro⟩
    | cons => cases len
  | cons r rs ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨z,reg,ok⟩ := act.act.regsSat r v (of_decide_eq_true head)
      obtain ⟨zs,run,ok'⟩ := ih (Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len))) tail
      exact ⟨z::zs,by rw [Verify.mapM_cons,reg,run]; rfl,ok.1,ok.2,ok'⟩

theorem values {vs zs effs} (rel : i.Realizes j σ) :
    RetSpec.ValMatches p h g.log g.pools g.atoms cur i (vs.map σ.substVal) zs effs ↔
    RetSpec.ValMatches p h g.log g.pools g.atoms cur j vs zs effs := by
  induction vs generalizing zs effs with
  | nil => cases zs <;> cases effs <;> exact Iff.rfl
  | cons v vs ih =>
    cases zs <;> cases effs <;> try exact Iff.rfl
    exact ⟨fun ⟨sat,vis,tl⟩ => ⟨((good rel).mp ⟨sat,vis⟩).1,((good rel).mp ⟨sat,vis⟩).2,
      ih.mp tl⟩,fun ⟨sat,vis,tl⟩ => ⟨((good rel).mpr ⟨sat,vis⟩).1,((good rel).mpr ⟨sat,vis⟩).2,
      ih.mpr tl⟩⟩


theorem returns {rs ks} (act : Active p types s c t env g a ft)
    (expr : t.expr = .ret rs ks w) :
    t.hwStack = [] ∧ w.domain = a.func.quant.existsQuant ∧
    ∃ vs b, rs.mapM t.regs.find? = some vs ∧
      PCM.op b (.stackTopPerm t.tid t.frameId) = some a.frameWorld ∧
      RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView (pull a.inst w.toCallSubst)
        a.func.retVals vs (rs.map t.effView) ∧
      Caps p g s.heap t.tid t.frameId t.curView (pull a.inst w.toCallSubst)
        a.func.retCaps b (some (ChildAt env s g)) := by
  obtain ⟨_,run⟩ := act.check
  rw [expr,verifyExpr] at run
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,done,_⟩ := option_bind_some run
  obtain ⟨_,pre,tr⟩ := option_bind_some tr
  obtain ⟨_,sub,con⟩ := option_bind_some tr
  obtain ⟨guarded,args⟩ := Bool.and_eq_true_iff.mp (passed pre)
  have ws := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guarded).1).1
  obtain ⟨empty,b,sat,op⟩ := finish act.act.context act.act.stack (activeCaps act) con (passed done)
  obtain ⟨vs,rd,ok⟩ := readings act args
  have rel := realizes a.inst w
  exact ⟨empty,of_decide_eq_true (Bool.and_eq_true_iff.mp ws).1,vs,b,rd,op,
    (values (g := g) rel).mp ok,Caps.back rel sub (fun _ _ => .inr rfl) sat⟩

end Transfer

private theorem retMainPreserved (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (main : t.tid = 0) :
    Preserved p types mmio ext limit s env g c := by
  obtain ⟨empty,_,vs,_,rd,_⟩ := Transfer.returns h expr
  apply h.terminalPreserved (status := .halted vs) (u := {t with completed := some vs}) (ev := .ret)
  · rw [Conc.transition,expr]
    dsimp only
    rw [Conc.resume,empty,rd,root]
    dsimp only
    rw [main,expr]; rfl
  · intro e; cases e
  · intro e; cases e
  · exact .inr (.inr (.inl rfl))

private theorem retMainGhost (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (main : t.tid = 0) :
    Witness p types mmio ext limit s env g c :=
  (retMainPreserved h expr root main).forget

theorem ret_main_sound (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (main : t.tid = 0) :
    Sound p types mmio ext limit s c :=
  Witness.sound h (retMainGhost h expr root main)

private theorem externEnabled (h : Active p types s c t env g a ft) {id rs cs ds dcs σ q next}
    (expr : t.expr = .call (.extern id) rs cs ds dcs σ q next) : p.hasExtern = true := by
  have tr := h.trace
  rw [expr] at tr
  obtain ⟨_,run,_⟩ := tr.call_inv
  obtain ⟨_,resolve,_⟩ := option_bind_some run
  obtain ⟨_,pre,_⟩ := option_bind_some resolve
  rw [← (index_sound h.idx).prog]; exact passed pre

theorem call_extern_sound (h : Active p types s c t env g a ft) {id rs cs ds dcs σ q next}
    (expr : t.expr = .call (.extern id) rs cs ds dcs σ q next)
    (hext : ExternContract p types ext) : Sound p types mmio ext limit s c :=
  hext (externEnabled h expr) s c t id rs cs ds dcs σ q next mmio limit h.wf h.choice h.get expr

private theorem callOverflowPreserved (h : Active p types s c t env g a ft) {target rs cs ds dcs σ q next}
    (expr : t.expr = .call target rs cs ds dcs σ q next)
    (over : t.stackUsed + callFrameOverhead p.wordWidth > limit) : Preserved p types mmio ext limit s env g c := by
  apply h.terminalPreserved (status := .trapped) (u := t) (ev := .stackOverflow)
  · rw [Conc.transition,expr]; dsimp only; cases target <;> unfold Conc.call <;> dsimp only <;> split <;> first | rfl | contradiction
  · intro e; cases e
  · intro e; cases e
  · exact .inr (.inr (.inr rfl))

private theorem callOverflowGhost (h : Active p types s c t env g a ft) {target rs cs ds dcs σ q next}
    (expr : t.expr = .call target rs cs ds dcs σ q next)
    (over : t.stackUsed + callFrameOverhead p.wordWidth > limit) : Witness p types mmio ext limit s env g c :=
  (callOverflowPreserved h expr over).forget

theorem call_overflow_sound (h : Active p types s c t env g a ft) {target rs cs ds dcs σ q next}
    (expr : t.expr = .call target rs cs ds dcs σ q next)
    (over : t.stackUsed + callFrameOverhead p.wordWidth > limit) : Sound p types mmio ext limit s c :=
  Witness.sound h (callOverflowGhost h expr over)


namespace Transfer
open SoundnessMemPack
variable {j : Inst} {Γ : NomScope} {q : NomQuant} {w : ExistsWits}
  {cur eff : View} {tid frame : Nat}
  {cs : List C} {world : WorldPerm} {H : Option (Nat → FuncId → Inst → Prop)}

/-- Supply arbitrary witnesses for unused existential names. Existing
interpretations, including captured handles, must remain unchanged. -/
private theorem fill {α : Type} (defaultVal : α) (m : SortedMap Nat α) (ks : List Nat) :
    ∃ b : SortedMap Nat α, (∀ k ∈ ks, ∃ v, b.find? k = some v) ∧
      (∀ k v, m.find? k = some v → b.find? k = some v) ∧
      ∀ k, k ∉ ks → b.find? k = m.find? k := by
  induction ks with
  | nil => exact ⟨m,(fun _ e => nomatch e),fun _ _ h => h,fun _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨b,full,keep,out⟩ := ih
    cases get : b.find? k with
    | some v =>
      refine ⟨b,?_,keep,fun n h => out n (fun e => h (.tail _ e))⟩
      intro n m
      cases m with
      | head => exact ⟨_,get⟩
      | tail _ m => exact full n m
    | none =>
      refine ⟨b.insert k defaultVal,?_,?_,?_⟩
      · intro n mem
        by_cases eq : n = k
        · subst n; exact ⟨defaultVal,SortedMap.find?_insert_same ..⟩
        rw [SortedMap.find?_insert_ne _ _ eq]; exact full _ ((List.mem_cons.mp mem).resolve_left eq)
      · intro n v h
        have ne : n ≠ k := fun e => by subst n; cases get.symm.trans (keep _ _ h)
        rw [SortedMap.find?_insert_ne _ _ ne]; exact keep _ _ h
      intro n h
      have ne : n ≠ k := fun e => h (List.mem_cons.mpr (.inl e))
      rw [SortedMap.find?_insert_ne _ _ ne]; exact out _ (fun e => h (.tail _ e))

structure More (i j : Inst) : Prop where
  ids : ∀ s n v, i.evalNom s n = some v → j.evalNom s n = some v
  pos : ∀ n v, i.pos.find? n = some v → j.pos.find? n = some v
  shares : j.shares = i.shares
  stack : j.noms.stack = i.noms.stack

theorem More.keeps (m : More i j) (Γ : NomScope) : InstKeeps Γ i j :=
  ⟨fun s n v _ => m.ids s n v,fun n v _ => m.pos n v,fun _ _ => by rw [m.shares]⟩

theorem supply (i : Inst) (w : ExistsWits) :
    ∃ j, InstExt i w.domain j ∧ More (pull i w.toCallSubst) j := by
  let a := pull i w.toCallSubst
  obtain ⟨c,cf,ck,co⟩ := fill 0 a.noms.cell w.domain.cells
  obtain ⟨p,pf,pk,po⟩ := fill 0 a.noms.pool w.domain.pools
  obtain ⟨u,uf,uk,uo⟩ := fill 0 a.noms.pack w.domain.packs
  obtain ⟨h,hf,hk,ho⟩ := fill 0 a.noms.handle w.domain.handles
  obtain ⟨b,bf,bk,bo⟩ := fill 0 a.pos w.domain.pos
  let j : Inst := ⟨⟨c,p,i.noms.brand,u,h,i.noms.stack⟩,b,i.shares⟩
  refine ⟨j,⟨?_,?_,fun _ => rfl,?_,bf,fun _ m => nomatch m⟩,?_,bk,rfl,rfl⟩
  · intro s n ne
    cases s <;> first | rfl | skip
    all_goals
      first | refine (co _ ne).trans ?_ | refine (po _ ne).trans ?_ |
        refine (uo _ ne).trans ?_ | refine (ho _ ne).trans ?_
      dsimp only [a,pull,ExistsWits.toCallSubst]
      rw [overridden,absent ne]; rfl
  · intro n ne
    refine (bo n ne).trans ?_
    dsimp only [a,pull,ExistsWits.toCallSubst]
    rw [overridden,absent ne]
  · intro s
    cases s <;> first | assumption | exact fun _ m => nomatch m
  intro s
  cases s <;> first | assumption | exact fun _ _ h => h

private def partialInst (i j : Inst) : Inst :=
  {j with noms := {j.noms with handle := i.noms.handle, brand := i.noms.brand, stack := i.noms.stack}, shares := i.shares}

private theorem More.part (m : More i j) (Γ : NomScope) :
    Opening.Ext Γ i (partialInst i j) := by
  refine ⟨rfl,?_,fun n v _ => m.pos n v,fun n v hit => ⟨v,m.ids .pool n v hit⟩⟩
  intro s n v _ e; cases s <;> first | exact e | exact m.ids _ n v e

private def thin (Γ : NomScope) : NomScope :=
  {Γ with noms := {Γ.noms with handle := [], brand := []}}

private theorem More.rest (m : More i j) (Γ : NomScope) :
    InstStable (thin Γ) (partialInst i j) j := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => by rw [m.shares]; rfl⟩
  intro s n h
  cases s <;> first | rfl | cases h | change i.noms.stack.find? n = j.noms.stack.find? n; rw [m.stack]

private theorem More.val {ty z} (m : More i j) (cl : ValTy.closedIn Γ ty = true)
    (ok : GoodVal p g s.heap i cur eff ty z) : GoodVal p g s.heap j cur eff ty z := by
  have mid := (m.part Γ).value (s := s) cl ok
  have st := m.rest Γ
  cases ty with
  | threadId n =>
    cases z with
    | word v => exact ⟨⟨m.ids .handle _ _ ok.1.1,ok.1.2⟩,ok.2⟩
    | _ => cases ok.1
  | _ => exact st.value (by exact cl) mid.1 mid.2


private theorem More.cap {c} (m : More i j) (cl : CapTy.closedIn Γ c = true)
    (ok : Resource p g s.heap tid frame cur (partialInst i j) c world) :
    Resource p g s.heap tid frame cur j c world := by
  have st := m.rest Γ
  cases c <;> try exact st.cap cl ok
  case brand n =>
    cases ok with
    | flat d _ _ _ =>
      change ((i.evalNom .brand n).map WorldPerm.brandPerm) = some world at d
      cases hit : i.evalNom .brand n <;> rw [hit] at d <;> cases d
      exact .flat (by rw [denoteFlatCap,m.ids _ _ _ hit]; rfl) trivial trivial trivial
  case threadHandle n fn σ =>
    cases ok with
    | flat d _ _ _ =>
      change ((i.evalNom .handle n).map WorldPerm.threadHandlePerm) = some world at d
      cases hit : i.evalNom .handle n <;> rw [hit] at d <;> cases d
      exact .flat (by rw [denoteFlatCap,m.ids _ _ _ hit]; rfl) trivial trivial trivial

theorem linked {c} {h : ViewHeap} (ok : Resource p g h tid frame cur i c world) :
    CapLinked p.wordWidth h g.pools g.atoms i cur c := by
  cases ok with
  | flat _ _ l _ => exact l
  | reclaimCopy _ pid pe mode sp _ _ _ _ | reclaimOwn _ pid pe mode sp _ _ _ _ =>
    refine ⟨_,_,_,_,pid,pe,sp.2.1,sp.1,?_⟩
    rw [mode]; trivial
  | _ => trivial

theorem Caps.link {h : ViewHeap} (res : Resources p g h tid frame cur i cs world) :
    ∀ c ∈ cs, CapLinked p.wordWidth h g.pools g.atoms i cur c := by
  induction cs generalizing world with
  | nil => exact fun _ m => nomatch m
  | cons c cs ih =>
    cases res with
    | cons hd tl _ =>
      intro d mem
      cases mem with
      | head => exact Transfer.linked hd
      | tail _ m => exact ih tl _ m

theorem More.caps (m : More i j) (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : Caps p g s.heap tid frame cur i cs world H) :
    Caps p g s.heap tid frame cur j cs world H := by
  have mid := (m.part Γ).resources (s := s) cl old.resources
  have res : Resources p g s.heap tid frame cur j cs world := by
    clear old
    induction cs generalizing world with
    | nil => cases mid; exact .nil
    | cons c cs ih =>
      cases mid with
      | cons hd tl op =>
        exact .cons (m.cap (cl _ (.head _)) hd) (ih (fun _ h => cl _ (.tail _ h)) tl) op
  refine ⟨res,Caps.link res,?_⟩
  intro c mem
  have hs := old.handles _ mem
  have closed := cl _ mem
  cases H <;> try trivial
  cases c <;> try trivial
  obtain ⟨tid,f,ci,ev,get,ag,hh⟩ := hs
  exact ⟨tid,f,ci,m.ids _ _ _ ev,get,(m.keeps Γ).subst (Bool.and_eq_true_iff.mp closed).2 ag,hh⟩

theorem More.values {vs zs effs} (m : More i j) (cl : ∀ v ∈ vs, ValTy.closedIn Γ v = true)
    (old : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur i vs zs effs) :
    RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur j vs zs effs := by
  induction vs generalizing zs effs with
  | nil => cases zs <;> cases effs <;> exact old
  | cons v vs ih =>
    cases zs <;> cases effs <;> try cases old
    rename_i a b
    obtain ⟨sat,vis⟩ := m.val (g := g) (s := s) (cl _ (.head _)) ⟨a,b.1⟩
    exact ⟨sat,vis,ih (fun _ h => cl _ (.tail _ h)) b.2⟩



section
open Prov
variable {bm : Placement.ByteMap}

private theorem splitTags {ds}
    (tags : TagCapListLive p s g bm tid frame cur i (cs ++ ds) world) :
    ∃ b rest, TagCapListLive p s g bm tid frame cur i cs b ∧
      TagCapListLive p s g bm tid frame cur i ds rest ∧ PCM.op b rest = some world := by
  induction cs generalizing world with
  | nil => exact ⟨_,_,.nil,tags,PCM.op_unit_left _⟩
  | cons c cs ih =>
    cases tags with
    | cons hd tl op =>
      obtain ⟨_,_,left,right,join⟩ := ih tl
      obtain ⟨_,pair,all⟩ := PCM.op_assoc_left join op
      exact ⟨_,_,.cons hd left pair,right,all⟩

private theorem consumeTags {ks} (con : x.consume ks cs = some y)
    (tags : TagCapListLive p s g bm tid frame cur i (x.liveCaps.map Prod.snd) world) :
    ∃ b rest, TagCapListLive p s g bm tid frame cur i cs b ∧
      TagCapListLive p s g bm tid frame cur i (y.liveCaps.map Prod.snd) rest ∧
      PCM.op b rest = some world := by
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  exact splitTags (tags.of_perm proj)

private theorem More.tagVal {ty z} (m : More i j) (cl : ValTy.closedIn Γ ty = true)
    (ok : GoodVal p g s.heap i cur eff ty z) (tag : ValProv p s g bm i cur eff ty z) :
    ValProv p s g bm j cur eff ty z := by
  have mid := SoundnessMemPack.Opening.Ext.tagValue (m.part Γ) cl ok tag
  cases ty <;> try exact ValProv.rebase (m.rest Γ) cl mid
  cases z <;> trivial

private theorem More.tagCap {c} (m : More i j) (cl : CapTy.closedIn Γ c = true)
    (tag : TagCapLive p s g bm tid frame cur (partialInst i j) c world) :
    TagCapLive p s g bm tid frame cur j c world := by
  cases c <;> try exact TagCapLive.rebase (m.rest Γ) cl tag
  case brand n =>
    cases tag with
    | other d _ _ _ =>
      change ((i.evalNom .brand n).map WorldPerm.brandPerm) = some world at d
      cases hit : i.evalNom .brand n <;> rw [hit] at d <;> cases d
      exact .other (by rw [denoteFlatCap,m.ids _ _ _ hit]; rfl) trivial trivial trivial
  case threadHandle n fn σ =>
    cases tag with
    | other d _ _ _ =>
      change ((i.evalNom .handle n).map WorldPerm.threadHandlePerm) = some world at d
      cases hit : i.evalNom .handle n <;> rw [hit] at d <;> cases d
      exact .other (by rw [denoteFlatCap,m.ids _ _ _ hit]; rfl) trivial trivial trivial

private theorem More.tags (m : More i j) (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (tags : TagCapListLive p s g bm tid frame cur i cs world) :
    TagCapListLive p s g bm tid frame cur j cs world := by
  have mid := SoundnessMemPack.Opening.Ext.tagList (m.part Γ) cl tags
  clear tags
  induction cs generalizing world with
  | nil => cases mid; exact .nil
  | cons c cs ih =>
    cases mid with
    | cons hd tl op =>
      exact .cons (m.tagCap (cl _ (.head _)) hd) (ih (fun _ h => cl _ (.tail _ h)) tl) op

private theorem More.tagVals {vs zs effs} (m : More i j) (cl : ∀ v ∈ vs, ValTy.closedIn Γ v = true)
    (old : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur i vs zs effs)
    (tags : Tagged p s g bm cur i vs zs effs) : Tagged p s g bm cur j vs zs effs := by
  induction vs generalizing zs effs with
  | nil => cases zs <;> cases effs <;> first | trivial | cases old
  | cons v vs ih =>
    cases zs <;> cases effs <;> try contradiction
    exact ⟨m.tagVal (cl _ (.head _)) ⟨old.1,old.2.1⟩ tags.1,
      ih (fun _ h => cl _ (.tail _ h)) old.2.2 tags.2⟩

private theorem stableTags {vs zs effs} (st : InstStable Γ i j)
    (cl : ∀ v ∈ vs, ValTy.closedIn Γ v = true)
    (tags : Tagged p s g bm cur i vs zs effs) : Tagged p s g bm cur j vs zs effs := by
  unfold Tagged at *
  generalize zs.zip effs = xs at *
  induction vs generalizing xs with
  | nil => cases xs <;> exact tags
  | cons v vs ih =>
    cases xs with
    | nil => cases tags
    | cons => exact ⟨ValProv.rebase st (cl _ (.head _)) tags.1,ih (fun _ h => cl _ (.tail _ h)) _ tags.2⟩

end

theorem sigInfo {sig} (valid : validSig env sig = true) :
    ∃ Δ, extend sig.quant.universals sig.quant.existsQuant = some Δ ∧
      (∀ v ∈ sig.paramVals, validV env sig.quant.universals v = true) ∧
      (∀ c ∈ sig.paramCaps, c.allowedInSig = true ∧ validC env sig.quant.universals c = true) ∧
      (∀ v ∈ sig.retVals, validV env Δ v = true) ∧
      (∀ c ∈ sig.retCaps, c.allowedInSig = true ∧ validC env Δ c = true) := by
  unfold validSig at valid
  have someRun {x : Option Unit} (h : x.isSome = true) : ∃ v, x = some v := by
    cases x <;> first | exact ⟨_,rfl⟩ | cases h
  obtain ⟨_,eq⟩ := someRun valid
  · obtain ⟨_,scope,run⟩ := option_bind_some eq
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨Δ,opened,run⟩ := option_bind_some run
    obtain ⟨_,vals,caps⟩ := option_bind_some run
    obtain ⟨v₁,v₂⟩ := Bool.and_eq_true_iff.mp (passed vals)
    obtain ⟨c₁,c₂⟩ := Bool.and_eq_true_iff.mp (passed caps)
    unfold FuncQuant.scope? at scope
    split at scope <;> cases scope
    exact ⟨Δ,opened,allOk v₁,fun _ m => Bool.and_eq_true_iff.mp (allOk c₁ _ m),
      allOk v₂,fun _ m => Bool.and_eq_true_iff.mp (allOk c₂ _ m)⟩

theorem satisfiesAt {rs ks} (act : Active p types s c t env g a ft)
    (expr : t.expr = .ret rs ks w) :
    t.hwStack = [] ∧ ∃ vs b, rs.mapM t.regs.find? = some vs ∧
      PCM.op b (.stackTopPerm t.tid t.frameId) = some a.frameWorld ∧
      (RetSpec.ofFunc a.func a.inst).SatisfiesAt p s.heap g.log g.pools g.atoms
        t.tid t.frameId t.curView vs (rs.map t.effView) b (some (ChildAt env s g)) := by
  obtain ⟨empty,dom,vs,b,rd,op,vals,caps⟩ := returns act expr
  obtain ⟨Δ,_,_,_,vc,cc⟩ := sigInfo act.ctrl.valid
  obtain ⟨j,ext,m⟩ := supply a.inst w
  rw [dom] at ext
  have full := m.caps (Γ := Δ) (s := s)
    (fun _ h => (Bool.and_eq_true_iff.mp (cc _ h).2).1) caps
  exact ⟨empty,vs,b,rd,op,j,ext,m.values (g := g) (s := s) (Γ := Δ)
    (fun _ h => (Bool.and_eq_true_iff.mp (vc _ h)).1) vals,full.resources,full.linked,full.handles⟩



section
open Prov
variable {bm : Placement.ByteMap} {msgs : Placement.MsgMap}

private theorem finishTags {ks stk} (wf : CtxWf x) (old : StackMatches i x stk)
    (all : TagCapListLive p s g bm tid frame cur i (x.liveCaps.map Prod.snd) world)
    (con : x.consume ks cs = some y) (done : y.finish = true) :
    stk = [] ∧ ∃ b, TagCapListLive p s g bm tid frame cur i cs b ∧
      PCM.op b (.stackTopPerm tid frame) = some world := by
  obtain ⟨count,top⟩ := Bool.and_eq_true_iff.mp done
  cases eq : y.top with
  | none => rw [eq] at top; cases top
  | some k =>
    rw [eq] at top
    have cap : y.cap k = some (.stackTop 0 0) := of_decide_eq_true top
    have mem := memCaps.mpr ⟨k,cap⟩
    obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
    have proj := perms perm
    rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
    obtain ⟨_,hit⟩ := memCaps.mp (proj.symm.subset (List.mem_append_right _ mem))
    have zero := old.1 _ _ _ hit
    obtain ⟨b,rest,sat,other,op⟩ := consumeTags con all
    have size : (y.liveCaps.map Prod.snd).length = 1 :=
      (List.length_map Prod.snd).trans ((Ctx.consume_wf wf con).count.symm.trans (Nat.beq_eq.mp count))
    have one : y.liveCaps.map Prod.snd = [.stackTop 0 0] := by
      generalize y.liveCaps.map Prod.snd = ls at mem size ⊢
      cases ls with
      | nil => cases size
      | cons c cs =>
        cases List.eq_nil_of_length_eq_zero (Nat.succ.inj size)
        cases mem with
        | head => rfl
        | tail _ m => cases m
    have r := other
    rw [one] at r
    refine ⟨List.eq_nil_of_length_eq_zero zero.symm,b,sat,?_⟩
    cases r with
    | cons hd tl join =>
      cases tl
      cases hd with
      | other d _ _ _ =>
        cases d
        cases (PCM.op_unit_right _).symm.trans join
        exact op


theorem returnTags {rs ks} (act : Active p types s c t env g a ft)
    (inv : ProvInv p types env s g bm msgs) (expr : t.expr = .ret rs ks w) :
    t.hwStack = [] ∧ ∃ vs b, rs.mapM t.regs.find? = some vs ∧
      PCM.op b (.stackTopPerm t.tid t.frameId) = some a.frameWorld ∧
      ∃ j, RetSatisfiesAtWith p s g bm t.tid t.frameId t.curView (RetSpec.ofFunc a.func a.inst)
        vs (rs.map t.effView) b j (some (ChildAt env s g)) := by
  obtain ⟨_,run⟩ := act.check
  rw [expr,verifyExpr] at run
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,done,_⟩ := option_bind_some run
  obtain ⟨_,pre,tr⟩ := option_bind_some tr
  obtain ⟨_,sub,con⟩ := option_bind_some tr
  obtain ⟨guarded,args⟩ := Bool.and_eq_true_iff.mp (passed pre)
  have ws := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guarded).1).1
  obtain ⟨tags,values⟩ := (activeTags act inv).1.1
  obtain ⟨empty,b,out,op⟩ := finishTags act.act.context act.act.stack tags con (passed done)
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  have old := (activeCaps act).perm proj
  have rel := realizes a.inst w
  have caps := Caps.back rel sub (fun _ _ => .inr rfl)
    (H := some (ChildAt env s g)) (g := g)
    ⟨out.toCapListVis,fun _ m => old.linked _ (List.mem_append_left _ m),
      fun _ m => old.handles _ (List.mem_append_left _ m)⟩
  have tag := (tagList rel sub).2 (fun _ _ => .inr rfl) out
  obtain ⟨vs,rd,ok⟩ := readings act args
  have val := (Transfer.values (g := g) rel).mp ok
  have vt := (substTags rel).mp (readTags (t := t) args rd values)
  obtain ⟨Δ,_,_,_,vc,cc⟩ := sigInfo act.ctrl.valid
  obtain ⟨j,ext,m⟩ := supply a.inst w
  have dom : w.domain = a.func.quant.existsQuant := of_decide_eq_true (Bool.and_eq_true_iff.mp ws).1
  rw [dom] at ext
  have cv : ∀ v ∈ a.func.retVals, v.closedIn Δ = true := fun _ h => (Bool.and_eq_true_iff.mp (vc _ h)).1
  have cp : ∀ c ∈ a.func.retCaps, c.closedIn Δ = true := fun _ h => (Bool.and_eq_true_iff.mp (cc _ h).2).1
  have full := m.caps (s := s) cp caps
  exact ⟨empty,vs,b,rd,op,j,ext,m.values (g := g) (s := s) cv val,m.tags cp tag,
    full.linked,full.handles,m.tagVals cv val vt⟩

end

end Transfer

namespace Frame
variable {tid : Nat} {b : ThreadGhost} {w w' f f' x₁ x₂ : WorldPerm}

private def replaceThread (tid : Nat) (b : ThreadGhost) (k : Nat) (v : ThreadGhost) :=
  if k = tid then b else v

private def threadProduct (xs : List (Nat × ThreadGhost)) :=
  worldProduct (xs.map (fun x => x.2.threadWorld))

private theorem skip_threads {xs : List (Nat × ThreadGhost)}
    (absent : ∀ a ∈ xs, a.1 ≠ tid) :
    SortedMap.mapWithKeyList (replaceThread tid b) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_right (absent x (.head _)),
      ih (fun a m => absent a (.tail _ m))]

theorem thread_hole {xs : List (Nat × ThreadGhost)}
    (sorted : xs.Pairwise (fun a b => LinOrd.lt a.1 b.1))
    (mem : (tid,a) ∈ xs) (prod : threadProduct xs = some w) :
    ∃ rest, PCM.op a.threadWorld rest = some w ∧ ∀ b,
      threadProduct (SortedMap.mapWithKeyList (replaceThread tid b) xs) =
        PCM.op b.threadWorld rest := by
  induction xs generalizing w with
  | nil => cases mem
  | cons x xs ih =>
    cases sorted with
    | cons lt sorted =>
      change (worldProduct _ >>= PCM.op x.2.threadWorld) = some w at prod
      obtain ⟨tail,sub,op⟩ := option_bind_some prod
      rcases List.mem_cons.mp mem with eq | m
      · subst x
        refine ⟨tail,op,fun b => ?_⟩
        rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_left rfl,
          skip_threads (fun v mv => (LinOrd.ne_of_lt (lt v mv)).symm)]
        change (worldProduct _ >>= PCM.op b.threadWorld) = _
        rw [sub]; rfl
      obtain ⟨r,ar,hole⟩ := ih sorted m sub
      obtain ⟨d,xd,ad⟩ := PCM.op_assoc_swap ar op
      refine ⟨d,ad,fun b => ?_⟩
      rw [SortedMap.mapWithKeyList,replaceThread,ite_eq_right (LinOrd.ne_of_lt (lt _ m))]
      change (threadProduct _ >>= PCM.op x.2.threadWorld) = _
      rw [hole,PCM.op_comm b.threadWorld r]
      have assoc := PCM.op_assoc x.2.threadWorld r b.threadWorld
      rw [xd] at assoc
      rw [← assoc,PCM.op_comm b.threadWorld d]
      rfl

def revise (g : ConcGhost) (tid : Nat) (b : ThreadGhost) (tw gw : WorldPerm) :=
  {g with threads := g.threads.mapWithKey (replaceThread tid b), threadWorld := tw, globalWorld := gw}

theorem revise_same {tw gw} (look : g.threads.find? tid = some a) :
    (revise g tid b tw gw).threads.find? tid = some b := by
  dsimp only [revise]
  rw [SortedMap.find?_mapWithKey,look,Option.map_some,replaceThread,ite_eq_left rfl]

theorem revise_ne {tw gw k} (ne : k ≠ tid) :
    (revise g tid b tw gw).threads.find? k = g.threads.find? k := by
  dsimp only [revise]
  rw [SortedMap.find?_mapWithKey]
  cases g.threads.find? k with
  | none => rfl
  | some => rw [Option.map_some,replaceThread,ite_eq_right ne]

theorem revise_handles {u : ThreadState} {tw gw} {d : Activation}
    (look : g.threads.find? tid = some a) (root : b.rootRet = a.rootRet) (joined : u.joined = false)
    (prior : HandleMatches env s g.threads d) :
    HandleMatches env (install s tid u) (revise g tid b tw gw).threads d := by
  intro k v fn σ cap
  obtain ⟨j,child,bg,sig,nom,hj,hg,live,childSig,ret⟩ := prior k v fn σ cap
  by_cases eq : j = tid
  · subst j
    rw [look] at hg
    cases hg
    refine ⟨tid,u,b,sig,nom,SortedMap.find?_insert_same _ _ _,revise_same look,
      joined,childSig,?_⟩
    rw [root]; exact ret
  exact ⟨j,child,bg,sig,nom,(SortedMap.find?_insert_ne _ _ eq).trans hj,
    (revise_ne eq).trans hg,live,childSig,ret⟩


variable {n : Nat} {u : ThreadState} {tw gw : WorldPerm}

def Fixed (tid n : Nat) : Key → Prop
  | .stackTop id f => id ≠ tid ∨ n ≤ f
  | .threadHandle id | .effect .sync id => id ≠ tid
  | _ => True

def Same (tid n : Nat) (w w' : WorldPerm) :=
  ∀ k, Fixed tid n k → w'.lookup k = w.lookup k

theorem Same.frame {x y} (eq : Same tid n w w') (left : PCM.op w f = some x)
    (right : PCM.op w' f = some y) : Same tid n x y := by
  intro k hk
  have hyp := SortedFinMap.op_lookup right k
  rw [eq k hk] at hyp
  exact Option.some.inj (hyp.symm.trans (SortedFinMap.op_lookup left k))

theorem same_remove {key} (excl : ¬Fixed tid n key)
    (op : PCM.op w' (SortedFinMap.singleton key (.share .one)) = some w) : Same tid n w w' := by
  intro k hk
  have eq := SortedFinMap.op_lookup op k
  rw [SortedFinMap.lookup_singleton_ne (show k ≠ key from fun e => excl (e ▸ hk)),
    PCM.op_unit_right] at eq
  exact Option.some.inj eq

/-- Stack/handle edits and feature discovery both leave these keys fixed. -/
def Protected (tid n : Nat) (k : Key) : Prop :=
  match k with
  | .feat _ => False
  | _ => Fixed tid n k

def Preserves (tid n : Nat) (w w' : WorldPerm) :=
  ∀ k, Protected tid n k → w'.lookup k = w.lookup k

theorem Same.preserves (h : Same tid n w w') : Preserves tid n w w' := by
  intro k hk
  apply h
  cases k <;> first | exact hk | trivial

theorem Preserves.frame {x y} (eq : Preserves tid n w w') (left : PCM.op w f = some x)
    (right : PCM.op w' f = some y) : Preserves tid n x y := by
  intro k hk
  have hyp := SortedFinMap.op_lookup right k
  rw [eq k hk] at hyp
  exact Option.some.inj (hyp.symm.trans (SortedFinMap.op_lookup left k))

def Features (w : WorldPerm) := ∀ f, w.lookup (.feat f) = .empty ∨ w.lookup (.feat f) = .imm

theorem preserved_heap {l} {s' : ConcState} (ok : ConcHeapSat p s l g.pools g.atoms w)
    (eq : Preserves tid n w w') (feat : Features w')
    (sound : ∀ f, w'.lookup (.feat f) = .imm → s'.caps f = true)
    (fresh : FreshKeys s'.nextTid s'.threads w') (heap : s'.heap = s.heap)
    (addr : s'.nextAddr = s.nextAddr) : ConcHeapSat p s' l g.pools g.atoms w' := by
  have hs : HeapSat p s.heap.raw w' := by
    refine ⟨ok.heap.geometry,ok.heap.statics,?_,?_,?_,?_,
      feat⟩
    · intro l o; rw [eq (.slot l o) trivial]; exact ok.heap.slots l o
    · intro l; rw [eq (.baseOwn l) trivial]; exact ok.heap.bases l
    · intro l; rw [eq (.stackFrame l) trivial]; exact ok.heap.stacks l
    intro r l o; rw [eq (.reclaim r l o) trivial]; exact ok.heap.tickets r l o
  have loans : PoolTableWf p s.heap l g.pools g.atoms w' := by
    have old := ok.loans
    refine ⟨old.static,?_,old.permanent,?_,?_,?_,?_,old.writes,old.frozen,old.entries⟩
    · rw [eq (.poolCap 0) trivial]; exact old.staticCap
    · intro r; rw [eq (.poolCap r) trivial]; exact old.authority r
    · intro r; rw [eq (.poolDead r) trivial]; exact old.destroyed r
    · intro r l i; rw [eq (.reclaim r l i) trivial]; exact old.present r l i
    intro r pe hit
    have ticket := old.tickets _ _ hit
    unfold PoolEntry.Tickets at ticket ⊢
    cases mode : pe.mode <;> rw [mode] at ticket <;>
      exact ⟨ticket.1,fun l i => (eq (.reclaim r l i) trivial).trans (ticket.2 l i)⟩
  refine ⟨fresh,?_,?_,ok.history,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,sound⟩
  all_goals try rw [heap]
  all_goals try rw [addr]
  exact ok.consistent
  exact ok.code
  exact hs
  exact loans
  exact ok.atomic
  · intro l i ph a
    obtain ⟨d,get⟩ := ok.atomicSlots _ _ _ a
    exact ⟨d,(eq (.slot l i) trivial).trans get⟩
  exact ok.positive
  exact ok.water
  exact ok.fence
  exact ok.sc
  exact ok.sliceInitBound
  exact ok.fieldOriginsBound

theorem same_heap {l} {s' : ConcState} (ok : ConcHeapSat p s l g.pools g.atoms w)
    (eq : Same tid n w w') (fresh : FreshKeys s'.nextTid s'.threads w') (heap : s'.heap = s.heap)
    (addr : s'.nextAddr = s.nextAddr) (caps : s'.caps = s.caps) :
    ConcHeapSat p s' l g.pools g.atoms w' := by
  exact preserved_heap (g := g) ok eq.preserves
    (fun f => by rw [eq (.feat f) trivial]; exact ok.heap.featImm f)
    (fun f => by rw [eq (.feat f) trivial,caps]; exact ok.featSound f) fresh heap addr

theorem freshKeys (act : Active p types s c t env g a ft)
    (inc : t.nextFrameId ≤ u.nextFrameId) (same : Preserves t.tid u.nextFrameId g.globalWorld gw) :
    FreshKeys s.nextTid (s.threads.insert c.tid u) gw := by
  have old := (act.valid.heap _ (packLogExt_refl _) act.valid.history).toFreshKeys
  refine ⟨?_,?_⟩
  · intro j le
    have ne : j ≠ t.tid := fun e => Nat.not_le_of_lt act.bound (by rw [e,act.tid] at le; exact le)
    obtain ⟨tops,sync,handle⟩ := old.freshTid j le
    exact ⟨fun f => (same (.stackTop j f) (.inl ne)).trans (tops f),(same (.effect .sync j) ne).trans sync,
      (same (.threadHandle j) ne).trans handle⟩
  intro j v f hit ge
  by_cases e : j = c.tid
  · subst j
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    have prior := old.freshFrame c.tid t
    apply (same (.stackTop c.tid f) (Or.inr ge)).trans
    exact prior f act.get (Nat.le_trans inc ge)
  rw [SortedMap.find?_insert_ne _ _ e] at hit
  exact (same (.stackTop j f) (.inl (fun eq => e (eq.trans act.tid)))).trans (old.freshFrame j v f hit ge)


def Fits (global w w' : WorldPerm) :=
  ∀ r, PCM.op w r = some global → ∃ v, PCM.op w' r = some v

structure Edit (global : WorldPerm) (tid n : Nat) (w w' : WorldPerm) : Prop where
  same : Same tid n w w'
  fits : Fits global w w'

theorem Edit.remove {key global} (fixed : ¬Fixed tid n key)
    (op : PCM.op w' (SortedFinMap.singleton key (.share .one)) = some w) :
    Edit global tid n w w' := by
  refine ⟨same_remove fixed op,?_⟩
  intro r joined
  rw [PCM.op_comm] at op
  obtain ⟨u,new,_⟩ := PCM.op_assoc_right op joined
  exact ⟨u,new⟩

theorem Edit.frame {x y global} (e : Edit global tid n w w') (left : PCM.op w f = some x)
    (right : PCM.op w' f = some y) : Edit global tid n x y := by
  refine ⟨e.same.frame left right,?_⟩
  intro r prod
  obtain ⟨_,jr,op⟩ := PCM.op_assoc_right left prod
  obtain ⟨_,op'⟩ := e.fits _ op
  obtain ⟨_,pair,new⟩ := PCM.op_assoc_left jr op'
  cases right.symm.trans pair
  exact ⟨_,new⟩

theorem extendBody {l log pools atoms}
    (body : ThreadBodyWf p types env s log pools atoms t a) (le : PackLogExt log l) :
    ThreadBodyWf p types env s l pools atoms t a := by
  unfold ThreadBodyWf at body ⊢
  cases done : t.completed <;> rw [done] at body
  · obtain ⟨live,act,tr,ctrl,fr,st,prod⟩ := body
    exact ⟨live,extendAct act le,tr,ctrl,extendFrames fr le,st,prod⟩
  obtain ⟨fs,stk,sg,ret⟩ := body
  refine ⟨fs,stk,sg,?_⟩
  split
  · rename_i e; rw [ite_eq_left e] at ret; exact ret
  rename_i e
  rw [ite_eq_right e] at ret
  exact ⟨ret.1,ret.2.mono (View.refl _) (fun _ _ _ _ sat vis => ⟨sat.mono_log le,vis.mono_log le⟩)
    (fun _ _ caps => caps.mono_log le (fun _ z => z.mono_log le)) (fun _ _ _ _ => id)⟩


theorem commitPreserved {P : WorldPerm → Prop} (act : Active p types s c t env g a ft)
    (root : b.rootRet = a.rootRet) (live : u.joined = false) (idEq : u.tid = t.tid)
    (inc : t.nextFrameId ≤ u.nextFrameId) (cur : u.curView = t.curView)
    (sameThread : Preserves t.tid u.nextFrameId a.threadWorld b.threadWorld)
    (fits : ∀ rest, PCM.op a.threadWorld rest = some g.globalWorld →
      ∃ gw, PCM.op b.threadWorld rest = some gw ∧ P gw ∧ Features gw ∧
        ∀ f, gw.lookup (.feat f) = .imm → s.caps f = true)
    (view : u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView)
    (used : u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length)
    (body : ThreadBodyWf p types env s g.log g.pools g.atoms u b)
    (hm : u.completed = none → HandleMatches env s g.threads b.toActivation ∧
      ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    ∃ tw gw, P gw ∧
      ConcGhost.Valid p types (install s c.tid u) env (revise g c.tid b tw gw) := by
  have sep := act.valid.separated
  obtain ⟨others,joined,hole⟩ := thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp act.ghost) sep.threads
  obtain ⟨rest,pair,full⟩ := PCM.op_assoc_right joined sep.total
  obtain ⟨gw,new,post,features,sound⟩ := fits rest full
  obtain ⟨tw,tp,last⟩ := PCM.op_assoc_left pair new
  let d := revise g c.tid b tw gw
  have hit : d.threads.find? c.tid = some b := revise_same act.ghost
  have transport (v) : HandleMatches env s g.threads v →
      HandleMatches env (install s c.tid u) d.threads v := revise_handles act.ghost root live
  have same := sameThread.frame full new
  have threads := SoundnessPureGhost.unchanged_valid act.valid (fun _ ne => revise_ne ne) transport
  refine ⟨tw,gw,post,act.valid.history,⟨(hole b).trans tp,sep.pools,last⟩,?_,?_,
    threads ?_ rfl rfl⟩
  · intro k obj msg look mem matchesObj
    rcases act.valid.atomicWitness k obj msg look mem matchesObj with ⟨j,v,bg,y,hv,hb,slot,ts,rel⟩ | loan
    · left
      by_cases eq : j = c.tid
      · subst j
        cases act.get.symm.trans hv
        cases act.ghost.symm.trans hb
        exact ⟨_,u,b,y,SortedMap.find?_insert_same ..,hit,
          (sameThread (.slot _ _) trivial).trans slot,cur.symm ▸ ts,cur.symm ▸ rel⟩
      exact ⟨j,v,bg,y,(SortedMap.find?_insert_ne _ _ eq).trans hv,
        (revise_ne eq).trans hb,slot,ts,rel⟩
    exact .inr loan
  · intro l le ok
    exact preserved_heap (g := g) (act.valid.heap l le ok) same features sound (freshKeys act inc same) rfl rfl
  · intro l le
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? _) _
    rw [SortedMap.find?_insert_same,hit]
    refine .some ⟨idEq.trans act.tid,act.bound,
      ⟨⟨view.1,view.2.1,view.2.2,?extended⟩,used,extendBody body le⟩,
      fun done => ⟨transport _ (hm done).1,fun f m => transport _ ((hm done).2 f m)⟩⟩
    change BytesVisible s.heap b.threadWorld u.curView
    rw [cur]
    intro l o
    rw [sameThread (.slot l o) trivial]; exact act.thread.views.readable l o

theorem commitValid (act : Active p types s c t env g a ft)
    (root : b.rootRet = a.rootRet) (live : u.joined = false) (idEq : u.tid = t.tid)
    (inc : t.nextFrameId ≤ u.nextFrameId) (cur : u.curView = t.curView)
    (edit : Edit g.globalWorld t.tid u.nextFrameId a.threadWorld b.threadWorld)
    (view : u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView)
    (used : u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length)
    (body : ThreadBodyWf p types env s g.log g.pools g.atoms u b)
    (hm : u.completed = none → HandleMatches env s g.threads b.toActivation ∧
      ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    ∃ tw gw, Same t.tid u.nextFrameId g.globalWorld gw ∧
      ConcGhost.Valid p types (install s c.tid u) env (revise g c.tid b tw gw) := by
  refine commitPreserved act root live idEq inc cur edit.same.preserves ?_ view used body hm
  intro rest full
  obtain ⟨gw,new⟩ := edit.fits rest full
  have same := edit.same.frame full new
  have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
  exact ⟨_,new,same,
    fun f => by rw [same (.feat f) trivial]; exact heap.heap.featImm f,
    fun f => by rw [same (.feat f) trivial]; exact heap.featSound f⟩

theorem commit (act : Active p types s c t env g a ft) {ev}
    (run : Conc.transition p ft mmio ext limit s t c = some (s,u,ev))
    (root : b.rootRet = a.rootRet) (live : u.joined = false) (idEq : u.tid = t.tid)
    (inc : t.nextFrameId ≤ u.nextFrameId) (cur : u.curView = t.curView)
    (edit : Edit g.globalWorld t.tid u.nextFrameId a.threadWorld b.threadWorld)
    (view : u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView)
    (used : u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length)
    (body : ThreadBodyWf p types env s g.log g.pools g.atoms u b)
    (hm : u.completed = none → HandleMatches env s g.threads b.toActivation ∧
      ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    Sound p types mmio ext limit s c := by
  obtain ⟨tw,gw,_,valid⟩ := commitValid act root live idEq inc cur edit view used body hm
  exact ⟨_,_,act.run run,act.wf.verified,act.wf.collected,act.wf.status,
    fun _ => ⟨env,_,act.idx,valid⟩⟩

theorem fixedTracked {key next} (tr : TrackedKey next key) : Fixed tid n key := by
  cases key <;> first | exact True.intro | cases tr

private theorem controlAccess {ev : ConcAction}
    (kind : ev = .call ∨ ev = .ret ∨ ∃ k, ev = .join k) :
    AccessDelta s g c ⟨c.tid,ev⟩ := by
  rcases kind with rfl | rfl | ⟨_,rfl⟩
  all_goals
    refine ⟨fun _ _ _ e => (nomatch e),fun _ _ _ _ e => (nomatch e),fun _ _ e => (nomatch e),
      ?_,?_,fun _ _ _ _ _ e => (nomatch e)⟩
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq

-- Fixed excludes the actor's own handle. Keep the stronger equality given
-- by the actual stack and sync token operations for calls and returns.
private def SameHandles (w w' : WorldPerm) :=
  ∀ m, w'.lookup (.threadHandle m) = w.lookup (.threadHandle m)

private theorem dropStack {id f} (op : PCM.op (.stackTopPerm id f) w' = some w) :
    SameHandles w w' := by
  intro m
  have eq := SortedFinMap.op_lookup op (.threadHandle m)
  rw [WorldPerm.stackTopPerm,SortedFinMap.lookup_singleton_ne (by intro h; cases h),
    PCM.op_unit_left] at eq
  exact Option.some.inj eq

private theorem commitGhostExact (act : Active p types s c t env g a ft) {ev}
    (run : Conc.transition p ft mmio ext limit s t c = some (s,u,ev))
    (kind : ev = .call ∨ ev = .ret)
    (handles : SameHandles a.threadWorld b.threadWorld)
    (active : ∀ m, b.threadWorld.lookup (.threadHandle m) = .share .one → u.completed = none)
    (root : b.rootRet = a.rootRet) (live : u.joined = false) (idEq : u.tid = t.tid)
    (inc : t.nextFrameId ≤ u.nextFrameId) (cur : u.curView = t.curView)
    (edit : Edit g.globalWorld t.tid u.nextFrameId a.threadWorld b.threadWorld)
    (view : u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView)
    (used : u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length)
    (body : ThreadBodyWf p types env s g.log g.pools g.atoms u b)
    (hm : u.completed = none → HandleMatches env s g.threads b.toActivation ∧
      ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    Committed p types mmio ext limit s env g c u b := by
  obtain ⟨tw,gw,same,valid⟩ := commitValid act root live idEq inc cur edit view used body hm
  let d := revise g c.tid b tw gw
  have hit : d.threads.find? c.tid = some b := revise_same act.ghost
  have ns : ∀ k, ev ≠ .spawn k := by rcases kind with rfl | rfl <;> intro k eq <;> cases eq
  have nj : ∀ k, ev ≠ .join k := by rcases kind with rfl | rfl <;> intro k eq <;> cases eq
  refine ⟨_,_,d,act.run run,⟨act.wf.status,fun _ => valid,rfl,
    fun _ ne _ _ => ⟨revise_ne ne,.inl (SortedMap.find?_insert_ne _ _ ne)⟩,
    fun empty => (same (.effect .exit 0) trivial).trans empty,?_,?_,
    controlAccess (kind.imp_right Or.inl),
    ⟨Nat.le_refl _,Nat.le_refl _,packLogExt_refl _,
      (act.valid.heap _ (packLogExt_refl _) act.valid.history).consistent.ordered,.inl ⟨rfl,rfl⟩⟩⟩,rfl,rfl,rfl,rfl,SortedMap.find?_insert_same ..,hit,
    fun _ ne => .inl ⟨SortedMap.find?_insert_ne _ _ ne,revise_ne ne⟩⟩
  · refine ⟨fun k e => (ns k e).elim,fun k e => (nj k e).elim,?_,?_⟩
    · intro m a' _ _ get held _
      cases act.ghost.symm.trans get
      have kept := (handles m).trans held
      exact ⟨u,b,SortedMap.find?_insert_same ..,hit,active m kept,kept⟩
    intro _ m b' get held
    cases hit.symm.trans get
    exact ⟨a,act.ghost,fun e => held ((handles m).trans e)⟩
  refine ⟨fun l o _ e => (same (.slot l o) trivial).trans e,
    fun pid e ne => (ne ((same (.poolDead pid) trivial).trans e)).elim,?_,?_,
    fun _ pe w _ _ get mem atom => .inl ⟨pe,w,get,mem,atom⟩,?_,
    fun _ pe w _ get live mem _ ne _ => .inl ⟨pe,get,live,w,mem,ne⟩,
    fun _ pe w _ get dead mem _ ne _ => .inl ⟨pe,get,dead,w,mem,ne⟩,
    fun k _ _ e => (nj k e).elim⟩
  · intro key tracked old
    have eq := same key (by cases key <;> first | exact True.intro | cases tracked)
    exact old.imp (eq.trans ·) (eq.trans ·)
  · intro j tg key _ get atom
    by_cases eq : j = c.tid
    · subst j
      cases hit.symm.trans get
      rw [edit.same key (by cases key <;> first | exact True.intro | cases atom)] at atom
      exact .inl ⟨a,act.ghost,atom⟩
    exact .inl ⟨tg,(revise_ne eq).symm.trans get,atom⟩
  intro a' key get tr held _
  cases act.ghost.symm.trans get
  exact .inl ⟨b,hit,fun eq => held ((edit.same key (fixedTracked tr)).symm.trans eq)⟩


private theorem commitGhost (act : Active p types s c t env g a ft) {ev}
    (run : Conc.transition p ft mmio ext limit s t c = some (s,u,ev))
    (kind : ev = .call ∨ ev = .ret)
    (handles : SameHandles a.threadWorld b.threadWorld)
    (active : ∀ m, b.threadWorld.lookup (.threadHandle m) = .share .one → u.completed = none)
    (root : b.rootRet = a.rootRet) (live : u.joined = false) (idEq : u.tid = t.tid)
    (inc : t.nextFrameId ≤ u.nextFrameId) (cur : u.curView = t.curView)
    (edit : Edit g.globalWorld t.tid u.nextFrameId a.threadWorld b.threadWorld)
    (view : u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView)
    (used : u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length)
    (body : ThreadBodyWf p types env s g.log g.pools g.atoms u b)
    (hm : u.completed = none → HandleMatches env s g.threads b.toActivation ∧
      ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    Witness p types mmio ext limit s env g c :=
  (commitGhostExact act run kind handles active root live idEq inc cur edit view used body hm).forget

theorem pop {ret} (act : Active p types s c t env g a ft)
    (op : PCM.op ret (.stackTopPerm t.tid t.frameId) = some a.frameWorld) :
    Edit g.globalWorld t.tid t.nextFrameId a.frameWorld ret := by
  refine Edit.remove (key := .stackTop t.tid t.frameId) ?_ op
  intro bad
  have bound := Or.resolve_left bad (fun ne => ne rfl)
  have old := act.valid.heap _ (packLogExt_refl _) act.valid.history
  have empty := old.freshFrame c.tid t t.frameId act.get bound
  rw [← act.tid] at empty
  obtain ⟨_,_,_,_,full⟩ := ConcStateWf.thread_disjoint_world act.valid act.ghost
  obtain ⟨_,_,fr⟩ := option_bind_some act.prod
  obtain ⟨_,_,outer⟩ := PCM.op_assoc_right fr full
  rw [PCM.op_comm] at op
  obtain ⟨_,_,final⟩ := PCM.op_assoc_right op outer
  have atKey := SortedFinMap.op_lookup final (.stackTop t.tid t.frameId)
  rw [empty,WorldPerm.stackTopPerm,SortedFinMap.lookup_singleton_eq] at atKey
  have ex := Perm.exclusive_share_one _ _ atKey
  rw [ex,PCM.op_unit_right] at atKey
  cases atKey

theorem Edit.thenDrop {global key v} (e : Edit global tid n w w')
    (fixed : ¬Fixed tid n key) (op : PCM.op v (SortedFinMap.singleton key (.share .one)) = some w') :
    Edit global tid n w v := by
  refine ⟨fun k hk => (same_remove fixed op k hk).trans (e.same k hk),?_⟩
  intro r j
  obtain ⟨_,j'⟩ := e.fits _ j
  exact (Edit.remove fixed op).fits _ j'

end Frame

-- The outer return caps are Send. Recursing into a pack uses packability
-- instead, which also rules out handles hidden inside owned fields.
theorem sendClear {tid frame v i cs world}
    (act : Active p types s c t env g a ft)
    (vis : CapListVis p s.heap g.pools g.atoms g.log
      (OwnedEntry p s.heap g.pools g.atoms g.log) tid frame v i cs world)
    (send : ∀ cap ∈ cs, cap.isSend p.schema p.packs = true) :
    ∀ m, world.lookup (.threadHandle m) = .empty := by
  let allowed := fun cap : C => cap.packable = true ∨ cap.isSend p.schema p.packs = true
  let clear := fun w : WorldPerm => ∀ m, w.lookup (.threadHandle m) = .empty
  have hidden {e pd arm} (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm) :
      ∀ cap ∈ e.caps arm, allowed cap := by
    have pk := SoundnessMemPack.checkedPacks act.idx act.wf.verified
    exact fun cap mem => .inl (SoundnessPureGhost.hidden_ok act.idx pk sat cap mem)
  have flat {i cap w} (den : denoteFlatCap p.wordWidth i tid frame cap = some w) (ok : allowed cap) :
      clear w := by
    rcases ok with pk | can
    · exact SoundnessPureGhost.flat_clear den pk
    cases cap <;> try exact SoundnessPureGhost.flat_clear den rfl
    all_goals try contradiction
    case brand =>
      rw [denoteFlatCap] at den
      obtain ⟨_,_,rfl⟩ := SoundnessPureGhost.unmap den
      exact fun _ => SortedFinMap.lookup_singleton_ne (by intro eq; cases eq) _
    case effect e => cases e <;> first | exact SoundnessPureGhost.flat_clear den rfl | cases can
  refine CapListVis.rec
    (motive_1 := fun _ _ _ _ w _ => clear w)
    (motive_2 := fun _ _ _ _ _ w _ => clear w)
    (motive_3 := fun _ _ _ w _ => clear w)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ c w _ => allowed c → clear w)
    (motive_6 := fun _ cs w _ => (∀ c ∈ cs, allowed c) → clear w)
    (fun _ _ => rfl) (fun _ _ _ _ _ ih => ih)
    (fun _ sat _ _ _ _ _ _ _ _ ih => ih (hidden sat))
    (fun _ => rfl) (fun _ _ _ op x y => SoundnessPureGhost.NoHandles.join op x y)
    (fun _ => rfl) (fun _ _ _ _ op x y => SoundnessPureGhost.NoHandles.join op x y)
    True.intro (fun _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun den _ _ _ => flat den)
    (fun _ _ rd _ _ _ => ?_)
    (fun _ _ _ op ih _ => SoundnessPureGhost.NoHandles.join op SoundnessPureGhost.slots_clear ih)
    (fun den _ _ _ _ _ _ _ _ _ => flat den)
    (fun den _ _ _ _ _ _ _ _ _ => flat den)
    (fun _ sat _ _ _ ih _ => ih (hidden sat))
    (fun _ _ => rfl)
    (fun _ _ op x y ok => SoundnessPureGhost.NoHandles.join op
      (x (ok _ (.head _))) (y (fun _ m => ok _ (.tail _ m))))
    vis (fun cap mem => .inr (send cap mem))
  unfold ByteRange.readWorld Option.map at rd
  split at rd
  · cases rd; exact fun _ => rfl
  split at rd <;> cases rd; exact SoundnessPureGhost.slots_clear

theorem childCommit (h : Active p types s c t env g a ft) {rs ks w vs b out}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (child : 0 < t.tid)
    (empty : t.hwStack = []) (rd : rs.mapM t.regs.find? = some vs)
    (op : PCM.op b (.stackTopPerm t.tid t.frameId) = some a.frameWorld)
    (nil : a.saved = []) (strip : a.rootRet.stripSync = true)
    (send : ∀ cap ∈ a.rootRet.caps, cap.isSend p.schema p.packs = true)
    (remove : out = b ∨ PCM.op out (.effectPerm .sync t.tid) = some b)
    (done : a.rootRet.Satisfies p s.heap g.log g.pools g.atoms t.tid t.frameId t.curView vs out)
    (j : Inst) :
    Committed p types mmio ext limit s env g c {t with completed := some vs}
      {a with inst := j,retWorld := out,threadWorld := out} := by
  have ⟨_,_,_,caps,_⟩ := done
  let u := {t with completed := some vs}
  let bg := {a with inst := j,retWorld := out,threadWorld := out}
  have run : Conc.transition p ft mmio ext limit s t c = some (s,u,.ret) := by
    have ne : (t.tid == 0) = false :=
      Bool.eq_false_iff.mpr (fun e => Nat.ne_of_gt child (Nat.beq_eq.mp e))
    rw [Conc.transition,expr]
    dsimp only
    rw [Conc.resume,empty,rd,root]
    dsimp only
    rw [ne]
    unfold u; rw [empty,root,← h.choice.1]; rfl
  have prod := h.prod
  rw [nil] at prod
  have same : a.frameWorld = a.threadWorld :=
    Option.some.inj ((PCM.op_unit_right _).symm.trans prod)
  have edit : Frame.Edit g.globalWorld t.tid t.nextFrameId a.threadWorld out := by
    rw [← same]
    have pop := Frame.pop h op
    change out = b ∨ PCM.op out (.effectPerm .sync t.tid) = some b at remove
    rcases remove with rfl | sync
    · exact pop
    exact pop.thenDrop (key := .effect .sync t.tid) (fun ne => ne rfl) sync
  have clear := sendClear h caps (by
    rw [RetSpec.resources,strip]
    exact fun cap mem => send cap (List.mem_filter.mp mem).1)
  have handles : Frame.SameHandles a.threadWorld out := by
    rw [← same]
    rw [PCM.op_comm] at op
    intro m
    apply Eq.trans _ (Frame.dropStack op m)
    change out = b ∨ PCM.op out (.effectPerm .sync t.tid) = some b at remove
    rcases remove with rfl | sync
    · rfl
    rw [PCM.op_comm] at sync
    have eq := SortedFinMap.op_lookup sync (.threadHandle m)
    rw [WorldPerm.effectPerm,SortedFinMap.lookup_singleton_ne (by intro h; cases h),
      PCM.op_unit_left] at eq
    exact Option.some.inj eq
  have view := h.thread.views
  refine Frame.commitGhostExact (b := bg) h run (.inr rfl) handles
    (fun m held => False.elim (by cases (clear m).symm.trans held)) rfl h.unjoined rfl (Nat.le_refl _) rfl edit
    ⟨view.release,view.current,view.acquire⟩ h.thread.used ?_ (fun e => nomatch e)
  unfold ThreadBodyWf
  change _ ∧ _ ∧ _ ∧ (if t.joined then _ else _)
  rw [h.unjoined]
  exact ⟨root,empty,nil,rfl,done⟩

private theorem retChildGhost (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (child : 0 < t.tid) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨empty,vs,b,rd,op,sat⟩ := Transfer.satisfiesAt h expr
  have fr := h.frames
  rw [root] at fr
  have nil : a.saved = [] := by cases e : a.saved <;> rw [e] at fr <;> first | rfl | cases fr
  have st := h.ret
  rw [nil] at st
  obtain ⟨ref,_,spec⟩ := st
  obtain ⟨strip,nodep,send⟩ := spec child
  obtain ⟨out,remove,res⟩ := ref.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  rw [strip] at remove
  have sat' := res.toSatisfies nodep
  obtain ⟨j,ex,vals,caps,link,_⟩ := sat'
  have done : a.rootRet.Satisfies p s.heap g.log g.pools g.atoms t.tid t.frameId t.curView vs out :=
    ⟨j,ex,vals,caps,link,fun _ _ => trivial⟩
  exact (childCommit h expr root child empty rd op nil strip send remove done a.inst).forget

private theorem retChildProv {m z} (h : Active p types s c t env g a ft)
    (inv : Prov.ProvInv p types env s g m z) {rs ks w}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (child : 0 < t.tid) :
    Result p types mmio ext limit s env g c m z := by
  obtain ⟨empty,vs,b,rd,op,_,sat⟩ := Transfer.returnTags h inv expr
  have fr := h.frames
  rw [root] at fr
  have nil : a.saved = [] := by cases e : a.saved <;> rw [e] at fr <;> first | rfl | cases fr
  have st := h.ret
  have ref := (activeTags h inv).2
  rw [nil] at st ref
  obtain ⟨strip,nodep,send⟩ := st.2.2 child
  obtain ⟨out,j,remove,res⟩ := ref.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  rw [strip] at remove
  obtain ⟨⟨ex,vals,caps,lk,_⟩,tags,vt⟩ := res.toCompleted nodep
  have done : Prov.RetSatisfiesWith p s.heap g.log g.pools g.atoms t.tid t.frameId t.curView
      a.rootRet vs out j := ⟨ex,vals,caps,lk,fun _ _ => trivial⟩
  apply (childCommit h expr root child empty rd op nil strip send remove done.toSatisfies j).lift h inv
  rw [← h.tid]
  refine ⟨(fun e => nomatch e),?_⟩
  intro _ e _
  cases e
  exact ⟨done,tags,vt⟩

theorem ret_child_sound (h : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) (root : t.callStack = []) (child : 0 < t.tid) :
    Sound p types mmio ext limit s c :=
  Witness.sound h (retChildGhost h expr root child)


namespace Shares
open ShareExpr
variable {j : Inst} {σ : CallSubst} {e d : ShareExpr}
private abbrev Terms := List (Nat × PosDyadicCoeff)

private def evalTerms (i : Inst) : List (ShareVar × PosDyadicCoeff) →
    Option (Option PosDyadicCoeff)
  | [] => some none
  | (v, c) :: ts =>
    match i.shares.find? v, evalTerms i ts with
    | some d, some rest => some (ShareExpr.addOptCoeff (some (c.mul d.toCoeff)) rest)
    | _, _ => none

private def readShare (i : Inst) (e : ShareExpr) : Option PosDyadic :=
  match evalTerms i e.terms with
  | none => none
  | some terms =>
    ShareExpr.addOptCoeff (e.const.map PosDyadic.toCoeff) terms >>= PosDyadic.ofCoeff?


private theorem mirror (i : Inst) (e : ShareExpr) : i.evalShare e = readShare i e := by
  unfold Inst.evalShare readShare
  generalize e.terms = xs
  congr 1
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,c⟩ := a
    rw [evalTerms]
    conv => lhs; whnf
    rw [ih]
    cases i.shares.find? k <;> cases evalTerms i xs <;> rfl

def All (P : Nat → Prop) (xs : Terms) := ∀ a ∈ xs, P a.1

variable {P : Nat → Prop} {xs ys : Terms}

theorem cons {a} : All P (a::xs) ↔ P a.1 ∧ All P xs := by
  constructor
  · intro h; exact ⟨h _ (.head _),fun _ m => h _ (.tail _ m)⟩
  rintro ⟨h,t⟩ _ m
  cases m with
  | head => exact h
  | tail _ m => exact t _ m

theorem merge : All P (mergeTerms xs ys) ↔ All P xs ∧ All P ys := by
  induction xs generalizing ys with
  | nil => exact ⟨fun h => ⟨(fun _ m => nomatch m),h⟩,fun h => h.2⟩
  | cons a xs ih =>
    obtain ⟨v,c⟩ := a
    induction ys with
    | nil =>
      rw [mergeTerms_nil_right]
      exact ⟨fun h => ⟨h,fun _ m => nomatch m⟩,fun h => h.1⟩
    | cons b ys ih' =>
      obtain ⟨w,d⟩ := b
      rw [mergeTerms,mergeTermsAux]
      split
      · rw [cons,ih,cons (a := (v,c))]
        exact and_assoc.symm
      split
      · rw [cons,cons (a := (w,d)),and_left_comm]
        exact and_congr Iff.rfl ih'
      rename_i h₁ h₂
      have eq := Nat.le_antisymm (Nat.le_of_not_gt h₂) (Nat.le_of_not_gt h₁)
      subst w
      rw [cons,ih,cons (a := (v,c)),cons (a := (v,d))]
      exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,a,c⟩,fun ⟨⟨a,b⟩,_,d⟩ => ⟨a,b,d⟩⟩

theorem add {r} (run : e.add? d = some r) :
    All P r.terms ↔ All P e.terms ∧ All P d.terms := by
  unfold ShareExpr.add? at run
  split at run <;> cases run
  exact merge

theorem scale {c} (run : scaleCoeff? c e = some d) :
    All P d.terms ↔ All P e.terms := by
  unfold scaleCoeff? at run
  split at run <;> cases run
  constructor
  · intro h a m; exact h (a.1,c.mul a.2) (mem_map_of_mem (fun (v,k) => (v,c.mul k)) m)
  intro h a m
  obtain ⟨z,mem,rfl⟩ := mem_map_elim m
  exact h z mem

private def Maybe (P : Nat → Prop) : Option ShareExpr → Prop
  | none => True
  | some e => All P e.terms

private theorem terms {r} (f : Nat → ShareExpr) (run : substTerms f xs = some r) :
    Maybe P r ↔ All (fun k => All P (f k).terms) xs := by
  induction xs generalizing r with
  | nil => cases run; exact ⟨(fun _ _ m => nomatch m),fun _ => trivial⟩
  | cons a xs ih =>
    obtain ⟨v,c⟩ := a
    rw [substTerms] at run
    cases sc : scaleCoeff? c (f v) with
    | none => rw [sc] at run; cases run
    | some scaled =>
      rw [sc] at run
      dsimp only at run
      rw [cons,← ih (r := (substTerms f xs).join) (by cases h : substTerms f xs <;> rw [h] at run <;> first | cases run | rfl)]
      cases sub : substTerms f xs with
      | none => rw [sub] at run; cases run
      | some opt =>
        rw [sub] at run
        cases opt with
        | none =>
          cases run
          exact ⟨fun h => ⟨(scale sc).mp h,trivial⟩,fun h => (scale sc).mpr h.1⟩
        | some d =>
          dsimp only at run
          cases sum : scaled.add? d <;> rw [sum] at run <;> cases run
          exact (add sum).trans (and_congr (scale sc) Iff.rfl)

theorem subst {ss} (run : substShare ss e = some d) :
    All P d.terms ↔ All (fun k => All P ((ss.lookup k).getD (.varExpr k)).terms) e.terms := by
  rw [substShare_eq,ShareExpr.subst] at run
  let f := fun k => (ss.lookup k).getD (ShareExpr.varExpr k)
  cases eq : substTerms f e.terms with
  | none => rw [eq] at run; cases co : e.const <;> rw [co] at run <;> cases run
  | some z =>
    rw [eq] at run
    rw [← terms f eq]
    cases co : e.const <;> rw [co] at run <;> cases z
    · cases run
    · cases run; exact Iff.rfl
    · cases run; exact ⟨fun _ => trivial,fun _ _ m => nomatch m⟩
    exact (add run).trans ⟨fun h => h.2,fun h => ⟨(fun _ m => nomatch m),h⟩⟩


def Present (i : Inst) (k : Nat) := ∃ v, i.shares.find? k = some v

def envOf (i : Inst) (k : Nat) := (i.shares.find? k).getD PosDyadic.one

theorem present {v} (hit : i.evalShare e = some v) : All (Present i) e.terms := by
  rw [mirror,readShare] at hit
  cases h : evalTerms i e.terms with
  | none => rw [h] at hit; cases hit
  | some d =>
    clear hit
    generalize e.terms = xs at h ⊢
    induction xs generalizing d with
    | nil => exact fun _ m => nomatch m
    | cons a xs ih =>
      obtain ⟨k,c⟩ := a
      rw [evalTerms] at h
      cases eq : i.shares.find? k <;> rw [eq] at h <;> try cases h
      cases tl : evalTerms i xs <;> rw [tl] at h <;> try cases h
      exact cons.mpr ⟨⟨_,eq⟩,ih _ tl⟩

theorem mentions {k} (m : e.mentions k = true) : ∃ c, (k,c) ∈ e.terms := by
  unfold ShareExpr.mentions at m
  generalize e.terms = xs at m ⊢
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    rcases (Bool.or_eq_true _ _).mp m with eq|tl
    · obtain ⟨v,c⟩ := a
      have e : v = k := of_decide_eq_true eq
      subst v; exact ⟨c,.head _⟩
    obtain ⟨c,mem⟩ := ih tl; exact ⟨c,.tail _ mem⟩

theorem binding {k} (h : All (Present i) e.terms) (m : e.mentions k = true) :
    i.shares.find? k = some (envOf i k) := by
  obtain ⟨c,mem⟩ := mentions m
  obtain ⟨v,hit⟩ := h (k,c) mem
  change i.shares.find? k = some v at hit
  rw [envOf,hit]; rfl

theorem eval (h : All (Present i) e.terms) : i.evalShare e = e.eval (envOf i) :=
  i.evalShare_eq _ _ (fun _ => binding h)

theorem realize (i : Inst) (σ : CallSubst)
    (bound : ∀ k e, σ.shares.lookup k = some e → ∃ v, i.evalShare e = some v) :
    i.Realizes (Transfer.pull i σ) σ := by
  let j := Transfer.pull i σ
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    change i.evalNom .cell ((σ.cells.lookup k).getD k) = (Transfer.overrideMap _ _ σ.cells).find? k
    rw [Transfer.overridden]; cases σ.cells.lookup k <;> rfl
  · intro k
    change i.evalNom .brand ((σ.brands.lookup k).getD k) = (Transfer.overrideMap _ _ σ.brands).find? k
    rw [Transfer.overridden]; cases σ.brands.lookup k <;> rfl
  · intro k
    change i.evalNom .pack ((σ.packs.lookup k).getD k) = (Transfer.overrideMap _ _ σ.packs).find? k
    rw [Transfer.overridden]; cases σ.packs.lookup k <;> rfl
  · intro k
    change i.evalNom .handle ((σ.handles.lookup k).getD k) = (Transfer.overrideMap _ _ σ.handles).find? k
    rw [Transfer.overridden]; cases σ.handles.lookup k <;> rfl
  · intro k
    change i.poolId ((PoolRef.var k).subst σ.pools) = (Transfer.overrideMap _ _ σ.pools).find? k
    rw [Transfer.overridden,PoolRef.subst]; cases σ.pools.lookup k <;> first | rfl | exact Inst.poolId_var ..
  · intro k
    change _ = (Transfer.overrideMap i.pos i.evalPos σ.pos).find? k
    rw [Transfer.overridden]
    cases σ.pos.lookup k with
    | some => rfl
    | none =>
      change i.evalPos (.var k) = _
      rw [Inst.evalPos]; dsimp only [PosExpr.baseVar]; cases i.pos.find? k <;> rfl
  intro e d run
  let f := fun k => (σ.shares.lookup k).getD (ShareExpr.varExpr k)
  have lookup (k) : j.shares.find? k =
      match σ.shares.lookup k with | none => i.shares.find? k | some a => i.evalShare a :=
    by dsimp only [j,Transfer.pull]; rw [Transfer.overridden]; cases σ.shares.lookup k <;> rfl
  have both (k) : All (Present i) (f k).terms ↔ Present j k := by
    unfold f Present
    rw [lookup]
    cases eq : σ.shares.lookup k with
    | some a =>
      obtain ⟨_,ev⟩ := bound _ _ eq
      exact ⟨fun _ => ⟨_,ev⟩,fun _ => present ev⟩
    | none =>
      exact ⟨fun h => h _ (.head _),fun h => cons.mpr ⟨h,fun _ m => nomatch m⟩⟩
  have iff : All (Present i) d.terms ↔ All (Present j) e.terms :=
    (subst run).trans ⟨fun h _ m => (both _).mp (h _ m),fun h _ m => (both _).mpr (h _ m)⟩
  have agree (h : All (Present j) e.terms) : i.evalShare d = j.evalShare e := by
    apply Inst.evalShare_substShare run (envOf i) (envOf j)
      (fun _ => binding h) (fun _ => binding (iff.mpr h))
    intro k mem
    have val := binding h mem
    rw [lookup] at val
    cases eq : σ.shares.lookup k <;> rw [eq] at val
    · dsimp only at val; exact (eval_varExpr k (envOf i)).trans (by rw [envOf,val]; rfl)
    obtain ⟨_,hit⟩ := bound _ _ eq
    exact (eval (present hit)).symm.trans val
  cases hit : i.evalShare d with
  | some => exact hit.symm.trans (agree (iff.mp (present hit)))
  | none =>
    cases get : j.evalShare e with
    | none => rfl
    | some => exact hit.symm.trans ((agree (present get)).trans get)


end Shares

namespace Output
open SoundnessMemPack
variable {j k : Inst} {Γ Δ : NomScope} {q : FuncQuant} {ex fresh : NomQuant}
  {σ : CallSubst} {w : ExistsWits}

private theorem natMem {xs : List Nat} {n : Nat} : xs.contains n = true ↔ n ∈ xs := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  exact List.contains_iff_mem

theorem lookupIn {α} {xs : List (Nat × α)} {n v} (h : xs.lookup n = some v) : (n,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    obtain ⟨k,z⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases Nat.beq_eq.mp e; cases h; exact .head _
    exact .tail _ (ih h)

private theorem before {α} {xs : List (Nat × α)} (ys : List (Nat × α)) {n v}
    (hit : xs.lookup n = some v) : (xs ++ ys).lookup n = some v := by
  induction xs with
  | nil => cases hit
  | cons a xs ih =>
    rw [List.lookup_cons] at hit
    rw [List.cons_append,List.lookup_cons]; split at hit
    · exact hit
    exact ih hit

private theorem after {α} {xs ys : List (Nat × α)} {n v}
    (miss : n ∉ xs.map Prod.fst) (hit : ys.lookup n = some v) :
    (xs ++ ys).lookup n = some v := by
  induction xs with
  | nil => exact hit
  | cons a xs ih =>
    rw [List.cons_append,List.lookup_cons]; split
    · rename_i eq; exact False.elim (miss (List.mem_cons.mpr (.inl (Nat.beq_eq.mp eq))))
    exact ih (fun m => miss (.tail _ m))

def put (i j : Inst) (ex q : NomQuant) : Inst :=
  let copy := fun (s : NomSort) => Opening.assign (j.evalNom s) (i.noms.get s)
    (ex.toNomSet.get s) (q.toNomSet.get s)
  ⟨⟨copy .cell,copy .pool,copy .brand,copy .pack,copy .handle,copy .stack⟩,
    Opening.assign j.pos.find? i.pos ex.pos q.pos,i.shares⟩

theorem stable (fr : Opening.Fresh Γ fresh) (i j ex) : InstStable Γ i (put i j ex fresh) := by
  refine ⟨?_,fun _ m => (Opening.unchanged _ _ (fr.positions.2 _ m)).symm,fun _ _ => rfl⟩
  intro s n m
  have eq := Opening.unchanged (as := ex.toNomSet.get s) (j.evalNom s) (i.noms.get s)
    ((fr.names s).2 _ m)
  cases s <;> exact eq.symm

def evalName (i : Inst) : (s : NomSort) → s.Atom → Option Nat
  | .pool, r => i.poolId r
  | .cell, n => i.evalNom .cell n
  | .brand, n => i.evalNom .brand n
  | .pack, n => i.evalNom .pack n
  | .handle, n => i.evalNom .handle n
  | .stack, n => i.evalNom .stack n

theorem fromAtom {s a n} (e : i.evalAtom s a = j.evalAtom s (s.var n)) :
    evalName i s a = j.evalNom s n := by
  cases s <;> try exact e
  exact (congrArg (Option.map poolKey) e).trans (Inst.poolId_var j n)

theorem renames (ren : rename ex fresh = some w) (fr : Opening.Fresh Γ fresh) (i j) :
    w.domain = ex ∧
    (∀ s n, n ∈ ex.toNomSet.get s → ∃ a, (w.toCallSubst.bindings s).lookup n = some a ∧
      evalName (put i j ex fresh) s a = j.evalNom s n) ∧
    (∀ n ∈ ex.pos, ∃ a, w.pos.lookup n = some a ∧
      (put i j ex fresh).evalPos a = j.pos.find? n) := by
  obtain ⟨_,gd,run⟩ := option_bind_some ren
  cases run
  have sizes := passed gd
  obtain ⟨sizes,hl⟩ := Bool.and_eq_true_iff.mp sizes
  obtain ⟨sizes,hh⟩ := Bool.and_eq_true_iff.mp sizes
  obtain ⟨sizes,hk⟩ := Bool.and_eq_true_iff.mp sizes
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp sizes
  have c := Nat.beq_eq.mp hc
  have p := Nat.beq_eq.mp hp
  have k := Nat.beq_eq.mp hk
  have h := Nat.beq_eq.mp hh
  have l := Nat.beq_eq.mp hl
  refine ⟨?_,?_,?_⟩
  · dsimp only [ExistsWits.domain]
    rw [List.map_fst_zip (Nat.le_of_eq c),List.map_fst_zip (by rw [List.length_map,p]; exact Nat.le_refl _),
        List.map_fst_zip (Nat.le_of_eq k),List.map_fst_zip (Nat.le_of_eq h),
        List.map_fst_zip (by rw [List.length_map,l]; exact Nat.le_refl _)]
  · intro s n m
    have size : (ex.toNomSet.get s).length = (fresh.toNomSet.get s).length := by
      cases s <;> first | assumption | rfl
    obtain ⟨b,_,get,hit⟩ := Opening.assigned (j.evalNom s) (i.noms.get s) size (fr.names s).1 m
    cases s <;> try exact ⟨b,get,hit⟩
    case pool => exact ⟨.var b,Opening.zipLookup PoolRef.var get,(Inst.poolId_var _ _).trans hit⟩
    all_goals cases m
  intro n m
  obtain ⟨b,_,get,hit⟩ := Opening.assigned j.pos.find? i.pos l fr.positions.1 m
  refine ⟨.var b,Opening.zipLookup PosExpr.var get,?_⟩
  change (match (Opening.assign j.pos.find? i.pos ex.pos fresh.pos).find? b with
    | none => none | some v => some (v+0)) = _
  rw [hit]; cases j.pos.find? n <;> rfl


private theorem binds (σ : CallSubst) (w : ExistsWits) (s : NomSort) :
    (combine σ w).bindings s = w.toCallSubst.bindings s ++ σ.bindings s := by cases s <;> rfl

private theorem keys (w : ExistsWits) (s : NomSort) :
    (w.toCallSubst.bindings s).map Prod.fst = w.domain.toNomSet.get s := by cases s <;> rfl

theorem pullName {s n a} (hit : (σ.bindings s).lookup n = some a) (i : Inst) :
    (Transfer.pull i σ).evalNom s n = evalName i s a := by
  cases s <;> try cases hit
  all_goals
    dsimp only [Inst.evalNom,NomMap.get,Transfer.pull]
    dsimp only [CallSubst.bindings] at hit
    rw [Transfer.overridden,hit]; rfl

theorem pullPos {n e} (hit : σ.pos.lookup n = some e) (i : Inst) :
    (Transfer.pull i σ).pos.find? n = i.evalPos e := by
  dsimp only [Transfer.pull]; rw [Transfer.overridden,hit]

theorem pullShare {n e} (hit : σ.shares.lookup n = some e) (i : Inst) :
    (Transfer.pull i σ).shares.find? n = i.evalShare e := by
  dsimp only [Transfer.pull]; rw [Transfer.overridden,hit]

theorem nameEq {s n a} (hit : (σ.bindings s).lookup n = some a)
    (cl : Γ.closedCallSubst σ = true) (st : InstStable Γ i j) :
    evalName i s a = evalName j s a := by
  have eq := st.substNom cl s n (.inr (by rw [hit]; rfl))
  rw [CallSubst.substNom,hit] at eq
  cases s <;> first | exact eq | exact congrArg (Option.map poolKey) eq

theorem rebound (op : extend q.universals q.existsQuant = some Δ)
    (cl : Γ.closedCallSubst σ = true) (ag : InstAgreesSubst i σ q j)
    (ret : InstExt j q.existsQuant k) (ren : rename q.existsQuant fresh = some w)
    (fr : Opening.Fresh Γ fresh) :
    InstStable Δ (Transfer.pull (put i k q.existsQuant fresh) (combine σ w)) k := by
  let u := put i k q.existsQuant fresh
  obtain ⟨dom,names,pos⟩ := renames ren fr i k
  have st := stable fr i k q.existsQuant
  obtain ⟨_,_,op⟩ := option_bind_some op
  obtain ⟨_,_,op⟩ := option_bind_some op
  cases op
  refine ⟨?_,?_,?_⟩
  · intro s n m
    dsimp only [NomScope.memNom] at m
    rw [NomMap.zipWith_get] at m
    have mem := List.mem_append.mp (natMem.mp m)
    by_cases inEx : (q.existsQuant.toNomSet.get s).contains n = true
    · obtain ⟨a,hit,eq⟩ := names _ _ (natMem.mp inEx)
      refine (pullName (s := s) (a := a) ?_ _).trans eq
      rw [binds]; exact before _ hit
    have ne := fun h => inEx (natMem.mpr h)
    obtain ⟨a,hit,eq⟩ := ag.noms s n (mem.resolve_left ne)
    refine (pullName (s := s) (a := a) ?_ _).trans
      ((nameEq hit cl st).symm.trans ((fromAtom eq).trans (ret.noms s n ne).symm))
    rw [binds]; exact after (by rw [keys,dom]; exact ne) hit
  · intro n m
    have mem := List.mem_append.mp (natMem.mp m)
    by_cases inEx : q.existsQuant.pos.contains n = true
    · obtain ⟨a,hit,eq⟩ := pos _ (natMem.mp inEx)
      exact (pullPos (σ := combine σ w) (before σ.pos hit) _).trans eq
    have ne := fun h => inEx (natMem.mpr h)
    obtain ⟨a,hit,eq⟩ := ag.pos n (mem.resolve_left ne)
    have cl' := allOk (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).2 _ (lookupIn hit)
    have absent : n ∉ w.pos.map Prod.fst := by change n ∉ w.domain.pos; rw [dom]; exact ne
    exact (pullPos (σ := combine σ w) (after absent hit) _).trans
      ((st.evalPos cl').symm.trans (eq.trans (ret.pos n ne).symm))
  intro n m
  obtain ⟨e,hit,eq⟩ := ag.shares n m
  have cl' := allOk (Bool.and_eq_true_iff.mp cl).2 _ (lookupIn hit)
  exact (pullShare (σ := combine σ w) hit _).trans
    ((st.evalShare cl').symm.trans (eq.trans (ret.shares n).symm))


end Output

namespace Transfer
open SoundnessMemPack
variable {j : Inst} {σ : CallSubst} {h : ViewHeap} {cur : View} {tid frame : Nat}
  {cs ds : List C} {world : WorldPerm} {H : Option (Nat → FuncId → Inst → Prop)}

theorem capFwd {c d u} (rel : i.Realizes j σ) (sub : σ.substCap c = some d)
    (sat : Resource p g h tid frame cur j c u) :
    Resource p g h tid frame cur i d u := by
  obtain ⟨eq,denEq⟩ := rel.flat p h.raw tid frame sub
  cases sat with
  | flat den f lk ok =>
    exact .flat (denEq.trans den) (eq.mpr f) ((link rel sub).mpr lk) ((plain sub).mpr ok)
  | @copy _ t c l hi r et m _ sp cp mode elems =>
    change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
    cases hm : m.subst σ.shares <;> rw [hm] at sub <;> cases sub
    refine .copy ((rel.span p h.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans cp) ?_ elems
    rw [ByteRange.readWorld,(rel.read hm).1]; exact mode
  | @own _ t c l hi _ _ _ _ sp lin elems op =>
    cases sub
    exact .own ((rel.span p h.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans lin) elems op
  | @reclaimCopy _ pr t c l hi r et m _ _ _ _ den pid pe mode sp cp elems seen apart =>
    change ((m.subst σ.shares).map MemPerm.read >>= _) = _ at sub
    cases hm : m.subst σ.shares <;> rw [hm] at sub <;> cases sub
    exact .reclaimCopy (denEq.trans den) ((rel.poolId _).trans pid) pe mode
      ((rel.span p h.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans cp) elems seen apart
  | @reclaimOwn _ pr t c l hi _ _ _ _ _ _ _ _ den pid pe mode sp lin elems seen vis =>
    cases sub
    exact .reclaimOwn (denEq.trans den) ((rel.poolId _).trans pid) pe mode
      ((rel.span p h.raw t c l hi _ _).mpr sp) ((copyEq _ _ _).trans lin) elems seen vis
  | packCap ref sat lin caps own =>
    cases sub
    exact .packCap ((rel.logRef _ _ _ _ _).mpr ref) sat lin caps own

theorem Caps.fwd (rel : i.Realizes j σ) (sub : cs.mapM σ.substCap = some ds)
    (sat : Caps p g h tid frame cur j cs world H) : Caps p g h tid frame cur i ds world H := by
  induction cs generalizing ds world with
  | nil =>
    cases sub; cases sat.resources
    exact ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩
  | cons c cs ih =>
    rw [Verify.mapM_cons] at sub
    obtain ⟨d,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    cases sub
    cases sat.resources with
    | cons res rest op =>
      have tail := ih tl ⟨rest,fun _ m => sat.linked _ (.tail _ m),fun _ m => sat.handles _ (.tail _ m)⟩
      have out := CapListVis.cons (capFwd rel hd res) tail.resources op
      refine ⟨out,Caps.link out,?_⟩
      intro t m
      cases m with
      | head => exact (handle rel hd).mpr (sat.handles c (.head _))
      | tail _ m => exact tail.handles _ m

theorem Caps.stable {Γ} (st : InstStable Γ i j) (cl : ∀ c ∈ cs, c.closedIn Γ = true)
    (sat : Caps p g h tid frame cur i cs world H) : Caps p g h tid frame cur j cs world H := by
  have res := st.caps cl sat.resources
  refine ⟨res,Caps.link res,?_⟩
  intro c mem
  have hs := sat.handles _ mem
  have closed := cl _ mem
  cases H <;> try trivial
  cases c <;> try trivial
  obtain ⟨tid,f,ci,ev,get,ag,hh⟩ := hs
  obtain ⟨name,sub⟩ := Bool.and_eq_true_iff.mp closed
  exact ⟨tid,f,ci,(st.noms _ _ name).symm.trans ev,get,st.keeps.subst sub ag,hh⟩

theorem stableVals {Γ vs zs effs} (st : InstStable Γ i j) (cl : ∀ v ∈ vs, ValTy.closedIn Γ v = true)
    (old : RetSpec.ValMatches p h g.log g.pools g.atoms cur i vs zs effs) :
    RetSpec.ValMatches p h g.log g.pools g.atoms cur j vs zs effs := by
  induction vs generalizing zs effs with
  | nil => cases zs <;> cases effs <;> exact old
  | cons v vs ih =>
    cases zs <;> cases effs <;> try cases old
    rename_i a b
    obtain ⟨sat,vis⟩ := st.value (cl _ (.head _)) a b.1
    exact ⟨sat,vis,ih (fun _ h => cl _ (.tail _ h)) b.2⟩


def Independent (ww : WordWidth) (tid frame tid' frame' : Nat) (c : C) :=
  ∀ i, denoteFlatCap ww i tid frame c = denoteFlatCap ww i tid' frame' c

theorem movable {ww : WordWidth} {frame' c} (ok : CapTy.allowedInSig c = true) :
    Independent ww tid frame tid frame' c := by
  intro i
  cases c <;> first | rfl | cases ok
  case mem ty _ _ _ m => cases ty <;> cases m <;> rfl
  case effect e => cases e <;> rfl

theorem move {tid' frame' pools atoms log R v c}
    (idx : index p = some env) (verified : verifyProg p = .ok ())
    (vis : CapVis p h pools atoms log R tid frame v i c world)
    (ok : Independent p.wordWidth tid frame tid' frame' c) :
    CapVis p h pools atoms log R tid' frame' v i c world := by
  have inside {e pd a} (sat : ConcEntrySat p h.raw pools log e pd a) :
      ∀ c ∈ e.caps a, Independent p.wordWidth tid frame tid' frame' c := by
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    have valid := (Static.pack_valid idx (checkedPacks idx verified)
      ((index_packs idx _).trans sat.decl)).2 a mem
    intro c m inst
    obtain ⟨z,mz,rfl⟩ := mem_map_elim m
    apply denoteFlatCap_packable_indep
    have pk := (armFacts valid).2.2 z mz
    cases z <;> try exact pk
    case effect e => cases e <;> exact pk
  exact
    CapVis.rec
      (motive_1 := fun ex l off u w _ => ElemVisible p h pools atoms log R tid' frame' v ex l off u w)
      (motive_2 := fun ex l off ps fs w _ => FieldsVisible p h pools atoms log R tid' frame' v ex l off ps fs w)
      (motive_3 := fun ex r u w _ => ElemRangeVisible p h pools atoms log R tid' frame' v ex r u w)
      (motive_4 := fun pe r u elems w _ => RoOwnedRange p h pools atoms log R tid' frame' v pe r u elems w)
      (motive_5 := fun i c w _ => Independent p.wordWidth tid frame tid' frame' c → CapVis p h pools atoms log R tid' frame' v i c w)
      (motive_6 := fun i cs w _ => (∀ c ∈ cs, Independent p.wordWidth tid frame tid' frame' c) → CapListVis p h pools atoms log R tid' frame' v i cs w)
      (fun b => .bits b)
      (fun d ar disc arm _ fs => .data d ar disc arm fs)
      (fun get sat dom exEq disc count sb rb _ hr caps => .pack get sat dom exEq disc count sb rb (caps (inside sat)) hr)
      .nil
      (fun res _ _ join e fs => .cons res e fs join)
      .nil
      (fun sz pos _ _ join e rs => .cons sz pos e rs join)
      .nil
      (fun sz pos mem er iv _ _ join e rs => .cons sz pos mem er iv e rs join)
      (fun d ok cl nr eq => .flat ((eq _).symm.trans d) ok cl nr)
      (fun sp copy rw _ ers _ => .copy sp copy rw ers)
      (fun sp lin _ join ers _ => .own sp lin ers join)
      (fun d pid get mode sp copy _ rv disj ers _ => .reclaimCopy d pid get mode sp copy ers rv disj)
      (fun d pid get mode sp lin _ rv wv rr _ => .reclaimOwn d pid get mode sp lin rr rv wv)
      (fun ref sat lin _ hr caps _ => .packCap ref sat lin (caps (inside sat)) hr)
      (fun _ => .nil)
      (fun _ _ join hd tl all => .cons (hd (all _ (.head _))) (tl (fun _ m => all _ (.tail _ m))) join)
      vis ok

theorem Caps.moveTo {tid' frame'} (idx : index p = some env) (verified : verifyProg p = .ok ())
    (ok : ∀ c ∈ cs, Independent p.wordWidth tid frame tid' frame' c)
    (sat : Caps p g h tid frame cur i cs world H) : Caps p g h tid' frame' cur i cs world H := by
  refine ⟨?_,sat.linked,sat.handles⟩
  have res := sat.resources
  clear sat
  induction cs generalizing world with
  | nil => cases res; exact .nil
  | cons c cs ih =>
    cases res with
    | cons hd tl op =>
      exact .cons (move idx verified hd (ok _ (.head _))) (ih (fun _ m => ok _ (.tail _ m)) tl) op


section
open Prov
variable {bm : Placement.ByteMap}

theorem moveTags {tid' frame'} (idx : index p = some env) (verified : verifyProg p = .ok ())
    (ok : ∀ c ∈ cs, Independent p.wordWidth tid frame tid' frame' c)
    (tags : TagCapListLive p s g bm tid frame cur i cs world) :
    TagCapListLive p s g bm tid' frame' cur i cs world := by
  have inside {e pd a} (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd a) :
      ∀ c ∈ e.caps a, Independent p.wordWidth tid frame tid' frame' c := by
    intro c mem _
    exact denoteFlatCap_packable_indep (SoundnessPureGhost.hidden_ok idx (checkedPacks idx verified) sat c mem)
  let R := EntryValProv p s g bm
  exact TagCapListWith.rec
    (motive_1 := fun i c w _ => Independent p.wordWidth tid frame tid' frame' c →
      TagCapWith p s g bm R tid' frame' cur i c w)
    (motive_2 := fun i cs w _ => (∀ c ∈ cs, Independent p.wordWidth tid frame tid' frame' c) →
      TagCapListWith p s g bm R tid' frame' cur i cs w)
    (motive_3 := fun ex cov r u w _ => TagRangeWith p s g bm R tid' frame' cur ex cov r u w)
    (motive_4 := fun cov pe r u es w _ => TagRoOwnedRange p s g bm R tid' frame' cur cov pe r u es w)
    (motive_5 := fun ex cov l o ps fs w _ => TagFieldsWith p s g bm R tid' frame' cur ex cov l o ps fs w)
    (motive_6 := fun ex cov l o u w _ => TagElemWith p s g bm R tid' frame' cur ex cov l o u w)
    (fun d fs lk br bytes pl eq => .tag ((eq _).symm.trans d) fs lk br bytes pl)
    (fun d fs lk other eq => .other ((eq _).symm.trans d) fs lk other)
    (fun sp cp rd _ ih _ => .memCopy sp cp rd ih)
    (fun sp lin _ op ih _ => .memOwn sp lin ih op)
    (fun d id get md sp cp _ rv disj ih eq =>
      .reclaimCopy ((eq _).symm.trans d) id get md sp cp ih rv disj)
    (fun d id get md sp lin _ rv wv ih eq =>
      .reclaimOwn ((eq _).symm.trans d) id get md sp lin ih rv wv)
    (fun ref sat lin _ own tag ih _ => .pack ref sat lin (ih (inside sat)) own tag)
    (fun _ => .nil)
    (fun _ _ op ih it all => .cons (ih (all _ (.head _))) (it (fun _ m => all _ (.tail _ m))) op)
    .nil (fun sz pos _ _ op ih it => .cons sz pos ih it op)
    .nil (fun sz pos mem eq iv _ _ op ih it => .cons sz pos mem eq iv ih it op)
    .nil (fun res _ _ op ih it => .cons res ih it op)
    (fun bytes pl => .bits bytes pl)
    (fun bytes get sat dom eq disc count slots read marks gl own entry _ ih =>
      .pack bytes get sat dom eq disc count slots read marks gl own entry (ih (inside sat)))
    (fun decl len bytes pod disc sel pl _ ih => .data decl len bytes pod disc sel pl ih)
    tags ok

end

end Transfer

namespace Output
open SoundnessMemPack
variable {Γ Δ : NomScope} {σ : CallSubst}

private theorem every {α : Type} {xs : List α} {P : α → Bool}
    (h : ∀ a ∈ xs, P a = true) : xs.all P = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Bool.and_eq_true_iff.mpr ⟨h _ (.head _),ih (fun _ m => h _ (.tail _ m))⟩

private theorem mapped {α β : Type} {xs : List α} {f : α → β} {P : β → Bool}
    (h : ∀ a ∈ xs, P (f a) = true) : (xs.map f).all P = true := by
  apply every
  intro b mem
  obtain ⟨_,m,rfl⟩ := mem_map_elim mem
  exact h _ m

structure Closed (Γ Δ : NomScope) (σ : CallSubst) : Prop where
  name : ∀ s n, Γ.memNom s n = true → Δ.closedAtom s (σ.substNom s n) = true
  pos : ∀ {l}, Γ.closedPosExpr l = true → Δ.closedPosExpr (l.substPos σ.pos) = true
  share : ∀ n ∈ Γ.shares, ∃ d, σ.shares.lookup n = some d ∧ d.varsIn Δ.shares = true

private theorem vars {xs e} :
    ShareExpr.varsIn xs e = true ↔ Shares.All (· ∈ xs) e.terms := by
  have any (x : Nat) : xs.any (fun n => decide (x = n)) = true ↔ x ∈ xs := by
    induction xs with
    | nil => exact ⟨(fun h => nomatch h),fun m => nomatch m⟩
    | cons a xs ih =>
      rw [List.any_cons,Bool.or_eq_true,decide_eq_true_iff,ih,List.mem_cons]
  exact ⟨fun h z m => (any _).mp (allOk h z m),
    fun h => every (fun z m => (any _).mpr (h z m))⟩

namespace Closed
variable (f : Closed Γ Δ σ)
include f

theorem pool {r} (cl : Γ.closedPoolRef r = true) :
    Δ.closedPoolRef (r.subst σ.pools) = true := by
  cases r <;> first | rfl | exact f.name .pool _ cl

theorem pools {ps} (cl : List.all ps Γ.closedPoolRef = true) :
    (ps.map (PoolRef.subst σ.pools)).all Δ.closedPoolRef = true :=
  mapped fun z m => f.pool (allOk cl z m)

theorem elem {t : E} (cl : t.closedIn Γ = true) : (σ.substElem t).closedIn Δ = true := by
  cases t <;> first | rfl | exact f.pools cl

theorem val {v : V} (cl : v.closedIn Γ = true) : (σ.substVal v).closedIn Δ = true := by
  cases v <;> try rfl
  case threadId => exact f.name .handle _ cl
  case ptr ty owner _ _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨ty,o⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp b
    cases owner <;> exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨f.elem ty,by first | exact f.name .cell _ o | exact f.pool o⟩,
      Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩⟩
  case closure _ _ _ xs =>
    obtain ⟨r,ps⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨f.pool r,mapped (xs := xs) (fun z m => f.pool (allOk ps z m))⟩
  case packTag _ _ _ owner | packSlot _ _ _ _ _ owner =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨p,ps⟩ := Bool.and_eq_true_iff.mp a
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.name .pack _ p,f.pools ps⟩,?_⟩
    cases owner <;> first | rfl | exact f.pool b
  case align =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨f.name .cell _ a,f.pos b⟩
  all_goals
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    exact Bool.and_eq_true_iff.mpr ⟨f.pos a,f.pos b⟩

theorem sh {e d} (cl : ShareExpr.varsIn Γ.shares e = true) (sub : substShare σ.shares e = some d) :
    d.varsIn Δ.shares = true := by
  apply vars.mpr
  refine (Shares.subst sub).mpr ?_
  intro z m
  obtain ⟨_,hit,ok⟩ := f.share _ (vars.mp cl z m)
  rw [hit]; exact vars.mp ok

theorem read {m n : ReadPerm} (cl : m.closedIn Γ = true) (sub : m.subst σ.shares = some n) :
    n.closedIn Δ = true := by
  cases m with
  | imm => cases sub; rfl
  | share e =>
    change (substShare _ e).map ReadPerm.share = _ at sub
    cases eq : substShare σ.shares e <;> rw [eq] at sub <;> cases sub
    exact f.sh cl eq

theorem mode {m n : MemPerm} (cl : m.closedIn Γ = true) (sub : m.subst σ.shares = some n) :
    n.closedIn Δ = true := by
  cases m with
  | uninit => cases sub; rfl
  | read e =>
    change (e.subst _).map MemPerm.read = _ at sub
    cases eq : e.subst σ.shares <;> rw [eq] at sub <;> cases sub
    exact f.read cl eq


theorem call {τ υ} (cl : Γ.closedCallSubst τ = true) (sub : σ.substCall τ = some υ) :
    Δ.closedCallSubst υ = true := by
  obtain ⟨ds,run,eq⟩ := option_bind_some sub
  cases eq
  simp only [NomScope.closedCallSubst,Bool.and_eq_true] at cl ⊢
  obtain ⟨⟨⟨⟨⟨⟨cell,pools⟩,brands⟩,packs⟩,handles⟩,positions⟩,shares⟩ := cl
  refine ⟨⟨⟨⟨⟨⟨mapped (fun z m => f.name .cell _ (allOk cell z m)),
    mapped (fun z m => f.pool (allOk pools z m))⟩,
    mapped (fun z m => f.name .brand _ (allOk brands z m))⟩,
    mapped (fun z m => f.name .pack _ (allOk packs z m))⟩,
    mapped (fun z m => f.name .handle _ (allOk handles z m))⟩,
    mapped (fun z m => f.pos (allOk positions z m))⟩,?_⟩
  apply every
  intro z m
  obtain ⟨⟨k,e⟩,mem,hit⟩ := (Transfer.subMem run).2 z m
  obtain ⟨_,edge,eq⟩ := option_bind_some hit
  cases eq; exact f.sh (allOk shares _ mem) edge

private def rangeOk (Γ : NomScope) (c : Nat) (l u : PosExpr) :=
  Γ.memNom .cell c && (Γ.closedPosExpr l && Γ.closedPosExpr u)

theorem range {c l u} (cl : rangeOk Γ c l u = true) :
    rangeOk Δ (σ.substCell c) (l.substPos σ.pos) (u.substPos σ.pos) = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp b
  exact Bool.and_eq_true_iff.mpr ⟨f.name .cell _ a,Bool.and_eq_true_iff.mpr ⟨f.pos l,f.pos u⟩⟩

theorem cap {c d : C} (cl : c.closedIn Γ = true) (sub : σ.substCap c = some d) :
    d.closedIn Δ = true := by
  cases c <;> rw [CallSubst.substCap] at sub
  all_goals
    try obtain ⟨_,edge,sub⟩ := option_bind_some sub
    cases sub
    try rfl
  case base => exact f.range cl
  case brand => exact f.name .brand _ cl
  case stackTop => exact f.name .stack _ cl
  case poolDead => exact f.pool cl
  case «opaque» => exact f.sh cl edge
  all_goals obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
  case threadHandle => exact Bool.and_eq_true_iff.mpr ⟨f.name .handle _ a,f.call b edge⟩
  case pad | tagTok => exact Bool.and_eq_true_iff.mpr ⟨f.range a,f.mode b edge⟩
  case poolCap => exact Bool.and_eq_true_iff.mpr ⟨f.pool a,f.read b edge⟩
  case packCap => exact Bool.and_eq_true_iff.mpr ⟨f.name .pack _ a,f.pools b⟩
  all_goals obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  case stackFrame =>
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨f.range c,f.name .stack _ d⟩,f.name .stack _ b⟩
  case mem => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨f.elem c,f.range d⟩,f.mode b edge⟩
  case reclaim =>
    obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp c
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨f.pool r,f.elem t⟩,f.range d⟩,f.mode b edge⟩
  case atomic =>
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,f.range d⟩,f.sh b edge⟩
    rename_i ty _ _ _ _ _
    cases ty <;> first | rfl | exact f.pools c
end Closed


variable {q : FuncQuant} {fresh ex : NomQuant} {w : ExistsWits} {j : Inst}

theorem widerSub (inc : Opening.Wider Γ Δ) (cl : Γ.closedCallSubst σ = true) :
    Δ.closedCallSubst σ = true := by
  simp only [NomScope.closedCallSubst,Bool.and_eq_true] at cl ⊢
  obtain ⟨⟨⟨⟨⟨⟨cell,pools⟩,brands⟩,packs⟩,handles⟩,positions⟩,shares⟩ := cl
  rw [inc.shares]
  exact ⟨⟨⟨⟨⟨⟨every (fun z m => inc.names (allOk cell z m)),
    every (fun z m => inc.pool (allOk pools z m))⟩,
    every (fun z m => inc.names (allOk brands z m))⟩,
    every (fun z m => inc.names (allOk packs z m))⟩,
    every (fun z m => inc.names (allOk handles z m))⟩,
    every (fun z m => inc.pos (allOk positions z m))⟩,shares⟩

theorem combined (ren : rename ex fresh = some w) (bind : Opening.Binds Δ fresh)
    (cl : Δ.closedCallSubst σ = true) : Δ.closedCallSubst (combine σ w) = true := by
  obtain ⟨_,_,eq⟩ := option_bind_some ren
  cases eq
  simp only [NomScope.closedCallSubst,combine,List.all_append,Bool.and_eq_true] at cl ⊢
  obtain ⟨⟨⟨⟨⟨⟨cell,pools⟩,brands⟩,packs⟩,handles⟩,positions⟩,shares⟩ := cl
  refine ⟨⟨⟨⟨⟨⟨⟨every ?_,cell⟩,⟨every ?_,pools⟩⟩,brands⟩,⟨every ?_,packs⟩⟩,
    ⟨every ?_,handles⟩⟩,⟨every ?_,positions⟩⟩,shares⟩
  · intro z m; exact bind.names .cell _ (List.of_mem_zip m).2
  · intro z m
    obtain ⟨_,mem,eq⟩ := mem_map_elim (List.of_mem_zip m).2
    rw [← eq]; exact bind.names .pool _ mem
  · intro z m; exact bind.names .pack _ (List.of_mem_zip m).2
  · intro z m; exact bind.names .handle _ (List.of_mem_zip m).2
  intro z m
  obtain ⟨_,mem,eq⟩ := mem_map_elim (List.of_mem_zip m).2
  rw [← eq]; exact bind.pos _ mem

theorem closed {base : NomScope} (op : extend q.universals q.existsQuant = some Γ)
    (cl : base.closedCallSubst σ = true) (ag : InstAgreesSubst i σ q j)
    (ren : rename q.existsQuant fresh = some w) (fr : Opening.Fresh base fresh)
    (inc : Opening.Wider base Δ) (bind : Opening.Binds Δ fresh) :
    Closed Γ Δ (combine σ w) := by
  have full := combined ren bind (widerSub inc cl)
  obtain ⟨dom,names,pos⟩ := renames ren fr i j
  obtain ⟨_,_,op⟩ := option_bind_some op
  obtain ⟨_,_,op⟩ := option_bind_some op
  cases op
  refine ⟨?_,?_,?_⟩
  · intro s n m
    dsimp only [NomScope.memNom] at m
    rw [NomMap.zipWith_get] at m
    apply NomScope.closed_substNom full s n
    right
    rw [binds]
    by_cases inEx : (q.existsQuant.toNomSet.get s).contains n = true
    · obtain ⟨_,hit,_⟩ := names _ _ (natMem.mp inEx)
      rw [before _ hit]; rfl
    have ne := fun h => inEx (natMem.mpr h)
    obtain ⟨_,hit,_⟩ := ag.noms s n ((List.mem_append.mp (natMem.mp m)).resolve_left ne)
    rw [after (xs := w.toCallSubst.bindings s) (by rw [keys,dom]; exact ne) hit]; rfl
  · intro l m
    apply NomScope.closed_substPos full
    right
    change ((w.pos ++ σ.pos).lookup l.baseVar).isSome = true
    by_cases inEx : q.existsQuant.pos.contains l.baseVar = true
    · obtain ⟨_,hit,_⟩ := pos _ (natMem.mp inEx)
      rw [before _ hit]; rfl
    have ne := fun h => inEx (natMem.mpr h)
    obtain ⟨_,hit,_⟩ := ag.pos _ ((List.mem_append.mp (natMem.mp m)).resolve_left ne)
    have absent : l.baseVar ∉ w.pos.map Prod.fst := by change l.baseVar ∉ w.domain.pos; rw [dom]; exact ne
    rw [after absent hit]; rfl
  intro n m
  obtain ⟨e,hit,_⟩ := ag.shares n m
  exact ⟨e,hit,allOk (Bool.and_eq_true_iff.mp full).2 (n,e) (lookupIn hit)⟩


variable {sig : FuncSig} {ds es : List Nat}
structure Layout (x y : Ctx) (ds : List Nat) (vs : List V) (cs : List C) : Prop where
  context : CtxWf y
  joins : y.joins = x.joins
  loop : y.loop = x.loop
  wide : Opening.Wider x.names y.names
  length : ds.length = vs.length
  nodup : ds.Nodup
  above : ∀ r ∈ ds, x.vs.size ≤ r
  kept : ∀ r v, x.val r = some v → y.val r = some v
  vals : ∀ r v, y.val r = some v → (r,v) ∈ ds.zip vs ∨ x.val r = some v
  caps : (y.liveCaps.map Prod.snd).Perm (cs ++ x.liveCaps.map Prod.snd)
  vc : ∀ v ∈ vs, v.closedIn y.names = true
  cc : ∀ c ∈ cs, c.closedIn y.names = true
  ordinary : ∀ c ∈ cs, c.allowedInSig = true

private theorem allowed {c d : C} (ok : c.allowedInSig = true) (sub : σ.substCap c = some d) :
    d.allowedInSig = true := by
  cases c <;> rw [CallSubst.substCap] at sub
  all_goals
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; exact ok

private theorem layout {z r b : Ctx} {vs : List V} {cs : List C}
    (_wf : CtxWf x) (fr : x.fresh fresh = some z)
    (wf' : CtxWf r) (same : r.names.noms = z.names.noms ∧ r.names.pos = z.names.pos ∧
      r.names.shares = z.names.shares ∧ r.vs = z.vs ∧ r.liveCaps = z.liveCaps ∧
      r.joins = z.joins ∧ r.loop = z.loop)
    (vc : ∀ v ∈ vs, v.closedIn r.names = true)
    (cc : ∀ c ∈ cs, c.closedIn r.names = true)
    (ord : ∀ c ∈ cs, c.allowedInSig = true)
    (bv : r.bindVs ds vs = some b) (bc : b.bindCs es cs = some y) :
    Layout x y ds vs cs := by
  obtain ⟨_,gd,bv⟩ := option_bind_some bv
  obtain ⟨_,gc,bc⟩ := option_bind_some bc
  have len := Nat.beq_eq.mp (passed gd)
  have size := Nat.beq_eq.mp (passed gc)
  obtain ⟨wb,lc,js,lp,ns,nd,ge,_,keep,vals⟩ := valuePorts wf'
    (fun _ m => vc _ (List.of_mem_zip m).2) bv
  obtain ⟨wy,perm,js',lp',vs',ns'⟩ := capPorts wb bc
  have proj := perms perm
  obtain ⟨nm,ps,ss,rv,rc,rj,rl⟩ := same
  have eq := (Ctx.fresh_inv fr).2.2
  have names := ns'.trans ns
  have old : r.vs = x.vs := by rw [rv,eq]
  rw [List.map_fst_zip (Nat.le_of_eq len),old] at ge
  rw [List.map_fst_zip (Nat.le_of_eq len)] at nd
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq size.symm),lc,rc,eq] at proj
  have inc := (Opening.scopeOf fr).1
  refine ⟨wy,js'.trans (js.trans (rj.trans (congrArg (fun z => z.joins) eq))),
    lp'.trans (lp.trans (by rw [rl,eq])),?_,len,nd,ge,?_,?_,proj,
    by rw [names]; exact vc,by rw [names]; exact cc,ord⟩
  · rw [names]
    refine ⟨?_,?_,ss.trans inc.shares⟩
    · intro s n h; rw [NomScope.memNom,nm]; exact inc.names h
    intro l h; rw [NomScope.closedPosExpr,ps]; exact inc.pos h
  · intro k v h
    rw [Ctx.val,vs']; exact keep _ _ (by rw [Ctx.val,old]; exact h)
  intro k v h
  rw [Ctx.val,vs'] at h
  rcases vals k v h with m|hit
  · exact .inl m
  exact .inr (by rw [Ctx.val,← old]; exact hit)

theorem describe (wf : CtxWf x) (valid : validSig env sig = true)
    (cl : x.names.closedCallSubst σ = true) (ag : InstAgreesSubst i σ sig.quant j)
    (run : outputs x sig ds es σ fresh = some y) :
    ∃ w cs, rename sig.quant.existsQuant fresh = some w ∧ Opening.Fresh x.names fresh ∧
      sig.retCaps.mapM (combine σ w).substCap = some cs ∧
      Layout x y ds (sig.retVals.map (combine σ w).substVal) cs := by
  obtain ⟨w,ren,run⟩ := option_bind_some run
  obtain ⟨z,fr,run⟩ := option_bind_some run
  obtain ⟨b,bv,run⟩ := option_bind_some run
  obtain ⟨cs,sub,bc⟩ := option_bind_some run
  have freshOk := Opening.fresh fr
  obtain ⟨inc,bind⟩ := Opening.scopeOf fr
  obtain ⟨_,op,_,_,vc,cc⟩ := Transfer.sigInfo valid
  have wfz := Ctx.fresh_wf wf fr
  refine ⟨w,cs,ren,freshOk,sub,layout wf fr ?_ ?_ ?_ ?_ ?_ bv bc⟩
  · exact ⟨wfz.floor,wfz.count,wfz.top,wfz.closed⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro v m
    obtain ⟨_,mem,rfl⟩ := mem_map_elim m
    exact (closed op cl ag ren freshOk ⟨inc.names,inc.pos,inc.shares⟩
      ⟨bind.names,bind.pos⟩).val (Bool.and_eq_true_iff.mp (vc _ mem)).1
  · intro c m
    obtain ⟨_,mem,hit⟩ := (Transfer.subMem sub).2 c m
    exact (closed op cl ag ren freshOk ⟨inc.names,inc.pos,inc.shares⟩
      ⟨bind.names,bind.pos⟩).cap (Bool.and_eq_true_iff.mp (cc _ mem).2).1 hit
  intro c m
  obtain ⟨_,mem,hit⟩ := (Transfer.subMem sub).2 c m
  exact allowed (cc _ mem).1 hit


variable {acq cur : View} {regs : RegEnv} {zs : List RawVal} {rs : List Nat} {vs : List V}

def writes (regs : RegEnv) (ds : List Nat) (zs : List RawVal) :=
  (ds.zip zs).foldl (fun r (d,z) => r.insert d z) regs

def clear (deps : RegDep acq) (ds : List Nat) := ds.foldl RegDep.erase deps

theorem bindVals (t : ThreadState) (len : ds.length = zs.length) :
    t.bindVals ds zs = some {t with regs := writes t.regs ds zs, deps := clear t.deps ds} := by
  unfold ThreadState.bindVals
  rw [show (ds.length == zs.length) = true from Nat.beq_eq.mpr len]
  suffices (ds.zip zs).foldl (fun u (d,v) => ThreadState.set u d v) t =
      {t with regs := writes t.regs ds zs, deps := clear t.deps ds} by
    exact congrArg some this
  induction ds generalizing zs t with
  | nil => cases zs <;> first | rfl | cases len
  | cons d ds ih =>
    cases zs with
    | nil => cases len
    | cons z zs => exact ih (t.set d z) (Nat.succ.inj len)

def returned (result saved : RegDep acq) (ds rs : List Nat) :=
  (ds.zip rs).foldl (fun dep (d,r) => dep.set d (result.get r) (result.get_le r)) saved

def Holds (p : Prog) (g : ConcGhost) (s : ConcState) (i : Inst) (cur : View)
    (regs : RegEnv) (dep : RegDep acq) (r : Nat) (v : V) :=
  ∃ z, regs.find? r = some z ∧ GoodVal p g s.heap i cur (cur.join (dep.get r)) v z

theorem outside (ds : List Nat) (zs : List RawVal) (rs : List Nat) (regs : RegEnv)
    (result saved : RegDep acq) {r} (ne : r ∉ ds) :
    (writes regs ds zs).find? r = regs.find? r ∧
    (returned result saved ds rs).get r = saved.get r := by
  induction ds generalizing zs rs regs saved with
  | nil => exact ⟨rfl,rfl⟩
  | cons d ds ih =>
    have diff : r ≠ d := fun e => ne (List.mem_cons.mpr (.inl e))
    have tl : r ∉ ds := fun m => ne (.tail _ m)
    constructor
    · cases zs with
      | nil => rfl
      | cons z zs =>
        exact (ih zs rs (regs.insert d z) saved tl).1.trans (SortedMap.find?_insert_ne _ _ diff)
    cases rs with
    | nil => rfl
    | cons x rs =>
      exact (ih zs rs regs (saved.set d (result.get x) (result.get_le x)) tl).2.trans
        (RegDep.get_other _ diff _ _)

theorem writeResults (result saved : RegDep acq) (regs : RegEnv)
    (len : ds.length = vs.length) (nd : ds.Nodup)
    (ok : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur i vs zs
      (rs.map fun r => cur.join (result.get r))) :
    ds.length = zs.length ∧ ∀ r v, (r,v) ∈ ds.zip vs →
      Holds p g s i cur (writes regs ds zs) (returned result saved ds rs) r v := by
  induction ds generalizing vs zs rs saved regs with
  | nil =>
    cases vs <;> cases zs <;> cases rs <;> first | exact ⟨rfl,fun _ _ m => nomatch m⟩ | exact False.elim ok | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      cases zs <;> cases rs <;> try contradiction
      all_goals try exact False.elim ok
      rename_i z zs r rs
      obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
      let reg := regs.insert d z
      let dep := saved.set d (result.get r) (result.get_le r)
      obtain ⟨size,tail⟩ := ih dep reg (Nat.succ.inj len) uniq ok.2.2
      refine ⟨congrArg Nat.succ size,?_⟩
      intro k ty m
      cases m with
      | head =>
        obtain ⟨rv,dv⟩ := outside ds zs rs reg result dep absent
        refine ⟨z,rv.trans (SortedMap.find?_insert_same ..),?_⟩
        change GoodVal p g s.heap i cur (cur.join ((returned result dep ds rs).get d)) v z
        rw [dv,show dep.get d = result.get r from RegDep.get_set ..]
        exact ⟨ok.1,ok.2.1⟩
      | tail _ m => exact tail k ty m


open Transfer
variable {cs : List C} {tid frame fid : Nat} {b : Activation}
  {world ret : WorldPerm} {stk : List (Loc × Nat)} {H : Option (Nat → FuncId → Inst → Prop)}

theorem appendCaps {as bs : List C} {w h}
    (l : Caps p g h tid frame cur i as ret H) (r : Caps p g h tid frame cur i bs w H)
    (op : PCM.op ret w = some world) : Caps p g h tid frame cur i (as ++ bs) world H := by
  refine ⟨?_,?_,?_⟩
  · have a := l.resources
    clear l
    induction as generalizing ret world with
    | nil =>
      cases a; cases (PCM.op_unit_left _).symm.trans op; exact r.resources
    | cons hd tl ih =>
      cases a with
      | cons c t join =>
        obtain ⟨_,pair,done⟩ := PCM.op_assoc_right join op
        exact .cons c (ih pair t) done
  · intro c m; exact (List.mem_append.mp m).elim (l.linked _) (r.linked _)
  intro c m; exact (List.mem_append.mp m).elim (l.handles _) (r.handles _)

theorem stackKeep {cs : List C} {j}
    (perm : (y.liveCaps.map Prod.snd).Perm (cs ++ x.liveCaps.map Prod.snd))
    (ord : ∀ c ∈ cs, c.allowedInSig = true)
    (same : InstKeeps x.names i j)
    (cl : ∀ k c, x.cap k = some c → c.closedIn x.names = true)
    (stack : StackMatches i x stk) : StackMatches j y stk := by
  have inv {k c} (cap : y.cap k = some c) (bad : c.allowedInSig = false) :
      ∃ r, x.cap r = some c := by
    rcases List.mem_append.mp (perm.subset (memCaps.mpr ⟨_,cap⟩)) with m|m
    · cases bad.symm.trans (ord c m)
    exact memCaps.mp m
  have keep {r c l h d n a prev next loc} (cap : x.cap r = some (.stackFrame c l h d n a prev next))
      (ev : i.evalNom .cell c = some loc) : j.evalNom .cell c = some loc := by
    have name := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (cl _ _ cap)).1).1).1
    exact same.noms _ _ _ name ev
  refine ⟨?_,?_,?_⟩
  · intro k d v hit
    obtain ⟨_,old⟩ := inv hit rfl
    exact stack.1 _ _ _ old
  · intro k c l h d n a prev next hit
    obtain ⟨_,old⟩ := inv hit rfl
    obtain ⟨loc,ev,get⟩ := stack.2.1 _ _ _ _ _ _ _ _ _ old
    exact ⟨loc,keep old ev,get⟩
  intro d loc n get
  obtain ⟨k,c,l,h,a,prev,next,cap,ev⟩ := stack.2.2 _ _ _ get
  obtain ⟨_,hit⟩ := memCaps.mp (perm.symm.subset (List.mem_append_right cs (memCaps.mpr ⟨k,cap⟩)))
  exact ⟨_,_,_,_,_,_,_,hit,keep cap ev⟩

theorem assemble {j : Inst} {joins loops loop} (saved result : RegDep acq)
    (old : ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid regs cur
      (fun r => cur.join (saved.get r)) stk b)
    (hm : HandleMatches env s g.threads b)
    (idx : index p = some env)
    (layout : Layout b.ctx y ds vs cs)
    (agree : ft.Agrees y) (ty : types.get fid = some ft)
    (ctrl : ControlMatches env b.func ft b.ctx b.inst joins loops loop)
    (st : InstStable b.ctx.names b.inst j)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur j vs zs
      (rs.map fun r => cur.join (result.get r)))
    (caps : Caps p g s.heap tid frame cur j cs ret (some (ChildAt env s g)))
    (join : PCM.op ret b.frameWorld = some world) :
    let a := {b with ctx := y,inst := j,frameWorld := world}
    ds.length = zs.length ∧
    ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid (writes regs ds zs) cur
      (fun r => cur.join ((returned result saved ds rs).get r)) stk a ∧
    ControlMatches env b.func ft y j joins loops loop ∧
    ScopeStep b.ctx b.inst y j ∧ HandleMatches env s g.threads a := by
  have inc := layout.wide
  have step : ScopeStep b.ctx b.inst y j := by
    refine ⟨layout.kept,⟨inc.names,?_,?_⟩,st.keeps⟩
    · intro n m; exact inc.pos (l := .var n) m
    intro n m; rw [inc.shares]; exact m
  have ctrl' := ControlMatches.step ctrl step layout.joins layout.loop
  have oldCl : ∀ c ∈ b.ctx.liveCaps.map Prod.snd, c.closedIn b.ctx.names = true := by
    intro c m; obtain ⟨k,hit⟩ := memCaps.mp m; exact old.capsClosed _ _ hit
  have prior : Caps p g s.heap tid frame cur b.inst (b.ctx.liveCaps.map Prod.snd)
      b.frameWorld (some (ChildAt env s g)) :=
    ⟨old.resources,Caps.link old.resources,(handles idx).mp hm⟩
  have all := (appendCaps caps (prior.stable st oldCl) join).perm layout.caps.symm
  obtain ⟨len,write⟩ := writeResults (g := g) (s := s) result saved regs layout.length layout.nodup vals
  refine ⟨len,⟨old.func,⟨ft,ty,agree⟩,layout.context,?_,?_,ctrl'.realizes,?_,all.resources,
    fun _ _ hit => all.linked _ (memCaps.mpr ⟨_,hit⟩),?_⟩,ctrl',step,(handles idx).mpr all.handles⟩
  · intro r v hit
    rcases layout.vals _ _ hit with m|e
    · exact layout.vc _ (List.of_mem_zip m).2
    exact inc.val (old.valsClosed _ _ e)
  · intro k c hit
    rcases List.mem_append.mp (layout.caps.subset (memCaps.mpr ⟨k,hit⟩)) with m|m
    · exact layout.cc _ m
    exact inc.cap (oldCl _ m)
  · intro r v hit
    rcases layout.vals _ _ hit with m|e
    · exact write r v m
    have ne : r ∉ ds := by
      intro m
      rw [Ctx.val,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (layout.above _ m)] at e
      cases e
    obtain ⟨z,get,sat,vis⟩ := old.regsSat _ _ e
    obtain ⟨rv,dv⟩ := outside ds zs rs regs result saved ne
    refine ⟨z,rv.trans get,?_⟩
    change GoodVal p g s.heap j cur (cur.join ((returned result saved ds rs).get r)) v z
    rw [dv]; exact st.value (old.valsClosed _ _ e) sat vis
  exact stackKeep layout.caps layout.ordinary st.keeps old.capsClosed old.stack


theorem unpack {k : Inst} {w : ExistsWits} {effs}
    (valid : validSig env sig = true) (cl : Γ.closedCallSubst σ = true)
    (ag : InstAgreesSubst i σ sig.quant j)
    (total : ∀ n e, σ.shares.lookup n = some e → ∃ v, i.evalShare e = some v)
    (fr : Opening.Fresh Γ fresh) (ren : rename sig.quant.existsQuant fresh = some w)
    (sub : sig.retCaps.mapM (combine σ w).substCap = some cs)
    (ext : InstExt j sig.quant.existsQuant k)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur k sig.retVals zs effs)
    (caps : Caps p g s.heap tid frame cur k sig.retCaps ret H) :
    let a := put i k sig.quant.existsQuant fresh
    InstStable Γ i a ∧
    RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur a
      (sig.retVals.map (combine σ w).substVal) zs effs ∧
    Caps p g s.heap tid frame cur a cs ret H := by
  obtain ⟨_,op,_,_,vc,cc⟩ := sigInfo valid
  have st := (rebound op cl ag ext ren fr).symm
  have keep := stable fr i k sig.quant.existsQuant
  have rel := Shares.realize (put i k sig.quant.existsQuant fresh) (combine σ w) (by
    intro n e hit
    obtain ⟨_,ev⟩ := total _ _ hit
    have name := allOk (Bool.and_eq_true_iff.mp cl).2 (n,e) (lookupIn hit)
    exact ⟨_,(keep.evalShare name).symm.trans ev⟩)
  exact ⟨keep,(values (g := g) rel).mpr
    (stableVals (g := g) st (fun _ m => (Bool.and_eq_true_iff.mp (vc _ m)).1) vals),
    Caps.fwd rel sub (caps.stable st (fun _ m => (Bool.and_eq_true_iff.mp (cc _ m).2).1))⟩


section
open Prov
variable {bm : Placement.ByteMap}

private def HoldsTag (p : Prog) (g : ConcGhost) (s : ConcState) (bm : Placement.ByteMap)
    (i : Inst) (cur : View) (regs : RegEnv) (dep : RegDep acq) (r : Nat) (v : V) :=
  ∃ z, regs.find? r = some z ∧ ValProv p s g bm i cur (cur.join (dep.get r)) v z

private theorem writeTags (result saved : RegDep acq) (regs : RegEnv)
    (len : ds.length = vs.length) (nd : ds.Nodup)
    (ok : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur i vs zs
      (rs.map fun r => cur.join (result.get r)))
    (tags : Tagged p s g bm cur i vs zs (rs.map fun r => cur.join (result.get r))) :
    ds.length = zs.length ∧ ∀ r v, (r,v) ∈ ds.zip vs →
      HoldsTag p g s bm i cur (writes regs ds zs) (returned result saved ds rs) r v := by
  induction ds generalizing vs zs rs saved regs with
  | nil =>
    cases vs <;> cases zs <;> cases rs <;> first | exact ⟨rfl,fun _ _ m => nomatch m⟩ | exact False.elim ok | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      cases zs <;> cases rs <;> try contradiction
      all_goals try exact False.elim ok
      rename_i z zs r rs
      obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
      let reg := regs.insert d z
      let dep := saved.set d (result.get r) (result.get_le r)
      obtain ⟨size,tail⟩ := ih dep reg (Nat.succ.inj len) uniq ok.2.2 tags.2
      refine ⟨congrArg Nat.succ size,?_⟩
      intro k ty m
      cases m with
      | head =>
        obtain ⟨rv,dv⟩ := outside ds zs rs reg result dep absent
        refine ⟨z,rv.trans (SortedMap.find?_insert_same ..),?_⟩
        change ValProv p s g bm i cur (cur.join ((returned result dep ds rs).get d)) v z
        rw [dv,show dep.get d = result.get r from RegDep.get_set ..]
        exact tags.1
      | tail _ m => exact tail k ty m


private theorem assembleTags {j : Inst} (saved result : RegDep acq)
    (old : ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid regs cur
      (fun r => cur.join (saved.get r)) stk b)
    (prior : ActivationProv p s g bm tid frame cur (fun r => cur.join (saved.get r)) regs b)
    (layout : Layout b.ctx y ds vs cs)
    (st : InstStable b.ctx.names b.inst j)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur j vs zs
      (rs.map fun r => cur.join (result.get r)))
    (tags : Tagged p s g bm cur j vs zs (rs.map fun r => cur.join (result.get r)))
    (caps : TagCapListLive p s g bm tid frame cur j cs ret)
    (join : PCM.op ret b.frameWorld = some world) :
    ActivationProv p s g bm tid frame cur
      (fun r => cur.join ((returned result saved ds rs).get r)) (writes regs ds zs)
      {b with ctx := y,inst := j,frameWorld := world} := by
  have kept := TagCapListLive.rebase st (fun _ m => by
    obtain ⟨_,hit⟩ := memCaps.mp m
    exact old.capsClosed _ _ hit) prior.1
  refine ⟨(caps.append kept join).of_perm layout.caps.symm,?_⟩
  intro r v z hit get
  rcases layout.vals _ _ hit with mem | e
  · obtain ⟨_,reg,tag⟩ := (writeTags result saved regs layout.length layout.nodup vals tags).2 r v mem
    cases get.symm.trans reg
    exact tag
  have ne : r ∉ ds := by
    intro m
    rw [Ctx.val,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (layout.above _ m)] at e
    cases e
  obtain ⟨rv,dv⟩ := outside ds zs rs regs result saved ne
  dsimp only
  rw [dv]
  exact ValProv.rebase st (old.valsClosed _ _ e) (prior.2 _ _ _ e (rv.symm.trans get))

private theorem unpackTags {k : Inst} {w : ExistsWits} {effs}
    (valid : validSig env sig = true) (cl : Γ.closedCallSubst σ = true)
    (ag : InstAgreesSubst i σ sig.quant j)
    (total : ∀ n e, σ.shares.lookup n = some e → ∃ v, i.evalShare e = some v)
    (fr : Opening.Fresh Γ fresh) (ren : rename sig.quant.existsQuant fresh = some w)
    (sub : sig.retCaps.mapM (combine σ w).substCap = some cs)
    (ext : InstExt j sig.quant.existsQuant k)
    (vals : Tagged p s g bm cur k sig.retVals zs effs)
    (caps : TagCapListLive p s g bm tid frame cur k sig.retCaps ret) :
    let a := put i k sig.quant.existsQuant fresh
    Tagged p s g bm cur a
      (sig.retVals.map (combine σ w).substVal) zs effs ∧
    TagCapListLive p s g bm tid frame cur a cs ret := by
  obtain ⟨_,op,_,_,vc,cc⟩ := sigInfo valid
  have st := (rebound op cl ag ext ren fr).symm
  have keep := stable fr i k sig.quant.existsQuant
  have rel := Shares.realize (put i k sig.quant.existsQuant fresh) (combine σ w) (by
    intro n e hit
    obtain ⟨_,ev⟩ := total _ _ hit
    have name := allOk (Bool.and_eq_true_iff.mp cl).2 (n,e) (lookupIn hit)
    exact ⟨_,(keep.evalShare name).symm.trans ev⟩)
  exact ⟨(substTags rel).mpr
    (stableTags st (fun _ m => (Bool.and_eq_true_iff.mp (vc _ m)).1) vals),
    (tagList rel sub).1 (TagCapListLive.rebase st (fun _ m => (Bool.and_eq_true_iff.mp (cc _ m).2).1) caps)⟩

end

theorem domain {q} (ok : instantiates Γ q σ = true) (ag : InstAgreesSubst i σ q j) :
    Γ.closedCallSubst σ = true ∧ ∀ n e, σ.shares.lookup n = some e → ∃ v, i.evalShare e = some v := by
  obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,eq⟩ := Bool.and_eq_true_iff.mp ok
  have keys : σ.shares.map Prod.fst = q.forallShares := of_decide_eq_true eq
  refine ⟨?_,?_⟩
  · repeat' first | exact ok | obtain ⟨ok,_⟩ := Bool.and_eq_true_iff.mp ok
  intro n e hit
  have m : n ∈ q.forallShares := by
    rw [← keys]; exact mem_map_of_mem Prod.fst (lookupIn hit)
  obtain ⟨_,hit',ev⟩ := ag.shares n m
  cases hit.symm.trans hit'
  rw [ev]; exact ag.realizes.2.2 _ m

end Output


namespace Frame
open Transfer Output
variable {f : ConcFrame} {fg : FrameGhost} {rs : List VReg} {vs : List RawVal}
  {fs : List ConcFrame} {gs : List FrameGhost} {u : ThreadState} {ret : WorldPerm}

def resumed (ww : WordWidth) (t : ThreadState) (f : ConcFrame) (fs : List ConcFrame) (rs : List Nat)
    (vs : List RawVal) : ThreadState :=
  {t with
    regs := writes f.regs f.outVals vs
    funcId := f.funcId, frameId := f.frameId, expr := f.next
    joins := f.joins, joinLoops := f.joinLoops, loopTarget := f.loopTarget
    hwStack := f.hwStack, callStack := fs, stackUsed := t.stackUsed-callFrameOverhead ww
    acqView := t.acqView.join f.savedAcq
    deps := returned (t.deps.grow (View.left _ _)) (f.savedDeps.grow (View.right _ _)) f.outVals rs}

theorem resumeRun {ks w} (expr : t.expr = .ret rs ks w)
    (empty : t.hwStack = []) (stack : t.callStack = f::fs)
    (read : rs.mapM t.regs.find? = some vs) (len : f.outVals.length = vs.length) :
    Conc.transition p ft mmio ext limit s t c = some (s,resumed p.wordWidth t f fs rs vs,.ret) := by
  rw [Conc.transition,expr]
  dsimp only
  rw [Conc.resume,empty,stack,read]
  dsimp only
  dsimp only [guard,Bind.bind,Option.bind,Pure.pure,List.isEmpty] 
  rw [Output.bindVals _ len]; rfl

private theorem resumeWorldGhost (act : Active p types s c t env g a ft)
    (saved : a.saved = fg::gs)
    (op : PCM.op ret (.stackTopPerm t.tid t.frameId) = some a.frameWorld) :
    ∃ frame thread, PCM.op ret fg.frameWorld = some frame ∧
      worldProduct (frame :: gs.map (fun b => b.frameWorld)) = some thread ∧
      Edit g.globalWorld t.tid t.nextFrameId a.threadWorld thread ∧
      SameHandles a.threadWorld thread := by
  have prod := act.prod
  rw [saved,List.map_cons,worldProduct] at prod
  obtain ⟨_,stack,first⟩ := option_bind_some prod
  obtain ⟨rest,others,second⟩ := option_bind_some stack
  rw [PCM.op_comm] at op
  have flip := op
  rw [PCM.op_comm] at flip
  obtain ⟨thread,parts,drop⟩ := PCM.op_assoc_right op first
  obtain ⟨frame,joined,pair⟩ := PCM.op_assoc_left second parts
  refine ⟨frame,thread,joined,?_,(pop act flip).frame first parts,dropStack drop⟩
  rw [worldProduct,others]; exact pair

theorem resumeWorld (act : Active p types s c t env g a ft)
    (saved : a.saved = fg::gs)
    (op : PCM.op ret (.stackTopPerm t.tid t.frameId) = some a.frameWorld) :
    ∃ frame thread, PCM.op ret fg.frameWorld = some frame ∧
      worldProduct (frame :: gs.map (fun b => b.frameWorld)) = some thread ∧
      Edit g.globalWorld t.tid t.nextFrameId a.threadWorld thread := by
  obtain ⟨frame,thread,joined,prod,edit,_⟩ := resumeWorldGhost act saved op
  exact ⟨frame,thread,joined,prod,edit⟩

theorem reroute {log pools atoms h}
    (prior : ListMatches (FrameWf p types env h log pools atoms t) fs gs)
    (tid : u.tid = t.tid) (cur : u.curView = t.curView) (acq : t.acqView.le u.acqView) :
    ListMatches (FrameWf p types env h log pools atoms u) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact prior
  | cons f fs ih =>
    cases gs with
    | nil => exact prior
    | cons b gs =>
      obtain ⟨wf,tail⟩ := prior
      refine ⟨⟨?_,wf.control,?_,View.trans wf.acquired acq,wf.resumedLink,wf.verified⟩,ih tail⟩
      · rw [tid,cur]; exact wf.saved
      rw [cur]; exact wf.readable

theorem resumedUsed (act : Active p types s c t env g a ft)
    (empty : t.hwStack = []) (stack : t.callStack = f::fs) :
    t.stackUsed - callFrameOverhead p.wordWidth = hwStackBytes f.hwStack +
      (fs.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * fs.length := by
  rw [act.thread.used,empty,stack,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
    ← Nat.add_assoc, Nat.add_sub_cancel]
  exact congrArg (· + _) (Nat.zero_add _)

theorem expected (wf : FrameWf p types env s.heap g.log g.pools g.atoms t f fg)
    (ref : (RetSpec.ofFunc a.func a.inst).Refines p fg.expected)
    (sat : (RetSpec.ofFunc a.func a.inst).SatisfiesAt p s.heap g.log g.pools g.atoms
      t.tid t.frameId t.curView vs (rs.map t.effView) ret (some (ChildAt env s g))) :
    ∃ j, InstExt fg.expected.inst fg.sig.quant.existsQuant j ∧
      RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView j fg.sig.retVals vs (rs.map t.effView) ∧
      Caps p g s.heap t.tid t.frameId t.curView j fg.sig.retCaps ret (some (ChildAt env s g)) := by
  obtain ⟨_,_,_,vals,cs,ex,strip,_⟩ := wf.resumedLink
  obtain ⟨w,eq,post⟩ := ref.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  rw [strip] at eq
  change w = ret at eq; subst w
  obtain ⟨j,ext,ok,caps,lk,hm⟩ := post
  rw [← vals,← cs,← ex]
  have same : fg.expected.resources = fg.expected.caps := by rw [RetSpec.resources,strip]; rfl
  rw [same] at caps lk hm
  exact ⟨j,ext,ok,caps,lk,hm⟩


private theorem restoreGhost {ks w} (act : Active p types s c t env g a ft)
    (expr : t.expr = .ret rs ks w) (stack : t.callStack = f::fs) (saved : a.saved = fg::gs)
    (wf : FrameWf p types env s.heap g.log g.pools g.atoms t f fg)
    (tail : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms t) fs gs) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨empty,vs,ret,rd,op,sat⟩ := satisfiesAt act expr
  obtain ⟨frame,thread,joined,prod,edit,kept⟩ := resumeWorldGhost act saved op
  have st := act.ret
  rw [saved] at st
  obtain ⟨ref,next⟩ := st
  obtain ⟨k,extn,vals,caps⟩ := expected wf ref sat
  obtain ⟨inputs,outs,valid,_,_,_,_,ag⟩ := wf.resumedLink
  obtain ⟨cl,total⟩ := domain inputs ag
  obtain ⟨wits,cs,ren,fr,sub,layout⟩ := describe wf.saved.context valid cl ag outs
  have sigInfo := Transfer.sigInfo valid
  obtain ⟨_,_,_,_,_,cc⟩ := sigInfo
  have moved := caps.moveTo (tid' := t.tid) (frame' := f.frameId) act.idx act.wf.verified
    (fun _ m => movable (cc _ m).1)
  obtain ⟨stable,values,res⟩ := unpack valid cl ag total fr ren sub extn vals moved
  obtain ⟨ty,hit,tr,chk⟩ := wf.verified
  have hm := act.saved fg (by rw [saved]; exact .head _)
  let result := t.deps.grow (View.left _ f.savedAcq)
  let keep := f.savedDeps.grow (View.right t.acqView _)
  obtain ⟨len,active,ctrl,step,handles⟩ := assemble (rs := rs) keep result wf.saved hm act.idx
    layout tr.agrees hit (wf.control _ hit) stable values res joined
  let u := resumed p.wordWidth t f fs rs vs
  let b : ThreadGhost := {a with
    toActivation := {fg.toActivation with ctx := fg.resumed, inst := put fg.inst k fg.sig.quant.existsQuant fg.fresh, frameWorld := frame}
    saved := gs, threadWorld := thread}
  have view := act.thread.views
  have run := resumeRun (p := p) (ft := ft) (mmio := mmio) (ext := ext) (limit := limit) (s := s)
    (c := c) expr empty stack rd len
  refine commitGhost (b := b) (u := u) act run (.inr rfl) kept (fun _ _ => act.live)
    rfl act.unjoined rfl (Nat.le_refl _) rfl edit
    ⟨view.release,View.trans view.current (View.left _ _),
      View.lub view.acquire (View.trans wf.acquired view.acquire)⟩ (resumedUsed act empty stack) ?_ ?_
  · unfold ThreadBodyWf
    rw [show u.completed = none from act.live]
    refine ⟨act.unjoined,active,⟨ty,hit,tr,chk⟩,?_,reroute tail rfl rfl (View.left _ _),
      StackRetWf.mono next (wf.control _ hit) step wf.saved.realizes,prod⟩
    intro ft' get
    cases hit.symm.trans get
    exact ctrl
  exact fun _ => ⟨handles,fun d m => act.saved d (by rw [saved]; exact .tail _ m)⟩

private theorem restoreProv {ks w m z} (act : Active p types s c t env g a ft)
    (inv : Prov.ProvInv p types env s g m z) (expr : t.expr = .ret rs ks w) (stack : t.callStack = f::fs) (saved : a.saved = fg::gs)
    (wf : FrameWf p types env s.heap g.log g.pools g.atoms t f fg)
    (tail : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms t) fs gs) :
    Result p types mmio ext limit s env g c m z := by
  obtain ⟨empty,vs,ret,rd,op,_,sat⟩ := returnTags act inv expr
  obtain ⟨frame,thread,joined,prod,edit,kept⟩ := resumeWorldGhost act saved op
  have st := act.ret
  obtain ⟨⟨_,frames⟩,edges⟩ := activeTags act inv
  rw [stack,saved] at frames
  rw [saved] at edges
  rw [saved] at st
  obtain ⟨_,next⟩ := st
  obtain ⟨ref,rest⟩ := edges
  obtain ⟨w',k,eq,post⟩ := ref.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  obtain ⟨_,_,_,vsEq,csEq,exEq,strip,_⟩ := wf.resumedLink
  rw [strip] at eq
  change w' = ret at eq
  subst w'
  obtain ⟨extn,vals,capTags,links,hs,vt⟩ := post
  have resources : fg.expected.resources = fg.sig.retCaps := by
    rw [RetSpec.resources,strip]; exact csEq
  rw [resources] at capTags links hs
  rw [vsEq] at vals vt
  rw [exEq] at extn
  have caps : Caps p g s.heap t.tid t.frameId t.curView k fg.sig.retCaps ret
      (some (ChildAt env s g)) := ⟨capTags.toCapListVis,links,hs⟩
  obtain ⟨inputs,outs,valid,_,_,_,_,ag⟩ := wf.resumedLink
  obtain ⟨cl,total⟩ := domain inputs ag
  obtain ⟨wits,cs,ren,fr,sub,layout⟩ := describe wf.saved.context valid cl ag outs
  have sigInfo := Transfer.sigInfo valid
  obtain ⟨_,_,_,_,_,cc⟩ := sigInfo
  have moved := caps.moveTo (tid' := t.tid) (frame' := f.frameId) act.idx act.wf.verified
    (fun _ m => movable (cc _ m).1)
  obtain ⟨stable,values,res⟩ := unpack valid cl ag total fr ren sub extn vals moved
  have tagMoved := moveTags (tid' := t.tid) (frame' := f.frameId) act.idx act.wf.verified
    (fun _ m => movable (cc _ m).1) capTags
  obtain ⟨vTags,rTags⟩ := unpackTags valid cl ag total fr ren sub extn vt tagMoved
  obtain ⟨ty,hit,tr,chk⟩ := wf.verified
  have hm := act.saved fg (by rw [saved]; exact .head _)
  let result := t.deps.grow (View.left _ f.savedAcq)
  let keep := f.savedDeps.grow (View.right t.acqView _)
  obtain ⟨len,active,ctrl,step,handles⟩ := assemble (rs := rs) keep result wf.saved hm act.idx
    layout tr.agrees hit (wf.control _ hit) stable values res joined
  let u := resumed p.wordWidth t f fs rs vs
  let b : ThreadGhost := {a with
    toActivation := {fg.toActivation with ctx := fg.resumed, inst := put fg.inst k fg.sig.quant.existsQuant fg.fresh, frameWorld := frame}
    saved := gs, threadWorld := thread}
  have view := act.thread.views
  have run := resumeRun (p := p) (ft := ft) (mmio := mmio) (ext := ext) (limit := limit) (s := s)
    (c := c) expr empty stack rd len
  refine (commitGhostExact (b := b) (u := u) act run (.inr rfl) kept (fun _ _ => act.live)
    rfl act.unjoined rfl (Nat.le_refl _) rfl edit
    ⟨view.release,View.trans view.current (View.left _ _),
      View.lub view.acquire (View.trans wf.acquired view.acquire)⟩ (resumedUsed act empty stack) ?body ?hm).lift act inv ?tags
  case tags =>
    rw [← act.tid]
    have av := assembleTags (rs := rs) keep result wf.saved frames.1 layout stable values vTags rTags joined
    exact ⟨fun _ => ⟨⟨av,frames.2⟩,Prov.StackRetProv.mono rest (wf.control _ hit) step wf.saved.realizes⟩,
      fun _ e => by cases act.live.symm.trans e⟩
  · unfold ThreadBodyWf
    rw [show u.completed = none from act.live]
    refine ⟨act.unjoined,active,⟨ty,hit,tr,chk⟩,?_,reroute tail rfl rfl (View.left _ _),
      StackRetWf.mono next (wf.control _ hit) step wf.saved.realizes,prod⟩
    intro ft' get
    cases hit.symm.trans get
    exact ctrl
  exact fun _ => ⟨handles,fun d m => act.saved d (by rw [saved]; exact .tail _ m)⟩

theorem restore {ks w} (act : Active p types s c t env g a ft)
    (expr : t.expr = .ret rs ks w) (stack : t.callStack = f::fs) (saved : a.saved = fg::gs)
    (wf : FrameWf p types env s.heap g.log g.pools g.atoms t f fg)
    (tail : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms t) fs gs) :
    Sound p types mmio ext limit s c :=
  Witness.sound act (restoreGhost act expr stack saved wf tail)

end Frame

private theorem retGhost (act : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) : Witness p types mmio ext limit s env g c := by
  cases stack : t.callStack with
  | nil =>
    cases eq : t.tid with
    | zero => exact retMainGhost act expr stack eq
    | succ n => exact retChildGhost act expr stack (by rw [eq]; exact Nat.succ_pos n)
  | cons f fs =>
    have frames := act.frames
    rw [stack] at frames
    cases saved : a.saved <;> rw [saved] at frames
    · cases frames
    exact Frame.restoreGhost act expr stack saved frames.1 frames.2

theorem ret_sound (act : Active p types s c t env g a ft) {rs ks w}
    (expr : t.expr = .ret rs ks w) : Sound p types mmio ext limit s c :=
  Witness.sound act (retGhost act expr)


private theorem verifyGuard {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (if b then (throw msg >>= k) else k ()) = .ok ()) : b = false ∧ k () = .ok () := by
  cases b
  · exact ⟨rfl,h⟩
  · cases h

theorem signatures (idx : index p = some env) (verified : verifyProg p = .ok ()) :
    (∀ k f, env.functions.get k = some f → validSig env (signature f) = true) ∧
    (∀ k sig, env.sigIndex.get k = some sig → validSig env sig = true) := by
  rw [verifyProg,idx] at verified
  obtain ⟨sigs,h⟩ := verifyGuard (verifyGuard (verifyGuard (verifyGuard verified).2).2).2
  have fns := (verifyGuard (verifyGuard (verifyGuard h).2).2).2
  dsimp only at fns
  constructor
  · intro k f hit
    rw [index_functions idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    cases run : env.funcs.mapM (checkFunc env) with
    | none => rw [run] at fns; cases fns
    | some =>
      obtain ⟨_,_,check⟩ := (Transfer.subMem run).1 _ mem
      obtain ⟨_,gd,_⟩ := option_bind_some check
      exact passed gd
  intro k sig hit
  have mem := (Table.make_get_mem (index_sound idx).sigs _ _).mp hit
  rw [← (index_sound idx).prog] at mem
  exact allOk ((Bool.not_eq_false' _).mp sigs) _ mem

namespace Join
open Transfer Output SoundnessMemPack
variable {σ : CallSubst} {sig : FuncSig} {fn : Nat}

theorem childInfo (act : Active p types s c t env g a ft)
    (ch : child env fn = some sig) :
    validSig env sig = true ∧
    (∀ c ∈ sig.retCaps, c.isSend p.schema p.packs = true) ∧
    sig.retCaps.filter (fun c => !decide (c = .effect .sync)) = sig.retCaps := by
  obtain ⟨f,get,run⟩ := option_bind_some ch
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  cases run
  have send := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed guarded)).1).2
  have valid := (signatures act.idx act.wf.verified).1 _ _ get
  have filtered {xs : List C} {P Q : C → Bool} (all : xs.all P = true) :
      (xs.filter Q).all P = true := Output.every fun _ m => allOk all _ (List.mem_filter.mp m).1
  refine ⟨?_,?_,?_⟩
  · unfold validSig at valid ⊢
    cases scope : f.quant.scope? with
    | none => dsimp only [signature] at valid; rw [scope] at valid; cases valid
    | some ns =>
      dsimp only [signature] at valid ⊢
      rw [scope] at valid ⊢
      have aux {a : Option Unit} (h : a.isSome = true) : ∃ v, a = some v := by
        cases a <;> first | exact ⟨_,rfl⟩ | cases h
      obtain ⟨_,hit⟩ := aux valid
      obtain ⟨_,eq,hit⟩ := option_bind_some hit
      obtain ⟨_,uniq,hit⟩ := option_bind_some hit
      cases eq
      obtain ⟨_,ex,hit⟩ := option_bind_some hit
      obtain ⟨_,vs,cs⟩ := option_bind_some hit
      obtain ⟨ins,outs⟩ := Bool.and_eq_true_iff.mp (passed cs)
      dsimp only [Bind.bind,Option.bind]
      rw [uniq]; dsimp only
      rw [ex]; dsimp only
      rw [vs]; dsimp only
      have pass {b : Bool} (h : b = true) : (guard b : Option Unit).isSome = true := by cases h; rfl
      exact pass (Bool.and_eq_true_iff.mpr ⟨filtered (Q := fun c => !decide (c = .effect .sync)) ins,filtered (Q := fun c => !decide (c = .effect .sync)) outs⟩)
  · rw [← (index_sound act.idx).prog]; exact allOk send
  have twice (P : C → Bool) (xs : List C) : (xs.filter P).filter P = xs.filter P := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.filter_cons]; split
      · rename_i e; rw [List.filter_cons,ite_eq_left e,ih]
      exact ih
  exact twice _ _

def restrict (σ : CallSubst) (ns : List Nat) : CallSubst :=
  {σ with shares := σ.shares.filter (fun z => ns.contains z.1)}

theorem look {ns : List Nat} {n} (m : n ∈ ns) :
    (restrict σ ns).shares.lookup n = σ.shares.lookup n := by
  unfold restrict; dsimp only
  generalize σ.shares = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons,List.lookup_cons]
    split
    · rw [List.lookup_cons,ih]
    rename_i miss
    have ne : (n == a.1) = false := Bool.eq_false_iff.mpr fun eq =>
      miss (Output.natMem.mpr (Nat.beq_eq.mp eq ▸ m))
    rw [ne]; exact ih

theorem shEq {ns e} (cl : ShareExpr.varsIn ns e = true) :
    substShare (restrict σ ns).shares e = substShare σ.shares e := by
  rw [substShare_eq,substShare_eq,ShareExpr.subst,ShareExpr.subst]
  have terms : ShareExpr.substTerms
      (fun k => ((restrict σ ns).shares.lookup k).getD (.varExpr k)) e.terms =
      ShareExpr.substTerms (fun k => (σ.shares.lookup k).getD (.varExpr k)) e.terms := by
    have ok := Output.vars.mp cl
    clear cl
    generalize e.terms = xs at ok ⊢
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨v,c⟩ := a
      obtain ⟨m,rest⟩ := Shares.cons.mp ok
      rw [ShareExpr.substTerms,ShareExpr.substTerms,look (n := v) m,ih rest]
  rw [terms]


private theorem readEq {ns} {m : ReadPerm} {Γ}
    (cl : m.closedIn Γ = true) (eq : Γ.shares = ns) :
    m.subst (restrict σ ns).shares = m.subst σ.shares := by
  subst ns
  cases m with
  | imm => rfl
  | share e => exact congrArg (Option.map ReadPerm.share) (shEq (σ := σ) (e := e) cl)

private theorem modeEq {ns} {m : MemPerm} {Γ}
    (cl : m.closedIn Γ = true) (eq : Γ.shares = ns) :
    m.subst (restrict σ ns).shares = m.subst σ.shares := by
  cases m with
  | uninit => rfl
  | read e => exact congrArg (Option.map MemPerm.read) (readEq (σ := σ) (m := e) cl eq)

theorem subEq {Γ ns} {c : C} (cl : c.closedIn Γ = true) (eq : Γ.shares = ns)
    (send : c.isSend p.schema p.packs = true) :
    (restrict σ ns).substCap c = σ.substCap c := by
  cases c <;> try rfl
  case threadHandle => cases send
  all_goals rw [CallSubst.substCap,CallSubst.substCap]
  case «opaque» =>
    subst ns; rw [shEq (σ := σ) cl]
  all_goals obtain ⟨_,b⟩ := Bool.and_eq_true_iff.mp cl
  case poolCap => rw [readEq b eq]; rfl
  case atomic => subst ns; rw [shEq (σ := σ) b]; rfl
  all_goals rw [modeEq b eq]; rfl

theorem limitShares {q Γ j} (cl : NomScope.closedCallSubst Γ σ = true)
    (ag : InstAgreesSubst i σ q j) :
    let τ := restrict σ q.forallShares
    Γ.closedCallSubst τ = true ∧ InstAgreesSubst i τ q j ∧
      ∀ n e, τ.shares.lookup n = some e → ∃ v, i.evalShare e = some v := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp cl).1,
    Output.every (fun _ m => allOk (Bool.and_eq_true_iff.mp cl).2 _ (List.mem_filter.mp m).1)⟩,
    ⟨ag.realizes,?_,ag.pos,?_⟩,?_⟩
  · intro s; cases s <;> exact ag.noms _ 
  · intro n m; rw [look m]; exact ag.shares n m
  intro n e hit
  have mem := Output.lookupIn hit
  have m : n ∈ q.forallShares := Output.natMem.mp (List.mem_filter.mp mem).2
  rw [look m] at hit
  obtain ⟨_,get,eq⟩ := ag.shares n m
  cases hit.symm.trans get
  rw [eq]; exact ag.realizes.2.2 n m

theorem restrictCaps {ds} (valid : validSig env sig = true)
    (send : ∀ c ∈ sig.retCaps, c.isSend p.schema p.packs = true)
    (sub : sig.retCaps.mapM σ.substCap = some ds) :
    sig.retCaps.mapM (restrict σ sig.quant.forallShares).substCap = some ds := by
  obtain ⟨Γ,op,_,_,_,cc⟩ := sigInfo valid
  have eq : Γ.shares = sig.quant.forallShares := by
    obtain ⟨_,_,op⟩ := option_bind_some op
    obtain ⟨_,_,op⟩ := option_bind_some op
    cases op; rfl
  have same : ∀ c ∈ sig.retCaps, (restrict σ sig.quant.forallShares).substCap c = σ.substCap c :=
    fun _ m => subEq (Bool.and_eq_true_iff.mp (cc _ m).2).1 eq (send _ m)
  clear send cc
  generalize sig.retCaps = cs at sub same ⊢
  induction cs generalizing ds with
  | nil => exact sub
  | cons c cs ih =>
    rw [Verify.mapM_cons] at sub ⊢
    obtain ⟨_,hd,sub⟩ := option_bind_some sub
    obtain ⟨_,tl,sub⟩ := option_bind_some sub
    rw [same _ (.head _),hd,ih tl (fun _ m => same _ (.tail _ m))]
    exact sub

theorem restrictVals {ns vs} :
    List.map (restrict σ ns).substVal vs = vs.map σ.substVal := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.map_cons,ih]
    cases v <;> try rfl


end Join

namespace Transfer
open SoundnessMemPack
variable {ks : List Nat} {cs : List C} {world : WorldPerm} {b : Activation}

theorem splitEdit (con : x.consume ks cs = some y) :
    y.vs = x.vs ∧ y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop ∧
    ∀ k c, y.cap k = some c → x.cap k = some c := by
  obtain ⟨_,_,fold⟩ := option_bind_some con
  clear con
  generalize ks.zip cs = ps at fold
  induction ps generalizing x with
  | nil => cases fold; exact ⟨rfl,rfl,rfl,rfl,fun _ _ => id⟩
  | cons a ps ih =>
    obtain ⟨k,c⟩ := a
    rw [List.foldlM_cons] at fold
    obtain ⟨_,use,tail⟩ := option_bind_some fold
    obtain ⟨vs,nm,js,lp,old⟩ := ih tail
    have take := Ctx.useC_iff.mp use
    obtain ⟨_,_,eq⟩ := option_bind_some take
    cases eq
    refine ⟨vs,nm,js,lp,?_⟩
    intro d t hit
    have got := old _ _ hit
    by_cases e : d = k
    · subst d; cases (Ctx.take_cap_same take).symm.trans got
    exact (Ctx.take_cap_ne take e).symm.trans got

theorem suspend (h : Active p types s c t env g a ft)
    (con : a.ctx.consume ks cs = some y)
    (ord : ∀ c ∈ cs, c.allowedInSig = true) :
    ∃ spent rest, Caps p g s.heap t.tid t.frameId t.curView a.inst cs spent (some (ChildAt env s g)) ∧
      PCM.op spent rest = some a.frameWorld ∧
      ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
        t.curView t.effView t.hwStack {a.toActivation with ctx := y,frameWorld := rest} ∧
      HandleMatches env s g.threads {a.toActivation with ctx := y,frameWorld := rest} ∧
      ControlMatches env a.func ft y a.inst t.joins t.joinLoops t.loopTarget := by
  obtain ⟨spent,rest,left,right,op⟩ := (activeCaps h).consume con
  obtain ⟨vs,names,js,lp,old⟩ := splitEdit con
  have act := h.act
  have val (r v) (hit : y.val r = some v) : a.ctx.val r = some v := by rw [Ctx.val,vs] at hit; exact hit
  refine ⟨spent,rest,left,op,?_,(handles h.idx).mpr right.handles,
    h.ctrl.step (ScopeStep.same vs names) js lp⟩
  have ag := h.trace.agrees
  refine ⟨act.func,⟨ft,h.ty,fun _ _ hit => ag.values _ _ (val _ _ hit),
    fun _ _ hit => ag.caps _ _ (old _ _ hit)⟩,Ctx.consume_wf act.context con,?_,?_,act.realizes,
    fun _ _ hit => act.regsSat _ _ (val _ _ hit),right.resources,
    fun _ _ hit => act.linked _ _ (old _ _ hit),?_⟩
  · intro r v hit; change v.closedIn y.names = true; rw [names]; exact act.valsClosed _ _ (val _ _ hit)
  · intro k c hit; change c.closedIn y.names = true; rw [names]; exact act.capsClosed _ _ (old _ _ hit)
  refine ⟨fun _ _ _ e => act.stack.1 _ _ _ (old _ _ e),
    fun _ _ _ _ _ _ _ _ _ e => act.stack.2.1 _ _ _ _ _ _ _ _ _ (old _ _ e),?_⟩
  intro d loc n get
  obtain ⟨k,c,l,u,al,prev,next,hit,ev⟩ := act.stack.2.2 d loc n get
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  rcases List.mem_append.mp (proj.subset (memCaps.mpr ⟨_,hit⟩)) with m|m
  · cases ord _ m
  obtain ⟨_,cap⟩ := memCaps.mp m
  exact ⟨_,_,_,_,_,_,_,cap,ev⟩

theorem advance {eff : Nat → View} {cur v tid frame fid regs stk} (le : View.le cur v)
    (act : ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid regs cur
      (fun r => cur.join (eff r)) stk b) :
    ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid regs v
      (fun r => v.join (eff r)) stk b := by
  refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,act.realizes,?_,
    act.resources.map_R le (fun _ z => z.mono le),fun _ _ e => (act.linked _ _ e).mono le,act.stack⟩
  intro r ty e
  obtain ⟨z,hit,sat,vis⟩ := act.regsSat _ _ e
  exact ⟨z,hit,sat,vis.mono le (View.join_mono le (View.refl _))⟩

theorem forwardFrames {fs gs u} (ok : s.heap.Consistent p.wordWidth)
    (tid : ThreadState.tid u = t.tid) (cur : t.curView.le u.curView) (acq : t.acqView.le u.acqView)
    (fr : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms t) fs gs) :
    ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms u) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact fr
  | cons f fs ih =>
    cases gs with
    | nil => exact fr
    | cons b gs =>
      obtain ⟨wf,tail⟩ := fr
      refine ⟨⟨?_,wf.control,wf.readable.mono ok cur,View.trans wf.acquired acq,
        wf.resumedLink,wf.verified⟩,ih tail⟩
      rw [tid]; exact advance (g := g) (s := s) cur wf.saved
end Transfer


namespace Join
open Transfer Output Frame
variable {k : Nat} {u child : ThreadState} {bg b : ThreadGhost} {rest th fw tw gw : WorldPerm}

def retired (bg : ThreadGhost) := {bg with threadWorld := .empty}
private def interim (g : ConcGhost) (k : Nat) (bg : ThreadGhost) :=
  revise g k (retired bg) g.threadWorld g.globalWorld

def both (g : ConcGhost) (k : Nat) (bg : ThreadGhost) (tid : Nat) (b : ThreadGhost)
    (tw gw : WorldPerm) :=
  revise (interim g k bg) tid b tw gw

def afterJoin (s : ConcState) (k : Nat) (child : ThreadState) :=
  install s k {child with joined := true}

structure Split (g : ConcGhost) (k tid : Nat) (bg a : ThreadGhost)
    (rest fw th tw gw : WorldPerm) : Prop where
  frame : PCM.op bg.threadWorld rest = some fw
  prod : worldProduct (fw :: a.saved.map (fun v => v.frameWorld)) = some th
  slots : ∀ l off, PCM.op (bg.threadWorld.lookup (.slot l off))
    (a.threadWorld.lookup (.slot l off)) = some (th.lookup (.slot l off))
  global : PCM.op (.threadHandlePerm k) gw = some g.globalWorld
  sep : ∀ b, b.threadWorld = th → (both g k bg tid b tw gw).Separated

-- Before consuming the ticket, the parent's and child's combined world
-- is exactly the new parent's world framed by that one handle.
private structure Merge (k : Nat) (child parent result : WorldPerm) : Prop where
  held : parent.lookup (.threadHandle k) = .share .one
  spent : result.lookup (.threadHandle k) = .empty
  other : ∀ key, key ≠ .threadHandle k →
    PCM.op (child.lookup key) (parent.lookup key) = some (result.lookup key)

private theorem partitionGhost (act : Active p types s c t env g a ft) (ne : k ≠ c.tid)
    (found : g.threads.find? k = some bg)
    (op : PCM.op (.threadHandlePerm k) rest = some a.frameWorld) :
    ∃ fw th tw gw, Split g k c.tid bg a rest fw th tw gw ∧ Merge k bg.threadWorld a.threadWorld th := by
  have sep := act.valid.separated
  obtain ⟨parent,drop,hole⟩ := thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp found) sep.threads
  let d := interim g k bg
  have hit : d.threads.find? c.tid = some a := (revise_ne ne.symm).trans act.ghost
  have prod : worldProduct d.Components = some parent :=
    (hole (retired bg)).trans (PCM.op_unit_left _)
  obtain ⟨others,first,plug⟩ := thread_hole d.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp hit) prod
  obtain ⟨together,join,full⟩ := PCM.op_assoc_left first drop
  obtain ⟨stack,sp,fr⟩ := option_bind_some act.prod
  obtain ⟨remaining,paired,handle⟩ := PCM.op_assoc_right op fr
  obtain ⟨th,parts,spent⟩ := PCM.op_assoc_swap handle join
  obtain ⟨fw,frame,thread⟩ := PCM.op_assoc_left paired parts
  obtain ⟨tw,tp,ticket⟩ := PCM.op_assoc_right spent full
  obtain ⟨gw,last,global⟩ := PCM.op_assoc_right ticket sep.total
  have other (key) (ne : key ≠ .threadHandle k) :
      PCM.op (bg.threadWorld.lookup key) (a.threadWorld.lookup key) = some (th.lookup key) := by
    have eq := SortedFinMap.op_lookup spent key
    rw [WorldPerm.threadHandlePerm,SortedFinMap.lookup_singleton_ne ne,PCM.op_unit_left] at eq
    exact (SortedFinMap.op_lookup join _).trans eq.symm
  have held := SortedFinMap.op_lookup handle (.threadHandle k)
  rw [WorldPerm.threadHandlePerm,SortedFinMap.lookup_singleton_eq] at held
  rw [Perm.exclusive_share_one _ _ held,PCM.op_unit_right] at held
  refine ⟨fw,th,tw,gw,⟨frame,?_,fun l off => other (.slot l off) (by intro eq; cases eq),
    global,fun b e => ⟨(plug b).trans (e.symm ▸ tp),sep.pools,last⟩⟩,
    (Option.some.inj held).symm,SortedFinMap.exclusive_singleton Perm.exclusive_share_one spent,other⟩
  rw [worldProduct,sp]; exact thread

theorem partition (act : Active p types s c t env g a ft) (ne : k ≠ c.tid)
    (found : g.threads.find? k = some bg)
    (op : PCM.op (.threadHandlePerm k) rest = some a.frameWorld) :
    ∃ fw th tw gw, Split g k c.tid bg a rest fw th tw gw := by
  obtain ⟨fw,th,tw,gw,part,_⟩ := partitionGhost act ne found op
  exact ⟨fw,th,tw,gw,part⟩

private theorem perm_op_slot_source {a b c : Perm} (op : PCM.op a b = some c)
    (rd : c.isReadable = true ∨ c = .uninit) :
    (a.isReadable = true ∨ a = .uninit) ∨ (b.isReadable = true ∨ b = .uninit) := by
  cases a with
  | empty =>
    cases op; exact .inr rd
  | uninit => exact .inl (.inr rfl)
  | share _ => exact .inl (.inl rfl)
  | imm => exact .inl (.inl rfl)
  | atomic p1 d1 =>
    cases b with
    | empty => cases op; cases rd with | inl h => cases h | inr h => cases h
    | atomic p2 d2 =>
      change (if d1 = d2 then (p1.add? p2).map (Perm.atomic · d1) else none) = some c at op
      by_cases heq : d1 = d2
      · rw [ite_eq_left heq] at op
        cases hadd : p1.add? p2 <;> rw [hadd] at op <;> cases op
        cases rd with | inl h => cases h | inr h => cases h
      · rw [ite_eq_right heq] at op; cases op
    | _ => cases op


open SoundnessEffect (Factor)

private theorem component {ws w total} (m : w ∈ ws) (prod : worldProduct ws = some total) :
    Factor w total := by
  induction ws generalizing total with
  | nil => cases m
  | cons a ws ih =>
    obtain ⟨_,sub,op⟩ := option_bind_some prod
    cases m with
    | head => exact ⟨_,op⟩
    | tail _ m => exact (ih m sub).trans ⟨_,(PCM.op_comm _ _).trans op⟩

private theorem ticket {cs h pools atoms log R tid frame v r fn σ}
    (res : CapListVis p h pools atoms log R tid frame v i cs rest)
    (m : CapTy.threadHandle r fn σ ∈ cs) (id : i.evalNom .handle r = some k) :
    Factor (.threadHandlePerm k) rest := by
  induction cs generalizing rest with
  | nil => cases m
  | cons cap cs ih =>
    cases res with
    | cons hd tl op =>
      cases m with
      | head =>
        cases hd with
        | flat den _ _ _ =>
          rw [denoteFlatCap,id] at den; cases den; exact ⟨_,op⟩
      | tail _ m => exact (ih tl m).trans ⟨_,(PCM.op_comm _ _).trans op⟩

theorem Split.same (part : Split g k c.tid bg a rest fw th tw gw) {key}
    (ne : key ≠ .threadHandle k) : gw.lookup key = g.globalWorld.lookup key := by
  have eq := SortedFinMap.op_lookup part.global key
  rw [WorldPerm.threadHandlePerm,SortedFinMap.lookup_singleton_ne ne,PCM.op_unit_left] at eq
  exact Option.some.inj eq

private theorem noTicket (part : Split g k c.tid bg a rest fw th tw gw) :
    ¬ Factor (.threadHandlePerm k) gw := by
  rintro ⟨r,op⟩
  have empty := SortedFinMap.exclusive_singleton Perm.exclusive_share_one part.global
  have hit := SortedFinMap.op_lookup op (.threadHandle k)
  rw [WorldPerm.threadHandlePerm,SortedFinMap.lookup_singleton_eq,empty] at hit
  rw [Perm.exclusive_share_one _ _ hit,PCM.op_unit_right] at hit
  cases hit

private theorem reviseParent (act : Active p types s c t env g a ft)
    (part : Split g k c.tid bg a rest fw th tw gw) (ne : k ≠ c.tid)
    (root : b.rootRet = a.rootRet) (live : u.joined = false)
    {d : Activation} {tid frame fid regs cur eff stk}
    (wf : ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid regs cur eff stk d)
    (fac : Factor d.frameWorld gw) (hm : HandleMatches env s g.threads d) :
    HandleMatches env (install (afterJoin s k child) c.tid u) (both g k bg c.tid b tw gw).threads d := by
  have hit : (interim g k bg).threads.find? c.tid = some a := (revise_ne ne.symm).trans act.ghost
  apply Frame.revise_handles hit root live
  intro r v fn σ cap
  obtain ⟨j,tg,cg,sig,ev,ht,hg,more⟩ := hm _ _ _ _ cap
  have diff : j ≠ k := by
    intro eq
    subst j
    exact noTicket part ((ticket wf.resources (memCaps.mpr ⟨_,cap⟩) ev).trans fac)
  exact ⟨_,_,_,_,ev,(SortedMap.find?_insert_ne _ _ diff).trans ht,
    (revise_ne diff).trans hg,more⟩

theorem liveHandles (act : Active p types s c t env g a ft)
    (part : Split g k c.tid bg a rest fw th tw gw) (ne : k ≠ c.tid)
    (root : b.rootRet = a.rootRet) (live : u.joined = false) {v tg}
    (wf : ThreadWf p types env s g.log g.pools g.atoms v tg)
    (fac : Factor tg.threadWorld gw)
    (hm : v.completed = none → HandleMatches env s g.threads tg.toActivation ∧
      ∀ f ∈ tg.saved, HandleMatches env s g.threads f.toActivation) :
    v.completed = none →
      let s' := install (afterJoin s k child) c.tid u
      let g' := both g k bg c.tid b tw gw
      HandleMatches env s' g'.threads tg.toActivation ∧
      ∀ f ∈ tg.saved, HandleMatches env s' g'.threads f.toActivation := by
  intro active
  have body := wf.body
  unfold ThreadBodyWf at body
  rw [active] at body
  obtain ⟨_,a₀,_,_,fs,_,prod⟩ := body
  refine ⟨reviseParent act part ne root live a₀ ((component (.head _) prod).trans fac)
    (hm active).1,?_⟩
  intro d m
  have factor := (component (.tail _ (mem_map_of_mem (fun f : FrameGhost => f.frameWorld) m)) prod).trans fac
  have existsFrame : ∃ f, FrameWf p types env s.heap g.log g.pools g.atoms v f d := by
    clear factor
    generalize v.callStack = xs, tg.saved = ys at fs m
    induction xs generalizing ys with
    | nil => cases ys <;> first | exact False.elim fs | cases m
    | cons f xs ih =>
      cases ys with
      | nil => cases m
      | cons a ys =>
        cases m with
        | head => exact ⟨_,fs.1⟩
        | tail _ m => exact ih _ fs.2 m
  obtain ⟨_,fr⟩ := existsFrame
  exact reviseParent act part ne root live fr.saved factor ((hm active).2 _ m)


private theorem extendWf {l v d s'} (eq : ConcState.heap s' = s.heap)
    (wf : ThreadWf p types env s g.log g.pools g.atoms v d) (le : PackLogExt g.log l) :
    ThreadWf p types env s' l g.pools g.atoms v d := by
  refine ⟨eq.symm ▸ wf.views,wf.used,?_⟩
  have body := Frame.extendBody wf.body le
  unfold ThreadBodyWf at body ⊢
  rw [eq]; exact body

private theorem factorAt {d : ConcGhost} {j v} (sep : d.Separated)
    (hit : d.threads.find? j = some v) : Factor v.threadWorld d.globalWorld := by
  have mem := mem_map_of_mem (fun z : Nat × ThreadGhost => z.2.threadWorld)
    ((SortedMap.find?_eq_some_iff_mem ..).mp hit)
  exact (component mem sep.threads).trans ⟨_,sep.total⟩

structure Done (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState) (g : ConcGhost)
    (k : Nat) (child : ThreadState) (bg : ThreadGhost) (vs : List RawVal) : Prop where
  get : s.threads.find? k = some child
  ghost : g.threads.find? k = some bg
  id : child.tid = k
  bound : k < s.nextTid
  completed : child.completed = some vs
  unjoined : child.joined = false
  wf : ThreadWf p types env s g.log g.pools g.atoms child bg

variable {vs : List RawVal}
theorem Done.retired (done : Done p types env s g k child bg vs) :
    ThreadWf p types env s g.log g.pools g.atoms {child with joined := true} (Join.retired bg) := by
  have w := done.wf
  have body := w.body
  unfold ThreadBodyWf at body
  rw [done.completed] at body
  refine ⟨⟨w.views.release,w.views.current,w.views.acquire,?_⟩,w.used,?_⟩
  · intro l i bad
    change (Perm.empty.isReadable = true ∨ Perm.empty = .uninit) at bad
    rcases bad with bad|bad <;> cases bad
  unfold ThreadBodyWf
  dsimp only
  rw [done.completed]
  exact ⟨body.1,body.2.1,body.2.2.1,rfl⟩

theorem Split.threads (part : Split g k c.tid bg a rest fw th tw gw)
    (act : Active p types s c t env g a ft) (done : Done p types env s g k child bg vs)
    (ne : k ≠ c.tid) (root : b.rootRet = a.rootRet) (live : u.joined = false)
    (tid : u.tid = t.tid) (world : b.threadWorld = th)
    (wf : ThreadWf p types env s g.log g.pools g.atoms u b)
    (hm : u.completed = none → HandleMatches env s g.threads b.toActivation ∧
      ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    ∀ l, PackLogExt g.log l → ∀ j, (both g k bg c.tid b tw gw).ThreadAt p types env
      (install (afterJoin s k child) c.tid u) l j := by
  let d := both g k bg c.tid b tw gw
  have sep := part.sep b world
  have pa : (interim g k bg).threads.find? c.tid = some a := (revise_ne ne.symm).trans act.ghost
  intro l le j
  unfold ConcGhost.ThreadAt
  change Option.Rel _ (((s.threads.insert k {child with joined := true}).insert c.tid u).find? j)
    (d.threads.find? j)
  by_cases eq : j = c.tid
  · subst j
    have find : d.threads.find? c.tid = some b := revise_same pa
    rw [SortedMap.find?_insert_same,find]
    exact .some ⟨tid.trans act.tid,act.bound,extendWf (g := g) (s := s) rfl wf le,
      liveHandles act part ne root live wf (factorAt sep find) hm⟩
  have unchanged : d.threads.find? j = (interim g k bg).threads.find? j := revise_ne eq
  rw [SortedMap.find?_insert_ne _ _ eq,unchanged]
  by_cases e : j = k
  · subst j
    have find : (interim g k bg).threads.find? k = some (retired bg) := revise_same done.ghost
    rw [SortedMap.find?_insert_same,find]
    refine .some ⟨done.id,done.bound,extendWf (g := g) (s := s) rfl done.retired le,?_⟩
    intro impossible; cases done.completed.symm.trans impossible
  have untouched : (interim g k bg).threads.find? j = g.threads.find? j := revise_ne e
  rw [SortedMap.find?_insert_ne _ _ e,untouched]
  have prior := act.valid.threads _ (packLogExt_refl _) j
  unfold ConcGhost.ThreadAt at prior
  cases ht : s.threads.find? j <;> cases hg : g.threads.find? j <;> rw [ht,hg] at prior
  · exact .none
  · cases prior
  · cases prior
  cases prior with
  | some pair =>
    obtain ⟨id,bound,w,handles⟩ := pair
    exact .some ⟨id,bound,extendWf (g := g) (s := s) rfl w le,
      liveHandles act part ne root live w (factorAt sep (unchanged.trans (untouched.trans hg))) handles⟩


private theorem Split.commitValid (part : Split g k c.tid bg a rest fw th tw gw)
    (act : Active p types s c t env g a ft) (done : Done p types env s g k child bg vs)
    (ne : k ≠ c.tid) (root : b.rootRet = a.rootRet) (live : u.joined = false)
    (tid : u.tid = t.tid) (world : b.threadWorld = th) (next : u.nextFrameId = t.nextFrameId)
    (cur : u.curView = t.curView.join child.curView)
    (wf : ThreadWf p types env s g.log g.pools g.atoms u b)
    (hm : HandleMatches env s g.threads b.toActivation)
    (saved : ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation) :
    ConcGhost.Valid p types (install (afterJoin s k child) c.tid u) env (both g k bg c.tid b tw gw) := by
  let d := both g k bg c.tid b tw gw
  have pa : (interim g k bg).threads.find? c.tid = some a := (revise_ne ne.symm).trans act.ghost
  have hit : d.threads.find? c.tid = some b := revise_same pa
  have left : t.curView.le u.curView := by rw [cur]; exact View.left _ _
  have right : child.curView.le u.curView := by rw [cur]; exact View.right _ _
  refine ⟨act.valid.history,part.sep b world,?_,?_,
    part.threads act done ne root live tid world wf (fun _ => ⟨hm,saved⟩)⟩
  · intro key obj msg look mem matchesObj
    rcases act.valid.atomicWitness key obj msg look mem matchesObj with ⟨j,v,tg,y,hv,hb,slot,ts,rel⟩ | loan
    · left
      have parent {z} (e : th.lookup (.slot obj.loc obj.phase.off) =
          .atomic z (obj.phase.off,obj.phase.width)) (ts : msg.stamp.le u.curView)
          (rel : msg.relView.le u.curView) : ∃ j v tg y,
            (install (afterJoin s k child) c.tid u).threads.find? j = some v ∧
            d.threads.find? j = some tg ∧
            tg.threadWorld.lookup (.slot obj.loc obj.phase.off) =
              .atomic y (obj.phase.off,obj.phase.width) ∧ msg.stamp.le v.curView ∧ msg.relView.le v.curView :=
        ⟨c.tid,u,b,z,SortedMap.find?_insert_same ..,hit,by rw [world]; exact e,ts,rel⟩
      have op := part.slots obj.loc obj.phase.off
      by_cases eq : j = c.tid
      · subst j
        cases act.get.symm.trans hv
        cases act.ghost.symm.trans hb
        rw [slot,PCM.op_comm] at op
        obtain ⟨_,e⟩ := perm_op_atomic_left op
        exact parent e (View.trans ts left) (View.trans rel left)
      by_cases e : j = k
      · subst j
        cases done.get.symm.trans hv
        cases done.ghost.symm.trans hb
        rw [slot] at op
        obtain ⟨_,e⟩ := perm_op_atomic_left op
        exact parent e (View.trans ts right) (View.trans rel right)
      exact ⟨j,v,tg,y,(SortedMap.find?_insert_ne _ _ eq).trans
        ((SortedMap.find?_insert_ne _ _ e).trans hv),(revise_ne eq).trans ((revise_ne e).trans hb),slot,ts,rel⟩
    exact .inr loan
  intro l le ok
  have old := act.valid.heap l le ok
  have same : Frame.Same k 0 g.globalWorld gw := by
    intro key fixed
    apply part.same
    intro eq; subst key; exact fixed rfl
  have par : (afterJoin s k child).threads.find? c.tid = some t :=
    (SortedMap.find?_insert_ne _ _ ne.symm).trans act.get
  have fresh := (old.toFreshKeys.insert (u := {child with joined := true}) done.get rfl).insert par next
  refine Frame.same_heap (g := g) (s' := install (afterJoin s k child) c.tid u) old same ?_ rfl rfl rfl
  refine ⟨?_,?_⟩
  · intro j ge
    obtain ⟨stack,sync,handle⟩ := fresh.freshTid j ge
    have neq : j ≠ k := fun e => Nat.not_le_of_lt done.bound (e ▸ ge)
    exact ⟨fun f => (part.same (by intro h; cases h)).trans (stack f),
      (part.same (by intro h; cases h)).trans sync,
      (part.same (by intro h; cases h; exact neq rfl)).trans handle⟩
  intro j v f get ge
  exact (part.same (by intro h; cases h)).trans (fresh.freshFrame j v f get ge)

theorem Split.commit (part : Split g k c.tid bg a rest fw th tw gw)
    (act : Active p types s c t env g a ft) (done : Done p types env s g k child bg vs)
    (ne : k ≠ c.tid) (root : b.rootRet = a.rootRet) (live : u.joined = false)
    (tid : u.tid = t.tid) (world : b.threadWorld = th) (next : u.nextFrameId = t.nextFrameId)
    (cur : u.curView = t.curView.join child.curView)
    (wf : ThreadWf p types env s g.log g.pools g.atoms u b)
    (hm : HandleMatches env s g.threads b.toActivation)
    (saved : ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation)
    (run : Conc.transition p ft mmio ext limit s t c = some (afterJoin s k child,u,.join k)) :
    Sound p types mmio ext limit s c := by
  exact ⟨_,_,act.run run,act.wf.verified,act.wf.collected,act.wf.status,
    fun _ => ⟨env,_,act.idx,part.commitValid act done ne root live tid world next cur wf hm saved⟩⟩

private theorem Merge.flow {x y z : WorldPerm} (merge : Merge k x y z) {n key}
    (tr : TrackedKey n key) (empty : z.lookup key = .empty) :
    x.lookup key = .empty ∧ y.lookup key = .empty := by
  have eq := merge.other key (by intro h; subst key; cases tr)
  rw [empty] at eq
  exact ⟨SoundnessMemPack.permEmpty eq,SoundnessMemPack.permEmpty ((PCM.op_comm ..).trans eq)⟩

private theorem Merge.origin {x y z : WorldPerm} (merge : Merge k x y z) {n key}
    (atom : AtomicOrDead n key (z.lookup key)) :
    AtomicOrDead n key (x.lookup key) ∨ AtomicOrDead n key (y.lookup key) := by
  have op := merge.other key (by intro h; subst key; cases atom)
  by_cases empty : x.lookup key = .empty
  · rw [empty,Perm.op_empty_left] at op
    right; rw [Option.some.inj op]; exact atom
  left
  cases key <;> try exact False.elim atom
  case poolDead => exact empty
  case slot l off =>
    generalize z.lookup (.slot l off) = v at op atom
    cases v <;> try exact False.elim atom
    generalize x.lookup (.slot l off) = p at op empty ⊢
    cases p with
    | empty => exact False.elim (empty rfl)
    | uninit => rw [Perm.exclusive_uninit _ _ op] at op; cases op
    | share => obtain ⟨_,bad⟩ := perm_op_share_left op; cases bad
    | atomic => exact atom
    | imm => cases perm_op_imm_left op

private theorem Split.commitGhostExact (part : Split g k c.tid bg a rest fw th tw gw)
    (act : Active p types s c t env g a ft) (done : Done p types env s g k child bg vs)
    (merge : Merge k bg.threadWorld a.threadWorld th)
    (clear : ∀ m, bg.threadWorld.lookup (.threadHandle m) = .empty) (active : u.completed = none)
    (ne : k ≠ c.tid) (root : b.rootRet = a.rootRet) (live : u.joined = false)
    (tid : u.tid = t.tid) (world : b.threadWorld = th) (next : u.nextFrameId = t.nextFrameId)
    (cur : u.curView = t.curView.join child.curView)
    (wf : ThreadWf p types env s g.log g.pools g.atoms u b)
    (hm : HandleMatches env s g.threads b.toActivation)
    (saved : ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation)
    (run : Conc.transition p ft mmio ext limit s t c = some (afterJoin s k child,u,.join k)) :
    Committed p types mmio ext limit s env g c u b := by
  let d := both g k bg c.tid b tw gw
  have pa : (interim g k bg).threads.find? c.tid = some a := (revise_ne ne.symm).trans act.ghost
  have hit : d.threads.find? c.tid = some b := revise_same pa
  have kept (m : Nat) (diff : m ≠ k) :
      b.threadWorld.lookup (.threadHandle m) = a.threadWorld.lookup (.threadHandle m) := by
    have eq := merge.other (.threadHandle m) (by intro e; cases e; exact diff rfl)
    rw [clear,Perm.op_empty_left] at eq
    rw [world]; exact (Option.some.inj eq).symm
  have spent : b.threadWorld.lookup (.threadHandle k) = .empty := by rw [world]; exact merge.spent
  refine ⟨_,_,d,act.run run,⟨act.wf.status,
    fun _ => part.commitValid act done ne root live tid world next cur wf hm saved,rfl,?_,
    fun empty => (part.same (key := .effect .exit 0) (by intro h; cases h)).trans empty,?_,?_,
    controlAccess (.inr (.inr ⟨k,rfl⟩)),
    ⟨Nat.le_refl _,Nat.le_refl _,packLogExt_refl _,
      (act.valid.heap _ (packLogExt_refl _) act.valid.history).consistent.ordered,.inl ⟨rfl,rfl⟩⟩⟩,rfl,rfl,rfl,rfl,SortedMap.find?_insert_same ..,hit,?others⟩
  case others =>
    intro j diff
    by_cases eq : j = k
    · subst j
      exact .inr ⟨{child with joined := true},(SortedMap.find?_insert_ne _ _ ne).trans
        (SortedMap.find?_insert_same ..),(fun e => by cases done.completed.symm.trans e),rfl⟩
    exact .inl ⟨(SortedMap.find?_insert_ne _ _ diff).trans (SortedMap.find?_insert_ne _ _ eq),
      (revise_ne diff).trans (revise_ne eq)⟩
  · intro j diff _ nj
    have nk : j ≠ k := fun e => nj (e ▸ rfl)
    exact ⟨(revise_ne diff).trans (revise_ne nk),
      .inl ((SortedMap.find?_insert_ne _ _ diff).trans (SortedMap.find?_insert_ne _ _ nk))⟩
  · refine ⟨fun _ e => (nomatch e),?_,?_,?_⟩
    · intro j eq
      cases eq
      refine ⟨child,bg,retired bg,b,done.get,?_,done.ghost,
        (SortedMap.find?_insert_ne _ _ ne).trans (SortedMap.find?_insert_same ..),
        (revise_ne ne).trans (revise_same done.ghost),rfl,clear,hit,spent,?_⟩
      · rw [done.completed]; intro h; cases h
      intro a' get
      cases act.ghost.symm.trans get
      exact ⟨merge.held,kept⟩
    · intro m a' _ nj get held _
      cases act.ghost.symm.trans get
      exact ⟨u,b,SortedMap.find?_insert_same ..,hit,active,
        (kept m (fun e => nj (e ▸ rfl))).trans held⟩
    intro _ m b' get held
    cases hit.symm.trans get
    have diff : m ≠ k := by intro e; subst m; exact held spent
    exact ⟨a,act.ghost,fun e => held ((kept m diff).trans e)⟩
  refine ⟨fun l o _ e => (part.same (key := .slot l o) (by intro h; cases h)).trans e,
    fun pid e nz => (nz ((part.same (key := .poolDead pid) (by intro h; cases h)).trans e)).elim,?_,?_,
    fun _ pe w _ _ get mem atom => .inl ⟨pe,w,get,mem,atom⟩,?_,
    fun _ pe w _ get live mem _ nz _ => .inl ⟨pe,get,live,w,mem,nz⟩,
    fun _ pe w _ get dead mem _ nz _ => .inl ⟨pe,get,dead,w,mem,nz⟩,?_⟩
  · intro key tracked old
    have eq := part.same (key := key) (by intro h; subst key; cases tracked)
    exact old.imp (eq.trans ·) (eq.trans ·)
  · intro j tg key _ get atom
    by_cases actor : j = c.tid
    · subst j
      cases hit.symm.trans get
      rw [world] at atom
      rcases merge.origin atom with fromChild | fromParent
      · exact .inr (.inl ⟨rfl,a,act.ghost,.inr (.inr (.inl ⟨k,bg,rfl,done.ghost,fromChild⟩))⟩)
      exact .inl ⟨a,act.ghost,fromParent⟩
    by_cases joined : j = k
    · subst j
      have retiredHit : d.threads.find? k = some (retired bg) :=
        (revise_ne ne).trans (revise_same done.ghost)
      cases retiredHit.symm.trans get
      change AtomicOrDead _ key .empty at atom
      cases key <;> first | exact False.elim (atom rfl) | cases atom
    have other : d.threads.find? j = g.threads.find? j :=
      (revise_ne actor).trans (revise_ne joined)
    exact .inl ⟨tg,other.symm.trans get,atom⟩
  · intro a' key get tr nz _
    cases act.ghost.symm.trans get
    refine .inl ⟨b,hit,?_⟩
    rw [world]; exact fun e => nz (merge.flow tr e).2
  intro j cg key eq get tr nz _
  cases eq
  cases done.ghost.symm.trans get
  refine ⟨b,hit,?_⟩
  rw [world]; exact fun e => nz (merge.flow tr e).1

private theorem Split.commitGhost (part : Split g k c.tid bg a rest fw th tw gw)
    (act : Active p types s c t env g a ft) (done : Done p types env s g k child bg vs)
    (merge : Merge k bg.threadWorld a.threadWorld th)
    (clear : ∀ m, bg.threadWorld.lookup (.threadHandle m) = .empty) (active : u.completed = none)
    (ne : k ≠ c.tid) (root : b.rootRet = a.rootRet) (live : u.joined = false)
    (tid : u.tid = t.tid) (world : b.threadWorld = th) (next : u.nextFrameId = t.nextFrameId)
    (cur : u.curView = t.curView.join child.curView)
    (wf : ThreadWf p types env s g.log g.pools g.atoms u b)
    (hm : HandleMatches env s g.threads b.toActivation)
    (saved : ∀ f ∈ b.saved, HandleMatches env s g.threads f.toActivation)
    (run : Conc.transition p ft mmio ext limit s t c = some (afterJoin s k child,u,.join k)) :
    Witness p types mmio ext limit s env g c :=
  (Split.commitGhostExact part act done merge clear active ne root live tid world next cur wf hm saved run).forget


variable {ds es : List Nat} {sig : FuncSig} {σ : CallSubst} {fresh : NomQuant}
  {next : Expr} {r cap : Nat} {fn v : Nat}

theorem identify (act : Active p types s c t env g a ft)
    (expr : t.expr = .threadJoin r cap ds es fresh next)
    (take : a.ctx.take cap = some (.threadHandle v fn σ,x))
    (ty : x.isV r (.threadId v) = true) (ch : Verify.child env fn = some sig) :
    ∃ k child bg vs, Done p types env s g k child bg vs ∧ k ≠ c.tid ∧
      t.nat r = some k ∧ a.inst.evalNom .handle v = some k ∧
      bg.rootRet.vals = sig.retVals ∧ bg.rootRet.caps = sig.retCaps ∧
      bg.rootRet.ex = sig.quant.existsQuant ∧ bg.rootRet.stripSync = true ∧
      InstAgreesSubst a.inst σ sig.quant bg.rootRet.inst := by
  obtain ⟨_,_,sel,_,_,_,sched⟩ := act.choice
  cases act.get.symm.trans sel
  rw [expr] at sched
  obtain ⟨k,child,vs,rd,ne,find,done,live⟩ := sched
  have id : a.inst.evalNom .handle v = some k := by
    have get : x.val r = some (.threadId v) := of_decide_eq_true ty
    rw [Ctx.val,Ctx.take_preserves_vs take] at get
    obtain ⟨z,reg,sat,_⟩ := act.act.regsSat r (.threadId v) get
    cases z with
    | word n =>
      rw [ThreadState.nat,ThreadState.word,reg] at rd
      cases rd; exact sat.1
    | _ => cases sat
  obtain ⟨_,_,bg,_,ev,_,ghost,_,ch',post⟩ := act.handles _ _ _ _ (Ctx.take_inv take).1
  cases id.symm.trans ev
  cases ch.symm.trans ch'
  have wf := act.valid.threads _ (packLogExt_refl _) k
  unfold ConcGhost.ThreadAt at wf
  rw [find,ghost] at wf
  cases wf with
  | some pair =>
    exact ⟨k,child,bg,vs,⟨find,ghost,pair.1,pair.2.1,done,live,pair.2.2.1⟩,
      (act.tid ▸ ne : k ≠ c.tid),rd,id,post⟩

theorem relabel {i : Inst} {cur : View} {ts : List V}
    (vals : ListMatches (fun ty z => SoundnessMemPack.GoodVal p g s.heap i cur cur ty z) ts vs)
    (len : ds.length = ts.length) (acq : View) :
    RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur i ts vs
      (ds.map fun r => cur.join ((RegDep.empty : RegDep acq).get r)) := by
  induction ts generalizing ds vs with
  | nil => cases ds <;> cases vs <;> first | exact vals | cases len
  | cons ty ts ih =>
    cases ds with
    | nil => cases len
    | cons d ds =>
      cases vs with
      | nil => cases vals
      | cons z zs =>
        have eq : cur.join ((RegDep.empty : RegDep acq).get d) = cur := View.join_empty cur
        rw [List.map_cons]; rw [eq]
        exact ⟨vals.1.1,vals.1.2,ih vals.2 (Nat.succ.inj len)⟩

theorem returned_clear {acq} (dep : RegDep acq) (ds) :
    returned .empty dep ds ds = Output.clear dep ds := by
  induction ds generalizing dep with
  | nil => rfl
  | cons d ds ih => exact ih (dep.erase d)

theorem received (act : Active p types s c t env g a ft)
    (done : Done p types env s g k child bg vs)
    (send : ∀ c ∈ sig.retCaps, c.isSend p.schema p.packs = true)
    (filter : sig.retCaps.filter (fun c => !decide (c = .effect .sync)) = sig.retCaps)
    (vals : bg.rootRet.vals = sig.retVals) (caps : bg.rootRet.caps = sig.retCaps)
    (ex : bg.rootRet.ex = sig.quant.existsQuant) (strip : bg.rootRet.stripSync = true)
    (len : ds.length = sig.retVals.length) :
    let u := t.advance child.curView
    ∃ i, InstExt bg.rootRet.inst sig.quant.existsQuant i ∧
      RetSpec.ValMatches p s.heap g.log g.pools g.atoms u.curView i sig.retVals vs
        (ds.map fun r => u.curView.join ((RegDep.empty : RegDep u.acqView).get r)) ∧
      Caps p g s.heap t.tid t.frameId u.curView i sig.retCaps bg.threadWorld (some (ChildAt env s g)) := by
  have body := done.wf.body
  unfold ThreadBodyWf at body
  rw [done.completed,done.unjoined] at body
  dsimp only at body
  obtain ⟨_,_,_,eq,sat⟩ := body
  let u := t.advance child.curView
  have later : child.curView.le u.curView := View.right _ _
  have post := sat.mono (h' := s.heap) (log' := g.log) (pools' := g.pools) (atoms' := g.atoms)
    later (fun _ _ _ _ a b => ⟨a,b⟩) (fun _ _ => id) (fun _ _ _ _ => id)
  obtain ⟨i,ext,vsat,res,lk,_⟩ := post
  have resources : bg.rootRet.resources = sig.retCaps := by rw [RetSpec.resources,strip,caps]; exact filter
  rw [vals] at vsat
  rw [resources] at res lk
  rw [ex] at ext
  have old : Caps p g s.heap child.tid child.frameId u.curView i sig.retCaps bg.threadWorld
      (some (ChildAt env s g)) := by
    rw [eq]
    refine ⟨res,lk,?_⟩
    intro c m; have can := send c m
    cases c <;> first | trivial | cases can
  exact ⟨i,ext,relabel (s := s) (g := g) vsat len _,
    old.moveTo act.idx act.wf.verified (fun _ m _ => denoteFlatCap_send_indep (send _ m))⟩


def joined (t child : ThreadState) (ds : List Nat) (vs : List RawVal) (next : Expr) :=
  let v := t.advance child.curView
  {v with regs := writes v.regs ds vs,deps := Output.clear v.deps ds,expr := next}

theorem run (act : Active p types s c t env g a ft)
    (expr : t.expr = .threadJoin r cap ds es fresh next)
    (done : Done p types env s g k child bg vs) (ne : k ≠ c.tid)
    (rd : t.nat r = some k) (len : ds.length = vs.length) :
    Conc.transition p ft mmio ext limit s t c =
      some (afterJoin s k child,joined t child ds vs next,.join k) := by
  have neq : (k != t.tid) = true := by
    change (!(k == t.tid)) = true
    rw [act.tid, Bool.eq_false_iff.mpr (show (k == c.tid) ≠ true from fun e => ne (Nat.beq_eq.mp e))]
    rfl
  rw [Conc.transition,expr]
  dsimp only
  rw [rd]
  dsimp only [Bind.bind,Option.bind]
  rw [done.get]
  dsimp only
  rw [done.unjoined,neq,done.completed]
  dsimp only [guard,Bool.not_false,Bool.true_and]
  rw [Output.bindVals _ len]
  unfold afterJoin install; rw [done.completed]; rfl

theorem views (act : Active p types s c t env g a ft)
    (done : Done p types env s g k child bg vs) (part : Split g k c.tid bg a rest fw th tw gw) :
    ViewWf s.heap (joined t child ds vs next) th := by
  have ok := (act.valid.heap _ (packLogExt_refl _) act.valid.history).consistent
  have old := act.thread.views
  have ch := done.wf.views
  have later := (SoundnessEffect.advance ok old (View.trans ch.current ch.acquire)).1
  refine ⟨later.release,later.current,later.acquire,?_⟩
  intro l o rd
  rcases perm_op_slot_source (part.slots l o) rd with h|h
  · exact ch.readable.mono ok (View.right t.curView _) l o h
  exact later.readable l o h

theorem consume (act : Active p types s c t env g a ft)
    (take : a.ctx.take cap = some (.threadHandle v fn σ,x))
    (nom : a.inst.evalNom .handle v = some k) :
    ∃ rest, PCM.op (.threadHandlePerm k) rest = some a.frameWorld ∧
      ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
        t.curView t.effView t.hwStack {a.toActivation with ctx := x,frameWorld := rest} ∧
      HandleMatches env s g.threads {a.toActivation with ctx := x,frameWorld := rest} ∧
      ControlMatches env a.func ft x a.inst t.joins t.joinLoops t.loopTarget := by
  have con : a.ctx.consume [cap] [.threadHandle v fn σ] = some x := by
    change (a.ctx.useC cap (.threadHandle v fn σ) >>= fun y => some y) = _
    rw [Ctx.useC_iff.mpr take]; rfl
  obtain ⟨spent,rest,caps,op,more⟩ := suspend act con (by intro c m; cases m with
    | head => rfl
    | tail _ m => cases m)
  cases caps.resources with
  | cons hd tl join =>
    cases tl
    cases hd with
    | flat den _ _ _ =>
      rw [denoteFlatCap,nom] at den
      cases den
      cases (PCM.op_unit_right _).symm.trans join
      exact ⟨rest,op,more⟩

end Join

open Join in
private theorem threadJoinGhost (act : Active p types s c t env g a ft) {r cap ds es fresh next}
    (expr : t.expr = .threadJoin r cap ds es fresh next) : Witness p types mmio ext limit s env g c := by
  have tr := act.trace
  rw [expr] at tr
  obtain ⟨v,fn,σ,x,sig,y,take,ty,ch,outs,agree,trace⟩ := tr.threadJoin_inv
  obtain ⟨k,child,bg,vs,done,ne,rd,nom,vals,caps,ex,strip,ag⟩ := identify act expr take ty ch
  obtain ⟨rest,op,prior,hm,ctrl⟩ := consume act take nom
  obtain ⟨fw,th,tw,gw,part,merge⟩ := partitionGhost act ne done.ghost op
  obtain ⟨valid,send,filter⟩ := childInfo act ch
  have cl : x.names.closedCallSubst σ = true := by
    have old := (Bool.and_eq_true_iff.mp (act.act.capsClosed _ _ (Ctx.take_inv take).1)).2
    obtain ⟨_,_,eq⟩ := option_bind_some take
    cases eq; exact old
  obtain ⟨w,cs,ren,fr,sub,layout⟩ := Output.describe prior.context valid cl ag outs
  have len := layout.length
  rw [List.length_map] at len
  obtain ⟨i,extn,vsat,res⟩ := received act done send filter vals caps ex strip len
  obtain ⟨cl',ag',total⟩ := limitShares cl ag
  obtain ⟨stable,values,resources⟩ := Output.unpack valid cl' ag' total fr ren
    (restrictCaps valid send sub) extn vsat res
  change RetSpec.ValMatches _ _ _ _ _ _ _
    (sig.retVals.map (restrict (combine σ w) sig.quant.forallShares).substVal) _ _ at values
  rw [restrictVals] at values
  let d := t.advance child.curView
  have old := Transfer.advance (s := s) (g := g) (eff := t.deps.get)
    (View.left t.curView child.curView) prior
  obtain ⟨length,active,control,step,handles⟩ := Output.assemble (rs := ds) d.deps .empty old hm act.idx
    layout agree act.ty ctrl stable values resources part.frame
  rw [returned_clear] at active
  let u := joined t child ds vs next
  let b := {a with ctx := y,inst := Output.put a.inst i sig.quant.existsQuant fresh,frameWorld := fw,threadWorld := th}
  obtain ⟨_,run⟩ := act.check
  rw [expr,verifyExpr,take] at run
  obtain ⟨_,e,run⟩ := option_bind_some run
  cases e
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,ch',run⟩ := option_bind_some run
  cases ch.symm.trans ch'
  obtain ⟨_,outs',run⟩ := option_bind_some run
  cases outs.symm.trans outs'
  refine part.commitGhost (b := b) (u := u) act done merge (sendClear act res.resources send)
    act.live ne rfl act.unjoined rfl rfl rfl rfl
    ⟨views act done part,act.thread.used,?_⟩ handles act.saved (Join.run act expr done ne rd length)
  unfold ThreadBodyWf
  rw [show u.completed = none from act.live]
  have ok := (act.valid.heap _ (packLogExt_refl _) act.valid.history).consistent
  refine ⟨act.unjoined,active,⟨ft,act.ty,trace,_,run⟩,?_,
    Transfer.forwardFrames (t := t) (g := g) (s := s) ok rfl (View.left _ _) (View.left _ _) act.frames,
    StackRetWf.mono act.ret ctrl step act.act.realizes,part.prod⟩
  intro ft' get; cases act.ty.symm.trans get; exact control


namespace Join
open Transfer Output
variable {k cap v fn : Nat} {child : ThreadState} {bg : ThreadGhost} {rest : WorldPerm}
  {ds : List Nat} {sig : FuncSig} {σ : CallSubst} {vs : List RawVal}

section
open Prov
variable {bm : Placement.ByteMap} {msgs : Placement.MsgMap}

private theorem advanceTags {eff : Nat → View} {cur v tid frame regs a} (le : View.le cur v)
    (tags : ActivationProv p s g bm tid frame cur (fun r => cur.join (eff r)) regs a) :
    ActivationProv p s g bm tid frame v (fun r => v.join (eff r)) regs a :=
  ⟨tags.1.mono_view le (fun _ _ _ l h => h.mono_view l),
    fun _ _ _ hv get => ValProv.mono_view (tags.2 _ _ _ hv get) le (View.join_mono le (View.refl _))⟩

private theorem forwardTags {fs gs tid cur v} (le : View.le cur v)
    (tags : ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s g bm tid fr.frameId cur (fun r => cur.join (fr.savedDeps.get r))
        fr.regs a.toActivation) fs gs) :
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s g bm tid fr.frameId v (fun r => v.join (fr.savedDeps.get r))
        fr.regs a.toActivation) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact tags
  | cons fr fs ih =>
    cases gs with
    | nil => cases tags
    | cons => exact ⟨advanceTags (eff := fr.savedDeps.get) le tags.1,ih tags.2⟩

private theorem consumeHandle (act : Active p types s c t env g a ft)
    (inv : ProvInv p types env s g bm msgs)
    (take : a.ctx.take cap = some (.threadHandle v fn σ,x))
    (nom : a.inst.evalNom .handle v = some k)
    (op : PCM.op (.threadHandlePerm k) rest = some a.frameWorld) :
    ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs
      {a.toActivation with ctx := x,frameWorld := rest} := by
  have con : a.ctx.consume [cap] [.threadHandle v fn σ] = some x := by
    change (a.ctx.useC cap (.threadHandle v fn σ) >>= fun y => some y) = _
    rw [Ctx.useC_iff.mpr take]; rfl
  obtain ⟨caps,vals⟩ := (activeTags act inv).1.1
  obtain ⟨_,w,left,right,join⟩ := consumeTags con caps
  cases left with
  | cons hd tl pair =>
    cases tl
    cases hd with
    | other den _ _ _ =>
      rw [denoteFlatCap,nom] at den
      cases den
      cases (PCM.op_unit_right _).symm.trans pair
      have eq : w = rest := by
        apply SortedFinMap.ext
        intro key
        apply WorldPerm.lookup_cancel_of_isCancel _ ((PCM.op_comm ..).trans join) ((PCM.op_comm ..).trans op)
        unfold WorldPerm.threadHandlePerm
        by_cases e : key = .threadHandle k
        · rw [e,SortedFinMap.lookup_singleton_eq]; trivial
        rw [SortedFinMap.lookup_singleton_ne e]; trivial
      subst w
      refine ⟨right,?_⟩
      intro r ty z hv
      change x.val r = some ty at hv
      rw [Ctx.val,Ctx.take_preserves_vs take] at hv
      exact vals _ _ _ hv

private theorem relabelTags {i : Inst} {cur new : View} {ts : List V}
    (vals : ListMatches (fun ty z => SoundnessMemPack.GoodVal p g s.heap i cur cur ty z) ts vs)
    (tags : ListMatches (ValProv p s g bm i cur cur) ts vs)
    (len : ds.length = ts.length) (le : cur.le new) (acq : View) :
    let effs := ds.map fun r => new.join ((RegDep.empty : RegDep acq).get r)
    RetSpec.ValMatches p s.heap g.log g.pools g.atoms new i ts vs effs ∧
    Tagged p s g bm new i ts vs effs := by
  induction ts generalizing ds vs with
  | nil => cases ds <;> cases vs <;> solve | exact ⟨trivial,trivial⟩ | cases vals | cases len
  | cons ty ts ih =>
    cases ds with
    | nil => cases len
    | cons d ds =>
      cases vs with
      | nil => cases vals
      | cons z zs =>
        have eq : new.join ((RegDep.empty : RegDep acq).get d) = new := View.join_empty new
        dsimp only [List.map]
        rw [eq]
        obtain ⟨ok,tail⟩ := ih vals.2 tags.2 (Nat.succ.inj len)
        exact ⟨⟨vals.1.1,vals.1.2.mono le le,ok⟩,ValProv.mono_view tags.1 le le,tail⟩

private theorem receivedTags (inv : ProvInv p types env s g bm msgs) (act : Active p types s c t env g a ft)
    (done : Done p types env s g k child bg vs)
    (send : ∀ c ∈ sig.retCaps, c.isSend p.schema p.packs = true)
    (filter : sig.retCaps.filter (fun c => !decide (c = .effect .sync)) = sig.retCaps)
    (vals : bg.rootRet.vals = sig.retVals) (caps : bg.rootRet.caps = sig.retCaps)
    (ex : bg.rootRet.ex = sig.quant.existsQuant) (strip : bg.rootRet.stripSync = true)
    (len : ds.length = sig.retVals.length) :
    let u := t.advance child.curView
    InstExt bg.rootRet.inst sig.quant.existsQuant bg.inst ∧
      RetSpec.ValMatches p s.heap g.log g.pools g.atoms u.curView bg.inst sig.retVals vs
        (ds.map fun r => u.curView.join ((RegDep.empty : RegDep u.acqView).get r)) ∧
      Caps p g s.heap t.tid t.frameId u.curView bg.inst sig.retCaps bg.threadWorld (some (ChildAt env s g)) ∧
      Tagged p s g bm u.curView bg.inst sig.retVals vs
        (ds.map fun r => u.curView.join ((RegDep.empty : RegDep u.acqView).get r)) ∧
      TagCapListLive p s g bm t.tid t.frameId u.curView bg.inst sig.retCaps bg.threadWorld := by
  obtain ⟨⟨ext,vsat,_,lk,_⟩,tags,vt⟩ :=
    inv.completed _ _ _ _ done.ghost done.get done.completed done.unjoined
  let u := t.advance child.curView
  have later : child.curView.le u.curView := View.right _ _
  have resources : bg.rootRet.resources = sig.retCaps := by rw [RetSpec.resources,strip,caps]; exact filter
  rw [vals] at vsat vt
  rw [resources] at tags lk
  rw [ex] at ext
  obtain ⟨ok,values⟩ := relabelTags (g := g) vsat vt len later u.acqView
  have moved := moveTags (tid' := t.tid) (frame' := t.frameId) act.idx act.wf.verified
    (fun _ m _ => denoteFlatCap_send_indep (send _ m))
    (tags.mono_view later (fun _ _ _ l h => h.mono_view l))
  refine ⟨ext,ok,⟨moved.toCapListVis,fun _ m => (lk _ m).mono later,?_⟩,values,moved⟩
  intro c m
  have can := send c m
  cases c <;> first | trivial | cases can

end

end Join

open Join in
private theorem threadJoinProv {m z} (inv : Prov.ProvInv p types env s g m z) (act : Active p types s c t env g a ft) {r cap ds es fresh next}
    (expr : t.expr = .threadJoin r cap ds es fresh next) : Result p types mmio ext limit s env g c m z := by
  have tr := act.trace
  rw [expr] at tr
  obtain ⟨v,fn,σ,x,sig,y,take,ty,ch,outs,agree,trace⟩ := tr.threadJoin_inv
  obtain ⟨k,child,bg,vs,done,ne,rd,nom,vals,caps,ex,strip,ag⟩ := identify act expr take ty ch
  obtain ⟨rest,op,prior,hm,ctrl⟩ := consume act take nom
  obtain ⟨fw,th,tw,gw,part,merge⟩ := partitionGhost act ne done.ghost op
  obtain ⟨valid,send,filter⟩ := childInfo act ch
  have cl : x.names.closedCallSubst σ = true := by
    have old := (Bool.and_eq_true_iff.mp (act.act.capsClosed _ _ (Ctx.take_inv take).1)).2
    obtain ⟨_,_,eq⟩ := option_bind_some take
    cases eq; exact old
  obtain ⟨w,cs,ren,fr,sub,layout⟩ := Output.describe prior.context valid cl ag outs
  have len := layout.length
  rw [List.length_map] at len
  obtain ⟨extn,vsat,res,vt,ct⟩ := receivedTags inv act done send filter vals caps ex strip len
  obtain ⟨cl',ag',total⟩ := limitShares cl ag
  obtain ⟨stable,values,resources⟩ := Output.unpack valid cl' ag' total fr ren
    (restrictCaps valid send sub) extn vsat res
  change RetSpec.ValMatches _ _ _ _ _ _ _
    (sig.retVals.map (restrict (combine σ w) sig.quant.forallShares).substVal) _ _ at values
  rw [restrictVals] at values
  obtain ⟨vTags,cTags⟩ := Output.unpackTags valid cl' ag' total fr ren
    (restrictCaps valid send sub) extn vt ct
  change Transfer.Tagged _ _ _ _ _ _
    (sig.retVals.map (restrict (combine σ w) sig.quant.forallShares).substVal) _ _ at vTags
  rw [restrictVals] at vTags
  let d := t.advance child.curView
  have old := Transfer.advance (s := s) (g := g) (eff := t.deps.get)
    (View.left t.curView child.curView) prior
  obtain ⟨length,active,control,step,handles⟩ := Output.assemble (rs := ds) d.deps .empty old hm act.idx
    layout agree act.ty ctrl stable values resources part.frame
  have saved := advanceTags (eff := t.deps.get) (View.left t.curView child.curView)
    (consumeHandle act inv take nom op)
  have av := Output.assembleTags (rs := ds) d.deps .empty old saved layout stable values vTags cTags part.frame
  rw [returned_clear] at active av
  let u := joined t child ds vs next
  let b := {a with ctx := y,inst := Output.put a.inst bg.inst sig.quant.existsQuant fresh,frameWorld := fw,threadWorld := th}
  obtain ⟨_,run⟩ := act.check
  rw [expr,verifyExpr,take] at run
  obtain ⟨_,e,run⟩ := option_bind_some run
  cases e
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,ch',run⟩ := option_bind_some run
  cases ch.symm.trans ch'
  obtain ⟨_,outs',run⟩ := option_bind_some run
  cases outs.symm.trans outs'
  refine (part.commitGhostExact (b := b) (u := u) act done merge (sendClear act res.resources send)
    act.live ne rfl act.unjoined rfl rfl rfl rfl
    ⟨views act done part,act.thread.used,?body⟩ handles act.saved (Join.run act expr done ne rd length)).lift act inv ?tags
  case tags =>
    rw [← act.tid]
    obtain ⟨⟨_,frames⟩,ret⟩ := activeTags act inv
    exact ⟨fun _ => ⟨⟨av,forwardTags (View.left _ _) frames⟩,ret.mono ctrl step act.act.realizes⟩,
      fun _ e => by cases act.live.symm.trans e⟩
  unfold ThreadBodyWf
  rw [show u.completed = none from act.live]
  have ok := (act.valid.heap _ (packLogExt_refl _) act.valid.history).consistent
  refine ⟨act.unjoined,active,⟨ft,act.ty,trace,_,run⟩,?_,
    Transfer.forwardFrames (t := t) (g := g) (s := s) ok rfl (View.left _ _) (View.left _ _) act.frames,
    StackRetWf.mono act.ret ctrl step act.act.realizes,part.prod⟩
  intro ft' get; cases act.ty.symm.trans get; exact control

theorem threadJoin_sound (act : Active p types s c t env g a ft) {r cap ds es fresh next}
    (expr : t.expr = .threadJoin r cap ds es fresh next) : Sound p types mmio ext limit s c :=
  Witness.sound act (threadJoinGhost act expr)


namespace Complete
open Transfer SoundnessMemPack
variable {m : SortedMap Nat PosDyadic} {j : Inst} {h : ViewHeap} {cur eff : View}
  {tid frame : Nat} {cs : List C} {world : WorldPerm} {H : Option (Nat → FuncId → Inst → Prop)}

abbrev update (i : Inst) (m : SortedMap Nat PosDyadic) := {i with shares := m}
def Keeps (i : Inst) (m : SortedMap Nat PosDyadic) :=
  ∀ n d, i.shares.find? n = some d → m.find? n = some d

variable (keep : Keeps i m)
include keep

theorem share {e d} (ok : i.evalShare e = some d) : (update i m).evalShare e = some d := by
  have full := Shares.present ok
  have more : Shares.All (Shares.Present (update i m)) e.terms := by
    intro a ma; obtain ⟨v,hv⟩ := full _ ma; exact ⟨v,keep _ _ hv⟩
  rw [Shares.eval more,← ok,Shares.eval full]
  apply ShareExpr.eval_congr
  intro v hv
  have hit := keep _ _ (Shares.binding full hv)
  unfold Shares.envOf
  rw [show (update i m).shares.find? v = _ from hit]
  rfl

theorem read {r d} (ok : i.readMode r = some d) : (update i m).readMode r = some d := by
  cases r with
  | imm => exact ok
  | share q =>
    rw [Inst.readMode] at ok ⊢
    cases hit : i.evalShare q <;> rw [hit] at ok <;> cases ok
    rw [share keep hit]; rfl

theorem flat {r d} (ok : i.flatMode r = some d) : (update i m).flatMode r = some d := by
  cases r <;> first | exact ok | exact read keep ok

theorem den {c} (ok : denoteFlatCap p.wordWidth i tid frame c = some world) :
    denoteFlatCap p.wordWidth (update i m) tid frame c = some world := by
  cases c <;> try exact ok
  case effect e => cases e <;> exact ok
  case «opaque» =>
    obtain ⟨_,v,ok⟩ := option_bind_some ok
    rw [denoteFlatCap,share keep v]; exact ok
  case poolCap =>
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    obtain ⟨_,v,ok⟩ := option_bind_some ok
    rw [denoteFlatCap,read keep v,show (update i m).poolId _ = _ from get]; exact ok
  case atomic =>
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    obtain ⟨_,guarded,ok⟩ := option_bind_some ok
    obtain ⟨_,v,ok⟩ := option_bind_some ok
    rw [denoteFlatCap,share keep v,show (update i m).byteRange _ _ _ = _ from get]
    dsimp only [Bind.bind,Option.bind]; rw [guarded]; exact ok
  case reclaim =>
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    obtain ⟨_,pid,ok⟩ := option_bind_some ok
    rw [denoteFlatCap,show (update i m).byteRange _ _ _ = _ from get,
      show (update i m).poolId _ = _ from pid]
    dsimp only [Bind.bind,Option.bind]
    split at ok
    · rename_i eq; rw [ite_eq_left eq]; exact ok
    rename_i ne; rw [ite_eq_right ne]
    obtain ⟨_,v,ok⟩ := option_bind_some ok
    rw [flat keep v]; exact ok
  case tagTok =>
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    obtain ⟨_,gd,ok⟩ := option_bind_some ok
    rw [denoteFlatCap,show (update i m).byteRange _ _ _ = _ from get]
    dsimp only [Bind.bind,Option.bind]; rw [gd]; dsimp only
    split at ok
    · rename_i eq; rw [ite_eq_left eq]; exact ok
    rename_i ne; rw [ite_eq_right ne]
    obtain ⟨_,v,ok⟩ := option_bind_some ok
    rw [flat keep v]; exact ok
  case' mem ty _ _ _ mode => cases ty <;> cases mode <;> try exact ok
  all_goals
    rw [denoteFlatCap] at ok ⊢
    obtain ⟨_,get,ok⟩ := option_bind_some ok
    rw [show (update i m).byteRange _ _ _ = _ from get]
    change ByteRange.flatWorld _ _ _ = _ at ok
    unfold ByteRange.flatWorld at ok
    dsimp only [Bind.bind,Option.bind,ByteRange.flatWorld]
    split at ok
    · rename_i eq; rw [ite_eq_left eq]; exact ok
    rename_i ne; rw [ite_eq_right ne]
    generalize eq : i.flatMode _ = mode at ok
    cases mode <;> cases ok
    rw [flat keep eq]; rfl
  all_goals intros _ _ _ _ h; cases h

theorem cap {c} (sat : Transfer.Resource p g h tid frame cur i c world) :
    Transfer.Resource p g h tid frame cur (update i m) c world := by
  cases sat with
  | flat d f l ok =>
    refine .flat (den keep d) ?_ ?_ ok
    · cases c <;> try exact f
    cases c <;> exact l
  | copy sp cp rd els =>
    refine .copy sp cp ?_ els
    unfold ByteRange.readWorld at rd ⊢
    split at rd
    · rename_i eq; rw [ite_eq_left eq]; exact rd
    rename_i ne; rw [ite_eq_right ne]
    generalize eq : i.readMode _ = v at rd
    cases v <;> cases rd
    rw [read keep eq]; rfl
  | own sp lin els op => exact .own sp lin els op
  | reclaimCopy d pid pe mode sp cp els seen apart =>
    exact .reclaimCopy (den keep d) pid pe mode sp cp els seen apart
  | reclaimOwn d pid pe mode sp lin els seen vis =>
    exact .reclaimOwn (den keep d) pid pe mode sp lin els seen vis
  | packCap ref sat lin caps own => exact .packCap ref sat lin caps own

theorem caps (sat : Caps p g h tid frame cur i cs world H) :
    Caps p g h tid frame cur (update i m) cs world H := by
  have res : Resources p g h tid frame cur (update i m) cs world := by
    have old := sat.resources
    clear sat
    induction cs generalizing world with
    | nil => cases old; exact .nil
    | cons c cs ih =>
      cases old with
      | cons hd tl op => exact .cons (cap keep hd) (ih tl) op
  refine ⟨res,Caps.link res,?_⟩
  intro c mem
  have hs := sat.handles _ mem
  cases H <;> try trivial
  cases c <;> try trivial
  obtain ⟨tid,f,ci,ev,get,ag,hh⟩ := hs
  refine ⟨tid,f,ci,ev,get,⟨ag.realizes,ag.noms,ag.pos,?_⟩,hh⟩
  intro n mem
  obtain ⟨v,hit⟩ := ag.realizes.2.2 n mem
  obtain ⟨e,look,eq⟩ := ag.shares n mem
  exact ⟨e,look,(share keep (eq.trans hit)).trans hit.symm⟩

omit keep in
theorem value {Γ v z} (m : SortedMap Nat PosDyadic) (cl : ValTy.closedIn Γ v = true)
    (ok : GoodVal p g h i cur eff v z) : GoodVal p g h (update i m) cur eff v z := by
  have st : InstStable {Γ with shares := []} i (update i m) :=
    ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ h => nomatch h⟩
  apply st.value _ ok.1 ok.2
  cases v <;> exact cl

omit keep in
theorem control {f joins loops loop} (ctrl : ControlMatches env f ft x i joins loops loop)
    (full : ∀ n ∈ f.quant.forallShares, ∃ d, m.find? n = some d) :
    ControlMatches env f ft x (update i m) joins loops loop := by
  induction ctrl with
  | empty valid inc real js lp => exact .empty valid inc ⟨real.1,real.2.1,full⟩ js lp
  | step _ st js lp ih =>
    exact .step ih ⟨st.vals,st.names,st.keeps.noms,st.keeps.pos,fun _ _ => rfl⟩ js lp
  | pushJoin _ fr tb lp ih => exact .pushJoin ih fr tb lp
  | setLoop _ tb lp ih => exact .setLoop ih tb lp
  | weaken _ same ih => exact .weaken ih same

end Complete


namespace Complete
open Transfer SoundnessMemPack
variable {j : Inst} {h : ViewHeap} {cur eff : View} {tid frame : Nat}
  {cs : List C} {world : WorldPerm} {H : Option (Nat → FuncId → Inst → Prop)}

structure Total (Γ : NomScope) (i : Inst) : Prop where
  names : ∀ s n, s ≠ .stack → Γ.memNom s n = true → ∃ v, i.evalNom s n = some v
  positions : ∀ n, Γ.pos.contains n = true → ∃ v, i.pos.find? n = some v
  shares : ∀ n ∈ Γ.shares, ∃ d, i.shares.find? n = some d

structure Ready (p : Prog) (types : ProgTypes) (s : ConcState) (t : ThreadState)
    (env : Env) (g : ConcGhost) (a : ThreadGhost) (ft : FuncTypes) (j : Inst) : Prop where
  total : Total a.ctx.names j
  ctrl : ControlMatches env a.func ft a.ctx j t.joins t.joinLoops t.loopTarget
  ret : StackRetWf p t.tid (RetSpec.ofFunc a.func j) a.rootRet a.saved
  act : ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
    t.curView t.effView t.hwStack {a.toActivation with inst := j}
  handles : HandleMatches env s g.threads {a.toActivation with inst := j}

theorem prepare (act : Active p types s c t env g a ft) :
    ∃ j, Ready p types s t env g a ft j := by
  let i := a.inst
  let Γ := a.ctx.names
  obtain ⟨c,cf,ck,_⟩ := Transfer.fill 0 i.noms.cell Γ.noms.cell
  obtain ⟨pools,pf,pk,_⟩ := Transfer.fill 0 i.noms.pool Γ.noms.pool
  obtain ⟨br,bf,bk,_⟩ := Transfer.fill 0 i.noms.brand Γ.noms.brand
  obtain ⟨u,uf,uk,_⟩ := Transfer.fill 0 i.noms.pack Γ.noms.pack
  obtain ⟨h,hf,hk,_⟩ := Transfer.fill 0 i.noms.handle Γ.noms.handle
  obtain ⟨b,full,pos,_⟩ := Transfer.fill 0 i.pos Γ.pos
  obtain ⟨m,shares,keep,_⟩ := Transfer.fill PosDyadic.one i.shares Γ.shares
  let k : Inst := ⟨⟨c,pools,br,u,h,i.noms.stack⟩,b,i.shares⟩
  let j := update k m
  have more : More i k := by
    refine ⟨?_,pos,rfl,rfl⟩
    intro s; cases s <;> first | assumption | exact fun _ _ e => e
  have st : ScopeStep a.ctx i a.ctx k :=
    ⟨fun _ _ => id,ScopeIncl.refl _,more.keeps _⟩
  have ctrl := act.ctrl.step st rfl rfl
  have ctrl' : ControlMatches env a.func ft a.ctx j t.joins t.joinLoops t.loopTarget :=
    control ctrl (fun _ mem => shares _ (ctrl.params.shares mem))
  have eq : InstStable a.func.quant.universals j i := by
    have old := st.keeps.params act.ctrl.params act.act.realizes
    refine ⟨old.symm.noms,old.symm.pos,?_⟩
    intro n mem
    obtain ⟨v,e⟩ := act.act.realizes.2.2 _ mem
    exact (keep n v e).trans e.symm
  have old := act.act
  have cl : ∀ c ∈ a.ctx.liveCaps.map Prod.snd, c.closedIn Γ = true := by
    intro c m; obtain ⟨_,cap⟩ := memCaps.mp m; exact old.capsClosed _ _ cap
  have res := caps (i := k) (m := m) keep (more.caps (s := s) cl (activeCaps act))
  refine ⟨j,⟨?_,fun n mem => full _ (Output.natMem.mp mem),shares⟩,ctrl',
    act.ret.refine (RetSpec.ofFunc_congr act.ctrl.valid eq),
    ⟨old.func,old.agreement,old.context,old.valsClosed,old.capsClosed,ctrl'.realizes,?_,res.resources,
      fun _ _ e => res.linked _ (memCaps.mpr ⟨_,e⟩),?_⟩,(handles act.idx).mpr res.handles⟩
  · intro s n ne mem
    have hit := Output.natMem.mp mem
    cases s <;> first | exact cf _ hit | exact pf _ hit | exact bf _ hit | exact uf _ hit | exact hf _ hit | exact False.elim (ne rfl)
  · intro r v e
    obtain ⟨z,reg,ok⟩ := old.regsSat _ _ e
    have name := old.valsClosed _ _ e
    exact ⟨z,reg,value (g := g) m name (more.val (g := g) (s := s) name ok)⟩
  refine ⟨old.stack.1,?_,?_⟩
  · intro r cell l hi d n al prev next e
    obtain ⟨loc,ev,get⟩ := old.stack.2.1 _ _ _ _ _ _ _ _ _ e
    exact ⟨loc,ck _ _ ev,get⟩
  intro d loc n get
  obtain ⟨_,_,_,_,_,_,_,hit,ev⟩ := old.stack.2.2 _ _ _ get
  exact ⟨_,_,_,_,_,_,_,hit,ck _ _ ev⟩


open Output
variable {Γ : NomScope} {q : FuncQuant} {σ : CallSubst}

theorem lookupKey {α : Type} {xs : List (Nat × α)} {n}
    (mem : n ∈ xs.map Prod.fst) : ∃ v, xs.lookup n = some v := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.lookup_cons]
    split
    · exact ⟨_,rfl⟩
    rename_i e
    exact ih ((List.mem_cons.mp mem).resolve_left (fun h => Bool.false_ne_true (e.symm.trans (Nat.beq_eq.mpr h))))

theorem Total.name (total : Total Γ i) {s n a}
    (hit : (σ.bindings s).lookup n = some a) (cl : Γ.closedCallSubst σ = true) :
    ∃ v, evalName i s a = some v := by
  have name := NomScope.closed_substNom cl s n (.inr (by rw [hit]; rfl))
  rw [CallSubst.substNom,hit] at name
  cases s <;> try cases hit
  case pool =>
    cases a with
    | static => exact ⟨0,rfl⟩
    | var r => rw [evalName,Inst.poolId_var]; exact total.names _ _ (by intro h; cases h) name
  all_goals exact total.names _ _ (by intro h; cases h) name

theorem Total.position (total : Total Γ i) {e} (cl : Γ.closedPosExpr e = true) :
    ∃ v, i.evalPos e = some v := by
  obtain ⟨v,h⟩ := total.positions _ cl
  exact ⟨_,by rw [Inst.evalPos,h]⟩

theorem atom {s a n} (eq : evalName i s a = j.evalNom s n) :
    i.evalAtom s a = j.evalAtom s (s.var n) := by
  cases s <;> try exact eq
  cases a with
  | static =>
    change some 0 = j.evalNom .pool n at eq
    change some PoolRef.static = j.evalPoolRef (.var n)
    rw [Inst.evalPoolRef,← eq]
  | var r =>
    rw [evalName,Inst.poolId_var] at eq
    change i.evalPoolRef (.var r) = j.evalPoolRef (.var n)
    rw [Inst.evalPoolRef,Inst.evalPoolRef,eq]

theorem instantiate (total : Total Γ i) (ok : instantiates Γ q σ = true) :
    i.Realizes (pull i σ) σ ∧ InstAgreesSubst i σ q (pull i σ) := by
  obtain ⟨ok,always⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,shares⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,stack⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,handle⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,pack⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,brand⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,pool⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cl,cell⟩ := Bool.and_eq_true_iff.mp ok
  have keys (s) : (σ.bindings s).map Prod.fst = q.forallNoms.get s := by
    cases s with
    | cell => exact of_decide_eq_true cell
    | pool => exact of_decide_eq_true pool
    | pack => exact of_decide_eq_true pack
    | handle => exact of_decide_eq_true handle
    | brand => exact of_decide_eq_true brand
    | stack => exact (List.isEmpty_iff.mp stack).symm
  have sh : ∀ n e, σ.shares.lookup n = some e → ∃ d, i.evalShare e = some d := by
    intro n e hit
    have mem := lookupIn hit
    have vars := allOk (Bool.and_eq_true_iff.mp cl).2 _ mem
    have full : Shares.All (Shares.Present i) e.terms :=
      fun z m => total.shares _ (Output.vars.mp vars z m)
    rw [Shares.eval full]
    exact ShareExpr.eval_of_isAlwaysTotal (allOk always _ mem) _
  have ps : σ.pos.map Prod.fst = q.forallPos := of_decide_eq_true pos
  have ss : σ.shares.map Prod.fst = q.forallShares := of_decide_eq_true shares
  refine ⟨Shares.realize i σ sh,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro s n mem
    obtain ⟨a,hit⟩ := lookupKey ((keys s).symm ▸ mem : n ∈ (σ.bindings s).map Prod.fst)
    rw [pullName hit]; exact total.name hit cl
  · intro n mem
    obtain ⟨e,hit⟩ := lookupKey (xs := σ.pos) (by rw [ps]; exact mem)
    rw [pullPos hit]
    exact total.position (allOk (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).2 _ (lookupIn hit))
  · intro n mem
    obtain ⟨e,hit⟩ := lookupKey (xs := σ.shares) (by rw [ss]; exact mem)
    rw [pullShare hit]; exact sh _ _ hit
  · intro s n mem
    obtain ⟨a,hit⟩ := lookupKey (xs := σ.bindings s) (by rw [keys]; exact mem)
    exact ⟨a,hit,atom (pullName hit i).symm⟩
  · intro n mem
    obtain ⟨e,hit⟩ := lookupKey (xs := σ.pos) (by rw [ps]; exact mem)
    exact ⟨e,hit,(pullPos hit i).symm⟩
  intro n mem
  obtain ⟨e,hit⟩ := lookupKey (xs := σ.shares) (by rw [ss]; exact mem)
  exact ⟨e,hit,(pullShare hit i).symm⟩


theorem Ready.readings {rs vs} (act : Ready p types s t env g a ft j)
    (args : a.ctx.args rs vs = true) :
    ∃ zs, rs.mapM t.regs.find? = some zs ∧
      RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView j vs zs (rs.map t.effView) := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp args
  clear args
  induction rs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[],rfl,True.intro⟩
    | cons => cases len
  | cons r rs ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨z,reg,ok⟩ := act.act.regsSat r v (of_decide_eq_true head)
      obtain ⟨zs,run,ok'⟩ := ih (Nat.beq_eq.mpr (Nat.succ.inj (Nat.beq_eq.mp len))) tail
      exact ⟨z::zs,by rw [Verify.mapM_cons,reg,run]; rfl,ok.1,ok.2,ok'⟩

theorem Ready.suspend {ks} (h : Ready p types s t env g a ft j)
    (idx : index p = some env) (ty : types.get t.funcId = some ft)
    (con : a.ctx.consume ks cs = some y)
    (ord : ∀ c ∈ cs, c.allowedInSig = true) :
    ∃ spent rest, Caps p g s.heap t.tid t.frameId t.curView j cs spent (some (ChildAt env s g)) ∧
      PCM.op spent rest = some a.frameWorld ∧
      ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
        t.curView t.effView t.hwStack {a.toActivation with inst := j,ctx := y,frameWorld := rest} ∧
      HandleMatches env s g.threads {a.toActivation with inst := j,ctx := y,frameWorld := rest} ∧
      ControlMatches env a.func ft y j t.joins t.joinLoops t.loopTarget := by
  have active : Caps p g s.heap t.tid t.frameId t.curView j (a.ctx.liveCaps.map Prod.snd)
      a.frameWorld (some (ChildAt env s g)) :=
    ⟨h.act.resources,Caps.link h.act.resources,(Transfer.handles idx).mp h.handles⟩
  obtain ⟨spent,rest,left,right,op⟩ := active.consume con
  obtain ⟨vs,names,js,lp,old⟩ := splitEdit con
  have act := h.act
  have val (r v) (hit : y.val r = some v) : a.ctx.val r = some v := by rw [Ctx.val,vs] at hit; exact hit
  refine ⟨spent,rest,left,op,?_,(Transfer.handles idx).mpr right.handles,
    h.ctrl.step (ScopeStep.same vs names) js lp⟩
  obtain ⟨_,eq,ag⟩ := h.act.agreement
  cases ty.symm.trans eq
  refine ⟨act.func,⟨ft,ty,fun _ _ hit => ag.values _ _ (val _ _ hit),
    fun _ _ hit => ag.caps _ _ (old _ _ hit)⟩,Ctx.consume_wf act.context con,?_,?_,act.realizes,
    fun _ _ hit => act.regsSat _ _ (val _ _ hit),right.resources,
    fun _ _ hit => act.linked _ _ (old _ _ hit),?_⟩
  · intro r v hit; change v.closedIn y.names = true; rw [names]; exact act.valsClosed _ _ (val _ _ hit)
  · intro k c hit; change c.closedIn y.names = true; rw [names]; exact act.capsClosed _ _ (old _ _ hit)
  refine ⟨fun _ _ _ e => act.stack.1 _ _ _ (old _ _ e),
    fun _ _ _ _ _ _ _ _ _ e => act.stack.2.1 _ _ _ _ _ _ _ _ _ (old _ _ e),?_⟩
  intro d loc n get
  obtain ⟨k,c,l,u,al,prev,next,hit,ev⟩ := act.stack.2.2 d loc n get
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  rcases List.mem_append.mp (proj.subset (memCaps.mpr ⟨_,hit⟩)) with m|m
  · cases ord _ m
  obtain ⟨_,cap⟩ := memCaps.mp m
  exact ⟨_,_,_,_,_,_,_,cap,ev⟩



section
open Prov
variable {bm : Placement.ByteMap} {msgs : Placement.MsgMap}

private theorem shareTag {m} (keep : Keeps i m) {c} (sat : TagCapLive p s g bm tid frame cur i c world) :
    TagCapLive p s g bm tid frame cur (update i m) c world := by
  cases sat with
  | other d f l ok =>
    refine .other (den keep d) ?_ ?_ ok
    · cases c <;> try exact f
    cases c <;> exact l
  | tag d f lk br bytes pl => exact .tag (den keep d) f lk br bytes pl
  | memCopy sp cp rd els =>
    refine .memCopy sp cp ?_ els
    unfold ByteRange.readWorld at rd ⊢
    split at rd
    · rename_i eq; rw [ite_eq_left eq]; exact rd
    rename_i ne; rw [ite_eq_right ne]
    generalize eq : i.readMode _ = v at rd
    cases v <;> cases rd
    rw [read keep eq]; rfl
  | memOwn sp lin els op => exact .memOwn sp lin els op
  | reclaimCopy d pid pe mode sp cp els seen apart =>
    exact .reclaimCopy (den keep d) pid pe mode sp cp els seen apart
  | reclaimOwn d pid pe mode sp lin els seen vis =>
    exact .reclaimOwn (den keep d) pid pe mode sp lin els seen vis
  | pack ref sat lin caps own tag => exact .pack ref sat lin caps own tag


private theorem shareTags {m} (keep : Keeps i m)
    (tags : TagCapListLive p s g bm tid frame cur i cs world) :
    TagCapListLive p s g bm tid frame cur (update i m) cs world := by
  induction cs generalizing world with
  | nil => cases tags; exact .nil
  | cons c cs ih =>
    cases tags with
    | cons hd tl op => exact .cons (shareTag keep hd) (ih tl) op

theorem prepareTags (act : Active p types s c t env g a ft)
    (inv : ProvInv p types env s g bm msgs) :
    ∃ j, Ready p types s t env g a ft j ∧
      ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs {a.toActivation with inst := j} ∧
      StackRetProv p (RetSpec.ofFunc a.func j) a.rootRet a.saved := by
  let i := a.inst
  let Γ := a.ctx.names
  obtain ⟨c,cf,ck,_⟩ := Transfer.fill 0 i.noms.cell Γ.noms.cell
  obtain ⟨pools,pf,pk,_⟩ := Transfer.fill 0 i.noms.pool Γ.noms.pool
  obtain ⟨br,bf,bk,_⟩ := Transfer.fill 0 i.noms.brand Γ.noms.brand
  obtain ⟨u,uf,uk,_⟩ := Transfer.fill 0 i.noms.pack Γ.noms.pack
  obtain ⟨h,hf,hk,_⟩ := Transfer.fill 0 i.noms.handle Γ.noms.handle
  obtain ⟨b,full,pos,_⟩ := Transfer.fill 0 i.pos Γ.pos
  obtain ⟨m,shares,keep,_⟩ := Transfer.fill PosDyadic.one i.shares Γ.shares
  let k : Inst := ⟨⟨c,pools,br,u,h,i.noms.stack⟩,b,i.shares⟩
  let j := update k m
  have more : More i k := by
    refine ⟨?_,pos,rfl,rfl⟩
    intro s; cases s <;> first | assumption | exact fun _ _ e => e
  have st : ScopeStep a.ctx i a.ctx k :=
    ⟨fun _ _ => id,ScopeIncl.refl _,more.keeps _⟩
  have ctrl := act.ctrl.step st rfl rfl
  have ctrl' : ControlMatches env a.func ft a.ctx j t.joins t.joinLoops t.loopTarget :=
    control ctrl (fun _ mem => shares _ (ctrl.params.shares mem))
  have eq : InstStable a.func.quant.universals j i := by
    have old := st.keeps.params act.ctrl.params act.act.realizes
    refine ⟨old.symm.noms,old.symm.pos,?_⟩
    intro n mem
    obtain ⟨v,e⟩ := act.act.realizes.2.2 _ mem
    exact (keep n v e).trans e.symm
  have old := act.act
  have cl : ∀ c ∈ a.ctx.liveCaps.map Prod.snd, c.closedIn Γ = true := by
    intro c m; obtain ⟨_,cap⟩ := memCaps.mp m; exact old.capsClosed _ _ cap
  have res := caps (i := k) (m := m) keep (more.caps (s := s) cl (activeCaps act))
  obtain ⟨⟨⟨tags,vt⟩,_⟩,ret⟩ := activeTags act inv
  refine ⟨j,⟨⟨?_,fun n mem => full _ (Output.natMem.mp mem),shares⟩,ctrl',
    act.ret.refine (RetSpec.ofFunc_congr act.ctrl.valid eq),
    ⟨old.func,old.agreement,old.context,old.valsClosed,old.capsClosed,ctrl'.realizes,?_,res.resources,
      fun _ _ e => res.linked _ (memCaps.mpr ⟨_,e⟩),?_⟩,(handles act.idx).mpr res.handles⟩,
    ⟨shareTags keep (more.tags cl tags),?values⟩,ret.refine (RetRefines.ofFunc_congr act.ctrl.valid eq)⟩
  case values =>
    intro r ty val hv get
    obtain ⟨_,reg,ok⟩ := old.regsSat _ _ hv
    cases get.symm.trans reg
    have name := old.valsClosed _ _ hv
    have st : InstStable {Γ with shares := []} k j :=
      ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ h => nomatch h⟩
    refine ValProv.rebase st ?_ (more.tagVal name ok (vt _ _ _ hv get))
    cases ty <;> exact name
  · intro s n ne mem
    have hit := Output.natMem.mp mem
    cases s <;> first | exact cf _ hit | exact pf _ hit | exact bf _ hit | exact uf _ hit | exact hf _ hit | exact False.elim (ne rfl)
  · intro r v e
    obtain ⟨z,reg,ok⟩ := old.regsSat _ _ e
    have name := old.valsClosed _ _ e
    exact ⟨z,reg,value (g := g) m name (more.val (g := g) (s := s) name ok)⟩
  refine ⟨old.stack.1,?_,?_⟩
  · intro r cell l hi d n al prev next e
    obtain ⟨loc,ev,get⟩ := old.stack.2.1 _ _ _ _ _ _ _ _ _ e
    exact ⟨loc,ck _ _ ev,get⟩
  intro d loc n get
  obtain ⟨_,_,_,_,_,_,_,hit,ev⟩ := old.stack.2.2 _ _ _ get
  exact ⟨_,_,_,_,_,_,_,hit,ck _ _ ev⟩


private theorem Ready.suspendTags {ks} (h : Ready p types s t env g a ft j)
    (idx : index p = some env) (ty : types.get t.funcId = some ft)
    (con : a.ctx.consume ks cs = some y)
    (tags : ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs {a.toActivation with inst := j})
    (ord : ∀ c ∈ cs, c.allowedInSig = true) :
    ∃ spent rest, TagCapListLive p s g bm t.tid t.frameId t.curView j cs spent ∧
      ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs
        {a.toActivation with inst := j,ctx := y,frameWorld := rest} ∧
      Caps p g s.heap t.tid t.frameId t.curView j cs spent (some (ChildAt env s g)) ∧
      PCM.op spent rest = some a.frameWorld ∧
      ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
        t.curView t.effView t.hwStack {a.toActivation with inst := j,ctx := y,frameWorld := rest} ∧
      HandleMatches env s g.threads {a.toActivation with inst := j,ctx := y,frameWorld := rest} ∧
      ControlMatches env a.func ft y j t.joins t.joinLoops t.loopTarget := by
  have active : Caps p g s.heap t.tid t.frameId t.curView j (a.ctx.liveCaps.map Prod.snd)
      a.frameWorld (some (ChildAt env s g)) :=
    ⟨h.act.resources,Caps.link h.act.resources,(Transfer.handles idx).mp h.handles⟩
  obtain ⟨spent,rest,sent,held,op⟩ := consumeTags con tags.1
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  have all := active.perm proj
  have left : Caps p g s.heap t.tid t.frameId t.curView j cs spent (some (ChildAt env s g)) :=
    ⟨sent.toCapListVis,fun _ m => all.linked _ (List.mem_append_left _ m),
      fun _ m => all.handles _ (List.mem_append_left _ m)⟩
  have right : Caps p g s.heap t.tid t.frameId t.curView j (y.liveCaps.map Prod.snd) rest
      (some (ChildAt env s g)) :=
    ⟨held.toCapListVis,fun _ m => all.linked _ (List.mem_append_right _ m),
      fun _ m => all.handles _ (List.mem_append_right _ m)⟩
  obtain ⟨vs,names,js,lp,old⟩ := splitEdit con
  have act := h.act
  have val (r v) (hit : y.val r = some v) : a.ctx.val r = some v := by rw [Ctx.val,vs] at hit; exact hit
  refine ⟨spent,rest,sent,⟨held,fun _ _ _ hit => tags.2 _ _ _ (val _ _ hit)⟩,left,op,?_,(Transfer.handles idx).mpr right.handles,
    h.ctrl.step (ScopeStep.same vs names) js lp⟩
  obtain ⟨_,eq,ag⟩ := h.act.agreement
  cases ty.symm.trans eq
  refine ⟨act.func,⟨ft,ty,fun _ _ hit => ag.values _ _ (val _ _ hit),
    fun _ _ hit => ag.caps _ _ (old _ _ hit)⟩,Ctx.consume_wf act.context con,?_,?_,act.realizes,
    fun _ _ hit => act.regsSat _ _ (val _ _ hit),right.resources,
    fun _ _ hit => act.linked _ _ (old _ _ hit),?_⟩
  · intro r v hit; change v.closedIn y.names = true; rw [names]; exact act.valsClosed _ _ (val _ _ hit)
  · intro k c hit; change c.closedIn y.names = true; rw [names]; exact act.capsClosed _ _ (old _ _ hit)
  refine ⟨fun _ _ _ e => act.stack.1 _ _ _ (old _ _ e),
    fun _ _ _ _ _ _ _ _ _ e => act.stack.2.1 _ _ _ _ _ _ _ _ _ (old _ _ e),?_⟩
  intro d loc n get
  obtain ⟨k,c,l,u,al,prev,next,hit,ev⟩ := act.stack.2.2 d loc n get
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  have proj := perms perm
  rw [List.map_append,List.map_snd_zip (Nat.le_of_eq len.symm)] at proj
  rcases List.mem_append.mp (proj.subset (memCaps.mpr ⟨_,hit⟩)) with m|m
  · cases ord _ m
  obtain ⟨_,cap⟩ := memCaps.mp m
  exact ⟨_,_,_,_,_,_,_,cap,ev⟩


end

end Complete

namespace Entry
open Transfer Output
private theorem empty_ctx (ns : NomScope) (n) : CtxWf {names := ns, nextPack := n} := by
  refine ⟨Nat.le_refl _,rfl,?_,fun _ _ m => nomatch m⟩
  intro j
  constructor
  · intro h; cases h
  · rintro ⟨_,_,_,h⟩
    exact False.elim (Nat.not_lt_zero _ (Ctx.cap_bounds h).2)

theorem context {e f x} (start : ConcInit.EntryCtx e f x) :
    (f.paramVals.map Prod.fst).Nodup ∧ CtxWf x ∧ x.joins = .nil ∧ x.loop = none ∧
    (∀ r v, x.val r = some v → (r,v) ∈ f.paramVals) ∧
    (∀ r v, x.val r = some v → v.closedIn x.names = true) ∧
    (∀ k c, x.cap k = some c → c.closedIn x.names = true) ∧
    ScopeIncl f.quant.universals x.names ∧ ∃ k, x.liveCaps.Perm ((k,.stackTop 0 0)::f.paramCaps) := by
  obtain ⟨ns,y,scope,bind,top⟩ := start
  obtain ⟨u,fresh,bind⟩ := option_bind_some bind
  obtain ⟨_,ok,bind⟩ := option_bind_some bind
  obtain ⟨v,hv,hc⟩ := option_bind_some bind
  have wu := Ctx.fresh_wf (empty_ctx ..) fresh
  obtain ⟨_,extN,eq⟩ := Ctx.fresh_inv fresh
  have uNames : u.names = ns.addNom .stack 0 := by
    unfold extend at extN
    obtain ⟨_,_,extN⟩ := option_bind_some extN
    obtain ⟨_,_,extN⟩ := option_bind_some extN
    exact (Option.some.inj extN).symm
  have base : u.liveCaps = [] ∧ u.joins = .nil ∧ u.loop = none ∧ ∀ r, u.val r = none := by
    rw [eq]
    refine ⟨rfl,rfl,rfl,?_⟩
    intro r
    change (#[].getD r (none : Option V)) = none
    unfold Array.getD
    split
    · rename_i h; exact False.elim (Nat.not_lt_zero _ h)
    · rfl
  have valOk := (Bool.and_eq_true ..).mp (passed ok)
  obtain ⟨wv,lv,jv,ov,vNames,nd,_,_,_,get⟩ := valuePorts wu
    (fun p m => (Bool.and_eq_true_iff.mp (allOk valOk.1 p m)).1) hv
  obtain ⟨wy,ly,jy,oy,vy,yNames⟩ := capPorts wv hc
  rw [lv,base.1,List.append_nil] at ly
  have xNames : x.names = y.names := by
    obtain ⟨_,_,q⟩ := option_bind_some top
    obtain ⟨_,_,q⟩ := option_bind_some q
    cases q; rfl
  have namesEq : x.names = u.names := xNames.trans (yNames.trans vNames)
  have same : x.joins = y.joins ∧ x.loop = y.loop := by
    obtain ⟨_,_,q⟩ := option_bind_some top
    obtain ⟨_,_,q⟩ := option_bind_some q
    cases q; exact ⟨rfl,rfl⟩
  have valsMem : ∀ r t, x.val r = some t → (r,t) ∈ f.paramVals := by
    intro r t h
    have vx : x.val r = v.val r := by rw [Ctx.val,(Ctx.bindC_inv top).2.2.1,vy]; rfl
    rcases get r t (vx.symm.trans h) with m|bad
    · exact m
    rw [base.2.2.2] at bad; cases bad
  have permX : x.liveCaps.Perm ((y.cs.size,.stackTop 0 0)::f.paramCaps) := by
    rw [Ctx.bindC_liveCaps top wy.floor]
    exact .cons _ ly
  have listAll : ∀ {α} {xs : List α} {p : α → Bool}, xs.all p = true → ∀ a ∈ xs, p a = true := by
    intro α xs p hall a mem
    induction mem with
    | head => rw [List.all_cons] at hall; exact ((Bool.and_eq_true ..).mp hall).1
    | tail _ _ ih => rw [List.all_cons] at hall; exact ih ((Bool.and_eq_true ..).mp hall).2
  refine ⟨nd,Ctx.bindC_wf wy top,same.1.trans (jy.trans (jv.trans base.2.1)),
    same.2.trans (oy.trans (ov.trans base.2.2.1)),valsMem,?_,?_,?_,y.cs.size,permX⟩
  · intro r t h
    have hm := valsMem r t h
    have hok := listAll valOk.1 (r,t) hm
    rw [namesEq]
    exact ((Bool.and_eq_true ..).mp hok).1
  · intro k c hc
    rcases List.mem_cons.mp (permX.subset (Ctx.mem_liveCaps.mpr hc)) with eq | m
    · cases congrArg Prod.snd eq
      rw [namesEq,uNames]
      change (0 :: ns.noms.stack).contains 0 = true
      rw [List.contains_cons]
      rfl
    · have hok := listAll valOk.2 (k,c) m
      rw [namesEq]
      exact ((Bool.and_eq_true ..).mp hok).1

  · rw [namesEq,uNames]
    unfold FuncQuant.scope? at scope
    split at scope <;> cases scope
    exact ScopeIncl.add ..


variable {acq : View} {ds rs : List Nat}

def startDeps (d : RegDep acq) : RegDep acq :=
  {d with regs := .empty, bound := fun _ => View.bot _}

theorem jump (d : RegDep acq) (ds rs) :
    d.jump ds rs = returned d (startDeps d) ds rs := by
  unfold RegDep.jump
  split
  · rename_i h
    have same : d.regs = .empty := by
      obtain ⟨⟨xs,_⟩,_,_,_⟩ := d
      cases xs <;> first | rfl | cases h
    have eq : startDeps d = d := by
      unfold startDeps
      cases d; dsimp only at same; cases same; rfl
    rw [eq]
    induction ds generalizing rs with
    | nil => rfl
    | cons a ds ih =>
      cases rs with
      | nil => rfl
      | cons r rs =>
        have e : d.set a (d.get r) (d.get_le r) = d := by
          unfold RegDep.set
          rw [ite_eq_left (show d.get r = .empty by rw [RegDep.get,same]; rfl)]
          cases d
          dsimp only at same; cases same; rfl
        unfold returned
        rw [List.zip_cons_cons,List.foldl_cons]
        dsimp only
        rw [e]; exact ih rs
  unfold startDeps
  generalize ({d with regs := .empty,bound := fun _ => View.bot _} : RegDep acq) = seed
  induction ds generalizing rs seed with
  | nil => rfl
  | cons a ds ih =>
    cases rs with
    | nil => rfl
    | cons r rs => exact ih rs (seed.set a (d.get r) (d.get_le r))

end Entry

/- A closure call reads the code word before entering the callee. Recover
the required pool authority from the collected types, even for lexical
checkpoints whose context only records name closure. -/
end SoundnessControl

namespace SoundnessControl.ClosureRows
open SoundnessMemPack.Rows (elem canonical)
open Verify SoundnessEffect SoundnessMemPack SoundnessMemPack.Transfer
variable {p : Prog} {types : ProgTypes} {env : Env} {ft : FuncTypes}
  {g : ConcGhost} {s : ConcState} {t u : ThreadState} {a : Activation}
  {w : WorldPerm} {x y : Ctx} {i : Inst} {d r stride : Nat} {lo hi : PosExpr}


private theorem bindCsVals {ids cs} (run : x.bindCs ids cs = some y) : y.vs = x.vs := by
  obtain ⟨_,_,step⟩ := option_bind_some run
  clear run
  have run := step
  clear step
  generalize ids.zip cs = pairs at run
  induction pairs generalizing x with
  | nil => cases run; rfl
  | cons pair pairs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,bind,rest⟩ := option_bind_some run
    exact (ih rest).trans (Ctx.bindC_inv bind).2.2.1

private theorem present {α} {x : Option α} (yes : x.isSome = true) : ∃ v, x = some v := by
  cases x <;> first | exact ⟨_,rfl⟩ | cases yes

private theorem atMember {α} {a : α} {xs : List α} (m : a ∈ xs) :
    ∃ j : Nat, xs[j]? = some a := by
  induction m with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨j,get⟩ := ih; exact ⟨j+1,get⟩
section
open SoundnessMemPack.Transfer
variable {v : V} {vs : List V} {ds : List Nat} {cs : List C} {cap : C}
  {j k : Nat} {z : Ctx} {Γ : NomScope} {q : NomQuant}

def Good (env : Env) : V → Prop
  | .ptr ty .. => Canonical env ty
  | .closure _ sid idx _ => ∀ sig, env.sigIndex.get sid = some sig →
      (listGet sig.quant.forallNoms.pool idx).any (fun r => sig.paramCaps.any fun
        | .poolCap (.var x) _ _ => x == r
        | _ => false) = true
  | _ => True

def Valid (env : Env) (x : Ctx) := ∀ r v, x.val r = some v → Good env v
def Values (env : Env) (vs : List V) := ∀ v ∈ vs, Good env v
def Ports (env : Env) (vs : ValPorts) := ∀ z ∈ vs, Good env z.2

open SoundnessMemPack.Rows (elem canonical)

theorem valid (ok : validV env Γ v = true) : Good env v := by
  cases v <;> try exact True.intro
  case ptr => exact canonical (Bool.and_eq_true_iff.mp ok).2
  intro sig get
  have guard := (Bool.and_eq_true_iff.mp ok).2
  dsimp only at guard
  rw [get,Option.any_some] at guard
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).2).1

theorem substVal (σ : CallSubst) (ok : Good env v) : Good env (σ.substVal v) := by
  cases v <;> try exact True.intro
  case ptr => rename_i ty _ _ _; cases ty <;> exact ok
  exact ok

theorem remap {P} (f g : P → PoolRef) (v : ValTy P)
    (ok : Good env (v.mapPool f)) : Good env (v.mapPool g) := by
  cases v <;> try exact True.intro
  case ptr => rename_i ty _ _ _; cases ty <;> exact ok
  exact ok

theorem Valid.eq (good : Valid env x) (eq : y.vs = x.vs) : Valid env y := by
  unfold Valid Ctx.val; rw [eq]; exact good

theorem Valid.bind (good : Valid env x) (run : x.bindV j v = some y)
    (val : Good env v) : Valid env y := by
  intro r t hit
  by_cases same : r = j
  · subst r; cases (Ctx.bindV_val_same run).symm.trans hit; exact val
  exact good _ _ ((Ctx.bindV_val_ne run same).symm.trans hit)

theorem Valid.bindCap (good : Valid env x) (run : x.bindC j cap = some y) : Valid env y :=
  good.eq (Ctx.bindC_inv run).2.2.1

theorem Valid.take (good : Valid env x) (run : x.take j = some (cap,y)) : Valid env y :=
  good.eq (Ctx.take_preserves_vs run)

theorem Valid.use (good : Valid env x) (run : x.useC j cap = some y) : Valid env y :=
  good.take (Ctx.useC_iff.mp run)

theorem Valid.fresh (good : Valid env x) (run : x.fresh q = some y) : Valid env y := by
  obtain ⟨_,_,eq⟩ := Ctx.fresh_inv run
  have same := congrArg Ctx.vs eq
  exact good.eq same

theorem Valid.caps (good : Valid env x) (run : x.bindCs ds cs = some y) : Valid env y :=
  good.eq (bindCsVals run)

theorem fold {α : Type} {xs : List α} {f : Ctx → α → Option Ctx}
    (good : Valid env x) (run : xs.foldlM f x = some y)
    (step : ∀ a ∈ xs, ∀ b c, Valid env b → f b a = some c → Valid env c) : Valid env y := by
  induction xs generalizing x with
  | nil => cases run; exact good
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨b,h,t⟩ := option_bind_some run
    exact ih (step a (.head _) _ _ good h) t (fun z m => step z (.tail _ m))

theorem Valid.consume (good : Valid env x) (run : x.consume ds cs = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact fold good run (fun a _ _ _ g h => g.use h)

theorem Valid.binds (good : Valid env x) (run : x.bindVs ds vs = some y)
    (ok : Values env vs) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  apply fold good run
  intro a m b c g h
  exact g.bind h (ok _ (List.of_mem_zip m).2)

theorem Valid.ports {vs cs tc tp}
    (good : Valid env x) (run : bindPorts env x vs cs q tc tp = some y) : Valid env y := by
  obtain ⟨b,fresh,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,bind,rest⟩ := option_bind_some run
  have vals := SoundnessControl.allOk (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).1
  apply fold _ rest (fun a _ _ _ g h => g.bindCap h)
  refine fold ?_ bind (fun a m _ _ g h => g.bind h (valid (vals a m)))
  exact good.fresh (y := b) fresh

end


section
open SoundnessMemPack.Transfer
variable {vs zs : List V} {ds slots : List Nat} {cs : List C} {tag tok : Option Nat}
  {k pv : Nat} {ps : List PoolRef} {deps : List Bool} {po : PackOwner PoolRef}
  {pd : PackDecl} {arm : PackArm} {q : NomQuant} {dep : Bool} {ty : E}

theorem mapAt {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {v}
    (run : xs.mapM f = some ys) (m : v ∈ ys) : ∃ a ∈ xs, f a = some v := by
  obtain ⟨j,atV⟩ := atMember m
  have lt := (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
  rw [(mapM_inv run).1] at lt
  have get := List.getElem?_eq_getElem lt
  obtain ⟨_,atV',ok⟩ := (mapM_inv run).2 _ _ get
  cases atV'.symm.trans atV
  exact ⟨_,List.mem_of_getElem? get,ok⟩

theorem Valid.packIn (good : Valid env x)
    (run : Verify.packIn x pd k ps pv tag slots tok = some (deps,po,y)) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag k ps pv o)))
        Opening.slotDeps x k ps pv slots o >>= Opening.afterSlots x pd k ps pv tok o)
          = some (deps,po,y)) : Valid env y := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,last⟩ := option_bind_some step
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      exact fold good bind (fun _ _ _ _ g h => g.use h)
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; exact good
  cases tag with
  | some d =>
    dsimp only at run
    cases get : x.val d <;> rw [get] at run <;> try cases run
    rename_i v
    cases v <;> try cases run
    rename_i _ _ _ o
    cases o with
    | own => exact later .own run
    | ro r => cases tok <;> exact later (.ro r) run
  | none =>
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some d =>
        dsimp only at run
        cases get : x.cap d <;> rw [get] at run <;> try cases run
        rename_i c
        cases c <;> try cases run
        exact later .own run
    | cons d ds =>
      dsimp only at run
      cases get : x.val d <;> rw [get] at run <;> try cases run
      rename_i v
      cases v <;> try cases run
      rename_i _ _ _ _ _ o
      cases o with
      | own => exact later .own run
      | ro r => cases tok <;> exact later (.ro r) run

theorem Valid.packOut (good : Valid env x)
    (run : Verify.packOut x pd k ps pv tag slots tok dep po = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,tagged,run⟩ := option_bind_some run
  obtain ⟨_,bind,rest⟩ := option_bind_some run
  have b := fold (good.fresh fr) tagged (fun _ _ _ _ g h => g.bind h True.intro)
  have c := fold b bind (fun _ _ _ _ g h => g.bind h True.intro)
  exact fold c rest (fun _ _ _ _ g h => g.bindCap h)

theorem Valid.out {pk} (good : Valid env x)
    (run : dataOut env x ty ds pk dep po = some y) : Valid env y := by
  cases ty <;> cases pk <;> try contradiction
  · exact good.binds run (by intro v m; cases List.mem_singleton.mp m; exact True.intro)
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact good.packOut run

theorem Valid.input (good : Valid env x) (run : dataIn env x ty ds tok = some y) : Valid env y := by
  cases ty with
  | data => cases run
  | bits =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  | pack =>
    cases ds <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,inp,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good.packIn inp

theorem Valid.access {one cap ts feat dst write} (good : Valid env x)
    (run : Verify.access env x r one cap ts feat dst write = some (ty,dep,po,y)) :
    Valid env y := by
  obtain ⟨⟨_,o,_,_⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases dst <;> cases o <;> try contradiction
  · obtain ⟨c,hc,run⟩ := option_bind_some run
    clear hc
    cases c <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  · dsimp only at run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact good
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
  exact (good.use use).bindCap bind

end


section
open SoundnessMemPack.Transfer
variable {vs zs : List V} {cs : List C} {k pv : Nat} {ps : List PoolRef}
  {deps : List Bool} {po : PackOwner PoolRef} {pd : PackDecl} {arm : PackArm} {q : NomQuant}

theorem dep {d v z} (ok : Good env v) (run : depVal d v = some z) : Good env z := by
  cases v <;> try (cases run; exact ok)
  case ptr =>
    rename_i _ o _ _
    cases o <;> cases run <;> exact ok
  all_goals cases d <;> cases run <;> first | exact True.intro | exact ok

theorem roValue {v : ValTy PackPool} {t pool i n}
    (ok : Good env (v.mapPool (armRef n)))
    (run : Ro.value env pool ps arm q deps (v,i) = some t) : Good env t := by
  have mapped {ty et} (h : Canonical env (ty.mapPool (armRef n)))
      (m : elemMapPoolM (Ro.exact ps) ty = some et) : Canonical env et := by
    cases ty with
    | bits => cases m; exact True.intro
    | data | pack => obtain ⟨_,_,eq⟩ := option_bind_some m; cases eq; exact h
  cases v <;> try (cases run <;> exact True.intro)
  case ptr =>
    rename_i _ o _ _
    cases o with
    | cell =>
      obtain ⟨_,_,_,_,_,_,m,rfl⟩ := Ro.cell_ptr run
      exact mapped ok m
    | pool =>
      obtain ⟨_,_,m,_,rfl⟩ := Ro.pool_ptr run
      exact mapped ok m
  case packTag =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_tag run
    exact True.intro
  case packSlot =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_slot run
    exact True.intro
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact ok

theorem armValues (ok : validArm env pd arm = true)
    (run : Opening.projectArm env arm ps q deps po = some (vs,zs,cs)) :
    Values env vs ∧ Values env zs := by
  obtain ⟨_,_,_,types⟩ := validArm_types ok
  cases po with
  | own =>
    obtain ⟨wits,_,run⟩ := option_bind_some run
    have inv := armInv run
    have base (v) (m : v ∈ arm.valTypes ++ arm.zeroValWits) : Good env (armValue ps wits v) :=
      substVal _ (remap _ _ _ (valid (types _ m).2))
    constructor
    · intro v m
      obtain ⟨j,atV⟩ := atMember m
      have lt := (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
      rw [inv.count] at lt
      have get := List.getElem?_eq_getElem lt
      obtain ⟨_,hit,d⟩ := inv.value _ _ get
      cases hit.symm.trans atV
      exact dep (base _ (List.mem_append.mpr (.inl (List.mem_of_getElem? get)))) d
    rw [inv.zero]
    intro v m
    obtain ⟨j,atV⟩ := atMember m
    rw [List.getElem?_map] at atV
    cases get : arm.zeroValWits[j]? <;> rw [get] at atV <;> cases atV
    exact base _ (List.mem_append.mpr (.inr (List.mem_of_getElem? get)))
  | ro pool =>
    have proj := roArmTypes_sound run
    constructor
    · intro v m
      obtain ⟨⟨t,j⟩,mem,map⟩ := mapAt proj.values m
      obtain ⟨n,get⟩ := atMember mem
      rw [List.getElem?_zipIdx] at get
      cases h : arm.valTypes[n]? <;> rw [h] at get <;> cases get
      exact roValue (valid (types _ (List.mem_append.mpr (.inl (List.mem_of_getElem? h)))).2) map
    suffices ∀ xs acc, Values env acc →
        List.foldlM (fun acc t => Ro.witness arm q t acc) acc xs = some zs → Values env zs from
      this _ [] (fun _ m => nomatch m) proj.witnesses
    intro xs
    induction xs with
    | nil => intro acc va eq; cases eq; exact va
    | cons t xs ih =>
      intro acc va step
      rw [List.foldlM_cons] at step
      obtain ⟨next,get,tail⟩ := option_bind_some step
      apply ih next _ tail
      cases t <;> try cases get
      case align =>
        rw [Ro.witness] at get; split at get <;> cases get
        exact va
      all_goals
        intro z mz
        rcases List.mem_cons.mp mz with rfl|mz
        · exact True.intro
        exact va _ mz

end


section
open SoundnessMemPack.Transfer
variable {vs : List V} {cs : List C} {ids : List Nat} {k j : Nat} {v : V}

theorem Values.nil : Values env [] := fun _ h => nomatch h

theorem Values.cons (ok : Good env v) (tail : Values env vs) : Values env (v::vs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact ok
  exact tail _ m

theorem Valid.alloc {c l h a len ptr al} (good : Valid env x)
    (run : Verify.alloc x c l h a len ptr al = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,bind⟩ := option_bind_some run
  exact (good.fresh fr).binds bind (.cons True.intro (.cons True.intro (.cons True.intro
    (fun _ m => nomatch m))))

theorem fields {a b ps o l f cl arm}
    (idx : index p = some env) (sc : schemaOK env = true)
    (get : env.layouts.get k = some cl) (sel : arm ∈ cl.arms) (mem : f ∈ arm.fields)
    (run : fieldVals env ps o l f = some (a,b)) : Good env a ∧ Good env b := by
  obtain ⟨_,ha⟩ := atMember sel
  obtain ⟨_,hf⟩ := atMember mem
  have geo := (layout_arm (Static.layout_of_get idx sc get) ((listGet_eq ..).trans ha)).1
  obtain ⟨_,ok,_⟩ := fieldGeometry geo ((listGet_eq ..).trans hf)
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases eq
  exact ⟨elem (fun r => (DeclPool.inst PoolRef.static ps r).getD .static) ok.valid,True.intro⟩

theorem Valid.closure {d sid i r o c xs} (good : Valid env x)
    (run : Verify.closure env x d sid i r o c xs = some y) : Valid env y := by
  unfold Verify.closure at run
  obtain ⟨addr,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,bind⟩ := option_bind_some run
  exact good.bind bind (valid (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (SoundnessControl.passed guarded)).1).1).1)

theorem Valid.mem (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : MemOp) (run : memory env x op = some y) : Valid env y := by
  cases op <;> rw [memory] at run
  case load | take =>
    obtain ⟨⟨_,_,_,_⟩,access,out⟩ := option_bind_some run
    exact (good.access access).out out
  case store | put =>
    obtain ⟨⟨_,_,_,_⟩,access,inp⟩ := option_bind_some run
    exact (good.access access).input inp
  case putTag =>
    obtain ⟨a,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    dsimp only at run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.use use).bindCap bind
  case mkPack =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.consume use).packOut bind
  case openPack k ps pv q slots tok vs zs cs =>
    obtain ⟨pd,arm,_,_,_,_,_,_,get,_,arms,inp,proj,bind⟩ :=
      Opening.openInv (k := k) (ps := ps) (pv := pv) (q := q) (slots := slots) (tok := tok)
        (vs := vs) (zs := zs) (cs := cs) run
    have ok := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm
      (by rw [arms]; exact .head _)
    obtain ⟨v,z⟩ := armValues ok proj
    obtain ⟨_,fr,run⟩ := option_bind_some bind
    obtain ⟨_,b1,run⟩ := option_bind_some run
    obtain ⟨_,b2,b3⟩ := option_bind_some run
    exact (((((good.packIn inp).fresh fr).binds b1 v).binds b2 z).caps b3)
  case pushStack =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨b,alloc,run⟩ := option_bind_some run
    apply Valid.caps _ run
    exact (good.take take).alloc (y := b) alloc
  case popStack | freeCell =>
    obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    first
    | exact (good.take take).use run
    | (obtain ⟨_,use,run⟩ := option_bind_some run
       obtain ⟨_,use',bind⟩ := option_bind_some run
       exact (((good.take take).use use).use use').bindCap bind)
  case staticPtr =>
    obtain ⟨decl,get,run⟩ := option_bind_some run
    rw [index_constants idx] at get
    obtain ⟨_,_,_,ok⟩ := staticOK_inv (SoundnessControl.allOk (staticsOK idx verified) _
      (List.mem_of_find?_eq_some get))
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact (good.fresh fr).binds bind (.cons (elem toStatic ok.valid) (.cons True.intro
      (fun _ m => nomatch m)))
  case mkFnPtr =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact good.bind run True.intro
  case mkClosure => exact good.closure run
  case ptrField =>
    obtain ⟨⟨_,_⟩,project,bind⟩ := option_bind_some run
    obtain ⟨_,_,_,_,_,_,_,_,get,_,sel,mem,vals⟩ := projectInv project
    obtain ⟨f,s⟩ := fields idx sc get (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
      (List.mem_of_getElem? ((listGet_eq ..).symm.trans mem)) vals
    exact good.binds bind (.cons f (.cons s (fun _ m => nomatch m)))
  case zeroLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> first | contradiction | exact good.bind run True.intro
  all_goals
    obtain ⟨v,get,run⟩ := option_bind_some run
    cases v <;> try contradiction
  case ptrSplit =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    have ok := good _ _ get
    exact good.binds run (.cons ok (.cons ok (fun _ m => nomatch m)))
  case ptrJoin =>
    rename_i _ o _ _
    cases o <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    have ok := good _ _ get
    exact good.bind bind ok
  case splitCut | splitIdxPos =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨z,fr,bind⟩ := option_bind_some run
    dsimp only at bind
    have fresh := good.fresh fr
    split at bind <;> refine Valid.binds ?_ bind ?_
    all_goals first | exact fresh | exact .cons True.intro (.cons True.intro .nil) |
      exact .cons True.intro (.cons True.intro (.cons True.intro .nil))
  case lenJoin =>
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  case lenBytes =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  all_goals exact good.bind run True.intro

end


section
open SoundnessMemPack.Transfer
variable {v : V} {ty : E} {i j dst ptr : Nat}

theorem Valid.cast {proofs} (good : Valid env x)
    (run : castMem env x ty dst ptr i j proofs = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨⟨c,z⟩,tk,run⟩ := option_bind_some run
  cases c <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have ok := canonical (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).1).2
  dsimp only at run
  split at run
  case' h_2 => obtain ⟨_,_,run⟩ := option_bind_some run
  all_goals
    split at run
    case' h_1 => iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
    all_goals
      obtain ⟨_,bind,run⟩ := option_bind_some run
      exact ((good.take tk).bind bind ok).bindCap run

theorem Valid.phase {promote one target} (good : Valid env x)
    (run : Verify.phase env x promote ptr one i target j = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  dsimp only at run
  split at run
  all_goals
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.use use).bindCap bind

theorem Valid.ghost (good : Valid env x) (op : GhostOp) (run : Verify.ghost env x op = some y) :
    Valid env y := by
  cases op <;> unfold Verify.ghost at run
  case castMem => exact good.cast run
  case uncastMem _ _ k =>
    rcases k with _|⟨a,b⟩
    · obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,bind⟩ := option_bind_some run
      exact good.bind bind True.intro
    exact good.cast run
  case promoteAtomic | demoteAtomic => exact good.phase run
  case castPosVal =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨v,hv,run⟩ := option_bind_some run
    obtain ⟨_,cast,bind⟩ := option_bind_some run
    have old := good _ _ hv
    cases v <;> cases cast <;> exact good.bind bind old
  case alignWeaken | alignStep =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    try
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  case brandNew =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    apply Valid.bindCap _ bind; exact good
  case staticCap => exact good.bindCap run
  case poolNew =>
    obtain ⟨_,fr,bind⟩ := option_bind_some run
    exact (good.fresh fr).bindCap bind
  case joinFields | joinVariant =>
    unfold joinFields at run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.consume use).bindCap bind
  case memSplit | reclaimSplit =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,b1,run⟩ := option_bind_some run
    obtain ⟨_,_,b2⟩ := option_bind_some run
    exact ((good.take tk).bindCap b1).bindCap b2
  case joinMem | joinReclaim | joinCap =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk',run⟩ := option_bind_some run
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact ((good.take tk).take tk').bindCap run
  case castPosCap =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (good.take tk).bindCap run
  case deposit | reclaimUninit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    cases c <;> try contradiction
    have g := good.take tk
    first
    | (rename_i _ _ _ _ m
       cases m <;> try contradiction
       obtain ⟨_,_,bind⟩ := option_bind_some run
       exact g.bindCap bind)
    | (obtain ⟨_,gd,run⟩ := option_bind_some run
       have old := g _ _ (of_decide_eq_true (SoundnessControl.passed gd))
       split at run
       · obtain ⟨_,_,run⟩ := option_bind_some run
         obtain ⟨_,bind,run⟩ := option_bind_some run
         exact (g.bind bind old).bindCap run
       split at run <;> try contradiction
       obtain ⟨_,_,run⟩ := option_bind_some run
       obtain ⟨_,bind,run⟩ := option_bind_some run
       exact (g.bind bind old).bindCap run)
  case splitFields | splitUninitVariant =>
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    rename_i he; cases he
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (good.take tk).caps run
  all_goals
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    have g := good.take tk
  case splitCap =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact g.caps run
  case dupImm =>
    obtain ⟨_,_,bind⟩ := option_bind_some run; exact g.caps bind
  case dropImm =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact g
  all_goals
    split at run <;> try contradiction
    rename_i he; cases he
    first | (cases run; exact g) | (obtain ⟨_,_,bind⟩ := option_bind_some run; exact g.bindCap bind)

end


section
open SoundnessMemPack.Transfer

theorem Valid.atomOut {ty ds pk dep} (good : Valid env x)
    (run : Verify.atomOut env x ty ds pk dep = some y) : Valid env y := by
  cases ty
  case data =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.binds bind (.cons True.intro (.cons True.intro .nil))
  all_goals exact good.out (po := .own) run

theorem Valid.effects (good : Valid env x) (op : EffectOp)
    (run : Verify.effects env x op = some y) : Valid env y := by
  cases op <;> unfold Verify.effects at run
  case fence =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,bind⟩ := option_bind_some run
    apply good.binds bind
    intro v m
    obtain ⟨_,_,src⟩ := mapAt map m
    obtain ⟨w,get,eq⟩ := option_bind_some src
    have old := good _ _ get
    cases w <;> try contradiction
    case ptr =>
      rename_i _ o _ _
      cases o <;> try contradiction
      rename_i _ d; cases d <;> cases eq; exact old
    rename_i _ _ _ _ d _
    cases d <;> cases eq; exact True.intro
  case mmioLoad =>
    obtain ⟨_,_,bind⟩ := option_bind_some run; exact good.bind bind True.intro
  case ioEmit | mmioStore | cpuRelax =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  all_goals iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  case atomicCas =>
    obtain ⟨_,out,bind⟩ := option_bind_some run
    exact (good.atomOut out).bind bind True.intro
  case atomicLoad => exact good.atomOut run
  case atomicRmw => exact fold good run (fun _ _ _ _ g h => g.bind h True.intro)
  all_goals cases run; exact good

theorem pureVal {args op v} (run : pureType env x op args = some v) : Good env v := by
  cases op <;> unfold pureType at run
  case simd =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact True.intro
  case const | divNz =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact True.intro
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    all_goals
      first
      | (cases run <;> exact True.intro)
      | (obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact True.intro)
      | (dsimp only at run; split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;>
          cases eq <;> exact True.intro)

theorem Valid.instr (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : Instr) (run : step env x op = some y) : Valid env y := by
  cases op with
  | pure =>
    obtain ⟨_,ty,bind⟩ := option_bind_some run
    exact good.bind bind (pureVal ty)
  | mem op => exact good.mem idx verified sc op run
  | ghost op => exact good.ghost op run
  | effect op => exact good.effects op run

end


section
open SoundnessMemPack.Transfer
variable {sig : FuncSig} {fn : Nat}

theorem results (ok : validSig env sig = true) : Values env sig.retVals := by
  obtain ⟨_,run⟩ := present ok
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,gd,_⟩ := option_bind_some run
  exact fun _ m => valid (SoundnessControl.allOk (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).2 _ m)

structure Links (env : Env) : Prop where
  funcs : ∀ k f, env.functions.get k = some f → Values env (signature f).retVals
  external : ∀ k f, env.foreign.get k = some f → Values env f.sig.retVals
  sigs : ∀ k f, env.sigIndex.get k = some f → Values env f.retVals

theorem links (idx : index p = some env) (verified : verifyProg p = .ok ()) : Links env := by
  rw [verifyProg,idx] at verified
  obtain ⟨sigs,h⟩ := SoundnessControl.verifyGuard (SoundnessControl.verifyGuard (SoundnessControl.verifyGuard (SoundnessControl.verifyGuard verified).2).2).2
  obtain ⟨ext,h⟩ := SoundnessControl.verifyGuard (SoundnessControl.verifyGuard h).2
  have fns := (SoundnessControl.verifyGuard h).2
  dsimp only at fns
  refine ⟨?_,?_,?_⟩
  · intro k f hit
    rw [index_functions idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    cases run : env.funcs.mapM (checkFunc env) with
    | none => rw [run] at fns; cases fns
    | some =>
      obtain ⟨j,get⟩ := atMember mem
      obtain ⟨_,_,check⟩ := (mapM_inv run).2 _ _ get
      obtain ⟨_,gd,_⟩ := option_bind_some check
      exact results (SoundnessControl.passed gd)
  · intro k f hit
    rw [index_foreign idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    have ok : env.externs.all (fun e => validSig env e.sig) = true := by
      cases h : env.externs.all (fun e => validSig env e.sig) with
      | true => rfl
      | false =>
        rw [h] at ext
        rw [Bool.not_false,Bool.or_true] at ext; cases ext
    exact results (SoundnessControl.allOk ok f mem)
  intro k f hit
  have mem := (Table.make_get_mem (index_sound idx).sigs _ _).mp hit
  rw [← (index_sound idx).prog] at mem
  exact results (SoundnessControl.allOk ((Bool.not_eq_false' _).mp sigs) _ mem)

theorem Links.resolve {σ target fs} (ok : Links env)
    (run : Verify.resolve env x σ target = some (sig,fs)) : Values env sig.retVals := by
  cases target <;> unfold Verify.resolve at run
  · obtain ⟨_,get,eq⟩ := option_bind_some run; cases eq; exact ok.funcs _ _ get
  case extern =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,get,eq⟩ := option_bind_some run; cases eq; exact ok.external _ _ get
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,get,run⟩ := option_bind_some run
    try obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact ok.sigs _ _ get

theorem Links.child (ok : Links env) (run : Verify.child env fn = some sig) :
    Values env sig.retVals := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ok.funcs _ _ get

theorem Valid.outputs {ds es σ q} (good : Valid env x) (ok : Values env sig.retVals)
    (run : Verify.outputs x sig ds es σ q = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨b,fr,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨_,_,last⟩ := option_bind_some run
  apply Valid.caps _ last
  refine Valid.binds ?_ bind ?_
  · exact good.fresh (y := b) fr
  intro v mem
  obtain ⟨_,get⟩ := atMember mem
  rw [List.getElem?_map] at get
  rename_i n
  cases atN : sig.retVals[n]? <;> rw [atN] at get <;> cases get
  exact substVal _ (ok _ (List.mem_of_getElem? atN))

theorem Valid.caller {target vs cs ds es σ q} (good : Valid env x) (ok : Links env)
    (run : Verify.caller env x target vs cs ds es σ q = some y) : Valid env y := by
  obtain ⟨⟨_,_⟩,resolve,run⟩ := option_bind_some run
  obtain ⟨b,ins,out⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,ins⟩ := option_bind_some ins
  apply Valid.outputs _ (ok.resolve resolve) out
  exact good.consume (y := b) ins

end


section
open SoundnessMemPack.Transfer
variable {arms : List Arm} {op : NarrowCond} {n : Nat}

def Arms (env : Env) (arms : List Arm) := ∀ a ∈ arms, Ports env a.vs

theorem armOfPorts {vs ts cs us q a} (run : armOf vs ts cs us q = some a)
    (vals : Values env ts) : Ports env a.vs := by
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  exact fun _ m => vals _ (List.of_mem_zip m).2

theorem Valid.openArms {k ps pv tag slots tok specs} (good : Valid env x)
    (idx : index p = some env) (verified : verifyProg p = .ok ())
    (run : Verify.openArms env x k ps pv tag slots tok specs = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  obtain ⟨pd,get,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨deps,o,z⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
  refine ⟨good.packIn inp,?_⟩
  intro a m
  obtain ⟨⟨arm,s⟩,mem,step⟩ := mapAt map m
  have ok := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm (List.of_mem_zip mem).1
  let finish := fun (args : List V × List V × List C) => do
    guard (s.valDsts.length == args.1.length)
    armOf (s.valDsts ++ s.zeroWitDsts) (args.1 ++ args.2.1) s.capDsts args.2.2 s.binders
  have norm : (Opening.projectArm env arm ps s.binders deps o >>= finish) = some a := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨_,_,_⟩,proj,run⟩ := option_bind_some norm
  obtain ⟨_,_,bind⟩ := option_bind_some run
  obtain ⟨left,right⟩ := armValues ok proj
  exact armOfPorts bind (fun _ m => (List.mem_append.mp m).elim (left _) (right _))

theorem flatMember {α : Type} {v : α} {xs : List (List α)} (h : v ∈ xs.flatten) :
    ∃ ys ∈ xs, v ∈ ys := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [List.flatten_cons] at h
    rcases List.mem_append.mp h with m | m
    · exact ⟨a,.head _,m⟩
    obtain ⟨ys,hy,hv⟩ := ih m
    exact ⟨ys,.tail _ hy,hv⟩

theorem Valid.matchArms {k r o c specs} (good : Valid env x)
    (idx : index p = some env) (sc : schemaOK env = true)
    (run : Verify.matchArms env x k r o c specs = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨cl,get,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  · obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
    refine ⟨good.use use,?_⟩
    intro a m
    obtain ⟨⟨_,_⟩,_,step⟩ := mapAt map m
    obtain ⟨_,_,bind⟩ := option_bind_some step
    exact armOfPorts bind .nil
  · obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
    refine ⟨good,?_⟩
    intro a m
    obtain ⟨⟨ds,arm⟩,ma,step⟩ := mapAt map m
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨vs,each,eq⟩ := option_bind_some step; cases eq
    intro v hv
    obtain ⟨_,mem,hit⟩ := flatMember hv
    obtain ⟨⟨⟨_,_⟩,f⟩,mf,run⟩ := mapAt each mem
    obtain ⟨⟨_,_⟩,field,eq⟩ := option_bind_some run; cases eq
    obtain ⟨first,last⟩ := fields idx sc get (List.of_mem_zip ma).2 (List.of_mem_zip mf).2 field
    rcases List.mem_cons.mp hit with rfl|hit
    · exact first
    cases List.mem_singleton.mp hit; exact last
  cases run

end


section
open SoundnessMemPack.Transfer

theorem pair {a b : Arm} (l : Ports env a.vs) (r : Ports env b.vs) : Arms env [a,b] := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact l
  cases List.mem_singleton.mp m; exact r

theorem portsCons {z : Nat × V} {xs} (val : Good env z.2) (tail : Ports env xs) :
    Ports env (z::xs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact val
  exact tail _ m

theorem portsNil : Ports env [] := fun _ h => nomatch h

theorem Valid.narrow {n arms} (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : NarrowCond) (run : Verify.narrow env x n op = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  cases op <;> unfold Verify.narrow at run
  case brOpenPack => exact good.openArms idx verified run
  case brMatch => exact good.matchArms idx sc run
  case brHasFeat => cases run; exact ⟨good,pair portsNil portsNil⟩
  case brSwitch =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,fun _ m => by rw [(List.mem_replicate.mp m).2]; exact portsNil⟩
  case brSpawn =>
    obtain ⟨_,spawned,eq⟩ := option_bind_some run; cases eq
    iterate 5 obtain ⟨_,_,spawned⟩ := option_bind_some spawned
    cases spawned
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  case brLtIdx =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨b,fr,run⟩ := option_bind_some run
    obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
    refine ⟨Valid.binds ?_ bind (.cons True.intro (.cons True.intro (.cons True.intro .nil))),?_⟩
    · have h := good.fresh fr; split <;> exact h
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact portsCons True.intro portsNil
    rcases List.mem_cons.mp m with rfl|m
    · exact portsNil
    cases List.mem_singleton.mp m
    exact portsCons True.intro portsNil
  case brPoolCastPod =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    have ok := canonical (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)).1).1).2
    exact ⟨good,pair (portsCons ok (portsCons True.intro portsNil)) portsNil⟩
  case brTakeBytes =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro (portsCons True.intro portsNil)) portsNil⟩
  case brUnconsLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    all_goals exact ⟨good,pair (portsCons True.intro portsNil)
      (portsCons True.intro (portsCons True.intro portsNil))⟩
  case brAllocCell =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro (portsCons True.intro (portsCons True.intro portsNil))) portsNil⟩
  case brNz =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
      exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
    all_goals cases run <;> exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  case brAdj =>
    iterate 2
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩

end


section
open SoundnessMemPack.Transfer
private abbrev collect := FuncTypes.collect
private abbrev collectArms := FuncTypes.collectArms
private abbrev record := FuncTypes.record
private abbrev appendSlots {α} : Array (Option α) → Array α → Nat → Array α := FuncTypes.appendSlots

private theorem nextSlot {α} (a : Array (Option α)) (b : Array α) (n) :
    appendSlots a b (n+1) = appendSlots a (match a[a.size-(n+1)]? with
      | some (some v) => b.push v | _ => b) n := by rfl
private abbrev recordArm := FuncTypes.recordArm

def TableOk (env : Env) (a : Array V) := ∀ (j : Nat) v, a[j]? = some v → Good env v
def Slots (env : Env) (a : Array (Option V)) := ∀ (j : Nat) v, a[j]? = some (some v) → Good env v

theorem Valid.slots (good : Valid env x) : Slots env x.vs := by
  intro j v hit
  apply good j
  rw [Ctx.val,Array.getD_eq_getD_getElem?,hit]; rfl

theorem validSlots (ok : Slots env x.vs) : Valid env x := by
  intro j v hit
  rw [Ctx.val,Array.getD_eq_getD_getElem?] at hit
  cases h : x.vs[j]? <;> rw [h] at hit <;> cases hit
  exact ok _ _ h

theorem TableOk.push {a v} (ok : TableOk env a) (val : Good env v) : TableOk env (a.push v) := by
  intro j u hit
  have lt := (Array.getElem?_eq_some_iff.mp hit).elim fun h _ => h
  rw [Array.size_push] at lt
  rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; exact lt)] at hit
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [Array.getElem_push_lt l] at hit
    exact ok _ _ ((Array.getElem?_eq_getElem l).trans hit)
  rw [Array.getElem_push_eq] at hit; cases hit; exact val

theorem appended {a b} (ok : Slots env a) (start : TableOk env b) (n) :
    TableOk env (appendSlots a b n) := by
  induction n generalizing b with
  | zero => exact start
  | succ n ih =>
    rw [nextSlot]
    apply ih
    split
    · rename_i h; exact start.push (ok _ _ h)
    exact start

theorem recorded (ok : TableOk env ft.vs) (xs : Valid env x) :
    TableOk env (record ft x).vs := appended xs.slots ok _

theorem recordedArms {arms} (ok : TableOk env ft.vs) (xs : Arms env arms) :
    TableOk env (arms.foldl recordArm ft).vs := by
  induction arms generalizing ft with
  | nil => exact ok
  | cons a arms ih =>
    rw [List.foldl_cons]
    apply ih _ (fun b m => xs b (.tail _ m))
    have push (vs : ValPorts) (start : Array V) (good : Ports env vs) (prev : TableOk env start) :
        TableOk env (vs.foldl (fun v i => v.push i.2) start) := by
      induction vs generalizing start with
      | nil => exact prev
      | cons x xs ih => exact ih _ (fun _ m => good _ (.tail _ m)) (prev.push (good x (.head _)))
    change TableOk env (if a.shared then ft else
      ⟨a.vs.foldl (fun v i => v.push i.2) ft.vs,a.cs.foldl (fun v i => v.push i.2) ft.cs⟩).vs
    split
    · exact ok
    exact push _ _ (xs _ (.head _)) ok

theorem Slots.set {a j val} (ok : Slots env a) (good : ∀ v, val = some v → Good env v) :
    Slots env (a.setIfInBounds j val) := by
  intro k v h
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · exact good _ (Option.some.inj h)
    cases h
  exact ok _ _ h

theorem Valid.unwind (good : Valid env x) (scope prev) : Valid env (x.unwind scope prev) := by
  have undo (es : List Edit) (a : Ctx.Arrays) (ok : Slots env a.1) :
      Slots env (es.foldl Ctx.restore a).1 := by
    induction es generalizing a with
    | nil => exact ok
    | cons hd tl ih =>
      rw [List.foldl_cons]
      apply ih
      cases hd with
      | val => exact ok.set (fun _ h => nomatch h)
      | cap => exact ok
  exact validSlots (undo x.undo (x.vs,x.cs) good.slots)

end


section

theorem Valid.reserve {a} (good : Valid env x) (run : Verify.reserve x a = some y) :
    Valid env y := by
  unfold Verify.reserve at run
  split at run
  · cases run; exact good
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  apply validSlots
  dsimp only
  suffices ∀ (ps : ValPorts) (vs out : Array (Option V)), Slots env vs →
      ps.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) vs = some out →
      Slots env out from this _ _ _ good.slots bind
  intro ps
  induction ps with
  | nil => intro vs out ok eq; cases eq; exact ok
  | cons z ps ih =>
    intro vs out ok run
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq
    refine ih _ _ ?_ tail
    intro j v hit
    have lt := (Array.getElem?_eq_some_iff.mp hit).elim fun h _ => h
    rw [Array.getElem?_eq_getElem lt] at hit
    rw [Array.size_push] at lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · rw [Array.getElem_push_lt l] at hit
      exact ok _ _ ((Array.getElem?_eq_getElem l).trans hit)
    rw [Array.getElem_push_eq] at hit; cases hit

theorem Valid.activate {a : Arm} (good : Valid env x) (ports : Ports env a.vs)
    (run : Verify.activate x a = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨b,move,eq⟩ := option_bind_some run
  have before : Valid env b := by
    refine fold ?_ move ?_
    · exact good
    intro d _ _ _ g h
    obtain ⟨⟨_,_⟩,tk,eq⟩ := option_bind_some h
    cases eq; exact g.take tk
  have vals {α} (f : Ctx → α → Ctx) (vs : List α)
      (step : ∀ a ∈ vs, ∀ b, Valid env b → Valid env (f b a))
      (b : Ctx) (prev : Valid env b) : Valid env (vs.foldl f b) := by
    induction vs generalizing b with
    | nil => exact prev
    | cons hd tl ih => exact ih (fun z m => step z (.tail _ m)) _ (step _ (.head _) _ prev)
  cases eq
  apply vals
  · intro z _ _ g; exact g
  apply vals _ _ _ _ before
  intro z mem b g
  apply validSlots
  exact g.slots.set (fun v h => by cases h; exact ports _ mem)

theorem Valid.complete {target vs cs wits} (good : Valid env x)
    (run : Verify.complete x target vs cs wits = some y) : Valid env y := by
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  iterate 2 obtain ⟨_,_,tr⟩ := option_bind_some tr
  exact good.consume tr

end


section

private def Check (env : Env) (e : Expr) := ∀ (t : FuncTypes) x (u : FuncTypes) y,
  TableOk env t.vs → Valid env x → collect env t x e = some (u,y) → TableOk env u.vs ∧ Valid env y

private def CheckArms (env : Env) (es : List Expr) := ∀ (t : FuncTypes) x (u : FuncTypes) y arms,
  TableOk env t.vs → Valid env x → Arms env arms → collectArms env t x es arms = some (u,y) →
  TableOk env u.vs ∧ Valid env y

private theorem check (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (links : Links env) (e : Expr) : Check env e := by
  apply Expr.rec (motive_1 := Check env) (motive_2 := CheckArms env)
  · intro op e ih t x u y start good run
    obtain ⟨_,step,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) (good.instr idx verified sc op step) run
  · intro k vs ids ds es σ q e ih t x u y start good run
    obtain ⟨_,call,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) (good.caller links call) run
  · intro r c vs ids q e ih t x u y start good run
    obtain ⟨⟨cap,z⟩,tk,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,child,run⟩ := option_bind_some run
    obtain ⟨_,out,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) ((good.take tk).outputs (links.child child) out) run
  · intro j vs ids q body cont ih next t x u y start good run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,body,run⟩ := option_bind_some run
    have port := Valid.ports (env := env) (run := bind) (by exact good)
    obtain ⟨table,valid⟩ := ih _ _ _ _ (recorded start good) port body
    refine next _ _ _ _ table ?_ run
    exact valid.unwind _ _
  · intro vs ids w ds es q body ih t x u y start good run
    obtain ⟨b,hc,run⟩ := option_bind_some run
    obtain ⟨_,port,run⟩ := option_bind_some run
    refine ih _ _ _ _ (recorded start good) (Valid.ports ?_ port) run
    exact good.complete (y := b) hc
  · intro cond arms ih t x u y start good run
    obtain ⟨⟨b,specs⟩,hn,run⟩ := option_bind_some run
    obtain ⟨_,res,run⟩ := option_bind_some run
    obtain ⟨ok,sa⟩ := good.narrow idx verified sc cond hn
    have table := recordedArms (recorded (recorded start good) ok) sa
    exact ih _ _ _ _ _ table (fold ok res (fun _ _ _ _ g h => g.reserve h)) sa run
  · intro _ _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro t x u y specs start good sa run
    cases specs <;> cases run
    exact ⟨start,good⟩
  · intro e es ih rest t x u y specs start good sa run
    cases specs with
    | nil => cases run
    | cons a more =>
      obtain ⟨_,act,run⟩ := option_bind_some run
      obtain ⟨⟨_,_⟩,body,run⟩ := option_bind_some run
      obtain ⟨table,valid⟩ := ih _ _ _ _ start (good.activate (sa _ (.head _)) act) body
      exact rest _ _ _ _ more table (valid.unwind x.toScope x.undo) (fun _ m => sa _ (.tail _ m)) run

end


section
open SoundnessMemPack.Transfer

theorem built {f} (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (links : Links env) (build : FuncTypes.build env f = some ft) :
    TableOk env ft.vs := by
  obtain ⟨_,_,build⟩ := option_bind_some build
  obtain ⟨_,bind,build⟩ := option_bind_some build
  obtain ⟨_,push,build⟩ := option_bind_some build
  obtain ⟨⟨_,_⟩,run,build⟩ := option_bind_some build
  obtain ⟨_,_,eq⟩ := option_bind_some build; cases eq
  have good := Valid.ports (env := env) (run := bind) (by intro j v hit; cases hit)
  exact (check idx verified sc links f.body _ _ _ _ (by intro j v hit; cases hit)
    (good.bindCap push) run).1

theorem collected (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (col : collectProgTypes p = some types) (k)
    (hit : types.get k = some ft) : TableOk env ft.vs := by
  rw [collectProgTypes,idx] at col
  have ok := links idx verified
  suffices ∀ (fs : List Func) (init : ProgTypes), (init.get k = some ft → TableOk env ft.vs) →
      fs.foldlM (fun t f => do return t.put f.id (← FuncTypes.build env f)) init = some types →
      TableOk env ft.vs from this p.funcs .nil (by
        intro h
        have nil (i n : Nat) : Table.read (α := FuncTypes) i n .nil = none := by cases n <;> rfl
        unfold Table.get at h
        rw [nil] at h; cases h) col
  intro fs
  induction fs with
  | nil => intro init old eq; cases eq; exact old hit
  | cons f fs ih =>
    intro init old run
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,build,eq⟩ := option_bind_some step; cases eq
    refine ih _ ?_ tail
    intro get
    by_cases same : k = f.id
    · rw [same,Table.get_put_same] at get
      cases get; exact built idx verified sc ok build
    rw [Table.get_put_ne _ _ same] at get; exact old get


end
end SoundnessControl.ClosureRows
namespace SoundnessControl
open Verify TypeReplay
variable {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
  {t : ThreadState} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
  {env : Env} {g : ConcGhost} {a : ThreadGhost} {ft : FuncTypes}
  {x y : Ctx} {i : Inst}

namespace Entry
open Transfer Output
variable {f : Func} {zs : List RawVal} {rs : List Nat} {spent fw : WorldPerm}

def entered (t : ThreadState) (f : Func) (zs : List RawVal) (d : RegDep t.acqView) :
    ThreadState :=
  {tid := t.tid, funcId := f.id, expr := f.body,
   regs := writes .empty (f.paramVals.map Prod.fst) zs,
   frameId := t.nextFrameId, nextFrameId := t.nextFrameId+1,
   callStack := t.callStack, stackUsed := t.stackUsed, curView := t.curView,
   acqView := t.acqView, deps := d, relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}

def Bound (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState)
    (i : Inst) (f : Func) (zs : List RawVal) (d : RegDep t.acqView) :=
  ∀ r v, (r,v) ∈ f.paramVals → Holds p g s i t.curView (entered t f zs d).regs d r v

theorem zipped (ps : ValPorts) : (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,ih]

theorem bind (nd : (f.paramVals.map Prod.fst).Nodup)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView i
      (f.paramVals.map Prod.snd) zs (rs.map t.effView)) :
    (f.paramVals.map Prod.fst).length = zs.length ∧
    Bound p g s t i f zs (t.deps.jump (f.paramVals.map Prod.fst) rs) := by
  rw [jump]
  obtain ⟨len,ok⟩ := writeResults (s := s) (g := g) (rs := rs) t.deps (startDeps t.deps) .empty
    (ds := f.paramVals.map Prod.fst) (by rw [List.length_map,List.length_map]) nd vals
  rw [zipped] at ok
  exact ⟨len,ok⟩

theorem sameGet {acq} (d b b' : RegDep acq) (ds rs : List Nat) (r)
    (same : b.get r = b'.get r) :
    (returned d b ds rs).get r = (returned d b' ds rs).get r := by
  induction ds generalizing rs b b' with
  | nil => exact same
  | cons x ds ih =>
    cases rs with
    | nil => exact same
    | cons y rs =>
      apply ih (b.set x (d.get y) (d.get_le y)) (b'.set x (d.get y) (d.get_le y)) rs
      by_cases eq : r = x
      · subst r; rw [RegDep.get_set,RegDep.get_set]
      rw [RegDep.get_other _ eq,RegDep.get_other _ eq,same]

theorem inFst {ps : ValPorts} {y ty} (m : (y,ty) ∈ ps) : y ∈ ps.map Prod.fst := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem self {x y v n l u ps r}
    (params : f.paramVals = (x,v)::(y,.isOne n l u)::ps)
    (nd : (f.paramVals.map Prod.fst).Nodup)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView i
      (f.paramVals.map Prod.snd) zs ((r::r::rs).map t.effView)) :
    (f.paramVals.map Prod.fst).length = zs.length ∧
    Bound p g s t i f zs (t.deps.jump (x::ps.map Prod.fst) (r::rs)) := by
  obtain ⟨len,ok⟩ := bind (s := s) (g := g) nd vals
  refine ⟨len,?_⟩
  intro k ty m
  obtain ⟨z,get,sat,vis⟩ := ok k ty m
  refine ⟨z,get,sat,?_⟩
  rw [jump,params,List.map_cons,List.map_cons] at vis
  rw [jump]
  by_cases eq : k = y
  · subst k
    rw [params] at nd m
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e|m
    · exact False.elim (ne (List.mem_cons.mpr (.inl (show x = y from congrArg Prod.fst e.symm))))
    rcases List.mem_cons.mp m with e|m
    · cases e; exact ValVisible.of_noDep rfl vis
    exact False.elim ((List.nodup_cons.mp nd).1 (inFst m))
  let b := (startDeps t.deps).set x (t.deps.get r) (t.deps.get_le r)
  have same := sameGet t.deps (b.set y (t.deps.get r) (t.deps.get_le r)) b
    (ps.map Prod.fst) rs k (RegDep.get_other _ eq _ _)
  change ValVisible _ _ _ _ _ _ _ (t.curView.join ((returned t.deps
    (b.set y (t.deps.get r) (t.deps.get_le r)) (ps.map Prod.fst) rs).get k)) _ _ at vis
  rw [same] at vis; exact vis

theorem start {d : RegDep t.acqView} (len : (f.paramVals.map Prod.fst).length = zs.length) :
    (do
      let u ← Conc.startThread t.tid f zs
      return {u with
        frameId := t.nextFrameId,nextFrameId := t.nextFrameId+1,
        callStack := t.callStack,stackUsed := t.stackUsed,curView := t.curView,
        acqView := t.acqView,deps := d,relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}) = some (entered t f zs d) := by
  rw [Conc.startThread,bindVals _ len]; rfl


variable {j : Inst} {σ : CallSubst} {sig : FuncSig} {target : CallTarget}
  {rest : WorldPerm} {ks : List Nat}

theorem lit {Γ c} (idx : index p = some env) (ok : validC env Γ c = true) : Literal p c := by
  rw [← (index_sound idx).prog]
  have yes := (Bool.and_eq_true_iff.mp ok).2
  cases c <;> try trivial
  case' reclaim pr _ _ _ _ mode => cases pr <;> try contradiction
  case' mem mode => skip
  all_goals
      cases mode <;> try trivial
      intro nc
      rcases (Bool.or_eq_true ..).mp (Bool.and_eq_true_iff.mp yes).2 with eq | copy
      · exact of_decide_eq_true eq
      exact False.elim (Bool.false_ne_true (nc.symm.trans copy))

structure Args (p : Prog) (g : ConcGhost) (s : ConcState) (env : Env) (t : ThreadState)
    (sig : FuncSig) (i : Inst) (rs : List Nat) (spent : WorldPerm) : Prop where
  valid : validSig env sig = true
  read : ∃ zs, rs.mapM t.regs.find? = some zs ∧ RetSpec.ValMatches p s.heap g.log g.pools g.atoms
    t.curView i sig.paramVals zs (rs.map t.effView)
  caps : Caps p g s.heap t.tid t.frameId t.curView i sig.paramCaps spent (some (ChildAt env s g))

structure Split (p : Prog) (types : ProgTypes) (s : ConcState) (t : ThreadState) (env : Env)
    (g : ConcGhost) (a : ThreadGhost) (ft : FuncTypes) (i : Inst) (y : Ctx) (spent rest : WorldPerm) :
    Prop where
  names : y.names = a.ctx.names
  op : PCM.op spent rest = some a.frameWorld
  act : ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
    t.curView t.effView t.hwStack {a.toActivation with inst := i,ctx := y,frameWorld := rest}
  hm : HandleMatches env s g.threads {a.toActivation with inst := i,ctx := y,frameWorld := rest}
  ctrl : ControlMatches env a.func ft y i t.joins t.joinLoops t.loopTarget

theorem inputsOk (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i) (valid : validSig env sig = true)
    (run : inputs a.ctx sig rs ks σ = some y) :
    instantiates a.ctx.names sig.quant σ = true ∧ InstAgreesSubst i σ sig.quant (pull i σ) ∧
    ∃ spent rest, Split p types s t env g a ft i y spent rest ∧ Args p g s env t sig (pull i σ) rs spent := by
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  obtain ⟨cs,sub,con⟩ := option_bind_some run
  obtain ⟨inst,args⟩ := Bool.and_eq_true_iff.mp (passed guarded)
  obtain ⟨rel,agree⟩ := Complete.instantiate ready.total inst
  obtain ⟨_,_,_,ok,_⟩ := sigInfo valid
  have ord (c) (m : c ∈ cs) : c.allowedInSig = true := by
    obtain ⟨d,mem,eq⟩ := (subMem sub).2 c m
    have old := (ok d mem).1
    cases d <;> rw [CallSubst.substCap] at eq
    all_goals
      try obtain ⟨_,_,eq⟩ := option_bind_some eq
      cases eq; exact old
  obtain ⟨spent,rest,caps,op,body,hm,ctrl⟩ := ready.suspend act.idx act.ty con ord
  obtain ⟨zs,read,vals⟩ := ready.readings args
  exact ⟨inst,agree,spent,rest,⟨(splitEdit con).2.1,op,body,hm,ctrl⟩,valid,
    ⟨zs,read,(values (g := g) rel).mp vals⟩,
    Caps.back rel sub (fun _ m => .inl (lit act.idx (ok _ m).2)) caps⟩

structure Plan (p : Prog) (s : ConcState) (g : ConcGhost) (env : Env) (t : ThreadState)
    (target : CallTarget) (rs : List Nat) (sig : FuncSig) (σ : CallSubst)
    (i : Inst) (spent : WorldPerm) (f : Func) (j : Inst) (zs : List RawVal)
    (d : RegDep t.acqView) : Prop where
  run : Conc.enter p s.heap t target rs = some (entered t f zs d)
  lookup : p.lookupFunc? f.id = some f
  vals : Bound p g s t j f zs d
  realizes : j.RealizesQuant f.quant
  caps : Caps p g s.heap t.tid t.frameId t.curView j (f.paramCaps.map Prod.snd)
    spent (some (ChildAt env s g))
  retVals : f.retVals = sig.retVals
  retCaps : f.retCaps = sig.retCaps
  ex : f.quant.existsQuant = sig.quant.existsQuant
  agree : InstAgreesSubst i σ sig.quant j

def Planned (p : Prog) (s : ConcState) (g : ConcGhost) (env : Env) (t : ThreadState)
    (target : CallTarget) (rs : List Nat) (sig : FuncSig) (σ : CallSubst)
    (i : Inst) (spent : WorldPerm) :=
  ∃ f j zs d, Plan p s g env t target rs sig σ i spent f j zs d


variable {d : RegDep t.acqView}
theorem Plan.activate (act : Active p types s c t env g a ft)
    (plan : Plan p s g env t target rs sig σ i spent f j zs d)
    (op : PCM.op (.stackTopPerm t.tid t.nextFrameId) spent = some fw) :
    ∃ x ft', types.get f.id = some ft' ∧ CheckedExpr env f ft' x f.body ∧
      (∃ z, verifyExpr env f x f.body = some z) ∧
      ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.nextFrameId f.id
        (entered t f zs d).regs t.curView (entered t f zs d).effView [] ⟨f,x,j,fw⟩ ∧
      HandleMatches env s g.threads ⟨f,x,j,fw⟩ ∧
      ControlMatches env f ft' x j .empty .empty none := by
  obtain ⟨ft',x,get,entry,agreement,trace,run⟩ := verifyProg_entry_agrees act.wf.verified
    act.wf.collected act.idx (List.mem_of_find?_eq_some plan.lookup)
  obtain ⟨_,wf,joins,loop,vals,vc,cc,inc,k,perm⟩ := context entry
  have valid := (signatures act.idx act.wf.verified).1 f.id f
    ((index_functions act.idx _).trans plan.lookup)
  obtain ⟨_,_,_,ok,_⟩ := sigInfo valid
  have ord : ∀ c ∈ f.paramCaps.map Prod.snd, c.allowedInSig = true := fun _ m => (ok _ m).1
  have moved := plan.caps.moveTo (tid' := t.tid) (frame' := t.nextFrameId) act.idx act.wf.verified
    (fun _ m => movable (ord _ m))
  have caps : Caps p g s.heap t.tid t.nextFrameId t.curView j
      (.stackTop 0 0 :: f.paramCaps.map Prod.snd) fw (some (ChildAt env s g)) := by
    refine ⟨.cons (.flat rfl trivial trivial trivial) moved.resources op,?_,?_⟩
    · intro c m; cases m with
      | head => trivial
      | tail _ m => exact moved.linked _ m
    intro c m; cases m with
    | head => trivial
    | tail _ m => exact moved.handles _ m
  have cap := caps.perm (perms perm).symm
  refine ⟨x,ft',get,trace,run,?_,(Transfer.handles act.idx).mpr cap.handles,
    .empty valid inc plan.realizes joins loop⟩
  refine ⟨plan.lookup,⟨ft',get,agreement⟩,wf,vc,cc,plan.realizes,
    fun _ _ hit => plan.vals _ _ (vals _ _ hit),cap.resources,
    fun _ _ hit => cap.linked _ (memCaps.mpr ⟨_,hit⟩),?_,?_,?_⟩
  · intro l n sv hit
    cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
    | head => rfl
    | tail _ m => cases ord _ m
  · intro l c a b n m al prev next hit
    cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
    | tail _ m => cases ord _ m
  intro d loc n hit; cases d <;> cases hit

theorem code {xs : List (FuncId × PhysAddr)} {k} {w : UInt64}
    (nd : (xs.map Prod.snd).Nodup) (hit : xs.lookup k = some w.toNat) :
    (xs.find? fun x => x.2 == w.toNat).map Prod.fst = some k := by
  induction xs with
  | nil => cases hit
  | cons z zs ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    dsimp only [List.lookup] at hit
    rw [List.find?_cons]
    split at hit
    · rename_i eq
      cases Nat.beq_eq.mp eq
      cases hit
      dsimp only; rw [nat_beq_self]; rfl
    split
    · rename_i eq
      exfalso
      have mem := Output.lookupIn hit
      apply ne
      change b ∈ zs.map Prod.snd
      rw [show b = w.toNat from Nat.beq_eq.mp eq]
      exact mem_map_of_mem Prod.snd mem
    exact ih nd hit


theorem schema (act : Active p types s c t env g a ft) : schemaOK env = true := by
  have h := act.wf.verified
  rw [verifyProg,act.idx] at h
  dsimp only at h
  cases sc : schemaOK env with
  | true => rfl
  | false => rw [sc] at h; cases h

section Receiver
variable {pr : PoolRef} {sid idx ty k codeId ep pa pb : Nat} {xs : List (PoolRef × Nat)}
  {ps args : List PoolRef} {cl : ContainerLayout} {reps : List SlotRep} {pd : PackDecl}
  {impl : FuncSig} {l off pid : Nat} {qs : List Nat}

theorem rawCode {v w} (act : Active p types s c t env g a ft)
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (el : SoundnessMemPack.Transfer.Element p g s.heap 0 0 v false l off (.pack k [] reps) w) :
    ∃ (word : UInt64) (f : Func), word.toNat < p.wordWidth.maxAddr ∧ s.heap.raw.readBytes l off p.wordWidth.byteWidth = some (encodeWidth p.wordWidth.intWidth word) ∧
      Conc.codeId s.heap.raw word = some f.id ∧ p.lookupFunc? f.id = some f ∧
      signature f = impl ∧ reps.length = 1 := by
  generalize eq : ElemTy.pack k ([] : List Nat) reps = et at el
  cases el with
  | bits | data => cases eq
  | pack _ sat _ _ _ count wr rd _ _ =>
    cases eq
    cases Option.some.inj (spec.pack.symm.trans sat.decl)
    obtain ⟨q,zs,cs,arm⟩ := spec.packArm
    have shape := (Static.pack_valid act.idx (SoundnessMemPack.checkedPacks act.idx act.wf.verified)
      ((index_packs act.idx _).trans sat.decl)).1
    have one : pd.slotCount = 1 := by
      unfold packShape at shape
      rw [arm] at shape
      cases h : pd.disc <;> rw [h] at shape <;> first | exact (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp shape).1).symm | cases shape
    have hit := sat.arm
    rw [arm] at hit
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans hit)
    cases List.mem_singleton.mp mem
    obtain ⟨past,_,pay,_⟩ := sat.payload
    dsimp only [List.map] at pay
    generalize vals : _root_.LambekSpec.PackEntry.slotVals _ = vs at pay wr
    cases pay with
    | cons hd tl =>
      rename_i z tail
      cases z <;> try contradiction
      rename_i word
      obtain ⟨f,look,_,addr,fn⟩ := hd
      have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
      refine ⟨word,f,(heap.code.bounds _ (Output.lookupIn addr)).2,?_,code heap.code.values addr,look,Option.some.inj (fn.symm.trans spec.implGet),count.trans one⟩
      rw [one] at count
      rw [count,Nat.one_mul] at rd
      cases reps with
      | nil => cases count
      | cons rep more =>
        cases more with
        | cons => cases count
        | nil =>
          obtain ⟨a,wordEq,wr⟩ := option_bind_some wr
          obtain ⟨b,rest,wr⟩ := option_bind_some wr
          cases tail <;> cases rest
          cases wr
          have same : a = word := by
            cases rep <;> rw [RawHeap.slotWord] at wordEq <;> try contradiction
            all_goals split at wordEq <;> cases wordEq <;> rfl
          rw [same,List.append_nil] at rd; exact rd


theorem load {r} (act : Active p types s c t env g a ft)
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (back : PoolPtrBacked p s.heap g.pools g.atoms g.log pid ⟨l,off,off+cl.byteSize⟩
      (.data ty qs) t.curView)
    (live : PoolLive g.pools pid)
    (writes : ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le t.curView) :
    ∃ (word : UInt64) (f : Func), word.toNat < p.wordWidth.maxAddr ∧ s.heap.readBytesAtView (t.effView r) l off p.wordWidth.byteWidth = some (encodeWidth p.wordWidth.intWidth word) ∧
      Conc.codeId s.heap.raw word = some f.id ∧ p.lookupFunc? f.id = some f ∧
      signature f = impl := by
  have els : ∃ w, SoundnessMemPack.Transfer.Elements p g s.heap 0 0 t.curView false
      ⟨l,off,off+cl.byteSize⟩ (.data ty qs) w := by
    rcases live with eq|⟨pe,get,alive⟩
    · exact ⟨_,(back.static eq).2.1⟩
    have read := back.dynamic pe get alive
    cases m : pe.mode <;> rw [m] at read
    · rw [View.le_iff_join_eq.mp (writes pe get m)] at read
      exact ⟨_,read.2.2.1⟩
    obtain ⟨w,ok,_⟩ := read.1; exact ⟨w,ok⟩
  obtain ⟨w,vis⟩ := els
  have size : (ElemTy.data ty qs).byteSize? p.wordWidth p.schema = some cl.byteSize := by
    rw [ElemTy.byteSize?,spec.layout]; rfl
  have el := SoundnessMemPack.Transfer.singleton size spec.pos rfl vis
  cases el with
  | data get _ disc arm fields =>
    cases Option.some.inj (spec.layout.symm.trans get)
    rw [spec.disc] at disc
    cases disc
    obtain ⟨rest,tags,head⟩ := spec.headField
    rw [head] at arm
    cases arm
    cases fields with
    | cons res hd _ _ =>
      cases res
      obtain ⟨word,f,small,read,addr,lookup,eq,count⟩ := rawCode act spec hd
      refine ⟨word,f,small,?_,addr,lookup,eq⟩
      have lay := Static.layout_of_get act.idx (schema act) ((index_layouts act.idx _).trans spec.layout)
      have sel : listGet cl.arms 0 = some ⟨⟨0,.pack k [] reps⟩::rest,tags⟩ := by rw [head]; rfl
      obtain ⟨n,ok,_,bd⟩ := SoundnessMemPack.fieldGeometry (layout_arm lay sel).1 (k := 0) rfl
      have sz := ok.size
      rw [index_sizeOfElem act.idx] at sz
      change some (reps.length * p.wordWidth.byteWidth) = some n at sz
      change 0 + n ≤ cl.byteSize at bd
      rw [Nat.zero_add] at bd
      rw [count,Nat.one_mul] at sz; cases sz
      have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
      have le : t.curView.le (t.effView r) := View.left _ _
      exact ((back.mono le).read heap.consistent live (Nat.le_refl off)
        (Nat.add_le_add_left bd off) (fun pe g m => View.trans (writes pe g m) le)).trans read


theorem uniqueSig (ok : validSig env sig = true) :
    sig.quant.forallNoms.pool.Nodup ∧ sig.quant.forallPos.Nodup := by
  unfold validSig at ok
  have someRun {x : Option Unit} (h : x.isSome = true) : ∃ v, x = some v := by
    cases x <;> first | exact ⟨_,rfl⟩ | cases h
  obtain ⟨_,run⟩ := someRun ok
  obtain ⟨_,sc,run⟩ := option_bind_some run
  obtain ⟨_,gd,_⟩ := option_bind_some run
  obtain ⟨names,pos⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1
  unfold FuncQuant.scope? at sc
  split at sc <;> cases sc
  iterate 4 obtain ⟨names,_⟩ := Bool.and_eq_true_iff.mp names
  exact ⟨SoundnessMemPack.Opening.nodup (Bool.and_eq_true_iff.mp names).2,
    SoundnessMemPack.Opening.nodup pos⟩

theorem poolAt {xs : List (Nat × PoolRef)} {n v j}
    (nd : (xs.map Prod.fst).Nodup) (get : listGet xs j = some v)
    (key : listGet (xs.map Prod.fst) j = some n) : xs.lookup n = some v.2 := by
  induction xs generalizing j with
  | nil => cases j <;> cases get
  | cons x xs ih =>
    cases j with
    | zero =>
      cases get; cases key
      dsimp only [List.lookup]; rw [nat_beq_self]
    | succ j =>
      have ne : (n == x.1) = false := Bool.eq_false_iff.mpr fun e =>
        (List.nodup_cons.mp nd).1 (Nat.beq_eq.mp e ▸
          List.mem_of_getElem? ((listGet_eq _ j).symm.trans key))
      dsimp only [List.lookup]; rw [ne]
      exact ih (List.nodup_cons.mp nd).2 get key

def Ties (σ : CallSubst) (bs : List (PoolRef × Nat)) :=
  bs.all (fun (q,k) => (listGet σ.pools k).any fun z => decide (z.2 = q)) = true

theorem envPool {Γ bs r n e} (ok : validSig env sig = true)
    (inst : instantiates Γ sig.quant σ = true) (ties : Ties σ bs)
    (mem : (r,n) ∈ bs) (hit : listGet sig.quant.forallNoms.pool n = some e) :
    (pull i σ).poolId (.var e) = i.poolId r := by
  iterate 7 obtain ⟨inst,_⟩ := Bool.and_eq_true_iff.mp inst
  have keys : σ.pools.map Prod.fst = sig.quant.forallNoms.pool :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp inst).2
  have h := allOk ties (r,n) mem
  dsimp only at h
  cases eq : listGet σ.pools n <;> rw [eq] at h
  · cases h
  have look := poolAt (xs := σ.pools) (by rw [keys]; exact (uniqueSig ok).1)
    eq (n := e) (by rw [keys]; exact hit)
  rw [of_decide_eq_true h] at look
  rw [Inst.poolId_var]
  exact pullName (σ := σ) (s := .pool) look i

theorem argPools {Γ bs} (ok : validSig env sig = true)
    (inst : instantiates Γ sig.quant σ = true) (ties : Ties σ bs)
    (map : ListMatches (ClosureArg sig.quant.forallNoms.pool bs) args ps) :
    args.mapM (pull i σ).poolId = ps.mapM i.poolId := by
  induction args generalizing ps with
  | nil => cases ps <;> first | rfl | cases map
  | cons h tl ih =>
    cases ps with
    | nil => cases map
    | cons x ps =>
      obtain ⟨hd,tail⟩ := map
      rw [Verify.mapM_cons,Verify.mapM_cons,ih tail]
      rcases hd with ⟨rfl,rfl⟩ | ⟨e,q,k,rfl,m,get,rfl⟩
      · rfl
      rw [envPool ok inst ties m get]

theorem anyMem {α : Type} {xs : List α} {f : α → Bool} (ok : xs.any f = true) :
    ∃ x ∈ xs, f x = true := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rcases (Bool.or_eq_true ..).mp ok with h|h
    · exact ⟨_,.head _,h⟩
    obtain ⟨_,mem,yes⟩ := ih h
    exact ⟨_,.tail _ mem,yes⟩

theorem poolAuth {r} (act : Active p types s c t env g a ft)
    (val : a.ctx.val r = some (.closure pr sid idx xs))
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (argv : Args p g s env t sig j rs spent) (id : j.poolId (.var ep) = some pid) :
    PoolLive g.pools pid ∧
      ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le t.curView := by
  have good := ClosureRows.collected act.idx act.wf.verified (schema act) act.wf.collected _
    act.ty _ _ (act.trace.agrees.values _ _ val)
  have gd := good sig ((index_sigs act.idx _).trans spec.sigGet)
  rw [spec.envGet,Option.any_some] at gd
  obtain ⟨cap,mem,hit⟩ := anyMem gd
  cases cap <;> try cases hit
  case poolCap pr _ _ =>
    cases pr <;> try cases hit
    cases Nat.beq_eq.mp hit
    obtain ⟨_,eq,live,mode,writes⟩ := argv.caps.linked _ mem
    cases id.symm.trans eq
    refine ⟨live,?_⟩
    intro pe get rwM
    rcases mode with ⟨zero,_⟩|⟨q,find,m⟩
    · have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
      rw [zero,heap.loans.static] at get; cases get
    cases get.symm.trans find
    exact writes (m.symm.trans rwM) _ get


def bounds (j : Inst) (pa pb lo hi : Nat) :=
  {j with pos := (j.pos.insert pa lo).insert pb hi}

theorem assign {lo hi} (ag : InstAgreesSubst i σ sig.quant j)
    (nd : (pa :: pb :: sig.quant.forallPos).Nodup) :
    let b := bounds j pa pb lo hi
    InstStable sig.quant.universals j b ∧ InstAgreesSubst i σ sig.quant b ∧
    b.RealizesQuant { sig.quant with forallPos := pa :: pb :: sig.quant.forallPos } ∧
    b.evalPos (.var pa) = some lo ∧ b.evalPos (.var pb) = some hi := by
  obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
  have nb := (List.nodup_cons.mp nd).1
  let b := bounds j pa pb lo hi
  have low : b.pos.find? pa = some lo := by
    unfold b bounds
    dsimp only
    rw [SortedMap.find?_insert_ne _ _ (show pa ≠ pb from fun e => na (List.mem_cons.mpr (.inl e))),
      SortedMap.find?_insert_same]
  have high : b.pos.find? pb = some hi := SortedMap.find?_insert_same ..
  have kept : ∀ n ∈ sig.quant.forallPos, j.pos.find? n = b.pos.find? n := by
    intro n m
    unfold b bounds
    dsimp only
    rw [SortedMap.find?_insert_ne _ _ (show n ≠ pb from fun e => nb (e ▸ m)),
      SortedMap.find?_insert_ne _ _ (show n ≠ pa from fun e => na (.tail _ (e ▸ m)))]
  have re : b.RealizesQuant sig.quant := by
    refine ⟨ag.realizes.1,?_,ag.realizes.2.2⟩
    intro n m; rw [← kept _ m]; exact ag.realizes.2.1 _ m
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  refine ⟨⟨fun _ _ _ => rfl,fun _ m => kept _ (List.contains_iff_mem.mp m),fun _ _ => rfl⟩,
    ⟨re,ag.noms,?_,ag.shares⟩,⟨re.1,?_,re.2.2⟩,?_,?_⟩
  · intro n m
    obtain ⟨e,hit,eq⟩ := ag.pos n m
    exact ⟨_,hit,eq.trans (kept _ m)⟩
  · intro n m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,low⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,high⟩
    exact re.2.1 _ m
  · change b.evalPos _ = _
    rw [Inst.evalPos,PosExpr.baseVar,low]; rfl
  change b.evalPos _ = _
  rw [Inst.evalPos,PosExpr.baseVar,high]; rfl

theorem receiver {r Γ} (act : Active p types s c t env g a ft)
    (val : a.ctx.val r = some (.closure pr sid idx xs))
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (inst : instantiates Γ sig.quant σ = true) (ties : Ties σ ((pr,idx)::xs))
    (argv : Args p g s env t sig (pull i σ) rs spent)
    (ag : InstAgreesSubst i σ sig.quant (pull i σ))
    (reg : t.regs.find? r = some (.ptr l off))
    (id : i.poolId pr = some pid) (resolve : resolveElem i.poolId (.data ty ps) = some (.data ty qs))
    (align : ∃ blk, s.heap.raw.getBlock l = some blk ∧ (blk.baseAddr + off) % cl.align = 0)
    (back : PoolLive g.pools pid → PoolPtrBacked p s.heap g.pools g.atoms g.log pid
      ⟨l,off,off+cl.byteSize⟩ (.data ty qs) t.curView) :
    Planned p s g env t (.closure r) rs sig σ i spent := by
  have eid := (envPool argv.valid inst ties (.head _) spec.envGet).trans id
  obtain ⟨live,writes⟩ := poolAuth act val spec argv eid
  have backing := back live
  obtain ⟨word,f,small,read,addr,lookup,eq⟩ := load (r := r) act spec backing live writes
  obtain ⟨_,_,_,entry,_⟩ := verifyProg_entry_agrees act.wf.verified act.wf.collected act.idx
    (List.mem_of_find?_eq_some lookup)
  have vf := (signatures act.idx act.wf.verified).1 _ _ ((index_functions act.idx _).trans lookup)
  have implOk := spec.expected.trans eq.symm
  have nd := (uniqueSig vf).2
  rw [← implOk] at nd
  let b := bounds (pull i σ) pa pb off (off+cl.byteSize)
  obtain ⟨stable,ag',real,low,high⟩ := assign (lo := off) (hi := off+cl.byteSize) ag nd
  obtain ⟨_,_,vc,cc,_⟩ := sigInfo argv.valid
  obtain ⟨zs,run,ok⟩ := argv.read
  have vals := stableVals (g := g) stable (fun _ m => (Bool.and_eq_true_iff.mp (vc _ m)).1) ok
  have caps := argv.caps.stable stable (fun _ m => (Bool.and_eq_true_iff.mp (cc _ m).2).1)
  have res : resolveElem b.poolId (.data ty args) = some (.data ty qs) := by
    change resolveElem (pull i σ).poolId _ = _
    rw [resolveElem,argPools argv.valid inst ties spec.argsMap]
    exact resolve
  have ptr : ConcValSat p s.heap.raw g.pools g.log b
      (.ptr (.data ty args) (.pool (.var ep)) (.var pa) (.var pb)) (.ptr l off) := by
    obtain ⟨blk,get,_,le,bd,stat,_⟩ := backing.block
    obtain ⟨_,get',ali⟩ := align
    cases get.symm.trans get'
    refine ⟨blk,off+cl.byteSize,cl.align,cl.byteSize,get,?_,low,high,le,bd,?_,ali,?_,spec.pos,?_⟩
    · change (match b.evalPoolRef (.var ep) with
        | some .static => blk.isStatic = true | some (.var _) => True | none => False)
      change (b.evalPoolRef (.var ep)).map poolKey = some pid at eid
      cases h : b.evalPoolRef (.var ep) <;> rw [h] at eid
      · cases eid
      rename_i p'
      cases p' <;> cases eid
      · exact stat rfl
      trivial
    · rw [ElemTy.align?,spec.layout]; rfl
    · rw [ElemTy.byteSize?,spec.layout]; rfl
    rw [Nat.add_sub_cancel_left,Nat.mod_self]
  have one : ConcValSat p s.heap.raw g.pools g.log b
      (.isOne cl.byteSize (.var pa) (.var pb)) .zeroSlot := by
    obtain ⟨blk,get,_,_,bd,_⟩ := backing.block
    have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
    refine ⟨off,low,?_,spec.pos,?_⟩
    · rw [Nat.mul_one]; exact high
    rw [Nat.mul_one]
    exact Nat.lt_of_le_of_lt bd (SoundnessMemPack.blockInfo heap.consistent.geometry get).2.1
  let vs := RawVal.ptr l off :: .zeroSlot :: zs
  have all : RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView b
      (f.paramVals.map Prod.snd) vs ((r::r::rs).map t.effView) := by
    change RetSpec.ValMatches _ _ _ _ _ _ _ (signature f).paramVals _ _
    rw [← implOk]
    exact ⟨ptr,⟨pid,off+cl.byteSize,_,eid,low,high,res,back⟩,one,True.intro,vals⟩
  have psEq := congrArg FuncSig.paramVals implOk.symm
  change f.paramVals.map Prod.snd = _ :: _ :: sig.paramVals at psEq
  cases params : f.paramVals with
  | nil => rw [params] at psEq; cases psEq
  | cons u us =>
    cases us with
    | nil => rw [params,List.map_cons] at psEq; cases (List.cons.inj psEq).2
    | cons v ps =>
      obtain ⟨x,xv⟩ := u
      obtain ⟨y,yv⟩ := v
      rw [params,List.map_cons,List.map_cons] at psEq
      have yy : yv = .isOne cl.byteSize (.var pa) (.var pb) :=
        (List.cons.inj (List.cons.inj psEq).2).1
      subst yv
      obtain ⟨len,held⟩ := self (g := g) (s := s) (rs := rs) (r := r) params (context entry).1 all
      have quant := congrArg FuncSig.quant implOk.symm
      have ex := congrArg FuncQuant.existsQuant quant
      refine ⟨f,b,vs,_,?_,lookup,held,?_,?_,congrArg FuncSig.retVals implOk.symm,
        congrArg FuncSig.retCaps implOk.symm,ex,ag'⟩
      · have pget : t.ptr r = some (l,off) := by rw [ThreadState.ptr,reg]; rfl
        rw [Conc.enter,pget]
        dsimp only [Bind.bind,Option.bind]
        rw [read]
        dsimp only [Bind.bind,Option.bind]
        rw [decodeWidth_encodeWidth,WordWidth.trunc64_word small]
        dsimp only [Bind.bind,Option.bind]
        rw [addr]
        dsimp only [Bind.bind,Option.bind,Pure.pure]
        rw [lookup]
        dsimp only [Bind.bind,Option.bind]
        rw [run]
        dsimp only [Bind.bind,Option.bind]
        rw [params,List.map_cons,List.map_cons,reg]
        exact start len
      · change b.RealizesQuant (signature f).quant
        rw [← implOk]; exact real
      change Caps _ _ _ _ _ _ _ (signature f).paramCaps _ _
      rw [← implOk]; exact caps
end Receiver


def Internal (target : CallTarget) : Prop := ∀ n, target ≠ .extern n

theorem plain (act : Active p types s c t env g a ft)
    (get : p.lookupFunc? f.id = some f)
    (enter : ∀ zs, rs.mapM t.regs.find? = some zs → (f.paramVals.map Prod.fst).length = zs.length →
      Conc.enter p s.heap t target rs = some (entered t f zs (t.deps.jump (f.paramVals.map Prod.fst) rs)))
    (ag : InstAgreesSubst i σ (signature f).quant (pull i σ))
    (argv : Args p g s env t (signature f) (pull i σ) rs spent) :
    Planned p s g env t target rs (signature f) σ i spent := by
  obtain ⟨_,_,_,entry,_⟩ := verifyProg_entry_agrees act.wf.verified act.wf.collected act.idx
    (List.mem_of_find?_eq_some get)
  obtain ⟨zs,run,ok⟩ := argv.read
  obtain ⟨len,held⟩ := bind (s := s) (g := g) (rs := rs) (context entry).1 ok
  exact ⟨f,_,zs,_,enter zs run len,get,held,ag.realizes,argv.caps,rfl,rfl,rfl,ag⟩

theorem prepare {fs} (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i) (internal : Internal target)
    (resolved : resolve env a.ctx σ target = some (sig,fs)) (input : inputs a.ctx sig rs ks σ = some y) :
    validSig env sig = true ∧ instantiates a.ctx.names sig.quant σ = true ∧
    ∃ spent rest, Split p types s t env g a ft i y spent rest ∧ Planned p s g env t target rs sig σ i spent := by
  have valid := signatures act.idx act.wf.verified
  have startPlan := fun h => inputsOk act ready h input
  cases target with
  | extern n => exact False.elim (internal n rfl)
  | direct k =>
    obtain ⟨f,hit,eq⟩ := option_bind_some resolved
    cases eq
    have vf := valid.1 k f hit
    rw [index_functions act.idx] at hit
    have eq : (f.id == k) = true := List.find?_some (p := fun g : Func => g.id == k) hit
    have id := Nat.beq_eq.mp eq
    subst k
    obtain ⟨inst,ag,spent,rest,split,argv⟩ := startPlan vf
    refine ⟨vf,inst,spent,rest,split,plain act hit ?_ ag argv⟩
    intro zs run len
    rw [Conc.enter]
    dsimp only [Bind.bind,Option.bind]
    rw [hit]
    dsimp only [Bind.bind,Option.bind]
    rw [run]; exact start len
  | indirect r =>
    obtain ⟨v,val,run⟩ := option_bind_some resolved
    cases v <;> try contradiction
    obtain ⟨_,hit,eq⟩ := option_bind_some run
    cases eq
    have vf := valid.2 _ _ hit
    rw [index_sigs act.idx] at hit
    obtain ⟨z,get,sat,_⟩ := ready.act.regsSat _ _ val
    cases z <;> try contradiction
    obtain ⟨f,look,_,addr,fn⟩ := sat
    cases hit.symm.trans fn
    obtain ⟨inst,ag,spent,rest,split,argv⟩ := startPlan vf
    refine ⟨vf,inst,spent,rest,split,plain act look ?_ ag argv⟩
    intro zs run len
    have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
    have id := code heap.code.values addr
    rw [Conc.enter,ThreadState.word,get]
    dsimp only [Bind.bind,Option.bind,Pure.pure]
    unfold Conc.codeId
    rw [id]
    dsimp only [Bind.bind,Option.bind,Pure.pure]
    rw [look]
    dsimp only [Bind.bind,Option.bind]
    rw [run]; exact start len
  | closure r =>
    obtain ⟨v,val,run⟩ := option_bind_some resolved
    cases v <;> try contradiction
    obtain ⟨_,hit,run⟩ := option_bind_some run
    obtain ⟨_,gd,eq⟩ := option_bind_some run
    cases eq
    have vf := valid.2 _ _ hit
    rw [index_sigs act.idx] at hit
    obtain ⟨z,get,sat,vis⟩ := ready.act.regsSat _ _ val
    cases z <;> try contradiction
    obtain ⟨pid,ty,ps,cl,k,reps,pd,code,sg,impl,ep,args,pa,pb,u,id,spec,res,al,back⟩ := vis
    cases hit.symm.trans spec.sigGet
    obtain ⟨inst,ag,spent,rest,split,argv⟩ := startPlan vf
    have res' := res
    obtain ⟨_,_,eq⟩ := option_bind_some res'
    cases eq
    exact ⟨vf,inst,spent,rest,split,receiver act val spec inst (passed gd) argv ag get id res al back⟩


section
open Prov
variable {bm : Placement.ByteMap}

def ArgTags (p : Prog) (g : ConcGhost) (s : ConcState) (bm : Placement.ByteMap)
    (t : ThreadState) (sig : FuncSig) (i : Inst) (rs : List Nat) (spent : WorldPerm) :=
  TagCapListLive p s g bm t.tid t.frameId t.curView i sig.paramCaps spent ∧
  ∀ zs, rs.mapM t.regs.find? = some zs → Tagged p s g bm t.curView i sig.paramVals zs (rs.map t.effView)

private def BoundTags (p : Prog) (g : ConcGhost) (s : ConcState) (bm : Placement.ByteMap)
    (t : ThreadState) (i : Inst) (f : Func) (zs : List RawVal) (d : RegDep t.acqView) :=
  ∀ r v, (r,v) ∈ f.paramVals → HoldsTag p g s bm i t.curView (entered t f zs d).regs d r v

private def PlanTags (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (spent : WorldPerm) (f : Func) (j : Inst) (zs : List RawVal) (d : RegDep t.acqView) :=
  TagCapListLive p s g bm t.tid t.frameId t.curView j (f.paramCaps.map Prod.snd) spent ∧
    BoundTags p g s bm t j f zs d

private def TaggedPlan (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (env : Env) (t : ThreadState) (target : CallTarget) (rs : List Nat) (sig : FuncSig)
    (σ : CallSubst) (i : Inst) (spent : WorldPerm) :=
  ∃ f j zs d, Plan p s g env t target rs sig σ i spent f j zs d ∧ PlanTags p s g bm t spent f j zs d

theorem bindTags (nd : (f.paramVals.map Prod.fst).Nodup)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView i
      (f.paramVals.map Prod.snd) zs (rs.map t.effView))
    (tags : Tagged p s g bm t.curView i (f.paramVals.map Prod.snd) zs (rs.map t.effView)) :
    (f.paramVals.map Prod.fst).length = zs.length ∧
    BoundTags p g s bm t i f zs (t.deps.jump (f.paramVals.map Prod.fst) rs) := by
  rw [jump]
  obtain ⟨len,ok⟩ := writeTags (s := s) (g := g) (rs := rs) t.deps (startDeps t.deps) .empty
    (ds := f.paramVals.map Prod.fst) (by rw [List.length_map,List.length_map]) nd vals tags
  rw [zipped] at ok
  exact ⟨len,ok⟩

private theorem selfTags {x y v n l u ps r}
    (params : f.paramVals = (x,v)::(y,.isOne n l u)::ps)
    (nd : (f.paramVals.map Prod.fst).Nodup)
    (vals : RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView i
      (f.paramVals.map Prod.snd) zs ((r::r::rs).map t.effView))
    (tags : Tagged p s g bm t.curView i (f.paramVals.map Prod.snd) zs ((r::r::rs).map t.effView)) :
    (f.paramVals.map Prod.fst).length = zs.length ∧
    BoundTags p g s bm t i f zs (t.deps.jump (x::ps.map Prod.fst) (r::rs)) := by
  obtain ⟨len,ok⟩ := bindTags (s := s) (g := g) nd vals tags
  refine ⟨len,?_⟩
  intro k ty m
  obtain ⟨z,get,vis⟩ := ok k ty m
  refine ⟨z,get,?_⟩
  rw [jump,params,List.map_cons,List.map_cons] at vis
  rw [jump]
  by_cases eq : k = y
  · subst k
    rw [params] at nd m
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e|m
    · exact False.elim (ne (List.mem_cons.mpr (.inl (show x = y from congrArg Prod.fst e.symm))))
    rcases List.mem_cons.mp m with e|m
    · cases e; exact ValProv.of_noDep rfl vis
    exact False.elim ((List.nodup_cons.mp nd).1 (inFst m))
  let b := (startDeps t.deps).set x (t.deps.get r) (t.deps.get_le r)
  have same := sameGet t.deps (b.set y (t.deps.get r) (t.deps.get_le r)) b
    (ps.map Prod.fst) rs k (RegDep.get_other _ eq _ _)
  change ValProv _ _ _ _ _ _ (t.curView.join ((returned t.deps
    (b.set y (t.deps.get r) (t.deps.get_le r)) (ps.map Prod.fst) rs).get k)) _ _ at vis
  rw [same] at vis; exact vis

theorem inputTags (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i) (valid : validSig env sig = true)
    (tags : ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs {a.toActivation with inst := i})
    (run : inputs a.ctx sig rs ks σ = some y) :
    instantiates a.ctx.names sig.quant σ = true ∧ InstAgreesSubst i σ sig.quant (pull i σ) ∧
    ∃ spent rest, Split p types s t env g a ft i y spent rest ∧ Args p g s env t sig (pull i σ) rs spent ∧
      ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs
        {a.toActivation with inst := i,ctx := y,frameWorld := rest} ∧
      ArgTags p g s bm t sig (pull i σ) rs spent := by
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  obtain ⟨cs,sub,con⟩ := option_bind_some run
  obtain ⟨inst,args⟩ := Bool.and_eq_true_iff.mp (passed guarded)
  obtain ⟨rel,agree⟩ := Complete.instantiate ready.total inst
  obtain ⟨_,_,_,ok,_⟩ := sigInfo valid
  have ord (c) (m : c ∈ cs) : c.allowedInSig = true := by
    obtain ⟨d,mem,eq⟩ := (subMem sub).2 c m
    have old := (ok d mem).1
    cases d <;> rw [CallSubst.substCap] at eq
    all_goals
      try obtain ⟨_,_,eq⟩ := option_bind_some eq
      cases eq; exact old
  obtain ⟨spent,rest,sent,held,caps,op,body,hm,ctrl⟩ := ready.suspendTags act.idx act.ty con tags ord
  obtain ⟨zs,read,vals⟩ := ready.readings args
  exact ⟨inst,agree,spent,rest,⟨(splitEdit con).2.1,op,body,hm,ctrl⟩,⟨valid,
    ⟨zs,read,(values (g := g) rel).mp vals⟩,
    Caps.back rel sub (fun _ m => .inl (lit act.idx (ok _ m).2)) caps⟩,held,
    (tagList rel sub).2 (fun _ m => .inl (lit act.idx (ok _ m).2)) sent,
    fun _ rd => (substTags rel).mp (readTags (t := t) args rd tags.2)⟩

private theorem Plan.activateTags (act : Active p types s c t env g a ft)
    (plan : Plan p s g env t target rs sig σ i spent f j zs d)
    (tags : PlanTags p s g bm t spent f j zs d)
    (op : PCM.op (.stackTopPerm t.tid t.nextFrameId) spent = some fw) :
    ∃ x ft', types.get f.id = some ft' ∧ CheckedExpr env f ft' x f.body ∧
      (∃ z, verifyExpr env f x f.body = some z) ∧
      ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.nextFrameId f.id
        (entered t f zs d).regs t.curView (entered t f zs d).effView [] ⟨f,x,j,fw⟩ ∧
      HandleMatches env s g.threads ⟨f,x,j,fw⟩ ∧
      ControlMatches env f ft' x j .empty .empty none ∧
      ActivationProv p s g bm t.tid t.nextFrameId t.curView (entered t f zs d).effView
        (entered t f zs d).regs ⟨f,x,j,fw⟩ := by
  obtain ⟨ft',x,get,entry,agreement,trace,run⟩ := verifyProg_entry_agrees act.wf.verified
    act.wf.collected act.idx (List.mem_of_find?_eq_some plan.lookup)
  obtain ⟨_,wf,joins,loop,vals,vc,cc,inc,k,perm⟩ := context entry
  have valid := (signatures act.idx act.wf.verified).1 f.id f
    ((index_functions act.idx _).trans plan.lookup)
  obtain ⟨_,_,_,ok,_⟩ := sigInfo valid
  have ord : ∀ c ∈ f.paramCaps.map Prod.snd, c.allowedInSig = true := fun _ m => (ok _ m).1
  have moved := plan.caps.moveTo (tid' := t.tid) (frame' := t.nextFrameId) act.idx act.wf.verified
    (fun _ m => movable (ord _ m))
  have caps : Caps p g s.heap t.tid t.nextFrameId t.curView j
      (.stackTop 0 0 :: f.paramCaps.map Prod.snd) fw (some (ChildAt env s g)) := by
    refine ⟨.cons (.flat rfl trivial trivial trivial) moved.resources op,?_,?_⟩
    · intro c m; cases m with
      | head => trivial
      | tail _ m => exact moved.linked _ m
    intro c m; cases m with
    | head => trivial
    | tail _ m => exact moved.handles _ m
  have movedTags := moveTags (tid' := t.tid) (frame' := t.nextFrameId) act.idx act.wf.verified
    (fun _ m => movable (ord _ m)) tags.1
  have full : TagCapListLive p s g bm t.tid t.nextFrameId t.curView j
      (.stackTop 0 0 :: f.paramCaps.map Prod.snd) fw :=
    .cons (.other rfl trivial trivial trivial) movedTags op
  have cap := caps.perm (perms perm).symm
  refine ⟨x,ft',get,trace,run,?_,(Transfer.handles act.idx).mpr cap.handles,
    .empty valid inc plan.realizes joins loop,full.of_perm (perms perm).symm,?values⟩
  case values =>
    intro r ty val hv get
    obtain ⟨_,reg,tag⟩ := tags.2 _ _ (vals _ _ hv)
    cases get.symm.trans reg
    exact tag
  refine ⟨plan.lookup,⟨ft',get,agreement⟩,wf,vc,cc,plan.realizes,
    fun _ _ hit => plan.vals _ _ (vals _ _ hit),cap.resources,
    fun _ _ hit => cap.linked _ (memCaps.mpr ⟨_,hit⟩),?_,?_,?_⟩
  · intro l n sv hit
    cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
    | head => rfl
    | tail _ m => cases ord _ m
  · intro l c a b n m al prev next hit
    cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
    | tail _ m => cases ord _ m
  intro d loc n hit; cases d <;> cases hit

section Receiver
variable {pr : PoolRef} {sid idx ty k codeId ep pa pb : Nat} {xs : List (PoolRef × Nat)}
  {ps args : List PoolRef} {cl : ContainerLayout} {reps : List SlotRep} {pd : PackDecl}
  {impl : FuncSig} {l off pid : Nat} {qs : List Nat}


-- Visibility and provenance can independently choose a closure layout.
-- The leading code word determines its implementation signature in both.
private theorem rawImpl {v w} (act : Active p types s c t env g a ft)
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (vis : SoundnessMemPack.Transfer.Elements p g s.heap 0 0 v false
      ⟨l,off,off+cl.byteSize⟩ (.data ty qs) w) :
    ∃ (word : UInt64) (f : Func), word.toNat < p.wordWidth.maxAddr ∧ s.heap.raw.readBytes l off p.wordWidth.byteWidth = some (encodeWidth p.wordWidth.intWidth word) ∧
      Conc.codeId s.heap.raw word = some f.id ∧ p.lookupFunc? f.id = some f ∧
      signature f = impl := by
  have size : (ElemTy.data ty qs).byteSize? p.wordWidth p.schema = some cl.byteSize := by
    rw [ElemTy.byteSize?,spec.layout]; rfl
  have el := SoundnessMemPack.Transfer.singleton size spec.pos rfl vis
  cases el with
  | data get _ disc arm fields =>
    cases Option.some.inj (spec.layout.symm.trans get)
    rw [spec.disc] at disc
    cases disc
    obtain ⟨rest,tags,head⟩ := spec.headField
    rw [head] at arm
    cases arm
    cases fields with
    | cons res hd _ _ =>
      cases res
      obtain ⟨word,f,small,read,addr,lookup,eq,count⟩ := rawCode act spec hd
      exact ⟨word,f,small,read,addr,lookup,eq⟩

private theorem receiverPtr {Γ eff} (act : Active p types s c t env g a ft)
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (valid : validSig env sig = true)
    (inst : instantiates Γ sig.quant σ = true) (ties : Ties σ ((pr,idx)::xs))
    (back : PoolPtrBacked p s.heap g.pools g.atoms g.log pid ⟨l,off,off+cl.byteSize⟩
      (.data ty qs) t.curView)
    (live : PoolLive g.pools pid)
    (writes : ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le t.curView)
    (id : i.poolId pr = some pid)
    (low : j.evalPos (.var pa) = some off) (high : j.evalPos (.var pb) = some (off+cl.byteSize))
    (pools : ∀ pr, j.poolId pr = (pull i σ).poolId pr)
    (tag : ValProv p s g bm i t.curView eff (.closure pr sid idx xs) (.ptr l off)) :
    ValProv p s g bm j t.curView eff
      (.ptr (.data ty args) (.pool (.var ep)) (.var pa) (.var pb)) (.ptr l off) := by
  have els : ∃ w, SoundnessMemPack.Transfer.Elements p g s.heap 0 0 t.curView false
      ⟨l,off,off+cl.byteSize⟩ (.data ty qs) w := by
    rcases live with eq|⟨pe,get,alive⟩
    · exact ⟨_,(back.static eq).2.1⟩
    have read := back.dynamic pe get alive
    cases m : pe.mode <;> rw [m] at read
    · rw [View.le_iff_join_eq.mp (writes pe get m)] at read
      exact ⟨_,read.2.2.1⟩
    obtain ⟨w,ok,_⟩ := read.1; exact ⟨w,ok⟩
  obtain ⟨w,vis⟩ := els
  obtain ⟨ty',ps',cl',_,_,_,_,sg,impl',ep',args',pa',pb',u,_,spec',res,inner,wv,rv,der,range⟩ :=
    tag pid id live
  cases spec.sigGet.symm.trans spec'.sigGet
  have res' := res
  obtain ⟨_,_,eq⟩ := option_bind_some res'
  cases eq
  obtain ⟨word,f,small,read,addr,get,fn⟩ := rawImpl act spec vis
  obtain ⟨word',f',small',read',addr',get',fn'⟩ := rawImpl act spec' range.toElemRangeVisible
  have same := congrArg (decodeWidth p.wordWidth.intWidth) (Option.some.inj (read.symm.trans read'))
  rw [decodeWidth_encodeWidth,decodeWidth_encodeWidth,WordWidth.trunc64_word small,WordWidth.trunc64_word small'] at same
  cases same
  rw [Option.some.inj (addr.symm.trans addr')] at get
  cases get.symm.trans get'
  have params := congrArg FuncSig.paramVals (spec.expected.trans (fn.symm.trans (fn'.trans spec'.expected.symm)))
  have head := (List.cons.inj params).1
  cases head
  cases spec.layout.symm.trans spec'.layout
  intro pid' lo hi et key _ x y e
  have eid := (pools (.var ep)).trans ((envPool valid inst ties (.head _) spec.envGet).trans id)
  cases eid.symm.trans key
  cases low.symm.trans x
  cases high.symm.trans y
  have eq : args.mapM j.poolId = args.mapM (pull i σ).poolId := by
    generalize args = as'
    induction as' with
    | nil => rfl
    | cons a as' ih => rw [mapM_cons,mapM_cons,pools,ih]
  rw [resolveElem,eq,argPools valid inst ties spec'.argsMap] at e
  cases res.symm.trans e
  exact ⟨rfl,_,inner,wv,rv,der,range⟩

private theorem receiverTags {r Γ} (act : Active p types s c t env g a ft)
    (val : a.ctx.val r = some (.closure pr sid idx xs))
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd codeId sig impl ep args pa pb)
    (inst : instantiates Γ sig.quant σ = true) (ties : Ties σ ((pr,idx)::xs))
    (argv : Args p g s env t sig (pull i σ) rs spent)
    (tags : ArgTags p g s bm t sig (pull i σ) rs spent)
    (tag : ValProv p s g bm i t.curView (t.effView r) (.closure pr sid idx xs) (.ptr l off))
    (ag : InstAgreesSubst i σ sig.quant (pull i σ))
    (reg : t.regs.find? r = some (.ptr l off))
    (id : i.poolId pr = some pid) (resolve : resolveElem i.poolId (.data ty ps) = some (.data ty qs))
    (align : ∃ blk, s.heap.raw.getBlock l = some blk ∧ (blk.baseAddr + off) % cl.align = 0)
    (back : PoolLive g.pools pid → PoolPtrBacked p s.heap g.pools g.atoms g.log pid
      ⟨l,off,off+cl.byteSize⟩ (.data ty qs) t.curView) :
    TaggedPlan p s g bm env t (.closure r) rs sig σ i spent := by
  have eid := (envPool argv.valid inst ties (.head _) spec.envGet).trans id
  obtain ⟨live,writes⟩ := poolAuth act val spec argv eid
  have backing := back live
  obtain ⟨word,f,small,read,addr,lookup,eq⟩ := load (r := r) act spec backing live writes
  obtain ⟨_,_,_,entry,_⟩ := verifyProg_entry_agrees act.wf.verified act.wf.collected act.idx
    (List.mem_of_find?_eq_some lookup)
  have vf := (signatures act.idx act.wf.verified).1 _ _ ((index_functions act.idx _).trans lookup)
  have implOk := spec.expected.trans eq.symm
  have nd := (uniqueSig vf).2
  rw [← implOk] at nd
  let b := bounds (pull i σ) pa pb off (off+cl.byteSize)
  obtain ⟨stable,ag',real,low,high⟩ := assign (lo := off) (hi := off+cl.byteSize) ag nd
  obtain ⟨_,_,vc,cc,_⟩ := sigInfo argv.valid
  obtain ⟨zs,run,ok⟩ := argv.read
  have vals := stableVals (g := g) stable (fun _ m => (Bool.and_eq_true_iff.mp (vc _ m)).1) ok
  have caps := argv.caps.stable stable (fun _ m => (Bool.and_eq_true_iff.mp (cc _ m).2).1)
  have res : resolveElem b.poolId (.data ty args) = some (.data ty qs) := by
    change resolveElem (pull i σ).poolId _ = _
    rw [resolveElem,argPools argv.valid inst ties spec.argsMap]
    exact resolve
  have ptr : ConcValSat p s.heap.raw g.pools g.log b
      (.ptr (.data ty args) (.pool (.var ep)) (.var pa) (.var pb)) (.ptr l off) := by
    obtain ⟨blk,get,_,le,bd,stat,_⟩ := backing.block
    obtain ⟨_,get',ali⟩ := align
    cases get.symm.trans get'
    refine ⟨blk,off+cl.byteSize,cl.align,cl.byteSize,get,?_,low,high,le,bd,?_,ali,?_,spec.pos,?_⟩
    · change (match b.evalPoolRef (.var ep) with
        | some .static => blk.isStatic = true | some (.var _) => True | none => False)
      change (b.evalPoolRef (.var ep)).map poolKey = some pid at eid
      cases h : b.evalPoolRef (.var ep) <;> rw [h] at eid
      · cases eid
      rename_i p'
      cases p' <;> cases eid
      · exact stat rfl
      trivial
    · rw [ElemTy.align?,spec.layout]; rfl
    · rw [ElemTy.byteSize?,spec.layout]; rfl
    rw [Nat.add_sub_cancel_left,Nat.mod_self]
  have one : ConcValSat p s.heap.raw g.pools g.log b
      (.isOne cl.byteSize (.var pa) (.var pb)) .zeroSlot := by
    obtain ⟨blk,get,_,_,bd,_⟩ := backing.block
    have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
    refine ⟨off,low,?_,spec.pos,?_⟩
    · rw [Nat.mul_one]; exact high
    rw [Nat.mul_one]
    exact Nat.lt_of_le_of_lt bd (SoundnessMemPack.blockInfo heap.consistent.geometry get).2.1
  let vs := RawVal.ptr l off :: .zeroSlot :: zs
  have all : RetSpec.ValMatches p s.heap g.log g.pools g.atoms t.curView b
      (f.paramVals.map Prod.snd) vs ((r::r::rs).map t.effView) := by
    change RetSpec.ValMatches _ _ _ _ _ _ _ (signature f).paramVals _ _
    rw [← implOk]
    exact ⟨ptr,⟨pid,off+cl.byteSize,_,eid,low,high,res,back⟩,one,True.intro,vals⟩
  have allTags : Tagged p s g bm t.curView b (f.paramVals.map Prod.snd) vs
      ((r::r::rs).map t.effView) := by
    change Tagged _ _ _ _ _ _ (signature f).paramVals _ _
    rw [← implOk]
    exact ⟨receiverPtr (j := b) act spec argv.valid inst ties backing live writes id low high
      (fun _ => rfl) tag,True.intro,
      stableTags stable (fun _ m => (Bool.and_eq_true_iff.mp (vc _ m)).1) (tags.2 _ run)⟩
  have psEq := congrArg FuncSig.paramVals implOk.symm
  change f.paramVals.map Prod.snd = _ :: _ :: sig.paramVals at psEq
  cases params : f.paramVals with
  | nil => rw [params] at psEq; cases psEq
  | cons u us =>
    cases us with
    | nil => rw [params,List.map_cons] at psEq; cases (List.cons.inj psEq).2
    | cons v ps =>
      obtain ⟨x,xv⟩ := u
      obtain ⟨y,yv⟩ := v
      rw [params,List.map_cons,List.map_cons] at psEq
      have yy : yv = .isOne cl.byteSize (.var pa) (.var pb) :=
        (List.cons.inj (List.cons.inj psEq).2).1
      subst yv
      obtain ⟨len,held⟩ := self (g := g) (s := s) (rs := rs) (r := r) params (context entry).1 all
      have quant := congrArg FuncSig.quant implOk.symm
      have ex := congrArg FuncQuant.existsQuant quant
      have valTags := (selfTags (rs := rs) (r := r) params (context entry).1 all allTags).2
      have capTags : TagCapListLive p s g bm t.tid t.frameId t.curView b (f.paramCaps.map Prod.snd) spent := by
        change TagCapListLive _ _ _ _ _ _ _ _ (signature f).paramCaps _
        rw [← implOk]
        exact TagCapListLive.rebase stable (fun _ m => (Bool.and_eq_true_iff.mp (cc _ m).2).1) tags.1
      refine ⟨f,b,vs,_,⟨?_,lookup,held,?_,?_,congrArg FuncSig.retVals implOk.symm,
        congrArg FuncSig.retCaps implOk.symm,ex,ag'⟩,capTags,valTags⟩
      · have pget : t.ptr r = some (l,off) := by rw [ThreadState.ptr,reg]; rfl
        rw [Conc.enter,pget]
        dsimp only [Bind.bind,Option.bind]
        rw [read]
        dsimp only [Bind.bind,Option.bind]
        rw [decodeWidth_encodeWidth,WordWidth.trunc64_word small]
        dsimp only [Bind.bind,Option.bind]
        rw [addr]
        dsimp only [Bind.bind,Option.bind,Pure.pure]
        rw [lookup]
        dsimp only [Bind.bind,Option.bind]
        rw [run]
        dsimp only [Bind.bind,Option.bind]
        rw [params,List.map_cons,List.map_cons,reg]
        exact start len
      · change b.RealizesQuant (signature f).quant
        rw [← implOk]; exact real
      change Caps _ _ _ _ _ _ _ (signature f).paramCaps _ _
      rw [← implOk]; exact caps
end Receiver

private theorem plainTags (act : Active p types s c t env g a ft)
    (get : p.lookupFunc? f.id = some f)
    (enter : ∀ zs, rs.mapM t.regs.find? = some zs → (f.paramVals.map Prod.fst).length = zs.length →
      Conc.enter p s.heap t target rs = some (entered t f zs (t.deps.jump (f.paramVals.map Prod.fst) rs)))
    (ag : InstAgreesSubst i σ (signature f).quant (pull i σ))
    (argv : Args p g s env t (signature f) (pull i σ) rs spent)
    (tags : ArgTags p g s bm t (signature f) (pull i σ) rs spent) :
    TaggedPlan p s g bm env t target rs (signature f) σ i spent := by
  obtain ⟨_,_,_,entry,_⟩ := verifyProg_entry_agrees act.wf.verified act.wf.collected act.idx
    (List.mem_of_find?_eq_some get)
  obtain ⟨zs,run,ok⟩ := argv.read
  obtain ⟨len,held⟩ := bind (s := s) (g := g) (rs := rs) (context entry).1 ok
  exact ⟨f,_,zs,_,⟨enter zs run len,get,held,ag.realizes,argv.caps,rfl,rfl,rfl,ag⟩,tags.1,
    (bindTags (rs := rs) (context entry).1 ok (tags.2 _ run)).2⟩

private theorem prepareTags {fs} (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i) (internal : Internal target)
    (tags : ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs {a.toActivation with inst := i})
    (resolved : resolve env a.ctx σ target = some (sig,fs)) (input : inputs a.ctx sig rs ks σ = some y) :
    validSig env sig = true ∧ instantiates a.ctx.names sig.quant σ = true ∧
    ∃ spent rest, Split p types s t env g a ft i y spent rest ∧
      ActivationProv p s g bm t.tid t.frameId t.curView t.effView t.regs
        {a.toActivation with inst := i,ctx := y,frameWorld := rest} ∧ TaggedPlan p s g bm env t target rs sig σ i spent := by
  have valid := signatures act.idx act.wf.verified
  have startPlan := fun h => inputTags act ready h tags input
  cases target with
  | extern n => exact False.elim (internal n rfl)
  | direct k =>
    obtain ⟨f,hit,eq⟩ := option_bind_some resolved
    cases eq
    have vf := valid.1 k f hit
    rw [index_functions act.idx] at hit
    have eq : (f.id == k) = true := List.find?_some (p := fun g : Func => g.id == k) hit
    have id := Nat.beq_eq.mp eq
    subst k
    obtain ⟨inst,ag,spent,rest,split,argv,held,argsTags⟩ := startPlan vf
    refine ⟨vf,inst,spent,rest,split,held,plainTags act hit ?_ ag argv argsTags⟩
    intro zs run len
    rw [Conc.enter]
    dsimp only [Bind.bind,Option.bind]
    rw [hit]
    dsimp only [Bind.bind,Option.bind]
    rw [run]; exact start len
  | indirect r =>
    obtain ⟨v,val,run⟩ := option_bind_some resolved
    cases v <;> try contradiction
    obtain ⟨_,hit,eq⟩ := option_bind_some run
    cases eq
    have vf := valid.2 _ _ hit
    rw [index_sigs act.idx] at hit
    obtain ⟨z,get,sat,_⟩ := ready.act.regsSat _ _ val
    cases z <;> try contradiction
    obtain ⟨f,look,_,addr,fn⟩ := sat
    cases hit.symm.trans fn
    obtain ⟨inst,ag,spent,rest,split,argv,held,argsTags⟩ := startPlan vf
    refine ⟨vf,inst,spent,rest,split,held,plainTags act look ?_ ag argv argsTags⟩
    intro zs run len
    have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
    have id := code heap.code.values addr
    rw [Conc.enter,ThreadState.word,get]
    dsimp only [Bind.bind,Option.bind,Pure.pure]
    unfold Conc.codeId
    rw [id]
    dsimp only [Bind.bind,Option.bind,Pure.pure]
    rw [look]
    dsimp only [Bind.bind,Option.bind]
    rw [run]; exact start len
  | closure r =>
    obtain ⟨v,val,run⟩ := option_bind_some resolved
    cases v <;> try contradiction
    obtain ⟨_,hit,run⟩ := option_bind_some run
    obtain ⟨_,gd,eq⟩ := option_bind_some run
    cases eq
    have vf := valid.2 _ _ hit
    rw [index_sigs act.idx] at hit
    obtain ⟨z,get,sat,vis⟩ := ready.act.regsSat _ _ val
    cases z <;> try contradiction
    obtain ⟨pid,ty,ps,cl,k,reps,pd,code,sg,impl,ep,args,pa,pb,u,id,spec,res,al,back⟩ := vis
    cases hit.symm.trans spec.sigGet
    obtain ⟨inst,ag,spent,rest,split,argv,held,argsTags⟩ := startPlan vf
    have res' := res
    obtain ⟨_,_,eq⟩ := option_bind_some res'
    cases eq
    exact ⟨vf,inst,spent,rest,split,held,receiverTags act val spec inst (passed gd) argv argsTags
      (tags.2 _ _ _ val get) ag get id res al back⟩

end

end Entry


namespace Frame
variable {spent rest : WorldPerm}

private theorem mintGhost (act : Active p types s c t env g a ft) (split : PCM.op spent rest = some a.frameWorld) :
    ∃ fw tw tail, PCM.op (.stackTopPerm t.tid t.nextFrameId) spent = some fw ∧
      worldProduct (a.saved.map (fun f => f.frameWorld)) = some tail ∧
      (∃ extra, PCM.op rest tail = some extra ∧ PCM.op fw extra = some tw) ∧
      Edit g.globalWorld t.tid (t.nextFrameId+1) a.threadWorld tw ∧
      SameHandles a.threadWorld tw := by
  let token := WorldPerm.stackTopPerm t.tid t.nextFrameId
  have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
  have fresh := heap.freshFrame c.tid t _ act.get (Nat.le_refl _)
  rw [← act.tid] at fresh
  have compat : PCM.Compat token g.globalWorld := by
    refine SortedFinMap.compat_iff_lookup.mpr ?_
    intro k
    unfold token WorldPerm.stackTopPerm PCM.Compat
    by_cases eq : k = .stackTop t.tid t.nextFrameId
    · rw [eq,fresh,SortedFinMap.lookup_singleton_eq]; rfl
    rw [SortedFinMap.lookup_singleton_ne eq,PCM.op_unit_left]; rfl
  cases full : PCM.op token g.globalWorld with
  | none => unfold PCM.Compat at compat; rw [full] at compat; cases compat
  | some gw =>
    obtain ⟨_,_,_,_,bound⟩ := ConcStateWf.thread_disjoint_world act.valid act.ghost
    obtain ⟨tw,added,_⟩ := PCM.op_assoc_left bound full
    obtain ⟨tail,prod,op⟩ := option_bind_some act.prod
    obtain ⟨extra,pair,frame⟩ := PCM.op_assoc_right split op
    obtain ⟨fw,tok,total⟩ := PCM.op_assoc_left frame added
    have exc : ¬Fixed t.tid (t.nextFrameId+1) (.stackTop t.tid t.nextFrameId) :=
      fun bad => Nat.not_succ_le_self _ (bad.resolve_left (fun ne => ne rfl))
    have same := same_remove exc ((PCM.op_comm _ token).trans added)
    refine ⟨fw,tw,tail,tok,prod,⟨_,pair,total⟩,⟨fun k h => (same k h).symm,?_⟩,
      fun m => (dropStack added m).symm⟩
    intro w op
    obtain ⟨_,eq,out⟩ := PCM.op_assoc_left op full
    cases added.symm.trans eq
    exact ⟨_,out⟩

theorem mint (act : Active p types s c t env g a ft) (split : PCM.op spent rest = some a.frameWorld) :
    ∃ fw tw tail, PCM.op (.stackTopPerm t.tid t.nextFrameId) spent = some fw ∧
      worldProduct (a.saved.map (fun f => f.frameWorld)) = some tail ∧
      (∃ extra, PCM.op rest tail = some extra ∧ PCM.op fw extra = some tw) ∧
      Edit g.globalWorld t.tid (t.nextFrameId+1) a.threadWorld tw := by
  obtain ⟨fw,tw,tail,tok,prod,total,edit,_⟩ := mintGhost act split
  exact ⟨fw,tw,tail,tok,prod,total,edit⟩

theorem readable (act : Active p types s c t env g a ft)
    (op : PCM.op spent rest = some a.frameWorld) : BytesVisible s.heap rest t.curView := by
  obtain ⟨_,_,pair⟩ := option_bind_some act.prod
  have vis := (WorldVisible.factor op (WorldVisible.factor pair act.thread.views.readable.toWorldVisible).1).2
  intro l off rd
  have ok := vis l off rd
  have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
  refine ⟨ok,ViewHeap.readBytesAtView_of_caughtUp heap.consistent ?_⟩
  intro k lo hi
  cases Nat.le_antisymm (Nat.lt_succ_iff.mp hi) lo; exact ok

def save (t : ThreadState) (ds : List VReg) (next : Expr) : ConcFrame :=
  ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,t.loopTarget,t.hwStack,ds,next⟩

def push (ww : WordWidth) (t u : ThreadState) (ds : List VReg) (next : Expr) :=
  {u with callStack := save t ds next :: t.callStack, stackUsed := t.stackUsed + callFrameOverhead ww}

variable {f : Func} {zs : List RawVal} {d : RegDep t.acqView}
  {ds rs cs es : List Nat} {next : Expr} {target : CallTarget} {σ : CallSubst} {q : NomQuant}
  {j : Inst} {sig : FuncSig}
open Entry

theorem callRun (expr : t.expr = .call target rs cs ds es σ q next)
    (internal : Internal target) (bound : ¬ t.stackUsed + callFrameOverhead p.wordWidth > limit)
    (plan : Plan p s g env t target rs sig σ i spent f j zs d) :
    Conc.transition p ft mmio ext limit s t c =
      some (s,push p.wordWidth t (entered t f zs d) ds next,.call) := by
  rw [Conc.transition,expr]
  dsimp only
  have run := plan.run
  cases target with
  | extern n => exact False.elim (internal n rfl)
  | _ => unfold Conc.call; dsimp only; rw [ite_eq_right bound]; rw [run]; rfl

theorem pushUsed (act : Active p types s c t env g a ft) :
    let u := push p.wordWidth t (entered t f zs d) ds next
    u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length := by
  dsimp only [push,entered,save,List.length_cons]
  rw [List.map_cons,List.sum_cons,act.thread.used,Nat.mul_succ,← Nat.add_assoc,show hwStackBytes [] = 0 from rfl,Nat.zero_add]


def savedGhost (a : ThreadGhost) (y : Ctx) (i : Inst) (rest : WorldPerm) (sig : FuncSig)
    (σ : CallSubst) (q : NomQuant) (f : Func) (j : Inst) (es : List Nat) (z : Ctx) : FrameGhost :=
  ⟨{a.toActivation with ctx := y,inst := i,frameWorld := rest},sig,σ,q,RetSpec.ofFunc f j,es,z⟩

theorem suspended {z : Ctx} {calls : List FuncId}
    (act : Active p types s c t env g a ft)
    (split : Entry.Split p types s t env g a ft i y spent rest)
    (plan : Plan p s g env t target rs sig σ i spent f j zs d)
    (valid : validSig env sig = true) (inst : instantiates a.ctx.names sig.quant σ = true)
    (out : outputs {y with calls} sig ds es σ q = some z)
    (tr : CheckedExpr env a.func ft z next) (check : ∃ w, verifyExpr env a.func z next = some w) :
    FrameWf p types env s.heap g.log g.pools g.atoms t (save t ds next)
      (savedGhost a {y with calls} i rest sig σ q f j es z) := by
  have inv := split.act
  obtain ⟨_,get,ag⟩ := inv.agreement
  have wf := inv.context
  refine ⟨⟨inv.func,⟨_,get,ag.values,ag.caps⟩,⟨wf.floor,wf.count,wf.top,wf.closed⟩,inv.valsClosed,
    inv.capsClosed,inv.realizes,inv.regsSat,inv.resources,inv.linked,inv.stack⟩,
    ?_,readable act split.op,View.refl _,⟨?_,out,valid,plan.retVals,plan.retCaps,plan.ex,rfl,
      plan.agree⟩,⟨ft,act.ty,tr,check⟩⟩
  · intro ft' get
    cases act.ty.symm.trans get
    exact .step split.ctrl (ScopeStep.same rfl rfl) rfl rfl
  change instantiates y.names _ _ = true
  rw [split.names]; exact inst

private theorem internalCallGhost (act : Active p types s c t env g a ft)
    (expr : t.expr = .call target rs cs ds es σ q next)
    (internal : Internal target) (bound : ¬ t.stackUsed + callFrameOverhead p.wordWidth > limit) :
    Witness p types mmio ext limit s env g c := by
  have tr := act.trace
  rw [expr] at tr
  obtain ⟨z,run,_,trace⟩ := tr.call_inv
  obtain ⟨w,check⟩ := act.check
  rw [expr,verifyExpr] at check
  obtain ⟨_,eq,check⟩ := option_bind_some check
  cases run.symm.trans eq
  obtain ⟨⟨sig,fs⟩,res,run⟩ := option_bind_some run
  obtain ⟨y,input,out⟩ := option_bind_some run
  obtain ⟨i,ready⟩ := Complete.prepare act
  obtain ⟨valid,inst,spent,rest,split,f,j,zs,d,plan⟩ := Entry.prepare act ready internal res input
  obtain ⟨fw,tw,tail,tok,prod,⟨extra,pair,total⟩,edit,kept⟩ := mintGhost act split.op
  let fg := savedGhost a {y with calls := fs.map Func.id ++ y.calls} i rest sig σ q f j es z
  have ok : FrameWf p types env s.heap g.log g.pools g.atoms t (save t ds next) fg :=
    suspended act split plan valid inst out trace ⟨w,check⟩
  obtain ⟨x,ft',get,tr,run,body,hm,ctrl⟩ := plan.activate act tok
  let b : ThreadGhost := ⟨⟨f,x,j,fw⟩,a.rootRet,fg::a.saved,.empty,tw⟩
  let u := push p.wordWidth t (entered t f zs d) ds next
  have v := act.thread.views
  refine commitGhost (b := b) (u := u) act (callRun expr internal bound plan) (.inl rfl)
    kept (fun _ _ => rfl) rfl rfl rfl
    (Nat.le_succ _) rfl edit ⟨v.release,v.current,v.acquire⟩ (pushUsed act)
    ⟨rfl,body,⟨ft',get,tr,run⟩,?_,?_,⟨.refl _ _,ready.ret⟩,?_⟩ (fun _ => ⟨hm,?_⟩)
  · intro ft'' get'
    cases get.symm.trans get'; exact ctrl
  · exact reroute (t := t) (u := u) (fs := save t ds next :: t.callStack)
      (gs := fg::a.saved) ⟨ok,act.frames⟩ rfl rfl (View.refl _)
  · change worldProduct (fw :: rest :: a.saved.map (fun f => f.frameWorld)) = some tw
    rw [worldProduct,worldProduct,prod,Option.bind_some,pair,Option.bind_some,total]
  intro f m
  cases m with
  | head => exact split.hm
  | tail _ m => exact act.saved f m

private theorem internalCallProv {m z} (inv : Prov.ProvInv p types env s g m z) (act : Active p types s c t env g a ft)
    (expr : t.expr = .call target rs cs ds es σ q next)
    (internal : Internal target) (bound : ¬ t.stackUsed + callFrameOverhead p.wordWidth > limit) :
    Result p types mmio ext limit s env g c m z := by
  have tr := act.trace
  rw [expr] at tr
  obtain ⟨z,run,_,trace⟩ := tr.call_inv
  obtain ⟨w,check⟩ := act.check
  rw [expr,verifyExpr] at check
  obtain ⟨_,eq,check⟩ := option_bind_some check
  cases run.symm.trans eq
  obtain ⟨⟨sig,fs⟩,res,run⟩ := option_bind_some run
  obtain ⟨y,input,out⟩ := option_bind_some run
  obtain ⟨i,ready,prior,ret⟩ := Complete.prepareTags act inv
  obtain ⟨valid,inst,spent,rest,split,saved,f,j,zs,d,plan,tags⟩ :=
    Entry.prepareTags act ready internal prior res input
  obtain ⟨fw,tw,tail,tok,prod,⟨extra,pair,total⟩,edit,kept⟩ := mintGhost act split.op
  let fg := savedGhost a {y with calls := fs.map Func.id ++ y.calls} i rest sig σ q f j es z
  have ok : FrameWf p types env s.heap g.log g.pools g.atoms t (save t ds next) fg :=
    suspended act split plan valid inst out trace ⟨w,check⟩
  obtain ⟨x,ft',get,tr,run,body,hm,ctrl,av⟩ := plan.activateTags act tags tok
  let b : ThreadGhost := ⟨⟨f,x,j,fw⟩,a.rootRet,fg::a.saved,.empty,tw⟩
  let u := push p.wordWidth t (entered t f zs d) ds next
  have v := act.thread.views
  refine (commitGhostExact (b := b) (u := u) act (callRun expr internal bound plan) (.inl rfl)
    kept (fun _ _ => rfl) rfl rfl rfl
    (Nat.le_succ _) rfl edit ⟨v.release,v.current,v.acquire⟩ (pushUsed act)
    ⟨rfl,body,⟨ft',get,tr,run⟩,?_,?_,⟨.refl _ _,ready.ret⟩,?_⟩ (fun _ => ⟨hm,?_⟩)).lift act inv ?tags
  case tags =>
    rw [← act.tid]
    exact ⟨fun _ => ⟨⟨av,saved,(activeTags act inv).1.2⟩,Prov.RetRefines.refl _ _,ret⟩,
      (fun _ e => nomatch e)⟩
  · intro ft'' get'
    cases get.symm.trans get'; exact ctrl
  · exact reroute (t := t) (u := u) (fs := save t ds next :: t.callStack)
      (gs := fg::a.saved) ⟨ok,act.frames⟩ rfl rfl (View.refl _)
  · change worldProduct (fw :: rest :: a.saved.map (fun f => f.frameWorld)) = some tw
    rw [worldProduct,worldProduct,prod,Option.bind_some,pair,Option.bind_some,total]
  intro f m
  cases m with
  | head => exact split.hm
  | tail _ m => exact act.saved f m

theorem internalCall (act : Active p types s c t env g a ft)
    (expr : t.expr = .call target rs cs ds es σ q next)
    (internal : Internal target) (bound : ¬ t.stackUsed + callFrameOverhead p.wordWidth > limit) :
    Sound p types mmio ext limit s c :=
  Witness.sound act (internalCallGhost act expr internal bound)

end Frame

theorem call_sound (act : Active p types s c t env g a ft) {target rs cs ds es σ q next}
    (expr : t.expr = .call target rs cs ds es σ q next) (hext : ExternContract p types ext) :
    Sound p types mmio ext limit s c := by
  by_cases over : t.stackUsed + callFrameOverhead p.wordWidth > limit
  · exact call_overflow_sound act expr over
  cases target with
  | extern _ => exact call_extern_sound act expr hext
  | _ => exact Frame.internalCall act expr (fun _ e => nomatch e) over


private theorem callGhost (act : Active p types s c t env g a ft) {target rs cs ds es σ q next}
    (expr : t.expr = .call target rs cs ds es σ q next) (closed : p.hasExtern = false) :
    Witness p types mmio ext limit s env g c := by
  by_cases over : t.stackUsed + callFrameOverhead p.wordWidth > limit
  · exact callOverflowGhost act expr over
  have internal : Entry.Internal target := by
    intro id eq
    subst target
    cases closed.symm.trans (externEnabled act expr)
  exact Frame.internalCallGhost act expr internal over

namespace Tail
open Transfer Output
open SoundnessMemPack (Opening.Fresh)

def names (Γ : NomScope) :=
  Γ.pos ++ Γ.noms.cell ++ Γ.noms.pool ++ Γ.noms.pack ++ Γ.noms.handle

def common (Γ : NomScope) (q : NomQuant) : NomQuant :=
  let n := (names Γ).foldl max 0 + 1
  ⟨List.range' n q.cells.length,List.range' n q.pools.length,List.range' n q.packs.length,
    List.range' n q.handles.length,List.range' n q.pos.length⟩

theorem range (n k : Nat) :
    (List.range' n k).Nodup ∧ ∀ x ∈ List.range' n k, n ≤ x := by
  induction k generalizing n with
  | zero => exact ⟨.nil,fun _ m => nomatch m⟩
  | succ k ih =>
    rw [List.range'_succ]
    obtain ⟨nd,lo⟩ := ih (n+1)
    refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.not_succ_le_self _ (lo n h),nd⟩,?_⟩
    intro x m
    cases m with
    | head => exact Nat.le_refl _
    | tail _ h => exact Nat.le_of_succ_le (lo _ h)

theorem upper (xs : List Nat) (n) :
    n ≤ xs.foldl max n ∧ ∀ k ∈ xs, k ≤ xs.foldl max n := by
  induction xs generalizing n with
  | nil => exact ⟨Nat.le_refl _,fun _ m => nomatch m⟩
  | cons a xs ih =>
    obtain ⟨lo,all⟩ := ih (max n a)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) lo,?_⟩
    intro k mem
    cases mem with
    | head => exact Nat.le_trans (Nat.le_max_right ..) lo
    | tail _ m => exact all _ m

theorem fresh (Γ q) : SoundnessMemPack.Opening.Fresh Γ (common Γ q) := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  let n := (names Γ).foldl max 0 + 1
  have one (xs : List Nat) (len) (inc : ∀ k ∈ xs, k ∈ names Γ) :
      (List.range' n len).Nodup ∧ ∀ k, xs.contains k = true → k ∉ List.range' n len := by
    refine ⟨(range n len).1,fun k m hit => Nat.not_lt_of_ge
      ((upper (names Γ) 0).2 k (inc _ (List.contains_iff_mem.mp m))) ((range n len).2 k hit)⟩
  constructor
  · intro s
    cases s <;> first | exact ⟨.nil,fun _ _ h => nomatch h⟩ | apply one
    all_goals
      intro k m
      unfold names
      repeat' first | exact m | apply List.mem_append.mpr; first | exact .inr m | apply Or.inl
  apply one
  intro k m
  unfold names
  repeat' first | exact m | apply List.mem_append.mpr; apply Or.inl

def merge (w r : ExistsWits) : ExistsWits :=
  ⟨r.cells ++ w.cells,r.pools ++ w.pools,r.packs ++ w.packs,r.handles ++ w.handles,r.pos ++ w.pos⟩

theorem partition {xs ys zs : List Nat}
    (eq : xs.filter (!ys.contains ·) = zs)
    (inv : xs.filter (!zs.contains ·) = ys) (k) :
    k ∈ zs ++ ys ↔ k ∈ xs := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  rw [List.mem_append]
  constructor
  · rintro (m|m)
    · rw [← eq] at m; exact (List.mem_filter.mp m).1
    rw [← inv] at m; exact (List.mem_filter.mp m).1
  intro m
  cases h : ys.contains k with
  | true => exact .inr (List.contains_iff_mem.mp h)
  | false =>
    left; rw [← eq]
    exact List.mem_filter.mpr ⟨m,by rw [h]; rfl⟩

variable {ex q : NomQuant} {w r : ExistsWits} {j : Inst}

theorem extendMerged (dom : r.domain = minus ex w.domain)
    (inv : minus ex (minus ex w.domain) = w.domain)
    (ext : InstExt i (merge w r).domain j) : InstExt i ex j := by
  rw [← dom] at inv
  have noms (s : NomSort) (k : Nat) :
      k ∈ (merge w r).domain.toNomSet.get s ↔ k ∈ ex.toNomSet.get s := by
    cases s <;> try exact Iff.rfl
    all_goals
      dsimp only [merge,ExistsWits.domain,NomQuant.toNomSet,NomMap.get]
      rw [List.map_append]
      first
      | exact partition (congrArg NomQuant.cells dom.symm) (congrArg NomQuant.cells inv) k
      | exact partition (congrArg NomQuant.pools dom.symm) (congrArg NomQuant.pools inv) k
      | exact partition (congrArg NomQuant.packs dom.symm) (congrArg NomQuant.packs inv) k
      | exact partition (congrArg NomQuant.handles dom.symm) (congrArg NomQuant.handles inv) k
  have pos (k) : k ∈ (merge w r).domain.pos ↔ k ∈ ex.pos := by
    dsimp only [merge,ExistsWits.domain]; rw [List.map_append]
    exact partition (congrArg NomQuant.pos dom.symm) (congrArg NomQuant.pos inv) k
  exact ⟨fun s k ne => ext.noms _ _ (fun h => ne ((noms s k).mp h)),
    fun k ne => ext.pos _ (fun h => ne ((pos k).mp h)),ext.shares,
    fun s k m => ext.realizes.1 s k ((noms s k).mpr m),
    fun k m => ext.realizes.2.1 k ((pos k).mpr m),ext.realizes.2.2⟩


theorem ids (vs : List V) (σ : CallSubst) :
    (vs.map σ.substVal).map ValTy.isThreadId = vs.map ValTy.isThreadId := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,ih]
    cases v <;> rfl

variable {f : Func} {σ : CallSubst} {sig : FuncSig} {ren : ExistsWits} {cs : List C}
  {target : CallTarget} {rs ks : List Nat} {zs : List RawVal} {spent rest : WorldPerm}
  {d : RegDep t.acqView}

theorem refineRet (act : Active p types s c t env g a ft)
    (plan : Entry.Plan p s g env t target rs sig σ i spent f j zs d)
    (valid : validSig env sig = true)
    (inst : instantiates a.ctx.names sig.quant σ = true)
    (fr : SoundnessMemPack.Opening.Fresh a.ctx.names q)
    (inv : minus a.func.quant.existsQuant (minus a.func.quant.existsQuant w.domain) = w.domain)
    (lhs : rename (minus a.func.quant.existsQuant w.domain) q = some r)
    (rhs : rename sig.quant.existsQuant q = some ren)
    (vals : a.func.retVals.map (combine w.toCallSubst r).substVal =
      sig.retVals.map (combine σ ren).substVal)
    (lc : a.func.retCaps.mapM (combine w.toCallSubst r).substCap = some cs)
    (rc : sig.retCaps.mapM (combine σ ren).substCap = some cs) :
    (RetSpec.ofFunc f j).Refines p (RetSpec.ofFunc a.func i) := by
  refine ⟨id,?_,?_⟩
  · change f.retVals.map _ = a.func.retVals.map _
    rw [plan.retVals,← ids sig.retVals (combine σ ren),← vals,ids]
  intro H h log pools atoms tid frame cur vs effs world sat
  obtain ⟨k,ext,v,cap,linked,handles⟩ := sat
  change InstExt j f.quant.existsQuant k at ext
  change RetSpec.ValMatches _ _ _ _ _ _ _ f.retVals _ _ at v
  let g' := {g with log,pools,atoms}
  let s' := {s with heap := h}
  have caps : Caps p g' h tid frame cur k f.retCaps world H := ⟨cap,linked,handles⟩
  rw [plan.retVals] at v
  rw [plan.retCaps] at caps
  rw [plan.ex] at ext
  obtain ⟨closed,total⟩ := domain inst plan.agree
  obtain ⟨st,vm,cm⟩ := unpack (g := g') (s := s') valid closed plan.agree total fr rhs rc ext v caps
  rw [← vals] at vm
  let u := put i k sig.quant.existsQuant q
  let wit := merge w r
  have rel : u.Realizes (pull u wit.toCallSubst) (combine w.toCallSubst r) := realizes u wit
  have cv := (values (g := g') (h := h) (vs := a.func.retVals) rel).mp vm
  have cc := Caps.back rel lc (fun _ _ => .inr rfl) cm
  obtain ⟨j',ext',more⟩ := supply u wit
  have ex := extendMerged (renames lhs fr i k).1 inv ext'
  obtain ⟨Δ,op,_,_,vOk,cOk⟩ := sigInfo act.ctrl.valid
  have vin : ∀ v ∈ a.func.retVals, v.closedIn Δ = true :=
    fun _ m => (Bool.and_eq_true_iff.mp (vOk _ m)).1
  have cin : ∀ c ∈ a.func.retCaps, c.closedIn Δ = true :=
    fun _ m => (Bool.and_eq_true_iff.mp (cOk _ m).2).1
  have inc := act.ctrl.params
  have stable : InstStable a.func.quant.universals u i :=
    ⟨fun _ _ m => (st.noms _ _ (inc.noms m)).symm,
     fun _ m => (st.pos _ (inc.pos m)).symm,fun _ m => (st.shares _ (inc.shares m)).symm⟩
  obtain ⟨b,be,keep⟩ := ex.rebase stable op
  have vc := stableVals (g := g') keep vin (more.values (g := g') (s := s') vin cv)
  have cp := (more.caps (s := s') cin cc).stable keep cin
  exact ⟨world,rfl,b,be,vc,cp.resources,cp.linked,cp.handles⟩


private theorem refineTags (act : Active p types s c t env g a ft)
    (plan : Entry.Plan p s g env t target rs sig σ i spent f j zs d)
    (valid : validSig env sig = true)
    (inst : instantiates a.ctx.names sig.quant σ = true)
    (fr : SoundnessMemPack.Opening.Fresh a.ctx.names q)
    (inv : minus a.func.quant.existsQuant (minus a.func.quant.existsQuant w.domain) = w.domain)
    (lhs : rename (minus a.func.quant.existsQuant w.domain) q = some r)
    (rhs : rename sig.quant.existsQuant q = some ren)
    (vals : a.func.retVals.map (combine w.toCallSubst r).substVal =
      sig.retVals.map (combine σ ren).substVal)
    (lc : a.func.retCaps.mapM (combine w.toCallSubst r).substCap = some cs)
    (rc : sig.retCaps.mapM (combine σ ren).substCap = some cs) :
    Prov.RetRefines p (RetSpec.ofFunc f j) (RetSpec.ofFunc a.func i) := by
  refine ⟨id,?_,?_⟩
  · change f.retVals.map _ = a.func.retVals.map _
    rw [plan.retVals,← ids sig.retVals (combine σ ren),← vals,ids]
  intro H s' g' bm tid frame cur vs effs world k sat
  obtain ⟨ext,v,cap,linked,handles,vt⟩ := sat
  change InstExt j f.quant.existsQuant k at ext
  change RetSpec.ValMatches _ _ _ _ _ _ _ f.retVals _ _ at v
  change Prov.TagCapListLive _ _ _ _ _ _ _ _ f.retCaps _ at cap
  change Tagged p s' g' bm cur k f.retVals vs effs at vt
  have caps : Caps p g' s'.heap tid frame cur k f.retCaps world H :=
    ⟨cap.toCapListVis,linked,handles⟩
  rw [plan.retVals] at v vt
  rw [plan.retCaps] at caps cap
  rw [plan.ex] at ext
  obtain ⟨closed,total⟩ := domain inst plan.agree
  obtain ⟨st,vm,cm⟩ := unpack (g := g') (s := s') valid closed plan.agree total fr rhs rc ext v caps
  obtain ⟨tv,tc⟩ := unpackTags valid closed plan.agree total fr rhs rc ext vt cap
  rw [← vals] at vm tv
  let u := put i k sig.quant.existsQuant q
  let wit := merge w r
  have rel : u.Realizes (pull u wit.toCallSubst) (combine w.toCallSubst r) := realizes u wit
  have cv := (values (g := g') (h := s'.heap) (vs := a.func.retVals) rel).mp vm
  have tags := (substTags (vs := a.func.retVals) rel).mp tv
  have bound := (tagList rel lc).2 (fun _ _ => .inr rfl) tc
  have cc := Caps.back rel lc (fun _ _ => .inr rfl) cm
  obtain ⟨j',ext',more⟩ := supply u wit
  have ex := extendMerged (renames lhs fr i k).1 inv ext'
  obtain ⟨Δ,op,_,_,vOk,cOk⟩ := sigInfo act.ctrl.valid
  have vin : ∀ v ∈ a.func.retVals, v.closedIn Δ = true :=
    fun _ m => (Bool.and_eq_true_iff.mp (vOk _ m)).1
  have cin : ∀ c ∈ a.func.retCaps, c.closedIn Δ = true :=
    fun _ m => (Bool.and_eq_true_iff.mp (cOk _ m).2).1
  have inc := act.ctrl.params
  have stable : InstStable a.func.quant.universals u i :=
    ⟨fun _ _ m => (st.noms _ _ (inc.noms m)).symm,
     fun _ m => (st.pos _ (inc.pos m)).symm,fun _ m => (st.shares _ (inc.shares m)).symm⟩
  obtain ⟨b,be,keep⟩ := ex.rebase stable op
  have vc := stableVals (g := g') keep vin (more.values (g := g') (s := s') vin cv)
  have cp := (more.caps (s := s') cin cc).stable keep cin
  exact ⟨world,b,rfl,be,vc,Prov.TagCapListLive.rebase keep cin (more.tags cin bound),
    cp.linked,cp.handles,stableTags keep vin (more.tagVals vin cv tags)⟩


theorem finish (act : Active p types s c t env g a ft)
    (split : Entry.Split p types s t env g a ft i y spent rest)
    (done : y.finish = true) :
    t.hwStack = [] ∧ PCM.op spent (.stackTopPerm t.tid t.frameId) = some a.frameWorld := by
  have cap : Caps p g s.heap t.tid t.frameId t.curView i (y.liveCaps.map Prod.snd)
      rest (some (ChildAt env s g)) :=
    ⟨split.act.resources,Caps.link split.act.resources,(Transfer.handles act.idx).mp split.hm⟩
  obtain ⟨empty,b,sat,op⟩ := Transfer.finish split.act.context split.act.stack cap
    (show y.consume [] [] = some y from rfl) done
  cases sat.resources
  cases (PCM.op_unit_left _).symm.trans op
  exact ⟨empty,split.op⟩

private theorem replaceGhost (act : Active p types s c t env g a ft)
    (op : PCM.op spent (.stackTopPerm t.tid t.frameId) = some a.frameWorld) :
    ∃ fw tw, PCM.op (.stackTopPerm t.tid t.nextFrameId) spent = some fw ∧
      worldProduct (fw :: a.saved.map (fun f => f.frameWorld)) = some tw ∧
      Frame.Edit g.globalWorld t.tid (t.nextFrameId+1) a.threadWorld tw ∧
      Frame.SameHandles a.threadWorld tw := by
  obtain ⟨fw,tw,tail,tok,prod,⟨extra,pair,total⟩,edit,kept⟩ := Frame.mintGhost act op
  rw [PCM.op_comm] at pair
  obtain ⟨new,join,drop⟩ := PCM.op_assoc_left pair total
  refine ⟨fw,new,tok,?_,edit.thenDrop (key := .stackTop t.tid t.frameId) ?_ drop,
    fun m => (Frame.dropStack ((PCM.op_comm ..).trans drop) m).trans (kept m)⟩
  · rw [worldProduct,prod]; exact join
  intro fixed
  have same := (Frame.pop act op).same (.stackTop t.tid t.frameId)
    (Or.inr (Nat.le_of_succ_le (Or.resolve_left fixed (fun ne => ne rfl))))
  rw [PCM.op_comm] at op
  have slot := SortedFinMap.op_lookup op (.stackTop t.tid t.frameId)
  rw [WorldPerm.stackTopPerm,SortedFinMap.lookup_singleton_eq] at slot
  have empty := Perm.exclusive_share_one _ _ slot
  rw [← same,empty,PCM.op_unit_right] at slot
  cases slot

theorem replace (act : Active p types s c t env g a ft)
    (op : PCM.op spent (.stackTopPerm t.tid t.frameId) = some a.frameWorld) :
    ∃ fw tw, PCM.op (.stackTopPerm t.tid t.nextFrameId) spent = some fw ∧
      worldProduct (fw :: a.saved.map (fun f => f.frameWorld)) = some tw ∧
      Frame.Edit g.globalWorld t.tid (t.nextFrameId+1) a.threadWorld tw := by
  obtain ⟨fw,tw,tok,prod,edit,_⟩ := replaceGhost act op
  exact ⟨fw,tw,tok,prod,edit⟩

private theorem enterGhost (act : Active p types s c t env g a ft)
    (expr : t.expr = .tailCall target rs ks σ w)
    (ready : Complete.Ready p types s t env g a ft i)
    (split : Entry.Split p types s t env g a ft i y spent rest)
    (plan : Entry.Plan p s g env t target rs sig σ i spent f j zs d)
    (done : y.finish = true)
    (ref : (RetSpec.ofFunc f j).Refines p (RetSpec.ofFunc a.func i)) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨empty,op⟩ := finish act split done
  obtain ⟨fw,tw,tok,prod,edit,kept⟩ := replaceGhost act op
  obtain ⟨x,ft',get,tr,run,body,hm,ctrl⟩ := plan.activate act tok
  let b : ThreadGhost := ⟨⟨f,x,j,fw⟩,a.rootRet,a.saved,.empty,tw⟩
  let u := Entry.entered t f zs d
  have v := act.thread.views
  have step : Conc.transition p ft mmio ext limit s t c = some (s,u,.call) := by
    rw [Conc.transition,expr]
    dsimp only
    rw [empty,plan.run]; rfl
  refine Frame.commitGhost (b := b) act step (.inl rfl) kept (fun _ _ => rfl)
    rfl rfl rfl (Nat.le_succ _) rfl edit
    ⟨v.release,v.current,v.acquire⟩ ?_ ⟨rfl,body,⟨ft',get,tr,run⟩,?_,?_,ready.ret.refine ref,prod⟩
    (fun _ => ⟨hm,act.saved⟩)
  · have used := act.thread.used
    rw [empty] at used; exact used
  · intro ft'' get'
    cases get.symm.trans get'; exact ctrl
  exact Frame.reroute act.frames rfl rfl (View.refl _)

private theorem enterProv {m z} (inv : Prov.ProvInv p types env s g m z) (act : Active p types s c t env g a ft)
    (expr : t.expr = .tailCall target rs ks σ w)
    (ready : Complete.Ready p types s t env g a ft i)
    (split : Entry.Split p types s t env g a ft i y spent rest)
    (plan : Entry.Plan p s g env t target rs sig σ i spent f j zs d)
    (tags : Entry.PlanTags p s g m t spent f j zs d)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (edge : Prov.RetRefines p (RetSpec.ofFunc f j) (RetSpec.ofFunc a.func i))
    (done : y.finish = true)
    (ref : (RetSpec.ofFunc f j).Refines p (RetSpec.ofFunc a.func i)) :
    Result p types mmio ext limit s env g c m z := by
  obtain ⟨empty,op⟩ := finish act split done
  obtain ⟨fw,tw,tok,prod,edit,kept⟩ := replaceGhost act op
  obtain ⟨x,ft',get,tr,run,body,hm,ctrl,av⟩ := plan.activateTags act tags tok
  let b : ThreadGhost := ⟨⟨f,x,j,fw⟩,a.rootRet,a.saved,.empty,tw⟩
  let u := Entry.entered t f zs d
  have v := act.thread.views
  have step : Conc.transition p ft mmio ext limit s t c = some (s,u,.call) := by
    rw [Conc.transition,expr]
    dsimp only
    rw [empty,plan.run]; rfl
  refine (Frame.commitGhostExact (b := b) act step (.inl rfl) kept (fun _ _ => rfl)
    rfl rfl rfl (Nat.le_succ _) rfl edit
    ⟨v.release,v.current,v.acquire⟩ ?_ ⟨rfl,body,⟨ft',get,tr,run⟩,?_,?_,ready.ret.refine ref,prod⟩
    (fun _ => ⟨hm,act.saved⟩)).lift act inv ?tags
  case tags =>
    rw [← act.tid]
    exact ⟨fun _ => ⟨⟨av,(activeTags act inv).1.2⟩,ret.refine edge⟩,(fun _ e => nomatch e)⟩
  · have used := act.thread.used
    rw [empty] at used; exact used
  · intro ft'' get'
    cases get.symm.trans get'; exact ctrl
  exact Frame.reroute act.frames rfl rfl (View.refl _)

theorem enter (act : Active p types s c t env g a ft)
    (expr : t.expr = .tailCall target rs ks σ w)
    (ready : Complete.Ready p types s t env g a ft i)
    (split : Entry.Split p types s t env g a ft i y spent rest)
    (plan : Entry.Plan p s g env t target rs sig σ i spent f j zs d)
    (done : y.finish = true)
    (ref : (RetSpec.ofFunc f j).Refines p (RetSpec.ofFunc a.func i)) :
    Sound p types mmio ext limit s c :=
  Witness.sound act (enterGhost act expr ready split plan done ref)

end Tail


private theorem tailCallGhost (act : Active p types s c t env g a ft) {target rs ks σ w}
    (expr : t.expr = .tailCall target rs ks σ w) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨z,run⟩ := act.check
  rw [expr,verifyExpr] at run
  have internal : Entry.Internal target := by
    intro n eq
    subst target; cases run
  unfold tail at run
  split at run <;> try contradiction
  obtain ⟨⟨sig,fs⟩,res,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨y,input,run⟩ := option_bind_some run
  obtain ⟨_,done,run⟩ := option_bind_some run
  obtain ⟨_,inv,run⟩ := option_bind_some run
  obtain ⟨r,lhs,run⟩ := option_bind_some run
  obtain ⟨ren,rhs,run⟩ := option_bind_some run
  obtain ⟨_,vals,run⟩ := option_bind_some run
  obtain ⟨cs,lc,run⟩ := option_bind_some run
  obtain ⟨cs',rc,run⟩ := option_bind_some run
  obtain ⟨_,caps,_⟩ := option_bind_some run
  cases of_decide_eq_true (passed caps)
  obtain ⟨i,ready⟩ := Complete.prepare act
  obtain ⟨valid,inst,spent,rest,split,f,j,zs,d,plan⟩ := Entry.prepare act ready internal res input
  have fr := Tail.fresh y.names (minus a.func.quant.existsQuant w.domain)
  have incl : SoundnessMemPack.Opening.Fresh a.ctx.names
      (Tail.common y.names (minus a.func.quant.existsQuant w.domain)) := by
    rw [← split.names]; exact fr
  exact Tail.enterGhost act expr ready split plan (passed done)
    (Tail.refineRet act plan valid inst incl (of_decide_eq_true (passed inv)) lhs rhs
      (of_decide_eq_true (passed vals)) lc rc)

theorem tailCall_sound (act : Active p types s c t env g a ft) {target rs ks σ w}
    (expr : t.expr = .tailCall target rs ks σ w) :
    Sound p types mmio ext limit s c :=
  Witness.sound act (tailCallGhost act expr)

private theorem tailCallProv {m z} (prov : Prov.ProvInv p types env s g m z) (act : Active p types s c t env g a ft) {target rs ks σ w}
    (expr : t.expr = .tailCall target rs ks σ w) :
    Result p types mmio ext limit s env g c m z := by
  obtain ⟨z,run⟩ := act.check
  rw [expr,verifyExpr] at run
  have internal : Entry.Internal target := by
    intro n eq
    subst target; cases run
  unfold tail at run
  split at run <;> try contradiction
  obtain ⟨⟨sig,fs⟩,res,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨y,input,run⟩ := option_bind_some run
  obtain ⟨_,done,run⟩ := option_bind_some run
  obtain ⟨_,inv,run⟩ := option_bind_some run
  obtain ⟨r,lhs,run⟩ := option_bind_some run
  obtain ⟨ren,rhs,run⟩ := option_bind_some run
  obtain ⟨_,vals,run⟩ := option_bind_some run
  obtain ⟨cs,lc,run⟩ := option_bind_some run
  obtain ⟨cs',rc,run⟩ := option_bind_some run
  obtain ⟨_,caps,_⟩ := option_bind_some run
  cases of_decide_eq_true (passed caps)
  obtain ⟨i,ready,prior,ret⟩ := Complete.prepareTags act prov
  obtain ⟨valid,inst,spent,rest,split,_,f,j,zs,d,plan,tags⟩ :=
    Entry.prepareTags act ready internal prior res input
  have fr := Tail.fresh y.names (minus a.func.quant.existsQuant w.domain)
  have incl : SoundnessMemPack.Opening.Fresh a.ctx.names
      (Tail.common y.names (minus a.func.quant.existsQuant w.domain)) := by
    rw [← split.names]; exact fr
  exact Tail.enterProv prov act expr ready split plan tags ret
    (Tail.refineTags act plan valid inst incl (of_decide_eq_true (passed inv)) lhs rhs
      (of_decide_eq_true (passed vals)) lc rc) (passed done)
    (Tail.refineRet act plan valid inst incl (of_decide_eq_true (passed inv)) lhs rhs
      (of_decide_eq_true (passed vals)) lc rc)


private theorem controlProv {m z} (act : Active p types s c t env g a ft)
    (inv : Prov.ProvInv p types env s g m z) (closed : p.hasExtern = false)
    (notStep : ∀ i next, t.expr ≠ .step i next)
    (notBranch : ∀ cond arms, t.expr ≠ .branch cond arms) :
    Result p types mmio ext limit s env g c m z := by
  cases expr : t.expr with
  | step _ _ => exact False.elim (notStep _ _ expr)
  | branch _ _ => exact False.elim (notBranch _ _ expr)
  | exit => exact (exitPreserved act expr).result inv
  | trap => exact (trapPreserved act expr).result inv
  | jp => exact (jpPreserved act expr).result inv
  | jmp => exact (jmpPreserved act expr).result inv
  | loop => exact (loopPreserved act expr).result inv
  | contLoop => exact (contLoopPreserved act expr).result inv
  | call target =>
    by_cases over : t.stackUsed + callFrameOverhead p.wordWidth > limit
    · exact (callOverflowPreserved act expr over).result inv
    have internal : Entry.Internal target := by
      intro id eq
      subst target
      cases closed.symm.trans (externEnabled act expr)
    exact Frame.internalCallProv inv act expr internal over
  | tailCall => exact tailCallProv inv act expr
  | ret =>
    cases stack : t.callStack with
    | nil =>
      cases eq : t.tid with
      | zero => exact (retMainPreserved act expr stack eq).result inv
      | succ n => exact retChildProv act inv expr stack (by rw [eq]; exact Nat.succ_pos n)
    | cons f fs =>
      have frames := act.frames
      rw [stack] at frames
      cases saved : a.saved <;> rw [saved] at frames
      · cases frames
      exact Frame.restoreProv act inv expr stack saved frames.1 frames.2
  | threadJoin => exact threadJoinProv inv act expr

end SoundnessControl

open SoundnessControl in
theorem step_nonbranch_control_sound {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
    {t : ThreadState} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next)
    (notBranch : ∀ cond arms, t.expr ≠ .branch cond arms) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨env,g,a,ft,act⟩ := SoundnessControl.select wf choice get
  cases expr : t.expr with
  | step _ _ => exact False.elim (notStep _ _ expr)
  | branch _ _ => exact False.elim (notBranch _ _ expr)
  | exit => exact exit_sound act expr
  | trap => exact trap_sound act expr
  | jp => exact jp_sound act expr
  | jmp => exact jmp_sound act expr
  | loop => exact loop_sound act expr
  | contLoop => exact contLoop_sound act expr
  | call => exact call_sound act expr hext
  | tailCall => exact tailCall_sound act expr
  | ret => exact ret_sound act expr
  | threadJoin => exact threadJoin_sound act expr

open SoundnessControl in
theorem step_nonbranch_control_ghost_internal {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next)
    (notBranch : ∀ cond arms, t.expr ≠ .branch cond arms)
    (notExtern : ∀ id rs cs ds es σ q next, t.expr ≠ .call (.extern id) rs cs ds es σ q next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨a,ft,act⟩ := selectGiven wf choice get idx valid
  cases expr : t.expr with
  | step _ _ => exact False.elim (notStep _ _ expr)
  | branch _ _ => exact False.elim (notBranch _ _ expr)
  | exit => exact exitGhost act expr
  | trap => exact trapGhost act expr
  | jp => exact jpGhost act expr
  | jmp => exact jmpGhost act expr
  | loop => exact loopGhost act expr
  | contLoop => exact contLoopGhost act expr
  | call target rs cs ds es σ q next =>
    by_cases over : t.stackUsed + callFrameOverhead p.wordWidth > limit
    · exact callOverflowGhost act expr over
    have internal : Entry.Internal target := by
      intro id eq; subst target; exact notExtern id rs cs ds es σ q next expr
    exact Frame.internalCallGhost act expr internal over
  | tailCall => exact tailCallGhost act expr
  | ret => exact retGhost act expr
  | threadJoin => exact threadJoinGhost act expr

open SoundnessControl in
theorem step_nonbranch_control_ghost {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (closed : p.hasExtern = false)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next)
    (notBranch : ∀ cond arms, t.expr ≠ .branch cond arms) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨a,ft,act⟩ := selectGiven wf choice get idx valid
  cases expr : t.expr with
  | step _ _ => exact False.elim (notStep _ _ expr)
  | branch _ _ => exact False.elim (notBranch _ _ expr)
  | exit => exact exitGhost act expr
  | trap => exact trapGhost act expr
  | jp => exact jpGhost act expr
  | jmp => exact jmpGhost act expr
  | loop => exact loopGhost act expr
  | contLoop => exact contLoopGhost act expr
  | call => exact callGhost act expr closed
  | tailCall => exact tailCallGhost act expr
  | ret => exact retGhost act expr
  | threadJoin => exact threadJoinGhost act expr

open SoundnessControl in
theorem step_nonbranch_control_prov {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap}
    {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (closed : p.hasExtern = false)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next)
    (notBranch : ∀ cond arms, t.expr ≠ .branch cond arms) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      (s'.status = .running → ∃ ed,
        Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
        Prov.UnaryEdit p types s s' m ev ed) := by
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨a,ft,act⟩ := selectGiven wf choice get idx valid
  obtain ⟨_,_,_,run,step,heap,pres⟩ := controlProv (mmio := mmio) (ext := ext) (limit := limit)
    act inv closed notStep notBranch
  exact ⟨_,_,_,run,step,fun live => ⟨.keep,pres live,
    .keep (congrArg ViewHeap.raw heap) (congrArg ViewHeap.msgs heap)⟩⟩

end LambekSpec

