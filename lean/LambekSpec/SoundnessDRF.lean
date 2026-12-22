import LambekSpec.Soundness
import LambekSpec.SoundnessProgress
import LambekSpec.ConcViewHB

/-! Typed data-race freedom for finite schedules. Each past access has its own
set of pools. Membership ties the existential witness for the pool capability
to the universal obligation on all copies of the destruction token. Quantifying
over the set lets us transport nested loans simultaneously. -/
namespace LambekSpec
open Conc

variable {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
  {limit : Nat} {s s' : ConcState} {cs : List SchedChoice}

/-- Events in execution order. A terminal state consumes no more choices. -/
def runTrace (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) : List SchedChoice → List TraceEvent
  | [] => []
  | c :: tail =>
    match s.status with
    | .running =>
      match stepConc p types mmio ext limit s c with
      | .ok u ev => traced s ev :: runTrace p types mmio ext limit u tail
      | .stuck => []
    | _ => []

/-- A schedule, its emitted events, and its final machine state. -/
inductive TraceSteps (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) : ConcState → List SchedChoice → List TraceEvent → ConcState → Prop where
  | nil {s : ConcState} : TraceSteps p types mmio ext limit s [] [] s
  | stop {s : ConcState} {cs : List SchedChoice} : s.status ≠ .running → TraceSteps p types mmio ext limit s cs [] s
  | cons {s s' : ConcState} {cs : List SchedChoice} {c ev es u} : AdmissibleChoice p s c →
      stepConc p types mmio ext limit s c = .ok s' ev →
      TraceSteps p types mmio ext limit s' cs es u →
      TraceSteps p types mmio ext limit s (c :: cs) (traced s ev :: es) u

theorem runTrace_steps (wf : ConcStateWf p types s) (closed : p.hasExtern = false)
    (sched : AdmissibleSchedule p types mmio ext limit s cs) :
    TraceSteps p types mmio ext limit s cs (runTrace p types mmio ext limit s cs)
      (runSteps p types mmio ext limit s cs) := by
  induction cs generalizing s with
  | nil => exact .nil
  | cons c cs ih =>
    cases status : s.status with
    | running =>
      have choice : AdmissibleChoice p s c := sched [] c cs rfl status
      obtain ⟨u,ev,step,next⟩ := stepConc_sound (mmio := mmio) (ext := ext) (limit := limit) wf
        (ExternContract.closed closed) choice
      rw [runTrace, runSteps, status, step]
      refine .cons choice step (ih next ?_)
      intro pre d tail eq
      have sub := sched (c :: pre) d tail (by rw [eq]; rfl)
      rw [runSteps, status, step] at sub
      exact sub
    | _ =>
      rw [runTrace, runSteps, status]
      exact .stop (by rw [status]; intro h; cases h)

theorem runTrace_length (wf : ConcStateWf p types s) (closed : p.hasExtern = false)
    (sched : AdmissibleSchedule p types mmio ext limit s cs) :
    let es := runTrace p types mmio ext limit s cs
    es.length ≤ cs.length ∧
      ((runSteps p types mmio ext limit s cs).status = .running → es.length = cs.length) := by
  have bound {es u} (tr : TraceSteps p types mmio ext limit s cs es u) :
      es.length ≤ cs.length ∧ (u.status = .running → es.length = cs.length) := by
    clear wf sched
    induction tr with
    | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | stop done => exact ⟨Nat.zero_le _, fun h => False.elim (done h)⟩
    | cons _ _ _ ih => exact ⟨Nat.succ_le_succ ih.1, fun h => congrArg Nat.succ (ih.2 h)⟩
  exact bound (runTrace_steps wf closed sched)

namespace TypedDRF
open Conc

variable {env : Verify.Env} {g g' : ConcGhost} {c : SchedChoice} {ev : ConcEvent} {x : TraceEvent}
  {es : List TraceEvent} {i l b o n ts pid tid : Nat} {a : ThreadGhost} {pe : PoolEntry}
  {k : Key} {w : WorldPerm} {v : Perm} {A B P : Nat → Prop}

private abbrev Owner := Sum Nat Nat

private inductive Held (g : ConcGhost) (k : Key) : Owner → Perm → Prop where
  | thread {tid : Nat} {a : ThreadGhost} : g.threads.find? tid = some a → Held g k (.inl tid) (a.threadWorld.lookup k)
  | pool {pid : Nat} {pe : PoolEntry} {w : WorldPerm} : g.pools.find? pid = some pe → w ∈ pe.worlds → Held g k (.inr pid) (w.lookup k)

private theorem Held.factor {z} (h : Held g k z v) (sep : g.Separated) :
    ∃ r, PCM.op v r = some (g.globalWorld.lookup k) := by
  cases h with
  | thread atT =>
    obtain ⟨_,op⟩ := (LambekSpec.thread_global_factor) sep atT
    exact ⟨_,SortedFinMap.op_lookup op k⟩
  | pool atP mem =>
    obtain ⟨_,op⟩ := (LambekSpec.pool_global_factor) sep atP mem
    exact ⟨_,SortedFinMap.op_lookup op k⟩

private theorem Held.present {z} (h : Held g k z v) (sep : g.Separated) (ne : v ≠ .empty) :
    g.globalWorld.lookup k ≠ .empty := by
  obtain ⟨_,op⟩ := h.factor sep
  intro eq
  rw [eq] at op
  obtain ⟨_,join,_⟩ := PCM.op_assoc_left op (Perm.op_empty_right (.share .one))
  exact ne (Perm.exclusive_share_one _ _ join)

private def Full (v : Perm) := v = .share .one ∨ v = .uninit

private theorem Full.excl (h : Full v) : PCM.Exclusive v := by
  rcases h with rfl | rfl
  · exact Perm.exclusive_share_one
  · exact Perm.exclusive_uninit

private theorem Held.full {z} (h : Held g k z v) (sep : g.Separated) (f : Full v) :
    Full (g.globalWorld.lookup k) := by
  obtain ⟨_,op⟩ := h.factor sep
  rw [f.excl _ _ op, PCM.op_unit_right] at op
  exact Option.some.inj op ▸ f

private theorem Held.unique {z y u} (h : Held g k z v) (sep : g.Separated) (f : Full v)
    (other : Held g k y u) (ne : u ≠ .empty) : z = y := by
  cases h with
  | thread atT =>
    cases other with
    | thread atU => exact congrArg Sum.inl ((LambekSpec.thread_unique) sep atT atU f.excl ne)
    | pool atP mem =>
      obtain ⟨_,op⟩ := (LambekSpec.thread_pool_op) sep atT atP mem
      exact False.elim ((LambekSpec.exclude_part) op f.excl ne)
  | @pool j _ _ atP mem =>
    cases other with
    | thread atT =>
      obtain ⟨_,op⟩ := (LambekSpec.thread_pool_op) sep atT atP mem
      rw [PCM.op_comm] at op
      exact False.elim ((LambekSpec.exclude_part) op f.excl ne)
    | @pool q _ _ atQ mem' =>
      by_cases eq : j = q
      · exact congrArg Sum.inr eq
      obtain ⟨_,op⟩ := (LambekSpec.pair_op) Prod.snd ((LambekSpec.pool_product) sep)
        ((LambekSpec.pool_member) atP mem) ((LambekSpec.pool_member) atQ mem')
        (fun h => eq (congrArg Prod.fst h))
      exact False.elim ((LambekSpec.exclude_part) op f.excl ne)

private def Mark (A P : Nat → Prop) : Owner → Prop
  | .inl t => A t
  | .inr q => P q

private def KeyWitness (g : ConcGhost) (A P : Nat → Prop) (k : Key) :=
  (g.globalWorld.lookup k = .imm ∨ g.globalWorld.lookup k = .empty) ∨
  ∃ z v, Held g k z v ∧ v ≠ .empty ∧ Mark A P z

private theorem KeyWitness.force {z} (h : KeyWitness g A P k) (sep : g.Separated)
    (owner : Held g k z v) (full : Full v) : Mark A P z := by
  rcases h with retire | ⟨_,_,other,ne,marked⟩
  · rcases owner.full sep full with f | f <;> rcases retire with e | e <;> cases f.symm.trans e
  exact (owner.unique sep full other ne).symm ▸ marked

private def UniversalAhead (g : ConcGhost) (A P : Nat → Prop) (next : Nat) (k : Key) :=
  ∀ ⦃z v⦄, Held g k z v → AtomicOrDead next k v → Mark A P z

private structure Pools (s : ConcState) (g : ConcGhost) (A P : Nat → Prop) : Prop where
  existsEntry : ∀ q, P q → ∃ e, g.pools.find? q = some e
  cap : ∀ q, P q → KeyWitness g A P (.poolCap q)
  dead : ∀ q, P q → UniversalAhead g A P s.heap.raw.nextLoc (.poolDead q)

private structure Move (p : Prog) (types : ProgTypes) (env : Verify.Env)
    (s : ConcState) (g : ConcGhost) (c : SchedChoice) (s' : ConcState) (g' : ConcGhost)
    (ev : ConcEvent) (A B : Nat → Prop) : Prop where
  valid : ConcGhost.Valid p types s env g
  step : GhostStep p types s env g c s' g' ev
  running : s'.status = .running
  keep : ∀ t, A t → B t
  fork : ∀ t, ev.action = .spawn t → A c.tid → B t
  join : ∀ t, ev.action = .join t → A t → B c.tid

private def extend (g g' : ConcGhost) (c : SchedChoice) (A P : Nat → Prop) (q : Nat) :=
  (∃ e, g'.pools.find? q = some e) ∧
  (P q ∨ (A c.tid ∧ ∃ a, g.threads.find? c.tid = some a ∧
    a.threadWorld.lookup (.poolCap q) ≠ .empty))

private theorem poolPos (valid : ConcGhost.Valid p types s env g)
    (atP : g.pools.find? pid = some pe) : 0 < pid := by
  apply Nat.pos_of_ne_zero
  intro eq
  subst pid
  rw [(valid.heap _ (packLogExt_refl _) valid.history).loans.static] at atP
  cases atP

private theorem deadCap (valid : ConcGhost.Valid p types s env g)
    (atP : g.pools.find? pid = some pe) (dead : pe.alive = false) :
    g.globalWorld.lookup (.poolCap pid) = .empty := by
  by_cases eq : g.globalWorld.lookup (.poolCap pid) = .empty
  · exact eq
  rcases (valid.heap _ (packLogExt_refl _) valid.history).loans.authority pid eq with
    zero | ⟨_,get,live⟩
  · exact False.elim (Nat.ne_of_gt (poolPos valid atP) zero)
  cases Option.some.inj (get.symm.trans atP)
  cases dead.symm.trans live

private theorem liveTokens (valid : ConcGhost.Valid p types s env g)
    (atP : g.pools.find? pid = some pe) (live : pe.alive = true) :
    UniversalAhead g A P s.heap.raw.nextLoc (.poolDead pid) := by
  intro z v h used
  obtain ⟨_,get,dead⟩ := (valid.heap _ (packLogExt_refl _) valid.history).loans.destroyed pid
    (h.present valid.separated used)
  cases Option.some.inj (get.symm.trans atP)
  cases dead.symm.trans live

private theorem Move.witness (m : Move p types env s g c s' g' ev A B)
    (ps : Pools s g A P) (old : KeyWitness g A P k)
    (target : (∃ l b, k = .slot l b ∧ l < s.heap.raw.nextLoc ∧ ∀ st, ev.action ≠ .free l st) ∨
      ∃ q e, k = .poolCap q ∧ g.pools.find? q = some e) :
    KeyWitness g' B (extend g g' c A P) k := by
  have tracked : TrackedKey s.heap.raw.nextLoc k := by
    rcases target with ⟨_,_,rfl,lt,_⟩ | ⟨_,_,rfl,get⟩
    · exact lt
    exact poolPos m.valid get
  have stay (h : g.globalWorld.lookup k = .imm ∨ g.globalWorld.lookup k = .empty) :
      KeyWitness g' B (extend g g' c A P) k := by
    left
    apply m.step.perm.immOrEmptyStay k _ h
    rcases target with ⟨_,_,rfl,lt,_⟩ | ⟨_,_,rfl,get⟩
    · exact lt
    exact ⟨_,get⟩
  rcases old with ret | ⟨z,v,held,ne,mark⟩
  · exact stay ret
  cases held with
  | @thread t tg get =>
    change A t at mark
    by_cases actor : t = c.tid
    · subst t
      rcases m.step.perm.actorFlow tg k get tracked ne m.running with
        ⟨_,atT,used⟩ | ⟨j,_,spawn,atT,used⟩ | ⟨q,_,cap,atP,_,_,mem,used⟩ |
        ⟨l,b,st,eq,free⟩ | imm | ⟨q,_,eq,_,atP,dead,_⟩
      · exact .inr ⟨_,_,.thread atT,used,m.keep _ mark⟩
      · exact .inr ⟨_,_,.thread atT,used,m.fork _ spawn mark⟩
      · exact .inr ⟨_,_,.pool atP mem,used,show extend g g' c A P q from
          ⟨⟨_,atP⟩,.inr ⟨mark,_,get,cap⟩⟩⟩
      · rcases target with ⟨_,_,rfl,_,no⟩ | ⟨_,_,rfl,_⟩ <;> cases eq
        exact False.elim (no _ free)
      · obtain ⟨_,op⟩ := (Held.thread (k := k) get).factor m.valid.separated
        rw [imm] at op
        exact stay (.inl (perm_op_imm_left op))
      · subst k
        exact .inl (.inr (deadCap (m.step.valid' m.running) atP dead))
    have noSpawn : ev.action ≠ .spawn t := by
      intro spawn
      have rel := m.valid.threads _ (packLogExt_refl _) t
      unfold ConcGhost.ThreadAt at rel
      rw [get,(m.step.handles.spawn _ spawn).2.2.1] at rel
      cases rel
    by_cases join : ev.action = .join t
    · obtain ⟨_,atT,used⟩ := m.step.perm.joinFlow t tg k join get tracked ne m.running
      exact .inr ⟨_,_,.thread atT,used,m.join _ join mark⟩
    exact .inr ⟨_,_,.thread ((m.step.other t actor noSpawn join).1.trans get),ne,m.keep t mark⟩
  | @pool q e u atP mem =>
    change P q at mark
    have retained (e' : PoolEntry) (get : g'.pools.find? q = some e')
        (has : ∃ w ∈ e'.worlds, w.lookup k ≠ .empty) :
        KeyWitness g' B (extend g g' c A P) k := by
      obtain ⟨_,mem',used⟩ := has
      exact .inr ⟨_,_,.pool get mem',used,show extend g g' c A P q from ⟨⟨_,get⟩,.inl mark⟩⟩
    cases alive : e.alive with
    | true =>
      rcases m.step.perm.poolFlow q e u k atP alive mem tracked ne m.running with
        ⟨_,get,_,has⟩ | ⟨_,_,_,_,get,_,has,_⟩
      · exact retained _ get has
      exact retained _ get has
    | false =>
      rcases m.step.perm.deadPoolFlow q e u k atP alive mem tracked ne m.running with
        ⟨_,get,_,has⟩ | ⟨_,_,get,token,atT,used⟩
      · exact retained _ get has
      exact .inr ⟨_,_,.thread atT,used,m.keep _ (ps.dead q mark (.thread get) token)⟩

private theorem Move.universal (m : Move p types env s g c s' g' ev A B)
    (ps : Pools s g A P) (old : UniversalAhead g A P s.heap.raw.nextLoc k)
    (prior : ∀ v, AtomicOrDead s'.heap.raw.nextLoc k v → AtomicOrDead s.heap.raw.nextLoc k v)
    (promote : ∀ a l b, g.threads.find? c.tid = some a → k = .slot l b →
      a.threadWorld.lookup (.slot l b) = .share .one → A c.tid)
    (destroy : ∀ a q, g.threads.find? c.tid = some a → k = .poolDead q →
      a.threadWorld.lookup (.poolCap q) = .share .one → A c.tid) :
    UniversalAhead g' B (extend g g' c A P) s'.heap.raw.nextLoc k := by
  intro z v held h
  have used := prior v h
  cases held with
  | @thread t tg atT =>
    rcases m.step.perm.causalOrigin t tg k m.running atT used with
      ⟨_,get,u⟩ | ⟨rflActor,a,get,origin⟩ | ⟨spawn,_,get,u⟩
    · exact m.keep t (old (.thread get) u)
    · subst t
      rcases origin with ⟨l,b,eq,full⟩ | ⟨q,_,eq,full,_⟩ | ⟨j,_,join,atJ,u⟩ |
        ⟨q,_,_,token,atP,_,mem,u⟩
      · exact m.keep _ (promote a l b get eq full)
      · exact m.keep _ (destroy a q get eq full)
      · exact m.join j join (old (.thread atJ) u)
      exact m.keep _ (ps.dead q (old (.pool atP mem) u) (.thread get) token)
    exact m.fork t spawn (old (.thread get) u)
  | @pool q e w atP mem =>
    change extend g g' c A P q
    refine ⟨⟨_,atP⟩,?_⟩
    rcases m.step.perm.poolCausalOrigin q e w k m.running atP mem used with
      ⟨_,_,get,mem',u⟩ | ⟨_,get,u,cap⟩
    · exact .inl (old (.pool get mem') u)
    exact .inr ⟨old (.thread get) u,_,get,cap⟩

private theorem Move.pools (m : Move p types env s g c s' g' ev A B)
    (ps : Pools s g A P) : Pools s' g' B (extend g g' c A P) := by
  have before (q) (h : extend g g' c A P q) :
      (∃ e, g.pools.find? q = some e) ∧ KeyWitness g A P (.poolCap q) ∧
      UniversalAhead g A P s.heap.raw.nextLoc (.poolDead q) := by
    rcases h with ⟨⟨e',atP⟩,old | ⟨mark,a,get,cap⟩⟩
    · exact ⟨ps.existsEntry q old,ps.cap q old,ps.dead q old⟩
    have used := (Held.thread (k := .poolCap q) get).present m.valid.separated cap
    rcases (m.valid.heap _ (packLogExt_refl _) m.valid.history).loans.authority q used with
      zero | ⟨e,hit,live⟩
    · exact False.elim (Nat.ne_of_gt (poolPos (m.step.valid' m.running) atP) zero)
    exact ⟨⟨e,hit⟩,.inr ⟨_,_,.thread get,cap,mark⟩,liveTokens m.valid hit live⟩
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro q h
    obtain ⟨⟨_,hit⟩,cap,_⟩ := before q h
    exact m.witness ps cap (.inr ⟨_,_,rfl,hit⟩)
  intro q h
  obtain ⟨_,cap,old⟩ := before q h
  apply m.universal ps old (fun _ x => x) (by intro _ _ _ _ eq; cases eq)
  intro a j get eq full
  cases eq
  exact cap.force m.valid.separated (.thread get) (.inl full)


-- Close the initial load witness under the live edges of frozen pools.
private def ReachPool (g : ConcGhost) (root q : Nat) :=
  PoolDominates g.pools root q ∧ ∃ e, g.pools.find? q = some e ∧ e.alive = true

private theorem reachPools (valid : ConcGhost.Valid p types s env g) (root : Nat)
    (start : KeyWitness g A (ReachPool g root) (.poolCap root))
    (live : PoolLive g.pools root) : Pools s g A (ReachPool g root) := by
  let Good := fun q => PoolLive g.pools q ∧
    (q ≠ 0 → KeyWitness g A (ReachPool g root) (.poolCap q))
  have follow {j q} (dom : PoolDominates g.pools j q) :
      PoolDominates g.pools root j → Good j → Good q := by
    induction dom with
    | refl => exact fun _ h => h
    | static => exact fun _ _ => ⟨.inl rfl,fun ne => False.elim (ne rfl)⟩
    | trans left _ ih jh => exact fun d h => jh (.trans d left) (ih d h)
    | @frozen j q e sync get mode mem =>
      intro d h
      have on : e.alive = true := by
        rcases h.1 with zero | ⟨_,hit,on⟩
        · exact False.elim (Nat.ne_of_gt (poolPos valid get) zero)
        cases Option.some.inj (hit.symm.trans get)
        exact on
      have tab := (valid.heap _ (packLogExt_refl _) valid.history).loans
      have entries := tab.entries j e get
      rw [mode] at entries
      obtain ⟨elem,m,read⟩ := entries.2.2.2.2 on q mem
      have member : elem.world ∈ e.worlds := by
        rw [PoolEntry.worlds,mode]
        exact .tail _ ((LambekSpec.map_in) RoOwnedElem.world m)
      have ne : elem.world.lookup (.poolCap q) ≠ .empty := by
        intro eq
        rw [eq] at read
        cases read
      have held := Held.pool (k := .poolCap q) get member
      exact ⟨tab.authority q (held.present valid.separated ne),
        fun _ => .inr ⟨_,_,held,ne,show ReachPool g root j from ⟨d,e,get,on⟩⟩⟩
  constructor
  · rintro _ ⟨_,_,get,_⟩; exact ⟨_,get⟩
  · rintro q ⟨d,_,get,_⟩
    exact (follow d (.refl _) ⟨live,fun _ => start⟩).2 (Nat.ne_of_gt (poolPos valid get))
  rintro q ⟨_,_,get,on⟩
  exact liveTokens valid get on

private theorem emptyPools (s : ConcState) (g : ConcGhost) (A : Nat → Prop) :
    Pools s g A (fun _ => False) :=
  ⟨fun _ h => False.elim h,fun _ h => False.elim h,fun _ h => False.elim h⟩

private def Bound (s : ConcState) (l b : Nat) :=
  ∃ blk, s.heap.raw.getBlock l = some blk ∧ (b < blk.size ∨ blk.isStatic = true)

private def Read (s : ConcState) (g : ConcGhost) (A : Nat → Prop) (l b : Nat) :=
  l < s.heap.raw.nextLoc ∧ Bound s l b ∧
  ∃ P, Pools s g A P ∧ KeyWitness g A P (.slot l b)

private def Write (s : ConcState) (g : ConcGhost) (A : Nat → Prop) (l b : Nat) :=
  l < s.heap.raw.nextLoc ∧ Bound s l b ∧
  ∃ P, Pools s g A P ∧ UniversalAhead g A P s.heap.raw.nextLoc (.slot l b)

private theorem byteBound (valid : ConcGhost.Valid p types s env g)
    (ne : g.globalWorld.lookup (.slot l b) ≠ .empty) : Bound s l b := by
  obtain ⟨blk,get,_,lt,_⟩ := (valid.heap _ (packLogExt_refl _) valid.history).heap.slots l b ne
  exact ⟨blk,get,.inl lt⟩

private theorem startRead (valid : ConcGhost.Valid p types s env g)
    (access : AccessDelta s g c ev) (act : ev.action = .ordLoad l o n)
    (lo : o ≤ b) (hi : b < o+n) (actor : A c.tid) : Read s g A l b := by
  obtain ⟨_,lt,_,a,_,_,get,_,_,bytes⟩ := access.load _ _ _ act
  refine ⟨lt,?_⟩
  have borrowed {root q e u} (cap : a.threadWorld.lookup (.poolCap root) ≠ .empty)
      (hit : g.pools.find? root = some e) (on : e.alive = true)
      (dom : PoolDominates g.pools root q) (atQ : g.pools.find? q = some u)
      (live : u.alive = true) (byte : PoolByte u l b) :
      Bound s l b ∧ ∃ P, Pools s g A P ∧ KeyWitness g A P (.slot l b) := by
    have ps := reachPools (A := A) valid root (.inr ⟨_,_,.thread get,cap,actor⟩)
      (.inr ⟨_,hit,on⟩)
    obtain ⟨w,mem,ne⟩ := (PoolByte.part) byte
    have held := Held.pool (k := .slot l b) atQ mem
    exact ⟨byteBound valid (held.present valid.separated ne),_,ps,
      .inr ⟨_,_,held,ne,show ReachPool g root q from ⟨dom,_,atQ,live⟩⟩⟩
  rcases bytes b lo hi with direct | ⟨_,blk,atB,st⟩ | ⟨_,_,cap,hit,on,byte⟩ |
    ⟨_,_,_,_,_,cap,hit,on,_,dom,_,atQ,live,byte⟩
  · have held := Held.thread (k := .slot l b) get
    exact ⟨byteBound valid (held.present valid.separated direct),_,emptyPools _ _ _,
      .inr ⟨_,_,held,direct,actor⟩⟩
  · refine ⟨⟨blk,atB,.inr st⟩,_,emptyPools _ _ _,.inl ?_⟩
    by_cases ne : g.globalWorld.lookup (.slot l b) = .empty
    · exact .inr ne
    obtain ⟨_,getB,_,_,imm⟩ := (valid.heap _ (packLogExt_refl _) valid.history).heap.slots l b ne
    cases Option.some.inj (getB.symm.trans atB)
    exact .inl (imm st)
  · exact borrowed cap hit on (.refl _) hit on byte
  exact borrowed cap hit on dom atQ live byte

private theorem storeOwner (get : g.threads.find? tid = some a)
    (byte : StoreByte g a.threadWorld l b) :
    ∃ z v, Held g (.slot l b) z v ∧ Full v ∧
      (z = .inl tid ∨ ∃ q e, z = .inr q ∧ a.threadWorld.lookup (.poolCap q) = .share .one ∧
        g.pools.find? q = some e ∧ e.alive = true) := by
  rcases byte with share | uninit | ⟨q,e,cap,atP,on,mode,full⟩
  · exact ⟨_,_,.thread get,.inl share,.inl rfl⟩
  · exact ⟨_,_,.thread get,.inr uninit,.inl rfl⟩
  have mem : e.rwBytes ∈ e.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
  exact ⟨_,_,.pool atP mem,.inl full,.inr ⟨q,e,rfl,cap,atP,on⟩⟩

private theorem startWrite (valid : ConcGhost.Valid p types s env g)
    (access : AccessDelta s g c ev) (act : ev.action = .ordStore l o n ts)
    (lo : o ≤ b) (hi : b < o+n) : Write s g A l b := by
  obtain ⟨_,lt,_,_,_,_,get,_,_,bytes⟩ := access.store _ _ _ _ act
  obtain ⟨_,_,held,full,_⟩ := storeOwner get (bytes b lo hi)
  have glob := held.full valid.separated full
  have ne : g.globalWorld.lookup (.slot l b) ≠ .empty := by
    intro eq
    rcases glob with h | h <;> cases h.symm.trans eq
  refine ⟨lt,byteBound valid ne,_,emptyPools _ _ _,?_⟩
  intro z v old used
  obtain ⟨_,op⟩ := old.factor valid.separated
  cases v <;> try cases used
  obtain ⟨_,eq⟩ := perm_op_atomic_left op
  rcases glob with h | h <;> cases h.symm.trans eq

private theorem startStoreRead (valid : ConcGhost.Valid p types s env g)
    (access : AccessDelta s g c ev) (act : ev.action = .ordStore l o n ts)
    (lo : o ≤ b) (hi : b < o+n) (actor : A c.tid) : Read s g A l b := by
  obtain ⟨_,lt,_,a,_,_,get,_,_,bytes⟩ := access.store _ _ _ _ act
  have byte := bytes b lo hi
  obtain ⟨z,v,held,full,src⟩ := storeOwner get byte
  have ne : v ≠ .empty := by
    intro eq
    rcases full with h | h <;> cases h.symm.trans eq
  refine ⟨lt,byteBound valid (held.present valid.separated ne),?_⟩
  rcases src with rfl | ⟨q,e,rfl,cap,atP,on⟩
  · exact ⟨_,emptyPools _ _ _,.inr ⟨_,_,held,ne,actor⟩⟩
  have used : a.threadWorld.lookup (.poolCap q) ≠ .empty := by rw [cap]; intro bad; cases bad
  have ps := reachPools (A := A) valid q
    (.inr ⟨_,_,.thread get,used,actor⟩) (.inr ⟨_,atP,on⟩)
  exact ⟨_,ps,.inr ⟨_,_,held,ne,show ReachPool g q q from ⟨.refl _,_,atP,on⟩⟩⟩

private theorem Move.bound (m : Move p types env s g c s' g' ev A B)
    (bound : Bound s l b) : Bound s' l b := by
  obtain ⟨blk,get,ok⟩ := bound
  rcases m.step.heap.rawChange with ⟨eq,_⟩ | ⟨_,_,_,_,_,_,alloc,_⟩ |
    ⟨j,_,_,free,_⟩ | ⟨_,write,_⟩ | ⟨_,_,eq,_⟩
  · exact ⟨_,eq.symm ▸ get,ok⟩
  · exact ⟨_,RawHeap.alloc_preserves alloc get,ok⟩
  · obtain ⟨a,hit,edit⟩ := ViewHeap.free_edit
      (m.valid.heap _ (packLogExt_refl _) m.valid.history).heap.geometry free
    by_cases same : l = j
    · subst j
      cases Option.some.inj (hit.symm.trans get)
      exact ⟨_,ViewHeap.Edit.atKey edit,ok⟩
    exact ⟨_,(ViewHeap.Edit.other edit l same).trans get,ok⟩
  · have eq := (Det.writtenShape write).2.2.2 l
    rw [get,Option.map_some] at eq
    cases hit : s'.heap.raw.getBlock l with
    | none => rw [hit] at eq; cases eq
    | some u =>
      rw [hit,Option.map_some] at eq
      have shape := (Option.some.inj eq).symm
      obtain ⟨_,sz,st,_⟩ := Det.shape_fields u
      rw [shape,(Det.shape_fields blk).2.1] at sz
      rw [shape,(Det.shape_fields blk).2.2.1] at st
      exact ⟨u,hit,by rw [← sz,← st]; exact ok⟩
  exact ⟨_,eq.symm ▸ get,ok⟩

private theorem Move.read (m : Move p types env s g c s' g' ev A B)
    (old : Read s g A l b) (no : ∀ st, ev.action ≠ .free l st) : Read s' g' B l b := by
  obtain ⟨lt,bound,P,ps,kw⟩ := old
  exact ⟨Nat.lt_of_lt_of_le lt m.step.heap.nextLocLe,m.bound bound,_,m.pools ps,
    m.witness ps kw (.inl ⟨_,_,rfl,lt,no⟩)⟩

private theorem Move.write (m : Move p types env s g c s' g' ev A B)
    (old : Write s g A l b)
    (caught : ∀ a, g.threads.find? c.tid = some a →
      a.threadWorld.lookup (.slot l b) = .share .one → A c.tid) : Write s' g' B l b := by
  obtain ⟨lt,bound,P,ps,all⟩ := old
  refine ⟨Nat.lt_of_lt_of_le lt m.step.heap.nextLocLe,m.bound bound,_,m.pools ps,
    m.universal ps all ?_ ?_ ?_⟩
  · intro v h
    cases v <;> first | exact lt | cases h
  · intro a _ _ get eq full
    cases eq
    exact caught a get full
  intro _ _ _ eq
  cases eq

private theorem Read.store (h : Read s g A l b) (sep : g.Separated)
    (get : g.threads.find? tid = some a) (byte : StoreByte g a.threadWorld l b) : A tid := by
  obtain ⟨_,_,P,ps,kw⟩ := h
  obtain ⟨z,_,held,full,src⟩ := storeOwner get byte
  have mark := kw.force sep held full
  rcases src with rfl | ⟨q,_,rfl,cap,_⟩
  · exact mark
  exact (ps.cap q mark).force sep (.thread get) (.inl cap)

private theorem freeBound {blk : AllocBlock} {stack : Bool}
    (valid : ConcGhost.Valid p types s env g) (bound : Bound s l b)
    (get : g.threads.find? tid = some a) (hit : s.heap.raw.getBlock l = some blk)
    (token : a.threadWorld.lookup (if stack then .stackFrame l else .baseOwn l) = .share .one) :
    b < blk.size := by
  obtain ⟨_,atB,ok⟩ := bound
  cases Option.some.inj (atB.symm.trans hit)
  rcases ok with lt | st
  · exact lt
  have heap := (valid.heap _ (packLogExt_refl _) valid.history).heap
  have used := (Held.thread (k := if stack then .stackFrame l else .baseOwn l) get).present
    valid.separated (by rw [token]; intro e; cases e)
  cases stack with
  | false =>
    obtain ⟨_,atB,_,dyn,_⟩ := heap.bases _ used
    cases Option.some.inj (atB.symm.trans hit)
    cases dyn.symm.trans st
  | true =>
    obtain ⟨_,atB,_,stk⟩ := heap.stacks _ used
    cases Option.some.inj (atB.symm.trans hit)
    cases stk.symm.trans ((SoundnessMemPack.blockInfo heap.geometry hit).2.2.2 st).2

private abbrev Ahead (es : List TraceEvent) (i : Nat) := fun t => AheadOf es t i

private theorem pastMove (valid : ConcGhost.Valid p types s env g)
    (step : GhostStep p types s env g c s' g' ev) (run : s'.status = .running)
    (inv : ViewHBInv es s) (i : Nat) :
    Move p types env s g c s' g' ev (Ahead es i) (Ahead (es ++ [traced s ev]) i) := by
  refine ⟨valid,step,run,fun _ h => AheadOf.mono_append h _,?_,?_⟩
  · intro t spawn ahead
    exact Reaches.spawn (.inr (AheadOf.next (e := traced s ev) ahead step.actor)) spawn
  intro t join ahead
  obtain ⟨_,_,_,_,get,done,_⟩ := step.handles.join t join
  have path := AheadOf.join (e := traced s ev) ahead inv.history ⟨_,get,done⟩ join
  exact (show (traced s ev).tid = c.tid from step.actor) ▸ Reaches.po (.inr path)

private theorem freshMove (valid : ConcGhost.Valid p types s env g)
    (step : GhostStep p types s env g c s' g' ev) (run : s'.status = .running)
    (es : List TraceEvent) :
    Move p types env s g c s' g' ev (fun t => t = c.tid) (Ahead (es ++ [traced s ev]) es.length) := by
  have path : Reaches (es ++ [traced s ev]) es.length es.length := .inl rfl
  have here : AheadOf (es ++ [traced s ev]) c.tid es.length := (show (traced s ev).tid = c.tid from step.actor) ▸ path.po
  exact ⟨valid,step,run,fun _ eq => eq.symm ▸ here,fun _ child _ => path.spawn child,
    fun _ _ _ => here⟩

private structure Store (es : List TraceEvent) (i l b : Nat) : Prop where
  event : ∃ x : TraceEvent, ∃ o n ts, es[i]? = some x ∧ x.action = .ordStore l o n ts ∧
    o ≤ b ∧ b < o+n

private theorem Store.seen {t : ThreadState} (st : Store es i l b)
    (inv : ViewHBInv es s) (get : s.threads.find? tid = some t)
    (seen : s.heap.maxTs l b ≤ t.curView.get (l,b)) : AheadOf es tid i := by
  obtain ⟨x,o,n,ts,atI,act,lo,hi⟩ := st.event
  obtain ⟨_,⟨_,mem,cov,le⟩,_⟩ := inv.written i x l o n ts b atI act lo hi
  exact view_implies_hb inv atI act lo hi get
    (Nat.le_trans le (Nat.le_trans (historyView_get_ge_of_mem mem cov) seen))

private theorem Store.full (st : Store es i l b) (inv : ViewHBInv es s)
    (valid : ConcGhost.Valid p types s env g) (get : g.threads.find? tid = some a)
    (share : a.threadWorld.lookup (.slot l b) = .share .one) : AheadOf es tid i := by
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  cases hit : s.threads.find? tid <;> rw [hit] at rel
  · cases rel
  cases rel with
  | some h =>
    exact st.seen inv hit
      (h.2.2.1.views.readable l b (.inl (by rw [share]; rfl))).1


private def Unfreed (es : List TraceEvent) (l : Nat) :=
  ∀ (i : Nat) (x : TraceEvent) st, es[i]? = some x → x.action ≠ .free l st

private structure History (es : List TraceEvent) (s : ConcState) (g : ConcGhost) : Prop where
  reads : ∀ ⦃i : Nat⦄ ⦃x : TraceEvent⦄ ⦃l o n b⦄, es[i]? = some x →
    (x.action = .ordLoad l o n ∨ ∃ ts, x.action = .ordStore l o n ts) → o ≤ b → b < o+n → Unfreed es l → Read s g (Ahead es i) l b
  writes : ∀ ⦃i l b⦄, Store es i l b → Write s g (Ahead es i) l b

private theorem splitLast {last : TraceEvent} (get : (es ++ [last])[i]? = some x) :
    es[i]? = some x ∨ (i = es.length ∧ x = last) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.length_append,List.length_cons,List.length_nil] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
  · rw [List.getElem?_append_left before] at get
    exact .inl get
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at get
  cases get
  exact .inr ⟨rfl,rfl⟩

private theorem History.step (hist : History es s g) (inv : ViewHBInv es s)
    (valid : ConcGhost.Valid p types s env g) (step : GhostStep p types s env g c s' g' ev)
    (run : s'.status = .running) : History (es ++ [traced s ev]) s' g' := by
  have fresh := freshMove valid step run es
  constructor
  · intro i x l o n b get act lo hi alive
    have no : ∀ st, ev.action ≠ .free l st := fun st => alive es.length (traced s ev) st (by
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl)
    rcases splitLast get with old | ⟨rfl,rfl⟩
    · have before : Unfreed es l := by
        intro j y st hit
        obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
        exact alive j y st ((List.getElem?_append_left lt).trans hit)
      exact (pastMove valid step run inv i).read (hist.reads old act lo hi before) no
    rcases act with act | ⟨ts,act⟩
    · exact fresh.read (startRead valid step.access act lo hi rfl) no
    exact fresh.read (startStoreRead valid step.access act lo hi rfl) no
  intro i l b st
  obtain ⟨x,o,n,ts,get,act,lo,hi⟩ := st.event
  rcases splitLast get with old | ⟨rfl,rfl⟩
  · have prior : Store es i l b := ⟨x,o,n,ts,old,act,lo,hi⟩
    exact (pastMove valid step run inv i).write (hist.writes prior)
      (fun _ hit full => prior.full inv valid hit full)
  exact fresh.write (startWrite valid step.access act lo hi) (fun _ _ _ => rfl)

private theorem History.atomic (hist : History es s g) (st : Store es i l b)
    (lo : o ≤ b) (hi : b < o+n)
    (access : 0 < n ∧ l < s.heap.raw.nextLoc ∧ ∃ a, g.threads.find? tid = some a ∧
      ∀ j, o ≤ j → j < o+n → ∃ q, a.threadWorld.lookup (.slot l j) = .atomic q (o,n)) :
    AheadOf es tid i := by
  obtain ⟨_,lt,_,get,bytes⟩ := access
  obtain ⟨_,eq⟩ := bytes b lo hi
  obtain ⟨_,_,_,_,all⟩ := hist.writes st
  exact all (.thread get) (by rw [eq]; exact lt)

private theorem History.dominates (hist : History es s g) (inv : ViewHBInv es s)
    (dead : DeadBlocks es s) (closed : p.hasExtern = false)
    (valid : ConcGhost.Valid p types s env g)
    (run : stepConc p types mmio ext limit s c = .ok s' ev)
    (access : AccessDelta s g c ev) : StepDominates es c ev := by
  intro i x l o n ts b get act lo hi covers
  have st : Store es i l b := ⟨x,o,n,ts,get,act,lo,hi⟩
  cases e : ev.action <;> rw [e] at covers <;> try cases covers
  all_goals
    rename_i covered range
    subst covered
    obtain ⟨left,right⟩ := range
  case ordStore l _ _ _ =>
    obtain ⟨_,_,_,_,_,_,hit,_,_,bytes⟩ := access.store _ _ _ _ e
    have alive : Unfreed es l := fun _ _ _ atY freed =>
      (dead_block_no_access dead closed run atY freed).2.1 _ _ _ e
    exact (hist.reads get (.inr ⟨ts,act⟩) lo hi alive).store valid.separated hit (bytes b left right)
  case promoteAtomic =>
    obtain ⟨_,_,_,_,hit,_,seen,_⟩ := access.promote _ _ _ _ _ e
    exact st.seen inv hit (seen.caught b left right)
  case atomicLoad =>
    exact hist.atomic st left right (access.atomicRead _ _ _ (.inl ⟨_,_,e⟩))
  case atomicStore =>
    exact hist.atomic st left right (access.atomicWrite _ _ _ (.inl ⟨_,_,e⟩))
  case atomicRmw =>
    exact hist.atomic st left right (access.atomicWrite _ _ _ (.inr (.inl ⟨_,_,_,e⟩)))
  case atomicCas l' o' n' so fo ok rts wts =>
    cases ok
    · exact hist.atomic st left right (access.atomicRead _ _ _ (.inr ⟨_,_,_,_,e⟩))
    exact hist.atomic st left right (access.atomicWrite _ _ _ (.inr (.inr ⟨_,_,_,_,e⟩)))


private theorem touch {action : ConcAction} {kind : OrdAccessKind}
    (h : actionTouchesByte action l b kind) :
    (∃ o n, action = .ordLoad l o n ∧ o ≤ b ∧ b < o+n ∧ kind = .read) ∨
    (∃ o n ts, action = .ordStore l o n ts ∧ o ≤ b ∧ b < o+n ∧ kind = .write) ∨
    (∃ stack, action = .free l stack ∧ kind = .write) := by
  cases action <;> try cases h
  case ordLoad => exact .inl ⟨_,_,by subst_vars; rfl,by assumption⟩
  case ordStore => exact .inr (.inl ⟨_,_,_,by subst_vars; rfl,by assumption⟩)
  case free => exact .inr (.inr ⟨_,by subst_vars; rfl,by assumption⟩)

private theorem History.last (hist : History es s g) (inv : ViewHBInv es s)
    (dead : DeadBlocks es s) (closed : p.hasExtern = false)
    (valid : ConcGhost.Valid p types s env g) (step : GhostStep p types s env g c s' g' ev)
    (run : stepConc p types mmio ext limit s c = .ok s' ev)
    (get : es[i]? = some x) (clash : ConflictingOrdinary x ev l b) :
    HB (es ++ [traced s ev]) i es.length := by
  obtain ⟨_,_,hx,hy,conflict⟩ := clash
  have alive : Unfreed es l := by
    intro j y st hit act
    obtain ⟨load,store,free⟩ := dead_block_no_access dead closed run hit act
    rcases touch hy with ⟨_,_,e,_⟩ | ⟨_,_,_,e,_⟩ | ⟨_,e,_⟩
    · exact load _ _ e
    · exact store _ _ _ e
    exact free _ e
  have next (p : AheadOf es c.tid i) : HB (es ++ [traced s ev]) i es.length :=
    .inl (p.next step.actor)
  rcases touch hx with ⟨o,n,act,lo,hi,rfl⟩ | ⟨o,n,ts,act,lo,hi,_⟩ | ⟨_,act,_⟩
  · apply next
    have read := hist.reads get (.inl act) lo hi alive
    rcases touch hy with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,e,left,right,_⟩ | ⟨stack,e,_⟩
    · rcases conflict with eq | eq <;> cases eq
    · obtain ⟨_,_,_,_,_,_,hit,_,_,bytes⟩ := step.access.store _ _ _ _ e
      exact read.store valid.separated hit (bytes b left right)
    obtain ⟨_,_,_,_,_,hit,atB,_,token,_,bytes,_⟩ := step.access.free _ _ e
    have lt := freeBound (stack := stack) valid read.2.1 hit atB token
    exact read.store valid.separated hit (.inr (.inl (bytes b lt)))
  · have st : Store es i l b := ⟨x,o,n,ts,get,act,lo,hi⟩
    rcases touch hy with ⟨_,_,e,left,right,_⟩ | ⟨_,_,_,e,left,right,_⟩ | ⟨stack,e,_⟩
    · obtain ⟨_,_,_,_,_,hit,_,source,seen,_⟩ := step.access.load _ _ _ e
      exact viewHB_of_rangeVisible (c := c) inv get act lo hi hit step.actor e seen left right source
    · obtain ⟨_,_,_,_,_,_,hit,_,_,bytes⟩ := step.access.store _ _ _ _ e
      exact next ((hist.reads get (.inr ⟨ts,act⟩) lo hi alive).store valid.separated hit (bytes b left right))
    obtain ⟨_,_,_,_,atT,hit,atB,seen,token,_⟩ := step.access.free _ _ e
    have lt := freeBound (stack := stack) valid (hist.writes st).2.1 hit atB token
    exact next (st.seen inv atT (seen.caught b (Nat.zero_le _) lt))
  exact False.elim (alive _ _ _ get act)


-- A terminal step still emits an event. Only the next running state needs a
-- new ghost model, whereas the ordering proof includes that last event.
private theorem trace {events u} (tr : TraceSteps p types mmio ext limit s cs events u)
    (closed : p.hasExtern = false) (wf : ConcStateWf p types s)
    (inv : ViewHBInv es s) (dead : DeadBlocks es s) (drf : TraceDRF es)
    (model : s.status = .running → ∃ env g, Verify.index p = some env ∧
      ConcGhost.Valid p types s env g ∧ History es s g) : TraceDRF (es ++ events) := by
  induction tr generalizing es with
  | nil | stop => rw [List.append_nil]; exact drf
  | @cons s s' cs c ev rest u choice run _ ih =>
    obtain ⟨env,g,idx,valid,hist⟩ := model choice.1
    obtain ⟨_,_,g',eq,step⟩ := stepConc_ghost (mmio := mmio) (ext := ext) (limit := limit)
      wf.verified wf.collected idx valid closed choice
    cases eq.symm.trans run
    have next : TraceDRF (es ++ [traced s ev]) := by
      apply drf.snoc
      intro i _ x l b get clash
      rw [eventAt] at get
      exact hist.last inv dead closed valid step run get clash
    have views := inv.step closed wf run (hist.dominates inv dead closed valid run step.access)
    rw [← List.singleton_append,← List.append_assoc]
    exact ih (step.toStateWf wf.verified wf.collected idx) views (dead.step closed run) next
      (fun running => ⟨env,g',idx,step.valid' running,hist.step inv valid step running⟩)

private theorem initial {args code start} (wf : ConcStateWf p types s)
    (init : initConcState p args code start = some s) (closed : p.hasExtern = false)
    (sched : AdmissibleSchedule p types mmio ext limit s cs) :
    TraceDRF (runTrace p types mmio ext limit s cs) := by
  apply trace (es := []) (runTrace_steps wf closed sched) closed wf
    (ViewHBInv.init init) (DeadBlocks.init s)
  · intro _ _ _ _ _ _ _ get
    cases get
  intro run
  obtain ⟨env,g,idx,valid⟩ := wf.model run
  refine ⟨env,g,idx,valid,?_,?_⟩
  · intro _ _ _ _ _ _ get
    cases get
  rintro _ _ _ ⟨_,_,_,_,get,_⟩
  cases get

end TypedDRF

/-- All conflicting ordinary accesses in an admissible closed run are ordered
by happens-before, including accesses that end a block's lifetime. -/
theorem conc_typed_drf {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {args : List RawVal} {code : List (FuncId × PhysAddr)} {start : PhysAddr}
    {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (closed : p.hasExtern = false)
    (init : initConcState p args code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s₀.heap.raw log i w0 w)
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    Conc.TraceDRF (runTrace p types mmio ext limit s₀ cs) :=
  TypedDRF.initial (initConcState_wf ok col init addr main entry) init closed sched

variable {s₀ : ConcState} {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func}

theorem conc_typed_drf_nullary
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (closed : p.hasExtern = false)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    Conc.TraceDRF (runTrace p types mmio ext limit s₀ cs) :=
  conc_typed_drf ok col closed init addr main (InitEntryOk.nullary init quant values caps) sched

theorem conc_typed_drf_sync
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (closed : p.hasExtern = false)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [(0, .effect .sync)])
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    Conc.TraceDRF (runTrace p types mmio ext limit s₀ cs) := by
  obtain ⟨_,entry⟩ := InitEntryOk.sync init quant values caps
  exact conc_typed_drf ok col closed init addr main entry sched

end LambekSpec
