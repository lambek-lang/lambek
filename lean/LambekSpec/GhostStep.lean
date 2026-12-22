import LambekSpec.ConcStateWf

/-! Structured ghost-transition witnesses connecting `Soundness*.lean` to
progress (`HandleOrder`), typed DRF (`ViewHB` + permission conservation),
placement independence (`Prov.StepProvUnary`), and multi-threaded confluence (`ConcDet`). -/
namespace LambekSpec

/-- Keys tracked by permission-conservation arguments across concurrent steps. -/
def TrackedKey (nextLoc : Nat) : Key → Prop
  | .slot l _ => l < nextLoc
  | .poolCap pid => pid > 0
  | .poolDead pid => pid > 0
  | _ => False

/-- Handle-ownership delta across one concurrent step. Covers both
`HandleOrder` (progress) and `HandleTree` (main-return exclusivity). -/
structure HandleDelta (s : ConcState) (g : ConcGhost) (c : SchedChoice)
    (s' : ConcState) (g' : ConcGhost) (ev : ConcEvent) : Prop where
  spawn : ∀ k, ev.action = .spawn k →
    k = s.nextTid ∧ c.tid < k ∧ s.threads.find? k = none ∧
    ∃ pt pg ct cg,
      s'.threads.find? c.tid = some pt ∧ g'.threads.find? c.tid = some pg ∧
      pt.completed = none ∧ pg.threadWorld.lookup (.threadHandle k) = .share .one ∧
      s'.threads.find? k = some ct ∧ g'.threads.find? k = some cg ∧
      (∀ m, cg.threadWorld.lookup (.threadHandle m) = .empty) ∧
      (∀ a, g.threads.find? c.tid = some a →
        ∀ m, m ≠ k → pg.threadWorld.lookup (.threadHandle m) = a.threadWorld.lookup (.threadHandle m))
  join : ∀ k, ev.action = .join k →
    ∃ child cg cg' pg',
      s.threads.find? k = some child ∧ child.completed ≠ none ∧
      g.threads.find? k = some cg ∧
      s'.threads.find? k = some { child with joined := true } ∧
      g'.threads.find? k = some cg' ∧ cg'.threadWorld = .empty ∧
      (∀ m, cg.threadWorld.lookup (.threadHandle m) = .empty) ∧
      g'.threads.find? c.tid = some pg' ∧
      pg'.threadWorld.lookup (.threadHandle k) = .empty ∧
      (∀ a, g.threads.find? c.tid = some a →
        a.threadWorld.lookup (.threadHandle k) = .share .one ∧
        ∀ m, m ≠ k → pg'.threadWorld.lookup (.threadHandle m) = a.threadWorld.lookup (.threadHandle m))
  keep : ∀ m a, ev.action ≠ .spawn m → ev.action ≠ .join m →
    g.threads.find? c.tid = some a →
    a.threadWorld.lookup (.threadHandle m) = .share .one →
    s'.status = .running →
    ∃ pt' pg', s'.threads.find? c.tid = some pt' ∧ g'.threads.find? c.tid = some pg' ∧
      pt'.completed = none ∧ pg'.threadWorld.lookup (.threadHandle m) = .share .one
  noNew : (∀ k, ev.action ≠ .spawn k) → ∀ m pg',
    g'.threads.find? c.tid = some pg' →
    pg'.threadWorld.lookup (.threadHandle m) ≠ .empty →
    ∃ a, g.threads.find? c.tid = some a ∧ a.threadWorld.lookup (.threadHandle m) ≠ .empty

/-- Keys whose causal ancestry must be tracked universally across every holder
(`Atomic` slots on existing locations and `PoolDead` tokens). -/
def AtomicOrDead (nextLoc : Nat) : Key → Perm → Prop
  | .slot l _, .atomic _ _ => l < nextLoc
  | .poolDead _, perm => perm ≠ .empty
  | _, _ => False

/-- Conservation of existing byte and pool capabilities across one concurrent step.
Only `brSpawn`, `threadJoin`, pool `deposit`/`poolDestroy`/`redeem`/`reclaimUninit`,
`dropImm`, and block `free` can relocate or retire a tracked capability; no step ever
mints a non-empty slot permission on an already-allocated location `l < s.heap.raw.nextLoc`. -/
structure PermDelta (s : ConcState) (g : ConcGhost) (c : SchedChoice)
    (s' : ConcState) (g' : ConcGhost) (ev : ConcEvent) : Prop where
  noMintSlot : ∀ l b, l < s.heap.raw.nextLoc →
    g.globalWorld.lookup (.slot l b) = .empty →
    g'.globalWorld.lookup (.slot l b) = .empty
  noMintPoolDead : ∀ pid,
    g.globalWorld.lookup (.poolDead pid) = .empty →
    g'.globalWorld.lookup (.poolDead pid) ≠ .empty →
    ∃ a pe pe', g.threads.find? c.tid = some a ∧
      a.threadWorld.lookup (.poolCap pid) = .share .one ∧
      g.pools.find? pid = some pe ∧ pe.alive = true ∧
      g'.pools.find? pid = some pe' ∧ pe'.alive = false
  immOrEmptyStay : ∀ key,
    (match key with
     | .slot l _ => l < s.heap.raw.nextLoc
     | .poolCap pid => ∃ pe, g.pools.find? pid = some pe
     | _ => False) →
    (g.globalWorld.lookup key = .imm ∨ g.globalWorld.lookup key = .empty) →
    (g'.globalWorld.lookup key = .imm ∨ g'.globalWorld.lookup key = .empty)
  causalOrigin : ∀ tid tg' key,
    s'.status = .running →
    g'.threads.find? tid = some tg' →
    AtomicOrDead s.heap.raw.nextLoc key (tg'.threadWorld.lookup key) →
    (∃ tg, g.threads.find? tid = some tg ∧
      AtomicOrDead s.heap.raw.nextLoc key (tg.threadWorld.lookup key)) ∨
    (tid = c.tid ∧ ∃ a, g.threads.find? c.tid = some a ∧
      ((∃ l b, key = .slot l b ∧ a.threadWorld.lookup (.slot l b) = .share .one) ∨
       (∃ q pe, key = .poolDead q ∧ a.threadWorld.lookup (.poolCap q) = .share .one ∧
          g.pools.find? q = some pe ∧ pe.alive = true) ∨
       (∃ k cg, ev.action = .join k ∧ g.threads.find? k = some cg ∧
          AtomicOrDead s.heap.raw.nextLoc key (cg.threadWorld.lookup key)) ∨
       (∃ pid pe w, a.threadWorld.lookup (.poolDead pid) ≠ .empty ∧
          g.pools.find? pid = some pe ∧ pe.alive = false ∧ w ∈ pe.worlds ∧
          AtomicOrDead s.heap.raw.nextLoc key (w.lookup key)))) ∨
    (ev.action = .spawn tid ∧ ∃ a, g.threads.find? c.tid = some a ∧
      AtomicOrDead s.heap.raw.nextLoc key (a.threadWorld.lookup key))
  poolCausalOrigin : ∀ pid pe' w' key,
    s'.status = .running →
    g'.pools.find? pid = some pe' → w' ∈ pe'.worlds →
    AtomicOrDead s.heap.raw.nextLoc key (w'.lookup key) →
    (∃ pe w, g.pools.find? pid = some pe ∧ w ∈ pe.worlds ∧
      AtomicOrDead s.heap.raw.nextLoc key (w.lookup key)) ∨
    (∃ a, g.threads.find? c.tid = some a ∧
      AtomicOrDead s.heap.raw.nextLoc key (a.threadWorld.lookup key) ∧
      a.threadWorld.lookup (.poolCap pid) ≠ .empty)
  actorFlow : ∀ a key, g.threads.find? c.tid = some a →
    TrackedKey s.heap.raw.nextLoc key →
    a.threadWorld.lookup key ≠ .empty →
    s'.status = .running →
    (∃ pg', g'.threads.find? c.tid = some pg' ∧ pg'.threadWorld.lookup key ≠ .empty) ∨
    (∃ k cg, ev.action = .spawn k ∧ g'.threads.find? k = some cg ∧ cg.threadWorld.lookup key ≠ .empty) ∨
    (∃ pid pe', a.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
      g'.pools.find? pid = some pe' ∧ pe'.alive = true ∧
      ∃ w ∈ pe'.worlds, w.lookup key ≠ .empty) ∨
    (∃ l b stack, key = .slot l b ∧ ev.action = .free l stack) ∨
    (a.threadWorld.lookup key = .imm) ∨
    (∃ pid pe', key = .poolCap pid ∧ a.threadWorld.lookup (.poolCap pid) = .share .one ∧
      g'.pools.find? pid = some pe' ∧ pe'.alive = false ∧
      ∃ pg', g'.threads.find? c.tid = some pg' ∧ pg'.threadWorld.lookup (.poolDead pid) ≠ .empty)
  poolFlow : ∀ pid pe w key,
    g.pools.find? pid = some pe → pe.alive = true → w ∈ pe.worlds →
    TrackedKey s.heap.raw.nextLoc key → w.lookup key ≠ .empty →
    s'.status = .running →
    (∃ pe', g'.pools.find? pid = some pe' ∧ pe'.alive = true ∧
      ∃ w' ∈ pe'.worlds, w'.lookup key ≠ .empty) ∨
    (∃ a pe', g.threads.find? c.tid = some a ∧
      a.threadWorld.lookup (.poolCap pid) = .share .one ∧
      g'.pools.find? pid = some pe' ∧ pe'.alive = false ∧
      (∃ w' ∈ pe'.worlds, w'.lookup key ≠ .empty) ∧
      ∃ pg', g'.threads.find? c.tid = some pg' ∧ pg'.threadWorld.lookup (.poolDead pid) ≠ .empty)
  deadPoolFlow : ∀ pid pe w key,
    g.pools.find? pid = some pe → pe.alive = false → w ∈ pe.worlds →
    TrackedKey s.heap.raw.nextLoc key → w.lookup key ≠ .empty →
    s'.status = .running →
    (∃ pe', g'.pools.find? pid = some pe' ∧ pe'.alive = false ∧
      ∃ w' ∈ pe'.worlds, w'.lookup key ≠ .empty) ∨
    (∃ a pg', g.threads.find? c.tid = some a ∧
      a.threadWorld.lookup (.poolDead pid) ≠ .empty ∧
      g'.threads.find? c.tid = some pg' ∧ pg'.threadWorld.lookup key ≠ .empty)
  joinFlow : ∀ k cg key, ev.action = .join k →
    g.threads.find? k = some cg → TrackedKey s.heap.raw.nextLoc key →
    cg.threadWorld.lookup key ≠ .empty → s'.status = .running →
    ∃ pg', g'.threads.find? c.tid = some pg' ∧ pg'.threadWorld.lookup key ≠ .empty

/-- Actual address operand of an ordinary read, including a discriminant read. -/
def readAddress : Expr → Option VReg
  | .step (.mem (.load r ..)) _ | .step (.mem (.take r ..)) _
  | .branch (.brMatch _ r ..) _ => some r
  | _ => none

/-- Byte-level authorization and view dominance at ordinary memory accesses. -/
structure AccessDelta (s : ConcState) (g : ConcGhost) (c : SchedChoice) (ev : ConcEvent) : Prop where
  load : ∀ l o n, ev.action = .ordLoad l o n →
    0 < n ∧ l < s.heap.raw.nextLoc ∧
    ∃ t a view, s.threads.find? c.tid = some t ∧ g.threads.find? c.tid = some a ∧
      (view = t.curView ∨ ∃ r, readAddress t.expr = some r ∧ view = t.curView.join (t.deps.get r)) ∧
      RangeVisible s.heap ⟨l, o, o + n⟩ view ∧
      ∀ b, o ≤ b → b < o + n →
        a.threadWorld.lookup (.slot l b) ≠ .empty ∨
        ((a.threadWorld.lookup (.poolCap 0) ≠ .empty ∨
          ∃ pid pe sync, a.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
            g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync) ∧
         (∃ blk, s.heap.raw.getBlock l = some blk ∧ blk.isStatic = true)) ∨
        (∃ pid pe, a.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
          g.pools.find? pid = some pe ∧ pe.alive = true ∧
          ((pe.mode = .rw ∧ pe.rwBytes.lookup (.slot l b) ≠ .empty) ∨
           ((∃ sync, pe.mode = .ro sync) ∧
            (pe.roOuter.lookup (.slot l b) ≠ .empty ∨
             ∃ elem ∈ pe.roOwned, elem.world.lookup (.slot l b) ≠ .empty)))) ∨
        (∃ pid pe sync q qe, a.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
          g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync ∧
          PoolDominates g.pools pid q ∧ g.poolWorld.lookup (.poolCap q) ≠ .empty ∧
          g.pools.find? q = some qe ∧ qe.alive = true ∧
          ((qe.mode = .rw ∧ qe.rwBytes.lookup (.slot l b) ≠ .empty) ∨
           ((∃ sync', qe.mode = .ro sync') ∧
            (qe.roOuter.lookup (.slot l b) ≠ .empty ∨
             ∃ elem ∈ qe.roOwned, elem.world.lookup (.slot l b) ≠ .empty))))
  store : ∀ l o n ts, ev.action = .ordStore l o n ts →
    0 < n ∧ l < s.heap.raw.nextLoc ∧
    ∃ t a view, s.threads.find? c.tid = some t ∧ g.threads.find? c.tid = some a ∧
      (view = t.curView ∨ ∃ r, view = t.curView.join (t.deps.get r)) ∧
      RangeVisible s.heap ⟨l, o, o + n⟩ view ∧
      ∀ b, o ≤ b → b < o + n →
        a.threadWorld.lookup (.slot l b) = .share .one ∨
        a.threadWorld.lookup (.slot l b) = .uninit ∨
        ∃ pid pe, a.threadWorld.lookup (.poolCap pid) = .share .one ∧
          g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .rw ∧
          pe.rwBytes.lookup (.slot l b) = .share .one
  free : ∀ l stack, ev.action = .free l stack →
    l < s.heap.raw.nextLoc ∧
    ∃ t a blk, s.threads.find? c.tid = some t ∧ g.threads.find? c.tid = some a ∧
      s.heap.raw.getBlock l = some blk ∧
      RangeVisible s.heap ⟨l, 0, blk.size⟩ t.curView ∧
      a.threadWorld.lookup (if stack then .stackFrame l else .baseOwn l) = .share .one ∧
      g.globalWorld.lookup (if stack then .baseOwn l else .stackFrame l) = .empty ∧
      (∀ b, b < blk.size → a.threadWorld.lookup (.slot l b) = .uninit) ∧
      ∀ b, g.globalWorld.lookup (.slot l b) = .empty ∨ a.threadWorld.lookup (.slot l b) = .uninit
  atomicWrite : ∀ l o n,
    ((∃ ord ts, ev.action = .atomicStore l o n ord ts) ∨
     (∃ ord rts wts, ev.action = .atomicRmw l o n ord rts wts) ∨
     (∃ so fo rts wts, ev.action = .atomicCas l o n so fo true rts wts)) →
    0 < n ∧ l < s.heap.raw.nextLoc ∧
    ∃ a, g.threads.find? c.tid = some a ∧
      ∀ b, o ≤ b → b < o + n → ∃ q, a.threadWorld.lookup (.slot l b) = .atomic q (o, n)
  atomicRead : ∀ l o n,
    ((∃ ord ts, ev.action = .atomicLoad l o n ord ts) ∨
     (∃ so fo rts wts, ev.action = .atomicCas l o n so fo false rts wts)) →
    0 < n ∧ l < s.heap.raw.nextLoc ∧
    ∃ a, g.threads.find? c.tid = some a ∧
      ∀ b, o ≤ b → b < o + n → ∃ q, a.threadWorld.lookup (.slot l b) = .atomic q (o, n)
  promote : ∀ l o n ph ts, ev.action = .promoteAtomic l o n ph ts →
    0 < n ∧ l < s.heap.raw.nextLoc ∧
    ∃ t a, s.threads.find? c.tid = some t ∧ g.threads.find? c.tid = some a ∧
      RangeVisible s.heap ⟨l, o, o + n⟩ t.curView ∧
      ∀ b, o ≤ b → b < o + n → a.threadWorld.lookup (.slot l b) = .share .one

/-- Structural heap and metadata delta across one concurrent step. -/
structure HeapDelta (ww : WordWidth) (s : ConcState) (g : ConcGhost) (c : SchedChoice)
    (s' : ConcState) (g' : ConcGhost) (ev : ConcEvent) : Prop where
  nextLocLe : s.heap.raw.nextLoc ≤ s'.heap.raw.nextLoc
  nextTidLe : s.nextTid ≤ s'.nextTid
  logExt : PackLogExt g.log g'.log
  msgsOrdered : ViewHeap.MsgsOrdered s'.heap.msgs
  rawChange :
    (s'.heap.raw = s.heap.raw ∧ s'.heap.msgs = s.heap.msgs) ∨
    (∃ l addr n al stack, ev.action = .alloc l addr n stack ∧
      s.heap.raw.allocBlock ww addr n al stack = some (l, s'.heap.raw) ∧
      s'.heap.msgs = s.heap.msgs) ∨
    (∃ l stack, ev.action = .free l stack ∧
      s.heap.raw.freeBlock l = some s'.heap.raw ∧
      s'.heap.msgs = s.heap.msgs) ∨
    (∃ msg : MemMsg,
      s.heap.raw.writeBytes msg.loc msg.off msg.bytes = some s'.heap.raw ∧
      s'.heap.msgs = msg :: s.heap.msgs ∧
      match ev.action with
      | .ordStore l o n _ => msg.isAtomic = false ∧ msg.loc = l ∧ msg.off = o ∧ msg.bytes.length = n
      | .atomicStore l o n .. | .atomicRmw l o n .. | .atomicCas l o n _ _ true .. =>
        msg.isAtomic = true ∧ msg.loc = l ∧ msg.off = o ∧ msg.bytes.length = n
      | _ => False) ∨
    (∃ msg : MemMsg,
      ev.action = .promoteAtomic msg.loc msg.off msg.bytes.length msg.phaseId msg.ts ∧
      s'.heap.raw = s.heap.raw ∧ s'.heap.msgs = msg :: s.heap.msgs ∧
      s.heap.raw.readBytes msg.loc msg.off msg.bytes.length = some msg.bytes)

/-- Complete ghost-transition witness for one step of `stepConc`. -/
structure GhostStep (p : Prog) (types : ProgTypes) (s : ConcState) (env : Verify.Env)
    (g : ConcGhost) (c : SchedChoice) (s' : ConcState) (g' : ConcGhost) (ev : ConcEvent) : Prop where
  notStuck : s'.status ≠ .stuck
  valid' : s'.status = .running → ConcGhost.Valid p types s' env g'
  actor : ev.tid = c.tid
  other : ∀ i, i ≠ c.tid → ev.action ≠ .spawn i → ev.action ≠ .join i →
    g'.threads.find? i = g.threads.find? i ∧
    (s'.threads.find? i = s.threads.find? i ∨
     (ev.action = .fence .globalExpedited ∧
      ∃ b v, s.threads.find? i = some b ∧ b.completed = none ∧
        s'.threads.find? i = some (b.acquire v)))
  noExit : g.globalWorld.lookup (.effect .exit 0) = .empty →
    g'.globalWorld.lookup (.effect .exit 0) = .empty
  handles : HandleDelta s g c s' g' ev
  perm : PermDelta s g c s' g' ev
  access : AccessDelta s g c ev
  heap : HeapDelta p.wordWidth s g c s' g' ev

namespace GhostStep

variable {p : Prog} {types : ProgTypes} {s s' : ConcState} {env : Verify.Env}
  {g g' : ConcGhost} {c : SchedChoice} {ev : ConcEvent}

theorem toStateWf (step : GhostStep p types s env g c s' g' ev)
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) : ConcStateWf p types s' :=
  ⟨ver, col, step.notStuck, fun run => ⟨env, g', idx, step.valid' run⟩⟩

/-- Terminal step (`s'.status ≠ .running`, e.g. `exit`, `trap`, `stackOverflow`, or
main `ret`): ghost `g' = g` carries no further running-state obligations. -/
theorem ofTerminal
    (notStuck : s'.status ≠ .stuck) (notRun : s'.status ≠ .running)
    (actor : ev.tid = c.tid)
    (notSpawn : ∀ k, ev.action ≠ .spawn k) (notJoin : ∀ k, ev.action ≠ .join k)
    (notLoad : ∀ l o n, ev.action ≠ .ordLoad l o n)
    (notStore : ∀ l o n ts, ev.action ≠ .ordStore l o n ts)
    (notFree : ∀ l st, ev.action ≠ .free l st)
    (notAtomicW : ∀ l o n,
      ¬((∃ ord ts, ev.action = .atomicStore l o n ord ts) ∨
        (∃ ord rts wts, ev.action = .atomicRmw l o n ord rts wts) ∨
        (∃ so fo rts wts, ev.action = .atomicCas l o n so fo true rts wts)))
    (notAtomicR : ∀ l o n,
      ¬((∃ ord ts, ev.action = .atomicLoad l o n ord ts) ∨
        (∃ so fo rts wts, ev.action = .atomicCas l o n so fo false rts wts)))
    (notPromote : ∀ l o n ph ts, ev.action ≠ .promoteAtomic l o n ph ts)
    (otherTh : ∀ i, i ≠ c.tid → s'.threads.find? i = s.threads.find? i)
    (sameRaw : s'.heap.raw = s.heap.raw) (sameMsgs : s'.heap.msgs = s.heap.msgs)
    (nextTid : s.nextTid ≤ s'.nextTid)
    (ord : ViewHeap.MsgsOrdered s.heap.msgs) :
    GhostStep p types s env g c s' g ev := by
  refine ⟨notStuck, fun run => False.elim (notRun run), actor,
    fun i ne _ _ => ⟨rfl, .inl (otherTh i ne)⟩, fun h => h, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun k h => False.elim (notSpawn k h), fun k h => False.elim (notJoin k h),
      fun _ _ _ _ _ _ run => False.elim (notRun run),
      fun _ _ _ hit ne => ⟨_, hit, ne⟩⟩
  · refine ⟨fun _ _ _ h => h, fun _ h1 h2 => False.elim (h2 h1),
      fun _ _ h => h,
      fun _ _ _ run => False.elim (notRun run),
      fun _ _ _ _ run => False.elim (notRun run),
      fun _ _ _ _ _ run => False.elim (notRun run),
      fun _ _ _ _ _ _ _ _ _ run => False.elim (notRun run),
      fun _ _ _ _ _ _ _ _ _ run => False.elim (notRun run),
      fun _ _ _ _ _ _ _ run => False.elim (notRun run)⟩
  · refine ⟨fun l o n h => False.elim (notLoad l o n h),
      fun l o n ts h => False.elim (notStore l o n ts h),
      fun l st h => False.elim (notFree l st h),
      fun l o n h => False.elim (notAtomicW l o n h),
      fun l o n h => False.elim (notAtomicR l o n h),
      fun l o n ph ts h => False.elim (notPromote l o n ph ts h)⟩
  · exact ⟨by rw [sameRaw]; exact Nat.le_refl _,
      nextTid, packLogExt_refl _, by rw [sameMsgs]; exact ord, .inl ⟨sameRaw, sameMsgs⟩⟩

/-- Purely local actor step preserving `threadWorld`, `pools`, `globalWorld`,
`heap.raw`, and `heap.msgs` (covers all pure ops, non-alloc/non-spawn/non-match
branches, and non-join control ops). -/
theorem ofSameWorld {u : ThreadState} {a tg' : ThreadGhost}
    (valid' : ConcGhost.Valid p types s' env g')
    (run' : s'.status = .running)
    (ga : g.threads.find? c.tid = some a)
    (actor : ev.tid = c.tid)
    (notSpawn : ∀ k, ev.action ≠ .spawn k) (notJoin : ∀ k, ev.action ≠ .join k)
    (notLoad : ∀ l o n, ev.action ≠ .ordLoad l o n)
    (notStore : ∀ l o n ts, ev.action ≠ .ordStore l o n ts)
    (notFree : ∀ l st, ev.action ≠ .free l st)
    (notAtomicW : ∀ l o n,
      ¬((∃ ord ts, ev.action = .atomicStore l o n ord ts) ∨
        (∃ ord rts wts, ev.action = .atomicRmw l o n ord rts wts) ∨
        (∃ so fo rts wts, ev.action = .atomicCas l o n so fo true rts wts)))
    (notAtomicR : ∀ l o n,
      ¬((∃ ord ts, ev.action = .atomicLoad l o n ord ts) ∨
        (∃ so fo rts wts, ev.action = .atomicCas l o n so fo false rts wts)))
    (notPromote : ∀ l o n ph ts, ev.action ≠ .promoteAtomic l o n ph ts)
    (sTh : s'.threads = s.threads.insert c.tid u)
    (gTh : g'.threads = g.threads.insert c.tid tg')
    (sameWorld : tg'.threadWorld = a.threadWorld)
    (liveKeep : ∀ m, a.threadWorld.lookup (.threadHandle m) = .share .one → u.completed = none)
    (samePools : g'.pools = g.pools)
    (sameGlobal : g'.globalWorld = g.globalWorld)
    (logExt : PackLogExt g.log g'.log)
    (sameRaw : s'.heap.raw = s.heap.raw) (sameMsgs : s'.heap.msgs = s.heap.msgs)
    (nextTid : s.nextTid ≤ s'.nextTid)
    (ord : ViewHeap.MsgsOrdered s.heap.msgs) :
    GhostStep p types s env g c s' g' ev := by
  refine ⟨(by rw [run']; intro h; cases h), fun _ => valid', actor, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ne _ _
    rw [sTh, gTh, SortedMap.find?_insert_ne _ _ ne, SortedMap.find?_insert_ne _ _ ne]
    exact ⟨rfl, .inl rfl⟩
  · rw [sameGlobal]; exact fun h => h
  · refine ⟨fun k h => False.elim (notSpawn k h), fun k h => False.elim (notJoin k h), ?_, ?_⟩
    · intro m a0 _ _ ga0 hold _
      cases Option.some.inj (ga.symm.trans ga0)
      refine ⟨u, tg', ?_, ?_, liveKeep m hold, ?_⟩
      · rw [sTh, SortedMap.find?_insert_same]
      · rw [gTh, SortedMap.find?_insert_same]
      · rw [sameWorld]; exact hold
    · intro _ m pg' hit ne
      rw [gTh, SortedMap.find?_insert_same] at hit
      cases hit
      rw [sameWorld] at ne
      exact ⟨a, ga, ne⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l b _ h; rw [sameGlobal]; exact h
    · intro pid h1 h2; rw [sameGlobal] at h2; exact False.elim (h2 h1)
    · intro key _ h; rw [sameGlobal]; exact h
    · intro tid tg0 key _ hit atom
      by_cases eq : tid = c.tid
      · subst eq
        rw [gTh, SortedMap.find?_insert_same] at hit
        cases hit
        rw [sameWorld] at atom
        exact .inl ⟨a, ga, atom⟩
      · rw [gTh, SortedMap.find?_insert_ne _ _ eq] at hit
        exact .inl ⟨tg0, hit, atom⟩
    · intro pid pe' w' key _ hit mem atom
      rw [samePools] at hit
      exact .inl ⟨pe', w', hit, mem, atom⟩
    · intro a0 key ga0 _ ne _
      cases Option.some.inj (ga.symm.trans ga0)
      exact .inl ⟨tg', by rw [gTh, SortedMap.find?_insert_same], by rw [sameWorld]; exact ne⟩
    · intro pid pe w key find live mem _ ne _
      exact .inl ⟨pe, by rw [samePools]; exact find, live, w, mem, ne⟩
    · intro pid pe w key find dead mem _ ne _
      exact .inl ⟨pe, by rw [samePools]; exact find, dead, w, mem, ne⟩
    · intro k _ _ h; exact False.elim (notJoin k h)
  · refine ⟨fun l o n h => False.elim (notLoad l o n h),
      fun l o n ts h => False.elim (notStore l o n ts h),
      fun l st h => False.elim (notFree l st h),
      fun l o n h => False.elim (notAtomicW l o n h),
      fun l o n h => False.elim (notAtomicR l o n h),
      fun l o n ph ts h => False.elim (notPromote l o n ph ts h)⟩
  · exact ⟨by rw [sameRaw]; exact Nat.le_refl _,
      nextTid, logExt, by rw [sameMsgs]; exact ord, .inl ⟨sameRaw, sameMsgs⟩⟩

end GhostStep

end LambekSpec
