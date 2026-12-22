import LambekSpec.Soundness
import LambekSpec.ConcProgress

/-! Unconditional trap-freedom (connecting `Soundness` to `ConcProgress`),
multi-threaded `sync`-entry initialization, and soundness-backed progress. -/
namespace LambekSpec

section SyncEntry

variable {p : Prog} {f : Func} {s₀ : ConcState} {code : List (FuncId × PhysAddr)} {start : PhysAddr}

private theorem disjoint_stack_sync :
    ∃ w, PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .sync 0) = some w ∧
      ∀ k, k ≠ .stackTop 0 0 → k ≠ .effect .sync 0 → w.lookup k = .empty := by
  have ne : Key.stackTop 0 0 ≠ .effect .sync 0 := by intro h; cases h
  have hc := WorldPerm.singleton_disjoint ne (Perm.share .one) (Perm.share .one)
  cases op : PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .sync 0) with
  | none =>
    unfold PCM.Compat at hc
    change (PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .sync 0)).isSome = true at hc
    rw [op] at hc
    cases hc
  | some w =>
    refine ⟨w, rfl, fun k h1 h2 => ?_⟩
    have lk := SortedFinMap.op_lookup op k
    unfold WorldPerm.stackTopPerm WorldPerm.effectPerm at lk
    rw [SortedFinMap.lookup_singleton_ne h1, SortedFinMap.lookup_singleton_ne h2,
        PCM.op_unit_left] at lk
    exact (Option.some.inj lk).symm

/-- A multi-threaded closed entry with `paramCaps = [(0, .effect .sync)]` starts with
only its main stack token and the thread-0 sync capability. -/
theorem InitEntryOk.sync {hardware} (init : initConcState p [] code start hardware = some s₀)
    (quant : f.quant = {}) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, .effect .sync)]) :
    ∃ w, InitEntryOk p f [] s₀.heap.raw [] {} (.effectPerm .sync 0) w := by
  obtain ⟨_, _, init⟩ := option_bind_some init
  obtain ⟨_, _, init⟩ := option_bind_some init
  obtain ⟨h, hs, init⟩ := option_bind_some init
  obtain ⟨_, _, out⟩ := option_bind_some init
  cases out
  have raw : RawHeap.initStaticHeap p code start = some h.raw := ViewHeap.projectRawHeap_initStatic hs
  have stat := (StateWf.initStatics raw).heap
  obtain ⟨w, join, absent⟩ := disjoint_stack_sync
  have slot (l o) := absent (.slot l o) (by intro e; cases e) (by intro e; cases e)
  refine ⟨w, ?_, .nil, ?_, ?_, ?_, join, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun f => absent (.feat f) (by intro eq; cases eq) (by intro eq; cases eq)⟩
  · rw [quant]
    refine ⟨?_, (fun _ m => nomatch m), fun _ m => nomatch m⟩
    intro sort v mem
    cases sort <;> cases mem
  · rw [values]; trivial
  · rw [values]; exact fun _ _ m => nomatch m
  · rw [caps]
    exact .cons (.flat rfl trivial trivial trivial) .nil (PCM.op_unit_right _)
  · refine ⟨stat.geometry, stat.statics, fun l o ne => False.elim (ne (slot l o)), ?_, ?_, ?_,
      fun f => .inl (absent (.feat f) (by intro eq; cases eq) (by intro eq; cases eq))⟩
    · exact fun l ne => False.elim (ne (absent (.baseOwn l) (by intro e; cases e) (by intro e; cases e)))
    · exact fun l ne => False.elim (ne (absent (.stackFrame l) (by intro e; cases e) (by intro e; cases e)))
    · exact fun r l o ne => False.elim (ne (absent (.reclaim r l o) (by intro e; cases e) (by intro e; cases e)))
  · intro l o rd
    rw [slot] at rd
    cases rd with | inl e => cases e | inr e => cases e
  · rw [caps]
    intro k c mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq; trivial
    · cases tail
  · rw [caps]
    intro k c l u d n a prev next mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · cases tail
  · rw [caps]
    intro k v fn σ mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · cases tail
  · exact fun pid ne => False.elim (ne (absent (.poolCap pid) (by intro e; cases e) (by intro e; cases e)))
  · exact .inl (absent (.poolCap 0) (by intro e; cases e) (by intro e; cases e))
  · exact fun pid => absent (.poolDead pid) (by intro e; cases e) (by intro e; cases e)
  · exact fun pid l off => absent (.reclaim pid l off) (by intro e; cases e) (by intro e; cases e)

theorem conc_sound_no_stuck_sync {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {cs : List SchedChoice}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, .effect .sync)]) (closed : p.hasExtern = false)
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck := by
  obtain ⟨_, entry⟩ := InitEntryOk.sync init quant values caps
  exact conc_sound_no_stuck_closed ok col init addr main entry closed cs sched

end SyncEntry

/-- Virtual address headroom for stack-cell allocations along every running step
of an admissible schedule. -/
def ScheduleAddrFits (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (cs : List SchedChoice) : Prop :=
  ∀ pre c tail, cs = pre ++ c :: tail →
    let u := runSteps p types mmio ext limit s pre
    u.status = .running → StepAddrFits p.wordWidth u c

section TrapFree

variable {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
  {limit : Nat} {s s₀ : ConcState} {cs : List SchedChoice}

private theorem build_wf_trace (wf : ConcStateWf p types s) (closed : p.hasExtern = false)
    (sched : AdmissibleSchedule p types mmio ext limit s cs)
    (space : ScheduleAddrFits p types mmio ext limit s cs) :
    ∃ trace, ConcWfTrace p types mmio ext limit s trace (runSteps p types mmio ext limit s cs) ∧
      (∀ pre c tail, cs = pre ++ c :: tail →
        let u := runSteps p types mmio ext limit s pre
        u.status = .running →
        ∃ s' ev, stepConc p types mmio ext limit u c = .ok s' ev ∧ (s', ev) ∈ trace) := by
  induction cs generalizing s with
  | nil =>
    refine ⟨[], .nil, fun pre c tail eq => ?_⟩
    cases pre <;> cases eq
  | cons c cs ih =>
    cases status : s.status with
    | running =>
      have choice : AdmissibleChoice p s c := sched [] c cs rfl status
      have fit : StepAddrFits p.wordWidth s c := space [] c cs rfl status
      obtain ⟨s', ev, step, wf'⟩ := stepConc_sound (mmio := mmio) (limit := limit) wf
        (ExternContract.closed closed) choice
      have sched' : AdmissibleSchedule p types mmio ext limit s' cs := by
        intro pre d tail eq
        have sub := sched (c :: pre) d tail (by rw [eq]; rfl)
        rw [runSteps, status, step] at sub
        exact sub
      have space' : ScheduleAddrFits p types mmio ext limit s' cs := by
        intro pre d tail eq
        have sub := space (c :: pre) d tail (by rw [eq]; rfl)
        rw [runSteps, status, step] at sub
        exact sub
      obtain ⟨rest, tr, mem⟩ := ih wf' sched' space'
      refine ⟨(s', ev) :: rest, ?_, ?_⟩
      · rw [runSteps, status, step]
        exact .cons wf choice fit step tr
      · intro pre d tail eq
        dsimp only
        intro uRun
        cases pre with
        | nil =>
          cases eq
          exact ⟨s', ev, step, .head _⟩
        | cons x xs =>
          cases eq
          rw [runSteps, status, step] at uRun ⊢
          obtain ⟨y, ev', st', inRest⟩ := mem xs d tail rfl uRun
          exact ⟨y, ev', st', .tail _ inRest⟩
    | _ =>
      refine ⟨[], ?_, ?_⟩
      · rw [runSteps, status]; exact .nil
      · intro pre d tail eq
        dsimp only
        intro uRun
        cases pre with
        | nil =>
          rw [runSteps] at uRun
          rw [status] at uRun
          cases uRun
        | cons x xs =>
          cases eq
          rw [runSteps, status] at uRun
          rw [status] at uRun
          cases uRun

/-- Unconditional trap-freedom (Proposition 6.3, part 1): every finite admissible
schedule from a verified closed program with static stack certificate `noTrapAt limit`
executes only clean steps (no `.trap`, no `.stackOverflow`) and never traps. -/
theorem conc_trap_free {args : List RawVal} {code : List (FuncId × PhysAddr)} {start : PhysAddr}
    {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p args code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s₀.heap.raw log i w0 w)
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs)
    (space : ScheduleAddrFits p types mmio ext limit s₀ cs) :
    (∀ pre c tail, cs = pre ++ c :: tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      ∃ s' ev, stepConc p types mmio ext limit u c = .ok s' ev ∧ CleanStep s' ev) ∧
    (runSteps p types mmio ext limit s₀ cs).status ≠ .trapped := by
  have wf0 := initConcState_wf ok col init addr main entry
  obtain ⟨trace, tr, mem⟩ := build_wf_trace wf0 closed sched space
  obtain ⟨cleanAll, lastClean⟩ := conc_trap_free_wf safe closed init tr
  refine ⟨fun pre c tail eq uRun => ?_, lastClean⟩
  obtain ⟨s', ev, step, inTr⟩ := mem pre c tail eq uRun
  exact ⟨s', ev, step, cleanAll (s', ev) inTr⟩

theorem conc_trap_free_nullary {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs)
    (space : ScheduleAddrFits p types mmio ext limit s₀ cs) :
    (∀ pre c tail, cs = pre ++ c :: tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      ∃ s' ev, stepConc p types mmio ext limit u c = .ok s' ev ∧ CleanStep s' ev) ∧
    (runSteps p types mmio ext limit s₀ cs).status ≠ .trapped :=
  conc_trap_free ok col safe closed init addr main (InitEntryOk.nullary init quant values caps)
    sched space

theorem conc_trap_free_sync {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, .effect .sync)])
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs)
    (space : ScheduleAddrFits p types mmio ext limit s₀ cs) :
    (∀ pre c tail, cs = pre ++ c :: tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      ∃ s' ev, stepConc p types mmio ext limit u c = .ok s' ev ∧ CleanStep s' ev) ∧
    (runSteps p types mmio ext limit s₀ cs).status ≠ .trapped := by
  obtain ⟨_, entry⟩ := InitEntryOk.sync init quant values caps
  exact conc_trap_free ok col safe closed init addr main entry sched space

/-- Soundness-backed one-step progress: discharges the `sound` obligation of
`conc_progress_wf` directly from `stepConc_sound`. -/
theorem conc_progress_of_order {env : Verify.Env} {g : ConcGhost}
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (wf : ConcStateWf p types s) (inv : StackBoundWf p limit s)
    (valid : ConcGhost.Valid p types s env g) (run : s.status = .running)
    (main : MainLive s) (order : HandleOrder s g)
    (space : ∀ tid, AdmissibleChoice p s {tid} → StepAddrFits p.wordWidth s {tid}) :
    ∃ c s' ev, AdmissibleChoice p s c ∧ stepConc p types mmio ext limit s c = .ok s' ev ∧
      s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow :=
  conc_progress_wf safe closed wf inv valid run main order space
    (fun c ch => by
      obtain ⟨s', ev, step, _⟩ := stepConc_sound (mmio := mmio) (limit := limit) wf
        (ExternContract.closed closed) ch
      exact ⟨s', ev, step⟩)

end TrapFree

section HandleSteps

variable {p : Prog} {types : ProgTypes} {s s' : ConcState} {env : Verify.Env}
  {g g' : ConcGhost} {c : SchedChoice} {ev : ConcEvent}

private theorem spawnCases (a : ConcAction) :
    (∃ k, a = .spawn k) ∨ (∀ k, a ≠ .spawn k) := by
  cases a with
  | spawn k => exact .inl ⟨k, rfl⟩
  | _ => exact .inr (fun _ h => nomatch h)

/-- The scheduled actor already exists, so the spawn delta accounts for
every handle it retains as well as the one it creates. -/
theorem OrderStep.ofGhostStep (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c) (step : GhostStep p types s env g c s' g' ev)
    (_run : s'.status = .running) : OrderStep s g c s' g' ev := by
  constructor
  · intro tid tg k other hit held
    have noSpawn : ev.action ≠ .spawn tid := by
      intro spawn
      have rel := valid.threads _ (packLogExt_refl _) tid
      unfold ConcGhost.ThreadAt at rel
      rw [(step.handles.spawn tid spawn).2.2.1, hit] at rel
      cases rel
    have noJoin : ev.action ≠ .join tid := by
      intro join
      obtain ⟨_, _, _, _, _, _, old, _, _, _, clear, _⟩ := step.handles.join tid join
      cases Option.some.inj (hit.symm.trans old)
      exact held (clear k)
    exact ⟨tg, (step.other tid other noSpawn noJoin).1.trans hit, held⟩
  intro tid tg k hit held
  by_cases actor : tid = c.tid
  · subst tid
    rcases spawnCases ev.action with ⟨j, spawn⟩ | noSpawn
    · obtain ⟨fresh, lt, _, _, _, _, _, _, parent, _, _, _, _, _, keep⟩ :=
        step.handles.spawn j spawn
      by_cases newKey : k = j
      · subst k
        exact .inr ⟨rfl, spawn, fresh, fresh ▸ lt⟩
      cases Option.some.inj (hit.symm.trans parent)
      obtain ⟨t, get, _⟩ := choice.2
      have rel := valid.threads _ (packLogExt_refl _) c.tid
      unfold ConcGhost.ThreadAt at rel
      rw [get] at rel
      cases old : g.threads.find? c.tid with
      | none => rw [old] at rel; cases rel
      | some a => exact .inl ⟨a, rfl, fun empty => held ((keep a old k newKey).trans empty)⟩
    · exact .inl (step.handles.noNew noSpawn k tg hit held)
  have noSpawn : ev.action ≠ .spawn tid := by
    intro spawn
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, child, clear, _⟩ := step.handles.spawn tid spawn
    cases Option.some.inj (hit.symm.trans child)
    exact held (clear k)
  have noJoin : ev.action ≠ .join tid := by
    intro join
    obtain ⟨_, _, _, _, _, _, _, _, child, empty, _⟩ := step.handles.join tid join
    cases Option.some.inj (hit.symm.trans child)
    apply held
    rw [empty]
    rfl
  exact .inl ⟨tg, (step.other tid actor noSpawn noJoin).1.symm.trans hit, held⟩

/-- Any valid initial model has no handles. A direct handle would target
main, whose return convention excludes it, and verified packs hide none. -/
theorem HandleOrder.ofInitValid {args code start f}
    (ok : verifyProg p = .ok ()) (init : initConcState p args code start = some s)
    (main : p.lookupFunc? p.main = some f) (valid : ConcGhost.Valid p types s env g) :
    HandleOrder s g := by
  have table : s.threads = SortedMap.empty.insert 0 (ConcInit.mainThread f args) := by
    obtain ⟨_, _, init⟩ := option_bind_some init
    obtain ⟨_, get, init⟩ := option_bind_some init
    cases Option.some.inj (main.symm.trans get)
    obtain ⟨_, _, init⟩ := option_bind_some init
    obtain ⟨_, startThread, out⟩ := option_bind_some init
    cases out
    rw [(ConcInit.start_eq) startThread]
  have absent (tid) (ne : tid ≠ 0) : s.threads.find? tid = none := by
    rw [table, SortedMap.find?_insert_ne _ _ ne, SortedMap.find?_empty]
  intro tid tg k hit held
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [hit] at rel
  by_cases zero : tid = 0
  · subst tid
    rw [table, SortedMap.find?_insert_same] at rel
    obtain ⟨⟨_, _, tw, handles⟩⟩ := rel
    have hm := (handles rfl).1
    obtain ⟨_, act, _, _, frames, ret, prod⟩ := tw.body
    have saved : tg.saved = [] := by
      cases e : tg.saved with
      | nil => rfl
      | cons => rw [e] at frames; cases frames
    rw [saved] at ret prod
    have strip := (ret.2.1 rfl f main).2.2.2
    have noChild : ∀ cap ∈ tg.ctx.liveCaps.map Prod.snd, (ConcInit.NoChild) cap := by
      intro cap mem
      cases cap <;> try trivial
      obtain ⟨_, get⟩ := SoundnessControl.Transfer.memCaps.mp mem
      obtain ⟨j, _, _, _, _, child, ghost, _, _, _, _, _, sync, _⟩ := hm _ _ _ _ get
      by_cases eq : j = 0
      · subst j
        cases Option.some.inj (hit.symm.trans ghost)
        cases strip.symm.trans sync
      rw [absent j eq] at child
      cases child
    change PCM.op tg.frameWorld PCM.unit = some tg.threadWorld at prod
    rw [PCM.op_unit_right] at prod
    apply False.elim
    apply held
    rw [← Option.some.inj prod]
    cases idx : Verify.index p with
    | none => rw [verifyProg, idx] at ok; cases ok
    | some e =>
      exact (ConcInit.Future.absent) (ConcInit.Future.child) idx
        (SoundnessMemPack.checkedPacks idx ok) act.resources noChild
  rw [absent tid zero] at rel
  cases rel

end HandleSteps

-- The order belongs to a particular valid model. Keep that witness across
-- steps, asking for it only when the machine is still running.
private structure ProgressWf (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState) : Prop where
  wf : ConcStateWf p types s
  bound : StackBoundWf p limit s
  live : MainLive s
  model : s.status = .running → ∃ env g, Verify.index p = some env ∧
    ConcGhost.Valid p types s env g ∧ HandleOrder s g

private theorem ProgressWf.preserve {p : Prog} {types : ProgTypes} {mmio : MmioOracle}
    {ext : ExternOracle} {limit : Nat} {s : ConcState} {cs : List SchedChoice}
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (inv : ProgressWf p types limit s)
    (sched : AdmissibleSchedule p types mmio ext limit s cs) :
    ProgressWf p types limit (runSteps p types mmio ext limit s cs) := by
  induction cs generalizing s with
  | nil => exact inv
  | cons c cs ih =>
    cases status : s.status with
    | running =>
      have choice : AdmissibleChoice p s c := sched [] c cs rfl status
      obtain ⟨env, g, idx, valid, order⟩ := inv.model status
      obtain ⟨s', ev, g', step, ghost⟩ := stepConc_ghost (mmio := mmio) (ext := ext)
        (limit := limit) inv.wf.verified inv.wf.collected idx valid closed choice
      rw [runSteps, status, step]
      apply ih
      · refine ⟨ghost.toStateWf inv.wf.verified inv.wf.collected idx,
          StackBoundWf.step safe closed inv.wf inv.bound step, inv.live.step step, ?_⟩
        intro run
        exact ⟨env, g', idx, ghost.valid' run,
          order.step (OrderStep.ofGhostStep valid choice ghost run)⟩
      · intro pre d tail eq
        have sub := sched (c :: pre) d tail (by rw [eq]; rfl)
        rw [runSteps, status, step] at sub
        exact sub
    | _ => rw [runSteps, status]; exact inv

/-- At every running prefix of an admissible schedule there is an enabled,
clean step, given address headroom for the current choices. -/
theorem conc_progress {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {args : List RawVal} {code : List (FuncId × PhysAddr)} {start : PhysAddr}
    {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p args code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s₀.heap.raw log i w0 w)
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      (∀ tid, AdmissibleChoice p u {tid} → StepAddrFits p.wordWidth u {tid}) →
      ∃ c s' ev, AdmissibleChoice p u c ∧ stepConc p types mmio ext limit u c = .ok s' ev ∧
        s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow := by
  have wf := initConcState_wf ok col init addr main entry
  have initial : ProgressWf p types limit s₀ := by
    refine ⟨wf, StackBoundWf.init safe init, MainLive.init init, ?_⟩
    intro run
    obtain ⟨env, g, idx, valid⟩ := wf.model run
    exact ⟨env, g, idx, valid, HandleOrder.ofInitValid ok init main valid⟩
  intro pre tail split
  have reached := ProgressWf.preserve safe closed initial (sched.prefix split)
  intro u run space
  obtain ⟨_, _, _, valid, order⟩ := reached.model run
  exact conc_progress_of_order safe closed reached.wf reached.bound valid run reached.live order space

theorem conc_progress_nullary {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      (∀ tid, AdmissibleChoice p u {tid} → StepAddrFits p.wordWidth u {tid}) →
      ∃ c s' ev, AdmissibleChoice p u c ∧ stepConc p types mmio ext limit u c = .ok s' ev ∧
        s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow :=
  conc_progress ok col safe closed init addr main (InitEntryOk.nullary init quant values caps) sched

theorem conc_progress_sync {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
    {limit : Nat} {s₀ : ConcState} {cs : List SchedChoice}
    {code : List (FuncId × PhysAddr)} {start : PhysAddr} {f : Func}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, .effect .sync)])
    (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      u.status = .running →
      (∀ tid, AdmissibleChoice p u {tid} → StepAddrFits p.wordWidth u {tid}) →
      ∃ c s' ev, AdmissibleChoice p u c ∧ stepConc p types mmio ext limit u c = .ok s' ev ∧
        s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow := by
  obtain ⟨_, entry⟩ := InitEntryOk.sync init quant values caps
  exact conc_progress ok col safe closed init addr main entry sched

end LambekSpec
