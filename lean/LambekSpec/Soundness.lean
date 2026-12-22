import LambekSpec.SoundnessPureGhost
import LambekSpec.SoundnessMemPack
import LambekSpec.SoundnessEffect
import LambekSpec.SoundnessControl
import LambekSpec.SoundnessBranch

/-! Concurrent soundness for finite admissible schedules (Proposition 6.2). -/
namespace LambekSpec

theorem stepConc_ghost_nonExtern {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notExtern : ∀ id rs cs ds es σ q next, t.expr ≠ .call (.extern id) rs cs ds es σ q next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  cases expr : t.expr with
  | step i next =>
    cases i with
    | pure => exact step_pure_ghost ver col idx valid choice get expr
    | ghost => exact step_ghost_ghost ver col idx valid choice get expr
    | mem => exact step_mem_ghost ver col idx valid choice get expr
    | effect => exact step_effect_ghost ver col idx valid choice get expr
  | _ =>
    exact step_control_ghost_internal ver col idx valid choice get
      (by intro i next; rw [expr]; intro eq; cases eq) notExtern

theorem stepConc_ghost {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (closed : p.hasExtern = false) (choice : AdmissibleChoice p s c) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨t,get,_⟩ := choice.2
  cases expr : t.expr with
  | step i next =>
    cases i with
    | pure => exact step_pure_ghost ver col idx valid choice get expr
    | ghost => exact step_ghost_ghost ver col idx valid choice get expr
    | mem => exact step_mem_ghost ver col idx valid choice get expr
    | effect => exact step_effect_ghost ver col idx valid choice get expr
  | _ =>
    exact step_control_ghost ver col idx valid closed choice get
      (by intro i next; rw [expr]; intro eq; cases eq)

theorem stepConc_sound {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (choice : AdmissibleChoice p s c) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨t,get,_⟩ := choice.2
  cases expr : t.expr with
  | step i next =>
    cases i with
    | pure => exact step_pure_sound wf choice get expr
    | ghost => exact step_ghost_sound wf choice get expr
    | mem => exact step_mem_sound wf choice get expr
    | effect => exact step_effect_sound wf choice get expr
  | _ =>
    exact step_control_sound wf hext choice get (by intro i next; rw [expr]; intro eq; cases eq)

/-- Only choices reached while running have obligations. The condition makes no
assumption about the result of the next step. -/
def AdmissibleSchedule (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (cs : List SchedChoice) : Prop :=
  ∀ pre c tail, cs = pre ++ c::tail →
    let u := runSteps p types mmio ext limit s pre
    u.status = .running → AdmissibleChoice p u c

variable {p : Prog} {types : ProgTypes} {s s₀ : ConcState} {mmio : MmioOracle}
  {ext : ExternOracle} {limit : Nat} {cs : List SchedChoice}

theorem AdmissibleSchedule.prefix (ok : AdmissibleSchedule p types mmio ext limit s cs)
    {pre tail} (split : cs = pre ++ tail) :
    AdmissibleSchedule p types mmio ext limit s pre := by
  intro xs c ys eq
  apply ok xs c (ys ++ tail)
  rw [split,eq,List.append_assoc,List.cons_append]

theorem runSteps_wf (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (ok : AdmissibleSchedule p types mmio ext limit s cs) :
    ConcStateWf p types (runSteps p types mmio ext limit s cs) := by
  induction cs generalizing s with
  | nil => exact wf
  | cons c cs ih =>
    cases status : s.status with
    | running =>
      have choice : AdmissibleChoice p s c := ok [] c cs rfl status
      obtain ⟨u,ev,step,next⟩ := stepConc_sound (mmio := mmio) (limit := limit) wf hext choice
      rw [runSteps,status,step]
      apply ih next
      intro pre d tail eq
      have sub := ok (c::pre) d tail (by rw [eq]; rfl)
      rw [runSteps,status,step] at sub
      exact sub
    | _ => rw [runSteps,status]; exact wf

theorem runSteps_prefix (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (ok : AdmissibleSchedule p types mmio ext limit s cs) {pre tail} (split : cs = pre ++ tail) :
    let u := runSteps p types mmio ext limit s pre
    ConcStateWf p types u ∧ u.status ≠ .stuck ∧
      ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck := by
  have reached := runSteps_wf wf hext (ok.prefix split)
  refine ⟨reached,reached.status,?_⟩
  intro c choice
  obtain ⟨_,_,step,_⟩ := stepConc_sound (mmio := mmio) (limit := limit) reached hext choice
  rw [step]; intro eq; cases eq

variable {args : List RawVal} {code : List (FuncId × PhysAddr)} {start : PhysAddr}
  {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm}

/-- Every prefix, including the empty and complete schedules, reaches a
well-formed state from which every admissible step avoids `.stuck`. -/
theorem conc_sound_no_stuck
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p args code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s₀.heap.raw log i w0 w) (hext : ExternContract p types ext)
    (cs : List SchedChoice) (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck :=
  fun _ _ split => runSteps_prefix (initConcState_wf ok col init addr main entry) hext sched split

theorem conc_sound_no_stuck_closed
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p args code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s₀.heap.raw log i w0 w) (closed : p.hasExtern = false)
    (cs : List SchedChoice) (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck :=
  conc_sound_no_stuck ok col init addr main entry (ExternContract.closed closed) cs sched


/-- A nullary entry starts with just the main stack token and an empty log. -/
theorem InitEntryOk.nullary {hardware} (init : initConcState p [] code start hardware = some s₀)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = []) :
    InitEntryOk p f [] s₀.heap.raw [] {} .empty (.stackTopPerm 0 0) := by
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨h,hs,init⟩ := option_bind_some init
  obtain ⟨_,_,out⟩ := option_bind_some init
  cases out
  have raw : RawHeap.initStaticHeap p code start = some h.raw := ViewHeap.projectRawHeap_initStatic hs
  have stat := (StateWf.initStatics raw).heap
  have absent (k : Key) (ne : k ≠ .stackTop 0 0) :
      (WorldPerm.stackTopPerm 0 0).lookup k = .empty :=
    SortedFinMap.lookup_singleton_ne ne (Perm.share .one)
  have slot (l o) := absent (.slot l o) (by intro eq; cases eq)
  refine ⟨?_,.nil,?_,?_,?_,PCM.op_unit_right _,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun f => absent (.feat f) (by intro eq; cases eq)⟩
  · rw [quant]
    refine ⟨?_,(fun _ m => nomatch m),fun _ m => nomatch m⟩
    intro sort v mem
    cases sort <;> cases mem
  · rw [values]; trivial
  · rw [values]; exact fun _ _ m => nomatch m
  · rw [caps]; exact .nil
  · refine ⟨stat.geometry,stat.statics,fun l o ne => False.elim (ne (slot l o)),?_,?_,?_,
      fun f => .inl (absent (.feat f) (by intro eq; cases eq))⟩
    · exact fun l ne => False.elim (ne (absent (.baseOwn l) (by intro eq; cases eq)))
    · exact fun l ne => False.elim (ne (absent (.stackFrame l) (by intro eq; cases eq)))
    exact fun r l o ne => False.elim (ne (absent (.reclaim r l o) (by intro eq; cases eq)))
  · intro l o rd
    rw [slot] at rd
    cases rd with | inl h => cases h | inr h => cases h
  · rw [caps]; exact fun _ _ m => nomatch m
  · rw [caps]; exact fun _ _ _ _ _ _ _ _ _ m => nomatch m
  · rw [caps]; exact fun _ _ _ _ m => nomatch m
  · exact fun pid ne => False.elim (ne (absent (.poolCap pid) (by intro eq; cases eq)))
  · exact .inl (absent _ (by intro eq; cases eq))
  · exact fun pid => absent _ (by intro eq; cases eq)
  exact fun pid l off => absent _ (by intro eq; cases eq)

theorem conc_sound_no_stuck_nullary
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p [] code start = some s₀)
    (addr : CodeAddrsOk p s₀.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = [])
    (closed : p.hasExtern = false)
    (cs : List SchedChoice) (sched : AdmissibleSchedule p types mmio ext limit s₀ cs) :
    ∀ pre tail, cs = pre ++ tail →
      let u := runSteps p types mmio ext limit s₀ pre
      ConcStateWf p types u ∧ u.status ≠ .stuck ∧
        ∀ c, AdmissibleChoice p u c → stepConc p types mmio ext limit u c ≠ .stuck :=
  conc_sound_no_stuck_closed ok col init addr main (InitEntryOk.nullary init quant values caps)
    closed cs sched

/-! Provenance for one successful machine transition. -/

theorem stepConc_prov {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap}
    {c : SchedChoice} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (closed : p.hasExtern = false)
    (choice : AdmissibleChoice p s c) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      (s'.status = .running → ∃ ed,
        Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
        Prov.UnaryEdit p types s s' m ev ed) := by
  obtain ⟨t,get,_⟩ := choice.2
  cases expr : t.expr with
  | step i next =>
    cases i with
    | pure =>
      obtain ⟨_,_,_,ed,run,ghost,tags,edit⟩ :=
        step_pure_prov (mmio := mmio) (ext := ext) (limit := limit) ver col idx valid inv choice get expr
      exact ⟨_,_,_,run,ghost,fun _ => ⟨ed,tags,edit⟩⟩
    | ghost =>
      obtain ⟨_,_,_,ed,run,ghost,tags,edit⟩ :=
        step_ghost_prov (mmio := mmio) (ext := ext) (limit := limit) ver col idx valid inv choice get expr
      exact ⟨_,_,_,run,ghost,fun _ => ⟨ed,tags,edit⟩⟩
    | mem => exact step_mem_prov ver col idx valid inv choice get expr
    | effect =>
      obtain ⟨_,_,_,ed,run,ghost,tags,edit⟩ :=
        step_effect_prov (mmio := mmio) (ext := ext) (limit := limit) ver col idx valid inv choice get expr
      exact ⟨_,_,_,run,ghost,fun _ => ⟨ed,tags,edit⟩⟩
  | _ =>
    exact step_control_prov ver col idx valid inv closed choice get
      (by intro i next; rw [expr]; intro eq; cases eq)

/-- The order used for eligibility depends on the outcome. A winning CAS
also checks the latest timestamp after observation, which preserves the history. -/
private theorem admissibleCas {p : Prog} {types : ProgTypes} {s : ConcState} {t : ThreadState}
    {c : SchedChoice} {ft : FuncTypes} {ty weak succ fail r exp des ds ok result}
    (col : collectProgTypes p = some types) (table : types.get t.funcId = some ft)
    (step : Conc.cas p.wordWidth ft c s t ty weak succ fail r exp des ds ok = some result) :
    CasChoice p s t c ty weak succ fail r exp := by
  obtain ⟨⟨l,o⟩,_,step⟩ := option_bind_some step
  obtain ⟨msg,pick,step⟩ := option_bind_some step
  obtain ⟨old,read,step⟩ := option_bind_some step
  obtain ⟨vs,regs,step⟩ := option_bind_some step
  obtain ⟨_,guarded,step⟩ := option_bind_some step
  have eligible := SoundnessControl.passed guarded
  have obj := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp eligible).1).1
  obtain ⟨loc,off,_,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp obj).2
  refine .inr ⟨msg,pick,?_⟩
  intro types' ft' old' vs' col' table' read' regs'
  cases col.symm.trans col'
  cases table.symm.trans table'
  cases read.symm.trans read'
  cases regs.symm.trans regs'
  dsimp only
  rw [loc,off]
  refine ⟨eligible,?_⟩
  intro win
  obtain ⟨⟨u,v⟩,obs,step⟩ := option_bind_some step
  dsimp only at step
  rw [win,Bool.not_true,ite_eq_right (by intro h; cases h)] at step
  obtain ⟨_,latest,_⟩ := option_bind_some step
  have eq := Nat.beq_eq.mp (SoundnessControl.passed latest)
  obtain ⟨_,_,obs⟩ := option_bind_some obs
  dsimp only at obs
  rw [win,ite_eq_left rfl] at obs
  cases succ <;> cases obs <;> exact eq

/-- A successful push can bypass allocation only when overflow traps the machine. -/
theorem stepConc_admissible_of_ok {p : Prog} {types : ProgTypes} {s u : ConcState}
    {c : SchedChoice} {ev : ConcEvent} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (col : collectProgTypes p = some types) (run : s.status = .running)
    (step : stepConc p types mmio ext limit s c = .ok u ev)
    (still : u.status = .running) :
    AdmissibleChoice p s c := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  rw [stepConc,run] at step
  cases get : s.threads.find? c.tid with
  | none => rw [get] at step; contradiction
  | some t =>
    rw [get] at step
    dsimp only at step
    split at step
    · contradiction
    rename_i active
    have clean : t.completed = none ∧ t.joined = false ∧ t.tid = c.tid := by
      cases done : t.completed <;> cases joined : t.joined <;>
        rw [done,joined] at active <;> try exact False.elim (active rfl)
      by_cases eq : t.tid = c.tid
      · exact ⟨rfl,rfl,eq⟩
      exact False.elim (active (by rw [bne_iff_ne.mpr eq]; rfl))
    refine ⟨run,t,get,clean.2.2,clean.1,clean.2.1,?_⟩
    split at step
    · contradiction
    rename_i ft table
    split at step
    · contradiction
    rename_i b v action transition
    cases step
    change b.status = .running at still
    rw [Conc.transition] at transition
    cases expr : t.expr <;> try trivial
    case threadJoin =>
      rw [expr] at transition
      obtain ⟨k,id,transition⟩ := option_bind_some transition
      obtain ⟨child,hit,transition⟩ := option_bind_some transition
      obtain ⟨_,gd,transition⟩ := option_bind_some transition
      obtain ⟨vs,done,_⟩ := option_bind_some transition
      obtain ⟨free,ne⟩ := Bool.and_eq_true_iff.mp (SoundnessControl.passed gd)
      refine ⟨k,child,vs,id,bne_iff_ne.mp ne,hit,done,?_⟩
      cases h : child.joined <;> rw [h] at free <;> first | rfl | cases free
    case step instr next =>
      rw [expr] at transition
      cases instr <;> try trivial
      case effect op =>
        cases op <;> try trivial
        case atomicLoad =>
          obtain ⟨_,pick,_⟩ := option_bind_some transition
          exact .inr (Option.isSome_of_eq_some pick)
        case atomicCas ty weak succ fail scope r one exp des ds ok cap sync pool feat pack =>
          dsimp only [Conc.effect] at transition
          exact admissibleCas (t := {t with expr := next}) (s := s) (c := c) (ty := ty)
            (weak := weak) (succ := succ) (fail := fail) (r := r) (exp := exp)
            (des := des) (ds := ds) (ok := ok) col table transition
      case mem op =>
        cases op <;> try trivial
        case pushStack n al cell lo hi stack len ptr align top out frame mem =>
          intro addr hit
          dsimp only [Conc.memory] at transition
          split at transition
          · cases transition; contradiction
          obtain ⟨_,alloc,_⟩ := option_bind_some transition
          rw [ViewHeap.allocBlock,hit] at alloc
          cases raw : s.heap.raw.allocBlock p.wordWidth addr n al true with
          | none => dsimp only [Option.getD] at alloc; rw [raw] at alloc; contradiction
          | some => rfl

theorem stepProvUnary {p : Prog} {types : ProgTypes} {env : Verify.Env}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (closed : p.hasExtern = false) :
    Prov.StepProvUnary p types env mmio ext limit := by
  intro s g m z c u ev run valid inv step still
  have choice := stepConc_admissible_of_ok col run step still
  obtain ⟨_,_,g',result,ghost,tracked⟩ :=
    stepConc_prov (mmio := mmio) (ext := ext) (limit := limit) ver col idx valid inv closed choice
  cases step.symm.trans result
  obtain ⟨ed,tags,edit⟩ := tracked still
  exact ⟨g',ed,ghost.valid' still,tags,edit⟩

end LambekSpec

