import LambekX86Proof.EndToEndLift

namespace LambekX86Proof.Bridge
open LambekSpec LambekSpec.Passes

variable {p : Prog} {ct : ProgTypes} {rt : RawProgTypes} {lim : Nat}
  {s : ConcState} {r y : RawState} {ds : List SchedChoice}

structure Projection (s u : ConcState) (x : RawState) (tr : ObsTrace) : Prop where
  eq : RawEquiv u x
  io : x.ioLog = s.heap.ioLog.map Prod.snd ++ ios tr
  mmio : x.mmioLog = s.heap.mmioLog.map Prod.snd ++ mmios tr

theorem projectRun (agree : TypesAgree ct rt) (solo : SoloState p s) (eq : RawEquiv s r)
    (safe : (machine p ct lim).Safe s) (legal : (machine p ct lim).legal s ds) :
    Projection s ((machine p ct lim).run s ds) (raw p rt lim (ds.map SchedChoice.toRaw) r)
      ((machine p ct lim).obsTrace s ds) := by
  induction ds generalizing s r with
  | nil =>
    exact ⟨eq,(projectLogs eq).1.trans (List.append_nil _).symm,
      (projectLogs eq).2.trans (List.append_nil _).symm⟩
  | cons d ds ih =>
    by_cases run : s.status = .running
    case neg =>
      rw [Execution.obs_stopped run,stopped (by
        rw [eq.status]; cases h : s.status <;> first | exact (run h).elim | intro e; cases e)]
      have stop : (machine p ct lim).run s (d::ds) = s := by
        unfold Execution.run; rw [runSteps]
        cases h : s.status <;> first | rfl | exact (run h).elim
      rw [stop]
      exact ⟨eq,(projectLogs eq).1.trans (List.append_nil _).symm,
        (projectLogs eq).2.trans (List.append_nil _).symm⟩
    have ad := legal [] d ds rfl run
    obtain ⟨u,ev,step,safe'⟩ := safe.next ad
    obtain ⟨t,get,_⟩ := solo.thread
    have logs := (facts solo ad get step).logs
    rw [Execution.obs_cons step]
    have go : stepConc p ct zeroMmio noExtern lim s d = .ok u ev := step
    have sim := stepConc_admissible_sim agree solo eq zeroMmio lim ad
    rw [go] at sim
    generalize act : stepRaw p rt zeroMmio noRawExtern lim d.toRaw r = result at sim
    cases sim with
    | ok ss proj =>
      have recd := ih ss proj safe' (Execution.tail ad step legal)
      have next : (machine p ct lim).run s (d::ds) = (machine p ct lim).run u ds := by
        change runSteps p ct zeroMmio noExtern lim s _ = _
        rw [runSteps,run,go]
      rw [next,List.map_cons,raw,runRaw,eq.status,run]
      dsimp only [ConcStatus.toRaw]
      rw [act]
      refine ⟨recd.eq,recd.io.trans ?_,recd.mmio.trans ?_⟩
      · rw [logs.io,List.append_assoc]; simp only [ios,List.filterMap_append]
      rw [logs.mmio,List.append_assoc]; simp only [mmios,List.filterMap_append]
private theorem streamOfChain (xs : Nat → ObsTrace) (mono : ∀ i j, i ≤ j → xs i <+: xs j)
    (large : ∀ i, ∃ n, i < (xs n).length) : ∃ obs, InfiniteTrace xs obs := by
  let obs := fun i => (xs (large i).choose)[i]'(large i).choose_spec
  have eq (n) : streamPrefix obs (xs n).length = xs n := by
    refine List.ext_getElem (by simp [streamPrefix]) ?_
    intro i _ h
    simp only [streamPrefix,List.getElem_map,List.getElem_range,obs]
    rcases Nat.le_total (large i).choose n with le | le
    · exact (mono _ _ le).getElem (large i).choose_spec
    exact ((mono _ _ le).getElem h).symm
  refine ⟨obs,fun n => ⟨(xs n).length,by rw [eq]; exact List.prefix_refl _⟩,?_⟩
  intro i
  obtain ⟨n,lt⟩ := large i
  have pre := Execution.streamMono obs (Nat.le_of_lt lt)
  rw [eq] at pre
  exact ⟨n,pre⟩


theorem infiniteBack {a b : Execution} {t f} (ref : a.Refines b s t)
    (no : ¬a.overflows s) (inf : b.InfiniteLegal t f) :
    ∃ g, a.InfiniteLegal s g := by
  let xs := fun n => b.obsTrace t (streamPrefix f n)
  have mono : ∀ i j, i ≤ j → xs i <+: xs j :=
    fun _ _ le => Execution.obsMono (Execution.streamMono f le)
  by_cases settled : ∃ n, ∀ j ≥ n, xs j = xs n
  · obtain ⟨n,eq⟩ := settled
    rcases ref.diverges (xs n) ⟨f,inf,n,eq⟩ with ⟨g,path,_⟩|⟨_,hit,_⟩
    · exact ⟨g,path⟩
    exact (no ⟨_,hit⟩).elim
  have large (i : Nat) : ∃ n, i ≤ (xs n).length := by
    induction i with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨n,h⟩ := ih
      apply Classical.byContradiction
      intro none
      apply settled
      refine ⟨n,fun j le => Eq.symm ((mono n j le).eq_of_length ?_)⟩
      have bound : ¬ i+1 ≤ (xs j).length := fun hj => none ⟨j,hj⟩
      exact Nat.le_antisymm (mono n j le).length_le (by omega)
  obtain ⟨tr,htr⟩ := streamOfChain xs mono (fun i => large (i+1))
  rcases ref.reacts tr ⟨f,inf,htr⟩ with ⟨g,path,_⟩|⟨_,hit,_⟩
  · exact ⟨g,path⟩
  exact (no ⟨_,hit⟩).elim

abbrev top (p : Prog) (ct : ProgTypes) := machine p ct WordWidth.w64.maxAddr

structure Pair (p q : Prog) (rt' : RawProgTypes) (r' : RawState) : Prop where
  data : ∃ ct ct' rt s t r,
    RawStart p rt r ∧ Start p ct rt s r ∧ Start q ct' rt' t r' ∧
    (top p ct).Safe s ∧ ¬(top p ct).overflows s ∧ (top p ct).Refines (top q ct') s t

variable {q : Prog} {rt' : RawProgTypes} {r' : RawState}

theorem Pair.terminates (pair : Pair p q rt' r') (entry : entryOK q = true)
    (closed : q.hasExtern = false) (term : RawTerminates p)
    (lim : Nat) (choices : Nat → RawChoice)
    (good : ∀ n, (raw q rt' lim (streamPrefix choices n) r').status ≠ .stuck) :
    ∃ n, (raw q rt' lim (streamPrefix choices n) r').status ≠ .running := by
  obtain ⟨ct,ct',rt,s,t,r,init,src,dst,safe,no,ref⟩ := pair.data
  apply Classical.byContradiction
  intro never
  have inf : (top q ct').InfiniteLegal t (RawChoice.toSolo ∘ choices) := by
    intro n
    have live := Classical.byContradiction (fun h => never ⟨n,h⟩)
    obtain ⟨ds,u,x,legal,run,eq,_,_,_,same⟩ := (liftRun entry closed dst.agree dst.solo dst.eq
      dst.wf (by intro _ h; cases dst.live.symm.trans h) (.inr (mt ref.stack no)) rfl (good n)).witness
    obtain ⟨rfl,rfl⟩ := same (by rw [live]; intro h; cases h)
    unfold streamPrefix at *
    rw [← List.map_map]
    exact ⟨legal,run.symm ▸ running eq live⟩
  obtain ⟨g,path⟩ := infiniteBack ref no inf
  have active (n) : (raw p rt WordWidth.w64.maxAddr
      (streamPrefix (SchedChoice.toRaw ∘ g) n) r).status = .running := by
    have pr := projectRun src.agree src.solo src.eq safe (path n).1
    unfold streamPrefix at *
    rw [← List.map_map,pr.eq.status]
    exact congrArg ConcStatus.toRaw (path n).2
  obtain ⟨n,endRun⟩ := term.2 rt r init WordWidth.w64.maxAddr (SchedChoice.toRaw ∘ g)
    (fun n bad => by cases (active n).symm.trans bad)
  exact endRun (active n)

private theorem sameStatus {u v : ConcState} (eq : v.outcome = u.outcome)
    (_good : u.status ≠ .stuck) : v.status = u.status := by
  unfold ConcState.outcome at eq
  cases h : u.status <;> cases k : v.status <;> rw [h,k] at eq <;>
    simp_all only [Option.some.injEq,ConcOutcome.halted.injEq,ConcOutcome.exited.injEq] <;>
    first | rfl | contradiction | exact congrArg _ eq.1

theorem Pair.replay (pair : Pair p q rt' r') (entry : entryOK q = true)
    (closed : q.hasExtern = false) {cs} (run : raw q rt' lim cs r' = y)
    (good : y.status ≠ .stuck) (mmio : y.mmioLog = []) :
    ∃ x, RawReachable p x ∧ x.ioLog = y.ioLog ∧ (y.status ≠ .trapped → x.status = y.status) := by
  obtain ⟨ct,ct',rt,s,t,r,init,src,dst,safe,no,ref⟩ := pair.data
  obtain ⟨ds,u,z,legal,endRun,eq,_,io,mm,same⟩ := (liftRun entry closed dst.agree dst.solo
    dst.eq dst.wf (by intro _ h; cases dst.live.symm.trans h) (.inr (mt ref.stack no)) run good).witness
  obtain ⟨xs,allowed,⟨trace,out⟩|⟨hit,_⟩⟩ := ref.schedules ds legal
  case inr => exact (no ⟨_,hit⟩).elim
  have left := projectRun src.agree src.solo src.eq safe allowed
  have right := projectRun dst.agree dst.solo dst.eq ref.safe legal
  rw [endRun] at right out
  have ident := Option.some.inj (right.eq.symm.trans eq)
  have ok : ((top p ct).run s xs).status ≠ .stuck := by
    intro bad
    exact safe _ allowed (by rw [ConcState.outcome,bad])
  let x := raw p rt WordWidth.w64.maxAddr (xs.map SchedChoice.toRaw) r
  have observed : x.ioLog = y.ioLog := by
    rw [← io,← ident,left.io,right.io,trace,← (projectLogs src.eq).1,
      ← (projectLogs dst.eq).1,src.io,dst.io]
  have silent : x.mmioLog = [] := by
    rw [← mmio,← mm,← ident,left.mmio,right.mmio,trace,← (projectLogs src.eq).2,
      ← (projectLogs dst.eq).2,src.mmio,dst.mmio]
  refine ⟨x,⟨rt,r,_,_,init,rfl,?_,silent⟩,observed,?_⟩
  · rw [left.eq.status]
    cases h : ((top p ct).run s xs).status <;> first | exact (ok h).elim | intro bad; cases bad
  intro ne
  rw [← (same ne).2,eq.status,left.eq.status,sameStatus out ok]

end LambekX86Proof.Bridge
