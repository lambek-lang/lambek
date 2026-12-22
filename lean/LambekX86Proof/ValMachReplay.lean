import LambekX86Proof.ValMachEntry

/-! Local replay at synchronization points. Silent target instructions are
finite between two matched edges. Explicitly invalid placements are allowed
to stop progress only when the target itself has no successor. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend LambekProof

structure Observed (r : RawState) (t : MSSAState) : Prop where
  good : r.status ≠ .stuck
  mmio : r.mmioLog = []
  log : r.ioLog = t.ioLog
  live : t.status = .running → r.status = .running
  done : ∀ out, t.outcome? = some out → mssaRawOutcome r = some out

theorem running {r : RawState} {s : MSSAState} (raw : r.status = .running)
    (mach : s.status = .running) (io : r.ioLog = s.ioLog) (mmio : r.mmioLog = []) :
    Observed r s :=
  ⟨by rw [raw]; decide,mmio,io,fun _ => raw,by simp [MSSAState.outcome?,mach]⟩

structure Advance (m : Machine) (r y : RawState) (c : RawChoice) : Prop where
  live : r.status = .running
  go : RawMachine.transition m.prog m.types m.mmio m.ext m.limit c r = some y
  quiet : r.mmioLog = []
  log : r.ioLog <+: y.ioLog

inductive Replay (m : Machine) (a : MSSAMachine) (R : RawState → MSSAState → Prop) :
    RawState → MSSAState → Nat → Prop where
  | done {r t} : Observed r t → t.status ≠ .running → Replay m a R r t 0
  | blocked {r t} : Observed r t → ¬MSSAPlacementOK t → stepMSSA a t = none →
      Replay m a R r t 0
  | source {r y t k c} : Observed r t → Advance m r y c →
      Replay m a R y t k → Replay m a R r t k
  | target {r s t k} : Observed r s → MSSAStep a s t →
      Replay m a R r t k → Replay m a R r s (k+1)
  | sync {r s y t c k} : Observed r s → Advance m r y c → MSSAStep a s t →
      Replay m a R y t k → Replay m a R r s 0
  | edge {r s y t c} : Observed r s → Advance m r y c → MSSAStep a s t →
      R y t → Replay m a R r s 0

variable {m : Machine} {a : MSSAMachine} {R : RawState → MSSAState → Prop}
  {root r y : RawState} {s t : MSSAState} {cs : Fuel} {k : Nat}

theorem Replay.observed (p : Replay m a R r t k) : Observed r t := by
  cases p <;> assumption

theorem Replay.progress (p : Replay m a R r t k) (run : t.status = .running)
    (pl : MSSAPlacementOK t) : ∃ u, MSSAStep a t u := by
  induction p with
  | done _ endState => contradiction
  | blocked _ no => contradiction
  | source _ _ _ ih => exact ih run pl
  | target _ step | sync _ _ step _ _ | edge _ _ step => exact ⟨_,step⟩

structure History (m : Machine) (root : RawState) (cs : Fuel) : Prop where
  ordered : ∀ ds es, ds <+: es → es <+: cs → (m.run ds root).ioLog <+: (m.run es root).ioLog
  earlier : ∀ ds, ds <+: cs → ds ≠ cs →
    (m.run ds root).status = .running ∧ (m.run ds root).mmioLog = []

private theorem prior {α : Type} {ds es : List α} {x} (h : ds <+: es ++ [x]) :
    ds = es ++ [x] ∨ ds <+: es := by
  rcases Nat.eq_or_lt_of_le h.length_le with eq|lt
  · exact .inl (h.eq_of_length eq)
  right
  have len : ds.length ≤ es.length := by simp at lt; omega
  have eq := List.prefix_iff_eq_take.mp h
  rw [List.take_append_of_le_length len] at eq
  rw [eq]
  exact List.take_prefix ..

theorem Advance.run {c} (adv : Advance m (m.run cs root) y c) :
    m.run (cs ++ [c]) root = y := by
  rw [run_append]
  generalize m.run cs root = x at adv ⊢
  unfold Machine.run
  rw [runRaw,adv.live,stepRaw,adv.live,adv.go]
  rfl

theorem History.snoc {c} (h : History m root cs) (adv : Advance m (m.run cs root) y c) :
    History m root (cs ++ [c]) := by
  constructor
  · intro ds es de esCs
    rcases prior esCs with rfl|sub
    · rcases prior de with rfl|pre
      · exact List.prefix_refl _
      rw [adv.run]
      exact (h.ordered ds cs pre (List.prefix_refl _)).trans adv.log
    exact h.ordered ds es de sub
  · intro ds pre ne
    have sub := (prior pre).resolve_left ne
    by_cases same : ds = cs
    · subst ds
      exact ⟨adv.live,adv.quiet⟩
    exact h.earlier _ sub same

def ReplayAt (m : Machine) (a : MSSAMachine) (R : RawState → MSSAState → Prop)
    (root : RawState) (cs : Fuel) (t : MSSAState) (k : Nat) :=
  History m root cs ∧ Replay m a R (m.run cs root) t k

def Productive (m : Machine) (a : MSSAMachine) (R : RawState → MSSAState → Prop) :=
  ∀ r t, R r t → ∃ k, Replay m a R r t k

theorem Replay.next (prod : Productive m a R) (p : Replay m a R r s k)
    (step : MSSAStep a s t) (h : History m root cs) (atR : m.run cs root = r) :
    ∃ ds j, ReplayAt m a R root ds t j ∧ cs <+: ds ∧ (cs.length = ds.length → j < k) := by
  induction p generalizing cs with
  | done _ stop =>
    unfold MSSAStep stepMSSA at step
    split at step <;> contradiction
  | blocked _ _ stuck =>
    rw [MSSAStep,stuck] at step
    contradiction
  | @source r y s k c _ adv _ ih =>
    subst r
    obtain ⟨ds,j,rel,pre,_⟩ := ih step (h.snoc adv) adv.run
    have le := pre.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at le
    exact ⟨ds,j,rel,(List.prefix_append ..).trans pre,by omega⟩
  | @target r _ _ _ _ go next _ =>
    cases mssaStep_deterministic step go
    subst r
    exact ⟨cs,_,⟨h,next⟩,List.prefix_refl _,fun _ => Nat.lt_succ_self _⟩
  | @sync r s y u c k _ adv go tail _ =>
    cases mssaStep_deterministic step go
    subst r
    exact ⟨cs ++ [c],k,⟨h.snoc adv,by rw [adv.run]; exact tail⟩,List.prefix_append ..,by simp⟩
  | @edge r s y u c _ adv go rel =>
    cases mssaStep_deterministic step go
    subst r
    obtain ⟨j,q⟩ := prod _ _ rel
    exact ⟨cs ++ [c],j,⟨h.snoc adv,by rw [adv.run]; exact q⟩,List.prefix_append ..,by simp⟩

theorem Productive.refines (prod : Productive m a R) (start : R root s) :
    MSSARefines (fun cs => m.run cs root) a s := by
  apply Simulation.refines (R := ReplayAt m a R root)
  constructor
  · obtain ⟨k,p⟩ := prod _ _ start
    refine ⟨[],k,⟨?_,?_⟩,p⟩
    · intro ds es h e
      simp only [List.prefix_nil] at e
      subst es
      simp only [List.prefix_nil] at h
      subst ds
      exact List.prefix_refl _
    · simp
  · rintro cs t k ⟨hist,p⟩
    have obs := p.observed
    refine ⟨obs.good,obs.mmio,obs.log,obs.live,obs.done,hist.ordered,?_⟩
    intro ds pre live
    refine ⟨?_,?_,hist.ordered _ _ pre (List.prefix_refl _)⟩
    · by_cases eq : ds = cs
      · exact eq.symm ▸ live
      exact (hist.earlier ds pre eq).1
    · by_cases eq : ds = cs
      · subst ds; exact obs.mmio
      exact (hist.earlier ds pre eq).2
  · exact fun h => h.2.progress
  · exact fun h act => h.2.next prod act h.1 rfl

end LambekX86Proof.ValMach
