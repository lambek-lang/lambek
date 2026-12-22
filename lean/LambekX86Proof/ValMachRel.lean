import LambekBackend.Native.ValMach
import LambekProof.DeadBranch

/-! A backward simulation may account for a whole source block at once.
The rank bounds runs of target instructions for which no new source
choice is consumed. In particular a finite source path cannot explain
an infinite target path. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekSpec.Passes LambekSpec.Passes.Execution LambekBackend LambekProof

abbrev Run := Fuel → RawState

/-- Each cut records the intervening raw observations too. -/
structure Cut (run : Run) (cs : Fuel) (t : MSSAState) : Prop where
  good : (run cs).status ≠ .stuck
  mmio : (run cs).mmioLog = []
  log : (run cs).ioLog = t.ioLog
  live : t.status = .running → (run cs).status = .running
  done : ∀ out, t.outcome? = some out → mssaRawOutcome (run cs) = some out
  ordered : ∀ ds es, ds <+: es → es <+: cs → (run ds).ioLog <+: (run es).ioLog
  history : ∀ ds, ds <+: cs → (run cs).status = .running →
    (run ds).status = .running ∧ (run ds).mmioLog = [] ∧ (run ds).ioLog <+: (run cs).ioLog

structure Simulation (run : Run) (a : MSSAMachine) (s : MSSAState)
    (R : Fuel → MSSAState → Nat → Prop) : Prop where
  start : ∃ cs k, R cs s k
  cut : ∀ {cs t k}, R cs t k → Cut run cs t
  progress : ∀ {cs t k}, R cs t k → t.status = .running → MSSAPlacementOK t →
    ∃ u, MSSAStep a t u
  step : ∀ {cs t k u}, R cs t k → MSSAStep a t u →
    ∃ ds j, R ds u j ∧ cs <+: ds ∧ (cs.length = ds.length → j < k)

variable {run : Run} {a : MSSAMachine} {s : MSSAState} {R : Fuel → MSSAState → Nat → Prop}

theorem Simulation.reach (sim : Simulation run a s R) {t} (h : MSSAStar a s t) :
    ∃ cs k, R cs t k := by
  obtain ⟨cs,k,start⟩ := sim.start
  have step := @sim.step
  clear sim
  induction h generalizing cs k with
  | refl => exact ⟨_,_,start⟩
  | cons act _ ih =>
    obtain ⟨_,_,next,_⟩ := step start act
    exact ih _ _ next

private theorem cofinal (l rank : Nat → Nat) (inc : ∀ n, l n ≤ l (n+1))
    (dec : ∀ n, l n = l (n+1) → rank (n+1) < rank n) (i : Nat) :
    ∃ n, i ≤ l n := by
  have more (n : Nat) : ∃ j, l n < l j := by
    suffices ∀ k n, rank n ≤ k → ∃ j, l n < l j from this _ n (Nat.le_refl _)
    intro k
    induction k with
    | zero =>
      intro m h
      refine ⟨m+1,Nat.lt_of_le_of_ne (inc m) (fun eq => ?_)⟩
      have := dec m eq
      omega
    | succ k ih =>
      intro m h
      rcases Nat.eq_or_lt_of_le (inc m) with eq|lt
      · rw [eq]
        exact ih (m+1) (by have := dec m eq; omega)
      exact ⟨_,lt⟩
  induction i with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨j,lt⟩ := more n
    exact ⟨j,by omega⟩

private theorem stream (xs : Nat → Fuel) (next : ∀ n, xs n <+: xs (n+1))
    (large : ∀ i, ∃ n, i ≤ (xs n).length) :
    ∃ f, ∀ n, streamPrefix f (xs n).length = xs n := by
  have pick (i) : ∃ n, i < (xs n).length := large (i+1)
  let f := fun i => (xs (pick i).choose)[i]'(pick i).choose_spec
  refine ⟨f,fun n => List.ext_getElem (by simp [streamPrefix]) ?_⟩
  intro i _ h
  simp only [streamPrefix,List.getElem_map,List.getElem_range]
  rcases Nat.le_total (pick i).choose n with le | le
  · exact (chain next le).getElem (pick i).choose_spec
  exact ((chain next le).getElem h).symm

theorem Simulation.infinite (sim : Simulation run a s R) {f} (inf : MSSAInfinite a s f) :
    ∃ obs, MSSARawInfinite run obs ∧ (∀ i j, i ≤ j → obs i <+: obs j) ∧
      ∃ l : Nat → Nat, (∀ i, ∃ n, i ≤ l n) ∧ ∀ n, obs (l n) = (f n).obsTrace := by
  let Node := fun n => {x : Fuel × Nat // R x.1 (f n) x.2}
  obtain ⟨cs,k,start⟩ := sim.start
  have first : R cs (f 0) k := by rw [inf.1]; exact start
  have more (n) (x : Node n) : ∃ y : Node (n+1), x.val.1 <+: y.val.1 ∧
      (x.val.1.length = y.val.1.length → y.val.2 < x.val.2) := by
    obtain ⟨ds,j,r,pre,lt⟩ := sim.step x.property (inf.2 n)
    exact ⟨⟨(ds,j),r⟩,pre,lt⟩
  let nodes : ∀ n, Node n := Nat.rec (motive := Node) ⟨(cs,k),first⟩
    (fun n x => (more n x).choose)
  let xs := fun n => (nodes n).val.1
  let l := fun n => (xs n).length
  have next (n) : xs n <+: xs (n+1) := (more n (nodes n)).choose_spec.1
  have large := cofinal l (fun n => (nodes n).val.2)
    (fun n => (next n).length_le) (fun n => (more n (nodes n)).choose_spec.2)
  obtain ⟨g,eq⟩ := stream xs next large
  let obs := fun i => (run (streamPrefix g i)).ioLog.map ObsEvent.io
  have prev (i n) (le : i ≤ l n) := by
    have h := sim.cut (nodes n).property
    have live : (f n).status = .running := by
      have act := inf.2 n
      unfold MSSAStep stepMSSA at act
      split at act <;> first | assumption | contradiction
    have pre := streamMono g le
    unfold l at pre
    rw [eq] at pre
    exact h.history _ pre (h.live live)
  refine ⟨obs,⟨g,?_⟩,?_,l,large,?_⟩
  · intro i
    obtain ⟨n,le⟩ := large i
    exact ⟨(prev i n le).1,(prev i n le).2.1,rfl⟩
  · intro i j le
    obtain ⟨n,h⟩ := large j
    -- Intermediate cuts must also be ordered within a single block.
    exact ((sim.cut (nodes n).property).ordered _ _ (streamMono g le)
      (by have p := streamMono g h; unfold l at p; rw [eq] at p; exact p)).map _
  · intro n
    unfold obs l
    rw [eq]
    exact congrArg (List.map ObsEvent.io) (sim.cut (nodes n).property).log

theorem Simulation.refines (sim : Simulation run a s R) : MSSARefines run a s := by
  constructor
  · intro t h
    obtain ⟨_,_,r⟩ := sim.reach h
    exact sim.progress r
  · intro t h
    obtain ⟨cs,_,r⟩ := sim.reach h
    have cut := sim.cut r
    exact ⟨cs,cut.good,cut.mmio,cut.log⟩
  · rintro tr out ⟨t,h,rfl,stop⟩
    obtain ⟨cs,_,r⟩ := sim.reach h
    have cut := sim.cut r
    exact ⟨cs,cut.mmio,congrArg (List.map ObsEvent.io) cut.log,cut.done out stop⟩
  · rintro tr ⟨f,inf,N,settled⟩
    obtain ⟨obs,path,mono,l,large,eq⟩ := sim.infinite inf
    refine ⟨obs,path,l N,?_⟩
    intro i le
    have low := mono _ _ le
    rw [eq,settled N (Nat.le_refl _)] at low
    obtain ⟨j,bound⟩ := large i
    have high := mono _ _ bound
    rw [eq] at high
    rcases Nat.le_total N j with h|h
    · rw [settled j h] at high
      exact high.eq_of_length (Nat.le_antisymm high.length_le low.length_le)
    have pre : (f j).obsTrace <+: (f N).obsTrace :=
      chain (xs := fun n => (f n).obsTrace) (fun n => (mssaStep_ioLog_prefix (inf.2 n)).map _) h
    rw [settled N (Nat.le_refl _)] at pre
    exact (high.trans pre).eq_of_length (Nat.le_antisymm (high.trans pre).length_le low.length_le)
  · rintro tr ⟨f,inf,pre,full⟩
    obtain ⟨obs,path,mono,l,large,eq⟩ := sim.infinite inf
    refine ⟨obs,path,?_,?_⟩
    · intro i
      obtain ⟨j,h⟩ := large i
      have high := mono _ _ h
      rw [eq] at high
      exact (pre j).mono high
    intro i
    obtain ⟨j,h⟩ := full i
    exact ⟨l j,by rw [eq]; exact h⟩

end LambekX86Proof.ValMach
