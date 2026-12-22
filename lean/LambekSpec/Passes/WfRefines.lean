import LambekSpec.Passes.Refines
import LambekSpec.ConcProgress

/-! Concurrent refinement with an explicit stack-overflow exception.
The observable outcome conflates explicit traps and stack overflow. Backward
transport of actual overflow events is therefore a separate obligation. -/
namespace LambekSpec.Passes

/-- An admissible prefix ending at a machine stack-overflow event. -/
inductive sourceHitStackOverflow (a : Execution) : ConcState → List SchedChoice → Prop where
  | hit {s c u ev} : AdmissibleChoice a.prog s c → a.step s c = .ok u ev →
      ev.action = .stackOverflow → sourceHitStackOverflow a s [c]
  | more {s c u ev cs} : AdmissibleChoice a.prog s c → a.step s c = .ok u ev →
      sourceHitStackOverflow a u cs → sourceHitStackOverflow a s (c::cs)

variable {a b d : Execution} {s t u : ConcState} {cs : List SchedChoice}

theorem sourceHitStackOverflow.legal (hit : sourceHitStackOverflow a s cs) : a.legal s cs := by
  induction hit with
  | hit ad step _ => exact Execution.cons ad step (Execution.nil _ _)
  | more ad step _ ih => exact Execution.cons ad step ih

def Execution.overflows (a : Execution) (s : ConcState) : Prop :=
  ∃ cs, sourceHitStackOverflow a s cs

/-- The first n choices of a scheduler or observations of a stream. -/
def streamPrefix {α : Type} (f : Nat → α) (n : Nat) := (List.range n).map f

def IsPrefixOfStream (xs : ObsTrace) (f : Nat → ObsEvent) : Prop :=
  ∃ n, xs <+: streamPrefix f n

theorem IsPrefixOfStream.mono {xs ys : ObsTrace} {f : Nat → ObsEvent}
    (h : IsPrefixOfStream ys f) (p : xs <+: ys) : IsPrefixOfStream xs f := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,p.trans hn⟩

/-- All finite observations agree with the stream, and each stream
prefix eventually occurs. The second conjunct excludes silent tails. -/
def InfiniteTrace (xs : Nat → ObsTrace) (f : Nat → ObsEvent) : Prop :=
  (∀ n, IsPrefixOfStream (xs n) f) ∧ ∀ k, ∃ n, streamPrefix f k <+: xs n

namespace Execution

def InfiniteLegal (a : Execution) (s : ConcState) (f : Nat → SchedChoice) : Prop :=
  ∀ n, a.legal s (streamPrefix f n) ∧ (a.run s (streamPrefix f n)).status = .running

def Terminates (a : Execution) (s : ConcState) (tr : ObsTrace) (out : ConcOutcome) : Prop :=
  ∃ cs, a.legal s cs ∧ a.obsTrace s cs = tr ∧ (a.run s cs).outcome = some out

def Diverges (a : Execution) (s : ConcState) (tr : ObsTrace) : Prop :=
  ∃ f, a.InfiniteLegal s f ∧ ∃ N, ∀ n ≥ N, a.obsTrace s (streamPrefix f n) = tr

def Reacts (a : Execution) (s : ConcState) (tr : Nat → ObsEvent) : Prop :=
  ∃ f, a.InfiniteLegal s f ∧ InfiniteTrace (fun n => a.obsTrace s (streamPrefix f n)) tr

def OverflowPrefix (a : Execution) (s : ConcState) (tr : ObsTrace) : Prop :=
  ∃ cs, sourceHitStackOverflow a s cs ∧ a.obsTrace s cs <+: tr

def ScheduleMatch (a b : Execution) (s t : ConcState) (ds : List SchedChoice) : Prop :=
  ∃ cs, a.legal s cs ∧
    ((b.obsTrace t ds = a.obsTrace s cs ∧ (b.run t ds).outcome = (a.run s cs).outcome) ∨
      (sourceHitStackOverflow a s cs ∧ a.obsTrace s cs <+: b.obsTrace t ds))

theorem Path.single {c ev tr} (ad : AdmissibleChoice a.prog s c) (step : a.step s c = .ok u ev)
    (eq : observeAction ev.action = tr) : a.Path s [c] u tr := by
  have p := Path.cons ad step .nil
  rw [List.append_nil,eq] at p
  exact p

theorem Path.empty {tr : ObsTrace} (eq : tr = []) : a.Path s [] s tr := eq.symm ▸ Path.nil

theorem obs_cons {c ev} (act : a.step s c = .ok u ev) (ds) :
    a.obsTrace s (c::ds) = observeAction ev.action ++ a.obsTrace u ds := by
  rw [obsTrace,act]

theorem obs_stopped (ne : s.status ≠ .running) (ds) : a.obsTrace s ds = [] := by
  cases ds with
  | nil => rfl
  | cons c ds =>
    have st : a.step s c = .stuck := by
      unfold step stepConc
      cases h : s.status <;> first | rfl | exact False.elim (ne h)
    rw [obsTrace,st]

theorem Path.prependOverflow {tr tr'} (p : a.Path s cs u tr) (over : a.OverflowPrefix u tr') :
    a.OverflowPrefix s (tr ++ tr') := by
  induction p with
  | nil => exact over
  | cons ad act _ ih =>
    obtain ⟨ds,hit,rest,eq⟩ := ih over
    refine ⟨_,.more ad act hit,rest,?_⟩
    rw [obs_cons act,List.append_assoc,List.append_assoc,eq]

theorem quietHit {c ev} (ad : AdmissibleChoice a.prog s c) (step : a.step s c = .ok u ev)
    (over : ev.action = .stackOverflow) : a.OverflowPrefix s [] :=
  ⟨_,.hit ad step over,by rw [obs_cons step,over]; exact List.prefix_refl _⟩

theorem OverflowPrefix.weaken {xs ys} (o : a.OverflowPrefix s xs) (h : xs <+: ys) :
    a.OverflowPrefix s ys := by
  obtain ⟨_,hit,p⟩ := o
  exact ⟨_,hit,p.trans h⟩

/-- A finite replay either reaches the same observation or explains
the discrepancy by an actual overflow on this very trace. -/
def Replay (a b : Execution) (s t : ConcState) (ds : List SchedChoice) :=
  a.OverflowPrefix s (b.obsTrace t ds) ∨ (¬ sourceHitStackOverflow b t ds ∧
    ∃ cs, a.legal s cs ∧ b.obsTrace t ds = a.obsTrace s cs ∧
      (b.run t ds).outcome = (a.run s cs).outcome)

theorem Replay.stop (eq : t.outcome = s.outcome) (ne : t.status ≠ .running) (ds) :
    a.Replay b s t ds := by
  refine .inr ⟨?_,[],Execution.nil _ _,obs_stopped ne ds,?_⟩
  · intro hit
    cases hit with
    | hit ad | more ad => exact ne ad.1
  cases ds with
  | nil => exact eq
  | cons =>
    unfold Execution.run
    rw [runSteps.eq_2]
    cases h : t.status <;> first | exact eq | exact False.elim (ne h)

theorem Replay.cons {c ev v ds} (ad : AdmissibleChoice b.prog t c) (act : b.step t c = .ok u ev)
    (ne : ev.action ≠ .stackOverflow) (p : a.Path s cs v (observeAction ev.action))
    (tail : a.Replay b v u ds) : a.Replay b s t (c::ds) := by
  rcases tail with over | ⟨good,xs,legal,trace,out⟩
  · left
    rw [obs_cons act]
    exact p.prependOverflow over
  right
  refine ⟨?_,?_⟩
  · intro hit
    cases hit with
    | hit _ step bad => cases act.symm.trans step; exact ne bad
    | more _ step hit => cases act.symm.trans step; exact good hit
  rw [obs_cons act,trace]
  unfold Execution.step at act
  rw [Execution.run,runSteps,ad.1,act]
  generalize observeAction ev.action = tr at p ⊢
  clear ad act ne good
  induction p with
  | nil => exact ⟨_,legal,rfl,out⟩
  | cons ad step _ ih =>
    obtain ⟨ys,ok,h,e⟩ := ih legal trace out
    refine ⟨_,Execution.cons ad step ok,?_,?_⟩
    · rw [obs_cons step,List.append_assoc,h]
    unfold Execution.step at step
    rw [Execution.run,runSteps,ad.1,step]
    exact e

structure PrefixRefines (a b : Execution) (s t : ConcState) : Prop where
  safe : b.Safe t
  overflow : ∀ {ds}, sourceHitStackOverflow b t ds → a.OverflowPrefix s (b.obsTrace t ds)
  schedules : ∀ ds, b.legal t ds → a.ScheduleMatch b s t ds

namespace PrefixRefines

theorem stack (h : a.PrefixRefines b s t) (hit : b.overflows t) : a.overflows s := by
  obtain ⟨_,over⟩ := hit
  obtain ⟨_,src,_⟩ := h.overflow over
  exact ⟨_,src⟩

theorem refl (safe : a.Safe s) : a.PrefixRefines a s s :=
  ⟨safe,fun {ds} hit => ⟨ds,hit,List.prefix_refl _⟩,
   fun ds ad => ⟨ds,ad,.inl ⟨rfl,rfl⟩⟩⟩

theorem prefixOverflow (h : a.PrefixRefines b s t) {tr} (over : b.OverflowPrefix t tr) :
    a.OverflowPrefix s tr := by
  obtain ⟨_,hit,pre⟩ := over
  obtain ⟨_,src,p⟩ := h.overflow hit
  exact ⟨_,src,p.trans pre⟩

theorem trans (h : a.PrefixRefines b s t) (k : b.PrefixRefines d t u) : a.PrefixRefines d s u := by
  refine ⟨k.safe,fun hit => h.prefixOverflow (k.overflow hit),?_⟩
  · intro ds legal
    obtain ⟨_,mid,⟨trace,eq⟩ | over⟩ := k.schedules ds legal
    · obtain ⟨_,src,⟨p,agree⟩ | ⟨hit,pre⟩⟩ := h.schedules _ mid
      · exact ⟨_,src,.inl ⟨trace.trans p,eq.trans agree⟩⟩
      exact ⟨_,src,.inr ⟨hit,trace.symm ▸ pre⟩⟩
    obtain ⟨_,src,pre⟩ := h.prefixOverflow ⟨_,over⟩
    exact ⟨_,src.legal,.inr ⟨src,pre⟩⟩

theorem ofReplay (safe : b.Safe t) (run : ∀ ds, b.legal t ds → a.Replay b s t ds) :
    a.PrefixRefines b s t := by
  refine ⟨safe,fun hit => (run _ hit.legal).resolve_right (fun k => k.1 hit),?_⟩
  intro ds ad
  rcases run ds ad with ⟨_,over,p⟩ | ⟨_,_,src,eq⟩
  · exact ⟨_,over.legal,.inr ⟨over,p⟩⟩
  exact ⟨_,src,.inl eq⟩

end PrefixRefines

/-- Overflow reflection must itself be anchored. An explicit trap
has the same outcome, so outcome agreement alone cannot supply it. -/
structure Refines (a b : Execution) (s t : ConcState) : Prop extends PrefixRefines a b s t where
  diverges : ∀ tr, b.Diverges t tr → a.Diverges s tr ∨ a.OverflowPrefix s tr
  reacts : ∀ tr, b.Reacts t tr → a.Reacts s tr ∨
    ∃ cs, sourceHitStackOverflow a s cs ∧ IsPrefixOfStream (a.obsTrace s cs) tr

namespace Refines

theorem stack (h : a.Refines b s t) (hit : b.overflows t) : a.overflows s :=
  h.toPrefixRefines.stack hit

theorem refl (safe : a.Safe s) : a.Refines a s s :=
  ⟨.refl safe,fun _ => .inl,fun _ => .inl⟩

theorem trans (h : a.Refines b s t) (k : b.Refines d t u) : a.Refines d s u := by
  refine ⟨h.toPrefixRefines.trans k.toPrefixRefines,?_,?_⟩
  · intro tr div
    exact (k.diverges tr div).elim (h.diverges tr) (fun over => .inr (h.prefixOverflow over))
  intro tr react
  rcases k.reacts tr react with mid | ⟨_,hit,pre⟩
  · exact h.reacts tr mid
  obtain ⟨_,src,p⟩ := h.overflow hit
  exact .inr ⟨_,src,pre.mono p⟩

theorem terminates (h : a.Refines b s t) {tr out} (term : b.Terminates t tr out) :
    a.Terminates s tr out ∨ a.OverflowPrefix s tr := by
  obtain ⟨ds,legal,rfl,stop⟩ := term
  obtain ⟨_,src,⟨trace,eq⟩ | over⟩ := h.schedules ds legal
  · exact .inl ⟨_,src,trace.symm,eq.symm.trans stop⟩
  exact .inr ⟨_,over⟩

end Refines

theorem prefixNext {α : Type} (f : Nat → α) (n) :
    streamPrefix f (n+1) = streamPrefix f n ++ [f n] := by
  simp only [streamPrefix,List.range_succ,List.map_append,List.map_cons,List.map_nil]

theorem chain {α : Type} {xs : Nat → List α} (next : ∀ i, xs i <+: xs (i+1))
    {i j : Nat} (le : i ≤ j) : xs i <+: xs j := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (next _)

theorem streamMono {α : Type} (f : Nat → α) {i j} (le : i ≤ j) :
    streamPrefix f i <+: streamPrefix f j :=
  chain (fun n => by rw [prefixNext]; exact List.prefix_append ..) le

theorem obsMono {xs ys} (p : xs <+: ys) : a.obsTrace s xs <+: a.obsTrace s ys := by
  obtain ⟨ds,rfl⟩ := p
  induction xs generalizing s with
  | nil => exact List.nil_prefix
  | cons c xs ih =>
    rw [List.cons_append,obsTrace,obsTrace]
    cases a.step s c with
    | stuck => exact List.prefix_refl _
    | ok u ev =>
      obtain ⟨zs,eq⟩ := ih (s := u)
      exact ⟨zs,by dsimp only; rw [List.append_assoc,eq]⟩

theorem Path.runningPrefix {xs u tr} (p : a.Path s cs u tr) (live : u.status = .running)
    (pre : xs <+: cs) : a.legal s xs ∧ (a.run s xs).status = .running := by
  obtain ⟨ys,rfl⟩ := pre
  induction xs generalizing s tr with
  | nil =>
    refine ⟨Execution.nil _ _,?_⟩
    cases p with
    | nil => exact live
    | cons ad => exact ad.1
  | cons c xs ih =>
    rw [List.cons_append] at p
    cases p with
    | cons ad act tail =>
      obtain ⟨legal,run⟩ := ih tail
      refine ⟨Execution.cons ad act legal,?_⟩
      unfold Execution.step at act
      rw [Execution.run,runSteps,ad.1,act]
      exact run

theorem Path.snoc {c ev tr v} (p : a.Path s cs u tr)
    (ad : AdmissibleChoice a.prog u c) (step : a.step u c = .ok v ev) :
    a.Path s (cs ++ [c]) v (tr ++ observeAction ev.action) :=
  p.append (Path.single ad step rfl)

theorem InfiniteLegal.next {f} (h : b.InfiniteLegal t f) (safe : b.Safe t) (n) :
    let ds := streamPrefix f n
    let es := streamPrefix f (n+1)
    AdmissibleChoice b.prog (b.run t ds) (f n) ∧
    ∃ ev, b.step (b.run t ds) (f n) = .ok (b.run t es) ev ∧
      b.obsTrace t es = b.obsTrace t ds ++ observeAction ev.action := by
  have full (m) : b.Path t (streamPrefix f m) (b.run t (streamPrefix f m))
      (b.obsTrace t (streamPrefix f m)) ∧ b.Safe (b.run t (streamPrefix f m)) := by
    induction m with
    | zero => exact ⟨.nil,safe⟩
    | succ m ih =>
      have ad := (h (m+1)).1 _ (f m) [] (prefixNext f m) (h m).2
      obtain ⟨v,ev,step,sf⟩ := ih.2.next ad
      have p := ih.1.snoc ad step
      rw [prefixNext,p.run,p.trace]
      exact ⟨p,sf⟩
  have ad := (h (n+1)).1 _ (f n) [] (prefixNext f n) (h n).2
  obtain ⟨v,ev,step,_⟩ := (full n).2.next ad
  have p := (full n).1.snoc ad step
  dsimp only
  rw [prefixNext,p.run,p.trace]
  exact ⟨ad,_,step,rfl⟩

/-- A rank can reset only after a nonempty source path. -/
def Productive (a b : Execution) (R : ConcState → ConcState → Nat → Prop) : Prop :=
  ∀ {s t k c u ev}, R s t k → AdmissibleChoice b.prog t c → b.step t c = .ok u ev →
    u.status = .running → a.OverflowPrefix s [] ∨
    ∃ cs v j, a.Path s cs v (observeAction ev.action) ∧ v.status = .running ∧
      R v u j ∧ (cs = [] → j < k)

def Tracks (a b : Execution) (s t : ConcState) (f g : Nat → SchedChoice) :=
  ∃ l : Nat → Nat, (∀ n, l n ≤ l (n+1)) ∧ (∀ k, ∃ n, k ≤ l n) ∧
    ∀ n, a.obsTrace s (streamPrefix g (l n)) = b.obsTrace t (streamPrefix f n)

private theorem unbounded (l k : Nat → Nat) (next : ∀ n, l n ≤ l (n+1))
    (dec : ∀ n, l n = l (n+1) → k (n+1) < k n) : ∀ i, ∃ n, i ≤ l n := by
  intro i
  induction i with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,h⟩ := ih
    suffices ∀ m n, k n ≤ m → i ≤ l n → ∃ j, i+1 ≤ l j from this _ n (Nat.le_refl _) h
    intro m
    induction m with
    | zero =>
      intro j bound le
      have lt : l j < l (j+1) := Nat.lt_of_le_of_ne (next j) (fun eq => by
        have := dec j eq
        omega)
      exact ⟨j+1,Nat.lt_of_le_of_lt le lt⟩
    | succ m ih =>
      intro j bound le
      rcases Nat.eq_or_lt_of_le (next j) with eq | lt
      · exact ih (j+1) (by have := dec j eq; omega) (Nat.le_trans le (next j))
      exact ⟨j+1,Nat.lt_of_le_of_lt le lt⟩

private theorem unionChain (xs : Nat → List SchedChoice) (next : ∀ i, xs i <+: xs (i+1))
    (cofinal : ∀ k, ∃ n, k ≤ (xs n).length) :
    ∃ g, ∀ n, streamPrefix g (xs n).length = xs n := by
  have pick (i) : ∃ n, i < (xs n).length := cofinal (i+1)
  let g := fun i => (xs (pick i).choose)[i]'(pick i).choose_spec
  refine ⟨g,fun n => List.ext_getElem (by simp [streamPrefix]) ?_⟩
  intro i a b
  simp only [streamPrefix,List.getElem_map,List.getElem_range]
  rcases Nat.le_total (pick i).choose n with le | le
  · exact (chain next le).getElem (pick i).choose_spec
  exact ((chain next le).getElem b).symm

theorem Productive.simulate {R k f} (step : a.Productive b R) (start : R s t k)
    (live : s.status = .running) (safe : b.Safe t) (legal : b.InfiniteLegal t f) :
    (∃ n, a.OverflowPrefix s (b.obsTrace t (streamPrefix f n))) ∨
    ∃ g, a.InfiniteLegal s g ∧ a.Tracks b s t f g := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  let Node := fun n => {x : List SchedChoice × ConcState × Nat //
    a.Path s x.1 x.2.1 (b.obsTrace t (streamPrefix f n)) ∧ x.2.1.status = .running ∧
    R x.2.1 (b.run t (streamPrefix f n)) x.2.2}
  have more (n) (x : Node n) : ∃ y : Node (n+1), x.val.1 <+: y.val.1 ∧
      (x.val.1.length = y.val.1.length → y.val.2.2 < x.val.2.2) := by
    obtain ⟨ad,ev,act,eq⟩ := legal.next safe n
    rcases step x.property.2.2 ad act (legal (n+1)).2 with over | ⟨cs,v,j,p,run,rel,lt⟩
    · have h := x.property.1.prependOverflow over
      rw [List.append_nil] at h
      exact False.elim (no ⟨n,h⟩)
    refine ⟨⟨(x.val.1 ++ cs,v,j),eq.symm ▸ x.property.1.append p,run,rel⟩,
      List.prefix_append ..,?_⟩
    intro len
    apply lt
    simp only [List.length_append] at len
    exact List.length_eq_zero_iff.mp (by omega)
  let nodes : ∀ n, Node n := Nat.rec (motive := Node) ⟨([],s,k),.nil,live,start⟩
    (fun n x => (more n x).choose)
  let xs := fun n => (nodes n).val.1
  have next (i) : xs i <+: xs (i+1) := (more i (nodes i)).choose_spec.1
  have cofinal := unbounded (fun i => (xs i).length) (fun i => (nodes i).val.2.2)
    (fun i => (next i).length_le) (fun i => (more i (nodes i)).choose_spec.2)
  obtain ⟨g,eq⟩ := unionChain xs next cofinal
  refine ⟨g,?_,fun i => (xs i).length,fun i => (next i).length_le,cofinal,?_⟩
  · intro i
    obtain ⟨j,le⟩ := cofinal i
    have pre := streamMono g le
    rw [eq] at pre
    exact (nodes j).property.1.runningPrefix (nodes j).property.2.1 pre
  intro n
  rw [eq]
  exact (nodes n).property.1.trace

theorem PrefixRefines.productive (h : a.PrefixRefines b s t) {R k}
    (step : a.Productive b R) (start : R s t k) (live : s.status = .running) :
    a.Refines b s t := by
  refine ⟨h,?_,?_⟩
  · rintro tr ⟨f,legal,N,settled⟩
    rcases step.simulate start live h.safe legal with ⟨n,over⟩ | ⟨g,ok,l,next,cofinal,eq⟩
    · right
      apply over.weaken
      rw [← settled (n+N) (by omega)]
      exact obsMono (streamMono _ (by omega))
    left
    refine ⟨g,ok,l N,?_⟩
    intro i le
    obtain ⟨j,bound⟩ := cofinal i
    have low := obsMono (a := a) (s := s) (streamMono g le)
    rw [eq,settled N (Nat.le_refl _)] at low
    have incr (m) : l j ≤ l (j+m) := by
      induction m with
      | zero => exact Nat.le_refl _
      | succ m ih => exact Nat.le_trans ih (next _)
    have mono := incr N
    have high := obsMono (a := a) (s := s) (streamMono g (Nat.le_trans bound mono))
    rw [eq,settled (j+N) (by omega)] at high
    exact high.eq_of_length (Nat.le_antisymm high.length_le low.length_le)
  rintro tr ⟨f,legal,pre,cofinal⟩
  rcases step.simulate start live h.safe legal with ⟨n,_,hit,p⟩ | ⟨g,ok,l,_,large,eq⟩
  · exact .inr ⟨_,hit,(pre n).mono p⟩
  left
  refine ⟨g,ok,?_,?_⟩
  · intro i
    obtain ⟨j,bound⟩ := large i
    have high := obsMono (a := a) (s := s) (streamMono g bound)
    rw [eq] at high
    exact (pre j).mono high
  intro i
  obtain ⟨n,p⟩ := cofinal i
  exact ⟨l n,by dsimp only; rw [eq]; exact p⟩

/-- Unboundedly many finite indices suffice. Each step offers at most
K+1 source chunks, since all its choices repeat the chosen thread and
timestamps. Select a chunk retaining unboundedly many indices. -/
def Often (P : Nat → Prop) := ∀ n, ∃ m, n ≤ m ∧ P m

theorem Often.select {P : Nat → Nat → Prop} {K : Nat}
    (h : Often fun m => ∃ j, j ≤ K ∧ P m j) : ∃ j, Often fun m => P m j := by
  induction K with
  | zero =>
    refine ⟨0,fun n => ?_⟩
    obtain ⟨m,le,j,b,p⟩ := h n
    cases Nat.eq_zero_of_le_zero b
    exact ⟨m,le,p⟩
  | succ k ih =>
    by_cases large : Often fun m => P m (k+1)
    · exact ⟨_,large⟩
    unfold Often at large
    obtain ⟨n,no⟩ := Classical.not_forall.mp large
    apply ih
    intro i
    obtain ⟨m,le,j,b,p⟩ := h (i+n)
    have ne : j ≠ k+1 := fun eq => no ⟨m,by omega,eq ▸ p⟩
    exact ⟨m,by omega,j,by omega,p⟩

abbrev Debt := Nat → Nat

def charge (d : Debt) (c : SchedChoice) (j : Nat) : Debt :=
  if j = 0 then fun i => if i = c.tid then d i + 1 else d i else fun _ => 0

def remaining (K : Nat) (s : ConcState) (d : Debt) :=
  (s.threads.entries.map fun x => K - d x.1).sum

theorem decreases {K d c x} (get : s.threads.find? c.tid = some x) (budget : d c.tid < K) :
    remaining K s (charge d c 0) < remaining K s d := by
  have mem := (SortedMap.find?_eq_some_iff_mem s.threads c.tid x).mp get
  unfold remaining
  generalize s.threads.entries = xs at mem ⊢
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,charge,ite_true]
    by_cases eq : x.1 = c.tid
    · have le : (xs.map (fun x => K - (if x.1 = c.tid then d x.1 + 1 else d x.1))).sum ≤
          (xs.map fun x => K - d x.1).sum := by
        clear mem ih
        induction xs with
        | nil => exact Nat.le_refl _
        | cons x xs ih =>
          simp only [List.map_cons,List.sum_cons]
          split <;> omega
      rw [eq,ite_eq_left rfl]
      omega
    rw [ite_eq_right eq]
    apply Nat.add_lt_add_left
    apply ih
    cases mem with
    | head => exact False.elim (eq rfl)
    | tail _ m => exact m

def Indexed (a b : Execution) (K : Nat) (R : Nat → ConcState → ConcState → Debt → Prop) :=
  ∀ {n s t d c u ev}, R (n+1) s t d → AdmissibleChoice b.prog t c → b.step t c = .ok u ev →
    u.status = .running → a.OverflowPrefix s [] ∨
    ∃ j v, j ≤ K ∧ a.Path s (List.replicate j c) v (observeAction ev.action) ∧ v.status = .running ∧
      R n v u (charge d c j) ∧ (j = 0 → remaining K v (charge d c j) < remaining K s d)

theorem PrefixRefines.limit {R K} (h : a.PrefixRefines b s t)
    (step : a.Indexed b K R) (start : ∀ n, R n s t (fun _ => 0)) (live : s.status = .running) :
    a.Refines b s t := by
  let Q : ConcState → ConcState → Nat → Prop := fun s t k =>
    ∃ d, k = remaining K s d ∧ Often (fun n => R n s t d)
  apply h.productive (R := Q) _ ⟨_,rfl,fun n => ⟨n,Nat.le_refl _,start n⟩⟩ live
  rintro s t k c u ev ⟨d,rfl,often⟩ ad act run
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  let P := fun n j => ∃ v, a.Path s (List.replicate j c) v (observeAction ev.action) ∧
    v.status = .running ∧ R n v u (charge d c j) ∧
    (j = 0 → remaining K v (charge d c j) < remaining K s d)
  have many : Often fun n => ∃ j, j ≤ K ∧ P n j := by
    intro n
    obtain ⟨m,le,rel⟩ := often (n+1)
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨j,v,bound,p⟩ := (step rel ad act run).resolve_left no
      exact ⟨m,by omega,j,bound,v,p⟩
  obtain ⟨j,often⟩ := Often.select many
  obtain ⟨_,_,v,path,ok,_,lt⟩ := often 0
  refine ⟨_,_,_,path,ok,⟨charge d c j,rfl,?_⟩,fun eq => lt (by simpa using eq)⟩
  intro n
  obtain ⟨m,le,w,p,_,rel,_⟩ := often n
  cases path.run.symm.trans p.run
  exact ⟨m,le,rel⟩

end Execution

/-- Preserve the external interface, the types of code pointers, and the
value registers used to initialize the entry thread. -/
structure EntryInterface (p q : Prog) : Prop where
  width : q.wordWidth = p.wordWidth
  main : q.main = p.main
  entry : ∀ f, p.lookupFunc? p.main = some f →
    ∃ g, q.lookupFunc? q.main = some g ∧ Program.Same f g
  externs : q.externs = p.externs
  foreign : q.hasExtern = p.hasExtern
  statics : q.statics = p.statics
  ids : ∀ g ∈ q.funcs, ∃ f ∈ p.funcs, g.id = f.id
  schema : q.schema = p.schema
  packs : q.packs = p.packs
  sigs : q.sigs = p.sigs
  funcs : ∀ id f, p.lookupFunc? id = some f → ∃ g, q.lookupFunc? id = some g ∧ Program.Same f g
  entryParams : ∀ f g, p.lookupFunc? p.main = some f → q.lookupFunc? q.main = some g →
    g.paramVals = f.paramVals

variable {p q r : Prog} {types types' : ProgTypes}

theorem EntryInterface.refl : EntryInterface p p :=
  ⟨rfl,rfl,fun _ h => ⟨_,h,rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ m => ⟨_,m,rfl⟩,
    rfl,rfl,rfl,fun _ _ h => ⟨_,h,rfl,rfl,rfl⟩,
    fun _ _ x y => congrArg Func.paramVals (Option.some.inj (y.symm.trans x))⟩

private theorem initHeap {args code start caps}
    (x : initConcState p args code start caps = some s) :
    RawHeap.initStaticHeap p code start = some s.heap.raw := by
  iterate 2 obtain ⟨_,_,x⟩ := option_bind_some x
  obtain ⟨_,heap,x⟩ := option_bind_some x
  obtain ⟨_,_,x⟩ := option_bind_some x
  cases x
  exact ViewHeap.projectRawHeap_initStatic heap

theorem EntryInterface.heap (h : EntryInterface p q) {args code start caps}
    (x : initConcState p args code start caps = some s)
    (y : initConcState q args code start caps = some t) : t.heap.raw = s.heap.raw := by
  have same : RawHeap.initStaticHeap q code start = RawHeap.initStaticHeap p code start := by
    unfold RawHeap.initStaticHeap RawHeap.staticsOk
    rw [h.statics,h.width]
  exact Option.some.inj ((initHeap y).symm.trans (same.trans (initHeap x)))

theorem EntryInterface.code (h : EntryInterface p q) {code} (ok : CodeAddrsOk p code) :
    CodeAddrsOk q code := by
  refine ⟨ok.keys,ok.values,by rw [h.width]; exact ok.bounds,?_⟩
  intro g mem
  obtain ⟨f,m,eq⟩ := h.ids g mem
  rw [eq]; exact ok.covers f m

theorem EntryInterface.trans (h : EntryInterface p q) (k : EntryInterface q r) :
    EntryInterface p r := by
  refine ⟨k.width.trans h.width,k.main.trans h.main,?_,k.externs.trans h.externs,k.foreign.trans h.foreign,
    k.statics.trans h.statics,?_,k.schema.trans h.schema,k.packs.trans h.packs,
    k.sigs.trans h.sigs,?_,?_⟩
  · intro f get
    obtain ⟨_,mid,x⟩ := h.entry f get
    obtain ⟨_,last,y⟩ := k.entry _ mid
    exact ⟨_,last,y.id.trans x.id,y.cc.trans x.cc,y.sig.trans x.sig⟩
  · intro g m
    obtain ⟨_,mid,x⟩ := k.ids g m
    obtain ⟨_,mem,y⟩ := h.ids _ mid
    exact ⟨_,mem,x.trans y⟩
  · intro id f get
    obtain ⟨_,mid,x⟩ := h.funcs id f get
    obtain ⟨_,last,y⟩ := k.funcs id _ mid
    exact ⟨_,last,y.id.trans x.id,y.cc.trans x.cc,y.sig.trans x.sig⟩
  · intro f g get hit
    obtain ⟨_,mid,_⟩ := h.entry f get
    exact (k.entryParams _ g mid hit).trans (h.entryParams f _ get mid)

theorem EntryInterface.initEntry (h : EntryInterface p q) {f args raw log i w0 w}
    (main : p.lookupFunc? p.main = some f) (entry : InitEntryOk p f args raw log i w0 w) :
    ∃ g, q.lookupFunc? q.main = some g ∧ InitEntryOk q g args raw log i w0 w := by
  obtain ⟨g,hit,same⟩ := h.entry f main
  refine ⟨g,hit,entry.mapProg h.width h.schema h.packs h.sigs ?_ h.statics
    (h.entryParams f g main hit) same.sig⟩
  intro id fn get
  obtain ⟨gn,found,rel⟩ := h.funcs id fn get
  exact ⟨gn,found,rel.id,rel.cc,rel.sig⟩

/-- Frame preservation for a single byte across an external oracle call:
block liveness/base/size, view-indexed reads, slice initialization stamp, and
slot-origin provenance all stay unchanged. -/
def HeapPreservesByte (l off : Nat) (h h' : ViewHeap) : Prop :=
  ((h'.raw.getBlock l).map fun b => (b.alive, b.baseAddr, b.size, b.bytes.length, b.isStatic)) =
    ((h.raw.getBlock l).map fun b => (b.alive, b.baseAddr, b.size, b.bytes.length, b.isStatic)) ∧
  (∀ v, h'.readByteAtView v l off = h.readByteAtView v l off) ∧
  h'.sliceInit.find? (l, off) = h.sliceInit.find? (l, off) ∧
  h'.phases.active.find? (l, off) = h.phases.active.find? (l, off) ∧
  (∀ ww base i, slotByteOff ww base i = off →
    h'.fieldOrigins.lookupSlot ww l base i = h.fieldOrigins.lookupSlot ww l base i)

theorem HeapPreservesByte.gather {l off : Nat} {h h' : ViewHeap} (v : View) :
    ∀ n, (∀ i, i < n → HeapPreservesByte l (off + i) h h') →
      h'.gather v l off n = h.gather v l off n
  | 0, _ => rfl
  | n + 1, all => by
    unfold ViewHeap.gather
    have head := (all 0 (Nat.zero_lt_succ n)).2.1 v
    rw [Nat.add_zero] at head
    rw [head]
    have tail := HeapPreservesByte.gather (off := off + 1) v n (fun i hi => by
      have h' := all (i + 1) (Nat.succ_lt_succ hi)
      rw [show off + (i + 1) = off + 1 + i by rw [Nat.add_assoc, Nat.add_comm 1 i]] at h'
      exact h')
    rw [tail]

theorem HeapPreservesByte.readBytesAtView {l off n : Nat} {h h' : ViewHeap}
    (all : ∀ i, i < n → HeapPreservesByte l (off + i) h h') (pos : 0 < n) (v : View) :
    h'.readBytesAtView v l off n = h.readBytesAtView v l off n := by
  unfold ViewHeap.readBytesAtView
  have blk := (all 0 pos).1
  cases gb : h.raw.getBlock l with
  | none =>
    cases gb' : h'.raw.getBlock l with
    | none => rfl
    | some b' => rw [gb, gb'] at blk; cases blk
  | some b =>
    cases gb' : h'.raw.getBlock l with
    | none => rw [gb, gb'] at blk; cases blk
    | some b' =>
      rw [gb, gb'] at blk
      dsimp only [Option.map_some] at blk
      have eq := Option.some.inj blk
      have ha : b'.alive = b.alive := congrArg Prod.fst eq
      have hs : b'.size = b.size := congrArg (fun x => x.2.2.1) eq
      have hl : b'.bytes.length = b.bytes.length := congrArg (fun x => x.2.2.2.1) eq
      dsimp only
      rw [ha, hs, hl, HeapPreservesByte.gather v n all]

/-- Monotonic extension of a nominal/position/share instantiation across a step
that only allocates fresh binders (such as an external call). -/
def InstExtends (i j : Inst) : Prop :=
  (∀ s n v, i.evalNom s n = some v → j.evalNom s n = some v) ∧
  (∀ x v, i.pos.find? x = some v → j.pos.find? x = some v) ∧
  (∀ x v, i.shares.find? x = some v → j.shares.find? x = some v)

/-- A key is permanently protected from mutation/destruction if its global
permission is already `.imm`/`.empty`, or it resides inside a live pool whose
own `.poolCap` key is permanently protected (covering `.imm` cells, live `.ro`
pools, and arbitrarily nested `PoolDominates`-frozen pools in one closure
under `GhostStep.perm.immOrEmptyStay` and `GhostStep.perm.poolFlow`). -/
inductive PoolProtected (pools : PoolTable) (global : WorldPerm) : Key → Prop where
  | immOrEmpty {k} :
      (global.lookup k = .imm ∨ global.lookup k = .empty) →
      PoolProtected pools global k
  | inPool {k pid pe w} :
      pools.find? pid = some pe → pe.alive = true → w ∈ pe.worlds →
      w.lookup k ≠ .empty → (∀ l off d m, k = .slot l off → w.lookup k ≠ .atomic d m) →
      PoolProtected pools global (.poolCap pid) →
      PoolProtected pools global k

namespace PoolProtected

private theorem op_not_share_one {x y z : Perm} (op : PCM.op x y = some z)
    (hx : x = .share .one) : y = .empty := by
  subst hx
  cases y with
  | empty => rfl
  | share d =>
    change (PosDyadic.one.add? d).map Perm.share = some z at op
    rw [PosDyadic.one_exclusive d] at op; cases op
  | imm => cases op
  | uninit => cases op
  | atomic _ _ => cases op

private theorem op_not_uninit {x y z : Perm} (op : PCM.op x y = some z)
    (hx : x = .uninit) : y = .empty := by
  subst hx
  cases y with
  | empty => rfl
  | share _ => cases op
  | imm => cases op
  | uninit => cases op
  | atomic _ _ => cases op

private theorem op_eq_empty {x y : Perm} (op : PCM.op x y = some .empty) :
    x = .empty ∧ y = .empty := by
  cases x with
  | empty => cases y <;> first | exact ⟨rfl, rfl⟩ | cases op
  | share d => obtain ⟨_, h⟩ := perm_op_share_left op; cases h
  | imm =>
    cases y with
    | empty | imm => cases op
    | share _ | uninit | atomic _ _ => cases op
  | uninit => cases y <;> cases op
  | atomic d m => obtain ⟨_, h⟩ := perm_op_atomic_left op; cases h

theorem no_thread_share_one {p types s env g tid a k}
    (valid : ConcGhost.Valid p types s env g) (atTid : g.threads.find? tid = some a)
    (prot : PoolProtected g.pools g.globalWorld k) :
    a.threadWorld.lookup k ≠ .share .one := by
  intro eq
  obtain ⟨others, rest, _, thJoin, total⟩ := ConcStateWf.thread_disjoint_world valid atTid
  have atK := SortedFinMap.op_lookup total k
  have he := op_not_share_one atK eq
  cases prot with
  | immOrEmpty h =>
    rw [eq, he] at atK
    have eqG := Option.some.inj atK
    rcases h with h | h <;> rw [h] at eqG <;> cases eqG
  | @inPool _ pid pe w find _ mem ne _ _ =>
    obtain ⟨pOthers, _, joinP, _, _⟩ := ConcStateWf.pool_disjoint_world valid find mem
    have atPool := SortedFinMap.op_lookup joinP k
    have atRest := SortedFinMap.op_lookup thJoin k
    rw [he] at atRest
    have poolEmp := (op_eq_empty atRest).2
    rw [poolEmp] at atPool
    exact ne (op_eq_empty atPool).1

theorem no_thread_uninit {p types s env g tid a k}
    (valid : ConcGhost.Valid p types s env g) (atTid : g.threads.find? tid = some a)
    (prot : PoolProtected g.pools g.globalWorld k) :
    a.threadWorld.lookup k ≠ .uninit := by
  intro eq
  obtain ⟨others, rest, _, thJoin, total⟩ := ConcStateWf.thread_disjoint_world valid atTid
  have atK := SortedFinMap.op_lookup total k
  have he := op_not_uninit atK eq
  cases prot with
  | immOrEmpty h =>
    rw [eq, he] at atK
    have eqG := Option.some.inj atK
    rcases h with h | h <;> rw [h] at eqG <;> cases eqG
  | @inPool _ pid pe w find _ mem ne _ _ =>
    obtain ⟨pOthers, _, joinP, _, _⟩ := ConcStateWf.pool_disjoint_world valid find mem
    have atPool := SortedFinMap.op_lookup joinP k
    have atRest := SortedFinMap.op_lookup thJoin k
    rw [he] at atRest
    have poolEmp := (op_eq_empty atRest).2
    rw [poolEmp] at atPool
    exact ne (op_eq_empty atPool).1

theorem no_global_atomic_slot {p types s env g l off}
    (valid : ConcGhost.Valid p types s env g)
    (prot : PoolProtected g.pools g.globalWorld (.slot l off)) :
    ∀ d m, g.globalWorld.lookup (.slot l off) ≠ .atomic d m := by
  intro d m eq
  cases prot with
  | immOrEmpty h => rcases h with h | h <;> rw [eq] at h <;> cases h
  | @inPool _ pid pe w find _ mem ne nonAt _ =>
    obtain ⟨_, rest, _, _, total⟩ := ConcStateWf.pool_disjoint_world valid find mem
    have atK := SortedFinMap.op_lookup total (.slot l off)
    rw [eq] at atK
    cases hw : w.lookup (.slot l off) with
    | empty => exact ne hw
    | atomic d' m' => exact nonAt l off d' m' rfl hw
    | imm => rw [hw] at atK; cases hr : rest.lookup (.slot l off) <;> rw [hr] at atK <;> cases atK
    | uninit => rw [hw] at atK; cases hr : rest.lookup (.slot l off) <;> rw [hr] at atK <;> cases atK
    | share d' =>
      rw [hw] at atK
      obtain ⟨_, hsh⟩ := perm_op_share_left atK
      cases hsh

theorem no_thread_atomic_slot {p types s env g tid a l off}
    (valid : ConcGhost.Valid p types s env g) (atTid : g.threads.find? tid = some a)
    (prot : PoolProtected g.pools g.globalWorld (.slot l off)) :
    ∀ d m, a.threadWorld.lookup (.slot l off) ≠ .atomic d m := by
  intro d m eq
  obtain ⟨_, _, _, _, total⟩ := ConcStateWf.thread_disjoint_world valid atTid
  have atK := SortedFinMap.op_lookup total (.slot l off)
  rw [eq] at atK
  obtain ⟨d', hglob⟩ := perm_op_atomic_left atK
  exact no_global_atomic_slot valid prot d' m hglob

theorem no_pool_atomic_slot {p types s env g pid pe w l off}
    (valid : ConcGhost.Valid p types s env g)
    (atPool : g.pools.find? pid = some pe) (mem : w ∈ pe.worlds)
    (prot : PoolProtected g.pools g.globalWorld (.slot l off)) :
    ∀ d m, w.lookup (.slot l off) ≠ .atomic d m := by
  intro d m eq
  obtain ⟨_, _, _, _, total⟩ := ConcStateWf.pool_disjoint_world valid atPool mem
  have atK := SortedFinMap.op_lookup total (.slot l off)
  rw [eq] at atK
  obtain ⟨d', hglob⟩ := perm_op_atomic_left atK
  exact no_global_atomic_slot valid prot d' m hglob

theorem of_ghostStep {p types s env g c s' g' ev k}
    (valid : ConcGhost.Valid p types s env g)
    (step : GhostStep p types s env g c s' g' ev)
    (run' : s'.status = .running)
    (dom : match k with
      | .slot l _ => l < s.heap.raw.nextLoc
      | .poolCap pid => pid > 0 ∧ ∃ pe, g.pools.find? pid = some pe
      | _ => False)
    (prot : PoolProtected g.pools g.globalWorld k) :
    PoolProtected g'.pools g'.globalWorld k := by
  induction prot with
  | @immOrEmpty k h =>
    cases k with
    | slot l off =>
      exact .immOrEmpty (step.perm.immOrEmptyStay (.slot l off) dom h)
    | poolCap pid =>
      exact .immOrEmpty (step.perm.immOrEmptyStay (.poolCap pid) dom.2 h)
    | _ => exact False.elim dom
  | @inPool k pid pe w find alive mem ne nonAt parent ih =>
    have pidPos : pid > 0 := by
      cases pid with
      | zero =>
        have st := valid.heap _ (packLogExt_refl _) valid.history
        rw [st.loans.static] at find; cases find
      | succ _ => exact Nat.zero_lt_succ _
    have tracked : TrackedKey s.heap.raw.nextLoc k := by
      cases k with
      | slot _ _ => exact dom
      | poolCap _ => exact dom.1
      | _ => exact False.elim dom
    have parent' := ih ⟨pidPos, pe, find⟩
    rcases step.perm.poolFlow pid pe w k find alive mem tracked ne run' with
      ⟨pe', find', alive', w', mem', ne'⟩ | ⟨a, _, atA, shareOne, _⟩
    · refine .inPool find' alive' mem' ne' ?_ parent'
      intro l off d m hk eq
      subst hk
      have orig := step.perm.poolCausalOrigin pid pe' w' (.slot l off) run' find' mem'
        (by rw [eq]; exact tracked)
      rcases orig with ⟨pe0, w0, find0, mem0, at0⟩ | ⟨a, atA, at0, _⟩
      · cases hw0 : w0.lookup (.slot l off) <;> rw [hw0] at at0 <;> try cases at0
        exact no_pool_atomic_slot valid find0 mem0 (.inPool find alive mem ne nonAt parent) _ _ hw0
      · cases ha0 : a.threadWorld.lookup (.slot l off) <;> rw [ha0] at at0 <;> try cases at0
        exact no_thread_atomic_slot valid atA (.inPool find alive mem ne nonAt parent) _ _ ha0
    · exact False.elim (no_thread_share_one valid atA parent shareOne)

theorem of_ghostStep_slot {p types s env g c s' g' ev l off}
    (valid : ConcGhost.Valid p types s env g)
    (step : GhostStep p types s env g c s' g' ev)
    (run' : s'.status = .running)
    (lt : l < s.heap.raw.nextLoc)
    (prot : PoolProtected g.pools g.globalWorld (.slot l off)) :
    PoolProtected g'.pools g'.globalWorld (.slot l off) :=
  of_ghostStep valid step run' lt prot

end PoolProtected

/-- Separation-logic frame rule for external calls: an extern oracle never
fabricates ghost `sliceInit`/`fieldOrigins` entries, never mutates or revives
write permissions on permanently protected live bytes (`PoolProtected`), static
`.rodata`, or bytes held by any thread other than the caller, never shifts live
block base addresses, and admits a successor ghost world preserving other
threads, suspended caller frames, `PoolProtected`, and framed caller
capabilities/witnesses. -/
def ExternFrame (p : Prog) (types : ProgTypes) (ext : ExternOracle) : Prop :=
  p.hasExtern = true →
    ∀ (s : ConcState) (c : SchedChoice) (t : ThreadState) (id : Nat)
      (rs : List VReg) (cs : List CapVar) (ds : List VReg) (dcs : List CapVar)
      (σ : CallSubst) (q : NomQuant) (next : Expr) (argVals resVals : List RawVal)
      (h' : ViewHeap) (env : Verify.Env) (g : ConcGhost),
      Verify.index p = some env → ConcGhost.Valid p types s env g →
      AdmissibleChoice p s c → s.threads.find? c.tid = some t →
      t.expr = .call (.extern id) rs cs ds dcs σ q next →
      rs.mapM t.regs.find? = some argVals →
      ext id argVals s.heap = some (resVals, h') →
      h'.sliceInit = s.heap.sliceInit ∧ h'.fieldOrigins = s.heap.fieldOrigins ∧
      s.heap.raw.nextLoc ≤ h'.raw.nextLoc ∧
      (∀ l b, s.heap.raw.getBlock l = some b → b.alive = true →
        ∀ b', h'.raw.getBlock l = some b' → b'.baseAddr = b.baseAddr) ∧
      (∀ l off,
        (((∃ b, s.heap.raw.getBlock l = some b ∧ b.alive = true) ∧
            PoolProtected g.pools g.globalWorld (.slot l off)) ∨
          (∃ b, s.heap.raw.getBlock l = some b ∧ b.isStatic = true) ∨
          ∃ k tg, k ≠ c.tid ∧ g.threads.find? k = some tg ∧
            tg.threadWorld.lookup (.slot l off) ≠ .empty) →
        HeapPreservesByte l off s.heap h') ∧
      (∀ mmio limit s' ev,
        stepConc p types mmio ext limit s c = .ok s' ev → s'.status = .running →
        ∃ g', ConcGhost.Valid p types s' env g' ∧
          (∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k) ∧
          (∀ tg, g.threads.find? c.tid = some tg →
            ∃ tg' y, g'.threads.find? c.tid = some tg' ∧
              Verify.caller env tg.ctx (.extern id) rs cs ds dcs σ q = some y ∧
              tg'.func = tg.func ∧ tg'.ctx = y ∧ tg'.saved = tg.saved ∧
              InstExtends tg.inst tg'.inst) ∧
          (∀ key, TrackedKey s.heap.raw.nextLoc key →
            PoolProtected g.pools g.globalWorld key →
            PoolProtected g'.pools g'.globalWorld key))

/-- An external oracle respects its declared ABI and Separation-Logic framing
independently of verified internal program transformations that preserve
`hasExtern` and `externs`. -/
def ExternOracleWf (hasExt : Bool) (decls : List ExternDecl) (ext : ExternOracle) : Prop :=
  ∀ (p : Prog) (types : ProgTypes),
    verifyProg p = .ok () → collectProgTypes p = some types →
    p.hasExtern = hasExt → p.externs = decls →
    ExternContract p types ext ∧ ExternFrame p types ext

theorem ExternOracleWf.closed (decls : List ExternDecl) (ext : ExternOracle) :
    ExternOracleWf false decls ext :=
  fun _ _ _ _ h _ => ⟨ExternContract.closed h, fun e => False.elim (by rw [h] at e; cases e)⟩

/-- Each pass receives the typed entry and the oracle contract for its own
program and collected types, at the same hardware configuration. -/
structure Execution.Grounded (a : Execution) (s : ConcState) (args : List RawVal)
    (code : List (FuncId × PhysAddr)) (start : PhysAddr) (caps : IsaFeat → Bool) : Prop where
  safe : ∀ lim, { a with limit := lim }.Safe s
  addresses : CodeAddrsOk a.prog s.heap.raw.codeAddrs
  init : initConcState a.prog args code start caps = some s
  entry : ∃ f log i w0 w, a.prog.lookupFunc? a.prog.main = some f ∧
    InitEntryOk a.prog f args s.heap.raw log i w0 w
  oracleWf : ExternOracleWf a.prog.hasExtern a.prog.externs a.ext
  wf : ConcStateWf a.prog a.types s
  extContract : ExternContract a.prog a.types a.ext
  extFrame : ExternFrame a.prog a.types a.ext

theorem Execution.Grounded.runSteps_wf {args code start caps}
    (g : Execution.Grounded a s args code start caps) (cs : List SchedChoice)
    (legal : a.legal s cs) : ConcStateWf a.prog a.types (a.run s cs) :=
  LambekSpec.runSteps_wf g.wf g.extContract legal

theorem Execution.Grounded.of_entry {args code start caps f log i w0 w mmio ext limit}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p args code start caps = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w)
    (hext : ExternOracleWf p.hasExtern p.externs ext) :
    (Execution.mk p types mmio ext limit).Grounded s args code start caps := by
  have wf := initConcState_wf ok col init addr main entry
  obtain ⟨contract, frame⟩ := hext p types ok col rfl rfl
  refine ⟨?_,addr,init,⟨f,log,i,w0,w,main,entry⟩,hext,wf,contract,frame⟩
  intro lim cs legal
  have reached := LambekSpec.runSteps_wf wf contract (mmio := mmio) (limit := lim) legal
  change (runSteps p types mmio ext lim s cs).outcome ≠ some .stuck
  unfold ConcState.outcome
  cases st : (runSteps p types mmio ext lim s cs).status <;>
    first | exact False.elim (reached.status st) | intro eq; cases eq

/-- Verified passes compose at a fixed hardware map, oracle pair and stack limit.
Use `WfProgRefines.refines` to apply the schedule guarantee at a typed entry. -/
structure ProgSimulation (R : Execution → Execution → ConcState → ConcState → Prop) (p q : Prog) : Prop where
  verify : verifyProg p = .ok () → verifyProg q = .ok ()
  interface : verifyProg p = .ok () → EntryInterface p q
  init : verifyProg p = .ok () → ∀ {args code start caps s},
    initConcState p args code start caps = some s →
    ∃ ts t, collectProgTypes q = some ts ∧ initConcState q args code start caps = some t
  simulate : verifyProg p = .ok () → ∀ {args code start caps s t ts us} (mm ext limit),
    collectProgTypes p = some ts → collectProgTypes q = some us →
    initConcState p args code start caps = some s → initConcState q args code start caps = some t →
    (Execution.mk p ts mm ext limit).Grounded s args code start caps →
    R ⟨p,ts,mm,ext,limit⟩ ⟨q,us,mm,ext,limit⟩ s t

abbrev WfProgRefines := ProgSimulation Execution.Refines

namespace WfProgRefines

theorem refl : WfProgRefines p p := by
  refine ⟨id,fun _ => .refl,
    fun ok => (ProgRefines.refl ok).init,?_⟩
  intro _ args code start caps s t ts us mm ext limit col col' x y ground
  cases col.symm.trans col'
  cases x.symm.trans y
  exact .refl (ground.safe limit)

theorem compose {R : Execution → Execution → ConcState → ConcState → Prop}
    (chain : ∀ {a b d s t u}, R a b s t → R b d t u → R a d s u)
    (h : ProgSimulation R p q) (k : ProgSimulation R q r) : ProgSimulation R p r := by
  refine ⟨fun ok => k.verify (h.verify ok),
    fun ok => (h.interface ok).trans (k.interface (h.verify ok)),?_,?_⟩
  · intro ok args code start caps s hit
    obtain ⟨_,_,_,mid⟩ := h.init ok hit
    exact k.init (h.verify ok) mid
  intro ok args code start caps s t ts us mm ext limit col col' x y ground
  obtain ⟨qt,qm,ty,mid⟩ := h.init ok x
  have intf := h.interface ok
  have same := intf.heap x mid
  obtain ⟨f,log,i,w0,w,main,entry⟩ := ground.entry
  obtain ⟨g,hit,typed⟩ := intf.initEntry main entry
  have addr := intf.code ground.addresses
  rw [← same] at addr typed
  have oracle : ExternOracleWf q.hasExtern q.externs ext := by
    rw [intf.foreign,intf.externs]
    exact ground.oracleWf
  exact chain (h.simulate ok mm ext limit col ty x mid ground)
    (k.simulate (h.verify ok) mm ext limit ty col' mid y
      (.of_entry (h.verify ok) ty mid addr hit typed oracle))

theorem trans (h : WfProgRefines p q) (k : WfProgRefines q r) : WfProgRefines p r :=
  compose (R := Execution.Refines) Execution.Refines.trans h k

/-- All three behaviors and finite replay at the verified entry for the chosen hardware. -/
theorem behaviors (h : WfProgRefines p q)
    {args code start caps f log i w0 w mmio ext limit}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (col' : collectProgTypes q = some types')
    (init : initConcState p args code start caps = some s)
    (init' : initConcState q args code start caps = some t)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w)
    (hext : ExternOracleWf p.hasExtern p.externs ext)
    : Execution.Refines ⟨p,types,mmio,ext,limit⟩ ⟨q,types',mmio,ext,limit⟩ s t :=
  h.simulate ok mmio ext limit col col' init init' (.of_entry ok col init addr main entry hext)

/-- Ground replay at the verified entry for the chosen hardware. -/
theorem refines (h : WfProgRefines p q)
    {args code start caps f log i w0 w mmio ext limit}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (col' : collectProgTypes q = some types')
    (init : initConcState p args code start caps = some s)
    (init' : initConcState q args code start caps = some t)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w)
    (hext : ExternOracleWf p.hasExtern p.externs ext)
    (ds : List SchedChoice) (sched : AdmissibleSchedule q types' mmio ext limit t ds) :
    Execution.ScheduleMatch ⟨p,types,mmio,ext,limit⟩ ⟨q,types',mmio,ext,limit⟩ s t ds := by
  exact (h.behaviors ok col col' init init' addr main entry hext).schedules ds sched

/-- A closed program requires no external oracle contract. -/
theorem refines_closed (h : WfProgRefines p q)
    {args code start caps f log i w0 w mmio ext limit}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (col' : collectProgTypes q = some types')
    (init : initConcState p args code start caps = some s)
    (init' : initConcState q args code start caps = some t)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w)
    (closed : p.hasExtern = false)
    (ds : List SchedChoice) (sched : AdmissibleSchedule q types' mmio ext limit t ds) :
    Execution.ScheduleMatch ⟨p,types,mmio,ext,limit⟩ ⟨q,types',mmio,ext,limit⟩ s t ds := by
  refine h.refines ok col col' init init' addr main entry ?_ ds sched
  rw [closed]
  exact ExternOracleWf.closed _ _

end WfProgRefines

namespace Overflow
open Conc

private def Classified (ch : Change) : Prop :=
  ch.1.status = .trapped ↔ ch.2.2 = .stackOverflow

private theorem normal {p s t ch} (run : s.status = .running)
    (ok : StackProof.Normal p s t ch) : Classified ch := by
  constructor
  · intro h; cases (ok.1.trans run).symm.trans h
  exact fun h => False.elim (ok.2.2.2.2 h)

private theorem ordinary {s : ConcState} {t : ThreadState} {ev : ConcAction}
    (run : s.status = .running) (ne : ev ≠ .stackOverflow) : Classified (s,t,ev) := by
  constructor
  · intro h; cases run.symm.trans h
  exact fun h => False.elim (ne h)

private theorem classify {s z : ConcState} {t v : ThreadState} {ev : ConcAction}
    {ft mm ext limit c} (run : s.status = .running) (plain : ∀ i, t.expr ≠ .trap i)
    (step : transition p ft mm ext limit s t c = some (z,v,ev)) : Classified (z,v,ev) := by
  unfold transition at step
  cases e : t.expr <;> rw [e] at step <;> dsimp only at step
  case trap => exact False.elim (plain _ e)
  case step i next =>
    cases i with
    | pure =>
      obtain ⟨_,_,eq⟩ := option_bind_some step
      cases eq
      exact ordinary run (by intro h; cases h)
    | ghost op => exact normal run (StackProof.ghostNormal (p := p) op _ step)
    | effect op => exact normal run (StackProof.effectNormal (p := p) op _ step)
    | mem op =>
      dsimp only at step
      cases op <;> try exact normal run (StackProof.memNormal _ (by trivial) _ step)
      case pushStack =>
        rw [memory] at step
        dsimp only at step
        split at step
        · cases step; exact ⟨fun _ => rfl,fun _ => rfl⟩
        rw [allocate] at step
        obtain ⟨⟨_,_⟩,_,eq⟩ := option_bind_some step
        cases eq
        exact ordinary run (by intro h; cases h)
      case popStack =>
        rw [memory,free] at step
        obtain ⟨⟨_,off⟩,_,step⟩ := option_bind_some step
        cases off
        case succ => cases step
        iterate 3 obtain ⟨_,_,step⟩ := option_bind_some step
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at step
        split at step <;> try cases step
        obtain ⟨_,_,eq⟩ := option_bind_some step
        cases eq
        exact ordinary run (by intro h; cases h)
  case call =>
    unfold call at step
    dsimp only at step
    split at step
    · cases step; exact ⟨fun _ => rfl,fun _ => rfl⟩
    split at step
    · iterate 2 obtain ⟨_,_,step⟩ := option_bind_some step
      split at step
      · cases step; exact ⟨fun _ => rfl,fun _ => rfl⟩
      obtain ⟨_,_,step⟩ := option_bind_some step
      obtain ⟨⟨_,_⟩,_,step⟩ := option_bind_some step
      obtain ⟨_,_,eq⟩ := option_bind_some step
      cases eq
      exact ordinary run (by intro h; cases h)
    obtain ⟨_,_,eq⟩ := option_bind_some step
    cases eq
    exact ordinary run (by intro h; cases h)
  case branch cond _ =>
    obtain ⟨⟨_,_,_,_⟩,n,step⟩ := option_bind_some step
    obtain ⟨_,_,eq⟩ := option_bind_some step
    cases eq
    have h := StackProof.narrowNormal cond _ n
    exact ⟨fun bad => (nomatch (h.1.trans run).symm.trans bad),
      fun bad => False.elim (h.2.2.2.2 bad)⟩
  case ret =>
    unfold resume at step
    iterate 2 obtain ⟨_,_,step⟩ := option_bind_some step
    split at step
    · cases step
      unfold Classified
      dsimp only
      split <;> constructor <;> intro h <;> cases h
    obtain ⟨_,_,eq⟩ := option_bind_some step
    cases eq
    exact ordinary run (by intro h; cases h)
  case exit =>
    obtain ⟨_,_,eq⟩ := option_bind_some step
    cases eq
    constructor <;> intro h <;> cases h
  all_goals try unfold jump at step
  all_goals
    repeat obtain ⟨_,_,step⟩ := option_bind_some step
    cases step
    exact ordinary run (by intro h; cases h)

private theorem event {c ev actor} (step : a.step s c = .ok u ev)
    (get : s.threads.find? c.tid = some actor) (plain : ∀ i, actor.expr ≠ .trap i) :
    u.status = .trapped ↔ ev.action = .stackOverflow := by
  unfold Execution.step stepConc at step
  rw [get] at step
  split at step <;> try cases step
  rename_i run same
  cases same
  split at step <;> try cases step
  split at step <;> try cases step
  split at step <;> try cases step
  rename_i tr
  have h := classify run plain tr
  exact h

private theorem ends (hit : sourceHitStackOverflow a s cs) :
    (a.run s cs).status = .trapped := by
  induction hit with
  | hit ad step over =>
    obtain ⟨t,get,_⟩ := ad.2
    have plain : ∀ i, t.expr ≠ .trap i := by
      intro i eq
      unfold Execution.step stepConc at step
      rw [ad.1,get] at step
      dsimp only at step
      split at step <;> try cases step
      cases ty : a.types.get t.funcId <;> rw [ty] at step <;> try cases step
      dsimp only at step
      rw [transition,eq] at step
      cases step; cases over
    have goal := (event step get plain).mpr over
    unfold Execution.step at step
    rw [Execution.run,runSteps,ad.1,step]; exact goal
  | more ad step _ ih =>
    unfold Execution.step at step
    rw [Execution.run,runSteps,ad.1,step]; exact ih

private theorem replay (steps : MemOpt.Replay a s cs) (run : s.status = .running)
    (stop : (a.run s cs).status = .trapped) : a.overflows s := by
  induction steps with
  | nil => cases run.symm.trans stop
  | @cons s u c ev ds actor ad step get plain tail ih =>
    by_cases trap : u.status = .trapped
    · exact ⟨_,.hit ad step ((event step get plain).mp trap)⟩
    have eq := step
    unfold Execution.step at eq
    rw [Execution.run,runSteps,run,eq] at stop
    have live : u.status = .running := by
      cases ds with
      | nil => exact False.elim (trap stop)
      | cons => cases tail with | cons next _ _ _ _ => exact next.1
    obtain ⟨_,hit⟩ := ih live stop
    exact ⟨_,.more ad step hit⟩

end Overflow

namespace Overflow
open Simulation SoundnessControl

variable {mm : MmioOracle} {ext : ExternOracle} {limit : Nat}

private theorem localStep (mod : Simulation.Module p types types')
    (safe : (Execution.mk p types mm ext limit).Safe s)
    (sh : Shadow p.wordWidth types types' s t) {c ev}
    (ad : AdmissibleChoice (localOptProg p) t c)
    (act : stepConc (localOptProg p) types' mm ext limit t c = .ok u ev) :
    ∃ z cs, (Execution.mk p types mm ext limit).Path s cs z (observeAction ev.action) ∧ (Execution.mk p types mm ext limit).Safe z ∧
      Shadow p.wordWidth types types' z u ∧
      (ev.action = .stackOverflow → (Execution.mk p types mm ext limit).OverflowPrefix s []) := by
  obtain ⟨w,hit,_⟩ := ad.2
  have rel := sh.threads c.tid
  rw [hit] at rel
  cases get : s.threads.find? c.tid <;> rw [get] at rel <;> cases rel
  rename_i pair
  obtain ⟨v,x,_,steps,ok,mid,read,m,js,k,h,l,head⟩ := peel safe sh ad get hit pair
  have choice := admissible mod mid h l rfl rfl head read hit ad
  obtain ⟨z,e,step,next⟩ := ok.next choice
  have src : stepConc p types mm ext limit v c = .ok z e := step
  rw [enabled choice read l.src] at src
  cases run : Conc.transition p m.src mm ext limit v x c with
  | none => rw [run] at src; cases src
  | some out =>
    obtain ⟨y,b,action⟩ := out
    rw [run] at src
    cases src
    obtain ⟨⟨y',b',action'⟩,run',obs,post,related⟩ := Simulation.transition mod mid h l rfl rfl head mm ext limit c _ run
    rw [enabled ad hit l.dst,run'] at act
    cases act
    have path := steps.append (.cons choice step .nil)
    rw [List.append_nil,List.nil_append] at path
    refine ⟨_,_,obs ▸ path,next,post.put c.tid related,?_⟩
    intro over
    have plain : ∀ i, w.expr ≠ .trap i := by
      intro i eq
      rw [Conc.transition,eq] at run'
      cases run'; cases over
    have plain' : ∀ i, x.expr ≠ .trap i := by
      intro i eq
      rw [eq] at head
      generalize w.expr = expr at head plain
      cases head
      exact plain _ rfl
    have stopped := (classify ad.1 plain run').mpr over
    exact steps.prependOverflow (Execution.quietHit choice step ((classify choice.1 plain' run).mp
      (post.status.trans stopped)))

private theorem localReplay (mod : Simulation.Module p types types')
    (safe : (Execution.mk p types mm ext limit).Safe s)
    (sh : Shadow p.wordWidth types types' s t)
    (ad : (Execution.mk (localOptProg p) types' mm ext limit).legal t cs) :
    (Execution.mk p types mm ext limit).Replay ⟨localOptProg p,types',mm,ext,limit⟩ s t cs := by
  induction cs generalizing s t with
  | nil => exact .inr ⟨(fun hit => nomatch hit),[],Execution.nil _ _,rfl,sh.outcome⟩
  | cons c cs ih =>
    by_cases run : t.status = .running
    · have choice := ad [] c cs rfl run
      obtain ⟨u,ev,act,_⟩ := (safeSchedules mod sh safe).safe safe |>.next choice
      obtain ⟨_,_,path,next,post,back⟩ := localStep mod safe sh choice act
      by_cases over : ev.action = .stackOverflow
      · exact .inl ((back over).weaken List.nil_prefix)
      exact .cons choice act over path (ih next post (Execution.tail choice act ad))
    exact .stop sh.outcome run _

end Overflow

/-- The standalone Solo checker in MemOpt exports outcome equality
and overflow reflection separately. It is not part of fullOptProg. -/
structure OutcomeSimulation (a b : Execution) (s t : ConcState) : Prop where
  safe : b.Safe t
  stack : b.overflows t → a.overflows s
  matchesRun : a.Matches b s t

theorem OutcomeSimulation.trans (h : OutcomeSimulation a b s t) (k : OutcomeSimulation b d t u) :
    OutcomeSimulation a d s u :=
  ⟨k.safe,fun hit => h.stack (k.stack hit),h.matchesRun.trans k.matchesRun⟩

private theorem mappedLookup (edit : Func → Func) (ids : ∀ f, (edit f).id = f.id)
    {id f} (get : p.lookupFunc? id = some f) :
    Prog.lookupFunc? {p with funcs := p.funcs.map edit} id = some (edit f) := by
  unfold Prog.lookupFunc? at get ⊢
  dsimp only
  generalize p.funcs = fs at get ⊢
  induction fs with
  | nil => cases get
  | cons hd tl ih =>
    rw [List.find?_cons] at get
    rw [List.map_cons,List.find?_cons,ids]
    split at get
    · cases get; rfl
    exact ih get

private theorem mapped (edit : Func → Func) (ids : ∀ f, (edit f).id = f.id)
    (same : ∀ id f, p.lookupFunc? id = some f →
      Program.Same f (edit f) ∧ (edit f).paramVals = f.paramVals) :
    EntryInterface p {p with funcs := p.funcs.map edit} := by
  have funcs (id f) (get : p.lookupFunc? id = some f) :
      ∃ g, Prog.lookupFunc? {p with funcs := p.funcs.map edit} id = some g ∧ Program.Same f g :=
    ⟨edit f,mappedLookup edit ids get,(same id f get).1⟩
  refine ⟨rfl,rfl,funcs p.main,rfl,rfl,rfl,?_,rfl,rfl,rfl,funcs,?_⟩
  · intro g mem
    obtain ⟨f,m,rfl⟩ := mem_map_elim mem
    exact ⟨_,m,ids f⟩
  · intro f g get hit
    rw [Option.some.inj (hit.symm.trans (mappedLookup edit ids get))]
    exact (same _ _ get).2

theorem WfProgRefines.of_localOptProg : WfProgRefines p (localOptProg p) := by
  refine ⟨localOptProg_verify,?_,fun ok => (localOptProg_refines ok).init,?_⟩
  · intro ok
    rw [Program.optMap p ok]
    apply mapped _ Program.optId
    intro id f get
    obtain ⟨env,_,idx,_,_,_,checks⟩ := checked_program ok
    obtain ⟨_,check⟩ := Preservation.member checks (List.mem_of_find?_eq_some get)
    rw [← show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (Verify.index_sound idx).prog]
    exact ⟨Program.same check,(Program.optParams check).1⟩
  intro ok args code start caps s t ts us mm ext limit col col' x y ground
  have safe := ground.safe limit
  have mod := Simulation.moduleOf ok col col'
  obtain ⟨_,hit,sh⟩ := Simulation.initial mod x
  cases hit.symm.trans y
  have sim := Simulation.safeSchedules mod sh safe
  have pref := Execution.PrefixRefines.ofReplay (sim.safe safe)
    (fun _ => Overflow.localReplay mod safe sh)
  let a := Execution.mk p ts mm ext limit
  have running : s.status = .running := by
    iterate 4 obtain ⟨_,_,x⟩ := option_bind_some x
    cases x
    rfl
  apply pref.productive (R := fun s t _ => a.Safe s ∧ Simulation.Shadow p.wordWidth ts us s t)
    (k := 0) _ ⟨safe,sh⟩ running
  rintro s t k c u ev ⟨ok,rel⟩ ad act live
  obtain ⟨_,_,_,_,pos,path,next,eq,post⟩ := Simulation.replay mod ok rel ad
  cases eq.symm.trans act
  exact .inr ⟨_,_,0,path,post.status.trans live,⟨next,post⟩,fun e => False.elim (pos e)⟩

namespace EntryInterface
open Verify

/- A drafted body may change the numbering of local packs. Any image
still in the verified universal prefix must be its original name. -/
private theorem before {s : Numbering} {i j : Nat} (xs : List Nat) (lt : j < s.next)
    (hit : (xs.foldl Numbering.bind s).ids.get i = some j) : s.ids.get i = some j := by
  induction xs generalizing s with
  | nil => exact hit
  | cons k ks ih =>
    have get := ih (s := s.bind k) (Nat.lt_succ_of_lt lt) hit
    change (s.ids.put k s.next).get i = _ at get
    by_cases eq : i = k
    · subst k; rw [Table.get_put_same] at get
      cases get; exact False.elim (Nat.lt_irrefl _ lt)
    rw [Table.get_put_ne _ _ eq] at get
    exact get

private theorem prefixId {n i j}
    (hit : ((List.range n).foldl Numbering.bind .empty).ids.get i = some j) : j = i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ (Numbering.empty.bound _ _ hit))
  | succ n ih =>
    rw [List.range_succ,Dense.fold_append] at hit
    let s := (List.range n).foldl Numbering.bind .empty
    change (s.ids.put n s.next).get i = some j at hit
    by_cases eq : i = n
    · subst i; rw [Table.get_put_same] at hit
      rw [← Option.some.inj hit]
      unfold s
      rw [Dense.bind_count,List.length_range,show Numbering.empty.next = 0 from rfl,Nat.zero_add]
    rw [Table.get_put_ne _ _ eq] at hit
    exact ih hit

private theorem rangeBound {i n : Nat} (mem : i ∈ List.range n) : i < n := by
  induction n with
  | zero => cases mem
  | succ n ih =>
    rw [List.range_succ] at mem
    rcases List.mem_append.mp mem with prev | last
    · exact Nat.lt_succ_of_lt (ih prev)
    cases last with
    | head => exact Nat.lt_succ_self _
    | tail _ no => cases no

private theorem packImage {f : Func} {env graph} (ok : checkFunc env f = some graph)
    (body : Expr) (i : Nat)
    (mem : (Renaming.ofFunc {f with body}).pMap i ∈ f.quant.forallNoms.pack) :
    (Renaming.ofFunc {f with body}).pMap i = i := by
  obtain ⟨_,_,ok⟩ := option_bind_some ok
  obtain ⟨_,scope,ok⟩ := option_bind_some ok
  obtain ⟨_,dense,_⟩ := option_bind_some ok
  have shape : f.quant.forallNoms.pack = List.range f.quant.forallNoms.pack.length := by
    unfold FuncQuant.scope? at scope
    split at scope <;> cases scope
    exact of_decide_eq_true (SoundnessControl.passed dense)
  let n := f.quant.forallNoms.pack.length
  have lt : (Renaming.ofFunc {f with body}).pMap i < n := by
    rw [shape] at mem
    exact rangeBound mem
  rw [Layout.run_all,Layout.allDefs,Layout.Binders.run_append] at lt ⊢
  let st := (List.range n).foldl Numbering.bind .empty
  have size : st.next = n := by
    unfold st; rw [Dense.bind_count,List.length_range,show Numbering.empty.next = 0 from rfl,Nat.zero_add]
  let xs := (Layout.defs body).ps
  let out := xs.foldl Numbering.bind st
  have eq : ((Layout.defs body).run ((Layout.params {f with body}).run {})).ps = out := by
    change xs.foldl Numbering.bind (f.quant.forallNoms.pack.foldl Numbering.bind .empty) = out
    rw [shape]
  unfold Renaming.pMap at lt ⊢
  rw [eq,Numbering.image] at lt ⊢
  cases h : out.ids.get i <;> rw [h] at lt <;> dsimp only [Option.getD] at lt ⊢
  · have le : n ≤ out.next := by unfold out; rw [Dense.bind_count,size]; exact Nat.le_add_right ..
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans le (Nat.le_add_right _ _)) lt)
  exact prefixId (n := n) (before (s := st) xs (by rw [size]; exact lt) h)

private theorem capImage {ρ : Renaming} {Γ : NomScope} {c : C}
    (inv : ∀ i, ρ.pMap i ∈ Γ.noms.pack → ρ.pMap i = i)
    (cl : (ρ.cap c).closedIn Γ = true) : ρ.cap c = c := by
  cases c <;> try rfl
  case packCap =>
    rw [Renaming.cap,inv _ (Program.contains_mem (Bool.and_eq_true_iff.mp cl).1)]
  case threadHandle h fn σ =>
    have sub : Γ.closedCallSubst (ρ.call σ) = true := (Bool.and_eq_true_iff.mp cl).2
    unfold NomScope.closedCallSubst at sub
    iterate 3 obtain ⟨sub,_⟩ := Bool.and_eq_true_iff.mp sub
    obtain ⟨_,ps⟩ := Bool.and_eq_true_iff.mp sub
    rw [Renaming.cap,Renaming.call]
    rw [Program.mapId]
    intro i mem
    have mapped := mem_map_of_mem (fun j : Nat × Nat => (j.1,ρ.pMap j.2)) mem
    have fixed := inv i.2 (Program.contains_mem (SoundnessControl.allOk ps _ mapped))
    change (i.1,ρ.pMap i.2) = i
    rw [fixed]

private theorem renumber {f : Func} {body : Expr} {env graph}
    (ok : checkFunc env f = some graph) {env'}
    (sig : validSig env' (signature (renumberFunc {f with body})) = true)
    (params : f.paramVals = (renumberFunc {f with body}).paramVals) :
    Program.Same f (renumberFunc {f with body}) := by
  unfold renumberFunc at sig params ⊢
  dsimp only at sig params ⊢
  split at sig
  · rename_i h; rw [ite_eq_left h]; exact ⟨rfl,rfl,rfl⟩
  rename_i h
  rw [ite_eq_right h] at params ⊢
  let ρ := Renaming.ofFunc {f with body}
  obtain ⟨_,_,_,caps,_⟩ := SoundnessControl.Transfer.sigInfo sig
  have same : (ρ.caps f.paramCaps).map Prod.snd = f.paramCaps.map Prod.snd := by
    have fixed : (f.paramCaps.map Prod.snd).map ρ.cap = f.paramCaps.map Prod.snd := by
      apply Program.mapId
      intro c mem
      obtain ⟨pair,m,rfl⟩ := mem_map_elim mem
      have hit := mem_map_of_mem Prod.snd
        (mem_map_of_mem (fun j : Nat × C => (ρ.cMap j.1,ρ.cap j.2)) m)
      exact capImage (Γ := f.quant.universals) (packImage ok body)
        (Bool.and_eq_true_iff.mp (caps _ hit).2).1
    rw [List.map_map] at fixed
    rw [Renaming.caps,List.map_map]
    exact fixed
  refine ⟨rfl,rfl,?_⟩
  change FuncSig.mk f.quant ((ρ.vals f.paramVals).map Prod.snd) ((ρ.caps f.paramCaps).map Prod.snd)
    f.retVals f.retCaps = _
  change f.paramVals = ρ.vals f.paramVals at params
  rw [← params,same]; rfl

end EntryInterface

namespace MemOpt
open Verify

private theorem updateMain {f : Func} {body : Expr} {g : Func}
    (ok : verifyProg p = .ok ()) (main : p.lookupFunc? p.main = some f)
    (out : q = {p with funcs := p.funcs.map fun x =>
      if x.id == f.id then renumberFunc {f with body} else x})
    (valid : verifyProg q = .ok ()) (hit : q.lookupFunc? q.main = some g)
    (params : f.paramVals = g.paramVals) : EntryInterface p q := by
  let edit := renumberFunc {f with body}
  let change := fun x : Func => if x.id == f.id then edit else x
  have idEq : edit.id = f.id := by unfold edit renumberFunc; dsimp only; split <;> rfl
  have ids (x : Func) : (change x).id = x.id := by
    unfold change
    split
    · rename_i eq; exact idEq.trans (Nat.beq_eq.mp eq).symm
    rfl
  have lookup : q.lookupFunc? q.main = some edit := by
    rw [out]
    have self : change f = edit := by unfold change; rw [nat_beq_self]; rfl
    exact (mappedLookup change ids main).trans (congrArg some self)
  rw [Option.some.inj (hit.symm.trans lookup)] at params
  obtain ⟨_,_,_,_,_,_,checks⟩ := checked_program ok
  obtain ⟨_,checked⟩ := Preservation.member checks (List.mem_of_find?_eq_some main)
  obtain ⟨_,_,idx,_⟩ := checked_program valid
  have same := EntryInterface.renumber (body := body) checked
    (ConcInit.valid_signature valid idx lookup) params
  rw [out]
  apply mapped change ids
  intro id x get
  unfold change
  split
  · rename_i eq
    have xid : x.id = id := Nat.beq_eq.mp (List.find?_some (p := fun g : Func => g.id == id) get)
    have fid : f.id = p.main :=
      Nat.beq_eq.mp (List.find?_some (p := fun g : Func => g.id == p.main) main)
    rw [← xid,Nat.beq_eq.mp eq,fid] at get
    cases main.symm.trans get
    exact ⟨same,params.symm⟩
  exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

private theorem running {args code start caps} (init : initConcState p args code start caps = some s) :
    s.status = .running := by
  iterate 4 obtain ⟨_,_,init⟩ := option_bind_some init
  cases init; rfl

private theorem trapped (eq : t.outcome = s.outcome) (stop : t.status = .trapped) :
    s.status = .trapped := by
  unfold ConcState.outcome at eq
  rw [stop] at eq
  cases h : s.status <;> rw [h] at eq <;> first | rfl | cases eq

private theorem accepted {cert : Certified p} (ok : verifyProg p = .ok ())
    (accepted : propose p = some cert) :
    EntryInterface p cert.out ∧
    ∀ {args code start caps s t ts us} (mm ext limit),
      collectProgTypes p = some ts → collectProgTypes cert.out = some us →
      initConcState p args code start caps = some s →
      initConcState cert.out args code start caps = some t →
      (Execution.mk p ts mm ext limit).Safe s →
      (Execution.mk cert.out us mm ext limit).overflows t →
      (Execution.mk p ts mm ext limit).overflows s := by
  unfold propose at accepted
  split at accepted <;> try cases accepted
  rename_i solo
  split at accepted <;> try cases accepted
  rename_i fn ts main col
  split at accepted <;> try cases accepted
  rename_i ft get
  dsimp only at accepted
  split at accepted <;> try cases accepted
  split at accepted <;> try cases accepted
  rename_i valid
  split at accepted <;> try cases accepted
  rename_i fn' us main' col'
  split at accepted <;> try cases accepted
  rename_i ft' get'
  split at accepted <;> try cases accepted
  rename_i same
  split at accepted <;> try cases accepted
  rename_i check
  let body := draft p ft.toRaw fn.numCaps {} fn.body
  refine ⟨updateMain (body := body) ok main rfl valid main' same.2.2,?_⟩
  intro args code start caps s t xs ys mm ext limit left right x y safe over
  cases col.symm.trans left
  cases col'.symm.trans right
  obtain ⟨ds,hit⟩ := over
  have corr : Corr ⟨p,ft.toRaw,ft'.toRaw,fn.id,none⟩ {} fn.body fn'.body :=
     (certify ⟨p,ft.toRaw,ft'.toRaw,fn.id,none⟩ {} fn.body fn'.body).sound check
  obtain ⟨_,steps,eq⟩ := certSchedules solo same.1 rfl rfl rfl rfl main main' same.2.1 same.2.2
    col col' get get' corr x y safe hit.legal
  exact Overflow.replay steps (running x) (trapped eq (Overflow.ends hit))

end MemOpt

theorem WfProgRefines.of_memOptProg : ProgSimulation OutcomeSimulation p (memOptProg p) := by
  unfold memOptProg
  split
  · refine ⟨id,fun _ => .refl,fun ok => (ProgRefines.refl ok).init,?_⟩
    intro _ args code start caps s t ts us mm ext limit col col' x y ground
    cases col.symm.trans col'
    cases x.symm.trans y
    exact ⟨ground.safe limit,id,fun ds ad => ⟨ds,ad,rfl⟩⟩
  rename_i cert hit
  refine ⟨fun _ => cert.verified,fun ok => (MemOpt.accepted ok hit).1,
    fun _ => cert.refines.init,?_⟩
  intro ok args code start caps s t ts us mm ext limit col col' x y ground
  have safe := ground.safe limit
  have sim := cert.refines.simulate mm ext limit col col' x y safe
  refine ⟨sim.safe safe,(MemOpt.accepted ok hit).2 mm ext limit col col' x y safe,sim⟩

theorem WfProgRefines.of_optProg : ProgSimulation OutcomeSimulation p (optProg p) := by
  have h := of_localOptProg (p := p)
  have first : ProgSimulation OutcomeSimulation p (localOptProg p) := by
    refine ⟨h.verify,h.interface,h.init,?_⟩
    intro ok args code start caps s t ts us mm ext limit col col' x y ground
    have sim := h.simulate ok mm ext limit col col' x y ground
    exact ⟨sim.safe,sim.stack,(localOptProg_refines ok).simulate mm ext limit col col' x y (ground.safe limit)⟩
  have phases := compose (R := OutcomeSimulation) OutcomeSimulation.trans first of_memOptProg
  refine ⟨optProg_verify,?_,fun ok => optProg_init ok,?_⟩
  · intro ok; rw [optProg_eq ok]; exact phases.interface ok
  intro ok
  rw [optProg_eq ok]
  exact phases.simulate ok

end LambekSpec.Passes
