import LambekSpec.Passes.MemOpt
import LambekSpec.Passes.Local
import LambekSpec.Soundness

namespace LambekSpec.Passes


variable {ww : WordWidth}
def localOptProg (p : Prog) : Prog :=
  renumberProg {p with funcs := p.funcs.map (localPass p.wordWidth)}

theorem localOptProg_eq {p : Prog} (_h : verifyProg p = .ok ()) :
    localOptProg p = renumberProg {p with funcs := p.funcs.map (localPass p.wordWidth)} := rfl

namespace CallGraph
open Verify

abbrev Graph := List (Nat × List Nat)
abbrev Edges := Table (List Nat)

/-- Each head calls only functions in the tail. -/
inductive Ordered (g : Edges) : List Nat → Prop where
  | nil : Ordered g []
  | cons {k ks ds} : Ordered g ks → k ∉ ks → g.get k = some ds →
      ds ⊆ ks → Ordered g (k :: ks)

variable {g g' : Edges} {xs ys : Graph} {s u : Search} {ks : List Nat} {n k : Nat}

private theorem nil_get {α : Type} (k : Nat) : (Table.nil : Table α).get k = none := by
  unfold Table.get
  generalize (k+1).log2 = m
  cases m <;> rfl

private theorem remove {k : Nat} {xs : List Nat} (h : k ∈ xs) :
    ∃ ys : List Nat, ys.length + 1 = xs.length ∧ ∀ i ∈ xs, i ≠ k → i ∈ ys := by
  induction h with
  | head =>
    exact ⟨_,rfl,fun _ m ne => (List.mem_cons.mp m).resolve_left ne⟩
  | tail j _ ih =>
    obtain ⟨ys,len,sub⟩ := ih
    refine ⟨j::ys,congrArg Nat.succ len,?_⟩
    intro i m ne
    rcases List.mem_cons.mp m with rfl | m
    · exact .head _
    exact .tail _ (sub i m ne)

private theorem length_bound {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨zs,len,del⟩ := remove (sub (.head _))
    rw [← len]
    exact Nat.succ_le_succ (ih nd fun {j} m =>
      del j (sub (.tail _ m)) fun e => fresh (e ▸ m))

private theorem Ordered.bound (o : Ordered g ks) (made : Table.make xs = some g) :
    ks.length ≤ xs.length := by
  have inv : ks.Nodup ∧ ks ⊆ xs.map Prod.fst := by
    induction o with
    | nil => exact ⟨.nil,fun {_} m => nomatch m⟩
    | @cons k ks ds _ fresh get _ ih =>
      refine ⟨List.nodup_cons.mpr ⟨fresh,ih.1⟩,?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl | m
      · have mem := (Table.make_get_mem made _ _).mp get
        clear made
        exact mem_map_of_mem Prod.fst mem
      exact ih.2 m
  exact Nat.le_trans (length_bound inv.1 inv.2) (Nat.le_of_eq (List.length_map _))

private def Valid (g : Edges) (s : Search) :=
  Ordered g s.finished ∧ ∀ i, s.seen.get i = some true ↔ i ∈ s.finished

private def Progress (s u : Search) :=
  ∀ i b, s.seen.get i = some b → u.seen.get i = some b

private theorem many {f : Search → Nat → Option Search}
    (one : ∀ {s k u}, Valid g s → f s k = some u →
      Valid g u ∧ Progress s u ∧ u.seen.get k = some true)
    (ok : Valid g s) (run : ks.foldlM f s = some u) :
    Valid g u ∧ Progress s u ∧ ∀ i ∈ ks, u.seen.get i = some true := by
  induction ks generalizing s with
  | nil =>
    cases run
    exact ⟨ok,fun _ _ h => h,fun _ m => nomatch m⟩
  | cons i ks ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,first,rest⟩ := option_bind_some run
    obtain ⟨mid,left,done⟩ := one ok first
    obtain ⟨last,right,all⟩ := ih mid rest
    refine ⟨last,fun j b h => right j b (left j b h),?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact right _ _ done
    exact all j m

private theorem visited (n : Nat) (ok : Valid g s) (run : visit g n s k = some u) :
    Valid g u ∧ Progress s u ∧ u.seen.get k = some true := by
  induction n generalizing s k u with
  | zero =>
    rw [visit.eq_def] at run
    dsimp only at run
    cases seen : s.seen.get k with
    | none => rw [seen] at run; cases run
    | some b =>
      cases b <;> rw [seen] at run
      · cases run
      cases run
      exact ⟨ok,fun _ _ h => h,seen⟩
  | succ n ih =>
    rw [visit.eq_def] at run
    dsimp only at run
    cases seen : s.seen.get k with
    | some b =>
      cases b <;> rw [seen] at run
      · cases run
      cases run
      exact ⟨ok,fun _ _ h => h,seen⟩
    | none =>
      rw [seen] at run
      obtain ⟨ds,get,run⟩ := option_bind_some run
      obtain ⟨d,more,eq⟩ := option_bind_some run
      cases eq
      let start := {s with seen := s.seen.put k false}
      have grey : start.seen.get k = some false := Table.get_put_same ..
      have valid : Valid g start := by
        refine ⟨ok.1,?_⟩
        intro j
        change (s.seen.put k false).get j = _ ↔ j ∈ s.finished
        rw [← ok.2]
        by_cases e : j = k
        · subst j
          rw [Table.get_put_same,seen]
          constructor <;> intro h <;> cases h
        rw [Table.get_put_ne _ _ e]
      obtain ⟨vd,pr,all⟩ := many (f := visit g n) (fun h r => ih h r) valid more
      have grey' := pr k false grey
      have fresh : k ∉ d.finished := fun m => by
        have h := (vd.2 _).mpr m
        rw [grey'] at h
        cases h
      refine ⟨⟨.cons vd.1 fresh get (fun {j} m => (vd.2 j).mp (all j m)),?_⟩,
        ?_,Table.get_put_same ..⟩
      · intro j
        change (d.seen.put k true).get j = _ ↔ j ∈ k::d.finished
        by_cases e : j = k
        · subst j
          exact ⟨fun _ => .head _,fun _ => Table.get_put_same ..⟩
        rw [Table.get_put_ne _ _ e,vd.2,List.mem_cons,or_iff_right e]
      intro j b hit
      have ne : j ≠ k := fun e => by subst j; rw [seen] at hit; cases hit
      exact (Table.get_put_ne d.seen true ne).trans
        (pr j b ((Table.get_put_ne s.seen false ne).trans hit))

private def Complete (g : Edges) (n : Nat) (s : Search) (k : Nat) :=
  ∃ u, visit g n s k = some u ∧ ∀ j, u.seen.get j = some false → s.seen.get j = some false

private theorem finishMany {ds : List Nat}
    (clear : ∀ i ∈ ks, s.seen.get i ≠ some false)
    (one : ∀ {s : Search}, (∀ i ∈ ks, s.seen.get i ≠ some false) →
      ∀ i ∈ ds, Complete g n s i) :
    ∃ u, ds.foldlM (visit g n) s = some u ∧
      ∀ j, u.seen.get j = some false → s.seen.get j = some false := by
  induction ds generalizing s with
  | nil => exact ⟨_,rfl,fun _ h => h⟩
  | cons i ds ih =>
    obtain ⟨a,step,back⟩ := one clear i (.head _)
    obtain ⟨b,rest,back'⟩ := ih (s := a) (fun j m h => clear j m (back j h))
      (fun h j m => one h j (.tail _ m))
    refine ⟨b,?_,fun j h => back j (back' j h)⟩
    rw [List.foldlM_cons,step]
    exact rest

private theorem finish (o : Ordered g ks) (fuel : ks.length ≤ n)
    (clear : ∀ i ∈ ks, s.seen.get i ≠ some false) (hit : k ∈ ks) :
    Complete g n s k := by
  induction o generalizing n s k with
  | nil => cases hit
  | @cons i ks ds o fresh get sub ih =>
    rcases List.mem_cons.mp hit with rfl | m
    · cases n with
      | zero => cases fuel
      | succ n =>
        cases seen : s.seen.get k with
        | some b =>
          cases b
          · exact (clear k (.head _) seen).elim
          refine ⟨s,?_,fun _ h => h⟩
          rw [visit.eq_def]; dsimp only; rw [seen]; rfl
        | none =>
          let a := {s with seen := s.seen.put k false}
          have safe : ∀ j ∈ ks, a.seen.get j ≠ some false := by
            intro j m
            have ne : j ≠ k := fun e => fresh (e ▸ m)
            exact fun h => clear j (.tail _ m) ((Table.get_put_ne s.seen false ne).symm.trans h)
          obtain ⟨b,rest,back⟩ := finishMany (g := g) (n := n) (ds := ds) safe
            (fun cl j m => ih (Nat.le_of_succ_le_succ fuel) cl (sub m))
          refine ⟨⟨b.seen.put k true,k::b.finished⟩,?_,?_⟩
          · rw [visit.eq_def]
            dsimp only
            rw [seen]
            dsimp only
            rw [get,Option.bind_eq_bind,Option.bind_some]
            rw [rest]; rfl
          intro j h
          change (b.seen.put k true).get j = _ at h
          by_cases eq : j = k
          · subst j; rw [Table.get_put_same] at h; cases h
          rw [Table.get_put_ne _ _ eq] at h
          exact (Table.get_put_ne s.seen false eq).symm.trans (back j h)
    exact ih (Nat.le_trans (Nat.le_succ _) fuel) (fun j b => clear j (.tail _ b)) m

private theorem build {t : Edges} (nd : (ys.map Prod.fst).Nodup)
    (free : ∀ i ∈ ys.map Prod.fst, t.get i = none) :
    ∃ u, ys.foldlM (fun (t : Edges) (i,v) => do
      guard (t.get i).isNone; return t.put i v) t = some u := by
  induction ys generalizing t with
  | nil => exact ⟨_,rfl⟩
  | cons kv ys ih =>
    obtain ⟨i,v⟩ := kv
    rw [List.map_cons] at free nd
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u,run⟩ := ih (t := t.put i v) nd (fun j m =>
      (Table.get_put_ne t v (fun e : j = i => fresh (e ▸ m))).trans (free j (.tail _ m)))
    refine ⟨u,?_⟩
    rw [List.foldlM_cons]
    dsimp only
    rw [free i (.head _)]
    exact run

/-- Keeping the same functions while deleting call edges preserves the actual
bounded DFS check. The original finishing order supplies a depth bound. -/
theorem acyclic_subset (keys : ys.map Prod.fst = xs.map Prod.fst)
    (edges : ∀ k ds, (k,ds) ∈ xs → ∃ es, (k,es) ∈ ys ∧ es ⊆ ds)
    (ok : acyclic xs = true) : acyclic ys = true := by
  unfold acyclic at ok ⊢
  cases run : order xs with
  | none => rw [run] at ok; cases ok
  | some sorted =>
    obtain ⟨g,made,run⟩ := option_bind_some run
    obtain ⟨s,walk,_⟩ := option_bind_some run
    have start : Valid g {} := by
      refine ⟨.nil,?_⟩
      intro i
      change (Table.nil : Table Bool).get i = _ ↔ i ∈ ([] : List Nat)
      rw [nil_get]
      constructor <;> intro h <;> cases h
    obtain ⟨valid,_,all⟩ := many (f := visit g xs.length)
      (fun h r => visited _ h r) start walk
    obtain ⟨t,mt⟩ := build (ys := ys) (t := .nil)
      (keys.symm ▸ Table.make_keys_unique made) (fun i _ => nil_get i)
    change Table.make ys = some t at mt
    have weaken {ls} (ord : Ordered g ls) : Ordered t ls := by
      induction ord with
      | nil => exact .nil
      | cons _ fresh get sub ih =>
        obtain ⟨_,mem,le⟩ := edges _ _ ((Table.make_get_mem made _ _).mp get)
        exact .cons ih fresh ((Table.make_get_mem mt _ _).mpr mem) (le.trans sub)
    have ord := weaken valid.1
    have clear : ∀ i ∈ s.finished, (Table.nil : Table Bool).get i ≠ some false :=
      fun i _ h => by rw [nil_get] at h; cases h
    obtain ⟨u,walk',_⟩ := finishMany (s := {}) (ds := ys.map Prod.fst) (n := ys.length)
      (g := t) clear (fun cl i m => finish ord (ord.bound mt) cl
        ((valid.2 _).mp (all i (keys ▸ m))))
    rw [order,mt,Option.bind_eq_bind,Option.bind_some]
    rw [walk']; rfl

end CallGraph

namespace Simulation
open SoundnessControl

variable {p q : Prog} {types types' : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle}
  {limit : Nat} {s s' u u' : ConcState} {c : SchedChoice} {ev : ConcEvent}
  {t t' : ThreadState} {cs : List SchedChoice}

theorem consSchedule (choice : AdmissibleChoice p s c)
    (step : stepConc p types mmio ext limit s c = .ok u ev)
    (tail : AdmissibleSchedule p types mmio ext limit u cs) :
    AdmissibleSchedule p types mmio ext limit s (c::cs) := by
  intro pre d rest eq
  cases pre with
  | nil =>
    cases eq
    exact fun _ => choice
  | cons a pre =>
    rw [List.cons_append] at eq
    obtain ⟨rfl,split⟩ := List.cons.inj eq
    rw [runSteps,choice.1,step]
    exact tail pre d rest split

theorem tailSchedule (choice : AdmissibleChoice p s c)
    (step : stepConc p types mmio ext limit s c = .ok u ev)
    (ok : AdmissibleSchedule p types mmio ext limit s (c::cs)) :
    AdmissibleSchedule p types mmio ext limit u cs := by
  intro pre d rest eq
  have sub := ok (c::pre) d rest (by rw [eq]; rfl)
  rw [runSteps,choice.1,step] at sub
  exact sub

/-- The source may execute several steps for the same scheduler decision.
Every intermediate choice is justified in the state where it is used. -/
inductive Steps (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (c : SchedChoice) : ConcState → ConcState → Prop where
  | done {s : ConcState} : Steps p types mmio ext limit c s s
  | more {s u v : ConcState} {ev : ConcEvent} : AdmissibleChoice p s c →
      stepConc p types mmio ext limit s c = .ok u ev →
      Steps p types mmio ext limit c u v → Steps p types mmio ext limit c s v

theorem Steps.prepend (steps : Steps p types mmio ext limit c s u)
    (ok : AdmissibleSchedule p types mmio ext limit u cs) :
    ∃ ds, AdmissibleSchedule p types mmio ext limit s ds ∧
      runSteps p types mmio ext limit s ds = runSteps p types mmio ext limit u cs := by
  induction steps with
  | done => exact ⟨_,ok,rfl⟩
  | more choice step _ ih =>
    obtain ⟨ds,ad,eq⟩ := ih ok
    refine ⟨_,consSchedule choice step ad,?_⟩
    rw [runSteps,choice.1,step]
    exact eq

abbrev Pairing := ThreadState → ThreadState → Prop

/-- The continuation of a deleted instruction has to work for each result the
source can actually produce. This lets progress supply the result after another
thread has run, without evaluating an instruction in a speculative heap. -/
inductive Prefix (ww : WordWidth) (types : ProgTypes) (aligned : Pairing) : ThreadState → ThreadState → Prop where
  | ready {t t' : ThreadState} : aligned t t' → Prefix ww types aligned t t'
  | dead {t t' : ThreadState} {ft op args d e} :
      types.get t.funcId = some ft → t.expr = .step (.pure op args d) e →
      (∀ h v, Conc.evalPure ww ft h t args op = some v →
        Prefix ww types aligned (ThreadState.derived {t with expr := e} d v args) t') →
      Prefix ww types aligned t t'
  | prune {t t' : ThreadState} {ft k cond arms i e} :
      types.get t.funcId = some ft → t.expr = .branch cond arms →
      ConstantsAgree k ft t → selected k cond = some i → listGet arms i = some e →
      Prefix ww types aligned {t with expr := e} t' → Prefix ww types aligned t t'

structure ThreadPair (ww : WordWidth) (types : ProgTypes) (aligned : Pairing) (t t' : ThreadState) : Prop where
  tid : t.tid = t'.tid
  completed : t.completed = t'.completed
  joined : t.joined = t'.joined
  view : t.curView = t'.curView
  active : t.completed = none → t.joined = false → Prefix ww types aligned t t'

structure SimState (ww : WordWidth) (types : ProgTypes) (aligned : Pairing) (s s' : ConcState) : Prop where
  heap : s.heap = s'.heap
  status : s.status = s'.status
  tid : s.nextTid = s'.nextTid
  addr : s.nextAddr = s'.nextAddr
  caps : s.caps = s'.caps
  threads : ∀ i, Option.Rel (ThreadPair ww types aligned) (s.threads.find? i) (s'.threads.find? i)

variable {aligned : Pairing}

theorem SimState.outcome (sim : SimState ww types aligned s s') : s'.outcome = s.outcome := by
  rw [ConcState.outcome,ConcState.outcome,sim.status,sim.heap]

theorem SimState.replace (sim : SimState ww types aligned s s') {i}
    (find : s'.threads.find? i = some t') (pair : ThreadPair ww types aligned t t') :
    SimState ww types aligned (install s i t) s' := by
  refine ⟨sim.heap,sim.status,sim.tid,sim.addr,sim.caps,?_⟩
  intro j
  unfold install
  dsimp only
  by_cases eq : j = i
  · subst j
    rw [SortedMap.find?_insert_same,find]
    exact .some pair
  rw [SortedMap.find?_insert_ne _ _ eq]
  exact sim.threads j

theorem enabled (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    {ft} (ty : types.get t.funcId = some ft) :
    stepConc p types mmio ext limit s c =
      match Conc.transition p ft mmio ext limit s t c with
      | none => .stuck
      | some (s₁,v,a) => .ok (install s₁ c.tid v) ⟨c.tid,a⟩ := by
  obtain ⟨running,_,hit,tid,live,join,_⟩ := choice
  cases hit.symm.trans get
  rw [stepConc,running,hit]
  dsimp only
  rw [live,join,tid,show (c.tid != c.tid) = false from
    congrArg Bool.not (nat_beq_self _),ty]
  rfl

theorem Prefix.strip (pref : Prefix p.wordWidth types aligned t t')
    (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (sim : SimState p.wordWidth types aligned s s') (get : s.threads.find? c.tid = some t)
    (get' : s'.threads.find? c.tid = some t')
    (running : s.status = .running) (tid : t.tid = c.tid)
    (live : t.completed = none) (join : t.joined = false) (view : t.curView = t'.curView)
    (tid' : t'.tid = c.tid) (live' : t'.completed = none) (join' : t'.joined = false) :
    ∃ u v, Steps p types mmio ext limit c s u ∧ ConcStateWf p types u ∧
      SimState p.wordWidth types aligned u s' ∧ u.threads.find? c.tid = some v ∧ aligned v t' := by
  induction pref generalizing s with
  | ready h => exact ⟨_,_,.done,wf,sim,get,h⟩
  | @dead t t' ft op args d e ty expr cont ih =>
    have choice : AdmissibleChoice p s c := by
      refine ⟨running,t,get,tid,live,join,?_⟩
      rw [expr]; trivial
    obtain ⟨u,ev,step,next⟩ := stepConc_sound (mmio := mmio) (limit := limit) wf hext choice
    have eq := step
    rw [enabled choice get ty,Conc.transition,expr] at eq
    dsimp only at eq
    cases hv : Conc.evalPure p.wordWidth ft s.heap.raw t args op with
    | none => rw [hv] at eq; cases eq
    | some v =>
      rw [hv] at eq
      cases eq
      have pair : ThreadPair p.wordWidth types aligned (ThreadState.derived {t with expr := e} d v args) t' :=
        ⟨tid.trans tid'.symm,live.trans live'.symm,join.trans join'.symm,view,fun _ _ => cont _ _ hv⟩
      obtain ⟨_,_,steps,res⟩ := ih _ _ hv next (sim.replace get' pair)
        (SortedMap.find?_insert_same ..) get' running tid live join view tid' live' join'
      exact ⟨_,_,.more choice step steps,res⟩
  | @prune t t' ft k cond arms i e ty expr ok sel arm sub ih =>
    have choice : AdmissibleChoice p s c := by
      refine ⟨running,t,get,tid,live,join,?_⟩
      rw [expr]; trivial
    obtain ⟨u,ev,step,next⟩ := stepConc_sound (mmio := mmio) (limit := limit) wf hext choice
    have eq := step
    rw [enabled choice get ty,Conc.transition,expr] at eq
    dsimp only at eq
    rw [selected_sound ok sel p c s,Option.bind_eq_bind,Option.bind_some] at eq
    dsimp only at eq
    rw [arm] at eq
    cases eq
    have pair : ThreadPair p.wordWidth types aligned {t with expr := e} t' :=
      ⟨tid.trans tid'.symm,live.trans live'.symm,join.trans join'.symm,view,fun _ _ => sub⟩
    obtain ⟨_,_,steps,res⟩ := ih next (sim.replace get' pair)
      (SortedMap.find?_insert_same ..) get' running tid live join view tid' live' join'
    exact ⟨_,_,.more choice step steps,res⟩

def HeadStep (p q : Prog) (types types' : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (aligned : Pairing) : Prop :=
  ∀ {s s' c t t'}, ConcStateWf p types s → SimState p.wordWidth types aligned s s' →
    AdmissibleChoice q s' c → s.threads.find? c.tid = some t →
    s'.threads.find? c.tid = some t' → aligned t t' →
    AdmissibleChoice p s c ∧
    ∀ {u ev}, stepConc p types mmio ext limit s c = .ok u ev →
      ∃ u' ev', stepConc q types' mmio ext limit s' c = .ok u' ev' ∧ SimState p.wordWidth types aligned u u'

theorem Steps.trans (a : Steps p types mmio ext limit c s u)
    (b : Steps p types mmio ext limit c u u') : Steps p types mmio ext limit c s u' := by
  induction a with
  | done => exact b
  | more choice step _ ih => exact .more choice step (ih b)

theorem matchChoice (head : HeadStep p q types types' mmio ext limit aligned)
    (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (sim : SimState p.wordWidth types aligned s s') (choice : AdmissibleChoice q s' c) :
    ∃ u u' ev, Steps p types mmio ext limit c s u ∧ ConcStateWf p types u ∧
      stepConc q types' mmio ext limit s' c = .ok u' ev ∧ SimState p.wordWidth types aligned u u' := by
  obtain ⟨running,t',get',tid',live',join',_⟩ := (show AdmissibleChoice q s' c from choice)
  have pair := sim.threads c.tid
  rw [get'] at pair
  cases get : s.threads.find? c.tid <;> rw [get] at pair
  · cases pair
  cases pair with
  | some rel =>
    have live := rel.completed.trans live'
    have join := rel.joined.trans join'
    obtain ⟨v,t,steps,wf',mid,find,h⟩ := (rel.active live join).strip
      (limit := limit) (mmio := mmio) wf hext sim get get' (sim.status.trans running)
      (rel.tid.trans tid') live join rel.view tid' live' join'
    obtain ⟨ad,matchStep⟩ := head wf' mid choice find get' h
    obtain ⟨u,ev,step,next⟩ := stepConc_sound (limit := limit) (mmio := mmio) wf' hext ad
    obtain ⟨u',ev',step',sim'⟩ := matchStep step
    refine ⟨u,u',ev',?_,next,step',sim'⟩
    exact steps.trans (.more ad step .done)

theorem schedules (head : HeadStep p q types types' mmio ext limit aligned)
    (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (sim : SimState p.wordWidth types aligned s s') (cs' : List SchedChoice)
    (sched' : AdmissibleSchedule q types' mmio ext limit s' cs') :
    ∃ cs, AdmissibleSchedule p types mmio ext limit s cs ∧
      (runSteps q types' mmio ext limit s' cs').outcome =
        (runSteps p types mmio ext limit s cs).outcome := by
  have empty (z) : AdmissibleSchedule p types mmio ext limit z [] := by
    intro pre d rest eq
    cases pre <;> cases eq
  induction cs' generalizing s s' with
  | nil => exact ⟨[],empty _,sim.outcome⟩
  | cons c cs ih =>
    cases status : s'.status with
    | running =>
      have choice := sched' [] c cs rfl status
      obtain ⟨u,u',ev,steps,next,step,rel⟩ := matchChoice head wf hext sim choice
      obtain ⟨_,ad,eq⟩ := ih next rel (tailSchedule choice step sched')
      obtain ⟨ds,ok,same⟩ := steps.prepend ad
      refine ⟨ds,ok,?_⟩
      rw [same,runSteps,status,step]
      exact eq
    | _ =>
      refine ⟨[],empty _,?_⟩
      rw [runSteps.eq_2,status]
      exact sim.outcome

end Simulation

namespace Preservation
open Verify

def ConstantTypes (k : Constants) (x : Ctx) : Prop :=
  ∀ r w v, k.get r = some (w,v) → x.val r = some (.bits (.int w))

variable {p : Env} {ρ st : Renaming} {x x' y y' : Ctx} {k : Constants} {live : Registers}

def scopes (ρ : Renaming) (s : NomScope) : NomScope :=
  {s with noms := {s.noms with pack := s.noms.pack.map ρ.pMap}}

def ports (ρ : Renaming) (a : Verify.Ports) : Verify.Ports :=
  {a with vs := a.vs.map ρ.val, cs := a.cs.map ρ.cap, ex := ρ.quant a.ex}

structure Counters (st : Renaming) (x : Ctx) : Prop where
  vs : x.vs.size = st.vs.next
  cs : x.cs.size = st.cs.next
  ps : x.nextPack = st.ps.next

structure Post (st : Renaming) (y y' : Ctx) : Prop extends Counters st y' where
  calls : y'.calls ⊆ y.calls

/-- Suspended calls retain their instantiation as the ambient scope grows. -/
def HandleOK (p : Env) (s : NomScope) : C → Prop
  | .threadHandle _ fn σ => ∃ g, p.functions.get fn = some g ∧ instantiates s g.quant σ = true
  | _ => True

theorem HandleOK.valid {s c} (ok : validC p s c = true) : HandleOK p s c := by
  cases c <;> try trivial
  case threadHandle h fn σ =>
    have hit := (Bool.and_eq_true_iff.mp ok).2
    dsimp only at hit
    cases get : p.functions.get fn <;> rw [get] at hit
    · cases hit
    exact ⟨_,get,hit⟩

theorem HandleOK.widen {s u c} (ok : HandleOK p s c)
    (wide : SoundnessMemPack.Opening.Wider s u) : HandleOK p u c := by
  cases c <;> try trivial
  case threadHandle =>
    obtain ⟨g,hit,inst⟩ := ok
    refine ⟨g,hit,?_⟩
    simp only [instantiates,Bool.and_eq_true] at inst ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,a⟩,b⟩,d⟩,e⟩,f⟩,h⟩,i⟩,j⟩,k⟩ := inst
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨SoundnessControl.Output.widerSub wide cl,a⟩,b⟩,d⟩,e⟩,f⟩,h⟩,i⟩,j⟩,k⟩

/-- Only the surviving reads require a corresponding value. The source must
still track all constants, including those used exclusively by folding. -/
structure CtxRel (p : Env) (ρ st : Renaming) (k : Constants) (live : Registers) (x x' : Ctx)
    : Prop extends Post st x x' where
  known : ConstantTypes k x
  vals : ∀ i, live.get i = some () → ∀ v, x.val i = some v → x'.val (ρ.vMap i) = some (ρ.val v)
  caps : ∀ i c, x.cap i = some c → x'.cap (ρ.cMap i) = some (ρ.cap c)
  names : x'.names = scopes ρ x.names
  stack : x'.stackPos = x.stackPos
  nonempty : x'.nonempty = x.nonempty
  joins : ∀ j, x'.joins.get j = (x.joins.get j).map (ports ρ)
  loop : x'.loop = x.loop.map (ports ρ)
  count : x'.live = x.live
  top : x'.top = x.top.map ρ.cMap
  floor : x'.floor ≤ x'.cs.size
  handles : ∀ i c, x.cap i = some c → HandleOK p x.names c

theorem Counters.unwind (h : Counters st y') (s prev) :
    Counters st (y'.unwind s prev) := by
  have sizes (es : List Edit) (a : Ctx.Arrays) :
      (es.foldl Ctx.restore a).1.size = a.1.size ∧ (es.foldl Ctx.restore a).2.size = a.2.size := by
    induction es generalizing a with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      cases e <;> simp only [Ctx.restore,Array.size_setIfInBounds,and_self]
  exact ⟨(sizes y'.undo y'.arrays).1.trans h.vs,(sizes y'.undo y'.arrays).2.trans h.cs,h.ps⟩

/-- Restoration of the arrays is a property of each verifier run separately.
No equality of the terminal scopes is needed. -/
theorem CtxRel.unwind {st'} (pre : CtxRel p ρ st k live x x') (post : Post st' y y')
    (left : Ctx.Extends x.arrays (y.unwind x.toScope x.undo).arrays)
    (right : Ctx.Extends x'.arrays (y'.unwind x'.toScope x'.undo).arrays) :
    CtxRel p ρ st' k live (y.unwind x.toScope x.undo) (y'.unwind x'.toScope x'.undo) := by
  have capEq {a b : Ctx} (ext : Ctx.Extends a.arrays (b.unwind a.toScope a.undo).arrays) (i) :
      (b.unwind a.toScope a.undo).cap i = a.cap i := by
    change (if i < a.floor then none else (b.unwind a.toScope a.undo).arrays.2.getD i none) = _
    rw [ext.caps]; rfl
  refine ⟨⟨post.toCounters.unwind _ _,post.calls⟩,?_,?_,?_,pre.names,pre.stack,pre.nonempty,
    pre.joins,pre.loop,pre.count,pre.top,Nat.le_trans pre.floor right.cs,fun i c get => pre.handles i c ((capEq left _).symm.trans get)⟩
  · exact fun i w v get => (left.vals i).trans (pre.known i w v get)
  · exact fun i used v get =>
      (right.vals _).trans (pre.vals i used v ((left.vals i).symm.trans get))
  · intro i c get
    rw [capEq right]
    exact pre.caps i c ((capEq left _).symm.trans get)

theorem CtxRel.join {st' j a} (pre : CtxRel p ρ st k live x x') (post : Post st' y y')
    (left : Ctx.Extends x.arrays (y.unwind x.toScope x.undo).arrays)
    (right : Ctx.Extends x'.arrays (y'.unwind x'.toScope x'.undo).arrays) :
    CtxRel p ρ st' k live
      (y.unwind {x.toScope with joins := x.joins.put j a} x.undo)
      (y'.unwind {x'.toScope with joins := x'.joins.put j (ports ρ a)} x'.undo) := by
  have h := pre.unwind post left right
  refine ⟨⟨⟨h.vs,h.cs,h.ps⟩,h.calls⟩,(fun i => h.known i),h.vals,h.caps,h.names,h.stack,h.nonempty,?_,h.loop,h.count,h.top,h.floor,h.handles⟩
  intro i
  change (x'.joins.put j _).get i = ((x.joins.put j a).get i).map _
  by_cases eq : i = j
  · subst i
    rw [Table.get_put_same,Table.get_put_same]; rfl
  rw [Table.get_put_ne _ _ eq,Table.get_put_ne _ _ eq,pre.joins]

theorem pureBits {op args t} (run : pureType p x op args = some t) : ∃ b, t = .bits b := by
  cases op <;> unfold pureType at run
  case simd =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact ⟨_,rfl⟩
  case const | divNz =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ⟨_,rfl⟩
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    all_goals
      first
      | (cases run <;> exact ⟨_,rfl⟩)
      | (obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ⟨_,rfl⟩)
      | (dsimp only at run; split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;>
          cases eq <;> exact ⟨_,rfl⟩)

theorem foldType {op args w v t} (ok : ConstantTypes k x)
    (fold : foldValue p.wordWidth k op args = some (w,v)) (run : pureType p x op args = some t) :
    t = .bits (.int w) := by
  replace fold := (foldValue_inv fold).1
  unfold foldCandidate at fold
  split at fold
  · cases fold; obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; rfl
  · obtain ⟨⟨_,_⟩,ga,eq⟩ := option_bind_some fold
    dsimp only at eq; split at eq <;> cases eq
    unfold pureType at run
    rw [Verify.mapM_cons,ok _ _ _ ga] at run
    obtain ⟨_,_,eq⟩ := option_bind_some (show (guard _ >>= _) = some t from run); cases eq; rfl
  · rename_i u a
    obtain ⟨⟨_,_⟩,ga,eq⟩ := option_bind_some fold
    cases eq
    unfold pureType at run
    rw [Verify.mapM_cons,ok _ _ _ ga] at run
    simp only [Option.bind_eq_bind,Option.bind_some,List.mapM_nil,pure] at run
    cases u <;> obtain ⟨_,_,eq⟩ := option_bind_some (show (guard _ >>= _) = some t from run) <;>
      cases eq <;> rfl
  · obtain ⟨⟨_,_⟩,ga,fold⟩ := option_bind_some fold
    obtain ⟨⟨_,_⟩,gb,eq⟩ := option_bind_some fold
    cases eq
    unfold pureType at run
    rw [Verify.mapM_cons,Verify.mapM_cons,ok _ _ _ ga,ok _ _ _ gb] at run
    simp only [Option.bind_eq_bind,Option.bind_some,List.mapM_nil,pure] at run
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq; rfl
  · obtain ⟨⟨_,_⟩,gc,fold⟩ := option_bind_some fold
    obtain ⟨⟨_,_⟩,ga,fold⟩ := option_bind_some fold
    obtain ⟨⟨_,_⟩,gb,eq⟩ := option_bind_some fold
    cases eq
    unfold pureType at run
    rw [Verify.mapM_cons,Verify.mapM_cons,Verify.mapM_cons,
      ok _ _ _ gc,ok _ _ _ ga,ok _ _ _ gb] at run
    simp only [Option.bind_eq_bind,Option.bind_some,List.mapM_nil,pure] at run
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq; rfl
  · cases fold

variable {env : Env} {f : Func} {ft : FuncTypes}

theorem CtxRel.extendSource (pre : CtxRel p ρ st k live x x')
    (ext : Ctx.Extends x.arrays y.arrays) (scope : y.toScope = x.toScope)
    (calls : x.calls ⊆ y.calls) : CtxRel p ρ st k live y x' := by
  have cap (i) : y.cap i = x.cap i := by
    change (if i < y.toScope.floor then none else y.arrays.2.getD i none) = _
    rw [scope,ext.caps]; rfl
  refine ⟨⟨pre.toCounters,pre.calls.trans calls⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,pre.floor,?_⟩
  · exact fun i w v get => (ext.vals i).trans (pre.known i w v get)
  · exact fun i used v get => pre.vals i used v ((ext.vals i).symm.trans get)
  · exact fun i c get => pre.caps i c ((cap i).symm.trans get)
  all_goals rw [scope]
  · exact pre.names
  · exact pre.stack
  · exact pre.nonempty
  · exact pre.joins
  · exact pre.loop
  · exact pre.count
  · exact pre.top
  · exact fun i c get => pre.handles i c ((cap i).symm.trans get)

def ArmCheck (env : Env) (f : Func) (ft : FuncTypes) (x y : Ctx) (e : Expr) :=
  ∃ a b, Ctx.Extends x.arrays a.arrays ∧ a.toScope = x.toScope ∧ x.calls ⊆ a.calls ∧
    TypeReplay.CheckedExpr env f ft a e ∧ verifyExpr env f a e = some b ∧ b.calls ⊆ y.calls

private theorem ArmCheck.before {z e} (a : ArmCheck env f ft y z e)
    (ext : Ctx.Extends x.arrays y.arrays) (scope : y.toScope = x.toScope)
    (calls : x.calls ⊆ y.calls) : ArmCheck env f ft x z e := by
  obtain ⟨_,_,more,sc,cs,rest⟩ := a
  exact ⟨_,_,ext.trans more,sc.trans scope,calls.trans cs,rest⟩

private theorem emptyArms {es : List Expr} {n i e}
    (tr : TypeReplay.CheckedArms env f ft x es (List.replicate n {}))
    (run : verifyArms env f x es (List.replicate n {}) = some y)
    (hit : listGet es i = some e) : ArmCheck env f ft x y e := by
  induction es generalizing x n i with
  | nil => cases i <;> cases hit
  | cons a es ih =>
    cases n with
    | zero => cases tr
    | succ n =>
      rw [List.replicate_succ] at run tr
      cases tr with
      | @cons _ _ _ _ _ z b _ act body check tail =>
        have eq : z = {x with undo := []} := Option.some.inj act.symm
        subst z
        rw [verifyArms,act,Option.bind_eq_bind,Option.bind_some,check] at run
        cases i with
        | zero =>
          cases hit
          exact ⟨{x with undo := []},b,.refl _,rfl,fun {_} m => m,body,check,
            (by have cs := Dense.armCalls (x := b.unwind x.toScope x.undo) (es := es)
                  (ls := List.replicate n {}) run
                exact cs)⟩
        | succ i =>
          have recd : Ctx.Recorded x b.arrays b.undo :=
            SoundnessControl.Checkpoint.recordExpr a (t := x) (x := {x with undo := []}) Ctx.Recorded.start check
          exact (ih tail run hit).before (recd.restore_all (.refl _)) rfl (by have cs := Dense.calls check; exact cs)

private theorem reserveEmpty (x : Ctx) (n : Nat) :
    (List.replicate n ({} : Arm)).foldlM reserve x = some x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldlM_cons]
    exact ih

private theorem nzCheck {d i es e}
    (tr : TypeReplay.CheckedExpr env f ft x (.branch (.brNz i d) es))
    (run : verifyExpr env f x (.branch (.brNz i d) es) = some y)
    {w} (int : x.val i = some (.bits (.int w))) (hit : listGet es 1 = some e) :
    ArmCheck env f ft x y e := by
  obtain ⟨_,_,u,nar,_,rs,_,arms⟩ := tr.branch_inv
  rw [verifyExpr,nar,Option.bind_eq_bind,Option.bind_some] at run
  dsimp only at run
  rw [rs] at run
  rw [narrow,int] at nar
  dsimp only [Option.bind_eq_bind,Option.bind_some] at nar
  obtain ⟨_,_,nar⟩ := option_bind_some nar
  cases nar
  rw [List.foldlM_cons] at rs
  obtain ⟨v,res,rest⟩ := option_bind_some rs
  have eq : v = u := Option.some.inj rest
  subst v
  obtain ⟨ext,sc,_,_⟩ := reserve_inv res
  have space : u.vs[d]? = some none ∧ u.calls = x.calls := by
    unfold reserve at res
    dsimp only at res
    obtain ⟨_,_,res⟩ := option_bind_some res
    obtain ⟨_,vs,res⟩ := option_bind_some res
    obtain ⟨_,cs,res⟩ := option_bind_some res
    cases cs; cases res
    exact ⟨(SoundnessControl.Checkpoint.reserveBlank vs).1.2 d (.head _),rfl⟩
  cases arms with
  | @cons _ first _ _ _ a b _ act _ check tail =>
    have eq : a = {u with vs := u.vs.setIfInBounds d (some .nz), undo := [.val d]} :=
      Option.some.inj act.symm
    subst a
    have recd : Ctx.Recorded u b.arrays b.undo := by
      apply SoundnessControl.Checkpoint.recordExpr first _ check
      obtain ⟨lt,atD⟩ := Array.getElem?_eq_some_iff.mp space.1
      apply Ctx.Recorded.val Ctx.Recorded.start
      · change d < (u.vs.setIfInBounds d _).size
        rw [Array.size_setIfInBounds]; exact lt
      have undo : (u.vs.setIfInBounds d (some .nz)).setIfInBounds d none = u.vs := by
        apply Array.ext (by rw [Array.size_setIfInBounds,Array.size_setIfInBounds])
        intro j l r
        apply Option.some.inj
        rw [← Array.getElem?_eq_getElem l,← Array.getElem?_eq_getElem r,
          Array.getElem?_setIfInBounds,Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
        by_cases eq : d = j
        · subst j; rw [ite_eq_left rfl,ite_eq_left r,space.1]
        rw [ite_eq_right eq,ite_eq_right eq]
      dsimp only [Ctx.restore,Ctx.arrays]
      rw [undo]
      exact .refl _
    change verifyArms env f u _ _ = some y at run
    rw [verifyArms,act,Option.bind_eq_bind,Option.bind_some,check] at run
    have a := emptyArms (n := 1) (i := 0) (e := e) tail run hit
    exact a.before (ext.trans (recd.restore_all (.refl _))) sc
      (by rw [← space.2]; have cs := Dense.calls check; exact cs)

theorem selectedArm {cond es i e}
    (tr : TypeReplay.CheckedExpr env f ft x (.branch cond es))
    (run : verifyExpr env f x (.branch cond es) = some y)
    (ok : ConstantTypes k x) (sel : selected k cond = some i) (hit : listGet es i = some e) :
    ArmCheck env f ft x y e := by
  unfold selected at sel
  split at sel
  · obtain ⟨⟨_,_⟩,get,sel⟩ := option_bind_some sel
    cases sel
    obtain ⟨_,_,u,nar,_,rs,_,arms⟩ := tr.branch_inv
    rw [verifyExpr,nar,Option.bind_eq_bind,Option.bind_some] at run
    dsimp only at run
    rw [rs] at run
    rw [narrow,ok _ _ _ get,Option.bind_eq_bind,Option.bind_some] at nar
    obtain ⟨_,_,eq⟩ := option_bind_some nar
    cases eq
    rw [reserveEmpty] at rs
    cases rs
    apply emptyArms arms _ hit
    exact run
  · obtain ⟨⟨_,_⟩,get,sel⟩ := option_bind_some sel
    obtain ⟨_,_,sel⟩ := option_bind_some sel
    cases sel
    exact nzCheck tr run (ok _ _ _ get) hit
  · cases sel

/-- Pruning uses the verifier trace of the selected arm. The arm is entered
with the old live scope and can end in any scope. Calls before and after the
arm are framed by the monotone call accumulator. -/
theorem CtxRel.prune {cond es i e} (pre : CtxRel p ρ st k live x x')
    (tr : TypeReplay.CheckedExpr env f ft x (.branch cond es))
    (run : verifyExpr env f x (.branch cond es) = some y)
    (sel : selected k cond = some i) (hit : listGet es i = some e) :
    ∃ (a b : Ctx), a.names = x.names ∧ CtxRel p ρ st k live a x' ∧ TypeReplay.CheckedExpr env f ft a e ∧
      verifyExpr env f a e = some b ∧ ∀ st' b', Post st' b b' → Post st' y b' := by
  obtain ⟨a,b,ext,scope,cs,checked,sub,back⟩ := selectedArm tr run pre.known sel hit
  exact ⟨a,b,congrArg Scope.names scope,pre.extendSource ext scope cs,checked,sub,
    fun _ _ post => ⟨post.toCounters,post.calls.trans back⟩⟩

theorem ConstantTypes.keep {d v} (ok : ConstantTypes k x) (bind : x.bindV d v = some y) :
    ConstantTypes k y := by
  intro i w n get
  have ty := ok i w n get
  have ne : i ≠ d := by
    intro e
    rw [e,(Ctx.bindV_inv bind).1,Ctx.val,Array.getD,dite_eq_right (Nat.lt_irrefl _)] at ty
    cases ty
  exact (Ctx.bindV_val_ne bind ne).trans ty

theorem ConstantTypes.put {d w n} (ok : ConstantTypes k x)
    (bind : x.bindV d (.bits (.int w)) = some y) : ConstantTypes (k.put d (w,n)) y := by
  intro i z m get
  by_cases eq : i = d
  · subst i; rw [Table.get_put_same] at get
    cases get
    exact Ctx.bindV_val_same bind
  rw [Table.get_put_ne _ _ eq] at get
  exact ok.keep bind i z m get

def update (ww : WordWidth) (k : Constants) (op : PureOp) (args : List VReg) (d : VReg) : Constants :=
  match foldValue ww k op args with
  | none => k
  | some p => k.put d p

theorem ConstantTypes.after {op args d t} (ok : ConstantTypes k x)
    (ty : pureType p x op args = some t) (bind : x.bindV d t = some y) :
    ConstantTypes (update p.wordWidth k op args d) y := by
  unfold update
  split
  · exact ok.keep bind
  · rename_i p h
    obtain ⟨w,n⟩ := p
    rw [foldType ok h ty] at bind
    exact ok.put bind

/-- A deleted pure binding cannot contribute an interval fact to a later
protected argument check, since pure results are always bit representations. -/
theorem CtxRel.delete {op args d} (pre : CtxRel p ρ st k live x x')
    (run : step p x (.pure op args d) = some y) (dead : live.get d = none) :
    CtxRel p ρ st (update p.wordWidth k op args d) live y x' := by
  obtain ⟨t,ty,bind⟩ := option_bind_some run
  have known := pre.known.after ty bind
  have vals : ∀ i, live.get i = some () → ∀ v, y.val i = some v →
      x'.val (ρ.vMap i) = some (ρ.val v) := by
    intro i used v get
    have ne : i ≠ d := by intro e; rw [e,dead] at used; cases used
    exact pre.vals i used v ((Ctx.bindV_val_ne bind ne).symm.trans get)
  obtain ⟨b,rfl⟩ := pureBits ty
  obtain ⟨_,_,out⟩ := option_bind_some bind
  cases out
  exact ⟨⟨pre.toCounters,pre.calls⟩,known,vals,pre.caps,pre.names,pre.stack,pre.nonempty,
    pre.joins,pre.loop,pre.count,pre.top,pre.floor,pre.handles⟩

def Reads (live : Registers) (rs : List VReg) := ∀ i ∈ rs, live.get i = some ()

theorem mark_spec (live : Registers) (rs : List VReg) :
    Reads (mark live rs) rs ∧ ∀ i, live.get i = some () → (mark live rs).get i = some () := by
  induction rs generalizing live with
  | nil => exact ⟨(fun _ m => nomatch m),fun _ h => h⟩
  | cons r rs ih =>
    obtain ⟨read,keep⟩ := ih (live.put r ())
    constructor
    · intro i m
      cases m with
      | head => exact keep r (Table.get_put_same ..)
      | tail _ m => exact read i m
    intro i h
    apply keep
    by_cases eq : i = r
    · subst i; exact Table.get_put_same ..
    rw [Table.get_put_ne _ _ eq,h]

theorem CtxRel.unmark {rs} (pre : CtxRel p ρ st k (mark live rs) x x') :
    CtxRel p ρ st k live x x' :=
  {pre with vals := fun i m => pre.vals i ((mark_spec live rs).2 i m)}

theorem CtxRel.isV {i v} (pre : CtxRel p ρ st k live x x')
    (used : live.get i = some ()) (ok : x.isV i v = true) :
    x'.isV (ρ.vMap i) (ρ.val v) = true :=
  decide_eq_true (pre.vals i used v (of_decide_eq_true ok))

theorem CtxRel.has {i c} (pre : CtxRel p ρ st k live x x') (ok : x.has i c = true) :
    x'.has (ρ.cMap i) (ρ.cap c) = true :=
  decide_eq_true (pre.caps i c (of_decide_eq_true ok))

theorem CtxRel.feat {i feat} (pre : CtxRel p ρ st k live x x')
    (ok : x.feat i feat = true) : x'.feat (i.map ρ.cMap) feat = true := by
  cases i <;> cases feat <;> first | rfl | cases ok | exact pre.has ok

theorem CtxRel.args {rs ts} (pre : CtxRel p ρ st k live x x') (used : Reads live rs)
    (ok : x.args rs ts = true) : x'.args (rs.map ρ.vMap) (ts.map ρ.val) = true := by
  unfold Ctx.args at ok ⊢
  rw [List.length_map,List.length_map,List.zip_map]
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨len,?_⟩
  clear len ok
  induction rs generalizing ts with
  | nil => rfl
  | cons r rs ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [List.zip_cons_cons,List.all_cons] at all
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
      rw [List.zip_cons_cons,List.map_cons,List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨pre.isV (used _ (.head _)) a,
        ih (fun i m => used i (.tail _ m)) b⟩

theorem CtxRel.valList {rs ts} (pre : CtxRel p ρ st k live x x') (used : Reads live rs)
    (ok : rs.mapM x.val = some ts) : (rs.map ρ.vMap).mapM x'.val = some (ts.map ρ.val) := by
  induction rs generalizing ts with
  | nil => cases ok; rfl
  | cons r rs ih =>
    rw [Verify.mapM_cons] at ok
    obtain ⟨_,head,more⟩ := option_bind_some ok
    obtain ⟨_,tail,eq⟩ := option_bind_some more
    cases eq
    rw [List.map_cons,Verify.mapM_cons,pre.vals r (used _ (.head _)) _ head,
      ih (fun i m => used i (.tail _ m)) tail]
    rfl

private theorem guardThen {α : Type} {a b : Bool} {v : α}
    (h : a = true → b = true) :
    ∀ z, ((guard a : Option Unit) >>= fun _ => some v) = some z →
      ((guard b : Option Unit) >>= fun _ => some v) = some z := by
  intro z run
  obtain ⟨_,g,eq⟩ := option_bind_some run
  rw [h (SoundnessControl.passed g)]
  exact eq

theorem CtxRel.features {cs fs} (pre : CtxRel p ρ st k live x x')
    (ok : checkFeatures x.cap cs fs = true) :
    checkFeatures x'.cap (cs.map ρ.cMap) fs = true := by
  induction cs generalizing fs with
  | nil => cases fs <;> exact ok
  | cons c cs ih =>
    cases fs with
    | nil => cases ok
    | cons f fs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨pre.has (c := .feat f) head,ih tail⟩

theorem CtxRel.simd {rs op i v} (pre : CtxRel p ρ st k live x x') (used : Reads live rs)
    (ok : Verify.simd p x rs op i = some v) :
    Verify.simd p x' (rs.map ρ.vMap) op (i.map ρ.cMap) = some v := by
  unfold Verify.simd at ok ⊢
  obtain ⟨_,g,ok⟩ := option_bind_some ok
  dsimp only
  rw [pre.features (SoundnessControl.passed g)]
  cases op <;> refine guardThen ?_ _ ok
  all_goals first
    | exact fun a => pre.args used a
    | exact fun a => Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp a).1,
        pre.args used (Bool.and_eq_true_iff.mp a).2⟩

theorem CtxRel.pureType {rs op v} (pre : CtxRel p ρ st k live x x') (used : Reads live rs)
    (ok : Verify.pureType p x op rs = some v) :
    Verify.pureType p x' (ρ.pureOp op) (rs.map ρ.vMap) = some v := by
  cases op
  case const =>
    cases rs with
    | nil => exact ok
    | cons => cases ok
  case simd =>
    obtain ⟨_,gd,run⟩ := option_bind_some ok
    rw [Renaming.pureOp,Verify.pureType,SoundnessControl.passed gd]; exact pre.simd used run
  case divNz => exact guardThen (fun a => pre.args used a) _ ok
  all_goals
    unfold Renaming.pureOp Verify.pureType at *
    dsimp only at *
    obtain ⟨ts,vals,ok⟩ := option_bind_some ok
    rw [pre.valList used vals,Option.bind_eq_bind,Option.bind_some]
    split at ok <;> try contradiction
    all_goals subst_vars; try exact ok
    all_goals
      first
      | obtain rfl := PureOp.unop.inj (by assumption); exact ok
      | obtain rfl := PureOp.select.inj (by assumption); exact ok

theorem CtxRel.bindV {d v} (pre : CtxRel p ρ st k live x x')
    (fresh : ρ.vMap d = st.vs.next) (bind : x.bindV d v = some y) :
    ∃ z, x'.bindV (ρ.vMap d) (ρ.val v) = some z ∧
      CtxRel p ρ {st with vs := st.vs.bind d} k live y z := by
  have success : ∃ z, x'.bindV (ρ.vMap d) (ρ.val v) = some z := by
    unfold Ctx.bindV
    rw [fresh,pre.vs,nat_beq_self]
    exact ⟨_,rfl⟩
  obtain ⟨z,bind'⟩ := success
  have vals : ∀ i, live.get i = some () → ∀ t, y.val i = some t →
      z.val (ρ.vMap i) = some (ρ.val t) := by
    intro i used t get
    by_cases eq : i = d
    · subst i
      cases (Ctx.bindV_val_same bind).symm.trans get
      exact Ctx.bindV_val_same bind'
    have ne : ρ.vMap i ≠ ρ.vMap d := fun h => eq (ρ.vs.injective h)
    rw [Ctx.bindV_val_ne bind' ne]
    exact pre.vals i used t ((Ctx.bindV_val_ne bind eq).symm.trans get)
  have size := (Ctx.bindV_size bind').trans (congrArg Nat.succ pre.vs)
  have known := pre.known.keep bind
  refine ⟨_,bind',?_⟩
  obtain ⟨_,_,a⟩ := option_bind_some bind
  obtain ⟨_,_,b⟩ := option_bind_some bind'
  cases a; cases b
  refine ⟨⟨⟨size,pre.cs,pre.ps⟩,pre.calls⟩,known,vals,pre.caps,pre.names,pre.stack,?_,
    pre.joins,pre.loop,pre.count,pre.top,pre.floor,pre.handles⟩
  dsimp only
  rw [pre.nonempty]
  cases v <;> rfl

def propagate (ww : WordWidth) (k : Constants) (op : PureOp) (args : List VReg) (d : VReg) : Instr :=
  match foldValue ww k op args with
  | none => .pure op args d
  | some (w,v) => .pure (.const w v) [] d

private theorem pureType_wordWidth {e1 e2 : Env} (h : e1.wordWidth = e2.wordWidth)
    (x : Ctx) (op : PureOp) (args : List Nat) :
    Verify.pureType e1 x op args = Verify.pureType e2 x op args := by
  obtain ⟨p1, _, _, _, _, _, _, _⟩ := e1
  obtain ⟨p2, _, _, _, _, _, _, _⟩ := e2
  cases p1; cases p2
  dsimp only at h
  subst h
  unfold Verify.pureType Verify.simd Verify.Env.word
  rfl

theorem CtxRel.retain {op args d} {env' : Env}
    (width : env'.wordWidth = p.wordWidth)
    (pre : CtxRel p ρ st k (mark live (Passes.Ports.instr (propagate p.wordWidth k op args d)).reads) x x')
    (fresh : ρ.vMap d = st.vs.next) (run : step p x (.pure op args d) = some y) :
    ∃ z, step env' x' (ρ.instr (propagate p.wordWidth k op args d)) = some z ∧
      CtxRel p ρ {st with vs := st.vs.bind d} (update p.wordWidth k op args d) live y z := by
  obtain ⟨t,ty,bind⟩ := option_bind_some run
  have known := pre.known.after ty bind
  obtain ⟨z,b,rel⟩ := pre.unmark.bindV fresh bind
  refine ⟨z,?_,{rel with known := known}⟩
  obtain ⟨rep,rfl⟩ := pureBits ty
  unfold propagate at pre ⊢
  cases h : foldValue p.wordWidth k op args with
  | none =>
    rw [h] at pre
    have same := pre.pureType (mark_spec live args).1 ty
    have eq := pureType_wordWidth width x' (ρ.pureOp op) (args.map ρ.vMap)
    rw [Renaming.instr,step,eq,same]
    exact b
  | some p =>
    obtain ⟨w,v⟩ := p
    have eq := foldType pre.known h ty
    cases eq
    have allowed := (foldValue_inv h).2
    rw [Renaming.instr,show ρ.pureOp (.const w v) = .const w v by rfl,step,Verify.pureType,width]
    rw [WordWidth.admitsBits,allowed]; exact b

end Preservation

namespace Layout

/-- Lists of binders in verifier order. Reads play no role in this view. -/
structure Binders where
  vs : List Nat
  cs : List Nat
  ps : List Nat

namespace Binders
def ofPorts (p : Ports) : Binders := ⟨p.vals,p.caps,p.packs⟩
def empty : Binders := ⟨[],[],[]⟩
def append (a b : Binders) : Binders := ⟨a.vs ++ b.vs,a.cs ++ b.cs,a.ps ++ b.ps⟩
def run (a : Binders) (s : Renaming) := s.bind ⟨[],a.vs,a.cs,a.ps⟩

structure Sub (a b : Binders) : Prop where
  vs : a.vs.Sublist b.vs
  cs : a.cs.Sublist b.cs
  ps : a.ps.Sublist b.ps

variable {a b d e : Binders}

theorem Sub.refl (a) : Sub a a := ⟨.refl _,.refl _,.refl _⟩
theorem Sub.trans (h : Sub a b) (g : Sub b d) : Sub a d :=
  ⟨h.vs.trans g.vs,h.cs.trans g.cs,h.ps.trans g.ps⟩
theorem Sub.both (h : Sub a b) (g : Sub d e) : Sub (a.append d) (b.append e) :=
  ⟨h.vs.append g.vs,h.cs.append g.cs,h.ps.append g.ps⟩
theorem left (a b) : Sub a (append a b) :=
  ⟨List.sublist_append_left ..,List.sublist_append_left ..,List.sublist_append_left ..⟩
theorem right (a b) : Sub b (append a b) :=
  ⟨List.sublist_append_right ..,List.sublist_append_right ..,List.sublist_append_right ..⟩

theorem run_append (a b) (s : Renaming) :
    (append a b).run s = b.run (a.run s) := by
  simp only [run,append,Renaming.bind,Dense.fold_append]

end Binders
open Binders

mutual
def defs : Expr → Binders
  | .step i e => (ofPorts (.instr i)).append (defs e)
  | .call _ _ _ vs cs _ q e | .threadJoin _ _ vs cs q e =>
    append ⟨vs,cs,q.packs⟩ (defs e)
  | .jp _ vs cs q b e => (ofPorts (.params vs cs q)).append ((defs b).append (defs e))
  | .loop _ _ _ vs cs q b => (ofPorts (.params vs cs q)).append (defs b)
  | .branch c es => (ofPorts (.narrow c)).append (armDefs es)
  | _ => empty
def armDefs : List Expr → Binders
  | [] => empty
  | e::es => (defs e).append (armDefs es)
end

mutual
theorem scan (s : Renaming) (e : Expr) : s.scan e = (defs e).run s := by
  cases e <;> rw [Renaming.scan.eq_def,defs.eq_def] <;> try rfl
  case step i e | call _ _ _ _ _ _ _ e | threadJoin _ _ _ _ _ e | loop _ _ _ _ _ _ e =>
    dsimp only
    rw [scan _ e,run_append]; rfl
  case jp _ _ _ _ b e =>
    dsimp only
    rw [scan _ b,scan _ e,run_append,run_append]; rfl
  case branch _ es =>
    dsimp only
    rw [scanArms _ es,run_append]; rfl
theorem scanArms (s : Renaming) (es : List Expr) : s.scanArms es = (armDefs es).run s := by
  cases es with
  | nil => rfl
  | cons e es =>
    rw [Renaming.scanArms,armDefs,scan _ e,scanArms _ es,run_append]
end

theorem armSub {es : List Expr} {i e} (hit : listGet es i = some e) :
    Sub (defs e) (armDefs es) := by
  induction es generalizing i with
  | nil => cases i <;> cases hit
  | cons a es ih =>
    rw [armDefs]
    cases i with
    | zero => cases hit; exact left ..
    | succ i => exact (ih (i := i) hit).trans (right ..)

mutual
theorem propSub (k : Constants) (e : Expr) : Sub (defs (pureProp ww k e)) (defs e) := by
  cases e <;> rw [pureProp.eq_def] <;> dsimp only <;> try exact .refl _
  case step i e =>
    cases i <;> dsimp only
    case pure op args d =>
      split
      · exact .both (.refl _) (propSub _ e)
      · exact .both (.refl _) (propSub k e)
    all_goals exact .both (.refl _) (propSub k e)
  case call _ _ _ _ _ _ _ e | threadJoin _ _ _ _ _ e | loop _ _ _ _ _ _ e =>
    exact .both (.refl _) (propSub k e)
  case jp _ _ _ _ b e => exact .both (.refl _) (.both (propSub k b) (propSub k e))
  case branch c es =>
    have sub := propSubArms k es
    split
    · rename_i _ hit
      obtain ⟨_,_,a⟩ := option_bind_some hit
      exact ((armSub a).trans sub).trans (right ..)
    · exact .both (.refl _) sub
theorem propSubArms (k : Constants) (es : List Expr) :
    Sub (armDefs (pureArms ww k es)) (armDefs es) := by
  cases es with
  | nil => exact .refl _
  | cons e es => exact .both (propSub k e) (propSubArms k es)
end

mutual
theorem deadSub (cl l : Registers) (e : Expr) :
    Sub (defs (deadPureDCE cl l e).1) (defs e) := by
  cases e <;> rw [deadPureDCE.eq_def] <;> dsimp only <;> try exact .refl _
  case step i e =>
    cases i <;> dsimp only
    case pure op args d =>
      generalize (if removable cl op args then cl.put d () else cl) = clean
      split
      · exact (deadSub _ l e).trans (right ..)
      · exact .both (.refl _) (deadSub _ l e)
    all_goals exact .both (.refl _) (deadSub cl l e)
  case call _ _ _ _ _ _ _ e | threadJoin _ _ _ _ _ e | loop _ _ _ _ _ _ e =>
    exact .both (.refl _) (deadSub cl l e)
  case jp _ _ _ _ b e => exact .both (.refl _) (.both (deadSub cl l b) (deadSub cl _ e))
  case branch _ es => exact .both (.refl _) (deadSubArms cl l es)
theorem deadSubArms (cl l : Registers) (es : List Expr) :
    Sub (armDefs (deadArms cl l es).1) (armDefs es) := by
  cases es with
  | nil => exact .refl _
  | cons e es => exact .both (deadSub cl l e) (deadSubArms cl _ es)
end

def params (f : Func) : Binders :=
  ⟨f.paramVals.map Prod.fst,f.paramCaps.map Prod.fst ++ [f.paramCaps.length],f.quant.forallNoms.pack⟩

def allDefs (f : Func) := (params f).append (defs f.body)

theorem run_all (f : Func) : Renaming.ofFunc f = (allDefs f).run {} := by
  rw [Renaming.ofFunc,scan,allDefs,run_append]; rfl

theorem sub (f : Func) : Sub (allDefs (localPass ww f)) (allDefs f) :=
  .both (.refl _) ((deadSub _ _ _).trans (propSub _ _))

theorem dense {s : Numbering} {xs : List Nat}
    (h : (xs.foldl Numbering.bind s).unchanged = true) :
    s.unchanged = true ∧ xs = List.range' s.next xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons i xs ih =>
    rw [List.foldl_cons] at h
    obtain ⟨ok,tail⟩ := ih h
    obtain ⟨pre,eq⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.length_cons,List.range'_succ]
    refine ⟨pre,?_⟩
    rw [Nat.beq_eq.mp eq]
    exact congrArg (List.cons s.next) tail

theorem distinct (i n : Nat) :
    (List.range' i n).Nodup ∧ ∀ j ∈ List.range' i n, i ≤ j := by
  induction n generalizing i with
  | zero => exact ⟨.nil,fun _ m => nomatch m⟩
  | succ n ih =>
    obtain ⟨nd,lo⟩ := ih (i+1)
    rw [List.range'_succ]
    refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (lo _ m),nd⟩,?_⟩
    intro j m
    cases m with
    | head => exact Nat.le_refl _
    | tail _ m => exact Nat.le_of_lt (lo _ m)

def Sequence (m : Nat → Nat) (i : Nat) (xs : List Nat) : Prop :=
  xs.map m = List.range' i xs.length

private theorem unseen {xs : List Nat} (s : Numbering) (i : Nat) (miss : i ∉ xs) :
    (xs.foldl Numbering.bind s).ids.get i = s.ids.get i := by
  induction xs generalizing s with
  | nil => rfl
  | cons j xs ih =>
    rw [List.foldl_cons,ih _ (fun m => miss (.tail _ m))]
    exact Verify.Table.get_put_ne _ _ (fun e => miss (List.mem_cons.mpr (.inl e)))

theorem sequence {xs : List Nat} (s : Numbering) (nd : xs.Nodup) :
    Sequence (xs.foldl Numbering.bind s).image s.next xs := by
  unfold Sequence
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons,List.map_cons,List.length_cons,List.range'_succ,ih _ nd]
    refine congrArg (fun j => j :: List.range' (s.next+1) xs.length) ?_
    rw [Numbering.image,unseen _ _ fresh]
    change ((s.ids.put i s.next).get i).getD _ = _
    rw [Verify.Table.get_put_same]; rfl

theorem Sequence.split {m i xs ys} (h : Sequence m i (xs ++ ys)) :
    Sequence m i xs ∧ Sequence m (i + xs.length) ys := by
  unfold Sequence at h ⊢
  rw [List.map_append,List.length_append,← List.range'_append_1] at h
  have len : (xs.map m).length = (List.range' i xs.length).length := by
    rw [List.length_map,List.length_range']
  exact ⟨List.append_inj_left h len,List.append_inj_right h len⟩

structure Span (ρ st : Renaming) (bs : Binders) : Prop where
  vs : Sequence ρ.vMap st.vs.next bs.vs
  cs : Sequence ρ.cMap st.cs.next bs.cs
  ps : Sequence ρ.pMap st.ps.next bs.ps

theorem Span.split {ρ st a b} (h : Span ρ st (append a b)) :
    Span ρ st a ∧ Span ρ (a.run st) b := by
  obtain ⟨v,v'⟩ := h.vs.split
  obtain ⟨c,c'⟩ := h.cs.split
  obtain ⟨p,p'⟩ := h.ps.split
  refine ⟨⟨v,c,p⟩,?_⟩
  simp only [run,Renaming.bind]
  constructor <;> rw [Dense.bind_count] <;> assumption

private theorem compact {xs ys : List Nat} (sub : ys.Sublist xs)
    (ok : (xs.foldl Numbering.bind .empty).unchanged = true) :
    Sequence (ys.foldl Numbering.bind .empty).image 0 ys := by
  have nd : xs.Nodup := (dense ok).2.symm ▸ (distinct Numbering.empty.next xs.length).1
  exact sequence .empty (sub.nodup nd)

theorem span {f : Func} {env g} (h : Verify.checkFunc env f = some g) :
    Span (Renaming.ofFunc (localPass env.wordWidth f)) {} (allDefs (localPass env.wordWidth f)) := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨s,scope,h⟩ := option_bind_some h
  obtain ⟨_,dense,h⟩ := option_bind_some h
  obtain ⟨_,params,h⟩ := option_bind_some h
  obtain ⟨_,top,h⟩ := option_bind_some h
  obtain ⟨y,body,_⟩ := option_bind_some h
  have fits : Dense.Fits [] (Renaming.ofFunc f) y :=
    (Dense.initial (f := f) scope (of_decide_eq_true (SoundnessControl.passed dense))
      params top).scan _ body
  rw [run_all] at fits ⊢
  exact ⟨compact (sub (ww := env.wordWidth) f).vs fits.v,compact (sub (ww := env.wordWidth) f).cs fits.c,compact (sub (ww := env.wordWidth) f).ps fits.p⟩

end Layout
end LambekSpec.Passes

namespace LambekSpec.Passes.Program
variable {ww : WordWidth}
open Verify

def edit (p : Env) (fs : List Func) (t : Table Func) : Env :=
  {p with funcs := fs, functions := t}

structure Same (a b : Func) : Prop where
  id : b.id = a.id
  cc : b.cc = a.cc
  sig : signature b = signature a

def Lookup (p : Env) (t : Table Func) : Prop :=
  ∀ i, Option.Rel Same (p.functions.get i) (t.get i)

variable {α β : Type} {p : Env} {t : Table Func} {fs : List Func}

theorem bindEq {a b : Option α} {f g : α → Option β} (eq : a = b)
    (same : ∀ x, f x = g x) : (a >>= f) = (b >>= g) := by
  subst b
  cases a with
  | none => rfl
  | some x => exact same x

theorem foldEq {f g : α → β → Option α} (xs : List β) (z : α)
    (same : ∀ a b, f a b = g a b) : xs.foldlM f z = xs.foldlM g z := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    exact bindEq (same z i) ih

theorem allEq {f g : α → Bool} (xs : List α) (same : ∀ a, f a = g a) :
    xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.all_cons,List.all_cons,same,ih]

theorem anyEq {f g : α → Bool} (xs : List α) (same : ∀ a, f a = g a) :
    xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.any_cons,List.any_cons,same,ih]

theorem optAnyEq {f g : α → Bool} (x : Option α) (same : ∀ a, f a = g a) :
    x.any f = x.any g := by
  cases x with
  | none => rfl
  | some a => exact same a

theorem Lookup.any (h : Lookup p t) (k) {f : Func → Bool}
    (same : ∀ a b, Same a b → f b = f a) :
    (t.get k).any f = (p.functions.get k).any f := by
  have pair := h k
  generalize p.functions.get k = a at pair ⊢
  generalize t.get k = b at pair ⊢
  cases pair with
  | none => rfl
  | some s => exact same _ _ s

theorem Lookup.validC (h : Lookup p t) (s c) :
    Verify.validC (edit p fs t) s c = Verify.validC p s c := by
  cases c <;> try rfl
  case poolCap r _ _ | poolDead r | reclaim r _ _ _ _ _ => cases r <;> rfl
  case threadHandle hvar fn σ =>
    unfold Verify.validC
    dsimp only [edit]
    have eq := h.any fn (f := fun f => instantiates s f.quant σ)
      (fun a b same => congrArg (fun q => instantiates s q σ) (congrArg FuncSig.quant same.sig))
    rw [eq]

theorem Lookup.validSig (h : Lookup p t) (sig) :
    Verify.validSig (edit p fs t) sig = Verify.validSig p sig := by
  unfold Verify.validSig
  apply congrArg Option.isSome
  iterate 4 (apply bindEq rfl; intro)
  apply congrArg (fun b : Bool => (guard b : Option Unit))
  apply congr (congrArg Bool.and _)
  all_goals
    apply allEq
    intro c
    rw [h.validC]

theorem Lookup.validArm (h : Lookup p t) (pd a) :
    Verify.validArm (edit p fs t) pd a = Verify.validArm p pd a := by
  unfold Verify.validArm
  apply congrArg Option.isSome
  iterate 3 (apply bindEq rfl; intro)
  apply bindEq _ (fun _ => rfl)
  apply congrArg (fun b : Bool => (guard b : Option Unit))
  apply allEq
  intro c
  rw [h.validC]

theorem Lookup.packs (h : Lookup p t) : packsOK (edit p fs t) = packsOK p := by
  unfold packsOK
  apply congrArg (· && _)
  apply allEq
  rintro ⟨_,pd⟩
  apply congrArg (_ && ·)
  exact allEq _ (h.validArm pd)

theorem nonzero (n ty off) :
    elemHasNonZeroAt (edit p fs t) n ty off = elemHasNonZeroAt p n ty off := by
  induction n generalizing ty off with
  | zero => cases ty <;> rfl
  | succ n ih =>
    cases ty <;> try rfl
    rw [elemHasNonZeroAt.eq_def,elemHasNonZeroAt.eq_def]
    dsimp only
    apply optAnyEq
    intro cl
    split <;> try rfl
    apply anyEq
    intro f
    rw [ih]

theorem geom (cl a i) : geometry (edit p fs t) cl a i = geometry p cl a i := by
  unfold geometry
  apply congrArg Option.isSome
  iterate 2 (apply bindEq rfl; intro)
  split <;> try rfl
  split <;> try rfl
  apply congrArg (fun b : Bool => (guard b : Option Unit))
  apply anyEq
  intro f
  rw [nonzero]; rfl

theorem schema : schemaOK (edit p fs t) = schemaOK p := by
  unfold schemaOK
  apply congrArg (_ && ·)
  apply allEq
  intro entry
  unfold layout
  apply congrArg (_ && ·)
  apply allEq
  rintro ⟨a,i⟩
  exact geom ..

theorem Lookup.slot (h : Lookup p t) (img off a env e) :
    staticSlot (edit p fs t) img off a env e = staticSlot p img off a env e := by
  obtain ⟨v,j⟩ := e
  cases v <;> try rfl
  case bits r => cases r <;> rfl
  case ptr _ owner _ _ =>
    cases owner <;> try rfl
    rename_i r b
    cases r <;> cases b <;> rfl
  case fnPtr =>
    unfold staticSlot
    apply bindEq rfl
    intro reloc
    cases reloc with
    | staticPtr => rfl
    | fnPtr _ i =>
      dsimp only [edit]
      have pair := h i
      generalize p.functions.get i = left at pair ⊢
      generalize t.get i = right at pair ⊢
      cases pair with
      | none => rfl
      | some same =>
        rw [Option.bind_eq_bind,Option.bind_some,Option.bind_some,same.cc,same.sig]; rfl

theorem Lookup.pack (h : Lookup p t) (img off k) :
    staticPack (edit p fs t) img off k = staticPack p img off k := by
  unfold staticPack
  iterate 4 (apply bindEq rfl; intro)
  apply bindEq _ (fun _ => rfl)
  exact foldEq _ _ (h.slot img off _)

theorem Lookup.element (h : Lookup p t) (img n off ty) :
    staticElement (edit p fs t) img n off ty = staticElement p img n off ty := by
  induction n generalizing ty off with
  | zero => cases ty <;> first | rfl | exact h.pack ..
  | succ n ih =>
    cases ty with
    | bits => rfl
    | pack => exact h.pack ..
    | data =>
      rw [staticElement.eq_def,staticElement.eq_def]
      dsimp only
      iterate 2 (apply bindEq rfl; intro)
      apply foldEq
      intro acc f
      exact bindEq (ih ..) (fun _ => rfl)

theorem Lookup.array (h : Lookup p t) (img ty stride n off count) :
    staticArray (edit p fs t) img ty stride n off count = staticArray p img ty stride n off count := by
  induction n generalizing off count with
  | zero => rfl
  | succ n ih =>
    rw [staticArray.eq_def,staticArray.eq_def]
    dsimp only
    exact bindEq (h.element ..) (fun used => ih _ _)

theorem Lookup.static (h : Lookup p t) (s) :
    staticOK (edit p fs t) s = staticOK p s := by
  unfold staticOK
  apply congrArg Option.isSome
  cases s.elemTy <;> dsimp only <;> repeat (apply bindEq rfl; intro)
  all_goals exact bindEq (h.array ..) (fun _ => rfl)

theorem Lookup.links (h : Lookup p t) (m) : Verify.links (edit p fs t) m = Verify.links p m := by
  unfold Verify.links
  apply congrArg (· && _)
  apply congrArg (_ && ·)
  apply allEq
  rintro ⟨_,i,cc,sig⟩
  apply h.any
  intro a b same
  rw [same.cc,same.sig]

def opt (ww : WordWidth) (f : Func) := renumberFunc (localPass ww f)

theorem optId (f : Func) : (opt ww f).id = f.id := by
  unfold opt renumberFunc; dsimp only; split <;> rfl

theorem optMap (prog : Prog) (ok : verifyProg prog = .ok ()) :
    localOptProg prog = {prog with funcs := prog.funcs.map (opt prog.wordWidth)} := by
  rw [localOptProg_eq ok,renumberProg]
  dsimp only
  rw [List.map_map]; rfl

private def fill (t : Table Func) (xs : List Func) : Option (Table Func) :=
  (xs.map fun f => (f.id,f)).foldlM
    (fun t (k,f) => do guard (t.get k).isNone; return t.put k f) t

private theorem reindex {l r : Table Func} {xs : List Func}
    (prior : ∀ i, r.get i = (l.get i).map (opt ww))
    (made : fill l xs = some t) :
    ∃ t', fill r (xs.map (opt ww)) = some t' ∧ ∀ i, t'.get i = (t.get i).map (opt ww) := by
  induction xs generalizing l r with
  | nil => cases made; exact ⟨_,rfl,prior⟩
  | cons f xs ih =>
    unfold fill at made ⊢
    rw [List.map_cons,List.foldlM_cons] at made
    dsimp only at made
    cases hit : l.get f.id with
    | some a => rw [hit] at made; cases made
    | none =>
      rw [hit] at made
      rw [List.map_cons,List.map_cons,List.foldlM_cons]
      dsimp only
      rw [optId,prior,hit]
      refine ih (l := l.put f.id f) (r := r.put f.id (opt ww f)) ?_ made
      intro i
      by_cases eq : i = f.id
      · subst i; rw [Table.get_put_same,Table.get_put_same]; rfl
      rw [Table.get_put_ne _ _ eq,Table.get_put_ne _ _ eq,prior]

theorem indexOpt {prog} (idx : index prog = some p) :
    ∃ t', index {prog with funcs := prog.funcs.map (opt prog.wordWidth)} = some (edit p (p.funcs.map (opt p.wordWidth)) t') ∧
      ∀ i, t'.get i = (p.functions.get i).map (opt p.wordWidth) := by
  unfold index at idx
  obtain ⟨_,packs,idx⟩ := option_bind_some idx
  obtain ⟨_,ord,idx⟩ := option_bind_some idx
  obtain ⟨_,schema,idx⟩ := option_bind_some idx
  obtain ⟨_,sigs,idx⟩ := option_bind_some idx
  obtain ⟨_,funcs,idx⟩ := option_bind_some idx
  obtain ⟨_,foreign,idx⟩ := option_bind_some idx
  obtain ⟨_,statics,idx⟩ := option_bind_some idx
  cases idx
  obtain ⟨t',new,look⟩ := reindex (ww := prog.wordWidth) (l := .nil) (r := .nil) (xs := prog.funcs)
    (by intro i; unfold Table.get; generalize (i+1).log2 = n; cases n <;> rfl) funcs
  change Table.make ((prog.funcs.map (opt prog.wordWidth)).map (fun f => (f.id,f))) = some t' at new
  refine ⟨t',?_,look⟩
  unfold index
  dsimp only
  rw [packs,ord,schema,sigs,new,foreign,statics]
  rfl

theorem fromLookup {prog} (idx : index prog = some p)
    (same : ∀ f ∈ p.funcs, Same f (opt p.wordWidth f))
    (look : ∀ i, t.get i = (p.functions.get i).map (opt p.wordWidth)) : Lookup p t := by
  intro i
  rw [look]
  cases hit : p.functions.get i with
  | none => exact .none
  | some f =>
    have inv := index_sound idx
    have mem := (Table.make_get_mem inv.funcs _ _).mp hit
    obtain ⟨g,found,eq⟩ := mem_map_elim mem
    have eq' : g = f := congrArg Prod.snd eq
    subst g
    exact .some (same f (by rw [← inv.prog] at found; exact found))

def Check (p q : Env) (f : Func) := ∀ g, checkFunc p f = some g →
  ∃ ds, checkFunc q (opt p.wordWidth f) = some (g.1,ds) ∧ ds ⊆ g.2

theorem mapChecks {q} {xs : List Func} {graph : CallGraph.Graph}
    (pass : ∀ f ∈ xs, Check p q f)
    (run : xs.mapM (checkFunc p) = some graph) :
    ∃ g, (xs.map (opt p.wordWidth)).mapM (checkFunc q) = some g ∧
      g.map Prod.fst = graph.map Prod.fst ∧
      ∀ k ds, (k,ds) ∈ graph → ∃ es, (k,es) ∈ g ∧ es ⊆ ds := by
  induction xs generalizing graph with
  | nil =>
    cases run
    exact ⟨[],rfl,rfl,fun _ _ m => nomatch m⟩
  | cons f xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨⟨k,ds⟩,first,run⟩ := option_bind_some run
    obtain ⟨_,tail,run⟩ := option_bind_some run
    cases run
    obtain ⟨es,ok,sub⟩ := pass f (.head _) _ first
    obtain ⟨g,rest,keys,edges⟩ := ih (fun a m => pass a (.tail _ m)) tail
    refine ⟨(k,es)::g,?_,?_,?_⟩
    · rw [List.map_cons,Verify.mapM_cons,ok,rest]; rfl
    · rw [List.map_cons,List.map_cons,keys]
    intro i cs m
    cases m with
    | head => exact ⟨es,.head _,sub⟩
    | tail _ m =>
      obtain ⟨vs,mem,sub⟩ := edges i cs m
      exact ⟨vs,.tail _ mem,sub⟩

private theorem gate {b : Bool} {msg : String} {k k' : Unit → Except String Unit}
    (pass : (if b then (throw msg >>= k) else k ()) = .ok ())
    (next : k () = .ok () → k' () = .ok ()) :
    (if b then (throw msg >>= k') else k' ()) = .ok () := by
  cases b
  · exact next pass
  · cases pass

theorem verify {prog : Prog} (ok : verifyProg prog = .ok ()) (idx : index prog = some p)
    (same : ∀ f ∈ p.funcs, Same f (opt p.wordWidth f))
    (pass : ∀ t, Lookup p t → ∀ f ∈ p.funcs, Check p (edit p (p.funcs.map (opt p.wordWidth)) t) f) :
    verifyProg (localOptProg prog) = .ok () := by
  obtain ⟨t,idx',look⟩ := indexOpt idx
  have h := fromLookup idx same look
  let q := edit p (p.funcs.map (opt p.wordWidth)) t
  have main : (q.functions.get q.main).isNone = (p.functions.get p.main).isNone := by
    change (t.get p.main).isNone = _
    rw [look]; cases p.functions.get p.main <;> rfl
  have sigs : (q.sigs.all fun e => validSig q e.2) = (p.sigs.all fun e => validSig p e.2) :=
    allEq _ (fun e => h.validSig _)
  have exts : (q.externs.all fun e => validSig q e.sig) = (p.externs.all fun e => validSig p e.sig) :=
    allEq _ (fun e => h.validSig _)
  have statics : q.statics.all (staticOK q) = p.statics.all (staticOK p) :=
    allEq _ (h.static)
  have iface : q.iface.all (links q) = p.iface.all (links p) := by
    change p.iface.all (links q) = _
    cases p.iface with
    | none => rfl
    | some m => exact h.links m
  rw [optMap prog ok,verifyProg,idx']
  rw [verifyProg,idx] at ok
  dsimp only at ok ⊢
  rw [schema,h.packs,main,sigs,statics,exts,iface]
  iterate 7 (apply gate ok; intro ok)
  cases run : p.funcs.mapM (checkFunc p) with
  | none => rw [run] at ok; cases ok
  | some graph =>
    obtain ⟨g,run',keys,edges⟩ := mapChecks (pass t h) run
    rw [run] at ok
    change q.funcs.mapM (checkFunc q) = some g at run'
    rw [run']
    have eq : q.hasRec = p.hasRec := rfl
    dsimp only at ok ⊢
    rw [eq]
    cases recFlag : p.hasRec with
    | true => rfl
    | false =>
      rw [recFlag] at ok
      cases ac : acyclic graph with
      | false => rw [ac] at ok; cases ok
      | true => rw [CallGraph.acyclic_subset keys edges ac]; rfl

end LambekSpec.Passes.Program

namespace LambekSpec.Passes.Program
variable {ww : WordWidth}
open Verify

variable {ρ : Renaming} {s : NomScope} {f : Func} {env : Env} {g : Nat × List Nat}

theorem mapId {α : Type} {xs : List α} {m : α → α} (fixed : ∀ i ∈ xs, m i = i) :
    xs.map m = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,fixed a (.head _),ih (fun i h => fixed i (.tail _ h))]

theorem fixed {xs : List Nat} {m : Nat → Nat} (h : xs.map m = xs) :
    ∀ i ∈ xs, m i = i := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons i xs ih =>
    obtain ⟨eq,tail⟩ := List.cons.inj h
    intro k hit
    cases hit with
    | head => exact eq
    | tail _ h => exact ih tail _ h

theorem contains_mem {i : Nat} {xs : List Nat} (h : xs.contains i = true) : i ∈ xs := by
  induction xs with
  | nil => cases h
  | cons j xs ih =>
    rw [List.contains_cons] at h
    rcases (Bool.or_eq_true ..).mp h with eq | tail
    · exact List.mem_cons.mpr (.inl (Nat.beq_eq.mp eq))
    exact .tail _ (ih tail)

def Fixed (ρ : Renaming) (s : NomScope) := ∀ i ∈ s.noms.pack, ρ.pMap i = i

theorem Fixed.val (h : Fixed ρ s) {v : V} (cl : v.closedIn s = true) : ρ.val v = v := by
  cases v <;> try rfl
  all_goals
    obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨m,_⟩ := Bool.and_eq_true_iff.mp a
    rw [Renaming.val,h _ (contains_mem m)]

theorem Fixed.call (h : Fixed ρ s) {σ : CallSubst} (cl : s.closedCallSubst σ = true) :
    ρ.call σ = σ := by
  unfold NomScope.closedCallSubst at cl
  iterate 3 obtain ⟨cl,_⟩ := Bool.and_eq_true_iff.mp cl
  obtain ⟨_,ps⟩ := Bool.and_eq_true_iff.mp cl
  unfold Renaming.call
  rw [mapId]
  intro i m
  change (i.1,ρ.pMap i.2) = i
  rw [h _ (contains_mem (SoundnessControl.allOk ps i m))]

theorem Fixed.cap (h : Fixed ρ s) {c : C} (cl : c.closedIn s = true) : ρ.cap c = c := by
  cases c <;> try rfl
  case packCap =>
    rw [Renaming.cap,h _ (contains_mem (Bool.and_eq_true_iff.mp cl).1)]
  case threadHandle =>
    rw [Renaming.cap,h.call (Bool.and_eq_true_iff.mp cl).2]

theorem prefixFixed (h : checkFunc env f = some g) :
    let ρ := Renaming.ofFunc (localPass env.wordWidth f)
    (∀ i ∈ f.paramVals.map Prod.fst, ρ.vMap i = i) ∧
    (∀ i ∈ f.paramCaps.map Prod.fst ++ [f.paramCaps.length], ρ.cMap i = i) ∧
    Fixed ρ f.quant.universals := by
  have span := (Layout.span h).split.1
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,scope,h⟩ := option_bind_some h
  obtain ⟨_,dense,h⟩ := option_bind_some h
  obtain ⟨_,params,h⟩ := option_bind_some h
  obtain ⟨_,top,_⟩ := option_bind_some h
  have a := Dense.initial (f := f) scope (of_decide_eq_true (SoundnessControl.passed dense))
    params top
  exact ⟨fixed (span.vs.trans (Layout.dense a.v).2.symm),
    fixed (span.cs.trans (Layout.dense a.c).2.symm),fixed (span.ps.trans (Layout.dense a.p).2.symm)⟩

theorem parameters (h : checkFunc env f = some g) :
    let ρ := Renaming.ofFunc (localPass env.wordWidth f)
    ρ.vals f.paramVals = f.paramVals ∧ ρ.caps f.paramCaps = f.paramCaps := by
  obtain ⟨v,c,ps⟩ := prefixFixed h
  obtain ⟨_,sig,_⟩ := option_bind_some h
  obtain ⟨_,_,vs,cs,_⟩ := SoundnessControl.Transfer.sigInfo (SoundnessControl.passed sig)
  constructor
  · apply mapId
    intro i mem
    have cl := vs i.2 (mem_map_of_mem Prod.snd mem)
    change ((Renaming.ofFunc (localPass env.wordWidth f)).vMap i.1,(Renaming.ofFunc (localPass env.wordWidth f)).val i.2) = i
    rw [v i.1 (mem_map_of_mem Prod.fst mem),ps.val (Bool.and_eq_true_iff.mp cl).1]
  · apply mapId
    intro i mem
    have cl := (cs i.2 (mem_map_of_mem Prod.snd mem)).2
    change ((Renaming.ofFunc (localPass env.wordWidth f)).cMap i.1,(Renaming.ofFunc (localPass env.wordWidth f)).cap i.2) = i
    rw [c i.1 (List.mem_append_left _ (mem_map_of_mem Prod.fst mem)),
      ps.cap (Bool.and_eq_true_iff.mp cl).1]

theorem optParams (h : checkFunc env f = some g) :
    (opt env.wordWidth f).paramVals = f.paramVals ∧ (opt env.wordWidth f).paramCaps = f.paramCaps := by
  unfold opt renumberFunc
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  exact parameters h

theorem same (h : checkFunc env f = some g) : Same f (opt env.wordWidth f) := by
  obtain ⟨vs,cs⟩ := optParams h
  have shape : (opt env.wordWidth f).cc = f.cc ∧ (opt env.wordWidth f).quant = f.quant ∧
      (opt env.wordWidth f).retVals = f.retVals ∧ (opt env.wordWidth f).retCaps = f.retCaps := by
    unfold opt renumberFunc; dsimp only; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨optId (ww := env.wordWidth) f,shape.1,?_⟩
  rw [signature,vs,cs,shape.2.1,shape.2.2.1,shape.2.2.2]; rfl

end LambekSpec.Passes.Program

namespace LambekSpec.Passes.Identity
variable {ww : WordWidth}
open Program

theorem image (i : Nat) : Numbering.empty.image i = i := by
  change ((Verify.Table.nil : Verify.Table Nat).get i).getD (0+i) = _
  rw [Nat.zero_add]
  unfold Verify.Table.get
  generalize (i+1).log2 = n
  cases n <;> rfl

theorem v (i) : ({} : Renaming).vMap i = i := image i
theorem c (i) : ({} : Renaming).cMap i = i := image i
theorem p (i) : ({} : Renaming).pMap i = i := image i

theorem vs (is) : List.map ({} : Renaming).vMap is = is := mapId (fun _ _ => v _)
theorem cs (is) : List.map ({} : Renaming).cMap is = is := mapId (fun _ _ => c _)
theorem ps (is) : List.map ({} : Renaming).pMap is = is := mapId (fun _ _ => p _)
theorem oc (i) : Option.map ({} : Renaming).cMap i = i := by cases i <;> simp only [Option.map,c]
theorem ov (i) : Option.map ({} : Renaming).vMap i = i := by cases i <;> simp only [Option.map,v]
theorem op (i) : Option.map ({} : Renaming).pMap i = i := by cases i <;> simp only [Option.map,p]

theorem quant (q) : ({} : Renaming).quant q = q := by rw [Renaming.quant,ps]
theorem call (σ) : ({} : Renaming).call σ = σ := by
  rw [Renaming.call,mapId]
  rintro ⟨i,j⟩
  simp only [p,implies_true]

theorem wits (b w) : ({} : Renaming).wits b w = w := by
  rw [Renaming.wits,mapId]
  rintro ⟨i,j⟩ _
  cases b <;> simp only [p,ite_self]

theorem val (t) : ({} : Renaming).val t = t := by
  cases t <;> first | rfl | rw [Renaming.val,p]
theorem cap (t) : ({} : Renaming).cap t = t := by
  cases t <;> first | rfl | rw [Renaming.cap,p] | rw [Renaming.cap,call]
theorem vals (xs) : ({} : Renaming).vals xs = xs := by
  apply mapId
  rintro ⟨i,t⟩ _
  simp only [v,val]
theorem caps (xs) : ({} : Renaming).caps xs = xs := by
  apply mapId
  rintro ⟨i,t⟩ _
  simp only [c,cap]

theorem capPair (z) : ({} : Renaming).capPair z = z := by
  rcases z with _ | ⟨i,j⟩ <;> simp only [Renaming.capPair,Option.map,c]
theorem packOut (z) : ({} : Renaming).packOut z = z := by
  rcases z with _ | ⟨i,j⟩
  · rfl
  change some (({} : Renaming).pMap i,j.map ({} : Renaming).cMap) = _
  rw [p,oc]

theorem ghost (g) : ({} : Renaming).ghost g = g := by
  cases g <;> simp only [Renaming.ghost,v,c,cs,oc,capPair]
theorem memory (m) : ({} : Renaming).memory m = m := by
  cases m <;> simp only [Renaming.memory,v,c,p,cs,vs,oc,ov,packOut,wits,quant]
theorem effect (e) : ({} : Renaming).effect e = e := by
  cases e <;> simp only [Renaming.effect,v,c,vs,oc,ov,op]
theorem instr (i) : ({} : Renaming).instr i = i := by
  cases i with
  | pure u => cases u <;> simp only [Renaming.instr,Renaming.pureOp,cs,vs,v]
  | _ => simp only [Renaming.instr,ghost,memory,effect]

theorem matchArms (a) : ({} : Renaming).matchArms a = a := by
  cases a <;> rw [Renaming.matchArms,mapId]
  · intro s _; simp only [cs,c]
  · intro ds _
    apply mapId
    rintro ⟨i,j⟩ _
    simp only [v]

theorem openArms (a) : List.map ({} : Renaming).openArm a = a := by
  apply mapId
  intro s _
  simp only [Renaming.openArm,quant,vs,cs]

theorem narrow (g) : ({} : Renaming).narrow g = g := by
  cases g <;> simp only [Renaming.narrow,v,c,p,vs,cs,oc,ov,call,matchArms,openArms]

theorem target (k) : ({} : Renaming).target k = k := by
  cases k <;> simp only [Renaming.target,v]

mutual
theorem expr (e : Expr) : renumberExpr {} e = e := by
  cases e <;> rw [renumberExpr]
  case branch n es => rw [narrow,arms es]
  case step i e => rw [instr,expr e]
  case jp _ _ _ _ a b => rw [vals,caps,quant,expr a,expr b]
  case loop _ _ _ _ _ _ e => rw [vs,cs,wits,vals,caps,quant,expr e]
  case call _ _ _ _ _ _ _ e => rw [target,vs,cs,vs,cs,call,quant,expr e]
  case threadJoin _ _ _ _ _ e => rw [v,c,vs,cs,quant,expr e]
  all_goals simp only [vs,cs,wits,call,target,v,c]
theorem arms (es : List Expr) : renumberArms {} es = es := by
  cases es with
  | nil => rfl
  | cons e es => rw [renumberArms,expr e,arms es]
end
end LambekSpec.Passes.Identity

namespace LambekSpec.Passes.Preservation
variable {ww : WordWidth}
open Verify Layout

variable {p : Env} {ρ st : Renaming} {x x' y y' : Ctx} {k : Constants} {live : Registers}

private def pushC (x : Ctx) (i : Nat) (c : C) (top : Option Nat) : Ctx :=
  {x with cs := x.cs.push (some c),live := x.live+1,undo := .cap i none :: x.undo,top}

private theorem pushC_eq {i c} (run : x.bindC i c = some y) :
    y = pushC x i c y.top := by
  obtain ⟨_,_,a⟩ := option_bind_some run
  dsimp only at a
  split at a
  · obtain ⟨_,_,b⟩ := option_bind_some a
    cases b; rfl
  · cases a; rfl

theorem CtxRel.bindC {d c} (pre : CtxRel p ρ st k live x x')
    (valid : HandleOK p x.names c) (fresh : ρ.cMap d = st.cs.next) (bind : x.bindC d c = some y) :
    ∃ z, x'.bindC (ρ.cMap d) (ρ.cap c) = some z ∧
      CtxRel p ρ {st with cs := st.cs.bind d} k live y z := by
  let z := pushC x' (ρ.cMap d) (ρ.cap c) (y.top.map ρ.cMap)
  have run : x'.bindC (ρ.cMap d) (ρ.cap c) = some z := by
    have top := (Ctx.bindC_inv bind).2.2.2.2.2.2
    unfold z Ctx.bindC
    rw [fresh,pre.cs,nat_beq_self]
    cases c <;> dsimp only at top <;> try (rw [← Option.some.inj top,pre.top]; rfl)
    obtain ⟨_,g,eq⟩ := option_bind_some top
    have free : x'.top.isNone = true := by
      rw [pre.top]
      cases h : x.top
      · rfl
      rw [h] at g; cases g
    rw [← Option.some.inj eq]
    dsimp only
    rw [free,Option.map_some,fresh]; rfl
  have caps : ∀ i c, y.cap i = some c → z.cap (ρ.cMap i) = some (ρ.cap c) := by
    intro i t get
    by_cases eq : i = d
    · subst i
      have atD : t = c := by
        have lo := (Ctx.cap_bounds get).1
        rw [(Ctx.bindC_inv bind).2.2.2.1,(Ctx.bindC_inv bind).1] at lo
        exact Option.some.inj (get.symm.trans (Ctx.bindC_cap_same bind lo))
      subst t
      exact Ctx.bindC_cap_same run pre.floor
    rw [Ctx.bindC_cap_ne (j := ρ.cMap i) run (fun e => eq (ρ.cs.injective e))]
    exact pre.caps i t ((Ctx.bindC_cap_ne bind eq).symm.trans get)
  have count := (Ctx.bindC_size run).trans (congrArg Nat.succ pre.cs)
  have le : x'.floor ≤ z.cs.size :=
    Nat.le_trans pre.floor (Nat.le_of_succ_le ((Nat.le_of_eq (Ctx.bindC_size run).symm)))
  refine ⟨z,run,?_⟩
  have handles : ∀ i t, y.cap i = some t → HandleOK p x.names t := by
    intro i t get
    by_cases eq : i = d
    · subst i
      have lo := (Ctx.cap_bounds get).1
      rw [(Ctx.bindC_inv bind).2.2.2.1,(Ctx.bindC_inv bind).1] at lo
      cases (Ctx.bindC_cap_same bind lo).symm.trans get
      exact valid
    exact pre.handles i t ((Ctx.bindC_cap_ne bind eq).symm.trans get)
  rw [pushC_eq bind] at caps handles ⊢
  exact ⟨⟨⟨pre.vs,count,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,caps,
    pre.names,pre.stack,pre.nonempty,pre.joins,pre.loop,congrArg Nat.succ pre.count,rfl,le,handles⟩

theorem CtxRel.take {i c} (pre : CtxRel p ρ st k live x x')
    (run : x.take i = some (c,y)) :
    ∃ z, x'.take (ρ.cMap i) = some (ρ.cap c,z) ∧ CtxRel p ρ st k live y z := by
  have got := pre.caps _ _ (Ctx.take_inv run).1
  have success : ∃ z, x'.take (ρ.cMap i) = some (ρ.cap c,z) := by
    rw [Ctx.take,got]
    exact ⟨_,rfl⟩
  obtain ⟨z,run'⟩ := success
  have caps : ∀ j t, y.cap j = some t → z.cap (ρ.cMap j) = some (ρ.cap t) := by
    intro j t get
    have ne : j ≠ i := by
      intro eq; subst j; rw [Ctx.take_cap_same run] at get; cases get
    rw [Ctx.take_cap_ne (j := ρ.cMap j) run' (fun e => ne (ρ.cs.injective e))]
    exact pre.caps j t ((Ctx.take_cap_ne run ne).symm.trans get)
  have top : z.top = y.top.map ρ.cMap := by
    rw [(Ctx.take_inv run').2.2.2.2.2.2,(Ctx.take_inv run).2.2.2.2.2.2,pre.top]
    by_cases eq : x.top = some i
    · rw [eq,Option.map_some,decide_eq_true rfl,decide_eq_true rfl]; rfl
    have ne : x.top.map ρ.cMap ≠ some (ρ.cMap i) := by
      cases h : x.top with
      | none => intro a; cases a
      | some a =>
        intro e
        exact eq (h.trans (congrArg some (ρ.cs.injective (Option.some.inj e))))
    rw [decide_eq_false ne,decide_eq_false eq]; rfl
  have handles : ∀ j t, y.cap j = some t → HandleOK p x.names t := by
    intro j t get
    by_cases eq : j = i
    · subst j; rw [Ctx.take_cap_same run] at get; cases get
    exact pre.handles j t ((Ctx.take_cap_ne run eq).symm.trans get)
  have size := Ctx.take_size run'
  have le := Nat.le_trans pre.floor (Nat.le_of_eq size.symm)
  refine ⟨z,run',?_⟩
  obtain ⟨_,_,a⟩ := option_bind_some run
  obtain ⟨_,_,b⟩ := option_bind_some run'
  cases a; cases b
  exact ⟨⟨⟨pre.vs,size.trans pre.cs,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,caps,
    pre.names,pre.stack,pre.nonempty,pre.joins,pre.loop,congrArg (· - 1) pre.count,top,le,handles⟩

theorem CtxRel.useC {i c} (pre : CtxRel p ρ st k live x x') (run : x.useC i c = some y) :
    ∃ z, x'.useC (ρ.cMap i) (ρ.cap c) = some z ∧ CtxRel p ρ st k live y z := by
  obtain ⟨z,hit,rel⟩ := pre.take (Ctx.useC_iff.mp run)
  exact ⟨z,Ctx.useC_iff.mpr hit,rel⟩

theorem CtxRel.consume {is ts} (pre : CtxRel p ρ st k live x x')
    (run : x.consume is ts = some y) :
    ∃ z, x'.consume (is.map ρ.cMap) (ts.map ρ.cap) = some z ∧ CtxRel p ρ st k live y z := by
  obtain ⟨_,g,rest⟩ := option_bind_some run
  rw [Ctx.consume,List.length_map,List.length_map,g,List.zip_map]
  clear run
  generalize is.zip ts = cs at rest ⊢
  induction cs generalizing x x' with
  | nil => cases rest; exact ⟨x',rfl,pre⟩
  | cons a cs ih =>
    rw [List.foldlM_cons] at rest
    obtain ⟨_,b,more⟩ := option_bind_some rest
    obtain ⟨_,b',rel⟩ := pre.useC b
    obtain ⟨i,c⟩ := a
    rw [List.map_cons,List.foldlM_cons]
    dsimp only [Prod.map]
    rw [b']
    exact ih rel more

theorem CtxRel.values {vs : ValPorts} (pre : CtxRel p ρ st k live x x')
    (span : Sequence ρ.vMap st.vs.next (vs.map Prod.fst))
    (run : vs.foldlM (fun u (i,v) => u.bindV i v) x = some y) :
    ∃ z, (ρ.vals vs).foldlM (fun u (i,v) => u.bindV i v) x' = some z ∧
      CtxRel p ρ {st with vs := (vs.map Prod.fst).foldl Numbering.bind st.vs} k live y z := by
  induction vs generalizing x x' st with
  | nil => cases run; exact ⟨_,rfl,pre⟩
  | cons a vs ih =>
    obtain ⟨i,v⟩ := a
    unfold Sequence at span
    rw [List.map_cons,List.map_cons,List.length_cons,List.range'_succ] at span
    obtain ⟨fresh,tail⟩ := List.cons.inj span
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,more⟩ := option_bind_some run
    obtain ⟨_,b',rel⟩ := pre.bindV fresh b
    rw [Renaming.vals,List.map_cons,List.foldlM_cons]
    dsimp only
    rw [b']
    exact ih rel tail more

theorem CtxRel.capsList {cs : CapPorts} (pre : CtxRel p ρ st k live x x')
    (valid : ∀ a ∈ cs, HandleOK p x.names a.2)
    (span : Sequence ρ.cMap st.cs.next (cs.map Prod.fst))
    (run : cs.foldlM (fun u (i,c) => u.bindC i c) x = some y) :
    ∃ z, (ρ.caps cs).foldlM (fun u (i,c) => u.bindC i c) x' = some z ∧
      CtxRel p ρ {st with cs := (cs.map Prod.fst).foldl Numbering.bind st.cs} k live y z := by
  induction cs generalizing x x' st with
  | nil => cases run; exact ⟨_,rfl,pre⟩
  | cons a cs ih =>
    obtain ⟨i,c⟩ := a
    unfold Sequence at span
    rw [List.map_cons,List.map_cons,List.length_cons,List.range'_succ] at span
    obtain ⟨fresh,tail⟩ := List.cons.inj span
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,more⟩ := option_bind_some run
    obtain ⟨_,b',rel⟩ := pre.bindC (valid _ (.head _)) fresh b
    rw [Renaming.caps,List.map_cons,List.foldlM_cons]
    dsimp only
    rw [b']
    apply ih rel _ tail more
    rw [pushC_eq b]
    exact fun a m => valid a (.tail _ m)

theorem CtxRel.bindVs {is ts} (pre : CtxRel p ρ st k live x x')
    (span : Sequence ρ.vMap st.vs.next is) (run : x.bindVs is ts = some y) :
    ∃ z, x'.bindVs (is.map ρ.vMap) (ts.map ρ.val) = some z ∧
      CtxRel p ρ {st with vs := is.foldl Numbering.bind st.vs} k live y z := by
  have eq := List.map_fst_zip (Nat.le_of_eq (Ctx.bindVs_inv run).1)
  obtain ⟨_,g,bind⟩ := option_bind_some run
  obtain ⟨z,b,rel⟩ := pre.values (vs := is.zip ts) (eq.symm ▸ span) bind
  rw [eq] at rel
  rw [Ctx.bindVs,List.length_map,List.length_map,g,List.zip_map]
  exact ⟨z,b,rel⟩

theorem CtxRel.bindCs {is ts} (pre : CtxRel p ρ st k live x x')
    (valid : ∀ c ∈ ts, HandleOK p x.names c)
    (span : Sequence ρ.cMap st.cs.next is) (run : x.bindCs is ts = some y) :
    ∃ z, x'.bindCs (is.map ρ.cMap) (ts.map ρ.cap) = some z ∧
      CtxRel p ρ {st with cs := is.foldl Numbering.bind st.cs} k live y z := by
  obtain ⟨_,g,bind⟩ := option_bind_some run
  have eq := List.map_fst_zip (l₁ := is) (l₂ := ts)
    (Nat.le_of_eq (Nat.beq_eq.mp (SoundnessControl.passed g)))
  obtain ⟨z,b,rel⟩ := pre.capsList (cs := is.zip ts)
    (fun _ m => valid _ (List.of_mem_zip m).2) (eq.symm ▸ span) bind
  rw [eq] at rel
  rw [Ctx.bindCs,List.length_map,List.length_map,g,List.zip_map]
  exact ⟨z,b,rel⟩

theorem allMap {α β : Type} {P : α → Bool} {Q : β → Bool} {f : α → β}
    (xs : List α) (h : ∀ a, Q (f a) = P a) : (xs.map f).all Q = xs.all P := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,List.all_cons,List.all_cons,h,ih]

theorem packMem (ρ : Renaming) (s : NomScope) (i) :
    (scopes ρ s).memNom .pack (ρ.pMap i) = s.memNom .pack i := by
  change (s.noms.pack.map ρ.pMap).contains (ρ.pMap i) = s.noms.pack.contains i
  generalize s.noms.pack = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.map_cons,List.contains_cons,List.contains_cons,ih]
    by_cases eq : i = j
    · subst j; rw [nat_beq_self,nat_beq_self]
    have ne : ρ.pMap i ≠ ρ.pMap j := fun e => eq (ρ.ps.injective e)
    cases a : ρ.pMap i == ρ.pMap j <;> cases b : i == j <;> first | rfl | exact (eq (Nat.beq_eq.mp b)).elim | exact (ne (Nat.beq_eq.mp a)).elim

private def insertUnits (t : Table Unit) (xs : List Nat) : Option (Table Unit) :=
  (xs.map fun i => (i,())).foldlM
    (fun u (i,v) => do guard (u.get i).isNone; return u.put i v) t

theorem packUnique (ρ : Renaming) (xs : List Nat) :
    unique (xs.map ρ.pMap) = unique xs := by
  suffices ∀ a b, (∀ i, Table.get a (ρ.pMap i) = Table.get b i) →
      (insertUnits a (xs.map ρ.pMap)).isSome = (insertUnits b xs).isSome by
    apply this .nil .nil
    intro i
    unfold Table.get
    generalize (ρ.pMap i + 1).log2 = m
    generalize (i+1).log2 = n
    cases m <;> cases n <;> rfl
  induction xs with
  | nil => intro a b _; rfl
  | cons j xs ih =>
    intro a b rel
    unfold insertUnits
    rw [List.map_cons,List.map_cons,List.map_cons,List.foldlM_cons,List.foldlM_cons]
    dsimp only
    rw [rel]
    cases b.get j with
    | some => rfl
    | none =>
      apply ih (a.put (ρ.pMap j) ()) (b.put j ())
      intro i
      by_cases eq : i = j
      · subst j; rw [Table.get_put_same,Table.get_put_same]
      have ne : ρ.pMap i ≠ ρ.pMap j := fun e => eq (ρ.ps.injective e)
      rw [Table.get_put_ne _ _ ne,Table.get_put_ne _ _ eq,rel]

theorem extension (ρ : Renaming) (s : NomScope) (q : NomQuant) :
    extend (scopes ρ s) (ρ.quant q) = (extend s q).map (scopes ρ) := by
  have fresh :
      (NomSort.all.all fun i => let ns := (ρ.quant q).toNomSet.get i
        unique ns && ns.all ((scopes ρ s).freshNom i)) =
      (NomSort.all.all fun i => let ns := q.toNomSet.get i
        unique ns && ns.all (s.freshNom i)) := by
    apply Program.allEq
    intro i
    cases i <;> try rfl
    change (unique (q.packs.map ρ.pMap) && (q.packs.map ρ.pMap).all ((scopes ρ s).freshNom .pack)) =
      (unique q.packs && q.packs.all (s.freshNom .pack))
    rw [packUnique]
    exact congrArg (unique q.packs && ·) (allMap _ (fun i => congrArg Bool.not (packMem ρ s i)))
  have push :
      ({scopes ρ s with noms := (ρ.quant q).toNomSet.zipWith List.append (scopes ρ s).noms, pos := q.pos ++ s.pos} : NomScope) =
      scopes ρ {s with noms := q.toNomSet.zipWith List.append s.noms, pos := q.pos ++ s.pos} := by
    simp only [scopes,Renaming.quant,NomQuant.toNomSet,NomMap.zipWith]
    rw [show List.map ρ.pMap (q.packs.append s.noms.pack) = _ from
      List.map_append (f := ρ.pMap) (l₁ := q.packs) (l₂ := s.noms.pack)]; rfl
  unfold extend
  rw [fresh,← option_bind_map]
  apply Program.bindEq rfl
  intro
  rw [← option_bind_map]
  apply Program.bindEq rfl
  intro
  exact congrArg some push

theorem CtxRel.fresh {q} (pre : CtxRel p ρ st k live x x')
    (span : Sequence ρ.pMap st.ps.next q.packs) (run : x.fresh q = some y) :
    ∃ z, x'.fresh (ρ.quant q) = some z ∧
      CtxRel p ρ {st with ps := q.packs.foldl Numbering.bind st.ps} k live y z := by
  obtain ⟨_,ext,eq⟩ := Ctx.fresh_inv run
  have range : (ρ.quant q).packs = List.range' x'.nextPack (ρ.quant q).packs.length := by
    rw [pre.ps,Renaming.quant,List.length_map]; exact span
  unfold Ctx.fresh
  rw [decide_eq_true range,pre.names,extension,ext]
  rw [eq]
  refine ⟨{x' with names := scopes ρ y.names, nextPack := x'.nextPack + (ρ.quant q).packs.length},
    rfl,⟨⟨pre.vs,pre.cs,?_⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,pre.caps,rfl,
    pre.stack,pre.nonempty,pre.joins,pre.loop,pre.count,pre.top,pre.floor,fun i c get => (pre.handles i c get).widen (SoundnessMemPack.Opening.scopeOf run).1⟩
  dsimp only [Renaming.quant]
  rw [List.length_map,Dense.bind_count,pre.ps]

theorem closedCall (ρ : Renaming) (s : NomScope) (σ : CallSubst) :
    (scopes ρ s).closedCallSubst (ρ.call σ) = s.closedCallSubst σ := by
  have packs : (ρ.call σ).packs.all (fun kv => (scopes ρ s).memNom .pack kv.2) =
      σ.packs.all (fun kv => s.memNom .pack kv.2) := by
    apply allMap
    rintro ⟨i,j⟩
    exact packMem ..
  unfold NomScope.closedCallSubst
  rw [packs]; rfl

theorem inst (ρ : Renaming) (s : NomScope) (q : FuncQuant) (σ : CallSubst) :
    instantiates (scopes ρ s) q (ρ.call σ) = instantiates s q σ := by
  have keys : (ρ.call σ).packs.map Prod.fst = σ.packs.map Prod.fst := by
    rw [Renaming.call,List.map_map]; rfl
  unfold instantiates
  rw [closedCall,keys]; rfl

theorem validVal (ρ : Renaming) (env : Env) (s : NomScope) (v : V) :
    validV env (scopes ρ s) (ρ.val v) = validV env s v := by
  cases v <;> try rfl
  all_goals
    rw [Renaming.val,validV,validV,ValTy.closedIn,ValTy.closedIn,packMem]
    rfl

theorem validCap (ρ : Renaming) (env : Env) (s : NomScope) (c : C) :
    validC env (scopes ρ s) (ρ.cap c) = validC env s c := by
  cases c <;> try rfl
  case poolCap r _ _ | poolDead r | reclaim r _ _ _ _ _ => cases r <;> rfl
  case packCap =>
    dsimp only [Renaming.cap,validC,CapTy.closedIn]
    rw [packMem]; rfl
  case threadHandle =>
    dsimp only [Renaming.cap,validC,CapTy.closedIn]
    rw [closedCall]
    apply congrArg (_ && ·)
    apply Program.optAnyEq
    intro f
    exact inst ..

theorem namesAfterValues {vs : ValPorts}
    (b : vs.foldlM (fun u (i,v) => u.bindV i v) x = some y) : y.names = x.names := by
  induction vs generalizing x with
  | nil => cases b; rfl
  | cons a vs ih =>
    rw [List.foldlM_cons] at b
    obtain ⟨_,hd,tl⟩ := option_bind_some b
    rw [ih tl]
    obtain ⟨_,_,eq⟩ := option_bind_some hd
    cases eq; rfl

theorem CtxRel.bindPorts {env : Env} {t : Table Func} {fs vs cs q tc tp}
    (pre : CtxRel env ρ st k live x x') (lookup : Program.Lookup env t)
    (span : Layout.Span ρ st (.ofPorts (.params vs cs q)))
    (run : Verify.bindPorts env x vs cs q tc tp = some y) :
    ∃ z, Verify.bindPorts (Program.edit env fs t) x' (ρ.vals vs) (ρ.caps cs) (ρ.quant q) tc tp = some z ∧
      CtxRel env ρ (st.bind (.params vs cs q)) k live y z := by
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨_,bv,bc⟩ := option_bind_some run
  obtain ⟨u',fr',rel⟩ := pre.fresh span.ps fr
  let extendStack (a : Ctx) : Ctx :=
    {a with names := {a.names with stackCells := tc ++ a.names.stackCells}, stackPos := tp ++ a.stackPos}
  have rel' : CtxRel env ρ {st with ps := q.packs.foldl Numbering.bind st.ps} k live
      (extendStack u) (extendStack u') := by
    refine ⟨⟨⟨rel.vs,rel.cs,rel.ps⟩,rel.calls⟩,(fun i => rel.known i),rel.vals,rel.caps,
      ?_,congrArg (tp ++ ·) rel.stack,rel.nonempty,rel.joins,rel.loop,rel.count,rel.top,rel.floor,fun i c get => (rel.handles i c get).widen ⟨fun h => h,fun h => h,rfl⟩⟩
    dsimp only [extendStack]
    rw [rel.names]; rfl
  obtain ⟨a,bv',rv⟩ := rel'.values span.vs bv
  obtain ⟨b,bc',rc⟩ := rv.capsList (cs := cs) (by
    rw [namesAfterValues bv]
    exact fun _ m => HandleOK.valid (SoundnessControl.allOk
      (Bool.and_eq_true_iff.mp (SoundnessControl.passed g)).2 _ m)) span.cs bc
  have vg : ((ρ.vals vs).all fun (_,v) => validV (Program.edit env fs t) (extendStack u').names v) =
      (vs.all fun (_,v) => validV env (extendStack u).names v) := by
    rw [rel'.names]
    apply allMap
    rintro ⟨i,v⟩
    exact validVal ρ env _ v
  have cg : ((ρ.caps cs).all fun (_,c) => validC (Program.edit env fs t) (extendStack u').names c) =
      (cs.all fun (_,c) => validC env (extendStack u).names c) := by
    rw [rel'.names]
    apply allMap
    rintro ⟨i,c⟩
    exact (lookup.validC _ _).trans (validCap ρ env _ c)
  refine ⟨b,?_,rc⟩
  rw [Verify.bindPorts,fr',Option.bind_eq_bind,Option.bind_some]
  dsimp only [extendStack] at vg cg bv' ⊢
  rw [vg,cg,g,bv']
  exact bc'

def effective (ww : WordWidth) (f : Func) : Renaming :=
  let ρ := Renaming.ofFunc (localPass ww f)
  if ρ.vs.unchanged && ρ.cs.unchanged && ρ.ps.unchanged then {} else ρ

theorem effectiveBody (f : Func) :
    (Program.opt ww f).body = renumberExpr (effective ww f) (localPass ww f).body := by
  unfold Program.opt renumberFunc effective
  dsimp only
  split
  · rw [Identity.expr]
  · rfl

theorem effectiveSpan {f : Func} {env g} (h : checkFunc env f = some g) :
    Layout.Span (effective env.wordWidth f) {} (allDefs (localPass env.wordWidth f)) := by
  unfold effective
  dsimp only
  split
  · rename_i ok
    rw [run_all] at ok
    obtain ⟨a,p⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp a
    exact ⟨(Identity.vs _).trans (Layout.dense v).2,(Identity.cs _).trans (Layout.dense c).2,
      (Identity.ps _).trans (Layout.dense p).2⟩
  · exact Layout.span h

theorem effectiveParams {f : Func} {env g} (h : checkFunc env f = some g) :
    let ρ := effective env.wordWidth f
    ρ.vals f.paramVals = f.paramVals ∧ ρ.caps f.paramCaps = f.paramCaps ∧
      Program.Fixed ρ f.quant.universals := by
  unfold effective
  dsimp only
  split
  · exact ⟨Identity.vals _,Identity.caps _,fun i _ => Identity.p i⟩
  exact ⟨(Program.parameters h).1,(Program.parameters h).2,(Program.prefixFixed h).2.2⟩

def start (s : NomScope) : Ctx := { names := s.addNom .stack 0, nextPack := s.noms.pack.length }
def first (s : NomScope) : Renaming := {ps := s.noms.pack.foldl Numbering.bind .empty}

theorem initRel {s : NomScope} (fixed : Program.Fixed ρ s) (live : Registers) :
    CtxRel p ρ (first s) .nil live (start s) (start s) := by
  have none {α : Type} (i) : (Table.nil : Table α).get i = none := by
    unfold Table.get
    generalize (i+1).log2 = n
    cases n <;> rfl
  refine ⟨⟨⟨rfl,rfl,?_⟩,fun {_} m => m⟩,?_,?_,?_,?_,rfl,rfl,?_,rfl,rfl,rfl,Nat.le_refl _,fun _ _ get => nomatch (Ctx.cap_bounds get).2⟩
  · dsimp only [start,first]
    rw [Dense.bind_count]; exact (Nat.zero_add _).symm
  · intro i w v get; rw [none] at get; cases get
  · intro i _ v get
    rw [Ctx.val,Array.getD,dite_eq_right (show ¬ i < (start s).vs.size from Nat.not_lt_of_ge (Nat.zero_le i))] at get
    cases get
  · intro i c get; cases (Ctx.cap_bounds get).2
  · simp only [start,scopes,NomScope.addNom,NomMap.modify,NomMap.get,NomMap.set,Program.mapId fixed]
  · intro j
    change (Table.nil : Table Verify.Ports).get j = ((Table.nil : Table Verify.Ports).get j).map _
    rw [none]; rfl

theorem entry {env t fs f g} (h : checkFunc env f = some g)
    (lookup : Program.Lookup env t) (ctx : ConcInit.EntryCtx env f x) (live : Registers) :
    ∃ z, ConcInit.EntryCtx (Program.edit env fs t) (Program.opt env.wordWidth f) z ∧
      CtxRel env (effective env.wordWidth f) ((params f).run {}) .nil live x z := by
  obtain ⟨s,a,scope,bind,top⟩ := ctx
  have eq : s = f.quant.universals := by
    unfold FuncQuant.scope? at scope
    split at scope <;> cases scope
    rfl
  subst s
  obtain ⟨vs,cs,fixed⟩ := effectiveParams h
  have param : Layout.Span (effective env.wordWidth f) {} (params f) := (effectiveSpan h).split.1
  obtain ⟨c,last⟩ := param.cs.split
  let st := (first f.quant.universals).bind (.params f.paramVals f.paramCaps {})
  have span : Layout.Span (effective env.wordWidth f) (first f.quant.universals)
      (.ofPorts (.params f.paramVals f.paramCaps {})) := ⟨param.vs,c,rfl⟩
  obtain ⟨b,bind',rel⟩ := (initRel fixed live).bindPorts (fs := fs) lookup span bind
  have size : a.cs.size = f.paramCaps.length := by
    have fit : Dense.Fits [] (first f.quant.universals) (start f.quant.universals) := by
      obtain ⟨_,_,opts⟩ := option_bind_some h
      obtain ⟨_,ns,opts⟩ := option_bind_some opts
      cases scope.symm.trans ns
      obtain ⟨_,g,_⟩ := option_bind_some opts
      have dense := of_decide_eq_true (SoundnessControl.passed g)
      have a := Dense.range Numbering.empty f.quant.universals.noms.pack.length rfl
      dsimp only at a
      rw [show List.range' Numbering.empty.next f.quant.universals.noms.pack.length =
        f.quant.universals.noms.pack from List.range_eq_range'.symm.trans dense.symm] at a
      exact ⟨rfl,rfl,a.1.trans (Nat.zero_add _),rfl,rfl,a.2,(fun {_} m => nomatch m),trivial⟩
    have count := (fit.bindPorts bind).cs
    change ((f.paramCaps.map Prod.fst).foldl Numbering.bind .empty).next = _ at count
    rw [Dense.bind_count,List.length_map] at count
    exact count.symm.trans (Nat.zero_add _)
  have fresh : (effective env.wordWidth f).cMap a.cs.size = st.cs.next := by
    rw [size]
    unfold Sequence at last
    rw [List.length_map] at last
    dsimp only [st,Renaming.bind,Ports.params]
    rw [Dense.bind_count,List.length_map]
    exact (List.cons.inj last).1
  obtain ⟨z,top',post⟩ := rel.bindC (c := .stackTop 0 0) trivial fresh top
  refine ⟨z,?_,?_⟩
  · have quant := congrArg FuncSig.quant (Program.same h).sig
    change (Program.opt env.wordWidth f).quant = f.quant at quant
    rw [vs,cs] at bind'
    rw [fresh,← rel.cs] at top'
    unfold ConcInit.EntryCtx
    rw [quant,(Program.optParams h).1,(Program.optParams h).2]
    exact ⟨_,_,scope,bind',top'⟩
  · simp only [params,Binders.run,Renaming.bind,Dense.fold_append,List.foldl_cons,List.foldl_nil]
    rw [size] at post
    exact post

def localExpr (ww : WordWidth) (k : Constants) (clean live : Registers) (e : Expr) :=
  deadPureDCE clean live (pureProp ww k e)

theorem namesAfterCaps {cs : CapPorts}
    (b : cs.foldlM (fun u (i,c) => u.bindC i c) x = some y) : y.names = x.names := by
  induction cs generalizing x with
  | nil => cases b; rfl
  | cons a cs ih =>
    rw [List.foldlM_cons] at b
    obtain ⟨_,hd,tl⟩ := option_bind_some b
    rw [ih tl,pushC_eq hd]; rfl

theorem scopePorts {p vs cs q tc tp} (run : bindPorts p x vs cs q tc tp = some y) :
    ScopeIncl x.names y.names := by
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,v,c⟩ := option_bind_some run
  rw [namesAfterCaps c,namesAfterValues v]
  have sub := ScopeIncl.fresh fr
  exact ⟨sub.noms,sub.pos,sub.shares⟩

theorem scopeOutputs {sig vs cs σ q} (run : outputs x sig vs cs σ q = some y) :
    ScopeIncl x.names y.names := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,v,run⟩ := option_bind_some run
  obtain ⟨_,_,c⟩ := option_bind_some run
  obtain ⟨_,_,v⟩ := option_bind_some v
  obtain ⟨_,_,c⟩ := option_bind_some c
  rw [namesAfterCaps c,namesAfterValues v]
  have sub := ScopeIncl.fresh fr
  exact ⟨sub.noms,sub.pos,sub.shares⟩

theorem scopeComplete {a vs cs w} (run : complete x a vs cs w = some y) :
    y.names = x.names := by
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,_,r⟩ := option_bind_some run
  cases r
  obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨_,_,con⟩ := option_bind_some tr
  exact (SoundnessControl.Transfer.splitEdit con).2.1

/-- Caller universals remain in scope at every lexical descent, even when
the verifier has restored a checkpoint after a sibling expression. -/
def Preserves (p q : Env) (f : Func) (ρ : Renaming) (ft : FuncTypes) (e : Expr) :=
  ∀ {x x' y st k cl l},
    ScopeIncl f.quant.universals x.names →
    TypeReplay.CheckedExpr p f ft x e → verifyExpr p f x e = some y →
    CtxRel p ρ st k (localExpr p.wordWidth k cl l e).2 x x' →
    Layout.Span ρ st (defs (localExpr p.wordWidth k cl l e).1) →
    ∃ z, verifyExpr q (Program.opt p.wordWidth f) x' (renumberExpr ρ (localExpr p.wordWidth k cl l e).1) = some z ∧
      Post (st.scan (localExpr p.wordWidth k cl l e).1) y z

theorem finish {f : Func} {env q ft g} (h : checkFunc env f = some g)
    (scope : ScopeIncl f.quant.universals x.names)
    (tr : TypeReplay.CheckedExpr env f ft x f.body)
    (run : verifyExpr env f x f.body = some y)
    (pre : CtxRel env (effective env.wordWidth f) ((params f).run {}) .nil (localExpr env.wordWidth .nil .nil .nil f.body).2 x x')
    (body : Preserves env q f (effective env.wordWidth f) ft f.body) :
    ∃ z, verifyExpr q (Program.opt env.wordWidth f) x' (Program.opt env.wordWidth f).body = some z ∧ z.calls ⊆ y.calls ∧
      z.vs.size = (Program.opt env.wordWidth f).numVals ∧ z.cs.size = (Program.opt env.wordWidth f).numCaps ∧
      z.nextPack = (Program.opt env.wordWidth f).numPacks := by
  obtain ⟨z,ok,post⟩ := body (cl := .nil) (l := .nil) scope tr run pre (effectiveSpan h).split.2
  rw [effectiveBody]
  have final : Post (Renaming.ofFunc (localPass env.wordWidth f)) y z := post
  refine ⟨z,ok,post.calls,?_⟩
  have a := final.vs
  have b := final.cs
  have c := final.ps
  unfold Program.opt renumberFunc
  dsimp only
  split <;> exact ⟨a,b,c⟩

private theorem via {α β : Type} {a : Option α} {x} {b : α → Option β} {y}
    (h : a = some x) (next : b x = some y) : (a >>= b) = some y := by
  rw [h]; exact next

theorem check {env t fs f ft}
    (lookup : Program.Lookup env t) (ctx : ConcInit.EntryCtx env f x)
    (tr : TypeReplay.CheckedExpr env f ft x f.body)
    (body : Preserves env (Program.edit env fs t) f (effective env.wordWidth f) ft f.body) :
    Program.Check env (Program.edit env fs t) f := by
  intro g h
  obtain ⟨x',ctx',pre⟩ := entry (fs := fs) h lookup ctx (localExpr env.wordWidth .nil .nil .nil f.body).2
  have sub := (ConcInit.entry_context ctx).2.2.2.2.2.2.1
  have sig := (Program.same h).sig
  have quant : (Program.opt env.wordWidth f).quant = f.quant := congrArg FuncSig.quant sig
  obtain ⟨s,a,scope,bind,top⟩ := ctx
  obtain ⟨_,_,scope',bind',top'⟩ := ctx'
  rw [quant,scope] at scope'
  cases scope'
  have orig := h
  obtain ⟨_,gSig,h⟩ := option_bind_some h
  obtain ⟨_,s',h⟩ := option_bind_some h
  cases scope.symm.trans s'
  obtain ⟨_,dense,h⟩ := option_bind_some h
  obtain ⟨_,b,h⟩ := option_bind_some h
  cases bind.symm.trans b
  obtain ⟨_,u,h⟩ := option_bind_some h
  cases top.symm.trans u
  obtain ⟨y,run,h⟩ := option_bind_some h
  obtain ⟨_,_,eq⟩ := option_bind_some h
  cases eq
  obtain ⟨z,run',calls,v,c,p⟩ := finish orig sub tr run pre body
  refine ⟨z.calls,?_,calls⟩
  unfold checkFunc
  rw [sig,lookup.validSig,quant]
  apply via gSig
  apply via scope
  apply via dense
  apply via bind'
  apply via top'
  apply via run'
  rw [v,c,p,Program.optId,nat_beq_self,nat_beq_self,nat_beq_self]
  rfl

theorem member {env : Env} {fs g f} (run : List.mapM (checkFunc env) fs = some g)
    (m : f ∈ fs) : ∃ a, checkFunc env f = some a := by
  induction fs generalizing g with
  | nil => cases m
  | cons i fs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,rest⟩ := option_bind_some run
    obtain ⟨_,tl,_⟩ := option_bind_some rest
    cases m with
    | head => exact ⟨_,hd⟩
    | tail _ m => exact ih tl m

theorem verifyOfBodies {prog : Prog} (h : verifyProg prog = .ok ())
    (bodies : ∀ {env t f ft g}, index prog = some env → Program.Lookup env t →
      f ∈ env.funcs → checkFunc env f = some g →
      Preserves env (Program.edit env (env.funcs.map (Program.opt env.wordWidth)) t) f (effective env.wordWidth f) ft f.body) :
    verifyProg (localOptProg prog) = .ok () := by
  obtain ⟨env,g,idx,_,_,_,run⟩ := checked_program h
  obtain ⟨types,col⟩ := verifyProg_collectProgTypes h
  have eq := (index_sound idx).prog
  rw [← eq] at run
  apply Program.verify h idx
  · intro f m
    obtain ⟨_,checked⟩ := member run m
    exact Program.same checked
  intro t lookup f m
  obtain ⟨_,checked⟩ := member run m
  have mem : f ∈ prog.funcs := by rw [← eq]; exact m
  obtain ⟨ft,x,_,ctx,_,tr,_⟩ := verifyProg_entry_agrees h col idx mem
  exact check lookup ctx tr (bodies idx lookup m checked)

end LambekSpec.Passes.Preservation

namespace LambekSpec.Passes.Expression
variable {ww : WordWidth}
open Verify Preservation

variable {ρ st : Renaming} {p q : Env} {f : Func} {ft : FuncTypes}
  {x x' y y' : Ctx} {k : Constants} {l cl : Registers} {e : Expr}

def foldOp (ww : WordWidth) (k : Constants) (op : PureOp) (args : List VReg) :=
  match foldValue ww k op args with
  | none => (op,args)
  | some (w,v) => (PureOp.const w v,[])

theorem purePass (ww : WordWidth) (k cl l op args d e) :
    localExpr ww k cl l (.step (.pure op args d) e) =
      let a := foldOp ww k op args
      let safe := removable cl a.1 a.2
      let b := localExpr ww (update ww k op args d) (if safe then cl.put d () else cl) l e
      if safe && (b.2.get d).isNone then b
      else (.step (propagate ww k op args d) b.1,mark b.2 (Passes.Ports.instr (propagate ww k op args d)).reads) := by
  unfold localExpr foldOp update propagate
  rw [pureProp.eq_def]
  dsimp only
  cases h : foldValue ww k op args with
  | none => rfl
  | some v => cases v; rfl

theorem pureStep (width : q.wordWidth = p.wordWidth) (op args d) (ih : Preserves p q f ρ ft e) :
    Preserves p q f ρ ft (.step (.pure op args d) e) := by
  intro x x' y st k cl l scope tr run pre span
  obtain ⟨a,step,_,next⟩ := tr.step_inv
  rw [verifyExpr,step] at run
  have rest : verifyExpr p f a e = some y := run
  have sub : ScopeIncl f.quant.universals a.names := by
    obtain ⟨_,_,bind⟩ := option_bind_some step
    obtain ⟨_,_,r⟩ := option_bind_some bind
    cases r; exact scope
  let op' := foldOp p.wordWidth k op args
  let clean := if removable cl op'.1 op'.2 then cl.put d () else cl
  let b := localExpr p.wordWidth (update p.wordWidth k op args d) clean l e
  have pass := purePass p.wordWidth k cl l op args d e
  change _ = if removable cl op'.1 op'.2 && (b.2.get d).isNone then b
      else (.step (propagate p.wordWidth k op args d) b.1,mark b.2 (Passes.Ports.instr (propagate p.wordWidth k op args d)).reads) at pass
  rw [pass] at pre span ⊢
  cases h : removable cl op'.1 op'.2 && (b.2.get d).isNone with
  | true =>
    rw [h] at pre span
    have dead : b.2.get d = none := by
      have empty := (Bool.and_eq_true_iff.mp h).2
      cases eq : b.2.get d
      · rfl
      rw [eq] at empty; cases empty
    exact ih (cl := clean) (l := l) sub next rest (pre.delete step dead) span
  | false =>
    rw [h] at pre span
    rw [ite_eq_right (show false ≠ true by decide)] at pre span ⊢
    have form : Layout.Binders.ofPorts (.instr (propagate p.wordWidth k op args d)) = ⟨[d],[],[]⟩ := by
      unfold propagate; split <;> rfl
    change Layout.Span ρ st ((Layout.Binders.ofPorts (.instr (propagate p.wordWidth k op args d))).append
      (Layout.defs b.1)) at span
    obtain ⟨head,tail⟩ := span.split
    rw [form] at head tail
    have fresh : ρ.vMap d = st.vs.next := (List.cons.inj head.vs).1
    obtain ⟨z,edge,rel⟩ := pre.retain (env' := q) width fresh step
    obtain ⟨u,ok,out⟩ := ih (cl := clean) (l := l) sub next rest rel tail
    refine ⟨u,?_,?_⟩
    · rw [renumberExpr,verifyExpr,edge]; exact ok
    rw [Layout.scan,Layout.defs.eq_def]
    dsimp only
    rw [Layout.Binders.run_append,form]
    rw [Layout.scan] at out
    exact out

theorem trap {i} : q.hasTau = p.hasTau → Preserves p q f ρ ft (.trap i) := by
  intro tau x x' y st k cl l _ _ run pre _
  rw [verifyExpr] at run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨z,take,rel⟩ := pre.useC run
  refine ⟨z,?_,rel.toPost⟩
  change verifyExpr q _ x' (.trap (ρ.cMap i)) = _
  rw [verifyExpr,tau,g]; exact take

theorem exit (width : q.wordWidth = p.wordWidth) {i c} : Preserves p q f ρ ft (.exit i c) := by
  intro x x' y st k cl l _ _ run pre _
  rw [verifyExpr] at run
  obtain ⟨_,g,run⟩ := option_bind_some run
  have val := pre.isV (i := i) (v := p.word) (Table.get_put_same l i ()) (SoundnessControl.passed g)
  obtain ⟨z,take,rel⟩ := pre.useC run
  refine ⟨z,?_,rel.toPost⟩
  change verifyExpr q _ x' (.exit (ρ.vMap i) (ρ.cMap c)) = _
  change x'.isV (ρ.vMap i) p.word = true at val
  rw [verifyExpr,show q.word = p.word by unfold Env.word; rw [width],val]; exact take

def Covers (a b : Registers) : Prop := ∀ i, b.get i = some () → a.get i = some ()

theorem Covers.refl (a) : Covers a a := fun _ h => h
theorem Covers.trans {a b d} (h : Covers a b) (g : Covers b d) : Covers a d :=
  fun i m => h i (g i m)
theorem Covers.mark {a b} (h : Covers a b) (rs) : Covers (Passes.mark a rs) b :=
  fun i m => (mark_spec a rs).2 i (h i m)
theorem Covers.put {a b} (h : Covers a b) (r) : Covers (a.put r ()) b := by
  intro i m
  by_cases eq : i = r
  · subst i; exact Table.get_put_same ..
  rw [Table.get_put_ne _ _ eq]; exact h i m

mutual
theorem covers (cl l : Registers) (e : Expr) : Covers (deadPureDCE cl l e).2 l := by
  cases e <;> rw [deadPureDCE.eq_def] <;> dsimp only <;> try exact .refl _
  case step i e =>
    cases i <;> dsimp only
    case pure op args d =>
      generalize (if removable cl op args then cl.put d () else cl) = clean
      split
      · exact covers clean l e
      · exact (covers clean l e).mark _
    all_goals exact (covers cl l e).mark _
  case call _ _ _ _ _ _ _ e => exact ((covers cl l e).mark _).mark _
  case threadJoin _ _ _ _ _ e => exact (covers cl l e).put _
  case jp _ _ _ _ b e => exact (covers cl _ e).trans (covers cl l b)
  case loop _ _ _ _ _ _ e => exact (covers cl l e).mark _
  case branch _ es => exact (coversArms cl l es).mark _
  case tailCall => exact ((Covers.refl _).mark _).mark _
  case exit => exact (Covers.refl _).put _
  all_goals exact (Covers.refl _).mark _
theorem coversArms (cl l : Registers) (es : List Expr) : Covers (deadArms cl l es).2 l := by
  cases es with
  | nil => exact .refl _
  | cons e es => exact (coversArms cl _ es).trans (covers cl l e)
end

theorem shrink {l'} (pre : CtxRel p ρ st k l x x') (h : Covers l l') : CtxRel p ρ st k l' x x' :=
  {pre with vals := fun i m => pre.vals i (h i m)}

theorem inside (pre : CtxRel p ρ st k l x x') :
    CtxRel p ρ st k l {x with floor := x.cs.size, top := none, live := 0, undo := []}
      {x' with floor := x'.cs.size, top := none, live := 0, undo := []} := by
  refine ⟨⟨⟨pre.vs,pre.cs,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,?_,pre.names,
    pre.stack,pre.nonempty,pre.joins,pre.loop,rfl,rfl,Nat.le_refl _,?_⟩
  all_goals
    intro i c get
    obtain ⟨le,lt⟩ := Ctx.cap_bounds get
    exact (Nat.not_lt_of_ge le lt).elim

theorem mapPorts (ρ : Renaming) (vs cs q tc tp) :
    Verify.ports (ρ.vals vs) (ρ.caps cs) (ρ.quant q) tc tp =
      Preservation.ports ρ (Verify.ports vs cs q tc tp) := by
  simp only [Verify.ports,Renaming.vals,Renaming.caps,Preservation.ports,List.map_map]
  rfl

theorem jp {t j vs cs ex b} (lookup : Program.Lookup p t)
    (env : q = Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t)
    (body : Preserves p q f ρ ft b) (cont : Preserves p q f ρ ft e) :
    Preserves p q f ρ ft (.jp j vs cs ex b e) := by
  subst q
  intro x x' y st k cl l scope tr run pre span
  obtain ⟨_,free,run⟩ := option_bind_some (show (_ >>= _) = some y by
    rw [verifyExpr] at run; exact run)
  cases tr with
  | @jp _ _ _ _ _ _ _ a d tc tp _ tce tpe bind checked block next =>
    subst tc tp
    dsimp only at run
    rw [bind,Option.bind_eq_bind,Option.bind_some,block] at run
    have none : (x'.joins.get j).isNone = true := by
      rw [pre.joins]
      cases m : x.joins.get j
      · rfl
      rw [m] at free; cases free
    let l₁ := (localExpr p.wordWidth k cl l b).2
    let b' := (localExpr p.wordWidth k cl l b).1
    let e' := (localExpr p.wordWidth k cl l₁ e).1
    change CtxRel p ρ st k (localExpr p.wordWidth k cl l₁ e).2 x x' at pre
    change Layout.Span ρ st ((Layout.Binders.ofPorts (.params vs cs ex)).append
      ((Layout.defs b').append (Layout.defs e'))) at span
    obtain ⟨params,span⟩ := span.split
    obtain ⟨spanB,spanE⟩ := span.split
    have smaller : CtxRel p ρ st k l₁ x x' := shrink pre (covers cl l₁ (pureProp p.wordWidth k e))
    obtain ⟨a',bind',inner⟩ := (inside smaller).bindPorts (fs := p.funcs.map (Program.opt p.wordWidth))
      lookup params bind
    obtain ⟨d',ok,post⟩ := body (cl := cl) (l := l) (scope.trans (by have inc := scopePorts bind; exact inc)) checked block inner spanB
    have mid := pre.join (j := j) (a := Verify.ports vs cs ex
        (if x.names.stackCells.isEmpty then [] else ex.cells)
        (if x.stackPos.isEmpty then [] else ex.pos)) post
      (SoundnessControl.Checkpoint.restore (x := x) bind block _ _)
      (SoundnessControl.Checkpoint.restore (x := x') bind' ok _ _)
    rw [Layout.scan] at mid
    obtain ⟨z,ok',out⟩ := cont (cl := cl) (l := l₁) (by exact scope) next run mid spanE
    refine ⟨z,?_,?_⟩
    · change verifyExpr _ _ _ (renumberExpr ρ (.jp j vs cs ex b' e')) = _
      rw [renumberExpr,verifyExpr,none]
      dsimp only
      have sc : x'.names.stackCells = x.names.stackCells := by rw [pre.names]; rfl
      rw [sc,show x'.stackPos.isEmpty = x.stackPos.isEmpty from congrArg List.isEmpty pre.stack,
        show (ρ.quant ex).cells = ex.cells from rfl,show (ρ.quant ex).pos = ex.pos from rfl]
      rw [bind',mapPorts]
      simp only [Option.bind_eq_bind,Option.bind_some]
      change verifyExpr _ _ _ (renumberExpr ρ b') = some d' at ok
      rw [ok]
      exact ok'
    · change Post (st.scan (.jp j vs cs ex b' e')) y z
      rw [Renaming.scan,Layout.scan _ b']
      exact out
  | terminal _ bad => cases bad

end LambekSpec.Passes.Expression

namespace LambekSpec.Passes.Edges
variable {ww : WordWidth}
open Verify Preservation

variable {ρ δ st : Renaming} {p q : Env} {f : Func} {ft : FuncTypes}
  {x x' y y' : Ctx} {k : Constants} {l cl : Registers} {e : Expr}
  {σ : CallSubst} {ps : List (Nat × Nat)} {ok : Nat → Prop}

theorem via {α β : Type} {a : Option α} {x} {b : α → Option β} {y}
    (h : a = some x) (next : b x = some y) : (a >>= b) = some y := by
  rw [h]; exact next

def Natural (ρ δ : Renaming) (ok : Nat → Prop) (σ : CallSubst) (ps : List (Nat × Nat)) :=
  ∀ i, ok i → ({σ with packs := ps} : CallSubst).substPack (δ.pMap i) = ρ.pMap (σ.substPack i)

def ValOk (ok : Nat → Prop) : V → Prop
  | .packTag _ _ i _ | .packSlot _ _ i .. => ok i
  | _ => True

def CapOk (ok : Nat → Prop) : C → Prop
  | .packCap _ _ i => ok i
  | .threadHandle _ _ τ => ∀ a ∈ τ.packs, ok a.2
  | _ => True

theorem Natural.val (law : Natural ρ δ ok σ ps) {v : V} (good : ValOk ok v) :
    ({σ with packs := ps} : CallSubst).substVal (δ.val v) = ρ.val (σ.substVal v) := by
  cases v <;> try rfl
  case packTag a b i d =>
    exact congrArg (fun j => ValTy.packTag a (b.map (PoolRef.subst σ.pools)) j
      (d.mapPool (PoolRef.subst σ.pools))) (law i good)
  case packSlot a b i j dep d =>
    exact congrArg (fun r => ValTy.packSlot a (b.map (PoolRef.subst σ.pools)) r j dep
      (d.mapPool (PoolRef.subst σ.pools))) (law i good)

theorem maps {α β : Type} {u v : α → β} {xs : List α}
    (h : ∀ a ∈ xs, u a = v a) : xs.map u = xs.map v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.map_cons,h a (.head _),ih (fun b m => h b (.tail _ m))]

theorem Natural.call (law : Natural ρ δ ok σ ps) {τ : CallSubst}
    (good : ∀ a ∈ τ.packs, ok a.2) {r} (run : σ.substCall τ = some r) :
    ({σ with packs := ps} : CallSubst).substCall (δ.call τ) = some (ρ.call r) := by
  obtain ⟨_,shares,eq⟩ := option_bind_some run
  cases eq
  unfold CallSubst.substCall
  apply via shares
  dsimp only [pure,Pure.pure,Renaming.call]
  rw [List.map_map,List.map_map]
  have pack : τ.packs.map (fun a => (a.1,({σ with packs := ps} : CallSubst).substPack (δ.pMap a.2))) =
      τ.packs.map (fun a => (a.1,ρ.pMap (σ.substPack a.2))) := by
    apply maps
    intro a m
    exact congrArg (a.1,·) (law _ (good a m))
  congr 2

theorem Natural.cap (law : Natural ρ δ ok σ ps) {c : C} (good : CapOk ok c)
    {r} (run : σ.substCap c = some r) :
    ({σ with packs := ps} : CallSubst).substCap (δ.cap c) = some (ρ.cap r) := by
  cases c <;> unfold CallSubst.substCap at run
  case packCap a b i =>
    cases run
    exact congrArg (fun j => some (CapTy.packCap a (b.map (PoolRef.subst σ.pools)) j)) (law i good)
  case threadHandle =>
    obtain ⟨_,call,eq⟩ := option_bind_some run
    cases eq
    apply via (law.call good call); rfl
  all_goals first
    | (obtain ⟨_,h,eq⟩ := option_bind_some run; cases eq; apply via h; rfl)
    | (cases run; rfl)


theorem Natural.vals (law : Natural ρ δ ok σ ps) {vs : List V}
    (good : ∀ v ∈ vs, ValOk ok v) :
    (vs.map δ.val).map ({σ with packs := ps} : CallSubst).substVal =
      (vs.map σ.substVal).map ρ.val := by
  rw [List.map_map,List.map_map]
  exact maps (fun v m => law.val (good v m))

theorem Natural.caps (law : Natural ρ δ ok σ ps) {cs : List C}
    (good : ∀ c ∈ cs, CapOk ok c) {ts}
    (run : cs.mapM σ.substCap = some ts) :
    (cs.map δ.cap).mapM ({σ with packs := ps} : CallSubst).substCap = some (ts.map ρ.cap) := by
  induction cs generalizing ts with
  | nil => cases run; rfl
  | cons c cs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,rest⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some rest
    cases out
    rw [List.map_cons,Verify.mapM_cons,law.cap (good c (.head _)) hd,
      ih (fun i m => good i (.tail _ m)) tl]
    rfl

theorem lookupMap (ρ δ : Renaming) (i : Nat) (xs : List (Nat × Nat)) :
    (xs.map (fun a => (δ.pMap a.1,ρ.pMap a.2))).lookup (δ.pMap i) =
      (xs.lookup i).map ρ.pMap := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,b⟩ := a
    rw [List.map_cons,List.lookup_cons,List.lookup_cons]
    by_cases h : i = j
    · subst j; rw [nat_beq_self,nat_beq_self]; rfl
    have ne : δ.pMap i ≠ δ.pMap j := fun e => h (δ.ps.injective e)
    cases a : δ.pMap i == δ.pMap j <;> cases b : i == j <;>
      first | exact ih | exact (h (Nat.beq_eq.mp b)).elim | exact (ne (Nat.beq_eq.mp a)).elim

theorem natural (ρ δ : Renaming) (σ : CallSubst)
    (miss : ∀ i, ok i → σ.packs.lookup i = none → δ.pMap i = ρ.pMap i) :
    Natural ρ δ ok σ (σ.packs.map fun a => (δ.pMap a.1,ρ.pMap a.2)) := by
  intro i h
  unfold CallSubst.substPack
  dsimp only
  rw [lookupMap]
  cases hit : σ.packs.lookup i
  · exact miss _ h hit
  · rfl

theorem localWits (ρ : Renaming) (w : ExistsWits) :
    Natural ρ ρ (fun _ => True) w.toCallSubst (ρ.wits true w).packs :=
  natural ρ ρ _ (fun _ _ _ => rfl)

theorem localCheck {s : NomScope} {q : NomQuant} {w : ExistsWits}
    (hit : witnesses s q w = true) :
    witnesses (scopes ρ s) (ρ.quant q) (ρ.wits true w) = true := by
  obtain ⟨dom,cl⟩ := Bool.and_eq_true_iff.mp hit
  cases of_decide_eq_true dom
  have eq : (ρ.wits true w).domain = ρ.quant w.domain := by
    unfold Renaming.wits ExistsWits.domain Renaming.quant
    dsimp only
    rw [List.map_map,List.map_map]; rfl
  unfold witnesses
  rw [eq,decide_eq_true rfl]
  have packs : (ρ.wits true w).packs.all (fun a => (scopes ρ s).memNom .pack a.2) =
      w.packs.all (fun a => s.memNom .pack a.2) :=
    allMap _ (fun _ => packMem ..)
  unfold NomScope.closedExistsWits NomScope.closedCallSubst ExistsWits.toCallSubst
  dsimp only
  rw [packs]
  exact cl


def TransferLaw (ρ δ : Renaming) (ok : Nat → Prop) (s : NomScope)
    (a : Verify.Ports) (w : ExistsWits) (ps : List (Nat × Nat)) :=
  witnesses s a.ex w = true →
    witnesses (scopes ρ s) (δ.quant a.ex) {w with packs := ps} = true ∧
    Natural ρ δ ok w.toCallSubst ps ∧
    (∀ v ∈ a.vs, ValOk ok v) ∧ (∀ c ∈ a.cs, CapOk ok c)

theorem guardVia {α : Type} {test : Bool} {next : Unit → Option α} {y}
    (h : test = true) (b : next () = some y) : (guard test >>= next) = some y := by
  rw [h]; exact b

theorem move {rs cs w} {a : Verify.Ports} (pre : CtxRel p ρ st k l x x')
    (used : Reads l rs) (rules : TransferLaw ρ δ ok x.names a w ps)
    (run : transfer x a rs cs w = some y) :
    ∃ z, transfer x' (Preservation.ports δ a) (rs.map ρ.vMap) (cs.map ρ.cMap)
      {w with packs := ps} = some z ∧ CtxRel p ρ st k l y z := by
  obtain ⟨_,g,rest⟩ := option_bind_some run
  obtain ⟨_,caps,consume⟩ := option_bind_some rest
  obtain ⟨h,args⟩ := Bool.and_eq_true_iff.mp (SoundnessControl.passed g)
  obtain ⟨h,pos⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨wit,cells⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨wit',law,gv,gc⟩ := rules wit
  obtain ⟨z,b,rel⟩ := pre.consume consume
  refine ⟨z,?_,rel⟩
  have va := pre.args used args
  have eq := law.vals gv
  have ca := law.caps gc caps
  unfold transfer
  apply guardVia
  · rw [pre.names,pre.stack]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨wit',cells⟩,pos⟩,?_⟩
    change x'.args _ ((a.vs.map δ.val).map ({w.toCallSubst with packs := ps} : CallSubst).substVal) = true
    rw [eq]
    exact va
  apply via ca
  exact b

theorem doneEdge {rs cs w} {a : Verify.Ports} (pre : CtxRel p ρ st k l x x')
    (used : Reads l rs) (run : complete x a rs cs w = some y) :
    ∃ z, complete x' (Preservation.ports ρ a) (rs.map ρ.vMap) (cs.map ρ.cMap)
      (ρ.wits true w) = some z ∧ CtxRel p ρ st k l y z := by
  obtain ⟨_,trans,rest⟩ := option_bind_some run
  obtain ⟨_,g,out⟩ := option_bind_some rest
  cases out
  have rules : TransferLaw ρ ρ (fun _ => True) x.names a w (ρ.wits true w).packs := by
    intro wit
    refine ⟨localCheck wit,localWits _ _,?_,?_⟩
    · intro v _; cases v <;> trivial
    · intro c _; cases c <;> try trivial
      intro _ _; trivial
  obtain ⟨z,b,rel⟩ := move pre used rules trans
  refine ⟨z,?_,rel⟩
  unfold complete
  apply via b
  rw [rel.count,g]; rfl

theorem jmp (j vs cs w) : Preserves p q f ρ ft (.jmp j vs cs w) := by
  intro x x' y st k cl l _ _ run pre _
  rw [verifyExpr] at run
  obtain ⟨a,get,run⟩ := option_bind_some run
  obtain ⟨z,b,rel⟩ := doneEdge pre (mark_spec l vs).1 run
  refine ⟨z,?_,rel.toPost⟩
  change verifyExpr _ _ _ (renumberExpr ρ (.jmp j vs cs w)) = _
  rw [renumberExpr,verifyExpr,pre.joins,get]
  exact b

theorem contLoop (vs cs w) : Preserves p q f ρ ft (.contLoop vs cs w) := by
  intro x x' y st k cl l _ _ run pre _
  rw [verifyExpr] at run
  obtain ⟨a,get,run⟩ := option_bind_some run
  obtain ⟨z,b,rel⟩ := doneEdge pre (mark_spec l vs).1 run
  refine ⟨z,?_,rel.toPost⟩
  change verifyExpr _ _ _ (renumberExpr ρ (.contLoop vs cs w)) = _
  rw [renumberExpr,verifyExpr,pre.loop,get]
  exact b


theorem loop {t rs cs w ds es ex} (lookup : Program.Lookup p t)
    (env : q = Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t)
    (body : Preserves p q f ρ ft e) :
    Preserves p q f ρ ft (.loop rs cs w ds es ex e) := by
  subst q
  intro x x' y st k cl l scope tr run pre span
  cases tr with
  | @loop _ _ _ _ _ _ _ _ a b tc tp target _ tce tpe targ complete bind next =>
    subst target tc tp
    rw [verifyExpr] at run
    dsimp only at run
    rw [complete,Option.bind_eq_bind,Option.bind_some,bind] at run
    let e' := localExpr p.wordWidth k cl l e
    change CtxRel p ρ st k (mark e'.2 rs) x x' at pre
    change Layout.Span ρ st ((Layout.Binders.ofPorts (.params ds es ex)).append
      (Layout.defs e'.1)) at span
    obtain ⟨params,span⟩ := span.split
    obtain ⟨a',comp,mid⟩ := doneEdge pre (mark_spec _ _).1 complete
    have enter (t : Verify.Ports) :
        CtxRel p ρ st k e'.2 {a with loop := some t} {a' with loop := some (Preservation.ports ρ t)} :=
      ⟨⟨⟨mid.vs,mid.cs,mid.ps⟩,mid.calls⟩,(fun i => mid.known i),mid.unmark.vals,mid.caps,
        mid.names,mid.stack,mid.nonempty,mid.joins,rfl,mid.count,mid.top,mid.floor,mid.handles⟩
    obtain ⟨b',bind',inner⟩ := (enter _).bindPorts (fs := p.funcs.map (Program.opt p.wordWidth)) lookup params bind
    obtain ⟨z,ok,post⟩ := body (cl := cl) (l := l)
      ((show ScopeIncl f.quant.universals a.names by rw [scopeComplete complete]; exact scope).trans
        (by have inc := scopePorts bind; exact inc)) next run inner span
    refine ⟨z,?_,post⟩
    change verifyExpr _ _ _ (renumberExpr ρ (.loop rs cs w ds es ex e'.1)) = _
    rw [renumberExpr,verifyExpr]
    have sc : x'.names.stackCells = x.names.stackCells := by rw [pre.names]; rfl
    dsimp only
    rw [sc,pre.stack,Expression.mapPorts]
    apply via comp
    apply via bind'
    exact ok
  | terminal _ bad => cases bad

def InScope (s : NomScope) (i : Nat) := i ∈ s.noms.pack

theorem valOk {s : NomScope} {v : V} (valid : validV p s v = true) : ValOk (InScope s) v := by
  have cl := (Bool.and_eq_true_iff.mp valid).1
  cases v <;> try trivial
  all_goals exact Program.contains_mem (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1

theorem capOk {s : NomScope} {c : C} (valid : validC p s c = true) : CapOk (InScope s) c := by
  have cl := (Bool.and_eq_true_iff.mp valid).1
  cases c <;> try trivial
  case packCap => exact Program.contains_mem (Bool.and_eq_true_iff.mp cl).1
  case threadHandle =>
    have cl := (Bool.and_eq_true_iff.mp cl).2
    unfold NomScope.closedCallSubst at cl
    iterate 3 obtain ⟨cl,_⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨_,ps⟩ := Bool.and_eq_true_iff.mp cl
    intro a m
    exact Program.contains_mem (SoundnessControl.allOk ps a m)

theorem externalLaw (ρ : Renaming) (σ : CallSubst)
    (miss : ∀ i, ok i → σ.packs.lookup i = none → ρ.pMap i = i) :
    Natural ρ {} ok σ (ρ.call σ).packs := by
  have eq : (ρ.call σ).packs =
      σ.packs.map (fun a => (({} : Renaming).pMap a.1,ρ.pMap a.2)) := by
    apply maps
    intro a _
    rw [Identity.p]
  rw [eq]
  exact natural _ _ _ (fun i m h => (Identity.p _).trans (miss i m h).symm)

theorem missing {i : Nat} {xs : List (Nat × Nat)}
    (miss : xs.lookup i = none) (mem : i ∈ xs.map Prod.fst) : False := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    obtain ⟨j,k⟩ := a
    rw [List.lookup_cons] at miss
    cases mem with
    | head => rw [nat_beq_self] at miss; cases miss
    | tail _ m =>
      cases h : i == j <;> rw [h] at miss
      · exact ih miss m
      · cases miss


def returns (sig : FuncSig) : Verify.Ports :=
  ⟨sig.retVals,sig.retCaps,sig.quant.existsQuant,[],[]⟩

theorem retLaw {sig : FuncSig} {s : NomScope} (valid : validSig p sig = true)
    (fixed : Program.Fixed ρ sig.quant.universals) (w : ExistsWits) :
    ∃ ok, TransferLaw ρ {} ok s (returns sig) w (ρ.wits false w).packs := by
  obtain ⟨out,ext,_,_,vs,cs⟩ := SoundnessControl.Transfer.sigInfo valid
  refine ⟨InScope out,?_⟩
  intro wit
  obtain ⟨dom,cl⟩ := Bool.and_eq_true_iff.mp wit
  have eq : w.domain = sig.quant.existsQuant := of_decide_eq_true dom
  refine ⟨?_,?_,fun v m => valOk (vs v m),fun c m => capOk (cs c m).2⟩
  · have keys : (ρ.wits false w).domain = w.domain := by
      unfold Renaming.wits ExistsWits.domain
      dsimp only
      rw [List.map_map]; rfl
    change witnesses _ _ (ρ.wits false w) = true
    unfold witnesses
    rw [keys,Identity.quant,dom]
    apply Bool.and_eq_true_iff.mpr
    exact ⟨rfl,(closedCall ρ s w.toCallSubst).trans cl⟩
  · apply externalLaw ρ w.toCallSubst
    intro i mem miss
    obtain ⟨_,_,a⟩ := option_bind_some ext
    obtain ⟨_,_,b⟩ := option_bind_some a
    cases b
    change i ∈ sig.quant.existsQuant.packs ++ sig.quant.universals.noms.pack at mem
    rcases List.mem_append.mp mem with m | m
    · rw [← eq] at m
      exact (missing miss m).elim
    exact fixed i m

theorem finishOk (pre : CtxRel p ρ st k l x x') (h : x.finish = true) : x'.finish = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  rw [Ctx.finish,pre.count,pre.top,a]
  cases get : x.top <;> rw [get] at b
  · cases b
  exact pre.has (c := .stackTop 0 0) b

theorem fixedPorts (a : Verify.Ports) : Preservation.ports {} a = a := by
  have vs : a.vs.map ({} : Renaming).val = a.vs := Program.mapId fun v _ => Identity.val v
  have cs : a.cs.map ({} : Renaming).cap = a.cs := Program.mapId fun c _ => Identity.cap c
  rw [Preservation.ports,vs,cs,Identity.quant]

theorem ret {g} (h : checkFunc p f = some g) (vs cs w) :
    Preserves p q f (effective p.wordWidth f) ft (.ret vs cs w) := by
  intro x x' y st k cl l _ _ run pre _
  rw [verifyExpr] at run
  obtain ⟨_,trans,rest⟩ := option_bind_some run
  obtain ⟨_,g,out⟩ := option_bind_some rest
  cases out
  obtain ⟨_,sig,_⟩ := option_bind_some h
  obtain ⟨_,rules⟩ := retLaw (s := x.names) (SoundnessControl.passed sig) (effectiveParams h).2.2 w
  obtain ⟨z,b,rel⟩ := move pre (mark_spec l vs).1 rules trans
  rw [fixedPorts,← (Program.same h).sig] at b
  refine ⟨z,?_,rel.toPost⟩
  change verifyExpr _ _ _ (renumberExpr _ (.ret vs cs w)) = _
  rw [renumberExpr,verifyExpr]
  apply via b
  apply guardVia (finishOk rel (SoundnessControl.passed g))
  rfl


end LambekSpec.Passes.Edges

namespace LambekSpec.Passes.Calls
variable {ww : WordWidth}
open Verify Preservation Edges SoundnessControl

variable {p : Env} {x x' y z : Ctx} {ρ st : Renaming} {k : Constants} {l : Registers}
  {σ τ υ : CallSubst} {s u : NomScope} {q : FuncQuant} {fresh : NomQuant} {w : ExistsWits}

/-- The domain of the substitution includes both the universal arguments
and the fresh existential names opened at the return site. -/
theorem domains (arg : instantiates x.names q σ = true)
    (op : extend q.universals q.existsQuant = some s)
    (ren : rename q.existsQuant fresh = some w) (fr : x.fresh fresh = some y) :
    Output.Closed s y.names (combine σ w) ∧
    (combine σ w).packs.map Prod.fst = s.noms.pack := by
  obtain ⟨inc,bind⟩ := SoundnessMemPack.Opening.scopeOf fr
  have dom := (Output.renames ren (SoundnessMemPack.Opening.fresh fr) {} {}).1
  simp only [instantiates,Bool.and_eq_true,decide_eq_true_iff] at arg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,cell⟩,pool⟩,brand⟩,pack⟩,handle⟩,stack⟩,pos⟩,shares⟩,_⟩ := arg
  have full := Output.combined ren bind (Output.widerSub inc cl)
  obtain ⟨_,_,op⟩ := option_bind_some op
  obtain ⟨_,_,op⟩ := option_bind_some op
  cases op
  have keys (a) : ((combine σ w).bindings a).map Prod.fst =
      q.existsQuant.toNomSet.get a ++ q.forallNoms.get a := by
    have e : (combine σ w).bindings a = w.toCallSubst.bindings a ++ σ.bindings a := by
      cases a <;> rfl
    have e' : (w.toCallSubst.bindings a).map Prod.fst = w.domain.toNomSet.get a := by
      cases a <;> rfl
    rw [e,List.map_append,e',dom]
    apply congrArg (_ ++ ·)
    cases a <;> first | assumption | exact (List.isEmpty_iff.mp stack).symm
  refine ⟨⟨?_,?_,?_⟩,keys .pack⟩
  · intro a n m
    dsimp only [NomScope.memNom] at m
    rw [NomMap.zipWith_get] at m
    apply NomScope.closed_substNom full
    right
    obtain ⟨_,hit⟩ := Complete.lookupKey (xs := (combine σ w).bindings a)
      (by rw [keys]; exact Program.contains_mem m : n ∈ _)
    rw [hit]; rfl
  · intro e m
    apply NomScope.closed_substPos full
    right
    have h : (combine σ w).pos.map Prod.fst = q.existsQuant.pos ++ q.forallPos := by
      change (w.pos ++ σ.pos).map Prod.fst = _
      rw [List.map_append,pos,show w.pos.map Prod.fst = q.existsQuant.pos from congrArg NomQuant.pos dom]
    obtain ⟨_,hit⟩ := Complete.lookupKey (xs := (combine σ w).pos)
      (by rw [h]; exact Program.contains_mem m : e.baseVar ∈ _)
    rw [hit]; rfl
  intro n m
  obtain ⟨e,hit⟩ := Complete.lookupKey (xs := σ.shares) (by rw [shares]; exact m : n ∈ _)
  exact ⟨e,hit,allOk (Bool.and_eq_true_iff.mp full).2 (n,e) (Output.lookupIn hit)⟩

private theorem totalShare {a b : ShareExpr}
    (tot : σ.shares.all (fun z => z.2.isAlwaysTotal) = true)
    (ok : a.isAlwaysTotal = true) (sub : substShare σ.shares a = some b) :
    b.isAlwaysTotal = true := by
  let env := fun _ : Nat => PosDyadic.one
  let image := fun i => (σ.shares.lookup i).getD (.varExpr i)
  let env' := fun i => ((image i).eval env).getD .one
  have h (i) : (image i).eval env = some (env' i) := by
    have hv : ∃ v, (image i).eval env = some v := by
      unfold image
      cases hit : σ.shares.lookup i with
      | none => exact ⟨_,ShareExpr.eval_varExpr _ _⟩
      | some e => exact ShareExpr.eval_of_isAlwaysTotal (allOk tot _ (Output.lookupIn hit)) _
    obtain ⟨_,eq⟩ := hv
    unfold env'
    rw [eq]; rfl
  rw [substShare_eq] at sub
  obtain ⟨_,eval⟩ := ShareExpr.eval_of_isAlwaysTotal ok env'
  change (b.eval env).isSome = true
  rw [ShareExpr.eval_subst h sub,eval]; rfl

private theorem shareKeys {xs ys : List (ShareVar × ShareExpr)}
    (run : xs.mapM (fun (v,e) => do return (v,← substShare σ.shares e)) = some ys)
    (tot : σ.shares.all (fun z => z.2.isAlwaysTotal) = true)
    (ok : xs.all (fun z => z.2.isAlwaysTotal) = true) :
    ys.map Prod.fst = xs.map Prod.fst ∧ ys.all (fun z => z.2.isAlwaysTotal) = true := by
  induction xs generalizing ys with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨i,e⟩ := a
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,rest⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some rest
    obtain ⟨_,sub,eq⟩ := option_bind_some hd
    cases eq; cases out
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨keys,all⟩ := ih tl last
    rw [List.map_cons,List.map_cons,keys]
    exact ⟨rfl,Bool.and_eq_true_iff.mpr ⟨totalShare tot first sub,all⟩⟩

theorem suspended (closed : Output.Closed s u σ)
    (tot : σ.shares.all (fun z => z.2.isAlwaysTotal) = true)
    (arg : instantiates s q τ = true) (run : σ.substCall τ = some υ) :
    instantiates u q υ = true := by
  simp only [instantiates,Bool.and_eq_true,decide_eq_true_iff] at arg ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨cl,cell⟩,pool⟩,brand⟩,pack⟩,handle⟩,stack⟩,pos⟩,shares⟩,ok⟩ := arg
  have cl' := closed.call cl run
  obtain ⟨_,sub,eq⟩ := option_bind_some run
  obtain ⟨keys,all⟩ := shareKeys sub tot ok
  cases eq
  simp only [List.map_map]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨cl',cell⟩,pool⟩,brand⟩,pack⟩,handle⟩,stack⟩,pos⟩,keys.trans shares⟩,all⟩

theorem handleSub {c d : C} (closed : Output.Closed s u σ)
    (tot : σ.shares.all (fun z => z.2.isAlwaysTotal) = true)
    (ok : HandleOK p s c) (run : σ.substCap c = some d) : HandleOK p u d := by
  cases c <;> rw [CallSubst.substCap] at run
  all_goals
    try obtain ⟨_,sub,run⟩ := option_bind_some run
    cases run
    try trivial
  obtain ⟨g,hit,valid⟩ := ok
  exact ⟨g,hit,suspended closed tot valid sub⟩

end LambekSpec.Passes.Calls


namespace LambekSpec.Passes
variable {ww : WordWidth}

/- These specialized list laws use only structural induction. -/
namespace Structural
variable {α β γ : Type} {xs : List α} {ys : List β} {f : α → Bool}

theorem present {o : Option α} : o.isSome = true ↔ ∃ a, o = some a := by
  cases o with
  | none => exact ⟨fun h => (nomatch h),fun ⟨_,h⟩ => nomatch h⟩
  | some a => exact ⟨fun _ => ⟨a,rfl⟩,fun _ => rfl⟩

theorem either {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem any : xs.any f = true ↔ ∃ a ∈ xs, f a = true := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h),fun ⟨_,m,_⟩ => nomatch m⟩
  | cons a xs ih =>
    rw [List.any_cons,either,ih]
    constructor
    · rintro (h|⟨b,m,h⟩)
      · exact ⟨_,.head _,h⟩
      exact ⟨_,.tail _ m,h⟩
    rintro ⟨b,m,h⟩
    cases m with
    | head => exact .inl h
    | tail _ m => exact .inr ⟨_,m,h⟩

theorem all (h : ∀ a ∈ xs, f a = true) : xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons,h a (.head _),ih (fun _ m => h _ (.tail _ m))]; rfl

theorem foldMore (g : β → α → Option β) (z : β) (as bs : List α) :
    (as ++ bs).foldlM g z = (as.foldlM g z >>= fun u => bs.foldlM g u) := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append,List.foldlM_cons,List.foldlM_cons]
    cases g z a <;> first | rfl | exact ih _

theorem rightFold (g : α → β → Option β) (z : β) (a : α) (as : List α) :
    (a::as).foldrM g z = (as.foldrM g z >>= g a) := by
  rw [List.foldrM,List.reverse_cons,foldMore]
  unfold List.foldrM
  cases as.reverse.foldlM (fun u b => g b u) z with
  | none => rfl
  | some u =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_cons]
    rw [List.foldlM_cons]
    cases g a u <;> rfl

theorem zipL {m : α → γ} : (xs.map m).zip ys = (xs.zip ys).map (Prod.map m id) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons => rw [List.map_cons,List.zip_cons_cons,List.zip_cons_cons,List.map_cons,ih]; rfl

theorem zipR {m : β → γ} : xs.zip (ys.map m) = (xs.zip ys).map (Prod.map id m) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons => rw [List.map_cons,List.zip_cons_cons,List.zip_cons_cons,List.map_cons,ih]; rfl

theorem zipI {m : α → β} {i} : (xs.map m).zipIdx i = (xs.zipIdx i).map (Prod.map m id) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.zipIdx_cons,List.zipIdx_cons,List.map_cons,ih]; rfl

theorem mapped {m : α → β} {g : β → Option γ} :
    (xs.map m).mapM g = xs.mapM (g ∘ m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,Verify.mapM_cons,Verify.mapM_cons,ih]; rfl

end Structural
end LambekSpec.Passes


namespace LambekSpec.Passes.Calls
variable {ww : WordWidth}
open Verify Preservation Edges SoundnessControl

variable {p : Env} {x x' y z : Ctx} {ρ st : Renaming} {k : Constants} {l : Registers}
  {σ : CallSubst} {fresh ex : NomQuant} {w : ExistsWits} {sig : FuncSig}
  {ds es : List Nat} {s : NomScope}

theorem renamePacks (ρ : Renaming) (run : rename ex fresh = some w) :
    rename ex (ρ.quant fresh) = some (ρ.wits false w) := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  have zip (as bs : List Nat) : as.zip (bs.map ρ.pMap) =
      (as.zip bs).map fun a => (a.1,ρ.pMap a.2) := by
    induction as generalizing bs with
    | nil => rfl
    | cons a xs ih =>
      cases bs with
      | nil => rfl
      | cons => rw [List.map_cons,List.zip_cons_cons,List.zip_cons_cons,List.map_cons,ih]
  unfold rename
  apply guardVia
  · dsimp only [Renaming.quant]
    rw [List.length_map]; exact passed gd
  dsimp only [Renaming.quant]
  rw [zip]; rfl

theorem substMap (ρ : Renaming) (dom : σ.packs.map Prod.fst = s.noms.pack)
    {vs cs ts} (v : ∀ a ∈ vs, validV p s a = true) (c : ∀ b ∈ cs, validC p s b = true)
    (run : List.mapM σ.substCap cs = some ts) :
    List.map (ρ.call σ).substVal vs = (vs.map σ.substVal).map ρ.val ∧
    cs.mapM (ρ.call σ).substCap = some (ts.map ρ.cap) := by
  have law : Natural ρ {} (InScope s) σ (ρ.call σ).packs :=
    externalLaw _ _ (fun i m miss => (missing miss (by rw [dom]; exact m)).elim)
  have vf := law.vals (vs := vs) fun a m => valOk (v _ m)
  have cf := law.caps (fun b m => capOk (c _ m)) run
  rw [Program.mapId (fun _ _ => Identity.val _)] at vf
  rw [Program.mapId (fun _ _ => Identity.cap _)] at cf
  exact ⟨vf,cf⟩

private def taint (x : Ctx) (σ : CallSubst) (q : NomQuant) (a : Ctx) : Ctx :=
  let cell := σ.cells.any fun (_,c) => x.names.stackCells.contains c
  let pos := cell || σ.pos.any fun (_,e) => x.stackPos.contains e.baseVar
  {a with names := {a.names with stackCells := if cell then q.cells ++ a.names.stackCells else a.names.stackCells}
          stackPos := if pos then q.pos ++ a.stackPos else a.stackPos}

private theorem tainted {a b : Ctx} (pre : CtxRel p ρ st k l x x')
    {r} (mid : CtxRel p ρ r k l a b) :
    CtxRel p ρ r k l (taint x σ fresh a) (taint x' (ρ.call σ) (ρ.quant fresh) b) := by
  refine ⟨⟨⟨mid.vs,mid.cs,mid.ps⟩,mid.calls⟩,(fun i => mid.known i),mid.vals,mid.caps,
    ?_,?_,mid.nonempty,mid.joins,mid.loop,mid.count,mid.top,mid.floor,
    fun i c get => (mid.handles i c get).widen ⟨fun h => h,fun h => h,rfl⟩⟩
  · dsimp only [taint]; rw [mid.names,pre.names]; rfl
  · dsimp only [taint]; rw [mid.stack,pre.stack,pre.names]; rfl

theorem output (pre : CtxRel p ρ st k l x x') (valid : validSig p sig = true)
    (arg : instantiates x.names sig.quant σ = true)
    (span : Layout.Span ρ st ⟨ds,es,fresh.packs⟩)
    (run : outputs x sig ds es σ fresh = some y) :
    ∃ b, outputs x' sig (ds.map ρ.vMap) (es.map ρ.cMap) (ρ.call σ) (ρ.quant fresh) = some b ∧
      CtxRel p ρ (st.bind ⟨[],ds,es,fresh.packs⟩) k l y b := by
  obtain ⟨w,ren,run⟩ := option_bind_some run
  obtain ⟨a,fr,run⟩ := option_bind_some run
  obtain ⟨b,bv,run⟩ := option_bind_some run
  obtain ⟨ts,sub,bc⟩ := option_bind_some run
  obtain ⟨s,op,_,_,v,c⟩ := Transfer.sigInfo valid
  obtain ⟨closed,keys⟩ := domains arg op ren fr
  obtain ⟨vals,caps⟩ := substMap ρ keys v (fun _ m => (c _ m).2) sub
  obtain ⟨a',fr',rel⟩ := pre.fresh span.ps fr
  obtain ⟨b',bv',mid⟩ := (tainted (σ := σ) (fresh := fresh) pre rel).bindVs span.vs bv
  have good : ∀ d ∈ ts, HandleOK p b.names d := by
    obtain ⟨_,_,bind⟩ := option_bind_some bv
    rw [namesAfterValues bind]
    intro d mem
    obtain ⟨src,m,hit⟩ := (Transfer.subMem sub).2 d mem
    exact (handleSub closed (Bool.and_eq_true_iff.mp arg).2
      (HandleOK.valid (c src m).2) hit).widen ⟨fun h => h,fun h => h,rfl⟩
  obtain ⟨d,bc',last⟩ := mid.bindCs good span.cs bc
  refine ⟨d,?_,last⟩
  unfold outputs
  apply Edges.via (renamePacks ρ ren)
  apply Edges.via fr'
  have eq : combine (ρ.call σ) (ρ.wits false w) = ρ.call (combine σ w) := by
    unfold combine Renaming.call Renaming.wits
    dsimp only
    rw [List.map_append]; rfl
  rw [eq,vals]
  apply Edges.via bv'
  apply Edges.via caps
  exact bc'

end LambekSpec.Passes.Calls

namespace LambekSpec.Passes.Calls
variable {ww : WordWidth}
open Verify Preservation Edges SoundnessControl

variable {prog : Prog} {p : Env} {t : Table Func} {f : Func} {ft : FuncTypes}
  {e : Expr} {ρ : Renaming} {fn : Nat} {sig : FuncSig}

theorem filtered {P : C → Bool} (ok : validSig p sig = true) :
    validSig p {sig with paramCaps := sig.paramCaps.filter P, retCaps := sig.retCaps.filter P}
      = true := by
  have keep {xs : List C} {Q : C → Bool} (h : xs.all Q = true) :
      (xs.filter P).all Q = true := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.all_cons,Bool.and_eq_true] at h
      rw [List.filter_cons]
      split
      · rw [List.all_cons,h.1,ih h.2]; rfl
      exact ih h.2
  unfold validSig at ok ⊢
  obtain ⟨_,run⟩ := Structural.present.mp ok
  obtain ⟨_,scope,run⟩ := option_bind_some run
  obtain ⟨_,uniq,run⟩ := option_bind_some run
  obtain ⟨_,ext,run⟩ := option_bind_some run
  obtain ⟨_,vs,cs⟩ := option_bind_some run
  obtain ⟨ins,outs⟩ := Bool.and_eq_true_iff.mp (passed cs)
  apply Structural.present.mpr
  refine ⟨(),?_⟩
  apply Edges.via scope
  apply Edges.via uniq
  apply Edges.via ext
  apply Edges.via vs
  have pass {b : Bool} (h : b = true) : (guard b : Option Unit) = some () := by rw [h]; rfl
  exact pass (Bool.and_eq_true_iff.mpr ⟨keep ins,keep outs⟩)

theorem child (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (got : Verify.child p fn = some sig) :
    Verify.child (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) fn = some sig ∧
    validSig p sig = true ∧ ∃ g, p.functions.get fn = some g ∧ sig.quant = g.quant := by
  obtain ⟨g,get,run⟩ := option_bind_some got
  obtain ⟨_,guarded,eq⟩ := option_bind_some run
  cases eq
  refine ⟨?_,filtered ((signatures idx ok).1 _ _ get),g,get,rfl⟩
  have rel := lookup fn
  rw [get] at rel
  cases hit : t.get fn <;> rw [hit] at rel
  · cases rel
  cases rel with
  | some same =>
    unfold Verify.child
    apply Edges.via hit
    rw [same.sig]
    apply Edges.via guarded
    rfl

theorem threadJoin {r c ds es fresh} (idx : index prog = some p)
    (ok : verifyProg prog = .ok ()) (lookup : Program.Lookup p t)
    (ih : Preserves p (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) f ρ ft e) :
    Preserves p (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) f ρ ft (.threadJoin r c ds es fresh e) := by
  intro x x' y st k cl l scope tr run pre span
  obtain ⟨h,fn,σ,a,sig,b,take,id,ch,out,_,next⟩ := tr.threadJoin_inv
  rw [verifyExpr,take,Option.bind_eq_bind,Option.bind_some] at run
  dsimp only at run
  rw [id] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  rw [ch,Option.bind_eq_bind,Option.bind_some,out] at run
  let body := localExpr p.wordWidth k cl l e
  change CtxRel p ρ st k (body.2.put r ()) x x' at pre
  change Layout.Span ρ st (Layout.Binders.append ⟨ds,es,fresh.packs⟩ (Layout.defs body.1)) at span
  obtain ⟨here,rest⟩ := span.split
  obtain ⟨ch',valid,g,get,quant⟩ := child idx ok lookup ch
  obtain ⟨j,hit,inst⟩ := pre.handles _ _ (Ctx.take_inv take).1
  cases hit.symm.trans get
  have arg : instantiates a.names sig.quant σ = true := by
    rw [quant]
    obtain ⟨_,_,eq⟩ := option_bind_some take
    cases eq; exact inst
  obtain ⟨a',take',rel⟩ := pre.take take
  have id' : a'.isV (ρ.vMap r) (.threadId h) = true := rel.isV (Table.get_put_same ..) id
  have small := Expression.shrink rel ((Expression.Covers.refl body.2).put r)
  obtain ⟨b',out',post⟩ := output small valid arg here out
  have sub : ScopeIncl f.quant.universals a.names := by
    obtain ⟨_,_,eq⟩ := option_bind_some take
    cases eq; exact scope
  obtain ⟨u,tail,last⟩ := ih (cl := cl) (l := l) (sub.trans (by have inc := scopeOutputs out; exact inc)) next run post rest
  refine ⟨u,?_,last⟩
  change verifyExpr _ _ _ (renumberExpr ρ (.threadJoin r c ds es fresh body.1)) = _
  rw [renumberExpr,verifyExpr]
  apply Edges.via take'
  apply guardVia id'
  apply Edges.via ch'
  apply Edges.via out'
  exact tail

end LambekSpec.Passes.Calls

namespace LambekSpec.Passes.Calls
variable {ww : WordWidth}
open Verify Preservation Edges SoundnessControl

variable {prog : Prog} {p : Env} {t : Table Func} {f : Func} {ft : FuncTypes}
  {e : Expr} {ρ st : Renaming} {x x' y : Ctx} {k : Constants} {l : Registers}
  {σ : CallSubst} {sig : FuncSig} {vs cs : List Nat} {fs gs : List Func}

private theorem gate {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (if b then (throw msg >>= k) else k ()) = .ok ()) : b = false ∧ k () = .ok () := by
  cases b
  · exact ⟨rfl,h⟩
  · cases h

theorem foreignSig {id d} (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (get : p.foreign.get id = some d) : validSig p d.sig = true := by
  rw [index_foreign idx] at get
  have mem := List.mem_of_find?_eq_some get
  rw [← (index_sound idx).prog] at mem
  rw [verifyProg,idx] at ok
  have ext := (gate (gate (gate (gate (gate (gate ok).2).2).2).2).2).1
  cases h : p.externs.all (fun e => validSig p e.sig) with
  | false => rw [h,Bool.not_false,Bool.or_true] at ext; cases ext
  | true => exact allOk h _ mem

theorem allSame (idx : index prog = some p) (ok : verifyProg prog = .ok ()) :
    ∀ a ∈ p.funcs, Program.Same a (Program.opt p.wordWidth a) := by
  obtain ⟨env,g,eq,_,_,_,checks⟩ := checked_program ok
  cases eq.symm.trans idx
  rw [← (index_sound eq).prog] at checks
  intro a m
  obtain ⟨_,check⟩ := member checks m
  exact Program.same check

private theorem filtering (P : Func → Bool)
    (inv : ∀ a b, Program.Same a b → P b = P a)
    (ok : ∀ a ∈ fs, Program.Same a (Program.opt ww a)) :
    ListMatches Program.Same (fs.filter P) ((fs.map (Program.opt ww)).filter P) := by
  induction fs with
  | nil => trivial
  | cons a fs ih =>
    have same := ok a (.head _)
    have rest := ih (fun b m => ok b (.tail _ m))
    rw [List.map_cons,List.filter_cons,List.filter_cons,inv _ _ same]
    split
    · exact ⟨same,rest⟩
    exact rest

theorem targets {target} (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (pre : CtxRel p ρ st k l x x')
    (used : Reads l (targetReads target))
    (run : resolve p x σ target = some (sig,fs)) :
    validSig p sig = true ∧ ∃ gs,
      resolve (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) x' (ρ.call σ) (ρ.target target) =
        some (sig,gs) ∧ ListMatches Program.Same fs gs := by
  have valid := signatures idx ok
  cases target <;> rw [resolve] at run
  case direct i =>
    obtain ⟨a,get,eq⟩ := option_bind_some run
    cases eq
    have rel := lookup i
    rw [get] at rel
    cases hit : t.get i <;> rw [hit] at rel
    · cases rel
    cases rel with
    | some same =>
      refine ⟨valid.1 _ _ get,[_],?_,same,True.intro⟩
      rw [Renaming.target.eq_def,resolve]
      apply Edges.via hit
      rw [same.sig]; rfl
  case extern =>
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,get,eq⟩ := option_bind_some run
    cases eq
    refine ⟨foreignSig idx ok get,[],?_,True.intro⟩
    rw [Renaming.target.eq_def,resolve]
    apply Edges.via gd
    apply Edges.via get
    rfl
  all_goals
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,hit,run⟩ := option_bind_some run
    try obtain ⟨_,guarded,run⟩ := option_bind_some run
    cases run
    have got := pre.vals _ (used _ (.head _)) _ get
    refine ⟨valid.2 _ _ hit,_,?_,filtering _ ?_ (allSame idx ok)⟩
    · rw [Renaming.target.eq_def,resolve]
      apply Edges.via got
      apply Edges.via hit
      try apply Edges.via guarded
      rfl
    intro a b same
    try unfold implements
    rw [same.sig,same.cc]

theorem arguments (pre : CtxRel p ρ st k l x x') (used : Reads l vs)
    (valid : validSig p sig = true) (run : inputs x sig vs cs σ = some y) :
    instantiates y.names sig.quant σ = true ∧ y.names = x.names ∧
    ∃ z, inputs x' sig (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.call σ) = some z ∧
      CtxRel p ρ st k l y z := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,sub,consume⟩ := option_bind_some run
  obtain ⟨arg,args⟩ := Bool.and_eq_true_iff.mp (passed gd)
  have dom : σ.packs.map Prod.fst = sig.quant.forallNoms.pack := by
    have h := arg
    iterate 5 obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  obtain ⟨_,_,v,c,_,_⟩ := Transfer.sigInfo valid
  obtain ⟨vals,caps⟩ := substMap ρ dom v (fun _ m => (c _ m).2) sub
  obtain ⟨z,cons,rel⟩ := pre.consume consume
  have names := (Transfer.splitEdit consume).2.1
  refine ⟨by rw [names]; exact arg,names,z,?_,rel⟩
  unfold inputs
  apply guardVia
  · rw [pre.names,Preservation.inst,vals]
    exact Bool.and_eq_true_iff.mpr ⟨arg,pre.args used args⟩
  apply Edges.via caps
  exact cons

theorem callsEq (same : ListMatches Program.Same fs gs) : gs.map Func.id = fs.map Func.id := by
  induction fs generalizing gs with
  | nil => cases gs <;> first | rfl | cases same
  | cons a fs ih =>
    cases gs with
    | nil => cases same
    | cons b gs =>
      obtain ⟨h,rest⟩ := same
      rw [List.map_cons,List.map_cons,h.id,ih rest]

theorem record (pre : CtxRel p ρ st k l x x') (same : ListMatches Program.Same fs gs) :
    CtxRel p ρ st k l {x with calls := fs.map Func.id ++ x.calls}
      {x' with calls := gs.map Func.id ++ x'.calls} := by
  refine ⟨⟨⟨pre.vs,pre.cs,pre.ps⟩,?_⟩,(fun i => pre.known i),pre.vals,pre.caps,pre.names,pre.stack,
    pre.nonempty,pre.joins,pre.loop,pre.count,pre.top,pre.floor,pre.handles⟩
  dsimp only
  rw [callsEq same]
  intro i m
  exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun h => pre.calls h))

theorem call {target ds es fresh} (idx : index prog = some p)
    (ok : verifyProg prog = .ok ()) (lookup : Program.Lookup p t)
    (ih : Preserves p (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) f ρ ft e) :
    Preserves p (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) f ρ ft
      (.call target vs cs ds es σ fresh e) := by
  intro x x' y st k cl l scope tr run pre span
  obtain ⟨a,step,_,next⟩ := tr.call_inv
  rw [verifyExpr,step] at run
  let body := localExpr p.wordWidth k cl l e
  change CtxRel p ρ st k (mark (mark body.2 vs) (targetReads target)) x x' at pre
  change Layout.Span ρ st (Layout.Binders.append ⟨ds,es,fresh.packs⟩ (Layout.defs body.1)) at span
  obtain ⟨here,rest⟩ := span.split
  obtain ⟨⟨sig,fs⟩,res,step⟩ := option_bind_some step
  obtain ⟨src,args,out⟩ := option_bind_some step
  obtain ⟨valid,gs,res',same⟩ := targets idx ok lookup pre (mark_spec _ _).1 res
  obtain ⟨arg,ns,b,args',rel⟩ := arguments pre.unmark (mark_spec _ _).1 valid args
  obtain ⟨_,out',post⟩ := output (record rel.unmark same) valid arg here out
  have sub : ScopeIncl f.quant.universals src.names := by rw [ns]; exact scope
  obtain ⟨u,tail,last⟩ := ih (cl := cl) (l := l) (sub.trans (by have inc := scopeOutputs out; exact inc)) next run post rest
  refine ⟨u,?_,last⟩
  change verifyExpr _ _ _ (renumberExpr ρ (.call target vs cs ds es σ fresh body.1)) = _
  rw [renumberExpr,verifyExpr]
  refine Edges.via ?_ tail
  unfold caller
  apply Edges.via res'
  apply Edges.via args'
  exact out'

end LambekSpec.Passes.Calls

namespace LambekSpec.Passes.OpenTail
variable {ww : WordWidth}
open Verify SoundnessControl Preservation

/-- Transport the result of a simultaneous substitution between two common
openings. Only the pack column also compacts the ambient names. -/
structure Action where
  name : Nat → Nat
  pack : Nat → Nat

namespace Action
variable (a : Action)

def pool : PoolRef → PoolRef
  | .var n => .var (a.name n)
  | .static => .static

def pos : PosExpr → PosExpr
  | .var n => .var (a.name n)
  | .offset n d => .offset (a.name n) d

def column {α : Type} (f : α → α) (xs : List (Nat × α)) :=
  xs.map fun z => (z.1,f z.2)

def call (σ : CallSubst) : CallSubst :=
  {σ with
    cells := column a.name σ.cells, pools := column a.pool σ.pools,
    packs := column a.pack σ.packs, handles := column a.name σ.handles, pos := column a.pos σ.pos}

def wits (w : ExistsWits) : ExistsWits :=
  ⟨column a.name w.cells,column a.pool w.pools,column a.pack w.packs,
    column a.name w.handles,column a.pos w.pos⟩

theorem combined (σ : CallSubst) (w : ExistsWits) :
    combine (a.call σ) (a.wits w) = a.call (combine σ w) := by
  simp only [combine,call,wits,column,List.map_append]

def owner : Owner PoolRef → Owner PoolRef
  | .cell c => .cell (a.name c)
  | .pool r d => .pool (a.pool r) d

def val : V → V
  | .ptr t o l h => .ptr (t.mapPool a.pool) (a.owner o) (a.pos l) (a.pos h)
  | .len n l h => .len n (a.pos l) (a.pos h)
  | .idx n l h => .idx n (a.pos l) (a.pos h)
  | .cut n l h => .cut n (a.pos l) (a.pos h)
  | .isOne n l h => .isOne n (a.pos l) (a.pos h)
  | .eqPos l h => .eqPos (a.pos l) (a.pos h)
  | .ltPos l h => .ltPos (a.pos l) (a.pos h)
  | .align c p n => .align (a.name c) (a.pos p) n
  | .closure r i j xs => .closure (a.pool r) i j (xs.map fun z => (a.pool z.1,z.2))
  | .packTag k ps i o => .packTag k (ps.map a.pool) (a.pack i) (o.mapPool a.pool)
  | .packSlot k ps i n d o => .packSlot k (ps.map a.pool) (a.pack i) n d (o.mapPool a.pool)
  | .threadId h => .threadId (a.name h)
  | v => v

def cap : C → C
  | .mem t c l h m => .mem (t.mapPool a.pool) (a.name c) (a.pos l) (a.pos h) m
  | .pad c l h m => .pad (a.name c) (a.pos l) (a.pos h) m
  | .tagTok k i c l h o n m => .tagTok k i (a.name c) (a.pos l) (a.pos h) o n m
  | .base c l h => .base (a.name c) (a.pos l) (a.pos h)
  | .poolCap r p m => .poolCap (a.pool r) p m
  | .poolDead r => .poolDead (a.pool r)
  | .reclaim r t c l h m => .reclaim (a.pool r) (t.mapPool a.pool) (a.name c) (a.pos l) (a.pos h) m
  | .packCap k ps i => .packCap k (ps.map a.pool) (a.pack i)
  | .stackFrame c l h d n b s u => .stackFrame (a.name c) (a.pos l) (a.pos h) d n b s u
  | .atomic t c l h p => .atomic (t.mapPool a.pool) (a.name c) (a.pos l) (a.pos h) p
  | .threadHandle h fn σ => .threadHandle (a.name h) fn (a.call σ)
  | c => c

theorem lookup {α : Type} (f : α → α) (xs : List (Nat × α)) (i) :
    (column f xs).lookup i = (xs.lookup i).map f := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change ((z.1,f z.2) :: column f xs).lookup i = _
    rw [List.lookup_cons,List.lookup_cons,ih]
    split <;> rfl

def Fixed {α : Type} (xs : List (Nat × α)) (f : Nat → Nat) (ns : List Nat) :=
  ∀ i ∈ ns, xs.lookup i = none → f i = i

structure Free (s : NomScope) (σ : CallSubst) : Prop where
  cell : Fixed σ.cells a.name s.noms.cell
  pool : Fixed σ.pools a.name s.noms.pool
  pack : Fixed σ.packs a.pack s.noms.pack
  handle : Fixed σ.handles a.name s.noms.handle
  pos : Fixed σ.pos a.name s.pos

variable {a} {s : NomScope} {σ : CallSubst}

theorem image {xs : List (Nat × Nat)} {f ns i} (ok : Fixed xs f ns)
    (m : ns.contains i = true) :
    ((column f xs).lookup i).getD i = f ((xs.lookup i).getD i) := by
  rw [lookup]
  cases h : xs.lookup i with
  | some => rfl
  | none => exact (ok i (memberNat.mp m) h).symm

namespace Free
variable (h : Free a s σ)
include h

theorem cellEq {i} (m : s.memNom .cell i = true) :
    (a.call σ).substCell i = a.name (σ.substCell i) := image h.cell m
theorem packEq {i} (m : s.memNom .pack i = true) :
    (a.call σ).substPack i = a.pack (σ.substPack i) := image h.pack m
theorem handleEq {i} (m : s.memNom .handle i = true) :
    (a.call σ).substHandle i = a.name (σ.substHandle i) := image h.handle m

theorem poolEq {r} (m : s.closedPoolRef r = true) :
    PoolRef.subst (a.call σ).pools r = a.pool (r.subst σ.pools) := by
  cases r with
  | static => rfl
  | var i =>
    rw [PoolRef.subst,PoolRef.subst,call,lookup]
    cases hit : σ.pools.lookup i with
    | some => rfl
    | none => exact congrArg PoolRef.var (h.pool i (memberNat.mp m) hit).symm

theorem posEq {e} (m : s.closedPosExpr e = true) :
    e.substPos (a.call σ).pos = a.pos (e.substPos σ.pos) := by
  rw [PosExpr.substPos,PosExpr.substPos,call,lookup]
  cases hit : σ.pos.lookup e.baseVar with
  | some z =>
    change (a.pos z).shift e.delta = a.pos (z.shift e.delta)
    cases e.delta <;> cases z <;> rfl
  | none =>
    have eq := h.pos _ (memberNat.mp m) hit
    change e = a.pos e
    cases e <;> dsimp only [PosExpr.baseVar] at eq <;> rw [Action.pos,eq]

theorem poolsEq {ps : List PoolRef} (m : ps.all s.closedPoolRef = true) :
    ps.map (PoolRef.subst (a.call σ).pools) = (ps.map (PoolRef.subst σ.pools)).map a.pool := by
  rw [List.map_map]
  exact Edges.maps fun r mem => h.poolEq (allOk m r mem)

theorem elemEq {t : E} (m : t.closedIn s = true) :
    (a.call σ).substElem t = (σ.substElem t).mapPool a.pool := by
  cases t <;> try rfl
  all_goals unfold CallSubst.substElem; rw [ElemTy.mapPool,ElemTy.mapPool,ElemTy.mapPool,h.poolsEq m]

theorem atomEq {t : AtomicTy PoolRef} (m : t.closedIn s = true) :
    t.mapPool (PoolRef.subst (a.call σ).pools) =
      (t.mapPool (PoolRef.subst σ.pools)).mapPool a.pool := by
  cases t <;> try rfl
  rw [AtomicTy.mapPool,AtomicTy.mapPool,AtomicTy.mapPool,h.poolsEq m]

theorem ownerEq {o : PackOwner PoolRef} (m : o.closedIn s = true) :
    o.mapPool (PoolRef.subst (a.call σ).pools) =
      (o.mapPool (PoolRef.subst σ.pools)).mapPool a.pool := by
  cases o <;> try rfl
  exact congrArg PackOwner.ro (h.poolEq m)

theorem valEq {v : V} (cl : v.closedIn s = true) :
    (a.call σ).substVal v = a.val (σ.substVal v) := by
  cases v <;> try rfl
  case threadId => exact congrArg ValTy.threadId (h.handleEq cl)
  case ptr t o l u =>
    obtain ⟨to',rng⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨ty,own⟩ := Bool.and_eq_true_iff.mp to'
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp rng
    cases o with
    | cell i =>
      change ValTy.ptr ((a.call σ).substElem t) (.cell ((a.call σ).substCell i))
        (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
      rw [h.elemEq ty,h.cellEq own,h.posEq lo,h.posEq hi]; rfl
    | pool r d =>
      change ValTy.ptr ((a.call σ).substElem t) (.pool (r.subst (a.call σ).pools) d)
        (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
      rw [h.elemEq ty,h.poolEq own,h.posEq lo,h.posEq hi]; rfl
  case closure r i j xs =>
    obtain ⟨pr,ps⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.closure (r.subst (a.call σ).pools) i j
      (xs.map fun z => (z.1.subst (a.call σ).pools,z.2)) =
      ValTy.closure (a.pool (r.subst σ.pools)) i j
      ((xs.map fun z => (z.1.subst σ.pools,z.2)).map fun z => (a.pool z.1,z.2))
    rw [h.poolEq pr,List.map_map]
    exact congrArg (fun zs => ValTy.closure (a.pool (r.subst σ.pools)) i j zs) (Edges.maps fun z m =>
      congrArg (·,z.2) (h.poolEq (allOk ps z m)))
  case packTag k ps i o =>
    obtain ⟨both,own⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨pv,rs⟩ := Bool.and_eq_true_iff.mp both
    change ValTy.packTag k (ps.map (PoolRef.subst (a.call σ).pools)) ((a.call σ).substPack i)
      (o.mapPool (PoolRef.subst (a.call σ).pools)) = _
    rw [h.poolsEq rs,h.packEq pv,h.ownerEq own]; rfl
  case packSlot k ps i n d o =>
    obtain ⟨both,own⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨pv,rs⟩ := Bool.and_eq_true_iff.mp both
    change ValTy.packSlot k (ps.map (PoolRef.subst (a.call σ).pools)) ((a.call σ).substPack i) n d
      (o.mapPool (PoolRef.subst (a.call σ).pools)) = _
    rw [h.poolsEq rs,h.packEq pv,h.ownerEq own]; rfl
  case align c e n =>
    obtain ⟨m,p⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.align ((a.call σ).substCell c) (e.substPos (a.call σ).pos) n = _
    rw [h.cellEq m,h.posEq p]; rfl
  case len n l u =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.len n (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
    rw [h.posEq lo,h.posEq hi]; rfl
  case idx n l u =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.idx n (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
    rw [h.posEq lo,h.posEq hi]; rfl
  case cut n l u =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.cut n (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
    rw [h.posEq lo,h.posEq hi]; rfl
  case isOne n l u =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.isOne n (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
    rw [h.posEq lo,h.posEq hi]; rfl
  case eqPos l u =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.eqPos (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
    rw [h.posEq lo,h.posEq hi]; rfl
  case ltPos l u =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp cl
    change ValTy.ltPos (l.substPos (a.call σ).pos) (u.substPos (a.call σ).pos) = _
    rw [h.posEq lo,h.posEq hi]; rfl

theorem callEq {τ r} (cl : s.closedCallSubst τ = true) (run : σ.substCall τ = some r) :
    (a.call σ).substCall τ = some (a.call r) := by
  simp only [NomScope.closedCallSubst,Bool.and_eq_true] at cl
  obtain ⟨⟨⟨⟨⟨⟨cs,ps⟩,_⟩,ks⟩,hs⟩,ls⟩,_⟩ := cl
  obtain ⟨_,shares,eq⟩ := option_bind_some run
  cases eq
  unfold CallSubst.substCall
  apply Edges.via shares
  dsimp only [pure,Pure.pure]
  apply congrArg some
  unfold call
  simp only [column,List.map_map]
  congr 1
  · exact Edges.maps fun z m => congrArg (z.1,·) (h.cellEq (allOk cs z m))
  · exact Edges.maps fun z m => congrArg (z.1,·) (h.poolEq (allOk ps z m))
  · exact Edges.maps fun z m => congrArg (z.1,·) (h.packEq (allOk ks z m))
  · exact Edges.maps fun z m => congrArg (z.1,·) (h.handleEq (allOk hs z m))
  · exact Edges.maps fun z m => congrArg (z.1,·) (h.posEq (allOk ls z m))

theorem capEq {c d : C} (cl : c.closedIn s = true) (run : σ.substCap c = some d) :
    (a.call σ).substCap c = some (a.cap d) := by
  cases c <;> rw [CallSubst.substCap] at run ⊢
  case threadHandle =>
    obtain ⟨m,sub⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨_,edge,out⟩ := option_bind_some run
    cases out
    apply Edges.via (h.callEq sub edge)
    rw [h.handleEq m]; rfl
  all_goals
    first
    | (obtain ⟨_,edge,out⟩ := option_bind_some run; cases out; apply Edges.via edge)
    | cases run
    try rfl
  case poolDead => rw [h.poolEq cl]; rfl
  case poolCap => rw [h.poolEq (Bool.and_eq_true_iff.mp cl).1]; rfl
  case packCap =>
    obtain ⟨m,ps⟩ := Bool.and_eq_true_iff.mp cl
    rw [h.packEq m,h.poolsEq ps]; rfl
  case base =>
    obtain ⟨m,r⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp r
    rw [h.cellEq m,h.posEq lo,h.posEq hi]; rfl
  all_goals obtain ⟨u,_⟩ := Bool.and_eq_true_iff.mp cl
  case pad | tagTok =>
    obtain ⟨m,r⟩ := Bool.and_eq_true_iff.mp u
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp r
    rw [h.cellEq m,h.posEq lo,h.posEq hi]; rfl
  all_goals obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp u
  case stackFrame =>
    obtain ⟨m,r⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp r
    rw [h.cellEq m,h.posEq lo,h.posEq hi]; rfl
  all_goals
    obtain ⟨m,r⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp r
    rw [h.cellEq m,h.posEq lo,h.posEq hi]
  case mem => rw [h.elemEq v]; rfl
  case atomic => rw [h.atomEq v]; rfl
  case reclaim =>
    obtain ⟨p,t⟩ := Bool.and_eq_true_iff.mp v
    rw [h.poolEq p,h.elemEq t]; rfl

theorem capsEq {cs ds : List C} (cl : ∀ c ∈ cs, c.closedIn s = true)
    (run : cs.mapM σ.substCap = some ds) :
    cs.mapM (a.call σ).substCap = some (ds.map a.cap) := by
  induction cs generalizing ds with
  | nil => cases run; rfl
  | cons c cs ih =>
    rw [Verify.mapM_cons] at run ⊢
    obtain ⟨_,hd,rest⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some rest
    cases out
    rw [h.capEq (cl c (.head _)) hd,ih (fun i m => cl i (.tail _ m)) tl]
    rfl

end Free
end Action

def startAt (s : NomScope) := (Tail.names s).foldl max 0 + 1

def shift (i j : Nat) (f : Nat → Nat) (n : Nat) := if n < i then f n else j + (n-i)

def action (ρ : Renaming) (s u : NomScope) : Action :=
  ⟨shift (startAt s) (startAt u) id, shift (startAt s) (startAt u) ρ.pMap⟩

variable {s u : NomScope} {ρ : Renaming} {ex q : NomQuant} {w : ExistsWits} {σ : CallSubst}

theorem old {n} (m : n ∈ Tail.names s) (j f) : shift (startAt s) j f n = f n :=
  ite_eq_left (show n < startAt s from Nat.succ_le_succ ((Tail.upper _ 0).2 n m))

theorem oldCell {n} (m : s.memNom .cell n = true) : (action ρ s u).name n = n :=
  old (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inl (List.mem_append.mpr (.inr (memberNat.mp m))))))))) _ id

theorem oldHandle {n} (m : s.memNom .handle n = true) : (action ρ s u).name n = n :=
  old (List.mem_append.mpr (.inr (memberNat.mp m))) _ id

theorem oldPack {n} (m : s.memNom .pack n = true) : (action ρ s u).pack n = ρ.pMap n :=
  old (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (memberNat.mp m))))) _ _

theorem oldPool {n} (m : s.memNom .pool n = true) : (action ρ s u).name n = n :=
  old (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inr (memberNat.mp m))))))) _ id

theorem oldPos {n} (m : s.pos.contains n = true) : (action ρ s u).name n = n :=
  old (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inl (List.mem_append.mpr (.inl (memberNat.mp m))))))))) _ id

theorem actual (ρ : Renaming) (u : NomScope) (cl : s.closedCallSubst σ = true) :
    (action ρ s u).call σ = ρ.call σ := by
  simp only [NomScope.closedCallSubst,Bool.and_eq_true] at cl
  obtain ⟨⟨⟨⟨⟨⟨cs,ps⟩,_⟩,ks⟩,hs⟩,ls⟩,_⟩ := cl
  unfold Action.call Renaming.call Action.column
  congr 1
  · exact Program.mapId fun z m => congrArg (z.1,·) (oldCell (allOk cs z m))
  · apply Program.mapId
    rintro ⟨i,r⟩ mem
    have cl := allOk ps (i,r) mem
    cases r with
    | static => rfl
    | var => exact congrArg (fun n => (i,PoolRef.var n)) (oldPool cl)
  · exact Edges.maps fun z m => congrArg (z.1,·) (oldPack (allOk ks z m))
  · exact Program.mapId fun z m => congrArg (z.1,·) (oldHandle (allOk hs z m))
  · apply Program.mapId
    rintro ⟨i,e⟩ mem
    have cl := allOk ls (i,e) mem
    cases e with
    | var => exact congrArg (fun n => (i,PosExpr.var n)) (oldPos cl)
    | offset _ b => exact congrArg (fun n => (i,PosExpr.offset n b)) (oldPos cl)

theorem shiftRange (i j len f) :
    (List.range' i len).map (shift i j f) = List.range' j len := by
  have aux (n k : Nat) :
      (List.range' (i+k) n).map (shift i j f) = List.range' (j+k) n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ,List.range'_succ,List.map_cons,Nat.add_assoc,Nat.add_assoc j,ih (k+1)]
      unfold shift
      rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),Nat.add_sub_cancel_left]
  exact aux len 0

theorem zipColumn {α : Type} (f : α → α) (xs : List Nat) (ys : List α) :
    xs.zip (ys.map f) = Action.column f (xs.zip ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons i xs ih =>
    cases ys with
    | nil => rfl
    | cons => rw [List.map_cons,List.zip_cons_cons,List.zip_cons_cons,ih]; rfl

theorem opening (ρ : Renaming) (u : NomScope) (run : rename ex (Tail.common s q) = some w) :
    rename ex (Tail.common u q) = some ((action ρ s u).wits w) := by
  obtain ⟨_,gd,out⟩ := option_bind_some run
  cases out
  unfold rename
  apply Edges.guardVia
  · have guardOk := passed gd
    simp only [Tail.common,List.length_range'] at guardOk ⊢
    exact guardOk
  have ranges (n) : List.range' (startAt u) n =
      (List.range' (startAt s) n).map (action ρ s u).name := (shiftRange _ _ _ _).symm
  have packs (n) : List.range' (startAt u) n =
      (List.range' (startAt s) n).map (action ρ s u).pack := (shiftRange _ _ _ _).symm
  have pools (n) : (List.range' (startAt u) n).map PoolRef.var =
      ((List.range' (startAt s) n).map PoolRef.var).map (action ρ s u).pool := by
    rw [ranges,List.map_map,List.map_map]; rfl
  have pos (n) : (List.range' (startAt u) n).map PosExpr.var =
      ((List.range' (startAt s) n).map PosExpr.var).map (action ρ s u).pos := by
    rw [ranges,List.map_map,List.map_map]; rfl
  rw [show (Tail.common u q).cells = _ from ranges q.cells.length,
      show (Tail.common u q).pools.map PoolRef.var = _ from pools q.pools.length,
      show (Tail.common u q).packs = _ from packs q.packs.length,
      show (Tail.common u q).handles = _ from ranges q.handles.length,
      show (Tail.common u q).pos.map PosExpr.var = _ from pos q.pos.length,
      zipColumn,zipColumn,zipColumn,zipColumn,zipColumn]
  rfl

variable {r : ExistsWits} {fq : FuncQuant} {base : NomScope}

private theorem left {α : Type} {xs ys : List (Nat × α)} {es us : List Nat} {f}
    (dom : xs.map Prod.fst = es.filter (!(ys.map Prod.fst).contains ·))
    (inv : es.filter (!(xs.map Prod.fst).contains ·) = ys.map Prod.fst)
    (fix : ∀ i ∈ us, f i = i) : Action.Fixed (xs ++ ys) f (es ++ us) := by
  intro i m miss
  rcases List.mem_append.mp m with hit | hit
  · obtain ⟨_,get⟩ := Complete.lookupKey (xs := xs ++ ys)
      (by rw [List.map_append]; exact (Tail.partition dom.symm inv i).mpr hit : i ∈ _)
    cases miss.symm.trans get
  exact fix i hit

theorem caller (scope : ScopeIncl fq.universals s) (fixed : Program.Fixed ρ fq.universals)
    (ext : extend fq.universals fq.existsQuant = some base)
    (inv : minus fq.existsQuant (minus fq.existsQuant w.domain) = w.domain)
    (dom : r.domain = minus fq.existsQuant w.domain) (u : NomScope) :
    (action ρ s u).Free base (combine w.toCallSubst r) := by
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,_,eq⟩ := option_bind_some ext
  cases eq
  rw [← dom] at inv
  constructor
  · apply left (congrArg NomQuant.cells dom) (congrArg NomQuant.cells inv)
    intro n m
    exact oldCell (scope.noms (s := .cell) (memberNat.mpr m))
  · apply left (congrArg NomQuant.pools dom) (congrArg NomQuant.pools inv)
    intro n m
    exact oldPool (scope.noms (s := .pool) (memberNat.mpr m))
  · apply left (congrArg NomQuant.packs dom) (congrArg NomQuant.packs inv)
    intro n m
    exact (oldPack (scope.noms (s := .pack) (memberNat.mpr m))).trans (fixed n m)
  · apply left (congrArg NomQuant.handles dom) (congrArg NomQuant.handles inv)
    intro n m
    exact oldHandle (scope.noms (s := .handle) (memberNat.mpr m))
  · apply left (congrArg NomQuant.pos dom) (congrArg NomQuant.pos inv)
    intro n m
    exact oldPos (scope.pos (memberNat.mpr m))

private theorem right {α : Type} {xs ys : List (Nat × α)} {es us : List Nat} {f}
    (dom : xs.map Prod.fst = es) (args : ys.map Prod.fst = us) :
    Action.Fixed (xs ++ ys) f (es ++ us) := by
  intro i m miss
  obtain ⟨_,get⟩ := Complete.lookupKey (xs := xs ++ ys)
    (by rw [List.map_append,dom,args]; exact m : i ∈ _)
  cases miss.symm.trans get

theorem callee (arg : instantiates s fq σ = true)
    (ext : extend fq.universals fq.existsQuant = some base)
    (dom : r.domain = fq.existsQuant) (a : Action) :
    a.Free base (combine σ r) := by
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,_,eq⟩ := option_bind_some ext
  cases eq
  simp only [instantiates,Bool.and_eq_true,decide_eq_true_iff] at arg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,cell⟩,pool⟩,_⟩,pack⟩,handle⟩,_⟩,pos⟩,_⟩,_⟩ := arg
  exact ⟨right (congrArg NomQuant.cells dom) cell,right (congrArg NomQuant.pools dom) pool,
    right (congrArg NomQuant.packs dom) pack,right (congrArg NomQuant.handles dom) handle,
    right (congrArg NomQuant.pos dom) pos⟩

variable {p : Env} {sig src : FuncSig} {cs : List C} {b : ExistsWits}

theorem results (valid : validSig p sig = true) {a : Action}
    (free : ∀ t, extend sig.quant.universals sig.quant.existsQuant = some t →
      a.Free t (combine σ r))
    (caps : sig.retCaps.mapM (combine σ r).substCap = some cs) :
    sig.retVals.map (combine (a.call σ) (a.wits r)).substVal =
      (sig.retVals.map (combine σ r).substVal).map a.val ∧
    sig.retCaps.mapM (combine (a.call σ) (a.wits r)).substCap = some (cs.map a.cap) := by
  obtain ⟨t,op,_,_,vs,ks⟩ := Transfer.sigInfo valid
  have act := free t op
  rw [Action.combined,List.map_map]
  exact ⟨Edges.maps fun v m => act.valEq (Bool.and_eq_true_iff.mp (vs v m)).1,
    act.capsEq (fun c m => (Bool.and_eq_true_iff.mp (ks c m).2).1) caps⟩

theorem compare (srcOk : validSig p src = true) (dstOk : validSig p sig = true)
    (scope : ScopeIncl src.quant.universals s) (fixed : Program.Fixed ρ src.quant.universals)
    (arg : instantiates s sig.quant σ = true) (cl : s.closedExistsWits w = true)
    (inv : minus src.quant.existsQuant (minus src.quant.existsQuant w.domain) = w.domain)
    (lhs : rename (minus src.quant.existsQuant w.domain) (Tail.common s q) = some r)
    (rhs : rename sig.quant.existsQuant (Tail.common s q) = some b)
    (vs : src.retVals.map (combine w.toCallSubst r).substVal =
      sig.retVals.map (combine σ b).substVal)
    (lc : src.retCaps.mapM (combine w.toCallSubst r).substCap = some cs)
    (rc : sig.retCaps.mapM (combine σ b).substCap = some cs) (u : NomScope) :
    let a := action ρ s u
    let l := combine (ρ.wits false w).toCallSubst (a.wits r)
    let d := combine (ρ.call σ) (a.wits b)
    src.retVals.map l.substVal = sig.retVals.map d.substVal ∧
    src.retCaps.mapM l.substCap = some (cs.map a.cap) ∧
    sig.retCaps.mapM d.substCap = some (cs.map a.cap) := by
  have ld := (Output.renames lhs (Tail.fresh s q) {} {}).1
  have rd := (Output.renames rhs (Tail.fresh s q) {} {}).1
  have l := results srcOk (fun _ op => caller scope fixed op inv ld u) lc
  have d := results dstOk (fun _ op => callee arg op rd (action ρ s u)) rc
  have cl' : s.closedCallSubst σ = true := by
    simp only [instantiates,Bool.and_eq_true] at arg
    exact arg.1.1.1.1.1.1.1.1.1
  rw [actual ρ u (σ := w.toCallSubst) cl,vs] at l
  rw [actual ρ u cl'] at d
  exact ⟨l.1.trans d.1.symm,l.2,d.2⟩

def stackOK (ww : WordWidth) (f : Func) (fs : List Func) :=
  !fs.isEmpty && fs.all fun g => decide (g.cc = f.cc) &&
    stackArgs ww g.cc (signature g).paramVals ≤ stackArgs ww f.cc (signature f).paramVals

theorem stack {f f' fs gs} (same : Program.Same f f') (rel : ListMatches Program.Same fs gs) :
    stackOK ww f' gs = stackOK ww f fs := by
  have empty : gs.isEmpty = fs.isEmpty := by cases fs <;> cases gs <;> first | rfl | cases rel
  rw [stackOK,stackOK,empty,same.cc,same.sig]
  apply congrArg (Bool.and _)
  clear empty
  induction fs generalizing gs with
  | nil => cases gs <;> first | rfl | cases rel
  | cons g fs ih =>
    cases gs with
    | nil => cases rel
    | cons h gs =>
      obtain ⟨eq,tl⟩ := rel
      rw [List.all_cons,List.all_cons,eq.cc,eq.sig,ih tl]

theorem domain (ρ : Renaming) (w : ExistsWits) : (ρ.wits false w).domain = w.domain := by
  unfold Renaming.wits ExistsWits.domain
  dsimp only
  rw [List.map_map]; rfl

theorem external {x x' : Ctx} {st k l} (pre : CtxRel p ρ st k l x x') (σ w) :
    (x'.external (ρ.call σ) && x'.external (ρ.wits false w).toCallSubst &&
      x'.names.closedExistsWits (ρ.wits false w)) =
    (x.external σ && x.external w.toCallSubst && x.names.closedExistsWits w) := by
  rw [Ctx.external,Ctx.external,Ctx.external,Ctx.external,pre.names,pre.stack]
  exact congrArg (Bool.and _) (closedCall ρ x.names w.toCallSubst)

open Edges
theorem tailCall {prog : Prog} {t : Table Func} {f : Func} {ft : FuncTypes}
    {target vs ks g} (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (checked : checkFunc p f = some g) :
    Preserves p (Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t) f (effective p.wordWidth f) ft
      (.tailCall target vs ks σ w) := by
  intro x x' y st k cl l scope _ run pre _
  let ρ := effective p.wordWidth f
  change CtxRel p ρ st k (mark (mark l vs) (targetReads target)) x x' at pre
  rw [verifyExpr] at run
  have internal : Entry.Internal (ρ.target target) := by
    intro n eq
    cases target <;> first | cases eq | cases run
    cases run
  unfold tail at run
  split at run <;> try contradiction
  obtain ⟨⟨sig,fs⟩,res,run⟩ := option_bind_some run
  obtain ⟨_,abi,run⟩ := option_bind_some run
  obtain ⟨_,ext,run⟩ := option_bind_some run
  obtain ⟨a,input,run⟩ := option_bind_some run
  obtain ⟨_,done,run⟩ := option_bind_some run
  obtain ⟨_,inv,run⟩ := option_bind_some run
  obtain ⟨r,lhs,run⟩ := option_bind_some run
  obtain ⟨b,rhs,run⟩ := option_bind_some run
  obtain ⟨_,vals,run⟩ := option_bind_some run
  obtain ⟨cs,lc,run⟩ := option_bind_some run
  obtain ⟨cs',rc,run⟩ := option_bind_some run
  obtain ⟨_,caps,out⟩ := option_bind_some run
  cases out
  cases of_decide_eq_true (passed caps)
  obtain ⟨valid,gs,res',same⟩ := Calls.targets idx ok lookup pre (mark_spec _ _).1 res
  obtain ⟨arg,ns,z,args',rel⟩ := Calls.arguments pre.unmark (mark_spec _ _).1 valid input
  obtain ⟨_,sigOk,_⟩ := option_bind_some checked
  let rest := minus f.quant.existsQuant w.domain
  have inside : ScopeIncl f.quant.universals a.names := by rw [ns]; exact scope
  have closed : a.names.closedExistsWits w = true := by
    rw [ns]; exact (Bool.and_eq_true_iff.mp (passed ext)).2
  obtain ⟨vs',lc',rc'⟩ := compare (src := signature f) (s := a.names) (q := rest)
    (passed sigOk) valid inside (effectiveParams checked).2.2 arg closed
    (of_decide_eq_true (passed inv)) lhs rhs (of_decide_eq_true (passed vals)) lc rc z.names
  have lhs' := opening (s := a.names) (q := rest) (ex := rest) ρ z.names lhs
  have rhs' := opening (s := a.names) (q := rest) (ex := sig.quant.existsQuant) ρ z.names rhs
  have eq := Program.same checked
  have quant : (Program.opt p.wordWidth f).quant = f.quant := congrArg FuncSig.quant eq.sig
  have rv : (Program.opt p.wordWidth f).retVals = f.retVals := congrArg FuncSig.retVals eq.sig
  have rk : (Program.opt p.wordWidth f).retCaps = f.retCaps := congrArg FuncSig.retCaps eq.sig
  refine ⟨_,?_,(Calls.record rel same).toPost⟩
  change verifyExpr _ _ _ (renumberExpr ρ (.tailCall target vs ks σ w)) = _
  rw [renumberExpr,verifyExpr]
  unfold tail
  split
  · exact (internal _ (by assumption)).elim
  apply Edges.via res'
  apply guardVia ((stack (ww := p.wordWidth) eq same).trans (passed abi))
  apply guardVia ((external pre σ w).trans (passed ext))
  apply Edges.via args'
  apply guardVia (finishOk rel (passed done))
  dsimp only
  rw [domain,quant,rv,rk]
  apply Edges.via inv
  apply Edges.via lhs'
  apply Edges.via rhs'
  apply guardVia (decide_eq_true vs')
  apply Edges.via lc'
  apply Edges.via rc'
  apply guardVia (decide_eq_true rfl)
  rfl

end LambekSpec.Passes.OpenTail

namespace LambekSpec.Passes.Arms
variable {ww : WordWidth}
open Verify SoundnessControl SoundnessControl.Checkpoint
open SoundnessBranch (putV putC)
open Preservation Layout

variable {p q : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l : Registers} {a : Arm} {ls : List Arm} {f : Func} {ft : FuncTypes}

/-- Installation uses already reserved empty slots. Keep an undo proof for
each verifier independently so the next alternative sees the parent scope. -/
def Track (t x : Ctx) := Ctx.Recorded t x.arrays x.undo

private theorem extendBlank {α : Type} {a b : Array (Option α)} {ps}
    (h : Blank a ps) (le : a.size ≤ b.size) (same : ∀ j, b.getD j none = a.getD j none) :
    Blank b ps := by
  refine ⟨h.1,fun k m => ?_⟩
  obtain ⟨lt,atK⟩ := Array.getElem?_eq_some_iff.mp (h.2 k m)
  have he := same k
  rw [Array.getD,dite_eq_left (Nat.lt_of_lt_of_le lt le),Array.getD,dite_eq_left lt] at he
  exact Array.getElem?_eq_some_iff.mpr ⟨_,he.trans atK⟩



theorem extendSpace {x y a} (h : Space x a) (ex : Ctx.Extends x.arrays y.arrays) :
    Space y a := ⟨extendBlank h.1 ex.vs ex.vals,extendBlank h.2 ex.cs ex.caps⟩

theorem reserveAll {xs : List Arm} {y} (run : xs.foldlM reserve x = some y) :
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
      apply extendSpace _ ex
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

theorem activateTrack {a y} (space : Space x a) (run : activate x a = some y) :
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
  have vals {u : Ctx} {ps} (r : Track x u) (sp : Blank u.vs ps) :
      Track x (ps.foldl putV u) ∧ (ps.foldl putV u).cs = u.cs := by
    induction ps generalizing u with
    | nil => exact ⟨r,rfl⟩
    | cons a ps ih =>
      obtain ⟨i,v⟩ := a
      have e := sp.2 i (.head _)
      apply ih (u := putV u (i,v)) _ sp.tail
      unfold Track; dsimp only [putV,Ctx.arrays]; apply Ctx.Recorded.val r
      · rw [Array.size_setIfInBounds]; obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp e; exact lt
      dsimp only [Ctx.restore,Ctx.arrays,putV]
      rw [undoSet e]; exact .refl _
  have caps {u : Ctx} {ps} (r : Track x u) (sp : Blank u.cs ps) :
      Track x (ps.foldl putC u) := by
    induction ps generalizing u with
    | nil => exact r
    | cons a ps ih =>
      obtain ⟨i,v⟩ := a
      have e := sp.2 i (.head _)
      apply ih (u := putC u (i,v)) _ sp.tail
      unfold Track; dsimp only [putC,Ctx.arrays]; apply Ctx.Recorded.cap r
      · rw [Array.size_setIfInBounds]; obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp e; exact lt
      dsimp only [Ctx.restore,Ctx.arrays,putC]
      rw [undoSet e]; exact .refl _
  obtain ⟨r,eq⟩ := vals recorded sv
  exact caps (u := a.vs.foldl putV z) r (by rw [eq]; exact sc)

def arm (ρ : Renaming) (a : Arm) : Arm :=
  {a with
    vs := ρ.vals a.vs, cs := ρ.caps a.cs, q := ρ.quant a.q, move := a.move.map ρ.cMap}

def slots (a : Arm) : Binders :=
  if a.shared then .empty else .ofPorts (.params a.vs a.cs a.q)

def blocks : List Arm → Binders
  | [] => .empty
  | a::as => (slots a).append (blocks as)

private theorem push {α : Type} {ps : List (Nat × α)} {ar : Array (Option α)}
    (range : Sequence id ar.size (ps.map Prod.fst)) :
    ∃ b, ps.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none)
      ar = some b := by
  induction ps generalizing ar with
  | nil => exact ⟨_,rfl⟩
  | cons z ps ih =>
    obtain ⟨i,v⟩ := z
    obtain ⟨eq,seq⟩ := List.cons.inj range
    change i = ar.size at eq
    subst i
    obtain ⟨b,run⟩ := ih (ar := ar.push none) (by rw [Array.size_push]; exact seq)
    rw [List.foldlM_cons]
    refine ⟨b,?_⟩
    dsimp only
    rw [nat_beq_self]; exact run

theorem reserveOne (pre : CtxRel p ρ st k l x x') (span : Layout.Span ρ st (slots a))
    (run : reserve x a = some y) :
    ∃ z, reserve x' (arm ρ a) = some z ∧ CtxRel p ρ ((slots a).run st) k l y z ∧
      y.toScope = x.toScope := by
  cases sh : a.shared with
  | true =>
    rw [reserve,sh] at run
    cases run
    rw [slots,sh]
    exact ⟨x',by rw [reserve,show (arm ρ a).shared = true from sh]; rfl,pre,rfl⟩
  | false =>
    rw [slots,sh,ite_eq_right (by decide)] at span ⊢
    obtain ⟨v,c,d⟩ := span
    obtain ⟨vs,bv⟩ := push (ps := ρ.vals a.vs) (ar := x'.vs) (by
      simp only [Sequence,Renaming.vals,List.map_map,List.length_map,pre.vs]
      simp only [Sequence,Binders.ofPorts,Passes.Ports.params,List.length_map,List.map_map] at v; exact v)
    obtain ⟨cs,bc⟩ := push (ps := ρ.caps a.cs) (ar := x'.cs) (by
      simp only [Sequence,Renaming.caps,List.map_map,List.length_map,pre.cs]
      simp only [Sequence,Binders.ofPorts,Passes.Ports.params,List.length_map,List.map_map] at c; exact c)
    have ps : (ρ.quant a.q).packs = List.range' x'.nextPack (ρ.quant a.q).packs.length := by
      rw [pre.ps,Renaming.quant,List.length_map]; exact d
    have target : ∃ z, reserve x' (arm ρ a) = some z := by
      unfold reserve
      rw [show (arm ρ a).shared = false from sh,ite_eq_right (by decide)]
      refine ⟨{x' with vs,cs,nextPack := x'.nextPack+(ρ.quant a.q).packs.length},?_⟩
      apply Edges.guardVia (decide_eq_true ps)
      apply Edges.via bv
      apply Edges.via bc
      rfl
    obtain ⟨z,out⟩ := target
    obtain ⟨ex,sc,_,_⟩ := reserve_inv run
    obtain ⟨ex',sc',_,cases'⟩ := reserve_inv out
    have calls {x y : Ctx} {a} (h : reserve x a = some y) : y.calls = x.calls := by
      unfold reserve at h
      split at h
      · cases h; rfl
      iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
      cases h; rfl
    have cap {x y : Ctx} (ext : Ctx.Extends x.arrays y.arrays) (ns : y.toScope = x.toScope)
        (i) : y.cap i = x.cap i := by
      change (if i < y.toScope.floor then none else y.arrays.2.getD i none) = _
      rw [ns,ext.caps]; rfl
    refine ⟨z,out,?_,sc⟩
    have size : Counters ((Binders.ofPorts (.params a.vs a.cs a.q)).run st) z := by
      rcases cases' with h|⟨_,sv,sk,sp⟩
      · cases sh.symm.trans h.1
      constructor <;> simp only [sv,sk,sp,arm,Binders.run,Renaming.bind,Binders.ofPorts,
        Passes.Ports.params,Renaming.vals,Renaming.caps,Renaming.quant,Dense.bind_count,
        List.length_map,pre.vs,pre.cs,pre.ps]
    refine ⟨⟨size,by rw [calls run,calls out]; exact pre.calls⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun i w n get => (ex.vals i).trans (pre.known i w n get)
    · exact fun i live t get => (ex'.vals _).trans (pre.vals i live _ ((ex.vals i).symm.trans get))
    · exact fun i t get => (cap ex' sc' _).trans (pre.caps _ t ((cap ex sc i).symm.trans get))
    · rw [sc,sc']; exact pre.names
    · rw [sc,sc']; exact pre.stack
    · rw [sc,sc']; exact pre.nonempty
    · rw [sc,sc']; exact pre.joins
    · rw [sc,sc']; exact pre.loop
    · rw [sc,sc']; exact pre.count
    · rw [sc,sc']; exact pre.top
    · rw [sc']; exact Nat.le_trans pre.floor ex'.cs
    rw [sc]; exact fun i t get => pre.handles _ t ((cap ex sc i).symm.trans get)

theorem reserveMany (pre : CtxRel p ρ st k l x x') (span : Layout.Span ρ st (blocks ls))
    (run : ls.foldlM reserve x = some y) :
    ∃ z, (ls.map (arm ρ)).foldlM reserve x' = some z ∧
      CtxRel p ρ ((blocks ls).run st) k l y z ∧ y.toScope = x.toScope := by
  induction ls generalizing st x x' with
  | nil => cases run; exact ⟨_,rfl,pre,rfl⟩
  | cons a ls ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,edge,rest⟩ := option_bind_some run
    rw [blocks] at span ⊢
    obtain ⟨z,ok,rel,sc⟩ := reserveOne pre span.split.1 edge
    obtain ⟨t,tail,post,sc'⟩ := ih rel span.split.2 rest
    rw [Binders.run_append,List.map_cons,List.foldlM_cons]
    exact ⟨t,Edges.via ok tail,post,sc'.trans sc⟩

def Ready (x : Ctx) (a : Arm) :=
  Space x a ∧ ∀ i ∈ a.cs.map Prod.fst, x.floor ≤ i

theorem ready {n cond} (nar : narrow p z n cond = some (x,ls))
    (res : ls.foldlM reserve x = some y)
    (floor : x.floor ≤ x.cs.size) : ∀ a ∈ ls, Ready y a := by
  have above {as : List Arm} {x : Ctx} (rs : as.foldlM reserve x = some y) :
      y.toScope = x.toScope ∧ ∀ b ∈ as, b.shared = false →
      ∀ i ∈ b.cs.map Prod.fst, x.cs.size ≤ i := by
    induction as generalizing x with
    | nil => cases rs; exact ⟨rfl,fun _ m => nomatch m⟩
    | cons b as ih =>
      rw [List.foldlM_cons] at rs
      obtain ⟨_,edge,rs⟩ := option_bind_some rs
      obtain ⟨sc,tail⟩ := ih rs
      obtain ⟨ex,ns,_⟩ := reserve_inv edge
      refine ⟨sc.trans ns,?_⟩
      intro c m sh i hit
      cases m with
      | tail _ m => exact Nat.le_trans ex.cs (tail _ m sh i hit)
      | head =>
        rw [reserve,sh,ite_eq_right (by decide)] at edge
        iterate 2 obtain ⟨_,_,edge⟩ := option_bind_some edge
        obtain ⟨_,cs,_⟩ := option_bind_some edge
        exact (reserveBlank cs).2.1 i hit
  obtain ⟨sc,low⟩ := above res
  intro b mem
  obtain ⟨d,m,no,vs,cs⟩ := narrowCopies nar b mem
  unfold Ready Space
  rw [vs,cs,sc]
  exact ⟨(reserveAll res).2.2 d m no,fun i h => Nat.le_trans floor (low d m no i h)⟩

theorem putVal {i v} (pre : CtxRel p ρ st k l x x')
    (blank : x.vs[i]? = some none) (target : x'.vs[ρ.vMap i]? = some none) :
    CtxRel p ρ st k l (putV x (i,v)) (putV x' (ρ.vMap i,ρ.val v)) := by
  have other {x : Ctx} {i j v} (ne : i ≠ j) : (putV x (i,v)).val j = x.val j := by
    simp only [putV,Ctx.val,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right ne]
  have same {x : Ctx} {i v} (b : x.vs[i]? = some none) : (putV x (i,v)).val i = some v := by
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp b
    simp only [putV,Ctx.val,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,
      ite_true,ite_eq_left lt,Option.getD_some]
  refine ⟨⟨⟨(Array.size_setIfInBounds ..).trans pre.vs,pre.cs,pre.ps⟩,pre.calls⟩,?_,?_,
    pre.caps,pre.names,pre.stack,?_,pre.joins,pre.loop,pre.count,pre.top,pre.floor,pre.handles⟩
  · intro j w n get
    have old := pre.known j w n get
    by_cases eq : i = j
    · subst j; rw [Ctx.val,Array.getD_eq_getD_getElem?,blank] at old; cases old
    exact (other eq).trans old
  · intro j live t hit
    by_cases eq : i = j
    · subst j; cases (same (v := v) blank).symm.trans hit; exact same target
    exact (other (fun e => eq (ρ.vs.injective e))).trans (pre.vals j live t ((other eq).symm.trans hit))
  dsimp only [putV]; rw [pre.nonempty]; cases v <;> rfl

theorem putCap {i c} (pre : CtxRel p ρ st k l x x') (valid : HandleOK p x.names c)
    (target : x'.cs[ρ.cMap i]? = some none) (lo : x'.floor ≤ ρ.cMap i) :
    CtxRel p ρ st k l (putC x (i,c)) (putC x' (ρ.cMap i,ρ.cap c)) := by
  have other {x : Ctx} {i j c} (ne : i ≠ j) : (putC x (i,c)).cap j = x.cap j := by
    simp only [putC,Ctx.cap,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right ne]
  have atI {d} (hit : (putC x (i,c)).cap i = some d) : c = d := by
    unfold putC Ctx.cap at hit
    dsimp only at hit
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_left rfl] at hit
    split at hit <;> try contradiction
    split at hit <;> cases hit; rfl
  have size : (putC x' (ρ.cMap i,ρ.cap c)).cs.size = x'.cs.size := Array.size_setIfInBounds ..
  refine ⟨⟨⟨pre.vs,size.trans pre.cs,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,?_,
    pre.names,pre.stack,pre.nonempty,pre.joins,pre.loop,congrArg Nat.succ pre.count,pre.top,
    Nat.le_trans pre.floor (Nat.le_of_eq size.symm),?_⟩
  · intro j d hit
    by_cases eq : i = j
    · subst j; cases atI hit
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp target
      simp only [putC,Ctx.cap,ite_eq_right (Nat.not_lt_of_ge lo),Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds,ite_true,ite_eq_left lt,Option.getD_some]
    exact (other (fun e => eq (ρ.cs.injective e))).trans (pre.caps j d ((other eq).symm.trans hit))
  intro j d hit
  by_cases eq : i = j
  · subst j; cases atI hit; exact valid
  exact pre.handles j d ((other eq).symm.trans hit)

theorem fillCaps {cs : CapPorts} (pre : CtxRel p ρ st k l x x')
    (valid : ∀ z ∈ cs, HandleOK p x.names z.2)
    (sp : Blank x'.cs (ρ.caps cs))
    (lo : ∀ i ∈ (ρ.caps cs).map Prod.fst, x'.floor ≤ i) :
    CtxRel p ρ st k l (cs.foldl putC x) ((ρ.caps cs).foldl putC x') ∧
    (cs.foldl putC x).names = x.names := by
  induction cs generalizing x x' with
  | nil => exact ⟨pre,rfl⟩
  | cons z cs ih =>
    obtain ⟨i,c⟩ := z
    have next := putCap (i := i) pre (valid (i,c) (.head _)) (sp.2 _ (.head _)) (lo _ (.head _))
    exact ih next (fun z m => valid z (.tail _ m)) sp.tail (fun i m => lo i (.tail _ m))

theorem fill {vs : ValPorts} {cs : CapPorts} (pre : CtxRel p ρ st k l x x')
    (valid : ∀ z ∈ cs, HandleOK p x.names z.2)
    (sv : Blank x.vs vs) (sp : Blank x'.vs (ρ.vals vs)) (sc : Blank x'.cs (ρ.caps cs))
    (lo : ∀ i ∈ (ρ.caps cs).map Prod.fst, x'.floor ≤ i) :
    CtxRel p ρ st k l (cs.foldl putC (vs.foldl putV x))
      ((ρ.caps cs).foldl putC ((ρ.vals vs).foldl putV x')) ∧
    (cs.foldl putC (vs.foldl putV x)).names = x.names := by
  induction vs generalizing x x' with
  | nil => exact fillCaps pre valid sc lo
  | cons z vs ih =>
    obtain ⟨i,v⟩ := z
    have next := putVal (i := i) (v := v) pre (sv.2 _ (.head _)) (sp.2 _ (.head _))
    exact ih next valid sv.tail sp.tail sc lo

def moves (x : Ctx) (is : List Nat) := is.foldlM (fun z i => do return (← z.take i).2) x

theorem move {is} (pre : CtxRel p ρ st k l x x') (sv : Space x a) (sp : Ready x' (arm ρ a))
    (run : moves x is = some y) :
    ∃ z, moves x' (is.map ρ.cMap) = some z ∧ CtxRel p ρ st k l y z ∧
      Space y a ∧ Ready z (arm ρ a) ∧ y.names = x.names := by
  have keep {x y : Ctx} {i c} {a : Arm} (sp : Space x a) (op : x.take i = some (c,y)) :
      Space y a := by
    refine ⟨by rw [Ctx.take_preserves_vs op]; exact sp.1,sp.2.1,fun j m => ?_⟩
    rw [(Ctx.take_inv op).2.1,Array.getElem?_setIfInBounds]
    split
    · rename_i eq; subst j
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp (sp.2.2 _ m)
      rw [ite_eq_left lt]
    exact sp.2.2 j m
  induction is generalizing x x' with
  | nil => cases run; exact ⟨_,rfl,pre,sv,sp,rfl⟩
  | cons i is ih =>
    rw [moves,List.foldlM_cons] at run
    obtain ⟨_,edge,run⟩ := option_bind_some run
    obtain ⟨⟨c,u⟩,take,out⟩ := option_bind_some edge
    cases out
    obtain ⟨u',hit,rel⟩ := pre.take take
    have low : Ready u' (arm ρ a) :=
      ⟨keep sp.1 hit,by rw [(Ctx.take_inv hit).2.2.2.1]; exact sp.2⟩
    obtain ⟨z,ok,r,v,b,ns⟩ := ih rel (keep sv take) low run
    refine ⟨z,?_,r,v,b,?_⟩
    · rw [moves,List.map_cons,List.foldlM_cons,hit]; exact ok
    rw [ns]
    obtain ⟨_,_,eq⟩ := option_bind_some take
    cases eq; rfl

def Safe (p : Env) (s : NomScope) (a : Arm) : Prop := ∀ z ∈ a.cs, HandleOK p s z.2

theorem activatePair (pre : CtxRel p ρ st k l x x') (safe : Safe p x.names a)
    (sv : Space x a) (sp : Ready x' (arm ρ a)) (run : activate x a = some y) :
    ∃ z, activate x' (arm ρ a) = some z ∧ CtxRel p ρ st k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨ns,ext,run⟩ := option_bind_some run
  obtain ⟨u,mv,out⟩ := option_bind_some run
  cases out
  let enter := fun (x : Ctx) (ns : NomScope) =>
    {x with names := ns, stackPos := a.stackPos ++ x.stackPos, undo := []}
  obtain ⟨_,wide,_,inc⟩ := SoundnessBranch.scope ext
  have rel : CtxRel p ρ st k l (enter x ns) (enter x' (scopes ρ ns)) :=
    ⟨⟨⟨pre.vs,pre.cs,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,pre.caps,rfl,
      congrArg (a.stackPos ++ ·) pre.stack,pre.nonempty,pre.joins,pre.loop,pre.count,
      pre.top,pre.floor,fun i c hit => (pre.handles i c hit).widen wide⟩
  obtain ⟨z,ok,r,v,b,nsEq⟩ := move (is := a.move) rel sv sp mv
  have valid : ∀ t ∈ a.cs, HandleOK p u.names t.2 := by
    rw [nsEq]; exact fun t m => (safe t m).widen wide
  obtain ⟨post,eq⟩ := fill r valid v.1 b.1.1 b.1.2 b.2
  refine ⟨_,?_,post,?_⟩
  · rw [activate,pre.names,show (arm ρ a).q = ρ.quant a.q from rfl,extension,ext]
    apply Edges.via (Option.map_some ..)
    apply Edges.via ok
    rfl
  change ScopeIncl x.names (a.cs.foldl putC (a.vs.foldl putV u)).names
  rw [eq,nsEq]; exact inc

def localArms (ww : WordWidth) (k : Constants) (cl l : Registers) (es : List Expr) :=
  deadArms cl l (pureArms ww k es)

def Bodies (p q : Env) (f : Func) (ρ : Renaming) (ft : FuncTypes) (es : List Expr) :=
  ∀ e ∈ es, Preserves p q f ρ ft e

theorem verifyList {es : List Expr} {cl}
    (bodies : Bodies p q f ρ ft es)
    (scope : ScopeIncl f.quant.universals x.names)
    (tr : TypeReplay.CheckedArms p f ft x es ls) (run : verifyArms p f x es ls = some y)
    (pre : CtxRel p ρ st k (localArms p.wordWidth k cl l es).2 x x')
    (span : Layout.Span ρ st (armDefs (localArms p.wordWidth k cl l es).1))
    (valid : ∀ a ∈ ls, Safe p x.names a)
    (space : ∀ a ∈ ls, Space x a) (room : ∀ a ∈ ls, Ready x' (arm ρ a)) :
    ∃ z, verifyArms q (Program.opt p.wordWidth f) x' (renumberArms ρ (localArms p.wordWidth k cl l es).1)
        (ls.map (arm ρ)) = some z ∧ Post (st.scanArms (localArms p.wordWidth k cl l es).1) y z := by
  induction es generalizing x x' st ls l with
  | nil =>
    cases tr; cases run
    exact ⟨_,rfl,pre.toPost⟩
  | cons e es ih =>
    cases tr with
    | @cons _ _ _ a as u b _ act tr body rest =>
      rw [verifyArms,act,Option.bind_eq_bind,Option.bind_some,body] at run
      let first := localExpr p.wordWidth k cl l e
      let tail := localArms p.wordWidth k cl first.2 es
      change CtxRel p ρ st k tail.2 x x' at pre
      change Layout.Span ρ st ((defs first.1).append (armDefs tail.1)) at span
      obtain ⟨here,more⟩ := span.split
      have small : CtxRel p ρ st k first.2 x x' :=
        Expression.shrink pre (Expression.coversArms cl first.2 (pureArms p.wordWidth k es))
      have left := space a (.head _)
      have right := room a (.head _)
      obtain ⟨u',act',inner,inc⟩ := activatePair small (valid _ (.head _)) left right act
      obtain ⟨b',body',post⟩ := bodies e (.head _) (cl := cl) (l := l)
        (scope.trans inc) tr body inner here
      have ex : Ctx.Extends x.arrays (b.unwind x.toScope x.undo).arrays :=
        Ctx.Recorded.restore_all (recordExpr e (t := x) (activateTrack left act) body) (.refl _)
      have ex' : Ctx.Extends x'.arrays (b'.unwind x'.toScope x'.undo).arrays :=
        Ctx.Recorded.restore_all (recordExpr _ (t := x') (activateTrack right.1 act') body') (.refl _)
      have mid := pre.unwind post ex ex'
      rw [Layout.scan] at mid
      obtain ⟨z,ok,last⟩ := ih (l := first.2) (fun d m => bodies d (.tail _ m))
        (by exact scope) rest run mid more (fun d m => valid d (.tail _ m))
        (fun d m => extendSpace (space d (.tail _ m)) ex)
        (fun d m => ⟨extendSpace (room d (.tail _ m)).1 ex',(room d (.tail _ m)).2⟩)
      refine ⟨z,?_,?_⟩
      · change verifyArms _ _ _ (renumberArms ρ (first.1::tail.1)) _ = _
        rw [renumberArms,List.map_cons,verifyArms]
        apply Edges.via act'
        apply Edges.via body'
        exact ok
      change Post (st.scanArms (first.1::tail.1)) _ _
      rw [Renaming.scanArms,Layout.scan]
      exact last

def Narrows (p q : Env) (c : NarrowCond) :=
  ∀ {ρ st k l x x' y n ls}, CtxRel p ρ st k l x x' →
    Reads l (Passes.Ports.narrow c).reads →
    Layout.Span ρ st (.ofPorts (.narrow c)) → narrow p x n c = some (y,ls) →
    ∃ z st', narrow q x' n (ρ.narrow c) = some (z,ls.map (arm ρ)) ∧
      CtxRel p ρ st' k l y z ∧ ScopeIncl x.names y.names ∧
      Layout.Span ρ st' (blocks ls) ∧ (blocks ls).run st' = st.bind (.narrow c) ∧
      ∀ a ∈ ls, Safe p y.names a

theorem lengths (ww : WordWidth) (ρ k cl l es) :
    (renumberArms ρ (localArms ww k cl l es).1).length = es.length := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih => exact congrArg Nat.succ (ih (localExpr ww k cl l e).2)

theorem selectedSource {es : List Expr} {i e} (hit : listGet (pureArms ww k es) i = some e) :
    ∃ d ∈ es, listGet es i = some d ∧ e = pureProp ww k d := by
  induction es generalizing i with
  | nil => cases i <;> cases hit
  | cons d es ih =>
    cases i with
    | zero => cases hit; exact ⟨d,.head _,rfl,rfl⟩
    | succ i =>
      obtain ⟨b,m,eq,pure⟩ := ih (i := i) hit
      exact ⟨b,.tail _ m,eq,pure⟩

theorem branch {es : List Expr} {c : NarrowCond} (edge : Narrows p q c)
    (bodies : Bodies p q f ρ ft es) : Preserves p q f ρ ft (.branch c es) := by
  intro x x' y st k cl l scope tr run pre span
  unfold localExpr at pre span ⊢
  rw [pureProp] at pre span ⊢
  dsimp only at pre span ⊢
  cases sel : selected k c >>= fun i => listGet (pureArms p.wordWidth k es) i with
  | some e =>
    rw [sel] at pre span
    obtain ⟨i,idx,hit⟩ := option_bind_some sel
    obtain ⟨d,m,get,eq⟩ := selectedSource hit
    subst e
    obtain ⟨a,b,ns,rel,trace,check,back⟩ := pre.prune tr run idx get
    have sub : ScopeIncl f.quant.universals a.names := by rw [ns]; exact scope
    obtain ⟨z,ok,post⟩ := bodies d m (cl := cl) (l := l) sub trace check rel span
    exact ⟨z,ok,back _ _ post⟩
  | none =>
    rw [sel] at pre span
    let arms := localArms p.wordWidth k cl l es
    change CtxRel p ρ st k (mark arms.2 (Passes.Ports.narrow c).reads) x x' at pre
    change Layout.Span ρ st ((Binders.ofPorts (.narrow c)).append (armDefs arms.1)) at span
    obtain ⟨a,ls,b,nar,_,res,_,trace⟩ := tr.branch_inv
    rw [verifyExpr,nar,Option.bind_eq_bind,Option.bind_some] at run
    dsimp only at run
    rw [res] at run
    obtain ⟨a',mid,nar',rel,inc,here,eq,valid⟩ := edge pre (mark_spec _ _).1 span.split.1 nar
    obtain ⟨b',res',post,sc⟩ := reserveMany rel.unmark here res
    rw [eq] at post
    have sub : ScopeIncl f.quant.universals b.names := by rw [sc]; exact scope.trans inc
    have space : ∀ d ∈ ls, Space b d := by
      intro d m
      obtain ⟨w,mem,no,v,t⟩ := narrowCopies nar d m
      unfold Space; rw [v,t]; exact (reserveAll res).2.2 w mem no
    have room := ready nar' res' rel.floor
    obtain ⟨z,ok,last⟩ := verifyList (cl := cl) (l := l) bodies sub trace run post span.split.2
      (by rw [sc]; exact valid) space (fun d m => room _ (mem_map_of_mem _ m))
    refine ⟨z,?_,last⟩
    change verifyExpr _ _ _ (renumberExpr ρ (.branch c arms.1)) = _
    rw [renumberExpr,verifyExpr,lengths]
    apply Edges.via nar'
    apply Edges.via res'
    exact ok

end LambekSpec.Passes.Arms

namespace LambekSpec.Passes.Expression
variable {ww : WordWidth}
open Verify Preservation Layout

def Transport (p q : Env) (i : Instr) : Prop :=
  ∀ {ρ st k l x x' y}, CtxRel p ρ st k l x x' → Reads l (Passes.Ports.instr i).reads →
    Layout.Span ρ st (.ofPorts (.instr i)) → step p x i = some y →
    ∃ z, step q x' (ρ.instr i) = some z ∧ CtxRel p ρ (st.bind (.instr i)) k l y z ∧
      ScopeIncl x.names y.names

variable {prog : Prog} {p q : Env} {t : Table Func} {f : Func} {ft : FuncTypes}
  {e : Expr} {ρ : Renaming} {g : Nat × List Nat}

theorem otherStep {i} (edge : Transport p q i)
    (other : ∀ op args d, i ≠ .pure op args d)
    (ih : Preserves p q f ρ ft e) : Preserves p q f ρ ft (.step i e) := by
  intro x x' y st k cl l scope tr run pre span
  obtain ⟨a,step,_,next⟩ := tr.step_inv
  rw [verifyExpr,step] at run
  let body := localExpr p.wordWidth k cl l e
  have eq : localExpr p.wordWidth k cl l (.step i e) =
      (.step i body.1,mark body.2 (Passes.Ports.instr i).reads) := by
    cases i <;> first | rfl | exact (other _ _ _ rfl).elim
  rw [eq] at pre span ⊢
  change Layout.Span ρ st ((Binders.ofPorts (.instr i)).append (defs body.1)) at span
  obtain ⟨_,edge',rel,inc⟩ := edge pre (mark_spec _ _).1 span.split.1 step
  obtain ⟨z,ok,post⟩ := ih (cl := cl) (l := l) (scope.trans inc) next run rel.unmark span.split.2
  refine ⟨z,?_,post⟩
  dsimp only
  rw [renumberExpr,verifyExpr,edge']; exact ok

def updated (p : Env) (t : Table Func) := Program.edit p (p.funcs.map (Program.opt p.wordWidth)) t

structure Cases (p q : Env) : Prop where
  ghost : ∀ op, Transport p q (.ghost op)
  memory : ∀ op, Transport p q (.mem op)
  effect : ∀ op, Transport p q (.effect op)
  branch : ∀ c, Arms.Narrows p q c

mutual
theorem preserve (idx : index prog = some p) (ok : verifyProg prog = .ok ())
  (lookup : Program.Lookup p t) (checked : checkFunc p f = some g)
  (rules : Cases p (updated p t))
    (e : Expr) : Preserves p (updated p t) f (effective p.wordWidth f) ft e := by
  cases e with
  | step i e =>
    have ih : Preserves p (updated p t) f (effective p.wordWidth f) ft e := preserve idx ok lookup checked rules e
    cases i with
    | pure op args d => intro x x' y st k cl l; exact pureStep (p := p) (q := updated p t) (cl := cl) (l := l) rfl op args d ih
    | ghost op => intro x x' y st k cl l; exact otherStep (cl := cl) (l := l) (rules.ghost op) (by intro _ _ _ h; cases h) ih
    | mem op => intro x x' y st k cl l; exact otherStep (cl := cl) (l := l) (rules.memory op) (by intro _ _ _ h; cases h) ih
    | effect op => intro x x' y st k cl l; exact otherStep (cl := cl) (l := l) (rules.effect op) (by intro _ _ _ h; cases h) ih
  | branch c es => exact Arms.branch (rules.branch c) (preserveArms idx ok lookup checked rules es)
  | jp _ _ _ _ b e => exact jp lookup rfl (preserve idx ok lookup checked rules b) (preserve idx ok lookup checked rules e)
  | loop _ _ _ _ _ _ e => exact Edges.loop lookup rfl (preserve idx ok lookup checked rules e)
  | call _ _ _ _ _ _ _ e => exact Calls.call idx ok lookup (preserve idx ok lookup checked rules e)
  | threadJoin _ _ _ _ _ e => exact Calls.threadJoin idx ok lookup (preserve idx ok lookup checked rules e)
  | tailCall => exact OpenTail.tailCall idx ok lookup checked
  | ret vs cs w => exact Edges.ret checked vs cs w
  | jmp j vs cs w => exact Edges.jmp j vs cs w
  | contLoop vs cs w => exact Edges.contLoop vs cs w
  | trap => exact trap rfl
  | exit => exact exit rfl

theorem preserveArms (idx : index prog = some p) (ok : verifyProg prog = .ok ())
  (lookup : Program.Lookup p t) (checked : checkFunc p f = some g)
  (rules : Cases p (updated p t))
    (es : List Expr) :
    Arms.Bodies p (updated p t) f (effective p.wordWidth f) ft es := by
  cases es with
  | nil => exact fun _ m => nomatch m
  | cons e es =>
    intro b m
    cases m with
    | head => exact preserve idx ok lookup checked rules e
    | tail _ mem => exact preserveArms idx ok lookup checked rules es b mem
end

end LambekSpec.Passes.Expression

namespace LambekSpec.Passes
variable {ww : WordWidth}
open Verify SoundnessControl Preservation Layout Expression Edges

variable {p q : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l : Registers} {t : Table Func} {i j : Nat}

theorem Preservation.Reads.first {rs} (h : Reads l (i::rs)) : l.get i = some () := h i (.head _)
theorem Preservation.Reads.rest {rs} (h : Reads l (i::rs)) : Reads l rs := fun r m => h r (.tail _ m)
theorem Preservation.Reads.left {rs ss} (h : Reads l (rs ++ ss)) : Reads l rs :=
  fun r m => h r (List.mem_append.mpr (.inl m))
theorem Preservation.Reads.right {rs ss} (h : Reads l (rs ++ ss)) : Reads l ss :=
  fun r m => h r (List.mem_append.mpr (.inr m))

theorem Preservation.CtxRel.valAt {v} (h : CtxRel p ρ st k l x x') (used : l.get i = some ())
    (run : x.val i = some v) : x'.val (ρ.vMap i) = some (ρ.val v) := h.vals i used _ run

theorem unchangedElem (ρ : Renaming) (s : NomScope) (ty : E) :
    ty.closedIn (scopes ρ s) = ty.closedIn s := by cases ty <;> rfl

theorem namesV {v} (run : x.bindV i v = some y) : y.names = x.names := by
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases eq; rfl

theorem namesC {c} (run : x.bindC i c = some y) : y.names = x.names := by
  obtain ⟨_,_,b⟩ := option_bind_some run
  dsimp only at b
  split at b
  · obtain ⟨_,_,b⟩ := option_bind_some b
    cases b; rfl
  · cases b; rfl

theorem namesT {c} (run : x.take i = some (c,y)) : y.names = x.names := by
  obtain ⟨_,_,out⟩ := option_bind_some run
  cases out; rfl

theorem namesU {c} (run : x.useC i c = some y) : y.names = x.names :=
  namesT (Ctx.useC_iff.mp run)

theorem namesVs {vs ts} (run : x.bindVs vs ts = some y) : y.names = x.names := by
  obtain ⟨_,_,b⟩ := option_bind_some run
  exact namesAfterValues b

theorem namesCs {cs ts} (run : x.bindCs cs ts = some y) : y.names = x.names := by
  obtain ⟨_,_,b⟩ := option_bind_some run
  exact namesAfterCaps b

namespace Arms

theorem hasFeat (f d) : Narrows p q (.brHasFeat f d) := by
  intro ρ st k l x x' y n ls pre _ span run
  cases run
  refine ⟨x',st,rfl,pre,.refl _,span,rfl,?_⟩
  intro a m i hit
  rcases List.mem_cons.mp m with rfl | m
  · cases hit with
    | head => trivial
    | tail _ no => cases no
  cases m with
  | head => cases hit
  | tail _ no => cases no

theorem switch (r m) : Narrows p q (.brSwitch r m) := by
  intro ρ st k l x x' y n ls pre used _ run
  rw [narrow] at run
  obtain ⟨v,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  have empty : blocks (List.replicate n {}) = .empty := by
    generalize n = m
    induction m with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,blocks,ih]; rfl
  rw [empty]
  refine ⟨x',st,?_,pre,.refl _,⟨rfl,rfl,rfl⟩,rfl,?_⟩
  · rw [Renaming.narrow,narrow,pre.valAt used.first get,List.map_replicate]
    apply Edges.via g; rfl
  intro a m
  have eq := (List.mem_replicate.mp m).2
  subst a; exact fun _ h => nomatch h

theorem nz (r d) : Narrows p (updated p t) (.brNz r d) := by
  intro ρ st k l x x' y n ls pre used span run
  rw [narrow] at run
  obtain ⟨v,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  all_goals
    first | cases run | (obtain ⟨_,gd,out⟩ := option_bind_some run; cases out)
    refine ⟨x',st,?_,pre,.refl _,span,rfl,?_⟩
    · rw [Renaming.narrow,narrow,pre.valAt used.first get]; first | rfl | (apply guardVia (passed gd); rfl)
    intro a m
    cases m with
    | head => exact fun _ h => nomatch h
    | tail _ m => cases m with | head => exact fun _ h => nomatch h | tail _ no => cases no

private theorem noCaps {a b : Arm} (h : a.cs = []) (g : b.cs = []) :
    ∀ d ∈ [a,b], Safe p x.names d := by
  intro d m i hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · rw [h] at hit; cases hit
  rw [g] at hit; cases hit

theorem brLt (r m d) : Narrows p (updated p t) (.brLt r m d) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.rest.first get]
  apply guardVia (pre.isV used.first (passed g)); rfl

theorem brLe (r m d) : Narrows p (updated p t) (.brLe r m d) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.rest.first get]
  apply guardVia (pre.isV used.first (passed g)); rfl

theorem brUnconsLen (r m eq one tail) : Narrows p q (.brUnconsLen r m eq one tail) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  cases run
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.first get,pre.stack]
  rfl

theorem brTakeBytes (r b m one tail) : Narrows p q (.brTakeBytes r b m one tail) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.first get,pre.stack]
  apply Edges.via g; rfl

theorem brAligned (i a d) : Narrows p q (.brAligned i a d) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.first get]
  apply Edges.via g; rfl

theorem brDivLen (n s d) : Narrows p q (.brDivLen n s d) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.first get]
  apply Edges.via g; rfl

theorem adj (a n b eq) : Narrows p q (.brAdj a n b eq) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,va,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,vb,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  obtain ⟨eq',vl⟩ := Bool.and_eq_true_iff.mp (passed g)
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.first va]
  apply Edges.via (pre.valAt used.rest.rest.first vb)
  apply guardVia (Bool.and_eq_true_iff.mpr ⟨eq',pre.isV used.rest.first vl⟩)
  rfl

theorem cast (ty i n d j) : Narrows p (updated p t) (.brPoolCastPod ty i n d j) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨_,size,out⟩ := option_bind_some run
  cases out
  have good := passed g
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨eq,vl⟩,valid⟩,cl⟩,pod⟩ := good
  refine ⟨x',st,?_,pre,.refl _,span,rfl,noCaps rfl rfl⟩
  rw [Renaming.narrow,narrow,pre.valAt used.first get,pre.names,unchangedElem]
  apply guardVia
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨eq,pre.isV used.rest.first vl⟩,valid⟩,cl⟩,pod⟩
  apply Edges.via size; rfl

theorem alloc (size ar align c i j len ptr al mem base) :
    Narrows p (updated p t) (.brAllocCell size ar align c i j len ptr al mem base) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  obtain ⟨ok,word⟩ := Bool.and_eq_true_iff.mp (passed g)
  obtain ⟨pow,nz⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨x',st,?_,pre,.refl _,span,rfl,?_⟩
  · rw [Renaming.narrow,narrow]
    apply guardVia (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨pow,pre.isV used.first nz⟩,pre.isV used.rest.first word⟩)
    rfl
  intro a m z hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl <;> trivial
  cases hit

def taintPos (x : Ctx) (s : Ctx) (a b : PosExpr) (ns : List Nat) :=
  if x.stackPos.contains a.baseVar || x.stackPos.contains b.baseVar
    then {s with stackPos := ns ++ s.stackPos} else s

theorem taintRel {st'} (pre : CtxRel p ρ st k l x x') (rel : CtxRel p ρ st' k l y y')
    (a b ns) : CtxRel p ρ st' k l (taintPos x y a b ns) (taintPos x' y' a b ns) := by
  unfold taintPos
  rw [pre.stack]
  split
  · exact ⟨⟨⟨rel.vs,rel.cs,rel.ps⟩,rel.calls⟩,(fun i => rel.known i),rel.vals,rel.caps,
      rel.names,congrArg (ns ++ ·) rel.stack,rel.nonempty,rel.joins,rel.loop,rel.count,
      rel.top,rel.floor,rel.handles⟩
  exact rel

theorem taintScope (x y a b ns) : (taintPos x y a b ns).names = y.names := by
  unfold taintPos; split <;> rfl

theorem indices (i j n a b d e g r) :
    Narrows p q (.brLtIdx i j n a b d e g r) := by
  intro ρ st k l x x' y count ls pre used span run
  rw [narrow] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  rename_i _ s lo hi
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨_,bind,out⟩ := option_bind_some run
  cases out
  obtain ⟨vi,vj⟩ := Bool.and_eq_true_iff.mp (passed guarded)
  obtain ⟨u',fr',rel⟩ := pre.fresh (q := {pos := [a,b]}) rfl fr
  have sp : Sequence ρ.vMap st.vs.next ([d,e,g] ++ [r]) := span.vs
  obtain ⟨z,bind',post⟩ := (taintRel pre rel lo hi [a,b]).bindVs sp.split.1 bind
  refine ⟨z,_,?_,post,?_,⟨sp.split.2,rfl,rfl⟩,rfl,?_⟩
  · rw [Renaming.narrow,narrow,pre.valAt used.rest.rest.first get]
    apply guardVia (Bool.and_eq_true_iff.mpr ⟨pre.isV used.first vi,pre.isV used.rest.first vj⟩)
    apply Edges.via fr'
    apply Edges.via bind'
    rfl
  · rw [namesVs bind]
    change ScopeIncl x.names (taintPos x u lo hi [a,b]).names
    rw [taintScope]; exact ScopeIncl.fresh fr
  intro v m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact fun _ h => nomatch h

theorem protect {cs v} (pre : CtxRel p ρ st k l x x') (ok : protectedArg x cs v = true) :
    protectedArg x' (cs.map ρ.cMap) (ρ.val v) = true := by
  cases v <;> try rfl
  case ptr ty owner lo hi =>
    cases owner <;> try rfl
    rename_i c
    rw [protectedArg] at ok
    change protectedArg x' _ (.ptr ty (.cell c) lo hi) = _
    rw [protectedArg,pre.names,pre.nonempty,List.any_map]
    rcases Structural.either.mp ok with h|h
    · exact Structural.either.mpr (.inl h)
    apply Structural.either.mpr
    right
    obtain ⟨i,m,test⟩ := Structural.any.mp h
    refine Structural.any.mpr ⟨i,m,?_⟩
    cases hit : x.cap i <;> rw [hit] at test
    · cases test
    dsimp only [Function.comp_apply]
    rw [pre.caps _ _ hit]
    rename_i cap
    cases cap <;> first | exact test | cases test

theorem checkSend {vs : List V} {cs} {us : List C} (pre : CtxRel p ρ st k l x x')
    (vals : vs.all (fun v => ValTy.isSend p.schema p.packs v && protectedArg x cs v) = true)
    (caps : us.all (CapTy.isSend p.schema p.packs) = true) :
    (vs.map ρ.val).all (fun v => v.isSend p.schema p.packs && protectedArg x' (cs.map ρ.cMap) v) = true ∧
    (us.map ρ.cap).all (CapTy.isSend p.schema p.packs) = true := by
  constructor
  · rw [List.all_map]
    apply Structural.all
    intro v m
    obtain ⟨send,ok⟩ := Bool.and_eq_true_iff.mp (allOk vals v m)
    exact Bool.and_eq_true_iff.mpr ⟨by cases v <;> first | exact send | (rename_i o; cases o <;> exact send),protect pre ok⟩
  rw [List.all_map]
  apply Structural.all
  intro u m
  have sent := allOk caps u m
  cases u <;> exact sent

theorem checkCaps {cs : List Nat} {us : List C} (pre : CtxRel p ρ st k l x x')
    (ok : (cs.zip us).all (fun (i,c) => x.has i c) = true) :
    ((cs.map ρ.cMap).zip (us.map ρ.cap)).all (fun (i,c) => x'.has i c) = true := by
  rw [List.zip_map,List.all_map]
  apply Structural.all
  intro z m
  exact pre.has (allOk ok z m)

theorem excludes {cs : List Nat} (ρ : Renaming) (ok : (!cs.contains i) = true) :
    (!(cs.map ρ.cMap).contains (ρ.cMap i)) = true := by
  cases h : (cs.map ρ.cMap).contains (ρ.cMap i)
  · rfl
  obtain ⟨j,mem,hit⟩ := mem_map_elim (memberNat.mp h)
  cases ρ.cs.injective hit
  rw [memberNat.mpr mem] at ok; cases ok

theorem spawnRule {prog : Prog} (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (fn vs cs sync h d tok σ) :
    Narrows p (updated p t) (.brSpawn fn vs cs sync h d tok σ) := by
  intro ρ st k l x x' y n ls pre used span run
  rw [narrow] at run
  obtain ⟨_,sp,out⟩ := option_bind_some run
  cases out
  obtain ⟨sig,child,sp⟩ := option_bind_some sp
  obtain ⟨_,g,sp⟩ := option_bind_some sp
  obtain ⟨us,sub,sp⟩ := option_bind_some sp
  obtain ⟨_,a,sp⟩ := option_bind_some sp
  obtain ⟨_,s,eq⟩ := option_bind_some sp
  cases eq
  obtain ⟨child',valid,f,get,quant⟩ := Calls.child idx ok lookup child
  obtain ⟨auth,arg⟩ := Bool.and_eq_true_iff.mp (passed g)
  obtain ⟨hs,ex⟩ := Bool.and_eq_true_iff.mp auth
  obtain ⟨args,caps⟩ := Bool.and_eq_true_iff.mp (passed a)
  obtain ⟨vsOk,len⟩ := Bool.and_eq_true_iff.mp args
  obtain ⟨sendV,sendC⟩ := Bool.and_eq_true_iff.mp (passed s)
  have dom : σ.packs.map Prod.fst = sig.quant.forallNoms.pack := by
    have h := arg
    iterate 5 obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  obtain ⟨_,_,v,c,_,_⟩ := Transfer.sigInfo valid
  obtain ⟨vals,sub'⟩ := Calls.substMap ρ dom v (fun _ m => (c _ m).2) sub
  refine ⟨{x' with calls := fn::x'.calls},st,?_,?_,.refl _,span,rfl,?_⟩
  · rw [Renaming.narrow,narrow]
    refine Edges.via (x := arm ρ {
      vs := [(d,.threadId h)], cs := [(tok,.threadHandle h fn σ)],
      q := {handles := [h]}, move := cs}) ?_ rfl
    unfold spawn
    apply Edges.via child'
    apply guardVia
    · rw [pre.names,Preservation.inst]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pre.has hs,excludes ρ ex⟩,arg⟩
    apply Edges.via sub'
    rw [vals]
    apply guardVia
    · rw [List.length_map,List.length_map]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨pre.args used vsOk,len⟩,checkCaps pre caps⟩
    apply guardVia (Bool.and_eq_true_iff.mpr (checkSend pre sendV sendC))
    rfl
  · exact ⟨⟨⟨pre.vs,pre.cs,pre.ps⟩,List.cons_subset_cons _ pre.calls⟩,
      (fun i => pre.known i),pre.vals,pre.caps,pre.names,pre.stack,pre.nonempty,pre.joins,
      pre.loop,pre.count,pre.top,pre.floor,pre.handles⟩
  intro a m z hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases hit with
    | head => exact ⟨f,get,by rw [← quant]; exact arg⟩
    | tail _ no => cases no
  cases hit

end Arms
end LambekSpec.Passes
namespace LambekSpec.Passes.TransferOps
variable {ww : WordWidth}
open Verify SoundnessControl Preservation Layout Expression Edges

variable {p : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l : Registers} {t : Table Func} {i j : Nat}

theorem dropTagRule (i j) : Transport p (updated p t) (.ghost (.dropTag i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem padUninitRule (i j) : Transport p (updated p t) (.ghost (.padUninit i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem uninitPadRule (i j m) : Transport p (updated p t) (.ghost (.uninitPad i j m)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem dropMemRule (i j) : Transport p (updated p t) (.ghost (.dropMem i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem emptyMemRule (b i j) : Transport p (updated p t) (.ghost (.emptyMem b i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem poolDestroyRule (i j) : Transport p (updated p t) (.ghost (.poolDestroy i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem redeemRule (d i j) : Transport p (updated p t) (.ghost (.redeem d i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply guardVia (mid.has (passed gd))
  exact out

theorem reclaimUninitRule (pc i j) : Transport p (updated p t) (.ghost (.reclaimUninit pc i j)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,cap,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via (pre.caps _ _ cap)
  apply Edges.via tk'
  apply Edges.via gd
  exact out

theorem alignWeakenRule (d i a) : Transport p (updated p t) (.ghost (.alignWeaken d i a)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via gd
  exact out

theorem alignStepRule (d i j) : Transport p (updated p t) (.ghost (.alignStep d i j)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,get2,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via (pre.valAt used.rest.first get2)
  apply Edges.via gd
  exact out

theorem staticCapRule (i) : Transport p (updated p t) (.ghost (.staticCap i)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨z,out,post⟩ := pre.bindC (by trivial) (List.cons.inj span.cs).1 run
  exact ⟨z,out,post,by rw [namesC run]; exact .refl _⟩

theorem dropBrandRule (i) : Transport p (updated p t) (.ghost (.dropBrand i)) := by
  intro ρ st k l x x' y pre _ _ run
  rw [step,Verify.ghost] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  cases run
  refine ⟨_,?_,mid,by rw [namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'; rfl


theorem poolNewRule (r i m) : Transport p (updated p t) (.ghost (.poolNew r i m)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,fr',mid⟩ := pre.fresh (q := {pools := [r]}) rfl fr
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run]; exact ScopeIncl.fresh fr⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via fr'; exact out

theorem added (s : NomScope) (sort : NomSort) (i : Nat) :
    SoundnessMemPack.Opening.Wider s (s.addNom sort i) :=
  ⟨(ScopeIncl.add ..).noms,fun h => h,rfl⟩

theorem brandNewRule (r i) : Transport p (updated p t) (.ghost (.brandNew r i)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have mid : CtxRel p ρ st k l {x with names := x.names.addNom .brand r}
      {x' with names := x'.names.addNom .brand r} :=
    ⟨⟨⟨pre.vs,pre.cs,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,pre.caps,
      by dsimp only; rw [pre.names]; rfl,pre.stack,pre.nonempty,pre.joins,pre.loop,
      pre.count,pre.top,pre.floor,fun i c hit => (pre.handles i c hit).widen (added ..)⟩
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run]; exact ScopeIncl.add ..⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply guardVia
  · rw [pre.names]; exact passed gd
  exact out

theorem pair {r sym a b} (pre : CtxRel p ρ st k l x x') (used : l.get r = some ())
    (run : castPair x r sym = some (a,b)) : castPair x' (ρ.vMap r) sym = some (a,b) := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  unfold castPair
  apply Edges.via (pre.valAt used get); exact run

theorem reranged {a b c d} (run : rerange a b c = some d) (ρ : Renaming) :
    rerange a b (ρ.cap c) = some (ρ.cap d) ∧ ∀ p s, HandleOK p s d := by
  cases c <;> cases run <;> exact ⟨rfl,fun _ _ => trivial⟩

theorem ends (ρ : Renaming) (c) : endpoints (ρ.cap c) = endpoints c := by cases c <;> rfl

theorem castPosValRule (d e i sym) : Transport p (updated p t) (.ghost (.castPosVal d e i sym)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.ghost] at run
  obtain ⟨⟨a,b⟩,eq,run⟩ := option_bind_some run
  obtain ⟨v,get,run⟩ := option_bind_some run
  obtain ⟨w,cast,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via (pair pre used.first eq)
  apply Edges.via (pre.valAt used.rest.first get)
  have mapped : castV a b (ρ.val v) = some (ρ.val w) := by cases v <;> cases cast <;> rfl
  apply Edges.via mapped; exact out

theorem castPosCapRule (e sym i j) : Transport p (updated p t) (.ghost (.castPosCap e sym i j)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.ghost] at run
  obtain ⟨⟨a,b⟩,eq,run⟩ := option_bind_some run
  obtain ⟨⟨c,u⟩,tk,run⟩ := option_bind_some run
  obtain ⟨⟨lo,hi⟩,ep,run⟩ := option_bind_some run
  obtain ⟨_,cast,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨z,out,post⟩ := mid.bindC ((reranged cast ρ).2 _ _) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via (pair pre used.first eq)
  apply Edges.via tk'
  apply Edges.via ((ends ρ c).trans ep)
  apply Edges.via (reranged cast ρ).1; exact out

theorem depositRule (dst pc ptr i j) : Transport p (updated p t) (.ghost (.deposit dst pc ptr i j)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,cap,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,gd,run⟩ := option_bind_some run
  split at run
  all_goals
    try split at run <;> try contradiction
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨_,v,run⟩ := option_bind_some run
    obtain ⟨_,v',rel⟩ := mid.bindV (List.cons.inj span.vs).1 v
    obtain ⟨z,out,post⟩ := rel.bindC (by trivial) (List.cons.inj span.cs).1 run
    refine ⟨z,?_,post,by rw [namesC run,namesV v,namesT tk]; exact .refl _⟩
    rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
    apply Edges.via (pre.caps _ _ cap)
    apply Edges.via tk'
    apply guardVia (mid.isV used.first (passed gd))
    apply Edges.via g
    apply Edges.via v'; exact out


theorem imm {c : C} (h : c.isImm = true) (ρ : Renaming) :
    (ρ.cap c).isImm = true ∧ ∀ p s, HandleOK p s c := by
  cases c <;> first | exact ⟨h,fun _ _ => trivial⟩ | cases h

theorem shareEq (ρ : Renaming) (c) : share (ρ.cap c) = share c := by cases c <;> rfl

theorem reshared {v c d} (run : reshare v c = some d) (ρ : Renaming) :
    reshare v (ρ.cap c) = some (ρ.cap d) ∧ ∀ p s, HandleOK p s d := by
  unfold reshare at run
  split at run <;> cases run <;> exact ⟨rfl,fun _ _ => trivial⟩

theorem both {c d : C} {p s} (a : HandleOK p s c) (b : HandleOK p s d) :
    ∀ t ∈ [c,d], HandleOK p s t := by
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> assumption

theorem dropImmRule (i) : Transport p (updated p t) (.ghost (.dropImm i)) := by
  intro ρ st k l x x' y pre _ _ run
  rw [step,Verify.ghost] at run
  obtain ⟨⟨c,u⟩,tk,run⟩ := option_bind_some run
  obtain ⟨_,gd,out⟩ := option_bind_some run
  cases out
  obtain ⟨_,tk',mid⟩ := pre.take tk
  refine ⟨_,?_,mid,by rw [namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply guardVia (imm (passed gd) ρ).1; rfl

theorem dupImmRule (i j r) : Transport p (updated p t) (.ghost (.dupImm i j r)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨⟨c,u⟩,tk,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨ok,safe⟩ := imm (passed gd) ρ
  obtain ⟨z,out,post⟩ := mid.bindCs (both (safe _ _) (safe _ _)) span.cs run
  refine ⟨z,?_,post,by rw [namesCs run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply guardVia ok; exact out

theorem splitCapRule (lookup : Program.Lookup p t) (i j r a b) : Transport p (updated p t) (.ghost (.splitCap i j r a b)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨⟨c,u⟩,tk,run⟩ := option_bind_some run
  obtain ⟨_,sh,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,lc,run⟩ := option_bind_some run
  obtain ⟨_,rc,run⟩ := option_bind_some run
  obtain ⟨_,valid,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨lc',safe⟩ := reshared lc ρ
  obtain ⟨rc',safe'⟩ := reshared rc ρ
  obtain ⟨z,out,post⟩ := mid.bindCs (both (safe _ _) (safe' _ _)) span.cs run
  refine ⟨z,?_,post,by rw [namesCs run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via ((shareEq ρ c).trans sh)
  apply Edges.via gd
  apply Edges.via lc'
  apply Edges.via rc'
  apply guardVia
  · rw [mid.names,validCap,validCap,updated,lookup.validC,lookup.validC]
    exact passed valid
  exact out

theorem joinCapRule (i j r) : Transport p (updated p t) (.ghost (.joinCap i j r)) := by
  intro ρ st k l x x' y pre _ span run
  rw [step,Verify.ghost] at run
  obtain ⟨⟨c,u⟩,tk,run⟩ := option_bind_some run
  obtain ⟨⟨d,v⟩,tk2,run⟩ := option_bind_some run
  obtain ⟨_,s,run⟩ := option_bind_some run
  obtain ⟨_,s2,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,add,run⟩ := option_bind_some run
  obtain ⟨_,re,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,tk2',rel⟩ := mid.take tk2
  obtain ⟨re',safe⟩ := reshared re ρ
  obtain ⟨z,out,post⟩ := rel.bindC (safe _ _) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk2,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step,Verify.ghost]
  apply Edges.via tk'
  apply Edges.via tk2'
  apply Edges.via ((shareEq ρ c).trans s)
  apply Edges.via ((shareEq ρ d).trans s2)
  apply guardVia (decide_eq_true (reshared (of_decide_eq_true (passed gd)) ρ).1)
  apply Edges.via add
  apply Edges.via re'
  exact out


theorem part {s a b u v m} (pre : CtxRel p ρ st k l x x') (used : Reads l [u,v])
    (run : partition x s a b u v = some m) :
    partition x' s a b (ρ.vMap u) (ρ.vMap v) = some m := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,out⟩ := option_bind_some run
  obtain ⟨g,ok⟩ := Bool.and_eq_true_iff.mp (passed gd)
  unfold partition
  apply Edges.via (pre.valAt used.first get)
  apply guardVia (Bool.and_eq_true_iff.mpr ⟨g,pre.isV used.rest.first ok⟩)
  exact out

theorem horizontalEq (ρ : Renaming) (p : Env) (t : Table Func) (b c) :
    horizontal (updated p t) b (ρ.cap c) = horizontal p b c := by cases c <;> rfl

theorem divideRule {ticket a b u v} (t : Table Func)
    (pre : CtxRel p ρ st k l x x') (used : Reads l [u,v])
    (span : Sequence ρ.cMap st.cs.next [a,b]) (run : divide p x ticket i a b u v = some y) :
    ∃ z, divide (updated p t) x' ticket (ρ.cMap i) (ρ.cMap a) (ρ.cMap b) (ρ.vMap u) (ρ.vMap v) =
      some z ∧ CtxRel p ρ {st with cs := (st.cs.bind a).bind b} k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨⟨c,w⟩,tk,run⟩ := option_bind_some run
  obtain ⟨_,hz,run⟩ := option_bind_some run
  obtain ⟨⟨lo,hi⟩,ep,run⟩ := option_bind_some run
  obtain ⟨_,pos,run⟩ := option_bind_some run
  obtain ⟨_,lc,run⟩ := option_bind_some run
  obtain ⟨_,ba,run⟩ := option_bind_some run
  obtain ⟨_,rc,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨ea,eb⟩ := List.cons.inj span
  obtain ⟨lc',safe⟩ := reranged lc ρ
  obtain ⟨rc',safe'⟩ := reranged rc ρ
  obtain ⟨_,ba',rel⟩ := mid.bindC (safe _ _) ea ba
  obtain ⟨z,out,post⟩ := rel.bindC (safe' _ _) (List.cons.inj eb).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesC ba,namesT tk]; exact .refl _⟩
  unfold divide
  apply Edges.via tk'
  apply Edges.via ((horizontalEq ρ p t ticket c).trans hz)
  apply Edges.via ((ends ρ c).trans ep)
  apply Edges.via (part mid used pos)
  apply Edges.via lc'
  apply Edges.via ba'
  apply Edges.via rc'
  exact out

theorem appendRule {ticket d} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (span : Sequence ρ.cMap st.cs.next [d]) (run : appendMem p x ticket i j d = some y) :
    ∃ z, appendMem (updated p t) x' ticket (ρ.cMap i) (ρ.cMap j) (ρ.cMap d) = some z ∧
      CtxRel p ρ {st with cs := st.cs.bind d} k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨⟨c,u⟩,tk,run⟩ := option_bind_some run
  obtain ⟨⟨e,v⟩,tk2,run⟩ := option_bind_some run
  obtain ⟨_,hz,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,ep,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,eq,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,cap,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨_,tk2',rel⟩ := mid.take tk2
  obtain ⟨cap',safe⟩ := reranged cap ρ
  obtain ⟨z,out,post⟩ := rel.bindC (safe _ _) (List.cons.inj span).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesT tk2,namesT tk]; exact .refl _⟩
  unfold appendMem
  apply Edges.via tk'
  apply Edges.via tk2'
  apply Edges.via ((horizontalEq ρ p t ticket c).trans hz)
  apply Edges.via ((ends ρ c).trans ep)
  apply Edges.via ((ends ρ e).trans eq)
  apply guardVia (decide_eq_true (reranged (of_decide_eq_true (passed gd)) ρ).1)
  apply Edges.via cap'; exact out

theorem pool {r} (pre : CtxRel p ρ st k l x x') (ok : x.pool i r = true) :
    x'.pool (ρ.cMap i) r = true := by
  unfold Ctx.pool at ok ⊢
  split at ok <;> try contradiction
  rename_i _ _ _ get
  rw [pre.caps _ _ get]; exact ok

theorem poolRo {r} (pre : CtxRel p ρ st k l x x') (ok : x.poolRo i r = true) :
    x'.poolRo (ρ.cMap i) r = true := by
  unfold Ctx.poolRo at ok ⊢
  split at ok <;> try contradiction
  rename_i _ _ _ get
  rw [pre.caps _ _ get]; exact ok

theorem auth {ty ids} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (ok : authorities p x ty ids = true) :
    authorities (updated p t) x' ty (ids.map ρ.cMap) = true := by
  unfold authorities at ok ⊢
  obtain ⟨_,run⟩ := Structural.present.mp ok
  obtain ⟨rs,get,g⟩ := option_bind_some run
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp (passed g)
  have get' : targets (updated p t) ty = some rs := get
  rw [get',Option.bind_eq_bind,Option.bind_some,List.length_map,len]
  have yes : ((ids.map ρ.cMap).zip rs).all (fun (i,r) => x'.pool i r) = true := by
    clear len g run ok get get'
    induction ids generalizing rs with
    | nil => rfl
    | cons i ids ih =>
      cases rs with
      | nil => rfl
      | cons r rs =>
        rw [List.zip_cons_cons,List.all_cons] at all
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
        rw [List.map_cons,List.zip_cons_cons,List.all_cons]
        exact Bool.and_eq_true_iff.mpr ⟨pool pre a,ih _ b⟩
  rw [yes]; rfl

theorem authOpt {ty ids} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (ok : authorities p x ty (Option.toList ids) = true) :
    authorities (updated p t) x' ty (ids.map ρ.cMap).toList = true := by
  cases ids <;> exact auth t pre ok

theorem phaseRule {promote ptr one target} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (used : Reads l [ptr,one]) (span : Sequence ρ.cMap st.cs.next [j])
    (run : phase p x promote ptr one i target j = some y) :
    ∃ z, phase (updated p t) x' promote (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap i)
      (target.map ρ.cMap) (ρ.cMap j) = some z ∧
      CtxRel p ρ {st with cs := st.cs.bind j} k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  dsimp only at run
  split at run <;> try contradiction
  all_goals
    obtain ⟨_,ty,run⟩ := option_bind_some run
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨_,size,run⟩ := option_bind_some run
    obtain ⟨_,oneOk,run⟩ := option_bind_some run
    obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (passed g)
    obtain ⟨_,use',rel⟩ := pre.useC use
    obtain ⟨z,out,post⟩ := rel.bindC (by split <;> trivial) (List.cons.inj span).1 run
    refine ⟨z,?_,post,by rw [namesC run,namesU use]; exact .refl _⟩
    unfold phase
    apply Edges.via (pre.valAt used.first get)
    apply Edges.via ty
    apply guardVia (Bool.and_eq_true_iff.mpr ⟨eq,authOpt t pre ok⟩)
    apply Edges.via size
    apply guardVia (pre.isV used.rest.first (passed oneOk))
    cases promote <;> apply Edges.via use' <;> exact out

theorem castRule {ty d r proofs} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (used : l.get r = some ()) (more : ∀ a b, proofs = some (a,b) → Reads l [a,b])
    (v : ρ.vMap d = st.vs.next) (c : ρ.cMap j = st.cs.next)
    (run : castMem p x ty d r i j proofs = some y) :
    ∃ z, castMem (updated p t) x' ty (ρ.vMap d) (ρ.vMap r) (ρ.cMap i) (ρ.cMap j)
        (proofs.map fun (a,b) => (ρ.vMap a,ρ.vMap b)) = some z ∧
      CtxRel p ρ {st with vs := st.vs.bind d,cs := st.cs.bind j} k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  dsimp only at run
  split at run
  all_goals
    try obtain ⟨_,pod,run⟩ := option_bind_some run
    cases proofs with
    | some pr =>
      obtain ⟨a,b⟩ := pr
      obtain ⟨_,al,run⟩ := option_bind_some run
      obtain ⟨_,sz,run⟩ := option_bind_some run
      obtain ⟨_,gs,run⟩ := option_bind_some run
      obtain ⟨_,bv,run⟩ := option_bind_some run
      obtain ⟨_,bv',rel⟩ := mid.bindV v bv
      obtain ⟨z,out,post⟩ := rel.bindC (by trivial) c run
      refine ⟨z,?_,post,by rw [namesC run,namesV bv,namesT tk]; exact .refl _⟩
      unfold castMem
      apply Edges.via (pre.valAt used get)
      apply Edges.via tk'
      apply guardVia
      · rw [mid.names,unchangedElem]; exact passed gd
      try apply Edges.via pod
      apply Edges.via al
      apply Edges.via sz
      obtain ⟨both,hl⟩ := Bool.and_eq_true_iff.mp (passed gs)
      obtain ⟨byte,ha⟩ := Bool.and_eq_true_iff.mp both
      have read := more a b rfl
      apply guardVia (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨byte,mid.isV read.first ha⟩,mid.isV read.rest.first hl⟩)
      apply Edges.via bv'; exact out
    | none =>
      obtain ⟨_,bv,run⟩ := option_bind_some run
      obtain ⟨_,bv',rel⟩ := mid.bindV v bv
      obtain ⟨z,out,post⟩ := rel.bindC (by trivial) c run
      refine ⟨z,?_,post,by rw [namesC run,namesV bv,namesT tk]; exact .refl _⟩
      unfold castMem
      apply Edges.via (pre.valAt used get)
      apply Edges.via tk'
      apply guardVia
      · rw [mid.names,unchangedElem]; exact passed gd
      try apply Edges.via pod
      apply Edges.via bv'; exact out

def Plain (c : C) := (∀ ρ : Renaming, ρ.cap c = c) ∧ ∀ p s, HandleOK p s c

theorem plainPieces {n ps cell one m tag fs ds cs}
    (run : pieces p x n ps cell one m tag fs ds = some cs) : ∀ c ∈ cs, Plain c := by
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fields,out⟩ := option_bind_some run
  cases out
  intro c mem
  rcases List.mem_append.mp mem with m|m
  · rcases List.mem_append.mp m with m|m
    · obtain ⟨i,_,eq⟩ := mem_map_elim m
      subst c; exact ⟨fun _ => rfl,fun _ _ => trivial⟩
    obtain ⟨_,_,r⟩ := (Transfer.subMem fields).2 c m
    obtain ⟨_,_,eq⟩ := option_bind_some r
    cases eq; exact ⟨fun _ => rfl,fun _ _ => trivial⟩
  obtain ⟨⟨_,_⟩,_,eq⟩ := mem_map_elim m
  subst c; exact ⟨fun _ => rfl,fun _ _ => trivial⟩

theorem piecesEq {n ps cell one m tag fs ds cs} (t : Table Func)
    (pre : CtxRel p ρ st k l x x') (used : l.get one = some ())
    (run : pieces p x n ps cell one m tag fs ds = some cs) :
    pieces (updated p t) x' n ps cell (ρ.vMap one) m tag (fs.map ρ.cMap) (ds.map ρ.cMap) =
      some cs := by
  obtain ⟨_,cl,run⟩ := option_bind_some run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  unfold pieces
  apply Edges.via cl
  apply guardVia
  · rw [pre.names]; exact passed g
  apply Edges.via (pre.valAt used get)
  dsimp only
  rw [List.length_map,List.length_map]; exact run

theorem splitRule {one fs ds tag} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (used : l.get one = some ())
    (span : Sequence ρ.cMap st.cs.next ((Option.toList tag).map (fun z : Nat × Nat × Nat => z.2.2)
      ++ fs ++ ds))
    (run : splitFields p x i one fs ds tag = some y) :
    ∃ z, splitFields (updated p t) x' (ρ.cMap i) (ρ.vMap one) (fs.map ρ.cMap)
      (ds.map ρ.cMap) (tag.map fun (a,b,c) => (a,b,ρ.cMap c)) = some z ∧
      CtxRel p ρ {st with cs := (tag.toList.map (·.2.2) ++ fs ++ ds).foldl Numbering.bind st.cs}
        k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨_,cl,run⟩ := option_bind_some run
  obtain ⟨_,check,run⟩ := option_bind_some run
  obtain ⟨ts,pc,run⟩ := option_bind_some run
  obtain ⟨_,tk',mid⟩ := pre.take tk
  obtain ⟨z,out,post⟩ := mid.bindCs (fun c m => (plainPieces pc c m).2 _ _) span run
  rw [Program.mapId (fun c m => (plainPieces pc c m).1 ρ),List.map_append,List.map_append] at out
  refine ⟨z,?_,post,by rw [namesCs run,namesT tk]; exact .refl _⟩
  unfold splitFields
  apply Edges.via tk'
  cases tag <;> try rename_i z; obtain ⟨_,_,_⟩ := z
  all_goals
    apply Edges.via g
    apply Edges.via cl
    apply guardVia (mid.isV used (passed check))
    apply Edges.via (piecesEq t mid used pc)
    exact out

theorem joinRule {n cell m fs ds one ps tag} (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (used : l.get one = some ()) (span : Sequence ρ.cMap st.cs.next [i])
    (run : joinFields p x n cell m fs ds one i ps tag = some y) :
    ∃ z, joinFields (updated p t) x' n cell m (fs.map ρ.cMap) (ds.map ρ.cMap)
      (ρ.vMap one) (ρ.cMap i) ps (tag.map fun (a,c) => (a,ρ.cMap c)) = some z ∧
      CtxRel p ρ {st with cs := st.cs.bind i} k l y z ∧ ScopeIncl x.names y.names := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,cl,run⟩ := option_bind_some run
  obtain ⟨_,ar,run⟩ := option_bind_some run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨ts,pc,run⟩ := option_bind_some run
  obtain ⟨_,con,run⟩ := option_bind_some run
  obtain ⟨_,con',mid⟩ := pre.consume con
  obtain ⟨z,out,post⟩ := mid.bindC (by trivial) (List.cons.inj span).1 run
  rw [Program.mapId (fun c m => (plainPieces pc c m).1 ρ),List.map_append,List.map_append] at con'
  refine ⟨z,?_,post,by rw [namesC run,(Transfer.splitEdit con).2.1]; exact .refl _⟩
  unfold joinFields
  apply Edges.via (pre.valAt used get)
  apply Edges.via cl
  cases tag <;> try rename_i z; obtain ⟨_,_⟩ := z
  all_goals
    apply Edges.via ar
    apply Edges.via g
    apply Edges.via (piecesEq t pre used pc)
    apply Edges.via con'
    exact out

theorem uncastRule (d r) : Transport p (updated p t) (.ghost (.uncastMem d r none)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.ghost] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.ghost,step]
  change Verify.ghost _ _ (.uncastMem _ _ none) = _
  rw [Verify.ghost]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via g; exact out

theorem ghosts (lookup : Program.Lookup p t) (op : GhostOp) :
    Transport p (updated p t) (.ghost op) := by
  cases op
  case castPosVal d e i b => exact castPosValRule d e i b
  case castPosCap e b i j => exact castPosCapRule e b i j
  case alignWeaken d i a => exact alignWeakenRule d i a
  case alignStep d i j => exact alignStepRule d i j
  case dropImm i => exact dropImmRule i
  case dupImm i j r => exact dupImmRule i j r
  case joinCap i j r => exact joinCapRule i j r
  case dropTag i j => exact dropTagRule i j
  case padUninit i j => exact padUninitRule i j
  case uninitPad i j m => exact uninitPadRule i j m
  case dropMem i j => exact dropMemRule i j
  case emptyMem b i j => exact emptyMemRule b i j
  case brandNew r i => exact brandNewRule r i
  case dropBrand i => exact dropBrandRule i
  case poolNew r i m => exact poolNewRule r i m
  case staticCap i => exact staticCapRule i
  case deposit d pc ptr i j => exact depositRule d pc ptr i j
  case reclaimUninit pc i j => exact reclaimUninitRule pc i j
  case poolDestroy i j => exact poolDestroyRule i j
  case redeem d i j => exact redeemRule d i j
  case splitCap i j r a b => exact splitCapRule lookup i j r a b
  case uncastMem d r opt =>
    cases opt with
    | none => exact uncastRule d r
    | some pr =>
      obtain ⟨i,j⟩ := pr
      intro ρ st k l x x' y pre used span run
      exact castRule (proofs := none) (ty := byte) (d := d) (r := r) (i := i) (j := j) t pre
        used.first (by intro a b h; cases h) (List.cons.inj span.vs).1 (List.cons.inj span.cs).1 run
  case castMem ty d r a n i j =>
    intro ρ st k l x x' y pre used span run
    exact castRule (proofs := some (a,n)) (ty := ty) (d := d) (r := r) (i := i) (j := j) t pre
      used.first (by intro a b h; cases h; exact used.rest)
      (List.cons.inj span.vs).1 (List.cons.inj span.cs).1 run
  all_goals intro ρ st k l x x' y pre used span run
  case splitFields i o fs ds =>
    exact splitRule (tag := none) (one := o) (fs := fs) (ds := ds) (i := i) t pre used.first span.cs run
  case splitUninitVariant n a i o h fs ds =>
    exact splitRule (tag := some (n,a,h)) (one := o) (fs := fs) (ds := ds) (i := i) t pre used.first span.cs run
  case joinFields n c m fs ds o i ps =>
    exact joinRule (tag := none) (n := n) (cell := c) (m := m) (fs := fs) (ds := ds)
      (one := o) (i := i) (ps := ps) t pre used.first span.cs run
  case joinVariant n a c m h fs ds o i ps =>
    exact joinRule (tag := some (a,h)) (n := n) (cell := c) (m := m) (fs := fs) (ds := ds)
      (one := o) (i := i) (ps := ps) t pre used.first span.cs run
  all_goals rw [step,Verify.ghost] at run
  case memSplit | reclaimSplit => exact divideRule t pre used span.cs run
  case joinMem | joinReclaim => exact appendRule t pre span.cs run
  case promoteAtomic | demoteAtomic => exact phaseRule t pre used span.cs run

end LambekSpec.Passes.TransferOps
namespace LambekSpec.Passes.TransferOps
variable {ww : WordWidth}
open Verify SoundnessControl Preservation Layout Expression Edges

variable {p : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l : Registers} {t : Table Func} {i j : Nat}

variable {pd : PackDecl} {a : PackArm} {ps : List PoolRef} {w : ExistsWits}
  {ds : List Bool} {vs zs : List V} {cs : List C} {q : NomQuant} {poolRef : PoolRef}

theorem mapSuccess {α β γ : Type} {xs : List α} {ys : List β}
    {f : α → Option β} {g : α → Option γ} {m : β → γ}
    (run : xs.mapM f = some ys)
    (each : ∀ a ∈ xs, ∀ b, f a = some b → g a = some (m b)) :
    xs.mapM g = some (ys.map m) := by
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons a xs ih =>
    rw [Verify.mapM_cons] at run ⊢
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some run
    cases out
    rw [each a (.head _) _ hd,ih tl (fun x mem => each x (.tail _ mem))]; rfl

theorem valDomain {v : ValTy PackPool} (valid : validArm p pd a = true)
    (mem : v ∈ a.valTypes ++ a.zeroValWits) (f : PackPool → PoolRef) :
    ValOk (fun i => i ∈ a.existsQuant.packs) (v.mapPool f) := by
  have cl := ((SoundnessMemPack.armClosed valid).1 v mem).2
  cases v <;> try trivial
  all_goals exact Program.contains_mem (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).1

theorem capDomain {c : CapTy PackPool} (valid : validArm p pd a = true)
    (mem : c ∈ a.hiddenCaps) (f : PackPool → PoolRef) :
    CapOk (fun i => i ∈ a.existsQuant.packs) (c.mapPool f) := by
  obtain ⟨pack,cl⟩ := (SoundnessMemPack.armClosed valid).2 c mem
  cases c <;> try trivial
  · exact Program.contains_mem (Bool.and_eq_true_iff.mp cl).1

theorem depEq (ρ : Renaming) (d v) :
    depVal d (ρ.val v) = (depVal d v).map ρ.val := by
  cases v <;> try rfl
  all_goals first | (cases d <;> rfl) | (rename_i _ o _ _; cases o <;> rfl)

def inner (w : ExistsWits) : CallSubst := {w.toCallSubst with pools := []}
def actualPool (ps : List PoolRef) (w : ExistsWits) (r : PackPool) :=
  (r.inst ps w.pools).getD .static

theorem packVal (ρ : Renaming) (valid : validArm p pd a = true)
    (dom : w.domain = a.existsQuant) (ps : List PoolRef) {v : ValTy PackPool}
    (mem : v ∈ a.valTypes ++ a.zeroValWits) :
    (inner (ρ.wits false w)).substVal (v.mapPool (actualPool ps (ρ.wits false w))) =
      ρ.val ((inner w).substVal (v.mapPool (actualPool ps w))) := by
  have law : Natural ρ {} (fun i => i ∈ a.existsQuant.packs) (inner w) (ρ.call (inner w)).packs :=
    externalLaw _ _ (fun i m miss => (missing miss (by rw [← dom] at m; exact m)).elim)
  have eq := law.val (valDomain valid mem (actualPool ps w))
  rw [Identity.val] at eq
  exact eq

theorem packCap (ρ : Renaming) (valid : validArm p pd a = true)
    (dom : w.domain = a.existsQuant) {ps : List PoolRef} {c : CapTy PackPool} {d}
    (mem : c ∈ a.hiddenCaps)
    (run : (inner w).substCap (c.mapPool (actualPool ps w)) = some d) :
    (inner (ρ.wits false w)).substCap (c.mapPool (actualPool ps (ρ.wits false w))) =
      some (ρ.cap d) := by
  have law : Natural ρ {} (fun i => i ∈ a.existsQuant.packs) (inner w) (ρ.call (inner w)).packs :=
    externalLaw _ _ (fun i m miss => (missing miss (by rw [← dom] at m; exact m)).elim)
  have eq := law.cap (capDomain valid mem (actualPool ps w)) run
  rw [Identity.cap] at eq
  exact eq

theorem zipMem {α : Type} {xs : List α} {a : α} {i} (m : (a,i) ∈ xs.zipIdx) : a ∈ xs := by
  obtain ⟨j,get⟩ := List.getElem?_of_mem m
  rw [List.getElem?_zipIdx] at get
  cases hit : xs[j]? <;> rw [hit] at get <;> cases get
  exact List.mem_of_getElem? hit

theorem own (ρ : Renaming) (valid : validArm p pd a = true)
    (dom : w.domain = a.existsQuant) (run : armTypes ps a w ds = some (vs,zs,cs)) :
    armTypes ps a (ρ.wits false w) ds = some (vs.map ρ.val,zs.map ρ.val,cs.map ρ.cap) := by
  obtain ⟨_,v,run⟩ := option_bind_some run
  obtain ⟨_,c,out⟩ := option_bind_some run
  cases out
  unfold armTypes
  refine Edges.via (x := vs.map ρ.val) ?_ ?_
  · apply mapSuccess v
    rintro ⟨r,i⟩ mem b hit
    change depVal _ ((inner (ρ.wits false w)).substVal (r.mapPool (actualPool ps (ρ.wits false w)))) = _
    rw [packVal ρ valid dom ps (List.mem_append.mpr (.inl (zipMem mem))),depEq]
    exact (congrArg (Option.map ρ.val) hit).trans rfl
  refine Edges.via (x := cs.map ρ.cap) ?_ ?_
  · exact mapSuccess c (fun _ m _ b => packCap ρ valid dom (ps := ps) m b)
  dsimp only [pure,Pure.pure]
  rw [List.map_map]
  congr 3
  exact Edges.maps fun r m => packVal ρ valid dom ps (List.mem_append.mpr (.inr m))

def NoHandle (c : C) := ∀ p s, HandleOK p s c

theorem ownSafe (valid : validArm p pd a = true) (run : armTypes ps a w ds = some (vs,zs,cs)) :
    ∀ c ∈ cs, NoHandle c := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,caps,out⟩ := option_bind_some run
  cases out
  intro c mem
  obtain ⟨src,m,sub⟩ := (Transfer.subMem caps).2 c mem
  have allowed := (SoundnessMemPack.armFacts valid).2.2 src m
  intro p s
  cases src <;> try contradiction
  all_goals
    simp only [CapTy.mapPool,CallSubst.substCap] at sub
    try obtain ⟨_,_,sub⟩ := option_bind_some sub
    cases sub; trivial

theorem roPack (ρ : Renaming) (len : q.packs.length = a.existsQuant.packs.length)
    {i} (m : i ∈ a.existsQuant.packs) :
    (Ro.ren a (ρ.quant q)).substPack i = ρ.pMap ((Ro.ren a q).substPack i) := by
  have dom : (Ro.ren a q).packs.map Prod.fst = a.existsQuant.packs :=
    List.map_fst_zip (Nat.le_of_eq len.symm)
  have law : Natural ρ {} (fun i => i ∈ a.existsQuant.packs) (Ro.ren a q)
      (ρ.call (Ro.ren a q)).packs :=
    externalLaw _ _ (fun j hit miss => (missing miss (by rw [dom]; exact hit)).elim)
  have eq := law i m
  rw [Identity.p] at eq
  unfold Ro.ren Renaming.quant
  dsimp only
  rw [OpenTail.zipColumn]; exact eq

theorem roValue (ρ : Renaming) (t : Table Func) (valid : validArm p pd a = true)
    (len : q.packs.length = a.existsQuant.packs.length) {v i d}
    (mem : v ∈ a.valTypes) (run : Ro.value p poolRef ps a q ds (v,i) = some d) :
    Ro.value (updated p t) poolRef ps a (ρ.quant q) ds (v,i) = some (ρ.val d) := by
  have dom := valDomain valid (List.mem_append.mpr (.inl mem)) (armRef pd.poolArity)
  cases v <;> dsimp only [Ro.value] at run ⊢
  case' packTag _ _ pv o =>
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨_,get,run⟩ := option_bind_some run
    obtain ⟨_,pools,run⟩ := option_bind_some run
    apply Edges.via g
    apply Edges.via get
    apply Edges.via pools
    rw [roPack ρ len (i := pv) dom]; cases o
  case' packSlot _ _ pv _ _ o =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    obtain ⟨_,pools,run⟩ := option_bind_some run
    apply Edges.via get
    apply Edges.via pools
    rw [roPack ρ len (i := pv) dom]; cases o
  case' ptr _ o _ _ => cases o
  all_goals
    try dsimp only at run ⊢
    repeat
      obtain ⟨_,h,run⟩ := option_bind_some run
      apply Edges.via h
    try (cases run <;> rfl)
    all_goals split at run <;> rename_i eq
    all_goals simp only [eq, ↓reduceIte] <;> try (cases run <;> rfl)
    all_goals split at run <;> rename_i eq <;> simp only [eq, ↓reduceIte] <;> cases run <;> rfl

theorem roWits (ρ : Renaming) {xs : List (ValTy PackPool)}
    (run : xs.foldrM (Ro.witness a q) [] = some zs) :
    xs.foldrM (Ro.witness a (ρ.quant q)) [] = some (zs.map ρ.val) := by
  induction xs generalizing zs with
  | nil => cases run; rfl
  | cons v xs ih =>
    rw [Structural.rightFold] at run ⊢
    obtain ⟨_,tail,run⟩ := option_bind_some run
    apply Edges.via (ih tail)
    cases v <;> dsimp only [Ro.witness] at run ⊢ <;> try (cases run <;> rfl)
    split at run <;> rename_i eq <;> simp only [eq, ↓reduceIte] <;> cases run <;> rfl

theorem ro (ρ : Renaming) (t : Table Func) (valid : validArm p pd a = true)
    (run : roArmTypes p poolRef ps a q ds = some (vs,zs,cs)) :
    roArmTypes (updated p t) poolRef ps a (ρ.quant q) ds =
      some (vs.map ρ.val,zs.map ρ.val,cs.map ρ.cap) := by
  have inv := roArmTypes_sound run
  obtain ⟨_,g,_⟩ := option_bind_some run
  have v := mapSuccess (g := Ro.value (updated p t) poolRef ps a (ρ.quant q) ds)
    (m := ρ.val) inv.values (fun ⟨_,_⟩ m _ h => roValue ρ t valid inv.packs (zipMem m) h)
  rw [inv.caps]
  unfold roArmTypes
  apply guardVia
  · dsimp only [Renaming.quant]; rw [List.length_map]; exact passed g
  apply Edges.via v
  apply Edges.via (roWits ρ inv.witnesses)
  rfl

variable {tag tok : Option Nat} {slots : List Nat} {pv n : Nat} {o : PackOwner PoolRef}

def findOwner (x : Ctx) (tag : Option Nat) (slots : List Nat) (tok : Option Nat) :
    Option (PackOwner PoolRef) :=
  match tag, slots with
  | some r, _ => match x.val r with
    | some (.packTag _ _ _ a) => some a
    | _ => none
  | none, r :: _ => match x.val r with
    | some (.packSlot _ _ _ _ _ a) => some a
    | _ => none
  | none, [] => match tok with
    | some c => match x.cap c with
      | some (.packCap ..) => some .own
      | _ => none
    | none => none

theorem findEq (pre : CtxRel p ρ st k l x x') (used : Reads l (tag.toList ++ slots))
    (run : findOwner x tag slots tok = some o) :
    findOwner x' (tag.map ρ.vMap) (slots.map ρ.vMap) (tok.map ρ.cMap) = some o := by
  cases tag with
  | some r =>
    rw [findOwner] at run
    split at run <;> try contradiction
    rename_i _ _ _ _ get
    dsimp only [Option.map,findOwner]
    rw [pre.valAt used.first get]; exact run
  | none =>
    cases slots with
    | cons r rs =>
      rw [findOwner] at run
      split at run <;> try contradiction
      rename_i _ _ _ _ _ _ get
      dsimp only [Option.map,List.map,findOwner]
      rw [pre.valAt used.first get]; exact run
    | nil =>
      cases tok <;> try contradiction
      dsimp only [findOwner] at run
      split at run <;> try contradiction
      rename_i _ _ _ get
      dsimp only [Option.map,List.map,findOwner]
      rw [pre.caps _ _ get]; exact run

def slotRead (x : Ctx) (n : Nat) (ps : List PoolRef) (pv : Nat) (o : PackOwner PoolRef)
    (a : Nat × Nat) : Option Bool := do
  let (r,i) := a
  let v ← x.val r
  guard (decide (v = .packSlot n ps pv i v.isDep o))
  return v.isDep

theorem readEq (pre : CtxRel p ρ st k l x x') (used : Reads l slots)
    (run : (slots.zipIdx i).mapM (slotRead x n ps pv o) = some ds) :
    ((slots.map ρ.vMap).zipIdx i).mapM (slotRead x' n ps (ρ.pMap pv) o) = some ds := by
  induction slots generalizing ds i with
  | nil => exact run
  | cons r rs ih =>
    rw [List.zipIdx_cons,Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some run
    obtain ⟨_,get,hd⟩ := option_bind_some hd
    obtain ⟨_,g,hd⟩ := option_bind_some hd
    have eq := of_decide_eq_true (passed g)
    rw [eq] at get
    rw [List.map_cons,List.zipIdx_cons,Verify.mapM_cons]
    apply Edges.via (x := _) (by
      unfold slotRead
      apply Edges.via (pre.valAt used.first get)
      apply guardVia (decide_eq_true rfl)
      exact hd)
    apply Edges.via (ih used.rest tl)
    exact out

def token (x : Ctx) (pd : PackDecl) (n : Nat) (ps : List PoolRef) (pv : Nat)
    (tok : Option Nat) (o : PackOwner PoolRef) : Option Ctx :=
  match o with
  | .own => do
    guard (tok.isNone == pd.isCopy)
    tok.toList.foldlM (fun z c => z.useC c (.packCap n ps pv)) x
  | .ro r => do
    guard (!pd.isCopy)
    let some c := tok | none
    guard (x.poolRo c r)
    pure x

theorem tokenEq (pre : CtxRel p ρ st k l x x') (run : token x pd n ps pv tok o = some y) :
    ∃ z, token x' pd n ps (ρ.pMap pv) (tok.map ρ.cMap) o = some z ∧
      CtxRel p ρ st k l y z ∧ y.names = x.names := by
  cases o <;> unfold token at run ⊢
  · obtain ⟨_,g,run⟩ := option_bind_some run
    cases tok with
    | none => cases run; exact ⟨_,Edges.via g rfl,pre,rfl⟩
    | some c =>
      dsimp only [Option.toList,List.foldlM_cons,List.foldlM_nil] at run ⊢
      obtain ⟨_,use,out⟩ := option_bind_some run
      cases out
      obtain ⟨z,out,post⟩ := pre.useC use
      refine ⟨_,?_,post,namesU use⟩
      apply Edges.via g; apply Edges.via out; rfl
  · obtain ⟨_,g,run⟩ := option_bind_some run
    cases tok <;> try contradiction
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    refine ⟨_,?_,pre,rfl⟩
    apply Edges.via g
    apply guardVia (poolRo pre (passed gd))
    rfl


theorem inputForm (x : Ctx) (pd n ps pv tag slots tok) :
    packIn x pd n ps pv tag slots tok = (do
      guard (slots.length == pd.slotCount && tag.isSome == decide (pd.disc = .tag) &&
        ps.length == pd.poolArity && ps.all x.names.closedPoolRef && x.names.memNom .pack pv)
      let a ← findOwner x tag slots tok
      guard (tag.all (fun r => x.isV r (.packTag n ps pv a)))
      let ds ← slots.zipIdx.mapM (slotRead x n ps pv a)
      let y ← token x pd n ps pv tok a
      return (ds,a,y)) := by
  unfold packIn findOwner
  have compat {α β : Type} {z : Option α} {f g : α → Option β} (h : ∀ a, f a = g a) :
      (z >>= f) = (z >>= g) := by cases z with | none => rfl | some a => exact h a
  apply compat; intro
  cases tag
  case' none => cases slots
  case' nil => cases tok
  all_goals dsimp only <;> first | rfl | split
  all_goals first | (rename_i eq; rw [eq]) | (rename_i bad; dsimp only [Option.bind_eq_bind, Option.bind_none]; split <;> first | rfl | (exfalso; apply bad; assumption))
  all_goals try rfl
  all_goals
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply compat; intro
    apply compat; intro
    unfold token
    try rename_i a _ _; cases a
    all_goals try cases tok
    all_goals
      dsimp only [Option.bind_eq_bind]
      rw [Option.bind_assoc]
      all_goals apply compat; intro; rw [Option.bind_assoc]

theorem input (pre : CtxRel p ρ st k l x x') (used : Reads l (tag.toList ++ slots))
    (run : packIn x pd n ps pv tag slots tok = some (ds,o,y)) :
    ∃ z, packIn x' pd n ps (ρ.pMap pv) (tag.map ρ.vMap) (slots.map ρ.vMap) (tok.map ρ.cMap) =
        some (ds,o,z) ∧ CtxRel p ρ st k l y z ∧ y.names = x.names := by
  rw [inputForm] at run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨a,owner,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,read,run⟩ := option_bind_some run
  obtain ⟨_,tk,out⟩ := option_bind_some run
  cases out
  obtain ⟨z,tk',rel,names⟩ := tokenEq pre (pd := pd) (n := n) (ps := ps) (pv := pv)
    (tok := tok) (o := o) tk
  refine ⟨z,?_,rel,names⟩
  rw [inputForm]
  apply guardVia
  · rw [List.length_map,Option.isSome_map,pre.names,packMem]
    exact passed g
  apply Edges.via (findEq pre used (tok := tok) owner)
  apply guardVia
  · cases tag
    · rfl
    · exact pre.isV used.first (v := .packTag n ps pv o) (passed gd)
  apply Edges.via (readEq (i := 0) (n := n) (ps := ps) (pv := pv) (o := o) pre used.right read)
  apply Edges.via tk'
  rfl

variable {dep : Bool}

theorem putSlots (pre : CtxRel p ρ st k l x x') (span : Sequence ρ.vMap st.vs.next slots)
    (run : (slots.zipIdx i).foldlM
      (fun a (d,j) => a.bindV d (.packSlot n ps pv j dep o)) x = some y) :
    ∃ z, ((slots.map ρ.vMap).zipIdx i).foldlM
      (fun a (d,j) => a.bindV d (.packSlot n ps (ρ.pMap pv) j dep o)) x' = some z ∧
      CtxRel p ρ {st with vs := slots.foldl Numbering.bind st.vs} k l y z ∧ y.names = x.names := by
  induction slots generalizing st x x' i with
  | nil => cases run; exact ⟨_,rfl,pre,rfl⟩
  | cons r rs ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    unfold Sequence at span
    rw [List.map_cons,List.length_cons,List.range'_succ] at span
    obtain ⟨f,tail⟩ := List.cons.inj span
    obtain ⟨_,b',rel⟩ := pre.bindV f b
    obtain ⟨z,out,post,names⟩ := ih rel tail run
    refine ⟨z,?_,post,names.trans (namesV b)⟩
    rw [List.map_cons,List.zipIdx_cons,List.foldlM_cons]
    apply Edges.via b'
    exact out

theorem putTok (pre : CtxRel p ρ st k l x x') (span : Sequence ρ.cMap st.cs.next tok.toList)
    (run : tok.toList.foldlM (fun a c => a.bindC c (.packCap n ps pv)) x = some y) :
    ∃ z, (tok.map ρ.cMap).toList.foldlM
      (fun a c => a.bindC c (.packCap n ps (ρ.pMap pv))) x' = some z ∧
      CtxRel p ρ {st with cs := tok.toList.foldl Numbering.bind st.cs} k l y z ∧ y.names = x.names := by
  cases tok with
  | none => cases run; exact ⟨_,rfl,pre,rfl⟩
  | some c =>
    obtain ⟨_,b,endEq⟩ := option_bind_some run
    cases endEq
    obtain ⟨z,out,post⟩ := pre.bindC (by trivial) (List.cons.inj span).1 b
    refine ⟨z,?_,post,namesC b⟩
    apply Edges.via out; rfl

theorem output (pre : CtxRel p ρ st k l x x')
    (v : Sequence ρ.vMap st.vs.next (tag.toList ++ slots))
    (c : Sequence ρ.cMap st.cs.next tok.toList)
    (f : Sequence ρ.pMap st.ps.next [pv])
    (run : packOut x pd n ps pv tag slots tok dep o = some y) :
    ∃ z, packOut x' pd n ps (ρ.pMap pv) (tag.map ρ.vMap) (slots.map ρ.vMap)
      (tok.map ρ.cMap) dep o = some z ∧
      CtxRel p ρ {st with
        vs := (tag.toList ++ slots).foldl Numbering.bind st.vs,
        cs := tok.toList.foldl Numbering.bind st.cs,ps := st.ps.bind pv} k l y z ∧
      ScopeIncl x.names y.names := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,bt,run⟩ := option_bind_some run
  obtain ⟨_,bs,last⟩ := option_bind_some run
  obtain ⟨_,fr',mid⟩ := pre.fresh f fr
  have scope := ScopeIncl.fresh fr
  cases tag with
  | none =>
    cases bt
    obtain ⟨_,bs',rel,ns⟩ := putSlots mid v (i := 0) bs
    obtain ⟨z,out,post,ns'⟩ := putTok rel c last
    refine ⟨z,?_,post,by rw [ns',ns]; exact scope⟩
    unfold packOut
    apply guardVia
    · rw [List.length_map,Option.isSome_map]; exact passed gd
    apply Edges.via fr'
    apply Edges.via rfl
    apply Edges.via bs'
    exact out
  | some r =>
    obtain ⟨_,b,eq⟩ := option_bind_some bt
    cases eq
    change Sequence _ _ (r :: slots) at v
    unfold Sequence at v
    rw [List.map_cons,List.length_cons,List.range'_succ] at v
    obtain ⟨_,b',rel⟩ := mid.bindV (List.cons.inj v).1 b
    obtain ⟨_,bs',rel,ns⟩ := putSlots rel (List.cons.inj v).2 (i := 0) bs
    obtain ⟨z,out,post,ns'⟩ := putTok rel c last
    refine ⟨z,?_,post,by rw [ns',ns,namesV b]; exact scope⟩
    unfold packOut
    apply guardVia
    · rw [List.length_map,Option.isSome_map]; exact passed gd
    apply Edges.via fr'
    apply Edges.via (x := _) (by apply Edges.via b'; rfl)
    apply Edges.via bs'
    exact out

variable {r b c : Nat} {ty : E} {ts rs : List Nat} {feat dst : Option Nat} {write : Bool}

theorem addr {a} (t : Table Func) (pre : CtxRel p ρ st k l x x') (u : l.get r = some ())
    (v : l.get b = some ()) (run : address p x r b = some a) :
    address (updated p t) x' (ρ.vMap r) (ρ.vMap b) = some a := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,size,run⟩ := option_bind_some run
  obtain ⟨_,gd,out⟩ := option_bind_some run
  unfold address
  apply Edges.via (pre.valAt u get)
  apply Edges.via size
  apply guardVia (pre.isV v (passed gd))
  exact out

theorem accessEq (t : Table Func) (pre : CtxRel p ρ st k l x x') (u : l.get r = some ())
    (v : l.get b = some ()) (span : Sequence ρ.cMap st.cs.next dst.toList)
    (run : access p x r b c ts feat dst write = some (ty,dep,o,y)) :
    ∃ z, access (updated p t) x' (ρ.vMap r) (ρ.vMap b) (ρ.cMap c) (ts.map ρ.cMap)
      (feat.map ρ.cMap) (dst.map ρ.cMap) write = some (ty,dep,o,z) ∧
      CtxRel p ρ {st with cs := dst.toList.foldl Numbering.bind st.cs} k l y z ∧ y.names = x.names := by
  obtain ⟨⟨a,owner,lo,hi⟩,ad,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨ft,ok⟩ := Bool.and_eq_true_iff.mp (passed gd)
  have both := Bool.and_eq_true_iff.mpr ⟨pre.feat ft,auth t pre ok⟩
  have ad' := addr t pre u v ad
  cases dst <;> cases owner <;> try contradiction
  · obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,g,out⟩ := option_bind_some run
    obtain ⟨⟨h,f⟩,w⟩ := (show (_ ∧ _) ∧ _ from by
      simpa only [Bool.and_eq_true_iff] using passed g)
    cases out
    refine ⟨_,?_,pre,rfl⟩
    unfold access
    apply Edges.via ad'
    apply guardVia both
    apply Edges.via (pre.caps _ _ get)
    apply guardVia (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨pre.has h,f⟩,w⟩)
    rfl
  · dsimp only at run
    split at run
    · obtain ⟨_,g,out⟩ := option_bind_some run
      obtain ⟨h,f⟩ := Bool.and_eq_true_iff.mp (passed g)
      cases out
      refine ⟨_,?_,pre,rfl⟩
      unfold access
      apply Edges.via ad'
      apply guardVia both
      dsimp only [Option.map]
      rw [ite_eq_left (by assumption)]
      apply guardVia (Bool.and_eq_true_iff.mpr ⟨pre.has h,f⟩); rfl
    split at run
    all_goals
      obtain ⟨_,g,out⟩ := option_bind_some run
      cases out
      refine ⟨_,?_,pre,rfl⟩
      unfold access
      apply Edges.via ad'
      apply guardVia both
      dsimp only [Option.map]
      rw [ite_eq_right (by assumption)]
      first
      | rw [ite_eq_left (by assumption)]; apply guardVia (pool pre (passed g)); rfl
      | rw [ite_eq_right (by assumption)]; apply guardVia (poolRo pre (passed g)); rfl
  · obtain ⟨_,take,run⟩ := option_bind_some run
    obtain ⟨_,bind,out⟩ := option_bind_some run
    cases out
    obtain ⟨_,tk,rel⟩ := pre.useC take
    obtain ⟨z,res,post⟩ := rel.bindC (by trivial) (List.cons.inj span).1 bind
    refine ⟨z,?_,post,(namesC bind).trans (namesU take)⟩
    unfold access
    apply Edges.via ad'
    apply guardVia both
    apply Edges.via tk
    apply Edges.via res
    rfl

variable {pk : Option (Nat × Option Nat)}

theorem send (t : Table Func) (pre : CtxRel p ρ st k l x x') (used : Reads l rs)
    (run : dataIn p x ty rs tok = some y) :
    ∃ z, dataIn (updated p t) x' ty (rs.map ρ.vMap) (tok.map ρ.cMap) = some z ∧
      CtxRel p ρ st k l y z ∧ y.names = x.names := by
  cases ty <;> try contradiction
  · obtain ⟨_,gd,out⟩ := option_bind_some run
    obtain ⟨no,args⟩ := Bool.and_eq_true_iff.mp (passed gd)
    cases out
    refine ⟨_,?_,pre,rfl⟩
    rw [dataIn,Option.isNone_map]
    apply guardVia (Bool.and_eq_true_iff.mpr ⟨no,pre.args used args⟩); rfl
  · cases rs <;> try contradiction
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,decl,run⟩ := option_bind_some run
    obtain ⟨⟨ds,o,a⟩,inp,run⟩ := option_bind_some run
    obtain ⟨_,gd,out⟩ := option_bind_some run
    cases out
    obtain ⟨z,hit,post,ns⟩ := input (tag := none) pre used inp
    refine ⟨z,?_,post,ns⟩
    rw [List.map_cons,dataIn]
    apply Edges.via (pre.valAt used.first get)
    apply Edges.via decl
    apply Edges.via hit
    apply Edges.via gd; rfl

theorem receive (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (v : Sequence ρ.vMap st.vs.next rs)
    (c : Sequence ρ.cMap st.cs.next (pk.bind Prod.snd).toList)
    (f : Sequence ρ.pMap st.ps.next (pk.map Prod.fst).toList)
    (run : dataOut p x ty rs pk dep o = some y) :
    ∃ z, dataOut (updated p t) x' ty (rs.map ρ.vMap) (ρ.packOut pk) dep o = some z ∧
      CtxRel p ρ {st with
        vs := rs.foldl Numbering.bind st.vs,
        cs := (pk.bind Prod.snd).toList.foldl Numbering.bind st.cs,
        ps := (pk.map Prod.fst).toList.foldl Numbering.bind st.ps} k l y z ∧
      ScopeIncl x.names y.names := by
  cases ty <;> cases pk <;> try contradiction
  · rw [dataOut] at run
    obtain ⟨_,out,rel⟩ := pre.bindVs v run
    exact ⟨_,out,rel,by rw [namesVs run]; exact .refl _⟩
  · rename_i pr
    obtain ⟨a,b⟩ := pr
    obtain ⟨_,decl,run⟩ := option_bind_some run
    obtain ⟨z,out,post,sc⟩ := output (tag := none) pre v c f run
    refine ⟨z,?_,post,sc⟩
    apply Edges.via decl
    exact out

theorem loadRule (r b c ts f ds pk) :
    Transport p (updated p t) (.mem (.load r b c ts f ds pk)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨⟨ty,dep,o,a⟩,ac,run⟩ := option_bind_some run
  obtain ⟨_,ad,rel,ns⟩ := accessEq (dst := none) t pre used.first used.rest.first rfl ac
  obtain ⟨z,out,post,sc⟩ := receive t rel span.vs span.cs span.ps run
  refine ⟨z,?_,post,by rw [← ns]; exact sc⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via ad
  exact out

theorem storeRule (r b c ts f rs) :
    Transport p (updated p t) (.mem (.store r b c ts f rs)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨⟨ty,dep,o,a⟩,ac,run⟩ := option_bind_some run
  obtain ⟨_,ad,rel,ns⟩ := accessEq (dst := none) t pre used.first used.rest.first rfl ac
  obtain ⟨z,out,post,sc⟩ := send t rel used.rest.rest run
  refine ⟨z,?_,post,by rw [sc,ns]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via ad
  exact out

theorem putRule (r b c d ts f rs tok) :
    Transport p (updated p t) (.mem (.put r b c d ts f rs tok)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨⟨ty,dep,o,a⟩,ac,run⟩ := option_bind_some run
  obtain ⟨_,ad,rel,ns⟩ := accessEq (dst := some d) t pre used.first used.rest.first span.cs ac
  obtain ⟨z,out,post,sc⟩ := send t rel used.rest.rest run
  refine ⟨z,?_,post,by rw [sc,ns]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via ad
  exact out

theorem takeRule (r b c d ts f ds pk) :
    Transport p (updated p t) (.mem (.take r b c d ts f ds pk)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨⟨ty,dep,o,a⟩,ac,run⟩ := option_bind_some run
  obtain ⟨_,ad,rel,ns⟩ := accessEq (dst := some d) t pre used.first used.rest.first span.cs.split.1 ac
  obtain ⟨z,out,post,sc⟩ := receive t rel span.vs span.cs.split.2 span.ps run
  refine ⟨z,?_,post,by rw [← ns]; exact sc⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via ad
  exact out

theorem putTagRule (id a r b c d) :
    Transport p (updated p t) (.mem (.putTag id a r b c d)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,cl,run⟩ := option_bind_some run
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨_,use',rel⟩ := pre.useC use
  obtain ⟨z,out,post⟩ := rel.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesU use]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via (addr t pre used.first used.rest.first get)
  apply Edges.via gd
  apply Edges.via cl
  apply Edges.via use'
  exact out


variable {prog : Prog}

theorem domainRename {ex : NomQuant} (run : rename ex q = some w) : w.domain = ex := by
  obtain ⟨_,g,out⟩ := option_bind_some run
  cases out
  have sizes := passed g
  simp only [Bool.and_eq_true_iff] at sizes
  obtain ⟨⟨⟨⟨c,p⟩,k⟩,h⟩,l⟩ := sizes
  have c := Nat.beq_eq.mp c
  have p := Nat.beq_eq.mp p
  have k := Nat.beq_eq.mp k
  have h := Nat.beq_eq.mp h
  have l := Nat.beq_eq.mp l
  dsimp only [ExistsWits.domain]
  rw [List.map_fst_zip (Nat.le_of_eq c),List.map_fst_zip (by rw [List.length_map,p]; exact Nat.le_refl _),
    List.map_fst_zip (Nat.le_of_eq k),List.map_fst_zip (Nat.le_of_eq h),
    List.map_fst_zip (by rw [List.length_map,l]; exact Nat.le_refl _)]

def unpackTypes (p : Env) (o : PackOwner PoolRef) (ps : List PoolRef) (a : PackArm)
    (q : NomQuant) (ds : List Bool) :=
  match o with
  | .own => do armTypes ps a (← rename a.existsQuant q) ds
  | .ro pool => roArmTypes p pool ps a q ds

theorem unpackEq (ρ : Renaming) (t : Table Func) (valid : validArm p pd a = true)
    (run : unpackTypes p o ps a q ds = some (vs,zs,cs)) :
    unpackTypes (updated p t) o ps a (ρ.quant q) ds =
      some (vs.map ρ.val,zs.map ρ.val,cs.map ρ.cap) ∧ ∀ c ∈ cs, NoHandle c := by
  cases o with
  | own =>
    obtain ⟨_,ren,arm⟩ := option_bind_some run
    exact ⟨Edges.via (Calls.renamePacks ρ ren) (own ρ valid (domainRename ren) arm),ownSafe valid arm⟩
  | ro pool =>
    rw [unpackTypes] at run
    refine ⟨ro ρ t valid run,?_⟩
    rw [(roArmTypes_sound run).caps]
    exact fun _ h => nomatch h

theorem mkPackRule (id ps i pv w tag slots tok rs zs cs) (idx : index prog = some p)
    (ok : verifyProg prog = .ok ()) :
    Transport p (updated p t) (.mem (.mkPack id ps i pv w tag slots tok rs zs cs)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,decl,run⟩ := option_bind_some run
  obtain ⟨_,arm,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨⟨_,_,_⟩,types,run⟩ := option_bind_some run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨args,wits⟩ := Bool.and_eq_true_iff.mp (passed g)
  obtain ⟨_,use',rel⟩ := pre.consume use
  obtain ⟨z,out,post,sc⟩ := output rel span.vs span.cs span.ps run
  refine ⟨z,?_,post,by rw [(Transfer.splitEdit use).2.1] at sc; exact sc⟩
  have hit := arm
  rw [listGet_eq] at hit
  have valid := (Static.pack_valid idx (SoundnessMemPack.checkedPacks idx ok) decl).2 _
    (List.mem_of_getElem? hit)
  have dom := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1).2).1
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via decl
  apply Edges.via arm
  apply guardVia
  · rw [witnesses,OpenTail.domain,Ctx.external,pre.names,pre.stack]
    have h : (scopes ρ x.names).closedExistsWits (ρ.wits false w) = x.names.closedExistsWits w :=
      closedCall ρ x.names w.toCallSubst
    rw [h]; exact passed gd
  apply Edges.via (own ρ valid dom types)
  apply guardVia (Bool.and_eq_true_iff.mpr ⟨pre.args used.left args,pre.args used.right wits⟩)
  apply Edges.via use'
  exact out


theorem openPackRule (id ps pv q slots tok vs zs cs) (idx : index prog = some p)
    (ok : verifyProg prog = .ok ()) :
    Transport p (updated p t) (.mem (.openPack id ps pv q slots tok vs zs cs)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨pd,decl,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  rename_i a shape
  have valid := (Static.pack_valid idx (SoundnessMemPack.checkedPacks idx ok) decl).2 a
    (by rw [(Prod.mk.inj shape).2]; exact .head _)
  obtain ⟨⟨ds,o,b⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,inp',rel,ns⟩ := input (tag := none) pre used inp
  have tail := span.vs.split.2
  rw [← Dense.bind_count] at tail
  cases o <;> dsimp only at run
  case' own =>
    obtain ⟨_,ren,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,types,run⟩ := option_bind_some run
    have act := own ρ valid (domainRename ren) types
    have safe := ownSafe valid types
  case' ro pool =>
    obtain ⟨⟨_,_,_⟩,types,run⟩ := option_bind_some run
    obtain ⟨act,safe⟩ := unpackEq (o := .ro pool) ρ t valid types
  all_goals
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,v,run⟩ := option_bind_some run
    obtain ⟨_,z,run⟩ := option_bind_some run
    obtain ⟨_,fr',m⟩ := rel.fresh (q := q) span.ps fr
    obtain ⟨_,v',u⟩ := m.bindVs span.vs.split.1 v
    obtain ⟨_,z',h⟩ := u.bindVs tail z
    obtain ⟨result,out,post⟩ := h.bindCs (fun c m => safe c m _ _) span.cs run
    refine ⟨result,?_,?_,?_⟩
    · rw [Renaming.instr,Renaming.memory,step,Verify.memory]
      apply Edges.via decl
      dsimp only
      rw [shape]
      apply Edges.via inp'
      try apply Edges.via (Calls.renamePacks ρ ren)
      apply Edges.via act
      apply Edges.via fr'
      apply Edges.via v'
      apply Edges.via z'
      exact out
    · simp only [Renaming.bind,Ports.instr,Ports.memory,Dense.fold_append]; exact post
    rw [namesCs run,namesVs z,namesVs v,← ns]
    exact ScopeIncl.fresh fr


theorem splitCutRule (a b m r n) :
    Transport p (updated p t) (.mem (.splitCut a b m r n)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  rename_i _ s lo hi
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨_,fr',rel⟩ := pre.fresh (q := {pos := [m]}) rfl fr
  obtain ⟨z,out,post⟩ := (Arms.taintRel pre rel lo hi [m]).bindVs span.vs run
  refine ⟨z,?_,post,?_⟩
  · rw [Renaming.instr,Renaming.memory,step,Verify.memory]
    apply Edges.via (pre.valAt used.rest.first get)
    apply guardVia (pre.isV used.first (passed gd))
    apply Edges.via fr'
    exact out
  rw [namesVs run]
  change ScopeIncl x.names (Arms.taintPos x u lo hi [m]).names
  rw [Arms.taintScope]; exact ScopeIncl.fresh fr

theorem splitIdxPosRule (a b d i j r n) :
    Transport p (updated p t) (.mem (.splitIdxPos a b d i j r n)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  rename_i _ s lo hi
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨u,fr,run⟩ := option_bind_some run
  obtain ⟨_,fr',rel⟩ := pre.fresh (q := {pos := [i,j]}) rfl fr
  obtain ⟨z,out,post⟩ := (Arms.taintRel pre rel lo hi [i,j]).bindVs span.vs run
  refine ⟨z,?_,post,?_⟩
  · rw [Renaming.instr,Renaming.memory,step,Verify.memory]
    apply Edges.via (pre.valAt used.rest.first get)
    apply guardVia (pre.isV used.first (passed gd))
    apply Edges.via fr'
    exact out
  rw [namesVs run]
  change ScopeIncl x.names (Arms.taintPos x u lo hi [i,j]).names
  rw [Arms.taintScope]; exact ScopeIncl.fresh fr

theorem lenJoinRule (d i j) :
    Transport p (updated p t) (.mem (.lenJoin d i j)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,get2,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via (pre.valAt used.rest.first get2)
  apply Edges.via gd
  exact out

theorem lenBytesRule (d s i) :
    Transport p (updated p t) (.mem (.lenBytes d s i)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via gd
  exact out

theorem oneLenRule (d i) :
    Transport p (updated p t) (.mem (.oneLen d i)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via (pre.valAt used.first get)
  exact out

theorem zeroLenRule (d s i hi) :
    Transport p (updated p t) (.mem (.zeroLen d s i hi)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  all_goals
    obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
    refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
    rw [Renaming.instr,Renaming.memory,step,Verify.memory]
    apply Edges.via gd
    apply Edges.via (pre.valAt used.first get)
    exact out

theorem ptrSplitRule (a b s r u v) :
    Transport p (updated p t) (.mem (.ptrSplit a b s r u v)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,pr,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindVs span.vs run
  refine ⟨z,?_,post,by rw [namesVs run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via gd
  apply Edges.via (part pre used.rest pr)
  exact out

theorem ptrJoinRule (d a b) :
    Transport p (updated p t) (.mem (.ptrJoin d a b)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,get2,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via (pre.valAt used.first get)
  apply Edges.via (pre.valAt used.rest.first get2)
  apply guardVia (pre.isV used.rest.first (passed gd))
  exact out


theorem ptrFieldRule (d u id i j r b) :
    Transport p (updated p t) (.mem (.ptrField d u id i j r b)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨⟨a,w⟩,proj,run⟩ := option_bind_some run
  obtain ⟨_,ad,proj⟩ := option_bind_some proj
  split at proj <;> try contradiction
  obtain ⟨_,cl,proj⟩ := option_bind_some proj
  obtain ⟨_,gd,proj⟩ := option_bind_some proj
  obtain ⟨z,out,post⟩ := pre.bindVs span.vs run
  refine ⟨z,?_,post,by rw [namesVs run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  have fixed : ρ.val a = a ∧ ρ.val w = w := by
    dsimp only at proj
    split at proj
    · obtain ⟨_,_,proj⟩ := option_bind_some proj
      obtain ⟨_,_,proj⟩ := option_bind_some proj
      obtain ⟨_,_,proj⟩ := option_bind_some proj
      obtain ⟨_,_,proj⟩ := option_bind_some proj
      cases proj; exact ⟨rfl,rfl⟩
    obtain ⟨_,_,proj⟩ := option_bind_some proj
    obtain ⟨_,_,proj⟩ := option_bind_some proj
    obtain ⟨_,_,proj⟩ := option_bind_some proj
    cases proj; exact ⟨rfl,rfl⟩
  apply Edges.via (x := (a,w))
  · unfold project
    apply Edges.via (addr t pre used.first used.rest.first ad)
    apply Edges.via cl
    apply Edges.via gd
    exact proj
  rw [List.map_cons,List.map_cons,fixed.1,fixed.2] at out
  exact out

theorem popStackRule (r i f m d) :
    Transport p (updated p t) (.mem (.popStack r i f m d)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,uc,run⟩ := option_bind_some run
  obtain ⟨_,um,run⟩ := option_bind_some run
  obtain ⟨_,tk',a⟩ := pre.take tk
  obtain ⟨_,uc',b⟩ := a.useC uc
  obtain ⟨_,um',h⟩ := b.useC um
  obtain ⟨z,out,post⟩ := h.bindC (by trivial) (List.cons.inj span.cs).1 run
  refine ⟨z,?_,post,by rw [namesC run,namesU um,namesU uc,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via tk'
  obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp (passed gd)
  apply guardVia
  · rw [a.names]; exact Bool.and_eq_true_iff.mpr ⟨a.isV used.first v,c⟩
  apply Edges.via uc'
  apply Edges.via um'
  exact out

theorem freeCellRule (r i j) :
    Transport p (updated p t) (.mem (.freeCell r i j)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,tk',a⟩ := pre.take tk
  obtain ⟨z,out,post⟩ := a.useC run
  refine ⟨z,?_,post,by rw [namesU run,namesT tk]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via tk'
  obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp (passed gd)
  apply guardVia
  · rw [a.names]; exact Bool.and_eq_true_iff.mpr ⟨a.isV used.first v,c⟩
  exact out

theorem staticPtrRule (d b i j id) :
    Transport p (updated p t) (.mem (.staticPtr d b i j id)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,sz,run⟩ := option_bind_some run
  obtain ⟨_,fr',m⟩ := pre.fresh (q := {pos := [i,j]}) rfl fr
  obtain ⟨z,out,post⟩ := m.bindVs span.vs run
  refine ⟨z,?_,post,by rw [namesVs run]; exact ScopeIncl.fresh fr⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  apply Edges.via get
  apply Edges.via fr'
  apply Edges.via sz
  exact out

theorem mkFnPtrRule (d fn sid) (lookup : Program.Lookup p t) :
    Transport p (updated p t) (.mem (.mkFnPtr d fn sid)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  have h := lookup fn
  rw [get] at h
  cases hit : t.get fn <;> rw [hit] at h
  · cases h
  cases h with
  | some same =>
    apply Edges.via hit
    apply guardVia
    · rw [same.cc,same.sig]; exact passed gd
    exact out


def stackCtx (x : Ctx) (s c lo hi : Nat) : Ctx :=
  let ns := x.names.addNom .stack s
  {x with
    names := {ns with stackCells := c::ns.stackCells}
    stackPos := lo::hi::x.stackPos, nonempty := (.var lo,.var hi)::x.nonempty}

theorem stackRel (pre : CtxRel p ρ st k l x x') (s c lo hi) :
    CtxRel p ρ st k l (stackCtx x s c lo hi) (stackCtx x' s c lo hi) :=
  ⟨⟨⟨pre.vs,pre.cs,pre.ps⟩,pre.calls⟩,(fun i => pre.known i),pre.vals,pre.caps,
    by dsimp only [stackCtx]; rw [pre.names]; rfl,congrArg (lo::hi::·) pre.stack,
    congrArg ((PosExpr.var lo,PosExpr.var hi)::·) pre.nonempty,pre.joins,pre.loop,
    pre.count,pre.top,pre.floor,fun i a hit => (pre.handles i a hit).widen ⟨(added x.names .stack s).names,fun h => h,rfl⟩⟩

theorem pushStackRule (n a c lo hi s len ptr al i j frame mem) :
    Transport p (updated p t) (.mem (.pushStack n a c lo hi s len ptr al i j frame mem)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,tk,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨u,alloced,run⟩ := option_bind_some run
  obtain ⟨_,pow,alloced⟩ := option_bind_some alloced
  obtain ⟨_,fr,bv⟩ := option_bind_some alloced
  obtain ⟨_,tk',m⟩ := pre.take tk
  obtain ⟨_,fr',h⟩ := m.fresh (q := {cells := [c],pos := [lo,hi]}) rfl fr
  obtain ⟨_,bv',rel⟩ := h.bindVs span.vs bv
  obtain ⟨z,out,post⟩ := (stackRel rel s c lo hi).bindCs (by
    intro d mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> trivial) span.cs run
  refine ⟨z,?_,post,?_⟩
  · rw [Renaming.instr,Renaming.memory,step,Verify.memory]
    apply guardVia
    · rw [pre.names]; exact passed gd
    apply Edges.via tk'
    apply Edges.via (x := _) (by
      unfold alloc
      apply Edges.via pow
      apply Edges.via fr'
      exact bv')
    exact out
  rw [namesCs run,← namesT tk]
  have incl := ScopeIncl.fresh fr
  rw [← namesVs bv] at incl
  exact incl.trans ⟨(ScopeIncl.add u.names .stack s).noms,id,id⟩

theorem mkClosureRule (d sid i r b c xs) :
    Transport p (updated p t) (.mem (.mkClosure d sid i r b c xs)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.memory] at run
  unfold closure at run
  obtain ⟨_,ad,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,cl,run⟩ := option_bind_some run
  split at run <;> try contradiction
  rename_i shape
  obtain ⟨_,pd,run⟩ := option_bind_some run
  split at run <;> try contradiction
  rename_i arm
  obtain ⟨_,sig,run⟩ := option_bind_some run
  obtain ⟨_,impl,run⟩ := option_bind_some run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨_,env,run⟩ := option_bind_some run
  obtain ⟨_,args,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  rename_i pos
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.memory,step,Verify.memory]
  unfold closure
  apply Edges.via (addr t pre used.first used.rest.first ad)
  apply Edges.via cl
  rw [shape]
  apply Edges.via pd
  rw [arm]
  apply Edges.via sig
  apply Edges.via impl
  apply guardVia
  · rw [pre.names]
    have ok := passed g
    simp only [Bool.and_eq_true_iff] at ok ⊢
    exact ⟨⟨⟨ok.1.1.1,pool pre ok.1.1.2⟩,ok.1.2⟩,ok.2⟩
  apply Edges.via env
  apply Edges.via args
  rw [pos]
  apply Edges.via gd
  exact out


theorem memories (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (op : MemOp) : Transport p (updated p t) (.mem op) := by
  cases op
  case load r b c ts f ds pk => exact loadRule r b c ts f ds pk
  case store r b c ts f rs => exact storeRule r b c ts f rs
  case put r b c d ts f rs tok => exact putRule r b c d ts f rs tok
  case take r b c d ts f ds pk => exact takeRule r b c d ts f ds pk
  case putTag id a r b c d => exact putTagRule id a r b c d
  case mkPack id ps i pv w tag slots tok rs zs cs => exact mkPackRule id ps i pv w tag slots tok rs zs cs idx ok
  case openPack id ps pv q slots tok vs zs cs => exact openPackRule id ps pv q slots tok vs zs cs idx ok
  case splitCut a b m r n => exact splitCutRule a b m r n
  case splitIdxPos a b d i j r n => exact splitIdxPosRule a b d i j r n
  case lenJoin d i j => exact lenJoinRule d i j
  case lenBytes d s i => exact lenBytesRule d s i
  case oneLen d i => exact oneLenRule d i
  case zeroLen d s i hi => exact zeroLenRule d s i hi
  case ptrSplit a b s r u v => exact ptrSplitRule a b s r u v
  case ptrJoin d a b => exact ptrJoinRule d a b
  case ptrField d u id i j r b => exact ptrFieldRule d u id i j r b
  case popStack r i f m d => exact popStackRule r i f m d
  case freeCell r i j => exact freeCellRule r i j
  case staticPtr d b i j id => exact staticPtrRule d b i j id
  case mkFnPtr d fn sid => exact mkFnPtrRule d fn sid lookup
  case pushStack n a c lo hi s len ptr al i j frame mem => exact pushStackRule n a c lo hi s len ptr al i j frame mem
  case mkClosure d sid i r b c xs => exact mkClosureRule d sid i r b c xs

end LambekSpec.Passes.TransferOps
namespace LambekSpec.Passes.TransferOps
variable {ww : WordWidth}
open Verify SoundnessControl Preservation Layout Expression Edges

variable {p : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l : Registers} {t : Table Func} {i j : Nat}

variable {r b c sync : Nat} {ty : E} {a : AtomicTy PoolRef} {rs : List Nat}
  {feat pk : Option Nat} {dep : Bool}

theorem atomEq (t : Table Func) (pre : CtxRel p ρ st k l x x') (u : l.get r = some ())
    (v : l.get b = some ()) (run : atom p x a r b c sync feat = some ty) :
    atom (updated p t) x' a (ρ.vMap r) (ρ.vMap b) (ρ.cMap c) (ρ.cMap sync)
      (feat.map ρ.cMap) = some ty := by
  obtain ⟨_,ad,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,gd,out⟩ := option_bind_some run
  have g := passed gd
  simp only [Bool.and_eq_true_iff] at g
  unfold atom
  apply Edges.via (addr t pre u v ad)
  apply Edges.via (pre.caps _ _ get)
  apply guardVia
  · simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨pre.has g.1.1.1,pre.has g.1.1.2⟩,g.1.2⟩,pre.feat g.2⟩
  exact out

theorem atomInEq (t : Table Func) (pre : CtxRel p ρ st k l x x') (used : Reads l rs)
    (run : atomIn p x ty rs = true) :
    atomIn (updated p t) x' ty (rs.map ρ.vMap) = true := by
  cases ty
  case data => exact pre.args used (ts := [p.word,p.word]) run
  all_goals
    dsimp only [atomIn] at run ⊢
    obtain ⟨_,hit⟩ := Structural.present.mp run
    obtain ⟨_,out,_⟩ := send t pre used hit
    exact Structural.present.mpr ⟨_,out⟩

theorem atomOutEq (t : Table Func) (pre : CtxRel p ρ st k l x x')
    (v : Sequence ρ.vMap st.vs.next rs) (f : Sequence ρ.pMap st.ps.next pk.toList)
    (run : atomOut p x ty rs pk dep = some y) :
    ∃ z, atomOut (updated p t) x' ty (rs.map ρ.vMap) (pk.map ρ.pMap) dep = some z ∧
      CtxRel p ρ {st with vs := rs.foldl Numbering.bind st.vs, ps := pk.toList.foldl Numbering.bind st.ps}
        k l y z ∧ ScopeIncl x.names y.names := by
  cases ty
  case data =>
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨z,out,post⟩ := pre.bindVs v run
    cases pk <;> try contradiction
    exact ⟨z,Edges.via g out,post,by rw [namesVs run]; exact .refl _⟩
  all_goals
    dsimp only [atomOut] at run
    cases pk
    · exact receive (pk := none) t pre v rfl f run
    · rename_i n; exact receive (pk := some (n,none)) t pre v rfl f run

theorem upgrade (pre : CtxRel p ρ st k l x x') (used : Reads l rs) {vs}
    (run : rs.mapM (fun i => x.val i >>= independent) = some vs) :
    (rs.map ρ.vMap).mapM (fun i => x'.val i >>= independent) = some (vs.map ρ.val) := by
  induction rs generalizing vs with
  | nil => cases run; rfl
  | cons r rs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some run
    obtain ⟨_,get,ind⟩ := option_bind_some hd
    cases out
    rw [List.map_cons,Verify.mapM_cons]
    unfold independent at ind
    split at ind <;> try contradiction
    all_goals
      cases ind
      rw [pre.valAt used.first get]
      apply Edges.via rfl
      apply Edges.via (ih used.rest tl)
      rfl

theorem ioEmitRule (r c) :
    Transport p (updated p t) (.effect (.ioEmit r c)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  cases run
  refine ⟨_,?_,pre,.refl _⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply guardVia (Bool.and_eq_true_iff.mpr ⟨pre.has h.1,pre.isV used.first h.2⟩)
  rfl

theorem mmioLoadRule (d w r c) :
    Transport p (updated p t) (.effect (.mmioLoad d w r c)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 run
  refine ⟨z,?_,post,by rw [namesV run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply guardVia (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.1.1,pre.has h.1.2⟩,pre.isV used.first h.2⟩)
  exact out

theorem mmioStoreRule (w r v c) :
    Transport p (updated p t) (.effect (.mmioStore w r v c)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  cases run
  refine ⟨_,?_,pre,.refl _⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply guardVia
  · simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨h.1.1.1,pre.has h.1.1.2⟩,pre.isV used.first h.1.2⟩,pre.isV used.rest.first h.2⟩
  rfl

theorem atomicLoadRule (ty ord scope r b c s pool feat ds pk) :
    Transport p (updated p t) (.effect (.atomicLoad ty ord scope r b c s pool feat ds pk)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,atTy,run⟩ := option_bind_some run
  have check := atomEq t pre used.first used.rest.first atTy
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨z,out,post,sc⟩ := atomOutEq (pk := pk) t pre span.vs span.ps run
  refine ⟨z,?_,post,sc⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply Edges.via check
  apply guardVia (Bool.and_eq_true_iff.mpr ⟨h.1,authOpt t pre h.2⟩)
  exact out

theorem atomicStoreRule (ty ord scope r b rs c s pool feat) :
    Transport p (updated p t) (.effect (.atomicStore ty ord scope r b rs c s pool feat)) := by
  intro ρ st k l x x' y pre used span run
  dsimp only [step,Verify.effects.eq_def] at run
  obtain ⟨_,atTy,run⟩ := option_bind_some run
  have check := atomEq t pre used.first used.rest.first atTy
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  cases run
  refine ⟨_,?_,pre,.refl _⟩
  dsimp only [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply Edges.via check
  apply guardVia
  · simp only [Bool.and_eq_true_iff]
    exact ⟨⟨h.1.1,authOpt t pre h.1.2⟩,atomInEq t pre used.rest.rest h.2⟩
  rfl

theorem atomicRmwRule (f w ord scope r b v d c s) :
    Transport p (updated p t) (.effect (.atomicRmw f w ord scope r b v d c s)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,atTy,run⟩ := option_bind_some run
  have check := atomEq t pre used.first used.rest.first atTy
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  have gd' := Bool.and_eq_true_iff.mpr ⟨h.1,pre.isV used.rest.rest.first h.2⟩
  cases d with
  | none =>
    cases run
    refine ⟨_,?_,pre,.refl _⟩
    rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
    apply Edges.via check; apply guardVia gd'; rfl
  | some d =>
    obtain ⟨_,hit,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨z,out,post⟩ := pre.bindV (List.cons.inj span.vs).1 hit
    refine ⟨z,?_,post,by rw [namesV hit]; exact .refl _⟩
    rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
    apply Edges.via check; apply guardVia gd'; apply Edges.via out; rfl

theorem atomicCasRule (ty weak succ fail scope r b exp des ds ok c s pool feat pk) :
    Transport p (updated p t) (.effect (.atomicCas ty weak succ fail scope r b exp des ds ok c s pool feat pk)) := by
  intro ρ st k l x x' y pre used span run
  dsimp only [step,Verify.effects.eq_def] at run
  obtain ⟨_,atTy,run⟩ := option_bind_some run
  have check := atomEq t pre used.first used.rest.first atTy
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨_,old,run⟩ := option_bind_some run
  obtain ⟨_,old',rel,sc⟩ := atomOutEq (pk := pk) t pre span.vs.split.1 span.ps old
  have tail := span.vs.split.2
  rw [← Dense.bind_count] at tail
  obtain ⟨z,out,post⟩ := rel.bindV (List.cons.inj tail).1 run
  refine ⟨z,?_,?_,by rw [namesV run]; exact sc⟩
  · dsimp only [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
    apply Edges.via check
    apply guardVia
    · simp only [Bool.and_eq_true_iff]
      exact ⟨⟨⟨h.1.1.1,authOpt t pre h.1.1.2⟩,atomInEq t pre used.left.rest.rest h.1.2⟩,
        atomInEq t pre used.right h.2⟩
    apply Edges.via old'
    exact out
  simp only [Renaming.bind,Ports.instr,Ports.effect,Dense.fold_append]; exact post

theorem atomicWaitEqRule (w r b v c s) :
    Transport p (updated p t) (.effect (.atomicWaitEq w r b v c s)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,atTy,run⟩ := option_bind_some run
  have check := atomEq t pre used.first used.rest.first atTy
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  refine ⟨_,?_,pre,.refl _⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply Edges.via check
  apply guardVia (pre.isV used.rest.rest.first (passed gd)); rfl

theorem cpuRelaxRule (c) :
    Transport p (updated p t) (.effect (.cpuRelax c)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  refine ⟨_,?_,pre,.refl _⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply guardVia (pre.has (passed gd)); rfl

theorem fenceRule (kind c rs ds) :
    Transport p (updated p t) (.effect (.fence kind c rs ds)) := by
  intro ρ st k l x x' y pre used span run
  rw [step,Verify.effects.eq_def] at run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have h := passed gd
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨_,vs,run⟩ := option_bind_some run
  obtain ⟨z,out,post⟩ := pre.bindVs span.vs run
  refine ⟨z,?_,post,by rw [namesVs run]; exact .refl _⟩
  rw [Renaming.instr,Renaming.effect,step,Verify.effects.eq_def]
  apply guardVia
  · rw [List.isEmpty_map]; exact Bool.and_eq_true_iff.mpr ⟨pre.has h.1,h.2⟩
  apply Edges.via (upgrade pre used vs)
  exact out


theorem effects (op : EffectOp) : Transport p (updated p t) (.effect op) := by
  cases op
  case ioEmit r c => exact ioEmitRule r c
  case mmioLoad d w r c => exact mmioLoadRule d w r c
  case mmioStore w r v c => exact mmioStoreRule w r v c
  case atomicLoad ty ord scope r b c s pool feat ds pk => exact atomicLoadRule ty ord scope r b c s pool feat ds pk
  case atomicStore ty ord scope r b rs c s pool feat => exact atomicStoreRule ty ord scope r b rs c s pool feat
  case atomicRmw f w ord scope r b v d c s => exact atomicRmwRule f w ord scope r b v d c s
  case atomicCas ty weak succ fail scope r b exp des ds ok c s pool feat pk => exact atomicCasRule ty weak succ fail scope r b exp des ds ok c s pool feat pk
  case atomicWaitEq w r b v c s => exact atomicWaitEqRule w r b v c s
  case cpuRelax c => exact cpuRelaxRule c
  case fence kind c rs ds => exact fenceRule kind c rs ds

end LambekSpec.Passes.TransferOps
namespace LambekSpec.Passes.Arms
variable {ww : WordWidth}
open Verify SoundnessControl Preservation Layout Expression Edges TransferOps

variable {p : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l : Registers} {t : Table Func} {i j : Nat}

variable {ls : List Arm} {s : NomScope} {a : Arm} {rs ds : List Nat} {vs : List V} {cs : List C}
  {q : NomQuant} {prog : Prog}

theorem armOfEq (ρ : Renaming) (p : Env) (s : NomScope)
    (safe : ∀ c ∈ cs, NoHandle c) (run : armOf rs vs ds cs q = some a) :
    armOf (rs.map ρ.vMap) (vs.map ρ.val) (ds.map ρ.cMap) (cs.map ρ.cap) (ρ.quant q) =
      some (arm ρ a) ∧ slots a = ⟨rs,ds,q.packs⟩ ∧ Safe p s a := by
  obtain ⟨_,gd,out⟩ := option_bind_some run
  obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp (passed gd)
  cases out
  refine ⟨?_,?_,?_⟩
  · rw [armOf,List.length_map,List.length_map,List.length_map,List.length_map,gd,
      List.zip_map,List.zip_map]
    rfl
  · change Binders.mk ((rs.zip vs).map Prod.fst) ((ds.zip cs).map Prod.fst) _ = _
    rw [List.map_fst_zip (Nat.le_of_eq (Nat.beq_eq.mp v)),
      List.map_fst_zip (Nat.le_of_eq (Nat.beq_eq.mp c))]
    rfl
  intro z m
  exact safe _ (List.of_mem_zip (l₁ := ds) (l₂ := cs) (a := z.1) (b := z.2) m).2 _ _

theorem manyArms {α : Type} {xs : List α} {f g : α → Option Arm}
    (m : α → α) (get : α → Passes.Ports) (run : xs.mapM f = some ls)
    (each : ∀ x ∈ xs, ∀ b, f x = some b →
      g (m x) = some (arm ρ b) ∧ slots b = .ofPorts (get x) ∧ Safe p s b) :
    (xs.map m).mapM g = some (ls.map (arm ρ)) ∧ blocks ls = .ofPorts (Dense.concat xs get) ∧
      ∀ a ∈ ls, Safe p s a := by
  induction xs generalizing ls with
  | nil => cases run; exact ⟨rfl,rfl,fun _ h => nomatch h⟩
  | cons x xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,out⟩ := option_bind_some run
    cases out
    obtain ⟨act,defs,valid⟩ := each x (.head _) _ hd
    obtain ⟨more,rest,safe⟩ := ih tl (fun x mem => each x (.tail _ mem))
    refine ⟨?_,?_,?_⟩
    · rw [List.map_cons,Verify.mapM_cons,act,more]; rfl
    · rw [blocks,defs,rest]; rfl
    intro a h
    cases h with
    | head => exact valid
    | tail _ m => exact safe a m


def openOne (p : Env) (o : PackOwner PoolRef) (ps : List PoolRef) (ds : List Bool)
    (x : PackArm × OpenPackArmSpec) : Option Arm := do
  let (a,s) := x
  let (vs,zs,cs) ← match o with
    | .own => armTypes ps a (← rename a.existsQuant s.binders) ds
    | .ro pool => roArmTypes p pool ps a s.binders ds
  guard (s.valDsts.length == vs.length)
  armOf (s.valDsts ++ s.zeroWitDsts) (vs ++ zs) s.capDsts cs s.binders

def openDefs (u : OpenPackArmSpec) : Passes.Ports :=
  ⟨[],u.valDsts ++ u.zeroWitDsts,u.capDsts,u.binders.packs⟩

theorem oneOpen {pd o ps bs u d} (ρ : Renaming) (t : Table Func) (s : NomScope)
    (valid : validArm p pd d = true) (run : openOne p o ps bs (d,u) = some a) :
    openOne (updated p t) o ps bs (d,ρ.openArm u) = some (arm ρ a) ∧
      slots a = .ofPorts (openDefs u) ∧ Safe p s a := by
  cases o <;> dsimp only [openOne,Renaming.openArm] at run ⊢
  case' own =>
    obtain ⟨_,ren,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,types,run⟩ := option_bind_some run
    have act := own ρ valid (domainRename ren) types
    have safe := ownSafe valid types
  case' ro pool =>
    obtain ⟨⟨_,_,_⟩,types,run⟩ := option_bind_some run
    obtain ⟨act,safe⟩ := unpackEq (o := .ro pool) ρ t valid types
  all_goals
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨hit,defs,sc⟩ := armOfEq ρ p s safe run
    rw [List.map_append,List.map_append] at hit
    refine ⟨?_,defs,sc⟩
    try apply Edges.via (Calls.renamePacks ρ ren)
    apply Edges.via act
    apply guardVia
    · rw [List.length_map,List.length_map]; exact passed g
    exact hit

theorem brOpenPack (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (idPack ps pv tag src tok ss) :
    Narrows p (updated p t) (.brOpenPack idPack ps pv tag src tok ss) := by
  intro ρ st k l x x' y n ls pre used span run
  rw [narrow] at run
  obtain ⟨pd,decl,run⟩ := option_bind_some run
  obtain ⟨_,g,run⟩ := option_bind_some run
  obtain ⟨⟨bs,o,_⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,arms,out⟩ := option_bind_some run
  cases out
  obtain ⟨z,inp',post,ns⟩ := input (tag := tag) (slots := src) pre used inp
  have valid := (Static.pack_valid idx (SoundnessMemPack.checkedPacks idx ok) decl).2
  obtain ⟨act,defs,safe⟩ := manyArms (ρ := ρ) (p := p) (s := y.names)
    (g := openOne (updated p t) o ps bs) (f := openOne p o ps bs)
    (Prod.map id ρ.openArm) (fun u => openDefs u.2) arms
    (fun (d,u) mem _ hit => oneOpen ρ t _ (valid d (List.of_mem_zip mem).1) hit)
  have len := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (passed g)).2
  have ids := List.map_snd_zip (l₁ := pd.arms) (l₂ := ss) (Nat.le_of_eq len.symm)
  have same (xs : List (PackArm × OpenPackArmSpec)) :
      Dense.concat xs (fun a => openDefs a.2) = Dense.concat (xs.map Prod.snd) openDefs := by
    simp only [Dense.concat,List.flatMap_map]
  rw [same,ids] at defs
  rw [defs]
  refine ⟨z,st,?_,post,by rw [ns]; exact .refl _,span,rfl,safe⟩
  rw [Renaming.narrow,narrow,openArms]
  apply Edges.via decl
  apply guardVia
  · rw [List.length_map]; exact passed g
  apply Edges.via inp'
  rw [Structural.zipR]
  apply Edges.via act
  rfl

def cellMap (ρ : Renaming) (u : MatchArmSpec) : MatchArmSpec :=
  ⟨ρ.cMap u.outTag,u.outFields.map ρ.cMap,u.outPads.map ρ.cMap⟩

def cellDefs (u : MatchArmSpec) : Passes.Ports := ⟨[],[],u.outTag::(u.outFields ++ u.outPads),[]⟩

def cellOne (p : Env) (x : Ctx) (n : Nat) (ps : List PoolRef) (c b : Nat)
    (m : MemPerm) (u : MatchArmSpec × Nat) : Option Arm := do
  let (s,i) := u
  let cs ← pieces p x n ps c b m (some i) s.outFields s.outPads
  armOf [] [] (s.outTag::(s.outFields ++ s.outPads)) cs

theorem cells {ss : List MatchArmSpec} {n ps c b m} (t : Table Func)
    (pre : CtxRel p ρ st k l x x') (used : l.get b = some ())
    (run : ss.zipIdx.mapM (cellOne p x n ps c b m) = some ls) :
    (ss.map (cellMap ρ)).zipIdx.mapM (cellOne (updated p t) x' n ps c (ρ.vMap b) m) =
      some (ls.map (arm ρ)) ∧ blocks ls = .ofPorts (.matchPorts 0 0 (.cell ss)) ∧
      ∀ a ∈ ls, Safe p x.names a := by
  rw [Structural.zipI]
  have idx (xs : List MatchArmSpec) (n) : (xs.zipIdx n).map Prod.fst = xs := by
    induction xs generalizing n with
    | nil => rfl
    | cons a xs ih => rw [List.zipIdx_cons,List.map_cons,ih]
  have same (xs : List (MatchArmSpec × Nat)) :
      Dense.concat xs (fun a => cellDefs a.1) = Dense.concat (xs.map Prod.fst) cellDefs := by
    simp only [Dense.concat,List.flatMap_map]
  have h := manyArms (ρ := ρ) (p := p) (s := x.names)
    (g := cellOne (updated p t) x' n ps c (ρ.vMap b) m)
    (Prod.map (cellMap ρ) id) (fun u => cellDefs u.1) run
  rw [same,idx] at h
  simp only [Dense.concat,cellDefs,Dense.noNames] at h
  apply h
  rintro ⟨u,i⟩ _ a hit
  obtain ⟨_,pc,hit⟩ := option_bind_some hit
  obtain ⟨out,defs,safe⟩ := armOfEq ρ p x.names (fun c m => (plainPieces pc c m).2) hit
  rw [Program.mapId (fun c m => (plainPieces pc c m).1 ρ),List.map_cons,List.map_append] at out
  refine ⟨?_,defs,safe⟩
  apply Edges.via (piecesEq t pre used pc)
  exact out

abbrev Dests := List (VReg × VReg)
def destMap (ρ : Renaming) (ds : Dests) := ds.map fun (a,b) => (ρ.vMap a,ρ.vMap b)
def poolDefs (ds : Dests) : Passes.Ports := ⟨[],ds.flatMap (fun x => [x.1,x.2]),[],[]⟩

def field (p : Env) (ps : List PoolRef) (o : Owner PoolRef) (lo : PosExpr)
    (z : (VReg × VReg) × FieldLayout) : Option ValPorts := do
  let ((i,j),f) := z
  let (a,b) ← fieldVals p ps o lo f
  return [(i,a),(j,b)]

def poolOne (p : Env) (ps : List PoolRef) (o : Owner PoolRef) (lo : PosExpr)
    (z : Dests × ArmLayout) : Option Arm := do
  let (ds,a) := z
  guard (ds.length == a.fields.length)
  let vs ← (ds.zip a.fields).mapM (field p ps o lo)
  return {vs := vs.flatten}

theorem onePool {d : Dests} {ps o lo layout} (ρ : Renaming) (t : Table Func) (s : NomScope)
    (run : poolOne p ps o lo (d,layout) = some a) :
    poolOne (updated p t) ps o lo (destMap ρ d,layout) = some (arm ρ a) ∧
      slots a = .ofPorts (poolDefs d) ∧ Safe p s a := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨vs,fields,out⟩ := option_bind_some run
  cases out
  refine ⟨?_,?_,fun _ h => nomatch h⟩
  · dsimp only [poolOne,destMap]
    apply guardVia
    · rw [List.length_map]; exact passed gd
    rw [Structural.zipL,Structural.mapped]
    refine Edges.via (x := vs.map ρ.vals) ?_ ?_
    · apply mapSuccess fields
      rintro ⟨⟨i,j⟩,f⟩ _ _ hit
      obtain ⟨⟨_,_⟩,get,eq⟩ := option_bind_some hit
      cases eq
      obtain ⟨_,sz,get⟩ := option_bind_some get
      cases get
      apply Edges.via (x := _) (by unfold fieldVals; apply Edges.via sz; rfl)
      rfl
    dsimp only [arm,Renaming.vals]
    rw [List.map_flatten]; rfl
  change Binders.mk (vs.flatten.map Prod.fst) [] [] = _
  rw [Dense.pairs (Nat.beq_eq.mp (passed gd)) fields]
  · rfl
  intro i j f b hit
  obtain ⟨⟨_,_⟩,_,eq⟩ := option_bind_some hit
  cases eq; rfl

theorem pools {ss : List Dests} {as : List ArmLayout} {ps o lo}
    (ρ : Renaming) (t : Table Func) (s : NomScope) (len : ss.length = as.length)
    (run : (ss.zip as).mapM (poolOne p ps o lo) = some ls) :
    ((ss.map (destMap ρ)).zip as).mapM (poolOne (updated p t) ps o lo) =
      some (ls.map (arm ρ)) ∧ blocks ls = .ofPorts (.matchPorts 0 0 (.pool ss)) ∧
      ∀ a ∈ ls, Safe p s a := by
  rw [Structural.zipL]
  have same (xs : List (Dests × ArmLayout)) :
      Dense.concat xs (fun a => poolDefs a.1) = Dense.concat (xs.map Prod.fst) poolDefs := by
    simp only [Dense.concat,List.flatMap_map]
  have h := manyArms (ρ := ρ) (p := p) (s := s) (g := poolOne (updated p t) ps o lo)
    (Prod.map (destMap ρ) id) (fun u => poolDefs u.1) run
    (fun (_,_) _ _ hit => onePool ρ t s hit)
  rw [same,List.map_fst_zip (Nat.le_of_eq len)] at h
  simp only [Dense.concat,poolDefs,Dense.noNames] at h
  exact h

theorem brMatch (id r b c specs) : Narrows p (updated p t) (.brMatch id r b c specs) := by
  intro ρ st k l x x' y n ls pre used span run
  rw [narrow] at run
  obtain ⟨_,ad,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,cl,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  split at run <;> try contradiction
  · obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨_,arms,out⟩ := option_bind_some run
    cases out
    obtain ⟨z,use',rel⟩ := pre.useC use
    obtain ⟨act,defs,safe⟩ := cells t rel used.rest.first arms
    rw [defs]
    refine ⟨z,st,?_,rel,by rw [namesU use]; exact .refl _,span,rfl,safe⟩
    rw [Renaming.narrow,Renaming.matchArms,narrow,matchArms]
    apply Edges.via (addr t pre used.first used.rest.first ad)
    apply Edges.via cl
    apply Edges.via gd
    apply Edges.via (pre.caps _ _ get)
    apply Edges.via use'
    apply guardVia
    · rw [List.length_map]; exact passed g
    apply Edges.via act
    rfl
  · obtain ⟨_,g,run⟩ := option_bind_some run
    obtain ⟨_,arms,out⟩ := option_bind_some run
    cases out
    obtain ⟨cap,len⟩ := Bool.and_eq_true_iff.mp (passed g)
    obtain ⟨act,defs,safe⟩ := pools ρ t x.names (Nat.beq_eq.mp len) arms
    rw [defs]
    refine ⟨x',st,?_,pre,.refl _,span,rfl,safe⟩
    rw [Renaming.narrow,Renaming.matchArms,narrow,matchArms]
    apply Edges.via (addr t pre used.first used.rest.first ad)
    apply Edges.via cl
    apply Edges.via gd
    apply guardVia
    · rw [List.length_map]; exact Bool.and_eq_true_iff.mpr ⟨pool pre cap,len⟩
    apply Edges.via act
    rfl

theorem narrows (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (cond : NarrowCond) : Narrows p (updated p t) cond := by
  cases cond
  case brHasFeat => apply hasFeat
  case brSwitch => apply switch
  case brNz => apply nz
  case brLt => apply brLt
  case brLe => apply brLe
  case brUnconsLen => apply brUnconsLen
  case brTakeBytes => apply brTakeBytes
  case brLtIdx => apply indices
  case brAdj => apply adj
  case brAligned => apply brAligned
  case brDivLen => apply brDivLen
  case brPoolCastPod => apply Arms.cast
  case brAllocCell => apply Arms.alloc
  case brMatch => apply brMatch
  case brOpenPack => apply brOpenPack idx ok
  case brSpawn => apply spawnRule idx ok lookup

end LambekSpec.Passes.Arms

namespace LambekSpec.Passes
variable {ww : WordWidth}

theorem localOptProg_verify {p : Prog} (h : verifyProg p = .ok ()) : verifyProg (localOptProg p) = .ok () := by
  apply Preservation.verifyOfBodies h
  intro env t f ft g idx lookup _ checked
  exact Expression.preserve idx h lookup checked
    ⟨TransferOps.ghosts lookup,TransferOps.memories idx h lookup,
      TransferOps.effects,Arms.narrows idx h lookup⟩ f.body

end LambekSpec.Passes

namespace LambekSpec.Passes.Simulation
variable {ww : WordWidth}
open Verify SoundnessControl Preservation Layout Expression Edges TypeReplay
open Layout.Binders

variable {p q : Env} {x x' y y' z : Ctx} {ρ st : Renaming} {k : Constants}
  {l cl : Registers} {t : Table Func} {i j B : Nat} {f : Func} {ft ft' : FuncTypes}
  {prog : Prog} {e e' : Expr} {es : List Expr}

/-- The compact register interval includes no deleted definition. -/
structure Window (ρ : Renaming) (B : Nat) (st : Renaming) (src dst : Binders) : Prop where
  unique : src.vs.Nodup
  inside : st.vs.next + dst.vs.length ≤ B
  keep : ∀ i ∈ src.vs, ρ.vMap i < B → i ∈ dst.vs

variable {a b d g : Binders}

theorem apart {xs ys : List Nat} (h : (xs ++ ys).Nodup) {i} (m : i ∈ xs) (n : i ∈ ys) : False := by
  induction xs with
  | nil => cases m
  | cons j xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    cases m with
    | head => exact ne (List.mem_append.mpr (.inr n))
    | tail _ m => exact ih nd m

theorem Window.split (w : Window ρ B st (a.append b) (d.append g))
    (l : Sub d a) (r : Sub g b) :
    Window ρ B st a d ∧ Window ρ B (d.run st) b g := by
  have len : st.vs.next + (d.vs ++ g.vs).length ≤ B := w.inside
  rw [List.length_append,← Nat.add_assoc] at len
  refine ⟨⟨(left a b).vs.nodup w.unique,Nat.le_trans (Nat.le_add_right ..) len,?_⟩,
    ⟨(right a b).vs.nodup w.unique,?_,?_⟩⟩
  · intro i m lt
    exact (List.mem_append.mp (w.keep i ((left ..).vs.subset m) lt)).resolve_right
      (fun h => apart w.unique m (r.vs.subset h))
  · dsimp only [Binders.run,Renaming.bind]
    rw [Dense.bind_count]; exact len
  intro i m lt
  exact (List.mem_append.mp (w.keep i ((right ..).vs.subset m) lt)).resolve_left
    (fun h => apart w.unique (l.vs.subset h) m)

theorem Window.restrict (w : Window ρ B st a b) (sub : Sub d a) : Window ρ B st d b :=
  ⟨sub.vs.nodup w.unique,w.inside,fun i m => w.keep i (sub.vs.subset m)⟩

theorem Window.bound (w : Window ρ B st a b) : st.vs.next ≤ B :=
  Nat.le_trans (Nat.le_add_right ..) w.inside

theorem below {i j n} (lo : i ≤ j) (hi : j < i + n) : j ∈ List.range' i n := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_of_ge lo hi).elim
  | succ n ih =>
    rw [List.range'_succ]
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => subst i; exact .head _
    | inr lt => exact .tail _ (ih lt (by rw [Nat.add_right_comm]; exact hi))

theorem window {g} (h : checkFunc p f = some g) :
    Window (effective p.wordWidth f) (allDefs (localPass p.wordWidth f)).vs.length {} (allDefs f) (allDefs (localPass p.wordWidth f)) := by
  have span := (effectiveSpan h).vs
  refine ⟨?_,Nat.le_of_eq (Nat.zero_add _),?_⟩
  · obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨s,scope,h⟩ := option_bind_some h
    obtain ⟨_,dense,h⟩ := option_bind_some h
    obtain ⟨_,params,h⟩ := option_bind_some h
    obtain ⟨_,top,h⟩ := option_bind_some h
    obtain ⟨y,body,_⟩ := option_bind_some h
    have fits : Dense.Fits [] (Renaming.ofFunc f) y :=
      (Dense.initial (f := f) scope (of_decide_eq_true (passed dense)) params top).scan _ body
    rw [run_all] at fits
    have eq : (allDefs f).vs = List.range' Numbering.empty.next (allDefs f).vs.length := (Layout.dense fits.v).2
    rw [eq]; exact (Layout.distinct _ _).1
  intro i _ lt
  have m : (effective p.wordWidth f).vMap i ∈ (allDefs (localPass p.wordWidth f)).vs.map (effective p.wordWidth f).vMap := by
    rw [span]
    exact below (Nat.zero_le _) (by rw [show ({} : Renaming).vs.next = 0 from rfl,Nat.zero_add]; exact lt)
  obtain ⟨j,mem,eq⟩ := mem_map_elim m
  cases (effective p.wordWidth f).vs.injective eq
  exact mem

theorem localSub (ww : WordWidth) (k cl l e) : Sub (defs (localExpr ww k cl l e).1) (defs e) :=
  (deadSub cl l _).trans (propSub k e)

theorem localSubArms (ww : WordWidth) (k cl l es) : Sub (armDefs (Arms.localArms ww k cl l es).1) (armDefs es) :=
  (deadSubArms cl l _).trans (propSubArms k es)

def Fresh (k : Constants) (ds : List Nat) := ∀ i ∈ ds, k.get i = none

theorem typedBound {i v} (h : x.val i = some v) : i < x.vs.size := by
  cases Nat.lt_or_ge i x.vs.size with
  | inl lt => exact lt
  | inr ge => rw [Ctx.val,Array.getD,dite_eq_right (Nat.not_lt_of_ge ge)] at h; cases h

theorem fresh (ok : ConstantTypes k x) {n : Numbering} {ds}
    (size : n.next = x.vs.size) (run : (List.foldl Numbering.bind n ds).unchanged = true) :
    Fresh k ds := by
  intro i m
  rw [(Layout.dense run).2] at m
  have le := (Layout.distinct _ _).2 i m
  rw [size] at le
  cases hit : k.get i with
  | none => rfl
  | some p =>
    cases p
    exact (Nat.not_lt_of_ge le (typedBound (ok i _ _ hit))).elim

theorem track (x : Ctx) : ∃ n, Dense.Follows (fun js => x.joins = js) x.calls n x := by
  obtain ⟨n,h⟩ := Dense.checkpoint x
  exact ⟨n,h.vs,h.cs,h.ps,h.v,h.c,h.p,h.calls,rfl⟩

structure Profile where
  ρ : Renaming
  bound : Nat
  src : FuncTypes
  dst : FuncTypes

abbrev Keys := Table Verify.Ports
variable {m : Profile} {js : Keys} {rs ds : List Nat}

def InFile (m : Profile) (rs : List Nat) := ∀ i ∈ rs, m.ρ.vMap i < m.bound

structure At (m : Profile) (x : Ctx) (rs : List Nat) : Prop where
  values : ∀ i ∈ rs, ∀ v, x.val i = some v →
    m.ρ.vMap i < m.bound ∧ m.src.valTy i = some v ∧ m.dst.valTy (m.ρ.vMap i) = some (m.ρ.val v)
  caps : ∀ i c, x.cap i = some c →
    m.src.capTy i = some c ∧ m.dst.capTy (m.ρ.cMap i) = some (m.ρ.cap c)

def Caps (m : Profile) (x : Ctx) :=
  ∀ i c, x.cap i = some c →
    m.src.capTy i = some c ∧ m.dst.capTy (m.ρ.cMap i) = some (m.ρ.cap c)

def Known (m : Profile) (k : Constants) :=
  ∀ i w n, k.get i = some (w,n) → m.src.valTy i = some (.bits (.int w))

theorem known (pre : CtxRel p m.ρ st k l x x') (agree : m.src.Agrees x) : Known m k :=
  fun i w n hit => agree.values _ _ (pre.known i w n hit)

theorem caps (pre : CtxRel p m.ρ st k l x x') (a : m.src.Agrees x)
    (b : m.dst.Agrees x') : Caps m x :=
  fun i c hit => ⟨a.caps i c hit,b.caps _ _ (pre.caps i c hit)⟩

theorem atReads (pre : CtxRel p m.ρ st k l x x') (a : m.src.Agrees x)
    (b : m.dst.Agrees x') (used : Reads l rs) (bound : st.vs.next ≤ m.bound) : At m x rs := by
  refine ⟨?_,caps pre a b⟩
  intro i mem v get
  have mapped := pre.valAt (used i mem) get
  exact ⟨Nat.lt_of_lt_of_le (typedBound mapped) (pre.vs.symm ▸ bound),
    a.values i v get,b.values _ _ mapped⟩

theorem At.args {vs} (h : At m x rs) (ok : x.args rs vs = true) : InFile m rs := by
  unfold Ctx.args at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  have eq := List.map_fst_zip (l₁ := rs) (l₂ := vs) (Nat.le_of_eq (Nat.beq_eq.mp len))
  intro i mem
  obtain ⟨⟨j,v⟩,hit,rfl⟩ := mem_map_elim (eq.symm ▸ mem : i ∈ (rs.zip vs).map Prod.fst)
  exact (h.values _ mem v (of_decide_eq_true (allOk all _ hit))).1

theorem At.target {r σ a} (h : At m x (targetReads r))
    (ok : resolve p x σ r = some a) : InFile m (targetReads r) := by
  cases r
  case direct | extern => exact fun _ h => nomatch h
  all_goals
    obtain ⟨_,get,_⟩ := option_bind_some ok
    intro i mem
    cases mem with
    | head => exact (h.values _ (.head _) _ get).1
    | tail _ m => cases m

theorem At.complete {a cs w} (h : At m x rs)
    (ok : Verify.complete x a rs cs w = some y) : InFile m rs := by
  obtain ⟨_,tr,_⟩ := option_bind_some ok
  obtain ⟨_,gd,_⟩ := option_bind_some tr
  exact h.args (Bool.and_eq_true_iff.mp (passed gd)).2

theorem At.inputs {sig cs σ} (h : At m x rs)
    (ok : Verify.inputs x sig rs cs σ = some y) : InFile m rs := by
  obtain ⟨_,gd,_⟩ := option_bind_some ok
  exact h.args (Bool.and_eq_true_iff.mp (passed gd)).2

/-- The join table tracks lexical scope. The Boolean index allows the source
to skip a leading sequence of dead steps and pruned branches. Once the heads
are aligned, only their continuations may skip further steps. -/
inductive Correspondence (ww : WordWidth) (m : Profile) : Bool → Keys → Constants → Expr → Expr → Prop where
  | dead {js k op args d e e' : _} :
      ¬ m.ρ.vMap d < m.bound → Fresh k [d] → Known m (update ww k op args d) →
      Correspondence ww m true js (update ww k op args d) e e' →
      Correspondence ww m true js k (.step (.pure op args d) e) e'
  | prune {js k cond arms i e e' : _} :
      selected k cond = some i → listGet arms i = some e → Correspondence ww m true js k e e' →
      Correspondence ww m true js k (.branch cond arms) e'
  | pure {skip js k op args d e e' p x y : _} :
      step p x (.pure op args d) = some y →
      At m x (Passes.Ports.instr (propagate ww k op args d)).reads →
      Fresh k [d] → Known m (update ww k op args d) →
      Correspondence ww m true js (update ww k op args d) e e' →
      Correspondence ww m skip js k (.step (.pure op args d) e) (.step (m.ρ.instr (propagate ww k op args d)) e')
  | instr {skip js k i e e' p x y : _} :
      (∀ op args d, i ≠ .pure op args d) → step p x i = some y →
      At m x (Passes.Ports.instr i).reads → Caps m y → Fresh k (Passes.Ports.instr i).vals →
      Correspondence ww m true js k e e' → Correspondence ww m skip js k (.step i e) (.step (m.ρ.instr i) e')
  | call {skip js k target rs cs ds ts σ q e e' : _} :
      InFile m (targetReads target) → InFile m rs → Fresh k ds → Correspondence ww m true js k e e' →
      Correspondence ww m skip js k (.call target rs cs ds ts σ q e)
        (.call (m.ρ.target target) (rs.map m.ρ.vMap) (cs.map m.ρ.cMap) (ds.map m.ρ.vMap)
          (ts.map m.ρ.cMap) (m.ρ.call σ) (m.ρ.quant q) e')
  | join {skip js k r c ds cs q e e' : _} :
      InFile m [r] → Fresh k ds → Correspondence ww m true js k e e' →
      Correspondence ww m skip js k (.threadJoin r c ds cs q e)
        (.threadJoin (m.ρ.vMap r) (m.ρ.cMap c) (ds.map m.ρ.vMap) (cs.map m.ρ.cMap) (m.ρ.quant q) e')
  | jp {skip js k j vs cs q b e b' e' port : _} :
      js.get j = none → Fresh k (vs.map Prod.fst) → Correspondence ww m true js k b b' →
      Correspondence ww m true (js.put j port) k e e' →
      Correspondence ww m skip js k (.jp j vs cs q b e) (.jp j (m.ρ.vals vs) (m.ρ.caps cs) (m.ρ.quant q) b' e')
  | loop {skip js k rs cs w vs ds q e e' : _} :
      InFile m rs → Fresh k (vs.map Prod.fst) → Correspondence ww m true js k e e' →
      Correspondence ww m skip js k (.loop rs cs w vs ds q e) (.loop (rs.map m.ρ.vMap) (cs.map m.ρ.cMap)
        (m.ρ.wits true w) (m.ρ.vals vs) (m.ρ.caps ds) (m.ρ.quant q) e')
  | branch {skip js k cond es es' p x y ls : _} :
      narrow p x es.length cond = some (y,ls) →
      At m x (Passes.Ports.narrow cond).reads → Fresh k (Passes.Ports.narrow cond).vals →
      es'.length = es.length →
      (∀ i e d, listGet es i = some e → listGet es' i = some d → Correspondence ww m true js k e d) →
      Correspondence ww m skip js k (.branch cond es) (.branch (m.ρ.narrow cond) es')
  | jmp {skip js k j rs cs w port : _} :
      js.get j = some port → InFile m rs →
      Correspondence ww m skip js k (.jmp j rs cs w) (.jmp j (rs.map m.ρ.vMap) (cs.map m.ρ.cMap) (m.ρ.wits true w))
  | cont {skip js k rs cs w : _} :
      InFile m rs → Correspondence ww m skip js k (.contLoop rs cs w)
        (.contLoop (rs.map m.ρ.vMap) (cs.map m.ρ.cMap) (m.ρ.wits true w))
  | tail {skip js k target rs cs σ w : _} :
      InFile m (targetReads target) → InFile m rs →
      Correspondence ww m skip js k (.tailCall target rs cs σ w) (.tailCall (m.ρ.target target)
        (rs.map m.ρ.vMap) (cs.map m.ρ.cMap) (m.ρ.call σ) (m.ρ.wits false w))
  | ret {skip js k rs cs w : _} :
      InFile m rs → Correspondence ww m skip js k (.ret rs cs w)
        (.ret (rs.map m.ρ.vMap) (cs.map m.ρ.cMap) (m.ρ.wits false w))
  | exit {skip js k r c : _} : InFile m [r] → Correspondence ww m skip js k (.exit r c) (.exit (m.ρ.vMap r) (m.ρ.cMap c))
  | trap {skip js k c : _} : Correspondence ww m skip js k (.trap c) (.trap (m.ρ.cMap c))

abbrev Code (ww : WordWidth) (m : Profile) := Correspondence ww m true
abbrev Head (ww : WordWidth) (m : Profile) := Correspondence ww m false

def Compile (p q : Env) (f : Func) (m : Profile) (e : Expr) :=
  ∀ {x x' y st k cl l}, ScopeIncl f.quant.universals x.names →
    CheckedExpr p f m.src x e → verifyExpr p f x e = some y →
    CtxRel p m.ρ st k (localExpr p.wordWidth k cl l e).2 x x' →
    Layout.Span m.ρ st (defs (localExpr p.wordWidth k cl l e).1) →
    Window m.ρ m.bound st (defs e) (defs (localExpr p.wordWidth k cl l e).1) →
    CheckedExpr q (Program.opt p.wordWidth f) m.dst x' (renumberExpr m.ρ (localExpr p.wordWidth k cl l e).1) →
    Code p.wordWidth m x.joins k e (renumberExpr m.ρ (localExpr p.wordWidth k cl l e).1)

theorem certStep {i} (edge : Transport p q i)
    (other : ∀ op args d, i ≠ .pure op args d)
    (ih : Compile p q f m e) : Compile p q f m (.step i e) := by
  intro x x' y st k cl l scope tr run pre span w tr'
  obtain ⟨a,step,agree,next⟩ := tr.step_inv
  rw [verifyExpr,step] at run
  let body := localExpr p.wordWidth k cl l e
  have eq : localExpr p.wordWidth k cl l (.step i e) =
      (.step i body.1,mark body.2 (Passes.Ports.instr i).reads) := by
    cases i <;> first | rfl | exact (other _ _ _ rfl).elim
  rw [eq] at pre span w tr' ⊢
  change Layout.Span m.ρ st ((Binders.ofPorts (.instr i)).append (defs body.1)) at span
  obtain ⟨_,edge',rel,inc⟩ := edge pre (mark_spec _ _).1 span.split.1 step
  change CheckedExpr _ _ _ _ (.step _ _) at tr'
  obtain ⟨_,hit,ag,tail⟩ := tr'.step_inv
  cases hit.symm.trans edge'
  obtain ⟨_,fit⟩ := track x
  have after := fit.step step
  refine Correspondence.instr other step (atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 w.bound)
    (caps rel agree ag) (fresh pre.known fit.vs after.v) ?_
  rw [after.control]
  exact ih (cl := cl) (l := l) (scope.trans inc) next run rel.unmark span.split.2
    (w.split (.refl _) (localSub p.wordWidth k cl l e)).2 tail

theorem certPure (width : q.wordWidth = p.wordWidth) (op args d) (ih : Compile p q f m e) :
    Compile p q f m (.step (.pure op args d) e) := by
  intro x x' y st k cl l scope tr run pre span w tr'
  obtain ⟨a,step,ag,next⟩ := tr.step_inv
  rw [verifyExpr,step] at run
  have sub : ScopeIncl f.quant.universals a.names := by
    obtain ⟨_,_,bind⟩ := option_bind_some step
    rw [namesV bind]; exact scope
  obtain ⟨_,fit⟩ := track x
  have after := fit.step step
  have fr : Fresh k [d] := fresh pre.known fit.vs after.v
  let o := foldOp p.wordWidth k op args
  let clean := if removable cl o.1 o.2 then cl.put d () else cl
  let b := localExpr p.wordWidth (update p.wordWidth k op args d) clean l e
  have pass := purePass p.wordWidth k cl l op args d e
  change _ = if removable cl o.1 o.2 && (b.2.get d).isNone then b
      else (.step (propagate p.wordWidth k op args d) b.1,mark b.2 (Passes.Ports.instr (propagate p.wordWidth k op args d)).reads) at pass
  have small := localSub p.wordWidth (update p.wordWidth k op args d) clean l e
  rw [pass] at pre span w tr' ⊢
  split at pre <;> rename_i eq
  · rw [ite_eq_left eq] at span w tr' ⊢
    have dead : b.2.get d = none := by
      have empty := (Bool.and_eq_true_iff.mp eq).2
      cases h : b.2.get d
      · rfl
      rw [h] at empty; cases empty
    have mid := pre.delete step dead
    refine Correspondence.dead ?_ fr (known mid ag) ?_
    · intro lt
      have nd : (d :: (defs e).vs).Nodup := w.unique
      exact (List.nodup_cons.mp nd).1 (small.vs.subset (w.keep d (.head _) lt))
    rw [after.control]
    exact ih (cl := clean) (l := l) sub next run mid span (w.restrict (right _ _)) tr'
  rw [ite_eq_right eq] at span w tr' ⊢
  have form : Binders.ofPorts (.instr (propagate p.wordWidth k op args d)) = ⟨[d],[],[]⟩ := by
    unfold propagate; split <;> rfl
  change Layout.Span m.ρ st ((Binders.ofPorts (.instr (propagate p.wordWidth k op args d))).append (defs b.1)) at span
  change Window m.ρ m.bound st (Binders.append ⟨[d],[],[]⟩ (defs e))
    ((Binders.ofPorts (.instr (propagate p.wordWidth k op args d))).append (defs b.1)) at w
  rw [form] at span w
  obtain ⟨_,edge,rel⟩ := pre.retain (env' := q) width (List.cons.inj span.split.1.vs).1 step
  change CheckedExpr _ _ _ _ (.step _ _) at tr'
  obtain ⟨_,hit,_,tail⟩ := tr'.step_inv
  cases hit.symm.trans edge
  refine Correspondence.pure step (atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 w.bound)
    fr (known rel ag) ?_
  rw [after.control]
  exact ih (cl := clean) (l := l) sub next run rel span.split.2 (w.split (.refl _) small).2 tail

theorem certCall {target vs cs ds es σ q} (idx : index prog = some p)
    (ok : verifyProg prog = .ok ()) (lookup : Program.Lookup p t)
    (ih : Compile p (updated p t) f m e) :
    Compile p (updated p t) f m (.call target vs cs ds es σ q e) := by
  intro x x' y st k cl l scope tr run pre span w tr'
  obtain ⟨a,step,_,next⟩ := tr.call_inv
  rw [verifyExpr,step] at run
  let body := localExpr p.wordWidth k cl l e
  change CtxRel p m.ρ st k (mark (mark body.2 vs) (targetReads target)) x x' at pre
  change Layout.Span m.ρ st (Binders.append ⟨ds,es,q.packs⟩ (defs body.1)) at span
  obtain ⟨here,rest⟩ := span.split
  obtain ⟨⟨sig,fs⟩,res,step⟩ := option_bind_some step
  obtain ⟨src,args,out⟩ := option_bind_some step
  obtain ⟨valid,gs,res',same⟩ := Calls.targets idx ok lookup pre (mark_spec _ _).1 res
  obtain ⟨arg,ns,b,args',rel⟩ := Calls.arguments pre.unmark (mark_spec _ _).1 valid args
  obtain ⟨u,out',post⟩ := Calls.output (Calls.record rel.unmark same) valid arg here out
  have sub : ScopeIncl f.quant.universals src.names := by rw [ns]; exact scope
  change CheckedExpr _ _ _ _ (.call _ _ _ _ _ _ _ _) at tr'
  obtain ⟨_,hit,_,tail⟩ := tr'.call_inv
  obtain ⟨_,res2,hit⟩ := option_bind_some hit
  cases res2.symm.trans res'
  obtain ⟨_,args2,hit⟩ := option_bind_some hit
  cases args2.symm.trans args'
  cases hit.symm.trans out'
  obtain ⟨n,fit⟩ := track x
  have after := Dense.Follows.outputs (ρ := n)
    (by exact (fit.inputs args).move rfl rfl rfl (fun {_} m => List.mem_append.mpr (.inr m))) out
  refine Correspondence.call ((atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 w.bound).target res)
    ((atReads pre.unmark tr.agrees tr'.agrees (mark_spec _ _).1 w.bound).inputs args)
    (fresh pre.known fit.vs after.v) ?_
  rw [after.control]
  exact ih (cl := cl) (l := l) (sub.trans (by have inc := scopeOutputs out; exact inc))
    next run post rest (w.split (.refl _) (localSub p.wordWidth k cl l e)).2 tail

theorem certJoin {r c ds es q} (idx : index prog = some p)
    (ok : verifyProg prog = .ok ()) (lookup : Program.Lookup p t)
    (ih : Compile p (updated p t) f m e) :
    Compile p (updated p t) f m (.threadJoin r c ds es q e) := by
  intro x x' y st k cl l scope tr run pre span w tr'
  obtain ⟨h,fn,σ,a,sig,b,take,id,ch,out,_,next⟩ := tr.threadJoin_inv
  rw [verifyExpr,take,Option.bind_eq_bind,Option.bind_some] at run
  dsimp only at run
  rw [id] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  rw [ch,Option.bind_eq_bind,Option.bind_some,out] at run
  let body := localExpr p.wordWidth k cl l e
  change CtxRel p m.ρ st k (body.2.put r ()) x x' at pre
  change Layout.Span m.ρ st (Binders.append ⟨ds,es,q.packs⟩ (defs body.1)) at span
  obtain ⟨here,rest⟩ := span.split
  obtain ⟨ch',valid,g,get,quant⟩ := Calls.child idx ok lookup ch
  obtain ⟨j,hit,inst⟩ := pre.handles _ _ (Ctx.take_inv take).1
  cases hit.symm.trans get
  have arg : instantiates a.names sig.quant σ = true := by rw [quant,namesT take]; exact inst
  obtain ⟨a',take',rel⟩ := pre.take take
  have small := Expression.shrink rel ((Expression.Covers.refl body.2).put r)
  obtain ⟨b',out',post⟩ := Calls.output small valid arg here out
  have sub : ScopeIncl f.quant.universals a.names := by rw [namesT take]; exact scope
  change CheckedExpr _ _ _ _ (.threadJoin _ _ _ _ _ _) at tr'
  obtain ⟨_,_,_,_,_,_,take2,_,ch2,out2,_,tail⟩ := tr'.threadJoin_inv
  cases take2.symm.trans take'
  cases ch2.symm.trans ch'
  cases out2.symm.trans out'
  obtain ⟨_,fit⟩ := track x
  have after := (fit.take take).outputs out
  refine Correspondence.join ?_ (fresh pre.known fit.vs after.v) ?_
  · intro i mem
    cases mem with
    | tail _ h => cases h
    | head =>
      have get := rel.valAt (Table.get_put_same ..) (of_decide_eq_true id)
      exact Nat.lt_of_lt_of_le (typedBound get) (rel.vs.symm ▸ w.bound)
  rw [after.control]
  exact ih (cl := cl) (l := l) (sub.trans (by have inc := scopeOutputs out; exact inc))
    next run post rest (w.split (.refl _) (localSub p.wordWidth k cl l e)).2 tail

theorem certJp {j vs cs ex b} (lookup : Program.Lookup p t)
    (verify : Preserves p (updated p t) f m.ρ m.src b)
    (body : Compile p (updated p t) f m b) (cont : Compile p (updated p t) f m e) :
    Compile p (updated p t) f m (.jp j vs cs ex b e) := by
  intro x x' y st k cl l scope tr run pre span w tr'
  rw [verifyExpr] at run
  obtain ⟨_,free,run⟩ := option_bind_some run
  obtain ⟨a,d,tc,tp,tce,tpe,bind,_,checked,block,_,next⟩ := tr.jp_inv
  subst tc tp
  dsimp only at run
  rw [bind,Option.bind_eq_bind,Option.bind_some,block] at run
  let l₁ := (localExpr p.wordWidth k cl l b).2
  let b' := (localExpr p.wordWidth k cl l b).1
  let e' := (localExpr p.wordWidth k cl l₁ e).1
  change CtxRel p m.ρ st k (localExpr p.wordWidth k cl l₁ e).2 x x' at pre
  change Layout.Span m.ρ st ((Binders.ofPorts (.params vs cs ex)).append
    ((defs b').append (defs e'))) at span
  obtain ⟨params,span⟩ := span.split
  obtain ⟨spanB,spanE⟩ := span.split
  have smaller : CtxRel p m.ρ st k l₁ x x' := shrink pre (covers cl l₁ (pureProp p.wordWidth k e))
  obtain ⟨a',bind',inner⟩ := (inside smaller).bindPorts (fs := p.funcs.map (Program.opt p.wordWidth))
    lookup params bind
  have inc : ScopeIncl f.quant.universals a.names :=
    scope.trans (by have inc := scopePorts bind; exact inc)
  obtain ⟨d',ok,post⟩ := verify (cl := cl) (l := l) inc checked block inner spanB
  let port := Verify.ports vs cs ex
    (if x.names.stackCells.isEmpty then [] else ex.cells)
    (if x.stackPos.isEmpty then [] else ex.pos)
  have mid := pre.join (j := j) (a := port) post
    (SoundnessControl.Checkpoint.restore (x := x) bind block _ _)
    (SoundnessControl.Checkpoint.restore (x := x') bind' ok _ _)
  rw [Layout.scan] at mid
  change CheckedExpr _ _ _ _ (.jp j (m.ρ.vals vs) (m.ρ.caps cs) (m.ρ.quant ex)
    (renumberExpr m.ρ b') (renumberExpr m.ρ e')) at tr'
  obtain ⟨_,_,tc,tp,ce,pe,b2,_,trB,runB,_,trE⟩ := tr'.jp_inv
  subst tc tp
  have sc : x'.names.stackCells = x.names.stackCells := by rw [pre.names]; rfl
  rw [sc,congrArg List.isEmpty pre.stack,show (m.ρ.quant ex).cells = ex.cells from rfl,
    show (m.ρ.quant ex).pos = ex.pos from rfl] at b2 trE
  cases b2.symm.trans bind'
  cases runB.symm.trans ok
  rw [mapPorts] at trE
  obtain ⟨n,fit⟩ := track x
  have after := Dense.Follows.bindPorts (ρ := n)
    (by exact fit.move rfl rfl rfl (fun {_} m => m)) bind
  have subB := localSub p.wordWidth k cl l b
  have subE := localSub p.wordWidth k cl l₁ e
  have wins := (w.split (.refl _) (subB.both subE)).2.split subB subE
  have empty : x.joins.get j = none := by
    cases hit : x.joins.get j with
    | none => rfl
    | some => rw [hit] at free; cases free
  refine Correspondence.jp (port := port) empty (fresh pre.known fit.vs after.v) ?_ ?_
  · rw [after.control]
    exact body (cl := cl) (l := l) inc checked block inner spanB wins.1 trB
  exact cont (cl := cl) (l := l₁) (by exact scope) next run mid spanE wins.2 trE

theorem certLoop {rs cs w ds es ex} (lookup : Program.Lookup p t)
    (body : Compile p (updated p t) f m e) :
    Compile p (updated p t) f m (.loop rs cs w ds es ex e) := by
  intro x x' y st k cl l scope tr run pre span win tr'
  obtain ⟨a,b,tc,tp,port,tce,tpe,target,complete,bind,_,next⟩ := tr.loop_inv
  subst port tc tp
  rw [verifyExpr] at run
  dsimp only at run
  rw [complete,Option.bind_eq_bind,Option.bind_some,bind] at run
  let e' := localExpr p.wordWidth k cl l e
  change CtxRel p m.ρ st k (mark e'.2 rs) x x' at pre
  change Layout.Span m.ρ st ((Binders.ofPorts (.params ds es ex)).append
    (Layout.defs e'.1)) at span
  obtain ⟨params,span⟩ := span.split
  obtain ⟨a',comp,mid⟩ := doneEdge pre (mark_spec _ _).1 complete
  have enter (t : Verify.Ports) :
      CtxRel p m.ρ st k e'.2 {a with loop := some t} {a' with loop := some (Preservation.ports m.ρ t)} :=
    ⟨⟨⟨mid.vs,mid.cs,mid.ps⟩,mid.calls⟩,(fun i => mid.known i),mid.unmark.vals,mid.caps,
      mid.names,mid.stack,mid.nonempty,mid.joins,rfl,mid.count,mid.top,mid.floor,mid.handles⟩
  obtain ⟨b',bind',inner⟩ := (enter _).bindPorts (fs := p.funcs.map (Program.opt p.wordWidth)) lookup params bind
  change CheckedExpr _ _ _ _ (.loop _ _ _ _ _ _ _) at tr'
  obtain ⟨_,_,tc,tp,target,ce,pe,te,comp2,b2,_,tail⟩ := tr'.loop_inv
  subst target tc tp
  have sc : x'.names.stackCells = x.names.stackCells := by rw [pre.names]; rfl
  rw [sc,pre.stack,mapPorts] at comp2 b2
  cases comp2.symm.trans comp
  cases b2.symm.trans bind'
  obtain ⟨n,fit⟩ := track x
  have after := Dense.Follows.bindPorts (ρ := n)
    (by exact (fit.complete complete).move rfl rfl rfl (fun {_} m => m)) bind
  refine Correspondence.loop ((atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 win.bound).complete complete)
    (fresh pre.known fit.vs after.v) ?_
  rw [after.control]
  exact body (cl := cl) (l := l)
    ((show ScopeIncl f.quant.universals a.names by rw [scopeComplete complete]; exact scope).trans
      (by have inc := scopePorts bind; exact inc)) next run inner span
    (win.split (.refl _) (localSub p.wordWidth k cl l e)).2 tail

open Arms SoundnessControl.Checkpoint

theorem certArms {ls : List Arm} (verify : Bodies p q f m.ρ m.src es)
    (bodies : ∀ e ∈ es, Compile p q f m e)
    (scope : ScopeIncl f.quant.universals x.names)
    (tr : CheckedArms p f m.src x es ls) (run : verifyArms p f x es ls = some y)
    (pre : CtxRel p m.ρ st k (localArms p.wordWidth k cl l es).2 x x')
    (span : Layout.Span m.ρ st (armDefs (localArms p.wordWidth k cl l es).1))
    (valid : ∀ a ∈ ls, Safe p x.names a)
    (space : ∀ a ∈ ls, Space x a) (room : ∀ a ∈ ls, Ready x' (arm m.ρ a))
    (w : Window m.ρ m.bound st (armDefs es) (armDefs (localArms p.wordWidth k cl l es).1))
    (tr' : CheckedArms q (Program.opt p.wordWidth f) m.dst x' (renumberArms m.ρ (localArms p.wordWidth k cl l es).1)
      (ls.map (arm m.ρ))) :
    ∀ i e d, listGet es i = some e →
      listGet (renumberArms m.ρ (localArms p.wordWidth k cl l es).1) i = some d → Code p.wordWidth m x.joins k e d := by
  induction es generalizing x x' st ls l with
  | nil => intro i e d hit; cases i <;> cases hit
  | cons e es ih =>
    cases tr with
    | @cons _ _ _ a as u b _ act tr body rest =>
      rw [verifyArms,act,Option.bind_eq_bind,Option.bind_some,body] at run
      let first := localExpr p.wordWidth k cl l e
      let tail := localArms p.wordWidth k cl first.2 es
      change CtxRel p m.ρ st k tail.2 x x' at pre
      change Layout.Span m.ρ st ((defs first.1).append (armDefs tail.1)) at span
      obtain ⟨here,more⟩ := span.split
      have small : CtxRel p m.ρ st k first.2 x x' :=
        Expression.shrink pre (Expression.coversArms cl first.2 (pureArms p.wordWidth k es))
      have left := space a (.head _)
      have right := room a (.head _)
      obtain ⟨u',act',inner,inc⟩ := activatePair small (valid _ (.head _)) left right act
      obtain ⟨b',body',post⟩ := verify e (.head _) (cl := cl) (l := l)
        (scope.trans inc) tr body inner here
      change CheckedArms _ _ _ _ (_::_) (_::_) at tr'
      cases tr' with
      | cons _ act2 checked body2 rest' =>
        cases act2.symm.trans act'
        cases body2.symm.trans body'
        have wins := w.split (localSub p.wordWidth k cl l e) (localSubArms p.wordWidth k cl first.2 es)
        intro i v d hit got
        cases i with
        | zero =>
          cases hit
          cases got
          obtain ⟨_,fit⟩ := track x
          rw [(fit.activate act).control]
          exact bodies _ (.head _) (cl := cl) (l := l) (scope.trans inc) tr body inner here wins.1 checked
        | succ i =>
          have ex : Ctx.Extends x.arrays (b.unwind x.toScope x.undo).arrays :=
            Ctx.Recorded.restore_all (recordExpr e (t := x) (activateTrack left act) body) (.refl _)
          have ex' : Ctx.Extends x'.arrays (b'.unwind x'.toScope x'.undo).arrays :=
            Ctx.Recorded.restore_all (recordExpr _ (t := x') (activateTrack right.1 act') body') (.refl _)
          have mid := pre.unwind post ex ex'
          rw [Layout.scan] at mid
          exact ih (l := first.2) (fun d m => verify d (.tail _ m)) (fun d m => bodies d (.tail _ m))
            (by exact scope) rest run mid more (fun d m => valid d (.tail _ m))
            (fun d m => extendSpace (space d (.tail _ m)) ex)
            (fun d m => ⟨extendSpace (room d (.tail _ m)).1 ex',(room d (.tail _ m)).2⟩)
            wins.2 rest' i v d hit got

theorem certBranch {c} (edge : Narrows p q c) (verify : Bodies p q f m.ρ m.src es)
    (bodies : ∀ e ∈ es, Compile p q f m e) : Compile p q f m (.branch c es) := by
  intro x x' y st k cl l scope tr run pre span w tr'
  unfold localExpr at pre span w tr' ⊢
  rw [pureProp] at pre span w tr' ⊢
  dsimp only at pre span w tr' ⊢
  cases sel : selected k c >>= fun i => listGet (pureArms p.wordWidth k es) i with
  | some e =>
    rw [sel] at pre span w tr'
    obtain ⟨i,idx,hit⟩ := option_bind_some sel
    obtain ⟨d,mem,get,eq⟩ := selectedSource hit
    subst e
    obtain ⟨a,b,ext,sc,cs,checked,sub,_⟩ := selectedArm tr run pre.known idx get
    have ns : ScopeIncl f.quant.universals a.names := by rw [congrArg Scope.names sc]; exact scope
    refine Correspondence.prune idx get ?_
    rw [← show a.joins = x.joins from congrArg Scope.joins sc]
    exact bodies d mem (cl := cl) (l := l) ns checked sub (pre.extendSource ext sc cs) span
      (w.restrict ((armSub get).trans (right ..))) tr'
  | none =>
    rw [sel] at pre span w tr'
    let arms := localArms p.wordWidth k cl l es
    change CtxRel p m.ρ st k (mark arms.2 (Passes.Ports.narrow c).reads) x x' at pre
    change Layout.Span m.ρ st ((Binders.ofPorts (.narrow c)).append (armDefs arms.1)) at span
    obtain ⟨a,ls,b,nar,_,res,_,trace⟩ := tr.branch_inv
    rw [verifyExpr,nar,Option.bind_eq_bind,Option.bind_some] at run
    dsimp only at run
    rw [res] at run
    obtain ⟨a',mid,nar',rel,inc,here,eq,valid⟩ := edge pre (mark_spec _ _).1 span.split.1 nar
    obtain ⟨b',res',post,sc⟩ := reserveMany rel.unmark here res
    rw [eq] at post
    have space : ∀ d ∈ ls, Space b d := by
      intro d mem
      obtain ⟨u,mem,no,v,t⟩ := narrowCopies nar d mem
      unfold Space; rw [v,t]; exact (reserveAll res).2.2 u mem no
    have room := ready nar' res' rel.floor
    change CheckedExpr _ _ _ _ (.branch (m.ρ.narrow c) (renumberArms m.ρ arms.1)) at tr'
    obtain ⟨_,_,_,nar2,_,res2,_,tail⟩ := tr'.branch_inv
    have len : (renumberArms m.ρ arms.1).length = es.length := lengths ..
    rw [len] at nar2
    cases nar2.symm.trans nar'
    cases res2.symm.trans res'
    obtain ⟨_,fit⟩ := track x
    have after := fit.narrow nar res
    refine Correspondence.branch nar (atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 w.bound)
      (fresh pre.known fit.vs after.v) len ?_
    rw [after.control]
    exact certArms (cl := cl) (l := l) verify bodies
      (by rw [sc]; exact scope.trans inc) trace run post span.split.2
      (by rw [sc]; exact valid) space (fun d mem => room _ (mem_map_of_mem _ mem))
      (w.split (.refl _) (localSubArms p.wordWidth k cl l es)).2 tail

theorem rules (idx : index prog = some p) (ok : verifyProg prog = .ok ()) (lookup : Program.Lookup p t) :
    Expression.Cases p (updated p t) :=
  ⟨TransferOps.ghosts lookup,TransferOps.memories idx ok lookup,
    TransferOps.effects,Arms.narrows idx ok lookup⟩

mutual
theorem compile {g} (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (checked : checkFunc p f = some g)
    (mapping : m.ρ = effective p.wordWidth f) (e : Expr) : Compile p (updated p t) f m e := by
  cases e with
  | step i e =>
    have ih : Compile p (updated p t) f m e := compile idx ok lookup checked mapping e
    intro x x' y st k cl l
    cases i with
    | pure op args d => exact certPure (p := p) (q := updated p t) (cl := cl) (l := l) rfl op args d ih
    | ghost op => exact certStep (cl := cl) (l := l) (TransferOps.ghosts lookup op) (by intro _ _ _ h; cases h) ih
    | mem op => exact certStep (cl := cl) (l := l) (TransferOps.memories idx ok lookup op) (by intro _ _ _ h; cases h) ih
    | effect op => exact certStep (cl := cl) (l := l) (TransferOps.effects op) (by intro _ _ _ h; cases h) ih
  | call _ _ _ _ _ _ _ e => exact certCall idx ok lookup (compile idx ok lookup checked mapping e)
  | threadJoin _ _ _ _ _ e => exact certJoin idx ok lookup (compile idx ok lookup checked mapping e)
  | jp _ _ _ _ b e =>
    refine certJp lookup ?_ (compile idx ok lookup checked mapping b) (compile idx ok lookup checked mapping e)
    rw [mapping]; exact preserve idx ok lookup checked (rules idx ok lookup) b
  | loop _ _ _ _ _ _ e => exact certLoop lookup (compile idx ok lookup checked mapping e)
  | branch c es =>
    refine certBranch (Arms.narrows idx ok lookup c) ?_ (compileArms idx ok lookup checked mapping es)
    rw [mapping]; exact preserveArms idx ok lookup checked (rules idx ok lookup) es
  | jmp j rs cs w =>
    intro x x' y st k cl l _ tr run pre _ win tr'
    obtain ⟨_,get,done⟩ := option_bind_some run
    change CtxRel p m.ρ st k (mark l rs) x x' at pre
    exact Correspondence.jmp get ((atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 win.bound).complete done)
  | contLoop rs cs w =>
    intro x x' y st k cl l _ tr run pre _ win tr'
    obtain ⟨_,_,done⟩ := option_bind_some run
    change CtxRel p m.ρ st k (mark l rs) x x' at pre
    exact Correspondence.cont ((atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 win.bound).complete done)
  | ret rs cs w =>
    intro x x' y st k cl l _ tr run pre _ win tr'
    obtain ⟨_,transfer,_⟩ := option_bind_some run
    obtain ⟨_,gd,_⟩ := option_bind_some transfer
    change CtxRel p m.ρ st k (mark l rs) x x' at pre
    exact Correspondence.ret ((atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 win.bound).args
      (Bool.and_eq_true_iff.mp (passed gd)).2)
  | tailCall target rs cs σ w =>
    intro x x' y st k cl l _ tr run pre _ win tr'
    rw [verifyExpr] at run
    unfold Verify.tail at run
    split at run <;> try contradiction
    obtain ⟨_,res,run⟩ := option_bind_some run
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,args,_⟩ := option_bind_some run
    change CtxRel p m.ρ st k (mark (mark l rs) (targetReads target)) x x' at pre
    exact Correspondence.tail ((atReads pre tr.agrees tr'.agrees (mark_spec _ _).1 win.bound).target res)
      ((atReads pre.unmark tr.agrees tr'.agrees (mark_spec _ _).1 win.bound).inputs args)
  | exit r c =>
    intro x x' y st k cl l _ _ run pre _ win _
    obtain ⟨_,gd,_⟩ := option_bind_some run
    change CtxRel p m.ρ st k (l.put r ()) x x' at pre
    apply Correspondence.exit
    intro i mem
    cases mem with
    | head =>
      have get := pre.valAt (Table.get_put_same ..) (of_decide_eq_true (passed gd))
      exact Nat.lt_of_lt_of_le (typedBound get) (pre.vs.symm ▸ win.bound)
    | tail _ h => cases h
  | trap => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact Correspondence.trap

theorem compileArms {g} (idx : index prog = some p) (ok : verifyProg prog = .ok ())
    (lookup : Program.Lookup p t) (checked : checkFunc p f = some g)
    (mapping : m.ρ = effective p.wordWidth f) (es : List Expr) : ∀ e ∈ es, Compile p (updated p t) f m e := by
  cases es with
  | nil => exact fun _ h => nomatch h
  | cons e es =>
    intro a h
    cases h with
    | head => exact compile idx ok lookup checked mapping e
    | tail _ mem => exact compileArms idx ok lookup checked mapping es a mem
end

variable {types types' : ProgTypes}

structure Entry (ww : WordWidth) (types types' : ProgTypes) (f : Func) (m : Profile) : Prop where
  src : types.get f.id = some m.src
  dst : types'.get f.id = some m.dst
  params : (Program.opt ww f).paramVals = f.paramVals
  fixed : (f.paramVals.map Prod.fst).map m.ρ.vMap = f.paramVals.map Prod.fst
  code : Code ww m .nil .nil f.body (Program.opt ww f).body

structure Module (p : Prog) (types types' : ProgTypes) : Prop where
  ok : verifyProg p = .ok ()
  col : collectProgTypes p = some types
  col' : collectProgTypes (localOptProg p) = some types'
  entries : ∀ i f, p.lookupFunc? i = some f →
    (localOptProg p).lookupFunc? i = some (Program.opt p.wordWidth f) ∧ ∃ m, Entry p.wordWidth types types' f m

theorem entryUnique (a : ConcInit.EntryCtx p f x) (b : ConcInit.EntryCtx p f y) : x = y := by
  obtain ⟨_,_,u,v,w⟩ := a
  obtain ⟨_,_,u',v',w'⟩ := b
  cases u.symm.trans u'
  cases v.symm.trans v'
  exact Option.some.inj (w.symm.trans w')

theorem moduleOf (ok : verifyProg prog = .ok ()) (col : collectProgTypes prog = some types)
    (col' : collectProgTypes (localOptProg prog) = some types') : Module prog types types' := by
  obtain ⟨env,g,idx,_,_,_,run⟩ := checked_program ok
  have inv := index_sound idx
  have eq := inv.prog
  have width : env.wordWidth = prog.wordWidth := congrArg Prog.wordWidth eq
  obtain ⟨t,idx',look⟩ := Program.indexOpt idx
  rw [← Program.optMap prog ok] at idx'
  rw [← eq] at run
  have lookup : Program.Lookup env t := Program.fromLookup idx (by
    intro f m
    obtain ⟨_,h⟩ := member run m
    exact Program.same h) look
  refine ⟨ok,col,col',?_⟩
  intro i f get
  have src : env.functions.get i = some f := (index_functions idx _).trans get
  refine ⟨(index_functions idx' _).symm.trans ((look i).trans (by rw [src,width]; rfl)),?_⟩
  obtain ⟨u,mem,hit⟩ := mem_map_elim ((Table.make_get_mem inv.funcs _ _).mp src)
  have same : u = f := congrArg Prod.snd hit
  subst u
  obtain ⟨_,h⟩ := member run (by rw [eq]; exact mem : f ∈ env.funcs)
  obtain ⟨ft,x,ty,ctx,_,tr,_,body⟩ := verifyProg_entry_agrees ok col idx mem
  have opt : Program.opt prog.wordWidth f ∈ (localOptProg prog).funcs := by
    rw [Program.optMap prog ok]
    exact mem_map_of_mem (Program.opt prog.wordWidth) mem
  obtain ⟨ft',x',ty',ctx',_,tr',_⟩ := verifyProg_entry_agrees (localOptProg_verify ok) col' idx' opt
  let m : Profile := ⟨effective env.wordWidth f,(allDefs (localPass env.wordWidth f)).vs.length,ft,ft'⟩
  rw [Program.optId] at ty'
  rw [← width] at tr' ctx' ⊢
  refine ⟨m,ty,ty',(Program.optParams h).1,?_,?_⟩
  · have eq := congrArg (List.map Prod.fst) (effectiveParams h).1
    rw [List.map_map]; exact (by rw [Renaming.vals,List.map_map] at eq; exact eq)
  obtain ⟨z,init,rel⟩ := entry (fs := env.funcs.map (Program.opt env.wordWidth)) h lookup ctx
    (localExpr env.wordWidth .nil .nil .nil f.body).2
  cases entryUnique ctx' init
  have w := (window h).split (Sub.refl (params f)) (localSub env.wordWidth .nil .nil .nil f.body)
  obtain ⟨_,joins,_,_,_,_,sub,_⟩ := ConcInit.entry_context ctx
  rw [effectiveBody] at tr' ⊢
  rw [← joins]
  exact compile (m := m) idx ok lookup h rfl f.body (cl := .nil) (l := .nil) sub tr body rel
    (effectiveSpan h).split.2 w.2 tr'

end LambekSpec.Passes.Simulation

namespace LambekSpec.Passes
variable {ww : WordWidth}

/-- Each phase supplies its own dense numbering. -/
def optProg (p : Prog) : Prog :=
  match verifyProg p with
  | .error _ => p
  | .ok _ => memOptProg (localOptProg p)

theorem optProg_eq {p : Prog} (h : verifyProg p = .ok ()) :
    optProg p = memOptProg (localOptProg p) := by
  unfold optProg
  rw [h]

theorem optProg_verify {p : Prog} (h : verifyProg p = .ok ()) : verifyProg (optProg p) = .ok () := by
  rw [optProg_eq h]
  exact memOptProg_verify (localOptProg_verify h)

end LambekSpec.Passes
