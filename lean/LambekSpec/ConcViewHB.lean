import LambekSpec.ConcDRF
import LambekSpec.GhostStep

/-! Byte clocks and happens-before in the concurrent machine.

For a fixed byte written by an ordinary store, each view carries a proof
obligation at the store's timestamp. A join of views inherits the obligation
from one operand. A fresh stamp can cross an old threshold only on the bytes
it covers, where `StepDominates` supplies the path. On those bytes the old
maximum also puts every prior view strictly below the new store's timestamp.

The step proof also tracks block lifetime. Its lifetime projection needs no
typing evidence and works on arbitrary machine states with externs disabled. -/
namespace LambekSpec
open Conc

-- ConcDRF puts the frontier predicates in the enclosing namespace.
abbrev Conc.AheadOf := LambekSpec.AheadOf
abbrev Conc.ReleasedBy := LambekSpec.ReleasedBy
abbrev Conc.StampAhead := LambekSpec.StampAhead
abbrev Conc.SCAhead := LambekSpec.SCAhead
abbrev ConcFrame.deps (f : ConcFrame) := f.savedDeps

def traced (s : ConcState) (ev : ConcEvent) : TraceEvent :=
  ⟨ev,match ev.action with
    | .ordLoad .. => ((s.threads.find? ev.tid).bind fun t =>
        (readAddress t.expr).map t.deps.get).getD .empty
    | _ => .empty⟩

def ActionCoversByte (a : ConcAction) (l b : Nat) : Prop :=
  match a with
  | .ordStore k o n _ | .promoteAtomic k o n .. | .atomicLoad k o n ..
  | .atomicStore k o n .. | .atomicRmw k o n .. | .atomicCas k o n .. =>
    k = l ∧ o ≤ b ∧ b < o + n
  | _ => False

def StepDominates (es : List TraceEvent) (c : SchedChoice) (ev : ConcEvent) : Prop :=
  ∀ (i : Nat) (x : TraceEvent) l o n ts b, es[i]? = some x →
    x.action = .ordStore l o n ts → o ≤ b → b < o + n →
    ActionCoversByte ev.action l b → Conc.AheadOf es c.tid i

structure ViewMaxBound (s : ConcState) : Prop where
  threads : ∀ k t, s.threads.find? k = some t →
    t.curView.le s.heap.maxView ∧ t.acqView.le s.heap.maxView ∧ t.relView.le s.heap.maxView ∧
    (∀ r, (t.deps.get r).le s.heap.maxView) ∧
    (∀ f ∈ t.callStack, ∀ r, (f.deps.get r).le s.heap.maxView)
  messages : ∀ m ∈ s.heap.msgs, m.relView.le s.heap.maxView ∧
    ∀ l b, m.covers l b = true → m.ts ≤ s.heap.maxView.get (l,b)
  sc : s.heap.scFenceView.le s.heap.maxView

/-- Causal witnesses for all ordinary stores in the prefix. The last three
fields close the invariant under return and ordinary load. Neither provenance
table is populated by the non-extern machine, and stores can erase origins. -/
structure ViewHBInv (es : List TraceEvent) (s : ConcState) : Prop where
  ordered : ViewHeap.MsgsOrdered s.heap.msgs
  history : SpawnHistory es s
  tids : ∀ tid t, s.threads.find? tid = some t → t.tid = tid
  maxBound : ViewMaxBound s
  written : ∀ (i : Nat) (x : TraceEvent) l o n ts b, es[i]? = some x →
    x.action = .ordStore l o n ts → o ≤ b → b < o+n →
    0 < ts ∧ (∃ m ∈ s.heap.msgs, m.covers l b = true ∧ ts ≤ m.ts) ∧
    (∀ tid t, s.threads.find? tid = some t →
      (ts ≤ t.curView.get (l,b) → Conc.AheadOf es tid i) ∧
      (ts ≤ t.acqView.get (l,b) → Pending es tid i) ∧
      (∀ r, ts ≤ (t.deps.get r).get (l,b) → Pending es tid i) ∧
      (∀ f ∈ t.callStack, ∀ r, ts ≤ (f.deps.get r).get (l,b) → Pending es tid i) ∧
      (ts ≤ t.relView.get (l,b) → Conc.ReleasedBy es tid i) ∧
      (ts ≤ t.storeView.get (l,b) → WrittenBy es tid i)) ∧
    (∀ m ∈ s.heap.msgs, m.isAtomic = true → ts ≤ m.relView.get (l,b) →
      Conc.StampAhead es ⟨m.loc,m.off,m.bytes.length,m.ts⟩ i) ∧
    (ts ≤ s.heap.scFenceView.get (l,b) → Conc.SCAhead es i)
  saved : ∀ k t, s.threads.find? k = some t → ∀ f ∈ t.callStack, f.savedAcq.le t.acqView
  slices : ∀ k, s.heap.sliceInit.find? k = none
  origins : ∀ ww l o j, s.heap.fieldOrigins.lookupSlot ww l o j = none

namespace ClockProof

private structure Store (es : List TraceEvent) (i l b ts : Nat) : Prop where
  event : ∃ x : TraceEvent, ∃ o n, es[i]? = some x ∧ x.action = .ordStore l o n ts ∧
    o ≤ b ∧ b < o+n

private abbrev Label := Nat → Prop
private def reach (es : List TraceEvent) (e : TraceEvent) : Label :=
  fun i => Reaches (es ++ [e]) i es.length

private def stamp (m : MemMsg) : AtomicStamp := ⟨m.loc,m.off,m.bytes.length,m.ts⟩
private def pub (es : List TraceEvent) (m : MemMsg) : Label :=
  fun i => m.isAtomic = true → StampAhead es (stamp m) i

/-- A proof per visible byte. The label specifies the kind of path required
at this particular destination of the clock. -/
private structure Clock (es : List TraceEvent) (M : View) (P : Label) (v : View) : Prop where
  bound : v.le M
  seen : ∀ {i l b ts}, Store es i l b ts → ts ≤ v.get (l,b) → P i

private structure Snapshot where
  id : Nat
  cur : View
  acq : View
  rel : View
  store : View
  stack : List ConcFrame

private def snap (t : ThreadState) : Snapshot :=
  ⟨t.tid,t.curView,t.acqView,t.relView,t.storeView,t.callStack⟩

private structure Local (es : List TraceEvent) (M : View) (k : Nat) (P Q : Label)
    (u : Snapshot) : Prop where
  id : u.id = k
  cur : Clock es M P u.cur
  acq : Clock es M (Pending es k) u.acq
  rel : Clock es M Q u.rel
  store : Clock es M (WrittenBy es k) u.store
  saved : ∀ f ∈ u.stack, f.savedAcq.le u.acq

private abbrev Thread (es : List TraceEvent) (M : View) (k : Nat) :=
  Local es M k (AheadOf es k) (ReleasedBy es k)

private structure Heap (es : List TraceEvent) (h : ViewHeap) : Prop where
  ordered : ViewHeap.MsgsOrdered h.msgs
  slices : ∀ k, h.sliceInit.find? k = none
  origins : ∀ ww l o j, h.fieldOrigins.lookupSlot ww l o j = none
  writes : ∀ {i l b ts}, Store es i l b ts →
    0 < ts ∧ ∃ m ∈ h.msgs, m.covers l b = true ∧ ts ≤ m.ts
  msgs : ∀ m ∈ h.msgs, Clock es h.maxView (pub es m) m.relView
  sc : Clock es h.maxView (SCAhead es) h.scFenceView

private def Table (es : List TraceEvent) (M : View) (ts : SortedMap Nat ThreadState) :=
  ∀ k t, ts.find? k = some t → Thread es M k (snap t)

variable {es : List TraceEvent} {s q : ConcState} {c : SchedChoice} {e : TraceEvent}
  {t u : ThreadState} {k i l b ts : Nat} {h g : ViewHeap} {m : MemMsg}
  {M N v w : View} {P Q R : Label} {z : Snapshot}

private theorem Clock.down (a : Clock es M P v) (le : w.le v) : Clock es M P w :=
  ⟨View.trans le a.bound, fun st hi => a.seen st (Nat.le_trans hi (le _))⟩

private theorem Clock.join (a : Clock es M P v) (d : Clock es M P w) :
    Clock es M P (v.join w) := by
  refine ⟨View.lub a.bound d.bound, ?_⟩
  intro i l b ts st hi
  rw [View.get_join] at hi
  cases Nat.le_total (v.get (l,b)) (w.get (l,b)) with
  | inl le => rw [Nat.max_eq_right le] at hi; exact d.seen st hi
  | inr le => rw [Nat.max_eq_left le] at hi; exact a.seen st hi

private theorem Clock.map (a : Clock es M P v) (f : ∀ i, P i → Q i) : Clock es M Q v :=
  ⟨a.bound, fun st hi => f _ (a.seen st hi)⟩

private theorem Clock.grow (a : Clock es M P v) (le : M.le N) : Clock es N P v :=
  ⟨View.trans a.bound le,a.seen⟩

private theorem Local.acquire (a : Local es M k P Q (snap t)) (d : Clock es M (Pending es k) v) :
    Local es M k P Q (snap (t.acquire v)) :=
  ⟨a.id,a.cur,a.acq.join d,a.rel,a.store,fun f mem => View.trans (a.saved f mem) (View.left _ _)⟩

private theorem Local.dep (a : Local es M k P Q (snap t)) (r : Nat) :
    Clock es M (Pending es k) (t.deps.get r) := a.acq.down (t.deps.get_le r)

private theorem Local.grow (a : Local es M k P Q z) (le : M.le N) : Local es N k P Q z :=
  ⟨a.id,a.cur.grow le,a.acq.grow le,a.rel.grow le,a.store.grow le,a.saved⟩

private theorem heap (a : ViewHBInv es s) : Heap es s.heap := by
  refine ⟨a.ordered,a.slices,a.origins,?_,?_,⟨a.maxBound.sc,?_⟩⟩
  · rintro i l b ts ⟨x,o,n,get,act,lo,hi⟩
    have d := a.written i x l o n ts b get act lo hi
    exact ⟨d.1,d.2.1⟩
  · intro m mem
    refine ⟨(a.maxBound.messages m mem).1,?_⟩
    rintro i l b ts ⟨x,o,n,get,act,lo,hi⟩ le atom
    exact (a.written i x l o n ts b get act lo hi).2.2.2.1 m mem atom le
  rintro i l b ts ⟨x,o,n,get,act,lo,hi⟩ le
  exact (a.written i x l o n ts b get act lo hi).2.2.2.2 le

private theorem table (a : ViewHBInv es s) : Table es s.heap.maxView s.threads := by
  intro k t hit
  obtain ⟨cur,acq,rel,_⟩ := a.maxBound.threads k t hit
  refine ⟨a.tids k t hit,⟨cur,?_⟩,⟨acq,?_⟩,⟨rel,?_⟩,⟨View.trans t.storeBound cur,?_⟩,a.saved k t hit⟩
  all_goals
    rintro i l b ts ⟨x,o,n,get,act,lo,hi⟩ le
    have d := (a.written i x l o n ts b get act lo hi).2.2.1 k t hit
    first | exact d.1 le | exact d.2.1 le | exact d.2.2.2.2.1 le | exact d.2.2.2.2.2 le

private theorem assemble (a : Heap es s.heap) (d : Table es s.heap.maxView s.threads)
    (hist : SpawnHistory es s) : ViewHBInv es s := by
  refine ⟨a.ordered,hist,fun k t hit => (d k t hit).id,⟨?_,?_,a.sc.bound⟩,?_,
    fun k t hit => (d k t hit).saved,a.slices,a.origins⟩
  · intro k t hit
    have ok := d k t hit
    exact ⟨ok.cur.bound,ok.acq.bound,ok.rel.bound,fun r => (ok.dep r).bound,
      fun f mem r => View.trans (f.deps.get_le r) (View.trans (ok.saved f mem) ok.acq.bound)⟩
  · exact fun m mem => ⟨(a.msgs m mem).bound,fun _ _ cov => historyView_get_ge_of_mem mem cov⟩
  intro i x l o n ts b get act lo hi
  have st : Store es i l b ts := ⟨x,o,n,get,act,lo,hi⟩
  obtain ⟨pos,mem⟩ := a.writes st
  refine ⟨pos,mem,?_,fun m hm atom le => (a.msgs m hm).seen st le atom,a.sc.seen st⟩
  intro k t hit
  have ok := d k t hit
  exact ⟨ok.cur.seen st,ok.acq.seen st,fun r => (ok.dep r).seen st,
    fun f hf r => (ok.acq.down (View.trans (f.deps.get_le r) (ok.saved f hf))).seen st,
    ok.rel.seen st,ok.store.seen st⟩

private def New (e : TraceEvent) (l b ts : Nat) :=
  ∃ o n, e.action = .ordStore l o n ts ∧ o ≤ b ∧ b < o+n

private def Quiet (a : ConcAction) := ∀ l o n ts, a ≠ .ordStore l o n ts

private theorem Store.split (st : Store (es ++ [e]) i l b ts) :
    Store es i l b ts ∨ (i = es.length ∧ New e l b ts) := by
  obtain ⟨x,o,n,get,act,lo,hi⟩ := st.event
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.length_append,List.length_cons,List.length_nil] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
  · rw [List.getElem?_append_left before] at get
    exact .inl ⟨x,o,n,get,act,lo,hi⟩
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at get
  cases get
  exact .inr ⟨rfl,o,n,act,lo,hi⟩

private structure Lift (e : TraceEvent) (M N : View) : Prop where
  inc : M.le N
  fresh : ∀ {l b ts}, New e l b ts → M.get (l,b) < ts

private theorem quiet (no : Quiet e.action) (le : M.le N) : Lift e M N :=
  ⟨le,by rintro _ _ _ ⟨_,_,eq,_⟩; exact False.elim (no _ _ _ _ eq)⟩

private theorem Clock.lift (a : Clock es M P v) (up : Lift e M N)
    (f : ∀ i, P i → Q i) : Clock (es ++ [e]) N Q v := by
  refine ⟨View.trans a.bound up.inc,?_⟩
  intro i l b ts st hi
  rcases st.split with old | ⟨_,new⟩
  · exact f i (a.seen old hi)
  exact False.elim (Nat.not_lt_of_le (Nat.le_trans hi (a.bound _)) (up.fresh new))

private theorem Clock.actor (a : Clock es M (AheadOf es e.tid) v) (up : Lift e M N) :
    Clock (es ++ [e]) N (reach es e) v :=
  a.lift up fun _ h => .inr (h.next rfl)

private theorem Clock.bot (a : Heap es h) : Clock es M P .empty :=
  ⟨View.bot _,fun st le => False.elim (Nat.not_lt_of_le le (a.writes st).1)⟩

private theorem Clock.stamped (a : Heap (es ++ [e]) h) (mem : m ∈ h.msgs)
    (cov : ∀ l b, m.covers l b = true → ActionCoversByte e.action l b)
    (id : e.tid = c.tid) (dom : StepDominates es c e) :
    Clock (es ++ [e]) h.maxView (reach es e) m.stamp := by
  refine ⟨stamp_le_history mem,?_⟩
  intro i l b ts st hi
  rcases st.split with old | ⟨rfl,_⟩
  · obtain ⟨x,o,n,get,act,lo,lt⟩ := old.event
    have le := Nat.lt_of_lt_of_le (a.writes st).1 hi
    apply Or.inr
    apply AheadOf.next _ id
    apply dom i x l o n ts b get act lo lt
    apply cov
    by_cases inside : m.loc = l ∧ m.off ≤ b ∧ b < m.off + m.bytes.length
    · exact MemMsg.covers_iff.mpr inside
    have out : ∀ j, m.off ≤ j → j < m.off + m.bytes.length → (l,b) ≠ (m.loc,j) := by
      intro j left right eq
      cases eq
      exact inside ⟨rfl,left,right⟩
    rw [MemMsg.stamp,View.get_range_out out] at le
    cases le
  exact .inl rfl

private theorem threadLift (d : Thread es M k z) (up : Lift e M N) :
    Thread (es ++ [e]) N k z :=
  ⟨d.id,d.cur.lift up (fun _ x => x.mono_append _),d.acq.lift up (fun _ x => x.mono_append _),
    d.rel.lift up (fun _ x => x.mono_append _),d.store.lift up (fun _ x => x.mono_append _),d.saved⟩

private abbrev Actor (es : List TraceEvent) (e : TraceEvent) (M : View) :=
  Local (es ++ [e]) M e.tid (reach es e) (ReleasedBy es e.tid)

private theorem actor (d : Thread es M e.tid z) (up : Lift e M N) : Actor es e N z :=
  ⟨d.id,d.cur.actor up,d.acq.lift up (fun _ x => x.mono_append _),d.rel.lift up (fun _ x => x),d.store.lift up (fun _ x => x.mono_append _),d.saved⟩

private theorem Actor.advance (a : Actor es e M (snap t))
    (d : Clock (es ++ [e]) M (reach es e) v) : Actor es e M (snap (t.advance v)) :=
  ⟨a.id,a.cur.join d,a.acq.join (d.map fun _ p => .inl (Reaches.po p)),a.rel,a.store,
    fun f mem => View.trans (a.saved f mem) (View.left _ _)⟩

private theorem Actor.wrote (a : Actor es e M (snap t))
    (d : Clock (es ++ [e]) M (reach es e) v) (write : isWrite e.action = true) :
    Actor es e M (snap (t.wrote v)) := by
  have adv := a.advance d
  refine ⟨a.id,adv.cur,adv.acq,a.rel,a.store.join ⟨d.bound,?_⟩,adv.saved⟩
  intro i l b ts st le
  obtain ⟨x,o,n,get,act,_⟩ := st.event
  refine ⟨⟨x,get,by rw [act]; rfl⟩,es.length,e,?_,rfl,write,d.seen st le⟩
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem finishActor (d : Actor es e M z) : Thread (es ++ [e]) M e.tid z :=
  ⟨d.id,d.cur.map (fun _ x => Reaches.po x),d.acq,
    d.rel.map (fun _ x => x.mono_append _),d.store,d.saved⟩

private theorem Heap.lift (a : Heap es h) (no : Quiet e.action) : Heap (es ++ [e]) h := by
  have up := quiet no (View.refl h.maxView)
  refine ⟨a.ordered,a.slices,a.origins,?_,fun m mem => (a.msgs m mem).lift up
    (fun _ x atom => (x atom).mono_append _),a.sc.lift up (fun _ x => x.mono_append _)⟩
  intro i l b ts st
  rcases st.split with old | ⟨_,_,_,eq,_⟩
  · exact a.writes old
  exact False.elim (no _ _ _ _ eq)

private theorem Heap.frame (a : Heap es h) (ms : g.msgs = h.msgs)
    (sl : g.sliceInit = h.sliceInit) (fo : g.fieldOrigins = h.fieldOrigins)
    (sc : g.scFenceView = h.scFenceView) : Heap es g := by
  cases g
  dsimp only at ms sl fo sc
  subst_vars
  exact ⟨a.ordered,a.slices,a.origins,a.writes,a.msgs,a.sc⟩

private theorem Heap.fence (a : Heap es h) (sc : Clock es h.maxView (SCAhead es) v)
    (w : View) : Heap es {h with scFenceView := v, scLoc := w} :=
  ⟨a.ordered,a.slices,a.origins,a.writes,a.msgs,sc⟩

private theorem rangeBound {o n : Nat} (v : View) (l : Nat) (lo : o ≤ b) (hi : b < o+n) :
    v.get (l,b) ≤ v.maxRange l o n := by
  induction n generalizing o with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ n ih =>
    rw [View.maxRange]
    by_cases eq : o = b
    · subst b; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (o := o+1) (Nat.lt_of_le_of_ne lo eq)
      (by rw [Nat.add_right_comm]; exact hi)) (Nat.le_max_right _ _)

private def Fresh (h : ViewHeap) (m : MemMsg) :=
  m.ts = h.maxTsRange m.loc m.off m.bytes.length + 1

private theorem Fresh.lt (f : Fresh h m) (cov : m.covers l b = true) :
    h.maxView.get (l,b) < m.ts := by
  obtain ⟨rfl,lo,hi⟩ := MemMsg.covers_iff.mp cov
  rw [f]
  exact Nat.lt_succ_of_le (rangeBound _ _ lo hi)

private theorem Heap.add (a : Heap es h) (f : Fresh h m) (ms : g.msgs = m :: h.msgs)
    (sl : g.sliceInit = h.sliceInit) (fo : g.fieldOrigins = h.fieldOrigins)
    (sc : g.scFenceView = h.scFenceView)
    (rel : Clock es h.maxView (pub es m) m.relView) : Heap es g := by
  have inc : h.maxView.le g.maxView := by
    unfold ViewHeap.maxView; rw [ms]; exact View.left _ _
  refine ⟨ms.symm ▸ ViewHeap.MsgsOrdered.cons a.ordered (fun _ _ cov => f.lt cov),
    sl.symm ▸ a.slices,fo.symm ▸ a.origins,?_,?_,sc.symm ▸ a.sc.grow inc⟩
  · intro i l b ts st
    obtain ⟨pos,n,mem,cov,le⟩ := a.writes st
    rw [ms]
    exact ⟨pos,n,.tail _ mem,cov,le⟩
  intro n mem
  rw [ms] at mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact rel.grow inc
  exact (a.msgs n old).grow inc

private theorem Heap.store (a : Heap es h) (f : Fresh h m) (ms : g.msgs = m :: h.msgs)
    (sl : g.sliceInit = h.sliceInit) (fo : g.fieldOrigins = h.fieldOrigins.eraseRange m.loc m.off m.bytes.length)
    (sc : g.scFenceView = h.scFenceView) (rel : m.relView = .empty)
    (act : e.action = .ordStore m.loc m.off m.bytes.length m.ts) :
    Heap (es ++ [e]) g ∧ Lift e h.maxView g.maxView := by
  have new {l b ts} (w : New e l b ts) : m.covers l b = true ∧ ts = m.ts := by
    obtain ⟨o,n,eq,lo,hi⟩ := w
    cases act.symm.trans eq
    exact ⟨MemMsg.covers_iff.mpr ⟨rfl,lo,hi⟩,rfl⟩
  have up : Lift e h.maxView g.maxView := by
    constructor
    · unfold ViewHeap.maxView; rw [ms]; exact View.left _ _
    intro l b ts w
    obtain ⟨cov,rfl⟩ := new w
    exact f.lt cov
  refine ⟨⟨ms.symm ▸ ViewHeap.MsgsOrdered.cons a.ordered (fun _ _ cov => f.lt cov),
    sl.symm ▸ a.slices,?_,?_,?_,sc.symm ▸ a.sc.lift up (fun _ x => x.mono_append _)⟩,up⟩
  · intro ww l o j
    rw [fo]
    by_cases eq : l = m.loc ∧ m.off ≤ slotByteOff ww o j ∧ slotByteOff ww o j < m.off + m.bytes.length
    · obtain ⟨rfl,lo,hi⟩ := eq
      exact FieldOriginMap.lookup_eraseRange_in _ _ _ _ _ lo hi
    rw [FieldOriginMap.lookup_eraseRange_out]
    · exact a.origins _ _ _ _
    intro i hi same
    have p := congrArg Prod.fst same
    have r := congrArg Prod.snd same
    change slotByteOff ww o j = m.off + i at r
    exact eq ⟨p,r.symm ▸ Nat.le_add_right _ _,r.symm ▸ Nat.add_lt_add_left hi _⟩
  · intro i l b ts st
    rw [ms]
    rcases st.split with old | ⟨_,w⟩
    · obtain ⟨pos,n,mem,cov,le⟩ := a.writes old
      exact ⟨pos,n,.tail _ mem,cov,le⟩
    obtain ⟨cov,rfl⟩ := new w
    exact ⟨m.positive,m,.head _,cov,Nat.le_refl _⟩
  intro n mem
  rw [ms] at mem
  rcases List.mem_cons.mp mem with eq | old
  · subst n
    rw [rel]
    exact (Clock.bot (P := pub es m) (M := h.maxView) a).lift up
      (fun _ x atom => (x atom).mono_append _)
  exact (a.msgs n old).lift up (fun _ x atom => (x atom).mono_append _)

/-! Lifetime is independent of the clocks and of program verification. -/
private def Dead (r : RawHeap) (l : Nat) := ∃ a, r.getBlock l = some a ∧ a.alive = false

private def Avoid (a : ConcAction) (l : Nat) :=
  (∀ o n, a ≠ .ordLoad l o n) ∧ (∀ o n ts, a ≠ .ordStore l o n ts) ∧
  ∀ stack, a ≠ .free l stack

private structure Life (r r' : RawHeap) (a : ConcAction) : Prop where
  keep : ∀ l, Dead r l → Dead r' l
  free : ∀ l stack, a = .free l stack → Dead r' l
  avoid : ∀ l, Dead r l → Avoid a l

local macro "distinctActions" : tactic => `(tactic| ((try unfold Quiet); intros; intro bad; cases bad))

private theorem live {r : RawHeap} {a : AllocBlock} (hit : r.getBlock l = some a)
    (yes : a.alive = true) (dead : Dead r k) : l ≠ k := by
  rintro rfl
  obtain ⟨_,get,no⟩ := dead
  rw [hit] at get
  cases get
  exact Bool.noConfusion (no.symm.trans yes)

private theorem freeLife {r r' : RawHeap} (run : r.freeBlock l = some r') (stack) :
    Life r r' (.free l stack) := by
  unfold RawHeap.freeBlock at run
  split at run <;> try contradiction
  rename_i a ha
  split at run <;> try contradiction
  rename_i ok
  cases run
  have loc := RawHeap.loc_of_find ha
  constructor
  · intro j d
    have ne := live ha ok.1 d
    obtain ⟨b,hb,no⟩ := d
    exact ⟨b,(@RawHeap.find_other j {a with alive := false}
      (show a.loc ≠ j from loc.symm ▸ ne) r.blocks).trans hb,no⟩
  · intro j st eq
    cases eq
    exact ⟨_,RawHeap.find_replace ha {a with alive := false} loc,rfl⟩
  intro j d
  exact ⟨by distinctActions,by distinctActions,
    fun _ eq => by cases eq; exact live ha ok.1 d rfl⟩

private theorem writeLife {r r' : RawHeap} {o bs} (run : r.writeBytes l o bs = some r') :
    (∀ k, Dead r k → Dead r' k) ∧ (∀ k, Dead r k → l ≠ k) := by
  unfold RawHeap.writeBytes at run
  split at run <;> try contradiction
  rename_i a ha
  split at run <;> try contradiction
  rename_i ok
  cases run
  refine ⟨?_,fun _ d => live ha ok.1 d⟩
  intro j d
  have ne := live ha ok.1 d
  have loc := RawHeap.loc_of_find ha
  obtain ⟨b,hb,no⟩ := d
  exact ⟨b,(@RawHeap.find_other j {a with bytes := RawHeap.patch a.bytes o bs}
    (show a.loc ≠ j from loc.symm ▸ ne) r.blocks).trans hb,no⟩

private theorem readLife {o n bs} (run : h.readBytesAtView v l o n = some bs) :
    Life h.raw h.raw (.ordLoad l o n) := by
  unfold ViewHeap.readBytesAtView at run
  split at run <;> try contradiction
  rename_i ha
  split at run <;> try contradiction
  rename_i ok
  exact ⟨fun _ d => d,by intros; contradiction,fun _ d =>
    ⟨fun _ _ eq => by cases eq; exact live ha ok.1 d rfl,
     by distinctActions,by distinctActions⟩⟩

private theorem passive {r r' : RawHeap} {a : ConcAction}
    (keep : ∀ l, Dead r l → Dead r' l) (no : ∀ l, Avoid a l) : Life r r' a :=
  ⟨keep,fun l st eq => False.elim ((no l).2.2 st eq),fun l _ => no l⟩

/-- The conditional part of a step needs typing (for pointer freshness).
The lifetime projection applies even if the condition is false. -/
private structure Context where
  es : List TraceEvent
  s : ConcState
  c : SchedChoice
  typed : Prop
  inv : typed → ViewHBInv es s

private def Context.ev (d : Context) (a : ConcAction) : TraceEvent := traced d.s ⟨d.c.tid,a⟩
private def Start (d : Context) (z : Snapshot) :=
  d.typed → Thread d.es d.s.heap.maxView d.c.tid z

private structure End (d : Context) (q : ConcState) (a : ConcAction) (z : Snapshot) : Prop where
  heap : Heap (d.es ++ [d.ev a]) q.heap
  actor : Thread (d.es ++ [d.ev a]) q.heap.maxView d.c.tid z
  peers : Table (d.es ++ [d.ev a]) q.heap.maxView q.threads
  done : ∀ k, ChildDone q k → a ≠ .spawn k ∧ ChildDone d.s k
  self : a ≠ .spawn d.c.tid

private def Result (d : Context) (ch : Change) :=
  Life d.s.heap.raw ch.1.heap.raw ch.2.2 ∧
    (d.typed → StepDominates d.es d.c (d.ev ch.2.2) → End d ch.1 ch.2.2 (snap ch.2.1))

variable {ww : WordWidth}
variable {d : Context} {a : ConcAction}

private theorem normal (inv : ViewHBInv d.es d.s) (hp : Heap (d.es ++ [d.ev a]) q.heap)
    (up : Lift (d.ev a) d.s.heap.maxView q.heap.maxView)
    (act : Thread (d.es ++ [d.ev a]) q.heap.maxView d.c.tid z)
    (same : q.threads = d.s.threads) (ns : ∀ k, a ≠ .spawn k) : End d q a z := by
  refine ⟨hp,act,?_,?_,ns _⟩
  · rw [same]
    exact fun k t hit => threadLift (table inv k t hit) up
  rintro k ⟨t,hit,done⟩
  rw [same] at hit
  exact ⟨ns _,t,hit,done⟩

private theorem simple (start : Start d (snap t)) (life : Life d.s.heap.raw q.heap.raw a)
    (same : q.threads = d.s.threads) (ms : q.heap.msgs = d.s.heap.msgs)
    (sl : q.heap.sliceInit = d.s.heap.sliceInit) (fo : q.heap.fieldOrigins = d.s.heap.fieldOrigins)
    (sc : q.heap.scFenceView = d.s.heap.scFenceView)
    (no : Quiet a) (ns : ∀ k, a ≠ .spawn k) : Result d (q,t,a) := by
  refine ⟨life,?_⟩
  intro ok _
  have up : Lift (d.ev a) d.s.heap.maxView q.heap.maxView := quiet no (by
    unfold ViewHeap.maxView; rw [ms]; exact View.refl _)
  exact normal (d.inv ok) (((heap (d.inv ok)).lift no).frame ms sl fo sc) up
    (threadLift (start ok) up) same ns

private theorem fold {α β : Type} {xs : List α} {f : β → α → β} {y : β}
    {A : β → Prop} (base : A y) (step : ∀ u a, A u → A (f u a)) : A (xs.foldl f y) := by
  induction xs generalizing y with
  | nil => exact base
  | cons _ _ ih => exact ih (step _ _ base)

private theorem bind {ds vs} (run : t.bindVals ds vs = some u) : snap u = snap t := by
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases Option.some.inj eq
  exact fold (A := fun x => snap x = snap t) rfl (by rintro _ ⟨_,_⟩ h; exact h)

private theorem move {ds rs} (run : t.moves ds rs = some u) : snap u = snap t := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases Option.some.inj eq
  rfl

private theorem unpack {ds rs zs} (run : t.unpack rs ds zs = some u) : snap u = snap t := by
  obtain ⟨_,mv,eq⟩ := option_bind_some run
  cases Option.some.inj eq
  exact fold (A := fun x => snap x = snap t) (move mv) (fun _ _ h => h)

private theorem started {f vs} (run : startThread k f vs = some t) :
    snap t = ⟨k,.empty,.empty,.empty,.empty,[]⟩ ∧ t.completed = none := by
  unfold startThread at run
  refine ⟨bind run,?_⟩
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases Option.some.inj eq
  exact fold (A := fun x : ThreadState => x.completed = none) rfl (by rintro _ ⟨_,_⟩ h; exact h)

private def Check {α : Type} (P : α → Prop) (x : Option α) := ∀ y, x = some y → P y

private theorem takeStep {α β : Type} {A : β → Prop} {x : Option α} {f : α → Option β}
    (k : ∀ a, x = some a → Check A (f a)) : Check A (x >>= f) := by
  intro z eq
  obtain ⟨a,hit,eq⟩ := option_bind_some eq
  exact k a hit z eq

private theorem done {α : Type} {A : α → Prop} {x : α} (h : A x) : Check A (some x) :=
  fun _ eq => Option.some.inj eq ▸ h

private theorem fail {α : Type} {A : α → Prop} : Check A none := by intro _ eq; cases eq

private theorem mapped {α β : Type} {x : Option α} {f : α → β} {z : β}
    (h : x.map f = some z) : ∃ y, x = some y ∧ f y = z := by
  cases x with
  | none => cases h
  | some y => exact ⟨y,rfl,Option.some.inj h⟩

local macro "inactive" : tactic =>
  `(tactic| (intro; exact ⟨by distinctActions,by distinctActions,by distinctActions⟩))

private theorem plain (start : Start d (snap t)) (no : ∀ l, Avoid a l)
    (ns : ∀ k, a ≠ .spawn k) : Result d (d.s,t,a) :=
  simple start (passive (fun _ x => x) no) rfl rfl rfl rfl rfl (fun l => (no l).2.1) ns

private theorem load (st : Start d (snap t)) (ft r ds) :
    Check (Result d) (Conc.load ww ft d.s t r ds) := by
  apply takeStep; intro ty _
  cases ty <;> try exact fail
  apply takeStep; rintro ⟨l,o⟩ _
  apply takeStep; intro n _
  apply takeStep; intro _ rd
  apply takeStep; intro _ _
  apply takeStep; intro u bv
  apply done
  refine simple ?_ (readLife rd) rfl rfl rfl rfl rfl (by distinctActions) (by distinctActions)
  intro ok
  have inv := d.inv ok
  have base : Thread d.es d.s.heap.maxView d.c.tid (snap u) := by rw [bind bv]; exact st ok
  apply fold (A := fun x => Thread d.es d.s.heap.maxView d.c.tid (snap x)) base
  rintro y ⟨j,i⟩ prev
  dsimp only
  rw [inv.slices,inv.origins]
  exact Local.acquire (t := y) prev (((st ok).dep r).join (Clock.bot (heap inv)) |>.join
    (Clock.bot (heap inv)))

private theorem store (st : Start d (snap t)) (r delta bs) :
    Check (Result d) (Conc.store d.s t r delta bs) := by
  apply takeStep; rintro ⟨l,base⟩ _
  apply takeStep; rintro ⟨g,m⟩ wr
  unfold ViewHeap.writeOrdinary? at wr
  split at wr <;> try contradiction
  obtain ⟨keep,avoid⟩ := writeLife (ViewHeap.projectRawHeap_writeOrdinary wr)
  apply done
  refine ⟨⟨keep,by intros; contradiction,fun j dead => ⟨by distinctActions,?_,by distinctActions⟩⟩,?_⟩
  · intro o n ts eq
    cases eq
    exact avoid _ dead rfl
  intro ok dom
  have inv := d.inv ok
  let e := d.ev (.ordStore l (base+delta) bs.length m.ts)
  let h := {g with fieldOrigins := g.fieldOrigins.eraseRange l (base+delta) bs.length}
  have facts : Fresh d.s.heap m ∧ h.msgs = m :: d.s.heap.msgs ∧ h.sliceInit = d.s.heap.sliceInit ∧
      h.fieldOrigins = d.s.heap.fieldOrigins.eraseRange m.loc m.off m.bytes.length ∧
      h.scFenceView = d.s.heap.scFenceView ∧ m.relView = .empty ∧
      e.action = .ordStore m.loc m.off m.bytes.length m.ts := by
    obtain ⟨_,_,eq⟩ := mapped wr
    cases eq
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,ms,sl,fo,sc,rel,act⟩ := facts
  obtain ⟨hp,up⟩ := (heap inv).store f ms sl fo sc rel act
  have mem : m ∈ h.msgs := ms.symm ▸ List.mem_cons_self
  have clk := Clock.stamped hp mem (fun j b cov => by rw [act]; exact MemMsg.covers_iff.mp cov)
    (c := d.c) rfl dom
  have a := actor (st ok) up
  exact normal inv hp up (finishActor (a.wrote clk rfl)) rfl (by distinctActions)

private theorem alloc (st : Start d (snap t)) (addr n a len ptr al stack) :
    Check (Result d) (allocate ww d.s t addr n a len ptr al stack) := by
  apply takeStep; rintro ⟨l,g⟩ run
  have keep : ∀ k, Dead d.s.heap.raw k → Dead g.raw k := by
    rintro k ⟨b,get,no⟩
    exact ⟨b,RawHeap.alloc_preserves (ViewHeap.projectRawHeap_allocBlock run) get,no⟩
  obtain ⟨⟨_,_⟩,_,eq⟩ := mapped run
  cases eq
  cases stack <;> exact done (simple st (passive keep (by inactive)) rfl rfl rfl rfl rfl
    (by distinctActions) (by distinctActions))

private theorem free (st : Start d (snap t)) (r stack) :
    Check (Result d) (Conc.free d.s t r stack) := by
  apply takeStep; rintro ⟨l,o⟩ _
  cases o <;> try exact fail
  apply takeStep; intro _ _
  apply takeStep; intro _ _
  apply takeStep; intro g run
  have life := freeLife (ViewHeap.projectRawHeap_freeBlock run)
  obtain ⟨_,_,eq⟩ := mapped run
  cases eq
  split
  · exact done (simple st (life false) rfl rfl rfl rfl rfl (by distinctActions) (by distinctActions))
  split <;> try exact fail
  apply takeStep; intro _ _
  exact done (simple st (life true) rfl rfl rfl rfl rfl (by distinctActions) (by distinctActions))

private theorem memory {p limit} (st : Start d (snap t)) (ft op) :
    Check (Result d) (Conc.memory p ft limit d.c d.s t op) := by
  cases op
  case load | take => exact load st _ _ _
  case popStack | freeCell => exact free st _ _
  case pushStack =>
    unfold Conc.memory
    dsimp only
    split
    · exact done (simple st (passive (fun _ x => x) (by inactive)) rfl rfl rfl rfl rfl
        (by distinctActions) (by distinctActions))
    exact alloc st _ _ _ _ _ _ _
  case store | put =>
    apply takeStep; intro ty _
    cases ty <;> try exact fail
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    exact store st _ _ _
  case putTag =>
    apply takeStep; intro _ _
    dsimp only
    split
    · exact done (plain st (by inactive) (by distinctActions))
    exact store st _ _ _
  case mkPack _ _ _ _ _ tag _ _ _ _ _ =>
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    apply takeStep; intro u mv
    have start : Start d (snap u) := by rw [move mv]; exact st
    cases tag <;> apply done <;> refine plain ?_ (by inactive) (by distinctActions)
    all_goals exact fold (A := fun y => Start d (snap y)) start (fun _ _ h => h)
  case openPack =>
    apply takeStep; intro _ run
    apply done; refine plain ?_ (by inactive) (by distinctActions)
    rw [unpack run]; exact st
  case ptrSplit =>
    apply takeStep; rintro ⟨_,_⟩ _
    apply takeStep; intro u mv
    apply takeStep; intro _ _
    have start : Start d (snap u) := by rw [move mv]; exact st
    exact done (plain start (by inactive) (by distinctActions))
  case ptrJoin | mkClosure =>
    apply takeStep; intro _ mv
    apply done; refine plain ?_ (by inactive) (by distinctActions)
    rw [move mv]; exact st
  case' ptrField | staticPtr =>
    apply takeStep; intro _ _
    apply takeStep; intro _ _
  case' ptrField | staticPtr | splitCut | splitIdxPos | lenJoin =>
    apply takeStep; intro _ _
  case' ptrField | staticPtr | splitCut | splitIdxPos | lenJoin | lenBytes | mkFnPtr =>
    apply takeStep; intro _ _
  all_goals exact done (plain st (by inactive) (by distinctActions))

private theorem promote {l o n pos pid}
    (st : Start d (snap t))
    (run : d.s.heap.promoteAtomic t.tid l o n t.curView pos = some (h,m,pid)) :
    Result d ({d.s with heap := h},t.wrote m.stamp,
      .promoteAtomic l o n pid m.ts) := by
  have data : h.raw = d.s.heap.raw ∧ Fresh d.s.heap m ∧ h.msgs = m :: d.s.heap.msgs ∧
      h.sliceInit = d.s.heap.sliceInit ∧ h.fieldOrigins = d.s.heap.fieldOrigins ∧
      h.scFenceView = d.s.heap.scFenceView ∧ m.relView = t.curView ∧
      m.loc = l ∧ m.off = o ∧ m.bytes.length = n := by
    unfold ViewHeap.promoteAtomic at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    split at run <;> try contradiction
    cases run
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by assumption⟩
  obtain ⟨raw,f,ms,sl,fo,sc,rel,rfl,rfl,rfl⟩ := data
  refine ⟨passive (fun _ x => raw.symm ▸ x) (by inactive),?_⟩
  intro ok dom
  let e := d.ev (.promoteAtomic m.loc m.off m.bytes.length pid m.ts)
  have no : Quiet e.action := by distinctActions
  have inv := d.inv ok
  have pre := (heap inv).lift no
  have act := actor (st ok) (quiet (e := e) no (View.refl _))
  have clk : Clock (d.es ++ [e]) d.s.heap.maxView (pub (d.es ++ [e]) m) m.relView := by
    rw [rel]
    exact act.cur.map fun _ p _ =>
      Reaches.publish (wr := .release) p rfl rfl
  have hp := pre.add f ms sl fo sc clk
  have up : Lift e d.s.heap.maxView h.maxView := quiet no (by
    unfold ViewHeap.maxView; rw [ms]; exact View.left _ _)
  have obj := Clock.stamped hp (m := m) (ms.symm ▸ List.mem_cons_self)
    (fun _ _ cov => MemMsg.covers_iff.mp cov) (c := d.c) rfl dom
  have a := act.grow up.inc
  exact normal inv hp up (finishActor (Actor.wrote a obj rfl)) rfl (by distinctActions)

private theorem ghost (st : Start d (snap t)) (ft op) :
    Check (Result d) (Conc.ghost ww ft d.s t op) := by
  cases op <;> try exact done (plain st (by inactive) (by distinctActions))
  case promoteAtomic =>
    apply takeStep; intro ty _
    cases ty <;> try exact fail
    apply takeStep; rintro ⟨_,_⟩ _
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    split <;> try exact fail
    apply takeStep; rintro ⟨_,_,_⟩ run
    exact done (promote st run)
  case demoteAtomic =>
    apply takeStep; intro ty _
    cases ty <;> try exact fail
    apply takeStep; rintro ⟨_,_⟩ _
    apply takeStep; intro _ run
    obtain ⟨_,_,eq⟩ := mapped run
    cases eq
    exact done (simple st (passive (fun _ x => x) (by inactive)) rfl rfl rfl rfl rfl
      (by distinctActions) (by distinctActions))
  case' deposit => apply takeStep; intro _ _
  all_goals
    apply takeStep; intro _ mv
    apply done; refine plain ?_ (by inactive) (by distinctActions)
    rw [move mv]; exact st

private theorem Table.put {us : SortedMap Nat ThreadState}
    (tab : Table es M us) (ok : Thread es M k (snap u)) : Table es M (us.insert k u) := by
  intro j v hit
  by_cases eq : j = k
  · subst j; rw [SortedMap.find?_insert_same] at hit; cases hit; exact ok
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  exact tab _ _ hit

private theorem childPut {us : SortedMap Nat ThreadState}
    (old : ∀ j t, us.find? j = some t → t.completed ≠ none → ChildDone s j)
    (here : u.completed ≠ none → ChildDone s k) :
    ∀ j t, (us.insert k u).find? j = some t → t.completed ≠ none → ChildDone s j := by
  intro j v hit
  by_cases eq : j = k
  · subst j; rw [SortedMap.find?_insert_same] at hit; cases hit; exact here
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  exact old _ _ hit

private theorem spawn (st : Start d (snap t)) (fresh : d.typed → d.c.tid < d.s.nextTid)
    (p fn rs dst) : Check (Result d) (Conc.spawn p d.s t fn rs dst) := by
  apply takeStep; intro f _
  apply takeStep; intro _ _
  apply takeStep; intro child run
  let e := d.ev (.spawn d.s.nextTid)
  apply done
  refine ⟨passive (fun _ x => x) (by inactive),?_⟩
  intro ok _
  obtain ⟨shape,live⟩ := started run
  have no : Quiet e.action := by distinctActions
  have inv := d.inv ok
  have hp := (heap inv).lift no
  have up := quiet (e := e) no (View.refl d.s.heap.maxView)
  have a := actor (st ok) up
  refine ⟨hp,finishActor a,?_,?_,?_⟩
  · have tab : Table (d.es ++ [e]) d.s.heap.maxView d.s.threads :=
      fun j u hit => threadLift (table inv j u hit) up
    apply tab.put
    have id := congrArg Snapshot.id shape
    have rel := congrArg Snapshot.rel shape
    have stack := congrArg Snapshot.stack shape
    refine ⟨id,a.cur.map (fun _ p => Reaches.spawn p rfl),
      a.cur.map (fun _ p => .inl (Reaches.spawn p rfl)),?_,Clock.bot hp,?_⟩
    · change Clock _ _ _ (snap child).rel
      rw [rel]; exact Clock.bot hp
    intro f mem
    change f ∈ (snap child).stack at mem
    rw [stack] at mem; cases mem
  · rintro j ⟨u,hit,done⟩
    by_cases eq : j = d.s.nextTid
    · subst j
      rw [SortedMap.find?_insert_same] at hit; cases hit
      exact False.elim (done live)
    rw [SortedMap.find?_insert_ne _ _ eq] at hit
    exact ⟨fun h => eq (ConcAction.spawn.inj h).symm,u,hit,done⟩
  exact fun eq => Nat.ne_of_lt (fresh ok) (ConcAction.spawn.inj eq).symm

private theorem matchArm (st : Start d (snap t)) (p ft k i specs) :
    Check (fun a => Result d a.2) (Conc.matchArm p ft d.s t k i specs) := by
  apply takeStep; intro ty hit
  clear hit
  cases ty <;> try exact fail
  rename_i ty owner _ _
  cases ty <;> try exact fail
  apply takeStep; intro _ _
  apply takeStep; intro _ _
  apply takeStep; rintro ⟨_,_⟩ _
  apply takeStep; intro _ rd
  apply takeStep; intro _ _
  apply takeStep; intro _ _
  cases owner <;> cases specs <;> try exact fail
  · apply takeStep; intro _ _
    exact done (simple st (readLife rd) rfl rfl rfl rfl rfl (by distinctActions) (by distinctActions))
  apply takeStep; intro _ _
  apply takeStep; intro _ _
  apply done
  refine simple ?_ (readLife rd) rfl rfl rfl rfl rfl (by distinctActions) (by distinctActions)
  exact fold (A := fun x => Start d (snap x)) st (by rintro _ ⟨⟨_,_⟩,_⟩ h; exact h)

private theorem narrow (st : Start d (snap t)) (fresh : d.typed → d.c.tid < d.s.nextTid)
    (p ft cond) : Check (fun a => Result d a.2) (Conc.narrow p ft d.c d.s t cond) := by
  cases cond
  case brMatch => exact matchArm st _ _ _ _ _
  case brOpenPack =>
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    apply takeStep; intro _ un
    apply done; refine plain ?_ (by inactive) (by distinctActions)
    rw [unpack un]; exact st
  case brSpawn =>
    unfold Conc.narrow
    dsimp only
    split
    · exact done (plain st (by inactive) (by distinctActions))
    apply takeStep; intro ch run
    exact done (spawn st fresh _ _ _ _ ch run)
  case brAllocCell =>
    apply takeStep; intro _ _
    split
    · exact done (plain st (by inactive) (by distinctActions))
    apply takeStep; intro _ _
    split
    · exact done (alloc st _ _ _ _ _ _ _ _ (by assumption))
    exact done (plain st (by inactive) (by distinctActions))
  case brNz =>
    apply takeStep; intro _ _
    apply takeStep; intro ty hit
    clear hit
    cases ty <;> try exact fail
    case' bits b => cases b <;> try exact fail
    all_goals
      first
      | dsimp only; split <;> exact done (plain st (by inactive) (by distinctActions))
      | apply takeStep; intro u mv
        have su : Start d (snap u) := by rw [move mv]; exact st
        dsimp only
        split
        · exact done (plain su (by inactive) (by distinctActions))
        exact done (plain st (by inactive) (by distinctActions))
  case brLt | brLe | brPoolCastPod =>
    iterate 2 (apply takeStep; intro _ _)
    first
    | apply takeStep; intro _ _
      split
      case' isFalse => apply takeStep; intro _ _
      all_goals apply takeStep; intro u mv
    | apply takeStep; intro u mv
    all_goals
      have su : Start d (snap u) := by rw [move mv]; exact st
      dsimp only
      split
      · exact done (plain su (by inactive) (by distinctActions))
      exact done (plain st (by inactive) (by distinctActions))
  case brHasFeat => exact done (plain st (by inactive) (by distinctActions))
  case brSwitch => apply takeStep; intro _ _; exact done (plain st (by inactive) (by distinctActions))
  case' brLtIdx | brAdj =>
    apply takeStep; intro _ _
    apply takeStep; intro _ _
  all_goals
    apply takeStep; intro _ _
    dsimp only
    split <;> exact done (plain st (by inactive) (by distinctActions))

private theorem enter {p h target rs} (run : Conc.enter p h t target rs = some u) :
    snap u = snap t := by
  unfold Conc.enter at run
  cases target <;> dsimp only [Option.bind_eq_bind,Option.bind_some,pure] at run
  case extern => cases run
  case' indirect =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
  case' closure =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
  case' closure =>
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
  all_goals
    obtain ⟨z,entry,eq⟩ := option_bind_some run
    cases Option.some.inj eq
    have id : z.tid = t.tid := congrArg Snapshot.id (started entry).1
    change Snapshot.mk z.tid _ _ _ _ _ = _
    rw [id]; rfl

private theorem call {p : Prog} (st : Start d (snap t)) (ext limit target rs ds next)
    (no : p.hasExtern = false) :
    Check (Result d) (Conc.call p ext limit d.s t target rs ds next) := by
  unfold Conc.call
  dsimp only
  split
  · exact done (simple st (passive (fun _ x => x) (by inactive)) rfl rfl rfl rfl rfl
      (by distinctActions) (by distinctActions))
  split
  · rw [no]; exact fail
  apply takeStep; intro u entry
  apply done; refine plain ?_ (by inactive) (by distinctActions)
  intro ok
  have a : Thread d.es d.s.heap.maxView d.c.tid (snap u) := by rw [enter entry]; exact st ok
  refine ⟨a.id,a.cur,a.acq,a.rel,a.store,?_⟩
  intro f mem
  cases mem with
  | head =>
    have eq := congrArg Snapshot.acq (enter entry)
    change View.le t.acqView (snap u).acq
    rw [eq]; exact View.refl _
  | tail _ rest =>
    have eq := congrArg Snapshot.acq (enter entry)
    change View.le _ (snap u).acq
    rw [eq]
    exact (st ok).saved _ rest

private theorem resume (st : Start d (snap t)) (rs) :
    Check (Result d) (Conc.resume ww d.s t rs) := by
  apply takeStep; intro _ _
  apply takeStep; intro _ _
  split
  · exact done (simple st (passive (fun _ x => x) (by inactive)) rfl rfl rfl rfl rfl
      (by distinctActions) (by distinctActions))
  rename_i f fs eq
  apply takeStep; intro u run
  apply done; refine plain ?_ (by inactive) (by distinctActions)
  intro ok
  have a := st ok
  have prev : snap u = snap t := bind (t := {t with regs := f.regs}) run
  have old : Thread d.es d.s.heap.maxView d.c.tid (snap u) := by rw [prev]; exact a
  have saved : ∀ f ∈ t.callStack, f.savedAcq.le t.acqView := a.saved
  rw [eq] at saved
  exact ⟨old.id,old.cur,a.acq.join (a.acq.down (saved f (.head _))),old.rel,old.store,
    fun j mem => View.trans (saved j (.tail _ mem)) (View.left _ _)⟩

private theorem jump (st : Start d (snap t)) (target rs) :
    Check (Result d) (Conc.jump d.s t target rs) := by
  apply takeStep; intro u mv
  have su : Start d (snap u) := by rw [move mv]; exact st
  exact done (plain su (by inactive) (by distinctActions))

private theorem join (st : Start d (snap t)) {child : ThreadState} {vs ds}
    (get : d.s.threads.find? k = some child) (complete : child.completed = some vs)
    (run : (t.advance child.curView).bindVals ds vs = some u) (next) :
    Result d ({d.s with threads := d.s.threads.insert k {child with joined := true}},
      {u with expr := next},.join k) := by
  refine ⟨passive (fun _ x => x) (by inactive),?_⟩
  intro ok _
  let e := d.ev (.join k)
  have no : Quiet e.action := by distinctActions
  have inv := d.inv ok
  have up := quiet (e := e) no (View.refl d.s.heap.maxView)
  have ch := table inv k child get
  have fin : ChildDone d.s k := ⟨child,get,by rw [complete]; intro eq; cases eq⟩
  have clk : Clock (d.es ++ [e]) d.s.heap.maxView (reach d.es e) child.curView :=
    ch.cur.lift up (fun _ ahead => .inr (ahead.join inv.history fin rfl))
  have tab : Table (d.es ++ [e]) d.s.heap.maxView d.s.threads :=
    fun j y hit => threadLift (table inv j y hit) up
  refine ⟨(heap inv).lift no,?_,tab.put (threadLift ch up),?_,by distinctActions⟩
  · change Thread _ _ _ (snap u)
    rw [bind run]
    exact finishActor ((actor (st ok) up).advance clk)
  rintro j ⟨y,hit,endY⟩
  exact ⟨by distinctActions,childPut (s := d.s) (fun _ z hz done => ⟨z,hz,done⟩)
    (fun _ => fin) j y hit endY⟩

private theorem release {kind} (a : Actor es ⟨⟨k,.fence kind⟩,.empty⟩ M (snap t))
    (rel : releaseFence (.fence kind) = true) :
    Thread (es ++ [⟨⟨k,.fence kind⟩,.empty⟩]) M k (snap {t with relView := t.curView}) :=
  ⟨a.id,(finishActor a).cur,(finishActor a).acq,a.cur.map (fun _ x => Reaches.release x rel),a.store,a.saved⟩

private theorem globalClock (k : Nat) (le : v.le M) :
    Clock (es ++ [⟨⟨k,.fence .globalExpedited⟩,.empty⟩]) M (reach es ⟨⟨k,.fence .globalExpedited⟩,.empty⟩) v := by
  refine ⟨le,?_⟩
  intro i l b ts st _
  rcases st.split with old | ⟨rfl,_⟩
  · obtain ⟨x,_,_,get,_⟩ := old.event
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    exact .inr (Order.globalBarrier lt ((List.getElem?_append_left lt).trans get)
      (by rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl) (.inr rfl))
  exact .inl rfl

private theorem foldMem {α β : Type} {xs : List α} {f : β → α → β} {y : β}
    {A : β → Prop} (base : A y) (step : ∀ u a, a ∈ xs → A u → A (f u a)) : A (xs.foldl f y) := by
  induction xs generalizing y with
  | nil => exact base
  | cons _ _ ih => exact ih (step _ _ (.head _) base) (fun u a mem => step u a (.tail _ mem))

private theorem broadcast (inv : ViewHBInv es s)
    (clk : Clock (es ++ [⟨⟨k,.fence .globalExpedited⟩,.empty⟩]) s.heap.maxView
      (reach es ⟨⟨k,.fence .globalExpedited⟩,.empty⟩) v)
    (xs : List (Nat × ThreadState)) (sub : ∀ x ∈ xs, x ∈ s.threads.entries) :
    let ys := xs.foldl (fun (ts : SortedMap Nat ThreadState) x =>
      ts.insert x.1 (x.2.acquire v)) s.threads
    Table (es ++ [⟨⟨k,.fence .globalExpedited⟩,.empty⟩]) s.heap.maxView ys ∧
    ∀ j t, ys.find? j = some t → t.completed ≠ none → ChildDone s j := by
  let e : TraceEvent := ⟨⟨k,.fence .globalExpedited⟩,.empty⟩
  have up := quiet (e := e) (by distinctActions) (View.refl s.heap.maxView)
  have old : Table (es ++ [e]) s.heap.maxView s.threads :=
    fun j t get => threadLift (table inv j t get) up
  apply foldMem (A := fun ys => Table (es ++ [e]) s.heap.maxView ys ∧
    ∀ j t, ys.find? j = some t → t.completed ≠ none → ChildDone s j)
    ⟨old,fun _ y get live => ⟨y,get,live⟩⟩
  rintro us x mem ⟨tab,child⟩
  have get := (SortedMap.find?_eq_some_iff_mem ..).mpr (sub x mem)
  have peer : Clock (es ++ [e]) s.heap.maxView (AheadOf (es ++ [e]) x.1) v :=
    clk.map (fun _ p => ⟨es.length,e,by
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl,p,.inr (.inr rfl)⟩)
  exact ⟨tab.put ((old _ _ get).acquire (peer.map fun _ p => .inl p)),childPut child (fun done => ⟨_,get,done⟩)⟩

private theorem global (st : Start d (snap t)) :
    Result d ((barrier d.s t .globalExpedited).1,(barrier d.s t .globalExpedited).2,
      .fence .globalExpedited) := by
  refine ⟨passive (fun _ x => x) (by inactive),?_⟩
  intro ok _
  let e := d.ev (.fence .globalExpedited)
  have no : Quiet e.action := by distinctActions
  have inv := d.inv ok
  have a := actor (st ok) (quiet (e := e) no (View.refl _))
  have u := a.advance (globalClock _ a.acq.bound)
  let xs := d.s.threads.entries.filter fun x => x.2.completed.isNone
  have sub : ∀ x ∈ xs, x ∈ d.s.threads.entries := fun _ h => (List.mem_filter.mp h).1
  obtain ⟨tab,prev⟩ := broadcast inv u.cur xs sub
  have bound : (xs.foldl (fun (v : View) x => v.join x.2.curView)
      (t.advance t.acqView).curView).le d.s.heap.maxView := by
    apply foldMem (A := fun v : View => v.le d.s.heap.maxView) u.cur.bound
    intro v x mem le
    have get := (SortedMap.find?_eq_some_iff_mem ..).mpr (sub x mem)
    exact View.lub le (table inv _ _ get).cur.bound
  refine ⟨(heap inv).lift no,release (u.advance (globalClock _ bound)) rfl,tab,?_,by distinctActions⟩
  rintro j ⟨y,get,done⟩
  exact ⟨by distinctActions,prev j y get done⟩

private theorem barrierResult (st : Start d (snap t)) (kind) :
    Result d ((barrier d.s t kind).1,(barrier d.s t kind).2,.fence kind) := by
  cases kind with
  | globalExpedited => exact global st
  | compiler => exact plain st (by inactive) (by distinctActions)
  | mem kind scope =>
    let e := d.ev (.fence (.mem kind scope))
    have no : Quiet e.action := by distinctActions
    have up := quiet (e := e) no (View.refl d.s.heap.maxView)
    refine ⟨?_,?_⟩
    · cases kind <;> exact passive (fun _ x => x) (by inactive)
    intro ok _
    have inv := d.inv ok
    have hp := (heap inv).lift no
    have a := actor (st ok) up
    have u (gain : acquireFence e.action = true) :=
      a.advance ((st ok).acq.lift up (fun _ p => Pending.gain p gain))
    cases kind with
    | acquire => exact normal inv hp up (finishActor (u rfl)) rfl (by distinctActions)
    | storeStore =>
      have old := finishActor a
      exact normal inv hp up ⟨old.id,old.cur,old.acq,
        old.rel.join ((st ok).store.lift up (fun _ p => WrittenBy.release (scope := scope) p rfl)),
        old.store,old.saved⟩ rfl (by distinctActions)
    | release => exact normal inv hp up (release a rfl) rfl (by distinctActions)
    | acqRel => exact normal inv hp up (release (u rfl) rfl) rfl (by distinctActions)
    | seqCst =>
      have sc : isSC e.action = true := rfl
      have ac := (u rfl).advance ((heap inv).sc.lift up (Q := reach d.es e) (fun _ x => .inr (x.next sc)))
      exact normal inv (hp.fence (ac.cur.map fun _ x => Reaches.sc x rfl) _) up
        (release ac rfl) rfl (by distinctActions)

private theorem fence (st : Start d (snap t)) (kind ds vs)
    (run : (barrier d.s t kind).2.bindVals ds vs = some u) :
    Result d ((barrier d.s t kind).1,u,.fence kind) := by
  obtain ⟨life,post⟩ := barrierResult st kind
  refine ⟨life,fun ok dom => ?_⟩
  change End _ _ _ (snap u)
  rw [bind run]
  exact post ok dom

/-! Verifier evidence needed between observation and publication. -/
section
open Verify
variable {env : Env} {x y : Ctx} {r : Nat} {ds : List Nat}

private theorem ptrBound {ty o c sync feat elem}
    (atom : Verify.atom env x ty r o c sync feat = some elem) : r < x.vs.size := by
  obtain ⟨_,addr,_⟩ := option_bind_some atom
  obtain ⟨_,get,_⟩ := option_bind_some addr
  unfold Ctx.val Array.getD at get
  split at get
  · assumption
  contradiction

private theorem freshList {vs : List V} (lt : r < x.vs.size)
    (out : x.bindVs ds vs = some y) : r ∉ ds := by
  have len := (Ctx.bindVs_inv out).1
  obtain ⟨_,guardEq,run⟩ := option_bind_some out
  clear out guardEq
  induction ds generalizing x vs with
  | nil => intro h; cases h
  | cons i ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      rw [List.zip_cons_cons,List.foldlM_cons] at run
      obtain ⟨z,bind,tail⟩ := option_bind_some run
      have ne : r ≠ i := (Ctx.bindV_inv bind).1.symm ▸ Nat.ne_of_lt lt
      intro mem
      rcases List.mem_cons.mp mem with eq | rest
      · exact ne eq
      exact ih (x := z) (by rw [Ctx.bindV_size bind]; exact Nat.lt_succ_of_lt lt)
        (Nat.succ.inj len) tail rest

private theorem freshSlots {n : Nat} {f : Nat → V} (lt : r < x.vs.size)
    (run : (ds.zipIdx n).foldlM (fun (z : Ctx) (i,j) => z.bindV i (f j)) x = some y) :
    r ∉ ds := by
  induction ds generalizing x n with
  | nil => intro h; cases h
  | cons i ds ih =>
    rw [List.zipIdx_cons,List.foldlM_cons] at run
    obtain ⟨z,bind,tail⟩ := option_bind_some run
    have ne : r ≠ i := (Ctx.bindV_inv bind).1.symm ▸ Nat.ne_of_lt lt
    intro mem
    rcases List.mem_cons.mp mem with eq | rest
    · exact ne eq
    exact ih (x := z) (by rw [Ctx.bindV_size bind]; exact Nat.lt_succ_of_lt lt) tail rest

private theorem freshOut {el pk dep} (lt : r < x.vs.size)
    (out : atomOut env x el ds pk dep = some y) : r ∉ ds := by
  cases el with
  | data =>
    obtain ⟨_,_,out⟩ := option_bind_some out
    exact freshList lt out
  | bits => cases pk <;> first | cases out | exact freshList lt out
  | pack k ps reps =>
    cases pk with
    | none => cases out
    | some pv =>
      obtain ⟨_,_,out⟩ := option_bind_some out
      obtain ⟨_,_,out⟩ := option_bind_some out
      obtain ⟨z,fresh,out⟩ := option_bind_some out
      obtain ⟨_,eq,out⟩ := option_bind_some out
      cases eq
      obtain ⟨_,slots,_⟩ := option_bind_some out
      have size := congrArg Ctx.vs (Ctx.fresh_inv fresh).2.2
      change z.vs = x.vs at size
      exact freshSlots (f := fun j => .packSlot k ps pv j dep .own)
        (x := z) (size.symm ▸ lt) slots

private def FreshOp : EffectOp → Prop
  | .atomicCas _ _ _ _ _ ptr _ _ _ dst .. => ptr ∉ dst
  | .atomicRmw _ _ _ _ ptr _ _ dst .. => ptr ∉ dst.toList
  | _ => True

private theorem verifiedFresh {op} (run : effects env x op = some y) : FreshOp op := by
  cases op <;> try exact True.intro
  case atomicCas =>
    obtain ⟨_,atom,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,out,_⟩ := option_bind_some run
    exact freshOut (ptrBound atom) out
  case atomicRmw _ _ _ _ _ _ _ dst _ _ =>
    obtain ⟨_,atom,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    have lt := ptrBound atom
    cases dst with
    | none => intro h; cases h
    | some i =>
      obtain ⟨_,bind,_⟩ := option_bind_some run
      have eq := (Ctx.bindV_inv bind).1
      intro h
      exact Nat.ne_of_lt lt ((List.mem_singleton.mp h).trans eq)

end

private theorem bindPtr {ds vs r} (run : t.bindVals ds vs = some u) (fresh : r ∉ ds) :
    u.ptr r = t.ptr r := by
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases Option.some.inj eq
  have key : ∀ x ∈ ds.zip vs, r ≠ x.1 := by
    intro x mem bad
    exact fresh (bad.symm ▸ (List.of_mem_zip mem).1)
  apply foldMem (A := fun a : ThreadState => a.ptr r = t.ptr r) rfl
  rintro a ⟨j,v⟩ mem prev
  unfold ThreadState.ptr at *
  dsimp only [ThreadState.set]
  rw [SortedMap.find?_insert_ne _ _ (key _ mem)]
  exact prev

private theorem picked {r n ts ord} (run : pick h t r n ts ord = some m) :
    m ∈ h.msgs ∧ m.isAtomic = true ∧ m.bytes.length = n ∧ t.ptr r = some (m.loc,m.off) := by
  obtain ⟨⟨l,o⟩,ptr,run⟩ := option_bind_some run
  obtain ⟨ph,_,run⟩ := option_bind_some run
  have data : m ∈ h.msgs ∧ m.matchesObject l o n ph.phaseId = true := by
    dsimp only at run
    split at run
    · have yes := List.find?_some run
      exact ⟨List.mem_of_find?_eq_some run,
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1⟩
    obtain ⟨_,find,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    unfold ViewHeap.findAtomicMsg at find
    have yes := List.find?_some find
    exact ⟨List.mem_of_find?_eq_some find,(Bool.and_eq_true_iff.mp yes).1⟩
  obtain ⟨atom,matchM⟩ := Bool.and_eq_true_iff.mp data.2
  obtain ⟨rfl,rfl,width,_⟩ := of_decide_eq_true matchM
  exact ⟨data.1,atom,width,ptr⟩

private theorem slotLength {raw : RawHeap} {reps vs bs}
    (run : raw.slotBytes ww reps vs = some bs) : bs.length = reps.length * ww.byteWidth := by
  induction reps generalizing vs bs with
  | nil => cases vs <;> cases run; exact (Nat.zero_mul _).symm
  | cons rep reps ih =>
    cases vs with
    | nil => cases run
    | cons v vs =>
      rw [RawHeap.slotBytes] at run
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,tail,run⟩ := option_bind_some run
      cases Option.some.inj run
      rw [List.length_append,encodeWidth_length,ih tail,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rfl

private theorem atomLength {ft raw r ty vs bs} (run : atomBytes ww ft raw r ty vs = some bs) :
    bs.length = (ty.byteWidth ww) := by
  cases ty with
  | scalar w =>
    dsimp only [atomBytes] at run
    split at run <;> try contradiction
    cases run; exact encodeWidth_length ..
  | pair128 =>
    dsimp only [atomBytes] at run
    split at run <;> try contradiction
    cases run
    rw [List.length_append,encodeWidth_length,encodeWidth_length]
    rfl
  | ptr =>
    obtain ⟨_,slots,write⟩ := option_bind_some run
    obtain ⟨v,_,slots⟩ := option_bind_some slots
    split at slots <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some slots
    cases eq
    exact (slotLength write).trans (Nat.one_mul _)

/-! One event may both observe and publish. Keep the actor's old release
witness until publication, even after advancing its other views. -/
private structure Partial (d : Context) (a : ConcAction) (s : ConcState) (t : ThreadState) : Prop where
  heap : Heap (d.es ++ [d.ev a]) s.heap
  act : Actor d.es (d.ev a) s.heap.maxView (snap t)
  up : Lift (d.ev a) d.s.heap.maxView s.heap.maxView
  same : s.threads = d.s.threads

private theorem beginAtomic (st : Start d (snap t)) (ok : d.typed) (no : Quiet a) :
    Partial d a d.s t :=
  let up := quiet (e := d.ev a) no (View.refl d.s.heap.maxView)
  ⟨(heap (d.inv ok)).lift no, actor (st ok) up,up,rfl⟩

private theorem Partial.finish (f : Partial d a s t) (ok : d.typed) (ns : ∀ k, a ≠ .spawn k) :
    End d s a (snap t) :=
  normal (d.inv ok) f.heap f.up (finishActor f.act) f.same ns

private theorem scReach (sc : isSC e.action = true) (h : SCAhead (es ++ [e]) i) :
    reach es e i := by
  obtain ⟨j,x,get,first,path⟩ := h
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.length_append,List.length_cons,List.length_nil] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
  · have last : (es ++ [e])[es.length]? = some e := by
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    exact .inr (path.thenHB (Order.sc before get last first sc))
  exact path

private theorem observeShape {r ord ds vs}
    (obs : observe s t r ord m ds vs = some (q,u)) :
    q.heap.raw = s.heap.raw ∧ (r ∉ ds → u.ptr r = t.ptr r) := by
  obtain ⟨z,bv,obs⟩ := option_bind_some obs
  cases ord <;> cases obs <;> refine ⟨rfl,fun fresh => ?_⟩
  all_goals
    have ptr := bindPtr bv fresh
    first
    | exact ptr
    | exact fold (A := fun y : ThreadState => y.ptr r = t.ptr r) ptr (fun _ _ h => h)

private theorem observeStep {r ord ds vs} (st : Start d (snap t)) (ok : d.typed)
    (dom : StepDominates d.es d.c (d.ev a)) (no : Quiet a)
    (mem : m ∈ d.s.heap.msgs) (atom : m.isAtomic = true)
    (rd : atomicRead a = some (stamp m,ord))
    (cover : ∀ l b, m.covers l b = true → ActionCoversByte a l b)
    (sc : ord = .seqCst → isSC a = true)
    (obs : observe d.s t r ord m ds vs = some (q,u)) : Partial d a q u := by
  let e := d.ev a
  have start := beginAtomic st ok no
  have obj := Clock.stamped (e := e) start.heap mem cover (c := d.c) rfl dom
  have weak (h : acquires ord = false) :
      Clock (d.es ++ [e]) d.s.heap.maxView (Pending (d.es ++ [e]) e.tid) m.relView :=
    ((heap (d.inv ok)).msgs m mem).lift start.up
      (fun _ x => StampAhead.pending (x atom) rd h)
  have rel (h : acquires ord = true) :
      Clock (d.es ++ [e]) d.s.heap.maxView (reach d.es e) m.relView :=
    ((heap (d.inv ok)).msgs m mem).lift start.up
      (fun _ x => .inr (StampAhead.read (x atom) rd h))
  obtain ⟨z,bv,obs⟩ := option_bind_some obs
  have base : Actor d.es e d.s.heap.maxView (snap z) := by
    rw [bind bv]
    exact start.act.advance obj
  cases ord <;> cases obs
  case seqCst =>
    have yes : isSC e.action = true := sc rfl
    have adv := base.advance ((rel rfl).join (start.heap.sc.map (fun _ x => scReach yes x)))
    exact ⟨start.heap.fence start.heap.sc _,
      adv,start.up,rfl⟩
  all_goals
    first
    | exact ⟨start.heap,base.advance (rel rfl),start.up,rfl⟩
    | refine ⟨start.heap,?_,start.up,rfl⟩
      exact fold (A := fun y => Actor d.es e d.s.heap.maxView (snap y))
        (base.acquire (weak rfl)) (fun _ _ prev => prev.acquire (weak rfl))

private def releaseView (t : ThreadState) (ord : SyncOrder) :=
  match ord with
  | .release | .acqRel | .seqCst => t.curView.join t.relView
  | _ => t.relView

private theorem pubClock {ord} (act : Actor es e M (snap t))
    (wr : atomicWrite e.action = some (stamp m,ord))
    (rel : m.relView = releaseView t ord) :
    Clock (es ++ [e]) M (pub (es ++ [e]) m) m.relView := by
  have prev : Clock (es ++ [e]) M (pub (es ++ [e]) m) t.relView :=
    act.rel.map (fun _ x _ => ReleasedBy.publish x wr)
  have now (yes : releases ord = true) :
      Clock (es ++ [e]) M (pub (es ++ [e]) m) (t.curView.join t.relView) :=
    (act.cur.map (fun _ x _ => Reaches.publish x wr yes)).join prev
  rw [rel]
  cases ord <;> first | exact prev | exact now rfl

private theorem atomicAdd {ord bs pid pos sc}
    (prev : Partial d a s t) (dom : StepDominates d.es d.c (d.ev a))
    (wr : atomicWrite a = some (stamp m,ord))
    (cover : ∀ l b, m.covers l b = true → ActionCoversByte a l b)
    (yes : sc = true → ord = .seqCst)
    (run : s.heap.writeAtomic k l b bs pos pid (releaseView t ord) sc = some (g,m)) :
    Partial d a {s with heap := g} (t.wrote m.stamp) := by
  let e := d.ev a
  let base := {g with scFenceView := s.heap.scFenceView}
  have data : Fresh s.heap m ∧ base.msgs = m :: s.heap.msgs ∧
      base.sliceInit = s.heap.sliceInit ∧ base.fieldOrigins = s.heap.fieldOrigins ∧
      m.relView = releaseView t ord ∧
      g.scFenceView = (if sc then s.heap.scFenceView.join m.stamp else s.heap.scFenceView) := by
    unfold ViewHeap.writeAtomic at run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := mapped run
    cases eq
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,ms,sl,fo,rel,scv⟩ := data
  have hp := prev.heap.add f ms sl fo rfl (pubClock prev.act wr rel)
  have inc : s.heap.maxView.le base.maxView := by
    unfold ViewHeap.maxView; rw [ms]; exact View.left _ _
  have obj := Clock.stamped (e := e) hp (m := m) (ms.symm ▸ List.mem_cons_self)
    cover (c := d.c) rfl dom
  have u := prev.act.grow inc
  have up : Lift e d.s.heap.maxView base.maxView := ⟨View.trans prev.up.inc inc,prev.up.fresh⟩
  refine ⟨?_,Actor.wrote u obj (by
    change isWrite a = true
    cases a <;> first | rfl | cases wr | simp only [isWrite,wr]; rfl),up,prev.same⟩
  have clk : Clock (d.es ++ [e]) base.maxView (SCAhead (d.es ++ [e])) g.scFenceView := by
    rw [scv]
    split
    · rename_i hsc
      exact hp.sc.join (obj.map fun _ x => Reaches.sc x (by
        change scPublish a = true
        cases a <;> first | cases wr; done | simp only [scPublish,wr,yes hsc]; rfl))
    exact hp.sc
  exact hp.fence clk g.scLoc

private theorem publishShape {r ord bs}
    (run : publish s t r ord bs = some (q,u,m)) :
    (∀ k, Dead s.heap.raw k → Dead q.heap.raw k) ∧
    t.ptr r = some (m.loc,m.off) ∧ m.bytes.length = bs.length := by
  obtain ⟨⟨l,o⟩,ptr,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨⟨g,w⟩,write,run⟩ := option_bind_some run
  cases Option.some.inj run
  refine ⟨(writeLife (ViewHeap.projectRawHeap_writeAtomic write)).1,?_⟩
  unfold ViewHeap.writeAtomic at write
  split at write <;> try contradiction
  obtain ⟨_,_,eq⟩ := mapped write
  cases eq
  exact ⟨ptr,rfl⟩

private theorem publishStep {r ord bs}
    (prev : Partial d a s t) (dom : StepDominates d.es d.c (d.ev a))
    (wr : atomicWrite a = some (stamp m,ord))
    (cover : ∀ l b, m.covers l b = true → ActionCoversByte a l b)
    (sc : ord = .seqCst → isSC a = true)
    (run : publish s t r ord bs = some (q,u,m)) : Partial d a q u := by
  obtain ⟨⟨l,o⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨⟨g,w⟩,write,run⟩ := option_bind_some run
  cases Option.some.inj run
  let z := if decide (ord = .seqCst) then t.advance s.heap.scFenceView else t
  have pre : Partial d a s z := by
    unfold z
    split
    · rename_i yes
      exact ⟨prev.heap,prev.act.advance (prev.heap.sc.map
        (fun _ x => scReach (sc (of_decide_eq_true yes)) x)),prev.up,prev.same⟩
    exact prev
  exact atomicAdd pre dom wr cover (fun yes => of_decide_eq_true yes) write

private theorem readResult {r ord ds vs} (st : Start d (snap t))
    (no : ∀ l, Avoid a l) (ns : ∀ k, a ≠ .spawn k)
    (mem : m ∈ d.s.heap.msgs) (atom : m.isAtomic = true)
    (rd : atomicRead a = some (stamp m,ord))
    (cover : ∀ l b, m.covers l b = true → ActionCoversByte a l b)
    (sc : ord = .seqCst → isSC a = true)
    (obs : observe d.s t r ord m ds vs = some (q,u)) : Result d (q,u,a) := by
  have raw := (observeShape obs).1
  refine ⟨passive (fun _ x => raw.symm ▸ x) no,?_⟩
  intro ok dom
  exact (observeStep st ok dom (fun l => (no l).2.1) mem atom rd cover sc obs).finish ok ns

private theorem updateResult {r ord ds vs bs} {w : MemMsg} {s' : ConcState} {y : ThreadState}
    (st : Start d (snap t)) (fresh : d.typed → r ∉ ds)
    (no : ∀ l, Avoid a l) (ns : ∀ k, a ≠ .spawn k)
    (mem : m ∈ d.s.heap.msgs) (atom : m.isAtomic = true) (ptr : t.ptr r = some (m.loc,m.off))
    (len : bs.length = m.bytes.length)
    (rd : atomicRead a = some (stamp m,ord))
    (wr : atomicWrite a = some (⟨m.loc,m.off,m.bytes.length,w.ts⟩,ord))
    (cover : ∀ l b, m.covers l b = true → ActionCoversByte a l b)
    (sc : ord = .seqCst → isSC a = true)
    (obs : observe d.s t r ord m ds vs = some (q,u))
    (pub : publish q u r ord bs = some (s',y,w)) : Result d (s',y,a) := by
  obtain ⟨raw,keep⟩ := observeShape obs
  obtain ⟨frame,addr,width⟩ := publishShape pub
  refine ⟨passive (fun j x => frame j (raw.symm ▸ x)) no,?_⟩
  intro ok dom
  have pre := observeStep st ok dom (fun l => (no l).2.1) mem atom rd cover sc obs
  rw [keep (fresh ok),ptr] at addr
  have eq := Option.some.inj addr
  have l : m.loc = w.loc := congrArg Prod.fst eq
  have o : m.off = w.off := congrArg Prod.snd eq
  have n := width.trans len
  have event : atomicWrite a = some (stamp w,ord) := by
    unfold stamp; rw [← l,← o,n]; exact wr
  have covers : ∀ j b, w.covers j b = true → ActionCoversByte a j b := by
    intro j b cov
    apply cover
    unfold MemMsg.covers at *
    rw [← l,← o,n] at cov
    exact cov
  exact (publishStep pre dom event covers sc pub).finish ok ns

private theorem cas (st : Start d (snap t)) (ft ty weak succ failOrd r exp des ds dst)
    (fresh : d.typed → r ∉ ds) :
    Check (Result d) (Conc.cas ww ft d.c d.s t ty weak succ failOrd r exp des ds dst) := by
  apply takeStep; rintro ⟨l,o⟩ ptr
  apply takeStep; intro m pick
  obtain ⟨mem,atom,width,addr⟩ := picked pick
  rw [addr] at ptr
  cases ptr
  apply takeStep; intro old _
  apply takeStep; intro vs _
  dsimp only
  cases win : decide (old = vs) && !(weak && d.c.spuriousFail)
  · apply takeStep; intro _ _
    apply takeStep; rintro ⟨q,u⟩ obs
    let a := ConcAction.atomicCas m.loc m.off (ty.byteWidth ww) succ failOrd false m.ts 0
    have read : atomicRead a = some (stamp m,failOrd) := by unfold stamp; rw [width]; rfl
    have cov : ∀ j b, m.covers j b = true → ActionCoversByte a j b := by
      intro j b h
      rw [MemMsg.covers_iff,width] at h; exact h
    have res := readResult (a := a) st (by unfold a; inactive) (by unfold a; distinctActions) mem atom read cov
      (by intro eq; unfold a; rw [eq]; rfl) obs
    exact done res
  apply takeStep; intro _ _
  apply takeStep; rintro ⟨q,u⟩ obs
  apply takeStep; intro _ _
  apply takeStep; intro _ _
  apply takeStep; intro bs bytes
  apply takeStep; rintro ⟨s',y,w⟩ pub
  let a := ConcAction.atomicCas m.loc m.off (ty.byteWidth ww) succ failOrd true m.ts w.ts
  have len := (atomLength bytes).trans width.symm
  have read : atomicRead a = some (stamp m,succ) := by unfold stamp; rw [width]; rfl
  have write : atomicWrite a = some (⟨m.loc,m.off,m.bytes.length,w.ts⟩,succ) := by rw [width]; rfl
  have cov : ∀ j b, m.covers j b = true → ActionCoversByte a j b := by
    intro j b h
    rw [MemMsg.covers_iff,width] at h; exact h
  have res := updateResult (a := a) st fresh (by unfold a; inactive) (by unfold a; distinctActions) mem atom addr
    len read write cov (by intro eq; unfold a; rw [eq]; rfl) obs pub
  exact done res

private theorem effect (st : Start d (snap t)) (ft mmio op)
    (fresh : d.typed → FreshOp op) :
    Check (Result d) (Conc.effect ww ft mmio d.c d.s t op) := by
  cases op
  case atomicCas => exact cas st _ _ _ _ _ _ _ _ _ _ fresh
  case atomicLoad ty ord rscope r _ _ _ _ _ ds _ =>
    apply takeStep; intro m pick
    apply takeStep; intro _ _
    apply takeStep; rintro ⟨_,_⟩ obs
    obtain ⟨mem,atom,width,_⟩ := picked pick
    apply done
    refine readResult st (by inactive) (by distinctActions) mem atom ?_ ?_ ?_ obs
    · unfold stamp; rw [width]; rfl
    · intro j b h; rw [MemMsg.covers_iff,width] at h; exact h
    · intro eq; rw [eq]; rfl
  case atomicStore ty ord _ r _ vs _ _ _ _ =>
    apply takeStep; intro _ _
    apply takeStep; intro bs bytes
    apply takeStep; rintro ⟨q,u,m⟩ pub
    obtain ⟨keep,_,width⟩ := publishShape pub
    have len := width.trans (atomLength bytes)
    apply done
    refine ⟨passive keep (by inactive),?_⟩
    intro ok dom
    apply Partial.finish _ ok (by distinctActions)
    refine publishStep (beginAtomic st ok (by distinctActions)) dom ?_ ?_ ?_ pub
    · unfold stamp; rw [len]; rfl
    · intro j b h; rw [MemMsg.covers_iff,len] at h; exact h
    · intro eq; rw [eq]; rfl
  case atomicRmw op w ord _ r _ _ dst _ _ =>
    apply takeStep; intro m pick
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    apply takeStep; rintro ⟨_,_⟩ obs
    apply takeStep; rintro ⟨_,_,_⟩ pub
    obtain ⟨mem,atom,width,addr⟩ := picked pick
    apply done
    refine updateResult (ds := dst.toList) st fresh (by inactive) (by distinctActions)
      mem atom addr ?_ ?_ ?_ ?_ ?_ obs pub
    · rw [encodeWidth_length,width]
    · unfold stamp; rw [width]; rfl
    · rw [width]; rfl
    · intro j b h; rw [MemMsg.covers_iff,width] at h; exact h
    · intro eq; rw [eq]; rfl
  case fence kind _ _ ds =>
    apply takeStep; intro _ _
    apply takeStep; intro _ _
    apply takeStep; intro _ run
    exact done (fence st kind ds _ run)
  case atomicWaitEq =>
    apply takeStep; rintro ⟨_,_⟩ _
    apply takeStep; intro _ _
    exact done (plain st (by inactive) (by distinctActions))
  case cpuRelax => exact done (plain st (by inactive) (by distinctActions))
  case' mmioStore => apply takeStep; intro _ _
  all_goals
    apply takeStep; intro _ _
    exact done (simple st (passive (fun _ x => x) (by inactive)) rfl rfl rfl rfl rfl
      (by distinctActions) (by distinctActions))

variable {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}

private theorem transition (st : Start d (snap t)) (ft) (no : p.hasExtern = false)
    (fresh : d.typed → d.c.tid < d.s.nextTid)
    (checked : d.typed → ∀ op next, t.expr = .step (.effect op) next → FreshOp op) :
    Check (Result d) (Conc.transition p ft mmio ext limit d.s t d.c) := by
  unfold Conc.transition
  cases pc : t.expr
  case step instr next =>
    have start : Start d (snap {t with expr := next}) := st
    cases instr with
    | pure => apply takeStep; intro _ _; exact done (plain st (by inactive) (by distinctActions))
    | ghost => exact ghost start _ _
    | mem => exact memory start _ _
    | effect op => exact effect start _ _ op (fun ok => checked ok _ _ pc)
  case call => exact call st _ _ _ _ _ _ no
  case tailCall =>
    apply takeStep; intro _ _
    apply takeStep; intro _ run
    apply done; refine plain ?_ (by inactive) (by distinctActions)
    rw [enter run]; exact st
  case ret => exact resume st _
  case threadJoin =>
    apply takeStep; intro _ _
    apply takeStep; intro _ get
    apply takeStep; intro _ _
    apply takeStep; intro _ complete
    apply takeStep; intro _ run
    exact done (join st get complete run _)
  case jp => exact done (plain st (by inactive) (by distinctActions))
  case jmp =>
    apply takeStep; intro _ _
    apply jump; exact st
  case loop => apply jump; exact st
  case contLoop =>
    apply takeStep; intro _ _
    exact jump st _ _
  case branch =>
    apply takeStep; rintro ⟨i,q,u,a⟩ run
    apply takeStep; intro _ _
    exact done (narrow st fresh _ _ _ _ run)
  case' exit => apply takeStep; intro _ _
  case exit | trap =>
    exact done (simple st (passive (fun _ x => x) (by inactive)) rfl rfl rfl rfl rfl
      (by distinctActions) (by distinctActions))

private theorem End.commit (post : End d q a (snap u)) (ok : d.typed) :
    ViewHBInv (d.es ++ [d.ev a]) {q with threads := q.threads.insert d.c.tid u} := by
  refine assemble post.heap (post.peers.put post.actor) ((d.inv ok).history.step ?_)
  rintro k ⟨t,get,finished⟩
  by_cases same : k = d.c.tid
  · subst k
    exact ⟨post.self,.inl rfl⟩
  rw [SortedMap.find?_insert_ne _ _ same] at get
  have old := post.done k ⟨t,get,finished⟩
  exact ⟨old.1,.inr old.2⟩

private theorem typedActor (wf : ConcStateWf p types s) (running : s.status = .running)
    (get : s.threads.find? k = some t) (active : t.completed = none) :
    k < s.nextTid ∧ ∀ op next, t.expr = .step (.effect op) next → FreshOp op := by
  obtain ⟨env,g,_,valid⟩ := wf.model running
  have h := valid.threads g.log (packLogExt_refl _) k
  unfold ConcGhost.ThreadAt at h
  rw [get] at h
  generalize g.threads.find? k = opt at h
  cases h with
  | some h =>
    refine ⟨h.2.1,?_⟩
    intro op next pc
    have body := h.2.2.1.body
    unfold ThreadBodyWf at body
    rw [active] at body
    obtain ⟨_,_,⟨_,_,_,_,run⟩,_⟩ := body
    rw [pc,Verify.verifyExpr] at run
    obtain ⟨_,ins,_⟩ := option_bind_some run
    exact verifiedFresh ins

private theorem stepLaw {e : ConcEvent} (es : List TraceEvent) (no : p.hasExtern = false)
    (run : stepConc p types mmio ext limit s c = .ok q e) :
    Life s.heap.raw q.heap.raw e.action ∧
    (ConcStateWf p types s → ViewHBInv es s → StepDominates es c e →
      ViewHBInv (es ++ [traced s e]) q) := by
  unfold stepConc at run
  split at run <;> try contradiction
  rename_i t running get
  split at run <;> try contradiction
  rename_i enabled
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i change
  have active : t.completed = none := by
    cases eq : t.completed with
    | none => rfl
    | some => rw [eq] at enabled; exact False.elim (enabled rfl)
  let d : Context := ⟨es,s,c,ConcStateWf p types s ∧ ViewHBInv es s,fun h => h.2⟩
  have st : Start d (snap t) := fun ok => table (d.inv ok) _ _ get
  have check (ok : d.typed) := typedActor ok.1 running get active
  have res := transition st _ no (fun ok => (check ok).1) (fun ok => (check ok).2) _ change
  cases run
  exact ⟨res.1,fun wf inv dom => (res.2 ⟨wf,inv⟩ dom).commit ⟨wf,inv⟩⟩

private theorem init {args code start} (run : initConcState p args code start = some s) :
    ViewHBInv [] s := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨h,hs,run⟩ := option_bind_some run
  obtain ⟨t,entry,run⟩ := option_bind_some run
  cases run
  obtain ⟨r,_,eq⟩ := mapped hs
  cases eq
  have hp : Heap [] {raw := r} := by
    refine ⟨.nil,fun _ => rfl,fun _ _ _ _ => rfl,?_,(fun _ mem => nomatch mem),⟨View.bot _,?_⟩⟩
    all_goals rintro _ _ _ _ ⟨_,_,_,get,_⟩; cases get
  refine assemble hp (Table.put (by intro _ _ get; cases get) ?_) ?_
  · rw [(started entry).1]
    exact ⟨rfl,Clock.bot hp,Clock.bot hp,Clock.bot hp,Clock.bot hp,fun _ mem => nomatch mem⟩
  intro _ _ _ _ get
  cases get

end ClockProof

section
variable {p : Prog} {types : ProgTypes} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
  {es : List TraceEvent} {s s' : ConcState} {c : SchedChoice} {ev : ConcEvent} {x : TraceEvent}
  {i l o n ts b tid : Nat} {t : ThreadState} {view : View}

theorem ViewHBInv.init {args code start} (run : initConcState p args code start = some s) :
    ViewHBInv [] s := ClockProof.init run

theorem ViewHBInv.step (inv : ViewHBInv es s) (no : p.hasExtern = false)
    (wf : ConcStateWf p types s) (run : stepConc p types mmio ext limit s c = .ok s' ev)
    (dom : StepDominates es c ev) : ViewHBInv (es ++ [traced s ev]) s' :=
  (ClockProof.stepLaw es no run).2 wf inv dom

theorem view_implies_hb (inv : ViewHBInv es s)
    (get : es[i]? = some x) (act : x.action = .ordStore l o n ts) (lo : o ≤ b) (hi : b < o+n)
    (thread : s.threads.find? tid = some t)
    (seen : ts ≤ t.curView.get (l,b)) : Conc.AheadOf es tid i :=
  (ClockProof.table inv tid t thread).cur.seen ⟨x,o,n,get,act,lo,hi⟩ seen

theorem viewHB_of_rangeVisible {o' n' : Nat} (inv : ViewHBInv es s)
    (get : es[i]? = some x) (act : x.action = .ordStore l o n ts) (lo : o ≤ b) (hi : b < o+n)
    (thread : s.threads.find? c.tid = some t) (same : ev.tid = c.tid)
    (load : ev.action = .ordLoad l o' n')
    (visible : RangeVisible s.heap ⟨l,o',o'+n'⟩ view) (left : o' ≤ b) (right : b < o'+n')
    (source : view = t.curView ∨ ∃ r, readAddress t.expr = some r ∧ view = t.effView r) :
    Conc.HB (es ++ [traced s ev]) i es.length := by
  obtain ⟨pos,⟨m,mem,cov,le⟩,threads,_⟩ := inv.written i x l o n ts b get act lo hi
  have seen := Nat.le_trans le (Nat.le_trans (historyView_get_ge_of_mem mem cov)
    (visible.caught b left right))
  have next (p : AheadOf es c.tid i) : HB (es ++ [traced s ev]) i es.length :=
    .inl (p.next same)
  have ok := threads _ _ thread
  rcases source with rfl | ⟨r,addr,rfl⟩
  · exact next (ok.1 seen)
  rw [ThreadState.effView,View.get_join] at seen
  rcases Nat.le_total (t.curView.get (l,b)) ((t.deps.get r).get (l,b)) with le | le
  case inr => rw [Nat.max_eq_left le] at seen; exact next (ok.1 seen)
  rw [Nat.max_eq_right le] at seen
  have dep := seen
  rcases ok.2.2.1 r dep with ahead | via
  · exact next ahead
  refine .inr ⟨es,traced s ev,[],rfl,rfl,?_,x,l,o,n,ts,b,get,act,lo,hi,pos,?_⟩
  · change PendingRead es ev.tid i
    rw [same]
    exact via
  simp only [traced,load,same,thread,Option.bind_some,addr,Option.map_some,Option.getD_some]
  exact dep

def DeadBlocks (es : List TraceEvent) (s : ConcState) : Prop :=
  ∀ (i : Nat) (x : TraceEvent) l stack, es[i]? = some x → x.action = .free l stack →
    ∃ blk, s.heap.raw.getBlock l = some blk ∧ blk.alive = false

theorem DeadBlocks.init (s : ConcState) : DeadBlocks [] s := by
  intro _ _ _ _ get
  cases get

theorem DeadBlocks.step (dead : DeadBlocks es s) (no : p.hasExtern = false)
    (run : stepConc p types mmio ext limit s c = .ok s' ev) : DeadBlocks (es ++ [traced s ev]) s' := by
  have life := (ClockProof.stepLaw es no run).1
  intro i x l stack get act
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.length_append,List.length_cons,List.length_nil] at lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
  · rw [List.getElem?_append_left before] at get
    exact life.keep l (dead i x l stack get act)
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at get
  cases get
  exact life.free l stack act

theorem dead_block_no_access {stack} (dead : DeadBlocks es s) (no : p.hasExtern = false)
    (run : stepConc p types mmio ext limit s c = .ok s' ev)
    (get : es[i]? = some x) (act : x.action = .free l stack) :
    (∀ o n, ev.action ≠ .ordLoad l o n) ∧ (∀ o n ts, ev.action ≠ .ordStore l o n ts) ∧
    ∀ stack', ev.action ≠ .free l stack' :=
  (ClockProof.stepLaw es no run).1.avoid l (dead i x l stack get act)

end
end LambekSpec

