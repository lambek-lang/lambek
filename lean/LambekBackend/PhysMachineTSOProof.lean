import LambekBackend.PhysMachineTSO

namespace LambekBackend
open LambekSpec

theorem commitBuf_append (m : PhysMem) (xs ys : List StoreEntry) :
    commitBuf m (xs ++ ys) = commitBuf (commitBuf m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem readTso_empty (m : PhysMem) (a : PhysAddr) (w : IntWidth) :
    readTso m [] a w = m.read a w := rfl

theorem readTso_own_write (m : PhysMem) (buf : List StoreEntry) (a : PhysAddr)
    (w : IntWidth) (v : UInt64) :
    readTso m (buf ++ [⟨a, encodeLE w v⟩]) a w = some (w.trunc64 v) := by
  rw [readTso, commitBuf_append]
  exact PhysMem.read_writeLE _ _ _ _

theorem flush_preserves_self_read (m : PhysMem) (e : StoreEntry) (buf : List StoreEntry)
    (a : PhysAddr) (w : IntWidth) :
    readTso (e.commit m) buf a w = readTso m (e :: buf) a w := rfl

/-- Equality at a byte is a congruence for every common overlay. -/
private theorem write_congr (x : PhysAddr) (bs : List UInt8) (a : PhysAddr)
    (l r : SharedBytes) (h : PhysMem.getByte l x = PhysMem.getByte r x) :
    PhysMem.getByte (PhysMem.writeBytes l a bs) x =
      PhysMem.getByte (PhysMem.writeBytes r a bs) x := by
  induction bs generalizing l r a with
  | nil => exact h
  | cons b bs ih =>
    apply ih
    by_cases eq : x = a
    · subst x
      rw [PhysMem.getByte_setByte_same, PhysMem.getByte_setByte_same]
    · rw [PhysMem.getByte_setByte_ne _ _ _ _ eq, PhysMem.getByte_setByte_ne _ _ _ _ eq, h]

private theorem overlay_congr (x : PhysAddr) (buf : List StoreEntry) (l r : PhysMem)
    (h : PhysMem.getByte l.sharedBytes x = PhysMem.getByte r.sharedBytes x) :
    PhysMem.getByte (commitBuf l buf).sharedBytes x =
      PhysMem.getByte (commitBuf r buf).sharedBytes x := by
  induction buf generalizing l r with
  | nil => exact h
  | cons e _ ih => exact ih (e.commit l) (e.commit r) (write_congr x e.bytes e.addr _ _ h)

private theorem range_congr (l r : SharedBytes) (a n : Nat)
    (h : ∀ x, a ≤ x → x < a + n → PhysMem.getByte l x = PhysMem.getByte r x) :
    PhysMem.readBytes l a n = PhysMem.readBytes r a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at h
    rw [PhysMem.readBytes, PhysMem.readBytes, h a (Nat.le_refl _) (Nat.le_add_right _ _),
      ih (a+1) (fun x lo hi => h x (Nat.le_of_succ_le lo) hi)]

def StoreEntry.away (e : StoreEntry) (a n : Nat) : Prop :=
  a + n ≤ e.addr ∨ e.addr + e.bytes.length ≤ a

private theorem away_byte {e : StoreEntry} {a n x : Nat} (h : e.away a n)
    (lo : a ≤ x) (hi : x < a + n) (m : PhysMem) :
    PhysMem.getByte (e.commit m).sharedBytes x = PhysMem.getByte m.sharedBytes x :=
  PhysMem.writeBytes_outside _ _ _ _
    (h.imp (Nat.lt_of_lt_of_le hi) (fun le => Nat.le_trans le lo))

theorem readTso_disjoint_write (m : PhysMem) (buf : List StoreEntry) (a : PhysAddr)
    (w : IntWidth) (e : StoreEntry) (h : e.away a w.byteWidth) :
    readTso m (buf ++ [e]) a w = readTso m buf a w := by
  rw [readTso, commitBuf_append, commitBuf, commitBuf, readTso, PhysMem.read, PhysMem.read]
  rw [range_congr _ (commitBuf m buf).sharedBytes a w.byteWidth
    (fun _ lo hi => away_byte h lo hi _)]

/-- The other thread may itself have arbitrary overlapping pending writes. -/
theorem tso_disjoint_step_commutes (m : PhysMem) (other : List StoreEntry)
    (a : PhysAddr) (w : IntWidth) (e : StoreEntry) (h : e.away a w.byteWidth) :
    readTso (e.commit m) other a w = readTso m other a w := by
  unfold readTso PhysMem.read
  rw [range_congr _ (commitBuf m other).sharedBytes a w.byteWidth
    (fun x lo hi => overlay_congr x other _ _ (away_byte h lo hi m))]

theorem tso_flush_all_equiv (m : PhysMem) (own other : List StoreEntry)
    (a : PhysAddr) (w : IntWidth) (h : ∀ e ∈ own, e.away a w.byteWidth) :
    readTso (commitBuf m own) other a w = readTso m other a w := by
  induction own generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at h
    exact (ih _ h.2).trans (tso_disjoint_step_commutes m other a w e h.1)

/-- A non-serializing issue only extends the FIFO. It cannot change any
other core's observation, even if the addresses overlap. -/
theorem tso_issue_buffered {p : PhysProg} {t : TsoThread} {m : PhysMem}
    {tr : List UInt64} {u : TsoUpdate} {i : PhysInstr}
    (fetch : p.fetch t.phys.pc = some i) (nd : i.drains = false)
    (step : issueTso p m tr t = some u) :
    u.mem = m ∧ u.thread.buf = t.buf ++ i.pending (t.observe m tr).phys := by
  unfold issueTso at step
  obtain ⟨j,fj,rest⟩ := option_bind_some step
  have same : i = j := Option.some.inj (fetch.symm.trans fj)
  subst j
  obtain ⟨_,_,rest⟩ := option_bind_some rest
  obtain ⟨_,_,eq⟩ := option_bind_some rest
  cases eq
  simp only [retireTso,nd,Bool.false_eq_true,ite_false,and_self]

/-- At the propagation boundary it suffices to frame the oldest entry.
Younger entries need no separation hypothesis for this step. -/
theorem tso_flush_frame {t : TsoThread} {m : PhysMem} {tr : List UInt64} {u : TsoUpdate}
    (step : flushTso m tr t = some u) (other : TsoThread) (a : PhysAddr) (w : IntWidth)
    (sep : ∀ e, t.buf.head? = some e → e.away a w.byteWidth) :
    readTso u.mem other.buf a w = readTso m other.buf a w ∧
    commitBuf u.mem u.thread.buf = commitBuf m t.buf := by
  unfold flushTso at step
  split at step
  · cases step
  · rename_i e es eq
    cases step
    rw [eq]
    exact ⟨tso_disjoint_step_commutes _ _ _ _ e (sep e (by rw [eq]; rfl)), rfl⟩

private def image (m : PhysMem) := { m with privateSpills := [] }

private def OnSuccess {α : Type} (x : Option α) (P : α → Prop) : Prop :=
  ∀ y, x = some y → P y

private theorem bind_ok {α β : Type} {x : Option α} {f : α → Option β} {P : β → Prop}
    (h : ∀ a, OnSuccess (f a) P) : OnSuccess (x >>= f) P := by
  cases x with
  | none => intro _ eq; cases eq
  | some a => exact h a

private theorem pure_ok {α : Type} {x : α} {P : α → Prop} (h : P x) :
    OnSuccess (pure x) P := by
  intro _ eq
  cases eq
  exact h

private theorem bind_intro {α β : Type} {x : Option α} {f : α → Option β} {P : β → Prop}
    (h : OnSuccess x (fun a => OnSuccess (f a) P)) : OnSuccess (x >>= f) P := by
  intro b eq
  obtain ⟨a, ha, hb⟩ := option_bind_some eq
  exact h a ha b hb

private theorem store_ok {m : PhysMem} {a : PhysAddr} {bs : List UInt8}
    {P : PhysMem → Prop} (h : P (m.writeSharedBytes a bs)) :
    OnSuccess (m.storeBytes a bs) P := by
  unfold PhysMem.storeBytes
  split
  · exact pure_ok h
  · intro _ eq; cases eq

private theorem push_ok {s : PhysState} {v : UInt64} {P : PhysState → Prop}
    (h : P { s.setGpr .rsp (UInt64.ofNat (s.sp - 8)) with
      mem := s.mem.writeSharedBytes (s.sp - 8) (encodeLE .u64 v) }) :
    OnSuccess (s.push v) P := by
  unfold PhysState.push
  apply bind_ok
  intro
  apply bind_intro
  exact store_ok (pure_ok h)

private theorem words_image (m : PhysMem) (ds : List Nat) (ws : List UInt64) :
    image (putWords m ds ws) = image m := by
  induction ds generalizing m ws with
  | nil => cases ws <;> rfl
  | cons d ds ih =>
    cases ws with
    | nil => rfl
    | cons w ws => exact ih (SeedX86.setSlot m d w) ws

private theorem footprint {p : PhysProg} {s : PhysState} {i : PhysInstr}
    (fetch : p.fetch s.pc = some i) (nd : i.drains = false) :
    OnSuccess (stepPhys p s) fun r =>
      image r.result.mem = image (commitBuf s.mem (i.pending s)) := by
  have some_bind {α β : Type} (a : α) (f : α → Option β) :
      (some a >>= f) = f a := rfl
  rw [stepPhys, fetch, some_bind]
  cases i <;> try contradiction
  all_goals try dsimp only
  all_goals try exact pure_ok rfl
  all_goals try (apply bind_ok; intro; exact pure_ok rfl)
  all_goals try (apply bind_ok; intro; apply bind_ok; intro; exact pure_ok rfl)
  case jcc =>
    apply bind_ok
    intro
    apply pure_ok
    split <;> rfl
  case storeMem => apply bind_intro; exact store_ok (pure_ok rfl)
  case atomicStore =>
    apply bind_ok
    intro
    apply bind_intro
    exact store_ok (pure_ok rfl)
  case storeVec =>
    apply bind_intro
    apply bind_ok
    intro
    apply pure_ok
    apply bind_intro
    exact store_ok (pure_ok rfl)
  case pushReg => apply bind_intro; exact push_ok (pure_ok rfl)
  case popReg =>
    apply bind_intro
    apply bind_ok
    intro
    apply bind_ok
    intro
    exact pure_ok (pure_ok rfl)
  case enterFrame =>
    apply bind_intro
    unfold PhysState.enterFrame
    split
    · rename_i high
      apply bind_ok
      intro
      apply bind_intro
      apply push_ok
      apply bind_ok
      intro
      apply pure_ok
      apply pure_ok
      rw [PhysInstr.pending, ite_eq_left high]
      rfl
    · rename_i low
      apply bind_ok
      intro
      apply pure_ok
      apply pure_ok
      rw [PhysInstr.pending, ite_eq_right low]
      rfl
  case leaveFrame =>
    apply bind_intro
    unfold PhysState.leaveFrame
    split
    · apply bind_ok
      intro
      apply bind_ok
      intro
      apply bind_ok
      intro
      exact pure_ok (pure_ok rfl)
    · apply bind_ok
      intro
      exact pure_ok (pure_ok rfl)
  case ret =>
    cases s with
    | mk _ _ _ _ _ _ callers _ =>
      cases callers with
      | nil => exact pure_ok rfl
      | cons =>
        apply bind_ok
        intro
        apply bind_ok
        intro
        apply bind_ok
        intro
        exact pure_ok rfl
  case spillSimd =>
    apply bind_intro
    unfold PhysMem.spillSimd
    apply bind_ok
    intro
    apply bind_ok
    intro v
    cases v
    all_goals first
      | exact pure_ok (pure_ok (words_image _ _ _))
      | apply bind_ok; intro; exact pure_ok (pure_ok (words_image _ _ _))
      | intro _ eq; cases eq
  case' callIndirect => apply bind_ok; intro; apply bind_intro
  case' callDirect => apply bind_intro
  all_goals
    apply bind_ok
    intro
    apply bind_intro
    intro rip eq
    apply bind_ok
    intro
    apply bind_intro
    apply push_ok
    apply pure_ok
    apply pure_ok
    change s.mem.codeAddr (s.pc.1, s.pc.2+1) = some rip at eq
    simp only [PhysInstr.pending, eq]
    rfl

private theorem image_overlay (m : PhysMem) (buf : List StoreEntry) (sp : PrivateSpills) :
    commitBuf { m with privateSpills := sp } buf =
      { image (commitBuf m buf) with privateSpills := sp } := by
  induction buf generalizing m with
  | nil => rfl
  | cons e _ ih => exact ih (e.commit m)

private theorem sc_image {p : PhysProg} {o u : TsoObservation} {i : PhysInstr}
    (fetch : p.fetch o.phys.pc = some i) (nd : i.drains = false)
    (step : stepSC p o = some u) :
    image u.phys.mem = image (commitBuf o.phys.mem (i.pending o.phys)) := by
  cases o with
  | mk s status tr =>
    cases status <;> try contradiction
    change p.fetch s.pc = some i at fetch
    unfold stepSC at step
    dsimp only at step
    rw [fetch] at step
    cases ex : stepPhys p s with
    | none => rw [ex] at step; cases step
    | some r =>
      rw [ex] at step
      cases step
      exact footprint fetch nd r ex

private theorem issue_observe {p : PhysProg} {t : TsoThread} {m : PhysMem}
    {tr : List UInt64} {u : TsoUpdate} (h : issueTso p m tr t = some u) :
    stepSC p (t.observe m tr) = some (u.thread.observe u.mem u.trace) := by
  unfold issueTso at h
  obtain ⟨i,fetch,rest⟩ := option_bind_some h
  obtain ⟨_,_,rest⟩ := option_bind_some rest
  obtain ⟨o,sc,eq⟩ := option_bind_some rest
  cases eq
  rw [sc]
  cases d : i.drains with
  | true =>
    simp only [retireTso, d, ite_true]
    rfl
  | false =>
    have hm := sc_image fetch d sc
    simp only [retireTso, d, Bool.false_eq_true, ite_false]
    unfold TsoThread.observe at hm ⊢
    dsimp only at hm ⊢
    rw [← commitBuf_append] at hm
    rw [image_overlay m _ o.phys.mem.privateSpills]
    have hi := congrArg image (image_overlay m (t.buf ++ i.pending (t.observe m tr).phys)
      t.phys.mem.privateSpills)
    change image o.phys.mem = image (commitBuf {m with privateSpills := t.phys.mem.privateSpills}
      (t.buf ++ i.pending (t.observe m tr).phys)) at hm
    have e : image o.phys.mem = image (commitBuf m (t.buf ++ i.pending (t.observe m tr).phys)) :=
      hm.trans hi
    unfold TsoThread.observe at e
    dsimp only at e
    rw [← e]
    rfl

private theorem map_some {α β : Type} {x : Option α} {f : α → β} {y : β} :
    x.map f = some y ↔ ∃ a, x = some a ∧ f a = y := by
  constructor
  · intro h
    cases x with
    | none => cases h
    | some a => exact ⟨a,rfl,Option.some.inj h⟩
  · rintro ⟨a,rfl,rfl⟩
    rfl

private theorem bind_some_intro {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : ∃ a, x = some a ∧ f a = some y) : (x >>= f) = some y := by
  obtain ⟨a,rfl,eq⟩ := h
  exact eq

private theorem solo_cases {p : PhysProg} {t : TsoThread} {m : PhysMem}
    {tr : List UInt64} {a : TsoAction} {s : TsoState} :
    TsoStep p ⟨m,[t],tr⟩ a s ↔
      (∃ u, issueTso p m tr t = some u ∧ (TsoAction.issue t.tid,
        TsoState.mk u.mem [u.thread] u.trace) = (a,s)) ∨
      (∃ u, flushTso m tr t = some u ∧ (TsoAction.flush t.tid,
        TsoState.mk u.mem [u.thread] u.trace) = (a,s)) := by
  simp only [TsoStep, TsoState.moves, tsoMoves, List.map_nil, List.append_nil,
    List.mem_append, Option.mem_toList, map_some]

/-- Weak bisimulation, forward direction. Each issue corresponds to exactly
one sequential instruction. Propagation corresponds to the identity. -/
theorem tso_solo_collapse {p : PhysProg} {t : TsoThread} {m : PhysMem}
    {tr : List UInt64} {a : TsoAction} {s : TsoState}
    (h : TsoStep p ⟨m,[t],tr⟩ a s) :
    ∃ v, s.threads = [v] ∧
      ((a = .issue t.tid ∧ stepSC p (t.observe m tr) = some (v.observe s.mem s.trace)) ∨
       (a = .flush t.tid ∧ t.observe m tr = v.observe s.mem s.trace)) := by
  rcases solo_cases.mp h with ⟨u, iss, eq⟩ | ⟨u, fl, eq⟩
  · cases eq
    exact ⟨_, rfl, .inl ⟨rfl, issue_observe iss⟩⟩
  · cases eq
    cases t with
    | mk tid phys buf status =>
      cases buf with
      | nil => cases fl
      | cons e es => cases fl; exact ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩

theorem TsoSteps.trans {p : PhysProg} {s t u : TsoState}
    (h : TsoSteps p s t) (k : TsoSteps p t u) : TsoSteps p s u := by
  induction h with
  | refl => exact k
  | cons step _ ih => exact .cons step (ih k)

theorem tso_solo_drain (p : PhysProg) (m : PhysMem) (t : TsoThread) (tr : List UInt64) :
    TsoSteps p ⟨m,[t],tr⟩ ⟨commitBuf m t.buf,[{t with buf := []}],tr⟩ := by
  cases t with
  | mk tid phys buf status =>
    induction buf generalizing m with
    | nil => exact .refl _
    | cons e es ih =>
      refine .cons (a := .flush tid) ?_ (ih (e.commit m))
      exact solo_cases.mpr (.inr ⟨_,rfl,rfl⟩)

/-- Converse simulation. A finite drain always enables the next SC step,
including a locked instruction or a fence. -/
theorem tso_solo_lift {p : PhysProg} {t : TsoThread} {m : PhysMem}
    {tr : List UInt64} {o : TsoObservation} (h : stepSC p (t.observe m tr) = some o) :
    ∃ m' t', TsoSteps p ⟨m,[t],tr⟩ ⟨m',[t'],o.trace⟩ ∧ t'.observe m' o.trace = o := by
  let v := { t with buf := [] }
  let b := commitBuf m t.buf
  have same : t.observe m tr = v.observe b tr := by
    unfold TsoThread.observe
    dsimp only
    rw [image_overlay]
    rfl
  rw [same] at h
  have ready : ∃ i, p.fetch (v.observe b tr).phys.pc = some i := by
    cases f : p.fetch (v.observe b tr).phys.pc with
    | some i => exact ⟨_,rfl⟩
    | none =>
      unfold stepSC at h
      split at h
      · rw [f] at h; cases h
      · cases h
  obtain ⟨i,fetch⟩ := ready
  let u := retireTso b v (v.observe b tr).phys i o
  have issue : issueTso p b tr v = some u := by
    unfold issueTso
    dsimp only
    rw [fetch,h]
    apply bind_some_intro
    refine ⟨i,rfl,bind_some_intro ⟨(),?_,rfl⟩⟩
    cases i.drains <;> rfl
  refine ⟨u.mem,u.thread,(tso_solo_drain p m t tr).trans ?_, ?_⟩
  · exact .cons (a := .issue v.tid) (solo_cases.mpr (.inl ⟨u,issue,rfl⟩)) (.refl _)
  · exact Option.some.inj ((issue_observe issue).symm.trans h)

inductive TsoSCSteps (p : PhysProg) : TsoObservation → TsoObservation → Prop where
  | refl (o) : TsoSCSteps p o o
  | cons {o u v} : stepSC p o = some u → TsoSCSteps p u v → TsoSCSteps p o v

theorem tso_solo_trace_eq {p : PhysProg} {s u : TsoState} {t : TsoThread}
    (steps : TsoSteps p s u) (solo : s.threads = [t]) :
    ∃ o, TsoSCSteps p (t.observe s.mem s.trace) o ∧ o.trace = u.trace ∧
      ∃ v, u.threads = [v] ∧ o = v.observe u.mem u.trace := by
  induction steps generalizing t with
  | refl => exact ⟨_, .refl _, rfl, _, solo, rfl⟩
  | @cons s a v u step _ ih =>
    cases s with
    | mk m ts tr =>
      cases solo
      obtain ⟨t',one,h⟩ := tso_solo_collapse step
      obtain ⟨o,sc,rest⟩ := ih one
      refine ⟨o,?_,rest⟩
      rcases h with ⟨_,inst⟩ | ⟨_,silent⟩
      · exact .cons inst sc
      · rw [silent]; exact sc

/-- The trace sets agree in both directions, including finite prefixes
ending with pending stores. -/
theorem tso_solo_traces {p : PhysProg} (m : PhysMem) (t : TsoThread)
    (tr out : List UInt64) :
    (∃ u, TsoSteps p ⟨m,[t],tr⟩ u ∧ u.trace = out) ↔
    (∃ o, TsoSCSteps p (t.observe m tr) o ∧ o.trace = out) := by
  constructor
  · rintro ⟨u,steps,rfl⟩
    obtain ⟨o,sc,eq,_⟩ := tso_solo_trace_eq steps rfl
    exact ⟨o,sc,eq⟩
  · rintro ⟨o,sc,rfl⟩
    generalize eq : t.observe m tr = start at sc
    induction sc generalizing m t tr with
    | refl => rw [← eq]; exact ⟨_,.refl _,rfl⟩
    | cons h _ ih =>
      rw [← eq] at h
      obtain ⟨m',t',steps,same⟩ := tso_solo_lift h
      obtain ⟨u,rest,trace⟩ := ih _ _ _ same
      exact ⟨u,steps.trans rest,trace⟩

theorem runTso_sound {p : PhysProg} {s u : TsoState} {as : List TsoAction}
    (h : runTso p s as = some u) : TsoSteps p s u := by
  induction as generalizing s with
  | nil => cases h; exact .refl _
  | cons a as ih =>
    rw [runTso] at h
    obtain ⟨⟨b,v⟩, edge, rest⟩ := option_bind_some h
    exact .cons (a := b) (List.mem_of_find?_eq_some edge) (ih rest)

/-- Exhaustion is successful only at a leaf. Thus a true result certifies
all finite prefixes, with no bound on the execution in the theorem. -/
def tsoSafe (p : PhysProg) (ok : TsoState → Bool) : Nat → TsoState → Bool
  | 0, s => ok s && (s.moves p).isEmpty
  | n+1, s => ok s && (s.moves p).all fun e => tsoSafe p ok n e.2

private theorem all_ok {α : Type} {xs : List α} {f : α → Bool}
    (h : xs.all f = true) (x : α) (mem : x ∈ xs) : f x = true := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases mem with
    | head => exact h.1
    | tail _ rest => exact ih h.2 rest

theorem tsoSafe_sound {p : PhysProg} {ok : TsoState → Bool} {n : Nat} {s u : TsoState}
    (h : tsoSafe p ok n s = true) (steps : TsoSteps p s u) : ok u = true := by
  induction steps generalizing n with
  | refl => cases n <;> exact (Bool.and_eq_true _ _ |>.mp h).1
  | @cons s a v u step _ ih =>
    cases n with
    | zero =>
      have empty := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).2
      unfold TsoStep at step
      rw [empty] at step
      cases step
    | succ n =>
      exact ih (n := n) (all_ok (Bool.and_eq_true _ _ |>.mp h).2 (a,v) step)

namespace TsoLitmus

def program (l r : List PhysInstr) : PhysProg :=
  { main := 0, funcs := [{ id := 0, instrs := l }, { id := 1, instrs := r }] }

def thread (id : Nat) (v : UInt64) : TsoThread :=
  { tid := id, phys := { pc := (id, 0), gprs := { rcx := v, rdx := 1 } } }

def initial (v : UInt64) : TsoState :=
  { threads := [thread 0 v, thread 1 1], mem := { sharedBytes := [(0,0), (1,0)] } }

def sb (fenced : Bool) : PhysProg :=
  let barrier := if fenced then [PhysInstr.fence .seqCst .system] else []
  let code := fun x y => [.storeMem .u8 .rbx x .rcx] ++ barrier ++ [.loadMem .u8 .rax .rbx y]
  program (code 0 1) (code 1 0)

def mp : PhysProg :=
  program [.storeMem .u8 .rbx 0 .rcx, .fence .release .system, .storeMem .u8 .rbx 1 .rdx]
          [.loadMem .u8 .rdx .rbx 1, .fence .acquire .system, .loadMem .u8 .rax .rbx 0]

def zeroZero (pc : Nat) (s : TsoState) : Prop :=
  ∃ l r, s.threads = [l,r] ∧ l.phys.pc.2 = pc ∧ r.phys.pc.2 = pc ∧
    l.phys.gprs.rax = 0 ∧ r.phys.gprs.rax = 0

def sbOK (s : TsoState) : Bool :=
  match s.threads with
  | [l,r] => !(decide (l.phys.pc.2 = 3 ∧ r.phys.pc.2 = 3 ∧
      l.phys.gprs.rax = 0 ∧ r.phys.gprs.rax = 0))
  | _ => false

def mpOK (s : TsoState) : Bool :=
  match s.threads with
  | [_,r] => decide (r.phys.pc.2 = 3 → r.phys.gprs.rdx = 1 → r.phys.gprs.rax = 42)
  | _ => false

def sbSchedule : List TsoAction := [.issue 0, .issue 1, .issue 0, .issue 1, .flush 0, .flush 1]

end TsoLitmus
open TsoLitmus

theorem sb_relaxed_reorders_in_tso :
    ∃ s, TsoSteps (sb false) (initial 1) s ∧ zeroZero 2 s := by
  let s := (runTso (sb false) (initial 1) sbSchedule).getD (initial 1)
  exact ⟨s, runTso_sound (as := sbSchedule) rfl, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem sb_mfence_forbids_zero_zero {s : TsoState}
    (steps : TsoSteps (sb true) (initial 1) s) : ¬ zeroZero 3 s := by
  have safe := tsoSafe_sound (ok := sbOK) (n := 8) (by decide) steps
  rintro ⟨l,r,eq,h⟩
  rw [sbOK, eq] at safe
  exact Bool.noConfusion (show false = true by simpa only [decide_eq_true h, Bool.not_true] using safe)

theorem mp_tso_preserved {s : TsoState} (steps : TsoSteps mp (initial 42) s)
    {l r : TsoThread} (eq : s.threads = [l,r]) (done : r.phys.pc.2 = 3)
    (flag : r.phys.gprs.rdx = 1) : r.phys.gprs.rax = 42 := by
  have safe := tsoSafe_sound (ok := mpOK) (n := 8) (by decide) steps
  rw [mpOK, eq] at safe
  exact of_decide_eq_true safe done flag

theorem mp_tso_forbids_stale_read {s : TsoState} (steps : TsoSteps mp (initial 42) s)
    {l r : TsoThread} (eq : s.threads = [l,r]) (done : r.phys.pc.2 = 3) :
    ¬ (r.phys.gprs.rdx = 1 ∧ r.phys.gprs.rax = 0) := by
  intro ⟨flag, stale⟩
  exact (by decide : (42 : UInt64) ≠ 0) ((mp_tso_preserved steps eq done flag).symm.trans stale)

end LambekBackend
