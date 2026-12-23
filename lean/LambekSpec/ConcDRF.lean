import LambekSpec.ConcHB
import LambekSpec.ConcStateWf

namespace LambekSpec

/-- The entry point cannot export thread handles or thread identifiers. -/
def MainObservable (p : Prog) : Prop :=
  ∃ f, p.lookupFunc? p.main = some f ∧
    (∀ c ∈ f.retCaps, ∀ h fn σ, c ≠ .threadHandle h fn σ) ∧
    (∀ v ∈ f.retVals, v.isThreadId = false)

/-- The deterministic fragment still permits ordinary memory and fork/join. -/
def DetProg (p : Prog) : Prop :=
  verifyProg p = .ok () ∧ MainObservable p ∧
  p.usesIo = false ∧ p.usesMmio = false ∧ p.usesAtomics = false ∧
  p.hasTau = false ∧ p.hasExtern = false ∧ p.usesAddrObs = false

/-- The machine chooses placement. The scheduler only chooses a thread. -/
def DetChoice (c : SchedChoice) : Prop :=
  c.allocAddr = none ∧ c.allocSuccess = true ∧ c.spawnSuccess = true

/-- Check the request before the machine chooses a branch. A failed
allocation has no address in its event. Invalid alignments take the
failure arm independently of placement. -/
def AllocFit (ww : WordWidth) (s : ConcState) (t : ThreadState) : Prop :=
  match t.expr with
  | .step (.mem (.pushStack n a ..)) _ =>
    paddedStackBytes s.nextAddr a + n < ww.maxAddr
  | .branch (.brAllocCell size ar minA ..) _ =>
    ∀ n a, t.nat size = some n → t.nat ar = some a →
      Verify.pow2 a = true → minA ≤ a →
      paddedStackBytes s.nextAddr a + n < ww.maxAddr
  | .branch (.brSpawn ..) _ => s.nextTid < ww.maxAddr
  | _ => True

/-- Each unjoined child has a live, lower-numbered owner of its whole handle. -/
def HandleTree (s : ConcState) (g : ConcGhost) : Prop :=
  ∀ k t, k > 0 → s.threads.find? k = some t → t.joined = false →
    ∃ parent pt pg, parent < k ∧
      s.threads.find? parent = some pt ∧ g.threads.find? parent = some pg ∧
      pt.completed = none ∧
      pg.threadWorld.lookup (.threadHandle k) = .share .one

/-- The scheduler acts on an existing unjoined thread. A spawn uses a fresh
    slot and a join consumes a completed thread, so neither can overwrite a
    live owner. The actor keeps every whole handle except the affected key. -/
structure HandleStep (s : ConcState) (g : ConcGhost) (c : SchedChoice)
    (s' : ConcState) (g' : ConcGhost) (ev : ConcEvent) : Prop where
  actor : ∃ t, s.threads.find? c.tid = some t ∧ t.joined = false
  other : ∀ i, i ≠ c.tid → ev.action ≠ .spawn i → ev.action ≠ .join i →
    s'.threads.find? i = s.threads.find? i ∧ g'.threads.find? i = g.threads.find? i
  spawn : ∀ k, ev.action = .spawn k →
    k = s.nextTid ∧ c.tid < k ∧ s.threads.find? k = none ∧
    ∃ pt pg, s'.threads.find? c.tid = some pt ∧ g'.threads.find? c.tid = some pg ∧
      pt.completed = none ∧ pg.threadWorld.lookup (.threadHandle k) = .share .one
  join : ∀ k, ev.action = .join k →
    ∃ t tg tg', s.threads.find? k = some t ∧ t.completed ≠ none ∧
      g.threads.find? k = some tg ∧ s'.threads.find? k = some { t with joined := true } ∧
      g'.threads.find? k = some tg' ∧ tg'.threadWorld = .empty
  keep : ∀ m pg, ev.action ≠ .spawn m → ev.action ≠ .join m →
    g.threads.find? c.tid = some pg → pg.threadWorld.lookup (.threadHandle m) = .share .one →
    ∃ pt' pg', s'.threads.find? c.tid = some pt' ∧ g'.threads.find? c.tid = some pg' ∧
      pt'.completed = none ∧ pg'.threadWorld.lookup (.threadHandle m) = .share .one

/-- The initial thread table contains only main, independently of the ghost. -/
theorem HandleTree.init {p : Prog} {args : List RawVal} {code : List (FuncId × PhysAddr)}
    {start : PhysAddr} {s : ConcState} (g : ConcGhost)
    (h : initConcState p args code start = some s) : HandleTree s g := by
  intro k t pos found
  unfold initConcState at h
  obtain ⟨_, _, h⟩ := option_bind_some h
  obtain ⟨_, _, h⟩ := option_bind_some h
  obtain ⟨_, _, h⟩ := option_bind_some h
  obtain ⟨_, _, h⟩ := option_bind_some h
  cases Option.some.inj h
  rw [SortedMap.find?_insert_ne _ _ (Nat.ne_of_gt pos), SortedMap.find?_empty] at found
  contradiction

/-- Transport the old owner, or use the spawning thread for a fresh child. -/
theorem HandleTree.step {s s' : ConcState} {g g' : ConcGhost} {c : SchedChoice}
    {ev : ConcEvent} (tree : HandleTree s g) (step : HandleStep s g c s' g' ev) :
    HandleTree s' g' := by
  intro k t pos found live
  by_cases spawn : ev.action = .spawn k
  · obtain ⟨_, lt, _, pt, pg, h⟩ := step.spawn k spawn
    exact ⟨c.tid, pt, pg, lt, h⟩
  have join : ev.action ≠ .join k := by
    intro eq
    obtain ⟨_, _, _, _, _, _, h, _⟩ := step.join k eq
    rw [h] at found
    cases Option.some.inj found
    contradiction
  have old : ∃ u, s.threads.find? k = some u ∧ u.joined = false := by
    by_cases actor : k = c.tid
    · exact actor.symm ▸ step.actor
    rw [(step.other k actor spawn join).1] at found
    exact ⟨t, found, live⟩
  obtain ⟨u, hu, hj⟩ := old
  obtain ⟨i, pt, pg, lt, hp, hg, active, held⟩ := tree k u pos hu hj
  by_cases actor : i = c.tid
  · subst i
    obtain ⟨pt', pg', h⟩ := step.keep k pg spawn join hg held
    exact ⟨c.tid, pt', pg', lt, h⟩
  have fresh : ev.action ≠ .spawn i := fun e => by
    rw [(step.spawn i e).2.2.1] at hp
    contradiction
  have running : ev.action ≠ .join i := by
    intro e
    obtain ⟨_, _, _, h, done, _⟩ := step.join i e
    cases Option.some.inj (h.symm.trans hp)
    exact done active
  obtain ⟨hs, hgs⟩ := step.other i actor fresh running
  exact ⟨i, pt, pg, lt, hs.trans hp, hgs.trans hg, active, held⟩

/-- At main's outer return, every other thread has already been joined. -/
theorem HandleTree.main_ret_exclusive {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {t0 : ThreadState} {rs cs : List Nat} {w : ExistsWits}
    (ok : verifyProg p = .ok ()) (valid : ConcGhost.Valid p types s env g)
    (tree : HandleTree s g) (observable : MainObservable p)
    (main : s.threads.find? 0 = some t0) (active : t0.completed = none)
    (stack : t0.callStack = []) (ret : t0.expr = .ret rs cs w) :
    ∀ k tk, k > 0 → s.threads.find? k = some tk → tk.joined = true := by
  have preimage {α β : Type} {f : α → β} {xs : List α} {y : β}
      (m : y ∈ xs.map f) : ∃ x ∈ xs, f x = y := by
    induction xs with
    | nil => cases m
    | cons a xs ih =>
      cases m with
      | head => exact ⟨a, .head _, rfl⟩
      | tail _ m =>
        obtain ⟨x, mem, eq⟩ := ih m
        exact ⟨x, .tail _ mem, eq⟩

  -- A tail call can change the active function. To apply semantic refinement
  -- at the bottom of the stack, realize the active signature at the exact
  -- world returned by the verifier's transfer, with the original effect views.
  have transferReturn {a : Activation} {ds : List Verify.C} {out : WorldPerm} {rs : List Nat}
      (act : ActivationWf p types s.heap g.log g.pools g.atoms t0.tid t0.frameId t0.funcId
        t0.regs t0.curView t0.effView t0.hwStack a) (w : ExistsWits)
      (domain : w.domain = a.func.quant.existsQuant)
      (args : a.ctx.args rs (a.func.retVals.map w.substVal) = true)
      (sub : a.func.retCaps.mapM w.substCap = some ds)
      (results : CapListVis p s.heap g.pools g.atoms g.log
        (OwnedEntry p s.heap g.pools g.atoms g.log) t0.tid t0.frameId t0.curView a.inst ds out)
      (links : ∀ c ∈ ds, CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t0.curView c) :
      ∃ vs effs, RetSpec.SatisfiesAt p s.heap g.log g.pools g.atoms
        t0.tid t0.frameId t0.curView (RetSpec.ofFunc a.func a.inst) vs effs out none := by
    -- Supply a value for every binder. Only successful evaluations constrain it.
    have bind {α : Type} (base : SortedMap Nat Nat) (xs : List (Nat × α))
        (eval : α → Option Nat) (var : Nat → α) (id : ∀ n, eval (var n) = base.find? n) :
        ∃ m : SortedMap Nat Nat,
          (∀ n, n ∉ xs.map Prod.fst → m.find? n = base.find? n) ∧
          (∀ n, n ∈ xs.map Prod.fst → ∃ v, m.find? n = some v) ∧
          ∀ n v, eval ((xs.lookup n).getD (var n)) = some v → m.find? n = some v := by
      induction xs with
      | nil => exact ⟨base, fun _ _ => rfl, (fun _ h => by cases h), fun n _ h => (id n).symm.trans h⟩
      | cons x xs ih =>
        obtain ⟨k, x⟩ := x
        obtain ⟨m, outside, inside, val⟩ := ih
        refine ⟨m.insert k ((eval x).getD 0), ?_, ?_, ?_⟩
        · intro n h
          rw [SortedMap.find?_insert_ne _ _ (show n ≠ k from fun e => h (e ▸ .head _))]
          exact outside n (fun he => h (.tail _ he))
        · intro n h
          by_cases eq : n = k
          · subst n; exact ⟨_, SortedMap.find?_insert_same ..⟩
          rw [SortedMap.find?_insert_ne _ _ eq]
          exact inside n ((List.mem_cons.mp h).resolve_left eq)
        · intro n v h
          rw [List.lookup_cons] at h
          cases eq : n == k <;> rw [eq] at h
          · rw [SortedMap.find?_insert_ne _ _ (show n ≠ k from fun e => by
              subst n; exact Bool.noConfusion ((Nat.beq_refl k).symm.trans eq))]
            exact val n v h
          · cases Nat.eq_of_beq_eq_true eq
            change eval x = some v at h
            rw [SortedMap.find?_insert_same, h]; rfl
    let i := a.inst
    obtain ⟨cells, co, ci, cell⟩ := bind i.noms.cell w.cells (i.evalNom .cell) id (fun _ => rfl)
    obtain ⟨pools, po, pi, pool⟩ := bind i.noms.pool w.pools i.poolId PoolRef.var i.poolId_var
    obtain ⟨packs, ko, ki, pack⟩ := bind i.noms.pack w.packs (i.evalNom .pack) id (fun _ => rfl)
    obtain ⟨handles, ho, hi, handle⟩ := bind i.noms.handle w.handles (i.evalNom .handle) id (fun _ => rfl)
    obtain ⟨pos, xo, xi, value⟩ := bind i.pos w.pos i.evalPos PosExpr.var (by
      intro n
      change (match i.pos.find? n with | none => none | some v => some (v + 0)) = _
      cases i.pos.find? n <;> rfl)
    let j : Inst := ⟨⟨cells, pools, i.noms.brand, packs, handles, i.noms.stack⟩, pos, i.shares⟩
    have ext : InstExt i a.func.quant.existsQuant j := by
      rw [← domain]
      refine ⟨?_, xo, fun _ => rfl, ?_, xi, fun _ h => by cases h⟩
      · intro sort
        cases sort <;> first | exact co | exact po | exact ko | exact ho | exact fun _ _ => rfl
      · intro sort
        cases sort <;> first | exact ci | exact pi | exact ki | exact hi | exact fun _ h => by cases h

    let σ := w.toCallSubst
    have poolId {r : PoolRef} {n} (h : i.poolId (PoolRef.subst σ.pools r) = some n) :
        j.poolId r = some n := by
      cases r with
      | static => exact h
      | var r => rw [Inst.poolId_var]; exact pool r n h
    have many {ps qs} (h : (List.map (PoolRef.subst σ.pools) ps).mapM i.poolId = some qs) :
        List.mapM j.poolId ps = some qs := by
      induction ps generalizing qs with
      | nil => exact h
      | cons r ps ih =>
        rw [List.map_cons, Verify.mapM_cons] at h
        obtain ⟨_, hr, h⟩ := option_bind_some h
        obtain ⟨_, ht, h⟩ := option_bind_some h
        rw [Verify.mapM_cons, poolId hr, ih ht]
        exact h
    have elem {t u} (h : resolveElem i.poolId (σ.substElem t) = some u) :
        resolveElem j.poolId t = some u := by
      cases t with
      | bits => exact h
      | data | pack =>
        obtain ⟨_, hm, h⟩ := option_bind_some h
        first | rw [resolveElem.eq_2] | rw [resolveElem.eq_3]
        rw [many hm]; exact h
    have position {e : PosExpr} {v} (h : i.evalPos (PosExpr.substPos σ.pos e) = some v) :
        j.evalPos e = some v := by
      let base := (w.pos.lookup e.baseVar).getD (.var e.baseVar)
      have shift : i.evalPos (PosExpr.substPos σ.pos e) =
          (i.evalPos base).map (· + e.delta) := by
        unfold PosExpr.substPos base
        change i.evalPos (match w.pos.lookup e.baseVar with
          | none => e | some x => PosExpr.shift e.delta x) = _
        cases w.pos.lookup e.baseVar with
        | some x => exact i.evalPos_shift x e.delta
        | none =>
          change i.evalPos e = (i.evalPos (.var e.baseVar)).map (· + e.delta)
          unfold Inst.evalPos
          change _ = (match i.pos.find? e.baseVar with
            | none => none | some v => some (v + 0)).map (· + e.delta)
          cases i.pos.find? e.baseVar <;> rfl
      rw [shift] at h
      cases f : i.evalPos base with
      | none => rw [f] at h; cases h
      | some n =>
        rw [f] at h
        unfold Inst.evalPos
        rw [show j.pos.find? e.baseVar = some n from value _ _ f]; exact h
    have range {c l u r} (h : i.byteRange (σ.substCell c) (PosExpr.substPos σ.pos l)
        (PosExpr.substPos σ.pos u) = some r) : j.byteRange c l u = some r := by
      obtain ⟨n, hc, h⟩ := option_bind_some h
      obtain ⟨_, hl, h⟩ := option_bind_some h
      obtain ⟨_, hu, h⟩ := option_bind_some h
      unfold Inst.byteRange
      rw [show j.evalNom .cell c = some n from cell c n hc, position hl, position hu]
      exact h
    have span {t c l u r ty} (h : Span p s.heap.raw i (σ.substElem t) (σ.substCell c)
        (PosExpr.substPos σ.pos l) (PosExpr.substPos σ.pos u) r ty) :
        Span p s.heap.raw j t c l u r ty := ⟨range h.1, elem h.2.1, h.2.2⟩
    have share (e : ShareExpr) : i.evalShare e = j.evalShare e := by
      let Γ : NomScope := { shares := e.terms.map Prod.fst }
      have stable : InstStable Γ i j :=
        ⟨(by intro d n h; cases d <;> cases h), (by intro n h; cases h), fun _ _ => rfl⟩
      have any {k : Nat} {xs : List Nat} (h : k ∈ xs) :
          (xs.any fun n => decide (k = n)) = true := by
        induction h with
        | head => rw [List.any_cons, decide_eq_true rfl, Bool.true_or]
        | tail _ _ ih => rw [List.any_cons, ih, Bool.or_true]
      apply stable.evalShare
      have all (xs : List (Nat × PosDyadicCoeff)) (m : ∀ x ∈ xs, x.1 ∈ Γ.shares) :
          (xs.all fun x => Γ.shares.any fun n => decide (x.1 = n)) = true := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.all_cons, Bool.and_eq_true]
          exact ⟨any (m x (.head _)), ih fun y h => m y (.tail _ h)⟩
      exact all _ fun _ h => mem_map_of_mem Prod.fst h
    have read (m : ReadPerm) : i.readMode m = j.readMode m := by
      cases m with
      | imm => rfl
      | share e => exact congrArg (Option.map Perm.share) (share e)
    have mode (m : MemPerm) : i.flatMode m = j.flatMode m := by
      cases m with
      | uninit => rfl
      | read m => exact read m

    have poolEq {r : PoolRef} {n} (h : i.poolId (PoolRef.subst σ.pools r) = some n) :
        i.evalPoolRef (PoolRef.subst σ.pools r) = j.evalPoolRef r := by
      have h' := poolId h
      unfold Inst.poolId at h h'
      cases e : i.evalPoolRef (PoolRef.subst σ.pools r) <;> rw [e] at h
      · cases h
      cases f : j.evalPoolRef r <;> rw [f] at h'
      · cases h'
      rename_i x y
      have eq : poolKey x = poolKey y := Option.some.inj (h.trans h'.symm)
      cases x <;> cases y <;> cases eq <;> rfl
    have poolRef {r : PoolRef} {v} (h : i.evalPoolRef (PoolRef.subst σ.pools r) = some v) :
        j.evalPoolRef r = some v :=
      (poolEq (r := r) (n := poolKey v) (congrArg (Option.map poolKey) h)).symm.trans h
    let visible := CapVis p s.heap g.pools g.atoms g.log
      (OwnedEntry p s.heap g.pools g.atoms g.log) t0.tid t0.frameId t0.curView
    let linked := fun b => CapLinked p.wordWidth s.heap g.pools g.atoms b t0.curView
    have copyEq (t : ElemTy PoolRef) :
        (σ.substElem t).isCopy p.schema p.packs = t.isCopy p.schema p.packs := by cases t <;> rfl
    -- Reindex each visible capability while retaining the same PCM factor.
    -- Reclaim capabilities also need the activation's separate linkage proof.
    have move {c d : Verify.C} {u : WorldPerm} (h : σ.substCap c = some d)
        (v : visible i d u) (lk : linked i d) : visible j c u ∧ linked j c := by
      have mapNom {x y : Option Nat} {f : Nat → WorldPerm}
          (m : ∀ n, x = some n → y = some n) (eq : x.map f = some u) : y.map f = some u := by
        cases e : x with
        | none => rw [e] at eq; cases eq
        | some n => rw [m n e]; rw [e] at eq; exact eq
      have memSub (m : MemPerm) : MemPerm.subst σ.shares m = some m := MemPerm.subst_nil _
      have rdSub (m : ReadPerm) : ReadPerm.subst σ.shares m = some m := ReadPerm.subst_nil _
      have shSub (e : ShareExpr) : substShare σ.shares e = some e := substShare_nil _
      have flatWorld (r : ByteRange) (m : MemPerm) : r.flatWorld i m = r.flatWorld j m := by
        unfold ByteRange.flatWorld; rw [mode]
      unfold visible at v ⊢
      unfold linked at lk ⊢
      cases c with
      | mem t c lo hi m =>
        rw [CallSubst.substCap.eq_1, memSub] at h
        cases h
        refine ⟨?_, trivial⟩
        cases v with
        | flat den sat _ _ =>
          cases m with
          | read => cases sat
          | uninit =>
            obtain ⟨r, ty, sp⟩ := sat
            have hd := sp.1
            rw [denoteFlatCap.eq_2 _ _ _ _ _ _ _ _ _ (by intros; contradiction), hd] at den
            refine .flat ?_ ⟨r, ty, span sp⟩ trivial trivial
            rw [denoteFlatCap.eq_2 _ _ _ _ _ _ _ _ _ (by intros; contradiction), range hd]
            exact (flatWorld r .uninit).symm.trans den
        | copy sp cp rd rest =>
          rw [copyEq] at cp
          unfold ByteRange.readWorld at rd
          rw [read] at rd
          exact .copy (span sp) cp rd rest
        | own sp cp rest op =>
          rw [copyEq] at cp
          exact .own (span sp) cp rest op
      | pad c lo hi m =>
        rw [CallSubst.substCap.eq_2, memSub] at h
        cases h
        cases v with
        | flat den sat _ _ =>
          obtain ⟨r, hr, live⟩ := sat
          rw [denoteFlatCap.eq_3, hr] at den
          refine ⟨.flat ?_ ⟨r, range hr, live⟩ trivial trivial, trivial⟩
          rw [denoteFlatCap.eq_3, range hr]
          exact (flatWorld r m).symm.trans den
      | tagTok t arm c lo hi off n m =>
        rw [CallSubst.substCap.eq_3, memSub] at h
        cases h
        cases v with
        | flat den sat _ _ =>
          obtain ⟨r, cl, b, hr, rest⟩ := sat
          refine ⟨.flat ?_ ⟨r, cl, b, range hr, rest⟩ trivial trivial, trivial⟩
          rw [denoteFlatCap.eq_4, hr, mode] at den
          rw [denoteFlatCap.eq_4, range hr]; exact den
      | base c | stackFrame c =>
        cases h
        cases v with
        | flat den sat _ _ =>
          obtain ⟨r, b, hr, rest⟩ := sat
          exact ⟨.flat (mapNom (cell c) den) ⟨r, b, range hr, rest⟩ trivial trivial, trivial⟩
      | poolCap r m pm =>
        rw [CallSubst.substCap.eq_5, rdSub] at h
        cases h
        obtain ⟨pid, hp, rest⟩ := lk
        have l : linked j (.poolCap r m pm) := ⟨pid, poolId hp, rest⟩
        cases v with
        | flat den sat _ _ =>
          rw [denoteFlatCap.eq_6, hp, read] at den
          refine ⟨.flat ?_ (fun eq => sat ((poolEq hp).trans eq)) l trivial, l⟩
          rw [denoteFlatCap.eq_6, poolId hp]; exact den
      | poolDead r =>
        cases h
        obtain ⟨pid, pe, hp, rest⟩ := lk
        have l : linked j (.poolDead r) := ⟨pid, pe, poolId hp, rest⟩
        cases v with
        | flat den sat _ _ =>
          obtain ⟨n, hn⟩ := sat
          rw [denoteFlatCap.eq_7, hp] at den
          refine ⟨.flat ?_ ⟨n, poolRef hn⟩ l trivial, l⟩
          rw [denoteFlatCap.eq_7, poolId hp]; exact den
      | reclaim r t c lo hi m =>
        rw [CallSubst.substCap.eq_7, memSub] at h
        cases h
        obtain ⟨pid, pe, et, br, hp, get, he, hr, rest⟩ := lk
        have l : linked j (.reclaim r t c lo hi m) := by
          refine ⟨pid, pe, et, br, poolId hp, get, elem he, range hr, ?_⟩
          cases e : pe.mode <;> rw [e] at rest <;> cases m <;> try exact rest
          have ht : σ.substElem t = Verify.byte := rest.1
          exact ⟨by cases t <;> cases ht <;> rfl, rest.2⟩
        have hd (q : MemPerm)
            (den : denoteFlatCap p.wordWidth i t0.tid t0.frameId (.reclaim (PoolRef.subst σ.pools r)
              (σ.substElem t) (σ.substCell c) (PosExpr.substPos σ.pos lo)
              (PosExpr.substPos σ.pos hi) q) = some u) :
            denoteFlatCap p.wordWidth j t0.tid t0.frameId (.reclaim r t c lo hi q) = some u := by
          rw [denoteFlatCap.eq_8, hr, hp, mode] at den
          rw [denoteFlatCap.eq_8, range hr, poolId hp]; exact den
        refine ⟨?_, l⟩
        cases v with
        | flat den sat _ ok =>
          obtain ⟨⟨n, hn⟩, r, hr, live⟩ := sat
          exact .flat (hd _ den) ⟨⟨n, poolRef hn⟩, r, range hr, live⟩ l (by cases m <;> exact ok)
        | reclaimCopy den hpid get ro sp cp vis rv dis =>
          exact .reclaimCopy (hd _ den) (poolId hpid) get ro (span sp) ((copyEq t).symm.trans cp) vis rv dis
        | reclaimOwn den hpid get ro sp cp vis rv world =>
          exact .reclaimOwn (hd _ den) (poolId hpid) get ro (span sp) ((copyEq t).symm.trans cp) vis rv world
      | packCap k ps pv =>
        cases h
        cases v with
        | flat _ sat _ _ => cases sat
        | packCap ref sat nc vis rel =>
          obtain ⟨n, hn, get, pid, ps⟩ := ref
          exact ⟨.packCap ⟨n, pack pv n hn, get, pid, many ps⟩ sat nc vis rel, trivial⟩
      | effect e =>
        cases h
        cases v with
        | flat den _ _ _ => cases e <;> exact ⟨.flat den trivial trivial trivial, trivial⟩
      | brand | stackTop | feat =>
        cases h
        cases v with
        | flat den _ _ _ => exact ⟨.flat den trivial trivial trivial, trivial⟩
      | «opaque» =>
        rw [CallSubst.substCap.eq_14, shSub] at h
        cases h
        cases v with
        | flat den _ _ _ =>
          rw [denoteFlatCap.eq_16, share] at den
          exact ⟨.flat den trivial trivial trivial, trivial⟩
      | atomic ty c lo hi q =>
        rw [CallSubst.substCap.eq_15, shSub] at h
        cases h
        obtain ⟨k, a, r, get, hr, loc, off, width, rest⟩ := lk
        have l : linked j (.atomic ty c lo hi q) := by
          refine ⟨k, a, r, get, range hr, loc, off, by cases ty <;> exact width, ?_⟩
          cases ty with
          | scalar | pair128 => exact rest
          | ptr =>
            obtain ⟨qs, hm, eq⟩ := rest
            exact ⟨qs, many hm, eq⟩
        cases v with
        | flat den sat _ _ =>
          obtain ⟨b, bs, hb, rest⟩ := sat
          refine ⟨.flat ?_ ⟨b, bs, range hb, by cases ty <;> exact rest⟩ l trivial, l⟩
          rw [denoteFlatCap.eq_17, hr, share] at den
          rw [denoteFlatCap.eq_17, range hr]; cases ty <;> exact den
      | threadHandle x =>
        obtain ⟨_, _, h⟩ := option_bind_some h
        cases h
        cases v with
        | flat den _ _ _ => exact ⟨.flat (mapNom (handle x) den) trivial trivial trivial, trivial⟩

    let bundle := CapListVis p s.heap g.pools g.atoms g.log
      (OwnedEntry p s.heap g.pools g.atoms g.log) t0.tid t0.frameId t0.curView
    have caps {xs ys u} (h : List.mapM w.substCap xs = some ys)
        (v : bundle i ys u) (l : ∀ c ∈ ys, linked i c) :
        bundle j xs u ∧ ∀ c ∈ xs, linked j c := by
      induction xs generalizing ys u with
      | nil =>
        cases h
        cases v
        exact ⟨.nil, fun _ m => by cases m⟩
      | cons x xs ih =>
        rw [Verify.mapM_cons] at h
        obtain ⟨_, hx, h⟩ := option_bind_some h
        obtain ⟨_, ht, h⟩ := option_bind_some h
        cases h
        cases v with
        | cons head tail op =>
          obtain ⟨hd, hl⟩ := move hx head (l _ (.head _))
          obtain ⟨tl, ll⟩ := ih ht tail (fun c m => l c (.tail _ m))
          refine ⟨.cons hd tl op, ?_⟩
          intro c m
          cases m with
          | head => exact hl
          | tail _ m => exact ll c m
    -- A closure may use the same actual pool at several formal indices.
    -- Recover the original bindings by index, preserving their resolved IDs.
    let φ := PoolRef.subst σ.pools
    let rebind := fun x : PoolRef × Nat => (φ x.1, x.2)
    have recover {formals bindings args ps}
        (h : ListMatches (ClosureArg formals (List.map rebind bindings)) args ps) :
        ∃ qs, ListMatches (ClosureArg formals bindings) args qs ∧ ps = qs.map φ := by
      induction args generalizing ps with
      | nil => cases ps <;> first | exact ⟨[], trivial, rfl⟩ | cases h
      | cons a args ih =>
        cases ps with
        | nil => cases h
        | cons b ps =>
          obtain ⟨qs, rest, eq⟩ := ih h.2
          rcases h.1 with ⟨ha, hb⟩ | ⟨fv, q, k, ha, m, get, hb⟩
          · exact ⟨.static :: qs, ⟨.inl ⟨ha, rfl⟩, rest⟩, by rw [hb, eq]; rfl⟩
          · obtain ⟨⟨r, n⟩, mem, e⟩ := preimage m
            cases e
            exact ⟨r :: qs, ⟨.inr ⟨fv, r, n, ha, mem, get, rfl⟩, rest⟩, by rw [← hb, eq]; rfl⟩
    let owner := fun (inst : Inst) (pr : PoolRef) (b : AllocBlock) =>
      match inst.evalPoolRef pr with
      | some .static => b.isStatic = true
      | some (.var _) => True
      | none => False
    have own {pr b n} (hp : i.poolId (φ pr) = some n) (h : owner i (φ pr) b) :
        owner j pr b := by
      unfold owner at h ⊢
      rw [← poolEq hp]
      exact h
    let val := fun (b : Inst) (v : Verify.V) (x : RawVal) (eff : View) =>
      ConcValSat p s.heap.raw g.pools g.log b v x ∧
      ValVisible p s.heap g.pools g.atoms g.log b t0.curView eff v x
    have transport {v : Verify.V} {x eff} (h : val i (σ.substVal v) x eff) :
        val j v x eff := by
      obtain ⟨sat, vis⟩ := h
      cases v with
      | bits b => cases b <;> cases x <;> exact ⟨sat, vis⟩
      | nz | fnPtr | mmioPtr => cases x <;> exact ⟨sat, vis⟩
      | len | isOne =>
        cases x <;> try exact False.elim sat
        obtain ⟨n, hl, hh, rest⟩ := sat
        exact ⟨⟨n, position hl, position hh, rest⟩, trivial⟩
      | idx | cut =>
        cases x <;> try exact False.elim sat
        obtain ⟨k, ⟨n, hl, hh, rest⟩, le⟩ := sat
        exact ⟨⟨k, ⟨n, position hl, position hh, rest⟩, le⟩, trivial⟩
      | eqPos =>
        cases x <;> try exact False.elim sat
        obtain ⟨n, hl, hh⟩ := sat
        exact ⟨⟨n, position hl, position hh⟩, trivial⟩
      | ltPos =>
        cases x <;> try exact False.elim sat
        obtain ⟨m, n, hl, hh, lt⟩ := sat
        exact ⟨⟨m, n, position hl, position hh, lt⟩, trivial⟩
      | align c =>
        cases x <;> try exact False.elim sat
        obtain ⟨l, off, hc, hp, ok⟩ := sat
        exact ⟨⟨l, off, cell c l hc, position hp, ok⟩, trivial⟩
      | threadId h =>
        cases x <;> try exact False.elim sat
        exact ⟨⟨handle h _ sat.1, sat.2⟩, trivial⟩
      | packTag k ps pv o | packSlot k ps pv _ _ o =>
        cases x <;> try exact False.elim vis
        all_goals
          obtain ⟨e, ⟨n, qs, hn, get, pid, hm, dom⟩, ok⟩ := sat
          obtain ⟨b, ⟨r, ts, hr, find, id, ht, atView⟩, eq, rest⟩ := vis
          refine ⟨⟨e, ⟨n, qs, pack pv n hn, get, pid, many hm, dom⟩, ok⟩,
            ⟨b, ⟨r, ts, pack pv r hr, find, id, many ht, atView⟩, eq, ?_⟩⟩
          cases o with
          | own => exact rest
          | ro =>
            obtain ⟨id, hp, frozen⟩ := rest
            exact ⟨id, poolId hp, frozen⟩
      | ptr t o lo hi =>
        cases x <;> try exact False.elim sat
        obtain ⟨b, stop, align, size, get, ho, hl, hu, rest⟩ := sat
        refine ⟨⟨b, stop, align, size, get, ?_, position hl, position hu,
          by cases t <;> exact rest⟩, ?_⟩
        · cases o with
          | cell c => exact cell c _ ho
          | pool =>
            obtain ⟨_, _, _, hp, _⟩ := vis
            exact own hp ho
        · cases o with
          | cell => trivial
          | pool =>
            obtain ⟨pid, endPos, u, hp, hlo, hhi, he, back⟩ := vis
            exact ⟨pid, endPos, u, poolId hp, position hlo, position hhi, elem he, back⟩
      | closure pr sid idx xs =>
        cases x <;> try exact False.elim sat
        obtain ⟨b, get, off, ho⟩ := sat
        obtain ⟨pid, t, ps, cl, k, reps, pd, code, sig, impl, env, args, lo, hi, u,
          hp, spec, he, rest⟩ := vis
        obtain ⟨qs, matches', eq⟩ := recover (bindings := (pr, idx) :: xs) spec.argsMap
        rw [eq] at he
        exact ⟨⟨b, get, off, own hp ho⟩,
          ⟨pid, t, qs, cl, k, reps, pd, code, sig, impl, env, args, lo, hi, u,
            poolId hp, { spec with argsMap := matches' }, elem (t := .data t qs) he, rest⟩⟩

    have values {ts : List Verify.V} {ids : List Nat}
        (h : a.ctx.args ids (ts.map w.substVal) = true) :
        ∃ vs effs, RetSpec.ValMatches p s.heap g.log g.pools g.atoms t0.curView j ts vs effs := by
      induction ts generalizing ids with
      | nil => exact ⟨[], [], trivial⟩
      | cons t ts ih =>
        unfold Verify.Ctx.args at h
        obtain ⟨len, checks⟩ := (Bool.and_eq_true _ _).mp h
        have eq := Nat.eq_of_beq_eq_true len
        cases ids with
        | nil => cases eq
        | cons r ids =>
          rw [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at checks
          obtain ⟨x, _, sat, vis⟩ := act.regsSat r (w.substVal t) (of_decide_eq_true checks.1)
          have head := transport (v := t) (x := x) (eff := t0.effView r) ⟨sat, vis⟩
          obtain ⟨vs, effs, tail⟩ := ih (ids := ids)
            ((Bool.and_eq_true _ _).mpr ⟨Nat.beq_eq.mpr (Nat.succ.inj eq), checks.2⟩)
          exact ⟨x :: vs, t0.effView r :: effs, head.1, head.2, tail⟩
    obtain ⟨vs, effs, vals⟩ := values args
    obtain ⟨resources, link⟩ := caps sub results links
    exact ⟨vs, effs, j, ext, vals, resources, link, fun _ _ => trivial⟩

  have thread (k : Nat) (t : ThreadState) (find : s.threads.find? k = some t) :
      ∃ a, g.threads.find? k = some a ∧ t.tid = k ∧
        ThreadBodyWf p types env s g.log g.pools g.atoms t a := by
    have h := valid.threads g.log ⟨[], (List.append_nil _).symm⟩ k
    unfold ConcGhost.ThreadAt at h
    rw [find] at h
    generalize g.threads.find? k = opt at h ⊢
    cases h with
    | some h => exact ⟨_, rfl, h.1, h.2.2.1.body⟩
  obtain ⟨a, ga, tid, body⟩ := thread 0 t0 main
  unfold ThreadBodyWf at body
  rw [active] at body
  obtain ⟨_, act, ⟨_, _, _, _, checked⟩, _, frames, root, product⟩ := body
  rw [stack] at frames
  have saved : a.saved = [] := by
    cases h : a.saved with
    | nil => rfl
    | cons => rw [h] at frames; contradiction
  rw [saved, tid, StackRetWf.eq_1] at root
  rw [saved, List.map_nil, worldProduct.eq_2] at product
  change PCM.op a.frameWorld PCM.unit = some a.threadWorld at product
  rw [PCM.op_unit_right] at product

  -- An unjoined child forces main to own a whole handle. Every nonzero
  -- parent is itself unjoined because its thread is still running.
  have descent (k : Nat) : ∀ t, k > 0 → s.threads.find? k = some t → t.joined = false →
      ∃ m, m > 0 ∧ a.frameWorld.lookup (.threadHandle m) = .share .one := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t pos find joined
      obtain ⟨i, pt, pg, lt, hp, hg, running, held⟩ := tree k t pos find joined
      cases i with
      | succ i =>
        obtain ⟨_, _, _, parent⟩ := thread (i + 1) pt hp
        unfold ThreadBodyWf at parent
        rw [running] at parent
        exact ih _ lt pt (Nat.succ_pos i) hp parent.1
      | zero =>
        cases Option.some.inj (ga.symm.trans hg)
        rw [← Option.some.inj product] at held
        exact ⟨k, pos, held⟩
  intro child tk pos find
  suffices tk.joined ≠ false by
    cases joined : tk.joined with
    | true => rfl
    | false => exact (this joined).elim
  intro joined
  obtain ⟨k, _, held⟩ := descent child tk pos find joined

  -- Absence at a fixed key is closed under the world PCM operation.
  let free := fun (x : WorldPerm) => x.lookup (.threadHandle k) = .empty
  have combine {x y u : WorldPerm} (op : PCM.op x y = some u) (fx : free x) (fy : free y) :
      free u := by
    have h := SortedFinMap.op_lookup op (.threadHandle k)
    unfold free at *
    rw [fx, fy] at h
    exact (Option.some.inj h).symm
  let clean := fun (c : Verify.C) => ∀ h fn σ, c ≠ .threadHandle h fn σ
  have hidden {e : PackEntry} {pd : PackDecl} {arm : PackArm}
      (shape : EntryShape p e pd arm) : ∀ c ∈ e.caps arm, clean c := by
    have allMem {α : Type} {xs : List α} {f : α → Bool} (all : xs.all f = true) :
        ∀ x ∈ xs, f x = true := by
      induction xs with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        rw [List.all_cons, Bool.and_eq_true] at all
        intro y h
        cases h with
        | head => exact all.1
        | tail _ h => exact ih all.2 y h
    unfold verifyProg at ok
    split at ok
    · rename_i v idx
      have packs : Verify.packsOK v = true := by
        cases h : Verify.packsOK v
        · rw [h] at ok
          cases hs : Verify.schemaOK v <;> rw [hs] at ok <;> cases ok
        · rfl
      unfold Verify.packsOK at packs
      have decls := (Bool.and_eq_true _ _).mp packs |>.1
      rw [(Verify.index_sound idx).prog] at decls
      have mem : (e.pid, pd) ∈ p.packs := by
        have h : p.packs.lookup e.pid = some pd := shape.decl
        generalize p.packs = ps at h ⊢
        induction ps with
        | nil => cases h
        | cons pair ps ih =>
          obtain ⟨pid, d⟩ := pair
          rw [List.lookup_cons] at h
          cases eq : e.pid == pid <;> rw [eq] at h
          · exact .tail _ (ih h)
          · cases Nat.eq_of_beq_eq_true eq
            cases h
            exact .head _
      have arms := (Bool.and_eq_true _ _).mp (allMem decls _ mem) |>.2
      have validArm := allMem arms arm (List.mem_of_getElem?
        ((Verify.listGet_eq _ _).symm.trans shape.arm))
      have allowed : arm.hiddenCaps.all CapTy.packable = true := by
        cases ha : arm.hiddenCaps.all CapTy.packable
        · unfold Verify.validArm at validArm
          have someOf {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a := by
            cases o with
            | none => cases h
            | some a => exact ⟨a, rfl⟩
          obtain ⟨_, h⟩ := someOf validArm
          obtain ⟨_, guardOk, _⟩ := option_bind_some h
          rw [ha, Bool.and_false] at guardOk
          cases guardOk
        · rfl
      intro d hd h fn σ eq
      obtain ⟨c, hc, e⟩ := preimage hd
      have packable := allMem allowed c hc
      have mapped := e.trans eq
      cases c <;> solve | cases mapped | cases packable
    · contradiction

  have slots (l lo hi : Nat) (q : Perm) : free (slotRange l lo hi q) :=
    WorldPerm.lookup_slotRange_ne (by intros; intro eq; cases eq)
  have read {r : ByteRange} {o : Option Perm} {u : WorldPerm}
      (eq : (if r.lo == r.hi then some WorldPerm.empty else o.map r.world) = some u) :
      free u := by
    split at eq
    · cases eq; rfl
    cases o with
    | none => cases eq
    | some q => cases eq; exact slots _ _ _ _
  have flat {i : Inst} {tid frame : Nat} {c : Verify.C} {u : WorldPerm}
      (den : denoteFlatCap p.wordWidth i tid frame c = some u) (cl : clean c) : free u := by
    have single {key : Key} (q : Perm) (ne : Key.threadHandle k ≠ key) :
        free (.singleton key q) := SortedFinMap.lookup_singleton_ne ne q
    have mapped {o : Option Nat} {f : Nat → WorldPerm} (eq : o.map f = some u)
        (h : ∀ n, free (f n)) : free u := by
      cases o with
      | none => cases eq
      | some n => cases eq; exact h n
    have mem {cell lo hi mode}
        (h : (i.byteRange cell lo hi >>= fun r => r.flatWorld i mode) = some u) : free u := by
      obtain ⟨r, _, hr⟩ := option_bind_some h
      exact read (r := r) (o := i.flatMode mode) hr
    cases c with
    | threadHandle h f σ => exact (cl h f σ rfl).elim
    | mem t c lo hi m =>
      cases t <;> cases m <;> first | exact mem den | cases den
    | pad => exact mem den
    | packCap => cases den
    | tagTok =>
      obtain ⟨_, _, h⟩ := option_bind_some den
      obtain ⟨_, _, h⟩ := option_bind_some h
      split at h
      · cases h; rfl
      obtain ⟨_, _, h⟩ := option_bind_some h
      cases h; exact slots _ _ _ _
    | reclaim =>
      obtain ⟨_, _, h⟩ := option_bind_some den
      obtain ⟨_, _, h⟩ := option_bind_some h
      split at h
      · cases h; rfl
      obtain ⟨_, _, h⟩ := option_bind_some h
      cases h
      exact SortedFinMap.lookup_range_out _ (Key.reclaim_strictMono _ _)
        (by intros; intro eq; cases eq) _
    | atomic =>
      obtain ⟨_, _, h⟩ := option_bind_some den
      obtain ⟨_, _, h⟩ := option_bind_some h
      obtain ⟨_, _, h⟩ := option_bind_some h
      cases h; exact slots _ _ _ _
    | base | brand | stackFrame =>
      exact mapped den (fun _ => single _ (by intro eq; cases eq))
    | poolCap =>
      obtain ⟨_, _, h⟩ := option_bind_some den
      obtain ⟨_, _, h⟩ := option_bind_some h
      cases h; exact single _ (by intro eq; cases eq)
    | poolDead | «opaque» =>
      obtain ⟨_, _, h⟩ := option_bind_some den
      cases h; exact single _ (by intro eq; cases eq)
    | stackTop | feat => cases den; exact single _ (by intro eq; cases eq)
    | effect e => cases e <;> cases den <;> exact single _ (by intro eq; cases eq)
  -- Descend through both directly held packs and packs stored in owned fields.
  have noHandles {i : Inst} {caps : List Verify.C} {u : WorldPerm}
      (vis : CapListVis p s.heap g.pools g.atoms g.log
        (OwnedEntry p s.heap g.pools g.atoms g.log) t0.tid t0.frameId t0.curView i caps u) :
      (∀ c ∈ caps, clean c) → free u := by
    exact CapListVis.rec
      (motive_1 := fun _ _ _ _ x _ => free x)
      (motive_2 := fun _ _ _ _ _ x _ => free x)
      (motive_3 := fun _ _ _ x _ => free x)
      (motive_4 := fun _ _ _ _ x _ => free x)
      (motive_5 := fun _ c x _ => clean c → free x)
      (motive_6 := fun _ cs x _ => (∀ c ∈ cs, clean c) → free x)
      (fun _ => rfl) (fun _ _ _ _ _ ih => ih)
      (fun _ sat _ _ _ _ _ _ _ _ ih => ih (hidden sat.toEntryShape))
      rfl (fun _ _ _ op => combine op)
      rfl (fun _ _ _ _ op => combine op)
      rfl (fun _ _ _ _ _ _ _ op => combine op)
      (fun den _ _ _ => flat den)
      (fun {_ _ _ _ _ r _ m _} _ _ h _ _ _ => read (r := r) (o := Inst.readMode _ m) h)
      (fun _ _ _ op ih _ => combine op (slots _ _ _ _) ih)
      (fun den _ _ _ _ _ _ _ _ _ => flat den)
      (fun den _ _ _ _ _ _ _ _ _ => flat den)
      (fun _ sat _ _ _ ih _ => ih (hidden sat.toEntryShape))
      (fun _ => rfl) (fun _ _ op x y cl =>
        combine op (x (cl _ (.head _))) (y (fun c h => cl c (.tail _ h)))) vis

  -- The verifier consumes the declared outputs and leaves only stackTop.
  rw [ret, Verify.verifyExpr.eq_10] at checked
  obtain ⟨y, transfer, finish⟩ := option_bind_some checked
  obtain ⟨_, guardFinish, _⟩ := option_bind_some finish
  have guarded {b : Bool} {u : Unit} (h : (guard (b = true) : Option Unit) = some u) :
      b = true := by cases b <;> first | rfl | cases h
  obtain ⟨_, checks, consume⟩ := option_bind_some transfer
  obtain ⟨ds, sub, consume⟩ := option_bind_some consume
  have args := (Bool.and_eq_true _ _).mp (guarded checks)
  have witness := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp args.1).1
  have domain : w.domain = a.func.quant.existsQuant :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp witness.1).1
  have wf := Verify.Ctx.consume_wf act.context consume
  obtain ⟨count, top⟩ := (Bool.and_eq_true _ _).mp (guarded guardFinish)
  have last : y.liveCaps.map Prod.snd = [.stackTop 0 0] := by
    have len : y.liveCaps.length = 1 := wf.count.symm.trans (Nat.eq_of_beq_eq_true count)
    obtain ⟨pair, hp⟩ := List.length_eq_one_iff.mp len
    cases e : y.top with
    | none => rw [e] at top; cases top
    | some j =>
      rw [e] at top
      have mem : (j, CapTy.stackTop 0 0) ∈ y.liveCaps :=
        Verify.Ctx.mem_liveCaps.mpr (of_decide_eq_true top)
      rw [hp] at mem
      rw [hp, ← List.mem_singleton.mp mem]; rfl
  obtain ⟨len, perm⟩ := Verify.Ctx.consume_liveCaps consume
  have project {xs ys : CapPorts} (h : xs.Perm ys) :
      (xs.map Prod.snd).Perm (ys.map Prod.snd) := by
    induction h with
    | nil => exact .nil
    | cons _ _ ih => exact .cons _ ih
    | swap => exact .swap _ _ _
    | trans _ _ ih jh => exact .trans ih jh
  have order := project perm
  rw [List.map_append, last, List.map_snd_zip (Nat.le_of_eq len.symm)] at order
  have vis := CapListVis_perm (order.trans List.perm_append_comm) act.resources
  -- Peel off the stack token. Its key is disjoint from every handle.
  cases vis with
  | cons stackVis results op =>
    rename_i topWorld out
    have noTop : free topWorld := by
      cases stackVis with
      | flat den _ _ _ => exact flat den (by intro _ _ _ eq; cases eq)
    have needed : ¬free out := by
      intro h
      have absent := combine op noTop h
      unfold free at absent
      rw [held] at absent
      cases absent
    have source : ∃ vs effs, RetSpec.SatisfiesAt p s.heap g.log g.pools g.atoms
        t0.tid t0.frameId t0.curView (RetSpec.ofFunc a.func a.inst) vs effs out none := by
      have links : ∀ c ∈ ds, CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t0.curView c := by
        have move {xs ys : List Verify.C} (h : xs.Perm ys)
            (all : ∀ c ∈ xs, CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t0.curView c) :
            ∀ c ∈ ys, CapLinked p.wordWidth s.heap g.pools g.atoms a.inst t0.curView c := by
          induction h with
          | nil => exact all
          | cons x _ ih =>
            intro c m
            cases m with
            | head => exact all _ (.head _)
            | tail _ m => exact ih (fun d h => all d (.tail _ h)) c m
          | swap =>
            intro c m
            cases m with
            | head => exact all _ (.tail _ (.head _))
            | tail _ m =>
              cases m with
              | head => exact all _ (.head _)
              | tail _ m => exact all _ (.tail _ (.tail _ m))
          | trans _ _ ih jh => exact jh (ih all)
        intro c m
        apply move order _ c (List.mem_append_left _ m)
        intro d hd
        obtain ⟨⟨idx, cap⟩, mem, rfl⟩ := preimage hd
        exact act.linked idx cap (Verify.Ctx.mem_liveCaps.mp mem)
      exact transferReturn act w domain args.2 sub results links
    obtain ⟨vs, effs, sat⟩ := source
    -- Main never strips sync, so refinement preserves the entire output world.
    obtain ⟨u, changeWorld, _, _, _, resources, _⟩ :=
      root.1.2.2 none _ _ _ _ _ _ _ vs effs out sat
    obtain ⟨f, lookup, caps, _⟩ := observable
    obtain ⟨_, same, _, strip⟩ := root.2.1 rfl f lookup
    rw [ite_eq_right (fun h => Bool.noConfusion (strip.symm.trans h.1))] at changeWorld
    unfold RetSpec.resources at resources
    rw [ite_eq_right (fun h => Bool.noConfusion (strip.symm.trans h)), same, changeWorld] at resources
    exact needed (noHandles resources caps)

/-! ## Constructive happens-before frontiers

A frontier is a witness in the *existing* prefix. In particular, adding
unrelated events never requires moving a hypothetical last event backwards. -/

open Conc

def Reaches (es : List TraceEvent) (i k : Nat) : Prop :=
  i = k ∨ Order es i i k

def AheadOf (es : List TraceEvent) (tid i : Nat) : Prop :=
  ∃ k x, es[k]? = some x ∧ Reaches es i k ∧
    (x.tid = tid ∨ x.action = .spawn tid ∨ x.action = .fence .globalExpedited)

def WrittenBy (es : List TraceEvent) (tid i : Nat) :=
  WriteAt es i ∧ ∃ r x, es[r]? = some x ∧ x.tid = tid ∧ isWrite x.action = true ∧ Reaches es i r

def ReleasedBy (es : List TraceEvent) (tid i : Nat) :=
  ∃ r x f, es[r]? = some x ∧ x.tid = tid ∧ FenceAt es i r f x ∧ Reaches es i r ∧ f < es.length

def StampAhead (es : List TraceEvent) (stamp : AtomicStamp) (i : Nat) :=
  ∃ r x, es[r]? = some x ∧ Reaches es i r ∧ Publication es i r es.length x stamp

def Pending (es : List TraceEvent) (tid i : Nat) :=
  AheadOf es tid i ∨ PendingRead es tid i

def SCAhead (es : List TraceEvent) (i : Nat) : Prop :=
  ∃ k x, es[k]? = some x ∧ scPublish x.action = true ∧ Reaches es i k

section
variable {es : List TraceEvent} {i j k tid : Nat} {e x : TraceEvent} {stamp : AtomicStamp}

private theorem past_lt (h : es[k]? = some x) : k < es.length :=
  by obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h; exact lt

private theorem past_get (h : es[k]? = some x) (ys : List TraceEvent) :
    (es ++ ys)[k]? = some x :=
  (List.getElem?_append_left (past_lt h)).trans h

private theorem last_get (es : List TraceEvent) (e : TraceEvent) :
    (es ++ [e])[es.length]? = some e := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem Reaches.mono_append (h : Reaches es i k) (ys : List TraceEvent) :
    Reaches (es ++ ys) i k := h.imp_right (fun p => p.mono_append ys)

theorem Reaches.thenHB (h : Reaches es i k) (p : Order es i k j) : Order es i i j :=
  h.elim (fun eq => eq.symm ▸ p) (fun q => q.trans p)

theorem AheadOf.mono_append (h : AheadOf es tid i) (ys : List TraceEvent) :
    AheadOf (es ++ ys) tid i := by
  obtain ⟨k, x, atK, path, why⟩ := h
  exact ⟨k, x, past_get atK ys, path.mono_append ys, why⟩

theorem AheadOf.next (h : AheadOf es tid i) (same : e.tid = tid) :
    Order (es ++ [e]) i i es.length := by
  subst tid
  obtain ⟨k, x, atK, path, why⟩ := h
  apply (path.mono_append [e]).thenHB
  have a := past_get atK [e]
  have b := last_get es e
  rcases why with po | spawn | barrier
  · exact Order.po (past_lt atK) a b po
  · exact Order.spawn (past_lt atK) a b spawn
  · exact Order.globalBarrier (past_lt atK) a b (.inl barrier)

theorem Reaches.po (h : Reaches (es ++ [e]) i es.length) :
    AheadOf (es ++ [e]) e.tid i :=
  ⟨_, e, last_get es e, h, .inl rfl⟩

theorem Reaches.spawn (h : Reaches (es ++ [e]) i es.length) (child : e.action = .spawn tid) :
    AheadOf (es ++ [e]) tid i :=
  ⟨_, e, last_get es e, h, .inr (.inl child)⟩

theorem AheadOf.globalBarrier (atK : es[i]? = some x)
    (barrier : e.action = .fence .globalExpedited) (tid : Nat) :
    AheadOf (es ++ [e]) tid i :=
  ⟨_, e, last_get es e, .inr (Order.globalBarrier (past_lt atK)
    (past_get atK [e]) (last_get es e) (.inr barrier)), .inr (.inr barrier)⟩

private theorem incLen (es ys : List TraceEvent) : es.length ≤ (es ++ ys).length := by
  rw [List.length_append]
  exact Nat.le_add_right _ _

private theorem nextLen (es : List TraceEvent) (e : TraceEvent) : es.length < (es ++ [e]).length := by
  rw [List.length_append]
  exact Nat.lt_succ_self _

theorem WrittenBy.mono_append (h : WrittenBy es tid i) (ys : List TraceEvent) :
    WrittenBy (es ++ ys) tid i := by
  obtain ⟨a,r,x,get,id,w,path⟩ := h
  exact ⟨a.mono_append ys,r,x,past_get get ys,id,w,path.mono_append ys⟩

theorem WrittenBy.release {scope} (h : WrittenBy es e.tid i)
    (bar : e.action = .fence (.mem .storeStore scope)) : ReleasedBy (es ++ [e]) e.tid i := by
  obtain ⟨a,r,x,get,id,w,path⟩ := h
  exact ⟨r,x,es.length,past_get get [e],id,.inr ⟨a.mono_append _,w,e,scope,past_lt get,
    last_get es e,id.symm,bar⟩,path.mono_append _,nextLen _ _⟩

theorem ReleasedBy.mono_append (h : ReleasedBy es tid i) (ys : List TraceEvent) :
    ReleasedBy (es ++ ys) tid i := by
  obtain ⟨r,x,f,get,same,rel,path,lt⟩ := h
  exact ⟨r,x,f,past_get get ys,same,rel.mono_append ys,path.mono_append ys,
    Nat.lt_of_lt_of_le lt (incLen _ _)⟩

theorem Reaches.release (h : Reaches (es ++ [e]) i es.length)
    (rel : releaseFence e.action = true) : ReleasedBy (es ++ [e]) e.tid i :=
  ⟨_,e,_,last_get es e,rfl,.inl ⟨rfl,rel⟩,h,nextLen _ _⟩

theorem StampAhead.mono_append (h : StampAhead es stamp i) (ys : List TraceEvent) :
    StampAhead (es ++ ys) stamp i := by
  obtain ⟨r,x,get,path,why⟩ := h
  exact ⟨r,x,past_get get ys,path.mono_append ys,why.extend ys (incLen _ _)⟩

theorem ReleasedBy.publish {wr} (h : ReleasedBy es e.tid i)
    (write : atomicWrite e.action = some (stamp, wr)) : StampAhead (es ++ [e]) stamp i := by
  obtain ⟨r,x,f,get,same,rel,path,lt⟩ := h
  exact ⟨r,x,past_get get [e],path.mono_append [e],
    .inr ⟨f,_,e,wr,rel.mono_append _,lt,nextLen _ _,last_get es e,same.symm,write⟩⟩

theorem Reaches.publish {wr} (h : Reaches (es ++ [e]) i es.length)
    (write : atomicWrite e.action = some (stamp, wr)) (rel : releases wr = true) :
    StampAhead (es ++ [e]) stamp i :=
  ⟨_, e, last_get es e, h, .inl ⟨wr, write, rel⟩⟩

theorem StampAhead.read {rd} (h : StampAhead es stamp i)
    (read : atomicRead e.action = some (stamp, rd)) (gain : acquires rd = true) :
    Order (es ++ [e]) i i es.length := by
  obtain ⟨r,x,get,path,why⟩ := h
  exact (path.mono_append [e]).thenHB (Order.relAcq (past_lt get) (past_get get [e])
    (last_get es e) ⟨stamp,rd,read,gain,why.extend [e] (Nat.le_refl _)⟩)

theorem StampAhead.pending {rd} (h : StampAhead es stamp i)
    (read : atomicRead e.action = some (stamp,rd)) (weak : acquires rd = false) :
    Pending (es ++ [e]) e.tid i := by
  obtain ⟨r,x,get,path,why⟩ := h
  exact .inr ⟨r,x,past_get get [e],path.mono_append [e],_,e,stamp,rd,past_lt get,
    nextLen _ _,last_get es e,rfl,read,weak,why.extend [e] (Nat.le_refl _)⟩

theorem Pending.mono_append (h : Pending es tid i) (ys : List TraceEvent) :
    Pending (es ++ ys) tid i := by
  rcases h with p | ⟨r,x,get,path,why⟩
  · exact .inl (p.mono_append ys)
  exact .inr ⟨r,x,past_get get ys,Reaches.mono_append path ys,why.extend ys (incLen _ _)⟩

theorem Pending.gain (h : Pending es e.tid i) (acq : acquireFence e.action = true) :
    Reaches (es ++ [e]) i es.length := by
  rcases h with p | ⟨r,x,get,path,why⟩
  · exact .inr (p.next rfl)
  exact .inr ((Reaches.mono_append path [e]).thenHB (.edge ⟨past_lt get,x,e,
    past_get get [e],last_get es e,.acqFence (why.extend [e] (Nat.le_refl _)) acq⟩))

theorem SCAhead.mono_append (h : SCAhead es i) (ys : List TraceEvent) :
    SCAhead (es ++ ys) i := by
  obtain ⟨k, x, atK, sc, path⟩ := h
  exact ⟨k, x, past_get atK ys, sc, path.mono_append ys⟩

theorem Reaches.sc (h : Reaches (es ++ [e]) i es.length)
    (sc : scPublish e.action = true) : SCAhead (es ++ [e]) i :=
  ⟨_, e, last_get es e, sc, h⟩

theorem SCAhead.next (h : SCAhead es i) (sc : isSC e.action = true) :
    Order (es ++ [e]) i i es.length := by
  obtain ⟨k, x, atK, first, path⟩ := h
  exact (path.mono_append [e]).thenHB
    (Order.sc (past_lt atK) (past_get atK [e]) (last_get es e) first sc)

end

/-! ## Byte permissions and separation

Only the active half of a pool entry occurs in the PCM product. On valid
states the inactive half is empty, as shown below. -/

def PoolByte (pe : PoolEntry) (l b : Nat) : Prop :=
  (pe.mode = .rw ∧ pe.rwBytes.lookup (.slot l b) ≠ .empty) ∨
  ((∃ sync, pe.mode = .ro sync) ∧
    (pe.roOuter.lookup (.slot l b) ≠ .empty ∨
     ∃ elem ∈ pe.roOwned, elem.world.lookup (.slot l b) ≠ .empty))

/-- A permanent immutable static byte: lives in a static block and has no mutable
slot permission or deallocation token in the global PCM world. -/
def StaticByte (h : RawHeap) (g : ConcGhost) (l b : Nat) : Prop :=
  (∃ blk, h.getBlock l = some blk ∧ blk.isStatic = true) ∧
  (g.globalWorld.lookup (.slot l b) = .empty ∨ g.globalWorld.lookup (.slot l b) = .imm) ∧
  g.globalWorld.lookup (.baseOwn l) = .empty ∧
  g.globalWorld.lookup (.stackFrame l) = .empty

def CanRead (h : RawHeap) (g : ConcGhost) (tid l b : Nat) : Prop :=
  ∃ tg, g.threads.find? tid = some tg ∧
    (tg.threadWorld.lookup (.slot l b) ≠ .empty ∨
     ((tg.threadWorld.lookup (.poolCap 0) ≠ .empty ∨
       ∃ pid pe sync, tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
         g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync) ∧
      StaticByte h g l b) ∨
     (∃ pid pe, tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
       g.pools.find? pid = some pe ∧ pe.alive = true ∧ PoolByte pe l b) ∨
     (∃ pid pe sync q qe, tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
       g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync ∧
       PoolDominates g.pools pid q ∧ g.poolWorld.lookup (.poolCap q) ≠ .empty ∧
       g.pools.find? q = some qe ∧ qe.alive = true ∧ PoolByte qe l b))

/-- A lifetime token covers even the indices outside the block. The absent
opposite token distinguishes a stack pop from a heap free using separation
alone. Every allocated byte must have been returned to the owner. -/
def OwnsBlock (g : ConcGhost) (w : WorldPerm) (l : Nat) (stack : Bool) : Prop :=
  w.lookup (if stack then .stackFrame l else .baseOwn l) = .share .one ∧
  g.globalWorld.lookup (if stack then .baseOwn l else .stackFrame l) = .empty ∧
  ∀ b, g.globalWorld.lookup (.slot l b) = .empty ∨ w.lookup (.slot l b) = .uninit

def StoreByte (g : ConcGhost) (w : WorldPerm) (l b : Nat) : Prop :=
  w.lookup (.slot l b) = .share .one ∨ w.lookup (.slot l b) = .uninit ∨
  ∃ pid pe, w.lookup (.poolCap pid) = .share .one ∧ g.pools.find? pid = some pe ∧
    pe.alive = true ∧ pe.mode = .rw ∧ pe.rwBytes.lookup (.slot l b) = .share .one

def HasWrite (g : ConcGhost) (tid l b : Nat) : Prop :=
  ∃ tg, g.threads.find? tid = some tg ∧
    (StoreByte g tg.threadWorld l b ∨ ∃ stack, OwnsBlock g tg.threadWorld l stack)

section
variable {g : ConcGhost} {t u pid l b : Nat} {a d : ThreadGhost} {pe : PoolEntry}

theorem HasWrite.of_share_one (found : g.threads.find? t = some a)
    (full : a.threadWorld.lookup (.slot l b) = .share .one) : HasWrite g t l b :=
  ⟨a, found, .inl (.inl full)⟩

theorem PoolByte.iff_valid {p types s env} (valid : ConcGhost.Valid p types s env g)
    (found : g.pools.find? pid = some pe) :
    PoolByte pe l b ↔ pe.rwBytes.lookup (.slot l b) ≠ .empty ∨
      pe.roOuter.lookup (.slot l b) ≠ .empty ∨
      ∃ elem ∈ pe.roOwned, elem.world.lookup (.slot l b) ≠ .empty := by
  have shape := (valid.heap _ (packLogExt_refl _) valid.history).loans.entries _ _ found
  constructor
  · exact fun h => h.imp And.right And.right
  intro h
  cases mode : pe.mode with
  | rw =>
    rw [mode] at shape
    rcases h with rw | outer | ⟨_, mem, _⟩
    · exact .inl ⟨mode, rw⟩
    · rw [shape.1] at outer; exact False.elim (outer rfl)
    · rw [shape.2.1] at mem; cases mem
  | ro sync =>
    rw [mode] at shape
    rcases h with rw | ro
    · rw [shape.1] at rw; exact False.elim (rw rfl)
    · exact .inr ⟨⟨sync, mode⟩, ro⟩

theorem CanRead.iff_valid {p types s env} (valid : ConcGhost.Valid p types s env g) :
    CanRead s.heap.raw g t l b ↔ ∃ tg, g.threads.find? t = some tg ∧
      (tg.threadWorld.lookup (.slot l b) ≠ .empty ∨
       ((tg.threadWorld.lookup (.poolCap 0) ≠ .empty ∨
         ∃ pid pe sync, tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
           g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync) ∧
        StaticByte s.heap.raw g l b) ∨
       (∃ pid pe, tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
         g.pools.find? pid = some pe ∧ pe.alive = true ∧
         (pe.rwBytes.lookup (.slot l b) ≠ .empty ∨
          pe.roOuter.lookup (.slot l b) ≠ .empty ∨
          ∃ elem ∈ pe.roOwned, elem.world.lookup (.slot l b) ≠ .empty)) ∨
       (∃ pid pe sync q qe, tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
         g.pools.find? pid = some pe ∧ pe.alive = true ∧ pe.mode = .ro sync ∧
         PoolDominates g.pools pid q ∧ g.poolWorld.lookup (.poolCap q) ≠ .empty ∧
         g.pools.find? q = some qe ∧ qe.alive = true ∧
         (qe.rwBytes.lookup (.slot l b) ≠ .empty ∨
          qe.roOuter.lookup (.slot l b) ≠ .empty ∨
          ∃ elem ∈ qe.roOwned, elem.world.lookup (.slot l b) ≠ .empty))) := by
  constructor
  · rintro ⟨tg, found, direct | st | ⟨id, entry, cap, pool, live, byte⟩ |
      ⟨id, entry, sync, qid, qentry, cap, pool, live, ro, dom, held, qpool, qlive, qbyte⟩⟩
    · exact ⟨tg, found, .inl direct⟩
    · exact ⟨tg, found, .inr (.inl st)⟩
    · exact ⟨tg, found, .inr (.inr (.inl ⟨id, entry, cap, pool, live,
        (PoolByte.iff_valid valid pool).mp byte⟩))⟩
    · exact ⟨tg, found, .inr (.inr (.inr ⟨id, entry, sync, qid, qentry, cap, pool, live, ro,
        dom, held, qpool, qlive, (PoolByte.iff_valid valid qpool).mp qbyte⟩))⟩
  · rintro ⟨tg, found, direct | st | ⟨id, entry, cap, pool, live, byte⟩ |
      ⟨id, entry, sync, qid, qentry, cap, pool, live, ro, dom, held, qpool, qlive, qbyte⟩⟩
    · exact ⟨tg, found, .inl direct⟩
    · exact ⟨tg, found, .inr (.inl st)⟩
    · exact ⟨tg, found, .inr (.inr (.inl ⟨id, entry, cap, pool, live,
        (PoolByte.iff_valid valid pool).mpr byte⟩))⟩
    · exact ⟨tg, found, .inr (.inr (.inr ⟨id, entry, sync, qid, qentry, cap, pool, live, ro,
        dom, held, qpool, qlive, (PoolByte.iff_valid valid qpool).mpr qbyte⟩))⟩

theorem pair_op {α : Type} (f : α → WorldPerm) {xs : List α} {x y : α}
    {w : WorldPerm} (prod : worldProduct (xs.map f) = some w)
    (mx : x ∈ xs) (my : y ∈ xs) (ne : x ≠ y) : ∃ v, PCM.op (f x) (f y) = some v := by
  have nd : [x,y].Pairwise (fun i j => i ≠ j) :=
    .cons (fun j m => List.mem_singleton.mp m ▸ ne) (.cons (by intro j m; cases m) .nil)
  have sub : ∀ i ∈ [x,y], i ∈ xs := by
    intro i m
    rcases List.mem_cons.mp m with rfl | m
    · exact mx
    · exact (List.mem_singleton.mp m).symm ▸ my
  obtain ⟨v, _, h, _⟩ := ConcStateWf.worldProduct_subset_exists f nd sub prod
  rw [List.map_cons, List.map_cons, List.map_nil, worldProduct, worldProduct, worldProduct] at h
  change (PCM.op (f y) PCM.unit).bind (PCM.op (f x)) = some v at h
  rw [PCM.op_unit_right] at h
  exact ⟨v, h⟩

private theorem factor_op {ws : List WorldPerm} {w v : WorldPerm}
    (prod : worldProduct ws = some v) (mem : w ∈ ws) : ∃ r, PCM.op w r = some v := by
  induction ws generalizing v with
  | nil => cases mem
  | cons x xs ih =>
    rw [worldProduct] at prod
    obtain ⟨y, tail, op⟩ := option_bind_some prod
    cases mem with
    | head => exact ⟨_, op⟩
    | tail _ m =>
      obtain ⟨_, join⟩ := ih tail m
      obtain ⟨_, _, eq⟩ := PCM.op_assoc_swap join op
      exact ⟨_, eq⟩

theorem map_in {α β : Type} (f : α → β) {xs : List α} {x : α} (h : x ∈ xs) :
    f x ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem thread_factor (sep : g.Separated) (atT : g.threads.find? t = some a) :
    ∃ r, PCM.op a.threadWorld r = some g.threadWorld := by
  apply factor_op sep.threads
  have mem := (SortedMap.find?_eq_some_iff_mem ..).mp atT
  exact map_in (fun x => x.2.threadWorld) mem

theorem pool_member {w : WorldPerm} (pool : g.pools.find? pid = some pe)
    (m : w ∈ pe.worlds) :
    (pid,w) ∈ g.pools.entries.flatMap (fun x => x.2.worlds.map (Prod.mk x.1)) := by
  have mem := (SortedMap.find?_eq_some_iff_mem ..).mp pool
  generalize g.pools.entries = xs at mem ⊢
  induction mem with
  | head =>
    rw [List.flatMap_cons]
    apply List.mem_append_left
    exact map_in (Prod.mk pid) m
  | tail _ _ ih => rw [List.flatMap_cons]; exact List.mem_append_right _ ih

private def poolParts (g : ConcGhost) :=
  g.pools.entries.flatMap (fun x => x.2.worlds.map (Prod.mk x.1))

theorem pool_product (sep : g.Separated) :
    worldProduct ((poolParts g).map Prod.snd) = some g.poolWorld := by
  have erase (xs : List (Nat × PoolEntry)) :
      (xs.flatMap (fun x => x.2.worlds.map (Prod.mk x.1))).map Prod.snd =
        xs.flatMap (fun x => x.2.worlds) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]
      have project (ws : List WorldPerm) : (ws.map (Prod.mk x.1)).map Prod.snd = ws := by
        induction ws with
        | nil => rfl
        | cons _ _ step => rw [List.map_cons, List.map_cons, step]
      rw [project]
  unfold poolParts
  rw [erase]
  exact sep.pools

private theorem pool_factor (sep : g.Separated) {w : WorldPerm}
    (pool : g.pools.find? pid = some pe) (m : w ∈ pe.worlds) :
    ∃ r, PCM.op w r = some g.poolWorld := by
  apply factor_op (pool_product sep)
  have mem : (pid,w) ∈ poolParts g := pool_member pool m
  exact map_in Prod.snd mem

theorem PoolByte.part (h : PoolByte pe l b) :
    ∃ w ∈ pe.worlds, w.lookup (.slot l b) ≠ .empty := by
  rcases h with ⟨rw, present⟩ | ⟨⟨sync, ro⟩, outer | ⟨elem, mem, present⟩⟩
  · rw [PoolEntry.worlds, rw]; exact ⟨_, .head _, present⟩
  · rw [PoolEntry.worlds, ro]; exact ⟨_, .head _, outer⟩
  · rw [PoolEntry.worlds, ro]
    exact ⟨elem.world, .tail _ (map_in RoOwnedElem.world mem), present⟩

theorem exclude_part {w v z : WorldPerm} {key : Key}
    (op : PCM.op w v = some z) (full : PCM.Exclusive (w.lookup key))
    (present : v.lookup key ≠ .empty) : False :=
  present (full _ _ (SortedFinMap.op_lookup op key))

private theorem absent_part {w v z : WorldPerm} {key : Key}
    (op : PCM.op w v = some z) (absent : z.lookup key = .empty) : w.lookup key = .empty := by
  have atKey := SortedFinMap.op_lookup op key
  rw [absent] at atKey
  obtain ⟨_, eq, _⟩ := PCM.op_assoc_left atKey (Perm.op_empty_right (.share .one))
  exact Perm.exclusive_share_one _ _ eq

theorem thread_unique (sep : g.Separated) {key : Key}
    (atT : g.threads.find? t = some a) (atU : g.threads.find? u = some d)
    (full : PCM.Exclusive (a.threadWorld.lookup key))
    (present : d.threadWorld.lookup key ≠ .empty) : t = u := by
  by_cases eq : t = u
  · exact eq
  obtain ⟨_, op⟩ := pair_op (fun x : Nat × ThreadGhost => x.2.threadWorld) sep.threads
    ((SortedMap.find?_eq_some_iff_mem ..).mp atT) ((SortedMap.find?_eq_some_iff_mem ..).mp atU)
    (fun h => eq (congrArg Prod.fst h))
  exact False.elim (exclude_part op full present)

theorem thread_pool_op (sep : g.Separated) {w : WorldPerm}
    (atT : g.threads.find? t = some a) (pool : g.pools.find? pid = some pe)
    (m : w ∈ pe.worlds) : ∃ z, PCM.op a.threadWorld w = some z := by
  obtain ⟨_, left⟩ := thread_factor sep atT
  obtain ⟨_, right⟩ := pool_factor sep pool m
  have total := sep.total
  rw [PCM.op_comm] at left
  obtain ⟨_, op, _⟩ := PCM.op_assoc_right left total
  obtain ⟨_, eq, _⟩ := PCM.op_assoc_left right op
  exact ⟨_, eq⟩

end

section
variable {g : ConcGhost} {t u l b : Nat} {a d : ThreadGhost}

private theorem thread_absent (sep : g.Separated) {key : Key}
    (atT : g.threads.find? t = some a) (empty : g.globalWorld.lookup key = .empty) :
    a.threadWorld.lookup key = .empty := by
  obtain ⟨_, op⟩ := thread_factor sep atT
  exact absent_part op (absent_part sep.total empty)

private theorem not_static_of_excl {w v z : WorldPerm} {key : Key}
    (op : PCM.op w v = some z)
    (full : w.lookup key = .share .one ∨ w.lookup key = .uninit)
    (static : z.lookup key = .empty ∨ z.lookup key = .imm) : False := by
  have atKey := SortedFinMap.op_lookup op key
  have excl : PCM.Exclusive (w.lookup key) := by
    rcases full with h | h <;> rw [h]
    · exact Perm.exclusive_share_one
    · exact Perm.exclusive_uninit
  have hv := excl _ _ atKey
  rw [hv, PCM.op_unit_right] at atKey
  have eq := Option.some.inj atKey
  rcases full with h | h <;> rcases static with s | s <;> rw [h, s] at eq <;> cases eq

theorem thread_global_factor (sep : g.Separated) (atT : g.threads.find? t = some a) :
    ∃ r, PCM.op a.threadWorld r = some g.globalWorld := by
  obtain ⟨_, left⟩ := thread_factor sep atT
  have total := sep.total
  rw [PCM.op_comm] at total
  obtain ⟨_, _, eq⟩ := PCM.op_assoc_swap left total
  exact ⟨_, eq⟩

theorem pool_global_factor (sep : g.Separated) {pid : Nat} {pe : PoolEntry} {w : WorldPerm}
    (pool : g.pools.find? pid = some pe) (m : w ∈ pe.worlds) :
    ∃ r, PCM.op w r = some g.globalWorld := by
  obtain ⟨_, right⟩ := pool_factor sep pool m
  obtain ⟨_, _, eq⟩ := PCM.op_assoc_swap right sep.total
  exact ⟨_, eq⟩

private theorem thread_poolWorld_op (sep : g.Separated) (atT : g.threads.find? t = some a) :
    ∃ z, PCM.op a.threadWorld g.poolWorld = some z := by
  obtain ⟨_, left⟩ := thread_factor sep atT
  rw [PCM.op_comm] at left
  obtain ⟨_, op, _⟩ := PCM.op_assoc_right left sep.total
  exact ⟨_, op⟩

private theorem store_read {h : RawHeap} (sep : g.Separated) (atT : g.threads.find? t = some a)
    (write : StoreByte g a.threadWorld l b) (read : CanRead h g u l b) : t = u := by
  obtain ⟨d, atU, read⟩ := read
  have direct (full : a.threadWorld.lookup (.slot l b) = .share .one ∨
      a.threadWorld.lookup (.slot l b) = .uninit) : t = u := by
    have excl : PCM.Exclusive (a.threadWorld.lookup (.slot l b)) := by
      rcases full with h | h <;> rw [h]
      · exact Perm.exclusive_share_one
      · exact Perm.exclusive_uninit
    rcases read with present | ⟨_, _, stSlot, _⟩ | ⟨_, _, _, pool, _, byte⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, qpool, _, qbyte⟩
    · exact thread_unique sep atT atU excl present
    · obtain ⟨_, op⟩ := thread_global_factor sep atT
      exact False.elim (not_static_of_excl op full stSlot)
    · obtain ⟨_, m, present⟩ := byte.part
      obtain ⟨_, op⟩ := thread_pool_op sep atT pool m
      exact False.elim (exclude_part op excl present)
    · obtain ⟨_, m, present⟩ := qbyte.part
      obtain ⟨_, op⟩ := thread_pool_op sep atT qpool m
      exact False.elim (exclude_part op excl present)
  rcases write with full | uninit | ⟨pid, pe, cap, pool, _, rw, full⟩
  · exact direct (.inl full)
  · exact direct (.inr uninit)
  have member : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds, rw]; exact .head _
  have excl : PCM.Exclusive (pe.rwBytes.lookup (.slot l b)) := by
    rw [full]; exact Perm.exclusive_share_one
  rcases read with present | ⟨_, _, stSlot, _⟩ | ⟨qid, qe, held, other, _, byte⟩ |
      ⟨_, _, _, qid, qe, _, _, _, _, _, held, other, _, byte⟩
  · obtain ⟨_, op⟩ := thread_pool_op sep atU pool member
    rw [PCM.op_comm] at op
    exact False.elim (exclude_part op excl present)
  · obtain ⟨_, op⟩ := pool_global_factor sep pool member
    exact False.elim (not_static_of_excl op (.inl full) stSlot)
  · by_cases same : pid = qid
    · subst qid
      apply thread_unique sep atT atU _ held
      rw [cap]; exact Perm.exclusive_share_one
    obtain ⟨w, m, present⟩ := byte.part
    obtain ⟨_, op⟩ := pair_op Prod.snd (pool_product sep) (pool_member pool member)
      (pool_member other m) (fun h => same (congrArg Prod.fst h))
    exact False.elim (exclude_part op excl present)
  · by_cases same : pid = qid
    · subst qid
      obtain ⟨_, op⟩ := thread_poolWorld_op sep atT
      exact False.elim (exclude_part op (by rw [cap]; exact Perm.exclusive_share_one) held)
    obtain ⟨w, m, present⟩ := byte.part
    obtain ⟨_, op⟩ := pair_op Prod.snd (pool_product sep) (pool_member pool member)
      (pool_member other m) (fun h => same (congrArg Prod.fst h))
    exact False.elim (exclude_part op excl present)

private theorem store_canRead {h : RawHeap} (atT : g.threads.find? t = some a)
    (write : StoreByte g a.threadWorld l b) : CanRead h g t l b := by
  refine ⟨a, atT, ?_⟩
  rcases write with full | uninit | ⟨pid, pe, cap, pool, live, rw, full⟩
  · left; rw [full]; intro h; cases h
  · left; rw [uninit]; intro h; cases h
  right; right; left
  refine ⟨pid, pe, ?_, pool, live, .inl ⟨rw, ?_⟩⟩
  · rw [cap]; intro h; cases h
  · rw [full]; intro h; cases h

/-- At a byte with a writer, any direct reader, static reader, or live pool
borrower is that same thread. No heap validity or execution history is needed. -/
theorem HasWrite.separated {h : RawHeap} (sep : g.Separated) (write : HasWrite g t l b)
    (read : CanRead h g u l b) : t = u := by
  obtain ⟨a, atT, store | ⟨stack, ownKey, _, bytes⟩⟩ := write
  · exact store_read sep atT store read
  rcases bytes b with empty | uninit
  · obtain ⟨d, atU, present | ⟨_, _, _, noBase, noStack⟩ | ⟨_, _, _, pool, _, byte⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, pool, _, byte⟩⟩ := read
    · exact False.elim (present (thread_absent sep atU empty))
    · cases stack
      · have abs := thread_absent sep atT noBase
        exact False.elim (by cases ownKey.symm.trans abs)
      · have abs := thread_absent sep atT noStack
        exact False.elim (by cases ownKey.symm.trans abs)
    · obtain ⟨w, m, present⟩ := byte.part
      obtain ⟨_, op⟩ := pool_factor sep pool m
      have total := sep.total
      rw [PCM.op_comm] at total
      exact False.elim (present (absent_part op (absent_part total empty)))
    · obtain ⟨w, m, present⟩ := byte.part
      obtain ⟨_, op⟩ := pool_factor sep pool m
      have total := sep.total
      rw [PCM.op_comm] at total
      exact False.elim (present (absent_part op (absent_part total empty)))
  exact store_read sep atT (.inr (.inl uninit)) read

/-- Two frees also conflict outside the block, where no read is possible. -/
theorem HasWrite.unique (sep : g.Separated) (left : HasWrite g t l b)
    (right : HasWrite g u l b) : t = u := by
  obtain ⟨a, atT, store | ⟨stack, own⟩⟩ := left
  · exact (right.separated sep (store_canRead (h := RawHeap.mk [] 0 [] []) atT store)).symm
  obtain ⟨d, atU, store | ⟨other, key, _, _⟩⟩ := right
  · exact HasWrite.separated sep ⟨a, atT, .inr ⟨stack, own⟩⟩
      (store_canRead (h := RawHeap.mk [] 0 [] []) atU store)
  by_cases eq : stack = other
  · subst other
    apply thread_unique (key := if stack then .stackFrame l else .baseOwn l) sep atT atU
    · rw [own.1]; exact Perm.exclusive_share_one
    · rw [key]; intro h; cases h
  have empty := thread_absent sep atU own.2.1
  cases stack <;> cases other <;> first | exact False.elim (eq rfl) | cases key.symm.trans empty

end

/-! ## Local transport of causal obligations -/

def ChildDone (s : ConcState) (tid : Nat) : Prop :=
  ∃ t, s.threads.find? tid = some t ∧ t.completed ≠ none

/-- A spawn edge targets an event *on* the child. In particular it cannot
be chained directly to a join performed by a different thread. -/
def SpawnHistory (es : List TraceEvent) (s : ConcState) : Prop :=
  ∀ tid, ChildDone s tid → ∀ (k : Nat) (x : TraceEvent), es[k]? = some x →
    x.action = .spawn tid → ∃ (j : Nat) (y : TraceEvent), es[j]? = some y ∧ k < j ∧ y.tid = tid

section
variable {s s' : ConcState} {es : List TraceEvent} {i tid : Nat} {e : TraceEvent}

private theorem split_last {x : TraceEvent} (get : (es ++ [e])[i]? = some x) :
    es[i]? = some x ∨ (i = es.length ∧ x = e) := by
  have bound := past_lt get
  rw [List.length_append, List.length_cons, List.length_nil] at bound
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with lt | eq
  · rw [List.getElem?_append_left lt] at get
    exact .inl get
  · subst i
    exact .inr ⟨rfl, Option.some.inj (get.symm.trans (last_get es e))⟩

theorem SpawnHistory.step (history : SpawnHistory es s)
    (done : ∀ t, ChildDone s' t → e.action ≠ .spawn t ∧ (e.tid = t ∨ ChildDone s t)) :
    SpawnHistory (es ++ [e]) s' := by
  intro t complete k x atK spawn
  obtain ⟨fresh, actor⟩ := done t complete
  rcases split_last atK with old | ⟨_, rfl⟩
  · rcases actor with same | prior
    · exact ⟨_, e, last_get es e, past_lt old, same⟩
    obtain ⟨j, y, atJ, lt, same⟩ := history t prior k x old spawn
    exact ⟨j, y, past_get atJ [e], lt, same⟩
  exact False.elim (fresh spawn)

theorem AheadOf.join (h : AheadOf es tid i) (history : SpawnHistory es s)
    (done : ChildDone s tid) (join : e.action = .join tid) : Order (es ++ [e]) i i es.length := by
  obtain ⟨k, x, atK, path, why⟩ := h
  apply (path.mono_append [e]).thenHB
  have a := past_get atK [e]
  have z := last_get es e
  rcases why with same | spawn | barrier
  · exact Order.join (past_lt atK) a z (same.symm ▸ join)
  · obtain ⟨j, y, atJ, lt, same⟩ := history tid done k x atK spawn
    have mid := past_get atJ [e]
    exact (Order.spawn lt a mid (same.symm ▸ spawn)).trans
      (Order.join (past_lt atJ) mid z (same.symm ▸ join))
  · exact Order.globalBarrier (past_lt atK) a z (.inl barrier)

end

/-- One past access, one byte. These are lower bounds on the set of
synchronized threads and publications, so no decidability is required. -/
structure HBState where
  thread : Nat → Prop
  released : Nat → Prop
  stamp : AtomicStamp → Prop
  sc : Prop

namespace HBState

def start (actor : Nat) : HBState :=
  ⟨fun t => actor = t, fun _ => False, fun _ => False, False⟩

/-- The actor can import the past through a join, a particular reads-from
edge, SC order, or a global barrier. -/
def incoming (f : HBState) (e : TraceEvent) : Prop :=
  f.thread e.tid ∨ (∃ t, e.action = .join t ∧ f.thread t) ∨
  (∃ stamp rd, atomicRead e.action = some (stamp, rd) ∧ acquires rd = true ∧ f.stamp stamp) ∨
  (isSC e.action = true ∧ f.sc) ∨ e.action = .fence .globalExpedited

/-- Only synchronization events can extend a frontier. A relaxed write
can carry the writer's earlier release fence but cannot release its own past. -/
def advance (f : HBState) (e : TraceEvent) : HBState where
  thread t := f.thread t ∨ e.action = .fence .globalExpedited ∨
    (f.incoming e ∧ (e.tid = t ∨ e.action = .spawn t))
  released t := f.released t ∨ (e.tid = t ∧ releaseFence e.action = true ∧ f.incoming e)
  stamp a := f.stamp a ∨ ∃ wr, atomicWrite e.action = some (a, wr) ∧
    (f.released e.tid ∨ (releases wr = true ∧ f.incoming e))
  sc := f.sc ∨ (scPublish e.action = true ∧ f.incoming e)

structure Sound (f : HBState) (es : List TraceEvent) (i : Nat) : Prop where
  threadHB : ∀ t, f.thread t → AheadOf es t i
  releaseHB : ∀ t, f.released t → ReleasedBy es t i
  stampHB : ∀ a, f.stamp a → StampAhead es a i
  scHB : f.sc → SCAhead es i

section
variable {s : ConcState} {es : List TraceEvent} {i : Nat} {e x : TraceEvent} {f : HBState}

theorem start_sound (es : List TraceEvent) (e : TraceEvent) :
    ((start e.tid).advance e).Sound (es ++ [e]) es.length := by
  have self : Reaches (es ++ [e]) es.length es.length := .inl rfl
  constructor
  · rintro t (same | global | ⟨_, same | spawn⟩)
    · exact ⟨_, e, last_get es e, self, .inl same⟩
    · exact ⟨_, e, last_get es e, self, .inr (.inr global)⟩
    · exact same ▸ self.po
    · exact self.spawn spawn
  · rintro t (old | ⟨same, rel, _⟩)
    · exact False.elim old
    · exact same ▸ self.release rel
  · rintro a (old | ⟨wr, write, fence | ⟨rel, _⟩⟩)
    · exact False.elim old
    · exact False.elim fence
    · exact self.publish write rel
  · rintro (old | ⟨sc, _⟩)
    · exact False.elim old
    · exact self.sc sc

theorem Sound.incoming (h : f.Sound es i) (atI : es[i]? = some x)
    (history : SpawnHistory es s) (joined : ∀ t, e.action = .join t → ChildDone s t)
    (via : f.incoming e) : Order (es ++ [e]) i i es.length := by
  rcases via with po | ⟨t, join, child⟩ | ⟨a, _, read, gain, pub⟩ | ⟨sc, prev⟩ | global
  · exact (h.threadHB _ po).next rfl
  · exact (h.threadHB _ child).join history (joined t join) join
  · exact (h.stampHB a pub).read read gain
  · exact (h.scHB prev).next sc
  · exact Order.globalBarrier (past_lt atI) (past_get atI [e]) (last_get es e) (.inr global)

theorem Sound.advance (h : f.Sound es i) (atI : es[i]? = some x)
    (history : SpawnHistory es s) (joined : ∀ t, e.action = .join t → ChildDone s t) :
    (f.advance e).Sound (es ++ [e]) i := by
  have path (via : f.incoming e) : Reaches (es ++ [e]) i es.length :=
    .inr (h.incoming atI history joined via)
  constructor
  · rintro t (old | global | ⟨via, same | spawn⟩)
    · exact (h.threadHB t old).mono_append [e]
    · exact AheadOf.globalBarrier atI global t
    · exact same ▸ (path via).po
    · exact (path via).spawn spawn
  · rintro t (old | ⟨same, rel, via⟩)
    · exact (h.releaseHB t old).mono_append [e]
    · exact same ▸ (path via).release rel
  · rintro a (old | ⟨wr, write, fence | ⟨rel, via⟩⟩)
    · exact (h.stampHB a old).mono_append [e]
    · exact (h.releaseHB _ fence).publish write
    · exact (path via).publish write rel
  · rintro (old | ⟨sc, via⟩)
    · exact (h.scHB old).mono_append [e]
    · exact (path via).sc sc

end
end HBState

/-! ## Typed steps

For a past read only writers need to be ahead. A past write also orders
every reader, including readers through a pool. A policy can retain more
information, e.g. which fraction carries a read across a subsequent join,
or which publication protects a suspended loan. It sees neither the trace
nor HB. The same policy must work at every step. -/

structure HBState.Covers (f : HBState) (h : RawHeap) (g : ConcGhost) (l b : Nat)
    (past : OrdAccessKind) : Prop where
  writer : ∀ t, HasWrite g t l b → f.thread t
  reader : past = .write → ∀ t, CanRead h g t l b → f.thread t

structure DRFPolicy where
  extra : ConcState → ConcGhost → Nat → Nat → OrdAccessKind → HBState → Prop :=
    fun _ _ _ _ _ _ => True

/-- Distinguish stores from lifetime changes, even though both are
classified as writes by the ordinary conflict relation. -/
def AccessAllowed (h : RawHeap) (g : ConcGhost) (e : ConcEvent) (l b : Nat) (k : OrdAccessKind) : Prop :=
  match k with
  | .read => CanRead h g e.tid l b
  | .write => ∃ a, g.threads.find? e.tid = some a ∧
      match e.action with
      | .free _ stack => OwnsBlock g a.threadWorld l stack
      | _ => StoreByte g a.threadWorld l b

section
variable {h : RawHeap} {e : ConcEvent} {g : ConcGhost} {l b : Nat} {k : OrdAccessKind}

theorem AccessAllowed.write (ok : AccessAllowed h g e l b .write) : HasWrite g e.tid l b := by
  obtain ⟨a, found, allow⟩ := ok
  refine ⟨a, found, ?_⟩
  split at allow
  · exact .inr ⟨_, allow⟩
  · exact .inl allow

theorem AccessAllowed.start (ok : AccessAllowed h g e l b k) (sep : g.Separated) :
    (HBState.start e.tid).Covers h g l b k := by
  cases k with
  | read =>
    exact ⟨fun _ w => (w.separated sep ok).symm, fun h => nomatch h⟩
  | write =>
    exact ⟨fun _ w => ok.write.unique sep w, fun _ _ r => ok.write.separated sep r⟩

theorem HBState.Covers.conflict {f : HBState} {past : OrdAccessKind}
    (cov : f.Covers h g l b past) (ok : AccessAllowed h g e l b k)
    (clash : past = .write ∨ k = .write) : f.thread e.tid := by
  cases k with
  | read => exact cov.reader (clash.resolve_right (fun h => nomatch h)) _ ok
  | write => exact cov.writer _ ok.write

end

/-- A local proof obligation for the typed transition. The sole update
of the frontier is `advance`. In particular a new loan accessible through
a pool cap must be justified for *each* holder of that cap. Fresh locations
have no prior obligations. No condition quantifies over executions. -/
structure DRFStep (p : Prog) (types : ProgTypes) (s : ConcState) (g : ConcGhost)
    (c : SchedChoice) (s' : ConcState) (g' : ConcGhost) (ev : TraceEvent)
    (policy : DRFPolicy := {}) : Prop where
  choice : AdmissibleChoice p s c
  run : ∃ mmio ext limit, stepConc p types mmio ext limit s c = .ok s' ev.toConcEvent
  actor : ev.tid = c.tid
  valid : s'.status = .running →
    ∃ env, Verify.index p = some env ∧ ConcGhost.Valid p types s' env g'
  joined : ∀ t, ev.action = .join t → ChildDone s t
  done : ∀ t, ChildDone s' t → ev.action ≠ .spawn t ∧ (ev.tid = t ∨ ChildDone s t)
  alloc : s.heap.raw.nextLoc ≤ s'.heap.raw.nextLoc
  access : ∀ l b k, actionTouchesByte ev.action l b k →
    l < s.heap.raw.nextLoc ∧ AccessAllowed s.heap.raw g ev l b k
  seed : ∀ l b k, actionTouchesByte ev.action l b k →
    policy.extra s g l b k (HBState.start ev.tid)
  transfer : ∀ l b k (f : HBState), l < s.heap.raw.nextLoc →
    f.Covers s.heap.raw g l b k → policy.extra s g l b k f →
    (f.advance ev).Covers s'.heap.raw g' l b k ∧ policy.extra s' g' l b k (f.advance ev)

section
variable {p types s g c s' g' ev policy l b}
  (move : DRFStep p types s g c s' g' ev policy)
include move

theorem DRFStep.read (touch : actionTouchesByte ev.action l b .read) :
    CanRead s.heap.raw g ev.tid l b :=
  (move.access l b .read touch).2

theorem DRFStep.write (touch : actionTouchesByte ev.action l b .write) :
    HasWrite g ev.tid l b :=
  (move.access l b .write touch).2.write

end

/-- The ghost at every running endpoint is the one used by the next step.
A terminal endpoint needs no new running-state model. -/
inductive DRFTrace (p : Prog) (types : ProgTypes) (policy : DRFPolicy) :
    List TraceEvent → ConcState → ConcGhost → Prop where
  | init {s g env} (verified : verifyProg p = .ok ()) (collected : collectProgTypes p = some types)
      (index : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g) :
      DRFTrace p types policy [] s g
  | snoc {es s g c s' g' ev} (prior : DRFTrace p types policy es s g)
      (step : DRFStep p types s g c s' g' ev policy) :
      DRFTrace p types policy (es ++ [ev]) s' g'

structure DRFInv (p : Prog) (types : ProgTypes) (policy : DRFPolicy)
    (es : List TraceEvent) (s : ConcState) (g : ConcGhost) : Prop where
  valid : s.status = .running →
    ∃ env, Verify.index p = some env ∧ ConcGhost.Valid p types s env g
  history : SpawnHistory es s
  frontier : ∀ (i : Nat) (x : TraceEvent) l b k, es[i]? = some x →
    actionTouchesByte x.action l b k → l < s.heap.raw.nextLoc ∧
      ∃ f : HBState, f.Sound es i ∧ f.Covers s.heap.raw g l b k ∧ policy.extra s g l b k f
  drf : TraceDRF es

namespace DRFInv
variable {p : Prog} {types : ProgTypes} {policy : DRFPolicy}
  {es : List TraceEvent} {s s' : ConcState} {g g' : ConcGhost} {c : SchedChoice} {ev : TraceEvent}

theorem init {env} (index : Verify.index p = some env)
    (valid : ConcGhost.Valid p types s env g) : DRFInv p types policy [] s g := by
  refine ⟨fun _ => ⟨env, index, valid⟩, ?_, ?_, ?_⟩
  · intro _ _ _ _ get; cases get
  · intro _ _ _ _ _ get; cases get
  · intro i _ _ _ _ _ _ get
    rw [eventAt] at get
    cases get

/-- For old indices the step transports a witness. For the new index
separation puts all conflicting permissions on the actor before transport. -/
theorem step (inv : DRFInv p types policy es s g)
    (move : DRFStep p types s g c s' g' ev policy) :
    DRFInv p types policy (es ++ [ev]) s' g' := by
  refine ⟨move.valid, inv.history.step move.done, ?_, inv.drf.snoc ?_⟩
  · intro i x l b k get touch
    rcases split_last get with old | ⟨rfl, rfl⟩
    · obtain ⟨bound, f, sound, cov, extra⟩ := inv.frontier i x l b k old touch
      exact ⟨Nat.lt_of_lt_of_le bound move.alloc, f.advance ev,
        sound.advance old inv.history move.joined, move.transfer l b k f bound cov extra⟩
    · obtain ⟨_, _, valid⟩ := inv.valid move.choice.1
      obtain ⟨bound, ok⟩ := move.access l b k touch
      exact ⟨Nat.lt_of_lt_of_le bound move.alloc, _, HBState.start_sound es _,
        move.transfer l b k _ bound (ok.start valid.separated) (move.seed l b k touch)⟩
  · rintro i _ x l b get ⟨past, now, first, last, clash⟩
    rw [eventAt] at get
    obtain ⟨_, f, sound, cov, _⟩ := inv.frontier i x l b past get first
    have actor := cov.conflict (move.access l b now last).2 clash
    exact .inl ((sound.threadHB _ actor).next rfl)

end DRFInv

theorem DRFTrace.invariant {p types policy es s g} (trace : DRFTrace p types policy es s g) :
    DRFInv p types policy es s g := by
  induction trace with
  | init _ _ index valid => exact .init index valid
  | snoc _ move ih => exact ih.step move

/-- Typed non-interference for every finite ghost-tracked schedule. -/
theorem conc_typed_drf_wf {p types policy es s g} (trace : DRFTrace p types policy es s g) :
    Conc.TraceDRF es :=
  trace.invariant.drf

/-! ## Deterministic schedules -/

namespace Det

/-- The same syntactic tests as the program scan, restricted to a continuation. -/
def Safe (e : Expr) : Prop :=
  Prog.uses Prog.Feature.io e = false ∧
  Prog.uses Prog.Feature.mmio e = false ∧
  Prog.uses Prog.Feature.atomics e = false ∧
  Prog.uses Prog.Feature.addr e = false

theorem safe_body {p : Prog} (det : DetProg p) {f} (mem : f ∈ p.funcs) : Safe f.body := by
  have off {xs : List Func} {test : Func → Bool}
      (no : xs.any test = false) (hit : f ∈ xs) : test f = false := by
    induction xs with
    | nil => cases hit
    | cons a xs ih =>
      rw [List.any_cons, Bool.or_eq_false_iff] at no
      cases hit with
      | head => exact no.1
      | tail _ m => exact ih no.2 m
  obtain ⟨_, _, io, mm, atom, _, _, addr⟩ := det
  exact ⟨off io mem, off mm mem, off atom mem, off addr mem⟩

/-- Only the current actor's request needs space. -/
def Enabled (p : Prog) (s : ConcState) (c : SchedChoice) : Prop :=
  DetChoice c ∧ AdmissibleChoice p s c ∧
    ∀ t, s.threads.find? c.tid = some t → AllocFit p.wordWidth s t

def Run (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState)
    (c : SchedChoice) := stepConc p types zeroMmio noExtern limit s c

/-- Unary type safety along the selected schedules. No comparison of
schedules or of different machine states occurs in this invariant. -/
structure Model (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState) : Prop where
  valid : ∃ env g, Verify.index p = some env ∧ ConcGhost.Valid p types s env g ∧ HandleTree s g
  status : s.status ≠ .stuck
  safe : ∀ i t, s.threads.find? i = some t → Safe t.expr
  phases : s.heap.phases = {}
  io : s.heap.ioLog = []
  mmio : s.heap.mmioLog = []
  origins : s.heap.fieldOrigins = .empty
  /-- Bump allocation never recycles even a dead address. -/
  unique : ∀ a ∈ s.heap.raw.blocks, ∀ b ∈ s.heap.raw.blocks, ∀ w,
    a.baseAddr ≤ w → w < a.baseAddr + a.size →
    b.baseAddr ≤ w → w < b.baseAddr + b.size → a.loc = b.loc
  progress : ∀ c, Enabled p s c → Clean (Run p types limit s c)

inductive Path (p : Prog) (types : ProgTypes) (limit : Nat) (s : ConcState) : ConcState → Prop
  | here : Path p types limit s s
  | next {x y c e} : Path p types limit s x → Enabled p x c →
      Run p types limit x c = .ok y e → Path p types limit s y

end Det

/-- The return instruction leaves the completing thread in the table.
Retain its bottom-frame refinement, including across tail calls. -/
def MainReturn (p : Prog) (s : ConcState) : Prop :=
  ∀ vs, s.status = .halted vs →
    ∃ t f i root, s.threads.find? 0 = some t ∧ t.completed = some vs ∧
      p.lookupFunc? t.funcId = some f ∧ StackRetWf p 0 (RetSpec.ofFunc f i) root []

structure DetState (p : Prog) (types : ProgTypes) where
  state : ConcState
  limit : Nat
  program : DetProg p
  collected : collectProgTypes p = some types
  returned : MainReturn p state
  invariant : ∀ t, Det.Path p types limit state t → Det.Model p types limit t

namespace DetState
variable {p types} (s : DetState p types)

theorem model : Det.Model p types s.limit s.state := s.invariant _ .here

def advance {c y e} (enabled : Det.Enabled p s.state c)
    (run : Det.Run p types s.limit s.state c = .ok y e) (ret : MainReturn p y) : DetState p types where
  state := y
  limit := s.limit
  program := s.program
  collected := s.collected
  returned := ret
  invariant z path := by
    apply s.invariant
    induction path with
    | here => exact .next .here enabled run
    | next _ en step ih => exact .next ih en step

end DetState

def DetStep (p : Prog) (types : ProgTypes) (s : DetState p types) (e : ConcEvent)
    (t : DetState p types) : Prop :=
  s.limit = t.limit ∧ ∃ c, Det.Enabled p s.state c ∧
    Det.Run p types s.limit s.state c = .ok t.state e


namespace Det

/-- A relation on a component and its three pointwise change-of-name laws.
In particular, none of the maps below require equality of functions. -/
structure Ren (α : Type) where
  rel : Naming → α → α → Prop
  refl : ∀ a, rel .id a a
  symm : ∀ {η a b}, rel η a b → rel η.symm b a
  comp : ∀ {η θ a b c}, rel η a b → rel θ b c → rel (θ.comp η) a c

namespace Ren
variable {α β : Type}

def fixed (f : α → β) : Ren α where
  rel _ a b := f a = f b
  refl _ := rfl
  symm h := h.symm
  comp h k := h.trans k

def pull (f : α → β) (r : Ren β) : Ren α where
  rel η a b := r.rel η (f a) (f b)
  refl a := r.refl (f a)
  symm h := r.symm h
  comp h k := r.comp h k

def both (r s : Ren α) : Ren α where
  rel η a b := r.rel η a b ∧ s.rel η a b
  refl a := ⟨r.refl a, s.refl a⟩
  symm h := ⟨r.symm h.1, s.symm h.2⟩
  comp h k := ⟨r.comp h.1 k.1, s.comp h.2 k.2⟩

def opt (r : Ren α) : Ren (Option α) where
  rel η := Option.Rel (r.rel η)
  refl a := by cases a with
               | none => exact .none
               | some a => exact .some (r.refl a)
  symm h := by cases h with
               | none => exact .none
               | some h => exact .some (r.symm h)
  comp h k := by
    cases h with
    | none => cases k; exact .none
    | some h => cases k with | some k => exact .some (r.comp h k)

def seq (r : Ren α) : Ren (List α) where
  rel η := ListMatches (r.rel η)
  refl a := by
    induction a with
    | nil => trivial
    | cons x _ ih => exact ⟨r.refl x, ih⟩
  symm := by
    intro η a b h
    induction a generalizing b with
    | nil => cases b <;> exact h
    | cons _ _ ih =>
      cases b with
      | nil => cases h
      | cons => exact ⟨r.symm h.1, ih h.2⟩
  comp := by
    intro η θ a b c h k
    induction a generalizing b c with
    | nil => cases b <;> cases c <;> first | trivial | cases h | cases k
    | cons _ _ ih =>
      cases b with
      | nil => cases h
      | cons =>
        cases c with
        | nil => cases k
        | cons => exact ⟨r.comp h.1 k.1, ih h.2 k.2⟩

def each (r : β → Ren α) : Ren α where
  rel η a b := ∀ i, (r i).rel η a b
  refl a i := (r i).refl a
  symm h i := (r i).symm (h i)
  comp h k i := (r i).comp (h i) (k i)

def axis (tid : Bool) (η : Naming) := if tid then η.tidIso else η.locIso

def key (tid : Bool) (f : α → Nat) : Ren α where
  rel η a b := (axis tid η).fwd (f a) = f b
  refl a := by cases tid <;> rfl
  symm := by
    intro η a b h
    rw [← h]
    cases tid
    · exact η.locIso.left_inv _
    · exact η.tidIso.left_inv _
  comp := by
    intro η θ a b c h k
    rw [← k, ← h]
    cases tid <;> rfl

def table (tid : Bool) (get : α → Nat → β) (r : Ren β) : Ren α where
  rel η a b := ∀ i, r.rel η (get a i) (get b ((axis tid η).fwd i))
  refl a i := by cases tid <;> exact r.refl _
  symm := by
    intro η a b h i
    have e := r.symm (h ((axis tid η.symm).fwd i))
    have inv : (axis tid η).fwd ((axis tid η.symm).fwd i) = i := by
      cases tid
      · exact η.locIso.right_inv _
      · exact η.tidIso.right_inv _
    rw [inv] at e
    exact e
  comp := by
    intro η θ a b c h k i
    cases tid <;> exact r.comp (h i) (k _)

def val : Ren RawVal where
  rel η a b := η.mapVal a = b
  refl := Naming.mapVal_id
  symm := by rintro η a _ rfl; exact η.mapVal_inv a
  comp := by rintro η θ a _ _ rfl rfl; exact θ.mapVal_comp η a

/-- Map a thread word via its natural value. A bijection into an out-of-range
name cannot fabricate a truncated handle. -/
def word : Ren RawVal where
  rel η a b := match a, b with
    | .word x, .word y => η.tidIso.fwd x.toNat = y.toNat
    | .word _, _ | _, .word _ => False
    | _, _ => val.rel η a b
  refl a := by cases a <;> rfl
  symm := by
    intro η a b h
    cases a <;> cases b <;> first | contradiction | exact val.symm h |
      exact (key true UInt64.toNat).symm h
  comp := by
    intro η θ a b c h k
    cases a <;> cases b <;> cases c <;> first | contradiction | exact val.comp h k |
      exact (key true UInt64.toNat).comp h k

def view : Ren View := table false (fun v l => (l,v))
  (each fun i : Nat => fixed fun lv => lv.2.get (lv.1,i))

def deps {α : Type} (get : α → VReg → View) (stack : α → List (List View)) :=
  both (each fun r => pull (fun a => get a r) view) (pull stack view.seq.seq)

def hw : Ren (List (Loc × Nat)) := (both (key false Prod.fst) (fixed Prod.snd)).seq

def regs (types : ProgTypes) (fid : α → FuncId) (env : α → RegEnv) : Ren α :=
  each fun fn : FuncId => each fun r : VReg =>
    let isTid := ((types.get fn).bind (·.valTy r)).any ValTy.isThreadId
    pull (fun a => if fid a = fn then (env a).find? r else none)
      (if isTid then word else val).opt

def frame (types : ProgTypes) : Ren ConcFrame :=
  both (fixed fun f => (f.funcId, f.frameId, f.joins, f.joinLoops, f.loopTarget, f.outVals, f.next)) <|
  both (regs types (·.funcId) (·.regs)) <|
  both (pull (·.hwStack) hw) <|
  both (pull (·.savedAcq) view) (deps (·.savedDeps.get) (·.savedDeps.stack))

def returnedVals (flags : List Bool) : Ren (List RawVal) :=
  if flags.any id then
    both (fixed List.length) (each fun i : Nat =>
      pull (fun vs => vs[i]?) (if flags[i]?.getD false then word else val).opt)
  else val.seq

def completed (p : Prog) : Ren ThreadState :=
  each fun fn : FuncId =>
    let flags := ((p.lookupFunc? fn).map (fun f => f.retVals.map ValTy.isThreadId)).getD []
    pull (fun t => if t.funcId = fn then t.completed else none) (returnedVals flags).opt

def thread (p : Prog) (types : ProgTypes) : Ren ThreadState :=
  both (completed p) <|
  both (fixed fun t => (t.funcId, t.frameId, t.nextFrameId, t.expr, t.joins, t.joinLoops,
    t.loopTarget, t.stackUsed, t.joined)) <|
  both (key true (·.tid)) <|
  both (regs types (·.funcId) (·.regs)) <|
  both (pull (·.hwStack) hw) <|
  both (pull (·.callStack) (frame types).seq) <|
  both (pull (·.curView) view) <|
  both (pull (·.acqView) view) <|
  both (pull (·.relView) view) <|
  deps (·.deps.get) (·.deps.stack)

end Ren
end Det

namespace Det

def channel (h : ViewHeap) (l i : Nat) := h.msgs.filter (fun m => m.covers l i)

namespace Ren

def block : Ren AllocBlock :=
  both (key false (·.loc)) (fixed fun b =>
    (b.size, b.align, b.isStatic, b.isStack, b.alive, b.bytes))

def message : Ren MemMsg :=
  both (key false (·.loc)) <| both (key true (·.tid)) <|
  both (pull (·.relView) view) (fixed fun m => (m.off,m.bytes,m.ts,m.isAtomic,m.phaseId))

def origin : Ren SlotOrigin :=
  both (pull (·.originView) view) (fixed fun o => (o.targetPool,o.packPid,o.slotIdx))

/-- Per-byte projections retain the order of every overlapping pair,
including partially overlapping messages of different widths. -/
def heap : Ren ViewHeap :=
  both (fixed fun h => (h.raw.codeAddrs,h.raw.nextLoc,h.phases,h.ioLog,h.mmioLog)) <|
  both (each fun id => pull (fun h => h.raw.staticLocs.lookup id) (key false (fun l => l)).opt) <|
  both (table false (·.raw.getBlock) block.opt) <|
  both (pull (·.scFenceView) view) <|
  both (pull (·.scLoc) view) <|
  each fun i => both (table false (fun h l => h.sliceInit.find? (l,i)) view.opt) <|
    both (table false (fun h l => h.fieldOrigins.find? (l,i)) origin.opt)
      (table false (fun h l => channel h l i) message.seq)

def control : ConcStatus → ConcStatus
  | .halted _ => .halted []
  | a => a

/-- The returned vector is observed at thread zero, using its actual
function signature. Only the discriminant and exit code live here. -/
def snapshot (p : Prog) (types : ProgTypes) : Ren ConcState :=
  both (fixed (fun s => control s.status)) <|
  both (table true (·.threads.find?) (thread p types).opt) <|
  both (fixed (·.nextTid)) (pull (·.heap) heap)
end Ren

variable {p types} {s t x y : DetState p types} {c : SchedChoice} {e : ConcEvent}

def Move (s : DetState p types) (c : SchedChoice) (x : DetState p types) :=
  s.limit = x.limit ∧ Enabled p s.state c ∧
  ∃ e, Run p types s.limit s.state c = .ok x.state e

theorem Move.unique (a : Move s c x) (b : Move s c y) : x = y := by
  obtain ⟨lx, _, _, h⟩ := a
  obtain ⟨ly, _, _, k⟩ := b
  have eq := (StepResult.ok.inj (h.symm.trans k)).1
  have lim := lx.symm.trans ly
  cases x; cases y; cases eq; cases lim; rfl

inductive Eval : DetState p types → List SchedChoice → DetState p types → Prop
  | nil {s : DetState p types} : Eval s [] s
  | cons {s t x : DetState p types} {c : SchedChoice} {cs} : Move s c t → Eval t cs x → Eval s (c :: cs) x

def rename (η : Naming) (c : SchedChoice) := {c with tid := η.tidIso.fwd c.tid}

theorem names_inv (η : Naming) (cs : List SchedChoice) :
    (cs.map (rename η)).map (rename η.symm) = cs := by
  induction cs with
  | nil => rfl
  | cons c _ ih =>
    rw [List.map_cons, List.map_cons, ih]
    exact congrArg (fun i => {c with tid := i} :: _) (η.tidIso.left_inv c.tid)

theorem names_comp (θ η : Naming) (cs : List SchedChoice) :
    (cs.map (rename η)).map (rename θ) = cs.map (rename (θ.comp η)) := by
  induction cs with
  | nil => rfl
  | cons c _ ih => rw [List.map_cons, List.map_cons, List.map_cons, ih]; rfl

/-- Compare the partial functions from schedules to full machine snapshots.
The empty schedule observes the current state. -/
def Tests (η : Naming) (s t : DetState p types) : Prop :=
  ∀ cs x, Eval s cs x → ∃ y, Eval t (cs.map (rename η)) y ∧
    (Ren.snapshot p types).rel η x.state y.state

theorem Tests.refl (s : DetState p types) : Tests .id s s := by
  intro cs x path
  have eq : cs.map (rename .id) = cs := by
    clear path
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.map_cons, ih]; rfl
  rw [eq]
  exact ⟨x,path,(Ren.snapshot p types).refl _⟩

theorem Tests.comp {η θ} (h : Tests η s t) (k : Tests θ t x) : Tests (θ.comp η) s x := by
  intro cs a path
  obtain ⟨b, q, ab⟩ := h cs a path
  obtain ⟨d, r, bd⟩ := k _ b q
  exact ⟨d, names_comp θ η cs ▸ r, (Ren.snapshot p types).comp ab bd⟩

theorem Tests.tail {η} (h : Tests η s t) (a : Move s c x) (b : Move t (rename η c) y) :
    Tests η x y := by
  intro cs z path
  obtain ⟨w, q, rel⟩ := h _ _ (.cons a path)
  cases q with
  | cons first rest =>
    cases b.unique first
    exact ⟨w,rest,rel⟩

end Det

/-- A fixed naming works for the state and every finite continuation.
In particular names not yet used by a thread can be left fixed. -/
structure ConcNamingSim (p : Prog) (types : ProgTypes) (η : Naming)
    (s t : DetState p types) : Prop where
  main : η.tidIso.fwd 0 = 0
  forward : Det.Tests η s t
  backward : Det.Tests η.symm t s

theorem ConcNamingSim.current {p types η s t} (sim : ConcNamingSim p types η s t) :
    (Det.Ren.snapshot p types).rel η s.state t.state := by
  obtain ⟨_, path, seen⟩ := sim.forward [] _ .nil
  cases path
  exact seen

theorem concNamingSim_simulation (p types) :
    Conc.Simulation (DetStep p types) (ConcNamingSim p types) where
  refl s := ⟨rfl, .refl s, .refl s⟩
  symm := by
    intro η s t h
    exact ⟨(congrArg η.tidIso.inv h.main.symm).trans (η.tidIso.left_inv _), h.backward, h.forward⟩
  comp := by
    intro η θ s t u h k
    exact ⟨(congrArg θ.tidIso.fwd h.main).trans k.main,
      h.forward.comp k.forward, k.backward.comp h.backward⟩
  transfer := by
    rintro η s t e x h ⟨lim,c,en,run⟩
    have a : Det.Move s c x := ⟨lim,en,e,run⟩
    obtain ⟨y,path,_⟩ := h.forward [c] x (.cons a .nil)
    cases path with
    | cons b tail =>
      cases tail
      have back : Det.rename η.symm (Det.rename η c) = c :=
        congrArg (fun i => {c with tid := i}) (η.tidIso.left_inv _)
      obtain ⟨d, step⟩ := b.2.2
      exact ⟨d,y,η,⟨b.1,_,b.2.1,step⟩,h.main,h.forward.tail a b,
        h.backward.tail b (back.symm ▸ a)⟩

theorem MainObservable.flags {p f i root} (obs : MainObservable p)
    (ret : StackRetWf p 0 (RetSpec.ofFunc f i) root []) :
    (f.retVals.map ValTy.isThreadId).any id = false := by
  obtain ⟨main,lookup,_,clean⟩ := obs
  have mask : f.retVals.map ValTy.isThreadId = root.vals.map ValTy.isThreadId := ret.1.2.1
  rw [mask,(ret.2.1 rfl main lookup).1]
  generalize main.retVals = vs at clean ⊢
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.any_cons,clean v (.head _),ih (fun _ m => clean _ (.tail _ m))]
    rfl

theorem ConcNamingSim.halted {p types η s t vs ws} (sim : ConcNamingSim p types η s t)
    (left : s.state.status = .halted vs) (right : t.state.status = .halted ws) :
    vs.map η.mapVal = ws := by
  obtain ⟨a,f,i,root,find,done,lookup,ret⟩ := s.returned _ left
  obtain ⟨b,_,_,_,find',done',_⟩ := t.returned _ right
  have rel : Option.Rel (Det.Ren.thread p types |>.rel η)
      (s.state.threads.find? 0) (t.state.threads.find? (η.tidIso.fwd 0)) := sim.current.2.1 0
  rw [find,sim.main,find'] at rel
  cases rel with
  | some h =>
    have fid : a.funcId = b.funcId := congrArg Prod.fst h.2.1
    have cmp := h.1 a.funcId
    dsimp only [Det.Ren.returnedVals,Det.Ren.pull] at cmp
    rw [lookup,ite_eq_left rfl,ite_eq_left fid.symm,done,done'] at cmp
    dsimp only [Option.map,Option.getD] at cmp
    rw [ite_eq_right (fun k => Bool.noConfusion ((s.program.2.1.flags ret).symm.trans k))] at cmp
    cases cmp with
    | some vals =>
      clear left right done done'
      induction vs generalizing ws with
      | nil => cases ws <;> first | rfl | cases vals
      | cons x xs ih =>
        cases ws with
        | nil => cases vals
        | cons y ys => rw [List.map_cons,show η.mapVal x = y from vals.1, ih vals.2]

theorem concNamingSim_observations (p types) :
    Conc.TerminalObservations (DetStep p types) (ConcNamingSim p types)
      (fun s => s.state.outcome) where
  terminal := by
    rintro s o e t obs ⟨_,c,en,_⟩
    unfold ConcState.outcome at obs
    rw [en.2.1.1] at obs
    contradiction
  respects := by
    intro η s t a b sim ha hb
    have ctrl : Det.Ren.control s.state.status = Det.Ren.control t.state.status := sim.current.1
    unfold ConcState.outcome at ha hb
    rw [s.model.io,s.model.mmio] at ha
    rw [t.model.io,t.model.mmio] at hb
    cases left : s.state.status <;> rw [left] at ctrl ha <;> try contradiction
    all_goals
      cases right : t.state.status <;> rw [right] at ctrl hb <;>
        try contradiction
    all_goals
      cases Option.some.inj ha
      cases Option.some.inj hb
      first
      | exact congrArg (fun vs => ConcOutcome.halted vs [] []) (sim.halted left right)
      | cases ctrl; rfl

namespace Det

/-- The current dynamic bytes are determined by the byte channels and
consistency. Static images, on the other hand, have no messages. -/
def shape (b : AllocBlock) : AllocBlock :=
  if b.isStatic then b else {b with bytes := []}

def blockAt (h : ViewHeap) (k : Loc) := (h.raw.getBlock k).map shape

theorem shape_fields (a : AllocBlock) :
    (shape a).baseAddr = a.baseAddr ∧ (shape a).size = a.size ∧
    (shape a).isStatic = a.isStatic ∧ (shape a).alive = a.alive ∧
    (shape a).loc = a.loc ∧ (a.isStatic = true → shape a = a) := by
  unfold shape
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by intros; first | rfl | contradiction⟩

theorem member_block {ww : WordWidth} {h : RawHeap} (wf : h.wellFormed ww = true)
    {a : AllocBlock} (m : a ∈ h.blocks) : h.getBlock a.loc = some a := by
  obtain ⟨bs,n,st,code⟩ := h
  induction bs with
  | nil => cases m
  | cons b bs ih =>
    obtain ⟨_,_,_,_,apart,tail⟩ := (ViewHeap.valid_cons).mp wf
    rw [show (RawHeap.mk (b::bs) n st code).getBlock a.loc =
      if b.loc = a.loc then some b else (RawHeap.mk bs n st code).getBlock a.loc from
        ViewHeap.block_cons _ _ _]
    cases m with
    | head => rw [ite_eq_left rfl]
    | tail _ mem =>
      have ne := (Bool.and_eq_true_iff.mp (apart a mem)).1
      rw [ite_eq_right (show b.loc ≠ a.loc from fun eq => by
        rw [eq] at ne; exact Bool.noConfusion (show false = true by
          unfold bne at ne; rw [show (a.loc == a.loc) = true from Nat.beq_refl _] at ne; exact ne))]
      exact ih tail mem

theorem channel_read (ms : List MemMsg) (l i t : Nat) :
    ViewHeap.readMsgByte (ms.filter fun m => m.covers l i) l i t =
      ViewHeap.readMsgByte ms l i t := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filter_cons,ViewHeap.readMsgByte]
    split
    · rw [ViewHeap.readMsgByte,ih]
    · rename_i h
      rw [ite_eq_right (fun k => h k.1),ih]

theorem channel_max (ms : List MemMsg) (l i : Nat) :
    (historyView (ms.filter fun m => m.covers l i)).get (l,i) =
      (historyView ms).get (l,i) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.filter_cons,historyView_cons,View.get_join]
    split
    · rw [historyView_cons,View.get_join,ih]
    · rename_i h
      have out : m.stamp.get (l,i) = 0 := by
        apply View.get_range_out
        intro j lo hi eq
        cases eq
        exact h (MemMsg.covers_iff.mpr ⟨rfl,lo,hi⟩)
      rw [out,Nat.max_zero,ih]

theorem max_eq {h g : ViewHeap} {l i} (eq : channel h l i = channel g l i) :
    h.maxTs l i = g.maxTs l i :=
  (channel_max h.msgs l i).symm.trans
    ((congrArg (fun ms => (historyView ms).get (l,i)) eq).trans (channel_max g.msgs l i))

theorem byte_eq {h g : ViewHeap} {l i} (eq : channel h l i = channel g l i) (t) :
    ViewHeap.readMsgByte h.msgs l i t = ViewHeap.readMsgByte g.msgs l i t :=
  (channel_read h.msgs l i t).symm.trans
    ((congrArg (fun ms => ViewHeap.readMsgByte ms l i t) eq).trans (channel_read g.msgs l i t))

/-- Equality of the concrete state with message order observed at each byte. -/
structure Same (s r : ConcState) : Prop where
  threads : s.threads = r.threads
  status : s.status = r.status
  tid : s.nextTid = r.nextTid
  addr : s.nextAddr = r.nextAddr
  next : s.heap.raw.nextLoc = r.heap.raw.nextLoc
  static : s.heap.raw.staticLocs = r.heap.raw.staticLocs
  code : s.heap.raw.codeAddrs = r.heap.raw.codeAddrs
  blocks : ∀ l, blockAt s.heap l = blockAt r.heap l
  msgs : ∀ l i, channel s.heap l i = channel r.heap l i
  slices : s.heap.sliceInit = r.heap.sliceInit
  fence : s.heap.scFenceView = r.heap.scFenceView
  sc : s.heap.scLoc = r.heap.scLoc
  caps : s.caps = r.caps

theorem Same.symm {s r} (h : Same s r) : Same r s :=
  ⟨h.threads.symm,h.status.symm,h.tid.symm,h.addr.symm,h.next.symm,h.static.symm,
    h.code.symm,fun i => (h.blocks i).symm,fun i j => (h.msgs i j).symm,
    h.slices.symm,h.fence.symm,h.sc.symm,h.caps.symm⟩

variable {p types limit} {s r : ConcState}

theorem Model.ok (m : Model p types limit s) : s.heap.Consistent p.wordWidth := by
  obtain ⟨_,g,_,valid,_⟩ := m.valid
  exact (valid.heap _ (packLogExt_refl g.log) valid.history).consistent

private theorem padded_ge (n a : Nat) (pos : 0 < a) : n ≤ paddedStackBytes n a := by
  have lt := Nat.lt_mul_div_succ (n+a-1) pos
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm] at lt
  have bound : 1 ≤ n+a := Nat.le_trans pos (Nat.le_add_left _ _)
  exact Nat.le_of_add_le_add_right
    ((Nat.sub_add_cancel bound) ▸ (show n+a-1+1 ≤ paddedStackBytes n a + a from lt))

theorem water_bound (bs : List AllocBlock) (start : Nat) :
    let high := bs.foldl (fun n b => max n (b.baseAddr + b.size)) start
    start ≤ high ∧ ∀ b ∈ bs, b.baseAddr + b.size ≤ high := by
  induction bs generalizing start with
  | nil => exact ⟨Nat.le_refl _,fun _ m => nomatch m⟩
  | cons b bs ih =>
    obtain ⟨le,upper⟩ := ih (max start (b.baseAddr + b.size))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) le,?_⟩
    intro a m
    cases m with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) le
    | tail _ hit => exact upper _ hit

/-- Bump placement needs no separate success hypothesis. The high water
mark dominates all old blocks, including the dead ones. -/
theorem Model.vacant (m : Model p types limit s) (n a : Nat) (pow : Verify.pow2 a = true)
    (room : paddedStackBytes s.nextAddr a + n < p.wordWidth.maxAddr) :
    ∃ l h, s.heap.allocBlock p.wordWidth (paddedStackBytes s.nextAddr a) n a false = some (l,h) := by
  obtain ⟨_,g,_,valid,_⟩ := m.valid
  have sat := valid.heap _ (packLogExt_refl g.log) valid.history
  have pos : 0 < a := Nat.pos_of_ne_zero fun eq => by
    subst a; exact Bool.noConfusion (show false = true from pow)
  have above := padded_ge s.nextAddr a pos
  have fresh : s.heap.raw.getBlock s.heap.raw.nextLoc = none := by
    cases hit : s.heap.raw.getBlock s.heap.raw.nextLoc with
    | none => rfl
    | some b =>
      obtain ⟨eq,mem⟩ := ViewHeap.located hit
      have lt := (ViewHeap.valid_mem m.ok.geometry mem).1
      rw [eq] at lt
      exact False.elim (Nat.lt_irrefl _ lt)
  suffices (s.heap.allocBlock p.wordWidth (paddedStackBytes s.nextAddr a) n a false).isSome = true by
    cases hit : s.heap.allocBlock p.wordWidth (paddedStackBytes s.nextAddr a) n a false with
    | none => rw [hit] at this; contradiction
    | some pair => exact ⟨_,_,rfl⟩
  unfold ViewHeap.allocBlock RawHeap.allocBlock
  split
  · rfl
  rename_i fail
  apply False.elim
  apply fail
  refine ⟨fresh,Nat.lt_of_lt_of_le sat.positive above,pos,Nat.mul_mod_left _ _,room,?_⟩
  apply (ViewHeap.all_iff).mpr
  intro b mem
  have le := Nat.le_trans ((water_bound s.heap.raw.blocks 0).2 b mem) (Nat.le_trans sat.water above)
  rw [decide_eq_true le,Bool.or_true]

theorem Same.raw (h : Same s r) (ms : Model p types limit s)
    (mr : Model p types limit r) (l) : s.heap.raw.getBlock l = r.heap.raw.getBlock l := by
  have eq := h.blocks l
  unfold blockAt at eq
  cases a : s.heap.raw.getBlock l <;> cases b : r.heap.raw.getBlock l <;>
    rw [a,b] at eq <;> try cases eq <;> rfl
  rename_i x y
  have same : shape x = shape y := Option.some.inj eq
  obtain ⟨_,sx,dx,_,_,st⟩ := shape_fields x
  obtain ⟨_,sy,dy,_,_,st'⟩ := shape_fields y
  rw [same] at sx dx
  have dyn := dx.symm.trans dy
  cases d : x.isStatic with
  | true => rw [← st d, ← st' (dyn.symm.trans d), same]
  | false =>
    have d' := dyn.symm.trans d
    have len := (ViewHeap.valid_mem ms.ok.geometry (ViewHeap.located a).2).2
    have len' := (ViewHeap.valid_mem mr.ok.geometry (ViewHeap.located b).2).2
    have bytes : x.bytes = y.bytes := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < x.size
      · rw [← ViewHeap.atIndex,← ViewHeap.atIndex,ms.ok.coherent l _ a d i hi,
          mr.ok.coherent l _ b d' i (sy ▸ sx.symm ▸ hi),max_eq (h.msgs l i),
          byte_eq (h.msgs l i)]
      rw [List.getElem?_eq_none (by rw [len]; exact Nat.le_of_not_gt hi),
        List.getElem?_eq_none (by rw [len',← sy,sx]; exact Nat.le_of_not_gt hi)]
    unfold shape at same
    rw [ite_eq_right (fun k => Bool.noConfusion (d.symm.trans k)),
        ite_eq_right (fun k => Bool.noConfusion (d'.symm.trans k))] at same
    have e := congrArg (fun z : AllocBlock => {z with bytes := x.bytes}) same
    change x = {y with bytes := x.bytes} at e
    rw [bytes] at e
    exact congrArg some e

end Det

namespace Det

/-- Equal answers whenever both computations succeed. Definedness comes
separately from unary progress. -/
def Agree {α : Type} (a b : Option α) := ∀ ⦃x y⦄, a = some x → b = some y → x = y

theorem agree_self {α : Type} (a : Option α) : Agree a a :=
  fun _ _ h k => Option.some.inj (h.symm.trans k)

theorem agree_bind {α β : Type} {a b : Option α} {f g : α → Option β} (h : Agree a b)
    (k : ∀ i, Agree (f i) (g i)) : Agree (a >>= f) (b >>= g) := by
  intro x y l r
  obtain ⟨i,u,l⟩ := option_bind_some l
  obtain ⟨j,v,r⟩ := option_bind_some r
  cases h u v
  exact k i l r

structure Before (s r : ConcState) : Prop where
  caps : s.caps = r.caps
  static : s.heap.raw.staticLocs = r.heap.raw.staticLocs
  code : s.heap.raw.codeAddrs = r.heap.raw.codeAddrs
  slices : s.heap.sliceInit = r.heap.sliceInit
  old : ∀ l a, s.heap.raw.getBlock l = some a →
    ∃ b, r.heap.raw.getBlock l = some b ∧ b.baseAddr = a.baseAddr ∧ b.size = a.size ∧
      b.isStatic = a.isStatic ∧ (a.isStatic = true → b = a)
  seen : ∀ l i n, n ≤ s.heap.maxTs l i →
    ViewHeap.readMsgByte s.heap.msgs l i n = ViewHeap.readMsgByte r.heap.msgs l i n

variable {p types limit} {s r : ConcState}

theorem Same.before (h : Same s r) (ms : Model p types limit s)
    (mr : Model p types limit r) : Before s r :=
  ⟨h.caps,h.static,h.code,h.slices,fun l a g =>
    ⟨a,(h.raw ms mr l).symm.trans g,rfl,rfl,rfl,fun _ => rfl⟩,
    fun l i n _ => byte_eq (h.msgs l i) n⟩

namespace Before

theorem read (h : Before s r) {v} (bound : View.le v s.heap.maxView) (l o n) :
    Agree (s.heap.readBytesAtView v l o n) (r.heap.readBytesAtView v l o n) := by
  intro xs ys left right
  unfold ViewHeap.readBytesAtView at left right
  split at left <;> try contradiction
  rename_i a ha
  obtain ⟨b,hb,_,sz,static,fixed⟩ := h.old _ _ ha
  rw [hb] at right
  dsimp only at right
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i ga gb
  have one (i) : s.heap.readByteAtView v l i = r.heap.readByteAtView v l i := by
    unfold ViewHeap.readByteAtView
    rw [ha,hb]
    dsimp only
    rw [ga.1,gb.1,ga.2.2,gb.2.2,static, sz]
    split <;> try rfl
    split
    · rename_i st; rw [fixed st]
    · exact h.seen l i _ (bound _)
  have eq : ∀ j k, ViewHeap.gather s.heap v l j k = ViewHeap.gather r.heap v l j k := by
    intro j k
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [ViewHeap.gather.eq_2,ViewHeap.gather.eq_2,one,ih]
  exact Option.some.inj (left.symm.trans ((eq o n).trans right))

theorem pointer (h : Before s r) (ms : Model p types limit s)
    (mr : Model p types limit r) (w) :
    Agree (resolvePtr s.heap.raw w) (resolvePtr r.heap.raw w) := by
  have hit {g : RawHeap} {v} (ok : g.wellFormed p.wordWidth = true) (res : resolvePtr g w = some v) :
      ∃ b ∈ g.blocks, g.getBlock b.loc = some b ∧ b.baseAddr ≤ w.toNat ∧
        w.toNat < b.baseAddr + b.size ∧ v = .ptr b.loc (w.toNat-b.baseAddr) := by
    unfold resolvePtr at res
    split at res <;> try contradiction
    rename_i b eq
    have mem : b ∈ g.blocks.filter (fun a =>
        a.alive && a.baseAddr ≤ w.toNat && w.toNat < a.baseAddr + a.size) := by
      rw [eq]; exact .head _
    obtain ⟨m,check⟩ := List.mem_filter.mp mem
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨b,m,member_block ok m,of_decide_eq_true (Bool.and_eq_true_iff.mp lo).2,
      of_decide_eq_true hi,(Option.some.inj res).symm⟩
  intro x y a b
  obtain ⟨i,_,get,lo,hi,rfl⟩ := hit ms.ok.geometry a
  obtain ⟨j,m,get',lo',hi',rfl⟩ := hit mr.ok.geometry b
  obtain ⟨k,g,base,size,_⟩ := h.old _ _ get
  have loc := mr.unique k (ViewHeap.located g).2 j m w.toNat
    (by rw [base]; exact lo) (by rw [base,size]; exact hi) lo' hi'
  rw [(ViewHeap.located g).1] at loc
  rw [loc,get'] at g
  cases Option.some.inj g
  rw [base,loc]

theorem decode_eq (h : Before s r) (ms : Model p types limit s)
    (mr : Model p types limit r) (ty bs) :
    Agree (decode p.wordWidth s.heap.raw ty bs) (decode p.wordWidth r.heap.raw ty bs) := by
  cases ty with
  | bits b => cases b <;> exact agree_self _
  | data => exact agree_self _
  | pack _ _ rs =>
    change Agree (decodeSlotBytes p.wordWidth _ rs bs) (decodeSlotBytes p.wordWidth _ rs bs)
    induction rs generalizing bs with
    | nil => cases bs <;> exact agree_self _
    | cons rep rs ih =>
      rw [decodeSlotBytes, decodeSlotBytes]
      apply agree_bind (agree_self _)
      intro w
      cases rep <;> dsimp only
      all_goals try split
      all_goals first | apply agree_bind (agree_self _) | apply agree_bind (h.pointer ms mr w)
      all_goals intro v; exact agree_bind (ih _) (fun _ => agree_self _)

theorem encode_eq {ww : WordWidth} (h : Before s r) (ty vs) :
    Agree (encode ww s.heap.raw ty vs) (encode ww r.heap.raw ty vs) := by
  have ptr (l o) : Agree (s.heap.raw.ptrWord ww l o) (r.heap.raw.ptrWord ww l o) := by
    intro x y a b
    unfold RawHeap.ptrWord at a b
    obtain ⟨i,get,a⟩ := option_bind_some a
    obtain ⟨j,get',b⟩ := option_bind_some b
    obtain ⟨k,g,base,size,_⟩ := h.old _ _ get
    cases Option.some.inj (get'.symm.trans g)
    rw [base,size] at b
    exact Option.some.inj (a.symm.trans b)
  cases ty with
  | pack _ _ rs =>
    change Agree (s.heap.raw.slotBytes ww rs vs) (r.heap.raw.slotBytes ww rs vs)
    induction rs generalizing vs with
    | nil => cases vs <;> exact agree_self _
    | cons rep rs ih =>
      cases vs with
      | nil => exact agree_self _
      | cons v vs =>
        rw [RawHeap.slotBytes,RawHeap.slotBytes]
        apply agree_bind
        · cases rep <;> cases v <;> first | exact agree_self _ | exact ptr _ _
        intro w
        exact agree_bind (ih _) (fun _ => agree_self _)
  | data => exact agree_self _
  | bits b =>
    cases vs with
    | nil => cases b <;> exact agree_self _
    | cons a as => cases b <;> cases a <;> cases as <;> exact agree_self _

end Before
end Det

namespace Det

def afterStore (s : ConcState) (h : ViewHeap) (l o n : Nat) :=
  {s with heap := {h with fieldOrigins := h.fieldOrigins.eraseRange l o n}}

/-- Two successful interpretations of one instruction have the same
thread result and perform the same primitive edit. -/
inductive Edit (s r : ConcState) (t : ThreadState) : ConcAction → ConcState → ConcState → Prop
  | keep (a) : Edit s r t a s r
  | stop (a status) : (Footprint.ofAction a).isEffect = true → (∀ vs, status ≠ .halted vs) →
      Edit s r t a {s with status} {r with status}
  | ret {rs cs w} (vs) : t.expr = .ret rs cs w → t.callStack = [] →
      Edit s r t .ret {s with status := if t.tid == 0 then .halted vs else .running}
        {r with status := if t.tid == 0 then .halted vs else .running}
  | spawn (child) : s.nextTid = r.nextTid →
      Edit s r t (.spawn s.nextTid)
        {s with nextTid := s.nextTid+1, threads := s.threads.insert s.nextTid child}
        {r with nextTid := s.nextTid+1, threads := r.threads.insert s.nextTid child}
  | join {k child vs} : s.threads.find? k = some child → child.completed = some vs →
      Edit s r t (.join k)
        {s with threads := s.threads.insert k {child with joined := true}}
        {r with threads := r.threads.insert k {child with joined := true}}
  | alloc {ww : WordWidth} {l addr n a stack h g} : s.nextAddr = r.nextAddr →
      s.heap.allocBlock ww addr n a stack = some (l,h) →
      r.heap.allocBlock ww addr n a stack = some (l,g) →
      Edit s r t (.alloc l addr n stack) {s with heap := h, nextAddr := max s.nextAddr (addr+n)}
        {r with heap := g, nextAddr := max r.nextAddr (addr+n)}
  | free {l h g} (stack) : s.heap.freeBlock l = some h → r.heap.freeBlock l = some g →
      Edit s r t (.free l stack) {s with heap := h} {r with heap := g}
  | store {tid l o bs h g m} : s.heap.writeOrdinary? tid l o bs = some (h,m) →
      r.heap.writeOrdinary? tid l o bs = some (g,m) →
      Edit s r t (.ordStore l o bs.length m.ts)
        (afterStore s h l o bs.length) (afterStore r g l o bs.length)

def Gate (s r : ConcState) : ConcAction → Prop
  | .spawn k => k = s.nextTid → s.nextTid = r.nextTid
  | .join k => (∃ t vs, s.threads.find? k = some t ∧ t.completed = some vs) →
    s.threads.find? k = r.threads.find? k
  | .alloc l .. => l = s.heap.raw.nextLoc → s.nextAddr = r.nextAddr ∧ s.heap.raw.nextLoc = r.heap.raw.nextLoc
  | .ordStore l o n _ => s.heap.maxTsRange l o n = r.heap.maxTsRange l o n
  | _ => True

variable {p types limit} {s r : ConcState} {t : ThreadState} {c : SchedChoice}

def Paired (s r : ConcState) (t : ThreadState) (a b : Option Change) : Prop :=
  ∀ ⦃x u e y v f⦄, a = some (x,u,e) → b = some (y,v,f) →
    Gate s r e → u = v ∧ e = f ∧ Edit s r t e x y

theorem bindPair {α : Type} {a b : Option α} {f g : α → Option Change}
    (h : Agree a b) (k : ∀ i, Paired s r t (f i) (g i)) :
    Paired s r t (a >>= f) (b >>= g) := by
  intro x u e y v z l d
  obtain ⟨i,hi,l⟩ := option_bind_some l
  obtain ⟨j,hj,d⟩ := option_bind_some d
  cases h hi hj
  exact k i l d

theorem purePair (u a) : Paired s r t (some (s,u,a)) (some (r,u,a)) := by
  intro _ _ _ _ _ _ h k _
  cases h; cases k
  exact ⟨rfl,rfl,.keep _⟩

theorem noPair {b} : Paired s r t none b := by intro _ _ _ _ _ _ h; cases h

theorem trapPair (u) : Paired s r t (some (overflow s u)) (some (overflow r u)) := by
  intro _ _ _ _ _ _ h k _
  cases h; cases k
  exact ⟨rfl,rfl,.stop _ _ rfl (fun _ eq => nomatch eq)⟩

private theorem mapped {α β : Type} {a : Option α} {f : α → β} {b}
    (h : a.map f = some b) : ∃ x, a = some x ∧ f x = b := by
  cases a with
  | none => cases h
  | some x => exact ⟨x,rfl,Option.some.inj h⟩

private theorem eitherTrue {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a with
  | false => exact ⟨Or.inr, fun h => h.resolve_left (by intro e; cases e)⟩
  | true => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩

theorem storePair (u ptr delta bs) : Paired s r t
    (store s u ptr delta bs) (store r u ptr delta bs) := by
  unfold store
  apply bindPair (agree_self _)
  rintro ⟨l,off⟩ _ _ _ _ _ _ x y
  obtain ⟨⟨h,m⟩,hm,x⟩ := option_bind_some x
  obtain ⟨⟨g,n⟩,gn,y⟩ := option_bind_some y
  cases Option.some.inj x; cases Option.some.inj y
  intro gate
  have eq : m = n := by
    unfold ViewHeap.writeOrdinary? at hm gn
    split at hm <;> try contradiction
    rw [dite_eq_left (by assumption)] at gn
    obtain ⟨_,_,a⟩ := mapped hm
    obtain ⟨_,_,b⟩ := mapped gn
    cases a; cases b
    change s.heap.maxTsRange l (off+delta) bs.length = r.heap.maxTsRange l (off+delta) bs.length at gate
    exact congrArg (fun ts => MemMsg.mk l (off+delta) bs (by assumption) (ts+1)
      (Nat.zero_lt_succ _) .empty false 0 u.tid) gate
  cases eq
  exact ⟨rfl,rfl,.store hm gn⟩

theorem freePair (u ptr stack) : Paired s r t
    (Conc.free s u ptr stack) (Conc.free r u ptr stack) := by
  unfold Conc.free
  apply bindPair (agree_self _)
  rintro ⟨l,off⟩
  cases off with
  | succ => exact noPair
  | zero =>
    intro _ _ _ _ _ _ x y
    obtain ⟨_,_,x⟩ := option_bind_some x
    obtain ⟨_,_,y⟩ := option_bind_some y
    obtain ⟨⟨⟩,_,x⟩ := option_bind_some x
    obtain ⟨⟨⟩,_,y⟩ := option_bind_some y
    obtain ⟨h,hf,x⟩ := option_bind_some x
    obtain ⟨g,gf,y⟩ := option_bind_some y
    split at x <;> split at y <;> try contradiction
    · cases Option.some.inj x; cases Option.some.inj y
      exact fun _ => ⟨rfl,rfl,.free _ hf gf⟩
    split at x <;> try contradiction
    rename_i hd tail eq
    rw [eq] at y
    obtain ⟨⟨⟩,_,x⟩ := option_bind_some x
    obtain ⟨⟨⟩,_,y⟩ := option_bind_some y
    cases Option.some.inj x; cases Option.some.inj y
    exact fun _ => ⟨rfl,rfl,.free _ hf gf⟩

theorem allocPair {ww : WordWidth} (u n a len ptr al stack) : Paired s r t
    (allocate ww s u (paddedStackBytes s.nextAddr a) n a len ptr al stack)
    (allocate ww r u (paddedStackBytes r.nextAddr a) n a len ptr al stack) := by
  intro _ _ _ _ _ _ x y
  unfold allocate at x y
  obtain ⟨⟨l,h⟩,lh,x⟩ := option_bind_some x
  obtain ⟨⟨k,g⟩,kg,y⟩ := option_bind_some y
  cases Option.some.inj x; cases Option.some.inj y
  intro gate
  obtain ⟨addr,next⟩ := gate (ViewHeap.allocBlock_fresh lh).2.1
  have loc := (ViewHeap.allocBlock_fresh lh).2.1.trans
    (next.trans (ViewHeap.allocBlock_fresh kg).2.1.symm)
  subst k
  have ed := Edit.alloc (t := t) addr lh (show r.heap.allocBlock ww (paddedStackBytes s.nextAddr a)
    n a stack = some (l,g) by rw [addr]; exact kg)
  rw [addr] at ed ⊢
  exact ⟨rfl,rfl,ed⟩

end Det

namespace Det
variable {p types limit} {s r : ConcState} {t : ThreadState} {c : SchedChoice}

structure Compare (p : Prog) (types : ProgTypes) (limit : Nat) (s r : ConcState)
    (t : ThreadState) (c : SchedChoice) : Prop where
  left : Model p types limit s
  right : Model p types limit r
  before : Before s r
  source : s.threads.find? c.tid = some t
  bound : ∀ i, (t.effView i).le s.heap.maxView
  fit : AllocFit p.wordWidth s t
  fit' : AllocFit p.wordWidth r t
  choice : DetChoice c

namespace Compare
variable (h : Compare p types limit s r t c)
include h

theorem loadPair (ft next ptr ds) : Paired s r t
    (load p.wordWidth ft s {t with expr := next} ptr ds) (load p.wordWidth ft r {t with expr := next} ptr ds) := by
  unfold load
  apply bindPair (agree_self _)
  intro ty
  cases ty <;> try exact noPair
  apply bindPair (agree_self _)
  rintro ⟨l,o⟩
  apply bindPair (agree_self _)
  intro n
  apply bindPair (h.before.read (h.bound ptr) l o n)
  intro bs
  apply bindPair (h.before.decode_eq h.left h.right _ bs)
  intro vs
  apply bindPair (agree_self _)
  intro u
  rw [h.left.origins,h.right.origins,h.before.slices]
  exact purePair _ _

theorem memoryPair (ft next op) (pc : t.expr = .step (.mem op) next) : Paired s r t
    (memory p ft limit c s {t with expr := next} op)
    (memory p ft limit c r {t with expr := next} op) := by
  cases op <;> unfold memory <;> dsimp only
  case load | take => exact h.loadPair _ _ _ _
  case store | put =>
    apply bindPair (agree_self _)
    intro ty
    cases ty <;> try exact noPair
    apply bindPair (agree_self _)
    intro vs
    apply bindPair (h.before.encode_eq _ vs)
    exact fun _ => storePair _ _ _ _
  case putTag =>
    apply bindPair (agree_self _)
    intro cl
    try dsimp only
    split
    · exact purePair _ _
    exact storePair _ _ _ _
  case pushStack n a _ _ _ _ _ _ _ _ _ _ _ =>
    have left := h.fit
    have right := h.fit'
    unfold AllocFit at left right
    rw [pc] at left right
    change paddedStackBytes s.nextAddr a + n < p.wordWidth.maxAddr at left
    change paddedStackBytes r.nextAddr a + n < p.wordWidth.maxAddr at right
    rw [h.choice.1]
    dsimp only [Option.getD]
    split <;> split
    · exact trapPair _
    · rename_i yes no
      exact False.elim (no (eitherTrue.mpr (.inl
        ((eitherTrue.mp yes).resolve_right
          (fun eq => Nat.not_le_of_lt left (of_decide_eq_true eq))))))
    · rename_i no yes
      exact False.elim (no (eitherTrue.mpr (.inl
        ((eitherTrue.mp yes).resolve_right
          (fun eq => Nat.not_le_of_lt right (of_decide_eq_true eq))))))
    · exact allocPair _ _ _ _ _ _ _
  case popStack | freeCell => exact freePair _ _ _
  case' staticPtr => rw [h.before.static]
  case' mkFnPtr => rw [h.before.code]
  all_goals
    repeat first | exact purePair _ _ | apply bindPair (agree_self _); intro z
    all_goals try exact purePair _ _

theorem enterAgree (target rs) :
    Agree (enter p s.heap t target rs) (enter p r.heap t target rs) := by
  unfold enter
  cases target with
  | direct | extern => exact agree_self _
  | indirect =>
    unfold codeId
    rw [h.before.code]
    exact agree_self _
  | closure i =>
    unfold codeId
    rw [h.before.code]
    apply agree_bind (agree_self _)
    rintro ⟨l,o⟩
    exact agree_bind (h.before.read (h.bound i) l o p.wordWidth.byteWidth) (fun _ => agree_self _)

theorem callPair (target rs ds next) : Paired s r t
    (call p noExtern limit s t target rs ds next)
    (call p noExtern limit r t target rs ds next) := by
  unfold call
  dsimp only
  split
  · exact trapPair _
  split
  · apply bindPair (agree_self _)
    intro
    apply bindPair (agree_self _)
    intro
    split
    · exact trapPair _
    apply bindPair (agree_self _)
    intro
    exact noPair
  apply bindPair (h.enterAgree _ _)
  exact fun _ => purePair _ _

end Compare
end Det

namespace Det
variable {p types limit} {s r : ConcState} {t : ThreadState} {c : SchedChoice}

def Arms (s r : ConcState) (t : ThreadState) (a b : Option (Nat × Change)) : Prop :=
  ∀ ⦃i x u e j y v f⦄, a = some (i,x,u,e) → b = some (j,y,v,f) →
    Gate s r e → i = j ∧ u = v ∧ e = f ∧ Edit s r t e x y

theorem bindArms {α : Type} {a b : Option α} {f g : α → Option (Nat × Change)}
    (h : Agree a b) (k : ∀ i, a = some i → Arms s r t (f i) (g i)) :
    Arms s r t (a >>= f) (b >>= g) := by
  intro _ _ _ _ _ _ _ _ l d
  obtain ⟨i,hi,l⟩ := option_bind_some l
  obtain ⟨j,hj,d⟩ := option_bind_some d
  cases h hi hj
  exact k i hi l d

theorem pureArms (i u a) : Arms s r t (some (i,s,u,a)) (some (i,r,u,a)) := by
  intro _ _ _ _ _ _ _ _ h k _
  cases h; cases k
  exact ⟨rfl,rfl,rfl,.keep _⟩

theorem noArms {b} : Arms s r t none b := by intro _ _ _ _ _ _ _ _ h; cases h

theorem Before.addressAgree (h : Before s r) (t ptr) :
    Agree (address s.heap.raw t ptr) (address r.heap.raw t ptr) := by
  unfold address
  apply agree_bind (agree_self _)
  rintro ⟨l,o⟩ _ _ x y
  obtain ⟨a,ha,x⟩ := option_bind_some x
  obtain ⟨b,hb,y⟩ := option_bind_some y
  obtain ⟨_,get,base,size,_⟩ := h.old _ _ ha
  cases Option.some.inj (hb.symm.trans get)
  rw [base,size] at y
  exact Option.some.inj (x.symm.trans y)

theorem spawnArms (p fn rs d) :
    Arms s r t (do return (0,← spawn p s t fn rs d))
      (do return (0,← spawn p r t fn rs d)) := by
  intro _ _ _ _ _ _ _ _ x y
  obtain ⟨_,u,x⟩ := option_bind_some x
  obtain ⟨_,v,y⟩ := option_bind_some y
  unfold spawn at u v
  obtain ⟨f,hf,u⟩ := option_bind_some u
  obtain ⟨_,hf',v⟩ := option_bind_some v
  cases Option.some.inj (hf.symm.trans hf')
  obtain ⟨vs,hvs,u⟩ := option_bind_some u
  obtain ⟨_,hvs',v⟩ := option_bind_some v
  cases Option.some.inj (hvs.symm.trans hvs')
  obtain ⟨child,hc,u⟩ := option_bind_some u
  obtain ⟨_,hc',v⟩ := option_bind_some v
  cases Option.some.inj u; cases Option.some.inj v
  cases Option.some.inj x; cases Option.some.inj y
  intro guardEq
  have gate : s.nextTid = r.nextTid := guardEq rfl
  rw [← gate] at hc' ⊢
  cases Option.some.inj (hc.symm.trans hc')
  exact ⟨rfl,rfl,rfl,.spawn _ gate⟩

namespace Compare
variable (h : Compare p types limit s r t c)
include h

theorem matchPair (ft tid ptr specs) : Arms s r t (matchArm p ft s t tid ptr specs)
    (matchArm p ft r t tid ptr specs) := by
  unfold matchArm
  apply bindArms (agree_self _)
  intro ty _
  split <;> try exact noArms
  apply bindArms (agree_self _)
  intro _ _
  apply bindArms (agree_self _)
  intro _ _
  apply bindArms (agree_self _)
  rintro ⟨l,o⟩ _
  apply bindArms (h.before.read (h.bound ptr) l _ _)
  intro _ _
  apply bindArms (agree_self _)
  intro _ _
  apply bindArms (agree_self _)
  intro _ _
  split <;> try exact noArms
  all_goals
    repeat first | exact pureArms _ _ _ | exact noArms | apply bindArms (agree_self _); intro z _ | split

theorem allocArms (ft arms size ar minA cell lo hi len ptr al mem base)
    (pc : t.expr = .branch (.brAllocCell size ar minA cell lo hi len ptr al mem base) arms) :
    Arms s r t (narrow p ft c s t (.brAllocCell size ar minA cell lo hi len ptr al mem base))
      (narrow p ft c r t (.brAllocCell size ar minA cell lo hi len ptr al mem base)) := by
  have fit := h.fit
  unfold AllocFit at fit
  rw [pc] at fit
  unfold narrow
  dsimp only
  apply bindArms (agree_self _)
  intro a ha
  split
  · exact pureArms _ _ _
  rename_i pass
  rw [h.choice.1]
  apply bindArms (agree_self _)
  intro n hn
  have pow : Verify.pow2 a = true := by
    cases chk : Verify.pow2 a
    · exact False.elim (pass (eitherTrue.mpr (.inl
        (eitherTrue.mpr (.inr (by rw [chk]; rfl))))))
    · rfl
  have le : minA ≤ a := Nat.le_of_not_gt fun lt =>
    pass (eitherTrue.mpr (.inr (decide_eq_true lt)))
  obtain ⟨l,g,ag⟩ := h.left.vacant n a pow (fit n a hn ha pow le)
  dsimp only [Option.getD]
  unfold allocate
  rw [ag]
  intro _ _ _ _ _ _ _ _ x y
  cases Option.some.inj x
  intro gate
  obtain ⟨addr,_⟩ := gate (ViewHeap.allocBlock_fresh ag).2.1
  rw [← addr] at y
  split at y
  · rename_i ch eq
    obtain ⟨⟨k,w⟩,kw,eq⟩ := option_bind_some eq
    cases Option.some.inj eq
    cases Option.some.inj y
    have same := (ViewHeap.allocBlock_fresh ag).2.1.trans
      (‹s.heap.raw.nextLoc = r.heap.raw.nextLoc›.trans (ViewHeap.allocBlock_fresh kw).2.1.symm)
    subst k
    have ed := Edit.alloc (t := t) addr ag kw
    rw [← addr] at ed
    exact ⟨rfl,rfl,rfl,ed⟩
  · rename_i eq
    have fit' := h.fit'
    unfold AllocFit at fit'
    rw [pc] at fit'
    obtain ⟨k,w,kw⟩ := h.right.vacant n a pow (fit' n a hn ha pow le)
    rw [← addr] at kw
    rw [kw] at eq
    exact False.elim (eq _ rfl)

theorem narrowPair (ft cond arms) (pc : t.expr = .branch cond arms) :
    Arms s r t (narrow p ft c s t cond) (narrow p ft c r t cond) := by
  cases cond
  case brHasFeat => unfold narrow; dsimp only; rw [h.before.caps]; exact pureArms _ _ _
  case brAllocCell => exact h.allocArms _ _ _ _ _ _ _ _ _ _ _ _ _ pc
  case brMatch => exact h.matchPair _ _ _ _
  case brSpawn =>
    have fit := h.fit
    have fit' := h.fit'
    unfold AllocFit at fit fit'
    rw [pc] at fit fit'
    have check (k : Nat) (lt : k < p.wordWidth.maxAddr) :
        ¬ (!c.spawnSuccess || k ≥ p.wordWidth.maxAddr) = true := by
      intro bad
      rcases eitherTrue.mp bad with no | no
      · rw [h.choice.2.2] at no; contradiction
      exact Nat.not_le_of_lt lt (of_decide_eq_true no)
    unfold narrow
    dsimp only
    rw [ite_eq_right (check _ fit),ite_eq_right (check _ fit')]
    exact spawnArms _ _ _ _
  all_goals
    unfold narrow
    dsimp only
    repeat first
      | exact pureArms _ _ _
      | exact noArms
      | apply bindArms (agree_self _); intro z _
      | apply bindArms (h.before.addressAgree _ _); intro z _
      | split

end Compare
end Det

namespace Det
variable {p types limit} {s r : ConcState} {t : ThreadState} {c : SchedChoice}

theorem retPair {ww : WordWidth} {rs cs w} (pc : t.expr = .ret rs cs w) :
    Paired s r t (resume ww s t rs) (resume ww r t rs) := by
  unfold resume
  apply bindPair (agree_self _)
  intro
  apply bindPair (agree_self _)
  intro vs
  cases stk : t.callStack with
  | nil =>
    intro _ _ _ _ _ _ x y _
    cases Option.some.inj x; cases Option.some.inj y
    exact ⟨rfl,rfl,.ret vs pc stk⟩
  | cons =>
    apply bindPair (agree_self _)
    intro
    exact purePair _ _

theorem Compare.paired (h : Compare p types limit s r t c) (ft) :
    Paired s r t (transition p ft zeroMmio noExtern limit s t c)
      (transition p ft zeroMmio noExtern limit r t c) := by
  obtain ⟨io,mm,atom,addr⟩ := h.left.safe _ _ h.source
  unfold transition
  cases pc : t.expr <;> rw [pc] at io mm atom addr
  case step i next =>
    cases i with
    | pure op args d =>
      have eq : evalPure p.wordWidth ft s.heap.raw t args op = evalPure p.wordWidth ft r.heap.raw t args op := by
        cases op <;> first | rfl | cases addr | skip
        all_goals
          cases args <;> try rfl
          rename_i tail
          cases tail <;> try rfl
          all_goals rename_i rest; cases rest <;> try rfl
          all_goals rename_i more; cases more <;> rfl
      apply bindPair (eq ▸ agree_self _)
      exact fun _ => purePair _ _
    | mem => exact h.memoryPair _ _ _ pc
    | ghost op =>
      cases op <;> first | cases atom | skip
      all_goals repeat first | exact purePair _ _ | apply bindPair (agree_self _); intro z
    | effect op => cases op <;> first | cases atom | cases io | cases mm
  case call => exact h.callPair _ _ _ _
  case tailCall =>
    apply bindPair (agree_self _)
    intro
    apply bindPair (h.enterAgree _ _)
    exact fun _ => purePair _ _
  case threadJoin =>
    apply bindPair (agree_self _)
    intro k _ _ _ _ _ _ x y
    obtain ⟨child,get,x⟩ := option_bind_some x
    obtain ⟨⟨⟩,_,x⟩ := option_bind_some x
    obtain ⟨vs,done,x⟩ := option_bind_some x
    obtain ⟨u,bind,x⟩ := option_bind_some x
    cases Option.some.inj x
    intro guardEq
    have gate : s.threads.find? k = r.threads.find? k := guardEq ⟨_,_,get,done⟩
    obtain ⟨_,get',y⟩ := option_bind_some y
    cases Option.some.inj (get.symm.trans (gate.trans get'))
    obtain ⟨⟨⟩,_,y⟩ := option_bind_some y
    obtain ⟨_,done',y⟩ := option_bind_some y
    cases Option.some.inj (done.symm.trans done')
    obtain ⟨_,bind',y⟩ := option_bind_some y
    cases Option.some.inj (bind.symm.trans bind')
    cases Option.some.inj y
    exact ⟨rfl,rfl,.join get done⟩
  case branch cond arms =>
    intro _ _ _ _ _ _ x y
    obtain ⟨⟨i,a,u,e⟩,step,x⟩ := option_bind_some x
    obtain ⟨⟨j,b,v,f⟩,step',y⟩ := option_bind_some y
    obtain ⟨_,go,x⟩ := option_bind_some x
    obtain ⟨_,go',y⟩ := option_bind_some y
    cases Option.some.inj x; cases Option.some.inj y
    intro gate
    obtain ⟨rfl,rfl,rfl,ed⟩ := h.narrowPair ft cond arms pc step step' gate
    cases Option.some.inj (go.symm.trans go')
    exact ⟨rfl,rfl,ed⟩
  case ret => exact retPair pc
  case exit =>
    apply bindPair (agree_self _)
    intro _ _ _ _ _ _ _ x y _
    cases Option.some.inj x; cases Option.some.inj y
    exact ⟨rfl,rfl,.stop _ _ rfl (fun _ eq => nomatch eq)⟩
  case trap =>
    intro _ _ _ _ _ _ x y _
    cases Option.some.inj x; cases Option.some.inj y
    exact ⟨rfl,rfl,.stop _ _ rfl (fun _ eq => nomatch eq)⟩
  all_goals repeat first | exact purePair _ _ | apply bindPair (agree_self _); intro z

end Det

namespace Det

/-- A component is framed on both sides, or is a deterministic write
within the indicated support. -/
inductive Across {α : Type} (P : Prop) (s r : α) : α → α → Prop
  | keep : Across P s r s r
  | put {x y} : P → (s = r → x = y) → Across P s r x y

namespace Across
variable {α : Type} {P Q : Prop} {s r x y u v : α}

theorem eq (a : Across P s r x y) (e : s = r) : x = y := by
  cases a with
  | keep => exact e
  | put _ f => exact f e

theorem frame (a : Across P s r x y) (no : ¬P) : s = x := by
  cases a with
  | keep => rfl
  | put p => exact False.elim (no p)

theorem weaken (a : Across P s r x y) (le : P → Q) : Across Q s r x y := by
  cases a with
  | keep => exact .keep
  | put h f => exact .put (le h) f

theorem swap (a : Across P s y x v) (b : Across Q s x y u) (apart : P → Q → False) :
    u = v := by
  cases a with
  | keep => exact (b.eq rfl).symm
  | put p f =>
    cases b with
    | keep => exact f rfl
    | put q => exact False.elim (apart p q)

end Across

def Active (s : ConcState) (i : Nat) :=
  ∃ t, s.threads.find? i = some t ∧ t.completed = none

def Slot (s : ConcState) (e : ConcEvent) (i : Nat) : Prop :=
  i = e.tid ∨ (Footprint.ofAction e.action).Child i ∧ ¬Active s i

theorem Slot.disjoint {s a b i} (left : Active s a.tid) (right : Active s b.tid)
    (sep : IndependentEvents a b) : Slot s a i → Slot s b i → False := by
  rintro (rfl | ⟨ha,na⟩) (e | ⟨hb,nb⟩)
  · exact sep.1 e
  · exact nb left
  · exact na (e.symm ▸ right)
  · exact sep.2.children _ ha hb

def counters (s : ConcState) := (s.nextAddr,s.heap.raw.nextLoc)
def fixed (s : ConcState) := (s.heap.raw.staticLocs,s.heap.raw.codeAddrs,
  s.heap.sliceInit,s.heap.scFenceView,s.heap.scLoc,s.caps)

/-- The actor-independent part of an instruction. Lifetime and byte
updates use separate components even for a write to the same block. -/
structure Effects (s r x y : ConcState) (a : ConcAction) : Prop where
  grows : Before s x
  shared : fixed s = fixed x ∧ fixed r = fixed y
  addr : Across ((Footprint.ofAction a).ChangesLifetime s.heap.raw.nextLoc)
    (counters s) (counters r) (counters x) (counters y)
  tid : Across ((Footprint.ofAction a).Child s.nextTid) s.nextTid r.nextTid x.nextTid y.nextTid
  child : ∀ i, Across ((Footprint.ofAction a).Child i ∧ ¬Active s i)
    (s.threads.find? i) (r.threads.find? i) (x.threads.find? i) (y.threads.find? i)
  blocks : ∀ l, Across ((Footprint.ofAction a).ChangesLifetime l)
    (blockAt s.heap l) (blockAt r.heap l) (blockAt x.heap l) (blockAt y.heap l)
  bytes : ∀ l i, Across ((Footprint.ofAction a).Writes l i)
    (channel s.heap l i) (channel r.heap l i) (channel x.heap l i) (channel y.heap l i)

variable {s r x y : ConcState} {p types limit} {t : ThreadState} {a : ConcAction}

theorem Model.thread (m : Model p types limit s) {i t} (get : s.threads.find? i = some t) :
    t.tid = i ∧ i < s.nextTid ∧ ∀ j, (t.effView j).le s.heap.maxView := by
  obtain ⟨_,g,_,valid,_⟩ := m.valid
  have rel := valid.threads _ (packLogExt_refl g.log) i
  unfold ConcGhost.ThreadAt at rel
  rw [get] at rel
  generalize g.threads.find? i = opt at rel
  cases rel with
  | some h => exact ⟨h.1,h.2.1,fun j => View.trans (h.2.2.1.views.effective j) h.2.2.1.views.acquire⟩

theorem unchanged {s x : ConcState} (eq : s.heap = x.heap) (caps : s.caps = x.caps) : Before s x := by
  constructor <;> first | exact caps | rw [eq]
  · intro l b get; exact ⟨b,get,rfl,rfl,rfl,fun _ => rfl⟩
  · intros; rfl

theorem childUpdate {k : Nat} {u : ThreadState}
    (own : (Footprint.ofAction a).Child k) (inactive : ¬ Active s k) (r : ConcState) (i : Nat) :
    Across ((Footprint.ofAction a).Child i ∧ ¬Active s i)
      (s.threads.find? i) (r.threads.find? i)
      ((s.threads.insert k u).find? i) ((r.threads.insert k u).find? i) := by
  by_cases eq : i = k
  · subst i
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .put ⟨own,inactive⟩ (fun _ => rfl)
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact .keep

theorem writtenShape {h g : RawHeap} {l o bs} (w : h.writeBytes l o bs = some g) :
    h.staticLocs = g.staticLocs ∧ h.codeAddrs = g.codeAddrs ∧ h.nextLoc = g.nextLoc ∧
    ∀ k, (h.getBlock k).map shape = (g.getBlock k).map shape := by
  obtain ⟨_,_,data⟩ := ViewHeap.written w
  unfold RawHeap.writeBytes at w
  split at w <;> try contradiction
  rename_i a ha
  split at w <;> try contradiction
  rename_i good
  cases w
  refine ⟨rfl,rfl,rfl,fun k => ?_⟩
  by_cases eq : k = l
  · subst k
    rw [ha]
    have key := ViewHeap.located ha
    have repl := RawHeap.find_replace ha
      {a with bytes := RawHeap.patch a.bytes o bs} key.1
    unfold RawHeap.getBlock
    rw [repl,Option.map_some,Option.map_some]
    unfold shape
    dsimp only
    rw [good.2.1]
    rfl
  rw [ViewHeap.Edit.other (ViewHeap.Written.edit data) _ eq]

private theorem pairEq {α β γ : Type} (f : α → β → γ) {a b c d} (e : a = b) (h : c = d) :
    f a c = f b d := by cases e; cases h; rfl

theorem writeEffects {l o bs tid h g m}
    (w : s.heap.writeOrdinary? tid l o bs = some (h,m))
    (z : r.heap.writeOrdinary? tid l o bs = some (g,m)) :
    Effects s r (afterStore s h l o bs.length) (afterStore r g l o bs.length)
      (.ordStore l o bs.length m.ts) := by
  unfold ViewHeap.writeOrdinary? at w z
  split at w <;> try contradiction
  rw [dite_eq_left (by assumption)] at z
  obtain ⟨hs,ws,eq⟩ := mapped w
  obtain ⟨hr,wr,eq'⟩ := mapped z
  obtain ⟨st,code,n,bl⟩ := writtenShape ws
  obtain ⟨st',code',n',bl'⟩ := writtenShape wr
  have same := (congrArg Prod.snd eq).trans (congrArg Prod.snd eq').symm
  cases eq
  cases Prod.mk.inj eq' |>.1
  refine ⟨⟨rfl,st,code,rfl,?_,?_⟩,
    ⟨pairEq (fun a b => (a,b,s.heap.sliceInit,s.heap.scFenceView,s.heap.scLoc,s.caps)) st code,
     pairEq (fun a b => (a,b,r.heap.sliceInit,r.heap.scFenceView,r.heap.scLoc,r.caps)) st' code'⟩,
    ?_,.keep,fun _ => .keep,?_,?_⟩
  · intro k a get
    have b := bl k
    rw [get] at b
    obtain ⟨b,get',hit⟩ := mapped b.symm
    obtain ⟨ba,sz,dy,_,_,sta⟩ := shape_fields a
    obtain ⟨bb,sz',dy',_,_,stb⟩ := shape_fields b
    rw [hit] at bb sz' dy'
    have static := dy'.symm.trans dy
    exact ⟨b,get',bb.symm.trans ba,sz'.symm.trans sz,static,fun ha =>
      (stb (static.trans ha)).symm.trans (hit.trans (sta ha))⟩
  · intro k i ts le
    let msg := ViewHeap.message s.heap tid l o bs (by assumption) false 0 .empty
    change _ = ViewHeap.readMsgByte (msg :: s.heap.msgs) k i ts
    rw [ViewHeap.readMsgByte,ite_eq_right]
    rintro ⟨cov,lt⟩
    obtain ⟨rfl,lo,hi⟩ := MemMsg.covers_iff.mp cov
    exact Nat.not_succ_le_self _ (Nat.le_trans lt
      (Nat.le_trans le (ViewHeap.range_bound s.heap.maxView _ lo hi)))
  · change Across _ _ _ (s.nextAddr,hs.nextLoc) (r.nextAddr,hr.nextLoc)
    rw [← n,← n']
    exact .keep
  · intro k
    change Across _ _ _ ((hs.getBlock k).map shape) ((hr.getBlock k).map shape)
    rw [← bl,← bl']
    exact .keep
  · intro k i
    let msg := ViewHeap.message s.heap tid l o bs (by assumption) false 0 .empty
    let msg' := ViewHeap.message r.heap tid l o bs (by assumption) false 0 .empty
    change msg = msg' at same
    change Across _ _ _ ((msg :: s.heap.msgs).filter fun m => m.covers k i)
      ((msg' :: r.heap.msgs).filter fun m => m.covers k i)
    rw [← same,List.filter_cons,List.filter_cons]
    split
    · rename_i cov
      obtain ⟨loc,lo,hi⟩ := MemMsg.covers_iff.mp cov
      exact .put (.inl ⟨o,bs.length,by rw [← loc]; exact .head _,lo,hi⟩)
        (fun e => congrArg (msg :: ·) e)
    · exact .keep

end Det

namespace Det

variable {s r x y : ConcState} {p types limit} {t : ThreadState} {a : ConcAction}

theorem allocEffects {ww : WordWidth} {l addr n a stack h g} (addrEq : s.nextAddr = r.nextAddr)
    (w : s.heap.allocBlock ww addr n a stack = some (l,h))
    (z : r.heap.allocBlock ww addr n a stack = some (l,g)) :
    Effects s r {s with heap := h, nextAddr := max s.nextAddr (addr+n)}
      {r with heap := g, nextAddr := max r.nextAddr (addr+n)} (.alloc l addr n stack) := by
  obtain ⟨⟨_,u⟩,wu,eq⟩ := mapped w
  obtain ⟨⟨_,v⟩,zv,eq'⟩ := mapped z
  cases eq; cases eq'
  obtain ⟨_,loc,nu,gu⟩ := RawHeap.alloc_fresh wu
  obtain ⟨_,_,nv,gv⟩ := RawHeap.alloc_fresh zv
  have stay {h g : RawHeap} (run : h.allocBlock ww addr n a stack = some (l,g)) :
      h.staticLocs = g.staticLocs ∧ h.codeAddrs = g.codeAddrs := by
    unfold RawHeap.allocBlock at run
    split at run <;> try contradiction
    cases run
    exact ⟨rfl,rfl⟩
  obtain ⟨st,code⟩ := stay wu
  obtain ⟨st',code'⟩ := stay zv
  refine ⟨⟨rfl,st,code,rfl,fun _ b get => ⟨b,RawHeap.alloc_preserves wu get,rfl,rfl,rfl,
    fun _ => rfl⟩,fun _ _ _ _ => rfl⟩,
    ⟨pairEq (fun a b => (a,b,s.heap.sliceInit,s.heap.scFenceView,s.heap.scLoc,s.caps)) st code,
     pairEq (fun a b => (a,b,r.heap.sliceInit,r.heap.scFenceView,r.heap.scLoc,r.caps)) st' code'⟩,
    .put (.inr (by rw [← loc]; exact .head _)) (fun _ => ?_),.keep,
    fun _ => .keep,?_,fun _ _ => .keep⟩
  · exact pairEq Prod.mk (congrArg (fun k => max k (addr+n)) addrEq) (nu.trans nv.symm)
  intro k
  change Across _ _ _ ((u.getBlock k).map shape) ((v.getBlock k).map shape)
  by_cases e : k = l
  · subst k
    rw [gu,gv]
    exact .put (.inr (.head _)) (fun _ => rfl)
  rw [ViewHeap.alloc_other wu e,ViewHeap.alloc_other zv e]
  exact .keep

theorem freeEffects {l h g} (stack : Bool) (ms : Model p types limit s)
    (mr : Model p types limit r)
    (w : s.heap.freeBlock l = some h) (z : r.heap.freeBlock l = some g) :
    Effects s r {s with heap := h} {r with heap := g} (.free l stack) := by
  obtain ⟨u,wu,eq⟩ := mapped w
  obtain ⟨v,zv,eq'⟩ := mapped z
  cases eq; cases eq'
  obtain ⟨b,gb,eb⟩ := ViewHeap.free_edit ms.ok.geometry wu
  obtain ⟨d,gd,ed⟩ := ViewHeap.free_edit mr.ok.geometry zv
  have stay {h g : RawHeap} {b : AllocBlock} (run : h.freeBlock l = some g)
      (get : h.getBlock l = some b) :
      h.staticLocs = g.staticLocs ∧ h.codeAddrs = g.codeAddrs ∧ b.isStatic = false := by
    unfold RawHeap.freeBlock at run
    rw [get] at run
    dsimp only at run
    split at run <;> try contradiction
    rename_i ok
    cases run
    exact ⟨rfl,rfl,ok.2⟩
  obtain ⟨st,code,dyn⟩ := stay wu gb
  obtain ⟨st',code',_⟩ := stay zv gd
  refine ⟨⟨rfl,st,code,rfl,?_,fun _ _ _ _ => rfl⟩,
    ⟨pairEq (fun a b => (a,b,s.heap.sliceInit,s.heap.scFenceView,s.heap.scLoc,s.caps)) st code,
     pairEq (fun a b => (a,b,r.heap.sliceInit,r.heap.scFenceView,r.heap.scLoc,r.caps)) st' code'⟩,
    ?_,.keep,fun _ => .keep,?_,fun _ _ => .keep⟩
  · intro k a get
    by_cases e : k = l
    · subst k; cases Option.some.inj (gb.symm.trans get)
      exact ⟨_,ViewHeap.Edit.atKey eb,rfl,rfl,rfl,fun h => False.elim
        (Bool.noConfusion (dyn.symm.trans h))⟩
    exact ⟨a,(ViewHeap.Edit.other eb _ e).trans get,rfl,rfl,rfl,fun _ => rfl⟩
  · change Across _ _ _ (s.nextAddr,u.nextLoc) (r.nextAddr,v.nextLoc)
    rw [ViewHeap.Edit.next eb,ViewHeap.Edit.next ed]
    exact .keep
  intro k
  change Across _ _ _ ((u.getBlock k).map shape) ((v.getBlock k).map shape)
  by_cases e : k = l
  · subst k
    rw [ViewHeap.Edit.atKey eb,ViewHeap.Edit.atKey ed]
    apply Across.put (.inl (.head _))
    intro same
    unfold blockAt at same
    rw [gb,gd] at same
    have kill (a : AllocBlock) : shape {a with alive := false} = {shape a with alive := false} := by
      unfold shape
      dsimp only
      split <;> rfl
    rw [Option.map_some,Option.map_some,kill,kill,show shape b = shape d from Option.some.inj same]
  rw [ViewHeap.Edit.other eb _ e,ViewHeap.Edit.other ed _ e]
  exact .keep

theorem Edit.effects (ms : Model p types limit s) (mr : Model p types limit r)
    (e : Edit s r t a x y) : Effects s r x y a := by
  cases e with
  | keep | stop | ret => exact ⟨unchanged rfl rfl,⟨rfl,rfl⟩,.keep,.keep,fun _ => .keep,
      fun _ => .keep,fun _ _ => .keep⟩
  | spawn child =>
    have off : ¬Active s s.nextTid := by
      rintro ⟨_,get,_⟩
      exact Nat.lt_irrefl _ (ms.thread get).2.1
    exact ⟨unchanged rfl rfl,⟨rfl,rfl⟩,.keep,.put (.inl (.head _)) (fun _ => rfl),
      childUpdate (.inl (.head _)) off r,fun _ => .keep,fun _ _ => .keep⟩
  | join get done =>
    refine ⟨unchanged rfl rfl,⟨rfl,rfl⟩,.keep,.keep,childUpdate (.inr (.head _)) ?_ r,
      fun _ => .keep,fun _ _ => .keep⟩
    rintro ⟨_,get',live⟩
    cases Option.some.inj (get.symm.trans get')
    rw [live] at done
    contradiction
  | alloc addr w z => exact allocEffects addr w z
  | free stack w z => exact freeEffects stack ms mr w z
  | store w z => exact writeEffects w z

end Det

namespace Det
variable {p types} {s r x y : DetState p types} {a b : ConcEvent} {c : SchedChoice}

structure Shot (s : DetState p types) (c : SchedChoice) (a : ConcEvent)
    (x : DetState p types) : Prop where
  limit : s.limit = x.limit
  enabled : Enabled p s.state c
  run : Run p types s.limit s.state c = .ok x.state a

def finish (x : ConcState) (k : Nat) (u : ThreadState) :=
  {x with threads := x.threads.insert k u}

theorem unpack_run {endState : ConcState} (en : Enabled p s.state c)
    (run : Run p types s.limit s.state c = .ok endState a) {t} (get : s.state.threads.find? c.tid = some t) :
    ∃ ft z u, types.get t.funcId = some ft ∧
      transition p ft zeroMmio noExtern s.limit s.state t c = some (z,u,a.action) ∧
      a.tid = c.tid ∧ endState = finish z c.tid u := by
  unfold Run stepConc at run
  rw [en.2.1.1,get] at run
  dsimp only at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i ft typed
  split at run <;> try contradiction
  rename_i z u e step
  obtain ⟨eq,rfl⟩ := StepResult.ok.inj run
  exact ⟨ft,z,u,typed,step,rfl,eq.symm⟩

theorem Shot.unpack (h : Shot s c a x) {t} (get : s.state.threads.find? c.tid = some t) :
    ∃ ft z u, types.get t.funcId = some ft ∧
      transition p ft zeroMmio noExtern s.limit s.state t c = some (z,u,a.action) ∧
      a.tid = c.tid ∧ x.state = finish z c.tid u :=
  unpack_run (s := s) h.enabled h.run get

theorem Shot.actor (h : Shot s c a x) : a.tid = c.tid ∧ Active s.state a.tid := by
  obtain ⟨t,get,_,live,_⟩ := h.enabled.2.1.2
  obtain ⟨_,_,_,_,_,eq,_⟩ := h.unpack get
  exact ⟨eq,eq.symm ▸ (show Active s.state c.tid from ⟨t,get,live⟩)⟩

structure Update (s r x y : ConcState) (a : ConcEvent) : Prop where
  status : x.status = y.status
  localRun : (Footprint.ofAction a.action).isEffect = false →
    (∃ i, i ≠ a.tid ∧ Active s i) → x.status = .running
  threads : ∀ i, Across (Slot s a i)
    (s.threads.find? i) (r.threads.find? i) (x.threads.find? i) (y.threads.find? i)
  grows : Before s x
  shared : fixed s = fixed x ∧ fixed r = fixed y
  addr : Across ((Footprint.ofAction a.action).ChangesLifetime s.heap.raw.nextLoc)
    (counters s) (counters r) (counters x) (counters y)
  tid : Across ((Footprint.ofAction a.action).Child s.nextTid) s.nextTid r.nextTid x.nextTid y.nextTid
  blocks : ∀ l, Across ((Footprint.ofAction a.action).ChangesLifetime l)
    (blockAt s.heap l) (blockAt r.heap l) (blockAt x.heap l) (blockAt y.heap l)
  bytes : ∀ l i, Across ((Footprint.ofAction a.action).Writes l i)
    (channel s.heap l i) (channel r.heap l i) (channel x.heap l i) (channel y.heap l i)

theorem Shot.compare (first : Shot s c a x) (second : Shot r c b y)
    (lim : s.limit = r.limit) (pre : Before s.state r.state)
    (getEq : s.state.threads.find? c.tid = r.state.threads.find? c.tid)
    (gate : Gate s.state r.state a.action) :
    a = b ∧ Update s.state r.state x.state y.state a := by
  obtain ⟨t,get,tid,active,_,_⟩ := first.enabled.2.1.2
  have get' := getEq.symm.trans get
  obtain ⟨ft,z,u,typed,step,id1,out⟩ := first.unpack get
  obtain ⟨ft',w,v,typed',step',id2,out'⟩ := second.unpack get'
  cases Option.some.inj (typed.symm.trans typed')
  rw [← lim] at step'
  have cmp : Compare p types s.limit s.state r.state t c :=
    ⟨s.model,lim.symm ▸ r.model,pre,get,(s.model.thread get).2.2,first.enabled.2.2 t get,
      second.enabled.2.2 t get',first.enabled.1⟩
  obtain ⟨rfl,action,edit⟩ := cmp.paired ft step step' gate
  have eq : a = b := by cases a; cases b; exact pairEq ConcEvent.mk (id1.trans id2.symm) action
  have data := edit.effects cmp.left cmp.right
  rw [out,out']
  refine ⟨eq,?_,?_,?_,?_,data.shared,data.addr,data.tid,data.blocks,data.bytes⟩
  · have same := first.enabled.2.1.1.trans second.enabled.2.1.1.symm
    change z.status = w.status
    generalize a.action = e at edit
    cases edit <;> first | exact same | rfl
  · change _ → _ → z.status = .running
    generalize a.action = e at edit ⊢
    rintro localOnly ⟨i,other,u',hit,live⟩
    cases edit with
    | stop _ _ imp _ => exact False.elim (Bool.noConfusion (localOnly.symm.trans imp))
    | ret vs pc stk =>
      dsimp only
      split
      · rename_i main
        have zero := Nat.beq_eq.mp main
        obtain ⟨_,g,_,valid,tree⟩ := s.model.valid
        rw [← tid,zero] at get
        rw [id1,← tid,zero] at other
        have joined := tree.main_ret_exclusive s.program.1 valid s.program.2.1 get active stk pc
          i u' (Nat.pos_of_ne_zero other) hit
        have thread := valid.threads _ (packLogExt_refl _) i
        unfold ConcGhost.ThreadAt at thread
        rw [hit] at thread
        generalize g.threads.find? i = opt at thread
        cases thread with
        | some h =>
          have body := h.2.2.1.body
          unfold ThreadBodyWf at body
          rw [live] at body
          exact False.elim (Bool.noConfusion (body.1.symm.trans joined))
      · rfl
    | _ => exact first.enabled.2.1.1
  · intro i
    unfold finish
    dsimp only
    by_cases atActor : i = c.tid
    · subst i
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      exact .put (.inl id1.symm) (fun _ => rfl)
    rw [SortedMap.find?_insert_ne _ _ atActor,SortedMap.find?_insert_ne _ _ atActor]
    exact (data.child i).weaken Or.inr
  · exact ⟨data.grows.caps,data.grows.static,data.grows.code,data.grows.slices,data.grows.old,data.grows.seen⟩

end Det

namespace Det

theorem rangeEq {h g : ViewHeap} {l o n}
    (eq : ∀ i, o ≤ i → i < o+n → channel h l i = channel g l i) :
    h.maxTsRange l o n = g.maxTsRange l o n := by
  unfold ViewHeap.maxTsRange
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [View.maxRange,View.maxRange]
    exact pairEq max (max_eq (eq o (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))))
      (ih (o := o+1) fun i lo hi => eq i (Nat.le_trans (Nat.le_succ _) lo)
        (by rw [Nat.add_right_comm] at hi; exact hi))

variable {p types} {s r x y u v : DetState p types} {a b : ConcEvent} {c : SchedChoice}

theorem gate_of_same {s r} (h : Same s r) (a) : Gate s r a := by
  cases a <;> try trivial
  case spawn => exact fun _ => h.tid
  case join => exact fun _ => by rw [h.threads]
  case alloc => exact fun _ => ⟨h.addr,h.next⟩
  case ordStore => exact rangeEq fun i _ _ => h.msgs _ i

theorem Edit.halted {s r z w : ConcState} {t e vs} (ed : Edit s r t e z w)
    (running : s.status = .running) (halt : z.status = .halted vs) :
    t.tid = 0 ∧ t.callStack = [] ∧ ∃ rs cs wit, t.expr = .ret rs cs wit := by
  cases ed with
  | ret _ pc stk =>
    dsimp only at halt
    split at halt <;> try contradiction
    exact ⟨Nat.beq_eq.mp (by assumption),stk,_,_,_,pc⟩
  | stop _ _ _ no => exact False.elim (no _ halt)
  | _ => exact False.elim (ConcStatus.noConfusion (running.symm.trans halt))

theorem mainReturn_of_step (s : DetState p types) {out : ConcState}
    (en : Enabled p s.state c) (run : Run p types s.limit s.state c = .ok out a) :
    MainReturn p out := by
  intro vs halt
  obtain ⟨t,get,tid,active,_⟩ := en.2.1.2
  obtain ⟨ft,z,u,_,step,_,rfl⟩ := unpack_run (s := s) en run get
  have id : Same s.state s.state :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
  have cmp : Compare p types s.limit s.state s.state t c :=
    ⟨s.model,s.model,id.before s.model s.model,get,(s.model.thread get).2.2,
      en.2.2 t get,en.2.2 t get,en.1⟩
  have edit := (cmp.paired ft step step (gate_of_same id a.action)).2.2
  obtain ⟨zero,stk,rs,cs,w,pc⟩ := edit.halted en.2.1.1 halt
  obtain ⟨_,g,_,valid,_⟩ := s.model.valid
  have atMain := valid.threads _ (packLogExt_refl g.log) c.tid
  unfold ConcGhost.ThreadAt at atMain
  rw [get] at atMain
  generalize g.threads.find? c.tid = opt at atMain
  cases atMain with
  | some h =>
    have body := h.2.2.1.body
    unfold ThreadBodyWf at body
    rw [active] at body
    obtain ⟨_,act,_,_,frames,root,_⟩ := body
    rw [stk] at frames
    rw [zero] at root
    have empty {α β} {R : α → β → Prop} {xs} (h : ListMatches R [] xs) : xs = [] := by
      cases xs <;> first | rfl | cases h
    rw [empty frames] at root
    unfold transition at step
    rw [pc] at step
    change resume p.wordWidth _ _ _ = _ at step
    unfold resume at step
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    rw [stk] at step
    generalize a.action = action at step
    cases Option.some.inj step
    dsimp only [finish] at halt ⊢
    rw [zero] at halt
    cases ConcStatus.halted.inj halt
    rw [← tid,zero]
    exact ⟨_,_,_,_,SortedMap.find?_insert_same ..,rfl,act.func,root⟩

theorem exists_shot (s : DetState p types) (en : Enabled p s.state c) :
    ∃ b y, Shot s c b y := by
  obtain ⟨z,e,run,_⟩ := s.model.progress c en
  exact ⟨e,s.advance en run (mainReturn_of_step s en run),rfl,en,run⟩

theorem Shot.update (one : Shot s c a x) : Update s.state s.state x.state x.state a := by
  have id : Same s.state s.state :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
  exact (one.compare one rfl (id.before s.model s.model) rfl (gate_of_same id a.action)).2

theorem gate_of_sep (one : Shot s c a x) (apart : IndependentEvents a b) :
    Gate s.state x.state b.action := by
  have h := one.update
  have sep := apart.2
  generalize b.action = e at sep ⊢
  cases e <;> try trivial
  case spawn k =>
    intro fresh
    subst k
    exact h.tid.frame fun hit => sep.children _ hit (.inl (.head _))
  case join k =>
    rintro ⟨t,vs,get,done⟩
    apply (h.threads k).frame
    rintro (eq | ⟨hit,_⟩)
    · obtain ⟨_,find,live⟩ := one.actor.2
      rw [eq,find] at get
      cases Option.some.inj get
      rw [live] at done
      contradiction
    exact sep.children _ hit (.inr (.head _))
  case alloc l _ _ _ =>
    intro fresh
    subst l
    exact Prod.mk.inj (h.addr.frame fun hit => sep.leftLife _ hit (.inl (.inr (.head _))))
  case ordStore l o n ts =>
    apply rangeEq
    intro i lo hi
    exact (h.bytes l i).frame fun hit =>
      sep.leftWrites _ _ hit (.inr (.inl ⟨o,n,.head _,lo,hi⟩))

theorem same_of_update (h : Same s.state r.state)
    (w : Update s.state r.state x.state y.state a) : Same x.state y.state := by
  have fixedEq : fixed s.state = fixed r.state := by
    unfold fixed
    rw [h.static,h.code,h.slices,h.fence,h.sc,h.caps]
  obtain ⟨st,rest⟩ := Prod.mk.inj (w.shared.1.symm.trans (fixedEq.trans w.shared.2))
  obtain ⟨code,rest⟩ := Prod.mk.inj rest
  obtain ⟨sl,rest⟩ := Prod.mk.inj rest
  obtain ⟨fe,rest⟩ := Prod.mk.inj rest
  obtain ⟨sc,caps⟩ := Prod.mk.inj rest
  obtain ⟨addr,next⟩ := Prod.mk.inj (w.addr.eq (pairEq Prod.mk h.addr h.next))
  exact ⟨SortedMap.ext fun i => (w.threads i).eq (by rw [h.threads]),
    w.status,w.tid.eq h.tid,addr,next,st,code,fun i => (w.blocks i).eq (h.blocks i),
    fun l i => (w.bytes l i).eq (h.msgs l i),sl,fe,sc,caps⟩

theorem update_swap (left : Active s.state a.tid) (right : Active s.state b.tid)
    (sep : IndependentEvents a b)
    (l : Update s.state y.state x.state v.state a)
    (k : Update s.state x.state y.state u.state b) : Same u.state v.state := by
  have status := (k.status.symm.trans (k.localRun sep.2.rightLocal ⟨_,sep.1,left⟩)).trans
    ((l.localRun sep.2.leftLocal ⟨_,Ne.symm sep.1,right⟩).symm.trans l.status)
  have fixedEq := k.shared.2.symm.trans (l.shared.1.symm.trans (k.shared.1.trans l.shared.2))
  obtain ⟨st,rest⟩ := Prod.mk.inj fixedEq
  obtain ⟨code,rest⟩ := Prod.mk.inj rest
  obtain ⟨sl,rest⟩ := Prod.mk.inj rest
  obtain ⟨fe,rest⟩ := Prod.mk.inj rest
  obtain ⟨sc,caps⟩ := Prod.mk.inj rest
  have life (i) (p : (Footprint.ofAction a.action).ChangesLifetime i)
      (q : (Footprint.ofAction b.action).ChangesLifetime i) := sep.2.leftLife i p (.inl q)
  obtain ⟨addr,next⟩ := Prod.mk.inj (l.addr.swap k.addr (life _))
  exact ⟨SortedMap.ext fun i => (l.threads i).swap (k.threads i) (Slot.disjoint left right sep),
    status,l.tid.swap k.tid (sep.2.children _),addr,next,st,code,
    fun i => (l.blocks i).swap (k.blocks i) (life i),
    fun i j => (l.bytes i j).swap (k.bytes i j) (fun f g => sep.2.leftWrites _ _ f (.inr g)),
    sl,fe,sc,caps⟩

theorem same_snapshot (h : Same s.state r.state) (lim : s.limit = r.limit) :
    (Ren.snapshot p types).rel .id s.state r.state := by
  have io := s.model.io.trans r.model.io.symm
  have mmio := s.model.mmio.trans r.model.mmio.symm
  have phases := s.model.phases.trans r.model.phases.symm
  have origins := s.model.origins.trans r.model.origins.symm
  refine ⟨?_,?_,h.tid,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg Ren.control h.status
  · intro i
    dsimp only
    rw [h.threads]
    exact (Ren.thread p types).opt.refl _
  · change (_,_,_,_,_) = (_,_,_,_,_)
    rw [h.code,h.next,phases,io,mmio]
  · intro i
    change (Ren.key false (fun k => k)).opt.rel .id (s.state.heap.raw.staticLocs.lookup i) _
    rw [h.static]
    exact (Ren.key false (fun k => k)).opt.refl _
  · intro l
    dsimp only
    rw [h.raw s.model (lim.symm ▸ r.model) l]
    exact Ren.block.opt.refl _
  · change Ren.view.rel .id s.state.heap.scFenceView _
    rw [h.fence]
    exact Ren.view.refl _
  · change Ren.view.rel .id s.state.heap.scLoc _
    rw [h.sc]
    exact Ren.view.refl _
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro l
      dsimp only
      rw [h.slices]
      exact Ren.view.opt.refl _
    · intro l
      dsimp only
      rw [origins]
      exact Ren.origin.opt.refl _
    · intro l
      dsimp only
      rw [h.msgs]
      exact Ren.message.seq.refl _

end Det

namespace Det
variable {p types} {s r x y : DetState p types} {a b : ConcEvent} {c : SchedChoice}

/-- Recover the allocator or spawner named by the event. In particular
a valid cell request with space cannot take the failure arm. -/
theorem Shot.fit (one : Shot s c a x) {t} (get : s.state.threads.find? c.tid = some t)
    (gate : Gate s.state r.state a.action)
    (overflow : (Footprint.ofAction a.action).isEffect = true → s.state.nextAddr = r.state.nextAddr) :
    AllocFit p.wordWidth r.state t := by
  obtain ⟨ft,z,u,_,step,_⟩ := one.unpack get
  have fit := one.enabled.2.2 t get
  have choice := one.enabled.1
  generalize a.action = e at step gate overflow
  unfold AllocFit at fit ⊢
  unfold transition at step
  cases pc : t.expr <;> rw [pc] at step fit <;> try trivial
  case step i next =>
    cases i <;> try trivial
    rename_i op
    cases op <;> try trivial
    dsimp only at step
    unfold memory at step
    dsimp only at step
    split at step
    · cases Option.some.inj step
      rw [← overflow rfl]
      exact fit
    · unfold allocate at step
      obtain ⟨⟨l,h⟩,alloc,step⟩ := option_bind_some step
      cases Option.some.inj step
      rw [← (gate (ViewHeap.allocBlock_fresh alloc).2.1).1]
      exact fit
  case branch cond arms =>
    obtain ⟨⟨i,w,v,f⟩,narrowing,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases Option.some.inj step
    cases cond <;> try trivial
    case brSpawn =>
      unfold narrow at narrowing
      dsimp only at narrowing
      split at narrowing
      · rename_i fail
        rcases eitherTrue.mp fail with fail | fail
        · rw [choice.2.2] at fail; contradiction
        exact False.elim (Nat.not_le_of_lt fit (of_decide_eq_true fail))
      obtain ⟨ch,spawned,narrowing⟩ := option_bind_some narrowing
      unfold spawn at spawned
      obtain ⟨_,_,spawned⟩ := option_bind_some spawned
      obtain ⟨_,_,spawned⟩ := option_bind_some spawned
      obtain ⟨_,_,spawned⟩ := option_bind_some spawned
      cases Option.some.inj spawned
      cases Option.some.inj narrowing
      rw [← gate rfl]
      exact fit
    case brAllocCell =>
      intro n a size align pow le
      have room := fit n a size align pow le
      unfold narrow at narrowing
      dsimp only at narrowing
      obtain ⟨_,h,narrowing⟩ := option_bind_some narrowing
      cases Option.some.inj (align.symm.trans h)
      split at narrowing
      · rename_i fail
        rcases eitherTrue.mp fail with fail | fail
        · rw [choice.2.1,pow] at fail; contradiction
        exact False.elim (Nat.not_lt_of_le le (of_decide_eq_true fail))
      obtain ⟨_,h,narrowing⟩ := option_bind_some narrowing
      cases Option.some.inj (size.symm.trans h)
      obtain ⟨l,g,ag⟩ := s.model.vacant n a pow room
      unfold allocate at narrowing
      rw [choice.1] at narrowing
      dsimp only [Option.getD] at narrowing
      rw [ag] at narrowing
      cases Option.some.inj narrowing
      rw [← (gate (ViewHeap.allocBlock_fresh ag).2.1).1]
      exact room

theorem Shot.reenable (one : Shot s c a x)
    (running : r.state.status = .running)
    (actor : s.state.threads.find? c.tid = r.state.threads.find? c.tid)
    (gate : Gate s.state r.state a.action)
    (overflow : (Footprint.ofAction a.action).isEffect = true → s.state.nextAddr = r.state.nextAddr) :
    Enabled p r.state c := by
  obtain ⟨t,get,tid,active,live,sched⟩ := one.enabled.2.1.2
  refine ⟨one.enabled.1,⟨running,t,actor.symm.trans get,tid,active,live,?_⟩,
    fun v hv => one.fit (actor.trans hv) gate overflow⟩
  obtain ⟨_,_,_,_,step,_⟩ := one.unpack get
  have atom := (s.model.safe _ _ get).2.2.1
  unfold transition at step
  generalize a.action = e at step gate
  cases pc : t.expr <;> rw [pc] at step sched atom <;> try trivial
  case step i next =>
    cases i <;> try trivial
    case mem op =>
      cases op <;> try trivial
      intro addr eq
      rw [one.enabled.1.1] at eq
      contradiction
    case effect op => cases op <;> first | trivial | cases atom
  case threadJoin =>
    obtain ⟨k,child,vs,key,ne,find,done,alive⟩ := sched
    obtain ⟨_,key',step⟩ := option_bind_some step
    cases Option.some.inj (key.symm.trans key')
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,step⟩ := option_bind_some step
    cases Option.some.inj step
    exact ⟨k,child,vs,key,ne,(gate ⟨_,_,find,done⟩).symm.trans find,done,alive⟩

end Det

namespace Det
variable {p types} {s r x y : DetState p types} {a b : ConcEvent} {c d : SchedChoice}

theorem same_tests (same : Same s.state r.state) (lim : s.limit = r.limit) :
    Tests .id s r := by
  intro cs z path
  induction path generalizing r with
  | @nil s => exact ⟨r,.nil,same_snapshot same lim⟩
  | @cons s x z c cs mv tail ih =>
    obtain ⟨lx,en,e,step⟩ := mv
    have one : Shot s c e x := ⟨lx,en,step⟩
    have gate := gate_of_same same e.action
    have actor := congrArg (fun ts : SortedMap Nat ThreadState => ts.find? c.tid) same.threads
    have enabled := one.reenable (r := r) (same.status.symm.trans en.2.1.1) actor gate
      (fun _ => same.addr)
    obtain ⟨b,y,two⟩ := exists_shot r enabled
    have comp := one.compare two lim (same.before s.model (lim.symm ▸ r.model)) actor gate
    have after := same_of_update (s := s) (r := r) (x := x) (y := y) same comp.2
    obtain ⟨w,run,snap⟩ := ih after (lx.symm.trans (lim.trans two.limit))
    have edge : Move r c y := ⟨two.limit,enabled,b,two.run⟩
    exact ⟨w,.cons edge run,snap⟩

theorem same_sim (same : Same s.state r.state) (lim : s.limit = r.limit) :
    ConcNamingSim p types .id s r :=
  ⟨rfl,same_tests same lim,same_tests same.symm lim.symm⟩

/-- Move the second actor across the first. Its original scheduler
choice works, including the original thread and timestamp fields. -/
theorem residual (one : Shot s c a x) (two : Shot s d b y) (apart : IndependentEvents a b) :
    ∃ u, Shot x d b u ∧ Update s.state x.state y.state u.state b := by
  have live := two.actor.2
  have act := one.update
  have running := act.localRun apart.2.leftLocal ⟨_,Ne.symm apart.1,live⟩
  have actor : s.state.threads.find? d.tid = x.state.threads.find? d.tid := by
    rw [← two.actor.1]
    exact (act.threads _).frame fun h => h.elim (Ne.symm apart.1) (fun k => k.2 live)
  have gate := gate_of_sep one apart
  have enabled := two.reenable (r := x) running actor gate fun e =>
    False.elim (Bool.noConfusion (apart.2.rightLocal.symm.trans e))
  obtain ⟨f,u,shot⟩ := exists_shot x enabled
  obtain ⟨rfl,across⟩ := two.compare shot one.limit act.grows actor gate
  exact ⟨u,shot,across⟩

end Det

/-- The two residuals have the original labels. The allocation and spawn
counters each have at most one writer in the peak. Ordinary histories
are compared in byte order, so the endpoint naming is the identity. -/
theorem stepConc_footprints (p types) :
    Conc.Footprints (DetStep p types) (ConcNamingSim p types) where
  commute := by
    rintro s x y a b ⟨lx,c,en,run⟩ ⟨ly,d,en',run'⟩ tid sep
    have one : Det.Shot s c a x := ⟨lx,en,run⟩
    have two : Det.Shot s d b y := ⟨ly,en',run'⟩
    have apart : IndependentEvents a b := ⟨tid,sep⟩
    obtain ⟨u,bu,down⟩ := Det.residual one two apart
    obtain ⟨v,av,across⟩ := Det.residual two one apart.symm
    have same := Det.update_swap (s := s) (x := x) (y := y) (u := u) (v := v)
      one.actor.2 two.actor.2 apart across down
    exact ⟨u,v,.id,⟨bu.limit,d,bu.enabled,bu.run⟩,⟨av.limit,c,av.enabled,av.run⟩,
      Det.same_sim same ((lx.trans bu.limit).symm.trans (ly.trans av.limit))⟩

/-! ## Initialization and preservation of the syntactic restriction

An arbitrary well-typed continuation need not be a subexpression of a
function in the program. Track the continuations installed by the machine,
including the dynamic loop enclosing each lexical join point. -/
namespace Det.Control

def Loop (l : Option JoinTarget) := ∀ j, l = some j → Safe j.2

structure Targets (js : SortedMap JoinId JoinTarget)
    (ls : SortedMap JoinId (Option JoinTarget)) (l : Option JoinTarget) : Prop where
  jump : ∀ i j, js.find? i = some j → Safe j.2
  saved : ∀ i, Loop ((ls.find? i).getD none)
  loop : Loop l

def Good (t : ThreadState) : Prop :=
  Safe t.expr ∧ Targets t.joins t.joinLoops t.loopTarget ∧
  ∀ f ∈ t.callStack, Safe f.next ∧ Targets f.joins f.joinLoops f.loopTarget

def Table (ts : SortedMap Nat ThreadState) := ∀ i t, ts.find? i = some t → Good t

variable {p : Prog} {t u : ThreadState} {s : ConcState} {c : SchedChoice} {limit : Nat}

theorem Table.put {ts i} (tab : Table ts) (good : Good u) : Table (ts.insert i u) := by
  intro j v hit
  by_cases eq : j = i
  · subst j
    rw [SortedMap.find?_insert_same] at hit
    cases hit; exact good
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  exact tab _ _ hit

theorem Targets.add {js ls l} (tgt : Targets js ls l) (i rs e) (body : Safe e) :
    Targets (js.insert i (rs,e)) (ls.insert i l) l := by
  refine ⟨?_,?_,tgt.loop⟩
  · intro j target hit
    by_cases eq : j = i
    · subst j; rw [SortedMap.find?_insert_same] at hit; cases hit; exact body
    rw [SortedMap.find?_insert_ne _ _ eq] at hit; exact tgt.jump _ _ hit
  intro j
  by_cases eq : j = i
  · subst j; rw [SortedMap.find?_insert_same]; exact tgt.loop
  rw [SortedMap.find?_insert_ne _ _ eq]; exact tgt.saved _

private theorem fold {α : Type} {xs : List α} {f : ThreadState → α → ThreadState}
    (good : Good t) (keep : ∀ t a, Good t → Good (f t a)) : Good (xs.foldl f t) := by
  induction xs generalizing t with
  | nil => exact good
  | cons a xs ih => exact ih (keep _ _ good)

theorem Good.bind {ds vs} (g : Good t) (run : t.bindVals ds vs = some u) : Good u := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases Option.some.inj run
  exact fold g (by rintro _ ⟨_,_⟩ a; exact a)

theorem Good.move {ds rs} (g : Good t) (run : t.moves ds rs = some u) : Good u := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases Option.some.inj run
  exact g

theorem Good.unpack {ds rs zs} (g : Good t) (run : t.unpack rs ds zs = some u) : Good u := by
  obtain ⟨_,move,run⟩ := option_bind_some run
  cases Option.some.inj run
  exact fold (g.move move) (fun _ _ h => h)

theorem start {i k f vs} (det : DetProg p) (get : p.lookupFunc? k = some f)
    (run : startThread i f vs = some u) : Good u := by
  apply Good.bind _ run
  refine ⟨safe_body det (List.mem_of_find?_eq_some get),⟨?_,?_,?_⟩,?_⟩
  · intro _ _ e; cases e
  · intro _ _ e; cases e
  · intro _ e; cases e
  · intro _ m; cases m

private def Check {α : Type} (P : α → Prop) (x : Option α) := ∀ z, x = some z → P z

private theorem read {α β : Type} {P : β → Prop} {x : Option α} {f : α → Option β}
    (k : ∀ a, x = some a → Check P (f a)) : Check P (x >>= f) := by
  intro z eq
  obtain ⟨a,hit,eq⟩ := option_bind_some eq
  exact k a hit z eq

private theorem done {α : Type} {P : α → Prop} {a : α} (h : P a) : Check P (some a) :=
  fun _ eq => Option.some.inj eq ▸ h

private theorem dead {α : Type} {P : α → Prop} : Check P none := by intro _ eq; cases eq

private def Ready (ch : Change) := Table ch.1.threads ∧ Good ch.2.1

section
variable (tab : Table s.threads) (g : Good t)
include tab g

private theorem load {ww : WordWidth} (ft i ds) : Check Ready (Conc.load ww ft s t i ds) := by
  apply read; intro ty _
  cases ty <;> try exact dead
  apply read; rintro ⟨_,_⟩ _
  apply read; intro _ _
  apply read; intro _ _
  apply read; intro _ _
  apply read; intro _ bind
  exact done ⟨tab,fold (g.bind bind) (by rintro _ ⟨_,_⟩ h; exact h)⟩

private theorem store (i delta bs) : Check Ready (Conc.store s t i delta bs) := by
  apply read; rintro ⟨_,_⟩ _
  apply read; rintro ⟨_,_⟩ _
  exact done ⟨tab,g⟩

private theorem alloc {ww : WordWidth} (addr n a len ptr al stack) :
    Check Ready (allocate ww s t addr n a len ptr al stack) := by
  apply read; rintro ⟨_,_⟩ _
  cases stack <;> exact done ⟨tab,g⟩

private theorem free (i stack) : Check Ready (Conc.free s t i stack) := by
  apply read; rintro ⟨_,n⟩ _
  cases n <;> try exact dead
  apply read; intro _ _
  apply read; intro _ _
  apply read; intro _ _
  split
  · exact done ⟨tab,g⟩
  split <;> try exact dead
  apply read; intro _ _; exact done ⟨tab,g⟩

private theorem memory (ft op) : Check Ready (Conc.memory p ft limit c s t op) := by
  cases op
  case load | take => exact load tab g _ _ _
  case popStack | freeCell => exact free tab g _ _
  case pushStack =>
    unfold Conc.memory
    dsimp only
    split
    · exact done ⟨tab,g⟩
    exact alloc tab g _ _ _ _ _ _ _
  case store | put =>
    apply read; intro ty _
    cases ty <;> try exact dead
    apply read; intro _ _
    apply read; intro _ _
    exact store tab g _ _ _
  case putTag =>
    apply read; intro _ _
    dsimp only
    split
    · exact done ⟨tab,g⟩
    exact store tab g _ _ _
  case mkPack _ _ _ _ _ tag _ _ _ _ _ =>
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ move
    cases tag <;> exact done ⟨tab,fold (g.move move) (fun _ _ h => h)⟩
  case openPack =>
    apply read; intro _ run
    exact done ⟨tab,g.unpack run⟩
  case ptrSplit =>
    apply read; rintro ⟨_,_⟩ _
    apply read; intro _ move
    apply read; intro _ _
    have gu := g.move move
    exact done ⟨tab,gu⟩
  case ptrJoin | mkClosure =>
    apply read; intro _ move; exact done ⟨tab,g.move move⟩
  all_goals repeat first | exact done ⟨tab,g⟩ | apply read; intro _ _

private theorem matchArm (ft k i specs) :
    Check (fun a => Ready a.2) (Conc.matchArm p ft s t k i specs) := by
  apply read; intro ty _
  rename_i hit
  clear hit
  cases ty <;> try exact dead
  rename_i ty owner _ _
  cases ty <;> try exact dead
  apply read; intro _ _
  apply read; intro _ _
  apply read; rintro ⟨_,_⟩ _
  apply read; intro _ _
  apply read; intro _ _
  apply read; intro _ _
  cases owner <;> cases specs <;> try exact dead
  · apply read; intro _ _; exact done ⟨tab,g⟩
  · apply read; intro _ _
    apply read; intro _ _
    exact done ⟨tab,fold g (by rintro _ ⟨⟨_,_⟩,_⟩ h; exact h)⟩

end
end Det.Control

namespace Det.Control

private theorem arm {k : Prog.Feature} {arms i e}
    (tail : Prog.usesArms k arms = false) (hit : listGet arms i = some e) :
    Prog.uses k e = false := by
  induction arms generalizing i with
  | nil => cases hit
  | cons a es ih =>
    obtain ⟨hd,tl⟩ := Bool.or_eq_false_iff.mp tail
    cases i with
    | zero => cases hit; exact hd
    | succ => exact ih tl hit

variable {p : Prog} {t : ThreadState} {s : ConcState} {c : SchedChoice} {limit : Nat}

private theorem enter (det : DetProg p) (g : Good t) (h k rs) :
    Check Good (Conc.enter p h t k rs) := by
  unfold Conc.enter
  cases k <;> dsimp only [Option.bind_eq_bind,Option.bind_some,pure]
  case extern => exact dead
  case' indirect =>
    apply read; intro _ _
    apply read; intro _ _
  case' closure =>
    apply read; rintro ⟨_,_⟩ _
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ _
  all_goals
    apply read; intro _ hit
    apply read; intro _ _
  case' closure =>
    split <;> try exact dead
    apply read; intro _ _
  all_goals
    apply read; intro _ beginAt
    have entry := start det hit beginAt
    exact done ⟨entry.1,entry.2.1,g.2.2⟩

private theorem narrow (det : DetProg p) (tab : Table s.threads)
    (g : Good t) (ft cond arms) (pc : t.expr = .branch cond arms) :
    Check (fun a => Ready a.2) (Conc.narrow p ft c s t cond) := by
  have addr := g.1.2.2.2
  rw [pc] at addr
  cases cond
  case brAligned | brAdj => cases addr
  case brPoolCastPod =>
    have al := ElemTy.align?_of_isAlign1 (ww := p.wordWidth) (schema := p.schema) (Prog.poolCast_align1 addr)
    rw [Conc.narrow,al]
    apply read; intro _ _
    dsimp only [Option.bind_eq_bind,Option.bind_some,ite_eq_left (show (1 == 1) = true by rfl)]
    apply read; intro _ _
    apply read; intro _ mv
    have moved := g.move mv
    split
    · exact done ⟨tab,moved⟩
    exact done ⟨tab,g⟩
  case brMatch => exact matchArm tab g _ _ _ _
  case brOpenPack =>
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ unpack
    exact done ⟨tab,g.unpack unpack⟩
  case brSpawn =>
    unfold Conc.narrow
    dsimp only
    split
    · exact done ⟨tab,g⟩
    apply read; intro ch run
    obtain ⟨_,get,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,entry,run⟩ := option_bind_some run
    cases Option.some.inj run
    have child := start det get entry
    exact done ⟨tab.put child,g⟩
  case brAllocCell =>
    apply read; intro _ _
    split
    · exact done ⟨tab,g⟩
    apply read; intro _ _
    split
    · exact done (alloc tab g _ _ _ _ _ _ _ _ (by assumption))
    exact done ⟨tab,g⟩
  case brNz =>
    apply read; intro _ _
    apply read; intro ty hit
    clear hit
    cases ty <;> try exact dead
    case' bits b => cases b <;> try exact dead
    all_goals
      first
      | dsimp only; split <;> exact done ⟨tab,g⟩
      | apply read; intro _ mv
        dsimp only
        split
        · exact done ⟨tab,g.move mv⟩
        exact done ⟨tab,g⟩
  case brLt | brLe =>
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ mv
    dsimp only
    split
    · exact done ⟨tab,g.move mv⟩
    exact done ⟨tab,g⟩
  case brHasFeat => exact done ⟨tab,g⟩
  case brSwitch => apply read; intro _ _; exact done ⟨tab,g⟩
  case brLtIdx =>
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ _
    dsimp only
    split <;> exact done ⟨tab,g⟩
  case brUnconsLen | brTakeBytes | brDivLen =>
    apply read; intro _ _
    dsimp only
    split <;> exact done ⟨tab,g⟩

private theorem jump (tab : Table s.threads) (g : Good t) (dest rs) (safe : Safe dest.2) :
    Check Ready (Conc.jump s t dest rs) := by
  apply read; intro _ mv
  exact done ⟨tab,safe,(g.move mv).2⟩

private theorem transfer (det : DetProg p) (tab : Table s.threads) (g : Good t) (ft) :
    Check Ready (transition p ft zeroMmio noExtern limit s t c) := by
  obtain ⟨io,mm,atom,addr⟩ := g.1
  have ctrl := g.2.1
  unfold transition
  cases pc : t.expr <;> rw [pc] at io mm atom addr
  case step instr next =>
    have ok : Good {t with expr := next} :=
      ⟨⟨(Bool.or_eq_false_iff.mp io).2,(Bool.or_eq_false_iff.mp mm).2,
         (Bool.or_eq_false_iff.mp atom).2,(Bool.or_eq_false_iff.mp addr).2⟩,g.2⟩
    cases instr with
    | pure => apply read; intro _ _; exact done ⟨tab,ok⟩
    | mem => exact memory tab ok _ _
    | effect op => cases op <;> first | cases io | cases mm | cases atom
    | ghost op =>
      cases op <;> first | cases atom | exact done ⟨tab,ok⟩ | skip
      case' deposit => apply read; intro _ _
      all_goals apply read; intro _ mv; exact done ⟨tab,ok.move mv⟩
  case call k rs cs ds es sub q next =>
    unfold call
    dsimp only
    split
    · exact done ⟨tab,g⟩
    split
    · rw [det.2.2.2.2.2.2.1]; exact dead
    apply read; intro _ run
    have entry := enter det g _ _ _ _ run
    refine done ⟨tab,entry.1,entry.2.1,?_⟩
    intro f m
    cases m with
    | head =>
      rw [Prog.uses] at io mm atom addr
      exact ⟨⟨(Bool.or_eq_false_iff.mp io).2,(Bool.or_eq_false_iff.mp mm).2,
        (Bool.or_eq_false_iff.mp atom).2,(Bool.or_eq_false_iff.mp addr).2⟩,ctrl⟩
    | tail _ m => exact g.2.2 _ m
  case tailCall =>
    apply read; intro _ _
    apply read; intro _ run
    exact done ⟨tab,enter det g _ _ _ _ run⟩
  case ret =>
    apply read; intro _ _
    apply read; intro _ _
    split
    · exact done ⟨tab,g⟩
    rename_i f fs eq
    have frames := g.2.2
    rw [eq] at frames
    obtain ⟨next,targets⟩ := frames _ (.head _)
    apply read; intro _ _
    exact done ⟨tab,next,targets,fun _ m => frames _ (.tail _ m)⟩
  case threadJoin =>
    apply read; intro _ _
    apply read; intro _ get
    apply read; intro _ _
    apply read; intro _ _
    apply read; intro _ run
    have bound := Good.bind (t := t.advance _) g run
    have child := tab _ _ get
    rw [Prog.uses] at io mm atom addr
    exact done ⟨tab.put child,⟨(Bool.or_eq_false_iff.mp io).2,(Bool.or_eq_false_iff.mp mm).2,
      (Bool.or_eq_false_iff.mp atom).2,(Bool.or_eq_false_iff.mp addr).2⟩,bound.2⟩
  case jp =>
    rw [Prog.uses] at io mm atom addr
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp io).2
    obtain ⟨d,e⟩ := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp mm).2
    obtain ⟨f,g'⟩ := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp atom).2
    obtain ⟨h,i⟩ := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp addr).2
    exact done ⟨tab,⟨b,e,g',i⟩,ctrl.add _ _ _ ⟨a,d,f,h⟩,g.2.2⟩
  case jmp j _ _ _ =>
    apply read; intro _ hit
    apply jump tab _ _ _ (ctrl.jump _ _ hit)
    exact ⟨⟨io,mm,atom,addr⟩,{ctrl with loop := ctrl.saved j},g.2.2⟩
  case loop _ _ _ ps _ _ body =>
    have ok : Safe body := ⟨(Bool.or_eq_false_iff.mp (by rw [Prog.uses] at io; exact io)).2,
      (Bool.or_eq_false_iff.mp (by rw [Prog.uses] at mm; exact mm)).2,
      (Bool.or_eq_false_iff.mp (by rw [Prog.uses] at atom; exact atom)).2,
      (Bool.or_eq_false_iff.mp (by rw [Prog.uses] at addr; exact addr)).2⟩
    apply jump tab _ (ps.map Prod.fst,body) _ ok
    exact ⟨⟨io,mm,atom,addr⟩,{ctrl with loop := fun _ eq => by cases eq; exact ok},g.2.2⟩
  case contLoop =>
    apply read; intro _ hit
    exact jump tab g _ _ (ctrl.loop _ hit)
  case branch cond arms =>
    apply read; rintro ⟨i,_,_,_⟩ run
    apply read; intro _ hit
    have ok := narrow det tab g ft cond arms pc _ run
    rw [Prog.uses] at io mm atom addr
    exact done ⟨ok.1,⟨arm (Bool.or_eq_false_iff.mp io).2 hit,
      arm (Bool.or_eq_false_iff.mp mm).2 hit,arm (Bool.or_eq_false_iff.mp atom).2 hit,
      arm (Bool.or_eq_false_iff.mp addr).2 hit⟩,ok.2.2⟩
  case exit => apply read; intro _ _; exact done ⟨tab,g⟩
  case trap => exact done ⟨tab,g⟩

theorem Table.step {types y e} (det : DetProg p) (tab : Table s.threads)
    (run : Run p types limit s c = .ok y e) : Table y.threads := by
  unfold Run stepConc at run
  split at run <;> try contradiction
  rename_i t _ hit
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i step
  have ok := transfer det tab (tab _ t hit) _ _ step
  cases run
  exact ok.1.put ok.2

theorem Table.init {args code startAddr} (det : DetProg p)
    (init : initConcState p args code startAddr = some s) : Table s.threads := by
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,get,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,entry,init⟩ := option_bind_some init
  cases init
  exact Table.put (by intro _ _ e; cases e) (start det get entry)

end Det.Control

end LambekSpec
