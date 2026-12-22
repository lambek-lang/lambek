import LambekSpec.ConcStateWf

/-! Static stack certificates and constructive scheduling for the concurrent machine. -/
namespace LambekSpec
open Verify TypeReplay

variable {p : Prog} {types : ProgTypes} {limit : Nat} {s s' : ConcState} {c : SchedChoice}
  {mmio : MmioOracle} {ext : ExternOracle} {ev : ConcEvent} {env : Env} {g g' : ConcGhost}

/-- Only a stack allocation needs headroom in the virtual address space. -/
def StepAddrFits (ww : WordWidth) (s : ConcState) (c : SchedChoice) : Prop :=
  ∀ t, s.threads.find? c.tid = some t →
    match t.expr with
    | .step (.mem (.pushStack n a ..)) _ =>
      let addr := c.allocAddr.getD (paddedStackBytes s.nextAddr a)
      0 < addr ∧ addr % a = 0 ∧ addr + n < ww.maxAddr
    | _ => True

def CleanStep (s : ConcState) (ev : ConcEvent) : Prop :=
  s.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow

def MainLive (s : ConcState) : Prop :=
  s.status = .running → ∃ t, s.threads.find? 0 = some t ∧ t.completed = none

def HandleOrder (_s : ConcState) (g : ConcGhost) : Prop :=
  ∀ tid tg k, g.threads.find? tid = some tg →
    tg.threadWorld.lookup (.threadHandle k) ≠ .empty → tid < k

/-- Only spawning can extend a thread's handle set. Joining can remove a key. -/
structure OrderStep (s : ConcState) (g : ConcGhost) (c : SchedChoice)
    (_s' : ConcState) (g' : ConcGhost) (ev : ConcEvent) : Prop where
  keep : ∀ tid tg k, tid ≠ c.tid → g.threads.find? tid = some tg →
    tg.threadWorld.lookup (.threadHandle k) ≠ .empty →
    ∃ next, g'.threads.find? tid = some next ∧ next.threadWorld.lookup (.threadHandle k) ≠ .empty
  origin : ∀ tid tg k, g'.threads.find? tid = some tg →
    tg.threadWorld.lookup (.threadHandle k) ≠ .empty →
    (∃ old, g.threads.find? tid = some old ∧ old.threadWorld.lookup (.threadHandle k) ≠ .empty) ∨
    (tid = c.tid ∧ ev.action = .spawn k ∧ k = s.nextTid ∧ c.tid < s.nextTid)

theorem HandleOrder.step (old : HandleOrder s g) (edge : OrderStep s g c s' g' ev) :
    HandleOrder s' g' := by
  intro tid tg k hit held
  rcases edge.origin tid tg k hit held with ⟨a,h,f⟩ | ⟨rfl,_,rfl,lt⟩
  · exact old tid a k h f
  · exact lt

theorem HandleOrder.init {f args h log i w0 w x next start}
    (idx : index p = some env) (pk : packsOK env = true)
    (entry : InitEntryOk p f args h log i w0 w) :
    HandleOrder (ConcInit.initial h start f args) (ConcInit.ghost f x i w next) := by
  intro tid tg k hit held
  change (SortedMap.empty.insert 0 (ConcInit.ghostThread f x i w)).find? tid = some tg at hit
  by_cases eq : tid = 0
  · subst tid
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    exact (held ((ConcInit.entryKeys) idx pk entry _ (ConcInit.Future.child))).elim
  rw [SortedMap.find?_insert_ne _ _ eq, SortedMap.find?_empty] at hit
  cases hit

namespace Progress

private theorem live {tid t} (valid : ConcGhost.Valid p types s env g)
    (hit : s.threads.find? tid = some t) (active : t.completed = none) :
    ∃ a, g.threads.find? tid = some a ∧ t.tid = tid ∧ tid < s.nextTid ∧
      ThreadWf p types env s g.log g.pools g.atoms t a ∧
      HandleMatches env s g.threads a.toActivation := by
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [hit] at rel
  cases h : g.threads.find? tid <;> rw [h] at rel
  · cases rel
  cases rel with
  | some ok => exact ⟨_,rfl,ok.1,ok.2.1,ok.2.2.1,(ok.2.2.2 active).1⟩

private theorem largest (n : Nat) (main : ∃ t, s.threads.find? 0 = some t ∧ t.completed = none) :
    ∃ k t, s.threads.find? k = some t ∧ t.completed = none ∧
      ∀ j u, s.threads.find? j = some u → u.completed = none → j ≤ n → j ≤ k := by
  induction n with
  | zero =>
    obtain ⟨t,h,a⟩ := main
    exact ⟨0,t,h,a,fun _ _ _ _ le => le⟩
  | succ n ih =>
    obtain ⟨k,t,h,a,m⟩ := ih
    by_cases next : (s.threads.find? (n+1)).any (fun u => u.completed.isNone) = true
    · cases e : s.threads.find? (n+1) with
      | none => rw [e] at next; cases next
      | some u =>
        rw [e] at next
        exact ⟨_,u,e,Option.isNone_iff_eq_none.mp next,fun _ _ _ _ le => le⟩
    refine ⟨k,t,h,a,fun j u hj hu le => m j u hj hu ?_⟩
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_le_of_ne le
    intro eq
    subst j
    apply next
    rw [hj]
    change u.completed.isNone = true
    rw [hu]; rfl

private theorem share {x y w : WorldPerm} {key d} (op : PCM.op x y = some w)
    (h : x.lookup key = .share d) : ∃ d', w.lookup key = .share d' := by
  have a := SortedFinMap.op_lookup op key
  rw [h] at a
  exact perm_op_share_left a

private theorem held {h pools atoms log R tid frame v i cs w name fn σ k}
    (vis : CapListVis p h pools atoms log R tid frame v i cs w)
    (mem : CapTy.threadHandle name fn σ ∈ cs) (id : i.evalNom .handle name = some k) :
    ∃ d, w.lookup (.threadHandle k) = .share d := by
  induction cs generalizing w with
  | nil => cases mem
  | cons cap cs ih =>
    cases vis with
    | cons hd tl op =>
      cases mem with
      | head =>
        cases hd with
        | flat den =>
          rw [denoteFlatCap,id,Option.map_some] at den
          cases den
          exact share op (SortedFinMap.lookup_singleton_eq _ _)
      | tail _ m =>
        obtain ⟨_,eq⟩ := ih tl m
        exact share ((PCM.op_comm _ _).trans op) eq

private theorem mapMember {α β} (f : α → β) {a xs} (mem : a ∈ xs) : f a ∈ List.map f xs := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem enabledJoin {t : ThreadState} {r tok vs cs q next}
    (valid : ConcGhost.Valid p types s env g) (order : HandleOrder s g)
    (hit : s.threads.find? t.tid = some t) (active : t.completed = none)
    (mx : ∀ k u, s.threads.find? k = some u → u.completed = none → k ≤ t.tid)
    (atJoin : t.expr = .threadJoin r tok vs cs q next) :
    ∃ k child vs, t.nat r = some k ∧ k ≠ t.tid ∧ s.threads.find? k = some child ∧
      child.completed = some vs ∧ child.joined = false := by
  obtain ⟨a,ga,_,_,tw,handles⟩ := live valid hit active
  have body := tw.body
  unfold ThreadBodyWf at body
  rw [active] at body
  obtain ⟨_,act,⟨ft,_,tr,_⟩,_,_,_,prod⟩ := body
  rw [atJoin] at tr
  obtain ⟨name,fn,σ,y,_,_,take,val,_⟩ := tr.threadJoin_inv
  have cap := (Ctx.take_inv take).1
  obtain ⟨k,u,_,_,id,find,_,free,_⟩ := handles _ _ _ _ cap
  obtain ⟨_,own⟩ := held act.resources (mapMember Prod.snd (Ctx.mem_liveCaps.mpr cap)) id
  obtain ⟨_,_,op⟩ := option_bind_some prod
  obtain ⟨_,key⟩ := share op own
  have lt := order _ _ k ga (by rw [key]; intro bad; cases bad)
  have get : y.val r = some (.threadId name) := of_decide_eq_true val
  unfold Ctx.val at get
  rw [Ctx.take_preserves_vs take] at get
  obtain ⟨v,hv,sat,_⟩ := act.regsSat _ _ get
  cases v <;> try exact False.elim sat
  rename_i n _
  have eq := Option.some.inj (id.symm.trans (show a.inst.evalNom .handle name = some n.toNat from sat.1))
  cases done : u.completed with
  | none => exact (Nat.not_lt_of_ge (mx k u find done) lt).elim
  | some vals =>
    refine ⟨k,u,vals,?_,Nat.ne_of_gt lt,find,done,free⟩
    unfold ThreadState.nat ThreadState.word
    rw [hv,eq]; rfl

end Progress

theorem conc_progress_choice (valid : ConcGhost.Valid p types s env g)
    (run : s.status = .running) (main : MainLive s) (order : HandleOrder s g) :
    ∃ tid, AdmissibleChoice p s {tid} := by
  obtain ⟨k,t,hit,active,bound⟩ := Progress.largest s.nextTid (main run)
  obtain ⟨a,_,id,_,tw,_⟩ := Progress.live valid hit active
  subst k
  have body := tw.body
  unfold ThreadBodyWf at body
  rw [active] at body
  refine ⟨t.tid,run,t,hit,rfl,active,body.1,?_⟩
  have mx (j u) (h : s.threads.find? j = some u) (a : u.completed = none) : j ≤ t.tid := by
    obtain ⟨_,_,_,lt,_⟩ := Progress.live valid h a
    exact bound j u h a (Nat.le_of_lt lt)
  split
  · exact Progress.enabledJoin valid order hit active mx ‹_›
  · exact Or.inl rfl
  · exact Or.inl rfl
  · intro addr h; cases h
  · trivial



namespace StackProof

private abbrev peak := Prog.peak
private abbrev arms := Prog.peakArms
private abbrev frames := Prog.frames
private abbrev callee := Prog.callee
private abbrev bounds := Prog.bounds

private def Extends (a b : Table Nat) := ∀ k n, a.get k = some n → b.get k = some n
private def Stable (lo : Nat) (a b : Option Nat) :=
  ∀ n, a = some n → lo ≤ n ∧ b = some n

private def both (x y : Option Nat) := do return max (← x) (← y)
private def above (k : Nat) (x : Option Nat) := do return max k (← x)
private def charge (ww : WordWidth) (k : Nat) (x y : Option Nat) := do
  return max (k + callFrameOverhead ww + (← x)) (← y)

private theorem paired {k j x y x' y'} (left : Stable j x x') (right : Stable k y y') :
    Stable k (both x y) (both x' y') := by
  intro n h
  obtain ⟨a,l,h⟩ := option_bind_some h
  obtain ⟨b,r,h⟩ := option_bind_some h
  cases h
  refine ⟨Nat.le_trans (right b r).1 (Nat.le_max_right _ _),?_⟩
  rw [(left a l).2,(right b r).2]; rfl

private theorem fixed {k j x x'} (st : Stable j x x') :
    Stable k (above k x) (above k x') := by
  intro n h
  obtain ⟨a,l,h⟩ := option_bind_some h
  cases h
  refine ⟨Nat.le_max_left _ _,?_⟩
  rw [(st a l).2]; rfl

private theorem targetStable {a b} (inc : Extends a b) (p : Prog) (t : CallTarget) :
    Stable 0 (callee p a t) (callee p b t) := by
  intro n h
  refine ⟨Nat.zero_le _,?_⟩
  cases t with
  | direct k => exact inc k n h
  | _ => exact h

private theorem stable {a b} (inc : Extends a b) (p : Prog) (e : Expr) :
    ∀ stk, Stable stk.sum (peak p a stk e) (peak p b stk e) := by
  induction e using Expr.rec (motive_2 := fun es =>
      ∀ stk, Stable stk.sum (arms p a stk es) (arms p b stk es)) with
  | step i e ih =>
    intro stk
    cases i with
    | mem op =>
      cases op with
      | pushStack n al =>
        intro v h
        obtain ⟨le,eq⟩ := ih (paddedStackBytes n al :: stk) v h
        rw [List.sum_cons] at le
        exact ⟨Nat.le_trans (Nat.le_add_left _ _) le,eq⟩
      | popStack =>
        cases stk with
        | nil => exact fun _ h => nomatch h
        | cons d ds => exact fixed (k := (d::ds).sum) (ih ds)
      | _ => exact ih stk
    | _ => exact ih stk
  | call t _ _ _ _ _ _ e ih =>
    intro stk
    change Stable _ (charge p.wordWidth stk.sum (callee p a t) (peak p a stk e))
      (charge p.wordWidth stk.sum (callee p b t) (peak p b stk e))
    intro n h
    obtain ⟨u,l,h⟩ := option_bind_some h
    obtain ⟨v,r,h⟩ := option_bind_some h
    cases h
    refine ⟨Nat.le_trans (ih stk v r).1 (Nat.le_max_right _ _),?_⟩
    rw [(targetStable inc p t u l).2,(ih stk v r).2]; rfl
  | tailCall t _ _ _ _ => exact fun stk => fixed (k := stk.sum) (targetStable inc p t)
  | jp _ _ cs _ _ _ l r => exact fun stk => paired (l (frames cs)) (r stk)
  | loop _ _ _ _ cs _ _ ih => exact fun stk => fixed (k := stk.sum) (ih (frames cs))
  | threadJoin _ _ _ _ _ _ ih | branch _ _ ih => exact ih
  | cons _ _ ih rest stk => exact paired (ih stk) (rest stk)
  | nil stk => exact fun _ h => by change some stk.sum = _ at h; cases h; exact ⟨Nat.le_refl _,rfl⟩
  | _ => intro stk n h; change some stk.sum = some n at h; cases h; exact ⟨Nat.le_refl _,rfl⟩

private def Correct (p : Prog) (b : Table Nat) :=
  ∀ k n, b.get k = some n → ∀ f, p.lookupFunc? k = some f → peak p b [] f.body = some n

private def add (p : Prog) (b : Table Nat) (f : Func) :=
  if (b.get f.id).isSome then b else
    match peak p b [] f.body with
    | some n => b.put f.id n
    | none => b

private theorem foldInv {α β} {P : α → Prop} (xs : List β) (f : α → β → α) (a : α)
    (init : P a) (step : ∀ b x, x ∈ xs → P b → P (f b x)) : P (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => exact init
  | cons x xs ih => exact ih _ (step _ _ (.head _) init) (fun b y h => step b y (.tail _ h))

private theorem correct (idx : index p = some env) : Correct p (bounds p) := by
  change Correct p ((List.range p.funcs.length).foldl (fun b _ => p.funcs.foldl (add p) b) .nil)
  apply foldInv
  · intro k n h
    unfold Table.get at h
    generalize (k+1).log2 = m at h
    cases m <;> cases h
  intro b _ _ ok
  refine foldInv _ _ _ ok ?_
  intro a f mem good
  have found : p.lookupFunc? f.id = some f := by
    rw [← index_functions idx]
    exact (Table.make_get_mem (index_sound idx).funcs _ _).mpr (Progress.mapMember (fun g => (g.id,g)) mem)
  unfold add
  cases get : a.get f.id with
  | some => exact good
  | none =>
    cases h : peak p a [] f.body with
    | none => exact good
    | some n =>
      have inc : Extends a (a.put f.id n) := by
        intro k v h
        by_cases eq : k = f.id
        · rw [eq,get] at h; cases h
        rw [Table.get_put_ne _ _ eq]; exact h
      change Correct p (a.put f.id n)
      intro k v hit g lookup
      apply (stable inc p g.body [] v _).2
      by_cases eq : k = f.id
      · subst k
        rw [Table.get_put_same] at hit
        cases hit
        rw [found] at lookup; cases lookup; exact h
      rw [Table.get_put_ne _ _ eq] at hit
      exact good k v hit g lookup

private theorem guardOk {P : Prop} [Decidable P] {u : Unit} (h : (guard P : Option Unit) = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem present {α} {o : Option α} (yes : o.isSome = true) : ∃ a, o = some a := by
  cases o with
  | none => cases yes
  | some a => exact ⟨a,rfl⟩

private theorem certificate (safe : p.noTrapAt limit = true) :
    p.hasTau = false ∧ Correct p (bounds p) ∧
    ∀ k f, p.lookupFunc? k = some f →
      ∃ n, p.funcStackBytes k = some n ∧ peak p (bounds p) [] f.body = some n ∧ n < limit := by
  obtain ⟨_,h⟩ := present safe
  obtain ⟨_,tau,h⟩ := option_bind_some h
  obtain ⟨env,idx,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  have all := guardOk h
  have ok := correct idx
  refine ⟨Bool.not_eq_true' _ |>.mp (guardOk tau),ok,?_⟩
  intro k f hit
  have eq : f.id = k := Nat.beq_eq.mp (List.find?_some (p := fun g : Func => g.id == k) hit)
  have mem := List.mem_of_find?_eq_some hit
  have atMem {xs : List Func} {test : Func → Bool} (h : xs.all test = true) (m : f ∈ xs) :
      test f = true := by
    induction xs with
    | nil => cases m
    | cons a xs ih =>
      rw [List.all_cons,Bool.and_eq_true_iff] at h
      cases m with
      | head => exact h.1
      | tail _ m => exact ih h.2 m
  have bound : ((bounds p).get f.id).any (· < limit) = true := atMem all mem
  rw [eq] at bound
  cases get : (bounds p).get k with
  | none => rw [get] at bound; cases bound
  | some n =>
    rw [get] at bound
    exact ⟨n,get,ok k n get f hit,of_decide_eq_true bound⟩

/- A transfer permutes live capabilities. The dense static register types
identify the transferred list even when the semantic witness is changed. -/
private def tag : C → Option (Nat × Nat)
  | .stackFrame _ _ _ d n .. => some (d,n)
  | _ => none

private theorem tagSub {w : ExistsWits} {a b} (h : w.substCap a = some b) :
    tag a = tag b := by
  cases a <;> first | (cases h; rfl) | (obtain ⟨_,_,hh⟩ := option_bind_some h; cases hh; rfl)

private theorem substTags {w : ExistsWits} {xs ys} (h : List.mapM w.substCap xs = some ys) :
    xs.map tag = ys.map tag := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,sub,h⟩ := option_bind_some h
    obtain ⟨_,tail,h⟩ := option_bind_some h
    cases h
    rw [List.map_cons,List.map_cons,tagSub sub,ih tail]

private theorem readTypes {ids : List Nat} {ts : List C} {ft : FuncTypes}
    (len : ids.length = ts.length)
    (ok : ∀ i c, (i,c) ∈ ids.zip ts → ft.capTy i = some c) :
    ids.mapM ft.capTy = some ts := by
  induction ids generalizing ts with
  | nil => cases ts <;> cases len; rfl
  | cons i ids ih =>
    cases ts with
    | nil => cases len
    | cons c ts =>
      rw [Verify.mapM_cons,ok i c (.head _),ih (Nat.succ.inj len) (fun j d m => ok j d (.tail _ m))]
      rfl

private theorem completed {x y t vs ids w} {ft : FuncTypes} (ag : ft.Agrees x)
    (h : complete x t vs ids w = some y) :
    ∃ ts, ids.mapM ft.capTy = some ts ∧ t.cs.map tag = ts.map tag ∧
      (CtxWf x → x.liveCaps.Perm (ids.zip ts)) := by
  obtain ⟨z,tr,h⟩ := option_bind_some h
  obtain ⟨_,g,_⟩ := option_bind_some h
  obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨ts,sub,con⟩ := option_bind_some tr
  obtain ⟨len,perm⟩ := Ctx.consume_liveCaps con
  refine ⟨ts,readTypes len (fun i a m =>
    ag.caps i a (Ctx.mem_liveCaps.mp (perm.symm.subset (List.mem_append.mpr (.inl m))))),
    substTags sub,fun wf => ?_⟩
  have zero := Nat.beq_eq.mp (guardOk g)
  rw [(Ctx.consume_wf wf con).count] at zero
  rw [List.length_eq_zero_iff.mp zero,List.append_nil] at perm
  exact perm

private theorem mapped {α β} {f : α → β} {xs : List α} {v} :
    v ∈ xs.map f ↔ ∃ a ∈ xs, f a = v := by
  constructor
  · intro h
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      cases h with
      | head => exact ⟨_,.head _,rfl⟩
      | tail _ m =>
        obtain ⟨a,ma,e⟩ := ih m
        exact ⟨a,.tail _ ma,e⟩
  · rintro ⟨a,m,rfl⟩; exact Progress.mapMember f m

private theorem tagsZip {ids : List Nat} {ts : List C} (len : ids.length = ts.length) :
    (ids.zip ts).map Prod.snd = ts := by
  induction ids generalizing ts with
  | nil => cases ts <;> cases len; rfl
  | cons _ ids ih =>
    cases ts with
    | nil => cases len
    | cons => rw [List.zip_cons_cons,List.map_cons,ih (Nat.succ.inj len)]

private theorem mapLen {α β : Type} {f : α → Option β} {xs ys} (h : xs.mapM f = some ys) :
    List.length xs = List.length ys := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    rw [Verify.mapM_cons] at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,tail,h⟩ := option_bind_some h
    cases h; exact congrArg Nat.succ (ih tail)

private theorem stackTags {x y port vs ids w ft i stk} (ag : FuncTypes.Agrees ft x)
    (wf : CtxWf x) (sm : StackMatches i x stk)
    (h : complete x port vs ids w = some y) {ts} (types : ids.mapM ft.capTy = some ts) (d n) :
    some (d,n) ∈ ts.map tag ↔ ∃ l, listGet stk.reverse d = some (l,n) := by
  obtain ⟨_,get,_,perm⟩ := completed ag h
  cases Option.some.inj (get.symm.trans types)
  have z := tagsZip (mapLen get)
  constructor
  · intro m
    obtain ⟨c,mc,e⟩ := mapped.mp m
    rw [← z] at mc
    obtain ⟨⟨k,b⟩,mb,rfl⟩ := mapped.mp mc
    have cap := Ctx.mem_liveCaps.mp ((perm wf).symm.subset mb)
    cases b <;> try cases e
    obtain ⟨l,_,hit⟩ := sm.2.1 _ _ _ _ _ _ _ _ _ cap
    exact ⟨l,hit⟩
  · rintro ⟨l,hit⟩
    obtain ⟨k,c,a,b,al,s,u,hc,_⟩ := sm.2.2 _ _ _ hit
    have m := Progress.mapMember Prod.snd ((perm wf).subset (Ctx.mem_liveCaps.mpr hc))
    rw [z] at m
    exact Progress.mapMember tag m

private abbrev MapN := SortedMap Nat Nat
private def putFrame (m : MapN) (c : CapVar × C) := match c.2 with
  | .stackFrame _ _ _ d n .. => m.insert d n
  | _ => m

private theorem gather (cs : CapPorts) (m : MapN) (d : Nat) (v : Option Nat)
    (agree : ∀ n, some (d,n) ∈ (cs.map Prod.snd).map tag → v = some n)
    (start : m.find? d = v ∨ ∃ n, some (d,n) ∈ (cs.map Prod.snd).map tag) :
    (cs.foldl putFrame m).find? d = v := by
  induction cs generalizing m with
  | nil => exact start.resolve_right (fun ⟨_,h⟩ => nomatch h)
  | cons a cs ih =>
    apply ih _ (fun n h => agree n (.tail _ h))
    have same : (putFrame m a).find? d = v ∨
        (putFrame m a).find? d = m.find? d ∧ ∀ n, tag a.2 ≠ some (d,n) := by
      obtain ⟨k,b⟩ := a
      cases b <;> try exact .inr ⟨rfl,fun _ e => nomatch e⟩
      rename_i _ _ _ j n _ _ _
      by_cases eq : d = j
      · subst j; exact .inl ((SortedMap.find?_insert_same _ _ _).trans (agree n (.head _)).symm)
      exact .inr ⟨SortedMap.find?_insert_ne _ _ eq,fun _ e => by cases e; exact eq rfl⟩
    rcases same with eq | ⟨eq,ne⟩
    · exact .inl eq
    rcases start with st | ⟨n,h⟩
    · exact .inl (eq.trans st)
    exact .inr ⟨n,(List.mem_cons.mp h).resolve_left (Ne.symm (ne _))⟩

private theorem ordered (xs : List (Nat × Nat)) (stk : List (Loc × Nat)) (off : Nat)
    (sort : xs.Pairwise (fun a b => a.1 < b.1))
    (low : ∀ a ∈ xs, off ≤ a.1)
    (hits : ∀ d n, (off+d,n) ∈ xs ↔ ∃ l, listGet stk d = some (l,n)) :
    xs.map Prod.snd = stk.map Prod.snd := by
  induction stk generalizing xs off with
  | nil =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      have le := low a (.head _)
      obtain ⟨l,h⟩ := (hits (a.1-off) a.2).mp (by rw [Nat.add_sub_of_le le]; exact .head _)
      cases h
  | cons a stk ih =>
    have head := (hits 0 a.2).mpr ⟨a.1,rfl⟩
    cases xs with
    | nil => cases head
    | cons b xs =>
      cases sort with
      | cons lt sort =>
        have eq : (off,a.2) = b := (List.mem_cons.mp head).resolve_right (fun m =>
          Nat.not_lt_of_ge (low b (.head _)) (lt _ m))
        subst b
        rw [List.map_cons,List.map_cons]
        refine congrArg (List.cons a.2) (ih xs (off+1) sort (fun x m => lt x m) ?_)
        intro d n
        rw [Nat.add_assoc,Nat.add_comm 1 d]
        have h := hits (d+1) n
        rw [List.mem_cons] at h
        exact ⟨fun m => h.mp (.inr m),fun m => (h.mpr m).resolve_left (fun e =>
          Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos d)) (congrArg Prod.fst e))⟩

private theorem depths {cs : CapPorts} {stk : List (Loc × Nat)}
    (hits : ∀ d n, some (d,n) ∈ (cs.map Prod.snd).map tag ↔
      ∃ l, listGet stk.reverse d = some (l,n)) : frames cs = stk.map Prod.snd := by
  let m := cs.foldl putFrame (.empty : MapN)
  have find (d) : m.find? d = (listGet stk.reverse d).map Prod.snd := by
    refine gather _ _ _ _ (fun n h => ?_) ?_
    · obtain ⟨l,e⟩ := (hits d n).mp h
      rw [e]; rfl
    cases h : listGet stk.reverse d with
    | none => exact .inl rfl
    | some a => exact .inr ⟨a.2,(hits _ _).mpr ⟨a.1,h⟩⟩
  have eq := ordered m.entries stk.reverse 0 m.sorted (fun _ _ => Nat.zero_le _) (by
    intro d n
    rw [Nat.zero_add,← SortedMap.find?_eq_some_iff_mem,find]
    cases h : listGet stk.reverse d with
    | none => exact ⟨(fun e => nomatch e),fun ⟨_,e⟩ => nomatch e⟩
    | some x =>
      constructor
      · intro e; cases e; exact ⟨_,rfl⟩
      · rintro ⟨_,e⟩; cases e; rfl)
  have rev (xs : List (Nat × Nat)) (ys : List Nat) :
      xs.foldl (fun ns x => x.2 :: ns) ys = (xs.map Prod.snd).reverse ++ ys := by
    induction xs generalizing ys with
    | nil => rfl
    | cons a xs ih => rw [List.foldl_cons,ih,List.map_cons,List.reverse_cons,List.append_assoc]; rfl
  change m.entries.foldl (fun ns x => x.2 :: ns) [] = _
  rw [rev,eq,List.map_reverse,List.reverse_reverse,List.append_nil]

/- The stack certificate keeps its own lexical scope. Ordinary verifier
operations leave the two control fields unchanged. -/
private abbrev ScopeKey := Table Ports × Option Ports
private def key (x : Ctx) : ScopeKey := (x.joins,x.loop)
private def Post {α : Type} (P : α → Prop) (o : Option α) := ∀ v, o = some v → P v
private abbrev Keeps (x : Ctx) := Post (fun y => key y = key x)

private theorem Post.bind {α β} {P : α → Prop} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (h : Post P o) (k : ∀ a, P a → Post Q (f a)) : Post Q (o >>= f) := by
  intro b hit
  obtain ⟨a,get,run⟩ := option_bind_some hit
  exact k a (h a get) b run

private theorem Post.any {α β} {Q : β → Prop} {o : Option α} {f : α → Option β}
    (k : ∀ a, Post Q (f a)) : Post Q (o >>= f) :=
  Post.bind (P := fun _ => True) (fun _ _ => trivial) (fun a _ => k a)

private theorem Post.ret {α} {P : α → Prop} {a} (h : P a) : Post P (some a) :=
  fun _ e => Option.some.inj e ▸ h

private theorem Post.fail {α} {P : α → Prop} : Post P none := fun _ e => nomatch e

private theorem Post.fold {α β : Type} {k : β → ScopeKey} {ls : List α} {f : β → α → Option β}
    {x : β} (step : ∀ y a, Post (fun z => k z = k y) (f y a)) :
    Post (fun z => k z = k x) (ls.foldlM f x) := by
  induction ls generalizing x with
  | nil => exact Post.ret rfl
  | cons a ls ih =>
    rw [List.foldlM_cons]
    exact (step x a).bind fun y eq z h => (ih z h).trans eq

end StackProof
open StackProof
local macro "argK" : tactic => `(tactic| (refine Post.any ?_; intro))
local macro "matchK" : tactic => `(tactic| (split <;> try exact Post.fail))
namespace StackProof
namespace Scope
variable {x : Ctx}

private theorem val {i v} : Keeps x (x.bindV i v) :=
  Post.any fun _ => Post.ret rfl

private theorem cap {i v} : Keeps x (x.bindC i v) :=
  by
    refine Post.any ?_; intro
    split <;> repeat first | refine Post.ret ?_; rfl | refine Post.any ?_; intro

private theorem take {i} : Post (fun t => key t.2 = key x) (x.take i) :=
  Post.any fun _ => Post.ret rfl

private theorem use {i t} : Keeps x (x.useC i t) :=
  take.bind fun _ eq => Post.any fun _ => Post.ret eq

private theorem fresh {q} : Keeps x (x.fresh q) :=
  Post.any fun _ => Post.any fun _ => Post.ret rfl

private theorem vals {is ts} : Keeps x (x.bindVs is ts) :=
  Post.any fun _ => Post.fold (k := key) fun _ _ => val

private theorem caps {is ts} : Keeps x (x.bindCs is ts) :=
  Post.any fun _ => Post.fold (k := key) fun _ _ => cap

private theorem consume {is ts} : Keeps x (x.consume is ts) :=
  Post.any fun _ => Post.fold (k := key) fun _ _ => use

private theorem pack {pd k ps pv tag slots tok dep owner} :
    Keeps x (packOut x pd k ps pv tag slots tok dep owner) := by
  refine Post.any ?_; intro
  refine fresh.bind fun y hy => ?_
  refine Post.bind (P := fun z => key z = key y) (Post.fold (k := key) fun _ _ => val) ?_
  intro z hz
  refine Post.bind (P := fun a => key a = key z) (Post.fold (k := key) fun _ _ => val) ?_
  intro a ha b h
  exact ((Post.fold (k := key) (fun _ _ => cap) b h).trans ha).trans (hz.trans hy)

private theorem unpack {pd k ps pv tag slots tok} :
    Post (fun a => key a.2.2 = key x) (packIn x pd k ps pv tag slots tok) := by
  refine Post.any ?_; intro
  dsimp
  repeat first
    | exact Post.fail
    | exact Post.ret rfl
    | refine Post.bind (P := fun z => key z = key x) (Post.fold (k := key) fun _ _ => use) ?_
      exact fun _ h => Post.ret h
    | refine Post.any ?_; (intro)
    | split

private theorem accessKey {r o c ts f out w} :
    Post (fun a => key a.2.2.2 = key x) (access env x r o c ts f out w) := by
  refine Post.any ?_; rintro ⟨_,_,_,_⟩
  refine Post.any ?_; intro
  split
  · exact use.bind fun _ h => cap.bind fun _ e => Post.ret (e.trans h)
  · refine Post.any ?_; intro; split
    · refine Post.any ?_; intro; exact Post.ret rfl
    · exact Post.fail
  · split
    · refine Post.any ?_; intro; exact Post.ret rfl
    · split <;> (refine Post.any ?_; intro; exact Post.ret rfl)
  · exact Post.fail

private theorem chain {o : Option Ctx} {y : Ctx} (k : Keeps y o) (eq : key y = key x) :
    Keeps x o := fun z h => (k z h).trans eq

local macro "takeK" : tactic => `(tactic| (refine Post.bind take ?_; rintro ⟨_,_⟩ _))
local macro "selectK" : tactic => `(tactic|
  (refine Post.bind take ?_; intro a; split <;> intro <;> try exact Post.fail))
local macro "endK" h:ident : tactic => `(tactic|
  (refine chain $h ?_; first | rfl | assumption | (solve_by_elim [Eq.trans])))

private theorem divideKey {t i a b u v} : Keeps x (divide env x t i a b u v) := by
  takeK; iterate 4 argK
  refine Post.bind cap ?_; intro _ _
  argK; endK cap

private theorem appendKey {t i j k} : Keeps x (appendMem env x t i j k) := by
  takeK; takeK; (iterate 5 argK); endK cap

private theorem splitKey {i o fs ds t} : Keeps x (splitFields env x i o fs ds t) := by
  selectK; (iterate 4 argK); endK caps

private theorem joinKey {t c m fs ds o d ps a} :
    Keeps x (joinFields env x t c m fs ds o d ps a) := by
  argK; matchK; iterate 4 argK
  exact consume.bind fun _ h => chain cap h

private theorem phaseKey {b v o i r j} : Keeps x (phase env x b v o i r j) := by
  argK; matchK
  dsimp
  split <;> try exact Post.fail
  all_goals
    repeat first | exact use.bind fun _ h => chain cap h | argK

private theorem castKey {t dst r i j ps} : Keeps x (castMem env x t dst r i j ps) := by
  argK; matchK; selectK; argK
  dsimp
  repeat first
    | refine Post.bind val ?_; intro _ _; endK cap
    | argK
    | matchK

private theorem ghostKey (op : GhostOp) : Keeps x (ghost env x op) := by
  cases op with
  | castPosVal => (iterate 3 argK); exact val
  | castPosCap => argK; takeK; argK; argK; endK cap
  | alignWeaken => argK; matchK; argK; exact val
  | alignStep => argK; matchK; argK; matchK; argK; exact val
  | memSplit | reclaimSplit => exact divideKey
  | joinMem | joinReclaim => exact appendKey
  | splitCap => takeK; (iterate 5 argK); endK caps
  | joinCap => takeK; takeK; (iterate 5 argK); endK cap
  | dupImm => takeK; argK; endK caps
  | dropImm => takeK; argK; refine Post.ret ?_; assumption
  | splitFields | splitUninitVariant => exact splitKey
  | joinFields | joinVariant => exact joinKey
  | dropTag | padUninit | uninitPad | dropMem | emptyMem | poolDestroy | redeem =>
    selectK; argK; endK cap
  | castMem => exact castKey (ps := some (_,_))
  | uncastMem _ _ a =>
    cases a with
    | none => argK; matchK; argK; exact val
    | some a => cases a; exact castKey (ps := none)
  | brandNew => argK; endK cap
  | dropBrand => selectK; refine Post.ret ?_; assumption
  | poolNew => exact fresh.bind fun _ h => chain cap h
  | staticCap => unfold ghost; exact cap
  | deposit =>
    argK; matchK; selectK; argK
    split
    · argK; refine Post.bind val ?_; intro _ _; endK cap
    · matchK; argK; refine Post.bind val ?_; intro _ _; endK cap
  | reclaimUninit => argK; matchK; selectK; argK; endK cap
  | promoteAtomic | demoteAtomic => exact phaseKey

private theorem readKey {t ds pk d o} : Keeps x (dataOut env x t ds pk d o) := by
  unfold dataOut
  split
  · exact vals
  · argK; exact pack
  · exact Post.fail

private theorem writeKey {t vs tok} : Keeps x (dataIn env x t vs tok) := by
  unfold dataIn
  split
  · argK; exact Post.ret rfl
  · matchK; argK; matchK; argK
    refine Post.bind unpack ?_; rintro ⟨_,_,_⟩ h; argK; exact Post.ret h
  · exact Post.fail

private theorem closureKey {d sid idx ptr o c xs} :
    Keeps x (closure env x d sid idx ptr o c xs) := by
  argK; matchK; argK; matchK; argK; matchK
  iterate 5 argK
  matchK; argK; exact val

private theorem allocKey {c l h a len r al} : Keeps x (alloc x c l h a len r al) :=
  Post.any fun _ => fresh.bind fun _ h => chain vals h

private theorem memKey (op : MemOp) : Keeps x (memory env x op) := by
  cases op <;> unfold memory
  case load | take =>
    refine Post.bind accessKey ?_; rintro ⟨_,_,_,_⟩ h; exact chain readKey h
  case store | put =>
    refine Post.bind accessKey ?_; rintro ⟨_,_,_,_⟩ h; exact chain writeKey h
  case putTag => argK; matchK; argK; argK; exact use.bind fun _ h => chain cap h
  case mkPack => (iterate 5 argK); exact consume.bind fun _ h => chain pack h
  case openPack =>
    argK; matchK
    refine Post.bind unpack ?_; rintro ⟨_,_,_⟩ h
    dsimp at h ⊢
    split
    · argK; argK
      exact fresh.bind fun _ a => vals.bind fun _ b => vals.bind fun _ c =>
        chain caps (c.trans (b.trans (a.trans h)))
    · argK
      exact fresh.bind fun _ a => vals.bind fun _ b => vals.bind fun _ c =>
        chain caps (c.trans (b.trans (a.trans h)))
  case splitCut | splitIdxPos =>
    argK; matchK; argK; refine Post.bind fresh ?_; intro y h
    split <;> exact chain vals h
  case lenJoin | ptrJoin => argK; matchK; argK; matchK; argK; exact val
  case lenBytes => argK; matchK; argK; exact val
  case oneLen => argK; matchK; exact val
  case zeroLen => argK; argK; split <;> first | exact val | exact Post.fail
  case ptrSplit => argK; matchK; argK; argK; exact vals
  case ptrField => argK; exact vals
  case pushStack =>
    argK; selectK; refine Post.bind allocKey ?_; intro _ _
    endK caps
  case popStack =>
    selectK; argK
    refine Post.bind use ?_; intro _ _
    refine Post.bind use ?_; intro _ _
    endK cap
  case freeCell => selectK; argK; endK use
  case staticPtr =>
    argK; refine Post.bind fresh ?_; intro _ h; argK; exact chain vals h
  case mkFnPtr => argK; argK; exact val
  case mkClosure => exact closureKey

private theorem atomKey {e ds pk dep} : Keeps x (atomOut env x e ds pk dep) := by
  unfold atomOut
  split
  · argK; exact vals
  · exact readKey

private theorem effectKey (op : EffectOp) : Keeps x (effects env x op) := by
  cases op with
  | ioEmit | mmioStore | cpuRelax => argK; exact Post.ret rfl
  | mmioLoad => argK; exact val
  | atomicLoad => argK; argK; exact atomKey
  | atomicStore | atomicWaitEq => argK; argK; exact Post.ret rfl
  | atomicRmw => argK; argK; exact Post.fold (k := key) fun _ _ => val
  | atomicCas => argK; argK; exact atomKey.bind fun _ h => chain val h
  | fence => argK; argK; exact vals

private theorem instr (op : Instr) : Keeps x (step env x op) := by
  cases op with
  | pure => argK; exact val
  | ghost op => exact ghostKey op
  | mem op => exact memKey op
  | effect op => exact effectKey op

private theorem inputsKey {sig vs cs σ} : Keeps x (inputs x sig vs cs σ) :=
  Post.any fun _ => Post.any fun _ => consume

private theorem outKey {sig vs cs σ q} : Keeps x (outputs x sig vs cs σ q) := by
  argK; refine Post.bind fresh ?_; intro _ _
  refine Post.bind vals ?_; intro _ _
  argK; endK caps

private theorem callerKey {t vs cs ds es σ q} : Keeps x (caller env x t vs cs ds es σ q) := by
  argK
  exact inputsKey.bind fun _ h => chain outKey h

private theorem doneKey {port vs cs w} : Keeps x (complete x port vs cs w) :=
  Post.bind (P := fun y => key y = key x) (Post.any fun _ => Post.any fun _ => consume)
    fun _ h => Post.any fun _ => Post.ret h

private theorem portsKey {vs cs q tc tp} : Keeps x (bindPorts env x vs cs q tc tp) := by
  refine Post.bind fresh ?_; intro y hy; argK
  refine Post.bind (P := fun z => key z = key y) ?_ ?_
  · exact Post.fold (k := key) fun _ _ => val
  · intro z hz; exact chain (Post.fold (k := key) fun _ _ => cap) (hz.trans hy)

private theorem narrowKey {n} (op : NarrowCond) :
    Post (fun a => key a.1 = key x) (narrow env x n op) := by
  cases op <;> unfold narrow
  case brHasFeat => exact Post.ret rfl
  case brSwitch => argK; matchK; argK; exact Post.ret rfl
  case brNz => argK; split <;> first | exact Post.fail | exact Post.ret rfl | argK; exact Post.ret rfl
  case brLt | brLe | brAligned | brDivLen | brTakeBytes => argK; matchK; argK; exact Post.ret rfl
  case brUnconsLen => argK; matchK; exact Post.ret rfl
  case brLtIdx =>
    argK; matchK; argK; refine Post.bind fresh ?_; intro _ h
    split <;> exact vals.bind fun _ e => Post.ret (e.trans h)
  case brAdj => argK; matchK; argK; matchK; argK; exact Post.ret rfl
  case brPoolCastPod => argK; matchK; argK; argK; exact Post.ret rfl
  case brAllocCell | brSpawn => argK; exact Post.ret rfl
  case brMatch =>
    argK; matchK; argK; argK; split
    · argK; matchK; refine Post.bind use ?_; intro _ h; argK; argK; exact Post.ret h
    · argK; argK; exact Post.ret rfl
    · exact Post.fail
  case brOpenPack =>
    argK; argK; refine Post.bind unpack ?_; rintro ⟨_,_,_⟩ h; argK; exact Post.ret h

private theorem reserveKey (a : Arm) : Keeps x (reserve x a) := by
  unfold reserve; split
  · exact Post.ret rfl
  · argK; argK; argK; exact Post.ret rfl

private theorem activateKey (a : Arm) : Keeps x (activate x a) := by
  argK
  refine Post.bind (P := fun y => key y = key x) ?_ ?_
  · exact Post.fold (k := key) fun _ _ => take.bind fun _ h => Post.ret h
  intro y h
  refine Post.ret ?_
  have aux {α} (ls : List α) (op : Ctx → α → Ctx) (base : Ctx)
      (keep : ∀ z b, key (op z b) = key z) : key (ls.foldl op base) = key base :=
    foldInv (P := fun z => key z = key base) ls op base rfl fun z b _ eq => (keep z b).trans eq
  refine (aux _ _ _ ?_).trans ?_
  · intros; rfl
  refine (aux _ _ _ ?_).trans h
  intros; rfl

end Scope

/-- The uniform budget is the strict upper bound. Each successful peak
supplies a concrete witness below it, including all older activations. -/
private def Fits (p : Prog) (limit base : Nat) (stk : List Nat) (e : Expr) :=
  ∃ n, peak p (bounds p) stk e = some n ∧ base + n < limit

private def Code (env : Env) (ft : FuncTypes) (x : Ctx) (e : Expr) :=
  ∃ f, CheckedExpr env f ft x e ∧ ∃ y, verifyExpr env f x e = some y

private abbrev Jumps := SortedMap JoinId JoinTarget
private abbrev Loops := SortedMap JoinId (Option JoinTarget)
private abbrev Keys := Table Ports

private def Target (p : Prog) (limit base : Nat) (env : Env) (ft : FuncTypes)
    (k : ScopeKey) (port : Ports) (e : Expr) :=
  ∃ cs : CapPorts, port.cs = cs.map Prod.snd ∧ Fits p limit base (frames cs) e ∧
    ∃ x, key x = k ∧ Code env ft x e

private inductive Lex (p : Prog) (limit base : Nat) (env : Env) (ft : FuncTypes) :
    ScopeKey → Jumps → Loops → Option JoinTarget → Prop where
  | empty : Lex p limit base env ft (.nil,none) .empty .empty none
  | jp {js lp j port t u v l} :
    Lex p limit base env ft (js,lp) u v l → js.get j = none →
    Target p limit base env ft (js,lp) port t.2 →
    Lex p limit base env ft (js.put j port,lp) (u.insert j t) (v.insert j l) l
  | loop {js lp port t u v l} :
    Lex p limit base env ft (js,lp) u v l →
    Target p limit base env ft (js,some port) port t.2 →
    Lex p limit base env ft (js,some port) u v (some t)

private def Agree (ks : Keys) (u : Jumps) (v : Loops) (u' : Jumps) (v' : Loops) :=
  ∀ j port, ks.get j = some port → u'.find? j = u.find? j ∧ v'.find? j = v.find? j

private def ScopeOk (p : Prog) (limit base : Nat) (env : Env) (ft : FuncTypes)
    (k : ScopeKey) (u : Jumps) (v : Loops) (l : Option JoinTarget) :=
  ∃ a b, Lex p limit base env ft k a b l ∧ Agree k.1 a b u v

variable {base : Nat} {ft : FuncTypes} {k : ScopeKey} {u : Jumps} {v : Loops}
  {l : Option JoinTarget} {port : Ports}

private theorem prior {js : Keys} {j} (fresh : js.get j = none) {i q} (hit : js.get i = some q) :
    i ≠ j := by intro e; subst i; rw [fresh] at hit; cases hit

private theorem Agree.before {js : Keys} {j t a b}
    (h : Agree (js.put j port) (a.insert j t) (b.insert j l) u v) (fresh : js.get j = none) :
    Agree js a b u v := by
  intro i q hit
  have ne := prior fresh hit
  have e := h i q ((Table.get_put_ne _ _ ne).trans hit)
  rw [SortedMap.find?_insert_ne _ _ ne,SortedMap.find?_insert_ne _ _ ne] at e
  exact e

private theorem ScopeOk.push {j t} (ok : ScopeOk p limit base env ft k u v l)
    (fresh : k.1.get j = none) (body : Target p limit base env ft k port t.2) :
    ScopeOk p limit base env ft (k.1.put j port,k.2) (u.insert j t) (v.insert j l) l := by
  obtain ⟨a,b,lex,h⟩ := ok
  refine ⟨_,_,.jp lex fresh body,?_⟩
  intro i q hit
  by_cases eq : i = j
  · subst i; rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same,
      SortedMap.find?_insert_same,SortedMap.find?_insert_same]; exact ⟨rfl,rfl⟩
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq,
      SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact h i q ((Table.get_put_ne _ _ eq).symm.trans hit)

private theorem ScopeOk.jump {j} (ok : ScopeOk p limit base env ft k u v l)
    (hit : k.1.get j = some port) :
    ∃ t saved k', u.find? j = some t ∧ v.find? j = some saved ∧
      Target p limit base env ft k' port t.2 ∧ ScopeOk p limit base env ft k' u v saved := by
  obtain ⟨a,b,lex,h⟩ := ok
  induction lex with
  | empty =>
    change (Table.nil : Keys).get j = _ at hit
    unfold Table.get at hit
    generalize (j+1).log2 = m at hit
    cases m <;> cases hit
  | @jp js lp i q t a b l prev fresh body ih =>
    have back := h.before fresh
    by_cases eq : j = i
    · subst j
      have ⟨e,d⟩ := h _ _ hit
      rw [SortedMap.find?_insert_same] at e d
      change (js.put i q).get i = _ at hit
      rw [Table.get_put_same] at hit
      cases hit
      exact ⟨_,_,_,e,d,body,a,b,prev,back⟩
    exact ih ((Table.get_put_ne _ _ eq).symm.trans hit) back
  | loop _ _ ih => exact ih hit h

private theorem ScopeOk.cont (ok : ScopeOk p limit base env ft k u v l)
    (hit : k.2 = some port) :
    ∃ t k', l = some t ∧ Target p limit base env ft k' port t.2 ∧
      ScopeOk p limit base env ft k' u v l := by
  obtain ⟨a,b,lex,h⟩ := ok
  induction lex with
  | empty => cases hit
  | jp _ fresh _ ih => exact ih hit (h.before fresh)
  | loop prev body _ =>
    cases hit
    exact ⟨_,_,rfl,body,_,_,.loop prev body,h⟩

private def AllTargets (p : Prog) (limit base : Nat) (u : Jumps) (v : Loops)
    (l : Option JoinTarget) :=
  ∀ t : JoinTarget, ((∃ j, u.find? j = some t) ∨ (∃ j, v.find? j = some (some t)) ∨ l = some t) →
    ∃ cs, Fits p limit base (frames cs) t.2

private theorem AllTargets.push {j t cs} (all : AllTargets p limit base u v l)
    (body : Fits p limit base (frames cs) t.2) :
    AllTargets p limit base (u.insert j t) (v.insert j l) l := by
  intro b hit
  rcases hit with ⟨i,h⟩ | ⟨i,h⟩ | h
  · by_cases eq : i = j
    · subst i; rw [SortedMap.find?_insert_same] at h; cases h; exact ⟨_,body⟩
    rw [SortedMap.find?_insert_ne _ _ eq] at h
    exact all b (.inl ⟨i,h⟩)
  · by_cases eq : i = j
    · subst i; rw [SortedMap.find?_insert_same] at h; exact all b (.inr (.inr (Option.some.inj h)))
    rw [SortedMap.find?_insert_ne _ _ eq] at h
    exact all b (.inr (.inl ⟨i,h⟩))
  exact all b (.inr (.inr h))

private def baseUsed (ww : WordWidth) (fs : List ConcFrame) :=
  (fs.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead ww * fs.length

private structure Ready (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes)
    (base fid : Nat) (u : Jumps) (v : Loops) (l : Option JoinTarget)
    (stk : List Nat) (e : Expr) : Prop where
  fits : Fits p limit base stk e
  targets : AllTargets p limit base u v l
  checked : ∃ ft x, types.get fid = some ft ∧ Code env ft x e ∧
    ScopeOk p limit base env ft (key x) u v l

private def Saved (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes) : List ConcFrame → Prop
  | [] => True
  | f::fs => Ready p limit env types (baseUsed p.wordWidth fs) f.funcId f.joins f.joinLoops f.loopTarget
      (f.hwStack.map Prod.snd) f.next ∧ Saved p limit env types fs

private structure PC where
  fid : FuncId
  js : Jumps
  loops : Loops
  lp : Option JoinTarget
  stk : List Nat
  fs : List ConcFrame
  expr : Expr

private def pc (t : ThreadState) : PC :=
  ⟨t.funcId,t.joins,t.joinLoops,t.loopTarget,t.hwStack.map Prod.snd,t.callStack,t.expr⟩

private def Good (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes) (a : PC) :=
  Ready p limit env types (baseUsed p.wordWidth a.fs) a.fid a.js a.loops a.lp a.stk a.expr ∧
  Saved p limit env types a.fs

private def Bounded (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes)
    (ts : SortedMap Nat ThreadState) :=
  ∀ i t, ts.find? i = some t → t.completed = none → Good p limit env types (pc t)

end StackProof

theorem Prog.noTrapAt_noTau (safe : p.noTrapAt limit = true) : p.hasTau = false :=
  (certificate safe).1

theorem Prog.noTrapAt_bounds (safe : p.noTrapAt limit = true) {f} (mem : f ∈ p.funcs) :
    ∃ n, p.funcStackBytes f.id = some n ∧ n < limit := by
  obtain ⟨_,run⟩ := present safe
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,idx,_⟩ := option_bind_some run
  have hit : p.lookupFunc? f.id = some f := by
    rw [← index_functions idx]
    exact (Table.make_get_mem (index_sound idx).funcs _ _).mpr
      (Progress.mapMember (fun g => (g.id,g)) mem)
  obtain ⟨n,bytes,_,lt⟩ := (certificate safe).2.2 _ _ hit
  exact ⟨n,bytes,lt⟩

/-- All live threads have a certified current expression, lexical targets
and a certified resumption for each saved caller. The common inclusive
budget is limit - 1. A trapped machine has no live control to resume, since
a failed push can install its continuation without allocating its frame. -/
def StackBoundWf (p : Prog) (limit : Nat) (s : ConcState) : Prop :=
  s.status ≠ .trapped → ∃ env types, index p = some env ∧ collectProgTypes p = some types ∧
    StackProof.Bounded p limit env types s.threads

namespace StackProof

private theorem startReady {f : Func} {ft x base} (get : types.get f.id = some ft)
    (ctx : ConcInit.EntryCtx env f x) (code : Code env ft x f.body)
    (fit : Fits p limit base [] f.body) :
    Ready p limit env types base f.id .empty .empty none [] f.body := by
  obtain ⟨_,j,l,_⟩ := (ConcInit.entry_context) ctx
  refine ⟨fit,?_,ft,x,get,code,?_⟩
  · rintro t (⟨_,h⟩ | ⟨_,h⟩ | h) <;> cases h
  unfold key
  rw [j,l]
  exact ⟨_,_,.empty,fun _ _ _ => ⟨rfl,rfl⟩⟩

private def freshPC (f : Func) (fs : List ConcFrame := []) : PC :=
  ⟨f.id,.empty,.empty,none,[],fs,f.body⟩

theorem started {id f vs t} (start : Conc.startThread id f vs = some t) :
    pc t = freshPC f ∧ t.completed = none := by
  obtain ⟨_,_,eq⟩ := option_bind_some start
  cases eq
  let a : ThreadState := {tid := id, funcId := f.id, expr := f.body}
  exact foldInv (P := fun t => pc t = freshPC f ∧ t.completed = none)
    ((f.paramVals.map Prod.fst).zip vs) (fun u x => u.set x.1 x.2) a ⟨rfl,rfl⟩ fun _ _ _ h => h

private theorem initialState {args code start} (init : initConcState p args code start = some s) :
    s.status = .running ∧ ∃ f t, p.lookupFunc? p.main = some f ∧
      s.threads = SortedMap.empty.insert 0 t ∧ pc t = freshPC f ∧ t.completed = none := by
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨f,hit,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨t,run,init⟩ := option_bind_some init
  cases init
  exact ⟨rfl,f,t,hit,rfl,started run⟩

private theorem entryTypes (safe : p.noTrapAt limit = true) :
    ∃ env types, index p = some env ∧ collectProgTypes p = some types ∧
      ∀ f ∈ p.funcs, ∃ ft x, types.get f.id = some ft ∧
        ConcInit.EntryCtx env f x ∧ Code env ft x f.body := by
  obtain ⟨_,h⟩ := present safe
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨e,idx,h⟩ := option_bind_some h
  obtain ⟨_,run,_⟩ := option_bind_some h
  have get (a : Func) (m : a ∈ p.funcs) : e.functions.get a.id = some a :=
    (Table.make_get_mem (index_sound idx).funcs _ _).mpr (Progress.mapMember (fun g => (g.id,g)) m)
  obtain ⟨ts,col,entries,_⟩ := (TypeReplay.collectAll) run .nil (by
    intro a ma b mb eq
    have ha := get a ma
    rw [eq,get b mb] at ha
    exact (Option.some.inj ha).symm)
  refine ⟨e,ts,idx,?_,fun f m => ?_⟩
  · unfold collectProgTypes; rw [idx]; exact col
  obtain ⟨ft,hft,x,ctx,_,tr,check⟩ := entries f m
  exact ⟨ft,x,hft,ctx,f,tr,check⟩

end StackProof

theorem MainLive.init {args code start} (init : initConcState p args code start = some s) :
    MainLive s := by
  obtain ⟨_,_,t,_,ts,_,active⟩ := initialState init
  intro _
  rw [ts]
  exact ⟨_,SortedMap.find?_insert_same ..,active⟩

theorem StackBoundWf.init {args code start} (safe : p.noTrapAt limit = true)
    (init : initConcState p args code start = some s) : StackBoundWf p limit s := by
  obtain ⟨e,ts,idx,col,entries⟩ := entryTypes safe
  obtain ⟨_,f,t,hit,threads,pcEq,_⟩ := initialState init
  obtain ⟨ft,x,get,ctx,body⟩ := entries f (List.mem_of_find?_eq_some hit)
  obtain ⟨n,_,h,lt⟩ := (certificate safe).2.2 _ _ hit
  intro _
  refine ⟨e,ts,idx,col,?_⟩
  rw [threads]
  intro i u find _
  by_cases eq : i = 0
  · subst i; rw [SortedMap.find?_insert_same] at find; cases find
    rw [pcEq]
    exact ⟨startReady get ctx body ⟨n,h,by change 0 + n < limit; rw [Nat.zero_add]; exact lt⟩,trivial⟩
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_empty] at find
  cases find

namespace StackProof
open Conc

variable {t : ThreadState} {ft : FuncTypes}

private def Same (t u : ThreadState) := pc u = pc t ∧ u.completed = t.completed

private theorem Same.trans {a b d} (ab : Same a b) (bd : Same b d) : Same a d :=
  ⟨bd.1.trans ab.1,bd.2.trans ab.2⟩

private theorem unchanged {a : ThreadState} : Same a a := ⟨rfl,rfl⟩

private theorem foldSame {α : Type} (ls : List α) (op : ThreadState → α → ThreadState)
    (keep : ∀ a i, Same a (op a i)) : Same t (ls.foldl op t) :=
  foldInv ls op t unchanged fun a i _ h => h.trans (keep a i)

theorem bindVals {vs ds} : Post (Same t) (t.bindVals ds vs) := by
  argK
  refine Post.ret (foldSame _ _ ?_)
  exact fun _ _ => ⟨rfl,rfl⟩

theorem moves {ds rs} : Post (Same t) (t.moves ds rs) :=
  Post.any fun _ => Post.any fun _ => Post.ret ⟨rfl,rfl⟩

private theorem unpack {ds rs zs} : Post (Same t) (t.unpack rs ds zs) := by
  refine Post.bind moves ?_; intro u h
  refine Post.ret (h.trans (foldSame _ _ ?_))
  exact fun _ _ => ⟨rfl,rfl⟩

private abbrev Threads := SortedMap Nat ThreadState
private def Main (ts : Threads) := ∃ t, ts.find? 0 = some t ∧ t.completed = none

private theorem insertBound {ts : Threads} {i t} (ok : Bounded p limit env types ts)
    (h : t.completed = none → Good p limit env types (pc t)) :
    Bounded p limit env types (ts.insert i t) := by
  intro j u hit
  by_cases eq : j = i
  · subst j; rw [SortedMap.find?_insert_same] at hit; cases hit; exact h
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  exact ok j u hit

private theorem insertMain {ts : Threads} {i t} (ok : Main ts)
    (h : i = 0 → t.completed = none) : Main (ts.insert i t) := by
  by_cases eq : 0 = i
  · subst i; exact ⟨_,SortedMap.find?_insert_same ..,h rfl⟩
  obtain ⟨u,find,active⟩ := ok
  exact ⟨u,(SortedMap.find?_insert_ne _ _ eq).trans find,active⟩

private def Shift (p : Prog) (a b : Threads) :=
  (Main a → Main b) ∧ ∀ {limit env types}, Bounded p limit env types a →
    (∀ f ∈ p.funcs, Good p limit env types (freshPC f)) → Bounded p limit env types b

private theorem still {a} : Shift p a a := ⟨id,fun h _ => h⟩

private theorem updated {a b : Threads} {id t u} (h : Shift p a b)
    (hit : a.find? id = some t) (same : Same t u) : Shift p a (b.insert id u) := by
  constructor
  · intro m
    apply insertMain (h.1 m)
    intro eq
    subst id
    obtain ⟨_,g,active⟩ := m
    cases Option.some.inj (hit.symm.trans g)
    exact same.2.trans active
  · intro l e ts ok fresh
    apply insertBound (h.2 ok fresh)
    intro active
    rw [same.1]
    exact ok _ _ hit (same.2.symm.trans active)

def Normal (p : Prog) (s : ConcState) (t : ThreadState) (ch : Change) :=
  ch.1.status = s.status ∧ Shift p s.threads ch.1.threads ∧
  Same t ch.2.1 ∧ ch.2.2 ≠ .trap ∧ ch.2.2 ≠ .stackOverflow

local macro "plainK" : tactic => `(tactic|
  (refine Post.ret ⟨rfl,still,?_,(by intro bad; cases bad),(by intro bad; cases bad)⟩
   first | exact ⟨rfl,rfl⟩ | assumption))

theorem ghostNormal (op : GhostOp) : Post (Normal p s t) (Conc.ghost p.wordWidth ft s t op) := by
  cases op <;> unfold Conc.ghost <;> try plainK
  case promoteAtomic =>
    argK; matchK; argK; argK; argK
    matchK; argK; plainK
  case demoteAtomic => argK; matchK; argK; argK; plainK
  case deposit => argK; refine Post.bind moves ?_; intro _ _; plainK
  all_goals refine Post.bind moves ?_; intro _ _; plainK

private theorem loadNormal {r ds} : Post (Normal p s t) (load p.wordWidth ft s t r ds) := by
  argK; matchK; (iterate 4 argK)
  refine Post.bind bindVals ?_; intro _ h
  refine Post.ret ⟨rfl,still,h.trans ?_,(by intro bad; cases bad),(by intro bad; cases bad)⟩
  refine foldSame _ _ ?_
  exact fun _ _ => ⟨rfl,rfl⟩

private theorem storeNormal {r d bs} : Post (Normal p s t) (store s t r d bs) := by
  argK; argK; plainK

private theorem allocNormal {a n addr len r al} :
    Post (Normal p s t) (allocate p.wordWidth s t addr n a len r al false) := by
  argK; plainK

private theorem freeNormal {r} : Post (Normal p s t) (free s t r false) := by
  argK; matchK; argK; argK; argK; plainK

private theorem packNormal {tag : Option Nat} {i : Nat} {slots vs : List Nat} {u : ThreadState}
    (h : Same t u) :
    Same t (tag.elim ((slots.drop (List.length vs)).foldl
      (fun a d => a.set d (.word 0)) u) (fun a => (slots.drop vs.length).foldl
      (fun a d => a.set d (.word 0)) u |>.number a i)) := by
  have eq := h.trans (foldSame (slots.drop vs.length) (fun a d => a.set d (.word 0))
    (fun _ _ => ⟨rfl,rfl⟩))
  cases tag <;> exact eq

def Ordinary : MemOp → Prop
  | .pushStack .. | .popStack .. => False
  | _ => True

theorem memNormal (op : MemOp) (ok : Ordinary op) :
    Post (Normal p s t) (Conc.memory p ft limit c s t op) := by
  cases op <;> unfold Conc.memory
  case pushStack | popStack => cases ok
  case load | take => exact loadNormal
  case put | store => argK; matchK; argK; argK; exact storeNormal
  case putTag =>
    argK; dsimp; split
    · plainK
    · exact storeNormal
  case mkPack =>
    argK; argK; refine Post.bind moves ?_; intro u h
    exact Post.ret ⟨rfl,still,packNormal h,(by intro bad; cases bad),(by intro bad; cases bad)⟩
  case openPack => refine Post.bind unpack ?_; intro _ _; plainK
  case ptrSplit =>
    argK; refine Post.bind moves ?_; intro u h; argK
    exact Post.ret ⟨rfl,still,h,(by intro bad; cases bad),(by intro bad; cases bad)⟩
  case ptrJoin | mkClosure => refine Post.bind moves ?_; intro _ _; plainK
  case freeCell => exact freeNormal
  all_goals repeat first | plainK | argK

private def PairOk (s : ConcState) (t : ThreadState) (a : ConcState) (b : ThreadState) :=
  a.status = s.status ∧ a.threads = s.threads ∧ Same t b

private theorem PairOk.trans {a b d e} (x : PairOk s t a b) (y : PairOk a b d e) :
    PairOk s t d e := ⟨y.1.trans x.1,y.2.1.trans x.2.1,x.2.2.trans y.2.2⟩

private theorem observed {r ord m ds vs} :
    Post (fun ab => PairOk s t ab.1 ab.2) (observe s t r ord m ds vs) := by
  refine Post.bind bindVals ?_; intro u h
  cases ord <;> first
    | exact Post.ret ⟨rfl,rfl,h⟩
    | refine Post.ret ⟨rfl,rfl,h.trans (foldSame _ _ ?_)⟩; exact fun _ _ => ⟨rfl,rfl⟩

private theorem sameAdvance (t : ThreadState) (w : View) : Same t (t.advance w) := ⟨rfl,rfl⟩

private theorem sameRel (t : ThreadState) : Same t {t with relView := t.curView} := ⟨rfl,rfl⟩

private theorem sameWrite (t : ThreadState) (b : Bool) (v stamp : View) :
    Same t ((if b then t.advance v else t).wrote stamp) := by
  cases b <;> exact ⟨rfl,rfl⟩

private theorem published {r ord bs} :
    Post (fun ab => PairOk s t ab.1 ab.2.1) (publish s t r ord bs) := by
  argK; argK
  by_cases pos : 0 < bs.length
  · dsimp
    rw [dite_eq_left pos]
    argK
    exact Post.ret ⟨rfl,rfl,sameWrite _ _ _ _⟩
  · dsimp; rw [dite_eq_right pos]; exact Post.fail

private theorem normalPair {a b} {ev : ConcAction} (h : PairOk s t a b)
    (ht : ev ≠ .trap) (ho : ev ≠ .stackOverflow) : Normal p s t (a,b,ev) :=
  ⟨h.1,by change Shift p s.threads a.threads; rw [h.2.1]; exact still,h.2.2,ht,ho⟩

private theorem casNormal {ty weak succ fail r exp des ds ok} :
    Post (Normal p s t) (cas p.wordWidth ft c s t ty weak succ fail r exp des ds ok) := by
  iterate 5 argK
  refine Post.bind observed ?_; rintro ⟨a,b⟩ h
  dsimp
  split
  · exact Post.ret (normalPair (a := a) (b := b.number ok 0) h
      (by intro bad; cases bad) (by intro bad; cases bad))
  argK; argK; argK
  refine Post.bind published ?_; rintro ⟨d,e,w⟩ h'
  exact Post.ret (normalPair (a := d) (b := e.number ok 1) (h.trans h')
    (by intro bad; cases bad) (by intro bad; cases bad))

private theorem barrierOk (kind : FenceKind) :
    (barrier s t kind).1.status = s.status ∧ Shift p s.threads (barrier s t kind).1.threads ∧
    Same t (barrier s t kind).2 := by
  have shift (v : View) :
      Shift p s.threads ((s.threads.entries.filter fun x => x.2.completed.isNone).foldl
        (fun ts x => ts.insert x.1 (x.2.acquire v)) s.threads) := by
    refine foldInv _ _ _ still ?_
    intro ts a m prev
    exact updated prev ((SortedMap.find?_eq_some_iff_mem ..).mpr (List.mem_filter.mp m).1)
      ⟨rfl,rfl⟩
  have advance (v w : View) : Same t { (t.advance v).advance w with relView := ((t.advance v).advance w).curView } :=
    ((sameAdvance t v).trans (sameAdvance _ w)).trans (sameRel _)
  cases kind with
  | compiler => exact ⟨rfl,still,rfl,rfl⟩
  | globalExpedited =>
    let z := t.advance t.acqView
    let live := s.threads.entries.filter fun x => x.2.completed.isNone
    let w := live.foldl (fun a x => a.join x.2.curView) z.curView
    exact ⟨rfl,shift z.curView,advance t.acqView w⟩
  | mem ord _ =>
    cases ord with
    | seqCst => exact ⟨rfl,still,advance t.acqView s.heap.scFenceView⟩
    | acqRel => exact ⟨rfl,still,(sameAdvance _ _).trans (sameRel _)⟩
    | _ => exact ⟨rfl,still,rfl,rfl⟩

theorem effectNormal (op : EffectOp) :
    Post (Normal p s t) (effect p.wordWidth ft mmio c s t op) := by
  cases op <;> unfold effect
  case atomicCas => exact casNormal
  case atomicLoad =>
    argK; argK; refine Post.bind observed ?_; rintro ⟨a,b⟩ h
    exact Post.ret (normalPair h (by intro bad; cases bad) (by intro bad; cases bad))
  case atomicStore =>
    argK; argK; refine Post.bind published ?_; rintro ⟨a,b,m⟩ h
    exact Post.ret (normalPair h (by intro bad; cases bad) (by intro bad; cases bad))
  case atomicRmw =>
    iterate 4 argK
    refine Post.bind observed ?_; rintro ⟨a,b⟩ h
    refine Post.bind published ?_; rintro ⟨d,e,m⟩ h'
    exact Post.ret (normalPair (h.trans h') (by intro bad; cases bad) (by intro bad; cases bad))
  case fence kind _ _ _ =>
    argK; argK; refine Post.bind bindVals ?_; intro u h
    obtain ⟨a,b,d⟩ := barrierOk (s := s) (t := t) (p := p) kind
    exact Post.ret ⟨a,b,d.trans h,(by intro bad; cases bad),(by intro bad; cases bad)⟩
  all_goals repeat first | plainK | argK

private theorem matchNormal {tid r specs} :
    Post (fun a => Normal p s t a.2) (matchArm p ft s t tid r specs) := by
  argK; matchK; (iterate 6 argK)
  rename_i owner _ _ _ _ _ _ _ _
  cases owner <;> cases specs <;> try exact Post.fail
  · argK; plainK
  · argK; argK
    refine Post.ret ⟨rfl,still,foldSame _ _ ?_,(by intro bad; cases bad),(by intro bad; cases bad)⟩
    exact fun _ _ => ⟨rfl,rfl⟩

private theorem spawnNormal {fn rs d} : Post (Normal p s t) (Conc.spawn p s t fn rs d) := by
  intro ch h
  obtain ⟨f,hit,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨u,st,h⟩ := option_bind_some h
  cases h
  obtain ⟨eq,active⟩ := started st
  refine ⟨rfl,⟨fun m => insertMain m (fun _ => active),?_⟩,⟨rfl,rfl⟩,
    (by intro bad; cases bad),(by intro bad; cases bad)⟩
  intro l e ts ok fresh
  apply insertBound ok
  intro _
  change Good p l e ts (pc u)
  rw [eq]
  exact fresh f (List.mem_of_find?_eq_some hit)

theorem narrowNormal (op : NarrowCond) :
    Post (fun a => Normal p s t a.2) (Conc.narrow p ft c s t op) := by
  cases op <;> unfold Conc.narrow <;> dsimp
  case brMatch => exact matchNormal
  case brSpawn =>
    split
    · plainK
    · exact spawnNormal.bind fun _ h => Post.ret h
  case brAllocCell =>
    argK; split
    · plainK
    argK
    split
    · rename_i h; exact Post.ret (allocNormal _ h)
    · plainK
  case brNz =>
    argK; argK; split
    · refine Post.bind moves ?_; intro _ _; split <;> plainK
    · split <;> plainK
    · exact Post.fail
  case brLt | brLe =>
    argK; argK; refine Post.bind moves ?_; intro _ _; split <;> plainK
  case brPoolCastPod =>
    iterate 3 argK
    split
    case' isFalse => argK
    all_goals
      refine Post.bind moves ?_; intro _ h; split
      · exact Post.ret ⟨rfl,still,h,(by intro bad; cases bad),(by intro bad; cases bad)⟩
      · plainK
  case brOpenPack =>
    argK; argK; argK; refine Post.bind unpack ?_; intro _ _; plainK
  all_goals repeat first | plainK | argK | split

private theorem stepInv (run : stepConc p types mmio ext limit s c = .ok s' ev) :
    s.status = .running ∧ ∃ t ft a b action, s.threads.find? c.tid = some t ∧
      t.tid = c.tid ∧ t.completed = none ∧ types.get t.funcId = some ft ∧
      transition p ft mmio ext limit s t c = some (a,b,action) ∧
      s' = {a with threads := a.threads.insert c.tid b} ∧ ev = ⟨c.tid,action⟩ := by
  unfold stepConc at run
  split at run <;> try cases run
  rename_i t status hit
  split at run <;> try cases run
  rename_i ready
  split at run <;> try cases run
  rename_i ft get
  split at run <;> try cases run
  rename_i a b act tr
  have id : t.tid = c.tid := by
    by_cases eq : t.tid = c.tid
    · exact eq
    have ne : (t.tid != c.tid) = true := by
      unfold bne; rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (fun e => eq (Nat.beq_eq.mp e))
    rw [ne,Bool.or_true] at ready
    exact (ready rfl).elim
  have active : t.completed = none := by
    cases h : t.completed with
    | none => rfl
    | some => rw [h] at ready; exact (ready rfl).elim
  exact ⟨status,t,ft,a,b,act,hit,id,active,get,tr,rfl,rfl⟩

theorem enterLive {h k rs} :
    Post (fun u => u.completed = none) (enter p h t k rs) := by
  unfold enter
  dsimp
  repeat first
    | exact Post.fail
    | intro u hit; obtain ⟨_,st,eq⟩ := option_bind_some hit; cases eq; exact (started st).2
    | argK
    | split

private def MainAfter (s : ConcState) (t : ThreadState) (ch : Change) :=
  ch.1.status = .running → Main s.threads → Main (ch.1.threads.insert t.tid ch.2.1)

private theorem mainNormal {ch} (active : t.completed = none) (h : Normal p s t ch) :
    MainAfter s t ch := fun _ m => insertMain (h.2.1.1 m) (fun _ => h.2.2.1.2.trans active)

private theorem Post.imp {α} {P Q : α → Prop} {o} (h : Post P o) (k : ∀ a, P a → Q a) :
    Post Q o := fun a hit => k a (h a hit)

private theorem mainCall {k rs ds next} (active : t.completed = none) :
    Post (MainAfter s t) (Conc.call p ext limit s t k rs ds next) := by
  unfold Conc.call
  dsimp
  split
  · exact Post.ret (fun bad => nomatch bad)
  split
  · argK; argK
    split
    · exact Post.ret (fun bad => nomatch bad)
    argK; argK
    refine Post.bind bindVals ?_; intro u h
    exact Post.ret fun _ m => insertMain m (fun _ => h.2.trans active)
  refine Post.bind enterLive ?_; intro _ h
  exact Post.ret fun _ m => insertMain m (fun _ => h)

private theorem mainResume {rs} (active : t.completed = none) :
    Post (MainAfter s t) (resume p.wordWidth s t rs) := by
  argK; argK
  split
  · refine Post.ret fun run m => insertMain m ?_
    intro eq
    change (if t.tid == 0 then ConcStatus.halted _ else .running) = .running at run
    rw [eq] at run; cases run
  · refine Post.bind bindVals ?_; intro u h
    exact Post.ret fun _ m => insertMain m (fun _ => h.2.trans active)

private theorem mainMem {op} (active : t.completed = none) :
    Post (MainAfter s t) (Conc.memory p ft limit c s t op) := by
  cases op with
  | pushStack =>
    unfold Conc.memory
    dsimp
    split
    · exact Post.ret (fun bad => nomatch bad)
    argK
    exact Post.ret fun _ m => insertMain m (fun _ => active)
  | popStack =>
    argK; matchK; argK; argK; argK
    dsimp
    matchK; argK
    exact Post.ret fun _ m => insertMain m (fun _ => active)
  | _ => refine (memNormal _ ?_).imp fun _ h => mainNormal active h; trivial

private theorem mainJump {u target rs} (active : ThreadState.completed u = none) :
    Post (MainAfter s t) (jump s u target rs) :=
  moves.bind fun _ h => Post.ret fun _ m => insertMain m (fun _ => h.2.trans active)

private theorem mainTransition (active : t.completed = none) :
    Post (MainAfter s t) (transition p ft mmio ext limit s t c) := by
  unfold transition
  cases t.expr with
  | step i next =>
    cases i with
    | mem => exact mainMem active
    | ghost op => exact (ghostNormal (p := p) op).imp fun _ h => mainNormal (t := {t with expr := next}) active h
    | effect op => exact (effectNormal (p := p) op).imp fun _ h => mainNormal (t := {t with expr := next}) active h
    | pure => argK; exact Post.ret fun _ m => insertMain m (fun _ => active)
  | call => exact mainCall active
  | threadJoin =>
    intro ch h
    obtain ⟨k,_,h⟩ := option_bind_some h
    obtain ⟨child,hit,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,get,h⟩ := option_bind_some h
    cases h
    have change : Shift p s.threads (s.threads.insert k {child with joined := true}) :=
      updated still hit ⟨rfl,rfl⟩
    exact fun _ m => insertMain (change.1 m) fun _ => (bindVals _ get).2.trans active
  | jp => exact Post.ret fun _ m => insertMain m (fun _ => active)
  | loop => exact mainJump active
  | jmp | contLoop => argK; exact mainJump active
  | tailCall =>
    argK; refine Post.bind enterLive ?_; intro _ h
    exact Post.ret fun _ m => insertMain m (fun _ => h)
  | ret => exact mainResume active
  | branch op =>
    refine Post.bind (narrowNormal op) ?_
    rintro ⟨i,a,b,act⟩ h; argK
    exact Post.ret fun _ m => insertMain (h.2.1.1 m) (fun _ => h.2.2.1.2.trans active)
  | exit => argK; exact Post.ret (fun bad => nomatch bad)
  | trap => exact Post.ret (fun bad => nomatch bad)

end StackProof

theorem MainLive.step (main : MainLive s) (run : stepConc p types mmio ext limit s c = .ok s' ev) :
    MainLive s' := by
  obtain ⟨status,t,ft,a,b,act,_,id,active,_,tr,rfl,rfl⟩ := stepInv run
  intro next
  change Main (a.threads.insert c.tid b)
  rw [← id]
  exact mainTransition active _ tr next (main status)

namespace StackProof
open Conc

variable {t : ThreadState} {ft : FuncTypes} {x : Ctx} {base : Nat}
  {u : Jumps} {v : Loops} {l : Option JoinTarget} {stk : List Nat} {fid : Nat} {e : Expr}

private def Within (limit base : Nat) (o : Option Nat) :=
  ∃ n, o = some n ∧ base + n < limit

private theorem splitMax {a b} (ok : Within limit base (both a b)) :
    Within limit base a ∧ Within limit base b := by
  obtain ⟨_,h,lt⟩ := ok
  obtain ⟨i,hi,h⟩ := option_bind_some h
  obtain ⟨j,hj,h⟩ := option_bind_some h
  cases h
  exact ⟨⟨i,hi,Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) _) lt⟩,
    j,hj,Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right _ _) _) lt⟩

private theorem Fits.current (h : Fits p limit base stk e) : base + stk.sum < limit := by
  obtain ⟨n,eq,lt⟩ := h
  have peakLe := (stable (a := bounds p) (b := bounds p) (fun _ _ h => h) p e stk n eq).1
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left peakLe _) lt

private theorem Ready.next {stk' e'} (h : Ready p limit env types base fid u v l stk e)
    (fit : Fits p limit base stk' e')
    (go : ∀ {ft x}, Code env ft x e → ∃ y, key y = key x ∧ Code env ft y e') :
    Ready p limit env types base fid u v l stk' e' := by
  obtain ⟨ft,x,hft,code,scope⟩ := h.checked
  obtain ⟨y,eq,cy⟩ := go code
  exact ⟨fit,h.targets,ft,y,hft,cy,by rw [eq]; exact scope⟩

private theorem afterInstr {op next} (h : Code env ft x (.step op next)) :
    ∃ y, key y = key x ∧ Code env ft y next := by
  obtain ⟨f,tr,z,run⟩ := h
  obtain ⟨y,step,_,tr⟩ := tr.step_inv
  rw [verifyExpr,step] at run
  exact ⟨y,Scope.instr op _ step,f,tr,z,run⟩

private theorem afterCall {k rs cs ds es σ q next}
    (h : Code env ft x (.call k rs cs ds es σ q next)) :
    ∃ y, key y = key x ∧ Code env ft y next := by
  obtain ⟨f,tr,z,run⟩ := h
  obtain ⟨y,call,_,tr⟩ := tr.call_inv
  rw [verifyExpr,call] at run
  exact ⟨y,Scope.callerKey _ call,f,tr,z,run⟩

private theorem afterJoin {r tok ds es q next}
    (h : Code env ft x (.threadJoin r tok ds es q next)) :
    ∃ y, key y = key x ∧ Code env ft y next := by
  obtain ⟨f,tr,z,run⟩ := h
  obtain ⟨n,fn,σ,a,sig,y,take,val,child,out,_,tr⟩ := tr.threadJoin_inv
  rw [verifyExpr,take] at run
  obtain ⟨_,eq,run⟩ := option_bind_some run
  cases eq
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,ch,run⟩ := option_bind_some run
  rw [child] at ch; cases ch
  obtain ⟨_,op,run⟩ := option_bind_some run
  rw [out] at op; cases op
  exact ⟨y,(Scope.outKey _ out).trans (Scope.take _ take),f,tr,z,run⟩

private theorem armCode {f es ss i z} (trace : CheckedArms env f ft x es ss)
    (ok : verifyArms env f x es ss = some z) (get : listGet es i = some e) :
    ∃ y, key y = key x ∧ Code env ft y e := by
  induction es generalizing x ss i with
  | nil => cases get
  | cons a es ih =>
    cases trace with
    | @cons _ _ _ arm rest y b _ act tr body tail =>
      cases i with
      | zero => cases get; exact ⟨y,Scope.activateKey arm _ act,f,tr,b,body⟩
      | succ i =>
        rw [verifyArms,act] at ok
        obtain ⟨_,eq,ok⟩ := option_bind_some ok
        cases eq
        obtain ⟨_,eq,rest⟩ := option_bind_some ok
        rw [body] at eq; cases eq
        have next := ih tail rest get
        exact next

private theorem afterBranch {op es i} (hit : listGet es i = some e)
    (h : Code env ft x (.branch op es)) : ∃ y, key y = key x ∧ Code env ft y e := by
  obtain ⟨f,tr,z,run⟩ := h
  obtain ⟨y,ss,b,nar,_,fold,_,ts⟩ := tr.branch_inv
  rw [verifyExpr,nar] at run
  obtain ⟨_,eq,run⟩ := option_bind_some run
  cases eq
  obtain ⟨_,res,run⟩ := option_bind_some run
  rw [fold] at res; cases res
  obtain ⟨a,eq,body⟩ := armCode ts run hit
  have eb : key b = key y := Post.fold (k := key) (fun _ a => Scope.reserveKey a) b fold
  exact ⟨a,eq.trans (eb.trans (Scope.narrowKey op _ nar)),body⟩

private theorem armFit {es i} (hit : listGet es i = some e)
    (ok : Within limit base (arms p (bounds p) stk es)) : Fits p limit base stk e := by
  induction es generalizing i with
  | nil => cases hit
  | cons a es ih =>
    have pair := splitMax (a := peak p (bounds p) stk a) (b := arms p (bounds p) stk es) ok
    cases i with
    | zero => cases hit; exact pair.1
    | succ i => exact ih hit pair.2

private theorem declare {j vs cs q body next}
    (h : Ready p limit env types base fid u v l stk (.jp j vs cs q body next)) :
    Ready p limit env types base fid (u.insert j (vs.map Prod.fst,body)) (v.insert j l) l stk next := by
  have pair := splitMax (a := peak p (bounds p) (frames cs) body)
    (b := peak p (bounds p) stk next) h.fits
  obtain ⟨ft,x,get,⟨f,tr,z,run⟩,scope⟩ := h.checked
  obtain ⟨a,b,tc,tp,rfl,rfl,bind,_,tb,hb,_,tn⟩ := tr.jp_inv
  rw [verifyExpr] at run
  obtain ⟨_,fresh,run⟩ := option_bind_some run
  obtain ⟨_,bind',run⟩ := option_bind_some run
  rw [bind] at bind'; cases bind'
  obtain ⟨_,body',run⟩ := option_bind_some run
  rw [hb] at body'; cases body'
  refine ⟨pair.2,h.targets.push (cs := cs) pair.1,ft,_,get,⟨f,tn,z,run⟩,?_⟩
  have ka := Scope.portsKey _ bind
  exact scope.push (Option.isNone_iff_eq_none.mp (guardOk fresh))
    ⟨cs,rfl,pair.1,a,ka,f,tb,b,hb⟩

/-- Only the current activation's actual hardware stack is needed at a
transfer. The two verifier witnesses read the same dense cap registers. -/
private def Actual (env : Env) (ft : FuncTypes) (t : ThreadState) (e : Expr) :=
  ∃ i x, CtxWf x ∧ StackMatches i x t.hwStack ∧ Code env ft x e

private theorem transferFit {y port vs ids w i x' y' port' t cs}
    (ag : ft.Agrees x) (h : complete x port vs ids w = some y)
    (ports : port.cs = List.map Prod.snd cs)
    (wf : CtxWf x') (sm : StackMatches i x' (ThreadState.hwStack t))
    (ag' : ft.Agrees x') (actual : complete x' port' vs ids w = some y') :
    frames cs = t.hwStack.map Prod.snd := by
  obtain ⟨ts,get,eq,_⟩ := completed ag h
  apply depths
  intro d n
  rw [← ports,eq]
  exact stackTags ag' wf sm actual get d n

private theorem jumping {j vs ids w}
    (h : Ready p limit env types base t.funcId t.joins t.joinLoops t.loopTarget stk
      (.jmp j vs ids w)) (get : types.get t.funcId = some ft)
    (act : Actual env ft t (.jmp j vs ids w)) :
    ∃ target saved, t.joins.find? j = some target ∧ t.joinLoops.find? j = some saved ∧
      Ready p limit env types base t.funcId t.joins t.joinLoops saved
        (t.hwStack.map Prod.snd) target.2 := by
  obtain ⟨_,x,hft,⟨_,tr,_,run⟩,scope⟩ := h.checked
  cases Option.some.inj (hft.symm.trans get)
  obtain ⟨_,_,wf,sm,_,tr',_,run'⟩ := act
  rw [verifyExpr] at run run'
  obtain ⟨_,hit,con⟩ := option_bind_some run
  obtain ⟨_,_,con'⟩ := option_bind_some run'
  obtain ⟨target,saved,k,hj,hl,⟨cs,eq,fit,y,ky,code⟩,ok⟩ := scope.jump hit
  rw [transferFit tr.agrees con eq wf sm tr'.agrees con'] at fit
  refine ⟨target,saved,hj,hl,fit,?_,_,y,get,code,by rw [ky]; exact ok⟩
  rintro a (h₁ | h₂ | e)
  · exact h.targets a (.inl h₁)
  · exact h.targets a (.inr (.inl h₂))
  · subst saved; exact h.targets a (.inr (.inl ⟨j,hl⟩))

private theorem continuing {vs ids w}
    (h : Ready p limit env types base t.funcId t.joins t.joinLoops t.loopTarget stk
      (.contLoop vs ids w)) (get : types.get t.funcId = some ft)
    (act : Actual env ft t (.contLoop vs ids w)) :
    ∃ target, t.loopTarget = some target ∧
      Ready p limit env types base t.funcId t.joins t.joinLoops t.loopTarget
        (t.hwStack.map Prod.snd) target.2 := by
  obtain ⟨_,x,hft,⟨_,tr,_,run⟩,scope⟩ := h.checked
  cases Option.some.inj (hft.symm.trans get)
  obtain ⟨_,_,wf,sm,_,tr',_,run'⟩ := act
  rw [verifyExpr] at run run'
  obtain ⟨_,hit,con⟩ := option_bind_some run
  obtain ⟨_,_,con'⟩ := option_bind_some run'
  obtain ⟨target,k,hl,⟨cs,eq,fit,y,ky,code⟩,ok⟩ := scope.cont hit
  rw [transferFit tr.agrees con eq wf sm tr'.agrees con'] at fit
  exact ⟨target,hl,fit,h.targets,_,y,get,code,by rw [ky]; exact ok⟩

private theorem looping {vs ids w ds cs q body}
    (h : Ready p limit env types base t.funcId t.joins t.joinLoops t.loopTarget stk
      (.loop vs ids w ds cs q body)) (get : types.get t.funcId = some ft)
    (act : Actual env ft t (.loop vs ids w ds cs q body)) :
    Ready p limit env types base t.funcId t.joins t.joinLoops (some (ds.map Prod.fst,body))
      (t.hwStack.map Prod.snd) body := by
  have fit : Fits p limit base (frames cs) body :=
    (splitMax (a := some stk.sum) (b := peak p (bounds p) (frames cs) body) h.fits).2
  obtain ⟨_,x,hft,⟨f,tr,z,run⟩,scope⟩ := h.checked
  cases Option.some.inj (hft.symm.trans get)
  obtain ⟨_,_,wf,sm,_,tr',_,_⟩ := act
  obtain ⟨a,b,_,_,_,rfl,rfl,rfl,con,bind,_,tb⟩ := tr.loop_inv
  obtain ⟨_,_,_,_,_,_,_,_,con',_⟩ := tr'.loop_inv
  have eq := transferFit (cs := cs) tr.agrees con rfl wf sm tr'.agrees con'
  rw [verifyExpr] at run
  obtain ⟨_,d,run⟩ := option_bind_some run
  rw [con] at d; cases d
  obtain ⟨_,d,run⟩ := option_bind_some run
  rw [bind] at d; cases d
  refine ⟨eq ▸ fit,?_,_,b,get,⟨f,tb,z,run⟩,?_⟩
  · rintro a (h₁ | h₂ | e)
    · exact h.targets a (.inl h₁)
    · exact h.targets a (.inr (.inl h₂))
    · cases e; exact ⟨cs,fit⟩
  obtain ⟨u,v,lex,h⟩ := scope
  have ek := Scope.portsKey _ bind
  have ja : a.joins = x.joins := congrArg Prod.fst (Scope.doneKey _ con)
  rw [ek]
  unfold key
  dsimp
  rw [ja]
  exact ⟨_,_,.loop lex ⟨cs,rfl,fit,b,by rw [ek]; unfold key; dsimp; rw [ja],f,tb,z,run⟩,h⟩

private def RunningAt (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes)
    (t : ThreadState) (stk : List Nat) (e : Expr) :=
  Ready p limit env types (baseUsed p.wordWidth t.callStack) t.funcId t.joins t.joinLoops t.loopTarget stk e

private def After (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes)
    (s : ConcState) (c : SchedChoice) (ch : Change) :=
  (ch.1.status ≠ .trapped ∧ ch.2.2 ≠ .trap ∧ ch.2.2 ≠ .stackOverflow ∧
    Shift p s.threads ch.1.threads ∧
    (ch.2.1.completed = none → Good p limit env types (pc ch.2.1))) ∨
  (ch.1.status = .trapped ∧ ¬ StepAddrFits p.wordWidth s c)

private structure Context (p : Prog) (limit : Nat) (env : Env) (types : ProgTypes)
    (s : ConcState) (t : ThreadState) (c : SchedChoice) : Prop where
  run : s.status = .running
  hit : s.threads.find? c.tid = some t
  tau : env.hasTau = false
  closed : p.hasExtern = false
  safe : p.noTrapAt limit = true
  idx : index p = some env
  verified : verifyProg p = .ok ()
  col : collectProgTypes p = some types
  used : t.stackUsed = baseUsed p.wordWidth t.callStack + hwStackBytes t.hwStack
  saved : Saved p limit env types t.callStack

private theorem Context.clean (ctx : Context p limit env types s t c) : s.status ≠ .trapped := by
  rw [ctx.run]; intro h; cases h

private theorem Context.entry {f : Func} {fs} (ctx : Context p limit env types s t c)
    (mem : f ∈ p.funcs) (fit : Fits p limit (baseUsed p.wordWidth fs) [] f.body)
    (saved : Saved p limit env types fs) : Good p limit env types (freshPC f fs) := by
  obtain ⟨ft,x,h,entry,_,tr,body⟩ := verifyProg_entry_agrees ctx.verified ctx.col ctx.idx mem
  exact ⟨startReady h entry ⟨f,tr,body⟩ fit,saved⟩

private theorem Context.fresh (ctx : Context p limit env types s t c) :
    ∀ f ∈ p.funcs, Good p limit env types (freshPC f) := by
  intro f m
  have hit : p.lookupFunc? f.id = some f := by
    rw [← index_functions ctx.idx]
    exact (Table.make_get_mem (index_sound ctx.idx).funcs _ _).mpr
      (Progress.mapMember (fun g => (g.id,g)) m)
  obtain ⟨n,_,h,lt⟩ := (certificate ctx.safe).2.2 _ _ hit
  exact ctx.entry m ⟨n,h,by change 0 + n < limit; rw [Nat.zero_add]; exact lt⟩ trivial

private theorem normalStep {ch next} (ctx : Context p limit env types s t c)
    (ok : RunningAt p limit env types t (t.hwStack.map Prod.snd) next)
    (h : Normal p s {t with expr := next} ch) : After p limit env types s c ch := by
  obtain ⟨st,shift,same,nt,no⟩ := h
  left
  exact ⟨by rw [st]; exact ctx.clean,nt,no,shift,fun _ => by rw [same.1]; exact ⟨ok,ctx.saved⟩⟩

private theorem plainMem (ctx : Context p limit env types s t c) {op next} (ord : Ordinary op)
    (ok : RunningAt p limit env types t (t.hwStack.map Prod.snd) (.step (.mem op) next))
    (fit : Fits p limit (baseUsed p.wordWidth t.callStack) (t.hwStack.map Prod.snd) next) :
    Post (After p limit env types s c) (Conc.memory p ft limit c s {t with expr := next} op) :=
  (memNormal op ord).imp fun _ h => normalStep ctx (ok.next fit afterInstr) h

private theorem memStep (ctx : Context p limit env types s t c) {op next}
    (atOp : t.expr = .step (.mem op) next)
    (ok : RunningAt p limit env types t (t.hwStack.map Prod.snd) (.step (.mem op) next)) :
    Post (After p limit env types s c) (Conc.memory p ft limit c s {t with expr := next} op) := by
  cases op with
  | pushStack n a cell lo hi sv len r al top out frame mem =>
    have fit : Fits p limit (baseUsed p.wordWidth t.callStack)
        (paddedStackBytes n a :: t.hwStack.map Prod.snd) next := ok.fits
    have le : t.stackUsed + paddedStackBytes n a < limit := by
      rw [ctx.used,Nat.add_assoc,Nat.add_comm (hwStackBytes _)]
      exact fit.current
    unfold Conc.memory
    dsimp
    split
    · rename_i bad
      refine Post.ret (.inr ⟨rfl,fun fits => ?_⟩)
      have addr := fits _ ctx.hit
      rw [atOp] at addr
      have room : c.allocAddr.getD (paddedStackBytes s.nextAddr a) + n < p.wordWidth.maxAddr := addr.2.2
      rcases (Bool.or_eq_true _ _).mp bad with h | h
      · exact Nat.not_lt_of_ge (Nat.le_of_lt le) (of_decide_eq_true h)
      · exact Nat.not_le_of_lt room (of_decide_eq_true h)
    argK
    exact Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,
      fun _ => ⟨ok.next fit afterInstr,ctx.saved⟩⟩)
  | popStack r i j k d =>
    argK; matchK; argK; argK; argK
    dsimp
    cases hw : t.hwStack with
    | nil => exact Post.fail
    | cons hd rest =>
      cases hd with
      | mk loc n =>
        have bound := ok.fits
        rw [hw] at bound
        have fit := (splitMax (a := some ((loc,n)::rest |>.map Prod.snd).sum)
          (b := peak p (bounds p) (rest.map Prod.snd) next) bound).2
        argK
        exact Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,
          fun _ => ⟨ok.next fit afterInstr,ctx.saved⟩⟩)
  | _ => exact plainMem ctx trivial ok ok.fits

private theorem resumeStep (ctx : Context p limit env types s t c) {rs} :
    Post (After p limit env types s c) (resume p.wordWidth s t rs) := by
  argK; argK
  cases fs : t.callStack with
  | nil =>
    refine Post.ret (.inl ⟨?_,(by intro h; cases h),(by intro h; cases h),still,fun h => nomatch h⟩)
    split <;> intro bad <;> cases bad
  | cons fr fs' =>
    refine Post.bind bindVals ?_; intro u _
    have ok := ctx.saved
    rw [fs,Saved] at ok
    exact Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,fun _ => ok⟩)

private theorem pushBase (f : ConcFrame) (fs : List ConcFrame) :
    baseUsed p.wordWidth (f::fs) = baseUsed p.wordWidth fs + hwStackBytes f.hwStack + callFrameOverhead p.wordWidth := by
  unfold baseUsed
  rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,
    ← Nat.add_assoc,Nat.add_comm (hwStackBytes _),Nat.add_assoc _ (hwStackBytes _),
    Nat.add_comm (hwStackBytes _),← Nat.add_assoc]

private theorem entered {k rs h} :
    Post (fun u => ∃ f, p.lookupFunc? k = some f ∧ pc u = freshPC f t.callStack)
      (enter p h t (.direct k) rs) := by
  unfold enter
  dsimp
  intro u run
  obtain ⟨f,hit,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨a,st,run⟩ := option_bind_some run
  cases run
  have eq := (started st).1
  exact ⟨f,hit,congrArg (fun z => {z with fs := t.callStack}) eq⟩

private theorem callStep {k rs cs ds es σ q next}
    (ctx : Context p limit env types s t c)
    (ok : RunningAt p limit env types t (t.hwStack.map Prod.snd) (.call k rs cs ds es σ q next)) :
    Post (After p limit env types s c) (Conc.call p ext limit s t k rs ds next) := by
  obtain ⟨n,h,lt⟩ := ok.fits
  change charge p.wordWidth (hwStackBytes t.hwStack) (callee p (bounds p) k)
    (peak p (bounds p) (t.hwStack.map Prod.snd) next) = some n at h
  obtain ⟨m,calleeEq,h⟩ := option_bind_some h
  obtain ⟨r,rest,h⟩ := option_bind_some h
  cases h
  have bound : t.stackUsed + callFrameOverhead p.wordWidth + m < limit := by
    rw [ctx.used,Nat.add_assoc _ _ (callFrameOverhead p.wordWidth),Nat.add_assoc _ _ m]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) _) lt
  have pass : ¬ t.stackUsed + callFrameOverhead p.wordWidth > limit :=
    Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ m) (Nat.le_of_lt bound))
  unfold Conc.call
  dsimp
  rw [ite_eq_right pass]
  cases k with
  | closure | indirect => cases calleeEq
  | extern =>
    intro ch hit
    obtain ⟨_,g,_⟩ := option_bind_some hit
    have yes := guardOk g
    rw [ctx.closed] at yes; cases yes
  | direct k =>
    let fr : ConcFrame := ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,
      t.loopTarget,t.hwStack,ds,next⟩
    have saved : Saved p limit env types (fr::t.callStack) :=
      ⟨ok.next ⟨r,rest,Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right _ _) _) lt⟩
        afterCall,ctx.saved⟩
    refine Post.bind entered ?_; rintro u ⟨f,hit,eq⟩
    have fit : Fits p limit (baseUsed p.wordWidth (fr::t.callStack)) [] f.body := by
      refine ⟨m,(certificate ctx.safe).2.1 k m calleeEq f hit,?_⟩
      rw [pushBase]
      rw [ctx.used] at bound
      exact bound
    have new := ctx.entry (List.mem_of_find?_eq_some hit) fit saved
    have eq' := congrArg (fun a => {a with fs := fr::t.callStack}) eq
    refine Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,fun _ => ?_⟩)
    exact Eq.mpr (congrArg (Good p limit env types) eq') new

private theorem tailStep {k rs cs σ w} (ctx : Context p limit env types s t c)
    (ok : RunningAt p limit env types t (t.hwStack.map Prod.snd) (.tailCall k rs cs σ w)) :
    Post (fun u => Good p limit env types (pc u)) (enter p s.heap t k rs) := by
  have ⟨m,eq,lt⟩ := (splitMax (a := some (hwStackBytes t.hwStack))
    (b := callee p (bounds p) k) ok.fits).2
  cases k with
  | closure | indirect => cases eq
  | extern => exact Post.fail
  | direct k =>
    refine entered.imp ?_
    rintro u ⟨f,hit,pcEq⟩
    rw [pcEq]
    exact ctx.entry (List.mem_of_find?_eq_some hit)
      ⟨m,(certificate ctx.safe).2.1 k m eq f hit,lt⟩ ctx.saved

private theorem jumpStep {rs target} (ctx : Context p limit env types s t c)
    (ok : Ready p limit env types (baseUsed p.wordWidth t.callStack) t.funcId t.joins t.joinLoops l
      (t.hwStack.map Prod.snd) target.2) :
    Post (After p limit env types s c) (jump s {t with loopTarget := l} target rs) := by
  refine Post.bind moves ?_
  intro u h
  have eq := congrArg (fun a => {a with expr := target.2}) h.1
  refine Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,fun _ => ?_⟩)
  exact Eq.mpr (congrArg (Good p limit env types) eq) ⟨ok,ctx.saved⟩

private theorem nextStep (ctx : Context p limit env types s t c) (get : types.get t.funcId = some ft)
    (ok : RunningAt p limit env types t (t.hwStack.map Prod.snd) t.expr)
    (act : Actual env ft t t.expr) :
    Post (After p limit env types s c) (transition p ft mmio ext limit s t c) := by
  unfold transition
  cases eq : t.expr <;> rw [eq] at ok act
  case step op next =>
    cases op with
    | mem => exact memStep ctx eq ok
    | pure =>
      argK
      exact Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,
        fun _ => ⟨ok.next ok.fits afterInstr,ctx.saved⟩⟩)
    | ghost op =>
      exact (ghostNormal (p := p) op).imp fun _ h => normalStep (next := next) ctx (ok.next ok.fits afterInstr) h
    | effect op =>
      exact (effectNormal (p := p) op).imp fun _ h => normalStep (next := next) ctx (ok.next ok.fits afterInstr) h
  case call => exact callStep ctx ok
  case threadJoin r tok ds es q next =>
    intro ch h
    obtain ⟨k,_,h⟩ := option_bind_some h
    obtain ⟨child,hit,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨b,bind,h⟩ := option_bind_some h
    cases h
    have same := congrArg (fun a => {a with expr := next}) (bindVals _ bind).1
    refine .inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),
      updated still hit ⟨rfl,rfl⟩,fun _ => ?_⟩
    exact Eq.mpr (congrArg (Good p limit env types) same) ⟨ok.next ok.fits afterJoin,ctx.saved⟩
  case jp =>
    exact Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,
      fun _ => ⟨declare ok,ctx.saved⟩⟩)
  case loop rs _ _ ds _ _ body =>
    have ready := looping ok get act
    dsimp
    rw [← eq]
    exact jumpStep (target := (ds.map Prod.fst,body)) (rs := rs) ctx ready
  case jmp =>
    obtain ⟨target,saved,hj,hl,ready⟩ := jumping ok get act
    dsimp
    rw [hj,hl,← eq]
    exact jumpStep ctx ready
  case contLoop =>
    obtain ⟨target,hl,ready⟩ := continuing ok get act
    dsimp
    rw [hl]
    exact jumpStep ctx ready
  case tailCall =>
    argK
    refine Post.bind (tailStep ctx ok) ?_
    intro u h
    exact Post.ret (.inl ⟨ctx.clean,(by intro h; cases h),(by intro h; cases h),still,fun _ => h⟩)
  case ret => exact resumeStep ctx
  case branch op es =>
    refine Post.bind (narrowNormal op) ?_
    rintro ⟨i,a,b,ac⟩ ⟨st,shift,same,nt,no⟩
    intro ch h
    obtain ⟨e,hit,h⟩ := option_bind_some h
    cases h
    have fit := armFit (p := p) (stk := t.hwStack.map Prod.snd) hit ok.fits
    have eq' := congrArg (fun a => {a with expr := e}) same.1
    refine .inl ⟨fun h => ctx.clean (st.symm.trans h),nt,no,shift,fun _ => ?_⟩
    exact Eq.mpr (congrArg (Good p limit env types) eq')
      ⟨ok.next fit (afterBranch hit),ctx.saved⟩
  case exit =>
    argK
    rw [← eq] at ok
    exact Post.ret (.inl ⟨(by intro h; cases h),(by intro h; cases h),(by intro h; cases h),
      still,fun _ => ⟨ok,ctx.saved⟩⟩)
  case trap =>
    obtain ⟨_,_,_,_,_,_,_,run⟩ := act
    rw [verifyExpr] at run
    obtain ⟨_,g,_⟩ := option_bind_some run
    have bad := guardOk g
    rw [ctx.tau] at bad
    cases bad

private theorem preserve (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (wf : ConcStateWf p types s) (inv : StackBoundWf p limit s)
    (run : stepConc p types mmio ext limit s c = .ok s' ev) :
    StackBoundWf p limit s' ∧ (StepAddrFits p.wordWidth s c → CleanStep s' ev) := by
  obtain ⟨status,t,ft,a,b,act,hit,_,active,get,tr,rfl,rfl⟩ := stepInv run
  obtain ⟨e,g,idx,valid⟩ := wf.model status
  obtain ⟨e',ts,idx',col,all⟩ := inv (by rw [status]; intro bad; cases bad)
  rw [idx] at idx'; cases idx'
  rw [wf.collected] at col; cases col
  obtain ⟨tg,_,_,_,tw,_⟩ := Progress.live valid hit active
  have body := tw.body
  unfold ThreadBodyWf at body
  rw [active] at body
  obtain ⟨_,aw,⟨ft',get',trace,check⟩,_⟩ := body
  rw [get] at get'; cases get'
  obtain ⟨ready,saved⟩ := all _ _ hit active
  have ctx : Context p limit e types s t c := by
    refine ⟨status,hit,?_,closed,safe,idx,wf.verified,wf.collected,?_,saved⟩
    · change e.toProg.hasTau = false
      rw [(index_sound idx).prog]; exact (certificate safe).1
    rw [tw.used,baseUsed,Nat.add_assoc,Nat.add_comm (hwStackBytes _)]
  have actual : Actual e ft t t.expr := ⟨_,_,aw.context,aw.stack,_,trace,check⟩
  rcases nextStep ctx get ready actual _ tr with ⟨clean,nt,no,shift,bounded⟩ | ⟨bad,space⟩
  · exact ⟨fun _ => ⟨e,types,idx,wf.collected,insertBound (shift.2 all ctx.fresh) bounded⟩,
      fun _ => ⟨clean,nt,no⟩⟩
  exact ⟨fun ne => (ne bad).elim,fun fit => (space fit).elim⟩

end StackProof

theorem StackBoundWf.step (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (wf : ConcStateWf p types s) (inv : StackBoundWf p limit s)
    (run : stepConc p types mmio ext limit s c = .ok s' ev) : StackBoundWf p limit s' :=
  (preserve safe closed wf inv run).1

/-- The accounting equation from the semantic model converts the static
peak bound into a bound on the concrete byte counter. -/
theorem StackBoundWf.stackUsed_lt (inv : StackBoundWf p limit s)
    (wf : ConcStateWf p types s) (run : s.status = .running) {tid t}
    (hit : s.threads.find? tid = some t) (active : t.completed = none) :
    t.stackUsed < limit := by
  obtain ⟨_,_,_,_,bounded⟩ := inv (by rw [run]; intro h; cases h)
  obtain ⟨_,_,_,valid⟩ := wf.model run
  obtain ⟨_,_,_,_,tw,_⟩ := Progress.live valid hit active
  have le := (bounded _ _ hit active).1.fits.current
  change baseUsed p.wordWidth t.callStack + hwStackBytes t.hwStack < limit at le
  rw [tw.used,Nat.add_assoc,Nat.add_comm (hwStackBytes _)]
  exact le

theorem conc_trap_free_step (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (wf : ConcStateWf p types s) (inv : StackBoundWf p limit s)
    (_choice : AdmissibleChoice p s c) (space : StepAddrFits p.wordWidth s c)
    (run : stepConc p types mmio ext limit s c = .ok s' ev) : CleanStep s' ev :=
  (preserve safe closed wf inv run).2 space

/-- Each observation records the actual successor along with its event.
The source of each edge carries the semantic witness for that step. -/
inductive ConcWfTrace (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) : ConcState → List (ConcState × ConcEvent) → ConcState → Prop where
  | nil {s : ConcState} : ConcWfTrace p types mmio ext limit s [] s
  | cons {s s' last : ConcState} {c : SchedChoice} {ev : ConcEvent} {rest : List (ConcState × ConcEvent)} :
    ConcStateWf p types s → AdmissibleChoice p s c → StepAddrFits p.wordWidth s c →
    stepConc p types mmio ext limit s c = .ok s' ev →
    ConcWfTrace p types mmio ext limit s' rest last →
    ConcWfTrace p types mmio ext limit s ((s',ev)::rest) last

theorem conc_trap_free_wf {args code start trace last}
    (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (init : initConcState p args code start = some s)
    (run : ConcWfTrace p types mmio ext limit s trace last) :
    (∀ obs ∈ trace, CleanStep obs.1 obs.2) ∧ last.status ≠ .trapped := by
  have inv := StackBoundWf.init safe init
  have clean : s.status ≠ .trapped := by
    rw [(initialState init).1]; intro h; cases h
  clear init
  induction run with
  | nil => exact ⟨(fun _ m => nomatch m),clean⟩
  | cons wf choice space edge _ ih =>
    have step := conc_trap_free_step safe closed wf inv choice space edge
    obtain ⟨tail,final⟩ := ih (inv.step safe closed wf edge) step.1
    refine ⟨?_,final⟩
    intro obs mem
    cases mem with
    | head => exact step
    | tail _ m => exact tail _ m

/-- Only the default choices for enabled threads need address headroom.
One-step soundness can be supplied independently of the stack proof. -/
theorem conc_progress_wf (safe : p.noTrapAt limit = true) (closed : p.hasExtern = false)
    (wf : ConcStateWf p types s) (inv : StackBoundWf p limit s)
    (valid : ConcGhost.Valid p types s env g) (run : s.status = .running)
    (main : MainLive s) (order : HandleOrder s g)
    (space : ∀ tid, AdmissibleChoice p s {tid} → StepAddrFits p.wordWidth s {tid})
    (sound : ∀ c, AdmissibleChoice p s c →
      ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev) :
    ∃ c s' ev, AdmissibleChoice p s c ∧ stepConc p types mmio ext limit s c = .ok s' ev ∧
      s'.status ≠ .trapped ∧ ev.action ≠ .trap ∧ ev.action ≠ .stackOverflow := by
  obtain ⟨tid,choice⟩ := conc_progress_choice valid run main order
  obtain ⟨s',ev,edge⟩ := sound _ choice
  exact ⟨{tid},s',ev,choice,edge,conc_trap_free_step safe closed wf inv choice (space tid choice) edge⟩

end LambekSpec

