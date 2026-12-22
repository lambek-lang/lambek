import LambekSpec.SoundnessControl

/-!
# Branch preservation

The verifier reserves ports for all arms before checking each arm in turn.
`Checkpoint.selected` recovers the array extension at the chosen arm after
earlier arms have been unwound. `PlaceAt` describes how activation installs
ports there. The run-time proof supplies their denotations through `Writes`
and a separating product of capabilities. `assemble` combines these facts
with the context left after consuming any inputs.

Each branch retains the ghost constructed by its preservation proof.
Ordinary branches preserve the world. Matching also certifies a discriminant
read, allocation extends the world at a fresh location, and spawning splits
the actor's permissions between the parent and child.
-/
namespace LambekSpec.SoundnessBranch
open Verify TypeReplay SoundnessControl SoundnessControl.Checkpoint SoundnessMemPack
open SoundnessEffect (Same Local Context)

variable {ww : WordWidth}
variable {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
  {t u : ThreadState} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
  {env : Env} {g : ConcGhost} {a : ThreadGhost} {ft : FuncTypes}
  {x y z : Ctx} {i j : Inst} {b : Arm} {e : Expr} {f : Func}
  {cond : NarrowCond} {es : List Expr} {ls : List Arm} {n : Nat}

def putV (x : Ctx) (kv : Nat × V) :=
  let (k,v) := kv
  let nonempty := match v with
    | .isOne _ l h | .idx _ l h | .ltPos l h => (l,h)::x.nonempty
    | _ => x.nonempty
  {x with vs := x.vs.setIfInBounds k (some v),undo := .val k :: x.undo,nonempty}

def putC (x : Ctx) (kv : Nat × C) :=
  let (k,v) := kv
  {x with cs := x.cs.setIfInBounds k (some v),undo := .cap k none :: x.undo,live := x.live+1}

def Ordinary (cs : List C) := ∀ v ∈ cs, v.allowedInSig = true

private theorem installV {vs : ValPorts} (wf : CtxWf x) (sp : Blank x.vs vs)
    (cl : ∀ a ∈ vs, a.2.closedIn x.names = true) :
    let y := vs.foldl putV x
    CtxWf y ∧ y.toScope.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop ∧
    y.cs = x.cs ∧ y.floor = x.floor ∧
    (∀ k v, x.val k = some v → y.val k = some v) ∧
    ∀ k v, y.val k = some v → (k,v) ∈ vs ∨ x.val k = some v := by
  induction vs generalizing x with
  | nil => exact ⟨wf,rfl,rfl,rfl,rfl,rfl,fun _ _ h => h,fun _ _ h => .inr h⟩
  | cons kv vs ih =>
    obtain ⟨k,v⟩ := kv
    let z := putV x (k,v)
    have wz : CtxWf z := by
      refine ⟨wf.floor,wf.count,wf.top,?_⟩
      have valid : v.closedIn x.names = true := cl _ (.head _)
      cases v <;> try exact wf.closed
      all_goals
        intro l h m
        rcases List.mem_cons.mp m with eq|m
        · cases eq; exact Bool.and_eq_true_iff.mp valid
        exact wf.closed _ _ m
    obtain ⟨w,ns,js,lp,cs,fl,old,new⟩ := ih wz sp.tail (fun _ m => cl _ (.tail _ m))
    have blank := sp.2 k (.head _)
    have same : z.val k = some v := by
      rw [Ctx.val,show z.vs = x.vs.setIfInBounds k (some v) from rfl,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,
        ite_eq_left rfl,ite_eq_left ((Array.getElem?_eq_some_iff.mp blank).elim (fun h _ => h))]
      rfl
    have other {r} (ne : r ≠ k) : z.val r = x.val r := by
      change (x.vs.setIfInBounds k (some v)).getD r none = x.vs.getD r none
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right (Ne.symm ne),
        Array.getD_eq_getD_getElem?]
    refine ⟨w,ns,js,lp,cs,fl,?_,?_⟩
    · intro r ty h
      by_cases eq : r = k
      · subst r; rw [Ctx.val,Array.getD_eq_getD_getElem?,blank] at h; cases h
      exact old _ _ ((other eq).trans h)
    intro r ty h
    rcases new _ _ h with m|hit
    · exact .inl (.tail _ m)
    by_cases eq : r = k
    · subst r; cases same.symm.trans hit; exact .inl (.head _)
    exact .inr ((other eq).symm.trans hit)

private theorem pushC {k v} (wf : CtxWf x) (blank : x.cs[k]? = some none)
    (ge : x.floor ≤ k) (ord : CapTy.allowedInSig v = true) :
    let z := putC x (k,v)
    CtxWf z ∧ z.liveCaps.Perm ((k,v)::x.liveCaps) := by
  let z := putC x (k,v)
  have size : z.cs.size = x.cs.size := Array.size_setIfInBounds ..
  have same : z.cap k = some v := by
    change (if k < x.floor then none else (x.cs.setIfInBounds k (some v)).getD k none) = _
    rw [ite_eq_right (Nat.not_lt_of_ge ge),Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds,ite_eq_left rfl]
    obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp blank
    rw [ite_eq_left lt]; rfl
  have undo : z.cs.setIfInBounds k none = x.cs := by
    apply Array.ext (by rw [Array.size_setIfInBounds,size])
    intro j l r
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem l,← Array.getElem?_eq_getElem r,
      Array.getElem?_setIfInBounds,size]
    by_cases eq : k = j
    · subst j; rw [ite_eq_left rfl,ite_eq_left r,blank]
    rw [ite_eq_right eq]
    change (x.cs.setIfInBounds k (some v))[j]? = _
    rw [Array.getElem?_setIfInBounds,ite_eq_right eq]
  have perm : z.liveCaps.Perm ((k,v)::x.liveCaps) := by
    have run : ∃ w, z.take k = some (v,w) := by rw [Ctx.take,same]; exact ⟨_,rfl⟩
    obtain ⟨w,take⟩ := run
    have eq := (Ctx.take_inv take).2.1.trans undo
    have h := Ctx.take_liveCaps take
    have rwc : w.liveCaps = x.liveCaps := by
      unfold Ctx.liveCaps Ctx.cap
      rw [eq,(Ctx.take_inv take).2.2.2.1]; rfl
    rw [rwc] at h; exact h
  refine ⟨⟨size.symm ▸ wf.floor,?_,?_,wf.closed⟩,perm⟩
  · change x.live + 1 = z.liveCaps.length
    rw [wf.count,perm.length_eq]; rfl
  intro r
  change x.top = some r ↔ x.floor ≤ r ∧ ∃ d sv, z.cap r = some (.stackTop d sv)
  rw [wf.top]
  by_cases eq : r = k
  · subst r
    rw [same]
    constructor
    · rintro ⟨_,_,_,hit⟩
      rw [Ctx.cap,ite_eq_right (Nat.not_lt_of_ge ge),Array.getD_eq_getD_getElem?,blank] at hit
      cases hit
    rintro ⟨_,_,_,hit⟩; cases hit; cases ord
  have other : z.cap r = x.cap r := by
    unfold Ctx.cap
    dsimp only [z,putC]
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right (Ne.symm eq),
      Array.getD_eq_getD_getElem?]; rfl
  rw [other]

private theorem installC {cs : CapPorts} (wf : CtxWf x) (sp : Blank x.cs cs)
    (low : ∀ k ∈ cs.map Prod.fst, x.floor ≤ k) (ord : Ordinary (cs.map Prod.snd)) :
    let y := cs.foldl putC x
    CtxWf y ∧ y.names = x.names ∧ y.joins = x.joins ∧ y.loop = x.loop ∧
    y.vs = x.vs ∧ y.liveCaps.Perm (cs ++ x.liveCaps) := by
  induction cs generalizing x with
  | nil => exact ⟨wf,rfl,rfl,rfl,rfl,.refl _⟩
  | cons a cs ih =>
    obtain ⟨k,v⟩ := a
    obtain ⟨w,perm⟩ := pushC (v := v) wf (sp.2 k (.head _)) (low k (.head _)) (ord _ (.head _))
    obtain ⟨out,ns,js,lp,vs,pr⟩ := ih w sp.tail (fun _ m => low _ (.tail _ m))
      (fun _ m => ord _ (.tail _ m))
    exact ⟨out,ns,js,lp,vs,pr.trans ((List.Perm.append_left cs perm).trans
      (List.perm_middle))⟩


structure Layout (x y : Ctx) (b : Arm) : Prop where
  names : extend x.names b.q = some y.names
  joins : y.joins = x.joins
  loop : y.loop = x.loop
  old : ∀ k v, x.val k = some v → y.val k = some v
  vals : ∀ k v, y.val k = some v → (k,v) ∈ b.vs ∨ x.val k = some v
  blank : ∀ k ∈ b.vs.map Prod.fst, x.val k = none
  nd : (b.vs.map Prod.fst).Nodup
  caps : (y.liveCaps.map Prod.snd).Perm (b.cs.map Prod.snd ++ x.liveCaps.map Prod.snd)
  wf : CtxWf y

theorem natMem {xs : List Nat} {n : Nat} : xs.contains n = true ↔ n ∈ xs := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  exact List.contains_iff_mem

theorem scope {Γ Δ : NomScope} {q} (run : extend Γ q = some Δ) :
    Opening.Fresh Γ q ∧ Opening.Wider Γ Δ ∧ Opening.Binds Δ q ∧ ScopeIncl Γ Δ := by
  obtain ⟨_,ng,r⟩ := option_bind_some run
  obtain ⟨_,pg,r⟩ := option_bind_some r
  cases r
  have inc : ScopeIncl Γ {Γ with noms := q.toNomSet.zipWith List.append Γ.noms, pos := q.pos ++ Γ.pos} := by
    refine ⟨?_,fun h => natMem.mpr (List.mem_append.mpr (.inr (natMem.mp h))),id⟩
    intro s n h
    cases s <;> exact natMem.mpr (List.mem_append.mpr (.inr (natMem.mp h)))
  refine ⟨⟨?_,?_⟩,⟨inc.noms,fun h => inc.pos h,rfl⟩,⟨?_,fun _ m =>
    natMem.mpr (List.mem_append.mpr (.inl m))⟩,inc⟩
  · intro s
    have mem : s ∈ NomSort.all := by
      unfold NomSort.all
      cases s <;> decide
    obtain ⟨un,all⟩ := Bool.and_eq_true_iff.mp (allOk (passed ng) s mem)
    refine ⟨Opening.nodup un,?_⟩
    intro k old m
    have neg := allOk all k m
    rw [NomScope.freshNom,old] at neg; cases neg
  · obtain ⟨un,all⟩ := Bool.and_eq_true_iff.mp (passed pg)
    refine ⟨Opening.nodup un,?_⟩
    intro k old m
    have neg : (!Γ.pos.contains k) = true := allOk all k m
    rw [old] at neg; cases neg
  intro s n mem
  cases s <;> exact natMem.mpr (List.mem_append.mpr (.inl mem))


structure PlaceAt (x y : Ctx) (b : Arm) (Δ : NomScope) : Prop where
  names : extend x.names b.q = some Δ
  nd : (b.vs.map Prod.fst).Nodup
  put : (∀ kv ∈ b.vs, kv.2.closedIn Δ = true) → Ordinary (b.cs.map Prod.snd) →
    y.names = Δ ∧ Layout x y b

theorem placed {w : Ctx} (sp : Space w b) (low : ∀ k ∈ b.cs.map Prod.fst, w.floor ≤ k)
    (wf : CtxWf w) (ns : extend x.names b.q = some w.names)
    (js : w.joins = x.joins) (lp : w.loop = x.loop)
    (vs : ∀ k, w.val k = x.val k) (cs : w.liveCaps = x.liveCaps) :
    PlaceAt x (b.cs.foldl putC (b.vs.foldl putV w)) b w.names := by
  refine ⟨ns,sp.1.1,?_⟩
  intro vc ord
  obtain ⟨wv,nv,jv,lv,caps,fl,old,new⟩ := installV wf sp.1 vc
  obtain ⟨wc,nc,jc,lc,vals,pr⟩ := installC (cs := b.cs) wv (by rw [caps]; exact sp.2)
    (by rw [fl]; exact low) ord
  have name := nc.trans nv
  refine ⟨name,by rw [name]; exact ns,jc.trans (jv.trans js),lc.trans (lv.trans lp),
    ?_,?_,?_,sp.1.1,?_,wc⟩
  · intro k v h; rw [Ctx.val,vals]; exact old _ _ ((vs k).trans h)
  · intro k v h
    rw [Ctx.val,vals] at h
    exact (new _ _ h).imp_right (fun a => (vs _).symm.trans a)
  · intro k m
    rw [← vs,Ctx.val,Array.getD_eq_getD_getElem?,sp.1.2 k m]; rfl
  have lcaps : (b.vs.foldl putV w).liveCaps = w.liveCaps := by
    unfold Ctx.liveCaps Ctx.cap; rw [caps,fl]
  rw [lcaps,cs] at pr
  have per := perms pr
  rw [List.map_append] at per; exact per

theorem plain {w} (sel : Selected env f ft x b w y e)
    (wf : CtxWf x) (no : b.move = []) : ∃ Δ, PlaceAt x y b Δ := by
  have eq := sel.scope
  have act := sel.edge
  obtain ⟨Δ,ns,act⟩ := option_bind_some act
  rw [no] at act
  cases act
  let z := {w with names := Δ, stackPos := b.stackPos ++ w.stackPos, undo := []}
  have ww := sel.arrays.wf eq wf
  rw [eq] at ns
  have inc := (scope ns).2.2.2
  have wz : CtxWf z := by
    refine ⟨ww.floor,ww.count,ww.top,?_⟩
    intro l h m
    have cl := ww.closed l h m
    rw [eq] at cl
    exact ⟨inc.pos cl.1,inc.pos cl.2⟩
  exact ⟨Δ,placed (w := z) sel.space
    (fun k m => (congrArg Scope.floor eq).symm ▸ Nat.le_trans wf.floor (sel.lower k m))
    wz ns (show w.joins = x.joins from congrArg Scope.joins eq)
    (show w.loop = x.loop from congrArg Scope.loop eq) sel.arrays.vals
    (sel.arrays.liveCaps (congrArg Scope.floor eq))⟩

structure Pick (env : Env) (f : Func) (ft : FuncTypes) (es : List Expr)
    (x : Ctx) (n : Nat) (b : Arm) (y : Ctx) (e : Expr) (Δ : NomScope) : Prop where
  hit : listGet es n = some e
  trace : CheckedExpr env f ft y e
  check : ∃ z, verifyExpr env f y e = some z
  pos : PlaceAt x y b Δ

structure Branch (p : Prog) (types : ProgTypes) (s : ConcState) (c : SchedChoice) (t : ThreadState)
    (env : Env) (g : ConcGhost) (a : ThreadGhost) (ft : FuncTypes) (cond : NarrowCond)
    (es : List Expr) (x : Ctx) (ls : List Arm) : Prop extends Active p types s c t env g a ft where
  expr : t.expr = .branch cond es
  run : narrow env a.ctx es.length cond = some (x,ls)

theorem Branch.pick (h : Branch p types s c t env g a ft cond es x ls)
    (wf : CtxWf x) (hit : listGet ls n = some b) (no : b.move = []) :
    ∃ y e Δ, Pick env a.func ft es x n b y e Δ := by
  have tr := h.trace
  rw [h.expr] at tr
  obtain ⟨_,_,_,get,sel⟩ := selected tr h.run hit
  obtain ⟨Δ,pl⟩ := plain sel wf no
  exact ⟨_,_,Δ,get,sel.trace,sel.check,pl⟩

theorem context (h : Active p types s c t env g a ft) :
    Context p types env ft g s t a.toActivation a.threadWorld :=
  ⟨h.valid,h.idx,Entry.schema h,h.act,h.trace.agrees,h.thread.views,h.wf.collected,h.ty⟩


variable {Δ : NomScope} {h : ViewHeap} {w fw : WorldPerm} {vs : ValPorts}

structure Writes (p : Prog) (g : ConcGhost) (h : ViewHeap) (i : Inst) (t u : ThreadState)
    (vs : ValPorts) : Prop where
  same : Same t u
  cur : u.curView = t.curView
  acq : u.acqView = t.acqView
  rel : u.relView = t.relView
  outside : ∀ k, k ∉ vs.map Prod.fst → u.regs.find? k = t.regs.find? k ∧ u.effView k = t.effView k
  holds : ∀ r v, (r,v) ∈ vs → Port.Holds p g h i u r v

theorem Writes.nil : Writes p g h i t t [] :=
  ⟨.refl _,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ m => nomatch m⟩

theorem Writes.set {d v z} (ok : GoodVal p g h i t.curView t.curView v z) :
    Writes p g h i t (t.set d z) [(d,v)] := by
  refine ⟨by constructor <;> rfl,rfl,rfl,rfl,?_,?_⟩
  · intro k m
    have ne : k ≠ d := fun e => m (List.mem_cons.mpr (.inl e))
    refine ⟨SortedMap.find?_insert_ne _ _ ne,?_⟩
    dsimp only [ThreadState.effView,ThreadState.set,RegDep.get,RegDep.erase]
    rw [SortedMap.find?_erase_ne _ ne]
  intro k ty m; cases List.mem_singleton.mp m
  exact ⟨_,SortedMap.find?_insert_same ..,ok.1,ok.2.mono (View.refl _) (View.left _ _)⟩

theorem Writes.attach {d v z view} {bound : View.le view t.acqView}
    (ok : GoodVal p g h i t.curView (t.curView.join view) v z) :
    Writes p g h i t (attach t d z view bound) [(d,v)] := by
  refine ⟨by constructor <;> rfl,rfl,rfl,rfl,?_,?_⟩
  · intro k m
    have ne : k ≠ d := fun e => m (List.mem_cons.mpr (.inl e))
    exact ⟨SortedMap.find?_insert_ne _ _ ne,congrArg t.curView.join (depOther t.deps ne view bound)⟩
  intro k ty m; cases List.mem_singleton.mp m
  refine ⟨_,SortedMap.find?_insert_same ..,ok.1,?_⟩
  dsimp only [SoundnessMemPack.attach,ThreadState.effView]
  rw [RegDep.get_set]; exact ok.2

theorem splitNodup {xs ys : List Nat} (nd : (xs ++ ys).Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := by
  induction xs with
  | nil => exact ⟨.nil,nd,fun _ m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨notIn,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,disj⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨fun m => notIn (List.mem_append_left _ m),l⟩,r,?_⟩
    intro a m b n eq
    subst b
    cases m with
    | head => exact notIn (List.mem_append_right _ n)
    | tail _ m => exact disj _ m _ n rfl

theorem Writes.append {z ws} (l : Writes p g h i t u vs) (r : Writes p g h i u z ws)
    (nd : ((vs ++ ws).map Prod.fst).Nodup) : Writes p g h i t z (vs ++ ws) := by
  rw [List.map_append] at nd
  refine ⟨l.same.trans r.same,r.cur.trans l.cur,r.acq.trans l.acq,r.rel.trans l.rel,?_,?_⟩
  · intro k m
    rw [List.map_append] at m
    obtain ⟨a,b⟩ := r.outside k (fun h => m (List.mem_append_right _ h))
    obtain ⟨d,e⟩ := l.outside k (fun h => m (List.mem_append_left _ h))
    exact ⟨a.trans d,b.trans e⟩
  intro k v m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨w,get,ok⟩ := l.holds _ _ m
    have ne : k ∉ ws.map Prod.fst := fun a => (splitNodup nd).2.2 k (Entry.inFst m) k a rfl
    obtain ⟨a,b⟩ := r.outside _ ne
    refine ⟨w,a.trans get,?_⟩
    rw [r.cur,b]; exact ok
  exact r.holds _ _ m

open SoundnessControl.Transfer (Caps memCaps handles ChildAt)
structure Base (p : Prog) (types : ProgTypes) (env : Env) (ft : FuncTypes) (s : ConcState)
    (g : ConcGhost) (a : ThreadGhost) (t : ThreadState) (x : Ctx) (i : Inst) (w : WorldPerm) : Prop where
  func : p.lookupFunc? t.funcId = some a.func
  wf : CtxWf x
  vc : ∀ r v, x.val r = some v → v.closedIn x.names = true
  cc : ∀ k c, x.cap k = some c → c.closedIn x.names = true
  regs : ∀ r v, x.val r = some v → Port.Holds p g s.heap i t r v
  caps : Caps p g s.heap t.tid t.frameId t.curView i (x.liveCaps.map Prod.snd) w (some (ChildAt env s g))
  stack : StackMatches i x t.hwStack
  ty : types.get t.funcId = some ft
  ctrl : ControlMatches env a.func ft x i t.joins t.joinLoops t.loopTarget
  ret : StackRetWf p t.tid (RetSpec.ofFunc a.func i) a.rootRet a.saved

theorem start (act : Active p types s c t env g a ft) :
    Base p types env ft s g a t a.ctx a.inst a.frameWorld :=
  ⟨act.act.func,act.act.context,act.act.valsClosed,act.act.capsClosed,act.act.regsSat,
    SoundnessControl.Transfer.activeCaps act,act.act.stack,act.ty,act.ctrl,act.ret⟩

structure After (p : Prog) (types : ProgTypes) (env : Env) (ft : FuncTypes) (s : ConcState)
    (g : ConcGhost) (a : ThreadGhost) (u : ThreadState) (y : Ctx) (j : Inst) (fw : WorldPerm) : Prop where
  act : SoundnessEffect.Active p types s.heap g.log g.pools g.atoms u ⟨a.func,y,j,fw⟩
  ctrl : ControlMatches env a.func ft y j u.joins u.joinLoops u.loopTarget
  ret : StackRetWf p u.tid (RetSpec.ofFunc a.func j) a.rootRet a.saved
  hm : HandleMatches env s g.threads ⟨a.func,y,j,fw⟩

theorem assemble {extra} (base : Base p types env ft s g a t x i w)
    (idx : index p = some env) (pick : Pick env a.func ft es x n b y e Δ)
    (st : InstStable x.names i j) (wr : Writes p g s.heap j t u b.vs)
    (vc : ∀ kv ∈ b.vs, kv.2.closedIn Δ = true)
    (cc : ∀ v ∈ b.cs.map Prod.snd, v.closedIn Δ = true)
    (ord : Ordinary (b.cs.map Prod.snd))
    (caps : Caps p g s.heap t.tid t.frameId t.curView j (b.cs.map Prod.snd) extra (some (ChildAt env s g)))
    (join : PCM.op extra w = some fw) : After p types env ft s g a u y j fw := by
  obtain ⟨ns,lay⟩ := pick.pos.put vc ord
  subst Δ
  obtain ⟨_,inc,_,wide⟩ := scope lay.names
  have step : ScopeStep x i y j := ⟨lay.old,wide,st.keeps⟩
  have ctrl := base.ctrl.step step lay.joins lay.loop
  have closed : ∀ c ∈ x.liveCaps.map Prod.snd, c.closedIn x.names = true := by
    intro c m; obtain ⟨_,get⟩ := memCaps.mp m; exact base.cc _ _ get
  have all := (Output.appendCaps caps (base.caps.stable st closed) join).perm lay.caps.symm
  refine ⟨?_,?_,?_,(handles idx).mpr all.handles⟩
  · unfold SoundnessEffect.Active
    rw [wr.same.id,wr.same.frame,wr.same.fid,wr.cur,wr.same.stack]
    refine ⟨base.func,⟨ft,base.ty,pick.trace.agrees⟩,lay.wf,?_,?_,ctrl.realizes,?_,all.resources,
      fun _ _ hit => all.linked _ (memCaps.mpr ⟨_,hit⟩),Output.stackKeep lay.caps ord st.keeps base.cc base.stack⟩
    · intro k v hit
      rcases lay.vals k v hit with m|old
      · exact vc _ m
      exact inc.val (base.vc _ _ old)
    · intro k v hit
      rcases List.mem_append.mp (lay.caps.subset (memCaps.mpr ⟨_,hit⟩)) with m|old
      · exact cc _ m
      exact inc.cap (closed _ old)
    intro k v hit
    rcases lay.vals k v hit with m|old
    · rw [← wr.cur]; exact wr.holds k v m
    obtain ⟨v',get,sat,vis⟩ := base.regs _ _ old
    have ne : k ∉ b.vs.map Prod.fst := fun m => by cases (lay.blank k m).symm.trans old
    obtain ⟨eq,eff⟩ := wr.outside _ ne
    refine ⟨_,eq.trans get,?_⟩
    rw [eff]; exact st.value (base.vc _ _ old) sat vis
  · rw [wr.same.joins,wr.same.loops,wr.same.loop]; exact ctrl
  rw [wr.same.id]; exact base.ret.mono base.ctrl step base.ctrl.realizes


def Witness (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (env : Env) (g : ConcGhost) (c : SchedChoice) :=
  ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev

variable {ev : ConcAction}

inductive LocalAction (s : ConcState) (g : ConcGhost) (c : SchedChoice) : ConcAction → Prop where
  | branch {n : Nat} : LocalAction s g c (.branch n)
  | load {l o n : Nat} : AccessDelta s g c ⟨c.tid,.ordLoad l o n⟩ → LocalAction s g c (.ordLoad l o n)

/-- A discriminant read and a fresh allocation both preserve all previously
tracked permissions and handles. The allocation may extend the two worlds. -/
private def NonFeature : Key → Prop
  | .feat _ => False
  | _ => True

private theorem memoryStep {s' : ConcState} {g' : ConcGhost} {d : ThreadGhost}
    (act : Active p types s c t env g a ft) (ok : ConcGhost.Valid p types s' env g')
    (status : s'.status = s.status) (done : u.completed = none)
    (st : s'.threads = s.threads.insert c.tid u) (gt : g'.threads.find? c.tid = some d)
    (others : ∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k)
    (pools : g'.pools = g.pools)
    (keep : ∀ k, NonFeature k → ¬ ReleaseFrame.Hits s.heap.raw.nextLoc k →
      d.threadWorld.lookup k = a.threadWorld.lookup k)
    (global : ∀ k, NonFeature k → ¬ ReleaseFrame.Hits s.heap.raw.nextLoc k →
      g'.globalWorld.lookup k = g.globalWorld.lookup k)
    (ns : ∀ k, ev ≠ .spawn k) (nj : ∀ k, ev ≠ .join k)
    (access : AccessDelta s g c ⟨c.tid,ev⟩) (heap : HeapDelta p.wordWidth s g c s' g' ⟨c.tid,ev⟩) :
    GhostStep p types s env g c s' g' ⟨c.tid,ev⟩ := by
  have handles (m) := keep (.threadHandle m) trivial (by intro hit; cases hit)
  refine ⟨fun h => act.wf.status (status.symm.trans h),fun _ => ok,rfl,
    fun k ne _ _ => ⟨others k ne,.inl (by rw [st,SortedMap.find?_insert_ne _ _ ne])⟩,
    fun h => (global (.effect .exit 0) trivial (by intro hit; cases hit)).trans h,?_,?_,access,heap⟩
  · refine ⟨fun k e => (ns k e).elim,fun k e => (nj k e).elim,?_,?_⟩
    · intro m b _ _ get held _
      cases act.ghost.symm.trans get
      exact ⟨u,d,by rw [st,SortedMap.find?_insert_same],gt,done,(handles m).trans held⟩
    intro _ m b get ne
    cases gt.symm.trans get
    exact ⟨a,act.ghost,fun e => ne ((handles m).trans e)⟩
  refine ⟨?_,fun pid h ne => (ne ((global (.poolDead pid) trivial (by intro hit; cases hit)).trans h)).elim,
    ?_,?_,?_,?_,?_,?_,fun k _ _ e => (nj k e).elim⟩
  · intro l b lt h
    exact (global (.slot l b) trivial (by intro hit; cases hit; exact Nat.lt_irrefl _ lt)).trans h
  · intro k tr old
    rw [global k (by cases k <;> first | trivial | cases tr) (by intro hit; cases hit <;> first | exact tr | exact Nat.lt_irrefl _ tr)]
    exact old
  · intro tid tg k _ get atom
    by_cases eq : tid = c.tid
    · subst tid
      cases gt.symm.trans get
      have miss : ¬ ReleaseFrame.Hits s.heap.raw.nextLoc k := by
        intro hit
        cases hit <;> try contradiction
        generalize d.threadWorld.lookup _ = v at atom
        cases v <;> try contradiction
        exact Nat.lt_irrefl _ atom
      rw [keep k (by cases k <;> first | trivial | (generalize d.threadWorld.lookup _ = v at atom; cases v <;> cases atom)) miss] at atom
      exact .inl ⟨a,act.ghost,atom⟩
    exact .inl ⟨tg,(others tid eq).symm.trans get,atom⟩
  · intro pid pe w _ _ get mem atom
    exact .inl ⟨pe,w,by rw [← pools]; exact get,mem,atom⟩
  · intro b k get tr held _
    cases act.ghost.symm.trans get
    have eq := keep k (by cases k <;> first | trivial | cases tr) (by intro hit; cases hit <;> first | exact tr | exact Nat.lt_irrefl _ tr)
    exact .inl ⟨d,gt,fun e => held (eq.symm.trans e)⟩
  all_goals
    intro pid pe w k get live mem _ ne _
    exact .inl ⟨pe,by rw [pools]; exact get,live,w,mem,ne⟩

private theorem localStep {d : ThreadGhost} {tw gw : WorldPerm}
    (act : Active p types s c t env g a ft) (action : LocalAction s g c ev)
    (done : u.completed = none) (same : d.threadWorld = a.threadWorld)
    (ok : ConcGhost.Valid p types (SoundnessControl.install s c.tid u) env
      (SoundnessControl.Frame.revise g c.tid d tw gw)) :
    GhostStep p types s env g c (SoundnessControl.install s c.tid u)
      (SoundnessControl.Frame.revise g c.tid d tw gw) ⟨c.tid,ev⟩ := by
  let g' := SoundnessControl.Frame.revise g c.tid d tw gw
  have gt : g'.threads.find? c.tid = some d := SoundnessControl.Frame.revise_same act.ghost
  have others : ∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k :=
    fun _ ne => SoundnessControl.Frame.revise_ne ne
  have global : g'.globalWorld = g.globalWorld := by
    obtain ⟨rest,sum,hole⟩ := SoundnessControl.Frame.thread_hole g.threads.sorted
      ((SortedMap.find?_eq_some_iff_mem ..).mp act.ghost) act.valid.separated.threads
    have eq := hole d
    rw [same,sum] at eq
    have threads : tw = g.threadWorld := Option.some.inj (ok.separated.threads.symm.trans eq)
    have total : PCM.op tw g.poolWorld = some g'.globalWorld := ok.separated.total
    rw [threads] at total
    exact Option.some.inj (total.symm.trans act.valid.separated.total)
  have ord := (context act).heap.consistent.ordered
  cases action with
  | branch =>
    have ins : g'.threads = g.threads.insert c.tid d := by
      apply SortedMap.ext
      intro k
      by_cases eq : k = c.tid
      · subst k; rw [gt,SortedMap.find?_insert_same]
      rw [others k eq,SortedMap.find?_insert_ne _ _ eq]
    refine GhostStep.ofSameWorld ok act.choice.1 act.ghost rfl
      (fun _ e => nomatch e) (fun _ e => nomatch e) (fun _ _ _ e => nomatch e)
      (fun _ _ _ _ e => nomatch e) (fun _ _ e => nomatch e) ?_ ?_ (fun _ _ _ _ _ e => nomatch e)
      rfl ins same
      (fun _ _ => done) rfl global (packLogExt_refl _) rfl rfl (Nat.le_refl _) ord
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
  | load access =>
    refine memoryStep act ok rfl done rfl gt others rfl ?_ ?_
      (fun _ e => nomatch e) (fun _ e => nomatch e) access
      ⟨Nat.le_refl _,Nat.le_refl _,packLogExt_refl _,ord,.inl ⟨rfl,rfl⟩⟩
    all_goals intros; first | rw [same] | rw [global]


theorem transition {s' : ConcState} (expr : t.expr = .branch cond es)
    (test : Conc.narrow p ft c s t cond = some (n,s',u,ev)) (hit : listGet es n = some e) :
    Conc.transition p ft mmio ext limit s t c = some (s',{u with expr := e},ev) := by
  rw [Conc.transition,expr]; dsimp only; rw [test,Option.bind_eq_bind,Option.bind_some]; dsimp only; rw [hit]; rfl

theorem commit (act : Active p types s c t env g a ft) (expr : t.expr = .branch cond es)
    (test : Conc.narrow p ft c s t cond = some (n,s,u,ev)) (action : LocalAction s g c ev)
    (pick : Pick env a.func ft es x n b y e Δ)
    (same : Same t u) (cur : u.curView = t.curView) (acq : u.acqView = t.acqView)
    (rel : u.relView = t.relView)
    (post : After p types env ft s g a u y i a.frameWorld) :
    Witness p types mmio ext limit s env g c := by
  let d := {a with ctx := y,inst := i}
  let v := {u with expr := e}
  have close : v.completed = none := same.done.trans act.live
  have live : v.joined = false := same.joined.trans act.unjoined
  have next : t.nextFrameId ≤ v.nextFrameId := Nat.le_of_eq same.nextFrame.symm
  have vw := act.thread.views
  have ty : types.get v.funcId = some ft := same.fid.symm ▸ act.ty
  suffices ∃ tw gw, Frame.Same t.tid v.nextFrameId g.globalWorld gw ∧
      ConcGhost.Valid p types (SoundnessControl.install s c.tid v) env
        (SoundnessControl.Frame.revise g c.tid d tw gw) by
    obtain ⟨_,_,_,ok⟩ := this
    exact ⟨_,_,_,act.run (transition expr test pick.hit),localStep (d := d) act action close rfl ok⟩
  refine SoundnessControl.Frame.commitValid act (show d.rootRet = a.rootRet from rfl) live same.id next cur
    ⟨fun _ _ => rfl,fun _ op => ⟨_,op⟩⟩ ?_ ?_ ?_ (fun _ => ⟨post.hm,act.saved⟩)
  · change u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView
    rw [rel,cur,acq]; exact ⟨vw.release,vw.current,vw.acquire⟩
  · dsimp only [v]; rw [same.used,same.stack,same.calls]; exact act.thread.used
  unfold ThreadBodyWf
  rw [close]
  refine ⟨live,post.act,⟨ft,ty,pick.trace,pick.check⟩,?_,?_,post.ret,act.prod⟩
  · intro ft' get; cases ty.symm.trans get; exact post.ctrl
  rw [show v.callStack = t.callStack from same.calls]
  exact Frame.reroute act.frames same.id cur (show t.acqView.le u.acqView by rw [acq]; exact View.refl _)

theorem finish (h : Branch p types s c t env g a ft cond es x ls)
    (base : Base p types env ft s g a t x i a.frameWorld)
    (test : Conc.narrow p ft c s t cond = some (n,s,u,ev)) (action : LocalAction s g c ev)
    (pick : Pick env a.func ft es x n b y e Δ)
    (st : InstStable x.names i j) (wr : Writes p g s.heap j t u b.vs)
    (vc : ∀ kv ∈ b.vs, kv.2.closedIn Δ = true)
    (no : b.cs = []) : Witness p types mmio ext limit s env g c := by
  refine commit h.toActive h.expr test action pick wr.same wr.cur wr.acq wr.rel
    (assemble base h.idx pick st wr vc ?_ ?_ ?_ (PCM.op_unit_left _))
  · rw [no]; exact fun _ m => nomatch m
  · rw [no]; exact fun _ m => nomatch m
  rw [no]; exact ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩

theorem empty (h : Branch p types s c t env g a ft cond es a.ctx ls)
    (test : Conc.narrow p ft c s t cond = some (n,s,t,.branch n)) (hit : listGet ls n = some {}) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨_,_,_,pick⟩ := h.pick h.act.context hit rfl
  exact finish h (start h.toActive) test .branch pick (.refl ..) .nil (fun _ m => nomatch m) rfl

theorem binarySound {ok : Bool}
    (h : Branch p types s c t env g a ft cond es a.ctx [{vs},{}])
    (test : Conc.narrow p ft c s t cond =
      some (if ok then (0,s,u,.branch 0) else (1,s,t,.branch 1)))
    (yes : ok = true → (vs.map Prod.fst).Nodup →
      Writes p g s.heap a.inst t u vs ∧ ∀ kv ∈ vs, kv.2.closedIn a.ctx.names = true) :
    Witness p types mmio ext limit s env g c := by
  cases ok with
  | false => exact empty (n := 1) h test rfl
  | true =>
    obtain ⟨_,_,_,pick⟩ := h.pick (n := 0) (b := {vs}) h.act.context rfl rfl
    obtain ⟨wr,vc⟩ := yes rfl pick.pos.nd
    have inc := (scope pick.pos.names).2.1
    exact finish h (start h.toActive) (n := 0) (u := u) (ev := .branch 0) test .branch pick
      (.refl ..) wr (fun _ m => inc.val (vc _ m)) rfl


variable {r d m k : Nat}

theorem readNat {v} (get : t.regs.find? r = some (.word v)) :
    t.nat r = some v.toNat := by rw [ThreadState.nat,ThreadState.word,get]; rfl


theorem singleton {α : Type} {v : α} {P : α → Prop} (h : P v) :
    ∀ a ∈ [v], P a := fun _ m => (List.mem_singleton.mp m).symm ▸ h

theorem brSwitch (h : Branch p types s c t env g a ft (.brSwitch r m) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i rep; cases rep <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  cases z <;> try contradiction
  rename_i w
  refine empty (n := min w.toNat m) h ?_ ?_
  · rw [Conc.narrow,readNat get]; rfl
  rw [listGet_eq,List.getElem?_replicate, Nat.beq_eq.mp (passed gd),
    ite_eq_left (Nat.lt_succ_of_le (Nat.min_le_right ..))]

theorem brNz (h : Branch p types s c t env g a ft (.brNz r d) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  have ty := h.trace.agrees.values _ _ val
  cases v <;> try contradiction
  case bits =>
    rename_i rep
    cases rep <;> try contradiction
    rename_i width
    obtain ⟨_,gd,run⟩ := option_bind_some run
    have allowed := passed gd
    cases run
    cases z <;> try contradiction
    rename_i w
    refine binarySound (ok := w.toNat != 0) (u := attach t d (.word w) (t.deps.get r)
      (t.deps.get_le r)) h ?_ ?_
    · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ty,
        Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [moveOne d get]; rfl
    intro nz _
    have bound : 2 ^ width.bitWidth ≤ p.wordWidth.maxAddr := by
      rw [← show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound h.idx).prog]
      change env.wordWidth.admitsInt width = true at allowed
      cases eq : env.wordWidth <;> rw [eq] at allowed <;> cases width <;> first | decide | cases allowed
    exact ⟨Writes.attach ⟨⟨(show w.toNat ≠ 0 from fun eq => by rw [eq] at nz; cases nz),
      Nat.lt_of_lt_of_le sat bound⟩,trivial⟩,singleton rfl⟩
  case len =>
    cases run
    cases z <;> try contradiction
    rename_i w
    refine binarySound (ok := w.toNat != 0) (u := t.set d .zeroSlot) h ?_ ?_
    · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ty]; rfl
    intro nz _
    obtain ⟨b,first,last,pos,_⟩ := sat
    have ne : w.toNat ≠ 0 := fun eq => by rw [eq] at nz; cases nz
    exact ⟨Writes.set ⟨⟨b,_,first,last,Nat.lt_add_of_pos_right (Nat.mul_pos pos (Nat.pos_of_ne_zero ne))⟩,
      trivial⟩,singleton (by have cl := h.act.valsClosed _ _ val; exact cl)⟩


theorem brLt (h : Branch p types s c t env g a ft (.brLt r n d) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨count,read,len⟩ := readLength (context h.toActive) val
  have reg : a.ctx.val r = some env.word := of_decide_eq_true (passed gd)
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ reg
  cases z <;> try contradiction
  rename_i w
  refine binarySound (ok := decide (w.toNat < count)) (u := attach t d (.word w) (t.deps.get r)
    (t.deps.get_le r)) h ?_ ?_
  · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,read,Option.bind_eq_bind,
      Option.bind_some,moveOne d get]; rfl
  intro cmp _
  have cl := h.act.valsClosed _ _ val
  exact ⟨Writes.attach ⟨⟨count,len.range,of_decide_eq_true cmp⟩,trivial⟩,singleton cl⟩

theorem brLe (h : Branch p types s c t env g a ft (.brLe r n d) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨count,read,len⟩ := readLength (context h.toActive) val
  have reg : a.ctx.val r = some env.word := of_decide_eq_true (passed gd)
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ reg
  cases z <;> try contradiction
  rename_i w
  refine binarySound (ok := decide (w.toNat ≤ count)) (u := attach t d (.word w) (t.deps.get r)
    (t.deps.get_le r)) h ?_ ?_
  · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,read,Option.bind_eq_bind,
      Option.bind_some,moveOne d get]; rfl
  intro cmp _
  have cl := h.act.valsClosed _ _ val
  exact ⟨Writes.attach ⟨⟨count,len.range,of_decide_eq_true cmp⟩,trivial⟩,singleton cl⟩

theorem brAdj {j} (h : Branch p types s c t env g a ft (.brAdj r n j d) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i ty own lo hi
  cases own <;> try contradiction
  obtain ⟨v,val',run⟩ := option_bind_some run
  cases v <;> try contradiction
  rename_i ty' own' lo' hi'
  cases own' <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
  have vn : a.ctx.val n = some (.len 1 lo hi) := of_decide_eq_true len
  obtain ⟨count,read,⟨base,first,last,_⟩⟩ := readLength (context h.toActive) vn
  rw [Nat.one_mul] at last
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  obtain ⟨z',get',sat',vis'⟩ := h.act.regsSat _ _ val'
  cases z <;> try contradiction
  rename_i l o
  cases z' <;> try contradiction
  rename_i l' o'
  refine binarySound (ok := l == l' && o+count == o') (u := t.set d .zeroSlot) h ?_ ?_
  · rw [Conc.narrow,ThreadState.ptr,get]
    dsimp only [Bind.bind,Option.bind]
    rw [ThreadState.ptr,get']
    dsimp only [Bind.bind,Option.bind]
    rw [read]; rfl
  intro yes _
  obtain ⟨_,_,_,_,_,_,start,_⟩ := sat
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := sat'
  cases Option.some.inj (first.symm.trans start)
  rw [Nat.beq_eq.mp (Bool.and_eq_true_iff.mp yes).2] at last
  have lc := (Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ vn)).2
  have rc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ val')).2).1
  exact ⟨Writes.set ⟨⟨_,last,stop⟩,trivial⟩,singleton (Bool.and_eq_true_iff.mpr ⟨lc,rc⟩)⟩

theorem addressOf {l o b} (get : t.regs.find? r = some (.ptr l o))
    (block : h.raw.getBlock l = some b) (le : o ≤ b.size) :
    Conc.address h.raw t r = some (b.baseAddr + o) := by
  have ptr : t.ptr r = some (l,o) := by rw [ThreadState.ptr,get]; rfl
  rw [Conc.address,ptr,Option.bind_eq_bind,Option.bind_some]; dsimp only
  rw [block,Option.bind_eq_bind,Option.bind_some]
  unfold guard; rw [ite_eq_left le]; rfl

theorem brAligned (h : Branch p types s c t env g a ft (.brAligned r m d) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i ty own lo hi
  cases own <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  have pos : 0 < m := Nat.pos_of_ne_zero (fun eq => by
    have ne := (Bool.and_eq_true_iff.mp (passed gd)).1; rw [eq] at ne; cases ne)
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  cases z <;> try contradiction
  rename_i l o
  obtain ⟨b,_,_,_,block,cell,first,_,le,bd,_⟩ := sat
  refine binarySound (ok := (b.baseAddr+o) % m == 0) (u := t.set d .zeroSlot) h ?_ ?_
  · rw [Conc.narrow,addressOf (h := s.heap) get block (Nat.le_trans le bd)]; rfl
  intro yes _
  have cl := Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ val)
  have loc := (blockInfo (context h.toActive).heap.heap.geometry block).1
  change a.inst.evalNom .cell _ = some b.loc at cell
  rw [loc] at cell
  exact ⟨Writes.set ⟨⟨l,o,cell,first,b,block,pos,Nat.beq_eq.mp yes⟩,trivial⟩,
    singleton (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp cl.1).2,
      (Bool.and_eq_true_iff.mp cl.2).1⟩)⟩

theorem divLen {lo hi} (len : Interval ww i 1 lo hi n) (pos : 0 < m) (div : n % m = 0) :
    Interval ww i m lo hi (n/m) := by
  obtain ⟨b,left,right,_,lt⟩ := len.range
  rw [Nat.one_mul] at right lt
  exact ⟨b,left,by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero div)]; exact right,
    pos,by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero div)]; exact lt⟩

theorem brDivLen (h : Branch p types s c t env g a ft (.brDivLen r m d) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  cases stride <;> try contradiction
  rename_i stride; cases stride <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨n,read,len⟩ := readLength (context h.toActive) val
  refine binarySound (ok := n % m == 0) (u := t.number d (n/m)) h ?_ ?_
  · rw [Conc.narrow,read]; rfl
  intro yes _
  have pos : m > 0 := by unfold guard at gd; split at gd <;> first | assumption | contradiction
  have ok := divLen len pos (Nat.beq_eq.mp yes)
  have cl := h.act.valsClosed _ _ val
  refine ⟨Writes.set ⟨?_,trivial⟩,singleton cl⟩
  have sat := ok.range
  rw [← UInt64.toNat_ofNat_of_lt ok.bound] at sat
  exact sat


theorem two {α : Type} {v u : α} {P : α → Prop} (h : P v) (g : P u) :
    ∀ a ∈ [v,u], P a := by
  intro a m
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  exact singleton g _ m

theorem brUnconsLen {one tail}
    (h : Branch p types s c t env g a ft (.brUnconsLen r m d one tail) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  cases run
  obtain ⟨count,read,⟨b,first,last,pos,lt⟩⟩ := readLength (context h.toActive) val
  have cl := h.act.valsClosed _ _ val
  cases count with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at last
    obtain ⟨_,_,_,pick⟩ := h.pick (n := 0) h.act.context rfl rfl
    refine finish h (start h.toActive) (ev := .branch 0) ?_ .branch pick (.refl ..)
      (Writes.set (z := .zeroSlot) ⟨⟨b,first,last⟩,trivial⟩) (singleton ?_) rfl
    · rw [Conc.narrow,read]; rfl
    exact (scope pick.pos.names).2.1.val cl
  | succ k =>
    obtain ⟨_,_,Δ,pick⟩ := h.pick (n := 1) h.act.context rfl rfl
    obtain ⟨fr,wider,bind,_⟩ := scope pick.pos.names
    let mid := b + stride*1
    let j := update a.inst a.inst.noms.cell (a.inst.pos.insert m mid)
    have st : InstStable a.ctx.names a.inst j := by
      refine ⟨?_,fun n hn => (SortedMap.find?_insert_ne _ _ (show n ≠ m from fun eq =>
        fr.positions.2 n hn (List.mem_cons.mpr (.inl eq)))).symm,fun _ _ => rfl⟩
      intro sort _ _; cases sort <;> rfl
    obtain ⟨lc,hc⟩ := Bool.and_eq_true_iff.mp cl
    have cm : Δ.closedPosExpr (.var m) = true := bind.pos m (.head _)
    have em : j.evalPos (.var m) = some mid := atVar (SortedMap.find?_insert_same ..)
    have stop : mid + stride*k = b + stride*(k+1) := by
      unfold mid; rw [Nat.add_assoc,← Nat.mul_add,Nat.add_comm 1]
    have len : Interval p.wordWidth j stride (.var m) hi k :=
      ⟨mid,em,by rw [stop]; exact (st.evalPos hc).symm.trans last,pos,by rw [stop]; exact lt⟩
    have small : mid < p.wordWidth.maxAddr :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (stride*k)) (stop.symm ▸ lt)
    refine finish h (start h.toActive) (ev := .branch 1) (u := (t.set one .zeroSlot).number tail k)
      ?_ .branch pick st ?_ (two (Bool.and_eq_true_iff.mpr ⟨wider.pos lc,cm⟩)
        (Bool.and_eq_true_iff.mpr ⟨cm,wider.pos hc⟩)) rfl
    · rw [Conc.narrow,read]; rfl
    refine Writes.append (vs := [(one,.isOne stride lo (.var m))])
      (ws := [(tail,.len stride (.var m) hi)]) (u := t.set one .zeroSlot)
      (Writes.set ⟨⟨b,(st.evalPos lc).symm.trans first,em,pos,small⟩,trivial⟩)
      (Writes.set ⟨?_,trivial⟩) pick.pos.nd
    have sat := len.range
    rw [← UInt64.toNat_ofNat_of_lt len.bound] at sat
    exact sat

theorem brTakeBytes {one tail}
    (h : Branch p types s c t env g a ft (.brTakeBytes r k m one tail) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  cases stride <;> try contradiction
  rename_i stride; cases stride <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have positive : k > 0 := by unfold guard at gd; split at gd <;> first | assumption | contradiction
  cases run
  obtain ⟨count,read,⟨b,first,last,pos,lt⟩⟩ := readLength (context h.toActive) val
  have cl := h.act.valsClosed _ _ val
  have test : Conc.narrow p ft c s t (.brTakeBytes r k m one tail) =
      some (if decide (k ≤ count) then (0,s,(t.set one .zeroSlot).number tail (count-k),.branch 0)
        else (1,s,t,.branch 1)) := by
    rw [Conc.narrow,read]; rfl
  split at test
  case isFalse => exact empty h test rfl
  rename_i yes
  have enough := of_decide_eq_true yes
  rw [Nat.one_mul] at last lt
  obtain ⟨_,_,Δ,pick⟩ := h.pick (n := 0) h.act.context rfl rfl
  obtain ⟨fr,wider,bind,_⟩ := scope pick.pos.names
  let mid := b + k*1
  let j := update a.inst a.inst.noms.cell (a.inst.pos.insert m mid)
  have st : InstStable a.ctx.names a.inst j := by
    refine ⟨?_,fun n hn => (SortedMap.find?_insert_ne _ _ (show n ≠ m from fun eq =>
      fr.positions.2 n hn (List.mem_cons.mpr (.inl eq)))).symm,fun _ _ => rfl⟩
    intro sort _ _; cases sort <;> rfl
  obtain ⟨lc,hc⟩ := Bool.and_eq_true_iff.mp cl
  have cm : Δ.closedPosExpr (.var m) = true := bind.pos m (.head _)
  have em : j.evalPos (.var m) = some mid := atVar (SortedMap.find?_insert_same ..)
  have stop : mid + 1*(count-k) = b + count := by
    unfold mid; rw [Nat.mul_one,Nat.one_mul,Nat.add_assoc,Nat.add_sub_of_le enough]
  have len : Interval p.wordWidth j 1 (.var m) hi (count-k) :=
    ⟨mid,em,by rw [stop]; exact (st.evalPos hc).symm.trans last,pos,by rw [stop]; exact lt⟩
  have small : mid < p.wordWidth.maxAddr :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ (1*(count-k))) (stop.symm ▸ lt)
  refine finish h (start h.toActive) test .branch pick st ?_ (two (Bool.and_eq_true_iff.mpr ⟨wider.pos lc,cm⟩)
      (Bool.and_eq_true_iff.mpr ⟨cm,wider.pos hc⟩)) rfl
  refine Writes.append (vs := [(one,.isOne k lo (.var m))])
    (ws := [(tail,.len 1 (.var m) hi)]) (u := t.set one .zeroSlot)
    (Writes.set ⟨⟨b,(st.evalPos lc).symm.trans first,em,positive,small⟩,trivial⟩)
    (Writes.set ⟨?_,trivial⟩) pick.pos.nd
  have sat := len.range
  rw [← UInt64.toNat_ofNat_of_lt len.bound] at sat
  exact sat


theorem localBase (act : Active p types s c t env g a ft)
    (loc : Local p g s.heap t a.toActivation u x i) :
    Base p types env ft s g a u x i a.frameWorld := by
  have hm := act.handles.rebind (b := ⟨a.func,x,i,a.frameWorld⟩) act.act.capsClosed
    loc.scope.keeps (fun k _ _ _ get => (loc.caps k).symm.trans get)
  have ctrl := act.ctrl.step loc.scope loc.joins loc.loop
  have ret := act.ret.mono act.ctrl loc.scope act.act.realizes
  have res := loc.resources
  rw [← loc.same.id,← loc.same.frame] at res
  refine ⟨by rw [loc.same.fid]; exact act.act.func,loc.context,loc.valsClosed,loc.capsClosed,
    loc.values,⟨res,Caps.link res,(handles act.idx).mp hm⟩,by rw [loc.same.stack]; exact loc.stack,
    by rw [loc.same.fid]; exact act.ty,?_,by rw [loc.same.id]; exact ret⟩
  rw [loc.same.joins,loc.same.loops,loc.same.loop]; exact ctrl

theorem idxNat {lo hi stride} (act : Active p types s c t env g a ft)
    (idx : a.ctx.val r = some (.idx stride lo hi)) (len : Interval p.wordWidth a.inst stride lo hi n) :
    ∃ k, t.nat r = some k ∧ k < n := by
  obtain ⟨z,hr,sat,vis⟩ := act.act.regsSat _ _ idx
  cases z <;> try contradiction
  obtain ⟨count,⟨b,hb,last,pos,_⟩,le⟩ := sat
  obtain ⟨b',first,last',_,_⟩ := len.range
  cases Option.some.inj (first.symm.trans hb)
  cases Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (Option.some.inj (last'.symm.trans last)))
  exact ⟨_,readNat hr,le⟩

theorem brLtIdx {q m₂ pre one post rem}
    (h : Branch p types s c t env g a ft (.brLtIdx r q n m m₂ pre one post rem) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,hv,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,run⟩ := option_bind_some run
  obtain ⟨x₀,fr,run⟩ := option_bind_some run
  obtain ⟨mid,bind,run⟩ := option_bind_some run
  cases run
  obtain ⟨ia,ib⟩ := Bool.and_eq_true_iff.mp (passed chk)
  obtain ⟨count,hn,len⟩ := readLength (context h.toActive) hv
  obtain ⟨aa,ha,la⟩ := idxNat (r := r) h.toActive (of_decide_eq_true ia) len
  obtain ⟨bb,hb,lb⟩ := idxNat (r := q) h.toActive (of_decide_eq_true ib) len
  let k := min aa bb
  have le : k < count := Nat.lt_of_le_of_lt (Nat.min_le_left ..) la
  obtain ⟨b,first,last,pos,lt⟩ := len.range
  let cut := b + stride*k
  let stop := cut + stride*1
  let inst := update a.inst a.inst.noms.cell (pairPos a.inst m m₂ cut stop)
  obtain ⟨l,st,em,ej,cm,cj,names⟩ := pairFresh (s := s) (g := g)
    (Local.start h.act) fr cut stop
  obtain ⟨l',eq⟩ := localStack l a.ctx [m,m₂] lo hi
  obtain ⟨_,_,ba,bo,be,eq',eq''⟩ := bindThree (x := addStack a.ctx [m,m₂] lo hi x₀) bind
  obtain ⟨cl,ch⟩ := Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ hv)
  have midEq : stop = b + stride*(k+1) := by
    unfold stop cut; rw [Nat.add_assoc,← Nat.mul_add]
  have bound : stop < p.wordWidth.maxAddr := by
    rw [midEq]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left stride le) b) lt
  have left := bindLength l' ba (by
    rw [eq]; exact Bool.and_eq_true_iff.mpr ⟨names.symm ▸ keepPos [] [m,m₂] cl,cm⟩) (n := k)
    ⟨b,(st.evalPos cl).symm.trans first,em,pos,Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound⟩
  have unit := left.set (w := .zeroSlot) bo (by
    rw [eq',eq]; exact Bool.and_eq_true_iff.mpr ⟨cm,cj⟩) ⟨cut,em,ej,pos,bound⟩ trivial
  have endEq : stop + stride*(count-k-1) = b + stride*count := by
    rw [midEq,Nat.sub_sub,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  have after : Interval p.wordWidth inst stride (.var m₂) hi (count-k-1) :=
    ⟨stop,ej,by rw [endEq]; exact (st.evalPos ch).symm.trans last,pos,by rw [endEq]; exact lt⟩
  have out := bindLength unit be (by
    rw [eq'',eq]; exact Bool.and_eq_true_iff.mpr ⟨cj,names.symm ▸ keepPos [] [m,m₂] ch⟩) after
  let u := t.splitIndex pre one post k count
  have base : Base p types env ft s g a u x inst a.frameWorld := localBase h.toActive out
  have test : Conc.narrow p ft c s t (.brLtIdx r q n m m₂ pre one post rem) =
      some (if aa == bb then (1,s,u,.branch 1) else
        (if aa < bb then 0 else 2,s,u.number rem (max aa bb-k-1),.branch (if aa < bb then 0 else 2))) := by
    rw [Conc.narrow,ha,Option.bind_eq_bind,Option.bind_some,hb,Option.bind_some,hn]
    by_cases same : (aa == bb) = true
    · rw [ite_eq_left same]; dsimp only [Bind.bind,Option.bind,Pure.pure]; rw [ite_eq_left same]
    rw [ite_eq_right same]; dsimp only [Bind.bind,Option.bind,Pure.pure]; rw [ite_eq_right same]
  split at test
  · obtain ⟨_,_,_,pick⟩ := h.pick (n := 1) base.wf rfl rfl
    exact commit h.toActive h.expr test .branch pick out.same rfl rfl rfl
      (assemble base h.idx pick (.refl ..) .nil (fun _ m => nomatch m) (fun _ m => nomatch m)
        (fun _ m => nomatch m) ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩ (PCM.op_unit_left _))
  rename_i ne
  have smaller : k < max aa bb := by
    rcases Nat.lt_trichotomy aa bb with lt|eq|gt
    · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..))
    · exact False.elim (ne (Nat.beq_eq.mpr eq))
    exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.lt_of_lt_of_le gt (Nat.le_max_left ..))
  have sub : max aa bb-k-1 < count-k-1 := by
    rw [Nat.sub_sub,Nat.sub_sub]
    exact Nat.sub_lt_sub_right smaller (Nat.max_lt.mpr ⟨la,lb⟩)
  have wr : Writes p g s.heap inst u (u.number rem (max aa bb-k-1))
      [(rem,.idx stride (.var m₂) hi)] := by
    refine Writes.set ⟨⟨_,after.range,?_⟩,trivial⟩
    rw [show (UInt64.ofNat (max aa bb-k-1)).toNat = max aa bb-k-1 from UInt64.toNat_ofNat_of_lt (Nat.lt_trans sub after.bound)]; exact sub
  have cl' := out.valsClosed _ _ (Ctx.bindV_val_same be)
  have choose {shared : Bool} {idx}
      (hit : listGet ([{vs := [(rem,.idx stride (.var m₂) hi)]},{},
        {vs := [(rem,.idx stride (.var m₂) hi)],shared := true}] : List Arm) idx =
        some {vs := [(rem,.idx stride (.var m₂) hi)],shared})
      (eq : (if aa < bb then 0 else 2) = idx) : Witness p types mmio ext limit s env g c := by
    rw [eq] at test
    obtain ⟨_,_,_,pick⟩ := h.pick base.wf hit rfl
    have cl₀ := (scope pick.pos.names).2.1.val cl'
    exact commit h.toActive h.expr test .branch pick (out.same.trans wr.same) rfl rfl rfl
      (assemble base h.idx pick (.refl ..) wr (singleton cl₀) (fun _ m => nomatch m)
        (fun _ m => nomatch m) ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩ (PCM.op_unit_left _))
  by_cases cmp : aa < bb
  · exact choose (idx := 0) (shared := false) rfl (ite_eq_left cmp)
  exact choose (idx := 2) (shared := true) rfl (ite_eq_right cmp)


theorem prepared (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i) :
    Base p types env ft s g a t a.ctx i a.frameWorld :=
  ⟨ready.act.func,ready.act.context,ready.act.valsClosed,ready.act.capsClosed,ready.act.regsSat,
    ⟨ready.act.resources,Caps.link ready.act.resources,(handles act.idx).mp ready.handles⟩,
    ready.act.stack,act.ty,ready.ctrl,ready.ret⟩

theorem resolvePools {ps : List PoolRef} (total : Complete.Total Δ i)
    (cl : ps.all Δ.closedPoolRef = true) : ∃ qs, ps.mapM i.poolId = some qs := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons pr ps ih =>
    obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨_,run⟩ := ih tl
    have h : ∃ n, i.poolId pr = some n := by
      cases pr with
      | static => exact ⟨_,rfl⟩
      | var n =>
        obtain ⟨k,get⟩ := total.names .pool n (by intro eq; cases eq) hd
        rw [Inst.poolId,Inst.evalPoolRef,get]; cases k <;> exact ⟨_,rfl⟩
    obtain ⟨_,get⟩ := h
    rw [mapM_cons,get,run]; exact ⟨_,rfl⟩

variable {ty : E} {et : ElemTy Nat} {al stride : Nat}

theorem podShape (idx : index p = some env) (sc : schemaOK env = true)
    (total : Complete.Total Δ i) (cl : ty.closedIn Δ = true)
    (pod : ty.isPod p.schema = true) (size : ty.byteSize? p.wordWidth p.schema = some stride) :
    ∃ et al, resolveElem i.poolId ty = some et ∧ ty.align? p.wordWidth p.schema = some al ∧
      0 < al ∧ 0 < stride := by
  cases ty with
  | bits rep flag =>
    cases size
    have pos : 0 < rep.byteSize := by
      cases rep with
      | int w | float w => cases w <;> decide
      | vec sh => obtain ⟨w,_⟩ := sh; cases w <;> exact Nat.zero_lt_succ _
    exact ⟨_,_,rfl,rfl,by split <;> first | exact pos | exact Nat.zero_lt_one,pos⟩
  | pack => cases pod
  | data id ps =>
    obtain ⟨qs,ids⟩ := resolvePools (ps := ps) total cl
    rw [ElemTy.byteSize?] at size
    cases get : p.schema.lookup? id <;> rw [get] at size <;> try contradiction
    cases size
    have ok := Static.layout_of_get idx sc ((index_layouts idx id).trans get)
    unfold layout at ok
    repeat rw [Bool.and_eq_true] at ok
    refine ⟨.data id qs,_,by rw [resolveElem,ids]; rfl,by rw [ElemTy.align?,get]; rfl,?_,?_⟩
    · have ne := (Bool.and_eq_true_iff.mp ok.1.1.1.1).1
      exact Nat.pos_of_ne_zero (fun e => by rw [e] at ne; cases ne)
    have ne := ok.1.1.1.2
    exact Nat.pos_of_ne_zero (fun e => by rw [e] at ne; cases ne)

theorem podBack {pid range v} (idx : index p = some env) (sc : schemaOK env = true)
    (valid : validElem env ty = true) (pod : ty.isPod p.schema = true)
    (res : resolveElem i.poolId ty = some et)
    (align : ty.align? p.wordWidth p.schema = some al) (aligned : ByteRange.aligned range h.raw al)
    (size : ty.byteSize? p.wordWidth p.schema = some stride) (pos : 0 < stride)
    (div : (range.hi-range.lo) % stride = 0)
    (old : PoolPtrBacked p h g.pools g.atoms g.log pid range (.bits (.int .u8) true) v) :
    PoolPtrBacked p h g.pools g.atoms g.log pid range et v := by
  have shape : et.isPod p.schema = true ∧ et.align? p.wordWidth p.schema = some al := by
    cases ty with
    | bits => cases res; exact ⟨pod,align⟩
    | _ => obtain ⟨_,_,eq⟩ := option_bind_some res; cases eq; exact ⟨pod,align⟩
  have sz := (resolvedSize res _).trans size
  obtain ⟨_,_,_,le,_⟩ := old.block
  have conv {view w} (vis : ElemRangeVisible p h g.pools g.atoms g.log
      (OwnedEntry p h g.pools g.atoms g.log) 0 0 view false range (.bits (.int .u8) true) w) :
      ElemRangeVisible p h g.pools g.atoms g.log
        (OwnedEntry p h g.pools g.atoms g.log) 0 0 view false range et .empty :=
    SoundnessPureGhost.initialized_range idx sc (SoundnessPureGhost.plain_of_pod pod).1 res valid sz pos le
      (Nat.dvd_of_mod_eq_zero div)
      (SoundnessPureGhost.range_initialized idx sc
        SoundnessPureGhost.Plain.bits (show resolveElem i.poolId byte = some (.bits (.int .u8) true) from rfl) vis)
  refine ⟨old.block,fun e => ⟨(SoundnessPureGhost.plain_of_pod shape.1).2,
    conv (old.static e).2.1,(old.static e).2.2⟩,?_⟩
  intro pe find live
  have ok := old.dynamic pe find live
  cases mode : pe.mode <;> rw [mode] at ok
  · refine ⟨ok.1,?_,conv ok.2.2.1,ok.2.2.2⟩
    intro lt
    obtain ⟨slice,mem,derived⟩ := ok.2.1 lt
    exact ⟨slice,mem,.trans derived (.pod rfl shape.1 rfl (Nat.le_refl _) le
      (Nat.le_refl _) shape.2 aligned sz pos div)⟩
  obtain ⟨⟨_,vis,_,⟨q,owner,sync,total,_,dom,look,alive,ro,prod,_⟩,_⟩,rest⟩ := ok
  exact ⟨⟨_,conv vis,fun _ => rfl,
    ⟨q,owner,sync,total,total,dom,look,alive,ro,prod,PCM.op_unit_left _⟩,WorldVisible.empty _ _⟩,rest⟩


theorem brPoolCastPod (h : Branch p types s c t env g a ft (.brPoolCastPod ty r n d m) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i src own lo hi
  cases own <;> try contradiction
  rename_i pr dep
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨stride,sz,run⟩ := option_bind_some run
  cases run
  obtain ⟨g₁,pod⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨g₂,cl⟩ := Bool.and_eq_true_iff.mp g₁
  obtain ⟨g₃,valid⟩ := Bool.and_eq_true_iff.mp g₂
  obtain ⟨srcEq,len⟩ := Bool.and_eq_true_iff.mp g₃
  cases of_decide_eq_true srcEq
  rw [index_sizeOfElem h.idx] at sz
  rw [(index_sound h.idx).prog] at pod
  obtain ⟨i,ready⟩ := Complete.prepare h.toActive
  have base := prepared h.toActive ready
  obtain ⟨et,al,res,align,ap,pos⟩ := podShape h.idx (Entry.schema h.toActive) ready.total cl pod sz
  have vl : a.ctx.val n = some (.len 1 lo hi) := of_decide_eq_true len
  obtain ⟨z,get,sat,vis⟩ := base.regs _ _ val
  cases z <;> try contradiction
  rename_i l o
  obtain ⟨b,stop,_,_,block,own,first,last,le,bd,_⟩ := sat
  obtain ⟨z',word,sat',vis'⟩ := base.regs _ _ vl
  cases z' <;> try contradiction
  rename_i bytes
  let addr := b.baseAddr + o
  let ptr := attach t d (.ptr l o) (t.deps.get r) (t.deps.get_le r)
  let u := ptr.number m (bytes.toNat/stride)
  have test : Conc.narrow p ft c s t (.brPoolCastPod ty r n d m) =
      some (if addr % al == 0 && bytes.toNat % stride == 0 then (0,s,u,.branch 0)
        else (1,s,t,.branch 1)) := by
    rw [Conc.narrow,sz,Option.bind_eq_bind,Option.bind_some,align,Option.bind_some,
      readNat word,Option.bind_some]
    split
    · rename_i one
      rw [Nat.beq_eq.mp one,Nat.mod_one,moveOne d get]; rfl
    · rw [addressOf (h := s.heap) get block (Nat.le_trans le bd),Option.bind_some,moveOne d get]; rfl
  split at test
  case isFalse => exact empty h test rfl
  rename_i yes
  obtain ⟨aok,div⟩ := Bool.and_eq_true_iff.mp yes
  have aligned := Nat.beq_eq.mp aok
  have len' := divLen (i := i) (lo := lo) (hi := hi) (n := bytes.toNat) ⟨sat'⟩ pos (Nat.beq_eq.mp div)
  obtain ⟨o',start,finish',_⟩ := sat'
  cases Option.some.inj (first.symm.trans start)
  rw [Nat.one_mul] at finish'
  have mult : (stop-o) % stride = 0 := by
    rw [Option.some.inj (last.symm.trans finish'),Nat.add_sub_cancel_left]; exact Nat.beq_eq.mp div
  obtain ⟨_,_,Δ,pick⟩ := h.pick (n := 0) base.wf rfl rfl
  have inc := (scope pick.pos.names).2.1
  obtain ⟨pre,range⟩ := Bool.and_eq_true_iff.mp (base.vc _ _ val)
  have clo : (ValTy.ptr ty (.pool pr dep) lo hi).closedIn a.ctx.names = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨cl,(Bool.and_eq_true_iff.mp pre).2⟩,range⟩
  refine finish h base test .branch pick (.refl ..) ?_ (two (inc.val clo) (by have h₀ := inc.val (base.vc _ _ vl); exact h₀)) rfl
  refine Writes.append (vs := [(d,.ptr ty (.pool pr dep) lo hi)]) (ws := [(m,.len stride lo hi)])
    (u := ptr) (Writes.attach ⟨⟨b,stop,al,stride,block,own,first,last,le,bd,align,aligned,sz,pos,mult⟩,
      ?_⟩) (Writes.set ⟨?_,trivial⟩) pick.pos.nd
  · obtain ⟨pid,stop',u',id,_,last',resolve,back⟩ := vis
    cases Option.some.inj (last.symm.trans last')
    cases resolve
    exact ⟨pid,stop,et,id,first,last,res,fun live =>
      podBack (g := g) h.idx (Entry.schema h.toActive) valid pod res align ⟨_,block,ap,aligned⟩
        sz pos mult (back live)⟩
  have sat := len'.range
  rw [← UInt64.toNat_ofNat_of_lt len'.bound] at sat
  exact sat


open SoundnessMemPack.Transfer (ordinary)

theorem spent {cap} (act : Active p types s c t env g a ft)
    (edit : x = a.ctx ∨ ∃ k, a.ctx.take k = some (cap,x)) (ord : ordinary cap)
    (res : Resources p g s.heap t.tid t.frameId t.curView a.inst (x.liveCaps.map Prod.snd) w) :
    Base p types env ft s g a t x a.inst w := by
  have eq : SoundnessMemPack.Transfer.EditOk a.ctx x ∧
      ∀ k c, x.cap k = some c → a.ctx.cap k = some c := by
    rcases edit with rfl|⟨k,tk⟩
    · exact ⟨⟨rfl,rfl,rfl,rfl,id,fun _ _ h _ => h,fun _ _ h _ => h⟩,fun _ _ => id⟩
    exact ⟨SoundnessMemPack.Transfer.EditOk.take tk ord,fun _ _ => takeOld tk⟩
  obtain ⟨ed,old⟩ := eq
  have same : ScopeStep a.ctx a.inst x a.inst := .same ed.vs ed.names
  have sub : ∀ r v, x.val r = some v → a.ctx.val r = some v := by
    intro r v hit; rw [Ctx.val,ed.vs] at hit; exact hit
  refine ⟨act.act.func,ed.wf act.act.context,?_,?_,fun _ _ h => act.act.regsSat _ _ (sub _ _ h),
    ⟨res,Caps.link res,?_⟩,SoundnessMemPack.Transfer.EditOk.stack ed act.act.stack,act.ty,
    act.ctrl.step same ed.joins ed.loop,act.ret⟩
  · intro r v hit; rw [ed.names]; exact act.act.valsClosed _ _ (sub _ _ hit)
  · intro r v hit; rw [ed.names]; exact act.act.capsClosed _ _ (old _ _ hit)
  intro v m
  obtain ⟨_,cap⟩ := memCaps.mp m
  exact (SoundnessControl.Transfer.activeCaps act).handles _ (memCaps.mpr ⟨_,old _ _ cap⟩)

theorem restore {inner cs} (h : Branch p types s c t env g a ft cond es x ls)
    (base : Base p types env ft s g a t x i w)
    (test : Conc.narrow p ft c s t cond = some (n,s,u,ev)) (action : LocalAction s g c ev)
    (pick : Pick env a.func ft es x n b y e Δ)
    (st : InstStable x.names i j) (wr : Writes p g s.heap j t u b.vs)
    (vc : ∀ kv ∈ b.vs, kv.2.closedIn Δ = true)
    (eq : b.cs.map Prod.snd = cs)
    (cc : ∀ v ∈ cs, v.closedIn Δ = true ∧ ordinary v)
    (res : Resources p g s.heap t.tid t.frameId t.curView j cs inner)
    (join : PCM.op inner w = some a.frameWorld) : Witness p types mmio ext limit s env g c := by
  subst cs
  refine commit h.toActive h.expr test action pick wr.same wr.cur wr.acq wr.rel
    (assemble base h.idx pick st wr vc (fun _ m => (cc _ m).1) ?_ ⟨res,Caps.link res,?_⟩ join)
  · intro v m; have ok := (cc v m).2
    cases v <;> first | rfl | cases ok
  intro v m; have ok := (cc v m).2
  cases v <;> first | trivial | cases ok

theorem atIndex {α : Type} {xs : List α} {v} (m : v ∈ xs) : ∃ n : Nat, xs[n]? = some v := by
  induction m with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n+1,h⟩

theorem zipIndex {α β : Type} {xs : List α} {ys : List β} {v w}
    (l : xs[n]? = some v) (r : ys[n]? = some w) : (xs.zip ys)[n]? = some (v,w) := by
  exact SoundnessMemPack.zipGet l r

theorem sized {α β : Type} {xs : List α} {ys : List β} {v}
    (l : xs[n]? = some v) (le : xs.length ≤ ys.length) : ∃ w, ys[n]? = some w := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp l
  exact ⟨_,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt le)⟩

/-! The selected pack arm determines both the witness substitution and
the number of live slots. Read-only openings use the pool interpretation
of the stored capabilities. -/
namespace Pack
open Opening
variable {pd : PackDecl} {arm : PackArm} {en : PackEntry} {ps : List PoolRef}
  {pv : Nat} {tag tok : Option Nat} {slots : List Nat} {deps : List Bool}
  {owner : PackOwner PoolRef} {rest : WorldPerm} {q : NomQuant}
  {vals zeros : List V} {caps : List C} {wits : ExistsWits}

theorem identify {pd'} (get : p.packs.lookup? k = some pd)
    (ref : LogRef g.log a.inst k ps pv en)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log en pd' arm) :
    ConcEntrySat p s.heap.raw g.pools g.log en pd arm := by
  obtain ⟨_,_,_,key,_⟩ := ref
  have decl := sat.decl
  rw [key,get] at decl; cases decl; exact sat

def Tag (t : ThreadState) (en : PackEntry) (tag : Option Nat) :=
  ∀ r, tag = some r → t.nat r = some en.armIdx

theorem input (ctx : Context p types env ft g s t a.toActivation w)
    (get : p.packs.lookup? k = some pd) (non : pd.disc ≠ .unit) (shape : packShape env pd = true)
    (run : packIn a.ctx pd k ps pv tag slots tok = some (deps,owner,y)) :
    ∃ en arm rest, Input p g s t a.toActivation pd arm k ps pv slots deps owner y en rest ∧
      Tag t en tag ∧ tag.isSome = decide (pd.disc = .tag) := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨pre,cl⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨pre,arity⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨cnt,tg⟩ := Bool.and_eq_true_iff.mp pre
  have count := Nat.beq_eq.mp cnt
  have ar := Nat.beq_eq.mp arity
  have tagEq := beq_iff_eq.mp tg
  have existsSlot (none : tag = Option.none) : slots ≠ [] := by
    intro eq
    rw [eq] at count
    rw [none] at tagEq
    unfold packShape at shape
    cases disc : pd.disc <;> rw [disc] at shape tagEq
    · exact non disc
    · cases tagEq
    all_goals
      split at shape <;> try contradiction
      obtain ⟨pre,hit⟩ := Bool.and_eq_true_iff.mp shape
      have len := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp pre).2
      rw [← count] at len
      rw [List.eq_nil_of_length_eq_zero len] at hit
      cases hit
  have norm : ∃ o, (guard (tag.all fun r => a.ctx.isV r (.packTag k ps pv o)) : Option Unit) = some () ∧
      (slotDeps a.ctx k ps pv slots o >>= afterSlots a.ctx pd k ps pv tok o) = some (deps,owner,y) := by
    cases tag with
    | none =>
      cases slots with
      | nil => exact False.elim (existsSlot rfl rfl)
      | cons r rs =>
        dsimp only at run
        cases hr : a.ctx.val r <;> rw [hr] at run <;> try cases run
        rename_i val
        cases val <;> try cases run
        rename_i _ _ _ _ _ o
        refine ⟨o,rfl,?_⟩
        cases o with
        | own => exact run
        | ro => cases tok <;> exact run
    | some r =>
      dsimp only at run
      cases hr : a.ctx.val r <;> rw [hr] at run <;> try cases run
      rename_i val
      cases val <;> try cases run
      rename_i _ _ _ o
      obtain ⟨_,eq,run⟩ := option_bind_some run
      cases eq
      obtain ⟨u,ok,run⟩ := option_bind_some run
      cases u
      refine ⟨o,ok,?_⟩
      cases o with
      | own => exact run
      | ro => cases tok <;> exact run
  obtain ⟨o,tagOk,norm⟩ := norm
  obtain ⟨ds,map,run⟩ := option_bind_some norm
  unfold slotDeps at map
  have inputs : Inputs p g s t a.toActivation k ps pv slots ds o := by
    intro j r atR
    obtain ⟨d,atD,step⟩ := (mapM_inv map).2 _ _ (SoundnessMemPack.zipAt atR)
    obtain ⟨v,hv,step⟩ := option_bind_some step
    obtain ⟨_,test,eq⟩ := option_bind_some step; cases eq
    have same := of_decide_eq_true (passed test)
    obtain ⟨z,hr,_,vis⟩ := ctx.act.regsSat _ _ hv
    rw [same] at vis
    obtain ⟨en,ref,slot,own⟩ := vis
    refine ⟨_,_,hr,ref.toLogRef,slot,?_⟩
    rw [atView,listGet_eq,atD]
    cases o <;> exact own
  have source : ∃ en v, LogRef g.log a.inst k ps pv en ∧ Tag t en tag ∧
      Phi.OwnerOk p g s.heap a.inst v en o := by
    cases tag with
    | some r =>
      have tagVal : a.ctx.val r = some (.packTag k ps pv o) := of_decide_eq_true (passed tagOk)
      obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ tagVal
      cases z <;> try contradiction
      obtain ⟨en,ref,eq,own⟩ := vis
      refine ⟨en,t.curView,ref.toLogRef,?_,?_⟩
      · intro j hit; cases hit; rw [eq]; exact readNat hr
      cases o <;> exact own
    | none =>
      cases slots with
      | cons r rs =>
        obtain ⟨_,en,_,ref,_,own⟩ := inputs 0 r rfl
        exact ⟨en,_,ref,(fun _ e => nomatch e),own⟩
      | nil => exact False.elim (existsSlot rfl rfl)
  obtain ⟨en,v,ref,tagged,own⟩ := source
  cases o with
  | own =>
    obtain ⟨_,test,run⟩ := option_bind_some run
    obtain ⟨mid,step,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨d,b,sat,_⟩ := OwnedEntry.unfold own
    have sat' := identify (s := s) (g := g) (a := a) get ref sat
    cases tok with
    | none =>
      cases step
      have cp : pd.isCopy = true := by
        cases cp : pd.isCopy <;> rw [cp] at test <;> first | rfl | cases test
      have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat'.arm)
      have empty := List.isEmpty_iff.mp (allOk cp b mem)
      refine ⟨en,b,a.frameWorld,⟨rfl,.inl rfl,count,ar,cl,ref,sat',inputs,?_,ctx.act.resources⟩,
        tagged,tagEq⟩
      change _ ∧ PCM.op _ _ = _
      rw [sat'.cartesian cp,PackEntry.caps,empty]
      exact ⟨.nil,PCM.op_unit_left _⟩
    | some c =>
      obtain ⟨_,use,eq⟩ := option_bind_some step; cases eq
      have take := Ctx.useC_iff.mp use
      obtain ⟨_,rest,cap,tail,op⟩ := extractCap take ctx.act.resources
      cases cap with
      | flat _ sat => cases sat
      | packCap ref' sat₀ _ cs _ =>
        cases Phi.sameEntry ref ref' rfl
        cases sat₀.decl.symm.trans sat'.decl
        cases sat₀.arm.symm.trans sat'.arm
        exact ⟨_,_,rest,⟨(ReleaseFrame.takeInfo take).1,.inr ⟨_,take⟩,count,ar,cl,ref,sat',inputs,
          ⟨cs,op⟩,tail⟩,tagged,tagEq⟩
  | ro pool =>
    obtain ⟨_,_,step⟩ := option_bind_some run
    cases tok with
    | none => cases step
    | some c =>
      obtain ⟨_,test,out⟩ := option_bind_some step; cases out
      have ro := passed test
      change a.ctx.poolRo c pool = true at ro
      unfold Ctx.poolRo at ro
      cases hit : a.ctx.cap c <;> rw [hit] at ro <;> try cases ro
      rename_i cap
      cases cap <;> try cases ro
      rename_i r q m
      cases m <;> try cases ro
      cases of_decide_eq_true ro
      obtain ⟨pid,hp,live,mode,_⟩ := ctx.act.linked _ _ hit
      have closed := (Bool.and_eq_true_iff.mp (ctx.act.capsClosed _ _ hit)).1
      obtain ⟨j,look,fr⟩ := own
      cases hp.symm.trans look
      have frozen := fr live
      obtain ⟨_,_,sat,_⟩ := frozen.decl
      exact ⟨en,_,a.frameWorld,⟨rfl,.inl rfl,count,ar,cl,ref,
        identify (s := s) (g := g) (a := a) get ref sat,inputs,
        ⟨rfl,closed,pid,hp,ctx.heap.loans,live,⟨_,mode⟩,Phi.nonzero ctx.heap.loans frozen.frozen⟩,
        ctx.act.resources⟩,tagged,tagEq⟩


theorem discriminate (inp : Input p g s t a.toActivation pd arm k ps pv slots deps owner x en rest)
    (tg : Tag t en tag) (eq : tag.isSome = decide (pd.disc = .tag)) :
    Conc.packArm t tag slots pd.disc = some en.armIdx := by
  have read {j z} (get : listGet en.slotVals j = some z) :
      ∃ r, listGet slots j = some r ∧ t.regs.find? r = some z := by
    rw [listGet_eq] at get
    obtain ⟨r,atR⟩ := sized (ys := slots) get (Nat.le_of_eq (inp.sat.count.trans inp.count.symm))
    obtain ⟨_,_,hr,ref,atZ,_⟩ := inp.args _ _ atR
    cases Phi.sameEntry inp.ref ref rfl
    rw [listGet_eq] at atZ
    cases get.symm.trans atZ
    exact ⟨r,(listGet_eq ..).trans atR,hr⟩
  have disc := inp.sat.disc
  cases hd : pd.disc <;> rw [hd] at disc eq
  · exact congrArg some (Eq.symm disc)
  · cases tag with
    | none => cases eq
    | some r => exact tg r rfl
  · rcases disc with ⟨zero,slot⟩|⟨one,l,o,slot⟩
    all_goals
      obtain ⟨r,look,get⟩ := read slot
      rw [Conc.packArm,look,Option.bind_eq_bind,Option.bind_some,get]
    · rw [zero]; rfl
    rw [one]; rfl
  rcases disc with ⟨zero,slot⟩|⟨one,w,slot,ne⟩
  · obtain ⟨r,look,get⟩ := read slot
    rw [Conc.packArm,look,Option.bind_eq_bind,Option.bind_some,readNat get,zero]; rfl
  obtain ⟨r,look,get⟩ := read slot
  rw [Conc.packArm,look,Option.bind_eq_bind,Option.bind_some,readNat get,Option.bind_some,one,
    ite_eq_right (show ¬(w.toNat == 0) = true from fun h => ne (Nat.beq_eq.mp h))]; rfl

/-- Only the payload prefix is copied. The remaining physical slots are padding. -/
structure Prefix (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState) (a : ThreadGhost)
    (slots : List Nat) (i : Inst) (vals zeros : List V) (caps : List C) (rest : WorldPerm) : Prop where
  count : vals.length ≤ slots.length
  values : ∀ (j : Nat) r ty, slots[j]? = some r → vals[j]? = some ty →
    ∃ z, t.regs.find? r = some z ∧ GoodVal p g s.heap i t.curView (t.effView r) ty z
  witnesses : ∀ z ∈ zeros, GoodVal p g s.heap i t.curView t.curView z .zeroSlot
  capabilities : ∃ b, Resources p g s.heap t.tid t.frameId t.curView i caps b ∧
    PCM.op b rest = some a.frameWorld

variable {e : PackEntry}

theorem ownPrefix {rest} (count : arm.valTypes.length ≤ pd.slotCount)
    (ok : validArm env pd arm = true)
    (input : Input p g s t a.toActivation pd arm k ps pv slots deps .own x e rest)
    (fr : Fresh a.ctx.names q) (ren : rename arm.existsQuant q = some wits)
    (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    Prefix p g s t a slots (enter a.inst e arm q) vals zeros caps rest := by
  have inv := armInv run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  have rel := agree fr ren input.arity input.closed ids
  have len := Nat.le_trans count (Nat.le_of_eq input.count.symm)
  refine ⟨Nat.le_trans (Nat.le_of_eq inv.count) len,?_,?_,?_⟩
  · intro j r ty atR atT
    obtain ⟨z,en,hr,ref,slot,own⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    have lt : j < arm.valTypes.length := by
      rw [← inv.count]; exact (List.getElem?_eq_some_iff.mp atT).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,test⟩ := inv.value j _ gv
    cases get.symm.trans atT
    have good := entryValue (g := g) (cur := atView t deps j r) own input.sat
      ((listGet_eq ..).trans gv) slot
    have cl := ((armClosed ok).1 _ (List.mem_append_left _ (List.mem_of_getElem? gv))).2
    rw [← storedVal] at good
    have post := rel.val rfl cl good
    rw [callerVal] at post
    exact ⟨z,hr,dependent (View.le_join_left _ _) test post⟩
  · intro z mem
    rw [inv.zero] at mem
    obtain ⟨v,m,rfl⟩ := mem_map_elim mem
    obtain ⟨_,ext,_,wits⟩ := input.sat.payload
    have cl := ((armClosed ok).1 v (List.mem_append_right _ m)).2
    have good : GoodVal p g s.heap (stored e).inst t.curView t.curView ((stored e).val v) .zeroSlot := by
      rw [storedVal]
      refine ⟨(wits v m).mono_log ext,?_⟩
      have zero := (armFacts ok).2.1 v m
      cases v <;> first | cases zero; trivial | trivial
    have post := rel.val rfl cl good
    rw [callerVal] at post; exact post
  obtain ⟨cs,op⟩ := input.transfer
  refine ⟨_,?_,op⟩
  rw [inv.capList ok (enter a.inst e arm q)]
  apply rel.capList rfl (armClosed ok).2
  have eq : ∀ us : List (CapTy PackPool), us.map (stored e).cap = us.map (CapTy.mapPool e.ref) := by
    intro us; induction us with
    | nil => rfl
    | cons c us ih => rw [List.map_cons,List.map_cons,storedCap,ih]
  rw [eq]; exact cs

theorem roPrefix {rest pool} (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (count : arm.valTypes.length ≤ pd.slotCount)
    (ok : validArm env pd arm = true)
    (input : Input p g s t a.toActivation pd arm k ps pv slots deps (.ro pool) x e rest)
    (fr : Fresh a.ctx.names q)
    (run : roArmTypes env pool ps arm q deps = some (vals,zeros,caps)) :
    Prefix p g s t a slots (enter a.inst e arm q) vals zeros caps rest := by
  have proj := roArmTypes_sound run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  obtain ⟨eq,closed,pid,hp,outer⟩ := input.transfer
  have st := stable fr a.inst e arm
  have rel : Phi.Rel (enter a.inst e arm q) e arm ps q pool pid := by
    refine ⟨?_,(args st input.closed).trans ids,fun _ => pos fr proj.positions.symm,
      fun _ => pack fr proj.packs.symm⟩
    rw [Inst.poolId,st.evalPoolRef closed]; exact hp
  have len := Nat.le_trans count (Nat.le_of_eq input.count.symm)
  have atSlot (j : Nat) r (atR : slots[j]? = some r) :
      ∃ z, t.regs.find? r = some z ∧ listGet e.slotVals j = some z ∧
        Phi.AtView p g s.heap pid (atView t deps j r) e pd arm := by
    obtain ⟨z,en,hr,ref,get,_,look,frozen⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    cases hp.symm.trans look
    exact ⟨z,hr,get,outer,frozen outer.live,input.sat⟩
  refine ⟨Nat.le_trans (Nat.le_of_eq ((mapM_inv proj.values).1.trans List.length_zipIdx)) len,?_,?_,?_⟩
  · intro j r ty atR atT
    have lt : j < arm.valTypes.length := by
      rw [← List.length_zipIdx (l := arm.valTypes),← (mapM_inv proj.values).1]; exact (List.getElem?_eq_some_iff.mp atT).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,step⟩ := proj.atIndex gv
    cases get.symm.trans atT
    obtain ⟨z,hr,slot,av⟩ := atSlot _ _ atR
    exact ⟨z,hr,Phi.project rel av wf ok gv slot step rfl⟩
  · intro z mem
    exact Phi.witnesses rel input.sat ok proj.witnesses z mem
  rw [proj.caps,eq]; exact ⟨.empty,.nil,PCM.op_unit_left _⟩


theorem project {f : PackEntry} (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (ok : validArm env pd arm = true)
    (inp : Input p g s t a.toActivation pd arm k ps pv slots deps owner x f rest)
    (names : extend x.names q = some Δ)
    (run : projectArm env arm ps q deps owner = some (vals,zeros,caps)) :
    Prefix p g s t a slots (enter a.inst f arm q) vals zeros caps rest ∧
    OutputsClosed Δ vals zeros caps := by
  obtain ⟨fr,wider,bind,_⟩ := SoundnessBranch.scope names
  have params := wider.pools (inp.names.symm ▸ inp.closed)
  rw [inp.names] at fr
  cases owner with
  | own =>
    obtain ⟨_,ren,run⟩ := option_bind_some run
    exact ⟨ownPrefix (armFacts ok).1 ok inp fr ren run,
      ownClosed ok (target (i := a.inst) fr bind params ren) run⟩
  | ro pool =>
    have cl : x.names.closedPoolRef pool = true := by rw [inp.names]; exact inp.transfer.2.1
    refine ⟨roPrefix wf (armFacts ok).1 ok inp fr run,?_⟩
    obtain ⟨vs,zs,rfl⟩ := roArmTypes_valid ok run (wider.pool cl) params
      (bind.names .pack) bind.pos
    exact ⟨fun _ m => (Bool.and_eq_true_iff.mp (allOk vs _ m)).1,
      fun _ m => (Bool.and_eq_true_iff.mp (allOk zs _ m)).1,fun _ m => nomatch m⟩

theorem memberZip {ds : List Nat} {v} (m : (d,v) ∈ ds.zip vals) :
    ∃ j : Nat, ds[j]? = some d ∧ vals[j]? = some v := by
  induction ds generalizing vals with
  | nil => cases m
  | cons r rs ih =>
    cases vals with
    | nil => cases m
    | cons t ts =>
      cases m with
      | head => exact ⟨0,rfl,rfl⟩
      | tail _ m =>
        obtain ⟨j,l,r⟩ := ih m
        exact ⟨j+1,l,r⟩

theorem zipAppend {ds zs : List Nat} (len : ds.length = vals.length) :
    (ds ++ zs).zip (vals ++ zeros) = ds.zip vals ++ zs.zip zeros := by
  induction ds generalizing vals with
  | nil => cases vals <;> first | rfl | cases len
  | cons d ds ih =>
    cases vals with
    | nil => cases len
    | cons v vs =>
      rw [List.cons_append,List.cons_append,List.zip_cons_cons,List.zip_cons_cons,
        List.cons_append,ih (Nat.succ.inj len)]

theorem unpack {ds zs : List Nat}
    (out : Prefix p g s t a slots i vals zeros caps rest)
    (len : ds.length = vals.length) (wlen : zs.length = zeros.length)
    (nd : ((ds ++ zs).zip (vals ++ zeros) |>.map Prod.fst).Nodup) :
    ∃ u, t.unpack slots ds zs = some u ∧
      Writes p g s.heap i t u ((ds ++ zs).zip (vals ++ zeros)) := by
  rw [zipAppend len] at nd ⊢
  have fst := List.map_fst_zip (l₁ := ds) (l₂ := vals) (Nat.le_of_eq len)
  have last := List.map_fst_zip (l₁ := zs) (l₂ := zeros) (Nat.le_of_eq wlen)
  have nd' := nd
  rw [List.map_append,fst,last] at nd'
  have len' : ds.length = (slots.take ds.length).length := by
    rw [List.length_take,Nat.min_eq_left (len.symm ▸ out.count)]
  obtain ⟨u,move⟩ := movesExist (t := t) len' (by
    intro r m
    obtain ⟨j,get⟩ := atIndex m
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    rw [← len'] at lt
    rw [List.getElem?_take_of_lt lt] at get
    rw [len] at lt
    obtain ⟨_,hr,_⟩ := out.values _ _ _ get (List.getElem?_eq_getElem lt)
    exact ⟨_,hr⟩)
  let v := zs.foldl (fun u d => u.set d .zeroSlot) u
  refine ⟨v,by rw [ThreadState.unpack,move]; rfl, Writes.append (u := u) ?_ ?_ nd⟩
  · have moved := SoundnessMemPack.Transfer.moved move (splitNodup nd').1
    refine ⟨moved.same,moved.cur,moved.acq,moved.rel,by rw [fst]; exact moved.keep,?_⟩
    intro d ty mem
    obtain ⟨j,atD,atT⟩ := memberZip mem
    obtain ⟨r,atR⟩ := sized atT out.count
    obtain ⟨z,hr,sat,vis⟩ := out.values _ _ _ atR atT
    have lt := (List.getElem?_eq_some_iff.mp atD).elim fun h _ => h
    obtain ⟨reg,view⟩ := (Port.moved move (splitNodup nd').1).2 j d r atD
      ((List.getElem?_take_of_lt lt).trans atR)
    refine ⟨z,reg.trans hr,sat,?_⟩
    rw [moved.cur,view]; exact vis
  have fill := SoundnessMemPack.Transfer.filled u zs .zeroSlot
  refine ⟨fill.same,fill.cur,fill.acq,fill.rel,by rw [last]; exact fill.keep,?_⟩
  intro d ty mem
  obtain ⟨atD,atT⟩ := List.of_mem_zip mem
  obtain ⟨sat,vis⟩ := out.witnesses ty atT
  refine ⟨_,(Port.filled u zs .zeroSlot).2.1 _ atD,sat,?_⟩
  have cur : v.curView = t.curView := fill.cur.trans (Port.moved move (splitNodup nd').1).1
  exact vis.mono (by rw [cur]; exact View.refl _) (by
    rw [ThreadState.effView,cur]; exact View.left _ _)


end Pack

theorem brOpenPack {ps pv tag slots tok specs}
    (h : Branch p types s c t env g a ft (.brOpenPack k ps pv tag slots tok specs) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨pd,get,run⟩ := option_bind_some h.run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨⟨deps,o,z⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
  obtain ⟨non,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
  have nonunit : pd.disc ≠ .unit := fun e => by rw [e] at non; cases non
  have decl := (index_packs h.idx k).symm.trans get
  obtain ⟨shape,valid⟩ := Static.pack_valid h.idx (checkedPacks h.idx h.wf.verified) get
  obtain ⟨en,arm,rest,input,tg,tagEq⟩ :=
    Pack.input (context h.toActive) decl nonunit shape inp
  have disc := Pack.discriminate input tg tagEq
  have armAt := (listGet_eq ..).symm.trans input.sat.arm
  have ok := valid _ (List.mem_of_getElem? armAt)
  obtain ⟨spec,atSpec⟩ := sized armAt (Nat.le_of_eq (Nat.beq_eq.mp len))
  obtain ⟨b,atB,step⟩ := (mapM_inv map).2 _ _ (zipIndex armAt atSpec)
  let bind := fun (args : List V × List V × List C) => do
    guard (spec.valDsts.length == args.1.length)
    armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders
  have norm : (Opening.projectArm env arm ps spec.binders deps o >>= bind) = some b := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨vals,zeros,caps⟩,proj,run⟩ := option_bind_some norm
  obtain ⟨_,check,bind⟩ := option_bind_some run
  obtain ⟨_,guarded,eq⟩ := option_bind_some bind; cases eq
  have left : spec.valDsts.length = vals.length := Nat.beq_eq.mp (passed check)
  obtain ⟨all,caplen⟩ := Bool.and_eq_true_iff.mp (passed guarded)
  have total := Nat.beq_eq.mp all
  rw [List.length_append,List.length_append,left] at total
  have base := spent h.toActive input.spent trivial input.rest
  obtain ⟨_,_,Δ,pick⟩ := h.pick base.wf ((listGet_eq ..).trans atB) rfl
  obtain ⟨out,closed⟩ := Pack.project (context h.toActive).heap.heap.geometry ok input pick.pos.names proj
  obtain ⟨u,unpack,wr⟩ := Pack.unpack out left (Nat.add_left_cancel total) pick.pos.nd
  obtain ⟨inner,res,sum⟩ := out.capabilities
  refine restore (ev := .branch en.armIdx) h base ?_ .branch pick ?_ wr ?_
    (List.map_snd_zip (Nat.le_of_eq (Nat.beq_eq.mp caplen).symm)) closed.capsOk res sum
  · rw [Conc.narrow,decl,Option.bind_eq_bind,Option.bind_some,disc,Option.bind_eq_bind,Option.bind_some,
      listGet_eq,atSpec,Option.bind_eq_bind,Option.bind_some,unpack]; rfl
  · have fr := (scope pick.pos.names).1
    have ns : x.names = a.ctx.names := input.names
    rw [ns] at fr ⊢
    exact (Opening.stable fr ..).symm
  intro kv m
  exact (List.mem_append.mp (List.of_mem_zip m).2).elim (closed.values _) (closed.witnesses _)


/-! The machine decodes a short image at offset zero. Visibility identifies
its bytes with the raw discriminant. Cell matches redistribute the covered
range, while pool matches preserve backing for each projected field. -/
namespace Match
open SoundnessMemPack.Transfer (Site site readCell poolLink singleton readSize)
variable {l off one cap idx : Nat} {ps : List PoolRef} {cl : ContainerLayout}
  {arm : ArmLayout} {lo hi : PosExpr} {owner : Owner PoolRef}

theorem image (ww : WordWidth) {bs : List UInt8} {n} (len : bs.length = n) :
    let b : AllocBlock := ⟨0,ww.byteWidth,bs.length,ww.byteWidth,bs.map some,false,false,true⟩
    let raw : RawHeap := {blocks := [b], nextLoc := 1}
    raw.readBytes 0 0 n = some bs := by
  intro b raw
  unfold RawHeap.readBytes
  rw [show raw.getBlock 0 = some b from rfl]
  dsimp [b]
  rw [ite_eq_left ⟨rfl,Nat.le_of_eq ((Nat.zero_add _).trans len.symm),List.length_map _⟩,List.drop_zero,List.take_of_length_le
    (by rw [List.length_map,len]; exact Nat.le_refl _)]
  exact RawHeap.collect_map bs

private theorem discBounds (lay : Verify.layout env cl = true) (nu : cl.disc ≠ .unit)
    (sel : listGet cl.arms idx = some arm) :
    let d := discRange env.wordWidth cl.disc 0
    0 < d.2 ∧ d.1 + d.2 ≤ cl.byteSize := by
  let d := discRange env.wordWidth cl.disc 0
  have pos : d.2 ≠ 0 := by
    unfold d
    cases eq : cl.disc with
    | unit => contradiction
    | tag _ w => exact Nat.ne_of_gt w.byteWidth_pos
    | nicheZero => exact Nat.ne_of_gt env.wordWidth.byteWidth_pos
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans sel)
  obtain ⟨_,_,_,_,per,til⟩ := geometry_sound (layout_arm lay
    ((listGet_eq cl.arms 0).trans (List.getElem?_eq_getElem (Nat.zero_lt_of_lt lt)))).1
  have bd := (til.bounds.2 d (per.subset (List.mem_append_right _ (List.mem_append_right _
    (by change d ∈ discPieces d; rw [discPieces,ite_eq_right pos]; exact .head _))))).2.2
  exact ⟨Nat.pos_of_ne_zero pos,bd⟩

theorem observe (indexEq : index p = some env) (lay : Verify.layout env cl = true) (nu : cl.disc ≠ .unit)
    (sel : listGet cl.arms idx = some arm) (ok : h.Consistent p.wordWidth)
    (seen : RangeVisible h ⟨l,off,off+cl.byteSize⟩ (t.effView r))
    (disc : h.raw.discArm p.wordWidth l off cl.disc = some idx) :
    let d := discRange p.wordWidth cl.disc 0
    ∃ bs, h.readBytesAtView (t.effView r) l (off+d.1) d.2 = some bs ∧
      Conc.discArm p.wordWidth cl.disc bs = some idx := by
  let d := discRange p.wordWidth cl.disc 0
  have bd := (discBounds lay nu sel).2
  rw [show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound indexEq).prog] at bd
  have read := seen.read ok (off := off+d.1) (n := d.2) (Nat.le_add_right ..)
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left bd _)
  dsimp only
  unfold d at read
  cases eq : cl.disc with
  | unit => contradiction
  | tag δ w =>
    rw [eq,RawHeap.discArm] at disc
    rw [eq] at read
    cases get : h.raw.readBytes l (off+δ) w.byteWidth <;> rw [get] at disc <;> try contradiction
    refine ⟨_,read.trans get,?_⟩
    rw [Conc.discArm,RawHeap.discArm,image p.wordWidth (readSize get)]
    exact disc
  | nicheZero δ =>
    rw [eq,RawHeap.discArm] at disc
    rw [eq] at read
    obtain ⟨bs,get,disc⟩ := option_bind_some disc
    refine ⟨_,read.trans get,?_⟩
    rw [Conc.discArm,RawHeap.discArm,image p.wordWidth (readSize get)]
    exact disc


open SoundnessEffect (Factor)

private theorem cellBytes {outer m}
    (rd : ByteRange.readWorld ⟨l,off,off+n⟩ i m = some outer)
    (fac : Factor outer w) (j) (low : off ≤ j) (high : j < off+n) :
    w.lookup (.slot l j) ≠ .empty := by
  apply SoundnessMemPack.readNe fac
  unfold ByteRange.readWorld at rd
  split at rd
  · rename_i eq
    rw [show off = off+n from Nat.beq_eq.mp eq] at low
    exact False.elim (Nat.not_lt_of_ge low high)
  cases eq : i.readMode m <;> rw [eq] at rd <;> cases rd
  rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]
  exact SoundnessMemPack.Phi.readMode eq

private theorem access (act : Active p types s c t env g a ft)
    (addr : readAddress t.expr = some r)
    (atR : Site p ft g s t a.toActivation r (.data k ps) owner lo hi l off cl.byteSize)
    (lay : Verify.layout env cl = true) (nu : cl.disc ≠ .unit)
    (sel : listGet cl.arms idx = some arm)
    (seen : RangeVisible s.heap ⟨l,off,off+cl.byteSize⟩ (t.effView r))
    (auth : (∀ j, off ≤ j → j < off+cl.byteSize → a.threadWorld.lookup (.slot l j) ≠ .empty) ∨
      ∃ pr dep cap, owner = .pool pr dep ∧ a.ctx.pool cap pr = true) :
    let d := discRange p.wordWidth cl.disc 0
    LocalAction s g c (.ordLoad l (off+d.1) d.2) := by
  let d := discRange p.wordWidth cl.disc 0
  obtain ⟨pos,bd⟩ := discBounds lay nu sel
  rw [show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound act.idx).prog] at bd pos
  have lower : off ≤ off+d.1 := Nat.le_add_right ..
  have upper : off+d.1+d.2 ≤ off+cl.byteSize := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left bd _
  have ctx := context act
  have below : l < s.heap.raw.nextLoc := by
    obtain ⟨z,hr,sat,_⟩ := act.act.regsSat _ _ atR.reg
    cases z <;> try contradiction
    have ptr := atR.ptr
    rw [ThreadState.ptr,hr] at ptr
    cases ptr
    obtain ⟨_,_,_,_,hb,_⟩ := sat
    exact SoundnessMemPack.below ctx.heap.heap.geometry hb
  refine .load ⟨?_,by intros; contradiction,by intros; contradiction,?_,?_,fun _ _ _ _ _ e => nomatch e⟩
  case refine_2 =>
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  case refine_3 =>
    rintro _ _ _ (⟨_,_,e⟩ | ⟨_,_,_,_,e⟩) <;> cases e
  intro _ _ _ eq
  cases eq
  refine ⟨pos,below,t,a,t.effView r,act.get,act.ghost,.inr ⟨r,addr,rfl⟩,
    ⟨fun j lo hi => seen.caught j (Nat.le_trans lower lo) (Nat.lt_of_lt_of_le hi upper)⟩,?_⟩
  intro j lo' hi'
  have low := Nat.le_trans lower lo'
  have high := Nat.lt_of_lt_of_le hi' upper
  rcases auth with direct | ⟨pr,dep,cap,rfl,ok⟩
  · exact .inl (direct j low high)
  obtain ⟨_,_,sum⟩ := option_bind_some act.prod
  have frame : Factor a.frameWorld a.threadWorld := ⟨_,sum⟩
  have has : ∃ m mode, a.ctx.cap cap = some (.poolCap pr m mode) := by
    unfold Ctx.pool at ok
    split at ok
    · cases of_decide_eq_true ok; exact ⟨_,_,by assumption⟩
    contradiction
  obtain ⟨m,mode,get⟩ := has
  obtain ⟨pid,id,live,_⟩ := ctx.act.linked _ _ get
  have held : a.threadWorld.lookup (.poolCap pid) ≠ .empty := by
    obtain ⟨_,res,fac⟩ := Phi.hidden (memCaps.mpr ⟨_,get⟩) ctx.act.resources
    cases res with
    | flat den =>
      obtain ⟨_,hit,run⟩ := option_bind_some den
      cases id.symm.trans hit
      obtain ⟨_,rd,eq⟩ := option_bind_some run
      cases eq
      apply SoundnessMemPack.readNe (fac.trans frame)
      rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]
      exact SoundnessMemPack.Phi.readMode rd
  obtain ⟨_,_,_,key,_,last,_,back⟩ := atR.visible
  cases key.symm.trans id
  cases last.symm.trans atR.last
  have ptr := back live
  rcases live with zero | ⟨pe,find,on⟩
  · obtain ⟨blk,hb,_,_,_,st,_⟩ := ptr.block
    subst pid
    exact .inr (.inl ⟨.inl held,blk,hb,st rfl⟩)
  have dyn := ptr.dynamic pe find on
  cases md : pe.mode <;> rw [md] at dyn
  · exact .inr (.inr (.inl ⟨pid,pe,held,find,on,
      .inl ⟨md,by rw [dyn.1 j low high]; intro e; cases e⟩⟩))
  rename_i sync
  rcases dyn.2.1 j low high with st | ⟨q,qe,path,found,alive,owned⟩
  · exact .inr (.inl ⟨.inr ⟨pid,pe,sync,held,find,on,md⟩,st⟩)
  have bytes : (qe.mode = .rw ∧ qe.rwBytes.lookup (.slot l j) ≠ .empty) ∨
      ((∃ z, qe.mode = .ro z) ∧ (qe.roOuter.lookup (.slot l j) ≠ .empty ∨
        ∃ e ∈ qe.roOwned, e.world.lookup (.slot l j) ≠ .empty)) := by
    rcases owned with ⟨rw,slot⟩ | ⟨w,mem,rd⟩
    · exact .inl ⟨rw,by rw [slot]; intro e; cases e⟩
    have ne : w.lookup (.slot l j) ≠ .empty := by intro e; rw [e] at rd; cases rd
    cases mode : qe.mode <;> rw [PoolEntry.worlds,mode] at mem
    · cases mem with
      | head => exact .inl ⟨rfl,ne⟩
      | tail _ bad => cases bad
    refine .inr ⟨⟨_,rfl⟩,?_⟩
    rcases List.mem_cons.mp mem with rfl | m
    · exact .inl ne
    obtain ⟨e,em,rfl⟩ := mem_map_elim m
    exact .inr ⟨e,em,ne⟩
  rcases (SoundnessMemPack.pathCap ctx path (.inr ⟨pe,find,on⟩)).2 with rfl | zero | cap
  · exact .inr (.inr (.inl ⟨_,_,held,found,alive,bytes⟩))
  · rw [zero,ctx.heap.loans.static] at found; cases found
  exact .inr (.inr (.inr ⟨_,_,_,_,_,held,find,on,md,path,cap,found,alive,bytes⟩))

theorem splitCell {cell m fs ds cs}
    (act : Active p types s c t env g a ft)
    (tk : a.ctx.take cap = some (.mem (.data k ps) cell lo hi (.read m),x))
    (get : env.layouts.get k = some cl)
    (adr : address env a.ctx r one = some ⟨.data k ps,.cell cell,lo,hi⟩)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.cell cell) lo hi l off cl.byteSize)
    (disc : s.heap.raw.discArm p.wordWidth l off cl.disc = some idx)
    (run : pieces env x k ps cell one (.read m) (some idx) fs ds = some cs)
    (res : Resource p g s.heap t.tid t.frameId t.curView a.inst
      (.mem (.data k ps) cell lo hi (.read m)) w) :
    Resources p g s.heap t.tid t.frameId t.curView a.inst cs w ∧
    ∀ v ∈ cs, v.closedIn a.ctx.names = true ∧ ordinary v := by
  obtain ⟨_,_,_,_,o,_,val,rfl⟩ := SoundnessPureGhost.parse_pieces act.idx (Entry.schema act) run
  cases Option.some.inj (get.symm.trans ((index_layouts act.idx _).trans (SoundnessPureGhost.LayoutOf.look o)))
  obtain ⟨_,_,sz,ptr⟩ := addressInv adr
  rw [Env.sizeOfElem,get] at sz
  cases sz
  unfold Ctx.val at val
  rw [(SoundnessMemPack.Transfer.EditOk.take tk trivial).vs] at val
  cases Option.some.inj (ptr.symm.trans val)
  refine ⟨?_,fun v mv => ⟨SoundnessPureGhost.arm_closed mv (act.act.capsClosed _ _ (Ctx.take_inv tk).1),?_⟩⟩
  · have source : SoundnessPureGhost.Resource p s g g.log t a
        (.mem (.data k ps) cell lo hi (.read m)) w := res
    obtain ⟨_,_,⟨br,resolved,live,_,_,align,ok,_⟩,mode⟩ := SoundnessPureGhost.mem_extent source
    cases Option.some.inj (br.symm.trans (atR.cell _ rfl))
    obtain ⟨qs,ids,eq⟩ := option_bind_some resolved
    cases eq
    rw [ElemTy.align?,(SoundnessPureGhost.LayoutOf.look o)] at align
    cases align
    have room : SoundnessPureGhost.Room s.heap.raw a.inst cl cell lo hi l off :=
      SoundnessPureGhost.Room.mk (byteRange_inv (atR.cell _ rfl)).1 atR.first atR.last live ok
    obtain ⟨_,flat⟩ := mode (Nat.lt_add_of_pos_right atR.pos)
    obtain ⟨inner,pay,join⟩ := (SoundnessPureGhost.parent_law o room ids flat).mp source
    cases pay with
    | data decl _ read _ fields =>
      cases Option.some.inj ((SoundnessPureGhost.LayoutOf.look o).symm.trans decl)
      cases Option.some.inj (disc.symm.trans read)
      rename_i sel
      cases Option.some.inj ((SoundnessPureGhost.LayoutOf.get o).symm.trans sel)
      exact (SoundnessPureGhost.arm_law o room ids flat).mpr ⟨.inr (.inr disc),inner,fields,join⟩
  have ord := (SoundnessPureGhost.arm_ordinary mv).1
  cases v <;> first | trivial | cases ord


theorem cell {cell m} {ss : List MatchArmSpec}
    (h : Branch p types s c t env g a ft (.brMatch k r one cap (.cell ss)) es x ls)
    (adr : address env a.ctx r one = some ⟨.data k ps,.cell cell,lo,hi⟩)
    (get : env.layouts.get k = some cl) (nu : cl.disc ≠ .unit)
    (tk : a.ctx.take cap = some (.mem (.data k ps) cell lo hi (.read m),x))
    (len : ss.length = cl.arms.length)
    (map : ss.zipIdx.mapM (fun (b,j) => do
      let cs ← pieces env x k ps cell one (.read m) (some j) b.outFields b.outPads
      armOf [] [] (b.outTag::(b.outFields ++ b.outPads)) cs) = some ls) :
    Witness p types mmio ext limit s env g c := by
  have ctx := context h.toActive
  have lay := Static.layout_of_get h.idx ctx.schema get
  have decl := (index_layouts h.idx _).symm.trans get
  obtain ⟨l,off,n,atR⟩ := site ctx adr
  have size := atR.size
  rw [ElemTy.byteSize?,decl] at size
  cases size
  obtain ⟨old,rest,res,tail,op⟩ := extractCap tk h.act.resources
  obtain ⟨_,_,sum⟩ := option_bind_some h.prod
  have seen := (WorldVisible.factor op (WorldVisible.factor sum h.thread.views.readable.toWorldVisible).1).1
  obtain ⟨_,_,_,_,span,el,vis,bytes,outer⟩ := readCell atR seen res
  obtain ⟨_,_,eq⟩ := option_bind_some span.2.1
  cases eq
  cases el with
  | data look _ read sel _ =>
    cases Option.some.inj (decl.symm.trans look)
    rename_i idx arm inner
    obtain ⟨bs,rd,decode⟩ := observe (r := r) (t := t) h.idx lay nu sel ctx.heap.consistent
      (vis.mono (View.left _ _)) read
    obtain ⟨spec,atSpec⟩ := sized ((listGet_eq ..).symm.trans sel) (Nat.le_of_eq len.symm)
    obtain ⟨b,atB,step⟩ := (mapM_inv map).2 _ _ (SoundnessMemPack.zipAt atSpec)
    obtain ⟨cs,pieces,bind⟩ := option_bind_some step
    obtain ⟨_,guard,eq⟩ := option_bind_some bind
    cases eq
    have length := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (passed guard)).2
    have base := spent h.toActive (.inr ⟨cap,tk⟩) trivial tail
    obtain ⟨_,_,_,pick⟩ := h.pick base.wf ((listGet_eq ..).trans atB) rfl
    obtain ⟨bundle,closed⟩ := splitCell h.toActive tk get adr atR read pieces res
    let d := discRange p.wordWidth cl.disc 0
    have fac : Factor old a.threadWorld := (show Factor old a.frameWorld from ⟨_,op⟩).trans ⟨_,sum⟩
    have action := access h.toActive (by rw [h.expr]; rfl) atR lay nu sel (vis.mono (View.left _ _))
      (.inl (cellBytes bytes ((show Factor _ old from ⟨_,outer⟩).trans fac)))
    refine restore (ev := .ordLoad l (off+d.1) d.2) h base ?_ action pick (.refl ..)
      .nil (fun _ m => nomatch m) (List.map_snd_zip (Nat.le_of_eq length.symm)) ?_ bundle op
    · rw [Conc.narrow,Conc.matchArm,atR.table]
      dsimp only [Bind.bind,Option.bind]
      rw [show _root_.guard (k == k) = some () from by unfold _root_.guard; rw [ite_eq_left (show (k == k) = true from Nat.beq_eq.mpr rfl)]; rfl]
      dsimp only [Option.bind]
      rw [decl,atR.ptr]
      dsimp only [Option.bind]
      rw [rd]; dsimp only [Option.bind]; rw [decode]; dsimp only [Option.bind]
      rw [sel]; dsimp only [Option.bind]; rw [listGet_eq,atSpec]; rfl
    intro v m
    have inc := (scope pick.pos.names).2.1
    have names := (SoundnessMemPack.Transfer.EditOk.take tk trivial).names
    rw [names] at inc
    exact ⟨inc.cap (closed _ m).1,(closed _ m).2⟩


section Projection
variable {ps : List Nat} {cur : View} {f : FieldLayout}
private theorem fieldView
    (layout : p.schema.lookup? k = some cl) (read : h.raw.discArm p.wordWidth l off cl.disc = some idx)
    (sel : listGet cl.arms idx = some arm) (mem : f ∈ arm.fields)
    (pos : 0 < cl.byteSize)
    (vis : ElemRangeVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 cur false ⟨l,off,off+cl.byteSize⟩ (.data k ps) w) :
    ps.length = cl.poolArity ∧
    resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some (fieldElem ps f) ∧
    ∃ x, Factor x w ∧ ElemVisible p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
      0 0 cur false l (off+f.off) (fieldElem ps f) x := by
  generalize eq : off + cl.byteSize = stop at vis
  cases vis with
  | nil => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right pos) eq)
  | cons _ _ hd _ op =>
    cases hd with
    | data decl ar disc sa fields =>
      rw [layout] at decl; cases decl
      rw [read] at disc; cases disc
      rw [sel] at sa; cases sa
      obtain ⟨res,x,fac,ev⟩ := SoundnessMemPack.pickField mem fields
      exact ⟨ar,res,x,fac.trans ⟨_,op⟩,ev⟩

private theorem projectBacked {pid}
    (layout : p.schema.lookup? k = some cl) (read : h.raw.discArm p.wordWidth l off cl.disc = some idx)
    (sel : listGet cl.arms idx = some arm) (mem : f ∈ arm.fields)
    (pos : 0 < cl.byteSize) (size : (fieldElem ps f).byteSize? p.wordWidth p.schema = some n)
    (positive : 0 < n) (bound : f.off+n ≤ cl.byteSize)
    (live : LambekSpec.PoolLive g.pools pid)
    (old : PoolPtrBacked p h g.pools g.atoms g.log pid ⟨l,off,off+cl.byteSize⟩ (.data k ps) cur) :
    PoolPtrBacked p h g.pools g.atoms g.log pid ⟨l,off+f.off,off+f.off+n⟩ (fieldElem ps f) cur := by
  have witness : ∃ v w, ElemRangeVisible p h g.pools g.atoms g.log
      (OwnedEntry p h g.pools g.atoms g.log) 0 0 v false
      ⟨l,off,off+cl.byteSize⟩ (.data k ps) w := by
    rcases live with eq | ⟨pe,hp,alive⟩
    · exact ⟨_,_,(old.static eq).2.1⟩
    have d := old.dynamic pe hp alive
    cases mode : pe.mode <;> rw [mode] at d
    · exact ⟨_,_,d.2.2.1⟩
    obtain ⟨⟨w,vis,_⟩,_⟩ := d
    exact ⟨_,_,vis⟩
  obtain ⟨v,w,ev⟩ := witness
  obtain ⟨ar,res,_⟩ := fieldView layout read sel mem pos ev
  have endLe : off+f.off+n ≤ off+cl.byteSize := by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _
  refine subBacked old (Nat.le_add_right ..) (Nat.le_add_right ..) endLe
    (.field layout ar rfl read sel mem res size positive bound rfl)
    (fun cp => SoundnessMemPack.copyField cp layout (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel)) mem res) ?_
  intro v w vis
  obtain ⟨_,_,x,fac,elem⟩ := fieldView layout read sel mem pos vis
  refine ⟨x,fac,.cons size positive elem .nil (PCM.op_unit_right _),?_⟩
  intro cp _
  rw [SoundnessMemPack.copyCheck] at cp
  exact SoundnessMemPack.copyEmpty elem cp
end Projection


variable {pr : PoolRef} {dep : Bool}
abbrev Dest := (Nat × Nat) × FieldLayout

def project (l off r : Nat) (u : ThreadState) (x : Dest) :=
  u.field l off r x.1.1 x.1.2 x.2

def ports (env : Env) (ps : List PoolRef) (owner : Owner PoolRef) (lo : PosExpr) (x : Dest) := do
  let (a,b) ← fieldVals env ps owner lo x.2
  return [(x.1.1,a),(x.1.2,b)]

def Projects (p : Prog) (g : ConcGhost) (h : ViewHeap) (a : ThreadGhost) (t : ThreadState)
    (l off r : Nat) (xs : List Dest) (vs : ValPorts) :=
  (∀ kv ∈ vs, kv.2.closedIn a.ctx.names = true) ∧
  ∀ u : ThreadState, u.curView = t.curView → u.effView r = t.effView r →
    (vs.map Prod.fst).Nodup → r ∉ vs.map Prod.fst →
    Writes p g h a.inst u (xs.foldl (project l off r) u) vs

theorem field {x : Dest} (ctx : Context p types env ft g s t a.toActivation a.threadWorld)
    (get : env.layouts.get k = some cl)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.pool pr dep) lo hi l off cl.byteSize)
    (read : s.heap.raw.discArm p.wordWidth l off cl.disc = some idx) (sel : listGet cl.arms idx = some arm)
    (mem : x.2 ∈ arm.fields) (run : ports env ps (.pool pr dep) lo x = some vs) :
    Projects p g s.heap a t l off r [x] vs := by
  obtain ⟨⟨d,e⟩,f⟩ := x
  change f ∈ arm.fields at mem
  have lay := Static.layout_of_get ctx.index ctx.schema get
  obtain ⟨j,hf⟩ := atIndex mem
  obtain ⟨n,ok,positive,bound⟩ := fieldGeometry (layout_arm lay sel).1 ((listGet_eq _ j).trans hf)
  obtain ⟨al,ha,_,da,df⟩ := ok.aligned
  have size : env.sizeOfElem f.ty = some n := ok.size
  rw [index_alignOfElem ctx.index] at ha
  rw [index_sizeOfElem ctx.index] at size
  rw [index_layouts ctx.index] at get
  obtain ⟨_,vals,eq⟩ := option_bind_some run
  obtain ⟨_,sz,pair⟩ := option_bind_some vals
  dsimp only at sz
  rw [index_sizeOfElem ctx.index,fieldType,mapSize,size] at sz
  cases sz; cases pair; cases eq
  have hv := atR.reg
  obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp (ctx.act.valsClosed _ _ hv)
  obtain ⟨et,owner⟩ := Bool.and_eq_true_iff.mp pre
  have clo := (Bool.and_eq_true_iff.mp ends).1
  have range := Bool.and_eq_true_iff.mpr ⟨shiftClosed clo f.off,shiftClosed clo (f.off+n)⟩
  constructor
  · intro kv m
    cases m with
    | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closedField et f,owner⟩,range⟩
    | tail _ m => cases List.mem_singleton.mp m; exact range
  intro u cur eff nd _
  obtain ⟨z,hr,sat,vis⟩ := ctx.act.regsSat _ _ hv
  have ptr := atR.ptr
  rw [ThreadState.ptr,hr] at ptr
  cases z <;> try contradiction
  cases ptr
  obtain ⟨b,stop,_,_,hb,own,first,last,_,le,align,aligned,_⟩ := sat
  cases Option.some.inj (last.symm.trans atR.last)
  rw [ElemTy.align?,get] at align
  cases align
  have align' : (b.baseAddr + (off + f.off)) % al = 0 := by
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero da) (Nat.dvd_of_mod_eq_zero aligned))
      (Nat.dvd_of_mod_eq_zero df))
  have inBlock : off+f.off+n ≤ b.size := by
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left bound _) le
  have high := shiftPos first (f.off+n)
  rw [← Nat.add_assoc] at high
  have low := shiftPos first f.off
  have seen : ValVisible p s.heap g.pools g.atoms g.log a.inst t.curView (t.effView r)
      (.ptr (fieldType ps f) (.pool pr dep) (lo.shift f.off) (lo.shift (f.off+n))) (.ptr l (off+f.off)) := by
    obtain ⟨pid,_,_,hid,_,he,res,back⟩ := vis
    cases Option.some.inj (he.symm.trans atR.last)
    obtain ⟨qs,run,eq⟩ := option_bind_some res
    cases eq
    refine ⟨pid,off+f.off+n,_,hid,low,high,resolveField run f,?_⟩
    intro live
    exact projectBacked get read sel mem atR.pos ((mapSize ..).trans size) positive bound live (back live)
  have incl : (t.effView r).le (u.curView.join (u.deps.joinDeps [r])) := by
    rw [← eff]
    exact View.join_le (View.left _ _) (View.trans (View.left _ _) (View.right _ _))
  refine Writes.append (vs := [(d,.ptr (fieldType ps f) (.pool pr dep) (lo.shift f.off) (lo.shift (f.off+n)))])
    (ws := [(e,.isOne n (lo.shift f.off) (lo.shift (f.off+n)))])
    (Writes.attach (view := u.deps.joinDeps [r]) (bound := u.deps.joinDeps_bound [r])
      (z := .ptr l (off+f.off)) ⟨?_,seen.mono (by rw [cur]; exact View.refl _) incl⟩)
    (Writes.set (z := .zeroSlot) ⟨?_,trivial⟩) nd
  · exact ⟨b,off+f.off+n,al,n,hb,own,low,high,Nat.le_add_right ..,inBlock,(mapAlign ..).trans ha,
      align',(mapSize ..).trans size,positive,by rw [Nat.add_sub_cancel_left,Nat.mod_self]⟩
  exact ⟨off+f.off,low,by rw [Nat.mul_one]; exact high,positive,by
    rw [Nat.mul_one]; exact Nat.lt_of_le_of_lt inBlock (blockInfo ctx.heap.heap.geometry hb).2.1⟩


theorem fields {xs : List Dest} {rows : List ValPorts}
    (ctx : Context p types env ft g s t a.toActivation a.threadWorld)
    (get : env.layouts.get k = some cl)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.pool pr dep) lo hi l off cl.byteSize)
    (read : s.heap.raw.discArm p.wordWidth l off cl.disc = some idx) (sel : listGet cl.arms idx = some arm)
    (sub : ∀ x ∈ xs, x.2 ∈ arm.fields)
    (run : xs.mapM (ports env ps (.pool pr dep) lo) = some rows) :
    Projects p g s.heap a t l off r xs rows.flatten := by
  induction xs generalizing rows with
  | nil => cases run; exact ⟨(fun _ m => nomatch m),fun _ _ _ _ _ => .nil⟩
  | cons x xs ih =>
    rw [mapM_cons] at run
    obtain ⟨vs,head,run⟩ := option_bind_some run
    obtain ⟨ws,tail,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨cl,wr⟩ := field ctx get atR read sel (sub x (.head _)) head
    obtain ⟨cw,wt⟩ := ih (fun _ m => sub _ (.tail _ m)) tail
    rw [List.flatten_cons]
    refine ⟨fun _ m => (List.mem_append.mp m).elim (cl _) (cw _),?_⟩
    intro u cur eff nd fresh
    have nd' := splitNodup ((List.map_append ..) ▸ nd :
      (vs.map Prod.fst ++ ws.flatten.map Prod.fst).Nodup)
    rw [List.map_append] at fresh
    have left := fun m => fresh (List.mem_append_left _ m)
    have first := wr u cur eff nd'.1 left
    exact first.append (wt _ (first.cur.trans cur) ((first.outside _ left).2.trans eff) nd'.2.1
      (fun m => fresh (List.mem_append_right _ m))) nd

theorem poolRead (ctx : Context p types env ft g s t a.toActivation a.threadWorld)
    (decl : p.schema.lookup? k = some cl)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.pool pr dep) lo hi l off cl.byteSize)
    (ok : a.ctx.pool cap pr = true) :
    ∃ j arm, s.heap.raw.discArm p.wordWidth l off cl.disc = some j ∧ listGet cl.arms j = some arm ∧
      RangeVisible s.heap ⟨l,off,off+cl.byteSize⟩ (t.effView r) := by
  obtain ⟨pid,mode,id,live,atMode,wr⟩ := poolLink ctx ok
  obtain ⟨q,stop,et,key,_,last,res,back⟩ := atR.visible
  cases Option.some.inj (key.symm.trans id)
  cases Option.some.inj (last.symm.trans atR.last)
  obtain ⟨qs,_,eq⟩ := option_bind_some res
  cases eq
  have els := back live
  let v := if dep then t.effView r else t.curView
  have pair : ∃ w, ElemRangeVisible p s.heap g.pools g.atoms g.log
      (OwnedEntry p s.heap g.pools g.atoms g.log) 0 0 v false
      ⟨l,off,off+cl.byteSize⟩ (.data k qs) w ∧
      RangeVisible s.heap ⟨l,off,off+cl.byteSize⟩ v := by
    rcases live with eq|⟨pe,get,alive⟩
    · exact ⟨_,(els.static eq).2⟩
    have dyn := els.dynamic pe get alive
    cases m : pe.mode <;> rw [m] at dyn
    · have eq : mode = .rw := by
        rcases atMode with ⟨zero,_⟩|⟨pe',get',e⟩
        · rw [zero,ctx.heap.loans.static] at get; cases get
        cases get.symm.trans get'
        exact e.symm.trans m
      have le : pe.lastWriteView.le (if dep then t.effView r else t.curView) := by
        apply View.trans (wr eq pe get)
        split
        · exact View.left _ _
        exact View.refl _
      rw [View.le_iff_join_eq.mp le] at dyn
      exact ⟨_,dyn.2.2⟩
    obtain ⟨⟨b,vis,_⟩,_,seen⟩ := dyn
    exact ⟨b,vis,seen⟩
  obtain ⟨_,els,vis⟩ := pair
  have size : (ElemTy.data k qs).byteSize? p.wordWidth p.schema = some cl.byteSize := by
    rw [ElemTy.byteSize?,decl]; rfl
  cases SoundnessMemPack.Transfer.singleton size atR.pos rfl els with
  | data look _ read sel _ =>
    cases Option.some.inj (decl.symm.trans look)
    exact ⟨_,_,read,sel,vis.mono (by unfold v; split; exact View.refl _; exact View.left _ _)⟩


theorem pool {ss : List (List (Nat × Nat))}
    (h : Branch p types s c t env g a ft (.brMatch k r one cap (.pool ss)) es a.ctx ls)
    (adr : address env a.ctx r one = some ⟨.data k ps,.pool pr dep,lo,hi⟩)
    (get : env.layouts.get k = some cl) (nu : cl.disc ≠ .unit)
    (ok : a.ctx.pool cap pr = true) (len : ss.length = cl.arms.length)
    (map : (ss.zip cl.arms).mapM (fun (ds,b) => do
      guard (ds.length == b.fields.length)
      let rows ← (ds.zip b.fields).mapM (ports env ps (.pool pr dep) lo)
      return {vs := rows.flatten : Arm}) = some ls) :
    Witness p types mmio ext limit s env g c := by
  have ctx := context h.toActive
  have lay := Static.layout_of_get h.idx ctx.schema get
  have decl := (index_layouts h.idx _).symm.trans get
  obtain ⟨l,off,n,atR⟩ := site ctx adr
  have size := atR.size
  rw [ElemTy.byteSize?,decl] at size
  cases size
  obtain ⟨j,arm,read,sel,seen⟩ := poolRead ctx decl atR ok
  obtain ⟨bs,rd,decode⟩ := observe h.idx lay nu sel ctx.heap.consistent seen read
  have armAt := (listGet_eq ..).symm.trans sel
  obtain ⟨ds,atD⟩ := sized armAt (Nat.le_of_eq len.symm)
  obtain ⟨b,atB,step⟩ := (mapM_inv map).2 _ _ (zipIndex atD armAt)
  obtain ⟨_,gd,step⟩ := option_bind_some step
  obtain ⟨rows,proj,eq⟩ := option_bind_some step
  cases eq
  obtain ⟨_,_,_,pick⟩ := h.pick h.act.context ((listGet_eq ..).trans atB) rfl
  obtain ⟨vc,wr⟩ := fields ctx get atR read sel (fun _ m => (List.of_mem_zip m).2) proj
  have cl' := fun kv m => (scope pick.pos.names).2.1.val (vc kv m)
  have blank := (pick.pos.put cl' (fun _ m => nomatch m)).2.blank
  have fresh := fun m => (by have eq := blank r m; rw [atR.reg] at eq; contradiction : False)
  let d := discRange p.wordWidth cl.disc 0
  have action := access h.toActive (by rw [h.expr]; rfl) atR lay nu sel seen (.inr ⟨pr,dep,cap,rfl,ok⟩)
  refine finish (ev := .ordLoad l (off+d.1) d.2) h (start h.toActive) ?_ action pick (.refl ..)
    (wr t rfl rfl pick.pos.nd fresh) cl' rfl
  rw [Conc.narrow,Conc.matchArm,atR.table]
  dsimp only [Bind.bind,Option.bind]
  rw [show guard (k == k) = some () from by unfold guard; rw [ite_eq_left (show (k == k) = true from Nat.beq_eq.mpr rfl)]; rfl]
  dsimp only [Option.bind]
  rw [decl,atR.ptr]
  dsimp only [Option.bind]
  rw [rd]; dsimp only [Option.bind]; rw [decode]; dsimp only [Option.bind]
  rw [sel]; dsimp only [Option.bind]; rw [listGet_eq,atD]; dsimp only [Option.bind]
  rw [gd]; rfl
end Match

theorem brMatch {one cap ss}
    (h : Branch p types s c t env g a ft (.brMatch k r one cap ss) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨_,adr,run⟩ := option_bind_some h.run
  split at run <;> try contradiction
  rename_i id ps owner lo hi
  obtain ⟨cl,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,after⟩ := option_bind_some run
  obtain ⟨eq,nu⟩ := Bool.and_eq_true_iff.mp (passed gd)
  cases Nat.beq_eq.mp eq
  have non : cl.disc ≠ .unit := fun e => by rw [e] at nu; cases nu
  have run := after
  cases owner <;> cases ss <;> dsimp only at run <;> try contradiction
  · obtain ⟨v,capEq,rest⟩ := option_bind_some run
    cases v <;> try cases rest
    rename_i m
    have run := rest
    obtain ⟨_,take,run⟩ := option_bind_some run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
    obtain ⟨_,map,out⟩ := option_bind_some run
    cases out
    cases m <;> try contradiction
    exact Match.cell h adr get non (Ctx.useC_iff.mp take) (Nat.beq_eq.mp len) map
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨_,map,eq⟩ := option_bind_some run
  cases eq
  exact Match.pool h adr get non ok (Nat.beq_eq.mp len) map


/-! Allocation adds a base token and an uninitialized slot range. Only the
successful arm changes the heap. The dynamic alignment can exceed the
alignment promised by the verifier. -/
namespace Alloc
variable {addr al minA l : Nat}

-- Work with the fuel used by Nat.bitwise so that unrolling uses only reduction.
private def count (x : (_ : Nat) ×' Nat) : Nat := PSigma.casesOn (motive := fun _ => Nat) x fun n _ => n

private def bits (fuel n m : Nat) (lt : n < fuel) :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) count (fun x =>
    PSigma.casesOn (motive := fun x => ((y : (_ : Nat) ×' Nat) → count y < count x → Nat) → Nat)
      x fun a b rec =>
        if nz : a = 0 then 0 else if _ : b = 0 then 0 else
        let r := rec ⟨a/2,b/2⟩ (Nat.div_lt_self (Nat.pos_of_ne_zero nz) (by decide : 1 < 2))
        if _ : decide (a%2 = 1) && decide (b%2 = 1) then r+r+1 else r+r)
    fuel ⟨n,m⟩ lt

private theorem leading {fuel x y i : Nat} (lt : x < fuel)
    (hx : x / 2^i = 1) (hy : y / 2^i = 1) : bits fuel x y lt ≠ 0 := by
  induction i generalizing x y fuel with
  | zero =>
    rw [Nat.pow_zero,Nat.div_one] at hx hy
    subst x y
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ fuel => exact Nat.succ_ne_zero _
  | succ i ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ fuel =>
      have nx : x ≠ 0 := by intro eq; rw [eq,Nat.zero_div] at hx; contradiction
      have ny : y ≠ 0 := by intro eq; rw [eq,Nat.zero_div] at hy; contradiction
      rw [Nat.pow_succ,Nat.mul_comm,← Nat.div_div_eq_div_mul] at hx hy
      have sub := ih (Nat.lt_of_lt_of_le (Nat.div_lt_self (Nat.pos_of_ne_zero nx) (by decide))
        (Nat.le_of_lt_succ lt)) hx hy
      change (if nx : x = 0 then 0 else if _ : y = 0 then 0 else
        let r := bits fuel (x/2) (y/2) (Nat.lt_of_lt_of_le
          (Nat.div_lt_self (Nat.pos_of_ne_zero nx) (by decide)) (Nat.le_of_lt_succ lt))
        if _ : decide (x%2 = 1) && decide (y%2 = 1) then r+r+1 else r+r) ≠ 0
      rw [dite_eq_right nx,dite_eq_right ny]
      split
      · exact Nat.succ_ne_zero _
      intro h
      exact sub (Nat.eq_zero_of_add_eq_zero_right h)

theorem power (ok : pow2 n = true) : n = 2^n.log2 := by
  obtain ⟨nz,and⟩ := Bool.and_eq_true_iff.mp ok
  have ne : n ≠ 0 := fun h => by rw [h] at nz; contradiction
  apply Nat.le_antisymm _ (Nat.log2_self_le ne)
  by_cases le : n ≤ 2^n.log2
  · exact le
  have top (x : Nat) (lo : 2^n.log2 ≤ x) (hi : x ≤ n) : x / 2^n.log2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.one_mul]; exact lo
    rw [Nat.mul_comm,← Nat.pow_succ]; exact Nat.lt_of_le_of_lt hi Nat.lt_log2_self
  have fuel : n < WellFounded.Nat.eager (n+1) := by unfold WellFounded.Nat.eager; split <;> exact Nat.lt_succ_self _
  exact False.elim (leading fuel (top n (Nat.log2_self_le ne) (Nat.le_refl _))
    (top (n-1) (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge le)) (Nat.sub_le ..))
    (by have mask : (n &&& (n-1)) = 0 := Nat.beq_eq.mp and
        change Nat.bitwise Bool.and n (n-1) = 0 at mask
        delta Nat.bitwise Nat.bitwise._unary WellFounded.Nat.fix at mask
        exact mask))

theorem divides (small : pow2 minA = true) (big : pow2 al = true) (le : minA ≤ al) :
    minA ∣ al := by
  rw [power small,power big] at le ⊢
  apply Nat.pow_dvd_pow
  exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge le (Nat.pow_lt_pow_of_lt (by decide) h)


open ReleaseFrame
variable {h' : ViewHeap} {small large : WorldPerm} {v : View}

structure Block (ww : WordWidth) (s : ConcState) (addr n al l : Nat) (h : ViewHeap) : Prop where
  alloc : s.heap.allocBlock ww addr n al false = some (l,h)
  fresh : s.heap.raw.getBlock l = none
  key : l = s.heap.raw.nextLoc
  found : h.raw.getBlock l = some ⟨l,addr,n,al,List.replicate n none,false,false,true⟩
  positive : 0 < al
  aligned : addr % al = 0
  small : addr+n < ww.maxAddr
  consistent : h.Consistent ww
  same : h = {s.heap with raw := h.raw}
  water : Conc.highWater h.raw 0 ≤ max s.nextAddr (addr+n)


theorem reserve (ctx : Context p types env ft g s t a.toActivation a.threadWorld)
    (alloc : s.heap.allocBlock p.wordWidth addr n al false = some (l,h)) : Block p.wordWidth s addr n al l h := by
  have run : s.heap.raw.allocBlock p.wordWidth addr n al false = some (l,h.raw) := ViewHeap.projectRawHeap_allocBlock alloc
  obtain ⟨fresh,key,_,get⟩ := RawHeap.alloc_fresh run
  have same : h = {s.heap with raw := h.raw} := by
    rw [ViewHeap.allocBlock,run] at alloc
    exact (congrArg Prod.snd (Option.some.inj alloc)).symm
  refine ⟨alloc,fresh,key,get,?_,?_,?_,ViewHeap.allocBlock_consistent ctx.heap.consistent alloc,same,?_⟩
  all_goals
    generalize h.raw = raw at run ⊢
    unfold RawHeap.allocBlock at run
    split at run <;> try contradiction
    rename_i good
  · exact good.2.2.1
  · exact good.2.2.2.1
  · exact good.2.2.2.2.1
  cases run
  apply SoundnessMemPack.highBound (Nat.zero_le _)
  intro b mem
  cases mem with
  | head => exact Nat.le_max_right ..
  | tail _ m =>
    exact Nat.le_trans ((SoundnessMemPack.high 0).2 b m) (Nat.le_trans ctx.heap.water (Nat.le_max_left ..))

theorem Block.edit {addr n al} (res : Block ww s addr n al l h') : BlockEdit ww s.heap h' l := by
  have alloc : s.heap.raw.allocBlock ww addr n al false = some (l,h'.raw) :=
    ViewHeap.projectRawHeap_allocBlock res.alloc
  have other (k : Loc) (ne : k ≠ l) : h'.raw.getBlock k = s.heap.raw.getBlock k := by
    generalize h'.raw = r at alloc ⊢
    unfold RawHeap.allocBlock at alloc
    split at alloc <;> try contradiction
    cases alloc
    change (if s.heap.raw.nextLoc = k then some (AllocBlock.mk s.heap.raw.nextLoc addr n al
      (List.replicate n none) false false true) else s.heap.raw.getBlock k) = _
    rw [ite_eq_right (Ne.symm ne)]
  refine ⟨res.same,res.consistent,other,?_,?_,?_,?_⟩
  · intro k b get
    have ne : k ≠ l := by
      intro key; subst k; cases res.fresh.symm.trans get
    exact ⟨b,(other k ne).trans get,rfl⟩
  · intro b get; cases res.fresh.symm.trans get
  all_goals
    generalize h'.raw = r at alloc ⊢
    unfold RawHeap.allocBlock at alloc
    split at alloc <;> cases alloc
    rfl

theorem reservedList (res : Block ww s addr n al l h') (ok : Listed s.heap.raw = true) :
    Listed h'.raw = true := by
  have alloc : s.heap.raw.allocBlock ww addr n al false = some (l,h'.raw) :=
    ViewHeap.projectRawHeap_allocBlock res.alloc
  generalize h'.raw = r at alloc ⊢
  unfold RawHeap.allocBlock at alloc
  split at alloc <;> cases alloc
  exact ok

theorem readable (e : Expand l n false small large)
    (res : Block ww s addr n al l h) (wf : s.heap.Consistent ww)
    (seen : BytesVisible s.heap small v) : BytesVisible h large v := by
  have zero (i) : s.heap.maxTs l i = 0 := by
    have ne (m) (mem : m ∈ s.heap.msgs) : m.loc ≠ l :=
      Nat.ne_of_lt (by rw [res.key]; exact (wf.targets m mem).1)
    unfold ViewHeap.maxTs ViewHeap.maxView
    generalize s.heap.msgs = ms at ne ⊢
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [historyView_cons,View.get_join,ih (fun _ z => ne _ (.tail _ z)),
        MemMsg.stamp,View.get_range_out (by intro j _ _ hit; cases hit; exact ne m (.head _) rfl)]
      rfl
  intro k i rd
  have caught : h.maxTs k i ≤ v.get (k,i) := by
    rw [res.same]
    change s.heap.maxTs k i ≤ _
    by_cases eq : k = l
    · subst k; rw [zero]; exact Nat.zero_le _
    rw [e.outside _ (by intro hit; cases hit; exact eq rfl)] at rd
    exact (seen k i rd).1
  refine ⟨caught,ViewHeap.readBytesAtView_of_caughtUp res.consistent ?_⟩
  intro j lo hi; cases Nat.le_antisymm lo (Nat.le_of_lt_succ hi); exact caught


theorem extendHeap (f : ReleaseFrame.Frame p g s.heap h l) (e : Expand l n false small large)
    (res : Block p.wordWidth s addr n al l h) (old : HeapSat p s.heap.raw small) :
    HeapSat p h.raw large := by
  have avoid := Avoid.fresh old res.fresh
  have listed := reservedList res (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old.statics).1).2
  refine ⟨res.consistent.geometry,f.statics old.statics listed,?_,?_,?_,?_,
    fun v => by rw [e.outside (.feat v) (by intro h; cases h)]; exact old.featImm v⟩
  · intro k i has
    by_cases eq : k = l ∧ i < n
    · obtain ⟨rfl,lt⟩ := eq
      exact ⟨_,res.found,rfl,lt,fun bad => nomatch bad⟩
    rw [e.other _ (by intro a; cases a) (by
      intro j lt hit; cases hit; exact eq ⟨rfl,lt⟩)] at has ⊢
    obtain ⟨b,get,rest⟩ := old.slots _ _ has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ (.slot i))
    exact ⟨b,(f.other ne).trans get,rest⟩
  · intro k has
    by_cases ne : k = l
    · subst k; exact ⟨_,res.found,rfl,rfl,rfl⟩
    rw [e.outside _ (by intro hit; cases hit; exact ne rfl)] at has
    obtain ⟨b,get,rest⟩ := old.bases _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  · intro k has
    rw [e.other (.stackFrame k) (by intro a; cases a) (fun _ _ bad => nomatch bad)] at has
    have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ .stack)
    obtain ⟨b,get,rest⟩ := old.stacks _ has
    exact ⟨b,(f.other ne).trans get,rest⟩
  intro pid k i has
  rw [e.ticket] at has ⊢
  have ne : k ≠ l := by intro eq; subst k; exact has (avoid _ (.ticket pid i))
  obtain ⟨b,get,rest⟩ := old.tickets _ _ _ has
  exact ⟨b,(f.other ne).trans get,rest⟩

theorem fits {small big w m : WorldPerm} (e : Expand l n false small big)
    (avoid : Avoid l w) (sum : PCM.op small m = some w) : ∃ v, PCM.op big m = some v := by
  obtain ⟨mid,fst,snd⟩ := e
  obtain ⟨v,a,sl,root⟩ := avoid.expand n false
  obtain ⟨_,eq,rest⟩ := PCM.op_assoc_left sum sl
  cases fst.symm.trans eq
  obtain ⟨_,eq,rest⟩ := PCM.op_assoc_left rest root
  cases snd.symm.trans eq
  exact ⟨v,rest⟩


/-- Keep the specific ghost used in the allocation frame argument. -/
private theorem threads {s' : ConcState} {g' : ConcGhost}
    (act : Active p types s c t env g a ft)
    (log : g'.log = g.log) (ids : s'.nextTid = s.nextTid)
    (inc : s.heap.maxView.le s'.heap.maxView)
    (others : ∀ k, k ≠ c.tid → s'.threads.find? k = s.threads.find? k ∧
      g'.threads.find? k = g.threads.find? k)
    (here : ∀ l, PackLogExt g'.log l → g'.ThreadAt p types env s' l c.tid)
    (frame : ∀ l, PackLogExt g'.log l → ∀ k, k ≠ c.tid → ∀ v b,
      s.threads.find? k = some v → g.threads.find? k = some b →
      ThreadWf p types env s l g.pools g.atoms v b →
      ConcStateWf.FrameTransport p env s s' g g' l v b) :
    ∀ l, PackLogExt g'.log l → ∀ k, g'.ThreadAt p types env s' l k := by
  intro l le k
  by_cases eq : k = c.tid
  · subst k; exact here l le
  have prior := act.valid.threads l (log ▸ le) k
  unfold ConcGhost.ThreadAt at prior ⊢
  rw [(others k eq).1,(others k eq).2]
  cases ht : s.threads.find? k <;> cases ga : g.threads.find? k <;> rw [ht,ga] at prior
  · exact .none
  · cases prior
  · cases prior
  cases prior with
  | some pair =>
    obtain ⟨id,lt,wf,hm⟩ := pair
    have tr := frame l le k eq _ _ ht ga wf
    refine .some ⟨id,by rw [ids]; exact lt,ConcStateWf.FrameTransport.thread tr inc wf,?_⟩
    intro live
    exact ⟨tr.handles live _ (.inl rfl) (hm live).1,
      fun f m => tr.handles live _ (.inr ⟨f,m,rfl⟩) ((hm live).2 f m)⟩

theorem commit (act : Active p types s c t env g a ft)
    (res : Block p.wordWidth s addr n al l h)
    (fr : ReleaseFrame.Frame p g s.heap h l) (avoid : Avoid l g.globalWorld)
    (run : Conc.transition p ft mmio ext limit s t c =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},u,.alloc l addr n false))
    (pick : Pick env a.func ft es a.ctx 0 b y e Δ)
    (post : After p types env ft {s with heap := h} g a u y i fw)
    (same : Same {t with expr := e} u)
    (cur : u.curView = t.curView) (acq : u.acqView = t.acqView) (rel : u.relView = t.relView)
    (exp : Expand l n false a.frameWorld fw) : Witness p types mmio ext limit s env g c := by
  obtain ⟨th,tw,gw,prod,st,sg,sep⟩ := SoundnessMemPack.Transfer.repartition (Expand l n false)
    Expand.frame act.valid.separated act.ghost act.prod exp (fun _ sum => fits exp avoid sum)
  let d := {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let g' := SoundnessMemPack.Transfer.revise g c.tid d tw gw
  have done := same.done.trans act.live
  have live := same.joined.trans act.unjoined
  have get : g'.threads.find? c.tid = some d := SoundnessMemPack.Transfer.revise_same act.ghost
  have transport (v) : HandleMatches env s g.threads v →
      HandleMatches env (SoundnessControl.install s c.tid u) g'.threads v := by
    intro hm
    exact SoundnessControl.Frame.revise_handles act.ghost (show d.rootRet = a.rootRet from rfl) live hm
  have maxEq : h.maxView = s.heap.maxView := by rw [fr.same]; rfl
  have old := act.thread.views
  have ty : types.get u.funcId = some ft := same.fid.symm ▸ act.ty
  have fac := SoundnessEffect.thread_fac act.valid act.ghost
  let s' := SoundnessControl.install {s with heap := h,nextAddr := max s.nextAddr (addr+n)} c.tid u
  have other : ∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k :=
    fun _ ne => SoundnessMemPack.Transfer.revise_ne ne
  suffices ok : ConcGhost.Valid p types s' env g' by
    refine ⟨s',_,g',act.run run,memoryStep act ok rfl done rfl get other rfl
      (fun k _ miss => st.outside k (res.key.symm ▸ miss))
      (fun k _ miss => sg.outside k (res.key.symm ▸ miss))
      (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) ?_ ?_⟩
    · refine ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,
        ?_,?_,fun _ _ _ _ _ e => nomatch e⟩
      · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
      · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
    have raw : s.heap.raw.allocBlock p.wordWidth addr n al false = some (l,h.raw) :=
      ViewHeap.projectRawHeap_allocBlock res.alloc
    have msgs : h.msgs = s.heap.msgs := by rw [res.same]
    refine ⟨?_,Nat.le_refl _,packLogExt_refl _,res.consistent.ordered,
      .inr (.inl ⟨l,addr,n,al,false,rfl,raw,msgs⟩)⟩
    change s.heap.raw.nextLoc ≤ h.raw.nextLoc
    rw [(RawHeap.alloc_fresh raw).2.2.1,res.key]
    exact Nat.le_succ _
  refine ⟨act.valid.history,sep d rfl,?_,?_,threads act rfl rfl
    (by change s.heap.maxView.le h.maxView; rw [maxEq]; exact View.refl _)
    (fun k ne => ⟨SortedMap.find?_insert_ne _ _ ne,other k ne⟩) ?_ ?_⟩
  · have msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs := by
      rw [fr.same]; exact fun _ m _ => m
    exact SoundnessMemPack.Transfer.revise_witness act.get act.ghost
      (show t.curView.le u.curView by rw [cur]; exact View.refl _) msgs st.atomic.mpr act.valid.atomicWitness
  · intro log ext hist
    have heap := act.valid.heap log ext hist
    have keys : FreshKeys s.nextTid s.threads gw := by
      apply heap.toFreshKeys.change
      intro k hk
      exact sg.outside k (by intro hit; cases hit <;> cases hk)
    refine fr.heap act.idx heap (keys.insert act.get same.nextFrame) (extendHeap fr sg res heap.heap)
      (fun v => sg.outside (.feat v) (by intro h; cases h))
      (sg.loans.mp heap.loans) sg.atomic.mpr ?_ (Nat.le_max_left ..) res.water
    intro j v obj hit; rw [avoid _ (.slot j)] at hit; cases hit
  · intro log le
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? _) _
    rw [SortedMap.find?_insert_same,get]
    refine .some ⟨same.id.trans act.tid,act.bound,⟨?_,?_,SoundnessControl.Frame.extendBody ?_ le⟩,
      fun _ => ⟨transport _ post.hm,fun f m => transport _ (act.saved f m)⟩⟩
    · change ViewWf h u th
      refine ⟨by rw [rel,cur]; exact old.release,by rw [cur,acq]; exact old.current,
        by rw [acq,maxEq]; exact old.acquire,?_⟩
      rw [cur]; exact readable st res fr.wf old.readable
    · rw [same.calls,same.stack,same.used]; exact act.thread.used
    change ThreadBodyWf p types env _ _ g.pools g.atoms u d
    unfold ThreadBodyWf
    rw [done]
    refine ⟨live,post.act,⟨ft,ty,same.expr.symm ▸ pick.trace,same.expr.symm ▸ pick.check⟩,?_,?_,post.ret,prod⟩
    · intro ft' hit; cases ty.symm.trans hit; exact post.ctrl
    rw [same.calls]
    exact fr.saved (t := t) same.id cur acq act.frames (fun _ m =>
      avoid.factor (SoundnessEffect.Factor.frame fac act.prod
        (.tail _ (mem_map_of_mem (fun f : FrameGhost => f.frameWorld) m))))
  intro log _ k _ j ag _ ga wf
  have peer := SoundnessEffect.thread_fac act.valid ga
  have sub (a : Activation) (mem : a = ag.toActivation ∨ ∃ z ∈ ag.saved, a = z.toActivation)
      (on : j.completed = none) : Avoid l a.frameWorld := by
    have body := wf.body
    rw [ThreadBodyWf,on] at body
    apply avoid.factor
    apply SoundnessEffect.Factor.frame peer body.2.2.2.2.2.2
    rcases mem with rfl | ⟨z,m,rfl⟩
    · exact .head _
    exact .tail _ (mem_map_of_mem (fun a : FrameGhost => a.frameWorld) m)
  refine ⟨fun _ _ seen => fr.bytes seen,fun _ _ _ _ _ _ _ _ z => ⟨fr.value z.1,fr.visible z.2⟩,
    fun on a m _ cs => fr.caps cs (sub a m on),fun _ _ _ _ _ _ old => fr.linked old,
    fun _ _ _ => transport _,?_⟩
  intro vs endV openJ z
  exact (fr.kept avoid).returns z (by rw [SoundnessMemPack.Transfer.returnFactor wf endV openJ]; exact peer)


variable {cell low high len ptr ar mem base : Nat}

def success (minA cell low high len ptr ar mem base : Nat) : Arm := {
  q := {cells := [cell],pos := [low,high]}
  vs := [(len,.len 1 (.var low) (.var high)),(ptr,.ptr byte (.cell cell) (.var low) (.var high)),
    (ar,.align cell (.var low) minA)]
  cs := [(mem,.mem byte cell (.var low) (.var high) .uninit),(base,.base cell (.var low) (.var high))] }

theorem result
    (act : Active p types s c t env g a ft)
    (pick : Pick env a.func ft es a.ctx 0 (success minA cell low high len ptr ar mem base) y e Δ)
    (res : Block p.wordWidth s addr n al l h)
    (fr : ReleaseFrame.Frame p g s.heap h l) (avoid : Avoid l a.frameWorld)
    (pos : 0 < n) (pow : pow2 minA = true) (dv : minA ∣ al)
    (exp : Expand l n false a.frameWorld fw) :
    After p types env ft {s with heap := h} g a (stackRegs t len ptr ar l n) y
      (stackInst a.inst cell low high l n) fw := by
  have pre := start act
  have old := fr.caps pre.caps.resources avoid
  have pre' : Base p types env ft {s with heap := h} g a t a.ctx a.inst a.frameWorld := by
    refine ⟨pre.func,pre.wf,pre.vc,pre.cc,?_,⟨old,Caps.link old,pre.caps.handles⟩,
      pre.stack,pre.ty,pre.ctrl,pre.ret⟩
    intro k v get
    obtain ⟨z,reg,sat,vis⟩ := pre.regs k v get
    exact ⟨z,reg,fr.value sat,fr.visible vis⟩
  have fresh : a.ctx.fresh {cells := [cell],pos := [low,high]} = some {a.ctx with names := Δ} := by
    have ns : extend a.ctx.names {cells := [cell],pos := [low,high]} = some Δ := pick.pos.names
    rw [Ctx.fresh,ns]; rfl
  obtain ⟨st,id,first,last,closed,cl,ch⟩ := stackFresh (l := l) fresh a.inst n
  let i := stackInst a.inst cell low high l n
  have range := rangeEq id first last (Nat.zero_le _)
  have live : ByteRange.live ⟨l,0,n⟩ h.raw := ⟨_,res.found,fun _ => rfl,Nat.zero_le _,Nat.le_refl _⟩
  have owner : Resource p g h t.tid t.frameId t.curView i (.base cell (.var low) (.var high))
      (Root l false) := by
    refine .flat ?_ ⟨_,_,range,res.found,rfl,rfl,rfl,pos,rfl,rfl⟩ trivial trivial
    change (i.evalNom .cell cell).map WorldPerm.basePerm = some (Root l false)
    unfold i
    rw [id]; rfl
  have bytes : Resource p g h t.tid t.frameId t.curView i
      (.mem byte cell (.var low) (.var high) .uninit) (slotRange l 0 n .uninit) := by
    refine .flat ?_ ⟨_,byte.mapPool (fun _ => 0),range,rfl,live,1,1,rfl,
      ⟨_,res.found,Nat.zero_lt_one,Nat.mod_one _⟩,rfl,Nat.zero_lt_one,Nat.mod_one _⟩ trivial trivial
    rw [denoteFlatCap,range]
    · dsimp only [Bind.bind,Option.bind,ByteRange.flatWorld]
      rw [ite_eq_right (fun bad : (0 == n) = true => Nat.ne_of_lt pos (Nat.beq_eq.mp bad))]; rfl
    · intros; contradiction
  obtain ⟨_,sl,root⟩ := exp
  obtain ⟨extra,pair,join⟩ := PCM.op_assoc_left sl root
  have bounds := Bool.and_eq_true_iff.mpr ⟨cl,ch⟩
  have cellBounds := Bool.and_eq_true_iff.mpr ⟨closed,bounds⟩
  have caps : Resources p g h t.tid t.frameId t.curView i
      ((success minA cell low high len ptr ar mem base).cs.map Prod.snd) extra :=
    .cons bytes (.cons owner .nil (PCM.op_unit_right _)) ((PCM.op_comm ..).trans pair)
  refine assemble pre' act.idx pick st ?_ ?_ ?_ ?_ ⟨caps,Caps.link caps,?_⟩ join
  · have bound := Nat.lt_of_le_of_lt (Nat.le_add_left n addr) res.small
    have num : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le bound p.wordWidth.maxAddr_le_u64)
    have positive : 0 < minA := Nat.pos_of_ne_zero fun eq => by rw [eq] at pow; contradiction
    have aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv (Nat.dvd_of_mod_eq_zero res.aligned))
    refine Writes.append (vs := [(len,.len 1 (.var low) (.var high))])
      (ws := [(ptr,.ptr byte (.cell cell) (.var low) (.var high)),(ar,.align cell (.var low) minA)])
      (Writes.set (z := .word (UInt64.ofNat n)) ⟨?_,trivial⟩)
      (Writes.append (vs := [(ptr,.ptr byte (.cell cell) (.var low) (.var high))])
        (ws := [(ar,.align cell (.var low) minA)])
        (Writes.set (z := .ptr l 0) ⟨?_,trivial⟩)
        (Writes.set (z := .zeroSlot) ⟨?_,trivial⟩) (List.nodup_cons.mp pick.pos.nd).2) pick.pos.nd
    · exact ⟨0,first,by rw [num,Nat.one_mul,Nat.zero_add]; exact last,Nat.zero_lt_one,
        by rw [num,Nat.one_mul,Nat.zero_add]; exact bound⟩
    · exact ⟨_,n,1,1,res.found,id,first,last,Nat.zero_le _,Nat.le_refl _,rfl,Nat.mod_one _,rfl,
        Nat.zero_lt_one,Nat.mod_one _⟩
    exact ⟨l,0,id,first,_,res.found,positive,aligned⟩
  · intro kv m
    cases m with
    | head => exact bounds
    | tail _ m =>
      cases m with
      | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,closed⟩,bounds⟩
      | tail _ m => cases List.mem_singleton.mp m; exact Bool.and_eq_true_iff.mpr ⟨closed,cl⟩
  · intro v m
    cases m with
    | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,cellBounds⟩,rfl⟩
    | tail _ m => cases List.mem_singleton.mp m; exact cellBounds
  all_goals
    intro v m
    cases m with
    | head => first | rfl | trivial
    | tail _ m => cases List.mem_singleton.mp m; first | rfl | trivial


theorem ok (act : Active p types s c t env g a ft)
    (pick : Pick env a.func ft es a.ctx 0 (success minA cell low high len ptr ar mem base) y e Δ)
    (alloc : s.heap.allocBlock p.wordWidth addr n al false = some (l,h))
    (pos : 0 < n) (pow : pow2 minA = true) (dv : minA ∣ al)
    (run : Conc.transition p ft mmio ext limit s t c =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},
        {stackRegs t len ptr ar l n with expr := e},.alloc l addr n false)) :
    Witness p types mmio ext limit s env g c := by
  have ctx := context act
  have res := reserve ctx alloc
  have avoid := Avoid.fresh ctx.heap.heap res.fresh
  have fac := SoundnessEffect.thread_fac act.valid act.ghost
  have fresh := avoid.factor (SoundnessEffect.Factor.frame fac act.prod (.head _))
  obtain ⟨fw,exp⟩ := fresh.expand n false
  have fr : ReleaseFrame.Frame p g s.heap h l := by
    refine ⟨ctx.heap.consistent,res.edit,?_⟩
    intro pid pe get w mem
    obtain ⟨_,_,sum,_⟩ := ConcStateWf.pool_disjoint_world act.valid get mem
    exact (avoid.factor ⟨_,(PCM.op_comm ..).trans act.valid.separated.total⟩).factor ⟨_,sum⟩
  have post := result act pick res fr fresh pos pow dv exp
  exact commit act res fr avoid run pick ⟨post.act,post.ctrl,post.ret,post.hm⟩
    (by constructor <;> rfl) rfl rfl rfl exp
end Alloc

theorem brAllocCell {size ar minA cell low high len ptr al mem base}
    (h : Branch p types s c t env g a ft
      (.brAllocCell size ar minA cell low high len ptr al mem base) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨_,gd,run⟩ := option_bind_some h.run
  cases run
  obtain ⟨pre,word⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨pow,nz⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨w,get,sat,vis⟩ := h.act.regsSat _ _ (of_decide_eq_true word)
  cases w <;> try contradiction
  rename_i v
  obtain ⟨z,gs,pos,visible⟩ := h.act.regsSat _ _ (of_decide_eq_true nz)
  cases z <;> try contradiction
  rename_i n
  let addr := c.allocAddr.getD (paddedStackBytes s.nextAddr v.toNat)
  by_cases bad : (!c.allocSuccess || !pow2 v.toNat || decide (v.toNat < minA)) = true
  · refine empty (n := 1) h ?_ rfl
    rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ite_eq_left bad]; rfl
  have big : pow2 v.toNat = true := by
    cases eq : pow2 v.toNat
    · exact False.elim (bad (by rw [eq,Bool.not_false,Bool.or_true,Bool.true_or]))
    rfl
  have le : minA ≤ v.toNat := Nat.le_of_not_gt fun lt =>
    bad (by rw [decide_eq_true lt,Bool.or_true])
  cases alloc : s.heap.allocBlock p.wordWidth addr n.toNat v.toNat false with
  | none =>
    refine empty (n := 1) h ?_ rfl
    rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ite_eq_right bad]
    dsimp only
    rw [readNat gs,Option.bind_some,Conc.allocate,alloc]; rfl
  | some pair =>
    obtain ⟨l,h'⟩ := pair
    obtain ⟨_,e,_,pick⟩ := h.pick (n := 0)
      (b := Alloc.success minA cell low high len ptr al mem base) h.act.context rfl rfl
    apply Alloc.ok h.toActive pick alloc (Nat.pos_of_ne_zero pos.1) pow (Alloc.divides pow big le)
    refine transition (u := stackRegs t len ptr al l n.toNat) h.expr ?_ pick.hit
    rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ite_eq_right bad]
    dsimp only
    rw [readNat gs,Option.bind_some,Conc.allocate,alloc]; rfl


/-! On success the move list consumes the ordinary child arguments. A
fresh thread receives its own stack token and possibly a sync token.
The new handle in the parent names the child's filtered return contract. -/
namespace Spawn

variable {fn hv dst tok sync : Nat} {rs ks : List Nat} {σ : CallSubst} {cs : List C}
  {sig : FuncSig} {spent rest : WorldPerm}

def success (fn hv dst tok : Nat) (ks : List Nat) (σ : CallSubst) : Arm := {
  vs := [(dst,.threadId hv)], cs := [(tok,.threadHandle hv fn σ)],
  q := {handles := [hv]}, move := ks }

theorem moves {pre w : Ctx}
    (wf : CtxWf z) (blank : Space z b) (ext : Ctx.Extends x.arrays z.arrays)
    (floor : z.floor = x.floor)
    (old : ∀ i c, x.cap i = some c → pre.cap i = some c)
    (args : ∀ kv ∈ ks.zip cs, pre.cap kv.1 = some kv.2)
    (len : ks.length = cs.length)
    (run : ks.foldlM (fun u i => do return (← u.take i).2) z = some w) :
    ∃ y, x.consume ks cs = some y ∧ Space w b ∧ CtxWf w ∧
      w.names = z.names ∧ w.joins = z.joins ∧ w.loop = z.loop ∧ w.floor = z.floor ∧
      Ctx.Extends y.arrays w.arrays ∧ w.floor = y.floor := by
  induction ks generalizing cs x z with
  | nil =>
    cases cs <;> try contradiction
    cases run
    exact ⟨x,rfl,blank,wf,rfl,rfl,rfl,rfl,ext,floor⟩
  | cons i ks ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [List.foldlM_cons] at run
      obtain ⟨z',step,tail⟩ := option_bind_some run
      obtain ⟨⟨d,v⟩,tk,eq⟩ := option_bind_some step
      cases eq
      obtain ⟨hit,arr,vals,fl,_⟩ := Ctx.take_inv tk
      have atX : x.cap i = some d := by
        rw [Ctx.cap,floor,show z.cs.getD i none = x.cs.getD i none from ext.caps i] at hit
        exact hit
      cases Option.some.inj ((args (i,c) (.head _)).symm.trans (old i d atX))
      have existsTake : ∃ y, x.take i = some (c,y) := by
        rw [Ctx.take,atX]; exact ⟨_,rfl⟩
      obtain ⟨y,ty⟩ := existsTake
      have ex : Ctx.Extends y.arrays v.arrays := by
        obtain ⟨_,a',b',_⟩ := Ctx.take_inv ty
        unfold Ctx.arrays
        rw [arr,vals,a',b']
        exact ⟨ext.vs,by dsimp only; rw [Array.size_setIfInBounds,Array.size_setIfInBounds]; exact ext.cs,
          ext.vals,Verify.Ctx.edit_extends ext.caps ext.cs (Ctx.cap_bounds atX).2 none⟩
      have sp : Space v b := by
        rw [Space,vals,arr]
        refine ⟨blank.1,blank.2.1,?_⟩
        intro j m
        rw [Array.getElem?_setIfInBounds]
        split
        · rw [ite_eq_left (Ctx.cap_bounds hit).2]
        exact blank.2.2 _ m
      have fl' := fl.trans (floor.trans (Ctx.take_inv ty).2.2.2.1.symm)
      obtain ⟨w',con,sp',wf',names,js,lp,flw,ex',floor'⟩ :=
        ih (Ctx.take_wf wf tk) sp ex fl' (fun _ _ h => old _ _ (takeOld ty h))
          (fun _ m => args _ (.tail _ m)) (Nat.succ.inj len) tail
      obtain ⟨_,_,eq⟩ := option_bind_some tk
      cases eq
      refine ⟨w',?_,sp',wf',names,js,lp,flw,ex',floor'⟩
      obtain ⟨_,_,fold⟩ := option_bind_some con
      rw [Ctx.consume,guard,ite_eq_left (show ((i::ks).length == (c::cs).length) = true
        from Nat.beq_eq.mpr len)]
      dsimp only [Bind.bind,Option.bind,Pure.pure,List.zip_cons_cons]
      rw [List.foldlM_cons]
      exact (by rw [show x.useC i c = some y from Ctx.useC_iff.mpr ty]; exact fold)


theorem choose {w} (sel : Selected env f ft {x with calls := fn::x.calls}
      (success fn hv dst tok ks σ) w y e)
    (wf : CtxWf x) (len : ks.length = cs.length)
    (args : (ks.zip cs).all (fun (k,v) => x.has k v) = true) :
    ∃ z Δ, x.consume ks cs = some z ∧ PlaceAt z y (success fn hv dst tok ks σ) Δ := by
  have eq : w.toScope = x.toScope := sel.scope
  have ext : Ctx.Extends x.arrays w.arrays := sel.arrays
  obtain ⟨Δ,ns,act⟩ := option_bind_some sel.edge
  obtain ⟨u,move,act⟩ := option_bind_some act
  cases act
  let v := {w with names := Δ,undo := []}
  have before := ext.wf eq wf
  rw [eq] at ns
  have inc := (scope ns).2.2.2
  have wv : CtxWf v := by
    refine ⟨before.floor,before.count,before.top,?_⟩
    intro l h m
    have cl := before.closed l h m
    rw [eq] at cl
    exact ⟨inc.pos cl.1,inc.pos cl.2⟩
  have fl : v.floor = x.floor := show w.floor = x.floor from congrArg Scope.floor eq
  obtain ⟨z,con,sp,wz,nm,js,lp,fu,ex,fz⟩ :=
    moves (pre := x) (w := u) wv sel.space ext fl (fun _ _ => id)
      (fun _ m => of_decide_eq_true (allOk args _ m)) len move
  obtain ⟨_,names,joins,loop,_⟩ := SoundnessControl.Transfer.splitEdit con
  refine ⟨z,Δ,con,?_⟩
  rw [← show u.names = Δ from nm]
  exact placed sp
    (fun k m => (fu.trans fl).symm ▸ Nat.le_trans wf.floor (sel.lower k m)) wz
    (by rw [names,nm]; exact ns)
    (js.trans ((congrArg Scope.joins eq).trans joins.symm))
    (lp.trans ((congrArg Scope.loop eq).trans loop.symm)) ex.vals (ex.liveCaps fz)


def keep (c : C) := !decide (c = .effect .sync)
def filtered (cs : List C) := cs.filter keep
def strip (f : Func) : FuncSig :=
  {signature f with paramCaps := filtered (f.paramCaps.map Prod.snd),retCaps := filtered f.retCaps}

def Shape (cs : List C) (sync : Bool) :=
  cs.Perm (if sync then .effect .sync :: filtered cs else filtered cs)

theorem shape (cs : List C) : ∃ n, cs.length = (filtered cs).length + n ∧
    cs.Perm (List.replicate n (.effect .sync) ++ filtered cs) := by
  induction cs with
  | nil => exact ⟨0,rfl,.nil⟩
  | cons c cs ih =>
    obtain ⟨n,len,pr⟩ := ih
    by_cases eq : c = .effect .sync
    · subst c
      have drop : filtered (.effect .sync :: cs) = filtered cs := by
        rw [filtered,List.filter_cons,ite_eq_right (by decide)]; rfl
      refine ⟨n+1,by rw [drop,List.length_cons,len,Nat.add_assoc],?_⟩
      rw [drop,List.replicate_succ,List.cons_append]
      exact .cons _ pr
    have insert : filtered (c::cs) = c::filtered cs := by
      rw [filtered,List.filter_cons,ite_eq_left (by unfold keep; rw [decide_eq_false eq]; rfl)]; rfl
    refine ⟨n,by rw [insert,List.length_cons,List.length_cons,len,Nat.add_right_comm],?_⟩
    rw [insert]
    exact (List.Perm.cons c pr).trans List.perm_middle.symm

theorem singleSync (le : cs.length - (filtered cs).length ≤ 1) :
    ∃ b, Shape cs b := by
  obtain ⟨n,len,pr⟩ := shape cs
  rw [len,Nat.add_sub_cancel_left] at le
  cases n with
  | zero => exact ⟨false,pr⟩
  | succ n => cases Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ le); exact ⟨true,pr⟩

theorem child {fn} (act : Active p types s c t env g a ft)
    (ch : Verify.child env fn = some sig) :
    ∃ f, p.lookupFunc? fn = some f ∧ f.id = fn ∧ sig = strip f ∧
      (∃ b, Shape (f.paramCaps.map Prod.snd) b) ∧ (∃ b, Shape f.retCaps b) ∧
      ∀ v ∈ f.retVals, v.isDep = false := by
  obtain ⟨f,get,run⟩ := option_bind_some ch
  obtain ⟨_,gd,out⟩ := option_bind_some run
  cases out
  have look := (index_functions act.idx _).symm.trans get
  obtain ⟨pre,send⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨small,eq⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pre).1
  have bound := of_decide_eq_true small
  refine ⟨f,look,?_,rfl,singleSync bound,singleSync ?_,?_⟩
  · exact Nat.beq_eq.mp (List.find?_some (p := fun g : Func => g.id == fn) look)
  · exact Nat.le_trans (Nat.le_of_eq (Nat.beq_eq.mp eq).symm) bound
  intro v m
  have ok := allOk send v m
  exact Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp ok).1

def root (f : Func) (i : Inst) : RetSpec :=
  ⟨f.retVals,filtered f.retCaps,f.quant.existsQuant,i,true⟩

theorem refines {b} (ok : Shape f.retCaps b) (p : Prog) (i : Inst) :
    (RetSpec.ofFunc f i).Refines p (root f i) := by
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro H h log pools atoms tid frame cur vs effs w sat
  obtain ⟨j,ext,vals,cs,links,handles⟩ := sat
  have twice : (root f i).resources = filtered f.retCaps := by
    change (f.retCaps.filter keep).filter keep = _
    have double (xs : List C) : (xs.filter keep).filter keep = xs.filter keep := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons]; split
        · rename_i e; rw [List.filter_cons,ite_eq_left e,ih]
        exact ih
    exact double _
  have caps : CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur j
      (if b then .effect .sync :: filtered f.retCaps else filtered f.retCaps) w :=
    CapListVis_perm ok cs
  have strip : ∃ u, (u = w ∨ PCM.op u (.effectPerm .sync tid) = some w) ∧
      CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur j
        (filtered f.retCaps) u := by
    cases b with
    | false => exact ⟨w,.inl rfl,caps⟩
    | true =>
      cases caps with
      | cons hd tl op =>
        cases hd with
        | flat den _ _ _ =>
          cases den
          exact ⟨_,.inr ((PCM.op_comm ..).trans op),tl⟩
  obtain ⟨u,op,rest⟩ := strip
  refine ⟨u,op,j,ext,vals,?_⟩
  rw [twice]
  exact ⟨rest,fun _ m => links _ (List.mem_filter.mp m).1,
    fun _ m => handles _ (List.mem_filter.mp m).1⟩


variable {k : Nat} {hasSync : Bool} {cw : WorldPerm}

def Grant (k : Nat) (sync : Bool) (x y : WorldPerm) :=
  ∃ z, (if sync then PCM.op (.effectPerm .sync k) x = some z else z = x) ∧
    PCM.op (.stackTopPerm k 0) z = some y

theorem childCaps (act : Active p types s c t env g a ft)
    (ord : ∀ c ∈ cs, c.allowedInSig = true)
    (shape : Shape cs hasSync) (mint : Grant k hasSync spent cw)
    (input : Caps p g s.heap t.tid t.frameId t.curView i (filtered cs) spent (some (ChildAt env s g))) :
    Caps p g s.heap k 0 t.curView i (.stackTop 0 0 :: cs) cw (some (ChildAt env s g)) := by
  have move : ∀ c ∈ filtered cs, SoundnessControl.Transfer.Independent p.wordWidth t.tid t.frameId k 0 c := by
    intro c m inst
    obtain ⟨mem,keep⟩ := List.mem_filter.mp m
    have allowed := ord c mem
    cases c <;> first | rfl | cases allowed
    case mem ty _ _ _ mode => cases ty <;> cases mode <;> rfl
    case effect e => cases e <;> first | rfl | cases keep
  have moved := input.moveTo act.idx act.wf.verified move
  obtain ⟨z,op,top⟩ := mint
  have args : Caps p g s.heap k 0 t.curView i cs z (some (ChildAt env s g)) := by
    apply Caps.perm _ (List.Perm.symm shape)
    cases hasSync with
    | false => change z = spent at op; cases op; exact moved
    | true =>
      refine ⟨.cons (.flat rfl trivial trivial trivial) moved.resources op,?_,?_⟩
      · intro c m; cases m with
        | head => trivial
        | tail _ m => exact moved.linked _ m
      intro c m; cases m with
      | head => trivial
      | tail _ m => exact moved.handles _ m
  refine ⟨.cons (.flat rfl trivial trivial trivial) args.resources top,?_,?_⟩
  · intro c m; cases m with
    | head => trivial
    | tail _ m => exact args.linked _ m
  intro c m; cases m with
  | head => trivial
  | tail _ m => exact args.handles _ m

def kids (s : ConcState) (u : ThreadState) :=
  {s with threads := s.threads.insert s.nextTid u,nextTid := s.nextTid+1}

/-- The dependency flag is invariant under call substitution. Send
therefore allows us to discard the parent's pending register views. -/
theorem sentValues (p : Env) (x : Ctx) (ks : List Nat) (σ : CallSubst) (f : Func)
    (send : ((f.paramVals.map Prod.snd).map σ.substVal).all
      (fun v => v.isSend p.schema p.packs && protectedArg x ks v) = true) :
    ∀ r v, (r,v) ∈ f.paramVals → v.isDep = false := by
  intro r v mem
  have yes := (Bool.and_eq_true_iff.mp (allOk send (σ.substVal v)
    (List.mem_map.mpr ⟨v,List.mem_map.mpr ⟨(r,v),mem,rfl⟩,rfl⟩))).1
  have no : (σ.substVal v).isDep = false :=
    (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp yes).1
  cases v <;> try exact no
  case ptr _ owner _ _ => cases owner <;> exact no

structure Born (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState) (g : ConcGhost)
    (t u : ThreadState) (bg : ThreadGhost) (f : Func) (i : Inst) (cw : WorldPerm) : Prop where
  id : u.tid = s.nextTid
  next : u.nextFrameId = 1
  cur : u.curView = t.curView
  acq : u.acqView = t.curView
  rel : u.relView = .empty
  joined : u.joined = false
  used : u.stackUsed = hwStackBytes u.hwStack +
      (u.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * u.callStack.length
  world : bg.threadWorld = cw
  rootEq : bg.rootRet = root f i
  body : ThreadBodyWf p types env s g.log g.pools g.atoms u bg
  hm : HandleMatches env s g.threads bg.toActivation
  saved : bg.saved = []

theorem birth (act : Active p types s c t env g a ft)
    (lookup : p.lookupFunc? f.id = some f)
    (argv : Entry.Args p g s env t (strip f) i rs spent)
    (real : i.RealizesQuant f.quant)
    (shape : Shape (f.paramCaps.map Prod.snd) hasSync)
    (mint : Grant s.nextTid hasSync spent cw)
    (indep : ∀ r v, (r,v) ∈ f.paramVals → v.isDep = false)
    (out : ∃ b, Shape f.retCaps b) (dep : ∀ v ∈ f.retVals, v.isDep = false)
    (send : ∀ c ∈ filtered f.retCaps, c.isSend p.schema p.packs = true) (dst : Nat) :
    ∃ u bg, Conc.spawn p s t f.id rs dst = some (kids s u,t.number dst s.nextTid,.spawn s.nextTid) ∧
      Born p types env s g t u bg f i cw := by
  obtain ⟨ft',x,get,entry,agreement,trace,run⟩ := verifyProg_entry_agrees act.wf.verified
    act.wf.collected act.idx (List.mem_of_find?_eq_some lookup)
  obtain ⟨nd,wf,joins,loop,vals,vc,cc,inc,key,perm⟩ := Entry.context entry
  have valid := (signatures act.idx act.wf.verified).1 f.id f ((index_functions act.idx _).trans lookup)
  obtain ⟨_,_,_,ok,_⟩ := SoundnessControl.Transfer.sigInfo valid
  have ord : ∀ c ∈ f.paramCaps.map Prod.snd, c.allowedInSig = true := fun _ m => (ok _ m).1
  have cap := (childCaps act ord shape mint argv.caps).perm (perms perm).symm
  obtain ⟨zs,read,ok⟩ := argv.read
  obtain ⟨len,held⟩ := Entry.bind (s := s) (g := g) (rs := rs) (t := t) (i := i) nd ok
  let u : ThreadState := {
    tid := s.nextTid,funcId := f.id,expr := f.body,
    regs := Output.writes .empty (f.paramVals.map Prod.fst) zs,
    storeView := .empty, storeBound := View.bot _, curView := t.curView,acqView := t.curView,deps := .empty}
  let bg : ThreadGhost := ⟨⟨f,x,i,cw⟩,root f i,[],.empty,cw⟩
  refine ⟨u,bg,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,?_,(handles act.idx).mpr cap.handles,rfl⟩
  · rw [Conc.spawn,lookup,read]
    dsimp only [Bind.bind,Option.bind]
    rw [Conc.startThread,Output.bindVals _ len]; rfl
  · change 0 = 0 + 0 + callFrameOverhead p.wordWidth * 0; rw [Nat.mul_zero]
  refine ⟨rfl,?_,⟨ft',get,trace,run⟩,?_,trivial,?_,PCM.op_unit_right _⟩
  · refine ⟨lookup,⟨ft',get,agreement⟩,wf,vc,cc,real,
      (fun r v hit => by
        have m := vals _ _ hit
        obtain ⟨z,get,sat,vis⟩ := held _ _ m
        exact ⟨z,get,sat,ValVisible.of_noDep (indep r v m) vis⟩),cap.resources,
      fun _ _ hit => cap.linked _ (memCaps.mpr ⟨_,hit⟩),?_,?_,?_⟩
    · intro l n sv hit
      cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
      | head => rfl
      | tail _ m => cases ord _ m
    · intro l c a b n m al prev next hit
      cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
      | tail _ m => cases ord _ m
    intro d loc n hit; cases d <;> cases hit
  · intro ft'' get'
    cases get.symm.trans get'
    exact .empty valid inc real joins loop
  obtain ⟨_,sh⟩ := out
  exact ⟨refines sh p i,fun eq => False.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt act.bound) eq),
    fun _ => ⟨rfl,dep,send⟩⟩


variable {bg : ThreadGhost}

def more (g : ConcGhost) (k : Nat) (bg : ThreadGhost) :=
  {g with threads := g.threads.insert k bg}

theorem fresh (ok : ConcGhost.Valid p types s env g) :
    s.threads.find? s.nextTid = none ∧ g.threads.find? s.nextTid = none := by
  have rel := ok.threads _ (packLogExt_refl _) s.nextTid
  unfold ConcGhost.ThreadAt at rel
  generalize s.threads.find? s.nextTid = v at rel ⊢
  generalize g.threads.find? s.nextTid = b at rel ⊢
  cases rel with
  | none => exact ⟨rfl,rfl⟩
  | some h => exact False.elim (Nat.lt_irrefl _ h.2.1)

theorem preserve {d} (ok : ConcGhost.Valid p types s env g)
    (hm : HandleMatches env s g.threads d) :
    HandleMatches env (kids s u) (more g s.nextTid bg).threads d := by
  intro k v fn σ cap
  obtain ⟨tid,t,a,sig,nom,hj,hg,live,ch,ret⟩ := hm _ _ _ _ cap
  have ne : tid ≠ s.nextTid := by intro e; subst tid; cases (fresh ok).1.symm.trans hj
  exact ⟨tid,t,a,sig,nom,(SortedMap.find?_insert_ne _ _ ne).trans hj,
    (SortedMap.find?_insert_ne _ _ ne).trans hg,live,ch,ret⟩

theorem wider {Γ Δ} (w : Opening.Wider Γ Δ) (h : NomScope.closedCallSubst Γ σ = true) :
    Δ.closedCallSubst σ = true := by
  have each {α : Type} {xs : List α} {P : α → Bool} (ok : ∀ a ∈ xs, P a = true) :
      xs.all P = true := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact Bool.and_eq_true_iff.mpr ⟨ok _ (.head _),ih (fun _ m => ok _ (.tail _ m))⟩
  simp only [NomScope.closedCallSubst,Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨cell,pools⟩,brands⟩,packs⟩,handles⟩,positions⟩,shares⟩ := h
  rw [w.shares]
  exact ⟨⟨⟨⟨⟨⟨each (fun z m => w.names (allOk cell z m)),
    each (fun z m => w.pool (allOk pools z m))⟩,
    each (fun z m => w.names (allOk brands z m))⟩,
    each (fun z m => w.names (allOk packs z m))⟩,
    each (fun z m => w.names (allOk handles z m))⟩,
    each (fun z m => w.pos (allOk positions z m))⟩,shares⟩

theorem parent (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i)
    (pick : Pick env a.func ft es x 0 (success f.id hv dst tok ks σ) y e Δ)
    (cut : Entry.Split p types s t env g a ft i x spent rest)
    (born : Born p types env s g t u bg f j cw)
    (ch : Verify.child env f.id = some (strip f)) (lookup : p.lookupFunc? f.id = some f)
    (ag : InstAgreesSubst i σ f.quant j) (closed : a.ctx.names.closedCallSubst σ = true)
    (small : s.nextTid < p.wordWidth.maxAddr)
    (op : PCM.op (.threadHandlePerm s.nextTid) rest = some fw) :
    After p types env ft (kids s u) (more g s.nextTid bg) a (t.number dst s.nextTid) y
      (i.setNom .handle hv s.nextTid) fw := by
  have base : Base p types env ft (kids s u) (more g s.nextTid bg) a t x i rest := by
    have old := cut.act
    refine ⟨old.func,old.context,old.valsClosed,old.capsClosed,old.regsSat,
      ⟨old.resources,Caps.link old.resources,?_⟩,old.stack,act.ty,cut.ctrl,ready.ret⟩
    exact (handles act.idx).mp (preserve act.valid cut.hm)
  obtain ⟨fr,wide,bind,_⟩ := scope pick.pos.names
  have old : x.names.closedCallSubst σ = true := cut.names.symm ▸ closed
  have name := bind.names .handle hv (.head _)
  have freshName : x.names.freshNom .handle hv = true := by
    unfold NomScope.freshNom
    cases eq : x.names.memNom .handle hv with
    | false => rfl
    | true => exact False.elim ((fr.names .handle).2 hv eq (.head _))
  have st := InstStable.set_fresh i s.nextTid freshName
  have id : (i.setNom .handle hv s.nextTid).evalNom .handle hv = some s.nextTid :=
    SortedMap.find?_insert_same ..
  refine assemble base act.idx pick st
    (Writes.set (z := .word (UInt64.ofNat s.nextTid)) ⟨?_,trivial⟩)
    (singleton name) (singleton (Bool.and_eq_true_iff.mpr ⟨name,wider wide old⟩))
    (singleton rfl) ⟨.cons (.flat ?_ trivial trivial trivial) .nil (PCM.op_unit_right _),
      singleton trivial,?_⟩ op
  · have eq : (UInt64.ofNat s.nextTid).toNat = s.nextTid := UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le small p.wordWidth.maxAddr_le_u64)
    refine ⟨?_,Nat.lt_of_le_of_lt (Nat.mod_le _ _) small⟩
    change _ = some (UInt64.ofNat s.nextTid).toNat
    rw [eq]; exact id
  · rw [denoteFlatCap,id]; rfl
  intro v m
  cases List.mem_singleton.mp m
  refine ⟨s.nextTid,f,j,id,lookup,st.keeps.subst old ag,u,bg,strip f,
    SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,born.joined,ch,?_⟩
  rw [born.rootEq]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩


open SoundnessControl.Frame (Fixed same_remove)
abbrev Unchanged := SoundnessControl.Frame.Same

theorem token {key : Key} (fresh : w.lookup key = .empty) :
    ∃ z, PCM.op (SortedFinMap.singleton key (.share .one)) w = some z := by
  have compat : PCM.Compat (SortedFinMap.singleton key (.share .one)) w := by
    refine SortedFinMap.compat_iff_lookup.mpr ?_
    intro k
    unfold PCM.Compat
    by_cases eq : k = key
    · rw [eq,fresh,SortedFinMap.lookup_singleton_eq]; rfl
    rw [SortedFinMap.lookup_singleton_ne eq,PCM.op_unit_left]; rfl
  unfold PCM.Compat at compat
  cases eq : PCM.op (SortedFinMap.singleton key (.share .one)) w with
  | none => rw [eq] at compat; cases compat
  | some z => exact ⟨_,rfl⟩

theorem other {key : Key} {z : WorldPerm}
    (add : PCM.op (SortedFinMap.singleton key (.share .one)) w = some z) (q : Key)
    (ne : q ≠ key) : z.lookup q = w.lookup q := by
  have eq := SortedFinMap.op_lookup add q
  rw [SortedFinMap.lookup_singleton_ne ne,PCM.op_unit_left] at eq
  exact Option.some.inj eq.symm

theorem grant (avail : w.lookup (.effect .sync k) = .empty)
    (free : w.lookup (.stackTop k 0) = .empty) (sync : Bool) :
    ∃ z, Grant k sync w z ∧ Unchanged k 1 w z ∧
      z.lookup (.threadHandle k) = w.lookup (.threadHandle k) := by
  have mid : ∃ v, (if sync then PCM.op (.effectPerm .sync k) w = some v else v = w) ∧
      Unchanged k 1 w v ∧ v.lookup (.stackTop k 0) = .empty ∧
      v.lookup (.threadHandle k) = w.lookup (.threadHandle k) := by
    cases sync with
    | false => exact ⟨w,rfl,fun _ _ => rfl,free,rfl⟩
    | true =>
      obtain ⟨z,op⟩ := token avail
      have fix := same_remove (tid := k) (n := 1) (key := .effect .sync k) (fun ne => ne rfl)
        ((PCM.op_comm ..).trans op)
      exact ⟨z,op,fun q h => (fix q h).symm,(other op _ (by intro eq; cases eq)).trans free,
        other op _ (by intro eq; cases eq)⟩
  obtain ⟨v,s,eq,fr,same⟩ := mid
  obtain ⟨z,op⟩ := token fr
  have fix := same_remove (tid := k) (n := 1) (key := .stackTop k 0)
    (fun h => Nat.not_succ_le_zero _ (h.resolve_left (fun ne => ne rfl))) ((PCM.op_comm ..).trans op)
  exact ⟨z,⟨v,s,op⟩,fun q h => (fix q h).symm.trans (eq q h),
    (other op _ (by intro e; cases e)).trans same⟩

theorem Grant.split {w' r} (gr : Grant k hasSync w w') (op : PCM.op spent r = some w) :
    ∃ cw, Grant k hasSync spent cw ∧ PCM.op cw r = some w' := by
  obtain ⟨z,mid,top⟩ := gr
  cases hasSync with
  | false =>
    change z = w at mid
    subst z
    obtain ⟨v,a,b⟩ := PCM.op_assoc_left op top
    exact ⟨v,⟨spent,rfl,a⟩,b⟩
  | true =>
    change PCM.op _ _ = some z at mid
    obtain ⟨u,a,b⟩ := PCM.op_assoc_left op mid
    obtain ⟨v,c,d⟩ := PCM.op_assoc_left b top
    exact ⟨v,⟨u,a,c⟩,d⟩

theorem Grant.lookup (gr : Grant k hasSync w cw) (key : Key)
    (stack : key ≠ .stackTop k 0) (sync : key ≠ .effect .sync k) :
    cw.lookup key = w.lookup key := by
  obtain ⟨z,mid,top⟩ := gr
  have eq := other top key stack
  cases hasSync with
  | false => change z = w at mid; subst z; exact eq
  | true => exact eq.trans (other mid key sync)

variable {tw gw th : WorldPerm} {d : ThreadGhost}

def revised (g : ConcGhost) (tid : Nat) (d : ThreadGhost) (tw gw : WorldPerm) :=
  SoundnessControl.Frame.revise g tid d tw gw

def spawned (g : ConcGhost) (tid k : Nat) (d bg : ThreadGhost) (tw gw : WorldPerm) :=
  more (revised g tid d tw gw) k bg

theorem insertProduct {ts : SortedMap Nat ThreadGhost} (noneAt : ts.find? k = none)
    (bg : ThreadGhost) :
    worldProduct ((ts.insert k bg).entries.map fun x => x.2.threadWorld) =
      worldProduct (bg.threadWorld :: ts.entries.map fun x => x.2.threadWorld) := by
  have miss (v) : (k,v) ∉ ts.entries := by
    intro m; cases noneAt.symm.trans ((SortedMap.find?_eq_some_iff_mem ..).mpr m)
  apply ConcStateWf.worldProduct_perm
  change ((SortedMap.insertList k bg ts.entries).map fun x => x.2.threadWorld).Perm _
  generalize ts.entries = xs at miss ⊢
  induction xs with
  | nil => exact .refl _
  | cons head xs ih =>
    obtain ⟨j,v⟩ := head
    rw [SortedMap.insertList]
    split
    · rw [List.map_cons,List.map_cons]
      exact (List.Perm.cons _ (ih (fun _ m => miss _ (.tail _ m)))).trans (.swap ..)
    split
    · exact .refl _
    rename_i a b
    cases (LinOrd.lt_trichotomy j k).resolve_left a |>.resolve_right b
    exact False.elim (miss v (.head _))


/-- Repartition the old thread world while retaining the saved frames in
the parent. Away from the fresh handle, stack and sync keys, the two
resulting permissions compose to the original permission. -/
structure Balance (s : ConcState) (g : ConcGhost) (tid : Nat) (a : ThreadGhost)
    (hasSync : Bool) (spent rest fw th cw tw gw : WorldPerm) : Prop where
  child : Grant s.nextTid hasSync spent cw
  parent : PCM.op (.threadHandlePerm s.nextTid) rest = some fw
  prod : worldProduct (fw :: a.saved.map (fun v => v.frameWorld)) = some th
  handle : th.lookup (.threadHandle s.nextTid) = .share .one
  split : ∀ key, Fixed s.nextTid 1 key →
    PCM.op (cw.lookup key) (th.lookup key) = some (a.threadWorld.lookup key)
  same : Unchanged s.nextTid 1 g.globalWorld gw
  sep : ∀ d bg : ThreadGhost, d.threadWorld = th → bg.threadWorld = cw →
    (spawned g tid s.nextTid d bg tw gw).Separated

theorem balance (act : Active p types s c t env g a ft) (hasSync : Bool)
    (split : PCM.op spent rest = some a.frameWorld) :
    ∃ fw th cw tw gw, Balance s g c.tid a hasSync spent rest fw th cw tw gw := by
  have sep := act.valid.separated
  obtain ⟨peers,joined,hole⟩ := SoundnessControl.Frame.thread_hole g.threads.sorted
    ((SortedMap.find?_eq_some_iff_mem ..).mp act.ghost) sep.threads
  obtain ⟨outside,pool,full⟩ := PCM.op_assoc_right joined sep.total
  obtain ⟨tail,frames,sum⟩ := option_bind_some act.prod
  obtain ⟨localW,retained,thread⟩ := PCM.op_assoc_right split sum
  obtain ⟨others,otherOp,global⟩ := PCM.op_assoc_right thread full
  have heap := act.valid.heap _ (packLogExt_refl _) act.valid.history
  obtain ⟨st,sy,ha⟩ := heap.freshTid s.nextTid (Nat.le_refl _)
  obtain ⟨mid,gr,eq,hand⟩ := grant sy (st 0) hasSync
  obtain ⟨cw,grantChild,partialOp⟩ := gr.split global
  obtain ⟨gw,add⟩ := token (hand.trans ha)
  obtain ⟨others',hp,cg⟩ := PCM.op_assoc_swap partialOp add
  obtain ⟨th,ht,parts⟩ := PCM.op_assoc_left otherOp hp
  obtain ⟨fw,hf,prod⟩ := PCM.op_assoc_left retained ht
  obtain ⟨together,pair,base⟩ := PCM.op_assoc_left parts cg
  obtain ⟨tw,tp,last⟩ := PCM.op_assoc_left pool base
  obtain ⟨parentAndPeers,parentPart,children⟩ := PCM.op_assoc_right pair tp
  have fix := same_remove (tid := s.nextTid) (n := 1) (key := .threadHandle s.nextTid)
    (fun ne => ne rfl) ((PCM.op_comm ..).trans add)
  refine ⟨fw,th,cw,tw,gw,grantChild,hf,?_,?_,?_,fun q h => (fix q h).symm.trans (eq q h),?_⟩
  · rw [worldProduct,frames]; exact prod
  · exact SoundnessMemPack.exclusiveAt ⟨_,ht⟩ Perm.exclusive_share_one
      (SortedFinMap.lookup_singleton_eq ..)
  · intro key fixed
    have stack : key ≠ .stackTop s.nextTid 0 := by
      intro h; subst key
      exact Nat.not_succ_le_zero _ (fixed.resolve_left (fun ne => ne rfl))
    rw [grantChild.lookup key stack (by intro h; subst key; exact fixed rfl),
      other ht key (by intro h; subst key; exact fixed rfl)]
    exact SortedFinMap.op_lookup thread _
  intro d bg dp db
  let rev := revised g c.tid d tw gw
  have absent : rev.threads.find? s.nextTid = none :=
    (SoundnessControl.Frame.revise_ne (Nat.ne_of_gt act.bound)).trans (fresh act.valid).2
  have peerEq : worldProduct rev.Components = some parentAndPeers :=
    (hole d).trans (dp.symm ▸ parentPart)
  refine ⟨(insertProduct absent bg).trans ?_,sep.pools,last⟩
  change (worldProduct rev.Components).bind (PCM.op bg.threadWorld) = _
  rw [peerEq,Option.bind_some,db]; exact children


variable {v : ThreadState} {s' : ConcState} {g' : ConcGhost}

structure Tables (s s' : ConcState) (g g' : ConcGhost) (tid : Nat)
    (u v : ThreadState) (bg d : ThreadGhost) : Prop where
  child : s'.threads.find? s.nextTid = some u
  childGhost : g'.threads.find? s.nextTid = some bg
  parent : s'.threads.find? tid = some v
  parentGhost : g'.threads.find? tid = some d
  peer : ∀ k, k ≠ s.nextTid → k ≠ tid →
    s'.threads.find? k = s.threads.find? k ∧ g'.threads.find? k = g.threads.find? k

theorem tables (act : Active p types s c t env g a ft) :
    Tables s (SoundnessControl.install (kids s u) c.tid v) g
      (spawned g c.tid s.nextTid d bg tw gw) c.tid u v bg d := by
  refine ⟨(SortedMap.find?_insert_ne _ _ (Nat.ne_of_gt act.bound)).trans
      (SortedMap.find?_insert_same ..),SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,
      (SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt act.bound)).trans
        (SoundnessControl.Frame.revise_same act.ghost),?_⟩
  intro k ne nk
  exact ⟨(SortedMap.find?_insert_ne _ _ nk).trans (SortedMap.find?_insert_ne _ _ ne),
    (SortedMap.find?_insert_ne _ _ ne).trans (SoundnessControl.Frame.revise_ne nk)⟩

theorem Tables.handles {b} (act : Active p types s c t env g a ft)
    (tab : Tables s s' g g' c.tid u v bg d)
    (live : v.joined = false) (same : d.rootRet = a.rootRet)
    (hm : HandleMatches env (kids s u) (more g s.nextTid bg).threads b) :
    HandleMatches env s' g'.threads b := by
  intro k n fn σ cap
  obtain ⟨tid,t',a',sig,nom,hj,hg,on,ch,ret⟩ := hm _ _ _ _ cap
  unfold kids at hj
  unfold more at hg
  dsimp only at hj hg
  by_cases eq : tid = s.nextTid
  · subst tid
    rw [SortedMap.find?_insert_same] at hj hg
    cases hj; cases hg
    exact ⟨_,_,_,_,nom,tab.child,tab.childGhost,on,ch,ret⟩
  rw [SortedMap.find?_insert_ne _ _ eq] at hj hg
  by_cases nk : tid = c.tid
  · subst tid
    cases act.ghost.symm.trans hg
    exact ⟨_,_,_,_,nom,tab.parent,tab.parentGhost,live,ch,by rw [same]; exact ret⟩
  obtain ⟨rt,rg⟩ := tab.peer tid eq nk
  exact ⟨_,_,_,_,nom,rt.trans hj,rg.trans hg,on,ch,ret⟩

theorem origin {x y : Perm} {d obj} (seen : PCM.op x y = some (.atomic d obj)) :
    (∃ d', x = .atomic d' obj) ∨ ∃ d', y = .atomic d' obj := by
  cases x
  · rw [Perm.op_empty_left] at seen; exact .inr ⟨d,Option.some.inj seen⟩
  · rw [Perm.exclusive_uninit _ _ seen] at seen; cases seen
  · obtain ⟨_,bad⟩ := perm_op_share_left seen; cases bad
  · obtain ⟨_,same⟩ := perm_op_atomic_left seen; cases same; exact .inl ⟨_,rfl⟩
  cases perm_op_imm_left seen

theorem Balance.seen (part : Balance s g c.tid a hasSync spent rest fw th cw tw gw)
    (act : Active p types s c t env g a ft) :
    BytesVisible s.heap cw t.curView ∧ BytesVisible s.heap th t.curView :=
  ⟨fun l o rd => act.thread.views.readable l o (LambekSpec.perm_op_keeps_slot (part.split (.slot l o) trivial) rd),
   fun l o rd => act.thread.views.readable l o (LambekSpec.perm_op_keeps_slot ((PCM.op_comm ..).trans (part.split (.slot l o) trivial)) rd)⟩

theorem Balance.witness (part : Balance s g c.tid a hasSync spent rest fw th cw tw gw)
    (act : Active p types s c t env g a ft)
    (tab : Tables s s' g g' c.tid u v bg d)
    (heap : s'.heap = s.heap) (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (uu : u.curView = t.curView) (vv : v.curView = t.curView)
    (uc : bg.threadWorld = cw) (vp : d.threadWorld = th) :
    g'.AtomicWitness s' := by
  intro k obj msg look mem matchesObj
  rw [heap] at mem
  rw [atoms] at look
  rcases act.valid.atomicWitness k obj msg look mem matchesObj with ⟨j,r,b,y,hv,hb,slot,ts,rel⟩ | loan
  · left
    by_cases eq : j = c.tid
    · subst j
      cases act.get.symm.trans hv
      cases act.ghost.symm.trans hb
      rcases origin ((part.split (.slot _ _) trivial).trans (congrArg some slot)) with ⟨q,h⟩|⟨q,h⟩
      · exact ⟨_,_,_,q,tab.child,tab.childGhost,by rw [uc]; exact h,uu.symm ▸ ts,uu.symm ▸ rel⟩
      exact ⟨_,_,_,q,tab.parent,tab.parentGhost,by rw [vp]; exact h,vv.symm ▸ ts,vv.symm ▸ rel⟩
    have ne : j ≠ s.nextTid := by intro e; subst j; cases (fresh act.valid).1.symm.trans hv
    obtain ⟨rt,rg⟩ := tab.peer _ ne eq
    exact ⟨j,r,b,y,rt.trans hv,rg.trans hb,slot,ts,rel⟩
  right; rw [pools]; exact loan

theorem Balance.freshKeys (part : Balance s g c.tid a hasSync spent rest fw th cw tw gw)
    (act : Active p types s c t env g a ft)
    (tab : Tables s s' g g' c.tid u v bg d)
    (count : s'.nextTid = s.nextTid+1) (next : u.nextFrameId = 1)
    (same : v.nextFrameId = t.nextFrameId) :
    FreshKeys s'.nextTid s'.threads gw := by
  have prior := act.valid.heap _ (packLogExt_refl _) act.valid.history
  constructor
  · intro j ge
    rw [count] at ge
    have ne := Nat.ne_of_gt ge
    obtain ⟨st,sy,ha⟩ := prior.freshTid j (Nat.le_of_lt ge)
    exact ⟨fun n => (part.same (.stackTop j n) (.inl ne)).trans (st n),
      (part.same (.effect .sync j) ne).trans sy,(part.same (.threadHandle j) ne).trans ha⟩
  intro j r n get ge
  by_cases eq : j = s.nextTid
  · subst j; cases tab.child.symm.trans get
    rw [next] at ge
    exact (part.same (.stackTop s.nextTid n) (.inr ge)).trans ((prior.freshTid _ (Nat.le_refl _)).1 n)
  rw [part.same (.stackTop j n) (.inl eq)]
  by_cases hit : j = c.tid
  · subst j; cases tab.parent.symm.trans get; rw [same] at ge
    exact prior.freshFrame _ _ _ act.get ge
  exact prior.freshFrame _ _ _ ((tab.peer _ eq hit).1.symm.trans get) ge


private theorem causalOfSplit {key : Key} {x y z : Perm}
    (op : PCM.op x y = some z) (atom : AtomicOrDead n key x) : AtomicOrDead n key z := by
  cases key <;> try exact False.elim atom
  case slot =>
    cases x <;> try exact False.elim atom
    obtain ⟨_,eq⟩ := perm_op_atomic_left op
    rw [eq]; exact atom
  case poolDead =>
    intro eq
    exact atom (SoundnessMemPack.permEmpty (op.trans (congrArg some eq)))

private theorem Balance.step (part : Balance s g c.tid a hasSync spent rest fw th cw tw gw)
    (act : Active p types s c t env g a ft)
    (tab : Tables s s' g g' c.tid u v bg d)
    (live : v.completed = none) (parent : d.threadWorld = th) (child : bg.threadWorld = cw)
    (clear : ∀ m, spent.lookup (.threadHandle m) = .empty)
    (status : s'.status = s.status) (heap : s'.heap = s.heap) (next : s'.nextTid = s.nextTid+1)
    (pools : g'.pools = g.pools) (log : g'.log = g.log) (global : g'.globalWorld = gw)
    (ok : ConcGhost.Valid p types s' env g') :
    GhostStep p types s env g c s' g' ⟨c.tid,.spawn s.nextTid⟩ := by
  have free (m) : cw.lookup (.threadHandle m) = .empty :=
    (part.child.lookup _ (by intro h; cases h) (by intro h; cases h)).trans (clear m)
  have kept (m) (ne : m ≠ s.nextTid) :
      d.threadWorld.lookup (.threadHandle m) = a.threadWorld.lookup (.threadHandle m) := by
    have split := part.split (.threadHandle m) ne
    rw [free,Perm.op_empty_left] at split
    rw [parent,Option.some.inj split]
  have same : Unchanged s.nextTid 1 g.globalWorld g'.globalWorld := global.symm ▸ part.same
  refine ⟨fun h => act.wf.status (status.symm.trans h),fun _ => ok,rfl,?_,
    fun h => (same (.effect .exit 0) trivial).trans h,?_,?_,?_,?_⟩
  · intro m ne ns _
    obtain ⟨st,gt⟩ := tab.peer m (fun e => ns (congrArg ConcAction.spawn e.symm)) ne
    exact ⟨gt,.inl st⟩
  · refine ⟨?_,(fun _ e => nomatch e),?_,fun ns => (ns s.nextTid rfl).elim⟩
    · intro k eq
      cases eq
      refine ⟨rfl,act.bound,(fresh act.valid).1,v,d,u,bg,tab.parent,tab.parentGhost,live,
        by rw [parent,part.handle],tab.child,tab.childGhost,?_,?_⟩
      · rw [child]; exact free
      intro a' get; cases act.ghost.symm.trans get
      exact kept
    intro m a' ns _ get held _
    cases act.ghost.symm.trans get
    exact ⟨v,d,tab.parent,tab.parentGhost,live,
      (kept m (fun e => ns (congrArg ConcAction.spawn e.symm))).trans held⟩
  · refine ⟨fun l b _ h => (same (.slot l b) trivial).trans h,
      fun pid h ne => (ne ((same (.poolDead pid) trivial).trans h)).elim,?_,?_,?_,?_,?_,?_,
      fun _ _ _ e => nomatch e⟩
    · intro key tr old
      rw [same key (by cases key <;> first | exact True.intro | cases tr)]
      exact old
    · intro tid tg key _ get atom
      have split := part.split key (by cases key <;> first | exact True.intro | cases atom)
      by_cases born : tid = s.nextTid
      · subst tid
        cases tab.childGhost.symm.trans get
        rw [child] at atom
        exact .inr (.inr ⟨rfl,a,act.ghost,causalOfSplit split atom⟩)
      by_cases actor : tid = c.tid
      · subst tid
        cases tab.parentGhost.symm.trans get
        rw [parent] at atom
        exact .inl ⟨a,act.ghost,causalOfSplit ((PCM.op_comm ..).trans split) atom⟩
      exact .inl ⟨tg,(tab.peer tid born actor).2.symm.trans get,atom⟩
    · intro pid pe w _ _ get mem atom
      exact .inl ⟨pe,w,by rw [← pools]; exact get,mem,atom⟩
    · intro a' key get tr held _
      cases act.ghost.symm.trans get
      by_cases empty : th.lookup key = .empty
      · have split := part.split key (SoundnessControl.Frame.fixedTracked tr)
        rw [empty,Perm.op_empty_right] at split
        exact .inr (.inl ⟨_,bg,rfl,tab.childGhost,by rw [child,Option.some.inj split]; exact held⟩)
      exact .inl ⟨d,tab.parentGhost,by rw [parent]; exact empty⟩
    all_goals
      intro pid pe w key get alive mem _ ne _
      exact .inl ⟨pe,by rw [pools]; exact get,alive,w,mem,ne⟩
  · refine ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,
      ?_,?_,fun _ _ _ _ _ e => nomatch e⟩
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
  exact ⟨by rw [heap]; exact Nat.le_refl _,by rw [next]; exact Nat.le_succ _,
    by rw [log]; exact packLogExt_refl _,by rw [heap]; exact (context act).heap.consistent.ordered,
    .inl ⟨by rw [heap],by rw [heap]⟩⟩

theorem Balance.commit {b}
    (part : Balance s g c.tid a hasSync spent rest fw th cw tw gw)
    (act : Active p types s c t env g a ft)
    (pick : Pick env a.func ft es x 0 b y e Δ)
    (born : Born p types env s g t u bg f j cw)
    (post : After p types env ft (kids s u) (more g s.nextTid bg) a (t.number dst s.nextTid) y i fw)
    (clear : ∀ m, spent.lookup (.threadHandle m) = .empty)
    (run : Conc.transition p ft mmio ext limit s t c =
      some (kids s u,{t.number dst s.nextTid with expr := e},.spawn s.nextTid)) :
    Witness p types mmio ext limit s env g c := by
  let v := {t.number dst s.nextTid with expr := e}
  let d := {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let s' := SoundnessControl.install (kids s u) c.tid v
  let g' := spawned g c.tid s.nextTid d bg tw gw
  have tab : Tables s s' g g' c.tid u v bg d := tables act
  have trans (b) := tab.handles (b := b) act (show v.joined = false from act.unjoined) rfl
  have old (b) : HandleMatches env s g.threads b → HandleMatches env s' g'.threads b :=
    fun hm => trans _ (preserve act.valid hm)
  have views := act.thread.views
  have here : ThreadBodyWf p types env s g.log g.pools g.atoms v d := by
    unfold ThreadBodyWf
    rw [show v.completed = none from act.live]
    refine ⟨act.unjoined,post.act,⟨ft,act.ty,pick.trace,pick.check⟩,?_,SoundnessControl.Frame.reroute act.frames rfl rfl (View.refl _),post.ret,part.prod⟩
    intro ft' get
    cases act.ty.symm.trans get
    exact post.ctrl
  refine ⟨s',_,g',act.run run,part.step act tab act.live rfl born.world clear rfl rfl rfl rfl rfl rfl
    ⟨act.valid.history,part.sep d bg rfl born.world,
      part.witness act tab rfl rfl rfl born.cur rfl born.world rfl,?_,?_⟩⟩
  · intro l le hist
    exact SoundnessControl.Frame.same_heap (g := g) (act.valid.heap l le hist) part.same
      (part.freshKeys act tab rfl born.next rfl) rfl rfl rfl
  intro l le k
  unfold ConcGhost.ThreadAt
  by_cases eq : k = s.nextTid
  · subst k; rw [tab.child,tab.childGhost]
    refine .some ⟨born.id,Nat.lt_succ_self _,⟨?_,born.used,SoundnessControl.Frame.extendBody born.body le⟩,
      fun _ => ⟨old _ born.hm,?_⟩⟩
    · change ViewWf s.heap u bg.threadWorld
      rw [born.world]
      exact ⟨by rw [born.rel]; exact View.bot _,by rw [born.cur,born.acq]; exact View.refl _,
        by rw [born.acq]; exact View.trans views.current views.acquire,by rw [born.cur]; exact (part.seen act).1⟩
    rw [born.saved]; exact fun _ m => nomatch m
  by_cases nk : k = c.tid
  · subst k; rw [tab.parent,tab.parentGhost]
    exact .some ⟨act.tid,Nat.lt_succ_of_lt act.bound,
      ⟨⟨views.release,views.current,views.acquire,(part.seen act).2⟩,act.thread.used,
        SoundnessControl.Frame.extendBody here le⟩,
      fun _ => ⟨trans _ post.hm,fun _ m => old _ (act.saved _ m)⟩⟩
  rw [(tab.peer _ eq nk).1,(tab.peer _ eq nk).2]
  have prior := act.valid.threads l le k
  unfold ConcGhost.ThreadAt at prior
  generalize s.threads.find? k = r at prior ⊢
  generalize g.threads.find? k = q at prior ⊢
  cases prior with
  | none => exact .none
  | some h =>
    refine .some ⟨h.1,Nat.lt_succ_of_lt h.2.1,⟨h.2.2.1.views,h.2.2.1.used,h.2.2.1.body⟩,?_⟩
    intro live
    obtain ⟨here,saved⟩ := h.2.2.2 live
    exact ⟨old _ here,fun _ m => old _ (saved _ m)⟩


end Spawn

theorem brSpawn {fn rs ks sync hv dst tok σ}
    (h : Branch p types s c t env g a ft (.brSpawn fn rs ks sync hv dst tok σ) es x ls) :
    Witness p types mmio ext limit s env g c := by
  obtain ⟨b,spawn,eq⟩ := option_bind_some h.run
  cases eq
  obtain ⟨sig,ch,tail⟩ := option_bind_some spawn
  obtain ⟨_,gd,tail⟩ := option_bind_some tail
  obtain ⟨cs,sub,tail⟩ := option_bind_some tail
  obtain ⟨_,args,tail⟩ := option_bind_some tail
  obtain ⟨_,send,out⟩ := option_bind_some tail
  cases out
  by_cases bad : (!c.spawnSuccess || decide (s.nextTid ≥ p.wordWidth.maxAddr)) = true
  · have tr := h.trace
    rw [h.expr] at tr
    obtain ⟨w,y,e,hit,sel⟩ := selected (n := 1) (a := {}) tr h.run rfl
    have same : Selected env a.func ft a.ctx {} w y e :=
      ⟨sel.arrays,sel.scope,sel.space,sel.lower,sel.edge,sel.trace,sel.check⟩
    obtain ⟨Δ,place⟩ := plain same h.act.context rfl
    have pick : Pick env a.func ft es a.ctx 1 {} y e Δ := ⟨hit,sel.trace,sel.check,place⟩
    refine commit (ev := .branch 1) h.toActive h.expr ?_ .branch pick (.refl _) rfl rfl rfl
      (assemble (start h.toActive) h.idx pick (.refl ..) .nil (fun _ m => nomatch m)
        (fun _ m => nomatch m) (fun _ m => nomatch m)
        ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩ (PCM.op_unit_left _))
    rw [Conc.narrow,ite_eq_left bad]; rfl
  have small : s.nextTid < p.wordWidth.maxAddr := Nat.lt_of_not_ge fun ge =>
    bad (by rw [decide_eq_true ge,Bool.or_true])
  have act := h.toActive
  obtain ⟨f,look,id,eq,⟨hasSync,shape⟩,out,dep⟩ := Spawn.child act ch
  subst fn sig
  have tr := h.trace
  rw [h.expr] at tr
  obtain ⟨_,y,e,hit,sel⟩ := selected (n := 0)
    (a := Spawn.success f.id hv dst tok ks σ) tr h.run rfl
  obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp (passed args)
  obtain ⟨vals,len⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨x,Δ,con,place⟩ := Spawn.choose sel act.act.context (Nat.beq_eq.mp len) ok
  have inst := (Bool.and_eq_true_iff.mp (passed gd)).2
  have input : inputs a.ctx (Spawn.strip f) rs ks σ = some x := by
    rw [inputs,guard,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨inst,vals⟩),sub]
    exact con
  obtain ⟨i,ready⟩ := Complete.prepare act
  obtain ⟨inst,ag,spent,rest,cut,argv⟩ := Entry.inputsOk act ready (Join.childInfo act ch).1 input
  obtain ⟨fw,th,cw,tw,gw,part⟩ := Spawn.balance act hasSync cut.op
  obtain ⟨u,bg,run,born⟩ := Spawn.birth act look argv ag.realizes shape part.child
    (SoundnessBranch.Spawn.sentValues env a.ctx ks σ f (Bool.and_eq_true_iff.mp (passed send)).1) out dep
    (Join.childInfo act ch).2.1 dst
  have pick : Pick env a.func ft es x 0 (Spawn.success f.id hv dst tok ks σ) y e Δ :=
    ⟨hit,sel.trace,sel.check,place⟩
  have post := Spawn.parent act ready pick cut born ch look ag (Output.domain inst ag).1 small part.parent
  -- The verifier checks Send on the substituted arguments. Transport the
  -- same resource product to those types before ruling out hidden handles.
  have sent := (Bool.and_eq_true_iff.mp (passed send)).2
  rw [(index_sound act.idx).prog] at sent
  have moved := argv.caps.fwd (Complete.instantiate ready.total inst).1 sub
  have clear := SoundnessControl.sendClear act moved.resources (allOk sent)
  refine part.commit act pick born post clear
    (transition (u := t.number dst s.nextTid) h.expr ?_ hit)
  rw [Conc.narrow,ite_eq_right bad,run]; rfl

/-! ## Branch provenance

The activation and its provenance follow the same port layout. Keep the
chosen capability product through installation, including the saved frames. -/
namespace Tracked
variable {bm : Placement.ByteMap} {zs : Placement.MsgMap}

private def Result (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (env : Env) (g : ConcGhost) (c : SchedChoice)
    (bm : Placement.ByteMap) (zs : Placement.MsgMap) :=
  ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
    GhostStep p types s env g c s' g' ev ∧
    (s'.status = .running → ∃ ed,
      Prov.ProvInv p types env s' g' (ed.bytes bm) (ed.messages zs) ∧
      Prov.UnaryEdit p types s s' bm ev ed)

private abbrev Tags := SoundnessEffect.Tags

private def Ports (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (i : Inst) (u : ThreadState) (vs : ValPorts) :=
  ∀ r v z, (r,v) ∈ vs → u.regs.find? r = some z →
    Prov.ValProv p s g bm i u.curView (u.effView r) v z

private theorem installTags {extra s₀ g₀}
    (base : Base p types env ft s₀ g₀ a t x i w)
    (tags : Tags p s g bm t w t x i)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (pick : Pick env a.func ft es x n b y e Δ)
    (st : InstStable x.names i j) (wr : Writes p g s.heap j t u b.vs)
    (vc : ∀ kv ∈ b.vs, kv.2.closedIn Δ = true)
    (ord : Ordinary (b.cs.map Prod.snd))
    (ports : Ports p s g bm j u b.vs)
    (caps : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView j (b.cs.map Prod.snd) extra)
    (join : PCM.op extra w = some fw) :
    Tags p s g bm u fw u y j ∧
    Prov.StackRetProv p (RetSpec.ofFunc a.func j) a.rootRet a.saved := by
  obtain ⟨_,lay⟩ := pick.pos.put vc ord
  have step : ScopeStep x i y j := ⟨lay.old,(scope lay.names).2.2.2,st.keeps⟩
  have closed : ∀ c ∈ x.liveCaps.map Prod.snd, c.closedIn x.names = true := by
    intro c m; obtain ⟨_,get⟩ := memCaps.mp m; exact base.cc _ _ get
  refine ⟨⟨?_,?_⟩,ret.mono base.ctrl step base.ctrl.realizes⟩
  · rw [wr.same.id,wr.same.frame,wr.cur]
    exact (caps.append (Prov.TagCapListLive.rebase st closed tags.1) join).of_perm lay.caps.symm
  intro k v z hit get
  rcases lay.vals k v hit with m|old
  · exact ports _ _ _ m get
  have ne : k ∉ b.vs.map Prod.fst := fun m => by cases (lay.blank k m).symm.trans old
  obtain ⟨eq,eff⟩ := wr.outside _ ne
  rw [wr.cur,eff]
  exact Prov.ValProv.rebase st (base.vc _ _ old) (tags.2 _ _ _ old (eq.symm.trans get))

private theorem actor (act : Active p types s c t env g a ft)
    (inv : Prov.ProvInv p types env s g bm zs)
    (done : u.completed = none) (idEq : u.tid = t.tid)
    (calls : u.callStack = t.callStack) (cur : u.curView = t.curView)
    (tags : Tags p s g bm u fw u y j)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func j) a.rootRet a.saved) {th} :
    SoundnessControl.Actor p s g bm c.tid u
      {a with ctx := y, inst := j, frameWorld := fw, threadWorld := th} := by
  rw [← act.tid,← idEq]
  refine ⟨fun _ => ⟨⟨tags,?_⟩,ret⟩,fun _ hit => by cases done.symm.trans hit⟩
  rw [idEq,calls,cur]
  exact (SoundnessControl.activeTags act inv).1.2

private theorem commit (inv : Prov.ProvInv p types env s g bm zs)
    (act : Active p types s c t env g a ft) (expr : t.expr = .branch cond es)
    (test : Conc.narrow p ft c s t cond = some (n,s,u,ev)) (action : LocalAction s g c ev)
    (pick : Pick env a.func ft es x n b y e Δ)
    (same : Same t u) (cur : u.curView = t.curView) (acq : u.acqView = t.acqView)
    (rel : u.relView = t.relView)
    (post : After p types env ft s g a u y i a.frameWorld)
    (tracked : Tags p s g bm u a.frameWorld u y i ∧
      Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved) :
    Result p types mmio ext limit s env g c bm zs := by
  let d := {a with ctx := y,inst := i}
  let v := {u with expr := e}
  have close : v.completed = none := same.done.trans act.live
  have live : v.joined = false := same.joined.trans act.unjoined
  have next : t.nextFrameId ≤ v.nextFrameId := Nat.le_of_eq same.nextFrame.symm
  have vw := act.thread.views
  have ty : types.get v.funcId = some ft := same.fid.symm ▸ act.ty
  suffices ∃ tw gw, Frame.Same t.tid v.nextFrameId g.globalWorld gw ∧
      ConcGhost.Valid p types (SoundnessControl.install s c.tid v) env
        (SoundnessControl.Frame.revise g c.tid d tw gw) by
    obtain ⟨tw,gw,_,ok⟩ := this
    let s' := SoundnessControl.install s c.tid v
    let g' := SoundnessControl.Frame.revise g c.tid d tw gw
    have global : g'.globalWorld = g.globalWorld := by
      obtain ⟨_,sum,hole⟩ := SoundnessControl.Frame.thread_hole g.threads.sorted
        ((SortedMap.find?_eq_some_iff_mem ..).mp act.ghost) act.valid.separated.threads
      have threads : tw = g.threadWorld :=
        Option.some.inj (ok.separated.threads.symm.trans ((hole d).trans sum))
      have total : PCM.op tw g.poolWorld = some g'.globalWorld := ok.separated.total
      rw [threads] at total
      exact Option.some.inj (total.symm.trans act.valid.separated.total)
    refine ⟨s',_,g',act.run (transition expr test pick.hit),localStep (d := d) act action close rfl ok,
      fun _ => ⟨.keep,?_,.keep rfl rfl⟩⟩
    apply inv.ofSameHeap act.wf.verified act.idx act.valid ok rfl rfl rfl global (packLogExt_refl _)
    intro k tg r gh th
    by_cases eq : k = c.tid
    · subst k
      have hit : g'.threads.find? c.tid = some d := SoundnessControl.Frame.revise_same act.ghost
      cases hit.symm.trans gh
      change (s.threads.insert c.tid v).find? c.tid = some r at th
      rw [SortedMap.find?_insert_same] at th
      cases th
      have f := inv.sameHeapFrame (s' := s') (g' := g') act.wf.verified act.idx act.valid
        rfl rfl rfl global (packLogExt_refl _)
      refine .inr ⟨fun _ => ⟨⟨?_,?_⟩,tracked.2⟩,fun _ done => by cases close.symm.trans done⟩
      · have current := f.activation post.act tracked.1 trivial
        rw [same.id,act.tid] at current
        exact current
      obtain ⟨_,tail,_⟩ := option_bind_some act.prod
      have saved := f.saved act.frames (SoundnessControl.activeTags act inv).1.2 tail trivial
      rw [act.tid,← same.calls,← cur] at saved
      exact saved
    have peer : g'.threads.find? k = g.threads.find? k := SoundnessControl.Frame.revise_ne eq
    exact .inl ⟨peer.symm.trans gh,(SortedMap.find?_insert_ne _ _ eq).symm.trans th⟩
  refine SoundnessControl.Frame.commitValid act (show d.rootRet = a.rootRet from rfl) live same.id next cur
    ⟨fun _ _ => rfl,fun _ op => ⟨_,op⟩⟩ ?_ ?_ ?_ (fun _ => ⟨post.hm,act.saved⟩)
  · change u.relView.le u.curView ∧ u.curView.le u.acqView ∧ u.acqView.le s.heap.maxView
    rw [rel,cur,acq]; exact ⟨vw.release,vw.current,vw.acquire⟩
  · dsimp only [v]; rw [same.used,same.stack,same.calls]; exact act.thread.used
  unfold ThreadBodyWf
  rw [close]
  refine ⟨live,post.act,⟨ft,ty,pick.trace,pick.check⟩,?_,?_,post.ret,act.prod⟩
  · intro ft' get; cases ty.symm.trans get; exact post.ctrl
  rw [show v.callStack = t.callStack from same.calls]
  exact Frame.reroute act.frames same.id cur (show t.acqView.le u.acqView by rw [acq]; exact View.refl _)

private theorem finish (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft cond es x ls)
    (base : Base p types env ft s g a t x i a.frameWorld)
    (tags : Tags p s g bm t a.frameWorld t x i)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (test : Conc.narrow p ft c s t cond = some (n,s,u,ev)) (action : LocalAction s g c ev)
    (pick : Pick env a.func ft es x n b y e Δ)
    (st : InstStable x.names i j) (wr : Writes p g s.heap j t u b.vs)
    (vc : ∀ kv ∈ b.vs, kv.2.closedIn Δ = true)
    (no : b.cs = []) (ports : Ports p s g bm j u b.vs) :
    Result p types mmio ext limit s env g c bm zs := by
  have ord : Ordinary (b.cs.map Prod.snd) := by rw [no]; exact fun _ m => nomatch m
  have caps : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView j
      (b.cs.map Prod.snd) .empty := by rw [no]; exact .nil
  refine commit inv h.toActive h.expr test action pick wr.same wr.cur wr.acq wr.rel
    (assemble base h.idx pick st wr vc ?_ ord ?_ (PCM.op_unit_left _))
    (installTags base tags ret pick st wr vc ord ports caps (PCM.op_unit_left _))
  · rw [no]; exact fun _ m => nomatch m
  rw [no]; exact ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩

private theorem empty (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft cond es a.ctx ls)
    (test : Conc.narrow p ft c s t cond = some (n,s,t,.branch n)) (hit : listGet ls n = some {}) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨_,_,_,pick⟩ := h.pick h.act.context hit rfl
  have tags := SoundnessControl.activeTags h.toActive inv
  exact finish inv h (start h.toActive) tags.1.1 tags.2 test .branch pick (.refl ..) .nil
    (fun _ m => nomatch m) rfl (fun _ _ _ m => nomatch m)

private theorem binarySound {ok : Bool}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft cond es a.ctx [{vs},{}])
    (test : Conc.narrow p ft c s t cond =
      some (if ok then (0,s,u,.branch 0) else (1,s,t,.branch 1)))
    (ports : Ports p s g bm a.inst u vs)
    (yes : ok = true → (vs.map Prod.fst).Nodup →
      Writes p g s.heap a.inst t u vs ∧ ∀ kv ∈ vs, kv.2.closedIn a.ctx.names = true) :
    Result p types mmio ext limit s env g c bm zs := by
  cases ok with
  | false => exact empty inv (n := 1) h test rfl
  | true =>
    obtain ⟨_,_,_,pick⟩ := h.pick (n := 0) (b := {vs}) h.act.context rfl rfl
    obtain ⟨wr,vc⟩ := yes rfl pick.pos.nd
    have inc := (scope pick.pos.names).2.1
    have tags := SoundnessControl.activeTags h.toActive inv
    exact finish inv h (start h.toActive) tags.1.1 tags.2 (n := 0) (u := u) (ev := .branch 0)
      test .branch pick
      (.refl ..) wr (fun _ m => inc.val (vc _ m)) rfl ports

private theorem featOther {w out : WorldPerm} {isa : IsaFeat}
    (add : PCM.op (WorldPerm.featPerm isa) w = some out) {k : Key} (ne : k ≠ .feat isa) :
    out.lookup k = w.lookup k := by
  have prod := SortedFinMap.op_lookup add k
  rw [WorldPerm.featPerm,SortedFinMap.lookup_singleton_ne ne,PCM.op_unit_left] at prod
  exact Option.some.inj prod.symm

private theorem featJoin (isa : IsaFeat) (old : Frame.Features g.globalWorld) :
    ∃ out, PCM.op (WorldPerm.featPerm isa) g.globalWorld = some out ∧ Frame.Features out := by
  have compat : PCM.Compat (WorldPerm.featPerm isa) g.globalWorld := by
    apply SortedFinMap.compat_iff_lookup.mpr
    intro k
    unfold WorldPerm.featPerm
    by_cases eq : k = .feat isa
    · subst k
      rw [SortedFinMap.lookup_singleton_eq]
      rcases old isa with e | e <;> rw [e] <;> rfl
    rw [SortedFinMap.lookup_singleton_ne eq]; exact PCM.compat_unit_left _
  unfold PCM.Compat at compat
  cases add : PCM.op (WorldPerm.featPerm isa) g.globalWorld with
  | none => rw [add] at compat; cases compat
  | some out =>
    refine ⟨_,rfl,fun f => ?_⟩
    by_cases eq : Key.feat f = .feat isa
    · rw [eq]
      have prod := SortedFinMap.op_lookup add (.feat isa)
      rw [WorldPerm.featPerm,SortedFinMap.lookup_singleton_eq] at prod
      exact .inr (perm_op_imm_left prod)
    rw [featOther add eq]; exact old f

/-- Associate the new immutable singleton down the actual factorization
of the global world. This includes every saved frame and frozen deposit. -/
private theorem discover {isa : IsaFeat}
    (h : Branch p types s c t env g a ft (.brHasFeat isa d) es a.ctx [{cs := [(d,.feat isa)]},{}])
    (yes : s.caps isa = true) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      ∀ m z, Prov.ProvInv p types env s g m z →
        Prov.ProvInv p types env s' g' m z ∧ Prov.UnaryEdit p types s s' m ev .keep := by
  have act := h.toActive
  obtain ⟨y,e,Δ,pick⟩ := h.pick (n := 0) (b := {cs := [(d,.feat isa)]}) h.act.context rfl rfl
  have test : Conc.narrow p ft c s t (.brHasFeat isa d) = some (0,s,t,.branch 0) := by
    rw [Conc.narrow,yes]; rfl
  obtain ⟨gw,add,legal⟩ := featJoin (g := g) isa
    (act.valid.heap _ (packLogExt_refl _) act.valid.history).heap.featImm
  obtain ⟨_,_,_,_,full⟩ := ConcStateWf.thread_disjoint_world act.valid act.ghost
  obtain ⟨th,appendThread,_⟩ := PCM.op_assoc_left full add
  obtain ⟨saved,tail,fr⟩ := option_bind_some act.prod
  obtain ⟨fw,join,total⟩ := PCM.op_assoc_left fr appendThread
  let v := {t with expr := e}
  let b := {a with ctx := y, frameWorld := fw, threadWorld := th}
  have ord : Ordinary [.feat isa] := singleton (by rfl)
  have caps : Caps p g s.heap t.tid t.frameId t.curView a.inst [.feat isa]
      (WorldPerm.featPerm isa) (some (ChildAt env s g)) :=
    ⟨.cons (.flat rfl trivial trivial trivial) .nil (PCM.op_unit_right _),
      singleton True.intro,singleton True.intro⟩
  have post := assemble (start act) act.idx pick (.refl ..) (.nil (t := t))
    (fun _ m => nomatch m) (singleton (by rfl)) ord caps join
  have prod : worldProduct (fw :: a.saved.map (fun f => f.frameWorld)) = some th := by
    rw [worldProduct,tail]; exact total
  have view := act.thread.views
  have body : ThreadBodyWf p types env s g.log g.pools g.atoms v b := by
    unfold ThreadBodyWf
    rw [show v.completed = none from act.live]
    refine ⟨act.unjoined,post.act,⟨ft,act.ty,pick.trace,pick.check⟩,?_,
      Frame.reroute (u := v) act.frames rfl rfl (View.refl _),post.ret,prod⟩
    intro ft' get; cases act.ty.symm.trans get; exact post.ctrl
  have keep : Frame.Preserves t.tid v.nextFrameId a.threadWorld b.threadWorld := by
    intro k hk
    exact featOther appendThread (by intro eq; subst k; cases hk)
  have fits : ∀ rest, PCM.op a.threadWorld rest = some g.globalWorld →
      ∃ w, PCM.op b.threadWorld rest = some w ∧ w = gw ∧ Frame.Features w ∧
        ∀ f, w.lookup (.feat f) = .imm → s.caps f = true := by
    intro rest op
    obtain ⟨_,left,right⟩ := PCM.op_assoc_left op add
    cases appendThread.symm.trans left
    refine ⟨_,right,rfl,legal,?_⟩
    intro f hit
    by_cases same : f = isa
    · subst f; exact yes
    rw [featOther add (Key.feat_disjoint same)] at hit
    exact (act.valid.heap _ (packLogExt_refl _) act.valid.history).featSound f hit
  obtain ⟨tw,global,rfl',ok⟩ := Frame.commitPreserved (b := b) (u := v) (P := fun w => w = gw)
    act rfl act.unjoined rfl (Nat.le_refl _) rfl keep fits
    ⟨view.release,view.current,view.acquire⟩ act.thread.used body (fun _ => ⟨post.hm,act.saved⟩)
  subst global
  let g' := Frame.revise g c.tid b tw gw
  let s' := SoundnessControl.install s c.tid v
  have gt : g'.threads.find? c.tid = some b := Frame.revise_same act.ghost
  have others : ∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k :=
    fun _ ne => Frame.revise_ne ne
  refine ⟨s',_,g',act.run (transition h.expr test pick.hit),?_,?_⟩
  · refine memoryStep (u := v) act ok rfl act.live rfl gt others rfl
      (fun k nf _ => featOther appendThread (by intro eq; subst k; cases nf))
      (fun k nf _ => featOther add (by intro eq; subst k; cases nf))
      (fun _ e => nomatch e) (fun _ e => nomatch e) ?_
      ⟨Nat.le_refl _,Nat.le_refl _,packLogExt_refl _,(context act).heap.consistent.ordered,.inl ⟨rfl,rfl⟩⟩
    refine ⟨fun _ _ _ e => (nomatch e),fun _ _ _ _ e => (nomatch e),fun _ _ e => (nomatch e),
      ?_,?_,fun _ _ _ _ _ e => (nomatch e)⟩
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
    · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
  intro m z inv
  have tags := SoundnessControl.activeTags act inv
  have token : Prov.TagCapListLive p s g m t.tid t.frameId t.curView a.inst [.feat isa]
      (WorldPerm.featPerm isa) :=
    .cons (.other rfl trivial trivial trivial) .nil (PCM.op_unit_right _)
  have tracked := installTags (start act) tags.1.1 tags.2 pick (.refl ..) .nil
    (fun _ m => nomatch m) ord (fun _ _ _ m => nomatch m) token join
  have fac : Prov.Factor g.globalWorld g'.globalWorld := ⟨_,by rw [PCM.op_comm]; exact add⟩
  have frame := inv.extendedHeapFrame (s' := s') (g' := g') act.wf.verified act.idx act.valid
    rfl rfl rfl fac (packLogExt_refl _)
  refine ⟨?_,.keep rfl rfl⟩
  apply frame.rebuild act.wf.verified act.idx act.valid ok inv
  intro k tg r gh rh
  by_cases eq : k = c.tid
  · subst k
    cases gt.symm.trans gh
    change (s.threads.insert c.tid v).find? c.tid = some r at rh
    rw [SortedMap.find?_insert_same] at rh
    cases rh
    refine .inr ⟨fun _ => ⟨⟨?_,?_⟩,tracked.2⟩,fun _ done => by cases act.live.symm.trans done⟩
    · have current := frame.activation post.act tracked.1 trivial
      rw [act.tid] at current
      exact current
    have savedTags := frame.saved act.frames tags.1.2 tail trivial
    rw [act.tid] at savedTags
    exact savedTags
  exact .inl ⟨(others k eq).symm.trans gh,(SortedMap.find?_insert_ne _ _ eq).symm.trans rh⟩

private theorem hasFeat {isa : IsaFeat} (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brHasFeat isa d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  have run := h.run
  cases run
  cases yes : s.caps isa with
  | false => exact empty inv (n := 1) h (by rw [Conc.narrow,yes]; rfl) rfl
  | true =>
    obtain ⟨_,_,_,step,ghost,next⟩ := discover (mmio := mmio) (ext := ext) (limit := limit) h yes
    exact ⟨_,_,_,step,ghost,fun _ => ⟨.keep,next _ _ inv⟩⟩

private theorem brSwitch (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brSwitch r m) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i rep; cases rep <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  cases z <;> try contradiction
  rename_i w
  refine empty inv (n := min w.toNat m) h ?_ ?_
  · rw [Conc.narrow,readNat get]; rfl
  rw [listGet_eq,List.getElem?_replicate, Nat.beq_eq.mp (passed gd),
    ite_eq_left (Nat.lt_succ_of_le (Nat.min_le_right ..))]

private theorem brNz (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brNz r d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  have ty := h.trace.agrees.values _ _ val
  cases v <;> try contradiction
  case bits =>
    rename_i rep
    cases rep <;> try contradiction
    rename_i width
    obtain ⟨_,gd,run⟩ := option_bind_some run
    have allowed := passed gd
    cases run
    cases z <;> try contradiction
    rename_i w
    refine binarySound inv (ok := w.toNat != 0) (u := attach t d (.word w) (t.deps.get r)
      (t.deps.get_le r)) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
    · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ty,
        Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [moveOne d get]; rfl
    intro nz _
    have bound : 2 ^ width.bitWidth ≤ p.wordWidth.maxAddr := by
      rw [← show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound h.idx).prog]
      change env.wordWidth.admitsInt width = true at allowed
      cases eq : env.wordWidth <;> rw [eq] at allowed <;> cases width <;> first | decide | cases allowed
    exact ⟨Writes.attach ⟨⟨(show w.toNat ≠ 0 from fun eq => by rw [eq] at nz; cases nz),
      Nat.lt_of_lt_of_le sat bound⟩,trivial⟩,singleton rfl⟩
  case len =>
    cases run
    cases z <;> try contradiction
    rename_i w
    refine binarySound inv (ok := w.toNat != 0) (u := t.set d .zeroSlot) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
    · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ty]; rfl
    intro nz _
    obtain ⟨b,first,last,pos,_⟩ := sat
    have ne : w.toNat ≠ 0 := fun eq => by rw [eq] at nz; cases nz
    exact ⟨Writes.set ⟨⟨b,_,first,last,Nat.lt_add_of_pos_right (Nat.mul_pos pos (Nat.pos_of_ne_zero ne))⟩,
      trivial⟩,singleton (by have cl := h.act.valsClosed _ _ val; exact cl)⟩

private theorem brLt (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brLt r n d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨count,read,len⟩ := readLength (context h.toActive) val
  have reg : a.ctx.val r = some env.word := of_decide_eq_true (passed gd)
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ reg
  cases z <;> try contradiction
  rename_i w
  refine binarySound inv (ok := decide (w.toNat < count)) (u := attach t d (.word w) (t.deps.get r)
    (t.deps.get_le r)) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
  · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,read,Option.bind_eq_bind,
      Option.bind_some,moveOne d get]; rfl
  intro cmp _
  have cl := h.act.valsClosed _ _ val
  exact ⟨Writes.attach ⟨⟨count,len.range,of_decide_eq_true cmp⟩,trivial⟩,singleton cl⟩

private theorem brLe (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brLe r n d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨count,read,len⟩ := readLength (context h.toActive) val
  have reg : a.ctx.val r = some env.word := of_decide_eq_true (passed gd)
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ reg
  cases z <;> try contradiction
  rename_i w
  refine binarySound inv (ok := decide (w.toNat ≤ count)) (u := attach t d (.word w) (t.deps.get r)
    (t.deps.get_le r)) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
  · rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,read,Option.bind_eq_bind,
      Option.bind_some,moveOne d get]; rfl
  intro cmp _
  have cl := h.act.valsClosed _ _ val
  exact ⟨Writes.attach ⟨⟨count,len.range,of_decide_eq_true cmp⟩,trivial⟩,singleton cl⟩

private theorem brAdj {j} (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brAdj r n j d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i ty own lo hi
  cases own <;> try contradiction
  obtain ⟨v,val',run⟩ := option_bind_some run
  cases v <;> try contradiction
  rename_i ty' own' lo' hi'
  cases own' <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
  have vn : a.ctx.val n = some (.len 1 lo hi) := of_decide_eq_true len
  obtain ⟨count,read,⟨base,first,last,_⟩⟩ := readLength (context h.toActive) vn
  rw [Nat.one_mul] at last
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  obtain ⟨z',get',sat',vis'⟩ := h.act.regsSat _ _ val'
  cases z <;> try contradiction
  rename_i l o
  cases z' <;> try contradiction
  rename_i l' o'
  refine binarySound inv (ok := l == l' && o+count == o') (u := t.set d .zeroSlot) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
  · rw [Conc.narrow,ThreadState.ptr,get]
    dsimp only [Bind.bind,Option.bind]
    rw [ThreadState.ptr,get']
    dsimp only [Bind.bind,Option.bind]
    rw [read]; rfl
  intro yes _
  obtain ⟨_,_,_,_,_,_,start,_⟩ := sat
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := sat'
  cases Option.some.inj (first.symm.trans start)
  rw [Nat.beq_eq.mp (Bool.and_eq_true_iff.mp yes).2] at last
  have lc := (Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ vn)).2
  have rc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ val')).2).1
  exact ⟨Writes.set ⟨⟨_,last,stop⟩,trivial⟩,singleton (Bool.and_eq_true_iff.mpr ⟨lc,rc⟩)⟩

private theorem brAligned (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brAligned r m d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i ty own lo hi
  cases own <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  have pos : 0 < m := Nat.pos_of_ne_zero (fun eq => by
    have ne := (Bool.and_eq_true_iff.mp (passed gd)).1; rw [eq] at ne; cases ne)
  obtain ⟨z,get,sat,vis⟩ := h.act.regsSat _ _ val
  cases z <;> try contradiction
  rename_i l o
  obtain ⟨b,_,_,_,block,cell,first,_,le,bd,_⟩ := sat
  refine binarySound inv (ok := (b.baseAddr+o) % m == 0) (u := t.set d .zeroSlot) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
  · rw [Conc.narrow,addressOf (h := s.heap) get block (Nat.le_trans le bd)]; rfl
  intro yes _
  have cl := Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ val)
  have loc := (blockInfo (context h.toActive).heap.heap.geometry block).1
  change a.inst.evalNom .cell _ = some b.loc at cell
  rw [loc] at cell
  exact ⟨Writes.set ⟨⟨l,o,cell,first,b,block,pos,Nat.beq_eq.mp yes⟩,trivial⟩,
    singleton (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp cl.1).2,
      (Bool.and_eq_true_iff.mp cl.2).1⟩)⟩

private theorem brDivLen (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brDivLen r m d) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  cases stride <;> try contradiction
  rename_i stride; cases stride <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨n,read,len⟩ := readLength (context h.toActive) val
  refine binarySound inv (ok := n % m == 0) (u := t.number d (n/m)) h
      ?_ (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial) ?_
  · rw [Conc.narrow,read]; rfl
  intro yes _
  have pos : m > 0 := by unfold guard at gd; split at gd <;> first | assumption | contradiction
  have ok := divLen len pos (Nat.beq_eq.mp yes)
  have cl := h.act.valsClosed _ _ val
  refine ⟨Writes.set ⟨?_,trivial⟩,singleton cl⟩
  have sat := ok.range
  rw [← UInt64.toNat_ofNat_of_lt ok.bound] at sat
  exact sat

private theorem brUnconsLen {one tail}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brUnconsLen r m d one tail) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  cases run
  obtain ⟨count,read,⟨b,first,last,pos,lt⟩⟩ := readLength (context h.toActive) val
  have cl := h.act.valsClosed _ _ val
  have tags := SoundnessControl.activeTags h.toActive inv
  cases count with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at last
    obtain ⟨_,_,_,pick⟩ := h.pick (n := 0) h.act.context rfl rfl
    refine finish inv h (start h.toActive) tags.1.1 tags.2
      (ev := .branch 0) ?_ .branch pick (.refl ..)
      (Writes.set (z := .zeroSlot) ⟨⟨b,first,last⟩,trivial⟩) (singleton ?_) rfl
      (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial)
    · rw [Conc.narrow,read]; rfl
    exact (scope pick.pos.names).2.1.val cl
  | succ k =>
    obtain ⟨_,_,Δ,pick⟩ := h.pick (n := 1) h.act.context rfl rfl
    obtain ⟨fr,wider,bind,_⟩ := scope pick.pos.names
    let mid := b + stride*1
    let j := update a.inst a.inst.noms.cell (a.inst.pos.insert m mid)
    have st : InstStable a.ctx.names a.inst j := by
      refine ⟨?_,fun n hn => (SortedMap.find?_insert_ne _ _ (show n ≠ m from fun eq =>
        fr.positions.2 n hn (List.mem_cons.mpr (.inl eq)))).symm,fun _ _ => rfl⟩
      intro sort _ _; cases sort <;> rfl
    obtain ⟨lc,hc⟩ := Bool.and_eq_true_iff.mp cl
    have cm : Δ.closedPosExpr (.var m) = true := bind.pos m (.head _)
    have em : j.evalPos (.var m) = some mid := atVar (SortedMap.find?_insert_same ..)
    have stop : mid + stride*k = b + stride*(k+1) := by
      unfold mid; rw [Nat.add_assoc,← Nat.mul_add,Nat.add_comm 1]
    have len : Interval p.wordWidth j stride (.var m) hi k :=
      ⟨mid,em,by rw [stop]; exact (st.evalPos hc).symm.trans last,pos,by rw [stop]; exact lt⟩
    have small : mid < p.wordWidth.maxAddr :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ (stride*k)) (stop.symm ▸ lt)
    refine finish inv h (start h.toActive) tags.1.1 tags.2
      (ev := .branch 1) (u := (t.set one .zeroSlot).number tail k)
      ?_ .branch pick st ?_ (two (Bool.and_eq_true_iff.mpr ⟨wider.pos lc,cm⟩)
        (Bool.and_eq_true_iff.mpr ⟨cm,wider.pos hc⟩)) rfl (by
        intro r v z mem
        cases mem with
        | head => intros; trivial
        | tail _ mem => cases List.mem_singleton.mp mem; intros; trivial)
    · rw [Conc.narrow,read]; rfl
    refine Writes.append (vs := [(one,.isOne stride lo (.var m))])
      (ws := [(tail,.len stride (.var m) hi)]) (u := t.set one .zeroSlot)
      (Writes.set ⟨⟨b,(st.evalPos lc).symm.trans first,em,pos,small⟩,trivial⟩)
      (Writes.set ⟨?_,trivial⟩) pick.pos.nd
    have sat := len.range
    rw [← UInt64.toNat_ofNat_of_lt len.bound] at sat
    exact sat

private theorem brTakeBytes {one tail}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brTakeBytes r k m one tail) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  cases stride <;> try contradiction
  rename_i stride; cases stride <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have positive : k > 0 := by unfold guard at gd; split at gd <;> first | assumption | contradiction
  cases run
  obtain ⟨count,read,⟨b,first,last,pos,lt⟩⟩ := readLength (context h.toActive) val
  have cl := h.act.valsClosed _ _ val
  have tags := SoundnessControl.activeTags h.toActive inv
  have test : Conc.narrow p ft c s t (.brTakeBytes r k m one tail) =
      some (if decide (k ≤ count) then (0,s,(t.set one .zeroSlot).number tail (count-k),.branch 0)
        else (1,s,t,.branch 1)) := by
    rw [Conc.narrow,read]; rfl
  split at test
  case isFalse => exact empty inv h test rfl
  rename_i yes
  have enough := of_decide_eq_true yes
  rw [Nat.one_mul] at last lt
  obtain ⟨_,_,Δ,pick⟩ := h.pick (n := 0) h.act.context rfl rfl
  obtain ⟨fr,wider,bind,_⟩ := scope pick.pos.names
  let mid := b + k*1
  let j := update a.inst a.inst.noms.cell (a.inst.pos.insert m mid)
  have st : InstStable a.ctx.names a.inst j := by
    refine ⟨?_,fun n hn => (SortedMap.find?_insert_ne _ _ (show n ≠ m from fun eq =>
      fr.positions.2 n hn (List.mem_cons.mpr (.inl eq)))).symm,fun _ _ => rfl⟩
    intro sort _ _; cases sort <;> rfl
  obtain ⟨lc,hc⟩ := Bool.and_eq_true_iff.mp cl
  have cm : Δ.closedPosExpr (.var m) = true := bind.pos m (.head _)
  have em : j.evalPos (.var m) = some mid := atVar (SortedMap.find?_insert_same ..)
  have stop : mid + 1*(count-k) = b + count := by
    unfold mid; rw [Nat.mul_one,Nat.one_mul,Nat.add_assoc,Nat.add_sub_of_le enough]
  have len : Interval p.wordWidth j 1 (.var m) hi (count-k) :=
    ⟨mid,em,by rw [stop]; exact (st.evalPos hc).symm.trans last,pos,by rw [stop]; exact lt⟩
  have small : mid < p.wordWidth.maxAddr :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ (1*(count-k))) (stop.symm ▸ lt)
  refine finish inv h (start h.toActive) tags.1.1 tags.2
    test .branch pick st ?_ (two (Bool.and_eq_true_iff.mpr ⟨wider.pos lc,cm⟩)
      (Bool.and_eq_true_iff.mpr ⟨cm,wider.pos hc⟩)) rfl (by
      intro r v z mem
      cases mem with
      | head => intros; trivial
      | tail _ mem => cases List.mem_singleton.mp mem; intros; trivial)
  refine Writes.append (vs := [(one,.isOne k lo (.var m))])
    (ws := [(tail,.len 1 (.var m) hi)]) (u := t.set one .zeroSlot)
    (Writes.set ⟨⟨b,(st.evalPos lc).symm.trans first,em,positive,small⟩,trivial⟩)
    (Writes.set ⟨?_,trivial⟩) pick.pos.nd
  have sat := len.range
  rw [← UInt64.toNat_ofNat_of_lt len.bound] at sat
  exact sat

private theorem brLtIdx {q m₂ pre one post rem}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brLtIdx r q n m m₂ pre one post rem) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,hv,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i stride lo hi
  obtain ⟨_,chk,run⟩ := option_bind_some run
  obtain ⟨x₀,fr,run⟩ := option_bind_some run
  obtain ⟨mid,bind,run⟩ := option_bind_some run
  cases run
  obtain ⟨ia,ib⟩ := Bool.and_eq_true_iff.mp (passed chk)
  obtain ⟨count,hn,len⟩ := readLength (context h.toActive) hv
  obtain ⟨aa,ha,la⟩ := idxNat (r := r) h.toActive (of_decide_eq_true ia) len
  obtain ⟨bb,hb,lb⟩ := idxNat (r := q) h.toActive (of_decide_eq_true ib) len
  let k := min aa bb
  have le : k < count := Nat.lt_of_le_of_lt (Nat.min_le_left ..) la
  obtain ⟨b,first,last,pos,lt⟩ := len.range
  let cut := b + stride*k
  let stop := cut + stride*1
  let inst := update a.inst a.inst.noms.cell (pairPos a.inst m m₂ cut stop)
  obtain ⟨l,st,em,ej,cm,cj,names⟩ := pairFresh (s := s) (g := g)
    (Local.start h.act) fr cut stop
  obtain ⟨l',eq⟩ := localStack l a.ctx [m,m₂] lo hi
  obtain ⟨_,_,ba,bo,be,eq',eq''⟩ := bindThree (x := addStack a.ctx [m,m₂] lo hi x₀) bind
  obtain ⟨cl,ch⟩ := Bool.and_eq_true_iff.mp (h.act.valsClosed _ _ hv)
  have midEq : stop = b + stride*(k+1) := by
    unfold stop cut; rw [Nat.add_assoc,← Nat.mul_add]
  have bound : stop < p.wordWidth.maxAddr := by
    rw [midEq]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left stride le) b) lt
  have left := bindLength l' ba (by
    rw [eq]; exact Bool.and_eq_true_iff.mpr ⟨names.symm ▸ keepPos [] [m,m₂] cl,cm⟩) (n := k)
    ⟨b,(st.evalPos cl).symm.trans first,em,pos,Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound⟩
  have unit := left.set (w := .zeroSlot) bo (by
    rw [eq',eq]; exact Bool.and_eq_true_iff.mpr ⟨cm,cj⟩) ⟨cut,em,ej,pos,bound⟩ trivial
  have endEq : stop + stride*(count-k-1) = b + stride*count := by
    rw [midEq,Nat.sub_sub,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  have after : Interval p.wordWidth inst stride (.var m₂) hi (count-k-1) :=
    ⟨stop,ej,by rw [endEq]; exact (st.evalPos ch).symm.trans last,pos,by rw [endEq]; exact lt⟩
  have out := bindLength unit be (by
    rw [eq'',eq]; exact Bool.and_eq_true_iff.mpr ⟨cj,names.symm ▸ keepPos [] [m,m₂] ch⟩) after
  let u := t.splitIndex pre one post k count
  have base : Base p types env ft s g a u x inst a.frameWorld := localBase h.toActive out
  have test : Conc.narrow p ft c s t (.brLtIdx r q n m m₂ pre one post rem) =
      some (if aa == bb then (1,s,u,.branch 1) else
        (if aa < bb then 0 else 2,s,u.number rem (max aa bb-k-1),.branch (if aa < bb then 0 else 2))) := by
    rw [Conc.narrow,ha,Option.bind_eq_bind,Option.bind_some,hb,Option.bind_some,hn]
    by_cases same : (aa == bb) = true
    · rw [ite_eq_left same]; dsimp only [Bind.bind,Option.bind,Pure.pure]; rw [ite_eq_left same]
    rw [ite_eq_right same]; dsimp only [Bind.bind,Option.bind,Pure.pure]; rw [ite_eq_right same]
  have tags := SoundnessControl.activeTags h.toActive inv
  have before : Tags p s g bm u a.frameWorld u x inst :=
    SoundnessMemPack.numberTags (SoundnessEffect.Tags.set
      (SoundnessMemPack.numberTags (SoundnessMemPack.stackTags
        (SoundnessMemPack.freshTags h.act tags.1.1 fr st) a.ctx [m,m₂] lo hi) ba k)
      bo trivial) be (count-k-1)
  have ret := tags.2.mono h.ctrl out.scope h.act.realizes
  split at test
  · obtain ⟨_,_,_,pick⟩ := h.pick (n := 1) base.wf rfl rfl
    exact commit inv h.toActive h.expr test .branch pick out.same rfl rfl rfl
      (assemble base h.idx pick (.refl ..) .nil (fun _ m => nomatch m) (fun _ m => nomatch m)
        (fun _ m => nomatch m) ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩ (PCM.op_unit_left _))
      (installTags base before ret pick (.refl ..) .nil (fun _ m => nomatch m)
        (fun _ m => nomatch m) (fun _ _ _ m => nomatch m) .nil (PCM.op_unit_left _))
  rename_i ne
  have smaller : k < max aa bb := by
    rcases Nat.lt_trichotomy aa bb with lt|eq|gt
    · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..))
    · exact False.elim (ne (Nat.beq_eq.mpr eq))
    exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.lt_of_lt_of_le gt (Nat.le_max_left ..))
  have sub : max aa bb-k-1 < count-k-1 := by
    rw [Nat.sub_sub,Nat.sub_sub]
    exact Nat.sub_lt_sub_right smaller (Nat.max_lt.mpr ⟨la,lb⟩)
  have wr : Writes p g s.heap inst u (u.number rem (max aa bb-k-1))
      [(rem,.idx stride (.var m₂) hi)] := by
    refine Writes.set ⟨⟨_,after.range,?_⟩,trivial⟩
    rw [show (UInt64.ofNat (max aa bb-k-1)).toNat = max aa bb-k-1 from UInt64.toNat_ofNat_of_lt (Nat.lt_trans sub after.bound)]; exact sub
  have cl' := out.valsClosed _ _ (Ctx.bindV_val_same be)
  have choose {shared : Bool} {idx}
      (hit : listGet ([{vs := [(rem,.idx stride (.var m₂) hi)]},{},
        {vs := [(rem,.idx stride (.var m₂) hi)],shared := true}] : List Arm) idx =
        some {vs := [(rem,.idx stride (.var m₂) hi)],shared})
      (eq : (if aa < bb then 0 else 2) = idx) : Result p types mmio ext limit s env g c bm zs := by
    rw [eq] at test
    obtain ⟨_,_,_,pick⟩ := h.pick base.wf hit rfl
    have cl₀ := (scope pick.pos.names).2.1.val cl'
    exact commit inv h.toActive h.expr test .branch pick (out.same.trans wr.same) rfl rfl rfl
      (assemble base h.idx pick (.refl ..) wr (singleton cl₀) (fun _ m => nomatch m)
        (fun _ m => nomatch m) ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩ (PCM.op_unit_left _))
      (installTags base before ret pick (.refl ..) wr (singleton cl₀)
        (fun _ m => nomatch m) (by intro r v z mem; cases List.mem_singleton.mp mem; intros; trivial)
        .nil (PCM.op_unit_left _))
  by_cases cmp : aa < bb
  · exact choose (idx := 0) (shared := false) rfl (ite_eq_left cmp)
  exact choose (idx := 2) (shared := true) rfl (ite_eq_right cmp)

private theorem podTags {l o stop pr dep lo hi}
    (idx : index p = some env) (sc : schemaOK env = true)
    (valid : validElem env ty = true) (pod : ty.isPod p.schema = true)
    (res : resolveElem i.poolId ty = some et)
    (align : ty.align? p.wordWidth p.schema = some al) (aligned : ByteRange.aligned ⟨l,o,stop⟩ s.heap.raw al)
    (size : ty.byteSize? p.wordWidth p.schema = some stride) (pos : 0 < stride)
    (first : i.evalPos lo = some o) (last : i.evalPos hi = some stop)
    (le : o ≤ stop) (div : (stop-o) % stride = 0)
    (old : Prov.ValProv p s g bm i t.curView (t.effView r)
      (.ptr byte (.pool pr dep) lo hi) (.ptr l o)) :
    Prov.ValProv p s g bm i t.curView (t.effView r)
      (.ptr ty (.pool pr dep) lo hi) (.ptr l o) := by
  have shape : et.isPod p.schema = true ∧ et.align? p.wordWidth p.schema = some al := by
    cases ty with
    | bits => cases res; exact ⟨pod,align⟩
    | _ => obtain ⟨_,_,eq⟩ := option_bind_some res; cases eq; exact ⟨pod,align⟩
  have sz := (resolvedSize res _).trans size
  intro pid low high u id live a b eq
  cases first.symm.trans a
  cases last.symm.trans b
  cases res.symm.trans eq
  obtain ⟨_,inner,pool,_,vis,der,tags⟩ := old _ _ _ _ id live first last rfl
  refine ⟨rfl,.empty,SoundnessMemPack.subInner ⟨inner,PCM.op_unit_left _⟩ pool,
    WorldVisible.empty _ _,vis,?_,?_⟩
  · intro ne pe get on mode lt
    obtain ⟨sl,mem,src⟩ := der ne pe get on mode lt
    exact ⟨sl,mem,.trans src (.pod rfl shape.1 rfl (Nat.le_refl _) le
      (Nat.le_refl _) shape.2 aligned sz pos div)⟩
  exact SoundnessPureGhost.Tagged.initialized_range idx sc (SoundnessPureGhost.plain_of_pod pod).1
    res valid sz pos le (Nat.dvd_of_mod_eq_zero div)
    (SoundnessPureGhost.Tagged.range_initialized idx sc SoundnessPureGhost.Plain.bits
      (show resolveElem i.poolId byte = some (.bits (.int .u8) true) from rfl) tags)

private theorem brPoolCastPod (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brPoolCastPod ty r n d m) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨v,val,run⟩ := option_bind_some h.run
  cases v <;> try contradiction
  rename_i src own lo hi
  cases own <;> try contradiction
  rename_i pr dep
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨stride,sz,run⟩ := option_bind_some run
  cases run
  obtain ⟨g₁,pod⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨g₂,cl⟩ := Bool.and_eq_true_iff.mp g₁
  obtain ⟨g₃,valid⟩ := Bool.and_eq_true_iff.mp g₂
  obtain ⟨srcEq,len⟩ := Bool.and_eq_true_iff.mp g₃
  cases of_decide_eq_true srcEq
  rw [index_sizeOfElem h.idx] at sz
  rw [(index_sound h.idx).prog] at pod
  obtain ⟨i,ready,tags,ret⟩ := SoundnessControl.Complete.prepareTags h.toActive inv
  have base := prepared h.toActive ready
  obtain ⟨et,al,res,align,ap,pos⟩ := podShape h.idx (Entry.schema h.toActive) ready.total cl pod sz
  have vl : a.ctx.val n = some (.len 1 lo hi) := of_decide_eq_true len
  obtain ⟨z,get,sat,vis⟩ := base.regs _ _ val
  cases z <;> try contradiction
  rename_i l o
  obtain ⟨b,stop,_,_,block,own,first,last,le,bd,_⟩ := sat
  obtain ⟨z',word,sat',vis'⟩ := base.regs _ _ vl
  cases z' <;> try contradiction
  rename_i bytes
  let addr := b.baseAddr + o
  let ptr := attach t d (.ptr l o) (t.deps.get r) (t.deps.get_le r)
  let u := ptr.number m (bytes.toNat/stride)
  have test : Conc.narrow p ft c s t (.brPoolCastPod ty r n d m) =
      some (if addr % al == 0 && bytes.toNat % stride == 0 then (0,s,u,.branch 0)
        else (1,s,t,.branch 1)) := by
    rw [Conc.narrow,sz,Option.bind_eq_bind,Option.bind_some,align,Option.bind_some,
      readNat word,Option.bind_some]
    split
    · rename_i one
      rw [Nat.beq_eq.mp one,Nat.mod_one,moveOne d get]; rfl
    · rw [addressOf (h := s.heap) get block (Nat.le_trans le bd),Option.bind_some,moveOne d get]; rfl
  split at test
  case isFalse => exact empty inv h test rfl
  rename_i yes
  obtain ⟨aok,div⟩ := Bool.and_eq_true_iff.mp yes
  have aligned := Nat.beq_eq.mp aok
  have len' := divLen (i := i) (lo := lo) (hi := hi) (n := bytes.toNat) ⟨sat'⟩ pos (Nat.beq_eq.mp div)
  obtain ⟨o',start,finish',_⟩ := sat'
  cases Option.some.inj (first.symm.trans start)
  rw [Nat.one_mul] at finish'
  have mult : (stop-o) % stride = 0 := by
    rw [Option.some.inj (last.symm.trans finish'),Nat.add_sub_cancel_left]; exact Nat.beq_eq.mp div
  obtain ⟨_,_,Δ,pick⟩ := h.pick (n := 0) base.wf rfl rfl
  have inc := (scope pick.pos.names).2.1
  obtain ⟨pre,range⟩ := Bool.and_eq_true_iff.mp (base.vc _ _ val)
  have clo : (ValTy.ptr ty (.pool pr dep) lo hi).closedIn a.ctx.names = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨cl,(Bool.and_eq_true_iff.mp pre).2⟩,range⟩
  refine finish inv h base tags ret test .branch pick (.refl ..) ?_ (two (inc.val clo) (by have h₀ := inc.val (base.vc _ _ vl); exact h₀)) rfl ?_
  · refine Writes.append (vs := [(d,.ptr ty (.pool pr dep) lo hi)]) (ws := [(m,.len stride lo hi)])
      (u := ptr) (Writes.attach ⟨⟨b,stop,al,stride,block,own,first,last,le,bd,align,aligned,sz,pos,mult⟩,
        ?_⟩) (Writes.set ⟨?_,trivial⟩) pick.pos.nd
    · obtain ⟨pid,stop',u',id,_,last',resolve,back⟩ := vis
      cases Option.some.inj (last.symm.trans last')
      cases resolve
      exact ⟨pid,stop,et,id,first,last,res,fun live =>
        podBack (g := g) h.idx (Entry.schema h.toActive) valid pod res align ⟨_,block,ap,aligned⟩
          sz pos mult (back live)⟩
    have sat := len'.range
    rw [← UInt64.toNat_ofNat_of_lt len'.bound] at sat
    exact sat
  intro k v z mem hit
  cases mem with
  | tail _ mem => cases List.mem_singleton.mp mem; trivial
  | head =>
    have ne : d ≠ m := fun e => (List.nodup_cons.mp pick.pos.nd).1 (List.mem_singleton.mpr e)
    have reg : u.regs.find? d = ptr.regs.find? d := SortedMap.find?_insert_ne _ _ ne
    have rd : ptr.regs.find? d = some (.ptr l o) := SortedMap.find?_insert_same ..
    cases (reg.trans rd).symm.trans hit
    have eff : u.effView d = ptr.effView d := by
      dsimp only [u,ThreadState.number,ThreadState.set,ThreadState.effView,RegDep.get,RegDep.erase]
      rw [SortedMap.find?_erase_ne _ ne]
    rw [eff]
    dsimp only [ptr,attach,ThreadState.effView]
    rw [RegDep.get_set]
    exact podTags (t := t) (r := r) h.idx (Entry.schema h.toActive) valid pod res align
      ⟨_,block,ap,aligned⟩ sz pos first last le mult (tags.2 _ _ _ val get)

private theorem restore {inner cs} (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft cond es x ls)
    (base : Base p types env ft s g a t x i w)
    (test : Conc.narrow p ft c s t cond = some (n,s,u,ev)) (action : LocalAction s g c ev)
    (pick : Pick env a.func ft es x n b y e Δ)
    (st : InstStable x.names i j) (wr : Writes p g s.heap j t u b.vs)
    (vc : ∀ kv ∈ b.vs, kv.2.closedIn Δ = true)
    (eq : b.cs.map Prod.snd = cs)
    (cc : ∀ v ∈ cs, v.closedIn Δ = true ∧ ordinary v)
    (tags : Tags p s g bm t w t x i)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (ports : Ports p s g bm j u b.vs)
    (caps : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView j cs inner)
    (join : PCM.op inner w = some a.frameWorld) : Result p types mmio ext limit s env g c bm zs := by
  subst cs
  have ord : Ordinary (b.cs.map Prod.snd) := by
    intro v m; have ok := (cc v m).2
    cases v <;> first | rfl | cases ok
  have res := caps.toCapListVis
  refine commit inv h.toActive h.expr test action pick wr.same wr.cur wr.acq wr.rel
    (assemble base h.idx pick st wr vc (fun _ m => (cc _ m).1) ord ⟨res,Caps.link res,?_⟩ join)
    (installTags base tags ret pick st wr vc ord ports caps join)
  intro v m; have ok := (cc v m).2
  cases v <;> first | trivial | cases ok

section
open Opening
variable {pd : PackDecl} {arm : PackArm} {en : PackEntry} {ps : List PoolRef}
  {pv : Nat} {tag tok : Option Nat} {slots : List Nat} {deps : List Bool}
  {owner : PackOwner PoolRef} {rest : WorldPerm} {q : NomQuant}
  {vals zeros : List V} {caps : List C} {wits : ExistsWits}

private theorem slotsChecked
    (src : packIn x pd k ps pv tag slots tok = some (deps,owner,y)) :
    slotDeps x k ps pv slots owner = some deps ∧
      afterSlots x pd k ps pv tok owner deps = some (deps,owner,y) := by
  cases tag with
  | none => exact SoundnessMemPack.Opening.slotCheck src
  | some r =>
    obtain ⟨_,_,src⟩ := option_bind_some src
    dsimp only at src
    cases hr : x.val r <;> rw [hr] at src <;> try cases src
    rename_i val
    cases val <;> try cases src
    rename_i _ _ _ o
    obtain ⟨_,eq,src⟩ := option_bind_some src
    cases eq
    obtain ⟨_,_,src⟩ := option_bind_some src
    have norm : (slotDeps x k ps pv slots o >>= afterSlots x pd k ps pv tok o) =
        some (deps,owner,y) := by
      cases o with
      | own => exact src
      | ro => cases tok <;> exact src
    obtain ⟨ds,map,use⟩ := option_bind_some norm
    cases o with
    | own =>
      obtain ⟨_,_,step⟩ := option_bind_some use
      obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq; exact ⟨map,use⟩
    | ro =>
      obtain ⟨_,_,step⟩ := option_bind_some use
      cases tok <;> try cases step
      obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq; exact ⟨map,use⟩

private abbrev Marks := SoundnessMemPack.Opening.Marks
variable {e : PackEntry} {a : Activation}

private theorem ownMarks {rest}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (ok : validArm env pd arm = true)
    (input : Input p g s t a pd arm k ps pv slots deps .own x e rest)
    (src : packIn a.ctx pd k ps pv tag slots tok = some (deps,.own,x))
    (fr : Fresh a.ctx.names q) (ren : rename arm.existsQuant q = some wits)
    (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    Marks p s g bm t a x slots (enter a.inst e arm q) vals zeros caps := by
  obtain ⟨map,use⟩ := slotsChecked src
  have inv := armInv run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  have rel := agree fr ren input.arity input.closed ids
  refine ⟨?_,?_,?_⟩
  · intro j r ty z atR atT hr
    obtain ⟨_,en,hit,ref,slot,_⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    cases hr.symm.trans hit
    have lt : j < arm.valTypes.length := by
      rw [← inv.count]; exact (List.getElem?_eq_some_iff.mp atT).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,test⟩ := inv.value j _ gv
    cases get.symm.trans atT
    have entry : Prov.EntryValProv p s g bm (atView t deps j r) e := SoundnessMemPack.Opening.slotInput input tags map atR hr
    have tag := SoundnessMemPack.slotValueTag entry input.sat gv slot
    have cl := ((armClosed ok).1 _ (List.mem_append_left _ (List.mem_of_getElem? gv))).2
    rw [← storedVal] at tag
    have post := SoundnessMemPack.Agree.tagVal rel cl tag
    rw [callerVal] at post
    exact SoundnessMemPack.Opening.depTag (View.le_join_left _ _) test post
  · intro z mem
    rw [inv.zero] at mem
    obtain ⟨v,m,rfl⟩ := mem_map_elim mem
    rw [← callerVal a.inst ps wits v]
    have zero := (armFacts ok).2.1 v m
    cases v <;> first | rfl | cases zero
  rw [inv.capList ok (enter a.inst e arm q)]
  obtain ⟨_,test,step⟩ := option_bind_some use
  obtain ⟨_,step,eq⟩ := option_bind_some step; cases eq
  cases tok with
  | none =>
    cases step
    have cp : pd.isCopy = true := by
      cases cp : pd.isCopy <;> rw [cp] at test <;> first | rfl | cases test
    have empty := List.isEmpty_iff.mp (allOk cp arm (List.mem_of_getElem? ((listGet_eq ..).symm.trans input.sat.arm)))
    rw [empty]
    exact ⟨_,_,.nil,tags.1,PCM.op_unit_left _⟩
  | some d =>
    obtain ⟨_,use,eq⟩ := option_bind_some step; cases eq
    obtain ⟨_,_,cap,tail,op⟩ := SoundnessMemPack.extractTag (Ctx.useC_iff.mp use) tags.1
    cases cap with
    | other _ _ _ bad => cases bad
    | pack ref sat _ inner =>
      cases Phi.sameEntry input.ref ref rfl
      cases input.sat.decl.symm.trans sat.decl
      cases input.sat.arm.symm.trans sat.arm
      refine ⟨_,_,SoundnessMemPack.Agree.tagList rel rfl (armClosed ok).2 ?_,tail,op⟩
      rw [SoundnessMemPack.storedCaps]; exact inner

private theorem roMarks {rest pool}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (wf : s.heap.raw.wellFormed p.wordWidth = true)
    (ok : validArm env pd arm = true)
    (input : Input p g s t a pd arm k ps pv slots deps (.ro pool) x e rest)
    (src : packIn a.ctx pd k ps pv tag slots tok = some (deps,.ro pool,x))
    (fr : Fresh a.ctx.names q)
    (run : roArmTypes env pool ps arm q deps = some (vals,zeros,caps)) :
    Marks p s g bm t a x slots (enter a.inst e arm q) vals zeros caps := by
  obtain ⟨map,use⟩ := slotsChecked src
  have proj := roArmTypes_sound run
  obtain ⟨_,_,_,_,ids⟩ := input.ref
  obtain ⟨_,_,pid,hp,outer⟩ := input.transfer
  have st := stable fr a.inst e arm
  have rel : Phi.Rel (enter a.inst e arm q) e arm ps q pool pid := by
    refine ⟨?_,(args st input.closed).trans ids,fun _ => pos fr proj.positions.symm,
      fun _ => pack fr proj.packs.symm⟩
    rw [Inst.poolId,st.evalPoolRef input.transfer.2.1]; exact hp
  refine ⟨?_,SoundnessMemPack.Opening.roZeros proj.witnesses (fun _ m => nomatch m),?_⟩
  · intro j r ty z atR atT hr
    have lt : j < arm.valTypes.length := by
      rw [← List.length_zipIdx (l := arm.valTypes),← (mapM_inv proj.values).1]; exact (List.getElem?_eq_some_iff.mp atT).elim fun h _ => h
    have gv := List.getElem?_eq_getElem lt
    obtain ⟨_,get,step⟩ := proj.atIndex gv
    cases get.symm.trans atT
    obtain ⟨_,en,hit,ref,slot,_,key,frozen⟩ := input.args j r atR
    cases Phi.sameEntry input.ref ref rfl
    cases hr.symm.trans hit
    cases hp.symm.trans key
    exact SoundnessMemPack.Phi.projectTag ⟨outer,frozen outer.live,input.sat⟩
      (SoundnessMemPack.Opening.slotInput input tags map atR hr pid hp outer.live) rel wf ok gv slot step rfl
  rw [proj.caps]
  obtain ⟨_,_,step⟩ := option_bind_some use
  cases tok <;> try cases step
  obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq
  exact ⟨_,_,.nil,tags.1,PCM.op_unit_left _⟩

private theorem unpackPorts {ds ws : List Nat}
    (unpack : t.unpack slots ds ws = some u)
    (len : ds.length = vals.length)
    (nd : (((ds ++ ws).zip (vals ++ zeros)).map Prod.fst).Nodup)
    (wlen : ws.length = zeros.length) (count : vals.length ≤ slots.length)
    (marks : Marks p s g bm t a x slots i vals zeros caps) :
    Ports p s g bm i u ((ds ++ ws).zip (vals ++ zeros)) := by
  rw [Pack.zipAppend len] at nd ⊢
  rw [List.map_append,List.map_fst_zip (Nat.le_of_eq len),List.map_fst_zip (Nat.le_of_eq wlen)] at nd
  rw [ThreadState.unpack] at unpack
  obtain ⟨v,mv,eq⟩ := option_bind_some unpack; cases eq
  intro d ty z mem hit
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨j,atD,atT⟩ := Pack.memberZip left
    obtain ⟨r,atR⟩ := sized atT count
    have lt := (List.getElem?_eq_some_iff.mp atD).elim fun h _ => h
    obtain ⟨same,put⟩ := Port.moved mv (splitNodup nd).1
    obtain ⟨reg,view⟩ := put _ _ _ atD ((List.getElem?_take_of_lt lt).trans atR)
    obtain ⟨cur,_,kept⟩ := Port.filled v ws .zeroSlot
    obtain ⟨rd,eff⟩ := kept d (fun m => (splitNodup nd).2.2 d (List.mem_of_getElem? atD) d m rfl)
    rw [cur,same,eff,view]
    exact marks.1 _ _ _ _ atR atT ((rd.trans reg).symm.trans hit)
  have zero := marks.2.1 ty (List.of_mem_zip right).2
  cases ty <;> first | exact True.intro | cases zero

end

private theorem brOpenPack {ps pv tag slots tok specs}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brOpenPack k ps pv tag slots tok specs) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨pd,get,run⟩ := option_bind_some h.run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨⟨deps,o,z⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
  obtain ⟨non,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
  have nonunit : pd.disc ≠ .unit := fun e => by rw [e] at non; cases non
  have decl := (index_packs h.idx k).symm.trans get
  obtain ⟨shape,valid⟩ := Static.pack_valid h.idx (checkedPacks h.idx h.wf.verified) get
  obtain ⟨en,arm,rest,input,tg,tagEq⟩ :=
    Pack.input (context h.toActive) decl nonunit shape inp
  have disc := Pack.discriminate input tg tagEq
  have armAt := (listGet_eq ..).symm.trans input.sat.arm
  have ok := valid _ (List.mem_of_getElem? armAt)
  obtain ⟨spec,atSpec⟩ := sized armAt (Nat.le_of_eq (Nat.beq_eq.mp len))
  obtain ⟨b,atB,step⟩ := (mapM_inv map).2 _ _ (zipIndex armAt atSpec)
  let bind := fun (args : List V × List V × List C) => do
    guard (spec.valDsts.length == args.1.length)
    armOf (spec.valDsts ++ spec.zeroWitDsts) (args.1 ++ args.2.1) spec.capDsts args.2.2 spec.binders
  have norm : (Opening.projectArm env arm ps spec.binders deps o >>= bind) = some b := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨vals,zeros,caps⟩,proj,run⟩ := option_bind_some norm
  obtain ⟨_,check,bind⟩ := option_bind_some run
  obtain ⟨_,guarded,eq⟩ := option_bind_some bind; cases eq
  have left : spec.valDsts.length = vals.length := Nat.beq_eq.mp (passed check)
  obtain ⟨all,caplen⟩ := Bool.and_eq_true_iff.mp (passed guarded)
  have total := Nat.beq_eq.mp all
  rw [List.length_append,List.length_append,left] at total
  have base := spent h.toActive input.spent trivial input.rest
  obtain ⟨_,_,Δ,pick⟩ := h.pick base.wf ((listGet_eq ..).trans atB) rfl
  obtain ⟨out,closed⟩ := Pack.project (context h.toActive).heap.heap.geometry ok input pick.pos.names proj
  obtain ⟨u,unpack,wr⟩ := Pack.unpack out left (Nat.add_left_cancel total) pick.pos.nd
  have tags := SoundnessControl.activeTags h.toActive inv
  have marks : Marks p s g bm t a.toActivation x slots (Opening.enter a.inst en arm spec.binders)
      vals zeros caps := by
    have fr := (scope pick.pos.names).1
    rw [input.names] at fr
    cases o with
    | own =>
      obtain ⟨_,ren,run⟩ := option_bind_some proj
      exact ownMarks tags.1.1 ok input inp fr ren run
    | ro => exact roMarks tags.1.1 (context h.toActive).heap.heap.geometry ok input inp fr proj
  obtain ⟨_,_,capTags,tail,sum⟩ := marks.2.2
  have pre := spent h.toActive input.spent trivial tail.toCapListVis
  have vsEq : x.vs = a.ctx.vs := by
    rcases input.spent with rfl|⟨_,tk⟩
    · rfl
    exact (SoundnessMemPack.Transfer.EditOk.take tk trivial).vs
  refine restore inv (ev := .branch en.armIdx) h pre ?_ .branch pick ?_ wr ?_
    (List.map_snd_zip (Nat.le_of_eq (Nat.beq_eq.mp caplen).symm)) closed.capsOk
    ⟨tail,fun _ _ _ hit => tags.1.1.2 _ _ _ (by rw [Ctx.val,vsEq] at hit; exact hit)⟩ tags.2
    (unpackPorts unpack left pick.pos.nd (Nat.add_left_cancel total) out.count marks) capTags sum
  · rw [Conc.narrow,decl,Option.bind_eq_bind,Option.bind_some,disc,Option.bind_eq_bind,Option.bind_some,
      listGet_eq,atSpec,Option.bind_eq_bind,Option.bind_some,unpack]; rfl
  · have fr := (scope pick.pos.names).1
    have ns : x.names = a.ctx.names := input.names
    rw [ns] at fr ⊢
    exact (Opening.stable fr ..).symm
  intro kv m
  exact (List.mem_append.mp (List.of_mem_zip m).2).elim (closed.values _) (closed.witnesses _)

namespace Match
open SoundnessBranch.Match
open SoundnessMemPack.Transfer (Site site readCell poolLink singleton readSize)
variable {l off one cap idx : Nat} {ps : List PoolRef} {cl : ContainerLayout}
  {arm : ArmLayout} {lo hi : PosExpr} {owner : Owner PoolRef}

open SoundnessEffect (Factor)

private theorem splitCell {cell m fs ds cs}
    (act : Active p types s c t env g a ft)
    (tk : a.ctx.take cap = some (.mem (.data k ps) cell lo hi (.read m),x))
    (get : env.layouts.get k = some cl)
    (adr : address env a.ctx r one = some ⟨.data k ps,.cell cell,lo,hi⟩)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.cell cell) lo hi l off cl.byteSize)
    (disc : s.heap.raw.discArm p.wordWidth l off cl.disc = some idx)
    (run : pieces env x k ps cell one (.read m) (some idx) fs ds = some cs)
    (res : Prov.TagCapLive p s g bm t.tid t.frameId t.curView a.inst
      (.mem (.data k ps) cell lo hi (.read m)) w) :
    Prov.TagCapListLive p s g bm t.tid t.frameId t.curView a.inst cs w ∧
    ∀ v ∈ cs, v.closedIn a.ctx.names = true ∧ ordinary v := by
  obtain ⟨_,_,_,_,o,_,val,rfl⟩ := SoundnessPureGhost.parse_pieces act.idx (Entry.schema act) run
  cases Option.some.inj (get.symm.trans ((index_layouts act.idx _).trans (SoundnessPureGhost.LayoutOf.look o)))
  obtain ⟨_,_,sz,ptr⟩ := addressInv adr
  rw [Env.sizeOfElem,get] at sz
  cases sz
  unfold Ctx.val at val
  rw [(SoundnessMemPack.Transfer.EditOk.take tk trivial).vs] at val
  cases Option.some.inj (ptr.symm.trans val)
  refine ⟨?_,fun v mv => ⟨SoundnessPureGhost.arm_closed mv (act.act.capsClosed _ _ (Ctx.take_inv tk).1),?_⟩⟩
  · have source : SoundnessPureGhost.Resource p s g g.log t a
        (.mem (.data k ps) cell lo hi (.read m)) w := res.toCapVis
    obtain ⟨_,_,⟨br,resolved,live,_,_,align,ok,_⟩,mode⟩ := SoundnessPureGhost.mem_extent source
    cases Option.some.inj (br.symm.trans (atR.cell _ rfl))
    obtain ⟨qs,ids,eq⟩ := option_bind_some resolved
    cases eq
    rw [ElemTy.align?,(SoundnessPureGhost.LayoutOf.look o)] at align
    cases align
    have room : SoundnessPureGhost.Room s.heap.raw a.inst cl cell lo hi l off :=
      SoundnessPureGhost.Room.mk (byteRange_inv (atR.cell _ rfl)).1 atR.first atR.last live ok
    obtain ⟨_,flat⟩ := mode (Nat.lt_add_of_pos_right atR.pos)
    obtain ⟨inner,pay,join⟩ := (SoundnessPureGhost.Tagged.parent_law (Entry.schema act) o room ids flat).mp res
    cases pay with
    | data decl _ _ _ read sel pl fields =>
      cases Option.some.inj ((SoundnessPureGhost.LayoutOf.look o).symm.trans decl)
      cases Option.some.inj (disc.symm.trans read)
      cases Option.some.inj ((SoundnessPureGhost.LayoutOf.get o).symm.trans sel)
      exact (SoundnessPureGhost.Tagged.arm_law (Entry.schema act) o room ids flat).mpr
        ⟨⟨.inr (.inr disc),fun _ _ => pl⟩,inner,fields,join⟩
  have ord := (SoundnessPureGhost.arm_ordinary mv).1
  cases v <;> first | trivial | cases ord

private theorem cell {cell m} {ss : List MatchArmSpec}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brMatch k r one cap (.cell ss)) es x ls)
    (adr : address env a.ctx r one = some ⟨.data k ps,.cell cell,lo,hi⟩)
    (get : env.layouts.get k = some cl) (nu : cl.disc ≠ .unit)
    (tk : a.ctx.take cap = some (.mem (.data k ps) cell lo hi (.read m),x))
    (len : ss.length = cl.arms.length)
    (map : ss.zipIdx.mapM (fun (b,j) => do
      let cs ← pieces env x k ps cell one (.read m) (some j) b.outFields b.outPads
      armOf [] [] (b.outTag::(b.outFields ++ b.outPads)) cs) = some ls) :
    Result p types mmio ext limit s env g c bm zs := by
  have ctx := context h.toActive
  have lay := Static.layout_of_get h.idx ctx.schema get
  have decl := (index_layouts h.idx _).symm.trans get
  obtain ⟨l,off,n,atR⟩ := site ctx adr
  have size := atR.size
  rw [ElemTy.byteSize?,decl] at size
  cases size
  have tags := SoundnessControl.activeTags h.toActive inv
  obtain ⟨old,rest,res,tail,op⟩ := SoundnessMemPack.extractTag tk tags.1.1.1
  obtain ⟨_,_,sum⟩ := option_bind_some h.prod
  have seen := (WorldVisible.factor op (WorldVisible.factor sum h.thread.views.readable.toWorldVisible).1).1
  obtain ⟨_,_,_,_,span,el,vis,bytes,outer⟩ := readCell atR seen res.toCapVis
  obtain ⟨_,_,eq⟩ := option_bind_some span.2.1
  cases eq
  cases el with
  | data look _ read sel _ =>
    cases Option.some.inj (decl.symm.trans look)
    rename_i idx arm inner
    obtain ⟨bs,rd,decode⟩ := observe (r := r) (t := t) h.idx lay nu sel ctx.heap.consistent
      (vis.mono (View.left _ _)) read
    obtain ⟨spec,atSpec⟩ := sized ((listGet_eq ..).symm.trans sel) (Nat.le_of_eq len.symm)
    obtain ⟨b,atB,step⟩ := (mapM_inv map).2 _ _ (SoundnessMemPack.zipAt atSpec)
    obtain ⟨cs,pieces,bind⟩ := option_bind_some step
    obtain ⟨_,guard,eq⟩ := option_bind_some bind
    cases eq
    have length := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (passed guard)).2
    have base := spent h.toActive (.inr ⟨cap,tk⟩) trivial tail.toCapListVis
    obtain ⟨_,_,_,pick⟩ := h.pick base.wf ((listGet_eq ..).trans atB) rfl
    obtain ⟨bundle,closed⟩ := splitCell h.toActive tk get adr atR read pieces res
    let d := discRange p.wordWidth cl.disc 0
    have fac : Factor old a.threadWorld := (show Factor old a.frameWorld from ⟨_,op⟩).trans ⟨_,sum⟩
    have action := access h.toActive (by rw [h.expr]; rfl) atR lay nu sel (vis.mono (View.left _ _))
      (.inl (cellBytes bytes ((show Factor _ old from ⟨_,outer⟩).trans fac)))
    refine restore inv (ev := .ordLoad l (off+d.1) d.2) h base ?_ action pick (.refl ..)
      .nil (fun _ m => nomatch m) (List.map_snd_zip (Nat.le_of_eq length.symm)) ?_
      ⟨tail,fun _ _ _ hit => tags.1.1.2 _ _ _ (by
        rw [Ctx.val,(SoundnessMemPack.Transfer.EditOk.take tk trivial).vs] at hit; exact hit)⟩
      tags.2 (fun _ _ _ m => nomatch m) bundle op
    · rw [Conc.narrow,Conc.matchArm,atR.table]
      dsimp only [Bind.bind,Option.bind]
      rw [show _root_.guard (k == k) = some () from by unfold _root_.guard; rw [ite_eq_left (show (k == k) = true from Nat.beq_eq.mpr rfl)]; rfl]
      dsimp only [Option.bind]
      rw [decl,atR.ptr]
      dsimp only [Option.bind]
      rw [rd]; dsimp only [Option.bind]; rw [decode]; dsimp only [Option.bind]
      rw [sel]; dsimp only [Option.bind]; rw [listGet_eq,atSpec]; rfl
    intro v m
    have inc := (scope pick.pos.names).2.1
    have names := (SoundnessMemPack.Transfer.EditOk.take tk trivial).names
    rw [names] at inc
    exact ⟨inc.cap (closed _ m).1,(closed _ m).2⟩

variable {pr : PoolRef} {dep : Bool}

private theorem fieldTags {x : Dest}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (ctx : Context p types env ft g s t a.toActivation a.threadWorld)
    (get : env.layouts.get k = some cl)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.pool pr dep) lo hi l off cl.byteSize)
    (read : s.heap.raw.discArm p.wordWidth l off cl.disc = some idx) (sel : listGet cl.arms idx = some arm)
    (mem : x.2 ∈ arm.fields) (run : ports env ps (.pool pr dep) lo x = some vs) :
    ∀ u : ThreadState, u.curView = t.curView → u.effView r = t.effView r →
      (vs.map Prod.fst).Nodup → Ports p s g bm a.inst (project l off r u x) vs := by
  obtain ⟨⟨d,e⟩,f⟩ := x
  change f ∈ arm.fields at mem
  have lay := Static.layout_of_get ctx.index ctx.schema get
  obtain ⟨j,hf⟩ := atIndex mem
  obtain ⟨n,ok,positive,bound⟩ := fieldGeometry (layout_arm lay sel).1 ((listGet_eq _ j).trans hf)
  have size : env.sizeOfElem f.ty = some n := ok.size
  rw [index_sizeOfElem ctx.index] at size
  rw [index_layouts ctx.index] at get
  obtain ⟨_,vals,eq⟩ := option_bind_some run
  obtain ⟨_,sz,pair⟩ := option_bind_some vals
  dsimp only at sz
  rw [index_sizeOfElem ctx.index,fieldType,mapSize,size] at sz
  cases sz; cases pair; cases eq
  have hv := atR.reg

  intro u cur eff nd d' v z m hit
  cases m with
  | tail _ m => cases List.mem_singleton.mp m; trivial
  | head =>
    have ne : d ≠ e := fun eq => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr eq)
    let w := u.derived d (.ptr l (off+f.off)) [r]
    change (w.regs.insert e _).find? d = some z at hit
    rw [SortedMap.find?_insert_ne _ _ ne] at hit
    cases (show w.regs.find? d = some (.ptr l (off+f.off)) from SortedMap.find?_insert_same ..).symm.trans hit
    have same : (w.set e .zeroSlot).effView d = w.effView d := by
      dsimp only [ThreadState.effView,ThreadState.set,RegDep.get,RegDep.erase]
      rw [SortedMap.find?_erase_ne _ ne]
    have incl : (t.effView r).le (w.effView d) := by
      rw [← eff]
      dsimp only [w,ThreadState.effView,ThreadState.derived]
      rw [RegDep.get_set]
      exact View.join_le (View.left _ _) (View.trans (View.left _ _) (View.right _ _))
    dsimp only [SoundnessBranch.Match.project,ThreadState.field]
    rw [same]
    refine Prov.ValProv.mono_view (cur := t.curView) ?_ (by rw [← cur]; exact View.refl _) incl
    obtain ⟨z,hr,_,vis⟩ := ctx.act.regsSat _ _ hv
    have ptr := atR.ptr
    rw [ThreadState.ptr,hr] at ptr
    cases z <;> try contradiction
    cases ptr
    obtain ⟨_,_,_,_,_,_,res,_⟩ := vis
    have tag := tags.2 _ _ _ hv hr
    intro pid x y et id live a b field
    obtain ⟨_,_,pool,wv,rv,der,range⟩ := tag _ _ _ _ id live atR.first atR.last res
    obtain ⟨qs,run,eq⟩ := option_bind_some res
    cases eq
    cases (resolveField run f).symm.trans field
    cases (shiftPos atR.first _).symm.trans a
    have high := shiftPos atR.first (f.off+n)
    rw [← Nat.add_assoc] at high
    cases high.symm.trans b
    generalize stop : off+cl.byteSize = endPos at range
    cases range with
    | nil => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right atR.pos) stop)
    | cons _ _ hd _ op =>
      cases hd with
      | data decl ar _ _ disc sa _ fields =>
        rw [get] at decl; cases decl
        rw [read] at disc; cases disc
        rw [sel] at sa; cases sa
        obtain ⟨_,_,res,elem,fac⟩ := fields.mem mem
        cases SoundnessMemPack.fieldUnique res
        have sub := Prov.Factor.trans fac ⟨_,op⟩
        have le : off+f.off+n ≤ off+cl.byteSize := by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _
        exact ⟨rfl,_,SoundnessMemPack.subInner sub pool,worldFactor sub wv,
          ⟨fun _ h k => rv.caught _ (Nat.le_trans (Nat.le_add_right ..) h) (Nat.lt_of_lt_of_le k le)⟩,
          SoundnessMemPack.subDerived der (Nat.le_add_right ..) le (.field get ar rfl read
            sel mem res ((mapSize ..).trans size) positive bound rfl),
          .cons ((mapSize ..).trans size) positive elem .nil (PCM.op_unit_right _)⟩

private theorem fieldsTags {xs : List Dest} {rows : List ValPorts}
    (tags : Tags p s g bm t a.frameWorld t a.ctx a.inst)
    (ctx : Context p types env ft g s t a.toActivation a.threadWorld)
    (get : env.layouts.get k = some cl)
    (atR : Site p ft g s t a.toActivation r (.data k ps) (.pool pr dep) lo hi l off cl.byteSize)
    (read : s.heap.raw.discArm p.wordWidth l off cl.disc = some idx) (sel : listGet cl.arms idx = some arm)
    (sub : ∀ x ∈ xs, x.2 ∈ arm.fields)
    (run : xs.mapM (ports env ps (.pool pr dep) lo) = some rows) :
    ∀ u : ThreadState, u.curView = t.curView → u.effView r = t.effView r →
      (rows.flatten.map Prod.fst).Nodup → r ∉ rows.flatten.map Prod.fst →
      Ports p s g bm a.inst (xs.foldl (project l off r) u) rows.flatten := by
  induction xs generalizing rows with
  | nil => cases run; exact fun _ _ _ _ _ _ _ _ m => nomatch m
  | cons x xs ih =>
    rw [mapM_cons] at run
    obtain ⟨vs,head,run⟩ := option_bind_some run
    obtain ⟨ws,tail,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨cl,wr⟩ := field ctx get atR read sel (sub x (.head _)) head
    have tailTags := ih (fun _ m => sub _ (.tail _ m)) tail
    have wt := (fields ctx get atR read sel (fun _ m => sub _ (.tail _ m)) tail).2
    rw [List.flatten_cons]
    intro u cur eff nd fresh
    have nd' := splitNodup ((List.map_append ..) ▸ nd :
      (vs.map Prod.fst ++ ws.flatten.map Prod.fst).Nodup)
    rw [List.map_append] at fresh
    have left := fun m => fresh (List.mem_append_left _ m)
    have first := wr u cur eff nd'.1 left
    have next := wt _ (first.cur.trans cur) ((first.outside _ left).2.trans eff) nd'.2.1
      (fun m => fresh (List.mem_append_right _ m))
    intro d v z mem hit
    rcases List.mem_append.mp mem with m|m
    · have ne : d ∉ ws.flatten.map Prod.fst :=
        fun h => nd'.2.2 d (Entry.inFst m) d h rfl
      obtain ⟨reg,view⟩ := next.outside _ ne
      dsimp only [List.foldl] at view reg
      rw [List.foldl_cons,view]
      have eq := next.cur
      dsimp only [List.foldl] at eq
      rw [eq]
      exact fieldTags tags ctx get atR read sel (sub x (.head _)) head u cur eff nd'.1 _ _ _ m
        (reg.symm.trans hit)
    exact tailTags _ (first.cur.trans cur) ((first.outside _ left).2.trans eff) nd'.2.1
      (fun m => fresh (List.mem_append_right _ m)) _ _ _ m hit

private theorem pool {ss : List (List (Nat × Nat))}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brMatch k r one cap (.pool ss)) es a.ctx ls)
    (adr : address env a.ctx r one = some ⟨.data k ps,.pool pr dep,lo,hi⟩)
    (get : env.layouts.get k = some cl) (nu : cl.disc ≠ .unit)
    (ok : a.ctx.pool cap pr = true) (len : ss.length = cl.arms.length)
    (map : (ss.zip cl.arms).mapM (fun (ds,b) => do
      guard (ds.length == b.fields.length)
      let rows ← (ds.zip b.fields).mapM (ports env ps (.pool pr dep) lo)
      return {vs := rows.flatten : Arm}) = some ls) :
    Result p types mmio ext limit s env g c bm zs := by
  have ctx := context h.toActive
  have lay := Static.layout_of_get h.idx ctx.schema get
  have decl := (index_layouts h.idx _).symm.trans get
  obtain ⟨l,off,n,atR⟩ := site ctx adr
  have size := atR.size
  rw [ElemTy.byteSize?,decl] at size
  cases size
  obtain ⟨j,arm,read,sel,seen⟩ := poolRead ctx decl atR ok
  obtain ⟨bs,rd,decode⟩ := observe h.idx lay nu sel ctx.heap.consistent seen read
  have armAt := (listGet_eq ..).symm.trans sel
  obtain ⟨ds,atD⟩ := sized armAt (Nat.le_of_eq len.symm)
  obtain ⟨b,atB,step⟩ := (mapM_inv map).2 _ _ (zipIndex atD armAt)
  obtain ⟨_,gd,step⟩ := option_bind_some step
  obtain ⟨rows,proj,eq⟩ := option_bind_some step
  cases eq
  obtain ⟨_,_,_,pick⟩ := h.pick h.act.context ((listGet_eq ..).trans atB) rfl
  obtain ⟨vc,wr⟩ := fields ctx get atR read sel (fun _ m => (List.of_mem_zip m).2) proj
  have cl' := fun kv m => (scope pick.pos.names).2.1.val (vc kv m)
  have blank := (pick.pos.put cl' (fun _ m => nomatch m)).2.blank
  have fresh := fun m => (by have eq := blank r m; rw [atR.reg] at eq; contradiction : False)
  let d := discRange p.wordWidth cl.disc 0
  have action := access h.toActive (by rw [h.expr]; rfl) atR lay nu sel seen (.inr ⟨pr,dep,cap,rfl,ok⟩)
  have tags := SoundnessControl.activeTags h.toActive inv
  refine finish inv (ev := .ordLoad l (off+d.1) d.2) h (start h.toActive) tags.1.1 tags.2 ?_ action pick (.refl ..)
    (wr t rfl rfl pick.pos.nd fresh) cl' rfl
    (fieldsTags tags.1.1 ctx get atR read sel (fun _ m => (List.of_mem_zip m).2) proj t rfl rfl pick.pos.nd fresh)
  rw [Conc.narrow,Conc.matchArm,atR.table]
  dsimp only [Bind.bind,Option.bind]
  rw [show guard (k == k) = some () from by unfold guard; rw [ite_eq_left (show (k == k) = true from Nat.beq_eq.mpr rfl)]; rfl]
  dsimp only [Option.bind]
  rw [decl,atR.ptr]
  dsimp only [Option.bind]
  rw [rd]; dsimp only [Option.bind]; rw [decode]; dsimp only [Option.bind]
  rw [sel]; dsimp only [Option.bind]; rw [listGet_eq,atD]; dsimp only [Option.bind]
  rw [gd]; rfl
end Match

private theorem brMatch {one cap ss}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brMatch k r one cap ss) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨_,adr,run⟩ := option_bind_some h.run
  split at run <;> try contradiction
  rename_i id ps owner lo hi
  obtain ⟨cl,get,run⟩ := option_bind_some run
  obtain ⟨_,gd,after⟩ := option_bind_some run
  obtain ⟨eq,nu⟩ := Bool.and_eq_true_iff.mp (passed gd)
  cases Nat.beq_eq.mp eq
  have non : cl.disc ≠ .unit := fun e => by rw [e] at nu; cases nu
  have run := after
  cases owner <;> cases ss <;> dsimp only at run <;> try contradiction
  · obtain ⟨v,capEq,rest⟩ := option_bind_some run
    cases v <;> try cases rest
    rename_i m
    have run := rest
    obtain ⟨_,take,run⟩ := option_bind_some run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
    obtain ⟨_,map,out⟩ := option_bind_some run
    cases out
    cases m <;> try contradiction
    exact Match.cell inv h adr get non (Ctx.useC_iff.mp take) (Nat.beq_eq.mp len) map
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨ok,len⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨_,map,eq⟩ := option_bind_some run
  cases eq
  exact Match.pool inv h adr get non ok (Nat.beq_eq.mp len) map

namespace Alloc
open SoundnessBranch.Alloc ReleaseFrame
variable {addr minA l cell low high len ptr ar mem base : Nat}

private theorem allocatedTags {s' : ConcState} {g' : ConcGhost}
    (act : Active p types s c t env g a ft)
    (pick : Pick env a.func ft es a.ctx 0 (success minA cell low high len ptr ar mem base) y e Δ)
    (res : Block p.wordWidth s addr n al l h)
    (pos : 0 < n) (pow : pow2 minA = true) (dv : minA ∣ al)
    (exp : Expand l n false a.frameWorld fw) (heap : s'.heap = h)
    (old : Tags p s' g' bm t a.frameWorld t a.ctx a.inst)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func a.inst) a.rootRet a.saved) :
    Tags p s' g' bm t fw (stackRegs t len ptr ar l n) y (stackInst a.inst cell low high l n) ∧
    Prov.StackRetProv p (RetSpec.ofFunc a.func (stackInst a.inst cell low high l n)) a.rootRet a.saved := by
  subst h
  have fresh : a.ctx.fresh {cells := [cell],pos := [low,high]} = some {a.ctx with names := Δ} := by
    have ns : extend a.ctx.names {cells := [cell],pos := [low,high]} = some Δ := pick.pos.names
    rw [Ctx.fresh,ns]; rfl
  obtain ⟨st,id,first,last,closed,cl,ch⟩ := stackFresh (l := l) fresh a.inst n
  let i := stackInst a.inst cell low high l n
  have range := rangeEq id first last (Nat.zero_le _)
  have live : ByteRange.live ⟨l,0,n⟩ s'.heap.raw := ⟨_,res.found,fun _ => rfl,Nat.zero_le _,Nat.le_refl _⟩
  have owner : Prov.TagCapLive p s' g' bm t.tid t.frameId t.curView i (.base cell (.var low) (.var high))
      (Root l false) := by
    refine .other ?_ ⟨_,_,range,res.found,rfl,rfl,rfl,pos,rfl,rfl⟩ trivial trivial
    change (i.evalNom .cell cell).map WorldPerm.basePerm = some (Root l false)
    unfold i
    rw [id]; rfl
  have bytes : Prov.TagCapLive p s' g' bm t.tid t.frameId t.curView i
      (.mem byte cell (.var low) (.var high) .uninit) (slotRange l 0 n .uninit) := by
    refine .other ?_ ⟨_,byte.mapPool (fun _ => 0),range,rfl,live,1,1,rfl,
      ⟨_,res.found,Nat.zero_lt_one,Nat.mod_one _⟩,rfl,Nat.zero_lt_one,Nat.mod_one _⟩ trivial trivial
    rw [denoteFlatCap,range]
    · dsimp only [Bind.bind,Option.bind,ByteRange.flatWorld]
      rw [ite_eq_right (fun bad : (0 == n) = true => Nat.ne_of_lt pos (Nat.beq_eq.mp bad))]; rfl
    · intros; contradiction
  obtain ⟨_,sl,root⟩ := exp
  obtain ⟨extra,pair,join⟩ := PCM.op_assoc_left sl root
  have bounds := Bool.and_eq_true_iff.mpr ⟨cl,ch⟩
  have caps : Prov.TagCapListLive p s' g' bm t.tid t.frameId t.curView i
      ((success minA cell low high len ptr ar mem base).cs.map Prod.snd) extra :=
    .cons bytes (.cons owner .nil (PCM.op_unit_right _)) ((PCM.op_comm ..).trans pair)
  refine installTags (u := stackRegs t len ptr ar l n) (start act) old ret pick st ?_ ?_ ?_ ?_ caps join
  · have bound := Nat.lt_of_le_of_lt (Nat.le_add_left n addr) res.small
    have num : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le bound p.wordWidth.maxAddr_le_u64)
    have positive : 0 < minA := Nat.pos_of_ne_zero fun eq => by rw [eq] at pow; contradiction
    have aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv (Nat.dvd_of_mod_eq_zero res.aligned))
    refine Writes.append (vs := [(len,.len 1 (.var low) (.var high))])
      (ws := [(ptr,.ptr byte (.cell cell) (.var low) (.var high)),(ar,.align cell (.var low) minA)])
      (Writes.set (z := .word (UInt64.ofNat n)) ⟨?_,trivial⟩)
      (Writes.append (vs := [(ptr,.ptr byte (.cell cell) (.var low) (.var high))])
        (ws := [(ar,.align cell (.var low) minA)])
        (Writes.set (z := .ptr l 0) ⟨?_,trivial⟩)
        (Writes.set (z := .zeroSlot) ⟨?_,trivial⟩) (List.nodup_cons.mp pick.pos.nd).2) pick.pos.nd
    · exact ⟨0,first,by rw [num,Nat.one_mul,Nat.zero_add]; exact last,Nat.zero_lt_one,
        by rw [num,Nat.one_mul,Nat.zero_add]; exact bound⟩
    · exact ⟨_,n,1,1,res.found,id,first,last,Nat.zero_le _,Nat.le_refl _,rfl,Nat.mod_one _,rfl,
        Nat.zero_lt_one,Nat.mod_one _⟩
    exact ⟨l,0,id,first,_,res.found,positive,aligned⟩
  · intro kv m
    cases m with
    | head => exact bounds
    | tail _ m =>
      cases m with
      | head => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,closed⟩,bounds⟩
      | tail _ m => cases List.mem_singleton.mp m; exact Bool.and_eq_true_iff.mpr ⟨closed,cl⟩
  · intro v m
    cases m with
    | head => rfl
    | tail _ m => cases List.mem_singleton.mp m; rfl
  intro r v z m _
  cases m with
  | head => trivial
  | tail _ m =>
    cases m with
    | head => trivial
    | tail _ m => cases List.mem_singleton.mp m; trivial

private theorem commit (inv : Prov.ProvInv p types env s g bm zs)
    (act : Active p types s c t env g a ft)
    (res : Block p.wordWidth s addr n al l h)
    (fr : ReleaseFrame.Frame p g s.heap h l) (avoid : Avoid l g.globalWorld)
    (run : Conc.transition p ft mmio ext limit s t c =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},u,.alloc l addr n false))
    (pick : Pick env a.func ft es a.ctx 0 b y e Δ)
    (post : After p types env ft {s with heap := h} g a u y i fw)
    (same : Same {t with expr := e} u)
    (cur : u.curView = t.curView) (acq : u.acqView = t.acqView) (rel : u.relView = t.relView)
    (exp : Expand l n false a.frameWorld fw)
    (updateTags : ∀ {s' : ConcState} {g' : ConcGhost}, s'.heap = h →
      Tags p s' g' bm t a.frameWorld t a.ctx a.inst →
      Prov.StackRetProv p (RetSpec.ofFunc a.func a.inst) a.rootRet a.saved →
      Tags p s' g' bm t fw u y i ∧ Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨th,tw,gw,prod,st,sg,sep⟩ := SoundnessMemPack.Transfer.repartition (Expand l n false)
    Expand.frame act.valid.separated act.ghost act.prod exp (fun _ sum => fits exp avoid sum)
  let d := {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let g' := SoundnessMemPack.Transfer.revise g c.tid d tw gw
  have done := same.done.trans act.live
  have live := same.joined.trans act.unjoined
  have get : g'.threads.find? c.tid = some d := SoundnessMemPack.Transfer.revise_same act.ghost
  have transport (v) : HandleMatches env s g.threads v →
      HandleMatches env (SoundnessControl.install s c.tid u) g'.threads v := by
    intro hm
    exact SoundnessControl.Frame.revise_handles act.ghost (show d.rootRet = a.rootRet from rfl) live hm
  have maxEq : h.maxView = s.heap.maxView := by rw [fr.same]; rfl
  have old := act.thread.views
  have ty : types.get u.funcId = some ft := same.fid.symm ▸ act.ty
  have fac := SoundnessEffect.thread_fac act.valid act.ghost
  let s' := SoundnessControl.install {s with heap := h,nextAddr := max s.nextAddr (addr+n)} c.tid u
  have other : ∀ k, k ≠ c.tid → g'.threads.find? k = g.threads.find? k :=
    fun _ ne => SoundnessMemPack.Transfer.revise_ne ne
  suffices ok : ConcGhost.Valid p types s' env g' by
    have own : Prov.RetainsOwned p s s' g g' := fun _ _ z => fr.owned z
    have vis : Prov.RetainsVisible p s s' g g' := fun _ _ _ _ z => fr.visible z
    have kept : Prov.RetainsCaps p s s' g g' (fun _ => True) := by
      intro w _ tid frame v i cs old
      exact (SoundnessMemPack.allocList fr res.fresh old).map_R (View.refl _) (fun _ z => fr.owned z)
    have glob : Prov.Factor g.globalWorld g'.globalWorld := by
      obtain ⟨_,slots,root⟩ := sg
      exact Prov.Factor.trans ⟨_,(PCM.op_comm ..).trans slots⟩ ⟨_,(PCM.op_comm ..).trans root⟩
    have f := inv.allocFrame (s' := s') (g' := g') act.wf.verified act.idx act.valid res.alloc
      rfl rfl rfl glob own kept vis
    have prior := SoundnessControl.activeTags act inv
    obtain ⟨tags,ret⟩ := updateTags (s' := s') (g' := g') rfl
      (f.activation act.act prior.1.1 trivial) prior.2
    have changes : Prov.ThreadChanges p s s' g g' bm := by
      intro k tg r gh th
      by_cases eq : k = c.tid
      · subst k
        cases get.symm.trans gh
        change (s.threads.insert c.tid u).find? c.tid = some r at th
        rw [SortedMap.find?_insert_same] at th
        cases th
        rw [← act.tid]
        refine .inr ⟨fun _ => ⟨⟨?_,?_⟩,ret⟩,fun _ hit => by cases done.symm.trans hit⟩
        · unfold Prov.ActivationProv
          rw [same.frame,cur]
          exact ⟨tags.1,by rw [← cur]; exact tags.2⟩
        rw [same.calls,cur]
        obtain ⟨_,tail,_⟩ := option_bind_some act.prod
        exact f.saved act.frames prior.1.2 tail trivial
      exact .inl ⟨(other k eq).symm.trans gh,(SortedMap.find?_insert_ne _ _ eq).symm.trans th⟩
    have result := inv.ofAlloc act.wf.verified act.idx act.valid ok res.alloc
      rfl rfl rfl glob own kept vis changes
    have raw : s.heap.raw.allocBlock p.wordWidth addr n al false = some (l,h.raw) :=
      ViewHeap.projectRawHeap_allocBlock res.alloc
    have msgs : h.msgs = s.heap.msgs := by rw [res.same]
    refine ⟨s',_,g',act.run run,memoryStep act ok rfl done rfl get other rfl
      (fun k _ miss => st.outside k (res.key.symm ▸ miss))
      (fun k _ miss => sg.outside k (res.key.symm ▸ miss))
      (fun _ bad => nomatch bad) (fun _ bad => nomatch bad) ?_ ?_,
      fun _ => ⟨.keep,result,.alloc rfl raw msgs⟩⟩
    · refine ⟨by intros; contradiction,by intros; contradiction,by intros; contradiction,
        ?_,?_,fun _ _ _ _ _ e => nomatch e⟩
      · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
      · rintro _ _ _ (⟨_,_,eq⟩ | ⟨_,_,_,_,eq⟩) <;> cases eq
    refine ⟨?_,Nat.le_refl _,packLogExt_refl _,res.consistent.ordered,
      .inr (.inl ⟨l,addr,n,al,false,rfl,raw,msgs⟩)⟩
    change s.heap.raw.nextLoc ≤ h.raw.nextLoc
    rw [(RawHeap.alloc_fresh raw).2.2.1,res.key]
    exact Nat.le_succ _
  refine ⟨act.valid.history,sep d rfl,?_,?_,threads act rfl rfl
    (by change s.heap.maxView.le h.maxView; rw [maxEq]; exact View.refl _)
    (fun k ne => ⟨SortedMap.find?_insert_ne _ _ ne,other k ne⟩) ?_ ?_⟩
  · have msgs : ∀ msg ∈ h.msgs, msg.isAtomic = true → msg ∈ s.heap.msgs := by
      rw [fr.same]; exact fun _ m _ => m
    exact SoundnessMemPack.Transfer.revise_witness act.get act.ghost
      (show t.curView.le u.curView by rw [cur]; exact View.refl _) msgs st.atomic.mpr act.valid.atomicWitness
  · intro log ext hist
    have heap := act.valid.heap log ext hist
    have keys : FreshKeys s.nextTid s.threads gw := by
      apply heap.toFreshKeys.change
      intro k hk
      exact sg.outside k (by intro hit; cases hit <;> cases hk)
    refine fr.heap act.idx heap (keys.insert act.get same.nextFrame) (extendHeap fr sg res heap.heap)
      (fun v => sg.outside (.feat v) (by intro h; cases h))
      (sg.loans.mp heap.loans) sg.atomic.mpr ?_ (Nat.le_max_left ..) res.water
    intro j v obj hit; rw [avoid _ (.slot j)] at hit; cases hit
  · intro log le
    unfold ConcGhost.ThreadAt
    change Option.Rel _ ((s.threads.insert c.tid u).find? _) _
    rw [SortedMap.find?_insert_same,get]
    refine .some ⟨same.id.trans act.tid,act.bound,⟨?_,?_,SoundnessControl.Frame.extendBody ?_ le⟩,
      fun _ => ⟨transport _ post.hm,fun f m => transport _ (act.saved f m)⟩⟩
    · change ViewWf h u th
      refine ⟨by rw [rel,cur]; exact old.release,by rw [cur,acq]; exact old.current,
        by rw [acq,maxEq]; exact old.acquire,?_⟩
      rw [cur]; exact readable st res fr.wf old.readable
    · rw [same.calls,same.stack,same.used]; exact act.thread.used
    change ThreadBodyWf p types env _ _ g.pools g.atoms u d
    unfold ThreadBodyWf
    rw [done]
    refine ⟨live,post.act,⟨ft,ty,same.expr.symm ▸ pick.trace,same.expr.symm ▸ pick.check⟩,?_,?_,post.ret,prod⟩
    · intro ft' hit; cases ty.symm.trans hit; exact post.ctrl
    rw [same.calls]
    exact fr.saved (t := t) same.id cur acq act.frames (fun _ m =>
      avoid.factor (SoundnessEffect.Factor.frame fac act.prod
        (.tail _ (mem_map_of_mem (fun f : FrameGhost => f.frameWorld) m))))
  intro log _ k _ j ag _ ga wf
  have peer := SoundnessEffect.thread_fac act.valid ga
  have sub (a : Activation) (mem : a = ag.toActivation ∨ ∃ z ∈ ag.saved, a = z.toActivation)
      (on : j.completed = none) : Avoid l a.frameWorld := by
    have body := wf.body
    rw [ThreadBodyWf,on] at body
    apply avoid.factor
    apply SoundnessEffect.Factor.frame peer body.2.2.2.2.2.2
    rcases mem with rfl | ⟨z,m,rfl⟩
    · exact .head _
    exact .tail _ (mem_map_of_mem (fun a : FrameGhost => a.frameWorld) m)
  refine ⟨fun _ _ seen => fr.bytes seen,fun _ _ _ _ _ _ _ _ z => ⟨fr.value z.1,fr.visible z.2⟩,
    fun on a m _ cs => fr.caps cs (sub a m on),fun _ _ _ _ _ _ old => fr.linked old,
    fun _ _ _ => transport _,?_⟩
  intro vs endV openJ z
  exact (fr.kept avoid).returns z (by rw [SoundnessMemPack.Transfer.returnFactor wf endV openJ]; exact peer)

private theorem ok (inv : Prov.ProvInv p types env s g bm zs) (act : Active p types s c t env g a ft)
    (pick : Pick env a.func ft es a.ctx 0 (success minA cell low high len ptr ar mem base) y e Δ)
    (alloc : s.heap.allocBlock p.wordWidth addr n al false = some (l,h))
    (pos : 0 < n) (pow : pow2 minA = true) (dv : minA ∣ al)
    (run : Conc.transition p ft mmio ext limit s t c =
      some ({s with heap := h,nextAddr := max s.nextAddr (addr+n)},
        {stackRegs t len ptr ar l n with expr := e},.alloc l addr n false)) :
    Result p types mmio ext limit s env g c bm zs := by
  have ctx := context act
  have res := reserve ctx alloc
  have avoid := Avoid.fresh ctx.heap.heap res.fresh
  have fac := SoundnessEffect.thread_fac act.valid act.ghost
  have fresh := avoid.factor (SoundnessEffect.Factor.frame fac act.prod (.head _))
  obtain ⟨fw,exp⟩ := fresh.expand n false
  have fr : ReleaseFrame.Frame p g s.heap h l := by
    refine ⟨ctx.heap.consistent,res.edit,?_⟩
    intro pid pe get w mem
    obtain ⟨_,_,sum,_⟩ := ConcStateWf.pool_disjoint_world act.valid get mem
    exact (avoid.factor ⟨_,(PCM.op_comm ..).trans act.valid.separated.total⟩).factor ⟨_,sum⟩
  have post := result act pick res fr fresh pos pow dv exp
  exact commit inv act res fr avoid run pick ⟨post.act,post.ctrl,post.ret,post.hm⟩
    (by constructor <;> rfl) rfl rfl rfl exp (allocatedTags act pick res pos pow dv exp)
end Alloc

private theorem brAllocCell {size ar minA cell low high len ptr al mem base}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft
      (.brAllocCell size ar minA cell low high len ptr al mem base) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨_,gd,run⟩ := option_bind_some h.run
  cases run
  obtain ⟨pre,word⟩ := Bool.and_eq_true_iff.mp (passed gd)
  obtain ⟨pow,nz⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨w,get,sat,vis⟩ := h.act.regsSat _ _ (of_decide_eq_true word)
  cases w <;> try contradiction
  rename_i v
  obtain ⟨z,gs,pos,visible⟩ := h.act.regsSat _ _ (of_decide_eq_true nz)
  cases z <;> try contradiction
  rename_i n
  let addr := c.allocAddr.getD (paddedStackBytes s.nextAddr v.toNat)
  by_cases bad : (!c.allocSuccess || !pow2 v.toNat || decide (v.toNat < minA)) = true
  · refine empty inv (n := 1) h ?_ rfl
    rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ite_eq_left bad]; rfl
  have big : pow2 v.toNat = true := by
    cases eq : pow2 v.toNat
    · exact False.elim (bad (by rw [eq,Bool.not_false,Bool.or_true,Bool.true_or]))
    rfl
  have le : minA ≤ v.toNat := Nat.le_of_not_gt fun lt =>
    bad (by rw [decide_eq_true lt,Bool.or_true])
  cases alloc : s.heap.allocBlock p.wordWidth addr n.toNat v.toNat false with
  | none =>
    refine empty inv (n := 1) h ?_ rfl
    rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ite_eq_right bad]
    dsimp only
    rw [readNat gs,Option.bind_some,Conc.allocate,alloc]; rfl
  | some pair =>
    obtain ⟨l,h'⟩ := pair
    obtain ⟨_,e,_,pick⟩ := h.pick (n := 0)
      (b := SoundnessBranch.Alloc.success minA cell low high len ptr al mem base) h.act.context rfl rfl
    apply Alloc.ok inv h.toActive pick alloc (Nat.pos_of_ne_zero pos.1) pow (SoundnessBranch.Alloc.divides pow big le)
    refine transition (u := stackRegs t len ptr al l n.toNat) h.expr ?_ pick.hit
    rw [Conc.narrow,readNat get,Option.bind_eq_bind,Option.bind_some,ite_eq_right bad]
    dsimp only
    rw [readNat gs,Option.bind_some,Conc.allocate,alloc]; rfl

namespace Spawn
open SoundnessBranch.Spawn
variable {fn hv dst tok sync : Nat} {rs ks : List Nat} {σ : CallSubst} {cs : List C}
  {sig : FuncSig} {spent rest : WorldPerm}

variable {hasSync : Bool} {cw th tw gw : WorldPerm} {bg : ThreadGhost}

/-- Return the child's optional sync token separately from its sendable results. -/
private theorem returnTags {b} (ok : Shape f.retCaps b) (p : Prog) (i : Inst) :
    Prov.RetRefines p (RetSpec.ofFunc f i) (root f i) := by
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro H s g m tid frame cur vs effs w j sat
  obtain ⟨ext,vals,cs,links,handles,tags⟩ := sat
  have twice : (root f i).resources = filtered f.retCaps := by
    change (f.retCaps.filter keep).filter keep = _
    have double (xs : List C) : (xs.filter keep).filter keep = xs.filter keep := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.filter_cons]; split
        · rename_i e; rw [List.filter_cons,ite_eq_left e,ih]
        exact ih
    exact double _
  have caps : Prov.TagCapListLive p s g m tid frame cur j
      (if b then .effect .sync :: filtered f.retCaps else filtered f.retCaps) w :=
    cs.of_perm ok
  have strip : ∃ u, (u = w ∨ PCM.op u (.effectPerm .sync tid) = some w) ∧
      Prov.TagCapListLive p s g m tid frame cur j
        (filtered f.retCaps) u := by
    cases b with
    | false => exact ⟨w,.inl rfl,caps⟩
    | true =>
      cases caps with
      | cons hd tl op =>
        cases hd with
        | other den _ _ _ =>
          cases den
          exact ⟨_,.inr ((PCM.op_comm ..).trans op),tl⟩
  obtain ⟨u,op,rest⟩ := strip
  refine ⟨u,j,op,ext,vals,?_⟩
  rw [twice]
  exact ⟨rest,fun _ m => links _ (List.mem_filter.mp m).1,
    fun _ m => handles _ (List.mem_filter.mp m).1,tags⟩

private theorem childTags (act : Active p types s c t env g a ft)
    (ord : ∀ c ∈ cs, c.allowedInSig = true)
    (shape : Shape cs hasSync) (mint : Grant k hasSync spent cw)
    (input : Prov.TagCapListLive p s g bm t.tid t.frameId t.curView i (filtered cs) spent) :
    Prov.TagCapListLive p s g bm k 0 t.curView i (.stackTop 0 0 :: cs) cw := by
  have move : ∀ c ∈ filtered cs, SoundnessControl.Transfer.Independent p.wordWidth t.tid t.frameId k 0 c := by
    intro c m inst
    obtain ⟨mem,keep⟩ := List.mem_filter.mp m
    have allowed := ord c mem
    cases c <;> first | rfl | cases allowed
    case mem ty _ _ _ mode => cases ty <;> cases mode <;> rfl
    case effect e => cases e <;> first | rfl | cases keep
  have moved := SoundnessControl.Transfer.moveTags act.idx act.wf.verified move input
  obtain ⟨z,op,top⟩ := mint
  have args : Prov.TagCapListLive p s g bm k 0 t.curView i cs z := by
    apply Prov.TagCapListWith.of_perm _ (List.Perm.symm shape)
    cases hasSync with
    | false => change z = spent at op; cases op; exact moved
    | true =>
      exact .cons (.other rfl trivial trivial trivial) moved op
  exact .cons (.other rfl trivial trivial trivial) args top

private theorem birthTags (act : Active p types s c t env g a ft)
    (lookup : p.lookupFunc? f.id = some f)
    (argv : Entry.Args p g s env t (strip f) i rs spent)
    (args : SoundnessControl.Entry.ArgTags p g s bm t (strip f) i rs spent)
    (real : i.RealizesQuant f.quant)
    (shape : Shape (f.paramCaps.map Prod.snd) hasSync)
    (mint : Grant s.nextTid hasSync spent cw)
    (indep : ∀ r v, (r,v) ∈ f.paramVals → v.isDep = false)
    (out : ∃ b, Shape f.retCaps b) (dep : ∀ v ∈ f.retVals, v.isDep = false)
    (send : ∀ c ∈ filtered f.retCaps, c.isSend p.schema p.packs = true) (dst : Nat) :
    ∃ u bg, Conc.spawn p s t f.id rs dst = some (kids s u,t.number dst s.nextTid,.spawn s.nextTid) ∧
      Born p types env s g t u bg f i cw ∧ SoundnessControl.Actor p s g bm s.nextTid u bg := by
  obtain ⟨ft',x,get,entry,agreement,trace,run⟩ := verifyProg_entry_agrees act.wf.verified
    act.wf.collected act.idx (List.mem_of_find?_eq_some lookup)
  obtain ⟨nd,wf,joins,loop,vals,vc,cc,inc,key,perm⟩ := Entry.context entry
  have valid := (signatures act.idx act.wf.verified).1 f.id f ((index_functions act.idx _).trans lookup)
  obtain ⟨_,_,_,ok,_⟩ := SoundnessControl.Transfer.sigInfo valid
  have ord : ∀ c ∈ f.paramCaps.map Prod.snd, c.allowedInSig = true := fun _ m => (ok _ m).1
  have cap := (childCaps act ord shape mint argv.caps).perm (perms perm).symm
  obtain ⟨zs,read,ok⟩ := argv.read
  obtain ⟨len,held⟩ := Entry.bind (s := s) (g := g) (rs := rs) (t := t) (i := i) nd ok
  let u : ThreadState := {
    tid := s.nextTid,funcId := f.id,expr := f.body,
    regs := Output.writes .empty (f.paramVals.map Prod.fst) zs,
    storeView := .empty, storeBound := View.bot _, curView := t.curView,acqView := t.curView,deps := .empty}
  let bg : ThreadGhost := ⟨⟨f,x,i,cw⟩,root f i,[],.empty,cw⟩
  have born : SoundnessControl.Actor p s g bm s.nextTid u bg := by
    obtain ⟨_,sh⟩ := out
    have cs := (childTags act ord shape mint args.1).of_perm (perms perm).symm
    have bound := (SoundnessControl.Entry.bindTags nd ok (args.2 zs read)).2
    refine ⟨fun _ => ⟨⟨⟨cs,?_⟩,trivial⟩,returnTags sh p i⟩,fun _ bad => nomatch bad⟩
    intro r ty z hv hit
    obtain ⟨_,hr,tag⟩ := bound _ _ (vals _ _ hv)
    cases hit.symm.trans hr
    exact Prov.ValProv.of_noDep (indep r ty (vals _ _ hv)) tag
  refine ⟨u,bg,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,?_,(handles act.idx).mpr cap.handles,rfl⟩,born⟩
  · rw [Conc.spawn,lookup,read]
    dsimp only [Bind.bind,Option.bind]
    rw [Conc.startThread,Output.bindVals _ len]; rfl
  · change 0 = 0 + 0 + callFrameOverhead p.wordWidth * 0; rw [Nat.mul_zero]
  refine ⟨rfl,?_,⟨ft',get,trace,run⟩,?_,trivial,?_,PCM.op_unit_right _⟩
  · refine ⟨lookup,⟨ft',get,agreement⟩,wf,vc,cc,real,
      (fun r v hit => by
        have m := vals _ _ hit
        obtain ⟨z,get,sat,vis⟩ := held _ _ m
        exact ⟨z,get,sat,ValVisible.of_noDep (indep r v m) vis⟩),cap.resources,
      fun _ _ hit => cap.linked _ (memCaps.mpr ⟨_,hit⟩),?_,?_,?_⟩
    · intro l n sv hit
      cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
      | head => rfl
      | tail _ m => cases ord _ m
    · intro l c a b n m al prev next hit
      cases (perms perm).subset (memCaps.mpr ⟨l,hit⟩) with
      | tail _ m => cases ord _ m
    intro d loc n hit; cases d <;> cases hit
  · intro ft'' get'
    cases get.symm.trans get'
    exact .empty valid inc real joins loop
  obtain ⟨_,sh⟩ := out
  exact ⟨refines sh p i,fun eq => False.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt act.bound) eq),
    fun _ => ⟨rfl,dep,send⟩⟩

private theorem parentTags
    (act : Active p types s c t env g a ft)
    (ready : Complete.Ready p types s t env g a ft i)
    (pick : Pick env a.func ft es x 0 (success f.id hv dst tok ks σ) y e Δ)
    (cut : Entry.Split p types s t env g a ft i x spent rest)
    (tags : Tags p s g bm t rest t x i)
    (ret : Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (small : s.nextTid < p.wordWidth.maxAddr)
    (op : PCM.op (.threadHandlePerm s.nextTid) rest = some fw) :
    Tags p s g bm t fw (t.number dst s.nextTid) y (i.setNom .handle hv s.nextTid) ∧
    Prov.StackRetProv p (RetSpec.ofFunc a.func (i.setNom .handle hv s.nextTid)) a.rootRet a.saved := by
  have base : Base p types env ft s g a t x i rest := by
    have old := cut.act
    exact ⟨old.func,old.context,old.valsClosed,old.capsClosed,old.regsSat,
      ⟨old.resources,Caps.link old.resources,(handles act.idx).mp cut.hm⟩,old.stack,act.ty,cut.ctrl,ready.ret⟩
  obtain ⟨fr,_,bind,_⟩ := scope pick.pos.names
  have name := bind.names .handle hv (.head _)
  have freshName : x.names.freshNom .handle hv = true := by
    unfold NomScope.freshNom
    cases eq : x.names.memNom .handle hv with
    | false => rfl
    | true => exact False.elim ((fr.names .handle).2 hv eq (.head _))
  have st := InstStable.set_fresh i s.nextTid freshName
  have id : (i.setNom .handle hv s.nextTid).evalNom .handle hv = some s.nextTid :=
    SortedMap.find?_insert_same ..
  refine installTags (u := t.number dst s.nextTid) base tags ret pick st
    (Writes.set (z := .word (UInt64.ofNat s.nextTid)) ⟨?_,trivial⟩)
    (singleton name) (singleton rfl)
    (by intro r v z m; cases List.mem_singleton.mp m; intros; trivial)
    (.cons (.other ?_ trivial trivial trivial) .nil (PCM.op_unit_right _)) op
  · have eq : (UInt64.ofNat s.nextTid).toNat = s.nextTid := UInt64.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le small p.wordWidth.maxAddr_le_u64)
    refine ⟨?_,Nat.lt_of_le_of_lt (Nat.mod_le _ _) small⟩
    change _ = some (UInt64.ofNat s.nextTid).toNat
    rw [eq]; exact id
  rw [denoteFlatCap,id]; rfl

private theorem commit {b} (inv : Prov.ProvInv p types env s g bm zs)
    (part : Balance s g c.tid a hasSync spent rest fw th cw tw gw)
    (act : Active p types s c t env g a ft)
    (pick : Pick env a.func ft es x 0 b y e Δ)
    (born : Born p types env s g t u bg f j cw)
    (post : After p types env ft (kids s u) (more g s.nextTid bg) a (t.number dst s.nextTid) y i fw)
    (child : SoundnessControl.Actor p s g bm s.nextTid u bg)
    (parent : Tags p s g bm t fw (t.number dst s.nextTid) y i ∧
      Prov.StackRetProv p (RetSpec.ofFunc a.func i) a.rootRet a.saved)
    (clear : ∀ m, spent.lookup (.threadHandle m) = .empty)
    (run : Conc.transition p ft mmio ext limit s t c =
      some (kids s u,{t.number dst s.nextTid with expr := e},.spawn s.nextTid)) :
    Result p types mmio ext limit s env g c bm zs := by
  let v := {t.number dst s.nextTid with expr := e}
  let d := {a with ctx := y,inst := i,frameWorld := fw,threadWorld := th}
  let s' := SoundnessControl.install (kids s u) c.tid v
  let g' := spawned g c.tid s.nextTid d bg tw gw
  have tab : Tables s s' g g' c.tid u v bg d := tables act
  have trans (b) := tab.handles (b := b) act (show v.joined = false from act.unjoined) rfl
  have old (b) : HandleMatches env s g.threads b → HandleMatches env s' g'.threads b :=
    fun hm => trans _ (preserve act.valid hm)
  have views := act.thread.views
  have here : ThreadBodyWf p types env s g.log g.pools g.atoms v d := by
    unfold ThreadBodyWf
    rw [show v.completed = none from act.live]
    refine ⟨act.unjoined,post.act,⟨ft,act.ty,pick.trace,pick.check⟩,?_,SoundnessControl.Frame.reroute act.frames rfl rfl (View.refl _),post.ret,part.prod⟩
    intro ft' get
    cases act.ty.symm.trans get
    exact post.ctrl
  suffices valid : ConcGhost.Valid p types s' env g' by
    refine ⟨s',_,g',act.run run,part.step act tab act.live rfl born.world clear rfl rfl rfl rfl rfl rfl
      valid,fun _ => ⟨.keep,?_,.keep rfl rfl⟩⟩
    have heap : s'.heap = s.heap := rfl
    have pools : g'.pools = g.pools := rfl
    -- The fresh handle and stack tokens extend the global world. Transport
    -- both activations using their factors in the new separation proof.
    have frame := SoundnessControl.controlFrame act inv valid heap pools rfl rfl
    apply frame.rebuild act.wf.verified act.idx act.valid valid inv
    intro k tg r gh th
    by_cases eq : k = s.nextTid
    · subst k
      cases tab.childGhost.symm.trans gh
      cases tab.child.symm.trans th
      exact .inr (SoundnessControl.actorMove valid heap pools rfl rfl gh th frame child)
    by_cases here : k = c.tid
    · subst k
      cases tab.parentGhost.symm.trans gh
      cases tab.parent.symm.trans th
      exact .inr (SoundnessControl.actorMove valid heap pools rfl rfl gh th frame
        (actor (u := v) act inv act.live rfl rfl rfl parent.1 parent.2))
    obtain ⟨te,ge⟩ := tab.peer k eq here
    exact .inl ⟨ge.symm.trans gh,te.symm.trans th⟩
  refine ⟨act.valid.history,part.sep d bg rfl born.world,
    part.witness act tab rfl rfl rfl born.cur rfl born.world rfl,?_,?_⟩
  · intro l le hist
    exact SoundnessControl.Frame.same_heap (g := g) (act.valid.heap l le hist) part.same
      (part.freshKeys act tab rfl born.next rfl) rfl rfl rfl
  intro l le k
  unfold ConcGhost.ThreadAt
  by_cases eq : k = s.nextTid
  · subst k; rw [tab.child,tab.childGhost]
    refine .some ⟨born.id,Nat.lt_succ_self _,⟨?_,born.used,SoundnessControl.Frame.extendBody born.body le⟩,
      fun _ => ⟨old _ born.hm,?_⟩⟩
    · change ViewWf s.heap u bg.threadWorld
      rw [born.world]
      exact ⟨by rw [born.rel]; exact View.bot _,by rw [born.cur,born.acq]; exact View.refl _,
        by rw [born.acq]; exact View.trans views.current views.acquire,by rw [born.cur]; exact (part.seen act).1⟩
    rw [born.saved]; exact fun _ m => nomatch m
  by_cases nk : k = c.tid
  · subst k; rw [tab.parent,tab.parentGhost]
    exact .some ⟨act.tid,Nat.lt_succ_of_lt act.bound,
      ⟨⟨views.release,views.current,views.acquire,(part.seen act).2⟩,act.thread.used,
        SoundnessControl.Frame.extendBody here le⟩,
      fun _ => ⟨trans _ post.hm,fun _ m => old _ (act.saved _ m)⟩⟩
  rw [(tab.peer _ eq nk).1,(tab.peer _ eq nk).2]
  have prior := act.valid.threads l le k
  unfold ConcGhost.ThreadAt at prior
  generalize s.threads.find? k = r at prior ⊢
  generalize g.threads.find? k = q at prior ⊢
  cases prior with
  | none => exact .none
  | some h =>
    refine .some ⟨h.1,Nat.lt_succ_of_lt h.2.1,⟨h.2.2.1.views,h.2.2.1.used,h.2.2.1.body⟩,?_⟩
    intro live
    obtain ⟨here,saved⟩ := h.2.2.2 live
    exact ⟨old _ here,fun _ m => old _ (saved _ m)⟩

end Spawn

private theorem brSpawn {fn rs ks sync hv dst tok σ}
    (inv : Prov.ProvInv p types env s g bm zs)
    (h : Branch p types s c t env g a ft (.brSpawn fn rs ks sync hv dst tok σ) es x ls) :
    Result p types mmio ext limit s env g c bm zs := by
  obtain ⟨b,spawn,eq⟩ := option_bind_some h.run
  cases eq
  obtain ⟨sig,ch,tail⟩ := option_bind_some spawn
  obtain ⟨_,gd,tail⟩ := option_bind_some tail
  obtain ⟨cs,sub,tail⟩ := option_bind_some tail
  obtain ⟨_,args,tail⟩ := option_bind_some tail
  obtain ⟨_,send,out⟩ := option_bind_some tail
  cases out
  by_cases bad : (!c.spawnSuccess || decide (s.nextTid ≥ p.wordWidth.maxAddr)) = true
  · have tr := h.trace
    rw [h.expr] at tr
    obtain ⟨w,y,e,hit,sel⟩ := selected (n := 1) (a := {}) tr h.run rfl
    have same : Selected env a.func ft a.ctx {} w y e :=
      ⟨sel.arrays,sel.scope,sel.space,sel.lower,sel.edge,sel.trace,sel.check⟩
    obtain ⟨Δ,place⟩ := plain same h.act.context rfl
    have pick : Pick env a.func ft es a.ctx 1 {} y e Δ := ⟨hit,sel.trace,sel.check,place⟩
    have tags := SoundnessControl.activeTags h.toActive inv
    refine commit inv (ev := .branch 1) h.toActive h.expr ?_ .branch pick (.refl _) rfl rfl rfl
      (assemble (start h.toActive) h.idx pick (.refl ..) .nil (fun _ m => nomatch m)
        (fun _ m => nomatch m) (fun _ m => nomatch m)
        ⟨.nil,(fun _ m => nomatch m),fun _ m => nomatch m⟩ (PCM.op_unit_left _))
      (installTags (start h.toActive) tags.1.1 tags.2 pick (.refl ..) .nil (fun _ m => nomatch m)
        (fun _ m => nomatch m) (fun _ _ _ m => nomatch m) .nil (PCM.op_unit_left _))
    rw [Conc.narrow,ite_eq_left bad]; rfl
  have small : s.nextTid < p.wordWidth.maxAddr := Nat.lt_of_not_ge fun ge =>
    bad (by rw [decide_eq_true ge,Bool.or_true])
  have act := h.toActive
  obtain ⟨f,look,id,eq,⟨hasSync,shape⟩,out,dep⟩ := SoundnessBranch.Spawn.child act ch
  subst fn sig
  have tr := h.trace
  rw [h.expr] at tr
  obtain ⟨_,y,e,hit,sel⟩ := selected (n := 0)
    (a := SoundnessBranch.Spawn.success f.id hv dst tok ks σ) tr h.run rfl
  obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp (passed args)
  obtain ⟨vals,len⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨x,Δ,con,place⟩ := SoundnessBranch.Spawn.choose sel act.act.context (Nat.beq_eq.mp len) ok
  have inst := (Bool.and_eq_true_iff.mp (passed gd)).2
  have input : inputs a.ctx (SoundnessBranch.Spawn.strip f) rs ks σ = some x := by
    rw [inputs,guard,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨inst,vals⟩),sub]
    exact con
  obtain ⟨i,ready,tags,ret⟩ := SoundnessControl.Complete.prepareTags act inv
  obtain ⟨inst,ag,spent,rest,cut,argv,held,args⟩ :=
    SoundnessControl.Entry.inputTags act ready (Join.childInfo act ch).1 tags input
  obtain ⟨fw,th,cw,tw,gw,part⟩ := SoundnessBranch.Spawn.balance act hasSync cut.op
  obtain ⟨u,bg,run,born,child⟩ := Spawn.birthTags act look argv args ag.realizes shape part.child
    (SoundnessBranch.Spawn.sentValues env a.ctx ks σ f (Bool.and_eq_true_iff.mp (passed send)).1) out dep
    (Join.childInfo act ch).2.1 dst
  have pick : Pick env a.func ft es x 0 (SoundnessBranch.Spawn.success f.id hv dst tok ks σ) y e Δ :=
    ⟨hit,sel.trace,sel.check,place⟩
  have post := SoundnessBranch.Spawn.parent act ready pick cut born ch look ag (Output.domain inst ag).1 small part.parent
  -- The verifier checks Send on the substituted arguments. Transport the
  -- same resource product to those types before ruling out hidden handles.
  have sent := (Bool.and_eq_true_iff.mp (passed send)).2
  rw [(index_sound act.idx).prog] at sent
  have moved := argv.caps.fwd (Complete.instantiate ready.total inst).1 sub
  have clear := SoundnessControl.sendClear act moved.resources (allOk sent)
  have parent := Spawn.parentTags act ready pick cut held ret small part.parent
  refine Spawn.commit inv part act pick born post child parent clear
    (transition (u := t.number dst s.nextTid) h.expr ?_ hit)
  rw [Conc.narrow,ite_eq_right bad,run]; rfl

end Tracked

end LambekSpec.SoundnessBranch

namespace LambekSpec
open SoundnessBranch in
theorem step_branch_ghost {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat} {cond arms}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .branch cond arms) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨a,ft,act⟩ := SoundnessControl.selectGiven wf choice get idx valid
  have tr := act.trace
  rw [expr] at tr
  obtain ⟨x,ls,_,run,_⟩ := tr.branch_inv
  have h : Branch p types s c t env g a ft cond arms x ls := ⟨act,expr,run⟩
  cases cond with
  | brHasFeat isa _ =>
    have run := h.run
    cases run
    cases yes : s.caps isa with
    | false => exact empty (n := 1) h (by rw [Conc.narrow,yes]; rfl) rfl
    | true =>
      obtain ⟨_,_,_,step,ghost,_⟩ := Tracked.discover (mmio := mmio) (ext := ext) (limit := limit) h yes
      exact ⟨_,_,_,step,ghost⟩
  | brSwitch => exact brSwitch h
  | brNz => exact brNz h
  | brLt => exact brLt h
  | brLe => exact brLe h
  | brUnconsLen => exact brUnconsLen h
  | brTakeBytes => exact brTakeBytes h
  | brLtIdx => exact brLtIdx h
  | brAdj => exact brAdj h
  | brAligned => exact brAligned h
  | brDivLen => exact brDivLen h
  | brPoolCastPod => exact brPoolCastPod h
  | brAllocCell => exact brAllocCell h
  | brMatch => exact brMatch h
  | brOpenPack => exact brOpenPack h
  | brSpawn => exact brSpawn h

theorem step_control_ghost_internal {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next)
    (notExtern : ∀ id rs cs ds es σ q next, t.expr ≠ .call (.extern id) rs cs ds es σ q next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  cases expr : t.expr with
  | branch => exact step_branch_ghost ver col idx valid choice get expr
  | _ =>
    exact step_nonbranch_control_ghost_internal ver col idx valid choice get notStep
      (by intro cond arms; rw [expr]; intro eq; cases eq) notExtern

theorem step_control_ghost {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (closed : p.hasExtern = false)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  cases expr : t.expr with
  | branch => exact step_branch_ghost ver col idx valid choice get expr
  | _ =>
    exact step_nonbranch_control_ghost ver col idx valid closed choice get notStep
      (by intro cond arms; rw [expr]; intro eq; cases eq)

open SoundnessBranch in
theorem step_branch_prov {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap}
    {c : SchedChoice} {t : ThreadState} {cond : NarrowCond} {arms : List Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .branch cond arms) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      (s'.status = .running → ∃ ed,
        Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
        Prov.UnaryEdit p types s s' m ev ed) := by
  have wf : ConcStateWf p types s :=
    ⟨ver,col,(by rw [choice.1]; intro h; cases h),fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨a,ft,act⟩ := SoundnessControl.selectGiven wf choice get idx valid
  have tr := act.trace
  rw [expr] at tr
  obtain ⟨x,ls,_,run,_⟩ := tr.branch_inv
  have h : Branch p types s c t env g a ft cond arms x ls := ⟨act,expr,run⟩
  cases cond with
  | brHasFeat => exact Tracked.hasFeat inv h
  | brSwitch => exact Tracked.brSwitch inv h
  | brNz => exact Tracked.brNz inv h
  | brLt => exact Tracked.brLt inv h
  | brLe => exact Tracked.brLe inv h
  | brUnconsLen => exact Tracked.brUnconsLen inv h
  | brTakeBytes => exact Tracked.brTakeBytes inv h
  | brLtIdx => exact Tracked.brLtIdx inv h
  | brAdj => exact Tracked.brAdj inv h
  | brAligned => exact Tracked.brAligned inv h
  | brDivLen => exact Tracked.brDivLen inv h
  | brPoolCastPod => exact Tracked.brPoolCastPod inv h
  | brAllocCell => exact Tracked.brAllocCell inv h
  | brMatch => exact Tracked.brMatch inv h
  | brOpenPack => exact Tracked.brOpenPack inv h
  | brSpawn => exact Tracked.brSpawn inv h

theorem step_control_prov {p : Prog} {types : ProgTypes} {s : ConcState}
    {env : Verify.Env} {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap}
    {c : SchedChoice} {t : ThreadState}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (closed : p.hasExtern = false)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      (s'.status = .running → ∃ ed,
        Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
        Prov.UnaryEdit p types s s' m ev ed) := by
  cases expr : t.expr with
  | branch => exact step_branch_prov ver col idx valid inv choice get expr
  | _ =>
    exact step_nonbranch_control_prov ver col idx valid inv closed choice get notStep
      (by intro cond arms; rw [expr]; intro eq; cases eq)

theorem step_branch_sound {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
    {t : ThreadState} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat} {cond arms}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .branch cond arms) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨env,g,idx,valid⟩ := wf.model choice.1
  obtain ⟨_,_,_,run,step⟩ := step_branch_ghost (mmio := mmio) (ext := ext) (limit := limit)
    wf.verified wf.collected idx valid choice get expr
  exact ⟨_,_,run,step.toStateWf wf.verified wf.collected idx⟩

theorem step_control_sound {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
    {t : ThreadState} {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (wf : ConcStateWf p types s) (hext : ExternContract p types ext)
    (choice : AdmissibleChoice p s c) (get : s.threads.find? c.tid = some t)
    (notStep : ∀ i next, t.expr ≠ .step i next) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  cases expr : t.expr with
  | branch => exact step_branch_sound wf choice get expr
  | _ =>
    exact step_nonbranch_control_sound wf hext choice get notStep
      (by intro cond arms; rw [expr]; intro eq; cases eq)

end LambekSpec

