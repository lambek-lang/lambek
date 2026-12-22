import LambekSpec.Passes.Pipeline

/-! Concurrent refinement for the local optimizer.

The static correspondence in Pipeline supplies a renaming and a pair of type
tables for each function. Here we relate live threads, suspended callers and
lexical targets under those renamings. At an aligned instruction we first
transfer admissibility back to the source. Source progress then supplies a
successful transition, which we replay in the optimized program. The scheduler
lemma in Pipeline accounts for the extra source steps between aligned heads.
-/

namespace LambekSpec.Passes

inductive ObsEvent where
  | io (value : UInt64)
  | mmio (event : MmioEvent)
deriving DecidableEq, Repr

abbrev ObsTrace := List ObsEvent

def observeAction : ConcAction → ObsTrace
  | .io v => [.io v]
  | .mmio e => [.mmio e]
  | _ => []

namespace Execution

def obsTrace (a : Execution) (s : ConcState) : List SchedChoice → ObsTrace
  | [] => []
  | c::cs =>
    match a.step s c with
    | .ok u ev => observeAction ev.action ++ a.obsTrace u cs
    | .stuck => []

/-- A path actually executes every choice. In particular it cannot pad
a halted execution with a suffix of vacuously admissible choices. -/
inductive Path (a : Execution) : ConcState → List SchedChoice → ConcState → ObsTrace → Prop where
  | nil {s} : Path a s [] s []
  | cons {c s u ev cs v tr} : AdmissibleChoice a.prog s c → a.step s c = .ok u ev →
      Path a u cs v tr → Path a s (c::cs) v (observeAction ev.action ++ tr)

variable {a : Execution} {s u v : ConcState} {cs ds : List SchedChoice} {tr tr' : ObsTrace}

theorem Path.append (p : a.Path s cs u tr) (q : a.Path u ds v tr') :
    a.Path s (cs ++ ds) v (tr ++ tr') := by
  induction p with
  | nil => exact q
  | cons ad act _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons ad act (ih q)

theorem Path.silent {c ev} (ad : AdmissibleChoice a.prog s c) (step : a.step s c = .ok u ev)
    (quiet : observeAction ev.action = []) (p : a.Path u cs v tr) : a.Path s (c::cs) v tr := by
  have h := Path.cons ad step p
  rw [quiet,List.nil_append] at h
  exact h

theorem Path.prepend (p : a.Path s cs u tr) (ad : a.legal u ds) :
    ∃ ys, a.legal s ys ∧ a.run s ys = a.run u ds := by
  induction p with
  | nil => exact ⟨_,ad,rfl⟩
  | cons choice step _ ih =>
    obtain ⟨_,ok,eq⟩ := ih ad
    refine ⟨_,Execution.cons choice step ok,?_⟩
    unfold Execution.step at step
    rw [Execution.run,runSteps,choice.1,step]
    exact eq

theorem Path.legal (p : a.Path s cs u tr) : a.legal s cs := by
  induction p with
  | nil => exact Execution.nil _ _
  | cons ad act _ ih => exact Execution.cons ad act ih

theorem Path.run (p : a.Path s cs u tr) : a.run s cs = u := by
  induction p with
  | nil => rfl
  | cons ad act _ ih =>
    unfold Execution.step at act
    rw [Execution.run,runSteps,ad.1,act]
    exact ih

theorem Path.trace (p : a.Path s cs u tr) : a.obsTrace s cs = tr := by
  induction p with
  | nil => rfl
  | cons ad act _ ih => rw [obsTrace,act]; exact congrArg (_ ++ ·) ih

end Execution
end LambekSpec.Passes

namespace LambekSpec.Passes.Simulation
open SoundnessControl Preservation
open Verify (Ctx Env V C)

variable {ww : WordWidth} {env : Env}
variable {m n : Profile} {k : Constants} {a b c d : View} {i j r : Nat} {rs ds : List Nat}
  {t u v t' u' v' : ThreadState} {s s' z z' : ConcState} {p : Prog} {types types' : ProgTypes}
  {g g' : RegEnv} {dep : RegDep a} {dep' : RegDep b} {vs : List RawVal}

def Kept (m : Profile) (i : Nat) := m.ρ.vMap i < m.bound

theorem Kept.one (h : Kept m i) : InFile m [i] := by
  intro j hj
  cases hj with
  | head => exact h
  | tail _ mem => cases mem

theorem InFile.head (h : InFile m (i::rs)) : Kept m i := h i (.head _)
theorem InFile.tail (h : InFile m (i::rs)) : InFile m rs := fun i mi => h i (.tail _ mi)
theorem InFile.left (h : InFile m (rs ++ ds)) : InFile m rs :=
  fun i mi => h i (List.mem_append.mpr (.inl mi))
theorem InFile.right (h : InFile m (rs ++ ds)) : InFile m ds :=
  fun i mi => h i (List.mem_append.mpr (.inr mi))

theorem Fresh.head (h : Fresh k (i::rs)) : k.get i = none := h i (.head _)
theorem Fresh.tail (h : Fresh k (i::rs)) : Fresh k rs := fun i mi => h i (.tail _ mi)
theorem Fresh.left (h : Fresh k (rs ++ ds)) : Fresh k rs :=
  fun i mi => h i (List.mem_append.mpr (.inl mi))
theorem Fresh.right (h : Fresh k (rs ++ ds)) : Fresh k ds :=
  fun i mi => h i (List.mem_append.mpr (.inr mi))

/-- Surviving registers agree at their images. A deleted literal still has
a source value and an empty dependency view, which justifies folding its uses. -/
structure Regs (m : Profile) (k : Constants) (g g' : RegEnv) : Prop where
  read : ∀ {i}, Kept m i → g.find? i = g'.find? (m.ρ.vMap i)
  lit : ∀ i w n, k.get i = some (w,n) → g.find? i = some (.word n)

structure Deps (m : Profile) (k : Constants) (d : RegDep a) (e : RegDep b) : Prop where
  read : ∀ {i}, Kept m i → d.get i = e.get (m.ρ.vMap i)
  lit : ∀ i w n, k.get i = some (w,n) → d.get i = .empty

theorem mappedNe (m : Profile) (ne : i ≠ j) : m.ρ.vMap i ≠ m.ρ.vMap j :=
  fun eq => ne (m.ρ.vs.injective eq)

theorem other {w v} (h : k.get i = some (w,v)) (miss : k.get j = none) : i ≠ j := by
  intro eq; rw [eq,miss] at h; cases h

theorem Regs.put (h : Regs m k g g') (fr : k.get i = none) (v) :
    Regs m k (g.insert i v) (g'.insert (m.ρ.vMap i) v) := by
  constructor
  · intro j kept
    by_cases eq : j = i
    · subst j; rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ (mappedNe m eq)]
    exact h.read kept
  intro j w n hit
  rw [SortedMap.find?_insert_ne _ _ (other hit fr)]
  exact h.lit _ _ _ hit

theorem Deps.put (h : Deps m k dep dep') (fr : k.get i = none) {v v' : View}
    (l : v.le a) (r : v'.le b) (eq : v = v') :
    Deps m k (dep.set i v l) (dep'.set (m.ρ.vMap i) v' r) := by
  constructor
  · intro j kept
    by_cases same : j = i
    · subst j; rw [RegDep.get_set,RegDep.get_set]; exact eq
    rw [RegDep.get_other _ same,RegDep.get_other _ (mappedNe m same)]
    exact h.read kept
  intro j w n hit
  rw [RegDep.get_other _ (other hit fr)]
  exact h.lit _ _ _ hit

theorem Deps.erase (h : Deps m k dep dep') (fr : k.get i = none) :
    Deps m k (dep.erase i) (dep'.erase (m.ρ.vMap i)) := by
  have eq {a} (u : RegDep a) (j) : u.set j .empty (View.bot _) = u.erase j := by
    rw [RegDep.set,ite_eq_left rfl]
  rw [← eq,← eq]
  exact h.put fr _ _ rfl

theorem Deps.grow (h : Deps m k dep dep') (l : a.le c) (r : b.le d) :
    Deps m k (dep.grow l) (dep'.grow r) := ⟨h.read,h.lit⟩

theorem Deps.join (h : Deps m k dep dep') (file : InFile m rs) :
    dep.joinDeps rs = dep'.joinDeps (rs.map m.ρ.vMap) := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    rw [List.map_cons,RegDep.joinDeps,RegDep.joinDeps,h.read file.head,ih file.tail]

theorem Regs.list (h : Regs m k g g') (file : InFile m rs) :
    rs.mapM g.find? = (rs.map m.ρ.vMap).mapM g'.find? := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    rw [List.map_cons,Verify.mapM_cons,Verify.mapM_cons,h.read file.head,ih file.tail]

theorem Deps.returns {fromDep : RegDep a} {fromDep' : RegDep b}
    (saved : Deps m k dep dep') {l}
    (result : Deps n l fromDep fromDep') (fr : Fresh k ds) (file : InFile n rs) :
    Deps m k (Output.returned fromDep dep ds rs)
      (Output.returned fromDep' dep' (ds.map m.ρ.vMap) (rs.map n.ρ.vMap)) := by
  induction ds generalizing rs dep dep' with
  | nil => exact saved
  | cons i ds ih =>
    cases rs with
    | nil => exact saved
    | cons j rs => exact ih (saved.put fr.head _ _ (result.read file.head)) fr.tail file.tail

def Meta (t : ThreadState) :=
  (t.funcId,t.frameId,t.nextFrameId,t.expr,t.joins,t.joinLoops,t.loopTarget,t.callStack,
   t.completed,t.joined)

structure Pair (m : Profile) (k : Constants) (t u : ThreadState) : Prop where
  regs : Regs m k t.regs u.regs
  deps : Deps m k t.deps u.deps
  known : Known m k
  tid : t.tid = u.tid
  view : t.curView = u.curView
  acq : t.acqView = u.acqView
  rel : t.relView = u.relView
  stores : t.storeView = u.storeView
  hw : t.hwStack = u.hwStack
  used : t.stackUsed = u.stackUsed

/-- An instruction can change data and views while preserving the control
metadata of each thread. This lets the continuation reuse its lexical scope. -/
structure Local (m : Profile) (k : Constants) (t u v w : ThreadState) : Prop extends Pair m k v w where
  left : Meta v = Meta t
  right : Meta w = Meta u

theorem Pair.local (h : Pair m k t u) : Local m k t u t u := ⟨h,rfl,rfl⟩

theorem Pair.constants (h : Pair m k t u) : ConstantsAgree k m.src t :=
  fun i w n get => ⟨h.known i w n get,h.regs.lit _ _ _ get,h.deps.lit _ _ _ get⟩

theorem Pair.eff (h : Pair m k t u) (file : Kept m i) :
    t.effView i = u.effView (m.ρ.vMap i) := by
  rw [ThreadState.effView,ThreadState.effView,h.view,h.deps.read file]

theorem Pair.word (h : Pair m k t u) (file : Kept m i) :
    t.word i = u.word (m.ρ.vMap i) := by
  rw [ThreadState.word,ThreadState.word,h.regs.read file]

theorem Pair.nat (h : Pair m k t u) (file : Kept m i) :
    t.nat i = u.nat (m.ρ.vMap i) := congrArg (Option.map UInt64.toNat) (h.word file)

theorem Pair.ptr (h : Pair m k t u) (file : Kept m i) :
    t.ptr i = u.ptr (m.ρ.vMap i) := by
  rw [ThreadState.ptr,ThreadState.ptr,h.regs.read file]

theorem Pair.addr (h : Pair m k t u) (file : Kept m i) (raw) :
    Conc.address raw t i = Conc.address raw u (m.ρ.vMap i) := by
  rw [Conc.address,Conc.address,h.ptr file]

variable {w : ThreadState}

theorem Local.trans (h : Local m k t u v w) (g : Local m k v w t' u') :
    Local m k t u t' u' := ⟨g.toPair,g.left.trans h.left,g.right.trans h.right⟩

theorem Local.set (h : Local m k t u v w) (fr : k.get i = none) (r) :
    Local m k t u (v.set i r) (w.set (m.ρ.vMap i) r) :=
  ⟨⟨h.regs.put fr r,h.deps.erase fr,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩,h.left,h.right⟩

theorem Local.number (h : Local m k t u v w) (fr : k.get i = none) (j) :
    Local m k t u (v.number i j) (w.number (m.ρ.vMap i) j) := h.set fr _

theorem Local.derive (h : Local m k t u v w) (fr : k.get i = none) (file : InFile m rs) (r) :
    Local m k t u (v.derived i r rs) (w.derived (m.ρ.vMap i) r (rs.map m.ρ.vMap)) :=
  ⟨⟨h.regs.put fr r,h.deps.put fr (v.deps.joinDeps_bound _) (w.deps.joinDeps_bound _) (h.deps.join file),
    h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩,h.left,h.right⟩

theorem Local.acquire (h : Local m k t u v w) (a) : Local m k t u (v.acquire a) (w.acquire a) :=
  ⟨⟨h.regs,h.deps.grow (View.left _ a) (View.left _ a),h.known,h.tid,h.view,congrArg (·.join a) h.acq,h.rel,h.stores,h.hw,h.used⟩,
    h.left,h.right⟩

theorem Local.advance (h : Local m k t u v w) (a) : Local m k t u (v.advance a) (w.advance a) :=
  ⟨⟨h.regs,h.deps.grow (View.left _ a) (View.left _ a),h.known,h.tid,congrArg (·.join a) h.view,congrArg (·.join a) h.acq,
    h.rel,h.stores,h.hw,h.used⟩,h.left,h.right⟩

theorem Local.wrote (h : Local m k t u v w) (b) :
    Local m k t u (v.wrote b) (w.wrote b) :=
  let p := h.advance b
  ⟨⟨p.regs,p.deps,p.known,p.tid,p.view,p.acq,p.rel,congrArg (·.join b) h.stores,p.hw,p.used⟩,
    p.left,p.right⟩

theorem Local.attach (h : Local m k t u v w) (fr : k.get i = none) (a) :
    Local m k t u (Conc.attach v i a) (Conc.attach w (m.ρ.vMap i) a) :=
  ⟨⟨h.regs,(h.deps.grow (View.left _ a) (View.left _ a)).put fr (View.right _ a) (View.right _ a) rfl,
    h.known,h.tid,h.view,congrArg (·.join a) h.acq,h.rel,h.stores,h.hw,h.used⟩,h.left,h.right⟩

theorem Local.foldSet (h : Local m k t u v w) (fr : Fresh k ds) (r : RawVal) :
    Local m k t u (ds.foldl (fun u i => u.set i r) v)
      ((ds.map m.ρ.vMap).foldl (fun u i => u.set i r) w) := by
  induction ds generalizing v w with
  | nil => exact h
  | cons i ds ih => exact ih (h.set fr.head r) fr.tail

theorem Local.bindFold (h : Local m k t u v w) (fr : Fresh k ds) (vs : List RawVal) :
    Local m k t u ((ds.zip vs).foldl (fun u (i,r) => u.set i r) v)
      (((ds.map m.ρ.vMap).zip vs).foldl (fun u (i,r) => u.set i r) w) := by
  induction ds generalizing v w vs with
  | nil => exact h
  | cons i ds ih =>
    cases vs with
    | nil => exact h
    | cons r rs => exact ih (h.set fr.head r) fr.tail rs

theorem Local.bind (h : Local m k t u v w) (fr : Fresh k ds) (run : v.bindVals ds vs = some t') :
    ∃ w', w.bindVals (ds.map m.ρ.vMap) vs = some w' ∧ Local m k t u t' w' := by
  obtain ⟨_,gd,out⟩ := option_bind_some run
  cases out
  refine ⟨_,?_,h.bindFold fr vs⟩
  rw [ThreadState.bindVals,List.length_map,gd]; rfl

theorem Regs.moving {a b : RegEnv} (base : Regs m k g g') (src : Regs m k a b)
    (fr : Fresh k ds) (file : InFile m rs) {out : RegEnv}
    (run : (ds.zip rs).foldlM (fun env (d,i) => do return env.insert d (← a.find? i)) g = some out) :
    ∃ z, ((ds.map m.ρ.vMap).zip (rs.map m.ρ.vMap)).foldlM
      (fun env (d,i) => do return env.insert d (← b.find? i)) g' = some z ∧ Regs m k out z := by
  induction ds generalizing g g' rs with
  | nil => cases run; exact ⟨_,rfl,base⟩
  | cons i ds ih =>
    cases rs with
    | nil => cases run; exact ⟨_,rfl,base⟩
    | cons r rs =>
      obtain ⟨_,hd,run⟩ := option_bind_some run
      obtain ⟨v,get,hd⟩ := option_bind_some hd
      cases hd
      obtain ⟨_,hit,post⟩ := ih (base.put fr.head v) fr.tail file.tail run
      refine ⟨_,?_,post⟩
      apply Edges.via (x := _) (by apply Edges.via ((src.read file.head).symm.trans get); rfl)
      exact hit

theorem Local.moves (h : Local m k t u v w) (fr : Fresh k ds) (file : InFile m rs)
    (run : v.moves ds rs = some t') :
    ∃ w', w.moves (ds.map m.ρ.vMap) (rs.map m.ρ.vMap) = some w' ∧ Local m k t u t' w' := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,regs,out⟩ := option_bind_some run
  cases out
  obtain ⟨z,hit,post⟩ := h.regs.moving h.regs fr file regs
  refine ⟨{w with regs := z, deps := Output.returned w.deps w.deps (ds.map m.ρ.vMap) (rs.map m.ρ.vMap)},
    ?_,⟨⟨post,h.deps.returns h.deps fr file,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩,
    h.left,h.right⟩⟩
  rw [ThreadState.moves,List.length_map,List.length_map,gd]
  apply Edges.via rfl
  apply Edges.via hit
  rfl

variable {x y : Ctx} {op : PureOp} {raw : RawHeap} {rv : RawVal}

theorem At.head (h : At m x (i::rs)) : At m x [i] :=
  ⟨fun _ a => h.values _ (by cases a with | head => exact .head _ | tail _ n => cases n),h.caps⟩
theorem At.tail (h : At m x (i::rs)) : At m x rs :=
  ⟨fun _ a => h.values _ (.tail _ a),h.caps⟩
theorem At.left (h : At m x (rs ++ ds)) : At m x rs :=
  ⟨fun _ a => h.values _ (List.mem_append.mpr (.inl a)),h.caps⟩
theorem At.right (h : At m x (rs ++ ds)) : At m x ds :=
  ⟨fun _ a => h.values _ (List.mem_append.mpr (.inr a)),h.caps⟩
theorem At.get {v} (h : At m x (i::rs)) (hit : x.val i = some v) : Kept m i :=
  (h.values i (.head _) v hit).1
theorem At.isV {v} (h : At m x (i::rs)) (hit : x.isV i v = true) : Kept m i :=
  h.get (of_decide_eq_true hit)

theorem At.all {f : Nat → Option V} {ys} (h : At m x rs)
    (run : rs.mapM f = some ys)
    (each : ∀ i v, f i = some v → ∃ t, x.val i = some t) : InFile m rs := by
  intro i mem
  obtain ⟨_,_,get⟩ := (Transfer.subMem run).1 i mem
  obtain ⟨_,hit⟩ := each i _ get
  exact (h.values i mem _ hit).1

theorem At.pure {v} (h : At m x rs) (run : Verify.pureType env x op rs = some v) :
    InFile m rs := by
  cases op
  case const =>
    cases rs with
    | nil => exact fun _ h => nomatch h
    | cons => cases run
  case simd op _ =>
    obtain ⟨_,_,rest⟩ := option_bind_some run
    obtain ⟨_,_,rest⟩ := option_bind_some rest
    cases op
    all_goals
      obtain ⟨_,gd,_⟩ := option_bind_some rest
      first | exact h.args (passed gd) | exact h.args (Bool.and_eq_true_iff.mp (passed gd)).2
  case divNz =>
    obtain ⟨_,g,_⟩ := option_bind_some run
    exact h.args (passed g)
  all_goals
    obtain ⟨_,vals,_⟩ := option_bind_some run
    exact h.all vals (fun i v h => ⟨_,h⟩)

theorem Pair.eval {v} (h : Pair m k t u) (ok : At m x rs)
    (ty : Verify.pureType env x op rs = some v) (raw : RawHeap) :
    Conc.evalPure ww m.src raw t rs op =
      Conc.evalPure ww m.dst raw u (rs.map m.ρ.vMap) (m.ρ.pureOp op) := by
  have file := ok.pure ty
  cases op
  case const => cases rs <;> rfl
  case select =>
    rcases rs with _|⟨_,_|⟨_,_|⟨_,_|_⟩⟩⟩ <;> try rfl
    dsimp only [Renaming.pureOp,List.map,Conc.evalPure]
    rw [h.word file.head,h.word file.tail.head,h.word file.tail.tail.head]
  case simd =>
    dsimp only [Renaming.pureOp,Conc.evalPure]
    rw [h.regs.list file]
  case alu =>
    cases rs with
    | nil => rfl
    | cons i rs =>
      cases rs with
      | nil => rfl
      | cons j rs =>
        cases rs with
        | cons => rfl
        | nil =>
          obtain ⟨_,vals,_⟩ := option_bind_some ty
          obtain ⟨a,get,_⟩ := option_bind_some vals
          obtain ⟨_,src,dst⟩ := ok.values i (.head _) a get
          dsimp only [Renaming.pureOp,List.map,Conc.evalPure]
          rw [src,dst,h.word file.head,h.word file.tail.head]
          cases a <;> try rfl
  all_goals
    cases rs with
    | nil => rfl
    | cons i rs =>
      cases rs with
      | nil =>
        first
        | rfl
        | (dsimp only [Renaming.pureOp,List.map,Conc.evalPure]; rw [h.word file.head])
        | (dsimp only [Renaming.pureOp,List.map,Conc.evalPure]; rw [h.ptr file.head])
      | cons j rs =>
        cases rs with
        | cons => rfl
        | nil =>
          first
          | rfl
          | (dsimp only [Renaming.pureOp,List.map,Conc.evalPure]; rw [h.word file.head,h.word file.tail.head])
          | (dsimp only [Renaming.pureOp,List.map,Conc.evalPure]; rw [h.ptr file.head,h.ptr file.tail.head])

theorem Local.folded (h : Local m k t u v w)
    (ty : Known m (update ww k op rs i))
    (run : Conc.evalPure ww m.src raw t rs op = some rv)
    (regs : v.regs.find? i = some rv) (deps : v.deps.get i = t.deps.joinDeps rs)
    (before : ConstantsAgree k m.src t) :
    Local m (update ww k op rs i) t u v w := by
  refine ⟨⟨⟨h.regs.read,?_⟩,⟨h.deps.read,?_⟩,ty,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩,h.left,h.right⟩
  all_goals
    intro j width n hit
    unfold update at hit
    split at hit
    · first | exact h.regs.lit _ _ _ hit | exact h.deps.lit _ _ _ hit
    rename_i z eq
    obtain ⟨a,b⟩ := z
    by_cases same : j = i
    · subst j
      rw [Verify.Table.get_put_same] at hit
      cases hit
      obtain ⟨ev,_,empty⟩ := foldValue_sound before eq raw
      cases run.symm.trans ev
      first | exact regs | exact deps.trans empty
    rw [Verify.Table.get_put_ne _ _ same] at hit
    first | exact h.regs.lit _ _ _ hit | exact h.deps.lit _ _ _ hit

theorem Pair.skip (h : Pair m k t u) (outside : ¬ Kept m i) (fr : k.get i = none)
    (ty : Known m (update ww k op rs i)) (run : Conc.evalPure ww m.src raw t rs op = some rv) :
    Pair m (update ww k op rs i) (t.derived i rv rs) u := by
  have rel : Local m k t u (t.derived i rv rs) u := by
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩,rfl,rfl⟩
    · intro j kept
      have ne : j ≠ i := fun e => outside (e ▸ kept)
      dsimp only [ThreadState.derived]
      rw [SortedMap.find?_insert_ne _ _ ne]; exact h.regs.read kept
    · intro j w n get
      dsimp only [ThreadState.derived]
      rw [SortedMap.find?_insert_ne _ _ (other get fr)]; exact h.regs.lit _ _ _ get
    · intro j kept
      have ne : j ≠ i := fun e => outside (e ▸ kept)
      dsimp only [ThreadState.derived]
      rw [RegDep.get_other _ ne]; exact h.deps.read kept
    intro j w n get
    dsimp only [ThreadState.derived]
    rw [RegDep.get_other _ (other get fr)]; exact h.deps.lit _ _ _ get
  exact (rel.folded ty run (SortedMap.find?_insert_same ..) (RegDep.get_set _ _ _ (t.deps.joinDeps_bound _)) h.constants).toPair

theorem Pair.pure {p : Env} (h : Pair m k t u)
    (src : Verify.step p x (.pure op rs i) = some y)
    (ok : At m x (Passes.Ports.instr (propagate ww k op rs i)).reads)
    (fr : k.get i = none) (ty : Known m (update ww k op rs i))
    (run : Conc.evalPure ww m.src raw t rs op = some rv) :
    ∃ op' rs', m.ρ.instr (propagate ww k op rs i) = .pure op' rs' (m.ρ.vMap i) ∧
      Conc.evalPure ww m.dst raw u rs' op' = some rv ∧
      Local m (update ww k op rs i) t u (t.derived i rv rs) (u.derived (m.ρ.vMap i) rv rs') := by
  obtain ⟨_,check,_⟩ := option_bind_some src
  have finish {args} (eq : t.deps.joinDeps rs = u.deps.joinDeps args) :
      Local m (update ww k op rs i) t u (t.derived i rv rs) (u.derived (m.ρ.vMap i) rv args) := by
    have mid : Local m k t u (t.derived i rv rs) (u.derived (m.ρ.vMap i) rv args) :=
      ⟨⟨h.regs.put fr rv,h.deps.put fr (t.deps.joinDeps_bound _) (u.deps.joinDeps_bound _) eq,
        h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩,rfl,rfl⟩
    exact mid.folded ty run (SortedMap.find?_insert_same ..) (RegDep.get_set _ _ _ (t.deps.joinDeps_bound _)) h.constants
  unfold propagate at ok ⊢
  cases eq : foldValue ww k op rs with
  | none =>
    rw [eq] at ok
    exact ⟨_,_,rfl,(h.eval ok check raw).symm.trans run,finish (h.deps.join (ok.pure check))⟩
  | some z =>
    obtain ⟨a,b⟩ := z
    obtain ⟨ev,trunc,empty⟩ := foldValue_sound h.constants eq raw
    cases run.symm.trans ev
    refine ⟨.const a b,[],rfl,?_,finish empty⟩
    rw [Conc.evalPure,trunc]; rfl

abbrev JMap := SortedMap JoinId JoinTarget
abbrev LMap := SortedMap JoinId (Option JoinTarget)
abbrev Target := Option JoinTarget
variable {js js₀ : Keys} {k₀ : Constants} {a₁ a₂ : JMap} {b₁ b₂ : LMap} {l₁ l₂ : Target}

def SubK (k₀ k : Constants) := ∀ i w n, k₀.get i = some (w,n) → k.get i = some (w,n)
def SubJ (a b : Keys) := ∀ i p, a.get i = some p → b.get i = some p

theorem extendK (fr : k.get i = none) : SubK k (update ww k op rs i) := by
  intro j w n get
  unfold update
  split
  · exact get
  rw [Verify.Table.get_put_ne _ _ (other get fr)]
  exact get

theorem Pair.restrict (h : Pair m k t u) (sub : SubK k₀ k) : Pair m k₀ t u :=
  {h with
   regs := ⟨h.regs.read,fun i w n get => h.regs.lit i w n (sub i w n get)⟩
   deps := ⟨h.deps.read,fun i w n get => h.deps.lit i w n (sub i w n get)⟩
   known := fun i w n get => h.known i w n (sub i w n get)}

def SameAt (js : Keys) (a : JMap) (b : LMap) (a' : JMap) (b' : LMap) :=
  ∀ i p, js.get i = some p → a'.find? i = a.find? i ∧ b'.find? i = b.find? i

/-- A join saves the loop enclosing its declaration. Jumping restores that
loop and restricts the known constants to those visible at the declaration.
Entries outside the lexical join table may remain in the machine maps. -/
inductive Control (ww : WordWidth) (m : Profile) :
    Keys → Constants → JMap → LMap → Target → JMap → LMap → Target → Prop where
  | nil : Control ww m .nil .nil .empty .empty none .empty .empty none
  | grow {js k a b l a' b' l' k'} :
    Control ww m js k a b l a' b' l' → SubK k k' → Control ww m js k' a b l a' b' l'
  | weaken {js k a b l a' b' l' c d c' d'} :
    Control ww m js k a b l a' b' l' → SameAt js a b c d → SameAt js a' b' c' d' →
    Control ww m js k c d l c' d' l'
  | jp {js k a b l a' b' l' i p ds e e'} :
    Control ww m js k a b l a' b' l' → js.get i = none → Fresh k ds → Code ww m js k e e' →
    Control ww m (js.put i p) k (a.insert i (ds,e)) (b.insert i l) l
      (a'.insert i (ds.map m.ρ.vMap,e')) (b'.insert i l') l'
  | loop {js k a b l a' b' l' ds e e'} :
    Control ww m js k a b l a' b' l' → Fresh k ds → Code ww m js k e e' →
    Control ww m js k a b (some (ds,e)) a' b' (some (ds.map m.ρ.vMap,e'))

theorem inserted {a : JMap} {b : LMap} {v l} (sub : SubJ js₀ js)
    (fr : js.get i = none) : SameAt js₀ a b (a.insert i v) (b.insert i l) := by
  intro j p get
  have ne : j ≠ i := by intro eq; subst j; cases fr.symm.trans (sub _ _ get)
  exact ⟨SortedMap.find?_insert_ne _ _ ne,SortedMap.find?_insert_ne _ _ ne⟩

theorem subIns {p} (sub : SubJ js₀ js) (fr : js.get i = none) : SubJ js₀ (js.put i p) := by
  intro j v hit
  have ne : j ≠ i := by intro eq; subst j; cases fr.symm.trans (sub _ _ hit)
  rw [Verify.Table.get_put_ne _ _ ne]
  exact sub _ _ hit

theorem Control.jump {p} (h : Control ww m js k a₁ b₁ l₁ a₂ b₂ l₂) (get : js.get i = some p) :
    ∃ ds e e' js₀ k₀, a₁.find? i = some (ds,e) ∧ a₂.find? i = some (ds.map m.ρ.vMap,e') ∧
      SubJ js₀ js ∧ SubK k₀ k ∧ Fresh k₀ ds ∧ Code ww m js₀ k₀ e e' ∧
      Control ww m js₀ k₀ a₁ b₁ ((b₁.find? i).getD none) a₂ b₂ ((b₂.find? i).getD none) := by
  induction h with
  | nil => unfold Verify.Table.get at get; generalize (i+1).log2 = n at get; cases n <;> cases get
  | loop _ _ _ ih => exact ih get
  | grow _ sub ih =>
    obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := ih get
    exact ⟨_,_,_,_,_,a,b,c,fun i w n h => sub _ _ _ (d i w n h),e,f,g⟩
  | weaken _ x y ih =>
    obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := ih get
    refine ⟨_,_,_,_,_,(x _ _ get).1.trans a,(y _ _ get).1.trans b,c,d,e,f,?_⟩
    rw [(x _ _ get).2,(y _ _ get).2]
    exact g.weaken (fun i p h => x _ _ (c i p h)) (fun i p h => y _ _ (c i p h))
  | @jp js k _ _ _ _ _ _ j _ _ _ _ prev fr fresh code ih =>
    by_cases eq : i = j
    · subst i
      have sub : SubJ js js := fun _ _ h => h
      refine ⟨_,_,_,_,_,SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,
        subIns sub fr,fun _ _ _ h => h,fresh,code,?_⟩
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      exact prev.weaken (inserted sub fr) (inserted sub fr)
    rw [Verify.Table.get_put_ne _ _ eq] at get
    obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := ih get
    rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq,
        SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
    exact ⟨_,_,_,_,_,a,b,subIns c fr,d,e,f,g.weaken (inserted c fr) (inserted c fr)⟩

theorem Control.cont {target} (h : Control ww m js k a₁ b₁ l₁ a₂ b₂ l₂) (get : l₁ = some target) :
    ∃ ds e e' js₀ k₀, target = (ds,e) ∧ l₂ = some (ds.map m.ρ.vMap,e') ∧
      SubJ js₀ js ∧ SubK k₀ k ∧ Fresh k₀ ds ∧ Code ww m js₀ k₀ e e' ∧
      Control ww m js₀ k₀ a₁ b₁ l₁ a₂ b₂ l₂ := by
  induction h with
  | nil => cases get
  | loop prev fr code _ =>
    cases get
    exact ⟨_,_,_,_,_,rfl,rfl,fun _ _ h => h,fun _ _ _ h => h,fr,code,.loop prev fr code⟩
  | grow _ sub ih =>
    obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := ih get
    exact ⟨_,_,_,_,_,a,b,c,fun i w n h => sub _ _ _ (d i w n h),e,f,g⟩
  | weaken _ x y ih =>
    obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := ih get
    exact ⟨_,_,_,_,_,a,b,c,d,e,f,g.weaken (fun i p h => x _ _ (c i p h))
      (fun i p h => y _ _ (c i p h))⟩
  | jp _ fr _ _ ih =>
    obtain ⟨_,_,_,_,_,a,b,c,d,e,f,g⟩ := ih get
    exact ⟨_,_,_,_,_,a,b,subIns c fr,d,e,f,g.weaken (inserted c fr) (inserted c fr)⟩

structure Saved (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (js : Keys) (k : Constants)
    (a b : ConcFrame) : Prop where
  src : types.get a.funcId = some m.src
  dst : types'.get b.funcId = some m.dst
  acq : a.savedAcq = b.savedAcq
  regs : Regs m k a.regs b.regs
  deps : Deps m k a.savedDeps b.savedDeps
  known : Known m k
  ctrl : Control ww m js k a.joins a.joinLoops a.loopTarget b.joins b.joinLoops b.loopTarget
  hw : a.hwStack = b.hwStack
  outs : b.outVals = a.outVals.map m.ρ.vMap
  fresh : Fresh k a.outVals
  code : Code ww m js k a.next b.next

inductive Stack (ww : WordWidth) (types types' : ProgTypes) : List ConcFrame → List ConcFrame → Prop where
  | nil : Stack ww types types' [] []
  | cons {m js k a b as bs} : Saved ww types types' m js k a b → Stack ww types types' as bs →
    Stack ww types types' (a::as) (b::bs)

structure Linked (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (js : Keys) (k : Constants)
    (t u : ThreadState) : Prop where
  src : types.get t.funcId = some m.src
  dst : types'.get u.funcId = some m.dst
  ctrl : Control ww m js k t.joins t.joinLoops t.loopTarget u.joins u.joinLoops u.loopTarget
  stack : Stack ww types types' t.callStack u.callStack
  done : t.completed = u.completed
  joined : t.joined = u.joined

theorem Linked.grow (l : Linked ww types types' m js k t u) {k'} (sub : SubK k k') :
    Linked ww types types' m js k' t u := {l with ctrl := l.ctrl.grow sub}

theorem Linked.local (l : Linked ww types types' m js k t u) (h : Local m k t u v w) :
    Linked ww types types' m js k v w := by
  have a := h.left
  have b := h.right
  simp only [Meta,Prod.mk.injEq] at a b
  constructor <;> simp only [a,b]
  · exact l.src
  · exact l.dst
  · exact l.ctrl
  · exact l.stack
  · exact l.done
  · exact l.joined

def Aligned (ww : WordWidth) (types types' : ProgTypes) (t u : ThreadState) :=
  ∃ m js k, Pair m k t u ∧ Linked ww types types' m js k t u ∧ Head ww m js k t.expr u.expr

abbrev Related (ww : WordWidth) (types types' : ProgTypes) := ThreadPair ww types (Aligned ww types types')
abbrev Shadow (ww : WordWidth) (types types' : ProgTypes) := SimState ww types (Aligned ww types types')

theorem Pair.next (h : Pair m k t u) (e e') :
    Pair m k {t with expr := e} {u with expr := e'} :=
  ⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩

theorem Linked.next (l : Linked ww types types' m js k t u) (e e') :
    Linked ww types types' m js k {t with expr := e} {u with expr := e'} :=
  ⟨l.src,l.dst,l.ctrl,l.stack,l.done,l.joined⟩

theorem Pair.left (h : Pair m k t u) (e) : Pair m k {t with expr := e} u :=
  ⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩

theorem Linked.left (l : Linked ww types types' m js k t u) (e) :
    Linked ww types types' m js k {t with expr := e} u :=
  ⟨l.src,l.dst,l.ctrl,l.stack,l.done,l.joined⟩

/-- Peel off exactly the deleted source prefix. The remaining correspondence
has its skip flag cleared, so both threads are ready for a matching step. -/
theorem linkPrefix {skip e e'} (code : Correspondence ww m skip js k e e') (h : Pair m k t u)
    (l : Linked ww types types' m js k t u) (a : t.expr = e) (b : u.expr = e') :
    Prefix ww types (Aligned ww types types') t u := by
  induction code generalizing t u with
  | @dead js k op args d e endExpr out fr ty _ ih =>
    apply Prefix.dead l.src a
    intro raw v run
    have mid := (h.skip out fr.head ty run).left e
    exact ih mid
      ⟨l.src,l.dst,l.ctrl.grow (extendK fr.head),l.stack,l.done,l.joined⟩ rfl b
  | prune pick get _ ih =>
    exact .prune l.src a h.constants pick get (ih (h.left _) (l.left _) rfl b)
  | pure => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.pure <;> assumption⟩
  | instr => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.instr <;> assumption⟩
  | call => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.call <;> assumption⟩
  | join => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.join <;> assumption⟩
  | jp => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.jp <;> assumption⟩
  | loop => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.loop <;> assumption⟩
  | branch => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.branch <;> assumption⟩
  | jmp => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.jmp <;> assumption⟩
  | cont => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.cont <;> assumption⟩
  | tail => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.tail <;> assumption⟩
  | ret => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.ret <;> assumption⟩
  | exit => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.exit <;> assumption⟩
  | trap => exact .ready ⟨_,_,_,h,l,by rw [a,b]; apply Correspondence.trap <;> assumption⟩

theorem link {e e'} (code : Code ww m js k e e') (h : Pair m k t u)
    (l : Linked ww types types' m js k t u) (a : t.expr = e) (b : u.expr = e') :
    Related ww types types' t u :=
  ⟨h.tid,l.done,l.joined,h.view,fun _ _ => linkPrefix code h l a b⟩

theorem Local.next (h : Local m k t u v w) (l : Linked ww types types' m js k t u)
    {e e'} (code : Code ww m js k e e') : Related ww types types' {v with expr := e} {w with expr := e'} :=
  link code (h.toPair.next _ _) ((l.local h).next _ _) rfl rfl

theorem Local.resume (h : Local m k t u v w) (l : Linked ww types types' m js k t u)
    (code : Code ww m js k t.expr u.expr) : Related ww types types' v w := by
  have a := h.left
  have b := h.right
  simp only [Meta,Prod.mk.injEq] at a b
  exact link code h.toPair (l.local h) a.2.2.2.1 b.2.2.2.1

theorem acquireEval (ft raw t args op a) :
    Conc.evalPure ww ft raw (ThreadState.acquire t a) args op = Conc.evalPure ww ft raw t args op := by
  cases op <;> try rfl
  all_goals cases args <;> try rfl
  all_goals rename_i rs; cases rs <;> try rfl
  all_goals rename_i rs; cases rs <;> rfl

theorem growJoin (h : a.le b) (dep : RegDep a) (rs) :
    (dep.grow h).joinDeps rs = dep.joinDeps rs := by
  induction rs with
  | nil => rfl
  | cons i rs ih => rw [RegDep.joinDeps,RegDep.joinDeps,ih]; rfl

theorem acquireDerived (t : ThreadState) (a d v rs) :
    (t.acquire a).derived d v rs = (t.derived d v rs).acquire a := by
  have eq {b} (h : t.acqView.le b) {x y : View} (hx : x.le b) (hy : y.le t.acqView) (e : x = y) :
      (t.deps.grow h).set d x hx = (t.deps.set d y hy).grow h := by
    subst x
    unfold RegDep.set
    split <;> rfl
  unfold ThreadState.derived ThreadState.acquire
  dsimp only
  rw [eq _ _ (t.deps.joinDeps_bound rs) (growJoin _ _ _)]

theorem acquireThread (h : Related ww types types' t u) (a) :
    Related ww types types' (t.acquire a) (u.acquire a) := by
  refine ⟨h.tid,h.completed,h.joined,h.view,?_⟩
  intro live join
  have pre := h.active live join
  clear h live join
  induction pre with
  | ready hit =>
    obtain ⟨_,_,_,pair,l,head⟩ := hit
    exact .ready ⟨_,_,_,(pair.local.acquire a).toPair,l.local (pair.local.acquire a),head⟩
  | prune ty expr agree pick get _ ih =>
    exact .prune ty expr (fun i w n hit => agree i w n hit) pick get ih
  | @dead t u ft op args d e ty expr _ ih =>
    refine .dead ty expr ?_
    intro raw v run
    rw [acquireEval] at run
    have eq := acquireDerived {t with expr := e} a d v args
    have post := ih raw v run
    rw [← eq] at post
    exact post

theorem SimState.put {rel : Pairing} (sh : SimState ww types rel s s')
    (i) (relate : ThreadPair ww types rel t u) :
    SimState ww types rel {s with threads := s.threads.insert i t}
      {s' with threads := s'.threads.insert i u} := by
  refine ⟨sh.heap,sh.status,sh.tid,sh.addr,sh.caps,?_⟩
  intro j
  dsimp only
  by_cases eq : j = i
  · subst j
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .some relate
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact sh.threads _

theorem SimState.memory {rel : Pairing} (sh : SimState ww types rel s s') (h) :
    SimState ww types rel {s with heap := h} {s' with heap := h} :=
  ⟨rfl,sh.status,sh.tid,sh.addr,sh.caps,sh.threads⟩

abbrev Entries := List (Nat × ThreadState)
abbrev Threads := SortedMap Nat ThreadState
def live (xs : Entries) := xs.filter fun x => x.2.completed.isNone
def combined (xs : Entries) (v : View) := xs.foldl (fun a x => a.join x.2.curView) v
def broadcast (xs : Entries) (v : View) (ts : Threads) :=
  xs.foldl (fun ts (k,b) => ts.insert k (b.acquire v)) ts

inductive EntriesRel (ww : WordWidth) (types types' : ProgTypes) : Entries → Entries → Prop where
  | nil : EntriesRel ww types types' [] []
  | cons {t u i xs ys} : Related ww types types' t u → EntriesRel ww types types' xs ys →
      EntriesRel ww types types' ((i,t)::xs) ((i,u)::ys)

def keys (xs : Entries) := SortedMap.mapWithKeyList (fun _ _ => ()) xs

theorem entriesRel {xs ys} (eq : keys xs = keys ys)
    (rel : ∀ i t u, (i,t) ∈ xs → (i,u) ∈ ys → Related ww types types' t u) :
    EntriesRel ww types types' (live xs) (live ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact .nil | cases eq
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨j,u⟩ := y
      change (i,())::keys xs = (j,())::keys ys at eq
      obtain ⟨eq,tail⟩ := List.cons.inj eq
      cases eq
      have h := rel _ _ _ (.head _) (.head _)
      have rest := ih tail (fun i t u a b => rel i t u (.tail _ a) (.tail _ b))
      dsimp only [live,List.filter]
      rw [h.completed]
      split
      · exact .cons h rest
      exact rest

/-- Global expedited fences fold over the live thread table in key order.
Sorted map extensionality gives identical key lists before filtering. -/
theorem liveRel (sh : Shadow ww types types' s s') :
    EntriesRel ww types types' (live s.threads.entries) (live s'.threads.entries) := by
  have eq : s.threads.mapVals (fun _ => ()) = s'.threads.mapVals (fun _ => ()) := by
    apply SortedMap.ext
    intro i
    rw [SortedMap.find?_mapVals,SortedMap.find?_mapVals]
    have rel := sh.threads i
    generalize s.threads.find? i = x at rel ⊢
    generalize s'.threads.find? i = y at rel ⊢
    cases rel <;> rfl
  apply entriesRel (congrArg SortedMap.entries eq)
  intro i t u x y
  have rel := sh.threads i
  rw [(SortedMap.find?_eq_some_iff_mem _ _ _).mpr x,(SortedMap.find?_eq_some_iff_mem _ _ _).mpr y] at rel
  cases rel; assumption

theorem EntriesRel.combine {xs ys} (h : EntriesRel ww types types' xs ys) (a) :
    combined xs a = combined ys a := by
  induction h generalizing a with
  | nil => rfl
  | cons rel _ ih =>
    dsimp only [combined,List.foldl]
    rw [rel.view]
    exact ih _

theorem EntriesRel.send {xs ys} (h : EntriesRel ww types types' xs ys) (a)
    (sh : Shadow ww types types' s s') :
    Shadow ww types types' {s with threads := broadcast xs a s.threads}
      {s' with threads := broadcast ys a s'.threads} := by
  induction h generalizing s s' with
  | nil => exact sh
  | cons rel _ ih => exact ih (sh.put _ (acquireThread rel a))

theorem Local.release (h : Local m k t u v w) :
    Local m k t u {v with relView := v.curView} {w with relView := w.curView} :=
  ⟨⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,h.view,h.stores,h.hw,h.used⟩,h.left,h.right⟩

theorem Local.releaseStores (h : Local m k t u v w) :
    Local m k t u {v with relView := v.relView.join v.storeView}
      {w with relView := w.relView.join w.storeView} :=
  ⟨⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,by
    change v.relView.join v.storeView = w.relView.join w.storeView
    rw [h.rel,h.stores],h.stores,h.hw,h.used⟩,
    h.left,h.right⟩

theorem barrier (sh : Shadow ww types types' s s') (h : Pair m k t u) (kind) :
    Shadow ww types types' (Conc.barrier s t kind).1 (Conc.barrier s' u kind).1 ∧
    Local m k t u (Conc.barrier s t kind).2 (Conc.barrier s' u kind).2 := by
  let v := if Verify.gaining kind then t.advance t.acqView else t
  let w := if Verify.gaining kind then u.advance u.acqView else u
  have mid : Local m k t u v w := by
    unfold v w
    rw [h.acq]
    split
    · exact h.local.advance _
    exact h.local
  have glob : Shadow ww types types'
      {s with threads := broadcast (live s.threads.entries) v.curView s.threads}
      {s' with threads := broadcast (live s'.threads.entries) w.curView s'.threads} ∧
      Local m k t u
        {v.advance (combined (live s.threads.entries) v.curView) with
          relView := (v.advance (combined (live s.threads.entries) v.curView)).curView}
        {w.advance (combined (live s'.threads.entries) w.curView) with
          relView := (w.advance (combined (live s'.threads.entries) w.curView)).curView} := by
    rw [mid.view,(liveRel sh).combine]
    exact ⟨(liveRel sh).send _ sh,(mid.advance _).release⟩
  have seq {g g' : ViewHeap} (he : g = g') :
      Shadow ww types types' {s with heap := {g with scFenceView := (v.advance g.scFenceView).curView}}
        {s' with heap := {g' with scFenceView := (w.advance g'.scFenceView).curView}} ∧
      Local m k t u
        {v.advance g.scFenceView with relView := (v.advance g.scFenceView).curView}
        {w.advance g'.scFenceView with relView := (w.advance g'.scFenceView).curView} := by
    subst g'
    refine ⟨?_,(mid.advance _).release⟩
    rw [(mid.advance g.scFenceView).view]
    exact sh.memory _
  cases kind <;> first | exact glob | exact ⟨sh,mid⟩ | skip
  rename_i ord _
  cases ord <;> first | exact ⟨sh,mid⟩ | exact ⟨sh,mid.release⟩ | exact seq sh.heap | exact ⟨sh,mid.releaseStores⟩

variable {ty : Verify.E} {mmio : MmioOracle}
  {limit : Nat} {ext : ExternOracle}

structure Pointer (m : Profile) (r : Nat) : Prop where
  file : Kept m r
  typed : ∃ ty o a b, m.src.valTy r = some (.ptr ty o a b) ∧
    m.dst.valTy (m.ρ.vMap r) = some (.ptr ty o a b)

theorem At.address {o a} (ok : At m x (r::rs)) (run : Verify.address env x r o = some a) :
    Pointer m r := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨file,src,dst⟩ := ok.values r (.head _) _ get
  exact ⟨file,_,_,_,_,src,dst⟩

theorem At.atom {o c s f a} (ok : At m x (r::rs))
    (run : Verify.atom env x a r o c s f = some ty) : Pointer m r := by
  obtain ⟨_,ad,_⟩ := option_bind_some run
  exact ok.address ad

theorem At.slots {n ps pv o vals} (h : At m x rs)
    (run : (rs.zipIdx i).mapM (TransferOps.slotRead y n ps pv o) = some vals) (eq : y.vs = x.vs) : InFile m rs := by
  induction rs generalizing i vals with
  | nil => exact fun _ mem => nomatch mem
  | cons r rs ih =>
    rw [List.zipIdx_cons,Verify.mapM_cons] at run
    obtain ⟨_,hd,run⟩ := option_bind_some run
    obtain ⟨_,tl,_⟩ := option_bind_some run
    obtain ⟨_,get,_⟩ := option_bind_some hd
    intro j mem
    cases mem with
    | head => exact h.get (by rw [Ctx.val,← eq]; exact get)
    | tail _ mem => exact ih h.tail tl _ mem

theorem At.pack {pd n ps pv tag tok res} (h : At m x (tag.toList ++ rs))
    (run : Verify.packIn y pd n ps pv tag rs tok = some res) (eq : y.vs = x.vs) : InFile m (tag.toList ++ rs) := by
  rw [TransferOps.inputForm] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,slots,_⟩ := option_bind_some run
  intro i mem
  cases List.mem_append.mp mem with
  | inr hit => exact h.right.slots slots eq _ hit
  | inl hit =>
    cases tag with
    | none => cases hit
    | some j =>
      cases hit with
      | head => exact h.left.get (by rw [Ctx.val,← eq]; exact of_decide_eq_true (passed gd))
      | tail _ mem => cases mem

theorem At.input {tok z} (h : At m x rs) (run : Verify.dataIn env z ty rs tok = some y) (eq : z.vs = x.vs) :
    InFile m rs := by
  cases ty <;> try contradiction
  case bits =>
    obtain ⟨_,g,_⟩ := option_bind_some run
    have args := (Bool.and_eq_true_iff.mp (passed g)).2
    unfold Ctx.args at args
    cases x; cases z; dsimp only at eq; subst eq
    exact h.args args
  case pack =>
    cases rs with
    | nil => cases run
    | cons =>
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,pack,_⟩ := option_bind_some run
      exact At.pack h pack eq

theorem At.atomIn (h : At m x rs) (run : Verify.atomIn env x ty rs = true) : InFile m rs := by
  cases ty
  case data => exact h.args (vs := [env.word,env.word]) run
  all_goals
    dsimp only [Verify.atomIn] at run
    obtain ⟨_,hit⟩ := Structural.present.mp run
    exact h.input hit rfl

/-- Forward transport of successful evaluations. Source progress discharges
the success premise when the scheduler selects an enabled thread. -/
def Runs {α : Type} (R : α → α → Prop) (a b : Option α) :=
  ∀ x, a = some x → ∃ y, b = some y ∧ R x y

theorem Runs.same {α β : Type} {R : β → β → Prop} {a : Option α} {f g : α → Option β}
    (h : ∀ x, Runs R (f x) (g x)) : Runs R (a >>= f) (a >>= g) := by
  intro v run
  obtain ⟨x,get,run⟩ := option_bind_some run
  obtain ⟨y,out,rel⟩ := h x v run
  exact ⟨_,Edges.via get out,rel⟩

theorem Runs.pure {α : Type} {R : α → α → Prop} {x y : α} (h : R x y) :
    Runs R (some x) (some y) := by
  intro z eq; cases eq; exact ⟨_,rfl,h⟩

theorem Runs.fail {α : Type} {R : α → α → Prop} {y} : Runs R none y :=
  fun _ h => nomatch h

theorem Runs.thenRun {α β : Type} {P : α → α → Prop} {R : β → β → Prop}
    {a b : Option α} {f g : α → Option β} (pre : Runs P a b)
    (h : ∀ x y, P x y → Runs R (f x) (g y)) : Runs R (a >>= f) (b >>= g) := by
  intro z run
  obtain ⟨x,get,run⟩ := option_bind_some run
  obtain ⟨y,hit,rel⟩ := pre x get
  obtain ⟨w,out,post⟩ := h x y rel z run
  exact ⟨_,Edges.via hit out,post⟩

def Change (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (k : Constants) (t u : ThreadState)
    (a b : Conc.Change) := observeAction a.2.2 = observeAction b.2.2 ∧
  Shadow ww types types' a.1 b.1 ∧ Local m k t u a.2.1 b.2.1

abbrev Changes (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (k : Constants) (t u : ThreadState) :=
  Runs (Change ww types types' m k t u)

theorem changed {ev ev'} (sh : Shadow ww types types' s s') (h : Local m k t u v w) (obs : observeAction ev = observeAction ev' := by rfl) :
    Changes ww types types' m k t u (some (s,v,ev)) (some (s',w,ev')) :=
  Runs.pure ⟨obs,sh,h⟩

theorem Pair.pick (h : Pair m k t u) (file : Kept m r) (g n ts ord) :
    Conc.pick g t r n ts ord = Conc.pick g u (m.ρ.vMap r) n ts ord := by
  unfold Conc.pick
  rw [h.ptr file,h.eff file]

theorem Pointer.slots (pt : Pointer m r) (ty) :
    Conc.atomSlots m.src r ty = Conc.atomSlots m.dst (m.ρ.vMap r) ty := by
  obtain ⟨_,_,_,_,a,b⟩ := pt.typed
  unfold Conc.atomSlots
  rw [a,b]

theorem Pointer.read (pt : Pointer m r) (g ty bs) :
    Conc.atomRead ww m.src g r ty bs = Conc.atomRead ww m.dst g (m.ρ.vMap r) ty bs := by
  cases ty <;> try rfl
  dsimp only [Conc.atomRead]
  rw [pt.slots]

theorem Pointer.bytes (pt : Pointer m r) (g ty bs) :
    Conc.atomBytes ww m.src g r ty bs = Conc.atomBytes ww m.dst g (m.ρ.vMap r) ty bs := by
  cases ty <;> try rfl
  dsimp only [Conc.atomBytes]
  rw [pt.slots]

theorem Local.attachAll (h : Local m k t u v w) (fr : Fresh k ds) (a) :
    Local m k t u (ds.foldl (fun x d => Conc.attach x d a) v)
      ((ds.map m.ρ.vMap).foldl (fun x d => Conc.attach x d a) w) := by
  induction ds generalizing v w with
  | nil => exact h
  | cons i ds ih => exact ih (h.attach fr.head a) fr.tail

def Observed (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (k : Constants) (t u : ThreadState)
    (a b : ConcState × ThreadState) := Shadow ww types types' a.1 b.1 ∧ Local m k t u a.2 b.2

theorem observe (sh : Shadow ww types types' s s') (h : Pair m k t u) (_file : Kept m r)
    (fr : Fresh k ds) (ord msg vs) :
    Runs (Observed ww types types' m k t u) (Conc.observe s t r ord msg ds vs)
      (Conc.observe s' u (m.ρ.vMap r) ord msg (ds.map m.ρ.vMap) vs) := by
  unfold Conc.observe
  apply Runs.thenRun (P := Local m k t u) (fun _ run => (h.local.advance _).bind fr run)
  intro x y mid
  cases ord
  all_goals first
    | exact Runs.pure ⟨sh,(mid.acquire _).attachAll fr _⟩
    | exact Runs.pure ⟨sh,mid.advance _⟩
    | skip
  dsimp only
  rw [sh.heap]
  refine Runs.pure ⟨?_,mid.advance _⟩
  exact sh.memory _

def Published (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (k : Constants) (t u : ThreadState)
    (a b : ConcState × ThreadState × MemMsg) :=
  Shadow ww types types' a.1 b.1 ∧ Local m k t u a.2.1 b.2.1

theorem publish (sh : Shadow ww types types' s s') (h : Pair m k t u) (file : Kept m r) (ord bs) :
    Runs (Published ww types types' m k t u) (Conc.publish s t r ord bs)
      (Conc.publish s' u (m.ρ.vMap r) ord bs) := by
  unfold Conc.publish
  rw [h.ptr file,sh.heap,h.tid]
  apply Runs.same
  rintro ⟨l,o⟩
  apply Runs.same
  intro ph
  let sc := decide (ord = SyncOrder.seqCst)
  let v := if sc then t.advance s'.heap.scFenceView else t
  let w := if sc then u.advance s'.heap.scFenceView else u
  have mid : Local m k t u v w := by
    unfold v w; split
    · exact h.local.advance _
    exact h.local
  have cur := mid.view
  have rel := mid.rel
  unfold v w sc at cur rel
  dsimp only
  rw [cur,rel]
  split
  · apply Runs.same
    rintro ⟨g,msg⟩
    exact Runs.pure ⟨sh.memory _,mid.wrote _⟩
  exact Runs.fail

theorem cas (sh : Shadow ww types types' s s') (h : Pair m k t u) (pt : Pointer m r)
    {exp des : List Nat} (args : InFile m exp) (vals : InFile m des)
    (fr : Fresh k (ds ++ [i])) (c ty weak succ fail) :
    Changes ww types types' m k t u (Conc.cas ww m.src c s t ty weak succ fail r exp des ds i)
      (Conc.cas ww m.dst c s' u ty weak succ fail (m.ρ.vMap r) (exp.map m.ρ.vMap)
        (des.map m.ρ.vMap) (ds.map m.ρ.vMap) (m.ρ.vMap i)) := by
  unfold Conc.cas
  rw [h.ptr pt.file,sh.heap,h.regs.list args,h.regs.list vals,h.eff pt.file]
  apply Runs.same
  rintro ⟨l,o⟩
  dsimp only
  rw [h.pick pt.file]
  apply Runs.same
  intro msg
  rw [pt.read]
  apply Runs.same
  intro old
  apply Runs.same
  intro xs
  apply Runs.same
  intro _
  apply Runs.thenRun (observe sh h pt.file fr.left _ _ _)
  rintro ⟨z,v⟩ ⟨z',w⟩ ⟨next,mid⟩
  dsimp only at next mid ⊢
  split
  · exact changed next (mid.number fr.right.head _)
  rw [next.heap]
  apply Runs.same
  intro _
  apply Runs.same
  intro ys
  rw [pt.bytes]
  apply Runs.same
  intro bs
  apply Runs.thenRun (publish next mid.toPair pt.file _ _)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
  exact changed post ((mid.trans done).number fr.right.head _)

theorem effect (sh : Shadow ww types types' s s') (h : Pair m k t u) {op}
    (ok : At m x (Ports.effect op).reads) (fr : Fresh k (Ports.effect op).vals)
    (run : Verify.effects env x op = some y) (mmio c) :
    Changes ww types types' m k t u (Conc.effect ww m.src mmio c s t op)
      (Conc.effect ww m.dst mmio c s' u (m.ρ.effect op)) := by
  cases op <;> dsimp only [Ports.effect,Verify.effects.eq_def] at ok fr run
  all_goals unfold Conc.effect; dsimp only [Renaming.effect]
  case ioEmit =>
    obtain ⟨_,g,_⟩ := option_bind_some run
    rw [h.word (ok.isV (Bool.and_eq_true_iff.mp (passed g)).2),sh.heap,h.tid]
    apply Runs.same
    intro _
    exact changed (sh.memory _) h.local
  case mmioLoad =>
    obtain ⟨_,g,_⟩ := option_bind_some run
    rw [h.word (ok.isV (Bool.and_eq_true_iff.mp (passed g)).2),sh.heap,h.tid]
    apply Runs.same
    intro _
    exact changed (sh.memory _) (h.local.set fr.head _)
  case mmioStore =>
    obtain ⟨_,g,_⟩ := option_bind_some run
    obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp (passed g)
    rw [h.word (ok.isV (Bool.and_eq_true_iff.mp g).2),h.word (ok.tail.isV b),sh.heap,h.tid]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact changed (sh.memory _) h.local
  case cpuRelax => exact changed sh h.local
  case fence =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,get,_⟩ := option_bind_some run
    have file := ok.all get (fun i a eq => by
      obtain ⟨_,g,_⟩ := option_bind_some eq
      exact ⟨_,g⟩)
    rw [List.isEmpty_map,h.regs.list file]
    apply Runs.same
    intro _
    obtain ⟨next,mid⟩ := barrier sh h ‹FenceKind›
    apply Runs.same
    intro xs
    apply Runs.thenRun (P := Local m k t u) (fun _ run => mid.bind fr run)
    intro v w post
    exact changed next post
  case atomicWaitEq =>
    obtain ⟨_,atom,_⟩ := option_bind_some run
    rw [h.ptr (ok.atom atom).file,sh.heap]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact changed sh h.local
  case atomicLoad =>
    obtain ⟨_,atom,_⟩ := option_bind_some run
    have pt := ok.atom atom
    rw [sh.heap,h.pick pt.file]
    apply Runs.same
    intro msg
    rw [pt.read]
    apply Runs.same
    intro vals
    apply Runs.thenRun (observe sh h pt.file fr _ _ _)
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨post,done⟩
    exact changed post done
  case atomicStore =>
    obtain ⟨_,atom,run⟩ := option_bind_some run
    obtain ⟨_,g,_⟩ := option_bind_some run
    have pt := ok.atom atom
    have file := ok.right.atomIn (Bool.and_eq_true_iff.mp (passed g)).2
    rw [h.regs.list file,sh.heap]
    apply Runs.same
    intro vals
    rw [pt.bytes]
    apply Runs.same
    intro bs
    apply Runs.thenRun (publish sh h pt.file _ _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
    exact changed post done
  case atomicCas =>
    obtain ⟨_,atom,run⟩ := option_bind_some run
    obtain ⟨_,g,_⟩ := option_bind_some run
    obtain ⟨g,b⟩ := Bool.and_eq_true_iff.mp (passed g)
    exact cas sh h (ok.left.atom atom) (ok.left.right.atomIn (Bool.and_eq_true_iff.mp g).2)
      (ok.right.atomIn b) fr _ _ _ _ _
  case atomicRmw op width ord scope r one val dst cap sync =>
    obtain ⟨_,atom,run⟩ := option_bind_some run
    obtain ⟨_,g,_⟩ := option_bind_some run
    have file := (ok.atom atom).file
    rw [sh.heap,h.pick file,h.word (ok.tail.tail.isV (Bool.and_eq_true_iff.mp (passed g)).2)]
    apply Runs.same
    intro msg
    apply Runs.same
    intro _
    apply Runs.same
    intro old
    apply Runs.same
    intro val
    have eq : (dst.map m.ρ.vMap).toList = dst.toList.map m.ρ.vMap := by cases dst <;> rfl
    rw [eq,List.map_map]
    apply Runs.thenRun (observe sh h file fr _ _ _)
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
    apply Runs.thenRun (publish next mid.toPair file _ _)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
    exact changed post (mid.trans done)

theorem At.afterTake {cap v ty} (ok : At m x (r::rs)) (take : x.take cap = some (v,y))
    (get : y.isV r ty = true) : Kept m r := by
  apply ok.get (v := ty)
  rw [Ctx.val,← Ctx.take_preserves_vs take]
  exact of_decide_eq_true get

theorem singleMove (sh : Shadow ww types types' s s') (h : Pair m k t u) (file : Kept m r)
    (fr : k.get i = none) (ev ev') (obs : observeAction ev = observeAction ev' := by rfl) :
    Changes ww types types' m k t u (do return (s,← t.moves [i] [r],ev))
      (do return (s',← u.moves [m.ρ.vMap i] [m.ρ.vMap r],ev')) := by
  have fresh : Fresh k [i] := by
    intro j mem
    cases mem with
    | head => exact fr
    | tail _ mem => cases mem
  apply Runs.thenRun (P := Local m k t u) (fun _ run => h.local.moves fresh file.one run)
  intro v w mid
  exact changed sh mid obs

theorem phaseType {promote one target} (ok : At m x [r,one]) (post : Caps m y)
    (run : Verify.phase env x promote r one i target j = some y) :
    Kept m r ∧ ∃ ty c l b, m.src.capTy (if promote then j else i) = some (.atomic ty c l b .one) ∧
      m.dst.capTy (m.ρ.cMap (if promote then j else i)) = some (.atomic ty c l b .one) := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  refine ⟨ok.get get,?_⟩
  split at run <;> try contradiction
  dsimp only at run
  split at run <;> try contradiction
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,run⟩ := option_bind_some run
    have take := Ctx.useC_iff.mp use
    have cap := (Ctx.take_inv take).1
    cases promote
    · exact ⟨_,_,_,_,(ok.caps _ _ cap).1,(ok.caps _ _ cap).2⟩
    · have bound := Ctx.cap_bounds cap
      have out := Ctx.bindC_cap_same run (by
        rw [Ctx.take_size take,(Ctx.take_inv take).2.2.2.1]
        exact Nat.le_trans bound.1 (Nat.le_of_lt bound.2))
      exact ⟨_,_,_,_,(post _ _ out).1,(post _ _ out).2⟩

theorem Runs.someBind {α β : Type} {R : β → β → Prop} {a : α} {f g : α → Option β}
    (h : Runs R (f a) (g a)) : Runs R (some a >>= f) (some a >>= g) := h

theorem ghost (sh : Shadow ww types types' s s') (h : Pair m k t u) {op}
    (ok : At m x (Ports.ghost op).reads) (fr : Fresh k (Ports.ghost op).vals)
    (post : Caps m y) (run : Verify.ghost env x op = some y) :
    Changes ww types types' m k t u (Conc.ghost ww m.src s t op)
      (Conc.ghost ww m.dst s' u (m.ρ.ghost op)) := by
  cases op <;> try exact changed sh h.local
  all_goals dsimp only [Ports.ghost] at ok fr
  case castPosVal =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨_,get,_⟩ := option_bind_some run
    exact singleMove sh h (ok.tail.get get) fr.head .ghost .ghost
  case alignWeaken | alignStep => exact changed sh (h.local.set fr.head _)
  case castMem =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    exact singleMove sh h (ok.get get) fr.head .ghost .ghost
  case uncastMem d r caps =>
    cases caps
    · obtain ⟨_,get,_⟩ := option_bind_some run
      exact singleMove sh h (ok.get get) fr.head .ghost .ghost
    · rename_i pair
      cases pair
      obtain ⟨_,get,_⟩ := option_bind_some run
      exact singleMove sh h (ok.get get) fr.head .ghost .ghost
  case deposit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,take,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have file := ok.afterTake take (passed gd)
    dsimp only [Renaming.ghost,Conc.ghost]
    rw [h.ptr file]
    apply Runs.same
    intro _
    exact singleMove sh h file fr.head .ghost .ghost
  case promoteAtomic =>
    obtain ⟨file,_,_,_,_,src,dst⟩ := phaseType ok post (promote := true) run
    dsimp only [Renaming.ghost,Conc.ghost]
    rw [ite_eq_left rfl] at src dst
    rw [src,dst,h.ptr file,sh.heap,h.addr file,h.view,h.tid]
    apply Runs.someBind
    apply Runs.same
    rintro ⟨_,_⟩
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    split
    · apply Runs.same
      rintro ⟨_,_,_⟩
      exact changed (sh.memory _) (h.local.wrote _)
    exact Runs.fail
  case demoteAtomic =>
    obtain ⟨file,_,_,_,_,src,dst⟩ := phaseType ok post (promote := false) run
    dsimp only [Renaming.ghost,Conc.ghost]
    rw [ite_eq_right Bool.false_ne_true] at src dst
    rw [src,dst,h.ptr file,sh.heap]
    apply Runs.someBind
    apply Runs.same
    rintro ⟨_,_⟩
    apply Runs.same
    intro _
    exact changed (sh.memory _) h.local

theorem Local.attachIdx (h : Local m k t u v w) (fr : Fresh k ds) (f : Nat → View) (i) :
    Local m k t u ((ds.zipIdx i).foldl (fun x (d,j) => Conc.attach x d (f j)) v)
      (((ds.map m.ρ.vMap).zipIdx i).foldl (fun x (d,j) => Conc.attach x d (f j)) w) := by
  induction ds generalizing v w i with
  | nil => exact h
  | cons d ds ih => exact ih (h.attach fr.head (f i)) fr.tail (i+1)

theorem load (sh : Shadow ww types types' s s') (h : Pair m k t u)
    (pt : Pointer m r) (fr : Fresh k ds) :
    Changes ww types types' m k t u (Conc.load ww m.src s t r ds)
      (Conc.load ww m.dst s' u (m.ρ.vMap r) (ds.map m.ρ.vMap)) := by
  obtain ⟨_,_,_,_,src,dst⟩ := pt.typed
  unfold Conc.load
  rw [src,dst,h.ptr pt.file,sh.heap,h.eff pt.file,h.deps.read pt.file]
  apply Runs.someBind
  apply Runs.same
  rintro ⟨l,o⟩
  apply Runs.same
  intro n
  apply Runs.same
  intro bs
  apply Runs.same
  intro vs
  apply Runs.thenRun (P := Local m k t u) (fun _ run => h.local.bind fr run)
  intro x y mid
  exact changed sh (mid.attachIdx fr (fun i =>
    let off := slotByteOff ww o i
    let init := (s'.heap.sliceInit.find? (l,off)).getD .empty
    let origin := ((s'.heap.fieldOrigins.lookupSlot ww l o i).map SlotOrigin.originView).getD .empty
    ((u.deps.get (m.ρ.vMap r)).join init).join origin) 0)

theorem store (sh : Shadow ww types types' s s') (h : Pair m k t u)
    (file : Kept m r) (delta bs) :
    Changes ww types types' m k t u (Conc.store s t r delta bs)
      (Conc.store s' u (m.ρ.vMap r) delta bs) := by
  unfold Conc.store
  rw [h.ptr file,h.tid,sh.heap]
  apply Runs.same
  rintro ⟨_,_⟩
  apply Runs.same
  rintro ⟨_,_⟩
  exact changed (sh.memory _) (h.local.wrote _)

theorem Local.stack (h : Local m k t u v w) (xs used) :
    Local m k t u {v with hwStack := xs, stackUsed := used}
      {w with hwStack := xs, stackUsed := used} :=
  ⟨⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,h.rel,h.stores,rfl,rfl⟩,h.left,h.right⟩

theorem free (sh : Shadow ww types types' s s') (h : Pair m k t u)
    (file : Kept m r) (stack) :
    Changes ww types types' m k t u (Conc.free s t r stack)
      (Conc.free s' u (m.ρ.vMap r) stack) := by
  unfold Conc.free
  rw [h.ptr file,sh.heap,h.hw,h.used]
  apply Runs.same
  rintro ⟨l,_|o⟩
  · apply Runs.same
    intro b
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    split
    · exact changed (sh.memory _) h.local
    split
    · apply Runs.same
      intro _
      exact changed (sh.memory _) (h.local.stack _ _)
    exact Runs.fail
  exact Runs.fail

theorem allocate (sh : Shadow ww types types' s s') (h : Pair m k t u)
    (fr : Fresh k [i,j,r]) (addr n a stack) :
    Option.Rel (Change ww types types' m k t u) (Conc.allocate ww s t addr n a i j r stack)
      (Conc.allocate ww s' u addr n a (m.ρ.vMap i) (m.ρ.vMap j) (m.ρ.vMap r) stack) := by
  unfold Conc.allocate
  rw [sh.heap,sh.addr]
  cases s'.heap.allocBlock ww addr n a stack with
  | none => exact .none
  | some z =>
    obtain ⟨l,g⟩ := z
    have mid := ((h.local.number fr.head n).set fr.tail.head (.ptr l 0)).set fr.tail.tail.head .zeroSlot
    refine .some ⟨rfl,⟨rfl,sh.status,sh.tid,rfl,sh.caps,sh.threads⟩,?_⟩
    cases stack
    · exact mid
    dsimp only [ite_true]
    rw [mid.hw,mid.used]
    exact mid.stack _ _

theorem Runs.ofRel {α : Type} {R : α → α → Prop} {x y : Option α} (h : Option.Rel R x y) :
    Runs R x y := by
  cases h with
  | none => exact Runs.fail
  | some rel => exact Runs.pure rel

theorem At.access {one cap pool feat out wr dep owner} (ok : At m x (r::rs))
    (run : Verify.access env x r one cap pool feat out wr = some (ty,dep,owner,y)) :
    Pointer m r ∧ y.vs = x.vs := by
  obtain ⟨⟨_,_,_,_⟩,ad,run⟩ := option_bind_some run
  refine ⟨ok.address ad,?_⟩
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  · obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    cases run
    exact (Ctx.bindC_inv bind).2.2.1.trans (Ctx.take_preserves_vs (Ctx.useC_iff.mp use))
  · obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; rfl
  split at run
  · obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; rfl
  split at run <;> obtain ⟨_,_,run⟩ := option_bind_some run <;> cases run <;> rfl

theorem Local.unpack {zs} (h : Local m k t u v w) (file : InFile m rs) (fr : Fresh k (ds ++ zs)) :
    Runs (Local m k t u) (v.unpack rs ds zs)
      (w.unpack (rs.map m.ρ.vMap) (ds.map m.ρ.vMap) (zs.map m.ρ.vMap)) := by
  have sub : InFile m (rs.take ds.length) :=
    fun i mem => file i (List.mem_of_mem_take mem)
  unfold ThreadState.unpack
  rw [List.length_map,← List.map_take]
  apply Runs.thenRun (P := Local m k t u) (fun _ run => h.moves fr.left sub run)
  intro x y mid
  exact Runs.pure (mid.foldSet fr.right _)

theorem Local.field (h : Local m k t u v w) (fr : Fresh k [i,j]) (file : Kept m r) (l o f) :
    Local m k t u (v.field l o r i j f)
      (w.field l o (m.ρ.vMap r) (m.ρ.vMap i) (m.ρ.vMap j) f) :=
  (h.derive fr.head file.one _).set fr.tail.head _

theorem Local.tag {tag : Option Nat} (h : Local m k t u v w) (fr : Fresh k tag.toList) (i) :
    Local m k t u (tag.elim v (fun d => v.number d i))
      ((tag.map m.ρ.vMap).elim w (fun d => w.number d i)) := by
  cases tag with
  | none => exact h
  | some => exact h.number fr.head _

theorem memory (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s') (h : Pair m k t u)
    {op} (ok : At m x (Ports.memory op).reads) (fr : Fresh k (Ports.memory op).vals)
    (run : Verify.memory env x op = some y) (limit c) :
    Changes p.wordWidth types types' m k t u (Conc.memory p m.src limit c s t op)
      (Conc.memory (localOptProg p) m.dst limit c s' u (m.ρ.memory op)) := by
  rw [Program.optMap p mod.ok]
  cases op <;> dsimp only [Ports.memory] at ok fr
  all_goals unfold Conc.memory; dsimp only [Renaming.memory]
  case load | take =>
    obtain ⟨⟨_,_,_,_⟩,acc,_⟩ := option_bind_some run
    exact load sh h (ok.access acc).1 fr
  case store | put =>
    obtain ⟨⟨_,_,_,_⟩,acc,run⟩ := option_bind_some run
    obtain ⟨pt,eq⟩ := ok.access acc
    have file := ok.right.input run eq
    obtain ⟨_,_,_,_,src,dst⟩ := pt.typed
    rw [src,dst,sh.heap,h.regs.list file]
    apply Runs.someBind
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact store sh h pt.file _ _
  case putTag =>
    obtain ⟨_,ad,_⟩ := option_bind_some run
    apply Runs.same
    intro _
    split
    · exact changed sh h.local
    exact store sh h (ok.address ad).file _ _
  case mkPack pid ps arm pv w tag slots tok args zs cs =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨_,g,_⟩ := option_bind_some run
    have file := ok.left.args (Bool.and_eq_true_iff.mp (passed g)).1
    have low : Fresh k (slots.take args.length) := fun i hit => fr.right i (List.mem_of_mem_take hit)
    have high : Fresh k (slots.drop args.length) := fun i hit => fr.right i (List.mem_of_mem_drop hit)
    rw [List.length_map,List.length_map,← List.map_take,← List.map_drop]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.thenRun (P := Local m k t u) (fun _ run => h.local.moves low file run)
    intro x y mid
    exact changed sh ((mid.foldSet high _).tag fr.left _)
  case openPack =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,pack,_⟩ := option_bind_some run
    apply Runs.thenRun (h.local.unpack (At.pack ok pack rfl) fr)
    intro x y mid
    exact changed sh mid
  case splitCut | splitIdxPos =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    rw [h.nat (ok.isV (passed gd)),h.nat (ok.tail.get get)]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    first
    | exact changed sh ((h.local.number fr.head _).number fr.tail.head _)
    | exact changed sh (((h.local.number fr.head _).set fr.tail.head _).number fr.tail.tail.head _)
  case lenJoin =>
    obtain ⟨_,a,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,b,_⟩ := option_bind_some run
    rw [h.nat (ok.get a),h.nat (ok.tail.get b)]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact changed sh (h.local.number fr.head _)
  case lenBytes =>
    obtain ⟨_,a,_⟩ := option_bind_some run
    rw [h.nat (ok.get a)]
    apply Runs.same
    intro _
    exact changed sh (h.local.number fr.head _)
  case oneLen | zeroLen => exact changed sh (h.local.number fr.head _)
  case ptrSplit lo hi stride r n b =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,part,_⟩ := option_bind_some run
    obtain ⟨_,len,_⟩ := option_bind_some part
    have ptr := ok.get get
    have size := ok.tail.get len
    rw [h.ptr ptr,h.nat size]
    apply Runs.same
    intro _
    have low : Fresh k [_] := fun _ hit => fr _ (by cases hit with
      | head => exact .head _
      | tail _ mem => cases mem)
    apply Runs.thenRun (P := Local m k t u) (fun _ run => h.local.moves low ptr.one run)
    intro x y mid
    have file : InFile m [r,n] := by
      intro i hit
      cases hit with
      | head => exact ptr
      | tail _ hit => exact size.one _ hit
    apply Runs.same
    intro _
    exact changed sh (mid.derive fr.tail.head file _)
  case ptrJoin =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    exact singleMove sh h (ok.get get) fr.head .pure .pure
  case mkClosure =>
    obtain ⟨_,ad,_⟩ := option_bind_some run
    exact singleMove sh h (ok.address ad).file fr.head .pure .pure
  case ptrField =>
    obtain ⟨_,proj,_⟩ := option_bind_some run
    obtain ⟨_,ad,_⟩ := option_bind_some proj
    have file := (ok.address ad).file
    rw [h.ptr file]
    apply Runs.same
    rintro ⟨_,_⟩
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact changed sh (h.local.field fr file _ _ _)
  case pushStack =>
    rw [sh.addr,h.used]
    split
    · exact changed ⟨sh.heap,rfl,sh.tid,sh.addr,sh.caps,sh.threads⟩ h.local
    exact Runs.ofRel (allocate sh h fr _ _ _ _)
  case popStack | freeCell =>
    obtain ⟨_,take,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    exact free sh h (ok.afterTake take (Bool.and_eq_true_iff.mp (passed gd)).1) _
  case staticPtr =>
    rw [sh.heap]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact changed sh ((h.local.set fr.head _).number fr.tail.head _)
  case mkFnPtr =>
    rw [sh.heap]
    apply Runs.same
    intro _
    exact changed sh (h.local.number fr.head _)

theorem emptyGet {α : Type} (i) : (Verify.Table.nil : Verify.Table α).get i = none := by
  unfold Verify.Table.get
  generalize (i+1).log2 = n
  cases n <;> rfl

theorem emptyFresh (ds) : Fresh .nil ds := fun _ _ => emptyGet _

/-- Calls and spawns switch renamings. The callee fixes its parameter
numbers, while the actual arguments use the caller's renaming. -/
theorem Deps.jump (h : Deps m k dep dep') (file : InFile m rs)
    (fixed : ds.map n.ρ.vMap = ds) :
    Deps n .nil (dep.jump ds rs) (dep'.jump ds (rs.map m.ρ.vMap)) := by
  rw [SoundnessControl.Entry.jump,SoundnessControl.Entry.jump]
  have start : Deps n .nil (SoundnessControl.Entry.startDeps dep)
      (SoundnessControl.Entry.startDeps dep') :=
    ⟨fun _ => rfl,fun _ _ _ _ => rfl⟩
  have res := start.returns h (emptyFresh ds) file
  rw [fixed] at res
  exact res

structure Started (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (t u : ThreadState) : Prop where
  pair : Pair m .nil t u
  linked : Linked ww types types' m .nil .nil t u
  code : Code ww m .nil .nil t.expr u.expr

theorem Started.related (h : Started ww types types' m t u) : Related ww types types' t u :=
  link h.code h.pair h.linked rfl rfl

theorem start {f} (entry : Entry ww types types' f m) (id vs) :
    Runs (Started ww types types' m) (Conc.startThread id f vs)
      (Conc.startThread id (Program.opt ww f) vs) := by
  let a : ThreadState := { tid := id, funcId := f.id, expr := f.body }
  let b : ThreadState := { tid := id, funcId := f.id, expr := (Program.opt ww f).body }
  have h : Pair m .nil a b := by
    refine ⟨⟨fun _ => rfl,?_⟩,⟨fun _ => rfl,fun _ _ _ _ => rfl⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    all_goals intro i w v get; rw [emptyGet] at get; cases get
  have l : Linked ww types types' m .nil .nil a b := ⟨entry.src,entry.dst,.nil,.nil,rfl,rfl⟩
  unfold Conc.startThread
  rw [entry.params,Program.optId]
  intro v run
  obtain ⟨w,out,mid⟩ := h.local.bind (emptyFresh (f.paramVals.map Prod.fst)) run
  rw [entry.fixed] at out
  have left := mid.left
  have right := mid.right
  simp only [Meta,Prod.mk.injEq] at left right
  refine ⟨w,out,mid.toPair,l.local mid,?_⟩
  rw [left.2.2.2.1,right.2.2.2.1]
  exact entry.code

theorem spawn (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (h : Pair m k t u) (file : InFile m rs) (fr : k.get i = none) (fn) :
    Changes p.wordWidth types types' m k t u (Conc.spawn p s t fn rs i)
      (Conc.spawn (localOptProg p) s' u fn (rs.map m.ρ.vMap) (m.ρ.vMap i)) := by
  unfold Conc.spawn
  cases get : p.lookupFunc? fn with
  | none => exact Runs.fail
  | some f =>
    obtain ⟨lookup,n,entry⟩ := mod.entries _ _ get
    rw [lookup,h.regs.list file,sh.tid]
    apply Runs.thenRun (P := fun a b => a = f ∧ b = Program.opt p.wordWidth f) (Runs.pure ⟨rfl,rfl⟩)
    rintro _ _ ⟨rfl,rfl⟩
    apply Runs.same
    intro vals
    apply Runs.thenRun (start entry _ _)
    intro a b child
    dsimp only
    refine changed ?_ (h.local.number fr _)
    refine ⟨sh.heap,sh.status,rfl,sh.addr,sh.caps,?_⟩
    apply (sh.put s'.nextTid _).threads
    have cp := child.pair
    have cl := child.linked
    exact link child.code
      ⟨cp.regs,⟨fun _ => rfl,fun _ _ _ _ => rfl⟩,cp.known,cp.tid,h.view,h.view,cp.rel,rfl,cp.hw,cp.used⟩
      ⟨cl.src,cl.dst,cl.ctrl,cl.stack,cl.done,cl.joined⟩ rfl rfl

def SelfRel (m : Profile) (a b : FuncId × Option Nat) :=
  a.1 = b.1 ∧ b.2 = a.2.map m.ρ.vMap ∧ InFile m a.2.toList

def resolve (ww : WordWidth) (g : ViewHeap) (t : ThreadState) : CallTarget → Option (FuncId × Option Nat)
  | .direct k => some (k,none)
  | .indirect r => do pure (← Conc.codeId g.raw (← t.word r),none)
  | .closure r => do
    let (l,o) ← t.ptr r
    let w ← decodeWidth ww.intWidth (← g.readBytesAtView (t.effView r) l o ww.byteWidth)
    pure (← Conc.codeId g.raw w,some r)
  | .extern _ => none

theorem resolvePair (h : Pair m k t u) {target} (read : InFile m (targetReads target)) (g) :
    Runs (SelfRel m) (resolve ww g t target) (resolve ww g u (m.ρ.target target)) := by
  cases target <;> dsimp only [Renaming.target,resolve]
  case direct => exact Runs.pure ⟨rfl,rfl,fun _ n => nomatch n⟩
  case extern => exact Runs.fail
  case indirect =>
    rw [h.word read.head]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact Runs.pure ⟨rfl,rfl,fun _ n => nomatch n⟩
  case closure =>
    rw [h.ptr read.head,h.eff read.head]
    apply Runs.same
    rintro ⟨_,_⟩
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    exact Runs.pure ⟨rfl,rfl,read⟩

def arguments (t : ThreadState) (ps rs : List Nat) (args : List RawVal) :
    Option Nat → Option (List RawVal × RegDep t.acqView)
  | none => some (args,t.deps.jump ps rs)
  | some r => do
    let d::_::ds := ps | none
    pure ((← t.regs.find? r) :: .zeroSlot :: args,t.deps.jump (d::ds) (r::rs))

theorem argumentPair (h : Pair m k t u) (file : InFile m rs) {self : Option Nat}
    (read : InFile m self.toList) (fixed : ds.map n.ρ.vMap = ds) (args)
    {vs dep} (run : arguments t ds rs args self = some (vs,dep)) :
    ∃ dep', arguments u ds (rs.map m.ρ.vMap) args (self.map m.ρ.vMap) = some (vs,dep') ∧
      Deps n .nil dep dep' := by
  cases self with
  | none => cases run; exact ⟨_,rfl,h.deps.jump file fixed⟩
  | some r =>
    cases ds with
    | nil => cases run
    | cons d ds =>
      cases ds with
      | nil => cases run
      | cons j ds =>
        obtain ⟨_,get,run⟩ := option_bind_some run
        cases run
        have sub : InFile m (r::rs) := by
          intro i hit
          cases hit with
          | head => exact read.head
          | tail _ mem => exact file i mem
        have fixed' : (d::ds).map n.ρ.vMap = d::ds :=
          by
            rw [List.map_cons,(show n.ρ.vMap d = d from (List.cons.inj fixed).1),
              (show ds.map n.ρ.vMap = ds from (List.cons.inj (List.cons.inj fixed).2).2)]
        refine ⟨_,?_,h.deps.jump sub fixed'⟩
        apply Edges.via ((h.regs.read read.head).symm.trans get)
        rfl

def Entered (ww : WordWidth) (types types' : ProgTypes) (t u v w : ThreadState) :=
  v.callStack = t.callStack ∧ w.callStack = u.callStack ∧ ∃ n, Started ww types types' n v w

theorem someBind {α β : Type} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

/-- Factor target resolution and closure argument setup out of the machine's
nested matches so the two renamings can be applied independently. -/
theorem enterForm (p g t target rs) : Conc.enter p g t target rs = (do
    let (fn,self) ← resolve p.wordWidth g t target
    let f ← p.lookupFunc? fn
    let args ← rs.mapM t.regs.find?
    let (vs,deps) ← arguments t (f.paramVals.map Prod.fst) rs args self
    let a ← Conc.startThread t.tid f vs
    return {a with
      frameId := t.nextFrameId, nextFrameId := t.nextFrameId+1,
      callStack := t.callStack, stackUsed := t.stackUsed, curView := t.curView,
      acqView := t.acqView, deps, relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}) := by
  unfold Conc.enter
  cases target <;> dsimp only [resolve]
  case extern => rfl
  case direct => rfl
  case indirect r =>
    cases t.word r with
    | none => rfl
    | some a => dsimp only [someBind]; cases Conc.codeId g.raw a <;> rfl
  case closure r =>
    cases t.ptr r with
    | none => rfl
    | some z =>
      obtain ⟨l,o⟩ := z
      dsimp only [someBind]
      cases g.readBytesAtView (t.effView r) l o p.wordWidth.byteWidth with
      | none => rfl
      | some bs =>
        dsimp only [someBind]
        cases decodeWidth p.wordWidth.intWidth bs with
        | none => rfl
        | some a =>
          dsimp only [someBind]
          cases Conc.codeId g.raw a with
          | none => rfl
          | some fn =>
            dsimp only [someBind,show ∀ {α β : Type} (x : α) (f : α → Option β), (pure x >>= f) = f x from fun _ _ => rfl]
            apply Program.bindEq (a := p.lookupFunc? fn) rfl
            intro f
            apply Program.bindEq rfl
            intro args
            dsimp only [arguments]
            cases f.paramVals.map Prod.fst <;> try rfl
            rename_i ds
            cases ds <;> try rfl
            cases t.regs.find? r <;> rfl

theorem enter (mod : Module p types types') (h : Pair m k t u) {target}
    (stack : Stack p.wordWidth types types' t.callStack u.callStack)
    (read : InFile m (targetReads target)) (file : InFile m rs) (g) :
    Runs (Entered p.wordWidth types types' t u) (Conc.enter p g t target rs)
      (Conc.enter (localOptProg p) g u (m.ρ.target target) (rs.map m.ρ.vMap)) := by
  rw [enterForm,enterForm]
  apply Runs.thenRun (resolvePair h read g)
  rintro ⟨fn,self⟩ ⟨fn',self'⟩ ⟨eq,eq',read⟩
  dsimp only at eq eq' read ⊢
  subst fn' self'
  intro v run
  obtain ⟨f,get,run⟩ := option_bind_some run
  obtain ⟨args,vals,run⟩ := option_bind_some run
  obtain ⟨⟨vs,dep⟩,arg,run⟩ := option_bind_some run
  obtain ⟨a,init,run⟩ := option_bind_some run
  cases run
  obtain ⟨lookup,n,entry⟩ := mod.entries _ _ get
  obtain ⟨dep',arg',deps⟩ := argumentPair h file read entry.fixed args arg
  obtain ⟨b,init',child⟩ := start entry _ _ _ init
  refine ⟨{b with
    frameId := u.nextFrameId, nextFrameId := u.nextFrameId+1,
    callStack := u.callStack, stackUsed := u.stackUsed, curView := u.curView,
    acqView := u.acqView, deps := dep', relView := u.relView, storeView := u.storeView, storeBound := u.storeBound},?_,rfl,rfl,n,?_⟩
  · apply Edges.via lookup
    apply Edges.via ((h.regs.list file).symm.trans vals)
    rw [entry.params]
    apply Edges.via arg'
    rw [← h.tid]
    apply Edges.via init'
    rfl
  have cp := child.pair
  have cl := child.linked
  exact ⟨⟨cp.regs,deps,cp.known,cp.tid,h.view,h.acq,h.rel,h.stores,cp.hw,h.used⟩,
    ⟨cl.src,cl.dst,cl.ctrl,stack,cl.done,cl.joined⟩,child.code⟩

def ArmRel (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (k : Constants) (t u : ThreadState)
    (a b : Nat × Conc.Change) := a.1 = b.1 ∧ Change ww types types' m k t u a.2 b.2

abbrev ArmsRel (ww : WordWidth) (types types' : ProgTypes) (m : Profile) (k : Constants) (t u : ThreadState) :=
  Runs (ArmRel ww types types' m k t u)

theorem arm {ev ev'} (sh : Shadow ww types types' s s') (h : Local m k t u v w) (i) (obs : observeAction ev = observeAction ev' := by rfl) :
    ArmsRel ww types types' m k t u (some (i,s,v,ev)) (some (i,s',w,ev')) :=
  Runs.pure ⟨rfl,obs,sh,h⟩

theorem indexed {α : Type} {xs : List α} (f : α → α) (i : Nat) :
    Runs (fun a b => b = f a ∧ a ∈ xs) (listGet xs i) (listGet (xs.map f) i) := by
  induction xs generalizing i with
  | nil => exact Runs.fail
  | cons a xs ih =>
    cases i with
    | zero => exact Runs.pure ⟨rfl,.head _⟩
    | succ i =>
      intro v hit
      obtain ⟨_,get,eq,mem⟩ := ih i v hit
      exact ⟨_,get,eq,.tail _ mem⟩

theorem Fresh.flat {α : Type} {f : α → List Nat} {xs : List α} {x}
    (h : Fresh k (xs.flatMap f)) (mem : x ∈ xs) : Fresh k (f x) := by
  induction mem with
  | head => rw [List.flatMap_cons] at h; exact h.left
  | tail _ _ ih => rw [List.flatMap_cons] at h; exact ih h.right

theorem packArm {tag : Option Nat} (h : Pair m k t u) (file : InFile m (tag.toList ++ rs))
    (disc) : Conc.packArm t tag rs disc = Conc.packArm u (tag.map m.ρ.vMap) (rs.map m.ρ.vMap) disc := by
  have idx (i : Nat) {r} (get : listGet rs i = some r) :
      listGet (rs.map m.ρ.vMap) i = some (m.ρ.vMap r) ∧ Kept m r := by
    obtain ⟨_,out,rfl,mem⟩ := indexed m.ρ.vMap i r get
    exact ⟨out,file.right _ mem⟩
  have miss (i : Nat) (get : listGet rs i = none) : listGet (rs.map m.ρ.vMap) i = none := by
    clear idx file
    induction rs generalizing i with
    | nil => rfl
    | cons r rs ih => cases i with
      | zero => cases get
      | succ i => exact ih i get
  cases disc with
  | unit => rfl
  | tag =>
    cases tag with
    | none => rfl
    | some => exact h.nat file.left.head
  | nicheZero i | nicheNull i =>
    dsimp only [Conc.packArm]
    cases get : listGet rs i with
    | none => rw [miss i get]; rfl
    | some r =>
      obtain ⟨out,kept⟩ := idx i get
      rw [out,someBind,someBind]
      first | rw [h.nat kept] | rw [h.regs.read kept]

theorem Local.fields {pairs : List (Nat × Nat)} (h : Local m k t u v w)
    (fr : Fresh k (pairs.flatMap fun (i,j) => [i,j])) (file : Kept m r)
    (l o) (fs : List FieldLayout) :
    Local m k t u ((pairs.zip fs).foldl (fun x ((d,i),f) => x.field l o r d i f) v)
      (((pairs.map fun (i,j) => (m.ρ.vMap i,m.ρ.vMap j)).zip fs).foldl
        (fun x ((d,i),f) => x.field l o (m.ρ.vMap r) d i f) w) := by
  induction pairs generalizing v w fs with
  | nil => exact h
  | cons z zs ih =>
    obtain ⟨d,i⟩ := z
    cases fs with
    | nil => exact h
    | cons f fs =>
      rw [List.flatMap_cons] at fr
      exact ih (h.field fr.left file _ _ _) fr.right fs

theorem matchArm (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s') (h : Pair m k t u)
    {specs} (pt : Pointer m r) (fr : Fresh k (Ports.matchPorts r i specs).vals) (tid) :
    ArmsRel p.wordWidth types types' m k t u (Conc.matchArm p m.src s t tid r specs)
      (Conc.matchArm (localOptProg p) m.dst s' u tid (m.ρ.vMap r) (m.ρ.matchArms specs)) := by
  obtain ⟨ty,o,a,b,src,dst⟩ := pt.typed
  unfold Conc.matchArm
  rw [src,dst,Program.optMap p mod.ok,sh.heap,h.ptr pt.file,h.eff pt.file]
  apply Runs.someBind
  cases ty <;> try exact Runs.fail
  apply Runs.same
  intro _
  apply Runs.same
  intro cl
  apply Runs.same
  rintro ⟨l,off⟩
  apply Runs.same
  intro bs
  apply Runs.same
  intro j
  apply Runs.same
  intro field
  cases specs <;> cases o <;> try exact Runs.fail
  · apply Runs.thenRun (indexed _ _)
    intro x y _
    exact arm sh h.local _
  apply Runs.thenRun (indexed _ _)
  rintro pairs _ ⟨rfl,mem⟩
  rw [List.length_map]
  apply Runs.same
  intro _
  dsimp only [Ports.matchPorts] at fr
  exact arm sh (h.local.fields (fr.flat mem) pt.file _ _ _) _

theorem Local.move (h : Local m k t u v w) (fr : k.get i = none) (file : Kept m r) :
    Runs (Local m k t u) (v.moves [i] [r]) (w.moves [m.ρ.vMap i] [m.ρ.vMap r]) := by
  have fresh : Fresh k [i] := by
    intro j hit
    cases hit with
    | head => exact fr
    | tail _ mem => cases mem
  exact fun _ run => h.moves fresh file.one run

theorem binary (sh : Shadow ww types types' s s') (h : Pair m k t u) (mid : Local m k t u v w)
    (b : Bool) : ArmsRel ww types types' m k t u
      (some (if b then (0,s,v,.branch 0) else (1,s,t,.branch 1)))
      (some (if b then (0,s',w,.branch 0) else (1,s',u,.branch 1))) := by
  split
  · exact arm sh mid _
  exact arm sh h.local _

theorem branches (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (h : Pair m k t u) {cond count ls}
    (ok : At m x (Ports.narrow cond).reads) (fr : Fresh k (Ports.narrow cond).vals)
    (run : Verify.narrow env x count cond = some (y,ls)) (c) :
    ArmsRel p.wordWidth types types' m k t u (Conc.narrow p m.src c s t cond)
      (Conc.narrow (localOptProg p) m.dst c s' u (m.ρ.narrow cond)) := by
  cases cond <;> dsimp only [Ports.narrow] at ok fr
  all_goals unfold Conc.narrow; dsimp only [Renaming.narrow]
  case brHasFeat => rw [sh.caps]; exact arm sh h.local _
  case brSwitch =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    rw [h.nat (ok.get get)]
    apply Runs.same
    intro _
    exact arm sh h.local _
  case brNz =>
    obtain ⟨ty,get,run⟩ := option_bind_some run
    obtain ⟨file,src,dst⟩ := ok.values _ (.head _) ty get
    rw [src,dst,h.nat file]
    apply Runs.same
    intro _
    split at run <;> try contradiction
    · apply Runs.someBind
      apply Runs.thenRun (h.local.move fr.head file)
      intro a b mid
      exact binary sh h mid _
    apply Runs.someBind
    exact binary sh h (h.local.set fr.head _) _
  case brLt | brLe =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have file := ok.isV (passed gd)
    rw [h.nat file,h.nat (ok.tail.get get)]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.thenRun (h.local.move fr.head file)
    intro a b mid
    exact binary sh h mid _
  case brUnconsLen =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    rw [h.nat (ok.get get)]
    apply Runs.same
    intro _
    split
    · exact arm sh (h.local.set fr.head _) _
    exact arm sh ((h.local.set fr.tail.head _).number fr.tail.tail.head _) _
  case brTakeBytes =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    rw [h.nat (ok.get get)]
    apply Runs.same
    intro _
    exact binary sh h ((h.local.set fr.head _).number fr.tail.head _) _
  case brLtIdx =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (passed gd)
    rw [h.nat (ok.isV a),h.nat (ok.tail.isV b),h.nat (ok.tail.tail.get get)]
    apply Runs.same
    intro x
    apply Runs.same
    intro y
    apply Runs.same
    intro n
    have mid := ((h.local.number fr.head (min x y)).set fr.tail.head .zeroSlot).number
      fr.tail.tail.head (n-min x y-1)
    split
    · exact arm sh mid _
    exact arm sh (mid.number fr.tail.tail.tail.head _) _
  case brAdj =>
    obtain ⟨_,a,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,b,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    rw [h.ptr (ok.get a),h.ptr (ok.tail.tail.get b),
      h.nat (ok.tail.isV (Bool.and_eq_true_iff.mp (passed gd)).2)]
    apply Runs.same
    rintro ⟨_,_⟩
    apply Runs.same
    rintro ⟨_,_⟩
    apply Runs.same
    intro _
    exact binary sh h (h.local.set fr.head _) _
  case brAligned =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    rw [sh.heap,h.addr (ok.get get)]
    apply Runs.same
    intro _
    exact binary sh h (h.local.set fr.head _) _
  case brDivLen =>
    obtain ⟨_,get,_⟩ := option_bind_some run
    rw [h.nat (ok.get get)]
    apply Runs.same
    intro _
    exact binary sh h (h.local.number fr.head _) _
  case brPoolCastPod =>
    obtain ⟨_,get,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have a := (Bool.and_eq_true_iff.mp (passed gd)).1
    have b := (Bool.and_eq_true_iff.mp a).1
    have len := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).2
    have file := ok.get get
    rw [Program.optMap p mod.ok,sh.heap,h.nat (ok.tail.isV len),h.addr file]
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    apply Runs.same
    intro _
    split
    · apply Runs.thenRun (h.local.move fr.head file)
      intro a b mid
      exact binary sh h (mid.number fr.tail.head _) _
    apply Runs.same
    intro _
    apply Runs.thenRun (h.local.move fr.head file)
    intro a b mid
    exact binary sh h (mid.number fr.tail.head _) _
  case brAllocCell size ar minA _ _ _ len ptr al _ _ =>
    obtain ⟨_,gd,_⟩ := option_bind_some run
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (passed gd)
    rw [h.nat (ok.isV (Bool.and_eq_true_iff.mp a).2),h.nat (ok.tail.isV b),sh.addr]
    apply Runs.same
    intro align
    split
    · exact arm sh h.local _
    apply Runs.same
    intro n
    have rel := allocate sh h fr (c.allocAddr.getD (paddedStackBytes s'.nextAddr align)) n align false
    rw [show (localOptProg p).wordWidth = p.wordWidth by rw [Program.optMap p mod.ok]]
    generalize Conc.allocate p.wordWidth s t _ n align len ptr al false = old at rel ⊢
    generalize Conc.allocate p.wordWidth s' u _ n align _ _ _ false = new at rel ⊢
    cases rel with
    | none => exact arm sh h.local _
    | some hit => exact Runs.pure ⟨rfl,hit⟩
  case brMatch tid r one cap specs =>
    obtain ⟨_,ad,_⟩ := option_bind_some run
    have ptr : At m x [r,one] := by cases specs <;> exact ok
    exact matchArm mod sh h (ptr.address ad) fr _
  case brOpenPack =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,pack,_⟩ := option_bind_some run
    dsimp only [Ports.openPorts] at ok fr
    have file := ok.pack pack rfl
    rw [Program.optMap p mod.ok]
    apply Runs.same
    intro _
    rw [packArm h file]
    apply Runs.same
    intro _
    apply Runs.thenRun (indexed _ _)
    rintro spec _ ⟨rfl,mem⟩
    apply Runs.thenRun (h.local.unpack file.right (fr.flat mem))
    intro a b mid
    exact arm sh mid _
  case brSpawn =>
    obtain ⟨_,sp,_⟩ := option_bind_some run
    obtain ⟨_,_,sp⟩ := option_bind_some sp
    obtain ⟨_,_,sp⟩ := option_bind_some sp
    obtain ⟨_,_,sp⟩ := option_bind_some sp
    obtain ⟨_,gd,_⟩ := option_bind_some sp
    have file := ok.args (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1).1
    rw [sh.tid,show (localOptProg p).wordWidth = p.wordWidth by rw [Program.optMap p mod.ok]]
    split
    · exact arm sh h.local _
    apply Runs.thenRun (spawn mod sh h file fr.head _)
    intro a b mid
    exact Runs.pure ⟨rfl,mid⟩

def Post (ww : WordWidth) (types types' : ProgTypes) (a b : Conc.Change) :=
  observeAction a.2.2 = observeAction b.2.2 ∧ Shadow ww types types' a.1 b.1 ∧ Related ww types types' a.2.1 b.2.1

abbrev Matched (ww : WordWidth) (types types' : ProgTypes) := Runs (Post ww types types')

theorem matched {ev ev'} (sh : Shadow ww types types' s s') (pair : Related ww types types' t u) (obs : observeAction ev = observeAction ev' := by rfl) :
    Matched ww types types' (some (s,t,ev)) (some (s',u,ev')) := Runs.pure ⟨obs,sh,pair⟩

theorem SimState.stop {rel : Pairing} (sh : SimState ww types rel s s') (status) :
    SimState ww types rel {s with status} {s' with status} :=
  ⟨sh.heap,rfl,sh.tid,sh.addr,sh.caps,sh.threads⟩

theorem call (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s') (h : Pair m k t u)
    (l : Linked p.wordWidth types types' m js k t u) (rel : Related p.wordWidth types types' t u) {target e e'}
    (read : InFile m (targetReads target)) (file : InFile m rs) (fr : Fresh k ds)
    (code : Code p.wordWidth m js k e e') (ext limit) :
    Matched p.wordWidth types types' (Conc.call p ext limit s t target rs ds e)
      (Conc.call (localOptProg p) ext limit s' u (m.ρ.target target) (rs.map m.ρ.vMap)
        (ds.map m.ρ.vMap) e') := by
  unfold Conc.call
  rw [h.used,show (localOptProg p).wordWidth = p.wordWidth by rw [Program.optMap p mod.ok]]
  have internal := enter mod h l.stack read file s'.heap
  have mem := sh.heap
  cases target <;> dsimp only [Renaming.target]
  all_goals split
  all_goals try exact matched (sh.stop _) rel
  case extern =>
    rw [Program.optMap p mod.ok,mem,h.regs.list file,sh.addr]
    apply Runs.same
    intro _
    apply Runs.same
    intro decl
    split
    · exact matched (sh.stop _) rel
    apply Runs.same
    intro args
    apply Runs.same
    rintro ⟨vs,g⟩
    apply Runs.thenRun (P := Local m k t u) (fun _ run => h.local.bind fr run)
    intro a b mid
    exact matched ⟨rfl,sh.status,sh.tid,rfl,sh.caps,sh.threads⟩ (mid.next l code)
  all_goals
    rw [mem]
    apply Runs.thenRun internal
    rintro a b ⟨_,_,n,child⟩
    have cp := child.pair
    have cl := child.linked
    apply matched sh
    refine link child.code
      ⟨cp.regs,cp.deps,cp.known,cp.tid,cp.view,cp.acq,cp.rel,cp.stores,cp.hw,rfl⟩
      ⟨cl.src,cl.dst,cl.ctrl,.cons (m := m) (js := js) (k := k) ?_ l.stack,cl.done,cl.joined⟩ rfl rfl
    exact ⟨l.src,l.dst,h.acq,h.regs,h.deps,h.known,l.ctrl,h.hw,rfl,fr,code⟩

structure Restored (m : Profile) (k : Constants) (t u : ThreadState) : Prop where
  regs : Regs m k t.regs u.regs
  tid : t.tid = u.tid
  view : t.curView = u.curView
  rel : t.relView = u.relView
  stores : t.storeView = u.storeView
  done : t.completed = u.completed
  joined : t.joined = u.joined

theorem Restored.bind (h : Restored m k t u) (fr : Fresh k ds) (vs) :
    Runs (Restored m k) (t.bindVals ds vs) (u.bindVals (ds.map m.ρ.vMap) vs) := by
  unfold ThreadState.bindVals
  rw [List.length_map]
  apply Runs.same
  intro _
  apply Runs.pure
  induction ds generalizing vs t u with
  | nil => exact h
  | cons i ds ih =>
    cases vs with
    | nil => exact h
    | cons x xs =>
      exact ih (t := t.set i x) (u := u.set (m.ρ.vMap i) x)
        ⟨h.regs.put fr.head x,h.tid,h.view,h.rel,h.stores,h.done,h.joined⟩ fr.tail xs

theorem resume (sh : Shadow ww types types' s s') (h : Pair m k t u)
    (l : Linked ww types types' m js k t u) (file : InFile m rs) :
    Matched ww types types' (Conc.resume ww s t rs) (Conc.resume ww s' u (rs.map m.ρ.vMap)) := by
  unfold Conc.resume
  rw [congrArg List.isEmpty h.hw,h.regs.list file]
  apply Runs.same
  intro _
  apply Runs.same
  intro vs
  have stack := l.stack
  generalize ea : t.callStack = as at stack ⊢
  generalize eb : u.callStack = bs at stack ⊢
  cases stack with
  | nil =>
    rw [h.tid]
    exact matched (sh.stop _) ⟨rfl,rfl,l.joined,h.view,fun hit => nomatch hit⟩
  | @cons n js₀ k₀ a b as bs saved tail =>
    have init : Restored n k₀ {t with regs := a.regs} {u with regs := b.regs} :=
      ⟨saved.regs,h.tid,h.view,h.rel,h.stores,l.done,l.joined⟩
    dsimp only
    rw [saved.outs,← ea,← eb]
    apply Runs.thenRun (init.bind saved.fresh vs)
    intro v w mid
    have deps := (saved.deps.grow (View.right t.acqView _) (View.right u.acqView _)).returns
      (h.deps.grow (View.left _ a.savedAcq) (View.left _ b.savedAcq)) saved.fresh file
    apply matched sh
    refine link saved.code
      ⟨mid.regs,deps,saved.known,mid.tid,mid.view,?_,mid.rel,mid.stores,saved.hw,congrArg (· - callFrameOverhead ww) h.used⟩
      ⟨saved.src,saved.dst,saved.ctrl,tail,mid.done,mid.joined⟩ rfl rfl
    dsimp only
    rw [h.acq,saved.acq]

theorem instr (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (h : Pair m k t u) {i : Instr} (imp : ∀ op args d, i ≠ .pure op args d)
    (run : Verify.step env x i = some y) (ok : At m x (Ports.instr i).reads)
    (caps : Caps m y) (fr : Fresh k (Ports.instr i).vals) (mmio c limit) :
    Changes p.wordWidth types types' m k t u
      (match i with
       | .pure .. => none
       | .ghost op => Conc.ghost p.wordWidth m.src s t op
       | .mem op => Conc.memory p m.src limit c s t op
       | .effect op => Conc.effect p.wordWidth m.src mmio c s t op)
      (match m.ρ.instr i with
       | .pure .. => none
       | .ghost op => Conc.ghost p.wordWidth m.dst s' u op
       | .mem op => Conc.memory (localOptProg p) m.dst limit c s' u op
       | .effect op => Conc.effect p.wordWidth m.dst mmio c s' u op) := by
  cases i with
  | pure => exact (imp _ _ _ rfl).elim
  | ghost op => exact ghost sh h (op := op) ok fr caps run
  | mem op => exact memory mod sh h (op := op) ok fr run limit c
  | effect op => exact effect sh h (op := op) ok fr run mmio c

theorem jump (sh : Shadow ww types types' s s') (h : Pair m k t u)
    (l : Linked ww types types' m js k t u) {e e'} (file : InFile m rs) (fr : Fresh k ds)
    (code : Code ww m js k e e') :
    Matched ww types types' (Conc.jump s t (ds,e) rs)
      (Conc.jump s' u (ds.map m.ρ.vMap,e') (rs.map m.ρ.vMap)) := by
  unfold Conc.jump
  apply Runs.thenRun (P := Local m k t u) (fun _ run => h.local.moves fr file run)
  intro x y mid
  exact matched sh (mid.next l code)

theorem Pair.loop (h : Pair m k t u) (a b) :
    Pair m k {t with loopTarget := a} {u with loopTarget := b} :=
  ⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩

theorem vals (ρ : Renaming) (vs) :
    (ρ.vals vs).map Prod.fst = (vs.map Prod.fst).map ρ.vMap := by
  rw [Renaming.vals,List.map_map,List.map_map]; rfl

theorem sameIndex {α : Type} {xs ys : List α} {x}
    (len : ys.length = xs.length) (get : listGet xs i = some x) :
    ∃ y, listGet ys i = some y := by
  induction xs generalizing i ys with
  | nil => cases get
  | cons a xs ih =>
    cases ys with
    | nil => cases len
    | cons b ys =>
      cases i with
      | zero => exact ⟨_,rfl⟩
      | succ i => exact ih (ys := ys) (i := i) (Nat.succ.inj len) get

theorem shadowHit (sh : Shadow ww types types' s s') (get : s.threads.find? i = some t) :
    ∃ u, s'.threads.find? i = some u ∧ Related ww types types' t u := by
  have rel := sh.threads i
  rw [get] at rel
  generalize s'.threads.find? i = z at rel ⊢
  cases rel with | some pair => exact ⟨_,rfl,pair⟩

theorem transition (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (h : Pair m k t u) (l : Linked p.wordWidth types types' m js k t u) {e e'}
    (a : t.expr = e) (b : u.expr = e') (head : Head p.wordWidth m js k e e')
    (mmio ext limit c) :
    Matched p.wordWidth types types' (Conc.transition p m.src mmio ext limit s t c)
      (Conc.transition (localOptProg p) m.dst mmio ext limit s' u c) := by
  have rel : Related p.wordWidth types types' t u :=
    ⟨h.tid,l.done,l.joined,h.view,fun _ _ => .ready ⟨_,_,_,h,l,by rw [a,b]; exact head⟩⟩
  unfold Conc.transition
  rw [a,b]
  cases head
  case pure run ok fr ty code =>
    intro out ev
    obtain ⟨v,get,ev⟩ := option_bind_some ev
    cases ev
    obtain ⟨_,_,eq,hit,mid⟩ := h.pure run ok fr.head ty get
    dsimp only
    rw [eq]
    rw [sh.heap] at hit
    refine ⟨_,Edges.via hit rfl,rfl,sh,?_⟩
    exact mid.next (l.grow (extendK fr.head)) code
  case instr i e e' env x y imp run ok caps fr code =>
    have act := instr mod sh (h.next e e') imp run ok caps fr mmio c limit
    have finish {xs ys} (act : Changes p.wordWidth types types' m k {t with expr := e} {u with expr := e'} xs ys) :
        Matched p.wordWidth types types' xs ys := by
      intro out ev
      obtain ⟨_,get,obs,post,mid⟩ := act out ev
      exact ⟨_,get,obs,post,mid.resume (l.next _ _) code⟩
    cases i <;> first | exact finish act | exact (imp _ _ _ rfl).elim
  case jp j vs cs q body next body' next' port miss fr bodyCode code =>
    dsimp only
    rw [vals]
    apply matched sh
    exact link code ⟨h.regs,h.deps,h.known,h.tid,h.view,h.acq,h.rel,h.stores,h.hw,h.used⟩
      ⟨l.src,l.dst,l.ctrl.jp miss fr bodyCode,l.stack,l.done,l.joined⟩ rfl rfl
  case loop rs cs w vs ds q e e' file fr code =>
    dsimp only
    rw [vals,← a,← b]
    exact jump sh (h.loop (some (vs.map Prod.fst,e)) (some ((vs.map Prod.fst).map m.ρ.vMap,e')))
      ⟨l.src,l.dst,l.ctrl.loop fr code,l.stack,l.done,l.joined⟩ file fr code
  case jmp j rs cs w port file get =>
    obtain ⟨_,_,_,_,_,src,dst,_,sub,fr,code,ctrl⟩ := l.ctrl.jump get
    dsimp only
    rw [src,dst,← a,← b]
    exact jump sh ((h.restrict sub).loop ((t.joinLoops.find? j).getD none) ((u.joinLoops.find? j).getD none))
      ⟨l.src,l.dst,ctrl,l.stack,l.done,l.joined⟩ file fr code
  case cont file =>
    dsimp only
    cases hit : t.loopTarget with
    | none => exact Runs.fail
    | some target =>
      obtain ⟨_,_,_,_,_,rfl,dst,_,sub,fr,code,ctrl⟩ := l.ctrl.cont hit
      rw [dst]
      exact jump sh (h.restrict sub) ⟨l.src,l.dst,ctrl,l.stack,l.done,l.joined⟩ file fr code
  case call read file fr code => exact call mod sh h l rel read file fr code ext limit
  case tail read file =>
    dsimp only
    rw [congrArg List.isEmpty h.hw,sh.heap]
    apply Runs.same
    intro _
    apply Runs.thenRun (enter mod h l.stack read file _)
    rintro _ _ ⟨_,_,_,child⟩
    exact matched sh child.related
  case ret file => exact resume sh h l file
  case branch run ok len fr arms =>
    apply Runs.thenRun (branches mod sh h ok fr run _)
    rintro ⟨i,z,v,ev⟩ ⟨j,z',w,ev'⟩ ⟨eq,obs,next,mid⟩
    dsimp only at eq next mid ⊢
    subst j
    intro out act
    obtain ⟨e,get,act⟩ := option_bind_some act
    cases act
    obtain ⟨e',hit⟩ := sameIndex len get
    exact ⟨_,Edges.via hit rfl,obs,next,mid.next l (arms i e e' get hit)⟩
  case exit file =>
    dsimp only
    rw [h.word file.head]
    apply Runs.same
    intro _
    exact matched (sh.stop _) rel
  case trap => exact matched (sh.stop _) rel
  case join file fr code =>
    dsimp only
    rw [h.nat file.head]
    apply Runs.same
    intro id
    cases get : s.threads.find? id with
    | none => exact Runs.fail
    | some child =>
      obtain ⟨child',get',pair⟩ := shadowHit sh get
      rw [get',someBind,someBind,pair.completed,pair.joined,h.tid]
      simp only [pair.view]
      apply Runs.same
      intro _
      apply Runs.same
      intro vs
      apply Runs.thenRun (P := Local m k t u) (fun _ run => (h.local.advance _).bind fr run)
      intro v w mid
      refine matched (sh.put id ?_) (mid.next l code)
      exact ⟨pair.tid,rfl,rfl,rfl,fun _ no => nomatch no⟩

/-- The winning order depends on the expected values and the observed bytes.
Transport both before checking eligibility and the maximal timestamp. -/
theorem casChoice (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (h : Pair m k t u) (l : Linked p.wordWidth types types' m js k t u)
    (pt : Pointer m r) (file : InFile m rs) {c ty weak succ fail}
    (ad : CasChoice (localOptProg p) s' u c ty weak succ fail (m.ρ.vMap r) (rs.map m.ρ.vMap)) :
    CasChoice p s t c ty weak succ fail r rs := by
  cases ad with
  | inl hit => exact .inl hit
  | inr test =>
    obtain ⟨msg,get,test⟩ := test
    refine .inr ⟨msg,by rw [sh.heap,h.pick pt.file]; exact get,?_⟩
    intro types₀ ft old vs col lookup read vals
    cases col.symm.trans mod.col
    cases lookup.symm.trans l.src
    rw [sh.heap,pt.read] at read
    rw [h.regs.list file] at vals
    rw [sh.heap,h.eff pt.file]
    exact test types' m.dst old vs mod.col' l.dst read vals

theorem admissible (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (h : Pair m k t u) (l : Linked p.wordWidth types types' m js k t u) {e e'}
    (a : t.expr = e) (b : u.expr = e') (head : Head p.wordWidth m js k e e') {c}
    (get : s.threads.find? c.tid = some t) (hit : s'.threads.find? c.tid = some u)
    (ad : AdmissibleChoice (localOptProg p) s' c) : AdmissibleChoice p s c := by
  obtain ⟨running,_,found,tid,done,joined,ad⟩ := ad
  cases found.symm.trans hit
  refine ⟨sh.status.trans running,_,get,h.tid.trans tid,l.done.trans done,l.joined.trans joined,?_⟩
  rw [b] at ad
  rw [a]
  cases head <;> try exact True.intro
  case join file _ _ =>
    obtain ⟨id,child,vs,num,ne,find,complete,free⟩ := ad
    have rel := sh.threads id
    rw [find] at rel
    generalize src : s.threads.find? id = z at rel
    cases rel with
    | some pair =>
      exact ⟨_,_,vs,(h.nat file.head).trans num,by rw [h.tid]; exact ne,src,
        pair.completed.trans complete,pair.joined.trans free⟩
  case instr i e e' env x y imp run ok _ _ _ =>
    cases i with
    | pure => exact (imp _ _ _ rfl).elim
    | ghost => trivial
    | mem op =>
      cases op <;> try exact True.intro
      rw [sh.heap]
      exact ad
    | effect op =>
      cases op <;> try exact True.intro
      case atomicLoad =>
        dsimp only [Ports.instr,Ports.effect] at ok
        obtain ⟨_,atom,_⟩ := option_bind_some run
        dsimp only
        rw [sh.heap,h.pick (ok.atom atom).file]
        exact ad
      case atomicCas =>
        dsimp only [Ports.instr,Ports.effect] at ok
        obtain ⟨_,atom,run⟩ := option_bind_some run
        obtain ⟨_,gd,_⟩ := option_bind_some run
        have args := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1).2
        exact casChoice mod sh h l (ok.left.atom atom) (ok.left.right.atomIn args) ad

theorem headStep (mod : Module p types types') :
    HeadStep p (localOptProg p) types types' mmio ext limit (Aligned p.wordWidth types types') := by
  intro s s' c t u _ sh ad get hit aligned
  obtain ⟨m,js,k,h,l,head⟩ := aligned
  have choice := admissible mod sh h l rfl rfl head get hit ad
  refine ⟨choice,?_⟩
  intro z ev step
  rw [enabled choice get l.src] at step
  cases run : Conc.transition p m.src mmio ext limit s t c with
  | none => rw [run] at step; cases step
  | some out =>
    obtain ⟨z,v,act⟩ := out
    rw [run] at step
    cases step
    obtain ⟨⟨z',w,act'⟩,run',_,next,pair⟩ := transition mod sh h l rfl rfl head mmio ext limit c _ run
    refine ⟨install z' c.tid w,⟨c.tid,act'⟩,?_,next.put c.tid pair⟩
    rw [enabled ad hit l.dst,run']

theorem initial (mod : Module p types types') {args code addr caps}
    (init : initConcState p args code addr caps = some s) :
    ∃ z, initConcState (localOptProg p) args code addr caps = some z ∧ Shadow p.wordWidth types types' s z := by
  obtain ⟨_,gd,init⟩ := option_bind_some init
  obtain ⟨f,get,init⟩ := option_bind_some init
  obtain ⟨g,heap,init⟩ := option_bind_some init
  obtain ⟨t,run,init⟩ := option_bind_some init
  cases init
  obtain ⟨lookup,_,entry⟩ := mod.entries _ _ get
  obtain ⟨u,run',child⟩ := start entry _ _ _ run
  have main : (localOptProg p).main = p.main := by rw [Program.optMap p mod.ok]
  have heap' : ViewHeap.initStatic (localOptProg p) code addr = some g := by
    rw [Program.optMap p mod.ok]; exact heap
  unfold initConcState
  rw [gd,main,lookup,heap',someBind,someBind,someBind,run']
  refine ⟨_,rfl,?_⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i
  dsimp only
  by_cases eq : i = 0
  · subst i
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .some child.related
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact .none

/-! The local correspondence needs progress only at the choices it replays.
This form is closed under composition, including when a later pass runs
under an external oracle. -/
variable {c : SchedChoice}

theorem peel (safe : (Execution.mk p types mmio ext limit).Safe s)
    (sh : Shadow p.wordWidth types types' s s') (choice : AdmissibleChoice (localOptProg p) s' c)
    (get : s.threads.find? c.tid = some t) (hit : s'.threads.find? c.tid = some u)
    (rel : Related p.wordWidth types types' t u) :
    ∃ z v cs, (Execution.mk p types mmio ext limit).Path s cs z [] ∧ (Execution.mk p types mmio ext limit).Safe z ∧
      Shadow p.wordWidth types types' z s' ∧ z.threads.find? c.tid = some v ∧ Aligned p.wordWidth types types' v u := by
  obtain ⟨running,_,found,tid,done,joined,extra⟩ := choice
  cases found.symm.trans hit
  have pref := rel.active (rel.completed.trans done) (rel.joined.trans joined)
  clear extra found
  induction pref generalizing s with
  | ready h => exact ⟨_,_,_,.nil,safe,sh,get,h⟩
  | @dead t u ft op args d e ty pc cont ih =>
    have ad : AdmissibleChoice p s c :=
      ⟨sh.status.trans running,t,get,rel.tid.trans tid,rel.completed.trans done,
        rel.joined.trans joined,by rw [pc]; trivial⟩
    obtain ⟨z,ev,step,next⟩ := safe.next ad
    have eq := step
    change stepConc p types mmio ext limit s c = _ at eq
    rw [enabled ad get ty,Conc.transition,pc] at eq
    dsimp only at eq
    cases hv : Conc.evalPure p.wordWidth ft s.heap.raw t args op <;> rw [hv] at eq <;> cases eq
    rename_i v
    have pair : Related p.wordWidth types types' (ThreadState.derived {t with expr := e} d v args) u :=
      ⟨rel.tid,rel.completed,rel.joined,rel.view,fun _ _ => cont _ _ hv⟩
    obtain ⟨_,_,_,steps,res⟩ := ih _ _ hv next (sh.replace hit pair) (SortedMap.find?_insert_same ..) hit pair tid done joined
    exact ⟨_,_,_,steps.silent ad step rfl,res⟩
  | @prune t u ft k cond arms i e ty pc ok sel arm sub ih =>
    have ad : AdmissibleChoice p s c :=
      ⟨sh.status.trans running,t,get,rel.tid.trans tid,rel.completed.trans done,
        rel.joined.trans joined,by rw [pc]; trivial⟩
    obtain ⟨z,ev,step,next⟩ := safe.next ad
    have eq := step
    change stepConc p types mmio ext limit s c = _ at eq
    rw [enabled ad get ty,Conc.transition,pc] at eq
    dsimp only at eq
    rw [selected_sound ok sel p c s,Option.bind_eq_bind,Option.bind_some] at eq
    dsimp only at eq
    rw [arm] at eq
    cases eq
    have pair : Related p.wordWidth types types' {t with expr := e} u :=
      ⟨rel.tid,rel.completed,rel.joined,rel.view,fun _ _ => sub⟩
    obtain ⟨_,_,_,steps,res⟩ := ih next (sh.replace hit pair) (SortedMap.find?_insert_same ..) hit pair tid done joined
    exact ⟨_,_,_,steps.silent ad step rfl,res⟩

theorem replay (mod : Module p types types')
    (safe : (Execution.mk p types mmio ext limit).Safe s)
    (sh : Shadow p.wordWidth types types' s s') (ad : AdmissibleChoice (localOptProg p) s' c) :
    ∃ z z' ev cs, cs ≠ [] ∧ (Execution.mk p types mmio ext limit).Path s cs z (observeAction ev.action) ∧ (Execution.mk p types mmio ext limit).Safe z ∧
      stepConc (localOptProg p) types' mmio ext limit s' c = .ok z' ev ∧ Shadow p.wordWidth types types' z z' := by
  obtain ⟨_,u,hit,_⟩ := (show AdmissibleChoice (localOptProg p) s' c from ad)
  have rel := sh.threads c.tid
  rw [hit] at rel
  cases get : s.threads.find? c.tid <;> rw [get] at rel <;> cases rel
  rename_i pair
  obtain ⟨v,t,cs,steps,ok,mid,read,m,js,k,h,l,head⟩ := peel safe sh ad get hit pair
  have choice := admissible mod mid h l rfl rfl head read hit ad
  obtain ⟨z,ev,step,next⟩ := ok.next choice
  have eq := step
  change stepConc p types mmio ext limit v c = _ at eq
  rw [enabled choice read l.src] at eq
  cases run : Conc.transition p m.src mmio ext limit v t c with
  | none => rw [run] at eq; cases eq
  | some out =>
    obtain ⟨z₀,t₀,act⟩ := out
    rw [run] at eq
    cases eq
    obtain ⟨⟨z',w,act'⟩,run',obs,post,related⟩ := transition mod mid h l rfl rfl head mmio ext limit c _ run
    refine ⟨_,install z' c.tid w,⟨c.tid,act'⟩,cs ++ [c],by simp,?_,next,?_,
      post.put c.tid related⟩
    · have h := steps.append (.cons choice step .nil)
      rw [List.append_nil,List.nil_append] at h
      exact obs ▸ h
    rw [enabled ad hit l.dst,run']

theorem safeSchedules (mod : Module p types types') (sh : Shadow p.wordWidth types types' s s')
    (safe : (Execution.mk p types mmio ext limit).Safe s) :
    (Execution.mk p types mmio ext limit).Matches ⟨localOptProg p,types',mmio,ext,limit⟩ s s' := by
  intro cs sched
  induction cs generalizing s s' with
  | nil => exact ⟨[],Execution.nil _ _,sh.outcome⟩
  | cons c cs ih =>
    cases status : s'.status with
    | running =>
      have ad := sched [] c cs rfl status
      obtain ⟨_,_,_,_,_,steps,ok,step,post⟩ := replay mod safe sh ad
      obtain ⟨_,legal,eq⟩ := ih post ok (tailSchedule ad step sched)
      obtain ⟨_,legal',same⟩ := steps.prepend legal
      refine ⟨_,legal',?_⟩
      change (runSteps (localOptProg p) types' mmio ext limit s' (c::cs)).outcome =
        (runSteps p types mmio ext limit s _).outcome
      unfold Execution.run at same
      rw [same,runSteps,status,step]
      exact eq
    | _ =>
      refine ⟨[],Execution.nil _ _,?_⟩
      change (runSteps (localOptProg p) types' mmio ext limit s' (c::cs)).outcome = s.outcome
      rw [runSteps.eq_2,status]
      exact sh.outcome

end LambekSpec.Passes.Simulation

namespace LambekSpec.Passes

variable {p : Prog} {types types' : ProgTypes} {s s' : ConcState} {mmio : MmioOracle}
  {ext : ExternOracle} {limit : Nat} {args : List RawVal} {code : List (FuncId × PhysAddr)}
  {start : PhysAddr} {f : Func} {log : PackLog} {i : Inst} {w0 w : WorldPerm}

variable {caps : IsaFeat → Bool}

/-- Successful source initialization suffices to obtain both optimized inputs. -/
theorem localOptProg_init (h : verifyProg p = .ok ()) (init : initConcState p args code start caps = some s) :
    ∃ ts z, collectProgTypes (localOptProg p) = some ts ∧ initConcState (localOptProg p) args code start caps = some z := by
  obtain ⟨_,col⟩ := verifyProg_collectProgTypes h
  obtain ⟨_,col'⟩ := verifyProg_collectProgTypes (localOptProg_verify h)
  obtain ⟨_,hit,_⟩ := Simulation.initial (Simulation.moduleOf h col col') init
  exact ⟨_,_,col',hit⟩

/-- Each admissible optimized schedule has an admissible source schedule with
the same outcome. The source may take extra steps in the selected thread to
execute deleted pure definitions and branches resolved at compile time. -/
theorem localOptProg_schedules (h : verifyProg p = .ok ())
    (col : collectProgTypes p = some types) (col' : collectProgTypes (localOptProg p) = some types')
    (init : initConcState p args code start caps = some s)
    (init' : initConcState (localOptProg p) args code start caps = some s')
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w) (hext : ExternContract p types ext)
    (cs' : List SchedChoice) (sched : AdmissibleSchedule (localOptProg p) types' mmio ext limit s' cs') :
    ∃ cs, AdmissibleSchedule p types mmio ext limit s cs ∧
      (runSteps (localOptProg p) types' mmio ext limit s' cs').outcome =
        (runSteps p types mmio ext limit s cs).outcome := by
  have mod := Simulation.moduleOf h col col'
  obtain ⟨_,hit,sim⟩ := Simulation.initial mod init
  cases hit.symm.trans init'
  exact Simulation.schedules (Simulation.headStep mod)
    (initConcState_wf h col init addr main entry) hext sim cs' sched


theorem localOptProg_refines {p : Prog} (h : verifyProg p = .ok ()) :
    ProgRefines p (localOptProg p) := by
  refine ⟨fun init => localOptProg_init h init,?_⟩
  intro args code start caps s t ts us mm ext limit col col' init init' safe
  have mod := Simulation.moduleOf h col col'
  obtain ⟨_,hit,sim⟩ := Simulation.initial mod init
  cases hit.symm.trans init'
  exact Simulation.safeSchedules mod sim safe

theorem optProg_relation (h : verifyProg p = .ok ()) : ProgRefines p (optProg p) := by
  rw [optProg_eq h]
  exact (localOptProg_refines h).trans (memOptProg_refines (localOptProg_verify h))

theorem optProg_init (h : verifyProg p = .ok ()) (init : initConcState p args code start caps = some s) :
    ∃ ts z, collectProgTypes (optProg p) = some ts ∧ initConcState (optProg p) args code start caps = some z :=
  (optProg_relation h).init init

theorem optProg_refines (h : verifyProg p = .ok ())
    (col : collectProgTypes p = some types) (col' : collectProgTypes (optProg p) = some types')
    (init : initConcState p args code start = some s)
    (init' : initConcState (optProg p) args code start = some s')
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w) (hext : ExternContract p types ext)
    (cs' : List SchedChoice) (sched : AdmissibleSchedule (optProg p) types' mmio ext limit s' cs') :
    ∃ cs, AdmissibleSchedule p types mmio ext limit s cs ∧
      (runSteps (optProg p) types' mmio ext limit s' cs').outcome =
        (runSteps p types mmio ext limit s cs).outcome := by
  apply (optProg_relation h).simulate mmio ext limit col col' init init' _ cs' sched
  intro cs legal
  have wf := runSteps_wf (initConcState_wf h col init addr main entry) hext
    (mmio := mmio) (limit := limit) legal
  change (runSteps p types mmio ext limit s cs).outcome ≠ some .stuck
  unfold ConcState.outcome
  cases st : (runSteps p types mmio ext limit s cs).status <;>
    first | exact False.elim (wf.status st) | intro eq; cases eq

/-- A closed program requires no external oracle contract. -/
theorem optProg_refines_closed (h : verifyProg p = .ok ())
    (col : collectProgTypes p = some types) (col' : collectProgTypes (optProg p) = some types')
    (init : initConcState p args code start = some s)
    (init' : initConcState (optProg p) args code start = some s')
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w) (closed : p.hasExtern = false)
    (cs' : List SchedChoice) (sched : AdmissibleSchedule (optProg p) types' mmio ext limit s' cs') :
    ∃ cs, AdmissibleSchedule p types mmio ext limit s cs ∧
      (runSteps (optProg p) types' mmio ext limit s' cs').outcome =
        (runSteps p types mmio ext limit s cs).outcome :=
  optProg_refines h col col' init init' addr main entry (ExternContract.closed closed) cs' sched

end LambekSpec.Passes
