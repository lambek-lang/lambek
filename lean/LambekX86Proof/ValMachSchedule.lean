import LambekX86Proof.ValMachOperands

/-! Block scheduling with SSA values fixed. Reads leave the world unchanged
and division has no footprint at all. The world can include the heap,
allocation cursor, output history and a barrier counter. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {W : Type}

structure Model (W : Type) where
  other : W → W → MSSAInstr → Prop
  epoch : W → Nat
  view : W → MSSASlots × StaticMap × (Loc → Option UInt64)

def silent : MSSAInstr → Bool
  | .load .. | .divNz .. | .divConst .. => true
  | i => i.pureRemovable

def Event (m : Model W) (v : Values) (machine : Bool) (s : W) (i : MSSAInstr) (t : W) :=
  Equation v machine (m.other s t) i ∧ (silent i = true → s = t) ∧
  m.epoch t = m.epoch s + (Ctx.barrier i).toNat

inductive Pending (m : Model W) (v : Values) (domain : W → Prop) : W → List MSSAInstr → W → Prop where
  | nil {s} : Pending m v domain s [] s
  | cons {s i u js t} : Event m v false s i u → domain u → Pending m v domain u js t → Pending m v domain s (i::js) t

variable {domain : W → Prop} {m : Model W} {v : Values} {c : Ctx} {s u t : W} {i j : MSSAInstr}

private theorem shape (ok : c.accepts i j = true) :
    silent i = silent j ∧ Ctx.barrier i = Ctx.barrier j := by
  unfold Ctx.accepts at ok
  split at ok <;> try exact ⟨rfl,rfl⟩
  obtain rfl := beq_iff_eq.mp ok
  exact ⟨rfl,rfl⟩

theorem Event.select (src : Event m v false s i t) (facts : Facts c v)
    (ok : c.accepts i j = true) : Event m v true s j t := by
  obtain ⟨sil,bar⟩ := shape ok
  exact ⟨facts.accepts ok src.1,sil ▸ src.2.1,bar ▸ src.2.2⟩

private theorem exchange (ok : Ctx.exchange i j = true)
    (a : Event m v false s j u) (b : Event m v true u i t)
    (hs : domain s) (hu : domain u) (ht : domain t) :
    ∃ r, Event m v true s i r ∧ domain r ∧ Event m v false r j t := by
  unfold Ctx.exchange at ok
  split at ok
  · have eq := a.2.1 rfl
    have eq' := b.2.1 rfl
    subst s t
    exact ⟨u,b,hu,a⟩
  · have eq := b.2.1 rfl
    subst t
    exact ⟨s,⟨b.1,fun _ => rfl,rfl⟩,hs,a⟩
  · have eq := b.2.1 rfl
    subst t
    exact ⟨s,⟨b.1,fun _ => rfl,rfl⟩,hs,a⟩
  · have eq := a.2.1 rfl
    subst s
    exact ⟨t,b,ht,⟨a.1,fun _ => rfl,rfl⟩⟩
  · have eq := a.2.1 rfl
    subst s
    exact ⟨t,b,ht,⟨a.1,fun _ => rfl,rfl⟩⟩
  · contradiction

theorem Pending.consume {js rest} (p : Pending m v domain s js t) (inside : domain s) (facts : Facts c v)
    (h : c.consume i js = some rest) :
    ∃ r, Event m v true s i r ∧ domain r ∧ Pending m v domain r rest t := by
  induction p generalizing rest with
  | nil => cases h
  | @cons s j u js t a mid tail ih =>
    rw [Ctx.consume] at h
    split at h
    · rename_i ok
      cases h
      exact ⟨u,a.select facts ok,mid,tail⟩
    split at h
    · rename_i ok
      obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_,b,last,p⟩ := ih mid hit
      obtain ⟨_,first,fits,second⟩ := exchange ok a b inside mid last
      exact ⟨_,first,fits,.cons second last p⟩
    contradiction

/-- Each materialized instruction has exactly its declared inputs available
and no prior definition of any output along this path. -/
def Ready (c : Ctx) (i : MSSAInstr) :=
  c.available i.uses = true ∧ (∀ d ∈ i.defs, c.ready.get d = none) ∧ Ctx.stopsBlock i = false

inductive Schedule (m : Model W) (v : Values) :
    Ctx → W → MSSAExpr → Ctx → W → MSSAExpr → Prop where
  | stop {c s e} : (∀ i n, e = .step i n → Ctx.stopsBlock i = true) →
      Schedule m v c s e { c with pending := .nil, effects := [], epoch := 0 } s e
  | step {c s i u n d t e} : Ready c i → Event m v true s i u →
      Schedule m v (c.bind i.defs) u n d t e → Schedule m v c s (.step i n) d t e

def Equations (m : Model W) (v : Values) (c : Ctx) (domain : W → Prop) :=
  ∀ d k j, c.pending.get d = some (k,j) → ∀ s, domain s → m.epoch s = k → Event m v false s j s

theorem scanStep {e : MSSAExpr} {todo epoch n d} (plain : Ctx.stopsBlock i = false)
    (h : c.scan todo epoch (.step i n) = some (d,e)) :
    Ready c i ∧
    ((∃ x j, c.pending.get x = some (epoch,j) ∧ c.accepts j i = true ∧
       (c.bind i.defs).scan todo epoch n = some (d,e)) ∨
     (∃ rest, c.consume i todo = some rest ∧
       (c.bind i.defs).scan rest (epoch + (Ctx.barrier i).toNat) n = some (d,e))) := by
  rw [Ctx.scan,plain] at h
  simp only [Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,ok,h⟩ := option_bind_some h
  have ready := guarded ok
  simp only [Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none] at ready
  refine ⟨⟨ready.1,ready.2,plain⟩,?_⟩
  split at h
  · rename_i x defs
    split at h
    · rename_i k j get
      obtain ⟨_,test,passed⟩ := option_bind_some h
      obtain ⟨rfl,accept⟩ := (Bool.and_eq_true ..).mp (guarded test) |>.imp_left beq_iff_eq.mp
      exact .inl ⟨x,j,get,accept,by rw [defs]; exact passed⟩
    · obtain ⟨rest,consume,go⟩ := option_bind_some h
      exact .inr ⟨rest,consume,go⟩
  · obtain ⟨rest,consume,go⟩ := option_bind_some h
    exact .inr ⟨rest,consume,go⟩

theorem scan {body e : MSSAExpr} {todo d} (facts : Facts c v)
    {domain : W → Prop} (eqs : Equations m v c domain) (inside : domain s)
    (ops : Pending m v domain s todo t)
    (chk : c.scan todo (m.epoch s) body = some (d,e)) :
    Schedule m v c s body d t e := by
  induction body using MSSAExpr.rec (motive_2 := fun _ => True) generalizing s c todo with
  | step i n ih =>
    cases stop : Ctx.stopsBlock i
    case true =>
      rw [Ctx.scan,stop] at chk
      dsimp only [↓reduceIte] at chk
      obtain ⟨_,empty,chk⟩ := option_bind_some chk
      have no := List.isEmpty_iff.mp (guarded empty)
      subst todo
      cases ops
      cases chk
      exact .stop (by intro j b eq; cases eq; exact stop)
    obtain ⟨ready,hit⟩ := scanStep stop chk
    rcases hit with ⟨x,j,get,accept,go⟩ | ⟨rest,consume,go⟩
    · have act := (eqs x _ j get s inside rfl).select facts accept
      exact .step ready act (ih (by exact {facts with}) eqs inside ops go)
    · obtain ⟨u,act,dom,tail⟩ := ops.consume inside facts consume
      rw [← act.2.2] at go
      exact .step ready act (ih (by exact {facts with}) eqs dom tail go)
  | nil | cons => trivial
  | _ =>
    rw [Ctx.scan] at chk <;> try (intro _ _ eq; cases eq)
    cases ops with
    | nil => cases chk; exact .stop (by intro _ _ eq; cases eq)
    | cons => contradiction

end LambekX86Proof.ValMach
