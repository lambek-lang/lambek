import LambekSpec.Passes.AlgOpt
import LambekSpec.Passes.MemOptProof

/-! Paired replay uses the memory pass's indexed schedule simulation.
Here the shared valuation also interprets pure equations. These depend
only on register symbols and survive all interference and calls. -/
namespace LambekSpec.Passes.AlgOpt.Replay
open MemOptConc (History EmptyGhosts)
open MemOptConc.Replay (Snap Extends Rely Pick Win Grade Good Post Stable Suffix StackRel
  Finished Running schedules emptyStack)
open Simulation SoundnessControl
open MemOpt (Check reject accept)
open StructOpt (World Options Pair Match Active Same receive inlineStackOverhead
  Stop plainChoice Pair.active HW Rest flatFrames hwStackBytes
  Data File Holds DepHolds Valuation put assign raiseFile pushVal symbols)
variable {g : World} {o : Options} {n i j : Nat} {s z : ConcState} {t u : ThreadState}
  {c : SchedChoice} {ft ft' : FuncTypes}

variable {a b : Snap} {ξ η : Snap}

variable {ww : WordWidth}

/-- An application records the ALU width for binary arithmetic and the
machine width for word operations. The remaining operations ignore it. -/
def eval (w : IntWidth) := evalAt (if w == .u32 then .w32 else .w64) w

def joins : List View → View
  | [] => .empty
  | v::vs => v.join (joins vs)

def Models (k : KnownBits) (v : RawVal) :=
  ∃ x, v = .word x ∧ x.toNat &&& k.zeros = 0 ∧ x.toNat &&& k.ones = k.ones

def Translates (D : Data) (a i : Nat) (w : IntWidth) (k : Nat) :=
  ∃ x y : UInt64, D.val a = .word x ∧ D.val i = .word y ∧
    y.toNat = (x.toNat + k) % 2^w.bitWidth ∧ D.dep a = D.dep i

inductive Fact where
  | offset (i base : Nat) (w : IntWidth) (k : Nat)
  | bound (i : Nat) (w : IntWidth)
  | clean (i : Nat)
  | literal (i : Nat) (v : RawVal)
  | bits (i : Nat) (kb : KnownBits)
  | app (i : Nat) (w : IntWidth) (op : PureOp) (args : List Nat)
  deriving DecidableEq

@[inline] def Fact.map (f : Nat → Nat) : Fact → Fact
  | .offset i a w k => .offset (f i) (f a) w k
  | .bound i w => .bound (f i) w
  | .clean i => .clean (f i)
  | .literal i v => .literal (f i) v
  | .bits i k => .bits (f i) k
  | .app i w op js => .app (f i) w op (js.map f)

def Fact.ok (_ : Snap) (_ : Nat) (D : Data) : Fact → Prop
  | .offset i a w k => Translates D a i w k
  | .bound i w => ∃ v, D.val i = .word v ∧ v.toNat < 2 ^ w.bitWidth
  | .clean i => D.dep i = .empty
  | .literal i v => D.val i = v
  | .bits i k => Models k (D.val i)
  | .app i w op js => eval w op (js.map D.val) = some (D.val i) ∧ joins (js.map D.dep) = D.dep i

-- A level is invariant when the valuation grows. Odd keys denote the
-- initial parameters beyond the first one, even keys denote later bindings.
def level (depth i : Nat) := 2 * (depth - i) + (2 * (i - depth) - 1)

def Fact.result : Fact → Nat
  | .offset i .. | .clean i | .bound i _ | .literal i _ | .app i .. | .bits i _ => i

def offsetKey (depth a k : Nat) := (257 * level depth a + k) % 65521

abbrev Stamped := Nat × Fact
def materialize (depth : Nat) (p : Stamped) := p.2.map (· + (depth - p.1))

def literalKey : RawVal → Nat
  | .word v => wordKey v
  | .vec _ vs => vs.foldl (fun k v => (257*k + wordKey v) % 65521) 0
  | _ => 0

attribute [local instance] StructOpt.instDecidableEqTable

structure Store where
  depth : Nat
  byId : StructOpt.Index (List Stamped)
  apps : Verify.Table (List Stamped)
  literals : Verify.Table (List Stamped)
  past : ∀ k p, p ∈ (byId.lookup k).getD [] → p.1 ≤ depth
  deriving DecidableEq

namespace Store
def empty : Store := ⟨0,.empty,.nil,.nil,by
  intro k p h
  unfold StructOpt.Index.lookup StructOpt.Index.empty at h
  rw [StructOpt.Index.nilGet] at h; cases h⟩

def raise (s : Store) : Store :=
  ⟨s.depth+1,s.byId,s.apps,s.literals,fun k p h => Nat.le_succ_of_le (s.past k p h)⟩

def index (t : Verify.Table (List Stamped)) (k : Nat) (p : Stamped) :=
  t.put k (p :: (t.get k).getD [])

def add (s : Store) (z : Fact) : Store :=
  let p := (s.depth,z)
  let k := level s.depth z.result
  let apps := match z with
    | .offset _ a _ n => index s.apps (offsetKey s.depth a n) p
    | .app _ _ op js => index s.apps (appKey op (js.map (level s.depth))) p
    | _ => s.apps
  let literals := match z with
    | .literal _ v => index s.literals (literalKey v) p
    | _ => s.literals
  ⟨s.depth,s.byId.insert k (p::(s.byId.lookup k).getD []),apps,literals,by
    intro i a h
    by_cases eq : i = k
    · subst i; rw [StructOpt.Index.same] at h
      cases h with
      | head => exact Nat.le_refl _
      | tail _ m => exact s.past _ _ m
    rw [StructOpt.Index.other _ _ eq] at h
    exact s.past _ _ h⟩

def bucket (s : Store) (k : Nat) :=
  ((s.byId.lookup k).getD []).map (materialize s.depth)
def read (s : Store) (i : Nat) := s.bucket (level s.depth i)
def equations (s : Store) (op : PureOp) (js : List Nat) :=
  ((s.apps.get (appKey op (js.map (level s.depth)))).getD []).map (materialize s.depth)
def constants (s : Store) (v : RawVal) :=
  ((s.literals.get (literalKey v)).getD []).map (materialize s.depth)

instance : Membership Fact Store := ⟨fun s z => z ∈ s.read z.result⟩
instance (z : Fact) (s : Store) : Decidable (z ∈ s) :=
  inferInstanceAs (Decidable (z ∈ s.read z.result))

-- A register may be read arbitrarily many times at the same width.
-- Repeated observations must not enlarge its bucket.
def includeAll (s : Store) (zs : List Fact) :=
  zs.foldr (fun z t => if z ∈ t then t else t.add z) s

def all (s : Store) (f : Fact → Bool) := s.byId.keys.all fun k => (s.bucket k).all f

theorem allOK {s : Store} {f : Fact → Bool} (h : s.all f = true) (z : Fact)
    (m : z ∈ s) : f z = true := by
  let k := level s.depth z.result
  change z ∈ s.bucket k at m
  have mem : k ∈ s.byId.keys := by
    cases hit : s.byId.lookup k with
    | some v => exact s.byId.complete _ _ hit
    | none => unfold bucket at m; rw [hit] at m; cases m
  exact allOk (allOk h _ mem) z m

theorem absent {z : Fact} (m : z ∈ empty) : False := by
  change z ∈ empty.read z.result at m
  unfold read bucket empty StructOpt.Index.lookup StructOpt.Index.empty at m
  rw [StructOpt.Index.nilGet] at m; cases m

theorem added {s : Store} {z v : Fact} (m : z ∈ s.add v) : z = v ∨ z ∈ s := by
  change z ∈ (s.add v).read z.result at m
  unfold read bucket add at m
  dsimp only at m
  by_cases eq : level s.depth z.result = level s.depth v.result
  · rw [eq,StructOpt.Index.same] at m
    change z ∈ materialize s.depth (s.depth,v)::s.bucket (level s.depth v.result) at m
    cases m with
    | head =>
      clear eq
      left
      unfold materialize
      rw [Nat.sub_self]
      cases v <;> try rfl
      rename_i i w op js
      have h : js.map (fun x => x + 0) = js := by
        induction js with
        | nil => rfl
        | cons a l ih => rw [List.map_cons,ih]; rfl
      rw [Fact.map,h]; rfl
    | tail _ h =>
      right
      change z ∈ s.bucket (level s.depth z.result)
      rw [eq]; exact h
  rw [StructOpt.Index.other _ _ eq] at m
  exact .inr m

theorem raised {s : Store} {z : Fact} (m : z ∈ s.raise) :
    ∃ v ∈ s, z = v.map Nat.succ := by
  let k := level (s.depth+1) z.result
  change z ∈ ((s.byId.lookup k).getD []).map (materialize (s.depth+1)) at m
  obtain ⟨p,h,eq⟩ := mem_map_elim m
  have e : materialize (s.depth+1) p = (materialize s.depth p).map Nat.succ := by
    unfold materialize
    rw [show s.depth + 1 - p.1 = (s.depth - p.1).succ from Nat.succ_sub (s.past k p h)]
    cases p.2 <;> try rfl
    rw [Fact.map,Fact.map,Fact.map,List.map_map]; rfl
  have same : z = (materialize s.depth p).map Nat.succ := eq.symm.trans e
  refine ⟨_,?_,same⟩
  have key : k = level s.depth (materialize s.depth p).result := by
    unfold k
    rw [same]
    cases materialize s.depth p <;> unfold level <;> dsimp only [Fact.result,Fact.map] <;>
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
  rw [key] at h
  exact mem_map_of_mem _ h
end Store

def Valid (a : Snap) (i : Nat) (D : Data) (L : Store) :=
  ∀ z ∈ L, z.ok a i D

variable {D : Data} {L : Store} {tid : Nat} {fs gs : Rest}

private theorem filtered {α β : Type} {f : α → Option β} {xs : List α} {v}
    (m : v ∈ xs.filterMap f) : ∃ x ∈ xs, f x = some v := by
  induction xs with
  | nil => cases m
  | cons i xs ih =>
    rw [List.filterMap_cons] at m
    cases e : f i <;> rw [e] at m
    · obtain ⟨_,mem,hit⟩ := ih m
      exact ⟨_,.tail _ mem,hit⟩
    cases m with
    | head => exact ⟨_,.head _,e⟩
    | tail _ m =>
      obtain ⟨_,mem,hit⟩ := ih m
      exact ⟨_,.tail _ mem,hit⟩

theorem Valid.raise (h : Valid a tid D L) (v w) :
    Valid a tid (D.push v w) L.raise := by
  intro z mem
  obtain ⟨q,m,rfl⟩ := Store.raised mem
  have ok := h _ m
  cases q <;> try exact ok
  rw [Fact.map,Fact.ok,List.map_map,List.map_map]
  exact ok

theorem Valid.add {z : Fact} (h : Valid ξ tid D L) (ok : z.ok ξ tid D) :
    Valid ξ tid D (L.add z) := by
  intro u m
  rcases Store.added m with rfl | old
  · exact ok
  exact h _ old

theorem Valid.includeAll {zs : List Fact} (h : Valid ξ tid D L)
    (ok : ∀ z ∈ zs, z.ok ξ tid D) : Valid ξ tid D (L.includeAll zs) := by
  induction zs with
  | nil => exact h
  | cons z zs ih =>
    have t := ih (fun u m => ok u (.tail _ m))
    rw [Store.includeAll,List.foldr_cons]
    split
    · exact t
    exact t.add (ok _ (.head _))

theorem emptyValid : Valid ξ tid D .empty := fun _ h => False.elim (Store.absent h)

theorem Valid.change (h : Valid a tid D L) (_ : Rely a b tid) : Valid b tid D L := h

theorem Valid.stable (h : Valid a tid D L) (_ : Extends a b) : Valid b tid D L := h

theorem Valid.forget (h : Valid a tid D L) (_ : Extends a b) (i) : Valid b i D L := h

structure Point extends StructOpt.Point where
  facts : Store := .empty
  deriving DecidableEq

def Point.file (x : Point) := x.toPoint.file
def Point.withFile (x : Point) (f : File) := {x with toPoint := x.toPoint.withFile f}
def Point.raise (x : Point) : Point := ⟨x.toPoint.raise,x.facts.raise⟩
def Point.write (x : Point) (r : Nat) := x.raise.withFile (put x.raise.file r 0)
def Point.clear (x : Point) := x
def Point.add (x : Point) (v : Fact) := {x with facts := x.facts.add v}
def many (x : Point) : List Nat → Point
  | [] => x
  | d::ds => many (x.write d) ds

abbrev Real (ww : WordWidth) (D : Data) (x : Point) := StructOpt.Real ww D x.toPoint
abbrev CodeAt := Point × Expr
def plain (x : CodeAt) : StructOpt.CodeAt := (x.1.toPoint,x.2)
abbrev AtPC (ww : WordWidth) (D : Data) (x : CodeAt) := StructOpt.AtPC ww D (plain x)
def selfArgs : CallTarget → List VReg
  | .closure r => [r]
  | _ => []

/- Predict whether all calls can use the stronger entry relation. Replay
checks the actual argument dependencies at every call and tail call. -/
mutual
def cleanCalls (s : Registers) : Expr → Bool
  | .call (.extern _) _ _ _ _ _ _ b | .loop _ _ _ _ _ _ b => cleanCalls s b
  | .step (.pure op rs d) b =>
    cleanCalls (if removable s op rs then s.put d () else s) b
  | .step i b => cleanCalls (if cleared i then mark s (Ports.instr i).vals else s) b
  | .call k rs _ _ _ _ _ b =>
    (selfArgs k ++ rs).all (fun r => (s.get r).isSome) && cleanCalls s b
  | .tailCall k rs .. => (selfArgs k ++ rs).all (fun r => (s.get r).isSome)
  | .jp _ _ _ _ a b => cleanCalls s a && cleanCalls s b
  | .branch _ es => cleanCallArms s es
  | _ => true
def cleanCallArms (s : Registers) : List Expr → Bool
  | [] => true
  | e::es => cleanCalls s e && cleanCallArms s es
end

def cleanEntries (p : Prog) := !p.usesThreads && !p.usesAtomics &&
  p.funcs.all (fun f => cleanCalls (mark .nil (f.paramVals.map Prod.fst)) f.body)

-- Entry cleanliness is a whole-program fact shared by all starts and calls.
abbrev Clean (p : Prog) := {b : Bool // b = cleanEntries p}
def cleanIndex (p : Prog) : Clean p := ⟨cleanEntries p,rfl⟩

def startIn (clean : Bool) (f : Func) : CodeAt :=
  (⟨(StructOpt.Start f).1,if clean then Store.empty.includeAll ((symbols f.paramVals.length).map Fact.clean) else .empty⟩,f.body)

def Start (p : Prog) (f : Func) := startIn (cleanEntries p) f

theorem clearValues {a} {d : RegDep a} (clear : ∀ i, d.get i = .empty) (ps : List Nat) (i) :
    StructOpt.values .empty (ps.map d.get) i = .empty := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih => cases i with
    | zero => exact clear p
    | succ i => exact ih i

theorem manyReal (x : Point) (ds) : (many x ds).toPoint = StructOpt.many x.toPoint ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (x.write d)

theorem Valid.bind {x : Point} {vs : List RawVal} {ds : List Nat} {as : List View}
    (h : Valid a tid D x.facts) (len : ds.length = vs.length) (l : ds.length = as.length) :
    Valid a tid (D.bind vs as) (many x ds).facts := by
  induction ds generalizing D x vs as with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs <;> try cases len
    cases as <;> try cases l
    rename_i v vs w ws
    exact ih (x := x.write d) (D := D.push v w) (vs := vs) (as := ws) (h.raise v w) (Nat.succ.inj len) (Nat.succ.inj l)

structure Goal where
  left : CodeAt
  right : CodeAt
  -- Each cyclic assumption needs both a productive source step and
  -- a target transition paying for the finite replay index.
  guarded : Bool := false
  targetPending : Bool := false

def unlock (Γ : List Goal) := Γ.map fun ab => {ab with guarded := false}
def advanceTarget (Γ : List Goal) := Γ.map fun ab => {ab with targetPending := false}

def Satisfies (g : World) (o : Options) (n : Nat) (a b : CodeAt) (L B : Nat := 0) :=
  ∀ ⦃m⦄, m ≤ n → ∀ {ξ D t u fs gs}, AtPC g.src.wordWidth D a t fs → AtPC g.src.wordWidth D b u gs →
    Suffix g o m ξ D fs gs → Valid ξ t.tid D a.1.facts → Grade g o m L B ξ t u

variable {spent B : Nat}
variable {Γ : List Goal} {a₁ a₂ b₁ b₂ : CodeAt} {x y : Point} {e f : Expr}
  {rs ss js ds ds' : List Nat} {p : Prog} {ts : ProgTypes}

theorem Satisfies.pair {L B : Nat} (h : Satisfies g o n a₁ b₁ L B) (a : AtPC g.src.wordWidth D a₁ t fs) (b : AtPC g.src.wordWidth D b₁ u gs)
    (suf : Suffix g o n ξ D fs gs) (ok : Valid ξ t.tid D a₁.1.facts) (tid : t.tid = u.tid)
    (done : t.completed = u.completed) (joined : t.joined = u.joined) : Pair (Grade g o n L B ξ) t u := by
  refine ⟨tid,done,joined,a.cv.trans b.cv.symm,?_⟩
  intro act as
  clear act tid done joined
  induction as generalizing D t u with
  | nil => exact h (Nat.le_refl _) a b suf ok
  | cons v as ih =>
    exact ih ⟨a.toReal.acquire v,a.pc⟩ ⟨b.toReal.acquire v,b.pc⟩ (suf.grow (View.left _ _) rfl suf.1) ok

theorem Satisfies.stable (h : Satisfies g o n a₁ b₁) (a : AtPC g.src.wordWidth D a₁ t fs) (b : AtPC g.src.wordWidth D b₁ u gs)
    (suf : Suffix g o n ξ D fs gs) (ok : ∀ η, Extends ξ η → Valid η t.tid D a₁.1.facts)
    (tid : t.tid = u.tid) (done : t.completed = u.completed) (joined : t.joined = u.joined) :
    Pair (Stable g o n ξ) t u :=
  ⟨tid,done,joined,a.cv.trans b.cv.symm,fun live as _ e =>
    (h.pair a b (suf.change e) (ok _ e) tid done joined).active live as⟩

def EntriesOK (g : World) (o : Options) (n : Nat) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Satisfies g o n (Start g.src f) (Start g.src d)

def Hyp (g : World) (o : Options) (n L B k : Nat) (Γ : List Goal) :=
  ∀ ab ∈ Γ, Satisfies g o (if ab.targetPending then n.pred else n) ab.left ab.right
    ((if ab.targetPending then 0 else L) + k) ((if ab.guarded then 0 else B) + k)

/-- A finite derivation reserves k units on each side. At a cut the
continuation pays for its body. A guarded backedge starts a new budget
only for the side which has actually made progress. -/
def Bounded (g : World) (Γ : List Goal) (a b : CodeAt) (k : Nat) :=
  ∀ o n L B, L + k ≤ o.budget → B + k ≤ o.budget →
    EntriesOK g o n → Hyp g o (n+1) L B k Γ → Satisfies g o (n+1) a b L B

def Corr (g : World) (Γ : List Goal) (a b : CodeAt) := ∃ k, Bounded g Γ a b k

theorem Satisfies.down (h : Satisfies g o (n+1) a₁ b₁ spent B) : Satisfies g o n a₁ b₁ spent B :=
  fun {_} le => h (Nat.le_succ_of_le le)

theorem EntriesOK.down (h : EntriesOK g o (n+1)) : EntriesOK g o n := by
  intro i f get
  obtain ⟨d,x,y,r⟩ := h _ _ get
  exact ⟨d,x,y,r.down⟩

variable {k₀ : Nat}

theorem Satisfies.relax {i j : Nat} (h : Satisfies g o n a₁ b₁ spent B)
    (l : i ≤ spent) (r : j ≤ B) : Satisfies g o n a₁ b₁ i j :=
  fun {_} le {_ _ _ _ _ _} a b suf ok => Grade.relax (h le a b suf ok) l r

theorem Hyp.down (h : Hyp g o (n+1) spent B k₀ Γ) : Hyp g o n spent B k₀ Γ :=
  fun i m {_} le => h i m (Nat.le_trans le (by
    cases i.targetPending
    · exact Nat.le_succ _
    · exact Nat.pred_le _))

theorem Hyp.mono {l r j : Nat} (h : Hyp g o n spent B k₀ Γ)
    (a : j ≤ k₀) (b : l + j ≤ spent + k₀) (c : r + j ≤ B + k₀) : Hyp g o n l r j Γ := by
  intro i m
  exact (h i m).relax (by split <;> omega) (by split <;> omega)

theorem Hyp.left (h : Hyp g o n spent B (k₀+1) Γ) : Hyp g o n (spent+1) 0 k₀ (unlock Γ) := by
  intro i m
  obtain ⟨j,mem,rfl⟩ := mem_map_elim m
  apply (h j mem).relax
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega

theorem Hyp.right (h : Hyp g o (n+1) spent B (k₀+1) Γ) : Hyp g o n 0 (B+1) k₀ (advanceTarget Γ) := by
  intro i m
  obtain ⟨j,mem,rfl⟩ := mem_map_elim m
  have sat : Satisfies g o n j.left j.right
      ((if j.targetPending then 0 else spent) + (k₀+1)) ((if j.guarded then 0 else B) + (k₀+1)) :=
    fun {_} le => h j mem (Nat.le_trans le (by cases j.targetPending <;> simp))
  apply sat.relax
  · dsimp only; split <;> omega
  · dsimp only; split <;> omega

theorem Bounded.mono {j} (h : Bounded g Γ a₁ b₁ k₀) (le : k₀ ≤ j) :
    Bounded g Γ a₁ b₁ j :=
  fun o n spent B l r e hyp => h o n spent B (by omega) (by omega) e (hyp.mono le (by omega) (by omega))

theorem Corr.unlock (h : Corr g Γ a₁ b₁) : Corr g (unlock Γ) a₁ b₁ := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun o n spent B l r e hyp => h o n spent B l r e ?_⟩
  intro i m
  have q := hyp _ (mem_map_of_mem (fun ab : Goal => {ab with guarded := false}) m)
  exact q.relax (Nat.le_refl _) (by simp only [Bool.false_eq_true,ite_false]; split <;> omega)

theorem zeroSat : Satisfies g o 0 a₁ b₁ spent B := by
  intro m le ξ D t u fs gs a b suf _
  cases Nat.eq_zero_of_le_zero le
  trivial

theorem later {k} (tail : Bounded g (unlock Γ) a₁ b₁ k) (entries : EntriesOK g o n)
    (hyp : Hyp g o (n+1) spent B k₀ Γ) (small : k ≤ k₀) (room : spent + k₀ ≤ o.budget) :
    Satisfies g o n a₁ b₁ := by
  cases n with
  | zero => exact zeroSat
  | succ n =>
    apply tail o n 0 0 (by omega) (by omega) entries.down
    intro i m
    obtain ⟨j,mem,rfl⟩ := mem_map_elim m
    apply (hyp.down j mem).relax
    · dsimp only; split <;> omega
    · dsimp only; split <;> omega

theorem liftSat (prev : Satisfies g o n a₁ b₁ spent B)
    (step : ∀ {ξ D t u fs gs s z c}, AtPC g.src.wordWidth D a₁ t fs → AtPC g.src.wordWidth D b₁ u gs →
      Suffix g o (n+1) ξ D fs gs → Valid ξ t.tid D a₁.1.facts → Pick g o (Good g o n) ξ s z t u c → Win g o (Grade g o n) spent B ξ s z c) :
    Satisfies g o (n+1) a₁ b₁ spent B := by
  intro m le ξ D t u fs gs ht hu suf ok
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst m
    exact ⟨prev (Nat.le_refl _) ht hu suf.down ok,fun rely => step ht hu (suf.change rely.toExtends) (ok.change rely)⟩
  exact prev (Nat.le_of_lt_succ lt) ht hu suf ok

theorem build (step : ∀ {o n spent B ξ D t u fs gs s z c}, spent + k₀ ≤ o.budget → B + k₀ ≤ o.budget → EntriesOK g o n → Hyp g o (n+1) spent B k₀ Γ →
    AtPC g.src.wordWidth D a₁ t fs → AtPC g.src.wordWidth D b₁ u gs → Suffix g o (n+1) ξ D fs gs → Valid ξ t.tid D a₁.1.facts →
    Pick g o (Good g o n) ξ s z t u c → Win g o (Grade g o n) spent B ξ s z c) : Bounded g Γ a₁ b₁ k₀ := by
  intro o n spent B hl hr entries hyp
  induction n with
  | zero => exact liftSat zeroSat (step hl hr entries hyp)
  | succ n ih => exact liftSat (ih entries.down hyp.down) (step hl hr entries hyp)

open StructOpt (stripFeat width evalEq readSize movesEq stamps stampsPC)
abbrev Reads (x y : Point) := StructOpt.Reads x.toPoint y.toPoint
abbrev testReads (x y : Point) := StructOpt.testReads x.toPoint y.toPoint

theorem bindReal {vs} (h : Real ww D x t fs) (len : ds.length = vs.length) :
    Real ww (D.sets vs) (many x ds)
      {t with regs := Output.writes t.regs ds vs,deps := Output.clear t.deps ds} fs := by
  unfold Real; rw [manyReal]; exact h.bind len

theorem returnedReal {vs : List RawVal} (h : Real ww D x t fs) (src : RegDep t.acqView)
    (len : ds.length = vs.length) (len' : ds.length = rs.length) :
    Real ww (D.bind vs (rs.map src.get)) (many x ds)
      {t with regs := Output.writes t.regs ds vs,deps := Output.returned src t.deps ds rs} fs := by
  unfold Real; rw [manyReal]; exact h.returned src len len'

structure Both (g : World) (o : Options) (n : Nat) (ξ : Snap) (x y : Point) (t u : ThreadState) : Prop where
  tid : t.tid = u.tid
  done : t.completed = u.completed
  joined : t.joined = u.joined
  real : ∃ D fs gs, Real g.src.wordWidth D x t fs ∧ Real g.src.wordWidth D y u gs ∧ Valid ξ t.tid D x.facts ∧ Suffix g o n ξ D fs gs

structure Along (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point) (t u : ThreadState)
    : Prop extends Both g o n ξ x y t u where
  left : t.expr = e
  right : u.expr = f

variable {v w : ThreadState} {ds' : List Nat}

theorem Along.pc (h : Along g o n ξ e f x y t u) (i j) :
    Along g o n ξ i j x y {t with expr := i} {u with expr := j} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,D,_,_,a.pc _,b.pc _,val,suf⟩,rfl,rfl⟩

theorem Along.view (h : Along g o n ξ e f x y t u) : t.curView = u.curView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.cv.trans b.cv.symm

theorem Along.acq (h : Along g o n ξ e f x y t u) : t.acqView = u.acqView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.av.trans b.av.symm

theorem Along.rel (h : Along g o n ξ e f x y t u) : t.relView = u.relView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact a.rv.trans b.rv.symm

theorem Along.read (h : Along g o n ξ e f x y t u) (r : Reads x y rs ss) :
    rs.mapM t.regs.find? = ss.mapM u.regs.find? := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact r.same a b

theorem Along.deps (h : Along g o n ξ e f x y t u) (r : Reads x y rs ss) :
    rs.map t.deps.get = ss.map u.deps.get := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  obtain ⟨_,l,r⟩ := r
  exact (a.deps.read l).trans (b.deps.read r).symm

theorem Along.get (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.regs.find? i = u.regs.find? j := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real; exact (r.uncons a b).1

theorem Along.dependency (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.deps.get i = u.deps.get j := (List.cons.inj (h.deps r)).1

theorem Along.eff (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.effView i = u.effView j := by rw [ThreadState.effView,ThreadState.effView,h.view,h.dependency r]

theorem Along.ptr (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.ptr i = u.ptr j := by rw [ThreadState.ptr,ThreadState.ptr,h.get r]

theorem Along.word (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.word i = u.word j := by rw [ThreadState.word,ThreadState.word,h.get r]

theorem Along.nat (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) :
    t.nat i = u.nat j := by rw [ThreadState.nat,ThreadState.nat,h.word r]

theorem Along.addr (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) (raw) :
    Conc.address raw t i = Conc.address raw u j := by unfold Conc.address; rw [h.ptr r]

theorem Along.acquire (h : Along g o n ξ e f x y t u) (v) :
    Along g o n ξ e f x y (t.acquire v) (u.acquire v) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.acquire v,b.acquire v,val,
    suf.grow (View.left _ _) rfl suf.1⟩,h.left,h.right⟩

theorem Along.stores (h : Along g o n ξ e f x y t u) : t.storeView = u.storeView := by
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  exact a.sv.trans b.sv.symm

theorem Along.advance (h : Along g o n ξ e f x y t u) (v) :
    Along g o n ξ e f x y (t.advance v) (u.advance v) := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := (h.acquire v).real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv.join v,sv := D.sv,rv := D.rv},_,_,
    ⟨a.id,a.regs,a.deps,congrArg (·.join v) a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,congrArg (·.join v) b.cv,b.av,b.rv,b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem Along.wrote (h : Along g o n ξ e f x y t u) (v) :
    Along g o n ξ e f x y (t.wrote v) (u.wrote v) := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := (h.advance v).real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv,sv := D.sv.join v,rv := D.rv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,a.rv,congrArg (·.join v) a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,b.rv,congrArg (·.join v) b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem Along.releaseStores (h : Along g o n ξ e f x y t u) :
    Along g o n ξ e f x y {t with relView := t.relView.join t.storeView} {u with relView := u.relView.join u.storeView} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,{D with cv := D.cv,sv := D.sv,rv := D.rv.join D.sv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,(by have eq := congr (congrArg View.join a.rv) a.sv; exact eq),a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,(by have eq := congr (congrArg View.join b.rv) b.sv; exact eq),b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem Along.set (h : Along g o n ξ e f x y t u) (d d' v) :
    Along g o n ξ e f (x.write d) (y.write d') (t.set d v) (u.set d' v) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.set _ _,b.set _ _,val.raise _ _,suf⟩,h.left,h.right⟩

theorem Along.number (h : Along g o n ξ e f x y t u) (d d' v) :
    Along g o n ξ e f (x.write d) (y.write d') (t.number d v) (u.number d' v) :=
  h.set _ _ _

theorem Along.derive (h : Along g o n ξ e f x y t u) (d d' v) (eq : t.deps.joinDeps rs = u.deps.joinDeps ss) :
    Along g o n ξ e f (x.write d) (y.write d') (t.derived d v rs) (u.derived d' v ss) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.derive _ _ _ eq,b.derive _ _ _ rfl,val.raise _ _,suf⟩,h.left,h.right⟩

theorem Along.bind (h : Along g o n ξ e f x y t u) (len : ds.length = ds'.length) (vs) :
    Runs (Along g o n ξ e f (many x ds) (many y ds')) (t.bindVals ds vs) (u.bindVals ds' vs) := by
  intro v hit
  have l : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := len.symm.trans l
  rw [Output.bindVals _ l] at hit
  cases hit
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨_,Output.bindVals _ l',⟨h.tid,h.done,h.joined,_,_,_,bindReal (x := x) a l,bindReal (x := y) b l',
    Valid.bind (x := x) val l (by rw [List.length_map]; exact l),
    suf.bind _ _⟩,h.left,h.right⟩

theorem Along.finish (h : Along g o n ξ e f x y t u)
    (sat : Satisfies g o n (x.clear,e) (y,f)) {v} : Post g o n ξ v t u := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  intro η arr
  exact sat.pair ⟨a,h.left⟩ ⟨b,h.right⟩ (suf.change arr.2.2.1) (val.stable arr.2.2.1)
    h.tid h.done h.joined

theorem along (p : Pick g o (Good g o n) ξ s z t u c)
    (a : AtPC g.src.wordWidth D (x,e) t fs) (b : AtPC g.src.wordWidth D (y,f) u gs) (suf : Suffix g o (n+1) ξ D fs gs) (val : Valid ξ t.tid D x.facts) :
    Along g o n ξ e f x y t u :=
  ⟨⟨p.tid.trans p.tid'.symm,p.left.1.trans p.right.1.symm,p.left.2.trans p.right.2.symm,
    _,_,_,a.toReal,b.toReal,val,suf.down⟩,a.pc,b.pc⟩

theorem Along.moves (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (len : ds.length = ds'.length) :
    Runs (Along g o n ξ e f (many x ds) (many y ds')) (t.moves ds rs) (u.moves ds' ss) := by
  intro v hit
  have l : ds.length = rs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := (len.symm.trans l).trans read.length
  have deps := h.deps read
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  have rlen := read.length
  obtain ⟨_,p,q⟩ := read
  have v₁ := a.regs.read p
  have v₂ := b.regs.read q
  rw [movesEq v₁ l] at hit
  cases hit
  have left := returnedReal (x := x) a t.deps (l.trans (readSize v₁)) l
  rw [deps] at left
  exact ⟨_,movesEq v₂ l',⟨h.tid,h.done,h.joined,_,_,_,left,
    returnedReal (x := y) b u.deps (l'.trans (readSize v₂)) l',Valid.bind (x := x) val (l.trans (readSize v₁))
      (by rw [List.length_map,← rlen]; exact l),suf.bind _ _⟩,h.left,h.right⟩

theorem Suffix.stamped (suf : Suffix g o n ξ D fs gs) (a i vs) :
    Suffix g o n ξ (D.stamped a i vs) fs gs := by
  induction vs generalizing D i with
  | nil => exact suf
  | cons v vs ih =>
    rw [Data.stamped]
    apply ih
    exact suf.grow (View.left _ _) rfl suf.1

theorem Valid.stamped {x : Point} {vs : List RawVal} (h : Valid ξ tid D x.facts) (a i)
    (len : ds.length = vs.length) : Valid ξ tid (D.stamped a i vs) (many x ds).facts := by
  induction ds generalizing D x vs i with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      rw [Data.stamped]
      apply ih (x := x.write d) _ _ (Nat.succ.inj len)
      exact h.raise _ _

theorem stampReal {vs : List RawVal} (h : Real ww D x t fs) (a i)
    (l : ds.length = vs.length) (d : RegDep t.acqView)
    (ok : ∀ k, k ∉ ds → d.get k = t.deps.get k) :
    Real ww (D.stamped a i vs) (many x ds)
      (stamps ds i a {t with regs := Output.writes t.regs ds vs, deps := d}) fs := by
  unfold Real; rw [manyReal]; exact h.stamped a i l d ok
theorem Along.stamp (h : Along g o n ξ e f x y t u) (l : ds.length = ds'.length)
    {vs} (len : ds.length = vs.length) (a) :
    Along g o n ξ e f (many x ds) (many y ds')
      (stamps ds 0 a {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds})
      (stamps ds' 0 a {u with regs := Output.writes u.regs ds' vs, deps := Output.clear u.deps ds'}) := by
  obtain ⟨D,_,_,p,q,val,suf⟩ := h.real
  have clear {av} (d : RegDep av) (ds : List Nat) (k) (m : k ∉ ds) :
      (Output.clear d ds).get k = d.get k := by
    induction ds generalizing d with
    | nil => rfl
    | cons r ds ih =>
      rw [Output.clear,List.foldl_cons]
      refine (ih (d.erase r) (fun h => m (.tail _ h))).trans ?_
      dsimp only [RegDep.erase,RegDep.get]
      rw [SortedMap.find?_erase_ne _ (show k ≠ r from fun e => m (e ▸ List.mem_cons_self))]
  have ⟨i,pc⟩ := stampsPC {t with regs := Output.writes t.regs ds vs, deps := Output.clear t.deps ds} ds 0 a
  have ⟨j,pc'⟩ := stampsPC {u with regs := Output.writes u.regs ds' vs, deps := Output.clear u.deps ds'} ds' 0 a
  exact ⟨⟨i.1.trans (h.tid.trans j.1.symm),i.2.1.trans (h.done.trans j.2.1.symm),
    i.2.2.trans (h.joined.trans j.2.2.symm),_,_,_,stampReal (x := x) p a 0 len _ (clear _ _),
    stampReal (x := y) q a 0 (l.symm.trans len) _ (clear _ _),by rw [i.1]; exact Valid.stamped (x := x) val a 0 len,suf.stamped _ _ _⟩,pc.trans h.left,pc'.trans h.right⟩

def Next (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (a b : Conc.Change) := Match (Good g o n ξ) a.1 b.1 ∧
  Along g o n ξ e f x y a.2.1 b.2.1 ∧ b.2.2 ≠ .stackOverflow ∧ observeAction a.2.2 = observeAction b.2.2

theorem doneStep {act act'} (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (ne : act' ≠ .stackOverflow) (obs : observeAction act = observeAction act' := by rfl) :
    Runs (Next g o n ξ e f x y) (some (s,t,act)) (some (z,u,act')) :=
  Runs.pure ⟨sh,h,ne,obs⟩


open MemOptConc.Replay (exec demand execEq stepChoice)
variable {i₁ i₂ : Instr} {x' y' : Point}
def Enable (g : World) (ft ft' : FuncTypes) (x y : Point) (i j : Instr) :=
  ∀ {o n ξ e f t u s z c}, Pick g o (Good g o n) ξ s z t u c → Along g o n ξ e f x y t u →
    g.left.get t.funcId = some ft → g.right.get u.funcId = some ft' →
    demand g.dst z u c j → demand g.src s t c i

def StepSim (g : World) (ft ft' : FuncTypes) (x y x' y' : Point) (i j : Instr) :=
  ∀ {o n ξ e f t u s z c}, Match (Good g o n ξ) s z → Along g o n ξ e f x y t u →
    Runs (Next g o n ξ e f x' y') (exec g.src ft o.mm (o.bound g.src.wordWidth) c s t i)
      (exec g.dst ft' o.mm o.limit c z u j)

theorem joinEq (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss) :
    t.deps.joinDeps rs = u.deps.joinDeps ss := by
  have eq := h.deps read
  clear read
  induction rs generalizing ss with
  | nil => cases ss <;> first | rfl | cases eq
  | cons r rs ih =>
    cases ss with
    | nil => cases eq
    | cons i ss => rw [RegDep.joinDeps,RegDep.joinDeps,(List.cons.inj eq).1,ih (List.cons.inj eq).2]

def Point.fresh (x : Point) (d : Nat) := (x.write d).add (.clean 0)

def clearedMany (x : Point) : List Nat → Point
  | [] => x
  | d::ds => clearedMany (x.fresh d) ds

theorem Along.fresh (h : Along g o n ξ e f x y t u) (d d' v) :
    Along g o n ξ e f (x.fresh d) (y.write d') (t.set d v) (u.set d' v) := by
  obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.set _ _,b.set _ _,(val.raise _ .empty).add rfl,suf⟩,h.left,h.right⟩

theorem Along.freshNat (h : Along g o n ξ e f x y t u) (d d' v) :
    Along g o n ξ e f (x.fresh d) (y.write d') (t.number d v) (u.number d' v) :=
  h.fresh _ _ _

theorem clearedReal (x : Point) (ds) : (clearedMany x ds).toPoint = StructOpt.many x.toPoint ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih => exact ih (x.fresh d)

theorem Valid.cleared {x : Point} {vs : List RawVal} (h : Valid ξ tid D x.facts)
    (len : ds.length = vs.length) : Valid ξ tid (D.sets vs) (clearedMany x ds).facts := by
  induction ds generalizing D x vs with
  | nil => cases vs <;> first | exact h | cases len
  | cons d ds ih =>
    cases vs with
    | nil => cases len
    | cons v vs =>
      exact ih (D := D.push v .empty) (x := x.fresh d) ((h.raise _ .empty).add rfl) (Nat.succ.inj len)

theorem Along.clearBind (h : Along g o n ξ e f x y t u) (len : ds.length = ds'.length) (vs) :
    Runs (Along g o n ξ e f (clearedMany x ds) (many y ds')) (t.bindVals ds vs) (u.bindVals ds' vs) := by
  intro v hit
  have l : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some hit; exact Nat.beq_eq.mp (passed gd)
  have l' := len.symm.trans l
  rw [Output.bindVals _ l] at hit
  cases hit
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  refine ⟨_,Output.bindVals _ l',⟨h.tid,h.done,h.joined,D.sets vs,_,_,?_,bindReal (x := y) b l',
    Valid.cleared (x := x) val l,suf.bind _ _⟩,h.left,h.right⟩
  unfold Real; rw [clearedReal]; exact a.bind l


def cleanArgs (x : Point) (rs : List Nat) := rs.all fun r =>
  match x.file.lookup r with
  | none => false
  | some i => decide (Fact.clean i ∈ x.facts)

def pureDest (x : Point) (rs : List Nat) (d : Nat) :=
  if cleanArgs x rs then (x.write d).add (.clean 0) else x.write d

theorem cleanDeps (a : Real ww D x t fs) (ok : Valid ξ t.tid D x.facts) (h : cleanArgs x rs = true) :
    t.deps.joinDeps rs = .empty := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp h
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i idx get
    have dep : D.dep idx = .empty := ok _ (of_decide_eq_true hit)
    rw [RegDep.joinDeps,ih rest,a.deps _ _ get,dep,View.join_empty]

theorem Along.pureDest (h : Along g o n ξ e f x y t u) (d d' v)
    (eq : t.deps.joinDeps rs = u.deps.joinDeps ss) :
    Along g o n ξ e f (pureDest x rs d) (y.write d') (t.derived d v rs) (u.derived d' v ss) := by
  unfold Replay.pureDest
  split
  · rename_i ok
    obtain ⟨_,_,_,a,b,val,suf⟩ := h.real
    have dep := cleanDeps (x := x) a val ok
    exact ⟨⟨h.tid,h.done,h.joined,_,_,_,a.derive _ _ _ dep,b.derive _ _ _ (eq.symm.trans dep),
      (val.raise _ .empty).add rfl,suf⟩,h.left,h.right⟩
  exact h.derive _ _ _ eq

theorem pureStep {op op' d d'} (read : Reads x y rs ss) (same : stripFeat op = stripFeat op')
    (ty : width ft op rs = width ft' op' ss) :
    StepSim g ft ft' x y (pureDest x rs d) (y.write d') (.pure op rs d) (.pure op' ss d') := by
  intro o n ξ e f t u s z c sh h
  obtain ⟨_,_,_,a,b,_⟩ := h.real
  dsimp only [exec]
  rw [← g.width,evalEq a b read same ty,sh.heap]
  apply Runs.same
  intro _
  exact doneStep sh (h.pureDest _ _ _ (joinEq h read)) (fun bad => nomatch bad)

theorem instrCorr (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (ad : Enable g ft ft' x y i₁ i₂) (sim : StepSim g ft ft' x y x' y' i₁ i₂)
    (tail : Corr g (unlock Γ) (x'.clear,e) (y',f)) : Corr g Γ (x,.step i₁ e) (y,.step i₂ f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := along pick ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have ok := (stepChoice hu.pc pick.ad.1 pick.dst pick.tid' pick.right).mp pick.ad
  apply pick.sync l r ((stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr
    (ad pick h l r ok))
  intro v w act tr
  rw [execEq ht.pc] at tr
  rw [execEq hu.pc]
  obtain ⟨⟨_,_,_⟩,run,sh,post,ne⟩ := sim pick.rel (h.pc e f) _ tr

  refine ⟨_,_,_,run,sh,?_,ne⟩
  have sat := later tail entries hyp (Nat.le_refl _) capL

  exact post.finish sat

open CertTransport (Logged)

abbrev TraceGo (g : World) (Γ : List Goal) := ∀ a b, Logged (Corr g Γ a b)
abbrev TraceRecur (g : World) := Bool → ∀ Γ, TraceGo g Γ

abbrev Go (g : World) (Γ : List Goal) := ∀ a b, Check (Corr g Γ a b)

@[inline] def plainGo (go : Go g Γ) : TraceGo g Γ := fun a b => .plain (go a b)

@[inline] def unaryGo (go : TraceGo g Γ) : TraceGo g Γ :=
  fun a b => (go a b).via .unary

def stepCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (x' y' : Point)
    (ad : Enable g ft ft' x y i₁ i₂) (sim : Check (StepSim g ft ft' x y x' y' i₁ i₂)) :
    Logged (Corr g Γ (x,.step i₁ e) (y,.step i₂ f)) :=
  (sim.along (go (x'.clear,e) (y',f))).implies fun h => instrCorr lt rt ad h.1 h.2

@[inline] def stepCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) (x' y' : Point)
    (ad : Enable g ft ft' x y i₁ i₂) (sim : Check (StepSim g ft ft' x y x' y' i₁ i₂)) :
    Check (Corr g Γ (x,.step i₁ e) (y,.step i₂ f)) :=
  (stepCheckLog (plainGo go) lt rt e f x' y' ad sim).toCheck

theorem Satisfies.restrict {m} (sat : Satisfies g o n a₁ b₁) (le : m ≤ n) : Satisfies g o m a₁ b₁ :=
  fun {_} h => sat (Nat.le_trans h le)

open StructOpt (livePairs slotRead slotBytes clearGrow constStamp
  elem eitherTrue atomicWidth noop noopEq mapSame apart apartOK)
variable {R : Pairing} {s' : ConcState}
theorem Along.release (h : Along g o n ξ e f x y t u) :
    Along g o n ξ e f x y {t with relView := t.curView} {u with relView := u.curView} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  exact ⟨⟨h.tid,h.done,h.joined,{D with rv := D.cv},_,_,
    ⟨a.id,a.regs,a.deps,a.cv,a.av,a.cv,a.sv,a.jumps,a.loop,a.hw,a.frames.grow rfl rfl (View.refl _),a.flat,a.used⟩,
    ⟨b.id,b.regs,b.deps,b.cv,b.av,b.cv,b.sv,b.jumps,b.loop,b.hw,b.frames.grow rfl rfl (View.refl _),b.flat,b.used⟩,
    val,suf⟩,h.left,h.right⟩

theorem barrier (sh : Match R s s') (h : Along g o n ξ e f x y t u) (kind) :
    Match R (Conc.barrier s t kind).1 (Conc.barrier s' u kind).1 ∧
    Along g o n ξ e f x y (Conc.barrier s t kind).2 (Conc.barrier s' u kind).2 := by
  let v := if Verify.gaining kind then t.advance t.acqView else t
  let w := if Verify.gaining kind then u.advance u.acqView else u
  have mid : Along g o n ξ e f x y v w := by
    unfold v w
    rw [h.acq]
    split
    · exact h.advance _
    exact h
  have glob : Match R
      {s with threads := broadcast (live s.threads.entries) v.curView s.threads}
      {s' with threads := broadcast (live s'.threads.entries) w.curView s'.threads} ∧
      Along g o n ξ e f x y
        {v.advance (combined (live s.threads.entries) v.curView) with
          relView := (v.advance (combined (live s.threads.entries) v.curView)).curView}
        {w.advance (combined (live s'.threads.entries) w.curView) with
          relView := (w.advance (combined (live s'.threads.entries) w.curView)).curView} := by
    rw [mid.view,(livePairs sh).combine]
    exact ⟨(livePairs sh).send _ sh,(mid.advance _).release⟩
  have seq {g₁ g' : ViewHeap} (he : g₁ = g') :
      Match R {s with heap := {g₁ with scFenceView := (v.advance g₁.scFenceView).curView}}
        {s' with heap := {g' with scFenceView := (w.advance g'.scFenceView).curView}} ∧
      Along g o n ξ e f x y
        {v.advance g₁.scFenceView with relView := (v.advance g₁.scFenceView).curView}
        {w.advance g'.scFenceView with relView := (w.advance g'.scFenceView).curView} := by
    subst g'
    refine ⟨?_,(mid.advance _).release⟩
    rw [(mid.advance g₁.scFenceView).view]
    exact sh.memory _
  cases kind <;> first | exact glob | exact ⟨sh,mid⟩ | skip
  rename_i ord _
  cases ord <;> first | exact ⟨sh,mid⟩ | exact ⟨sh,mid.release⟩ | exact seq sh.heap | exact ⟨sh,mid.releaseStores⟩

theorem Along.pick (h : Along g o n ξ e f x y t u) (r : Reads x y [i] [j]) (heap k ts ord) :
    Conc.pick heap t i k ts ord = Conc.pick heap u j k ts ord := by
  unfold Conc.pick
  rw [h.ptr r,h.eff r]

def Observed (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (a b : ConcState × ThreadState) :=
  Match (Good g o n ξ) a.1 b.1 ∧ Along g o n ξ e f x y a.2 b.2

theorem observeEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (_r : Reads x y [i] [j]) (len : ds.length = ds'.length) (ord msg vs) :
    Runs (Observed g o n ξ e f (many x ds) (many y ds')) (Conc.observe s t i ord msg ds vs)
      (Conc.observe z u j ord msg ds' vs) := by
  unfold Conc.observe
  let a := msg.stamp
  have mid := h.advance a
  intro out run
  obtain ⟨v,bind,run⟩ := option_bind_some run
  have size : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some bind; exact Nat.beq_eq.mp (passed gd)
  have size' := len.symm.trans size
  obtain ⟨w,bind',post⟩ := mid.bind len vs v bind
  dsimp only
  unfold a at bind'
  rw [bind',Simulation.someBind]
  cases ord <;> cases run
  all_goals first
    | exact ⟨_,rfl,sh,post.advance _⟩
    | skip
  case seqCst =>
    rw [sh.heap]
    refine ⟨_,rfl,?_,post.advance _⟩
    exact sh.memory _
  all_goals
    rw [Output.bindVals _ size] at bind
    rw [Output.bindVals _ size'] at bind'
    cases bind; cases bind'
    refine ⟨_,rfl,sh,?_⟩
    dsimp only [ThreadState.acquire]
    rw [clearGrow,clearGrow,constStamp _ _ _ 0,constStamp _ _ _ 0]
    exact (mid.acquire _).stamp len size _

def Published (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (a b : ConcState × ThreadState × MemMsg) :=
  Match (Good g o n ξ) a.1 b.1 ∧ Along g o n ξ e f x y a.2.1 b.2.1

theorem publishEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (r : Reads x y [i] [j]) (ord bs) :
    Runs (Published g o n ξ e f x y) (Conc.publish s t i ord bs) (Conc.publish z u j ord bs) := by
  unfold Conc.publish
  rw [h.ptr r,sh.heap,h.tid]
  apply Runs.same; rintro ⟨l,off⟩
  apply Runs.same; intro ph
  let sc := decide (ord = SyncOrder.seqCst)
  let v := if sc then t.advance z.heap.scFenceView else t
  let w := if sc then u.advance z.heap.scFenceView else u
  have mid : Along g o n ξ e f x y v w := by
    unfold v w; split
    · exact h.advance _
    exact h
  have cur := mid.view
  have rel := mid.rel
  unfold v w sc at cur rel
  dsimp only
  rw [cur,rel]
  split
  · apply Runs.same
    rintro ⟨_,_⟩
    exact Runs.pure ⟨sh.memory _,mid.wrote _⟩
  exact Runs.fail

/-! ## Heap access and hardware stack accounting -/

theorem loadEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (ty : elem ft i = elem ft' j) (len : ds.length = ds'.length) :
    Runs (Next g o n ξ e f (many x ds) (many y ds')) (Conc.load g.src.wordWidth ft s t i ds)
      (Conc.load g.src.wordWidth ft' z u j ds') := by
  unfold Conc.load
  rw [h.ptr read,sh.heap,h.eff read,h.dependency read]
  unfold elem at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty <;> try cases ty
  rename_i v; cases v <;> cases ty
  dsimp only [Simulation.someBind]
  apply Runs.same
  rintro ⟨l,r⟩
  apply Runs.same; intro _
  apply Runs.same; intro _
  apply Runs.same; intro vs
  intro out run
  obtain ⟨v,bind,run⟩ := option_bind_some run
  have size : ds.length = vs.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some bind; exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ size] at bind
  cases bind; cases run
  rw [Output.bindVals _ (len.symm.trans size)]
  exact ⟨_,rfl,sh,h.stamp len size (fun k =>
    let off := slotByteOff g.src.wordWidth r k
    let init := (z.heap.sliceInit.find? (l,off)).getD .empty
    let origin := ((z.heap.fieldOrigins.lookupSlot g.src.wordWidth l r k).map SlotOrigin.originView).getD .empty
    ((u.deps.get j).join init).join origin),(fun bad => nomatch bad),rfl⟩

theorem storeEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (delta bs) :
    Runs (Next g o n ξ e f x y) (Conc.store s t i delta bs) (Conc.store z u j delta bs) := by
  unfold Conc.store
  rw [h.ptr read,h.tid,sh.heap]
  apply Runs.same; rintro ⟨_,_⟩
  apply Runs.same; rintro ⟨_,_⟩
  exact doneStep (sh.memory _) (h.wrote _) (fun bad => nomatch bad)

theorem writeEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (ty : elem ft i = elem ft' j) (vals : Reads x y rs ss) :
    Runs (Next g o n ξ e f x y) (do
      let .ptr ty .. ← ft.valTy i | none
      Conc.store s t i 0 (← Conc.encode g.src.wordWidth s.heap.raw ty (← rs.mapM t.regs.find?))) (do
      let .ptr ty .. ← ft'.valTy j | none
      Conc.store z u j 0 (← Conc.encode g.src.wordWidth z.heap.raw ty (← ss.mapM u.regs.find?))) := by
  rw [h.read vals,sh.heap]
  unfold elem at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty <;> try cases ty
  rename_i v; cases v <;> cases ty
  dsimp only [Simulation.someBind]
  apply Runs.same; intro _
  apply Runs.same; intro _
  exact storeEq sh h read _ _

theorem Along.foldSet (h : Along g o n ξ e f x y t u) (len : ds.length = ds'.length) (v) :
    Along g o n ξ e f (many x ds) (many y ds')
      (ds.foldl (fun t d => t.set d v) t) (ds'.foldl (fun t d => t.set d v) u) := by
  induction ds generalizing ds' x y t u with
  | nil => cases ds' <;> first | exact h | cases len
  | cons d ds ih =>
    cases ds' with
    | nil => cases len
    | cons d' ds' => exact ih (ds' := ds') (y := y.write d') (u := u.set d' v) (h.set d d' v) (Nat.succ.inj len)

theorem Along.unpack {zs zs' : List Nat} (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (len : ds.length = ds'.length) (zero : zs.length = zs'.length) :
    Runs (Along g o n ξ e f (many (many x ds) zs) (many (many y ds') zs'))
      (t.unpack rs ds zs) (u.unpack ss ds' zs') := by
  unfold ThreadState.unpack
  rw [len]
  apply Runs.thenRun (h.moves (read.take _) len)
  intro _ _ mid
  exact Runs.pure (mid.foldSet zero _)

theorem Along.move (h : Along g o n ξ e f x y t u) (read : Reads x y [i] [j]) (d d') :
    Runs (Along g o n ξ e f (x.write d) (y.write d')) (t.moves [d] [i]) (u.moves [d'] [j]) :=
  h.moves (ds := [d]) (ds' := [d']) read rfl

theorem Along.split (h : Along g o n ξ e f x y t u) (a b d a' b' d' i k) :
    Along g o n ξ e f (many x [a,b,d]) (many y [a',b',d'])
      (t.splitIndex a b d i k) (u.splitIndex a' b' d' i k) :=
  ((h.number a a' _).set b b' _).number d d' _

theorem Along.field (h : Along g o n ξ e f x y t u) (a b d d' l r fld)
    (eq : t.deps.get i = u.deps.get j) :
    Along g o n ξ e f (many x [a,b]) (many y [d,d'])
      (t.field l r i a b fld) (u.field l r j d d' fld) :=
  (h.derive a d _ (rs := [i]) (ss := [j]) (by dsimp only [RegDep.joinDeps]; rw [eq])).set b d' _

def Point.depth (x : Point) (k : Nat) := {x with toPoint := x.toPoint.depth k}
def Point.push (x : Point) := x.depth (x.scope.hwDepth+1)
def Point.pop (x : Point) := x.depth (x.scope.hwDepth-1)

theorem Along.push (h : Along g o n ξ e f x y t u) (l k) (room : u.stackUsed+k ≤ o.limit) :
    Along g o n ξ e f x.push y.push
      {t with hwStack := (l,k)::t.hwStack,stackUsed := t.stackUsed+k}
      {u with hwStack := (l,k)::u.hwStack,stackUsed := u.stackUsed+k} := by
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  refine ⟨⟨h.tid,h.done,h.joined,_,_,_,a.push _ _,b.push _ _,
    val,suf.grow (View.refl _) rfl ?_⟩,h.left,h.right⟩
  rw [b.used] at room
  change D.base + (StructOpt.hwStackBytes D.hw+k) ≤ _
  rw [← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) room

theorem popEq (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (read : Reads x y [i] [j]) (depth : 0 < y.scope.hwDepth) :
    Runs (Next g o n ξ e f x.pop y.pop) (Conc.free s t i true) (Conc.free z u j true) := by
  unfold Conc.free
  rw [h.ptr read,sh.heap]
  apply Runs.same
  rintro ⟨_,_|_⟩
  case succ => exact Runs.fail
  iterate 3 (apply Runs.same; intro _)
  obtain ⟨D,_,_,a,b,val,suf⟩ := h.real
  have l := a.flat
  have r := b.flat
  cases eq : t.hwStack with
  | nil => exact Runs.fail
  | cons p xs =>
    obtain ⟨k,v⟩ := p
    rw [eq] at l
    cases eq' : u.hwStack with
    | nil => rw [← b.hw,eq'] at depth; cases depth
    | cons p ys =>
      rw [eq'] at r
      cases (List.cons.inj (l.trans r.symm)).1
      dsimp only
      apply Runs.same
      intro _
      refine doneStep (sh.memory _) ⟨⟨h.tid,h.done,h.joined,_,_,_,a.pop eq,b.pop eq',
        val,suf.grow (View.refl _) rfl ?_⟩,h.left,h.right⟩ (fun bad => nomatch bad)
      apply Nat.le_trans _ suf.1
      change D.base + StructOpt.hwStackBytes D.hw.tail ≤ D.base + StructOpt.hwStackBytes D.hw
      rw [← l]; exact Nat.add_le_add_left (Nat.le_add_right ..) _

def stackDest (x : Point) (a b d : Nat) := clearedMany x [a,b,d]

theorem Along.stack (h : Along g o n ξ e f x y t u) (a b d a' b' d' l k) :
    Along g o n ξ e f (stackDest x a b d) (many y [a',b',d'])
      (((t.number a k).set b (.ptr l 0)).set d .zeroSlot)
      (((u.number a' k).set b' (.ptr l 0)).set d' .zeroSlot) :=
  ((h.freshNat a a' _).fresh b b' _).fresh d d' _

theorem Along.alloc (h : Along g o n ξ e f x y t u) (a b d a' b' d' l k) :
    Along g o n ξ e f (many x [a,b,d]) (many y [a',b',d'])
      (((t.number a k).set b (.ptr l 0)).set d .zeroSlot)
      (((u.number a' k).set b' (.ptr l 0)).set d' .zeroSlot) :=
  ((h.number a a' _).set b b' _).set d d' _

theorem pushCorr {k al cell lo hi st a b d top ot fr m cell' lo' hi' st' a' b' d' top' ot' fr' m'}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (xs : x.stack.length * callFrameOverhead g.src.wordWidth ≤ inlineStackOverhead g.src.wordWidth) (ys : y.stack = [])
    (tail : Corr g (unlock Γ) ((stackDest x a b d).push.clear,e) ((many y [a',b',d']).push,f)) :
    Corr g Γ (x,.step (.mem (.pushStack k al cell lo hi st a b d top ot fr m)) e)
      (y,.step (.mem (.pushStack k al cell' lo' hi' st' a' b' d' top' ot' fr' m')) f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := along pick ht hu suf valid
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have ok := (stepChoice hu.pc pick.ad.1 pick.dst pick.tid' pick.right).mp pick.ad
  have ad : AdmissibleChoice g.src s c := by
    apply (stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr
    dsimp only [demand]; rw [pick.rel.heap,g.width]; exact ok
  let addr := c.allocAddr.getD (paddedStackBytes z.nextAddr al)
  let over := fun (used lim : Nat) => (used + paddedStackBytes k al > lim || addr+k ≥ g.src.wordWidth.maxAddr)
  have size := hu.toReal.size ys
  have used : t.stackUsed = u.stackUsed + x.stack.length * callFrameOverhead g.src.wordWidth := by
    rw [size]; exact ht.used
  by_cases hit : over u.stackUsed o.limit = true
  · apply pick.overflow l r ad
    · intro small
      have eq : over t.stackUsed (o.bound g.src.wordWidth) = true := by
        unfold over at hit ⊢
        rw [Options.bound,small,ite_eq_right (by decide : ¬ false = true),used,Nat.add_right_comm]
        rcases eitherTrue.mp hit with a | b
        · exact eitherTrue.mpr (.inl (decide_eq_true
            (Nat.lt_of_lt_of_le (of_decide_eq_true a) (Nat.le_add_right ..))))
        exact eitherTrue.mpr (.inr b)
      rw [execEq ht.pc]
      dsimp only [exec,Conc.memory]
      rw [pick.rel.nextAddr,ite_eq_left eq,← pick.rel.nextAddr]; exact ⟨_,rfl⟩
    intro _
    rw [execEq hu.pc]
    dsimp only [exec,Conc.memory]
    rw [← g.width,ite_eq_left hit]; exact ⟨_,rfl⟩
  have room : u.stackUsed + paddedStackBytes k al ≤ o.limit :=
    Nat.le_of_not_gt (fun gt => hit (eitherTrue.mpr (.inl (decide_eq_true gt))))
  by_cases left : over t.stackUsed (o.bound g.src.wordWidth) = true
  · apply pick.overflow l r ad
    · intro _
      rw [execEq ht.pc]
      dsimp only [exec,Conc.memory]
      rw [pick.rel.nextAddr,ite_eq_left left,← pick.rel.nextAddr]; exact ⟨_,rfl⟩
    intro large
    rcases eitherTrue.mp left with a | b
    · have le : t.stackUsed + paddedStackBytes k al ≤ (o.bound g.src.wordWidth) := by
        rw [used,Nat.add_right_comm,Options.bound,ite_eq_left large]
        exact Nat.add_le_add room xs
      exact False.elim (Nat.not_lt_of_ge le (of_decide_eq_true a))
    exact False.elim (hit (eitherTrue.mpr (.inr b)))
  apply pick.sync l r ad
  intro v w act tr
  rw [execEq ht.pc] at tr
  rw [execEq hu.pc]
  dsimp only [exec,Conc.memory] at tr ⊢
  rw [pick.rel.nextAddr,ite_eq_right left,Conc.allocate,pick.rel.heap,pick.rel.nextAddr] at tr
  rw [← g.width,ite_eq_right hit,Conc.allocate]
  obtain ⟨⟨loc,heap⟩,get,tr⟩ := option_bind_some tr
  cases tr
  rw [get]
  exact ⟨_,_,_,rfl,pick.rel.alloc _ _,
    (((h.pc e f).stack a b d a' b' d' loc k).push loc _ room).finish (later tail entries hyp (Nat.le_refl _) capL),
    (fun bad => nomatch bad),rfl⟩
def checkGhostLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : GhostOp) → Logged (Corr g Γ (x,.step (.ghost i) e) (y,.step (.ghost j) f))
  | .castPosVal d _ i _, .castPosVal d' _ i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .castMem _ d i .., .castMem _ d' i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .uncastMem d i _, .uncastMem d' i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .deposit d _ i .., .deposit d' _ i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        rw [h.ptr r1]
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .alignStep d .., .alignStep d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        exact doneStep sh (h.set d d' _) (fun bad => nomatch bad)))
  | .alignWeaken d .., .alignWeaken d' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.ghost]
        exact doneStep sh (h.set d d' _) (fun bad => nomatch bad)))
  | .promoteAtomic i _ _ _ a, .promoteAtomic i' _ _ _ a' =>
    if ok : atomicWidth g.src.wordWidth ft a = atomicWidth g.src.wordWidth ft' a' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.ghost]
          unfold atomicWidth at ok
          cases l : ft.capTy a <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          cases r : ft'.capTy a' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          dsimp only [Simulation.someBind] at ok ⊢
          have eq := Option.some.inj ok
          rw [← g.width,eq,h.ptr r1,sh.heap,h.addr r1,h.view,h.tid]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          apply Runs.same; intro _
          split
          · apply Runs.same; rintro ⟨_,_,_⟩
            exact doneStep (sh.memory _) (h.wrote _) (fun bad => nomatch bad)
          exact Runs.fail))
    else .reject
  | .demoteAtomic i _ a .., .demoteAtomic i' _ a' .. =>
    if ok : atomicWidth g.src.wordWidth ft a = atomicWidth g.src.wordWidth ft' a' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.ghost]
          unfold atomicWidth at ok
          cases l : ft.capTy a <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          cases r : ft'.capTy a' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          dsimp only [Simulation.someBind] at ok ⊢
          have eq := Option.some.inj ok
          rw [← g.width,eq,h.ptr r1,sh.heap]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
    else .reject
  | a,b =>
    if ok : noop a = true ∧ noop b = true then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial) (accept (by
        intro o n ξ e f t u s z c sh h
        rw [exec,exec,noopEq g.src.wordWidth ok.1,noopEq g.dst.wordWidth ok.2]
        exact doneStep sh h (fun bad => nomatch bad)))
    else .reject

@[inline] def checkGhost (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : GhostOp) → Check (Corr g Γ (x,.step (.ghost i) e) (y,.step (.ghost j) f)) :=
  fun i j => (checkGhostLog (plainGo go) lt rt e f i j).toCheck

/-! ## Pack construction and elimination -/

def packed (x : Point) (slots vs : List Nat) (tag : Option Nat) :=
  let y := many (many x (slots.take vs.length)) (slots.drop vs.length)
  tag.elim y (fun d => y.write d)

theorem casEnable {ty weak succ fail scope scope' one one' des des' ok ok' cap sync tgt feat pack
    cap' sync' tgt' feat' pack'} (r : Reads x y [i] [j]) (args : Reads x y rs ss)
    (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) :
    Enable g ft ft' x y
      (.effect (.atomicCas ty weak succ fail scope i one rs des ds ok cap sync tgt feat pack))
      (.effect (.atomicCas ty weak succ fail scope' j one' ss des' ds' ok' cap' sync' tgt' feat' pack')) := by
  intro o n ξ e f t u s z c p h lt rt ad
  rcases ad with zero | ⟨m,get,test⟩
  · exact .inl zero
  refine .inr ⟨m,by rw [p.rel.heap,g.width,h.pick r]; exact get,?_⟩
  intro ts ft₀ old vs col lookup read vals
  cases col.symm.trans p.col
  cases lookup.symm.trans lt
  rw [p.rel.heap,slotRead g.src.wordWidth eq,g.width] at read
  rw [h.read args] at vals
  rw [p.rel.heap,h.eff r,g.width]
  exact test _ _ old vs p.col' rt read vals

theorem preserved (r : Reads x y [i] [j]) (len : ds.length = ds'.length)
    (l : i ∉ ds) (b : j ∉ ds') : Reads (many x ds) (many y ds') [i] [j] := by
  unfold Reads; rw [manyReal,manyReal]; exact r.preserve len l b

theorem casEq {ty exp des exp' des'} (sh : Match (Good g o n ξ) s z) (h : Along g o n ξ e f x y t u)
    (r : Reads x y [i] [j]) (args : Reads x y exp exp') (vals : Reads x y des des')
    (eq : Conc.atomSlots ft i ty = Conc.atomSlots ft' j ty) (len : ds.length = ds'.length)
    (l : i ∉ ds) (b : j ∉ ds') (c weak succ fail a a') :
    Runs (Next g o n ξ e f ((many x ds).write a) ((many y ds').write a'))
      (Conc.cas g.src.wordWidth ft c s t ty weak succ fail i exp des ds a)
      (Conc.cas g.src.wordWidth ft' c z u ty weak succ fail j exp' des' ds' a') := by
  unfold Conc.cas
  rw [h.ptr r,sh.heap,h.read args,h.read vals,h.eff r]
  apply Runs.same; rintro ⟨_,_⟩
  dsimp only
  rw [h.pick r]
  apply Runs.same; intro m
  rw [slotRead g.src.wordWidth eq]
  iterate 3 (apply Runs.same; intro _)
  apply Runs.thenRun (observeEq sh h r len _ _ _)
  rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
  dsimp only at next mid ⊢
  split
  · exact doneStep next (mid.number _ _ _) (fun bad => nomatch bad)
  rw [next.heap]
  apply Runs.same; intro _
  apply Runs.same; intro _
  rw [slotBytes g.src.wordWidth eq]
  apply Runs.same; intro _
  apply Runs.thenRun (publishEq next mid (preserved r len l b) _ _)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
  exact doneStep post (done.number _ _ _) (fun bad => nomatch bad)

/-! ## Effect validation -/

def checkEffectLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : EffectOp) → Logged (Corr g Γ (x,.step (.effect i) e) (y,.step (.effect j) f))
  | .ioEmit i _, .ioEmit i' _ =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        rw [h.word r1,sh.heap,h.tid]
        apply Runs.same; intro _
        exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
  | .mmioLoad d width i _, .mmioLoad d' width' i' _ =>
    if ok : width = width' then
      stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.word r1,sh.heap,h.tid]
          apply Runs.same; intro _
          exact doneStep (sh.memory _) (h.set d d' _) (fun bad => nomatch bad)))
    else .reject
  | .mmioStore width i j _, .mmioStore width' i' j' _ =>
    if ok : width = width' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.word r1,h.word r2,sh.heap,h.tid]
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
    else .reject
  | .cpuRelax _, .cpuRelax _ =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        exact doneStep sh h (fun bad => nomatch bad)))
  | .atomicWaitEq width i .., .atomicWaitEq width' i' .. =>
    if ok : width = width' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.ptr r1,sh.heap]
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh h (fun bad => nomatch bad)))
    else .reject
  | .fence kind _ rs ds, .fence kind' _ rs' ds' =>
    if ok : kind = kind' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (clearedMany x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y rs rs').implies (by
          intro r1
          obtain ⟨rfl,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          have same : rs.isEmpty = rs'.isEmpty := by
            have l := r1.length
            cases rs <;> cases rs' <;> first | rfl | cases l
          rw [same,h.read r1]
          apply Runs.same; intro _
          obtain ⟨next,mid⟩ := barrier sh h kind
          apply Runs.same; intro _
          apply Runs.thenRun (mid.clearBind h2 _)
          intro _ _ post
          exact doneStep next post (fun bad => nomatch bad)))
    else .reject
  | .atomicStore ty ord _ i _ vs .., .atomicStore ty' ord' _ i' _ vs' .. =>
    if ok : ty = ty' ∧ ord = ord' ∧ Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,rfl,h3⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [h.read r2,sh.heap]
          apply Runs.same; intro _
          rw [← g.width,slotBytes g.src.wordWidth h3]
          apply Runs.same; intro _
          apply Runs.thenRun (publishEq sh h r1 _ _)
          rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,mid⟩
          exact doneStep post mid (fun bad => nomatch bad)))
    else .reject
  | .atomicRmw op width ord _ i _ j d .., .atomicRmw op' width' ord' _ i' _ j' d' .. =>
    if ok : op = op' ∧ width = width' ∧ ord = ord' ∧ d.toList.length = d'.toList.length ∧ apart i d.toList ∧ apart i' d'.toList then
      stepCheckLog go lt rt e f (many x d.toList) (many y d'.toList) (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,rfl,rfl,h4,h5,h6⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [sh.heap,h.pick r1,h.word r2]
          apply Runs.same; intro msg
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          rw [mapSame h4]
          apply Runs.thenRun (observeEq sh h r1 h4 _ _ _)
          rintro ⟨_,_⟩ ⟨_,_⟩ ⟨next,mid⟩
          apply Runs.thenRun (publishEq next mid (preserved r1 h4 (apartOK h5) (apartOK h6)) _ _)
          rintro ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨post,done⟩
          exact doneStep post done (fun bad => nomatch bad)))
    else .reject
  | .atomicLoad ty ord _ i _ _ _ _ _ ds _, .atomicLoad ty' ord' _ i' _ _ _ _ _ ds' _ =>
    if ok : ty = ty' ∧ ord = ord' ∧ ds.length = ds'.length ∧
        Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty then
      ((testReads x y [i] [i']).along (go ((many x ds).clear,e) (many y ds',f))).implies (by
        rintro ⟨r,tail⟩
        obtain ⟨rfl,rfl,len,eq⟩ := ok
        refine instrCorr lt rt ?_ ?_ tail
        · intro o n ξ e f t u s z c p h _ _ ad
          dsimp only [demand] at ad ⊢
          rw [p.rel.heap,g.width,h.pick r]; exact ad
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.effect]
        rw [← g.width,sh.heap,h.pick r]
        apply Runs.same; intro m
        rw [slotRead g.src.wordWidth eq]
        apply Runs.same; intro _
        apply Runs.thenRun (observeEq sh h r len _ _ _)
        rintro ⟨_,_⟩ ⟨_,_⟩ ⟨post,mid⟩
        exact doneStep post mid (fun bad => nomatch bad))
    else .reject
  | .atomicCas ty weak succ fail _ i _ exp des ds a .., .atomicCas ty' weak' succ' fail' _ i' _ exp' des' ds' a' .. =>
    if ok : ty = ty' ∧ weak = weak' ∧ succ = succ' ∧ fail = fail' ∧
        Conc.atomSlots ft i ty = Conc.atomSlots ft' i' ty ∧ ds.length = ds'.length ∧ apart i ds ∧ apart i' ds' then
      ((testReads x y [i] [i']).along ((testReads x y exp exp').along ((testReads x y des des').along
        (go (((many x ds).write a).clear,e) ((many y ds').write a',f))))).implies (by
          obtain ⟨rfl,rfl,rfl,rfl,eq,len,l,b⟩ := ok
          rintro ⟨r,vals,rest,tail⟩
          refine instrCorr lt rt (casEnable r vals eq) ?_ tail
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.effect]
          rw [← g.width]
          exact casEq sh h r vals rest eq len (apartOK l) (apartOK b) c weak succ fail a a')
    else .reject
  | _,_ => .reject

@[inline] def checkEffect (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : EffectOp) → Check (Corr g Γ (x,.step (.effect i) e) (y,.step (.effect j) f)) :=
  fun i j => (checkEffectLog (plainGo go) lt rt e f i j).toCheck

/-! ## Memory validation -/

def checkMemLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : MemOp) → Logged (Corr g Γ (x,.step (.mem i) e) (y,.step (.mem j) f))
  | .load i _ _ _ _ ds _, .load i' _ _ _ _ ds' _ =>
    if ok : elem ft i = elem ft' i' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact loadEq sh h r1 h1 h2))
    else .reject
  | .take i _ _ _ _ _ ds _, .take i' _ _ _ _ _ ds' _ =>
    if ok : elem ft i = elem ft' i' ∧ ds.length = ds'.length then
      stepCheckLog go lt rt e f (many x ds) (many y ds') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact loadEq sh h r1 h1 h2))
    else .reject
  | .store i _ _ _ _ vs, .store i' _ _ _ _ vs' =>
    if ok : elem ft i = elem ft' i' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact writeEq sh h r1 ok r2))
    else .reject
  | .put i _ _ _ _ _ vs _, .put i' _ _ _ _ _ vs' _ =>
    if ok : elem ft i = elem ft' i' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y vs vs')).implies (by
          rintro ⟨r1,r2⟩
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [← g.width]
          exact writeEq sh h r1 ok r2))
    else .reject
  | .putTag tid k i .., .putTag tid' k' i' .. =>
    if ok : tid = tid' ∧ k = k' then
      stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,rfl⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [g.schema,← g.width]
          apply Runs.same; intro cl
          split
          · exact doneStep sh h (fun bad => nomatch bad)
          exact storeEq sh h r1 _ _))
    else .reject
  | .openPack _ _ _ _ rs _ ds zs _, .openPack _ _ _ _ rs' _ ds' zs' _ =>
    if ok : ds.length = ds'.length ∧ zs.length = zs'.length then
      stepCheckLog go lt rt e f (many (many x ds) zs) (many (many y ds') zs') (by unfold Enable; intros; trivial)
        ((testReads x y rs rs').implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          apply Runs.thenRun (h.unpack r1 h1 h2)
          intro _ _ mid
          exact doneStep sh mid (fun bad => nomatch bad)))
    else .reject
  | .splitCut a b _ i j, .splitCut a' b' _ i' j' =>
    stepCheckLog go lt rt e f (clearedMany x [a,b]) (many y [a',b']) (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh ((h.freshNat a a' _).freshNat b b' _) (fun bad => nomatch bad)))
  | .splitIdxPos a b d _ _ i j, .splitIdxPos a' b' d' _ _ i' j' =>
    stepCheckLog go lt rt e f (clearedMany x [a,b,d]) (many y [a',b',d']) (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh (((h.freshNat a a' _).fresh b b' _).freshNat d d' _) (fun bad => nomatch bad)))
  | .lenJoin d i j, .lenJoin d' i' j' =>
    stepCheckLog go lt rt e f (x.fresh d) (y.write d') (by unfold Enable; intros; trivial)
      (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep sh (h.freshNat d d' _) (fun bad => nomatch bad)))
  | .lenBytes d stride i, .lenBytes d' stride' i' =>
    if ok : stride = stride' then
      stepCheckLog go lt rt e f (x.fresh d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.nat r1]
          apply Runs.same; intro _
          exact doneStep sh (h.freshNat d d' _) (fun bad => nomatch bad)))
    else .reject
  | .oneLen d _, .oneLen d' _ =>
    stepCheckLog go lt rt e f (x.fresh d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        exact doneStep sh (h.freshNat d d' _) (fun bad => nomatch bad)))
  | .zeroLen d .., .zeroLen d' .. =>
    stepCheckLog go lt rt e f (x.fresh d) (y.write d') (by unfold Enable; intros; trivial)
      (accept (by
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        exact doneStep sh (h.freshNat d d' _) (fun bad => nomatch bad)))
  | .mkFnPtr d fn _, .mkFnPtr d' fn' _ =>
    if ok : fn = fn' then
      stepCheckLog go lt rt e f (x.fresh d) (y.write d') (by unfold Enable; intros; trivial)
        (accept (by
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [sh.heap]
          apply Runs.same; intro _
          exact doneStep sh (h.freshNat d d' _) (fun bad => nomatch bad)))
    else .reject
  | .ptrSplit a b stride i j _, .ptrSplit a' b' stride' i' j' _ =>
    if ok : stride = stride' ∧ i ≠ a ∧ i' ≠ a' ∧ j ≠ a ∧ j' ≠ a' then
      stepCheckLog go lt rt e f (many x [a,b]) (many y [a',b']) (by unfold Enable; intros; trivial)
        (((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,h2,h3,h4,h5⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.ptr r1,h.nat r2]
          apply Runs.same; rintro ⟨_,_⟩
          have read : Reads (x.write a) (y.write a') [i,j] [i',j'] := StructOpt.Reads.after r1 r2 h2 h3 h4 h5
          apply Runs.thenRun (h.move r1 a a')
          intro _ _ mid
          apply Runs.same; intro _
          exact doneStep sh (mid.derive b b' _ (joinEq mid read)) (fun bad => nomatch bad)))
    else .reject
  | .ptrJoin d i _, .ptrJoin d' i' _ =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .mkClosure d _ _ i .., .mkClosure d' _ _ i' .. =>
    stepCheckLog go lt rt e f (x.write d) (y.write d') (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        exact doneStep sh mid (fun bad => nomatch bad)))
  | .ptrField d a tid k m i _, .ptrField d' a' tid' k' m' i' _ =>
    if ok : tid = tid' ∧ k = k' ∧ m = m' then
      stepCheckLog go lt rt e f (many x [d,a]) (many y [d',a']) (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,rfl,rfl⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          rw [h.ptr r1,g.schema]
          apply Runs.same; rintro ⟨_,_⟩
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh (h.field d a d' a' _ _ _ (h.dependency r1)) (fun bad => nomatch bad)))
    else .reject
  | .pushStack k al _ _ _ _ a b d .., .pushStack k' al' _ _ _ _ a' b' d' .. =>
    if ok : k = k' ∧ al = al' ∧ x.stack.length * callFrameOverhead g.src.wordWidth ≤ inlineStackOverhead g.src.wordWidth ∧
        y.stack = [] then
      (go ((stackDest x a b d).push.clear,e) ((many y [a',b',d']).push,f)).implies (by
        obtain ⟨rfl,rfl,xs,ys⟩ := ok
        exact pushCorr lt rt xs ys)
    else .reject
  | .popStack i .., .popStack i' .. =>
    if ok : 0 < x.scope.hwDepth ∧ 0 < y.scope.hwDepth then
      stepCheckLog go lt rt e f (x.pop) (y.pop) (by unfold Enable; intros; trivial)
        ((testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨h1,h2⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          exact popEq sh h r1 h2))
    else .reject
  | .freeCell i .., .freeCell i' .. =>
    stepCheckLog go lt rt e f x y (by unfold Enable; intros; trivial)
      ((testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c sh h
        dsimp only [exec,Conc.memory]
        dsimp only [Conc.free]
        rw [h.ptr r1,sh.heap]
        apply Runs.same; rintro ⟨_,_|_⟩
        case succ => exact Runs.fail
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.same; intro _
        exact doneStep (sh.memory _) h (fun bad => nomatch bad)))
  | .staticPtr i j _ _ sid, .staticPtr i' j' _ _ sid' =>
    if ok : sid = sid' then
      stepCheckLog go lt rt e f (clearedMany x [i,j]) (many y [i',j']) (by unfold Enable; intros; trivial)
        (accept (by
          cases ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          unfold Prog.lookupStatic?
          rw [← g.width,g.statics,g.schema,sh.heap]
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          exact doneStep sh ((h.fresh i i' _).freshNat j j' _) (fun bad => nomatch bad)))
    else .reject
  | .mkPack pid _ k _ _ tag slots _ vs .., .mkPack pid' _ k' _ _ tag' slots' _ vs' .. =>
    if ok : pid = pid' ∧ k = k' ∧ slots.length = slots'.length ∧ tag.isSome = tag'.isSome then
      stepCheckLog go lt rt e f (packed x slots vs tag) (packed y slots' vs' tag') (by unfold Enable; intros; trivial)
        ((testReads x y vs vs').implies (by
          intro r1
          obtain ⟨rfl,rfl,h3,h4⟩ := ok
          intro o n ξ e f t u s z c sh h
          dsimp only [exec,Conc.memory]
          have len := r1.length
          rw [g.packs,len,h3]
          apply Runs.same; intro _
          apply Runs.same; intro _
          have takeLen : (slots.take vs'.length).length = (slots'.take vs'.length).length := by
            rw [List.length_take,List.length_take,h3]
          apply Runs.thenRun (h.moves r1 takeLen)
          intro _ _ mid
          have dropLen : (slots.drop vs'.length).length = (slots'.drop vs'.length).length := by
            rw [List.length_drop,List.length_drop,h3]
          have post := mid.foldSet dropLen (.word 0)
          unfold packed
          rw [len]
          cases tag <;> cases tag' <;> first | cases h4 | skip
          · exact doneStep sh post (fun bad => nomatch bad)
          exact doneStep sh (post.number _ _ _) (fun bad => nomatch bad)))
    else .reject
  | _,_ => .reject

@[inline] def checkMem (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) :
    (i j : MemOp) → Check (Corr g Γ (x,.step (.mem i) e) (y,.step (.mem j) f)) :=
  fun i j => (checkMemLog (plainGo go) lt rt e f i j).toCheck

/-! ## Calls, returns, thread joins and external calls -/

open StructOpt (save restored restoreEq startBoth started startInfo resumeAt jumpEq
  withStack externalForm Plain)

theorem retCorr {cs w cs' w'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (l : x.scope.hwDepth = 0) (r : y.scope.hwDepth = 0) (reads : Reads x y rs ss) :
    Corr g Γ (x,.ret rs cs w) (y,.ret ss cs' w') := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR _ _ ht hu suf valid pick
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc rfl))
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  have h : Along g o n ξ _ _ x y t u := ⟨⟨pick.tid.trans pick.tid'.symm,
    pick.left.1.trans pick.right.1.symm,pick.left.2.trans pick.right.2.symm,
    D,fs,gs,ht.toReal,hu.toReal,valid,suf.down⟩,ht.pc,hu.pc⟩
  have a := ht.toReal.empty l
  have b := hu.toReal.empty r
  obtain ⟨⟨_,_,_⟩,run,out⟩ := suf.2 ξ (.refl _) n (Nat.le_succ _) pick.rel h.tid pick.left pick.right
    h.view h.acq h.rel h.stores (by rw [ht.av]; exact View.refl _) a b (ht.toReal.rest xs) (hu.toReal.rest ys)
    (ht.toReal.base xs a) (hu.toReal.base ys b) (h.read reads) (h.deps reads) _ tr
  rw [g.width] at run
  exact ⟨_,_,_,run,out.1,Stable.post out.2.1,out.2.2⟩

theorem stackCons (a : Real g.src.wordWidth D x t fs) (b : Real g.src.wordWidth D y u gs) (suf : Suffix g o n ξ D fs gs)
    (val : ∀ i, Valid ξ i D x.facts) (xs : x.stack = []) (ys : y.stack = []) (len : ds.length = ds'.length)
    (sat : Satisfies g o n ((many x ds).clear,e) (many y ds',f)) :
    StackRel g o n ξ (D.size + callFrameOverhead g.src.wordWidth) D.av
      (save t ds e :: t.callStack) (save u ds' f :: u.callStack) := by
  intro s z v w rs ss sh tid l r cv acq rv sv le hw hw' st st' used used' vals deps
  intro out run
  cases hit : rs.mapM v.regs.find? with
  | none => unfold Conc.resume at run; rw [hw,hit] at run; cases run
  | some vs =>
    rw [restoreEq g.src.wordWidth st hw hit] at run
    split at run
    · rename_i size
      cases run
      have size' := len.symm.trans size
      have lenRs := readSize hit
      have eq := congrArg List.length deps
      rw [List.length_map,List.length_map] at eq
      have x' := a.restore xs le used size (size.trans lenRs.symm) e
      have y' := b.restore ys (by rw [← acq]; exact le) used' size' ((size'.trans lenRs.symm).trans eq) f
      rw [deps,cv,acq,rv,sv] at x'
      have post : Suffix g o n ξ {D with cv := w.curView,av := w.acqView,rv := w.relView,sv := w.storeView} fs gs :=
        suf.grow (by rw [← acq]; exact le) rfl suf.1
      rw [restoreEq g.src.wordWidth st' hw' (vals.symm.trans hit),ite_eq_left size']
      refine ⟨_,rfl,sh,sat.stable ?_ ?_ (post.bind vs (ss.map w.deps.get)) ?_ tid (l.1.trans r.1.symm)
        (l.2.trans r.2.symm),(fun bad => nomatch bad),rfl⟩
      · unfold AtPC plain; dsimp only [Point.clear]; rw [manyReal]; exact x'
      · unfold AtPC plain; dsimp only; rw [manyReal]; exact y'
      intro η ext
      have depsLen : ds.length = (ss.map w.deps.get).length := by
        rw [List.length_map]; exact (size.trans lenRs.symm).trans eq
      change Valid η v.tid _ _
      have h : Valid ξ v.tid {D with cv := w.curView,av := w.acqView,rv := w.relView,sv := w.storeView} x.facts := val v.tid
      have hit := (Valid.bind (x := x) h size depsLen).stable ext
      exact hit
    cases run

theorem startPair (fid next fid' next' : Nat) {vs fn fn' k k' cv av rv av' cv' rv' base}
    (l : Conc.startThread k fn vs = some t) (r : Conc.startThread k' fn' vs = some u)
    (same : fn'.paramVals = fn.paramVals) (tid : k = k')
    (dep : RegDep av) (dep' : RegDep av') (eq : ∀ i, dep.get i = dep'.get i)
    (ec : cv = cv') (ea : av = av') (er : rv = rv')
    (sv : {v : View // v.le cv}) (sv' : {v : View // v.le cv'}) (es : sv.val = sv'.val)
    (size : base ≤ o.limit) (stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η base av fs gs)
    (safe : cleanEntries g.src = true → ∀ i, dep'.get i = .empty)
    (sat : Satisfies g o n (Start g.src fn) (Start g.src fn')) :
    Pair (Stable g o n ξ) (resumeAt t fs base cv av rv sv dep fid next) (resumeAt u gs base cv' av' rv' sv' dep' fid' next') := by
  subst cv' av' rv'
  have eqs := Subtype.ext es
  subst sv'
  have a := started g.src.wordWidth l fs base cv av rv fid next sv dep dep'.get eq
  have b := started g.src.wordWidth r gs base cv av rv fid' next' sv dep' dep'.get (fun _ => rfl)
  rw [same] at b
  obtain ⟨i,act,_⟩ := startInfo l
  obtain ⟨j,act',_⟩ := startInfo r
  refine sat.stable a b ⟨size,stack⟩ ?_ (i.trans (tid.trans j.symm))
    (act.1.trans act'.1.symm) (act.2.trans act'.2.symm)
  intro η _
  dsimp only [Start,startIn]
  split
  · rename_i flag
    apply emptyValid.includeAll
    intro z mem
    obtain ⟨v,_,rfl⟩ := mem_map_elim mem
    exact clearValues (safe flag) _ v
  exact emptyValid

inductive Target (x y : Point) : CallTarget → CallTarget → Prop where
  | direct (k) : Target x y (.direct k) (.direct k)
  | indirect {i j : Nat} : Reads x y [i] [j] → Target x y (.indirect i) (.indirect j)
  | closure {i j : Nat} : Reads x y [i] [j] → Target x y (.closure i) (.closure j)

def testTarget (x y : Point) : (k l : CallTarget) → Check (Target x y k l)
  | .direct i,.direct j => if eq : i = j then accept (by cases eq; exact .direct i) else reject
  | .indirect i,.indirect j => (testReads x y [i] [j]).implies Target.indirect
  | .closure i,.closure j => (testReads x y [i] [j]).implies Target.closure
  | _,_ => reject

variable {k k' : CallTarget}

theorem resolveBoth (h : Along g o n ξ e f x y t u) (target : Target x y k k') (heap) :
    Runs (fun l r => l.1 = r.1 ∧ Option.Rel (fun a b => Reads x y [a] [b]) l.2 r.2 ∧ l.2.toList = selfArgs k)
      (resolve g.src.wordWidth heap t k) (resolve g.src.wordWidth heap u k') := by
  cases target with
  | direct => exact Runs.pure ⟨rfl,.none,rfl⟩
  | indirect r =>
    dsimp only [resolve]; rw [h.word r]
    apply Runs.same; intro _
    apply Runs.same; intro _
    exact Runs.pure ⟨rfl,.none,rfl⟩
  | closure r =>
    dsimp only [resolve]; rw [h.ptr r,h.eff r]
    apply Runs.same; rintro ⟨_,_⟩
    iterate 3 (apply Runs.same; intro _)
    exact Runs.pure ⟨rfl,.some r,rfl⟩

theorem argBoth {l r ps args vs dep} (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (self : Option.Rel (fun a b => Reads x y [a] [b]) l r)
    (run : arguments t ps rs args l = some (vs,dep)) :
    ∃ dep', arguments u ps ss args r = some (vs,dep') ∧ ∀ i, dep.get i = dep'.get i := by
  cases self with
  | none => cases run; exact ⟨_,rfl,jumpEq _ (h.deps read)⟩
  | some p =>
    cases ps with
    | nil => cases run
    | cons a ps =>
      cases ps with
      | nil => cases run
      | cons b ps =>
        rw [arguments,h.get p] at run
        obtain ⟨_,get,run⟩ := option_bind_some run
        cases run
        rw [arguments,get]
        refine ⟨_,rfl,jumpEq _ ?_⟩
        rw [List.map_cons,List.map_cons,h.dependency p,h.deps read]

def withStack (t : ThreadState) (fs : Rest) (base : Nat) := {t with callStack := fs,stackUsed := base}

theorem emptyJump {ps : List Nat} (h : Along g o n ξ e f x y t u)
    (clean : cleanArgs x rs = true) (i : Nat) : (t.deps.jump ps rs).get i = .empty := by
  obtain ⟨_,_,_,a,_,ok,_⟩ := h.real
  have clear := cleanDeps (x := x) a ok clean
  have eq : rs.map t.deps.get = rs.map (RegDep.empty (a := t.acqView)).get := by
    clear clean
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [RegDep.joinDeps] at clear
      have l := View.left (t.deps.get r) (t.deps.joinDeps rs)
      have b := View.right (t.deps.get r) (t.deps.joinDeps rs)
      rw [clear] at l b
      rw [List.map_cons,List.map_cons,View.antisymm l (View.bot _),ih (View.antisymm b (View.bot _))]
      rfl
  exact jumpEq ps eq i

theorem clearArguments {ps args vs dep l} (h : Along g o n ξ e f x y t u)
    (clean : cleanArgs x (Option.toList l ++ rs) = true)
    (arg : arguments t ps rs args l = some (vs,dep)) (i) : dep.get i = .empty := by
  cases l with
  | none => cases arg; exact emptyJump (ps := ps) (rs := rs) h clean i
  | some r =>
    cases ps with
    | nil => cases arg
    | cons a ps =>
      cases ps with
      | nil => cases arg
      | cons b ps =>
        rw [arguments] at arg
        obtain ⟨_,_,arg⟩ := option_bind_some arg
        cases arg
        exact emptyJump (ps := a::ps) (rs := r::rs) h clean i

theorem enterBoth {heap base} (shared : cleanEntries g.src = true → cleanArgs x (selfArgs k ++ rs) = true) (h : Along g o n ξ e f x y t u) (target : Target x y k k')
    (read : Reads x y rs ss) (entries : EntriesOK g o n) (size : base ≤ o.limit)
    (stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η base t.acqView fs gs) :
    Runs (fun a b => Pair (Stable g o n ξ) (withStack a fs base) (withStack b gs base) ∧
        a.callStack = t.callStack ∧ b.callStack = u.callStack ∧
        a.stackUsed = t.stackUsed ∧ b.stackUsed = u.stackUsed)
      (Conc.enter g.src heap t k rs) (Conc.enter g.dst heap u k' ss) := by
  rw [enterForm,enterForm,← g.width,h.read read]
  apply Runs.thenRun (resolveBoth h target heap)
  rintro ⟨i,l⟩ ⟨j,r⟩ ⟨eq,self,origin⟩
  change i = j at eq; subst j
  intro v hit
  obtain ⟨fn,get,hit⟩ := option_bind_some hit
  obtain ⟨args,vals,hit⟩ := option_bind_some hit
  obtain ⟨⟨vs,d⟩,arg,hit⟩ := option_bind_some hit
  obtain ⟨a,run,hit⟩ := option_bind_some hit
  cases hit
  obtain ⟨fn',get',same,sat⟩ := entries _ _ get
  obtain ⟨d',arg',eq⟩ := argBoth h read self arg
  rw [h.tid] at run
  obtain ⟨b,run'⟩ := startBoth run same
  have safe : cleanEntries g.src = true → ∀ k, d'.get k = .empty := by
    intro flag k
    have clean := shared flag
    change l.toList = _ at origin
    rw [← origin] at clean
    exact (eq k).symm.trans (clearArguments h clean arg k)
  have pair := startPair t.nextFrameId (t.nextFrameId+1) u.nextFrameId (u.nextFrameId+1) (fs := fs) (gs := gs) run run' same rfl d d' eq h.view h.acq h.rel
    ⟨_,t.storeBound⟩ ⟨_,u.storeBound⟩ h.stores size stack safe sat
  -- Frame ids are private to the ghost state.
  dsimp only
  rw [get',Simulation.someBind,same,vals,Simulation.someBind,arg',Simulation.someBind,run']
  refine ⟨_,rfl,?_,rfl,rfl,rfl,rfl⟩
  exact pair

theorem tailCorr {cs cs' σ σ' w w'} (shared : cleanEntries g.src = true → cleanArgs x (selfArgs k ++ rs) = true) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (l : x.scope.hwDepth = 0) (r : y.scope.hwDepth = 0)
    (target : Target x y k k') (reads : Reads x y rs ss) :
    Corr g Γ (x,.tailCall k rs cs σ w) (y,.tailCall k' ss cs' σ' w') := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries _ ht hu suf valid pick
  have h := along pick ht hu suf valid
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc rfl))
  intro v out act tr
  have a := ht.toReal.empty l
  have b := hu.toReal.empty r
  rw [Conc.transition,ht.pc,a,pick.rel.heap] at tr
  rw [Conc.transition,hu.pc,b]
  obtain ⟨_,_,tr⟩ := option_bind_some tr
  obtain ⟨v,run,tr⟩ := option_bind_some tr
  cases tr
  have base : D.size = D.base := by
    have flat := ht.flat
    change t.hwStack ++ flatFrames (t.callStack.take x.stack.length) = _ at flat
    rw [xs,a] at flat; rw [Data.size,← flat]; rfl
  have stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η D.base t.acqView fs gs := by
    rw [ht.av]; exact suf.down.2
  obtain ⟨w,run',pair,l,r,i,j⟩ := enterBoth shared h target reads entries (base ▸ suf.1) stack _ run
  have vEq : withStack out fs D.base = out := by
    unfold withStack; rw [← ht.toReal.rest xs,← l,← ht.toReal.base xs a,← i]
  have wEq : withStack w gs D.base = w := by
    unfold withStack; rw [← hu.toReal.rest ys,← r,← hu.toReal.base ys b,← j]
  rw [vEq,wEq] at pair
  dsimp only [plain]
  rw [run']
  exact ⟨_,_,_,rfl,pick.rel,Stable.post pair,(fun bad => nomatch bad),rfl⟩

theorem callForm (target : Target x y k k') (p ext lim s t rs ds e) :
    Conc.call p ext lim s t k rs ds e =
      (if t.stackUsed + callFrameOverhead p.wordWidth > lim then some (Conc.overflow s t) else do
        let v ← Conc.enter p s.heap t k rs
        return (s,withStack v (save t ds e :: t.callStack) (t.stackUsed+callFrameOverhead p.wordWidth),.call)) := by
  cases target <;> rfl

theorem Target.flip (target : Target x y k k') : Target y x k' k := by
  cases target with
  | direct => exact .direct _
  | indirect r => obtain ⟨_,a,b⟩ := r; exact .indirect ⟨_,b,a⟩
  | closure r => obtain ⟨_,a,b⟩ := r; exact .closure ⟨_,b,a⟩

theorem callCorr {cs cs' σ σ' q q' es es'} (shared : cleanEntries g.src = true → cleanArgs x (selfArgs k ++ rs) = true) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (target : Target x y k k') (reads : Reads x y rs ss) (len : ds.length = ds'.length)
    (tail : Corr g (unlock Γ) ((many x.clear ds).clear,e) (many y ds',f)) :
    Corr g Γ (x,.call k rs cs ds es σ q e) (y,.call k' ss cs' ds' es' σ' q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := along pick ht hu suf valid
  have ad := pick.choice (plainChoice ht.pc rfl)
  have l := (show g.left.get t.funcId = some ft by rw [ht.id]; exact lt)
  have r := (show g.right.get u.funcId = some ft' by rw [hu.id]; exact rt)
  have a := ht.toReal.size xs
  have b := hu.toReal.size ys
  by_cases over : D.size + callFrameOverhead g.src.wordWidth > o.limit
  · apply pick.overflow l r ad
    · intro small
      rw [Conc.transition,ht.pc]
      dsimp only [plain]
      rw [callForm target,a,Options.bound,small,ite_eq_right (by decide : ¬ false = true),
        ite_eq_left over]
      exact ⟨_,rfl⟩
    intro _
    rw [Conc.transition,hu.pc]
    dsimp only [plain]
    rw [callForm target.flip,b,← g.width,ite_eq_left over]
    exact ⟨_,rfl⟩
  have room := Nat.le_of_not_gt over
  apply pick.sync l r ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  dsimp only [plain] at tr
  rw [callForm target,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans room (o.room g.src.wordWidth))),
    pick.rel.heap] at tr
  rw [Conc.transition,hu.pc]
  dsimp only [plain]
  rw [callForm target.flip,b,← g.width,ite_eq_right over]
  obtain ⟨v,run,tr⟩ := option_bind_some tr
  cases tr
  have sat := later tail entries hyp (Nat.le_refl _) capL
  have stack : ∀ η, Extends ξ η → ∀ m, m ≤ n → StackRel g o m η (D.size + callFrameOverhead g.src.wordWidth) t.acqView
      (save t ds e :: t.callStack) (save u ds' f :: u.callStack) := by
    rw [ht.av]
    intro η ext m mn
    exact stackCons (x := x.clear) (y := y) ht.toReal hu.toReal
      ⟨suf.1,fun _ e i im => suf.down.2 _ (ext.trans e) i (Nat.le_trans im mn)⟩
      (fun i => valid.forget ext i)
      xs ys len (sat.restrict mn)
  obtain ⟨_,hit,pair,_⟩ := enterBoth shared h target reads entries room stack _ run
  rw [hit]
  exact ⟨_,_,_,rfl,pick.rel,Stable.post pair,(fun bad => nomatch bad),rfl⟩

theorem joinCorr {c₁ c₂ ks ls q q'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (r : Reads x y [i] [j])
    (len : ss.length = rs.length) (tail : Corr g (unlock Γ) ((many x rs).clear,e) (many y ss,f)) :
    Corr g Γ (x,.threadJoin i c₁ rs ks q e) (y,.threadJoin j c₂ ss ls q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := along pick ht hu suf valid
  obtain ⟨_,_,found,_,_,_,choice⟩ := pick.ad
  cases found.symm.trans pick.dst
  rw [hu.pc] at choice
  obtain ⟨k,child',vs,num,ne,hit,done,free⟩ := choice
  have pair := pick.rel.threads k
  rw [hit] at pair
  generalize get : s.threads.find? k = opt at pair
  cases pair with
  | some pair =>
    rename_i child
    have read := (h.nat r).trans num
    have tid := pick.tid.trans pick.tid'.symm
    have ad : AdmissibleChoice g.src s c := by
      refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
      rw [ht.pc]
      exact ⟨_,_,vs,read,by rw [tid]; exact ne,get,pair.done.trans done,pair.joined.trans free⟩
    apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt) ad
    intro v w act tr
    rw [Conc.transition,ht.pc] at tr
    rw [Conc.transition,hu.pc]
    dsimp only [plain] at tr ⊢
    rw [read,Simulation.someBind,get,Simulation.someBind,pair.done,done,pair.joined,tid] at tr
    rw [num,Simulation.someBind,hit,Simulation.someBind,done]
    obtain ⟨_,gd,tr⟩ := option_bind_some tr
    rw [gd]
    obtain ⟨_,foundVs,tr⟩ := option_bind_some tr
    cases foundVs
    obtain ⟨th,bind,tr⟩ := option_bind_some tr
    cases tr
    rw [pair.view] at bind
    obtain ⟨_,run,post⟩ := (h.advance child'.curView).bind len.symm vs _ bind
    rw [Simulation.someBind,Simulation.someBind,run]
    exact ⟨_,_,_,rfl,pick.rel.put k (t := {child with completed := some vs, joined := true})
      (u := {child' with completed := some vs, joined := true})
      ⟨pair.tid,rfl,rfl,pair.view,fun a => nomatch a.2⟩,
      (post.pc e f).finish (later tail entries hyp (Nat.le_refl _) capL),(fun bad => nomatch bad),rfl⟩

theorem externalCorr {id decl cs cs' σ σ' q q' es es'} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (xs : x.stack = []) (ys : y.stack = [])
    (flag : g.src.hasExtern = true) (get : g.src.lookupExtern? id = some decl)
    (reads : Reads x y rs ss) (len : ds.length = ds'.length)
    (tail : Corr g (unlock Γ) ((many x ds).clear,e) (many y ds',f)) :
    Corr g Γ (x,.call (.extern id) rs cs ds es σ q e) (y,.call (.extern id) ss cs' ds' es' σ' q' f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := along pick ht hu suf valid
  have ad := pick.choice (plainChoice ht.pc rfl)
  have l : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  have r : g.right.get u.funcId = some ft' := by rw [hu.id]; exact rt
  have a := ht.toReal.size xs
  have b := hu.toReal.size ys
  have get' : g.dst.lookupExtern? id = some decl := by unfold Prog.lookupExtern?; rw [← g.ext]; exact get
  have flag' := g.foreign.symm.trans flag
  by_cases over : D.size + callFrameOverhead g.src.wordWidth + decl.stackBytes > o.limit
  · apply pick.overflow l r ad
    · intro small
      rw [Conc.transition,ht.pc]; dsimp only [plain]
      rw [externalForm flag get,a,Options.bound,small,ite_eq_right (by decide : ¬ false = true),ite_eq_left over]
      exact ⟨_,rfl⟩
    intro _
    rw [Conc.transition,hu.pc]; dsimp only [plain]
    rw [externalForm flag' get',b,← g.width,ite_eq_left over]
    exact ⟨_,rfl⟩
  apply pick.sync l r ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  dsimp only [plain] at tr ⊢
  rw [externalForm flag get,a,ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_gt over) (o.room g.src.wordWidth))),
    pick.rel.heap,h.read reads,pick.rel.nextAddr] at tr
  rw [externalForm flag' get',b,← g.width,ite_eq_right over]
  obtain ⟨_,vals,tr⟩ := option_bind_some tr
  obtain ⟨⟨_,_⟩,oracle,tr⟩ := option_bind_some tr
  obtain ⟨_,bind,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨_,run,mid⟩ := h.bind len _ _ bind
  rw [vals,Simulation.someBind,oracle,Simulation.someBind]; dsimp only
  rw [run]
  exact ⟨_,_,_,rfl,pick.rel.alloc _ _,(mid.pc e f).finish (later tail entries hyp (Nat.le_refl _) capL),(fun bad => nomatch bad),rfl⟩

open StructOpt (nzKind indexedRead sameAt armSize clearFields matchKind compatible getMem)
def fields (x : Point) : List (Nat × Nat) → Point
  | [] => x
  | (a,b)::ds => fields (many x [a,b]) ds


def learnAt (x : Point) (r v : Nat) : Point :=
  match x.file.lookup r with
  | none => x
  | some i => x.add (.literal i (.word (UInt64.ofNat v)))

theorem Along.known (h : Along g o n ξ e f x y t u) {r v}
    (get : t.nat r = some v) : Along g o n ξ e f (learnAt x r v) y t u := by
  unfold learnAt
  split
  · exact h
  rename_i i hit
  obtain ⟨D,_,_,a,b,ok,suf⟩ := h.real
  refine ⟨⟨h.tid,h.done,h.joined,D,_,_,a,b,ok.add ?_,suf⟩,h.left,h.right⟩
  rw [ThreadState.nat,ThreadState.word,a.regs.get hit] at get
  change D.val i = _
  generalize D.val i = val at get ⊢
  cases val <;> cases get
  rw [UInt64.ofNat_toNat]

def switchDest (x : Point) (r n i : Nat) :=
  if i < n then learnAt x r i else x

theorem Along.switched (h : Along g o n ξ e f x y t u) {r v} (m : Nat)
    (get : t.nat r = some v) : Along g o n ξ e f (switchDest x r m (min v m)) y t u := by
  unfold switchDest
  split
  · rename_i lt
    have le : v ≤ m := Nat.le_of_not_lt fun h => by
      rw [Nat.min_eq_right (Nat.le_of_lt h)] at lt
      exact Nat.lt_irrefl _ lt
    rw [Nat.min_eq_left le]
    exact h.known get
  exact h

def dest (x : Point) (k : NarrowCond) (i : Nat) :=
  match k with
  | .brSwitch r n => switchDest x r n i
  | .brNz r d => if i == 0 then x.write d else learnAt x r 0
  | .brLt _ _ d | .brLe _ _ d | .brSpawn _ _ _ _ _ d ..
  | .brAligned _ _ d | .brDivLen _ _ d | .brAdj _ _ _ d =>
    if i == 0 then x.write d else x
  | .brUnconsLen r _ eq one tail => if i == 0 then (learnAt x r 0).write eq else many x [one,tail]
  | .brTakeBytes _ _ _ a b | .brPoolCastPod _ _ _ a b =>
    if i == 0 then many x [a,b] else x
  | .brLtIdx _ _ _ _ _ a b d r =>
    let y := many x [a,b,d]
    if i == 1 then y else y.write r
  | .brAllocCell _ _ _ _ _ _ a b d .. => if i == 0 then many x [a,b,d] else x
  | .brMatch _ _ _ _ (.pool arms) => fields x ((listGet arms i).getD [])
  | .brOpenPack _ _ _ _ _ _ arms =>
    match listGet arms i with
    | some a => many (many x a.valDsts) a.zeroWitDsts
    | none => x
  | _ => x

def ArmPost (g : World) (o : Options) (n : Nat) (ξ : Snap) (e f : Expr) (x y : Point)
    (k k' : NarrowCond) (a b : Nat × Conc.Change) :=
  a.1 = b.1 ∧ Next g o n ξ e f (dest x k a.1) (dest y k' b.1) a.2 b.2

def ArmSim (g : World) (ft ft' : FuncTypes) (x y : Point) (k k' : NarrowCond) :=
  ∀ {o n ξ e f t u s z c}, EntriesOK g o n → Match (Good g o n ξ) s z → Along g o n ξ e f x y t u →
    Runs (ArmPost g o n ξ e f x y k k') (Conc.narrow g.src ft c s t k) (Conc.narrow g.dst ft' c z u k')

theorem armDone {k k' : NarrowCond} {act act' i} (sh : Match (Good g o n ξ) s z)
    (h : Along g o n ξ e f (dest x k i) (dest y k' i) t u) (ne : act' ≠ .stackOverflow) (obs : observeAction act = observeAction act' := by rfl) :
    Runs (ArmPost g o n ξ e f x y k k') (some (i,s,t,act)) (some (i,z,u,act')) :=
  Runs.pure ⟨rfl,sh,h,ne,obs⟩

def Arms (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (es fs : List Expr) :=
  ∀ i e, listGet es i = some e →
    ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) ((dest x k i).clear,e) (dest y k' i,f)

theorem branchCorr {k k' es fs} (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft')
    (rule : ArmSim g ft ft' x y k k') (arms : Arms g Γ x y k k' es fs) :
    Corr g Γ (x,.branch k es) (y,.branch k' fs) := by
  obtain ⟨cost,uniform⟩ := StructOpt.armBound (P := fun i e l =>
    ∃ f, listGet fs i = some f ∧ Bounded g (unlock Γ) ((dest x k i).clear,e) (dest y k' i,f) l)
    (es := es) (by
      intro i e hit
      obtain ⟨f,get,l,p⟩ := arms _ _ hit
      exact ⟨l,f,get,p⟩)
  refine ⟨cost,?_⟩
  apply build
  intro o n debtL debtR ξ D t u ls ms s z c capL capR entries hyp ht hu suf valid pick
  have ad : AdmissibleChoice g.src s c := by
    refine ⟨pick.rel.status.trans pick.ad.1,_,pick.src,pick.tid,pick.left.1,pick.left.2,?_⟩
    rw [ht.pc]; trivial
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt) ad
  intro v w act tr
  rw [Conc.transition,ht.pc] at tr
  rw [Conc.transition,hu.pc]
  dsimp only [plain] at tr ⊢
  obtain ⟨⟨i,v,w,ev⟩,hit,tr⟩ := option_bind_some tr
  obtain ⟨e,get,tr⟩ := option_bind_some tr
  cases tr
  obtain ⟨⟨j,v',w',ev'⟩,hit',eq,rel,mid,ne⟩ :=
    rule entries pick.rel (along pick ht hu suf valid) _ hit
  change i = j at eq; subst j
  obtain ⟨_,small,f,get',tail⟩ := uniform _ _ get
  rw [hit',Simulation.someBind]
  dsimp only; rw [get']
  exact ⟨_,_,_,rfl,rel,(mid.pc e f).finish (later tail entries hyp small capL),ne⟩

theorem spawn {fn cs d k l h σ cs' d' k' l' h' σ'} (shared : cleanEntries g.src = false) (r : Reads x y rs ss) :
    ArmSim g ft ft' x y (.brSpawn fn rs cs k h d l σ) (.brSpawn fn ss cs' k' h' d' l' σ') := by
  intro o n ξ e f t u s z c entries sh pair
  dsimp only [Conc.narrow]
  rw [sh.tid,← g.width]
  split
  · exact armDone sh pair (fun bad => nomatch bad)
  intro out tr
  obtain ⟨_,create,tr⟩ := option_bind_some tr
  unfold Conc.spawn at create ⊢
  obtain ⟨fn,get,create⟩ := option_bind_some create
  obtain ⟨vs,vals,create⟩ := option_bind_some create
  obtain ⟨child,run,create⟩ := option_bind_some create
  cases create; cases tr
  obtain ⟨fn',get',same,corr⟩ := entries _ _ get
  rw [sh.tid] at run
  obtain ⟨child',run'⟩ := startBoth run same
  have link := startPair (ξ := ξ) 0 1 0 1 (fs := []) (gs := []) run run' same rfl
    (RegDep.empty : RegDep t.curView) (RegDep.empty : RegDep u.curView) (fun _ => rfl)
    pair.view pair.view (rfl : View.empty = View.empty) ⟨_,View.bot _⟩ ⟨_,View.bot _⟩ rfl (Nat.zero_le _) (fun _ _ _ _ => emptyStack) (by rw [shared]; intro bad; cases bad) corr
  rw [pair.read r] at vals
  rw [get',Simulation.someBind,vals,Simulation.someBind,run']
  have rel : Match (Good g o n ξ) {s with nextTid := z.nextTid+1} {z with nextTid := z.nextTid+1} :=
    ⟨sh.status,sh.heap,sh.caps,rfl,sh.nextAddr,sh.threads⟩
  rw [sh.tid]
  have init {child k fn} (run : Conc.startThread k fn vs = some child) :
      child.frameId = 0 ∧ child.nextFrameId = 1 ∧ child.callStack = [] ∧
      child.stackUsed = 0 ∧ child.relView = .empty := by
    unfold Conc.startThread at run
    have len : (fn.paramVals.map Prod.fst).length = vs.length := by
      obtain ⟨_,gd,_⟩ := option_bind_some run
      exact Nat.beq_eq.mp (passed gd)
    rw [Output.bindVals _ len] at run
    cases run; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,i,j,l⟩ := init run
  obtain ⟨a',b',i',j',l'⟩ := init run'
  refine ⟨_,rfl,rfl,?_,pair.number d d' _,(fun bad => nomatch bad),rfl⟩
  dsimp only
  rw [a,b,i,j,l,a',b',i',j',l']
  exact rel.put _ (Stable.atLater link (.refl _))

theorem packEq {tag tag' : Option Nat} (h : Along g o n ξ e f x y t u) (read : Reads x y rs ss)
    (tags : Reads x y tag.toList tag'.toList) (disc) :
    Conc.packArm t tag rs disc = Conc.packArm u tag' ss disc := by
  cases disc with
  | unit => rfl
  | tag =>
    have len := tags.length
    cases tag <;> cases tag' <;> first | rfl | exact h.nat tags | cases len
  | nicheZero i | nicheNull i =>
    have rel := indexedRead read i
    dsimp only [Conc.packArm]
    generalize listGet rs i = a, listGet ss i = b at rel ⊢
    cases rel with
    | none => rfl
    | some p =>
      dsimp only [Simulation.someBind]
      first | rw [h.nat p] | rw [h.get p]

theorem openEq {pid p q pv pv' cap cap'} {tag tag' : Option Nat} {as bs : List OpenPackArmSpec} (read : Reads x y rs ss)
    (tags : Reads x y tag.toList tag'.toList) (eq : as.map armSize = bs.map armSize) :
    ArmSim g ft ft' x y (.brOpenPack pid p pv tag rs cap as) (.brOpenPack pid q pv' tag' ss cap' bs) := by
  intro o n ξ e f t u s z c _ sh h
  dsimp only [Conc.narrow]
  rw [g.packs]
  apply Runs.same; intro pd
  rw [packEq h read tags]
  apply Runs.same; intro i
  have rel := sameAt eq i
  cases ha : listGet as i <;> cases hb : listGet bs i <;> rw [ha,hb] at rel <;> cases rel <;> try exact Runs.fail
  rename_i size
  ·
    dsimp only [Simulation.someBind]
    apply Runs.thenRun (h.unpack read (congrArg Prod.fst size) (congrArg Prod.snd size))
    intro _ _ mid
    refine Runs.pure ⟨rfl,sh,?_,(fun bad => nomatch bad),rfl⟩
    dsimp only [dest]; rw [ha,hb]; exact mid

theorem Along.fieldsEq {as bs : List (Nat × Nat)} (h : Along g o n ξ e f x y t u)
    (eq : t.deps.get i = u.deps.get j) (len : as.length = bs.length)
    (l : clearFields i as = true) (r : clearFields j bs = true) (loc off : Nat) (fs : List FieldLayout) :
    fs.length = as.length →
    Along g o n ξ e f (fields x as) (fields y bs)
      ((as.zip fs).foldl (fun u ((a,b),fld) => u.field loc off i a b fld) t)
      ((bs.zip fs).foldl (fun u ((a,b),fld) => u.field loc off j a b fld) u) := by
  intro size
  have stable (v : ThreadState) (k a b : Nat) (fld) (ne : k ≠ a ∧ k ≠ b) :
      (v.field loc off k a b fld).deps.get k = v.deps.get k := by
    dsimp only [ThreadState.field,ThreadState.derived,ThreadState.set]
    have er (d : RegDep v.acqView) : (d.erase b).get k = d.get k := by
      dsimp only [RegDep.get,RegDep.erase]; rw [SortedMap.find?_erase_ne _ ne.2]
    rw [er,RegDep.get_other _ ne.1]
  induction as generalizing x y t u bs fs with
  | nil => cases bs <;> first | exact h | cases len
  | cons p as ih =>
    cases bs with
    | nil => cases len
    | cons q bs =>
      cases fs with
      | nil => cases size
      | cons fld fs =>
        obtain ⟨a,b⟩ := p
        obtain ⟨a',b'⟩ := q
        obtain ⟨l₁,l₂⟩ := Bool.and_eq_true_iff.mp l
        obtain ⟨r₁,r₂⟩ := Bool.and_eq_true_iff.mp r
        exact ih (h.field a b a' b' loc off fld eq)
          ((stable t i a b fld (of_decide_eq_true l₁)).trans
            (eq.trans (stable u j a' b' fld (of_decide_eq_true r₁)).symm))
          (Nat.succ.inj len) l₂ r₂ fs (Nat.succ.inj size)

theorem matchEq {tid one cap specs one' cap' specs'}
    (read : Reads x y [i] [j]) (ty : matchKind ft i = matchKind ft' j)
    (ok : compatible i specs j specs' = true) :
    ArmSim g ft ft' x y (.brMatch tid i one cap specs) (.brMatch tid j one' cap' specs') := by
  intro o n ξ e f t u s z c _ sh h
  dsimp only [Conc.narrow,Conc.matchArm]
  rw [← g.width,g.schema,sh.heap,h.ptr read,h.eff read]
  unfold matchKind at ty
  cases a : ft.valTy i <;> rw [a] at ty <;> try exact Runs.fail
  rename_i v; cases v <;> try exact Runs.fail
  rename_i v owner _ _; cases v <;> try exact Runs.fail
  cases b : ft'.valTy j <;> rw [b] at ty
  case none => cases owner <;> cases ty
  rename_i v; cases v <;> try (cases owner <;> cases ty)
  rename_i v owner' _ _; cases v <;> try (cases owner <;> cases ty)
  cases owner <;> cases owner' <;> cases ty
  all_goals
    dsimp only [Simulation.someBind]
    apply Runs.same; intro _
    apply Runs.same; intro cl
    apply Runs.same; rintro ⟨loc,off⟩
    apply Runs.same; intro _
    apply Runs.same; intro k
    apply Runs.same; intro arm
  · cases specs <;> cases specs' <;> try exact Runs.fail
    all_goals try exact False.elim (Bool.false_ne_true ok)
    rename_i as bs
    have eq : as.length = bs.length := of_decide_eq_true ok
    have hit := sameAt (fn := fun _ => ()) (as := as) (bs := bs)
      (mapSame eq ()) k
    dsimp only
    generalize listGet as k = a, listGet bs k = b at hit ⊢
    cases hit with
    | none => exact Runs.fail
    | some => exact armDone sh h (fun bad => nomatch bad)
  cases specs <;> cases specs' <;> try exact Runs.fail
  all_goals try exact False.elim (Bool.false_ne_true ok)
  rename_i as bs
  obtain ⟨ok,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨eq,l⟩ := Bool.and_eq_true_iff.mp ok
  have hit := sameAt (fn := List.length) (as := as) (bs := bs) (of_decide_eq_true eq) k
  dsimp only
  cases a : listGet as k with
  | none => exact Runs.fail
  | some ds =>
    rw [a] at hit
    cases b : listGet bs k <;> rw [b] at hit <;> cases hit
    rename_i ds' len
    dsimp only [Simulation.someBind]
    rw [len]
    intro out run
    obtain ⟨_,gd,run⟩ := option_bind_some run
    cases run
    have size := Nat.beq_eq.mp (passed gd)
    rw [gd]
    refine ⟨_,rfl,rfl,sh,?_,(fun bad => nomatch bad),rfl⟩
    dsimp only [dest]
    rw [a,b]
    exact h.fieldsEq (h.dependency read) len (allOk l _ (getMem a))
      (allOk r _ (getMem b)) _ _ _ (size.symm.trans len.symm)

/-! ## Validation of narrowing conditions -/

def checkNarrow (g : World) (ci : Clean g.src) (ft ft' : FuncTypes) (x y : Point) :
    (k k' : NarrowCond) → Check (ArmSim g ft ft' x y k k')
  | .brHasFeat isa _, .brHasFeat isa' _ =>
    if ok : isa = isa' then
      accept (by
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [sh.caps]
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brSwitch i m, .brSwitch i' m' =>
    if ok : m = m' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← h.nat r1]
          cases read : t.nat i with
          | none => exact Runs.fail
          | some v =>
            have learned := h.switched m read
            have other : (switchDest y i' m (min v m)).toPoint = y.toPoint := by
              unfold switchDest; split <;> try rfl
              unfold learnAt; split <;> rfl
            refine armDone (i := min v m) (act := .branch (min v m)) (act' := .branch (min v m)) sh ?_ (fun bad => nomatch bad)
            obtain ⟨D,_,_,a,b,ok,suf⟩ := learned.real
            refine ⟨⟨h.tid,h.done,h.joined,D,_,_,a,?_,ok,suf⟩,h.left,h.right⟩
            change StructOpt.Real g.src.wordWidth D (switchDest y i' m (min v m)).toPoint _ _
            rw [other]; exact b)
    else reject
  | .brSpawn fn rs .., .brSpawn fn' rs' .. =>
    if flag : ci.val = false then
      if eq : fn = fn' then (testReads x y rs rs').implies (by cases eq; exact spawn (ci.property.symm.trans flag)) else reject
    else reject
  | .brLt i j d, .brLt i' j' d' =>
    ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        split
        · exact armDone sh mid (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brLe i j d, .brLe i' j' d' =>
    ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
        rintro ⟨r1,r2⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.thenRun (h.move r1 d d')
        intro _ _ mid
        split
        · exact armDone sh mid (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brUnconsLen i _ a b d, .brUnconsLen i' _ a' b' d' =>
    (testReads x y [i] [i']).implies (by
        intro r1
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [← h.nat r1]
        cases read : t.nat i with
        | none => exact Runs.fail
        | some v =>
          dsimp only [Simulation.someBind]
          split
          · rename_i eq
            have hh := h.known (show t.nat i = some 0 by rw [read,Nat.beq_eq.mp eq])
            have learned : Along g o n ξ e f (learnAt x i 0) (learnAt y i' 0) t u := by
              unfold learnAt at *
              cases y.file.lookup i' <;> exact ⟨⟨hh.tid,hh.done,hh.joined,hh.real⟩,hh.left,hh.right⟩
            exact armDone sh (learned.set a a' _) (fun bad => nomatch bad)
          exact armDone sh ((h.set b b' _).number d d' _) (fun bad => nomatch bad))
  | .brTakeBytes i k _ a b, .brTakeBytes i' k' _ a' b' =>
    if ok : k = k' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          split
          · exact armDone sh ((h.set a a' _).number b b' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brLtIdx i j m _ _ a b d r, .brLtIdx i' j' m' _ _ a' b' d' r' =>
    ((testReads x y [i] [i']).both ((testReads x y [j] [j']).both (testReads x y [m] [m']))).implies (by
        rintro ⟨r1,r2,r3⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.nat r1,h.nat r2,h.nat r3]
        apply Runs.same; intro _
        apply Runs.same; intro _
        apply Runs.same; intro _
        split
        · exact armDone sh (h.split a b d a' b' d' _ _) (fun bad => nomatch bad)
        split <;> exact armDone sh ((h.split a b d a' b' d' _ _).number r r' _) (fun bad => nomatch bad))
  | .brAdj i m j d, .brAdj i' m' j' d' =>
    ((testReads x y [i] [i']).both ((testReads x y [j] [j']).both (testReads x y [m] [m']))).implies (by
        rintro ⟨r1,r2,r3⟩
        intro o n ξ e f t u s z c entries sh h
        dsimp only [Conc.narrow]
        rw [h.ptr r1,h.ptr r2,h.nat r3]
        apply Runs.same; rintro ⟨_,_⟩
        apply Runs.same; rintro ⟨_,_⟩
        apply Runs.same; intro _
        split
        · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
        exact armDone sh h (fun bad => nomatch bad))
  | .brAligned i al d, .brAligned i' al' d' =>
    if ok : al = al' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [sh.heap,h.addr r1]
          apply Runs.same; intro _
          split
          · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brDivLen i stride d, .brDivLen i' stride' d' =>
    if ok : stride = stride' then
      (testReads x y [i] [i']).implies (by
          intro r1
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [h.nat r1]
          apply Runs.same; intro _
          split
          · exact armDone sh (h.number d d' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brPoolCastPod ty i j a b, .brPoolCastPod ty' i' j' a' b' =>
    if ok : ty = ty' then
      ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← g.width,g.schema,sh.heap,h.nat r2,h.addr r1]
          apply Runs.same; intro _
          apply Runs.same; intro _
          apply Runs.same; intro _
          split
          · apply Runs.thenRun (h.move r1 a a')
            intro _ _ mid
            split
            · exact armDone sh (mid.number b b' _) (fun bad => nomatch bad)
            exact armDone sh h (fun bad => nomatch bad)
          apply Runs.same; intro _
          apply Runs.thenRun (h.move r1 a a')
          intro _ _ mid
          split
          · exact armDone sh (mid.number b b' _) (fun bad => nomatch bad)
          exact armDone sh h (fun bad => nomatch bad))
    else reject
  | .brNz i d, .brNz i' d' =>
    if ok : nzKind ft i = nzKind ft' i' then
      (testReads x y [i] [i']).implies (by
          intro r1
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← h.nat r1]
          cases read : t.nat i
          · exact Runs.fail
          rename_i v
          dsimp only [Simulation.someBind]
          have zero (bad : ¬ (v != 0) = true) :
              Along g o n ξ e f (learnAt x i 0) (learnAt y i' 0) t u := by
            have eq : v = 0 := by
              change ¬ (!(v == 0)) = true at bad
              cases be : v == 0
              · rw [be] at bad; exact False.elim (bad rfl)
              exact Nat.beq_eq.mp be
            have mid := h.known (show t.nat i = some 0 by rw [read,eq])
            unfold learnAt at *
            cases y.file.lookup i' <;> exact ⟨⟨mid.tid,mid.done,mid.joined,mid.real⟩,mid.left,mid.right⟩
          unfold nzKind at ok
          cases l : ft.valTy i <;> rw [l] at ok <;> try exact Runs.fail
          rename_i v; cases v <;> try exact Runs.fail
          case bits rep =>
            cases rep <;> try exact Runs.fail
            cases r : ft'.valTy i' <;> rw [r] at ok <;> try cases ok
            rename_i v; cases v <;> try cases ok
            rename_i rep; cases rep <;> try cases ok
            dsimp only [Simulation.someBind]
            apply Runs.thenRun (h.move r1 d d')
            intro _ _ mid
            split
            · exact armDone sh mid (fun bad => nomatch bad)
            rename_i bad; exact armDone sh (zero bad) (fun bad => nomatch bad)
          cases r : ft'.valTy i' <;> rw [r] at ok <;> try cases ok
          rename_i v; cases v <;> try cases ok
          case bits rep => cases rep <;> cases ok
          dsimp only [Simulation.someBind]
          split
          · exact armDone sh (h.set d d' _) (fun bad => nomatch bad)
          rename_i bad; exact armDone sh (zero bad) (fun bad => nomatch bad))
    else reject
  | .brOpenPack pid _ _ tag rs _ as, .brOpenPack pid' _ _ tag' rs' _ as' =>
    if ok : pid = pid' ∧ as.map armSize = as'.map armSize then
      ((testReads x y rs rs').both (testReads x y tag.toList tag'.toList)).implies (by
          rintro ⟨r1,r2⟩
          obtain ⟨rfl,h2⟩ := ok
          exact openEq r1 r2 h2)
    else reject
  | .brMatch tid i _ _ spec, .brMatch tid' i' _ _ spec' =>
    if ok : tid = tid' ∧ matchKind ft i = matchKind ft' i' ∧ compatible i spec i' spec' = true then
      (testReads x y [i] [i']).implies (by
          intro r1
          obtain ⟨rfl,h2,h3⟩ := ok
          exact matchEq r1 h2 h3)
    else reject
  | .brAllocCell i j al _ _ _ a b d .., .brAllocCell i' j' al' _ _ _ a' b' d' .. =>
    if ok : al = al' then
      ((testReads x y [i] [i']).both (testReads x y [j] [j'])).implies (by
          rintro ⟨r1,r2⟩
          cases ok
          intro o n ξ e f t u s z c entries sh h
          dsimp only [Conc.narrow]
          rw [← g.width,h.nat r1,h.nat r2,sh.nextAddr]
          apply Runs.same; intro _
          split
          · exact armDone sh h (fun bad => nomatch bad)
          apply Runs.same; intro _
          unfold Conc.allocate
          rw [sh.heap,sh.nextAddr]
          cases z.heap.allocBlock g.src.wordWidth _ _ _ false with
          | none => exact armDone sh h (fun bad => nomatch bad)
          | some p =>
            obtain ⟨l,heap⟩ := p
            exact armDone (sh.alloc _ _) (h.alloc a b d a' b' d' _ _) (fun bad => nomatch bad))
    else reject
  | _,_ => reject

/-! ## Schedules and program entry -/

/-! Source choices may stutter. A stack overflow on the target must have
an actual corresponding source event, even though its outcome is a trap. -/
open StructOpt (Tables)
def AllEntries (g : World) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Corr g [] (Start g.src f) (Start g.src d)

def Fits (g : World) (K : Nat) :=
  ∀ i f, g.src.lookupFunc? i = some f →
    ∃ d, g.dst.lookupFunc? i = some d ∧ d.paramVals = f.paramVals ∧
      Bounded g [] (Start g.src f) (Start g.src d) K

theorem AllEntries.fits (h : AllEntries g) : ∃ K, Fits g K := by
  obtain ⟨K,b⟩ := StructOpt.funcBound (p := g.src) (P := fun f k =>
    ∃ d, g.dst.lookupFunc? f.id = some d ∧ d.paramVals = f.paramVals ∧
      Bounded g [] (Start g.src f) (Start g.src d) k) (by
        intro f get
        obtain ⟨d,x,y,k,p⟩ := h _ _ get
        exact ⟨k,d,x,y,p⟩)
  refine ⟨K,?_⟩
  intro i f get
  have id : (f.id == i) = true := List.find?_some (p := fun x : Func => x.id == i) get
  have eq : f.id = i := Nat.beq_eq.mp id
  obtain ⟨k,le,d,x,y,p⟩ := b i f get
  exact ⟨d,eq ▸ x,y,p.mono le⟩

theorem entries (o : Options) (all : Fits g o.budget) (n) : EntriesOK g o n := by
  induction n with
  | zero =>
    intro i f get
    obtain ⟨_,x,y,_⟩ := all _ _ get
    exact ⟨_,x,y,zeroSat⟩
  | succ n ih =>
    intro i f get
    obtain ⟨_,x,y,corr⟩ := all _ _ get
    exact ⟨_,x,y,corr o n 0 0 (by omega) (by omega) ih (fun _ m => nomatch m)⟩

variable {args : List RawVal} {code : List (FuncId × PhysAddr)} {addr : PhysAddr}
  {caps : IsaFeat → Bool}

theorem initialPair {fn fn'} (l : Conc.startThread 0 fn args = some t)
    (r : Conc.startThread 0 fn' args = some u) (same : fn'.paramVals = fn.paramVals)
    (sat : Satisfies g o n (Start g.src fn) (Start g.src fn')) : Pair (Good g o n ξ) t u := by
  have a := l
  have b := r
  unfold Conc.startThread at a b
  have len : (fn.paramVals.map Prod.fst).length = args.length := by
    obtain ⟨_,gd,_⟩ := option_bind_some a
    exact Nat.beq_eq.mp (passed gd)
  rw [Output.bindVals _ len] at a
  rw [same,Output.bindVals _ len] at b
  cases a; cases b
  let d : RegDep View.empty := Output.clear .empty (fn.paramVals.map Prod.fst)
  apply Stable.atLater (a := ξ) _ (.refl _)
  exact startPair 0 1 0 1 (fs := []) (gs := []) (cv := .empty) (rv := .empty) l r same rfl d d
    (fun _ => rfl) rfl rfl rfl ⟨_,View.bot _⟩ ⟨_,View.bot _⟩ rfl (Nat.zero_le _) (fun _ _ _ _ => emptyStack)
    (fun _ i => View.antisymm (d.get_le i) (View.bot _)) sat

theorem init (main : g.dst.main = g.src.main)
    (heap : ViewHeap.initStatic g.dst code addr = ViewHeap.initStatic g.src code addr)
    (run : initConcState g.src args code addr caps = some s) (o : Options) (n) (all : Fits g o.budget) :
    ∃ z, initConcState g.dst args code addr caps = some z ∧ Match (Good g o n ξ) s z := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,hs,run⟩ := option_bind_some run
  obtain ⟨_,st,run⟩ := option_bind_some run
  cases run
  obtain ⟨_,hit,same,corr⟩ := entries o all n _ _ get
  obtain ⟨_,su⟩ := startBoth st same
  unfold initConcState
  rw [gd,main,hit,heap,hs,Simulation.someBind,Simulation.someBind,Simulation.someBind,su]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k
  dsimp only
  by_cases eq : k = 0
  · subst k
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .some (initialPair st su same corr)
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq]
  exact .none

theorem refineRuns (tables : Tables g) (all : AllEntries g) (iface : EntryInterface g.src g.dst)
    (heap : ViewHeap.initStatic g.dst code addr = ViewHeap.initStatic g.src code addr)
    (valid : verifyProg g.dst = .ok ())
    (left : initConcState g.src args code addr caps = some s)
    (right : initConcState g.dst args code addr caps = some z)
    (mm ext limit)
    (ground : (Execution.mk g.src g.left mm ext limit).Grounded s args code addr caps) :
    (Execution.mk g.src g.left mm ext limit).Refines ⟨g.dst,g.right,mm,ext,limit⟩ s z := by
  obtain ⟨K,fits⟩ := all.fits
  let o : Options := ⟨mm,ext,limit,false,K⟩
  have same := iface.heap left right
  obtain ⟨f,log,i,w0,w,main,entry⟩ := ground.entry
  obtain ⟨fn,hit,typed⟩ := iface.initEntry main entry
  have codeOK := iface.code ground.addresses
  rw [← same] at codeOK typed
  have oracle : ExternOracleWf g.dst.hasExtern g.dst.externs ext := by
    rw [iface.foreign,iface.externs]
    exact ground.oracleWf
  have target : (g.B o).Grounded z args code addr caps :=
    .of_entry valid tables.dst right codeOK hit typed oracle
  have running : s.status = .running := by
    iterate 4 obtain ⟨_,_,left⟩ := option_bind_some left
    cases left; rfl
  obtain ⟨env,gh,idx,model⟩ := ground.wf.model running
  have rel (n) : Running g o n s z := by
    obtain ⟨_,eq,h⟩ := init (ξ := ⟨s,gh⟩) iface.main heap left o n fits
    cases eq.symm.trans right
    exact ⟨ground.safe limit,target.wf,gh,env,⟨ground.wf,idx,model,EmptyGhosts.initial left⟩,h⟩
  refine Execution.PrefixRefines.limit ?_
    (MemOptConc.Replay.indexed (o := o) tables rfl ground.extFrame target.extContract) ?_ running
  case refine_2 =>
    intro n
    obtain ⟨sf,wf,gh,env,hist,p⟩ := rel n
    exact ⟨sf,wf,gh,env,hist,p,p.threads⟩
  apply Execution.PrefixRefines.ofReplay (target.safe limit)
  intro cs legal
  exact schedules (o := o) (cs := cs) tables rfl ground.extFrame target.extContract (rel _) legal

open StructOpt (Silent coverSound mappings subsumes quiet)

theorem skipLeft {b : StructOpt.CodeAt} (st : Silent g.src g.left (plain a₁) b 0)
    (tail : Corr g (unlock Γ) (⟨b.1,a₁.1.clear.facts⟩,b.2) b₁) : Corr g Γ a₁ b₁ := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o m debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  obtain ⟨ft,v,act,ty,same,hv,_,silent,ch,run⟩ := st.run ht pick.left
  have ad := ch s c (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left
  apply pick.skip (by omega) ty ad (act := act) _ same (quiet := silent)
  · intro η arr
    exact (tail o m (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair hv hu (suf.change arr.2.2.1) (valid.forget arr.2.2.1 _)
      (same.1.trans (pick.tid.trans pick.tid'.symm))
      (same.2.1.trans (pick.left.1.trans pick.right.1.symm))
      (same.2.2.trans (pick.left.2.trans pick.right.2.symm))
  rw [run,ite_eq_right (fun k => k.1 rfl)]

theorem skipRight (st : Silent g.dst g.right (plain b₁) (plain b₂) 0)
    (tail : Corr g (advanceTarget Γ) a₁ b₂) : Corr g Γ a₁ b₁ := by
  obtain ⟨k,tail⟩ := tail
  refine ⟨k+1,?_⟩
  apply build
  intro o n L B ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have post : Satisfies g o n a₁ b₂ 0 (B+1) := by
    cases n with
    | zero => exact zeroSat
    | succ n => exact tail o n 0 (B+1) (by omega) (by omega) entries.down hyp.right
  obtain ⟨ft,v,act,ty,same,hv,ne,silent,_,run⟩ := st.run (D := D) (t := u) (fs := gs) (by rw [← g.width]; exact hu) pick.right
  rw [← g.width] at hv
  have pair := post.pair ht hv suf.down valid
    (pick.tid.trans (same.1.trans pick.tid').symm)
    (pick.left.1.trans (same.2.1.trans pick.right.1).symm)
    (pick.left.2.trans (same.2.2.trans pick.right.2).symm)
  refine .inr ⟨s,install z c.tid v,⟨c.tid,act⟩,
    ⟨0,Nat.zero_le _,Execution.Path.empty silent,fun _ => ⟨by omega,rfl,_,_,pick.src,rfl,pair⟩⟩,
    pick.safe,?_,ne,pick.rel.status,pick.rel.heap,?_⟩
  · change stepConc g.dst g.right o.mm o.ext o.limit z c = _
    rw [enabled pick.ad pick.dst ty,run,ite_eq_right (fun k => k.1 rfl)]
  intro _
  obtain ⟨env,hist⟩ := pick.hist
  refine ⟨ξ.ghost,env,hist,?_⟩
  rw [show (⟨s,ξ.ghost⟩ : Snap) = ξ by rw [← pick.current]]
  exact pick.rel.pcRight pick.src (pair.weaken (fun h => Grade.relax h (Nat.zero_le _) (Nat.zero_le _)))

theorem cut {a b : CodeAt} (body : Corr g Γ a₁ b₁)
    (tail : Corr g (⟨a₁,b₁,false,false⟩::Γ) a b) : Corr g Γ a b := by
  obtain ⟨l,body⟩ := body
  obtain ⟨r,tail⟩ := tail
  refine ⟨r+l,?_⟩
  intro o n L B a b entries hyp
  apply tail o n L B (by omega) (by omega) entries
  intro i mem
  cases mem with
  | head =>
    exact body o n (L+r) (B+r) (by omega) (by omega) entries (hyp.mono (by omega) (by omega) (by omega))
  | tail _ m => exact hyp.mono (l := L) (r := B) (Nat.le_add_right r l) (by omega) (by omega) _ m

theorem loopCut (body : Corr g (⟨a₁,b₁,true,true⟩::Γ) a₁ b₁) : Corr g Γ a₁ b₁ := by
  obtain ⟨k,body⟩ := body
  refine ⟨k+k,?_⟩
  intro o n L B a b entries hyp
  suffices Satisfies g o (n+1) a₁ b₁ (max L k) (max B k) from
    this.relax (Nat.le_max_left ..) (Nat.le_max_left ..)
  have tail : Hyp g o (n+1) (max L k) (max B k) k Γ :=
    hyp.mono (by omega) (by omega) (by omega)
  clear hyp
  induction n with
  | zero =>
    apply body o 0 _ _ (by omega) (by omega) entries
    intro i mem
    cases mem with
    | head => exact zeroSat
    | tail _ m => exact tail _ m
  | succ n ih =>
    apply body o (n+1) _ _ (by omega) (by omega) entries
    intro i mem
    cases mem with
    | head =>
      have q := ih entries.down tail.down
      exact q.relax (by dsimp; omega) (by dsimp; omega)
    | tail _ m => exact tail _ m

abbrev Recur (g : World) := Bool → ∀ Γ, Go g Γ

def Halt (g : World) (o : Options) (n : Nat) (ξ : Snap) (v w : Conc.Change) :=
  Match (Good g o n ξ) v.1 w.1 ∧ v.1.status ≠ .running ∧ w.2.2 ≠ .stackOverflow ∧ observeAction v.2.2 = observeAction w.2.2

theorem terminal (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (pl : StructOpt.Plain e = true)
    (sim : ∀ {o n ξ t u s z c}, Match (Good g o n ξ) s z → Along g o n ξ e f x y t u →
      Runs (Halt g o n ξ) (Conc.transition g.src ft o.mm o.ext (o.bound g.src.wordWidth) s t c)
        (Conc.transition g.dst ft' o.mm o.ext o.limit z u c)) : Corr g Γ (x,e) (y,f) := by
  refine ⟨0,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR _ _ ht hu suf valid pick
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (pick.choice (plainChoice ht.pc pl))
  intro v w act tr
  obtain ⟨⟨_,_,_⟩,run,sh,stop,ne⟩ := sim pick.rel (along pick ht hu suf valid) _ tr
  exact ⟨_,_,_,run,sh,fun _ arr => False.elim (stop arr.2.2.2),ne⟩

def checkArmsLog (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (go : TraceGo g (unlock Γ)) (n : Nat) :
    (es fs : List Expr) → Logged (∀ i e, listGet es i = some e →
      ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) ((dest x k (n+i)).clear,e) (dest y k' (n+i),f))
  | [], [] => .plain (accept (fun _ _ h => nomatch h))
  | e::es, f::fs =>
    (((go ((dest x k n).clear,e) (dest y k' n,f)).via (.arm n)).both
      (checkArmsLog g Γ x y k k' go (n+1) es fs)).implies (by
        intro h i a get
        cases i with
        | zero => cases get; exact ⟨_,rfl,h.1⟩
        | succ i =>
          rw [show n + i.succ = n+1+i by rw [Nat.add_comm n 1,Nat.add_assoc,
            Nat.add_comm 1 (n+i),Nat.add_succ]]
          exact h.2 i a get)
  | _,_ => .reject

@[inline] def checkArms (g : World) (Γ : List Goal) (x y : Point) (k k' : NarrowCond)
    (go : ∀ a b, Check (Corr g (unlock Γ) a b)) (n : Nat) :
    (es fs : List Expr) → Check (∀ i e, listGet es i = some e →
      ∃ f, listGet fs i = some f ∧ Corr g (unlock Γ) ((dest x k (n+i)).clear,e) (dest y k' (n+i),f)) :=
  fun es fs => (checkArmsLog g Γ x y k k' (plainGo go) n es fs).toCheck

def syncCheckLog (g : World) (ci : Clean g.src) (Γ : List Goal) (x y : Point) (go : TraceGo g (unlock Γ))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Logged (Corr g Γ (x,e) (y,f))
  | .ret rs .., .ret ss .. =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ x.scope.hwDepth = 0 ∧ y.scope.hwDepth = 0 then
      Logged.plain <| (testReads x y rs ss).implies (retCorr lt rt ok.1 ok.2.1 ok.2.2.1 ok.2.2.2)
    else .reject
  | .step (.pure op rs d) e,.step (.pure op' ss d') f =>
    if ok : stripFeat op = stripFeat op' ∧ width ft op rs = width ft' op' ss then
      stepCheckLog (unaryGo go) lt rt e f (pureDest x rs d) (y.write d') (by unfold Enable; intros; trivial)
        ((testReads x y rs ss).implies fun h => pureStep h ok.1 ok.2)
    else .reject
  | .step (.ghost i) e,.step (.ghost j) f => (checkGhostLog go lt rt e f i j).via .unary
  | .step (.mem i) e,.step (.mem j) f => (checkMemLog go lt rt e f i j).via .unary
  | .step (.effect i) e,.step (.effect j) f => (checkEffectLog go lt rt e f i j).via .unary
  | .exit i _,.exit j _ =>
    Logged.plain <| (testReads x y [i] [j]).implies (by
      intro r
      apply terminal lt rt rfl
      intro o n ξ t u s z c sh h
      rw [Conc.transition,Conc.transition,h.left,h.right]
      dsimp only
      rw [h.word r]
      apply Runs.same; intro _
      exact Runs.pure ⟨sh.stop _,(fun bad => nomatch bad),(fun bad => nomatch bad),rfl⟩)
  | .trap _,.trap _ => Logged.plain <| accept (by
      apply terminal lt rt rfl
      intro o n ξ t u s z c sh h
      rw [Conc.transition,Conc.transition,h.left,h.right]
      exact Runs.pure ⟨sh.stop _,(fun bad => nomatch bad),(fun bad => nomatch bad),rfl⟩)
  | .tailCall k rs ..,.tailCall l ss .. =>
    if flag : ci.val = true → cleanArgs x (selfArgs k ++ rs) = true then
      if ok : x.stack = [] ∧ y.stack = [] ∧ x.scope.hwDepth = 0 ∧ y.scope.hwDepth = 0 then
        Logged.plain <| ((testTarget x y k l).both (testReads x y rs ss)).implies fun h =>
          tailCorr (fun h => flag (ci.property.trans h)) lt rt ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 h.1 h.2
      else .reject
    else .reject
  | .call (.extern i) rs _ ds _ _ _ e,.call (.extern j) ss _ ds' _ _ _ f =>
    if ok : x.stack = [] ∧ y.stack = [] ∧ i = j ∧ g.src.hasExtern = true ∧ ds.length = ds'.length then
      match get : g.src.lookupExtern? i with
      | some _ => ((testReads x y rs ss).along (unaryGo go ((many x ds).clear,e) (many y ds',f))).implies (by
          obtain ⟨xs,ys,rfl,flag,len⟩ := ok
          intro h; exact externalCorr lt rt xs ys flag get h.1 len h.2)
      | none => .reject
    else .reject
  | .call k rs _ ds _ _ _ e,.call l ss _ ds' _ _ _ f =>
    if flag : ci.val = true → cleanArgs x (selfArgs k ++ rs) = true then
      if ok : x.stack = [] ∧ y.stack = [] ∧ ds.length = ds'.length then
        ((testTarget x y k l).along ((testReads x y rs ss).along
          (unaryGo go ((many x.clear ds).clear,e) (many y ds',f)))).implies fun h =>
            callCorr (fun h => flag (ci.property.trans h)) lt rt ok.1 ok.2.1 h.1 h.2.1 ok.2.2 h.2.2
      else .reject
    else .reject
  | .branch k es,.branch k' fs =>
    ((checkNarrow g ci ft ft' x y k k').along (checkArmsLog g Γ x y k k' go 0 es fs)).implies (by
      intro h; apply branchCorr lt rt h.1
      intro i e hit
      have out := h.2 i e hit
      rw [Nat.zero_add] at out; exact out)
  | .threadJoin i _ rs _ _ e,.threadJoin j _ ss _ _ f =>
    if len : ss.length = rs.length then
      ((testReads x y [i] [j]).along (unaryGo go ((many x rs).clear,e) (many y ss,f))).implies
        fun h => joinCorr lt rt h.1 len h.2
    else .reject
  | _,_ => .reject

@[inline] def syncCheck (g : World) (ci : Clean g.src) (Γ : List Goal) (x y : Point) (go : ∀ a b, Check (Corr g (unlock Γ) a b))
    {ft ft'} (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Check (Corr g Γ (x,e) (y,f)) :=
  fun e f => (syncCheckLog g ci Γ x y (plainGo go) lt rt e f).toCheck

/-! ## Single-sided evaluation

A symbol represents a value paired with its exact dependency view. Reads
through an alias therefore work for addresses and fences as well as words. -/

variable {op : PureOp} {d r : Nat} {raw : RawHeap} {v₀ : RawVal}

def argWidth (ww : WordWidth) (ft : FuncTypes) (op : PureOp) (rs : List Nat) : IntWidth :=
  match width ft op rs with
  | some (.bits (.int w)) => w
  | _ => ww.intWidth

private theorem depRead (a : Real ww D x t fs) (hit : rs.mapM (fun d => x.file.lookup d) = some js) :
    t.deps.joinDeps rs = joins (js.map D.dep) := by
  rw [← a.deps.read hit]
  clear hit
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [RegDep.joinDeps,List.map_cons,joins,ih]

private theorem popRead {α β : Type} {f : α → Option β} {r : α} {rs js}
    (hit : (r::rs).mapM f = some js) :
    ∃ k ks, js = k::ks ∧ f r = some k ∧ rs.mapM f = some ks := by
  rw [Verify.mapM_cons] at hit
  obtain ⟨_,i,hit⟩ := option_bind_some hit
  obtain ⟨_,j,hit⟩ := option_bind_some hit
  cases hit
  exact ⟨_,_,rfl,i,j⟩

private theorem readW (a : Real ww D x t fs) (get : x.file.lookup r = some i) {w}
    (v : t.word r = some w) : D.val i = .word w := by
  rw [ThreadState.word,a.regs.get get] at v
  generalize D.val i = z at v ⊢
  cases z <;> cases v
  rfl

theorem evalRead (a : Real ww D x t fs) (ind : independent op = true)
    (hit : rs.mapM (fun d => x.file.lookup d) = some js)
    (run : Conc.evalPure ww ft raw t rs op = some v₀) :
    eval (argWidth ww ft op rs) (stripFeat op) (js.map D.val) = some v₀ := by
  cases op <;> try cases ind
  case simd =>
    rw [Conc.evalPure,a.regs.read hit] at run
    exact run
  case const =>
    cases rs with
    | nil => cases hit; exact run
    | cons => cases run
  case toWord | unop =>
    match rs with
    | [a₀] =>
      obtain ⟨_,_,rfl,g,z⟩ := popRead hit
      cases z
      obtain ⟨_,v,eq⟩ := option_bind_some run
      rw [List.map_cons,readW (x := x) a g v]
      cases ww <;> exact eq
    | [] | _::_::_ => cases run
  case alu =>
    match rs with
    | [r₁,r₂] =>
      obtain ⟨_,_,rfl,g,h⟩ := popRead hit
      obtain ⟨_,_,rfl,k,z⟩ := popRead h
      cases z
      obtain ⟨ty,tyEq,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,v,run⟩ := option_bind_some run
      obtain ⟨_,u,eq⟩ := option_bind_some run
      rw [List.map_cons,List.map_cons,readW (x := x) a g v,readW (x := x) a k u,
        argWidth,width,tyEq]
      exact eq
    | [] | [_] | _::_::_::_ => cases run
  case divNz =>
    match rs with
    | [r₁,r₂] =>
      obtain ⟨_,_,rfl,g,h⟩ := popRead hit
      obtain ⟨_,_,rfl,k,z⟩ := popRead h
      cases z
      obtain ⟨y,u,run⟩ := option_bind_some run
      obtain ⟨_,nz,run⟩ := option_bind_some run
      obtain ⟨_,v,eq⟩ := option_bind_some run
      rw [List.map_cons,List.map_cons,readW (x := x) a g v,readW (x := x) a k u]
      cases he : (y.toNat == 0)
      · unfold stripFeat
        rw [List.reverse_nil,List.map_nil,eval,evalAt,he]; cases ww <;> exact eq
      · have bad : (!(y.toNat == 0)) = true := passed nz
        rw [he] at bad; cases bad
    | [] | [_] | _::_::_::_ => cases run
  case select =>
    match rs with
    | [c,r₁,r₂] =>
      obtain ⟨_,_,rfl,j,h⟩ := popRead hit
      obtain ⟨_,_,rfl,g,h⟩ := popRead h
      obtain ⟨_,_,rfl,k,z⟩ := popRead h
      cases z
      obtain ⟨_,p,run⟩ := option_bind_some run
      obtain ⟨_,v,run⟩ := option_bind_some run
      obtain ⟨_,u,eq⟩ := option_bind_some run
      rw [List.map_cons,List.map_cons,List.map_cons,readW (x := x) a j p,
        readW (x := x) a g v,readW (x := x) a k u]
      exact eq
    | [] | [_] | [_,_] | _::_::_::_::_ => cases run

def typedArgs : PureOp → Bool
  | .alu .. | .unop .. | .select .. | .toWord => true
  | _ => false

def bounds (ft : FuncTypes) (x : Point) (op : PureOp) (rs : List Nat) : List Fact :=
  if typedArgs op then rs.filterMap fun r => do
    let .bits (.int w) ← ft.valTy r | none
    return .bound (← x.file.lookup r) w
  else []

theorem readBounds (a : Real ww D x t fs) (wf : ConcStateWf p ts s) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (ty : ts.get t.funcId = some ft)
    (pc : t.expr = .step (.pure op rs d) e) : ∀ z ∈ bounds ft x op rs, z.ok ξ tid D := by
  intro z m
  unfold bounds at m
  split at m
  case isFalse => cases m
  rename_i kind
  obtain ⟨_,_,tg,_,act⟩ := SoundnessControl.select wf ad get
  cases act.ty.symm.trans ty
  have tr := act.trace
  rw [pc] at tr
  obtain ⟨_,run,_,_⟩ := tr.step_inv
  obtain ⟨_,chk,_⟩ := option_bind_some run
  obtain ⟨r,m,eq⟩ := filtered m
  have live : ∃ v, tg.ctx.val r = some v := by
    cases op <;> try cases kind
    all_goals
      unfold Verify.pureType at chk
      obtain ⟨_,vals,_⟩ := option_bind_some chk
      obtain ⟨v,_,hit⟩ := (Transfer.subMem vals).1 _ m
      exact ⟨v,hit⟩
  obtain ⟨v,hit⟩ := live
  rw [tr.agrees.values _ _ hit,Option.bind_eq_bind,Option.bind_some] at eq
  cases v <;> try cases eq
  case bits rep =>
    cases rep <;> try cases eq
    obtain ⟨_,lk,out⟩ := option_bind_some eq
    cases out
    obtain ⟨v,reg,sat,_⟩ := act.act.regsSat _ _ hit
    cases v <;> try cases sat
    exact ⟨_,Option.some.inj ((a.regs.get lk).symm.trans reg),sat⟩

/-- Evidence returned by local deduction. The predicate is erased. -/
def Entails (L : Store) (P : Data → Prop) : Prop :=
  ∀ {D : Data} {ξ : Snap} {tid}, Valid ξ tid D L → P D

abbrev Choice (L : Store) (i : Nat) :=
  {j : Nat // Entails L fun D => D.val i = D.val j ∧ D.dep i = D.dep j}

abbrev Derive (L : Store) :=
  {z : Fact // ∀ {D : Data} {ξ : Snap} {tid}, Valid ξ tid D L → z.ok ξ tid D}

def extend (L : Store) (new : Option (Derive L)) : Store :=
  match new with
  | none => L
  | some z => L.add z.val

theorem Valid.extend (ok : Valid ξ tid D L) (new : Option (Derive L)) :
    Valid ξ tid D (Replay.extend L new) := by
  cases new with
  | none => exact ok
  | some z => exact ok.add (z.property ok)

def constant (L : Store) (i : Nat) : Option {v : RawVal // Fact.literal i v ∈ L} :=
  match h : (L.read i).find? (fun z => match z with | .literal j _ => j == i | _ => false) with
  | some (.literal j v) =>
    if eq : j = i then some ⟨v,by subst j; exact List.mem_of_find?_eq_some h⟩ else none
  | _ => none

def inputs (L : Store) : (rs : List Nat) →
    Option {vs : List RawVal // Entails L fun D => rs.map D.val = vs}
  | [] => some ⟨[],fun _ => rfl⟩
  | r::rs => do
    let x ← constant L r
    let xs ← inputs L rs
    return ⟨x.val::xs.val,by
      intro D ξ tid ok
      rw [List.map_cons,xs.property ok,show D.val r = x.val from ok _ x.property]⟩

def fold (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) : Option (Derive L) := do
  if app : Fact.app 0 w op js ∈ L then
    let vs ← inputs L js
    match run : eval w op vs.val with
    | some v => return ⟨.literal 0 v,by
        intro D ξ tid ok
        have eq := (ok _ app).1
        rw [vs.property ok] at eq
        exact Option.some.inj (eq.symm.trans run)⟩
    | none => none
  else none

def equalConst (L : Store) : Option (Choice L 0) := do
  if clean : Fact.clean 0 ∈ L then
    let x ← constant L 0
    match (L.constants x.val).find? (fun z => match z with
      | .literal i v => decide (i ≠ 0 ∧ v = x.val ∧ Fact.clean i ∈ L)
      | _ => false) with
    | some (.literal i v) =>
      if h : v = x.val ∧ Fact.clean i ∈ L ∧ Fact.literal i v ∈ L then
        return ⟨i,by
          intro D ξ tid ok
          have a : D.val 0 = x.val := ok _ x.property
          have b : D.val i = v := ok _ h.2.2
          exact ⟨a.trans (h.1.symm.trans b.symm),Eq.trans (ok _ clean) (Eq.symm (ok _ h.2.1))⟩⟩
      else none
    | _ => none
  else none

def findApp (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) :
    Option {i : Nat // Fact.app i w op js ∈ L} :=
  match (L.equations op js).find? (fun z => match z with
    | .app i k p is => decide (i ≠ 0 ∧ k = w ∧ p = op ∧ is = js)
    | _ => false) with
  | some (.app i _ _ _) =>
    if h : Fact.app i w op js ∈ L then some ⟨i,h⟩
    else none
  | _ => none

def reuse (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) :
    Option (Choice L 0) := do
  if h : Fact.app 0 w op js ∈ L then
    let i ← findApp L w op js
    return ⟨i.val,by
      intro D ξ tid ok
      exact ⟨Option.some.inj ((ok _ h).1.symm.trans (ok _ i.property).1),
        (ok _ h).2.symm.trans (ok _ i.property).2⟩⟩
  else none

/-! ## Bit arithmetic

Unroll the primitive using its structural counter as in SeedX86Proof.
This keeps the proof independent of the generated recursion equation. -/
namespace Bits
private def count (p : (_ : Nat) ×' Nat) : Nat := PSigma.casesOn p fun n _ => n

private def bitsStep (f : Bool → Bool → Bool) (p : (_ : Nat) ×' Nat)
    (recur : ∀ q, count q < count p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p => (∀ q, count q < count p → Nat) → Nat) p
    (fun x y go =>
      if h : x = 0 then (if _ : f false true = true then y else 0)
      else if _ : y = 0 then (if _ : f true false = true then x else 0)
      else
        let r := go ⟨x/2,y/2⟩ (Nat.bitwise_rec_lemma h)
        if _ : f (decide (x%2 = 1)) (decide (y%2 = 1)) = true then r+r+1 else r+r)
    recur

private def bits (f : Bool → Bool → Bool) (k x y : Nat) (lt : x < k) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) count (bitsStep f) k ⟨x,y⟩ lt

private theorem bitsSucc (f : Bool → Bool → Bool) (k x y : Nat) (lt : x < k+1) :
    bits f (k+1) x y lt =
      if h : x = 0 then (if _ : f false true = true then y else 0)
      else if _ : y = 0 then (if _ : f true false = true then x else 0)
      else
        let r := bits f k (x/2) (y/2)
          (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma h) (Nat.le_of_lt_succ lt))
        if _ : f (decide (x%2 = 1)) (decide (y%2 = 1)) = true then r+r+1 else r+r := rfl

private theorem bitsEq (f : Bool → Bool → Bool) (k l x y : Nat) (hk : x < k) (hl : x < l) :
    bits f k x y hk = bits f l x y hl := by
  induction k generalizing l x y with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      rw [bitsSucc,bitsSucc]
      split
      · rfl
      · rename_i ne
        split
        · rfl
        · have e := ih l (x/2) (y/2)
            (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma ne) (Nat.le_of_lt_succ hk))
            (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma ne) (Nat.le_of_lt_succ hl))
          exact congrArg (fun r => if _ : f (decide (x%2 = 1)) (decide (y%2 = 1)) = true
            then r+r+1 else r+r) e

private theorem bitsFuel (f : Bool → Bool → Bool) (k x y : Nat) (lt : x < k) :
    Nat.bitwise f x y = bits f k x y lt := by
  have h : x < WellFounded.Nat.eager (x+1) := by
    rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _
  exact Eq.trans (by rfl') (bitsEq f _ k x y h lt)

private theorem bitsUnroll (f : Bool → Bool → Bool) (x y : Nat) :
    Nat.bitwise f x y =
      if x = 0 then (if f false true then y else 0)
      else if y = 0 then (if f true false then x else 0)
      else
        let r := Nat.bitwise f (x/2) (y/2)
        if f (decide (x%2 = 1)) (decide (y%2 = 1)) then r+r+1 else r+r := by
  rw [bitsFuel f _ _ _ (Nat.lt_succ_self x)]
  rw [bitsSucc]
  by_cases hx : x = 0
  · rw [dite_eq_left hx,ite_eq_left hx]; split <;> rfl
  rw [dite_eq_right hx,ite_eq_right hx]
  by_cases hy : y = 0
  · rw [dite_eq_left hy,ite_eq_left hy]; split <;> rfl
  rw [dite_eq_right hy,ite_eq_right hy,bitsFuel f _ _ _ (Nat.bitwise_rec_lemma hx)]
  split <;> rfl

private theorem lowBit (x : Nat) :
    (decide (x % 2 = 1)).toNat + 2*(x/2) = x := by
  have e := Nat.mod_add_div x 2
  rcases Nat.mod_two_eq_zero_or_one x with eq|eq <;> rw [eq] at e ⊢ <;> exact e

private theorem bitsRec {f : Bool → Bool → Bool} (zero : f false false = false) (x y : Nat) :
    Nat.bitwise f x y = (f (decide (x%2 = 1)) (decide (y%2 = 1))).toNat +
      2 * Nat.bitwise f (x/2) (y/2) := by
  rw [bitsUnroll]
  split
  · subst x
    rw [bitsUnroll,ite_eq_left (show 0/2 = 0 from rfl)]
    change _ = (f false (decide (y%2 = 1))).toNat + _
    cases e : f false true <;> cases b : decide (y%2 = 1) <;>
      (first | rw [zero] | rw [e]) <;> try rfl
    all_goals have h := lowBit y; rw [b] at h; exact h.symm
  split
  · subst y
    have right : Nat.bitwise f (x/2) (0/2) = if f true false then x/2 else 0 := by
      rw [bitsUnroll]
      split
      · rename_i eq; rw [eq]; split <;> split <;> rfl
      · rfl
    rw [right]
    change _ = (f (decide (x%2 = 1)) false).toNat + _
    cases e : f true false <;> cases b : decide (x%2 = 1) <;>
      (first | rw [zero] | rw [e]) <;> try rfl
    all_goals have h := lowBit x; rw [b] at h; exact h.symm
  · dsimp only
    rw [Nat.two_mul,Nat.add_comm (Bool.toNat _)]
    cases f (decide (x%2 = 1)) (decide (y%2 = 1)) <;> rfl


private theorem highBits {f : Bool → Bool → Bool} (low : ∀ b, f b false = b)
    (k x y : Nat) :
    Nat.bitwise f x (2^k*y) =
      x % 2^k + 2^k * Nat.bitwise f (x / 2^k) y := by
  induction k generalizing x with
  | zero => rw [Nat.pow_zero,Nat.mod_one,Nat.div_one,Nat.one_mul,Nat.one_mul,Nat.zero_add]
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,bitsRec (low false),Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by decide)]
    change (f _ false).toNat + _ = _
    rw [low,ih,Nat.div_div_eq_div_mul,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
    have e : x % (2 * 2^k) = (decide (x%2 = 1)).toNat + 2 * (x/2 % 2^k) := by
      have decomp := lowBit x
      have split := Nat.mod_add_div (x/2) (2^k)
      have repr : (decide (x%2 = 1)).toNat + 2 * (x/2 % 2^k) +
          2 * 2^k * (x/2 / 2^k) = x := by
        rw [Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add,split,decomp]
      have lt : (decide (x%2 = 1)).toNat + 2 * (x/2 % 2^k) < 2 * 2^k := by
        have small := Nat.mod_lt (x/2) (Nat.pow_pos (n := k) (by decide : 0 < 2))
        have le := Nat.mul_le_mul_left 2 small
        rw [Nat.mul_succ,Nat.add_comm] at le
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (by cases decide (x%2=1) <;> decide) _) le
      exact (congrArg (· % (2*2^k)) repr.symm).trans
        ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt lt))
    rw [e]


private theorem orFill {bits x k : Nat} (hx : x < 2^bits) (hk : k < bits) :
    (x >>> k) ||| (2^bits - 2^(bits-k)) = (x >>> k) + (2^bits - 2^(bits-k)) := by
  have eq : 2^(bits-k)*2^k = 2^bits := by rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt hk)]
  have lt : x >>> k < 2^(bits-k) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rwa [eq]
  have e := highBits (f := or) (by intro b; cases b <;> rfl) (bits-k) (x >>> k) (2^k-1)
  rw [Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,show Nat.bitwise or 0 (2^k-1) = 2^k-1 by rw [bitsUnroll]; rfl,Nat.mul_sub_one,eq] at e
  exact e

theorem modulus (w : IntWidth) : 256^w.byteWidth = 2^w.bitWidth := by
  rw [show (256 : Nat) = 2^8 by decide,← Nat.pow_mul,Nat.mul_comm]; rfl


def bit (x i : Nat) := decide ((x / 2^i) % 2 = 1)

theorem succ (x i : Nat) : bit x (i+1) = bit (x/2) i := by
  rw [bit,bit,Nat.pow_succ',Nat.div_div_eq_div_mul]

theorem ext {x y : Nat} (h : ∀ i, bit x i = bit y i) : x = y := by
  suffices ∀ n a b : Nat, a < n → b < n → (∀ i, bit a i = bit b i) → a = b from
    this _ _ _ (Nat.lt_succ_of_le (Nat.le_max_left x y)) (Nat.lt_succ_of_le (Nat.le_max_right x y)) h
  intro n
  induction n with
  | zero => intro a b lt; exact False.elim (Nat.not_lt_zero a lt)
  | succ n ih =>
    intro a b ha hb eq
    by_cases hz : n = 0
    · subst n
      exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).trans
        (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)).symm
    have half (x : Nat) (hx : x < n+1) : x/2 < n := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      rw [Nat.mul_two]
      exact Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hx) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hz))
    have top := ih _ _ (half _ ha) (half _ hb) (fun i => by rw [← succ,← succ,eq])
    have bot := eq 0
    rw [bit,bit,Nat.pow_zero,Nat.div_one,Nat.div_one] at bot
    exact (lowBit a).symm.trans (by rw [bot,top,lowBit])

theorem opBit {f : Bool → Bool → Bool} (z : f false false = false) (x y i : Nat) :
    bit (Nat.bitwise f x y) i = f (bit x i) (bit y i) := by
  induction i generalizing x y with
  | zero =>
    unfold bit
    rw [Nat.pow_zero,Nat.div_one,Nat.div_one,Nat.div_one,bitsRec z,Nat.add_mul_mod_self_left]
    cases f (decide (x%2 = 1)) (decide (y%2 = 1)) <;> rfl
  | succ i ih =>
    rw [succ,succ x,succ y,bitsRec z,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by cases f (decide (x%2 = 1)) (decide (y%2 = 1)) <;> decide),
      Nat.zero_add,ih]

theorem band (x y i : Nat) : bit (x &&& y) i = (bit x i && bit y i) :=
  opBit (f := and) rfl x y i
theorem bor (x y i : Nat) : bit (x ||| y) i = (bit x i || bit y i) :=
  opBit (f := or) rfl x y i
theorem bxor (x y i : Nat) : bit (x ^^^ y) i = (bit x i ^^ bit y i) :=
  opBit (f := bne) rfl x y i

theorem zero (i) : bit 0 i = false := by rw [bit,Nat.zero_div]; rfl

theorem off {x n : Nat} (lt : x < 2^n) {i : Nat} (le : n ≤ i) : bit x i = false := by
  rw [bit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))]
  rfl

theorem maskBit (n i : Nat) : bit (mask n) i = decide (i < n) := by
  induction n generalizing i with
  | zero => rw [show mask 0 = 0 from rfl,zero,decide_eq_false (Nat.not_lt_zero _)]
  | succ n ih =>
    have e : mask (n+1) = 1 + 2 * mask n := by
      unfold mask
      rw [Nat.pow_succ',Nat.mul_sub_one]
      have h := Nat.mul_le_mul_left 2 (Nat.pow_pos (n := n) (by decide : 0 < 2))
      have le : 1 ≤ 2 * 2^n - 1 := Nat.le_sub_one_of_lt h
      rw [Nat.add_comm,show 2 * 2^n - 2 = 2 * 2^n - 1 - 1 from rfl,Nat.sub_add_cancel le]
    cases i with
    | zero =>
      rw [bit,Nat.pow_zero,Nat.div_one,e,Nat.add_mul_mod_self_left,
        decide_eq_true (Nat.zero_lt_succ _)]
      rfl
    | succ i =>
      rw [succ,e,Nat.add_mul_div_left _ _ (by decide),show 1/2 = 0 from rfl,Nat.zero_add,ih]
      by_cases lt : i < n
      · rw [decide_eq_true lt,decide_eq_true (Nat.succ_lt_succ lt)]
      rw [decide_eq_false lt,decide_eq_false (fun h => lt (Nat.lt_of_succ_lt_succ h))]

end Bits


open Bits

theorem aluComm {o : AluOp} (h : comm (.alu o) = true) (w : IntWidth) (x y : UInt64) :
    evalAluOp o w x y = evalAluOp o w y x := by
  let a := x.toNat % 256 ^ w.byteWidth
  let b := y.toNat % 256 ^ w.byteWidth
  cases o <;> try cases h
  all_goals unfold evalAluOp; dsimp only
  case add => rw [Nat.add_comm]
  case mul | umulhi => rw [Nat.mul_comm]
  case smulhi => unfold signedMulHigh; dsimp only; rw [Int.mul_comm]
  case and =>
    rw [show a &&& b = b &&& a by apply Bits.ext; intro i; rw [band,band,Bool.and_comm]]
  case or =>
    rw [show a ||| b = b ||| a by apply Bits.ext; intro i; rw [bor,bor,Bool.or_comm]]
  case xor =>
    rw [show a ^^^ b = b ^^^ a by apply Bits.ext; intro i; rw [bxor,bxor,Bool.xor_comm]]
  case eq =>
    have eq (m n : Nat) : (m == n) = (n == m) := by
      cases h₁ : m == n <;> cases h₂ : n == m <;> try rfl
      · rw [Nat.beq_eq.mp h₂,nat_beq_self] at h₁; cases h₁
      rw [Nat.beq_eq.mp h₁,nat_beq_self] at h₂; cases h₂
    rw [eq]

theorem signedKey_inj (sh : SimdShape) {x y : UInt64} (hx : sh.lane.trunc64 x = x)
    (hy : sh.lane.trunc64 y = y) (eq : signedKey sh x.toNat = signedKey sh y.toNat) :
    x.toNat = y.toNat := by
  have inv (v : UInt64) (h : sh.lane.trunc64 v = v) :
      signedKey sh (signedKey sh v.toNat) = v.toNat := by
    have e : 2^(sh.laneBits-1) + 2^(sh.laneBits-1) = 2^sh.laneBits := by
      rw [← Nat.mul_two,← Nat.pow_succ,show (sh.laneBits-1).succ = sh.laneBits by cases sh with | mk w l => cases l <;> rfl]
    unfold signedKey
    rw [Nat.mod_add_mod,Nat.add_assoc,e,Nat.add_mod_right]
    have bound := sh.wrap_toNat v.toNat
    change (sh.lane.trunc64 v).toNat = _ at bound
    rw [h,modulus] at bound
    exact bound.symm
  exact (inv x hx).symm.trans ((congrArg (signedKey sh) eq).trans (inv y hy))

theorem laneComm {o : SimdBinOp} {sh : SimdShape} (h : comm (.simd (.bin o sh) []) = true)
    (x y : UInt64) (hx : sh.lane.trunc64 x = x) (hy : sh.lane.trunc64 y = y) :
    binLane sh o x y = binLane sh o y x := by
  have bits {f : Bool → Bool → Bool} (symm : ∀ a b, f a b = f b a) (n a b : Nat) :
      laneBitsWith f n a b = laneBitsWith f n b a := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih => rw [laneBitsWith,laneBitsWith,symm,ih]
  cases o <;> try cases h
  all_goals unfold binLane; dsimp only
  case and => exact bits Bool.and_comm _ _ _
  case or => exact bits Bool.or_comm _ _ _
  case xor => exact bits Bool.xor_comm _ _ _
  case add | uaddSat | saddSat => rw [Nat.add_comm]
  case umulhi | mul => rw [Nat.mul_comm]
  case smulhi => unfold signedMulHigh; dsimp only; rw [Int.mul_comm]
  case umin => exact Nat.min_comm _ _
  case umax => exact Nat.max_comm _ _
  case eq =>
    by_cases same : x.toNat = y.toNat
    · rw [same]
    rw [ite_eq_right same,ite_eq_right (Ne.symm same)]
  case smin | smax =>
    rcases Nat.lt_trichotomy (signedKey sh x.toNat) (signedKey sh y.toNat) with lt | eq | gt
    · rw [ite_eq_left lt,ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
    · rw [signedKey_inj sh hx hy eq]
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt gt)),ite_eq_left gt]

theorem vectorComm {o : SimdBinOp} {sh : SimdShape} (h : comm (.simd (.bin o sh) []) = true)
    (a b : List UInt64) : simdBinOp o sh a b = simdBinOp o sh b a := by
  have ne : o ≠ .hadd := by intro e; subst o; cases h
  unfold simdBinOp
  rw [Bool.and_comm,ite_eq_right ne,ite_eq_right ne]
  split
  · rename_i both
    obtain ⟨hb,ha⟩ := Bool.and_eq_true_iff.mp both
    have x := (wfVec_iff.mp ha).2
    have y := (wfVec_iff.mp hb).2
    clear ha hb both
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons hd tl ih =>
      cases b with
      | nil => rfl
      | cons j js =>
        rw [List.zipWith_cons_cons,List.zipWith_cons_cons,laneComm h hd j (x _ (.head _)) (y _ (.head _)),
          Option.some.inj (ih js (fun _ m => x _ (.tail _ m)) (fun _ m => y _ (.tail _ m)))]
  rfl

theorem symmetric {w : IntWidth} (h : comm op = true) (a b : RawVal) :
    eval w op [a,b] = eval w op [b,a] := by
  cases op <;> try cases h
  case alu => cases a <;> cases b <;> try rfl
              dsimp only [eval,evalAt]; rw [aluComm h]
  case simd k cs =>
    cases k <;> try cases h
    case bin o sh =>
      have hx : comm (.simd (.bin o sh) []) = true := h
      cases a <;> cases b <;> try rfl
      dsimp only [eval,evalAt]; rw [Conc.evalSimdOp,Conc.evalSimdOp,vectorComm hx]

def swapApp (L : Store) (w : IntWidth) (op : PureOp) : List Nat → Option (Derive L)
  | [a,b] =>
    if h : comm op = true ∧ Fact.app 0 w op [a,b] ∈ L then
      some ⟨.app 0 w op [b,a],by
        intro D ξ tid ok
        obtain ⟨v,d⟩ := ok _ h.2
        dsimp only [List.map,joins] at v d
        rw [View.join_empty,View.join_comm] at d
        refine ⟨(symmetric h.1 _ _).trans v,?_⟩
        dsimp only [List.map,joins]
        rw [View.join_empty]; exact d⟩
    else none
  | _ => none


variable {w : IntWidth} {x₀ y₀ : UInt64} {o₀ : AluOp}

def sameArg (o : AluOp) : Option Nat :=
  match o with
  | .sub | .xor | .lt | .slt => some 0
  | .eq | .le | .sle => some 1
  | _ => none

theorem sameArg_ok {m} (a : sameArg o₀ = some m) (x : UInt64) :
    evalAluOp o₀ w x x = UInt64.ofNat m := by
  have one : 1 % 256^w.byteWidth = 1 := by cases w <;> rfl
  have ex (i : Nat) : i ^^^ i = 0 := by
    apply Bits.ext; intro j; rw [bxor,zero]; cases bit i j <;> rfl
  cases o₀ <;> cases a <;> dsimp only [evalAluOp]
  case sub => rw [Nat.add_comm,Nat.add_sub_cancel,Nat.mod_self]
  case xor => rw [ex,Nat.zero_mod]
  case eq => rw [nat_beq_self,ite_eq_left rfl,one]
  case lt | slt => rw [ite_eq_right (Nat.lt_irrefl _),Nat.zero_mod]
  case le | sle => rw [ite_eq_left (Nat.le_refl _),one]

def ann (w : IntWidth) (n : Nat) : AluOp → Option Nat
  | .and | .mul | .lt => if n = 0 then some 0 else none
  | .le => if n = mask w.bitWidth then some 1 else none
  | .or => if n = mask w.bitWidth then some n else none
  | _ => none

theorem less (w : IntWidth) (n : Nat) : n % 256^w.byteWidth < 2^w.bitWidth := by
  rw [modulus]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem allBits {n a : Nat} (h : a < 2^n) :
    a &&& mask n = a ∧ a ||| mask n = mask n := by
  constructor <;> apply Bits.ext <;> intro i
  · rw [band,maskBit]
    by_cases lt : i < n
    · rw [decide_eq_true lt,Bool.and_true]
    rw [off h (Nat.le_of_not_lt lt),Bool.false_and]
  rw [bor,maskBit]
  by_cases lt : i < n
  · rw [decide_eq_true lt,Bool.or_true]
  rw [off h (Nat.le_of_not_lt lt),Bool.false_or]

theorem ann_ok {m} (a : ann w y₀.toNat o₀ = some m) (x : UInt64) :
    evalAluOp o₀ w x y₀ = UInt64.ofNat m := by
  have one : 1 % 256^w.byteWidth = 1 := by cases w <;> rfl
  have zeroR (i : Nat) : i &&& 0 = 0 := by
    apply Bits.ext; intro j; rw [band,zero,Bool.and_false]
  have low : mask w.bitWidth < 2^w.bitWidth := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  have last : x.toNat % 2^w.bitWidth ≤ mask w.bitWidth :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  cases o₀ <;> try cases a
  all_goals dsimp only [ann] at a; split at a <;> try contradiction
  all_goals rename_i c; cases a; dsimp only [evalAluOp]; rw [c]
  case mul => rw [Nat.zero_mod,Nat.mul_zero,Nat.zero_mod]
  case and => rw [Nat.zero_mod,zeroR,Nat.zero_mod]
  case lt => rw [Nat.zero_mod,ite_eq_right (Nat.not_lt_zero _),Nat.zero_mod]
  case le => rw [modulus,Nat.mod_eq_of_lt low,ite_eq_left last,← modulus,one]
  case or =>
    rw [Nat.mod_eq_of_lt (show mask w.bitWidth < 256^w.byteWidth by rw [modulus]; exact low),
      (allBits (less w x.toNat)).2,modulus,Nat.mod_eq_of_lt low]

def annihilate (L : Store) (w : IntWidth) (o : AluOp) (i j : Nat) : Option (Derive L) := do
  if app : Fact.app 0 w (.alu o) [i,j] ∈ L then
    match eq : sameArg o with
    | some m =>
      if h : i = j then
        return ⟨.literal 0 (.word (UInt64.ofNat m)),by
          intro D ξ tid ok
          have e := (ok _ app).1
          subst j
          dsimp only [List.map] at e
          generalize D.val i = x at e
          cases x <;> try cases e
          dsimp only [eval,evalAt] at e
          rw [sameArg_ok eq] at e
          exact (Option.some.inj e).symm⟩
      else pure ()
    | none => pure ()
    let ⟨.word b,hb⟩ ← constant L j | none
    match eq : ann w b.toNat o with
    | some m => return ⟨.literal 0 (.word (UInt64.ofNat m)),by
        intro D ξ tid ok
        have e := (ok _ app).1
        dsimp only [List.map] at e
        rw [show D.val j = .word b from ok _ hb] at e
        generalize D.val i = x at e
        cases x <;> try cases e
        dsimp only [eval,evalAt] at e
        rw [ann_ok eq] at e
        exact (Option.some.inj e).symm⟩
    | none => none
  else none

def rightId (w : IntWidth) (n : Nat) : AluOp → Bool
  | .add | .sub | .or | .xor => decide (n = 0)
  | .mul => decide (n = 1)
  | .and => decide (n = mask w.bitWidth)
  | .shl | .shr | .sar | .rol | .ror => decide (n % w.bitWidth = 0)
  | _ => false

theorem rightId_ok (a : rightId w y₀.toNat o₀ = true)
    (hx : x₀.toNat < 2^w.bitWidth) (hy : y₀.toNat < 2^w.bitWidth) :
    evalAluOp o₀ w x₀ y₀ = x₀ := by
  have orZ (i : Nat) : i ||| 0 = i := by
    apply Bits.ext; intro j; rw [bor,zero,Bool.or_false]
  have xorZ (i : Nat) : i ^^^ 0 = i := by
    apply Bits.ext; intro j; rw [bxor,zero]; cases bit i j <;> rfl
  have finish : UInt64.ofNat (x₀.toNat % 2^w.bitWidth) = x₀ := by
    rw [Nat.mod_eq_of_lt hx,UInt64.ofNat_toNat]
  unfold evalAluOp
  dsimp only
  rw [modulus,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  cases o₀ <;> try cases a
  all_goals unfold rightId at a; have h := of_decide_eq_true a
  all_goals dsimp only; rw [h]
  case sub => rw [Nat.sub_zero,Nat.add_mod_right,finish]
  case and => rw [(allBits hx).1,finish]
  case or => rw [orZ,finish]
  case xor => rw [xorZ,finish]
  case mul => rw [Nat.mul_one,finish]
  case add => exact finish
  case shl => rw [Nat.shiftLeft_eq,Nat.pow_zero,Nat.mul_one,finish]
  case shr => rw [Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one,finish]
  case sar =>
    rw [Nat.sub_zero,Nat.sub_self,orZ,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
    split <;> exact finish
  case rol | ror => rw [ite_eq_left rfl,finish]

def keepRight (L : Store) (w : IntWidth) (o : AluOp) (i j : Nat) : Option (Choice L 0) := do
  if h : Fact.app 0 w (.alu o) [i,j] ∈ L ∧ Fact.bound i w ∈ L ∧ Fact.clean j ∈ L then
    let ⟨.word b,hb⟩ ← constant L j | none
    if use : rightId w b.toNat o = true ∧ b.toNat < 2^w.bitWidth then
      return ⟨i,by
        intro D ξ tid ok
        obtain ⟨a,ga,ha⟩ := ok _ h.2.1
        obtain ⟨e,d⟩ := ok _ h.1
        dsimp only [List.map,joins] at e d
        rw [ga,show D.val j = .word b from ok _ hb] at e
        dsimp only [eval,evalAt] at e
        rw [rightId_ok use.1 ha use.2] at e
        rw [show D.dep j = .empty from ok _ h.2.2,View.join_empty,View.join_empty] at d
        exact ⟨(Option.some.inj e).symm.trans ga.symm,d.symm⟩⟩
    else none
  else none


theorem truncId (h : x₀.toNat < 2^w.bitWidth) : w.trunc64 x₀ = x₀ := by
  rw [IntWidth.trunc64,modulus,Nat.mod_eq_of_lt h,UInt64.ofNat_toNat]

theorem notNot {arch arch' : WordWidth} (h : x₀.toNat < 2^w.bitWidth) :
    evalUnOp arch (.bnot w) (evalUnOp arch' (.bnot w) x₀) = x₀ := by
  dsimp only [evalUnOp]
  have lt : 2^w.bitWidth - 1 - x₀.toNat < 2^w.bitWidth :=
    Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  rw [modulus,Nat.mod_eq_of_lt h,uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lt
    (by cases w <;> decide)),Nat.mod_eq_of_lt lt,Nat.sub_sub_self (Nat.le_sub_one_of_lt h),
    UInt64.ofNat_toNat]

def passthrough (L : Store) (w : IntWidth) (op : PureOp) (i : Nat) :
    Option (Choice L 0) := do
  if app : Fact.app 0 w op [i] ∈ L then
    match opEq : op with
    | .toWord => return ⟨i,by
        intro D ξ tid ok
        obtain ⟨e,d⟩ := ok _ app; rw [opEq] at e
        dsimp only [List.map,joins] at e d
        rw [View.join_empty] at d
        refine ⟨?_,d.symm⟩
        generalize D.val i = x at e ⊢
        cases x <;> try cases e
        exact (Option.some.inj e).symm⟩
    | .unop (.trunc k) =>
      if h : Fact.bound i k ∈ L then
        return ⟨i,by
          intro D ξ tid ok
          obtain ⟨a,g,lt⟩ := ok _ h
          obtain ⟨e,d⟩ := ok _ app; rw [opEq] at e
          dsimp only [List.map,joins] at e d
          rw [View.join_empty] at d
          rw [g] at e
          dsimp only [eval,evalAt,evalUnOp] at e
          rw [truncId lt] at e
          exact ⟨(Option.some.inj e).symm.trans g.symm,d.symm⟩⟩
      else none
    | .unop (.bnot k) =>
      match hit : (L.read i).find? (fun z => match z with
        | .app j _ (.unop (.bnot l)) [_] => decide (i = j ∧ k = l)
        | _ => false) with
      | some (.app j width (.unop (.bnot l)) [a]) =>
        if h : i = j ∧ k = l ∧ Fact.bound a k ∈ L then
          return ⟨a,by
            obtain ⟨rfl,rfl,h⟩ := h
            intro D ξ tid ok
            obtain ⟨_,g,lt⟩ := ok _ h
            obtain ⟨e,d⟩ := ok _ app; rw [opEq] at e
            have mem := List.mem_of_find?_eq_some hit
            obtain ⟨e',d'⟩ := ok (.app i width (.unop (.bnot k)) [a]) mem
            dsimp only [List.map,joins] at e d e' d'
            rw [View.join_empty] at d d'
            rw [g] at e'
            dsimp only [eval,evalAt] at e'
            rw [← Option.some.inj e'] at e
            dsimp only [eval,evalAt] at e
            rw [notNot lt] at e
            exact ⟨(Option.some.inj e).symm.trans g.symm,d.symm.trans d'.symm⟩⟩
        else none
      | _ => none
    | _ => none
  else none

def selectId (L : Store) (w k : IntWidth) (c a b : Nat) : Option (Choice L 0) := do
  if h : Fact.app 0 w (.select k) [c,a,b] ∈ L ∧ Fact.clean c ∈ L ∧
      Fact.bound a k ∈ L ∧ Fact.bound b k ∈ L then
    if eq : a = b then
      return ⟨a,by
        subst b
        intro D ξ tid ok
        obtain ⟨x,g,lt⟩ := ok _ h.2.2.1
        obtain ⟨e,d⟩ := ok _ h.1
        dsimp only [List.map,joins] at e d
        rw [g] at e
        rw [show D.dep c = .empty from ok _ h.2.1,View.join_empty,View.join_self,View.empty_join] at d
        refine ⟨?_,d.symm⟩
        generalize D.val c = y at e
        cases y <;> try cases e
        dsimp only [eval,evalAt,evalSelect] at e
        split at e <;> rw [truncId lt] at e <;> exact (Option.some.inj e).symm.trans g.symm⟩
    let ⟨.word z,hz⟩ ← constant L c | none
    if safe : Fact.clean (if z.toNat = 0 then a else b) ∈ L then
      return ⟨if z.toNat = 0 then b else a,by
        intro D ξ tid ok
        obtain ⟨x,g,lt⟩ := ok _ h.2.2.1
        obtain ⟨y,f,le⟩ := ok _ h.2.2.2
        obtain ⟨e,d⟩ := ok _ h.1
        dsimp only [List.map,joins] at e d
        rw [g,f,show D.val c = .word z from ok _ hz] at e
        rw [show D.dep c = .empty from ok _ h.2.1,View.join_empty,View.empty_join] at d
        dsimp only [eval,evalAt,evalSelect] at e
        split
        · rename_i he
          rw [ite_eq_left he] at safe
          rw [ite_eq_left he,truncId le] at e
          rw [show D.dep a = .empty from ok _ safe,View.empty_join] at d
          exact ⟨(Option.some.inj e).symm.trans f.symm,d.symm⟩
        rename_i he
        rw [ite_eq_right he] at safe
        rw [ite_eq_right he,truncId lt] at e
        rw [show D.dep b = .empty from ok _ safe,View.join_empty] at d
        exact ⟨(Option.some.inj e).symm.trans g.symm,d.symm⟩⟩
    else none
  else none

def foldRules (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) : Option (Derive L) :=
  match op, js with
  | .alu o,[a,b] => annihilate L w o a b <|> annihilate L w o b a <|> fold L w op js
  | _,_ => fold L w op js


namespace Bits

theorem modBit (x n i : Nat) :
    bit (x % 2^n) i = (bit x i && decide (i < n)) := by
  by_cases lt : i < n
  · rw [decide_eq_true lt,Bool.and_true]
    induction i generalizing x n with
    | zero =>
      rw [bit,bit,Nat.pow_zero,Nat.div_one,Nat.div_one,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lt : 2^1 ∣ 2^n)]
    | succ i ih =>
      cases n with
      | zero => contradiction
      | succ n =>
        have half : x % 2^(n+1) / 2 = x / 2 % 2^n := by
          have eq := Nat.mod_add_div x (2^(n+1))
          rw [Nat.pow_succ',Nat.mul_assoc] at eq
          have base := congrArg (· / 2) eq
          rw [Nat.add_mul_div_left _ _ (by decide)] at base
          have bound : x % (2 * 2^n) / 2 < 2^n :=
            (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
              rw [Nat.mul_comm (2^n) 2]; exact Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
          rw [Nat.pow_succ',← base,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
        rw [succ,half,succ x,ih _ _ (Nat.lt_of_succ_lt_succ lt)]
  rw [off (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.le_of_not_lt lt),
    decide_eq_false lt,Bool.and_false]

theorem andMask (x n : Nat) : x &&& mask n = x % 2^n := by
  apply Bits.ext; intro i; rw [band,maskBit,modBit]

theorem asNat (w : IntWidth) (n : Nat) :
    (UInt64.ofNat (n % 256^w.byteWidth)).toNat = n % 2^w.bitWidth := by
  rw [modulus,uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.pow_pos (by decide))) (by cases w <;> decide))]

def HoldsBit (k : KnownBits) (x i : Nat) :=
  (bit k.zeros i = true → bit x i = false) ∧ (bit k.ones i = true → bit x i = true)

theorem info {k : KnownBits} {x : UInt64} (h : Models k (.word x)) (i) :
    HoldsBit k x.toNat i := by
  obtain ⟨_,eq,z,o⟩ := h
  cases eq
  have a := congrArg (fun n => bit n i) z
  have b := congrArg (fun n => bit n i) o
  rw [band,zero] at a
  rw [band] at b
  constructor
  · intro h; rw [h,Bool.and_true] at a; exact a
  intro h; rw [h,Bool.and_true] at b; exact b

theorem model {k : KnownBits} {x : UInt64} (h : ∀ i, HoldsBit k x.toNat i) : Models k (.word x) := by
  refine ⟨_,rfl,?_,?_⟩ <;> apply Bits.ext <;> intro i
  · rw [band,zero]
    cases e : bit k.zeros i
    · exact Bool.and_false _
    rw [(h i).1 e]; rfl
  rw [band]
  cases e : bit k.ones i
  · exact Bool.and_false _
  rw [(h i).2 e]; rfl

theorem disjoint {k : KnownBits} {v} (h : Models k v) : k.zeros &&& k.ones = 0 := by
  obtain ⟨x,rfl,z,o⟩ := h
  apply Bits.ext; intro i; rw [band,zero]
  have ok := info (x := x) (k := k) ⟨_,rfl,z,o⟩ i
  cases b : bit k.zeros i <;> cases a : bit k.ones i <;> try rfl
  cases (ok.1 b).symm.trans (ok.2 a)

theorem value {k : KnownBits} {v y} (h : Models k v) (eq : k.value = some y) :
    v = .word y := by
  obtain ⟨x,rfl,z,o⟩ := h
  unfold KnownBits.value at eq
  split at eq <;> try contradiction
  rename_i complete
  cases eq
  have eq : k.ones = x.toNat := by
    apply Bits.ext
    intro i
    have ok := info (x := x) (k := k) ⟨_,rfl,z,o⟩ i
    cases b : bit k.ones i
    · by_cases lo : i < 64
      · have a := congrArg (fun n => bit n i) (Nat.beq_eq.mp complete)
        rw [bor,maskBit,b,Bool.or_false,decide_eq_true lo] at a
        exact (ok.1 a).symm
      exact (off x.toBitVec.isLt (Nat.le_of_not_lt lo)).symm
    exact (ok.2 b).symm
  rw [eq,UInt64.ofNat_toNat]

theorem exactModel (x : UInt64) : Models (.exactWord x) (.word x) := by
  apply model
  intro i
  dsimp only [HoldsBit,KnownBits.exactWord]
  rw [bxor,maskBit]
  by_cases lt : i < 64
  · rw [decide_eq_true lt]; cases bit x.toNat i <;> exact ⟨by decide,by decide⟩
  rw [off (show x.toNat < 2^64 from x.toBitVec.isLt) (Nat.le_of_not_lt lt),decide_eq_false lt]
  exact ⟨by decide,by decide⟩

theorem highBound {n : Nat} {x : UInt64} (h : x.toNat < 2^n) (le : n ≤ 64) :
    Models (.bounded n) (.word x) := by
  apply model
  intro i
  dsimp only [HoldsBit,KnownBits.bounded,KnownBits.high]
  rw [bxor,maskBit,maskBit,zero]
  by_cases lt : i < n
  · rw [decide_eq_true lt,decide_eq_true (Nat.lt_of_lt_of_le lt le)]
    exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
  exact ⟨fun _ => off h (Nat.le_of_not_lt lt),fun e => nomatch e⟩

end Bits

namespace Bits

theorem andOrXor {a b : KnownBits} {x y : UInt64}
    (ha : Models a (.word x)) (hb : Models b (.word y))
    (hx : x.toNat < 2^w.bitWidth) (hy : y.toNat < 2^w.bitWidth)
    (op : AluOp) (h : op = .and ∨ op = .or ∨ op = .xor) :
    Models (a.binary b w.bitWidth op) (.word (evalAluOp op w x y)) := by
  apply model
  intro i
  have p := info ha i
  have q := info hb i
  have ax : x.toNat % 256^w.byteWidth = x.toNat := by rw [modulus,Nat.mod_eq_of_lt hx]
  have ay : y.toNat % 256^w.byteWidth = y.toNat := by rw [modulus,Nat.mod_eq_of_lt hy]
  have drop (n : Nat) (z : bit n i = false) : bit (n % 2^w.bitWidth) i = bit n i := by
    rw [modBit,z,Bool.false_and]
  have mod (n : Nat) (z : w.bitWidth ≤ i → bit n i = false) :
      bit (n % 2^w.bitWidth) i = bit n i := by
    by_cases lt : i < w.bitWidth
    · rw [modBit,decide_eq_true lt,Bool.and_true]
    exact drop n (z (Nat.le_of_not_lt lt))
  rcases h with rfl|rfl|rfl
  all_goals
    dsimp only [HoldsBit,KnownBits.binary,evalAluOp]
    rw [ax,ay,asNat,mod _ (by
      intro hi
      first | rw [band,off hx hi,off hy hi] | rw [bor,off hx hi,off hy hi] | rw [bxor,off hx hi,off hy hi]
      rfl)]
    repeat first | rw [band] | rw [bor] | rw [bxor]
    dsimp only [HoldsBit] at p q
    generalize bit a.zeros i = az,bit a.ones i = ao,bit b.zeros i = bz,bit b.ones i = bo,
      bit x.toNat i = X,bit y.toNat i = Y at *
    revert p q
    cases X <;> cases Y <;> cases az <;> cases ao <;> cases bz <;> cases bo <;> decide

def known (L : Store) (i : Nat) (w : IntWidth) :
    Option {k : KnownBits // Entails L fun D => Models k (D.val i)} := do
  if let some ⟨.word x,e⟩ := constant L i then
    return ⟨.exactWord x,by
      intro D ξ tid ok
      rw [show D.val i = .word x from ok _ e]
      exact exactModel _⟩
  match hit : (L.read i).find? (fun z => match z with | .bits j _ => i == j | _ => false) with
  | some (.bits j k) =>
    if h : i = j then
      return ⟨k,by subst j; have mem := List.mem_of_find?_eq_some hit; intro D ξ tid ok; exact ok (.bits i k) mem⟩
    else none
  | _ =>
    let width := ([IntWidth.u8,.u16,.u32,.u64].find? (fun n => decide (Fact.bound i n ∈ L))).getD w
    if m : Fact.bound i width ∈ L then
      return ⟨.bounded width.bitWidth,by
        intro D ξ tid ok
        obtain ⟨v,e,lt⟩ := ok _ m
        rw [e]
        exact highBound lt (by cases width <;> decide)⟩
    else none

theorem flipBit {x n i : Nat} (hx : x < 2^n) (lo : i < n) :
    bit (mask n - x) i = !bit x i := by
  induction n generalizing x i with
  | zero => contradiction
  | succ n ih =>
    have half := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (show x < 2^n * 2 by rw [← Nat.pow_succ]; exact hx)
    have low : x%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have top : x/2 ≤ mask n := Nat.le_sub_one_of_lt half
    have e : mask (n+1)-x = (1-x%2) + 2*(mask n - x/2) := by
      apply Nat.sub_eq_of_eq_add
      conv => rhs; rhs; rw [← Nat.mod_add_div x 2]
      rw [Nat.add_add_add_comm,Nat.sub_add_cancel low,← Nat.mul_add,Nat.sub_add_cancel top]
      apply Bits.ext; intro j
      rw [maskBit]
      cases j with
      | zero => rw [bit,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,decide_eq_true (Nat.zero_lt_succ _)]; rfl
      | succ j =>
        rw [succ,Nat.add_mul_div_left _ _ (by decide),show 1/2 = 0 from rfl,Nat.zero_add,maskBit]
        by_cases lt : j < n
        · rw [decide_eq_true lt,decide_eq_true (Nat.succ_lt_succ lt)]
        rw [decide_eq_false lt,decide_eq_false (fun h => lt (Nat.lt_of_succ_lt_succ h))]
    rw [e]
    cases i with
    | zero =>
      rw [bit,bit,Nat.pow_zero,Nat.div_one,Nat.div_one,Nat.add_mul_mod_self_left]
      rcases Nat.eq_zero_or_pos (x%2) with h|h
      · rw [h]; rfl
      rw [Nat.le_antisymm low h]; rfl
    | succ i =>
      rw [succ,succ x,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (Nat.lt_succ_of_le (Nat.sub_le ..)),Nat.zero_add,
        ih half (Nat.lt_of_succ_lt_succ lo)]

-- Pointwise order up to the bit under consideration. Dropping the
-- low digit preserves it and propagates an ordered pair of carries.
def Between (i a x b : Nat) :=
  ∀ j, j ≤ i → (bit a j = true → bit x j = true) ∧ (bit b j = false → bit x j = false)

theorem Between.half {i a x b} (h : Between (i+1) a x b) : Between i (a/2) (x/2) (b/2) := by
  intro j hj
  rw [← succ,← succ,← succ]
  exact h _ (Nat.succ_le_succ hj)

theorem Between.low {i a x b} (h : Between i a x b) : a%2 ≤ x%2 ∧ x%2 ≤ b%2 := by
  have p := h 0 (Nat.zero_le _)
  unfold bit at p
  rw [Nat.pow_zero,Nat.div_one,Nat.div_one,Nat.div_one] at p
  rcases Nat.mod_two_eq_zero_or_one a with r|r <;>
    rcases Nat.mod_two_eq_zero_or_one x with s|s <;>
    rcases Nat.mod_two_eq_zero_or_one b with t|t <;>
    rw [r,s,t] at p ⊢ <;> revert p <;> decide

def nextCarry (x y c : Nat) := (x%2 + y%2 + c)/2

theorem carryBound (x y : Nat) {c : Nat} (hc : c ≤ 1) : nextCarry x y c ≤ 1 :=
  Nat.div_le_div_right (Nat.add_le_add (Nat.add_le_add
    (Nat.le_of_lt_succ (Nat.mod_lt x (by decide : 0 < 2)))
    (Nat.le_of_lt_succ (Nat.mod_lt y (by decide : 0 < 2)))) hc) (c := 2)

theorem halfSum (x y c : Nat) : (x+y+c)/2 = x/2 + y/2 + nextCarry x y c := by
  have h : x+y+c = (x%2+y%2+c) + 2*(x/2+y/2) := by
    rw [Nat.mul_add,Nat.add_right_comm _ c,Nat.add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [h,Nat.add_mul_div_left _ _ (by decide),Nat.add_comm]; rfl

theorem lowSum (x y c : Nat) : bit (x+y+c) 0 = decide ((x%2+y%2+c)%2 = 1) := by
  rw [bit,Nat.pow_zero,Nat.div_one,← Nat.mod_add_mod (x%2+y%2),Nat.mod_add_mod x 2,
    Nat.add_mod_mod,Nat.mod_add_mod]

theorem lowEq {a b : Nat} (h : bit a 0 = bit b 0) : a%2 = b%2 := by
  unfold bit at h
  rw [Nat.pow_zero,Nat.div_one,Nat.div_one] at h
  rcases Nat.mod_two_eq_zero_or_one a with r|r <;> rcases Nat.mod_two_eq_zero_or_one b with s|s <;>
    rw [r,s] at h ⊢ <;> first | rfl | cases h

theorem carryEq {a b c : Nat} (h : a ≤ b) (le : b ≤ 1)
    (e : decide ((c+a)%2 = 1) = decide ((c+b)%2 = 1)) : a = b := by
  cases b with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ b =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ le)
    subst b
    cases a with
    | succ a => rw [Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)]
    | zero =>
      rw [Nat.add_zero,Nat.add_mod c 1] at e
      rcases Nat.mod_two_eq_zero_or_one c with r|r <;> rw [r] at e <;> cases e

theorem carryBit {i a x b d y e u c v : Nat}
    (p : Between i a x b) (q : Between i d y e)
    (l : u ≤ c) (r : c ≤ v) (hv : v ≤ 1)
    (ex : bit a i = bit b i) (ey : bit d i = bit e i)
    (eq : bit (a+d+u) i = bit (b+e+v) i) :
    bit (x+y+c) i = bit (a+d+u) i := by
  induction i generalizing a x b d y e u c v with
  | zero =>
    have ax := lowEq ex
    have dy := lowEq ey
    rw [lowSum,lowSum,← ax,← dy] at eq
    have uv := carryEq (Nat.le_trans l r) hv eq
    rw [lowSum,lowSum,Nat.le_antisymm (Nat.le_trans p.low.2 (Nat.le_of_eq ax.symm)) p.low.1,
      Nat.le_antisymm (Nat.le_trans q.low.2 (Nat.le_of_eq dy.symm)) q.low.1,
      Nat.le_antisymm (Nat.le_trans r (Nat.le_of_eq uv.symm)) l]
  | succ i ih =>
    rw [succ] at ex ey
    rw [succ b] at ex
    rw [succ e] at ey
    rw [succ,succ,halfSum,halfSum] at eq ⊢
    exact ih p.half q.half (Nat.div_le_div_right (Nat.add_le_add
      (Nat.add_le_add p.low.1 q.low.1) l)) (Nat.div_le_div_right
      (Nat.add_le_add (Nat.add_le_add p.low.2 q.low.2) r)) (carryBound _ _ hv) ex ey eq

theorem endpoints {k : KnownBits} {x n i : Nat} (low : i < n)
    (h : ∀ j, j < n → HoldsBit k x j) :
    Between i (k.lower n) x (k.upper n) := by
  intro j hj
  have lt := Nat.lt_of_le_of_lt hj low
  unfold KnownBits.lower KnownBits.upper
  rw [band,bxor,band,maskBit,decide_eq_true lt,Bool.and_true,Bool.and_true]
  refine ⟨(h j lt).2,fun e => (h j lt).1 ?_⟩
  cases z : bit k.zeros j
  · rw [z] at e; cases e
  rfl

theorem agree {x y : Bool} (h : (x ^^ y) = false) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

theorem sumModel {a b : KnownBits} {x y c n : Nat} {z : UInt64}
    (p : ∀ j, j < n → HoldsBit a x j) (q : ∀ j, j < n → HoldsBit b y j)
    (hc : c ≤ 1) (lim : n ≤ 64) (eq : z.toNat = (x+y+c)%2^n) :
    Models (KnownBits.carry n (a.lower n) (a.upper n) (b.lower n) (b.upper n) c) (.word z) := by
  apply model
  intro i
  dsimp only [HoldsBit,KnownBits.carry,KnownBits.high]
  rw [eq,modBit,bor,band,band,bxor,band,bxor,band,maskBit,bor,bor,bxor,bxor,bxor,bxor,maskBit,maskBit]
  by_cases lt : i < n
  · rw [decide_eq_true lt,decide_eq_true (Nat.lt_of_lt_of_le lt lim)]
    simp only [Bool.and_true]
    generalize h : ((bit (a.lower n) i ^^ bit (a.upper n) i) ||
      (bit (b.lower n) i ^^ bit (b.upper n) i) ||
      (bit (a.lower n + b.lower n + c) i ^^ bit (a.upper n + b.upper n + c) i)) = unk
    cases unk with
    | true =>
      rw [show (true ^^ true) = false from rfl,Bool.and_false,Bool.and_false]
      exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
    | false =>
      obtain ⟨ab,t⟩ := Bool.or_eq_false_iff.mp h
      obtain ⟨r,s⟩ := Bool.or_eq_false_iff.mp ab
      rw [carryBit (endpoints lt p) (endpoints lt q) (Nat.le_refl c) (Nat.le_refl c) hc
        (agree r) (agree s) (agree t)]
      cases bit (a.lower n + b.lower n + c) i <;> exact ⟨by decide,by decide⟩
  rw [decide_eq_false lt]
  repeat rw [Bool.and_false]
  rw [show (false ^^ false) = false from rfl]
  repeat rw [Bool.and_false]
  exact ⟨fun _ => rfl,fun h => nomatch h⟩

theorem addSubModel {a b : KnownBits} {x y : UInt64}
    (ha : Models a (.word x)) (hb : Models b (.word y))
    (hx : x.toNat < 2^w.bitWidth) (hy : y.toNat < 2^w.bitWidth)
    (o : AluOp) (op : o = .add ∨ o = .sub) :
    Models (a.binary b w.bitWidth o) (.word (evalAluOp o w x y)) := by
  have lim : w.bitWidth ≤ 64 := by cases w <;> decide
  rcases op with rfl|rfl
  · apply sumModel (fun j _ => info ha j) (fun j _ => info hb j) (Nat.zero_le 1) lim
    dsimp only [evalAluOp]
    rw [asNat,modulus,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.add_zero]
  have neg : ∀ j, j < w.bitWidth → HoldsBit ⟨b.ones,b.zeros⟩ (mask w.bitWidth - y.toNat) j := by
    intro j lt
    rw [HoldsBit,flipBit hy lt]
    exact ⟨fun h => by rw [(info hb j).2 h]; rfl,fun h => by rw [(info hb j).1 h]; rfl⟩
  apply sumModel (fun j _ => info ha j) neg (Nat.le_refl 1) lim
  dsimp only [evalAluOp]
  have h : 2^w.bitWidth - y.toNat = mask w.bitWidth - y.toNat + 1 := by
    rw [mask,Nat.sub_sub,Nat.add_comm 1,← Nat.sub_sub,Nat.sub_add_cancel (Nat.sub_pos_of_lt hy)]
  rw [asNat,modulus,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    Nat.add_sub_assoc (Nat.le_of_lt hy),h,Nat.add_assoc]

theorem eqModel {a b : KnownBits} {x y : UInt64}
    (ha : Models a (.word x)) (hb : Models b (.word y))
    (hx : x.toNat < 2^w.bitWidth) (hy : y.toNat < 2^w.bitWidth) :
    Models (a.binary b w.bitWidth .eq) (.word (evalAluOp .eq w x y)) := by
  dsimp only [KnownBits.binary,evalAluOp]
  rw [modulus,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  split
  · rename_i hne
    have ne : x.toNat ≠ y.toNat := by
      intro eq
      have hz : (a.ones &&& b.zeros ||| a.zeros &&& b.ones) = 0 := by
        apply Bits.ext; intro i
        rw [bor,band,band]
        have zeroBit : bit 0 i = false := by unfold bit; rw [Nat.zero_div]; rfl
        rw [zeroBit]
        have p := info ha i
        have q := info hb i
        rw [eq] at p
        cases by_ : bit y.toNat i
        · cases ao : bit a.ones i
          · cases az : bit a.zeros i <;> cases bo : bit b.ones i
            · rfl
            · exact False.elim (by cases (q.2 bo).symm.trans by_)
            · rfl
            · exact False.elim (by cases (q.2 bo).symm.trans by_)
          · exact False.elim (by cases (p.2 ao).symm.trans by_)
        · cases bz : bit b.zeros i
          · cases az : bit a.zeros i
            · rw [Bool.and_false]; rfl
            · exact False.elim (by cases (p.1 az).symm.trans by_)
          · exact False.elim (by cases (q.1 bz).symm.trans by_)
      rw [hz] at hne; cases hne
    rw [show (x.toNat == y.toNat) = false from decide_eq_false ne]
    exact exactModel 0
  · apply highBound _ (by decide)
    cases x.toNat == y.toNat <;> cases w <;> decide

def binary (L : Store) (w : IntWidth) (o : AluOp) (i j : Nat) :
    Option (Derive L) := do
  if h : ((o = .and ∨ o = .or ∨ o = .xor) ∨ (o = .add ∨ o = .sub) ∨ o = .eq) ∧ Fact.app 0 w (.alu o) [i,j] ∈ L ∧
      Fact.bound i w ∈ L ∧ Fact.bound j w ∈ L then
    let a ← known L i w
    let b ← known L j w
    return ⟨.bits 0 (a.val.binary b.val w.bitWidth o),by
      intro D ξ tid ok
      obtain ⟨x,g,hx⟩ := ok _ h.2.2.1
      obtain ⟨y,f,hy⟩ := ok _ h.2.2.2
      have u := a.property ok
      have v := b.property ok
      have e := (ok _ h.2.1).1
      dsimp only [List.map] at e
      dsimp only at u v
      rw [g] at u e
      rw [f] at v e
      dsimp only [eval,evalAt] at e
      rw [Fact.ok,← Option.some.inj e]
      rcases h.1 with old|arith|eqop
      · exact andOrXor u v hx hy o old
      · exact addSubModel u v hx hy o arith
      · subst eqop; exact eqModel u v hx hy⟩
  else none

def complete (L : Store) : Option (Derive L) := do
  let .bits 0 k :: _ := L.read 0 | none
  if mem : Fact.bits 0 k ∈ L then
    match h : k.value with
    | some x => return ⟨.literal 0 (.word x),fun ok => value (ok _ mem) h⟩
    | _ => none
  else none

theorem maskId {k : KnownBits} {x y : UInt64} (h : Models k (.word x))
    (hx : x.toNat < 2^w.bitWidth) (hy : y.toNat < 2^w.bitWidth)
    (o : AluOp) (keep : (o = .and ∧ k.zeros ||| y.toNat = mask 64) ∨
      (o = .or ∧ k.ones &&& y.toNat = y.toNat)) :
    evalAluOp o w x y = x := by
  have done : UInt64.ofNat (x.toNat % 2^w.bitWidth) = x := by
    rw [Nat.mod_eq_of_lt hx,UInt64.ofNat_toNat]
  dsimp only [evalAluOp]
  rw [modulus,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  rcases keep with ⟨rfl,m⟩|⟨rfl,m⟩
  · have eq : x.toNat &&& y.toNat = x.toNat := by
      apply Bits.ext; intro i; rw [band]
      cases b : bit y.toNat i
      · by_cases lo : i < 64
        · have e := congrArg (fun n => bit n i) m
          rw [bor,b,Bool.or_false,maskBit,decide_eq_true lo] at e
          rw [(info h i).1 e]; rfl
        rw [off (show x.toNat < 2^64 from x.toBitVec.isLt) (Nat.le_of_not_lt lo)]; rfl
      exact Bool.and_true _
    exact (congrArg (fun n => UInt64.ofNat (n % 2^w.bitWidth)) eq).trans done
  have eq : x.toNat ||| y.toNat = x.toNat := by
    apply Bits.ext; intro i; rw [bor]
    cases b : bit y.toNat i
    · exact Bool.or_false _
    have e := congrArg (fun n => bit n i) m
    rw [band,b,Bool.and_true] at e
    rw [(info h i).2 e]; rfl
  exact (congrArg (fun n => UInt64.ofNat (n % 2^w.bitWidth)) eq).trans done

def keepMask (L : Store) (w : IntWidth) (o : AluOp) (i j : Nat) : Option (Choice L 0) := do
  if app : Fact.app 0 w (.alu o) [i,j] ∈ L ∧ Fact.bound i w ∈ L then
    if same : i = j ∧ (o = .and ∨ o = .or) then
      return ⟨i,by
        obtain ⟨rfl,ops⟩ := same
        intro D ξ tid ok
        obtain ⟨x,hx,lt⟩ := ok _ app.2
        obtain ⟨e,d⟩ := ok _ app.1
        dsimp only [List.map,joins] at e d
        rw [View.join_empty,View.join_self] at d
        rw [hx] at e
        refine ⟨(Option.some.inj e).symm.trans ?_,d.symm⟩
        rw [hx]
        dsimp only [evalAluOp]
        rw [modulus,Nat.mod_eq_of_lt lt]
        rcases ops with rfl|rfl
        · have id : x.toNat &&& x.toNat = x.toNat := by
            apply Bits.ext; intro j; rw [band]; cases bit x.toNat j <;> rfl
          dsimp only; rw [id,Nat.mod_eq_of_lt lt,UInt64.ofNat_toNat]
        have id : x.toNat ||| x.toNat = x.toNat := by
          apply Bits.ext; intro j; rw [bor]; cases bit x.toNat j <;> rfl
        dsimp only; rw [id,Nat.mod_eq_of_lt lt,UInt64.ofNat_toNat]⟩
    let ⟨.word y,hy⟩ ← constant L j | none
    let k ← known L i w
    if h : Fact.clean j ∈ L ∧ y.toNat < 2^w.bitWidth ∧
        ((o = .and ∧ k.val.zeros ||| y.toNat = mask 64) ∨ (o = .or ∧ k.val.ones &&& y.toNat = y.toNat)) then
      return ⟨i,by
        intro D ξ tid ok
        obtain ⟨x,hx,lt⟩ := ok _ app.2
        have m := k.property ok
        obtain ⟨e,d⟩ := ok _ app.1
        dsimp only [List.map,joins] at e d
        dsimp only at m
        rw [hx] at e m
        rw [show D.val j = .word y from ok _ hy] at e
        dsimp only [eval,evalAt] at e
        rw [maskId m lt h.2.1 o h.2.2] at e
        rw [show D.dep j = .empty from ok _ h.1,View.join_empty,View.join_empty] at d
        exact ⟨(Option.some.inj e).symm.trans hx.symm,d.symm⟩⟩
    else none
  else none

end Bits

namespace Bits

theorem narrowModel {k : KnownBits} {x : UInt64} {n : Nat} (lt : x.toNat < 2^n)
    (h : ∀ i, i < n → HoldsBit k x.toNat i) : Models (k.narrow n) (.word x) := by
  apply model; intro i
  dsimp only [HoldsBit,KnownBits.narrow,KnownBits.high]
  rw [bor,bxor,maskBit,maskBit,band,maskBit]
  by_cases lo : i < n
  · have good := h i lo
    by_cases small : i < 64
    · rw [decide_eq_true lo,decide_eq_true small,Bool.and_true,show (true ^^ true) = false from rfl,
        Bool.or_false]; exact good
    have e := off (show x.toNat < 2^64 from x.toBitVec.isLt) (Nat.le_of_not_lt small)
    rw [decide_eq_true lo,Bool.and_true]
    exact ⟨fun _ => e,good.2⟩
  rw [decide_eq_false lo,Bool.and_false]
  exact ⟨fun _ => off lt (Nat.le_of_not_lt lo),fun e => nomatch e⟩

theorem truncModel {a : KnownBits} (h : Models a (.word x₀)) (w : IntWidth) :
    Models (a.narrow w.bitWidth) (.word (w.trunc64 x₀)) := by
  apply narrowModel
  · rw [IntWidth.trunc64,asNat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  intro i lt
  unfold HoldsBit
  rw [IntWidth.trunc64,asNat,modBit,decide_eq_true lt,Bool.and_true]
  exact info h i

-- The counting helpers in Base are private. Their equations agree by
-- reduction at each of the four fixed widths.
private def leading (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if x < 2^n then leading x n + 1 else 0
private def trailing : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 == 0 then trailing n (x / 2) + 1 else 0
theorem lead (w : IntWidth) (x : UInt64) : evalUnOp .w64 (.clz w) x =
    w.trunc64 (UInt64.ofNat (leading (w.trunc64 x).toNat w.bitWidth)) := by cases w <;> rfl
theorem trail (w : IntWidth) (x : UInt64) : evalUnOp .w64 (.ctz w) x =
    w.trunc64 (UInt64.ofNat (trailing w.bitWidth (w.trunc64 x).toNat)) := by cases w <;> rfl

theorem leadingBound (x n : Nat) : leading x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [leading]; split
    · exact Nat.succ_le_succ ih
    exact Nat.zero_le _

theorem trailingBound (n x : Nat) : trailing n x ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [trailing]; split
    · exact Nat.succ_le_succ (ih _)
    exact Nat.zero_le _

theorem onesBound (x n : Nat) : countOnes x n ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [countOnes,Nat.add_comm]
    exact Nat.add_le_add (ih _) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))

theorem countBound (w : IntWidth) (n : Nat) (h : n ≤ w.bitWidth) :
    Models (.bounded (1+w.bitWidth.log2)) (.word (w.trunc64 (UInt64.ofNat n))) := by
  apply highBound _ (by cases w <;> decide)
  rw [IntWidth.trunc64,asNat,uint64_toNat_ofNat_lt (Nat.lt_of_le_of_lt h (by cases w <;> decide))]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le ..) h) (by cases w <;> decide)

theorem notModel {a : KnownBits} (h : Models a (.word x₀)) (lt : x₀.toNat < 2^w.bitWidth) :
    Models (a.unary (.bnot w)) (.word (evalUnOp .w64 (.bnot w) x₀)) := by
  have b : mask w.bitWidth - x₀.toNat < 2^w.bitWidth :=
    Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  dsimp only [KnownBits.unary,evalUnOp]
  rw [modulus,Nat.mod_eq_of_lt lt]
  have e := uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le b (by cases w <;> decide))
  apply narrowModel
  · exact e.symm ▸ b
  intro i lo
  change HoldsBit _ (UInt64.ofNat (mask w.bitWidth - x₀.toNat)).toNat _
  dsimp only [HoldsBit]
  rw [e,flipBit lt lo]
  exact ⟨fun p => by rw [(info h i).2 p]; rfl,fun p => by rw [(info h i).1 p]; rfl⟩


theorem rightBit (x k i : Nat) : bit (x >>> k) i = bit x (k+i) := by
  rw [bit,bit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_add]

theorem leftLow (x k i : Nat) (lt : i < k) : bit (x <<< k) i = false := by
  have e := modBit (x <<< k) k i
  rw [Nat.shiftLeft_eq,Nat.mul_mod_left,zero,decide_eq_true lt,Bool.and_true] at e
  rw [Nat.shiftLeft_eq]; exact e.symm

theorem leftHigh (x k i : Nat) : bit (x <<< k) (k+i) = bit x i := by
  rw [bit,bit,Nat.shiftLeft_eq,Nat.pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem shiftModel {a b : KnownBits} (ha : Models a (.word x₀)) (hb : Models b (.word y₀))
    (hx : x₀.toNat < 2^w.bitWidth) (hy : y₀.toNat < 2^w.bitWidth)
    (o : AluOp) (ops : o = .shl ∨ o = .shr) :
    Models (a.binary b w.bitWidth o) (.word (evalAluOp o w x₀ y₀)) := by
  have eqx : x₀.toNat % 256^w.byteWidth = x₀.toNat := by rw [modulus,Nat.mod_eq_of_lt hx]
  have eqy : y₀.toNat % 256^w.byteWidth = y₀.toNat := by rw [modulus,Nat.mod_eq_of_lt hy]
  let k := y₀.toNat % w.bitWidth
  have lt : k < w.bitWidth := Nat.mod_lt _ (by cases w <;> decide)
  have size : 2^(w.bitWidth-k)*2^k = 2^w.bitWidth := by
    rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lt)]
  cases hit : b.value with
  | none =>
    rcases ops with rfl|rfl <;> dsimp only [KnownBits.binary] <;> rw [hit]
    all_goals
      apply highBound _ (by cases w <;> decide)
      dsimp only [evalAluOp]; rw [asNat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  | some v =>
    cases RawVal.word.inj (value hb hit)
    rcases ops with rfl|rfl
    · dsimp only [KnownBits.binary]
      rw [hit]
      dsimp only
      rw [ite_eq_left rfl]
      apply narrowModel
      · dsimp only [evalAluOp]; rw [asNat]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      intro i lo
      dsimp only [HoldsBit,evalAluOp]
      rw [eqx,eqy,asNat,modBit,decide_eq_true lo,Bool.and_true,bor,maskBit]
      by_cases small : i < k
      · rw [leftLow _ _ _ small,leftLow _ _ _ small,leftLow _ _ _ small]
        exact ⟨fun _ => rfl,fun e => nomatch e⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
      rw [leftHigh,leftHigh,leftHigh,decide_eq_false small,Bool.or_false]
      exact info ha j
    dsimp only [KnownBits.binary]
    rw [hit]
    dsimp only
    rw [ite_eq_right (by decide : ¬ AluOp.shr = .shl)]
    apply narrowModel
    · dsimp only [evalAluOp]; rw [eqx,eqy,asNat]
      apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (size.symm ▸ hx)
    intro i lo
    dsimp only [HoldsBit,evalAluOp]
    rw [eqx,eqy,asNat,modBit,decide_eq_true (Nat.lt_of_lt_of_le lo (Nat.sub_le ..)),
      Bool.and_true,rightBit,rightBit,rightBit]
    exact info ha _

theorem compareModel (o : AluOp)
    (ops : o = .eq ∨ o = .lt ∨ o = .le ∨ o = .slt ∨ o = .sle) (w : IntWidth) (x y : UInt64) :
    Models (.bounded 1) (.word (evalAluOp o w x y)) := by
  apply highBound _ (by decide)
  rcases ops with rfl|rfl|rfl|rfl|rfl
  all_goals
    dsimp only [evalAluOp]
    rw [asNat]
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    split <;> decide

theorem meetModel {a b : KnownBits} (ha : Models a (.word x₀)) (hb : Models b (.word y₀))
    (hx : x₀.toNat < 2^w.bitWidth) (hy : y₀.toNat < 2^w.bitWidth) (c : UInt64) :
    Models (a.meet b) (.word (evalSelect w c x₀ y₀)) := by
  apply model
  intro i
  dsimp only [HoldsBit,KnownBits.meet,evalSelect]
  rw [band,band]
  split
  · rw [truncId hy]
    exact ⟨fun h => (info hb i).1 (Bool.and_eq_true_iff.mp h).2,
      fun h => (info hb i).2 (Bool.and_eq_true_iff.mp h).2⟩
  rw [truncId hx]
  exact ⟨fun h => (info ha i).1 (Bool.and_eq_true_iff.mp h).1,
    fun h => (info ha i).2 (Bool.and_eq_true_iff.mp h).1⟩

end Bits

namespace Arithmetic

def M := 2^64
def H := 2^63
theorem fit (x : UInt64) : x.toNat < M := x.toBitVec.isLt
theorem wrap (x : Nat) : (UInt64.ofNat x).toNat = x % M := rfl
theorem pos : 0 < M := by decide

theorem sub (x y : UInt64) :
    (evalAluOp .sub .u64 x y).toNat = (x.toNat + M - y.toNat) % M := by
  change (UInt64.ofNat ((x.toNat % M + M - y.toNat % M) % M)).toNat = _
  rw [Nat.mod_eq_of_lt (fit x),Nat.mod_eq_of_lt (fit y),wrap,Nat.mod_mod]

theorem mul (x y : UInt64) :
    (evalAluOp .mul .u64 x y).toNat = x.toNat * y.toNat % M := by
  change (UInt64.ofNat (x.toNat % M * (y.toNat % M) % M)).toNat = _
  rw [Nat.mod_eq_of_lt (fit x),Nat.mod_eq_of_lt (fit y),wrap,Nat.mod_mod]

theorem cancel {a b k : Nat} (h : (a+k)%M = (b+k)%M) : a%M = b%M := by
  have le := Nat.le_of_lt (Nat.mod_lt k pos)
  rw [← Nat.add_mod_mod a k,← Nat.add_mod_mod b k] at h
  have r := congrArg (fun n => (n+(M-k%M))%M) h
  rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_assoc,Nat.add_assoc,
      Nat.add_sub_of_le le,Nat.add_mod_right,Nat.add_mod_right] at r
  exact r

theorem inverse {x y : Nat} (le : y ≤ M) :
    ((M-y)*x + y*x)%M = 0 := by
  rw [← Nat.add_mul,Nat.sub_add_cancel le,Nat.mul_mod_right]

theorem twice {x y : Nat} (lx : x ≤ M) (ly : y ≤ M) :
    (M-x)*(M-y)%M = x*y%M := by
  apply cancel (k := x*(M-y))
  rw [inverse lx,← Nat.mul_add,Nat.add_sub_of_le ly,Nat.mul_mod_left]

theorem negative {x b : Nat} (le : x ≤ M) :
    ((M-x%b) + b*(M-x/b))%M = (M-x)%M := by
  apply cancel (k := x)
  have a : x%b ≤ M := Nat.le_trans (Nat.mod_le ..) le
  have q : x/b ≤ M := Nat.le_trans (Nat.div_le_self ..) le
  have e := Nat.mod_add_div x b
  conv => lhs; arg 1; rhs; rw [← e]
  rw [Nat.add_add_add_comm,Nat.sub_add_cancel a,← Nat.mul_add,Nat.sub_add_cancel q,
    Nat.sub_add_cancel le,Nat.add_mod_left,Nat.mul_mod_left,Nat.mod_self]

theorem euclid (x y : UInt64) (sign : Bool) :
    evalAluOp .sub .u64 x (evalAluOp .mul .u64 (evalDivNz .w64 false sign x y) y) =
      evalDivNz .w64 true sign x y := by
  apply UInt64.toNat_inj.mp
  rw [sub,mul]
  have hx := fit x
  have hy := fit y
  have general (r q : UInt64) (eq : (r.toNat + y.toNat*q.toNat)%M = x.toNat%M) :
      (x.toNat + M - q.toNat*y.toNat%M)%M = r.toNat := by
    rw [Nat.mul_comm]
    apply Eq.trans _ (Nat.mod_eq_of_lt (fit r))
    apply cancel (k := y.toNat*q.toNat%M)
    rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ pos)) (Nat.le_add_left _ _)),
      Nat.add_mod_right,Nat.add_mod_mod,eq]
  apply general
  cases sign
  · change ((UInt64.ofNat (x.toNat%y.toNat)).toNat +
      y.toNat*(UInt64.ofNat (x.toNat/y.toNat)).toNat)%M = _
    rw [wrap,wrap,Nat.mod_add_mod,← Nat.add_mod_mod _ (_ * (_ % M)),
      Nat.mul_mod_mod,Nat.add_mod_mod,Nat.mod_add_div]
  dsimp only [evalDivNz]
  rw [show WordWidth.w64.maxAddr = 2^64 from rfl,show WordWidth.w64.halfAddr = 2^63 from rfl]
  rw [ite_eq_right (by decide : ¬(!true) = true),ite_eq_right (by decide : ¬(!true) = true)]
  repeat first | rw [ite_eq_left (rfl : true = true)] | rw [ite_eq_right (by decide : ¬false = true)]
  split
  · rename_i special
    rw [special.1,special.2]; decide
  rename_i normal
  generalize x.toNat = a at hx ⊢
  generalize y.toNat = b at hy ⊢
  rw [wrap,wrap]
  unfold M
  rw [Nat.mod_mod,Nat.mod_mod,Nat.mod_add_mod,← Nat.add_mod_mod _ (_ * (_ % 2^64)),
    Nat.mul_mod_mod,Nat.add_mod_mod]
  by_cases ha : a ≥ 2^63 <;> by_cases hb : b ≥ 2^63
  all_goals
    first | rw [decide_eq_true ha] | rw [decide_eq_false ha]
    first | rw [decide_eq_true hb] | rw [decide_eq_false hb]
    repeat first | rw [ite_eq_left (rfl : true = true)] | rw [ite_eq_right (by decide : ¬false = true)]
    split <;> try contradiction
    all_goals try (rename_i h; exact False.elim (h rfl))
  · have eq := negative (b := M-b) (x := M-a) (Nat.sub_le ..)
    rw [Nat.sub_sub_self (Nat.le_of_lt hx)] at eq
    have r := twice (Nat.le_of_lt hy) (Nat.le_trans (Nat.div_le_self (M-a) (M-b)) (Nat.sub_le ..))
    unfold M at r
    rw [← Nat.add_mod_mod _ (_ * _),← r,Nat.add_mod_mod]; exact eq
  · have eq := negative (b := b) (x := M-a) (Nat.sub_le ..)
    rw [Nat.sub_sub_self (Nat.le_of_lt hx)] at eq
    exact eq
  · have r := twice (Nat.sub_le M b) (Nat.le_trans (Nat.div_le_self a (M-b)) (Nat.le_of_lt hx))
    rw [Nat.sub_sub_self (Nat.le_of_lt hy)] at r
    unfold M at r
    rw [← Nat.add_mod_mod _ (_ * _),r,Nat.add_mod_mod,Nat.mod_add_div]
  rw [Nat.mod_add_div]

end Arithmetic

namespace Arithmetic

theorem powStrict {a b : Nat} (h : a < b) : 2^a < 2^b := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 2 > 0) h)
  rw [Nat.pow_succ,Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem shiftMul {w : IntWidth} (x y c : UInt64)
    (lt : c.toNat < w.bitWidth) (h : y.toNat = 2^c.toNat) :
    evalAluOp .shl w x c = evalAluOp .mul w x y := by
  have pow : y.toNat < 2 ^ w.bitWidth := by
    rw [h]; exact powStrict lt
  have small : c.toNat < 2 ^ w.bitWidth := Nat.lt_trans lt (by cases w <;> decide)
  dsimp only [evalAluOp]
  rw [modulus,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt pow,h,Nat.shiftLeft_eq]

theorem splitPower {k : Nat} (le : k ≤ 64) : 2^k * 2^(64-k) = M := by
  rw [← Nat.pow_add,Nat.add_sub_of_le le]; rfl

theorem shr {x c : UInt64} (h : c.toNat < 64) :
    (evalAluOp .shr .u64 x c).toNat = x.toNat / 2^c.toNat := by
  change (UInt64.ofNat (((x.toNat%M) >>> (c.toNat%M%64)) % M)).toNat = _
  rw [wrap,Nat.mod_mod,Nat.mod_eq_of_lt (fit x),Nat.mod_eq_of_lt (fit c),Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (fit x))]

theorem sar {x c : UInt64} (h : c.toNat < 64) :
    (evalAluOp .sar .u64 x c).toNat =
      (if x.toNat < H then x.toNat / 2^c.toNat
        else x.toNat / 2^c.toNat + (M - 2^(64-c.toNat))) % M := by
  change (UInt64.ofNat ((if x.toNat%M < H then (x.toNat%M) >>> (c.toNat%M%64)
    else ((x.toNat%M) >>> (c.toNat%M%64)) ||| (M-2^(64-c.toNat%M%64))) % M)).toNat = _
  rw [wrap,Nat.mod_mod,Nat.mod_eq_of_lt (fit x),Nat.mod_eq_of_lt (fit c),Nat.mod_eq_of_lt h]
  unfold M
  rw [orFill (show x.toNat < 2^64 from fit x) h,Nat.shiftRight_eq_div_pow]

theorem addition (x y : UInt64) :
    (evalAluOp .add .u64 x y).toNat = (x.toNat + y.toNat)%M := by
  change (UInt64.ofNat ((x.toNat%M + y.toNat%M)%M)).toNat = _
  rw [wrap,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod]

theorem topDiv {d m : Nat} (hp : 0 < d) (eq : d*m = M) :
    (M-1)/d = m-1 := by
  have pm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,Nat.mul_zero] at eq; exact (Nat.ne_of_gt pos) eq.symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm,Nat.mul_sub_one,eq]
    exact Nat.sub_le_sub_left hp _
  rw [Nat.sub_add_cancel pm,Nat.mul_comm,eq]
  exact Nat.sub_lt pos (by decide)

theorem bias64 {a c : UInt64} {k : Nat} (lo : 0 < k) (hi : k < 63) (hc : c.toNat = 64-k) :
    (evalAluOp .shr .u64 (evalAluOp .sar .u64 a (UInt64.ofNat 63)) c).toNat =
      if a.toNat < H then 0 else mask k := by
  have lt : c.toNat < 64 := hc ▸ Nat.sub_lt (by decide) lo
  have k63 : (UInt64.ofNat 63).toNat = 63 := rfl
  rw [shr lt,sar (by decide),k63,hc]
  split
  · rename_i h
    rw [Nat.div_eq_of_lt (show a.toNat < 2^63 from h),Nat.zero_mod,Nat.zero_div]
  rename_i h
  have one := Nat.div_eq_of_lt_le (k := 1) (n := 2^63) (m := a.toNat)
    (by rw [Nat.one_mul]; exact Nat.le_of_not_lt h) (fit a)
  have last : 1 + (M-2^(64-63)) = M-1 := by decide
  rw [one,last,Nat.mod_eq_of_lt (Nat.sub_lt pos (by decide))]
  exact topDiv (Nat.pow_pos (by decide))
    ((Nat.mul_comm ..).trans (splitPower (Nat.le_of_lt (Nat.lt_trans hi (by decide)))))

theorem rounded {a d m : Nat} (ha : a < M) (hp : 0 < d) (eq : d*m = M) :
    (a + (d-1))/d + (M-a)/d = m := by
  let x := M-a
  have lo : x/d ≤ m := by
    have le := Nat.div_le_div_right (Nat.sub_le M a) (c := d)
    rw [show M/d = m by rw [← eq,Nat.mul_div_cancel_left _ hp]] at le
    exact le
  have small : x%d ≤ d-1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp)
  have e : a+(d-1) = (d-1-x%d) + d*(m-x/d) := by
    apply Nat.add_right_cancel (m := x)
    conv => rhs; rhs; rw [← Nat.mod_add_div x d]
    rw [Nat.add_add_add_comm,Nat.sub_add_cancel small,← Nat.mul_add,Nat.sub_add_cancel lo,eq,
      Nat.add_comm a, Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt ha)]
  rw [e,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt hp (by decide))),Nat.zero_add]
  exact Nat.sub_add_cancel lo

theorem biased {a k : Nat} (h : H ≤ a) (ha : a < M) (hk : k < 64) :
    let b := (a+mask k)%M
    (if b < H then b/2^k else b/2^k + (M - 2^(64-k)))%M =
      (M-(M-a)/2^k)%M := by
  dsimp only
  have eq := splitPower (Nat.le_of_lt hk)
  have hp := Nat.pow_pos (n := k) (by decide : 0 < 2)
  have e := rounded ha hp eq
  have le : 2^(64-k) ≤ M := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  by_cases lt : a + mask k < M
  · rw [Nat.mod_eq_of_lt lt,ite_eq_right (Nat.not_lt_of_le (Nat.le_trans h (Nat.le_add_right ..)))]
    have eq' : (a+mask k)/2^k + (M-2^(64-k)) + (M-a)/2^k = M := by
      rw [Nat.add_right_comm,mask,e,Nat.add_sub_of_le le]
    rw [Nat.sub_eq_of_eq_add eq'.symm]
  have ge := Nat.le_of_not_lt lt
  have near : M-a < 2^k := Nat.lt_of_le_of_lt (Nat.sub_le_iff_le_add'.mpr ge)
    (Nat.sub_lt hp (by decide))
  have small : a + mask k - M < 2^k := by
    apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hp (by decide : 0 < 1))
    apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.add_comm _ M]; exact Nat.add_le_add_right (Nat.le_of_lt ha) _
  have fitBias := Nat.lt_trans small (show 2^k < M from powStrict hk)
  have bound : a + mask k - M < H :=
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hk))
  rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt fitBias,ite_eq_left bound,Nat.div_eq_of_lt small,
    Nat.div_eq_of_lt near,Nat.sub_zero,Nat.mod_self,Nat.zero_mod]


theorem positiveDiv (x y : UInt64) (rem : Bool) (hy : y.toNat < H) :
    (evalDivNz .w64 rem true x y).toNat =
    let f := fun a => if rem then a % y.toNat else a / y.toNat
    (if x.toNat < H then f x.toNat else M-f (M-x.toNat))%M := by
  have ne : ¬(x.toNat = 2^63 ∧ y.toNat = 2^64-1) := by
    intro e
    rw [e.2] at hy
    exact (by decide : ¬2^64-1 < H) hy
  dsimp only [evalDivNz]
  rw [show WordWidth.w64.maxAddr = 2^64 from rfl,show WordWidth.w64.halfAddr = 2^63 from rfl]
  rw [ite_eq_right (by decide : ¬(!true) = true),ite_eq_right ne,
    decide_eq_false (show ¬y.toNat ≥ 2^63 from Nat.not_le_of_lt hy),wrap]
  unfold M H
  rw [Nat.mod_mod]
  by_cases lo : x.toNat < 2^63
  · rw [ite_eq_left lo,decide_eq_false (Nat.not_le_of_lt lo)]
    cases rem <;> rfl
  rw [ite_eq_right lo,decide_eq_true (Nat.le_of_not_lt lo)]
  cases rem <;> rfl

theorem unitDiv (x y : UInt64) (sign rem : Bool) (hy : y.toNat = 1) :
    evalDivNz .w64 rem sign x y = if rem then UInt64.ofNat 0 else x := by
  cases sign
  · change UInt64.ofNat (if rem then x.toNat % y.toNat else x.toNat / y.toNat) = _
    rw [hy,Nat.mod_one,Nat.div_one]
    cases rem
    · exact UInt64.ofNat_toNat
    rfl
  apply UInt64.toNat_inj.mp
  rw [positiveDiv x y _ (by rw [hy]; decide),hy]
  cases rem
  · change (if x.toNat < H then x.toNat / 1 else M-((M-x.toNat)/1))%M = x.toNat
    rw [Nat.div_one,Nat.div_one,Nat.sub_sub_self (Nat.le_of_lt (fit x)),ite_self,
      Nat.mod_eq_of_lt (fit x)]
  change (if x.toNat < H then x.toNat % 1 else M-((M-x.toNat)%1))%M = 0
  rw [Nat.mod_one,Nat.mod_one,Nat.sub_zero]
  split <;> first | exact Nat.zero_mod _ | exact Nat.mod_self _

theorem simpleDiv (x y c : UInt64) (sign rem : Bool) (k : Nat) (lt : k < 64)
    (hy : y.toNat = 2^k) (hc : c.toNat = if rem then mask k else k)
    (allow : sign = true → x.toNat < H ∧ k < 63) :
    evalAluOp (if rem then .and else .shr) .u64 x c = evalDivNz .w64 rem sign x y := by
  apply UInt64.toNat_inj.mp
  have right : (evalDivNz .w64 rem sign x y).toNat =
      (if rem then x.toNat % y.toNat else x.toNat / y.toNat)%M := by
    cases sign
    · exact wrap _
    have a := allow rfl
    rw [positiveDiv x y _ (by rw [hy]; exact powStrict a.2)]
    dsimp only
    rw [ite_eq_left a.1]
  rw [right,hy]
  cases rem
  · change c.toNat = k at hc
    change (evalAluOp .shr .u64 x c).toNat = (x.toNat/2^k)%M
    rw [shr (by rw [hc]; exact lt),hc,Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (fit x))]
  change c.toNat = mask k at hc
  change (UInt64.ofNat (((x.toNat%M) &&& (c.toNat%M))%M)).toNat = (x.toNat%2^k)%M
  rw [wrap,Nat.mod_mod,Nat.mod_eq_of_lt (fit x),Nat.mod_eq_of_lt (fit c),hc,andMask]

theorem signedDiv (x y c l z : UInt64)
    (lo : 0 < c.toNat) (lt : c.toNat < 63)
    (hy : y.toNat = 2^c.toNat) (hl : l.toNat = 64-c.toNat) (hz : z.toNat = 63) :
    evalAluOp .sar .u64 (evalAluOp .add .u64 x
      (evalAluOp .shr .u64 (evalAluOp .sar .u64 x z) l)) c = evalDivNz .w64 false true x y := by
  apply UInt64.toNat_inj.mp
  have lt' : c.toNat < 64 := Nat.lt_trans lt (by decide)
  have ez : z = UInt64.ofNat 63 := UInt64.toNat_inj.mp hz
  rw [positiveDiv x y _ (by rw [hy]; exact powStrict lt),hy,sar lt',addition,ez,bias64 lo lt hl]
  dsimp only
  by_cases small : x.toNat < H
  · rw [ite_eq_left small,Nat.add_zero,Nat.mod_eq_of_lt (fit x),ite_eq_left small,ite_eq_left small]
    rfl
  rw [ite_eq_right small,ite_eq_right small]
  exact biased (Nat.le_of_not_lt small) (fit x) lt'

theorem positiveBit {x : UInt64} {k : KnownBits} (h : Models k (.word x))
    (z : bit k.zeros 63 = true) : x.toNat < H := by
  have e := (info h 63).1 z
  by_cases lt : x.toNat < H
  · exact lt
  have one := Nat.div_eq_of_lt_le (k := 1) (n := 2^63) (m := x.toNat)
    (by rw [Nat.one_mul]; exact Nat.le_of_not_lt lt) (fit x)
  rw [bit,one] at e
  contradiction


def wordFact (L : Store) (i : Nat) :
    Option {x : UInt64 // Fact.literal i (.word x) ∈ L} := do
  let ⟨.word x,e⟩ ← constant L i | none
  return ⟨x,e⟩

def literalAt (L : Store) (n : Nat) :
    Option {i : Nat // Fact.literal i (.word (UInt64.ofNat n)) ∈ L ∧ Fact.clean i ∈ L} :=
  match (L.constants (.word (UInt64.ofNat n))).find? (fun z => match z with
    | .literal j (.word y) => y.toNat == n && decide (Fact.clean j ∈ L)
    | _ => false) with
  | some (.literal j _) =>
    if h : Fact.literal j (.word (UInt64.ofNat n)) ∈ L ∧ Fact.clean j ∈ L then
      some ⟨j,h⟩
    else none
  | _ => none

def argsAt (L : Store) (i : Nat) (op : PureOp) :
    Option {p : Nat × Nat // Fact.app i .u64 op [p.1,p.2] ∈ L} :=
  match (L.read i).find? (fun z => match z with
    | .app j .u64 p [_,_] => decide (i = j ∧ op = p)
    | _ => false) with
  | some (.app _ _ _ [a,b]) =>
    if h : Fact.app i .u64 op [a,b] ∈ L then some ⟨(a,b),h⟩ else none
  | _ => none

theorem binaryDep {a b k : Nat} (ok : Valid ξ tid D L) (app : Fact.app k w op [a,b] ∈ L) :
    D.dep k = (D.dep a).join (D.dep b) := by
  have h := (ok _ app).2
  dsimp only [List.map,joins] at h
  rw [View.join_empty] at h
  exact h.symm

theorem binaryVal {a b k : Nat} {o : AluOp}
    (ok : Valid ξ tid D L) (app : Fact.app k w (.alu o) [a,b] ∈ L)
    (x : D.val a = .word x₀) (y : D.val b = .word y₀) :
    D.val k = .word (evalAluOp o w x₀ y₀) := by
  have e := (ok _ app).1
  dsimp only [List.map] at e
  rw [x,y] at e
  exact (Option.some.inj e).symm

theorem divArgs {a b k : Nat} {rem sign : Bool}
    (ok : Valid ξ tid D L) (app : Fact.app k .u64 (.divNz rem sign) [a,b] ∈ L) :
    ∃ x y, D.val a = .word x ∧ D.val b = .word y ∧
      D.val k = .word (evalDivNz .w64 rem sign x y) := by
  have e := (ok _ app).1
  dsimp only [List.map] at e
  generalize D.val a = x, D.val b = y at e ⊢
  cases x <;> cases y <;> try cases e
  dsimp only [eval,evalAt] at e
  split at e <;> try contradiction
  exact ⟨_,_,rfl,rfl,(Option.some.inj e).symm⟩

def product (L : Store) (w : IntWidth) (a c : Nat) : Option (Derive L) := do
  let ⟨k,ck⟩ ← wordFact L c
  guard (k.toNat < w.bitWidth)
  if h : Fact.app 0 w (.alu .shl) [a,c] ∈ L ∧ Fact.clean c ∈ L ∧
      k.toNat < w.bitWidth ∧ 2^k.toNat < M then
    let ⟨b,byval,clear⟩ ← literalAt L (2^k.toNat)
    return ⟨.app 0 w (.alu .mul) [a,b],by
      intro D ξ tid ok
      constructor
      · have e := (ok _ h.1).1
        dsimp only [List.map] at e ⊢
        rw [show D.val c = .word k from ok _ ck] at e
        rw [show D.val b = .word _ from ok _ byval]
        generalize D.val a = x at e ⊢
        cases x <;> try cases e
        dsimp only [eval,evalAt] at e ⊢
        rw [shiftMul _ (UInt64.ofNat (2^k.toNat)) k h.2.2.1 (uint64_toNat_ofNat_lt h.2.2.2)] at e
        exact e
      dsimp only [List.map,joins]
      rw [binaryDep ok h.1,show D.dep b = .empty from ok _ clear,
        show D.dep c = .empty from ok _ h.2.1,View.join_empty]⟩
  else none

def matchDerived (L : Store) : Option (Choice L 0) :=
  match L.read 0 with
  | .app 0 w op js :: _ => reuse L w op js
  | _ => none

def remOrder (L : Store) (a p q b : Nat) (sign : Bool) : Option (Derive L) := do
  if prod : Fact.app p .u64 (.alu .mul) [q,b] ∈ L then
    if h : Fact.app 0 .u64 (.alu .sub) [a,p] ∈ L ∧
        Fact.app q .u64 (.divNz false sign) [a,b] ∈ L then
      return ⟨.app 0 .u64 (.divNz true sign) [a,b],by
        intro D ξ tid ok
        obtain ⟨x,y,hx,hy,hq⟩ := divArgs ok h.2
        have hp := binaryVal ok prod hq hy
        have out := binaryVal ok h.1 hx hp
        constructor
        · have nz := (ok _ h.2).1
          dsimp only [List.map] at nz ⊢
          rw [hx,hy] at nz
          rw [hx,hy,out,euclid]
          dsimp only [eval,evalAt] at nz ⊢
          split at nz
          · contradiction
          rename_i ne; rw [ite_eq_right ne]; rfl
        dsimp only [List.map,joins] at prod ⊢
        rw [binaryDep ok h.1,binaryDep ok prod,binaryDep ok h.2,View.join_empty,
          View.join_assoc,View.join_self,← View.join_assoc,View.join_self]⟩
    else none
  else none

def remainder (L : Store) (a p : Nat) (sign : Bool) : Option (Derive L) := do
  let ⟨(q,b),_⟩ ← argsAt L p (.alu .mul)
  remOrder L a p q b sign <|> remOrder L a p b q sign

theorem evalD {sign rem : Bool} (x y : UInt64) (lt : 0 < y.toNat) :
    eval .u64 (.divNz rem sign) [.word x,.word y] = some (.word (evalDivNz .w64 rem sign x y)) := by
  dsimp only [eval,evalAt]
  rw [ite_eq_right (fun h : (y.toNat == 0) = true => (Nat.ne_of_gt lt) (Nat.beq_eq.mp h))]; rfl

def power (L : Store) (a c : Nat) (rem sign : Bool) : Option (Derive L) := do
  let ⟨v,hv⟩ ← wordFact L c
  let k := if rem then (1+v.toNat).log2 else v.toNat
  guard (k < 64)
  let ⟨b,hb,cl⟩ ← literalAt L (2^k)
  let _ ← findApp L .u64 (.divNz rem sign) [a,b]
  let ⟨bits,model⟩ ← known L a .u64
  if h : Fact.app 0 .u64 (.alu (if rem then .and else .shr)) [a,c] ∈ L ∧
      Fact.clean c ∈ L ∧ k < 64 ∧ v.toNat = (if rem then mask k else k) ∧
      (sign = true → bit bits.zeros 63 = true ∧ k < 63) then
    return ⟨.app 0 .u64 (.divNz rem sign) [a,b],by
      intro D ξ tid ok
      obtain ⟨app,cc,lt,count,allow⟩ := h
      have m : Models bits (D.val a) := model ok
      obtain ⟨x,hx,z,o⟩ := m
      have hg := binaryVal ok app hx (show D.val c = .word v from ok _ hv)
      have eq : (UInt64.ofNat (2^k)).toNat = 2^k := uint64_toNat_ofNat_lt (powStrict lt)
      constructor
      · dsimp only [List.map]
        rw [hx,show D.val b = .word _ from ok _ hb,hg,simpleDiv _ _ v sign rem k lt eq count
          (fun h => ⟨positiveBit (k := bits) ⟨_,rfl,z,o⟩ (allow h).1,(allow h).2⟩)]
        exact evalD _ _ (by rw [eq]; exact Nat.pow_pos (by decide))
      dsimp only [List.map,joins]
      rw [binaryDep ok app,show D.dep b = .empty from ok _ cl,
        show D.dep c = .empty from ok _ cc,View.join_empty]⟩
  else none

-- The commutativity lemma puts the reversed addition first. Check both
-- input symbols against the original equation before using the bias.
def signed (L : Store) (s c : Nat) : Option (Derive L) := do
  let ⟨v,hv⟩ ← wordFact L c
  guard (v.toNat < 63)
  let ⟨b,hb,cb⟩ ← literalAt L (2^v.toNat)
  let ⟨(bias,a),_⟩ ← argsAt L s (.alu .add)
  let ⟨(sg,l),hl⟩ ← argsAt L bias (.alu .shr)
  let ⟨(_,z),_⟩ ← argsAt L sg (.alu .sar)
  let ⟨m,hm⟩ ← wordFact L l
  let ⟨n,hn⟩ ← wordFact L z
  if h : Fact.app 0 .u64 (.alu .sar) [s,c] ∈ L ∧ Fact.app s .u64 (.alu .add) [a,bias] ∈ L ∧
      Fact.app sg .u64 (.alu .sar) [a,z] ∈ L ∧ Fact.bound a .u64 ∈ L ∧
      Fact.clean c ∈ L ∧ Fact.clean l ∈ L ∧ Fact.clean z ∈ L ∧
      0 < v.toNat ∧ v.toNat < 63 ∧ m.toNat = 64-v.toNat ∧ n.toNat = 63 then
    return ⟨.app 0 .u64 (.divNz false true) [a,b],by
      intro D ξ tid ok
      obtain ⟨fin,add,neg,bound,cc,cl,cz,lo,lt,sh,top⟩ := h
      obtain ⟨x,hx,_⟩ := ok _ bound
      have eq : (UInt64.ofNat (2^v.toNat)).toNat = 2^v.toNat :=
        uint64_toNat_ofNat_lt (powStrict (Nat.lt_trans lt (by decide)))
      have g := binaryVal ok neg hx (show D.val z = .word n from ok _ hn)
      have j := binaryVal ok hl g (show D.val l = .word m from ok _ hm)
      have sum := binaryVal ok add hx j
      have out := binaryVal ok fin sum (show D.val c = .word v from ok _ hv)
      constructor
      · dsimp only [List.map]
        rw [hx,show D.val b = .word _ from ok _ hb,out,signedDiv _ _ v m n lo lt eq sh top]
        exact evalD _ _ (by rw [eq]; exact Nat.pow_pos (by decide))
      dsimp only [List.map,joins] at hl ⊢
      rw [binaryDep ok fin,binaryDep ok add,binaryDep ok hl,binaryDep ok neg,
        show D.dep b = .empty from ok _ cb,show D.dep z = .empty from ok _ cz,
        show D.dep l = .empty from ok _ cl,show D.dep c = .empty from ok _ cc]
      repeat rw [View.join_empty]
      rw [View.join_self]⟩
  else none

def unitRem (L : Store) (a b : Nat) (sign : Bool) : Option (Derive L) := do
  if h : Fact.app 0 .u64 (.divNz true sign) [a,b] ∈ L ∧ Fact.literal b (.word 1) ∈ L then
    return ⟨.literal 0 (.word 0),by
      intro D ξ tid ok
      obtain ⟨x,y,_,hy,out⟩ := divArgs ok h.1
      have e : y = 1 := RawVal.word.inj (hy.symm.trans (ok _ h.2))
      rw [e,unitDiv x 1 sign true rfl] at out
      exact out⟩
  else none

def unitQuot (L : Store) (a b : Nat) (sign : Bool) : Option (Choice L 0) := do
  if h : Fact.app 0 .u64 (.divNz false sign) [a,b] ∈ L ∧ Fact.literal b (.word 1) ∈ L ∧
      Fact.clean b ∈ L then
    return ⟨a,by
      intro D ξ tid ok
      obtain ⟨x,y,hx,hy,out⟩ := divArgs ok h.1
      have e : y = 1 := RawVal.word.inj (hy.symm.trans (ok _ h.2.1))
      rw [e,unitDiv x 1 sign false rfl] at out
      refine ⟨out.trans hx.symm,?_⟩
      rw [binaryDep ok h.1,show D.dep b = .empty from ok _ h.2.2,View.join_empty]⟩
  else none


def derive (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) : Option (Derive L) :=
  match op,js with
  | .divNz true sign,[a,b] => unitRem L a b sign
  | .alu .and,[a,b] => power L a b true false <|> power L a b true true
  | .alu .shr,[a,b] => power L a b false false <|> power L a b false true
  | .alu .sar,[a,b] => signed L a b
  | .alu .shl,[a,b] => product L w a b
  | .alu .sub,[a,b] => remainder L a b false <|> remainder L a b true
  | _,_ => none
end Arithmetic

namespace Bits

def selectBits (L : Store) (k : IntWidth) (c a b : Nat) : Option (Derive L) := do
  if h : Fact.app 0 .u64 (.select k) [c,a,b] ∈ L ∧ Fact.bound a k ∈ L ∧ Fact.bound b k ∈ L then
    let ⟨p,hp⟩ ← known L a k
    let ⟨q,hq⟩ ← known L b k
    return ⟨.bits 0 (p.meet q),by
      intro D ξ tid ok
      obtain ⟨x,g,hx⟩ := ok _ h.2.1
      obtain ⟨y,f,hy⟩ := ok _ h.2.2
      have u : Models p (D.val a) := hp ok
      have v : Models q (D.val b) := hq ok
      have e := (ok _ h.1).1
      dsimp only [List.map] at e
      rw [g] at u e
      rw [f] at v e
      generalize D.val c = cond at e
      cases cond <;> try cases e
      dsimp only [eval,evalAt] at e
      rw [Fact.ok,← Option.some.inj e]
      exact meetModel u v hx hy _⟩
  else none

def aluBits (L : Store) (w : IntWidth) (o : AluOp) (i j : Nat) : Option (Derive L) := do
  if h : Fact.app 0 w (.alu o) [i,j] ∈ L ∧ Fact.bound i w ∈ L ∧ Fact.bound j w ∈ L then
    if le : o = .le ∧ Fact.literal i (.word 0) ∈ L then
      return ⟨.literal 0 (.word 1),by
        intro D ξ tid ok
        obtain ⟨y,hy,_⟩ := ok _ h.2.2
        have out := Arithmetic.binaryVal ok h.1 (show D.val i = .word 0 from ok _ le.2) hy
        rw [le.1] at out
        dsimp only [evalAluOp] at out
        rw [show (0 : UInt64).toNat = 0 from rfl,Nat.zero_mod,ite_eq_left (Nat.zero_le _),
          show 1%256^w.byteWidth = 1 by cases w <;> rfl] at out
        exact out⟩
    if ops : o = .lt ∨ o = .le ∨ o = .slt ∨ o = .sle then
      return ⟨.bits 0 (.bounded 1),by
        intro D ξ tid ok
        obtain ⟨x,hx,_⟩ := ok _ h.2.1
        obtain ⟨y,hy,_⟩ := ok _ h.2.2
        rw [Fact.ok,Arithmetic.binaryVal ok h.1 hx hy]
        exact compareModel _ (.inr ops) _ _ _⟩
    if ops : o = .shl ∨ o = .shr then
      let ⟨a,ma⟩ ← known L i w
      let ⟨b,mb⟩ ← known L j w
      return ⟨.bits 0 (a.binary b w.bitWidth o),by
        intro D ξ tid ok
        obtain ⟨x,hx,lt⟩ := ok _ h.2.1
        obtain ⟨y,hy,le⟩ := ok _ h.2.2
        have u : Models a (D.val i) := ma ok
        have v : Models b (D.val j) := mb ok
        rw [hx] at u
        rw [hy] at v
        rw [Fact.ok,Arithmetic.binaryVal ok h.1 hx hy]
        exact shiftModel u v lt le _ ops⟩
    binary L w o i j
  else none

def widthOf (L : Store) (i : Nat) : Option {w : IntWidth // Fact.bound i w ∈ L} :=
  match (L.read i).find? (fun z => match z with | .bound j _ => i == j | _ => false) with
  | some (.bound _ w) => if mem : Fact.bound i w ∈ L then some ⟨w,mem⟩ else none
  | _ => none

theorem signBit (x : UInt64) (lt : x.toNat < 2^w.bitWidth) :
    bit x.toNat (w.bitWidth-1) = decide (x.toNat ≥ 2^(w.bitWidth-1)) := by
  by_cases small : x.toNat < 2^(w.bitWidth-1)
  · rw [off small (Nat.le_refl _),decide_eq_false (Nat.not_le_of_lt small)]
  have big := Nat.le_of_not_lt small
  have one := Nat.div_eq_of_lt_le (k := 1) (n := 2^(w.bitWidth-1))
    (by rw [Nat.one_mul]; exact big)
    (Nat.lt_of_lt_of_eq lt (by cases w <;> decide))
  rw [bit,one,decide_eq_true big]; rfl

theorem upper (w : IntWidth) (i : Nat) :
    bit (2^64-2^w.bitWidth) i = bit (KnownBits.high w.bitWidth) i := by
  by_cases lo : i < 64
  · have eq : 2^64-2^w.bitWidth = mask 64-mask w.bitWidth := by cases w <;> decide
    rw [eq,flipBit (by cases w <;> decide) lo,KnownBits.high,bxor,maskBit 64,
      decide_eq_true lo]
    cases bit (mask w.bitWidth) i <;> rfl
  rw [off (by cases w <;> decide : 2^64 - 2^w.bitWidth < 2^64) (Nat.le_of_not_lt lo),
    off (by cases w <;> decide : KnownBits.high w.bitWidth < 2^64) (Nat.le_of_not_lt lo)]

theorem sextBits (x : UInt64) (lt : x.toNat < 2^w.bitWidth) (i : Nat) :
    bit (evalUnOp .w64 (.sext w) x).toNat i =
    (bit x.toNat i || (bit x.toNat (w.bitWidth-1) && bit (KnownBits.high w.bitWidth) i)) := by
  have eq : evalUnOp .w64 (.sext w) x = UInt64.ofNat
      (if x.toNat < 2^(w.bitWidth-1) then x.toNat else 2^64-2^w.bitWidth+x.toNat) := by
    rw [evalUnOp,show WordWidth.w64.intWidth = .u64 from rfl,IntWidth.trunc64_u64,show WordWidth.w64.maxAddr = 2^64 from rfl]
    rw [truncId lt]
  rw [eq,signBit x lt]
  split
  · rename_i h
    rw [decide_eq_false (Nat.not_le_of_lt h),UInt64.ofNat_toNat,Bool.false_and,Bool.or_false]
  rename_i h
  have bound : 2^64 - 2^w.bitWidth + x.toNat < 2^64 := by
    have e := Nat.add_lt_add_left lt (2^64-2^w.bitWidth)
    rwa [Nat.sub_add_cancel (by cases w <;> decide)] at e
  have e := highBits (f := or) (by intro b; cases b <;> rfl) w.bitWidth x.toNat
    (2^(64-w.bitWidth)-1)
  rw [Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,show Nat.bitwise or 0 (2^(64-w.bitWidth)-1) =
    2^(64-w.bitWidth)-1 by rw [bitsUnroll]; rfl,Nat.mul_sub_one,
    show 2^w.bitWidth*2^(64-w.bitWidth) = 2^64 by cases w <;> decide] at e
  rw [decide_eq_true (Nat.le_of_not_lt h),Bool.true_and,uint64_toNat_ofNat_lt bound,
    Nat.add_comm,← e,opBit (f := or) rfl,upper]

theorem sextModel {a : KnownBits} (ma : Models a (.word x₀)) (lt : x₀.toNat < 2^w.bitWidth) :
    Models (a.unary (.sext w)) (.word (evalUnOp .w64 (.sext w) x₀)) := by
  let k := w.bitWidth-1
  change Models (if bit a.zeros k then a.narrow w.bitWidth else
    ⟨a.zeros &&& mask w.bitWidth,(a.ones &&& mask w.bitWidth) |||
      (if bit a.ones k then KnownBits.high w.bitWidth else 0)⟩) _
  split
  · rename_i h
    have sign := (info ma k).1 h
    have eq : evalUnOp .w64 (.sext w) x₀ = x₀ := by
      apply UInt64.toNat_inj.mp; apply Bits.ext; intro i
      rw [sextBits x₀ lt,sign,Bool.false_and,Bool.or_false]
    rw [eq]
    exact narrowModel lt (fun i _ => info ma i)
  apply model
  intro i
  dsimp only [HoldsBit]
  rw [band,bor,band,maskBit,sextBits x₀ lt]
  have z := info ma i
  have s := info ma k
  by_cases lo : i < w.bitWidth
  · have hh : bit (KnownBits.high w.bitWidth) i = false := by
      rw [KnownBits.high,bxor,maskBit,maskBit,decide_eq_true lo,
        decide_eq_true (Nat.lt_of_lt_of_le lo (by cases w <;> decide))]; rfl
    rw [decide_eq_true lo,Bool.and_true,Bool.and_true,hh,Bool.and_false,Bool.or_false]
    split <;> first | rw [hh,Bool.or_false]; exact z | rw [zero,Bool.or_false]; exact z
  rw [decide_eq_false lo,Bool.and_false,Bool.and_false,Bool.false_or]
  refine ⟨(fun e => nomatch e),?_⟩
  split
  · rename_i h
    intro b; rw [s.2 h,b,Bool.true_and,Bool.or_true]
  rw [zero]; intro bad; cases bad


def supports (w : IntWidth) : UnOp → Bool
  | .sext k | .bnot k => decide (w = k)
  | _ => true

theorem unaryModel {a : KnownBits} (ma : Models a (.word x₀)) (lt : x₀.toNat < 2^w.bitWidth)
    (u : UnOp) (can : supports w u = true) :
    Models (a.unary u) (.word (evalUnOp .w64 u x₀)) := by
  cases u with
  | bnot k =>
    have eq : w = k := of_decide_eq_true can
    cases eq
    exact notModel ma lt
  | trunc k => exact truncModel ma k
  | clz k =>
    rw [lead]
    exact countBound k _ (leadingBound ..)
  | ctz k =>
    rw [trail]
    exact countBound k _ (trailingBound ..)
  | popcnt k => exact countBound k _ (onesBound ..)
  | bswap k =>
    apply highBound _ (by cases k <;> decide)
    dsimp only [evalUnOp]
    rw [IntWidth.trunc64,asNat]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  | sext k =>
    have eq : w = k := of_decide_eq_true can
    cases eq
    exact sextModel ma lt

def unaryBits (L : Store) (u : UnOp) (i : Nat) : Option (Derive L) := do
  let ⟨w,bound⟩ ← widthOf L i
  if h : Fact.app 0 .u64 (.unop u) [i] ∈ L ∧ supports w u = true then
    let ⟨a,m⟩ ← known L i w
    return ⟨.bits 0 (a.unary u),by
      intro D ξ tid ok
      obtain ⟨x,hx,lt⟩ := ok _ bound
      have v : Models a (D.val i) := m ok
      have e := (ok _ h.1).1
      dsimp only [List.map] at e
      rw [hx] at v e
      dsimp only [eval,evalAt] at e
      rw [Fact.ok,← Option.some.inj e]
      exact unaryModel v lt _ h.2⟩
  else none

end Bits

namespace Translation

-- A common normal form for all four pairs of signs. Composition
-- adds offsets modulo the operand width, also for narrow integers.
theorem alu {o : AluOp} (op : o = .add ∨ o = .sub) (x y : UInt64)
    (hy : y.toNat < 2^w.bitWidth) :
    (evalAluOp o w x y).toNat = (x.toNat + delta w o y.toNat) % 2^w.bitWidth := by
  rcases op with rfl|rfl
  · dsimp only [evalAluOp]
    rw [asNat,modulus,Nat.mod_eq_of_lt hy,Nat.mod_add_mod]
    rfl
  dsimp only [evalAluOp]
  rw [asNat,modulus,Nat.mod_eq_of_lt hy,Nat.add_sub_assoc (Nat.le_of_lt hy),Nat.mod_add_mod]
  rfl

theorem compose {i j k a b : Nat} (h : Translates D i j w a) (t : Translates D j k w b) :
    Translates D i k w ((a+b)%2^w.bitWidth) := by
  obtain ⟨x,y,hx,hy,e,d⟩ := h
  obtain ⟨z,u,hz,hu,f,g⟩ := t
  cases hy.symm.trans hz
  refine ⟨x,u,hx,hu,?_,d.trans g⟩
  rw [f,e,Nat.mod_add_mod,Nat.add_assoc,Nat.add_mod_mod]

def lookup (L : Store) (i : Nat) (w : IntWidth) :
    Option {p : Nat × Nat // Fact.offset i p.1 w p.2 ∈ L} :=
  match (L.read i).find? (fun z => match z with
    | .offset j _ t _ => i == j && w == t
    | _ => false) with
  | some (.offset _ a _ k) =>
    if h : Fact.offset i a w k ∈ L then some ⟨(a,k),h⟩ else none
  | _ => none

def derive (L : Store) (w : IntWidth) (o : AluOp) (i j : Nat) : Option (Derive L) := do
  if h : (o = .add ∨ o = .sub) ∧ Fact.app 0 w (.alu o) [i,j] ∈ L ∧
      Fact.clean j ∈ L ∧ Fact.bound i w ∈ L then
    let ⟨y,mem⟩ ← Arithmetic.wordFact L j
    if lt : y.toNat < 2^w.bitWidth then
      let k := delta w o y.toNat
      have step : Entails L fun D => Translates D i 0 w k := by
        intro D ξ tid ok
        obtain ⟨x,hx,_⟩ := ok _ h.2.2.2
        have hy : D.val j = .word y := ok _ mem
        refine ⟨x,_,hx,Arithmetic.binaryVal ok h.2.1 hx hy,alu h.1 x y lt,?_⟩
        rw [Arithmetic.binaryDep ok h.2.1,show D.dep j = .empty from ok _ h.2.2.1,View.join_empty]
      match lookup L i w with
      | some ⟨(a,u),m⟩ =>
        return ⟨.offset 0 a w ((u+k)%2^w.bitWidth),fun ok => compose (ok _ m) (step ok)⟩
      | none =>
        return ⟨.offset 0 i w (k%2^w.bitWidth),by
          intro D ξ tid ok
          obtain ⟨x,z,hx,hz,e,d⟩ := step ok
          exact ⟨x,z,hx,hz,by rw [Nat.add_mod_mod,e],d⟩⟩
    else none
  else none

def matchOffset (L : Store) (w : IntWidth) : Option (Choice L 0) := do
  let ⟨(a,k),h⟩ ← lookup L 0 w
  if z : k = 0 ∧ Fact.bound a w ∈ L then
    return ⟨a,by
      intro D ξ tid ok
      obtain ⟨x,y,hx,hy,e,d⟩ := ok _ h
      obtain ⟨u,hu,lt⟩ := ok _ z.2
      cases hx.symm.trans hu
      rw [z.1,Nat.add_zero,Nat.mod_eq_of_lt lt] at e
      exact ⟨hy.trans ((congrArg RawVal.word (UInt64.toNat_inj.mp e)).trans hx.symm),d.symm⟩⟩
  let key := offsetKey L.depth a k
  let candidates := ((L.apps.get key).getD []).map (materialize L.depth)
  let some (.offset i ..) := candidates.find? (fun z => match z with
    | .offset i j t n => i != 0 && a == j && w == t && k == n
    | _ => false) | none
  if m : Fact.offset i a w k ∈ L then
    return ⟨i,by
      intro D ξ tid ok
      obtain ⟨x,y,hx,hy,e,d⟩ := ok _ h
      obtain ⟨u,v,hu,hv,f,g⟩ := ok _ m
      cases hx.symm.trans hu
      have eq := UInt64.toNat_inj.mp (e.trans f.symm)
      exact ⟨hy.trans ((congrArg RawVal.word eq).trans hv.symm),d.symm.trans g⟩⟩
  else none

end Translation

/-- Each deduction supplies its own proof. Retain the original equation
alongside its commuted form, bit information, literal and strength reduction. -/
def normalize (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) :
    {out : Store // ∀ {D ξ tid}, Valid ξ tid D L → Valid ξ tid D out} :=
  let k := extend L (swapApp L w op js)
  let m := extend k (match op,js with
    | .alu o,[a,b] => Bits.aluBits k w o a b
    | .unop u,[a] => Bits.unaryBits k u a
    | .select width,[c,a,b] => Bits.selectBits k width c a b
    | _,_ => none)
  let n := extend m (Bits.complete m <|> foldRules m w op js)
  let r := extend n (Arithmetic.derive n w op js)
  let tr := match op,js with
    | .alu o,[a,b] => Translation.derive r w o a b <|> Translation.derive r w o b a
    | _,_ => none
  ⟨extend r tr,fun ok => ((((ok.extend _).extend _).extend _).extend _).extend _⟩

def choose (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) : Option (Choice L 0) :=
  reuse L w op js <|> Arithmetic.matchDerived L <|> equalConst L <|>
  match op,js with
  | .divNz false sign,[a,b] => Arithmetic.unitQuot L a b sign
  | .alu o,[a,b] => Translation.matchOffset L w <|> keepRight L w o a b <|> keepRight L w o b a <|>
    keepMask L w o a b <|> keepMask L w o b a
  | .select k,[c,a,b] => selectId L w k c a b
  | _,[i] => passthrough L w op i
  | _,_ => none

def evidence (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) :=
  let apps := L.raise.add (.app 0 w op (js.map Nat.succ))
  let info := if js.all (fun i => decide (Fact.clean i ∈ L)) then apps.add (.clean 0) else apps
  (normalize info w op (js.map Nat.succ)).val

theorem evidenceOK {w : IntWidth} (ok : Valid ξ tid D L)
    (run : eval w op (js.map D.val) = some v₀) :
    Valid ξ tid (D.push v₀ (joins (js.map D.dep))) (evidence L w op js) := by
  unfold evidence
  dsimp only
  apply (normalize _ w op (js.map Nat.succ)).property
  have base := (ok.raise v₀ (joins (js.map D.dep))).add
    (z := .app 0 w op (js.map Nat.succ)) (by
      rw [Fact.ok,List.map_map,List.map_map]; exact ⟨run,rfl⟩)
  split
  · rename_i h
    apply base.add
    change joins (js.map D.dep) = .empty
    clear base run
    induction js with
    | nil => rfl
    | cons i js ih =>
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [List.map_cons,joins,ih b,View.join_empty]
      exact ok _ (of_decide_eq_true a)
  exact base

def represent (L : Store) (w : IntWidth) (op : PureOp) (js : List Nat) :=
  ((choose L w op (js.map Nat.succ)).map Subtype.val).getD 0

def Point.use (x : Point) (d j : Nat) := x.raise.withFile (put x.raise.file d j)

theorem realize (a : Real ww D x t fs) (hit : rs.mapM (fun d => x.file.lookup d) = some js)
    {w : IntWidth} (ok : Valid ξ tid D L) (run : eval w op (js.map D.val) = some v₀) (d) :
    Real ww (D.push v₀ (joins (js.map D.dep)))
      (x.use d (represent (evidence L w op js) w op js)) (t.derived d v₀ rs) fs := by
  let B := D.push v₀ (joins (js.map D.dep))
  let j := represent (evidence L w op js) w op js
  have eq : B.val 0 = B.val j ∧ B.dep 0 = B.dep j := by
    unfold j represent
    cases choose (evidence L w op js) w op (js.map Nat.succ) with
    | none => exact ⟨rfl,rfl⟩
    | some z => exact z.property (evidenceOK ok run)
  have b := a.raise v₀ (joins (js.map D.dep))
  have reg : Holds B.val (put x.raise.file d j) (t.regs.insert d v₀) := by
    have r : v₀ = B.val j := eq.1
    rw [r]
    exact b.regs.putVal d j
  exact ⟨b.id,reg,b.deps.putVal d j (t.deps.joinDeps_bound rs)
    ((depRead (x := x) a hit).trans eq.2),b.cv,b.av,b.rv,b.sv,b.jumps,b.loop,b.hw,b.frames,b.flat,b.used⟩

def advance (ww : WordWidth) (ft : FuncTypes) (x y : Point) (op : PureOp) (rs js : List Nat) (d : Nat)
    (L : Store) : Point × Point :=
  let w := argWidth ww ft op rs
  let known := L.includeAll (bounds ft x op rs)
  let facts := evidence known w (stripFeat op) js
  let i := represent facts w (stripFeat op) js
  let retained := if i == 0 then facts else known.raise
  ({x.use d i with facts := retained},{y.raise with facts := retained})

theorem pureRun (wf : ConcStateWf p ts s) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (ty : ts.get t.funcId = some ft)
    (pc : t.expr = .step (.pure op rs d) e) :
    ∃ v, Conc.evalPure p.wordWidth ft s.heap.raw t rs op = some v := by
  obtain ⟨_,_,step,_⟩ := step_pure_sound (mmio := zeroMmio) (ext := noExtern) (limit := 0)
    wf ad get pc
  rw [enabled ad get ty,Conc.transition,pc] at step
  dsimp only at step
  cases run : Conc.evalPure p.wordWidth ft s.heap.raw t rs op with
  | none => rw [run] at step; cases step
  | some v => exact ⟨_,rfl⟩

theorem advanceOK (a : Real p.wordWidth D x t fs) (b : Real p.wordWidth D y u gs) (ok : Valid ξ tid D L)
    (wf : ConcStateWf p ts s) (ad : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (ty : ts.get t.funcId = some ft)
    (pc : t.expr = .step (.pure op rs d) e) (ind : independent op = true)
    (hit : rs.mapM (fun d => x.file.lookup d) = some js)
    (run : Conc.evalPure p.wordWidth ft s.heap.raw t rs op = some v₀) :
    let out := advance p.wordWidth ft x y op rs js d L
    let B := D.push v₀ (joins (js.map D.dep))
    Real p.wordWidth B out.1 (t.derived d v₀ rs) fs ∧ Real p.wordWidth B out.2 u gs ∧ Valid ξ tid B out.1.facts ∧
      Valid ξ tid B out.2.facts := by
  have inv := ok.includeAll (readBounds (x := x) a wf ad get ty pc)
  have eq := evalRead (x := x) a ind hit run
  have retained : Valid ξ tid (D.push v₀ (joins (js.map D.dep)))
      (advance p.wordWidth ft x y op rs js d L).1.facts := by
    unfold advance
    dsimp only
    split
    · exact evidenceOK inv eq
    exact inv.raise _ _
  exact ⟨realize (x := x) a hit inv eq d,b.raise _ _,retained,retained⟩

theorem pureLeft (lt : g.left.get x.scope.id = some ft)
    (ind : independent op = true) (hit : rs.mapM (fun d => x.file.lookup d) = some js)
    (tail : Corr g (unlock Γ) ((advance g.src.wordWidth ft x y op rs js d x.facts).1,e)
      ((advance g.src.wordWidth ft x y op rs js d x.facts).2,f)) :
    Corr g Γ (x,.step (.pure op rs d) e) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have ad : AdmissibleChoice g.src s c := (stepChoice ht.pc (pick.rel.status.trans pick.ad.1) pick.src pick.tid pick.left).mpr trivial
  have ty : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  obtain ⟨_,hist⟩ := pick.hist
  obtain ⟨v,run⟩ := pureRun hist.wf ad pick.src ty ht.pc
  obtain ⟨a,b,h,_⟩ := advanceOK (x := x) (y := y) ht.toReal hu.toReal valid
    hist.wf ad pick.src ty ht.pc ind hit run
  apply pick.skip (by omega) ty ad (v := {t.derived d v rs with expr := e}) (act := .pure) _ ⟨rfl,rfl,rfl⟩
  · intro η arr
    exact (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair ⟨a.pc e,rfl⟩ ⟨b,hu.pc⟩ (suf.change arr.2.2.1) h
      (pick.tid.trans pick.tid'.symm) (pick.left.1.trans pick.right.1.symm)
      (pick.left.2.trans pick.right.2.symm)
  rw [Conc.transition,ht.pc]
  dsimp only [plain]
  rw [run]; rfl

theorem pureRight (rt : g.right.get y.scope.id = some ft)
    (ind : independent op = true) (hit : rs.mapM (fun d => y.file.lookup d) = some js)
    (tail : Corr g Γ ((advance g.src.wordWidth ft y x op rs js d x.facts).2,e)
      ((advance g.src.wordWidth ft y x op rs js d x.facts).1,f)) :
    Corr g Γ (x,e) (y,.step (.pure op rs d) f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n L B ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have ty : g.right.get u.funcId = some ft := by rw [hu.id]; exact rt
  obtain ⟨v,run⟩ := pureRun pick.target pick.ad pick.dst ty hu.pc
  have left := ht.toReal
  have right := hu.toReal
  rw [g.width] at left right
  obtain ⟨b,a,_,h⟩ := advanceOK (x := y) (y := x) right left valid
    pick.target pick.ad pick.dst ty hu.pc ind hit run
  rw [← g.width] at a b h
  have post := show Satisfies g o n ((advance g.src.wordWidth ft y x op rs js d x.facts).2,e)
      ((advance g.src.wordWidth ft y x op rs js d x.facts).1,f) 0 (B+1) from by
    cases n with
    | zero => exact zeroSat
    | succ n =>
      exact tail o n 0 (B+1) (by omega) (by omega) entries.down
        (hyp.down.mono (by omega) (by omega) (by omega))
  have pair := post.pair ⟨a,ht.pc⟩ ⟨b.pc f,rfl⟩ suf.down h
    (pick.tid.trans pick.tid'.symm) (pick.left.1.trans pick.right.1.symm)
    (pick.left.2.trans pick.right.2.symm)
  refine .inr ⟨s,install z c.tid {u.derived d v rs with expr := f},⟨c.tid,.pure⟩,
    ⟨0,Nat.zero_le _,.nil,fun _ => ⟨by omega,rfl,_,_,pick.src,rfl,pair⟩⟩,pick.safe,
    ?_,(fun bad => nomatch bad),pick.rel.status,pick.rel.heap,?_⟩
  · change stepConc g.dst g.right o.mm o.ext o.limit z c = _
    rw [enabled pick.ad pick.dst ty,Conc.transition,hu.pc]
    dsimp only [plain]
    rw [run]; rfl
  intro _
  obtain ⟨env,hist⟩ := pick.hist
  refine ⟨ξ.ghost,env,hist,?_⟩
  rw [show (⟨s,ξ.ghost⟩ : Snap) = ξ by rw [← pick.current]]
  exact pick.rel.pcRight pick.src (pair.weaken (fun h => Grade.relax h (Nat.zero_le _) (Nat.zero_le _)))

open MemOptConc.Replay (Question Query answer branchAd)
variable {r : Nat}

def leftMove (x : Point) (ds js : List Nat) := x.withFile (assign x.file ds js)
def denied (x : Point) (q : Question) :=
  match q with
  | .cmp 0 i _ => x.add (.literal i (.word 0))
  | _ => x

theorem denyOK {q : Question} (ok : Valid ξ tid D x.facts) (eq : q.eval ξ D = some false) :
    Valid ξ tid D (denied x q).facts := by
  unfold denied
  split
  · rename_i i j
    obtain ⟨a,b,l,_,cmp⟩ := (Question.holds (tid := tid)).mpr eq
    have z : a.toNat = 0 := by
      change (!(a.toNat == 0)) = false at cmp
      cases h : a.toNat == 0
      · rw [h] at cmp; cases cmp
      exact Nat.beq_eq.mp h
    apply ok.add
    change D.val i = .word 0
    rw [l,show a = UInt64.ofNat a.toNat from UInt64.ofNat_toNat.symm,z]
    rfl
  exact ok

def Asks (p : Prog) (ft : FuncTypes) (x : Point) (k : NarrowCond) (q : Question) (yes : Point) :=
  yes.facts = x.facts ∧ ∀ {D t fs} {ξ : Snap} {s : ConcState} {c}, Real p.wordWidth D x t fs → ξ.state.caps = s.caps →
    ∃ v, Same t v ∧ Real p.wordWidth D yes v fs ∧ Conc.narrow p ft c s t k = (q.eval ξ D).map (answer s t v)

theorem moveOne (a : Real ww D x t fs) (hit : x.file.lookup r = some i) (d : Nat) :
    ∃ v, Same t v ∧ Real ww D (leftMove x [d] [i]) v fs ∧ t.moves [d] [r] = some v := by
  obtain ⟨v,mv,same,rv,_⟩ := a.move (ds := [d]) (rs := [r]) (js := [i])
    (by change (x.file.lookup r >>= fun a => some [a]) = some [i]; rw [hit]; rfl) rfl
  exact ⟨_,same,rv,mv⟩

theorem askNz {d w} (ty : ft.valTy r = some (.bits (.int w))) (hit : x.file.lookup r = some i) :
    Asks p ft x (.brNz r d) (.cmp 0 i i) (leftMove x [d] [i]) := by
  refine ⟨rfl,?_⟩
  intro D t fs ξ s c a _
  obtain ⟨v,same,rv,mv⟩ := moveOne (x := x) a hit d
  refine ⟨_,same,rv,?_⟩
  rw [Conc.narrow,ThreadState.nat,ThreadState.word,a.regs.get hit,Question.eval,Query]
  cases D.val i <;> try rfl
  rw [ty,mv]
  rfl

theorem askBound {d r₂} (hit : x.file.lookup r = some i) (arg : x.file.lookup r₂ = some j)
    (strict : Bool) :
    Asks p ft x (if strict then .brLt r r₂ d else .brLe r r₂ d)
      (.cmp (if strict then 1 else 2) i j) (leftMove x [d] [i]) := by
  refine ⟨rfl,?_⟩
  intro D t fs ξ s c a _
  obtain ⟨v,same,rv,mv⟩ := moveOne (x := x) a hit d
  refine ⟨_,same,rv,?_⟩
  cases strict
  · rw [ite_eq_right (by decide : ¬ false = true),Conc.narrow]
    rw [ThreadState.nat,ThreadState.word,a.regs.get hit,
      ThreadState.nat,ThreadState.word,a.regs.get arg,mv,Question.eval,Query]
    cases D.val i <;> try rfl
    cases D.val j <;> rfl
  · rw [ite_eq_left (rfl : true = true),Conc.narrow]
    rw [ThreadState.nat,ThreadState.word,a.regs.get hit,
      ThreadState.nat,ThreadState.word,a.regs.get arg,mv,Question.eval,Query] <;>
    cases D.val i <;> try rfl
    cases D.val j <;> rfl

theorem jumpBranch {mm : MmioOracle} {ext : ExternOracle} {lim : Nat} {k es v act} (pc : t.expr = .branch k es)
    (narr : Conc.narrow p ft c s t k = some (i,s,v,act)) (get : listGet es i = some e) :
    Conc.transition p ft mm ext lim s t c = some (s,{v with expr := e},act) := by
  rw [Conc.transition,pc]
  dsimp only
  rw [narr,Simulation.someBind]; dsimp only; rw [get]; rfl

theorem askCorr {k k' a b e' f' q}
    (lt : g.left.get x.scope.id = some ft) (rt : g.right.get y.scope.id = some ft')
    (left : Asks g.src ft x k q a) (right : Asks g.dst ft' y k' q b)
    (yes : Corr g (unlock Γ) (a,e) (b,f))
    (no : Corr g (unlock Γ) (denied x q,e') (y,f')) :
    Corr g Γ (x,.branch k [e,e']) (y,.branch k' [f,f']) := by
  obtain ⟨kYes,yes⟩ := yes
  obtain ⟨kNo,no⟩ := no
  refine ⟨kYes+kNo,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have h := along pick ht hu suf valid
  obtain ⟨v,hv,va,sv⟩ := left.2 (ξ := ξ) (c := c) (s := s) ht.toReal (by rw [pick.current])
  obtain ⟨w,hw,wb,zw⟩ := right.2 (ξ := ξ) (c := c) (s := z) (D := D) (t := u) (fs := gs) (by rw [← g.width]; exact hu.toReal)
    (by rw [pick.current,pick.rel.caps])
  rw [← g.width] at wb
  apply pick.sync (ft := ft) (ft' := ft') (by rw [ht.id]; exact lt) (by rw [hu.id]; exact rt)
    (branchAd ht.pc pick)
  intro v' w' act tr
  cases eq : q.eval ξ D with
  | none =>
    rw [Conc.transition,ht.pc] at tr
    dsimp only [plain] at tr
    rw [sv,eq] at tr; contradiction
  | some bit =>
    rw [eq] at sv zw
    cases bit
    · have l := jumpBranch (mm := o.mm) (ext := o.ext) (lim := (o.bound g.src.wordWidth)) (i := 1)
        (act := .branch 1) (e := e') (v := t) ht.pc sv rfl
      cases l.symm.trans tr
      refine ⟨_,_,_,jumpBranch (i := 1) (act := .branch 1) (e := f') (v := u) hu.pc zw rfl,
        pick.rel,?_,(fun bad => nomatch bad),rfl⟩
      intro η arr
      have raw : (denied x q).toPoint = x.toPoint := by unfold denied; split <;> rfl
      have learned := denyOK (x := x) (q := q) valid eq
      refine (later no entries hyp (by omega) capL).pair ⟨?_,rfl⟩ ⟨hu.toReal.pc _,rfl⟩
        (suf.down.change arr.2.2.1) learned h.tid h.done h.joined
      change StructOpt.Real g.src.wordWidth D (denied x q).toPoint _ _
      rw [raw]; exact ht.toReal.pc _
    have l := jumpBranch (mm := o.mm) (ext := o.ext) (lim := (o.bound g.src.wordWidth)) (i := 0)
      (act := .branch 0) (e := e) (v := v) ht.pc sv rfl
    cases l.symm.trans tr
    refine ⟨_,_,_,jumpBranch (i := 0) (act := .branch 0) (e := f) (v := w) hu.pc zw rfl,
      pick.rel,?_,(fun bad => nomatch bad),rfl⟩
    intro η arr
    have ok : Valid η v.tid D a.facts := by rw [left.1]; exact valid
    exact (later yes entries hyp (by omega) capL).pair ⟨va.pc _,rfl⟩ ⟨wb.pc _,rfl⟩
      (suf.down.change arr.2.2.1) ok (hv.1.trans (h.tid.trans hw.1.symm))
      (hv.2.1.trans (h.done.trans hw.2.1.symm)) (hv.2.2.trans (h.joined.trans hw.2.2.symm))



structure Asked (p : Prog) (ft : FuncTypes) (x : Point) (k : NarrowCond) where
  q : Question
  yes : Point
  proof : Asks p ft x k q yes

def ask (p : Prog) (ft : FuncTypes) (x : Point) :
    (k : NarrowCond) → Option (Asked p ft x k)
  | .brNz r _ =>
    match ty : ft.valTy r, src : x.file.lookup r with
    | some (.bits (.int _)), some _ => some ⟨_,_,askNz ty src⟩
    | _,_ => none
  | .brLt r r₂ d =>
    match a : x.file.lookup r, b : x.file.lookup r₂ with
    | some _,some _ => some ⟨_,_,askBound (d := d) a b true⟩
    | _,_ => none
  | .brLe r r₂ d =>
    match a : x.file.lookup r, b : x.file.lookup r₂ with
    | some _,some _ => some ⟨_,_,askBound (d := d) a b false⟩
    | _,_ => none
  | _ => none

structure Pruned (ft : FuncTypes) (x : Point) (k : NarrowCond) where
  arm : Nat
  next : Point
  same : next.facts = x.facts
  proof : ∀ {D t fs ξ s c p}, Real p.wordWidth D x t fs → Valid ξ t.tid D x.facts →
    ∃ v, Same t v ∧ Real p.wordWidth D next v fs ∧ Conc.narrow p ft c s t k = some (arm,s,v,.branch arm)

-- A nonempty length binds a zero-slot proof. Forget its register on the
-- source side, including any dependency left from a previous iteration.
theorem forgetSlot (a : Real ww D x t fs) (d : Nat) :
    Real ww D (x.withFile (x.file.erase d)) (t.set d .zeroSlot) fs := by
  refine ⟨a.id,?_,?_,a.cv,a.av,a.rv,a.sv,a.jumps,a.loop,a.hw,a.frames,a.flat,a.used⟩
  · intro i j h
    obtain ⟨hit,ne⟩ := File.erased h
    exact (SortedMap.find?_insert_ne _ _ ne).trans (a.regs.get hit)
  intro i j h
  obtain ⟨hit,ne⟩ := File.erased h
  dsimp only [ThreadState.set,RegDep.get,RegDep.erase]
  rw [SortedMap.find?_erase_ne _ ne]
  exact a.deps _ _ hit

def nzEvidence (L : Store) (i : Nat) :
    Option {nz : Bool // Entails L fun D => ∃ v : UInt64, D.val i = .word v ∧ (v.toNat != 0) = nz} := do
  if let some ⟨.word v,mem⟩ := constant L i then
    return ⟨v.toNat != 0,fun ok => ⟨v,ok _ mem,rfl⟩⟩
  let ⟨k,proof⟩ ← Bits.known L i .u64
  if ne : k.ones ≠ 0 then
    return ⟨true,by
      intro D ξ tid ok
      obtain ⟨v,e,_,one⟩ := proof ok
      refine ⟨v,e,?_⟩
      cases z : v.toNat
      case succ => rfl
      have empty : 0 &&& k.ones = 0 := by
        apply Bits.ext; intro j; rw [Bits.band,Bits.zero,Bool.false_and]
      rw [z,empty] at one
      exact False.elim (ne one.symm)⟩
  else none

def prune (ft : FuncTypes) (x : Point) : (k : NarrowCond) → Option (Pruned ft x k)
  | .brSwitch r n => do
    let some i := x.file.lookup r | none
    let ⟨.word v,mem⟩ ← constant x.facts i | none
    if h : x.file.lookup r = some i then
      return ⟨min v.toNat n,x,rfl,by
        intro D t fs ξ s c p a ok
        refine ⟨t,⟨rfl,rfl,rfl⟩,a,?_⟩
        rw [Conc.narrow,ThreadState.nat,ThreadState.word,a.regs.get h,
          show D.val i = .word v from ok _ mem]
        rfl⟩
    else none
  | .brNz r d => do
    let some i := x.file.lookup r | none
    let ⟨nz,mem⟩ ← nzEvidence x.facts i
    if h : x.file.lookup r = some i then
      match ty : ft.valTy r with
      | some (.bits (.int _)) =>
        return ⟨if nz then 0 else 1,if nz then leftMove x [d] [i] else x,
          by split <;> rfl,by
          intro D t fs ξ s c p a ok
          obtain ⟨u,same,rv,mv⟩ := moveOne (x := x) a h d
          refine ⟨if nz then u else t,?_,?_,?_⟩
          · split
            · exact same
            exact ⟨rfl,rfl,rfl⟩
          · split
            · exact rv
            exact a
          obtain ⟨v,ev,hv⟩ := mem ok
          rw [Conc.narrow,ThreadState.nat,ThreadState.word,a.regs.get h,
            ev,ty,mv]
          dsimp only [Option.map,Pure.pure,Simulation.someBind]
          rw [← hv]
          split <;> rfl⟩
      | some (.len ..) =>
        return ⟨if nz then 0 else 1,if nz then x.withFile (x.file.erase d) else x,
          by split <;> rfl,by
          intro D t fs ξ s c p a ok
          refine ⟨if nz then t.set d .zeroSlot else t,?_,?_,?_⟩
          · split <;> exact ⟨rfl,rfl,rfl⟩
          · split
            · exact forgetSlot (x := x) a d
            exact a
          obtain ⟨v,ev,hv⟩ := mem ok
          rw [Conc.narrow,ThreadState.nat,ThreadState.word,a.regs.get h,
            ev,ty]
          dsimp only [Option.map,Pure.pure,Simulation.someBind]
          rw [← hv]
          split <;> rfl⟩
      | _ => none
    else none
  | _ => none

theorem pruneCorr {k es} (lt : g.left.get x.scope.id = some ft)
    (pr : Pruned ft x k) (hit : listGet es pr.arm = some e) (tail : Corr g (unlock Γ) (pr.next,e) (y,f)) :
    Corr g Γ (x,.branch k es) (y,f) := by
  obtain ⟨cost,tail⟩ := tail
  refine ⟨cost+1,?_⟩
  apply build
  intro o n debtL debtR ξ D t u fs gs s z c capL capR entries hyp ht hu suf valid pick
  have ty : g.left.get t.funcId = some ft := by rw [ht.id]; exact lt
  obtain ⟨v,same,rv,chosen⟩ := pr.proof (s := s) (c := c) (p := g.src) ht.toReal valid
  apply pick.skip (by omega) ty (branchAd ht.pc pick) (v := {v with expr := e}) (act := .branch pr.arm)
    (jumpBranch ht.pc chosen hit) same
  intro η arr
  have ok : Valid η v.tid D pr.next.facts := by rw [pr.same]; exact valid.forget arr.2.2.1 _
  exact (tail o n (debtL+1) 0 (by omega) (by omega) entries hyp.left).pair ⟨rv.pc _,rfl⟩ hu (suf.change arr.2.2.1) ok
    (same.1.trans (pick.tid.trans pick.tid'.symm))
    (same.2.1.trans (pick.left.1.trans pick.right.1.symm))
    (same.2.2.trans (pick.left.2.trans pick.right.2.symm))

def narrowCheckLog (go : TraceGo g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Option (Logged (Corr g Γ (x,e) (y,f)))
  | .branch k [a,b], .branch l [c,d] =>
    match ask g.src ft x k,ask g.dst ft' y l with
    | some u,some v =>
      if eq : u.q = v.q then
        some <| (((go (u.yes,a) (v.yes,c)).via (.arm 0)).both
          ((go (denied x u.q,b) (y,d)).via (.arm 1))).implies fun h =>
          askCorr lt rt u.proof (eq.symm ▸ v.proof) h.1 h.2
      else none
    | _,_ => none
  | _,_ => none

@[inline] def narrowCheck (go : Go g (unlock Γ)) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') :
    (e f : Expr) → Option (Check (Corr g Γ (x,e) (y,f))) :=
  fun e f => (narrowCheckLog (plainGo go) lt rt e f).map Logged.toCheck

/-- Drain a run of independent pure steps on the left in O(1) stack. -/
def drainPureLeft (ww : WordWidth) (ft : FuncTypes) : Nat → Point → Point → Expr → Option (Point × Point × Expr)
  | 0, x, y, e => some (x,y,e)
  | fuel+1, x, y, e =>
    match e with
    | .step (.pure op rs d) next =>
      if independent op then
        match rs.mapM (fun r => x.file.lookup r) with
        | some js =>
          let out := advance ww ft x y op rs js d x.facts
          drainPureLeft ww ft fuel out.1 out.2 next
        | none => none
      else some (x,y,.step (.pure op rs d) next)
    | other => some (x,y,other)

theorem drainPureLeft_sound {g : World} {Γ : List Goal} {ft : FuncTypes}
    {fuel : Nat} {x y x' y' : Point} {e e' f : Expr}
    (lt : g.left.get x.scope.id = some ft)
    (hd : drainPureLeft g.src.wordWidth ft fuel x y e = some (x',y',e'))
    (tail : Corr g Γ (x',e') (y',f)) :
    Corr g Γ (x,e) (y,f) := by
  induction fuel generalizing x y e with
  | zero => cases hd; exact tail
  | succ fuel ih =>
    cases e with
    | step op next =>
      cases op with
      | pure op rs d =>
        dsimp only [drainPureLeft] at hd
        cases ind : independent op with
        | false => rw [ind] at hd; cases hd; exact tail
        | true =>
          rw [ind] at hd
          cases hit : rs.mapM (fun r => x.file.lookup r) with
          | none => rw [hit] at hd; cases hd
          | some js =>
            rw [hit] at hd
            exact pureLeft lt ind hit (Corr.unlock (ih lt hd))
      | _ => dsimp only [drainPureLeft] at hd; cases hd; exact tail
    | _ => dsimp only [drainPureLeft] at hd; cases hd; exact tail

/-- Drain a run of independent pure steps on the right in O(1) stack. -/
def drainPureRight (ww : WordWidth) (ft : FuncTypes) : Nat → Point → Point → Expr → Option (Point × Point × Expr)
  | 0, x, y, f => some (x,y,f)
  | fuel+1, x, y, f =>
    match f with
    | .step (.pure op rs d) next =>
      if independent op then
        match rs.mapM (fun r => y.file.lookup r) with
        | some js =>
          let out := advance ww ft y x op rs js d x.facts
          drainPureRight ww ft fuel out.2 out.1 next
        | none => none
      else some (x,y,.step (.pure op rs d) next)
    | other => some (x,y,other)

theorem drainPureRight_sound {g : World} {Γ : List Goal} {ft : FuncTypes}
    {fuel : Nat} {x y x' y' : Point} {e f f' : Expr}
    (rt : g.right.get y.scope.id = some ft)
    (hd : drainPureRight g.src.wordWidth ft fuel x y f = some (x',y',f'))
    (tail : Corr g Γ (x',e) (y',f')) :
    Corr g Γ (x,e) (y,f) := by
  induction fuel generalizing x y f with
  | zero => cases hd; exact tail
  | succ fuel ih =>
    cases f with
    | step op next =>
      cases op with
      | pure op rs d =>
        dsimp only [drainPureRight] at hd
        cases ind : independent op with
        | false => rw [ind] at hd; cases hd; exact tail
        | true =>
          rw [ind] at hd
          cases hit : rs.mapM (fun r => y.file.lookup r) with
          | none => rw [hit] at hd; cases hd
          | some js =>
            rw [hit] at hd
            exact pureRight rt ind hit (ih rt hd)
      | _ => dsimp only [drainPureRight] at hd; cases hd; exact tail
    | _ => dsimp only [drainPureRight] at hd; cases hd; exact tail

-- Count the initial step and the exact prefix consumed by drainPure*.
def drainCount (count : Nat) : Nat → Expr → Nat
  | n+1, .step (.pure op ..) e => if independent op then drainCount (count+1) n e else count
  | _,_ => count

-- Right drains keep the source guard. Left drains, selected arms and
-- synchronized steps may use the continuation after source progress.
def algebraLog (ci : Clean g.src) (go : TraceGo g Γ) (after : TraceGo g (unlock Γ))
    (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) : Logged (Corr g Γ (x,e) (y,f)) :=
  let right (e : Expr) : Logged (Corr g Γ (x,e) (y,f)) :=
    match f with
    | .step (.pure op rs d) next =>
      if ind : independent op then
        match hit : rs.mapM (fun d => y.file.lookup d) with
        | some js =>
          let out := advance g.src.wordWidth ft' y x op rs js d x.facts
          match dr : drainPureRight g.src.wordWidth ft' 65536 out.2 out.1 next with
          | some (x₁,y₁,f₁) =>
            ((go (x₁,e) (y₁,f₁)).via (.drainRight (drainCount 1 65536 next))).implies fun h =>
              pureRight rt ind hit (drainPureRight_sound rt dr h)
          | none => .reject
        | none => .reject
      else syncCheckLog g ci Γ x y after lt rt e (.step (.pure op rs d) next)
    | other =>
      match narrowCheckLog after lt rt e other with
      | some trial => trial
      | none => syncCheckLog g ci Γ x y after lt rt e other
  match e with
  | .step (.pure op rs d) next =>
    if ind : independent op then
      match hit : rs.mapM (fun d => x.file.lookup d) with
      | some js =>
        let out := advance g.src.wordWidth ft x y op rs js d x.facts
        match dl : drainPureLeft g.src.wordWidth ft 65536 out.1 out.2 next with
        | some (x₁,y₁,e₁) =>
          ((after (x₁,e₁) (y₁,f)).via (.drainLeft (drainCount 1 65536 next))).implies fun h =>
            pureLeft lt ind hit (drainPureLeft_sound lt dl h)
        | none => .reject
      | none => .reject
    else syncCheckLog g ci Γ x y after lt rt (.step (.pure op rs d) next) f
  | .branch k es =>
    match prune ft x k with
    | some pr =>
      match h : listGet es pr.arm with
      | some b =>
        let folded := ((after (pr.next,b) (y,f)).via (.left pr.arm)).implies (pruneCorr lt pr h)
        if folded.ok then folded else right (.branch k es)
      | none => .reject
    | none => right (.branch k es)
  | other => right other

@[inline] def algebra (ci : Clean g.src) (go : Go g Γ) (lt : g.left.get x.scope.id = some ft)
    (rt : g.right.get y.scope.id = some ft') (e f : Expr) : Check (Corr g Γ (x,e) (y,f)) :=
  (algebraLog ci (plainGo go) (fun a b => (plainGo go a b).implies Corr.unlock) lt rt e f).toCheck

def entailsFact (L : Store) (z : Fact) : Bool :=
  if z ∈ L then true else
  match z with
  | .bits i k =>
    match Bits.known L i .u64 with
    | some ⟨v,_⟩ => decide (k.zeros &&& v.zeros = k.zeros) && decide (k.ones &&& v.ones = k.ones)
    | none => false
  | _ => false

theorem entailsOK {z : Fact} (ok : Valid ξ tid D L) (test : entailsFact L z = true) :
    z.ok ξ tid D := by
  unfold entailsFact at test
  split at test
  · exact ok _ (by assumption)
  cases z with
  | bits i k =>
    dsimp only at test
    cases h : Bits.known L i .u64 with
    | none => rw [h] at test; cases test
    | some v =>
      rw [h] at test
      dsimp only at test
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      have hz := of_decide_eq_true a
      have ho := of_decide_eq_true b
      obtain ⟨x,e,r⟩ := v.property ok
      rw [Fact.ok,e]
      apply Bits.model
      intro j
      have included {s t : Nat} (eq : s &&& t = s) (h : Bits.bit s j = true) : Bits.bit t j = true := by
        have bit := congrArg (fun y => Bits.bit y j) eq
        rw [Bits.band,h,Bool.true_and] at bit
        exact bit
      have m := Bits.info (k := v.val) (x := x) ⟨x,rfl,r⟩ j
      exact ⟨fun h => m.1 (included hz h),fun h => m.2 (included ho h)⟩
  | _ => cases test

def closed (g : World) (Γ : List Goal) (a b : CodeAt) : Check (Corr g Γ a b) :=
  let hit := fun pair : Goal =>
    !(pair.guarded || pair.targetPending) && (StructOpt.samePC pair.left.2 a.2 && StructOpt.samePC pair.right.2 b.2) &&
    let σ := mappings pair.left.1.file a.1.file pair.right.1.file b.1.file
    subsumes σ (plain pair.left) (plain a) && subsumes σ (plain pair.right) (plain b) &&
      pair.left.1.facts.all fun z => entailsFact a.1.facts (z.map σ.apply)
  match found : Γ.find? hit with
  | none => reject
  | some pair => accept (by
    refine ⟨0,?_⟩
    intro o n L B _ _ _ hyp m le ξ D t u fs gs ht hu suf valid
    have mem := List.mem_of_find?_eq_some found
    have ok : hit pair = true := List.find?_some found
    obtain ⟨act,both⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lr,okF⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp lr
    have ready := (Bool.and_eq_true_iff.mp act).1
    have delayed : pair.targetPending = false := by
      cases eq : pair.targetPending <;> first | rfl | rw [eq,Bool.or_true] at ready; cases ready
    have paid : pair.guarded = false := by
      cases eq : pair.guarded <;> first | rfl | rw [eq,Bool.true_or] at ready; cases ready
    have q := hyp pair mem
    rw [delayed,paid] at q
    refine q le (coverSound l ht) (coverSound r hu) suf ?_
    intro z m
    have h := entailsOK valid (Store.allOK okF z m)
    cases z <;> try exact h
    case app =>
      rw [Fact.map,Fact.ok,List.map_map,List.map_map] at h
      exact h)

@[inline] def plainRecur (go : Recur g) : TraceRecur g :=
  fun p Γ => plainGo (go p Γ)

-- Only control transfers can land on a previously certified header.
def followLog (g : World) (go : TraceRecur g) (edge : Expr) (preferRight : Bool)
    (Γ : List Goal) (a b : CodeAt) : Logged (Corr g Γ a b) :=
  match edge with
  | .jmp .. | .loop .. | .contLoop .. | .ret .. =>
    let hit := Logged.plain (closed g Γ a b)
    if hit.ok || !preferRight then hit else go preferRight Γ a b
  | _ => go preferRight Γ a b

@[inline] def follow (g : World) (go : Recur g) (edge : Expr) (preferRight : Bool)
    (Γ : List Goal) (a b : CodeAt) : Check (Corr g Γ a b) :=
  (followLog g (plainRecur go) edge preferRight Γ a b).toCheck

def walkLog (g : World) (ci : Clean g.src) (sync : Bool) (go : TraceRecur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Logged (Corr g Γ a b) :=
    let ready : Bool := !sync && !preferRight && match a.2,b.2 with
      -- Prune the peeled guard before quiet enters the target loop.
      -- This leaves both headers available to the same loop cut.
      | .branch .., .loop .. => true
      | .step (.pure op ..) _, _ | _, .step (.pure op ..) _ => independent op
      | _,_ => false
    if ready then
      match lt : g.left.get a.1.scope.id, rt : g.right.get b.1.scope.id with
      | some _,some _ => algebraLog ci (go false Γ) (go false (unlock Γ)) lt rt a.2 b.2
      | _,_ => .reject
    else
    let r := quiet false g.dst g.right b.1.toPoint b.2
    let l := quiet false g.src g.left a.1.toPoint a.2
    match (if preferRight && r.isSome then none else l),r with
    | some st,_ =>
      if h : st.need = 0 then
        ((followLog g go a.2 true (unlock Γ) (⟨st.out.1,a.1.clear.facts⟩,st.out.2) b).via .quietLeft).implies
          (skipLeft (b := st.out) (by rw [← h]; exact st.proof))
      else .reject
    | none,some st =>
      if h : st.need = 0 then
        ((followLog g go b.2 false (advanceTarget Γ) a (⟨st.out.1,.empty⟩,st.out.2)).via .quietRight).implies
          (skipRight (by rw [← h]; exact st.proof))
      else .reject
    | none,none =>
      match lt : g.left.get a.1.scope.id, rt : g.right.get b.1.scope.id with
      | some _,some _ =>
        if sync then syncCheckLog g ci Γ a.1 b.1 (go false (unlock Γ)) lt rt a.2 b.2
        else algebraLog ci (go false Γ) (go false (unlock Γ)) lt rt a.2 b.2
      | _,_ => .reject

@[inline] def walk (g : World) (ci : Clean g.src) (sync : Bool) (go : Recur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Check (Corr g Γ a b) :=
  (walkLog g ci sync (plainRecur go) preferRight Γ a b).toCheck

def header (x : Point) (ps : ValPorts) (body : Expr) : CodeAt :=
  (many ⟨x.toPoint.atLoop (some (ps.map Prod.fst,body)),x.clear.facts⟩ (ps.map Prod.fst),body)

def boundary (a b : CodeAt) : Option Goal :=
  match a.2, b.2 with
  | .jp i ps _ _ body _, .jp j qs _ _ body' _ =>
    if i == j && ps.length == qs.length then
      some ⟨(many a.1.clear (ps.map Prod.fst),body),(many b.1 (qs.map Prod.fst),body'),false,false⟩
    else none

  | .loop _ _ _ ps _ _ body, .loop _ _ _ qs _ _ body' =>
    if ps.length == qs.length then some ⟨header a.1 ps body,header b.1 qs body',true,true⟩ else none
  | _,_ => none

-- Reconstruct the proposal's entry environment from the replay symbols.
-- Candidate facts are hypotheses until closed checks *both* kinds of edge.
def entryBits (L : Store) (depth : Nat) :
    Verify.Table (Option (Nat × Nat)) → Verify.Table KnownBits
  | .nil => .nil
  | .node v l r =>
    let k := v.join.bind fun (i,d) => (Bits.known L (i + (depth-d)) .u64).map Subtype.val
    .node k (entryBits L depth l) (entryBits L depth r)

def seedHeader (g : World) (a : CodeAt) (h : Goal) : Option Goal := do
  let .loop rs _ _ ps _ _ body := a.2 | none
  let ft ← g.left.get a.1.scope.id
  let init := rs.map fun r =>
    ((a.1.file.lookup r).bind fun i => (Bits.known a.1.facts i .u64).map Subtype.val).getD {}
  guard (init.any informative)
  let known := entryBits a.1.facts a.1.file.shift a.1.file.map
  let ids := ps.map Prod.fst
  let ks := loopBits ft {known} ids body 6 init
  let facts := (ids.zip ks).filterMap fun (r,k) => do
    guard (informative k)
    return Fact.bits (← h.left.1.file.lookup r) k
  guard (!facts.isEmpty)
  let seeded := {h.left.1 with facts := h.left.1.facts.includeAll facts}
  return {h with left := (seeded,body)}

def checkAtLog (g : World) (ci : Clean g.src) (sync : Bool) (go : TraceRecur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Logged (Corr g Γ a b) :=
  let cycle : Logged (Corr g Γ a b) := match b.2 with
    | .contLoop .. => Logged.plain (closed g Γ a b)
    | _ => .reject
  if cycle.ok then cycle else
  let attempt (h : Goal) : Logged (Corr g Γ a b) :=
    let body : Logged (Corr g Γ h.left h.right) := if h.guarded then
        (go false (⟨h.left,h.right,true,true⟩::Γ) h.left h.right).implies loopCut
      else go false Γ h.left h.right
    if body.ok then
      ((body.via (.header 1)).both (walkLog g ci sync go preferRight (⟨h.left,h.right,false,false⟩::Γ) a b)).implies
        (fun pair => cut pair.1 pair.2)
    else .reject
  match boundary a b with
  | none => walkLog g ci sync go preferRight Γ a b
  | some h =>
    if sync then attempt h else
    match seedHeader g a h with
    | none => attempt h
    | some seeded =>
      let trial := attempt seeded
      if trial.ok then trial else attempt h

@[inline] def checkAt (g : World) (ci : Clean g.src) (sync : Bool) (go : Recur g) (preferRight : Bool) (Γ : List Goal) (a b : CodeAt) :
    Check (Corr g Γ a b) :=
  (checkAtLog g ci sync (plainRecur go) preferRight Γ a b).toCheck

@[noinline] def traceCheck (g : World) (ci : Clean g.src) (sync : Bool) : Nat → TraceRecur g
  | 0 => fun _ _ _ _ => .reject
  | fuel+1 => fun pref Γ a b =>
    (checkAtLog g ci sync (traceCheck g ci sync fuel) pref Γ a b).record

@[noinline] def checkMode (g : World) (ci : Clean g.src) (sync : Bool) : Nat → Recur g
  | 0 => fun _ _ _ _ => reject
  | fuel+1 => checkAt g ci sync (checkMode g ci sync fuel)

def check (g : World) := checkMode g (cleanIndex g.src) false

def checkPair (g : World) (ci : Clean g.src) (sync : Bool) (f d : Func) (fuel : Nat) :
    Check (Corr g [] (Start g.src f) (Start g.src d)) :=
  (checkMode g ci sync fuel false [] (startIn ci.val f) (startIn ci.val d)).implies
    (by rw [ci.property]; exact id)

open StructOpt (cost)
def checkFuel (f d : Func) : Nat := 16 + 4 * (cost f.body + cost d.body)

def candidate (p : Prog) (ci : Clean p) (phase : Verify.Table Func) (ts : ProgTypes) (env : Verify.Env) (f : Func) : Option Func := do
  let d ← phase.get f.id
  guard (decide (d.body ≠ f.body))
  let _ ← Verify.checkFunc env d
  let ft ← FuncTypes.build env d
  let us := (Verify.Table.nil : ProgTypes).put f.id ft
  let g : World := ⟨p,p,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  guard (checkPair g ci false f d (checkFuel f d)).ok
  return d

def editIn (p : Prog) (ci : Clean p) (phase : Verify.Table Func) (env : Option Verify.Env) (ts : Option ProgTypes)
    (f : Func) : Func :=
  let d := (do candidate p ci phase (← ts) (← env) f).getD f
  {f with body := d.body, numVals := d.numVals, numCaps := d.numCaps, numPacks := d.numPacks}

-- Pass the indexes across the map boundary explicitly so the compiled
-- loop constructs them once for the whole program.
@[noinline] def draftIn (p : Prog) (phase : Prog) (env : Option Verify.Env) (ts : Option ProgTypes) :=
  {p with funcs := p.funcs.map (editIn p (cleanIndex p) (StructOpt.funcIndex phase) env ts)}

open StructOpt (Edits edit batch interface inDraft edit_paramVals draftLookup Report inspect inspected)

-- Check the actual paired bodies. Replaying the optimizer here would repeat
-- the verifier preflight for every function in the program.
def validateIn (g : World) (phase : Edits) (eq : g.dst = batch g.src phase) :
    Report (AllEntries g) :=
  let ci := cleanIndex g.src
  let test := fun (f d : Func) =>
    checkPair g ci (StructOpt.samePC f.body d.body) f d (checkFuel f d)
  ⟨inspect (fun f d => (test f d).ok) (g.src.funcs.zip g.dst.funcs),by
    intro ok i f get
    have mem : (f,edit phase f) ∈ g.src.funcs.zip g.dst.funcs := by
      rw [eq]
      exact inDraft (edit phase) (List.mem_of_find?_eq_some get)
    refine ⟨edit phase f,?_,edit_paramVals ..,(test f (edit phase f)).sound
      (inspected ok f (edit phase f) mem)⟩
    rw [eq]
    exact draftLookup _ get⟩

theorem draft_refines {phase}
    (valid : verifyProg (batch p phase) = .ok ())
    (col : collectProgTypes p = some ts) (col' : collectProgTypes (batch p phase) = some us)
    (test : AllEntries ⟨p,batch p phase,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩) :
    WfProgRefines p (batch p phase) := by
  refine ⟨fun _ => valid,fun _ => interface _ _,?_,?_⟩
  · intro _ args code addr caps s hit
    obtain ⟨K,fits⟩ := test.fits
    obtain ⟨_,run,_⟩ := init (args := args) (code := code) (addr := addr) (caps := caps)
      (ξ := ⟨s,⟨[],.empty,.empty,.empty,.empty,.empty,.empty⟩⟩) rfl rfl hit ⟨zeroMmio,noExtern,0,false,K⟩ 0 fits
    exact ⟨_,_,col',run⟩
  intro _ args code addr caps s t a b mm ext limit x y l r ground
  cases col.symm.trans x
  cases col'.symm.trans y
  exact refineRuns (args := args) (code := code) (addr := addr) (caps := caps)
    ⟨col,col'⟩ test (interface _ _) rfl valid l r mm ext limit ground

-- Check the paired bodies once in the actual destination world. On a
-- rejected pair, restore the original body before retrying. Multiple
-- failures or ill-typed proposals use the isolated per-function preflight.
@[noinline] def attempt (p : Prog) (ts : ProgTypes) (col : collectProgTypes p = some ts)
    (edits : Edits) : Except (Option Func) {q : Prog // WfProgRefines p q} :=
  let q := batch p edits
  if q.funcs = p.funcs then .ok ⟨p,WfProgRefines.refl⟩ else
  match col' : collectProgTypes q with
  | none => .error none
  | some us =>
    let checked := validateIn ⟨p,q,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩ edits rfl
    match ok : checked.failed with
    | some f => .error (some f)
    | none =>
      match valid : verifyProg q with
      | .error _ => .error none
      | .ok () => .ok ⟨q,draft_refines valid col col' (checked.sound ok)⟩

@[noinline] def validateDraftIn (phase : Prog) (p : Prog) (src : Option ProgTypes)
    (col : collectProgTypes p = src) : {q : Prog // WfProgRefines p q} :=
  let keep := Subtype.mk p (WfProgRefines.refl (p := p))
  match src with
  | none => keep
  | some ts =>
    let edits := StructOpt.funcIndex phase
    let result := match attempt p ts col edits with
      | .error (some f) => attempt p ts col (edits.put f.id f)
      | other => other
    match result with
    | .ok q => q
    | .error _ =>
      let patch := StructOpt.funcIndex (draftIn p phase (Verify.index p) (some ts))
      (attempt p ts col patch).toOption.getD keep

def validateDraft (phase : Prog) (p : Prog) : {q : Prog // WfProgRefines p q} :=
  validateDraftIn phase p (collectProgTypes p) rfl

def run (p : Prog) : {q : Prog // WfProgRefines p q} :=
  let src := collectProgTypes p
  validateDraftIn (AlgOpt.draftIn p src) p src rfl

end LambekSpec.Passes.AlgOpt.Replay

namespace LambekSpec.Passes

def algOptProg (p : Prog) : Prog := (AlgOpt.Replay.run p).val

theorem algOptProg_refines {p : Prog} : WfProgRefines p (algOptProg p) :=
  (AlgOpt.Replay.run p).property

theorem algOptProg_verify {p : Prog} (h : verifyProg p = .ok ()) :
    verifyProg (algOptProg p) = .ok () := algOptProg_refines.verify h

namespace CertTransport
open AlgOpt.Replay (traceCheck checkFuel cleanIndex startIn)

def algebra (p : Prog) (plan : CertLivePlan) : Option (Prog × CertLivePlan) := do
  let q := algOptProg p
  let plan ← replay p q plan fun g f d => do
    let ci := cleanIndex g.src
    let r := traceCheck g ci false (checkFuel f d) false []
      (startIn ci.val f) (startIn ci.val d)
    r.trail?
  return (q,plan)

end CertTransport

def transportAlgOpt (src : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  if plan.isEmpty then some [] else (CertTransport.algebra src plan).map Prod.snd

end LambekSpec.Passes
