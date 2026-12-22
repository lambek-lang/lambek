import LambekSpec.ConcMachine

/-! Chronological traces, resource separation and confluence up to fresh names. -/
namespace LambekSpec.Conc

/-! ## Synchronization

The timestamp is local to the byte range. An RMW can consume one stamp and
publish another. In particular a failed CAS never publishes its sentinel zero. -/

structure AtomicStamp where
  loc : Loc
  off : Nat
  width : Nat
  ts : Nat
deriving DecidableEq, Repr

def atomicWrite : ConcAction → Option (AtomicStamp × SyncOrder)
  | .promoteAtomic l o n _ ts => some (⟨l,o,n,ts⟩,.release)
  | .atomicStore l o n ord ts | .atomicRmw l o n ord _ ts
  | .atomicCas l o n ord _ true _ ts => some (⟨l,o,n,ts⟩,ord)
  | _ => none

def atomicRead : ConcAction → Option (AtomicStamp × SyncOrder)
  | .atomicLoad l o n ord ts | .atomicRmw l o n ord ts _
  | .atomicCas l o n ord _ true ts _ | .atomicCas l o n _ ord false ts _ =>
    some (⟨l,o,n,ts⟩,ord)
  | _ => none

def releases : SyncOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

def acquires : SyncOrder → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

def isSC : ConcAction → Bool
  | .fence (.mem .seqCst _) => true
  | a => (atomicWrite a).any (·.2 == .seqCst) || (atomicRead a).any (·.2 == .seqCst)

def releaseFence : ConcAction → Bool
  | .fence (.mem .release _) | .fence (.mem .acqRel _) | .fence (.mem .seqCst _)
  | .fence .globalExpedited => true
  | _ => false

def acquireFence : ConcAction → Bool
  | .fence (.mem .acquire _) | .fence (.mem .acqRel _) | .fence (.mem .seqCst _)
  | .fence .globalExpedited => true
  | _ => false

def scPublish : ConcAction → Bool
  | .fence (.mem .seqCst _) => true
  | a => (atomicWrite a).any (·.2 == .seqCst)

def isWrite : ConcAction → Bool
  | .ordStore .. => true
  | a => (atomicWrite a).isSome

/-- Only the address dependency at this step can justify a consume edge. -/
structure TraceEvent extends ConcEvent where
  dep : View

instance : Coe TraceEvent ConcEvent := ⟨TraceEvent.toConcEvent⟩

def WriteAt (es : List TraceEvent) (i : Nat) :=
  ∃ x, es[i]? = some x ∧ isWrite x.action = true

/-- A full release fence starts at the fence. A store barrier starts at
a specific earlier write and can only carry write origins. -/
def FenceAt (es : List TraceEvent) (origin i f : Nat) (x : TraceEvent) :=
  (i = f ∧ releaseFence x.action = true) ∨
  (WriteAt es origin ∧ isWrite x.action = true ∧
    ∃ bar scope, i < f ∧ es[f]? = some bar ∧ bar.tid = x.tid ∧
      bar.action = .fence (.mem .storeStore scope))

def Publication (es : List TraceEvent) (origin i j : Nat) (x : TraceEvent) (stamp : AtomicStamp) :=
  (∃ wr, atomicWrite x.action = some (stamp,wr) ∧ releases wr = true) ∨
  ∃ f k w wr, FenceAt es origin i f x ∧ f < k ∧ k < j ∧ es[k]? = some w ∧
    w.tid = x.tid ∧ atomicWrite w.action = some (stamp,wr)

def RelAcq (es : List TraceEvent) (i j : Nat) (x y : TraceEvent) (origin : Nat := i) :=
  ∃ stamp rd, atomicRead y.action = some (stamp,rd) ∧ acquires rd = true ∧
    Publication es origin i j x stamp

/-- The receiving thread performs the read itself, strictly before
the acquiring fence or the dependent access. -/
def ViaRead (es : List TraceEvent) (origin i j : Nat) (x : TraceEvent) (tid : Nat) :=
  ∃ k y stamp rd, i < k ∧ k < j ∧ es[k]? = some y ∧ y.tid = tid ∧
    atomicRead y.action = some (stamp,rd) ∧ acquires rd = false ∧ Publication es origin i k x stamp

inductive SyncReason (es : List TraceEvent) (origin i j : Nat) (x y : TraceEvent) : Prop where
  | po (same : x.tid = y.tid)
  | spawn (child : x.action = .spawn y.tid)
  | join (child : y.action = .join x.tid)
  | relAcq (sync : RelAcq es i j x y origin)
  | acqFence (read : ViaRead es origin i j x y.tid) (gain : acquireFence y.action = true)
  | sc (first : scPublish x.action = true) (second : isSC y.action = true)
  | globalBarrier (barrier : x.action = .fence .globalExpedited ∨ y.action = .fence .globalExpedited)

def SyncEdge (es : List TraceEvent) (origin i j : Nat) : Prop :=
  i < j ∧ ∃ x y, es[i]? = some x ∧ es[j]? = some y ∧ SyncReason es origin i j x y

/-- Composition keeps the origin fixed so program order cannot turn a
store-only fence into a release of prior reads. -/
inductive Order (es : List TraceEvent) (origin : Nat) : Nat → Nat → Prop where
  | edge {i j} : SyncEdge es origin i j → Order es origin i j
  | trans {i j k} : Order es origin i j → Order es origin j k → Order es origin i k

def PendingRead (es : List TraceEvent) (tid i : Nat) :=
  ∃ r x, es[r]? = some x ∧ (i = r ∨ Order es i i r) ∧ ViaRead es i r es.length x tid

def Dependent (es : List TraceEvent) (i : Nat) (y : TraceEvent) :=
  ∃ x l o n ts b, es[i]? = some x ∧ x.action = .ordStore l o n ts ∧
    o ≤ b ∧ b < o+n ∧ 0 < ts ∧ ts ≤ y.dep.get (l,b)

/-- Dependency ordering ends at the dependent event. It does not compose
with program order into subsequent unrelated operations. -/
def HB (es : List TraceEvent) (i j : Nat) : Prop :=
  Order es i i j ∨ ∃ pre y rest, es = pre ++ y :: rest ∧ j = pre.length ∧
    PendingRead pre y.tid i ∧ Dependent pre i y

section
variable {es : List TraceEvent} {origin i j f : Nat} {x y : TraceEvent} {stamp : AtomicStamp}

theorem Order.lt (h : Order es origin i j) : i < j := by
  induction h with
  | edge e => exact e.1
  | trans _ _ left right => exact Nat.lt_trans left right

private theorem append_get {e : TraceEvent} (h : es[i]? = some e) (suffix : List TraceEvent) :
    (es ++ suffix)[i]? = some e := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  exact (List.getElem?_append_left lt).trans h

theorem WriteAt.mono_append (h : WriteAt es i) (ys : List TraceEvent) :
    WriteAt (es ++ ys) i := by
  obtain ⟨e,get,w⟩ := h
  exact ⟨e,append_get get ys,w⟩

theorem FenceAt.mono_append (h : FenceAt es origin i f x) (ys : List TraceEvent) :
    FenceAt (es ++ ys) origin i f x := by
  apply h.imp_right
  rintro ⟨a,b,c,d,lt,get,rest⟩
  exact ⟨a.mono_append ys,b,c,d,lt,append_get get ys,rest⟩

theorem Publication.extend {j'} (h : Publication es origin i j x stamp)
    (ys : List TraceEvent) (le : j ≤ j') : Publication (es ++ ys) origin i j' x stamp := by
  apply h.imp_right
  rintro ⟨a,k,w,wr,rf,lo,hi,hk,rest⟩
  exact ⟨a,k,w,wr,rf.mono_append ys,lo,Nat.lt_of_lt_of_le hi le,append_get hk ys,rest⟩

theorem ViaRead.extend {t j'} (h : ViaRead es origin i j x t) (ys : List TraceEvent)
    (le : j ≤ j') : ViaRead (es ++ ys) origin i j' x t := by
  obtain ⟨k,z,a,d,lo,hi,get,same,rd,weak,pub⟩ := h
  exact ⟨k,z,a,d,lo,Nat.lt_of_lt_of_le hi le,append_get get ys,same,rd,weak,
    pub.extend ys (Nat.le_refl _)⟩

theorem RelAcq.mono_append (h : RelAcq es i j x y origin) (suffix : List TraceEvent) :
    RelAcq (es ++ suffix) i j x y origin := by
  obtain ⟨a,d,r,g,p⟩ := h
  exact ⟨a,d,r,g,p.extend suffix (Nat.le_refl _)⟩

theorem SyncEdge.mono_append (h : SyncEdge es origin i j) (suffix : List TraceEvent) :
    SyncEdge (es ++ suffix) origin i j := by
  obtain ⟨lt,a,b,ha,hb,why⟩ := h
  refine ⟨lt,a,b,append_get ha suffix,append_get hb suffix,?_⟩
  cases why with
  | po same => exact .po same
  | spawn child => exact .spawn child
  | join child => exact .join child
  | relAcq sync => exact .relAcq (sync.mono_append suffix)
  | acqFence read gain => exact .acqFence (read.extend suffix (Nat.le_refl _)) gain
  | sc first second => exact .sc first second
  | globalBarrier barrier => exact .globalBarrier barrier

theorem Order.mono_append (h : Order es origin i j) (suffix : List TraceEvent) :
    Order (es ++ suffix) origin i j := by
  induction h with
  | edge e => exact .edge (e.mono_append suffix)
  | trans _ _ left right => exact .trans left right

theorem HB.lt (h : HB es i j) : i < j := by
  rcases h with p | ⟨pre,y,_,_,rfl,_,x,_,_,_,_,_,get,_⟩
  · exact p.lt
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
  exact lt

theorem HB.mono_append (h : HB es i j) (ys : List TraceEvent) : HB (es ++ ys) i j := by
  rcases h with p | ⟨pre,y,rest,rfl,eq,read,dep⟩
  · exact .inl (p.mono_append ys)
  exact .inr ⟨pre,y,rest ++ ys,List.append_assoc _ _ _,eq,read,dep⟩

namespace Order
variable (before : i < j) (first : es[i]? = some x) (second : es[j]? = some y)
include before first second

theorem po (same : x.tid = y.tid) : Order es origin i j :=
  .edge ⟨before,x,y,first,second,.po same⟩

theorem spawn (child : x.action = .spawn y.tid) : Order es origin i j :=
  .edge ⟨before,x,y,first,second,.spawn child⟩

theorem join (child : y.action = .join x.tid) : Order es origin i j :=
  .edge ⟨before,x,y,first,second,.join child⟩

theorem relAcq (sync : RelAcq es i j x y origin) : Order es origin i j :=
  .edge ⟨before,x,y,first,second,.relAcq sync⟩

theorem sc (a : scPublish x.action = true) (b : isSC y.action = true) : Order es origin i j :=
  .edge ⟨before,x,y,first,second,.sc a b⟩

theorem globalBarrier (h : x.action = .fence .globalExpedited ∨ y.action = .fence .globalExpedited) :
    Order es origin i j :=
  .edge ⟨before,x,y,first,second,.globalBarrier h⟩

end Order
end

/-! ## Ordinary races and footprints -/

inductive OrdAccessKind where
  | read | write
deriving DecidableEq, Repr

def actionTouchesByte (a : ConcAction) (l b : Nat) (k : OrdAccessKind) : Prop :=
  match a with
  | .ordLoad loc off n => loc = l ∧ off ≤ b ∧ b < off+n ∧ k = .read
  | .ordStore loc off n _ => loc = l ∧ off ≤ b ∧ b < off+n ∧ k = .write
  | .free loc _ => loc = l ∧ k = .write
  | _ => False

def ConflictingOrdinary (x y : ConcEvent) (l b : Nat) : Prop :=
  ∃ k₁ k₂, actionTouchesByte x.action l b k₁ ∧ actionTouchesByte y.action l b k₂ ∧
    (k₁ = .write ∨ k₂ = .write)

theorem ConflictingOrdinary.symm {x y : ConcEvent} {l b} (h : ConflictingOrdinary x y l b) :
    ConflictingOrdinary y x l b := by
  obtain ⟨a,c,hx,hy,w⟩ := h
  exact ⟨c,a,hy,hx,w.symm⟩

def TraceDRF (es : List TraceEvent) : Prop :=
  ∀ i j, i < j → ∀ x y l b, listGet es i = some x → listGet es j = some y →
    ConflictingOrdinary x y l b → HB es i j

theorem eventAt (es : List TraceEvent) (i : Nat) : listGet es i = es[i]? := by
  induction es generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih => cases i with
    | zero => rfl
    | succ k => exact ih k

/-- In a forward simulation only conflicts with the newly emitted event
need fresh ordering evidence. Old paths lift through the extension. -/
theorem TraceDRF.snoc {es : List TraceEvent} {e : TraceEvent} (old : TraceDRF es)
    (last : ∀ i, i < es.length → ∀ x l b, listGet es i = some x →
      ConflictingOrdinary x e l b → HB (es ++ [e]) i es.length) : TraceDRF (es ++ [e]) := by
  intro i j lt x y l b hx hy clash
  rw [eventAt] at hx hy
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.length_append,List.length_cons,List.length_nil] at bound
  have le := Nat.le_of_lt_succ bound
  have before := Nat.lt_of_lt_of_le lt le
  rw [List.getElem?_append_left before,← eventAt] at hx
  rcases Nat.lt_or_eq_of_le le with past | rfl
  · rw [List.getElem?_append_left past,← eventAt] at hy
    exact (old i j lt x y l b hx hy clash).mono_append [e]
  · rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hy
    cases hy
    exact last i before x l b hx clash

/-- Ranges store location, byte offset and length. Whole-block lifetime
changes are separate, so freeing a block needs no size oracle. -/
structure Footprint where
  reads : List (Loc × Nat × Nat) := []
  writes : List (Loc × Nat × Nat) := []
  frees : List Loc := []
  allocs : List Loc := []
  spawns : List Nat := []
  joins : List Nat := []
  isEffect : Bool := false
deriving DecidableEq, Repr

namespace Footprint

/-- Ordering and external effects are excluded from ordinary commutation.
The caller supplies the semantic argument for local control and ghost steps. -/
def ofAction : ConcAction → Footprint
  | .ordLoad l o n => { reads := [(l,o,n)] }
  | .ordStore l o n _ => { writes := [(l,o,n)] }
  | .free l _ => { frees := [l] }
  | .alloc l .. => { allocs := [l] }
  | .spawn k => { spawns := [k] }
  | .join k => { joins := [k] }
  | .pure | .ghost | .call | .ret | .branch _ => {}
  | _ => { isEffect := true }

def Covers (ranges : List (Loc × Nat × Nat)) (l b : Nat) : Prop :=
  ∃ off n, (l,off,n) ∈ ranges ∧ off ≤ b ∧ b < off+n

def ChangesLifetime (f : Footprint) (l : Loc) : Prop := l ∈ f.frees ∨ l ∈ f.allocs

def Uses (f : Footprint) (l : Loc) : Prop :=
  f.ChangesLifetime l ∨ ∃ o n, (l,o,n) ∈ f.reads ∨ (l,o,n) ∈ f.writes

def Child (f : Footprint) (k : Nat) : Prop := k ∈ f.spawns ∨ k ∈ f.joins

/-- A free writes every byte. Lifetime separation also excludes a
zero-length access to a removed or newly allocated block. -/
def Writes (f : Footprint) (l b : Nat) : Prop := Covers f.writes l b ∨ l ∈ f.frees

def Accesses (f : Footprint) (l b : Nat) : Prop := Covers f.reads l b ∨ f.Writes l b

structure Disjoint (f g : Footprint) : Prop where
  leftWrites : ∀ l b, f.Writes l b → ¬g.Accesses l b
  rightWrites : ∀ l b, g.Writes l b → ¬f.Accesses l b
  leftLife : ∀ l, f.ChangesLifetime l → ¬g.Uses l
  rightLife : ∀ l, g.ChangesLifetime l → ¬f.Uses l
  children : ∀ k, f.Child k → ¬g.Child k
  leftLocal : f.isEffect = false
  rightLocal : g.isEffect = false

theorem Disjoint.symm {f g : Footprint} (h : f.Disjoint g) : g.Disjoint f :=
  ⟨h.rightWrites,h.leftWrites,h.rightLife,h.leftLife,fun k a b => h.children k b a,
    h.rightLocal,h.leftLocal⟩

theorem ofAction_touches {a : ConcAction} {l b k} (h : actionTouchesByte a l b k) :
    (ofAction a).Accesses l b ∧ (k = .write → (ofAction a).Writes l b) := by
  cases a <;> try exact False.elim h
  case ordLoad loc o n =>
    obtain ⟨rfl,lo,hi,rfl⟩ := h
    exact ⟨.inl ⟨o,n,.head _,lo,hi⟩,fun e => nomatch e⟩
  case ordStore loc o n ts =>
    obtain ⟨rfl,lo,hi,rfl⟩ := h
    exact ⟨.inr (.inl ⟨o,n,.head _,lo,hi⟩),fun _ => .inl ⟨o,n,.head _,lo,hi⟩⟩
  case free loc stack =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inr (.inr (.head _)),fun _ => .inr (.head _)⟩

theorem Disjoint.no_conflict {x y : ConcEvent}
    (h : (ofAction x.action).Disjoint (ofAction y.action)) (l b : Nat) :
    ¬ConflictingOrdinary x y l b := by
  rintro ⟨_,_,a,c,w⟩
  obtain ⟨ax,wx⟩ := ofAction_touches a
  obtain ⟨ay,wy⟩ := ofAction_touches c
  exact w.elim (fun e => h.leftWrites l b (wx e) ay) (fun e => h.rightWrites l b (wy e) ax)

/-- The same interval hypotheses as ViewHeap.writeOrdinary_frame_disjoint,
with the load range on the left of the separation test. -/
theorem store_load_disjoint {l o n k j m : Nat} (ts : Nat)
    (apart : k ≠ l ∨ j+m ≤ o ∨ o+n ≤ j) :
    (ofAction (.ordStore l o n ts)).Disjoint (ofAction (.ordLoad k j m)) := by
  have empty : ∀ a b, ¬Writes {} a b := by
    rintro a b (⟨_,_,mem,_⟩ | mem) <;> cases mem
  have live : ∀ a, ¬ChangesLifetime {} a := by
    rintro a (mem | mem) <;> cases mem
  refine ⟨?_,fun a b w => False.elim (empty a b w),fun a h => False.elim (live a h),
    fun a h => False.elim (live a h),?_,rfl,rfl⟩
  · intro a b w access
    rcases w with ⟨_,_,mem,lo,hi⟩ | freed
    · rcases access with ⟨_,_,read,left,right⟩ | written
      · cases List.mem_singleton.mp mem
        cases List.mem_singleton.mp read
        rcases apart with ne | pre | post
        · exact ne rfl
        · exact Nat.not_lt_of_le (Nat.le_trans pre lo) right
        · exact Nat.not_lt_of_le (Nat.le_trans post left) hi
      · exact empty a b written
    · cases freed
  · rintro a (mem | mem) <;> cases mem

end Footprint

/-! ## Renaming

Composition follows function composition. All laws below are pointwise,
including those for the action on returned values. -/

structure Bijection where
  fwd : Nat → Nat
  inv : Nat → Nat
  left_inv : ∀ n, inv (fwd n) = n
  right_inv : ∀ n, fwd (inv n) = n

namespace Bijection

def id : Bijection := ⟨fun n => n,fun n => n,fun _ => rfl,fun _ => rfl⟩

def symm (f : Bijection) : Bijection := ⟨f.inv,f.fwd,f.right_inv,f.left_inv⟩

def comp (g f : Bijection) : Bijection where
  fwd n := g.fwd (f.fwd n)
  inv n := f.inv (g.inv n)
  left_inv n := (congrArg f.inv (g.left_inv _)).trans (f.left_inv n)
  right_inv n := (congrArg g.fwd (f.right_inv _)).trans (g.right_inv n)

private def exchange (a b n : Nat) := if n = a then b else if n = b then a else n

private theorem exchange_twice (a b n : Nat) : exchange a b (exchange a b n) = n := by
  by_cases first : n = a
  · subst n
    by_cases same : b = a
    · subst b; simp only [exchange,↓reduceIte]
    · simp only [exchange,same,↓reduceIte]
  by_cases second : n = b
  · subst n; simp only [exchange,first,↓reduceIte]
  simp only [exchange,first,second,↓reduceIte]

def swap (a b : Nat) : Bijection :=
  ⟨exchange a b,exchange a b,exchange_twice a b,exchange_twice a b⟩

theorem injective (f : Bijection) {i j} (eq : f.fwd i = f.fwd j) : i = j :=
  (f.left_inv i).symm.trans ((congrArg f.inv eq).trans (f.left_inv j))

end Bijection

structure Naming where
  locIso : Bijection
  tidIso : Bijection

namespace Naming

def id : Naming := ⟨.id,.id⟩
def symm (η : Naming) : Naming := ⟨η.locIso.symm,η.tidIso.symm⟩
def comp (θ η : Naming) : Naming := ⟨θ.locIso.comp η.locIso,θ.tidIso.comp η.tidIso⟩
def swapLoc (a b : Loc) : Naming := ⟨.swap a b,.id⟩
def swapTid (a b : Nat) : Naming := ⟨.id,.swap a b⟩

/-- Only pointers carry location names. Raw words have no thread-ID tag. -/
def mapVal (η : Naming) : RawVal → RawVal
  | .ptr l off => .ptr (η.locIso.fwd l) off
  | v => v

theorem mapVal_id (v : RawVal) : id.mapVal v = v := by cases v <;> rfl

theorem mapVal_comp (θ η : Naming) (v : RawVal) :
    (θ.comp η).mapVal v = θ.mapVal (η.mapVal v) := by cases v <;> rfl

theorem mapVal_inv (η : Naming) (v : RawVal) : η.symm.mapVal (η.mapVal v) = v := by
  cases v with
  | ptr l off => exact congrArg (fun k => RawVal.ptr k off) (η.locIso.left_inv l)
  | _ => rfl

def mapOutcome (η : Naming) : ConcOutcome → ConcOutcome
  | .halted vs io mmio => .halted (vs.map η.mapVal) io mmio
  | o => o

theorem mapOutcome_id (o : ConcOutcome) : id.mapOutcome o = o := by
  cases o with
  | halted vs io mmio =>
    have eq : vs.map id.mapVal = vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => rw [List.map_cons,mapVal_id,ih]
    exact congrArg (fun xs => ConcOutcome.halted xs io mmio) eq
  | _ => rfl

theorem mapOutcome_comp (θ η : Naming) (o : ConcOutcome) :
    (θ.comp η).mapOutcome o = θ.mapOutcome (η.mapOutcome o) := by
  cases o with
  | halted vs io mmio =>
    have eq : vs.map (θ.comp η).mapVal = (vs.map η.mapVal).map θ.mapVal := by
      induction vs with
      | nil => rfl
      | cons v vs ih => rw [List.map_cons,List.map_cons,List.map_cons,mapVal_comp,ih]
    exact congrArg (fun xs => ConcOutcome.halted xs io mmio) eq
  | _ => rfl

theorem mapOutcome_inv (η : Naming) (o : ConcOutcome) : η.symm.mapOutcome (η.mapOutcome o) = o := by
  cases o with
  | halted vs io mmio =>
    have eq : (vs.map η.mapVal).map η.symm.mapVal = vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => rw [List.map_cons,List.map_cons,mapVal_inv,ih]
    exact congrArg (fun xs => ConcOutcome.halted xs io mmio) eq
  | _ => rfl

end Naming

def NamingEquiv (a b : ConcOutcome) : Prop := ∃ η : Naming, η.mapOutcome a = b

namespace NamingEquiv

theorem refl (a : ConcOutcome) : NamingEquiv a a := ⟨.id,Naming.mapOutcome_id a⟩

theorem symm {a b} (h : NamingEquiv a b) : NamingEquiv b a := by
  obtain ⟨η,rfl⟩ := h
  exact ⟨η.symm,η.mapOutcome_inv a⟩

theorem trans {a b c} (ab : NamingEquiv a b) (bc : NamingEquiv b c) : NamingEquiv a c := by
  obtain ⟨η,rfl⟩ := ab
  obtain ⟨θ,rfl⟩ := bc
  exact ⟨θ.comp η,θ.mapOutcome_comp η a⟩

end NamingEquiv

/-! ## Local commutation

A label denotes an enabled step. A client can restrict the relation to
well-formed reachable states and a fixed allocation and spawn policy.
An independent pair has residual steps on both sides, possibly with new
labels and different concrete names for the resulting states. -/

section
variable {S C : Type}

def LocalDiamond (Step : S → C → S → Prop) (Sim : Naming → S → S → Prop)
    (Independent : C → C → Prop) : Prop :=
  ∀ ⦃s x y a b⦄, Step s a x → Step s b y → Independent a b →
    ∃ b' a' u v η, Step x b' u ∧ Step y a' v ∧ Sim η u v

/-- A diamond on independent pairs needs coverage of all competing choices.
For example, two choices of the same thread can have equivalent successors. -/
def PeakCoverage (Step : S → C → S → Prop) (Sim : Naming → S → S → Prop)
    (Independent : C → C → Prop) : Prop :=
  ∀ ⦃s x y a b⦄, Step s a x → Step s b y → (∃ η, Sim η x y) ∨ Independent a b

def IndependentEvents (a b : ConcEvent) : Prop :=
  a.tid ≠ b.tid ∧ (Footprint.ofAction a.action).Disjoint (Footprint.ofAction b.action)

theorem IndependentEvents.symm {a b} (h : IndependentEvents a b) : IndependentEvents b a :=
  ⟨Ne.symm h.1,h.2.symm⟩

/-- Adapt a partially applied stepConc to an event-labelled relation.
The admissibility predicate can depend on the source state. -/
def EventStep (run : ConcState → SchedChoice → StepResult)
    (enabled : ConcState → SchedChoice → Prop) (s : ConcState) (e : ConcEvent) (t : ConcState) :
    Prop := ∃ c, enabled s c ∧ run s c = .ok t e

/-- Step-footprint soundness. A disjoint action remains enabled with its
original event after its peer. Sim can account for history order. Two
allocations of the same fresh name require a separate renaming square. -/
structure Footprints (Step : S → ConcEvent → S → Prop) (Sim : Naming → S → S → Prop) : Prop where
  commute : ∀ ⦃s x y a b⦄, Step s a x → Step s b y → a.tid ≠ b.tid →
    (Footprint.ofAction a.action).Disjoint (Footprint.ofAction b.action) →
    ∃ u v η, Step x b u ∧ Step y a v ∧ Sim η u v

theorem Footprints.diamond {Step : S → ConcEvent → S → Prop} {Sim}
    (laws : Footprints Step Sim) : LocalDiamond Step Sim IndependentEvents := by
  intro s x y a b sx sy ind
  obtain ⟨u,v,η,bu,av,eq⟩ := laws.commute sx sy ind.1 ind.2
  exact ⟨b,a,u,v,η,bu,av,eq⟩

/-! ## Confluence

Simulation transports one enabled choice at a time. Its witness can change
when the step introduces fresh names. Observations are required only at
terminal states and are checked with the actual endpoint naming. -/

structure Simulation (Step : S → C → S → Prop) (Sim : Naming → S → S → Prop) : Prop where
  refl : ∀ s, Sim .id s s
  symm : ∀ ⦃η s t⦄, Sim η s t → Sim η.symm t s
  comp : ∀ ⦃η θ s t u⦄, Sim η s t → Sim θ t u → Sim (θ.comp η) s u
  transfer : ∀ ⦃η s t c x⦄, Sim η s t → Step s c x → ∃ d y θ, Step t d y ∧ Sim θ x y

structure TerminalObservations (Step : S → C → S → Prop) (Sim : Naming → S → S → Prop)
    (observe : S → Option ConcOutcome) : Prop where
  terminal : ∀ ⦃s o c t⦄, observe s = some o → Step s c t → False
  respects : ∀ ⦃η s t a b⦄, Sim η s t → observe s = some a → observe t = some b →
    η.mapOutcome a = b

inductive Steps (Step : S → C → S → Prop) : Nat → S → S → Prop where
  | nil {s} : Steps Step 0 s s
  | cons {s t u c n} : Step s c t → Steps Step n t u → Steps Step (n+1) s u

variable {Step : S → C → S → Prop} {Sim : Naming → S → S → Prop} {Independent : C → C → Prop}

theorem Steps.transfer (laws : Simulation Step Sim) {η s t n x}
    (eq : Sim η s t) (run : Steps Step n s x) :
    ∃ y θ, Steps Step n t y ∧ Sim θ x y := by
  induction run generalizing η t with
  | nil => exact ⟨_,_,.nil,eq⟩
  | cons step _ ih =>
    obtain ⟨_,_,_,next,rel⟩ := laws.transfer eq step
    obtain ⟨y,θ,tail,last⟩ := ih rel
    exact ⟨y,θ,.cons next tail,last⟩

theorem Steps.of_terminal {observe} (laws : TerminalObservations Step Sim observe)
    {s x n o} (endAt : observe s = some o) (run : Steps Step n s x) : s = x := by
  cases run with
  | nil => rfl
  | cons step _ => exact False.elim (laws.terminal endAt step)

theorem Steps.append {s t u m n} (left : Steps Step m s t) (right : Steps Step n t u) :
    Steps Step (m+n) s u := by
  induction left with
  | nil => rw [Nat.zero_add]; exact right
  | cons step _ ih => rw [Nat.succ_add]; exact .cons step (ih right)

/-- Commute a single choice across a run. At the far end it either
coincided with a step of the run or has one residual step left. The other
side never gets longer, which supplies the bound for confluence. -/
theorem diamond_strip (laws : Simulation Step Sim) (cover : PeakCoverage Step Sim Independent)
    (diamond : LocalDiamond Step Sim Independent) {s c x n y}
    (one : Step s c x) (many : Steps Step n s y) :
    ∃ k r u v η, k ≤ n ∧ r ≤ 1 ∧ Steps Step k x u ∧ Steps Step r y v ∧ Sim η u v := by
  induction many generalizing c x with
  | nil => exact ⟨0,1,x,x,.id,Nat.le_refl _,Nat.le_refl _,.nil,.cons one .nil,laws.refl x⟩
  | @cons s t y d n first tail ih =>
    rcases cover one first with ⟨η,same⟩ | ind
    · obtain ⟨u,θ,run,eq⟩ := Steps.transfer laws (laws.symm same) tail
      exact ⟨n,0,u,y,θ.symm,Nat.le_succ _,Nat.zero_le _,run,.nil,laws.symm eq⟩
    obtain ⟨_,_,_,_,_,across,down,corner⟩ := diamond one first ind
    obtain ⟨k,r,u,v,η,le,short,path,last,eq⟩ := ih down
    obtain ⟨w,θ,rest,other⟩ := Steps.transfer laws (laws.symm corner) path
    exact ⟨k+1,r,w,v,_,Nat.succ_le_succ le,short,.cons across rest,last,
      laws.comp (laws.symm other) eq⟩

/-- Two finite reductions can be continued to equivalent states. Neither
reduction has to be maximal. -/
def Joinable (Step : S → C → S → Prop) (Sim : Naming → S → S → Prop) (x y : S) : Prop :=
  ∃ m n u v η, Steps Step m x u ∧ Steps Step n y v ∧ Sim η u v

private theorem join_bounded (laws : Simulation Step Sim) (cover : PeakCoverage Step Sim Independent)
    (diamond : LocalDiamond Step Sim Independent) (bound : Nat) {η s t x y m n}
    (eq : Sim η s t) (left : Steps Step m s x) (right : Steps Step n t y)
    (le : m+n ≤ bound) : Joinable Step Sim x y := by
  induction bound generalizing η s t x y m n with
  | zero =>
    cases left with
    | nil =>
      obtain ⟨u,θ,path,last⟩ := Steps.transfer laws (laws.symm eq) right
      exact ⟨_,_,_,_,_,path,.nil,laws.symm last⟩
    | cons _ _ => rw [Nat.succ_add] at le; cases le
  | succ bound ih =>
    cases left with
    | nil =>
      obtain ⟨u,θ,path,last⟩ := Steps.transfer laws (laws.symm eq) right
      exact ⟨_,_,_,_,_,path,.nil,laws.symm last⟩
    | @cons _ _ _ _ m first tail =>
      obtain ⟨_,_,_,next,rel⟩ := laws.transfer eq first
      obtain ⟨k,_,_,_,_,size,_,across,down,corner⟩ :=
        diamond_strip laws cover diamond next right
      rw [Nat.succ_add] at le
      have smaller : m+k ≤ bound :=
        Nat.le_trans (Nat.add_le_add_left size m) (Nat.le_of_succ_le_succ le)
      obtain ⟨_,_,_,_,_,fromX,fromU,last⟩ := ih rel tail across smaller
      obtain ⟨_,_,fromV,other⟩ := Steps.transfer laws corner fromU
      exact ⟨_,_,_,_,_,fromX,down.append fromV,laws.comp last other⟩

theorem church_rosser (laws : Simulation Step Sim) (cover : PeakCoverage Step Sim Independent)
    (diamond : LocalDiamond Step Sim Independent) {η s t x y m n}
    (eq : Sim η s t) (left : Steps Step m s x) (right : Steps Step n t y) :
    Joinable Step Sim x y :=
  join_bounded laws cover diamond (m+n) eq left right (Nat.le_refl _)

/-- Completed schedules from equivalent starts have the same observation
up to a bijection. The joining paths must be empty at terminal states. -/
theorem diamond_confluence (laws : Simulation Step Sim) (cover : PeakCoverage Step Sim Independent)
    (diamond : LocalDiamond Step Sim Independent) {observe}
    (obs : TerminalObservations Step Sim observe) {η s t x y m n a b}
    (eq : Sim η s t) (left : Steps Step m s x) (right : Steps Step n t y)
    (outX : observe x = some a) (outY : observe y = some b) : NamingEquiv a b := by
  obtain ⟨_,_,u,v,θ,xu,yv,last⟩ := church_rosser laws cover diamond eq left right
  have hx := Steps.of_terminal obs outX xu
  have hy := Steps.of_terminal obs outY yv
  subst u v
  exact ⟨θ,obs.respects last outX outY⟩

end
end LambekSpec.Conc
