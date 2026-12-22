import LambekSpec.Base
import LambekSpec.PCM

/-! Nominal indices, simultaneous substitution and finite runtime environments. -/

namespace LambekSpec

inductive NomSort where
  | cell | pool | brand | pack | handle | stack
deriving DecidableEq, Repr

def NomSort.all : List NomSort := [.cell, .pool, .brand, .pack, .handle, .stack]

theorem NomSort.mem_all (s : NomSort) : s ∈ NomSort.all := by cases s <;> decide

structure NomMap (α : Type) where
  cell : α
  pool : α
  brand : α
  pack : α
  handle : α
  stack : α
deriving DecidableEq, Repr

namespace NomMap

variable {α β γ : Type}

def get (m : NomMap α) : NomSort → α
  | .cell => m.cell
  | .pool => m.pool
  | .brand => m.brand
  | .pack => m.pack
  | .handle => m.handle
  | .stack => m.stack

def set (m : NomMap α) (s : NomSort) (v : α) : NomMap α :=
  match s with
  | .cell => { m with cell := v }
  | .pool => { m with pool := v }
  | .brand => { m with brand := v }
  | .pack => { m with pack := v }
  | .handle => { m with handle := v }
  | .stack => { m with stack := v }

@[inline] def modify (m : NomMap α) (s : NomSort) (f : α → α) : NomMap α :=
  m.set s (f (m.get s))

@[inline] def map (f : α → β) (m : NomMap α) : NomMap β :=
  ⟨f m.cell, f m.pool, f m.brand, f m.pack, f m.handle, f m.stack⟩

@[inline] def zipWith (f : α → β → γ) (m : NomMap α) (n : NomMap β) : NomMap γ :=
  ⟨f m.cell n.cell, f m.pool n.pool, f m.brand n.brand,
   f m.pack n.pack, f m.handle n.handle, f m.stack n.stack⟩

@[inline] def all (m : NomMap α) (p : α → Bool) : Bool :=
  p m.cell && p m.pool && p m.brand && p m.pack && p m.handle && p m.stack

@[inline] def any (m : NomMap α) (p : α → Bool) : Bool :=
  p m.cell || p m.pool || p m.brand || p m.pack || p m.handle || p m.stack

theorem get_set_same (m : NomMap α) (s : NomSort) (v : α) :
    (m.set s v).get s = v := by cases s <;> rfl

theorem get_set_other (m : NomMap α) {s t : NomSort} (v : α) (h : t ≠ s) :
    (m.set s v).get t = m.get t := by
  cases s <;> cases t <;> first | rfl | exact absurd rfl h

theorem ext {m n : NomMap α} (h : ∀ s, m.get s = n.get s) : m = n := by
  cases m
  cases n
  exact congr (congr (congr (congr (congr (congrArg NomMap.mk (h .cell))
    (h .pool)) (h .brand)) (h .pack)) (h .handle)) (h .stack)

theorem map_get (f : α → β) (m : NomMap α) (s : NomSort) :
    (m.map f).get s = f (m.get s) := by cases s <;> rfl

theorem map_id (m : NomMap α) : m.map id = m := rfl

theorem map_comp (f : α → β) (g : β → γ) (m : NomMap α) :
    (m.map f).map g = m.map (g ∘ f) := rfl

theorem zipWith_get (f : α → β → γ) (m : NomMap α) (n : NomMap β) (s : NomSort) :
    (m.zipWith f n).get s = f (m.get s) (n.get s) := by cases s <;> rfl

end NomMap

/-! ## Pool atoms -/

inductive DeclPool where
  | static | param (idx : Nat)
deriving DecidableEq, Repr

inductive PackPool where
  | static | param (idx : Nat) | local (r : PoolVar)
deriving DecidableEq, Repr

inductive PoolRef where
  | static | var (r : PoolVar)
deriving DecidableEq, Repr

def DeclPool.toPackPool : DeclPool → PackPool
  | .static => .static
  | .param i => .param i

def DeclPool.inst {P : Type} (staticP : P) (args : List P) : DeclPool → Option P
  | .static => some staticP
  | .param i => listGet args i

/-- Outer parameters are positional. Arm-local binders are named. -/
def PackPool.inst (args : List PoolRef) (locals : List (PoolVar × PoolRef)) :
    PackPool → Option PoolRef
  | .static => some .static
  | .param i => listGet args i
  | .local r => locals.lookup r

theorem DeclPool.inst_toPackPool (p : DeclPool) (args : List PoolRef)
    (locals : List (PoolVar × PoolRef)) :
    p.toPackPool.inst args locals = p.inst .static args := by cases p <;> rfl

/-- Simultaneous substitution leaves free variables outside its domain alone. -/
def PoolRef.subst (σ : List (PoolVar × PoolRef)) : PoolRef → PoolRef
  | .static => .static
  | .var r => (σ.lookup r).getD (.var r)

theorem PoolRef.subst_nil (p : PoolRef) : p.subst [] = p := by cases p <;> rfl

/-! ## Byte positions -/

inductive PosExpr where
  | var (p : PosVar) | offset (p : PosVar) (k : Nat)
deriving DecidableEq, Repr

namespace PosExpr

def baseVar : PosExpr → PosVar
  | .var p | .offset p _ => p

def delta : PosExpr → Nat
  | .var _ => 0
  | .offset _ k => k

def shift (k : Nat) (e : PosExpr) : PosExpr :=
  match k with
  | 0 => e
  | n + 1 => .offset e.baseVar (e.delta + (n + 1))

def substPos (σ : List (PosVar × PosExpr)) (e : PosExpr) : PosExpr :=
  match σ.lookup e.baseVar with
  | none => e
  | some t => t.shift e.delta

theorem shift_zero (e : PosExpr) : e.shift 0 = e := rfl

theorem baseVar_shift (k : Nat) (e : PosExpr) : (e.shift k).baseVar = e.baseVar := by
  cases k <;> rfl

theorem delta_shift (k : Nat) (e : PosExpr) : (e.shift k).delta = e.delta + k := by
  cases k <;> rfl

theorem shift_add (a b : Nat) (e : PosExpr) :
    (e.shift a).shift b = e.shift (a + b) := by
  cases b with
  | zero => rfl
  | succ b =>
    change offset (e.shift a).baseVar ((e.shift a).delta + (b + 1)) = _
    rw [baseVar_shift, delta_shift, Nat.add_assoc]
    rfl

theorem substPos_nil (e : PosExpr) : e.substPos [] = e := rfl

theorem substPos_shift (σ : List (PosVar × PosExpr)) (k : Nat) (e : PosExpr) :
    (e.shift k).substPos σ = (e.substPos σ).shift k := by
  unfold substPos
  rw [baseVar_shift, delta_shift]
  cases σ.lookup e.baseVar with
  | none => rfl
  | some t => exact (shift_add e.delta k t).symm

end PosExpr

/-! ## Partial share substitution -/

inductive ReadPerm where
  | share (s : ShareExpr)
  | imm
deriving DecidableEq, Repr

inductive MemPerm where
  | uninit
  | read (p : ReadPerm)
deriving DecidableEq, Repr

inductive PoolMode where
  | rw
  | ro (sync : Bool := true)
deriving DecidableEq, Repr

inductive PackOwner (P : Type) where
  | own
  | ro (r : P)
deriving DecidableEq, Repr

namespace PackOwner

@[inline] def mapPool {P Q : Type} (f : P → Q) : PackOwner P → PackOwner Q
  | .own => .own
  | .ro r => .ro (f r)

end PackOwner

private def prependShare (e : ShareExpr) : Option (Option ShareExpr) → Option (Option ShareExpr)
  | none => none
  | some none => some (some e)
  | some (some r) => (e.add? r).map some

/-- Pass the finite substitution directly through the recursion. The outer
option records overflow, the inner option the absence of summands. -/
private def substShareTerms (σ : List (ShareVar × ShareExpr)) :
    List (ShareVar × PosDyadicCoeff) → Option (Option ShareExpr)
  | [] => some none
  | (v, c) :: ts =>
    match ShareExpr.scaleCoeff? c ((σ.lookup v).getD (.varExpr v)) with
    | none => none
    | some scaled => prependShare scaled (substShareTerms σ ts)

def substShare (σ : List (ShareVar × ShareExpr)) (e : ShareExpr) : Option ShareExpr :=
  let terms := substShareTerms σ e.terms
  match e.const with
  | none => terms >>= id
  | some d => prependShare (.constExpr d) terms >>= id

theorem substShare_eq (σ : List (ShareVar × ShareExpr)) (e : ShareExpr) :
    substShare σ e = e.subst (fun v => (σ.lookup v).getD (.varExpr v)) := by
  have ht (ts : List (ShareVar × PosDyadicCoeff)) :
      substShareTerms σ ts =
        ShareExpr.substTerms (fun v => (σ.lookup v).getD (.varExpr v)) ts := by
    induction ts with
    | nil => rfl
    | cons p ts ih =>
      obtain ⟨v, c⟩ := p
      unfold substShareTerms ShareExpr.substTerms
      rw [ih]
      cases ShareExpr.scaleCoeff? c ((σ.lookup v).getD (.varExpr v)) <;> rfl
  unfold substShare ShareExpr.subst
  rw [← ht]
  cases e.const with
  | none => rfl
  | some d =>
    cases substShareTerms σ e.terms with
    | none => rfl
    | some t =>
      cases t with
      | none => rfl
      | some r =>
        dsimp only [prependShare]
        cases (ShareExpr.constExpr d).add? r <;> rfl

theorem substShare_nil (e : ShareExpr) : substShare [] e = some e :=
  (substShare_eq [] e).trans (ShareExpr.subst_varExpr e)

namespace ReadPerm

@[inline] def mapShare (f : ShareExpr → Option ShareExpr) : ReadPerm → Option ReadPerm
  | .share e => (f e).map share
  | .imm => some .imm

def subst (σ : List (ShareVar × ShareExpr)) (p : ReadPerm) : Option ReadPerm :=
  p.mapShare (substShare σ)

theorem subst_nil (p : ReadPerm) : p.subst [] = some p := by
  cases p with
  | imm => rfl
  | share e => simp only [subst, mapShare, substShare_nil, Option.map_some]

theorem subst_comp (σ τ : List (ShareVar × ShareExpr)) (p : ReadPerm) :
    (p.subst σ >>= subst τ) = p.mapShare (fun e => substShare σ e >>= substShare τ) := by
  cases p with
  | imm => rfl
  | share e =>
    dsimp only [subst, mapShare]
    cases substShare σ e <;> rfl

end ReadPerm

namespace MemPerm

def isReadable : MemPerm → Bool
  | .read _ => true
  | .uninit => false

@[inline] def mapShare (f : ShareExpr → Option ShareExpr) : MemPerm → Option MemPerm
  | .uninit => some .uninit
  | .read p => (p.mapShare f).map read

def subst (σ : List (ShareVar × ShareExpr)) (p : MemPerm) : Option MemPerm :=
  p.mapShare (substShare σ)

theorem subst_nil (p : MemPerm) : p.subst [] = some p := by
  cases p with
  | uninit => rfl
  | read r => exact congrArg (Option.map read) (r.subst_nil)

/-- Compose partial substitutions on the share itself, preserving failure at either step. -/
theorem subst_comp (σ τ : List (ShareVar × ShareExpr)) (p : MemPerm) :
    (p.subst σ >>= subst τ) = p.mapShare (fun e => substShare σ e >>= substShare τ) := by
  cases p with
  | uninit => rfl
  | read r =>
    change ((r.subst σ).map read >>= subst τ) =
      (r.mapShare (fun e => substShare σ e >>= substShare τ)).map read
    rw [← ReadPerm.subst_comp]
    cases r.subst σ <;> rfl

end MemPerm

/-! ## Quantification and witnesses -/

structure NomQuant where
  cells : List CellVar := []
  pools : List PoolVar := []
  packs : List PackVar := []
  handles : List HandleVar := []
  pos : List PosVar := []
deriving DecidableEq, Repr

def NomQuant.isEmpty (q : NomQuant) : Bool :=
  q.cells.isEmpty && q.pools.isEmpty && q.packs.isEmpty && q.handles.isEmpty && q.pos.isEmpty

def NomQuant.append (q r : NomQuant) : NomQuant :=
  ⟨q.cells ++ r.cells, q.pools ++ r.pools, q.packs ++ r.packs,
   q.handles ++ r.handles, q.pos ++ r.pos⟩

def NomQuant.toNomSet (q : NomQuant) : NomMap (List Nat) :=
  ⟨q.cells, q.pools, [], q.packs, q.handles, []⟩

structure ExistsWits where
  cells : List (CellVar × CellVar) := []
  pools : List (PoolVar × PoolRef) := []
  packs : List (PackVar × PackVar) := []
  handles : List (HandleVar × HandleVar) := []
  pos : List (PosVar × PosExpr) := []
deriving DecidableEq, Repr

structure FuncQuant where
  forallNoms : NomMap (List Nat) := ⟨[], [], [], [], [], []⟩
  forallPos : List PosVar := []
  forallShares : List ShareVar := []
  existsQuant : NomQuant := {}
deriving DecidableEq, Repr

structure CallSubst where
  cells : List (CellVar × CellVar) := []
  pools : List (PoolVar × PoolRef) := []
  brands : List (BrandVar × BrandVar) := []
  packs : List (PackVar × PackVar) := []
  handles : List (HandleVar × HandleVar) := []
  pos : List (PosVar × PosExpr) := []
  shares : List (ShareVar × ShareExpr) := []
deriving DecidableEq, Repr

def ExistsWits.toCallSubst (w : ExistsWits) : CallSubst :=
  { cells := w.cells, pools := w.pools, packs := w.packs, handles := w.handles, pos := w.pos }

def ExistsWits.domain (w : ExistsWits) : NomQuant :=
  ⟨w.cells.map Prod.fst, w.pools.map Prod.fst, w.packs.map Prod.fst,
   w.handles.map Prod.fst, w.pos.map Prod.fst⟩

/-! ## Sort-indexed simultaneous substitution -/

/-- Only the pool column admits a constant in addition to names. -/
abbrev NomSort.Atom : NomSort → Type
  | .pool => PoolRef
  | .cell | .brand | .pack | .handle | .stack => Nat

def NomSort.var : (s : NomSort) → Nat → s.Atom
  | .pool, n => PoolRef.var n
  | .cell, n | .brand, n | .pack, n | .handle, n | .stack, n => n

def CallSubst.bindings (σ : CallSubst) : (s : NomSort) → List (Nat × s.Atom)
  | .cell => σ.cells
  | .pool => σ.pools
  | .brand => σ.brands
  | .pack => σ.packs
  | .handle => σ.handles
  | .stack => []

def CallSubst.substCell (σ : CallSubst) (c : CellVar) : CellVar :=
  (σ.cells.lookup c).getD c

def CallSubst.substBrand (σ : CallSubst) (b : BrandVar) : BrandVar :=
  (σ.brands.lookup b).getD b

def CallSubst.substPack (σ : CallSubst) (p : PackVar) : PackVar :=
  (σ.packs.lookup p).getD p

def CallSubst.substHandle (σ : CallSubst) (h : HandleVar) : HandleVar :=
  (σ.handles.lookup h).getD h

def CallSubst.substNom (σ : CallSubst) (s : NomSort) (n : Nat) : s.Atom :=
  ((σ.bindings s).lookup n).getD (s.var n)

theorem CallSubst.substNom_empty (s : NomSort) (n : Nat) :
    ({} : CallSubst).substNom s n = s.var n := by cases s <;> rfl

theorem CallSubst.substNom_stack (σ : CallSubst) (n : Nat) :
    σ.substNom .stack n = n := rfl

theorem CallSubst.substNom_pool (σ : CallSubst) (r : PoolVar) :
    σ.substNom .pool r = (PoolRef.var r).subst σ.pools := rfl

/-! ## Scope and freshness -/

structure NomScope where
  noms : NomMap (List Nat) := ⟨[], [], [], [], [], []⟩
  pos : List PosVar := []
  shares : List ShareVar := []
  stackCells : List CellVar := []
deriving DecidableEq, Repr

/-- Stack names are minted at frame entry, never by a universal binder. -/
def FuncQuant.scope? (q : FuncQuant) : Option NomScope :=
  if q.forallNoms.stack.isEmpty then
    some { noms := q.forallNoms, pos := q.forallPos, shares := q.forallShares }
  else none

namespace NomScope

def memNom (Γ : NomScope) (s : NomSort) (n : Nat) : Bool :=
  (Γ.noms.get s).contains n

def addNom (Γ : NomScope) (s : NomSort) (n : Nat) : NomScope :=
  { Γ with noms := Γ.noms.modify s (n :: ·) }

def freshNom (Γ : NomScope) (s : NomSort) (n : Nat) : Bool :=
  !Γ.memNom s n

theorem memNom_add_same (Γ : NomScope) (s : NomSort) (n : Nat) :
    (Γ.addNom s n).memNom s n = true := by
  dsimp only [memNom, addNom, NomMap.modify, List.contains]
  rw [NomMap.get_set_same, List.elem_cons, nat_beq_self]

theorem memNom_add_other (Γ : NomScope) {s t : NomSort} {n m : Nat}
    (h : t ≠ s ∨ m ≠ n) : (Γ.addNom s n).memNom t m = Γ.memNom t m := by
  dsimp only [memNom, addNom, NomMap.modify, List.contains]
  by_cases ht : t = s
  · subst t
    have hne := h.resolve_left (fun hn => hn rfl)
    rw [NomMap.get_set_same, List.elem_cons]
    cases he : (m == n) with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp he) hne
  · rw [NomMap.get_set_other _ _ ht]

theorem freshNom_add_same (Γ : NomScope) (s : NomSort) (n : Nat) :
    (Γ.addNom s n).freshNom s n = false := by
  unfold freshNom
  rw [memNom_add_same]
  rfl

theorem freshNom_add_other (Γ : NomScope) {s t : NomSort} {n m : Nat}
    (h : t ≠ s ∨ m ≠ n) : (Γ.addNom s n).freshNom t m = Γ.freshNom t m :=
  congrArg Bool.not (Γ.memNom_add_other h)

def closedPoolRef (Γ : NomScope) : PoolRef → Bool
  | .static => true
  | .var r => Γ.memNom .pool r

def closedPosExpr (Γ : NomScope) (e : PosExpr) : Bool :=
  Γ.pos.contains e.baseVar

def closedAtom (Γ : NomScope) : (s : NomSort) → s.Atom → Bool
  | .pool, p => Γ.closedPoolRef p
  | .cell, n => Γ.memNom .cell n
  | .brand, n => Γ.memNom .brand n
  | .pack, n => Γ.memNom .pack n
  | .handle, n => Γ.memNom .handle n
  | .stack, n => Γ.memNom .stack n

theorem closedAtom_var (Γ : NomScope) (s : NomSort) (n : Nat) :
    Γ.closedAtom s (s.var n) = Γ.memNom s n := by cases s <;> rfl

/-- Check the images in the caller's scope. Keys belong to the callee.
This includes brand arguments captured in a thread handle. -/
def closedCallSubst (Γ : NomScope) (σ : CallSubst) : Bool :=
  (σ.cells.all (fun kv => Γ.memNom .cell kv.2) &&
   σ.pools.all (fun kv => Γ.closedPoolRef kv.2) &&
   σ.brands.all (fun kv => Γ.memNom .brand kv.2) &&
   σ.packs.all (fun kv => Γ.memNom .pack kv.2) &&
   σ.handles.all (fun kv => Γ.memNom .handle kv.2)) &&
  σ.pos.all (fun kv => Γ.closedPosExpr kv.2) &&
  σ.shares.all (fun kv => kv.2.varsIn Γ.shares)

def closedExistsWits (Γ : NomScope) (w : ExistsWits) : Bool :=
  Γ.closedCallSubst w.toCallSubst

private theorem all_lookup {α : Type} {p : α → Bool} {xs : List (Nat × α)} {n : Nat} {x : α}
    (h : xs.all (fun kv => p kv.2) = true) (hx : xs.lookup n = some x) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons kv xs ih =>
    obtain ⟨hk, ht⟩ := (Bool.and_eq_true _ _).mp h
    dsimp only [List.lookup] at hx
    split at hx
    · cases hx
      exact hk
    · exact ih ht hx

theorem closed_substNom {Γ : NomScope} {σ : CallSubst} (h : Γ.closedCallSubst σ = true)
    (s : NomSort) (n : Nat) (hn : Γ.memNom s n = true ∨ ((σ.bindings s).lookup n).isSome) :
    Γ.closedAtom s (σ.substNom s n) = true := by
  unfold closedCallSubst at h
  have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
  have h4 := (Bool.and_eq_true _ _).mp h1
  have h3 := (Bool.and_eq_true _ _).mp h4.1
  have h2 := (Bool.and_eq_true _ _).mp h3.1
  have h0 := (Bool.and_eq_true _ _).mp h2.1
  unfold CallSubst.substNom
  cases he : (σ.bindings s).lookup n with
  | none =>
    rw [he] at hn
    exact (Γ.closedAtom_var s n).trans (hn.resolve_right (by intro h'; cases h'))
  | some x =>
    cases s with
    | cell => exact all_lookup (p := Γ.memNom .cell) h0.1 he
    | pool => exact all_lookup (p := Γ.closedPoolRef) h0.2 he
    | brand => exact all_lookup (p := Γ.memNom .brand) h2.2 he
    | pack => exact all_lookup (p := Γ.memNom .pack) h3.2 he
    | handle => exact all_lookup (p := Γ.memNom .handle) h4.2 he
    | stack => cases he

theorem closed_substPos {Γ : NomScope} {σ : CallSubst} (h : Γ.closedCallSubst σ = true)
    {e : PosExpr} (he : Γ.closedPosExpr e = true ∨ (σ.pos.lookup e.baseVar).isSome) :
    Γ.closedPosExpr (e.substPos σ.pos) = true := by
  unfold closedCallSubst at h
  have hall := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
  unfold PosExpr.substPos
  cases hl : σ.pos.lookup e.baseVar with
  | none =>
    rw [hl] at he
    exact he.resolve_right (by intro h'; cases h')
  | some t =>
    dsimp only [closedPosExpr]
    rw [PosExpr.baseVar_shift]
    exact all_lookup (p := Γ.closedPosExpr) hall hl

end NomScope

/-! ## Finite runtime instantiation -/

structure Inst where
  noms : NomMap (SortedMap Nat Nat) := ⟨.empty, .empty, .empty, .empty, .empty, .empty⟩
  pos : SortedMap PosVar Nat := .empty
  shares : SortedMap ShareVar PosDyadic := .empty
deriving DecidableEq, Repr

namespace Inst

def evalNom (i : Inst) (s : NomSort) (n : Nat) : Option Nat :=
  (i.noms.get s).find? n

def setNom (i : Inst) (s : NomSort) (n v : Nat) : Inst :=
  { i with noms := i.noms.modify s (fun m => m.insert n v) }

theorem evalNom_set_same (i : Inst) (s : NomSort) (n v : Nat) :
    (i.setNom s n v).evalNom s n = some v := by
  dsimp only [evalNom, setNom, NomMap.modify]
  rw [NomMap.get_set_same, SortedMap.find?_insert_same]

theorem evalNom_set_other (i : Inst) {s t : NomSort} {n m : Nat} (v : Nat)
    (h : t ≠ s ∨ m ≠ n) : (i.setNom s n v).evalNom t m = i.evalNom t m := by
  dsimp only [evalNom, setNom, NomMap.modify]
  by_cases ht : t = s
  · subst t
    rw [NomMap.get_set_same, SortedMap.find?_insert_ne _ _ (h.resolve_left (fun hn => hn rfl))]
  · rw [NomMap.get_set_other _ _ ht]

/-- Decode pool keys so `0` binds to `.static` and `n + 1` binds to dynamic pool `n`. -/
def evalPoolRef (i : Inst) : PoolRef → Option PoolRef
  | .static => some .static
  | .var r =>
    match i.evalNom .pool r with
    | none => none
    | some 0 => some .static
    | some (n + 1) => some (.var n)

def evalAtom (i : Inst) : (s : NomSort) → s.Atom → Option s.Atom
  | .pool, p => i.evalPoolRef p
  | .cell, n => i.evalNom .cell n
  | .brand, n => i.evalNom .brand n
  | .pack, n => i.evalNom .pack n
  | .handle, n => i.evalNom .handle n
  | .stack, n => i.evalNom .stack n

def evalPos (i : Inst) (e : PosExpr) : Option Nat :=
  match i.pos.find? e.baseVar with
  | none => none
  | some n => some (n + e.delta)

theorem evalPos_shift (i : Inst) (e : PosExpr) (k : Nat) :
    i.evalPos (e.shift k) = (i.evalPos e).map (· + k) := by
  unfold evalPos
  rw [PosExpr.baseVar_shift, PosExpr.delta_shift]
  cases i.pos.find? e.baseVar with
  | none => rfl
  | some n => exact congrArg some (Nat.add_assoc n e.delta k).symm

/-- The outer option detects missing bindings. The inner option is the PCM's
empty sum. Check the unit bound only after adding the constant. -/
private def evalTerms (i : Inst) : List (ShareVar × PosDyadicCoeff) →
    Option (Option PosDyadicCoeff)
  | [] => some none
  | (v, c) :: ts =>
    match i.shares.find? v, i.evalTerms ts with
    | some d, some rest => some (ShareExpr.addOptCoeff (some (c.mul d.toCoeff)) rest)
    | _, _ => none

def evalShare (i : Inst) (e : ShareExpr) : Option PosDyadic :=
  match i.evalTerms e.terms with
  | none => none
  | some terms =>
    ShareExpr.addOptCoeff (e.const.map PosDyadic.toCoeff) terms >>= PosDyadic.ofCoeff?

private theorem evalTerms_eq (i : Inst) (env : ShareVar → PosDyadic)
    (ts : List (ShareVar × PosDyadicCoeff))
    (h : ∀ v, ts.any (fun p => decide (p.1 = v)) = true → i.shares.find? v = some (env v)) :
    i.evalTerms ts = some (ShareExpr.evalTerms ts env) := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨v, c⟩ := p
    have hv := h v (by unfold List.any; simp only [decide_true, Bool.true_or])
    have ht := ih (fun u hu => h u (by unfold List.any; rw [hu, Bool.or_true]))
    unfold evalTerms
    rw [hv, ht]
    rfl

theorem evalShare_eq (i : Inst) (e : ShareExpr) (env : ShareVar → PosDyadic)
    (h : ∀ v, e.mentions v = true → i.shares.find? v = some (env v)) :
    i.evalShare e = e.eval env := by
  unfold evalShare
  rw [evalTerms_eq i env _ h]
  rfl

end Inst

/-- Agreement concerns just the names visible in the scope. It does not
require structural equality of the maps or prescribe bindings for fresh names. -/
structure InstStable (Γ : NomScope) (i j : Inst) : Prop where
  noms : ∀ s n, Γ.memNom s n = true → i.evalNom s n = j.evalNom s n
  pos : ∀ p, Γ.pos.contains p = true → i.pos.find? p = j.pos.find? p
  shares : ∀ v, v ∈ Γ.shares → i.shares.find? v = j.shares.find? v

namespace InstStable

variable {Γ : NomScope} {i j k : Inst}

theorem refl (Γ : NomScope) (i : Inst) : InstStable Γ i i :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem symm (h : InstStable Γ i j) : InstStable Γ j i :=
  ⟨fun s n hn => (h.noms s n hn).symm, fun p hp => (h.pos p hp).symm,
   fun v hv => (h.shares v hv).symm⟩

theorem trans (h : InstStable Γ i j) (h' : InstStable Γ j k) : InstStable Γ i k :=
  ⟨fun s n hn => (h.noms s n hn).trans (h'.noms s n hn),
   fun p hp => (h.pos p hp).trans (h'.pos p hp),
   fun v hv => (h.shares v hv).trans (h'.shares v hv)⟩

theorem set_fresh (i : Inst) {s : NomSort} {n : Nat} (v : Nat)
    (hf : Γ.freshNom s n = true) : InstStable Γ i (i.setNom s n v) := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro t m hm
  apply Eq.symm
  apply Inst.evalNom_set_other
  by_cases ht : t = s
  · subst t
    right
    intro he
    subst m
    unfold NomScope.freshNom at hf
    rw [hm] at hf
    cases hf
  · exact .inl ht

theorem extend (h : InstStable Γ i j) (s : NomSort) (n v : Nat) :
    InstStable (Γ.addNom s n) (i.setNom s n v) (j.setNom s n v) := by
  refine ⟨?_, h.pos, h.shares⟩
  intro t m hm
  by_cases same : t = s ∧ m = n
  · obtain ⟨rfl, rfl⟩ := same
    rw [Inst.evalNom_set_same, Inst.evalNom_set_same]
  · have he : t ≠ s ∨ m ≠ n := by
      by_cases ht : t = s
      · exact .inr (fun hn => same ⟨ht, hn⟩)
      · exact .inl ht
    rw [Inst.evalNom_set_other _ _ he, Inst.evalNom_set_other _ _ he]
    rw [NomScope.memNom_add_other _ he] at hm
    exact h.noms t m hm

theorem evalPoolRef (h : InstStable Γ i j) {p : PoolRef} (hp : Γ.closedPoolRef p = true) :
    i.evalPoolRef p = j.evalPoolRef p := by
  cases p with
  | static => rfl
  | var r =>
    dsimp only [Inst.evalPoolRef]
    rw [h.noms .pool r hp]

theorem evalAtom (h : InstStable Γ i j) (s : NomSort) (a : s.Atom)
    (ha : Γ.closedAtom s a = true) : i.evalAtom s a = j.evalAtom s a := by
  cases s <;> first | exact h.evalPoolRef ha | exact h.noms _ _ ha

theorem substNom (h : InstStable Γ i j) {σ : CallSubst} (hσ : Γ.closedCallSubst σ = true)
    (s : NomSort) (n : Nat) (hn : Γ.memNom s n = true ∨ ((σ.bindings s).lookup n).isSome) :
    i.evalAtom s (σ.substNom s n) = j.evalAtom s (σ.substNom s n) :=
  h.evalAtom s _ (NomScope.closed_substNom hσ s n hn)

theorem evalPos (h : InstStable Γ i j) {e : PosExpr} (he : Γ.closedPosExpr e = true) :
    i.evalPos e = j.evalPos e := by
  unfold Inst.evalPos
  rw [h.pos e.baseVar he]

private theorem evalTerms (h : InstStable Γ i j) (ts : List (ShareVar × PosDyadicCoeff))
    (ht : ∀ v, ts.any (fun p => decide (p.1 = v)) = true → v ∈ Γ.shares) :
    i.evalTerms ts = j.evalTerms ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨v, c⟩ := p
    have hv := ht v (by unfold List.any; simp only [decide_true, Bool.true_or])
    have hr := ih (fun u hu => ht u (by unfold List.any; rw [hu, Bool.or_true]))
    unfold Inst.evalTerms
    rw [h.shares v hv, hr]

theorem evalShare (h : InstStable Γ i j) {e : ShareExpr} (he : e.varsIn Γ.shares = true) :
    i.evalShare e = j.evalShare e := by
  unfold Inst.evalShare
  rw [h.evalTerms e.terms (fun _ hm => ShareExpr.mem_of_varsIn he hm)]

end InstStable

end LambekSpec
