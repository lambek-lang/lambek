import LambekSpec.Base
import LambekSpec.PCM
import LambekSpec.Index
import LambekSpec.Syntax
import LambekSpec.Verify
import LambekSpec.PackSemantics
import LambekSpec.ConcMemory
import LambekSpec.ConcMachine
import LambekSpec.VerifyProps

namespace LambekSpec
open Verify

theorem ElemTy.align?_of_isAlign1 {ww : WordWidth} {P : Type} {ty : ElemTy P} {schema : Schema}
    (h : ty.isAlign1 = true) : ty.align? ww schema = some 1 := by
  cases ty <;> try contradiction
  rename_i rep a
  cases a
  · cases rep <;> try contradiction
    rename_i w
    cases w <;> first | rfl | contradiction
  · rfl

theorem Prog.poolCast_align1 {ty r len d n arms}
    (h : Prog.uses .addr (.branch (.brPoolCastPod ty r len d n) arms) = false) :
    ty.isAlign1 = true := by
  change (!ty.isAlign1 || Prog.usesArms .addr arms) = false at h
  have no := (Bool.or_eq_false_iff.mp h).1
  cases eq : ty.isAlign1 <;> rw [eq] at no <;> first | rfl | contradiction

/-! Concurrent worlds. The table excludes the permanent static pool. Byte tickets
are counted independently of the typed descriptions used by readers. -/

def worldProduct : List WorldPerm → Option WorldPerm
  | [] => some .empty
  | w :: ws => (worldProduct ws).bind (PCM.op w)

structure PoolSlice extends ByteRange where
  ty : ElemTy Nat
  initView : View

abbrev RwSlice := PoolSlice

/-- Single deposited linear (`!isCopy`) element inside a `.ro` pool, tracking its
disjoint byte range, frozen hidden world, and deposit timestamp view. -/
structure RoOwnedElem where
  range : ByteRange
  world : WorldPerm
  initView : View

structure PoolEntry where
  mode : PoolMode
  alive : Bool := true
  lastWriteView : View := .empty
  rwBytes : WorldPerm := .empty
  rwSlices : List RwSlice := []
  roOuter : WorldPerm := .empty
  roOwned : List RoOwnedElem := []
  frozenCaps : List Nat := []

abbrev PoolTable := SortedMap Nat PoolEntry

def PoolEntry.worlds (pe : PoolEntry) : List WorldPerm :=
  match pe.mode with
  | .rw => [pe.rwBytes]
  | .ro _ => pe.roOuter :: pe.roOwned.map RoOwnedElem.world

def PoolTable.totalWorld (pools : PoolTable) : Option WorldPerm :=
  worldProduct (pools.entries.flatMap fun x => x.2.worlds)

def PoolLive (pools : PoolTable) (pid : Nat) : Prop :=
  pid = 0 ∨ ∃ pe, pools.find? pid = some pe ∧ pe.alive = true

def PoolModeAt (pools : PoolTable) (pid : Nat) (mode : PoolMode) : Prop :=
  (pid = 0 ∧ mode = .ro true) ∨ ∃ pe, pools.find? pid = some pe ∧ pe.mode = mode

inductive PoolDominates (pools : PoolTable) : Nat → Nat → Prop where
  | refl (pid) : PoolDominates pools pid pid
  | static {pid sync} : PoolModeAt pools pid (.ro sync) → PoolDominates pools pid 0
  | frozen {pid inner pe sync} :
      pools.find? pid = some pe → pe.mode = .ro sync → inner ∈ pe.frozenCaps →
      PoolDominates pools pid inner
  | trans {i j k} : PoolDominates pools i j → PoolDominates pools j k → PoolDominates pools i k

def ListMatches {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a::as, b::bs => R a b ∧ ListMatches R as bs
  | _, _ => False

def DomPools (pools : PoolTable) (qs es : List Nat) : Prop :=
  ListMatches (PoolDominates pools) qs es

theorem DomPools.refl (pools : PoolTable) : ∀ qs, DomPools pools qs qs
  | [] => True.intro
  | q :: qs => ⟨.refl q, DomPools.refl pools qs⟩

theorem DomPools.trans {pools : PoolTable} {a b c : List Nat}
    (ab : DomPools pools a b) (bc : DomPools pools b c) : DomPools pools a c := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> first | exact True.intro | exact bc | cases ab | cases bc
  | cons x xs ih =>
    cases b with
    | nil => cases ab
    | cons y ys =>
      cases c with
      | nil => cases bc
      | cons z zs => exact ⟨.trans ab.1 bc.1, ih ab.2 bc.2⟩

theorem DomPools.mono {pools pools' : PoolTable}
    (step : ∀ a b, PoolDominates pools a b → PoolDominates pools' a b) {qs es}
    (h : DomPools pools qs es) : DomPools pools' qs es := by
  induction qs generalizing es with
  | nil => cases es <;> exact h
  | cons q qs ih =>
    cases es with
    | nil => cases h
    | cons e es => exact ⟨step q e h.1, ih h.2⟩

def DomLogRef (pools : PoolTable) (log : PackLog) (i : Inst) (pid : PackId)
    (ps : List PoolRef) (v : PackVar) (e : PackEntry) : Prop :=
  ∃ k qs, i.evalNom .pack v = some k ∧ listGet log k = some e ∧
    e.pid = pid ∧ ps.mapM i.poolId = some qs ∧ DomPools pools qs e.pools

theorem LogRef.toDom {pools log i pid ps v e} (r : LogRef log i pid ps v e) :
    DomLogRef pools log i pid ps v e := by
  obtain ⟨k,hk,get,eqp,eqs⟩ := r
  exact ⟨k,e.pools,hk,get,eqp,eqs,DomPools.refl pools e.pools⟩

theorem DomLogRef.mono_log {pools l m i pid ps v e} (r : DomLogRef pools l i pid ps v e)
    (ext : PackLogExt l m) : DomLogRef pools m i pid ps v e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  exact ⟨k,qs,hk,ext.lookup get,eqp,eqs,dom⟩

theorem DomLogRef.mono_pools {pools pools' log i pid ps v e}
    (r : DomLogRef pools log i pid ps v e)
    (step : ∀ a b, PoolDominates pools a b → PoolDominates pools' a b) :
    DomLogRef pools' log i pid ps v e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  exact ⟨k,qs,hk,get,eqp,eqs,dom.mono step⟩

/-- Exact pool parameter agreement for packages (`Verify.roArmTypes` preserves
invariant type/pack parameters via `exactP` and only widens covariant outer
read-only owners). Keeping the view-indexed wrapper preserves downstream
lemma signatures while exposing exact equality `DomPoolsAt.eq`. -/
def PoolDomAt (_pools : PoolTable) (_v : View) (a b : Nat) : Prop :=
  a = b

theorem PoolDomAt.refl (pools : PoolTable) (v : View) (a : Nat) : PoolDomAt pools v a a :=
  rfl

theorem PoolDomAt.mono_view {pools v v' a b} (h : PoolDomAt pools v a b) (_le : v.le v') :
    PoolDomAt pools v' a b :=
  h

def DomPoolsAt (pools : PoolTable) (v : View) (qs es : List Nat) : Prop :=
  ListMatches (PoolDomAt pools v) qs es

theorem DomPoolsAt.refl (pools : PoolTable) (v : View) : ∀ qs, DomPoolsAt pools v qs qs
  | [] => True.intro
  | q :: qs => ⟨PoolDomAt.refl pools v q, DomPoolsAt.refl pools v qs⟩

theorem DomPoolsAt.eq {pools v qs es} (h : DomPoolsAt pools v qs es) : qs = es := by
  induction qs generalizing es with
  | nil => cases es with | nil => rfl | cons _ _ => cases h
  | cons q qs ih =>
    cases es with
    | nil => cases h
    | cons e es => rw [h.1, ih h.2]

theorem DomPoolsAt.toDom {pools v qs es} (h : DomPoolsAt pools v qs es) :
    DomPools pools qs es := by
  rw [h.eq]; exact DomPools.refl pools es

theorem DomPoolsAt.mono_view {pools v v' qs es} (h : DomPoolsAt pools v qs es) (_le : v.le v') :
    DomPoolsAt pools v' qs es :=
  h

theorem DomPoolsAt.mono_pools {pools pools' v qs es} (h : DomPoolsAt pools v qs es)
    (_step : ∀ a b, PoolDominates pools a b → PoolDominates pools' a b)
    (_rwOk : ∀ a b pe, PoolDominates pools a b → a ≠ b → PoolLive pools' a →
      pools'.find? b = some pe → pe.mode = .rw →
      ∃ pe0, pools.find? b = some pe0 ∧ pe0.mode = .rw ∧ PoolLive pools a ∧
        pe.lastWriteView.le pe0.lastWriteView) :
    DomPoolsAt pools' v qs es :=
  h

def DomLogRefAt (pools : PoolTable) (v : View) (log : PackLog) (i : Inst) (pid : PackId)
    (ps : List PoolRef) (pv : PackVar) (e : PackEntry) : Prop :=
  ∃ k qs, i.evalNom .pack pv = some k ∧ listGet log k = some e ∧
    e.pid = pid ∧ ps.mapM i.poolId = some qs ∧ DomPoolsAt pools v qs e.pools

theorem DomLogRefAt.toLogRef {pools v log i pid ps pv e}
    (r : DomLogRefAt pools v log i pid ps pv e) : LogRef log i pid ps pv e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  rw [dom.eq] at eqs
  exact ⟨k,hk,get,eqp,eqs⟩

theorem DomLogRefAt.toDom {pools v log i pid ps pv e}
    (r : DomLogRefAt pools v log i pid ps pv e) : DomLogRef pools log i pid ps pv e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  exact ⟨k,qs,hk,get,eqp,eqs,dom.toDom⟩

theorem LogRef.toDomAt {pools v log i pid ps pv e} (r : LogRef log i pid ps pv e) :
    DomLogRefAt pools v log i pid ps pv e := by
  obtain ⟨k,hk,get,eqp,eqs⟩ := r
  exact ⟨k,e.pools,hk,get,eqp,eqs,DomPoolsAt.refl pools v e.pools⟩

theorem DomLogRefAt.mono_view {pools v v' log i pid ps pv e}
    (r : DomLogRefAt pools v log i pid ps pv e) (le : v.le v') :
    DomLogRefAt pools v' log i pid ps pv e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  exact ⟨k,qs,hk,get,eqp,eqs,dom.mono_view le⟩

theorem DomLogRefAt.mono_log {pools v l m i pid ps pv e}
    (r : DomLogRefAt pools v l i pid ps pv e) (ext : PackLogExt l m) :
    DomLogRefAt pools v m i pid ps pv e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  exact ⟨k,qs,hk,ext.lookup get,eqp,eqs,dom⟩

theorem DomLogRefAt.mono_pools {pools pools' v log i pid ps pv e}
    (r : DomLogRefAt pools v log i pid ps pv e)
    (step : ∀ a b, PoolDominates pools a b → PoolDominates pools' a b)
    (rwOk : ∀ a b pe, PoolDominates pools a b → a ≠ b → PoolLive pools' a →
      pools'.find? b = some pe → pe.mode = .rw →
      ∃ pe0, pools.find? b = some pe0 ∧ pe0.mode = .rw ∧ PoolLive pools a ∧
        pe.lastWriteView.le pe0.lastWriteView) :
    DomLogRefAt pools' v log i pid ps pv e := by
  obtain ⟨k,qs,hk,get,eqp,eqs,dom⟩ := r
  exact ⟨k,qs,hk,get,eqp,eqs,dom.mono_pools step rwOk⟩

/-- Concurrent value satisfaction allowing read-only pool-dominance subsumption
(`DomLogRef`) on pack parameters produced by `Verify.roArmTypes`. -/
def ConcValSat (p : Prog) (h : RawHeap) (pools : PoolTable) (log : PackLog) (i : Inst) :
    V → RawVal → Prop
  | .packTag k ps v _, .word n => ∃ e, DomLogRef pools log i k ps v e ∧ e.armIdx = n.toNat ∧ n.toNat < p.wordWidth.maxAddr
  | .packSlot k ps v j _ _, x => ∃ e, DomLogRef pools log i k ps v e ∧ listGet e.slotVals j = some x
  | t, x => ValSat p h log i t x

theorem ValSat.toConc {p h pools log i t x} (sat : ValSat p h log i t x) :
    ConcValSat p h pools log i t x := by
  cases t with
  | packTag _ _ _ _ =>
    cases x with
    | word _ => obtain ⟨e,r,eq⟩ := sat; exact ⟨e,r.toDom,eq⟩
    | _ => exact sat
  | packSlot _ _ _ _ _ _ => obtain ⟨e,r,eq⟩ := sat; exact ⟨e,r.toDom,eq⟩
  | _ => exact sat

theorem ConcValSat.mono_log {p h pools l m i t x} (sat : ConcValSat p h pools l i t x)
    (ext : PackLogExt l m) : ConcValSat p h pools m i t x := by
  cases t with
  | bits b => cases b <;> cases x <;> exact sat
  | packTag _ _ _ _ =>
    cases x with
    | word _ => obtain ⟨e,r,eq⟩ := sat; exact ⟨e,r.mono_log ext,eq⟩
    | _ => exact sat
  | packSlot _ _ _ _ _ _ => obtain ⟨e,r,eq⟩ := sat; exact ⟨e,r.mono_log ext,eq⟩
  | _ => cases x <;> exact sat

theorem ConcValSat.mono_pools {p h pools pools' log i t x}
    (sat : ConcValSat p h pools log i t x)
    (step : ∀ a b, PoolDominates pools a b → PoolDominates pools' a b) :
    ConcValSat p h pools' log i t x := by
  cases t with
  | packTag _ _ _ _ =>
    cases x with
    | word _ => obtain ⟨e,r,eq⟩ := sat; exact ⟨e,r.mono_pools step,eq⟩
    | _ => exact sat
  | packSlot _ _ _ _ _ _ => obtain ⟨e,r,eq⟩ := sat; exact ⟨e,r.mono_pools step,eq⟩
  | _ => exact sat

inductive ConcPayloadSat (p : Prog) (h : RawHeap) (pools : PoolTable) (log : PackLog) (i : Inst) :
    List V → List RawVal → Prop where
  | nil : ConcPayloadSat p h pools log i [] []
  | pad {xs} : ConcPayloadSat p h pools log i [] xs → ConcPayloadSat p h pools log i [] (.word 0 :: xs)
  | cons {t ts x xs} : ConcValSat p h pools log i t x → ConcPayloadSat p h pools log i ts xs →
      ConcPayloadSat p h pools log i (t :: ts) (x :: xs)

theorem PayloadSat.toConc {p h pools log i ts xs} (sat : PayloadSat p h log i ts xs) :
    ConcPayloadSat p h pools log i ts xs := by
  induction sat with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons hd.toConc ih

theorem ConcPayloadSat.mono_pools {p h pools pools' log i ts xs}
    (sat : ConcPayloadSat p h pools log i ts xs)
    (step : ∀ a b, PoolDominates pools a b → PoolDominates pools' a b) :
    ConcPayloadSat p h pools' log i ts xs := by
  induction sat with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (hd.mono_pools step) ih

structure ConcEntrySat (p : Prog) (h : RawHeap) (pools : PoolTable) (log : PackLog)
    (e : PackEntry) (pd : PackDecl) (a : PackArm) : Prop extends EntryShape p e pd a where
  payload : ∃ past, PackLogExt past log ∧
    ConcPayloadSat p h pools past e.armInst (a.valTypes.map (ValTy.mapPool e.ref)) e.slotVals ∧
    ∀ t, t ∈ a.zeroValWits → ConcValSat p h pools past e.armInst (t.mapPool e.ref) .zeroSlot

theorem EntrySat.toConc {p h pools log e pd a} (sat : EntrySat p h log e pd a) :
    ConcEntrySat p h pools log e pd a := by
  obtain ⟨past,le,pl,zw⟩ := sat.payload
  exact ⟨sat.toEntryShape, past, le, pl.toConc, fun t m => (zw t m).toConc⟩

theorem ConcEntrySat.mono_log {p h pools l m e pd a} (sat : ConcEntrySat p h pools l e pd a)
    (ext : PackLogExt l m) : ConcEntrySat p h pools m e pd a := by
  obtain ⟨past,le,hp⟩ := sat.payload
  exact ⟨sat.toEntryShape, past, packLogExt_trans le ext, hp⟩

theorem ConcEntrySat.mono_pools {p h pools pools' log e pd a}
    (sat : ConcEntrySat p h pools log e pd a)
    (step : ∀ x y, PoolDominates pools x y → PoolDominates pools' x y) :
    ConcEntrySat p h pools' log e pd a := by
  obtain ⟨past,le,pl,zw⟩ := sat.payload
  exact ⟨sat.toEntryShape, past, le, pl.mono_pools step, fun t m => (zw t m).mono_pools step⟩

inductive ConcPackLogWf (p : Prog) (pools : PoolTable) : PackLog → Prop where
  | nil : ConcPackLogWf p pools []
  | append {l e pd a h} :
      ConcPackLogWf p pools l → ConcEntrySat p h pools l e pd a →
      ConcPackLogWf p pools (l ++ [e])

theorem PackLogWf.toConc {p pools log} (wf : PackLogWf p log) :
    ConcPackLogWf p pools log := by
  induction wf with
  | nil => exact .nil
  | append _ sat _ ih => exact .append ih sat.toConc

theorem ConcPackLogWf.mono_pools {p pools pools' log} (wf : ConcPackLogWf p pools log)
    (step : ∀ x y, PoolDominates pools x y → PoolDominates pools' x y) :
    ConcPackLogWf p pools' log := by
  induction wf with
  | nil => exact .nil
  | append _ sat ih => exact .append ih (sat.mono_pools step)

def PoolSlice.Covers (r : PoolSlice) (l off : Nat) :=
  r.loc = l ∧ r.lo ≤ off ∧ off < r.hi

def PoolEntry.Tickets (pid : Nat) (pe : PoolEntry) (global : WorldPerm) : Prop :=
  match pe.mode with
  | .rw =>
    (∀ k, pe.rwBytes.lookup k ≠ .empty →
      ∃ l i, k = .slot l i ∧ pe.rwBytes.lookup k = .share .one) ∧
    ∀ l i, global.lookup (.reclaim pid l i) =
      if pe.rwBytes.lookup (.slot l i) = .empty then .empty else .uninit
  | .ro _ =>
    (∀ k, pe.roOuter.lookup k ≠ .empty →
      ∃ l i, k = .slot l i ∧ (pe.roOuter.lookup k).isReadable = true) ∧
    ∀ l i, global.lookup (.reclaim pid l i) = pe.roOuter.lookup (.slot l i)

def PoolEntry.Writes (pe : PoolEntry) (h : ViewHeap) : Prop :=
  pe.lastWriteView.le h.maxView ∧ (pe.alive = true →
    ∀ r ∈ pe.rwSlices, ∀ l off, r.Covers l off → pe.rwBytes.lookup (.slot l off) = .share .one →
      h.maxTs l off ≤ (pe.lastWriteView.join r.initView).get (l,off))

structure AtomicObjectEntry where
  loc : Loc
  phase : AtomicPhase
  ty : AtomicTy Nat
  elem : ElemTy Nat

abbrev AtomicTable := SortedMap Nat AtomicObjectEntry

/-- A frozen payload is a PCM factor of the loans retained by a live
read-only pool. Dominance accounts for capabilities inside other loans. -/
def FrozenWorld (pools : PoolTable) (pid : Nat) (w : WorldPerm) : Prop :=
  ∃ q pe sync total rest, PoolDominates pools pid q ∧ pools.find? q = some pe ∧
    pe.alive = true ∧ pe.mode = .ro sync ∧ worldProduct pe.worlds = some total ∧
    PCM.op w rest = some total

/-- Timestamp coverage on a byte range. Every byte in `[r.lo, r.hi)` has
caught up to `h.maxTs`, so `readBytesAtView v` agrees with `raw.readBytes`
on every subrange (whether initialized leaf/discriminant or padding). -/
structure RangeVisible (h : ViewHeap) (r : ByteRange) (v : View) : Prop where
  caught : ∀ k, r.lo ≤ k → k < r.hi → h.maxTs r.loc k ≤ v.get (r.loc,k)

theorem RangeVisible.mono {h r v v'} (seen : RangeVisible h r v) (le : v.le v') :
    RangeVisible h r v' :=
  ⟨fun k lo hi => Nat.le_trans (seen.caught k lo hi) (le (r.loc,k))⟩

theorem RangeVisible.read {ww : WordWidth} {h r v} (seen : RangeVisible h r v) (ok : h.Consistent ww)
    {off n} (lo : r.lo ≤ off) (hi : off + n ≤ r.hi) :
    h.readBytesAtView v r.loc off n = h.raw.readBytes r.loc off n :=
  ViewHeap.readBytesAtView_of_caughtUp ok fun k a b =>
    seen.caught k (Nat.le_trans lo a) (Nat.lt_of_lt_of_le b hi)

theorem RangeVisible.read_byte {ww : WordWidth} {h r v} (seen : RangeVisible h r v) (ok : h.Consistent ww)
    {k} (lo : r.lo ≤ k) (hi : k < r.hi) :
    ∃ wts, wts ≤ v.get (r.loc,k) ∧ h.maxTs r.loc k ≤ v.get (r.loc,k) ∧
      h.readBytesAtView v r.loc k 1 = h.raw.readBytes r.loc k 1 :=
  ⟨h.maxTs r.loc k,seen.caught k lo hi,seen.caught k lo hi,seen.read ok lo hi⟩

/-- Timestamp coverage on every readable or uninitialized byte slot in a world.
Used by read-only pool backing and frozen packages to track transitive hidden
cell visibility at a reader's view without requiring heap consistency. -/
def WorldVisible (h : ViewHeap) (w : WorldPerm) (v : View) : Prop :=
  ∀ l off, ((w.lookup (.slot l off)).isReadable = true ∨ w.lookup (.slot l off) = .uninit) →
    h.maxTs l off ≤ v.get (l,off)

theorem WorldVisible.empty (h : ViewHeap) (v : View) : WorldVisible h .empty v := by
  intro l off rd
  cases rd with
  | inl bad => cases bad
  | inr bad => cases bad

theorem WorldVisible.mono {h w v v'} (seen : WorldVisible h w v) (le : v.le v') :
    WorldVisible h w v' :=
  fun l off rd => Nat.le_trans (seen l off rd) (le (l,off))

theorem perm_op_keeps_slot {a b c : Perm} (op : PCM.op a b = some c)
    (rd : a.isReadable = true ∨ a = .uninit) : c.isReadable = true ∨ c = .uninit := by
  cases a with
  | empty => cases rd with | inl h => cases h | inr h => cases h
  | uninit =>
    cases b with
    | empty => cases op; exact .inr rfl
    | _ => cases op
  | share p =>
    cases b with
    | empty => cases op; exact .inl rfl
    | share q =>
      change (p.add? q).map Perm.share = some c at op
      cases ha : p.add? q with
      | none => rw [ha] at op; cases op
      | some s => rw [ha] at op; cases op; exact .inl rfl
    | _ => cases op
  | imm =>
    cases b with
    | empty | imm => cases op; exact .inl rfl
    | _ => cases op
  | atomic _ _ => cases rd with | inl h => cases h | inr h => cases h

theorem WorldVisible.factor {h a b w v} (op : PCM.op a b = some w) (seen : WorldVisible h w v) :
    WorldVisible h a v ∧ WorldVisible h b v := by
  refine ⟨fun l off rd => seen l off ?_, fun l off rd => seen l off ?_⟩
  · exact perm_op_keeps_slot (SortedFinMap.lookup_merge? op (.slot l off)) rd
  · have op' : PCM.op b a = some w := (PCM.op_comm b a).trans op
    exact perm_op_keeps_slot (SortedFinMap.lookup_merge? op' (.slot l off)) rd

private theorem perm_op_slot_source {a b c : Perm} (op : PCM.op a b = some c)
    (rd : c.isReadable = true ∨ c = .uninit) :
    (a.isReadable = true ∨ a = .uninit) ∨ (b.isReadable = true ∨ b = .uninit) := by
  cases a with
  | empty =>
    cases op; exact .inr rd
  | uninit => exact .inl (.inr rfl)
  | share _ => exact .inl (.inl rfl)
  | imm => exact .inl (.inl rfl)
  | atomic p1 d1 =>
    cases b with
    | empty => cases op; cases rd with | inl h => cases h | inr h => cases h
    | atomic p2 d2 =>
      change (if d1 = d2 then (p1.add? p2).map (Perm.atomic · d1) else none) = some c at op
      by_cases heq : d1 = d2
      · rw [ite_eq_left heq] at op
        cases hadd : p1.add? p2 <;> rw [hadd] at op <;> cases op
        cases rd with | inl h => cases h | inr h => cases h
      · rw [ite_eq_right heq] at op; cases op
    | _ => cases op

theorem WorldVisible.join_op {h a b w v} (op : PCM.op a b = some w)
    (sa : WorldVisible h a v) (sb : WorldVisible h b v) : WorldVisible h w v := by
  intro l off rd
  rcases perm_op_slot_source (SortedFinMap.lookup_merge? op (.slot l off)) rd with ha | hb
  · exact sa l off ha
  · exact sb l off hb

def BytesVisible (h : ViewHeap) (w : WorldPerm) (v : View) : Prop :=
  ∀ l off, ((w.lookup (.slot l off)).isReadable = true ∨ w.lookup (.slot l off) = .uninit) →
    h.maxTs l off ≤ v.get (l,off) ∧
    h.readBytesAtView v l off 1 = h.raw.readBytes l off 1

theorem BytesVisible.toWorldVisible {h w v} (seen : BytesVisible h w v) : WorldVisible h w v :=
  fun l off rd => (seen l off rd).1

theorem BytesVisible.mono {ww : WordWidth} {h w v v'} (seen : BytesVisible h w v) (ok : h.Consistent ww)
    (le : v.le v') : BytesVisible h w v' := by
  intro l off read
  have caught : h.maxTs l off ≤ v'.get (l,off) :=
    Nat.le_trans (seen l off read).1 (le (l,off))
  refine ⟨caught, ?_⟩
  exact ViewHeap.readBytesAtView_of_caughtUp ok fun k lo hi => by
    have eq : k = off := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) lo
    subst eq
    exact caught

/-- Link capabilities to pool and atomic tables, including view monotonicity
for `.rw` pool writes, dead `.rw` pools, and reclaim tickets. -/
def CapLinked (ww : WordWidth) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable) (i : Inst)
    (cur : View) : C → Prop
  | .poolCap pr _ mode => ∃ pid, i.poolId pr = some pid ∧
      PoolLive pools pid ∧ PoolModeAt pools pid mode ∧
      (mode = .rw → ∀ pe, pools.find? pid = some pe → pe.lastWriteView.le cur)
  | .poolDead pr => ∃ pid pe, i.poolId pr = some pid ∧
      pools.find? pid = some pe ∧ pe.alive = false ∧
      (pe.mode = .rw → pe.lastWriteView.le cur)
  | .reclaim pr t c l u m => ∃ pid pe et r, i.poolId pr = some pid ∧
      pools.find? pid = some pe ∧ resolveElem i.poolId t = some et ∧
      i.byteRange c l u = some r ∧
      match pe.mode, m with
      | .rw, .uninit => t = byte ∧
          ∀ k, r.lo ≤ k → k < r.hi →
            h.maxTs r.loc k ≤ (pe.lastWriteView.join cur).get (r.loc,k)
      | .ro _, .read _ => True
      | _, _ => False
  | .atomic ty c l u _ => ∃ k a r, atoms.find? k = some a ∧ i.byteRange c l u = some r ∧
      a.loc = r.loc ∧ a.phase.off = r.lo ∧ a.phase.width = ty.byteWidth ww ∧
      match ty with
      | .scalar w => a.ty = .scalar w
      | .pair128 t => a.ty = .pair128 t
      | .ptr pid ps => ∃ qs, ps.mapM i.poolId = some qs ∧ a.ty = .ptr pid qs
  | _ => True

theorem CapLinked.mono {ww : WordWidth} {h pools atoms i cur cur' c}
    (cl : CapLinked ww h pools atoms i cur c) (le : cur.le cur') :
    CapLinked ww h pools atoms i cur' c := by
  cases c with
  | poolCap pr _ mode =>
    obtain ⟨pid,key,live,atM,wr⟩ := cl
    exact ⟨pid,key,live,atM,fun rw pe get => View.trans (wr rw pe get) le⟩
  | poolDead pr =>
    obtain ⟨pid,pe,key,get,dead,wr⟩ := cl
    exact ⟨pid,pe,key,get,dead,fun rw => View.trans (wr rw) le⟩
  | reclaim pr t c l u m =>
    obtain ⟨pid,pe,et,r,key,get,res,br,body⟩ := cl
    refine ⟨pid,pe,et,r,key,get,res,br,?_⟩
    cases hmode : pe.mode <;> rw [hmode] at body
    · cases m with
      | uninit =>
        refine ⟨body.1, fun k lo hi => Nat.le_trans (body.2 k lo hi) ?_⟩
        exact View.join_le (View.left _ _) (View.trans le (View.right _ _)) (r.loc, k)
      | read _ => exact body
    · cases m with
      | uninit => exact body
      | read _ => exact body
  | atomic _ _ _ _ _ => exact cl
  | _ => trivial

/-- Structural derivation of a `.rw` pool pointer `(r, u)` from a deposited
root slice `(base, rootTy)` in `pe.rwSlices`. Because `pe.rwSlices` are
pairwise byte-disjoint and `ptrJoin` is forbidden on pools, every non-empty
`.rw` pool pointer derives from a single root slice, ensuring non-Pod types
(such as packs with non-zero niches) never alias incompatible types. -/
inductive RwDerived (p : Prog) (h : RawHeap) :
    ByteRange → ElemTy Nat → ByteRange → ElemTy Nat → Prop where
  | refl {r u} : RwDerived p h r u r u
  | subrange {R r u s} :
      u.byteSize? p.wordWidth p.schema = some s → 0 < s →
      r.loc = R.loc → R.lo ≤ r.lo → r.lo ≤ r.hi → r.hi ≤ R.hi →
      (r.lo - R.lo) % s = 0 → (r.hi - r.lo) % s = 0 →
      RwDerived p h R u r u
  | field {R r t ps cl j arm f u s} :
      p.schema.lookup? t = some cl → ps.length = cl.poolArity →
      R.hi = R.lo + cl.byteSize →
      h.discArm p.wordWidth R.loc R.lo cl.disc = some j → listGet cl.arms j = some arm →
      f ∈ arm.fields → resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
      u.byteSize? p.wordWidth p.schema = some s → 0 < s → f.off + s ≤ cl.byteSize →
      r = ⟨R.loc, R.lo + f.off, R.lo + f.off + s⟩ →
      RwDerived p h R (.data t ps) r u
  | pod {R r u v a s} :
      u.isPod p.schema = true → v.isPod p.schema = true →
      r.loc = R.loc → R.lo ≤ r.lo → r.lo ≤ r.hi → r.hi ≤ R.hi →
      v.align? p.wordWidth p.schema = some a → r.aligned h a →
      v.byteSize? p.wordWidth p.schema = some s → 0 < s → (r.hi - r.lo) % s = 0 →
      RwDerived p h R u r v
  | trans {R1 u1 R2 u2 R3 u3} :
      RwDerived p h R1 u1 R2 u2 → RwDerived p h R2 u2 R3 u3 →
      RwDerived p h R1 u1 R3 u3

/-! Parameterized element/capability visibility and coinductive package entry
visibility (`OwnedEntry`). Using a Tarski greatest fixed point handles cyclic
static, read-write, and read-only pool pointer graphs constructively. -/
mutual
  inductive ElemVisible (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
      (log : PackLog) (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Bool → Loc → Nat → ElemTy Nat → WorldPerm → Prop where
    | bits {exact l off b a bs} :
        h.raw.readBytes l off b.byteSize = some bs →
        ElemVisible p h pools atoms log R tid frameId v exact l off (.bits b a) .empty
    | data {exact l off t ps cl j arm w} :
        p.schema.lookup? t = some cl → ps.length = cl.poolArity →
        h.raw.discArm p.wordWidth l off cl.disc = some j → listGet cl.arms j = some arm →
        FieldsVisible p h pools atoms log R tid frameId v exact l off ps arm.fields w →
        ElemVisible p h pools atoms log R tid frameId v exact l off (.data t ps) w
    | pack {exact l off k e pd a qs reps bs} :
        listGet log k = some e → ConcEntrySat p h.raw pools log e pd a →
        DomPoolsAt pools v qs e.pools →
        (exact = true → pd.isCopy = false → qs = e.pools) →
        StoredDisc reps pd.disc → reps.length = pd.slotCount →
        h.raw.slotBytes p.wordWidth reps e.slotVals = some bs →
        h.raw.readBytes l off (reps.length * p.wordWidth.byteWidth) = some bs →
        CapListVis p h pools atoms log R tid frameId v e.armInst (e.caps a) e.innerWorld →
        R v e →
        ElemVisible p h pools atoms log R tid frameId v exact l off (.pack e.pid qs reps) e.innerWorld

  inductive FieldsVisible (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
      (log : PackLog) (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Bool → Loc → Nat → List Nat → List FieldLayout → WorldPerm → Prop where
    | nil {exact l off ps} : FieldsVisible p h pools atoms log R tid frameId v exact l off ps [] .empty
    | cons {exact l off ps f fs u x y w} :
        resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        ElemVisible p h pools atoms log R tid frameId v exact l (off + f.off) u x →
        FieldsVisible p h pools atoms log R tid frameId v exact l off ps fs y →
        PCM.op x y = some w →
        FieldsVisible p h pools atoms log R tid frameId v exact l off ps (f :: fs) w

  inductive ElemRangeVisible (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
      (log : PackLog) (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Bool → ByteRange → ElemTy Nat → WorldPerm → Prop where
    | nil {exact l off u} : ElemRangeVisible p h pools atoms log R tid frameId v exact ⟨l,off,off⟩ u .empty
    | cons {exact l off hi u s x y w} :
        u.byteSize? p.wordWidth p.schema = some s → 0 < s →
        ElemVisible p h pools atoms log R tid frameId v exact l off u x →
        ElemRangeVisible p h pools atoms log R tid frameId v exact ⟨l,off+s,hi⟩ u y →
        PCM.op x y = some w →
        ElemRangeVisible p h pools atoms log R tid frameId v exact ⟨l,off,hi⟩ u w

  inductive RoOwnedRange (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
      (log : PackLog) (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      PoolEntry → ByteRange → ElemTy Nat → List RoOwnedElem → WorldPerm → Prop where
    | nil {pe l off u} : RoOwnedRange p h pools atoms log R tid frameId v pe ⟨l,off,off⟩ u [] .empty
    | cons {pe l off hi u s e es y w} :
        u.byteSize? p.wordWidth p.schema = some s → 0 < s →
        e ∈ pe.roOwned → e.range = ⟨l, off, off + s⟩ → e.initView.le v →
        ElemVisible p h pools atoms log R tid frameId v true l off u e.world →
        RoOwnedRange p h pools atoms log R tid frameId v pe ⟨l, off + s, hi⟩ u es y →
        PCM.op e.world y = some w →
        RoOwnedRange p h pools atoms log R tid frameId v pe ⟨l, off, hi⟩ u (e :: es) w

  inductive CapVis (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
      (log : PackLog) (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Inst → C → WorldPerm → Prop where
    | flat {i cap w} :
        denoteFlatCap p.wordWidth i tid frameId cap = some w → FlatSat p h.raw i cap →
        CapLinked p.wordWidth h pools atoms i v cap →
        (match cap with | .reclaim _ _ _ _ _ (.read _) => False | _ => True) →
        CapVis p h pools atoms log R tid frameId v i cap w
    | copy {i t c lo hi r u m w} :
        Span p h.raw i t c lo hi r u → t.isCopy p.schema p.packs = true →
        r.readWorld i m = some w →
        ElemRangeVisible p h pools atoms log R tid frameId v false r u .empty →
        CapVis p h pools atoms log R tid frameId v i (.mem t c lo hi (.read m)) w
    | own {i t c lo hi r u inner w} :
        Span p h.raw i t c lo hi r u → t.isCopy p.schema p.packs = false →
        ElemRangeVisible p h pools atoms log R tid frameId v true r u inner →
        PCM.op (r.world (.share .one)) inner = some w →
        CapVis p h pools atoms log R tid frameId v i (.mem t c lo hi (.read (.share .one))) w
    | reclaimCopy {i pr t c lo hi r u m pid pe sync w} :
        denoteFlatCap p.wordWidth i tid frameId (.reclaim pr t c lo hi (.read m)) = some w →
        i.poolId pr = some pid → pools.find? pid = some pe → pe.mode = .ro sync →
        Span p h.raw i t c lo hi r u → t.isCopy p.schema p.packs = true →
        ElemRangeVisible p h pools atoms log R tid frameId v false r u .empty →
        RangeVisible h r v →
        (∀ e ∈ pe.roOwned, ∀ k, r.lo ≤ k → k < r.hi → e.range.loc = r.loc →
          k < e.range.lo ∨ e.range.hi ≤ k) →
        CapVis p h pools atoms log R tid frameId v i (.reclaim pr t c lo hi (.read m)) w
    | reclaimOwn {i pr t c lo hi r u pid pe sync inner w} {elems : List RoOwnedElem} :
        denoteFlatCap p.wordWidth i tid frameId (.reclaim pr t c lo hi (.read (.share .one))) = some w →
        i.poolId pr = some pid → pools.find? pid = some pe → pe.mode = .ro sync →
        Span p h.raw i t c lo hi r u → t.isCopy p.schema p.packs = false →
        RoOwnedRange p h pools atoms log R tid frameId v pe r u elems inner →
        RangeVisible h r v → WorldVisible h inner v →
        CapVis p h pools atoms log R tid frameId v i (.reclaim pr t c lo hi (.read (.share .one))) w
    | packCap {i k ps pv e pd a} :
        LogRef log i k ps pv e → ConcEntrySat p h.raw pools log e pd a → pd.isCopy = false →
        CapListVis p h pools atoms log R tid frameId v e.armInst (e.caps a) e.innerWorld →
        R v e →
        CapVis p h pools atoms log R tid frameId v i (.packCap k ps pv) e.innerWorld

  inductive CapListVis (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
      (log : PackLog) (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Inst → List C → WorldPerm → Prop where
    | nil {i} : CapListVis p h pools atoms log R tid frameId v i [] .empty
    | cons {i c cs x y w} :
        CapVis p h pools atoms log R tid frameId v i c x →
        CapListVis p h pools atoms log R tid frameId v i cs y →
        PCM.op x y = some w →
        CapListVis p h pools atoms log R tid frameId v i (c :: cs) w
end

theorem ElemRangeVisible.weaken_exact {p h pools atoms log R tid frame v exact r u w}
    (vis : ElemRangeVisible p h pools atoms log R tid frame v exact r u w) :
    ElemRangeVisible p h pools atoms log R tid frame v false r u w :=
  ElemRangeVisible.rec
    (motive_1 := fun _ l off u w _ => ElemVisible p h pools atoms log R tid frame v false l off u w)
    (motive_2 := fun _ l off ps fs w _ => FieldsVisible p h pools atoms log R tid frame v false l off ps fs w)
    (motive_3 := fun _ r u w _ => ElemRangeVisible p h pools atoms log R tid frame v false r u w)
    (motive_4 := fun pe r u elems w _ => RoOwnedRange p h pools atoms log R tid frame v pe r u elems w)
    (motive_5 := fun i c w _ => CapVis p h pools atoms log R tid frame v i c w)
    (motive_6 := fun i cs w _ => CapListVis p h pools atoms log R tid frame v i cs w)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom _ disc count sb rb _ hr caps =>
      .pack get sat dom (fun h => Bool.noConfusion h) disc count sb rb caps hr)
    .nil
    (fun res _ _ join e fs => .cons res e fs join)
    .nil
    (fun sz pos _ _ join e rs => .cons sz pos e rs join)
    .nil
    (fun sz pos mem er iv _ _ join _ rs => .cons sz pos mem er iv ‹_› rs join)
    (fun d ok cl nr => .flat d ok cl nr)
    (fun sp copy rw _ ers => .copy sp copy rw ers)
    (fun sp lin _ join _ => .own sp lin ‹_› join)
    (fun d pid get mode sp copy _ rv disj ers => .reclaimCopy d pid get mode sp copy ers rv disj)
    (fun d pid get mode sp lin _ rv wv rr => .reclaimOwn d pid get mode sp lin rr rv wv)
    (fun ref sat lin _ hr caps => .packCap ref sat lin caps hr)
    .nil
    (fun _ _ join hd tl => .cons hd tl join)
    vis

theorem ElemRangeVisible.map_R {p h pools atoms log R R' tid frame v v' exact r u w}
    (vis : ElemRangeVisible p h pools atoms log R tid frame v exact r u w)
    (le : v.le v') (hR : ∀ e, R v e → R' v' e) :
    ElemRangeVisible p h pools atoms log R' tid frame v' exact r u w :=
  ElemRangeVisible.rec
    (motive_1 := fun ex l off u w _ => ElemVisible p h pools atoms log R' tid frame v' ex l off u w)
    (motive_2 := fun ex l off ps fs w _ => FieldsVisible p h pools atoms log R' tid frame v' ex l off ps fs w)
    (motive_3 := fun ex r u w _ => ElemRangeVisible p h pools atoms log R' tid frame v' ex r u w)
    (motive_4 := fun pe r u elems w _ => RoOwnedRange p h pools atoms log R' tid frame v' pe r u elems w)
    (motive_5 := fun i c w _ => CapVis p h pools atoms log R' tid frame v' i c w)
    (motive_6 := fun i cs w _ => CapListVis p h pools atoms log R' tid frame v' i cs w)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom exEq disc count sb rb _ hr caps => .pack get sat (dom.mono_view le) exEq disc count sb rb caps (hR _ hr))
    .nil
    (fun res _ _ join e fs => .cons res e fs join)
    .nil
    (fun sz pos _ _ join e rs => .cons sz pos e rs join)
    .nil
    (fun sz pos mem er iv _ _ join e rs => .cons sz pos mem er (View.trans iv le) e rs join)
    (fun d ok cl nr => .flat d ok (cl.mono le) nr)
    (fun sp copy rw _ ers => .copy sp copy rw ers)
    (fun sp lin _ join ers => .own sp lin ers join)
    (fun d pid get mode sp copy _ rv disj ers => .reclaimCopy d pid get mode sp copy ers (rv.mono le) disj)
    (fun d pid get mode sp lin _ rv wv rr => .reclaimOwn d pid get mode sp lin rr (rv.mono le) (wv.mono le))
    (fun ref sat lin _ hr caps => .packCap ref sat lin caps (hR _ hr))
    .nil
    (fun _ _ join hd tl => .cons hd tl join)
    vis

theorem ElemRangeVisible.mono_log {p h pools atoms log log' R R' tid frame v exact r u w}
    (vis : ElemRangeVisible p h pools atoms log R tid frame v exact r u w)
    (ext : PackLogExt log log')
    (hR : ∀ e, R v e → R' v e) :
    ElemRangeVisible p h pools atoms log' R' tid frame v exact r u w :=
  ElemRangeVisible.rec
    (motive_1 := fun ex l off u w _ => ElemVisible p h pools atoms log' R' tid frame v ex l off u w)
    (motive_2 := fun ex l off ps fs w _ => FieldsVisible p h pools atoms log' R' tid frame v ex l off ps fs w)
    (motive_3 := fun ex r u w _ => ElemRangeVisible p h pools atoms log' R' tid frame v ex r u w)
    (motive_4 := fun pe r u elems w _ => RoOwnedRange p h pools atoms log' R' tid frame v pe r u elems w)
    (motive_5 := fun i c w _ => CapVis p h pools atoms log' R' tid frame v i c w)
    (motive_6 := fun i cs w _ => CapListVis p h pools atoms log' R' tid frame v i cs w)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom exEq disc count sb rb _ hr caps =>
      .pack (ext.lookup get) (sat.mono_log ext) dom exEq disc count sb rb caps (hR _ hr))
    .nil
    (fun res _ _ join e fs => .cons res e fs join)
    .nil
    (fun sz pos _ _ join e rs => .cons sz pos e rs join)
    .nil
    (fun sz pos mem er iv _ _ join e rs => .cons sz pos mem er iv e rs join)
    (fun d ok cl nr => .flat d ok cl nr)
    (fun sp copy rw _ ers => .copy sp copy rw ers)
    (fun sp lin _ join ers => .own sp lin ers join)
    (fun d pid get mode sp copy _ rv disj ers => .reclaimCopy d pid get mode sp copy ers rv disj)
    (fun d pid get mode sp lin _ rv wv rr => .reclaimOwn d pid get mode sp lin rr rv wv)
    (fun ref sat lin _ hr caps =>
      .packCap (ref.mono_log ext) (sat.mono_log ext) lin caps (hR _ hr))
    .nil
    (fun _ _ join hd tl => .cons hd tl join)
    vis

theorem CapVis.map_R {p h pools atoms log R R' tid frame v v' i c w}
    (vis : CapVis p h pools atoms log R tid frame v i c w)
    (le : v.le v') (hR : ∀ e, R v e → R' v' e) :
    CapVis p h pools atoms log R' tid frame v' i c w :=
  CapVis.rec
    (motive_1 := fun ex l off u w _ => ElemVisible p h pools atoms log R' tid frame v' ex l off u w)
    (motive_2 := fun ex l off ps fs w _ => FieldsVisible p h pools atoms log R' tid frame v' ex l off ps fs w)
    (motive_3 := fun ex r u w _ => ElemRangeVisible p h pools atoms log R' tid frame v' ex r u w)
    (motive_4 := fun pe r u elems w _ => RoOwnedRange p h pools atoms log R' tid frame v' pe r u elems w)
    (motive_5 := fun i c w _ => CapVis p h pools atoms log R' tid frame v' i c w)
    (motive_6 := fun i cs w _ => CapListVis p h pools atoms log R' tid frame v' i cs w)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom exEq disc count sb rb _ hr caps => .pack get sat (dom.mono_view le) exEq disc count sb rb caps (hR _ hr))
    .nil
    (fun res _ _ join e fs => .cons res e fs join)
    .nil
    (fun sz pos _ _ join e rs => .cons sz pos e rs join)
    .nil
    (fun sz pos mem er iv _ _ join e rs => .cons sz pos mem er (View.trans iv le) e rs join)
    (fun d ok cl nr => .flat d ok (cl.mono le) nr)
    (fun sp copy rw _ ers => .copy sp copy rw ers)
    (fun sp lin _ join ers => .own sp lin ers join)
    (fun d pid get mode sp copy _ rv disj ers => .reclaimCopy d pid get mode sp copy ers (rv.mono le) disj)
    (fun d pid get mode sp lin _ rv wv rr => .reclaimOwn d pid get mode sp lin rr (rv.mono le) (wv.mono le))
    (fun ref sat lin _ hr caps => .packCap ref sat lin caps (hR _ hr))
    .nil
    (fun _ _ join hd tl => .cons hd tl join)
    vis

theorem CapListVis.map_R {p h pools atoms log R R' tid frame v v' i cs w}
    (vis : CapListVis p h pools atoms log R tid frame v i cs w)
    (le : v.le v') (hR : ∀ e, R v e → R' v' e) :
    CapListVis p h pools atoms log R' tid frame v' i cs w := by
  induction cs generalizing w with
  | nil => cases vis; exact .nil
  | cons c cs ih =>
    cases vis with
    | cons hd tl join => exact .cons (hd.map_R le hR) (ih tl) join

theorem CapVis.mono_log {p h pools atoms log log' R R' tid frame v i c w}
    (vis : CapVis p h pools atoms log R tid frame v i c w) (ext : PackLogExt log log')
    (hR : ∀ e, R v e → R' v e) :
    CapVis p h pools atoms log' R' tid frame v i c w :=
  CapVis.rec
    (motive_1 := fun ex l off u w _ => ElemVisible p h pools atoms log' R' tid frame v ex l off u w)
    (motive_2 := fun ex l off ps fs w _ => FieldsVisible p h pools atoms log' R' tid frame v ex l off ps fs w)
    (motive_3 := fun ex r u w _ => ElemRangeVisible p h pools atoms log' R' tid frame v ex r u w)
    (motive_4 := fun pe r u elems w _ => RoOwnedRange p h pools atoms log' R' tid frame v pe r u elems w)
    (motive_5 := fun i c w _ => CapVis p h pools atoms log' R' tid frame v i c w)
    (motive_6 := fun i cs w _ => CapListVis p h pools atoms log' R' tid frame v i cs w)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun get sat dom exEq disc count sb rb _ hr caps =>
      .pack (ext.lookup get) (sat.mono_log ext) dom exEq disc count sb rb caps (hR _ hr))
    .nil
    (fun res _ _ join e fs => .cons res e fs join)
    .nil
    (fun sz pos _ _ join e rs => .cons sz pos e rs join)
    .nil
    (fun sz pos mem er iv _ _ join e rs => .cons sz pos mem er iv e rs join)
    (fun d ok cl nr => .flat d ok cl nr)
    (fun sp copy rw _ ers => .copy sp copy rw ers)
    (fun sp lin _ join ers => .own sp lin ers join)
    (fun d pid get mode sp copy _ rv disj ers => .reclaimCopy d pid get mode sp copy ers rv disj)
    (fun d pid get mode sp lin _ rv wv rr => .reclaimOwn d pid get mode sp lin rr rv wv)
    (fun ref sat lin _ hr caps =>
      .packCap (ref.mono_log ext) (sat.mono_log ext) lin caps (hR _ hr))
    .nil
    (fun _ _ join hd tl => .cons hd tl join)
    vis

theorem RoOwnedRange.toElemRangeVisible {p h pools atoms log R tid frame v pe r u elems w}
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    ElemRangeVisible p h pools atoms log R tid frame v true r u w := by
  induction elems generalizing r w with
  | nil => cases rr; exact .nil
  | cons e es ih =>
    cases rr with
    | cons sz pos _ _ _ ev tl op => exact .cons sz pos ev (ih tl) op

theorem RoOwnedRange.worldProduct {p h pools atoms log R tid frame v pe r u elems w}
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    LambekSpec.worldProduct (elems.map RoOwnedElem.world) = some w := by
  induction elems generalizing r w with
  | nil => cases rr; rfl
  | cons e es ih =>
    cases rr with
    | cons _ _ _ _ _ _ tl op =>
      rw [List.map_cons, LambekSpec.worldProduct, ih tl]; exact op

theorem RoOwnedRange.order {p h pools atoms log R tid frame v pe r u elems w}
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    r.lo ≤ r.hi := by
  induction elems generalizing r w with
  | nil => cases rr; exact Nat.le_refl _
  | cons e es ih =>
    cases rr with
    | cons _ _ _ _ _ _ tl _ => exact Nat.le_trans (Nat.le_add_right _ _) (ih tl)

theorem RoOwnedRange.bounds {p h pools atoms log R tid frame v pe r u elems w}
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    ∀ e ∈ elems, e ∈ pe.roOwned ∧ e.range.loc = r.loc ∧ r.lo ≤ e.range.lo ∧
      e.range.hi ≤ r.hi ∧ e.initView.le v := by
  induction elems generalizing r w with
  | nil => intro _ m; cases m
  | cons e es ih =>
    cases rr with
    | cons _ _ mem er iv _ tl _ =>
      intro x mx
      rcases List.mem_cons.mp mx with rfl | m
      · rw [er]; exact ⟨mem, rfl, Nat.le_refl _, tl.order, iv⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih tl x m
        exact ⟨h1, h2, Nat.le_trans (Nat.le_add_right _ _) h3, h4, h5⟩

theorem RoOwnedRange.ordered {p h pools atoms log R tid frame v pe r u elems w}
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    elems.Pairwise (fun a b => a.range.hi ≤ b.range.lo) := by
  induction elems generalizing r w with
  | nil => exact .nil
  | cons e es ih =>
    cases rr with
    | cons _ _ _ er _ _ tl _ =>
      refine .cons (fun b mb => ?_) (ih tl)
      rw [er]; exact (tl.bounds b mb).2.2.1

theorem RoOwnedRange.pairwise {p h pools atoms log R tid frame v pe r u elems w}
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    elems.Pairwise (fun a b => a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo) := by
  induction elems generalizing r w with
  | nil => exact .nil
  | cons e es ih =>
    cases rr with
    | cons _ _ _ er _ _ tl _ =>
      refine .cons (fun b mb => .inl ?_) (ih tl)
      rw [er]; exact (tl.bounds b mb).2.2.1

theorem RoOwnedRange.mono_roOwned {p h pools atoms log R tid frame v pe pe' r u elems w}
    (sub : ∀ e ∈ pe.roOwned, e ∈ pe'.roOwned)
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    RoOwnedRange p h pools atoms log R tid frame v pe' r u elems w := by
  induction elems generalizing r w with
  | nil => cases rr; exact .nil
  | cons e es ih =>
    cases rr with
    | cons sz pos mem er iv ev tl op => exact .cons sz pos (sub _ mem) er iv ev (ih tl) op

theorem RoOwnedRange.append {p h pools atoms log R tid frame v pe l lo mid hi u e1 e2 w1 w2 w}
    (r1 : RoOwnedRange p h pools atoms log R tid frame v pe ⟨l, lo, mid⟩ u e1 w1)
    (r2 : RoOwnedRange p h pools atoms log R tid frame v pe ⟨l, mid, hi⟩ u e2 w2)
    (op : PCM.op w1 w2 = some w) :
    RoOwnedRange p h pools atoms log R tid frame v pe ⟨l, lo, hi⟩ u (e1 ++ e2) w := by
  induction e1 generalizing lo w1 w with
  | nil =>
    cases r1
    have hw : w = w2 := Option.some.inj (op.symm.trans (PCM.op_unit_left w2))
    subst hw; exact r2
  | cons e es ih =>
    cases r1 with
    | cons sz pos mem er iv ev tl op1 =>
      obtain ⟨w', hw', hop⟩ := PCM.op_assoc_right op1 op
      exact .cons sz pos mem er iv ev (ih tl hw') hop

private theorem roOwned_mod_step {a b d : Nat} (hlt : a < b)
    (hmod : (b - a) % d = 0) : a + d ≤ b ∧ (b - (a + d)) % d = 0 := by
  have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
  have hle : d ≤ b - a := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
  have hadd : a + d ≤ b := by
    have := Nat.add_le_add_left hle a
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at this
  refine ⟨hadd, ?_⟩
  rw [Nat.sub_add_eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hmod) (Nat.dvd_refl d))

theorem RoOwnedRange.split {p h pools atoms log R tid frame v pe r u s elems w}
    (size : u.byteSize? p.wordWidth p.schema = some s)
    (rr : RoOwnedRange p h pools atoms log R tid frame v pe r u elems w) :
    ∀ mid, r.lo ≤ mid → mid ≤ r.hi → (mid - r.lo) % s = 0 →
      ∃ e1 e2 w1 w2, elems = e1 ++ e2 ∧ PCM.op w1 w2 = some w ∧
        RoOwnedRange p h pools atoms log R tid frame v pe ⟨r.loc, r.lo, mid⟩ u e1 w1 ∧
        RoOwnedRange p h pools atoms log R tid frame v pe ⟨r.loc, mid, r.hi⟩ u e2 w2 := by
  induction elems generalizing r w with
  | nil =>
    cases rr with
    | nil =>
      intro mid hlo hhi _
      have heq : mid = _ := Nat.le_antisymm hhi hlo
      subst heq
      exact ⟨[], [], .empty, .empty, rfl, PCM.op_unit_left _, .nil, .nil⟩
  | cons e es ih =>
    cases rr with
    | cons sz pos mem er iv ev tl op =>
      rw [size] at sz; cases sz
      intro mid hlo hhi hmod
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · exact ⟨[], e :: es, .empty, w, rfl, PCM.op_unit_left _, .nil,
          .cons size pos mem er iv ev tl op⟩
      · obtain ⟨hstep, hmod'⟩ := roOwned_mod_step hlt hmod
        obtain ⟨e1, e2, w1, w2, heq, hop, r1, r2⟩ := ih tl mid hstep hhi hmod'
        obtain ⟨w1', hw1', hop'⟩ := PCM.op_assoc_left hop op
        exact ⟨e :: e1, e2, w1', w2, congrArg (e :: ·) heq, hop',
          .cons size pos mem er iv ev r1 hw1', r2⟩

theorem ElemTy.isCopy_mapPool {A B : Type} (f : A → B) (sc : Schema) (pk : PackTable) (t : ElemTy A) :
    (t.mapPool f).isCopy sc pk = t.isCopy sc pk := by
  cases t <;> rfl

theorem ElemTy.isCopy_resolveElem {f : PoolRef → Option Nat} {t u} (sc : Schema) (pk : PackTable)
    (res : resolveElem f t = some u) : u.isCopy sc pk = t.isCopy sc pk := by
  cases t with
  | bits _ _ => cases res; rfl
  | data _ ps =>
    dsimp only [resolveElem] at res
    obtain ⟨_, _, eq⟩ := option_bind_some res
    cases eq; rfl
  | pack _ ps _ =>
    dsimp only [resolveElem] at res
    obtain ⟨_, _, eq⟩ := option_bind_some res
    cases eq; rfl

theorem CapListVis.mono_log {p h pools atoms log log' R R' tid frame v i cs w}
    (vis : CapListVis p h pools atoms log R tid frame v i cs w) (ext : PackLogExt log log')
    (hR : ∀ e, R v e → R' v e) :
    CapListVis p h pools atoms log' R' tid frame v i cs w := by
  induction cs generalizing w with
  | nil => cases vis; exact .nil
  | cons c cs ih =>
    cases vis with
    | cons hd tl join => exact .cons (hd.mono_log ext hR) (ih tl) join

theorem CapListVis_perm {p h pools atoms log R tid frame v i} {cs ds : List C} {w : WorldPerm}
    (perm : cs.Perm ds) (vis : CapListVis p h pools atoms log R tid frame v i cs w) :
    CapListVis p h pools atoms log R tid frame v i ds w := by
  induction perm generalizing w with
  | nil => exact vis
  | cons _ _ ih =>
    cases vis with
    | cons hd tl join => exact .cons hd (ih tl) join
  | swap _ _ _ =>
    cases vis with
    | cons c1 rest j1 =>
      cases rest with
      | cons c2 tl j2 =>
        obtain ⟨u,j3,j4⟩ := PCM.op_assoc_swap j2 j1
        exact .cons c2 (.cons c1 tl j3) j4
  | trans _ _ ih1 ih2 => exact ih2 (ih1 vis)

structure PoolPtrBackedWith (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (R : View → PackEntry → Prop) (pid : Nat) (r : ByteRange) (u : ElemTy Nat)
    (v : View) : Prop where
  block : ∃ b, h.raw.getBlock r.loc = some b ∧ (r.lo < r.hi → b.alive = true) ∧
    r.lo ≤ r.hi ∧ r.hi ≤ b.size ∧
    (pid = 0 → b.isStatic = true) ∧
    (∀ pe, pools.find? pid = some pe → pe.mode = .rw → r.lo < r.hi → b.isStatic = false)
  static : pid = 0 → u.isCopy p.schema p.packs = true ∧
    ElemRangeVisible p h pools atoms log R 0 0 v false r u .empty ∧ RangeVisible h r v
  dynamic : ∀ pe, pools.find? pid = some pe → pe.alive = true →
    match pe.mode with
    | .rw =>
      (∀ k, r.lo ≤ k → k < r.hi → pe.rwBytes.lookup (.slot r.loc k) = .share .one) ∧
      (r.lo < r.hi → ∃ s ∈ pe.rwSlices, RwDerived p h.raw s.toByteRange s.ty r u) ∧
      ElemRangeVisible p h pools atoms log R 0 0 (pe.lastWriteView.join v) false r u .empty ∧
      RangeVisible h r (pe.lastWriteView.join v)
    | .ro _ =>
      (∃ inner, ElemRangeVisible p h pools atoms log R 0 0 v false r u inner ∧
        (u.isCopy p.schema p.packs = true → inner = .empty) ∧
        FrozenWorld pools pid inner ∧ WorldVisible h inner v) ∧
      (∀ k, r.lo ≤ k → k < r.hi →
        (∃ b, h.raw.getBlock r.loc = some b ∧ b.isStatic = true) ∨
        ∃ q owner, PoolDominates pools pid q ∧ pools.find? q = some owner ∧ owner.alive = true ∧
          ((owner.mode = .rw ∧ owner.rwBytes.lookup (.slot r.loc k) = .share .one) ∨
           ∃ w ∈ owner.worlds, (w.lookup (.slot r.loc k)).isReadable = true)) ∧
      RangeVisible h r v

theorem PoolPtrBackedWith.map_R {p h pools atoms log R R' pid r u v v'}
    (back : PoolPtrBackedWith p h pools atoms log R pid r u v)
    (le : v.le v') (hR : ∀ w w' e, w.le w' → R w e → R' w' e) :
    PoolPtrBackedWith p h pools atoms log R' pid r u v' := by
  refine ⟨back.block, fun eq =>
    ⟨(back.static eq).1, (back.static eq).2.1.map_R le (hR _ _ · le), (back.static eq).2.2.mono le⟩, ?_⟩
  intro pe get alive
  have dyn := back.dynamic pe get alive
  cases mode : pe.mode
  · rw [mode] at dyn
    have jle : (pe.lastWriteView.join v).le (pe.lastWriteView.join v') :=
      View.join_le (View.left _ _) (View.trans le (View.right _ _))
    exact ⟨dyn.1, dyn.2.1, dyn.2.2.1.map_R jle (hR _ _ · jle), dyn.2.2.2.mono jle⟩
  · rw [mode] at dyn
    obtain ⟨⟨inner,ers,copy,fr,wv⟩,loans,rv⟩ := dyn
    exact ⟨⟨inner,ers.map_R le (hR _ _ · le),copy,fr,wv.mono le⟩,loans,rv.mono le⟩

theorem PoolPtrBackedWith.mono_log {p h pools atoms log log' R R' pid r u v}
    (back : PoolPtrBackedWith p h pools atoms log R pid r u v)
    (ext : PackLogExt log log') (hR : ∀ w e, R w e → R' w e) :
    PoolPtrBackedWith p h pools atoms log' R' pid r u v := by
  refine ⟨back.block, fun eq =>
    ⟨(back.static eq).1, (back.static eq).2.1.mono_log ext (hR _), (back.static eq).2.2⟩, ?_⟩
  intro pe get alive
  have dyn := back.dynamic pe get alive
  cases mode : pe.mode
  · rw [mode] at dyn
    exact ⟨dyn.1, dyn.2.1, dyn.2.2.1.mono_log ext (hR _), dyn.2.2.2⟩
  · rw [mode] at dyn
    obtain ⟨⟨inner,ers,copy,fr,wv⟩,loans,rv⟩ := dyn
    exact ⟨⟨inner,ers.mono_log ext (hR _),copy,fr,wv⟩,loans,rv⟩

def closureMapPool (formals : List PoolVar) (bindings : List (PoolRef × Nat)) (q : PoolRef) :
    Option PoolRef := do
  if let .static := q then return PoolRef.static
  let [(_, i)] := bindings.filter fun z => decide (q = z.1) | none
  return .var (← listGet formals i)

/-- Forward correspondence between formal pool parameters in a closure's
implementation signature (`args`) and the actual pool arguments of its
environment layout (`ps`). Functorial under arbitrary (even non-injective)
pool substitutions. -/
def ClosureArg (formals : List PoolVar) (bindings : List (PoolRef × Nat)) (arg p : PoolRef) : Prop :=
  (arg = .static ∧ p = .static) ∨
  ∃ fv q k, arg = .var fv ∧ (q, k) ∈ bindings ∧ listGet formals k = some fv ∧ q = p

theorem ClosureArg.of_mapPool {formals : List PoolVar} {bindings : List (PoolRef × Nat)}
    {p arg : PoolRef} (h : closureMapPool formals bindings p = some arg) :
    ClosureArg formals bindings arg p := by
  unfold closureMapPool at h
  cases p with
  | static => cases h; exact .inl ⟨rfl, rfl⟩
  | var n =>
    dsimp only at h
    cases hf : bindings.filter (fun z => decide (PoolRef.var n = z.1)) with
    | nil => rw [hf] at h; cases h
    | cons z zs =>
      rw [hf] at h
      cases zs with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        cases hg : listGet formals z.2 with
        | none => rw [hg] at h; cases h
        | some fv =>
          rw [hg] at h; cases h
          have hmem : z ∈ bindings.filter (fun w => decide (PoolRef.var n = w.1)) := by
            rw [hf]; exact .head _
          obtain ⟨inB, eq⟩ := List.mem_filter.mp hmem
          exact .inr ⟨fv, z.1, z.2, rfl, inB, hg, (of_decide_eq_true eq).symm⟩

theorem ClosureArg.mapPool {formals bindings arg p} (f : PoolRef → PoolRef)
    (hs : f .static = .static) (h : ClosureArg formals bindings arg p) :
    ClosureArg formals (bindings.map fun z => (f z.1, z.2)) arg (f p) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨fv, q, k, rfl, mem, get, rfl⟩
  · exact .inl ⟨rfl, hs⟩
  · refine .inr ⟨fv, f q, k, rfl, ?_, get, rfl⟩
    induction bindings with
    | nil => cases mem
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with rfl | rest
      · exact .head _
      · exact .tail _ (ih rest)

structure ClosureSpec (p : Prog) (pr : PoolRef) (sid idx : Nat) (xs : List (PoolRef × Nat))
    (t : TypeId) (ps : List PoolRef) (cl : ContainerLayout) (k : PackId) (reps : List SlotRep)
    (pd : PackDecl) (code : SigId) (sig impl : FuncSig) (env : PoolVar) (args : List PoolRef)
    (a b : PosVar) : Prop where
  layout : p.schema.lookup? t = some cl
  disc : cl.disc = .unit
  pos : 0 < cl.byteSize
  headField : ∃ rest tags, cl.arms = [⟨⟨0, .pack k [] reps⟩ :: rest, tags⟩]
  pack : p.packs.lookup? k = some pd
  packCopy : pd.isCopy = true
  packArm : ∃ q zs cs, pd.arms = [⟨q, [.fnPtr code], zs, cs⟩]
  sigGet : p.sigs.lookup? sid = some sig
  implGet : p.sigs.lookup? code = some impl
  envGet : listGet sig.quant.forallNoms.pool idx = some env
  argsMap : ListMatches (ClosureArg sig.quant.forallNoms.pool ((pr, idx) :: xs)) args ps
  expected :
    { sig with
      quant := { sig.quant with forallPos := a :: b :: sig.quant.forallPos }
      paramVals := .ptr (.data t args) (.pool (.var env)) (.var a) (.var b) ::
        .isOne cl.byteSize (.var a) (.var b) :: sig.paramVals } = impl

def PointerVisibleWith (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (R : View → PackEntry → Prop) (i : Inst) (cur eff : View) : V → RawVal → Prop
  | .ptr ty (.pool pr dep) lo hi, .ptr l off =>
    ∃ pid stop u, i.poolId pr = some pid ∧ i.evalPos lo = some off ∧ i.evalPos hi = some stop ∧
      resolveElem i.poolId ty = some u ∧
      (PoolLive pools pid → PoolPtrBackedWith p h pools atoms log R pid ⟨l,off,stop⟩ u (if dep then eff else cur))
  | .closure pr sid idx xs, .ptr l off =>
    ∃ pid t ps cl k reps pd code sig impl env args a b u,
      i.poolId pr = some pid ∧
      ClosureSpec p pr sid idx xs t ps cl k reps pd code sig impl env args a b ∧
      resolveElem i.poolId (.data t ps) = some u ∧
      (∃ blk, h.raw.getBlock l = some blk ∧ (blk.baseAddr + off) % cl.align = 0) ∧
      (PoolLive pools pid → PoolPtrBackedWith p h pools atoms log R pid ⟨l,off,off + cl.byteSize⟩ u cur)
  | _, _ => True

theorem PointerVisibleWith.map_R {p h pools atoms log R R' i cur cur' eff eff' v x}
    (vis : PointerVisibleWith p h pools atoms log R i cur eff v x)
    (hcur : cur.le cur') (heff : eff.le eff')
    (hR : ∀ w w' e, w.le w' → R w e → R' w' e) :
    PointerVisibleWith p h pools atoms log R' i cur' eff' v x := by
  cases v with
  | ptr ty owner lo hi =>
    cases owner with
    | cell _ => trivial
    | pool pr dep =>
      cases x with
      | ptr l off =>
        obtain ⟨pid,stop,u,id,start,finish,res,back⟩ := vis
        have hview : (if dep then eff else cur).le (if dep then eff' else cur') := by
          cases dep
          · exact hcur
          · exact heff
        exact ⟨pid,stop,u,id,start,finish,res,fun live => (back live).map_R hview hR⟩
      | _ => trivial
  | closure pr sid idx xs =>
    cases x with
    | ptr l off =>
      obtain ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,al,back⟩ := vis
      exact ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,al,
        fun live => (back live).map_R hcur hR⟩
    | _ => trivial
  | _ => trivial

theorem PointerVisibleWith.mono_log {p h pools atoms log log' R R' i cur eff v x}
    (vis : PointerVisibleWith p h pools atoms log R i cur eff v x)
    (ext : PackLogExt log log') (hR : ∀ w e, R w e → R' w e) :
    PointerVisibleWith p h pools atoms log' R' i cur eff v x := by
  cases v with
  | ptr ty owner lo hi =>
    cases owner with
    | cell _ => trivial
    | pool pr dep =>
      cases x with
      | ptr l off =>
        obtain ⟨pid,stop,u,id,start,finish,res,back⟩ := vis
        exact ⟨pid,stop,u,id,start,finish,res,fun live => (back live).mono_log ext hR⟩
      | _ => trivial
  | closure pr sid idx xs =>
    cases x with
    | ptr l off =>
      obtain ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,al,back⟩ := vis
      exact ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,al,
        fun live => (back live).mono_log ext hR⟩
    | _ => trivial
  | _ => trivial

/-- A package frozen inside a read-only pool `pid` at reader view `v`.
Positively monotone in `PoolDominates`, `roSlices`, `PackLog`, and `v`, so
concurrent `.ro` deposits never invalidate existing frozen package witnesses. -/
structure FrozenPackWith (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (R : View → PackEntry → Prop) (v : View) (pid : Nat) (e : PackEntry) : Prop where
  decl : ∃ pd a, ConcEntrySat p h.raw pools log e pd a ∧
    CapListVis p h pools atoms log R 0 0 v e.armInst (e.caps a) e.innerWorld
  frozen : FrozenWorld pools pid e.innerWorld
  visible : WorldVisible h e.innerWorld v
  owned : R v e

theorem FrozenPackWith.map_R {p h pools atoms log R R' v v' pid e}
    (pack : FrozenPackWith p h pools atoms log R v pid e) (le : v.le v')
    (hR : ∀ w w' e', w.le w' → R w e' → R' w' e') :
    FrozenPackWith p h pools atoms log R' v' pid e := by
  obtain ⟨⟨pd,a,sat,caps⟩,fr,wv,own⟩ := pack
  exact ⟨⟨pd,a,sat,caps.map_R le (hR _ _ · le)⟩, fr, wv.mono le, hR _ _ _ le own⟩

theorem FrozenPackWith.mono_log {p h pools atoms log log' R R' v pid e}
    (pack : FrozenPackWith p h pools atoms log R v pid e) (ext : PackLogExt log log')
    (hR : ∀ w e', R w e' → R' w e') :
    FrozenPackWith p h pools atoms log' R' v pid e := by
  obtain ⟨⟨pd,a,sat,caps⟩,fr,wv,own⟩ := pack
  exact ⟨⟨pd,a,sat.mono_log ext,caps.mono_log ext (hR _)⟩, fr, wv, hR _ _ own⟩

/-- One unfolding step of current-heap package payload visibility.
Hidden linear capabilities are owned separately via `CapVis.packCap` / `ElemVisible.pack`,
so leftover `.packSlot ... .own` registers remain valid after `openPack` and `freeCell`. -/
def EntryStep (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable) (log : PackLog)
    (R : View → PackEntry → Prop) (v : View) (e : PackEntry) : Prop :=
  ∃ pd a, ConcEntrySat p h.raw pools log e pd a ∧
    ∀ j t x, listGet a.valTypes j = some t → listGet e.slotVals j = some x →
      PointerVisibleWith p h pools atoms log R e.armInst v v (t.mapPool e.ref) x ∧
      (∀ k us pv o, t.mapPool e.ref = .packTag k us pv o →
        ∃ inner n, x = .word n ∧ DomLogRefAt pools v log e.armInst k us pv inner ∧
          inner.armIdx = n.toNat ∧
          (o = .own → R v inner) ∧
          ∀ r, o = .ro r → ∃ id, e.armInst.poolId r = some id ∧
            (PoolLive pools id → FrozenPackWith p h pools atoms log R v id inner)) ∧
      ∀ k us pv n d o, t.mapPool e.ref = .packSlot k us pv n d o →
        ∃ inner, DomLogRefAt pools v log e.armInst k us pv inner ∧ listGet inner.slotVals n = some x ∧
          (o = .own → R v inner) ∧
          ∀ r, o = .ro r → ∃ id, e.armInst.poolId r = some id ∧
            (PoolLive pools id → FrozenPackWith p h pools atoms log R v id inner)

theorem EntryStep.map_R {p h pools atoms log R R' v v' e}
    (step : EntryStep p h pools atoms log R v e) (le : v.le v')
    (hR : ∀ w w' e', w.le w' → R w e' → R' w' e') :
    EntryStep p h pools atoms log R' v' e := by
  obtain ⟨pd,a,sat,slots⟩ := step
  refine ⟨pd,a,sat,?_⟩
  intro j t x gt gx
  obtain ⟨ptr,pt,ps⟩ := slots j t x gt gx
  refine ⟨ptr.map_R le le hR,?_,?_⟩
  · intro k us pv o eq
    obtain ⟨inner,n,hx,ref,idx,own,ro⟩ := pt k us pv o eq
    refine ⟨inner,n,hx,ref.mono_view le,idx,fun ho => hR _ _ _ le (own ho),?_⟩
    intro r hr
    obtain ⟨id,hpid,fr⟩ := ro r hr
    exact ⟨id,hpid,fun live => (fr live).map_R le hR⟩
  · intro k us pv n d o eq
    obtain ⟨inner,ref,val,own,ro⟩ := ps k us pv n d o eq
    refine ⟨inner,ref.mono_view le,val,fun ho => hR _ _ _ le (own ho),?_⟩
    intro r hr
    obtain ⟨id,hpid,fr⟩ := ro r hr
    exact ⟨id,hpid,fun live => (fr live).map_R le hR⟩

theorem EntryStep.mono_log {p h pools atoms log log' R R' v e}
    (step : EntryStep p h pools atoms log R v e) (ext : PackLogExt log log')
    (hR : ∀ w e', R w e' → R' w e') :
    EntryStep p h pools atoms log' R' v e := by
  obtain ⟨pd,a,sat,slots⟩ := step
  refine ⟨pd,a,sat.mono_log ext,?_⟩
  intro j t x gt gx
  obtain ⟨ptr,pt,ps⟩ := slots j t x gt gx
  refine ⟨ptr.mono_log ext hR,?_,?_⟩
  · intro k us pv o eq
    obtain ⟨inner,n,hx,ref,idx,own,ro⟩ := pt k us pv o eq
    refine ⟨inner,n,hx,ref.mono_log ext,idx,fun ho => hR _ _ (own ho),?_⟩
    intro r hr
    obtain ⟨id,hpid,fr⟩ := ro r hr
    exact ⟨id,hpid,fun live => (fr live).mono_log ext hR⟩
  · intro k us pv n d o eq
    obtain ⟨inner,ref,val,own,ro⟩ := ps k us pv n d o eq
    refine ⟨inner,ref.mono_log ext,val,fun ho => hR _ _ (own ho),?_⟩
    intro r hr
    obtain ⟨id,hpid,fr⟩ := ro r hr
    exact ⟨id,hpid,fun live => (fr live).mono_log ext hR⟩

/-- Greatest fixed point (Tarski post-fixed point) of `EntryStep`: current-heap
payload, pointer, nested-slot, and hidden-capability visibility for a live pack. -/
def OwnedEntry (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (v : View) (e : PackEntry) : Prop :=
  ∃ R : View → PackEntry → Prop,
    (∀ w en, R w en → EntryStep p h pools atoms log R w en) ∧ R v e

abbrev PoolPtrBacked (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (pid : Nat) (r : ByteRange) (u : ElemTy Nat) (v : View) : Prop :=
  PoolPtrBackedWith p h pools atoms log (OwnedEntry p h pools atoms log) pid r u v

abbrev PointerVisible (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (i : Inst) (cur eff : View) (v : V) (x : RawVal) : Prop :=
  PointerVisibleWith p h pools atoms log (OwnedEntry p h pools atoms log) i cur eff v x

abbrev FrozenPack (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (v : View) (pid : Nat) (e : PackEntry) : Prop :=
  FrozenPackWith p h pools atoms log (OwnedEntry p h pools atoms log) v pid e

theorem OwnedEntry.unfold {p h pools atoms log v e} (own : OwnedEntry p h pools atoms log v e) :
    EntryStep p h pools atoms log (OwnedEntry p h pools atoms log) v e := by
  obtain ⟨R,post,hr⟩ := own
  exact (post v e hr).map_R (View.refl _) fun w w' e' le h => by
    refine ⟨fun u en => ∃ u0, u0.le u ∧ R u0 en, ?_, w, le, h⟩
    intro u en ⟨u0,u0le,h0⟩
    exact (post u0 en h0).map_R u0le fun a b e'' ab ha => ⟨a, ab, ha⟩

theorem OwnedEntry.mono {p h pools atoms log v v' e}
    (own : OwnedEntry p h pools atoms log v e) (le : v.le v') :
    OwnedEntry p h pools atoms log v' e := by
  obtain ⟨R,post,hr⟩ := own
  refine ⟨fun u en => ∃ u0, u0.le u ∧ R u0 en, ?_, v, le, hr⟩
  intro u en ⟨u0,u0le,h0⟩
  exact (post u0 en h0).map_R u0le fun a b e'' ab ha => ⟨a, ab, ha⟩

theorem OwnedEntry.fold {p h pools atoms log v e}
    (step : EntryStep p h pools atoms log (OwnedEntry p h pools atoms log) v e) :
    OwnedEntry p h pools atoms log v e := by
  let R' : View → PackEntry → Prop := fun w en => OwnedEntry p h pools atoms log w en ∨ (w = v ∧ en = e)
  refine ⟨R', ?_, .inr ⟨rfl,rfl⟩⟩
  intro w en hr
  rcases hr with old | ⟨rfl,rfl⟩
  · exact old.unfold.map_R (View.refl _) fun a b e' ab ha => .inl (ha.mono ab)
  · exact step.map_R (View.refl _) fun a b e' ab ha => .inl (ha.mono ab)

theorem OwnedEntry.mono_log {p h pools atoms log log' v e}
    (own : OwnedEntry p h pools atoms log v e) (ext : PackLogExt log log') :
    OwnedEntry p h pools atoms log' v e := by
  obtain ⟨R,post,hr⟩ := own
  refine ⟨R, fun w en h => (post w en h).mono_log ext (fun _ _ x => x), hr⟩

theorem PoolPtrBackedWith.read {p h pools atoms log R pid r u v}
    (back : PoolPtrBackedWith p h pools atoms log R pid r u v)
    (ok : h.Consistent p.wordWidth) (live : PoolLive pools pid) {off n}
    (lo : r.lo ≤ off) (hi : off + n ≤ r.hi)
    (writes : ∀ pe, pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le v) :
    h.readBytesAtView v r.loc off n = h.raw.readBytes r.loc off n := by
  have seen : RangeVisible h r v := by
    rcases live with eq | ⟨pe,get,alive⟩
    · exact (back.static eq).2.2
    have dyn := back.dynamic pe get alive
    cases mode : pe.mode <;> rw [mode] at dyn
    · rw [View.le_iff_join_eq.mp (writes pe get mode)] at dyn
      exact dyn.2.2.2
    · exact dyn.2.2
  exact seen.read ok lo hi

theorem PoolPtrBacked.mono {p h pools atoms log pid r u v v'}
    (back : PoolPtrBacked p h pools atoms log pid r u v)
    (le : v.le v') : PoolPtrBacked p h pools atoms log pid r u v' :=
  back.map_R le fun _ _ _ le' own => own.mono le'

theorem PoolPtrBacked.mono_log {p h pools atoms log log' pid r u v}
    (back : PoolPtrBacked p h pools atoms log pid r u v) (ext : PackLogExt log log') :
    PoolPtrBacked p h pools atoms log' pid r u v :=
  PoolPtrBackedWith.mono_log back ext fun _ _ own => own.mono_log ext

theorem PointerVisible.mono {p h pools atoms log i cur cur' eff eff' v x}
    (vis : PointerVisible p h pools atoms log i cur eff v x)
    (hcur : cur.le cur') (heff : eff.le eff') :
    PointerVisible p h pools atoms log i cur' eff' v x :=
  vis.map_R hcur heff fun _ _ _ le' own => own.mono le'

theorem PointerVisible.mono_log {p h pools atoms log log' i cur eff v x}
    (vis : PointerVisible p h pools atoms log i cur eff v x) (ext : PackLogExt log log') :
    PointerVisible p h pools atoms log' i cur eff v x :=
  PointerVisibleWith.mono_log vis ext fun _ _ own => own.mono_log ext

theorem FrozenPack.mono {p h pools atoms log v v' pid e}
    (pack : FrozenPack p h pools atoms log v pid e) (le : v.le v') :
    FrozenPack p h pools atoms log v' pid e :=
  pack.map_R le fun _ _ _ le' own => own.mono le'

theorem FrozenPack.mono_log {p h pools atoms log log' v pid e}
    (pack : FrozenPack p h pools atoms log v pid e) (ext : PackLogExt log log') :
    FrozenPack p h pools atoms log' v pid e :=
  FrozenPackWith.mono_log pack ext fun _ _ own => own.mono_log ext

def ValVisible (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable) (log : PackLog)
    (i : Inst) (cur eff : View) : V → RawVal → Prop
  | .packTag k ps pv owner, .word n =>
    ∃ e, DomLogRefAt pools cur log i k ps pv e ∧ e.armIdx = n.toNat ∧
      match owner with
      | .own => OwnedEntry p h pools atoms log cur e
      | .ro pr => ∃ pid, i.poolId pr = some pid ∧
          (PoolLive pools pid → FrozenPack p h pools atoms log cur pid e)
  | .packTag .., _ => False
  | .packSlot k ps pv j dep owner, x =>
    let v := if dep then eff else cur
    ∃ e, DomLogRefAt pools v log i k ps pv e ∧ listGet e.slotVals j = some x ∧
      match owner with
      | .own => OwnedEntry p h pools atoms log v e
      | .ro pr => ∃ pid, i.poolId pr = some pid ∧
          (PoolLive pools pid → FrozenPack p h pools atoms log v pid e)
  | t, x => PointerVisible p h pools atoms log i cur eff t x

theorem ValVisible.mono {p h pools atoms log i cur cur' eff eff' v x}
    (vis : ValVisible p h pools atoms log i cur eff v x)
    (hcur : cur.le cur') (heff : eff.le eff') :
    ValVisible p h pools atoms log i cur' eff' v x := by
  cases v with
  | packTag k ps pv owner =>
    cases x with
    | word n =>
      obtain ⟨e,ref,idx,extra⟩ := vis
      refine ⟨e,ref.mono_view hcur,idx,?_⟩
      cases owner with
      | own => exact extra.mono hcur
      | ro pr =>
        obtain ⟨pid,id,fr⟩ := extra
        exact ⟨pid,id,fun live => (fr live).mono hcur⟩
    | _ => exact False.elim vis
  | packSlot k ps pv j dep owner =>
    obtain ⟨e,ref,slot,extra⟩ := vis
    have hview : (if dep then eff else cur).le (if dep then eff' else cur') := by
      cases dep
      · exact hcur
      · exact heff
    refine ⟨e,ref.mono_view hview,slot,?_⟩
    cases owner with
    | own => exact extra.mono hview
    | ro pr =>
      obtain ⟨pid,id,fr⟩ := extra
      exact ⟨pid,id,fun live => (fr live).mono hview⟩
  | ptr _ _ _ _ => exact PointerVisible.mono vis hcur heff
  | closure _ _ _ _ => exact PointerVisible.mono vis hcur heff
  | _ => trivial

theorem ValVisible.mono_log {p h pools atoms log log' i cur eff v x}
    (vis : ValVisible p h pools atoms log i cur eff v x) (ext : PackLogExt log log') :
    ValVisible p h pools atoms log' i cur eff v x := by
  cases v with
  | packTag k ps pv owner =>
    cases x with
    | word n =>
      obtain ⟨e,ref,idx,extra⟩ := vis
      refine ⟨e,ref.mono_log ext,idx,?_⟩
      cases owner with
      | own => exact extra.mono_log ext
      | ro pr =>
        obtain ⟨pid,id,fr⟩ := extra
        exact ⟨pid,id,fun live => (fr live).mono_log ext⟩
    | _ => exact False.elim vis
  | packSlot k ps pv j dep owner =>
    obtain ⟨e,ref,slot,extra⟩ := vis
    refine ⟨e,ref.mono_log ext,slot,?_⟩
    cases owner with
    | own => exact extra.mono_log ext
    | ro pr =>
      obtain ⟨pid,id,fr⟩ := extra
      exact ⟨pid,id,fun live => (fr live).mono_log ext⟩
  | ptr _ _ _ _ => exact PointerVisible.mono_log vis ext
  | closure _ _ _ _ => exact PointerVisible.mono_log vis ext
  | _ => trivial

structure RwSlice.Sat (p : Prog) (h : ViewHeap) (pools : PoolTable) (atoms : AtomicTable)
    (log : PackLog) (lastWrite : View) (bytes : WorldPerm) (r : RwSlice) : Prop where
  view : r.initView.le h.maxView
  block : ∃ b, h.raw.getBlock r.loc = some b ∧ (r.lo < r.hi → b.isStatic = false)
  copy : r.ty.isCopy p.schema p.packs = true
  covered : ∀ i, r.lo ≤ i → i < r.hi → bytes.lookup (.slot r.loc i) = .share .one
  initialized : ∀ tid frame, ElemRangeVisible p h pools atoms log (OwnedEntry p h pools atoms log)
    tid frame (lastWrite.join r.initView) false r.toByteRange r.ty .empty

structure PoolTableWf (p : Prog) (h : ViewHeap) (log : PackLog) (pools : PoolTable)
    (atoms : AtomicTable) (global : WorldPerm) : Prop where
  static : pools.find? 0 = none
  staticCap : global.lookup (.poolCap 0) = .empty ∨ global.lookup (.poolCap 0) = .imm
  permanent : ∀ s ∈ p.statics, ∃ l, h.raw.staticLocs.lookup s.id = some l ∧
    ∀ tid frame, ElemRangeVisible p h pools atoms log (OwnedEntry p h pools atoms log) tid frame .empty
      false ⟨l,0,s.bytes.length⟩ (Static.resolved s.elemTy) .empty
  authority : ∀ pid, global.lookup (.poolCap pid) ≠ .empty → PoolLive pools pid
  destroyed : ∀ pid, global.lookup (.poolDead pid) ≠ .empty →
    ∃ pe, pools.find? pid = some pe ∧ pe.alive = false
  present : ∀ pid l i, global.lookup (.reclaim pid l i) ≠ .empty → ∃ pe, pools.find? pid = some pe
  tickets : ∀ pid pe, pools.find? pid = some pe → pe.Tickets pid global
  writes : ∀ pid pe, pools.find? pid = some pe → pe.mode = .rw → pe.Writes h
  frozen : ∀ pid pe sync, pools.find? pid = some pe → pe.mode = .ro sync →
    ∀ elem ∈ pe.roOwned, elem.initView.le h.maxView ∧ BytesVisible h elem.world elem.initView
  entries : ∀ pid pe, pools.find? pid = some pe →
    match pe.mode with
    | .rw => pe.roOuter = .empty ∧ pe.roOwned = [] ∧
        pe.rwSlices.Pairwise (fun a b => ∀ l k, a.Covers l k → ¬ b.Covers l k) ∧
        (pe.alive = true →
          ∀ r ∈ pe.rwSlices, RwSlice.Sat p h pools atoms log pe.lastWriteView pe.rwBytes r)
    | .ro _ => pe.rwBytes = .empty ∧ pe.rwSlices = [] ∧
        pe.roOwned.Pairwise (fun a b => a.range.loc ≠ b.range.loc ∨
          a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo) ∧
        (∀ elem ∈ pe.roOwned, elem.range.lo < elem.range.hi ∧ elem.initView.le h.maxView ∧
          (∀ k, elem.range.lo ≤ k → k < elem.range.hi → pe.roOuter.lookup (.slot elem.range.loc k) = .share .one) ∧
          (∀ inner, (elem.world.lookup (.poolCap inner)).isReadable = true → inner ∈ pe.frozenCaps)) ∧
        (pe.alive = true → ∀ inner ∈ pe.frozenCaps,
          ∃ elem ∈ pe.roOwned, (elem.world.lookup (.poolCap inner)).isReadable = true)

def AtomicObjectElemOk (p : Prog) (ty : AtomicTy Nat) (elem : ElemTy Nat) : Prop :=
  match ty with
  | .scalar w => elem = .bits (.int w)
  | .pair128 t => elem = .data t []
  | .ptr pid ps => ∀ env, index p = some env →
      ∃ pd row rep target, env.packIndex.get pid = some pd ∧ pd.isCopy = true ∧
        ps.length = pd.poolArity ∧ ps.length ≤ 1 ∧
        env.reps.get pid = some row ∧ row.toList = [⟨rep, some target⟩] ∧
        (rep = .ptr ∨ rep = .optPtr) ∧ elem = .pack pid ps [rep]

def AtomicEncoding (p : Prog) (h : ViewHeap) (log : PackLog) (pools : PoolTable)
    (atoms : AtomicTable) (m : MemMsg) : AtomicTy Nat → ElemTy Nat → Prop
  | .scalar w, t => t = .bits (.int w) ∧ ∃ x, m.bytes = encodeWidth w x
  | .pair128 k, t => t = .data k [] ∧ ∃ x y,
      m.bytes = encodeWidth .u64 x ++ encodeWidth .u64 y
  | .ptr pid ps, t => ∃ k e pd a rep, t = .pack pid ps [rep] ∧
      listGet log k = some e ∧ ConcEntrySat p h.raw pools log e pd a ∧ e.pid = pid ∧
      DomPoolsAt pools m.relView ps e.pools ∧
      StoredDisc [rep] pd.disc ∧ (rep = .ptr ∨ rep = .optPtr) ∧
      h.raw.slotBytes p.wordWidth [rep] e.slotVals = some m.bytes ∧
      OwnedEntry p h pools atoms log m.relView e ∧
      ((∀ q ∈ ps, PoolLive pools q) →
        Conc.decodeSlotBytes p.wordWidth h.raw [rep] m.bytes = some e.slotVals ∧
        (∀ l off, RawVal.ptr l off ∈ e.slotVals →
          ∃ b, h.raw.getBlock l = some b ∧ b.alive = true ∧ off < b.size) ∧
        ∀ j v x, listGet a.valTypes j = some v → listGet e.slotVals j = some x →
          ValVisible p h pools atoms log e.armInst m.relView m.relView (v.mapPool e.ref) x)

structure AtomicTableWf (p : Prog) (h : ViewHeap) (log : PackLog)
    (pools : PoolTable) (atoms : AtomicTable) : Prop where
  generation : ∀ m ∈ h.msgs, m.isAtomic = true → m.phaseId ≤ h.phases.generation
  activeGen : ∀ l i ph, h.phases.active.find? (l,i) = some ph → ph.phaseId ≤ h.phases.generation
  active : ∀ l i ph, h.phases.active.find? (l,i) = some ph →
    ∃ a, atoms.find? ph.phaseId = some a ∧ a.loc = l ∧ a.phase = ph ∧
      ph.off ≤ i ∧ i < ph.off + ph.width
  objects : ∀ k a, atoms.find? k = some a → a.phase.phaseId = k ∧
    a.phase.width = a.ty.byteWidth p.wordWidth ∧
    AtomicObjectElemOk p a.ty a.elem ∧
    h.phases.lookupObject a.loc a.phase.off a.phase.width = some a.phase
  latest : ∀ k a, atoms.find? k = some a → ∃ m ∈ h.msgs,
    m.matchesObject a.loc a.phase.off a.phase.width k = true ∧
    m.ts = h.maxTsRange a.loc a.phase.off a.phase.width ∧
    h.raw.readBytes a.loc a.phase.off a.phase.width = some m.bytes
  shape : ∀ k a, atoms.find? k = some a → ∀ m ∈ h.msgs, m.isAtomic = true → m.phaseId = k →
    m.loc = a.loc ∧ m.off = a.phase.off ∧ m.bytes.length = a.phase.width
  messages : ∀ k a, atoms.find? k = some a → ∀ m ∈ h.msgs,
    m.matchesObject a.loc a.phase.off a.phase.width k = true →
      m.bytes.length = a.phase.width ∧ m.relView.le h.maxView ∧
      AtomicEncoding p h log pools atoms m a.ty a.elem

structure CodeAddrsOk (p : Prog) (code : List (FuncId × PhysAddr)) : Prop where
  keys : (code.map Prod.fst).Nodup
  values : (code.map Prod.snd).Nodup
  bounds : ∀ x ∈ code, 0 < x.2 ∧ x.2 < p.wordWidth.maxAddr
  covers : ∀ f ∈ p.funcs, ∃ addr, code.lookup f.id = some addr

structure FreshKeys (nextTid : Nat) (threads : SortedMap Nat ThreadState) (global : WorldPerm) : Prop where
  freshTid : ∀ tid, nextTid ≤ tid →
    (∀ f, global.lookup (.stackTop tid f) = .empty) ∧
    global.lookup (.effect .sync tid) = .empty ∧ global.lookup (.threadHandle tid) = .empty
  freshFrame : ∀ tid t f, threads.find? tid = some t → t.nextFrameId ≤ f →
    global.lookup (.stackTop tid f) = .empty

theorem FreshKeys.insert {n ts w k t} {u : ThreadState} (ok : FreshKeys n ts w)
    (get : ts.find? k = some t) (next : u.nextFrameId = t.nextFrameId) :
    FreshKeys n (ts.insert k u) w := by
  refine ⟨ok.freshTid,?_⟩
  intro j b f hit bound
  by_cases eq : j = k
  · subst j
    rw [SortedMap.find?_insert_same] at hit
    cases hit
    exact ok.freshFrame k t f get (next ▸ bound)
  rw [SortedMap.find?_insert_ne _ _ eq] at hit
  exact ok.freshFrame j b f hit bound

theorem FreshKeys.change {n ts w w'} (ok : FreshKeys n ts w)
    (keys : ∀ k, (match k with
      | .stackTop .. | .effect .sync _ | .threadHandle _ => True
      | _ => False) → (w' : WorldPerm).lookup k = w.lookup k) : FreshKeys n ts w' := by
  constructor
  · intro j le
    obtain ⟨a,b,c⟩ := ok.freshTid j le
    exact ⟨fun f => (keys _ trivial).trans (a f),(keys _ trivial).trans b,(keys _ trivial).trans c⟩
  exact fun j t f hit le => (keys _ trivial).trans (ok.freshFrame j t f hit le)

structure ConcHeapSat (p : Prog) (s : ConcState) (log : PackLog)
    (pools : PoolTable) (atoms : AtomicTable) (global : WorldPerm) : Prop extends FreshKeys s.nextTid s.threads global where
  consistent : s.heap.Consistent p.wordWidth
  code : CodeAddrsOk p s.heap.raw.codeAddrs
  history : ConcPackLogWf p pools log
  heap : HeapSat p s.heap.raw global
  loans : PoolTableWf p s.heap log pools atoms global
  atomic : AtomicTableWf p s.heap log pools atoms
  atomicSlots : ∀ l i ph, s.heap.phases.active.find? (l,i) = some ph →
    ∃ d, global.lookup (.slot l i) = .atomic d (ph.off,ph.width)
  positive : 0 < s.nextAddr
  water : Conc.highWater s.heap.raw 0 ≤ s.nextAddr
  fence : s.heap.scFenceView.le s.heap.maxView
  sc : s.heap.scLoc.le s.heap.maxView
  sliceInitBound : ∀ k v, s.heap.sliceInit.find? k = some v → v.le s.heap.maxView
  fieldOriginsBound : ∀ k entry, s.heap.fieldOrigins.find? k = some entry →
    entry.originView.le s.heap.maxView
  featSound : ∀ f, global.lookup (.feat f) = .imm → s.caps f = true


/-! Schedules constrain only decisions supplied by the scheduler. In particular
a winning CAS must read the latest message, even on a relaxed success. -/

def CasChoice (p : Prog) (s : ConcState) (t : ThreadState) (c : SchedChoice)
    (ty : AtomicTy PoolRef) (weak : Bool) (succ fail : SyncOrder) (r : Nat)
    (expected : List VReg) : Prop :=
  c.pickTs = 0 ∨
    ∃ m, Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs .relaxed = some m ∧
      ∀ types ft old vs, collectProgTypes p = some types → types.get t.funcId = some ft →
        Conc.atomRead p.wordWidth ft s.heap.raw r ty m.bytes = some old →
        expected.mapM t.regs.find? = some vs →
        let wins := decide (old = vs) && !(weak && c.spuriousFail)
        let ord := if wins then succ else fail
        s.heap.eligibleAtomicMsg (t.effView r) m.loc m.off (ty.byteWidth p.wordWidth) m.phaseId
          (decide (ord = .seqCst)) m = true ∧
        (wins = true → m.ts = s.heap.maxTsRange m.loc m.off (ty.byteWidth p.wordWidth))

def AdmissibleChoice (p : Prog) (s : ConcState) (c : SchedChoice) : Prop :=
  s.status = .running ∧ ∃ t, s.threads.find? c.tid = some t ∧ t.tid = c.tid ∧
    t.completed = none ∧ t.joined = false ∧
    match t.expr with
    | .threadJoin r .. => ∃ k child vs, t.nat r = some k ∧ k ≠ t.tid ∧
        s.threads.find? k = some child ∧ child.completed = some vs ∧ child.joined = false
    | .step (.effect (.atomicLoad ty ord _ r ..)) _ => c.pickTs = 0 ∨
        (Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs ord).isSome = true
    | .step (.effect (.atomicCas ty weak succ fail _ r _ exp ..)) _ =>
        CasChoice p s t c ty weak succ fail r exp
    | .step (.mem (.pushStack n a ..)) _ =>
        ∀ addr, c.allocAddr = some addr → (s.heap.raw.allocBlock p.wordWidth addr n a true).isSome = true
    | _ => True

structure ViewWf (h : ViewHeap) (t : ThreadState) (w : WorldPerm) : Prop where
  release : t.relView.le t.curView
  current : t.curView.le t.acqView
  acquire : t.acqView.le h.maxView
  readable : BytesVisible h w t.curView

theorem ViewWf.effective {h t w} (wf : ViewWf h t w) (r) : (t.effView r).le t.acqView :=
  View.join_le wf.current (t.deps.get_le r)

structure FuncTypes.Agrees (ft : FuncTypes) (x : Ctx) : Prop where
  values : ∀ r v, x.val r = some v → ft.valTy r = some v
  caps : ∀ k c, x.cap k = some c → ft.capTy k = some c

def Inst.RealizesQuant (i : Inst) (q : FuncQuant) : Prop :=
  (∀ s v, v ∈ q.forallNoms.get s → ∃ n, i.evalNom s v = some n) ∧
  (∀ v ∈ q.forallPos, ∃ n, i.pos.find? v = some n) ∧
  ∀ v ∈ q.forallShares, ∃ d, i.shares.find? v = some d

structure RetSpec where
  vals : List V
  caps : List C
  ex : NomQuant
  inst : Inst
  stripSync : Bool := false

structure InstExt (base : Inst) (ex : NomQuant) (ext : Inst) : Prop where
  noms : ∀ s n, n ∉ ex.toNomSet.get s → ext.evalNom s n = base.evalNom s n
  pos : ∀ n, n ∉ ex.pos → ext.pos.find? n = base.pos.find? n
  shares : ∀ n, ext.shares.find? n = base.shares.find? n
  realizes : ext.RealizesQuant {forallNoms := ex.toNomSet, forallPos := ex.pos}

structure InstAgreesSubst (callerInst : Inst) (σ : CallSubst) (q : FuncQuant)
    (calleeInst : Inst) : Prop where
  realizes : calleeInst.RealizesQuant q
  noms : ∀ s n, n ∈ q.forallNoms.get s → ∃ a, (σ.bindings s).lookup n = some a ∧
    callerInst.evalAtom s a = calleeInst.evalAtom s (s.var n)
  pos : ∀ n ∈ q.forallPos, ∃ e, σ.pos.lookup n = some e ∧
    callerInst.evalPos e = calleeInst.pos.find? n
  shares : ∀ n ∈ q.forallShares, ∃ e, σ.shares.lookup n = some e ∧
    callerInst.evalShare e = calleeInst.shares.find? n

def ValTy.isThreadId {P : Type} : ValTy P → Bool
  | .threadId _ => true
  | _ => false

theorem ValVisible.of_noDep {p h pools atoms log i cur eff eff' v x}
    (noDep : v.isDep = false) (vis : ValVisible p h pools atoms log i cur eff v x) :
    ValVisible p h pools atoms log i cur eff' v x := by
  cases v with
  | packSlot _ _ _ _ dep _ =>
    dsimp only [ValTy.isDep] at noDep
    subst dep; exact vis
  | ptr _ owner _ _ =>
    cases owner with
    | cell _ => exact vis
    | pool _ dep =>
      dsimp only [ValTy.isDep] at noDep
      subst dep; cases x <;> exact vis
  | closure _ _ _ _ => cases x <;> exact vis
  | packTag _ _ _ _ => cases x <;> exact vis
  | _ => exact vis

namespace RetSpec

def ofFunc (f : Func) (i : Inst) : RetSpec :=
  ⟨f.retVals, f.retCaps, f.quant.existsQuant, i, false⟩

def resources (rs : RetSpec) :=
  if rs.stripSync then rs.caps.filter (fun c => !decide (c = .effect .sync)) else rs.caps

def HandleSpec (p : Prog) : Option (Nat → FuncId → Inst → Prop) → Inst → C → Prop
  | some H, i, .threadHandle v fn σ => ∃ tid f ci, i.evalNom .handle v = some tid ∧
      p.lookupFunc? fn = some f ∧ InstAgreesSubst i σ f.quant ci ∧ H tid fn ci
  | _, _, _ => True

def ValMatches (p : Prog) (h : ViewHeap) (log : PackLog) (pools : PoolTable)
    (atoms : AtomicTable) (cur : View) (i : Inst) :
    List V → List RawVal → List View → Prop
  | [], [], [] => True
  | t :: ts, v :: vs, e :: es =>
      ConcValSat p h.raw pools log i t v ∧ ValVisible p h pools atoms log i cur e t v ∧
      ValMatches p h log pools atoms cur i ts vs es
  | _, _, _ => False

def SatisfiesAt (p : Prog) (h : ViewHeap) (log : PackLog) (pools : PoolTable)
    (atoms : AtomicTable) (tid frame : Nat) (cur : View) (rs : RetSpec)
    (vs : List RawVal) (effs : List View) (w : WorldPerm)
    (H : Option (Nat → FuncId → Inst → Prop) := none) : Prop :=
  ∃ i, InstExt rs.inst rs.ex i ∧
    ValMatches p h log pools atoms cur i rs.vals vs effs ∧
    CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur i rs.resources w ∧
    (∀ c ∈ rs.resources, CapLinked p.wordWidth h pools atoms i cur c) ∧
    (∀ c ∈ rs.resources, HandleSpec p H i c)

def Satisfies (p : Prog) (h : ViewHeap) (log : PackLog) (pools : PoolTable)
    (atoms : AtomicTable) (tid frame : Nat) (cur : View) (rs : RetSpec)
    (vs : List RawVal) (w : WorldPerm)
    (H : Option (Nat → FuncId → Inst → Prop) := none) : Prop :=
  ∃ i, InstExt rs.inst rs.ex i ∧
    ListMatches (fun t x => ConcValSat p h.raw pools log i t x ∧
      ValVisible p h pools atoms log i cur cur t x) rs.vals vs ∧
    CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur i rs.resources w ∧
    (∀ c ∈ rs.resources, CapLinked p.wordWidth h pools atoms i cur c) ∧
    (∀ c ∈ rs.resources, HandleSpec p H i c)

theorem SatisfiesAt.toSatisfies {p h log pools atoms tid frame cur rs vs effs w H}
    (noDep : ∀ v ∈ rs.vals, v.isDep = false)
    (sat : SatisfiesAt p h log pools atoms tid frame cur rs vs effs w H) :
    Satisfies p h log pools atoms tid frame cur rs vs w H := by
  obtain ⟨i,ext,vals,res,linked,handles⟩ := sat
  refine ⟨i,ext,?_,res,linked,handles⟩
  generalize rs.vals = ts at vals noDep ⊢
  induction ts generalizing vs effs with
  | nil =>
    cases vs with
    | nil => trivial
    | cons _ _ => cases effs <;> cases vals
  | cons t ts ih =>
    cases vs with
    | nil => cases effs <;> cases vals
    | cons v vs =>
      cases effs with
      | nil => cases vals
      | cons e es =>
        exact ⟨⟨vals.1,ValVisible.of_noDep (noDep _ (.head _)) vals.2.1⟩,
          ih vals.2.2 (fun _ m => noDep _ (.tail _ m))⟩

theorem Satisfies.mono {p h log pools atoms tid frame cur rs vs w H} {h' : ViewHeap} {log' pools' atoms' cur'}
    (old : Satisfies p h log pools atoms tid frame cur rs vs w H) (le : cur.le cur')
    (val : ∀ i t x, InstExt rs.inst rs.ex i → ConcValSat p h.raw pools log i t x →
      ValVisible p h pools atoms log i cur cur t x →
      ConcValSat p h'.raw pools' log' i t x ∧ ValVisible p h' pools' atoms' log' i cur cur t x)
    (caps : ∀ i, InstExt rs.inst rs.ex i →
      CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur i rs.resources w →
      CapListVis p h' pools' atoms' log' (OwnedEntry p h' pools' atoms' log') tid frame cur i rs.resources w)
    (link : ∀ i, InstExt rs.inst rs.ex i → ∀ c ∈ rs.resources, CapLinked p.wordWidth h pools atoms i cur c →
      CapLinked p.wordWidth h' pools' atoms' i cur c) :
    Satisfies p h' log' pools' atoms' tid frame cur' rs vs w H := by
  obtain ⟨i,ext,vals,res,linked,handles⟩ := old
  refine ⟨i,ext,?_,(caps i ext res).map_R le (fun _ z => z.mono le),
    fun c m => (link i ext c m (linked c m)).mono le,handles⟩
  generalize rs.vals = ts at vals ⊢
  induction ts generalizing vs with
  | nil => cases vs <;> exact vals
  | cons t ts ih =>
    cases vs with
    | nil => cases vals
    | cons x xs =>
      obtain ⟨sat,vis⟩ := val i t x ext vals.1.1 vals.1.2
      exact ⟨⟨sat,vis.mono le le⟩,ih vals.2⟩

def Refines (p : Prog) (src dst : RetSpec) : Prop :=
  (src.stripSync = true → dst.stripSync = true) ∧
  src.vals.map ValTy.isThreadId = dst.vals.map ValTy.isThreadId ∧
  ∀ H h log pools atoms tid frame cur vs effs w,
    src.SatisfiesAt p h log pools atoms tid frame cur vs effs w H →
    ∃ w', (if dst.stripSync ∧ !src.stripSync then
      w' = w ∨ PCM.op w' (.effectPerm .sync tid) = some w else w' = w) ∧
      dst.SatisfiesAt p h log pools atoms tid frame cur vs effs w' H

theorem Refines.refl (p rs) : Refines p rs rs := by
  refine ⟨id,rfl,fun _ _ _ _ _ _ _ _ _ _ w sat => ⟨w,?_,sat⟩⟩
  split
  · exact .inl rfl
  · rfl

theorem Refines.trans {p a b c} (ab : Refines p a b) (bc : Refines p b c) : Refines p a c := by
  refine ⟨fun h => bc.1 (ab.1 h),ab.2.1.trans bc.2.1,?_⟩
  intro H h log pools atoms tid frame cur vs effs w sat
  obtain ⟨u,first,mid⟩ := ab.2.2 H _ _ _ _ _ _ _ _ _ _ sat
  obtain ⟨v,last,result⟩ := bc.2.2 H _ _ _ _ _ _ _ _ _ _ mid
  refine ⟨v,?_,result⟩
  have x := ab.1
  have y := bc.1
  cases ha : a.stripSync <;> cases hb : b.stripSync <;> cases hc : c.stripSync <;>
    rw [ha,hb] at first <;> rw [hb,hc] at last
  all_goals first
    | exact False.elim (Bool.false_ne_true (hb.symm.trans (x ha)))
    | exact False.elim (Bool.false_ne_true (hc.symm.trans (y hb)))
    | exact Eq.trans last first
    | change u = w at first; subst u; exact last
    | change v = u at last; subst v; exact first

end RetSpec

def hwStackBytes (stk : List (Loc × Nat)) := (stk.map Prod.snd).sum

def StackMatches (i : Inst) (x : Ctx) (stk : List (Loc × Nat)) : Prop :=
  (∀ k d sv, x.cap k = some (.stackTop d sv) → d = stk.length) ∧
  (∀ k c l h d n a prev next, x.cap k = some (.stackFrame c l h d n a prev next) →
    ∃ loc, i.evalNom .cell c = some loc ∧ listGet stk.reverse d = some (loc,n)) ∧
  ∀ d loc n, listGet stk.reverse d = some (loc,n) →
    ∃ k c l h a prev next, x.cap k = some (.stackFrame c l h d n a prev next) ∧
      i.evalNom .cell c = some loc

namespace TypeReplay

/- Each constructor records the actual successful verifier edge and agreement
at its source. Both sides of a lexical checkpoint are checked. -/
mutual
inductive CheckedExpr (p : Env) (f : Func) (ft : FuncTypes) : Ctx → Expr → Prop where
  | step {x i next y} : ft.Agrees x → step p x i = some y →
      CheckedExpr p f ft y next → CheckedExpr p f ft x (.step i next)
  | call {x k vs cs ds es σ q next y} : ft.Agrees x →
      caller p x k vs cs ds es σ q = some y → CheckedExpr p f ft y next →
      CheckedExpr p f ft x (.call k vs cs ds es σ q next)
  | threadJoin {x r c vs cs q next h fn σ y sig z} : ft.Agrees x →
      x.take c = some (.threadHandle h fn σ,y) → y.isV r (.threadId h) = true →
      child p fn = some sig → outputs y sig vs cs σ q = some z →
      CheckedExpr p f ft z next → CheckedExpr p f ft x (.threadJoin r c vs cs q next)
  | jp {x j vs cs} {q : NomQuant} {body cont a b tc tp} : ft.Agrees x →
      tc = (if x.names.stackCells.isEmpty then [] else q.cells) →
      tp = (if x.stackPos.isEmpty then [] else q.pos) →
      bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []}
        vs cs q tc tp = some a →
      CheckedExpr p f ft a body → verifyExpr p f a body = some b →
      CheckedExpr p f ft (b.unwind {x.toScope with joins := x.joins.put j (ports vs cs q tc tp)}
        x.undo) cont → CheckedExpr p f ft x (.jp j vs cs q body cont)
  | loop {x vs cs} {w : ExistsWits} {ds es q body a b tc tp target} : ft.Agrees x →
      tc = (w.cells.filterMap fun (k,c) => if x.names.stackCells.contains c then some k else none) →
      tp = (w.pos.filterMap fun (k,e) => if x.stackPos.contains e.baseVar then some k else none) →
      target = ports ds es q tc tp →
      complete x target vs cs w = some a →
      bindPorts p {a with loop := some target} ds es q tc tp = some b →
      CheckedExpr p f ft b body → CheckedExpr p f ft x (.loop vs cs w ds es q body)
  | branch {x cond} {arms : List Expr} {y specs z} : ft.Agrees x →
      narrow p x arms.length cond = some (y,specs) → ft.Agrees y →
      specs.foldlM reserve y = some z → CheckedArms p f ft z arms specs →
      CheckedExpr p f ft x (.branch cond arms)
  | terminal {x : Ctx} {e : Expr} : ft.Agrees x →
      (match e with
      | .jmp .. | .contLoop .. | .tailCall .. | .ret .. | .exit .. | .trap .. => True
      | _ => False) → CheckedExpr p f ft x e

inductive CheckedArms (p : Env) (f : Func) (ft : FuncTypes) : Ctx → List Expr → List Arm → Prop where
  | nil {x : Ctx} : ft.Agrees x → CheckedArms p f ft x [] []
  | cons {x e es a rest y z} : ft.Agrees x → activate x a = some y →
      CheckedExpr p f ft y e → verifyExpr p f y e = some z →
      CheckedArms p f ft (z.unwind x.toScope x.undo) es rest →
      CheckedArms p f ft x (e::es) (a::rest)
end

namespace CheckedExpr
variable {p : Env} {f : Func} {ft : FuncTypes} {x : Ctx}

theorem agrees {e} (h : CheckedExpr p f ft x e) : ft.Agrees x := by
  cases h <;> assumption

theorem step_inv {i next} (h : CheckedExpr p f ft x (.step i next)) :
    ∃ y, Verify.step p x i = some y ∧ ft.Agrees y ∧ CheckedExpr p f ft y next := by
  cases h with
  | step _ run tr => exact ⟨_,run,tr.agrees,tr⟩
  | terminal _ bad => cases bad

theorem call_inv {k vs cs ds es σ q next}
    (h : CheckedExpr p f ft x (.call k vs cs ds es σ q next)) :
    ∃ y, caller p x k vs cs ds es σ q = some y ∧ ft.Agrees y ∧ CheckedExpr p f ft y next := by
  cases h with
  | call _ run tr => exact ⟨_,run,tr.agrees,tr⟩
  | terminal _ bad => cases bad

theorem threadJoin_inv {r c vs cs q next}
    (h : CheckedExpr p f ft x (.threadJoin r c vs cs q next)) :
    ∃ v fn σ y sig z, x.take c = some (.threadHandle v fn σ,y) ∧
      y.isV r (.threadId v) = true ∧ child p fn = some sig ∧ outputs y sig vs cs σ q = some z ∧
      ft.Agrees z ∧ CheckedExpr p f ft z next := by
  cases h with
  | threadJoin _ take id child out tr => exact ⟨_,_,_,_,_,_,take,id,child,out,tr.agrees,tr⟩
  | terminal _ bad => cases bad

theorem jp_inv {j vs cs q body cont} (h : CheckedExpr p f ft x (.jp j vs cs q body cont)) :
    ∃ a b tc tp, tc = (if x.names.stackCells.isEmpty then [] else q.cells) ∧
      tp = (if x.stackPos.isEmpty then [] else q.pos) ∧
      bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []}
        vs cs q tc tp = some a ∧
      ft.Agrees a ∧ CheckedExpr p f ft a body ∧ verifyExpr p f a body = some b ∧
      let y := b.unwind {x.toScope with joins := x.joins.put j (ports vs cs q tc tp)} x.undo
      ft.Agrees y ∧ CheckedExpr p f ft y cont := by
  cases h with
  | jp _ cells pos bind tr run next => exact ⟨_,_,_,_,cells,pos,bind,tr.agrees,tr,run,next.agrees,next⟩
  | terminal _ bad => cases bad

theorem loop_inv {vs cs w ds es q body} (h : CheckedExpr p f ft x (.loop vs cs w ds es q body)) :
    ∃ a b tc tp target,
      tc = (w.cells.filterMap fun (k,c) => if x.names.stackCells.contains c then some k else none) ∧
      tp = (w.pos.filterMap fun (k,e) => if x.stackPos.contains e.baseVar then some k else none) ∧
      target = ports ds es q tc tp ∧ complete x target vs cs w = some a ∧
      bindPorts p {a with loop := some target} ds es q tc tp = some b ∧
      ft.Agrees b ∧ CheckedExpr p f ft b body := by
  cases h with
  | loop _ cells pos tgt done bind tr => exact ⟨_,_,_,_,_,cells,pos,tgt,done,bind,tr.agrees,tr⟩
  | terminal _ bad => cases bad

theorem branch_inv {cond arms} (h : CheckedExpr p f ft x (.branch cond arms)) :
    ∃ y specs z, narrow p x arms.length cond = some (y,specs) ∧ ft.Agrees y ∧
      specs.foldlM reserve y = some z ∧ ft.Agrees z ∧ CheckedArms p f ft z arms specs := by
  cases h with
  | branch _ run agree fold tr =>
    refine ⟨_,_,_,run,agree,fold,?_,tr⟩
    cases tr <;> assumption
  | terminal _ bad => cases bad

end CheckedExpr
end TypeReplay

open TypeReplay (CheckedExpr)

structure ScopeIncl (a b : NomScope) : Prop where
  noms : ∀ {s n}, a.memNom s n = true → b.memNom s n = true
  pos : ∀ {n}, a.pos.contains n = true → b.pos.contains n = true
  shares : ∀ {n}, n ∈ a.shares → n ∈ b.shares

theorem ScopeIncl.refl (a) : ScopeIncl a a := ⟨id,id,id⟩

theorem ScopeIncl.trans {a b c} (ab : ScopeIncl a b) (bc : ScopeIncl b c) : ScopeIncl a c :=
  ⟨fun h => bc.noms (ab.noms h),fun h => bc.pos (ab.pos h),fun h => bc.shares (ab.shares h)⟩

theorem ScopeIncl.add (a s n) : ScopeIncl a (a.addNom s n) := by
  refine ⟨?_,fun h => h,fun h => h⟩
  intro t m h
  by_cases eq : t = s
  · subst t
    by_cases same : m = n
    · subst m; exact NomScope.memNom_add_same ..
    rw [NomScope.memNom_add_other _ (.inr same)]; exact h
  rw [NomScope.memNom_add_other _ (.inl eq)]; exact h

theorem ScopeIncl.fresh {x y : Ctx} {q} (run : x.fresh q = some y) :
    ScopeIncl x.names y.names := by
  obtain ⟨_,ext,_⟩ := Ctx.fresh_inv run
  obtain ⟨_,_,ext⟩ := option_bind_some ext
  obtain ⟨_,_,eq⟩ := option_bind_some ext
  rw [← Option.some.inj eq]
  have append (a b : List Nat) (k) (m : b.contains k = true) : (a ++ b).contains k = true := by
    induction a with
    | nil => exact m
    | cons _ _ ih => rw [List.cons_append,List.contains_cons,ih,Bool.or_true]
  refine ⟨?_,fun h => append _ _ _ h,fun h => h⟩
  intro s n h
  dsimp only [NomScope.memNom]
  rw [NomMap.zipWith_get]
  exact append _ _ _ h

/-- Some pack projections are partial. Completing them preserves every
previously interpreted name, including all universal parameters. -/
structure InstKeeps (a : NomScope) (i j : Inst) : Prop where
  noms : ∀ s n v, a.memNom s n = true → i.evalNom s n = some v → j.evalNom s n = some v
  pos : ∀ n v, a.pos.contains n = true → i.pos.find? n = some v → j.pos.find? n = some v
  shares : ∀ n, n ∈ a.shares → i.shares.find? n = j.shares.find? n

theorem InstStable.keeps {a i j} (h : InstStable a i j) : InstKeeps a i j :=
  ⟨fun s n _ m e => (h.noms s n m).symm.trans e,
   fun n _ m e => (h.pos n m).symm.trans e,h.shares⟩

structure ScopeStep (x : Ctx) (i : Inst) (y : Ctx) (j : Inst) : Prop where
  vals : ∀ r v, x.val r = some v → y.val r = some v
  names : ScopeIncl x.names y.names
  keeps : InstKeeps x.names i j

namespace ScopeStep
variable {x y z : Ctx} {i j k : Inst}

theorem refl (x i) : ScopeStep x i x i :=
  ⟨fun _ _ => id,.refl _,(InstStable.refl ..).keeps⟩

theorem same (vs : y.vs = x.vs) (ns : y.names = x.names) : ScopeStep x i y i :=
  ⟨fun _ _ h => by rw [Ctx.val,vs]; exact h,ns.symm ▸ ScopeIncl.refl _,(InstStable.refl ..).keeps⟩

theorem trans (a : ScopeStep x i y j) (b : ScopeStep y j z k) : ScopeStep x i z k :=
  ⟨fun r v h => b.vals r v (a.vals r v h),a.names.trans b.names,
   ⟨fun s n v m h => b.keeps.noms s n v (a.names.noms m) (a.keeps.noms s n v m h),
    fun n v m h => b.keeps.pos n v (a.names.pos m) (a.keeps.pos n v m h),
    fun n m => (a.keeps.shares n m).trans (b.keeps.shares n (a.names.shares m))⟩⟩

theorem bind {d v} (h : x.bindV d v = some y) : ScopeStep x i y i := by
  obtain ⟨_,_,eq⟩ := option_bind_some h
  cases eq
  refine ⟨?_,.refl _,(InstStable.refl ..).keeps⟩
  intro r t get
  have ne : r ≠ d := by
    intro eq
    subst r
    rw [Ctx.val,(Ctx.bindV_inv h).1,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (Nat.le_refl _)] at get
    cases get
  exact (Ctx.bindV_val_ne h ne).trans get

theorem fresh {q} (h : x.fresh q = some y) (st : InstKeeps x.names i j) : ScopeStep x i y j :=
  ⟨fun _ _ e => by rw [(Ctx.fresh_inv h).2.2]; exact e,ScopeIncl.fresh h,st⟩

end ScopeStep

def FuncQuant.universals (q : FuncQuant) : NomScope :=
  {noms := q.forallNoms, pos := q.forallPos, shares := q.forallShares}

/-- Body typing and outer-scope witnesses for a join point or loop header
defined at enclosing context `base`. -/
def TargetBody (env : Env) (f : Func) (ft : FuncTypes) (base : Ctx)
    (port : Ports) (target : JoinTarget) (y : Ctx) : Prop :=
  ∃ vs : ValPorts, port.vs = vs.map Prod.snd ∧ target.1 = vs.map Prod.fst ∧
    (∀ r v, (r,v) ∈ vs → y.val r = some v) ∧ CtxWf y ∧
    (y.liveCaps.map Prod.snd).Perm port.cs ∧ CheckedExpr env f ft y target.2 ∧
    (∃ z, verifyExpr env f y target.2 = some z) ∧
    target.1.Nodup ∧
    (∀ r v, y.val r = some v → v.closedIn y.names = true) ∧
    (∀ k c, y.cap k = some c → c.closedIn y.names = true) ∧
    (∀ r v, base.val r = some v → y.val r = some v) ∧
    (∀ r v, y.val r = some v → r ∉ target.1 → base.val r = some v ∧ v.closedIn base.names = true) ∧
    (∃ opened, base.fresh port.ex = some opened ∧ ScopeIncl y.names opened.names ∧
      ScopeIncl base.names y.names) ∧
    y.joins = base.joins

theorem memberNat {xs : List Nat} {n : Nat} : xs.contains n = true ↔ n ∈ xs := by
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  exact List.contains_iff_mem

/-- Inductive lexical closure invariant for join points and loop headers.
Every reachable `(joins, loops, loop)` is derived from the empty entry scope
by monotone scope steps, join declarations, loop entries, and runtime table
extension on keys outside `x.joins`. -/
inductive ControlMatches (env : Env) (f : Func) (ft : FuncTypes) :
    Ctx → Inst → SortedMap JoinId JoinTarget → SortedMap JoinId (Option JoinTarget) →
    Option JoinTarget → Prop where
  | empty {x i joins loops} :
      validSig env (signature f) = true → ScopeIncl f.quant.universals x.names →
      i.RealizesQuant f.quant →
      x.joins = .nil → x.loop = none →
      ControlMatches env f ft x i joins loops none
  | step {x i y j joins loops loop} :
      ControlMatches env f ft x i joins loops loop →
      ScopeStep x i y j → y.joins = x.joins → y.loop = x.loop →
      ControlMatches env f ft y j joins loops loop
  | pushJoin {x i y joins loops loop j port target} :
      ControlMatches env f ft x i joins loops loop →
      x.joins.get j = none →
      TargetBody env f ft x port target y →
      y.loop = x.loop →
      ControlMatches env f ft {x with joins := x.joins.put j port} i
        (joins.insert j target) (loops.insert j loop) loop
  | setLoop {x i y joins loops loop port target} :
      ControlMatches env f ft x i joins loops loop →
      TargetBody env f ft x port target y →
      y.loop = some port →
      ControlMatches env f ft {x with loop := some port} i joins loops (some target)
  | weaken {x i joins joins' loops loops' loop} :
      ControlMatches env f ft x i joins loops loop →
      (∀ k p, x.joins.get k = some p →
        joins'.find? k = joins.find? k ∧ loops'.find? k = loops.find? k) →
      ControlMatches env f ft x i joins' loops' loop

namespace ControlMatches
variable {env f ft x i joins loops loop y j}

theorem valid (ctrl : ControlMatches env f ft x i joins loops loop) :
    validSig env (signature f) = true := by
  induction ctrl with
  | empty v _ _ _ _ => exact v
  | step _ _ _ _ ih => exact ih
  | pushJoin _ _ _ _ ih => exact ih
  | setLoop _ _ _ ih => exact ih
  | weaken _ _ ih => exact ih

theorem params (ctrl : ControlMatches env f ft x i joins loops loop) :
    ScopeIncl f.quant.universals x.names := by
  induction ctrl with
  | empty _ p _ _ _ => exact p
  | step _ st _ _ ih => exact ih.trans st.names
  | pushJoin _ _ _ _ ih => exact ih
  | setLoop _ _ _ ih => exact ih
  | weaken _ _ ih => exact ih

theorem realizes (ctrl : ControlMatches env f ft x i joins loops loop) :
    i.RealizesQuant f.quant := by
  induction ctrl with
  | empty _ _ real _ _ => exact real
  | step ctrl' st _ _ ih =>
    have ps := ctrl'.params
    refine ⟨?_, ?_, ?_⟩
    · intro s v m
      obtain ⟨n, hn⟩ := ih.1 s v m
      exact ⟨n, st.keeps.noms s v n (ps.noms (memberNat.mpr m)) hn⟩
    · intro v m
      obtain ⟨n, hn⟩ := ih.2.1 v m
      exact ⟨n, st.keeps.pos v n (ps.pos (memberNat.mpr m)) hn⟩
    · intro v m
      obtain ⟨d, hd⟩ := ih.2.2 v m
      exact ⟨d, (st.keeps.shares v (ps.shares m)).symm.trans hd⟩
  | pushJoin _ _ _ _ ih => exact ih
  | setLoop _ _ _ ih => exact ih
  | weaken _ _ ih => exact ih

theorem mono (ctrl : ControlMatches env f ft x i joins loops loop)
    (step : ScopeStep x i y j) (js : y.joins = x.joins) (lp : y.loop = x.loop)
    (_stable : InstStable x.names i j) : ControlMatches env f ft y j joins loops loop :=
  .step ctrl step js lp

theorem advance (ctrl : ControlMatches env f ft x i joins loops loop)
    (step : ScopeStep x i y j) (js : y.joins = x.joins) (lp : y.loop = x.loop)
    (_real : j.RealizesQuant f.quant) : ControlMatches env f ft y j joins loops loop :=
  .step ctrl step js lp

private theorem table_get_nil (k : Nat) : (Table.nil : Table Ports).get k = none := by
  unfold Table.get
  generalize (k + 1).log2 = n
  cases n <;> rfl

theorem lookupJoin {port} (ctrl : ControlMatches env f ft x i joins loops loop)
    (hit : x.joins.get j = some port) :
    ∃ target saved y base defInst,
      joins.find? j = some target ∧ loops.find? j = some saved ∧
      TargetBody env f ft base port target y ∧ y.loop = base.loop ∧
      ScopeStep base defInst x i ∧
      (∀ k p, base.joins.get k = some p → x.joins.get k = some p) ∧
      ControlMatches env f ft base defInst joins loops saved := by
  induction ctrl with
  | empty _ _ _ js _ =>
    rw [js, table_get_nil] at hit
    cases hit
  | step _ st js _ ih =>
    rw [js] at hit
    obtain ⟨target,saved,z,base,defInst,hj,hl,tb,ylp,sb,sub,bc⟩ := ih hit
    exact ⟨target,saved,z,base,defInst,hj,hl,tb,ylp,sb.trans st,
      fun k p hk => by rw [js]; exact sub k p hk,bc⟩
  | @pushJoin x₀ i₀ z₀ joins₀ loops₀ loop₀ j' port' target' ctrl' fresh tb lp ih =>
    by_cases eq : j = j'
    · subst eq
      rw [Table.get_put_same] at hit
      cases hit
      have ne_of : ∀ k p, x₀.joins.get k = some p → k ≠ j := by
        intro k p hk e
        subst e
        rw [fresh] at hk
        cases hk
      refine ⟨target',loop₀,z₀,x₀,i₀,SortedMap.find?_insert_same ..,SortedMap.find?_insert_same ..,
        tb,lp,ScopeStep.same rfl rfl,
        fun k p hk => (Table.get_put_ne _ _ (ne_of k p hk)).trans hk,
        .weaken ctrl' (fun k p hk => ⟨SortedMap.find?_insert_ne _ _ (ne_of k p hk),
          SortedMap.find?_insert_ne _ _ (ne_of k p hk)⟩)⟩
    · rw [Table.get_put_ne _ _ eq] at hit
      obtain ⟨target,saved,z,base,defInst,hj,hl,tb',ylp,sb,sub,bc⟩ := ih hit
      have ne_of : ∀ k p, base.joins.get k = some p → k ≠ j' := by
        intro k p hk e
        subst e
        have h' := sub _ _ hk
        rw [fresh] at h'
        cases h'
      refine ⟨target,saved,z,base,defInst,(SortedMap.find?_insert_ne _ _ eq).trans hj,
        (SortedMap.find?_insert_ne _ _ eq).trans hl,tb',ylp,sb.trans (ScopeStep.same rfl rfl),
        fun k p hk => (Table.get_put_ne _ _ (ne_of k p hk)).trans (sub k p hk),
        .weaken bc (fun k p hk => ⟨SortedMap.find?_insert_ne _ _ (ne_of k p hk),
          SortedMap.find?_insert_ne _ _ (ne_of k p hk)⟩)⟩
  | setLoop _ _ _ ih =>
    obtain ⟨target,saved,z,base,defInst,hj,hl,tb,ylp,sb,sub,bc⟩ := ih hit
    exact ⟨target,saved,z,base,defInst,hj,hl,tb,ylp,sb.trans (ScopeStep.same rfl rfl),sub,bc⟩
  | weaken _ eqs ih =>
    obtain ⟨target,saved,z,base,defInst,hj,hl,tb,ylp,sb,sub,bc⟩ := ih hit
    have ⟨ej,el⟩ := eqs j port hit
    exact ⟨target,saved,z,base,defInst,ej.trans hj,el.trans hl,tb,ylp,sb,sub,
      .weaken bc (fun k p hk => eqs k p (sub k p hk))⟩

theorem lookupLoop {port} (ctrl : ControlMatches env f ft x i joins loops loop)
    (hit : x.loop = some port) :
    ∃ target y base defInst,
      loop = some target ∧ TargetBody env f ft base port target y ∧ y.loop = some port ∧
      ScopeStep base defInst x i ∧
      (∀ k p, base.joins.get k = some p → x.joins.get k = some p) ∧
      ControlMatches env f ft {base with loop := some port} defInst joins loops (some target) := by
  induction ctrl with
  | empty _ _ _ _ lp =>
    rw [lp] at hit
    cases hit
  | step _ st js lp ih =>
    rw [lp] at hit
    obtain ⟨target,z,base,defInst,hl,tb,ylp,sb,sub,bc⟩ := ih hit
    exact ⟨target,z,base,defInst,hl,tb,ylp,sb.trans st,
      fun k p hk => by rw [js]; exact sub k p hk,bc⟩
  | @pushJoin x₀ i₀ z₀ joins₀ loops₀ loop₀ j' port' target' ctrl' fresh _ _ ih =>
    obtain ⟨target,z,base,defInst,hl,tb,ylp,sb,sub,bc⟩ := ih hit
    have ne_of : ∀ k p, base.joins.get k = some p → k ≠ j' := by
      intro k p hk e
      subst e
      have h' := sub _ _ hk
      rw [fresh] at h'
      cases h'
    exact ⟨target,z,base,defInst,hl,tb,ylp,sb.trans (ScopeStep.same rfl rfl),
      fun k p hk => (Table.get_put_ne _ _ (ne_of k p hk)).trans (sub k p hk),
      .weaken bc (fun k p hk => ⟨SortedMap.find?_insert_ne _ _ (ne_of k p hk),
        SortedMap.find?_insert_ne _ _ (ne_of k p hk)⟩)⟩
  | setLoop ctrl' tb lp =>
    cases hit
    exact ⟨_,_,_,_,rfl,tb,lp,ScopeStep.same rfl rfl,fun _ _ h => h,.setLoop ctrl' tb lp⟩
  | weaken _ eqs ih =>
    obtain ⟨target,z,base,defInst,hl,tb,ylp,sb,sub,bc⟩ := ih hit
    exact ⟨target,z,base,defInst,hl,tb,ylp,sb,sub,
      .weaken bc (fun k p hk => eqs k p (sub k p hk))⟩

end ControlMatches

theorem eachTrue {α} {xs : List α} {f : α → Bool} (h : xs.all f = true) :
    ∀ x ∈ xs, f x = true := by
  intro x mem
  induction mem with
  | head => exact (Bool.and_eq_true_iff.mp h).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2

theorem InstKeeps.params {Γ i j q} (keep : InstKeeps Γ i j)
    (sub : ScopeIncl (FuncQuant.universals q) Γ) (real : i.RealizesQuant q) :
    InstStable q.universals i j := by
  refine ⟨?_,?_,fun n m => keep.shares n (sub.shares m)⟩
  · intro s n m
    obtain ⟨u,h⟩ := real.1 s n (memberNat.mp m)
    exact h.trans (keep.noms _ _ _ (sub.noms m) h).symm
  intro n m
  obtain ⟨u,h⟩ := real.2.1 n (memberNat.mp m)
  exact h.trans (keep.pos _ _ (sub.pos m) h).symm

private theorem lookupMember {α} {xs : List (Nat × α)} {k v} (h : xs.lookup k = some v) :
    (k,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    obtain ⟨n,b⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases Nat.beq_eq.mp eq
      cases h
      exact .head _
    exact .tail _ (ih h)

theorem InstKeeps.subst {Γ i j σ q callee} (keep : InstKeeps Γ i j)
    (cl : Γ.closedCallSubst σ = true) (ok : InstAgreesSubst i σ q callee) :
    InstAgreesSubst j σ q callee := by
  refine ⟨ok.realizes,?_,?_,?_⟩
  · intro s n m
    obtain ⟨a,hit,eq⟩ := ok.noms s n m
    have name := NomScope.closed_substNom cl s n (.inr (by rw [hit]; rfl))
    rw [CallSubst.substNom,hit] at name
    obtain ⟨v,get⟩ := ok.realizes.1 s n m
    refine ⟨a,hit,?_⟩
    cases s <;> try exact (keep.noms _ _ _ name (eq.trans get)).trans get.symm
    change i.evalPoolRef a = callee.evalPoolRef (.var n) at eq
    change j.evalPoolRef a = callee.evalPoolRef (.var n)
    cases a with
    | static => exact eq
    | var r =>
      have key : i.poolId (.var r) = callee.poolId (.var n) := congrArg (Option.map poolKey) eq
      rw [Inst.poolId_var,Inst.poolId_var] at key
      rw [Inst.evalPoolRef,Inst.evalPoolRef,get,keep.noms .pool _ _ name (key.trans get)]
  · intro n m
    obtain ⟨e,hit,eq⟩ := ok.pos n m
    obtain ⟨v,get⟩ := ok.realizes.2.1 n m
    have name := eachTrue (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1).2 _ (lookupMember hit)
    refine ⟨e,hit,?_⟩
    rw [Inst.evalPos] at eq ⊢
    cases old : i.pos.find? e.baseVar <;> rw [old] at eq
    · cases eq.trans get
    rw [keep.pos _ _ name old]; exact eq
  intro n m
  obtain ⟨e,hit,eq⟩ := ok.shares n m
  have stable : InstStable {shares := Γ.shares} i j :=
    ⟨fun s _ h => (by cases s <;> cases h),fun _ h => (by cases h),keep.shares⟩
  exact ⟨e,hit,(stable.evalShare (eachTrue (Bool.and_eq_true_iff.mp cl).2 _ (lookupMember hit))).symm.trans eq⟩

namespace InstStable
variable {Γ : NomScope} {i j : Inst} (st : InstStable Γ i j)
  {p : Prog} {h : ViewHeap} {log : PackLog} {pools : PoolTable} {atoms : AtomicTable}
  {cur eff : View} {tid frame : Nat} {w : WorldPerm}
include st

private theorem poolsEq {ps : List PoolRef} (cl : ps.all Γ.closedPoolRef = true) :
    ps.mapM i.poolId = ps.mapM j.poolId := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    rw [mapM_cons,mapM_cons,ih b,Inst.poolId,Inst.poolId,st.evalPoolRef a]

theorem elemEq {ty : E} (cl : ty.closedIn Γ = true) :
    resolveElem i.poolId ty = resolveElem j.poolId ty := by
  cases ty <;> first | rfl | rw [resolveElem,resolveElem,st.poolsEq cl]

theorem poolEq {r} (cl : Γ.closedPoolRef r = true) : i.poolId r = j.poolId r :=
  congrArg (Option.map poolKey) (st.evalPoolRef cl)

theorem refEq {k ps pv e} (a : Γ.memNom .pack pv = true)
    (b : List.all ps Γ.closedPoolRef = true) (r : LogRef log i k ps pv e) :
    LogRef log j k ps pv e := by
  unfold LogRef
  rw [← st.noms _ _ a,← st.poolsEq b]
  exact r

omit st in
theorem closurePools {ps args formals xs idx pr}
    (arg : ListMatches (ClosureArg formals ((pr,idx)::xs)) args ps)
    (cl : (Γ.closedPoolRef pr && xs.all (fun e => Γ.closedPoolRef e.1)) = true) :
    ps.all Γ.closedPoolRef = true := by
  induction args generalizing ps with
  | nil => cases ps <;> first | rfl | cases arg
  | cons a args ih =>
    cases ps with
    | nil => cases arg
    | cons q ps =>
      refine Bool.and_eq_true_iff.mpr ⟨?_,ih arg.2⟩
      rcases arg.1 with ⟨_,rfl⟩ | ⟨_,_,_,_,m,_,rfl⟩
      · rfl
      exact eachTrue (show ((pr,idx)::xs).all (fun e => Γ.closedPoolRef e.1) = true from cl) _ m

theorem value {v : V} {z} (cl : v.closedIn Γ = true)
    (sat : ConcValSat p h.raw pools log i v z) (vis : ValVisible p h pools atoms log i cur eff v z) :
    ConcValSat p h.raw pools log j v z ∧ ValVisible p h pools atoms log j cur eff v z := by
  have pos {e n} (m : Γ.closedPosExpr e = true) (a : i.evalPos e = some n) :=
    (st.evalPos m).symm.trans a
  cases v
  case bits rep => cases rep <;> cases z <;> exact ⟨sat,vis⟩
  case ptr ty owner l u =>
    cases z <;> try contradiction
    obtain ⟨b,last,al,n,get,own,first,stop,rest⟩ := sat
    obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨ct,co⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
    refine ⟨⟨b,last,al,n,get,?_,pos left first,pos right stop,rest⟩,?_⟩
    · cases owner with
      | cell k => exact (st.noms .cell k co).symm.trans own
      | pool r =>
        change (match j.evalPoolRef r with
          | some .static => b.isStatic = true | some (.var _) => True | none => False)
        rw [← st.evalPoolRef co]; exact own
    cases owner with
    | cell => trivial
    | pool =>
      obtain ⟨pid,stop',et,id,first',last',res,back⟩ := vis
      exact ⟨pid,stop',et,(st.poolEq co).symm.trans id,pos left first',
        pos right last',(st.elemEq ct).symm.trans res,back⟩
  case closure pr sid idx xs =>
    cases z <;> try contradiction
    have cp := (Bool.and_eq_true_iff.mp cl).1
    obtain ⟨_,t,ps,k,l,reps,pd,code,sig,impl,env,args,a,b,_,id,spec,res,al,back⟩ := vis
    obtain ⟨blk,get,lt,owner⟩ := sat
    refine ⟨⟨blk,get,lt,?_⟩,_,t,ps,k,l,reps,pd,code,sig,impl,env,args,a,b,_,(st.poolEq cp).symm.trans id,
      spec,?_,al,back⟩
    · change (match j.evalPoolRef pr with
        | some .static => blk.isStatic = true | some (.var _) => True | none => False)
      rw [← st.evalPoolRef cp]; exact owner
    exact (st.elemEq (ty := .data t ps) (closurePools spec.argsMap cl)).symm.trans res
  case packTag | packSlot =>
    cases z <;> try contradiction
    all_goals
      obtain ⟨e,ref,eq,rest⟩ := vis
      simp only [ValTy.closedIn,Bool.and_eq_true] at cl
      have r := st.refEq cl.1.1 cl.1.2 ref.toLogRef
      first
      | refine ⟨⟨e,r.toDom,eq⟩,e,r.toDomAt,eq,?_⟩
      | obtain ⟨_,_,_,bound⟩ := sat
        refine ⟨⟨e,r.toDom,eq,bound⟩,e,r.toDomAt,eq,?_⟩
      split at rest
      · exact rest
      obtain ⟨_,id,fr⟩ := rest
      exact ⟨_,(st.poolEq cl.2).symm.trans id,fr⟩
  case align =>
    cases z <;> try contradiction
    obtain ⟨l,n,hl,hn,al⟩ := sat
    obtain ⟨cell,hp⟩ := Bool.and_eq_true_iff.mp cl
    exact ⟨⟨l,n,(st.noms _ _ cell).symm.trans hl,pos hp hn,al⟩,trivial⟩
  case threadId =>
    cases z <;> try contradiction
    exact ⟨⟨(st.noms .handle _ cl).symm.trans sat.1,sat.2⟩,trivial⟩
  case len | isOne | cut | idx | eqPos | ltPos =>
    cases z <;> try contradiction
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cl
    first
    | (obtain ⟨k,⟨b,f,l,rest⟩,cmp⟩ := sat
       exact ⟨⟨k,⟨b,pos left f,pos right l,rest⟩,cmp⟩,trivial⟩)
    | (obtain ⟨b,f,l,rest⟩ := sat
       exact ⟨⟨b,pos left f,pos right l,rest⟩,trivial⟩)
    | (obtain ⟨b,f,l⟩ := sat
       exact ⟨⟨b,pos left f,pos right l⟩,trivial⟩)
    | (obtain ⟨b,n,f,l,lt⟩ := sat
       exact ⟨⟨b,n,pos left f,pos right l,lt⟩,trivial⟩)
  all_goals cases z <;> exact ⟨sat,vis⟩

private def closedBytes (Γ : NomScope) (c : Nat) (l u : PosExpr) :=
  Γ.memNom .cell c && (Γ.closedPosExpr l && Γ.closedPosExpr u)

theorem byteEq {c l u} (cl : closedBytes Γ c l u = true) :
    i.byteRange c l u = j.byteRange c l u := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp b
  rw [Inst.byteRange,Inst.byteRange,st.noms _ _ a,st.evalPos d,st.evalPos e]

theorem readEq {m : ReadPerm} (cl : m.closedIn Γ = true) : i.readMode m = j.readMode m := by
  cases m with
  | imm => rfl
  | share => rw [Inst.readMode,Inst.readMode,st.evalShare cl]

private theorem modeEq {m : MemPerm} (cl : m.closedIn Γ = true) : i.flatMode m = j.flatMode m := by
  cases m with
  | uninit => rfl
  | read => exact st.readEq cl

theorem span {ty : E} {c l u r et} {heap : RawHeap}
    (ct : ty.closedIn Γ = true) (cb : closedBytes Γ c l u = true)
    (sp : Span p heap i ty c l u r et) : Span p heap j ty c l u r et :=
  ⟨(st.byteEq cb).symm.trans sp.1,(st.elemEq ct).symm.trans sp.2.1,sp.2.2⟩

theorem denEq {ww : WordWidth} {c : C} (cl : c.closedIn Γ = true) :
    denoteFlatCap ww i tid frame c = denoteFlatCap ww j tid frame c := by
  cases c <;> try rfl
  case effect e => cases e <;> rfl
  case mem ty c l u m =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    have eq := st.byteEq (Bool.and_eq_true_iff.mp a).2
    have md := st.modeEq b
    cases ty <;> cases m <;> first | rfl |
      (dsimp only [denoteFlatCap,ByteRange.flatWorld]; rw [eq,md])
  case pad =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    dsimp only [denoteFlatCap,ByteRange.flatWorld]
    rw [st.byteEq a,st.modeEq b]
  case tagTok =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    rw [denoteFlatCap,denoteFlatCap,st.byteEq a,st.modeEq b]
  case reclaim =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
    rw [denoteFlatCap,denoteFlatCap,st.byteEq e,st.poolEq (Bool.and_eq_true_iff.mp d).1,st.modeEq b]
  case poolCap =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    rw [denoteFlatCap,denoteFlatCap,st.poolEq a,st.readEq b]
  case poolDead => rw [denoteFlatCap,denoteFlatCap,st.poolEq cl]
  case brand => rw [denoteFlatCap,denoteFlatCap,st.noms .brand _ cl]
  case threadHandle => rw [denoteFlatCap,denoteFlatCap,st.noms _ _ (Bool.and_eq_true_iff.mp cl).1]
  case base => rw [denoteFlatCap,denoteFlatCap,st.noms _ _ (Bool.and_eq_true_iff.mp cl).1]
  case stackFrame =>
    obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨b,_⟩ := Bool.and_eq_true_iff.mp a
    rw [denoteFlatCap,denoteFlatCap,st.noms _ _ (Bool.and_eq_true_iff.mp b).1]
  case «opaque» => rw [denoteFlatCap,denoteFlatCap,st.evalShare cl]
  case atomic =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    rw [denoteFlatCap,denoteFlatCap,st.byteEq (Bool.and_eq_true_iff.mp a).2,st.evalShare b]

theorem flat {c : C} {heap} (cl : c.closedIn Γ = true)
    (sat : FlatSat p heap i c) : FlatSat p heap j c := by
  cases c <;> try exact sat
  case mem ty c l u m =>
    cases m with
    | uninit =>
      obtain ⟨r,et,sp⟩ := sat
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
      exact ⟨r,et,st.span a b sp⟩
    | read => exact sat
  case base => rw [FlatSat,← st.byteEq cl]; exact sat
  case stackFrame | atomic =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    first | rw [FlatSat,← st.byteEq a]; exact sat | rw [FlatSat,← st.byteEq b]; exact sat
  case pad | tagTok => rw [FlatSat,← st.byteEq (Bool.and_eq_true_iff.mp cl).1]; exact sat
  case reclaim =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    rw [FlatSat,← st.byteEq b,← st.evalPoolRef (Bool.and_eq_true_iff.mp a).1]; exact sat
  case poolCap => rw [FlatSat,← st.evalPoolRef (Bool.and_eq_true_iff.mp cl).1]; exact sat
  case poolDead => rw [FlatSat,← st.evalPoolRef cl]; exact sat

theorem linked {ww : WordWidth} {c : C} (cl : c.closedIn Γ = true) (lk : CapLinked ww h pools atoms i cur c) :
    CapLinked ww h pools atoms j cur c := by
  cases c <;> try exact lk
  case poolCap => rw [CapLinked,← st.poolEq (Bool.and_eq_true_iff.mp cl).1]; exact lk
  case poolDead => rw [CapLinked,← st.poolEq cl]; exact lk
  case reclaim =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
    rw [CapLinked,← st.poolEq d,← st.elemEq e,← st.byteEq b]; exact lk
  case atomic ty _ _ _ _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    rw [CapLinked,← st.byteEq b]
    rw [CapLinked] at lk
    cases ty <;> try exact lk
    case ptr =>
      dsimp only at lk ⊢
      rw [← st.poolsEq a]; exact lk

theorem cap {c : C} {R} (cl : c.closedIn Γ = true)
    (res : CapVis p h pools atoms log R tid frame cur i c w) :
    CapVis p h pools atoms log R tid frame cur j c w := by
  cases res with
  | flat den sat lk other =>
    exact .flat ((st.denEq cl).symm.trans den) (st.flat cl sat) (st.linked cl lk) other
  | copy sp cp rd els =>
    obtain ⟨ab,m⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    refine .copy (st.span a b sp) cp ?_ els
    rw [ByteRange.readWorld,← st.readEq m]; exact rd
  | own sp lin els op =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    exact .own (st.span a b sp) lin els op
  | reclaimCopy den id get mode sp cp els rv disj =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
    exact .reclaimCopy ((st.denEq cl).symm.trans den) ((st.poolEq d).symm.trans id)
      get mode (st.span e b sp) cp els rv disj
  | reclaimOwn den id get mode sp lin rr rv wv =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
    exact .reclaimOwn ((st.denEq cl).symm.trans den) ((st.poolEq d).symm.trans id)
      get mode (st.span e b sp) lin rr rv wv
  | packCap ref sat lin caps own =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    exact .packCap (st.refEq a b ref) sat lin caps own

theorem caps {cs : List C} {R} (cl : ∀ c ∈ cs, c.closedIn Γ = true)
    (res : CapListVis p h pools atoms log R tid frame cur i cs w) :
    CapListVis p h pools atoms log R tid frame cur j cs w := by
  induction cs generalizing w with
  | nil => cases res; exact .nil
  | cons c cs ih =>
    cases res with
    | cons hd tl op => exact .cons (st.cap (cl _ (.head _)) hd) (ih (fun _ m => cl _ (.tail _ m)) tl) op

end InstStable

private theorem copyNames (src dst : SortedMap Nat Nat) (xs : List Nat)
    (full : ∀ n ∈ xs, ∃ v, src.find? n = some v) :
    ∃ out : SortedMap Nat Nat, (∀ n ∈ xs, out.find? n = src.find? n) ∧
      ∀ n, n ∉ xs → out.find? n = dst.find? n := by
  induction xs with
  | nil => exact ⟨dst,fun _ m => (nomatch m),fun _ _ => rfl⟩
  | cons n xs ih =>
    obtain ⟨b,inB,outB⟩ := ih (fun k m => full _ (.tail _ m))
    obtain ⟨v,get⟩ := full n (.head _)
    refine ⟨b.insert n v,?_,?_⟩
    · intro k m
      by_cases eq : k = n
      · subst k; rw [SortedMap.find?_insert_same,get]
      rw [SortedMap.find?_insert_ne _ _ eq]; exact inB _ ((List.mem_cons.mp m).resolve_left eq)
    intro k m
    rw [SortedMap.find?_insert_ne _ _ (show k ≠ n from fun eq => m (eq.symm ▸ List.Mem.head _))]
    exact outB k (fun h => m (.tail _ h))

theorem InstExt.rebase {i j k q Γ} (ext : InstExt i q k)
    (st : InstStable Γ i j) {Δ} (opened : extend Γ q = some Δ) :
    ∃ u, InstExt j q u ∧ InstStable Δ k u := by
  obtain ⟨_,_,opened⟩ := option_bind_some opened
  obtain ⟨_,_,opened⟩ := option_bind_some opened
  cases opened
  letI : LawfulBEq Nat := { rfl := Nat.beq_eq.mpr rfl, eq_of_beq := Nat.beq_eq.mp }
  have bind (s) := copyNames (k.noms.get s) (j.noms.get s) (q.toNomSet.get s) (ext.realizes.1 s)
  obtain ⟨c,ci,co⟩ := bind .cell
  obtain ⟨p,pi,po⟩ := bind .pool
  obtain ⟨b,bi,bo⟩ := bind .brand
  obtain ⟨a,ai,ao⟩ := bind .pack
  obtain ⟨r,ri,ro⟩ := bind .handle
  obtain ⟨s,si,so⟩ := bind .stack
  obtain ⟨pos,inside,out⟩ := copyNames k.pos j.pos q.pos ext.realizes.2.1
  let u : Inst := ⟨⟨c,p,b,a,r,s⟩,pos,j.shares⟩
  have here : ∀ d n, n ∈ q.toNomSet.get d → u.evalNom d n = k.evalNom d n := by
    intro d
    cases d <;> assumption
  have there : ∀ d n, n ∉ q.toNomSet.get d → u.evalNom d n = j.evalNom d n := by
    intro d
    cases d <;> assumption
  refine ⟨u,⟨there,out,fun _ => rfl,?_,?_,fun _ m => nomatch m⟩,?_,?_,
    fun n m => (ext.shares n).trans (st.shares n m)⟩
  · intro d n m; rw [here d n m]; exact ext.realizes.1 d n m
  · intro n m
    change ∃ v, pos.find? n = some v
    rw [inside n m]; exact ext.realizes.2.1 n m
  · intro d n m
    dsimp only [NomScope.memNom] at m
    rw [NomMap.zipWith_get] at m
    by_cases h : n ∈ q.toNomSet.get d
    · exact (here d n h).symm
    rw [ext.noms d n h,there d n h]
    exact st.noms d n (memberNat.mpr ((List.mem_append.mp (memberNat.mp m)).resolve_left h))
  intro n m
  by_cases h : n ∈ q.pos
  · exact (inside n h).symm
  exact (ext.pos n h).trans ((st.pos n
    (memberNat.mpr ((List.mem_append.mp (memberNat.mp m)).resolve_left h))).trans (out n h).symm)

theorem presentOption {α : Type} {x : Option α} (h : x.isSome = true) :
    ∃ a, x = some a := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl⟩

theorem RetSpec.ofFunc_congr {p env f i j} (valid : validSig env (signature f) = true)
    (st : InstStable f.quant.universals i j) : (ofFunc f i).Refines p (ofFunc f j) := by
  unfold validSig at valid
  obtain ⟨_,run⟩ := presentOption valid
  obtain ⟨ns,scope,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨Δ,opened,run⟩ := option_bind_some run
  obtain ⟨_,vals,caps⟩ := option_bind_some run
  have guardTrue {b : Bool} {v} (h : (guard b : Option Unit) = some v) : b = true := by
    cases b <;> first | rfl | cases h
  have vc : ∀ v ∈ f.retVals, v.closedIn Δ = true :=
    fun v m => (Bool.and_eq_true_iff.mp (eachTrue (Bool.and_eq_true_iff.mp (guardTrue vals)).2 v m)).1
  have cc : ∀ c ∈ f.retCaps, c.closedIn Δ = true :=
    fun c m => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (eachTrue (Bool.and_eq_true_iff.mp (guardTrue caps)).2 c m)).2).1
  unfold FuncQuant.scope? at scope
  split at scope <;> cases scope
  refine ⟨id,rfl,?_⟩
  intro H h l b a t frame cur vs effs w sat
  obtain ⟨k,ext,values,caps,lk,hs⟩ := sat
  obtain ⟨u,ex,stable⟩ := ext.rebase st opened
  refine ⟨w,rfl,u,ex,?_,stable.caps cc caps,fun c m => stable.linked (cc c m) (lk c m),?_⟩
  · dsimp only [ofFunc] at values ⊢
    generalize f.retVals = ts at values vc ⊢
    induction ts generalizing vs effs with
    | nil => cases vs <;> cases effs <;> exact values
    | cons t ts ih =>
      cases vs with
      | nil => cases effs <;> cases values
      | cons z zs =>
        cases effs with
        | nil => cases values
        | cons e es =>
          have ⟨hsat,hvis⟩ := stable.value (vc _ (.head _)) values.1 values.2.1
          exact ⟨hsat,hvis,ih zs es values.2.2 (fun _ m => vc _ (.tail _ m))⟩
  · intro c m
    have hc := hs c m
    have cl := cc c m
    cases H with
    | none => trivial
    | some Hfn =>
      cases c with
      | threadHandle v fn σ =>
        obtain ⟨tid',f',ci,ev,lkf,ag,hh⟩ := hc
        obtain ⟨hv,hσ⟩ := Bool.and_eq_true_iff.mp cl
        exact ⟨tid',f',ci,(stable.noms .handle v hv).symm.trans ev,lkf,stable.keeps.subst hσ ag,hh⟩
      | _ => trivial

structure Activation where
  func : Func
  ctx : Ctx
  inst : Inst
  frameWorld : WorldPerm

structure FrameGhost extends Activation where
  sig : FuncSig
  subst : CallSubst
  fresh : NomQuant
  expected : RetSpec
  capDsts : List CapVar
  resumed : Ctx

structure ThreadGhost extends Activation where
  rootRet : RetSpec
  saved : List FrameGhost
  retWorld : WorldPerm
  threadWorld : WorldPerm

def StackRetWf (p : Prog) (tid : Nat) (active root : RetSpec) : List FrameGhost → Prop
  | [] => active.Refines p root ∧
      (tid = 0 → ∀ f, p.lookupFunc? p.main = some f →
        root.vals = f.retVals ∧ root.caps = f.retCaps ∧
        root.ex = f.quant.existsQuant ∧ root.stripSync = false) ∧
      (tid > 0 → root.stripSync = true ∧ (∀ v ∈ root.vals, v.isDep = false) ∧
        (∀ c ∈ root.caps, c.isSend p.schema p.packs = true))
  | fg :: fgs => active.Refines p fg.expected ∧
      StackRetWf p tid (RetSpec.ofFunc fg.func fg.inst) root fgs

theorem StackRetWf.refine {p tid a b root fs} (ok : StackRetWf p tid a root fs)
    (ref : RetSpec.Refines p b a) : StackRetWf p tid b root fs := by
  cases fs with
  | nil => exact ⟨ref.trans ok.1,ok.2⟩
  | cons => exact ⟨ref.trans ok.1,ok.2⟩

/-- Recording the writer's post-store view covers both the old timestamps
and the message just published by the ordinary store. -/
theorem PoolEntry.Writes.store {ww : WordWidth} {s s' : ConcState} {t u : ThreadState} {w pools atoms i pr pid pe}
    {r delta bs action} (old : PoolEntry.Writes pe s.heap) (views : ViewWf s.heap t w)
    (cap : CapLinked ww s.heap pools atoms i t.curView (.poolCap pr (.share .one) .rw))
    (key : i.poolId pr = some pid) (get : pools.find? pid = some pe)
    (run : Conc.store s t r delta bs = some (s',u,action)) :
    PoolEntry.Writes {pe with lastWriteView := u.curView} s'.heap := by
  obtain ⟨_,id,_,_,held⟩ := cap
  rw [key] at id
  cases id
  obtain ⟨⟨l,base⟩,_,run⟩ := option_bind_some run
  obtain ⟨⟨h,m⟩,write,run⟩ := option_bind_some run
  have hist : h.maxView = s.heap.maxView.join m.stamp := by
    unfold ViewHeap.writeOrdinary? at write
    split at write
    · unfold ViewHeap.writeOrdinary Option.map at write
      split at write <;> cases write
      rfl
    · cases write
  cases run
  let v := t.curView.join m.stamp
  have stamp : m.stamp.le v := View.right _ _
  have prev : pe.lastWriteView.le v := View.trans (held rfl pe get) (View.left _ _)
  constructor
  · change v.le h.maxView
    rw [hist]
    exact View.join_le (View.trans (View.trans views.current views.acquire) (View.left _ _))
      (View.right _ _)
  intro alive a mem k off covers full
  change h.maxView.get (k,off) ≤ (v.join a.initView).get (k,off)
  rw [hist,View.get_join]
  have keep : (pe.lastWriteView.join a.initView).le (v.join a.initView) :=
    View.join_le (View.trans prev (View.left _ _)) (View.right _ _)
  exact Nat.max_le.mpr ⟨Nat.le_trans (old.2 alive a mem k off covers full) (keep _),
    View.trans stamp (View.left _ a.initView) _⟩

/-- The matching pool capability brings the reader up to date with exclusive
writes. Dependency information can only increase the effective view. -/
theorem ValVisible.read_pool {p h pools atoms log i cur eff ty pr dep lo hi l off stop share mode global a n}
    (vis : ValVisible p h pools atoms log i cur eff (.ptr ty (.pool pr dep) lo hi) (.ptr l off))
    (cap : CapLinked p.wordWidth h pools atoms i cur (.poolCap pr share mode))
    (table : PoolTableWf p h log pools atoms global) (ok : h.Consistent p.wordWidth)
    (inc : cur.le eff) (endp : i.evalPos hi = some stop) (leLo : off ≤ a) (leHi : a + n ≤ stop) :
    h.readBytesAtView (if dep then eff else cur) l a n = h.raw.readBytes l a n := by
  obtain ⟨pid,_,u,id,_,finish,_,back⟩ := vis
  rw [endp] at finish
  cases finish
  obtain ⟨_,key,live,atMode,writes⟩ := cap
  rw [id] at key
  cases key
  apply (back live).read ok live leLo leHi
  intro pe get rwMode
  rcases atMode with ⟨eq,_⟩ | ⟨_,found,modeEq⟩
  · rw [eq,table.static] at get
    cases get
  rw [get] at found
  cases found
  have le := writes (modeEq.symm.trans rwMode) pe get
  cases dep
  · exact le
  · exact View.trans le inc

structure ActivationWf (p : Prog) (types : ProgTypes) (h : ViewHeap) (log : PackLog)
    (pools : PoolTable) (atoms : AtomicTable) (tid frame fid : Nat) (regs : RegEnv)
    (cur : View) (eff : VReg → View) (stk : List (Loc × Nat)) (a : Activation) : Prop where
  func : p.lookupFunc? fid = some a.func
  agreement : ∃ ft, types.get fid = some ft ∧ ft.Agrees a.ctx
  context : CtxWf a.ctx
  valsClosed : ∀ r v, a.ctx.val r = some v → v.closedIn a.ctx.names = true
  capsClosed : ∀ k c, a.ctx.cap k = some c → c.closedIn a.ctx.names = true
  realizes : a.inst.RealizesQuant a.func.quant
  regsSat : ∀ r v, a.ctx.val r = some v → ∃ value, regs.find? r = some value ∧
    ConcValSat p h.raw pools log a.inst v value ∧ ValVisible p h pools atoms log a.inst cur (eff r) v value
  resources : CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur a.inst
    (a.ctx.liveCaps.map Prod.snd) a.frameWorld
  linked : ∀ k c, a.ctx.cap k = some c → CapLinked p.wordWidth h pools atoms a.inst cur c
  stack : StackMatches a.inst a.ctx stk

structure FrameWf (p : Prog) (types : ProgTypes) (env : Env) (h : ViewHeap)
    (log : PackLog) (pools : PoolTable) (atoms : AtomicTable) (t : ThreadState)
    (f : ConcFrame) (g : FrameGhost) : Prop where
  saved : ActivationWf p types h log pools atoms t.tid f.frameId f.funcId f.regs
    t.curView (fun r => t.curView.join (f.savedDeps.get r)) f.hwStack g.toActivation
  control : ∀ ft, types.get f.funcId = some ft →
    ControlMatches env g.func ft g.ctx g.inst f.joins f.joinLoops f.loopTarget
  readable : BytesVisible h g.frameWorld t.curView
  acquired : f.savedAcq.le t.acqView
  resumedLink : Verify.instantiates g.ctx.names g.sig.quant g.subst = true ∧
    Verify.outputs g.ctx g.sig f.outVals g.capDsts g.subst g.fresh = some g.resumed ∧
    validSig env g.sig = true ∧ g.expected.vals = g.sig.retVals ∧ g.expected.caps = g.sig.retCaps ∧
    g.expected.ex = g.sig.quant.existsQuant ∧ g.expected.stripSync = false ∧
    InstAgreesSubst g.inst g.subst g.sig.quant g.expected.inst
  verified : ∃ ft, types.get f.funcId = some ft ∧ CheckedExpr env g.func ft g.resumed f.next ∧
    ∃ z, verifyExpr env g.func g.resumed f.next = some z

theorem FrameWf.agreement {p types env h log pools atoms t f g}
    (wf : FrameWf p types env h log pools atoms t f g) :
    ∃ ft, types.get f.funcId = some ft ∧ ft.Agrees g.resumed := by
  obtain ⟨ft,get,trace,_⟩ := wf.verified
  exact ⟨ft,get,trace.agrees⟩

def HandleMatches (env : Env) (s : ConcState) (gs : SortedMap Nat ThreadGhost) (a : Activation) : Prop :=
  ∀ k v fn σ, a.ctx.cap k = some (.threadHandle v fn σ) →
    ∃ tid t g sig, a.inst.evalNom .handle v = some tid ∧ s.threads.find? tid = some t ∧
      gs.find? tid = some g ∧ t.joined = false ∧ child env fn = some sig ∧
      g.rootRet.vals = sig.retVals ∧ g.rootRet.caps = sig.retCaps ∧
      g.rootRet.ex = sig.quant.existsQuant ∧ g.rootRet.stripSync = true ∧
      InstAgreesSubst a.inst σ sig.quant g.rootRet.inst

theorem StackRetWf.mono {p tid env f ft x i joins loops loop y j root saved}
    (ok : StackRetWf p tid (RetSpec.ofFunc f i) root saved)
    (ctrl : ControlMatches env f ft x i joins loops loop)
    (step : ScopeStep x i y j) (real : i.RealizesQuant f.quant) :
    StackRetWf p tid (RetSpec.ofFunc f j) root saved :=
  ok.refine (RetSpec.ofFunc_congr ctrl.valid (step.keeps.params ctrl.params real).symm)

theorem HandleMatches.rebind {env s gs a b} (hm : HandleMatches env s gs a)
    (cl : ∀ k c, a.ctx.cap k = some c → c.closedIn a.ctx.names = true)
    (keep : InstKeeps a.ctx.names a.inst (Activation.inst b))
    (caps : ∀ k v fn σ, b.ctx.cap k = some (.threadHandle v fn σ) →
      a.ctx.cap k = some (.threadHandle v fn σ)) : HandleMatches env s gs b := by
  intro k v fn σ h
  have cap := caps _ _ _ _ h
  obtain ⟨name,closed⟩ := Bool.and_eq_true_iff.mp (cl _ _ cap)
  obtain ⟨tid,t,g,sig,get,ht,hg,live,child,vals,cs,ex,strip,agree⟩ := hm _ _ _ _ cap
  exact ⟨tid,t,g,sig,keep.noms _ _ _ name get,ht,hg,live,child,vals,cs,ex,strip,keep.subst closed agree⟩

def ThreadBodyWf (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (log : PackLog) (pools : PoolTable) (atoms : AtomicTable) (t : ThreadState)
    (g : ThreadGhost) : Prop :=
  match t.completed with
  | none => t.joined = false ∧
    ActivationWf p types s.heap log pools atoms t.tid t.frameId t.funcId t.regs
      t.curView t.effView t.hwStack g.toActivation ∧
    (∃ ft, types.get t.funcId = some ft ∧ CheckedExpr env g.func ft g.ctx t.expr ∧
      ∃ z, verifyExpr env g.func g.ctx t.expr = some z) ∧
    (∀ ft, types.get t.funcId = some ft →
      ControlMatches env g.func ft g.ctx g.inst t.joins t.joinLoops t.loopTarget) ∧
    ListMatches (FrameWf p types env s.heap log pools atoms t) t.callStack g.saved ∧
    StackRetWf p t.tid (RetSpec.ofFunc g.func g.inst) g.rootRet g.saved ∧
    worldProduct (g.frameWorld :: g.saved.map (fun f => f.frameWorld)) = some g.threadWorld
  | some vs => t.callStack = [] ∧ t.hwStack = [] ∧ g.saved = [] ∧
    if t.joined then g.threadWorld = .empty else
      g.threadWorld = g.retWorld ∧ g.rootRet.Satisfies p s.heap log pools atoms t.tid t.frameId t.curView
        vs g.retWorld

structure ThreadWf (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (log : PackLog) (pools : PoolTable) (atoms : AtomicTable) (t : ThreadState)
    (g : ThreadGhost) : Prop where
  views : ViewWf s.heap t g.threadWorld
  used : t.stackUsed = hwStackBytes t.hwStack +
    (t.callStack.map (fun f => hwStackBytes f.hwStack)).sum + callFrameOverhead p.wordWidth * t.callStack.length
  body : ThreadBodyWf p types env s log pools atoms t g

structure ConcGhost where
  log : PackLog
  pools : PoolTable
  atoms : AtomicTable
  threads : SortedMap Nat ThreadGhost
  threadWorld : WorldPerm
  poolWorld : WorldPerm
  globalWorld : WorldPerm

def ConcGhost.Components (g : ConcGhost) : List WorldPerm :=
  g.threads.entries.map fun x => x.2.threadWorld

structure ConcGhost.Separated (g : ConcGhost) : Prop where
  threads : worldProduct g.Components = some g.threadWorld
  pools : g.pools.totalWorld = some g.poolWorld
  total : PCM.op g.threadWorld g.poolWorld = some g.globalWorld

def ConcGhost.ThreadAt (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (g : ConcGhost) (log : PackLog) (tid : Nat) : Prop :=
  Option.Rel (fun t a => t.tid = tid ∧ tid < s.nextTid ∧
    ThreadWf p types env s log g.pools g.atoms t a ∧
    (t.completed = none → HandleMatches env s g.threads a.toActivation ∧
      ∀ f ∈ a.saved, HandleMatches env s g.threads f.toActivation))
    (s.threads.find? tid) (g.threads.find? tid)

/-- Every message of an active atomic object is witnessed by some holder of an
atomic share on that object (either a thread or a frozen read-only loan).
When a thread holds `.atomic .one`, PCM exclusivity forces that thread itself to
be the witness, catching `curView` up to `m.stamp` and `m.relView` for `demoteAtomic`. -/
def ConcGhost.AtomicWitness (s : ConcState) (g : ConcGhost) : Prop :=
  ∀ k a m, g.atoms.find? k = some a → m ∈ s.heap.msgs →
    m.matchesObject a.loc a.phase.off a.phase.width k = true →
    (∃ tid t tg d, s.threads.find? tid = some t ∧ g.threads.find? tid = some tg ∧
      tg.threadWorld.lookup (.slot a.loc a.phase.off) = .atomic d (a.phase.off,a.phase.width) ∧
      m.stamp.le t.curView ∧ m.relView.le t.curView) ∨
    (∃ pid pe elem d, g.pools.find? pid = some pe ∧ elem ∈ pe.roOwned ∧
      elem.world.lookup (.slot a.loc a.phase.off) = .atomic d (a.phase.off,a.phase.width) ∧
      m.stamp.le elem.initView ∧ m.relView.le elem.initView)

/-- Semantic obligations are stable under allocation of fresh log indices.
The extension is required to validate its own new entries. -/
structure ConcGhost.Valid (p : Prog) (types : ProgTypes) (s : ConcState)
    (env : Env) (g : ConcGhost) : Prop where
  history : ConcPackLogWf p g.pools g.log
  separated : g.Separated
  atomicWitness : g.AtomicWitness s
  heap : ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
    ConcHeapSat p s log g.pools g.atoms g.globalWorld
  threads : ∀ log, PackLogExt g.log log → ∀ tid, g.ThreadAt p types env s log tid

structure ConcStateWf (p : Prog) (types : ProgTypes) (s : ConcState) : Prop where
  verified : verifyProg p = .ok ()
  collected : collectProgTypes p = some types
  status : s.status ≠ .stuck
  model : s.status = .running → ∃ env g, index p = some env ∧ ConcGhost.Valid p types s env g

namespace ConcStateWf
variable {p : Prog} {types : ProgTypes} {s : ConcState} {env : Env} {g : ConcGhost}

theorem not_stuck (wf : ConcStateWf p types s) : s.status ≠ .stuck := wf.status

theorem of_terminal (wf : ConcStateWf p types s) {s' : ConcState}
    (notStuck : s'.status ≠ .stuck) (notRun : s'.status ≠ .running) :
    ConcStateWf p types s' :=
  ⟨wf.verified, wf.collected, notStuck, fun run => False.elim (notRun run)⟩

theorem mono_log (valid : ConcGhost.Valid p types s env g) {log}
    (ext : PackLogExt g.log log) (ok : ConcPackLogWf p g.pools log) :
    ConcGhost.Valid p types s env {g with log} :=
  ⟨ok, ⟨valid.separated.threads,valid.separated.pools,valid.separated.total⟩, valid.atomicWitness,
    fun l le => valid.heap l (packLogExt_trans ext le),
    fun l le => valid.threads l (packLogExt_trans ext le)⟩

private theorem factor {ws : List WorldPerm} {w total : WorldPerm} (mem : w ∈ ws)
    (prod : worldProduct ws = some total) : ∃ rest, PCM.op w rest = some total := by
  induction ws generalizing total with
  | nil => cases mem
  | cons a ws ih =>
    rw [worldProduct] at prod
    obtain ⟨b,hb,ab⟩ := option_bind_some prod
    rcases List.mem_cons.mp mem with eq | tail
    · exact ⟨b,eq.symm ▸ ab⟩
    obtain ⟨c,hc⟩ := ih tail hb
    obtain ⟨d,_,hd⟩ := PCM.op_assoc_swap hc ab
    exact ⟨d,hd⟩

private theorem map_member {α β} {l : List α} {x : α} (f : α → β) (m : x ∈ l) :
    f x ∈ l.map f := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem flat_member {α β} {l : List α} {x : α} {b : β}
    (f : α → List β) (m : x ∈ l) (h : b ∈ f x) : b ∈ l.flatMap f := by
  induction m with
  | head => rw [List.flatMap_cons]; exact List.mem_append.mpr (.inl h)
  | tail _ _ ih => rw [List.flatMap_cons]; exact List.mem_append.mpr (.inr ih)

theorem thread_disjoint_world (valid : ConcGhost.Valid p types s env g) {tid a}
    (atTid : g.threads.find? tid = some a) :
    ∃ others rest, PCM.op a.threadWorld others = some g.threadWorld ∧
      PCM.op others g.poolWorld = some rest ∧ PCM.op a.threadWorld rest = some g.globalWorld := by
  have mem : a.threadWorld ∈ g.Components :=
    map_member (fun x => x.2.threadWorld) ((SortedMap.find?_eq_some_iff_mem ..).mp atTid)
  obtain ⟨others,join⟩ := factor mem valid.separated.threads
  obtain ⟨rest,other,total⟩ := PCM.op_assoc_right join valid.separated.total
  exact ⟨others,rest,join,other,total⟩

private theorem imm_frame {x y w : WorldPerm} {f : IsaFeat}
    (join : PCM.op x y = some w) (hit : x.lookup (.feat f) = .imm) :
    w.lookup (.feat f) = .imm := by
  have atKey := SortedFinMap.op_lookup join (.feat f)
  rw [hit] at atKey
  exact perm_op_imm_left atKey

private theorem feat_lookup {h pools atoms log R tid frame v i cs w f}
    (vis : CapListVis p h pools atoms log R tid frame v i cs w) (mem : .feat f ∈ cs) :
    w.lookup (.feat f) = .imm := by
  induction mem generalizing w with
  | head =>
    cases vis with
    | cons hd _ join =>
      cases hd with
      | flat den _ _ _ =>
        cases den
        exact imm_frame join (SortedFinMap.lookup_singleton_eq ..)
  | tail _ _ ih =>
    cases vis with
    | cons _ tl join => exact imm_frame ((PCM.op_comm _ _).trans join) (ih tl)

/-- A live feature in the current linear context is supported by the machine.
Use the ghost model supplied by `ConcStateWf.model` for the running state. -/
theorem feat_sound (valid : ConcGhost.Valid p types s env g) {tid t a k f}
    (get : s.threads.find? tid = some t) (ghost : g.threads.find? tid = some a)
    (live : t.completed = none) (cap : a.ctx.cap k = some (.feat f)) :
    s.caps f = true := by
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [get,ghost] at rel
  cases rel with
  | some pair =>
    have body := pair.2.2.1.body
    unfold ThreadBodyWf at body
    rw [live] at body
    obtain ⟨_,act,_,_,_,_,prod⟩ := body
    have mem := map_member Prod.snd (Ctx.mem_liveCaps.mpr cap)
    obtain ⟨_,_,frames⟩ := option_bind_some prod
    obtain ⟨_,_,_,_,threads⟩ := thread_disjoint_world valid ghost
    exact (valid.heap _ (packLogExt_refl _) valid.history).featSound f
      (imm_frame threads (imm_frame frames (feat_lookup act.resources mem)))

theorem pool_disjoint_world (valid : ConcGhost.Valid p types s env g) {pid pe w}
    (atPool : g.pools.find? pid = some pe) (mem : w ∈ pe.worlds) :
    ∃ others rest, PCM.op w others = some g.poolWorld ∧
      PCM.op g.threadWorld others = some rest ∧ PCM.op w rest = some g.globalWorld := by
  have member : w ∈ g.pools.entries.flatMap (fun x => x.2.worlds) :=
    flat_member (fun x => x.2.worlds) ((SortedMap.find?_eq_some_iff_mem ..).mp atPool) mem
  obtain ⟨others,join⟩ := factor member valid.separated.pools
  obtain ⟨rest,other,total⟩ := PCM.op_assoc_swap join valid.separated.total
  exact ⟨others,rest,join,other,total⟩

theorem worldProduct_perm {xs ys : List WorldPerm} (h : xs.Perm ys) :
    worldProduct xs = worldProduct ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [worldProduct, worldProduct, ih]
  | swap x y l =>
    rw [worldProduct, worldProduct, worldProduct, worldProduct]
    cases h : worldProduct l with
    | none => rfl
    | some w =>
      dsimp only [Option.bind]
      cases h1 : PCM.op y w with
      | none =>
        cases h2 : PCM.op x w with
        | none => rfl
        | some u =>
          cases h3 : PCM.op y u with
          | none => exact h3
          | some z =>
            obtain ⟨v,hv,_⟩ := PCM.op_assoc_swap h2 h3
            rw [hv] at h1; cases h1
      | some v =>
        cases h2 : PCM.op x v with
        | none =>
          cases h3 : PCM.op x w with
          | none => exact h2.symm
          | some u =>
            cases h4 : PCM.op y u with
            | none => exact h4.trans h2.symm
            | some z =>
              obtain ⟨v',hv',hz⟩ := PCM.op_assoc_swap h3 h4
              rw [h1] at hv'; cases hv'
              rw [hz] at h2; cases h2
        | some z =>
          obtain ⟨u,hu,hz⟩ := PCM.op_assoc_swap h1 h2
          rw [hu]; exact hz.trans h2.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem mem_perm_cons {α : Type} {x : α} {xs : List α} (mem : x ∈ xs) :
    ∃ ys, xs.Perm (x :: ys) := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨xs, .refl _⟩
    · obtain ⟨ys,hp⟩ := ih rest
      exact ⟨a :: ys, .trans (.cons a hp) (.swap _ _ _)⟩

private theorem perm_map {α β : Type} (f : α → β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.map f).Perm (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y l => exact .swap (f x) (f y) (l.map f)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem perm_mem {α : Type} {xs ys : List α} (h : xs.Perm ys) {x : α} (m : x ∈ xs) :
    x ∈ ys := by
  induction h with
  | nil => exact m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl | tl
    · exact .head _
    · exact .tail _ (ih tl)
  | swap a b l =>
    rcases List.mem_cons.mp m with rfl | m1
    · exact .tail _ (.head _)
    · rcases List.mem_cons.mp m1 with rfl | m2
      · exact .head _
      · exact .tail _ (.tail _ m2)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 m)

private theorem worldProduct_subset {α : Type} (f : α → WorldPerm) {xs ys : List α}
    (nd : xs.Pairwise (fun a b => a ≠ b)) (sub : ∀ x ∈ xs, x ∈ ys)
    {w total : WorldPerm} (hw : worldProduct (xs.map f) = some w)
    (ht : worldProduct (ys.map f) = some total) : ∃ rest, PCM.op w rest = some total := by
  induction xs generalizing ys w total with
  | nil =>
    cases hw; exact ⟨total, PCM.op_unit_left total⟩
  | cons a xs ih =>
    cases nd with
    | cons hne hnd =>
      obtain ⟨zs,hp⟩ := mem_perm_cons (sub a (.head _))
      have ht' : worldProduct ((a :: zs).map f) = some total :=
        (worldProduct_perm (perm_map f hp)).symm.trans ht
      rw [List.map_cons, worldProduct] at hw ht'
      obtain ⟨w1,hw1,ja⟩ := option_bind_some hw
      obtain ⟨t1,ht1,jb⟩ := option_bind_some ht'
      have sub' : ∀ x ∈ xs, x ∈ zs := by
        intro x mx
        have hmem := perm_mem hp (sub x (.tail _ mx))
        rcases List.mem_cons.mp hmem with rfl | hz
        · exact False.elim (hne x mx rfl)
        · exact hz
      obtain ⟨rest,hr⟩ := ih hnd sub' hw1 ht1
      obtain ⟨u,hu,hz⟩ := PCM.op_assoc_left hr jb
      rw [ja] at hu; cases hu
      exact ⟨rest, hz⟩

theorem flatMap_worlds_factor {xs : List (Nat × PoolEntry)} {x : Nat × PoolEntry}
    (mem : x ∈ xs) {total : WorldPerm}
    (prod : worldProduct (xs.flatMap (fun p => p.2.worlds)) = some total) :
    ∃ pw rest, worldProduct x.2.worlds = some pw ∧ PCM.op pw rest = some total := by
  induction xs generalizing total with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.flatMap_cons] at prod
    have splitAppend : ∀ {as bs : List WorldPerm} {t}, worldProduct (as ++ bs) = some t →
        ∃ a b, worldProduct as = some a ∧ worldProduct bs = some b ∧ PCM.op a b = some t := by
      intro as bs
      induction as with
      | nil => intro t h; exact ⟨.empty, t, rfl, h, PCM.op_unit_left t⟩
      | cons hd tl it =>
        intro t h
        rw [List.cons_append, worldProduct] at h
        obtain ⟨u,hu,jh⟩ := option_bind_some h
        obtain ⟨a,b,ha,hb,hab⟩ := it hu
        obtain ⟨c,hc,hj⟩ := PCM.op_assoc_left hab jh
        exact ⟨c, b, by rw [worldProduct, ha]; exact hc, hb, hj⟩
    obtain ⟨a,b,ha,hb,hab⟩ := splitAppend prod
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨a, b, ha, hab⟩
    · obtain ⟨pw,r,hpw,hr⟩ := ih rest hb
      obtain ⟨u,_,hu⟩ := PCM.op_assoc_swap hr hab
      exact ⟨pw, u, hpw, hu⟩

theorem worldProduct_subset_exists {α : Type} (f : α → WorldPerm) {xs ys : List α}
    (nd : xs.Pairwise (fun a b => a ≠ b)) (sub : ∀ x ∈ xs, x ∈ ys)
    {total : WorldPerm} (ht : worldProduct (ys.map f) = some total) :
    ∃ w rest, worldProduct (xs.map f) = some w ∧ PCM.op w rest = some total := by
  induction xs generalizing ys total with
  | nil => exact ⟨.empty, total, rfl, PCM.op_unit_left total⟩
  | cons a xs ih =>
    cases nd with
    | cons hne hnd =>
      obtain ⟨zs,hp⟩ := mem_perm_cons (sub a (.head _))
      have ht' : worldProduct ((a :: zs).map f) = some total :=
        (worldProduct_perm (perm_map f hp)).symm.trans ht
      rw [List.map_cons, worldProduct] at ht'
      obtain ⟨t1,ht1,jb⟩ := option_bind_some ht'
      have sub' : ∀ x ∈ xs, x ∈ zs := by
        intro x mx
        have hmem := perm_mem hp (sub x (.tail _ mx))
        rcases List.mem_cons.mp hmem with rfl | hz
        · exact False.elim (hne x mx rfl)
        · exact hz
      obtain ⟨w1,rest,hw1,hr⟩ := ih hnd sub' ht1
      obtain ⟨u,hu,hz⟩ := PCM.op_assoc_left hr jb
      exact ⟨u, rest, by rw [List.map_cons, worldProduct, hw1]; exact hu, hz⟩

theorem pool_roOwned_subset_exists (valid : ConcGhost.Valid p types s env g)
    {pid pe sync} {elems : List RoOwnedElem}
    (atPool : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync)
    (sub : ∀ e ∈ elems, e ∈ pe.roOwned)
    (disj : elems.Pairwise (fun a b => a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo)) :
    ∃ inner rest, worldProduct (elems.map RoOwnedElem.world) = some inner ∧
      PCM.op inner rest = some g.globalWorld := by
  have entries := (valid.heap g.log (packLogExt_refl _) valid.history).loans.entries pid pe atPool
  rw [mode] at entries
  have nonEmpty : ∀ e ∈ elems, e.range.lo < e.range.hi := fun e m => (entries.2.2.2.1 e (sub e m)).1
  have nd : elems.Pairwise (fun a b => a ≠ b) := by
    clear sub
    induction elems with
    | nil => exact .nil
    | cons a xs ih =>
      cases disj with
      | cons h1 h2 =>
        refine .cons (fun b mb eq => ?_) (ih h2 (fun e m => nonEmpty e (.tail _ m)))
        subst eq
        have lt := nonEmpty a (.head _)
        rcases h1 a mb with hle | hle <;> exact Nat.not_lt_of_ge hle lt
  obtain ⟨pw,r1,hpw,hr1⟩ := flatMap_worlds_factor ((SortedMap.find?_eq_some_iff_mem ..).mp atPool)
    valid.separated.pools
  rw [PoolEntry.worlds, mode, worldProduct] at hpw
  obtain ⟨allOwned,hall,houter⟩ := option_bind_some hpw
  obtain ⟨inner,r2,hprod,hr2⟩ := worldProduct_subset_exists RoOwnedElem.world nd sub hall
  obtain ⟨r3,_,hr3⟩ := PCM.op_assoc_swap hr2 houter
  obtain ⟨r4,_,hr4⟩ := PCM.op_assoc_right hr3 hr1
  obtain ⟨r5,_,hr5⟩ := PCM.op_assoc_swap hr4 valid.separated.total
  exact ⟨inner, r5, hprod, hr5⟩

theorem pool_roOwned_subset_factor (valid : ConcGhost.Valid p types s env g)
    {pid pe sync inner} {elems : List RoOwnedElem}
    (atPool : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync)
    (sub : ∀ e ∈ elems, e ∈ pe.roOwned)
    (disj : elems.Pairwise (fun a b => a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo))
    (prod : worldProduct (elems.map RoOwnedElem.world) = some inner) :
    ∃ rest, PCM.op inner rest = some g.globalWorld := by
  obtain ⟨inner', rest, hprod, hrest⟩ := pool_roOwned_subset_exists valid atPool mode sub disj
  rw [prod] at hprod; cases hprod
  exact ⟨rest, hrest⟩

/-! Changes to the heap and the auxiliary tables affect resource interpretations,
visibility and child results. Control, type agreement and stack accounting can
all be reused for a thread that did not step. -/
structure FrameTransport (p : Prog) (env : Env) (s s' : ConcState) (g g' : ConcGhost)
    (log : PackLog) (t : ThreadState) (a : ThreadGhost) : Prop where
  bytes : ∀ w, (w = a.threadWorld ∨ (t.completed = none ∧ ∃ f ∈ a.saved, w = f.frameWorld)) →
    BytesVisible s.heap w t.curView → BytesVisible s'.heap w t.curView
  values : t.completed = none → ∀ b, (b = a.toActivation ∨ ∃ f ∈ a.saved, b = f.toActivation) →
    ∀ r v x eff, b.ctx.val r = some v →
      ConcValSat p s.heap.raw g.pools log b.inst v x ∧ ValVisible p s.heap g.pools g.atoms log b.inst t.curView eff v x →
      ConcValSat p s'.heap.raw g'.pools log b.inst v x ∧ ValVisible p s'.heap g'.pools g'.atoms log b.inst t.curView eff v x
  caps : t.completed = none → ∀ b, (b = a.toActivation ∨ ∃ f ∈ a.saved, b = f.toActivation) →
    ∀ frame,
      CapListVis p s.heap g.pools g.atoms log (OwnedEntry p s.heap g.pools g.atoms log) t.tid frame t.curView b.inst
        (b.ctx.liveCaps.map Prod.snd) b.frameWorld →
      CapListVis p s'.heap g'.pools g'.atoms log (OwnedEntry p s'.heap g'.pools g'.atoms log) t.tid frame t.curView b.inst
        (b.ctx.liveCaps.map Prod.snd) b.frameWorld
  linked : t.completed = none → ∀ b, (b = a.toActivation ∨ ∃ f ∈ a.saved, b = f.toActivation) →
    ∀ k c, b.ctx.cap k = some c → CapLinked p.wordWidth s.heap g.pools g.atoms b.inst t.curView c →
      CapLinked p.wordWidth s'.heap g'.pools g'.atoms b.inst t.curView c
  handles : t.completed = none → ∀ b, (b = a.toActivation ∨ ∃ f ∈ a.saved, b = f.toActivation) →
    HandleMatches env s g.threads b →
    HandleMatches env s' g'.threads b
  result : ∀ vs, t.completed = some vs → t.joined = false →
    a.rootRet.Satisfies p s.heap log g.pools g.atoms t.tid t.frameId t.curView vs a.retWorld →
    a.rootRet.Satisfies p s'.heap log g'.pools g'.atoms t.tid t.frameId t.curView vs a.retWorld

theorem FrameTransport.thread {s' g' log t a}
    (tr : FrameTransport p env s s' g g' log t a)
    (inc : s.heap.maxView.le s'.heap.maxView)
    (old : ThreadWf p types env s log g.pools g.atoms t a) :
    ThreadWf p types env s' log g'.pools g'.atoms t a := by
  refine ⟨⟨old.views.release,old.views.current,View.trans old.views.acquire inc,
    tr.bytes _ (.inl rfl) old.views.readable⟩,old.used,?_⟩
  have act (on : t.completed = none) (b) (mem : b = a.toActivation ∨ ∃ f ∈ a.saved, b = f.toActivation)
      (frame fid regs eff stk)
      (h : ActivationWf p types s.heap log g.pools g.atoms t.tid frame fid regs t.curView eff stk b) :
      ActivationWf p types s'.heap log g'.pools g'.atoms t.tid frame fid regs t.curView eff stk b := by
    refine ⟨h.func,h.agreement,h.context,h.valsClosed,h.capsClosed,h.realizes,?_,
      tr.caps on b mem _ h.resources,fun k c hc => tr.linked on b mem k c hc (h.linked k c hc),h.stack⟩
    intro r v hv
    obtain ⟨x,reg,sat⟩ := h.regsSat r v hv
    exact ⟨x,reg,tr.values on b mem r v x _ hv sat⟩
  have frames (on : t.completed = none) (fs gs) (sub : ∀ f ∈ gs, f ∈ a.saved)
      (h : ListMatches (FrameWf p types env s.heap log g.pools g.atoms t) fs gs) :
      ListMatches (FrameWf p types env s'.heap log g'.pools g'.atoms t) fs gs := by
    induction fs generalizing gs with
    | nil => cases gs <;> exact h
    | cons f fs ih =>
      cases gs with
      | nil => exact h
      | cons b gs =>
        have mem := sub b (.head _)
        have wf := h.1
        exact ⟨⟨act on _ (.inr ⟨b,mem,rfl⟩) _ _ _ _ _ wf.saved,wf.control,
          tr.bytes _ (.inr ⟨on,b,mem,rfl⟩) wf.readable,wf.acquired,wf.resumedLink,wf.verified⟩,
          ih gs (fun _ m => sub _ (.tail _ m)) h.2⟩
  have body := old.body
  unfold ThreadBodyWf at body ⊢
  cases done : t.completed with
  | none =>
    rw [done] at body
    obtain ⟨hj,h,verified,ctrl,saved,prod⟩ := body
    exact ⟨hj,act done _ (.inl rfl) _ _ _ _ _ h,verified,ctrl,frames done _ _ (fun _ m => m) saved,prod⟩
  | some vs =>
    rw [done] at body
    obtain ⟨fs,stk,gs,res⟩ := body
    refine ⟨fs,stk,gs,?_⟩
    cases joined : t.joined <;> rw [joined] at res
    · exact ⟨res.1,tr.result vs done joined res.2⟩
    · exact res

theorem frame_thread_step (wf : ConcStateWf p types s) (idx : index p = some env)
    (old : ConcGhost.Valid p types s env g) {s' : ConcState} {g' : ConcGhost} {tid : Nat}
    (status : s'.status ≠ .stuck) (hist : ConcPackLogWf p g'.pools g'.log) (ext : PackLogExt g.log g'.log)
    (sep : g'.Separated) (aw : g'.AtomicWitness s')
    (heap : ∀ log, PackLogExt g'.log log → ConcPackLogWf p g'.pools log →
      ConcHeapSat p s' log g'.pools g'.atoms g'.globalWorld)
    (localStep : ∀ log, PackLogExt g'.log log → g'.ThreadAt p types env s' log tid)
    (unchanged : ∀ k, k ≠ tid → s'.threads.find? k = s.threads.find? k ∧
      g'.threads.find? k = g.threads.find? k)
    (ids : s.nextTid ≤ s'.nextTid) (inc : s.heap.maxView.le s'.heap.maxView)
    (frame : ∀ log, PackLogExt g'.log log → ∀ k, k ≠ tid → ∀ t a,
      s.threads.find? k = some t → g.threads.find? k = some a →
      ThreadWf p types env s log g.pools g.atoms t a →
      FrameTransport p env s s' g g' log t a) :
    ConcStateWf p types s' := by
  refine ⟨wf.verified,wf.collected,status,fun _ => ⟨env,g',idx,hist,sep,aw,heap,?_⟩⟩
  intro log le k
  by_cases eq : k = tid
  · subst k; exact localStep log le
  have prior := old.threads log (packLogExt_trans ext le) k
  have same := unchanged k eq
  have rel := prior
  unfold ConcGhost.ThreadAt at rel
  cases ht : s.threads.find? k <;> cases ha : g.threads.find? k <;> rw [ht,ha] at rel
  · unfold ConcGhost.ThreadAt
    rw [same.1,same.2,ht,ha]
    exact .none
  · cases rel
  · cases rel
  · unfold ConcGhost.ThreadAt
    rw [same.1,same.2,ht,ha]
    cases rel with
    | some pair =>
      obtain ⟨id,bound,wf,handles⟩ := pair
      have tr := frame log le k eq _ _ ht ha wf
      refine .some ⟨id,Nat.lt_of_lt_of_le bound ids,tr.thread inc wf,?_⟩
      intro done
      exact ⟨tr.handles done _ (.inl rfl) (handles done).1,
        fun f m => tr.handles done _ (.inr ⟨f,m,rfl⟩) ((handles done).2 f m)⟩

end ConcStateWf

private theorem checked {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h

private theorem pass_check {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (if b then (throw msg >>= k) else k ()) = .ok ()) : b = false ∧ k () = .ok () := by
  cases b
  · exact ⟨rfl,h⟩
  · cases h

theorem checked_program {p : Prog} (h : verifyProg p = .ok ()) :
    ∃ e graph, index p = some e ∧ schemaOK e = true ∧ packsOK e = true ∧
      p.statics.all (staticOK e) = true ∧ p.funcs.mapM (checkFunc e) = some graph := by
  unfold verifyProg at h
  cases idx : index p with
  | none => rw [idx] at h; cases h
  | some e =>
    rw [idx] at h
    obtain ⟨sc,h⟩ := pass_check h
    obtain ⟨pk,h⟩ := pass_check h
    obtain ⟨_,h⟩ := pass_check h
    obtain ⟨_,h⟩ := pass_check h
    obtain ⟨st,h⟩ := pass_check h
    obtain ⟨_,h⟩ := pass_check h
    obtain ⟨_,h⟩ := pass_check h
    dsimp only at h
    cases fs : e.funcs.mapM (checkFunc e) with
    | none => rw [fs] at h; cases h
    | some graph =>
      refine ⟨e,graph,rfl,checked sc,checked pk,?_,?_⟩
      · rw [← (index_sound idx).prog]; exact checked st
      · rw [← (index_sound idx).prog]; exact fs

namespace ConcInit

theorem watermark (blocks : List AllocBlock) {a b : Nat} (ab : a ≤ b) :
    let fold := fun (n : Nat) (r : AllocBlock) => max n (r.baseAddr+r.size)
    b ≤ blocks.foldl fold b ∧ blocks.foldl fold a ≤ blocks.foldl fold b := by
  induction blocks generalizing a b with
  | nil => exact ⟨Nat.le_refl _,ab⟩
  | cons r rs ih =>
    have step : max a (r.baseAddr+r.size) ≤ max b (r.baseAddr+r.size) :=
      Nat.max_le.mpr ⟨Nat.le_trans ab (Nat.le_max_left ..),Nat.le_max_right ..⟩
    exact ⟨Nat.le_trans (Nat.le_max_left ..) (ih step).1,(ih step).2⟩

private theorem mod_sub_step {a b d : Nat} (hlt : a < b)
    (hmod : (b - a) % d = 0) : a + d ≤ b ∧ (b - (a + d)) % d = 0 := by
  have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
  have hle : d ≤ b - a := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
  have hadd : a + d ≤ b := by
    have := Nat.add_le_add_left hle a
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hlt)] at this
  have hsub : b - (a + d) = (b - a) - d := by rw [Nat.sub_add_eq]
  refine ⟨hadd,?_⟩
  rw [hsub]
  have hdvd : d ∣ b - a := Nat.dvd_of_mod_eq_zero hmod
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd (Nat.dvd_refl d))

theorem static_range_drop {p : Prog} {h : RawHeap} {log : PackLog} {r u stride}
    (size : u.byteSize? p.wordWidth p.schema = some stride)
    (ok : Static.RangeOk p h log r u) :
    ∀ off, r.lo ≤ off → off ≤ r.hi → (off - r.lo) % stride = 0 →
      Static.RangeOk p h log ⟨r.loc,off,r.hi⟩ u := by
  induction ok with
  | nil =>
    rename_i loc cur u'
    intro off le1 le2 _
    have eqo : off = cur := Nat.le_antisymm le2 le1
    subst eqo
    exact .nil
  | cons sz pos hd tl ih =>
    rename_i loc cur hi u' s'
    rw [size] at sz
    cases sz
    intro off le1 le2 hmod
    rcases Nat.eq_or_lt_of_le le1 with rfl | hlt
    · exact .cons size pos hd tl
    · obtain ⟨hstep,hmod'⟩ := mod_sub_step hlt hmod
      exact ih size off hstep le2 hmod'

theorem static_range_take {p : Prog} {h : RawHeap} {log : PackLog} {r u stride}
    (size : u.byteSize? p.wordWidth p.schema = some stride)
    (ok : Static.RangeOk p h log r u) :
    ∀ stop, r.lo ≤ stop → stop ≤ r.hi → (stop - r.lo) % stride = 0 →
      Static.RangeOk p h log ⟨r.loc,r.lo,stop⟩ u := by
  induction ok with
  | nil =>
    rename_i loc off u'
    intro stop le1 le2 _
    have eqs : stop = off := Nat.le_antisymm le2 le1
    subst eqs
    exact .nil
  | cons sz pos hd tl ih =>
    rename_i loc off hi u' s'
    rw [size] at sz
    cases sz
    intro stop le1 le2 hmod
    rcases Nat.eq_or_lt_of_le le1 with rfl | hlt
    · exact .nil
    · obtain ⟨hstep,hmod'⟩ := mod_sub_step hlt hmod
      exact .cons size pos hd (ih size stop hstep le2 hmod')

private theorem static_elem_to_vis {p : Prog} {h : RawHeap} {log : PackLog}
    {R : View → PackEntry → Prop} {tid frame v exact l off u}
    (ok : Static.ElemOk p h log l off u)
    (hR : ∀ en pd a, Static.StaticPackOk p h en pd a → EntrySat p h log en pd a → R v en) :
    ElemVisible p {raw := h} .empty .empty log R tid frame v exact l off u .empty :=
  Static.ElemOk.rec
    (motive_1 := fun off u _ => ElemVisible p {raw := h} .empty .empty log R tid frame v exact l off u .empty)
    (motive_2 := fun off ps fs _ => FieldsVisible p {raw := h} .empty .empty log R tid frame v exact l off ps fs .empty)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data d ar disc arm fs)
    (fun {off k en pd a reps bs} get sat sp disc count sb rb => by
      have cap : CapListVis p {raw := h} .empty .empty log R tid frame v en.armInst (en.caps a) en.innerWorld := by
        rw [PackEntry.caps,sp.2.1,sat.cartesian sp.1]; exact .nil
      have empty := sat.cartesian sp.1
      rw [← empty]
      exact .pack get sat.toConc (DomPoolsAt.refl .empty v en.pools) (fun _ _ => rfl) disc count sb rb cap (hR en pd a sp sat))
    .nil
    (fun r _ _ e fs => .cons r e fs (PCM.op_unit_left _))
    ok

theorem static_range_to_vis {p : Prog} {h : RawHeap} {log : PackLog}
    {R : View → PackEntry → Prop} {tid frame v exact r u}
    (ok : Static.RangeOk p h log r u)
    (hR : ∀ en pd a, Static.StaticPackOk p h en pd a → EntrySat p h log en pd a → R v en) :
    ElemRangeVisible p {raw := h} .empty .empty log R tid frame v exact r u .empty := by
  induction ok with
  | nil => exact .nil
  | cons sz pos hd _ ih =>
    exact .cons sz pos (static_elem_to_vis hd hR) ih (PCM.op_unit_left _)

private theorem mapM_all_static {i : Inst} (ps : List DeclPool) :
    (ps.map (fun _ => PoolRef.static)).mapM i.poolId =
      some (ps.map (fun _ => poolKey .static)) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.map_cons,Verify.mapM_cons,ih]; rfl

theorem resolve_all_static {i : Inst} (t : ElemTy DeclPool) :
    resolveElem i.poolId (t.mapPool (fun _ => PoolRef.static)) = some (Static.resolved t) := by
  cases t with
  | bits _ _ => rfl
  | data tid ps =>
    dsimp only [resolveElem, Static.resolved, ElemTy.mapPool]
    rw [mapM_all_static]; rfl
  | pack pid ps reps =>
    dsimp only [resolveElem, Static.resolved, ElemTy.mapPool]
    rw [mapM_all_static]; rfl

theorem static_range_visible {h : RawHeap} {l off stop} (v : View) :
    RangeVisible {raw := h} ⟨l,off,stop⟩ v :=
  ⟨fun _ _ _ => Nat.zero_le _⟩

private theorem all_static {p : Prog} {e : Env} {h : RawHeap}
    (idx : index p = some e) (sc : schemaOK e = true) (pk : packsOK e = true)
    (st : p.statics.all (staticOK e) = true) (geom : h.wellFormed p.wordWidth = true)
    (installed : h.staticsOk p = true) :
    Static.Register p (fun log => ∀ s ∈ p.statics, ∃ l, h.staticLocs.lookup s.id = some l ∧
      ∀ tid frame, ElemRangeVisible p {raw := h} .empty .empty log
        (OwnedEntry p {raw := h} .empty .empty log) tid frame .empty false
        ⟨l,0,s.bytes.length⟩ (Static.resolved s.elemTy) .empty) := by
  have regOk : Static.Register p (fun log => ∀ s ∈ p.statics, ∃ l, h.staticLocs.lookup s.id = some l ∧
      Static.RangeOk p h log ⟨l,0,s.bytes.length⟩ (Static.resolved s.elemTy)) := by
    apply Static.Register.all
    intro s mem
    obtain ⟨l,loc,ready⟩ := staticOK_range_ok idx sc pk st mem geom installed
    exact ready.map fun _ ok => ⟨l,loc,ok⟩
  refine regOk.map fun log allOk => ?_
  let R : View → PackEntry → Prop := fun _ en =>
    ∃ pd a, Static.StaticPackOk p h en pd a ∧ EntrySat p h log en pd a
  have post : ∀ w en, R w en → EntryStep p {raw := h} .empty .empty log R w en := by
    intro w en ⟨pd,a,sp,sat⟩
    refine ⟨pd,a,sat.toConc,?_⟩
    intro j t x gt gx
    have sok := sp.2.2 j t x gt gx
    cases ht : t.mapPool en.ref with
    | ptr ty owner lo hi =>
      rw [ht] at sok
      cases owner with
      | cell _ => cases sok
      | pool pr dep =>
        cases pr with
        | var _ => cases sok
        | static =>
          cases dep with
          | true => cases sok
          | false =>
            cases x with
            | ptr loc off =>
              obtain ⟨target,stop,stride,tmem,tloc,hlo,hhi,hty,dsize,dpos,offMod,lenMod,stopLe⟩ := sok
              obtain ⟨l0,blk,bs,bl⟩ := Static.block installed tmem
              have eqLoc : l0 = loc := by
                have h1 := bl.loc
                rw [tloc] at h1
                exact (Option.some.inj h1).symm
              subst eqLoc
              obtain ⟨l1,loc1,rok⟩ := allOk target tmem
              rw [tloc] at loc1
              cases loc1
              have live : blk.alive = true := (block_geometry geom bl.get).2.2.2 bl.static
              have leOff : off ≤ stop := by
                obtain ⟨_,_,vs,_⟩ := sat.payload
                rw [listGet_eq] at gt gx
                have hvs := payload_at vs gx
                rw [List.getElem?_map,gt,Option.map_some,ht] at hvs
                obtain ⟨_,_,_,_,_,_,hlo',hhi',hle,_⟩ := hvs
                rw [hlo] at hlo'; cases hlo'
                rw [hhi] at hhi'; cases hhi'
                exact hle
              have sliced : Static.RangeOk p h log ⟨l0,off,stop⟩ (Static.resolved target.elemTy) :=
                static_range_take dsize
                  (static_range_drop dsize rok off (Nat.zero_le _) (Nat.le_trans leOff stopLe) offMod)
                  stop leOff stopLe lenMod
              have tcopy : (Static.resolved target.elemTy).isCopy p.schema p.packs = true := by
                have hst : staticOK e target = true := by
                  suffices ∀ (xs : List StaticDecl), xs.all (staticOK e) = true → target ∈ xs → staticOK e target = true from
                    this p.statics st tmem
                  intro xs ha hm
                  induction xs with
                  | nil => cases hm
                  | cons hd tl ih =>
                    rw [List.all_cons] at ha
                    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ha
                    rcases List.mem_cons.mp hm with rfl | mt
                    · exact h1
                    · exact ih h2 mt
                obtain ⟨_,_,_,chk⟩ := staticOK_inv hst
                have hidx := (index_sound idx).prog
                have hc : target.elemTy.isCopy p.schema p.packs = true := by
                  rw [← hidx]; exact chk.copy
                exact (ElemTy.isCopy_mapPool _ _ _ target.elemTy).trans hc
              refine ⟨⟨0,stop,Static.resolved target.elemTy,rfl,hlo,hhi,
                hty.symm ▸ resolve_all_static target.elemTy,
                fun _ => ⟨⟨blk,bl.get,fun _ => live,leOff,bl.size.symm ▸ stopLe,fun _ => bl.static,
                  fun _ hfind => nomatch hfind⟩,
                  fun _ => ⟨tcopy, static_range_to_vis sliced (fun en' pd' a' sp' sat' => ⟨pd',a',sp',sat'⟩),
                    static_range_visible w⟩,
                  fun _ hfind => nomatch hfind⟩⟩,
                (fun _ _ _ _ h => nomatch h),
                (fun _ _ _ _ _ _ h => nomatch h)⟩
            | _ => cases sok
    | closure _ _ _ _ => rw [ht] at sok; cases sok
    | packTag _ _ _ _ => rw [ht] at sok; cases sok
    | packSlot _ _ _ _ _ _ => rw [ht] at sok; cases sok
    | _ => exact ⟨trivial, (fun _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ h => nomatch h)⟩
  intro s mem
  obtain ⟨l,loc,rok⟩ := allOk s mem
  refine ⟨l,loc,fun tid frame => ?_⟩
  exact static_range_to_vis rok (fun en pd a sp sat => ⟨R,post,pd,a,sp,sat⟩)

def startRegs (f : Func) (args : List RawVal) : RegEnv :=
  ((f.paramVals.map Prod.fst).zip args).foldl (fun rs x => rs.insert x.1 x.2) .empty

def mainThread (f : Func) (args : List RawVal) : ThreadState :=
  {tid := 0, funcId := f.id, expr := f.body, regs := startRegs f args}

theorem start_eq {f : Func} {args t} (start : Conc.startThread 0 f args = some t) :
    t = mainThread f args := by
  obtain ⟨_,_,eq⟩ := option_bind_some start
  have run (u : ThreadState) (xs : List (VReg × RawVal))
      (base : u = {mainThread f args with regs := u.regs}) :
      xs.foldl (fun u x => u.set x.1 x.2) u =
        {mainThread f args with regs := xs.foldl (fun rs x => rs.insert x.1 x.2) u.regs} := by
    induction xs generalizing u with
    | nil => exact base
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      rw [base]
      rfl
  cases eq
  exact run _ _ rfl

end ConcInit


open ConcInit

/-- Inputs of the closed machine have no pre-existing child, dynamic pool or
atomic phase. The initial history may already contain the argument packages. -/
structure InitEntryOk (p : Prog) (f : Func) (args : List RawVal) (h : RawHeap)
    (log : PackLog) (i : Inst) (w0 w : WorldPerm) : Prop where
  realizes : i.RealizesQuant f.quant
  history : PackLogWf p log
  argsSat : ListMatches (ValSat p h log i) (f.paramVals.map Prod.snd) args
  registers : ∀ r v, (r,v) ∈ f.paramVals → ∃ x, (startRegs f args).find? r = some x ∧
    ValSat p h log i v x ∧ ValVisible p {raw := h} .empty .empty log i .empty .empty v x
  resources : CapListVis p {raw := h} .empty .empty log
    (OwnedEntry p {raw := h} .empty .empty log) 0 0 .empty i
    (f.paramCaps.map Prod.snd) w0
  join : PCM.op (.stackTopPerm 0 0) w0 = some w
  heap : HeapSat p h w
  visible : BytesVisible {raw := h} w .empty
  linked : ∀ k c, (k,c) ∈ f.paramCaps → CapLinked p.wordWidth {raw := h} .empty .empty i .empty c
  noStack : ∀ k c l u d n a prev next, (k,CapTy.stackFrame c l u d n a prev next) ∉ f.paramCaps
  noChild : ∀ k v fn σ, (k,CapTy.threadHandle v fn σ) ∉ f.paramCaps
  authority : ∀ pid, w.lookup (.poolCap pid) ≠ .empty → pid = 0
  staticCap : w.lookup (.poolCap 0) = .empty ∨ w.lookup (.poolCap 0) = .imm
  noDead : ∀ pid, w.lookup (.poolDead pid) = .empty
  noTicket : ∀ pid l off, w.lookup (.reclaim pid l off) = .empty
  noFeat : ∀ f, w.lookup (.feat f) = .empty

namespace ConcInit

theorem val_mono {p h log i v x} (sat : ValSat p h log i v x) {next}
    (le : PackLogExt log next) : ValSat p h next i v x := by
  cases v
  case bits b => cases b <;> cases x <;> exact sat
  all_goals cases x <;> first | exact sat | skip
  all_goals
    obtain ⟨e,ref,eq⟩ := sat
    exact ⟨e,ref.mono_log le,eq⟩

private theorem guard_ok {b : Bool} {u} (guarded : (guard (b = true) : Option Unit) = some u) :
    b = true := by cases b <;> first | rfl | cases guarded

private theorem empty_ctx (ns : NomScope) (n) : CtxWf {names := ns, nextPack := n} := by
  refine ⟨Nat.le_refl _,rfl,?_,fun _ _ m => nomatch m⟩
  intro j
  constructor
  · intro h; cases h
  · rintro ⟨_,_,_,h⟩
    exact False.elim (Nat.not_lt_zero _ (Ctx.cap_bounds h).2)

private theorem values {e : Env} {x y : Ctx} {vs : ValPorts} (wf : CtxWf x)
    (ok : vs.all (fun (_,v) => validV e x.names v) = true)
    (run : vs.foldlM (fun z (k,v) => z.bindV k v) x = some y) :
    CtxWf y ∧ y.liveCaps = x.liveCaps ∧ y.joins = x.joins ∧ y.loop = x.loop ∧
    ∀ r v, y.val r = some v → (r,v) ∈ vs ∨ x.val r = some v := by
  induction vs generalizing x with
  | nil => cases run; exact ⟨wf,rfl,rfl,rfl,fun _ _ h => .inr h⟩
  | cons kv vs ih =>
    obtain ⟨k,v⟩ := kv
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := (Bool.and_eq_true ..).mp ok
    rw [List.foldlM_cons] at run
    obtain ⟨z,h,hz⟩ := option_bind_some run
    have wz := Ctx.bindV_wf wf h ((Bool.and_eq_true ..).mp head).1
    have same : z.names = x.names ∧ z.joins = x.joins ∧ z.loop = x.loop := by
      obtain ⟨_,_,q⟩ := option_bind_some h
      cases q; exact ⟨rfl,rfl,rfl⟩
    obtain ⟨yw,c,j,l,get⟩ := ih wz (by rw [same.1]; exact tail) hz
    obtain ⟨_,_,cs,fl,_⟩ := Ctx.bindV_inv h
    refine ⟨yw,?_,j.trans same.2.1,l.trans same.2.2,?_⟩
    · rw [c]; unfold Ctx.liveCaps Ctx.cap; rw [fl,cs]
    intro r t hr
    rcases get r t hr with mem | he
    · exact .inl (.tail _ mem)
    by_cases ne : r = k
    · subst r; rw [Ctx.bindV_val_same h] at he; cases he; exact .inl (.head _)
    · exact .inr ((Ctx.bindV_val_ne h ne).symm.trans he)

private theorem caps {x y : Ctx} {cs : CapPorts} (wf : CtxWf x)
    (run : cs.foldlM (fun z (k,c) => z.bindC k c) x = some y) :
    CtxWf y ∧ y.liveCaps.Perm (cs ++ x.liveCaps) ∧ y.joins = x.joins ∧
      y.loop = x.loop ∧ y.vs = x.vs := by
  induction cs generalizing x with
  | nil => cases run; exact ⟨wf,.refl _,rfl,rfl,rfl⟩
  | cons kc cs ih =>
    obtain ⟨k,c⟩ := kc
    rw [List.foldlM_cons] at run
    obtain ⟨z,h,hz⟩ := option_bind_some run
    obtain ⟨yw,perm,j,l,vs⟩ := ih (Ctx.bindC_wf wf h) hz
    rw [Ctx.bindC_liveCaps h wf.floor] at perm
    have same : z.joins = x.joins ∧ z.loop = x.loop := by
      obtain ⟨_,_,q⟩ := option_bind_some h
      dsimp only at q
      split at q
      · obtain ⟨_,_,q⟩ := option_bind_some q
        cases q; exact ⟨rfl,rfl⟩
      · cases q; exact ⟨rfl,rfl⟩
    exact ⟨yw,perm.trans (List.perm_cons_append_cons _ (.refl _)).symm,
      j.trans same.1,l.trans same.2,vs.trans (Ctx.bindC_inv h).2.2.1⟩

def EntryCtx (e : Env) (f : Func) (x : Ctx) : Prop :=
  ∃ ns y, f.quant.scope? = some ns ∧
    bindPorts e {names := ns.addNom .stack 0, nextPack := ns.noms.pack.length}
      f.paramVals f.paramCaps {} = some y ∧
    y.bindC y.cs.size (.stackTop 0 0) = some x

theorem entry_context {e f x} (start : EntryCtx e f x) :
    CtxWf x ∧ x.joins = .nil ∧ x.loop = none ∧
    (∀ r v, x.val r = some v → (r,v) ∈ f.paramVals) ∧
    (∀ r v, x.val r = some v → v.closedIn x.names = true) ∧
    (∀ k c, x.cap k = some c → c.closedIn x.names = true) ∧
    ScopeIncl f.quant.universals x.names ∧ ∃ k, x.liveCaps.Perm ((k,.stackTop 0 0)::f.paramCaps) := by
  obtain ⟨ns,y,scope,bind,top⟩ := start
  obtain ⟨u,fresh,bind⟩ := option_bind_some bind
  obtain ⟨_,ok,bind⟩ := option_bind_some bind
  obtain ⟨v,hv,hc⟩ := option_bind_some bind
  have wu := Ctx.fresh_wf (empty_ctx ..) fresh
  obtain ⟨_,extN,eq⟩ := Ctx.fresh_inv fresh
  have uNames : u.names = ns.addNom .stack 0 := by
    unfold extend at extN
    obtain ⟨_,_,extN⟩ := option_bind_some extN
    obtain ⟨_,_,extN⟩ := option_bind_some extN
    exact (Option.some.inj extN).symm
  have base : u.liveCaps = [] ∧ u.joins = .nil ∧ u.loop = none ∧ ∀ r, u.val r = none := by
    rw [eq]
    refine ⟨rfl,rfl,rfl,?_⟩
    intro r
    change (#[].getD r (none : Option V)) = none
    unfold Array.getD
    split
    · rename_i h; exact False.elim (Nat.not_lt_zero _ h)
    · rfl
  have valOk := (Bool.and_eq_true ..).mp (guard_ok ok)
  obtain ⟨wv,lv,jv,ov,get⟩ := values (e := e) (x := u) wu valOk.1 hv
  obtain ⟨wy,ly,jy,oy,vy⟩ := ConcInit.caps wv hc
  rw [lv,base.1,List.append_nil] at ly
  have vNames : v.names = u.names := by
    have aux : ∀ (ps : ValPorts) (a b : Ctx),
        ps.foldlM (fun z (k,v) => z.bindV k v) a = some b → b.names = a.names := by
      intro ps
      induction ps with
      | nil => intro a b h; cases h; rfl
      | cons kv ps ih =>
        intro a b h
        rw [List.foldlM_cons] at h
        obtain ⟨z,hz,rest⟩ := option_bind_some h
        have hzn : z.names = a.names := by
          obtain ⟨_,_,q⟩ := option_bind_some hz
          cases q; rfl
        exact (ih z b rest).trans hzn
    exact aux f.paramVals u v hv
  have yNames : y.names = v.names := by
    have aux : ∀ (cs : CapPorts) (a b : Ctx),
        cs.foldlM (fun z (k,c) => z.bindC k c) a = some b → b.names = a.names := by
      intro cs
      induction cs with
      | nil => intro a b h; cases h; rfl
      | cons kc cs ih =>
        intro a b h
        rw [List.foldlM_cons] at h
        obtain ⟨z,hz,rest⟩ := option_bind_some h
        have hzn : z.names = a.names := by
          obtain ⟨_,_,q⟩ := option_bind_some hz
          dsimp only at q
          split at q
          · obtain ⟨_,_,q⟩ := option_bind_some q; cases q; rfl
          · cases q; rfl
        exact (ih z b rest).trans hzn
    exact aux f.paramCaps v y hc
  have xNames : x.names = y.names := by
    obtain ⟨_,_,q⟩ := option_bind_some top
    obtain ⟨_,_,q⟩ := option_bind_some q
    cases q; rfl
  have namesEq : x.names = u.names := xNames.trans (yNames.trans vNames)
  have same : x.joins = y.joins ∧ x.loop = y.loop := by
    obtain ⟨_,_,q⟩ := option_bind_some top
    obtain ⟨_,_,q⟩ := option_bind_some q
    cases q; exact ⟨rfl,rfl⟩
  have valsMem : ∀ r t, x.val r = some t → (r,t) ∈ f.paramVals := by
    intro r t h
    have vx : x.val r = v.val r := by rw [Ctx.val,(Ctx.bindC_inv top).2.2.1,vy]; rfl
    rcases get r t (vx.symm.trans h) with m|bad
    · exact m
    rw [base.2.2.2] at bad; cases bad
  have permX : x.liveCaps.Perm ((y.cs.size,.stackTop 0 0)::f.paramCaps) := by
    rw [Ctx.bindC_liveCaps top wy.floor]
    exact .cons _ ly
  have listAll : ∀ {α} {xs : List α} {p : α → Bool}, xs.all p = true → ∀ a ∈ xs, p a = true := by
    intro α xs p hall a mem
    induction mem with
    | head => rw [List.all_cons] at hall; exact ((Bool.and_eq_true ..).mp hall).1
    | tail _ _ ih => rw [List.all_cons] at hall; exact ih ((Bool.and_eq_true ..).mp hall).2
  refine ⟨Ctx.bindC_wf wy top,same.1.trans (jy.trans (jv.trans base.2.1)),
    same.2.trans (oy.trans (ov.trans base.2.2.1)),valsMem,?_,?_,?_,y.cs.size,permX⟩
  · intro r t h
    have hm := valsMem r t h
    have hok := listAll valOk.1 (r,t) hm
    rw [namesEq]
    exact ((Bool.and_eq_true ..).mp hok).1
  · intro k c hc
    rcases List.mem_cons.mp (permX.subset (Ctx.mem_liveCaps.mpr hc)) with eq | m
    · cases congrArg Prod.snd eq
      rw [namesEq,uNames]
      change (0 :: ns.noms.stack).contains 0 = true
      rw [List.contains_cons]
      rfl
    · have hok := listAll valOk.2 (k,c) m
      rw [namesEq]
      exact ((Bool.and_eq_true ..).mp hok).1

  · rw [namesEq,uNames]
    unfold FuncQuant.scope? at scope
    split at scope <;> cases scope
    exact ScopeIncl.add ..

theorem perms {xs ys : CapPorts} (h : xs.Perm ys) :
    (xs.map Prod.snd).Perm (ys.map Prod.snd) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap _ _ _
  | trans _ _ l r => exact .trans l r

def ghostThread (f : Func) (x : Ctx) (i : Inst) (w : WorldPerm) : ThreadGhost :=
  { func := f, ctx := x, inst := i, frameWorld := w, rootRet := .ofFunc f i, saved := [], retWorld := .empty,
    threadWorld := w }

def initial (h : RawHeap) (start : Nat) (f : Func) (args : List RawVal)
    (caps : IsaFeat → Bool := fun _ => false) : ConcState :=
  {heap := {raw := h}, caps, nextAddr := Conc.highWater h start,
   threads := SortedMap.empty.insert 0 (mainThread f args)}

def ghost (f : Func) (x : Ctx) (i : Inst) (w : WorldPerm) (log : PackLog) : ConcGhost :=
  {log, pools := .empty, atoms := .empty, threads := SortedMap.empty.insert 0 (ghostThread f x i w),
   threadWorld := w, poolWorld := .empty, globalWorld := w}

/- The entry world is interpreted at thread and frame zero. The only
capability whose thread key comes from the instantiation is a handle.
It is excluded at entry and cannot be hidden in a verified pack. -/
inductive Future : Key → Prop where
  | stack {j f} : (j,f) ≠ (0,0) → Future (.stackTop j f)
  | sync {j} : j ≠ 0 → Future (.effect .sync j)
  | child {j} : Future (.threadHandle j)

def NoChild : C → Prop
  | .threadHandle .. => False
  | _ => True

private theorem hidden {p env h pools log e pd a} (idx : index p = some env)
    (pk : packsOK env = true) (sat : ConcEntrySat p h pools log e pd a) :
    ∀ c ∈ e.caps a, NoChild c := by
  have arm := sat.arm
  rw [listGet_eq] at arm
  have ok := (Static.pack_valid idx pk ((index_packs idx _).trans sat.decl)).2 a
    (List.mem_of_getElem? arm)
  obtain ⟨_,run⟩ := presentOption ok
  obtain ⟨_,g,_⟩ := option_bind_some run
  have pack := (Bool.and_eq_true_iff.mp (guard_ok g)).2
  unfold PackEntry.caps
  generalize a.hiddenCaps = cs at pack ⊢
  induction cs with
  | nil => exact fun _ m => nomatch m
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp pack
    intro b m
    cases m with
    | head => cases c <;> first | trivial | cases head
    | tail _ mem => exact ih tail _ mem

private theorem emptyJoin {x y w : WorldPerm} {k} (op : PCM.op x y = some w)
    (a : x.lookup k = .empty) (b : y.lookup k = .empty) : w.lookup k = .empty := by
  have eq := SortedFinMap.op_lookup op k
  rw [a,b] at eq
  exact Option.some.inj eq.symm

private theorem Future.single {k key : Key} {v : Perm} (f : Future k)
    (no : ¬ Future key) : (SortedFinMap.singleton key v).lookup k = .empty :=
  SortedFinMap.lookup_singleton_ne (k := key) (k' := k) (fun eq => no (eq ▸ f)) v

private theorem Future.slots {k l o n q} (f : Future k) :
    (slotRange l o n q).lookup k = .empty :=
  WorldPerm.lookup_slotRange_ne (by intro _ _ _ eq; subst k; cases f)

private theorem Future.flat {ww : WordWidth} {k i c w} (f : Future k) (den : denoteFlatCap ww i 0 0 c = some w)
    (no : NoChild c) : w.lookup k = .empty := by
  have bytes {r : ByteRange} {m} (d : r.flatWorld i m = some w) : w.lookup k = .empty := by
    unfold ByteRange.flatWorld Option.map at d
    split at d
    · cases d; rfl
    split at d <;> cases d; exact f.slots
  cases c with
  | threadHandle => cases no
  | stackTop =>
    cases den
    exact f.single (by intro h; cases h with | stack ne => exact ne rfl)
  | effect e =>
    cases e <;> cases den <;> apply f.single <;> intro h <;> cases h
    rename_i ne; exact ne rfl
  | feat => cases den; exact f.single (by intro h; cases h)
  | packCap => cases den
  | base | stackFrame | brand =>
    rw [denoteFlatCap] at den
    unfold Option.map at den
    split at den <;> cases den
    exact f.single (by intro h; cases h)
  | poolCap =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den; exact f.single (by intro h; cases h)
  | poolDead | «opaque» =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den; exact f.single (by intro h; cases h)
  | mem ty _ _ _ m =>
    cases ty <;> cases m <;> unfold denoteFlatCap at den
    all_goals first | cases den | (obtain ⟨_,_,d⟩ := option_bind_some den; exact bytes d)
  | pad =>
    obtain ⟨_,_,d⟩ := option_bind_some den; exact bytes d
  | atomic =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den; exact f.slots
  | tagTok | reclaim =>
    obtain ⟨_,_,den⟩ := option_bind_some den
    obtain ⟨_,_,den⟩ := option_bind_some den
    split at den
    · cases den; rfl
    obtain ⟨_,_,den⟩ := option_bind_some den
    cases den
    first | exact f.slots |
      exact SortedFinMap.lookup_range_out (Key.reclaim _ _) (Key.reclaim_strictMono _ _)
        (by intro _ _ _ eq; subst k; cases f) _

theorem Future.absent {p env h pools atoms log R v i cs w k} (f : Future k)
    (idx : index p = some env) (pk : packsOK env = true)
    (caps : CapListVis p h pools atoms log R 0 0 v i cs w) :
    (∀ c ∈ cs, NoChild c) → w.lookup k = .empty := by
  refine CapListVis.rec
    (motive_1 := fun _ _ _ _ w _ => w.lookup k = .empty)
    (motive_2 := fun _ _ _ _ _ w _ => w.lookup k = .empty)
    (motive_3 := fun _ _ _ w _ => w.lookup k = .empty)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ c w _ => NoChild c → w.lookup k = .empty)
    (motive_6 := fun _ cs w _ => (∀ c ∈ cs, NoChild c) → w.lookup k = .empty)
    (fun _ => rfl) (fun _ _ _ _ _ ih => ih)
    (fun _ sat _ _ _ _ _ _ _ _ ih => ih (hidden idx pk sat))
    rfl (fun _ _ _ op x y => emptyJoin op x y)
    rfl (fun _ _ _ _ op x y => emptyJoin op x y)
    trivial (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun d _ _ _ => f.flat d)
    (fun _ _ rd _ _ _ => ?_)
    (fun _ _ _ op ih _ => emptyJoin op f.slots ih)
    (fun den _ _ _ _ _ _ _ _ _ => f.flat den)
    (fun den _ _ _ _ _ _ _ _ _ => f.flat den)
    (fun _ sat _ _ _ ih _ => ih (hidden idx pk sat))
    (fun _ => rfl)
    (fun _ _ op x y no => emptyJoin op (x (no _ (.head _))) (y (fun _ m => no _ (.tail _ m))))
    caps
  unfold ByteRange.readWorld Option.map at rd
  split at rd
  · cases rd; rfl
  split at rd <;> cases rd; exact f.slots

theorem entryKeys {p f args h log i w0 w env} (idx : index p = some env)
    (pk : packsOK env = true) (entry : InitEntryOk p f args h log i w0 w) :
    ∀ k, Future k → w.lookup k = .empty := by
  intro k future
  refine emptyJoin entry.join (future.single (by intro h; cases h with | stack ne => exact ne rfl))
    (future.absent idx pk entry.resources ?_)
  have no := entry.noChild
  generalize f.paramCaps = cs at no ⊢
  induction cs with
  | nil => exact fun _ m => nomatch m
  | cons pair cs ih =>
    obtain ⟨n,c⟩ := pair
    intro b m
    cases m with
    | head => cases c <;> first | trivial | exact no n _ _ _ (.head _)
    | tail _ mem => exact ih (fun _ _ _ _ hit => no _ _ _ _ (.tail _ hit)) _ mem

theorem valid_signature {p env f id} (ok : verifyProg p = .ok ()) (idx : index p = some env)
    (fn : p.lookupFunc? id = some f) : validSig env (signature f) = true := by
  obtain ⟨e,graph,idx',_,_,_,run⟩ := checked_program ok
  rw [idx] at idx'; cases idx'
  have mem := List.mem_of_find?_eq_some fn
  generalize p.funcs = fs at run mem
  induction fs generalizing graph with
  | nil => cases mem
  | cons g fs ih =>
    rw [mapM_cons] at run
    obtain ⟨_,check,run⟩ := option_bind_some run
    obtain ⟨_,tail,_⟩ := option_bind_some run
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨_,h,_⟩ := option_bind_some check
      exact guard_ok h
    exact ih _ tail m

theorem first_thread {p f args h log i w0 w x env} {types : ProgTypes} {start next} {caps : IsaFeat → Bool}
    (entry : InitEntryOk p f args h log i w0 w) (ctx : EntryCtx env f x)
    (main : p.lookupFunc? p.main = some f)
    (fn : p.lookupFunc? f.id = some f) {ft : FuncTypes}
    (get : types.get f.id = some ft) (trace : CheckedExpr env f ft x f.body)
    (body : ∃ z, verifyExpr env f x f.body = some z) (le : PackLogExt log next)
    (valid : validSig env (signature f) = true) :
    ThreadWf p types env (initial h start f args caps) next .empty .empty
      (mainThread f args) (ghostThread f x i w) ∧
    HandleMatches env (initial h start f args caps)
      (SortedMap.empty.insert 0 (ghostThread f x i w)) (ghostThread f x i w).toActivation := by
  obtain ⟨wf,j,l,vals,vclosed,cclosed,params,k,perm⟩ := entry_context ctx
  have origin {r c} (cap : x.cap r = some c) : c = .stackTop 0 0 ∨ (r,c) ∈ f.paramCaps := by
    rcases List.mem_cons.mp (perm.subset (Ctx.mem_liveCaps.mpr cap)) with eq|m
    · exact .inl (congrArg Prod.snd eq)
    · exact .inr m
  have noTop : ∀ r d sv, (r,CapTy.stackTop d sv) ∉ f.paramCaps := by
    intro r d sv mem
    obtain ⟨ns,y,_,bind,top⟩ := ctx
    obtain ⟨u,fresh,bind⟩ := option_bind_some bind
    obtain ⟨_,ok,bind⟩ := option_bind_some bind
    obtain ⟨v,hv,hc⟩ := option_bind_some bind
    have wu := Ctx.fresh_wf (empty_ctx ..) fresh
    have valOk := (Bool.and_eq_true ..).mp (guard_ok ok)
    obtain ⟨wv,_,_,_,_⟩ := values (e := env) (x := u) wu valOk.1 hv
    obtain ⟨wy,ly,_,_,_⟩ := ConcInit.caps wv hc
    have hcap : y.cap r = some (.stackTop d sv) :=
      Ctx.mem_liveCaps.mp (ly.symm.subset (List.mem_append.mpr (.inl mem)))
    have htop := (wy.top r).mpr ⟨(Ctx.cap_bounds hcap).1,d,sv,hcap⟩
    unfold Ctx.bindC at top
    obtain ⟨_,_,top⟩ := option_bind_some top
    dsimp only at top
    rw [htop] at top
    cases top
  constructor
  · refine ⟨⟨View.refl _,View.refl _,View.refl _,entry.visible⟩,rfl,
      show ThreadBodyWf .. from ?_⟩
    refine ⟨rfl,⟨fn,⟨ft,get,trace.agrees⟩,wf,vclosed,cclosed,entry.realizes,?_,?_,?_,?_⟩,
      ⟨ft,get,trace,body⟩,?_,True.intro,
      ⟨RetSpec.Refines.refl ..,fun _ f' hf' => by rw [main] at hf'; cases hf'; exact ⟨rfl,rfl,rfl,rfl⟩,
        fun h => False.elim (Nat.not_lt_zero 0 h)⟩,PCM.op_unit_right w⟩
    · intro r v hv
      obtain ⟨value,get,sat,vis⟩ := entry.registers r v (vals _ _ hv)
      exact ⟨value,get,(val_mono sat le).toConc,vis.mono_log le⟩
    · exact CapListVis_perm (perms perm.symm)
        (.cons (.flat rfl True.intro True.intro True.intro)
          (entry.resources.mono_log le (fun _ own => own.mono_log le)) entry.join)
    · intro r c hc
      rcases origin hc with eq|m
      · subst c; trivial
      · exact entry.linked _ _ m
    · refine ⟨?_,?_,?_⟩
      · intro r d sv hc
        rcases origin hc with eq|m
        · cases eq; rfl
        exact False.elim (noTop r d sv m)
      · intro r c a b d n align prev last hc
        rcases origin hc with eq|m
        · cases eq
        exact False.elim (entry.noStack _ _ _ _ _ _ _ _ _ m)
      · intro d loc n no; cases d <;> cases no
    · intro u _
      exact .empty valid params entry.realizes j l
  · intro r v id σ hc
    rcases origin hc with eq|m
    · cases eq
    exact False.elim (entry.noChild _ _ _ _ m)

private theorem first_state {p f args h log i w0 w x env} {types : ProgTypes} {start code} {caps : IsaFeat → Bool}
    (entry : InitEntryOk p f args h log i w0 w) (ctx : EntryCtx env f x)
    (main : p.lookupFunc? p.main = some f)
    (fn : p.lookupFunc? f.id = some f) {ft : FuncTypes}
    (get : types.get f.id = some ft) (trace : CheckedExpr env f ft x f.body)
    (body : ∃ z, verifyExpr env f x f.body = some z)
    (ok : verifyProg p = .ok ()) (idx : index p = some env)
    (col : collectProgTypes p = some types) (pos : 0 < start)
    (init : RawHeap.initStaticHeap p code start = some h) (addr : CodeAddrsOk p h.codeAddrs) :
    ConcStateWf p types (initial h start f args caps) := by
  obtain ⟨env',_,idx',sc,pk,st,_⟩ := checked_program ok
  have keys := entryKeys idx' pk entry
  have reg := all_static idx' sc pk st entry.heap.geometry entry.heap.statics
  obtain ⟨next,ext,hist,statics⟩ := reg log entry.history
  have cons : ViewHeap.Consistent {raw := h} p.wordWidth := by
    apply ViewHeap.initStatic_consistent (p := p) (code := code) (start := start)
    rw [ViewHeap.initStatic,init]; rfl
  have water := watermark h.blocks (Nat.zero_le start)
  refine ⟨ok,col,(by intro bad; cases bad),fun _ => ⟨env,ghost f x i w next,idx,hist.toConc,
    ⟨PCM.op_unit_right w,rfl,PCM.op_unit_right w⟩,(fun _ _ _ h => nomatch h),?_,?_⟩⟩
  · intro l le history
    refine ⟨?_,cons,addr,history,entry.heap,?_,?_,(fun _ _ _ h => nomatch h),
      Nat.lt_of_lt_of_le pos water.1,water.2,View.refl _,View.refl _,
      (fun _ _ h => nomatch h),(fun _ _ h => nomatch h),
      fun f hit => nomatch (entry.noFeat f).symm.trans hit⟩
    · constructor
      · intro tid bound
        have ne : tid ≠ 0 := Nat.ne_of_gt bound
        exact ⟨fun _ => keys _ (.stack (fun e => ne (congrArg Prod.fst e))),
          keys _ (.sync ne),keys _ .child⟩
      intro tid t frame hit bound
      refine keys _ (.stack ?_)
      intro e
      cases e
      change (SortedMap.empty.insert 0 (mainThread f args)).find? 0 = some t at hit
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      exact Nat.not_succ_le_zero _ bound
    · exact ⟨rfl,entry.staticCap,statics l le,fun pid ne => .inl (entry.authority pid ne),
        fun pid ne => False.elim (ne (entry.noDead pid)),
        fun pid loc off ne => False.elim (ne (entry.noTicket pid loc off)),
        fun _ _ absent => (nomatch absent),fun _ _ absent => (nomatch absent),
        fun _ _ _ absent => (nomatch absent),fun _ _ absent => nomatch absent⟩
    · constructor <;> intros <;> contradiction
  · intro l le tid
    unfold ConcGhost.ThreadAt
    dsimp only [initial,ghost]
    by_cases hz : tid = 0
    · subst tid
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      obtain ⟨thr,handles⟩ := first_thread (start := start) (caps := caps) entry ctx main fn get trace body
        (packLogExt_trans ext le) (valid_signature ok idx fn)
      exact .some ⟨rfl,Nat.zero_lt_succ _,thr,fun _ => ⟨handles,fun _ no => nomatch no⟩⟩
    rw [SortedMap.find?_insert_ne _ _ hz,SortedMap.find?_insert_ne _ _ hz]
    exact .none

end ConcInit

private theorem initConcState_of_context {p : Prog} {types : ProgTypes} {s : ConcState} {args code start caps}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p args code start caps = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs)
    {f log i w0 w} (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w)
    {env x} (idx : index p = some env) (ctx : EntryCtx env f x)
    {ft : FuncTypes}
    (get : types.get f.id = some ft) (trace : CheckedExpr env f ft x f.body)
    (body : ∃ z, verifyExpr env f x f.body = some z) :
    ConcStateWf p types s := by
  obtain ⟨_,guarded,init⟩ := option_bind_some init
  have pos : 0 < start := by
    by_cases good : 0 < start
    · exact good
    unfold guard at guarded
    rw [ite_eq_right good] at guarded; cases guarded
  obtain ⟨f',find,init⟩ := option_bind_some init
  rw [main] at find; cases find
  obtain ⟨heap,hs,init⟩ := option_bind_some init
  obtain ⟨t,ts,init⟩ := option_bind_some init
  have fn : p.lookupFunc? f.id = some f := by
    have findId : ∀ fs : List Func, fs.find? (fun g => g.id == p.main) = some f →
        f.id = p.main := by
      intro fs; induction fs with
      | nil => intro no; cases no
      | cons a fs ih =>
        rw [List.find?_cons]
        cases he : a.id == p.main
        · exact ih
        · intro eq; cases eq; exact Nat.beq_eq.mp he
    rw [findId p.funcs main]; exact main
  unfold ViewHeap.initStatic at hs
  cases raw : RawHeap.initStaticHeap p code start with
  | none => rw [raw] at hs; cases hs
  | some h =>
    rw [raw] at hs; cases hs
    rw [start_eq ts] at init
    cases init
    exact first_state entry ctx main fn get trace body ok idx col pos raw addr

/-! Verifier replay uses the same collector as `FuncTypes.build`. -/
namespace TypeReplay

private abbrev replay := FuncTypes.collect
private abbrev record := FuncTypes.record
private abbrev appendSlots {α} : Array (Option α) → Array α → Nat → Array α :=
  FuncTypes.appendSlots
private abbrev replayArms := FuncTypes.collectArms
private abbrev recordArm := FuncTypes.recordArm

private def Dense {α} (n : Nat) (xs : Array (Option α)) : Prop :=
  n ≤ xs.size ∧ ∀ j, n ≤ j → j < xs.size → ∃ t, xs[j]? = some (some t)

private theorem full {α} (xs : Array (Option α)) : Dense xs.size xs :=
  ⟨Nat.le_refl _,fun _ le lt => False.elim (Nat.not_lt_of_ge le lt)⟩

private theorem Dense.push {α n} {xs : Array (Option α)} (d : Dense n xs) (a : α) :
    Dense n (xs.push (some a)) := by
  refine ⟨by rw [Array.size_push]; exact Nat.le_succ_of_le d.1,?_⟩
  intro j lo hi
  rw [Array.getElem?_eq_getElem hi]
  rw [Array.size_push] at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
  · obtain ⟨t,h⟩ := d.2 j lo lt
    rw [Array.getElem?_eq_getElem lt] at h
    exact ⟨t,by rw [Array.getElem_push_lt lt]; exact h⟩
  · subst j; exact ⟨a,by rw [Array.getElem_push_eq]⟩

private theorem fill {α} (src : Array (Option α)) (dst : Array α) (n : Nat)
    (len : dst.size + n = src.size) (d : Dense dst.size src) :
    (appendSlots src dst n).size = src.size ∧
    ∀ j, j < dst.size → (appendSlots src dst n)[j]? = dst[j]? := by
  induction n generalizing dst with
  | zero => exact ⟨len,fun _ _ => rfl⟩
  | succ n ih =>
    have lt : dst.size < src.size := len ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)
    obtain ⟨a,atSlot⟩ := d.2 dst.size (Nat.le_refl _) lt
    have eq : src.size - (n+1) = dst.size := by rw [← len,Nat.add_sub_cancel]
    rw [← eq] at atSlot
    have step : appendSlots src dst (n+1) = appendSlots src (dst.push a) n := by
      change appendSlots src (match src[src.size-(n+1)]? with
        | some (some v) => dst.push v | _ => dst) n = _
      rw [atSlot]
    have next : (dst.push a).size + n = src.size := by
      rw [Array.size_push,Nat.succ_add]; exact len
    obtain ⟨sz,keep⟩ := ih _ next ⟨by rw [Array.size_push]; exact lt,
      fun i lo hi => d.2 i (Nat.le_trans (by rw [Array.size_push]; exact Nat.le_succ _) lo) hi⟩
    rw [step]
    refine ⟨sz,?_⟩
    intro j lt
    have lo : j < (dst.push a).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt lt
    rw [keep j lo,Array.getElem?_eq_getElem lo,Array.getElem?_eq_getElem lt,
      Array.getElem_push_lt lt]

private def Prefix {α} (a b : Array α) : Prop :=
  a.size ≤ b.size ∧ ∀ j, j < a.size → b[j]? = a[j]?

private theorem Prefix.trans {α} {a b c : Array α} (ab : Prefix a b) (bc : Prefix b c) :
    Prefix a c := ⟨Nat.le_trans ab.1 bc.1,
      fun i lt => (bc.2 i (Nat.lt_of_lt_of_le lt ab.1)).trans (ab.2 i lt)⟩

private structure Keeps (a b : FuncTypes) : Prop where
  vs : Prefix a.vs b.vs
  cs : Prefix a.cs b.cs

private theorem Keeps.refl (a) : Keeps a a :=
  ⟨⟨Nat.le_refl _,fun _ _ => rfl⟩,⟨Nat.le_refl _,fun _ _ => rfl⟩⟩

private theorem Keeps.trans {a b c} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  ⟨ab.vs.trans bc.vs,ab.cs.trans bc.cs⟩

private theorem filled {α} (src : Array (Option α)) (dst : Array α) (n : Nat)
    (len : dst.size + n = src.size) (d : Dense dst.size src) {j a}
    (ge : dst.size ≤ j) (get : src.getD j none = some a) :
    (appendSlots src dst n)[j]? = some a := by
  have lt : j < src.size := by
    unfold Array.getD at get
    split at get
    · assumption
    · cases get
  induction n generalizing dst with
  | zero => exact False.elim (Nat.not_lt_of_ge (len ▸ ge) lt)
  | succ n ih =>
    have less := Nat.lt_of_le_of_lt ge lt
    obtain ⟨v,hv⟩ := d.2 dst.size (Nat.le_refl _) less
    have eq : src.size - (n+1) = dst.size := by rw [← len,Nat.add_sub_cancel]
    change (appendSlots src (match src[src.size-(n+1)]? with
        | some (some b) => dst.push b | _ => dst) n)[j]? = _
    rw [eq,hv]
    have next : (dst.push v).size + n = src.size := by
      rw [Array.size_push,Nat.succ_add]; exact len
    have dense : Dense (dst.push v).size src :=
      ⟨by rw [Array.size_push]; exact less,
        fun i lo hi => d.2 i (Nat.le_trans (by rw [Array.size_push]; exact Nat.le_succ _) lo) hi⟩
    rcases Nat.lt_or_eq_of_le ge with l|e
    · exact ih _ next dense (by rw [Array.size_push]; exact l)
    · subst j
      rw [Array.getD,dite_eq_left less] at get
      rw [Array.getElem?_eq_getElem less] at hv
      have va := Option.some.inj ((Option.some.inj hv).symm.trans get)
      have bound : dst.size < (dst.push v).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
      rw [(fill _ _ _ next dense).2 _ bound,Array.getElem?_eq_getElem bound,
        Array.getElem_push_eq,va]

private theorem Prefix.preserve {α} {a b : Array α} (keep : Prefix a b) {j : Nat} {v : α}
    (get : a[j]? = some v) : b[j]? = some v := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp get
  exact (keep.2 j lt).trans get


private def Known {α} (dst : Array α) (src : Array (Option α)) : Prop :=
  ∀ j v, j < dst.size → src[j]? = some (some v) → dst[j]? = some v

private def Saved (t : FuncTypes) (es : List Edit) : Prop :=
  ∀ j c, Edit.cap j (some c) ∈ es → t.cs[j]? = some c

private structure PastArrays (t : FuncTypes) (a : Ctx.Arrays) (undo : List Edit) : Prop where
  vs : Known t.vs a.1
  cs : Known t.cs a.2
  saved : Saved t undo

private abbrev Past (t : FuncTypes) (x : Ctx) := PastArrays t (x.vs,x.cs) x.undo

private theorem Known.push {α} {a : Array α} {b} (k : Known a b)
    (le : a.size ≤ b.size) (v) : Known a (b.push v) := by
  intro j u lt h
  have bound := Nat.lt_of_lt_of_le lt le
  rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; exact Nat.lt_succ_of_lt bound),
    Array.getElem_push_lt bound] at h
  exact k j u lt (by rw [Array.getElem?_eq_getElem bound]; exact h)

private theorem Known.extend {α} {a b : Array α} {src} (k : Known a src)
    (le : src.size ≤ a.size) (keep : Prefix a b) : Known b src := by
  intro j v _ get
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp get
  exact keep.preserve (k _ _ (Nat.lt_of_lt_of_le lt le) get)

private theorem Saved.extend {t u es} (k : Saved t es) (keep : Keeps t u) : Saved u es :=
  fun i c h => keep.cs.preserve (k i c h)

private theorem Saved.skip {t es} (k : Saved t es) {e}
    (no : ∀ i c, Edit.cap i (some c) ≠ e) : Saved t (e::es) :=
  fun j c m => k j c ((List.mem_cons.mp m).resolve_left (no j c))

private theorem Known.fill {α} {a : Array α} {src} (k : Known a src)
    (d : Dense a.size src) :
    Known (appendSlots src a (src.size - a.size)) src := by
  have len := Nat.add_sub_of_le d.1
  intro j v _ he
  rcases Nat.lt_or_ge j a.size with lt|ge
  · rw [(TypeReplay.fill _ _ _ len d).2 j lt]; exact k j v lt he
  · obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp he
    apply filled _ _ _ len d ge
    rw [Array.getD,dite_eq_left lt]
    rw [Array.getElem?_eq_getElem lt] at he
    exact Option.some.inj he

private theorem Past.take {t x y i c} (ok : Past t x) (h : x.take i = some (c,y))
    (lt : i < t.cs.size) : Past t y := by
  obtain ⟨get,arr,v,_,_,u,_⟩ := Ctx.take_inv h
  constructor
  · change Known t.vs y.vs
    rw [v]; exact ok.vs
  · change Known t.cs y.cs
    intro j a l hj
    rw [arr,Array.getElem?_setIfInBounds] at hj
    by_cases ne : i = j
    · rw [ite_eq_left ne,ite_eq_left (Ctx.cap_bounds get).2] at hj; cases hj
    rw [ite_eq_right ne] at hj
    exact ok.cs j a l hj
  · change Saved t y.undo
    rw [u]
    intro j a m
    rcases List.mem_cons.mp m with eq|m
    · cases eq
      obtain ⟨fl,bound⟩ := Ctx.cap_bounds get
      rw [Ctx.cap,ite_eq_right (Nat.not_lt_of_ge fl),Array.getD,dite_eq_left bound] at get
      exact ok.cs _ _ lt (by rw [Array.getElem?_eq_getElem bound]; exact congrArg some get)
    exact ok.saved _ _ m

private structure Pending (t : FuncTypes) (x : Ctx) : Prop where
  vs : Dense t.vs.size x.vs
  cs : Dense t.cs.size x.cs
  past : Past t x

private structure Fits (t : FuncTypes) (x : Ctx) : Prop where
  vs : t.vs.size = x.vs.size
  cs : t.cs.size = x.cs.size
  past : Past t x

private theorem Pending.fits {t x} (d : Pending t x) : Fits (record t x) x :=
  ⟨(fill x.vs t.vs _ (Nat.add_sub_of_le d.vs.1) d.vs).1,
   (fill x.cs t.cs _ (Nat.add_sub_of_le d.cs.1) d.cs).1,
   d.past.vs.fill d.vs,d.past.cs.fill d.cs,
   fun j c m => Prefix.preserve
     (a := t.cs) (b := (record t x).cs)
     ⟨(fill x.cs t.cs _ (Nat.add_sub_of_le d.cs.1) d.cs).1.symm ▸ d.cs.1,
      (fill x.cs t.cs _ (Nat.add_sub_of_le d.cs.1) d.cs).2⟩ (d.past.saved j c m)⟩

private theorem Fits.pending {t x} (f : Fits t x) : Pending t x :=
  ⟨f.vs.symm ▸ full x.vs,f.cs.symm ▸ full x.cs,f.past⟩

private theorem Pending.keeps {t x} (d : Pending t x) : Keeps t (record t x) :=
  ⟨⟨d.fits.vs.symm ▸ d.vs.1,(fill x.vs t.vs _ (Nat.add_sub_of_le d.vs.1) d.vs).2⟩,
    ⟨d.fits.cs.symm ▸ d.cs.1,(fill x.cs t.cs _ (Nat.add_sub_of_le d.cs.1) d.cs).2⟩⟩




/-- Calls accumulate edges at terminal tail calls. They are never an input
to an SSA binding, and are deliberately absent from the replay result. -/
private abbrev changeCalls (x : Ctx) (cs : List Nat) := {x with calls := cs}

private def Sim {α} (R : α → α → Prop) (a b : Option α) : Prop :=
  ∀ x, a = some x → ∃ y, b = some y ∧ R x y

private def Same (x y : Ctx) := ∃ cs, y = changeCalls x cs

private def Out (P : Ctx → Prop) (x y : Ctx) := P x ∧ Same x y

private theorem Sim.bind {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {a b : Option α} {k f : α → Option β} (h : Sim R a b)
    (tail : ∀ x y, R x y → Sim S (k x) (f y)) :
    Sim S (a >>= k) (b >>= f) := by
  intro z run
  obtain ⟨x,hx,hz⟩ := option_bind_some run
  obtain ⟨y,hy,rel⟩ := h _ hx
  rw [hy]
  exact tail x y rel _ hz

private theorem identical {α β : Type} {S : β → β → Prop}
    {a : Option α} {k f : α → Option β} (tail : ∀ x, Sim S (k x) (f x)) :
    Sim S (a >>= k) (a >>= f) := by
  intro z run
  obtain ⟨x,hx,hz⟩ := option_bind_some run
  rw [hx]
  exact tail x _ hz

private theorem ret {P : Ctx → Prop} {x : Ctx} {cs} (p : P x) :
    Sim (Out P) (some x) (some (changeCalls x cs)) :=
  fun _ h => by cases h; exact ⟨_,rfl,p,_,rfl⟩

private theorem dead {α} {R : α → α → Prop} {a} : Sim R none a :=
  fun _ h => nomatch h

private theorem bindV {t x} (ok : Pending t x) {i v cs} :
    Sim (Out (Pending t)) (x.bindV i v) ((changeCalls x cs).bindV i v) := by
  unfold Ctx.bindV
  apply identical
  intro
  exact ret ⟨ok.vs.push _,ok.cs,ok.past.vs.push ok.vs.1 _,ok.past.cs,
    ok.past.saved.skip (fun _ _ h => nomatch h)⟩

private theorem bindC {t x} (ok : Pending t x) {i c cs} :
    Sim (Out (Pending t)) (x.bindC i c) ((changeCalls x cs).bindC i c) := by
  unfold Ctx.bindC
  apply identical
  intro
  cases c <;> first | exact ret ⟨ok.vs,ok.cs.push _,ok.past.vs,ok.past.cs.push ok.cs.1 _,
    ok.past.saved.skip (fun _ _ h => nomatch h)⟩ | skip
  apply identical
  intro
  exact ret ⟨ok.vs,ok.cs.push _,ok.past.vs,ok.past.cs.push ok.cs.1 _,
    ok.past.saved.skip (fun _ _ h => nomatch h)⟩

private theorem fresh {t x} (ok : Pending t x) {q cs} :
    Sim (Out (Pending t)) (x.fresh q) ((changeCalls x cs).fresh q) := by
  unfold Ctx.fresh
  apply identical; intro
  apply identical; intro
  exact ret ⟨ok.vs,ok.cs,ok.past⟩

private structure Old (t : FuncTypes) (x : Ctx) : Prop where
  vs : Dense t.vs.size x.vs
  cs : t.cs.size = x.cs.size
  past : Past t x

private theorem Old.pending {t x} (ok : Old t x) : Pending t x :=
  ⟨ok.1,ok.2.symm ▸ full x.cs,ok.past⟩

private def Pair (P : Ctx → Prop) {α} (a b : α × Ctx) :=
  a.1 = b.1 ∧ Out P a.2 b.2

private theorem take {t x} (ok : Old t x) {i cs} :
    Sim (Pair (Old t)) (x.take i) ((changeCalls x cs).take i) := by
  rintro ⟨c,y⟩ get
  have v := Ctx.take_preserves_vs get
  have past := ok.past.take get (ok.2.symm ▸ (Ctx.cap_bounds (Ctx.take_inv get).1).2)
  refine ⟨(c,changeCalls y cs),?_,rfl,⟨v.symm ▸ ok.1,
    ok.2.trans (Ctx.take_size get).symm,past⟩,cs,rfl⟩
  obtain ⟨_,h,eq⟩ := option_bind_some get
  unfold Ctx.take
  change x.cap i >>= _ = _
  rw [h]; cases eq; rfl

private theorem useC {t x} (ok : Old t x) {i c cs} :
    Sim (Out (Old t)) (x.useC i c) ((changeCalls x cs).useC i c) := by
  intro y h
  obtain ⟨⟨a,z⟩,hz,eq,rest⟩ := take ok (cs := cs) _ (Ctx.useC_iff.mp h)
  change c = a at eq
  subst a
  exact ⟨z,Ctx.useC_iff.mpr hz,rest⟩

private theorem batch {α} {xs : List α} {P : Ctx → Prop} {x cs}
    {f : Ctx → α → Option Ctx} (ok : P x)
    (each : ∀ {y a cs}, P y → Sim (Out P) (f y a) (f (changeCalls y cs) a)) :
    Sim (Out P) (xs.foldlM f x) (xs.foldlM f (changeCalls x cs)) := by
  induction xs generalizing x cs with
  | nil => exact ret ok
  | cons a xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    apply Sim.bind (each ok)
    rintro y _ ⟨p,_,rfl⟩
    exact ih p

private theorem bindVs {t x} (ok : Pending t x) {ids ts cs} :
    Sim (Out (Pending t)) (x.bindVs ids ts) ((changeCalls x cs).bindVs ids ts) := by
  unfold Ctx.bindVs
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact bindV h

private theorem bindCs {t x} (ok : Pending t x) {ids ts cs} :
    Sim (Out (Pending t)) (x.bindCs ids ts) ((changeCalls x cs).bindCs ids ts) := by
  unfold Ctx.bindCs
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact bindC h

private theorem consume {t x} (ok : Old t x) {ids ts cs} :
    Sim (Out (Old t)) (x.consume ids ts) ((changeCalls x cs).consume ids ts) := by
  unfold Ctx.consume
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact useC h

private theorem Sim.weaken {P Q : Ctx → Prop} {a b} (h : Sim (Out P) a b)
    (imp : ∀ {y}, P y → Q y) : Sim (Out Q) a b := by
  intro x hx
  obtain ⟨y,hy,p,same⟩ := h _ hx
  exact ⟨y,hy,imp p,same⟩

private theorem oldFresh {t x} (ok : Old t x) {q cs} :
    Sim (Out (Old t)) (x.fresh q) ((changeCalls x cs).fresh q) := by
  unfold Ctx.fresh
  apply identical; intro
  apply identical; intro
  exact ret ⟨ok.1,ok.2,ok.past⟩

private theorem oldBindV {t x} (ok : Old t x) {i v cs} :
    Sim (Out (Old t)) (x.bindV i v) ((changeCalls x cs).bindV i v) := by
  unfold Ctx.bindV
  apply identical; intro
  exact ret ⟨ok.1.push _,ok.2,ok.past.vs.push ok.1.1 _,ok.past.cs,
    ok.past.saved.skip (fun _ _ h => nomatch h)⟩

private theorem oldBindVs {t x} (ok : Old t x) {ids ts cs} :
    Sim (Out (Old t)) (x.bindVs ids ts) ((changeCalls x cs).bindVs ids ts) := by
  unfold Ctx.bindVs
  apply identical; intro
  apply batch ok
  rintro _ ⟨_,_⟩ _ h
  exact oldBindV h

variable {p : Env} {t : FuncTypes} {x : Ctx} {cs : List Nat}

private theorem divideSim (ok : Old t x) {ticket i a b u v} :
    Sim (Out (Pending t)) (divide p x ticket i a b u v)
      (divide p (changeCalls x cs) ticket i a b u v) := by
  unfold divide
  apply Sim.bind (take ok)
  rintro ⟨c,y⟩ ⟨d,z⟩ ⟨eq,h,ns,hz⟩
  change c = d at eq
  change z = changeCalls y ns at hz
  change Old t y at h
  subst d z
  apply identical; intro
  apply identical; rintro ⟨_,_⟩
  apply identical; intro
  apply identical; intro
  apply Sim.bind (bindC h.pending)
  rintro _ _ ⟨a,_,rfl⟩
  apply identical; intro
  exact bindC a


private theorem afterTake {α : Type} {S : α → α → Prop} {i}
    {k f : C × Ctx → Option α} (h : Old t x)
    (tail : ∀ c y ns, Old t y → Sim S (k (c,y)) (f (c,changeCalls y ns))) :
    Sim S (x.take i >>= k) ((changeCalls x cs).take i >>= f) := by
  apply Sim.bind (take h)
  rintro ⟨c,y⟩ ⟨d,z⟩ ⟨eq,h,ns,hz⟩
  change c = d at eq
  change z = changeCalls y ns at hz
  subst d z
  exact tail _ _ _ h

private theorem appendSim (ok : Old t x) {ticket i j k} :
    Sim (Out (Pending t)) (appendMem p x ticket i j k)
      (appendMem p (changeCalls x cs) ticket i j k) := by
  unfold appendMem
  apply afterTake ok; intro _ _ _ h'
  apply afterTake h'; intro _ _ _ h
  apply identical; intro
  apply identical; rintro ⟨_,_⟩
  apply identical; rintro ⟨_,_⟩
  apply identical; intro
  apply identical; intro
  exact bindC h.pending

private theorem after {α : Type} {S : α → α → Prop} {P : Ctx → Prop}
    {a b : Option Ctx} {k f : Ctx → Option α} (h : Sim (Out P) a b)
    (tail : ∀ y ns, P y → Sim S (k y) (f (changeCalls y ns))) :
    Sim S (a >>= k) (b >>= f) := by
  apply Sim.bind h
  rintro y _ ⟨ok,_,rfl⟩
  exact tail _ _ ok

private theorem phaseSim (ok : Old t x) {b r o i a j} :
    Sim (Out (Pending t)) (phase p x b r o i a j)
      (phase p (changeCalls x cs) b r o i a j) := by
  unfold phase
  apply identical; intro v
  split
  · dsimp only
    split <;> apply identical <;> intro <;> apply identical <;> intro <;>
      apply identical <;> intro <;> apply identical <;> intro <;>
      apply after (useC ok) <;> intro _ _ h <;> exact bindC h.pending
  · exact dead

private theorem castSim (ok : Old t x) {u dst ptr i j proofs} :
    Sim (Out (Pending t)) (castMem p x u dst ptr i j proofs)
      (castMem p (changeCalls x cs) u dst ptr i j proofs) := by
  unfold castMem
  apply identical; intro
  split
  · apply afterTake ok; intro c _ _ a
    cases c <;> try exact dead
    apply identical; intro
    dsimp only
    split
    case' h_2 => apply identical; intro
    all_goals
      split
      · apply identical; intro
        apply identical; intro
        apply identical; intro
        apply after (oldBindV a); intro _ _ b
        exact bindC b.pending
      · apply after (oldBindV a); intro _ _ b
        exact bindC b.pending
  · exact dead

local macro "readArg" : tactic => `(tactic| (apply identical; intro))
local macro "matchArg" : tactic => `(tactic| (readArg; split <;> try exact dead))
local macro "takeArg" h:ident "as" z:ident : tactic =>
  `(tactic| (apply afterTake $h; intro c _ _ $z; cases c <;> try exact dead))

private theorem splitFieldsSim (ok : Old t x) {src o fs ds tag} :
    Sim (Out (Pending t)) (splitFields p x src o fs ds tag)
      (splitFields p (changeCalls x cs) src o fs ds tag) := by
  unfold splitFields
  takeArg ok as h
  rename_i ty _ _ _ _
  cases ty <;> try exact dead
  iterate 4 readArg
  exact bindCs h.pending

private theorem joinFieldsSim (ok : Old t x) {u c m fs ds o d ps tag} :
    Sim (Out (Pending t)) (joinFields p x u c m fs ds o d ps tag)
      (joinFields p (changeCalls x cs) u c m fs ds o d ps tag) := by
  unfold joinFields
  matchArg
  iterate 4 readArg
  apply after (consume ok); intro _ _ h
  exact bindC h.pending

private theorem ghostSim (ok : Old t x) (op : GhostOp) :
    Sim (Out (Pending t)) (Verify.ghost p x op) (Verify.ghost p (changeCalls x cs) op) := by
  cases op <;> unfold Verify.ghost
  case memSplit | reclaimSplit => exact divideSim ok
  case joinMem | joinReclaim => exact appendSim ok
  case splitFields | splitUninitVariant => exact splitFieldsSim ok
  case joinFields | joinVariant => exact joinFieldsSim ok
  case promoteAtomic | demoteAtomic => exact phaseSim ok
  case castMem => exact castSim ok
  case castPosVal =>
    apply identical; rintro ⟨_,_⟩
    readArg; readArg; exact bindV ok.pending
  case castPosCap =>
    apply identical; rintro ⟨_,_⟩
    apply afterTake ok; intro _ _ _ h
    apply identical; rintro ⟨_,_⟩
    readArg; exact bindC h.pending
  case alignWeaken => matchArg; readArg; exact bindV ok.pending
  case alignStep => matchArg; matchArg; readArg; exact bindV ok.pending
  case splitCap =>
    apply afterTake ok; intro _ _ _ h
    iterate 5 readArg
    exact bindCs h.pending
  case joinCap =>
    apply afterTake ok; intro _ _ _ h
    apply afterTake h; intro _ _ _ a
    iterate 5 readArg
    exact bindC a.pending
  case dupImm =>
    apply afterTake ok; intro _ _ _ h
    readArg; exact bindCs h.pending
  case dropImm =>
    apply afterTake ok; intro _ _ _ h
    readArg; exact ret h.pending
  case uninitPad =>
    takeArg ok as h
    rename_i m
    cases m <;> try exact dead
    readArg; exact bindC h.pending
  case poolDestroy =>
    takeArg ok as h
    rename_i m _
    cases m <;> try exact dead
    readArg; exact bindC h.pending
  case dropTag | padUninit | dropMem | emptyMem | redeem =>
    takeArg ok as h
    readArg; exact bindC h.pending
  case uncastMem _ _ k =>
    rcases k with _|⟨a,b⟩
    · matchArg; readArg; exact bindV ok.pending
    · exact castSim ok
  case brandNew =>
    readArg; apply bindC; exact ⟨ok.1,ok.pending.cs,ok.past⟩
  case dropBrand => takeArg ok as h; exact ret h.pending
  case poolNew =>
    apply after (oldFresh ok); intro _ _ h
    exact bindC h.pending
  case staticCap => exact bindC ok.pending
  case deposit =>
    matchArg; takeArg ok as h
    readArg
    split
    · readArg
      apply after (oldBindV h); intro _ _ a
      exact bindC a.pending
    · split <;> try exact dead
      readArg
      apply after (oldBindV h); intro _ _ a
      exact bindC a.pending
  case reclaimUninit =>
    matchArg; takeArg ok as h
    rename_i _ _ _ _ m
    cases m <;> try exact dead
    readArg; exact bindC h.pending

private def Safe (t : FuncTypes) (x : Ctx) : Prop :=
  Pending t x ∧ ∀ i k ps v, x.cap i = some (.packCap k ps v) → i < t.cs.size

private theorem Old.safe (h : Old t x) : Safe t x :=
  ⟨h.pending,fun _ _ _ _ he => h.2.symm ▸ (Ctx.cap_bounds he).2⟩

private theorem usePack (ok : Safe t x) {i k ps v} :
    Sim (Out (Safe t)) (x.useC i (.packCap k ps v))
      ((changeCalls x cs).useC i (.packCap k ps v)) := by
  intro y run
  have get := Ctx.useC_iff.mp run
  have lt := ok.2 _ _ _ _ (Ctx.take_inv get).1
  let z := changeCalls y cs
  have run' : (changeCalls x cs).take i = some (.packCap k ps v,z) := by
    unfold Ctx.take
    obtain ⟨_,h,eq⟩ := option_bind_some get
    change x.cap i >>= _ = _
    rw [h]; cases eq; rfl
  refine ⟨z,Ctx.useC_iff.mpr run',⟨⟨?_,?_,ok.1.past.take get lt⟩,?_⟩,cs,rfl⟩
  · rw [Ctx.take_preserves_vs get]; exact ok.1.vs
  · rw [(Ctx.take_inv get).2.1]
    constructor
    · rw [Array.size_setIfInBounds]; exact ok.1.cs.1
    intro j ge bound
    rw [Array.size_setIfInBounds] at bound
    rw [Array.getElem?_setIfInBounds,ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ge))]
    exact ok.1.cs.2 j ge bound
  intro j u qs w h
  by_cases ne : j = i
  · subst j; exact lt
  rw [Ctx.take_cap_ne get ne] at h
  exact ok.2 _ _ _ _ h

private theorem addedMem (ok : Old t x) {i u c l r m} :
    Sim (Out (Safe t)) (x.bindC i (.mem u c l r m))
      ((changeCalls x cs).bindC i (.mem u c l r m)) := by
  intro y run
  obtain ⟨z,h,pending,same⟩ := bindC ok.pending (cs := cs) _ run
  refine ⟨z,h,⟨pending,?_⟩,same⟩
  intro j k ps v he
  by_cases ne : j = i
  · subst j
    obtain ⟨eq,arr,_,floor,_⟩ := Ctx.bindC_inv run
    have le := (Ctx.cap_bounds he).1
    rw [floor,eq] at le
    rw [Ctx.bindC_cap_same run le] at he; cases he
  rw [Ctx.bindC_cap_ne run ne] at he
  exact ok.safe.2 _ _ _ _ he

private theorem packOutSim (ok : Pending t x) {pd k ps pv tag slots tok dep owner} :
    Sim (Out (Pending t)) (packOut x pd k ps pv tag slots tok dep owner)
      (packOut (changeCalls x cs) pd k ps pv tag slots tok dep owner) := by
  unfold packOut
  readArg
  apply after (fresh ok); intro _ _ a
  apply after (batch a (f := fun z d => z.bindV d (.packTag k ps pv owner)) (fun h => bindV h)); intro _ _ b
  apply after (batch b (α := Nat × Nat) (f := fun z (d,i) => z.bindV d (.packSlot k ps pv i dep owner)) (by rintro _ ⟨_,_⟩ _ h; exact bindV h)); intro _ _ c
  exact batch c (fun h => bindC h)

private theorem dataOutSim (ok : Pending t x) {ty ds pk dep owner} :
    Sim (Out (Pending t)) (dataOut p x ty ds pk dep owner)
      (dataOut p (changeCalls x cs) ty ds pk dep owner) := by
  unfold dataOut
  split
  · exact bindVs ok
  · readArg; exact packOutSim ok
  · exact dead

private def PackPair (t : FuncTypes) (a b : List Bool × PackOwner PoolRef × Ctx) :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Out (Safe t) a.2.2 b.2.2

private theorem packInSim (ok : Safe t x) {pd k ps pv tag slots tok} :
    Sim (PackPair t) (packIn x pd k ps pv tag slots tok)
      (packIn (changeCalls x cs) pd k ps pv tag slots tok) := by
  unfold packIn
  readArg
  dsimp only [Ctx.val,Ctx.cap,changeCalls]
  split
  case' h_3 => cases tok <;> dsimp only <;> try exact dead
  all_goals
    split <;> try exact dead
    try (rename_i he; rw [he])
    readArg; readArg; readArg
    split
    · readArg
      apply after (batch ok (f := fun z c => z.useC c (.packCap k ps pv)) (fun h => usePack h))
      intro _ _ a
      intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,a,_,rfl⟩
    · readArg
      try cases tok <;> try exact dead
      readArg
      intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,ok,_,rfl⟩

private theorem afterPack {α : Type} {S : α → α → Prop} {pd k ps pv tag slots tok}
    {f g : List Bool × PackOwner PoolRef × Ctx → Option α} (ok : Safe t x)
    (tail : ∀ ds owner y ns, Safe t y →
      Sim S (f (ds,owner,y)) (g (ds,owner,changeCalls y ns))) :
    Sim S (packIn x pd k ps pv tag slots tok >>= f)
      (packIn (changeCalls x cs) pd k ps pv tag slots tok >>= g) := by
  apply Sim.bind (packInSim ok)
  rintro ⟨ds,o,y⟩ ⟨es,u,z⟩ ⟨d,r,a,ns,s⟩
  change ds = es at d
  change o = u at r
  change z = changeCalls y ns at s
  subst es u z
  exact tail _ _ _ _ a

private theorem dataInSim (ok : Safe t x) {ty vs tok} :
    Sim (Out (Pending t)) (dataIn p x ty vs tok) (dataIn p (changeCalls x cs) ty vs tok) := by
  unfold dataIn
  split
  · readArg; exact ret ok.1
  · split <;> try exact dead
    matchArg; readArg
    apply afterPack ok; intro _ _ _ _ a
    readArg; exact ret a.1
  · exact dead

private theorem accessSim {α : Type} {S : α → α → Prop} {ptr one cap ts feat out write}
    {f g : E × Bool × PackOwner PoolRef × Ctx → Option α} (ok : Old t x)
    (tail : ∀ ty dep owner y ns, Safe t y →
      Sim S (f (ty,dep,owner,y)) (g (ty,dep,owner,changeCalls y ns))) :
    Sim S (access p x ptr one cap ts feat out write >>= f)
      (access p (changeCalls x cs) ptr one cap ts feat out write >>= g) := by
  let R := fun (a b : E × Bool × PackOwner PoolRef × Ctx) =>
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ Out (Safe t) a.2.2.2 b.2.2.2
  apply Sim.bind (R := R)
  · unfold access
    apply identical; rintro ⟨_,_,_,_⟩
    readArg; split
    · apply after (useC ok); intro _ _ a
      apply after (addedMem a); intro _ _ b
      intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,rfl,b,_,rfl⟩
    · matchArg; readArg; intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,rfl,ok.safe,_,rfl⟩
    · split
      · readArg; intro _ he; cases he; exact ⟨_,rfl,rfl,rfl,rfl,ok.safe,_,rfl⟩
      · split <;> readArg <;> intro _ he <;> cases he <;>
          exact ⟨_,rfl,rfl,rfl,rfl,ok.safe,_,rfl⟩
    · exact dead
  rintro ⟨ty,d,o,y⟩ ⟨ty',d',o',z⟩ ⟨a,b,c,h,ns,s⟩
  change ty = ty' at a
  change d = d' at b
  change o = o' at c
  change z = changeCalls y ns at s
  subst ty' d' o' z
  exact tail _ _ _ _ _ h

private theorem allocSim (ok : Old t x) {c l h a len ptr al} :
    Sim (Out (Old t)) (alloc x c l h a len ptr al)
      (alloc (changeCalls x cs) c l h a len ptr al) := by
  unfold alloc; readArg
  apply after (oldFresh ok); intro _ _ b
  exact oldBindVs b

private theorem memorySim (ok : Old t x) (op : MemOp) :
    Sim (Out (Pending t)) (memory p x op) (memory p (changeCalls x cs) op) := by
  cases op <;> unfold memory
  case load | take =>
    apply accessSim ok; intro _ _ _ _ _ h
    exact dataOutSim h.1
  case store | put =>
    apply accessSim ok; intro _ _ _ _ _ h
    exact dataInSim h
  case putTag =>
    matchArg; readArg; readArg
    apply after (useC ok); intro _ _ h
    exact bindC h.pending
  case mkPack =>
    readArg; readArg; readArg
    apply identical; rintro ⟨_,_,_⟩
    readArg
    apply after (consume ok); intro _ _ h
    exact packOutSim h.pending
  case openPack =>
    readArg; split <;> try exact dead
    apply afterPack ok.safe; intro _ _ _ _ b
    dsimp only
    split
    case' h_1 => readArg
    all_goals
      apply identical; rintro ⟨_,_,_⟩
      apply after (fresh b.1); intro _ _ a
      apply after (bindVs a); intro _ _ d
      apply after (bindVs d); intro _ _ e
      exact bindCs e
  case splitCut | splitIdxPos =>
    matchArg; readArg
    apply after (oldFresh ok); intro y ns a
    dsimp only [changeCalls]
    split <;> apply bindVs <;> exact ⟨a.1,a.pending.cs,a.past⟩
  case lenJoin => matchArg; matchArg; readArg; exact bindV ok.pending
  case lenBytes => matchArg; readArg; exact bindV ok.pending
  case oneLen => matchArg; exact bindV ok.pending
  case zeroLen => readArg; matchArg <;> exact bindV ok.pending
  case ptrSplit => matchArg; readArg; readArg; exact bindVs ok.pending
  case ptrJoin => matchArg; matchArg; readArg; exact bindV ok.pending
  case ptrField => apply identical; rintro ⟨_,_⟩; exact bindVs ok.pending
  case pushStack =>
    readArg; takeArg ok as a
    apply after (allocSim a); intro _ _ b
    apply bindCs; exact ⟨b.1,b.pending.cs,b.past⟩
  case popStack =>
    takeArg ok as a; readArg
    apply after (useC a); intro _ _ b
    apply after (useC b); intro _ _ c
    exact bindC c.pending
  case freeCell => takeArg ok as a; readArg; exact (useC a).weaken Old.pending
  case staticPtr =>
    readArg
    apply after (oldFresh ok); intro _ _ h
    readArg; exact bindVs h.pending
  case mkFnPtr => readArg; readArg; exact bindV ok.pending
  case mkClosure =>
    unfold closure; matchArg; readArg; split <;> try exact dead
    readArg; split <;> try exact dead
    iterate 5 readArg
    split <;> try exact dead
    readArg; exact bindV ok.pending

private theorem atomOutSim (ok : Pending t x) {ty ds pk dep} :
    Sim (Out (Pending t)) (atomOut p x ty ds pk dep)
      (atomOut p (changeCalls x cs) ty ds pk dep) := by
  unfold atomOut
  split
  · readArg; exact bindVs ok
  · exact dataOutSim ok

private theorem atomInEq (ok : Old t x) (ty vs) :
    atomIn p x ty vs = atomIn p (changeCalls x cs) ty vs := by
  unfold atomIn
  split
  · rfl
  · have f := dataInSim (p := p) (cs := cs) (ty := ty) (vs := vs) (tok := none) ok.safe
    have r := dataInSim (p := p) (cs := x.calls) (ty := ty) (vs := vs) (tok := none)
      (show Old t (changeCalls x cs) from ⟨ok.1,ok.2,ok.3⟩).safe
    cases a : dataIn p x ty vs none with
    | some y => obtain ⟨_,b,_⟩ := f _ a; rw [b]; rfl
    | none =>
      cases b : dataIn p (changeCalls x cs) ty vs none with
      | none => rfl
      | some z =>
        obtain ⟨y,c,_⟩ := r _ b
        change dataIn p x ty vs none = some y at c
        rw [a] at c; cases c

private theorem effectsSim (ok : Old t x) (op : EffectOp) :
    Sim (Out (Pending t)) (effects p x op) (effects p (changeCalls x cs) op) := by
  cases op <;> unfold effects
  case ioEmit | mmioStore | cpuRelax => readArg; exact ret ok.pending
  case mmioLoad => readArg; exact bindV ok.pending
  case atomicLoad => readArg; readArg; exact atomOutSim ok.pending
  case atomicStore =>
    readArg
    dsimp only
    rw [atomInEq (cs := cs) ok]
    readArg; exact ret ok.pending
  case atomicRmw =>
    readArg; readArg
    exact batch ok.pending (fun h => bindV h)
  case atomicCas =>
    readArg
    dsimp only
    rw [atomInEq (cs := cs) ok,atomInEq (cs := cs) ok]
    readArg
    apply after (atomOutSim ok.pending); intro _ _ a
    exact bindV a
  case fence => readArg; readArg; exact bindVs ok.pending
  case atomicWaitEq => readArg; readArg; exact ret ok.pending

private theorem Fits.old (h : Fits t x) : Old t x := ⟨h.pending.vs,h.cs,h.past⟩

private theorem stepSim (ok : Fits t x) (op : Instr) :
    Sim (Out (Pending t)) (step p x op) (step p (changeCalls x cs) op) := by
  cases op <;> unfold step
  · readArg; exact bindV ok.pending
  · exact ghostSim ok.old _
  · exact memorySim ok.old _
  · exact effectsSim ok.old _


private def ArmsOut (t : FuncTypes) (a b : Ctx × List Arm) :=
  a.2 = b.2 ∧ Out (Pending t) a.1 b.1

private theorem armsRet {arms} (h : Pending t x) :
    Sim (ArmsOut t) (some (x,arms)) (some (changeCalls x cs,arms)) :=
  fun _ eq => by cases eq; exact ⟨_,rfl,rfl,h,_,rfl⟩

private theorem openSim (ok : Old t x) {k ps pv tag slots tok specs} :
    Sim (ArmsOut t) (openArms p x k ps pv tag slots tok specs)
      (openArms p (changeCalls x cs) k ps pv tag slots tok specs) := by
  unfold openArms
  readArg; readArg
  apply afterPack ok.safe; intro _ _ _ _ h
  readArg; exact armsRet h.1

private theorem matchSim (ok : Old t x) {u r o cap specs} :
    Sim (ArmsOut t) (matchArms p x u r o cap specs)
      (matchArms p (changeCalls x cs) u r o cap specs) := by
  unfold matchArms
  matchArg; readArg; readArg
  split
  · matchArg
    apply after (useC ok); intro _ _ h
    readArg; readArg; exact armsRet h.pending
  · readArg; readArg; exact armsRet ok.pending
  · exact dead

private theorem narrowSim (ok : Old t x) {n} (op : NarrowCond) :
    Sim (ArmsOut t) (narrow p x n op) (narrow p (changeCalls x cs) n op) := by
  cases op <;> unfold narrow
  case brHasFeat => exact armsRet ok.pending
  case brSwitch | brLt | brLe | brDivLen | brTakeBytes | brAligned =>
    matchArg; readArg; exact armsRet ok.pending
  case brNz => matchArg <;> first | exact armsRet ok.pending | readArg; exact armsRet ok.pending
  case brUnconsLen => matchArg; exact armsRet ok.pending
  case brLtIdx =>
    matchArg; readArg
    apply after (oldFresh ok); intro _ _ h
    dsimp only [changeCalls]
    split <;> apply after (oldBindVs (t := t) _) <;>
      first | exact ⟨h.1,h.2,h.past⟩ | (intro _ _ a; exact armsRet a.pending)
  case brAdj => matchArg; matchArg; readArg; exact armsRet ok.pending
  case brPoolCastPod => matchArg; readArg; readArg; exact armsRet ok.pending
  case brAllocCell => readArg; exact armsRet ok.pending
  case brMatch => exact matchSim ok
  case brOpenPack => exact openSim ok
  case brSpawn => readArg; apply armsRet; exact ⟨ok.1,ok.pending.cs,ok.past⟩

private theorem inputsSim (ok : Old t x) {sig vs ids σ} :
    Sim (Out (Old t)) (inputs x sig vs ids σ) (inputs (changeCalls x cs) sig vs ids σ) := by
  unfold inputs
  readArg; readArg; exact consume ok

private theorem outputsSim (ok : Old t x) {sig vs ids σ q} :
    Sim (Out (Pending t)) (outputs x sig vs ids σ q)
      (outputs (changeCalls x cs) sig vs ids σ q) := by
  unfold outputs
  readArg
  apply after (oldFresh ok); intro _ _ h
  apply after (oldBindVs (t := t) _)
  · intro _ _ a; readArg; exact bindCs a.pending
  exact ⟨h.1,h.2,h.past⟩

private theorem callerSim (ok : Old t x) {target vs ids ds es σ q} :
    Sim (Out (Pending t)) (caller p x target vs ids ds es σ q)
      (caller p (changeCalls x cs) target vs ids ds es σ q) := by
  unfold caller
  apply identical; rintro ⟨_,_⟩
  apply after (inputsSim ok); intro _ _ h
  apply outputsSim; exact ⟨h.1,h.2,h.past⟩

private theorem bindPortsSim (ok : Pending t x) {vs ids q tc tp} :
    Sim (Out (Pending t)) (bindPorts p x vs ids q tc tp)
      (bindPorts p (changeCalls x cs) vs ids q tc tp) := by
  unfold bindPorts
  apply after (fresh ok); intro _ _ h
  readArg
  apply after (batch (P := Pending t)
    (f := fun z (i,v) => z.bindV i v) (α := Nat × V) _ _)
  · intro _ _ a
    apply batch a; rintro _ ⟨_,_⟩ _ b; exact bindC b
  · exact ⟨h.vs,h.cs,h.past⟩
  · rintro _ ⟨_,_⟩ _ b; exact bindV b

private theorem pushCount {α} (xs : List (Nat × α)) (a : Array α) :
    (xs.foldl (fun ar p => ar.push p.2) a).size = a.size + xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldl_cons,ih,Array.size_push,List.length_cons,Nat.succ_add]; rfl

private theorem armsKeep (ls : List Arm) (t : FuncTypes) :
    Keeps t (ls.foldl recordArm t) := by
  have push {α} (a : Array α) (vs : List (Nat × α)) :
      Prefix a (vs.foldl (fun ar p => ar.push p.2) a) := by
    induction vs generalizing a with
    | nil => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
    | cons v vs ih =>
      rw [List.foldl_cons]
      apply Prefix.trans _ (ih _)
      refine ⟨by rw [Array.size_push]; exact Nat.le_succ _,?_⟩
      intro j lt
      rw [Array.getElem?_eq_getElem lt,Array.getElem?_eq_getElem
        (by rw [Array.size_push]; exact Nat.lt_succ_of_lt lt),Array.getElem_push_lt lt]
  induction ls generalizing t with
  | nil => exact .refl _
  | cons a ls ih =>
    rw [List.foldl_cons]
    apply Keeps.trans _ (ih _)
    change Keeps t (if a.shared then t else
        ⟨a.vs.foldl (fun v i => v.push i.2) t.vs,a.cs.foldl (fun c i => c.push i.2) t.cs⟩)
    split
    · exact .refl _
    · exact ⟨push _ _,push _ _⟩

private theorem known_reserve {α} {a b : Array α} {x y : Array (Option α)}
    (k : Known a x) (eq : a.size = x.size) (same : ∀ j, y.getD j none = x.getD j none)
    (keep : Prefix a b) : Known b y := by
  intro j u _ get
  obtain ⟨lt,atj⟩ := Array.getElem?_eq_some_iff.mp get
  have h := same j
  rw [Array.getD,dite_eq_left lt,Array.getD] at h
  change y[j] = _ at h
  split at h
  · rename_i bound
    exact keep.preserve (k j u (by rw [eq]; exact bound)
      (by rw [Array.getElem?_eq_getElem bound]; exact congrArg some (h.symm.trans atj)))
  · cases h.symm.trans atj

private theorem reserveSim {a y} (ok : Fits t x) (h : reserve x a = some y) :
    Fits (recordArm t a) y ∧
      reserve (changeCalls x cs) a = some (changeCalls y cs) := by
  constructor
  · have keep : Keeps t (recordArm t a) := armsKeep [a] t
    obtain ⟨ex,_,un,_⟩ := reserve_inv h
    have past : Past (recordArm t a) y :=
      ⟨known_reserve ok.past.vs ok.vs ex.vals keep.vs,
       known_reserve ok.past.cs ok.cs ex.caps keep.cs,
       show Saved _ y.undo by rw [un]; exact ok.past.saved.extend keep⟩
    change Fits (if a.shared then t else
        ⟨a.vs.foldl (fun v i => v.push i.2) t.vs,a.cs.foldl (fun c i => c.push i.2) t.cs⟩) y
    rcases (reserve_inv h).2.2.2 with ⟨shared,eq⟩|⟨shared,v,c,_⟩
    · rw [ite_eq_left shared,eq]; exact ok
    · rw [shared,ite_eq_right (by decide)]
      refine ⟨?_,?_,?_⟩
      · dsimp only; rw [pushCount,ok.vs,v]
      · dsimp only; rw [pushCount,ok.cs,c]
      · unfold recordArm at past
        change Past (if a.shared then t else
          ⟨a.vs.foldl (fun v i => v.push i.2) t.vs,a.cs.foldl (fun c i => c.push i.2) t.cs⟩) y at past
        rw [shared,ite_eq_right (by decide)] at past
        exact past
  unfold reserve at h ⊢
  split at h
  · rename_i e; rw [ite_eq_left e]; cases h; rfl
  · rename_i e; rw [ite_eq_right e]
    obtain ⟨_,g,h⟩ := option_bind_some h
    obtain ⟨_,v,h⟩ := option_bind_some h
    obtain ⟨_,c,h⟩ := option_bind_some h
    cases h
    dsimp only [changeCalls]
    rw [g]
    exact (show _ from by
      change (_ >>= _) = _
      rw [v]
      change (_ >>= _) = _
      rw [c]; rfl)

private theorem reserveList {arms : List Arm} {y} (ok : Fits t x)
    (h : arms.foldlM reserve x = some y) :
    Fits (arms.foldl recordArm t) y ∧
    arms.foldlM reserve (changeCalls x cs) = some (changeCalls y cs) := by
  induction arms generalizing t x with
  | nil => cases h; exact ⟨ok,rfl⟩
  | cons a rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨z,run,h⟩ := option_bind_some h
    obtain ⟨fits,same⟩ := reserveSim (cs := cs) ok run
    rw [List.foldl_cons,List.foldlM_cons,same]
    exact ih fits h

private theorem foldSame {α : Type} (ls : List α) (f : Ctx → α → Ctx)
    (each : ∀ a z ns, f (changeCalls z ns) a = changeCalls (f z a) ns) (y ns) :
    ls.foldl f (changeCalls y ns) = changeCalls (ls.foldl f y) ns := by
  induction ls generalizing y with
  | nil => rfl
  | cons a ls ih => rw [List.foldl_cons,List.foldl_cons,each,ih]

private theorem via {α β : Type} {a : Option α} {x : α} {f : α → Option β} {v}
    (h : a = some x) (next : f x = v) : (a >>= f) = v := by rw [h]; exact next

private def PortMap {α} (arr : Array α) (xs : List (Nat × α)) :=
  ∀ i v, (i,v) ∈ xs → arr[i]? = some v

private def Armed (t : FuncTypes) (a : Arm) := PortMap t.vs a.vs ∧ PortMap t.cs a.cs

private theorem Known.install {α} {arr : Array α} {src : Array (Option α)} (k : Known arr src)
    {i v} (h : arr[i]? = some v) : Known arr (src.setIfInBounds i (some v)) := by
  intro j u lt get
  rw [Array.getElem?_setIfInBounds] at get
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl] at get
    split at get
    · cases get; exact h
    · cases get
  rw [ite_eq_right eq] at get; exact k _ _ lt get

private theorem fillPorts {α} (g : Ctx → Nat × α → Ctx) (arr : Array α)
    (step : ∀ y i v, Fits t y → arr[i]? = some v → Fits t (g y (i,v)))
    (xs : List (Nat × α)) (ports : PortMap arr xs) {y} (h : Fits t y) :
    Fits t (xs.foldl g y) := by
  induction xs generalizing y with
  | nil => exact h
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih (fun i v m => ports i v (.tail _ m))
    exact step y _ _ h (ports _ _ (.head _))

private theorem PortMap.extend {α} {a b : Array α} {xs} (map : PortMap a xs) (le : Prefix a b) :
    PortMap b xs := fun _ _ m => le.preserve (map _ _ m)

private theorem Armed.extend {u a} (arm : Armed t a) (le : Keeps t u) : Armed u a :=
  ⟨arm.1.extend le.vs,arm.2.extend le.cs⟩

private theorem reservePorts {α} {src dst : Array (Option α)} {ar : Array α}
    (vs : List (Nat × α)) (eq : ar.size = src.size)
    (h : vs.foldlM (fun a (i,_) => do guard (a.size == i); return a.push none) src = some dst) :
    PortMap (vs.foldl (fun a x => a.push x.2) ar) vs := by
  induction vs generalizing src ar with
  | nil => exact fun _ _ m => nomatch m
  | cons a vs ih =>
    obtain ⟨k,v⟩ := a
    rw [List.foldlM_cons] at h
    obtain ⟨_,step,rest⟩ := option_bind_some h
    obtain ⟨_,g,step⟩ := option_bind_some step
    cases step
    have key := eq.trans (Nat.beq_eq.mp (ConcInit.guard_ok g))
    rw [List.foldl_cons]
    intro i u m
    rcases List.mem_cons.mp m with he|m
    · cases he
      have keep (xs : List (Nat × α)) (a : Array α) (get : a[k]? = some v) :
          (xs.foldl (fun b x => b.push x.2) a)[k]? = some v := by
        induction xs generalizing a with
        | nil => exact get
        | cons p xs ih =>
          obtain ⟨bound,atI⟩ := Array.getElem?_eq_some_iff.mp get
          rw [List.foldl_cons]; apply ih
          rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; exact Nat.lt_succ_of_lt bound),
            Array.getElem_push_lt bound,atI]
      apply keep
      dsimp only
      rw [← key,Array.getElem?_eq_getElem (by rw [Array.size_push]; exact Nat.lt_succ_self _),
        Array.getElem_push_eq]
    exact ih (ar := ar.push v) (by rw [Array.size_push,Array.size_push,eq]) rest _ _ m

private theorem allocated {a y} (ok : Fits t x) (h : reserve x a = some y)
    (notShared : a.shared = false) : Armed (recordArm t a) a := by
  unfold reserve at h
  rw [notShared,ite_eq_right (by decide)] at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,v,h⟩ := option_bind_some h
  obtain ⟨_,c,_⟩ := option_bind_some h
  change Armed (if a.shared then t else
    ⟨a.vs.foldl (fun v i => v.push i.2) t.vs,a.cs.foldl (fun c i => c.push i.2) t.cs⟩) a
  rw [notShared,ite_eq_right (by decide)]
  exact ⟨reservePorts _ ok.vs v,reservePorts _ ok.cs c⟩

private theorem allocatedList {ls : List Arm} {y} (ok : Fits t x)
    (h : ls.foldlM reserve x = some y) :
    ∀ a ∈ ls, a.shared = false → Armed (ls.foldl recordArm t) a := by
  induction ls generalizing t x with
  | nil => exact fun _ no => nomatch no
  | cons b ls ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,step,rest⟩ := option_bind_some h
    intro a m plain
    rw [List.foldl_cons]
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact (allocated ok step plain).extend (armsKeep ..)
    exact ih (reserveSim (cs := []) ok step).1 rest a m plain

private def Copies (ls : List Arm) :=
  ∀ a ∈ ls, ∃ b ∈ ls, b.shared = false ∧ a.vs = b.vs ∧ a.cs = b.cs

private theorem plainCopies {ls : List Arm} (h : ∀ a ∈ ls, a.shared = false) : Copies ls :=
  fun a m => ⟨a,m,h a m,rfl,rfl⟩

private theorem mappedCopies {α : Type} {xs : List α} {ls : List Arm} {f : α → Option Arm}
    (run : xs.mapM f = some ls) (plain : ∀ x a, f x = some a → a.shared = false) :
    Copies ls := by
  apply plainCopies
  induction xs generalizing ls with
  | nil => cases run; exact fun _ no => nomatch no
  | cons x xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨a,h,run⟩ := option_bind_some run
    obtain ⟨_,r,run⟩ := option_bind_some run
    cases run
    intro b m
    rcases List.mem_cons.mp m with eq|m
    · subst b; exact plain _ _ h
    exact ih r _ m

private theorem armPlain {vs ts cs us q a} (h : armOf vs ts cs us q = some a) :
    a.shared = false := by
  obtain ⟨_,_,h⟩ := option_bind_some h; cases h; rfl

private theorem twoPlain {a b : Arm} (ha : a.shared = false) (hb : b.shared = false) :
    Copies [a,b] := by
  apply plainCopies
  intro u m
  rcases List.mem_cons.mp m with eq|m
  · subst u; exact ha
  rcases List.mem_cons.mp m with eq|m
  · subst u; exact hb
  cases m

private theorem narrowCopies {n op y ls} (h : narrow p x n op = some (y,ls)) :
    Copies ls := by
  cases op <;> unfold narrow at h
  case brOpenPack =>
    unfold openArms at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨⟨_,_,_⟩,_,h⟩ := option_bind_some h
    obtain ⟨_,m,h⟩ := option_bind_some h
    cases h
    apply mappedCopies m
    rintro ⟨_,_⟩ _ ha
    dsimp only at ha
    split at ha
    case' h_1 => obtain ⟨_,_,ha⟩ := option_bind_some ha
    all_goals
      obtain ⟨⟨_,_,_⟩,_,ha⟩ := option_bind_some ha
      obtain ⟨_,_,ha⟩ := option_bind_some ha
      exact armPlain ha
  case brMatch =>
    unfold matchArms at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    dsimp only at h
    split at h <;> try cases h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h
    · obtain ⟨_,_,h⟩ := option_bind_some h
      split at h <;> try cases h
      iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,m,h⟩ := option_bind_some h
      cases h
      apply mappedCopies m
      rintro ⟨_,_⟩ _ ha
      obtain ⟨_,_,ha⟩ := option_bind_some ha
      exact armPlain ha
    · obtain ⟨_,_,h⟩ := option_bind_some h
      obtain ⟨_,m,h⟩ := option_bind_some h
      cases h
      apply mappedCopies m
      rintro ⟨_,_⟩ _ ha
      iterate 2 obtain ⟨_,_,ha⟩ := option_bind_some ha
      cases ha; rfl
    · cases h
  case brHasFeat => cases h; exact twoPlain rfl rfl
  case brSwitch =>
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h <;> try cases h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    exact plainCopies fun _ m => by rw [(List.mem_replicate.mp m).2]
  case brSpawn =>
    obtain ⟨_,spawned,h⟩ := option_bind_some h
    cases h
    iterate 5 obtain ⟨_,_,spawned⟩ := option_bind_some spawned
    cases spawned
    exact twoPlain rfl rfl
  case brLtIdx =>
    obtain ⟨_,_,h⟩ := option_bind_some h
    split at h <;> try cases h
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    intro a m
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨_,.head _,rfl,rfl,rfl⟩
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
    rcases List.mem_cons.mp m with eq|m
    · subst a; exact ⟨_,.head _,rfl,rfl,rfl⟩
    cases m
  all_goals
    repeat' first
      | (obtain ⟨_,_,h⟩ := option_bind_some h)
      | (split at h)
      | (cases h <;> exact twoPlain rfl rfl)

private theorem activateSim (ok : Fits t x) (a : Arm) (ports : Armed t a) :
    Sim (Out (Fits t)) (activate x a) (activate (changeCalls x cs) a) := by
  have preserve : ∀ {y : Ctx} {i ns}, Fits t y →
      Sim (Out (Fits t)) (do return (← y.take i).2)
        (do return (← (changeCalls y ns).take i).2) := by
    intro y i ns fits
    intro z hz
    obtain ⟨⟨c,u⟩,get,eq⟩ := option_bind_some hz
    cases eq
    obtain ⟨⟨_,b⟩,run,_,_,n,same⟩ := take fits.old (cs := ns) _ get
    rw [run]
    exact ⟨b,rfl,⟨by rw [Ctx.take_preserves_vs get]; exact fits.vs,
      by rw [Ctx.take_size get]; exact fits.cs,
      fits.past.take get (fits.cs.symm ▸ (Ctx.cap_bounds (Ctx.take_inv get).1).2)⟩,n,same⟩
  have sizes {y} (h : activate x a = some y) : Fits t y := by
    obtain ⟨ns,_,h⟩ := option_bind_some h
    obtain ⟨z,moves,h⟩ := option_bind_some h
    have old : Fits t z := by
      obtain ⟨_,_,u,_⟩ := batch (P := Fits t) (cs := [])
        (f := fun z i => do return (← z.take i).2) (xs := a.move)
        (x := {x with names := ns, stackPos := a.stackPos ++ x.stackPos, undo := []})
        ⟨ok.vs,ok.cs,ok.past.vs,ok.past.cs,fun _ _ m => nomatch m⟩ preserve _ moves
      exact u
    cases h
    apply fillPorts _ t.cs _ _ ports.2
    · apply fillPorts _ t.vs _ _ ports.1 old
      intro y i v h get
      exact ⟨h.vs.trans Array.size_setIfInBounds.symm,h.cs,h.past.vs.install get,h.past.cs,
        h.past.saved.skip (fun _ _ he => nomatch he)⟩
    · intro y i v h get
      exact ⟨h.vs,h.cs.trans Array.size_setIfInBounds.symm,h.past.vs,h.past.cs.install get,
        h.past.saved.skip (fun _ _ he => nomatch he)⟩
  intro y h
  refine ⟨changeCalls y cs,?_,sizes h,cs,rfl⟩
  unfold activate at h ⊢
  obtain ⟨ns,he,h⟩ := option_bind_some h
  obtain ⟨z,run,h⟩ := option_bind_some h
  cases h
  have moves (l : List Nat) (u : Ctx) (h : l.foldlM (fun u i => do return (← u.take i).2)
      u = some z) :
      l.foldlM (fun u i => do return (← u.take i).2) (changeCalls u cs) =
        some (changeCalls z cs) := by
    induction l generalizing u with
    | nil => cases h; rfl
    | cons i l ih =>
      rw [List.foldlM_cons] at h ⊢
      obtain ⟨w,step,h⟩ := option_bind_some h
      obtain ⟨_,hk,step⟩ := option_bind_some step
      obtain ⟨_,hc,hk⟩ := option_bind_some hk
      cases hk; cases step
      unfold Ctx.take
      have eq : (changeCalls u cs).cap i = u.cap i := rfl
      rw [eq,hc]
      exact ih _ h
  have eq : (changeCalls x cs).names = x.names := rfl
  rw [eq,he]
  have hm := moves a.move {x with names := ns, stackPos := a.stackPos ++ x.stackPos,undo := []} run
  apply via (rfl : some ns = some ns)
  apply via hm
  dsimp only
  rw [foldSame a.vs _ (by rintro ⟨_,_⟩ _ _; rfl),foldSame a.cs _ (by rintro ⟨_,_⟩ _ _; rfl)]
  rfl

private def undo (x : Ctx) : Ctx.Arrays :=
  x.undo.foldl (fun (vs,cs) edit => match edit with
    | .val i => (vs.setIfInBounds i none,cs)
    | .cap i v => (vs,cs.setIfInBounds i v)) (x.vs,x.cs)

private structure EndEq (x y : Ctx) : Prop where
  vs : x.vs.size = y.vs.size
  cs : x.cs.size = y.cs.size
  packs : x.nextPack = y.nextPack
  undoEq : undo x = undo y

private theorem EndEq.trans {a b c} (h : EndEq a b) (g : EndEq b c) : EndEq a c :=
  ⟨h.vs.trans g.vs,h.cs.trans g.cs,h.packs.trans g.packs,h.undoEq.trans g.undoEq⟩

private theorem EndEq.unwind {a b} (h : EndEq a b) (s prev) :
    b.unwind s prev = changeCalls (a.unwind s prev) b.calls := by
  change (⟨s,(undo b).1,(undo b).2,b.nextPack,prev,b.calls⟩ : Ctx) =
    ⟨s,(undo a).1,(undo a).2,a.nextPack,prev,b.calls⟩
  rw [h.undoEq,h.packs]

private theorem undo_sizes (x : Ctx) (s prev) :
    (x.unwind s prev).vs.size = x.vs.size ∧ (x.unwind s prev).cs.size = x.cs.size := by
  have aux (es : List Edit) (a : Ctx.Arrays) :
      (es.foldl Ctx.restore a).1.size = a.1.size ∧
      (es.foldl Ctx.restore a).2.size = a.2.size := by
    induction es generalizing a with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      cases e <;> dsimp only [Ctx.restore] <;> rw [Array.size_setIfInBounds] <;> exact ⟨rfl,rfl⟩
  exact aux x.undo x.arrays

private theorem takeEnd {y i c} (get : x.take i = some (c,y)) : EndEq y x := by
  obtain ⟨cap,arr,v,_,_,u,_⟩ := Ctx.take_inv get
  have lt := (Ctx.cap_bounds cap).2
  rw [Ctx.cap,ite_eq_right (Nat.not_lt_of_ge (Ctx.cap_bounds cap).1),Array.getD,
    dite_eq_left lt] at cap
  change x.cs[i] = some c at cap
  have restore : (x.cs.setIfInBounds i none).setIfInBounds i (some c) = x.cs := by
    apply Array.ext (by rw [Array.size_setIfInBounds,Array.size_setIfInBounds])
    intro j l r
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem l,← Array.getElem?_eq_getElem r,
      Array.getElem?_setIfInBounds,Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
    by_cases e : i = j
    · subst j; rw [ite_eq_left rfl,ite_eq_left lt,Array.getElem?_eq_getElem lt,cap]
    rw [ite_eq_right e,ite_eq_right e]
  refine ⟨congrArg Array.size v,Ctx.take_size get,?_,?_⟩
  · obtain ⟨_,_,a⟩ := option_bind_some get; cases a; rfl
  · unfold undo
    rw [u,v,arr,List.foldl_cons]
    dsimp only
    rw [restore]

private theorem consumeEnd {y ids ts} (run : x.consume ids ts = some y) : EndEq y x := by
  obtain ⟨_,_,r⟩ := option_bind_some run
  clear run
  generalize ids.zip ts = args at r
  induction args generalizing x with
  | nil => cases r; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a args ih =>
    obtain ⟨k,c⟩ := a
    rw [List.foldlM_cons] at r
    obtain ⟨z,h,r⟩ := option_bind_some r
    exact (ih r).trans (takeEnd (Ctx.useC_iff.mp h))

private theorem transferEnd {y port vs ids w} (run : transfer x port vs ids w = some y) :
    EndEq y x := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact consumeEnd run

private theorem completeEnd {y port vs ids w} (run : complete x port vs ids w = some y) :
    EndEq y x := by
  obtain ⟨_,h,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact transferEnd h

private theorem completeSim (ok : Old t x) {port vs ids w} :
    Sim (Out (Old t)) (complete x port vs ids w)
      (complete (changeCalls x cs) port vs ids w) := by
  unfold complete
  apply after (P := Old t)
  · unfold transfer; readArg; readArg; exact consume ok
  · intro _ _ a; readArg; exact ret a

private theorem tailEnd {f y target vs ids σ w} (run : tail p f x target vs ids σ w = some y) :
    EndEq y x := by
  unfold tail at run
  dsimp only at run
  split at run
  · cases run
  obtain ⟨⟨sig,fs⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨z,ins,run⟩ := option_bind_some run
  obtain ⟨_,_,ins⟩ := option_bind_some ins
  obtain ⟨_,_,ins⟩ := option_bind_some ins
  have result := consumeEnd ins
  iterate 8 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact ⟨result.vs,result.cs,result.packs,result.undoEq⟩


private theorem Known.lookup {α} {a : Array α} {b} (k : Known a b)
    (len : a.size = b.size) {i v} (h : b.getD i none = some v) : a[i]? = some v := by
  unfold Array.getD at h
  split at h
  · rename_i bound
    exact k _ _ (by rw [len]; exact bound)
      (by rw [Array.getElem?_eq_getElem bound]; exact congrArg some h)
  · cases h

private theorem Fits.agrees {u} (ok : Fits t x) (le : Keeps t u) : u.Agrees x := by
  constructor
  · intro j v h
    exact le.vs.preserve (ok.past.vs.lookup ok.vs h)
  · intro j c h
    rw [Ctx.cap,ite_eq_right (Nat.not_lt_of_ge (Ctx.cap_bounds h).1)] at h
    exact le.cs.preserve (ok.past.cs.lookup ok.cs h)

private def Success (P : FuncTypes → Prop) (t : FuncTypes) (y : Ctx)
    (result : Option (FuncTypes × Ctx)) :=
  ∃ u z, result = some (u,z) ∧ Fits u z ∧ EndEq y z ∧ Keeps t u ∧
    ∀ ft, Keeps u ft → P ft

private theorem Success.map {P Q a b y r} (h : Success P b y r) (ab : Keeps a b)
    (step : ∀ ft, Keeps b ft → P ft → Q ft) : Success Q a y r := by
  obtain ⟨u,z,run,fits,e,k,trace⟩ := h
  exact ⟨u,z,run,fits,e,ab.trans k,fun ft le => step ft (k.trans le) (trace ft le)⟩

private theorem Success.via {α : Type} {a : Option α} {v : α}
    {f : α → Option (FuncTypes × Ctx)} {y P}
    (h : a = some v) (next : Success P t y (f v)) : Success P t y (a >>= f) := by
  rw [h]; exact next

private theorem terminal {y f e} (d : Pending t x) (h : EndEq y x)
    (last : match e with
      | Expr.jmp .. | .contLoop .. | .tailCall .. | .ret .. | .exit .. | .trap .. => True
      | _ => False) :
    Success (fun ft => CheckedExpr p f ft x e) (record t x) y (some (record t x,changeCalls x cs)) :=
  ⟨_,_,rfl,⟨d.fits.vs,d.fits.cs,d.fits.past⟩,
    ⟨h.vs,h.cs,h.packs,h.undoEq⟩,.refl _,fun _ le => .terminal (d.fits.agrees le) last⟩

private theorem Known.clear {α} {a : Array α} {b} (k : Known a b) (i) :
    Known a (b.setIfInBounds i none) := by
  intro j u lt h
  rw [Array.getElem?_setIfInBounds] at h
  by_cases eq : i = j
  · rw [ite_eq_left eq] at h; split at h <;> cases h
  rw [ite_eq_right eq] at h; exact k _ _ lt h

private theorem Fits.undo {s prev} (h : Fits t x) (old : Saved t prev) :
    Fits t (x.unwind s prev) := by
  have aux (es : List Edit) (a : Ctx.Arrays) (k : PastArrays t a es) :
      Known t.vs (es.foldl Ctx.restore a).1 ∧ Known t.cs (es.foldl Ctx.restore a).2 := by
    induction es generalizing a with
    | nil => exact ⟨k.vs,k.cs⟩
    | cons e es ih =>
      rw [List.foldl_cons]
      apply ih
      have tail : Saved t es := fun i c m => k.saved i c (.tail _ m)
      cases e with
      | val i => exact ⟨k.vs.clear i,k.cs,tail⟩
      | cap i val =>
        cases val with
        | none => exact ⟨k.vs,k.cs.clear i,tail⟩
        | some c => exact ⟨k.vs,k.cs.install (k.saved i c (.head _)),tail⟩
  obtain ⟨v,c⟩ := aux _ _ h.past
  exact ⟨h.vs.trans (undo_sizes x s prev).1.symm,h.cs.trans (undo_sizes x s prev).2.symm,v,c,old⟩

private theorem EndEq.restore {u b s prev} (h : EndEq x b) (fit : Fits u b)
    (old : Saved u prev) : Fits u (x.unwind s prev) := by
  have bound : Fits u (b.unwind s prev) := fit.undo old
  rw [h.unwind] at bound
  exact ⟨bound.vs,bound.cs,bound.past⟩

private def ExprOk (p : Env) (f : Func) (e : Expr) :=
  ∀ {t x y} (cs : List Nat), Pending t x → verifyExpr p f x e = some y →
    Success (fun ft => CheckedExpr p f ft x e) (record t x) y (replay p t (changeCalls x cs) e)

private def ArmsOk (p : Env) (f : Func) (es : List Expr) :=
  ∀ {t x y} (cs : List Nat) (specs : List Arm), Fits t x → (∀ a ∈ specs, Armed t a) → verifyArms p f x es specs = some y →
    Success (fun ft => CheckedArms p f ft x es specs) t y (replayArms p t (changeCalls x cs) es specs)

private theorem nextOk {P : FuncTypes → Prop} {f e y} {op op' : Option Ctx} (ih : ExprOk p f e)
    (sim : Sim (Out (Pending t)) op op') (h : (op >>= fun z => verifyExpr p f z e) = some y)
    (fn : ∀ ft z, Keeps t ft → op = some z → CheckedExpr p f ft z e → P ft) :
    Success P t y (op' >>= fun z => replay p t z e) := by
  obtain ⟨z,hz,r⟩ := option_bind_some h
  obtain ⟨_,hz',d,ns,rfl⟩ := sim _ hz
  exact Success.via hz' ((ih ns d r).map d.keeps fun ft le tr => fn ft z (d.keeps.trans le) hz tr)

private theorem replayOk (p : Env) (f : Func) (e : Expr) : ExprOk p f e := by
  apply Expr.rec (motive_1 := ExprOk p f) (motive_2 := ArmsOk p f)
  · intro op e ih t x y cs d h
    rw [verifyExpr] at h
    exact nextOk ih (stepSim (p := p) (cs := cs) d.fits op) h fun _ _ le he tr =>
      .step (d.fits.agrees le) he tr
  · intro k vs ids ds es σ q e ih t x y cs d h
    rw [verifyExpr] at h
    exact nextOk ih (callerSim (cs := cs) d.fits.old) h fun _ _ le he tr =>
      .call (d.fits.agrees le) he tr
  · intro r c vs ids q e ih t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨⟨cap,z⟩,get,h⟩ := option_bind_some h
    cases cap <;> try cases h
    obtain ⟨⟨cap',u⟩,get',eq,old,ns,same⟩ := take (cs := cs) d.fits.old _ get
    dsimp only at eq same old
    subst cap' u
    obtain ⟨_,g,h⟩ := option_bind_some h
    obtain ⟨sig,childEq,h⟩ := option_bind_some h
    apply Success.via get'
    apply Success.via g
    apply Success.via childEq
    exact nextOk ih (outputsSim (cs := ns) old) h fun _ _ le he tr =>
      .threadJoin (d.fits.agrees le) get (ConcInit.guard_ok g) childEq he tr

  · intro j vs ids q body cont ih next t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨a,bind,h⟩ := option_bind_some h
    obtain ⟨b,bodyOk,contOk⟩ := option_bind_some h
    have initial : Pending (record t x)
        {x with floor := x.cs.size, top := none, live := 0, undo := []} :=
      ⟨d.fits.pending.vs,d.fits.pending.cs,d.fits.past.vs,d.fits.past.cs,fun _ _ h => nomatch h⟩
    obtain ⟨_,bind',pending,ns,rfl⟩ := bindPortsSim (cs := cs) initial _ bind
    obtain ⟨u,z,run,fits,en,keep,checked⟩ := ih ns pending bodyOk
    apply Success.via bind'
    apply Success.via run
    have saved := d.fits.past.saved.extend (pending.keeps.trans keep)
    have rest := next (t := u) z.calls (en.restore fits saved).pending contOk
    have back := en.restore (s := {x.toScope with joins := x.joins.put j (ports vs ids q
      (if x.names.stackCells.isEmpty then [] else q.cells)
      (if x.stackPos.isEmpty then [] else q.pos))}) fits saved
    rw [← en.unwind] at rest
    apply rest.map (pending.keeps.trans (keep.trans back.pending.keeps))
    intro ft le tr
    have grow := back.pending.keeps.trans le
    exact .jp (d.fits.agrees (pending.keeps.trans (keep.trans grow))) rfl rfl bind (checked ft grow) bodyOk tr
  · intro vs ids w ds es q body ih t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨a,hc,h⟩ := option_bind_some h
    obtain ⟨_,hc',old,ns,rfl⟩ := completeSim (cs := cs) d.fits.old _ hc
    apply Success.via hc'
    refine nextOk ih ?_ h (fun _ _ le he tr => .loop (d.fits.agrees le) rfl rfl rfl hc he tr)
    apply bindPortsSim
    exact ⟨old.1,old.pending.cs,old.past⟩
  · intro cond arms ih t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨⟨a,specs⟩,hn,h⟩ := option_bind_some h
    obtain ⟨⟨b,ss⟩,hn',eq,pending,ns,same⟩ := narrowSim (cs := cs) d.fits.old _ _ hn
    dsimp only at eq same pending
    subst ss b
    obtain ⟨z,hr,rest⟩ := option_bind_some h
    obtain ⟨fits,hr'⟩ := reserveList (cs := ns) pending.fits hr
    apply Success.via hn'
    apply Success.via hr'
    have armsReady : ∀ r ∈ specs, Armed (specs.foldl recordArm (record (record t x) a)) r := by
      intro r mr
      obtain ⟨b,mb,plain,v,c⟩ := narrowCopies hn r mr
      have both := allocatedList pending.fits hr b mb plain
      unfold Armed; rw [v,c]; exact both
    apply (ih ns specs fits armsReady rest).map (pending.keeps.trans (armsKeep specs _))
    intro ft le tr
    have grow := (armsKeep specs _).trans le
    exact .branch (d.fits.agrees (pending.keeps.trans grow)) hn (pending.fits.agrees grow) hr tr
  · intro _ _ _ _ t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨_,_,run⟩ := option_bind_some h
    exact terminal (cs := cs) d (completeEnd run) True.intro
  · intro _ _ _ t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨_,_,run⟩ := option_bind_some h
    exact terminal (cs := cs) d (completeEnd run) True.intro
  · intro _ _ _ _ _ t x y cs d h
    rw [verifyExpr] at h
    exact terminal (cs := cs) d (tailEnd h) True.intro
  · intro _ _ _ t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨_,tr,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    exact terminal (cs := cs) d (transferEnd tr) True.intro
  · intro _ _ t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨_,_,run⟩ := option_bind_some h
    exact terminal (cs := cs) d (takeEnd (Ctx.useC_iff.mp run)) True.intro
  · intro _ t x y cs d h
    rw [verifyExpr] at h
    obtain ⟨_,_,run⟩ := option_bind_some h
    exact terminal (cs := cs) d (takeEnd (Ctx.useC_iff.mp run)) True.intro
  · intro t x y cs specs fits armed h
    cases specs with
    | nil => cases h; exact ⟨t,changeCalls x cs,rfl,⟨fits.vs,fits.cs,fits.past⟩,⟨rfl,rfl,rfl,rfl⟩,
        .refl _,fun _ le => .nil (fits.agrees le)⟩
    | cons => cases h
  · intro e es ih rest t x y cs specs fits armed h
    cases specs with
    | nil => cases h
    | cons a moreSpecs =>
      rw [verifyArms] at h
      obtain ⟨v,hv,h⟩ := option_bind_some h
      obtain ⟨w,body,more⟩ := option_bind_some h
      obtain ⟨_,hv',fit,ns,rfl⟩ := activateSim (cs := cs) fits a (armed a (.head _)) _ hv
      obtain ⟨u,z,run,final,en,keep,checked⟩ := ih ns fit.pending body
      apply Success.via hv'
      apply Success.via run
      have grow := fit.pending.keeps.trans keep
      have next := rest z.calls moreSpecs (en.restore final (fits.past.saved.extend grow))
        (fun r m => (armed r (.tail _ m)).extend grow) more
      rw [← en.unwind] at next
      exact next.map grow fun ft le tr =>
        .cons (fits.agrees (grow.trans le)) hv (checked ft le) body tr

private def EntryChecked (p : Env) (f : Func) (u : FuncTypes) :=
  ∃ x, EntryCtx p f x ∧ u.Agrees x ∧ CheckedExpr p f u x f.body ∧ ∃ y, verifyExpr p f x f.body = some y

private theorem buildOk {f graph} (h : checkFunc p f = some graph) :
    ∃ u, FuncTypes.build p f = some u ∧ EntryChecked p f u := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨s,scope,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨a,bind,h⟩ := option_bind_some h
  obtain ⟨b,top,h⟩ := option_bind_some h
  obtain ⟨y,body,h⟩ := option_bind_some h
  obtain ⟨_,size,_⟩ := option_bind_some h
  let init : Ctx := {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
  have start : Pending {} init := ⟨full #[],full #[],fun _ _ h => (nomatch h),fun _ _ h => (nomatch h),fun _ _ h => nomatch h⟩
  obtain ⟨_,_,pending,_⟩ := bindPortsSim (cs := []) start _ bind
  obtain ⟨_,_,ready,_⟩ := bindC (cs := []) pending _ top
  obtain ⟨u,z,run,fits,en,keep,checked⟩ := replayOk p f f.body b.calls ready body
  refine ⟨u,?_,b,⟨s,a,scope,bind,top⟩,ready.fits.agrees keep,checked u (.refl _),y,body⟩
  unfold FuncTypes.build
  apply via scope
  apply via bind
  apply via top
  apply via run
  dsimp only
  rw [fits.vs,fits.cs,← en.vs,← en.cs,← en.packs]
  exact via size rfl

private def collectList (p : Env) (xs : List Func) (t : ProgTypes) :=
  xs.foldlM (fun t f => do return t.put f.id (← FuncTypes.build p f)) t

theorem collectAll {fs g} (run : fs.mapM (checkFunc p) = some g) (start : ProgTypes)
    (unique : ∀ a ∈ fs, ∀ b ∈ fs, a.id = b.id → a = b) :
    ∃ out, collectList p fs start = some out ∧
      (∀ a ∈ fs, ∃ u, out.get a.id = some u ∧ EntryChecked p a u) ∧
      ∀ k, (∀ a ∈ fs, k ≠ a.id) → out.get k = start.get k := by
  induction fs generalizing start g with
  | nil => exact ⟨start,rfl,fun _ no => (nomatch no),fun _ _ => rfl⟩
  | cons a fs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,first,run⟩ := option_bind_some run
    obtain ⟨_,rest,_⟩ := option_bind_some run
    obtain ⟨u,build,checked⟩ := buildOk first
    obtain ⟨out,h,entries,preserved⟩ := ih rest (start.put a.id u)
      (fun f mf g mg => unique f (.tail _ mf) g (.tail _ mg))
    refine ⟨out,?_,?_,?_⟩
    · unfold collectList
      rw [List.foldlM_cons]
      apply via (x := start.put a.id u)
      · exact via build rfl
      exact h
    · intro b mem
      rcases List.mem_cons.mp mem with eq|m
      · subst b
        by_cases hit : a ∈ fs
        · exact entries _ hit
        have no : ∀ b ∈ fs, a.id ≠ b.id := fun b m eq =>
          hit ((unique a (.head _) b (.tail _ m) eq).symm ▸ m)
        exact ⟨u,(preserved a.id no).trans (Table.get_put_same ..),checked⟩
      exact entries _ m
    · intro k no
      exact (preserved k (fun b m => no b (.tail _ m))).trans
        (Table.get_put_ne _ _ (no a (.head _)))

private theorem program {prog : Prog} (h : verifyProg prog = .ok ()) :
    ∃ types env, collectProgTypes prog = some types ∧ index prog = some env ∧
      ∀ f ∈ prog.funcs, ∃ u, types.get f.id = some u ∧ EntryChecked env f u := by
  obtain ⟨env,_,idx,_,_,_,run⟩ := checked_program h
  have lookup (f : Func) (m : f ∈ prog.funcs) : env.functions.get f.id = some f :=
    (Table.make_get_mem (index_sound idx).funcs _ _).mpr
      (ConcStateWf.map_member (fun x => (x.id,x)) m)
  have unique : ∀ a ∈ prog.funcs, ∀ b ∈ prog.funcs, a.id = b.id → a = b := by
    intro a ma b mb eq
    have ha := lookup a ma
    rw [eq,lookup b mb] at ha
    exact (Option.some.inj ha).symm
  obtain ⟨types,ok,entries,_⟩ := collectAll run .nil unique
  exact ⟨types,env,via idx ok,idx,entries⟩

end TypeReplay

theorem verifyProg_collectProgTypes {p : Prog} (ok : verifyProg p = .ok ()) :
    ∃ types, collectProgTypes p = some types := by
  obtain ⟨types,_,col,_⟩ := TypeReplay.program ok
  exact ⟨types,col⟩

theorem verifyProg_entry_agrees {p : Prog} {types env f} (ok : verifyProg p = .ok ())
    (col : collectProgTypes p = some types) (idx : index p = some env) (mem : f ∈ p.funcs) :
    ∃ ft x, types.get f.id = some ft ∧ EntryCtx env f x ∧ ft.Agrees x ∧
      TypeReplay.CheckedExpr env f ft x f.body ∧ ∃ y, verifyExpr env f x f.body = some y := by
  obtain ⟨_,_,col',idx',all⟩ := TypeReplay.program ok
  rw [col] at col'; cases col'
  rw [idx] at idx'; cases idx'
  obtain ⟨ft,get,x,ctx,agree,body⟩ := all f mem
  exact ⟨ft,x,get,ctx,agree,body⟩

theorem initConcState_wf {p : Prog} {types : ProgTypes} {s : ConcState} {args code start caps}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (init : initConcState p args code start caps = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs)
    {f log i w0 w} (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w) :
    ConcStateWf p types s := by
  obtain ⟨env,_,idx,_⟩ := checked_program ok
  have mem : f ∈ p.funcs := List.mem_of_find?_eq_some main
  obtain ⟨ft,x,get,ctx,_,trace,body⟩ := verifyProg_entry_agrees ok col idx mem
  exact initConcState_of_context ok col init addr main entry idx ctx get trace body

/- Transfer the initial interpretation across changes to verified function bodies.
Keep the candidate relation R fixed until closing the OwnedEntry witness. -/
section
variable {p q : Prog} {h : ViewHeap} {pools : PoolTable} {atoms : AtomicTable}
  {log : PackLog} {R : View → PackEntry → Prop} {tid frame : Nat} {v : View} {i : Inst}

private theorem ConcValSat.mapProg {raw t x} (sat : ConcValSat p raw pools log i t x)
    (eq : ProgEquivSchema p q) : ConcValSat q raw pools log i t x := by
  cases t with
  | packTag => cases x <;> first | exact sat | rw [ConcValSat,eq.width]; exact sat
  | packSlot => exact sat
  | _ => exact ValSat.mapProg sat eq

private theorem ConcEntrySat.mapProg {raw e pd a} (sat : ConcEntrySat p raw pools log e pd a)
    (eq : ProgEquivSchema p q) : ConcEntrySat q raw pools log e pd a := by
  obtain ⟨past,le,pl,zw⟩ := sat.payload
  refine ⟨sat.toEntryShape.mapProg eq,past,le,?_,fun t m => (zw t m).mapProg eq⟩
  generalize a.valTypes.map (ValTy.mapPool e.ref) = ts at pl ⊢
  generalize e.slotVals = xs at pl ⊢
  induction pl with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (hd.mapProg eq) ih

theorem CapVis.mapProg {c w} (vis : CapVis p h pools atoms log R tid frame v i c w)
    (eq : ProgEquivSchema p q) : CapVis q h pools atoms log R tid frame v i c w :=
  CapVis.rec
    (motive_1 := fun ex l off u w _ => ElemVisible q h pools atoms log R tid frame v ex l off u w)
    (motive_2 := fun ex l off ps fs w _ => FieldsVisible q h pools atoms log R tid frame v ex l off ps fs w)
    (motive_3 := fun ex r u w _ => ElemRangeVisible q h pools atoms log R tid frame v ex r u w)
    (motive_4 := fun pe r u es w _ => RoOwnedRange q h pools atoms log R tid frame v pe r u es w)
    (motive_5 := fun i c w _ => CapVis q h pools atoms log R tid frame v i c w)
    (motive_6 := fun i cs w _ => CapListVis q h pools atoms log R tid frame v i cs w)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data (by rw [eq.schema]; exact d) ar (by rw [eq.width]; exact disc) arm fs)
    (fun get sat dom same disc count sb rb _ hr caps =>
      .pack get (sat.mapProg eq) dom same disc count (by rw [eq.width]; exact sb) (by rw [eq.width]; exact rb) caps hr)
    .nil (fun res _ _ join e fs => .cons res e fs join)
    .nil (fun sz pos _ _ join e rs => .cons (by rw [eq.schema,eq.width]; exact sz) pos e rs join)
    .nil (fun sz pos mem er iv _ _ join e rs =>
      .cons (by rw [eq.schema,eq.width]; exact sz) pos mem er iv e rs join)
    (fun d ok cl nr => .flat (by rw [eq.width]; exact d) (ok.mapProg eq) (by rw [eq.width]; exact cl) nr)
    (fun sp copy rw _ ers => .copy (sp.mapProg eq) (by rw [eq.schema,eq.packs]; exact copy) rw ers)
    (fun sp lin _ join ers => .own (sp.mapProg eq) (by rw [eq.schema,eq.packs]; exact lin) ers join)
    (fun d pid get mode sp copy _ rv disj ers =>
      .reclaimCopy d pid get mode (sp.mapProg eq) (by rw [eq.schema,eq.packs]; exact copy) ers rv disj)
    (fun d pid get mode sp lin _ rv wv rr =>
      .reclaimOwn d pid get mode (sp.mapProg eq) (by rw [eq.schema,eq.packs]; exact lin) rr rv wv)
    (fun ref sat lin _ hr caps => .packCap ref (sat.mapProg eq) lin caps hr)
    .nil (fun _ _ join hd tl => .cons hd tl join) vis

theorem CapListVis.mapProg {cs w} (vis : CapListVis p h pools atoms log R tid frame v i cs w)
    (eq : ProgEquivSchema p q) : CapListVis q h pools atoms log R tid frame v i cs w := by
  induction cs generalizing w with
  | nil => cases vis; exact .nil
  | cons c cs ih =>
    cases vis with
    | cons hd tl join => exact .cons (hd.mapProg eq) (ih tl) join

private theorem ElemRangeVisible.mapProg {ex r u w}
    (vis : ElemRangeVisible p h pools atoms log R tid frame v ex r u w)
    (eq : ProgEquivSchema p q) : ElemRangeVisible q h pools atoms log R tid frame v ex r u w :=
  ElemRangeVisible.rec
    (motive_1 := fun ex l off u w _ => ElemVisible q h pools atoms log R tid frame v ex l off u w)
    (motive_2 := fun ex l off ps fs w _ => FieldsVisible q h pools atoms log R tid frame v ex l off ps fs w)
    (motive_3 := fun ex r u w _ => ElemRangeVisible q h pools atoms log R tid frame v ex r u w)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (fun b => .bits b)
    (fun d ar disc arm _ fs => .data (by rw [eq.schema]; exact d) ar (by rw [eq.width]; exact disc) arm fs)
    (fun get sat dom same disc count sb rb caps hr _ =>
      .pack get (sat.mapProg eq) dom same disc count (by rw [eq.width]; exact sb) (by rw [eq.width]; exact rb) (caps.mapProg eq) hr)
    .nil (fun res _ _ join e fs => .cons res e fs join)
    .nil (fun sz pos _ _ join e rs => .cons (by rw [eq.schema,eq.width]; exact sz) pos e rs join)
    trivial (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) trivial (fun _ _ _ _ _ => trivial) vis

private theorem RwDerived.mapProg {raw base t r u}
    (der : RwDerived p raw base t r u) (eq : ProgEquivSchema p q) :
    RwDerived q raw base t r u := by
  induction der with
  | refl => exact .refl
  | subrange sz pos loc lo le hi start len =>
    exact .subrange (by rw [eq.schema,eq.width]; exact sz) pos loc lo le hi start len
  | field d ar size disc arm mem res sz pos fits range =>
    exact .field (by rw [eq.schema]; exact d) ar size (by rw [eq.width]; exact disc) arm mem res
      (by rw [eq.schema,eq.width]; exact sz) pos fits range
  | pod a b loc lo le hi al aligned sz pos len =>
    exact .pod (by rw [eq.schema]; exact a) (by rw [eq.schema]; exact b) loc lo le hi
      (by rw [eq.schema,eq.width]; exact al) aligned (by rw [eq.schema,eq.width]; exact sz) pos len
  | trans _ _ left right => exact .trans left right

private theorem PoolPtrBackedWith.mapProg {pid r u}
    (back : PoolPtrBackedWith p h pools atoms log R pid r u v)
    (eq : ProgEquivSchema p q) : PoolPtrBackedWith q h pools atoms log R pid r u v := by
  refine ⟨back.block,?_,?_⟩
  · intro zero
    obtain ⟨copy,ers,rv⟩ := back.static zero
    exact ⟨by rw [eq.schema,eq.packs]; exact copy,ers.mapProg eq,rv⟩
  intro pe get alive
  have dyn := back.dynamic pe get alive
  cases mode : pe.mode <;> rw [mode] at dyn
  · obtain ⟨bytes,root,ers,rv⟩ := dyn
    refine ⟨bytes,?_,ers.mapProg eq,rv⟩
    intro nonempty
    obtain ⟨s,mem,der⟩ := root nonempty
    exact ⟨s,mem,der.mapProg eq⟩
  · obtain ⟨⟨inner,ers,copy,fr,wv⟩,loans,rv⟩ := dyn
    exact ⟨⟨inner,ers.mapProg eq,by rw [eq.schema,eq.packs]; exact copy,fr,wv⟩,loans,rv⟩

private theorem ClosureSpec.mapProg {pr sid idx xs t ps cl k reps pd code sig impl env args a b}
    (spec : ClosureSpec p pr sid idx xs t ps cl k reps pd code sig impl env args a b)
    (eq : ProgEquivSchema p q) :
    ClosureSpec q pr sid idx xs t ps cl k reps pd code sig impl env args a b :=
  ⟨by rw [eq.schema]; exact spec.layout,spec.disc,spec.pos,spec.headField,
   by rw [eq.packs]; exact spec.pack,spec.packCopy,spec.packArm,
   by rw [eq.sigs]; exact spec.sigGet,by rw [eq.sigs]; exact spec.implGet,
   spec.envGet,spec.argsMap,spec.expected⟩

private theorem PointerVisibleWith.mapProg {cur eff t x}
    (vis : PointerVisibleWith p h pools atoms log R i cur eff t x)
    (eq : ProgEquivSchema p q) : PointerVisibleWith q h pools atoms log R i cur eff t x := by
  cases t with
  | ptr ty owner lo hi =>
    cases owner with
    | cell => trivial
    | pool =>
      cases x with
      | ptr =>
        obtain ⟨pid,stop,u,id,start,finish,res,back⟩ := vis
        exact ⟨pid,stop,u,id,start,finish,res,fun live => (back live).mapProg eq⟩
      | _ => trivial
  | closure =>
    cases x with
    | ptr =>
      obtain ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,al,back⟩ := vis
      exact ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec.mapProg eq,res,al,
        fun live => (back live).mapProg eq⟩
    | _ => trivial
  | _ => trivial

private theorem FrozenPackWith.mapProg {pid e} (fr : FrozenPackWith p h pools atoms log R v pid e)
    (eq : ProgEquivSchema p q) : FrozenPackWith q h pools atoms log R v pid e := by
  obtain ⟨pd,a,sat,caps⟩ := fr.decl
  exact ⟨⟨pd,a,sat.mapProg eq,caps.mapProg eq⟩,fr.frozen,fr.visible,fr.owned⟩

theorem EntryStep.mapProg {e} (step : EntryStep p h pools atoms log R v e)
    (eq : ProgEquivSchema p q) : EntryStep q h pools atoms log R v e := by
  obtain ⟨pd,a,sat,slots⟩ := step
  refine ⟨pd,a,sat.mapProg eq,?_⟩
  intro j t x gt gx
  obtain ⟨ptr,pt,ps⟩ := slots j t x gt gx
  refine ⟨ptr.mapProg eq,?_,?_⟩
  · intro k us pv o tag
    obtain ⟨inner,n,hx,ref,idx,own,ro⟩ := pt k us pv o tag
    refine ⟨inner,n,hx,ref,idx,own,?_⟩
    intro r hr
    obtain ⟨id,hpid,fr⟩ := ro r hr
    exact ⟨id,hpid,fun live => (fr live).mapProg eq⟩
  · intro k us pv n d o slot
    obtain ⟨inner,ref,val,own,ro⟩ := ps k us pv n d o slot
    refine ⟨inner,ref,val,own,?_⟩
    intro r hr
    obtain ⟨id,hpid,fr⟩ := ro r hr
    exact ⟨id,hpid,fun live => (fr live).mapProg eq⟩

theorem OwnedEntry.mapProg {e} (own : OwnedEntry p h pools atoms log v e)
    (eq : ProgEquivSchema p q) : OwnedEntry q h pools atoms log v e := by
  obtain ⟨rel,post,hr⟩ := own
  exact ⟨rel,fun w en h => (post w en h).mapProg eq,hr⟩

theorem ValVisible.mapProg {cur eff t x} (vis : ValVisible p h pools atoms log i cur eff t x)
    (eq : ProgEquivSchema p q) : ValVisible q h pools atoms log i cur eff t x := by
  have move : ∀ a b e, View.le a b → OwnedEntry p h pools atoms log a e →
      OwnedEntry q h pools atoms log b e :=
    fun _ _ _ le own => (own.mapProg eq).mono le
  have frozen {a pid e} (fr : FrozenPack p h pools atoms log a pid e) :
      FrozenPack q h pools atoms log a pid e :=
    (FrozenPackWith.mapProg fr eq).map_R (View.refl _) move
  have pointer {ty y} (ptr : PointerVisible p h pools atoms log i cur eff ty y) :
      PointerVisible q h pools atoms log i cur eff ty y :=
    (PointerVisibleWith.mapProg ptr eq).map_R (View.refl _) (View.refl _) move
  cases t with
  | packTag k ps pv owner =>
    cases x with
    | word =>
      obtain ⟨e,ref,idx,extra⟩ := vis
      refine ⟨e,ref,idx,?_⟩
      cases owner with
      | own => exact OwnedEntry.mapProg extra eq
      | ro =>
        obtain ⟨pid,id,fr⟩ := extra
        exact ⟨pid,id,fun live => frozen (fr live)⟩
    | _ => exact False.elim vis
  | packSlot k ps pv j dep owner =>
    obtain ⟨e,ref,slot,extra⟩ := vis
    refine ⟨e,ref,slot,?_⟩
    cases owner with
    | own => exact OwnedEntry.mapProg extra eq
    | ro =>
      obtain ⟨pid,id,fr⟩ := extra
      exact ⟨pid,id,fun live => frozen (fr live)⟩
  | ptr => exact pointer vis
  | closure => exact pointer vis
  | _ => trivial

private theorem mapArgs {raw ts xs} (sat : ListMatches (ValSat p raw log i) ts xs)
    (eq : ProgEquivSchema p q) : ListMatches (ValSat q raw log i) ts xs := by
  induction ts generalizing xs with
  | nil => cases xs <;> exact sat
  | cons t ts ih =>
    cases xs with
    | nil => exact sat
    | cons x xs => exact ⟨sat.1.mapProg eq,ih sat.2⟩

end

/-- Capability register names may change. The signature preserves their types,
while the entry value registers determine the initial register file. -/
theorem InitEntryOk.mapProg {p q : Prog} {f g : Func} {args h log i w0 w}
    (width : q.wordWidth = p.wordWidth)
    (schema : q.schema = p.schema) (packs : q.packs = p.packs) (sigs : q.sigs = p.sigs)
    (funcs : ∀ id fn, p.lookupFunc? id = some fn →
      ∃ gn, q.lookupFunc? id = some gn ∧ gn.id = fn.id ∧ gn.cc = fn.cc ∧
        Verify.signature gn = Verify.signature fn)
    (statics : q.statics = p.statics)
    (fParams : g.paramVals = f.paramVals)
    (fSig : Verify.signature g = Verify.signature f)
    (entry : InitEntryOk p f args h log i w0 w) :
    InitEntryOk q g args h log i w0 w := by
  have eq : ProgEquivSchema p q := ⟨width,schema,packs,sigs,funcs⟩
  have quant : g.quant = f.quant := congrArg FuncSig.quant fSig
  have caps : g.paramCaps.map Prod.snd = f.paramCaps.map Prod.snd :=
    congrArg FuncSig.paramCaps fSig
  have source {k c} (mem : (k,c) ∈ g.paramCaps) : ∃ j, (j,c) ∈ f.paramCaps := by
    have m := mem_map_of_mem Prod.snd mem
    rw [caps] at m
    obtain ⟨⟨j,d⟩,hit,same⟩ := mem_map_elim m
    change d = c at same
    cases same
    exact ⟨j,hit⟩
  refine ⟨?_,entry.history.mapProg eq,?_,?_,?_,entry.join,entry.heap.mapProg statics eq.width,
    entry.visible,?_,?_,?_,entry.authority,entry.staticCap,entry.noDead,entry.noTicket,entry.noFeat⟩
  · rw [quant]; exact entry.realizes
  · rw [fParams]; exact mapArgs entry.argsSat eq
  · intro r t mem
    rw [fParams] at mem
    obtain ⟨x,get,sat,vis⟩ := entry.registers r t mem
    refine ⟨x,?_,sat.mapProg eq,vis.mapProg eq⟩
    unfold startRegs
    rw [fParams]
    exact get
  · rw [caps]
    exact (entry.resources.mapProg eq).map_R (View.refl _) (fun _ own => own.mapProg eq)
  · intro k c mem
    obtain ⟨j,m⟩ := source mem
    rw [eq.width]; exact entry.linked j c m
  · intro k c l u d n a prev next mem
    obtain ⟨j,m⟩ := source mem
    exact entry.noStack j c l u d n a prev next m
  · intro k v fn σ mem
    obtain ⟨j,m⟩ := source mem
    exact entry.noChild j v fn σ m

end LambekSpec
