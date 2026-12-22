import LambekSpec.PlacementIndep
import LambekSpec.GhostStep

/-!
# Byte provenance for the concurrent machine

The tagged capability list partitions a world with the PCM operation.
Its visibility projection retains each factor and each log entry, including
the hidden worlds of linear packages transferred to read-only pools. Payloads
instead use a greatest fixed point, so opening a linear package does not
invalidate the copyable slots left in registers. A log lookup supplies an
entry witness only when some live value or resource refers to that entry.

The read bridge replays the verifier's closure and slot information locally
to keep this module independent of the soundness proofs. The transport
lemmas share one induction over the six mutually defined tag judgments.
-/

namespace LambekSpec
open Verify Placement

namespace Prov

variable {ww : WordWidth}

def Book (m : ByteMap) (z : MsgMap) : TagBook :=
  ⟨fun l i d => m.find? (l,i) = some d, fun j ds => z[j]? = some ds⟩

theorem Book.realized (m z) : (Book m z).Realized m z :=
  ⟨fun _ _ _ h => h, fun _ _ h => h⟩

def poolsW (g : ConcGhost) : WorldPerm := g.pools.totalWorld.getD .empty

def ByteIn (h : RawHeap) (W : WorldPerm) (l i : Nat) : Prop :=
  (∃ b, h.getBlock l = some b ∧ b.isStatic = true) ∨ (W.lookup (.slot l i)).isReadable = true

def Factor (u w : WorldPerm) : Prop := ∃ rest, PCM.op u rest = some w

/-- Byte ownership follows the live pool and its dominance edges. -/
def PoolByteIn (h : RawHeap) (pools : PoolTable) (pid : Nat) (l k : Nat) : Prop :=
  (pid = 0 ∧ ∃ b, h.getBlock l = some b ∧ b.isStatic = true) ∨
  ∃ pe, pools.find? pid = some pe ∧ pe.alive = true ∧
    match pe.mode with
    | .rw => pe.rwBytes.lookup (.slot l k) = .share .one
    | .ro _ =>
      (∃ b, h.getBlock l = some b ∧ b.isStatic = true) ∨
      ∃ q owner, PoolDominates pools pid q ∧ pools.find? q = some owner ∧ owner.alive = true ∧
        ((owner.mode = .rw ∧ owner.rwBytes.lookup (.slot l k) = .share .one) ∨
         ∃ w ∈ owner.worlds, (w.lookup (.slot l k)).isReadable = true)

/-- A nonempty pointer into a live read-write pool derives from one deposit. -/
def PoolRwDerived (p : Prog) (h : RawHeap) (pools : PoolTable) (pid : Nat)
    (r : ByteRange) (u : ElemTy Nat) : Prop :=
  pid ≠ 0 → ∀ pe, pools.find? pid = some pe → pe.alive = true → pe.mode = .rw →
    r.lo < r.hi → ∃ sl ∈ pe.rwSlices, RwDerived p h sl.toByteRange sl.ty r u

def PoolInner (pools : PoolTable) (pid : Nat) (inner : WorldPerm) : Prop :=
  (pid = 0 ∧ inner = .empty) ∨
  ∃ pe, pools.find? pid = some pe ∧ pe.alive = true ∧
    match pe.mode with
    | .rw => inner = .empty
    | .ro _ => FrozenWorld pools pid inner

def DisjointW (w₁ w₂ : WorldPerm) : Prop := ∃ u, PCM.op w₁ w₂ = some u

def RetSatisfiesWith (p : Prog) (h : ViewHeap) (log : PackLog) (pools : PoolTable)
    (atoms : AtomicTable) (tid frame : Nat) (cur : View) (rs : RetSpec)
    (vs : List RawVal) (w : WorldPerm) (i : Inst)
    (H : Option (Nat → FuncId → Inst → Prop) := none) : Prop :=
  InstExt rs.inst rs.ex i ∧
    ListMatches (fun t x => ConcValSat p h.raw pools log i t x ∧
      ValVisible p h pools atoms log i cur cur t x) rs.vals vs ∧
    CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame cur i rs.resources w ∧
    (∀ c ∈ rs.resources, CapLinked p.wordWidth h pools atoms i cur c) ∧
    (∀ c ∈ rs.resources, RetSpec.HandleSpec p H i c)

theorem RetSatisfiesWith.toSatisfies {p h log pools atoms tid frame cur rs vs w i H}
    (sat : RetSatisfiesWith p h log pools atoms tid frame cur rs vs w i H) :
    RetSpec.Satisfies p h log pools atoms tid frame cur rs vs w H := ⟨i,sat⟩

/- Each resource specifies its own byte coverage. Ranges and fields partition the inner
world of their linear packages. Reclaim tickets leave that world in the pool. -/
mutual
  inductive TagCapWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
      (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) : Inst → C → WorldPerm → Prop where
    | tag {i k j c lo hi off n q r w} :
        denoteFlatCap p.wordWidth i tid frameId (.tagTok k j c lo hi off n (.read q)) = some w →
        FlatSat p s.heap.raw i (.tagTok k j c lo hi off n (.read q)) →
        CapLinked p.wordWidth s.heap g.pools g.atoms i v (.tagTok k j c lo hi off n (.read q)) →
        i.byteRange c lo hi = some r →
        (∀ z, r.lo + off ≤ z → z < r.lo + off + n → ByteIn s.heap.raw w r.loc z) →
        (0 < n → PlainAt (Book m []) s.heap.raw r.loc (r.lo+off) n) →
        TagCapWith p s g m R tid frameId v i (.tagTok k j c lo hi off n (.read q)) w
    | other {i cap w} :
        denoteFlatCap p.wordWidth i tid frameId cap = some w → FlatSat p s.heap.raw i cap →
        CapLinked p.wordWidth s.heap g.pools g.atoms i v cap →
        (match cap with
        | .mem _ _ _ _ (.read _) | .reclaim _ _ _ _ _ (.read _)
        | .tagTok _ _ _ _ _ _ _ (.read _) | .packCap .. => False
        | _ => True) → TagCapWith p s g m R tid frameId v i cap w
    | memCopy {i t c lo hi q r u w} :
        Span p s.heap.raw i t c lo hi r u → t.isCopy p.schema p.packs = true →
        r.readWorld i q = some w → TagRangeWith p s g m R tid frameId v false (ByteIn s.heap.raw w) r u .empty →
        TagCapWith p s g m R tid frameId v i (.mem t c lo hi (.read q)) w
    | memOwn {i t c lo hi r u inner w} :
        Span p s.heap.raw i t c lo hi r u → t.isCopy p.schema p.packs = false →
        TagRangeWith p s g m R tid frameId v true (ByteIn s.heap.raw (r.world (.share .one))) r u inner →
        PCM.op (r.world (.share .one)) inner = some w →
        TagCapWith p s g m R tid frameId v i (.mem t c lo hi (.read (.share .one))) w
    | reclaimCopy {i pr t c lo hi q r u pid pe sync w} :
        denoteFlatCap p.wordWidth i tid frameId (.reclaim pr t c lo hi (.read q)) = some w →
        i.poolId pr = some pid → g.pools.find? pid = some pe → pe.mode = .ro sync →
        Span p s.heap.raw i t c lo hi r u → t.isCopy p.schema p.packs = true →
        TagRangeWith p s g m R tid frameId v false
          (fun l k => (pe.roOuter.lookup (.slot l k)).isReadable = true) r u .empty →
        RangeVisible s.heap r v →
        (∀ e ∈ pe.roOwned, ∀ k, r.lo ≤ k → k < r.hi → e.range.loc = r.loc →
          k < e.range.lo ∨ e.range.hi ≤ k) →
        TagCapWith p s g m R tid frameId v i (.reclaim pr t c lo hi (.read q)) w
    | reclaimOwn {i pr t c lo hi r u pid pe sync elems inner w} :
        denoteFlatCap p.wordWidth i tid frameId (.reclaim pr t c lo hi (.read (.share .one))) = some w →
        i.poolId pr = some pid → g.pools.find? pid = some pe → pe.mode = .ro sync →
        Span p s.heap.raw i t c lo hi r u → t.isCopy p.schema p.packs = false →
        TagRoOwnedRange p s g m R tid frameId v
          (fun l k => (pe.roOuter.lookup (.slot l k)).isReadable = true) pe r u elems inner →
        RangeVisible s.heap r v → WorldVisible s.heap inner v →
        TagCapWith p s g m R tid frameId v i (.reclaim pr t c lo hi (.read (.share .one))) w
    | pack {i k ps pv e pd a} :
        LogRef g.log i k ps pv e → ConcEntrySat p s.heap.raw g.pools g.log e pd a →
        pd.isCopy = false → TagCapListWith p s g m R tid frameId v e.armInst (e.caps a) e.innerWorld →
        OwnedEntry p s.heap g.pools g.atoms g.log v e → R v e →
        TagCapWith p s g m R tid frameId v i (.packCap k ps pv) e.innerWorld

  inductive TagCapListWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
      (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) : Inst → List C → WorldPerm → Prop where
    | nil {i} : TagCapListWith p s g m R tid frameId v i [] .empty
    | cons {i c cs w₁ w₂ w} : TagCapWith p s g m R tid frameId v i c w₁ →
        TagCapListWith p s g m R tid frameId v i cs w₂ → PCM.op w₁ w₂ = some w →
        TagCapListWith p s g m R tid frameId v i (c :: cs) w

  inductive TagRangeWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
      (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Bool → (Loc → Nat → Prop) → ByteRange → ElemTy Nat → WorldPerm → Prop where
    | nil {exact cover l o u} : TagRangeWith p s g m R tid frameId v exact cover ⟨l,o,o⟩ u .empty
    | cons {exact cover l o hi u n x y inner} : u.byteSize? p.wordWidth p.schema = some n → 0 < n →
        TagElemWith p s g m R tid frameId v exact cover l o u x →
        TagRangeWith p s g m R tid frameId v exact cover ⟨l,o+n,hi⟩ u y →
        PCM.op x y = some inner → TagRangeWith p s g m R tid frameId v exact cover ⟨l,o,hi⟩ u inner

  inductive TagRoOwnedRange (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
      (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      (Loc → Nat → Prop) → PoolEntry → ByteRange → ElemTy Nat → List RoOwnedElem → WorldPerm → Prop where
    | nil {cover pe l o u} : TagRoOwnedRange p s g m R tid frameId v cover pe ⟨l,o,o⟩ u [] .empty
    | cons {cover pe l o hi u n e es y inner} : u.byteSize? p.wordWidth p.schema = some n → 0 < n →
        e ∈ pe.roOwned → e.range = ⟨l,o,o+n⟩ → e.initView.le v →
        TagElemWith p s g m R tid frameId v true cover l o u e.world →
        TagRoOwnedRange p s g m R tid frameId v cover pe ⟨l,o+n,hi⟩ u es y → PCM.op e.world y = some inner →
        TagRoOwnedRange p s g m R tid frameId v cover pe ⟨l,o,hi⟩ u (e::es) inner

  inductive TagFieldsWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
      (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Bool → (Loc → Nat → Prop) → Loc → Nat → List Nat → List FieldLayout → WorldPerm → Prop where
    | nil {exact cover l o ps} : TagFieldsWith p s g m R tid frameId v exact cover l o ps [] .empty
    | cons {exact cover l o ps f fs u x y inner} :
        resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        TagElemWith p s g m R tid frameId v exact cover l (o+f.off) u x →
        TagFieldsWith p s g m R tid frameId v exact cover l o ps fs y →
        PCM.op x y = some inner → TagFieldsWith p s g m R tid frameId v exact cover l o ps (f::fs) inner

  inductive TagElemWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
      (R : View → PackEntry → Prop) (tid frameId : Nat) (v : View) :
      Bool → (Loc → Nat → Prop) → Loc → Nat → ElemTy Nat → WorldPerm → Prop where
    | bits {exact cover l o b a} : (∀ k, o ≤ k → k < o + b.byteSize → cover l k) →
        PlainAt (Book m []) s.heap.raw l o b.byteSize →
        TagElemWith p s g m R tid frameId v exact cover l o (.bits b a) .empty
    | pack {exact cover l o ps rs j e pd a xs} :
        (∀ k, o ≤ k → k < o + rs.length * p.wordWidth.byteWidth → cover l k) →
        listGet g.log j = some e → ConcEntrySat p s.heap.raw g.pools g.log e pd a →
        DomPoolsAt g.pools v ps e.pools →
        (exact = true → pd.isCopy = false → ps = e.pools) →
        StoredDisc rs pd.disc → rs.length = pd.slotCount →
        s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some xs →
        s.heap.raw.readBytes l o (rs.length * p.wordWidth.byteWidth) = some xs →
        (Book m []).range l o (Provenance.slotData p.wordWidth rs e.slotVals) →
        Factor e.innerWorld g.globalWorld →
        OwnedEntry p s.heap g.pools g.atoms g.log v e →
        R v e → TagCapListWith p s g m R tid frameId v e.armInst (e.caps a) e.innerWorld →
        TagElemWith p s g m R tid frameId v exact cover l o (.pack e.pid ps rs) e.innerWorld
    | data {exact cover l o k ps cl j arm inner} : p.schema.lookup? k = some cl → ps.length = cl.poolArity →
        (∀ z, o ≤ z → z < o + cl.byteSize → cover l z) →
        ((ElemTy.data k ps).isPod p.schema = true → PlainAt (Book m []) s.heap.raw l o cl.byteSize) →
        s.heap.raw.discArm p.wordWidth l o cl.disc = some j → listGet cl.arms j = some arm →
        (let d := discRange p.wordWidth cl.disc j
         0 < d.2 → PlainAt (Book m []) s.heap.raw l (o+d.1) d.2) →
        TagFieldsWith p s g m R tid frameId v exact cover l o ps arm.fields inner →
        TagElemWith p s g m R tid frameId v exact cover l o (.data k ps) inner
end

/-- Static and read-only pools use the reader's view. Mutable pools also
include the writes recorded by the pool authority. -/
def poolView (pools : PoolTable) (pid : Nat) (v : View) : View :=
  if pid == 0 then v else
    match pools.find? pid with
    | some pe => match pe.mode with
      | .rw => pe.lastWriteView.join v
      | .ro _ => v
    | none => v

theorem poolView_zero (pools v) : poolView pools 0 v = v := rfl

theorem poolView.mono {pools pid} {v v' : View} (le : v.le v') :
    (poolView pools pid v).le (poolView pools pid v') := by
  unfold poolView
  split
  · exact le
  cases pools.find? pid with
  | none => exact le
  | some pe =>
    cases mode : pe.mode <;> dsimp only <;> rw [mode]
    · exact View.join_mono_right _ le
    exact le

theorem poolView.le {pools : PoolTable} {pid} {v v' : View} (le : v.le v')
    (writes : ∀ pe, pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le v') :
    (poolView pools pid v).le v' := by
  unfold poolView
  split
  · exact le
  cases get : pools.find? pid with
  | none => exact le
  | some pe =>
    dsimp only
    cases mode : pe.mode
    · exact View.join_le (writes pe get mode) le
    exact le

def FrozenPackProvWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (R : View → PackEntry → Prop) (v : View) (pid : Nat) (e : PackEntry) : Prop :=
  ∃ pd a, p.packs.lookup? e.pid = some pd ∧ listGet pd.arms e.armIdx = some a ∧
    FrozenWorld g.pools pid e.innerWorld ∧ WorldVisible s.heap e.innerWorld v ∧ R v e ∧
    TagCapListWith p s g m R 0 0 v e.armInst (e.caps a) e.innerWorld

def ValProvWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (R : View → PackEntry → Prop) (i : Inst) (cur eff : View) : V → RawVal → Prop
  | .ptr u (.pool pr dep) lo hi, .ptr l o =>
    let v := if dep then eff else cur
    ∀ pid loN hiN uRes, i.poolId pr = some pid → PoolLive g.pools pid →
      i.evalPos lo = some loN → i.evalPos hi = some hiN → resolveElem i.poolId u = some uRes →
      loN = o ∧ ∃ inner, PoolInner g.pools pid inner ∧ WorldVisible s.heap inner v ∧
        RangeVisible s.heap ⟨l,loN,hiN⟩ (poolView g.pools pid v) ∧
        PoolRwDerived p s.heap.raw g.pools pid ⟨l,loN,hiN⟩ uRes ∧
        TagRangeWith p s g m R 0 0 (poolView g.pools pid v) false (PoolByteIn s.heap.raw g.pools pid)
          ⟨l,loN,hiN⟩ uRes inner
  | .closure pr sid idx xs, .ptr l o =>
    ∀ pid, i.poolId pr = some pid → PoolLive g.pools pid →
      ∃ t ps cl k reps pd code sig impl env args a b u inner,
        ClosureSpec p pr sid idx xs t ps cl k reps pd code sig impl env args a b ∧
        resolveElem i.poolId (.data t ps) = some u ∧
        PoolInner g.pools pid inner ∧ WorldVisible s.heap inner cur ∧
        RangeVisible s.heap ⟨l,o,o+cl.byteSize⟩ (poolView g.pools pid cur) ∧
        PoolRwDerived p s.heap.raw g.pools pid ⟨l,o,o+cl.byteSize⟩ u ∧
        TagRangeWith p s g m R 0 0 (poolView g.pools pid cur) false (PoolByteIn s.heap.raw g.pools pid)
          ⟨l,o,o+cl.byteSize⟩ u inner
  | .packTag _ _ pv .own, .word _ =>
    ∀ idx e, i.evalNom .pack pv = some idx → listGet g.log idx = some e → R cur e
  | .packSlot _ _ pv _ dep .own, _ =>
    ∀ idx e, i.evalNom .pack pv = some idx → listGet g.log idx = some e → R (if dep then eff else cur) e
  | .packTag _ _ pv (.ro pr), .word _ =>
    ∀ pid idx e, i.poolId pr = some pid → PoolLive g.pools pid →
      i.evalNom .pack pv = some idx → listGet g.log idx = some e →
      FrozenPackProvWith p s g m R cur pid e
  | .packSlot _ _ pv _ dep (.ro pr), _ =>
    ∀ pid idx e, i.poolId pr = some pid → PoolLive g.pools pid →
      i.evalNom .pack pv = some idx → listGet g.log idx = some e →
      FrozenPackProvWith p s g m R (if dep then eff else cur) pid e
  | _, _ => True

inductive PayloadProvWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (R : View → PackEntry → Prop) (i : Inst) (cur : View) : List V → List RawVal → Prop where
  | nil : PayloadProvWith p s g m R i cur [] []
  | pad {vs} : PayloadProvWith p s g m R i cur [] vs → PayloadProvWith p s g m R i cur [] (.word 0 :: vs)
  | cons {t ts v vs} : ValProvWith p s g m R i cur cur t v → PayloadProvWith p s g m R i cur ts vs →
      PayloadProvWith p s g m R i cur (t :: ts) (v :: vs)

def EntryValStep (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (R : View → PackEntry → Prop) (v : View) (e : PackEntry) : Prop :=
  ∃ pd a, p.packs.lookup? e.pid = some pd ∧ listGet pd.arms e.armIdx = some a ∧
    PayloadProvWith p s g m R e.armInst v (a.valTypes.map (ValTy.mapPool e.ref)) e.slotVals

/-- A post-fixed point can follow cyclic pool pointers. Its root owns only
the payload, so opening the package does not invalidate leftover slots. -/
def EntryValProv (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap) (v : View) (e : PackEntry) : Prop :=
  ∃ R : View → PackEntry → Prop, (∀ w en, R w en → EntryValStep p s g m R w en) ∧ R v e

variable {p : Prog} {types : ProgTypes} {env : Env} {s t s' : ConcState} {g g' : ConcGhost}
  {m : ByteMap} {z : MsgMap} {R S : View → PackEntry → Prop} {W W' inner : WorldPerm} {i : Inst}
  {c : C} {cs : List C} {e : PackEntry} {u : ElemTy Nat} {l o : Nat} {r : ByteRange}
  {ty : V} {v : RawVal} {ts : List V} {vs : List RawVal}
  {tid frameId : Nat} {cur cur' eff eff' : View} {ex : Bool}

theorem Factor.refl (w : WorldPerm) : Factor w w := ⟨_,PCM.op_unit_right _⟩

theorem Factor.trans {a b d} (ab : Factor a b) (bd : Factor b d) : Factor a d := by
  obtain ⟨_,x⟩ := ab
  obtain ⟨_,y⟩ := bd
  obtain ⟨_,_,h⟩ := PCM.op_assoc_right x y
  exact ⟨_,h⟩

private theorem Factor.readable {k : Key} (inc : Factor W W')
    (rd : (W.lookup k).isReadable = true) : (W'.lookup k).isReadable = true := by
  obtain ⟨_,op⟩ := inc
  have eq := SortedFinMap.op_lookup op k
  generalize W.lookup k = a at eq rd
  generalize W'.lookup k = d at eq ⊢
  rename_i rest
  generalize rest.lookup k = b at eq
  cases a <;> try cases rd
  · cases b <;> try cases eq <;> try rfl
    rename_i x y
    change (x.add? y).map Perm.share = some d at eq
    cases ha : x.add? y <;> rw [ha] at eq <;> cases eq
    rfl
  cases b <;> cases eq <;> rfl

theorem ByteIn.monoW {h} (b : ByteIn h W l o) (inc : Factor W W') : ByteIn h W' l o := by
  rcases b with st | rd
  · exact .inl st
  exact .inr (inc.readable rd)

section PoolProjection
variable {pools : PoolTable} {pid k : Nat} {pe : PoolEntry} {h : RawHeap}

private theorem splitProduct {xs ys : List WorldPerm} (prod : worldProduct (xs ++ ys) = some W) :
    ∃ x y, worldProduct xs = some x ∧ worldProduct ys = some y ∧ PCM.op x y = some W := by
  induction xs generalizing W with
  | nil => exact ⟨.empty,W,rfl,prod,PCM.op_unit_left _⟩
  | cons a xs ih =>
    rw [List.cons_append,worldProduct] at prod
    obtain ⟨_,tail,op⟩ := option_bind_some prod
    obtain ⟨_,_,left,right,join⟩ := ih tail
    obtain ⟨_,head,out⟩ := PCM.op_assoc_left join op
    exact ⟨_,_,by rw [worldProduct,left]; exact head,right,out⟩

private theorem poolProduct (get : pools.find? pid = some pe) (total : pools.totalWorld = some W) :
    ∃ x, worldProduct pe.worlds = some x ∧ Factor x W := by
  have mem := (SortedMap.find?_eq_some_iff_mem ..).mp get
  unfold PoolTable.totalWorld at total
  generalize pools.entries = xs at mem total
  induction mem generalizing W with
  | head =>
    rw [List.flatMap_cons] at total
    obtain ⟨_,_,prod,_,op⟩ := splitProduct total
    exact ⟨_,prod,_,op⟩
  | tail _ _ ih =>
    rw [List.flatMap_cons] at total
    obtain ⟨_,_,_,tail,op⟩ := splitProduct total
    obtain ⟨_,prod,fac⟩ := ih tail
    exact ⟨_,prod,fac.trans ⟨_,(PCM.op_comm ..).trans op⟩⟩

private theorem poolMember (get : pools.find? pid = some pe) (mem : inner ∈ pe.worlds)
    (total : pools.totalWorld = some W) : Factor inner W := by
  obtain ⟨x,prod,fac⟩ := poolProduct get total
  refine Factor.trans ?_ fac
  clear fac
  generalize pe.worlds = ws at mem prod
  induction mem generalizing x with
  | head =>
    obtain ⟨_,_,op⟩ := option_bind_some prod
    exact ⟨_,op⟩
  | tail _ _ ih =>
    obtain ⟨_,tail,op⟩ := option_bind_some prod
    exact (ih _ tail).trans ⟨_,(PCM.op_comm ..).trans op⟩

private theorem rwByte (get : pools.find? pid = some pe) (mode : pe.mode = .rw)
    (rd : pe.rwBytes.lookup (.slot l k) = .share .one) (total : pools.totalWorld = some W) :
    ByteIn h W l k := by
  have mem : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
  exact ByteIn.monoW (.inr (by rw [rd]; rfl)) (poolMember get mem total)

theorem PoolByteIn.toByteIn (b : PoolByteIn h pools pid l k) (total : pools.totalWorld = some W) :
    ByteIn h W l k := by
  rcases b with ⟨_,st⟩ | ⟨pe,get,_,rd⟩
  · exact .inl st
  cases mode : pe.mode <;> rw [mode] at rd
  · exact rwByte get mode rd total
  rcases rd with st | ⟨_,_,_,hit,_,⟨rw,full⟩ | ⟨_,mem,read⟩⟩
  · exact .inl st
  · exact rwByte hit rw full total
  exact ByteIn.monoW (.inr read) (poolMember hit mem total)

theorem FrozenWorld.toFactor (fr : FrozenWorld pools pid inner) (total : pools.totalWorld = some W) :
    Factor inner W := by
  obtain ⟨_,_,_,_,_,_,get,_,_,prod,op⟩ := fr
  obtain ⟨_,eq,fac⟩ := poolProduct get total
  cases prod.symm.trans eq
  exact Factor.trans ⟨_,op⟩ fac

theorem PoolInner.toFactor (a : PoolInner pools pid inner) (total : pools.totalWorld = some W) :
    Factor inner W := by
  rcases a with ⟨_,rfl⟩ | ⟨pe,_,_,fr⟩
  · exact ⟨_,PCM.op_unit_left _⟩
  cases mode : pe.mode <;> rw [mode] at fr
  · rw [fr]; exact ⟨_,PCM.op_unit_left _⟩
  exact FrozenWorld.toFactor fr total

end PoolProjection

theorem TagCapListWith.append {ds x y} (a : TagCapListWith p s g m R tid frameId cur i cs x)
    (b : TagCapListWith p s g m R tid frameId cur i ds y) (op : PCM.op x y = some W) :
    TagCapListWith p s g m R tid frameId cur i (cs ++ ds) W := by
  induction cs generalizing x W with
  | nil => cases a; cases (PCM.op_unit_left y).symm.trans op; exact b
  | cons c cs ih =>
    cases a with
    | cons hd tl join =>
      obtain ⟨_,a',b'⟩ := PCM.op_assoc_right join op
      exact .cons hd (ih tl a') b'

theorem TagCapListWith.mem (tags : TagCapListWith p s g m R tid frameId cur i cs W) (hc : c ∈ cs) :
    ∃ w, TagCapWith p s g m R tid frameId cur i c w ∧ Factor w W := by
  induction hc generalizing W with
  | head => cases tags with | cons a _ op => exact ⟨_,a,_,op⟩
  | tail _ _ ih =>
    cases tags with
    | cons _ tl op =>
      obtain ⟨_,tag,fac⟩ := ih tl
      exact ⟨_,tag,fac.trans ⟨_,(PCM.op_comm ..).trans op⟩⟩

theorem TagCapListWith.of_perm {ds} (vis : TagCapListWith p s g m R tid frameId cur i cs W)
    (perm : cs.Perm ds) : TagCapListWith p s g m R tid frameId cur i ds W := by
  induction perm generalizing W with
  | nil => exact vis
  | cons _ _ ih =>
    cases vis with
    | cons hd tl join => exact .cons hd (ih tl) join
  | swap _ _ _ =>
    cases vis with
    | cons c1 rest j1 =>
      cases rest with
      | cons c2 tl j2 =>
        obtain ⟨_,j3,j4⟩ := PCM.op_assoc_swap j2 j1
        exact .cons c2 (.cons c1 tl j3) j4
  | trans _ _ ih1 ih2 => exact ih2 (ih1 vis)

private theorem notReclaim {c : C} : (match c with
    | .mem _ _ _ _ (.read _) | .reclaim _ _ _ _ _ (.read _)
    | .tagTok _ _ _ _ _ _ _ (.read _) | .packCap .. => False
    | _ => True) → (match c with | .reclaim _ _ _ _ _ (.read _) => False | _ => True) := by
  intro ok
  cases c <;> first | exact True.intro | exact ok | cases ‹MemPerm› <;> exact ok

/- Forget byte labels without choosing new capabilities, entries or PCM factors. -/
local macro "projectTags%" recursor:ident h:ident p:ident s:ident g:ident
    tid:ident frame:ident cur:ident : term =>
  `($recursor
    (motive_1 := fun i c W _ =>
      CapVis $p ($s).heap ($g).pools ($g).atoms ($g).log
        (OwnedEntry $p ($s).heap ($g).pools ($g).atoms ($g).log) $tid $frame $cur i c W)
    (motive_2 := fun i cs W _ =>
      CapListVis $p ($s).heap ($g).pools ($g).atoms ($g).log
        (OwnedEntry $p ($s).heap ($g).pools ($g).atoms ($g).log) $tid $frame $cur i cs W)
    (motive_3 := fun ex _ r u inner _ =>
      ElemRangeVisible $p ($s).heap ($g).pools ($g).atoms ($g).log
        (OwnedEntry $p ($s).heap ($g).pools ($g).atoms ($g).log) $tid $frame $cur ex r u inner)
    (motive_4 := fun _ pe r u es inner _ =>
      RoOwnedRange $p ($s).heap ($g).pools ($g).atoms ($g).log
        (OwnedEntry $p ($s).heap ($g).pools ($g).atoms ($g).log) $tid $frame $cur pe r u es inner)
    (motive_5 := fun ex _ l o ps fs inner _ =>
      FieldsVisible $p ($s).heap ($g).pools ($g).atoms ($g).log
        (OwnedEntry $p ($s).heap ($g).pools ($g).atoms ($g).log) $tid $frame $cur ex l o ps fs inner)
    (motive_6 := fun ex _ l o u inner _ =>
      ElemVisible $p ($s).heap ($g).pools ($g).atoms ($g).log
        (OwnedEntry $p ($s).heap ($g).pools ($g).atoms ($g).log) $tid $frame $cur ex l o u inner)
    (fun den sat link _ _ _ => .flat den sat link trivial)
    (fun den sat link ok => .flat den sat link (notReclaim ok))
    (fun sp cp rd _ ih => .copy sp cp rd ih)
    (fun sp lin _ op ih => .own sp lin ih op)
    (fun den id get mode sp cp _ rv disj ih => .reclaimCopy den id get mode sp cp ih rv disj)
    (fun den id get mode sp lin _ rv wv ih => .reclaimOwn den id get mode sp lin ih rv wv)
    (fun ref sat lin _ own _ ih => .packCap ref sat lin ih own)
    .nil (fun _ _ op hd tl => .cons hd tl op)
    .nil (fun sz pos _ _ op hd tl => .cons sz pos hd tl op)
    .nil (fun sz pos mem eq iv _ _ op hd tl => .cons sz pos mem eq iv hd tl op)
    .nil (fun res _ _ op hd tl => .cons res hd tl op)
    (fun _ pl => by obtain ⟨_,rd,_⟩ := pl; exact .bits rd)
    (fun _ get sat dom eq disc len enc rd _ _ own _ _ ih =>
      .pack get sat dom eq disc len enc rd ih own)
    (fun cl len _ _ d arm _ _ ih => .data cl len d arm ih)
    $h)

theorem TagCapWith.toCapVis
    (h : TagCapWith p s g m R tid frameId cur i c W) :
    CapVis p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur i c W :=
  projectTags% TagCapWith.rec h p s g tid frameId cur

theorem TagCapListWith.toCapListVis
    (h : TagCapListWith p s g m R tid frameId cur i cs W) :
    CapListVis p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur i cs W :=
  projectTags% TagCapListWith.rec h p s g tid frameId cur

section
variable {cover : Loc → Nat → Prop}

theorem TagRangeWith.toElemRangeVisible
    (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner) :
    ElemRangeVisible p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur ex r u inner :=
  projectTags% TagRangeWith.rec h p s g tid frameId cur

theorem TagRoOwnedRange.toRoOwnedRange {pe es}
    (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner) :
    RoOwnedRange p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur pe r u es inner :=
  projectTags% TagRoOwnedRange.rec h p s g tid frameId cur

theorem TagFieldsWith.toFieldsVisible {ps fs}
    (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner) :
    FieldsVisible p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur ex l o ps fs inner :=
  projectTags% TagFieldsWith.rec h p s g tid frameId cur

theorem TagElemWith.toElemVisible
    (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner) :
    ElemVisible p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur ex l o u inner :=
  projectTags% TagElemWith.rec h p s g tid frameId cur

/- The three monotonicities commute. A weaker exactness requirement applies
only to the outer element tree. Nested capabilities retain their own modes. -/
local macro "mapTags%" recursor:ident f:ident le:ident h:ident
    p:ident s:ident g:ident m:ident S:ident tid:ident frame:ident cur:ident : term =>
  `($recursor
    (motive_1 := fun i c W _ =>
      TagCapWith $p $s $g $m $S $tid $frame $cur i c W)
    (motive_2 := fun i cs W _ =>
      TagCapListWith $p $s $g $m $S $tid $frame $cur i cs W)
    (motive_3 := fun ex cover r u inner _ => ∀ {b : Bool}, (b = true → ex = true) →
      TagRangeWith $p $s $g $m $S $tid $frame $cur b cover r u inner)
    (motive_4 := fun cover pe r u es inner _ =>
      TagRoOwnedRange $p $s $g $m $S $tid $frame $cur cover pe r u es inner)
    (motive_5 := fun ex cover l o ps fs inner _ => ∀ {b : Bool}, (b = true → ex = true) →
      TagFieldsWith $p $s $g $m $S $tid $frame $cur b cover l o ps fs inner)
    (motive_6 := fun ex cover l o u inner _ => ∀ {b : Bool}, (b = true → ex = true) →
      TagElemWith $p $s $g $m $S $tid $frame $cur b cover l o u inner)
    (fun den sat link br b plain => .tag den sat (link.mono $le) br b plain)
    (fun den sat link ok => .other den sat (link.mono $le) ok)
    (fun sp cp rd _ ih => .memCopy sp cp rd (ih id))
    (fun sp lin _ op ih => .memOwn sp lin (ih id) op)
    (fun den key get mode sp cp _ rv disj ih =>
      .reclaimCopy den key get mode sp cp (ih id) (rv.mono $le) disj)
    (fun den key get mode sp lin _ rv wv ih =>
      .reclaimOwn den key get mode sp lin ih (rv.mono $le) (wv.mono $le))
    (fun ref sat lin _ own a ih => .pack ref sat lin ih (own.mono $le) ($f _ a))
    .nil (fun _ _ op hd tl => .cons hd tl op)
    (fun _ => .nil) (fun sz pos _ _ op hd tl _ weak => .cons sz pos (hd weak) (tl weak) op)
    .nil (fun sz pos mem eq iv _ _ op hd tl => .cons sz pos mem eq (View.trans iv $le) (hd id) tl op)
    (fun _ => .nil) (fun res _ _ op hd tl _ weak => .cons res (hd weak) (tl weak) op)
    (fun b pl _ _ => .bits b pl)
    (fun b get sat dom eq disc len enc rd tags glob own a _ ih _ weak =>
      .pack b get sat (dom.mono_view $le) (fun h => eq (weak h)) disc len enc rd tags glob
        (own.mono $le) ($f _ a) ih)
    (fun cl len b pod d arm pl _ ih _ weak => .data cl len b pod d arm pl (ih weak))
    $h)

private theorem TagCapWith.mapTags
    (h : TagCapWith p s g m R tid frameId cur i c W)
    (f : ∀ a, R cur a → S cur' a) (le : cur.le cur') :
    TagCapWith p s g m S tid frameId cur' i c W :=
  (mapTags% TagCapWith.rec f le h p s g m S tid frameId cur')

theorem TagCapWith.map_R (h : TagCapWith p s g m R tid frameId cur i c W)
    (f : ∀ a, R cur a → S cur a) : TagCapWith p s g m S tid frameId cur i c W :=
  h.mapTags f (View.refl _)

theorem TagCapWith.mono_view (h : TagCapWith p s g m R tid frameId cur i c W)
    (le : cur.le cur') (hR : ∀ w w' en, w.le w' → R w en → R w' en) :
    TagCapWith p s g m R tid frameId cur' i c W :=
  h.mapTags (fun a => hR _ _ a le) le

private theorem TagCapListWith.mapTags
    (h : TagCapListWith p s g m R tid frameId cur i cs W)
    (f : ∀ a, R cur a → S cur' a) (le : cur.le cur') :
    TagCapListWith p s g m S tid frameId cur' i cs W :=
  (mapTags% TagCapListWith.rec f le h p s g m S tid frameId cur')

theorem TagCapListWith.map_R (h : TagCapListWith p s g m R tid frameId cur i cs W)
    (f : ∀ a, R cur a → S cur a) : TagCapListWith p s g m S tid frameId cur i cs W :=
  h.mapTags f (View.refl _)

theorem TagCapListWith.mono_view (h : TagCapListWith p s g m R tid frameId cur i cs W)
    (le : cur.le cur') (hR : ∀ w w' en, w.le w' → R w en → R w' en) :
    TagCapListWith p s g m R tid frameId cur' i cs W :=
  h.mapTags (fun a => hR _ _ a le) le

private theorem TagRangeWith.mapTags {b : Bool}
    (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner)
    (f : ∀ a, R cur a → S cur' a) (le : cur.le cur') (weak : b = true → ex = true) :
    TagRangeWith p s g m S tid frameId cur' b cover r u inner :=
  (mapTags% TagRangeWith.rec f le h p s g m S tid frameId cur') weak

theorem TagRangeWith.map_R (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner)
    (f : ∀ a, R cur a → S cur a) : TagRangeWith p s g m S tid frameId cur ex cover r u inner :=
  h.mapTags f (View.refl _) id

theorem TagRangeWith.mono_view (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner)
    (le : cur.le cur') (hR : ∀ w w' en, w.le w' → R w en → R w' en) :
    TagRangeWith p s g m R tid frameId cur' ex cover r u inner :=
  h.mapTags (fun a => hR _ _ a le) le id

theorem TagRangeWith.weaken_exact (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner) :
    TagRangeWith p s g m R tid frameId cur false cover r u inner :=
  h.mapTags (fun _ a => a) (View.refl _) (fun h => Bool.noConfusion h)

private theorem TagRoOwnedRange.mapTags {pe es}
    (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner)
    (f : ∀ a, R cur a → S cur' a) (le : cur.le cur') :
    TagRoOwnedRange p s g m S tid frameId cur' cover pe r u es inner :=
  (mapTags% TagRoOwnedRange.rec f le h p s g m S tid frameId cur')

theorem TagRoOwnedRange.map_R {pe es} (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner)
    (f : ∀ a, R cur a → S cur a) : TagRoOwnedRange p s g m S tid frameId cur cover pe r u es inner :=
  h.mapTags f (View.refl _)

theorem TagRoOwnedRange.mono_view {pe es} (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner)
    (le : cur.le cur') (hR : ∀ w w' en, w.le w' → R w en → R w' en) :
    TagRoOwnedRange p s g m R tid frameId cur' cover pe r u es inner :=
  h.mapTags (fun a => hR _ _ a le) le

private theorem TagFieldsWith.mapTags {ps fs} {b : Bool}
    (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner)
    (f : ∀ a, R cur a → S cur' a) (le : cur.le cur') (weak : b = true → ex = true) :
    TagFieldsWith p s g m S tid frameId cur' b cover l o ps fs inner :=
  (mapTags% TagFieldsWith.rec f le h p s g m S tid frameId cur') weak

theorem TagFieldsWith.map_R {ps fs} (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner)
    (f : ∀ a, R cur a → S cur a) : TagFieldsWith p s g m S tid frameId cur ex cover l o ps fs inner :=
  h.mapTags f (View.refl _) id

theorem TagFieldsWith.mono_view {ps fs} (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner)
    (le : cur.le cur') (hR : ∀ w w' en, w.le w' → R w en → R w' en) :
    TagFieldsWith p s g m R tid frameId cur' ex cover l o ps fs inner :=
  h.mapTags (fun a => hR _ _ a le) le id

theorem TagFieldsWith.weaken_exact {ps fs} (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner) :
    TagFieldsWith p s g m R tid frameId cur false cover l o ps fs inner :=
  h.mapTags (fun _ a => a) (View.refl _) (fun h => Bool.noConfusion h)

private theorem TagElemWith.mapTags {b : Bool}
    (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner)
    (f : ∀ a, R cur a → S cur' a) (le : cur.le cur') (weak : b = true → ex = true) :
    TagElemWith p s g m S tid frameId cur' b cover l o u inner :=
  (mapTags% TagElemWith.rec f le h p s g m S tid frameId cur') weak

theorem TagElemWith.map_R (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner)
    (f : ∀ a, R cur a → S cur a) : TagElemWith p s g m S tid frameId cur ex cover l o u inner :=
  h.mapTags f (View.refl _) id

theorem TagElemWith.mono_view (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner)
    (le : cur.le cur') (hR : ∀ w w' en, w.le w' → R w en → R w' en) :
    TagElemWith p s g m R tid frameId cur' ex cover l o u inner :=
  h.mapTags (fun a => hR _ _ a le) le id

theorem TagElemWith.weaken_exact (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner) :
    TagElemWith p s g m R tid frameId cur false cover l o u inner :=
  h.mapTags (fun _ a => a) (View.refl _) (fun h => Bool.noConfusion h)

theorem TagFieldsWith.mem {ps fs f} (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner)
    (hit : f ∈ fs) : ∃ u x, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u ∧
      TagElemWith p s g m R tid frameId cur ex cover l (o+f.off) u x ∧ Factor x inner := by
  induction hit generalizing inner with
  | head => cases h with | cons res hd _ op => exact ⟨_,_,res,hd,_,op⟩
  | tail _ _ ih =>
    cases h with
    | cons _ _ tl op =>
      obtain ⟨_,_,res,tag,fac⟩ := ih tl
      exact ⟨_,_,res,tag,fac.trans ⟨_,(PCM.op_comm ..).trans op⟩⟩

section Ranges
variable {pe : PoolEntry} {es : List RoOwnedElem} {mid hi n : Nat} {x y : WorldPerm}

/-- Structural induction down a range without descending into nested packs. -/
private theorem TagRangeWith.induct
    {M : (Loc → Nat → Prop) → ByteRange → ElemTy Nat → WorldPerm → Prop}
    (nil : ∀ {cover l o u}, M cover ⟨l,o,o⟩ u .empty)
    (cons : ∀ {cover l o hi u n x y inner}, u.byteSize? p.wordWidth p.schema = some n → 0 < n →
      TagElemWith p s g m R tid frameId cur ex cover l o u x →
      TagRangeWith p s g m R tid frameId cur ex cover ⟨l,o+n,hi⟩ u y →
      PCM.op x y = some inner → M cover ⟨l,o+n,hi⟩ u y → M cover ⟨l,o,hi⟩ u inner)
    (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner) : M cover r u inner :=
  TagRangeWith.rec
    (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun b cover r u x _ => b = ex → M cover r u x)
    (motive_4 := fun _ _ _ _ _ _ _ => True) (motive_5 := fun _ _ _ _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ _ _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    True.intro (by intros; trivial)
    (fun _ => nil) (fun sz pos hd tl op _ ih eq => by
      cases eq
      exact cons sz pos hd tl op (ih rfl))
    True.intro (by intros; trivial) True.intro (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) h rfl

theorem TagRangeWith.ordered (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner) : r.lo ≤ r.hi :=
  TagRangeWith.induct (M := fun _ r _ _ => r.lo ≤ r.hi) (Nat.le_refl _)
    (fun _ _ _ _ _ ih => Nat.le_trans (Nat.le_add_right ..) ih) h

theorem TagRangeWith.covered (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner) :
    ∀ k, r.lo ≤ k → k < r.hi → cover r.loc k := by
  refine TagRangeWith.induct (M := fun cov r _ _ => ∀ k, r.lo ≤ k → k < r.hi → cov r.loc k)
    (fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim) ?_ h
  intro cov l o hi u n x y w size _ hd _ _ ih k lo up
  by_cases lt : k < o+n
  · cases hd with
    | bits bytes _ => cases size; exact bytes k lo lt
    | pack bytes _ _ _ _ _ _ _ _ _ _ _ _ _ => cases size; exact bytes k lo lt
    | data decl _ bytes _ _ _ _ _ =>
      rw [ElemTy.byteSize?,decl,Option.map_some] at size
      cases size
      exact bytes k lo lt
  exact ih k (Nat.le_of_not_lt lt) up

theorem TagRangeWith.append (a : TagRangeWith p s g m R tid frameId cur ex cover ⟨l,o,mid⟩ u x)
    (b : TagRangeWith p s g m R tid frameId cur ex cover ⟨l,mid,hi⟩ u y) (op : PCM.op x y = some inner) :
    TagRangeWith p s g m R tid frameId cur ex cover ⟨l,o,hi⟩ u inner := by
  refine TagRangeWith.induct (M := fun cover r u x => ∀ {z},
    TagRangeWith p s g m R tid frameId cur ex cover ⟨r.loc,r.hi,hi⟩ u y → PCM.op x y = some z →
    TagRangeWith p s g m R tid frameId cur ex cover ⟨r.loc,r.lo,hi⟩ u z) ?_ ?_ a b op
  · intro _ _ _ _ _ tail join
    cases (PCM.op_unit_left y).symm.trans join
    exact tail
  intro _ _ _ _ _ _ _ _ _ size pos hd _ join ih _ tail total
  obtain ⟨_,rest,out⟩ := PCM.op_assoc_right join total
  exact .cons size pos hd (ih tail rest) out

private theorem alignedStep {a b d : Nat} (lt : a < b) (aligned : (b-a) % d = 0) :
    a + d ≤ b ∧ (b-(a+d)) % d = 0 := by
  have div := Nat.dvd_of_mod_eq_zero aligned
  have step := Nat.add_le_add_left (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) div) a
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at step
  refine ⟨step,?_⟩
  rw [Nat.sub_add_eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub div (Nat.dvd_refl d))

theorem TagRangeWith.split (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner)
    (size : u.byteSize? p.wordWidth p.schema = some n) (mid : Nat) (lo : r.lo ≤ mid) (hi : mid ≤ r.hi)
    (aligned : (mid-r.lo) % n = 0) :
    ∃ x y, PCM.op x y = some inner ∧ TagRangeWith p s g m R tid frameId cur ex cover ⟨r.loc,r.lo,mid⟩ u x ∧
      TagRangeWith p s g m R tid frameId cur ex cover ⟨r.loc,mid,r.hi⟩ u y := by
  refine TagRangeWith.induct (M := fun cover r u w => u.byteSize? p.wordWidth p.schema = some n →
    r.lo ≤ mid → mid ≤ r.hi → (mid-r.lo) % n = 0 →
    ∃ x y, PCM.op x y = some w ∧ TagRangeWith p s g m R tid frameId cur ex cover ⟨r.loc,r.lo,mid⟩ u x ∧
      TagRangeWith p s g m R tid frameId cur ex cover ⟨r.loc,mid,r.hi⟩ u y) ?_ ?_ h size lo hi aligned
  · intro _ _ _ _ _ lo hi _
    cases Nat.le_antisymm hi lo
    exact ⟨_,_,PCM.op_unit_left _,.nil,.nil⟩
  · intro _ _ _ _ _ _ _ _ _ sz pos hd tl op ih size lo hi aligned
    cases size.symm.trans sz
    rcases Nat.eq_or_lt_of_le lo with eq | lt
    · subst mid
      exact ⟨_,_,PCM.op_unit_left _,.nil,.cons sz pos hd tl op⟩
    obtain ⟨step,rest⟩ := alignedStep lt aligned
    obtain ⟨_,_,join,left,right⟩ := ih sz step hi rest
    obtain ⟨_,head,out⟩ := PCM.op_assoc_left join op
    exact ⟨_,_,out,.cons sz pos hd left head,right⟩

theorem TagRoOwnedRange.toRange (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner) :
    TagRangeWith p s g m R tid frameId cur true cover r u inner := by
  induction es generalizing r inner with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons sz pos _ _ _ hd tl op => exact .cons sz pos hd (ih tl) op

theorem TagRoOwnedRange.append {fs}
    (a : TagRoOwnedRange p s g m R tid frameId cur cover pe ⟨l,o,mid⟩ u es x)
    (b : TagRoOwnedRange p s g m R tid frameId cur cover pe ⟨l,mid,hi⟩ u fs y) (op : PCM.op x y = some inner) :
    TagRoOwnedRange p s g m R tid frameId cur cover pe ⟨l,o,hi⟩ u (es ++ fs) inner := by
  induction es generalizing o x inner with
  | nil => cases a; cases (PCM.op_unit_left y).symm.trans op; exact b
  | cons _ _ ih =>
    cases a with
    | cons sz pos mem eq iv hd tl join =>
      obtain ⟨_,rest,out⟩ := PCM.op_assoc_right join op
      exact .cons sz pos mem eq iv hd (ih tl rest) out

theorem TagRoOwnedRange.split (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner)
    (size : u.byteSize? p.wordWidth p.schema = some n) (mid : Nat) (lo : r.lo ≤ mid) (hi : mid ≤ r.hi)
    (aligned : (mid-r.lo) % n = 0) :
    ∃ left right x y, es = left ++ right ∧ PCM.op x y = some inner ∧
      TagRoOwnedRange p s g m R tid frameId cur cover pe ⟨r.loc,r.lo,mid⟩ u left x ∧
      TagRoOwnedRange p s g m R tid frameId cur cover pe ⟨r.loc,mid,r.hi⟩ u right y := by
  induction es generalizing r inner with
  | nil =>
    cases h
    cases Nat.le_antisymm hi lo
    exact ⟨[],[],_,_,rfl,PCM.op_unit_left _,.nil,.nil⟩
  | cons e es ih =>
    cases h with
    | cons sz pos mem eq iv hd tl op =>
      cases size.symm.trans sz
      rcases Nat.eq_or_lt_of_le lo with same | lt
      · subst mid
        exact ⟨[],e::es,_,_,rfl,PCM.op_unit_left _,.nil,.cons sz pos mem eq iv hd tl op⟩
      obtain ⟨step,rest⟩ := alignedStep lt aligned
      obtain ⟨xs,ys,_,_,parts,join,left,right⟩ := ih tl step hi rest
      obtain ⟨_,head,out⟩ := PCM.op_assoc_left join op
      exact ⟨e::xs,ys,_,_,congrArg (e :: ·) parts,out,.cons sz pos mem eq iv hd left head,right⟩

end Ranges
end

theorem FrozenPackProvWith.map_R {pid} (h : FrozenPackProvWith p s g m R cur pid e)
    (le : cur.le cur') (f : ∀ w w' en, w.le w' → R w en → S w' en) :
    FrozenPackProvWith p s g m S cur' pid e := by
  obtain ⟨_,_,d,a,fac,wv,b,t⟩ := h
  exact ⟨_,_,d,a,fac,wv.mono le,f _ _ _ le b,t.mapTags (fun en => f _ _ en le) le⟩

theorem ValProvWith.map_R (h : ValProvWith p s g m R i cur eff ty v)
    (lc : cur.le cur') (le : eff.le eff') (f : ∀ w w' en, w.le w' → R w en → S w' en) :
    ValProvWith p s g m S i cur' eff' ty v := by
  have depLe (d : Bool) : (if d then eff else cur).le (if d then eff' else cur') := by
    cases d
    · exact lc
    exact le
  cases ty with
  | ptr _ owner _ _ =>
    cases owner <;> cases v <;> try exact True.intro
    intro pid lo hi u key live a b eq
    obtain ⟨same,_,fac,wv,rv,der,t⟩ := h pid lo hi u key live a b eq
    have grow := poolView.mono (pools := g.pools) (pid := pid) (depLe ‹Bool›)
    exact ⟨same,_,fac,wv.mono (depLe _),rv.mono grow,der,t.mapTags (fun en => f _ _ en grow) grow id⟩
  | packTag _ _ _ owner =>
    cases owner <;> cases v <;> try exact True.intro
    · exact fun j en id get => f _ _ en lc (h j en id get)
    exact fun q j en key live id get => (h q j en key live id get).map_R lc f
  | packSlot _ _ _ _ dep owner =>
    cases owner
    · exact fun j en id get => f _ _ en (depLe dep) (h j en id get)
    exact fun q j en key live id get => (h q j en key live id get).map_R (depLe dep) f
  | closure =>
    cases v <;> try exact True.intro
    intro pid key live
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,fac,wv,rv,der,t⟩ := h pid key live
    have grow := poolView.mono (pools := g.pools) (pid := pid) lc
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,fac,wv.mono lc,rv.mono grow,der,
      t.mapTags (fun en => f _ _ en grow) grow id⟩
  | _ => exact True.intro

theorem PayloadProvWith.map_R (h : PayloadProvWith p s g m R i cur ts vs)
    (le : cur.le cur') (f : ∀ w w' en, w.le w' → R w en → S w' en) :
    PayloadProvWith p s g m S i cur' ts vs := by
  induction h with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (hd.map_R le le f) ih

theorem EntryValStep.map_R (h : EntryValStep p s g m R cur e)
    (le : cur.le cur') (f : ∀ w w' en, w.le w' → R w en → S w' en) :
    EntryValStep p s g m S cur' e := by
  obtain ⟨_,_,d,a,pl⟩ := h
  exact ⟨_,_,d,a,pl.map_R le f⟩

theorem EntryValProv.mono_view (h : EntryValProv p s g m cur e) (le : cur.le cur') :
    EntryValProv p s g m cur' e := by
  obtain ⟨R,post,mem⟩ := h
  refine ⟨fun w en => ∃ v, v.le w ∧ R v en, ?_, cur,le,mem⟩
  intro w en ⟨v,grow,a⟩
  exact (post v en a).map_R grow (fun u _ _ inc b => ⟨u,inc,b⟩)

theorem EntryValProv.unfold (h : EntryValProv p s g m cur e) :
    EntryValStep p s g m (EntryValProv p s g m) cur e := by
  obtain ⟨R,post,mem⟩ := h
  exact (post _ _ mem).map_R (View.refl _) (fun _ _ _ le x =>
    EntryValProv.mono_view ⟨R,post,x⟩ le)

theorem EntryValProv.fold (h : EntryValStep p s g m (EntryValProv p s g m) cur e) :
    EntryValProv p s g m cur e :=
  ⟨EntryValStep p s g m (EntryValProv p s g m),fun _ _ x =>
    x.map_R (View.refl _) (fun _ _ _ le a => (a.mono_view le).unfold),h⟩

abbrev TagCapLive (p s g m) := TagCapWith p s g m (EntryValProv p s g m)
abbrev TagCapListLive (p s g m) := TagCapListWith p s g m (EntryValProv p s g m)

/-- Use the tagged decomposition as the semantic resource witness. -/
theorem TagCapListLive.toCapListVis (h : TagCapListLive p s g m tid frameId cur i cs W) :
    CapListVis p s.heap g.pools g.atoms g.log (OwnedEntry p s.heap g.pools g.atoms g.log)
      tid frameId cur i cs W :=
  TagCapListWith.toCapListVis h

abbrev TagRangeLive (p s g m) := TagRangeWith p s g m (EntryValProv p s g m)
abbrev TagElemLive (p s g m) := TagElemWith p s g m (EntryValProv p s g m)
abbrev ValProv (p s g m) := ValProvWith p s g m (EntryValProv p s g m)
abbrev PayloadProv (p s g m) := PayloadProvWith p s g m (EntryValProv p s g m)
abbrev FrozenPackProv (p s g m) := FrozenPackProvWith p s g m (EntryValProv p s g m)

theorem FrozenPackProv.toFrozenPack {pid} (h : FrozenPackProv p s g m cur pid e)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log cur e) :
    FrozenPack p s.heap g.pools g.atoms g.log cur pid e := by
  obtain ⟨_,_,decl,arm,fr,wv,_,caps⟩ := h
  obtain ⟨_,_,sat,_⟩ := own.unfold
  cases decl.symm.trans sat.decl
  cases arm.symm.trans sat.arm
  exact ⟨⟨_,_,sat,caps.toCapListVis⟩,fr,wv,own⟩

theorem ValProv.mono_view (h : ValProv p s g m i cur eff ty v)
    (lc : cur.le cur') (le : eff.le eff') : ValProv p s g m i cur' eff' ty v :=
  h.map_R lc le (fun _ _ _ grow a => a.mono_view grow)

theorem ValProv.of_noDep (noDep : ty.isDep = false) (h : ValProv p s g m i cur eff ty v) :
    ValProv p s g m i cur eff' ty v := by
  cases ty with
  | packSlot _ _ _ _ dep owner =>
    dsimp only [ValTy.isDep] at noDep
    subst dep
    cases owner <;> exact h
  | ptr _ owner _ _ =>
    cases owner with
    | cell => exact h
    | pool _ dep =>
      dsimp only [ValTy.isDep] at noDep
      subst dep
      cases v <;> exact h
  | closure => cases v <;> exact h
  | packTag _ _ _ owner => cases owner <;> cases v <;> exact h
  | _ => exact h

/-- Return values retain their individual dependency views until completion.
Resource visibility is projected from the same tagged decomposition. -/
def RetSatisfiesAtWith (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (tid frame : Nat) (cur : View) (rs : RetSpec) (vs : List RawVal) (effs : List View)
    (w : WorldPerm) (i : Inst) (H : Option (Nat → FuncId → Inst → Prop) := none) : Prop :=
  InstExt rs.inst rs.ex i ∧
  RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur i rs.vals vs effs ∧
  TagCapListLive p s g m tid frame cur i rs.resources w ∧
  (∀ c ∈ rs.resources, CapLinked p.wordWidth s.heap g.pools g.atoms i cur c) ∧
  (∀ c ∈ rs.resources, RetSpec.HandleSpec p H i c) ∧
  ListMatches (fun t ve => ValProv p s g m i cur ve.2 t ve.1) rs.vals (vs.zip effs)

theorem RetSatisfiesAtWith.toSatisfiesAt {rs effs H}
    (sat : RetSatisfiesAtWith p s g m tid frameId cur rs vs effs W i H) :
    RetSpec.SatisfiesAt p s.heap g.log g.pools g.atoms tid frameId cur rs vs effs W H := by
  obtain ⟨ext,vals,tags,links,handles,_⟩ := sat
  exact ⟨i,ext,vals,tags.toCapListVis,links,handles⟩

theorem RetSatisfiesAtWith.toCompleted {rs effs H}
    (noDep : ∀ v ∈ rs.vals, v.isDep = false)
    (sat : RetSatisfiesAtWith p s g m tid frameId cur rs vs effs W i H) :
    RetSatisfiesWith p s.heap g.log g.pools g.atoms tid frameId cur rs vs W i H ∧
    TagCapListLive p s g m tid frameId cur i rs.resources W ∧
    ListMatches (ValProv p s g m i cur cur) rs.vals vs := by
  obtain ⟨ext,vals,tags,links,handles,prov⟩ := sat
  suffices both : ListMatches (fun t x => ConcValSat p s.heap.raw g.pools g.log i t x ∧
      ValVisible p s.heap g.pools g.atoms g.log i cur cur t x) rs.vals vs ∧
      ListMatches (ValProv p s g m i cur cur) rs.vals vs from
    ⟨⟨ext,both.1,tags.toCapListVis,links,handles⟩,tags,both.2⟩
  generalize rs.vals = ts at noDep vals prov ⊢
  induction ts generalizing vs effs with
  | nil =>
    cases vs with
    | nil => exact ⟨trivial,trivial⟩
    | cons => cases effs <;> cases vals
  | cons t ts ih =>
    cases vs with
    | nil => cases effs <;> cases vals
    | cons v vs =>
      cases effs with
      | nil => cases vals
      | cons e es =>
        have hd := noDep _ (.head _)
        obtain ⟨vis,rest⟩ := ih (fun _ m => noDep _ (.tail _ m)) vals.2.2 prov.2
        exact ⟨⟨⟨vals.1,ValVisible.of_noDep hd vals.2.1⟩,vis⟩,ValProv.of_noDep hd prov.1,rest⟩

/-- Each return edge transports both kinds of provenance in every future state. -/
def RetRefines (p : Prog) (src dst : RetSpec) : Prop :=
  (src.stripSync = true → dst.stripSync = true) ∧
  src.vals.map ValTy.isThreadId = dst.vals.map ValTy.isThreadId ∧
  ∀ H s g m tid frame cur vs effs w i,
    RetSatisfiesAtWith p s g m tid frame cur src vs effs w i H →
    ∃ w' j, (if dst.stripSync ∧ !src.stripSync then
      w' = w ∨ PCM.op w' (.effectPerm .sync tid) = some w else w' = w) ∧
      RetSatisfiesAtWith p s g m tid frame cur dst vs effs w' j H

theorem RetRefines.refl (p rs) : RetRefines p rs rs := by
  refine ⟨id,rfl,fun _ _ _ _ _ _ _ _ _ w i sat => ⟨w,i,?_,sat⟩⟩
  split
  · exact .inl rfl
  · rfl

theorem RetRefines.trans {p a b c} (ab : RetRefines p a b) (bc : RetRefines p b c) :
    RetRefines p a c := by
  refine ⟨fun h => bc.1 (ab.1 h),ab.2.1.trans bc.2.1,?_⟩
  intro H s g m tid frame cur vs effs w i sat
  obtain ⟨u,_,first,mid⟩ := ab.2.2 H _ _ _ _ _ _ _ _ _ _ sat
  obtain ⟨v,j,last,result⟩ := bc.2.2 H _ _ _ _ _ _ _ _ _ _ mid
  refine ⟨v,j,?_,result⟩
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

section ReturnScope

variable {Γ : NomScope} {j : Inst}

/- Reuse the closed-expression equalities underlying InstStable.cap and
InstStable.value. Nested package data uses its own arm instantiation. -/
theorem TagCapLive.rebase (st : InstStable Γ i j) (cl : c.closedIn Γ = true)
    (tag : TagCapLive p s g m tid frameId cur i c W) :
    TagCapLive p s g m tid frameId cur j c W := by
  cases tag with
  | tag den sat lk range bytes plain =>
    have cb := (Bool.and_eq_true_iff.mp cl).1
    exact .tag (by rw [← InstStable.denEq st cl]; exact den)
      (InstStable.flat st cl sat) (st.linked cl lk)
      ((InstStable.byteEq st cb).symm.trans range) bytes plain
  | other den sat lk other =>
    exact .other (by rw [← InstStable.denEq st cl]; exact den)
      (InstStable.flat st cl sat) (st.linked cl lk) other
  | memCopy sp cp rd els =>
    obtain ⟨ab,md⟩ := Bool.and_eq_true_iff.mp cl
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    refine .memCopy (InstStable.span st a b sp) cp ?_ els
    rw [ByteRange.readWorld,← InstStable.readEq st md]
    exact rd
  | memOwn sp lin els op =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    exact .memOwn (InstStable.span st a b sp) lin els op
  | reclaimCopy den key get mode sp cp els rv disj =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
    exact .reclaimCopy (by rw [← InstStable.denEq st cl]; exact den)
      ((InstStable.poolEq st d).symm.trans key) get mode
      (InstStable.span st e b sp) cp els rv disj
  | reclaimOwn den key get mode sp lin rr rv wv =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cl).1
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
    exact .reclaimOwn (by rw [← InstStable.denEq st cl]; exact den)
      ((InstStable.poolEq st d).symm.trans key) get mode
      (InstStable.span st e b sp) lin rr rv wv
  | pack ref sat lin caps own entry =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cl
    exact .pack (InstStable.refEq st a b ref) sat lin caps own entry

theorem TagCapListLive.rebase (st : InstStable Γ i j) (cl : ∀ c ∈ cs, c.closedIn Γ = true)
    (tags : TagCapListLive p s g m tid frameId cur i cs W) :
    TagCapListLive p s g m tid frameId cur j cs W := by
  induction cs generalizing W with
  | nil => cases tags; exact .nil
  | cons c cs ih =>
    cases tags with
    | cons hd tl op =>
      exact .cons (TagCapLive.rebase st (cl _ (.head _)) hd) (ih (fun _ m => cl _ (.tail _ m)) tl) op

theorem ValProv.rebase (st : InstStable Γ i j) (cl : ty.closedIn Γ = true)
    (h : ValProv p s g m i cur eff ty v) : ValProv p s g m j cur eff ty v := by
  cases ty with
  | ptr t own lo hi =>
    cases own with
    | cell => cases v <;> trivial
    | pool =>
      cases v <;> try trivial
      obtain ⟨pre,ends⟩ := Bool.and_eq_true_iff.mp cl
      obtain ⟨ct,co⟩ := Bool.and_eq_true_iff.mp pre
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
      intro pid a b u key
      rw [← InstStable.poolEq st co] at key
      rw [← st.evalPos left,← st.evalPos right,← InstStable.elemEq st ct]
      exact h pid a b u key
  | closure pr sid idx xs =>
    cases v <;> try trivial
    intro pid key live
    rw [← InstStable.poolEq st (Bool.and_eq_true_iff.mp cl).1] at key
    obtain ⟨t,ps,cl',k,reps,pd,code,sig,impl,env,args,a,b,u,inner,spec,res,rest⟩ := h pid key live
    refine ⟨t,ps,cl',k,reps,pd,code,sig,impl,env,args,a,b,u,inner,spec,?_,rest⟩
    rw [← InstStable.elemEq st (ty := .data t ps) (InstStable.closurePools spec.argsMap cl)]
    exact res
  | packTag _ _ pv po | packSlot _ _ pv _ _ po =>
    obtain ⟨pre,owner⟩ := Bool.and_eq_true_iff.mp cl
    have eq := st.noms .pack pv (Bool.and_eq_true_iff.mp pre).1
    cases po <;> cases v <;> try trivial
    all_goals
      dsimp only [ValProv,ValProvWith]
      first | rw [← eq,← InstStable.poolEq st owner] | rw [← eq]
      exact h
  | _ => cases v <;> trivial

end ReturnScope

theorem RetRefines.ofFunc_congr {p env f i j} (valid : validSig env (signature f) = true)
    (st : InstStable f.quant.universals i j) :
    RetRefines p (RetSpec.ofFunc f i) (RetSpec.ofFunc f j) := by
  unfold validSig at valid
  obtain ⟨_,run⟩ := LambekSpec.presentOption valid
  obtain ⟨_,scope,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨Δ,opened,run⟩ := option_bind_some run
  obtain ⟨_,vals,caps⟩ := option_bind_some run
  have guardTrue {b : Bool} {v} (h : (guard b : Option Unit) = some v) : b = true := by
    cases b <;> first | rfl | cases h
  have vc : ∀ v ∈ f.retVals, v.closedIn Δ = true :=
    fun v m => (Bool.and_eq_true_iff.mp
      (LambekSpec.eachTrue (Bool.and_eq_true_iff.mp (guardTrue vals)).2 v m)).1
  have cc : ∀ c ∈ f.retCaps, c.closedIn Δ = true :=
    fun c m => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (LambekSpec.eachTrue (Bool.and_eq_true_iff.mp (guardTrue caps)).2 c m)).2).1
  unfold FuncQuant.scope? at scope
  split at scope <;> cases scope
  refine ⟨id,rfl,?_⟩
  intro H s g m tid frame cur vs effs w k sat
  obtain ⟨ext,values,tags,lk,hs,prov⟩ := sat
  obtain ⟨u,ex,stable⟩ := ext.rebase st opened
  suffices both : RetSpec.ValMatches p s.heap g.log g.pools g.atoms cur u f.retVals vs effs ∧
      ListMatches (fun t ve => ValProv p s g m u cur ve.2 t ve.1) f.retVals (vs.zip effs) by
    refine ⟨w,u,rfl,ex,both.1,TagCapListLive.rebase stable cc tags,
      fun c m => stable.linked (cc c m) (lk c m),?_,both.2⟩
    intro c mem
    have hc := hs c mem
    have cl := cc c mem
    cases H with
    | none => trivial
    | some Hfn =>
      cases c with
      | threadHandle v fn σ =>
        obtain ⟨tid',f',ci,ev,lkf,ag,hh⟩ := hc
        obtain ⟨hv,hσ⟩ := Bool.and_eq_true_iff.mp cl
        exact ⟨tid',f',ci,(stable.noms .handle v hv).symm.trans ev,lkf,stable.keeps.subst hσ ag,hh⟩
      | _ => trivial
  dsimp only [RetSpec.ofFunc] at values prov
  generalize f.retVals = ts at vc values prov ⊢
  induction ts generalizing vs effs with
  | nil => cases vs <;> cases effs <;> first | exact ⟨trivial,trivial⟩ | cases values
  | cons t ts ih =>
    cases vs with
    | nil => cases effs <;> cases values
    | cons z zs =>
      cases effs with
      | nil => cases values
      | cons e es =>
        have cl := vc _ (.head _)
        obtain ⟨hsat,hvis⟩ := stable.value cl values.1 values.2.1
        obtain ⟨tail,rest⟩ := ih zs es (fun _ m => vc _ (.tail _ m)) values.2.2 prov.2
        exact ⟨⟨hsat,hvis,tail⟩,ValProv.rebase stable cl prov.1,rest⟩

/-- Two callee instantiations of the same call agree on the function's parameters. -/
theorem RetRefines.ofInstAgreesSubst {p env f caller σ i j}
    (valid : validSig env (signature f) = true)
    (left : InstAgreesSubst caller σ f.quant i) (right : InstAgreesSubst caller σ f.quant j) :
    RetRefines p (RetSpec.ofFunc f i) (RetSpec.ofFunc f j) := by
  apply RetRefines.ofFunc_congr valid
  refine ⟨?_,?_,?_⟩
  · intro s n mem
    have m := (LambekSpec.memberNat).mp mem
    obtain ⟨_,get,a⟩ := left.noms s n m
    obtain ⟨_,hit,b⟩ := right.noms s n m
    cases get.symm.trans hit
    have eq := a.symm.trans b
    cases s <;> try exact eq
    rw [← Inst.poolId_var,← Inst.poolId_var]
    exact congrArg (Option.map poolKey) eq
  · intro n mem
    have m := (LambekSpec.memberNat).mp mem
    obtain ⟨_,get,a⟩ := left.pos n m
    obtain ⟨_,hit,b⟩ := right.pos n m
    cases get.symm.trans hit
    exact a.symm.trans b
  intro n mem
  obtain ⟨_,get,a⟩ := left.shares n mem
  obtain ⟨_,hit,b⟩ := right.shares n mem
  cases get.symm.trans hit
  exact a.symm.trans b

def StackRetProv (p : Prog) (active root : RetSpec) : List FrameGhost → Prop
  | [] => RetRefines p active root
  | fg :: fgs => RetRefines p active fg.expected ∧
      StackRetProv p (RetSpec.ofFunc fg.func fg.inst) root fgs

theorem StackRetProv.refine {p a b root fs} (ok : StackRetProv p a root fs)
    (ref : RetRefines p b a) : StackRetProv p b root fs := by
  cases fs with
  | nil => exact ref.trans ok
  | cons => exact ⟨ref.trans ok.1,ok.2⟩

theorem StackRetProv.mono {p env f ft x i joins loops loop y j root saved}
    (ok : StackRetProv p (RetSpec.ofFunc f i) root saved)
    (ctrl : ControlMatches env f ft x i joins loops loop)
    (step : ScopeStep x i y j) (real : i.RealizesQuant f.quant) :
    StackRetProv p (RetSpec.ofFunc f j) root saved :=
  ok.refine (RetRefines.ofFunc_congr ctrl.valid (step.keeps.params ctrl.params real).symm)

structure ProvInv (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (g : ConcGhost) (m : ByteMap) (z : MsgMap) : Prop where
  realHeap : RealizesHeap p.wordWidth s.heap.raw m
  realMsgs : RealizesMsgs p.wordWidth s.heap.raw z s.heap.msgs
  static : StaticTags p s.heap.raw (Book m z)
  staticElems : ∀ st l u, st ∈ p.statics → s.heap.raw.staticLocs.lookup st.id = some l →
    resolveElem (fun _ => some 0) st.elemTy = some u →
    TagRangeLive p s g m 0 0 .empty false (PoolByteIn s.heap.raw g.pools 0)
      ⟨l,0,st.bytes.length⟩ u .empty
  latest : LatestTags s.heap.msgs (Book m z)
  threads : ∀ tid tg r, g.threads.find? tid = some tg → s.threads.find? tid = some r →
    r.completed = none →
    TagCapListLive p s g m tid r.frameId r.curView tg.inst (tg.ctx.liveCaps.map Prod.snd) tg.frameWorld ∧
    (∀ rv ty val, tg.ctx.val rv = some ty → r.regs.find? rv = some val →
      ValProv p s g m tg.inst r.curView (r.effView rv) ty val) ∧
    ListMatches (fun (f : ConcFrame) (a : FrameGhost) =>
      TagCapListLive p s g m tid f.frameId r.curView a.inst (a.ctx.liveCaps.map Prod.snd) a.frameWorld ∧
      ∀ rv ty val, a.ctx.val rv = some ty → f.regs.find? rv = some val →
        ValProv p s g m a.inst r.curView (r.curView.join (f.savedDeps.get rv)) ty val) r.callStack tg.saved ∧
    StackRetProv p (RetSpec.ofFunc tg.func tg.inst) tg.rootRet tg.saved
  completed : ∀ tid tg r vs, g.threads.find? tid = some tg → s.threads.find? tid = some r →
    r.completed = some vs → r.joined = false →
    RetSatisfiesWith p s.heap g.log g.pools g.atoms tid r.frameId r.curView tg.rootRet vs
      tg.threadWorld tg.inst ∧
    TagCapListLive p s g m tid r.frameId r.curView tg.inst tg.rootRet.resources tg.threadWorld ∧
    ListMatches (ValProv p s g m tg.inst r.curView r.curView) tg.rootRet.vals vs
  objects : ∀ k a, g.atoms.find? k = some a →
    ∃ xs ds, s.heap.raw.readBytes a.loc a.phase.off a.phase.width = some xs ∧
      (Book m z).range a.loc a.phase.off ds ∧ AtomTags p.wordWidth s.heap.raw a.ty (ObjectReps a) False xs ds ∧
      ∀ pid ps, a.ty = .ptr pid ps → ∃ j e pd arm, listGet g.log j = some e ∧
        ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧ e.pid = pid ∧
        s.heap.raw.slotBytes p.wordWidth (ObjectReps a) e.slotVals = some xs ∧
        ds = Provenance.slotData p.wordWidth (ObjectReps a) e.slotVals ∧
        ∃ msg ∈ s.heap.msgs, msg.matchesObject a.loc a.phase.off a.phase.width k = true ∧
          msg.ts = s.heap.maxTsRange a.loc a.phase.off a.phase.width ∧
          DomPoolsAt g.pools msg.relView ps e.pools ∧ EntryValProv p s g m msg.relView e
  messages : ∀ k a, g.atoms.find? k = some a → ∀ (j : Nat) (msg : MemMsg), s.heap.msgs[j]? = some msg →
    msg.matchesObject a.loc a.phase.off a.phase.width k = true →
    ∃ ds, z[j]? = some ds ∧
      AtomTags p.wordWidth s.heap.raw a.ty (ObjectReps a) (TargetHeld p s g a) msg.bytes ds ∧
      ∀ pid ps, a.ty = .ptr pid ps → ∃ idx e pd arm, listGet g.log idx = some e ∧
        ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧ e.pid = pid ∧
        DomPoolsAt g.pools msg.relView ps e.pools ∧
        s.heap.raw.slotBytes p.wordWidth (ObjectReps a) e.slotVals = some msg.bytes ∧
        ds = Provenance.slotData p.wordWidth (ObjectReps a) e.slotVals ∧
        OwnedEntry p s.heap g.pools g.atoms g.log msg.relView e ∧ EntryValProv p s g m msg.relView e

section Initialization
open ConcInit TypeReplay

/- The loader and verifier describe the same static image in different ways.
Reservation separates declarations. Relocation fixes the labels at each
checked site. Registration supplies the entries used to interpret those
sites, including targets reached through cyclic static pointers. -/
namespace Seed
open Provenance
variable {h h' : RawHeap} {st : StaticDecl} {locs : List (Nat × Loc)}
  {ss : List StaticDecl} {ds es : List ByteVal} {rs : Table StaticReloc}
  {al stride : Nat} {b : AllocBlock} {bs : List UInt8} {log : PackLog}

/-- Reservation is injective even for zero-length declarations. -/
private def FreshLocs (h : RawHeap) :=
  ∀ i l, h.staticLocs.lookup i = some l → l < h.nextLoc ∧
    ∀ j, h.staticLocs.lookup j = some l → i = j

private theorem reserve {start} (fresh : FreshLocs h)
    (run : RawHeap.reserve ww h start ss = some h') : FreshLocs h' := by
  induction ss generalizing h start with
  | nil => cases run; exact fresh
  | cons st ss ih =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    apply ih _ run
    intro i l hit
    dsimp only at hit ⊢
    rw [List.lookup_cons] at hit
    split at hit
    · rename_i eq
      cases hit
      refine ⟨Nat.lt_succ_self _,?_⟩
      intro j get
      rw [List.lookup_cons] at get
      split at get
      · exact (Nat.beq_eq.mp eq).trans (Nat.beq_eq.mp (by assumption)).symm
      exact False.elim (Nat.lt_irrefl _ (fresh j _ get).1)
    refine ⟨Nat.lt_succ_of_lt (fresh _ _ hit).1,?_⟩
    intro j get
    rw [List.lookup_cons] at get
    split at get
    · cases get; exact False.elim (Nat.lt_irrefl _ (fresh _ _ hit).1)
    exact (fresh _ _ hit).2 _ get

private theorem install (fresh : FreshLocs h)
    (run : RawHeap.install ww h ss = some h') : FreshLocs h' := by
  induction ss generalizing h with
  | nil => cases run; exact fresh
  | cons st ss ih =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    refine ih ?_ run
    exact fresh

theorem fresh {code start} (run : RawHeap.initStaticHeap p code start = some h) :
    FreshLocs h := by
  unfold RawHeap.initStaticHeap at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  cases run
  rename_i _ hit _
  obtain ⟨_,res,inst⟩ := option_bind_some hit
  exact install (reserve (h := {codeAddrs := code}) (fun _ _ h => nomatch h) res) inst

private theorem labels {base} (fresh : FreshLocs h) (idx : index p = some env)
    (ins : Installed p.wordWidth h.staticLocs base ss m) (sub : ∀ a ∈ ss, a ∈ p.statics)
    (mem : st ∈ p.statics) (loc : h.staticLocs.lookup st.id = some l) :
    (∃ ds, RelocTags p.wordWidth h.staticLocs (st.bytes.map .raw) st.relocs ds ∧ (Book m []).range l 0 ds) ∨
    (st ∉ ss ∧ ∀ j, m.find? (l,j) = base.find? (l,j)) := by
  have uniq {a : StaticDecl} (ma : a ∈ p.statics) (eq : a.id = st.id) : a = st := by
    have get (t : StaticDecl) (mt : t ∈ p.statics) : env.constants.get t.id = some t :=
      (Table.make_get_mem (index_sound idx).statics _ _).mpr
        (by
          suffices ∀ xs : List StaticDecl, t ∈ xs → (t.id,t) ∈ xs.map (fun z => (z.id,z)) from
            this _ mt
          intro xs hit
          induction hit with
          | head => exact .head _
          | tail _ _ ih => exact .tail _ ih)
    have ga := get a ma
    rw [eq,get st mem] at ga
    exact (Option.some.inj ga).symm
  induction ins with
  | nil => exact .inr ⟨(fun h => nomatch h),fun _ => rfl⟩
  | @cons a ss n out k ds base get tags _ ih =>
    rcases ih (fun _ m => sub _ (.tail _ m)) with done | ⟨no,same⟩
    · exact .inl done
    by_cases eq : k = l
    · subst k
      cases uniq (sub _ (.head _)) ((fresh _ _ get).2 _ loc)
      left
      refine ⟨_,tags,?_⟩
      intro i d hit
      exact (same _).trans ((inside (o := 0) i (List.getElem?_eq_some_iff.mp hit).1).trans hit)
    right
    refine ⟨fun hm => ?_,fun j => (same _).trans ?_⟩
    · rcases List.mem_cons.mp hm with rfl | m
      · exact eq (Option.some.inj (get.symm.trans loc))
      exact no m
    change (put (Placement.Provenance.wipe base k n) k 0 ds).find? (l,j) = _
    rw [outside (.inl (Ne.symm eq)),Placement.Provenance.wiped,ite_eq_right (fun x => eq x.1.symm)]

private theorem relocSize (r : StaticReloc) (addr : Nat) :
    (relocation ww locs r addr).length = ww.byteWidth := by
  cases r
  · rw [relocation,List.length_map,encodeBytesNat_length]
  rw [relocation,pointer,List.length_map,List.length_range]

private theorem patched {off : Nat} (le : off+ww.byteWidth ≤ ds.length) (len : es.length = ww.byteWidth) :
    (ds.take off ++ es ++ ds.drop (off+ww.byteWidth)).length = ds.length := by
  rw [List.length_append,List.length_append,len,List.length_take_of_le
    (Nat.le_trans (Nat.le_add_right _ _) le),List.length_drop,Nat.add_sub_of_le le]

private theorem untouched {i n rels used bytes}
    (tags : RelocTags ww locs ds rels es) (run : Static.Relocated ww h bs used rels bytes)
    (len : ds.length = bs.length)
    (sep : ∀ r ∈ rels, i+n ≤ atReloc r ∨ atReloc r+ww.byteWidth ≤ i) :
    (es.drop i).take n = (ds.drop i).take n := by
  induction tags generalizing bs used with
  | nil => rfl
  | @cons r rs addr ds es _ ih =>
    cases run with
    | @cons _ _ _ _ _ num _ hit bound _ rest =>
      cases (Static.resolve_off hit).symm
      have le := Nat.le_trans bound (Nat.le_of_eq len.symm)
      have size := List.length_take_of_le (l := ds) (Nat.le_trans (Nat.le_add_right _ _) le)
      rw [ih rest (by rw [patched le (relocSize r addr),List.length_append,List.length_append,
        encodeBytesNat_length,List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) bound),
        List.length_drop,Nat.add_sub_of_le bound,len]) (fun _ m => sep _ (.tail _ m))]
      rcases sep r (.head _) with lo | hi
      · rw [List.take_drop,List.append_assoc,Verify.Static.prefix_take _ (by rw [size]; exact lo),
          List.take_take,Nat.min_eq_left lo,← List.take_drop]
      have plen : (ds.take (atReloc r) ++ relocation ww locs r addr).length = atReloc r + ww.byteWidth := by
        rw [List.length_append,size,relocSize]
      rw [Verify.Static.suffix_drop _ (Nat.le_trans (Nat.le_of_eq plen) hi),plen,
        List.drop_drop,Nat.add_sub_of_le hi]

private theorem written {r rels used bytes}
    (tags : RelocTags ww locs ds rels es) (run : Static.Relocated ww h bs used rels bytes)
    (len : ds.length = bs.length) (mem : r ∈ rels) :
    ∃ addr, (es.drop (atReloc r)).take ww.byteWidth = relocation ww locs r addr := by
  induction tags generalizing bs used with
  | nil => cases mem
  | @cons t rs addr ds es tail ih =>
    cases run with
    | @cons _ _ _ _ _ num _ hit bound _ rest =>
      cases (Static.resolve_off hit).symm
      have le := Nat.le_trans bound (Nat.le_of_eq len.symm)
      have size := List.length_take_of_le (l := ds) (Nat.le_trans (Nat.le_add_right _ _) le)
      have same : (ds.take (atReloc t) ++ relocation ww locs t addr ++ ds.drop (atReloc t+ww.byteWidth)).length =
          (bs.take (atReloc t) ++ encodeBytesNat ww.byteWidth num ++ bs.drop (atReloc t+ww.byteWidth)).length := by
        rw [patched le (relocSize t addr),List.length_append,List.length_append,
          encodeBytesNat_length,List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) bound),
          List.length_drop,Nat.add_sub_of_le bound,len]
      rcases List.mem_cons.mp mem with rfl | m
      · refine ⟨addr,Eq.trans (untouched tail rest same ?_) ?_⟩
        · suffices ∀ {xs init buf out}, Static.Relocated ww h buf init xs out → atReloc r ∈ init →
              ∀ z ∈ xs, atReloc r+ww.byteWidth ≤ atReloc z ∨ atReloc z+ww.byteWidth ≤ atReloc r from this rest (.head _)
          intro xs init buf out walk
          induction walk with
          | nil => exact fun _ _ m => nomatch m
          | cons hit _ apart _ ind =>
            intro known z mz
            rcases List.mem_cons.mp mz with rfl | mt
            · rw [Static.resolve_off hit]; exact apart _ known
            exact ind (.tail _ known) z mt
        rw [List.append_assoc,Verify.Static.suffix_drop _ (Nat.le_of_eq size),size,
          Nat.sub_self,List.drop_zero,← relocSize (locs := locs) r addr,List.take_left]
      exact ih rest same m

private structure Image (p : Prog) (env : Env) (h : RawHeap) (m : ByteMap)
    (st : StaticDecl) (l al stride : Nat) (rs : Table StaticReloc) (b : AllocBlock)
    (bs : List UInt8) (ds : List ByteVal) : Prop where
  idx : index p = some env
  sc : schemaOK env = true
  pk : packsOK env = true
  wf : h.wellFormed p.wordWidth = true
  real : RealizesHeap p.wordWidth h m
  check : Static.Checked env st al stride rs
  block : Static.Block p.wordWidth h st l b bs
  tags : RelocTags p.wordWidth h.staticLocs (st.bytes.map .raw) st.relocs ds
  book : (Book m []).range l 0 ds
  slots : ∀ off k ps reps, Static.Site env ⟨st.bytes.toArray,rs⟩ st stride off (.pack k ps reps) →
    ∀ (j : Nat) r, reps[j]? = some r → StaticSlotTag p.wordWidth st rs (off+j*p.wordWidth.byteWidth) r

namespace Image
variable (im : Image p env h m st l al stride rs b bs ds)
include im

private theorem size : (Static.resolved st.elemTy).byteSize? p.wordWidth p.schema = some stride := by
  rw [← index_sizeOfElem im.idx]
  have same : env.sizeOfElem (Static.resolved st.elemTy) = env.sizeOfElem st.elemTy := by
    cases st.elemTy <;> rfl
  exact same.trans im.check.size

private theorem slice {n} : (Book m []).range l o ((ds.drop o).take n) := by
  intro i d get
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_take] at lt
  rw [List.getElem?_take_of_lt (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _)),List.getElem?_drop] at get
  have hit := im.book _ _ get
  rw [Nat.zero_add] at hit
  exact hit

private theorem plain {n} (le : o+n ≤ st.bytes.length) (zero : Static.mass p.wordWidth st.relocs o n = 0) :
    PlainAt (Book m []) h l o n := by
  refine ⟨_,im.block.read im.wf le,?_⟩
  cases n with
  | zero => rw [List.take_zero,List.map_nil]; exact fun _ _ h => nomatch h
  | succ n =>
    have sep := Static.mass_clear (Nat.zero_lt_succ n) zero
    have eq := untouched im.tags im.block.image (List.length_map _) sep
    rw [← List.map_drop,← List.map_take,← im.block.image.untouched sep] at eq
    rw [← eq]
    exact im.slice

private theorem code {fid} (get : rs.get o = some (.fnPtr o fid)) :
    PlainAt (Book m []) h l o p.wordWidth.byteWidth := by
  have sameProg := (index_sound im.idx).prog
  subst p
  let p := env.toProg
  have mem := (im.check.reloc get).1
  obtain ⟨a,eq⟩ := written im.tags im.block.image (List.length_map _) mem
  change (ds.drop o).take p.wordWidth.byteWidth = (encodeBytesNat p.wordWidth.byteWidth a).map .raw at eq
  have rd := im.block.read im.wf (im.check.offsets _ mem).2
  change h.readBytes l o p.wordWidth.byteWidth = some ((bs.drop o).take p.wordWidth.byteWidth) at rd
  refine ⟨_,rd,?_⟩
  have tags := im.slice (n := p.wordWidth.byteWidth) (o := o)
  rw [eq] at tags
  intro i d hit
  rw [List.getElem?_map] at hit
  cases x : ((bs.drop o).take p.wordWidth.byteWidth)[i]? <;> rw [x] at hit <;> try contradiction
  cases hit
  have lt := (List.getElem?_eq_some_iff.mp x).1
  rw [readSize rd] at lt
  have atI := List.getElem?_eq_getElem (l := encodeBytesNat p.wordWidth.byteWidth a)
    (show i < _ by rw [encodeBytesNat_length]; exact lt)
  have real := im.real l (o+i)
  have key := tags i _ (by rw [List.getElem?_map,atI]; rfl)
  change m.find? _ = _ at key
  rw [key,Placement.Provenance.readCell rd i lt,x] at real
  cases real with
  | some rel => cases rel; exact key

/-- Recover the exact logical pointer by decoding the relocated word and
the entry's slot with the same representation. This also covers null niches. -/
private theorem pointerSlot {id k rep x w} (get : rs.get o = some (.staticPtr o id k))
    (hr : rep = SlotRep.ptr ∨ rep = .optPtr)
    (live : Slots.Live h [x]) (slot : h.slotWord p.wordWidth rep x = some w)
    (enc : encodeWidth p.wordWidth.intWidth w = (bs.drop o).take p.wordWidth.byteWidth) :
    (Book m []).range l o (slotData p.wordWidth [rep] [x]) := by
  have sameProg := (index_sound im.idx).prog
  subst p
  let p := env.toProg
  obtain ⟨_,eq⟩ := written im.tags im.block.image (List.length_map _) (im.check.reloc get).1
  obtain ⟨_,run,_,bytes⟩ := Verify.Static.loaded im.check im.block im.wf get
  obtain ⟨loc,look,run⟩ := option_bind_some run
  obtain ⟨blk,hit,run⟩ := option_bind_some run
  obtain ⟨_,guarded,out⟩ := option_bind_some run
  cases out
  have guardOk : (blk.isStatic && blk.alive && k < blk.size &&
      blk.baseAddr + k < p.wordWidth.maxAddr) = true := by
    unfold guard at guarded
    split at guarded <;> first | assumption | contradiction
  obtain ⟨pair,small⟩ := Bool.and_eq_true_iff.mp guardOk
  obtain ⟨both,lt⟩ := Bool.and_eq_true_iff.mp pair
  have pos := (block_geometry im.wf hit).2.1
  have ptr : h.ptrWord p.wordWidth loc k = some (UInt64.ofNat (blk.baseAddr + k)) := by
    rw [RawHeap.ptrWord,hit]
    dsimp only [Option.bind,Bind.bind]
    rw [lt,decide_eq_true pos,small]; rfl
  have one {r v w} (e : h.slotWord p.wordWidth r v = some w) :
      h.slotBytes p.wordWidth [r] [v] = some (encodeWidth p.wordWidth.intWidth w) := by
    rw [RawHeap.slotBytes,e,Option.bind_eq_bind,Option.bind_some,RawHeap.slotBytes]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [List.append_nil]; rfl
  have data := one slot
  rw [enc] at data
  have other := one (v := .ptr loc k) (r := rep)
    (show h.slotWord p.wordWidth rep (.ptr loc k) = some (UInt64.ofNat (blk.baseAddr + k)) by
      rcases hr with rfl | rfl <;> exact ptr)
  rw [bytes] at other
  have valid : Slots.Live h [.ptr loc k] := by
    intro l' k' mem
    cases List.mem_singleton.mp mem
    exact ⟨_,hit,(Bool.and_eq_true_iff.mp both).2,of_decide_eq_true lt⟩
  cases (List.cons.inj (Option.some.inj ((Slots.decode im.wf live data).symm.trans
    (Slots.decode im.wf valid other)))).1
  change (ds.drop o).take p.wordWidth.byteWidth = pointer p.wordWidth (.ptr ((h.staticLocs.lookup id).getD 0) k) at eq
  rw [look] at eq
  have tags := im.slice (n := p.wordWidth.byteWidth) (o := o)
  rw [eq] at tags
  rw [slotData,show slotData p.wordWidth [] [] = [] from rfl,List.append_nil]
  rcases hr with rfl | rfl <;> exact tags

private theorem slotTags {rep x w} (checked : StaticSlotTag p.wordWidth st rs o rep)
    (live : Slots.Live h [x]) (slot : h.slotWord p.wordWidth rep x = some w)
    (enc : encodeWidth p.wordWidth.intWidth w = (bs.drop o).take p.wordWidth.byteWidth) (le : o+p.wordWidth.byteWidth ≤ st.bytes.length) :
    (Book m []).range l o (slotData p.wordWidth [rep] [x]) := by
  have word (rd : PlainAt (Book m []) h l o p.wordWidth.byteWidth) (v : UInt64) (eq : x = .word v) :
      (Book m []).range l o (slotData p.wordWidth [rep] [x]) := by
    subst x
    obtain ⟨_,read,tags⟩ := rd
    cases read.symm.trans (im.block.read im.wf le)
    rw [← enc] at tags
    rw [slotData,show slotData p.wordWidth [] [] = [] from rfl,List.append_nil]
    cases rep <;> rw [RawHeap.slotWord] at slot <;> try cases slot
    all_goals split at slot <;> cases slot <;> exact tags
  cases rep with
  | ptr =>
    obtain ⟨_,_,get⟩ := checked
    exact im.pointerSlot get (.inl rfl) live slot enc
  | word =>
    cases x <;> try cases slot
    apply word _ _ rfl
    rcases checked with zero | ⟨_,get⟩
    · exact im.plain le zero
    exact im.code get
  | optPtr =>
    rcases checked with ⟨_,_,get⟩ | ⟨zero,nil⟩
    · exact im.pointerSlot get (.inr rfl) live slot enc
    cases x with
    | word => exact word (im.plain le zero) _ rfl
    | ptr loc off =>
      have nz := Placement.ByteTagWf.ptrNonzero
        (show h.slotBytes p.wordWidth [.ptr] [.ptr loc off] = some (encodeWidth p.wordWidth.intWidth w) from by
          rw [RawHeap.slotBytes,show h.slotWord p.wordWidth .ptr (.ptr loc off) = some w from slot,
            Option.bind_eq_bind,Option.bind_some,RawHeap.slotBytes]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [List.append_nil]; rfl)
      exact False.elim (nz (by rw [enc,Static.clear_bytes (rs := rs) im.block le p.wordWidth.byteWidth_pos zero,nil]))
    | _ => cases slot

private theorem packTags {reps : List SlotRep}
    (checked : ∀ (j : Nat) r, reps[j]? = some r → StaticSlotTag p.wordWidth st rs (o+j*p.wordWidth.byteWidth) r)
    (live : Slots.Live h vs)
    (enc : h.slotBytes p.wordWidth reps vs = some ((bs.drop o).take (reps.length*p.wordWidth.byteWidth)))
    (le : o+reps.length*p.wordWidth.byteWidth ≤ st.bytes.length) : (Book m []).range l o (slotData p.wordWidth reps vs) := by
  induction reps generalizing o vs with
  | nil => cases vs <;> exact fun _ _ h => nomatch h
  | cons r reps ih =>
    cases vs with
    | nil => cases enc
    | cons x vs =>
      obtain ⟨w,word,rest⟩ := option_bind_some enc
      obtain ⟨bytes,tail,eq⟩ := option_bind_some rest
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm (reps.length*p.wordWidth.byteWidth) p.wordWidth.byteWidth,← Nat.add_assoc] at le
      have bound := Nat.le_trans (Nat.le_add_right _ _) le
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm (reps.length*p.wordWidth.byteWidth) p.wordWidth.byteWidth,
        Verify.Static.take_sum,List.drop_drop] at eq
      have len : (encodeWidth p.wordWidth.intWidth w).length = ((bs.drop o).take p.wordWidth.byteWidth).length := by
        rw [encodeWidth_length, List.length_take_of_le (Nat.le_trans (Nat.le_sub_of_add_le' bound)
          (by rw [List.length_drop,im.block.image.length]; exact Nat.le_refl _))]
        rfl
      have same := Option.some.inj eq
      have hd := im.slotTags (o := o) (by simpa only [Nat.zero_mul,Nat.add_zero] using checked 0 r rfl)
        (fun _ _ m => live _ _ (by cases m with
          | head => exact .head _
          | tail _ no => cases no)) word (List.append_inj_left same len) bound
      rw [List.append_inj_right same len] at tail
      have tl := ih (o := o+p.wordWidth.byteWidth) (by
        intro j t get
        have z := checked (j+1) t get
        rw [Nat.succ_mul,Nat.add_comm (j*p.wordWidth.byteWidth),← Nat.add_assoc] at z
        exact z) (fun _ _ m => live _ _ (.tail _ m)) tail le
      have sz : (slot p.wordWidth r x).length = p.wordWidth.byteWidth := by
        cases p.wordWidth <;> cases r <;> cases x <;> rfl
      rw [slotData,show slotData p.wordWidth [] [] = [] from rfl,List.append_nil] at hd
      rw [slotData]
      intro j d hit
      by_cases lt : j < (slot p.wordWidth r x).length
      · rw [List.getElem?_append_left lt] at hit
        exact hd _ _ hit
      have ge := Nat.le_of_not_lt lt
      rw [List.getElem?_append_right ge] at hit
      have res := tl _ _ hit
      rw [← sz,Nat.add_assoc,Nat.add_sub_of_le ge] at res
      exact res

omit im in
private theorem podZero {img : Verify.Image} {t : ElemTy DeclPool} {fuel used}
    (idx : index p = some env) (pod : t.isPod p.schema = true)
    (run : staticElement env img fuel o t = some used) : used = 0 := by
  unfold ElemTy.isPod at pod
  generalize p.schema.length = depth at pod
  induction depth generalizing fuel t o used with
  | zero =>
    cases t <;> try cases pod
    cases fuel <;> cases run <;> rfl
  | succ depth ih =>
    cases t with
    | bits => cases fuel <;> cases run <;> rfl
    | pack => cases pod
    | data k ps =>
      cases fuel with
      | zero => cases run
      | succ fuel =>
        rw [staticElement] at run
        obtain ⟨cl,get,rest⟩ := option_bind_some run
        obtain ⟨arm,sel,fields⟩ := option_bind_some rest
        change (p.schema.lookup? k).any _ = true at pod
        rw [← index_layouts idx,get,Option.any_some] at pod
        have good := (Placement.Slots.allTrue).mp ((Bool.and_eq_true _ _).mp pod).2 arm
          (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
        have child (f : FieldLayout) (mem : f ∈ arm.fields) (v)
            (check : staticElement env img fuel (o+f.off) (Static.fieldTy ps f) = some v) : v = 0 := by
          refine ih check ?_
          have hd := (Placement.Slots.allTrue).mp good f mem
          unfold Static.fieldTy
          cases eq : f.ty <;> rw [eq] at hd <;> cases depth <;> exact hd
        clear good
        generalize arm.fields = fs at fields child
        induction fs with
        | nil => cases fields; rfl
        | cons f fs rest =>
          rw [List.foldlM_cons] at fields
          obtain ⟨_,head,tail⟩ := option_bind_some fields
          obtain ⟨_,atF,out⟩ := option_bind_some head
          cases out
          rw [child _ (.head _) _ atF] at tail
          exact rest tail (fun _ m => child _ (.tail _ m))

private theorem pod {k ps qs cl}
    (site : Static.Site env ⟨st.bytes.toArray,rs⟩ st stride o (.data k ps))
    (get : env.layouts.get k = some cl) (le : o+cl.byteSize ≤ st.bytes.length)
    (ok : (ElemTy.data k (qs : List Nat)).isPod p.schema = true) :
    PlainAt (Book m []) h l o cl.byteSize := by
  obtain ⟨_,_,_,_,sz,run,eq⟩ := Placement.staticUse im.idx im.sc im.pk im.check site
  have sameProg := (index_sound im.idx).prog
  subst p
  let p := env.toProg
  rw [Env.sizeOfElem,get] at sz
  cases sz
  rw [podZero im.idx (by exact ok) run] at eq
  exact im.plain le (eq.symm.trans (Nat.zero_mul _))

private theorem disc {k ps cl a}
    (site : Static.Site env ⟨st.bytes.toArray,rs⟩ st stride o (.data k ps))
    (get : env.layouts.get k = some cl) (le : o+cl.byteSize ≤ st.bytes.length)
    (sel : listGet cl.arms (Static.selected p.wordWidth ⟨st.bytes.toArray,rs⟩ o cl.disc) = some a) :
    let d := discRange p.wordWidth cl.disc (Static.selected p.wordWidth ⟨st.bytes.toArray,rs⟩ o cl.disc)
    0 < d.2 → PlainAt (Book m []) h l (o+d.1) d.2 := by
  have sameProg := (index_sound im.idx).prog
  subst p
  let p := env.toProg
  cases site.accounted im.idx im.sc im.pk im.check with
  | data decl _ mass _ =>
    cases decl.symm.trans get
    intro d pos
    have same : discRange p.wordWidth cl.disc 0 = d := by
      unfold d at pos ⊢
      generalize Static.selected p.wordWidth _ _ _ = j at pos ⊢
      cases hd : cl.disc <;> try rfl
      rw [hd,discRange] at pos
      split at pos
      · rename_i eq; rw [Nat.beq_eq.mp eq]
      cases pos
    have has := (List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans sel)).1
    have bound := (Verify.Static.disc_bound (Static.layout_of_get im.idx im.sc get)
      (show discRange p.wordWidth cl.disc 0 = (d.1,d.2) from same) (Nat.ne_of_gt pos) (Nat.lt_of_le_of_lt (Nat.zero_le _) has)).1
    exact im.plain (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left bound _) le) mass

end Image

private def Entries (p : Prog) (h : RawHeap) (log : PackLog) (e : PackEntry) :=
  ∃ pd a, Static.StaticPackOk p h e pd a ∧ EntrySat p h log e pd a

private def Ranges (p : Prog) (h : RawHeap) (log : PackLog) :=
  ∀ st ∈ p.statics, ∃ l, h.staticLocs.lookup st.id = some l ∧
    Static.RangeOk p h log ⟨l,0,st.bytes.length⟩ (Static.resolved st.elemTy)

private theorem checkedPayload {pd a} (ok : Static.StaticPackOk p h e pd a) :
    ∀ j t x, listGet (a.valTypes.map (ValTy.mapPool e.ref)) j = some t →
      listGet e.slotVals j = some x → Static.StaticSlotOk p h e.armInst t x := by
  intro j t x ht hx
  rw [listGet_eq,List.getElem?_map] at ht
  cases g : a.valTypes[j]? <;> rw [g] at ht <;> cases ht
  exact ok.2.2 _ _ _ ((listGet_eq ..).trans g) hx

private theorem slotLive {reps bytes} (wf : h.wellFormed p.wordWidth = true)
    (sat : PayloadSat p h log i ts vs)
    (ok : ∀ j t x, listGet ts j = some t → listGet vs j = some x → Static.StaticSlotOk p h i t x)
    (enc : h.slotBytes p.wordWidth reps vs = some bytes) : Slots.Live h vs := by
  induction sat generalizing reps bytes with
  | nil => exact fun _ _ m => nomatch m
  | pad _ ih =>
    cases reps with
    | nil => cases enc
    | cons =>
      obtain ⟨_,_,rest⟩ := option_bind_some enc
      obtain ⟨_,tail,_⟩ := option_bind_some rest
      intro loc k mem
      cases mem with
      | tail _ m => exact ih (fun _ _ _ h => nomatch h) tail _ _ m
  | @cons t ts x xs sat _ ih =>
    cases reps with
    | nil => cases enc
    | cons rep reps =>
      obtain ⟨w,word,rest⟩ := option_bind_some enc
      obtain ⟨_,tail,_⟩ := option_bind_some rest
      intro loc k mem
      rcases List.mem_cons.mp mem with rfl | m
      · have checked := ok 0 t _ rfl rfl
        cases t <;> try exact False.elim sat
        case bits b => cases b <;> cases sat
        case closure => cases checked
        case packSlot => cases checked
        case ptr ty owner _ _ =>
          cases owner with
          | cell => cases checked
          | pool pr dep =>
            cases pr <;> cases dep <;> try exact False.elim checked
            obtain ⟨blk,_,_,_,get,static,_⟩ := sat
            have ptr : h.ptrWord p.wordWidth loc k = some w := by cases rep <;> first | exact word | cases word
            rw [RawHeap.ptrWord,get,Option.bind_eq_bind,Option.bind_some] at ptr
            obtain ⟨_,gd,_⟩ := option_bind_some ptr
            unfold guard at gd
            split at gd <;> try contradiction
            rename_i yes
            exact ⟨_,get,(block_geometry wf get).2.2.2 static,
              of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1⟩
      exact ih (fun j => ok (j+1)) tail _ _ m

private theorem sliceRange {lo hi n} (all : Ranges p h log)
    (mem : st ∈ p.statics) (loc : h.staticLocs.lookup st.id = some l)
    (sz : (Static.resolved st.elemTy).byteSize? p.wordWidth p.schema = some n)
    (first : lo % n = 0) (last : (hi-lo) % n = 0) (le : lo ≤ hi) (bound : hi ≤ st.bytes.length) :
    Static.RangeOk p h log ⟨l,lo,hi⟩ (Static.resolved st.elemTy) := by
  obtain ⟨_,get,range⟩ := all st mem
  cases get.symm.trans loc
  exact ConcInit.static_range_take sz
    (ConcInit.static_range_drop sz range lo (Nat.zero_le _) (Nat.le_trans le bound) first)
    hi le bound last

/-- The same static entry relation witnesses both greatest fixed points.
Visibility is established first, since the tag constructors also require ownership. -/
private theorem owned (idx : index p = some env) (stOk : p.statics.all (staticOK env) = true)
    (wf : h.wellFormed p.wordWidth = true) (installed : h.staticsOk p = true)
    (all : Ranges p h log) (en : Entries p h log e) (v : View) :
    OwnedEntry p {raw := h} .empty .empty log v e := by
  refine ⟨fun _ => Entries p h log,?_,en⟩
  intro w entry ⟨pd,a,sp,sat⟩
  refine ⟨pd,a,sat.toConc,?_⟩
  intro j t x gt gx
  have ok := sp.2.2 _ _ _ gt gx
  cases ht : t.mapPool entry.ref <;> rw [ht] at ok <;> try exact False.elim ok
  all_goals
    try exact ⟨trivial,(fun _ _ _ _ h => nomatch h),(fun _ _ _ _ _ _ h => nomatch h)⟩
  rename_i ty owner lo hi
  cases owner with
  | cell => cases ok
  | pool pr dep =>
    cases pr <;> cases dep <;> cases x <;> try exact False.elim ok
    rename_i loc off
    obtain ⟨target,stop,stride,mem,hit,left,right,rfl,sz,_,first,last,bound⟩ := ok
    obtain ⟨_,blk,_,bl⟩ := Static.block installed mem
    cases bl.loc.symm.trans hit
    have le : off ≤ stop := by
      obtain ⟨_,_,vs,_⟩ := sat.payload
      rw [listGet_eq] at gt gx
      have value := payload_at vs gx
      rw [List.getElem?_map,gt,Option.map_some,ht] at value
      obtain ⟨_,_,_,_,_,_,a,b,le,_⟩ := value
      cases left.symm.trans a
      cases right.symm.trans b
      exact le
    have range := sliceRange all mem hit sz first last le bound
    obtain ⟨_,_,_,ch⟩ := staticOK_inv ((Placement.Slots.allTrue).mp stOk _ mem)
    have copy : target.elemTy.isCopy p.schema p.packs = true := by
      rw [← (index_sound idx).prog]; exact ch.copy
    refine ⟨⟨0,stop,Static.resolved target.elemTy,rfl,left,right,
      ConcInit.resolve_all_static _,fun _ => ⟨⟨blk,bl.get,
        fun _ => (block_geometry wf bl.get).2.2.2 bl.static,le,bl.size.symm ▸ bound,
        fun _ => bl.static,fun _ bad => nomatch bad⟩,
        fun _ => ⟨(ElemTy.isCopy_mapPool _ _ _ target.elemTy).trans copy,
          ConcInit.static_range_to_vis range (fun _ _ _ s a => ⟨_,_,s,a⟩),
          ConcInit.static_range_visible w⟩,
        fun _ bad => nomatch bad⟩⟩,(fun _ _ _ _ h => nomatch h),(fun _ _ _ _ _ _ h => nomatch h)⟩

private abbrev SeedRange (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap) :=
  TagRangeWith p s g m (fun _ => Entries p s.heap.raw g.log) 0 0 .empty false (PoolByteIn s.heap.raw g.pools 0)

private def AtSite (env : Env) (st : StaticDecl) (stride : Nat) (rs : Table StaticReloc)
    (o : Nat) (u : ElemTy Nat) :=
  ∃ ty n, Static.Site env ⟨st.bytes.toArray,rs⟩ st stride o ty ∧ Static.resolved ty = u ∧
    env.sizeOfElem ty = some n ∧ o+n ≤ st.bytes.length

/-- Revisit the selected layout tree with its checked static sites. The
site supplies relocation accounting and the log supplies the payload. -/
private theorem Image.elem
    (im : Image p env s.heap.raw m st l al stride rs b bs ds)
    (own : ∀ en, Entries p s.heap.raw g.log en → OwnedEntry p s.heap g.pools g.atoms g.log .empty en)
    (elem : Static.ElemOk p s.heap.raw g.log l o u) (site : AtSite env st stride rs o u) :
    TagElemWith p s g m (fun _ => Entries p s.heap.raw g.log) 0 0 .empty false
      (PoolByteIn s.heap.raw g.pools 0) l o u .empty := by
  have sameProg := (index_sound im.idx).prog
  subst p
  let p := env.toProg
  let R := fun (_ : View) => Entries p s.heap.raw g.log
  let cover := PoolByteIn s.heap.raw g.pools 0
  have cov (i) : cover l i := .inl ⟨rfl,_,im.block.get,im.block.static⟩
  refine Static.ElemOk.rec
    (motive_1 := fun o u _ => AtSite env st stride rs o u →
      TagElemWith p s g m R 0 0 .empty false cover l o u .empty)
    (motive_2 := fun o ps fs _ =>
      (∀ f ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        AtSite env st stride rs (o+f.off) u) →
      TagFieldsWith p s g m R 0 0 .empty false cover l o ps fs .empty)
    ?_ ?_ ?_ (fun _ => .nil) ?_ elem site
  · intro o rep a xs _ atS
    obtain ⟨ty,_,site,eq,size,le⟩ := atS
    cases ty <;> cases eq
    cases size
    exact .bits (fun i _ _ => cov i) (im.plain le (Placement.staticBits im.idx im.sc im.pk im.check site))
  · intro o k qs cl j arm decl ar disc sel _ ih atS
    obtain ⟨ty,_,site,eq,size,le⟩ := atS
    cases ty <;> cases eq
    rename_i ps
    have get := (index_layouts im.idx k).trans decl
    rw [Env.sizeOfElem,get] at size
    cases size
    have cd := site.disc im.idx im.sc im.pk im.check im.block im.wf get
      (by rw [im.block.image.length]; exact le)
    cases Option.some.inj (cd.symm.trans disc)
    refine .data decl ar (fun i _ _ => cov i) (im.pod site get le) disc sel
      (im.disc site get le sel) (ih ?_)
    intro f mem u res
    obtain ⟨n,ok,bound⟩ := Verify.Static.geomField (layout_arm (Static.layout_of_get im.idx im.sc get) sel).1 mem
    rw [List.length_map] at ar
    have same := Verify.Static.field_resolve ok ar
    refine ⟨_,n,.field site get sel mem,Option.some.inj (same.symm.trans res),?_,?_⟩
    · exact (Verify.Static.mapped_elem ok.valid ok.size).2
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left bound _) le
  · intro o j en pd a reps xs get sat sp disc count enc rd atS
    obtain ⟨ty,_,site,eq,size,le⟩ := atS
    cases ty <;> try cases eq
    rename_i k ps rs'
    obtain ⟨pid,_,repsEq⟩ := ElemTy.pack.inj eq
    subst k rs'
    cases size
    have inR : R .empty en := ⟨_,_,sp,sat⟩
    have empty := sat.cartesian sp.1
    have caps : TagCapListWith p s g m R 0 0 .empty en.armInst (en.caps a) en.innerWorld := by
      rw [PackEntry.caps,sp.2.1,empty]; exact .nil
    have factor : Factor en.innerWorld g.globalWorld := by rw [empty]; exact ⟨_,PCM.op_unit_left _⟩
    obtain ⟨_,_,pay,_⟩ := sat.payload
    have live := slotLive im.wf pay (checkedPayload sp) enc
    cases rd.symm.trans (im.block.read im.wf le)
    rw [← empty]
    exact .pack (fun i _ _ => cov i) get sat.toConc (DomPoolsAt.refl ..) (fun _ _ => rfl)
      disc count enc rd (im.packTags (im.slots _ _ _ _ site) live enc le) factor (own _ inR) inR caps
  intro o ps f fs u res _ _ hd tl sites
  exact .cons res (hd (sites f (.head _) u res)) (tl (fun _ m => sites _ (.tail _ m)))
    (PCM.op_unit_left _)

private theorem Image.range {lo hi}
    (im : Image p env s.heap.raw m st l al stride rs b bs ds)
    (own : ∀ en, Entries p s.heap.raw g.log en → OwnedEntry p s.heap g.pools g.atoms g.log .empty en)
    (ok : Static.RangeOk p s.heap.raw g.log ⟨l,lo,hi⟩ (Static.resolved st.elemTy))
    (align : lo % stride = 0) (bound : hi ≤ st.bytes.length) :
    SeedRange p s g m ⟨l,lo,hi⟩ (Static.resolved st.elemTy) .empty := by
  have size := im.size
  have ordered {r u} (a : Static.RangeOk p s.heap.raw g.log r u) : r.lo ≤ r.hi := by
    induction a with
    | nil => exact Nat.le_refl _
    | cons _ _ _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih
  generalize eq : (⟨l,lo,hi⟩ : ByteRange) = r at ok ⊢
  generalize ty : Static.resolved st.elemTy = u at ok ⊢
  induction ok generalizing lo with
  | nil => exact .nil
  | @cons loc off endPos u n sz pos hd tl ih =>
    cases eq
    subst u
    cases size.symm.trans sz
    have le : off+stride ≤ st.bytes.length := Nat.le_trans (ordered tl) bound
    have mul := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero align)
    have lt : off / stride < st.bytes.length / stride := by
      apply Nat.le_div_iff_mul_le pos |>.mpr
      rw [Nat.succ_mul,mul]; exact le
    have site := Static.Site.root (e := env) (img := ⟨st.bytes.toArray,rs⟩) lt
    rw [mul] at site
    exact .cons size pos (im.elem own hd ⟨_,_,site,rfl,im.check.size,le⟩)
      (ih (lo := off+stride) (by rw [Nat.add_mod,align,Nat.mod_self]; exact Nat.zero_mod _) rfl rfl)
      (PCM.op_unit_left _)

private def Traced (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap) :=
  ∀ st ∈ p.statics, ∀ l, s.heap.raw.staticLocs.lookup st.id = some l →
    ∀ lo hi n, (Static.resolved st.elemTy).byteSize? p.wordWidth p.schema = some n →
      lo % n = 0 → (hi-lo) % n = 0 → lo ≤ hi → hi ≤ st.bytes.length →
      SeedRange p s g m ⟨l,lo,hi⟩ (Static.resolved st.elemTy) .empty

private theorem post (heap : s.heap = {raw := s.heap.raw}) (traced : Traced p s g m)
    (w : View) (entry : Entries p s.heap.raw g.log e) :
    EntryValStep p s g m (fun _ => Entries p s.heap.raw g.log) w e := by
  obtain ⟨pd,a,sp,sat⟩ := entry
  refine ⟨_,_,sat.decl,sat.arm,?_⟩
  have tags := checkedPayload sp
  obtain ⟨_,_,pay,_⟩ := sat.payload
  generalize a.valTypes.map (ValTy.mapPool e.ref) = ts at tags pay ⊢
  generalize e.slotVals = vs at tags pay ⊢
  induction pay with
  | nil => exact .nil
  | pad _ ih => exact .pad (ih (fun _ _ _ h => nomatch h))
  | @cons t ts x xs value _ ih =>
    refine .cons ?_ (ih (fun j => tags (j+1)))
    have ok := tags 0 _ _ rfl rfl
    cases t <;> first | exact True.intro | exact False.elim ok | skip
    rename_i ty owner lo hi
    cases owner with
    | cell => cases ok
    | pool pr dep =>
      cases pr <;> cases dep <;> cases x <;> try exact False.elim ok
      obtain ⟨target,stop,stride,mem,hit,left,right,rfl,sz,_,first,last,bound⟩ := ok
      obtain ⟨_,_,_,_,_,_,a,b,le,_⟩ := value
      cases left.symm.trans a
      cases right.symm.trans b
      intro pid off endPos u key _ start finish res
      change some 0 = some pid at key
      cases key
      cases left.symm.trans start
      cases right.symm.trans finish
      cases Option.some.inj (res.symm.trans (ConcInit.resolve_all_static _))
      refine ⟨rfl,_,.inl ⟨rfl,rfl⟩,WorldVisible.empty _ _,?_,fun ne => False.elim (ne rfl),?_⟩
      · rw [heap]; exact ⟨fun _ _ _ => Nat.zero_le _⟩
      exact (traced target mem _ hit _ _ _ sz first last le bound).mono_view
        (View.bot _) (fun _ _ _ _ h => h)

private theorem resolved (ty : ElemTy DeclPool) :
    resolveElem (fun _ => some 0) ty = some (Static.resolved ty) := by
  have args (ps : List DeclPool) :
      ps.mapM (fun _ => some 0) = some (ps.map (fun _ => poolKey .static)) := by
    induction ps with
    | nil => rfl
    | cons _ _ ih => rw [mapM_cons,ih]; rfl
  cases ty with
  | bits => rfl
  | pack | data =>
    dsimp only [resolveElem,Static.resolved,ElemTy.mapPool]
    rw [args]; rfl

private theorem complete {code start} (ok : verifyProg p = .ok ())
    (run : RawHeap.initStaticHeap p code start = some s.heap.raw)
    (heap : s.heap = {raw := s.heap.raw}) (pools : g.pools = .empty) (atoms : g.atoms = .empty)
    (wf : s.heap.raw.wellFormed p.wordWidth = true) (installed : s.heap.raw.staticsOk p = true)
    (ranges : Ranges p s.heap.raw g.log) (real : RealizesHeap p.wordWidth s.heap.raw m)
    (tags : StaticTags p s.heap.raw (Book m z)) :
    ∀ (st : StaticDecl) l u, st ∈ p.statics → s.heap.raw.staticLocs.lookup st.id = some l →
      resolveElem (fun _ => some 0) st.elemTy = some u →
      TagRangeLive p s g m 0 0 .empty false (PoolByteIn s.heap.raw g.pools 0)
        ⟨l,0,st.bytes.length⟩ u .empty := by
  obtain ⟨env,_,idx,sc,pk,stOk,_⟩ := LambekSpec.checked_program ok
  have sameProg := (index_sound idx).prog
  subst p
  let p := env.toProg
  obtain ⟨_,idx',checks⟩ := tags.checked
  cases idx.symm.trans idx'
  obtain ⟨_,_,ins,keep⟩ := tags.installed
  have own : ∀ en, Entries p s.heap.raw g.log en → OwnedEntry p s.heap g.pools g.atoms g.log .empty en := by
    rw [pools,atoms,heap]
    exact fun _ entry => owned idx stOk wf installed ranges entry _
  have images (st) (mem : st ∈ p.statics) (l) (loc : s.heap.raw.staticLocs.lookup st.id = some l) :
      ∃ al n rs b bs ds, Image p env s.heap.raw m st l al n rs b bs ds := by
    obtain ⟨_,_,_,ch,_,_,slots⟩ := checks _ mem
    obtain ⟨_,_,_,bl⟩ := Static.block installed mem
    cases bl.loc.symm.trans loc
    rcases labels (fresh run) idx ins (fun _ h => h) mem loc with ⟨_,rel,book⟩ | ⟨bad,_⟩
    · exact ⟨_,_,_,_,_,_,idx,sc,pk,wf,real,ch,bl,rel,
        fun j d get => keep _ _ _ (book _ _ get) ⟨_,bl.get,bl.static⟩,slots⟩
    exact False.elim (bad mem)
  have traced : Traced p s g m := by
    intro st mem l loc lo hi n sz first last le bound
    obtain ⟨_,_,_,_,_,_,im⟩ := images st mem l loc
    cases sz.symm.trans im.size
    exact im.range own (sliceRange ranges mem loc sz first last le bound) first bound
  intro st l u mem loc res
  cases Option.some.inj (res.symm.trans (resolved _))
  obtain ⟨_,_,_,_,_,_,im⟩ := images st mem l loc
  have all := traced st mem _ loc 0 st.bytes.length _ im.size (Nat.zero_mod _)
    im.check.whole (Nat.zero_le _) (Nat.le_refl _)
  exact all.map_R (fun _ h => ⟨_,fun w _ => post heap traced w,h⟩)

end Seed

/-- Keep the concrete ghost produced when registering the initial statics. -/
private theorem initialValid {p f args h log i w0 w x env} {types : ProgTypes} {start code}
    (entry : InitEntryOk p f args h log i w0 w) (ctx : EntryCtx env f x)
    (main : p.lookupFunc? p.main = some f)
    (fn : p.lookupFunc? f.id = some f) {ft : FuncTypes}
    (get : types.get f.id = some ft) (trace : CheckedExpr env f ft x f.body)
    (body : ∃ z, verifyExpr env f x f.body = some z)
    (ok : verifyProg p = .ok ()) (idx : index p = some env)
    (pos : 0 < start)
    (init : RawHeap.initStaticHeap p code start = some h) (addr : CodeAddrsOk p h.codeAddrs) :
    ∃ next, Seed.Ranges p h next ∧ ConcGhost.Valid p types (initial h start f args) env (ghost f x i w next) := by
  obtain ⟨env',_,idx',sc,pk,st,_⟩ := (LambekSpec.checked_program) ok
  have keys := (ConcInit.entryKeys) idx' pk entry
  have reg : Static.Register p (Seed.Ranges p h) := by
    apply Static.Register.all
    intro decl mem
    obtain ⟨l,loc,ready⟩ := staticOK_range_ok idx' sc pk st mem entry.heap.geometry entry.heap.statics
    exact ready.map fun _ ok => ⟨l,loc,ok⟩
  obtain ⟨next,ext,hist,statics⟩ := reg log entry.history
  have cons : ViewHeap.Consistent {raw := h} p.wordWidth := by
    apply ViewHeap.initStatic_consistent (p := p) (code := code) (start := start)
    rw [ViewHeap.initStatic,init]; rfl
  have water := (ConcInit.watermark) h.blocks (Nat.zero_le start)
  refine ⟨next,statics next (packLogExt_refl _),hist.toConc,
    ⟨PCM.op_unit_right w,rfl,PCM.op_unit_right w⟩,(fun _ _ _ h => nomatch h),?_,?_⟩
  · intro l le history
    refine ⟨?_,cons,addr,history,entry.heap,?_,?_,(fun _ _ _ h => nomatch h),
      Nat.lt_of_lt_of_le pos water.1,water.2,View.refl _,View.refl _,
      (fun _ _ h => nomatch h),(fun _ _ h => nomatch h),
      fun f hit => nomatch (entry.noFeat f).symm.trans hit⟩
    · constructor
      · intro tid bound
        have ne : tid ≠ 0 := Nat.ne_of_gt bound
        exact ⟨fun _ => keys _ ((ConcInit.Future.stack) (fun e => ne (congrArg Prod.fst e))),
          keys _ ((ConcInit.Future.sync) ne),keys _ (ConcInit.Future.child)⟩
      intro tid t frame hit bound
      refine keys _ ((ConcInit.Future.stack) ?_)
      intro e
      cases e
      change (SortedMap.empty.insert 0 (mainThread f args)).find? 0 = some t at hit
      rw [SortedMap.find?_insert_same] at hit
      cases hit
      exact Nat.not_succ_le_zero _ bound
    · refine ⟨rfl,entry.staticCap,?_,fun pid ne => .inl (entry.authority pid ne),
        fun pid ne => False.elim (ne (entry.noDead pid)),
        fun pid loc off ne => False.elim (ne (entry.noTicket pid loc off)),
        fun _ _ absent => (nomatch absent),fun _ _ absent => (nomatch absent),
        fun _ _ _ absent => (nomatch absent),fun _ _ absent => nomatch absent⟩
      intro decl mem
      obtain ⟨_,loc,range⟩ := statics l le decl mem
      exact ⟨_,loc,fun _ _ => ConcInit.static_range_to_vis range
        (fun en pd a sp sat => Seed.owned idx' st entry.heap.geometry entry.heap.statics
          (statics l le) ⟨pd,a,sp,sat⟩ _)⟩
    · constructor <;> intros <;> contradiction
  · intro l le tid
    unfold ConcGhost.ThreadAt
    dsimp only [initial,ConcInit.ghost]
    by_cases hz : tid = 0
    · subst tid
      rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
      obtain ⟨thr,handles⟩ := ConcInit.first_thread (caps := fun _ => false) (start := start) entry ctx main fn get trace body
        (packLogExt_trans ext le) ((ConcInit.valid_signature) ok idx fn)
      exact .some ⟨rfl,Nat.zero_lt_succ _,thr,fun _ => ⟨handles,fun _ no => nomatch no⟩⟩
    rw [SortedMap.find?_insert_ne _ _ hz,SortedMap.find?_insert_ne _ _ hz]
    exact .none

private theorem initValid {p : Prog} {types : ProgTypes} {s : ConcState} {args code start}
    (ok : verifyProg p = .ok ())
    (init : initConcState p args code start = some s)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs)
    {f log i w0 w} (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w)
    {env x} (idx : index p = some env) (ctx : EntryCtx env f x)
    {ft : FuncTypes}
    (get : types.get f.id = some ft) (trace : CheckedExpr env f ft x f.body)
    (body : ∃ z, verifyExpr env f x f.body = some z) :
    ∃ next, Seed.Ranges p s.heap.raw next ∧ s.heap = {raw := s.heap.raw} ∧
      ConcGhost.Valid p types s env (ghost f x i w next) := by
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
    rw [(ConcInit.start_eq) ts] at init
    cases init
    obtain ⟨_,ranges,valid⟩ := initialValid entry ctx main fn get trace body ok idx pos raw addr
    exact ⟨_,ranges,rfl,valid⟩

variable {f : Func} {code : List (FuncId × PhysAddr)} {start : PhysAddr}

private theorem nullaryEntry (init : initConcState p [] code start = some s)
    (quant : f.quant = {}) (values : f.paramVals = []) (caps : f.paramCaps = []) :
    InitEntryOk p f [] s.heap.raw [] {} .empty (.stackTopPerm 0 0) := by
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨h,hs,init⟩ := option_bind_some init
  obtain ⟨_,_,out⟩ := option_bind_some init
  cases out
  have raw : RawHeap.initStaticHeap p code start = some h.raw := ViewHeap.projectRawHeap_initStatic hs
  have stat := (StateWf.initStatics raw).heap
  have absent (k : Key) (ne : k ≠ .stackTop 0 0) :
      (WorldPerm.stackTopPerm 0 0).lookup k = .empty :=
    SortedFinMap.lookup_singleton_ne ne (Perm.share .one)
  have slot (l o) := absent (.slot l o) (by intro eq; cases eq)
  refine ⟨?_,.nil,?_,?_,?_,PCM.op_unit_right _,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    fun f => absent (.feat f) (by intro eq; cases eq)⟩
  · rw [quant]
    refine ⟨?_,(fun _ m => nomatch m),fun _ m => nomatch m⟩
    intro sort v mem
    cases sort <;> cases mem
  · rw [values]; trivial
  · rw [values]; exact fun _ _ m => nomatch m
  · rw [caps]; exact .nil
  · refine ⟨stat.geometry,stat.statics,fun l o ne => False.elim (ne (slot l o)),?_,?_,?_,
      fun f => .inl (absent (.feat f) (by intro eq; cases eq))⟩
    · exact fun l ne => False.elim (ne (absent (.baseOwn l) (by intro eq; cases eq)))
    · exact fun l ne => False.elim (ne (absent (.stackFrame l) (by intro eq; cases eq)))
    exact fun r l o ne => False.elim (ne (absent (.reclaim r l o) (by intro eq; cases eq)))
  · intro l o rd
    rw [slot] at rd
    cases rd with | inl h => cases h | inr h => cases h
  · rw [caps]; exact fun _ _ m => nomatch m
  · rw [caps]; exact fun _ _ _ _ _ _ _ _ _ m => nomatch m
  · rw [caps]; exact fun _ _ _ _ m => nomatch m
  · exact fun pid ne => False.elim (ne (absent (.poolCap pid) (by intro eq; cases eq)))
  · exact .inl (absent _ (by intro eq; cases eq))
  · exact fun pid => absent _ (by intro eq; cases eq)
  exact fun pid l off => absent _ (by intro eq; cases eq)

private theorem disjoint_stack_sync :
    ∃ w, PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .sync 0) = some w ∧
      ∀ k, k ≠ .stackTop 0 0 → k ≠ .effect .sync 0 → w.lookup k = .empty := by
  have ne : Key.stackTop 0 0 ≠ .effect .sync 0 := by intro h; cases h
  have hc := WorldPerm.singleton_disjoint ne (Perm.share .one) (Perm.share .one)
  cases op : PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .sync 0) with
  | none =>
    unfold PCM.Compat at hc
    change (PCM.op (WorldPerm.stackTopPerm 0 0) (.effectPerm .sync 0)).isSome = true at hc
    rw [op] at hc
    cases hc
  | some w =>
    refine ⟨w, rfl, fun k h1 h2 => ?_⟩
    have lk := SortedFinMap.op_lookup op k
    unfold WorldPerm.stackTopPerm WorldPerm.effectPerm at lk
    rw [SortedFinMap.lookup_singleton_ne h1, SortedFinMap.lookup_singleton_ne h2,
        PCM.op_unit_left] at lk
    exact (Option.some.inj lk).symm

/-- A multi-threaded closed entry with `paramCaps = [(0, .effect .sync)]` starts with
only its main stack token and the thread-0 sync capability. -/
private theorem syncEntry (init : initConcState p [] code start = some s)
    (quant : f.quant = {}) (values : f.paramVals = [])
    (caps : f.paramCaps = [(0, .effect .sync)]) :
    ∃ w, InitEntryOk p f [] s.heap.raw [] {} (.effectPerm .sync 0) w := by
  obtain ⟨_, _, init⟩ := option_bind_some init
  obtain ⟨_, _, init⟩ := option_bind_some init
  obtain ⟨h, hs, init⟩ := option_bind_some init
  obtain ⟨_, _, out⟩ := option_bind_some init
  cases out
  have raw : RawHeap.initStaticHeap p code start = some h.raw := ViewHeap.projectRawHeap_initStatic hs
  have stat := (StateWf.initStatics raw).heap
  obtain ⟨w, join, absent⟩ := disjoint_stack_sync
  have slot (l o) := absent (.slot l o) (by intro e; cases e) (by intro e; cases e)
  refine ⟨w, ?_, .nil, ?_, ?_, ?_, join, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun f => absent (.feat f) (by intro eq; cases eq) (by intro eq; cases eq)⟩
  · rw [quant]
    refine ⟨?_, (fun _ m => nomatch m), fun _ m => nomatch m⟩
    intro sort v mem
    cases sort <;> cases mem
  · rw [values]; trivial
  · rw [values]; exact fun _ _ m => nomatch m
  · rw [caps]
    exact .cons (.flat rfl trivial trivial trivial) .nil (PCM.op_unit_right _)
  · refine ⟨stat.geometry, stat.statics, fun l o ne => False.elim (ne (slot l o)), ?_, ?_, ?_,
      fun f => .inl (absent (.feat f) (by intro eq; cases eq) (by intro eq; cases eq))⟩
    · exact fun l ne => False.elim (ne (absent (.baseOwn l) (by intro e; cases e) (by intro e; cases e)))
    · exact fun l ne => False.elim (ne (absent (.stackFrame l) (by intro e; cases e) (by intro e; cases e)))
    · exact fun r l o ne => False.elim (ne (absent (.reclaim r l o) (by intro e; cases e) (by intro e; cases e)))
  · intro l o rd
    rw [slot] at rd
    cases rd with | inl e => cases e | inr e => cases e
  · rw [caps]
    intro k c mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq; trivial
    · cases tail
  · rw [caps]
    intro k c l u d n a prev next mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · cases tail
  · rw [caps]
    intro k v fn σ mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · cases tail
  · exact fun pid ne => False.elim (ne (absent (.poolCap pid) (by intro e; cases e) (by intro e; cases e)))
  · exact .inl (absent (.poolCap 0) (by intro e; cases e) (by intro e; cases e))
  · exact fun pid => absent (.poolDead pid) (by intro e; cases e) (by intro e; cases e)
  · exact fun pid l off => absent (.reclaim pid l off) (by intro e; cases e) (by intro e; cases e)

private theorem initialCaps {raw w₀ w}
    (caps : f.paramCaps = [] ∨ f.paramCaps = [(0,.effect .sync)])
    (entry : InitEntryOk p f [] raw [] i w₀ w) :
    TagCapListLive p s g m 0 0 cur i (.stackTop 0 0 :: f.paramCaps.map Prod.snd) w := by
  have res := entry.resources
  rcases caps with nil | sync
  · rw [nil] at res ⊢
    cases res
    exact .cons (.other rfl trivial trivial trivial) .nil entry.join
  rw [sync] at res ⊢
  cases res with
  | cons hd tl op =>
    cases tl
    cases hd with
    | flat den _ _ _ =>
      exact .cons (.other rfl trivial trivial trivial)
        (.cons (.other den trivial trivial trivial) .nil op) entry.join

private theorem initPair {start' i w₀ w}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (main : p.lookupFunc? p.main = some f)
    (vals : f.paramVals = []) (caps : f.paramCaps = [] ∨ f.paramCaps = [(0,.effect .sync)])
    (left : initConcState p [] code start = some s)
    (right : initConcState p [] code start' = some t)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs)
    (entry : InitEntryOk p f [] s.heap.raw [] i w₀ w) :
    ∃ x log m, EntryCtx env f x ∧ ByteTagWf.Shared p.wordWidth s t m [] ∧
      ByteTagWf p s (ConcInit.ghost f x i w log) m [] ∧
      ConcGhost.Valid p types s env (ConcInit.ghost f x i w log) ∧
      ProvInv p types env s (ConcInit.ghost f x i w log) m [] := by
  obtain ⟨ft,x,get,ctx,_,trace,body⟩ :=
    verifyProg_entry_agrees ok col idx (List.mem_of_find?_eq_some main)
  obtain ⟨log,ranges,heap,valid⟩ := initValid ok left addr main entry idx ctx get trace body
  obtain ⟨m,shared,tags,_⟩ :=
    ByteTagWf.initPairOf (i := i) (w := w) (log := log) ok idx main ctx vals caps left right
  obtain ⟨B,real,perm,latest,owns⟩ := tags
  have static : StaticTags p s.heap.raw (Book m []) := by
    obtain ⟨base,raw,installed,bytes⟩ := perm.installed
    exact ⟨perm.checked,base,raw,installed,fun l k d hit st => real.byte l k d (bytes l k d hit st)⟩
  refine ⟨x,log,m,ctx,shared,⟨B,real,perm,latest,owns⟩,valid,shared.left,shared.first,static,?_,?_,?_,?_,
    (fun _ _ h => nomatch h),(fun _ _ h => nomatch h)⟩
  · exact Seed.complete (g := ConcInit.ghost f x i w log) ok (Placement.ByteTagWf.initHeap left).1
      heap rfl rfl entry.heap.geometry entry.heap.statics ranges shared.left static
  · intro j msg hit k covers ts
    obtain ⟨ds,d,hz,atD,hm⟩ := latest j msg hit k covers ts
    exact ⟨ds,d,real.msg _ _ hz,atD,real.byte _ _ _ hm⟩
  · intro tid tg r gh th _
    dsimp only [ConcInit.ghost] at gh
    by_cases zero : tid = 0
    · subst tid
      rw [SortedMap.find?_insert_same] at gh
      cases gh
      obtain ⟨_,_,_,regs,_,_,_,k,order⟩ := (ConcInit.entry_context) ctx
      rw [vals] at regs
      obtain ⟨_,_,left⟩ := option_bind_some left
      obtain ⟨_,hit,left⟩ := option_bind_some left
      cases main.symm.trans hit
      obtain ⟨_,_,left⟩ := option_bind_some left
      obtain ⟨_,startT,left⟩ := option_bind_some left
      rw [(ConcInit.start_eq) startT] at left
      cases left
      dsimp only at th
      rw [SortedMap.find?_insert_same] at th
      cases th
      refine ⟨?_,(fun _ _ _ hit => nomatch regs _ _ hit),True.intro,RetRefines.refl p (RetSpec.ofFunc f i)⟩
      apply TagCapListWith.of_perm _ ((ConcInit.perms) order.symm)
      exact initialCaps caps entry
    rw [SortedMap.find?_insert_ne _ _ zero,SortedMap.find?_empty] at gh
    cases gh
  · intro tid tg r vs _ th done
    obtain ⟨_,_,left⟩ := option_bind_some left
    obtain ⟨_,_,left⟩ := option_bind_some left
    obtain ⟨_,_,left⟩ := option_bind_some left
    obtain ⟨_,startT,left⟩ := option_bind_some left
    rw [(ConcInit.start_eq) startT] at left
    cases left
    dsimp only at th
    by_cases zero : tid = 0
    · subst tid
      rw [SortedMap.find?_insert_same] at th
      cases th
      cases done
    rw [SortedMap.find?_insert_ne _ _ zero,SortedMap.find?_empty] at th
    cases th

theorem ProvInv.init (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [])
    (left : initConcState p [] code start = some s) (addr : CodeAddrsOk p s.heap.raw.codeAddrs) :
    ∃ (g : ConcGhost) (m : ByteMap), g.globalWorld.lookup (.effect .exit 0) = .empty ∧
      ConcGhost.Valid p types s env g ∧ ProvInv p types env s g m [] := by
  have entry := nullaryEntry left quant vals caps
  obtain ⟨_,_,_,_,_,_,valid,inv⟩ := initPair ok col idx main vals (.inl caps) left left addr entry
  refine ⟨_,_,?_,valid,inv⟩
  exact SortedFinMap.lookup_singleton_ne (by intro eq; cases eq) (Perm.share .one)

theorem ProvInv.init_sync (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [(0,.effect .sync)])
    (left : initConcState p [] code start = some s) (addr : CodeAddrsOk p s.heap.raw.codeAddrs) :
    ∃ (g : ConcGhost) (m : ByteMap), g.globalWorld.lookup (.effect .exit 0) = .empty ∧
      ConcGhost.Valid p types s env g ∧ ProvInv p types env s g m [] := by
  obtain ⟨_,entry⟩ := syncEntry left quant vals caps
  obtain ⟨_,_,_,_,_,_,valid,inv⟩ := initPair ok col idx main vals (.inr caps) left left addr entry
  obtain ⟨_,join,absent⟩ := disjoint_stack_sync
  cases entry.join.symm.trans join
  exact ⟨_,_,absent (.effect .exit 0) (by intro eq; cases eq) (by intro eq; cases eq),valid,inv⟩

end Initialization

/- The collector remembers the signature index of each closure. Replay the
verifier edges to recover the corresponding pool parameter at call sites. -/
namespace CallRows
open Verify
variable {ft : FuncTypes} {x y : Ctx}

theorem allOk {α : Type} {xs : List α} {P : α → Bool} (run : xs.all P = true) :
    ∀ a ∈ xs, P a = true := by
  intro a m
  induction m with
  | head => exact (Bool.and_eq_true_iff.mp run).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp run).2

theorem passed {b : Bool} {v} (h : (guard b : Option Unit) = some v) : b = true := by
  cases b <;> first | rfl | cases h

private theorem pass {b : Bool} {msg : String} {k : Unit → Except String Unit}
    (h : (if b then (throw msg >>= k) else k ()) = .ok ()) : b = false ∧ k () = .ok () := by
  cases b
  · exact ⟨rfl,h⟩
  · cases h

theorem staticsOK (idx : index p = some env) (verified : verifyProg p = .ok ()) :
    p.statics.all (staticOK env) = true := by
  rw [verifyProg,idx] at verified
  have neg := (pass (pass (pass (pass (pass verified).2).2).2).2).1
  rw [← (index_sound idx).prog]
  exact Bool.not_eq_false' _ |>.mp neg

theorem checkedPacks (idx : index p = some env) (verified : verifyProg p = .ok ()) :
    packsOK env = true := by
  rw [verifyProg,idx] at verified
  exact (Bool.not_eq_false' _).mp (pass (pass verified).2).1

private theorem permForward {A : Type} {a : A} {xs ys} (perm : List.Perm xs ys)
    (mem : a ∈ xs) : a ∈ ys := by
  induction perm with
  | nil => exact mem
  | cons _ _ ih =>
    cases mem with
    | head => exact .head _
    | tail _ m => exact .tail _ (ih m)
  | swap =>
    cases mem with
    | head => exact .tail _ (.head _)
    | tail _ m =>
      cases m with
      | head => exact .head _
      | tail _ n => exact .tail _ (.tail _ n)
  | trans _ _ left right => exact right (left mem)

theorem fieldGeometry {cl arm j k f}
    (geo : geometry env cl arm j = true) (sel : listGet arm.fields k = some f) :
    ∃ n, FieldAt env cl f (f.off,n) ∧ 0 < n ∧ f.off+n ≤ cl.byteSize := by
  obtain ⟨fs,_,fields,_,perm,tile⟩ := geometry_sound geo
  obtain ⟨⟨b,n⟩,atField,ok⟩ := fields _ _ ((listGet_eq ..).symm.trans sel)
  have eq : b = f.off := ok.offset
  subst b
  have hit := permForward perm (List.mem_append.mpr (.inl (List.mem_of_getElem? atField)))
  exact ⟨n,ok,(tile.bounds.2 _ hit).2⟩

def Canonical (env : Env) : E → Prop
  | .pack k _ rs => ∃ row, env.reps.get k = some row ∧ row.toList.map Slot.rep = rs
  | _ => True

theorem elem {P} {u : ElemTy P} (f : P → PoolRef) (ok : validElem env u = true) :
    Canonical env (u.mapPool f) := by
  cases u with
  | bits | data => trivial
  | pack k ps rs =>
    rw [validElem] at ok
    cases get : env.packIndex.get k <;> rw [get] at ok <;> try contradiction
    rename_i pd
    rw [Option.any_some] at ok
    obtain ⟨_,row⟩ := Bool.and_eq_true_iff.mp ok
    cases get : env.reps.get k <;> rw [get] at row <;> try contradiction
    exact ⟨_,get,of_decide_eq_true row⟩

theorem canonical {u : E} (ok : validElem env u = true) : Canonical env u := by
  have eq := elem id ok
  cases u <;> exact eq

namespace Opening
variable {k pv : Nat} {ps : List PoolRef} {slots vs zs : List Nat} {q : NomQuant} {tok : Option Nat}

def slotDeps (x : Ctx) (k : Nat) (ps : List PoolRef) (pv : Nat) (slots : List Nat)
    (o : PackOwner PoolRef) := slots.zipIdx.mapM fun (r,j) => do
  let v ← x.val r
  guard (decide (v = ValTy.packSlot k ps pv j v.isDep o))
  return v.isDep

def afterSlots (x : Ctx) (pd : PackDecl) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (tok : Option Nat) (o : PackOwner PoolRef) (ds : List Bool) :
    Option (List Bool × PackOwner PoolRef × Ctx) :=
  match o with
  | .own => do
    guard (tok.isNone == pd.isCopy)
    let y ← tok.toList.foldlM (fun z c => z.useC c (.packCap k ps pv)) x
    return (ds,.own,y)
  | .ro pool => do
    guard (!pd.isCopy)
    match tok with
    | none => none
    | some c => do
      guard (x.poolRo c pool)
      return (ds,.ro pool,x)

def binds (x : Ctx) (q : NomQuant) (vs zs cs : List Nat) (args : List V × List V × List C) :
    Option Ctx := do
  let y ← x.fresh q
  let y ← y.bindVs vs args.1
  let y ← y.bindVs zs args.2.1
  y.bindCs cs args.2.2

def projectArm (env : Env) (arm : PackArm) (ps : List PoolRef) (q : NomQuant)
    (deps : List Bool) (owner : PackOwner PoolRef) : Option (List V × List V × List C) :=
  match owner with
  | .own => do armTypes ps arm (← rename arm.existsQuant q) deps
  | .ro pool => roArmTypes env pool ps arm q deps

theorem openInv {cs} (edge : memory env x (.openPack k ps pv q slots tok vs zs cs) = some y) :
    ∃ pd arm deps owner mid vals zeros caps, env.packIndex.get k = some pd ∧
      pd.disc = .unit ∧ pd.arms = [arm] ∧
      packIn x pd k ps pv none slots tok = some (deps,owner,mid) ∧
      projectArm env arm ps q deps owner = some (vals,zeros,caps) ∧
      binds mid q vs zs cs (vals,zeros,caps) = some y := by
  rw [memory] at edge
  obtain ⟨pd,get,step⟩ := option_bind_some edge
  cases hd : pd.disc <;> rw [hd] at step <;> try cases step
  cases ha : pd.arms with
  | nil => rw [ha] at step; cases step
  | cons arm xs =>
    rw [ha] at step
    cases xs with
    | cons => cases step
    | nil =>
      obtain ⟨⟨deps,o,mid⟩,inp,run⟩ := option_bind_some step
      have out : (projectArm env arm ps q deps o >>= binds mid q vs zs cs) = some y := by
        cases o with
        | ro => exact run
        | own =>
          obtain ⟨w,ren,run⟩ := option_bind_some run
          rw [projectArm,ren]; exact run
      obtain ⟨⟨vals,zeros,caps⟩,proj,bind⟩ := option_bind_some out
      exact ⟨pd,arm,deps,o,mid,vals,zeros,caps,get,hd,ha,inp,proj,bind⟩

end Opening

private theorem zipAt {j : Nat} {α} {xs : List α} {v} (get : xs[j]? = some v) :
    xs.zipIdx[j]? = some (v,j) := by
  rw [List.getElem?_zipIdx,get,Nat.zero_add]; rfl

def armPool (ps : List PoolRef) (w : ExistsWits) (r : PackPool) :=
  (r.inst ps w.pools).getD .static

def armSub (w : ExistsWits) := {w.toCallSubst with pools := []}

def armValue (ps : List PoolRef) (w : ExistsWits) (v : ValTy PackPool) :=
  (armSub w).substVal (v.mapPool (armPool ps w))

structure ArmTypes (ps : List PoolRef) (arm : PackArm) (w : ExistsWits) (deps : List Bool)
    (vals zeros : List V) (caps : List C) : Prop where
  count : vals.length = arm.valTypes.length
  value : ∀ (j : Nat) v, arm.valTypes[j]? = some v →
    ∃ t, vals[j]? = some t ∧ depVal ((listGet deps j).getD false) (armValue ps w v) = some t
  zero : zeros = arm.zeroValWits.map (armValue ps w)
  hidden : arm.hiddenCaps.mapM (fun c => (armSub w).substCap (c.mapPool (armPool ps w))) = some caps

theorem armInv {ps arm wits deps vals zeros caps} (run : armTypes ps arm wits deps = some (vals,zeros,caps)) :
    ArmTypes ps arm wits deps vals zeros caps := by
  obtain ⟨_,vs,run⟩ := option_bind_some run
  obtain ⟨_,cs,eq⟩ := option_bind_some run
  cases eq
  exact ⟨(mapM_inv vs).1.trans List.length_zipIdx,
    fun _ _ get => (mapM_inv vs).2 _ _ (zipAt get),rfl,cs⟩

variable {p : Prog} {types : ProgTypes} {env : Env} {ft : FuncTypes}
  {g : ConcGhost} {s : ConcState} {t u : ThreadState} {a : Activation}
  {w : WorldPerm} {x y : Ctx} {i : Inst} {d r stride : Nat} {lo hi : PosExpr}

private theorem bindCsVals {ids cs} (run : x.bindCs ids cs = some y) : y.vs = x.vs := by
  obtain ⟨_,_,step⟩ := option_bind_some run
  clear run
  have run := step
  clear step
  generalize ids.zip cs = pairs at run
  induction pairs generalizing x with
  | nil => cases run; rfl
  | cons pair pairs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,bind,rest⟩ := option_bind_some run
    exact (ih rest).trans (Ctx.bindC_inv bind).2.2.1

private theorem present {α} {x : Option α} (yes : x.isSome = true) : ∃ v, x = some v := by
  cases x <;> first | exact ⟨_,rfl⟩ | cases yes

private theorem atMember {α} {a : α} {xs : List α} (m : a ∈ xs) :
    ∃ j : Nat, xs[j]? = some a := by
  induction m with
  | head => exact ⟨0,rfl⟩
  | tail _ _ ih => obtain ⟨j,get⟩ := ih; exact ⟨j+1,get⟩
section

variable {v : V} {vs : List V} {ds : List Nat} {cs : List C} {cap : C}
  {j k : Nat} {z : Ctx} {Γ : NomScope} {q : NomQuant}

def Good (env : Env) : V → Prop
  | .ptr ty .. => Canonical env ty
  | .closure _ sid idx _ => ∀ sig, env.sigIndex.get sid = some sig →
      (listGet sig.quant.forallNoms.pool idx).any (fun r => sig.paramCaps.any fun
        | .poolCap (.var x) _ _ => x == r
        | _ => false) = true
  | _ => True

def Valid (env : Env) (x : Ctx) := ∀ r v, x.val r = some v → Good env v

def Values (env : Env) (vs : List V) := ∀ v ∈ vs, Good env v

def Ports (env : Env) (vs : ValPorts) := ∀ z ∈ vs, Good env z.2

theorem valid (ok : validV env Γ v = true) : Good env v := by
  cases v <;> try exact True.intro
  case ptr => exact canonical (Bool.and_eq_true_iff.mp ok).2
  intro sig get
  have guard := (Bool.and_eq_true_iff.mp ok).2
  dsimp only at guard
  rw [get,Option.any_some] at guard
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).2).1

theorem substVal (σ : CallSubst) (ok : Good env v) : Good env (σ.substVal v) := by
  cases v <;> try exact True.intro
  case ptr => rename_i ty _ _ _; cases ty <;> exact ok
  exact ok

theorem remap {P} (f g : P → PoolRef) (v : ValTy P)
    (ok : Good env (v.mapPool f)) : Good env (v.mapPool g) := by
  cases v <;> try exact True.intro
  case ptr => rename_i ty _ _ _; cases ty <;> exact ok
  exact ok

theorem Valid.eq (good : Valid env x) (eq : y.vs = x.vs) : Valid env y := by
  unfold Valid Ctx.val; rw [eq]; exact good

theorem Valid.bind (good : Valid env x) (run : x.bindV j v = some y)
    (val : Good env v) : Valid env y := by
  intro r t hit
  by_cases same : r = j
  · subst r; cases (Ctx.bindV_val_same run).symm.trans hit; exact val
  exact good _ _ ((Ctx.bindV_val_ne run same).symm.trans hit)

theorem Valid.bindCap (good : Valid env x) (run : x.bindC j cap = some y) : Valid env y :=
  good.eq (Ctx.bindC_inv run).2.2.1

theorem Valid.take (good : Valid env x) (run : x.take j = some (cap,y)) : Valid env y :=
  good.eq (Ctx.take_preserves_vs run)

theorem Valid.use (good : Valid env x) (run : x.useC j cap = some y) : Valid env y :=
  good.take (Ctx.useC_iff.mp run)

theorem Valid.fresh (good : Valid env x) (run : x.fresh q = some y) : Valid env y := by
  obtain ⟨_,_,eq⟩ := Ctx.fresh_inv run
  have same := congrArg Ctx.vs eq
  exact good.eq same

theorem Valid.caps (good : Valid env x) (run : x.bindCs ds cs = some y) : Valid env y :=
  good.eq (bindCsVals run)

theorem fold {α : Type} {xs : List α} {f : Ctx → α → Option Ctx}
    (good : Valid env x) (run : xs.foldlM f x = some y)
    (step : ∀ a ∈ xs, ∀ b c, Valid env b → f b a = some c → Valid env c) : Valid env y := by
  induction xs generalizing x with
  | nil => cases run; exact good
  | cons a xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨b,h,t⟩ := option_bind_some run
    exact ih (step a (.head _) _ _ good h) t (fun z m => step z (.tail _ m))

theorem Valid.consume (good : Valid env x) (run : x.consume ds cs = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact fold good run (fun a _ _ _ g h => g.use h)

theorem Valid.binds (good : Valid env x) (run : x.bindVs ds vs = some y)
    (ok : Values env vs) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  apply fold good run
  intro a m b c g h
  exact g.bind h (ok _ (List.of_mem_zip m).2)

theorem Valid.ports {vs cs tc tp}
    (good : Valid env x) (run : bindPorts env x vs cs q tc tp = some y) : Valid env y := by
  obtain ⟨b,fresh,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,bind,rest⟩ := option_bind_some run
  have vals := allOk (Bool.and_eq_true_iff.mp (passed gd)).1
  apply fold _ rest (fun a _ _ _ g h => g.bindCap h)
  refine fold ?_ bind (fun a m _ _ g h => g.bind h (valid (vals a m)))
  exact good.fresh (y := b) fresh

end

section

variable {vs zs : List V} {ds slots : List Nat} {cs : List C} {tag tok : Option Nat}
  {k pv : Nat} {ps : List PoolRef} {deps : List Bool} {po : PackOwner PoolRef}
  {pd : PackDecl} {arm : PackArm} {q : NomQuant} {dep : Bool} {ty : E}

theorem mapAt {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {v}
    (run : xs.mapM f = some ys) (m : v ∈ ys) : ∃ a ∈ xs, f a = some v := by
  obtain ⟨j,atV⟩ := atMember m
  have lt := (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
  rw [(mapM_inv run).1] at lt
  have get := List.getElem?_eq_getElem lt
  obtain ⟨_,atV',ok⟩ := (mapM_inv run).2 _ _ get
  cases atV'.symm.trans atV
  exact ⟨_,List.mem_of_getElem? get,ok⟩

theorem Valid.packIn (good : Valid env x)
    (run : Verify.packIn x pd k ps pv tag slots tok = some (deps,po,y)) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag k ps pv o)))
        Opening.slotDeps x k ps pv slots o >>= Opening.afterSlots x pd k ps pv tok o)
          = some (deps,po,y)) : Valid env y := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,last⟩ := option_bind_some step
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      exact fold good bind (fun _ _ _ _ g h => g.use h)
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; exact good
  cases tag with
  | some d =>
    dsimp only at run
    cases get : x.val d <;> rw [get] at run <;> try cases run
    rename_i v
    cases v <;> try cases run
    rename_i _ _ _ o
    cases o with
    | own => exact later .own run
    | ro r => cases tok <;> exact later (.ro r) run
  | none =>
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some d =>
        dsimp only at run
        cases get : x.cap d <;> rw [get] at run <;> try cases run
        rename_i c
        cases c <;> try cases run
        exact later .own run
    | cons d ds =>
      dsimp only at run
      cases get : x.val d <;> rw [get] at run <;> try cases run
      rename_i v
      cases v <;> try cases run
      rename_i _ _ _ _ _ o
      cases o with
      | own => exact later .own run
      | ro r => cases tok <;> exact later (.ro r) run

theorem Valid.packOut (good : Valid env x)
    (run : Verify.packOut x pd k ps pv tag slots tok dep po = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,tagged,run⟩ := option_bind_some run
  obtain ⟨_,bind,rest⟩ := option_bind_some run
  have b := fold (good.fresh fr) tagged (fun _ _ _ _ g h => g.bind h True.intro)
  have c := fold b bind (fun _ _ _ _ g h => g.bind h True.intro)
  exact fold c rest (fun _ _ _ _ g h => g.bindCap h)

theorem Valid.out {pk} (good : Valid env x)
    (run : dataOut env x ty ds pk dep po = some y) : Valid env y := by
  cases ty <;> cases pk <;> try contradiction
  · exact good.binds run (by intro v m; cases List.mem_singleton.mp m; exact True.intro)
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact good.packOut run

theorem Valid.input (good : Valid env x) (run : dataIn env x ty ds tok = some y) : Valid env y := by
  cases ty with
  | data => cases run
  | bits =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  | pack =>
    cases ds <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_,_⟩,inp,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good.packIn inp

theorem Valid.access {one cap ts feat dst write} (good : Valid env x)
    (run : Verify.access env x r one cap ts feat dst write = some (ty,dep,po,y)) :
    Valid env y := by
  obtain ⟨⟨_,o,_,_⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases dst <;> cases o <;> try contradiction
  · obtain ⟨c,hc,run⟩ := option_bind_some run
    clear hc
    cases c <;> try contradiction
    rename_i _ _ _ _ m
    cases m <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  · dsimp only at run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact good
  obtain ⟨_,use,run⟩ := option_bind_some run
  obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
  exact (good.use use).bindCap bind

end

section

variable {vs zs : List V} {cs : List C} {k pv : Nat} {ps : List PoolRef}
  {deps : List Bool} {po : PackOwner PoolRef} {pd : PackDecl} {arm : PackArm} {q : NomQuant}

theorem dep {d v z} (ok : Good env v) (run : depVal d v = some z) : Good env z := by
  cases v <;> try (cases run; exact ok)
  case ptr =>
    rename_i _ o _ _
    cases o <;> cases run <;> exact ok
  all_goals cases d <;> cases run <;> first | exact True.intro | exact ok

theorem roValue {v : ValTy PackPool} {t pool i n}
    (ok : Good env (v.mapPool (armRef n)))
    (run : Ro.value env pool ps arm q deps (v,i) = some t) : Good env t := by
  have mapped {ty et} (h : Canonical env (ty.mapPool (armRef n)))
      (m : elemMapPoolM (Ro.exact ps) ty = some et) : Canonical env et := by
    cases ty with
    | bits => cases m; exact True.intro
    | data | pack => obtain ⟨_,_,eq⟩ := option_bind_some m; cases eq; exact h
  cases v <;> try (cases run <;> exact True.intro)
  case ptr =>
    rename_i _ o _ _
    cases o with
    | cell =>
      obtain ⟨_,_,_,_,_,_,m,rfl⟩ := Ro.cell_ptr run
      exact mapped ok m
    | pool =>
      obtain ⟨_,_,m,_,rfl⟩ := Ro.pool_ptr run
      exact mapped ok m
  case packTag =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_tag run
    exact True.intro
  case packSlot =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := Ro.pack_slot run
    exact True.intro
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run; exact ok

theorem armValues (ok : validArm env pd arm = true)
    (run : Opening.projectArm env arm ps q deps po = some (vs,zs,cs)) :
    Values env vs ∧ Values env zs := by
  obtain ⟨_,_,_,types⟩ := validArm_types ok
  cases po with
  | own =>
    obtain ⟨wits,_,run⟩ := option_bind_some run
    have inv := armInv run
    have base (v) (m : v ∈ arm.valTypes ++ arm.zeroValWits) : Good env (armValue ps wits v) :=
      substVal _ (remap _ _ _ (valid (types _ m).2))
    constructor
    · intro v m
      obtain ⟨j,atV⟩ := atMember m
      have lt := (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
      rw [inv.count] at lt
      have get := List.getElem?_eq_getElem lt
      obtain ⟨_,hit,d⟩ := inv.value _ _ get
      cases hit.symm.trans atV
      exact dep (base _ (List.mem_append.mpr (.inl (List.mem_of_getElem? get)))) d
    rw [inv.zero]
    intro v m
    obtain ⟨j,atV⟩ := atMember m
    rw [List.getElem?_map] at atV
    cases get : arm.zeroValWits[j]? <;> rw [get] at atV <;> cases atV
    exact base _ (List.mem_append.mpr (.inr (List.mem_of_getElem? get)))
  | ro pool =>
    have proj := roArmTypes_sound run
    constructor
    · intro v m
      obtain ⟨⟨t,j⟩,mem,map⟩ := mapAt proj.values m
      obtain ⟨n,get⟩ := atMember mem
      rw [List.getElem?_zipIdx] at get
      cases h : arm.valTypes[n]? <;> rw [h] at get <;> cases get
      exact roValue (valid (types _ (List.mem_append.mpr (.inl (List.mem_of_getElem? h)))).2) map
    suffices ∀ xs acc, Values env acc →
        List.foldlM (fun acc t => Ro.witness arm q t acc) acc xs = some zs → Values env zs from
      this _ [] (fun _ m => nomatch m) proj.witnesses
    intro xs
    induction xs with
    | nil => intro acc va eq; cases eq; exact va
    | cons t xs ih =>
      intro acc va step
      rw [List.foldlM_cons] at step
      obtain ⟨next,get,tail⟩ := option_bind_some step
      apply ih next _ tail
      cases t <;> try cases get
      case align =>
        rw [Ro.witness] at get; split at get <;> cases get
        exact va
      all_goals
        intro z mz
        rcases List.mem_cons.mp mz with rfl|mz
        · exact True.intro
        exact va _ mz

end

section

variable {vs : List V} {cs : List C} {ids : List Nat} {k j : Nat} {v : V}

theorem Values.nil : Values env [] := fun _ h => nomatch h

theorem Values.cons (ok : Good env v) (tail : Values env vs) : Values env (v::vs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact ok
  exact tail _ m

theorem Valid.alloc {c l h a len ptr al} (good : Valid env x)
    (run : Verify.alloc x c l h a len ptr al = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,bind⟩ := option_bind_some run
  exact (good.fresh fr).binds bind (.cons True.intro (.cons True.intro (.cons True.intro
    (fun _ m => nomatch m))))

theorem fields {a b ps o l f cl arm}
    (idx : index p = some env) (sc : schemaOK env = true)
    (get : env.layouts.get k = some cl) (sel : arm ∈ cl.arms) (mem : f ∈ arm.fields)
    (run : fieldVals env ps o l f = some (a,b)) : Good env a ∧ Good env b := by
  obtain ⟨_,ha⟩ := atMember sel
  obtain ⟨_,hf⟩ := atMember mem
  have geo := (layout_arm (Static.layout_of_get idx sc get) ((listGet_eq ..).trans ha)).1
  obtain ⟨_,ok,_⟩ := fieldGeometry geo ((listGet_eq ..).trans hf)
  obtain ⟨_,_,eq⟩ := option_bind_some run
  cases eq
  exact ⟨elem (fun r => (DeclPool.inst PoolRef.static ps r).getD .static) ok.valid,True.intro⟩

theorem Valid.closure {d sid i r o c xs} (good : Valid env x)
    (run : Verify.closure env x d sid i r o c xs = some y) : Valid env y := by
  unfold Verify.closure at run
  obtain ⟨addr,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,guarded,run⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,bind⟩ := option_bind_some run
  exact good.bind bind (valid (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (passed guarded)).1).1).1)

theorem projectInv {k j m one b}
    (edge : project env x k j m r one = some b) :
    ∃ ps o l u cl arm f, address env x r one = some ⟨.data k ps,o,l,u⟩ ∧
      env.layouts.get k = some cl ∧ (∀ pr dep, o = .pool pr dep → cl.disc = .unit) ∧
      listGet cl.arms j = some arm ∧ listGet arm.fields m = some f ∧
      fieldVals env ps o l f = some b := by
  unfold project at edge
  obtain ⟨ad,addr,rest⟩ := option_bind_some edge
  split at rest <;> try contradiction
  rename_i id ps o l u
  obtain ⟨cl,get,rest⟩ := option_bind_some rest
  obtain ⟨_,gd,branch⟩ := option_bind_some rest
  cases Nat.beq_eq.mp (passed gd)
  refine ⟨ps,o,l,u,cl,?_⟩
  cases o with
  | cell =>
    obtain ⟨arm,sel,rest⟩ := option_bind_some branch
    obtain ⟨f,mem,run⟩ := option_bind_some rest
    exact ⟨arm,f,addr,get,fun _ _ h => (nomatch h),sel,mem,run⟩
  | pool =>
    obtain ⟨_,disc,rest⟩ := option_bind_some branch
    obtain ⟨arm,sel,rest⟩ := option_bind_some rest
    obtain ⟨f,mem,run⟩ := option_bind_some rest
    exact ⟨arm,f,addr,get,fun _ _ _ => of_decide_eq_true (passed disc),sel,mem,run⟩

theorem Valid.mem (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : MemOp) (run : memory env x op = some y) : Valid env y := by
  cases op <;> rw [memory] at run
  case load | take =>
    obtain ⟨⟨_,_,_,_⟩,access,out⟩ := option_bind_some run
    exact (good.access access).out out
  case store | put =>
    obtain ⟨⟨_,_,_,_⟩,access,inp⟩ := option_bind_some run
    exact (good.access access).input inp
  case putTag =>
    obtain ⟨a,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    dsimp only at run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.use use).bindCap bind
  case mkPack =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.consume use).packOut bind
  case openPack k ps pv q slots tok vs zs cs =>
    obtain ⟨pd,arm,_,_,_,_,_,_,get,_,arms,inp,proj,bind⟩ :=
      Opening.openInv (k := k) (ps := ps) (pv := pv) (q := q) (slots := slots) (tok := tok)
        (vs := vs) (zs := zs) (cs := cs) run
    have ok := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm
      (by rw [arms]; exact .head _)
    obtain ⟨v,z⟩ := armValues ok proj
    obtain ⟨_,fr,run⟩ := option_bind_some bind
    obtain ⟨_,b1,run⟩ := option_bind_some run
    obtain ⟨_,b2,b3⟩ := option_bind_some run
    exact (((((good.packIn inp).fresh fr).binds b1 v).binds b2 z).caps b3)
  case pushStack =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨b,alloc,run⟩ := option_bind_some run
    apply Valid.caps _ run
    exact (good.take take).alloc (y := b) alloc
  case popStack | freeCell =>
    obtain ⟨⟨cap,_⟩,take,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    first
    | exact (good.take take).use run
    | (obtain ⟨_,use,run⟩ := option_bind_some run
       obtain ⟨_,use',bind⟩ := option_bind_some run
       exact (((good.take take).use use).use use').bindCap bind)
  case staticPtr =>
    obtain ⟨decl,get,run⟩ := option_bind_some run
    rw [index_constants idx] at get
    obtain ⟨_,_,_,ok⟩ := staticOK_inv (allOk (staticsOK idx verified) _
      (List.mem_of_find?_eq_some get))
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact (good.fresh fr).binds bind (.cons (elem toStatic ok.valid) (.cons True.intro
      (fun _ m => nomatch m)))
  case mkFnPtr =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact good.bind run True.intro
  case mkClosure => exact good.closure run
  case ptrField =>
    obtain ⟨⟨_,_⟩,project,bind⟩ := option_bind_some run
    obtain ⟨_,_,_,_,_,_,_,_,get,_,sel,mem,vals⟩ := projectInv project
    obtain ⟨f,s⟩ := fields idx sc get (List.mem_of_getElem? ((listGet_eq ..).symm.trans sel))
      (List.mem_of_getElem? ((listGet_eq ..).symm.trans mem)) vals
    exact good.binds bind (.cons f (.cons s (fun _ m => nomatch m)))
  case zeroLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> first | contradiction | exact good.bind run True.intro
  all_goals
    obtain ⟨v,get,run⟩ := option_bind_some run
    cases v <;> try contradiction
  case ptrSplit =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    have ok := good _ _ get
    exact good.binds run (.cons ok (.cons ok (fun _ m => nomatch m)))
  case ptrJoin =>
    rename_i _ o _ _
    cases o <;> try contradiction
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    have ok := good _ _ get
    exact good.bind bind ok
  case splitCut | splitIdxPos =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨z,fr,bind⟩ := option_bind_some run
    dsimp only at bind
    have fresh := good.fresh fr
    split at bind <;> refine Valid.binds ?_ bind ?_
    all_goals first | exact fresh | exact .cons True.intro (.cons True.intro .nil) |
      exact .cons True.intro (.cons True.intro (.cons True.intro .nil))
  case lenJoin =>
    obtain ⟨v,_,run⟩ := option_bind_some run
    cases v <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  case lenBytes =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  all_goals exact good.bind run True.intro

end

section

variable {v : V} {ty : E} {i j dst ptr : Nat}

theorem Valid.cast {proofs} (good : Valid env x)
    (run : castMem env x ty dst ptr i j proofs = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨⟨c,z⟩,tk,run⟩ := option_bind_some run
  cases c <;> try contradiction
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have ok := canonical (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1).2
  dsimp only at run
  split at run
  case' h_2 => obtain ⟨_,_,run⟩ := option_bind_some run
  all_goals
    split at run
    case' h_1 => iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
    all_goals
      obtain ⟨_,bind,run⟩ := option_bind_some run
      exact ((good.take tk).bind bind ok).bindCap run

theorem Valid.phase {promote one target} (good : Valid env x)
    (run : Verify.phase env x promote ptr one i target j = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  dsimp only at run
  split at run
  all_goals
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.use use).bindCap bind

theorem Valid.ghost (good : Valid env x) (op : GhostOp) (run : Verify.ghost env x op = some y) :
    Valid env y := by
  cases op <;> unfold Verify.ghost at run
  case castMem => exact good.cast run
  case uncastMem _ _ k =>
    rcases k with _|⟨a,b⟩
    · obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,bind⟩ := option_bind_some run
      exact good.bind bind True.intro
    exact good.cast run
  case promoteAtomic | demoteAtomic => exact good.phase run
  case castPosVal =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨v,hv,run⟩ := option_bind_some run
    obtain ⟨_,cast,bind⟩ := option_bind_some run
    have old := good _ _ hv
    cases v <;> cases cast <;> exact good.bind bind old
  case alignWeaken | alignStep =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    try
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.bind bind True.intro
  case brandNew =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    apply Valid.bindCap _ bind; exact good
  case staticCap => exact good.bindCap run
  case poolNew =>
    obtain ⟨_,fr,bind⟩ := option_bind_some run
    exact (good.fresh fr).bindCap bind
  case joinFields | joinVariant =>
    unfold joinFields at run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,bind⟩ := option_bind_some run
    exact (good.consume use).bindCap bind
  case memSplit | reclaimSplit =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,b1,run⟩ := option_bind_some run
    obtain ⟨_,_,b2⟩ := option_bind_some run
    exact ((good.take tk).bindCap b1).bindCap b2
  case joinMem | joinReclaim | joinCap =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk',run⟩ := option_bind_some run
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact ((good.take tk).take tk').bindCap run
  case castPosCap =>
    obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (good.take tk).bindCap run
  case deposit | reclaimUninit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    cases c <;> try contradiction
    have g := good.take tk
    first
    | (rename_i _ _ _ _ m
       cases m <;> try contradiction
       obtain ⟨_,_,bind⟩ := option_bind_some run
       exact g.bindCap bind)
    | (obtain ⟨_,gd,run⟩ := option_bind_some run
       have old := g _ _ (of_decide_eq_true (passed gd))
       split at run
       · obtain ⟨_,_,run⟩ := option_bind_some run
         obtain ⟨_,bind,run⟩ := option_bind_some run
         exact (g.bind bind old).bindCap run
       split at run <;> try contradiction
       obtain ⟨_,_,run⟩ := option_bind_some run
       obtain ⟨_,bind,run⟩ := option_bind_some run
       exact (g.bind bind old).bindCap run)
  case splitFields | splitUninitVariant =>
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    rename_i he; cases he
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (good.take tk).caps run
  all_goals
    obtain ⟨⟨c,_⟩,tk,run⟩ := option_bind_some run
    have g := good.take tk
  case splitCap =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact g.caps run
  case dupImm =>
    obtain ⟨_,_,bind⟩ := option_bind_some run; exact g.caps bind
  case dropImm =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact g
  all_goals
    split at run <;> try contradiction
    rename_i he; cases he
    first | (cases run; exact g) | (obtain ⟨_,_,bind⟩ := option_bind_some run; exact g.bindCap bind)

end

section

theorem Valid.atomOut {ty ds pk dep} (good : Valid env x)
    (run : Verify.atomOut env x ty ds pk dep = some y) : Valid env y := by
  cases ty
  case data =>
    obtain ⟨_,_,bind⟩ := option_bind_some run
    exact good.binds bind (.cons True.intro (.cons True.intro .nil))
  all_goals exact good.out (po := .own) run

theorem Valid.effects (good : Valid env x) (op : EffectOp)
    (run : Verify.effects env x op = some y) : Valid env y := by
  cases op <;> unfold Verify.effects at run
  case fence =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,bind⟩ := option_bind_some run
    apply good.binds bind
    intro v m
    obtain ⟨_,_,src⟩ := mapAt map m
    obtain ⟨w,get,eq⟩ := option_bind_some src
    have old := good _ _ get
    cases w <;> try contradiction
    case ptr =>
      rename_i _ o _ _
      cases o <;> try contradiction
      rename_i _ d; cases d <;> cases eq; exact old
    rename_i _ _ _ _ d _
    cases d <;> cases eq; exact True.intro
  case mmioLoad =>
    obtain ⟨_,_,bind⟩ := option_bind_some run; exact good.bind bind True.intro
  case ioEmit | mmioStore | cpuRelax =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact good
  all_goals iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  case atomicCas =>
    obtain ⟨_,out,bind⟩ := option_bind_some run
    exact (good.atomOut out).bind bind True.intro
  case atomicLoad => exact good.atomOut run
  case atomicRmw => exact fold good run (fun _ _ _ _ g h => g.bind h True.intro)
  all_goals cases run; exact good

theorem pureVal {args op v} (run : pureType env x op args = some v) : Good env v := by
  cases op <;> unfold pureType at run
  case simd =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;> cases eq <;> exact True.intro
  case const | divNz =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact True.intro
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    all_goals
      first
      | (cases run <;> exact True.intro)
      | (obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact True.intro)
      | (dsimp only at run; split at run <;> obtain ⟨_,_,eq⟩ := option_bind_some run <;>
          cases eq <;> exact True.intro)

theorem Valid.instr (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : Instr) (run : step env x op = some y) : Valid env y := by
  cases op with
  | pure =>
    obtain ⟨_,ty,bind⟩ := option_bind_some run
    exact good.bind bind (pureVal ty)
  | mem op => exact good.mem idx verified sc op run
  | ghost op => exact good.ghost op run
  | effect op => exact good.effects op run

end

section

variable {sig : FuncSig} {fn : Nat}

theorem results (ok : validSig env sig = true) : Values env sig.retVals := by
  obtain ⟨_,run⟩ := present ok
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,gd,_⟩ := option_bind_some run
  exact fun _ m => valid (allOk (Bool.and_eq_true_iff.mp (passed gd)).2 _ m)

structure Links (env : Env) : Prop where
  funcs : ∀ k f, env.functions.get k = some f → Values env (signature f).retVals
  external : ∀ k f, env.foreign.get k = some f → Values env f.sig.retVals
  sigs : ∀ k f, env.sigIndex.get k = some f → Values env f.retVals

theorem links (idx : index p = some env) (verified : verifyProg p = .ok ()) : Links env := by
  rw [verifyProg,idx] at verified
  obtain ⟨sigs,h⟩ := pass (pass (pass (pass verified).2).2).2
  obtain ⟨ext,h⟩ := pass (pass h).2
  have fns := (pass h).2
  dsimp only at fns
  refine ⟨?_,?_,?_⟩
  · intro k f hit
    rw [index_functions idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    cases run : env.funcs.mapM (checkFunc env) with
    | none => rw [run] at fns; cases fns
    | some =>
      obtain ⟨j,get⟩ := atMember mem
      obtain ⟨_,_,check⟩ := (mapM_inv run).2 _ _ get
      obtain ⟨_,gd,_⟩ := option_bind_some check
      exact results (passed gd)
  · intro k f hit
    rw [index_foreign idx] at hit
    have mem := List.mem_of_find?_eq_some hit
    rw [← (index_sound idx).prog] at mem
    have ok : env.externs.all (fun e => validSig env e.sig) = true := by
      cases h : env.externs.all (fun e => validSig env e.sig) with
      | true => rfl
      | false =>
        rw [h] at ext
        rw [Bool.not_false,Bool.or_true] at ext; cases ext
    exact results (allOk ok f mem)
  intro k f hit
  have mem := (Table.make_get_mem (index_sound idx).sigs _ _).mp hit
  rw [← (index_sound idx).prog] at mem
  exact results (allOk ((Bool.not_eq_false' _).mp sigs) _ mem)

theorem Links.resolve {σ target fs} (ok : Links env)
    (run : Verify.resolve env x σ target = some (sig,fs)) : Values env sig.retVals := by
  cases target <;> unfold Verify.resolve at run
  · obtain ⟨_,get,eq⟩ := option_bind_some run; cases eq; exact ok.funcs _ _ get
  case extern =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,get,eq⟩ := option_bind_some run; cases eq; exact ok.external _ _ get
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,get,run⟩ := option_bind_some run
    try obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact ok.sigs _ _ get

theorem Links.child (ok : Links env) (run : Verify.child env fn = some sig) :
    Values env sig.retVals := by
  obtain ⟨_,get,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact ok.funcs _ _ get

theorem Valid.outputs {ds es σ q} (good : Valid env x) (ok : Values env sig.retVals)
    (run : Verify.outputs x sig ds es σ q = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨b,fr,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨_,_,last⟩ := option_bind_some run
  apply Valid.caps _ last
  refine Valid.binds ?_ bind ?_
  · exact good.fresh (y := b) fr
  intro v mem
  obtain ⟨_,get⟩ := atMember mem
  rw [List.getElem?_map] at get
  rename_i n
  cases atN : sig.retVals[n]? <;> rw [atN] at get <;> cases get
  exact substVal _ (ok _ (List.mem_of_getElem? atN))

theorem Valid.caller {target vs cs ds es σ q} (good : Valid env x) (ok : Links env)
    (run : Verify.caller env x target vs cs ds es σ q = some y) : Valid env y := by
  obtain ⟨⟨_,_⟩,resolve,run⟩ := option_bind_some run
  obtain ⟨b,ins,out⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,ins⟩ := option_bind_some ins
  apply Valid.outputs _ (ok.resolve resolve) out
  exact good.consume (y := b) ins

end

section

variable {arms : List Arm} {op : NarrowCond} {n : Nat}

def Arms (env : Env) (arms : List Arm) := ∀ a ∈ arms, Ports env a.vs

theorem armOfPorts {vs ts cs us q a} (run : armOf vs ts cs us q = some a)
    (vals : Values env ts) : Ports env a.vs := by
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  exact fun _ m => vals _ (List.of_mem_zip m).2

theorem Valid.openArms {k ps pv tag slots tok specs} (good : Valid env x)
    (idx : index p = some env) (verified : verifyProg p = .ok ())
    (run : Verify.openArms env x k ps pv tag slots tok specs = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  obtain ⟨pd,get,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨deps,o,z⟩,inp,run⟩ := option_bind_some run
  obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
  refine ⟨good.packIn inp,?_⟩
  intro a m
  obtain ⟨⟨arm,s⟩,mem,step⟩ := mapAt map m
  have ok := (Static.pack_valid idx (checkedPacks idx verified) get).2 arm (List.of_mem_zip mem).1
  let finish := fun (args : List V × List V × List C) => do
    guard (s.valDsts.length == args.1.length)
    armOf (s.valDsts ++ s.zeroWitDsts) (args.1 ++ args.2.1) s.capDsts args.2.2 s.binders
  have norm : (Opening.projectArm env arm ps s.binders deps o >>= finish) = some a := by
    cases o with
    | ro => exact step
    | own =>
      dsimp only at step
      obtain ⟨_,ren,step⟩ := option_bind_some step
      unfold Opening.projectArm
      dsimp only
      rw [ren]; exact step
  obtain ⟨⟨_,_,_⟩,proj,run⟩ := option_bind_some norm
  obtain ⟨_,_,bind⟩ := option_bind_some run
  obtain ⟨left,right⟩ := armValues ok proj
  exact armOfPorts bind (fun _ m => (List.mem_append.mp m).elim (left _) (right _))

theorem flatMember {α : Type} {v : α} {xs : List (List α)} (h : v ∈ xs.flatten) :
    ∃ ys ∈ xs, v ∈ ys := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [List.flatten_cons] at h
    rcases List.mem_append.mp h with m | m
    · exact ⟨a,.head _,m⟩
    obtain ⟨ys,hy,hv⟩ := ih m
    exact ⟨ys,.tail _ hy,hv⟩

theorem Valid.matchArms {k r o c specs} (good : Valid env x)
    (idx : index p = some env) (sc : schemaOK env = true)
    (run : Verify.matchArms env x k r o c specs = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨cl,get,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  · obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,use,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
    refine ⟨good.use use,?_⟩
    intro a m
    obtain ⟨⟨_,_⟩,_,step⟩ := mapAt map m
    obtain ⟨_,_,bind⟩ := option_bind_some step
    exact armOfPorts bind .nil
  · obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,map,eq⟩ := option_bind_some run; cases eq
    refine ⟨good,?_⟩
    intro a m
    obtain ⟨⟨ds,arm⟩,ma,step⟩ := mapAt map m
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨vs,each,eq⟩ := option_bind_some step; cases eq
    intro v hv
    obtain ⟨_,mem,hit⟩ := flatMember hv
    obtain ⟨⟨⟨_,_⟩,f⟩,mf,run⟩ := mapAt each mem
    obtain ⟨⟨_,_⟩,field,eq⟩ := option_bind_some run; cases eq
    obtain ⟨first,last⟩ := fields idx sc get (List.of_mem_zip ma).2 (List.of_mem_zip mf).2 field
    rcases List.mem_cons.mp hit with rfl|hit
    · exact first
    cases List.mem_singleton.mp hit; exact last
  cases run

end

section

theorem pair {a b : Arm} (l : Ports env a.vs) (r : Ports env b.vs) : Arms env [a,b] := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact l
  cases List.mem_singleton.mp m; exact r

theorem portsCons {z : Nat × V} {xs} (val : Good env z.2) (tail : Ports env xs) :
    Ports env (z::xs) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact val
  exact tail _ m

theorem portsNil : Ports env [] := fun _ h => nomatch h

theorem Valid.narrow {n arms} (good : Valid env x) (idx : index p = some env)
    (verified : verifyProg p = .ok ()) (sc : schemaOK env = true)
    (op : NarrowCond) (run : Verify.narrow env x n op = some (y,arms)) :
    Valid env y ∧ Arms env arms := by
  cases op <;> unfold Verify.narrow at run
  case brOpenPack => exact good.openArms idx verified run
  case brMatch => exact good.matchArms idx sc run
  case brHasFeat => cases run; exact ⟨good,pair portsNil portsNil⟩
  case brSwitch =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,fun _ m => by rw [(List.mem_replicate.mp m).2]; exact portsNil⟩
  case brSpawn =>
    obtain ⟨_,spawned,eq⟩ := option_bind_some run; cases eq
    iterate 5 obtain ⟨_,_,spawned⟩ := option_bind_some spawned
    cases spawned
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  case brLtIdx =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨b,fr,run⟩ := option_bind_some run
    obtain ⟨_,bind,eq⟩ := option_bind_some run; cases eq
    refine ⟨Valid.binds ?_ bind (.cons True.intro (.cons True.intro (.cons True.intro .nil))),?_⟩
    · have h := good.fresh fr; split <;> exact h
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact portsCons True.intro portsNil
    rcases List.mem_cons.mp m with rfl|m
    · exact portsNil
    cases List.mem_singleton.mp m
    exact portsCons True.intro portsNil
  case brPoolCastPod =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    have ok := canonical (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1).1).2
    exact ⟨good,pair (portsCons ok (portsCons True.intro portsNil)) portsNil⟩
  case brTakeBytes =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro (portsCons True.intro portsNil)) portsNil⟩
  case brUnconsLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try cases run
    all_goals exact ⟨good,pair (portsCons True.intro portsNil)
      (portsCons True.intro (portsCons True.intro portsNil))⟩
  case brAllocCell =>
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro (portsCons True.intro (portsCons True.intro portsNil))) portsNil⟩
  case brNz =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run
    · obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
      exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
    all_goals cases run <;> exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  case brAdj =>
    iterate 2
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩
  all_goals
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
    exact ⟨good,pair (portsCons True.intro portsNil) portsNil⟩

end

section

private abbrev collect := FuncTypes.collect

private abbrev collectArms := FuncTypes.collectArms

private abbrev record := FuncTypes.record

private abbrev appendSlots {α} : Array (Option α) → Array α → Nat → Array α := FuncTypes.appendSlots

private theorem nextSlot {α} (a : Array (Option α)) (b : Array α) (n) :
    appendSlots a b (n+1) = appendSlots a (match a[a.size-(n+1)]? with
      | some (some v) => b.push v | _ => b) n := by rfl

private abbrev recordArm := FuncTypes.recordArm

def TableOk (env : Env) (a : Array V) := ∀ (j : Nat) v, a[j]? = some v → Good env v

def Slots (env : Env) (a : Array (Option V)) := ∀ (j : Nat) v, a[j]? = some (some v) → Good env v

theorem Valid.slots (good : Valid env x) : Slots env x.vs := by
  intro j v hit
  apply good j
  rw [Ctx.val,Array.getD_eq_getD_getElem?,hit]; rfl

theorem validSlots (ok : Slots env x.vs) : Valid env x := by
  intro j v hit
  rw [Ctx.val,Array.getD_eq_getD_getElem?] at hit
  cases h : x.vs[j]? <;> rw [h] at hit <;> cases hit
  exact ok _ _ h

theorem TableOk.push {a v} (ok : TableOk env a) (val : Good env v) : TableOk env (a.push v) := by
  intro j u hit
  have lt := (Array.getElem?_eq_some_iff.mp hit).elim fun h _ => h
  rw [Array.size_push] at lt
  rw [Array.getElem?_eq_getElem (by rw [Array.size_push]; exact lt)] at hit
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
  · rw [Array.getElem_push_lt l] at hit
    exact ok _ _ ((Array.getElem?_eq_getElem l).trans hit)
  rw [Array.getElem_push_eq] at hit; cases hit; exact val

theorem appended {a b} (ok : Slots env a) (start : TableOk env b) (n) :
    TableOk env (appendSlots a b n) := by
  induction n generalizing b with
  | zero => exact start
  | succ n ih =>
    rw [nextSlot]
    apply ih
    split
    · rename_i h; exact start.push (ok _ _ h)
    exact start

theorem recorded (ok : TableOk env ft.vs) (xs : Valid env x) :
    TableOk env (record ft x).vs := appended xs.slots ok _

theorem recordedArms {arms} (ok : TableOk env ft.vs) (xs : Arms env arms) :
    TableOk env (arms.foldl recordArm ft).vs := by
  induction arms generalizing ft with
  | nil => exact ok
  | cons a arms ih =>
    rw [List.foldl_cons]
    apply ih _ (fun b m => xs b (.tail _ m))
    have push (vs : ValPorts) (start : Array V) (good : Ports env vs) (prev : TableOk env start) :
        TableOk env (vs.foldl (fun v i => v.push i.2) start) := by
      induction vs generalizing start with
      | nil => exact prev
      | cons x xs ih => exact ih _ (fun _ m => good _ (.tail _ m)) (prev.push (good x (.head _)))
    change TableOk env (if a.shared then ft else
      ⟨a.vs.foldl (fun v i => v.push i.2) ft.vs,a.cs.foldl (fun v i => v.push i.2) ft.cs⟩).vs
    split
    · exact ok
    exact push _ _ (xs _ (.head _)) ok

theorem Slots.set {a j val} (ok : Slots env a) (good : ∀ v, val = some v → Good env v) :
    Slots env (a.setIfInBounds j val) := by
  intro k v h
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · exact good _ (Option.some.inj h)
    cases h
  exact ok _ _ h

theorem Valid.unwind (good : Valid env x) (scope prev) : Valid env (x.unwind scope prev) := by
  have undo (es : List Edit) (a : Ctx.Arrays) (ok : Slots env a.1) :
      Slots env (es.foldl Ctx.restore a).1 := by
    induction es generalizing a with
    | nil => exact ok
    | cons hd tl ih =>
      rw [List.foldl_cons]
      apply ih
      cases hd with
      | val => exact ok.set (fun _ h => nomatch h)
      | cap => exact ok
  exact validSlots (undo x.undo (x.vs,x.cs) good.slots)

end

section

theorem Valid.reserve {a} (good : Valid env x) (run : Verify.reserve x a = some y) :
    Valid env y := by
  unfold Verify.reserve at run
  split at run
  · cases run; exact good
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,bind,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  apply validSlots
  dsimp only
  suffices ∀ (ps : ValPorts) (vs out : Array (Option V)), Slots env vs →
      ps.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) vs = some out →
      Slots env out from this _ _ _ good.slots bind
  intro ps
  induction ps with
  | nil => intro vs out ok eq; cases eq; exact ok
  | cons z ps ih =>
    intro vs out ok run
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some step; cases eq
    refine ih _ _ ?_ tail
    intro j v hit
    have lt := (Array.getElem?_eq_some_iff.mp hit).elim fun h _ => h
    rw [Array.getElem?_eq_getElem lt] at hit
    rw [Array.size_push] at lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · rw [Array.getElem_push_lt l] at hit
      exact ok _ _ ((Array.getElem?_eq_getElem l).trans hit)
    rw [Array.getElem_push_eq] at hit; cases hit

theorem Valid.activate {a : Arm} (good : Valid env x) (ports : Ports env a.vs)
    (run : Verify.activate x a = some y) : Valid env y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨b,move,eq⟩ := option_bind_some run
  have before : Valid env b := by
    refine fold ?_ move ?_
    · exact good
    intro d _ _ _ g h
    obtain ⟨⟨_,_⟩,tk,eq⟩ := option_bind_some h
    cases eq; exact g.take tk
  have vals {α} (f : Ctx → α → Ctx) (vs : List α)
      (step : ∀ a ∈ vs, ∀ b, Valid env b → Valid env (f b a))
      (b : Ctx) (prev : Valid env b) : Valid env (vs.foldl f b) := by
    induction vs generalizing b with
    | nil => exact prev
    | cons hd tl ih => exact ih (fun z m => step z (.tail _ m)) _ (step _ (.head _) _ prev)
  cases eq
  apply vals
  · intro z _ _ g; exact g
  apply vals _ _ _ _ before
  intro z mem b g
  apply validSlots
  exact g.slots.set (fun v h => by cases h; exact ports _ mem)

theorem Valid.complete {target vs cs wits} (good : Valid env x)
    (run : Verify.complete x target vs cs wits = some y) : Valid env y := by
  obtain ⟨_,tr,run⟩ := option_bind_some run
  obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq
  iterate 2 obtain ⟨_,_,tr⟩ := option_bind_some tr
  exact good.consume tr

end

section

private def Check (env : Env) (e : Expr) := ∀ (t : FuncTypes) x (u : FuncTypes) y,
  TableOk env t.vs → Valid env x → collect env t x e = some (u,y) → TableOk env u.vs ∧ Valid env y

private def CheckArms (env : Env) (es : List Expr) := ∀ (t : FuncTypes) x (u : FuncTypes) y arms,
  TableOk env t.vs → Valid env x → Arms env arms → collectArms env t x es arms = some (u,y) →
  TableOk env u.vs ∧ Valid env y

private theorem check (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (links : Links env) (e : Expr) : Check env e := by
  apply Expr.rec (motive_1 := Check env) (motive_2 := CheckArms env)
  · intro op e ih t x u y start good run
    obtain ⟨_,step,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) (good.instr idx verified sc op step) run
  · intro k vs ids ds es σ q e ih t x u y start good run
    obtain ⟨_,call,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) (good.caller links call) run
  · intro r c vs ids q e ih t x u y start good run
    obtain ⟨⟨cap,z⟩,tk,run⟩ := option_bind_some run
    cases cap <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,child,run⟩ := option_bind_some run
    obtain ⟨_,out,run⟩ := option_bind_some run
    exact ih _ _ _ _ (recorded start good) ((good.take tk).outputs (links.child child) out) run
  · intro j vs ids q body cont ih next t x u y start good run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,body,run⟩ := option_bind_some run
    have port := Valid.ports (env := env) (run := bind) (by exact good)
    obtain ⟨table,valid⟩ := ih _ _ _ _ (recorded start good) port body
    refine next _ _ _ _ table ?_ run
    exact valid.unwind _ _
  · intro vs ids w ds es q body ih t x u y start good run
    obtain ⟨b,hc,run⟩ := option_bind_some run
    obtain ⟨_,port,run⟩ := option_bind_some run
    refine ih _ _ _ _ (recorded start good) (Valid.ports ?_ port) run
    exact good.complete (y := b) hc
  · intro cond arms ih t x u y start good run
    obtain ⟨⟨b,specs⟩,hn,run⟩ := option_bind_some run
    obtain ⟨_,res,run⟩ := option_bind_some run
    obtain ⟨ok,sa⟩ := good.narrow idx verified sc cond hn
    have table := recordedArms (recorded (recorded start good) ok) sa
    exact ih _ _ _ _ _ table (fold ok res (fun _ _ _ _ g h => g.reserve h)) sa run
  · intro _ _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro _ t x u y start good run; cases run; exact ⟨recorded start good,good⟩
  · intro t x u y specs start good sa run
    cases specs <;> cases run
    exact ⟨start,good⟩
  · intro e es ih rest t x u y specs start good sa run
    cases specs with
    | nil => cases run
    | cons a more =>
      obtain ⟨_,act,run⟩ := option_bind_some run
      obtain ⟨⟨_,_⟩,body,run⟩ := option_bind_some run
      obtain ⟨table,valid⟩ := ih _ _ _ _ start (good.activate (sa _ (.head _)) act) body
      exact rest _ _ _ _ more table (valid.unwind x.toScope x.undo) (fun _ m => sa _ (.tail _ m)) run

end

section

theorem built {f} (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (links : Links env) (build : FuncTypes.build env f = some ft) :
    TableOk env ft.vs := by
  obtain ⟨_,_,build⟩ := option_bind_some build
  obtain ⟨_,bind,build⟩ := option_bind_some build
  obtain ⟨_,push,build⟩ := option_bind_some build
  obtain ⟨⟨_,_⟩,run,build⟩ := option_bind_some build
  obtain ⟨_,_,eq⟩ := option_bind_some build; cases eq
  have good := Valid.ports (env := env) (run := bind) (by intro j v hit; cases hit)
  exact (check idx verified sc links f.body _ _ _ _ (by intro j v hit; cases hit)
    (good.bindCap push) run).1

theorem collected (idx : index p = some env) (verified : verifyProg p = .ok ())
    (sc : schemaOK env = true) (col : collectProgTypes p = some types) (k)
    (hit : types.get k = some ft) : TableOk env ft.vs := by
  rw [collectProgTypes,idx] at col
  have ok := links idx verified
  suffices ∀ (fs : List Func) (init : ProgTypes), (init.get k = some ft → TableOk env ft.vs) →
      fs.foldlM (fun t f => do return t.put f.id (← FuncTypes.build env f)) init = some types →
      TableOk env ft.vs from this p.funcs .nil (by
        intro h
        have nil (i n : Nat) : Table.read (α := FuncTypes) i n .nil = none := by cases n <;> rfl
        unfold Table.get at h
        rw [nil] at h; cases h) col
  intro fs
  induction fs with
  | nil => intro init old eq; cases eq; exact old hit
  | cons f fs ih =>
    intro init old run
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,tail⟩ := option_bind_some run
    obtain ⟨_,build,eq⟩ := option_bind_some step; cases eq
    refine ih _ ?_ tail
    intro get
    by_cases same : k = f.id
    · rw [same,Table.get_put_same] at get
      cases get; exact built idx verified sc ok build
    rw [Table.get_put_ne _ _ same] at get; exact old get

end

end CallRows

/- A target pool is usable under its authorizing capability. For slots
without a target pool the owned arm supplies the local backing instead. -/
namespace Decoding
open CallRows
variable {e : PackEntry} {pd : PackDecl} {arm : PackArm} {v : View} {log : PackLog}
  {pools : PoolTable} {atoms : AtomicTable} {h : ViewHeap} {l off c tid frame k pv : Nat}
  {ps : List PackPool} {lo hi : PosExpr} {w : WorldPerm} {z : RawVal} {rep : SlotRep}

abbrev Resource (p : Prog) (g : ConcGhost) (h : ViewHeap) (tid frame : Nat) (v : View) :=
  CapVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) tid frame v

abbrev Resources (p : Prog) (g : ConcGhost) (h : ViewHeap) (tid frame : Nat) (v : View) :=
  CapListVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log) tid frame v

def PtrRep (rep : SlotRep) := rep = .ptr ∨ rep = .optPtr

def PtrSlot (raw : RawHeap) (rep : SlotRep) (z : RawVal) :=
  (rep = .optPtr ∧ z = .word 0) ∨ ∃ l off b, z = .ptr l off ∧
    raw.getBlock l = some b ∧ b.alive = true ∧ off < b.size

private theorem allTrue {α} {xs : List α} {f : α → Bool} :
    xs.all f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hd,tl⟩ _ m
      cases m with
      | head => exact hd
      | tail _ m => exact tl _ m
    · exact fun ok => ⟨ok _ (.head _),fun _ m => ok _ (.tail _ m)⟩

private theorem any_true {α : Type} {l : List α} {f : α → Bool} :
    l.any f = true ↔ ∃ x ∈ l, f x = true := by
  induction l with
  | nil =>
    constructor
    · intro bad; cases bad
    rintro ⟨_,m,_⟩; cases m
  | cons a l ih =>
    rw [List.any_cons,Bool.or_eq_true,ih]
    constructor
    · rintro (hd|⟨z,m,val⟩)
      · exact ⟨a,.head _,hd⟩
      exact ⟨z,.tail _ m,val⟩
    rintro ⟨z,m,val⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl val
    exact .inr ⟨z,m,val⟩

private theorem pool_at (e : PackEntry) {j n} (get : e.pools[j]? = some n) :
    e.armInst.poolId (e.ref (.param j)) = some n := by
  rw [PackEntry.ref,listGet_eq,get]
  split
  · rename_i eq; cases eq; rfl
  rw [Inst.poolId_var]
  have put (xs : List Nat) (k : Nat) (m : SortedMap Nat Nat) (i : Nat)
      (atI : xs[i]? = some n) :
      (xs.zipIdx k |>.foldl (fun u x => u.insert (2*x.2) x.1) m).find? (2*(k+i)) = some n := by
    induction xs generalizing k m i with
    | nil => cases atI
    | cons x xs ih =>
      rw [List.zipIdx_cons,List.foldl_cons]
      cases i with
      | zero =>
        cases atI
        have skip (ys : List Nat) (a : Nat) (lt : k < a) (u : SortedMap Nat Nat) :
            (ys.zipIdx a |>.foldl (fun r x => r.insert (2*x.2) x.1) u).find? (2*k) = u.find? (2*k) := by
          induction ys generalizing a u with
          | nil => rfl
          | cons z zs it =>
            rw [List.zipIdx_cons,List.foldl_cons,it _ (Nat.lt_succ_of_lt lt)]
            exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left lt (by decide)))
        exact (skip xs (k+1) (Nat.lt_succ_self _) (m.insert (2*k) n)).trans
          (SortedMap.find?_insert_same ..)
      | succ i =>
        rw [← Nat.add_assoc, Nat.add_right_comm k i 1]
        exact ih (k+1) _ i atI
  have res := put e.pools 0 (e.witnessInst.noms.pool.entries.foldl
    (fun m x => m.insert (2*x.1+1) x.2) (SortedMap.empty : SortedMap Nat Nat)) j get
  rw [Nat.zero_add] at res
  exact res

theorem evenOdd (j k : Nat) : 2*j ≠ 2*k+1 := by
  intro eq
  have cmp := congrArg (· % 2) eq
  rw [Nat.mul_mod_right,Nat.add_mod,Nat.mul_mod_right] at cmp
  cases cmp

theorem paramId (e : PackEntry) (j : Nat) :
    e.armInst.poolId (e.ref (.param j)) = e.pools[j]? := by
  cases atJ : e.pools[j]? with
  | some n => exact pool_at e atJ
  | none =>
    rw [PackEntry.ref,listGet_eq,atJ,ite_eq_right (by intro bad; cases bad),Inst.poolId_var]
    have skip (xs : List Nat) (k) (m : SortedMap Nat Nat) (le : k+xs.length ≤ j) :
        (xs.zipIdx k |>.foldl (fun u x => u.insert (2*x.2) x.1) m).find? (2*j) = m.find? (2*j) := by
      induction xs generalizing k m with
      | nil => rfl
      | cons a xs ih =>
        rw [List.zipIdx_cons,List.foldl_cons,ih]
        · exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_gt (Nat.mul_lt_mul_of_pos_left
            (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) le) (by decide)))
        rw [Nat.add_right_comm]; exact le
    unfold Inst.evalNom PackEntry.armInst
    dsimp only [NomMap.get]
    rw [skip _ _ _ (by rw [Nat.zero_add]; exact List.getElem?_eq_none_iff.mp atJ)]
    generalize e.witnessInst.noms.pool.entries = xs
    suffices ∀ m : SortedMap Nat Nat,
        (xs.foldl (fun m x => m.insert (2*x.1+1) x.2) m).find? (2*j) = m.find? (2*j) from
      this .empty
    induction xs with
    | nil => intro; rfl
    | cons a xs ih =>
      intro m
      rw [List.foldl_cons,ih,SortedMap.find?_insert_ne _ _ (evenOdd _ _)]

def LiveTarget (pools : PoolTable) (ps : List Nat) : Option DeclPool → Prop
  | none => False
  | some .static => True
  | some (.param j) => ∀ q, ps[j]? = some q → PoolLive pools q

private theorem slotPool {copy pr sl}
    (eq : poolSlot copy pr = some sl) (lv : LiveTarget pools e.pools sl.target) :
    ∀ q, e.armInst.poolId (e.ref pr) = some q → PoolLive pools q := by
  cases pr <;> cases copy <;> cases eq <;> intro q get
  · cases get; exact .inl rfl
  · cases get; exact .inl rfl
  rw [paramId] at get
  exact lv q get

private theorem payload_mem {ts xs t} (sat : ConcPayloadSat p h.raw pools log i ts xs)
    (m : t ∈ ts) : ∃ x, ConcValSat p h.raw pools log i t x := by
  induction sat with
  | nil | pad => cases m
  | cons hd _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,hd⟩
    exact ih m

private theorem strict {l u lo hi}
    (sat : ConcEntrySat p h.raw pools log e pd arm) (valid : strictRange arm l u = true)
    (low : e.armInst.evalPos l = some lo) (high : e.armInst.evalPos u = some hi) :
    lo < hi := by
  obtain ⟨past,_,vs,zs⟩ := sat.payload
  have step {s n x : Nat} (lhs : e.armInst.evalPos l = some x)
      (rhs : e.armInst.evalPos u = some (x+s*n)) (hs : 0 < s) (hn : 0 < n) : lo < hi := by
    rw [low] at lhs; rw [high] at rhs
    cases lhs; cases rhs
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hs hn)
  rcases (Bool.or_eq_true _ _).mp valid with first | last
  · rcases (Bool.or_eq_true _ _).mp first with base | wit
    · obtain ⟨eq,lt⟩ := (Bool.and_eq_true _ _).mp base
      unfold Inst.evalPos at low high
      rw [Nat.beq_eq.mp eq] at low
      cases g : e.armInst.pos.find? u.baseVar <;> rw [g] at low high <;> cases low
      cases high
      exact Nat.add_lt_add_left (of_decide_eq_true lt) _
    obtain ⟨v,m,vok⟩ := any_true.mp wit
    have vsat := zs v m
    cases v <;> try cases vok
    case isOne =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
      obtain ⟨_,x,y,pos,_⟩ := vsat
      exact step x y pos (Nat.zero_lt_succ _)
    case ltPos =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true vok
      obtain ⟨_,_,x,y,lt⟩ := vsat
      change e.armInst.evalPos l = _ at x
      change e.armInst.evalPos u = _ at y
      rw [low] at x; rw [high] at y
      cases x; cases y; exact lt
  obtain ⟨v,m,vok⟩ := any_true.mp last
  obtain ⟨x,sx⟩ := payload_mem vs (mem_map_of_mem _ m)
  cases v <;> try cases vok
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp vok).2
  cases x <;> cases sx
  rename_i n sn
  obtain ⟨⟨_,x,y,pos,_⟩,lt⟩ := sn
  exact step x y pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)

private theorem payload_at {ts xs val z} {j : Nat} (sat : ConcPayloadSat p h.raw pools log i ts xs)
    (get : xs[j]? = some z) (ty : ts[j]? = some val) : ConcValSat p h.raw pools log i val z := by
  induction sat generalizing j with
  | nil | pad => cases ty
  | cons hd _ ih =>
    cases j with
    | zero => cases get; cases ty; exact hd
    | succ j => exact ih (j := j) get ty

private theorem target_join {j k null x y z} (run : joinSlot j k null x y = some z)
    (pr : PtrRep z.rep) :
    z.target = y.target ∧ ∀ a, x = some a → z.target = a.target := by
  unfold joinSlot at run
  split at run
  · obtain ⟨_,gd,r⟩ := option_bind_some run
    cases x with
    | some => cases passed gd
    | none =>
      cases null <;> obtain ⟨_,_,eq⟩ := option_bind_some r <;> cases eq
      · rcases pr with bad|bad <;> cases bad
      exact ⟨rfl,fun _ bad => nomatch bad⟩
  cases y with
  | mk yr yt =>
    cases x with
    | none =>
      cases yr with
      | word b =>
        cases b <;> cases run
        exact ⟨rfl,fun _ bad => nomatch bad⟩
      | ptr => cases run
      | optPtr => cases run; exact ⟨rfl,fun _ bad => nomatch bad⟩
    | some a =>
      obtain ⟨xr,xt⟩ := a
      cases xr <;> cases yr
      case word.word => cases run; rcases pr with bad|bad <;> cases bad
      all_goals
        obtain ⟨_,gd,eq⟩ := option_bind_some run
        cases eq
        have h := of_decide_eq_true (passed gd)
        refine ⟨?_,fun a ha => ?_⟩
        · first | rfl | exact h
        cases ha
        first | rfl | exact h.1.symm

private theorem target_slot {known sl z} {j : Nat} (run : storage pd known = some z)
    (mem : arm ∈ pd.arms) (get : z[j]? = some sl)
    (pr : PtrRep sl.rep) {ty} (gt : arm.valTypes[j]? = some ty) :
    ∃ src, slot known pd.isCopy arm ty = some src ∧ sl.target = src.target := by
  unfold storage at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  · rename_i a hd ha
    rw [ha] at mem
    cases mem with
    | tail _ mem => cases mem
    | head =>
      obtain ⟨_,_,m⟩ := option_bind_some run
      obtain ⟨u,gu,ok⟩ := (mapM_inv m).2 _ _ gt
      rw [get] at gu; cases gu
      exact ⟨_,ok,rfl⟩
  case h_4 => cases run
  all_goals
    rename_i k a b hd ha
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨xs,mx,run⟩ := option_bind_some run
    obtain ⟨ys,my,mz⟩ := option_bind_some run
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp get
    rw [(mapM_inv mz).1,List.length_zipIdx] at lt
    have gy := List.getElem?_eq_getElem lt
    have gz : ys.zipIdx[j]? = some (ys[j],j) := by
      rw [List.getElem?_zipIdx,gy,Nat.zero_add]; rfl
    obtain ⟨_,gs,ok⟩ := (mapM_inv mz).2 _ _ gz
    rw [get] at gs; cases gs
    dsimp only at ok
    rw [List.getElem?_toArray] at ok
    have both := target_join ok pr
    rw [ha] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨u,gu,yes⟩ := (mapM_inv mx).2 _ _ gt
      exact ⟨u,yes,both.2 u gu⟩
    cases mem with
    | tail _ bad => cases bad
    | head =>
      obtain ⟨u,gu,yes⟩ := (mapM_inv my).2 _ _ gt
      rw [gy] at gu; cases gu
      exact ⟨_,yes,both.1⟩

def LiveRows (p : Prog) (g : ConcGhost) (h : ViewHeap) (rows : Reps) :=
  ∀ log v e, OwnedEntry p h g.pools g.atoms log v e → ∀ row, rows.get e.pid = some row →
    ∀ (j : Nat) sl z, row[j]? = some sl → e.slotVals[j]? = some z →
      LiveTarget g.pools e.pools sl.target → PtrRep sl.rep → PtrSlot h.raw sl.rep z

private theorem slot_safe {rows sl ty z}
    (ih : LiveRows p g h rows)
    (sat : ConcEntrySat p h.raw g.pools log e pd arm)
    (run : slot rows pd.isCopy arm ty = some sl) (lv : LiveTarget g.pools e.pools sl.target)
    (pr : PtrRep sl.rep)
    (val : ConcValSat p h.raw g.pools log e.armInst (ty.mapPool e.ref) z)
    (vis : ValVisible p h g.pools g.atoms log e.armInst v v (ty.mapPool e.ref) z) :
    PtrSlot h.raw sl.rep z := by
  cases ty <;> try cases run
  all_goals try cases lv
  case bits r => cases r <;> cases run; cases lv
  case ptr t o l u =>
    cases o with
    | cell =>
      rw [slot] at run
      split at run <;> cases run; cases lv
    | pool r d =>
      cases d with
      | true => cases run
      | false =>
        rw [slot] at run
        split at run
        case isFalse => cases run
        have live := slotPool (e := e) run lv
        cases z <;> try exact False.elim val
        obtain ⟨_,_,_,_,_,_,low,high,_⟩ := val
        have lt := strict sat (by assumption) low high
        obtain ⟨_,_,_,get,_,hi,_,back⟩ := vis
        specialize live _ get
        rw [high] at hi; cases hi
        obtain ⟨b,gb,alive,_,bound,_⟩ := (back live).block
        exact .inr ⟨_,_,b,rfl,gb,alive lt,Nat.lt_of_lt_of_le lt bound⟩
  case closure r sid idx xs =>
    rw [slot] at run
    have live := slotPool (e := e) run lv
    cases z <;> try exact False.elim val
    obtain ⟨_,_,_,cl,_,_,_,_,_,_,_,_,_,_,_,get,spec,_,_,back⟩ := vis
    specialize live _ get
    obtain ⟨b,gb,alive,_,bound,_⟩ := (back live).block
    exact .inr ⟨_,_,b,rfl,gb,alive (Nat.lt_add_of_pos_right spec.pos),
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right spec.pos) bound⟩
  case packSlot k ps pv j d o =>
    cases d <;> cases o <;> try cases run
    rw [slot] at run
    obtain ⟨row,gr,r1⟩ := option_bind_some run
    obtain ⟨a,ga,r2⟩ := option_bind_some r1
    obtain ⟨inner,⟨_,qs,_,_,id,mp,dom⟩,atSlot,own⟩ := vis
    rw [listGet_eq] at atSlot
    rw [← id] at gr
    split at r2
    · rename_i j' target
      obtain ⟨ref,gref,r3⟩ := option_bind_some r2
      obtain ⟨src,gs,r4⟩ := option_bind_some r3
      cases r4
      rw [listGet_eq] at gref
      have mg : (ps.map e.ref)[j']? = some (e.ref ref) := by
        rw [List.getElem?_map,gref]; rfl
      obtain ⟨_,get,hit⟩ := (mapM_inv mp).2 _ _ mg
      have live := slotPool (e := e) gs lv _ hit
      apply ih _ _ _ own _ gr _ _ _ ga atSlot _ pr
      rw [target]
      rw [dom.eq] at get
      intro q eq
      cases Option.some.inj (eq.symm.trans get); exact live
    cases r2
    apply ih _ _ _ own _ gr _ _ _ ga atSlot _ pr
    cases tg : sl.target with
    | none => rw [tg] at lv; cases lv
    | some t =>
      cases t with
      | static => trivial
      | param => exact False.elim (by apply ‹∀ i, sl.target ≠ some (.param i)› _ tg)

private theorem data_slot {j : Nat} {ts xs z}
    (sat : ConcPayloadSat p h.raw pools log i ts xs)
    (get : xs[j]? = some z) (ty : ts[j]? = none) : z = .word 0 := by
  induction sat generalizing j with
  | nil => cases get
  | pad _ ih =>
    cases j with
    | zero => cases get; rfl
    | succ j => exact ih (j := j) get rfl
  | cons _ _ ih =>
    cases j with
    | zero => cases ty
    | succ j => exact ih (j := j) get ty

private theorem owned_values (own : OwnedEntry p h pools atoms log v e)
    (sat : ConcEntrySat p h.raw pools log e pd arm) {j ty z}
    (get : listGet arm.valTypes j = some ty) (slot : listGet e.slotVals j = some z) :
    ValVisible p h pools atoms log e.armInst v v (ty.mapPool e.ref) z := by
  obtain ⟨d,a,sat',values⟩ := own.unfold
  have eq := sat'.decl.symm.trans sat.decl
  cases eq
  cases sat'.arm.symm.trans sat.arm
  obtain ⟨ptr,tags,subs⟩ := values j ty z get slot
  generalize ty.mapPool e.ref = t at ptr tags subs ⊢
  cases t with
  | packTag k us pv o =>
    obtain ⟨inner,n,hx,ref,idx,owned,ro⟩ := tags k us pv o rfl
    subst hx
    refine ⟨inner,ref,idx,?_⟩
    cases o with
    | own => exact owned rfl
    | ro r => exact ro r rfl
  | packSlot k us pv n d o =>
    obtain ⟨inner,ref,atSlot,owned,ro⟩ := subs k us pv n d o rfl
    cases d <;> refine ⟨inner,ref,atSlot,?_⟩
    · cases o with
      | own => exact owned rfl
      | ro r => exact ro r rfl
    · cases o with
      | own => exact owned rfl
      | ro r => exact ro r rfl
  | _ => exact ptr

private theorem safe_rows (g : ConcGhost) (h : ViewHeap) (idx : index p = some env) :
    LiveRows p g h env.reps := by
  apply Storage.indexed_rows idx
  · intro _ _ en _ _ get; unfold Table.get at get; cases n : (en.pid+1).log2 <;> rw [n] at get <;> cases get
  intro rows k pd slots ih decl run log v e own row gr j sl z gs gz lv pr
  by_cases eq : e.pid = k
  · subst k
    rw [Table.get_put_same] at gr; cases gr
    rw [List.getElem?_toArray] at gs
    obtain ⟨d,arm,sat,_⟩ := own.unfold
    cases sat.decl.symm.trans decl
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    obtain ⟨past,ext,pl,_⟩ := sat.payload
    cases gt : arm.valTypes[j]? with
    | none =>
      have fits := (storage_sound run).fits arm mem j sl.rep (by rw [List.getElem?_map,gs]; rfl)
      rw [SlotFits,gt] at fits
      rcases fits with wd | opt
      · rw [wd] at pr; rcases pr with bad|bad <;> cases bad
      exact .inl ⟨opt,data_slot pl gz (by rw [List.getElem?_map,gt]; rfl)⟩
    | some ty =>
      obtain ⟨src,run',same⟩ := target_slot run mem gs pr gt
      have live : LiveTarget g.pools e.pools src.target := same ▸ lv
      have val := payload_at (val := ty.mapPool e.ref) pl gz (by rw [List.getElem?_map,gt]; rfl)
      have vis := owned_values own sat ((listGet_eq ..).trans gt) ((listGet_eq ..).trans gz)
      have fits := (storage_sound run).fits arm mem j sl.rep (by rw [List.getElem?_map,gs]; rfl)
      rw [SlotFits,gt] at fits
      obtain ⟨_,eq,wid⟩ := fits
      rw [run'] at eq; cases eq
      rcases wid with eq|⟨_,wd⟩|⟨ptr,opt⟩
      · rw [← eq] at pr ⊢; exact slot_safe ih sat run' live pr (val.mono_log ext) vis
      · rw [wd] at pr; rcases pr with bad | bad <;> cases bad
      rcases slot_safe ih sat run' live (.inl ptr) (val.mono_log ext) vis with null | non
      · cases ptr.symm.trans null.1
      exact .inr non
  rw [Table.get_put_ne _ _ eq] at gr
  exact ih _ _ _ own _ gr j sl z gs gz lv pr

namespace Phi

theorem hidden {cs : List C} {c : C} (mem : c ∈ cs)
    (all : Resources p g h tid frame v i cs w) :
    ∃ x, Resource p g h tid frame v i c x ∧ Factor x w := by
  induction cs generalizing w with
  | nil => cases mem
  | cons d cs ih =>
    cases all with
    | cons hd tl op =>
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨_,hd,_,op⟩
      obtain ⟨x,ok,fac⟩ := ih m tl
      exact ⟨_,ok,fac.trans ⟨_,(PCM.op_comm ..).trans op⟩⟩

theorem sameEntry {i i' : Inst} {e e' k ps ps' pv pv'}
    (a : LogRef log i k ps pv e) (b : LogRef log i' k ps' pv' e')
    (eq : i.evalNom .pack pv = i'.evalNom .pack pv') : e = e' := by
  obtain ⟨_,ia,ga,_⟩ := a
  obtain ⟨_,ib,gb,_⟩ := b
  cases ia.symm.trans (eq.trans ib)
  exact Option.some.inj (ga.symm.trans gb)

end Phi

theorem memLive {ty m}
    (cap : Resource p g h tid frame v i (.mem ty c lo hi m) w) :
    ∃ r, i.byteRange c lo hi = some r ∧ r.live h.raw := by
  cases cap with
  | flat _ good =>
    cases m with
    | read => cases good
    | uninit =>
      obtain ⟨_,_,sp⟩ := good
      exact ⟨_,sp.1,sp.2.2.1⟩
  | copy sp _ _ _ | own sp _ _ _ => exact ⟨_,sp.1,sp.2.2.1⟩

theorem cellSlot
    (sat : ConcEntrySat p h.raw g.pools g.log e pd arm)
    (caps : Resources p g h tid frame v e.armInst (e.caps arm) e.innerWorld)
    (owns : owned arm c (some lo) = true)
    (cell : e.armInst.evalNom .cell c = some l) (first : e.armInst.evalPos lo = some off) :
    PtrSlot h.raw .ptr (.ptr l off) := by
  have usable {u r} (nz : strictRange arm lo u = true)
      (get : e.armInst.byteRange c lo u = some r) (live : r.live h.raw) :
      PtrSlot h.raw .ptr (.ptr l off) := by
    obtain ⟨ce,le,ue⟩ := byteRange_inv get
    have lt := strict sat nz le ue
    obtain ⟨b,hb,alive,_,bound⟩ := live
    rw [Option.some.inj (cell.symm.trans ce),Option.some.inj (first.symm.trans le)]
    exact .inr ⟨_,_,b,rfl,hb,alive lt,Nat.lt_of_lt_of_le lt bound⟩
  obtain ⟨ty,m,ok⟩ := any_true.mp owns
  obtain ⟨_,cap,_⟩ := Phi.hidden (mem_map_of_mem (CapTy.mapPool e.ref) m) caps
  cases ty <;> try cases ok
  case base =>
    obtain ⟨eq,start⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.beq_eq.mp eq
    cases of_decide_eq_true start
    cases cap with
    | flat _ valid =>
      obtain ⟨r,b,get,hb,live,_,_,pos,zero,_⟩ := valid
      obtain ⟨ce,le,_⟩ := byteRange_inv get
      rw [Option.some.inj (cell.symm.trans ce),Option.some.inj (first.symm.trans le),zero]
      exact .inr ⟨_,_,b,rfl,hb,live,pos⟩
  case mem | atomic =>
    obtain ⟨pair,start⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨eq,nz⟩ := Bool.and_eq_true_iff.mp pair
    cases Nat.beq_eq.mp eq
    cases of_decide_eq_true start
    first
    | obtain ⟨_,get,live⟩ := memLive cap
      exact usable nz get live
    | cases cap with
      | flat _ valid =>
        obtain ⟨_,_,get,live,_⟩ := valid
        exact usable nz get live

theorem nestedCaps {inner d a j}
    (idx : index p = some env)
    (ok : validArm env pd arm = true)
    (caps : Resources p g h tid frame v e.armInst (e.caps arm) e.innerWorld)
    (mem : ValTy.packSlot k ps pv j false .own ∈ arm.valTypes)
    (ref : LogRef g.log e.armInst k (ps.map e.ref) pv inner)
    (sat : ConcEntrySat p h.raw g.pools g.log inner d a) :
    Resources p g h tid frame v inner.armInst (inner.caps a) inner.innerWorld := by
  cases cp : d.isCopy with
  | true =>
    have ma := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    rw [sat.cartesian cp,PackEntry.caps,List.isEmpty_iff.mp (allTrue.mp cp a ma)]
    exact .nil
  | false =>
    unfold validArm at ok
    obtain ⟨_,run⟩ := present ok
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    have sub := allTrue.mp (passed run) _ mem
    have eq := index_packs idx k
    have ⟨_,_,_,key,_⟩ := ref
    rw [← key,sat.decl] at eq
    rw [key] at eq
    dsimp only at sub
    rw [eq,Option.any_some,cp] at sub
    obtain ⟨c,m,eq⟩ := any_true.mp (show _ from sub)
    cases of_decide_eq_true eq
    obtain ⟨_,cap,_⟩ := Phi.hidden (mem_map_of_mem (CapTy.mapPool e.ref) m) caps
    cases cap with
    | flat _ no => cases no
    | packCap other sat' _ cs _ =>
      cases Phi.sameEntry ref other rfl
      cases sat'.decl.symm.trans sat.decl
      cases sat'.arm.symm.trans sat.arm
      exact cs

/-- A word respects its niche, a pointer names a byte in a live allocation. -/
def Fitted (ww : WordWidth) (raw : RawHeap) (rep : SlotRep) (z : RawVal) : Prop :=
  match rep with
  | .word _ => ∃ n, raw.slotWord ww rep z = some n
  | _ => PtrSlot raw rep z

theorem widen {src} (ok : Fitted ww h.raw src z) (le : Widens src rep) :
    Fitted ww h.raw rep z := by
  rcases le with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ok
  · obtain ⟨_,get⟩ := ok
    cases z <;> try cases get
    have lt := RawHeap.slotWord_bound get
    rw [RawHeap.slotWord] at get
    split at get <;> cases get
    exact ⟨_,slotWord_plain lt⟩
  · rcases ok with ⟨bad,_⟩|ptr
    · cases bad
    exact .inr ptr

def LocalRows (p : Prog) (g : ConcGhost) (h : ViewHeap) (rows : Reps) :=
  ∀ tid frame v e pd arm, ConcEntrySat p h.raw g.pools g.log e pd arm →
    OwnedEntry p h g.pools g.atoms g.log v e →
    Resources p g h tid frame v e.armInst (e.caps arm) e.innerWorld →
    ∀ row, rows.get e.pid = some row → ∀ (j : Nat) sl z,
      row[j]? = some sl → e.slotVals[j]? = some z →
      (PtrRep sl.rep → sl.target = none) → Fitted p.wordWidth h.raw sl.rep z

private theorem poolMissing {r copy sl} (ok : poolSlot copy r = some sl)
    (miss : sl.target = none) : False := by
  cases r <;> cases copy <;> cases ok <;> cases miss

private theorem lookupIn {α} {xs : List (Nat × α)} {n v} (h : xs.lookup n = some v) : (n,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    obtain ⟨k,z⟩ := a
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases Nat.beq_eq.mp e; cases h; exact .head _
    exact .tail _ (ih h)

private theorem slotFit {rows sl ty} (idx : index p = some env)
    (code : CodeAddrsOk p h.raw.codeAddrs) (wf : h.raw.wellFormed p.wordWidth = true) (ih : LocalRows p g h rows)
    (sat : ConcEntrySat p h.raw g.pools g.log e pd arm)
    (ok : validArm env pd arm = true)
    (caps : Resources p g h tid frame v e.armInst (e.caps arm) e.innerWorld)
    (mem : ty ∈ arm.valTypes)
    (run : slot rows pd.isCopy arm ty = some sl)
    (miss : PtrRep sl.rep → sl.target = none)
    (val : ConcValSat p h.raw g.pools g.log e.armInst (ty.mapPool e.ref) z)
    (vis : ValVisible p h g.pools g.atoms g.log e.armInst v v (ty.mapPool e.ref) z) :
    Fitted p.wordWidth h.raw sl.rep z := by
  have pool {r copy} (get : poolSlot copy r = some sl) : False := by
    apply poolMissing get (miss (.inl _))
    cases r <;> cases copy <;> cases get <;> rfl
  cases ty <;> try cases run
  case bits r =>
    obtain ⟨_,_,_,good⟩ := validArm_types ok
    have admitted := (Bool.and_eq_true_iff.mp (good (.bits r) (List.mem_append_left _ mem)).2).2
    have width := congrArg Prog.wordWidth (index_sound idx).prog
    change env.wordWidth = p.wordWidth at width
    change env.wordWidth.admitsBits r = true at admitted
    rw [width] at admitted
    cases r <;> cases run
    cases z with
    | word x =>
      rename_i wd
      refine ⟨_,slotWord_plain (Nat.lt_of_lt_of_le (show x.toNat < 2 ^ wd.bitWidth from val) ?_)⟩
      revert admitted; cases p.wordWidth <;> cases wd <;> decide
    | _ => cases val
  case nz =>
    cases z with
    | word w =>
      have nz : w.toNat ≠ 0 := val.1
      refine ⟨w,?_⟩
      rw [RawHeap.slotWord,decide_eq_false (Nat.not_le_of_lt val.2),Bool.or_false]
      rw [Bool.true_and,ite_eq_right (fun g : (w.toNat == 0) = true => nz (Nat.beq_eq.mp g))]
    | _ => cases val
  case ptr t o l u =>
    cases o with
    | cell c =>
      rw [slot] at run
      split at run <;> cases run
      cases z with
      | ptr loc off =>
        obtain ⟨b,_,_,_,get,cell,low,_⟩ := val
        have ce : e.armInst.evalNom .cell c = some b.loc := cell
        rw [(block_geometry wf get).1] at ce
        exact cellSlot sat caps (by assumption) ce low
      | _ => cases val
    | pool r d =>
      cases d <;> try cases run
      rw [slot] at run
      split at run
      · exact False.elim (pool run)
      cases run
  case closure => exact False.elim (pool run)
  case packSlot k ps pv j d o =>
    cases d <;> cases o <;> try cases run
    rw [slot] at run
    obtain ⟨row,gr,r1⟩ := option_bind_some run
    obtain ⟨src,gs,r2⟩ := option_bind_some r1
    obtain ⟨inner,ref,atSlot,own⟩ := vis
    have ref' := ref.toLogRef
    have ⟨_,_,_,id,_⟩ := ref'
    rw [listGet_eq] at atSlot
    rw [← id] at gr
    obtain ⟨d,a,sat',_⟩ := OwnedEntry.unfold own
    have sub := ih _ _ _ _ _ _ sat' own (nestedCaps idx ok caps mem ref' sat') row gr j src z gs atSlot
    split at r2
    · obtain ⟨_,_,r3⟩ := option_bind_some r2
      obtain ⟨_,pslot,r4⟩ := option_bind_some r3
      cases r4
      exact sub (fun pr => False.elim (poolMissing pslot (miss pr)))
    cases r2
    exact sub miss
  all_goals
    cases z <;> try solve | cases val
    refine ⟨_,slotWord_plain ?_⟩

  all_goals
    first
    | obtain ⟨f,_,_,get,_⟩ := val; exact (code.bounds _ (lookupIn get)).2
    | obtain ⟨a,_,_,pos,lt⟩ := val; exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_left _ _)) lt
    | obtain ⟨_,⟨a,_,_,pos,lt⟩,le⟩ := val
      apply Nat.lt_of_le_of_lt _ lt
      apply Nat.le_trans _ (Nat.le_trans (Nat.le_mul_of_pos_left _ pos) (Nat.le_add_left _ _))
      first | exact le | exact Nat.le_of_lt le

theorem localRows (g : ConcGhost) (idx : index p = some env)
    (packs : packsOK env = true) (code : CodeAddrsOk p h.raw.codeAddrs) (wf : h.raw.wellFormed p.wordWidth = true) : LocalRows p g h env.reps := by
  apply Storage.indexed_rows idx
  · intro _ _ _ en _ _ _ _ _ _ get
    unfold Table.get at get
    cases n : (en.pid+1).log2 <;> rw [n] at get <;> cases get
  intro rows k pd slots ih decl run tid frame v e d arm sat own caps row gr j sl z gs gz miss
  by_cases eq : e.pid = k
  · subst k
    rw [Table.get_put_same] at gr; cases gr
    rw [List.getElem?_toArray] at gs
    cases sat.decl.symm.trans decl
    have mem := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    have ok := (Static.pack_valid idx packs ((index_packs idx _).trans sat.decl)).2 arm mem
    obtain ⟨past,ext,pl,_⟩ := sat.payload
    have fits := (storage_sound run).fits arm mem j sl.rep (by rw [List.getElem?_map,gs]; rfl)
    rw [SlotFits] at fits
    cases gt : arm.valTypes[j]? <;> rw [gt] at fits
    · rw [data_slot pl gz (by rw [List.getElem?_map,gt]; rfl)]
      rcases fits with wd|opt
      · rw [wd]; exact ⟨_,slotWord_plain (by cases p.wordWidth <;> decide)⟩
      rw [opt]; exact .inl ⟨rfl,rfl⟩
    rename_i ty
    obtain ⟨src,run',le⟩ := fits
    have val := payload_at (val := ty.mapPool e.ref) pl gz (by rw [List.getElem?_map,gt]; rfl)
    have vis := owned_values own sat ((listGet_eq ..).trans gt) ((listGet_eq ..).trans gz)
    apply widen _ le
    refine slotFit idx code wf ih sat ok caps (List.mem_of_getElem? gt) run' ?_ (val.mono_log ext) vis
    intro pr
    have out : PtrRep sl.rep := by
      rcases le with eq|⟨wd,_⟩|⟨_,opt⟩
      · exact eq ▸ pr
      · rw [wd] at pr; rcases pr with bad|bad <;> cases bad
      exact .inr opt
    obtain ⟨_,get,same⟩ := target_slot run mem gs out gt
    cases get.symm.trans run'
    exact same.symm.trans (miss out)
  rw [Table.get_put_ne _ _ eq] at gr
  exact ih _ _ _ _ _ _ sat own caps _ gr j sl z gs gz miss

structure Reader (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (g : ConcGhost) (t : ThreadState) (a : Activation) : Prop where
  index : Verify.index p = some env
  heap : ConcHeapSat p s g.log g.pools g.atoms g.globalWorld
  act : ActivationWf p types s.heap g.log g.pools g.atoms t.tid t.frameId t.funcId t.regs
    t.curView t.effView t.hwStack a

variable {a : Activation} {t : ThreadState} {ps : List PoolRef} {ts : List Nat}
  {reps : List SlotRep} {cap : Nat} {pr : PoolRef}

private theorem zipGet {j : Nat} {α β} {xs : List α} {ys : List β} {a b}
    (hx : xs[j]? = some a) (hy : ys[j]? = some b) : (xs.zip ys)[j]? = some (a,b) := by
  induction xs generalizing ys j with
  | nil => cases hx
  | cons x xs ih =>
    cases ys with
    | nil => cases hy
    | cons y ys =>
      cases j with
      | zero => cases hx; cases hy; rfl
      | succ j => exact ih (j := j) hx hy

theorem poolLink (ctx : Reader p types env s g t a) (ok : a.ctx.pool cap pr = true) :
    ∃ pid mode, a.inst.poolId pr = some pid ∧ PoolLive g.pools pid ∧
      PoolModeAt g.pools pid mode ∧
      (mode = .rw → ∀ pe, g.pools.find? pid = some pe → pe.lastWriteView.le t.curView) := by
  unfold Ctx.pool at ok
  split at ok
  · rename_i pool m mode get
    cases of_decide_eq_true ok
    obtain ⟨pid,eq,rest⟩ := ctx.act.linked _ _ get
    exact ⟨pid,mode,eq,rest⟩
  contradiction

private theorem filtered {α β} {f : α → Option β} {u z} {xs : List α}
    (m : u ∈ xs) (get : f u = some z) : z ∈ xs.filterMap f := by
  induction m with
  | head => rw [List.filterMap_cons,get]; exact .head _
  | tail x _ ih =>
    rw [List.filterMap_cons]
    cases f x
    · exact ih
    exact .tail _ ih

theorem targetsLive {row} (ctx : Reader p types env s g t a)
    (ids : ps.mapM a.inst.poolId = some e.pools)
    (get : env.reps.get e.pid = some row)
    (auth : authorities env a.ctx (.pack e.pid ps reps) ts = true)
    {sl : Slot} (mem : sl ∈ row.toList) (someTarget : sl.target ≠ none) :
    LiveTarget g.pools e.pools sl.target := by
  cases target : sl.target with
  | none => exact False.elim (someTarget target)
  | some t' =>
    cases t' with
    | static => trivial
    | param j =>
      intro q atQ
      unfold authorities at auth
      obtain ⟨_,run⟩ := present auth
      obtain ⟨rs,targets,gd⟩ := option_bind_some run
      obtain ⟨_,hit,run⟩ := option_bind_some targets
      cases hit.symm.trans get
      obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp (passed gd)
      let f : Slot → Option Nat := fun r => match r.target with
        | some (.param i) => some i
        | _ => none
      have m := filtered (f := f) (z := j) mem (by unfold f; rw [target])
      obtain ⟨k,atJ⟩ := atMember m
      obtain ⟨pr,atR,id⟩ := (mapM_inv run).2 _ _ atJ
      have bound : k < ts.length := by
        rw [← Nat.beq_eq.mp len]
        exact (List.getElem?_eq_some_iff.mp atR).elim fun h _ => h
      have atCap := List.getElem?_eq_getElem bound
      have ok := allTrue.mp all _ (List.mem_of_getElem? (zipGet atCap atR))
      obtain ⟨pid,_,key,live,_⟩ := poolLink ctx ok
      rw [listGet_eq] at id
      obtain ⟨_,atI,eq⟩ := (mapM_inv ids).2 _ _ id
      cases atI.symm.trans atQ
      cases eq.symm.trans key
      exact live

theorem rowFits {row} (ctx : Reader p types env s g t a)
    (packs : packsOK env = true)
    (ids : ps.mapM a.inst.poolId = some e.pools)
    (get : env.reps.get e.pid = some row)
    (auth : authorities env a.ctx (.pack e.pid ps reps) ts = true)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (caps : Resources p g s.heap tid frame v e.armInst (e.caps arm) e.innerWorld) :
    ∀ (j : Nat) rep z, (row.toList.map Slot.rep)[j]? = some rep → e.slotVals[j]? = some z →
      Fitted p.wordWidth s.heap.raw rep z := by
  have wf := ctx.heap.consistent.geometry
  intro j rep z gr gz
  rw [List.getElem?_map,Array.getElem?_toList] at gr
  cases gs : row[j]? <;> rw [gs] at gr <;> cases gr
  rename_i sl
  letI : Decidable (PtrRep sl.rep) := by unfold PtrRep; infer_instance
  by_cases pr : PtrRep sl.rep ∧ sl.target ≠ none
  · have lv := targetsLive ctx ids get auth
      (List.mem_of_getElem? ((Array.getElem?_toList ..).trans gs)) pr.2
    have ptr := safe_rows g s.heap ctx.index _ _ _ own _ get _ _ _ gs gz lv pr.1
    rcases pr.1 with eq|eq <;> rw [eq] at ptr ⊢ <;> exact ptr
  apply localRows g ctx.index packs ctx.heap.code wf _ _ _ _ _ _ sat own caps _ get _ _ _ gs gz
  intro isPtr
  cases target : sl.target
  · rfl
  exact False.elim (pr ⟨isPtr,by rw [target]; intro eq; cases eq⟩)

theorem live (ctx : Reader p types env s g t a) (packs : packsOK env = true)
    (ids : ps.mapM a.inst.poolId = some e.pools)
    (auth : Authorized env a.ctx (.pack e.pid ps reps))
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (caps : Resources p g s.heap tid frame v e.armInst (e.caps arm) e.innerWorld) :
    Placement.Slots.Live s.heap.raw e.slotVals := by
  obtain ⟨ts,auth⟩ := auth
  have existsRow : ∃ row, env.reps.get e.pid = some row := by
    unfold authorities at auth
    obtain ⟨_,run⟩ := present auth
    obtain ⟨_,tgs,_⟩ := option_bind_some run
    obtain ⟨_,get,_⟩ := option_bind_some tgs
    exact ⟨_,get⟩
  obtain ⟨row,get⟩ := existsRow
  obtain ⟨_,spec⟩ := Storage.row_spec ctx.index sat.decl get
  intro l o mem
  obtain ⟨j,atV⟩ := atMember mem
  have lt : j < (row.toList.map Slot.rep).length := by
    rw [spec.count,← sat.count]
    exact (List.getElem?_eq_some_iff.mp atV).elim fun h _ => h
  have fit := rowFits ctx packs ids get auth sat own caps _ _ _ (List.getElem?_eq_getElem lt) atV
  generalize (row.toList.map Slot.rep)[j] = rep at fit
  cases rep with
  | word => obtain ⟨_,bad⟩ := fit; cases bad
  | ptr | optPtr =>
    rcases fit with ⟨_,bad⟩ | ⟨_,_,_,eq,b,alive,bound⟩
    · cases bad
    cases eq
    exact ⟨_,b,alive,bound⟩

end Decoding

/- Recover exactly the read obligations used by the paired machine.
The concrete book fixes the tags independently of the placement. -/
namespace Bridge
open CallRows Decoding
variable {r : ThreadState} {a : Activation} {ft : FuncTypes} {i one cap l o n : Nat}
  {ty : E} {owner : Owner PoolRef} {lo hi : PosExpr} {pr : PoolRef} {w : WorldPerm}

structure Active (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (g : ConcGhost) (r : ThreadState) (a : Activation) (m : ByteMap) : Prop
    extends Reader p types env s g r a where
  verified : verifyProg p = .ok ()
  schema : schemaOK env = true
  rows : ∀ i ty, a.ctx.val i = some ty → Good env ty
  seen : WorldVisible s.heap a.frameWorld r.curView
  caps : TagCapListLive p s g m r.tid r.frameId r.curView a.inst (a.ctx.liveCaps.map Prod.snd) a.frameWorld
  vals : ∀ rv ty val, a.ctx.val rv = some ty → r.regs.find? rv = some val →
    ValProv p s g m a.inst r.curView (r.effView rv) ty val

private theorem Active.pool (q : Active p types env s g r a m) (ok : a.ctx.pool cap pr = true) :
    ∃ pid, a.inst.poolId pr = some pid ∧ PoolLive g.pools pid ∧
      ∀ pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.lastWriteView.le r.curView := by
  obtain ⟨pid,_,id,live,mode,writes⟩ := poolLink q.toReader ok
  refine ⟨_,id,live,?_⟩
  intro pe get rwM
  rcases mode with ⟨zero,_⟩ | ⟨_,find,md⟩
  · rw [zero,q.heap.loans.static] at get; cases get
  cases get.symm.trans find
  exact writes (md.symm.trans rwM) _ get

private theorem readMode {i : Inst} {q m} (eq : i.readMode m = some q) : q.isReadable = true := by
  cases m with
  | imm => cases eq; rfl
  | share u =>
    rw [Inst.readMode] at eq
    cases z : i.evalShare u <;> rw [z] at eq <;> cases eq; rfl

theorem readRange {h : ViewHeap} {v : View} {i : Inst} {off m} (seen : WorldVisible h w v)
    (rw : ByteRange.readWorld ⟨l,off,off+n⟩ i m = some w) :
    RangeVisible h ⟨l,off,off+n⟩ v := by
  constructor
  intro k low high
  apply seen _ _ (.inl _)
  unfold ByteRange.readWorld at rw
  split at rw
  · rename_i eq
    rw [Nat.beq_eq.mp eq] at low
    exact False.elim (Nat.not_lt_of_ge low high)
  cases eq : i.readMode m <;> rw [eq] at rw <;> cases rw
  rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩]
  exact readMode eq

theorem addressInv {x : Ctx} {r one} (get : address env x r one = some ⟨ty,owner,lo,hi⟩) :
    x.val r = some (.ptr ty owner lo hi) ∧
    ∃ n, env.sizeOfElem ty = some n ∧ x.val one = some (.isOne n lo hi) := by
  obtain ⟨v,hv,rest⟩ := option_bind_some get
  cases v <;> try contradiction
  obtain ⟨n,size,rest⟩ := option_bind_some rest
  obtain ⟨_,gd,res⟩ := option_bind_some rest
  cases res
  exact ⟨hv,n,size,of_decide_eq_true (passed gd)⟩

private theorem first {cover : Loc → Nat → Prop} {h₁ : Nat} (tag : TagRangeLive p s g m tid frameId cur ex cover ⟨l,o,h₁⟩ u inner) (lt : o < h₁) :
    ∃ x, TagElemLive p s g m tid frameId cur ex cover l o u x := by
  cases tag with
  | nil => exact False.elim (Nat.lt_irrefl _ lt)
  | cons _ _ hd _ _ => exact ⟨_,hd⟩

private theorem Active.site (q : Active p types env s g r a m)
    (ad : address env a.ctx i one = some ⟨ty,owner,lo,hi⟩)
    (back : Backed a.ctx ty lo hi owner) (ptr : r.ptr i = some (l,o))
    (size : ty.byteSize? p.wordWidth p.schema = some n) :
    RangeVisible s.heap ⟨l,o,o+n⟩ (match owner with | .cell _ => r.curView | .pool .. => r.effView i) ∧
    ∃ cover et, resolveElem a.inst.poolId ty = some et ∧ ∃ tid frame v ex x,
      TagElemLive p s g m tid frame v ex cover l o et x := by
  obtain ⟨val,_,sz,oneV⟩ := addressInv ad
  rw [index_sizeOfElem q.index] at sz
  cases size.symm.trans sz
  obtain ⟨x,reg,sat,vis⟩ := q.act.regsSat _ _ val
  rw [ThreadState.ptr,reg] at ptr
  cases x <;> try contradiction
  cases ptr
  obtain ⟨z,_,interval,_⟩ := q.act.regsSat _ _ oneV
  cases z <;> try contradiction
  obtain ⟨_,low,high,pos,_⟩ := interval
  rw [Nat.mul_one] at high
  obtain ⟨blk,_,_,_,block,own,atLo,_⟩ := sat
  cases atLo.symm.trans low
  have lt : o < o+n := Nat.lt_add_of_pos_right pos
  cases owner with
  | cell cell =>
    obtain ⟨k,share,key⟩ := back
    have mem := mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr key)
    obtain ⟨_,tag,_,op⟩ := q.caps.mem mem
    have seen := (WorldVisible.factor op q.seen).1
    have loc : a.inst.evalNom .cell cell = some l := by
      rw [← (block_geometry q.heap.consistent.geometry block).1]; exact own
    have br : a.inst.byteRange cell lo hi = some ⟨l,o,o+n⟩ := by
      rw [Inst.byteRange,loc,Option.bind_eq_bind,Option.bind_some]
      rw [atLo,Option.bind_eq_bind,Option.bind_some]
      rw [high,Option.bind_some]
      rw [guard,ite_eq_left (Nat.le_of_lt lt)]; rfl
    cases tag with
    | other _ _ _ bad => cases bad
    | memCopy sp _ rd range =>
      cases br.symm.trans sp.1
      exact ⟨readRange seen rd,_,_,sp.2.1,_,_,_,_,first range lt⟩
    | memOwn sp _ range join =>
      cases br.symm.trans sp.1
      refine ⟨?_,_,_,sp.2.1,_,_,_,_,first range lt⟩
      constructor
      intro k a b
      apply (WorldVisible.factor join seen).1 _ _ (.inl _)
      rw [ByteRange.world,slotRange,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨a,b⟩]
      rfl
  | pool pr dep =>
    obtain ⟨k,key⟩ := back
    obtain ⟨pid,id,live,writes⟩ := q.pool key
    obtain ⟨_,_,_,id',_,stop,res,_⟩ := vis
    cases id.symm.trans id'
    cases high.symm.trans stop
    have le : (if dep then r.effView i else r.curView).le (r.effView i) := by
      cases dep
      · exact View.left _ _
      exact View.refl _
    obtain ⟨_,_,_,_,rv,_,range⟩ := (q.vals _ _ _ val reg) pid _ _ _ id live atLo high res
    have seen := rv.mono (poolView.le le (fun pe h md => View.trans (writes pe h md) (View.left _ _)))
    exact ⟨seen,_,_,res,_,_,_,_,first range lt⟩

variable {sig : FuncSig}

theorem nodup {xs} (uniq : unique xs = true) : xs.Nodup := by
  obtain ⟨_,get⟩ := present uniq
  have nd := Table.make_keys_unique get
  have eq : (xs.map (fun x => (x,()))).map Prod.fst = xs := by
    clear get nd uniq
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.map_cons,List.map_cons,ih]
  rw [eq] at nd; exact nd

theorem uniqueSig (ok : validSig env sig = true) :
    sig.quant.forallNoms.pool.Nodup ∧ sig.quant.forallPos.Nodup := by
  unfold validSig at ok
  have someRun {x : Option Unit} (h : x.isSome = true) : ∃ v, x = some v := by
    cases x <;> first | exact ⟨_,rfl⟩ | cases h
  obtain ⟨_,run⟩ := someRun ok
  obtain ⟨_,sc,run⟩ := option_bind_some run
  obtain ⟨_,gd,_⟩ := option_bind_some run
  obtain ⟨names,pos⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1
  unfold FuncQuant.scope? at sc
  split at sc <;> cases sc
  iterate 4 obtain ⟨names,_⟩ := Bool.and_eq_true_iff.mp names
  exact ⟨nodup (Bool.and_eq_true_iff.mp names).2,
    nodup pos⟩

theorem poolAt {xs : List (Nat × PoolRef)} {n v j}
    (nd : (xs.map Prod.fst).Nodup) (get : listGet xs j = some v)
    (key : listGet (xs.map Prod.fst) j = some n) : xs.lookup n = some v.2 := by
  induction xs generalizing j with
  | nil => cases j <;> cases get
  | cons x xs ih =>
    cases j with
    | zero =>
      cases get; cases key
      dsimp only [List.lookup]; rw [nat_beq_self]
    | succ j =>
      have ne : (n == x.1) = false := Bool.eq_false_iff.mpr fun e =>
        (List.nodup_cons.mp nd).1 (Nat.beq_eq.mp e ▸
          List.mem_of_getElem? ((listGet_eq _ j).symm.trans key))
      dsimp only [List.lookup]; rw [ne]
      exact ih (List.nodup_cons.mp nd).2 get key

private theorem sigValid (idx : index p = some env) (verified : verifyProg p = .ok ())
    {k} (hit : env.sigIndex.get k = some sig) : validSig env sig = true := by
  rw [verifyProg,idx] at verified
  obtain ⟨sigs,_⟩ := pass (pass (pass (pass verified).2).2).2
  have mem := (Table.make_get_mem (index_sound idx).sigs _ _).mp hit
  rw [← (index_sound idx).prog] at mem
  exact allOk ((Bool.not_eq_false' _).mp sigs) _ mem

private theorem readPrefix {h : RawHeap} {n xs ys}
    (read : h.readBytes l o n = some (xs ++ ys)) :
    h.readBytes l o xs.length = some xs := by
  have len := Provenance.readSize read
  rw [List.length_append] at len
  have le : xs.length ≤ n := len ▸ Nat.le_add_right _ _
  unfold RawHeap.readBytes at read ⊢
  cases get : h.getBlock l <;> rw [get] at read <;> try contradiction
  dsimp only at read ⊢
  split at read <;> try contradiction
  rename_i ok
  have eq := congrArg (List.take xs.length) (Placement.Provenance.collected read)
  rw [List.take_take,Nat.min_eq_left le,← List.map_take,List.take_left] at eq
  rw [ite_eq_left ⟨ok.1,Nat.le_trans (Nat.add_le_add_left le _) ok.2.1,ok.2.2⟩,eq]
  exact RawHeap.collect_map _

private theorem codeSlot {rs vs bs w}
    (enc : s.heap.raw.slotBytes p.wordWidth rs (.word w :: vs) = some bs)
    (read : s.heap.raw.readBytes l o (rs.length * p.wordWidth.byteWidth) = some bs)
    (tags : (Book m []).range l o (Provenance.slotData p.wordWidth rs (.word w :: vs))) :
    PlainAt (Book m z) s.heap.raw l o p.wordWidth.byteWidth := by
  cases rs with
  | nil => cases enc
  | cons rep rs =>
    obtain ⟨word,slot,rest⟩ := option_bind_some enc
    obtain ⟨_,_,out⟩ := option_bind_some rest
    cases out
    have eq : word = w ∧ Provenance.slot p.wordWidth rep (.word w) = (encodeWidth p.wordWidth.intWidth w).map .raw := by
      cases rep <;> rw [RawHeap.slotWord] at slot <;> try cases slot
      all_goals split at slot <;> cases slot <;> exact ⟨rfl,rfl⟩
    have rd := readPrefix read
    rw [eq.1,encodeWidth_length] at rd
    refine ⟨_,rd,?_⟩
    rw [Provenance.slotData,eq.2] at tags
    intro j d hit
    exact tags j d ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1).trans hit)

/-- The first field of the environment holds the code pack. Its payload
starts with a function word even when the physical pack has trailing slots. -/
private theorem closureCode {i₀ : Inst} {sid idx xs ty ps cl k reps pd code sig impl ep args a b cov}
    (spec : ClosureSpec p pr sid idx xs ty ps cl k reps pd code sig impl ep args a b)
    (res : resolveElem i₀.poolId (.data ty ps) = some u)
    (tags : TagRangeLive p s g m 0 0 cur false cov ⟨l,o,o+cl.byteSize⟩ u inner) :
    (∀ b, o ≤ b → b < o + cl.byteSize → cov l b) ∧ PlainAt (Book m z) s.heap.raw l o p.wordWidth.byteWidth := by
  obtain ⟨_,_,out⟩ := option_bind_some res
  cases out
  obtain ⟨_,hd⟩ := first tags (Nat.lt_add_of_pos_right spec.pos)
  cases hd with
  | data decl _ cover _ disc arm _ fields =>
    cases Option.some.inj (decl.symm.trans spec.layout)
    refine ⟨cover,?_⟩
    rw [spec.disc,RawHeap.discArm] at disc
    cases disc
    obtain ⟨_,_,arms⟩ := spec.headField
    rw [arms,listGet_eq,List.getElem?_cons_zero] at arm
    cases arm
    cases fields with
    | cons resolve field _ _ =>
      change some (ElemTy.pack k [] reps) = some _ at resolve
      cases resolve
      cases field with
      | @pack _ _ _ _ _ _ _ en decl a _ _ _ sat _ _ _ _ enc rd labels _ _ _ _ =>
        cases Option.some.inj (sat.decl.symm.trans spec.pack)
        obtain ⟨q,zs,cs,shape⟩ := spec.packArm
        have atArm := sat.arm
        rw [shape,listGet_eq] at atArm
        cases j : en.armIdx with
        | succ => rw [j,List.getElem?_cons_succ,List.getElem?_nil] at atArm; cases atArm
        | zero =>
          rw [j,List.getElem?_cons_zero] at atArm
          cases atArm
          obtain ⟨_,_,pay,_⟩ := sat.payload
          change ConcPayloadSat _ _ _ _ _ [.fnPtr code] en.slotVals at pay
          generalize en.slotVals = vs at pay enc labels
          cases pay with
          | cons sat _ =>
            cases ‹RawVal› <;> try cases sat
            exact codeSlot enc rd labels

private theorem Active.code {σ fs vs cs y} (q : Active p types env s g r a m)
    (ptr : r.ptr i = some (l,o)) (res : Verify.resolve env a.ctx σ (.closure i) = some (sig,fs))
    (args : inputs a.ctx sig vs cs σ = some y) :
    ∃ pid, (a.frameWorld.lookup (.poolCap pid)).isReadable = true ∧
      RangeVisible s.heap ⟨l,o,o+p.wordWidth.byteWidth⟩ (r.effView i) ∧ PlainAt (Book m z) s.heap.raw l o p.wordWidth.byteWidth ∧
      ∀ b, o ≤ b → b < o+p.wordWidth.byteWidth → PoolByteIn s.heap.raw g.pools pid l b := by
  obtain ⟨v,val,run⟩ := option_bind_some res
  cases v <;> try contradiction
  rename_i pr sid idx xs
  obtain ⟨x,reg,_,vis⟩ := q.act.regsSat _ _ val
  rw [ThreadState.ptr,reg] at ptr
  cases x <;> try contradiction
  cases ptr
  obtain ⟨pid,_,_,_,_,_,_,_,_,_,ep,_,_,_,_,id,spec,_,_,_⟩ := vis
  obtain ⟨_,gs,run⟩ := option_bind_some run
  have hit := (index_sigs q.index _).trans spec.sigGet
  cases hit.symm.trans gs
  obtain ⟨_,ties,out⟩ := option_bind_some run
  cases out
  have gd := q.rows _ _ val sig hit
  rw [spec.envGet,Option.any_some] at gd
  obtain ⟨cap,mem,test⟩ := any_true.mp gd
  cases cap <;> try cases test
  case poolCap ref share md =>
    cases ref <;> try cases test
    cases Nat.beq_eq.mp test
    obtain ⟨_,guarded,run⟩ := option_bind_some args
    obtain ⟨ys,mapped,consume⟩ := option_bind_some run
    have inst := (Bool.and_eq_true_iff.mp (passed guarded)).1
    iterate 7 obtain ⟨inst,_⟩ := Bool.and_eq_true_iff.mp inst
    have keys : σ.pools.map Prod.fst = sig.quant.forallNoms.pool :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp inst).2
    have tie := (Bool.and_eq_true_iff.mp (passed ties)).1
    dsimp only at tie
    cases eq : listGet σ.pools idx <;> rw [eq] at tie
    · cases tie
    have look := poolAt (xs := σ.pools) (by rw [keys]; exact (uniqueSig (sigValid q.index q.verified hit)).1)
      eq (n := ep) (by rw [keys]; exact spec.envGet)
    rw [of_decide_eq_true tie] at look
    obtain ⟨j,atCap⟩ := atMember mem
    obtain ⟨_,get,sub⟩ := (mapM_inv mapped).2 _ _ atCap
    obtain ⟨_,_,done⟩ := option_bind_some sub
    cases done
    rw [PoolRef.subst,look] at get
    obtain ⟨len,order⟩ := Ctx.consume_liveCaps consume
    have lt : j < cs.length := by
      rw [len]
      exact (List.getElem?_eq_some_iff.mp get).elim fun h _ => h
    have capAt := Ctx.mem_liveCaps.mp (permForward order.symm (List.mem_append.mpr
      (.inl (List.mem_of_getElem? (zipGet (List.getElem?_eq_getElem lt) get)))))
    have ok : a.ctx.pool cs[j] pr = true := by
      rw [Ctx.pool,capAt]; exact decide_eq_true rfl
    obtain ⟨_,id',live,writes⟩ := q.pool ok
    cases id.symm.trans id'
    obtain ⟨_,_,cl,k,reps,_,_,_,_,_,_,_,_,_,_,decl,res,_,_,rv,_,tags⟩ :=
      q.vals _ _ _ val reg pid id live
    have visible := rv.mono (poolView.le (View.refl _) writes)
    have lay := Static.layout_of_get q.index q.schema ((index_layouts q.index _).trans decl.layout)
    obtain ⟨rest,pads,arms⟩ := decl.headField
    have sel : listGet cl.arms 0 = some ⟨⟨0,.pack k [] reps⟩::rest,pads⟩ := by rw [arms]; rfl
    obtain ⟨n,geo,pos,bd⟩ := fieldGeometry (layout_arm lay sel).1 (k := 0) rfl
    have sz := geo.size
    rw [index_sizeOfElem q.index] at sz
    change some (reps.length * p.wordWidth.byteWidth) = some n at sz
    cases sz
    have le : p.wordWidth.byteWidth ≤ cl.byteSize := by
      cases reps with
      | nil => rw [List.length_nil,Nat.zero_mul] at pos; cases pos
      | cons =>
        rw [Nat.zero_add,List.length_cons,Nat.succ_mul] at bd
        exact Nat.le_trans (Nat.le_add_left _ _) bd
    obtain ⟨cover,plain⟩ := closureCode (z := z) decl res tags
    have bound := Nat.add_le_add_left le o
    refine ⟨pid,?_,⟨fun j lo hi => Nat.le_trans (visible.caught j lo
      (Nat.lt_of_lt_of_le hi bound)) (View.left _ _ _)⟩,plain,
      fun j lo hi => cover j lo (Nat.lt_of_lt_of_le hi bound)⟩
    obtain ⟨_,tag,part⟩ := q.caps.mem (mem_map_of_mem Prod.snd (Ctx.mem_liveCaps.mpr capAt))
    apply part.readable
    cases tag with
    | other den _ _ _ =>
      obtain ⟨_,atPool,run⟩ := option_bind_some den
      cases id.symm.trans atPool
      obtain ⟨_,mode,eq⟩ := option_bind_some run
      cases eq
      rw [WorldPerm.poolCapPerm,SortedFinMap.lookup_singleton_eq]
      exact readMode mode

private theorem Active.leaf (q : Active p types env s g r a m)
    (ad : address env a.ctx i one = some ⟨ty,owner,lo,hi⟩)
    (back : Backed a.ctx ty lo hi owner) (ptr : r.ptr i = some (l,o))
    (size : ty.byteSize? p.wordWidth [] = some n) :
    Loan p.wordWidth (Book m z) s.heap (r.effView i) l o n ty (Authorized env a.ctx ty) := by
  have sz : ty.byteSize? p.wordWidth p.schema = some n := by
    cases ty <;> first | exact size | cases size
  obtain ⟨vis,w,u,res,_,_,_,_,_,tag⟩ := q.site ad back ptr sz
  have seen := vis.mono (v' := r.effView i) (by cases owner; exact View.left _ _; exact View.refl _)
  refine ⟨seen,?_⟩
  cases ty with
  | data => cases size
  | bits =>
    cases res; cases size
    cases tag with
    | bits _ plain =>
      obtain ⟨_,read,tags⟩ := plain
      exact ⟨_,_,read,tags,rfl⟩
  | pack k ps rs =>
    cases size
    obtain ⟨_,ids,eq⟩ := option_bind_some res
    cases eq
    cases tag with
    | pack _ _ sat dom _ _ _ enc rd labels _ own _ caps =>
      rw [dom.eq] at ids
      exact ⟨_,_,rd,labels,_,enc,rfl,fun auth => Decoding.live q.toReader
        (checkedPacks q.index q.verified) ids auth sat own caps.toCapListVis⟩

private theorem Active.phase {cell atTy} (q : Active p types env s g r a m)
    (val : a.ctx.val i = some (.ptr ty (.cell cell) lo hi))
    (back : Backed a.ctx ty lo hi (.cell cell)) (ptr : r.ptr i = some (l,o))
    (elem : atomicElem env atTy = some ty)
    (test : ∃ n, env.sizeOfElem ty = some n ∧ a.ctx.isV one (.isOne n lo hi) = true) :
    ByteRange.aligned ⟨l,o,o+(atTy.byteWidth p.wordWidth)⟩ s.heap.raw (atTy.byteWidth p.wordWidth) ∧
    RangeVisible s.heap ⟨l,o,o+(atTy.byteWidth p.wordWidth)⟩ r.curView ∧
    ∃ xs, s.heap.raw.readBytes l o (atTy.byteWidth p.wordWidth) = some xs := by
  obtain ⟨n,size,oneV⟩ := test
  have ad : address env a.ctx i one = some ⟨ty,.cell cell,lo,hi⟩ := by
    rw [address,val,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [size,Option.bind_eq_bind,Option.bind_some,oneV]; rfl
  have sz : ty.byteSize? p.wordWidth p.schema = some (atTy.byteWidth p.wordWidth) := by
    cases atTy with
    | scalar => rw [atomicElem] at elem; split at elem <;> cases elem; rfl
    | pair128 =>
      obtain ⟨cl,get,run⟩ := option_bind_some elem
      obtain ⟨_,gd,out⟩ := option_bind_some run
      cases out
      have n := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed gd)).1).1).1).2
      rw [ElemTy.byteSize?,← index_layouts q.index,get,Option.map_some,n]; rfl
    | ptr =>
      obtain ⟨_,_,run⟩ := option_bind_some elem
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some run
      cases eq; exact congrArg some (Nat.one_mul _)
  obtain ⟨seen,_,_,res,_,_,_,_,_,tag⟩ := q.site ad back ptr sz
  refine ⟨?_,seen,?_⟩
  · obtain ⟨x,reg,sat,_⟩ := q.act.regsSat _ _ val
    rw [ThreadState.ptr,reg] at ptr
    cases x <;> try contradiction
    cases ptr
    obtain ⟨b,_,_,_,block,_,_,_,_,_,al,ok,_⟩ := sat
    cases al.symm.trans (Placement.ByteTagWf.atomicAlign q.index elem)
    exact ⟨_,block,by cases atTy with
      | scalar w => exact w.byteWidth_pos
      | ptr => exact p.wordWidth.byteWidth_pos
      | _ => exact Nat.zero_lt_succ _,ok⟩
  cases atTy with
  | scalar =>
    rw [atomicElem] at elem; split at elem <;> cases elem; cases res
    cases tag with | bits _ pl => obtain ⟨_,rd,_⟩ := pl; exact ⟨_,rd⟩
  | ptr =>
    obtain ⟨_,_,run⟩ := option_bind_some elem
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq
    cases tag with | pack _ _ _ _ _ _ _ _ rd => simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul] at rd; exact ⟨_,rd⟩
  | pair128 =>
    obtain ⟨cl,get,run⟩ := option_bind_some elem
    obtain ⟨_,gd,out⟩ := option_bind_some run
    cases out
    cases res
    cases tag with
    | data decl _ _ pod =>
      cases get.symm.trans ((index_layouts q.index _).trans decl)
      have good := (Bool.and_eq_true_iff.mp (passed gd)).2
      rw [(index_sound q.index).prog] at good
      obtain ⟨_,rd,_⟩ := pod good
      rw [ElemTy.byteSize?,decl,Option.map_some] at sz
      rw [Option.some.inj sz] at rd
      exact ⟨_,rd⟩

private def Niche (ww : WordWidth) (h : RawHeap) (m : ByteMap) (l o : Nat) :=
  ∃ xs ds, RealizesBytes ww h ds xs ∧ xs.length = ww.byteWidth ∧ (Book m []).range l o ds ∧
    ∀ d, DiscTags ww h (.nicheZero d) xs ds

private theorem slotNiche {h : RawHeap} {rs vs bs j rep}
    (get : listGet rs j = some rep) (ty : rep = SlotRep.ptr ∨ rep = .word true)
    (enc : h.slotBytes ww rs vs = some bs) (tags : (Book m []).range l o (Provenance.slotData ww rs vs)) :
    Niche ww h m l (o+ww.byteWidth*j) := by
  induction rs generalizing j vs bs o with
  | nil => cases get
  | cons r rs ih =>
    cases vs with
    | nil => cases enc
    | cons x xs =>
      obtain ⟨word,hit,rest⟩ := option_bind_some enc
      obtain ⟨tail,sub,_⟩ := option_bind_some rest
      have one : h.slotBytes ww [r] [x] = some (encodeWidth ww.intWidth word) := by
        rw [RawHeap.slotBytes,hit,Option.bind_eq_bind,Option.bind_some,RawHeap.slotBytes]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [List.append_nil]; rfl
      have real := Provenance.slotBytes one
      change RealizesBytes ww h (Provenance.slot ww r x ++ []) _ at real
      rw [List.append_nil] at real
      have len : (Provenance.slot ww r x).length = ww.byteWidth := (Provenance.length real).trans (encodeWidth_length ..)
      rw [Provenance.slotData] at tags
      cases j with
      | zero =>
        cases get
        rw [Nat.mul_zero,Nat.add_zero]
        refine ⟨_,_,real,encodeWidth_length ..,?_,?_⟩
        · intro i d lookup
          apply tags i d
          obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp lookup
          rw [List.getElem?_append_left bound]
          exact lookup
        intro delta
        rcases ty with rfl|rfl
        · cases x <;> try cases hit
          exact .inr ⟨_,_,_,rfl,rfl,one⟩
        cases x <;> try cases hit
        rw [RawHeap.slotWord] at hit
        split at hit <;> cases hit
        exact .inl rfl
      | succ j =>
        rw [Nat.mul_succ,Nat.add_comm (ww.byteWidth*j),← Nat.add_assoc]
        apply ih get sub
        intro i d lookup
        rw [Nat.add_assoc]
        apply tags (ww.byteWidth+i) d
        rw [List.getElem?_append_right (by rw [len]; exact Nat.le_add_right _ _),len,Nat.add_sub_cancel_left]
        exact lookup

private theorem slotAtNiche {rs vs bs j}
    (check : j % ww.byteWidth == 0 && (match listGet rs (j / ww.byteWidth) with
      | some .ptr | some (.word true) => true | _ => false) = true)
    (slots : s.heap.raw.slotBytes ww rs vs = some bs)
    (tags : (Book m []).range l o (Provenance.slotData ww rs vs)) : Niche ww s.heap.raw m l (o+j) := by
  obtain ⟨aligned,rule⟩ := (Bool.and_eq_true _ _).mp check
  have eq := Nat.div_add_mod j ww.byteWidth
  rw [Nat.beq_eq.mp aligned,Nat.add_zero] at eq
  have nz : ∃ rep, listGet rs (j/ww.byteWidth) = some rep ∧ (rep = .ptr ∨ rep = .word true) := by
    split at rule
    · exact ⟨_,by assumption,.inl rfl⟩
    · exact ⟨_,by assumption,.inr rfl⟩
    contradiction
  obtain ⟨_,get,ty⟩ := nz
  rw [← eq]
  exact slotNiche get ty slots tags

private theorem disc_bound {cl : ContainerLayout} {off n}
    (ok : layout env cl = true) (d : discRange env.wordWidth cl.disc 0 = (off,n)) (pos : n ≠ 0)
    (hasArm : 0 < cl.arms.length) :
    off+n ≤ cl.byteSize ∧ n ∣ off ∧ n ∣ cl.align := by
  have g : listGet cl.arms 0 = some cl.arms[0] := by
    rw [listGet_eq,List.getElem?_eq_getElem hasArm]
  obtain ⟨geo,aligned⟩ := layout_arm ok g
  obtain ⟨_,_,_,_,perm,tile⟩ := geometry_sound geo
  have m : (off,n) ∈ discPieces (discRange env.wordWidth cl.disc 0) := by
    rw [d,discPieces,ite_eq_right pos]
    exact .head _
  have bound := tile.bounds.2 _ (permForward perm
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr m)))))
  obtain ⟨x,y⟩ := aligned _ _ d pos
  exact ⟨bound.2.2,Nat.dvd_of_mod_eq_zero x,Nat.dvd_of_mod_eq_zero y⟩

private theorem elemNiche {cover : Loc → Nat → Prop} {f : FieldLayout} {qs u j fuel off loc}
    (idx : index p = some env)
    (test : elemHasNonZeroAt env fuel f.ty j = true)
    (res : resolveElem (DeclPool.inst 0 qs) f.ty = some u)
    (vis : TagElemLive p s g m tid frameId cur ex cover loc off u inner) :
    Niche p.wordWidth s.heap.raw m loc (off+j) := by
  have sameProg := (index_sound idx).prog
  subst p
  let p := env.toProg
  induction fuel generalizing f qs off u j cover inner with
  | zero =>
    cases ty : f.ty <;> rw [ty] at test res <;> try cases test
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq
    cases vis with
    | pack _ _ _ _ _ _ _ slots _ tags => exact slotAtNiche test slots tags
  | succ fuel ih =>
    cases ty : f.ty <;> rw [ty] at test res
    · cases test
    · obtain ⟨_,_,eq⟩ := option_bind_some res
      cases eq
      cases vis with
      | @data _ _ _ _ t _ cl _ arm _ look _ _ _ disc get _ fields =>
        rw [elemHasNonZeroAt,index_layouts idx,look,Option.any_some] at test
        split at test
        · rename_i arm' unit arms
          rw [unit] at disc
          cases disc
          rw [arms] at get
          cases get
          obtain ⟨child,m,h⟩ := any_true.mp test
          obtain ⟨lt,hit⟩ := (Bool.and_eq_true _ _).mp h
          obtain ⟨_,_,resolveF,elem,_⟩ := fields.mem m
          have nz := ih hit resolveF elem
          rw [Nat.add_assoc,Nat.add_sub_of_le (of_decide_eq_true lt)] at nz
          exact nz
        contradiction
    obtain ⟨_,_,eq⟩ := option_bind_some res
    cases eq
    cases vis with
    | pack _ _ _ _ _ _ _ slots _ tags => exact slotAtNiche test slots tags

private theorem Active.disc {k ps cl} (q : Active p types env s g r a m)
    (ad : address env a.ctx i one = some ⟨.data k ps,owner,lo,hi⟩)
    (back : Backed a.ctx (.data k ps) lo hi owner)
    (ptr : r.ptr i = some (l,o)) (get : p.schema.lookup? k = some cl)
    (real : RealizesHeap p.wordWidth s.heap.raw m) (msgs : RealizesMsgs p.wordWidth s.heap.raw z s.heap.msgs)
    (nz : 0 < (discRange p.wordWidth cl.disc 0).2) :
    let d := discRange p.wordWidth cl.disc 0
    ∃ xs ds, RangeVisible s.heap ⟨l,o+d.1,o+d.1+d.2⟩ (r.effView i) ∧
      s.heap.raw.readBytes l (o+d.1) d.2 = some xs ∧ (Book m z).range l (o+d.1) ds ∧
      DiscTags p.wordWidth s.heap.raw cl.disc xs ds := by
  have sameProg := (index_sound q.index).prog
  subst p
  let p := env.toProg
  obtain ⟨vis,w,u,res,_,_,_,_,_,tag⟩ := q.site ad back ptr (n := cl.byteSize)
    (by rw [ElemTy.byteSize?,get]; rfl)
  have seen := vis.mono (v' := r.effView i) (by cases owner; exact View.left _ _; exact View.refl _)
  obtain ⟨qs,_,eq⟩ := option_bind_some res
  cases eq
  cases tag with
  | @data _ _ _ _ _ _ _ j arm _ lookup _ _ _ disc sel plain fields =>
    cases get.symm.trans lookup
    have lay := Static.layout_of_get q.index q.schema ((index_layouts q.index _).trans get)
    have bound := (disc_bound lay rfl (Nat.ne_of_gt nz)
      (Nat.lt_of_le_of_lt (Nat.zero_le j)
        ((List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans sel)).elim fun h _ => h))).1
    let d := discRange p.wordWidth cl.disc 0
    have sv : RangeVisible s.heap ⟨l,o+d.1,o+d.1+d.2⟩ (r.effView i) := by
      constructor
      intro i lo hi
      exact seen.caught i (Nat.le_trans (Nat.le_add_right _ _) lo)
        (Nat.lt_of_lt_of_le hi (by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound o))
    by_cases same : discRange p.wordWidth cl.disc j = discRange p.wordWidth cl.disc 0
    · dsimp only at plain
      rw [same] at plain
      obtain ⟨_,rd,labels⟩ := plain nz
      exact ⟨_,_,sv,rd,labels,.inl rfl⟩
    have special : ∃ delta, cl.disc = .nicheZero delta ∧ j = 1 := by
      cases hd : cl.disc <;> rw [hd] at disc same <;> try exact False.elim (same rfl)
      obtain ⟨_,_,out⟩ := option_bind_some disc
      split at out <;> cases out
      · exact False.elim (same rfl)
      exact ⟨_,rfl,rfl⟩
    obtain ⟨delta,hd,rfl⟩ := special
    have geo := (layout_arm lay sel).1
    unfold Verify.geometry at geo
    obtain ⟨_,run⟩ := present geo
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    rw [hd] at run
    dsimp only [nat_beq_self,ite_true] at run
    obtain ⟨f,mem,ok⟩ := any_true.mp (passed run)
    obtain ⟨le,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,_,resolveF,elem,_⟩ := fields.mem mem
    have nic := elemNiche q.index test resolveF elem
    rw [Nat.add_assoc,Nat.add_sub_of_le (of_decide_eq_true le)] at nic
    obtain ⟨xs,ds,enc,len,labels,kind⟩ := nic
    rw [hd] at disc
    obtain ⟨ys,rd,_⟩ := option_bind_some disc
    have rel : RealizesBytes p.wordWidth s.heap.raw ds ys := Placement.ByteTagWf.realized
      (Book.realized m z) (show ByteTagWf.Shared p.wordWidth s s m z from ⟨real,real,msgs,msgs⟩)
      (show (Book m z).range l (o+delta) ds from labels)
      ((Provenance.length enc).trans (len.trans (Provenance.readSize rd).symm)) rd rd
    cases Placement.ByteTagWf.uniqueBytes enc rel
    dsimp only [d] at sv
    rw [hd] at sv ⊢
    exact ⟨_,_,sv,rd,labels,kind delta⟩

private theorem emptyRead (sim : PlacementSim p s t) (v l o) :
    Option.Rel Eq (s.heap.readBytesAtView v l o 0) (t.heap.readBytesAtView v l o 0) := by
  have pair := sim.heap.image.shape.lookup l
  unfold ViewHeap.readBytesAtView
  cases h : s.heap.raw.getBlock l <;> cases h' : t.heap.raw.getBlock l <;>
    rw [h,h'] at pair <;> try contradiction
  · exact .none
  obtain ⟨eq⟩ := pair
  dsimp only
  rw [← eq.alive,← eq.length,← eq.size]
  split
  · exact .some rfl
  exact .none

private theorem accessSite {x : Ctx} {ts feat out dep po y}
    (edge : Verify.access env x i one cap ts feat out false = some (ty,dep,po,y)) :
    ∃ u ow lo hi, address env x i one = some ⟨u,ow,lo,hi⟩ ∧
      Backed x u lo hi ow ∧ Authorized env x u := by
  obtain ⟨⟨u,ow,lo,hi⟩,ad,run⟩ := option_bind_some edge
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have auth : Authorized env x u := ⟨_,(Bool.and_eq_true_iff.mp (passed gd)).2⟩
  refine ⟨_,_,_,_,ad,?_,auth⟩
  cases out <;> cases ow <;> try contradiction
  · obtain ⟨c,orig,rr⟩ := option_bind_some run
    clear orig
    cases c <;> try contradiction
    rename_i mode
    cases mode <;> try contradiction
    obtain ⟨_,ok,_⟩ := option_bind_some rr
    exact ⟨cap,_,of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed ok)).1).1⟩
  · change (if u.isCopy env.schema env.packs then _ else _) = _ at run
    split at run
    · obtain ⟨_,ok,_⟩ := option_bind_some run
      exact ⟨_,passed ok⟩
    obtain ⟨_,ok,_⟩ := option_bind_some run
    refine ⟨cap,?_⟩
    have test := passed ok
    unfold Ctx.poolRo at test
    unfold Ctx.pool
    cases hit : x.cap cap <;> rw [hit] at test <;> try contradiction
    rename_i c
    cases c <;> try contradiction
    rename_i mode
    cases mode <;> first | exact test | contradiction
  obtain ⟨_,ok,_⟩ := option_bind_some run
  exact ⟨_,_,(Ctx.take_inv (Ctx.useC_iff.mp ok)).1⟩

private theorem matchSite {x : Ctx} {k specs y arms}
    (edge : Verify.matchArms env x k i one cap specs = some (y,arms)) :
    ∃ ps ow lo hi, address env x i one = some ⟨.data k ps,ow,lo,hi⟩ ∧
      Backed x (.data k ps) lo hi ow := by
  obtain ⟨⟨u,ow,lo,hi⟩,ad,run⟩ := option_bind_some edge
  cases u <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,ok,edge'⟩ := option_bind_some run
  cases Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (passed ok)).1
  refine ⟨_,_,_,_,ad,?_⟩
  cases ow <;> cases specs <;> try contradiction
  · obtain ⟨c,orig,rr⟩ := option_bind_some edge'
    clear orig
    cases c <;> try contradiction
    rename_i mode
    obtain ⟨_,used,rest⟩ := option_bind_some rr
    obtain ⟨_,test,_⟩ := option_bind_some rest
    have rd := (Bool.and_eq_true_iff.mp (passed test)).1
    cases mode <;> try contradiction
    exact ⟨_,_,(Ctx.take_inv (Ctx.useC_iff.mp used)).1⟩
  obtain ⟨_,ok,_⟩ := option_bind_some edge'
  exact ⟨cap,(Bool.and_eq_true_iff.mp (passed ok)).1⟩

private theorem callSite {f x expr target}
    (checked : ∃ y, verifyExpr env f x expr = some y)
    (kind : (∃ vs cs ds es σ q next, expr = .call target vs cs ds es σ q next) ∨
      (∃ vs cs σ w, expr = .tailCall target vs cs σ w)) :
    ∃ σ sig fs vs cs y, Verify.resolve env x σ target = some (sig,fs) ∧
      inputs x sig vs cs σ = some y := by
  obtain ⟨_,edge⟩ := checked
  rcases kind with ⟨_,_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · rw [verifyExpr] at edge
    obtain ⟨_,call,_⟩ := option_bind_some edge
    obtain ⟨⟨_,_⟩,res,run⟩ := option_bind_some call
    obtain ⟨_,args,_⟩ := option_bind_some run
    exact ⟨_,_,_,_,_,_,res,args⟩
  rw [verifyExpr] at edge
  unfold tail at edge
  split at edge <;> try contradiction
  obtain ⟨⟨_,_⟩,res,run⟩ := option_bind_some edge
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,args,_⟩ := option_bind_some run
  exact ⟨_,_,_,_,_,_,res,args⟩

private structure Pair (p : Prog) (types : ProgTypes) (env : Env) (ft : FuncTypes) (s t : ConcState)
    (g : ConcGhost) (r : ThreadState) (a : Activation)
    (m : ByteMap) (z : MsgMap) : Prop where
  idx : index p = some env
  agree : ft.Agrees a.ctx
  first : Active p types env s g r a m
  other : Placement.ByteTagWf.Aligned p t ft r
  raw : (Book m z).Realized m z
  shared : ByteTagWf.Shared p.wordWidth s t m z
  sim : PlacementSim p s t
  left : s.heap.Consistent p.wordWidth
  right : t.heap.Consistent p.wordWidth
  atoms : AtomicTableWf p s.heap g.log g.pools g.atoms
  tags : ProvInv p types env s g m z
  current : ∃ tid tg, g.threads.find? tid = some tg ∧ s.threads.find? tid = some r ∧
    r.completed = none ∧ tg.toActivation = a

variable (q : Pair p types env ft s t g r a m z)
include q

private theorem Pair.geom : Geometry p.wordWidth s.heap.raw t.heap.raw :=
  ⟨q.sim.heap.image.shape,q.left.geometry,q.right.geometry⟩

private theorem Pair.load {owner lo hi}
    (ad : address env a.ctx i one = some ⟨ty,owner,lo,hi⟩)
    (back : Backed a.ctx ty lo hi owner) (auth : Authorized env a.ctx ty) :
    LoadLayout p.wordWidth s.heap t.heap ft r i := by
  intro u ow x y l o n get ptr size
  cases (q.agree.values _ _ (Placement.ByteTagWf.addrVal ad)).symm.trans get
  obtain ⟨seen,xs,ds,read,labels,tag⟩ := q.first.leaf (z := z) ad back ptr size
  obtain ⟨seen',ys,read'⟩ := Placement.ByteTagWf.readOther q.sim q.shared seen read
  rw [seen.read q.left (Nat.le_refl _) (Nat.le_refl _),seen'.read q.right (Nat.le_refl _) (Nat.le_refl _),
    read,read']
  exact .some (Placement.ByteTagWf.taggedLayout q.geom tag auth
    (Placement.ByteTagWf.realized q.raw q.shared labels (Placement.ByteTagWf.tagLength tag) read read'))

private theorem Pair.disc {k ps owner lo hi}
    (ad : address env a.ctx i one = some ⟨.data k ps,owner,lo,hi⟩)
    (back : Backed a.ctx (.data k ps) lo hi owner) : MatchLayout p s t r k i := by
  intro cl l o get ptr
  have nz : 0 < (discRange p.wordWidth cl.disc 0).2 ∨ cl.disc = .unit := by
    cases cl.disc with
    | unit => exact .inr rfl
    | tag _ wd => cases wd <;> exact .inl (Nat.zero_lt_succ _)
    | nicheZero => exact .inl p.wordWidth.byteWidth_pos
  rcases nz with nz|unit
  case inr => rw [unit]; exact emptyRead q.sim _ _ _
  obtain ⟨xs,ds,seen,read,labels,tag⟩ :=
    q.first.disc ad back ptr get q.shared.left q.shared.first nz
  obtain ⟨seen',ys,read'⟩ := Placement.ByteTagWf.readOther q.sim q.shared seen read
  dsimp only
  rw [seen.read q.left (Nat.le_refl _) (Nat.le_refl _),seen'.read q.right (Nat.le_refl _) (Nat.le_refl _),
    read,read']
  apply Option.Rel.some
  have lengths := (Provenance.readSize read).trans (Provenance.readSize read').symm
  rcases tag with rfl | ⟨delta,j,u,e,rfl,enc⟩
  · have eq := (Placement.ByteTagWf.realized q.raw q.shared labels (List.length_map _) read read').raw
    subst ys
    cases h : cl.disc with
    | nicheZero =>
      rw [h] at read
      exact ⟨Provenance.readSize read,Provenance.readSize read,Iff.rfl⟩
    | _ => exact Eq.refl _
  have full : (Book m z).range l (o + (discRange p.wordWidth cl.disc 0).1) (Provenance.slotData p.wordWidth [.ptr] [.ptr j u]) := by
    rw [Provenance.slotData,show Provenance.slotData p.wordWidth [] [] = [] from rfl,List.append_nil]; exact labels
  have enc' := Placement.ByteTagWf.slotPair q.geom enc (Placement.ByteTagWf.realized q.raw q.shared full
    (Provenance.length (Provenance.slotBytes enc)) read read')
  rw [e] at read ⊢
  have len : xs.length = p.wordWidth.byteWidth := Provenance.readSize read
  exact ⟨len,lengths.symm.trans len,fun h => False.elim (Placement.ByteTagWf.ptrNonzero enc h),
    fun h => False.elim (Placement.ByteTagWf.ptrNonzero enc' h)⟩

private theorem Pair.code {σ k sig fs vs cs x}
    (res : Verify.resolve env a.ctx σ k = some (sig,fs))
    (args : inputs a.ctx sig vs cs σ = some x) : CodeLayout p.wordWidth s.heap t.heap r k := by
  cases k <;> try exact True.intro
  intro l o ptr
  obtain ⟨_,_,seen,⟨xs,read,labels⟩,_⟩ := q.first.code (z := z) ptr res args
  obtain ⟨seen',ys,read'⟩ := Placement.ByteTagWf.readOther q.sim q.shared seen read
  have eq := (Placement.ByteTagWf.realized q.raw q.shared labels (List.length_map _) read read').raw
  rw [seen.read q.left (Nat.le_refl _) (Nat.le_refl _),seen'.read q.right (Nat.le_refl _) (Nat.le_refl _),
    read,read',eq]

private theorem Pair.pick {sync feat atTy ts ord}
    (edge : atom env a.ctx atTy i one cap sync feat = some ty)
    (auth : Authorized env a.ctx ty) : PickLayout p.wordWidth s t ft r i atTy ts ord := by
  intro u v left right
  obtain ⟨⟨l,o⟩,ptr,_⟩ := option_bind_some left
  obtain ⟨cell,_,_,_,ad,capAt,elem⟩ := Placement.ByteTagWf.atomicAddr edge
  have act := q.first.act
  obtain ⟨x,reg,sat,_⟩ := act.regsSat _ _ (Placement.ByteTagWf.addrVal ad)
  rw [ThreadState.ptr,reg] at ptr
  cases x <;> try contradiction
  cases ptr
  obtain ⟨blk,_,_,_,block,own,atLo,_⟩ := sat
  obtain ⟨k,obj,_,hit,br,loc,off,width,kind⟩ := act.linked _ _ capAt
  obtain ⟨_,gc,br⟩ := option_bind_some br
  obtain ⟨_,gl,br⟩ := option_bind_some br
  obtain ⟨_,_,br⟩ := option_bind_some br
  obtain ⟨_,_,br⟩ := option_bind_some br
  cases br
  change a.inst.evalNom .cell cell = some blk.loc at own
  rw [own,(block_geometry q.left.geometry block).1] at gc
  rw [atLo] at gl
  cases gc; cases gl
  obtain ⟨id,_,shape,lookup⟩ := q.atoms.objects _ _ hit
  rw [width] at lookup
  have addr : r.ptr i = some (obj.loc,obj.phase.off) := by
    rw [loc,off,ThreadState.ptr,reg]; rfl
  obtain ⟨matchU,j,ju,jv⟩ := Placement.ByteTagWf.selected q.sim addr lookup left right
  rw [id,← width] at matchU
  obtain ⟨ds,labels,tag,_⟩ := q.tags.messages k obj hit j u ju matchU
  have rel := q.shared.second.get (labels) jv
  cases atTy with
  | scalar w =>
    change obj.ty = .scalar w at kind
    rw [kind] at tag
    change ds = u.bytes.map ByteVal.raw at tag
    subst ds
    exact RealizesMsgs.raw_eq q.shared.first q.shared.second (labels) ju jv
  | pair128 k =>
    change obj.ty = .pair128 k at kind
    rw [kind] at tag
    change ds = u.bytes.map ByteVal.raw at tag
    subst ds
    exact RealizesMsgs.raw_eq q.shared.first q.shared.second (labels) ju jv
  | ptr pid ps =>
    intro rs slots
    obtain ⟨qs,pools,kind⟩ := kind
    rw [kind] at shape tag
    obtain ⟨_,row,rep,target,_,_,_,_,rowAt,single,_,actual⟩ := shape env q.idx
    obtain ⟨_,_,run⟩ := option_bind_some elem
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,getRow,run⟩ := option_bind_some run
    cases rowAt.symm.trans getRow
    rw [single] at run
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨_,get,tail⟩ := option_bind_some slots
    rw [q.agree.values _ _ (Placement.ByteTagWf.addrVal ad)] at get
    cases get
    obtain ⟨_,_,tail⟩ := option_bind_some tail
    cases tail
    have live : TargetHeld p s g obj := by
      obtain ⟨_,_,gh,th,ready,rfl⟩ := q.current
      refine ⟨_,_,_,_,.pack pid ps [rep],q.idx,gh,th,ready,?_,auth⟩
      rw [actual,resolveElem,pools]; rfl
    unfold ObjectReps at tag
    rw [actual] at tag
    obtain ⟨vs,enc,rfl,good⟩ := tag
    exact ⟨vs,good live,enc,Placement.ByteTagWf.slotPair q.geom enc rel⟩

private theorem Pair.promote {target dst y next}
    (expr : r.expr = .step (.ghost (.promoteAtomic i one cap target dst)) next)
    (ctx : CtxWf a.ctx) (ag : ft.Agrees y)
    (edge : Verify.phase env a.ctx true i one cap target dst = some y) :
    GhostLayout p.wordWidth s t ft r (.promoteAtomic i one cap target dst) := by
  obtain ⟨v,val,run⟩ := option_bind_some edge
  cases v <;> try contradiction
  case ptr ty owner lo hi =>
    cases owner <;> try contradiction
    rename_i c
    have inv : ∃ atTy n x, atomicElem env atTy = some ty ∧ env.sizeOfElem ty = some n ∧
        a.ctx.isV one (.isOne n lo hi) = true ∧
        a.ctx.useC cap (.mem ty c lo hi full) = some x ∧
        x.bindC dst (.atomic atTy c lo hi .one) = some y := by
      dsimp only at run
      split at run <;> try contradiction
      all_goals
        obtain ⟨atTy,_,run⟩ := option_bind_some run
        obtain ⟨_,ok,run⟩ := option_bind_some run
        obtain ⟨n,size,run⟩ := option_bind_some run
        obtain ⟨_,test,run⟩ := option_bind_some run
        obtain ⟨x,used,bind⟩ := option_bind_some run
        exact ⟨atTy,n,x,of_decide_eq_true (Bool.and_eq_true_iff.mp (passed ok)).1,
          size,passed test,used,bind⟩
    obtain ⟨atTy,n,x,elem,size,test,used,bind⟩ := inv
    have take := Ctx.useC_iff.mp used
    have back : Backed a.ctx ty lo hi (.cell c) := ⟨cap,_,(Ctx.take_inv take).1⟩
    have atDst := ag.caps _ _ (Ctx.bindC_cap_same bind (Ctx.take_wf ctx take).floor)
    intro u cell start stop share get l o ptr
    cases atDst.symm.trans get
    obtain ⟨⟨b,hb,_,al⟩,seen,xs,read⟩ :=
      q.first.phase (one := one) val back ptr elem ⟨n,size,test⟩
    obtain ⟨seen',ys,read'⟩ := Placement.ByteTagWf.readOther q.sim q.shared seen read
    obtain ⟨d,hd,al'⟩ := q.other _ _ _ _ _ _ _ _ _ _ _ _ _ expr
      (q.agree.values _ _ val) ptr (Placement.ByteTagWf.atomicAlign q.idx elem)
    have bound (h : RawHeap) (b : AllocBlock) (zs : List UInt8)
        (hit : h.getBlock l = some b) (rd : h.readBytes l o (atTy.byteWidth p.wordWidth) = some zs) :
        Conc.address h r i = some (b.baseAddr+o) := by
      unfold RawHeap.readBytes at rd
      rw [hit] at rd
      dsimp only at rd
      split at rd <;> try contradiction
      rename_i good
      have le := Nat.le_trans (Nat.le_add_right _ _) good.2.1
      rw [Conc.address,ptr,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [hit,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left le]
      rfl
    exact ⟨_,_,xs,ys,bound _ b xs hb read,bound _ d ys hd read',al,al',
      (seen.read q.left (Nat.le_refl _) (Nat.le_refl _)).trans read,
      (seen'.read q.right (Nat.le_refl _) (Nat.le_refl _)).trans read',read,read'⟩

private theorem Pair.effect {op x} (c : SchedChoice)
    (edge : effects env a.ctx op = some x) : EffLayout p.wordWidth s t ft r c op := by
  cases op <;> try exact True.intro
  case atomicLoad =>
    obtain ⟨_,atSite,run⟩ := option_bind_some edge
    obtain ⟨_,ok,_⟩ := option_bind_some run
    exact q.pick atSite ⟨_,(Bool.and_eq_true_iff.mp (passed ok)).2⟩
  case atomicCas =>
    obtain ⟨_,atSite,run⟩ := option_bind_some edge
    obtain ⟨_,ok,_⟩ := option_bind_some run
    have test := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (passed ok)).1).1
    exact q.pick atSite ⟨_,(Bool.and_eq_true_iff.mp test).2⟩
  case atomicRmw =>
    obtain ⟨_,atSite,_⟩ := option_bind_some edge
    obtain ⟨_,_,_,_,_,_,eq⟩ := Placement.ByteTagWf.atomicAddr atSite
    rw [atomicElem] at eq; split at eq <;> cases eq
    exact q.pick atSite ⟨[],rfl⟩

private theorem Pair.layout {expr} (c : SchedChoice) (ctx : CtxWf a.ctx) (here : r.expr = expr)
    (trace : TypeReplay.CheckedExpr env a.func ft a.ctx expr)
    (valid : ∃ y, verifyExpr env a.func a.ctx expr = some y) :
    ReadLayout p s t ft r c expr := by
  cases trace with
  | @step _ i _ y _ edge cont =>
    cases i with
    | pure => trivial
    | effect => exact q.effect c edge
    | ghost op =>
      cases op <;> try exact True.intro
      exact q.promote here ctx cont.agrees edge
    | mem op =>
      cases op <;> try exact True.intro
      all_goals
        rw [Verify.step,Verify.memory] at edge
        obtain ⟨⟨_,_,_,_⟩,access,_⟩ := option_bind_some edge
        obtain ⟨_,_,_,_,ad,back,auth⟩ := accessSite access
        exact q.load ad back auth
  | call =>
    obtain ⟨_,_,_,_,_,_,res,args⟩ := callSite valid (.inl ⟨_,_,_,_,_,_,_,rfl⟩)
    exact q.code res args
  | @branch _ cond _ _ _ _ _ edge _ _ _ =>
    cases cond <;> try exact True.intro
    obtain ⟨_,_,_,_,ad,back⟩ := matchSite edge
    exact q.disc ad back
  | terminal _ term =>
    cases expr <;> try first | exact True.intro | contradiction
    obtain ⟨_,_,_,_,_,_,res,args⟩ := callSite valid (.inr ⟨_,_,_,_,rfl⟩)
    exact q.code res args
  | _ => exact True.intro
omit q

end Bridge

open Bridge

section Reads
variable {r : ThreadState} {ft : FuncTypes} {i n : Nat} {ty : E}

private theorem ProvInv.active (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : ProvInv p types env s g m z) (hit : s.threads.find? tid = some r)
    (ready : r.completed = none) :
    ∃ tg ft, g.threads.find? tid = some tg ∧ types.get r.funcId = some ft ∧
      Active p types env s g r tg.toActivation m ∧ Factor tg.frameWorld tg.threadWorld ∧
      TypeReplay.CheckedExpr env tg.func ft tg.ctx r.expr ∧
      ∃ y, verifyExpr env tg.func tg.ctx r.expr = some y := by
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [hit] at rel
  cases h : g.threads.find? tid <;> rw [h] at rel
  · cases rel
  rename_i tg
  obtain ⟨info⟩ := rel
  have body := info.2.2.1.body
  unfold ThreadBodyWf at body
  rw [ready] at body
  obtain ⟨_,act,⟨ft,lookup,trace,checked⟩,_,_,_,product⟩ := body

  obtain ⟨caps,vals,_⟩ := inv.threads _ _ _ h hit ready
  rw [← info.1] at caps
  obtain ⟨_,_,sum⟩ := option_bind_some product
  have seen := (WorldVisible.factor sum info.2.2.1.views.readable.toWorldVisible).1
  obtain ⟨_,_,idx',sc,_⟩ := LambekSpec.checked_program ver
  cases idx.symm.trans idx'
  have rows := CallRows.collected idx ver sc col _ lookup
  have heap := valid.heap _ (packLogExt_refl _) valid.history
  exact ⟨tg,ft,rfl,lookup,⟨⟨idx,heap,act⟩,ver,sc,fun _ _ hv => rows _ _ (trace.agrees.values _ _ hv),
    seen,caps,vals⟩,⟨_,sum⟩,trace,checked⟩

theorem ProvInv.implies_reads {c : SchedChoice} (sim : PlacementSim p s t)
    (shared : ByteTagWf.Shared p.wordWidth s t m z) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g)
    (other : ConcStateWf p types t) (run : s.status = .running)
    (left : ProvInv p types env s g m z) :
    Reads p types s t c := by
  obtain ⟨_,_,_,valid'⟩ := other.model (sim.status.symm.trans run)
  have heap' := valid'.heap _ (packLogExt_refl _) valid'.history
  intro r ft hit ready _ _ get
  obtain ⟨tg,_,h,lookup,active,_,trace,checked⟩ :=
    left.active other.verified other.collected idx valid hit ready
  cases get.symm.trans lookup
  have pair : Bridge.Pair p types env ft s t g r tg.toActivation m z :=
    ⟨idx,trace.agrees,active,Placement.ByteTagWf.aligned valid' (sim.threads ▸ hit) ready get,
      Book.realized m z,shared,sim,active.heap.consistent,heap'.consistent,active.heap.atomic,left,
      _,_,h,hit,ready,rfl⟩
  exact Bridge.Pair.layout pair c active.act.context rfl trace checked

private theorem readBelow {h : RawHeap} {xs} (wf : h.wellFormed ww = true)
    (read : h.readBytes l o n = some xs) : l < h.nextLoc := by
  unfold RawHeap.readBytes at read
  cases block : h.getBlock l <;> rw [block] at read
  · cases read
  obtain ⟨eq,mem⟩ := ViewHeap.located block
  exact eq ▸ (ViewHeap.valid_mem wf mem).1

variable (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
  (idx : index p = some env) (valid : ConcGhost.Valid p types s env g)
  (inv : ProvInv p types env s g m z) (hit : s.threads.find? tid = some r)
  (ready : r.completed = none)
include ver col idx valid inv hit ready

/-- A load or take reads the tagged bytes and decodes the original packed values. -/
theorem ProvInv.read_load {own lo hi}
    (get : types.get r.funcId = some ft)
    (expr : (∃ one cap ts feat ds pk next, r.expr = .step (.mem (.load i one cap ts feat ds pk)) next) ∨
      (∃ one cap out ts feat ds pk next, r.expr = .step (.mem (.take i one cap out ts feat ds pk)) next))
    (ty_eq : ft.valTy i = some (.ptr ty own lo hi)) (ptr : r.ptr i = some (l,o))
    (size : ty.byteSize? p.wordWidth [] = some n) :
    ∃ xs ds, RangeVisible s.heap ⟨l,o,o+n⟩ (r.effView i) ∧
      s.heap.raw.readBytes l o n = some xs ∧ (Book m z).range l o ds ∧
      match ty with
      | .pack _ _ reps => ∃ vs, s.heap.raw.slotBytes p.wordWidth reps vs = some xs ∧
          ds = Provenance.slotData p.wordWidth reps vs ∧ Conc.decode p.wordWidth s.heap.raw ty xs = some vs
      | .bits .. => ds = xs.map .raw
      | .data .. => False := by
  obtain ⟨tg,_,_,lookup,active,_,trace,_⟩ := inv.active ver col idx valid hit ready
  cases get.symm.trans lookup
  have site : ∃ one u ow a b, address env tg.ctx i one = some ⟨u,ow,a,b⟩ ∧
      Backed tg.ctx u a b ow ∧ Authorized env tg.ctx u := by
    rcases expr with ⟨_,_,_,_,_,_,_,eq⟩ | ⟨_,_,_,_,_,_,_,_,eq⟩
    all_goals
      rw [eq] at trace
      cases trace with
      | terminal _ bad => cases bad
      | step _ edge _ =>
        rw [Verify.step,Verify.memory] at edge
        obtain ⟨⟨_,_,_,_⟩,access,_⟩ := option_bind_some edge
        exact ⟨_,accessSite access⟩
  obtain ⟨_,_,_,_,_,ad,back,auth⟩ := site
  cases (trace.agrees.values _ _ (addressInv ad).1).symm.trans ty_eq
  obtain ⟨seen,xs,ds,read,labels,tag⟩ := active.leaf (z := z) ad back ptr size
  refine ⟨xs,ds,seen,read,labels,?_⟩
  cases ty with
  | data => cases size
  | bits => exact tag
  | pack =>
    obtain ⟨vs,enc,eq,live⟩ := tag
    exact ⟨vs,enc,eq,Slots.decode active.heap.consistent.geometry (live auth) enc⟩

/-- The nonempty discriminator range carries the selected arm's tags. -/
theorem ProvInv.read_match {k one cap specs arms cl}
    (expr : r.expr = .branch (.brMatch k i one cap specs) arms)
    (decl : p.schema.lookup? k = some cl) (ptr : r.ptr i = some (l,o))
    (nz : 0 < (discRange p.wordWidth cl.disc 0).2) :
    let d := discRange p.wordWidth cl.disc 0
    ∃ xs ds, RangeVisible s.heap ⟨l,o+d.1,o+d.1+d.2⟩ (r.effView i) ∧
      s.heap.raw.readBytes l (o+d.1) d.2 = some xs ∧ (Book m z).range l (o+d.1) ds ∧
      DiscTags p.wordWidth s.heap.raw cl.disc xs ds := by
  obtain ⟨_,_,_,_,active,_,trace,_⟩ := inv.active ver col idx valid hit ready
  rw [expr] at trace
  cases trace with
  | terminal _ bad => cases bad
  | branch _ edge _ _ _ =>
    obtain ⟨_,_,_,_,ad,back⟩ := matchSite edge
    exact active.disc ad back ptr decl inv.realHeap inv.realMsgs nz

/-- The closure code word lies in a pool for which the calling thread holds authority. -/
theorem ProvInv.read_closure
    (expr : (∃ vs cs ds es σ q next, r.expr = .call (.closure i) vs cs ds es σ q next) ∨
      (∃ vs cs σ w, r.expr = .tailCall (.closure i) vs cs σ w))
    (ptr : r.ptr i = some (l,o)) :
    ∃ tg pid xs, g.threads.find? tid = some tg ∧
      tg.threadWorld.lookup (.poolCap pid) ≠ .empty ∧
      RangeVisible s.heap ⟨l,o,o+p.wordWidth.byteWidth⟩ (r.effView i) ∧
      s.heap.raw.readBytes l o p.wordWidth.byteWidth = some xs ∧ (Book m z).range l o (xs.map .raw) ∧
      l < s.heap.raw.nextLoc ∧
      ∀ b, o ≤ b → b < o+p.wordWidth.byteWidth → PoolByteIn s.heap.raw g.pools pid l b := by
  obtain ⟨tg,_,gh,_,active,part,_,checked⟩ := inv.active ver col idx valid hit ready
  obtain ⟨_,_,_,_,_,_,res,args⟩ := callSite checked expr
  obtain ⟨pid,rd,seen,⟨xs,read,labels⟩,cover⟩ := active.code (z := z) ptr res args
  refine ⟨tg,pid,xs,gh,?_,seen,read,labels,readBelow active.heap.consistent.geometry read,cover⟩
  have auth := part.readable rd
  intro empty
  rw [empty] at auth
  cases auth

end Reads

section Transport
open CallRows

variable {m' : ByteMap} {P : WorldPerm → Prop} {Z : Prop}

def RetainsOwned (p : Prog) (s s' : ConcState) (g g' : ConcGhost) : Prop :=
  ∀ v e, OwnedEntry p s.heap g.pools g.atoms g.log v e →
    OwnedEntry p s'.heap g'.pools g'.atoms g'.log v e

def RetainsCaps (p : Prog) (s s' : ConcState) (g g' : ConcGhost) (P : WorldPerm → Prop) : Prop :=
  ∀ w, P w → ∀ tid frame v i cs, Decoding.Resources p g s.heap tid frame v i cs w →
    Decoding.Resources p g' s'.heap tid frame v i cs w

def Covered (s : ConcState) (W : WorldPerm) (l o n : Nat) :=
  ∀ k, o ≤ k → k < o+n → ByteIn s.heap.raw W l k

/-- Deallocation needs a nonempty read to locate its block. Every element
of a range, and every field of a verified layout, has positive size. -/
def Sized (p : Prog) (Z : Prop) (u : ElemTy Nat) :=
  Z ∨ ∃ n, u.byteSize? p.wordWidth p.schema = some n ∧ 0 < n

private theorem fieldSize {k cl j arm ps b}
    (idx : index p = some env) (sc : schemaOK env = true)
    (decl : p.schema.lookup? k = some cl) (sel : listGet cl.arms j = some arm)
    (mem : b ∈ arm.fields) (res : resolveElem (DeclPool.inst (poolKey .static) ps) b.ty = some u) :
    ∃ n, u.byteSize? p.wordWidth p.schema = some n ∧ 0 < n ∧ b.off+n ≤ cl.byteSize := by
  have lay := Static.layout_of_get idx sc ((index_layouts idx _).trans decl)
  obtain ⟨_,hit⟩ := atMember mem
  obtain ⟨n,ok,nz,bound⟩ := fieldGeometry (layout_arm lay sel).1 ((listGet_eq ..).trans hit)
  have sz := ok.size
  rw [index_sizeOfElem idx] at sz
  refine ⟨n,?_,nz,bound⟩
  cases ty : b.ty <;> rw [ty] at sz res
  · cases res; exact sz
  all_goals obtain ⟨_,_,eq⟩ := option_bind_some res; cases eq; exact sz

section Rebind
variable {cover cover' : Loc → Nat → Prop}
variable {ps : List Nat} {fs : List FieldLayout} {pe : PoolEntry} {es : List RoOwnedElem}
  {n hi : Nat}

/- Weakening needs no layout hypothesis. For a local implication, restrict
the supplied coverage to subintervals using the checked layout. -/
private def Rebind (p : Prog) (cover cover' : Loc → Nat → Prop) (l o hi : Nat) :=
  (∀ l k, cover l k → cover' l k) ∨ (∃ env, index p = some env ∧ schemaOK env = true) ∧
    ∀ k, o ≤ k → k < hi → cover l k → cover' l k

private theorem Rebind.sub {a b} (h : Rebind p cover cover' l o hi) (lo : o ≤ a) (up : b ≤ hi) :
    Rebind p cover cover' l a b := by
  rcases h with inc | ⟨ok,bytes⟩
  · exact .inl inc
  exact .inr ⟨ok,fun k x y => bytes k (Nat.le_trans lo x) (Nat.lt_of_lt_of_le y up)⟩

private theorem Rebind.apply (h : Rebind p cover cover' l o (o+n)) (old : ∀ k, o ≤ k → k < o+n → cover l k) :
    ∀ k, o ≤ k → k < o+n → cover' l k := by
  rcases h with inc | ⟨_,bytes⟩
  · exact fun k x y => inc l k (old k x y)
  exact fun k x y => bytes k x y (old k x y)

private def RebindFields (p : Prog) (cover cover' : Loc → Nat → Prop) (l o : Nat)
    (ps : List Nat) (fs : List FieldLayout) :=
  ∀ b ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) b.ty = some u →
    ∀ n, u.byteSize? p.wordWidth p.schema = some n → Rebind p cover cover' l (o+b.off) (o+b.off+n)

private theorem Rebind.fields {k cl j arm}
    (h : Rebind p cover cover' l o (o+cl.byteSize)) (decl : p.schema.lookup? k = some cl)
    (sel : listGet cl.arms j = some arm) : RebindFields p cover cover' l o ps arm.fields := by
  intro b mem u res n sz
  have sub := h.sub (a := o+b.off) (b := o+b.off+n) (Nat.le_add_right ..)
  obtain inc | ⟨⟨env,idx,sc⟩,_⟩ := h
  · exact .inl inc
  obtain ⟨_,size,_,bound⟩ := fieldSize idx sc decl sel mem res
  cases sz.symm.trans size
  exact sub (by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound o)

private theorem dataSize {k cl} (decl : p.schema.lookup? k = some cl) :
    (ElemTy.data k ps).byteSize? p.wordWidth p.schema = some cl.byteSize := by
  rw [ElemTy.byteSize?,decl]; rfl

local macro "rebindTags%" recursor:ident h:ident p:ident s:ident g:ident m:ident
    R:ident newCover:ident tid:ident frame:ident cur:ident : term =>
  `($recursor
    (motive_1 := fun _ _ _ _ => True) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun ex w r u x _ => Rebind $p w $newCover r.loc r.lo r.hi →
      TagRangeWith $p $s $g $m $R $tid $frame $cur ex $newCover r u x)
    (motive_4 := fun w pe r u es x _ => Rebind $p w $newCover r.loc r.lo r.hi →
      TagRoOwnedRange $p $s $g $m $R $tid $frame $cur $newCover pe r u es x)
    (motive_5 := fun ex w l o ps fs x _ => RebindFields $p w $newCover l o ps fs →
      TagFieldsWith $p $s $g $m $R $tid $frame $cur ex $newCover l o ps fs x)
    (motive_6 := fun ex w l o u x _ =>
      (∀ n, u.byteSize? ($p).wordWidth ($p).schema = some n → Rebind $p w $newCover l o (o+n)) →
      TagElemWith $p $s $g $m $R $tid $frame $cur ex $newCover l o u x)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    True.intro (by intros; trivial)
    (fun _ => .nil)
    (fun sz pos _ tail op hd tl b => .cons sz pos
      (hd (fun _ eq => by cases sz.symm.trans eq; exact b.sub (Nat.le_refl _) tail.ordered))
      (tl (b.sub (Nat.le_add_right ..) (Nat.le_refl _))) op)
    (fun _ => .nil)
    (fun sz pos mem eq iv _ tail op hd tl b => .cons sz pos mem eq iv
      (hd (fun _ size => by cases sz.symm.trans size; exact b.sub (Nat.le_refl _) tail.toRange.ordered))
      (tl (b.sub (Nat.le_add_right ..) (Nat.le_refl _))) op)
    (fun _ => .nil)
    (fun res _ _ op hd tl b => .cons res (hd (b _ (.head _) _ res))
      (tl (fun _ mem => b _ (.tail _ mem))) op)
    (fun old pl b => .bits ((b _ rfl).apply old) pl)
    (fun old get sat dom eq disc len enc rd tags glob own a caps _ b =>
      .pack ((b _ rfl).apply old) get sat dom eq disc len enc rd tags glob own a caps)
    (fun cl len old pod d arm pl _ ih b =>
      let cov := b _ (dataSize cl)
      .data cl len (cov.apply old) pod d arm pl (ih (cov.fields cl arm)))
    $h)

theorem TagElemWith.rebindCover (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner)
    (idx : index p = some env) (sc : schemaOK env = true) (sz : u.byteSize? p.wordWidth p.schema = some n)
    (bytes : ∀ k, o ≤ k → k < o+n → cover l k → cover' l k) : TagElemWith p s g m R tid frameId cur ex cover' l o u inner :=
  (rebindTags% TagElemWith.rec h p s g m R cover' tid frameId cur) (fun _ eq => by
    cases sz.symm.trans eq
    exact .inr ⟨⟨_,idx,sc⟩,bytes⟩)

theorem TagElemWith.mapCover (h : TagElemWith p s g m R tid frameId cur ex cover l o u inner)
    (inc : ∀ l k, cover l k → cover' l k) :
    TagElemWith p s g m R tid frameId cur ex cover' l o u inner :=
  (rebindTags% TagElemWith.rec h p s g m R cover' tid frameId cur) (fun _ _ => .inl inc)

theorem TagFieldsWith.rebindCover (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner)
    (idx : index p = some env) (sc : schemaOK env = true)
    (bytes : ∀ b ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) b.ty = some u →
      ∀ n, u.byteSize? p.wordWidth p.schema = some n →
        ∀ k, o+b.off ≤ k → k < o+b.off+n → cover l k → cover' l k) :
    TagFieldsWith p s g m R tid frameId cur ex cover' l o ps fs inner :=
  (rebindTags% TagFieldsWith.rec h p s g m R cover' tid frameId cur) (fun b mem u res n sz =>
    .inr ⟨⟨_,idx,sc⟩,bytes b mem u res n sz⟩)

theorem TagFieldsWith.mapCover (h : TagFieldsWith p s g m R tid frameId cur ex cover l o ps fs inner)
    (inc : ∀ l k, cover l k → cover' l k) :
    TagFieldsWith p s g m R tid frameId cur ex cover' l o ps fs inner :=
  (rebindTags% TagFieldsWith.rec h p s g m R cover' tid frameId cur) (fun _ _ _ _ _ _ => .inl inc)

theorem TagRangeWith.rebindCover (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner)
    (idx : index p = some env) (sc : schemaOK env = true)
    (bytes : ∀ k, r.lo ≤ k → k < r.hi → cover r.loc k → cover' r.loc k) :
    TagRangeWith p s g m R tid frameId cur ex cover' r u inner :=
  (rebindTags% TagRangeWith.rec h p s g m R cover' tid frameId cur) (.inr ⟨⟨_,idx,sc⟩,bytes⟩)

theorem TagRangeWith.mapCover (h : TagRangeWith p s g m R tid frameId cur ex cover r u inner)
    (inc : ∀ l k, cover l k → cover' l k) :
    TagRangeWith p s g m R tid frameId cur ex cover' r u inner :=
  (rebindTags% TagRangeWith.rec h p s g m R cover' tid frameId cur) (.inl inc)

theorem TagRoOwnedRange.rebindCover (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner)
    (idx : index p = some env) (sc : schemaOK env = true)
    (bytes : ∀ k, r.lo ≤ k → k < r.hi → cover r.loc k → cover' r.loc k) :
    TagRoOwnedRange p s g m R tid frameId cur cover' pe r u es inner :=
  (rebindTags% TagRoOwnedRange.rec h p s g m R cover' tid frameId cur) (.inr ⟨⟨_,idx,sc⟩,bytes⟩)

theorem TagRoOwnedRange.mapCover (h : TagRoOwnedRange p s g m R tid frameId cur cover pe r u es inner)
    (inc : ∀ l k, cover l k → cover' l k) : TagRoOwnedRange p s g m R tid frameId cur cover' pe r u es inner :=
  (rebindTags% TagRoOwnedRange.rec h p s g m R cover' tid frameId cur) (.inl inc)

end Rebind

/-- Each deposited world occurs in the pool product. A read-write pool
has no owned deposits. -/
theorem roOwnedFactor (valid : ConcGhost.Valid p types s env g) {pid pe}
    (get : g.pools.find? pid = some pe) {a : RoOwnedElem} (mem : a ∈ pe.roOwned) :
    Factor a.world (poolsW g) := by
  have member : a.world ∈ pe.worlds := by
    cases mode : pe.mode with
    | rw =>
      have ok := (valid.heap _ (packLogExt_refl _) valid.history).loans.entries _ _ get
      rw [mode] at ok
      rw [ok.2.1] at mem
      cases mem
    | ro =>
      rw [PoolEntry.worlds,mode]
      exact .tail _ (mem_map_of_mem RoOwnedElem.world mem)
  obtain ⟨_,_,op,_⟩ := ConcStateWf.pool_disjoint_world valid get member
  rw [poolsW,valid.separated.pools]
  exact ⟨_,op⟩

/-- At a given nonempty interval a read-only pool has a unique deposit. -/
def UniqueDeposits (g : ConcGhost) : Prop :=
  ∀ {pid pe sync}, g.pools.find? pid = some pe → pe.mode = .ro sync →
    ∀ {a b : RoOwnedElem}, a ∈ pe.roOwned → b ∈ pe.roOwned → a.range = b.range → a = b

theorem uniqueDeposits (valid : ConcGhost.Valid p types s env g) : UniqueDeposits g := by
  intro pid pe sync get mode a b ha hb eq
  have ok := (valid.heap _ (packLogExt_refl _) valid.history).loans.entries _ _ get
  rw [mode] at ok
  have pos := (ok.2.2.2.1 a ha).1
  have overlap : ¬ (a.range.loc ≠ a.range.loc ∨
      a.range.hi ≤ a.range.lo ∨ a.range.hi ≤ a.range.lo) := by
    rintro (ne | le | le)
    · exact ne rfl
    · exact Nat.not_lt_of_ge le pos
    exact Nat.not_lt_of_ge le pos
  have disj := ok.2.2.1
  clear ok
  generalize pe.roOwned = xs at disj ha hb
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    cases disj with
    | cons hd tl =>
      cases ha with
      | head =>
        cases hb with
        | head => rfl
        | tail _ mem =>
          have apart := hd _ mem
          rw [← eq] at apart
          exact (overlap apart).elim
      | tail _ mem =>
        cases hb with
        | head =>
          have apart := hd _ mem
          rw [← eq] at apart
          exact (overlap apart).elim
        | tail _ mem' => exact ih tl mem mem'

private theorem depositWorld {h h' pools atoms atoms' log log' A B pe es es' w w'}
    (uniq : ∀ {a b : RoOwnedElem}, a ∈ pe.roOwned → b ∈ pe.roOwned → a.range = b.range → a = b)
    (a : RoOwnedRange p h pools atoms log A tid frameId cur pe r u es w)
    (b : RoOwnedRange p h' pools atoms' log' B tid frameId cur pe r u es' w') : w = w' := by
  induction es generalizing r w es' w' with
  | nil =>
    cases a
    cases b with
    | nil => rfl
    | cons _ pos _ _ _ _ tl => exact (Nat.not_lt_of_ge tl.order (Nat.lt_add_of_pos_right pos)).elim
  | cons _ _ ih =>
    cases a with
    | cons sz pos mem eq _ _ tl op =>
      cases b with
      | nil => exact (Nat.not_lt_of_ge tl.order (Nat.lt_add_of_pos_right pos)).elim
      | cons sz' _ mem' eq' _ _ tl' op' =>
        cases sz.symm.trans sz'
        cases uniq mem mem' (eq.trans eq'.symm)
        cases ih tl tl'
        exact Option.some.inj (op.symm.trans op')

/-- A write must preserve timestamps on static bytes and on readable
or uninitialized slots of every retained pool world. -/
def RetainsPoolTimes (s s' : ConcState) (g : ConcGhost) : Prop :=
  ∀ {w l k}, Factor w (poolsW g) →
    (ByteIn s.heap.raw w l k ∨ w.lookup (.slot l k) = .uninit) →
      s'.heap.maxTs l k ≤ s.heap.maxTs l k

theorem RetainsPoolTimes.of_same (same : s'.heap = {s.heap with raw := s'.heap.raw}) :
    RetainsPoolTimes s s' g := by
  intro _ _ _ _ _
  rw [same]
  exact Nat.le_refl _

theorem rwCovered (valid : ConcGhost.Valid p types s env g) {pid pe}
    (get : g.pools.find? pid = some pe) (alive : pe.alive = true) (mode : pe.mode = .rw)
    {sl} (mem : sl ∈ pe.rwSlices) :
    ∀ k, sl.lo ≤ k → k < sl.hi → ByteIn s.heap.raw (poolsW g) sl.loc k := by
  have ok := (valid.heap _ (packLogExt_refl _) valid.history).loans.entries _ _ get
  rw [mode] at ok
  have sat := ok.2.2.2 alive sl mem
  intro k lo hi
  exact rwByte get mode (sat.covered k lo hi) (by rw [poolsW,valid.separated.pools]; rfl)

/-- Common hypotheses for changing the heap and log. The predicate
`P` selects worlds that survive, and `Z` allows empty reads when blocks
cannot be deallocated. -/
structure Transport (p : Prog) (s s' : ConcState) (g g' : ConcGhost) (m m' : ByteMap)
    (P : WorldPerm → Prop) (Z : Prop) : Prop where
  schema : ∃ env, index p = some env ∧ schemaOK env = true
  history : ConcPackLogWf p g.pools g.log
  log : PackLogExt g.log g'.log
  pools : g'.pools = g.pools
  total : g.pools.totalWorld = some g.poolWorld
  poolSafe : P (poolsW g)
  roFactor : ∀ {pid pe}, g.pools.find? pid = some pe → ∀ {a : RoOwnedElem}, a ∈ pe.roOwned →
    Factor a.world (poolsW g)
  roots : ∀ {pid pe}, g.pools.find? pid = some pe → pe.alive = true → pe.mode = .rw →
    ∀ {sl}, sl ∈ pe.rwSlices → ∀ k, sl.lo ≤ k → k < sl.hi → ByteIn s.heap.raw (poolsW g) sl.loc k
  unique : UniqueDeposits g
  smaller : ∀ {w w'}, Factor w w' → P w' → P w
  global : ∀ {w}, P w → Factor w g.globalWorld → Factor w g'.globalWorld
  stable : Provenance.Stable s.heap.raw s'.heap.raw
  byte : ∀ {w l k}, P w → ByteIn s.heap.raw w l k →
    ByteIn s'.heap.raw w l k ∧ m'.find? (l,k) = m.find? (l,k)
  read : ∀ {w l o n xs}, P w → (Z ∨ 0 < n) → Covered s w l o n →
    s.heap.raw.readBytes l o n = some xs → s'.heap.raw.readBytes l o n = some xs
  owned : RetainsOwned p s s' g g'
  caps : RetainsCaps p s s' g g' P
  times : RetainsPoolTimes s s' g

private theorem slotStable {h h' : RawHeap} (st : Provenance.Stable h h') {rs xs bs}
    (read : h.slotBytes ww rs xs = some bs) : h'.slotBytes ww rs xs = some bs := by
  have word (rep z x) (ok : h.slotWord ww rep z = some x) : h'.slotWord ww rep z = some x := by
    cases rep <;> cases z <;> try exact ok
    all_goals
      obtain ⟨b,hb,rest⟩ := option_bind_some ok
      obtain ⟨_,get,base,size⟩ := st _ _ hb
      rw [RawHeap.slotWord,RawHeap.ptrWord,get,Option.bind_eq_bind,Option.bind_some,base,size]
      exact rest
  induction rs generalizing xs bs with
  | nil => cases xs <;> exact read
  | cons rep rs ih =>
    cases xs with
    | nil => cases read
    | cons z xs =>
      obtain ⟨x,one,step⟩ := option_bind_some read
      obtain ⟨ys,tail,eq⟩ := option_bind_some step
      rw [RawHeap.slotBytes,word _ _ _ one,Option.bind_eq_bind,Option.bind_some,ih tail,
        Option.bind_eq_bind,Option.bind_some]
      exact eq

/-- The witness world justifies reads and label stability. Transport keeps
the original coverage predicate on the element tree. -/
def Supported (s : ConcState) (P : WorldPerm → Prop) (cov : Loc → Nat → Prop) :=
  ∃ w, P w ∧ ∀ l k, cov l k → ByteIn s.heap.raw w l k

namespace Transport
variable {cov : Loc → Nat → Prop}
variable (f : Transport p s s' g g' m m' P Z)
include f

theorem cover {n} (safe : P W) (h : Covered s W l o n) : Covered s' W l o n :=
  fun k x y => (f.byte safe (h k x y)).1

theorem labels {ds n} (safe : P W) (h : Covered s W l o n) (len : ds.length = n)
    (tags : (Book m []).range l o ds) : (Book m' []).range l o ds := by
  intro j d hit
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [len] at lt
  change m'.find? _ = _
  rw [(f.byte safe (h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left lt o))).2]
  exact tags j d hit

theorem plain {n} (safe : P W) (pos : Z ∨ 0 < n) (h : Covered s W l o n)
    (pl : PlainAt (Book m []) s.heap.raw l o n) : PlainAt (Book m' []) s'.heap.raw l o n := by
  obtain ⟨xs,read,tags⟩ := pl
  exact ⟨_,f.read safe pos h read,
    f.labels safe h ((List.length_map _).trans (Provenance.readSize read)) tags⟩

private theorem disc {k cl j arm} (safe : P W)
    (decl : p.schema.lookup? k = some cl) (sel : listGet cl.arms j = some arm)
    (bytes : Covered s W l o cl.byteSize) (disc : s.heap.raw.discArm p.wordWidth l o cl.disc = some j) :
    s'.heap.raw.discArm p.wordWidth l o cl.disc = some j ∧
      ∀ {d n}, discRange p.wordWidth cl.disc 0 = (d,n) → 0 < n → Covered s W l (o+d) n := by
  obtain ⟨env,idx,sc⟩ := f.schema
  have sameProg := (index_sound idx).prog
  subst p
  let p := env.toProg
  have lay := Static.layout_of_get idx sc ((index_layouts idx _).trans decl)
  have sub {d n} (eq : discRange p.wordWidth cl.disc 0 = (d,n)) (nz : 0 < n) : Covered s W l (o+d) n := by
    have bd := (Bridge.disc_bound lay eq (Nat.ne_of_gt nz)
      (Nat.lt_of_le_of_lt (Nat.zero_le j)
        ((List.getElem?_eq_some_iff.mp ((listGet_eq ..).symm.trans sel)).elim fun h _ => h))).1
    intro k lo hi
    rw [Nat.add_assoc] at hi
    exact bytes k (Nat.le_trans (Nat.le_add_right _ _) lo)
      (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left bd o))
  refine ⟨?_,sub⟩
  · cases hd : cl.disc <;> rw [hd] at disc
    case unit => exact disc
    case tag d wd =>
      have nz : 0 < wd.byteWidth := by cases wd <;> decide
      have bound := sub (d := d) (by rw [hd]; rfl) nz
      rw [RawHeap.discArm] at disc ⊢
      cases rd : s.heap.raw.readBytes l (o+d) wd.byteWidth <;> rw [rd] at disc
      · cases disc
      rw [f.read safe (.inr nz) bound rd]
      exact disc
    case nicheZero d =>
      have bound := sub (d := d) (n := p.wordWidth.byteWidth) (by rw [hd]; rfl) p.wordWidth.byteWidth_pos
      obtain ⟨_,rd,out⟩ := option_bind_some disc
      rw [RawHeap.discArm,f.read safe (.inr p.wordWidth.byteWidth_pos) bound rd,
        Option.bind_eq_bind,Option.bind_some]
      exact out

theorem data {k ps cl j arm} (safe : Supported s P cov)
    (decl : p.schema.lookup? k = some cl) (len : ps.length = cl.poolArity)
    (b : ∀ k, o ≤ k → k < o+cl.byteSize → cov l k)
    (pod : (ElemTy.data k ps).isPod p.schema = true → PlainAt (Book m []) s.heap.raw l o cl.byteSize)
    (disc : s.heap.raw.discArm p.wordWidth l o cl.disc = some j) (sel : listGet cl.arms j = some arm)
    (pl : let d := discRange p.wordWidth cl.disc j
          0 < d.2 → PlainAt (Book m []) s.heap.raw l (o+d.1) d.2)
    (ih : (∀ b ∈ arm.fields, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) b.ty = some u →
      Sized p Z u) → TagFieldsWith p s' g' m' S tid frameId cur ex cov l o ps arm.fields inner) :
    TagElemWith p s' g' m' S tid frameId cur ex cov l o (.data k ps) inner := by
  obtain ⟨W,safe,proj⟩ := safe
  have bytes : Covered s W l o cl.byteSize := fun k x y => proj l k (b k x y)
  obtain ⟨env,idx,sc⟩ := f.schema
  have lay := Static.layout_of_get idx sc ((index_layouts idx _).trans decl)
  have size := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp lay).1).1).1).2
  have pos : 0 < cl.byteSize := Nat.pos_of_ne_zero (fun eq => by rw [eq] at size; cases size)
  obtain ⟨read,sub⟩ := f.disc safe decl sel bytes disc
  refine .data decl len b (fun h => f.plain safe (.inr pos) bytes (pod h))
    read sel ?_ (ih ?_)
  · dsimp only
    intro nz
    have eq : discRange p.wordWidth cl.disc 0 = discRange p.wordWidth cl.disc j := by
      cases hd : cl.disc <;> try rfl
      rw [hd,discRange] at nz
      split at nz
      · rename_i h; rw [Nat.beq_eq.mp h]
      cases nz
    exact f.plain safe (.inr nz) (sub eq nz) (pl nz)
  intro b mem et res
  obtain ⟨n,sz,nz,_⟩ := fieldSize idx sc decl sel mem res
  exact .inr ⟨n,sz,nz⟩

theorem poolEq : poolsW g' = poolsW g := by unfold poolsW; rw [f.pools]

omit f in
private theorem width {n} (sz : u.byteSize? p.wordWidth p.schema = some n) (ok : Sized p Z u) :
    Z ∨ 0 < n := by
  rcases ok with z | ⟨_,eq,pos⟩
  · exact .inl z
  cases sz.symm.trans eq
  exact .inr pos

def Lift (g : ConcGhost) (R S : View → PackEntry → Prop) :=
  ∀ {v} j en, listGet g.log j = some en → R v en → S v en

private theorem packSat {pd a} (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd a)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log cur e) :
    ConcEntrySat p s'.heap.raw g'.pools g'.log e pd a := by
  obtain ⟨_,_,sat',_⟩ := OwnedEntry.unfold (f.owned _ _ own)
  cases sat.decl.symm.trans sat'.decl
  cases sat.arm.symm.trans sat'.arm
  exact sat'

theorem pack (lift : Lift g R S) {ps rs j pd a xs}
    (b : ∀ k, o ≤ k → k < o+(rs.length * p.wordWidth.byteWidth) → cov l k)
    (get : listGet g.log j = some e) (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd a)
    (dom : DomPoolsAt g.pools cur ps e.pools)
    (eq : ex = true → pd.isCopy = false → ps = e.pools)
    (disc : StoredDisc rs pd.disc) (len : rs.length = pd.slotCount)
    (enc : s.heap.raw.slotBytes p.wordWidth rs e.slotVals = some xs)
    (rd : s.heap.raw.readBytes l o (rs.length * p.wordWidth.byteWidth) = some xs)
    (tags : (Book m []).range l o (Provenance.slotData p.wordWidth rs e.slotVals))
    (glob : Factor e.innerWorld g.globalWorld)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log cur e)
    (entry : R cur e)
    (ih : P e.innerWorld → TagCapListWith p s' g' m' S tid frameId cur e.armInst (e.caps a) e.innerWorld)
    (safe : Supported s P cov) (sm : P e.innerWorld) (ok : Sized p Z (.pack e.pid ps rs)) :
    TagElemWith p s' g' m' S tid frameId cur ex cov l o (.pack e.pid ps rs) e.innerWorld := by
  obtain ⟨W,safe,proj⟩ := safe
  have bytes : Covered s W l o (rs.length * p.wordWidth.byteWidth) := fun k x y => proj l k (b k x y)
  exact .pack b (f.log.lookup get) (f.packSat sat own)
    (by rw [f.pools]; exact dom)
    eq disc len (slotStable f.stable enc) (f.read safe (width (by rfl) ok) bytes rd)
    (f.labels safe bytes ((Provenance.length (Provenance.slotBytes enc)).trans
      (Provenance.readSize rd)) tags) (f.global sm glob)
    (f.owned _ _ own) (lift _ _ get entry) (ih sm)

theorem ref {k ps pv} (lift : Lift g R S) (h : LogRef g.log i k ps pv e) (a : R cur e) :
    LogRef g'.log i k ps pv e ∧ S cur e := by
  refine ⟨h.mono_log f.log,?_⟩
  obtain ⟨_,_,get,_⟩ := h
  exact lift _ _ get a

private theorem left {x y} (op : PCM.op x y = some W) (safe : P W) : P x :=
  f.smaller ⟨_,op⟩ safe

private theorem right {x y} (op : PCM.op x y = some W) (safe : P W) : P y :=
  f.smaller ⟨_,(PCM.op_comm ..).trans op⟩ safe

/- Apply the semantic frame only to a singleton, fixing its entire world.
Only heap facts are taken from the result. Recursive tags supply the entries
and the inner PCM decomposition, including for reclaim tickets. -/
private theorem singleton (safe : P W)
    (h : Decoding.Resource p g s.heap tid frameId cur i c W) :
    Decoding.Resource p g' s'.heap tid frameId cur i c W := by
  have vis := f.caps W safe tid frameId cur i [c] (.cons h .nil (PCM.op_unit_right _))
  cases vis with
  | cons hd tl op =>
    cases tl
    cases (PCM.op_unit_right _).symm.trans op
    exact hd

private theorem flat (safe : P W) (den : denoteFlatCap p.wordWidth i tid frameId c = some W)
    (sat : FlatSat p s.heap.raw i c) (link : CapLinked p.wordWidth s.heap g.pools g.atoms i cur c)
    (nr : match (generalizing := false) c with | .reclaim _ _ _ _ _ (.read _) => False | _ => True) :
    FlatSat p s'.heap.raw i c ∧ CapLinked p.wordWidth s'.heap g'.pools g'.atoms i cur c := by
  cases f.singleton safe (.flat den sat link nr) with
  | flat _ sat' link' => exact ⟨sat',link'⟩
  | copy | own | packCap => cases sat
  | reclaimCopy | reclaimOwn => cases nr

private theorem memSpan {t c lo hi q} (safe : P W)
    (sp : Span p s.heap.raw i t c lo hi r u)
    (h : Decoding.Resource p g s.heap tid frameId cur i (.mem t c lo hi (.read q)) W) :
    Span p s'.heap.raw i t c lo hi r u := by
  cases f.singleton safe h with
  | flat _ bad => cases bad
  | copy sp' | own sp' =>
    cases sp.1.symm.trans sp'.1
    cases sp.2.1.symm.trans sp'.2.1
    exact sp'

private theorem reclaimCopy {pr t c lo hi q} (safe : P W)
    (sp : Span p s.heap.raw i t c lo hi r u)
    (h : Decoding.Resource p g s.heap tid frameId cur i (.reclaim pr t c lo hi (.read q)) W) :
    Span p s'.heap.raw i t c lo hi r u ∧ RangeVisible s'.heap r cur := by
  cases f.singleton safe h with
  | flat _ _ _ bad => cases bad
  | reclaimCopy _ _ _ _ sp' _ _ rv | reclaimOwn _ _ _ _ sp' _ _ rv =>
    cases sp.1.symm.trans sp'.1
    cases sp.2.1.symm.trans sp'.2.1
    exact ⟨sp',rv⟩

private theorem reclaimOwn {pr t c lo hi pid pe sync es} (safe : P W)
    (den : denoteFlatCap p.wordWidth i tid frameId (.reclaim pr t c lo hi (.read (.share .one))) = some W)
    (key : i.poolId pr = some pid) (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync)
    (sp : Span p s.heap.raw i t c lo hi r u) (lin : t.isCopy p.schema p.packs = false)
    (rr : TagRoOwnedRange p s g m R tid frameId cur
      (fun l k => (pe.roOuter.lookup (.slot l k)).isReadable = true) pe r u es inner)
    (rv : RangeVisible s.heap r cur) (wv : WorldVisible s.heap inner cur) :
    Span p s'.heap.raw i t c lo hi r u ∧ RangeVisible s'.heap r cur ∧ WorldVisible s'.heap inner cur := by
  have old := rr.toRoOwnedRange
  have kept := f.singleton safe (.reclaimOwn den key get mode sp lin old rv wv)
  unfold Decoding.Resource at kept
  rw [f.pools] at kept
  cases kept with
  | flat _ _ _ bad => cases bad
  | reclaimCopy _ _ _ _ _ cp => cases lin.symm.trans cp
  | reclaimOwn _ key' get' _ sp' _ rr' rv' wv' =>
    cases key.symm.trans key'
    cases get.symm.trans get'
    cases sp.1.symm.trans sp'.1
    cases sp.2.1.symm.trans sp'.2.1
    cases depositWorld (f.unique get mode) old rr'
    exact ⟨sp',rv',wv'⟩

private theorem poolTotal : g.pools.totalWorld = some (poolsW g) := by
  rw [poolsW,f.total]; rfl

private theorem outer {pid pe sync} (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync) :
    Supported s P (fun l k => (pe.roOuter.lookup (.slot l k)).isReadable = true) := by
  have mem : pe.roOuter ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
  exact ⟨_,f.smaller (poolMember get mem f.poolTotal) f.poolSafe,fun _ _ rd => .inr rd⟩

private theorem poolByte {pid k} (b : PoolByteIn s.heap.raw g.pools pid l k) :
    PoolByteIn s'.heap.raw g'.pools pid l k := by
  have staticByte (st : ∃ blk, s.heap.raw.getBlock l = some blk ∧ blk.isStatic = true) :
      ∃ blk, s'.heap.raw.getBlock l = some blk ∧ blk.isStatic = true := by
    have safe : P .empty := f.smaller ⟨_,PCM.op_unit_left _⟩ f.poolSafe
    rcases (f.byte (k := k) safe (.inl st)).1 with hit | rd
    · exact hit
    cases rd
  rw [f.pools]
  rcases b with ⟨zero,st⟩ | ⟨pe,get,live,rd⟩
  · exact .inl ⟨zero,staticByte st⟩
  refine .inr ⟨pe,get,live,?_⟩
  cases mode : pe.mode <;> rw [mode] at rd
  · exact rd
  exact Or.imp_left staticByte rd

local macro "transportTags%" recursor:ident f:ident lift:ident h:ident
    p:ident src:ident s:ident g:ident m:ident S:ident P:ident Z:ident tid:ident frame:ident cur:ident : term =>
  `($recursor
    (motive_1 := fun i c w _ => $P w → TagCapWith $p $s $g $m $S $tid $frame $cur i c w)
    (motive_2 := fun i cs w _ => $P w → TagCapListWith $p $s $g $m $S $tid $frame $cur i cs w)
    (motive_3 := fun ex w r u x _ => Supported $src $P w → $P x → TagRangeWith $p $s $g $m $S $tid $frame $cur ex w r u x)
    (motive_4 := fun w pe r u es x _ => Supported $src $P w → (∀ a ∈ pe.roOwned, $P a.world) →
      TagRoOwnedRange $p $s $g $m $S $tid $frame $cur w pe r u es x)
    (motive_5 := fun ex w l o ps fs x _ => Supported $src $P w → $P x →
      (∀ b ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) b.ty = some u → Sized $p $Z u) →
      TagFieldsWith $p $s $g $m $S $tid $frame $cur ex w l o ps fs x)
    (motive_6 := fun ex w l o u x _ => Supported $src $P w → $P x → Sized $p $Z u →
      TagElemWith $p $s $g $m $S $tid $frame $cur ex w l o u x)
    (fun den sat link br b pl safe =>
      let kept := ($f).flat safe den sat link trivial
      .tag den kept.1 kept.2 br (($f).cover safe b)
        (fun nz => ($f).plain safe (.inr nz) b (pl nz)))
    (fun den sat link ok safe =>
      let kept := ($f).flat safe den sat link (notReclaim ok)
      .other den kept.1 kept.2 ok)
    (fun sp cp rd range ih safe =>
      .memCopy (($f).memSpan safe sp (.copy sp cp rd range.toElemRangeVisible)) cp rd
        ((ih ⟨_,safe,fun _ _ b => b⟩ (($f).left (PCM.op_unit_left _) safe)).mapCover
          (fun _ _ b => (($f).byte safe b).1)))
    (fun sp lin range op ih safe =>
      .memOwn (($f).memSpan safe sp (.own sp lin range.toElemRangeVisible op)) lin
        ((ih ⟨_,($f).left op safe,fun _ _ b => b⟩ (($f).right op safe)).mapCover
          (fun _ _ b => (($f).byte (($f).left op safe) b).1)) op)
    (fun den key get mode sp cp range rv disj ih safe =>
      let kept := ($f).reclaimCopy safe sp
        (.reclaimCopy den key get mode sp cp range.toElemRangeVisible rv disj)
      .reclaimCopy den key (by rw [($f).pools]; exact get) mode kept.1 cp
        (ih (($f).outer get mode) (($f).left (PCM.op_unit_left _) ($f).poolSafe)) kept.2 disj)
    (fun den key get mode sp lin rr rv wv ih safe =>
      let kept := ($f).reclaimOwn safe den key get mode sp lin rr rv wv
      .reclaimOwn den key (by rw [($f).pools]; exact get) mode kept.1 lin
        (ih (($f).outer get mode) (fun _ mem => ($f).smaller (($f).roFactor get mem) ($f).poolSafe))
        kept.2.1 kept.2.2)
    (fun r sat lin _ own a ih safe =>
      let ra := ($f).ref (cur := $cur) $lift r a
      .pack ra.1 (($f).packSat sat own) lin (ih safe) (($f).owned _ _ own) ra.2)
    (fun _ => .nil) (fun _ _ op hd tl safe =>
      .cons (hd (($f).left op safe)) (tl (($f).right op safe)) op)
    (fun _ _ => .nil) (fun sz pos _ _ op hd tl safe sm =>
      .cons sz pos (hd safe (($f).left op sm) (.inr ⟨_,sz,pos⟩)) (tl safe (($f).right op sm)) op)
    (fun _ _ => .nil) (fun sz pos mem eq iv _ _ op hd tl safe deposits =>
      .cons sz pos mem eq iv (hd safe (deposits _ mem) (.inr ⟨_,sz,pos⟩)) (tl safe deposits) op)
    (fun _ _ _ => .nil) (fun res _ _ op hd tl safe sm sizes =>
      .cons res (hd safe (($f).left op sm) (sizes _ (.head _) _ res))
        (tl safe (($f).right op sm) (fun _ mem => sizes _ (.tail _ mem))) op)
    (fun b pl safe _ ok => by
      obtain ⟨_,safe,proj⟩ := safe
      exact .bits b (($f).plain safe (width (by rfl) ok) (fun k x y => proj _ k (b k x y)) pl))
    (fun b get sat dom eq disc len enc rd tags glob own a _ ih =>
      ($f).pack $lift b get sat dom eq disc len enc rd tags glob own a ih)
    (fun cl len b pod d arm pl _ ih safe sm _ =>
      ($f).data safe cl len b pod d arm pl (ih safe sm))
    $h)

theorem cap (lift : Lift g R S) (h : TagCapWith p s g m R tid frameId cur i c W) :
    P W → TagCapWith p s' g' m' S tid frameId cur i c W :=
  transportTags% TagCapWith.rec f lift h p s s' g' m' S P Z tid frameId cur

theorem capList (lift : Lift g R S) (h : TagCapListWith p s g m R tid frameId cur i cs W) :
    P W → TagCapListWith p s' g' m' S tid frameId cur i cs W :=
  transportTags% TagCapListWith.rec f lift h p s s' g' m' S P Z tid frameId cur

theorem range (lift : Lift g R S) (h : TagRangeWith p s g m R tid frameId cur ex cov r u inner) :
    Supported s P cov → P inner → TagRangeWith p s' g' m' S tid frameId cur ex cov r u inner :=
  transportTags% TagRangeWith.rec f lift h p s s' g' m' S P Z tid frameId cur

theorem elem (lift : Lift g R S) (h : TagElemWith p s g m R tid frameId cur ex cov l o u inner) :
    Supported s P cov → P inner → Sized p Z u → TagElemWith p s' g' m' S tid frameId cur ex cov l o u inner :=
  transportTags% TagElemWith.rec f lift h p s s' g' m' S P Z tid frameId cur

/-- A register that mentions a log index must already resolve it before
an append. The heap witness may be historical for a stored payload. -/
def Known (p : Prog) (g g' : ConcGhost) (i : Inst) (t : V) (x : RawVal) :=
  g'.log = g.log ∨ ∃ h, ConcValSat p h g.pools g.log i t x

theorem old {j pv} (id : i.evalNom .pack pv = some j) (get : listGet g'.log j = some e)
    (past : g'.log = g.log ∨ ∃ n en, i.evalNom .pack pv = some n ∧ listGet g.log n = some en) :
    listGet g.log j = some e := by
  rcases past with eq | ⟨_,_,eq,h⟩
  · rw [← eq]; exact get
  cases id.symm.trans eq
  cases get.symm.trans (f.log.lookup h)
  exact h

private theorem world (fac : Factor inner (poolsW g)) (seen : WorldVisible s.heap inner cur) :
    WorldVisible s'.heap inner cur := by
  intro l k slot
  exact Nat.le_trans (f.times fac (slot.imp_left Or.inr)) (seen l k slot)

private theorem seen {pid}
    (tags : TagRangeWith p s g m R 0 0 cur false (PoolByteIn s.heap.raw g.pools pid) r u inner)
    (vis : RangeVisible s.heap r cur) : RangeVisible s'.heap r cur := by
  constructor
  intro k lo hi
  exact Nat.le_trans (f.times (Factor.refl _) (.inl ((tags.covered k lo hi).toByteIn f.poolTotal)))
    (vis.caught k lo hi)

theorem frozen {pid} (lift : Lift g R S) {j} (get : listGet g.log j = some e)
    (h : FrozenPackProvWith p s g m R cur pid e) :
    FrozenPackProvWith p s' g' m' S cur pid e := by
  obtain ⟨_,_,decl,arm,fac,wv,a,tags⟩ := h
  exact ⟨_,_,decl,arm,by rw [f.pools]; exact fac,f.world (FrozenWorld.toFactor fac f.poolTotal) wv,
    lift _ _ get a,
    f.capList lift tags (f.smaller (FrozenWorld.toFactor fac f.poolTotal) f.poolSafe)⟩

theorem poolRange {pid} (lift : Lift g R S) (fac : PoolInner g.pools pid inner)
    (tags : TagRangeWith p s g m R 0 0 cur false (PoolByteIn s.heap.raw g.pools pid) r u inner) :
    TagRangeWith p s' g' m' S 0 0 cur false (PoolByteIn s'.heap.raw g'.pools pid) r u inner := by
  have kept := f.range lift tags ⟨_,f.poolSafe,fun _ _ b => b.toByteIn f.poolTotal⟩
    (f.smaller (fac.toFactor f.poolTotal) f.poolSafe)
  exact kept.mapCover (fun _ _ b => f.poolByte b)

private theorem view (pid : Nat) : poolView g'.pools pid = poolView g.pools pid := by
  rw [f.pools]

private theorem derived {d et}
    (der : RwDerived p s.heap.raw d et r u)
    (bytes : ∀ k, d.lo ≤ k → k < d.hi → ByteIn s.heap.raw (poolsW g) d.loc k) :
    RwDerived p s'.heap.raw d et r u ∧
      ∀ k, r.lo ≤ k → k < r.hi → ByteIn s.heap.raw (poolsW g) r.loc k := by
  induction der with
  | refl => exact ⟨.refl,bytes⟩
  | subrange sz pos loc lo lt hi start len =>
    refine ⟨.subrange sz pos loc lo lt hi start len,?_⟩
    rw [loc]
    exact fun k a b => bytes k (Nat.le_trans lo a) (Nat.lt_of_lt_of_le b hi)
  | pod cp cp' loc lo lt hi al aligned sz pos len =>
    obtain ⟨_,get,nz,mod⟩ := aligned
    obtain ⟨_,hit,base,_⟩ := f.stable _ _ get
    refine ⟨.pod cp cp' loc lo lt hi al ⟨_,hit,nz,by rw [base]; exact mod⟩ sz pos len,?_⟩
    rw [loc]
    exact fun k a b => bytes k (Nat.le_trans lo a) (Nat.lt_of_lt_of_le b hi)
  | field decl ps size read sel mem res sz pos bound eq =>
    rw [size] at bytes
    refine ⟨.field decl ps size (f.disc f.poolSafe decl sel bytes read).1 sel mem res sz pos bound eq,?_⟩
    rw [eq]
    intro k lo hi
    apply bytes k (Nat.le_trans (Nat.le_add_right ..) lo)
    exact Nat.lt_of_lt_of_le hi (by dsimp only; rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _)
  | trans _ _ left right =>
    obtain ⟨a,ok⟩ := left bytes
    obtain ⟨b,more⟩ := right ok
    exact ⟨.trans a b,more⟩

private theorem poolDerived {pid} (old : PoolRwDerived p s.heap.raw g.pools pid r u) :
    PoolRwDerived p s'.heap.raw g'.pools pid r u := by
  rw [f.pools]
  intro ne pe get alive mode lt
  obtain ⟨sl,mem,der⟩ := old ne pe get alive mode lt
  exact ⟨sl,mem,(f.derived der (f.roots get alive mode mem)).1⟩

theorem val (lift : Lift g R S) (h : ValProvWith p s g m R i cur eff ty v)
    (known : Known p g g' i ty v) : ValProvWith p s' g' m' S i cur eff ty v := by
  cases ty with
  | ptr _ owner _ _ =>
    cases owner <;> cases v <;> try exact True.intro
    intro pid lo hi u key live a b eq
    rw [f.pools] at live
    obtain ⟨same,_,fac,wv,rv,der,t⟩ := h pid lo hi u key live a b eq
    exact ⟨same,_,by rw [f.pools]; exact fac,f.world (fac.toFactor f.poolTotal) wv,
      by rw [f.pools]; exact f.seen t rv,f.poolDerived der,
      by rw [f.view]; exact f.poolRange lift fac t⟩
  | closure =>
    cases v <;> try exact True.intro
    intro pid key live
    rw [f.pools] at live
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,fac,wv,rv,der,t⟩ := h pid key live
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spec,res,by rw [f.pools]; exact fac,
      f.world (fac.toFactor f.poolTotal) wv,by rw [f.pools]; exact f.seen t rv,f.poolDerived der,
      by rw [f.view]; exact f.poolRange lift fac t⟩
  | packTag _ _ pv owner | packSlot _ _ pv _ _ owner =>
    have past : g'.log = g.log ∨ ∃ n en, i.evalNom .pack pv = some n ∧ listGet g.log n = some en := by
      rcases known with eq | ⟨_,sat⟩
      · exact .inl eq
      cases v <;> try cases sat
      all_goals
        rename_i en rest
        obtain ⟨⟨n,_,id,get,_⟩,_⟩ := rest
        exact .inr ⟨n,en,id,get⟩
    cases owner <;> cases v <;> try exact True.intro
    all_goals
      first
      | exact fun j en id get =>
          let src := f.old id get past
          lift _ _ src (h j en id src)
      | intro pid j en key live id get
        rw [f.pools] at live
        have src := f.old id get past
        exact f.frozen lift src (h pid j en key live id src)
  | _ => exact True.intro

theorem payload (lift : Lift g R S) (h : PayloadProvWith p s g m R i cur ts vs)
    (known : g'.log = g.log ∨ ∃ heap log, PackLogExt log g.log ∧
      ConcPayloadSat p heap g.pools log i ts vs) : PayloadProvWith p s' g' m' S i cur ts vs := by
  induction h with
  | nil => exact .nil
  | pad _ ih =>
    apply PayloadProvWith.pad
    apply ih
    rcases known with eq | ⟨_,_,ext,sat⟩
    · exact .inl eq
    cases sat with | pad tl => exact .inr ⟨_,_,ext,tl⟩
  | cons hd _ ih =>
    rcases known with eq | ⟨_,_,ext,sat⟩
    · exact .cons (f.val lift hd (.inl eq)) (ih (.inl eq))
    cases sat with
    | cons val tl =>
      exact .cons (f.val lift hd (.inr ⟨_,val.mono_log ext⟩)) (ih (.inr ⟨_,_,ext,tl⟩))

omit f in
private theorem historical {log pools} (hist : ConcPackLogWf p pools log) (mem : e ∈ log) :
    ∃ h d a, ConcEntrySat p h pools log e d a := by
  induction hist with
  | nil => cases mem
  | append _ sat ih =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨_,_,_,old⟩ := ih left
      exact ⟨_,_,_,old.mono_log (packLogExt_append ..)⟩
    cases List.mem_singleton.mp right
    exact ⟨_,_,_,sat.mono_log (packLogExt_append ..)⟩

/-- The witness carries membership only along actual lookups. A fixed
log needs no membership premise, even for a newly constructed payload. -/
theorem entry (known : g'.log = g.log ∨ e ∈ g.log) (h : EntryValProv p s g m cur e) :
    EntryValProv p s' g' m' cur e := by
  refine ⟨fun w en => (g'.log = g.log ∨ en ∈ g.log) ∧ EntryValProv p s g m w en, ?_,known,h⟩
  intro w en ⟨src,prov⟩
  obtain ⟨_,_,decl,arm,tags⟩ := prov.unfold
  refine ⟨_,_,decl,arm,f.payload (fun _ _ get a =>
    ⟨.inr (List.mem_of_getElem? ((listGet_eq ..).symm.trans get)),a⟩) tags ?_⟩
  rcases src with eq | mem
  · exact .inl eq
  obtain ⟨_,_,_,sat⟩ := historical f.history mem
  cases decl.symm.trans sat.decl
  cases arm.symm.trans sat.arm
  obtain ⟨_,ext,pl,_⟩ := sat.payload
  exact .inr ⟨_,_,ext,pl⟩

theorem live : Lift g (EntryValProv p s g m) (EntryValProv p s' g' m') :=
  fun _ _ get => f.entry (.inr (List.mem_of_getElem? ((listGet_eq ..).symm.trans get)))

theorem staticElems (old : ProvInv p types env s g m z)
    (locs : s'.heap.raw.staticLocs = s.heap.raw.staticLocs) :
    ∀ st l u, st ∈ p.statics → s'.heap.raw.staticLocs.lookup st.id = some l →
      resolveElem (fun _ => some 0) st.elemTy = some u →
      TagRangeLive p s' g' m' 0 0 .empty false (PoolByteIn s'.heap.raw g'.pools 0)
        ⟨l,0,st.bytes.length⟩ u .empty := by
  intro st l u mem loc res
  rw [locs] at loc
  exact f.poolRange f.live (.inl ⟨rfl,rfl⟩) (old.staticElems st l u mem loc res)

end Transport

private theorem schemaOf (verified : verifyProg p = .ok ()) (idx : index p = some env) :
    ∃ env, index p = some env ∧ schemaOK env = true := by
  refine ⟨env,idx,?_⟩
  rw [verifyProg,idx] at verified
  dsimp only at verified
  cases sc : schemaOK env with
  | true => rfl
  | false => rw [sc] at verified; cases verified

theorem DisjointW.smaller {x} (fac : Factor W W') (d : DisjointW x W') : DisjointW x W := by
  obtain ⟨_,op⟩ := fac
  obtain ⟨_,sum⟩ := d
  obtain ⟨_,part,_⟩ := PCM.op_assoc_left op sum
  exact ⟨_,part⟩

private theorem outsideWrite {h : RawHeap} {b k j n perm}
    (get : h.getBlock l = some b) (dyn : b.isStatic = false)
    (full : perm = Perm.share .one ∨ perm = .uninit)
    (d : DisjointW (WorldPerm.slotRange l o (o+n) perm) W)
    (byte : ByteIn h W k j) : k ≠ l ∨ j < o ∨ o+n ≤ j := by
  by_cases eq : k = l
  · subst k
    by_cases low : o ≤ j
    · by_cases hi : j < o+n
      · exfalso
        rcases byte with ⟨_,hit,st⟩ | rd
        · cases get.symm.trans hit; cases st.symm.trans dyn
        obtain ⟨_,op⟩ := d
        have atKey := SortedFinMap.op_lookup op (.slot l j)
        rw [WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,hi⟩] at atKey
        have ex : PCM.Exclusive perm := by
          rcases full with rfl | rfl
          · exact Perm.exclusive_share_one
          exact Perm.exclusive_uninit
        rw [ex _ _ atKey] at rd
        cases rd
      exact .inr (.inr (Nat.le_of_not_lt hi))
    exact .inr (.inl (Nat.lt_of_not_ge low))
  exact .inl eq

private theorem writeReads {h h' : RawHeap} {b xs}
    (get : h.getBlock l = some b) (write : h.writeBytes l o xs = some h') :
    Provenance.Stable h h' ∧ ∀ k j n,
      (∀ i, j ≤ i → i < j+n → k ≠ l ∨ i < o ∨ o+xs.length ≤ i) →
      h'.readBytes k j n = h.readBytes k j n := by
  unfold RawHeap.writeBytes at write
  rw [get] at write
  dsimp only at write
  split at write <;> try contradiction
  rename_i ok
  cases write
  obtain ⟨_,_,fits,len⟩ := ok
  let bs := b.bytes.take o ++ (xs.map some ++ b.bytes.drop (o+xs.length))
  let a := {b with bytes := bs}
  obtain ⟨st,now,same⟩ := Placement.Provenance.edit (b := a) get rfl rfl rfl
  refine ⟨st,?_⟩
  intro k j n outside
  change (Placement.Provenance.edited h a).readBytes k j n = _
  unfold RawHeap.readBytes
  by_cases eq : k = l
  · subst k
    have pre := List.length_take_of_le (l := b.bytes)
      (Nat.le_trans (Nat.le_add_right o xs.length) (len.symm ▸ fits))
    have plen : bs.length = b.size := by
      unfold bs
      rw [List.length_append,List.length_append,pre,List.length_map,List.length_drop,
        len,← Nat.add_assoc,Nat.add_sub_of_le fits]
    have slice : (bs.drop j).take n = (b.bytes.drop j).take n := by
      apply List.ext_getElem?
      intro i
      by_cases lt : i < n
      · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,
          List.getElem?_drop,List.getElem?_drop]
        unfold bs
        rcases outside (j+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left lt _) with bad | lo | hi
        · exact False.elim (bad rfl)
        · rw [List.getElem?_append_left (by rw [pre]; exact lo),List.getElem?_take_of_lt lo]
        have le := Nat.le_trans (Nat.le_add_right o xs.length) hi
        rw [List.getElem?_append_right (pre.symm ▸ le),pre,
          List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_sub_of_add_le' hi),
          List.length_map,List.getElem?_drop,Nat.sub_sub,Nat.add_sub_of_le hi]
      have ge := Nat.le_of_not_lt lt
      rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le ..) ge),
        List.getElem?_eq_none (Nat.le_trans (List.length_take_le ..) ge)]
    rw [now,get]
    dsimp only [a]
    rw [slice,plen,len]
  rw [same k eq]

/-- The caller supplies the semantic frame facts for its ghost transition.
The byte frame follows from exclusivity of the permission being written. -/
structure DisjointWrite (p : Prog) (s s' : ConcState) (g g' : ConcGhost)
    (l o : Nat) (ds : List ByteVal) (wr : WorldPerm) : Prop where
  edit : ∃ blk xs perm, s.heap.raw.getBlock l = some blk ∧ blk.isStatic = false ∧
    s.heap.raw.writeBytes l o xs = some s'.heap.raw ∧ RealizesBytes p.wordWidth s'.heap.raw ds xs ∧
    wr = WorldPerm.slotRange l o (o+xs.length) perm ∧ (perm = .share .one ∨ perm = .uninit)
  pools : g'.pools = g.pools
  log : g'.log = g.log
  poolSafe : DisjointW wr (poolsW g)
  global : ∀ {w}, DisjointW wr w → Factor w g.globalWorld → Factor w g'.globalWorld
  retains_owned : RetainsOwned p s s' g g'
  retains_caps : RetainsCaps p s s' g g' (DisjointW wr)
  times : RetainsPoolTimes s s' g

variable {ds : List ByteVal} {wr : WorldPerm} {k j : Nat}

theorem DisjointWrite.transport (edit : DisjointWrite p s s' g g' l o ds wr)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) :
    Transport p s s' g g' m (Provenance.put m l o ds) (DisjointW wr) True := by
  obtain ⟨_,_,_,get,dyn,write,real,rfl,full⟩ := edit.edit
  obtain ⟨st,read⟩ := writeReads get write
  refine ⟨schemaOf verified idx,valid.history,by rw [edit.log]; exact packLogExt_refl _,
    edit.pools,valid.separated.pools,edit.poolSafe,roOwnedFactor valid,rwCovered valid,uniqueDeposits valid,
    DisjointW.smaller,edit.global,st,?_,?_,edit.retains_owned,
    edit.retains_caps,edit.times⟩
  · intro w k i safe byte
    refine ⟨?_,Provenance.outside ?_⟩
    · rcases byte with ⟨_,hit,stat⟩ | rd
      · exact .inl ⟨_,RawHeap.static_preserved hit stat (.inl write),stat⟩
      exact .inr rd
    rw [Provenance.length real]
    exact outsideWrite get dyn full safe byte
  intro w k j n xs safe _ cover rd
  exact (read k j n fun i lo hi => outsideWrite get dyn full safe (cover i lo hi)).trans rd

theorem TagCapWith.ofDisjointWrite (h : TagCapWith p s g m R tid frameId cur i c W)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) (lift : Transport.Lift g R S) :
    TagCapWith p s' g' (Provenance.put m l o ds) S tid frameId cur i c W := by
  have f := edit.transport (m := m) verified idx valid
  exact f.cap lift h safe

theorem TagCapListWith.ofDisjointWrite (h : TagCapListWith p s g m R tid frameId cur i cs W)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) (lift : Transport.Lift g R S) :
    TagCapListWith p s' g' (Provenance.put m l o ds) S tid frameId cur i cs W := by
  have f := edit.transport (m := m) verified idx valid
  exact f.capList lift h safe

theorem TagRangeWith.ofDisjointWrite (h : TagRangeWith p s g m R tid frameId cur ex (ByteIn s.heap.raw W) r u inner)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) (sm : DisjointW wr inner) (lift : Transport.Lift g R S) :
    TagRangeWith p s' g' (Provenance.put m l o ds) S tid frameId cur ex (ByteIn s'.heap.raw W) r u inner := by
  have f := edit.transport (m := m) verified idx valid
  exact (f.range lift h ⟨_,safe,fun _ _ b => b⟩ sm).mapCover (fun _ _ b => (f.byte safe b).1)

theorem TagElemWith.ofDisjointWrite (h : TagElemWith p s g m R tid frameId cur ex (ByteIn s.heap.raw W) k j u inner)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) (sm : DisjointW wr inner) (lift : Transport.Lift g R S) :
    TagElemWith p s' g' (Provenance.put m l o ds) S tid frameId cur ex (ByteIn s'.heap.raw W) k j u inner := by
  have f := edit.transport (m := m) verified idx valid
  exact (f.elem lift h ⟨_,safe,fun _ _ b => b⟩ sm (.inl trivial)).mapCover (fun _ _ b => (f.byte safe b).1)

theorem TagCapLive.ofDisjointWrite (h : TagCapLive p s g m tid frameId cur i c W)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) : TagCapLive p s' g' (Provenance.put m l o ds) tid frameId cur i c W :=
  TagCapWith.ofDisjointWrite h verified idx valid edit safe
    (edit.transport verified idx valid).live

theorem TagCapListLive.ofDisjointWrite (h : TagCapListLive p s g m tid frameId cur i cs W)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) : TagCapListLive p s' g' (Provenance.put m l o ds) tid frameId cur i cs W :=
  TagCapListWith.ofDisjointWrite h verified idx valid edit safe
    (edit.transport verified idx valid).live

theorem TagRangeLive.ofDisjointWrite (h : TagRangeLive p s g m tid frameId cur ex (ByteIn s.heap.raw W) r u inner)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) (sm : DisjointW wr inner) :
    TagRangeLive p s' g' (Provenance.put m l o ds) tid frameId cur ex (ByteIn s'.heap.raw W) r u inner :=
  TagRangeWith.ofDisjointWrite h verified idx valid edit safe sm
    (edit.transport verified idx valid).live

theorem TagElemLive.ofDisjointWrite (h : TagElemLive p s g m tid frameId cur ex (ByteIn s.heap.raw W) k j u inner)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr)
    (safe : DisjointW wr W) (sm : DisjointW wr inner) :
    TagElemLive p s' g' (Provenance.put m l o ds) tid frameId cur ex (ByteIn s'.heap.raw W) k j u inner :=
  TagElemWith.ofDisjointWrite h verified idx valid edit safe sm
    (edit.transport verified idx valid).live

theorem ValProv.ofDisjointWrite (h : ValProv p s g m i cur eff ty v)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr) :
    ValProv p s' g' (Provenance.put m l o ds) i cur eff ty v := by
  have f := edit.transport (m := m) verified idx valid
  exact f.val f.live h (.inl edit.log)

theorem EntryValProv.ofDisjointWrite (h : EntryValProv p s g m cur e)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (edit : DisjointWrite p s s' g g' l o ds wr) :
    EntryValProv p s' g' (Provenance.put m l o ds) cur e := by
  have f := edit.transport (m := m) verified idx valid
  exact f.entry (.inl edit.log) h

/-- A return value may also carry semantic visibility obligations. These
are supplied by the semantic frame proof for allocation or deallocation. -/
def RetainsVisible (p : Prog) (s s' : ConcState) (g g' : ConcGhost) :=
  ∀ i cur t x, ValVisible p s.heap g.pools g.atoms g.log i cur cur t x →
    ValVisible p s'.heap g'.pools g'.atoms g'.log i cur cur t x

structure HeapFrame (p : Prog) (s s' : ConcState) (g g' : ConcGhost) (m : ByteMap)
    (P : WorldPerm → Prop) (Z : Prop) : Prop extends Transport p s s' g g' m m P Z where
  safe : ∀ {w}, Factor w g'.globalWorld → P w
  same : s'.heap = {s.heap with raw := s'.heap.raw}
  atoms : g'.atoms = g.atoms
  code : s'.heap.raw.codeAddrs = s.heap.raw.codeAddrs
  block : ∀ k b, s.heap.raw.getBlock k = some b →
    ∃ c, s'.heap.raw.getBlock k = some c ∧ c = {b with alive := c.alive}
  statics : s'.heap.raw.staticLocs = s.heap.raw.staticLocs
  back : ∀ k b, s'.heap.raw.getBlock k = some b → b.isStatic = true → s.heap.raw.getBlock k = some b
  both : ∀ k j n xs ys, s.heap.raw.readBytes k j n = some xs →
    s'.heap.raw.readBytes k j n = some ys → xs = ys
  realized : RealizesHeap p.wordWidth s'.heap.raw m
  visible : RetainsVisible p s s' g g'

private theorem bodyAt {tid r tg} (valid : ConcGhost.Valid p types s env g)
    (gh : g.threads.find? tid = some tg) (th : s.threads.find? tid = some r) :
    ThreadBodyWf p types env s g.log g.pools g.atoms r tg := by
  have rel := valid.threads _ (packLogExt_refl _) tid
  unfold ConcGhost.ThreadAt at rel
  rw [th,gh] at rel
  obtain ⟨info⟩ := rel
  exact info.2.2.1.body

theorem StackRetProv.ofStep {tid r tg y j}
    (valid : ConcGhost.Valid p types s env g)
    (gh : g.threads.find? tid = some tg) (th : s.threads.find? tid = some r)
    (ready : r.completed = none) (step : ScopeStep tg.ctx tg.inst y j)
    (ok : StackRetProv p (RetSpec.ofFunc tg.func tg.inst) tg.rootRet tg.saved) :
    StackRetProv p (RetSpec.ofFunc tg.func j) tg.rootRet tg.saved := by
  have body := bodyAt valid gh th
  unfold ThreadBodyWf at body
  rw [ready] at body
  obtain ⟨_,act,⟨ft,get,_⟩,ctrl,_⟩ := body
  exact ok.mono (ctrl ft get) step act.realizes

theorem targetLive {obj : AtomicObjectEntry} {ps pd a view}
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (hit : g.atoms.find? k = some obj)
    (ty : obj.ty = .ptr e.pid ps) (dom : DomPoolsAt g.pools view ps e.pools)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd a)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log view e)
    (held : TargetHeld p s g obj) : Slots.Live s.heap.raw e.slotVals := by
  obtain ⟨_,tid,tg,r,et,idx',gh,th,ready,res,auth⟩ := held
  cases idx.symm.trans idx'
  have body := bodyAt valid gh th
  unfold ThreadBodyWf at body
  rw [ready] at body
  have heap := valid.heap _ (packLogExt_refl _) valid.history
  have reader : Decoding.Reader p types env s g r tg.toActivation := ⟨idx,heap,body.2.1⟩
  have shape := (heap.atomic.objects _ _ hit).2.2.1
  rw [ty] at shape
  obtain ⟨_,_,rep,_,get,copy,_,_,_,_,_,elem⟩ := shape env idx
  cases get.symm.trans ((index_packs idx _).trans sat.decl)
  rw [elem] at res
  cases et <;> try cases res
  all_goals
    obtain ⟨_,ids,eq⟩ := option_bind_some res
    cases eq
  all_goals
    rw [dom.eq] at ids
    apply Decoding.live (tid := tid) (frame := r.frameId) reader (checkedPacks idx verified)
      ids auth sat own
    have ma := List.mem_of_getElem? ((listGet_eq ..).symm.trans sat.arm)
    rw [sat.cartesian copy,PackEntry.caps,List.isEmpty_iff.mp (Decoding.allTrue.mp copy a ma)]
    exact .nil

namespace HeapFrame

variable (f : HeapFrame p s s' g g' m P Z) {pools : PoolTable} {log : PackLog}
include f

theorem msgs : s'.heap.msgs = s.heap.msgs := by rw [f.same]

theorem value {v x}
    (sat : ConcValSat p s.heap.raw pools log i v x) : ConcValSat p s'.heap.raw pools log i v x := by
  cases v <;> cases x <;> first | exact sat | exact False.elim sat | skip
  all_goals try (cases ‹BitsRep› <;> exact sat)
  case fnPtr.word =>
    obtain ⟨fn,look,fast,code,sig⟩ := sat
    exact ⟨fn,look,fast,f.code.symm ▸ code,sig⟩
  case closure.ptr =>
    obtain ⟨b,get,lt,owner⟩ := sat
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    refine ⟨c,hit,(by rw [e]; exact lt),?_⟩
    rw [e]; exact owner
  case ptr.ptr =>
    obtain ⟨b,stop,al,sz,get,own,lo,hi,lt,bound,align,modulus,rest⟩ := sat
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    refine ⟨c,stop,al,sz,hit,?_,lo,hi,lt,(by rw [e]; exact bound),align,(by rw [e]; exact modulus),rest⟩
    rw [e]
    rename_i ty o lo' hi' l off
    cases o <;> exact own
  case align.zeroSlot =>
    obtain ⟨l,u,id,pos,b,get,modulus⟩ := sat
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    exact ⟨l,u,id,pos,c,hit,by rw [e]; exact modulus⟩

theorem entrySat {e pd a}
    (sat : ConcEntrySat p s.heap.raw pools log e pd a) : ConcEntrySat p s'.heap.raw pools log e pd a := by
  obtain ⟨past,ext,pay,zs⟩ := sat.payload
  refine ⟨sat.toEntryShape,past,ext,?_,fun x m => f.value (zs x m)⟩
  generalize a.valTypes.map _ = vs at pay ⊢
  generalize e.slotVals = xs at pay ⊢
  induction pay with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (f.value hd) ih

theorem linked {cur} (h : CapLinked p.wordWidth s.heap g.pools g.atoms i cur c) :
    CapLinked p.wordWidth s'.heap g'.pools g'.atoms i cur c := by
  rw [f.atoms,f.pools,f.same]
  cases c <;> exact h

theorem retVals {cur}
    (vis : ListMatches (fun t x => ConcValSat p s.heap.raw g.pools g.log i t x ∧
      ValVisible p s.heap g.pools g.atoms g.log i cur cur t x) ts vs)
    (vals : ListMatches (ValProv p s g m i cur cur) ts vs) :
    ListMatches (fun t x => ConcValSat p s'.heap.raw g'.pools g'.log i t x ∧
      ValVisible p s'.heap g'.pools g'.atoms g'.log i cur cur t x) ts vs ∧
    ListMatches (ValProv p s' g' m i cur cur) ts vs := by
  induction ts generalizing vs with
  | nil => cases vs <;> exact ⟨vis,vals⟩
  | cons t ts ih =>
    cases vs with
    | nil => cases vis
    | cons x xs =>
      obtain ⟨⟨sat,seen⟩,rest⟩ := vis
      obtain ⟨v,tail⟩ := vals
      obtain ⟨rest',tail'⟩ := ih rest tail
      exact ⟨⟨⟨by rw [f.pools]; exact (f.value sat).mono_log f.log,
        f.visible _ _ _ _ seen⟩,rest'⟩,f.val f.live v (.inr ⟨_,sat⟩),tail'⟩

end HeapFrame

def ActivationProv (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (tid frameId : Nat) (cur : View) (eff : Nat → View) (regs : RegEnv) (a : Activation) :=
  TagCapListLive p s g m tid frameId cur a.inst (a.ctx.liveCaps.map Prod.snd) a.frameWorld ∧
    ∀ rv ty val, a.ctx.val rv = some ty → regs.find? rv = some val →
      ValProv p s g m a.inst cur (eff rv) ty val

def RunningProv (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (tid : Nat) (r : ThreadState) (tg : ThreadGhost) :=
  ActivationProv p s g m tid r.frameId r.curView r.effView r.regs tg.toActivation ∧
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s g m tid fr.frameId r.curView
        (fun rv => r.curView.join (fr.savedDeps.get rv)) fr.regs a.toActivation) r.callStack tg.saved

/-- Heap transport acts on the activations. Scope changes act on the return edges. -/
def RunningProvWithRet (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (tid : Nat) (r : ThreadState) (tg : ThreadGhost) :=
  RunningProv p s g m tid r tg ∧
    StackRetProv p (RetSpec.ofFunc tg.func tg.inst) tg.rootRet tg.saved

def CompletedProv (p : Prog) (s : ConcState) (g : ConcGhost) (m : ByteMap)
    (tid : Nat) (r : ThreadState) (tg : ThreadGhost) (vs : List RawVal) :=
  RetSatisfiesWith p s.heap g.log g.pools g.atoms tid r.frameId r.curView tg.rootRet vs
    tg.threadWorld tg.inst ∧
    TagCapListLive p s g m tid r.frameId r.curView tg.inst tg.rootRet.resources tg.threadWorld ∧
    ListMatches (ValProv p s g m tg.inst r.curView r.curView) tg.rootRet.vals vs

/-- Only changed threads need a fresh proof. Unchanged threads use the
old entries in both maps, including their original saved activations. -/
def ThreadChanges (p : Prog) (s s' : ConcState) (g g' : ConcGhost) (m : ByteMap) :=
  ∀ tid tg r, g'.threads.find? tid = some tg → s'.threads.find? tid = some r →
    (g.threads.find? tid = some tg ∧ s.threads.find? tid = some r) ∨
    ((r.completed = none → RunningProvWithRet p s' g' m tid r tg) ∧
      ∀ vs, r.completed = some vs → r.joined = false → CompletedProv p s' g' m tid r tg vs)

namespace HeapFrame

variable (f : HeapFrame p s s' g g' m P Z)
include f

theorem activation {tid frame fid regs cur eff stk a}
    (wf : ActivationWf p types s.heap g.log g.pools g.atoms tid frame fid regs cur eff stk a)
    (h : ActivationProv p s g m tid frame cur eff regs a) (safe : P a.frameWorld) :
    ActivationProv p s' g' m tid frame cur eff regs a := by
  refine ⟨f.capList f.live h.1 safe,?_⟩
  intro rv ty val hv hit
  obtain ⟨_,get,sat,_⟩ := wf.regsSat _ _ hv
  cases hit.symm.trans get
  exact f.val f.live (h.2 _ _ _ hv hit) (.inr ⟨_,sat⟩)

theorem saved {r frames stack}
    (wf : ListMatches (FrameWf p types env s.heap g.log g.pools g.atoms r) frames stack)
    (tags : ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s g m r.tid fr.frameId r.curView
        (fun rv => r.curView.join (fr.savedDeps.get rv)) fr.regs a.toActivation) frames stack)
    (prod : worldProduct (stack.map (fun a => a.frameWorld)) = some W) (safe : P W) :
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      ActivationProv p s' g' m r.tid fr.frameId r.curView
        (fun rv => r.curView.join (fr.savedDeps.get rv)) fr.regs a.toActivation) frames stack := by
  induction frames generalizing stack W with
  | nil => cases stack <;> exact tags
  | cons fr fs ih =>
    cases stack with
    | nil => cases wf
    | cons a stack =>
      obtain ⟨_,tail,op⟩ := option_bind_some prod
      obtain ⟨hd,tl⟩ := wf
      obtain ⟨u,v⟩ := tags
      exact ⟨f.activation hd.saved u (f.smaller ⟨_,op⟩ safe),
        ih tl v tail (f.smaller ⟨_,(PCM.op_comm ..).trans op⟩ safe)⟩

theorem rebuild (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (valid' : ConcGhost.Valid p types s' env g')
    (old : ProvInv p types env s g m z) (changes : ThreadChanges p s s' g g' m) :
    ProvInv p types env s' g' m z := by
  have safe {tid tg} (gh : g'.threads.find? tid = some tg) : P tg.threadWorld := by
    obtain ⟨_,_,_,_,op⟩ := ConcStateWf.thread_disjoint_world valid' gh
    exact f.safe ⟨_,op⟩
  refine ⟨f.realized,by rw [f.msgs]; exact f.stable.msgs old.realMsgs,
    ⟨old.static.checked,?_⟩,f.toTransport.staticElems old f.statics,by rw [f.msgs]; exact old.latest,?_,?_,?_,?_⟩
  · obtain ⟨_,_,inst,tags⟩ := old.static.installed
    rw [f.statics]
    exact ⟨_,_,inst,fun k j d hit ⟨_,get,st⟩ => tags k j d hit ⟨_,f.back _ _ get st,st⟩⟩
  · intro tid tg r gh th ready
    suffices h : RunningProvWithRet p s' g' m tid r tg from ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
    rcases changes _ _ _ gh th with ⟨gh0,th0⟩ | changed
    · have rel := valid.threads _ (packLogExt_refl _) tid
      unfold ConcGhost.ThreadAt at rel
      rw [th0,gh0] at rel
      obtain ⟨info⟩ := rel
      have body := info.2.2.1.body
      unfold ThreadBodyWf at body
      rw [ready] at body
      obtain ⟨_,act,_,_,stack,_,prod⟩ := body
      obtain ⟨caps,vals,frames,ret⟩ := old.threads _ _ _ gh0 th0 ready
      obtain ⟨_,tail,op⟩ := option_bind_some prod
      rw [← info.1] at caps frames ⊢
      exact ⟨⟨f.activation act ⟨caps,vals⟩ (f.smaller ⟨_,op⟩ (safe gh)),
        f.saved stack frames tail (f.smaller ⟨_,(PCM.op_comm ..).trans op⟩ (safe gh))⟩,ret⟩
    exact changed.1 ready
  · intro tid tg r vs gh th done waiting
    rcases changes _ _ _ gh th with ⟨gh0,th0⟩ | changed
    · obtain ⟨⟨ext,vis,_,links,handles⟩,caps,vals⟩ := old.completed _ _ _ _ gh0 th0 done waiting
      obtain ⟨vis',vals'⟩ := f.retVals vis vals
      have caps' := f.capList f.live caps (safe gh)
      exact ⟨⟨ext,vis',caps'.toCapListVis,fun c h => f.linked (links c h),handles⟩,caps',vals'⟩
    exact changed.2 _ done waiting
  · intro k obj hit
    have prev := hit
    rw [f.atoms] at prev
    obtain ⟨xs,ds,rd,labels,tag,ptr⟩ := old.objects _ _ prev
    obtain ⟨_,_,_,_,rd'⟩ :=
      (valid'.heap _ (packLogExt_refl _) valid'.history).atomic.latest _ _ hit
    rw [← f.both _ _ _ _ _ rd rd'] at rd'
    refine ⟨xs,ds,rd',labels,?_,?_⟩
    · cases ty : obj.ty <;> rw [ty] at tag <;> try exact tag
      obtain ⟨_,enc,eq,_⟩ := tag
      exact ⟨_,slotStable f.stable enc,eq,fun h => h.elim⟩
    intro pid ps ty
    obtain ⟨_,_,_,_,get,sat,id,enc,eq,msg,mem,test,mx,dom,h⟩ := ptr _ _ ty
    rw [f.pools]
    exact ⟨_,_,_,_,f.log.lookup get,(f.entrySat sat).mono_log f.log,id,
      slotStable f.stable enc,eq,msg,by rw [f.msgs]; exact mem,test,by rw [f.same]; exact mx,
      dom,f.live _ _ get h⟩
  intro k obj hit j msg get matchObj
  have prev := hit
  rw [f.atoms] at prev
  rw [f.msgs] at get
  obtain ⟨ds,labels,tag,ptr⟩ := old.messages _ _ prev j msg get matchObj
  have ptr' : ∀ pid ps, obj.ty = .ptr pid ps → ∃ n e pd arm, listGet g'.log n = some e ∧
      ConcEntrySat p s'.heap.raw g'.pools g'.log e pd arm ∧ e.pid = pid ∧
      DomPoolsAt g'.pools msg.relView ps e.pools ∧
      s'.heap.raw.slotBytes p.wordWidth (ObjectReps obj) e.slotVals = some msg.bytes ∧
      ds = Provenance.slotData p.wordWidth (ObjectReps obj) e.slotVals ∧
      OwnedEntry p s'.heap g'.pools g'.atoms g'.log msg.relView e ∧ EntryValProv p s' g' m msg.relView e := by
    intro pid ps ty
    obtain ⟨_,_,_,_,en,sat,id,dom,enc,eq,own,h⟩ := ptr _ _ ty
    exact ⟨_,_,_,_,f.log.lookup en,by rw [f.pools]; exact (f.entrySat sat).mono_log f.log,
      id,by rw [f.pools]; exact dom,slotStable f.stable enc,eq,f.owned _ _ own,f.live _ _ en h⟩
  refine ⟨ds,labels,?_,ptr'⟩
  cases ty : obj.ty <;> rw [ty] at tag <;> try exact tag
  obtain ⟨_,_,_,_,_,sat,rfl,dom,enc,eq,own,_⟩ := ptr' _ _ ty
  exact ⟨_,enc,eq,targetLive verified idx valid' hit ty dom sat own⟩

end HeapFrame

theorem ProvInv.extendedHeapFrame (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (heap : s'.heap = s.heap)
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (global : Factor g.globalWorld g'.globalWorld) (log : PackLogExt g.log g'.log) :
    HeapFrame p s s' g g' m (fun _ => True) True := by
  refine ⟨⟨schemaOf verified idx,valid.history,log,pools,valid.separated.pools,trivial,roOwnedFactor valid,rwCovered valid,uniqueDeposits valid,
      fun _ _ => trivial,?_,?_,?_,?_,?_,?_,RetainsPoolTimes.of_same (by rw [heap])⟩,
    fun _ => trivial,?_,atoms,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ h => h.trans global
  · rw [heap]; exact fun _ _ hit => ⟨_,hit,rfl,rfl⟩
  · rw [heap]; exact fun _ b => ⟨b,rfl⟩
  · rw [heap]; exact fun _ _ _ h => h
  · unfold RetainsOwned
    rw [heap,pools,atoms]; exact fun _ _ h => h.mono_log log
  · unfold RetainsCaps Decoding.Resources
    rw [heap,pools,atoms]
    exact fun _ _ _ _ _ _ _ h => h.mono_log log (fun _ x => x.mono_log log)
  · rw [heap]
  · rw [heap]
  · rw [heap]; exact fun _ _ get => ⟨_,get,rfl⟩
  · rw [heap]
  · rw [heap]; exact fun _ _ h _ => h
  · rw [heap]; exact fun _ _ _ _ _ a b => Option.some.inj (a.symm.trans b)
  · rw [heap]; exact old.realHeap
  · unfold RetainsVisible
    rw [heap,pools,atoms]; exact fun _ _ _ _ h => h.mono_log log

theorem ProvInv.sameHeapFrame (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (heap : s'.heap = s.heap)
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (global : g'.globalWorld = g.globalWorld) (log : PackLogExt g.log g'.log) :
    HeapFrame p s s' g g' m (fun _ => True) True := by
  exact old.extendedHeapFrame verified idx valid heap pools atoms
    (by rw [global]; exact Factor.refl _) log

theorem ProvInv.ofSameHeap (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (valid' : ConcGhost.Valid p types s' env g')
    (heap : s'.heap = s.heap) (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms)
    (global : g'.globalWorld = g.globalWorld) (log : PackLogExt g.log g'.log)
    (changes : ThreadChanges p s s' g g' m) : ProvInv p types env s' g' m z :=
  (old.sameHeapFrame verified idx valid heap pools atoms global log).rebuild
    verified idx valid valid' old changes

private theorem allocated {h h' : ViewHeap} {addr n al stack}
    (alloc : h.allocBlock ww addr n al stack = some (l,h')) :
    h' = {h with raw := h'.raw} ∧ h'.raw.codeAddrs = h.raw.codeAddrs ∧
    h'.raw.staticLocs = h.raw.staticLocs ∧
    ∀ k, k ≠ l → h'.raw.getBlock k = h.raw.getBlock k := by
  unfold ViewHeap.allocBlock RawHeap.allocBlock at alloc
  split at alloc <;> try contradiction
  cases alloc
  refine ⟨rfl,rfl,rfl,?_⟩
  intro k ne
  change (if h.raw.nextLoc = k then some _ else h.raw.getBlock k) = h.raw.getBlock k
  exact ite_eq_right (Ne.symm ne)

theorem ProvInv.allocFrame {addr n al stack} (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g)
    (alloc : s.heap.allocBlock p.wordWidth addr n al stack = some (l,s'.heap))
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms) (log : g'.log = g.log)
    (global : Factor g.globalWorld g'.globalWorld)
    (retains_owned : RetainsOwned p s s' g g')
    (retains_caps : RetainsCaps p s s' g g' (fun _ => True))
    (retains_visible : RetainsVisible p s s' g g') :
    HeapFrame p s s' g g' m (fun _ => True) True := by
  obtain ⟨same,code,statics,other⟩ := allocated alloc
  have raw : s.heap.raw.allocBlock p.wordWidth addr n al stack = some (l,s'.heap.raw) :=
    ViewHeap.projectRawHeap_allocBlock alloc
  obtain ⟨st,real⟩ := Provenance.alloc old.realHeap raw
  have read {k j n xs} (rd : s.heap.raw.readBytes k j n = some xs) :
      s'.heap.raw.readBytes k j n = some xs := by
    unfold RawHeap.readBytes at rd ⊢
    cases hit : s.heap.raw.getBlock k <;> rw [hit] at rd <;> try contradiction
    rw [RawHeap.alloc_preserves raw hit]; exact rd
  refine ⟨⟨schemaOf verified idx,valid.history,by rw [log]; exact packLogExt_refl _,
    pools,valid.separated.pools,trivial,roOwnedFactor valid,rwCovered valid,uniqueDeposits valid,
      fun _ _ => trivial,fun _ fac => fac.trans global,st,?_,
    fun _ _ _ rd => read rd,retains_owned,retains_caps,RetainsPoolTimes.of_same same⟩,
    fun _ => trivial,same,atoms,code,fun _ _ hit => ⟨_,RawHeap.alloc_preserves raw hit,rfl⟩,
    statics,?_,fun _ _ _ _ _ a b => Option.some.inj ((read a).symm.trans b),real,retains_visible⟩
  · intro w k j _ byte
    refine ⟨?_,rfl⟩
    rcases byte with ⟨_,get,stat⟩ | rd
    · exact .inl ⟨_,RawHeap.alloc_preserves raw get,stat⟩
    exact .inr rd
  intro k b hit stat
  by_cases eq : k = l
  · subst k
    cases hit.symm.trans (RawHeap.alloc_fresh raw).2.2.2
    cases stat
  exact (other k eq).symm.trans hit

theorem ProvInv.ofAlloc {addr n al stack} (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (valid' : ConcGhost.Valid p types s' env g')
    (alloc : s.heap.allocBlock p.wordWidth addr n al stack = some (l,s'.heap))
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms) (log : g'.log = g.log)
    (global : Factor g.globalWorld g'.globalWorld)
    (retains_owned : RetainsOwned p s s' g g')
    (retains_caps : RetainsCaps p s s' g g' (fun _ => True))
    (retains_visible : RetainsVisible p s s' g g')
    (changes : ThreadChanges p s s' g g' m) : ProvInv p types env s' g' m z :=
  (old.allocFrame verified idx valid alloc pools atoms log global retains_owned retains_caps
    retains_visible).rebuild verified idx valid valid' old changes

private theorem freed {h h' : ViewHeap} {b}
    (free : h.freeBlock l = some h') (get : h.raw.getBlock l = some b) :
    h' = {h with raw := h'.raw} ∧ h'.raw.codeAddrs = h.raw.codeAddrs ∧
    h'.raw.staticLocs = h.raw.staticLocs ∧ h'.raw.getBlock l = some {b with alive := false} ∧
    ∀ k, k ≠ l → h'.raw.getBlock k = h.raw.getBlock k := by
  unfold ViewHeap.freeBlock RawHeap.freeBlock at free
  rw [get] at free
  dsimp only at free
  split at free <;> try contradiction
  cases free
  let a := {b with alive := false}
  exact ⟨rfl,rfl,rfl,(Placement.Provenance.edit (b := a) get rfl rfl rfl).2⟩

theorem ProvInv.freeFrame {blk} (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (valid' : ConcGhost.Valid p types s' env g')
    (free : s.heap.freeBlock l = some s'.heap) (get : s.heap.raw.getBlock l = some blk)
    (dyn : blk.isStatic = false)
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms) (log : g'.log = g.log)
    (retains_owned : RetainsOwned p s s' g g')
    (retains_caps : RetainsCaps p s s' g g' (fun w => Factor w g'.globalWorld))
    (retains_visible : RetainsVisible p s s' g g') :
    HeapFrame p s s' g g' m (fun w => Factor w g'.globalWorld) False := by
  obtain ⟨same,code,statics,dead,other⟩ := freed free get
  have raw : s.heap.raw.freeBlock l = some s'.heap.raw := ViewHeap.projectRawHeap_freeBlock free
  obtain ⟨st,real⟩ := Provenance.free old.realHeap raw
  have poolSafe : Factor (poolsW g) g'.globalWorld := by
    unfold poolsW
    rw [← pools,valid'.separated.pools]
    exact ⟨_,(PCM.op_comm ..).trans valid'.separated.total⟩
  have outside {w k j} (safe : Factor w g'.globalWorld) (byte : ByteIn s.heap.raw w k j) :
      k ≠ l := by
    intro eq
    subst k
    rcases byte.monoW safe with ⟨_,hit,stat⟩ | rd
    · cases get.symm.trans hit; cases stat.symm.trans dyn
    have heap := valid'.heap _ (packLogExt_refl _) valid'.history
    obtain ⟨_,hit,live,_⟩ := heap.heap.slots l j (by intro eq; rw [eq] at rd; cases rd)
    cases hit.symm.trans dead
    cases live
  refine ⟨⟨schemaOf verified idx,valid.history,by rw [log]; exact packLogExt_refl _,
    pools,valid.separated.pools,poolSafe,roOwnedFactor valid,rwCovered valid,uniqueDeposits valid,
    Factor.trans,fun safe _ => safe,st,?_,?_,retains_owned,retains_caps,RetainsPoolTimes.of_same same⟩,
    fun fac => fac,same,atoms,code,?_,statics,?_,?_,real,retains_visible⟩
  · intro w k j safe byte
    have eq := other k (outside safe byte)
    refine ⟨?_,rfl⟩
    rcases byte with ⟨_,hit,stat⟩ | rd
    · exact .inl ⟨_,eq.trans hit,stat⟩
    exact .inr rd
  · intro w k j n xs safe pos bytes rd
    have ne := outside safe (bytes j (Nat.le_refl _) (Nat.lt_add_of_pos_right (pos.resolve_left id)))
    rw [RawHeap.readBytes,other k ne]
    exact rd
  · intro k b hit
    by_cases eq : k = l
    · subst k; cases get.symm.trans hit; exact ⟨_,dead,rfl⟩
    exact ⟨_,(other k eq).trans hit,rfl⟩
  · intro k b hit stat
    by_cases eq : k = l
    · subst k; cases hit.symm.trans dead; cases stat.symm.trans dyn
    exact (other k eq).symm.trans hit
  intro k j n xs ys rd rd'
  by_cases eq : k = l
  · subst k
    rw [RawHeap.readBytes,dead] at rd'
    dsimp only at rd'
    split at rd'
    · rename_i h; cases h.1
    cases rd'
  rw [RawHeap.readBytes,other k eq] at rd'
  exact Option.some.inj (rd.symm.trans rd')

theorem ProvInv.ofFree {blk} (old : ProvInv p types env s g m z)
    (verified : verifyProg p = .ok ()) (idx : index p = some env)
    (valid : ConcGhost.Valid p types s env g) (valid' : ConcGhost.Valid p types s' env g')
    (free : s.heap.freeBlock l = some s'.heap) (get : s.heap.raw.getBlock l = some blk)
    (_alive : blk.alive = true) (dyn : blk.isStatic = false)
    (_owns : Factor (WorldPerm.slotRange l 0 blk.size .uninit) g.globalWorld)
    (pools : g'.pools = g.pools) (atoms : g'.atoms = g.atoms) (log : g'.log = g.log)
    (retains_owned : RetainsOwned p s s' g g')
    (retains_caps : RetainsCaps p s s' g g' (fun w => Factor w g'.globalWorld))
    (retains_visible : RetainsVisible p s s' g g')
    (changes : ThreadChanges p s s' g g' m) : ProvInv p types env s' g' m z :=
  (old.freeFrame verified idx valid valid' free get dyn pools atoms log retains_owned retains_caps
    retains_visible).rebuild verified idx valid valid' old changes

end Transport

section UnarySimulation

/-- The value being stored is taken from the incoming register file, including
the desired (not expected) operands of a successful compare-and-swap. -/
def StepEncoding (p : Prog) (types : ProgTypes) (r : ThreadState) (enc : Encoding) : Prop :=
  let _ := p  -- The schema determines the tag width, but all tag encodings are plain.
  match r.expr with
  | .step (.mem (.store ptr _ _ _ _ rs)) _ | .step (.mem (.put ptr _ _ _ _ _ rs _)) _ =>
    ∃ ft ty vs, types.get r.funcId = some ft ∧
      (∃ own lo hi, ft.valTy ptr = some (.ptr ty own lo hi)) ∧
      rs.mapM r.regs.find? = some vs ∧ enc = Encoding.memory ty vs
  | .step (.mem (.putTag ..)) _ | .step (.effect (.atomicRmw ..)) _ => enc = .plain
  | .step (.effect (.atomicStore ty _ _ ptr _ rs ..)) _
  | .step (.effect (.atomicCas ty _ _ _ _ ptr _ _ rs ..)) _ =>
    ∃ ft vs, types.get r.funcId = some ft ∧ rs.mapM r.regs.find? = some vs ∧
      enc = Encoding.atomic ft ptr ty vs
  | _ => False

inductive UnaryEdit (p : Prog) (types : ProgTypes) (s u : ConcState)
    (m : ByteMap) (ev : ConcEvent) : TagEdit → Prop where
  | keep : u.heap.raw = s.heap.raw → u.heap.msgs = s.heap.msgs →
      UnaryEdit p types s u m ev .keep
  | alloc {l addr n al stack} : ev.action = .alloc l addr n stack →
      s.heap.raw.allocBlock p.wordWidth addr n al stack = some (l, u.heap.raw) →
      u.heap.msgs = s.heap.msgs → UnaryEdit p types s u m ev .keep
  | free {l stack} : ev.action = .free l stack →
      s.heap.raw.freeBlock l = some u.heap.raw →
      u.heap.msgs = s.heap.msgs → UnaryEdit p types s u m ev .keep
  | write {r : ThreadState} {msg : MemMsg} {enc : Encoding} :
      s.threads.find? ev.tid = some r →
      StepEncoding p types r enc →
      Published msg.loc msg.off msg.bytes.length msg.isAtomic ev.action →
      Encoded p.wordWidth s.heap.raw s.heap.raw enc msg.bytes msg.bytes →
      s.heap.raw.writeBytes msg.loc msg.off msg.bytes = some u.heap.raw →
      u.heap.msgs = msg :: s.heap.msgs →
      UnaryEdit p types s u m ev (.write msg.loc msg.off (enc.labels p.wordWidth msg.bytes))
  | promote {msg : MemMsg} {ds : List ByteVal} :
      ev.action = .promoteAtomic msg.loc msg.off msg.bytes.length msg.phaseId msg.ts →
      u.heap.raw = s.heap.raw → u.heap.msgs = msg :: s.heap.msgs →
      s.heap.raw.readBytes msg.loc msg.off msg.bytes.length = some msg.bytes →
      (Book m []).range msg.loc msg.off ds →
      ds.length = msg.bytes.length →
      UnaryEdit p types s u m ev (.publish msg.loc msg.off ds)

def StepProvUnary (p : Prog) (types : ProgTypes) (env : Env)
    (mmio : MmioOracle) (ext : ExternOracle) (limit : Nat) : Prop :=
  ∀ s g m z c u ev,
    s.status = .running →
    ConcGhost.Valid p types s env g →
    ProvInv p types env s g m z →
    stepConc p types mmio ext limit s c = .ok u ev →
    u.status = .running →
    ∃ g' ed, ConcGhost.Valid p types u env g' ∧
      ProvInv p types env u g' (ed.bytes m) (ed.messages z) ∧
      UnaryEdit p types s u m ev ed

variable {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
  {c d : SchedChoice} {u v : ConcState} {ev ev' : ConcEvent} {ed : TagEdit}
  {cs ds : List SchedChoice} {r : ThreadState} {ft : FuncTypes}

namespace UnaryEdit

/- Project just the raw heap and the history from a successful machine step.
A new message either copies the raw range or records the instruction's bytes.
In particular, observation before publication may change the SC frontiers. -/
def Written (p : Prog) (ft : FuncTypes) (r : ThreadState) (h : ViewHeap)
    (pc : Expr) (bs : List UInt8) : Prop :=
  match pc with
  | .step (.mem (.store ptr _ _ _ _ rs)) _ | .step (.mem (.put ptr _ _ _ _ _ rs _)) _ =>
    ∃ ty own lo hi vs, ft.valTy ptr = some (.ptr ty own lo hi) ∧
      rs.mapM r.regs.find? = some vs ∧ Conc.encode p.wordWidth h.raw ty vs = some bs
  | .step (.mem (.putTag k i ..)) _ =>
    ∃ cl, p.schema.lookup? k = some cl ∧ bs = encodeBytesNat (discRange p.wordWidth cl.disc i).2 i
  | .step (.effect (.atomicStore ty _ _ ptr _ rs ..)) _
  | .step (.effect (.atomicCas ty _ _ _ _ ptr _ _ rs ..)) _ =>
    ∃ vs, rs.mapM r.regs.find? = some vs ∧ Conc.atomBytes p.wordWidth ft h.raw ptr ty vs = some bs
  | .step (.effect (.atomicRmw op w ord _ ptr _ arg ..)) _ =>
    ∃ msg old x, Conc.pick h r ptr w.byteWidth 0 ord = some msg ∧
      decodeWidth w msg.bytes = some old ∧ r.word arg = some x ∧
      bs = encodeWidth w (evalAtomicRmwOp w op old x)
  | _ => False

private def Copies : ConcAction → Prop
  | .promoteAtomic .. => True
  | _ => False

private def PromotionAt : Expr → Prop
  | .step (.ghost (.promoteAtomic ..)) _ => True
  | _ => False

private def Preserves (ww : WordWidth) (h k : ViewHeap) : Prop :=
  k.msgs = h.msgs ∧ ∀ {m}, RealizesHeap ww h.raw m →
    Provenance.Stable h.raw k.raw ∧ RealizesHeap ww k.raw m

private def Push (h k : ViewHeap) (msg : MemMsg) (pc : Expr) (a : ConcAction)
    (data : List UInt8 → Prop) : Prop :=
  (¬ Copies a ∧ data msg.bytes ∧
    h.raw.writeBytes msg.loc msg.off msg.bytes = some k.raw) ∨
  (PromotionAt pc ∧ k.raw = h.raw ∧
    h.raw.readBytes msg.loc msg.off msg.bytes.length = some msg.bytes)

private def Change (p : Prog) (ft : FuncTypes) (r : ThreadState) (h : ViewHeap)
    (pc : Expr) (x : Conc.Change) : Prop :=
  Preserves p.wordWidth h x.1.heap ∨ ∃ msg, x.1.heap.msgs = msg :: h.msgs ∧
    Push h x.1.heap msg pc x.2.2 (Written p ft r h pc)

private theorem unchanged {h k : ViewHeap} (raw : k.raw = h.raw) (msgs : k.msgs = h.msgs) :
    Preserves ww h k := by
  refine ⟨msgs,?_⟩
  rw [raw]
  exact fun heap => ⟨fun _ a hit => ⟨a,hit,rfl,rfl⟩,heap⟩

private theorem mapSome {α β : Type} {x : Option α} {f : α → β} {v}
    (run : x.map f = some v) : ∃ a, x = some a ∧ f a = v := by
  cases x with
  | none => cases run
  | some a => exact ⟨a,rfl,Option.some.inj run⟩

private theorem reserveBlock (s : ConcState) (r : ThreadState) (a n al len i dst stack) :
    Placement.Post (fun x => Preserves ww s.heap x.1.heap)
      (Conc.allocate ww s r a n al len i dst stack) := by
  refine Placement.postBind ?_
  rintro ⟨l,h⟩ run
  have raw := ViewHeap.projectRawHeap_allocBlock run
  have msgs : h.msgs = s.heap.msgs := by
    unfold ViewHeap.allocBlock at run
    obtain ⟨_,_,eq⟩ := mapSome run
    cases eq
    rfl
  exact Placement.postSome ⟨msgs,fun heap => Provenance.alloc heap raw⟩

private theorem releaseBlock (s : ConcState) (r : ThreadState) (i stack) :
    Placement.Post (fun x => Preserves ww s.heap x.1.heap) (Conc.free s r i stack) := by
  refine Placement.postBind ?_
  rintro ⟨l,_|_⟩ _ <;> try exact Placement.postNone
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro h run
  have raw := ViewHeap.projectRawHeap_freeBlock run
  have msgs : h.msgs = s.heap.msgs := by
    unfold ViewHeap.freeBlock at run
    obtain ⟨_,_,eq⟩ := mapSome run
    cases eq
    rfl
  have ok : Preserves ww s.heap h := ⟨msgs,fun heap => Provenance.free heap raw⟩
  split
  · exact Placement.postSome ok
  split
  · refine Placement.postBind ?_; intro _ _
    exact Placement.postSome ok
  exact Placement.postNone

private theorem store {pc : Expr} {bs : List UInt8}
    (data : Written p ft r s.heap pc bs) (actor : ThreadState) (ptr delta) :
    Placement.Post (Change p ft r s.heap pc) (Conc.store s actor ptr delta bs) := by
  refine Placement.postBind ?_; rintro ⟨l,o⟩ _
  refine Placement.postBind ?_; rintro ⟨h,msg⟩ run
  unfold ViewHeap.writeOrdinary? at run
  split at run <;> try contradiction
  unfold ViewHeap.writeOrdinary at run
  obtain ⟨_,wr,eq⟩ := mapSome run
  cases eq
  exact Placement.postSome (.inr ⟨_,rfl,.inl ⟨fun h => h,data,wr⟩⟩)

private theorem load (s : ConcState) (r : ThreadState) (ft i ds) :
    Placement.Post (fun x => Preserves ww s.heap x.1.heap) (Conc.load ww ft s r i ds) := by
  refine Placement.postBind ?_; intro ty _
  cases ty <;> try exact Placement.postNone
  refine Placement.postBind ?_; rintro ⟨_,_⟩ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  exact Placement.postSome (unchanged rfl rfl)

private theorem memory (p : Prog) (ft : FuncTypes) (s : ConcState) (r : ThreadState)
    (limit c op next) :
    Placement.Post (Change p ft r s.heap (.step (.mem op) next))
      (Conc.memory p ft limit c s {r with expr := next} op) := by
  cases op with
  | load | take => exact fun _ run => .inl (load _ _ _ _ _ _ run)
  | popStack | freeCell => exact fun _ run => .inl (releaseBlock _ _ _ _ _ run)
  | pushStack =>
    unfold Conc.memory
    dsimp only
    split
    · exact Placement.postSome (.inl (unchanged rfl rfl))
    exact fun _ run => .inl (reserveBlock _ _ _ _ _ _ _ _ _ _ run)
  | store | put =>
    refine Placement.postBind ?_; intro ty get
    cases ty <;> try exact Placement.postNone
    refine Placement.postBind ?_; intro vs regs
    refine Placement.postBind ?_; intro bs code
    refine store ?_ _ _ _
    exact ⟨_,_,_,_,_,get,regs,code⟩
  | putTag =>
    refine Placement.postBind ?_; intro cl hit
    dsimp only
    split
    · exact Placement.postSome (.inl (unchanged rfl rfl))
    refine store ?_ _ _ _
    exact ⟨_,hit,rfl⟩
  | ptrField | staticPtr =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | mkPack | ptrSplit =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | splitCut | splitIdxPos | lenJoin =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | oneLen | zeroLen => exact Placement.postSome (.inl (unchanged rfl rfl))
  | _ =>
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))

private theorem ghost (p : Prog) (ft : FuncTypes) (s : ConcState) (r : ThreadState) (op next) :
    Placement.Post (Change p ft r s.heap (.step (.ghost op) next))
      (Conc.ghost p.wordWidth ft s {r with expr := next} op) := by
  cases op with
  | promoteAtomic =>
    refine Placement.postBind ?_; intro cap _
    cases cap <;> try exact Placement.postNone
    refine Placement.postBind ?_; rintro ⟨_,_⟩ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    split <;> try exact Placement.postNone
    refine Placement.postBind ?_; rintro ⟨h,msg,pid⟩ run
    unfold ViewHeap.promoteAtomic at run
    split at run <;> try contradiction
    split at run <;> try contradiction
    rename_i len
    split at run <;> try contradiction
    rename_i ok
    cases run
    refine Placement.postSome (.inr ⟨_,rfl,.inr ⟨trivial,rfl,?_⟩⟩)
    exact len.symm ▸ ok.2.2.1
  | demoteAtomic =>
    refine Placement.postBind ?_; intro cap _
    cases cap <;> try exact Placement.postNone
    refine Placement.postBind ?_; rintro ⟨_,_⟩ _
    refine Placement.postBind ?_; intro h run
    unfold ViewHeap.demoteAtomic at run
    obtain ⟨_,_,eq⟩ := mapSome run
    cases eq
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | deposit =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | castPosVal | castMem | uncastMem =>
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | _ => exact Placement.postSome (.inl (unchanged rfl rfl))

private theorem observe {ptr ord msg dst vs} {actor actor' : ThreadState}
    (run : Conc.observe s actor ptr ord msg dst vs = some (u,actor')) :
    u.heap.raw = s.heap.raw ∧ u.heap.msgs = s.heap.msgs := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases ord <;> cases run <;> exact ⟨rfl,rfl⟩

private theorem publish {pc : Expr} {bs : List UInt8} {h : ViewHeap}
    {actor actor' : ThreadState} {ptr ord msg} {a : ConcAction}
    (raw : s.heap.raw = h.raw) (msgs : s.heap.msgs = h.msgs)
    (data : Written p ft r h pc bs)
    (run : Conc.publish s actor ptr ord bs = some (u,actor',msg))
    (store : ¬ Copies a) (out : ThreadState) : Change p ft r h pc (u,out,a) := by
  obtain ⟨⟨l,o⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨⟨_,_⟩,wr,run⟩ := option_bind_some run
  cases run
  unfold ViewHeap.writeAtomic at wr
  split at wr <;> try contradiction
  obtain ⟨_,write,eq⟩ := mapSome wr
  cases eq
  rw [raw] at write
  exact .inr ⟨_,congrArg (List.cons _) msgs,.inl ⟨store,data,write⟩⟩

private theorem effect (p : Prog) (ft : FuncTypes) (s : ConcState) (r : ThreadState)
    (mmio c op next) :
    Placement.Post (Change p ft r s.heap (.step (.effect op) next))
      (Conc.effect p.wordWidth ft mmio c s {r with expr := next} op) := by
  cases op with
  | atomicStore =>
    refine Placement.postBind ?_; intro vs regs
    refine Placement.postBind ?_; intro bs code
    refine Placement.postBind ?_; rintro ⟨_,_,_⟩ pub
    refine Placement.postSome (publish rfl rfl ?_ pub ?_ _)
    · exact ⟨_,regs,code⟩
    exact fun h => h
  | atomicRmw =>
    refine Placement.postBind ?_; intro msg pick
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro old read
    refine Placement.postBind ?_; intro x arg
    refine Placement.postBind ?_; rintro ⟨_,_⟩ obs
    obtain ⟨raw,msgs⟩ := observe obs
    refine Placement.postBind ?_; rintro ⟨_,_,_⟩ pub
    refine Placement.postSome (publish raw msgs ?_ pub ?_ _)
    · exact ⟨_,_,_,pick,read,arg,rfl⟩
    exact fun h => h
  | atomicCas =>
    refine Placement.postBind ?_; rintro ⟨_,_⟩ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; rintro ⟨_,_⟩ obs
    obtain ⟨raw,msgs⟩ := observe obs
    dsimp only
    split
    · exact Placement.postSome (.inl (unchanged raw msgs))
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro vs regs
    refine Placement.postBind ?_; intro bs code
    refine Placement.postBind ?_; rintro ⟨_,_,_⟩ pub
    refine Placement.postSome (publish raw msgs ?_ pub ?_ _)
    rw [raw] at code
    · exact ⟨_,regs,code⟩
    exact fun h => h
  | atomicLoad =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; rintro ⟨_,_⟩ obs
    obtain ⟨raw,msgs⟩ := observe obs
    exact Placement.postSome (.inl (unchanged raw msgs))
  | fence kind =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    cases kind with
    | mem k => cases k <;> exact Placement.postSome (.inl (unchanged rfl rfl))
    | _ => exact Placement.postSome (.inl (unchanged rfl rfl))
  | cpuRelax => exact Placement.postSome (.inl (unchanged rfl rfl))
  | mmioStore | atomicWaitEq =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  | _ =>
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))

private theorem matchArm (p : Prog) (ft : FuncTypes) (s : ConcState) (r : ThreadState)
    (k i specs) :
    Placement.Post (fun x => Preserves p.wordWidth s.heap x.2.1.heap) (Conc.matchArm p ft s r k i specs) := by
  refine Placement.postBind ?_; intro ty hit
  clear hit
  cases ty <;> try exact Placement.postNone
  rename_i ty owner _ _
  cases ty <;> try exact Placement.postNone
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; rintro ⟨_,_⟩ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  refine Placement.postBind ?_; intro _ _
  cases owner <;> cases specs <;> try exact Placement.postNone
  all_goals
    refine Placement.postBind ?_; intro _ _
    first
    | exact Placement.postSome (unchanged rfl rfl)
    | refine Placement.postBind ?_; intro _ _
      exact Placement.postSome (unchanged rfl rfl)

private theorem narrow (p : Prog) (ft : FuncTypes) (c : SchedChoice) (s : ConcState)
    (r : ThreadState) (cond) :
    Placement.Post (fun x => Preserves p.wordWidth s.heap x.2.1.heap) (Conc.narrow p ft c s r cond) := by
  cases cond with
  | brMatch => exact matchArm _ _ _ _ _ _ _
  | brAllocCell =>
    refine Placement.postBind ?_; intro _ _
    split
    · exact Placement.postSome (unchanged rfl rfl)
    refine Placement.postBind ?_; intro _ _
    split
    · rename_i run
      exact Placement.postSome (reserveBlock _ _ _ _ _ _ _ _ _ _ run)
    exact Placement.postSome (unchanged rfl rfl)
  | brSpawn =>
    unfold Conc.narrow
    dsimp only
    split
    · exact Placement.postSome (unchanged rfl rfl)
    refine Placement.postBind ?_; intro ch run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact Placement.postSome (unchanged rfl rfl)
  | brHasFeat => exact Placement.postSome (unchanged rfl rfl)
  | brSwitch =>
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (unchanged rfl rfl)
  | brOpenPack =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (unchanged rfl rfl)
  | brNz =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro ty hit
    clear hit
    cases ty <;> try exact Placement.postNone
    case' bits b => cases b <;> try exact Placement.postNone
    all_goals
      first
      | dsimp only; split <;> exact Placement.postSome (unchanged rfl rfl)
      | refine Placement.postBind ?_; intro _ _
        dsimp only
        split <;> exact Placement.postSome (unchanged rfl rfl)
  | brPoolCastPod =>
    iterate 3 (refine Placement.postBind ?_; intro _ _)
    split
    case isFalse => refine Placement.postBind ?_; intro _ _; refine Placement.postBind ?_; intro _ _
                    dsimp only; split <;> exact Placement.postSome (unchanged rfl rfl)
    refine Placement.postBind ?_; intro _ _
    dsimp only
    split <;> exact Placement.postSome (unchanged rfl rfl)
  | brLt | brLe | brLtIdx | brAdj =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    dsimp only
    split <;> exact Placement.postSome (unchanged rfl rfl)
  | brAligned | brUnconsLen | brTakeBytes | brDivLen =>
    refine Placement.postBind ?_; intro _ _
    dsimp only
    split <;> exact Placement.postSome (unchanged rfl rfl)

private theorem transition (no : p.hasExtern = false) (ft : FuncTypes) (mmio ext limit s r c) :
    Placement.Post (Change p ft r s.heap r.expr) (Conc.transition p ft mmio ext limit s r c) := by
  unfold Conc.transition
  cases r.expr
  case step instr next =>
    cases instr with
    | pure =>
      refine Placement.postBind ?_; intro _ _
      exact Placement.postSome (.inl (unchanged rfl rfl))
    | ghost => exact ghost _ _ _ _ _ _
    | mem => exact memory _ _ _ _ _ _ _ _
    | effect => exact effect _ _ _ _ _ _ _ _
  case call k _ _ _ _ _ _ _ =>
    unfold Conc.call
    dsimp only
    split
    · exact Placement.postSome (.inl (unchanged rfl rfl))
    cases k <;> rw [no]
    case extern => exact Placement.postNone
    all_goals
      refine Placement.postBind ?_; intro _ _
      exact Placement.postSome (.inl (unchanged rfl rfl))
  case threadJoin =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  case branch =>
    refine Placement.postBind ?_; rintro ⟨_,_,_,_⟩ arm
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (narrow _ _ _ _ _ _ _ arm))
  case ret =>
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    split
    · exact Placement.postSome (.inl (unchanged rfl rfl))
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  case jp => exact Placement.postSome (.inl (unchanged rfl rfl))
  case trap => exact Placement.postSome (.inl (unchanged rfl rfl))
  case exit =>
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  case loop =>
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))
  all_goals
    refine Placement.postBind ?_; intro _ _
    refine Placement.postBind ?_; intro _ _
    exact Placement.postSome (.inl (unchanged rfl rfl))

theorem project (no : p.hasExtern = false) (run : s.status = .running)
    (step : stepConc p types mmio ext limit s c = .ok u ev) :
    ∃ r ft, ev.tid = c.tid ∧ s.threads.find? c.tid = some r ∧ r.completed = none ∧
      r.joined = false ∧ r.tid = c.tid ∧ types.get r.funcId = some ft ∧
      (Preserves p.wordWidth s.heap u.heap ∨ ∃ msg, u.heap.msgs = msg :: s.heap.msgs ∧
        Push s.heap u.heap msg r.expr ev.action (Written p ft r s.heap r.expr)) := by
  unfold stepConc at step
  rw [run] at step
  cases hit : s.threads.find? c.tid <;> rw [hit] at step <;> try contradiction
  rename_i r
  dsimp only at step
  split at step <;> try contradiction
  rename_i active
  obtain ⟨pair,id⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr active)
  obtain ⟨ready,joined⟩ := Bool.or_eq_false_iff.mp pair
  have ready' : r.completed = none := by
    cases h : r.completed <;> rw [h] at ready <;> first | rfl | cases ready
  have id' : r.tid = c.tid := by
    apply Nat.beq_eq.mp
    change (!(r.tid == c.tid)) = false at id
    cases b : r.tid == c.tid <;> first | exact b | rw [b] at id; cases id
  split at step <;> try contradiction
  rename_i ft get
  split at step <;> try contradiction
  rename_i tr
  cases step
  exact ⟨r,_,rfl,rfl,ready',joined,id',get,transition no _ _ _ _ _ _ _ _ tr⟩

private theorem ofRel {α β} {R : α → β → Prop} {a b x y}
    (left : a = some x) (right : b = some y) (rel : Option.Rel R a b) : R x y := by
  rw [left,right] at rel
  cases rel with | some h => exact h

private theorem encoded {enc : Encoding} {xs ys}
    (sh : Geometry p.wordWidth s.heap.raw t.heap.raw) (get : types.get r.funcId = some ft)
    (layout : ReadLayout p s t ft r c r.expr) (spec : StepEncoding p types r enc)
    (left : Written p ft r s.heap r.expr xs) (right : Written p ft r t.heap r.expr ys) :
    Encoded p.wordWidth s.heap.raw t.heap.raw enc xs ys := by
  unfold StepEncoding at spec
  split at spec <;> try contradiction
  all_goals
    rename_i pc
    rw [pc] at left right layout
  case h_1 | h_2 =>
    obtain ⟨_,_,_,get',⟨_,_,_,ptr⟩,regs,rfl⟩ := spec
    cases get.symm.trans get'
    obtain ⟨_,_,_,_,_,a,b,x⟩ := left
    obtain ⟨_,_,_,_,_,d,e,y⟩ := right
    cases ptr.symm.trans a
    cases ptr.symm.trans d
    cases regs.symm.trans b
    cases regs.symm.trans e
    exact ofRel x y (Placement.encode sh _ _)
  · obtain ⟨_,a,rfl⟩ := left
    obtain ⟨_,b,rfl⟩ := right
    cases a.symm.trans b
    rw [spec]
    exact .plain _
  · obtain ⟨_,_,_,a,b,d,rfl⟩ := left
    obtain ⟨_,_,_,e,f,h,rfl⟩ := right
    have eq := layout _ _ a e
    unfold AtomicLayout at eq
    rw [eq] at b
    cases b.symm.trans f
    cases d.symm.trans h
    rw [spec]
    exact .plain _
  all_goals
    obtain ⟨_,_,get',regs,rfl⟩ := spec
    cases get.symm.trans get'
    obtain ⟨_,a,x⟩ := left
    obtain ⟨_,b,y⟩ := right
    cases regs.symm.trans a
    cases regs.symm.trans b
    exact ofRel x y (Placement.atomBytes sh ft _ _ _)

private theorem historyLength {xs ys} (rel : ListMatches Message xs ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases rel
  | cons _ _ ih =>
    cases ys with
    | nil => cases rel
    | cons => exact congrArg Nat.succ (ih rel.2)

private theorem copied {h : RawHeap} {l o ds bs} (heap : RealizesHeap ww h m)
    (labels : (Book m []).range l o ds) (len : ds.length = List.length bs)
    (read : h.readBytes l o bs.length = some bs) : RealizesBytes ww h ds bs := by
  apply Provenance.indexed.mpr
  intro i
  by_cases lt : i < ds.length
  · have get := List.getElem?_eq_getElem lt
    have hit : m.find? (l,o+i) = _ := labels _ _ get
    have rel := heap l (o+i)
    rw [hit,Placement.Provenance.readCell read i (len ▸ lt)] at rel
    rw [get]
    exact rel
  rw [List.getElem?_eq_none (Nat.le_of_not_lt lt),
    List.getElem?_eq_none (by rw [← len]; exact Nat.le_of_not_lt lt)]
  exact .none

private theorem promotion {pc : Expr} {xs}
    (copy : PromotionAt pc) (write : Written p ft r s.heap pc xs) : False := by
  unfold PromotionAt at copy
  split at copy <;> contradiction

/-- History lengths separate changes that preserve all labels from publications.
For a publication, the simulation fixes the head's logical address and width.
The instruction and read layout determine how to realize its bytes. -/
theorem shared_right (no : p.hasExtern = false)
    (sim : PlacementSim p s t) (shared : ByteTagWf.Shared p.wordWidth s t m z)
    (wf_s : ConcStateWf p types s) (wf_t : ConcStateWf p types t)
    (run : s.status = .running) (comp : AllocCompat p.wordWidth s t c d)
    (step_s : stepConc p types mmio ext limit s c = .ok u ev)
    (step_t : stepConc p types mmio ext limit t d = .ok v ev')
    (reads : Reads p types s t c) (sim' : PlacementSim p u v)
    (inv' : ProvInv p types env u g' (ed.bytes m) (ed.messages z))
    (edit : UnaryEdit p types s u m ev ed) :
    ByteTagWf.Shared p.wordWidth u v (ed.bytes m) (ed.messages z) := by
  have run' := sim.status.symm.trans run
  obtain ⟨r,ft,id,hit,ready,joined,tid,get,left⟩ := project no run step_s
  obtain ⟨_,_,_,hit',_,_,_,get',right⟩ := project no run' step_t
  have same : c.tid = d.tid :=
    congrArg (a₁ := {c with allocAddr := d.allocAddr}) SchedChoice.tid comp.same
  rw [← sim.threads,← same] at hit'
  cases hit.symm.trans hit'
  cases get.symm.trans get'
  have history := sim'.heap.msgs
  have before := historyLength sim.heap.msgs
  have after := historyLength history
  have keep (ms : u.heap.msgs = s.heap.msgs) :
      RealizesHeap p.wordWidth v.heap.raw m ∧ RealizesMsgs p.wordWidth v.heap.raw z v.heap.msgs := by
    rcases right with ⟨msgs,stable⟩ | ⟨_,msgs,_⟩
    · obtain ⟨st,real⟩ := stable shared.right
      rw [msgs]
      exact ⟨real,st.msgs shared.second⟩
    rw [ms,msgs,List.length_cons,before] at after
    exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) after)
  have push (msg : MemMsg) (ms : u.heap.msgs = msg :: s.heap.msgs) :
      Push s.heap u.heap msg r.expr ev.action (Written p ft r s.heap r.expr) ∧
      ∃ msg', v.heap.msgs = msg' :: t.heap.msgs ∧ Message msg msg' ∧
        Push t.heap v.heap msg' r.expr ev'.action (Written p ft r t.heap r.expr) := by
    constructor
    · rcases left with ⟨msgs,_⟩ | ⟨_,msgs,change⟩
      · rw [ms] at msgs
        exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg List.length msgs).symm)
      cases (List.cons.inj (ms.symm.trans msgs)).1
      exact change
    rcases right with ⟨msgs,_⟩ | ⟨_,msgs,change⟩
    · rw [ms,msgs,List.length_cons,before] at after
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) after.symm)
    rw [ms,msgs] at history
    exact ⟨_,msgs,history.1,change⟩
  suffices rightSide : RealizesHeap p.wordWidth v.heap.raw (ed.bytes m) ∧
      RealizesMsgs p.wordWidth v.heap.raw (ed.messages z) v.heap.msgs from
    ⟨inv'.realHeap,rightSide.1,inv'.realMsgs,rightSide.2⟩
  cases edit with
  | keep _ ms | alloc _ _ ms | free _ _ ms => exact keep ms
  | @write actor msg enc found spec _ _ _ ms =>
    rw [id] at found
    cases hit.symm.trans found
    obtain ⟨a,msg',msgs,rel,b⟩ := push msg ms
    have notCopy : ¬ PromotionAt r.expr := by
      intro copy
      unfold PromotionAt at copy
      split at copy <;> try contradiction
      rename_i eq
      unfold StepEncoding at spec
      rw [eq] at spec
      exact spec
    obtain ⟨_,x,_⟩ := a.resolve_right (fun h => notCopy h.1)
    obtain ⟨_,y,wr⟩ := b.resolve_right (fun h => notCopy h.1)
    have sh : Geometry p.wordWidth s.heap.raw t.heap.raw :=
      ⟨sim.heap.image.shape,geometry wf_s run,geometry wf_t run'⟩
    have data := (encoded sh get (reads _ _ hit ready joined tid get) spec x y).realize.2
    rw [← rel.loc,← rel.off] at wr
    obtain ⟨stable,now⟩ := Provenance.write shared.right data wr
    rw [msgs]
    exact ⟨now,stable.bytes data,stable.msgs shared.second⟩
  | @promote msg ds act _ ms _ labels len =>
    obtain ⟨a,msg',msgs,rel,b⟩ := push msg ms
    have copy : Copies ev.action := by rw [act]; trivial
    obtain ⟨pc,_,_⟩ := a.resolve_left (fun h => h.1 copy)
    obtain ⟨_,raw,read⟩ := b.resolve_left (fun h => promotion pc h.2.1)
    rw [← rel.loc,← rel.off] at read
    rw [raw,msgs]
    exact ⟨shared.right,copied shared.right labels (len.trans rel.len) read,shared.second⟩

end UnaryEdit

private theorem runUnary (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (idx : index p = some env) (tab : Placement.GoodTable s.threads)
    (sim : PlacementSim p s t) (shared : ByteTagWf.Shared p.wordWidth s t m z)
    (valid : ConcGhost.Valid p types s env g) (inv : ProvInv p types env s g m z)
    (comp : Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds)
    (wf_s : ConcStateWf p types s) (wf_t : ConcStateWf p types t)
    (stepWf : ∀ s c u ev, ConcStateWf p types s → s.status = .running →
      stepConc p types mmio ext limit s c = .ok u ev → u.status = .running → ConcStateWf p types u)
    (stepProv : StepProvUnary p types env mmio ext limit) :
    PlacementSim p (runSteps p types mmio ext limit s cs) (runSteps p types mmio ext limit t ds) := by
  induction cs generalizing s t g m z ds with
  | nil => cases ds <;> first | exact sim | exact False.elim comp
  | cons c cs ih =>
    cases ds with
    | nil => exact False.elim comp
    | cons d ds =>
      by_cases run : s.status = .running
      · rw [Along] at comp
        have reads := inv.implies_reads (c := c) sim shared idx valid wf_t run
        have steps := stepConc_placement_sim mmio ext limit no sim wf_s wf_t comp.1
          (fun r hit => (tab c.tid r hit).1) reads
        have run' := sim.status.symm.trans run
        cases a : stepConc p types mmio ext limit s c <;>
          cases b : stepConc p types mmio ext limit t d <;> rw [a,b] at steps <;> try cases steps
        case stuck.stuck =>
          rw [runSteps,runSteps,run,run',a,b]
          exact {sim with status := rfl}
        rename_i u ev v ev' next
        rw [run_cons,run_cons (s := t),Placement.advanced run a,Placement.advanced run' b]
        by_cases more : u.status = .running
        · obtain ⟨g',ed,valid',inv',edit⟩ := stepProv _ _ _ _ _ _ _ run valid inv a more
          have shared' := edit.shared_right no sim shared wf_s wf_t run comp.1 a b reads next inv'
          have comp' := comp.2
          rw [Placement.advanced run a,Placement.advanced run' b] at comp'
          have wf_u := stepWf _ _ _ _ wf_s run a more
          have wf_v := stepWf _ _ _ _ wf_t run' b (next.status.symm.trans more)
          exact ih (Placement.GoodTable.step tab addr no a) next shared' valid' inv' comp' wf_u wf_v
        rw [Placement.stopped more,Placement.stopped
          (show v.status ≠ .running from fun bad => more (next.status.trans bad))]
        exact next
      rw [Placement.stopped run,Placement.stopped
        (show t.status ≠ .running from fun bad => run (sim.status.trans bad))]
      exact sim

open ConcInit TypeReplay

private theorem initUnary {f code start₁ start₂ i w₀ w w'}
    (ok : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (main : p.lookupFunc? p.main = some f)
    (vals : f.paramVals = []) (caps : f.paramCaps = [] ∨ f.paramCaps = [(0,.effect .sync)])
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (entry : InitEntryOk p f [] s.heap.raw [] i w₀ w)
    (entry' : InitEntryOk p f [] t.heap.raw [] i w₀ w')
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (comp : Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds)
    (stepWf : ∀ s c u ev, ConcStateWf p types s → s.status = .running →
      stepConc p types mmio ext limit s c = .ok u ev → u.status = .running → ConcStateWf p types u)
    (stepProv : StepProvUnary p types env mmio ext limit) :
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome := by
  obtain ⟨_,_,_,_,shared,_,valid,inv⟩ := initPair ok col idx main vals caps left right codeOk entry
  have initial := initConcState_placement_sim left right
  have wf_s := initConcState_wf ok col left codeOk main entry
  have wf_t := initConcState_wf ok col right (initial.heap.image.shape.code ▸ codeOk) main entry'
  have sim := runUnary addr no idx (Placement.GoodTable.init addr left)
    initial shared valid inv comp wf_s wf_t stepWf stepProv
  exact ⟨sim,outcome sim⟩

theorem placement_independent_of_unary {f code start₁ start₂}
    (verified : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp : Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds)
    (stepWf : ∀ s c u ev, ConcStateWf p types s → s.status = .running →
      stepConc p types mmio ext limit s c = .ok u ev → u.status = .running → ConcStateWf p types u)
    (stepProv : StepProvUnary p types env mmio ext limit) :
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome := by
  exact initUnary verified col idx main vals (.inl caps) left right codeOk
    (nullaryEntry left quant vals caps) (nullaryEntry right quant vals caps) addr no comp stepWf stepProv

theorem placement_independent_sync_of_unary {f code start₁ start₂}
    (verified : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : index p = some env) (main : p.lookupFunc? p.main = some f)
    (quant : f.quant = {}) (vals : f.paramVals = []) (caps : f.paramCaps = [(0,.effect .sync)])
    (addr : p.usesAddrObs = false) (no : p.hasExtern = false)
    (left : initConcState p [] code start₁ = some s)
    (right : initConcState p [] code start₂ = some t)
    (codeOk : CodeAddrsOk p s.heap.raw.codeAddrs)
    (comp : Along p types mmio ext limit (AllocCompat p.wordWidth) s t cs ds)
    (stepWf : ∀ s c u ev, ConcStateWf p types s → s.status = .running →
      stepConc p types mmio ext limit s c = .ok u ev → u.status = .running → ConcStateWf p types u)
    (stepProv : StepProvUnary p types env mmio ext limit) :
    let a := runSteps p types mmio ext limit s cs
    let b := runSteps p types mmio ext limit t ds
    PlacementSim p a b ∧ a.outcome = b.outcome := by
  obtain ⟨_,entry⟩ := syncEntry left quant vals caps
  obtain ⟨_,entry'⟩ := syncEntry right quant vals caps
  exact initUnary verified col idx main vals (.inr caps) left right codeOk entry entry' addr no comp stepWf stepProv

end UnarySimulation
end Prov
end LambekSpec
