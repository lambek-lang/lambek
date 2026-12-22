import LambekSpec.ProvInv
import LambekSpec.GhostStep
import LambekSpec.ConcStateWf

/-!
# Effect instructions in the concurrent machine

The main results are `LambekSpec.step_effect_ghost` and
`LambekSpec.step_effect_prov`. The proof separates the
register and view update (`Local`) from the change to shared memory (`HeapStep`).
Both use the original ghost tables. The only new name an effect may bind is
a pack name for an entry already present in the log.

`execute` constructs the result of the concrete instruction.
`commit_valid` installs the scheduled thread and frames the other threads.
For a global barrier, `peers_valid` then accounts for the simultaneous acquisitions.
When given provenance, `execute` also chooses the observed pack from the message
tags and records any typed publication. `preserve` transports the resulting tags
and recovers the object labels from the latest messages.
-/

namespace LambekSpec
namespace SoundnessEffect

variable {ww : WordWidth}
open Verify

variable {p : Prog} {types : ProgTypes} {env : Env} {s : ConcState} {g : ConcGhost}
  {h : ViewHeap} {t : ThreadState} {m : MemMsg} {w : WorldPerm}

/-! Constructive list eliminators used by the representation and framing proofs. -/
private theorem map_mem {α β : Type} {b : β} {f : α → β} {l : List α} :
    b ∈ l.map f ↔ ∃ a ∈ l, f a = b := by
  induction l with
  | nil =>
    constructor
    · intro m; cases m
    rintro ⟨_,m,_⟩; cases m
  | cons a l ih =>
    rw [List.map_cons,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨z,m,eq⟩)
      · exact ⟨a,.head _,rfl⟩
      exact ⟨z,.tail _ m,eq⟩
    rintro ⟨z,m,eq⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl eq.symm
    exact .inr ⟨z,m,eq⟩

private theorem all_true {α : Type} {l : List α} {f : α → Bool} :
    l.all f = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨hd,tl⟩ x mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact hd
      exact tl _ m
    exact fun h => ⟨h _ (.head _),fun _ m => h _ (.tail _ m)⟩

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

theorem at_index {α : Type} {x : α} {l : List α} :
    x ∈ l ↔ ∃ j : Nat, l[j]? = some x := by
  constructor
  · intro mem
    induction mem with
    | head => exact ⟨0,rfl⟩
    | tail _ _ ih => obtain ⟨j,h⟩ := ih; exact ⟨j+1,h⟩
  rintro ⟨_,get⟩
  exact List.mem_of_getElem? get

private theorem in_range {j n : Nat} (lt : j < n) : j ∈ List.range n := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [List.range_succ,List.mem_append]
    by_cases small : j < n
    · exact .inl (ih small)
    exact .inr (List.mem_singleton.mpr (Nat.le_antisymm (Nat.lt_succ_iff.mp lt) (Nat.le_of_not_lt small)))

theorem is_some {α : Type} {o : Option α} : o.isSome = true ↔ ∃ x, o = some x := by
  cases o with
  | none => exact ⟨fun bad => (nomatch bad),fun ⟨_,bad⟩ => (nomatch bad)⟩
  | some a => exact ⟨fun _ => ⟨a,rfl⟩,fun _ => rfl⟩

private theorem filter_nil {α : Type} {l : List α} {f : α → Bool}
    (no : ∀ a ∈ l, f a ≠ true) : l.filter f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,ite_eq_right (no _ (.head _)),ih (fun _ m => no _ (.tail _ m))]

/-! ## Selection of atomic messages

The most recent matching message reaches the maximum timestamp of the
whole range. Message ordering makes it the first eligible match at timestamp zero. -/
private theorem maxRange_mono {v u : View} (le : v.le u) (l off n : Nat) :
    v.maxRange l off n ≤ u.maxRange l off n := by
  induction n generalizing off with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [View.maxRange, View.maxRange]
    exact Nat.max_le.mpr ⟨Nat.le_trans (le _) (Nat.le_max_left _ _),
      Nat.le_trans (ih _) (Nat.le_max_right _ _)⟩

private theorem eligible {l off n k : Nat} (wf : ViewWf h t w)
    (sc : h.scLoc.le h.maxView) (fence : h.scFenceView.le h.maxView)
    (obj : m.matchesObject l off n k = true) (latest : m.ts = h.maxTsRange l off n)
    (r : Nat) (ord : SyncOrder) :
    h.eligibleAtomicMsg (t.effView r) l off n k (decide (ord = .seqCst)) m = true := by
  have cur := maxRange_mono (View.trans (wf.effective r) wf.acquire) l off n
  have glob := maxRange_mono (View.join_le sc fence) l off n
  rw [ViewHeap.eligibleAtomicMsg,obj,latest,ViewHeap.maxTsRange,decide_eq_true cur,decide_eq_true glob,Bool.or_true]
  rfl

theorem match_info {l off n k} (obj : m.matchesObject l off n k = true) :
    m.loc = l ∧ m.off = off ∧ m.bytes.length = n ∧ m.phaseId = k :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp obj).2

private theorem covers_first {l off n k} (obj : m.matchesObject l off n k = true) :
    m.covers l off = true := by
  obtain ⟨rfl,rfl,_,_⟩ := match_info obj
  exact MemMsg.covers_iff.mpr ⟨rfl,Nat.le_refl _,Nat.lt_add_of_pos_right m.nonempty⟩

private theorem first_latest {l off n k : Nat} {test : MemMsg → Bool}
    (subset : ∀ a, test a = true → a.matchesObject l off n k = true)
    {ms} (order : ViewHeap.MsgsOrdered ms) (mem : m ∈ ms) (yes : test m = true)
    (bound : (historyView ms).get (l,off) ≤ m.ts) : ms.find? test = some m := by
  induction order with
  | nil => cases mem
  | @cons a ms _ newer ih =>
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [yes]
    have le := Nat.le_trans (View.left (historyView ms) a.stamp (l,off)) bound
    have no : test a ≠ true := by
      intro ha
      have gt := newer l off (covers_first (subset a ha))
      exact Nat.not_lt_of_ge bound (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_lt (historyView_get_ge_of_mem tail (covers_first (subset m yes))) gt)
        (historyView_get_ge_of_mem (.head _) (covers_first (subset a ha))))
    rw [Bool.eq_false_iff.mpr no]
    exact ih tail le

private theorem via {α β : Type} {x : Option α} {a : α} {f : α → Option β} {y : Option β}
    (h : x = some a) (next : f a = y) : (x >>= f) = y := by
  rw [h]; exact next

private theorem guard_ok {b : Bool} {v} (h : (guard b : Option Unit) = some v) : b = true := by
  cases b <;> first | rfl | cases h

private theorem range_bound (v : View) (l off : Nat) {n : Nat} (pos : 0 < n) :
    v.get (l,off) ≤ v.maxRange l off n := by
  cases n with
  | zero => cases pos
  | succ => rw [View.maxRange]; exact Nat.le_max_left _ _

structure Object (h : ViewHeap) (t : ThreadState) (r n : Nat) (k l off : Nat) : Prop where
  ptr : t.ptr r = some (l,off)
  phase : ∃ ph, h.phases.lookupObject l off n = some ph ∧ ph.phaseId = k

theorem Object.pick_zero {r n k l off} (o : Object h t r n k l off)
    (ok : h.Consistent ww) (wf : ViewWf h t w)
    (sc : h.scLoc.le h.maxView) (fence : h.scFenceView.le h.maxView)
    (mem : m ∈ h.msgs) (obj : m.matchesObject l off n k = true)
    (latest : m.ts = h.maxTsRange l off n) (ord : SyncOrder) :
    Conc.pick h t r n 0 ord = some m := by
  obtain ⟨ph,look,rfl⟩ := o.phase
  have pos : 0 < n := (match_info obj).2.2.1 ▸ m.nonempty
  unfold Conc.pick
  apply via o.ptr
  apply via look
  have yes := eligible wf sc fence obj latest r ord
  refine first_latest (l := l) (off := off) (n := n) (k := ph.phaseId) ?_ ok.ordered mem yes ?_
  · intro a z; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp z).1).1
  · rw [latest]; exact range_bound h.maxView l off pos

theorem Object.picked {r n k l off ts ord} (o : Object h t r n k l off)
    (pick : Conc.pick h t r n ts ord = some m) :
    m ∈ h.msgs ∧ m.matchesObject l off n k = true := by
  obtain ⟨ph,look,rfl⟩ := o.phase
  obtain ⟨_,e,pick⟩ := option_bind_some pick
  rw [o.ptr] at e; cases e
  obtain ⟨_,e,pick⟩ := option_bind_some pick
  rw [look] at e; cases e
  dsimp only at pick
  split at pick
  · have ok := List.find?_some pick
    exact ⟨List.mem_of_find?_eq_some pick,
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1⟩
  obtain ⟨_,find,pick⟩ := option_bind_some pick
  obtain ⟨_,_,pick⟩ := option_bind_some pick
  cases pick
  unfold ViewHeap.findAtomicMsg at find
  have ok := List.find?_some find
  exact ⟨List.mem_of_find?_eq_some find,((Bool.and_eq_true _ _).mp ok).1⟩

variable {log : PackLog} {pools : PoolTable} {atoms : AtomicTable}
  {a : Activation} {x y : Ctx} {r : Nat} {ty : AtomicTy PoolRef}

abbrev Active (p : Prog) (types : ProgTypes) (h : ViewHeap) (log : PackLog)
    (pools : PoolTable) (atoms : AtomicTable) (t : ThreadState) (a : Activation) :=
  ActivationWf p types h log pools atoms t.tid t.frameId t.funcId t.regs
    t.curView t.effView t.hwStack a

private theorem atom_inv {o c sync feat e} (ok : atom env x ty r o c sync feat = some e) :
    ∃ cell lo hi q, x.val r = some (.ptr e (.cell cell) lo hi) ∧
      x.cap c = some (.atomic ty cell lo hi q) ∧ atomicElem env ty = some e := by
  obtain ⟨⟨u,owner,l,b⟩,ad,rest⟩ := option_bind_some ok
  cases owner with
  | pool => cases rest
  | cell cell =>
    obtain ⟨cap,_,rest⟩ := option_bind_some rest
    cases cap <;> try cases rest
    obtain ⟨_,gd,rest⟩ := option_bind_some rest
    cases rest
    obtain ⟨g,_⟩ := (Bool.and_eq_true _ _).mp (guard_ok gd)
    obtain ⟨g,elem⟩ := (Bool.and_eq_true _ _).mp g
    obtain ⟨_,ac⟩ := (Bool.and_eq_true _ _).mp g
    obtain ⟨v,hv,ad⟩ := option_bind_some ad
    cases v <;> try cases ad
    obtain ⟨_,_,ad⟩ := option_bind_some ad
    obtain ⟨_,_,ad⟩ := option_bind_some ad
    cases ad
    exact ⟨_,_,_,_,hv,of_decide_eq_true ac,of_decide_eq_true elem⟩

def Resolved (i : Inst) : AtomicTy PoolRef → AtomicTy Nat → Prop
  | .scalar u, z => z = .scalar u
  | .pair128 id, z => z = .pair128 id
  | .ptr pid ps, z => ∃ qs, ps.mapM i.poolId = some qs ∧ z = .ptr pid qs

structure Access (ww : WordWidth) (h : ViewHeap) (t : ThreadState) (atoms : AtomicTable) (i : Inst)
    (r : Nat) (ty : AtomicTy PoolRef) (k : Nat) (b : AtomicObjectEntry) : Prop where
  entry : atoms.find? k = some b
  width : b.phase.width = (ty.byteWidth ww)
  kind : Resolved i ty b.ty
  obj : Object h t r (ty.byteWidth ww) k b.loc b.phase.off

def Ticket (w : WorldPerm) (b : AtomicObjectEntry) :=
  ∃ d, w.lookup (.slot b.loc b.phase.off) = .atomic d (b.phase.off,b.phase.width)

private def AtomicRange (w : WorldPerm) (l o n : Nat) :=
  ∀ j, o ≤ j → j < o + n → ∃ q, w.lookup (.slot l j) = .atomic q (o,n)

private theorem range_from_cap {cs c lo hi q} {R : View → PackEntry → Prop}
    {frame v i tid} {b : AtomicObjectEntry} {d : ByteRange}
    (resources : CapListVis p h pools atoms log R tid frame v i cs w)
    (mem : CapTy.atomic ty c lo hi q ∈ cs) (br : i.byteRange c lo hi = some d)
    (loc : b.loc = d.loc) (off : b.phase.off = d.lo) (width : b.phase.width = (ty.byteWidth p.wordWidth)) :
    AtomicRange w b.loc b.phase.off b.phase.width := by
  intro j low high
  induction cs generalizing w with
  | nil => cases mem
  | cons hd tl ih =>
    cases resources with
    | cons h t join =>
      have op := SortedFinMap.op_lookup join (.slot b.loc j)
      rcases List.mem_cons.mp mem with rfl | m
      · cases h with
        | flat den =>
          obtain ⟨_,eq,den⟩ := option_bind_some den
          rw [br] at eq; cases eq
          obtain ⟨_,guard,den⟩ := option_bind_some den
          obtain ⟨_,_,den⟩ := option_bind_some den
          cases den
          have size := Nat.beq_eq.mp (guard_ok guard)
          rw [off] at low high
          rw [width,size] at high
          unfold ByteRange.world slotRange at op
          rw [loc,WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨low,high⟩] at op
          rw [loc,off,width]
          exact perm_op_atomic_left op
      obtain ⟨_,slot⟩ := ih t m
      rw [slot,PCM.op_comm] at op
      exact perm_op_atomic_left op

private theorem access_range {o c sync feat e} (act : Active p types h log pools atoms t a)
    (geom : h.raw.wellFormed p.wordWidth = true) (tab : AtomicTableWf p h log pools atoms)
    (ok : atom env a.ctx ty r o c sync feat = some e) :
    ∃ k b, Access p.wordWidth h t atoms a.inst r ty k b ∧ atomicElem env ty = some e ∧
      AtomicRange a.frameWorld b.loc b.phase.off b.phase.width ∧
      Ticket a.frameWorld b ∧ ∃ cell lo hi, a.ctx.val r = some (.ptr e (.cell cell) lo hi) := by
  obtain ⟨cell,lo,hi,q,reg,cap,elem⟩ := atom_inv ok
  obtain ⟨val,get,sat,_⟩ := act.regsSat _ _ reg
  cases val <;> try exact False.elim sat
  obtain ⟨blk,_,_,_,block,own,atLo,_⟩ := sat
  obtain ⟨k,b,range,entry,br,loc,off,width,kind⟩ := act.linked _ _ cap
  have slots := range_from_cap act.resources (map_mem.mpr ⟨(_, _),Ctx.mem_liveCaps.mpr cap,rfl⟩) br loc off width
  have pos : 0 < b.phase.width := by
    rw [width]
    cases ty with
    | scalar w => exact w.byteWidth_pos
    | ptr => exact p.wordWidth.byteWidth_pos
    | _ => exact Nat.zero_lt_succ _
  have tk : Ticket a.frameWorld b := slots _ (Nat.le_refl _) (Nat.lt_add_of_pos_right pos)
  obtain ⟨_,gc,br⟩ := option_bind_some br
  obtain ⟨_,gl,br⟩ := option_bind_some br
  obtain ⟨_,_,br⟩ := option_bind_some br
  obtain ⟨_,_,br⟩ := option_bind_some br
  cases br
  rw [atLo] at gl; cases gl
  obtain ⟨id,_,_,lookup⟩ := tab.objects k b entry
  refine ⟨k,b,⟨entry,width,?_,?_,b.phase,?_,id⟩,elem,slots,tk,_,_,_,reg⟩
  · cases ty <;> exact kind
  · unfold ThreadState.ptr
    apply via get
    rw [loc,off]
    change a.inst.evalNom .cell cell = some blk.loc at own
    rw [own] at gc; cases gc
    rw [(block_geometry geom block).1]; rfl
  · rw [← width]; exact lookup

theorem access {o c sync feat e} (act : Active p types h log pools atoms t a)
    (geom : h.raw.wellFormed p.wordWidth = true) (tab : AtomicTableWf p h log pools atoms)
    (ok : atom env a.ctx ty r o c sync feat = some e) :
    ∃ k b, Access p.wordWidth h t atoms a.inst r ty k b ∧ atomicElem env ty = some e ∧
      Ticket a.frameWorld b ∧ ∃ cell lo hi, a.ctx.val r = some (.ptr e (.cell cell) lo hi) := by
  obtain ⟨k,b,acc,elem,_,rest⟩ := access_range act geom tab ok
  exact ⟨k,b,acc,elem,rest⟩

theorem truncated (u : IntWidth) (v : UInt64) : (u.trunc64 v).toNat < 2 ^ u.bitWidth := by
  have bound : 256 ^ u.byteWidth = 2 ^ u.bitWidth := by cases u <;> rfl
  rw [← bound]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ (2 ^ 64)) (Nat.mod_lt v.toNat (Nat.pow_pos (by decide : 0 < 256)))

private theorem scalar_word {u} (act : Active p types h log pools atoms t a)
    (reg : a.ctx.val r = some (.bits (.int u))) : ∃ v, t.word r = some v := by
  obtain ⟨val,get,sat,_⟩ := act.regsSat _ _ reg
  cases val <;> try exact False.elim sat
  exact ⟨_,via get rfl⟩

private theorem mmio_word {u} (act : Active p types h log pools atoms t a)
    (reg : a.ctx.val r = some (.mmioPtr u)) : ∃ v, t.word r = some v := by
  obtain ⟨val,get,sat,_⟩ := act.regsSat _ _ reg
  cases val <;> try exact False.elim sat
  exact ⟨_,via get rfl⟩

theorem pair_decode (ft : FuncTypes) (raw : RawHeap) (r k : Nat) (u v : UInt64) :
    Conc.atomRead ww ft raw r (.pair128 k) (encodeWidth .u64 u ++ encodeWidth .u64 v) =
      some [.word u,.word v] := by
  have len : (encodeWidth .u64 u).length = 8 := encodeWidth_length ..
  have hd := List.take_left (l₁ := encodeWidth .u64 u) (l₂ := encodeWidth .u64 v)
  have tl := List.drop_left (l₁ := encodeWidth .u64 u) (l₂ := encodeWidth .u64 v)
  rw [len] at hd tl
  rw [Conc.atomRead,hd,tl,decodeWidth_encodeWidth_u64,decodeWidth_encodeWidth_u64]
  rfl


theorem Object.publish {r n k l off} (o : Object s.heap t r n k l off)
    (ok : s.heap.Consistent ww) (mem : m ∈ s.heap.msgs)
    (obj : m.matchesObject l off n k = true)
    (read : s.heap.raw.readBytes l off n = some m.bytes) (ord : SyncOrder)
    {bs : List UInt8} (len : bs.length = n) :
    ∃ s' u z, Conc.publish s t r ord bs = some (s',u,z) ∧ s'.heap.Consistent ww ∧
      s.heap.maxView.le s'.heap.maxView ∧ s'.heap.raw.readBytes l off n = some bs ∧
      z.matchesObject l off n k = true ∧ z.stamp.le u.curView := by
  obtain ⟨ph,look,rfl⟩ := o.phase
  obtain ⟨loc,_,size,_⟩ := match_info obj
  have pos : 0 < bs.length := len.symm ▸ (size ▸ m.nonempty)
  obtain ⟨_,b,get,dyn,_⟩ := ok.targets _ mem
  rw [loc] at get
  unfold RawHeap.readBytes at read
  rw [get] at read
  dsimp only at read
  split at read
  case isFalse => cases read
  rename_i valid
  have write : ∃ raw, s.heap.raw.writeBytes l off bs = some raw := by
    unfold RawHeap.writeBytes
    rw [get]
    dsimp only
    rw [ite_eq_left (And.intro valid.1 ⟨dyn,len.symm ▸ valid.2.1,valid.2.2⟩)]
    exact ⟨_,rfl⟩
  obtain ⟨raw,write⟩ := write
  have look' : s.heap.phases.lookupObject l off bs.length = some ph := len.symm ▸ look
  have atom (v : View) (sc : Bool) :
      ∃ g z, s.heap.writeAtomic t.tid l off bs pos ph.phaseId v sc = some (g,z) ∧
        z.matchesObject l off n ph.phaseId = true := by
    unfold ViewHeap.writeAtomic
    rw [look',Option.map_some,ite_eq_left rfl,write,Option.map_some]
    exact ⟨_,_,rfl,(Bool.and_eq_true _ _).mpr ⟨rfl,decide_eq_true ⟨rfl,rfl,len,rfl⟩⟩⟩
  let sc := decide (ord = .seqCst)
  let u := if sc then t.advance s.heap.scFenceView else t
  let rel := match ord with
    | .release | .acqRel | .seqCst => u.curView.join u.relView
    | _ => u.relView
  obtain ⟨g,z,eq,matchZ⟩ := atom rel sc
  refine ⟨{s with heap := g},u.wrote z.stamp,z,?_,
    ViewHeap.writeAtomic_consistent ok eq,ViewHeap.writeAtomic_maxView_le eq,?_,
    matchZ,View.right _ _⟩
  · unfold Conc.publish
    apply via o.ptr
    apply via look'
    dsimp only
    rw [dite_eq_left pos]
    exact via eq rfl
  · rw [← len]
    exact RawHeap.readBytes_writeBytes (ViewHeap.projectRawHeap_writeAtomic eq)

/-- A gaining fence upgrades a dependent pointer or package without changing its value. -/
theorem upgrade {i : Inst} {cur : View} {v v' : V} {z : RawVal}
    (wf : ViewWf h t w) (gain : t.acqView.le cur)
    (ok : independent v = some v') (sat : ConcValSat p h.raw pools log i v z)
    (seen : ValVisible p h pools atoms log i t.curView (t.effView r) v z) :
    ConcValSat p h.raw pools log i v' z ∧ ValVisible p h pools atoms log i cur cur v' z := by
  have vis := seen.mono (View.trans wf.current gain) (View.trans (wf.effective r) gain)
  cases v <;> try cases ok
  case ptr ty owner l u =>
    cases owner with
    | cell => cases ok
    | pool pr d =>
      cases d <;> cases ok
      cases z <;> exact ⟨sat,vis⟩
  case packSlot k ps pv j d o =>
    cases d <;> cases ok
    exact ⟨sat,vis⟩

private theorem join_mono {u v u' v' : View} (hu : u.le u') (hv : v.le v') :
    (u.join v).le (u'.join v') :=
  View.join_le (View.trans hu (View.left _ _)) (View.trans hv (View.right _ _))

structure Growth (t u : ThreadState) : Prop where
  cur : t.curView.le u.curView
  acq : t.acqView.le u.acqView
  dep : ∀ i, (t.deps.get i).le (u.deps.get i)

theorem Growth.eff {u} (g : Growth t u) (i) : (t.effView i).le (u.effView i) :=
  join_mono g.cur (g.dep i)

theorem Growth.trans {u v} (g : Growth t u) (f : Growth u v) : Growth t v :=
  ⟨View.trans g.cur f.cur,View.trans g.acq f.acq,fun i => View.trans (g.dep i) (f.dep i)⟩

theorem acquire {v : View} (wf : ViewWf h t w) (bound : v.le h.maxView) :
    ViewWf h (t.acquire v) w ∧ Growth t (t.acquire v) :=
  ⟨⟨wf.release,View.trans wf.current (View.left _ _),View.join_le wf.acquire bound,wf.readable⟩,
    View.refl _,View.left _ _,fun i => by
      change (t.deps.get i).le ((t.deps.grow (View.left _ v)).get i)
      rw [RegDep.get_grow]; exact View.refl _⟩

theorem advance {v : View} (ok : h.Consistent ww) (wf : ViewWf h t w) (bound : v.le h.maxView) :
    ViewWf h (t.advance v) w ∧ Growth t (t.advance v) :=
  ⟨⟨View.trans wf.release (View.left _ _),join_mono wf.current (View.refl v),
    View.join_le wf.acquire bound,wf.readable.mono ok (View.left _ _)⟩,
    View.left _ _,View.left _ _,(acquire wf bound).2.dep⟩

private theorem live_bound (ok : ConcGhost.Valid p types s env g) {v : View}
    (le : v.le s.heap.maxView) (xs : List (Nat × ThreadState))
    (sub : ∀ x ∈ xs, x ∈ s.threads.entries) :
    (xs.foldl (fun u x => u.join x.2.curView) v).le s.heap.maxView := by
  induction xs generalizing v with
  | nil => exact le
  | cons x xs ih =>
    apply ih _ (fun y m => sub y (.tail _ m))
    have get := (SortedMap.find?_eq_some_iff_mem ..).mpr (sub x (.head _))
    have atX := ok.threads g.log (packLogExt_refl _) x.1
    unfold ConcGhost.ThreadAt at atX
    rw [get] at atX
    cases gGet : g.threads.find? x.1 <;> rw [gGet] at atX
    · cases atX
    cases atX with
    | some pr =>
      have wf := pr.2.2.1.views
      exact View.join_le le (View.trans wf.current wf.acquire)

def live (s : ConcState) := s.threads.entries.filter fun x => x.2.completed.isNone

private theorem contains_mem {xs : List Nat} {n : Nat} :
    xs.contains n = true ↔ n ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h),fun m => nomatch m⟩
  | cons a xs ih =>
    unfold List.contains at ih ⊢
    rw [List.elem_cons,List.mem_cons]
    cases eq : n == a with
    | true => exact ⟨fun _ => .inl (Nat.beq_eq.mp eq),fun _ => rfl⟩
    | false =>
      have ne : n ≠ a := fun h => by rw [h,nat_beq_self] at eq; cases eq
      exact ⟨fun h => .inr (ih.mp h),fun m => ih.mpr (m.resolve_left ne)⟩

private theorem global_fold {b : ThreadState} {k} (v : View) (get : s.threads.find? k = some b)
    (xs : List (Nat × ThreadState)) (sub : ∀ x ∈ xs, x ∈ s.threads.entries)
    (ts : SortedMap Nat ThreadState) :
    (xs.foldl (fun us x => us.insert x.1 (x.2.acquire v)) ts).find? k =
      if (xs.map Prod.fst).contains k then some (b.acquire v) else ts.find? k := by
  induction xs generalizing ts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun y m => sub y (.tail _ m)),List.map_cons]
    by_cases mem : (xs.map Prod.fst).contains k = true
    · rw [ite_eq_left mem,ite_eq_left (contains_mem.mpr
        (List.mem_cons.mpr (Or.inr (contains_mem.mp mem))))]
    rw [ite_eq_right mem]
    by_cases eq : k = x.1
    · have ge := (SortedMap.find?_eq_some_iff_mem ..).mpr (sub x (.head _))
      rw [← eq,get] at ge
      rw [ite_eq_left (contains_mem.mpr (List.mem_cons.mpr (Or.inl eq))),eq,SortedMap.find?_insert_same,Option.some.inj ge]
    rw [ite_eq_right (fun z => eq ((List.mem_cons.mp (contains_mem.mp z)).resolve_right
        (fun m => mem (contains_mem.mpr m)))),SortedMap.find?_insert_ne _ _ eq]

theorem global_acquired {b : ThreadState} {k} (get : s.threads.find? k = some b)
    (t : ThreadState) :
    (Conc.barrier s t .globalExpedited).1.threads.find? k =
      some (if b.completed.isNone then b.acquire (t.advance t.acqView).curView else b) := by
  have eq := global_fold (t.advance t.acqView).curView get (live s)
    (fun _ m => (List.mem_filter.mp m).1) s.threads
  rw [get] at eq
  have iff : ((live s).map Prod.fst).contains k = true ↔ b.completed.isNone = true := by
    rw [contains_mem]
    constructor
    · intro m
      obtain ⟨⟨j,u⟩,mem,e⟩ := map_mem.mp m
      change j = k at e
      subst j
      obtain ⟨mem,hb⟩ := List.mem_filter.mp mem
      have g := (SortedMap.find?_eq_some_iff_mem ..).mpr mem
      rw [get] at g; cases g; exact hb
    intro hb
    exact map_mem.mpr ⟨(k,b),List.mem_filter.mpr
      ⟨(SortedMap.find?_eq_some_iff_mem ..).mp get,hb⟩,rfl⟩
  by_cases done : b.completed.isNone = true
  · rw [ite_eq_left (iff.mpr done)] at eq
    rw [ite_eq_left done]; exact eq
  rw [ite_eq_right (fun m => done (iff.mp m))] at eq
  rw [ite_eq_right done]; exact eq

/-- The caller of an expedited barrier observes the join of all live views.
The same input view bounds each acquisition delivered to its peers. -/
theorem global_views (ok : ConcGhost.Valid p types s env g) (wf : ViewWf s.heap t w) :
    let u := (Conc.barrier s t .globalExpedited).2
    ViewWf s.heap u w ∧ Growth t u ∧ t.acqView.le u.curView := by
  have heap := ok.heap g.log (packLogExt_refl _) ok.history
  obtain ⟨first,g1⟩ := advance heap.consistent wf wf.acquire
  have le := live_bound ok (View.trans first.current first.acquire) (live s)
    (fun _ m => (List.mem_filter.mp m).1)
  obtain ⟨last,g2⟩ := advance heap.consistent first le
  exact ⟨⟨View.refl _,last.current,last.acquire,last.readable⟩,⟨(g1.trans g2).cur,(g1.trans g2).acq,(g1.trans g2).dep⟩,
    View.trans (View.right _ _) g2.cur⟩

/-! ## Framing through a heap change

`P` describes bytes outside the write. PCM factorization excludes readable
and uninitialized slots from the atomic object. Visibility transport first
keeps the relation on recursive entries abstract, then reuses its witness
to prove preservation of the greatest fixed point `OwnedEntry`. -/
section Frame
variable {h' : ViewHeap} {l off : Nat} {b : AllocBlock}

structure BlockEq (b c : AllocBlock) : Prop where
  loc : c.loc = b.loc
  base : c.baseAddr = b.baseAddr
  size : c.size = b.size
  alive : c.alive = b.alive
  static : c.isStatic = b.isStatic
  stack : c.isStack = b.isStack

structure Geometry (h h' : RawHeap) : Prop where
  code : h'.codeAddrs = h.codeAddrs
  block : ∀ l b, h.getBlock l = some b → ∃ c, h'.getBlock l = some c ∧ BlockEq b c

variable {raw raw' : RawHeap} {i : Inst}

theorem BlockEq.form {c : AllocBlock} (e : BlockEq b c) :
    c = {b with bytes := c.bytes, align := c.align} := by
  cases b; cases c; cases e
  dsimp only at *
  subst_vars; rfl

theorem Geometry.value (g : Geometry raw raw') {v x}
    (sat : ConcValSat p raw pools log i v x) : ConcValSat p raw' pools log i v x := by
  cases v <;> cases x <;> first | exact sat | exact False.elim sat | skip
  all_goals try (cases ‹BitsRep› <;> exact sat)
  case fnPtr.word =>
    obtain ⟨f,look,fast,code,sig⟩ := sat
    exact ⟨f,look,fast,g.code.symm ▸ code,sig⟩
  case closure.ptr =>
    obtain ⟨b,get,lt,owner⟩ := sat
    obtain ⟨c,hit,e⟩ := g.block _ _ get
    refine ⟨c,hit,e.size.symm ▸ lt,?_⟩
    rw [e.form]; exact owner
  case ptr.ptr =>
    obtain ⟨b,stop,al,sz,get,own,lo,hi,lt,bound,align,modulus,rest⟩ := sat
    obtain ⟨c,hit,e⟩ := g.block _ _ get
    refine ⟨c,stop,al,sz,hit,?_,lo,hi,lt,e.size.symm ▸ bound,align,e.base.symm ▸ modulus,rest⟩
    rw [e.form]
    rename_i ty o lo' hi' l off
    cases o <;> exact own
  case align.zeroSlot =>
    obtain ⟨l,u,id,pos,b,get,modulus⟩ := sat
    obtain ⟨c,hit,e⟩ := g.block _ _ get
    exact ⟨l,u,id,pos,c,hit,e.base.symm ▸ modulus⟩

theorem Geometry.entry (g : Geometry raw raw') {e pd a}
    (sat : ConcEntrySat p raw pools log e pd a) : ConcEntrySat p raw' pools log e pd a := by
  obtain ⟨past,ext,pay,zs⟩ := sat.payload
  refine ⟨sat.toEntryShape,past,ext,?_,fun x m => g.value (zs x m)⟩
  generalize a.valTypes.map _ = vs at pay ⊢
  generalize e.slotVals = xs at pay ⊢
  induction pay with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (g.value hd) ih

theorem Geometry.slots (g : Geometry raw raw') {rs xs bs}
    (ok : raw.slotBytes ww rs xs = some bs) : raw'.slotBytes ww rs xs = some bs := by
  induction rs generalizing xs bs with
  | nil => cases xs <;> exact ok
  | cons rep rs ih =>
    cases xs with
    | nil => cases ok
    | cons x xs =>
      obtain ⟨v,head,ok⟩ := option_bind_some ok
      obtain ⟨tail,sub,ok⟩ := option_bind_some ok
      have hw : raw'.slotWord ww rep x = some v := by
        cases rep <;> cases x <;> first | exact head | skip
        all_goals
          obtain ⟨b,get,rest⟩ := option_bind_some head
          obtain ⟨c,hit,e⟩ := g.block _ _ get
          apply via hit
          rw [e.form]; exact rest
      exact via hw (via (ih sub) ok)

theorem Geometry.live (g : Geometry raw raw') {d : ByteRange} (ok : d.live raw) : d.live raw' := by
  obtain ⟨b,get,alive,lo,hi⟩ := ok
  obtain ⟨c,hit,e⟩ := g.block _ _ get
  exact ⟨c,hit,fun lt => e.alive.trans (alive lt),lo,e.size.symm ▸ hi⟩

theorem Geometry.align (g : Geometry raw raw') {d : ByteRange} {al} (ok : d.aligned raw al) :
    d.aligned raw' al := by
  obtain ⟨b,get,pos,mod⟩ := ok
  obtain ⟨c,hit,e⟩ := g.block _ _ get
  exact ⟨c,hit,pos,e.base.symm ▸ mod⟩

theorem Geometry.span (g : Geometry raw raw') {t c l u d ty} (ok : Span p raw i t c l u d ty) :
    Span p raw' i t c l u d ty := by
  obtain ⟨id,res,lv,al,n,align,mod,sz⟩ := ok
  exact ⟨id,res,g.live lv,al,n,align,g.align mod,sz⟩

def Factor (u w : WorldPerm) := ∃ rest, PCM.op u rest = some w

theorem Factor.parts {u v total} (h : Factor w total) (j : PCM.op u v = some w) :
    Factor u total ∧ Factor v total := by
  obtain ⟨z,k⟩ := h
  obtain ⟨_,_,a⟩ := PCM.op_assoc_right j k
  obtain ⟨_,_,b⟩ := PCM.op_assoc_right ((PCM.op_comm v u).trans j) k
  exact ⟨⟨_,a⟩,⟨_,b⟩⟩

def Clear (P : Loc → Nat → Prop) (l off endOff : Nat) :=
  ∀ k, off ≤ k → k < endOff → P l k

structure Patch (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (P : Loc → Nat → Prop)
     : Prop extends Geometry h.raw h'.raw where
  consistent : h'.Consistent p.wordWidth
  maxTs : ∀ l off, P l off → h'.maxTs l off = h.maxTs l off
  read : ∀ l off n, Clear P l off (off+n) →
    h'.raw.readBytes l off n = h.raw.readBytes l off n
  defined : ∀ l off n bs, h.raw.readBytes l off n = some bs →
    ∃ ys, h'.raw.readBytes l off n = some ys
  staticBlock : ∀ l b, h.raw.getBlock l = some b → b.isStatic = true → ∀ k, P l k
  slot : ∀ w, Factor w g.globalWorld → ∀ l off,
    (w.lookup (.slot l off)).isReadable = true ∨ w.lookup (.slot l off) = .uninit → P l off
  ticket : ∀ w, Factor w g.globalWorld → ∀ pid pe, g.pools.find? pid = some pe →
    pe.mode = .rw → ∀ l off, w.lookup (.reclaim pid l off) = .uninit → P l off
  roTicket : ∀ w, Factor w g.globalWorld → ∀ pid pe sync, g.pools.find? pid = some pe →
    pe.mode = .ro sync → ∀ l off, (w.lookup (.reclaim pid l off)).isReadable = true → P l off
  roElem : ∀ pid pe sync, g.pools.find? pid = some pe → pe.mode = .ro sync →
    ∀ (elems : List RoOwnedElem), (∀ e ∈ elems, e ∈ pe.roOwned) →
    elems.Pairwise (fun a b => a.range.hi ≤ b.range.lo ∨ b.range.hi ≤ a.range.lo) →
    ∀ inner, worldProduct (elems.map RoOwnedElem.world) = some inner → Factor inner g.globalWorld
  layouts : ∀ k cl, p.schema.lookup? k = some cl → ∃ env, index p = some env ∧ layout env cl = true

variable {P : Loc → Nat → Prop} {tid frame : Nat}

theorem Patch.bytes (f : Patch p g h h' P) (fac : Factor w g.globalWorld)
    {v} (ok : BytesVisible h w v) : BytesVisible h' w v := by
  intro l off perm
  have caught : h'.maxTs l off ≤ v.get (l,off) :=
    (f.maxTs l off (f.slot w fac l off perm)).symm ▸ (ok l off perm).1
  refine ⟨caught,ViewHeap.readBytesAtView_of_caughtUp f.consistent ?_⟩
  intro k lo hi
  have eq := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) lo
  subst k; exact caught

theorem Patch.range (f : Patch p g h h' P) {d : ByteRange} {q : Perm}
    (fac : Factor (d.world q) g.globalWorld)
    (read : q.isReadable = true ∨ q = .uninit) : Clear P d.loc d.lo d.hi := by
  intro k lo hi
  apply f.slot _ fac
  unfold ByteRange.world slotRange
  rw [WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨lo,hi⟩]; exact read

theorem read_perm {q m} (eq : i.readMode m = some q) : q.isReadable = true := by
  cases m with
  | imm => cases eq; rfl
  | share u =>
    rw [Inst.readMode] at eq
    cases z : i.evalShare u <;> rw [z] at eq <;> cases eq; rfl

theorem Patch.copy (f : Patch p g h h' P) (fac : Factor w g.globalWorld) {d : ByteRange} {m}
    (rw : d.readWorld i m = some w) : Clear P d.loc d.lo d.hi := by
  unfold ByteRange.readWorld at rw
  split at rw
  · rename_i eq
    intro k lo hi
    rw [Nat.beq_eq.mp eq] at lo
    exact False.elim (Nat.not_lt_of_ge lo hi)
  cases eq : i.readMode m <;> rw [eq] at rw <;> cases rw
  exact f.range fac (.inl (read_perm eq))

theorem Patch.linked (f : Patch p g h h' P) (fac : Factor w g.globalWorld) {c v}
    (den : denoteFlatCap p.wordWidth i tid frame c = some w)
    (ok : CapLinked p.wordWidth h g.pools g.atoms i v c) : CapLinked p.wordWidth h' g.pools g.atoms i v c := by
  cases c <;> try exact ok
  case reclaim pr ty cell lo hi mode =>
    obtain ⟨pid,pe,et,d,id,get,res,br,body⟩ := ok
    refine ⟨pid,pe,et,d,id,get,res,br,?_⟩
    cases pm : pe.mode <;> rw [pm] at body <;> cases mode <;> try exact body
    refine ⟨body.1,fun k low high => ?_⟩
    obtain ⟨_,b,den⟩ := option_bind_some den
    rw [br] at b; cases b
    obtain ⟨_,a,den⟩ := option_bind_some den
    rw [id] at a; cases a
    have ne : (d.lo == d.hi) ≠ true := fun e =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt low high) (Nat.beq_eq.mp e)
    rw [ite_eq_right ne] at den
    cases den
    have good := f.ticket _ fac _ _ get pm d.loc k
      (SortedFinMap.lookup_range_in (Key.reclaim pid d.loc) (Key.reclaim_strictMono pid d.loc) low high Perm.uninit)
    rw [f.maxTs _ _ good]
    exact body.2 k low high

theorem Patch.flat (f : Patch p g h h' P) (fac : Factor w g.globalWorld) {c}
    (den : denoteFlatCap p.wordWidth i tid frame c = some w)
    (ok : FlatSat p h.raw i c) : FlatSat p h'.raw i c := by
  cases c <;> try exact ok
  case mem t c lo hi mode =>
    cases mode with
    | read => cases ok
    | uninit =>
      obtain ⟨r,u,sp⟩ := ok
      exact ⟨r,u,f.span sp⟩
  case base =>
    obtain ⟨r,b,br,get,body⟩ := ok
    obtain ⟨d,hit,e⟩ := f.block _ _ get
    refine ⟨r,d,br,hit,?_⟩; rw [e.form]; exact body
  case stackFrame =>
    obtain ⟨r,b,br,lv,get,body⟩ := ok
    obtain ⟨d,hit,e⟩ := f.block _ _ get
    refine ⟨r,d,br,f.live lv,hit,?_⟩; rw [e.form]; exact body
  case pad =>
    obtain ⟨r,br,lv⟩ := ok
    exact ⟨r,br,f.live lv⟩
  case reclaim =>
    obtain ⟨id,r,br,lv⟩ := ok
    exact ⟨id,r,br,f.live lv⟩
  case atomic =>
    obtain ⟨r,bs,br,lv,al,read⟩ := ok
    obtain ⟨ys,rd⟩ := f.defined _ _ _ _ read
    exact ⟨r,ys,br,f.live lv,f.align al,rd⟩
  case tagTok k j c a z off n mode =>
    obtain ⟨d,cl,b,br,get,alive,lo,hi,decl,al,bnd,disc,shape,check⟩ := ok
    obtain ⟨b',hit,e⟩ := f.block _ _ get
    refine ⟨d,cl,b',br,hit,fun hn => e.alive.trans (alive hn),lo,e.size.symm ▸ hi,
      decl,f.align al,bnd,disc,shape,?_⟩
    rcases check with un | niche | rd
    · exact .inl un
    · exact .inr (.inl niche)
    by_cases zero : n = 0
    · cases de : cl.disc <;> rw [de] at shape
      · cases shape
      · rename_i _ u
        exact False.elim ((Nat.ne_of_gt u.byteWidth_pos) (shape.2.symm.trans zero))
      · rcases shape.2 with nz|z
        · exact False.elim ((Nat.ne_of_gt p.wordWidth.byteWidth_pos) (nz.2.symm.trans zero))
        exact .inr (.inl ⟨by rw [shape.1],z⟩)
    obtain ⟨_,breq,den⟩ := option_bind_some den
    rw [br] at breq; cases breq
    obtain ⟨_,_,den⟩ := option_bind_some den
    rw [ite_eq_right (fun a : (n == 0) = true => zero (Nat.beq_eq.mp a))] at den
    obtain ⟨q,modeq,den⟩ := option_bind_some den
    cases den
    have perm : q.isReadable = true ∨ q = .uninit := by
      cases mode with
      | uninit => cases modeq; exact .inr rfl
      | read => exact .inl (read_perm modeq)
    have clear := f.range (d := ⟨d.loc,d.lo+off,d.lo+off+n⟩) fac perm
    have same := f.read d.loc (d.lo+off) n clear
    apply Or.inr; apply Or.inr
    cases de : cl.disc <;> rw [de] at shape rd
    · cases shape
    · rw [shape.1,shape.2] at same
      rw [RawHeap.discArm,same]; exact rd
    · rcases shape.2 with nz|z
      · rw [shape.1,nz.2] at same
        rw [RawHeap.discArm,same]; exact rd
      exact False.elim (zero z.2)

theorem disc_bound {cl : ContainerLayout} {arm j d n}
    (lay : layout env cl = true) (sel : listGet cl.arms j = some arm)
    (eq : discRange env.wordWidth cl.disc 0 = (d,n)) (ne : n ≠ 0) : d+n ≤ cl.byteSize := by
  cases a : cl.arms with
  | nil => rw [a,listGet_eq,List.getElem?_nil] at sel; cases sel
  | cons hd tail =>
    have get : listGet cl.arms 0 = some hd := by rw [a]; rfl
    obtain ⟨_,_,_,_,perm,tile⟩ := geometry_sound (layout_arm lay get).1
    have mem : (d,n) ∈ discPieces (discRange env.wordWidth cl.disc 0) := by
      rw [eq,discPieces,ite_eq_right ne]; exact .head _
    exact (tile.bounds.2 _ (perm.mem_iff.mp
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr mem)))))).2.2

theorem Clear.sub {a b d e} (c : Clear P l a b) (lo : a ≤ d) (hi : e ≤ b) :
    Clear P l d e :=
  fun _ x y => c _ (Nat.le_trans lo x) (Nat.lt_of_lt_of_le y hi)

theorem Patch.disc (f : Patch p g h h' P) {cl : ContainerLayout} {arm j}
    (idx : index p = some env)
    (lay : layout env cl = true) (sel : listGet cl.arms j = some arm)
    (ok : Clear P l off (off+cl.byteSize)) :
    h'.raw.discArm p.wordWidth l off cl.disc = h.raw.discArm p.wordWidth l off cl.disc := by
  have same {d n} (eq : discRange p.wordWidth cl.disc 0 = (d,n)) (ne : n ≠ 0) :=
    f.read l (off+d) n (ok.sub (Nat.le_add_right _ _)
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (disc_bound lay sel (by rw [show env.wordWidth = p.wordWidth from congrArg Prog.wordWidth (index_sound idx).prog]; exact eq) ne) _))
  cases e : cl.disc with
  | unit => rfl
  | tag d u =>
    have eq := same (d := d) (n := u.byteWidth) (by rw [e]; rfl) (Nat.ne_of_gt u.byteWidth_pos)
    rw [RawHeap.discArm,RawHeap.discArm,eq]
  | nicheZero d =>
    have eq := same (d := d) (n := p.wordWidth.byteWidth) (by rw [e]; rfl) (Nat.ne_of_gt p.wordWidth.byteWidth_pos)
    rw [RawHeap.discArm,RawHeap.discArm,eq]

def SafeElem (p : Prog) (P : Loc → Nat → Prop) (l off : Nat) (u : ElemTy Nat) :=
  ∀ n, u.byteSize? p.wordWidth p.schema = some n → Clear P l off (off+n)

def SafeFields (p : Prog) (P : Loc → Nat → Prop) (l off : Nat) (ps : List Nat)
    (fs : List FieldLayout) :=
  ∀ f ∈ fs, ∀ u, resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
    SafeElem p P l (off+f.off) u

theorem fields_safe {cl : ContainerLayout} {a j ps}
    (idx : index p = some env) (lay : layout env cl = true) (sel : listGet cl.arms j = some a)
    (ok : Clear P l off (off+cl.byteSize)) : SafeFields p P l off ps a.fields := by
  intro field mem u res n size
  obtain ⟨_,_,fields,_,perm,tile⟩ := geometry_sound (layout_arm lay sel).1
  obtain ⟨j,get⟩ := at_index.mp mem
  obtain ⟨sp,pos,spec⟩ := fields _ _ get
  have le := (tile.bounds.2 _ (perm.mem_iff.mp
    (List.mem_append.mpr (.inl (List.mem_of_getElem? pos))))).2.2
  have eq := spec.size
  rw [index_sizeOfElem idx] at eq
  have sz : u.byteSize? p.wordWidth p.schema = field.ty.byteSize? p.wordWidth p.schema := by
    cases t : field.ty <;> rw [t] at res
    · cases res; rfl
    all_goals obtain ⟨_,_,res⟩ := option_bind_some res; cases res; rfl
  rw [sz,eq] at size
  cases size
  rw [spec.offset] at le
  apply ok.sub (Nat.le_add_right _ _)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left le _

private theorem cleared {d : ByteRange} (fac : Factor w g.globalWorld)
    (f : Patch p g h h' P) {inner} (op : PCM.op (d.world (.share .one)) inner = some w) :
    Clear P d.loc d.lo d.hi :=
  f.range (fac.parts op).1 (.inl rfl)

private theorem range_order {exact d u} {R : View → PackEntry → Prop} {v : View}
    (a : ElemRangeVisible p h pools atoms log R tid frame v exact d u w) : d.lo ≤ d.hi :=
  ElemRangeVisible.rec
    (motive_1 := fun _ _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ d _ _ _ => d.lo ≤ d.hi)
    (motive_4 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True) (motive_6 := fun _ _ _ _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial)
    (Nat.le_refl _) (fun _ _ _ _ _ _ ih => Nat.le_trans (Nat.le_add_right _ _) ih)
    (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) a

private theorem clear_ro_reclaim {pr t c lo hi d m pid pe sync w}
    (f : Patch p g h h' P) (fac : Factor w g.globalWorld)
    (den : denoteFlatCap p.wordWidth i tid frame (.reclaim pr t c lo hi (.read m)) = some w)
    (id : i.poolId pr = some pid) (get : g.pools.find? pid = some pe) (mode : pe.mode = .ro sync)
    (br : i.byteRange c lo hi = some d) : Clear P d.loc d.lo d.hi := by
  intro k low high
  obtain ⟨_,b,den⟩ := option_bind_some den
  rw [br] at b; cases b
  obtain ⟨_,a,den⟩ := option_bind_some den
  rw [id] at a; cases a
  have ne : (d.lo == d.hi) ≠ true := fun e =>
    Nat.ne_of_lt (Nat.lt_of_le_of_lt low high) (Nat.beq_eq.mp e)
  rw [ite_eq_right ne] at den
  obtain ⟨q,hq,den⟩ := option_bind_some den
  cases den
  have rd : (SortedFinMap.range (Key.reclaim pid d.loc) (Key.reclaim_strictMono pid d.loc)
      d.lo d.hi q).lookup (.reclaim pid d.loc k) = q :=
    SortedFinMap.lookup_range_in (Key.reclaim pid d.loc) (Key.reclaim_strictMono pid d.loc) low high q
  exact f.roTicket _ fac pid pe sync get mode d.loc k (by rw [rd]; exact read_perm hq)

theorem Patch.transport (f : Patch p g h h' P) {v : View} {R : View → PackEntry → Prop} :
    (∀ i cs w, CapListVis p h g.pools g.atoms log R tid frame v i cs w →
      Factor w g.globalWorld → CapListVis p h' g.pools g.atoms log R tid frame v i cs w) ∧
    (∀ {exact} d u w, ElemRangeVisible p h g.pools g.atoms log R tid frame v exact d u w →
      Factor w g.globalWorld → Clear P d.loc d.lo d.hi →
      ElemRangeVisible p h' g.pools g.atoms log R tid frame v exact d u w) := by
  refine ⟨?_,?_⟩
  all_goals first
    | (intro _ _ _ vis
       apply CapListVis.rec
        (motive_1 := fun ex l o u x _ => Factor x g.globalWorld → SafeElem p P l o u →
          ElemVisible p h' g.pools g.atoms log R tid frame v ex l o u x)
        (motive_2 := fun ex l o ps fs x _ => Factor x g.globalWorld → SafeFields p P l o ps fs →
          FieldsVisible p h' g.pools g.atoms log R tid frame v ex l o ps fs x)
        (motive_3 := fun ex d u x _ => Factor x g.globalWorld → Clear P d.loc d.lo d.hi →
          ElemRangeVisible p h' g.pools g.atoms log R tid frame v ex d u x)
        (motive_4 := fun pe d u elems x _ => Factor x g.globalWorld → Clear P d.loc d.lo d.hi →
          RoOwnedRange p h' g.pools g.atoms log R tid frame v pe d u elems x)
        (motive_5 := fun j c x _ => Factor x g.globalWorld →
          CapVis p h' g.pools g.atoms log R tid frame v j c x)
        (motive_6 := fun j ds x _ => Factor x g.globalWorld →
          CapListVis p h' g.pools g.atoms log R tid frame v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis)
    | (intro _ _ _ _ vis
       apply ElemRangeVisible.rec
        (motive_1 := fun ex l o u x _ => Factor x g.globalWorld → SafeElem p P l o u →
          ElemVisible p h' g.pools g.atoms log R tid frame v ex l o u x)
        (motive_2 := fun ex l o ps fs x _ => Factor x g.globalWorld → SafeFields p P l o ps fs →
          FieldsVisible p h' g.pools g.atoms log R tid frame v ex l o ps fs x)
        (motive_3 := fun ex d u x _ => Factor x g.globalWorld → Clear P d.loc d.lo d.hi →
          ElemRangeVisible p h' g.pools g.atoms log R tid frame v ex d u x)
        (motive_4 := fun pe d u elems x _ => Factor x g.globalWorld → Clear P d.loc d.lo d.hi →
          RoOwnedRange p h' g.pools g.atoms log R tid frame v pe d u elems x)
        (motive_5 := fun j c x _ => Factor x g.globalWorld →
          CapVis p h' g.pools g.atoms log R tid frame v j c x)
        (motive_6 := fun j ds x _ => Factor x g.globalWorld →
          CapListVis p h' g.pools g.atoms log R tid frame v j ds x)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vis)
  all_goals first
    | intro ex l o b a bs read _ clear
      exact .bits ((f.read _ _ _ (clear _ rfl)).trans read)
    | intro ex l o k ps cl j arm x decl ar disc sel _ ih fac clear
      obtain ⟨env,idx,lay⟩ := f.layouts _ _ decl
      have safe := clear cl.byteSize (by rw [ElemTy.byteSize?,decl]; rfl)
      exact .data decl ar ((f.disc idx lay sel safe).trans disc) sel
        (ih fac (fields_safe idx lay sel safe))
    | intro ex l o k e pd a qs reps bs get sat dom exEq disc count sb rb _ own ih fac clear
      exact .pack get (f.entry sat) dom exEq disc count (f.slots sb)
        ((f.read _ _ _ (clear _ rfl)).trans rb) (ih fac) own
    | intros; exact .nil
    | intro ex l o ps fd fs u a b x res _ _ op ih it fac clear
      exact .cons res (ih (fac.parts op).1 (clear fd (.head _) u res))
        (it (fac.parts op).2 (fun _ m => clear _ (.tail _ m))) op
    | intro ex l o hi u n a b x sz pos _ tail op ih it fac clear
      have bound : o+n ≤ hi := range_order tail
      refine .cons sz pos (ih (fac.parts op).1 ?_)
        (it (fac.parts op).2 (clear.sub (Nat.le_add_right _ _) (Nat.le_refl _))) op
      intro m eq; rw [sz] at eq; cases eq
      exact clear.sub (Nat.le_refl _) bound
    | intro pe l o hi u n e es b x sz pos mem er iv _ tail op ih it fac clear
      have bound : o+n ≤ hi := tail.order
      refine .cons sz pos mem er iv (ih (fac.parts op).1 ?_)
        (it (fac.parts op).2 (clear.sub (Nat.le_add_right _ _) (Nat.le_refl _))) op
      intro m eq; rw [sz] at eq; cases eq
      exact clear.sub (Nat.le_refl _) bound
    | intro j c x den sat cl nr fac
      exact .flat den (f.flat fac den sat) (f.linked fac den cl) nr
    | intro j t c lo hi d u m x sp cp rw _ ih fac
      exact .copy (f.span sp) cp rw (ih ⟨_,PCM.op_unit_left _⟩ (f.copy fac rw))
    | intro j t c lo hi d u inner x sp lin _ op ih fac
      exact .own (f.span sp) lin (ih (fac.parts op).2 (cleared fac f op)) op
    | intro j pr t c lo hi d u m pid pe sync x den id get mode sp cp _ rv disj ih fac
      have safe := clear_ro_reclaim f fac den id get mode sp.1
      exact .reclaimCopy den id get mode (f.span sp) cp (ih ⟨_,PCM.op_unit_left _⟩ safe)
        ⟨fun k lo hi => (f.maxTs _ _ (safe _ lo hi)).symm ▸ rv.caught k lo hi⟩ disj
    | intro j pr t c lo hi d u pid pe sync inner x elems den id get mode sp lin rr rv wv ih fac
      have safe := clear_ro_reclaim f fac den id get mode sp.1
      have facInner := f.roElem pid pe sync get mode elems (fun e m => (rr.bounds e m).1)
        rr.pairwise inner rr.worldProduct
      exact .reclaimOwn den id get mode (f.span sp) lin (ih facInner safe)
        ⟨fun k lo hi => (f.maxTs _ _ (safe _ lo hi)).symm ▸ rv.caught k lo hi⟩
        (fun l off rd => (f.maxTs l off (f.slot _ facInner l off rd)).symm ▸ wv l off rd)
    | intro j k ps pv e pd a ref sat lin _ own ih fac
      exact .packCap ref (f.entry sat) lin (ih fac) own
    | intro j c cs a b x _ _ op ih it fac
      exact .cons (ih (fac.parts op).1) (it (fac.parts op).2) op

theorem Patch.derived (f : Patch p g h h' P) {d u r t}
    (der : RwDerived p h.raw d u r t) (safe : Clear P d.loc d.lo d.hi) :
    RwDerived p h'.raw d u r t ∧ Clear P r.loc r.lo r.hi := by
  induction der with
  | refl => exact ⟨.refl,safe⟩
  | subrange sz pos loc lo lt hi start len =>
    exact ⟨.subrange sz pos loc lo lt hi start len,loc.symm ▸ safe.sub lo hi⟩
  | pod cp cp' loc lo lt hi al mod sz pos len =>
    exact ⟨.pod cp cp' loc lo lt hi al (f.align mod) sz pos len,loc.symm ▸ safe.sub lo hi⟩
  | field decl ps size disc sel mem res sz pos bound eq =>
    obtain ⟨_,idx,lay⟩ := f.layouts _ _ decl
    rw [size] at safe
    refine ⟨.field decl ps size ((f.disc idx lay sel safe).trans disc) sel mem res sz pos bound eq,?_⟩
    rw [eq]; dsimp only
    apply safe.sub (Nat.le_add_right _ _)
    rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _
  | trans _ _ left right =>
    obtain ⟨a,ok⟩ := left safe
    obtain ⟨b,more⟩ := right ok
    exact ⟨.trans a b,more⟩

structure PoolFrame (p : Prog) (g : ConcGhost) (h h' : ViewHeap) (P : Loc → Nat → Prop)
    : Prop extends Patch p g h h' P where
  rw : ∀ pid pe, g.pools.find? pid = some pe → pe.mode = .rw → Factor pe.rwBytes g.globalWorld
  roots : ∀ pid pe, g.pools.find? pid = some pe → pe.mode = .rw → pe.alive = true →
    ∀ d ∈ pe.rwSlices, Clear P d.loc d.lo d.hi
  ro : ∀ pid pe, g.pools.find? pid = some pe → ∀ w ∈ pe.worlds, Factor w g.globalWorld
  frozen : ∀ pid w, FrozenWorld g.pools pid w → Factor w g.globalWorld

variable {v : View} {R : View → PackEntry → Prop}

theorem Patch.seen (f : Patch p g h h' P) {d}
    (safe : Clear P d.loc d.lo d.hi) (ok : RangeVisible h d v) : RangeVisible h' d v :=
  ⟨fun k lo hi => (f.maxTs _ _ (safe _ lo hi)).symm ▸ ok.caught k lo hi⟩

theorem PoolFrame.back (f : PoolFrame p g h h' P) {pid d u}
    (ok : PoolPtrBackedWith p h g.pools g.atoms log R pid d u v) :
    PoolPtrBackedWith p h' g.pools g.atoms log R pid d u v := by
  obtain ⟨b,get,rest⟩ := ok.block
  obtain ⟨c,hit,e⟩ := f.block _ _ get
  refine ⟨⟨c,hit,?_⟩,?_,?_⟩
  · rw [e.form]; exact rest
  · intro static
    have safe : Clear P d.loc d.lo d.hi := fun k _ _ => f.staticBlock _ _ get (rest.2.2.2.1 static) k
    obtain ⟨cp,vis,seen⟩ := ok.static static
    exact ⟨cp,f.transport.2 _ _ _ vis ⟨_,PCM.op_unit_left _⟩ safe,f.seen safe seen⟩
  intro pe find alive
  have dyn := ok.dynamic pe find alive
  cases mode : pe.mode <;> rw [mode] at dyn
  · obtain ⟨slots,der,vis,seen⟩ := dyn
    have safe : Clear P d.loc d.lo d.hi := fun k lo hi =>
      f.slot _ (f.rw _ _ find mode) _ _ (.inl (by rw [slots _ lo hi]; rfl))
    refine ⟨slots,?_,f.transport.2 _ _ _ vis ⟨_,PCM.op_unit_left _⟩ safe,f.seen safe seen⟩
    intro lt
    obtain ⟨z,mem,proof⟩ := der lt
    exact ⟨z,mem,(f.derived proof (f.roots _ _ find mode alive z mem)).1⟩
  · obtain ⟨⟨inner,vis,cp,frozen,wv⟩,tickets,seen⟩ := dyn
    have safe : Clear P d.loc d.lo d.hi := by
      intro k lo hi
      rcases tickets k lo hi with ⟨b,gb,st⟩ | ⟨_,_,_,get,_,owned⟩
      · exact f.staticBlock _ _ gb st k
      rcases owned with ⟨mode,slot⟩ | ⟨w,mem,read⟩
      · exact f.slot _ (f.rw _ _ get mode) _ _ (.inl (by rw [slot]; rfl))
      exact f.slot _ (f.ro _ _ get w mem) _ _ (.inl read)
    have wv' : WorldVisible h' inner v := fun l off rd => by
      rw [f.maxTs l off (f.slot _ (f.frozen _ _ frozen) l off rd)]
      exact wv l off rd
    refine ⟨⟨inner,f.transport.2 _ _ _ vis (f.frozen _ _ frozen) safe,cp,frozen,wv'⟩,
      ?_,f.seen safe seen⟩
    intro k lo hi
    rcases tickets k lo hi with ⟨b,gb,st⟩ | owned
    · obtain ⟨z,gz,eq⟩ := f.block _ _ gb
      exact .inl ⟨z,gz,eq.static.trans st⟩
    exact .inr owned

theorem PoolFrame.pointer (f : PoolFrame p g h h' P) {cur eff ty z}
    (vis : PointerVisibleWith p h g.pools g.atoms log R i cur eff ty z) :
    PointerVisibleWith p h' g.pools g.atoms log R i cur eff ty z := by
  cases ty with
  | ptr ty owner lo hi =>
    cases owner <;> cases z <;> try trivial
    obtain ⟨pid,stop,u,id,start,last,res,back⟩ := vis
    exact ⟨pid,stop,u,id,start,last,res,fun live => f.back (back live)⟩
  | closure pr sid idx xs =>
    cases z <;> try trivial
    obtain ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,⟨blk,get,al⟩,back⟩ := vis
    obtain ⟨c,hit,e⟩ := f.block _ _ get
    exact ⟨pid,t,ps,cl,k,reps,pd,code,sig,impl,env,args,a,b,u,id,spec,res,
      ⟨c,hit,e.base.symm ▸ al⟩,fun live => f.back (back live)⟩
  | _ => trivial

theorem PoolFrame.packVis (f : PoolFrame p g h h' P) {pid e}
    (vis : FrozenPackWith p h g.pools g.atoms log R v pid e) :
    FrozenPackWith p h' g.pools g.atoms log R v pid e := by
  obtain ⟨⟨pd,a,sat,caps⟩,frozen,wv,own⟩ := vis
  refine ⟨⟨pd,a,f.entry sat,(f.transport (R := R) (v := v)).1 _ _ _ caps (f.frozen _ _ frozen)⟩,
    frozen,fun l off rd => ?_,own⟩
  rw [f.maxTs l off (f.slot _ (f.frozen _ _ frozen) l off rd)]
  exact wv l off rd

theorem PoolFrame.owned (f : PoolFrame p g h h' P) {e}
    (vis : OwnedEntry p h g.pools g.atoms log v e) :
    OwnedEntry p h' g.pools g.atoms log v e := by
  obtain ⟨R,post,mem⟩ := vis
  refine ⟨R,?_,mem⟩
  intro u en hr
  obtain ⟨pd,a,sat,vis⟩ := post u en hr
  refine ⟨pd,a,f.entry sat,?_⟩
  intro j ty z get slot
  obtain ⟨ptr,tags,subs⟩ := vis j ty z get slot
  refine ⟨f.pointer ptr,?_,?_⟩
  · intro k ps pv owner eq
    obtain ⟨sub,n,hx,ref,idx,ok,ro⟩ := tags k ps pv owner eq
    refine ⟨sub,n,hx,ref,idx,ok,?_⟩
    intro r he
    obtain ⟨id,atId,fr⟩ := ro r he
    exact ⟨id,atId,fun live => f.packVis (fr live)⟩
  · intro k ps pv n dep owner eq
    obtain ⟨sub,ref,atSlot,ok,ro⟩ := subs k ps pv n dep owner eq
    refine ⟨sub,ref,atSlot,ok,?_⟩
    intro r he
    obtain ⟨id,atId,fr⟩ := ro r he
    exact ⟨id,atId,fun live => f.packVis (fr live)⟩

theorem PoolFrame.visible (f : PoolFrame p g h h' P) {cur eff ty z}
    (vis : ValVisible p h g.pools g.atoms log i cur eff ty z) :
    ValVisible p h' g.pools g.atoms log i cur eff ty z := by
  cases ty with
  | packTag k ps pv o =>
    cases z with
    | word n =>
      obtain ⟨e,ref,idx,extra⟩ := vis
      refine ⟨e,ref,idx,?_⟩
      cases o with
      | own => exact f.owned extra
      | ro =>
        obtain ⟨pid,id,fr⟩ := extra
        exact ⟨pid,id,fun live => (f.packVis (fr live)).map_R (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))⟩
    | _ => exact False.elim vis
  | packSlot k ps pv j d o =>
    obtain ⟨e,ref,slot,extra⟩ := vis
    refine ⟨e,ref,slot,?_⟩
    cases o with
    | own => exact f.owned extra
    | ro =>
      obtain ⟨pid,id,fr⟩ := extra
      exact ⟨pid,id,fun live => (f.packVis (fr live)).map_R (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))⟩
  | ptr | closure =>
    exact (f.pointer vis).map_R (View.refl _) (View.refl _) (fun _ _ _ le old => f.owned (old.mono le))
  | _ => trivial

theorem PoolFrame.caps (f : PoolFrame p g h h' P) {cs}
    (vis : CapListVis p h g.pools g.atoms log (OwnedEntry p h g.pools g.atoms log)
      tid frame v i cs w) (fac : Factor w g.globalWorld) :
    CapListVis p h' g.pools g.atoms log (OwnedEntry p h' g.pools g.atoms log) tid frame v i cs w :=
  (f.transport.1 _ _ _ vis fac).map_R (View.refl _) (fun _ z => f.owned z)

theorem CapList_linked {cs : List C} {c}
    (vis : CapListVis p h pools atoms log R tid frame v i cs w) (mem : c ∈ cs) :
    CapLinked p.wordWidth h pools atoms i v c := by
  induction cs generalizing w with
  | nil => cases mem
  | cons _ _ ih =>
    cases vis with
    | cons hd tl =>
      rcases List.mem_cons.mp mem with rfl | m
      · cases hd with
        | flat _ _ link _ => exact link
        | reclaimCopy _ id get mode sp _ _ _ _ =>
          exact ⟨_, _, _, _, id, get, sp.2.1, sp.1, by rw [mode]; trivial⟩
        | reclaimOwn _ id get mode sp _ _ _ _ =>
          exact ⟨_, _, _, _, id, get, sp.2.1, sp.1, by rw [mode]; trivial⟩
        | _ => trivial
      exact ih tl m

theorem PoolFrame.returns (f : PoolFrame p g h h' P) {vs rs}
    (ret : RetSpec.Satisfies p h log g.pools g.atoms tid frame v rs vs w)
    (fac : Factor w g.globalWorld) :
    RetSpec.Satisfies p h' log g.pools g.atoms tid frame v rs vs w := by
  obtain ⟨j,ext,vals,caps,_,_⟩ := ret
  have framed := f.caps caps fac
  refine ⟨j,ext,?_,framed,fun _ m => CapList_linked framed m,fun _ _ => trivial⟩
  generalize rs.vals = ts at vals ⊢
  induction ts generalizing vs with
  | nil => cases vs <;> exact vals
  | cons ty ts ih =>
    cases vs with
    | nil => cases vals
    | cons z zs => exact ⟨⟨f.value vals.1.1,f.visible vals.1.2⟩,ih vals.2⟩

end Frame

variable {h' : ViewHeap} {P : Loc → Nat → Prop} {tg : ThreadGhost} {tid : Nat}

theorem Factor.trans {u v} (a : Factor u v) (b : Factor v w) : Factor u w := by
  obtain ⟨_,j⟩ := a
  obtain ⟨_,k⟩ := b
  obtain ⟨_,_,eq⟩ := PCM.op_assoc_right j k
  exact ⟨_,eq⟩

private theorem product_append {xs ys z} (hx : worldProduct xs = some w)
    (hy : worldProduct ys = some z) :
    worldProduct (xs ++ ys) = PCM.op w z := by
  induction xs generalizing w with
  | nil => cases hx; rw [List.nil_append,hy]; exact (PCM.op_unit_left _).symm
  | cons a xs ih =>
    rw [worldProduct] at hx
    obtain ⟨_,sub,j⟩ := option_bind_some hx
    rw [List.cons_append,worldProduct,ih sub]
    exact (PCM.op_assoc _ _ _).symm.trans (via j rfl)

private theorem factor_head {xs ys} (hx : worldProduct xs = some w) {z}
    (prod : worldProduct (xs ++ ys) = some z) : Factor w z := by
  cases a : worldProduct ys with
  | some t => exact ⟨t,(product_append hx a).symm.trans prod⟩
  | none =>
    have no : worldProduct (xs ++ ys) = none := by
      clear prod hx
      induction xs with
      | nil => exact a
      | cons x xs ih => rw [List.cons_append,worldProduct,ih]; rfl
    rw [no] at prod; cases prod

private theorem factor_component {α : Type} {xs : List α} {x : α} {f : α → List WorldPerm}
    (mem : x ∈ xs) (prod : worldProduct (xs.flatMap f) = some w)
    {z} (hz : worldProduct (f x) = some z) : Factor z w := by
  induction xs generalizing w with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.flatMap_cons] at prod
    rcases List.mem_cons.mp mem with rfl | m
    · exact factor_head hz prod
    generalize f y = ws at prod
    induction ws generalizing w with
    | nil => exact ih m prod
    | cons hd tl it =>
      rw [List.cons_append,worldProduct] at prod
      obtain ⟨_,p,j⟩ := option_bind_some prod
      exact (it p).trans ⟨hd,(PCM.op_comm ..).trans j⟩

theorem pool_frame (ok : ConcGhost.Valid p types s env g) (f : Patch p g s.heap h' P) :
    PoolFrame p g s.heap h' P := by
  have tab := (ok.heap g.log (packLogExt_refl _) ok.history).loans
  have rwF : ∀ pid pe, g.pools.find? pid = some pe → pe.mode = .rw →
      Factor pe.rwBytes g.globalWorld := by
    intro pid pe get mode
    have mem : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
    obtain ⟨_,_,_,_,eq⟩ := ConcStateWf.pool_disjoint_world ok get mem
    exact ⟨_,eq⟩
  refine ⟨f,rwF,?_,?_,?_⟩
  · intro pid pe get mode alive d mem k lo hi
    have entry := tab.entries _ _ get
    rw [mode] at entry
    have slot := (entry.2.2.2 alive d mem).covered k lo hi
    exact f.slot _ (rwF _ _ get mode) _ _ (.inl (by rw [slot]; rfl))
  · intro pid pe get w mem
    obtain ⟨_,_,_,_,eq⟩ := ConcStateWf.pool_disjoint_world ok get mem
    exact ⟨_,eq⟩
  · intro pid w frozen
    obtain ⟨q,pe,_,total,rest,_,get,_,_,prod,j⟩ := frozen
    have fac := factor_component (f := fun x : Nat × PoolEntry => x.2.worlds)
      ((SortedMap.find?_eq_some_iff_mem ..).mp get) ok.separated.pools prod
    exact Factor.trans ⟨rest,j⟩ (fac.trans ⟨_,(PCM.op_comm ..).trans ok.separated.total⟩)

theorem PoolFrame.loans (f : PoolFrame p g h h' P)
    (le : h.maxView.le h'.maxView) (eq : h'.raw.staticLocs = h.raw.staticLocs)
    (stat : h.raw.staticsOk p = true)
    (old : PoolTableWf p h log g.pools g.atoms g.globalWorld) :
    PoolTableWf p h' log g.pools g.atoms g.globalWorld := by
  refine ⟨old.static,old.staticCap,?_,old.authority,old.destroyed,old.present,old.tickets,?_,?_,?_⟩
  · intro s mem
    obtain ⟨l,get,vis⟩ := old.permanent s mem
    obtain ⟨k,b,_,bl⟩ := Static.block stat mem
    have loc := bl.loc
    rw [get] at loc; cases loc
    refine ⟨l,by rw [eq]; exact get,?_⟩
    intro tid frame
    exact (f.transport.2 _ _ _ (vis tid frame) ⟨_,PCM.op_unit_left _⟩
      (fun i _ _ => f.staticBlock _ _ bl.get bl.static i)).map_R (View.refl _) (fun _ z => f.owned z)
  · intro pid pe get mode
    obtain ⟨view,wr⟩ := old.writes _ _ get mode
    refine ⟨View.trans view le,?_⟩
    intro a d mem l off cov slot
    rw [f.maxTs _ _ (f.slot _ (f.rw _ _ get mode) _ _ (.inl (by rw [slot]; rfl)))]
    exact wr a d mem l off cov slot
  · intro pid pe sync get mode d m
    obtain ⟨view,seen⟩ := old.frozen pid pe sync get mode d m
    have memW : d.world ∈ pe.worlds := by
      rw [PoolEntry.worlds,mode]; exact .tail _ (map_mem.mpr ⟨d,m,rfl⟩)
    exact ⟨View.trans view le,f.bytes (f.ro _ _ get d.world memW) seen⟩
  intro pid pe get
  have entry := old.entries pid pe get
  cases mode : pe.mode <;> rw [mode] at entry
  · refine ⟨entry.1,entry.2.1,entry.2.2.1,?_⟩
    intro a d mem
    have sat := entry.2.2.2 a d mem
    obtain ⟨b,gb,dyn⟩ := sat.block
    obtain ⟨c,hit,e⟩ := f.block _ _ gb
    refine ⟨View.trans sat.view le,⟨c,hit,fun lt => e.static.trans (dyn lt)⟩,sat.copy,sat.covered,?_⟩
    intro tid frame
    exact (f.transport.2 _ _ _ (sat.initialized tid frame) ⟨_,PCM.op_unit_left _⟩
      (f.roots _ _ get mode a d mem)).map_R (View.refl _) (fun _ z => f.owned z)
  · refine ⟨entry.1,entry.2.1,entry.2.2.1,fun d mem => ?_,entry.2.2.2.2⟩
    obtain ⟨lt,view,cov,fc⟩ := entry.2.2.2.1 d mem
    exact ⟨lt,View.trans view le,cov,fc⟩

/-! ## Byte updates

A successful write preserves block geometry, all static images and pointer
resolution. A byte that was defined stays defined even inside the write. -/
section Writes
variable {l off : Nat} {raw raw' : RawHeap} {bs : List UInt8}

def Outside (l off n : Nat) (k j : Nat) := ¬ (l = k ∧ off ≤ j ∧ j < off+n)

structure Changed (l off n : Nat) (b c : AllocBlock) : Prop extends BlockEq b c where
  len : c.bytes.length = b.bytes.length
  staticEq : b.isStatic = true → c = b
  unchanged : ∀ j, Outside l off n b.loc j → c.bytes[j]? = b.bytes[j]?
  init : ∀ j, j < c.bytes.length → b.bytes[j]? ≠ some none → c.bytes[j]? ≠ some none

private theorem patch_changed {b : AllocBlock} (xs : List UInt8)
    (dyn : b.isStatic = false) (fit : off+xs.length ≤ b.bytes.length) :
    Changed b.loc off xs.length b
      {b with bytes := b.bytes.take off ++ (xs.map some ++ b.bytes.drop (off+xs.length))} := by
  let ys := b.bytes.take off ++ (xs.map some ++ b.bytes.drop (off+xs.length))
  have pre := List.length_take_of_le (l := b.bytes) (Nat.le_trans (Nat.le_add_right _ _) fit)
  have miss (j) (out : Outside b.loc off xs.length b.loc j) : ys[j]? = b.bytes[j]? := by
    unfold ys
    by_cases lo : off ≤ j
    · have hi := Nat.le_of_not_lt (fun lt => out ⟨rfl,lo,lt⟩)
      rw [List.getElem?_append_right (pre.symm ▸ lo),pre,List.getElem?_append_right
        (by rw [List.length_map]; exact Nat.le_sub_of_add_le' hi),List.length_map,
        List.getElem?_drop,Nat.sub_sub,Nat.add_sub_of_le hi]
    rw [List.getElem?_append_left (by rw [pre]; exact Nat.lt_of_not_ge lo),
      List.getElem?_take_of_lt (Nat.lt_of_not_ge lo)]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun st => (nomatch st.symm.trans dyn),miss,?_⟩
  · dsimp only
    rw [List.length_append,List.length_append,pre,List.length_map,List.length_drop,
      ← Nat.add_assoc,Nat.add_sub_of_le fit]
  intro j _ old
  change ys[j]? ≠ some none
  by_cases inside : off ≤ j ∧ j < off+xs.length
  · have lt := Nat.sub_lt_left_of_lt_add inside.1 inside.2
    unfold ys
    rw [List.getElem?_append_right (pre.symm ▸ inside.1),pre,
      List.getElem?_append_left (by rw [List.length_map]; exact lt),
      List.getElem?_map,List.getElem?_eq_getElem lt]
    intro bad; cases bad
  rw [miss _ (fun h => inside h.2)]; exact old

def Changes (l off n : Nat) (raw raw' : RawHeap) :=
  raw'.staticLocs = raw.staticLocs ∧ raw'.codeAddrs = raw.codeAddrs ∧
  ListMatches (Changed l off n) raw.blocks raw'.blocks

private theorem same_block {n} (b : AllocBlock) : Changed l off n b b :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ h => h⟩

private def blockAt (xs : List AllocBlock) (k : Loc) := (RawHeap.mk xs 0 [] []).getBlock k

private theorem at_cons (x xs k) :
    blockAt (x::xs) k = if x.loc = k then some x else blockAt xs k := rfl

private theorem replace_blocks {a b : AllocBlock} {n}
    (edit : List AllocBlock → List AllocBlock)
    (step : ∀ c cs, edit (c::cs) = if c.loc = b.loc then b :: cs else c :: edit cs)
    {xs} (get : blockAt xs l = some a) (ok : Changed l off n a b) :
    ListMatches (Changed l off n) xs (edit xs) := by
  have loc : a.loc = l := by
    induction xs with
    | nil => cases get
    | cons c cs ih =>
      rw [at_cons] at get
      split at get
      · cases get; assumption
      exact ih get
  induction xs with
  | nil => cases get
  | cons c cs ih =>
    rw [at_cons] at get
    rw [step,ok.loc,loc]
    split at get
    · rename_i eq
      rw [ite_eq_left eq]; cases get
      refine ⟨ok,?_⟩
      clear ih
      induction cs with
      | nil => trivial
      | cons x xs ih => exact ⟨same_block x,ih⟩
    rename_i ne
    rw [ite_eq_right ne]
    exact ⟨same_block _,ih get⟩

private theorem write_changes (eq : raw.writeBytes l off bs = some raw') :
    Changes l off bs.length raw raw' := by
  unfold RawHeap.writeBytes at eq
  split at eq
  · cases eq
  rename_i a get
  split at eq
  case isFalse => cases eq
  rename_i good
  cases eq
  have loc : a.loc = l := by
    change blockAt raw.blocks l = some a at get
    generalize raw.blocks = xs at get
    induction xs with
    | nil => cases get
    | cons b xs ih =>
      rw [at_cons] at get
      split at get
      · cases get; assumption
      exact ih get
  subst l
  exact ⟨rfl,rfl,replace_blocks _ (by intros; rfl) get
    (patch_changed bs good.2.1 (good.2.2.2.symm ▸ good.2.2.1))⟩

variable {n : Nat}

theorem Changes.block (ch : Changes l off n raw raw') {k b} (get : raw.getBlock k = some b) :
    ∃ c, raw'.getBlock k = some c ∧ Changed l off n b c := by
  have rel := ch.2.2
  change blockAt raw.blocks k = some b at get
  change ∃ c, blockAt raw'.blocks k = some c ∧ _
  generalize raw.blocks = xs at get rel
  generalize raw'.blocks = ys at rel ⊢
  induction xs generalizing ys with
  | nil => cases get
  | cons a xs ih =>
    cases ys with
    | nil => cases rel
    | cons c ys =>
      rw [at_cons] at get
      rw [at_cons,rel.1.loc]
      split at get
      · rename_i eq; cases get; exact ⟨_,ite_eq_left eq,rel.1⟩
      rename_i ne; rw [ite_eq_right ne]; exact ih get ys rel.2

theorem Changes.geometry (ch : Changes l off n raw raw') : Geometry raw raw' := by
  refine ⟨ch.2.1,?_⟩
  intro k b get
  obtain ⟨c,hit,e⟩ := ch.block get
  exact ⟨c,hit,e.toBlockEq⟩

theorem Changes.water (ch : Changes l off n raw raw') :
    Conc.highWater raw' 0 = Conc.highWater raw 0 := by
  have rel := ch.2.2
  unfold Conc.highWater
  generalize raw.blocks = xs at rel ⊢
  generalize raw'.blocks = ys at rel ⊢
  generalize 0 = start
  induction xs generalizing ys start with
  | nil => cases ys <;> first | rfl | cases rel
  | cons x xs ih =>
    cases ys with
    | nil => cases rel
    | cons y ys =>
      rw [List.foldl_cons,List.foldl_cons,rel.1.base,rel.1.size]
      exact ih ys rel.2 _

private theorem Changes.resolve (ch : Changes l off n raw raw') {r loc}
    (eq : Static.resolve ww raw r = some loc) : Static.resolve ww raw' r = some loc := by
  cases r with
  | fnPtr => rw [Static.resolve,ch.2.1]; exact eq
  | staticPtr =>
    obtain ⟨k,get,eq⟩ := option_bind_some eq
    obtain ⟨b,gb,eq⟩ := option_bind_some eq
    obtain ⟨c,gc,e⟩ := ch.block gb
    obtain ⟨_,gd,_⟩ := option_bind_some eq
    have st := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp (guard_ok gd)).1).1).1
    rw [e.staticEq st] at gc
    rw [Static.resolve,ch.1]
    exact via get (via gc eq)

private theorem Changes.reloc (ch : Changes l off n raw raw')
    (run : List UInt8 → List Nat → List StaticReloc → Option (List UInt8))
    (base : ∀ bs used, run bs used [] = some bs)
    (step : ∀ bs used r rs, run bs used (r::rs) = do
      let (o,addr) ← Static.resolve ww raw' r
      guard (o+ww.byteWidth ≤ bs.length && used.all fun k => k+ww.byteWidth ≤ o || o+ww.byteWidth ≤ k)
      run (bs.take o ++ encodeBytesNat ww.byteWidth addr ++ bs.drop (o+ww.byteWidth)) (o::used) rs)
    {xs used rs out} (good : Static.Relocated ww raw xs used rs out) :
    run xs used rs = some out := by
  induction good with
  | nil => exact base _ _
  | cons get bound away _ ih =>
    rw [step]
    apply via (ch.resolve get)
    rename_i bs1 used1 r1 rs1 o addr1 bytes1 rest1
    have val : (used1.all fun k => k+ww.byteWidth ≤ o || o+ww.byteWidth ≤ k) = true := all_true.mpr (fun k m =>
      (Bool.or_eq_true _ _).mpr ((away k m).imp decide_eq_true decide_eq_true))
    dsimp only
    rw [decide_eq_true bound,val]; exact ih

theorem Changes.statics (ch : Changes l off n raw raw') (ok : raw.staticsOk p = true) :
    raw'.staticsOk p = true := by
  obtain ⟨left,_⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp left
  rw [RawHeap.staticsOk,ch.1]
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨len,?_⟩,all_true.mpr ?_⟩
  · have rel := ch.2.2
    generalize raw.blocks = xs at rel all
    generalize raw'.blocks = ys at rel ⊢
    induction xs generalizing ys with
    | nil => cases ys <;> first | rfl | cases rel
    | cons x xs ih =>
      cases ys with
      | nil => cases rel
      | cons y ys =>
        rw [List.all_cons] at all ⊢
        obtain ⟨hd,tl⟩ := (Bool.and_eq_true _ _).mp all
        apply (Bool.and_eq_true _ _).mpr
        exact ⟨by rw [rel.1.static,rel.1.loc]; exact hd,ih tl ys rel.2⟩
  intro s mem
  obtain ⟨k,b,bytes,bl⟩ := Static.block ok mem
  obtain ⟨c,hit,e⟩ := ch.block bl.get
  rw [e.staticEq bl.static] at hit
  apply is_some.mpr
  refine ⟨(),?_⟩
  apply via bl.loc
  apply via hit
  apply via (ch.reloc _ (by intros; rfl) (by intros; rfl) bl.image)
  rw [bl.static,bl.align,bl.size,bl.bytes,nat_beq_self,nat_beq_self,decide_eq_true rfl]; rfl

theorem Changes.heap (ch : Changes l off n raw raw') (ok : HeapSat p raw w)
    (wf : raw'.wellFormed p.wordWidth = true) : HeapSat p raw' w := by
  have own {k j q} (o : raw.ownsByte k j q) : raw'.ownsByte k j q := by
    obtain ⟨b,get,a,lt,st⟩ := o
    obtain ⟨c,hit,e⟩ := ch.block get
    exact ⟨c,hit,e.alive.trans a,e.size.symm ▸ lt,fun h => st (e.static.symm.trans h)⟩
  refine ⟨wf,ch.statics ok.statics,fun k j z => own (ok.slots k j z),?_,?_,
    fun i k j z => own (ok.tickets i k j z), ok.featImm⟩
  · intro k z
    obtain ⟨b,get,a,d,s⟩ := ok.bases k z
    obtain ⟨c,hit,e⟩ := ch.block get
    exact ⟨c,hit,e.alive.trans a,e.static.trans d,e.stack.trans s⟩
  intro k z
  obtain ⟨b,get,a,s⟩ := ok.stacks k z
  obtain ⟨c,hit,e⟩ := ch.block get
  exact ⟨c,hit,e.alive.trans a,e.stack.trans s⟩

private theorem collect_ok (collect : List (Option UInt8) → Option (List UInt8))
    (base : collect [] = some []) (no : ∀ xs, collect (none :: xs) = none)
    (step : ∀ x xs, collect (some x :: xs) = (collect xs).map (x :: ·))
    (xs) : (∃ bs, collect xs = some bs) ↔ none ∉ xs := by
  induction xs with
  | nil => exact ⟨fun _ h => (nomatch h),fun _ => ⟨_,base⟩⟩
  | cons x xs ih =>
    cases x with
    | none =>
      rw [no]
      exact ⟨fun ⟨_,h⟩ => (nomatch h),fun ne => False.elim (ne (.head _))⟩
    | some x =>
      rw [step]
      constructor
      · rintro ⟨_,h⟩ m
        cases e : collect xs <;> rw [e] at h
        · cases h
        exact ih.mp ⟨_,e⟩ ((List.mem_cons.mp m).resolve_left (fun eq => nomatch eq))
      intro ne
      obtain ⟨bs,eq⟩ := ih.mpr (fun m => ne (.tail _ m))
      rw [eq]; exact ⟨_,rfl⟩

theorem Changes.read (ch : Changes l off n raw raw') (geom : raw.wellFormed ww = true)
    (k j size : Nat) (out : Clear (Outside l off n) k j (j+size)) :
    raw'.readBytes k j size = raw.readBytes k j size := by
  cases get : raw.getBlock k with
  | none =>
    have miss : raw'.getBlock k = none := by
      have rel := ch.2.2
      change blockAt raw.blocks k = none at get
      change blockAt raw'.blocks k = none
      generalize raw.blocks = xs at get rel
      generalize raw'.blocks = ys at rel ⊢
      induction xs generalizing ys with
      | nil => cases ys <;> first | rfl | cases rel
      | cons a xs ih =>
        cases ys with
        | nil => rfl
        | cons b ys =>
          rw [at_cons] at get
          rw [at_cons,rel.1.loc]
          split at get
          · cases get
          rename_i ne; rw [ite_eq_right ne]; exact ih get ys rel.2
    rw [RawHeap.readBytes,RawHeap.readBytes,get,miss]
  | some b =>
    obtain ⟨c,hit,e⟩ := ch.block get
    have same : (c.bytes.drop j).take size = (b.bytes.drop j).take size := by
      apply List.ext_getElem?; intro a
      rw [List.getElem?_take,List.getElem?_take,List.getElem?_drop,List.getElem?_drop]
      by_cases lt : a < size
      · have safe := out (j+a) (Nat.le_add_right _ _) (Nat.add_lt_add_left lt _)
        rw [e.unchanged _ (by rw [(block_geometry geom get).1]; exact safe)]
      rw [ite_eq_right lt,ite_eq_right lt]
    rw [RawHeap.readBytes,RawHeap.readBytes,get,hit]
    dsimp only
    rw [e.alive,e.size,e.len,same]

theorem Changes.defined (ch : Changes l off n raw raw') {k j size}
    (read : raw.readBytes k j size = some bs) : ∃ ys, raw'.readBytes k j size = some ys := by
  unfold RawHeap.readBytes at read
  split at read
  · cases read
  rename_i b get
  split at read
  case isFalse => cases read
  rename_i ok
  obtain ⟨c,hit,e⟩ := ch.block get
  rw [RawHeap.readBytes,hit]; dsimp only
  rw [e.alive,e.size,e.len,ite_eq_left ok]
  apply (collect_ok _ rfl (by intros; rfl) (by intros; rfl) _).mpr
  intro mem
  obtain ⟨a,atA⟩ := at_index.mp mem
  rw [List.getElem?_take,List.getElem?_drop] at atA
  split at atA
  case isFalse => cases atA
  rename_i lt
  have inside := List.getElem?_eq_some_iff.mp atA
  apply e.init _ inside.1 _ atA
  intro miss
  apply (collect_ok _ rfl (by intros; rfl) (by intros; rfl) _).mp ⟨_,read⟩
  apply at_index.mpr
  exact ⟨a,by rw [List.getElem?_take,List.getElem?_drop,ite_eq_left lt,miss]⟩

private theorem Changes.filter (ch : Changes l off n raw raw') (z : UInt64) :
    let pred := fun b : AllocBlock =>
      b.alive && b.baseAddr ≤ z.toNat && z.toNat < b.baseAddr + b.size
    ListMatches (Changed l off n) (raw.blocks.filter pred) (raw'.blocks.filter pred) := by
  have rel := ch.2.2
  generalize raw.blocks = xs at rel ⊢
  generalize raw'.blocks = ys at rel ⊢
  dsimp only
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | cases rel
  | cons a xs ih =>
    cases ys with
    | nil => cases rel
    | cons b ys =>
      rw [List.filter_cons,List.filter_cons,rel.1.alive,rel.1.base,rel.1.size]
      split
      · exact ⟨rel.1,ih ys rel.2⟩
      exact ih ys rel.2

private theorem Changes.ptr (ch : Changes l off n raw raw') (z : UInt64) :
    Conc.resolvePtr raw' z = Conc.resolvePtr raw z := by
  have rel := ch.filter z
  dsimp only at rel
  unfold Conc.resolvePtr
  generalize raw.blocks.filter _ = xs at rel ⊢
  generalize raw'.blocks.filter _ = ys at rel ⊢
  cases xs with
  | nil => cases ys <;> first | rfl | cases rel
  | cons a xs =>
    cases ys with
    | nil => cases rel
    | cons b ys =>
      cases xs <;> cases ys <;> first | rfl | cases rel.2 | skip
      dsimp only
      rw [rel.1.loc,rel.1.base]

theorem Changes.decode (ch : Changes l off n raw raw') (rs bs) :
    Conc.decodeSlotBytes ww raw' rs bs = Conc.decodeSlotBytes ww raw rs bs := by
  induction rs generalizing bs with
  | nil => cases bs <;> rfl
  | cons r rs ih =>
    rw [Conc.decodeSlotBytes,Conc.decodeSlotBytes]
    cases hd : decodeWidth ww.intWidth (bs.take ww.byteWidth) with
    | none => rfl
    | some x =>
      dsimp only [Bind.bind,Option.bind]
      cases r <;> dsimp only
      all_goals try rw [ch.ptr]
      all_goals rw [ih]

theorem PoolFrame.encoding (f : PoolFrame p g h h' P) (ch : Changes l off n h.raw h'.raw)
    {t u} (enc : AtomicEncoding p h log g.pools g.atoms m t u) :
    AtomicEncoding p h' log g.pools g.atoms m t u := by
  cases t with
  | scalar | pair128 => exact enc
  | ptr =>
    obtain ⟨k,e,pd,a,r,ty,get,sat,id,ps,disc,rep,sb,vis,ok⟩ := enc
    refine ⟨k,e,pd,a,r,ty,get,f.entry sat,id,ps,disc,rep,f.slots sb,f.owned vis,?_⟩
    intro live
    obtain ⟨read,ptr,values⟩ := ok live
    refine ⟨(ch.decode ..).trans read,?_,fun j v x gt gx => f.visible (values j v x gt gx)⟩
    intro k j mem
    obtain ⟨b,gb,alive,lt⟩ := ptr k j mem
    obtain ⟨c,hit,e⟩ := ch.block gb
    exact ⟨c,hit,e.alive.trans alive,e.size.symm ▸ lt⟩

end Writes

/-! ## Atomic history

`Sent` records the consequences of one successful atomic write. The active
phase at each byte separates the updated object from every other object. -/
section Publish
variable {l off n k : Nat} {b : AtomicObjectEntry} {ph : AtomicPhase}

theorem active_byte (eq : h.phases.lookupObject l off n = some ph)
    {j} (lo : off ≤ j) (hi : j < off+n) : h.phases.active.find? (l,j) = some ph := by
  obtain ⟨_,_,eq⟩ := option_bind_some eq
  obtain ⟨_,_,eq⟩ := option_bind_some eq
  obtain ⟨_,gd,eq⟩ := option_bind_some eq
  cases eq
  have all := all_true.mp (guard_ok gd)
  have atJ := of_decide_eq_true (all (j-off)
    (in_range (Nat.sub_lt_left_of_lt_add lo hi)))
  rw [Nat.add_sub_of_le lo] at atJ
  exact atJ

private theorem atomic_factor {x y : WorldPerm} {d obj key}
    (fac : Factor x y) (eq : y.lookup key = .atomic d obj) :
    x.lookup key = .empty ∨ ∃ e, x.lookup key = .atomic e obj := by
  obtain ⟨z,j⟩ := fac
  have v := SortedFinMap.op_lookup j key
  rw [eq] at v
  cases ex : x.lookup key <;> rw [ex] at v
  · exact Or.inl rfl
  · cases ez : z.lookup key <;> rw [ez] at v <;> cases v
  · obtain ⟨_,bad⟩ := perm_op_share_left v; cases bad
  · obtain ⟨_,e⟩ := perm_op_atomic_left v; cases e; exact .inr ⟨_,rfl⟩
  · cases perm_op_imm_left v

theorem factor_ticket {x y : WorldPerm} (fac : Factor x y) {key}
    (ne : x.lookup key = .uninit) : y.lookup key = .uninit := by
  obtain ⟨z,j⟩ := fac
  have v := SortedFinMap.op_lookup j key
  rw [ne] at v
  cases ez : z.lookup key <;> rw [ez] at v <;> try contradiction
  exact (Option.some.inj v).symm

private theorem access_slot (ok : ConcGhost.Valid p types s env g) {x}
    (act : s.heap.phases.lookupObject l off n = some ph)
    (fac : Factor x g.globalWorld) (j i)
    (read : (x.lookup (.slot j i)).isReadable = true ∨ x.lookup (.slot j i) = .uninit) :
    Outside l off n j i := by
  rintro ⟨rfl,lo,hi⟩
  have heap := ok.heap g.log (packLogExt_refl _) ok.history
  obtain ⟨_,slot⟩ := heap.atomicSlots _ _ _ (active_byte act lo hi)
  rcases atomic_factor fac slot with eq | ⟨_,eq⟩ <;> rw [eq] at read <;>
    rcases read with bad | bad <;> cases bad

private theorem access_ticket (ok : ConcGhost.Valid p types s env g) {x}
    (act : s.heap.phases.lookupObject l off n = some ph)
    (fac : Factor x g.globalWorld) (pid pe) (get : g.pools.find? pid = some pe)
    (mode : pe.mode = .rw) (j i) (perm : x.lookup (.reclaim pid j i) = .uninit) :
    Outside l off n j i := by
  have tab := (ok.heap g.log (packLogExt_refl _) ok.history).loans
  have tickets := tab.tickets _ _ get
  rw [PoolEntry.Tickets,mode] at tickets
  have entry := tickets.2 j i
  rw [factor_ticket fac perm] at entry
  split at entry
  · cases entry
  rename_i ne
  obtain ⟨_,_,_,full⟩ := tickets.1 _ ne
  have mem : pe.rwBytes ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
  obtain ⟨_,_,_,_,eq⟩ := ConcStateWf.pool_disjoint_world ok get mem
  exact access_slot ok act ⟨_,eq⟩ j i (.inl (by rw [full]; rfl))

private theorem access_roTicket (ok : ConcGhost.Valid p types s env g) {x}
    (act : s.heap.phases.lookupObject l off n = some ph)
    (fac : Factor x g.globalWorld) (pid pe sync) (get : g.pools.find? pid = some pe)
    (mode : pe.mode = .ro sync) (j i) (perm : (x.lookup (.reclaim pid j i)).isReadable = true) :
    Outside l off n j i := by
  have tab := (ok.heap g.log (packLogExt_refl _) ok.history).loans
  have tickets := tab.tickets _ _ get
  rw [PoolEntry.Tickets,mode] at tickets
  obtain ⟨rest,op⟩ := fac
  have lk := SortedFinMap.lookup_merge? op (.reclaim pid j i)
  have rd : (g.globalWorld.lookup (.reclaim pid j i)).isReadable = true := by
    cases ha : x.lookup (.reclaim pid j i) <;> rw [ha] at perm lk <;> try cases perm
    · cases hb : rest.lookup (.reclaim pid j i) <;> rw [hb] at lk <;> try cases lk
      · have h := Option.some.inj lk; rw [← h]; rfl
      · rename_i p1 p2
        change (p1.add? p2).map Perm.share = _ at lk
        cases hadd : p1.add? p2 with
        | none => rw [hadd] at lk; cases lk
        | some s => rw [hadd] at lk; have h := Option.some.inj lk; rw [← h]; rfl
    · cases hb : rest.lookup (.reclaim pid j i) <;> rw [hb] at lk <;> try cases lk
      · have h := Option.some.inj lk; rw [← h]; rfl
      · have h := Option.some.inj lk; rw [← h]; rfl
  rw [tickets.2 j i] at rd
  have mem : pe.roOuter ∈ pe.worlds := by rw [PoolEntry.worlds,mode]; exact .head _
  obtain ⟨_,_,_,_,eq⟩ := ConcStateWf.pool_disjoint_world ok get mem
  exact access_slot ok act ⟨_,eq⟩ j i (.inl rd)

structure Sent (ww : WordWidth) (h h' : ViewHeap) (m : MemMsg) : Prop where
  write : h.raw.writeBytes m.loc m.off m.bytes = some h'.raw
  msgs : h'.msgs = m :: h.msgs
  phases : h'.phases = h.phases
  phase : ∃ ph, h.phases.lookupObject m.loc m.off m.bytes.length = some ph ∧ ph.phaseId = m.phaseId
  time : m.ts = h.maxTsRange m.loc m.off m.bytes.length + 1
  atomic : m.isAtomic = true
  consistent : h'.Consistent ww
  fence : h.scFenceView.le h.maxView → h'.scFenceView.le h'.maxView
  sc : h.scLoc.le h.maxView → h'.scLoc.le h'.maxView
  init : h'.sliceInit = h.sliceInit
  origins : h'.fieldOrigins = h.fieldOrigins

private theorem map_some {α β : Type} {x : Option α} {f : α → β} {v}
    (eq : x.map f = some v) : ∃ a, x = some a ∧ f a = v := by
  cases x with
  | none => cases eq
  | some a => exact ⟨a,rfl,Option.some.inj eq⟩

theorem sent {bs : List UInt8} {pos : 0 < bs.length} {v sc}
    (ok : h.Consistent ww) (eq : h.writeAtomic tid l off bs pos k v sc = some (h',m)) :
    Sent ww h h' m ∧ m.relView = v ∧ m.matchesObject l off bs.length k = true := by
  have cons := ViewHeap.writeAtomic_consistent ok eq
  have wr := ViewHeap.projectRawHeap_writeAtomic eq
  unfold ViewHeap.writeAtomic at eq
  split at eq
  case isFalse => cases eq
  rename_i ph
  obtain ⟨a,get,e⟩ := map_some ph
  obtain ⟨r,_,e'⟩ := map_some eq
  cases e'
  refine ⟨⟨wr,rfl,rfl,⟨a,get,e⟩,rfl,rfl,cons,?_,?_,rfl,rfl⟩,rfl,?_⟩
  · intro le
    cases sc
    · exact View.trans le (View.left _ _)
    · exact join_mono le (View.refl _)
  · intro le
    cases sc
    · exact View.trans le (View.left _ _)
    · exact join_mono le (View.refl _)
  exact (Bool.and_eq_true _ _).mpr ⟨rfl,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩

theorem Sent.max (snt : Sent ww h h' m) : h'.maxView = h.maxView.join m.stamp := by
  rw [ViewHeap.maxView,snt.msgs]; rfl

theorem Sent.inc (snt : Sent ww h h' m) : h.maxView.le h'.maxView := by
  rw [snt.max]; exact View.left _ _

theorem Sent.out (snt : Sent ww h h' m) {j i}
    (safe : Outside m.loc m.off m.bytes.length j i) : h'.maxTs j i = h.maxTs j i := by
  rw [ViewHeap.maxTs,snt.max,View.get_join,MemMsg.stamp,View.get_range_out, Nat.max_eq_left (Nat.zero_le _)]
  · rfl
  intro k lo hi eq
  cases eq; exact safe ⟨rfl,lo,hi⟩

theorem Sent.frame (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (sc : schemaOK env = true) (snt : Sent p.wordWidth s.heap h' m) :
    PoolFrame p g s.heap h' (Outside m.loc m.off m.bytes.length) := by
  obtain ⟨ph,look,_⟩ := snt.phase
  have ch := write_changes snt.write
  have heap := ok.heap g.log (packLogExt_refl _) ok.history
  refine pool_frame ok ⟨ch.geometry,snt.consistent,fun _ _ => snt.out,
    ch.read heap.consistent.geometry,fun _ _ _ _ => ch.defined,?_,
    fun _ fac => access_slot ok look fac,fun _ fac => access_ticket ok look fac,
    fun _ fac => access_roTicket ok look fac,
    fun pid pe sync get mode elems sub disj inner prod =>
      ConcStateWf.pool_roOwned_subset_factor ok get mode sub disj prod,?_⟩
  · intro j b get st i eq
    have same := eq.1
    rw [← same] at get
    have wr := snt.write
    rw [RawHeap.writeBytes,get] at wr
    dsimp only at wr
    split at wr
    · rename_i good; cases st.symm.trans good.2.1
    cases wr
  intro k cl decl
  exact ⟨env,idx,Static.layout_of_get idx sc ((index_layouts idx _).trans decl)⟩

theorem range_congr {u v : View}
    (eq : ∀ i, off ≤ i → i < off+n → u.get (l,i) = v.get (l,i)) :
    u.maxRange l off n = v.maxRange l off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [View.maxRange,View.maxRange,eq off (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))]
    rw [ih (off := off+1)]
    intro i lo hi
    exact eq i (Nat.le_of_succ_le lo) (by rw [Nat.add_right_comm] at hi; exact hi)

private theorem range_ge (u : View) {i} (lo : off ≤ i) (hi : i < off+n) :
    u.get (l,i) ≤ u.maxRange l off n := by
  induction n generalizing off with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    rw [View.maxRange]
    by_cases eq : off = i
    · subst i; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (off := off+1) (Nat.lt_of_le_of_ne lo eq)
      (by rw [Nat.add_right_comm]; exact hi)) (Nat.le_max_right _ _)

private theorem range_le {u : View} {z} (le : ∀ i, off ≤ i → i < off+n → u.get (l,i) ≤ z) :
    u.maxRange l off n ≤ z := by
  induction n generalizing off with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [View.maxRange]
    exact Nat.max_le.mpr ⟨le off (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)),
      ih (fun i a b => le i (Nat.le_of_succ_le a) (by rw [Nat.add_right_comm] at b; exact b))⟩

theorem Sent.latest (snt : Sent ww h h' m) :
    m.ts = h'.maxTsRange m.loc m.off m.bytes.length := by
  rw [ViewHeap.maxTsRange,snt.max]
  apply Nat.le_antisymm
  · have le := range_bound (h.maxView.join m.stamp) m.loc m.off m.nonempty
    rw [View.get_join,MemMsg.stamp,View.get_range_in (Nat.le_refl _)
      (Nat.lt_add_of_pos_right m.nonempty)] at le
    exact Nat.le_trans (Nat.le_max_right _ _) le
  apply range_le
  intro i lo hi
  rw [View.get_join,MemMsg.stamp,View.get_range_in lo hi]
  apply Nat.max_le.mpr
  exact ⟨Nat.le_trans (range_ge _ lo hi) (snt.time.symm ▸ Nat.le_succ _),Nat.le_refl _⟩

theorem Sent.table (snt : Sent p.wordWidth h h' m) (f : PoolFrame p g h h' (Outside m.loc m.off m.bytes.length))
    (old : AtomicTableWf p h log g.pools g.atoms) (get : g.atoms.find? k = some b)
    (obj : m.matchesObject b.loc b.phase.off b.phase.width k = true)
    (rel : m.relView.le h.maxView) (enc : AtomicEncoding p h log g.pools g.atoms m b.ty b.elem) :
    AtomicTableWf p h' log g.pools g.atoms := by
  have ch := write_changes snt.write
  obtain ⟨loc,off,len,id⟩ := match_info obj
  obtain ⟨phase,_,_,look⟩ := old.objects k b get
  have first := active_byte look (Nat.le_refl _)
    (Nat.lt_add_of_pos_right (len ▸ m.nonempty))
  have sub (x) (hx : x ∈ h'.msgs) : x = m ∨ x ∈ h.msgs := by
    rw [snt.msgs] at hx; exact List.mem_cons.mp hx
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx a
    rw [snt.phases]
    rcases sub x hx with rfl | mem
    · rw [id,← phase]; exact old.activeGen _ _ _ first
    exact old.generation _ mem a
  · rw [snt.phases]; exact old.activeGen
  · rw [snt.phases]; exact old.active
  · rw [snt.phases]; exact old.objects
  · intro j a ga
    by_cases eq : k = j
    · subst j; rw [get] at ga; cases ga
      exact ⟨m,by rw [snt.msgs]; exact .head _,obj,
        by rw [← loc,← off,← len]; exact snt.latest,
        by rw [← loc,← off,← len]; exact RawHeap.readBytes_writeBytes snt.write⟩
    obtain ⟨aid,_,_,alook⟩ := old.objects j a ga
    have safe : Clear (Outside m.loc m.off m.bytes.length) a.loc a.phase.off
        (a.phase.off + a.phase.width) := by
      intro i lo hi bad
      have other := active_byte alook lo hi
      rw [loc,off,len] at bad
      rw [← bad.1,active_byte look bad.2.1 bad.2.2] at other
      exact eq (phase.symm.trans ((congrArg AtomicPhase.phaseId (Option.some.inj other)).trans aid))
    obtain ⟨x,mem,obj',ts,read⟩ := old.latest j a ga
    refine ⟨x,by rw [snt.msgs]; exact .tail _ mem,obj',?_,(f.read _ _ _ safe).trans read⟩
    exact ts.trans (range_congr (fun _ lo hi => (snt.out (safe _ lo hi)).symm))
  · intro j a ga x hx atom kid
    rcases sub x hx with rfl | mem
    · rw [← kid,id,get] at ga; cases ga; exact ⟨loc,off,len⟩
    exact old.shape j a ga x mem atom kid
  intro j a ga x hx ok
  rcases sub x hx with rfl | mem
  · have kid := (match_info ok).2.2.2
    rw [← kid,id,get] at ga; cases ga
    exact ⟨len,View.trans rel snt.inc,f.encoding ch enc⟩
  obtain ⟨size,v,valid⟩ := old.messages j a ga x mem ok
  exact ⟨size,View.trans v snt.inc,f.encoding ch valid⟩

end Publish

/-! ## Transport of activations, saved frames and child results -/
section Commit
variable {s' : ConcState} {u : ThreadState} {i : Inst} {ft : FuncTypes}

theorem cap_mem {c k} (cap : x.cap k = some c) : c ∈ x.liveCaps.map Prod.snd :=
  map_mem.mpr ⟨(k,c),Ctx.mem_liveCaps.mpr cap,rfl⟩

theorem Factor.frame {fs total} (fac : Factor w total)
    (prod : worldProduct fs = some w) {z} (m : z ∈ fs) : Factor z total := by
  induction fs generalizing w with
  | nil => cases m
  | cons a fs ih =>
    rw [worldProduct] at prod
    obtain ⟨_,tail,j⟩ := option_bind_some prod
    rcases List.mem_cons.mp m with rfl | m
    · exact (fac.parts j).1
    exact ih (fac.parts j).2 tail m

theorem PoolFrame.activation (f : PoolFrame p g h h' P)
    {frame fid regs v v' eff eff' stk}
    (act : ActivationWf p types h log g.pools g.atoms tid frame fid regs v eff stk a)
    (fac : Factor a.frameWorld g.globalWorld)
    (le : v.le v') (more : ∀ r, (eff r).le (eff' r)) :
    ActivationWf p types h' log g.pools g.atoms tid frame fid regs v' eff' stk a := by
  have caps := f.caps (act.resources.map_R le (fun _ z => z.mono le)) fac
  refine ⟨act.func,act.agreement,act.context,act.valsClosed,act.capsClosed,act.realizes,?_,
    caps,fun _ _ get => CapList_linked caps (cap_mem get),act.stack⟩
  intro r v get
  obtain ⟨z,reg,sat,vis⟩ := act.regsSat _ _ get
  exact ⟨z,reg,f.value sat,f.visible (vis.mono le (more r))⟩

theorem PoolFrame.saved (f : PoolFrame p g h h' P) {fs gs}
    (same : u.tid = t.tid) (cur : t.curView.le u.curView) (acq : t.acqView.le u.acqView)
    (old : ListMatches (FrameWf p types env h log g.pools g.atoms t) fs gs)
    (fac : ∀ a ∈ gs, Factor a.frameWorld g.globalWorld) :
    ListMatches (FrameWf p types env h' log g.pools g.atoms u) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact old
  | cons a fs ih =>
    cases gs with
    | nil => cases old
    | cons b gs =>
      have wf := old.1
      have fb := fac _ (.head _)
      refine ⟨⟨?_,wf.control,(f.bytes fb wf.readable).mono f.consistent cur,
        View.trans wf.acquired acq,wf.resumedLink,wf.verified⟩,ih old.2 (fun _ m => fac _ (.tail _ m))⟩
      rw [same]
      exact f.activation wf.saved fb cur (fun _ => join_mono cur (View.refl _))

theorem at_thread (ok : ConcGhost.Valid p types s env g) (ht : s.threads.find? tid = some t)
    (le : PackLogExt g.log log) :
    ∃ a, g.threads.find? tid = some a ∧ t.tid = tid ∧ tid < s.nextTid ∧
      ThreadWf p types env s log g.pools g.atoms t a ∧
      (t.completed = none → HandleMatches env s g.threads a.toActivation ∧
        ∀ b ∈ a.saved, HandleMatches env s g.threads b.toActivation) := by
  have rel := ok.threads log le tid
  unfold ConcGhost.ThreadAt at rel
  rw [ht] at rel
  cases a : g.threads.find? tid <;> rw [a] at rel
  · cases rel
  cases rel with
  | some pr => exact ⟨_,rfl,pr⟩

theorem thread_fac (ok : ConcGhost.Valid p types s env g) (get : g.threads.find? tid = some tg) :
    Factor tg.threadWorld g.globalWorld := by
  obtain ⟨_,_,_,_,eq⟩ := ConcStateWf.thread_disjoint_world ok get
  exact ⟨_,eq⟩

def replaceGhost (g : ConcGhost) (tid : Nat) (y : Ctx) (i : Inst) :=
  {g with threads := g.threads.mapWithKey fun k (a : ThreadGhost) =>
    if k = tid then {a with ctx := y, inst := i} else a}

theorem replace_find (g : ConcGhost) (tid : Nat) (y : Ctx) (i : Inst) (k) :
    (replaceGhost g tid y i).threads.find? k =
      (g.threads.find? k).map fun a => if k = tid then {a with ctx := y, inst := i} else a :=
  by unfold replaceGhost; dsimp only; rw [SortedMap.find?_mapWithKey]

theorem replace_sep (sep : g.Separated) (tid y i) : (replaceGhost g tid y i).Separated := by
  refine ⟨?_,sep.pools,sep.total⟩
  have eq : (replaceGhost g tid y i).Components = g.Components := by
    unfold ConcGhost.Components replaceGhost
    dsimp only [SortedMap.mapWithKey]
    generalize g.threads.entries = xs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [SortedMap.mapWithKeyList,List.map_cons,List.map_cons,ih]
      dsimp only; split <;> rfl
  rw [eq]; exact sep.threads

private theorem ret_fac (ok : ConcGhost.Valid p types s env g)
    (get : s.threads.find? tid = some t) (ga : g.threads.find? tid = some tg)
    (joined : t.joined = false) {vs} (done : t.completed = some vs) :
    Factor tg.retWorld g.globalWorld := by
  obtain ⟨_,hit,_,_,wf,_⟩ := at_thread ok get (packLogExt_refl _)
  rw [ga] at hit; cases hit
  have body := wf.body
  rw [ThreadBodyWf,done] at body
  have ret := body.2.2.2
  rw [joined] at ret
  rw [← ret.1]
  exact thread_fac ok ga

def install (s : ConcState) (h : ViewHeap) (k : Nat) (u : ThreadState) :=
  {s with heap := h, threads := s.threads.insert k u}

private theorem replaceHandles (join : u.joined = false)
    (y i) (old : HandleMatches env s g.threads a) :
    HandleMatches env (install s h' tid u) (replaceGhost g tid y i).threads a := by
  intro k v fn σ cap
  obtain ⟨j,b,ag,sig,id,get,ga,openJ,child,ret⟩ := old k v fn σ cap
  by_cases eq : j = tid
  · subst j
    refine ⟨tid,u,{ag with ctx := y,inst := i},sig,id,SortedMap.find?_insert_same ..,?_,
      join,child,ret⟩
    rw [replace_find,ga,Option.map_some,ite_eq_left rfl]
  refine ⟨j,b,ag,sig,id,(SortedMap.find?_insert_ne _ _ eq).trans get,?_,openJ,child,ret⟩
  rw [replace_find,ga,Option.map_some,ite_eq_right eq]

private theorem PoolFrame.peer_thread (f : PoolFrame p g s.heap h' P)
    (ok : ConcGhost.Valid p types s env g) (inc : s.heap.maxView.le h'.maxView)
    {k b ag} (get : s.threads.find? k = some b) (ga : g.threads.find? k = some ag)
    (wf : ThreadWf p types env s log g.pools g.atoms b ag) :
    ThreadWf p types env (install s h' tid u) log g.pools g.atoms b ag := by
  have fac := thread_fac ok ga
  refine ⟨⟨wf.views.release,wf.views.current,View.trans wf.views.acquire inc,
    f.bytes fac wf.views.readable⟩,wf.used,?_⟩
  have body := wf.body
  unfold ThreadBodyWf at body ⊢
  cases done : b.completed <;> rw [done] at body
  · obtain ⟨openJ,act,verified,ctrl,saved,ret,prod⟩ := body
    refine ⟨openJ,f.activation act (fac.frame prod (.head _)) (View.refl _) (fun _ => View.refl _),
      verified,ctrl,f.saved rfl (View.refl _) (View.refl _) saved ?_,ret,prod⟩
    exact fun z mem => fac.frame prod (.tail _ (map_mem.mpr ⟨z,mem,rfl⟩))
  obtain ⟨fs,stk,gs,res⟩ := body
  refine ⟨fs,stk,gs,?_⟩
  cases join : b.joined <;> rw [join] at res
  · exact ⟨res.1,f.returns res.2 (ret_fac ok get ga join done)⟩
  exact res

end Commit

/-! ## Pointer messages

`TargetLive` follows the target of the physical slot. Induction over the
representation table tracks that target through nested pack slots and
niches. This also covers a static target with unused pool parameters. -/
section Pointer
variable {e : PackEntry} {pd : PackDecl} {arm : PackArm} {i : Inst} {v : View}

private theorem dom_live (ok : ConcGhost.Valid p types s env g) {x y}
    (dom : PoolDominates g.pools x y) (lv : PoolLive g.pools x) : PoolLive g.pools y := by
  induction dom with
  | refl => exact lv
  | static => exact .inl rfl
  | trans _ _ ih it => exact it (ih lv)
  | @frozen pid inner pe sync get mode mem =>
    have tab := (ok.heap g.log (packLogExt_refl _) ok.history).loans
    have alive : pe.alive = true := by
      rcases lv with rfl | ⟨_,hit,a⟩
      · rw [tab.static] at get; cases get
      rw [get] at hit; cases hit; exact a
    have data := tab.entries _ _ get
    rw [mode] at data
    obtain ⟨loan,m,read⟩ := data.2.2.2.2 alive inner mem
    have member : loan.world ∈ pe.worlds := by
      rw [PoolEntry.worlds,mode]; exact .tail _ (map_mem.mpr ⟨loan,m,rfl⟩)
    obtain ⟨_,rest,_,_,eq⟩ := ConcStateWf.pool_disjoint_world ok get member
    apply tab.authority
    intro bad
    have op := SortedFinMap.op_lookup eq (.poolCap inner)
    rw [bad] at op
    cases q : loan.world.lookup (.poolCap inner) <;> rw [q] at read op <;> try cases read
    · obtain ⟨_,bad⟩ := perm_op_share_left op; cases bad
    · cases perm_op_imm_left op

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

def TargetLive (pools : PoolTable) (ps : List Nat) : Option DeclPool → Prop
  | none => False
  | some .static => True
  | some (.param j) => ∃ q, ps[j]? = some q ∧ PoolLive pools q

private theorem target_mono (ok : ConcGhost.Valid p types s env g) {qs es t}
    (dom : DomPools g.pools qs es) (lv : TargetLive g.pools qs t) : TargetLive g.pools es t := by
  cases t with
  | none => cases lv
  | some t =>
    cases t with
    | static => trivial
    | param j =>
      obtain ⟨q,get,live⟩ := lv
      induction qs generalizing es j with
      | nil => cases get
      | cons a qs ih =>
        cases es with
        | nil => cases dom
        | cons b es =>
          cases j with
          | zero => cases get; exact ⟨_,rfl,dom_live ok dom.1 live⟩
          | succ j => exact ih dom.2 j get

private theorem pool_live {copy pr sl}
    (eq : poolSlot copy pr = some sl) (lv : TargetLive pools e.pools sl.target) :
    sl.rep = .ptr ∧ ∃ q, e.armInst.poolId (e.ref pr) = some q ∧ PoolLive pools q := by
  cases pr <;> cases copy <;> cases eq <;> try exact ⟨rfl,0,rfl,.inl rfl⟩
  obtain ⟨q,get,live⟩ := lv
  exact ⟨rfl,q,pool_at e get,live⟩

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
  obtain ⟨x,sx⟩ := payload_mem vs (map_mem.mpr ⟨v,m,rfl⟩)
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
    (lv : TargetLive pools e.pools z.target) :
    z.target = y.target ∧ ∀ a, x = some a → z.target = a.target := by
  unfold joinSlot at run
  split at run
  · obtain ⟨_,gd,r⟩ := option_bind_some run
    cases x with
    | some => cases guard_ok gd
    | none =>
      cases null <;> obtain ⟨_,_,eq⟩ := option_bind_some r <;> cases eq
      · cases lv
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
      case word.word => cases run; cases lv
      all_goals
        obtain ⟨_,gd,eq⟩ := option_bind_some run
        cases eq
        have h := of_decide_eq_true (guard_ok gd)
        refine ⟨?_,fun a ha => ?_⟩
        · first | rfl | exact h
        cases ha
        first | rfl | exact h.1.symm

private theorem target_slot {known sl z} {j : Nat} (run : storage pd known = some z)
    (mem : arm ∈ pd.arms) (get : z[j]? = some sl)
    (lv : TargetLive pools e.pools sl.target) {ty} (gt : arm.valTypes[j]? = some ty) :
    ∃ src, slot known pd.isCopy arm ty = some src ∧ TargetLive pools e.pools src.target := by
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
      exact ⟨_,ok,lv⟩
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
    have both := target_join ok lv
    rw [ha] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨u,gu,yes⟩ := (mapM_inv mx).2 _ _ gt
      exact ⟨u,yes,both.2 u gu ▸ lv⟩
    cases mem with
    | tail _ bad => cases bad
    | head =>
      obtain ⟨u,gu,yes⟩ := (mapM_inv my).2 _ _ gt
      rw [gy] at gu; cases gu
      exact ⟨_,yes,both.1 ▸ lv⟩

def PtrRep (rep : SlotRep) := rep = .ptr ∨ rep = .optPtr

def PtrSlot (raw : RawHeap) (rep : SlotRep) (z : RawVal) :=
  (rep = .optPtr ∧ z = .word 0) ∨ ∃ l off b, z = .ptr l off ∧
    raw.getBlock l = some b ∧ b.alive = true ∧ off < b.size

def SafeRows (p : Prog) (g : ConcGhost) (h : ViewHeap) (rows : Reps) :=
  ∀ log v e, OwnedEntry p h g.pools g.atoms log v e → ∀ row, rows.get e.pid = some row →
    ∀ (j : Nat) sl z, row[j]? = some sl → e.slotVals[j]? = some z →
      TargetLive g.pools e.pools sl.target → PtrRep sl.rep → PtrSlot h.raw sl.rep z

private theorem slot_safe (ok : ConcGhost.Valid p types s env g) {rows sl ty z}
    (ih : SafeRows p g s.heap rows)
    (sat : ConcEntrySat p s.heap.raw g.pools log e pd arm)
    (run : slot rows pd.isCopy arm ty = some sl) (lv : TargetLive g.pools e.pools sl.target)
    (pr : PtrRep sl.rep)
    (val : ConcValSat p s.heap.raw g.pools log e.armInst (ty.mapPool e.ref) z)
    (vis : ValVisible p s.heap g.pools g.atoms log e.armInst v v (ty.mapPool e.ref) z) :
    PtrSlot s.heap.raw sl.rep z := by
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
        obtain ⟨_,q,id,live⟩ := pool_live run lv
        cases z <;> try exact False.elim val
        obtain ⟨_,_,_,_,_,_,low,high,_⟩ := val
        have lt := strict sat (by assumption) low high
        obtain ⟨_,_,_,get,_,hi,_,back⟩ := vis
        rw [id] at get; cases get
        rw [high] at hi; cases hi
        obtain ⟨b,gb,alive,_,bound,_⟩ := (back live).block
        exact .inr ⟨_,_,b,rfl,gb,alive lt,Nat.lt_of_lt_of_le lt bound⟩
  case closure r sid idx xs =>
    rw [slot] at run
    obtain ⟨_,q,id,live⟩ := pool_live run lv
    cases z <;> try exact False.elim val
    obtain ⟨_,_,_,cl,_,_,_,_,_,_,_,_,_,_,_,get,spec,_,_,back⟩ := vis
    rw [id] at get; cases get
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
      obtain ⟨_,pid,atPid,live⟩ := pool_live gs lv
      rw [listGet_eq] at gref
      have mg : (ps.map e.ref)[j']? = some (e.ref ref) := by
        rw [List.getElem?_map,gref]; rfl
      obtain ⟨_,get,hit⟩ := (mapM_inv mp).2 _ _ mg
      rw [atPid] at hit; cases hit
      apply ih _ _ _ own _ gr _ _ _ ga atSlot _ pr
      rw [target]
      exact target_mono ok dom.toDom ⟨_,get,live⟩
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

private theorem safe_rows (ok : ConcGhost.Valid p types s env g) (idx : index p = some env) :
    SafeRows p g s.heap env.reps := by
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
      obtain ⟨src,run',live⟩ := target_slot run mem gs lv gt
      have val := payload_at (val := ty.mapPool e.ref) pl gz (by rw [List.getElem?_map,gt]; rfl)
      have vis := owned_values own sat ((listGet_eq ..).trans gt) ((listGet_eq ..).trans gz)
      have fits := (storage_sound run).fits arm mem j sl.rep (by rw [List.getElem?_map,gs]; rfl)
      rw [SlotFits,gt] at fits
      obtain ⟨_,eq,wid⟩ := fits
      rw [run'] at eq; cases eq
      rcases wid with eq|⟨_,wd⟩|⟨ptr,opt⟩
      · rw [← eq] at pr ⊢; exact slot_safe ok ih sat run' live pr (val.mono_log ext) vis
      · rw [wd] at pr; rcases pr with bad | bad <;> cases bad
      rcases slot_safe ok ih sat run' live (.inl ptr) (val.mono_log ext) vis with null | non
      · cases ptr.symm.trans null.1
      exact .inr non
  rw [Table.get_put_ne _ _ eq] at gr
  exact ih _ _ _ own _ gr j sl z gs gz lv pr

private def containsAddr (n : Nat) (b : AllocBlock) :=
  b.alive && b.baseAddr ≤ n && n < b.baseAddr + b.size

private theorem unique_block {raw : RawHeap} {l b n}
    (wf : raw.wellFormed ww = true) (get : raw.getBlock l = some b)
    (yes : containsAddr n b = true) : raw.blocks.filter (containsAddr n) = [b] := by
  obtain ⟨xs,k,st,code⟩ := raw
  induction xs with
  | nil => cases get
  | cons a xs ih =>
    let tail := RawHeap.mk xs k st code
    change (_ && (xs.all fun c => c.loc != a.loc && (!c.alive || !a.alive ||
        c.baseAddr+c.size ≤ a.baseAddr || a.baseAddr+a.size ≤ c.baseAddr)) &&
      tail.wellFormed ww) = true at wf
    obtain ⟨first,good⟩ := (Bool.and_eq_true _ _).mp wf
    have dis (c : AllocBlock) (mem : c ∈ xs)
        (ca : containsAddr n a = true) (cc : containsAddr n c = true) : False := by
      have sep := ((Bool.and_eq_true _ _).mp (all_true.mp
        ((Bool.and_eq_true _ _).mp first).2 c mem)).2
      obtain ⟨⟨aa,al⟩,ah⟩ := (show (a.alive = true ∧ a.baseAddr ≤ n) ∧ n < a.baseAddr + a.size from
        by simpa only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] using ca)
      obtain ⟨⟨ac,cl⟩,ch⟩ := (show (c.alive = true ∧ c.baseAddr ≤ n) ∧ n < c.baseAddr + c.size from
        by simpa only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] using cc)
      rw [aa,ac] at sep
      rcases (Bool.or_eq_true _ _).mp sep with le | le
      · exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true le) al) ch
      exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true le) cl) ah
    change (if a.loc = l then some a else tail.getBlock l) = some b at get
    change (a::xs).filter _ = _
    rw [List.filter_cons]
    split at get
    · cases get
      rw [ite_eq_left yes,filter_nil (fun z hz => dis z hz yes)]
    have eq := ih good get
    have mem : b ∈ xs := (List.mem_filter.mp (eq.symm ▸ (List.Mem.head [] : b ∈ [b]))).1
    rw [ite_eq_right (fun ha => dis _ mem ha yes),eq]

private theorem round_trip {raw : RawHeap} {rep z}
    (wf : raw.wellFormed ww = true) (pr : PtrRep rep) (slot : PtrSlot raw rep z) :
    ∃ bs, raw.slotBytes ww [rep] [z] = some bs ∧ bs.length = ww.byteWidth ∧
      Conc.decodeSlotBytes ww raw [rep] bs = some [z] := by
  have one {w : UInt64} (write : raw.slotWord ww rep z = some w)
      (read : (match rep with
        | .word nz => if nz && w.toNat == 0 then none else some (RawVal.word w)
        | .ptr => Conc.resolvePtr raw w
        | .optPtr => if w.toNat == 0 then some (.word 0) else Conc.resolvePtr raw w) = some z) :
      ∃ bs, raw.slotBytes ww [rep] [z] = some bs ∧ bs.length = ww.byteWidth ∧
        Conc.decodeSlotBytes ww raw [rep] bs = some [z] := by
    have len : (encodeWidth ww.intWidth w).length = ww.byteWidth := encodeWidth_length ..
    refine ⟨encodeWidth ww.intWidth w,?_,len,?_⟩
    · rw [RawHeap.slotBytes]
      apply via write
      apply via (rfl : raw.slotBytes ww [] [] = some [])
      rw [List.append_nil]; rfl
    rw [Conc.decodeSlotBytes,List.take_of_length_le (Nat.le_of_eq len)]
    apply via (show decodeWidth ww.intWidth (encodeWidth ww.intWidth w) = some w by
      rw [decodeWidth_encodeWidth,WordWidth.trunc64_word (RawHeap.slotWord_bound write)])
    cases rep
    · rcases pr with bad|bad <;> cases bad
    · apply via read
      apply via _ rfl
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq len)]; rfl
    dsimp only at read ⊢
    split <;> rename_i eq
    · rw [ite_eq_left eq] at read
      cases read
      apply via (rfl : some (RawVal.word 0) = _)
      apply via _ rfl
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq len)]; rfl
    rw [ite_eq_right eq] at read
    apply via read
    apply via _ rfl
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq len)]; rfl
  rcases slot with ⟨rfl,rfl⟩ | ⟨l,off,b,rfl,get,alive,lt⟩
  · exact one (w := 0) rfl rfl
  obtain ⟨id,pos,bound,_⟩ := block_geometry wf get
  have hi := Nat.add_lt_add_left lt b.baseAddr
  have small := Nat.lt_trans hi bound
  let w := UInt64.ofNat (b.baseAddr+off)
  have num : w.toNat = b.baseAddr+off := uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le small ww.maxAddr_le_u64)
  have ptr : raw.ptrWord ww l off = some w := by
    unfold RawHeap.ptrWord
    apply via get
    rw [decide_eq_true lt,decide_eq_true pos,decide_eq_true small]; rfl
  have resolve : Conc.resolvePtr raw w = some (.ptr l off) := by
    have yes : containsAddr w.toNat b = true := by
      rw [containsAddr,num,alive,decide_eq_true hi,decide_eq_true (Nat.le_add_right _ _)]; rfl
    unfold Conc.resolvePtr
    rw [show (raw.blocks.filter fun c => c.alive && c.baseAddr ≤ w.toNat &&
      w.toNat < c.baseAddr+c.size) = [b] from unique_block wf get yes]
    dsimp only
    rw [num,id,Nat.add_sub_cancel_left]; rfl
  rcases pr with rfl | rfl
  · exact one ptr resolve
  apply one ptr
  change (if (w.toNat == 0) = true then _ else _) = _
  rw [ite_eq_right (fun bad : (w.toNat == 0) = true => Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ off))
    (num.symm.trans (Nat.beq_eq.mp bad)))]
  exact resolve

variable {b : AtomicObjectEntry} {ft : FuncTypes} {ps : List PoolRef} {qs : List Nat}
  {k pid : Nat} {u : E}

structure PtrInfo (p : Prog) (env : Env) (ft : FuncTypes) (g : ConcGhost) (r pid : Nat)
    (ps : List PoolRef) (qs : List Nat) (u : E) (b : AtomicObjectEntry)
    (pd : PackDecl) (sl : Slot) (row : Array Slot) : Prop where
  elem : u = .pack pid ps [sl.rep]
  actual : b.elem = .pack pid qs [sl.rep]
  slots : Conc.atomSlots ft r (.ptr pid ps) = some [sl.rep]
  decl : env.packIndex.get pid = some pd
  source : p.packs.lookup? pid = some pd
  rep : env.reps.get pid = some row
  single : row.toList = [sl]
  ptr : PtrRep sl.rep
  count : pd.slotCount = 1
  live : TargetLive g.pools qs sl.target

private theorem ptr_info {auth : Option Nat} (idx : index p = some env)
    (act : Active p types s.heap g.log g.pools g.atoms t a)
    (agree : ft.Agrees a.ctx)
    (elem : atomicElem env (.ptr pid ps) = some u)
    (args : ps.mapM a.inst.poolId = some qs)
    (shape : AtomicObjectElemOk p (.ptr pid qs) b.elem)
    (reg : ∃ cell lo hi, a.ctx.val r = some (.ptr u (.cell cell) lo hi))
    (authority : authorities env a.ctx u auth.toList = true) :
    ∃ pd sl row, PtrInfo p env ft g r pid ps qs u b pd sl row := by
  obtain ⟨pd,decl,rest⟩ := option_bind_some elem
  obtain ⟨_,_,rest⟩ := option_bind_some rest
  obtain ⟨row,get,rest⟩ := option_bind_some rest
  split at rest
  case h_2 => cases rest
  rename_i rep target single
  obtain ⟨_,gd,res⟩ := option_bind_some rest
  cases res
  let sl : Slot := ⟨rep,some target⟩
  have source := (index_packs idx _).symm.trans decl
  obtain ⟨_,spec⟩ := Storage.row_spec idx source get
  have count := spec.count
  rw [single] at count
  obtain ⟨_,_,rep',_,_,_,_,_,get',eq,_,actual⟩ := shape env idx
  rw [get] at get'; cases get'
  rw [single] at eq
  cases eq
  obtain ⟨cell,lo,hi,reg⟩ := reg
  refine ⟨pd,sl,row,rfl,actual,?_,decl,source,get,single,?_,count.symm,?_⟩
  · unfold Conc.atomSlots
    apply via (agree.values _ _ reg)
    dsimp only
    apply via (show (guard (AtomicTy.ptr pid ps = AtomicTy.ptr pid ps) : Option Unit) = some () from by
      unfold guard; rw [ite_eq_left rfl]; rfl)
    rfl
  · rcases (Bool.or_eq_true _ _).mp (guard_ok gd) with h | h
    · exact .inl (of_decide_eq_true h)
    exact .inr (of_decide_eq_true h)
  cases target with
  | static => trivial
  | param j =>
    obtain ⟨_,run⟩ := is_some.mp authority
    obtain ⟨rs,tg,guard⟩ := option_bind_some run
    obtain ⟨_,hit,tg⟩ := option_bind_some tg
    rw [get] at hit; cases hit
    dsimp only at tg
    rw [single] at tg
    change [j].mapM (listGet ps) = some rs at tg
    rw [mapM_cons] at tg
    obtain ⟨pr,atJ,tg⟩ := option_bind_some tg
    cases tg
    obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp (guard_ok guard)
    cases auth with
    | none => cases len
    | some c =>
      have cap : a.ctx.pool c pr = true := ((Bool.and_eq_true _ _).mp all).1
      unfold Ctx.pool at cap
      split at cap
      case h_2 => cases cap
      rename_i q mode perm getC
      cases of_decide_eq_true cap
      obtain ⟨id,atId,live,_⟩ := act.linked _ _ getC
      rw [listGet_eq] at atJ
      obtain ⟨_,hit,eq⟩ := (mapM_inv args).2 _ _ atJ
      rw [atId] at eq; cases eq
      exact ⟨id,hit,live⟩

private theorem safe_one {sl row z}
    (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (info : PtrInfo p env ft g r pid ps qs u b pd sl row)
    (own : OwnedEntry p s.heap g.pools g.atoms g.log v e)
    (id : e.pid = pid) (dom : DomPools g.pools qs e.pools)
    (sat : ConcEntrySat p s.heap.raw g.pools g.log e pd arm)
    (get : listGet e.slotVals 0 = some z) :
    e.slotVals = [z] ∧ PtrSlot s.heap.raw sl.rep z := by
  have len := sat.count.trans info.count
  have at0 : row[0]? = some sl := by rw [← Array.getElem?_toList,info.single]; rfl
  refine ⟨?_,safe_rows ok idx _ _ _ own _ (id.symm ▸ info.rep) 0 sl z at0
    ((listGet_eq ..).symm.trans get) (target_mono ok dom info.live) info.ptr⟩
  cases hx : e.slotVals <;> rw [hx] at get len
  · cases len
  rename_i x xs
  cases xs <;> cases len; cases get; rfl

end Pointer

/-! ## From verifier operands to concrete atomic reads and writes -/
variable {bm : Placement.ByteMap} {track : Prop}

/-- Labels stay on the incoming heap until commit. Values follow the
current and effective views of each intermediate register file. -/
def Tags (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (w : WorldPerm) (u : ThreadState) (x : Ctx) (i : Inst) :=
  Prov.TagCapListLive p s g bm t.tid t.frameId t.curView i (x.liveCaps.map Prod.snd) w ∧
  ∀ r v z, x.val r = some v → u.regs.find? r = some z →
    Prov.ValProv p s g bm i u.curView (u.effView r) v z

/-- Both exports share a single execution proof. A pointer read must
choose its log witness before constructing the continuation, so the
caller supplies either a tag book or a proof that tracking is disabled. -/
private structure Source (p : Prog) (types : ProgTypes) (env : Env) (s : ConcState)
    (g : ConcGhost) (t : ThreadState) (a : Activation) (bm : Placement.ByteMap) (track : Prop) : Prop where
  book : (¬ track) ∨ ∃ z, Prov.ProvInv p types env s g bm z
  tags : track → Tags p s g bm t a.frameWorld t a.ctx a.inst

section AtomicData
variable {b : AtomicObjectEntry} {ft : FuncTypes} {k : Nat} {u : E}
  {rs : List Nat} {vs : List RawVal} {ord : SyncOrder}

structure Site (p : Prog) (env : Env) (ft : FuncTypes) (g : ConcGhost) (h : ViewHeap)
    (t : ThreadState) (a : Activation) (r : Nat) (ty : AtomicTy PoolRef) (u : E)
    (k : Nat) (b : AtomicObjectEntry) : Prop extends Access p.wordWidth h t g.atoms a.inst r ty k b where
  elem : atomicElem env ty = some u
  ticket : Ticket a.frameWorld b
  address : ∃ cell lo hi, a.ctx.val r = some (.ptr u (.cell cell) lo hi)
  shape : AtomicObjectElemOk p b.ty b.elem
  info : ∀ pid ps qs, ty = .ptr pid ps → b.ty = .ptr pid qs →
    ∃ pd sl row, PtrInfo p env ft g r pid ps qs u b pd sl row

private theorem site {o c sync feat auth}
    (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (act : Active p types s.heap g.log g.pools g.atoms t a) (agree : ft.Agrees a.ctx)
    (run : atom env a.ctx ty r o c sync feat = some u)
    (auths : authorities env a.ctx u (Option.toList auth) = true) :
    ∃ k b, Site p env ft g s.heap t a r ty u k b ∧
      AtomicRange a.frameWorld b.loc b.phase.off b.phase.width := by
  have heap := ok.heap g.log (packLogExt_refl _) ok.history
  obtain ⟨k,b,acc,elem,slots,tk,reg⟩ := access_range act heap.consistent.geometry heap.atomic run
  have shape := (heap.atomic.objects _ _ acc.entry).2.2.1
  refine ⟨k,b,⟨acc,elem,tk,reg,shape,?_⟩,slots⟩
  intro pid ps qs eq kind
  subst ty
  obtain ⟨_,args,kind'⟩ := acc.kind
  rw [kind] at shape kind'
  cases kind'
  exact ptr_info idx act agree elem args shape reg auths

inductive Output (p : Prog) (env : Env) (g : ConcGhost) (h : ViewHeap) (i : Inst) (v : View) :
    E → List RawVal → Prop where
  | scalar {w n} : n.toNat < 2 ^ w.bitWidth → Output p env g h i v (.bits (.int w)) [.word n]
  | pair {id x y} : Output p env g h i v (.data id []) [.word x,.word y]
  | ptr {pid ps qs rep pd k e z} : env.packIndex.get pid = some pd → pd.slotCount = 1 →
      listGet g.log k = some e → e.pid = pid → ps.mapM i.poolId = some qs → DomPoolsAt g.pools v qs e.pools →
      listGet e.slotVals 0 = some z → OwnedEntry p h g.pools g.atoms g.log v e →
      Output p env g h i v (.pack pid ps [rep]) [z]

/-- Refine `Output` with a predicate on the very entry bound by the read. -/
private inductive Selected (p : Prog) (env : Env) (g : ConcGhost) (h : ViewHeap)
    (R : PackEntry → Prop) (i : Inst) (v : View) :
    E → List RawVal → Prop where
  | scalar {w n} : n.toNat < 2 ^ w.bitWidth → Selected p env g h R i v (.bits (.int w)) [.word n]
  | pair {id x y} : env.wordWidth = .w64 → Selected p env g h R i v (.data id []) [.word x,.word y]
  | ptr {pid ps qs rep pd k e z} : env.packIndex.get pid = some pd → pd.slotCount = 1 →
      listGet g.log k = some e → e.pid = pid → ps.mapM i.poolId = some qs → DomPoolsAt g.pools v qs e.pools →
      listGet e.slotVals 0 = some z → OwnedEntry p h g.pools g.atoms g.log v e → R e →
      Selected p env g h R i v (.pack pid ps [rep]) [z]

private theorem read_data (src : Source p types env s g t a bm track)
    (mem : m ∈ s.heap.msgs)
    (matchesObj : m.matchesObject b.loc b.phase.off b.phase.width k = true)
    (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (obj : Site p env ft g s.heap t a r ty u k b)
    (enc : AtomicEncoding p s.heap g.log g.pools g.atoms m b.ty b.elem) :
    ∃ vs, Conc.atomRead p.wordWidth ft s.heap.raw r ty m.bytes = some vs ∧
      Selected p env g s.heap (fun e => track → Prov.EntryValProv p s g bm m.relView e) a.inst m.relView u vs := by
  have elem := obj.elem
  have kind := obj.kind
  cases ty with
  | scalar w =>
    change b.ty = .scalar w at kind
    rw [kind] at enc
    obtain ⟨_,z,bytes⟩ := enc
    rw [atomicElem] at elem; split at elem <;> cases elem
    rw [bytes]
    exact ⟨_,via (decodeWidth_encodeWidth w z) rfl,.scalar (truncated w z)⟩
  | pair128 id =>
    change b.ty = .pair128 id at kind
    rw [kind] at enc
    obtain ⟨_,x,y,bytes⟩ := enc
    obtain ⟨_,_,elem⟩ := option_bind_some elem
    obtain ⟨_,guarded,elem⟩ := option_bind_some elem
    cases elem
    have wide := guard_ok guarded
    simp only [Bool.and_eq_true] at wide
    rw [bytes]; exact ⟨_,pair_decode ..,.pair (of_decide_eq_true wide.1.1.1.1)⟩
  | ptr pid ps =>
    obtain ⟨qs,args,kind⟩ := kind
    obtain ⟨pd,sl,row,info⟩ := obj.info pid ps qs rfl kind
    have selected : ∃ j e d arm, listGet g.log j = some e ∧
        ConcEntrySat p s.heap.raw g.pools g.log e d arm ∧ e.pid = pid ∧
        DomPoolsAt g.pools m.relView qs e.pools ∧
        s.heap.raw.slotBytes p.wordWidth [sl.rep] e.slotVals = some m.bytes ∧
        OwnedEntry p s.heap g.pools g.atoms g.log m.relView e ∧
        (track → Prov.EntryValProv p s g bm m.relView e) := by
      rcases src.book with off | ⟨_,inv⟩
      · rw [kind] at enc
        obtain ⟨j,e,d,arm,rep,actual,get,sat,id,dom,_,_,write,own,_⟩ := enc
        cases info.actual.symm.trans actual
        exact ⟨j,e,d,arm,get,sat,id,dom,write,own,fun h => (off h).elim⟩
      obtain ⟨_,hit⟩ := at_index.mp mem
      obtain ⟨_,_,_,ptr⟩ := inv.messages _ _ obj.entry _ _ hit matchesObj
      obtain ⟨j,e,d,arm,get,sat,id,dom,write,_,own,tag⟩ := ptr _ _ kind
      rw [Placement.ObjectReps,info.actual] at write
      exact ⟨j,e,d,arm,get,sat,id,dom,write,own,fun _ => tag⟩
    obtain ⟨j,e,d,arm,get,sat,id,dom,write,own,tag⟩ := selected
    have eq := sat.decl
    rw [id,info.source] at eq; cases eq
    have len := sat.count.trans info.count
    have fst : ∃ z, listGet e.slotVals 0 = some z := by
      cases xs : e.slotVals
      · rw [xs] at len; cases len
      exact ⟨_,rfl⟩
    obtain ⟨z,fst⟩ := fst
    obtain ⟨vals,safe⟩ := safe_one ok idx info own id dom.toDom sat fst
    obtain ⟨_,bytes,_,read⟩ := round_trip (ok.heap _ (packLogExt_refl _) ok.history).consistent.geometry
      info.ptr safe
    rw [vals,bytes] at write; cases write
    rw [info.elem]
    exact ⟨_,via info.slots read,.ptr info.decl info.count get id args dom fst own tag⟩

private theorem pack_input {pid ps rep pd}
    (decl : env.packIndex.get pid = some pd) (count : pd.slotCount = 1)
    (input : atomIn env x (.pack pid ps [rep]) rs = true) :
    ∃ d pv, rs = [d] ∧ x.val d = some (.packSlot pid ps pv 0 false .own) := by
  obtain ⟨_,run⟩ := is_some.mp input
  cases rs with
  | nil => cases run
  | cons d ds =>
    obtain ⟨ty,reg,run⟩ := option_bind_some run
    cases ty <;> try cases run
    rename_i _ _ pv _ dep o
    obtain ⟨_,get,run⟩ := option_bind_some run
    rw [decl] at get; cases get
    obtain ⟨⟨deps,owner,y⟩,inp,run⟩ := option_bind_some run
    obtain ⟨_,gd,_⟩ := option_bind_some run
    obtain ⟨own,nd⟩ := (Bool.and_eq_true _ _).mp (guard_ok gd)
    cases of_decide_eq_true own
    obtain ⟨_,checks,inp⟩ := option_bind_some inp
    have len := guard_ok checks
    simp only [Bool.and_eq_true] at len
    have one := (Nat.beq_eq.mp len.1.1.1.1).trans count
    cases ds <;> cases one
    dsimp only at inp
    rw [reg] at inp
    obtain ⟨_,eo,inp⟩ := option_bind_some inp
    cases eo
    obtain ⟨_,_,inp⟩ := option_bind_some inp
    obtain ⟨_,mp,inp⟩ := option_bind_some inp
    cases o <;> obtain ⟨_,_,inp⟩ := option_bind_some inp <;> cases inp
    rw [List.zipIdx_cons,mapM_cons] at mp
    obtain ⟨_,hd,mp⟩ := option_bind_some mp
    cases mp
    obtain ⟨_,hv,hd⟩ := option_bind_some hd
    obtain ⟨_,gd2,hd⟩ := option_bind_some hd
    have eq := of_decide_eq_true (guard_ok gd2)
    cases hd
    dsimp only at eq hv nd
    rw [List.reverse_nil,List.any_cons,List.any_nil,Bool.or_false,Bool.not_eq_true'] at nd
    unfold id at nd
    rw [nd] at eq
    exact ⟨d,_,rfl,hv.trans (congrArg some eq)⟩

def Releasing : SyncOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

def Prepared (p : Prog) (g : ConcGhost) (h : ViewHeap) (t : ThreadState)
    (b : AtomicObjectEntry) (ord : SyncOrder) (bs : List UInt8) :=
  bs.length = b.phase.width ∧ ∀ m : MemMsg, m.bytes = bs →
    (Releasing ord = true → t.curView.le m.relView) →
    AtomicEncoding p h g.log g.pools g.atoms m b.ty b.elem

def MsgTags (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (b : AtomicObjectEntry) (m : MemMsg) (ds : List Placement.ByteVal) :=
  (∀ pid ps, b.ty = .ptr pid ps → ∃ j e pd arm, listGet g.log j = some e ∧
    ConcEntrySat p s.heap.raw g.pools g.log e pd arm ∧ e.pid = pid ∧
    DomPoolsAt g.pools m.relView ps e.pools ∧
    s.heap.raw.slotBytes p.wordWidth (Placement.ObjectReps b) e.slotVals = some m.bytes ∧
    ds = Placement.Provenance.slotData p.wordWidth (Placement.ObjectReps b) e.slotVals ∧
    OwnedEntry p s.heap g.pools g.atoms g.log m.relView e ∧ Prov.EntryValProv p s g bm m.relView e) ∧
  ((∀ pid ps, b.ty ≠ .ptr pid ps) → ds = m.bytes.map Placement.ByteVal.raw)

private def Payload (p : Prog) (s : ConcState) (g : ConcGhost) (bm : Placement.ByteMap)
    (t : ThreadState) (b : AtomicObjectEntry) (ord : SyncOrder) (bs : List UInt8)
    (enc : Placement.Encoding) :=
  Placement.Encoded p.wordWidth s.heap.raw s.heap.raw enc bs bs ∧
  ∀ m : MemMsg, m.bytes = bs → (Releasing ord = true → t.curView.le m.relView) →
    MsgTags p s g bm b m (enc.labels p.wordWidth m.bytes)

private theorem plainTags {ds} (plain : ds = m.bytes.map Placement.ByteVal.raw)
    (no : ∀ pid ps, b.ty ≠ .ptr pid ps) : MsgTags p s g bm b m ds :=
  ⟨fun _ _ h => (no _ _ h).elim,fun _ => plain⟩

private theorem input_data (src : Source p types env s g t a bm track)
    (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (act : Active p types s.heap g.log g.pools g.atoms t a)
    (obj : Site p env ft g s.heap t a r ty u k b)
    (release : ∀ pid ps, ty = .ptr pid ps → Releasing ord = true)
    (input : atomIn env a.ctx u rs = true) :
    ∃ vs bs, rs.mapM t.regs.find? = some vs ∧ Conc.atomBytes p.wordWidth ft s.heap.raw r ty vs = some bs ∧
      Prepared p g s.heap t b ord bs ∧
      (track → Payload p s g bm t b ord bs (Placement.Encoding.atomic ft r ty vs)) := by
  have elem := obj.elem
  have kind := obj.kind
  have shape := obj.shape
  cases ty with
  | scalar w =>
    rw [atomicElem] at elem; split at elem <;> cases elem
    change b.ty = .scalar w at kind
    rw [kind] at shape
    obtain ⟨_,run⟩ := is_some.mp input
    obtain ⟨_,gd,_⟩ := option_bind_some run
    have args := ((Bool.and_eq_true _ _).mp (guard_ok gd)).2
    obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp args
    cases rs with
    | nil => cases len
    | cons d ds =>
      cases ds <;> try cases len
      have hv : a.ctx.isV d (.bits (.int w)) = true := ((Bool.and_eq_true _ _).mp all).1
      obtain ⟨z,reg,val,-⟩ := act.regsSat _ _ (of_decide_eq_true hv)
      cases z <;> try exact False.elim val
      rename_i z
      refine ⟨[.word z],encodeWidth w z,?_,rfl,⟨(encodeWidth_length ..).trans obj.width.symm,?_⟩,?_⟩
      · rw [mapM_cons]; exact via reg rfl
      · intro m bytes _
        rw [kind]; exact ⟨shape,z,bytes⟩
      exact fun _ => ⟨.plain _,fun _ _ _ => plainTags rfl (by rw [kind]; intro _ _ bad; cases bad)⟩
  | pair128 id =>
    change b.ty = .pair128 id at kind
    rw [kind] at shape
    obtain ⟨_,_,elem⟩ := option_bind_some elem
    obtain ⟨_,_,elem⟩ := option_bind_some elem
    cases elem
    change a.ctx.args rs [env.word,env.word] = true at input
    obtain ⟨len,all⟩ := (Bool.and_eq_true _ _).mp input
    cases rs with
    | nil => cases len
    | cons d ds =>
      cases ds with
      | nil => cases len
      | cons f fs =>
        cases fs <;> try cases len
        obtain ⟨v1,rest⟩ := (Bool.and_eq_true _ _).mp all
        have v2 := ((Bool.and_eq_true _ _).mp rest).1
        obtain ⟨x,gx,sx,-⟩ := act.regsSat d env.word (of_decide_eq_true v1)
        obtain ⟨y,gy,sy,-⟩ := act.regsSat f env.word (of_decide_eq_true v2)
        cases x <;> try exact False.elim sx
        cases y <;> try exact False.elim sy
        rename_i x y
        refine ⟨[.word x,.word y],encodeWidth .u64 x ++ encodeWidth .u64 y,?_,?_,⟨?_,?_⟩,?_⟩
        · rw [mapM_cons]; apply via gx; apply via _ rfl; rw [mapM_cons]; exact via gy rfl
        · rfl
        · rw [List.length_append,encodeWidth_length,encodeWidth_length,obj.width]; rfl
        · intro m bytes _
          rw [kind]; exact ⟨shape,x,y,bytes⟩
        intro _
        refine ⟨.plain _,?_⟩
        intro m bytes _
        exact plainTags rfl (by rw [kind]; intro _ _ bad; cases bad)
  | ptr pid ps =>
    obtain ⟨qs,args,kind⟩ := kind
    obtain ⟨pd,sl,row,info⟩ := obj.info pid ps qs rfl kind
    rw [info.elem] at input
    obtain ⟨d,pv,rfl,reg⟩ := pack_input info.decl info.count input
    obtain ⟨z,hit,_,vis⟩ := act.regsSat _ _ reg
    obtain ⟨e,⟨j,_,nom,get,id,mp,dom⟩,atSlot,own⟩ := vis
    rw [args] at mp; cases mp
    change OwnedEntry p s.heap g.pools g.atoms g.log t.curView e at own
    obtain ⟨d,arm,sat,_⟩ := own.unfold
    have eq := sat.decl
    rw [id,info.source] at eq; cases eq
    obtain ⟨vals,safe⟩ := safe_one ok idx info own id dom.toDom sat atSlot
    obtain ⟨bs,write,len,read⟩ := round_trip (ok.heap _ (packLogExt_refl _) ok.history).consistent.geometry
      info.ptr safe
    obtain ⟨_,spec⟩ := Storage.row_spec idx info.source info.rep
    have disc := spec.disc
    rw [info.single,List.map_cons,List.map_nil] at disc
    refine ⟨[z],bs,?_,via info.slots write,⟨len.trans obj.width.symm,?_⟩,?_⟩
    · rw [mapM_cons]; exact via hit rfl
    · intro m bytes le
      have own' := own.mono (le (release pid ps rfl))
      rw [kind]
      refine ⟨j,e,_,arm,sl.rep,info.actual,get,sat,id,dom.mono_view (le (release pid ps rfl)),disc,info.ptr,?_,own',?_⟩
      · rw [vals,bytes]; exact write
      intro _
      refine ⟨by rw [bytes,vals]; exact read,?_,fun _ _ _ a b => owned_values own' sat a b⟩
      intro l off mem
      rw [vals,List.mem_singleton] at mem
      subst z
      rcases safe with ⟨_,bad⟩ | ⟨_,_,b,eq,rest⟩
      · cases bad
      cases eq; exact ⟨b,rest⟩
    intro enabled
    rw [Placement.Encoding.atomic,info.slots]
    refine ⟨.slots write write,?_⟩
    intro m bytes le
    refine ⟨?_,fun no => (no _ _ kind).elim⟩
    intro pid' ps' ty'
    cases kind.symm.trans ty'
    have gain := le (release pid ps rfl)
    rw [Placement.ObjectReps,info.actual]
    refine ⟨j,e,_,arm,get,sat,id,dom.mono_view gain,?_,?_,own.mono gain,?_⟩
    · rw [vals,bytes]; exact write
    · rw [vals]; rfl
    exact Prov.EntryValProv.mono_view ((src.tags enabled).2 _ _ _ reg hit j e nom get) gain

end AtomicData

private theorem erase_ne {v : View} {d r : Nat} (dep : RegDep v) (ne : r ≠ d) :
    (dep.erase d).get r = dep.get r := by
  unfold RegDep.get RegDep.erase
  dsimp only
  rw [SortedMap.find?_erase_ne _ ne]

private theorem set_ne {v u : View} {d r : Nat} (dep : RegDep v) (le : u.le v) (ne : r ≠ d) :
    (dep.set d u le).get r = dep.get r := by
  unfold RegDep.get RegDep.set
  split

  · exact erase_ne dep ne
  · dsimp only; rw [SortedMap.find?_insert_ne _ _ ne]

/-! ## Register and name extensions in the scheduled activation -/
section Local
variable {i : Inst} {u z : ThreadState} {d : Nat} {b : V}

structure Same (t u : ThreadState) : Prop where
  id : u.tid = t.tid
  fid : u.funcId = t.funcId
  frame : u.frameId = t.frameId
  expr : u.expr = t.expr
  joins : u.joins = t.joins
  loops : u.joinLoops = t.joinLoops
  loop : u.loopTarget = t.loopTarget
  stack : u.hwStack = t.hwStack
  calls : u.callStack = t.callStack
  used : u.stackUsed = t.stackUsed
  done : u.completed = t.completed
  joined : u.joined = t.joined
  nextFrame : u.nextFrameId = t.nextFrameId

theorem Same.refl (t : ThreadState) : Same t t :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Same.trans (h : Same t u) (f : Same u z) : Same t z :=
  ⟨f.id.trans h.id,f.fid.trans h.fid,f.frame.trans h.frame,f.expr.trans h.expr,
    f.joins.trans h.joins,f.loops.trans h.loops,f.loop.trans h.loop,
    f.stack.trans h.stack,f.calls.trans h.calls,f.used.trans h.used,
    f.done.trans h.done,f.joined.trans h.joined,f.nextFrame.trans h.nextFrame⟩

structure Local (p : Prog) (g : ConcGhost) (h : ViewHeap) (t : ThreadState)
    (a : Activation) (u : ThreadState) (x : Ctx) (i : Inst) : Prop where
  same : Same t u
  cur : t.curView.le u.curView
  acq : t.acqView.le u.acqView
  regs : ∀ r v, a.ctx.val r = some v → u.regs.find? r = t.regs.find? r
  context : CtxWf x
  joins : x.joins = a.ctx.joins
  loop : x.loop = a.ctx.loop
  caps : ∀ k, x.cap k = a.ctx.cap k
  handles : ∀ n, i.evalNom .handle n = a.inst.evalNom .handle n
  realizes : i.RealizesQuant a.func.quant
  valsClosed : ∀ r v, x.val r = some v → v.closedIn x.names = true
  capsClosed : ∀ k c, x.cap k = some c → c.closedIn x.names = true
  values : ∀ r v, x.val r = some v → ∃ z, u.regs.find? r = some z ∧
    ConcValSat p h.raw g.pools g.log i v z ∧ ValVisible p h g.pools g.atoms g.log i u.curView (u.effView r) v z
  resources : CapListVis p h g.pools g.atoms g.log (OwnedEntry p h g.pools g.atoms g.log)
    t.tid t.frameId u.curView i (x.liveCaps.map Prod.snd) a.frameWorld
  stack : StackMatches i x t.hwStack
  size : a.ctx.vs.size ≤ x.vs.size
  scope : ScopeStep a.ctx a.inst x i

theorem Local.start (act : Active p types h g.log g.pools g.atoms t a) :
    Local p g h t a t a.ctx a.inst :=
  ⟨.refl _,View.refl _,View.refl _,fun _ _ _ => rfl,act.context,rfl,rfl,fun _ => rfl,
    fun _ => rfl,act.realizes,act.valsClosed,act.capsClosed,act.regsSat,act.resources,act.stack,Nat.le_refl _,.refl ..⟩

theorem val_lt (get : x.val r = some b) : r < x.vs.size := by
  apply Nat.lt_of_not_ge
  intro le
  rw [Ctx.val,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none le] at get
  cases get

theorem Local.move (l : Local p g h t a u x i)
    (same : Same u z) (cur : u.curView.le z.curView) (acq : u.acqView.le z.acqView)
    (kept : ∀ j, j < x.vs.size → z.regs.find? j = u.regs.find? j ∧ (u.effView j).le (z.effView j)) :
    Local p g h t a z x i := by
  refine ⟨l.same.trans same,View.trans l.cur cur,View.trans l.acq acq,
    fun j _ hj => (kept j (Nat.lt_of_lt_of_le (val_lt hj) l.size)).1.trans (l.regs _ _ hj),
    l.context,l.joins,l.loop,l.caps,l.handles,l.realizes,l.valsClosed,l.capsClosed,?_,
    l.resources.map_R cur (fun _ x => x.mono cur),l.stack,l.size,l.scope⟩
  intro j v hj
  obtain ⟨w,get,val,vis⟩ := l.values _ _ hj
  have k := kept j (val_lt hj)
  exact ⟨_,k.1.trans get,val,vis.mono cur k.2⟩

theorem Local.grow (l : Local p g h t a u x i)
    (same : Same u z) (growth : Growth u z) (regs : z.regs = u.regs) :
    Local p g h t a z x i :=
  l.move same growth.cur growth.acq (fun j _ => ⟨by rw [regs],growth.eff j⟩)

theorem Local.bind (l : Local p g h t a u x i) {w : RawVal}
    (bind : x.bindV d b = some y) (closed : b.closedIn x.names = true)
    (get : u.regs.find? d = some w) (val : ConcValSat p h.raw g.pools g.log i b w)
    (vis : ValVisible p h g.pools g.atoms g.log i u.curView (u.effView d) b w) :
    Local p g h t a u y i := by
  have ctx := Ctx.bindV_wf l.context bind closed
  have sz := Nat.le_trans l.size (show x.vs.size ≤ y.vs.size by rw [Ctx.bindV_size bind]; exact Nat.le_succ _)
  obtain ⟨_,_,res⟩ := option_bind_some bind
  cases res
  refine ⟨l.same,l.cur,l.acq,l.regs,ctx,l.joins,l.loop,l.caps,l.handles,l.realizes,?_,
    l.capsClosed,?_,l.resources,l.stack,sz,l.scope.trans (.bind bind)⟩
  · intro j v hv
    by_cases eq : j = d
    · subst j; rw [Ctx.bindV_val_same bind] at hv; cases hv; exact closed
    rw [Ctx.bindV_val_ne bind eq] at hv; exact l.valsClosed _ _ hv
  intro j v hv
  by_cases eq : j = d
  · subst j; rw [Ctx.bindV_val_same bind] at hv; cases hv; exact ⟨_,get,val,vis⟩
  rw [Ctx.bindV_val_ne bind eq] at hv; exact l.values _ _ hv

theorem Local.set (l : Local p g h t a u x i) {w : RawVal}
    (bind : x.bindV d b = some y) (closed : b.closedIn x.names = true)
    (val : ConcValSat p h.raw g.pools g.log i b w)
    (vis : ValVisible p h g.pools g.atoms g.log i u.curView u.curView b w) :
    Local p g h t a (u.set d w) y i := by
  refine Local.bind (l.move (z := u.set d w) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    (View.refl _) (View.refl _) ?_) bind closed (SortedMap.find?_insert_same ..) val
    (vis.mono (View.refl _) (View.left _ _))
  intro j lt
  have ne : j ≠ d := Nat.ne_of_lt ((Ctx.bindV_inv bind).1.symm ▸ lt)
  refine ⟨SortedMap.find?_insert_ne _ _ ne,?_⟩
  change (u.curView.join _).le (u.curView.join ((u.deps.erase d).get j))
  rw [erase_ne _ ne]; exact View.refl _

variable {Γ : NomScope} {pv k : Nat}

private theorem keep_nom (pv : Nat) {j} (mem : Γ.memNom .pack j = true) :
    (Γ.addNom .pack pv).memNom .pack j = true := by
  by_cases eq : j = pv
  · subst j; exact NomScope.memNom_add_same ..
  rw [NomScope.memNom_add_other _ (.inr eq)]; exact mem

private theorem keep_val (pv : Nat) {v : V} (cl : v.closedIn Γ = true) :
    v.closedIn (Γ.addNom .pack pv) = true := by
  cases v <;> try exact cl
  all_goals
    rw [ValTy.closedIn] at cl ⊢
    obtain ⟨⟨m,ps⟩,o⟩ := (show (_ ∧ _) ∧ _ from
      ⟨(Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1,((Bool.and_eq_true _ _).mp cl).2⟩)
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨keep_nom pv m,ps⟩,o⟩

private theorem keep_cap (pv : Nat) {c : C} (cl : c.closedIn Γ = true) :
    c.closedIn (Γ.addNom .pack pv) = true := by
  cases c <;> try exact cl
  case packCap =>
    obtain ⟨m,ps⟩ := (Bool.and_eq_true _ _).mp cl
    exact (Bool.and_eq_true _ _).mpr ⟨keep_nom pv m,ps⟩
  case threadHandle =>
    simp only [CapTy.closedIn,NomScope.closedCallSubst,Bool.and_eq_true] at cl ⊢
    obtain ⟨id,⟨⟨⟨⟨pre,pack⟩,handles⟩,pos⟩,shares⟩⟩ := cl
    exact ⟨id,⟨⟨⟨⟨pre,all_true.mpr (fun z m => keep_nom pv (all_true.mp pack z m))⟩,
      handles⟩,pos⟩,shares⟩⟩

private theorem keep_refAt {v j pid ps e} (fresh : Γ.freshNom .pack pv = true)
    (mem : Γ.memNom .pack j = true) (ref : DomLogRefAt pools v log i pid ps j e) (k) :
    DomLogRefAt pools v log (i.setNom .pack pv k) pid ps j e := by
  obtain ⟨n,qs,id,get,ty,args,dom⟩ := ref
  exact ⟨n,qs,(Inst.evalNom_extend fresh i k mem).trans id,get,ty,args,dom⟩

private theorem keep_logRef {j pid ps e} (fresh : Γ.freshNom .pack pv = true)
    (mem : Γ.memNom .pack j = true) (ref : LogRef log i pid ps j e) (k) :
    LogRef log (i.setNom .pack pv k) pid ps j e := by
  obtain ⟨n,id,get,ty,args⟩ := ref
  exact ⟨n,(Inst.evalNom_extend fresh i k mem).trans id,get,ty,args⟩

private theorem keep_values {v : V} {w : RawVal} {cur eff}
    (fresh : Γ.freshNom .pack pv = true) (cl : v.closedIn Γ = true)
    (val : ConcValSat p h.raw pools log i v w)
    (vis : ValVisible p h pools atoms log i cur eff v w) (k) :
    ConcValSat p h.raw pools log (i.setNom .pack pv k) v w ∧
    ValVisible p h pools atoms log (i.setNom .pack pv k) cur eff v w := by
  cases v <;> try exact ⟨val,vis⟩
  case bits r => cases r <;> cases w <;> exact ⟨val,vis⟩
  case ptr ty owner => cases owner <;> cases w <;> exact ⟨val,vis⟩
  case packTag =>
    cases w <;> try exact ⟨val,vis⟩
    have mem := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1
    obtain ⟨e,ref,eq,extra⟩ := vis
    have ref' := keep_refAt fresh mem ref k
    exact ⟨⟨e,ref'.toDom,eq,(by obtain ⟨_,_,_,lt⟩ := val; exact lt)⟩,e,ref',eq,extra⟩
  case packSlot =>
    have mem := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1
    obtain ⟨e,ref,get,extra⟩ := vis
    have ref' := keep_refAt fresh mem ref k
    exact ⟨⟨e,ref'.toDom,get⟩,e,ref',get,extra⟩
  all_goals cases w <;> exact ⟨val,vis⟩

private theorem same_share (i : Inst) (pv k) (s : ShareExpr) :
    (i.setNom .pack pv k).evalShare s = i.evalShare s := by
  let scope : NomScope := {shares := s.terms.map Prod.fst}
  symm
  apply (InstStable.set_fresh (Γ := scope) i k (s := .pack) (n := pv) rfl).evalShare
  exact all_true.mpr (fun x mem =>
    any_true.mpr ⟨_,map_mem.mpr ⟨x,mem,rfl⟩,decide_eq_true rfl⟩)

private theorem same_read (i : Inst) (pv k) (m) :
    (i.setNom .pack pv k).readMode m = i.readMode m := by
  cases m with
  | imm => rfl
  | share s => rw [Inst.readMode,same_share]; rfl

private theorem same_flat (i : Inst) (pv k) (m) :
    (i.setNom .pack pv k).flatMode m = i.flatMode m := by
  cases m with
  | uninit => rfl
  | read q => exact same_read i pv k q

private theorem same_den (i : Inst) (pv k tid frame) (c : C) :
    denoteFlatCap p.wordWidth (i.setNom .pack pv k) tid frame c = denoteFlatCap p.wordWidth i tid frame c := by
  cases c <;> try rfl
  case mem ty c lo hi m =>
    have eq (r : ByteRange) : r.flatWorld (i.setNom .pack pv k) m = r.flatWorld i m := by
      rw [ByteRange.flatWorld,same_flat]; rfl
    cases ty <;> cases m <;> try rfl
    all_goals
      rw [denoteFlatCap,denoteFlatCap]
      cases br : i.byteRange c lo hi <;>
        rw [show (i.setNom .pack pv k).byteRange c lo hi = _ from br] <;> first | rfl | exact eq _ | (intros; contradiction)
    all_goals intros; contradiction
  case pad c lo hi m =>
    rw [denoteFlatCap,denoteFlatCap]
    cases br : i.byteRange c lo hi <;>
      rw [show (i.setNom .pack pv k).byteRange c lo hi = _ from br] <;> try rfl
    dsimp only [Bind.bind,Option.bind]
    rw [ByteRange.flatWorld,same_flat]; rfl
  case effect e => cases e <;> rfl
  all_goals
    rw [denoteFlatCap,denoteFlatCap]
    first | rw [same_share] | rw [same_flat] | rw [same_read]
    all_goals rfl

private theorem keep_resources {cs frame v}
    (fresh : Γ.freshNom .pack pv = true) (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame v i cs w) (k) :
    CapListVis p h pools atoms log (OwnedEntry p h pools atoms log) tid frame v
      (i.setNom .pack pv k) cs w := by
  induction cs generalizing w with
  | nil => cases old; exact .nil
  | cons c cs ih =>
    cases old with
    | cons hd tl j =>
      refine .cons ?_ (ih (fun _ m => cl _ (.tail _ m)) tl) j
      have valid := cl _ (.head _)
      cases hd with
      | flat den sat link nr =>
        apply CapVis.flat
        · rw [same_den]; exact den
        · cases c <;> try exact sat
          all_goals first | cases ‹MemPerm› <;> exact sat | cases sat
        · cases c <;> try exact link
          all_goals cases ‹AtomicTy PoolRef› <;> exact link
        · exact nr
      | copy sp cp rd els =>
        refine .copy sp cp ?_ els
        rw [ByteRange.readWorld,same_read]; exact rd
      | own sp lin els op => exact .own sp lin els op
      | reclaimCopy den id get mode sp cp els rv disj =>
        exact .reclaimCopy ((same_den ..).trans den) id get mode sp cp els rv disj
      | reclaimOwn den id get mode sp lin rr rv wv =>
        exact .reclaimOwn ((same_den ..).trans den) id get mode sp lin rr rv wv
      | packCap ref sat lin caps own =>
        exact .packCap (keep_logRef fresh ((Bool.and_eq_true _ _).mp valid).1 ref k) sat lin caps own

theorem fresh_names (run : x.fresh {packs := [pv]} = some y) :
    x.names.freshNom .pack pv = true ∧ y.names = x.names.addNom .pack pv := by
  obtain ⟨_,ext,_⟩ := Ctx.fresh_inv run
  obtain ⟨_,gd,ext⟩ := option_bind_some ext
  obtain ⟨_,_,eq⟩ := option_bind_some ext
  have check := all_true.mp (guard_ok gd) .pack (NomSort.mem_all _)
  exact ⟨((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp check).2).1,(Option.some.inj eq).symm⟩

theorem Local.fresh (l : Local p g h t a u x i) (run : x.fresh {packs := [pv]} = some y) (k) :
    Local p g h t a u y (i.setNom .pack pv k) := by
  obtain ⟨fr,names⟩ := fresh_names run
  have wf := Ctx.fresh_wf l.context run
  have eq := (Ctx.fresh_inv run).2.2
  rw [names] at eq
  subst y
  refine ⟨l.same,l.cur,l.acq,l.regs,wf,l.joins,l.loop,l.caps,l.handles,
    ⟨?_,l.realizes.2⟩,fun j _ get => keep_val pv (l.valsClosed j _ get),
    fun j _ get => keep_cap pv (l.capsClosed j _ get),?_,keep_resources fr ?_ l.resources k,l.stack,l.size,
    l.scope.trans (.fresh run (InstStable.set_fresh i k fr).keeps)⟩
  · intro s j mem
    by_cases eq : s = .pack ∧ j = pv
    · obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,Inst.evalNom_set_same ..⟩
    have ne : s ≠ .pack ∨ j ≠ pv := by
      by_cases hs : s = .pack
      · exact .inr (fun j => eq ⟨hs,j⟩)
      exact .inl hs
    rw [Inst.evalNom_set_other _ _ ne]; exact l.realizes.1 s j mem
  · intro j v get
    obtain ⟨w,hit,val,vis⟩ := l.values _ _ get
    exact ⟨_,hit,keep_values fr (l.valsClosed _ _ get) val vis k⟩
  intro c mem
  obtain ⟨⟨j,c'⟩,m,rfl⟩ := map_mem.mp mem
  exact l.capsClosed _ _ (Ctx.mem_liveCaps.mp m)

theorem Tags.move (old : Tags p s g bm t w u x i)
    (keep : ∀ j v, x.val j = some v → z.regs.find? j = u.regs.find? j)
    (cur : u.curView.le z.curView)
    (eff : ∀ j, j < x.vs.size → (u.effView j).le (z.effView j)) :
    Tags p s g bm t w z x i :=
  ⟨old.1,fun j v a hv hit => Prov.ValProv.mono_view
    (old.2 j v a hv ((keep j v hv).symm.trans hit)) cur (eff _ (val_lt hv))⟩

private theorem Tags.grow (old : Tags p s g bm t w u x i) (same : z.regs = u.regs)
    (growth : Growth u z) : Tags p s g bm t w z x i :=
  old.move (fun _ _ _ => by rw [same]) growth.cur (fun j _ => growth.eff j)

theorem Tags.bind {z : RawVal} (old : Tags p s g bm t w u x i)
    (bind : x.bindV d b = some y) (hit : u.regs.find? d = some z)
    (tag : Prov.ValProv p s g bm i u.curView (u.effView d) b z) : Tags p s g bm t w u y i := by
  obtain ⟨_,_,eq⟩ := option_bind_some bind
  cases eq
  refine ⟨old.1,?_⟩
  intro j v a hv get
  by_cases same : j = d
  · subst j
    rw [Ctx.bindV_val_same bind] at hv
    cases hv; cases hit.symm.trans get; exact tag
  rw [Ctx.bindV_val_ne bind same] at hv
  exact old.2 _ _ _ hv get

theorem Tags.set {z : RawVal} (old : Tags p s g bm t w u x i)
    (bind : x.bindV d b = some y) (tag : Prov.ValProv p s g bm i u.curView u.curView b z) :
    Tags p s g bm t w (u.set d z) y i := by
  refine Tags.bind ?_ bind (SortedMap.find?_insert_same ..)
    (Prov.ValProv.mono_view tag (View.refl _) (View.left _ _))
  refine old.move ?_ (View.refl _) ?_
  · intro j _ hv
    exact SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (by rw [(Ctx.bindV_inv bind).1]; exact val_lt hv))
  intro j lt
  have ne : j ≠ d := Nat.ne_of_lt ((Ctx.bindV_inv bind).1.symm ▸ lt)
  change (u.curView.join _).le (u.curView.join ((u.deps.erase d).get j))
  rw [erase_ne _ ne]; exact View.refl _

private theorem extendCaps {cs frame cur} (fr : Γ.freshNom .pack pv = true)
    (cl : ∀ c ∈ cs, CapTy.closedIn Γ c = true)
    (old : Prov.TagCapListLive p s g bm tid frame cur i cs w) (k) :
    Prov.TagCapListLive p s g bm tid frame cur (i.setNom .pack pv k) cs w := by
  induction cs generalizing w with
  | nil => cases old; exact .nil
  | cons c cs ih =>
    cases old with
    | cons hd tl op =>
      refine .cons ?_ (ih (fun _ m => cl _ (.tail _ m)) tl) op
      have valid := cl _ (.head _)
      cases hd with
      | memCopy sp cp rd tags =>
        refine .memCopy sp cp ?_ tags
        rw [ByteRange.readWorld,same_read]; exact rd
      | memOwn sp lin tags op => exact .memOwn sp lin tags op
      | reclaimCopy den id get mode sp cp tags rv disj =>
        exact .reclaimCopy ((same_den ..).trans den) id get mode sp cp tags rv disj
      | reclaimOwn den id get mode sp lin tags rv wv =>
        exact .reclaimOwn ((same_den ..).trans den) id get mode sp lin tags rv wv
      | tag den sat link br bytes pl =>
        exact .tag ((same_den ..).trans den) sat link br bytes pl
      | other den sat link ok =>
        refine .other ((same_den ..).trans den) ?_ ?_ ok
        · cases c <;> try exact sat
          all_goals first | cases ‹MemPerm› <;> exact sat | cases sat
        cases c <;> try exact link
        all_goals cases ‹AtomicTy PoolRef› <;> exact link
      | pack ref sat lin caps own tag =>
        exact .pack (keep_logRef fr ((Bool.and_eq_true _ _).mp valid).1 ref k) sat lin caps own tag

private theorem extendVal {cur eff} {v : V} {z : RawVal} (fr : Γ.freshNom .pack pv = true)
    (cl : v.closedIn Γ = true) (tag : Prov.ValProv p s g bm i cur eff v z) (k) :
    Prov.ValProv p s g bm (i.setNom .pack pv k) cur eff v z := by
  cases v <;> try exact tag
  case ptr _ owner _ _ => cases owner <;> cases z <;> exact tag
  case closure => cases z <;> exact tag
  all_goals
    have mem := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp cl).1).1
    have eq := Inst.evalNom_extend fr i k mem
    cases ‹PackOwner PoolRef› <;> cases z <;> first
      | exact tag
      | exact fun j e id get => tag j e (eq.symm.trans id) get
      | exact fun pid j e key live id get => tag pid j e key live (eq.symm.trans id) get

theorem Tags.fresh (old : Tags p s g bm t a.frameWorld u x i)
    (l : Local p g s.heap t a u x i) (run : x.fresh {packs := [pv]} = some y) (k) :
    Tags p s g bm t a.frameWorld u y (i.setNom .pack pv k) := by
  have fr := (fresh_names run).1
  rw [(Ctx.fresh_inv run).2.2]
  refine ⟨extendCaps fr ?_ old.1 k,fun _ _ _ hv get =>
    extendVal fr (l.valsClosed _ _ hv) (old.2 _ _ _ hv get) k⟩
  intro c mem
  obtain ⟨⟨j,c'⟩,m,rfl⟩ := map_mem.mp mem
  exact l.capsClosed _ _ (Ctx.mem_liveCaps.mp m)

end Local

/-! ## Observation order and register dependencies

Every destination sees the release view through its effective view.
An acquiring order also puts it in the current view, which permits
independent results. CAS uses one result type for both outcomes. -/
section Observation
variable {u z : ThreadState} {ds : List Nat} {vs : List RawVal} {ord : SyncOrder}

structure Quiet (h h' : ViewHeap) : Prop where
  raw : h'.raw = h.raw
  msgs : h'.msgs = h.msgs
  phases : h'.phases = h.phases
  init : h'.sliceInit = h.sliceInit
  origins : h'.fieldOrigins = h.fieldOrigins
  sc : h'.scLoc.le h.maxView
  fence : h'.scFenceView.le h.maxView

def registers (t : ThreadState) (ds : List Nat) (vs : List RawVal) :=
  (ds.zip vs).foldl (fun (regs : RegEnv) x => regs.insert x.1 x.2) t.regs

structure Observed (h : ViewHeap) (t u : ThreadState) (ds : List Nat) (vs : List RawVal)
    (v : View) (ord : SyncOrder) (w : WorldPerm) : Prop where
  same : Same t u
  wf : ViewWf h u w
  cur : t.curView.le u.curView
  acq : t.acqView.le u.acqView
  regs : u.regs = registers t ds vs
  keep : ∀ j, j ∉ ds → (t.effView j).le (u.effView j)
  seen : ∀ d ∈ ds, v.le (u.effView d)
  gain : ord ≠ .release → ord ≠ .relaxed → v.le u.curView

private theorem attached (wf : ViewWf h t w) {v : View} (bound : v.le h.maxView) (ds : List Nat) :
    let u := ds.foldl (fun a d => Conc.attach a d v) t
    Same t u ∧ ViewWf h u w ∧ t.curView = u.curView ∧ t.acqView.le u.acqView ∧
      u.regs = t.regs ∧ (∀ j, j ∉ ds → (t.deps.get j).le (u.deps.get j)) ∧
      ∀ j ∈ ds, v.le (u.deps.get j) := by
  induction ds generalizing t with
  | nil => exact ⟨.refl _,wf,rfl,View.refl _,rfl,fun _ _ => View.refl _,fun _ m => nomatch m⟩
  | cons d ds ih =>
    have w' := (acquire wf bound).1
    have step : ViewWf h (Conc.attach t d v) w := ⟨wf.release,w'.current,w'.acquire,wf.readable⟩
    obtain ⟨same,wf',cur,acq,regs,keep,seen⟩ := ih step
    refine ⟨Same.trans (u := (Conc.attach t d v)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ same,
      wf',cur,View.trans (View.left _ _) acq,regs,?_,?_⟩
    · intro j out
      have ne : j ≠ d := fun eq => out (List.mem_cons.mpr (.inl eq))
      apply View.trans _ (keep j (fun m => out (.tail _ m)))
      change (t.deps.get j).le (((t.deps.grow (View.left _ v)).set d v (View.right _ _)).get j)
      rw [set_ne _ _ ne,RegDep.get_grow]; exact View.refl _
    intro j mem
    by_cases inside : ds.contains j = true
    · exact seen j (contains_mem.mp inside)
    have out : j ∉ ds := fun m => inside (contains_mem.mpr m)
    cases (List.mem_cons.mp mem).resolve_right out
    apply View.trans _ (keep _ out)
    change v.le (((t.deps.grow (View.left _ v)).set _ v (View.right _ _)).get _)
    rw [RegDep.get_set]; exact View.refl _

theorem filled (wf : ViewWf h t w) (xs : List (Nat × RawVal)) :
    let u := xs.foldl (fun a x => a.set x.1 x.2) t
    Same t u ∧ ViewWf h u w ∧ t.curView = u.curView ∧ t.acqView = u.acqView ∧
      u.regs = xs.foldl (fun (regs : RegEnv) x => regs.insert x.1 x.2) t.regs ∧
      ∀ j, j ∉ xs.map Prod.fst → (t.effView j).le (u.effView j) := by
  induction xs generalizing t with
  | nil => exact ⟨.refl _,wf,rfl,rfl,rfl,fun _ _ => View.refl _⟩
  | cons x xs ih =>
    obtain ⟨same,wf',cur,acq,regs,keep⟩ := ih (t := t.set x.1 x.2)
      ⟨wf.release,wf.current,wf.acquire,wf.readable⟩
    refine ⟨Same.trans (u := (t.set x.1 x.2)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ same,
      wf',cur,acq,regs,?_⟩
    intro j out
    have ne : j ≠ x.1 := fun eq => out (List.mem_cons.mpr (.inl eq))
    apply View.trans _ (keep j (fun m => out (.tail _ m)))
    change (t.curView.join _).le (t.curView.join ((t.deps.erase x.1).get j))
    rw [erase_ne _ ne]; exact View.refl _

private theorem observe (wf : ViewWf s.heap t w)
    (heap : ConcHeapSat p s log pools atoms g.globalWorld)
    (mem : m ∈ s.heap.msgs) (rel : m.relView.le s.heap.maxView)
    (r : Nat) (ord : SyncOrder) (len : ds.length = vs.length) :
    ∃ h u, Conc.observe s t r ord m ds vs = some ({s with heap := h},u) ∧ Quiet s.heap h ∧
      Observed s.heap t u ds vs m.relView ord w := by
  have stamp := stamp_le_history mem
  let a := t.advance m.stamp
  obtain ⟨wa,ga⟩ := advance heap.consistent wf stamp
  let b := (ds.zip vs).foldl (fun (u : ThreadState) x => u.set x.1 x.2) a
  have eq : a.bindVals ds vs = some b := by
    unfold ThreadState.bindVals
    rw [len,nat_beq_self]; rfl
  obtain ⟨same,wb,cur,acq,regs,keep⟩ := filled wa (ds.zip vs)
  have st : Same t b := Same.trans (u := a) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ same
  have bc : t.curView.le b.curView := cur ▸ ga.cur
  have ba : t.acqView.le b.acqView := acq ▸ ga.acq
  have be (j) (out : j ∉ ds) : (t.effView j).le (b.effView j) := by
    rw [List.map_fst_zip (Nat.le_of_eq len)] at keep
    exact View.trans (ga.eff j) (keep j out)
  have plain : Quiet s.heap s.heap := ⟨rfl,rfl,rfl,rfl,rfl,heap.sc,heap.fence⟩
  have weak (o : SyncOrder) (bad : o = .relaxed ∨ o = .release) :
      Observed s.heap t (ds.foldl (fun u d => Conc.attach u d m.relView) (b.acquire m.relView))
        ds vs m.relView o w := by
    obtain ⟨wx,gx⟩ := acquire wb rel
    obtain ⟨su,wu,cu,au,ru,ku,seen⟩ := attached wx rel ds
    refine ⟨st.trans (Same.trans (u := (b.acquire m.relView)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ su),
      wu,View.trans bc (View.trans gx.cur (by rw [cu]; exact View.refl _)),
      View.trans ba (View.trans gx.acq au),ru.trans regs,?_,
      fun j m => View.trans (seen j m) (View.right _ _),?_⟩
    · intro j out
      exact View.trans (be j out) (View.trans (gx.eff j)
        (join_mono (by rw [cu]; exact View.refl _) (ku j out)))
    intro nr nw; exact False.elim (bad.elim nw nr)
  have strong (o : SyncOrder) {v} (le : m.relView.le v) (bound : v.le s.heap.maxView) :
      Observed s.heap t (b.advance v) ds vs m.relView o w := by
    obtain ⟨wu,gu⟩ := advance heap.consistent wb bound
    have caught := View.trans le (View.right b.curView v)
    exact ⟨st.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,wu,
      View.trans bc gu.cur,View.trans ba gu.acq,regs,
      fun j out => View.trans (be j out) (gu.eff j),
      fun _ _ => View.trans caught (View.left _ _),fun _ _ => caught⟩
  unfold Conc.observe
  cases ord with
  | relaxed => exact ⟨_,_,via eq rfl,plain,weak _ (.inl rfl)⟩
  | release => exact ⟨_,_,via eq rfl,plain,weak _ (.inr rfl)⟩
  | acquire | acqRel => exact ⟨_,_,via eq rfl,plain,strong _ (View.refl _) rel⟩
  | seqCst =>
    have obs := strong .seqCst (View.left _ _) (View.join_le rel heap.fence)
    let u := b.advance (m.relView.join s.heap.scFenceView)
    let h := {s.heap with
        scLoc := s.heap.scLoc.join m.stamp}
    have quiet : Quiet s.heap h := ⟨rfl,rfl,rfl,rfl,rfl,View.join_le heap.sc stamp,
      heap.fence⟩
    exact ⟨h,u,via eq rfl,quiet,obs⟩

private theorem Observed.one {v d z} (obs : Observed h t u [d] [z] v ord w)
    (act : Active p types h g.log g.pools g.atoms t a) (eq : d = a.ctx.vs.size) :
    Local p g h t a u a.ctx a.inst ∧ u.regs.find? d = some z := by
  have regs : u.regs = t.regs.insert d z := obs.regs
  refine ⟨(Local.start act).move obs.same obs.cur obs.acq ?_,by rw [regs,SortedMap.find?_insert_same]⟩
  intro j lt
  have ne : j ≠ d := Nat.ne_of_lt (eq.symm ▸ lt)
  rw [regs,SortedMap.find?_insert_ne _ _ ne]
  exact ⟨rfl,obs.keep _ (fun m => ne (List.mem_singleton.mp m))⟩

private theorem Tags.observeOne {v d z} {W : WorldPerm} (old : Tags p s g bm t w t a.ctx a.inst)
    (obs : Observed h t u [d] [z] v ord W) (l : Local p g h t a u a.ctx a.inst)
    (eq : d = a.ctx.vs.size) : Tags p s g bm t w u a.ctx a.inst :=
  old.move l.regs obs.cur (fun _ lt => obs.keep _
    (fun m => Nat.ne_of_lt (eq.symm ▸ lt) (List.mem_singleton.mp m)))

theorem bind1 {b : V} (run : x.bindVs ds [b] = some y) :
    ∃ d, ds = [d] ∧ x.bindV d b = some y := by
  have len := (Ctx.bindVs_inv run).1
  cases ds with
  | nil => cases len
  | cons d ds =>
    cases ds <;> try cases len
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,bind,eq⟩ := option_bind_some run
    cases eq; exact ⟨_,rfl,bind⟩

private theorem word_bound (x : UInt64) : x.toNat < 2 ^ IntWidth.u64.bitWidth := x.toBitVec.isLt

private theorem output_local {v dep e pk}
    (src : Source p types env s g t a bm track)
    (act : Active p types s.heap g.log g.pools g.atoms t a)
    (obs : Observed s.heap t u ds vs v ord w)
    (out : Selected p env g s.heap (fun e => track → Prov.EntryValProv p s g bm v e) a.inst v e vs)
    (run : atomOut env a.ctx e ds pk dep = some y)
    (closed : e.closedIn a.ctx.names = true)
    (gain : dep = false → ord ≠ .release ∧ ord ≠ .relaxed) :
    ∃ i, Local p g s.heap t a u y i ∧ (track → Tags p s g bm t a.frameWorld u y i) := by
  cases out with
  | scalar =>
    cases pk with
    | some => cases run
    | none =>
      obtain ⟨d,rfl,bind⟩ := bind1 run
      obtain ⟨l,get⟩ := obs.one act (Ctx.bindV_inv bind).1
      exact ⟨_,l.bind bind rfl get (by assumption) trivial,
        fun h => ((src.tags h).observeOne obs l (Ctx.bindV_inv bind).1).bind bind get trivial⟩
  | @pair id x y wide =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    have len := (Ctx.bindVs_inv run).1
    cases ds with
    | nil => cases len
    | cons d ds =>
      cases ds with
      | nil => cases len
      | cons f fs =>
        cases fs <;> try cases len
        obtain ⟨_,_,run⟩ := option_bind_some run
        obtain ⟨mid,hd,hf⟩ := option_bind_some run
        obtain ⟨_,hf,eq⟩ := option_bind_some hf
        cases eq
        have d0 := (Ctx.bindV_inv hd).1
        have f0 := (Ctx.bindV_inv hf).1.trans (Ctx.bindV_size hd)
        have df : d < f := by rw [d0,f0]; exact Nat.lt_succ_self _
        have regs := obs.regs
        dsimp only [registers,List.zip,List.zipWith,List.foldl] at regs
        have l := (Local.start act).move obs.same obs.cur obs.acq (by
          intro j lt
          have jd : j < d := d0.symm ▸ lt
          have jf := Nat.ne_of_lt (Nat.lt_trans jd df)
          rw [regs,SortedMap.find?_insert_ne _ _ jf,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt jd)]
          exact ⟨rfl,obs.keep _ (by
            intro mem; rcases List.mem_cons.mp mem with eq|m
            · exact Nat.ne_of_lt jd eq
            exact jf (List.mem_singleton.mp m))⟩)
        have dx : u.regs.find? d = some (.word x) := by
          rw [regs,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt df),SortedMap.find?_insert_same]
        have fy : u.regs.find? f = some (.word y) := by rw [regs,SortedMap.find?_insert_same]
        have l' := l.bind hd rfl dx (by change _ < 2 ^ env.wordWidth.bitWidth; rw [wide]; exact word_bound _) trivial
        exact ⟨_,l'.bind hf rfl fy (by change _ < 2 ^ env.wordWidth.bitWidth; rw [wide]; exact word_bound _) trivial,fun h =>
          (((src.tags h).move l.regs obs.cur (fun j lt => obs.keep _ (by
            have jd : j < d := d0.symm ▸ lt
            intro mem; rcases List.mem_cons.mp mem with eq|m
            · exact Nat.ne_of_lt jd eq
            exact Nat.ne_of_lt (Nat.lt_trans jd df) (List.mem_singleton.mp m)))).bind hd dx trivial).bind hf fy trivial⟩
  | @ptr pid ps qs rep pd k e z decl count get id args dom atSlot own tag =>
    cases pk with
    | none => cases run
    | some pv =>
      obtain ⟨_,gd,run⟩ := option_bind_some run
      rw [decl] at gd; cases gd
      obtain ⟨_,chk,run⟩ := option_bind_some run
      have len := (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp (guard_ok chk)).1).1).trans count
      cases ds with
      | nil => cases len
      | cons d ds =>
        cases ds <;> try cases len
        obtain ⟨mid,fr,run⟩ := option_bind_some run
        obtain ⟨_,skip,run⟩ := option_bind_some run
        cases skip
        obtain ⟨_,bind,run⟩ := option_bind_some run
        cases run
        obtain ⟨_,bind,eq⟩ := option_bind_some bind
        cases eq
        change mid.bindV d (.packSlot pid ps pv 0 dep .own) = some _ at bind
        have size := (Ctx.bindV_inv bind).1
        have midSize : mid.vs = a.ctx.vs := by rw [(Ctx.fresh_inv fr).2.2]
        rw [midSize] at size
        obtain ⟨l,hit⟩ := obs.one act size
        have ref : DomLogRef g.pools g.log (a.inst.setNom .pack pv k) pid ps pv e :=
          ⟨k,qs,Inst.evalNom_set_same ..,get,id,args,dom.toDom⟩
        refine ⟨_,(l.fresh fr k).bind bind ?_ hit ⟨e,ref,atSlot⟩ ⟨e,?_⟩,?_⟩
        · rw [(fresh_names fr).2,ValTy.closedIn,NomScope.memNom_add_same]
          exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨rfl,closed⟩,rfl⟩
        case refine_3 =>
          intro enabled
          apply (((src.tags enabled).observeOne obs l size).fresh l fr k).bind bind hit
          intro j e' nom hit'
          rw [Inst.evalNom_set_same] at nom
          cases nom; cases get.symm.trans hit'
          apply Prov.EntryValProv.mono_view (tag enabled)
          cases dep
          · exact obs.gain (gain rfl).1 (gain rfl).2
          exact obs.seen d (.head _)
        cases dep
        · have le := obs.gain (gain rfl).1 (gain rfl).2
          exact ⟨⟨k,qs,Inst.evalNom_set_same ..,get,id,args,dom.mono_view le⟩,atSlot,own.mono le⟩
        · have le := obs.seen d (.head _)
          exact ⟨⟨k,qs,Inst.evalNom_set_same ..,get,id,args,dom.mono_view le⟩,atSlot,own.mono le⟩

end Observation

/-! ## Heap preservation for metadata changes and publication -/
section HeapStep
variable {u : ThreadState} {b : AtomicObjectEntry} {k : Nat} {i : Inst}

theorem Quiet.max (q : Quiet h h') : h'.maxView = h.maxView := by
  rw [ViewHeap.maxView,q.msgs]; rfl

theorem Quiet.consistent (q : Quiet h h') (c : h.Consistent ww) : h'.Consistent ww := by
  constructor
  · rw [q.raw]; exact c.geometry
  · rw [q.msgs]; exact c.ordered
  · rw [q.raw,q.msgs]; exact c.targets
  · unfold ViewHeap.maxTs
    rw [q.raw,q.msgs,q.max]; exact c.coherent

theorem Quiet.then_sent {z} (q : Quiet h h') (sn : Sent ww h' z m) : Sent ww h z m := by
  have wr := sn.write
  rw [q.raw] at wr
  refine ⟨wr,sn.msgs.trans (by rw [q.msgs]),sn.phases.trans q.phases,?_,?_,sn.atomic,sn.consistent,
    fun _ => sn.fence (q.max.symm ▸ q.fence),fun _ => sn.sc (q.max.symm ▸ q.sc),
    sn.init.trans q.init,sn.origins.trans q.origins⟩
  · rw [← q.phases]; exact sn.phase
  · unfold ViewHeap.maxTsRange; rw [← q.max]; exact sn.time

private theorem atomic_ext {ty elem} (ext : PackLogExt g.log log)
    (enc : AtomicEncoding p h g.log g.pools g.atoms m ty elem) :
    AtomicEncoding p h log g.pools g.atoms m ty elem := by
  cases ty with
  | scalar | pair128 => exact enc
  | ptr =>
    obtain ⟨j,e,pd,a,r,ty,get,sat,id,dom,disc,rep,sb,vis,ok⟩ := enc
    refine ⟨j,e,pd,a,r,ty,ext.lookup get,sat.mono_log ext,id,dom,disc,rep,sb,vis.mono_log ext,?_⟩
    intro live
    obtain ⟨read,ptr,values⟩ := ok live
    exact ⟨read,ptr,fun j v x gt gx => (values j v x gt gx).mono_log ext⟩

private theorem refl_changes {raw raw' : RawHeap} (eq : raw' = raw) : Changes 0 0 0 raw raw' := by
  subst raw'
  refine ⟨rfl,rfl,?_⟩
  induction raw.blocks with
  | nil => trivial
  | cons b bs ih => exact ⟨same_block _,ih⟩

theorem schema_ok (wf : ConcStateWf p types s) (idx : index p = some env) :
    schemaOK env = true := by
  have h := wf.verified
  rw [verifyProg,idx] at h
  dsimp only at h
  cases sc : schemaOK env with
  | true => rfl
  | false => rw [sc] at h; cases h

structure HeapStep (p : Prog) (g : ConcGhost) (s : ConcState) (a : Activation)
    (h : ViewHeap) (v : View) : Prop where
  inc : s.heap.maxView.le h.maxView
  frame : ∃ P, PoolFrame p g s.heap h P
  heap : ∀ log, PackLogExt g.log log → ConcPackLogWf p g.pools log →
    ConcHeapSat p {s with heap := h} log g.pools g.atoms g.globalWorld
  witness : ∀ k b m, g.atoms.find? k = some b → m ∈ h.msgs →
    m.matchesObject b.loc b.phase.off b.phase.width k = true →
    m ∈ s.heap.msgs ∨ (Ticket a.frameWorld b ∧ m.stamp.le v ∧ m.relView.le v)

theorem quiet_step (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (sc : schemaOK env = true) (q : Quiet s.heap h) (a : Activation) (v : View) :
    HeapStep p g s a h v := by
  have ch := refl_changes q.raw
  have inc : s.heap.maxView.le h.maxView := by rw [q.max]; exact View.refl _
  have f : PoolFrame p g s.heap h (fun _ _ => True) := by
    refine pool_frame ok ⟨ch.geometry,q.consistent (ok.heap _ (packLogExt_refl _) ok.history).consistent,
      fun _ _ _ => by rw [ViewHeap.maxTs,q.max]; rfl,fun _ _ _ _ => by rw [q.raw],
      fun _ _ _ _ eq => ⟨_,by rw [q.raw]; exact eq⟩,by intros; trivial,by intros; trivial,by intros; trivial,
      by intros; trivial,
      fun pid pe sync get mode elems sub disj inner prod =>
        ConcStateWf.pool_roOwned_subset_factor ok get mode sub disj prod,?_⟩
    intro j cl decl
    exact ⟨env,idx,Static.layout_of_get idx sc ((index_layouts idx _).trans decl)⟩
  refine ⟨inc,⟨_,f⟩,?_,fun _ _ _ _ mem _ => .inl (q.msgs ▸ mem)⟩
  intro log le history
  have old := ok.heap log le history
  refine ⟨old.toFreshKeys,f.consistent,by rw [q.raw]; exact old.code,history,by rw [q.raw]; exact old.heap,
    f.loans inc ch.1 old.heap.statics old.loans,?_,by rw [q.phases]; exact old.atomicSlots,old.positive,
    by rw [q.raw]; exact old.water,View.trans q.fence inc,View.trans q.sc inc,
    fun j v hit => View.trans (old.sliceInitBound j v (q.init ▸ hit)) inc,
    fun j v hit => View.trans (old.fieldOriginsBound j v (q.origins ▸ hit)) inc,old.featSound⟩
  have tab := old.atomic
  constructor
  · rw [q.msgs,q.phases]; exact tab.generation
  · rw [q.phases]; exact tab.activeGen
  · rw [q.phases]; exact tab.active
  · rw [q.phases]; exact tab.objects
  · unfold ViewHeap.maxTsRange; rw [q.msgs,q.raw,q.max]; exact tab.latest
  · rw [q.msgs]; exact tab.shape
  intro j b get m mem matchM
  obtain ⟨sz,bound,enc⟩ := tab.messages _ _ get _ (q.msgs ▸ mem) matchM
  exact ⟨sz,View.trans bound inc,f.encoding ch enc⟩

private theorem sent_step (ok : ConcGhost.Valid p types s env g) (idx : index p = some env)
    (sc : schemaOK env = true) (sn : Sent p.wordWidth s.heap h m) (get : g.atoms.find? k = some b)
    (obj : m.matchesObject b.loc b.phase.off b.phase.width k = true)
    (rel : m.relView.le s.heap.maxView)
    (enc : AtomicEncoding p s.heap g.log g.pools g.atoms m b.ty b.elem)
    (ticket : Ticket a.frameWorld b) (stamp : m.stamp.le u.curView) (seen : m.relView.le u.curView) :
    HeapStep p g s a h u.curView := by
  have f := sn.frame ok idx sc
  have ch := write_changes sn.write
  refine ⟨sn.inc,⟨_,f⟩,?_,?_⟩
  · intro log ext history
    have old := ok.heap log ext history
    refine ⟨old.toFreshKeys,sn.consistent,by rw [ch.2.1]; exact old.code,history,ch.heap old.heap sn.consistent.geometry,
      f.loans sn.inc ch.1 old.heap.statics old.loans,sn.table f old.atomic get obj rel (atomic_ext ext enc),
      by rw [sn.phases]; exact old.atomicSlots,old.positive,by rw [ch.water]; exact old.water,
      sn.fence old.fence,sn.sc old.sc,
      fun j v hit => View.trans (old.sliceInitBound j v (sn.init ▸ hit)) sn.inc,
      fun j v hit => View.trans (old.fieldOriginsBound j v (sn.origins ▸ hit)) sn.inc,old.featSound⟩
  intro j a z ga mem matchZ
  rw [sn.msgs] at mem
  rcases List.mem_cons.mp mem with rfl | old
  · have eq := (match_info matchZ).2.2.2.symm.trans (match_info obj).2.2.2
    rw [eq,get] at ga; cases ga
    exact .inr ⟨ticket,stamp,seen⟩
  exact .inl old

end HeapStep

structure Bounds (h : ViewHeap) (t : ThreadState) : Prop where
  release : t.relView.le t.curView
  current : t.curView.le t.acqView
  acquire : t.acqView.le h.maxView

theorem bounds_of (q : Quiet h h') (wf : ViewWf h t w) : Bounds h' t :=
  ⟨wf.release,wf.current,q.max.symm ▸ wf.acquire⟩

structure Context (p : Prog) (types : ProgTypes) (env : Env) (ft : FuncTypes) (g : ConcGhost)
    (s : ConcState) (t : ThreadState) (a : Activation) (w : WorldPerm) : Prop where
  valid : ConcGhost.Valid p types s env g
  index : index p = some env
  schema : schemaOK env = true
  act : Active p types s.heap g.log g.pools g.atoms t a
  agree : ft.Agrees a.ctx
  views : ViewWf s.heap t w
  collected : collectProgTypes p = some types
  func : types.get t.funcId = some ft

/-! ## Execution of the ten effect constructors -/
section Execution
variable {ft : FuncTypes} {u : ThreadState} {i : Inst} {ord : SyncOrder}
  {bs : List UInt8} {b : AtomicObjectEntry} {k : Nat} {e : E}
  {mmio : MmioOracle} {c : SchedChoice} {op : EffectOp}

theorem Context.heap (ctx : Context p types env ft g s t a w) :
    ConcHeapSat p s g.log g.pools g.atoms g.globalWorld :=
  ctx.valid.heap _ (packLogExt_refl _) ctx.valid.history

theorem Context.quiet (ctx : Context p types env ft g s t a w) :
    Quiet s.heap s.heap := ⟨rfl,rfl,rfl,rfl,rfl,ctx.heap.sc,ctx.heap.fence⟩

private theorem final_advance {stamp : View} (l : Local p g s.heap t a u x i)
    (wf : ViewWf s.heap u w) (inc : s.heap.maxView.le h.maxView) (bound : stamp.le h.maxView) :
    Local p g s.heap t a (u.wrote stamp) x i ∧ Bounds h (u.wrote stamp) := by
  have grow : Growth u (u.wrote stamp) :=
    ⟨View.left _ _,View.left _ _,fun j => by
      change (u.deps.get j).le ((u.deps.grow (View.left _ stamp)).get j)
      rw [RegDep.get_grow]; exact View.refl _⟩
  have same : Same u (u.wrote stamp) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨l.grow same grow rfl,View.trans wf.release (View.left _ _),
    join_mono wf.current (View.refl stamp),View.join_le (View.trans wf.acquire inc) bound⟩

private theorem publish (ctx : Context p types env ft g s t a w)
    (obj : Site p env ft g s.heap t a r ty e k b)
    (l : Local p g s.heap t a u x i) (wf : ViewWf s.heap u w) (q : Quiet s.heap h)
    (prep : Prepared p g s.heap t b ord bs) :
    ∃ h' z m, Conc.publish {s with heap := h} u r ord bs = some ({s with heap := h'},z,m) ∧
      Sent p.wordWidth s.heap h' m ∧ m.loc = b.loc ∧ m.off = b.phase.off ∧ m.bytes.length = (ty.byteWidth p.wordWidth) ∧
      HeapStep p g s a h' z.curView ∧ Local p g s.heap t a z x i ∧ Bounds h' z ∧
      z.regs = u.regs ∧ Growth u z ∧ m.matchesObject b.loc b.phase.off b.phase.width k = true ∧
      m.bytes = bs ∧ (Releasing ord = true → t.curView.le m.relView) := by
  obtain ⟨_,_,_,vr⟩ := obj.address
  have ptr := obj.obj.ptr
  have ptr' : u.ptr r = some (b.loc,b.phase.off) := by
    rw [ThreadState.ptr,l.regs _ _ vr]; exact ptr
  obtain ⟨ph,look,id⟩ := obj.obj.phase
  have look' : h.phases.lookupObject b.loc b.phase.off bs.length = some ph := by
    rw [q.phases,prep.1,obj.width]; exact look
  have ob : Object h u r b.phase.width k b.loc b.phase.off :=
    ⟨ptr',ph,by rw [← prep.1]; exact look',id⟩
  obtain ⟨old,mem,matchM,_,read⟩ := ctx.heap.atomic.latest _ _ obj.entry
  have hc := q.consistent ctx.heap.consistent
  obtain ⟨s',z,m,run,_⟩ := ob.publish (s := {s with heap := h}) hc
    (by change old ∈ h.msgs; rw [q.msgs]; exact mem) matchM
    (by change h.raw.readBytes _ _ _ = _; rw [q.raw]; exact read) ord prep.1
  let sc := decide (ord = .seqCst)
  let v := if sc then u.advance h.scFenceView else u
  have step : Same u v ∧ v.regs = u.regs ∧ ViewWf s.heap v w ∧ Growth u v := by
    unfold v
    split
    · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,
        advance ctx.heap.consistent wf q.fence⟩
    exact ⟨.refl _,rfl,wf,View.refl _,View.refl _,fun _ => View.refl _⟩
  obtain ⟨sv,rv,wv,gv⟩ := step
  let rel := if Releasing ord then v.curView.join v.relView else v.relView
  have relLe : rel.le s.heap.maxView := by
    apply View.trans _ wv.acquire
    unfold rel
    split
    · exact View.join_le wv.current (View.trans wv.release wv.current)
    exact View.trans wv.release wv.current
  have pos : 0 < bs.length := by
    rw [prep.1,← (match_info matchM).2.2.1]; exact old.nonempty
  have send : ∃ h' m, h.writeAtomic u.tid b.loc b.phase.off bs pos ph.phaseId rel sc = some (h',m) := by
    obtain ⟨_,eq,rest⟩ := option_bind_some run
    rw [ptr'] at eq; cases eq
    obtain ⟨_,eq,rest⟩ := option_bind_some rest
    change h.phases.lookupObject _ _ _ = _ at eq
    rw [look'] at eq; cases eq
    dsimp only at rest
    rw [dite_eq_left pos] at rest
    obtain ⟨⟨h',m⟩,write,_⟩ := option_bind_some rest
    exact ⟨h',m,by cases ord <;> exact write⟩
  obtain ⟨h',m,write⟩ := send
  obtain ⟨sn,eq,matchN⟩ := sent hc write
  have sn' := q.then_sent sn
  let dep := m.stamp
  let z := v.wrote m.stamp
  have stamp : m.stamp.le h'.maxView := by rw [sn'.max]; exact View.right _ _
  have bound : dep.le h'.maxView := stamp
  have grow : Growth v z :=
    ⟨View.left _ _,View.left _ _,fun j => by
      change (v.deps.get j).le ((v.deps.grow (View.left _ dep)).get j)
      rw [RegDep.get_grow]; exact View.refl _⟩
  have caught : m.relView.le z.curView := by
    rw [eq]
    have eff : v.curView.le z.curView := grow.cur
    have released := View.trans wv.release grow.cur
    unfold rel
    split
    · exact View.join_le eff released
    exact released
  have bytes : m.bytes = bs := by
    unfold ViewHeap.writeAtomic at write
    split at write
    · obtain ⟨_,_,res⟩ := map_some write; cases res; rfl
    cases write
  have gain : Releasing ord = true → t.curView.le m.relView := by
    intro release
    rw [eq]
    unfold rel
    rw [ite_eq_left release]
    exact View.trans (View.trans l.cur gv.cur) (View.left _ _)
  have enc := prep.2 m bytes gain
  have last := final_advance (l.grow sv gv rv) wv sn'.inc bound
  obtain ⟨ml,mo,mn,_⟩ := match_info matchN
  rw [prep.1,id] at matchN
  refine ⟨h',z,m,?_,sn',ml,mo,mn.trans (prep.1.trans obj.width),?_,last.1,last.2,rv,gv.trans grow,matchN,bytes,gain⟩
  · unfold Conc.publish
    apply via ptr'
    apply via look'
    dsimp only
    rw [dite_eq_left pos]
    cases ord <;> exact via write rfl
  exact sent_step ctx.valid ctx.index ctx.schema sn' obj.entry matchN (eq.symm ▸ relLe) enc
    obj.ticket (View.right _ _) caught

def Broadcast (s : ConcState) (t : ThreadState) (ts : SortedMap Nat ThreadState) :=
  ∀ k, ts.find? k = (s.threads.find? k).map (fun b =>
    if b.completed.isNone then b.acquire (t.advance t.acqView).curView else b)

def Executed (p : Prog) (g : ConcGhost) (s : ConcState) (t : ThreadState)
    (a : Activation) (y : Ctx) (result : Option Conc.Change) :=
  ∃ h u ev i ts, result = some ({s with heap := h, threads := ts},u,ev) ∧
    HeapStep p g s a h u.curView ∧ Local p g s.heap t a u y i ∧ Bounds h u ∧
    (ts = s.threads ∨ Broadcast s t ts)

/-- Retain the publication and the authorizing frame slots together, indexed
by the byte range named in the concrete event. -/
private def Publication (ww : WordWidth) (h h' : ViewHeap) (w : WorldPerm) (l o n : Nat) :=
  ∃ m, Sent ww h h' m ∧ m.loc = l ∧ m.off = o ∧ m.bytes.length = n ∧ AtomicRange w l o n

private def AtomicAccess (h : ViewHeap) (w : WorldPerm) (l o n : Nat) :=
  0 < n ∧ l < h.raw.nextLoc ∧ AtomicRange w l o n

private inductive EffectChange (ww : WordWidth) (h h' : ViewHeap) (w : WorldPerm) : ConcAction → Prop where
  | pure : Quiet h h' → EffectChange ww h h' w .pure
  | io {x : UInt64} : Quiet h h' → EffectChange ww h h' w (.io x)
  | mmio {x : MmioEvent} : Quiet h h' → EffectChange ww h h' w (.mmio x)
  | fence {kind : FenceKind} : Quiet h h' → EffectChange ww h h' w (.fence kind)
  | load {l o n : Nat} {ord : SyncOrder} {ts : Nat} :
      AtomicAccess h w l o n → Quiet h h' → EffectChange ww h h' w (.atomicLoad l o n ord ts)
  | fail {l o n : Nat} {so fo : SyncOrder} {rts wts : Nat} :
      AtomicAccess h w l o n → Quiet h h' → EffectChange ww h h' w (.atomicCas l o n so fo false rts wts)
  | store {l o n : Nat} {ord : SyncOrder} {ts : Nat} :
      Publication ww h h' w l o n → EffectChange ww h h' w (.atomicStore l o n ord ts)
  | rmw {l o n : Nat} {ord : SyncOrder} {rts wts : Nat} :
      Publication ww h h' w l o n → EffectChange ww h h' w (.atomicRmw l o n ord rts wts)
  | cas {l o n : Nat} {so fo : SyncOrder} {rts wts : Nat} :
      Publication ww h h' w l o n → EffectChange ww h h' w (.atomicCas l o n so fo true rts wts)

private def Update (p : Prog) (types : ProgTypes) (g : ConcGhost) (s : ConcState)
    (t : ThreadState) (op : EffectOp) (bm : Placement.ByteMap) (h : ViewHeap) (ev : ConcAction) :=
  Quiet s.heap h ∨ ∃ m k b enc, Sent p.wordWidth s.heap h m ∧ g.atoms.find? k = some b ∧
    m.matchesObject b.loc b.phase.off b.phase.width k = true ∧
    (∀ (r : ThreadState) next, r.regs = t.regs → r.funcId = t.funcId →
      r.expr = .step (.effect op) next → Prov.StepEncoding p types r enc) ∧
    Placement.Published m.loc m.off m.bytes.length m.isAtomic ev ∧
    Placement.Encoded p.wordWidth s.heap.raw s.heap.raw enc m.bytes m.bytes ∧
    MsgTags p s g bm b m (enc.labels p.wordWidth m.bytes)

private theorem Payload.sent {enc : Placement.Encoding}
    (payload : Payload p s g bm t b ord bs enc)
    (bytes : m.bytes = bs) (gain : Releasing ord = true → t.curView.le m.relView) :
    Placement.Encoded p.wordWidth s.heap.raw s.heap.raw enc m.bytes m.bytes ∧
    MsgTags p s g bm b m (enc.labels p.wordWidth m.bytes) :=
  ⟨by rw [bytes]; exact payload.1,payload.2 m bytes gain⟩

private def ExecutedWithDelta (p : Prog) (types : ProgTypes) (bm : Placement.ByteMap)
    (track : Prop) (op : EffectOp) (g : ConcGhost) (s : ConcState) (t : ThreadState)
    (a : Activation) (y : Ctx) (result : Option Conc.Change) :=
  ∃ h u ev i ts, result = some ({s with heap := h, threads := ts},u,ev) ∧
    HeapStep p g s a h u.curView ∧ Local p g s.heap t a u y i ∧ Bounds h u ∧
    EffectChange p.wordWidth s.heap h a.frameWorld ev ∧
    (ts = s.threads ∨ ev = .fence .globalExpedited ∧ Broadcast s t ts) ∧
    (track → Tags p s g bm t a.frameWorld u y i ∧ Update p types g s t op bm h ev)

private theorem local_done {result : Option Conc.Change} {ev : ConcAction}
    (run : result = some ({s with heap := h},u,ev))
    (step : HeapStep p g s a h u.curView)
    (l : Local p g s.heap t a u y i) (bound : Bounds h u) :
    EffectChange p.wordWidth s.heap h a.frameWorld ev →
    (track → Tags p s g bm t a.frameWorld u y i ∧ Update p types g s t op bm h ev) →
    ExecutedWithDelta p types bm track op g s t a y result :=
  fun change tags => ⟨_,_,_,_,_,run,step,l,bound,change,.inl rfl,tags⟩

private theorem quiet_done {result : Option Conc.Change} {ev : ConcAction} (ctx : Context p types env ft g s t a w)
    (run : result = some ({s with heap := h},u,ev))
    (q : Quiet s.heap h) (l : Local p g s.heap t a u y i) (wf : ViewWf s.heap u w)
    (kind : Quiet s.heap h → EffectChange p.wordWidth s.heap h a.frameWorld ev)
    (tags : track → Tags p s g bm t a.frameWorld u y i) :
    ExecutedWithDelta p types bm track op g s t a y result :=
  local_done run (quiet_step ctx.valid ctx.index ctx.schema q a _) l (bounds_of q wf) (kind q)
    (fun h => ⟨tags h,.inl q⟩)

private theorem guard_true {b : Bool} (ok : b = true) : (guard b : Option Unit) = some () := by
  rw [ok]; rfl

private theorem scalar_site {o cap sync width}
    (ctx : Context p types env ft g s t a w)
    (run : atom env a.ctx (.scalar width) r o cap sync none = some e) :
    ∃ k b, Site p env ft g s.heap t a r (.scalar width) e k b ∧
      AtomicRange a.frameWorld b.loc b.phase.off b.phase.width := by
  obtain ⟨k,b,acc,elem,slots,tk,reg⟩ := access_range ctx.act ctx.heap.consistent.geometry ctx.heap.atomic run
  exact ⟨k,b,⟨acc,elem,tk,reg,(ctx.heap.atomic.objects _ _ acc.entry).2.2.1,
    fun _ _ _ bad => nomatch bad⟩,slots⟩

private theorem pick_latest (ctx : Context p types env ft g s t a w)
    (obj : Site p env ft g s.heap t a r ty e k b) (ord : SyncOrder) :
    ∃ m, Conc.pick s.heap t r (ty.byteWidth p.wordWidth) 0 ord = some m ∧
      m.matchesObject b.loc b.phase.off (ty.byteWidth p.wordWidth) k = true ∧
      m.ts = s.heap.maxTsRange b.loc b.phase.off (ty.byteWidth p.wordWidth) := by
  obtain ⟨m,mem,matchM,latest,_⟩ := ctx.heap.atomic.latest _ _ obj.entry
  rw [obj.width] at matchM latest
  exact ⟨m,obj.obj.pick_zero ctx.heap.consistent ctx.views ctx.heap.sc ctx.heap.fence mem
    matchM latest ord,matchM,latest⟩

private theorem picked_data {ts} (src : Source p types env s g t a bm track)
    (ctx : Context p types env ft g s t a w)
    (obj : Site p env ft g s.heap t a r ty e k b)
    (slots : AtomicRange a.frameWorld b.loc b.phase.off b.phase.width)
    (pick : Conc.pick s.heap t r (ty.byteWidth p.wordWidth) ts ord = some m) :
    m ∈ s.heap.msgs ∧ m.relView.le s.heap.maxView ∧ m.loc = b.loc ∧ m.off = b.phase.off ∧
    AtomicAccess s.heap a.frameWorld m.loc m.off (ty.byteWidth p.wordWidth) ∧
    ∃ vs, Conc.atomRead p.wordWidth ft s.heap.raw r ty m.bytes = some vs ∧
      Selected p env g s.heap (fun e => track → Prov.EntryValProv p s g bm m.relView e) a.inst m.relView e vs := by
  obtain ⟨mem,matchM⟩ := obj.obj.picked pick
  obtain ⟨loc,off,len,_⟩ := match_info matchM
  rw [← obj.width] at matchM
  obtain ⟨_,rel,enc⟩ := ctx.heap.atomic.messages _ _ obj.entry _ mem matchM
  refine ⟨mem,rel,loc,off,⟨len ▸ m.nonempty,(ctx.heap.consistent.targets m mem).1,?_⟩,
    read_data src mem matchM ctx.valid ctx.index obj enc⟩
  rw [loc,off,← obj.width]; exact slots

private theorem output_len {R vs v pk dep}
    (data : Selected p env g h R i v e vs) {ds}
    (run : atomOut env x e ds pk dep = some y) : ds.length = vs.length := by
  cases data with
  | scalar =>
    cases pk with
    | none => exact (Ctx.bindVs_inv run).1
    | some => cases run
  | pair =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (Ctx.bindVs_inv run).1
  | ptr decl count =>
    cases pk with
    | none => cases run
    | some =>
      obtain ⟨_,get,run⟩ := option_bind_some run
      rw [decl] at get; cases get
      obtain ⟨_,gd,_⟩ := option_bind_some run
      exact (Nat.beq_eq.mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp (guard_ok gd)).1).1).trans count

private theorem observe_out {ds vs pk dep} (src : Source p types env s g t a bm track)
    (ctx : Context p types env ft g s t a w)
    (obj : Site p env ft g s.heap t a r ty e k b)
    (mem : m ∈ s.heap.msgs) (rel : m.relView.le s.heap.maxView)
    (data : Selected p env g s.heap (fun e => track → Prov.EntryValProv p s g bm m.relView e) a.inst m.relView e vs)
    (run : atomOut env a.ctx e ds pk dep = some y)
    (gain : dep = false → ord ≠ .release ∧ ord ≠ .relaxed) :
    ∃ h u i, Conc.observe s t r ord m ds vs = some ({s with heap := h},u) ∧
      Quiet s.heap h ∧ ViewWf s.heap u w ∧ Local p g s.heap t a u y i ∧
      (track → Tags p s g bm t a.frameWorld u y i) := by
  obtain ⟨h,u,eq,q,obs⟩ := observe ctx.views ctx.heap mem rel r ord (output_len data run)
  obtain ⟨_,_,_,reg⟩ := obj.address
  have closed := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (ctx.act.valsClosed _ _ reg)).1).1
  obtain ⟨i,l,tags⟩ := output_local src ctx.act obs data run closed gain
  exact ⟨h,u,i,eq,q,obs.wf,l,tags⟩

private theorem load_sound (src : Source p types env s g t a bm track)
    {o cap sync auth feat ds pk scope}
    (ctx : Context p types env ft g s t a w)
    (choice : c.pickTs = 0 ∨ (Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs ord).isSome = true)
    (run : effects env a.ctx (.atomicLoad ty ord scope r o cap sync auth feat ds pk) = some y) :
    ExecutedWithDelta p types bm track (.atomicLoad ty ord scope r o cap sync auth feat ds pk) g s t a y
      (Conc.effect p.wordWidth ft mmio c s t (.atomicLoad ty ord scope r o cap sync auth feat ds pk)) := by
  obtain ⟨e,atom,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨valid,author⟩ := (Bool.and_eq_true _ _).mp (guard_ok gd)
  obtain ⟨k,b,obj,slots⟩ := site ctx.valid ctx.index ctx.act ctx.agree atom author
  have found : ∃ m, Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs ord = some m := by
    rcases choice with zero|yes
    · rw [zero]; obtain ⟨m,pick,_⟩ := pick_latest ctx obj ord; exact ⟨m,pick⟩
    exact is_some.mp yes
  obtain ⟨m,pick⟩ := found
  obtain ⟨mem,rel,_,_,access,vs,read,data⟩ := picked_data src ctx obj slots pick
  obtain ⟨h,u,i,obs,q,wf,l,tags⟩ := observe_out (ord := ord) src ctx obj mem rel data run
    (by intro dep; cases ord <;> cases valid <;> cases dep <;> exact ⟨by decide,by decide⟩)
  refine quiet_done ctx (ev := .atomicLoad m.loc m.off (ty.byteWidth p.wordWidth) ord m.ts) ?_ q l wf
    (EffectChange.load access) tags
  exact via pick (via read (via obs rfl))

private theorem store_sound (src : Source p types env s g t a bm track)
    {o vs cap sync auth feat scope}
    (ctx : Context p types env ft g s t a w)
    (run : effects env a.ctx (.atomicStore ty ord scope r o vs cap sync auth feat) = some y) :
    ExecutedWithDelta p types bm track (.atomicStore ty ord scope r o vs cap sync auth feat) g s t a y
      (Conc.effect p.wordWidth ft mmio c s t (.atomicStore ty ord scope r o vs cap sync auth feat)) := by
  obtain ⟨e,atom,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  cases run
  obtain ⟨g1,input⟩ := (Bool.and_eq_true _ _).mp (guard_ok gd)
  obtain ⟨g2,author⟩ := (Bool.and_eq_true _ _).mp g1
  obtain ⟨k,b,obj,slots⟩ := site ctx.valid ctx.index ctx.act ctx.agree atom author
  have release : ∀ pid ps, ty = .ptr pid ps → Releasing ord = true := by
    rintro pid ps rfl
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp g2).2 with rfl | rfl <;> rfl
  obtain ⟨xs,bs,regs,write,prep,payload⟩ := input_data src ctx.valid ctx.index ctx.act obj release input
  obtain ⟨h,u,m,pub,sn,ml,mo,mn,step,l,bound,same,growth,matchN,bytes,gain⟩ :=
    publish ctx obj (Local.start ctx.act) ctx.views ctx.quiet prep
  refine local_done (ev := .atomicStore m.loc m.off (ty.byteWidth p.wordWidth) ord m.ts) ?_ step l bound
    (.store ⟨m,sn,rfl,rfl,mn,by rw [ml,mo,← obj.width]; exact slots⟩) ?_
  · exact via regs (via write (via pub rfl))
  intro enabled
  refine ⟨(src.tags enabled).grow same growth,.inr ⟨m,k,b,_,sn,obj.entry,matchN,?_,
    ⟨sn.atomic,rfl,rfl,mn.symm⟩,(payload enabled).sent bytes gain⟩⟩
  intro t' next rg fn pc
  rw [Prov.StepEncoding,pc]
  exact ⟨ft,xs,fn.symm ▸ ctx.func,by rw [rg]; exact regs,rfl⟩

private theorem rmw_sound (src : Source p types env s g t a bm track)
    {op width scope o v dst cap sync}
    (ctx : Context p types env ft g s t a w)
    (run : effects env a.ctx (.atomicRmw op width ord scope r o v dst cap sync) = some y) :
    ExecutedWithDelta p types bm track (.atomicRmw op width ord scope r o v dst cap sync) g s t a y
      (Conc.effect p.wordWidth ft mmio c s t (.atomicRmw op width ord scope r o v dst cap sync)) := by
  obtain ⟨e,atom,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have reg := of_decide_eq_true ((Bool.and_eq_true _ _).mp (guard_ok gd)).2
  obtain ⟨arg,word⟩ := scalar_word ctx.act reg
  obtain ⟨k,b,obj,slots⟩ := scalar_site ctx atom
  obtain ⟨m,pick,matchM,latest⟩ := pick_latest ctx obj ord
  obtain ⟨loc,off,_⟩ := match_info matchM
  have last : (m.ts == s.heap.maxTsRange m.loc m.off width.byteWidth) = true := by
    rw [loc,off]; exact Nat.beq_eq.mpr latest
  obtain ⟨mem,matchB⟩ := obj.obj.picked pick
  rw [← obj.width] at matchB
  obtain ⟨_,rel,enc⟩ := ctx.heap.atomic.messages _ _ obj.entry _ mem matchB
  have kind : b.ty = .scalar width := obj.kind
  rw [kind] at enc
  obtain ⟨shape,x,bytes⟩ := enc
  let old := width.trunc64 x
  have read : decodeWidth width m.bytes = some old := by rw [bytes]; exact decodeWidth_encodeWidth ..
  let vals := dst.toList.map (fun _ => RawVal.word old)
  have len : dst.toList.length = vals.length := (List.length_map _).symm
  obtain ⟨h,u,obs,q,wit⟩ := observe ctx.views ctx.heap mem rel r ord len
  have both : Local p g s.heap t a u y a.inst ∧ (track → Tags p s g bm t a.frameWorld u y a.inst) := by
    cases dst with
    | none =>
      cases run
      have l := (Local.start ctx.act).move wit.same wit.cur wit.acq (fun j _ =>
        ⟨by rw [wit.regs]; rfl,wit.keep _ (by intro m; cases m)⟩)
      exact ⟨l,fun h => (src.tags h).move l.regs wit.cur (fun j _ => wit.keep j (fun m => nomatch m))⟩
    | some d =>
      obtain ⟨_,bind,eq⟩ := option_bind_some run
      cases eq
      obtain ⟨l,get⟩ := wit.one ctx.act (Ctx.bindV_inv bind).1
      exact ⟨l.bind bind rfl get (truncated width x) trivial,
        fun h => ((src.tags h).observeOne wit l (Ctx.bindV_inv bind).1).bind bind get trivial⟩
  obtain ⟨l,tags⟩ := both
  have prep : Prepared p g s.heap t b ord (encodeWidth width (evalAtomicRmwOp width op old arg)) := by
    refine ⟨(encodeWidth_length ..).trans obj.width.symm,?_⟩
    intro m bytes _
    rw [kind]; exact ⟨shape,_,bytes⟩
  obtain ⟨h',z,m',pub,sn,ml,mo,mn,step,l',bound,same,growth,matchN,_⟩ := publish ctx obj l wit.wf q prep
  refine local_done (ev := .atomicRmw m.loc m.off width.byteWidth ord m.ts m'.ts) ?_ step l' bound
    (.rmw ⟨m',sn,ml.trans loc.symm,mo.trans off.symm,mn,?_⟩) ?_
  · exact via pick (via (guard_true last) (via read (via word (via obs (via pub rfl)))))
  · rw [loc,off]; rw [obj.width] at slots; exact slots
  intro enabled
  refine ⟨(tags enabled).grow same growth,.inr ⟨m',k,b,.plain,sn,obj.entry,matchN,?_,
    ⟨sn.atomic,loc.trans ml.symm,off.trans mo.symm,mn.symm⟩,.plain _,
    plainTags rfl (by rw [kind]; intro _ _ bad; cases bad)⟩⟩
  intro t' next _ _ pc
  rw [Prov.StepEncoding,pc]

private theorem numbered {d n} (small : n < 2 ^ env.wordWidth.bitWidth)
    (l : Local p g s.heap t a u x i) (bind : x.bindV d env.word = some y)
    (bound : Bounds h u) :
    Local p g s.heap t a (u.number d n) y i ∧ Bounds h (u.number d n) :=
  ⟨l.set bind rfl (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small) trivial,bound.release,bound.current,bound.acquire⟩

private theorem cas_sound (src : Source p types env s g t a bm track)
    {weak succ fail scope o exp des ds d cap sync auth feat pk}
    (ctx : Context p types env ft g s t a w)
    (choice : CasChoice p s t c ty weak succ fail r exp)
    (run : effects env a.ctx (.atomicCas ty weak succ fail scope r o exp des ds d cap sync auth feat pk) = some y) :
    ExecutedWithDelta p types bm track
      (.atomicCas ty weak succ fail scope r o exp des ds d cap sync auth feat pk) g s t a y
      (Conc.effect p.wordWidth ft mmio c s t (.atomicCas ty weak succ fail scope r o exp des ds d cap sync auth feat pk)) := by
  obtain ⟨e,atom,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨mid,out,bind⟩ := option_bind_some run
  obtain ⟨g1,desired⟩ := (Bool.and_eq_true _ _).mp (guard_ok gd)
  obtain ⟨g2,expected⟩ := (Bool.and_eq_true _ _).mp g1
  obtain ⟨g3,author⟩ := (Bool.and_eq_true _ _).mp g2
  obtain ⟨valid,order⟩ := (Bool.and_eq_true _ _).mp g3
  obtain ⟨k,b,obj,slots⟩ := site ctx.valid ctx.index ctx.act ctx.agree atom author
  have release : ∀ pid ps, ty = .ptr pid ps → Releasing succ = true := by
    rintro pid ps rfl
    rcases of_decide_eq_true order with rfl | rfl | rfl <;> rfl
  obtain ⟨expectedVals,_,expectedGet,_⟩ := input_data src ctx.valid ctx.index ctx.act obj release expected
  have found : ∃ m, Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs .relaxed = some m := by
    rcases choice with zero|⟨m,pick,_⟩
    · rw [zero]; obtain ⟨m,pick,_⟩ := pick_latest ctx obj .relaxed; exact ⟨m,pick⟩
    exact ⟨m,pick⟩
  obtain ⟨m,pick⟩ := found
  obtain ⟨mem,rel,loc,off,access,old,read,data⟩ := picked_data src ctx obj slots pick
  let wins := decide (old = expectedVals) && !(weak && c.spuriousFail)
  let order := if wins then succ else fail
  have allowed : s.heap.eligibleAtomicMsg (t.effView r) b.loc b.phase.off (ty.byteWidth p.wordWidth) m.phaseId
      (decide (order = .seqCst)) m = true ∧
      (wins = true → m.ts = s.heap.maxTsRange b.loc b.phase.off (ty.byteWidth p.wordWidth)) := by
    rcases choice with zero|⟨m',pick',cond⟩
    · rw [zero] at pick
      obtain ⟨_,hit,matchM,latest⟩ := pick_latest ctx obj .relaxed
      rw [pick] at hit; cases hit
      have id := (match_info matchM).2.2.2
      rw [id]
      exact ⟨eligible ctx.views ctx.heap.sc ctx.heap.fence matchM latest _ _,fun _ => latest⟩
    rw [pick] at pick'; cases pick'
    have h := cond _ _ _ _ ctx.collected ctx.func read expectedGet
    rw [loc,off] at h; exact h
  have gain : (decide (fail = .relaxed) || decide (succ = .relaxed) || decide (succ = .release)) = false →
      order ≠ .release ∧ order ≠ .relaxed := by
    intro dep
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not] at dep
    unfold order
    split
    · exact ⟨dep.2,dep.1.2⟩
    refine ⟨?_,dep.1.1⟩
    intro eq; subst fail; cases ((Bool.and_eq_true _ _).mp valid).2
  obtain ⟨h,u,i,obs,q,wf,l,tags⟩ := observe_out src ctx obj mem rel data out gain
  have start : ∀ result, (do
      if !wins then return ({s with heap := h},u.number d 0,
        ConcAction.atomicCas b.loc b.phase.off (ty.byteWidth p.wordWidth) succ fail false m.ts 0)
      guard (m.ts == h.maxTsRange b.loc b.phase.off (ty.byteWidth p.wordWidth))
      let bs ← Conc.atomBytes p.wordWidth ft h.raw r ty (← des.mapM t.regs.find?)
      let (s',z,m') ← Conc.publish {s with heap := h} u r succ bs
      return (s',z.number d 1,.atomicCas b.loc b.phase.off (ty.byteWidth p.wordWidth) succ fail true m.ts m'.ts)) = result →
      Conc.cas p.wordWidth ft c s t ty weak succ fail r exp des ds d = result := by
    intro result eq
    exact via obj.obj.ptr (via pick (via read (via expectedGet (via (guard_true allowed.1) (via obs eq)))))
  cases won : wins with
  | false =>
    obtain ⟨l',bound⟩ := numbered (n := 0) (by cases env.wordWidth <;> decide) l bind (bounds_of q wf)
    rw [loc,off] at access
    refine local_done (ev := .atomicCas b.loc b.phase.off (ty.byteWidth p.wordWidth) succ fail false m.ts 0)
      (start _ ?_) (quiet_step ctx.valid ctx.index ctx.schema q a _) l' bound (.fail access q)
      (fun h => ⟨(tags h).set (z := .word 0) bind trivial,.inl q⟩)
    rw [won]; rfl
  | true =>
    obtain ⟨xs,bs,regs,write,prep,payload⟩ := input_data src ctx.valid ctx.index ctx.act obj release desired
    obtain ⟨h',z,m',pub,sn,ml,mo,mn,step,l',bound,same,growth,matchN,bytes',gain'⟩ := publish ctx obj l wf q prep
    obtain ⟨l'',bound'⟩ := numbered (n := 1) (by cases env.wordWidth <;> decide) l' bind bound
    refine local_done (u := z.number d 1) (ev := .atomicCas b.loc b.phase.off (ty.byteWidth p.wordWidth) succ fail true m.ts m'.ts)
      (start _ ?_) step l'' bound'
      (.cas ⟨m',sn,ml,mo,mn,by rw [← obj.width]; exact slots⟩) ?_
    · rw [won,q.raw,ViewHeap.maxTsRange,q.max]
      exact via (guard_true (show (m.ts == _) = true from Nat.beq_eq.mpr (allowed.2 won)))
        (via regs (via write (via pub rfl)))
    intro enabled
    have oldTags : Tags p s g bm t a.frameWorld z mid i := (tags enabled).grow same growth
    refine ⟨oldTags.set (z := .word 1) bind trivial,.inr ⟨m',k,b,_,sn,obj.entry,matchN,?_,
      ⟨sn.atomic,ml.symm,mo.symm,mn.symm⟩,(payload enabled).sent bytes' gain'⟩⟩
    intro t' next rg fn pc
    rw [Prov.StepEncoding,pc]
    exact ⟨ft,xs,fn.symm ▸ ctx.func,by rw [rg]; exact regs,rfl⟩

private theorem broadcast (s : ConcState) (t : ThreadState) :
    Broadcast s t (Conc.barrier s t .globalExpedited).1.threads := by
  intro k
  cases get : s.threads.find? k with
  | some b => exact global_acquired get t
  | none =>
    have miss (xs : List (Nat × ThreadState)) (sub : ∀ a ∈ xs, a ∈ s.threads.entries)
        (ts : SortedMap Nat ThreadState) :
        (xs.foldl (fun us x => us.insert x.1 (x.2.acquire (t.advance t.acqView).curView)) ts).find? k =
          ts.find? k := by
      induction xs generalizing ts with
      | nil => rfl
      | cons a xs ih =>
        rw [List.foldl_cons,ih (fun _ m => sub _ (.tail _ m))]
        apply SortedMap.find?_insert_ne
        intro eq
        have hit := (SortedMap.find?_eq_some_iff_mem ..).mpr (sub a (.head _))
        rw [← eq,get] at hit; cases hit
    exact (miss (live s) (fun _ m => (List.mem_filter.mp m).1) s.threads).trans get

private theorem barrier_views (ctx : Context p types env ft g s t a w) (kind : FenceKind) :
    ∃ h ts u, Conc.barrier s t kind = ({s with heap := h,threads := ts},u) ∧ Quiet s.heap h ∧
      (ts = s.threads ∨ kind = .globalExpedited ∧ Broadcast s t ts) ∧ ViewWf s.heap u w ∧
      Local p g s.heap t a u a.ctx a.inst ∧ Growth t u ∧ (gaining kind = true → t.acqView.le u.curView) := by
  have wf := ctx.views
  have start := Local.start ctx.act
  obtain ⟨wa,ga⟩ := advance ctx.heap.consistent wf wf.acquire
  have sa : Same t (t.advance t.acqView) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have la := start.grow sa ga rfl
  have setRel {u : ThreadState} (wu : ViewWf s.heap u w) (l : Local p g s.heap t a u a.ctx a.inst) :
      ViewWf s.heap {u with relView := u.curView} w ∧
      Local p g s.heap t a {u with relView := u.curView} a.ctx a.inst := by
    refine ⟨⟨View.refl _,wu.current,wu.acquire,wu.readable⟩,l.grow ?_ ?_ rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨View.refl _,View.refl _,fun _ => View.refl _⟩
  cases kind with
  | compiler => exact ⟨s.heap,s.threads,t,rfl,ctx.quiet,.inl rfl,wf,start,
      ⟨View.refl _,View.refl _,fun _ => View.refl _⟩,fun bad => nomatch bad⟩
  | globalExpedited =>
    let first := t.advance t.acqView
    let v := (live s).foldl (fun (u : View) x => u.join x.2.curView) first.curView
    let ts := (Conc.barrier s t .globalExpedited).1.threads
    let u := first.advance v
    have le := live_bound ctx.valid (View.trans wa.current wa.acquire) (live s)
      (fun _ m => (List.mem_filter.mp m).1)
    have go (q : View) (bound : q.le s.heap.maxView) :
        ViewWf s.heap (first.advance q) w ∧ Local p g s.heap t a (first.advance q) a.ctx a.inst ∧
        Growth t (first.advance q) ∧ t.acqView.le (first.advance q).curView := by
      obtain ⟨wf',grow⟩ := advance ctx.heap.consistent wa bound
      have same : Same first (first.advance q) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨wf',la.grow same grow rfl,ga.trans grow,View.trans (View.right _ _) grow.cur⟩
    obtain ⟨wf',lu,growth,gain⟩ := go v le
    have post := setRel wf' lu
    exact ⟨s.heap,ts,{u with relView := u.curView},rfl,ctx.quiet,.inr ⟨rfl,broadcast s t⟩,post.1,post.2,
      ⟨growth.cur,growth.acq,growth.dep⟩,fun _ => gain⟩
  | mem k scope =>
    cases k with
    | storeStore =>
      let u := {t with relView := t.relView.join t.storeView}
      have same : Same t u := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      have growth : Growth t u := ⟨View.refl _,View.refl _,fun _ => View.refl _⟩
      exact ⟨s.heap,s.threads,u,rfl,ctx.quiet,.inl rfl,
        ⟨View.lub wf.release t.storeBound,wf.current,wf.acquire,wf.readable⟩,
        start.grow same growth rfl,growth,fun bad => nomatch bad⟩
    | release =>
      exact ⟨s.heap,s.threads,{t with relView := t.curView},rfl,ctx.quiet,.inl rfl,
        (setRel wf start).1,(setRel wf start).2,⟨View.refl _,View.refl _,fun _ => View.refl _⟩,fun bad => nomatch bad⟩
    | acquire => exact ⟨s.heap,s.threads,t.advance t.acqView,rfl,ctx.quiet,.inl rfl,wa,la,ga,fun _ => View.right _ _⟩
    | acqRel =>
      let u := t.advance t.acqView
      exact ⟨s.heap,s.threads,{u with relView := u.curView},rfl,ctx.quiet,.inl rfl,
        (setRel wa la).1,(setRel wa la).2,⟨ga.cur,ga.acq,ga.dep⟩,fun _ => View.right _ _⟩
    | seqCst =>
      obtain ⟨wu,gu⟩ := advance ctx.heap.consistent wa ctx.heap.fence
      let u := (t.advance t.acqView).advance s.heap.scFenceView
      have same : Same (t.advance t.acqView) u := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      have rel := setRel wu (la.grow same gu rfl)
      have q : Quiet s.heap {s.heap with scFenceView := u.curView} :=
        ⟨rfl,rfl,rfl,rfl,rfl,ctx.heap.sc,View.trans wu.current wu.acquire⟩
      exact ⟨{s.heap with scFenceView := u.curView},s.threads,{u with relView := u.curView},rfl,
        q,.inl rfl,rel.1,rel.2,⟨(ga.trans gu).cur,(ga.trans gu).acq,(ga.trans gu).dep⟩,fun _ => View.trans (View.right _ _) gu.cur⟩

private theorem upgrade_closed {v v' : V} {names} (cl : v.closedIn names = true)
    (ok : independent v = some v') : v'.closedIn names = true := by
  cases v <;> try cases ok
  case ptr ty owner l u =>
    cases owner with
    | cell => cases ok
    | pool pr d => cases d <;> cases ok; exact cl
  case packSlot k ps pv j d o => cases d <;> cases ok; exact cl

private theorem independentTag {cur} {v v' : V} {z : RawVal}
    (ok : independent v = some v') (tag : Prov.ValProv p s g bm i cur cur v z) :
    Prov.ValProv p s g bm i cur cur v' z := by
  cases v <;> try cases ok
  case ptr ty owner l u =>
    cases owner with
    | cell => cases ok
    | pool pr d => cases d <;> cases ok; cases z <;> exact tag
  case packSlot k ps pv j d o => cases d <;> cases ok; cases o <;> cases z <;> exact tag

private theorem fence_bind {rs ds ts} (src : Source p types env s g t a bm track)
    (ctx : Context p types env ft g s t a w)
    (l : Local p g s.heap t a u x a.inst) (names : x.names = a.ctx.names)
    (wf : ViewWf s.heap u w) (gain : rs ≠ [] → t.acqView.le u.curView)
    (tags : track → Tags p s g bm t a.frameWorld u x a.inst)
    (args : List.mapM (fun j => a.ctx.val j >>= independent) rs = some ts)
    (bind : x.bindVs ds ts = some y) :
    ∃ vs z, rs.mapM t.regs.find? = some vs ∧ u.bindVals ds vs = some z ∧
      Local p g s.heap t a z y a.inst ∧ ViewWf s.heap z w ∧
      (track → Tags p s g bm t a.frameWorld z y a.inst) := by
  induction rs generalizing ds ts u x with
  | nil =>
    cases args
    have len := (Ctx.bindVs_inv bind).1
    cases ds <;> cases len
    cases bind
    exact ⟨[],u,rfl,rfl,l,wf,tags⟩
  | cons j rs ih =>
    rw [mapM_cons] at args
    obtain ⟨v',arg,args⟩ := option_bind_some args
    obtain ⟨vs,rest,args⟩ := option_bind_some args
    cases args
    obtain ⟨v,atJ,ok⟩ := option_bind_some arg
    obtain ⟨z,hit,val,vis⟩ := ctx.act.regsSat _ _ atJ
    have le := gain (by intro bad; cases bad)
    obtain ⟨val',vis'⟩ := upgrade ctx.views le ok val vis
    have closed := upgrade_closed (ctx.act.valsClosed _ _ atJ) ok
    have len := (Ctx.bindVs_inv bind).1
    cases ds with
    | nil => cases len
    | cons d ds =>
      obtain ⟨_,_,bind⟩ := option_bind_some bind
      obtain ⟨mid,hd,tail⟩ := option_bind_some bind
      have l' := l.set hd (names.symm ▸ closed) val' vis'
      have names' : mid.names = a.ctx.names := by
        obtain ⟨_,_,eq⟩ := option_bind_some hd
        cases eq; exact names
      have next : mid.bindVs ds vs = some y := via (guard_true (show (ds.length == vs.length) = true
        from Nat.beq_eq.mpr (Nat.succ.inj len))) tail
      obtain ⟨xs,b,src,dst,lb,wb,out⟩ := ih l' names' ⟨wf.release,wf.current,wf.acquire,wf.readable⟩
        (fun _ => le) (fun h => (tags h).set hd (independentTag ok (Prov.ValProv.mono_view
          ((src.tags h).2 _ _ _ atJ hit) l.cur (View.trans (ctx.views.effective j) le)))) rest next
      refine ⟨z::xs,b,?_,?_,lb,wb,out⟩
      · rw [mapM_cons]; exact via hit (via src rfl)
      obtain ⟨_,gd,fold⟩ := option_bind_some dst
      exact via (guard_true (show ((d::ds).length == (z::xs).length) = true from
        Nat.beq_eq.mpr (congrArg Nat.succ (Nat.beq_eq.mp (guard_ok gd))))) fold

private theorem fence_sound {kind cap rs ds} (src : Source p types env s g t a bm track)
    (ctx : Context p types env ft g s t a w)
    (run : effects env a.ctx (.fence kind cap rs ds) = some y) :
    ExecutedWithDelta p types bm track (.fence kind cap rs ds) g s t a y
      (Conc.effect p.wordWidth ft mmio c s t (.fence kind cap rs ds)) := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨ts,args,bind⟩ := option_bind_some run
  have check := ((Bool.and_eq_true _ _).mp (guard_ok gd)).2
  obtain ⟨h,threads,u,bar,q,peers,wf,l,growth,gain⟩ := barrier_views ctx kind
  have le : rs ≠ [] → t.acqView.le u.curView := by
    intro ne
    apply gain
    rcases (Bool.or_eq_true _ _).mp check with emp|yes
    · cases rs <;> first | contradiction | cases emp
    exact yes
  obtain ⟨vs,z,src,dst,l',wf',tags⟩ := fence_bind src ctx l rfl wf le
    (fun h => (src.tags h).move l.regs l.cur (fun j _ => growth.eff j)) args bind
  refine ⟨h,z,.fence kind,a.inst,threads,?_,quiet_step ctx.valid ctx.index ctx.schema q a _,l',
    bounds_of q wf',.fence q,peers.imp_right (fun ⟨eq,b⟩ => ⟨congrArg ConcAction.fence eq,b⟩),
    fun h => ⟨tags h,.inl q⟩⟩
  rw [Conc.effect]
  apply via (guard_true check)
  rw [bar]
  exact via src (via dst rfl)

def Scheduled (p : Prog) (s : ConcState) (t : ThreadState) (c : SchedChoice) : EffectOp → Prop
  | .atomicLoad ty ord _ r .. => c.pickTs = 0 ∨
      (Conc.pick s.heap t r (ty.byteWidth p.wordWidth) c.pickTs ord).isSome = true
  | .atomicCas ty weak succ fail _ r _ exp .. => CasChoice p s t c ty weak succ fail r exp
  | _ => True

private theorem execute (src : Source p types env s g t a bm track)
    (ctx : Context p types env ft g s t a w) (choice : Scheduled p s t c op)
    (run : effects env a.ctx op = some y) :
    ExecutedWithDelta p types bm track op g s t a y
      (Conc.effect p.wordWidth ft mmio c s t op) := by
  cases op with
  | atomicLoad => exact load_sound src ctx choice run
  | atomicStore => exact store_sound src ctx run
  | atomicRmw => exact rmw_sound src ctx run
  | atomicCas => exact cas_sound src ctx choice run
  | fence => exact fence_sound src ctx run
  | cpuRelax =>
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    exact quiet_done ctx (ev := .pure) rfl ctx.quiet (Local.start ctx.act) ctx.views EffectChange.pure src.tags
  | atomicWaitEq width r o v cap sync =>
    obtain ⟨_,atom,run⟩ := option_bind_some run
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨_,_,obj,_⟩ := scalar_site ctx atom
    obtain ⟨_,lookup,_⟩ := obj.obj.phase
    exact quiet_done ctx (ev := .pure) (via obj.obj.ptr (via lookup rfl))
      ctx.quiet (Local.start ctx.act) ctx.views EffectChange.pure src.tags
  | ioEmit r cap =>
    obtain ⟨_,gd,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨x,hit⟩ := scalar_word ctx.act (of_decide_eq_true ((Bool.and_eq_true _ _).mp (guard_ok gd)).2)
    have q : Quiet s.heap (s.heap.appendIo t.tid x) := ⟨rfl,rfl,rfl,rfl,rfl,ctx.heap.sc,ctx.heap.fence⟩
    exact quiet_done ctx (ev := .io x) (via hit rfl) q (Local.start ctx.act) ctx.views EffectChange.io src.tags
  | mmioLoad d width r cap =>
    obtain ⟨_,gd,bind⟩ := option_bind_some run
    obtain ⟨addr,hit⟩ := mmio_word ctx.act (of_decide_eq_true ((Bool.and_eq_true _ _).mp (guard_ok gd)).2)
    let val := mmio s.heap.mmioLog.length width addr
    let ev := MmioEvent.load width addr (width.trunc64 val)
    have q : Quiet s.heap (s.heap.appendMmio t.tid ev) := ⟨rfl,rfl,rfl,rfl,rfl,ctx.heap.sc,ctx.heap.fence⟩
    have l := (Local.start ctx.act).set (w := .word (width.trunc64 val)) bind rfl (truncated width val) trivial
    exact quiet_done ctx (ev := .mmio ev) (via hit rfl) q l
      ⟨ctx.views.release,ctx.views.current,ctx.views.acquire,ctx.views.readable⟩ EffectChange.mmio
      (fun h => (src.tags h).set (z := .word (width.trunc64 val)) bind trivial)
  | mmioStore width r v cap =>
    obtain ⟨_,gd,eq⟩ := option_bind_some run
    cases eq
    obtain ⟨left,right⟩ := (Bool.and_eq_true _ _).mp (guard_ok gd)
    obtain ⟨addr,hit⟩ := mmio_word ctx.act (of_decide_eq_true ((Bool.and_eq_true _ _).mp left).2)
    obtain ⟨x,get⟩ := scalar_word ctx.act (of_decide_eq_true right)
    let ev := MmioEvent.store width addr (width.trunc64 x)
    have q : Quiet s.heap (s.heap.appendMmio t.tid ev) := ⟨rfl,rfl,rfl,rfl,rfl,ctx.heap.sc,ctx.heap.fence⟩
    exact quiet_done ctx (ev := .mmio ev) (via hit (via get rfl)) q (Local.start ctx.act) ctx.views
      EffectChange.mmio src.tags

end Execution

/-! ## Installation of the continuation and the new atomic witness -/
section Install
variable {u : ThreadState} {i : Inst} {ft : FuncTypes} {next : Expr}

def resumed (t : ThreadState) (next : Expr) := {t with expr := next}

private theorem ticket_mono (fac : Factor w tg.threadWorld) {b} (ticket : Ticket w b) :
    Ticket tg.threadWorld b := by
  obtain ⟨_,op⟩ := fac
  obtain ⟨_,eq⟩ := ticket
  have slot := SortedFinMap.op_lookup op (.slot b.loc b.phase.off)
  rw [eq] at slot
  exact perm_op_atomic_left slot

private theorem witnesses (ok : ConcGhost.Valid p types s env g)
    (get : s.threads.find? tid = some t) (ga : g.threads.find? tid = some tg)
    (fac : Factor tg.frameWorld tg.threadWorld) (le : t.curView.le u.curView)
    (step : HeapStep p g s tg.toActivation h u.curView) (y i) :
    (replaceGhost g tid y i).AtomicWitness (install s h tid u) := by
  intro k b m atB mem matchM
  have self (share : Ticket tg.threadWorld b) (stamp : m.stamp.le u.curView) (rel : m.relView.le u.curView) :
      ∃ j t' a d, (install s h tid u).threads.find? j = some t' ∧
        (replaceGhost g tid y i).threads.find? j = some a ∧
        a.threadWorld.lookup (.slot b.loc b.phase.off) = .atomic d (b.phase.off,b.phase.width) ∧
        m.stamp.le t'.curView ∧ m.relView.le t'.curView := by
    obtain ⟨d,slot⟩ := share
    refine ⟨tid,u,{tg with ctx := y,inst := i},d,SortedMap.find?_insert_same ..,?_,slot,stamp,rel⟩
    rw [replace_find,ga,Option.map_some,ite_eq_left rfl]
  rcases step.witness _ _ _ atB mem matchM with old | ⟨ticket,stamp,rel⟩
  · rcases ok.atomicWitness _ _ _ atB old matchM with ⟨j,b',a,d,hb,ha,slot,stamp,rel⟩ | loan
    · by_cases eq : j = tid
      · subst j; rw [get] at hb; rw [ga] at ha; cases ha; cases hb
        exact .inl (self ⟨d,slot⟩ (View.trans stamp le) (View.trans rel le))
      exact .inl ⟨j,b',a,d,(SortedMap.find?_insert_ne _ _ eq).trans hb,
        by rw [replace_find,ha,Option.map_some,ite_eq_right eq],slot,stamp,rel⟩
    exact .inr loan
  exact .inl (self (ticket_mono fac ticket) stamp rel)

private theorem active_after (f : PoolFrame p g h h' P) (ext : PackLogExt g.log log)
    (act : Active p types h log g.pools g.atoms t tg.toActivation)
    (l : Local p g h (resumed t next) tg.toActivation u y i)
    (fac : Factor tg.frameWorld g.globalWorld)
    (func : types.get t.funcId = some ft) (agree : ft.Agrees y) :
    Active p types h' log g.pools g.atoms u {tg.toActivation with ctx := y,inst := i} := by
  have caps := f.caps (l.resources.mono_log ext (fun _ z => z.mono_log ext)) fac
  refine ⟨?_,⟨ft,?_,agree⟩,l.context,l.valsClosed,l.capsClosed,l.realizes,?_,?_,?_,?_⟩
  · rw [l.same.fid]; exact act.func
  · rw [l.same.fid]; exact func
  · intro j v get
    obtain ⟨z,hit,val,vis⟩ := l.values _ _ get
    exact ⟨_,hit,f.value (val.mono_log ext),f.visible (vis.mono_log ext)⟩
  · rw [l.same.id,l.same.frame]; exact caps
  · exact fun _ _ get => CapList_linked caps (cap_mem get)
  rw [l.same.stack]; exact l.stack

private theorem local_thread (ok : ConcGhost.Valid p types s env g)
    (get : s.threads.find? tid = some t) (ga : g.threads.find? tid = some tg)
    (on : t.completed = none) (func : types.get t.funcId = some ft)
    (checked : TypeReplay.CheckedExpr env tg.func ft y next)
    (verified : ∃ z, verifyExpr env tg.func y next = some z)
    (f : PoolFrame p g s.heap h P)
    (l : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (bound : Bounds h u) (ext : PackLogExt g.log log) :
    (replaceGhost g tid y i).ThreadAt p types env (install s h tid u) log tid := by
  obtain ⟨_,hit,id,lt,wf,handles⟩ := at_thread ok get ext
  rw [ga] at hit; cases hit
  have body := wf.body
  rw [ThreadBodyWf,on] at body
  obtain ⟨openJ,act,_,ctrl,saved,ret,prod⟩ := body
  have same := l.same
  have done : u.completed = none := same.done.trans on
  have join : u.joined = false := same.joined.trans openJ
  have fac := thread_fac ok ga
  have now := active_after f ext act l (fac.frame prod (.head _)) func checked.agrees
  have cur : t.curView.le u.curView := l.cur
  have acq : t.acqView.le u.acqView := l.acq
  have ts : u.tid = t.tid := same.id
  have fid : u.funcId = t.funcId := same.fid
  have stack : u.hwStack = t.hwStack := same.stack
  have calls : u.callStack = t.callStack := same.calls
  unfold ConcGhost.ThreadAt
  rw [replace_find,ga,Option.map_some,ite_eq_left rfl]
  change Option.Rel _ ((s.threads.insert tid u).find? tid) _
  rw [SortedMap.find?_insert_same]
  refine .some ⟨ts.trans id,lt,⟨⟨bound.release,bound.current,bound.acquire,
    (f.bytes fac wf.views.readable).mono f.consistent cur⟩,?_,?_⟩,?_⟩
  · rw [calls,stack,same.used]; exact wf.used
  · unfold ThreadBodyWf
    rw [done]
    refine ⟨join,now,⟨ft,fid.symm ▸ func,?_,?_⟩,?_,?_,ts.symm ▸ ret.mono (ctrl ft func) l.scope act.realizes,prod⟩
    · rw [same.expr]; exact checked
    · rw [same.expr]; exact verified
    · intro ft' get'
      rw [fid] at get'
      dsimp only
      rw [same.joins,same.loops,same.loop]
      exact (ctrl ft' get').advance l.scope l.joins l.loop l.realizes
    rw [calls]
    exact f.saved ts cur acq saved (fun z m => fac.frame prod
      (.tail _ (map_mem.mpr ⟨z,m,rfl⟩)))
  intro _
  obtain ⟨active,rest⟩ := handles on
  refine ⟨?_,fun z m => replaceHandles join y i (rest z m)⟩
  apply (replaceHandles join y i active).rebind act.capsClosed l.scope.keeps
  intro k v fn σ cap
  exact (l.caps k).symm.trans cap

theorem replace_other (g : ConcGhost) (y i) {k} (ne : k ≠ tid) :
    (replaceGhost g tid y i).threads.find? k = g.threads.find? k := by
  rw [replace_find]
  cases g.threads.find? k with
  | none => rfl
  | some => rw [Option.map_some,ite_eq_right ne]

theorem commit_valid
    (ok : ConcGhost.Valid p types s env g) (get : s.threads.find? tid = some t)
    (ga : g.threads.find? tid = some tg) (on : t.completed = none)
    (func : types.get t.funcId = some ft) (checked : TypeReplay.CheckedExpr env tg.func ft y next)
    (verified : ∃ z, verifyExpr env tg.func y next = some z)
    (step : HeapStep p g s tg.toActivation h u.curView)
    (l : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (bound : Bounds h u) :
    Factor tg.frameWorld tg.threadWorld ∧
    ConcGhost.Valid p types (install s h tid u) env (replaceGhost g tid y i) := by
  obtain ⟨_,hit,_,_,thread,_⟩ := at_thread ok get (packLogExt_refl _)
  rw [ga] at hit; cases hit
  have body := thread.body
  rw [ThreadBodyWf,on] at body
  have fac : Factor tg.frameWorld tg.threadWorld :=
    Factor.frame ⟨_,PCM.op_unit_right _⟩ body.2.2.2.2.2.2 (.head _)
  have join : u.joined = false := l.same.joined.trans body.1
  obtain ⟨P,f⟩ := step.frame
  refine ⟨fac,ok.history,replace_sep ok.separated ..,witnesses ok get ga fac l.cur step y i,?_,?_⟩
  · intro log ext history
    have heap := step.heap log ext history
    exact ⟨heap.toFreshKeys.insert get l.same.nextFrame,heap.consistent,heap.code,history,heap.heap,heap.loans,heap.atomic,heap.atomicSlots,
      heap.positive,heap.water,heap.fence,heap.sc,heap.sliceInitBound,heap.fieldOriginsBound,heap.featSound⟩
  intro log ext k
  by_cases eq : k = tid
  · subst k; exact local_thread ok get ga on func checked verified f l bound ext
  unfold ConcGhost.ThreadAt
  rw [replace_other g y i eq]
  change Option.Rel _ ((s.threads.insert tid u).find? k) _
  rw [SortedMap.find?_insert_ne _ _ eq]
  have prior := ok.threads log ext k
  unfold ConcGhost.ThreadAt at prior
  cases ht : s.threads.find? k <;> cases hg : g.threads.find? k <;> rw [ht,hg] at prior
  · exact .none
  · cases prior
  · cases prior
  cases prior with
  | some pair =>
    obtain ⟨id,lt,wf,handles⟩ := pair
    refine .some ⟨id,lt,f.peer_thread ok step.inc ht hg wf,?_⟩
    intro live
    exact ⟨replaceHandles join y i (handles live).1,
      fun z mem => replaceHandles join y i ((handles live).2 z mem)⟩

theorem commit (wf : ConcStateWf p types s) (idx : index p = some env)
    (ok : ConcGhost.Valid p types s env g) (get : s.threads.find? tid = some t)
    (ga : g.threads.find? tid = some tg) (on : t.completed = none)
    (func : types.get t.funcId = some ft) (checked : TypeReplay.CheckedExpr env tg.func ft y next)
    (verified : ∃ z, verifyExpr env tg.func y next = some z)
    (step : HeapStep p g s tg.toActivation h u.curView)
    (l : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (bound : Bounds h u) : ConcStateWf p types (install s h tid u) := by
  exact ⟨wf.verified,wf.collected,wf.status,fun _ =>
    ⟨env,_,idx,(commit_valid ok get ga on func checked verified step l bound).2⟩⟩

end Install

/-! ## Acquisition by peers at a global expedited barrier

The scheduled thread has already been installed. Each other live thread
acquires the broadcast view while keeping its current view and every
dependency value. Completed threads keep their return values. -/
section Peers
variable {v : View} {ts : SortedMap Nat ThreadState}

private theorem acquired_frames {fs gs}
    (old : ListMatches (FrameWf p types env h log pools atoms t) fs gs) (v : View) :
    ListMatches (FrameWf p types env h log pools atoms (t.acquire v)) fs gs := by
  induction fs generalizing gs with
  | nil => cases gs <;> exact old
  | cons f fs ih =>
    cases gs with
    | nil => cases old
    | cons a gs =>
      have wf := old.1
      exact ⟨⟨wf.saved,wf.control,wf.readable,View.trans wf.acquired (View.left _ _),
        wf.resumedLink,wf.verified⟩,ih old.2⟩

private theorem acquired_thread (wf : ThreadWf p types env s log pools atoms t tg)
    (bound : v.le s.heap.maxView) :
    ThreadWf p types env {s with threads := ts} log pools atoms (t.acquire v) tg := by
  obtain ⟨views,grow⟩ := acquire wf.views bound
  refine ⟨views,wf.used,?_⟩
  have body := wf.body
  unfold ThreadBodyWf at body ⊢
  rw [show (t.acquire v).completed = t.completed from rfl]
  cases done : t.completed <;> rw [done] at body
  · obtain ⟨j,a,ver,ctrl,saved,prod⟩ := body
    refine ⟨j,⟨a.func,a.agreement,a.context,a.valsClosed,a.capsClosed,a.realizes,?_,
      a.resources,a.linked,a.stack⟩,ver,ctrl,acquired_frames saved v,prod⟩
    intro k b get
    obtain ⟨z,hit,sat,vis⟩ := a.regsSat _ _ get
    exact ⟨z,hit,sat,vis.mono grow.cur (grow.eff _)⟩
  exact body

def Acquisitions (s : ConcState) (ts : SortedMap Nat ThreadState) :=
  ∀ k, Option.Rel (fun b u => u = b ∨ ∃ v, v.le s.heap.maxView ∧ u = b.acquire v)
    (s.threads.find? k) (ts.find? k)

private theorem Acquisitions.get (chg : Acquisitions s ts)
    (get : s.threads.find? tid = some t) :
    ∃ b, ts.find? tid = some b ∧ b.curView = t.curView ∧ b.frameId = t.frameId ∧
      b.joined = t.joined ∧ b.completed = t.completed := by
  have rel := chg tid
  rw [get] at rel
  cases eq : ts.find? tid <;> rw [eq] at rel
  · cases rel
  cases rel with
  | some h =>
    rcases h with rfl | ⟨_,_,rfl⟩ <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

private theorem Acquisitions.handles (chg : Acquisitions s ts)
    (old : HandleMatches env s g.threads a) :
    HandleMatches env {s with threads := ts} g.threads a := by
  intro k v fn σ cap
  obtain ⟨j,b,ag,sig,id,get,ga,openJ,child,ret⟩ := old k v fn σ cap
  obtain ⟨z,hit,_,_,join,_⟩ := chg.get get
  exact ⟨j,z,ag,sig,id,hit,ga,join.trans openJ,child,ret⟩

private theorem Acquisitions.preserve_valid (chg : Acquisitions s ts)
    (old : ConcGhost.Valid p types s env g) :
    ConcGhost.Valid p types {s with threads := ts} env g := by
  refine ⟨old.history,old.separated,?_,?_,?_⟩
  · intro k b m get mem matchesM
    rcases old.atomicWitness k b m get mem matchesM with ⟨j,t,a,d,ht,ga,slot,stamp,rel⟩ | loan
    · obtain ⟨u,hit,cur,_⟩ := chg.get ht
      exact .inl ⟨j,u,a,d,hit,ga,slot,cur.symm ▸ stamp,cur.symm ▸ rel⟩
    exact .inr loan
  · intro log ext history
    have heap := old.heap log ext history
    have keys : FreshKeys s.nextTid ts g.globalWorld := by
      refine ⟨heap.freshTid,?_⟩
      intro k u i hu le
      have rel := chg k
      rw [hu] at rel
      cases ht : s.threads.find? k <;> rw [ht] at rel
      · cases rel
      cases rel with
      | some step =>
        rcases step with rfl | ⟨_,_,rfl⟩ <;> exact heap.freshFrame _ _ _ ht le
    exact ⟨keys,heap.consistent,heap.code,history,heap.heap,heap.loans,heap.atomic,heap.atomicSlots,
      heap.positive,heap.water,heap.fence,heap.sc,heap.sliceInitBound,heap.fieldOriginsBound,heap.featSound⟩
  intro log ext k
  have before := old.threads log ext k
  have rel := chg k
  unfold ConcGhost.ThreadAt at before ⊢
  dsimp only
  cases get : s.threads.find? k <;> rw [get] at before rel
  · cases after : ts.find? k <;> rw [after] at rel
    · cases ga : g.threads.find? k <;> rw [ga] at before
      · exact .none
      cases before
    cases rel
  cases ga : g.threads.find? k <;> rw [ga] at before
  · cases before
  cases after : ts.find? k <;> rw [after] at rel
  · cases rel
  cases before with
  | some pair =>
    obtain ⟨id,lt,tw,handles⟩ := pair
    cases rel with
    | some change =>
      rcases change with rfl | ⟨v,bound,rfl⟩
      · refine .some ⟨id,lt,⟨tw.views,tw.used,?_⟩,fun on =>
          ⟨chg.handles (handles on).1,fun f m => chg.handles ((handles on).2 f m)⟩⟩
        exact tw.body
      exact .some ⟨id,lt,acquired_thread tw bound,fun on =>
        ⟨chg.handles (handles on).1,fun f m => chg.handles ((handles on).2 f m)⟩⟩

private theorem peers_valid {u : ThreadState} (updates : ts = s.threads ∨ Broadcast s t ts)
    (bound : (t.advance t.acqView).curView.le h.maxView)
    (wf : ConcGhost.Valid p types (install s h tid u) env g) :
    ConcGhost.Valid p types {s with heap := h,threads := ts.insert tid u} env g := by
  rcases updates with rfl | all
  · exact wf
  apply Acquisitions.preserve_valid (s := install s h tid u) (ts := ts.insert tid u) _ wf
  intro k
  change Option.Rel _ ((s.threads.insert tid u).find? k) _
  by_cases eq : k = tid
  · subst k
    rw [SortedMap.find?_insert_same,SortedMap.find?_insert_same]
    exact .some (.inl rfl)
  rw [SortedMap.find?_insert_ne _ _ eq,SortedMap.find?_insert_ne _ _ eq,all]
  cases s.threads.find? k with
  | none => exact .none
  | some b =>
    rw [Option.map_some]
    split
    · exact .some (.inr ⟨_,bound,rfl⟩)
    exact .some (.inl rfl)

private theorem peers {u : ThreadState} (updates : ts = s.threads ∨ Broadcast s t ts)
    (bound : (t.advance t.acqView).curView.le h.maxView)
    (wf : ConcStateWf p types (install s h tid u)) :
    ConcStateWf p types {s with heap := h,threads := ts.insert tid u} := by
  refine ⟨wf.verified,wf.collected,wf.status,?_⟩
  intro run
  obtain ⟨env,g,idx,old⟩ := wf.model run
  exact ⟨env,g,idx,peers_valid updates bound old⟩

end Peers

/-! ## Ghost transitions -/
section Delta
variable {c : SchedChoice} {ev : ConcAction} {ts : SortedMap Nat ThreadState}
  {u : ThreadState} {i : Inst}

private theorem Sent.next (sn : Sent ww h h' m) : h'.raw.nextLoc = h.raw.nextLoc := by
  have wr := sn.write
  unfold RawHeap.writeBytes at wr
  split at wr
  · cases wr
  split at wr
  · rw [← Option.some.inj wr]
  cases wr

private theorem AtomicAccess.thread {l o n : Nat}
    (access : AtomicAccess s.heap tg.frameWorld l o n)
    (ga : g.threads.find? c.tid = some tg) (fac : Factor tg.frameWorld tg.threadWorld) :
    0 < n ∧ l < s.heap.raw.nextLoc ∧
      ∃ a, g.threads.find? c.tid = some a ∧ AtomicRange a.threadWorld l o n := by
  obtain ⟨pos,lt,slots⟩ := access
  refine ⟨pos,lt,tg,ga,?_⟩
  intro j lo hi
  obtain ⟨_,eq⟩ := slots j lo hi
  obtain ⟨_,join⟩ := fac
  have op := SortedFinMap.op_lookup join (.slot l j)
  rw [eq] at op
  exact perm_op_atomic_left op

private theorem Publication.access {l o n : Nat} (pub : Publication ww h h' w l o n) :
    AtomicAccess h w l o n := by
  obtain ⟨m,sn,rfl,rfl,rfl,slots⟩ := pub
  have lt := (sn.consistent.targets m (by rw [sn.msgs]; exact .head _)).1
  rw [sn.next] at lt
  exact ⟨m.nonempty,lt,slots⟩

private theorem EffectChange.access (change : EffectChange ww s.heap h tg.frameWorld ev)
    (ga : g.threads.find? c.tid = some tg) (fac : Factor tg.frameWorld tg.threadWorld) :
    AccessDelta s g c ⟨c.tid,ev⟩ := by
  constructor
  · intro l o n eq
    change ev = _ at eq
    subst ev; cases change
  · intro l o n ts eq
    change ev = _ at eq
    subst ev; cases change
  · intro l stack eq
    change ev = _ at eq
    subst ev; cases change
  · rintro l o n (⟨ord,ts,eq⟩ | ⟨ord,rts,wts,eq⟩ | ⟨so,fo,rts,wts,eq⟩)
    all_goals
      change ev = _ at eq
      subst ev
      cases change
      rename_i pub
      exact pub.access.thread ga fac
  · rintro l o n (⟨ord,ts,eq⟩ | ⟨so,fo,rts,wts,eq⟩)
    · change ev = _ at eq
      subst ev
      cases change with
      | load access _ => exact access.thread ga fac
    · change ev = _ at eq
      subst ev
      cases change with
      | fail access _ => exact access.thread ga fac
  · intro l o n ph ts eq
    change ev = _ at eq
    subst ev; cases change

private theorem EffectChange.heap (change : EffectChange ww s.heap h w ev)
    (ord : ViewHeap.MsgsOrdered s.heap.msgs) (c : SchedChoice) (g : ConcGhost) (y i)
    (threads : SortedMap Nat ThreadState) :
    HeapDelta p.wordWidth s g c {s with heap := h, threads} (replaceGhost g c.tid y i) ⟨c.tid,ev⟩ := by
  cases change with
  | pure q | io q | mmio q | fence q | load _ q | fail _ q =>
    exact ⟨show s.heap.raw.nextLoc ≤ h.raw.nextLoc by rw [q.raw]; exact Nat.le_refl _,
      Nat.le_refl _,packLogExt_refl _,q.msgs.symm ▸ ord,.inl ⟨q.raw,q.msgs⟩⟩
  | store pub | rmw pub | cas pub =>
    obtain ⟨m,sn,loc,off,len,_⟩ := pub
    exact ⟨Nat.le_of_eq sn.next.symm,Nat.le_refl _,packLogExt_refl _,sn.consistent.ordered,
      .inr (.inr (.inr (.inl ⟨m,sn.write,sn.msgs,sn.atomic,loc,off,len⟩)))⟩

private theorem EffectChange.ghost
    (change : EffectChange p.wordWidth s.heap h tg.frameWorld ev)
    (ga : g.threads.find? c.tid = some tg) (fac : Factor tg.frameWorld tg.threadWorld)
    (status : s.status ≠ .stuck) (done : u.completed = none)
    (ord : ViewHeap.MsgsOrdered s.heap.msgs)
    (updates : ts = s.threads ∨ ev = .fence .globalExpedited ∧ Broadcast s t ts)
    (post : ConcGhost.Valid p types {s with heap := h,threads := ts.insert c.tid u}
      env (replaceGhost g c.tid y i)) :
    GhostStep p types s env g c {s with heap := h,threads := ts.insert c.tid u}
      (replaceGhost g c.tid y i) ⟨c.tid,ev⟩ := by
  let a := {tg with ctx := y,inst := i}
  have hit : (replaceGhost g c.tid y i).threads.find? c.tid = some a := by
    rw [replace_find,ga,Option.map_some,ite_eq_left rfl]
  have noJoin (k) : ev ≠ .join k := by intro eq; subst ev; cases change
  refine ⟨status,fun _ => post,rfl,?_,fun empty => empty,?_,?_,change.access ga fac,
    change.heap ord c g y i _⟩
  · intro k ne _ _
    refine ⟨replace_other g y i ne,?_⟩
    dsimp only
    rw [SortedMap.find?_insert_ne _ _ ne]
    rcases updates with rfl | ⟨fence,all⟩
    · exact .inl rfl
    rw [all]
    cases get : s.threads.find? k with
    | none => exact .inl rfl
    | some b =>
      rw [Option.map_some]
      by_cases live : b.completed.isNone = true
      · exact .inr ⟨fence,b,(t.advance t.acqView).curView,rfl,
          Option.isNone_iff_eq_none.mp live,congrArg some (ite_eq_left live)⟩
      exact .inl (congrArg some (ite_eq_right live))
  · refine ⟨?_,fun k eq => False.elim (noJoin k eq),?_,?_⟩
    · intro k eq
      change ev = _ at eq
      subst ev; cases change
    · intro m old _ _ get hold _
      cases Option.some.inj (ga.symm.trans get)
      exact ⟨u,a,SortedMap.find?_insert_same ..,hit,done,hold⟩
    intro _ m new get hold
    cases Option.some.inj (hit.symm.trans get)
    exact ⟨tg,ga,hold⟩
  · refine ⟨fun _ _ _ empty => empty,fun _ empty ne => False.elim (ne empty),
      fun _ _ keep => keep,?_,?_,?_,?_,?_,
      fun k _ _ eq => False.elim (noJoin k eq)⟩
    · intro k new key _ get hold
      by_cases eq : k = c.tid
      · subst k
        cases Option.some.inj (hit.symm.trans get)
        exact .inl ⟨tg,ga,hold⟩
      rw [replace_other g y i eq] at get
      exact .inl ⟨new,get,hold⟩
    · intro pid pe w key _ get mem hold
      exact .inl ⟨pe,w,get,mem,hold⟩
    · intro old key get _ ne _
      cases Option.some.inj (ga.symm.trans get)
      exact .inl ⟨a,hit,ne⟩
    · intro pid pe w key get live mem _ ne _
      exact .inl ⟨pe,get,live,w,mem,ne⟩
    intro pid pe w key get dead mem _ ne _
    exact .inl ⟨pe,get,dead,w,mem,ne⟩

end Delta

/-! ## Provenance under metadata changes and atomic publication -/
section Provenance
open Placement
variable {s' : ConcState} {i : Inst} {bm' : ByteMap} {z z' : MsgMap}
  {ds : List ByteVal} {b : AtomicObjectEntry} {k : Nat}

private abbrev Frame (p : Prog) (s s' : ConcState) (g : ConcGhost) (tid : Nat)
    (y : Ctx) (i : Inst) (bm bm' : ByteMap) :=
  Prov.Transport p s s' g (replaceGhost g tid y i) bm bm'
    (fun w => Factor w g.globalWorld) True

theorem poolFactor (valid : ConcGhost.Valid p types s env g) :
    Factor (Prov.poolsW g) g.globalWorld := by
  rw [Prov.poolsW,valid.separated.pools]
  exact ⟨_,(PCM.op_comm ..).trans valid.separated.total⟩

private theorem poolTimes (valid : ConcGhost.Valid p types s env g)
    (f : PoolFrame p g s.heap s'.heap P) : Prov.RetainsPoolTimes s s' g := by
  intro w l k fac slot
  apply Nat.le_of_eq
  apply f.maxTs
  rcases slot with (⟨_,hit,st⟩ | rd) | un
  · exact f.staticBlock _ _ hit st _
  · exact f.slot w (Factor.trans fac (poolFactor valid)) _ _ (.inl rd)
  exact f.slot w (Factor.trans fac (poolFactor valid)) _ _ (.inr un)

/-- Only the raw heap and history are fixed. The pool frame handles
changes to the SC frontiers and the device logs. -/
private theorem quietFrame (valid : ConcGhost.Valid p types s env g)
    (idx : index p = some env) (sc : schemaOK env = true)
    (q : Quiet s.heap s'.heap) (f : PoolFrame p g s.heap s'.heap P) :
    Frame p s s' g tid y i bm bm := by
  refine ⟨⟨env,idx,sc⟩,valid.history,packLogExt_refl _,rfl,valid.separated.pools,
    poolFactor valid,Prov.roOwnedFactor valid,
    Prov.rwCovered valid,Prov.uniqueDeposits valid,fun sub fac => Factor.trans sub fac,fun _ fac => fac,?_,?_,?_,
    fun _ _ h => f.owned h,fun _ fac _ _ _ _ _ h => f.caps h fac,poolTimes valid f⟩
  · rw [q.raw]; exact fun _ _ hit => ⟨_,hit,rfl,rfl⟩
  · rw [q.raw]; exact fun _ h => ⟨h,rfl⟩
  · rw [q.raw]; exact fun _ _ _ h => h

theorem outsidePut {l j} (len : ds.length = m.bytes.length)
    (out : Outside m.loc m.off m.bytes.length l j) :
    (Provenance.put bm m.loc m.off ds).find? (l,j) = bm.find? (l,j) := by
  apply Provenance.outside
  rw [len]
  by_cases eq : l = m.loc
  · by_cases lo : j < m.off
    · exact .inr (.inl lo)
    exact .inr (.inr (Nat.le_of_not_lt (fun hi => out ⟨eq.symm,Nat.le_of_not_lt lo,hi⟩)))
  exact .inl eq

/-- The active phase rules out readable shares of the written slots in
every factor of the global product, including the pool component. -/
private theorem atomicWriteFrame (valid : ConcGhost.Valid p types s env g)
    (idx : index p = some env) (sc : schemaOK env = true)
    (sn : Sent p.wordWidth s.heap s'.heap m) (real : RealizesBytes p.wordWidth s.heap.raw ds m.bytes)
    (old : Prov.ProvInv p types env s g bm z) :
    Frame p s s' g tid y i bm (Provenance.put bm m.loc m.off ds) := by
  have f := sn.frame valid idx sc
  have safe {W l j} (fac : Factor W g.globalWorld) (hit : Prov.ByteIn s.heap.raw W l j) :
      Outside m.loc m.off m.bytes.length l j := by
    rcases hit with ⟨_,get,st⟩ | rd
    · exact f.staticBlock _ _ get st _
    exact f.slot _ fac _ _ (.inl rd)
  refine ⟨⟨env,idx,sc⟩,valid.history,packLogExt_refl _,rfl,valid.separated.pools,
    poolFactor valid,Prov.roOwnedFactor valid,
    Prov.rwCovered valid,Prov.uniqueDeposits valid,fun sub fac => Factor.trans sub fac,fun _ fac => fac,
    (Provenance.write old.realHeap real sn.write).1,?_,?_,
    fun _ _ h => f.owned h,fun _ fac _ _ _ _ _ h => f.caps h fac,poolTimes valid f⟩
  · intro W l j fac hit
    refine ⟨?_,outsidePut (Provenance.length real) (safe fac hit)⟩
    rcases hit with ⟨_,get,st⟩ | rd
    · exact .inl ⟨_,RawHeap.static_preserved get st (.inl sn.write),st⟩
    exact .inr rd
  intro W l o n xs fac _ cover rd
  exact (f.read l o n (fun _ lo hi => safe fac (cover _ lo hi))).trans rd

theorem staticBack {raw raw' : RawHeap} {l o n j blk}
    (ch : Changes l o n raw raw') (get : raw'.getBlock j = some blk) (st : blk.isStatic = true) :
    raw.getBlock j = some blk := by
  have rel := ch.2.2
  change blockAt raw'.blocks j = some blk at get
  change blockAt raw.blocks j = some blk
  generalize raw.blocks = xs at rel ⊢
  generalize raw'.blocks = ys at get rel
  induction xs generalizing ys with
  | nil => cases ys <;> first | cases get | cases rel
  | cons a xs ih =>
    cases ys with
    | nil => cases get
    | cons c ys =>
      rw [at_cons,rel.1.loc] at get
      rw [at_cons]
      split at get
      · rename_i eq; cases get
        rw [ite_eq_left eq,rel.1.staticEq (rel.1.static.symm.trans st)]
      rename_i ne; rw [ite_eq_right ne]; exact ih ys get rel.2

structure BookStep (p : Prog) (s s' : ConcState) (g : ConcGhost)
    (bm bm' : ByteMap) (z' : MsgMap) : Prop where
  heap : RealizesHeap p.wordWidth s'.heap.raw bm'
  msgs : RealizesMsgs p.wordWidth s'.heap.raw z' s'.heap.msgs
  static : StaticTags p s'.heap.raw (Prov.Book bm' z')
  latest : LatestTags s'.heap.msgs (Prov.Book bm' z')
  history : ∀ k b, g.atoms.find? k = some b → ∀ (j : Nat) (m : MemMsg),
    s'.heap.msgs[j]? = some m → m.matchesObject b.loc b.phase.off b.phase.width k = true →
    ∃ ds, z'[j]? = some ds ∧ MsgTags p s g bm b m ds

theorem priorMsg {j : Nat} (old : Prov.ProvInv p types env s g bm z)
    (hit : g.atoms.find? k = some b) (get : s.heap.msgs[j]? = some m)
    (obj : m.matchesObject b.loc b.phase.off b.phase.width k = true) :
    ∃ ds, z[j]? = some ds ∧ MsgTags p s g bm b m ds := by
  obtain ⟨ds,labels,tag,ptr⟩ := old.messages _ _ hit _ _ get obj
  refine ⟨ds,labels,ptr,?_⟩
  intro no
  cases ty : b.ty <;> rw [ty] at tag <;> try exact tag
  exact (no _ _ ty).elim

private theorem quietBook (old : Prov.ProvInv p types env s g bm z)
    (q : Quiet s.heap s'.heap) : BookStep p s s' g bm bm z := by
  refine ⟨by rw [q.raw]; exact old.realHeap,by rw [q.raw,q.msgs]; exact old.realMsgs,
    by rw [q.raw]; exact old.static,by rw [q.msgs]; exact old.latest,?_⟩
  intro _ _ hit _ _ get obj
  rw [q.msgs] at get
  exact priorMsg old hit get obj

private theorem writeBook (old : Prov.ProvInv p types env s g bm z)
    (sn : Sent p.wordWidth s.heap s'.heap m) (hit : g.atoms.find? k = some b)
    (obj : m.matchesObject b.loc b.phase.off b.phase.width k = true)
    (real : RealizesBytes p.wordWidth s.heap.raw ds m.bytes) (tag : MsgTags p s g bm b m ds) :
    BookStep p s s' g bm (Provenance.put bm m.loc m.off ds) (ds :: z) := by
  obtain ⟨stable,heap⟩ := Provenance.write old.realHeap real sn.write
  have ch := write_changes sn.write
  have len := Provenance.length real
  refine ⟨heap,?_,⟨old.static.checked,?_⟩,?_,?_⟩
  · rw [sn.msgs]
    exact ⟨stable.bytes real,stable.msgs old.realMsgs⟩
  · obtain ⟨_,_,inst,tags⟩ := old.static.installed
    rw [ch.1]
    refine ⟨_,_,inst,?_⟩
    rintro l j d get ⟨blk,found,st⟩
    have prev := staticBack ch found st
    have ne : l ≠ m.loc := by
      intro eq
      rw [eq] at prev
      have wr := sn.write
      rw [RawHeap.writeBytes,prev] at wr
      dsimp only at wr
      split at wr
      · rename_i good; cases st.symm.trans good.2.1
      cases wr
    exact (Provenance.outside (.inl ne)).trans (tags _ _ _ get ⟨_,prev,st⟩)
  · have ordered := sn.consistent.ordered
    rw [sn.msgs] at ordered ⊢
    refine Placement.ByteTagWf.latestPush old.latest ordered len rfl (fun _ _ h => h) ?_ ?_
    · intro j d get
      exact (Provenance.inside _ (List.getElem?_eq_some_iff.mp get).1).trans get
    intro l j _ out prev
    exact (outsidePut len (fun h => out (MemMsg.covers_iff.mpr h))).trans prev
  intro k' b' found j msg get matchM
  rw [sn.msgs] at get
  cases j with
  | zero =>
    cases get
    have eq := (match_info matchM).2.2.2.symm.trans (match_info obj).2.2.2
    rw [eq,hit] at found; cases found
    exact ⟨ds,rfl,tag⟩
  | succ j => exact priorMsg old found (j := j) get matchM

private theorem MsgTags.move (tr : Frame p s s' g tid y i bm bm')
    (f : PoolFrame p g s.heap s'.heap P) (tags : MsgTags p s g bm b m ds) :
    MsgTags p s' (replaceGhost g tid y i) bm' b m ds := by
  refine ⟨?_,tags.2⟩
  intro pid ps ty
  obtain ⟨j,e,pd,arm,get,sat,id,dom,enc,labels,own,tag⟩ := tags.1 _ _ ty
  exact ⟨j,e,pd,arm,get,f.entry sat,id,dom,f.slots enc,labels,f.owned own,tr.live _ _ get tag⟩

theorem MsgTags.atom {L : Prop} (tags : MsgTags p s g bm b m ds)
    (live : ∀ pid ps, b.ty = .ptr pid ps → ∀ e pd arm,
      ConcEntrySat p s.heap.raw g.pools g.log e pd arm → e.pid = pid →
      DomPoolsAt g.pools m.relView ps e.pools →
      OwnedEntry p s.heap g.pools g.atoms g.log m.relView e → L → Slots.Live s.heap.raw e.slotVals) :
    AtomTags p.wordWidth s.heap.raw b.ty (ObjectReps b) L m.bytes ds := by
  cases ty : b.ty with
  | scalar | pair128 => exact tags.2 (by rw [ty]; intro _ _ bad; cases bad)
  | ptr =>
    obtain ⟨_,_,_,_,_,sat,id,dom,enc,labels,own,_⟩ := tags.1 _ _ ty
    exact ⟨_,enc,labels,live _ _ ty _ _ _ sat id dom own⟩

/-- The latest matching message is latest at each covered byte, since
its timestamp is the maximum over the entire range. -/
theorem latestRange {h : ViewHeap} {j : Nat} (latest : LatestTags h.msgs (Prov.Book bm z))
    (real : RealizesMsgs p.wordWidth h.raw z h.msgs) (get : h.msgs[j]? = some m) (labels : z[j]? = some ds)
    (mx : m.ts = h.maxTsRange m.loc m.off m.bytes.length) :
    (Prov.Book bm z).range m.loc m.off ds := by
  intro n d atD
  have lt := (List.getElem?_eq_some_iff.mp atD).1
  rw [Provenance.length (real.get labels get)] at lt
  have lo := Nat.le_add_right m.off n
  have hi := Nat.add_lt_add_left lt m.off
  have cov := MemMsg.covers_iff.mpr (show m.loc = m.loc ∧ _ from ⟨rfl,lo,hi⟩)
  have eq := Nat.le_antisymm (historyView_get_ge_of_mem (List.mem_of_getElem? get) cov)
    (Nat.le_trans (range_ge h.maxView lo hi) (Nat.le_of_eq mx.symm))
  obtain ⟨xs,x,hit,idx,byte⟩ := latest _ _ get _ cov eq
  change z[j]? = some xs at hit
  cases labels.symm.trans hit
  rw [Nat.add_sub_cancel_left,atD] at idx
  cases idx; exact byte

private theorem carrySaved {frames stack j cur}
    (tr : Frame p s s' g tid y i bm bm')
    (tags : ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      Prov.ActivationProv p s g bm j fr.frameId cur
        (fun j => cur.join (fr.savedDeps.get j)) fr.regs a.toActivation) frames stack)
    (prod : worldProduct (stack.map (fun a => a.frameWorld)) = some w)
    (fac : Factor w g.globalWorld) :
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      Prov.ActivationProv p s' (replaceGhost g tid y i) bm' j fr.frameId cur
        (fun j => cur.join (fr.savedDeps.get j)) fr.regs a.toActivation) frames stack := by
  induction frames generalizing stack w with
  | nil => cases stack <;> exact tags
  | cons fr fs ih =>
    cases stack with
    | nil => cases tags
    | cons a stack =>
      obtain ⟨_,tail,op⟩ := option_bind_some prod
      obtain ⟨⟨caps,vals⟩,rest⟩ := tags
      exact ⟨⟨tr.capList tr.live caps (fac.parts op).1,
        fun _ _ _ hv get => tr.val tr.live (vals _ _ _ hv get) (.inl rfl)⟩,
        ih rest tail (fac.parts op).2⟩

private theorem carryRunning {j : Nat}
    (tr : Frame p s s' g tid y i bm bm')
    (post : ConcGhost.Valid p types s' env (replaceGhost g tid y i))
    (gh : (replaceGhost g tid y i).threads.find? j = some tg) (th : s'.threads.find? j = some t)
    (ready : t.completed = none) (tags : Prov.RunningProvWithRet p s g bm j t tg) :
    Prov.RunningProvWithRet p s' (replaceGhost g tid y i) bm' j t tg := by
  obtain ⟨_,get,_,_,wf,_⟩ := at_thread post th (packLogExt_refl _)
  rw [gh] at get; cases get
  have body := wf.body
  rw [ThreadBodyWf,ready] at body
  obtain ⟨_,_,_,_,_,_,prod⟩ := body
  obtain ⟨_,tail,op⟩ := option_bind_some prod
  have fac : Factor tg.threadWorld g.globalWorld := thread_fac (g := replaceGhost g tid y i) post gh
  obtain ⟨⟨⟨caps,vals⟩,saved⟩,ret⟩ := tags
  exact ⟨⟨⟨tr.capList tr.live caps (fac.parts op).1,
    fun _ _ _ hv hit => tr.val tr.live (vals _ _ _ hv hit) (.inl rfl)⟩,
    carrySaved tr saved tail (fac.parts op).2⟩,ret⟩

private theorem carryCompleted {j : Nat} {vs : List RawVal}
    (tr : Frame p s s' g tid y i bm bm') (f : PoolFrame p g s.heap s'.heap P)
    (fac : Factor tg.threadWorld g.globalWorld) (tags : Prov.CompletedProv p s g bm j t tg vs) :
    Prov.CompletedProv p s' (replaceGhost g tid y i) bm' j t tg vs := by
  obtain ⟨⟨ext,vis,_,_,handles⟩,caps,vals⟩ := tags
  have caps' := tr.capList tr.live caps fac
  have res' := caps'.toCapListVis
  refine ⟨⟨ext,?_,res',fun _ mem => CapList_linked res' mem,handles⟩,caps',?_⟩
  · generalize tg.rootRet.vals = ts at vis ⊢
    clear vals
    induction ts generalizing vs with
    | nil => cases vs <;> exact vis
    | cons ty ts ih =>
      cases vs with
      | nil => cases vis
      | cons x xs => exact ⟨⟨f.value vis.1.1,f.visible vis.1.2⟩,ih vis.2⟩
  generalize tg.rootRet.vals = ts at vals ⊢
  clear vis
  induction ts generalizing vs with
  | nil => cases vs <;> exact vals
  | cons ty ts ih =>
    cases vs with
    | nil => cases vals
    | cons x xs => exact ⟨tr.val tr.live vals.1 (.inl rfl),ih vals.2⟩

private def Incoming (p : Prog) (s s' : ConcState) (g g' : ConcGhost) (bm : ByteMap) :=
  ∀ j tg t, g'.threads.find? j = some tg → s'.threads.find? j = some t →
    (t.completed = none → Prov.RunningProvWithRet p s g bm j t tg) ∧
    ∀ vs, t.completed = some vs → t.joined = false → Prov.CompletedProv p s g bm j t tg vs

private theorem rebuild (ver : verifyProg p = .ok ()) (idx : index p = some env)
    (post : ConcGhost.Valid p types s' env (replaceGhost g tid y i))
    (tr : Frame p s s' g tid y i bm bm') (f : PoolFrame p g s.heap s'.heap P)
    (old : Prov.ProvInv p types env s g bm z) (locs : s'.heap.raw.staticLocs = s.heap.raw.staticLocs)
    (book : BookStep p s s' g bm bm' z')
    (threads : Incoming p s s' g (replaceGhost g tid y i) bm) :
    Prov.ProvInv p types env s' (replaceGhost g tid y i) bm' z' := by
  refine ⟨book.heap,book.msgs,book.static,tr.staticElems old locs,book.latest,?_,?_,?_,?_⟩
  · intro j a r gh th ready
    obtain ⟨⟨⟨caps,vals⟩,saved⟩,ret⟩ := carryRunning tr post gh th ready ((threads _ _ _ gh th).1 ready)
    exact ⟨caps,vals,saved,ret⟩
  · intro j a r vs gh th done waiting
    exact carryCompleted tr f (thread_fac (g := replaceGhost g tid y i) post gh)
      ((threads _ _ _ gh th).2 _ done waiting)
  · intro k b hit
    obtain ⟨m,mem,obj,mx,read⟩ := (post.heap _ (packLogExt_refl _) post.history).atomic.latest _ _ hit
    obtain ⟨j,get⟩ := at_index.mp mem
    obtain ⟨ds,labels,tags⟩ := book.history _ _ hit _ _ get obj
    have now := tags.move tr f
    obtain ⟨loc,off,len,_⟩ := match_info obj
    refine ⟨_,ds,read,?_,now.atom (fun _ _ _ _ _ _ _ _ _ _ bad => bad.elim),?_⟩
    · rw [← loc,← off]
      exact latestRange book.latest book.msgs get labels (by rw [loc,off,len]; exact mx)
    intro pid ps ty
    obtain ⟨_,_,_,_,get,sat,id,dom,enc,eq,_,tag⟩ := now.1 _ _ ty
    exact ⟨_,_,_,_,get,sat,id,enc,eq,m,mem,obj,mx,dom,tag⟩
  intro k b hit j msg get obj
  obtain ⟨ds,labels,tags⟩ := book.history _ _ hit _ _ get obj
  have now := tags.move tr f
  refine ⟨ds,labels,now.atom ?_,now.1⟩
  intro pid ps ty e pd arm sat id dom own
  rw [← id] at ty
  exact Prov.targetLive ver idx post hit ty dom sat own

theorem savedView {frames stack} {cur cur' : View} (le : cur.le cur')
    (tags : ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      Prov.ActivationProv p s g bm tid fr.frameId cur
        (fun j => cur.join (fr.savedDeps.get j)) fr.regs a.toActivation) frames stack) :
    ListMatches (fun (fr : ConcFrame) (a : FrameGhost) =>
      Prov.ActivationProv p s g bm tid fr.frameId cur'
        (fun j => cur'.join (fr.savedDeps.get j)) fr.regs a.toActivation) frames stack := by
  induction frames generalizing stack with
  | nil => cases stack <;> exact tags
  | cons fr fs ih =>
    cases stack with
    | nil => cases tags
    | cons a stack =>
      obtain ⟨⟨caps,vals⟩,rest⟩ := tags
      exact ⟨⟨caps.mono_view le (fun _ _ _ h a => a.mono_view h),
        fun _ _ _ hv hit => Prov.ValProv.mono_view (vals _ _ _ hv hit) le (View.join_mono_left le _)⟩,ih rest⟩

/-- A broadcast changes only acquisition views of running peers. The
scheduled activation keeps its call stack and receives the new tags. -/
private theorem incoming {ts : SortedMap Nat ThreadState} {u : ThreadState} {next : Expr}
    (valid : ConcGhost.Valid p types s env g)
    (old : Prov.ProvInv p types env s g bm z)
    (get : s.threads.find? tid = some t) (ga : g.threads.find? tid = some tg)
    (id : t.tid = tid) (on : t.completed = none) (l : Local p g s.heap (resumed t next) tg.toActivation u y i)
    (updates : ts = s.threads ∨ Broadcast s (resumed t next) ts)
    (tags : Tags p s g bm t tg.frameWorld u y i) :
    Incoming p s {s with heap := h,threads := ts.insert tid u} g (replaceGhost g tid y i) bm := by
  intro j a r gh th
  change (ts.insert tid u).find? j = some r at th
  by_cases eq : j = tid
  · subst j
    rw [replace_find,ga,Option.map_some,ite_eq_left rfl] at gh
    rw [SortedMap.find?_insert_same] at th
    cases gh; cases th
    constructor
    · intro _
      have frame : u.frameId = t.frameId := l.same.frame
      have le : t.curView.le u.curView := l.cur
      obtain ⟨_,_,saved,ret⟩ := old.threads _ _ _ ga get on
      refine ⟨?_,ret.ofStep (tg := tg) valid ga get on l.scope⟩
      rw [Prov.RunningProv,frame,l.same.calls]
      refine ⟨⟨?_,tags.2⟩,savedView le saved⟩
      rw [← id]
      exact tags.1.mono_view le (fun _ _ _ h a => a.mono_view h)
    intro vs done
    cases (l.same.done.trans on).symm.trans done
  rw [replace_other g y i eq] at gh
  rw [SortedMap.find?_insert_ne _ _ eq] at th
  have peer : ∃ t', s.threads.find? j = some t' ∧
      (r = t' ∨ (t'.completed = none ∧ r.completed = none ∧ r.regs = t'.regs ∧
        r.callStack = t'.callStack ∧ r.frameId = t'.frameId ∧ r.curView = t'.curView ∧
        ∀ j, r.effView j = t'.effView j)) := by
    rcases updates with rfl | all
    · exact ⟨_,th,.inl rfl⟩
    rw [all] at th
    obtain ⟨t',hit,rfl⟩ := map_some th
    refine ⟨t',hit,?_⟩
    by_cases ready : t'.completed.isNone = true
    · rw [ite_eq_left ready]
      have live := Option.isNone_iff_eq_none.mp ready
      exact .inr ⟨live,live,rfl,rfl,rfl,rfl,fun _ => rfl⟩
    rw [ite_eq_right ready]
    exact .inl rfl
  obtain ⟨t',hit,rfl | ⟨ready,live,regs,stack,frame,cur,eff⟩⟩ := peer
  · refine ⟨?_,fun _ done wait => old.completed _ _ _ _ gh hit done wait⟩
    intro ready
    obtain ⟨caps,vals,saved,ret⟩ := old.threads _ _ _ gh hit ready
    exact ⟨⟨⟨caps,vals⟩,saved⟩,ret⟩
  constructor
  · intro _
    obtain ⟨caps,vals,saved,ret⟩ := old.threads _ _ _ gh hit ready
    refine ⟨?_,ret⟩
    rw [Prov.RunningProv,regs,stack,frame,cur]
    refine ⟨⟨caps,?_⟩,saved⟩
    intro j v x hv hit
    rw [eff]
    exact vals _ _ _ hv hit
  intro vs done
  cases live.symm.trans done

private theorem preserve {op : EffectOp} {next : Expr} {ev : ConcAction}
    (ver : verifyProg p = .ok ()) (idx : index p = some env) (sc : schemaOK env = true)
    (valid : ConcGhost.Valid p types s env g) (old : Prov.ProvInv p types env s g bm z)
    (get : s.threads.find? tid = some t) (expr : t.expr = .step (.effect op) next)
    (post : ConcGhost.Valid p types s' env (replaceGhost g tid y i))
    (f : PoolFrame p g s.heap s'.heap P)
    (threads : Incoming p s s' g (replaceGhost g tid y i) bm)
    (edit : Update p types g s (resumed t next) op bm s'.heap ev) :
    ∃ ed, Prov.ProvInv p types env s' (replaceGhost g tid y i) (ed.bytes bm) (ed.messages z) ∧
      Prov.UnaryEdit p types s s' bm ⟨tid,ev⟩ ed := by
  rcases edit with q | ⟨m,k,b,enc,sn,hit,obj,code,pub,encoded,tags⟩
  · exact ⟨.keep,rebuild ver idx post (quietFrame valid idx sc q f) f old
      (by rw [q.raw]) (quietBook old q) threads,
      .keep q.raw q.msgs⟩
  have real := encoded.realize.1
  exact ⟨.write m.loc m.off (enc.labels p.wordWidth m.bytes),
    rebuild ver idx post (atomicWriteFrame valid idx sc sn real old) f old (write_changes sn.write).1
      (writeBook old sn hit obj real tags) threads,
    .write (msg := m) (enc := enc) get (code _ _ rfl rfl expr) pub encoded sn.write sn.msgs⟩

end Provenance
end SoundnessEffect

open SoundnessEffect

private theorem effect_step_with_tags {bm : Placement.ByteMap} {zs : Placement.MsgMap}
    {track : Prop} {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState} {op : EffectOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (source : (¬ track) ∨ Prov.ProvInv p types env s g bm zs)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.effect op) next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      (track → ∃ ed, Prov.ProvInv p types env s' g' (ed.bytes bm) (ed.messages zs) ∧
        Prov.UnaryEdit p types s s' bm ev ed) := by
  obtain ⟨run,_,hit,id,on,join,allowed⟩ := choice
  rw [get] at hit; cases hit
  rw [expr] at allowed
  have sched : Scheduled p s (resumed t next) c op := by
    cases op <;> exact allowed
  have wf : ConcStateWf p types s := ⟨ver,col,(by rw [run]; intro bad; cases bad),
    fun _ => ⟨env,g,idx,valid⟩⟩
  obtain ⟨tg,ga,_,_,tw,_⟩ := at_thread valid get (packLogExt_refl _)
  have body := tw.body
  rw [ThreadBodyWf,on] at body
  obtain ⟨_,act,⟨ft,func,checked,z,verified⟩,_⟩ := body
  rw [expr] at checked verified
  obtain ⟨y,edge,_,cont⟩ := checked.step_inv
  obtain ⟨_,edge',after⟩ := option_bind_some verified
  rw [edge] at edge'; cases edge'
  have ctx : Context p types env ft g s (resumed t next) tg.toActivation tg.threadWorld :=
    ⟨valid,idx,schema_ok wf idx,act,checked.agrees,
      ⟨tw.views.release,tw.views.current,tw.views.acquire,tw.views.readable⟩,wf.collected,func⟩
  have old : track → Prov.ProvInv p types env s g bm zs := fun h =>
    source.elim (fun off => (off h).elim) (fun inv => inv)
  have src : Source p types env s g (resumed t next) tg.toActivation bm track := by
    refine ⟨source.imp_right (fun inv => ⟨_,inv⟩),?_⟩
    intro enabled
    obtain ⟨caps,vals,_⟩ := (old enabled).threads _ _ _ ga get on
    rw [← id] at caps
    exact ⟨caps,vals⟩
  obtain ⟨h,u,ev,i,ts,step,heap,l,bound,change,updates,tags⟩ :=
    execute (mmio := mmio) src ctx sched edge
  obtain ⟨fac,localWf⟩ := commit_valid valid get ga on func cont ⟨z,after⟩ heap l bound
  have view := View.trans (View.join_le tw.views.current (View.refl _))
    (View.trans tw.views.acquire heap.inc)
  have result := peers_valid (updates.imp_right And.right) view localWf
  have ghost := change.ghost (c := c) ga fac wf.status (l.same.done.trans on)
    ctx.heap.consistent.ordered updates result
  refine ⟨_,⟨c.tid,ev⟩,_,?_,ghost,?_⟩
  case refine_2 =>
    intro enabled
    obtain ⟨localTags,edit⟩ := tags enabled
    obtain ⟨_,frame⟩ := heap.frame
    exact preserve ver idx ctx.schema valid (old enabled) get expr result frame
      (incoming valid (old enabled) get ga id on l (updates.imp_right And.right) localTags) edit
  rw [stepConc,run,get]
  dsimp only
  rw [on,join,id]
  have ne : (c.tid != c.tid) = false := by
    change (!(c.tid == c.tid)) = false
    rw [nat_beq_self]; rfl
  rw [ne,func,ite_eq_right (by intro bad; cases bad)]
  dsimp only
  have eq : Conc.transition p ft mmio ext limit s t c =
      some ({s with heap := h,threads := ts},u,ev) := by
    rw [Conc.transition,expr]; exact step
  rw [eq,run]

/-- Execute an effect with the supplied ghost, retaining the witness for
the continuation, peer acquisitions and any atomic publication. -/
theorem step_effect_ghost {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {c : SchedChoice} {t : ThreadState} {op : EffectOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.effect op) next) :
    ∃ s' ev g', stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev := by
  obtain ⟨_,_,_,step,ghost,_⟩ := effect_step_with_tags (mmio := mmio) (ext := ext) (limit := limit)
    (bm := SortedMap.empty) (zs := []) (track := False) ver col idx valid (.inl (fun h => h)) choice get expr
  exact ⟨_,_,_,step,ghost⟩

/-- Execute an effect, preserving provenance with the same ghost witness
and recording the corresponding edit of the byte and message maps. -/
theorem step_effect_prov {p : Prog} {types : ProgTypes} {s : ConcState} {env : Verify.Env}
    {g : ConcGhost} {m : Placement.ByteMap} {z : Placement.MsgMap} {c : SchedChoice}
    {t : ThreadState} {op : EffectOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (ver : verifyProg p = .ok ()) (col : collectProgTypes p = some types)
    (idx : Verify.index p = some env) (valid : ConcGhost.Valid p types s env g)
    (inv : Prov.ProvInv p types env s g m z)
    (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.effect op) next) :
    ∃ s' ev g' ed, stepConc p types mmio ext limit s c = .ok s' ev ∧
      GhostStep p types s env g c s' g' ev ∧
      Prov.ProvInv p types env s' g' (ed.bytes m) (ed.messages z) ∧
      Prov.UnaryEdit p types s s' m ev ed := by
  obtain ⟨_,_,_,step,ghost,tracked⟩ :=
    effect_step_with_tags (mmio := mmio) (ext := ext) (limit := limit) (track := True)
      ver col idx valid (.inr inv) choice get expr
  obtain ⟨_,tags,edit⟩ := tracked trivial
  exact ⟨_,_,_,_,step,ghost,tags,edit⟩

/-- A scheduled effect instruction makes one concrete step and preserves the
concurrent invariant, with the same program and collected type table. -/
theorem step_effect_sound {p : Prog} {types : ProgTypes} {s : ConcState} {c : SchedChoice}
    {t : ThreadState} {op : EffectOp} {next : Expr}
    {mmio : MmioOracle} {ext : ExternOracle} {limit : Nat}
    (wf : ConcStateWf p types s) (choice : AdmissibleChoice p s c)
    (get : s.threads.find? c.tid = some t) (expr : t.expr = .step (.effect op) next) :
    ∃ s' ev, stepConc p types mmio ext limit s c = .ok s' ev ∧ ConcStateWf p types s' := by
  obtain ⟨env,g,idx,valid⟩ := wf.model choice.1
  obtain ⟨s',ev,_,step,ghost⟩ :=
    step_effect_ghost (mmio := mmio) (ext := ext) (limit := limit)
      wf.verified wf.collected idx valid choice get expr
  exact ⟨s',ev,step,ghost.toStateWf wf.verified wf.collected idx⟩

end LambekSpec
