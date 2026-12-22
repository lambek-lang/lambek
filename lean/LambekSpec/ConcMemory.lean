import LambekSpec.PackSemantics

/-! Byte histories over the sequential heap. Timestamps order overlapping
messages only. A phase names one whole atomic object, never a subrange. -/
namespace LambekSpec

structure MemMsg where
  loc : Loc
  off : Nat
  bytes : List UInt8
  nonempty : 0 < bytes.length
  ts : Nat
  positive : 0 < ts
  relView : View
  isAtomic : Bool
  phaseId : Nat
  tid : Nat

def MemMsg.stamp (m : MemMsg) := View.range m.loc m.off m.bytes.length m.ts

def MemMsg.covers (m : MemMsg) (l b : Nat) :=
  decide (m.loc = l ∧ m.off ≤ b ∧ b < m.off + m.bytes.length)

theorem MemMsg.covers_iff {m : MemMsg} {l b} :
    m.covers l b = true ↔ m.loc = l ∧ m.off ≤ b ∧ b < m.off + m.bytes.length :=
  decide_eq_true_iff

def MemMsg.matchesObject (m : MemMsg) (l off n pid : Nat) :=
  m.isAtomic && decide (m.loc = l ∧ m.off = off ∧ m.bytes.length = n ∧ m.phaseId = pid)

def MemMsg.byteAt (m : MemMsg) (l b : Nat) :=
  if m.covers l b then listGet m.bytes (b - m.off) else none

def historyView : List MemMsg → View
  | [] => .empty
  | m :: ms => (historyView ms).join m.stamp

theorem historyView_cons (m ms) : historyView (m :: ms) = (historyView ms).join m.stamp := rfl

theorem stamp_le_history {m : MemMsg} {ms} (mem : m ∈ ms) : m.stamp.le (historyView ms) := by
  induction ms with
  | nil => cases mem
  | cons a ms ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact View.right _ _
    · exact View.trans (ih rest) (View.left _ _)

theorem historyView_get_ge_of_mem {m : MemMsg} {ms l i} (mem : m ∈ ms)
    (cov : m.covers l i = true) : m.ts ≤ (historyView ms).get (l,i) := by
  obtain ⟨rfl,lo,hi⟩ := MemMsg.covers_iff.mp cov
  have b := stamp_le_history mem (m.loc,i)
  rwa [MemMsg.stamp, View.get_range_in lo hi] at b

/-! A single interval operation implements phase changes and provenance erasure. -/
private def paint {α : Type} (a : SortedMap (Loc × Nat) α) (l off : Nat) (v : Option α) :
    Nat → SortedMap (Loc × Nat) α
  | 0 => a
  | n+1 =>
    let m := paint a l off v n
    match v with
    | none => m.erase (l,off+n)
    | some x => m.insert (l,off+n) x

private theorem paint_in {α : Type} (a : SortedMap (Loc × Nat) α) (l off : Nat) (v : Option α)
    {n i} (lt : i < n) : (paint a l off v n).find? (l,off+i) = v := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [paint.eq_def]
    by_cases e : i = n
    · subst i; cases v
      · exact SortedMap.find?_erase_same _ _
      · exact SortedMap.find?_insert_same _ _ _
    have ne : (l,off+i) ≠ (l,off+n) := fun h => e (Nat.add_left_cancel (congrArg Prod.snd h))
    have prev := ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e)
    cases v
    · exact (SortedMap.find?_erase_ne _ ne).trans prev
    · exact (SortedMap.find?_insert_ne _ _ ne).trans prev

private theorem paint_out {α : Type} (a : SortedMap (Loc × Nat) α) (l off n : Nat)
    (v : Option α) {k} (out : ∀ i, i < n → k ≠ (l,off+i)) :
    (paint a l off v n).find? k = a.find? k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paint.eq_def]
    have prev := ih (fun i lt => out i (Nat.lt_succ_of_lt lt))
    have ne := out n (Nat.lt_succ_self _)
    cases v
    · exact (SortedMap.find?_erase_ne _ ne).trans prev
    · exact (SortedMap.find?_insert_ne _ _ ne).trans prev

structure AtomicPhase where
  phaseId : Nat
  initFrontier : View
  off : Nat
  width : Nat
deriving DecidableEq

structure AtomicPhaseMap where
  generation : Nat := 0
  active : SortedMap (Loc × Nat) AtomicPhase := .empty

namespace AtomicPhaseMap
variable (a : AtomicPhaseMap) (l off n : Nat)

def change (v : View) (promote : Bool) : AtomicPhaseMap :=
  if promote then
    let g := a.generation + 1
    ⟨g,paint a.active l off (some ⟨g,v,off,n⟩) n⟩
  else ⟨a.generation,paint a.active l off none n⟩

def lookupObject : Option AtomicPhase := do
  let p ← a.active.find? (l,off)
  guard (p.off = off ∧ p.width = n ∧ 0 < n)
  guard ((List.range n).all fun i => decide (a.active.find? (l,off+i) = some p))
  return p

theorem promote_byte (i : Nat) (v : View) (lt : i < n) :
    (a.change l off n v true).active.find? (l,off+i) = some ⟨a.generation+1,v,off,n⟩ :=
  paint_in a.active l off _ lt

theorem demote_byte (i : Nat) (v : View) (lt : i < n) :
    (a.change l off n v false).active.find? (l,off+i) = none :=
  paint_in a.active l off none lt

theorem untouched_byte (v : View) (up : Bool) {k} (out : ∀ i, i < n → k ≠ (l,off+i)) :
    (a.change l off n v up).active.find? k = a.active.find? k := by
  cases up
  · exact paint_out a.active l off n none out
  · exact paint_out a.active l off n (some ⟨a.generation+1,v,off,n⟩) out

theorem fresh (v : View) : a.generation < (a.change l off n v true).generation :=
  Nat.lt_succ_self _
end AtomicPhaseMap

def slotByteOff (ww : WordWidth) (fieldOff slotIdx : Nat) := fieldOff + slotIdx * ww.byteWidth

structure SlotOrigin where
  targetPool : Nat
  originView : View
  packPid : Option PackId
  slotIdx : Nat
deriving DecidableEq

abbrev FieldOriginMap := SortedMap (Loc × Nat) SlotOrigin

namespace FieldOriginMap
variable (ww : WordWidth) (m : FieldOriginMap) (l fieldOff slotIdx : Nat)

def recordSlot (o : SlotOrigin) : FieldOriginMap := m.insert (l,slotByteOff ww fieldOff slotIdx) o

def recordPackSlots (pid : PackId) (slots : List (Nat × Nat × View)) : FieldOriginMap :=
  slots.foldl (fun acc (i,p,v) => acc.recordSlot ww l fieldOff i ⟨p,v,some pid,i⟩) m

/-- Erase origins whose slot starts in the half-open interval. -/
def eraseRange (off n : Nat) : FieldOriginMap := paint m l off none n

def lookupSlot := m.find? (l,slotByteOff ww fieldOff slotIdx)

theorem lookup_recordSlot_same (o) :
    (m.recordSlot ww l fieldOff slotIdx o).lookupSlot ww l fieldOff slotIdx = some o :=
  SortedMap.find?_insert_same _ _ _

theorem lookup_recordSlot_ne (o) {k f j} (ne : (k,slotByteOff ww f j) ≠ (l,slotByteOff ww fieldOff slotIdx)) :
    (m.recordSlot ww l fieldOff slotIdx o).lookupSlot ww k f j = m.lookupSlot ww k f j :=
  SortedMap.find?_insert_ne _ _ ne

theorem lookup_eraseRange_in {off n} (lo : off ≤ slotByteOff ww fieldOff slotIdx)
    (hi : slotByteOff ww fieldOff slotIdx < off+n) :
    (m.eraseRange l off n).lookupSlot ww l fieldOff slotIdx = none := by
  have e := paint_in m l off none (Nat.sub_lt_left_of_lt_add lo hi)
  rwa [Nat.add_sub_of_le lo] at e

theorem lookup_eraseRange_out {off n k}
    (out : ∀ i, i < n → (k,slotByteOff ww fieldOff slotIdx) ≠ (l,off+i)) :
    (m.eraseRange l off n).lookupSlot ww k fieldOff slotIdx = m.lookupSlot ww k fieldOff slotIdx :=
  paint_out m l off n none out
end FieldOriginMap

inductive MmioEvent where
  | load (w : IntWidth) (addr val : UInt64)
  | store (w : IntWidth) (addr val : UInt64)
deriving DecidableEq, Repr

structure ViewHeap where
  raw : RawHeap := {}
  msgs : List MemMsg := []
  phases : AtomicPhaseMap := {}
  sliceInit : SortedMap (Loc × Nat) View := .empty
  fieldOrigins : FieldOriginMap := .empty
  scFenceView : View := .empty
  scLoc : View := .empty
  ioLog : List (Nat × UInt64) := []
  mmioLog : List (Nat × MmioEvent) := []

namespace ViewHeap
variable (h : ViewHeap)

def projectRawHeap := h.raw

def initStatic (p : Prog) (code : List (FuncId × PhysAddr) := []) (start : PhysAddr := 4096) :=
  (RawHeap.initStaticHeap p code start).map fun r => ({ raw := r } : ViewHeap)

def maxView := historyView h.msgs
def maxTs (l off : Nat) := h.maxView.get (l,off)
def maxTsRange (l off n : Nat) := h.maxView.maxRange l off n

def readMsgByte (msgs : List MemMsg) (l off boundTs : Nat) : Option UInt8 :=
  match msgs with
  | [] => none
  | m :: ms =>
    if m.covers l off = true ∧ m.ts ≤ boundTs then m.byteAt l off else readMsgByte ms l off boundTs

def readByteAtView (v : View) (l off : Nat) : Option UInt8 :=
  match h.raw.getBlock l with
  | none => none
  | some b =>
    if b.alive = true ∧ off < b.size ∧ b.bytes.length = b.size then
      if b.isStatic then listGet b.bytes off >>= id else readMsgByte h.msgs l off (v.get (l,off))
    else none

def gather (v : View) (l off : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | n+1 => match h.readByteAtView v l off with
    | none => none
    | some x => (gather v l (off+1) n).map (x :: ·)

def readBytesAtView (v : View) (l off n : Nat) : Option (List UInt8) :=
  match h.raw.getBlock l with
  | none => none
  | some b =>
    if b.alive = true ∧ off+n ≤ b.size ∧ b.bytes.length = b.size then h.gather v l off n
    else none

def allocBlock (ww : WordWidth) (addr size align : Nat) (stack := false) : Option (Loc × ViewHeap) :=
  (h.raw.allocBlock ww addr size align stack).map fun (l,r) => (l,{h with raw := r})

def freeBlock (l : Loc) : Option ViewHeap :=
  (h.raw.freeBlock l).map fun r => {h with raw := r}

def message (tid l off : Nat) (bs : List UInt8) (pos : 0 < bs.length)
    (atomic : Bool) (pid : Nat) (rel : View) : MemMsg :=
  ⟨l,off,bs,pos,h.maxTsRange l off bs.length + 1,Nat.zero_lt_succ _,rel,atomic,pid,tid⟩

def publish (r : RawHeap) (m : MemMsg) (sc : Bool) : ViewHeap :=
  {h with raw := r, msgs := m :: h.msgs
          scLoc := if sc then h.scLoc.join m.stamp else h.scLoc
          scFenceView := if sc then h.scFenceView.join m.stamp else h.scFenceView}

def writeOrdinary (tid l off : Nat) (bs : List UInt8) (hpos : 0 < bs.length) :=
  let m := h.message tid l off bs hpos false 0 .empty
  (h.raw.writeBytes l off bs).map fun r => (h.publish r m false,m)

/-- Empty writes produce no message, so this message-returning API rejects them. -/
def writeOrdinary? (tid l off : Nat) (bs : List UInt8) :=
  if pos : 0 < bs.length then h.writeOrdinary tid l off bs pos else none

/-- Promotion publishes the observed bytes only if they agree with the sequential
projection. A stale, disagreeing read cannot roll back the raw heap. -/
def promoteAtomic (tid l off width : Nat) (v : View) (hpos : 0 < width) :
    Option (ViewHeap × MemMsg × Nat) :=
  match h.readBytesAtView v l off width, h.raw.getBlock l with
  | some bs, some b =>
    if len : bs.length = width then
      if b.alive = true ∧ b.isStatic = false ∧ h.raw.readBytes l off width = some bs ∧
          (List.range width).all (fun i => (h.phases.active.find? (l,off+i)).isNone) = true then
        let pid := h.phases.generation + 1
        let m := h.message tid l off bs (len.symm ▸ hpos) true pid v
        let a := h.phases.change l off width (v.joinRange l off width m.ts) true
        some ({h with phases := a, msgs := m :: h.msgs},m,pid)
      else none
    else none
  | _, _ => none

def demoteAtomic (l off width : Nat) : Option ViewHeap :=
  (h.phases.lookupObject l off width).map fun _ =>
    {h with phases := h.phases.change l off width .empty false}

/-- The caller supplies the current phase ID and a history candidate. SC
reads must also respect both global frontiers on every byte of the object. -/
def eligibleAtomicMsg (effView : View) (l off width phaseId : Nat) (isSc : Bool) (m : MemMsg) :=
  m.matchesObject l off width phaseId &&
  decide (effView.maxRange l off width ≤ m.ts) &&
  (!isSc || decide ((h.scLoc.join h.scFenceView).maxRange l off width ≤ m.ts))

def findAtomicMsg (l off width phaseId pickTs : Nat) :=
  h.msgs.find? fun m => m.matchesObject l off width phaseId && decide (m.ts = pickTs)

/-- Both SC frontiers advance on the object. The release view remains
attached to the message for a subsequent acquiring read. -/
def writeAtomic (tid l off : Nat) (bs : List UInt8) (hpos : 0 < bs.length)
    (phaseId : Nat) (relView : View) (isSc : Bool) : Option (ViewHeap × MemMsg) :=
  if (h.phases.lookupObject l off bs.length).map AtomicPhase.phaseId = some phaseId then
    let m := h.message tid l off bs hpos true phaseId relView
    (h.raw.writeBytes l off bs).map fun r => (h.publish r m isSc,m)
  else none

def recordSliceInit (l off n : Nat) (v : View) : ViewHeap :=
  {h with sliceInit := paint h.sliceInit l off (some v) n}

/-- Record the supplied slots. Callers replacing a pack with fewer slots
can erase the old field range before installing the new origins. -/
def recordFieldOrigins (ww : WordWidth) (l fieldOff : Nat) (pid : PackId) (slots : List (Nat × Nat × View)) :=
  {h with fieldOrigins := h.fieldOrigins.recordPackSlots ww l fieldOff pid slots}

def appendIo (tid : Nat) (val : UInt64) := {h with ioLog := h.ioLog ++ [(tid,val)]}
def appendMmio (tid : Nat) (e : MmioEvent) := {h with mmioLog := h.mmioLog ++ [(tid,e)]}

inductive MsgsOrdered : List MemMsg → Prop where
  | nil : MsgsOrdered []
  | cons {m : MemMsg} {ms} : MsgsOrdered ms →
      (∀ l i, m.covers l i = true → (historyView ms).get (l,i) < m.ts) → MsgsOrdered (m :: ms)

structure Consistent (ww : WordWidth) : Prop where
  geometry : h.raw.wellFormed ww = true
  ordered : MsgsOrdered h.msgs
  targets : ∀ m ∈ h.msgs, m.loc < h.raw.nextLoc ∧ ∃ b, h.raw.getBlock m.loc = some b ∧
    b.isStatic = false ∧ m.off + m.bytes.length ≤ b.size
  coherent : ∀ l b, h.raw.getBlock l = some b → b.isStatic = false → ∀ i, i < b.size →
    listGet b.bytes i = some (readMsgByte h.msgs l i (h.maxTs l i))

section
variable {ww : WordWidth} {h g : ViewHeap} {l off n i tid pid : Nat} {b : AllocBlock} {v : View}
  {bs : List UInt8} {pos : 0 < bs.length} {m : MemMsg} {sc : Bool}

theorem atIndex {α : Type} (xs : List α) (j : Nat) : listGet xs j = xs[j]? := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons _ _ ih => cases j with
    | zero => rfl
    | succ k => exact ih k

private theorem raw_cons {r : RawHeap} (get : r.getBlock l = some b) (live : b.alive = true)
    (bound : off+(n+1) ≤ b.size) (len : b.bytes.length = b.size) :
    r.readBytes l off (n+1) =
      match listGet b.bytes off >>= id with
      | none => none
      | some x => (r.readBytes l (off+1) n).map (x :: ·) := by
  unfold RawHeap.readBytes
  rw [get]
  dsimp only
  have bnd : off+1+n ≤ b.size := by rw [Nat.add_right_comm]; exact bound
  rw [ite_eq_left (And.intro live (And.intro bound len)), ite_eq_left ⟨live,bnd,len⟩]
  have lt : off < b.bytes.length := by rw [len]; exact Nat.le_trans (Nat.le_add_right (off+1) n) bnd
  rw [List.drop_eq_getElem_cons lt,List.take_succ_cons,atIndex,List.getElem?_eq_getElem lt]
  cases b.bytes[off] <;> rfl

private theorem atMax {ms : List MemMsg} {t : Nat} (caught : (historyView ms).get (l,i) ≤ t) :
    readMsgByte ms l i t = readMsgByte ms l i ((historyView ms).get (l,i)) := by
  induction ms generalizing t with
  | nil => rfl
  | cons a ms ih =>
    rw [readMsgByte,readMsgByte]
    by_cases c : a.covers l i = true
    · have le := historyView_get_ge_of_mem (List.Mem.head ms) c
      rw [ite_eq_left ⟨c,Nat.le_trans le caught⟩, ite_eq_left ⟨c,le⟩]
    rw [ite_eq_right (fun x => c x.1), ite_eq_right (fun x => c x.1)]
    have le := View.left (historyView ms) a.stamp (l,i)
    exact (ih (Nat.le_trans le caught)).trans (ih le).symm

theorem readBytesAtView_of_caughtUp (ok : h.Consistent ww)
    (caught : ∀ i, off ≤ i → i < off+n → h.maxTs l i ≤ v.get (l,i)) :
    h.readBytesAtView v l off n = h.raw.readBytes l off n := by
  induction n generalizing off with
  | zero =>
    unfold readBytesAtView RawHeap.readBytes
    cases h.raw.getBlock l with
    | none => rfl
    | some a => dsimp only; split <;> rfl
  | succ n ih =>
    cases get : h.raw.getBlock l with
    | none => unfold readBytesAtView RawHeap.readBytes; rw [get]
    | some a =>
      by_cases good : a.alive = true ∧ off+(n+1) ≤ a.size ∧ a.bytes.length = a.size
      · obtain ⟨live,bound,len⟩ := good
        have eq : off+1+n = off+(n+1) := Nat.add_right_comm _ _ _
        have lt : off < off+(n+1) := Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
        have hi := Nat.lt_of_lt_of_le lt bound
        have byte : h.readByteAtView v l off = (listGet a.bytes off >>= id) := by
          simp only [readByteAtView,get,ite_eq_left (And.intro live (And.intro hi len))]
          cases stat : a.isStatic with
          | true => rfl
          | false =>
            rw [ok.coherent l a get stat off hi]
            exact atMax (caught off (Nat.le_refl _) lt)
        have tail := ih (off := off+1) (fun j lo up =>
          caught j (Nat.le_trans (Nat.le_succ _) lo) (eq ▸ up))
        simp only [readBytesAtView,get,eq,ite_eq_left (And.intro live (And.intro bound len))] at tail
        rw [raw_cons get live bound len,← tail]
        simp only [readBytesAtView,get,ite_eq_left (And.intro live (And.intro bound len)),gather,byte]
      · simp only [readBytesAtView,RawHeap.readBytes,get,ite_eq_right good]

theorem readBytesAtView_maxView (ok : h.Consistent ww) (l off n) :
    h.readBytesAtView h.maxView l off n = h.raw.readBytes l off n :=
  readBytesAtView_of_caughtUp ok fun _ _ _ => Nat.le_refl _

theorem readBytesAtView_mono_of_caughtUp {w : View} (ok : h.Consistent ww)
    (caught : ∀ i, off ≤ i → i < off+n → h.maxTs l i ≤ v.get (l,i)) (le : v.le w) :
    h.readBytesAtView w l off n = h.readBytesAtView v l off n :=
  (readBytesAtView_of_caughtUp ok (fun j lo hi => Nat.le_trans (caught j lo hi) (le _))).trans
    (readBytesAtView_of_caughtUp ok caught).symm

/-! Local block laws for the frozen sequential interface. The one-step
equations below reduce definitionally on a cons, including for private M1
recursors. This keeps the proofs independent of generated declaration names. -/
private def block (xs : List AllocBlock) (k : Loc) := (RawHeap.mk xs 0 [] []).getBlock k
def valid (ww : WordWidth) (next : Loc) (xs : List AllocBlock) :=
  (RawHeap.mk xs next [] []).wellFormed ww = true

theorem block_cons (x xs k) :
    block (x :: xs) k = if x.loc = k then some x else block xs k := rfl

private def apart (x a : AllocBlock) :=
  a.loc != x.loc && (!a.alive || !x.alive ||
    a.baseAddr + a.size ≤ x.baseAddr || x.baseAddr + x.size ≤ a.baseAddr)

theorem all_iff {α : Type} {p : α → Bool} {xs : List α} :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · intro a y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact a.1
      · exact a.2 y mem
    · exact fun a => ⟨a x (.head _),fun y mem => a y (.tail _ mem)⟩

private theorem natEq {x y : Nat} : ((x == y) = true) = (x = y) := Nat.beq_eq

theorem valid_cons {x : AllocBlock} {xs next} : valid ww next (x :: xs) ↔
    x.loc < next ∧ x.bytes.length = x.size ∧
    (x.align > 0 && 0 < x.baseAddr && x.baseAddr % x.align == 0 &&
      x.baseAddr + x.size < ww.maxAddr) = true ∧
    (!x.isStatic || (x.alive && !x.isStack)) = true ∧
    (∀ a ∈ xs, apart x a = true) ∧ valid ww next xs := by
  change (decide (x.loc < next) && x.bytes.length == x.size && x.align > 0 &&
    0 < x.baseAddr && x.baseAddr % x.align == 0 && x.baseAddr + x.size < ww.maxAddr &&
    (!x.isStatic || (x.alive && !x.isStack)) && xs.all (apart x) &&
    (RawHeap.mk xs next [] []).wellFormed ww) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_iff,natEq,all_iff,and_assoc,valid]

theorem located {xs k a} (get : block xs k = some a) : a.loc = k ∧ a ∈ xs := by
  induction xs with
  | nil => cases get
  | cons x xs ih =>
    rw [block_cons] at get
    split at get
    · cases get; exact ⟨by assumption,.head _⟩
    · exact ⟨(ih get).1,.tail _ (ih get).2⟩

theorem valid_mem {xs next a} (wf : valid ww next xs) (mem : a ∈ xs) :
    a.loc < next ∧ a.bytes.length = a.size := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨lt,len,_,_,_,tail⟩ := valid_cons.mp wf
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨lt,len⟩
    · exact ih tail m

theorem valid_succ {xs next} (wf : valid ww next xs) : valid ww (next+1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lt,len,addr,st,sep,tail⟩ := valid_cons.mp wf
    exact valid_cons.mpr ⟨Nat.lt_succ_of_lt lt,len,addr,st,sep,ih tail⟩

structure Edit (r s : RawHeap) (k : Loc) (c : AllocBlock) : Prop where
  next : s.nextLoc = r.nextLoc
  atKey : s.getBlock k = some c
  other : ∀ j, j ≠ k → s.getBlock j = r.getBlock j
  wf : ∀ {w : WordWidth}, r.wellFormed w = true → s.wellFormed w = true
  members : ∀ x ∈ s.blocks, x = c ∨ x ∈ r.blocks

private theorem editBlocks (r : RawHeap) (k : Loc) (a c : AllocBlock)
    (replace : AllocBlock → List AllocBlock → List AllocBlock)
    (step : ∀ y x xs, replace y (x :: xs) = if x.loc = y.loc then y :: xs else x :: replace y xs)
    (get : r.getBlock k = some a)
    (shape : c.loc = a.loc ∧ c.baseAddr = a.baseAddr ∧ c.size = a.size ∧ c.align = a.align ∧
      (c.alive = true → a.alive = true))
    (ok : c.bytes.length = c.size) (dyn : c.isStatic = false) :
    Edit r {r with blocks := replace c r.blocks} k c := by
  obtain ⟨loc,addr,sz,al,live⟩ := shape
  have eq := (located get).1
  cases r with
  | mk xs next ss cs =>
    change block xs k = some a at get
    induction xs with
    | nil => cases get
    | cons x xs ih =>
      rw [block_cons] at get
      simp only [step,loc,eq]
      split at get
      · rename_i e; cases get
        rw [ite_eq_left e]
        refine ⟨rfl,?_,?_,?_,?_⟩
        · exact (block_cons _ _ _).trans (ite_eq_left (loc.trans eq))
        · intro j ne
          change block (c :: xs) j = block (_ :: xs) j
          simp only [block_cons,loc,eq,ite_eq_right (Ne.symm ne)]
        · intro w wf
          obtain ⟨lt,_,geom,_,sep,tail⟩ := valid_cons.mp wf
          apply valid_cons.mpr
          refine ⟨loc.symm ▸ lt,ok,by rw [al,addr,sz]; exact geom,by rw [dyn]; rfl,?_,tail⟩
          intro z mem
          have hz := sep z mem
          unfold apart at *
          rw [loc,addr,sz]
          cases hc : c.alive
          · simp only [Bool.and_eq_true] at hz
            simp only [Bool.and_eq_true,hz.1,Bool.not_false,Bool.or_true,Bool.true_or,and_self]
          · rw [live hc] at hz; exact hz
        · intro z mem
          rcases List.mem_cons.mp mem with e' | t
          · exact .inl e'
          · exact .inr (.tail _ t)
      · rename_i ne; rw [ite_eq_right ne]
        have prev := ih get
        refine ⟨rfl,(block_cons _ _ _).trans ((ite_eq_right ne).trans prev.atKey),?_,?_,?_⟩
        · intro j diff
          change block (x :: _) j = block (x :: xs) j
          rw [block_cons,block_cons]; split
          · rfl
          · exact prev.other j diff
        · intro w wf
          obtain ⟨lt,len,geom,sx,sep,tail⟩ := valid_cons.mp wf
          apply valid_cons.mpr
          refine ⟨lt,len,geom,sx,?_,prev.wf tail⟩
          intro z mem
          rcases prev.members z mem with e | t
          · subst z
            have hz := sep a (located get).2
            unfold apart at *
            rw [loc,addr,sz]
            cases hc : c.alive
            · simp only [Bool.and_eq_true] at hz
              simp only [Bool.and_eq_true,hz.1,Bool.not_false,Bool.true_or,and_self]
            · rw [live hc] at hz; exact hz
          · exact sep z t
        · intro z mem
          rcases List.mem_cons.mp mem with rfl | t
          · exact .inr (.head _)
          · exact (prev.members z t).imp_right (List.Mem.tail _)

private theorem bound {α β : Type} {x : Option α} {f : α → Option β} {y}
    (e : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases e
  | some a => exact ⟨a,rfl,e⟩

private def StaticOnly (r : RawHeap) := ∀ b ∈ r.blocks, b.isStatic = true

theorem reserveStatic (run : RawHeap → Nat → List StaticDecl → Option RawHeap)
    (base : ∀ r k, run r k [] = some r)
    (step : ∀ r k (d : StaticDecl) ds,
      let addr := ((k + (d.align - 1)) / d.align) * d.align
      let b : AllocBlock := ⟨r.nextLoc,addr,d.bytes.length,d.align,d.bytes.map some,true,false,true⟩
      run r k (d::ds) = do
        guard (d.align > 0 && (r.staticLocs.lookup d.id).isNone)
        guard (0 < addr && addr + d.bytes.length < ww.maxAddr)
        run {r with blocks := b::r.blocks, nextLoc := r.nextLoc+1,
                    staticLocs := (d.id,r.nextLoc)::r.staticLocs} (addr+d.bytes.length) ds)
    {r k ds s} (e : run r k ds = some s) (st : StaticOnly r) : StaticOnly s := by
  induction ds generalizing r k with
  | nil => rw [base] at e; cases e; exact st
  | cons d ds ih =>
    rw [step] at e
    obtain ⟨_,_,e'⟩ := bound e
    obtain ⟨_,_,e''⟩ := bound e'
    apply ih e''
    intro x mem
    rcases List.mem_cons.mp mem with rfl | m
    · rfl
    · exact st x m

theorem installStatic (run : RawHeap → List StaticDecl → Option RawHeap)
    (replace : AllocBlock → List AllocBlock → List AllocBlock)
    (reloc : RawHeap → List UInt8 → List Nat → List StaticReloc → Option (List UInt8))
    (base : ∀ r, run r [] = some r)
    (step : ∀ r (d : StaticDecl) ds, run r (d::ds) = do
      let l ← r.staticLocs.lookup d.id
      let a ← r.getBlock l
      let bytes ← reloc r d.bytes [] d.relocs
      run {r with blocks := replace {a with bytes := bytes.map some} r.blocks} ds)
    (empty : ∀ a, replace a [] = [])
    (cons : ∀ a x xs, replace a (x::xs) = if x.loc = a.loc then a::xs else x::replace a xs)
    {r ds s} (e : run r ds = some s) (st : StaticOnly r) : StaticOnly s := by
  induction ds generalizing r with
  | nil => rw [base] at e; cases e; exact st
  | cons d ds ih =>
    rw [step] at e
    obtain ⟨l,_,e'⟩ := bound e
    obtain ⟨a,get,e''⟩ := bound e'
    obtain ⟨bytes,_,rest⟩ := bound e''
    apply ih rest
    have sa := st a (located get).2
    let c := {a with bytes := bytes.map some}
    suffices ∀ xs : List AllocBlock, (∀ x ∈ xs, x.isStatic = true) →
        ∀ x ∈ replace c xs, x.isStatic = true from this _ st
    intro xs
    induction xs with
    | nil => rw [empty]; exact fun _ _ h => nomatch h
    | cons x xs ih =>
      intro all y mem
      have tail := fun z hz => all z (.tail x hz)
      rw [cons] at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | m
        · exact sa
        · exact tail _ m
      · rcases List.mem_cons.mp mem with rfl | m
        · exact all _ (.head _)
        · exact ih tail _ m

variable {p : Prog} {code : List (FuncId × PhysAddr)} {start : PhysAddr}

theorem projectRawHeap_initStatic (e : initStatic p code start = some h) :
    RawHeap.initStaticHeap p code start = some h.projectRawHeap := by
  unfold initStatic at e
  cases hx : RawHeap.initStaticHeap p code start <;> rw [hx] at e <;> cases e
  rfl

theorem initStatic_consistent (e : initStatic p code start = some h) : h.Consistent p.wordWidth := by
  unfold initStatic at e
  cases hx : RawHeap.initStaticHeap p code start with
  | none => rw [hx] at e; cases e
  | some r =>
    rw [hx] at e; cases e
    refine ⟨(StateWf.initStatics hx).heap.geometry,.nil,(fun _ m => nomatch m),?_⟩
    intro k a get dyn
    have st : StaticOnly r := by
      unfold RawHeap.initStaticHeap at hx
      split at hx
      · contradiction
      · rename_i s run
        split at hx
        · cases hx
          obtain ⟨t,res,ins⟩ := bound run
          have initial := reserveStatic (ww := p.wordWidth) _ (by intros; rfl) (by intros; rfl) res
            (fun _ m => nomatch m)
          exact installStatic _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl)
            (by intros; rfl) ins initial
        · contradiction
    exact Bool.noConfusion (dyn.symm.trans (st a (located get).2))

theorem mapped {α β : Type} {x : Option α} {f : α → β} {y}
    (e : x.map f = some y) : ∃ a, x = some a ∧ f a = y := by
  cases x with
  | none => cases e
  | some a => exact ⟨a,rfl,Option.some.inj e⟩

private theorem read_frame {k j n : Nat} (v : View)
    (guardEq : ∀ a, h.raw.getBlock k = some a →
      ∃ c, g.raw.getBlock k = some c ∧ c.alive = a.alive ∧ c.size = a.size ∧
        c.bytes.length = a.bytes.length)
    (absent : h.raw.getBlock k = none → g.raw.getBlock k = none)
    (byte : ∀ i, j ≤ i → i < j+n → g.readByteAtView v k i = h.readByteAtView v k i) :
    g.readBytesAtView v k j n = h.readBytesAtView v k j n := by
  have eq : g.gather v k j n = h.gather v k j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      have tail := ih (j := j+1) (fun i lo hi => byte i (Nat.le_trans (Nat.le_succ _) lo)
        (by rw [Nat.add_right_comm] at hi; exact hi))
      rw [gather,gather,byte j (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)),tail]
  unfold readBytesAtView
  cases get : h.raw.getBlock k with
  | none => rw [absent get]
  | some a =>
    obtain ⟨c,hc,alive,size,len⟩ := guardEq a get
    simp only [hc,alive,size,len,eq]

private theorem read_same {k} (v : View) (j n) (get : g.raw.getBlock k = h.raw.getBlock k)
    (hist : g.msgs = h.msgs) : g.readBytesAtView v k j n = h.readBytesAtView v k j n :=
  read_frame v (fun a ha => ⟨a,get.trans ha,rfl,rfl,rfl⟩) (fun e => get.trans e)
    (fun _ _ _ => by unfold readByteAtView; rw [get,hist])

variable {addr size align : Nat} {stack : Bool}

theorem projectRawHeap_allocBlock (e : h.allocBlock ww addr size align stack = some (l,g)) :
    h.projectRawHeap.allocBlock ww addr size align stack = some (l,g.projectRawHeap) := by
  obtain ⟨⟨_,_⟩,ha,eq⟩ := mapped e
  cases eq; exact ha

theorem allocBlock_fresh (e : h.allocBlock ww addr size align stack = some (l,g)) :
    h.raw.getBlock l = none ∧ l = h.raw.nextLoc ∧ g.raw.nextLoc = l+1 ∧
    g.raw.getBlock l = some ⟨l,addr,size,align,List.replicate size none,false,stack,true⟩ :=
  RawHeap.alloc_fresh (projectRawHeap_allocBlock e)

theorem alloc_other {r s : RawHeap} {k} (ha : r.allocBlock ww addr size align stack = some (l,s))
    (ne : k ≠ l) : s.getBlock k = r.getBlock k := by
  unfold RawHeap.allocBlock at ha
  split at ha
  · cases ha; exact (block_cons _ _ _).trans (ite_eq_right (Ne.symm ne))
  · contradiction

theorem allocBlock_preserves_readBytesAtView (e : h.allocBlock ww addr size align stack = some (l,g))
    {k} (ne : k ≠ l) (v j n) : g.readBytesAtView v k j n = h.readBytesAtView v k j n := by
  obtain ⟨⟨_,_⟩,ha,eq⟩ := mapped e
  cases eq; exact read_same v j n (alloc_other ha ne) rfl

theorem allocBlock_consistent (ok : h.Consistent ww) (e : h.allocBlock ww addr size align stack = some (l,g)) :
    g.Consistent ww := by
  obtain ⟨⟨k,s⟩,ha,eq⟩ := mapped e
  cases eq
  obtain ⟨_,rfl,next,get⟩ := RawHeap.alloc_fresh ha
  refine ⟨?_,ok.ordered,?_,?_⟩
  · unfold RawHeap.allocBlock at ha
    split at ha
    · rename_i good; cases ha
      obtain ⟨_,pos,al,div,hi,vac⟩ := good
      apply valid_cons.mpr
      refine ⟨Nat.lt_succ_self _,list_replicate_length _ _,?_,rfl,?_,valid_succ ok.geometry⟩
      · simp only [Bool.and_eq_true,decide_eq_true_iff,natEq]
        exact ⟨⟨⟨al,pos⟩,div⟩,hi⟩
      · intro a mem
        have va : (!a.alive || addr + size ≤ a.baseAddr || a.baseAddr + a.size ≤ addr) = true :=
          all_iff.mp vac a mem
        have ne : (a.loc != h.raw.nextLoc) = true := by
          unfold bne
          cases en : a.loc == h.raw.nextLoc with
          | false => rfl
          | true => exact False.elim (Nat.ne_of_lt (valid_mem ok.geometry mem).1 (Nat.beq_eq.mp en))
        simp only [apart,Bool.and_eq_true,Bool.or_eq_true,Bool.not_true] at va ⊢
        exact ⟨ne,
          va.elim (fun d => d.elim (fun dead => .inl (.inl (.inl dead))) Or.inr)
            (fun before => .inl (.inr before))⟩
    · contradiction
  · intro a mem
    obtain ⟨lt,b,hb,rest⟩ := ok.targets a mem
    exact ⟨next.symm ▸ Nat.lt_succ_of_lt lt,b,RawHeap.alloc_preserves ha hb,rest⟩
  · intro j a hj dyn i hi
    by_cases same : j = h.raw.nextLoc
    · subst j
      change s.getBlock _ = some a at hj
      rw [get] at hj; cases hj
      rw [atIndex,List.getElem?_replicate,ite_eq_left hi]
      change some none = some (readMsgByte h.msgs _ _ _)
      suffices ∀ ms : List MemMsg, (∀ x ∈ ms, x.loc < h.raw.nextLoc) →
          ∀ t, readMsgByte ms h.raw.nextLoc i t = none from
        congrArg some (this h.msgs (fun x mem => (ok.targets x mem).1) _).symm
      intro ms
      induction ms with
      | nil => intros; rfl
      | cons x ms ih =>
        intro all t
        rw [readMsgByte,ite_eq_right (fun c =>
          Nat.ne_of_lt (all x (.head _)) (MemMsg.covers_iff.mp c.1).1)]
        exact ih (fun y mem => all y (.tail _ mem)) t
    · exact ok.coherent j a ((alloc_other ha same).symm.trans hj) dyn i hi

theorem projectRawHeap_freeBlock (e : h.freeBlock l = some g) :
    h.projectRawHeap.freeBlock l = some g.projectRawHeap := by
  obtain ⟨_,hf,rfl⟩ := mapped e
  exact hf

theorem free_edit {r s : RawHeap} (wf : r.wellFormed ww = true) (hf : r.freeBlock l = some s) :
    ∃ a, r.getBlock l = some a ∧ Edit r s l {a with alive := false} := by
  unfold RawHeap.freeBlock at hf
  split at hf
  · rename_i a ha
    split at hf
    · rename_i good; cases hf
      exact ⟨a,ha,editBlocks r l a _ _ (by intros; rfl) ha
        ⟨rfl,rfl,rfl,rfl,fun _ => good.1⟩ (valid_mem wf (located ha).2).2 good.2⟩
    · contradiction
  · contradiction

theorem freeBlock_preserves_other_readBytesAtView (ok : h.Consistent ww) (e : h.freeBlock l = some g)
    {k} (ne : k ≠ l) (v j n) : g.readBytesAtView v k j n = h.readBytesAtView v k j n := by
  obtain ⟨s,hf,rfl⟩ := mapped e
  obtain ⟨_,_,ed⟩ := free_edit ok.geometry hf
  exact read_same v j n (ed.other k ne) rfl

theorem freeBlock_consistent (ok : h.Consistent ww) (e : h.freeBlock l = some g) : g.Consistent ww := by
  obtain ⟨s,hf,rfl⟩ := mapped e
  obtain ⟨a,ha,ed⟩ := free_edit ok.geometry hf
  refine ⟨ed.wf ok.geometry,ok.ordered,?_,?_⟩
  · intro x mem
    obtain ⟨lt,c,hc,rest⟩ := ok.targets x mem
    refine ⟨ed.next.symm ▸ lt,?_⟩
    by_cases eq : x.loc = l
    · rw [eq,ha] at hc; cases hc
      exact ⟨{a with alive := false},by rw [eq]; exact ed.atKey,rest⟩
    · exact ⟨c,(ed.other _ eq).trans hc,rest⟩
  · intro j c hc
    change s.getBlock j = some c at hc
    by_cases eq : j = l
    · subst j; rw [ed.atKey] at hc; cases hc; exact ok.coherent l a ha
    · exact ok.coherent j c ((ed.other _ eq).symm.trans hc)

/-! A successful write fixes each covered byte and frames every other byte.
Promotion satisfies the same relation by reading the existing bytes. -/
structure Written (r s : RawHeap) (l off : Nat) (bs : List UInt8) (old new : AllocBlock) : Prop where
  get : r.getBlock l = some old
  edit : Edit r s l new
  oldDyn : old.isStatic = false
  dyn : new.isStatic = false
  sizeEq : new.size = old.size
  alive : new.alive = old.alive
  len : new.bytes.length = old.bytes.length
  fits : off + bs.length ≤ new.size
  inside : ∀ i, off ≤ i → i < off + bs.length → listGet new.bytes i = some (listGet bs (i-off))
  outside : ∀ i, ¬(off ≤ i ∧ i < off + bs.length) → listGet new.bytes i = listGet old.bytes i

theorem written {r s : RawHeap} (hw : r.writeBytes l off bs = some s) :
    ∃ a c, Written r s l off bs a c := by
  unfold RawHeap.writeBytes at hw
  split at hw
  · contradiction
  · rename_i a ha
    split at hw
    · rename_i good; cases hw
      obtain ⟨_,dyn,fit,len⟩ := good
      let cells := a.bytes.take off ++ (bs.map some ++ a.bytes.drop (off+bs.length))
      have pre := List.length_take_of_le (l := a.bytes)
        (Nat.le_trans (Nat.le_add_right off bs.length) (len.symm ▸ fit))
      have count : cells.length = a.size := by
        unfold cells
        rw [List.length_append,List.length_append,pre,List.length_map,List.length_drop,len,
          ← Nat.add_assoc,Nat.add_sub_of_le fit]
      refine ⟨a,{a with bytes := cells},ha,editBlocks r l a _ _ (by intros; rfl) ha
        ⟨rfl,rfl,rfl,rfl,id⟩ count dyn,dyn,dyn,rfl,rfl,count.trans len.symm,fit,?_,?_⟩
      · intro j lo hi
        have lt := Nat.sub_lt_left_of_lt_add lo hi
        change listGet cells j = _
        unfold cells
        rw [atIndex,List.getElem?_append_right (pre.symm ▸ lo),pre,
          List.getElem?_append_left (by rw [List.length_map]; exact lt),List.getElem?_map,
          atIndex,List.getElem?_eq_getElem lt]
        rfl
      · intro j out
        change listGet cells j = _
        unfold cells
        rw [atIndex,atIndex]
        by_cases lo : off ≤ j
        · have hi := Nat.le_of_not_lt (fun lt => out ⟨lo,lt⟩)
          rw [List.getElem?_append_right (pre.symm ▸ lo),pre,List.getElem?_append_right
            (by rw [List.length_map]; exact Nat.le_sub_of_add_le' hi),List.length_map,
            List.getElem?_drop,Nat.sub_sub,Nat.add_sub_of_le hi]
        · rw [List.getElem?_append_left (by rw [pre]; exact Nat.lt_of_not_ge lo),
            List.getElem?_take_of_lt (Nat.lt_of_not_ge lo)]
    · contradiction

theorem raw_at {r : RawHeap} (get : r.getBlock l = some b)
    (read : r.readBytes l off bs.length = some bs) (lo : off ≤ i) (hi : i < off+bs.length) :
    listGet b.bytes i = some (listGet bs (i-off)) := by
  induction bs generalizing off with
  | nil => exact False.elim (Nat.not_lt_of_le lo hi)
  | cons x xs ih =>
    have good : b.alive = true ∧ off+(xs.length+1) ≤ b.size ∧ b.bytes.length = b.size := by
      unfold RawHeap.readBytes at read
      rw [get] at read; dsimp only at read
      split at read
      · assumption
      · contradiction
    rw [List.length_cons,raw_cons get good.1 good.2.1 good.2.2] at read
    have lt : off < b.bytes.length := by
      rw [good.2.2]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)) good.2.1
    have atOff := (atIndex b.bytes off).trans (List.getElem?_eq_getElem lt)
    rw [atOff] at read
    cases val : b.bytes[off] with
    | none => rw [val] at read; cases read
    | some y =>
      rw [val] at read
      change (r.readBytes l (off+1) xs.length).map (y :: ·) = some (x::xs) at read
      obtain ⟨_,tail,eq⟩ := mapped read
      cases eq
      by_cases same : i = off
      · subst i; rw [Nat.sub_self,atOff,val]; rfl
      have step : off+1 ≤ i := Nat.lt_of_le_of_ne lo (Ne.symm same)
      have e : i-off = i-(off+1)+1 := by
        rw [← Nat.sub_sub,Nat.sub_add_cancel (Nat.le_sub_of_add_le' step)]
      rw [e]; exact ih tail step (by rw [Nat.add_right_comm]; exact hi)

theorem range_bound (v : View) (l : Loc) (lo : off ≤ i) (hi : i < off+n) :
    v.get (l,i) ≤ v.maxRange l off n := by
  induction n generalizing off with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ n ih =>
    rw [View.maxRange]
    by_cases eq : off = i
    · subst i; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (off := off+1) (Nat.lt_of_le_of_ne lo eq)
      (by rw [Nat.add_right_comm]; exact hi)) (Nat.le_max_right _ _)

private theorem publish_consistent {s : RawHeap} {a c : AllocBlock} (ok : h.Consistent ww)
    (w : Written h.raw s m.loc m.off m.bytes a c)
    (ts : m.ts = h.maxTsRange m.loc m.off m.bytes.length + 1) (sc : Bool) :
    (h.publish s m sc).Consistent ww := by
  have fresh : ∀ l i, m.covers l i = true → (historyView h.msgs).get (l,i) < m.ts := by
    intro k j cov
    obtain ⟨rfl,lo,hi⟩ := MemMsg.covers_iff.mp cov
    rw [ts]; exact Nat.lt_succ_of_le (range_bound _ _ lo hi)
  have old := valid_mem ok.geometry (located w.get).2
  refine ⟨w.edit.wf ok.geometry,.cons ok.ordered fresh,?_,?_⟩
  · intro x mem
    change x.loc < s.nextLoc ∧ _
    rw [w.edit.next]
    rcases List.mem_cons.mp mem with eq | past
    · subst x
      exact ⟨(located w.get).1 ▸ old.1,c,w.edit.atKey,w.dyn,w.fits⟩
    obtain ⟨lt,d,get,dyn,fit⟩ := ok.targets x past
    refine ⟨lt,?_⟩
    by_cases eq : x.loc = m.loc
    · rw [eq,w.get] at get; cases get
      exact ⟨c,by rw [eq]; exact w.edit.atKey,w.dyn,w.sizeEq.symm ▸ fit⟩
    · exact ⟨d,(w.edit.other _ eq).trans get,dyn,fit⟩
  · intro k d get dyn j hi
    change s.getBlock k = some d at get
    change _ = some (readMsgByte (m::h.msgs) k j ((historyView (m::h.msgs)).get (k,j)))
    rw [readMsgByte]
    by_cases cov : m.covers k j = true
    · rw [ite_eq_left ⟨cov,historyView_get_ge_of_mem (.head _) cov⟩,MemMsg.byteAt,ite_eq_left cov]
      obtain ⟨rfl,lo,up⟩ := MemMsg.covers_iff.mp cov
      rw [w.edit.atKey] at get; cases get
      exact w.inside j lo up
    rw [ite_eq_right (fun p => cov p.1),historyView_cons,atMax (View.left (historyView h.msgs) m.stamp (k,j))]
    by_cases eq : k = m.loc
    · subst k; rw [w.edit.atKey] at get; cases get
      rw [w.outside j (fun p => cov (MemMsg.covers_iff.mpr ⟨rfl,p⟩))]
      exact ok.coherent _ _ w.get w.oldDyn j (w.sizeEq ▸ hi)
    · exact ok.coherent _ _ ((w.edit.other _ eq).symm.trans get) dyn j hi

theorem projectRawHeap_writeOrdinary (e : h.writeOrdinary tid l off bs pos = some (g,m)) :
    h.projectRawHeap.writeBytes l off bs = some g.projectRawHeap := by
  obtain ⟨_,hw,eq⟩ := mapped e; cases eq; exact hw

theorem writeOrdinary_consistent (ok : h.Consistent ww)
    (e : h.writeOrdinary tid l off bs pos = some (g,m)) : g.Consistent ww := by
  obtain ⟨r,hw,eq⟩ := mapped e; cases eq
  obtain ⟨_,_,w⟩ := written hw
  exact publish_consistent (m := h.message tid l off bs pos false 0 .empty) ok w rfl false

theorem writeOrdinary_maxView_le (e : h.writeOrdinary tid l off bs pos = some (g,m)) :
    h.maxView.le g.maxView := by
  obtain ⟨_,_,eq⟩ := mapped e; cases eq; exact View.left _ _

theorem writeOrdinary_readBack (ok : h.Consistent ww)
    (e : h.writeOrdinary tid l off bs pos = some (g,m)) :
    g.readBytesAtView m.stamp l off bs.length = some bs := by
  have good := writeOrdinary_consistent ok e
  have raw := RawHeap.readBytes_writeBytes (projectRawHeap_writeOrdinary e)
  apply Eq.trans _ raw
  apply readBytesAtView_of_caughtUp good
  obtain ⟨_,_,eq⟩ := mapped e; cases eq
  intro j lo hi
  let a := h.message tid l off bs pos false 0 .empty
  change (h.maxView.join a.stamp).get (l,j) ≤ a.stamp.get (l,j)
  rw [View.get_join]
  apply Nat.max_le.mpr
  refine ⟨?_,Nat.le_refl _⟩
  change _ ≤ (View.range l off bs.length a.ts).get (l,j)
  rw [View.get_range_in lo hi]
  exact Nat.le_succ_of_le (range_bound _ _ lo hi)

theorem writeOrdinary_frame_disjoint (e : h.writeOrdinary tid l off bs pos = some (g,m))
    (v : View) {k j n} (disj : k ≠ l ∨ j+n ≤ off ∨ off+bs.length ≤ j) :
    g.readBytesAtView v k j n = h.readBytesAtView v k j n := by
  obtain ⟨r,hw,eq⟩ := mapped e; cases eq
  obtain ⟨a,c,w⟩ := written hw
  let x := h.message tid l off bs pos false 0 .empty
  have miss : ∀ i, j ≤ i → i < j+n → x.covers k i ≠ true := by
    intro i lo hi cov
    obtain ⟨same,left,right⟩ := MemMsg.covers_iff.mp cov
    rcases disj with ne | pre | post
    · exact ne same.symm
    · exact Nat.not_lt_of_le left (Nat.lt_of_lt_of_le hi pre)
    · exact Nat.not_lt_of_le (Nat.le_trans post lo) right
  apply read_frame
  · intro d get
    by_cases same : k = l
    · subst k; rw [w.get] at get; cases get
      exact ⟨c,w.edit.atKey,w.alive,w.sizeEq,w.len⟩
    · exact ⟨d,(w.edit.other _ same).trans get,rfl,rfl,rfl⟩
  · intro absent
    have ne : k ≠ l := fun e => by subst k; rw [w.get] at absent; contradiction
    exact (w.edit.other k ne).trans absent
  · intro i lo hi
    have no := miss i lo hi
    have skip : readMsgByte (x::h.msgs) k i (v.get (k,i)) = readMsgByte h.msgs k i (v.get (k,i)) :=
      by rw [readMsgByte,ite_eq_right (fun p => no p.1)]
    change (h.publish r x false).readByteAtView v k i = _
    by_cases same : k = l
    · subst k
      simp only [readByteAtView,publish,w.get,w.edit.atKey,w.alive,w.sizeEq,w.len,w.dyn,
        w.oldDyn,skip,Bool.false_eq_true,↓reduceIte]
    · unfold readByteAtView
      dsimp only [publish]
      rw [w.edit.other k same,skip]

private theorem covers_start (obj : m.matchesObject l off n pid = true) :
    m.covers l off = true := by
  obtain ⟨hl,ho,_,_⟩ := of_decide_eq_true ((Bool.and_eq_true _ _).mp obj).2
  subst off
  exact MemMsg.covers_iff.mpr ⟨hl,Nat.le_refl _,Nat.lt_add_of_pos_right m.nonempty⟩

/-- An older version remains addressable. A matching head at the same
timestamp would contradict strict order at the first byte of the object. -/
theorem findAtomicMsg_of_mem (ok : h.Consistent ww) (mem : m ∈ h.msgs)
    (obj : m.matchesObject l off n pid = true) :
    h.findAtomicMsg l off n pid m.ts = some m := by
  unfold findAtomicMsg
  have ord := ok.ordered
  generalize h.msgs = ms at mem ord ⊢
  induction ord with
  | nil => cases mem
  | @cons a ms _ newer ih =>
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with eq | past
    · subst a
      rw [obj,decide_eq_true (Eq.refl m.ts)]; rfl
    · cases pick : a.matchesObject l off n pid && decide (a.ts = m.ts) with
      | false => exact ih past
      | true =>
        obtain ⟨matchA,same⟩ := (Bool.and_eq_true _ _).mp pick
        have lt := Nat.lt_of_le_of_lt (historyView_get_ge_of_mem past (covers_start obj))
          (newer _ _ (covers_start matchA))
        exact False.elim (Nat.ne_of_lt lt (of_decide_eq_true same).symm)

theorem findAtomicMsg_unique {a : MemMsg} (ok : h.Consistent ww) (mem : m ∈ h.msgs)
    (obj : m.matchesObject l off n pid = true) (other : a ∈ h.msgs)
    (same : a.matchesObject l off n pid = true) (ts : m.ts = a.ts) : m = a := by
  have found := findAtomicMsg_of_mem ok mem obj
  rw [ts,findAtomicMsg_of_mem ok other same] at found
  exact (Option.some.inj found).symm

private theorem find_head (ms : List MemMsg) (atomic : m.isAtomic = true) :
    (m::ms).find? (fun x => x.matchesObject m.loc m.off m.bytes.length m.phaseId &&
      decide (x.ts = m.ts)) = some m := by
  rw [List.find?_cons]
  simp only [MemMsg.matchesObject,atomic,true_and,decide_true,Bool.and_self]

theorem promoteAtomic_consistent {hp : 0 < n} (ok : h.Consistent ww)
    (e : h.promoteAtomic tid l off n v hp = some (g,m,pid)) : g.Consistent ww := by
  unfold promoteAtomic at e
  split at e
  · rename_i xs a _ get
    split at e
    · rename_i len
      split at e
      · rename_i good; cases e
        obtain ⟨_,dyn,read,_⟩ := good
        rw [← len] at read
        have fit : off+xs.length ≤ a.size := by
          unfold RawHeap.readBytes at read
          rw [get] at read; dsimp only at read
          split at read
          · rename_i ok'; exact ok'.2.1
          · contradiction
        have w : Written h.raw h.raw l off xs a a :=
          ⟨get,⟨rfl,get,fun _ _ => rfl,id,fun _ mem => .inr mem⟩,dyn,dyn,rfl,rfl,rfl,fit,
           fun _ lo hi => raw_at get read lo hi,fun _ _ => rfl⟩
        have result := publish_consistent
          (m := h.message tid l off xs (len.symm ▸ hp) true (h.phases.generation+1) v) ok w rfl false
        exact ⟨result.geometry,result.ordered,result.targets,result.coherent⟩
      · contradiction
    · contradiction
  · contradiction

theorem promoteAtomic_findMsg {hp : 0 < n}
    (e : h.promoteAtomic tid l off n v hp = some (g,m,pid)) :
    g.findAtomicMsg l off n pid m.ts = some m := by
  unfold promoteAtomic at e
  split at e
  · split at e
    · rename_i len
      split at e
      · cases e
        unfold findAtomicMsg
        subst n
        exact find_head _ rfl
      · contradiction
    · contradiction
  · contradiction

theorem promoteAtomic_preserves_raw {hp : 0 < n}
    (e : h.promoteAtomic tid l off n v hp = some (g,m,pid)) : g.raw = h.raw := by
  unfold promoteAtomic at e
  split at e
  · split at e
    · split at e <;> cases e; rfl
    · contradiction
  · contradiction

theorem promoteAtomic_preserves_raw_of_caughtUp {hp : 0 < n}
    (e : h.promoteAtomic tid l off n v hp = some (g,m,pid))
    (_caught : ∀ i, off ≤ i → i < off+n → h.maxTs l i ≤ v.get (l,i)) : g.raw = h.raw :=
  promoteAtomic_preserves_raw e

theorem demoteAtomic_consistent (ok : h.Consistent ww) (e : h.demoteAtomic l off n = some g) :
    g.Consistent ww := by
  obtain ⟨_,_,rfl⟩ := mapped e
  exact ⟨ok.geometry,ok.ordered,ok.targets,ok.coherent⟩

theorem projectRawHeap_writeAtomic (e : h.writeAtomic tid l off bs pos pid v sc = some (g,m)) :
    h.projectRawHeap.writeBytes l off bs = some g.projectRawHeap := by
  unfold writeAtomic at e
  split at e
  · obtain ⟨_,hw,eq⟩ := mapped e; cases eq; exact hw
  · contradiction

theorem writeAtomic_consistent (ok : h.Consistent ww)
    (e : h.writeAtomic tid l off bs pos pid v sc = some (g,m)) : g.Consistent ww := by
  unfold writeAtomic at e
  split at e
  · obtain ⟨_,hw,eq⟩ := mapped e; cases eq
    obtain ⟨_,_,w⟩ := written hw
    exact publish_consistent (m := h.message tid l off bs pos true pid v) ok w rfl sc
  · contradiction

theorem writeAtomic_maxView_le (e : h.writeAtomic tid l off bs pos pid v sc = some (g,m)) :
    h.maxView.le g.maxView := by
  unfold writeAtomic at e
  split at e
  · obtain ⟨_,_,eq⟩ := mapped e; cases eq; exact View.left _ _
  · contradiction

theorem writeAtomic_findMsg (e : h.writeAtomic tid l off bs pos pid v sc = some (g,m)) :
    g.findAtomicMsg l off bs.length pid m.ts = some m := by
  unfold writeAtomic at e
  split at e
  · obtain ⟨_,_,eq⟩ := mapped e; cases eq; exact find_head _ rfl
  · contradiction

/-- All auxiliary metadata is framed by byte reads and the structural invariant. -/
theorem Consistent.frame (ok : h.Consistent ww) (r : g.raw = h.raw) (hist : g.msgs = h.msgs) :
    g.Consistent ww := by
  constructor
  · rw [r]; exact ok.geometry
  · rw [hist]; exact ok.ordered
  · rw [hist,r]; exact ok.targets
  · unfold maxTs maxView; rw [hist,r]; exact ok.coherent

theorem readBytesAtView_recordSliceInit (l off n v w k j width) :
    (h.recordSliceInit l off n v).readBytesAtView w k j width = h.readBytesAtView w k j width :=
  read_same w j width rfl rfl

theorem readBytesAtView_recordFieldOrigins (ww : WordWidth) (l off pid slots w k j width) :
    (h.recordFieldOrigins ww l off pid slots).readBytesAtView w k j width =
      h.readBytesAtView w k j width := read_same w j width rfl rfl

theorem readBytesAtView_appendIo (tid val w k j width) :
    (h.appendIo tid val).readBytesAtView w k j width = h.readBytesAtView w k j width :=
  read_same w j width rfl rfl

theorem readBytesAtView_appendMmio (tid event w k j width) :
    (h.appendMmio tid event).readBytesAtView w k j width = h.readBytesAtView w k j width :=
  read_same w j width rfl rfl

end
end ViewHeap
end LambekSpec
