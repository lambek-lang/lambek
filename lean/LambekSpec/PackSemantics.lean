import LambekSpec.Base
import LambekSpec.PCM
import LambekSpec.SimdArith
import LambekSpec.ConcView
import LambekSpec.RegDep
import LambekSpec.Index
import LambekSpec.Syntax

/-! Sequential byte heap and relational interpretation of existential packages. -/
namespace LambekSpec

inductive RawVal where
  | word (v : UInt64)
  | vec (sh : SimdShape) (lanes : List UInt64)
  | ptr (loc : Loc) (off : Nat)
  | zeroSlot
deriving DecidableEq, Repr

structure AllocBlock where
  loc : Loc
  baseAddr : PhysAddr
  size : Nat
  align : Nat
  bytes : List (Option UInt8)
  isStatic : Bool
  isStack : Bool
  alive : Bool
deriving DecidableEq, Repr

abbrev StaticMap := List (Nat × Loc)
abbrev RegEnv := SortedMap VReg RawVal

structure RawHeap where
  blocks : List AllocBlock := []
  nextLoc : Loc := 0
  staticLocs : StaticMap := []
  codeAddrs : List (FuncId × PhysAddr) := []
deriving DecidableEq, Repr

def evalSelect (w : IntWidth) (c a b : UInt64) : UInt64 :=
  w.trunc64 (if c.toNat = 0 then b else a)

namespace RawHeap

def findBlock (l : Loc) : List AllocBlock → Option AllocBlock
  | [] => none
  | b :: bs => if b.loc = l then some b else findBlock l bs

def getBlock (h : RawHeap) (l : Loc) := findBlock l h.blocks

def replace (b : AllocBlock) : List AllocBlock → List AllocBlock
  | [] => []
  | a :: as => if a.loc = b.loc then b :: as else a :: replace b as

theorem find_replace {l : Loc} {bs : List AllocBlock} {a : AllocBlock}
    (ha : findBlock l bs = some a) (b : AllocBlock) (hb : b.loc = l) :
    findBlock l (replace b bs) = some b := by
  induction bs with
  | nil => cases ha
  | cons x xs ih =>
    rw [replace, hb]
    rw [findBlock] at ha
    split
    · rw [findBlock, ite_eq_left hb]
    · rename_i hn
      rw [findBlock, ite_eq_right hn]
      rw [ite_eq_right hn] at ha
      exact ih ha

theorem loc_of_find {l : Loc} {bs : List AllocBlock} {a : AllocBlock}
    (ha : findBlock l bs = some a) : a.loc = l := by
  induction bs with
  | nil => cases ha
  | cons x xs ih =>
    rw [findBlock] at ha
    split at ha
    · cases ha
      assumption
    · exact ih ha

theorem find_other {l : Loc} {b : AllocBlock} (ne : b.loc ≠ l)
    (bs : List AllocBlock) : findBlock l (replace b bs) = findBlock l bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [replace, findBlock]
    split
    · rename_i he
      rw [findBlock, he, ite_eq_right ne, ite_eq_right ne]
    · rw [findBlock, ih]

-- An absent byte is uninitialized. Even a partially initialized read fails.
def collect : List (Option UInt8) → Option (List UInt8)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (collect xs).map (x :: ·)

theorem collect_map (xs : List UInt8) : collect (xs.map some) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, collect, ih]; rfl

def readBytes (h : RawHeap) (l : Loc) (off n : Nat) : Option (List UInt8) :=
  match h.getBlock l with
  | none => none
  | some b =>
    if b.alive = true ∧ off + n ≤ b.size ∧ b.bytes.length = b.size then
      collect ((b.bytes.drop off).take n)
    else none

def patch (bs : List (Option UInt8)) (off : Nat) (xs : List UInt8) :=
  bs.take off ++ (xs.map some ++ bs.drop (off + xs.length))

def writeBytes (h : RawHeap) (l : Loc) (off : Nat) (xs : List UInt8) : Option RawHeap :=
  match h.getBlock l with
  | none => none
  | some b =>
    if b.alive = true ∧ b.isStatic = false ∧ off + xs.length ≤ b.size ∧
        b.bytes.length = b.size then
      some { h with blocks := replace { b with bytes := patch b.bytes off xs } h.blocks }
    else none

theorem readBytes_writeBytes {h g : RawHeap} {l off : Nat} {xs : List UInt8}
    (hw : h.writeBytes l off xs = some g) : g.readBytes l off xs.length = some xs := by
  unfold writeBytes at hw
  cases ha : h.getBlock l with
  | none => rw [ha] at hw; cases hw
  | some b =>
    rw [ha] at hw
    dsimp only at hw
    split at hw
    · rename_i ok
      cases hw
      obtain ⟨live, _, bound, len⟩ := ok
      have pre := List.length_take_of_le (l := b.bytes)
        (Nat.le_trans (Nat.le_add_right off xs.length) (len.symm ▸ bound))
      have plen : (patch b.bytes off xs).length = b.size := by
        rw [patch, List.length_append, List.length_append, pre, List.length_map,
          List.length_drop, len, ← Nat.add_assoc, Nat.add_sub_of_le bound]
      have get := find_replace ha { b with bytes := patch b.bytes off xs } (loc_of_find (a := b) ha)
      unfold readBytes getBlock
      rw [get]
      dsimp only
      rw [ite_eq_left ⟨live, bound, plen⟩, patch]
      have hd := List.drop_left (l₁ := b.bytes.take off)
        (l₂ := xs.map some ++ b.bytes.drop (off + xs.length))
      rw [pre] at hd
      have ht := List.take_left (l₁ := xs.map some) (l₂ := b.bytes.drop (off + xs.length))
      rw [List.length_map] at ht
      rw [hd, ht, collect_map]
    · cases hw

def freeBlock (h : RawHeap) (l : Loc) : Option RawHeap :=
  match h.getBlock l with
  | some b =>
    if b.alive = true ∧ b.isStatic = false then
      some { h with blocks := replace { b with alive := false } h.blocks }
    else none
  | none => none

theorem static_preserved {h g : RawHeap} {l k off : Nat} {xs : List UInt8} {b : AllocBlock}
    (hb : h.getBlock k = some b) (hs : b.isStatic = true)
    (step : h.writeBytes l off xs = some g ∨ h.freeBlock l = some g) :
    g.getBlock k = some b := by
  cases step with
  | inl hw =>
    unfold writeBytes at hw
    split at hw
    · contradiction
    · rename_i a ha
      split at hw
      · rename_i ok
        cases hw
        have ne : a.loc ≠ k := by
          intro e
          rw [← loc_of_find ha, e, hb] at ha
          cases ha
          exact Bool.noConfusion (hs.symm.trans ok.2.1)
        exact (find_other (b := { a with bytes := patch a.bytes off xs }) ne h.blocks).trans hb
      · contradiction
  | inr hf =>
    unfold freeBlock at hf
    split at hf
    · rename_i a ha
      split at hf
      · rename_i ok
        cases hf
        have ne : a.loc ≠ k := by
          intro e
          rw [← loc_of_find ha, e, hb] at ha
          cases ha
          exact Bool.noConfusion (hs.symm.trans ok.2)
        exact (find_other (b := { a with alive := false }) ne h.blocks).trans hb
      · contradiction
    · contradiction

private def vacant (h : RawHeap) (addr size : Nat) :=
  h.blocks.all fun b => !b.alive || addr + size ≤ b.baseAddr || b.baseAddr + b.size ≤ addr

def allocBlock (ww : WordWidth) (h : RawHeap) (addr size align : Nat) (stack := false) : Option (Loc × RawHeap) :=
  if h.getBlock h.nextLoc = none ∧ 0 < addr ∧ 0 < align ∧ addr % align = 0 ∧
      addr + size < ww.maxAddr ∧ h.vacant addr size = true then
    let b : AllocBlock := ⟨h.nextLoc, addr, size, align, List.replicate size none, false, stack, true⟩
    some (h.nextLoc, { h with blocks := b :: h.blocks, nextLoc := h.nextLoc + 1 })
  else none

theorem alloc_fresh {ww : WordWidth} {h g : RawHeap} {addr size align l : Nat} {stack : Bool}
    (ha : h.allocBlock ww addr size align stack = some (l,g)) :
    h.getBlock l = none ∧ l = h.nextLoc ∧ g.nextLoc = l + 1 ∧
      g.getBlock l = some ⟨l, addr, size, align, List.replicate size none, false, stack, true⟩ := by
  unfold allocBlock at ha
  split at ha
  · rename_i ok
    cases ha
    exact ⟨ok.1, rfl, rfl, by unfold getBlock; rw [findBlock, ite_eq_left rfl]⟩
  · contradiction

/-- Reservation never shadows an existing allocation, including a static. -/
theorem alloc_preserves {ww : WordWidth} {h g : RawHeap} {addr size align l k : Nat} {stack : Bool} {b : AllocBlock}
    (ha : h.allocBlock ww addr size align stack = some (l,g)) (hb : h.getBlock k = some b) :
    g.getBlock k = some b := by
  obtain ⟨fresh, rfl, _⟩ := alloc_fresh ha
  have ne : h.nextLoc ≠ k := by
    intro e
    rw [e, hb] at fresh
    contradiction
  unfold allocBlock at ha
  split at ha
  · cases ha
    unfold getBlock
    rw [findBlock, ite_eq_right ne]
    exact hb
  · contradiction

def ptrWord (ww : WordWidth) (h : RawHeap) (l : Loc) (off : Nat) : Option UInt64 := do
  let b ← h.getBlock l
  guard (off < b.size && 0 < b.baseAddr && b.baseAddr + off < ww.maxAddr)
  return UInt64.ofNat (b.baseAddr + off)

-- Reserve all identities before resolving any address, including forward references.
def reserve (ww : WordWidth) (h : RawHeap) (next : Nat) : List StaticDecl → Option RawHeap
  | [] => some h
  | s :: ss => do
    guard (s.align > 0 && (h.staticLocs.lookup s.id).isNone)
    let addr := ((next + (s.align - 1)) / s.align) * s.align
    guard (0 < addr && addr + s.bytes.length < ww.maxAddr)
    let b : AllocBlock := ⟨h.nextLoc, addr, s.bytes.length, s.align, s.bytes.map some,
      true, false, true⟩
    reserve ww { h with
      blocks := b :: h.blocks, nextLoc := h.nextLoc + 1,
      staticLocs := (s.id, h.nextLoc) :: h.staticLocs } (addr + s.bytes.length) ss

def resolve (ww : WordWidth) (h : RawHeap) : StaticReloc → Option (Nat × PhysAddr)
  | .fnPtr off fid => do
    let addr ← h.codeAddrs.lookup fid
    guard (0 < addr && addr < ww.maxAddr)
    return (off, addr)
  | .staticPtr off sid k => do
    let l ← h.staticLocs.lookup sid
    let b ← h.getBlock l
    guard (b.isStatic && b.alive && k < b.size && b.baseAddr + k < ww.maxAddr)
    return (off, b.baseAddr + k)

def relocate (ww : WordWidth) (h : RawHeap) (bs : List UInt8) (used : List Nat) :
    List StaticReloc → Option (List UInt8)
  | [] => some bs
  | r :: rs => do
    let (off, addr) ← h.resolve ww r
    guard (off + ww.byteWidth ≤ bs.length && used.all fun k => k + ww.byteWidth ≤ off || off + ww.byteWidth ≤ k)
    relocate ww h (bs.take off ++ encodeBytesNat ww.byteWidth addr ++ bs.drop (off + ww.byteWidth)) (off :: used) rs

def install (ww : WordWidth) (h : RawHeap) : List StaticDecl → Option RawHeap
  | [] => some h
  | s :: ss => do
    let l ← h.staticLocs.lookup s.id
    let b ← h.getBlock l
    let bytes ← h.relocate ww s.bytes [] s.relocs
    install ww { h with blocks := replace { b with bytes := bytes.map some } h.blocks } ss

private def blocksOk (ww : WordWidth) (next : Loc) : List AllocBlock → Bool
  | [] => true
  | b :: bs =>
    b.loc < next && b.bytes.length == b.size && b.align > 0 &&
    0 < b.baseAddr && b.baseAddr % b.align == 0 && b.baseAddr + b.size < ww.maxAddr &&
    (!b.isStatic || (b.alive && !b.isStack)) &&
    (bs.all fun a => a.loc != b.loc && (!a.alive || !b.alive ||
      a.baseAddr + a.size ≤ b.baseAddr || b.baseAddr + b.size ≤ a.baseAddr)) &&
    blocksOk ww next bs

def wellFormed (ww : WordWidth) (h : RawHeap) : Bool := blocksOk ww h.nextLoc h.blocks

def staticsOk (h : RawHeap) (p : Prog) : Bool :=
  h.staticLocs.length == p.statics.length &&
  (h.blocks.all fun b => !b.isStatic || h.staticLocs.any fun x => x.2 == b.loc) &&
  p.statics.all fun s => Option.isSome do
    let l ← h.staticLocs.lookup s.id
    let b ← h.getBlock l
    let bytes ← h.relocate p.wordWidth s.bytes [] s.relocs
    guard (b.isStatic && b.align == s.align && b.size == s.bytes.length &&
      decide (b.bytes = bytes.map some))

def initStaticHeap (p : Prog) (code : List (FuncId × PhysAddr) := [])
    (start : PhysAddr := 4096) : Option RawHeap :=
  match reserve p.wordWidth { codeAddrs := code } start p.statics >>= (install p.wordWidth · p.statics) with
  | none => none
  | some h => if h.wellFormed p.wordWidth = true ∧ h.staticsOk p = true then some h else none

end RawHeap

structure PackEntry where
  pid : PackId
  pools : List Nat
  armIdx : Nat
  slotVals : List RawVal
  witnessInst : Inst
  innerWorld : WorldPerm

abbrev PackLog := List PackEntry

def PackLogExt (l₁ l₂ : PackLog) : Prop := ListPrefix l₁ l₂

theorem packLogExt_refl (l : PackLog) : PackLogExt l l := listPrefix_refl l

theorem packLogExt_trans {l m n : PackLog} (a : PackLogExt l m) (b : PackLogExt m n) :
    PackLogExt l n := listPrefix_trans a b

theorem packLogExt_append (l suffix : PackLog) : PackLogExt l (l ++ suffix) :=
  listPrefix_append_right l suffix

theorem PackLogExt.lookup {l m : PackLog} (ext : PackLogExt l m) {k : Nat} {e : PackEntry}
    (a : listGet l k = some e) : listGet m k = some e := by
  obtain ⟨suffix, rfl⟩ := ext
  induction l generalizing k with
  | nil => cases a
  | cons x xs ih =>
    cases k with
    | zero => exact a
    | succ k => exact ih a

structure StepWorld (w : WorldPerm) (l : PackLog) (w' : WorldPerm) (l' : PackLog) : Prop where
  frame : PCM.FPU w w'
  log : PackLogExt l l'

theorem StepWorld.refl (w : WorldPerm) (l : PackLog) : StepWorld w l w l :=
  ⟨PCM.fpu_refl w, packLogExt_refl l⟩

theorem StepWorld.trans {w x y : WorldPerm} {l m n : PackLog}
    (a : StepWorld w l x m) (b : StepWorld x m y n) : StepWorld w l y n :=
  ⟨PCM.fpu_trans a.frame b.frame, packLogExt_trans a.log b.log⟩

def slotRange (ℓ lo hi : Nat) (p : Perm) : WorldPerm :=
  WorldPerm.slotRange ℓ lo hi p

/-- Inject the disjoint sum into the Nat column of PCM keys and log entries.
The dynamic pool with runtime identity zero has its own key. -/
def poolKey : PoolRef → Nat
  | .static => 0
  | .var n => n + 1

def Inst.poolId (i : Inst) (p : PoolRef) : Option Nat := (i.evalPoolRef p).map poolKey

def Inst.readMode (i : Inst) : ReadPerm → Option Perm
  | .imm => some .imm
  | .share s => (i.evalShare s).map Perm.share

def Inst.flatMode (i : Inst) : MemPerm → Option Perm
  | .uninit => some .uninit
  | .read p => i.readMode p

structure ByteRange where
  loc : Loc
  lo : Nat
  hi : Nat

def Inst.byteRange (i : Inst) (c : CellVar) (lo hi : PosExpr) : Option ByteRange := do
  let l ← i.evalNom .cell c
  let a ← i.evalPos lo
  let b ← i.evalPos hi
  guard (a ≤ b)
  return ⟨l,a,b⟩

def ByteRange.world (r : ByteRange) (p : Perm) := slotRange r.loc r.lo r.hi p

def AtomicTy.byteWidth {P : Type} (ww : WordWidth) : AtomicTy P → Nat
  | .scalar w => w.byteWidth
  | .pair128 _ => 16
  | .ptr .. => ww.byteWidth

/-- Compute just the outer PCM component. For initialized inline data the
relational interpretation additionally checks fields and combines their worlds. -/
def ByteRange.readWorld (r : ByteRange) (i : Inst) (m : ReadPerm) : Option WorldPerm :=
  if r.lo == r.hi then some .empty else (i.readMode m).map r.world

def ByteRange.flatWorld (r : ByteRange) (i : Inst) (m : MemPerm) : Option WorldPerm :=
  if r.lo == r.hi then some .empty else (i.flatMode m).map r.world

def denoteFlatCap (ww : WordWidth) (inst : Inst) (tid frameId : Nat) : CapTy PoolRef → Option WorldPerm
  | .mem (.pack ..) _ _ _ (.read _) => none
  | .mem _ c lo hi m | .pad c lo hi m => do
    let r ← inst.byteRange c lo hi
    r.flatWorld inst m
  | .tagTok _ _ c lo hi off n m => do
    let r ← inst.byteRange c lo hi
    guard (r.lo + off + n ≤ r.hi)
    if n == 0 then return .empty
    return slotRange r.loc (r.lo + off) (r.lo + off + n) (← inst.flatMode m)
  | .base c _ _ => (inst.evalNom .cell c).map WorldPerm.basePerm
  | .poolCap p m _ => do return .poolCapPerm (← inst.poolId p) (← inst.readMode m)
  | .poolDead p => do return .poolDeadPerm (← inst.poolId p) .imm
  | .reclaim p _ c lo hi m => do
    let r ← inst.byteRange c lo hi
    let pid ← inst.poolId p
    if r.lo == r.hi then return .empty
    return SortedFinMap.range (Key.reclaim pid r.loc)
      (Key.reclaim_strictMono pid r.loc) r.lo r.hi (← inst.flatMode m)
  | .brand v => (inst.evalNom .brand v).map WorldPerm.brandPerm
  | .packCap .. => none
  | .stackTop .. => some (.stackTopPerm tid frameId)
  | .stackFrame c .. => (inst.evalNom .cell c).map WorldPerm.stackFramePerm
  | .effect .sync => some (.effectPerm .sync tid)
  | .effect e => some (.effectPerm e 0)
  | .feat f => some (.featPerm f)
  | .opaque oid tag p _ => do return .opaquePerm oid tag (.share (← inst.evalShare p))
  | .atomic ty c lo hi p => do
    let r ← inst.byteRange c lo hi
    guard (r.lo + ty.byteWidth ww == r.hi)
    return r.world (.atomic (← inst.evalShare p) (r.lo, ty.byteWidth ww))
  | .threadHandle v .. => (inst.evalNom .handle v).map WorldPerm.threadHandlePerm

theorem denoteFlatCap_packable_indep {ww : WordWidth} {i : Inst} {tid₁ tid₂ f₁ f₂ : Nat} {c : CapTy PoolRef}
    (pk : c.packable = true) :
    denoteFlatCap ww i tid₁ f₁ c = denoteFlatCap ww i tid₂ f₂ c := by
  cases c with
  | mem ty _ _ _ m => cases ty <;> cases m <;> rfl
  | effect e => cases e <;> first | rfl | cases pk
  | stackTop _ _ | stackFrame _ _ _ _ _ _ _ _ => cases pk
  | _ => rfl

theorem denoteFlatCap_send_indep {ww : WordWidth} {sc : Schema} {packs : PackTable} {i : Inst}
    {tid₁ tid₂ f₁ f₂ : Nat} {c : CapTy PoolRef} (sd : c.isSend sc packs = true) :
    denoteFlatCap ww i tid₁ f₁ c = denoteFlatCap ww i tid₂ f₂ c := by
  cases c with
  | mem ty _ _ _ m => cases ty <;> cases m <;> rfl
  | effect e => cases e <;> first | rfl | cases sd
  | stackTop _ _ | stackFrame _ _ _ _ _ _ _ _ => cases sd
  | _ => rfl

theorem stackTop_disjoint_frame {tid f g : Nat} (ne : f ≠ g) :
    PCM.Compat (WorldPerm.stackTopPerm tid f) (WorldPerm.stackTopPerm tid g) :=
  WorldPerm.stackTopPerm_disjoint (fun e => ne (congrArg Prod.snd e))

theorem ByteRange.share_join (r : ByteRange) {p q d : PosDyadic} (sum : p.add? q = some d) :
    PCM.op (r.world (.share p)) (r.world (.share q)) = some (r.world (.share d)) := by
  unfold ByteRange.world slotRange
  apply WorldPerm.slotRange_op
  change (p.add? q).map Perm.share = _
  rw [sum]
  rfl

/-! Parameter substitution and value witnesses. Only the pool column changes
when entering an arm. Even variables are parameters and odd ones are local. -/

def PackEntry.ref (e : PackEntry) : PackPool → PoolRef
  | .static => .static
  | .param k => if listGet e.pools k = some (poolKey .static) then .static else .var (2*k)
  | .local v => .var (2*v + 1)

def PackEntry.armInst (e : PackEntry) : Inst :=
  let locals := e.witnessInst.noms.pool.entries.foldl
    (fun m x => m.insert (2*x.1 + 1) x.2) (SortedMap.empty : SortedMap Nat Nat)
  let pools := e.pools.zipIdx.foldl (fun m x => m.insert (2*x.2) x.1) locals
  { e.witnessInst with noms := { e.witnessInst.noms with pool := pools } }

def PackEntry.caps (e : PackEntry) (arm : PackArm) :=
  arm.hiddenCaps.map (CapTy.mapPool e.ref)

def resolveElem {P : Type} (f : P → Option Nat) : ElemTy P → Option (ElemTy Nat)
  | .bits b a => some (.bits b a)
  | .data t ps => do return .data t (← ps.mapM f)
  | .pack k ps reps => do return .pack k (← ps.mapM f) reps

def ByteRange.live (r : ByteRange) (h : RawHeap) : Prop :=
  ∃ b, h.getBlock r.loc = some b ∧ (r.lo < r.hi → b.alive = true) ∧ r.lo ≤ r.hi ∧ r.hi ≤ b.size

def ByteRange.aligned (r : ByteRange) (h : RawHeap) (a : Nat) : Prop :=
  ∃ b, h.getBlock r.loc = some b ∧ 0 < a ∧ (b.baseAddr + r.lo) % a = 0

def Span (p : Prog) (h : RawHeap) (i : Inst) (t : ElemTy PoolRef) (c : CellVar)
    (lo hi : PosExpr) (r : ByteRange) (u : ElemTy Nat) : Prop :=
  i.byteRange c lo hi = some r ∧ resolveElem i.poolId t = some u ∧ r.live h ∧
  ∃ a s, u.align? p.wordWidth p.schema = some a ∧ r.aligned h a ∧ u.byteSize? p.wordWidth p.schema = some s ∧
    0 < s ∧ (r.hi - r.lo) % s = 0

def LogRef (log : PackLog) (i : Inst) (pid : PackId) (ps : List PoolRef)
    (v : PackVar) (e : PackEntry) : Prop :=
  ∃ k, i.evalNom .pack v = some k ∧ listGet log k = some e ∧
    e.pid = pid ∧ ps.mapM i.poolId = some e.pools

theorem LogRef.mono_log {l m i pid ps v e} (a : LogRef l i pid ps v e)
    (ext : PackLogExt l m) : LogRef m i pid ps v e := by
  obtain ⟨k, hk, get, rest⟩ := a
  exact ⟨k, hk, ext.lookup get, rest⟩

private def interval (ww : WordWidth) (i : Inst) (s : Nat) (lo hi : PosExpr) (n : Nat) : Prop :=
  ∃ a, i.evalPos lo = some a ∧ i.evalPos hi = some (a + s*n) ∧ 0 < s ∧ a + s*n < ww.maxAddr

private def pointerOwner (i : Inst) (b : AllocBlock) : Owner PoolRef → Prop
  | .cell c => i.evalNom .cell c = some b.loc
  | .pool r _ =>
    match i.evalPoolRef r with
    | some .static => b.isStatic = true
    | some (.var _) => True
    | none => False

private def codeVal (p : Prog) (h : RawHeap) (sid : SigId) (w : UInt64) : Prop :=
  ∃ f, p.lookupFunc? f.id = some f ∧ f.cc = .fast ∧ h.codeAddrs.lookup f.id = some w.toNat ∧
    p.sigs.lookup? sid = some ⟨f.quant, f.paramVals.map Prod.snd, f.paramCaps.map Prod.snd,
      f.retVals, f.retCaps⟩

def ValSat (p : Prog) (h : RawHeap) (log : PackLog) (i : Inst) :
    ValTy PoolRef → RawVal → Prop
  | .bits (.vec sh), .vec sh' xs => sh = sh' ∧ xs.length = sh.laneCount ∧
      ∀ x, x ∈ xs → x.toNat < 2 ^ sh.laneBits
  | .bits (.int w), .word x => x.toNat < 2 ^ w.bitWidth
  | .bits (.float w), .word x => x.toNat < 256 ^ w.byteWidth
  | .nz, .word x => x.toNat ≠ 0 ∧ x.toNat < p.wordWidth.maxAddr
  | .fnPtr sid, .word x => codeVal p h sid x
  | .closure r _ _ _, .ptr l off =>
    ∃ b, h.getBlock l = some b ∧ off < b.size ∧ pointerOwner i b (.pool r)
  | .mmioPtr w, .word x => x.toNat % w.byteWidth = 0 ∧ x.toNat < p.wordWidth.maxAddr
  | .ptr t owner lo hi, .ptr l off =>
    ∃ b stop a s, h.getBlock l = some b ∧ pointerOwner i b owner ∧
      i.evalPos lo = some off ∧ i.evalPos hi = some stop ∧ off ≤ stop ∧ stop ≤ b.size ∧
      t.align? p.wordWidth p.schema = some a ∧ (b.baseAddr + off) % a = 0 ∧
      t.byteSize? p.wordWidth p.schema = some s ∧ 0 < s ∧ (stop - off) % s = 0
  | .len s lo hi, .word n => interval p.wordWidth i s lo hi n.toNat
  | .idx s lo hi, .word n => ∃ k, interval p.wordWidth i s lo hi k ∧ n.toNat < k
  | .cut s lo hi, .word n => ∃ k, interval p.wordWidth i s lo hi k ∧ n.toNat ≤ k
  | .isOne s lo hi, .zeroSlot => interval p.wordWidth i s lo hi 1
  | .eqPos a b, .zeroSlot => ∃ n, i.evalPos a = some n ∧ i.evalPos b = some n
  | .ltPos lo hi, .zeroSlot => ∃ a b, i.evalPos lo = some a ∧ i.evalPos hi = some b ∧ a < b
  | .align c x a, .zeroSlot =>
    ∃ l off, i.evalNom .cell c = some l ∧ i.evalPos x = some off ∧
      ByteRange.aligned ⟨l,off,off⟩ h a
  | .packTag k ps v _, .word n => ∃ e, LogRef log i k ps v e ∧ e.armIdx = n.toNat ∧ n.toNat < p.wordWidth.maxAddr
  | .packSlot k ps v j _ _, x => ∃ e, LogRef log i k ps v e ∧ listGet e.slotVals j = some x
  | .threadId v, .word n => i.evalNom .handle v = some n.toNat ∧ n.toNat < p.wordWidth.maxAddr
  | _, _ => False

/-- Slot vectors always have the physical arity. Absent trailing payload
values (including a null niche) are represented by the all-zero word. -/
inductive PayloadSat (p : Prog) (h : RawHeap) (log : PackLog) (i : Inst) :
    List (ValTy PoolRef) → List RawVal → Prop where
  | nil : PayloadSat p h log i [] []
  | pad {xs} : PayloadSat p h log i [] xs → PayloadSat p h log i [] (.word 0 :: xs)
  | cons {t ts x xs} : ValSat p h log i t x → PayloadSat p h log i ts xs →
      PayloadSat p h log i (t :: ts) (x :: xs)

def PackEntry.discOk (e : PackEntry) : PackDisc → Prop
  | .unit => e.armIdx = 0
  | .tag => True
  | .nicheNull j =>
    (e.armIdx = 0 ∧ listGet e.slotVals j = some (.word 0)) ∨
    (e.armIdx = 1 ∧ ∃ l off, listGet e.slotVals j = some (.ptr l off))
  | .nicheZero j =>
    (e.armIdx = 0 ∧ listGet e.slotVals j = some (.word 0)) ∨
    (e.armIdx = 1 ∧ ∃ w : UInt64, listGet e.slotVals j = some (.word w) ∧ w.toNat ≠ 0)

structure EntryShape (p : Prog) (e : PackEntry) (pd : PackDecl) (a : PackArm) : Prop where
  decl : p.packs.lookup? e.pid = some pd
  arity : e.pools.length = pd.poolArity
  arm : listGet pd.arms e.armIdx = some a
  count : e.slotVals.length = pd.slotCount
  disc : e.discOk pd.disc
  cartesian : pd.isCopy = true → e.innerWorld = WorldPerm.empty

/-- A payload can only refer to packages already registered at construction. -/
structure EntrySat (p : Prog) (h : RawHeap) (log : PackLog) (e : PackEntry)
    (pd : PackDecl) (a : PackArm) : Prop extends EntryShape p e pd a where
  payload : ∃ past, PackLogExt past log ∧
    PayloadSat p h past e.armInst (a.valTypes.map (ValTy.mapPool e.ref)) e.slotVals ∧
    ∀ t, t ∈ a.zeroValWits → ValSat p h past e.armInst (t.mapPool e.ref) .zeroSlot

theorem EntrySat.mono_log {p h l m e pd a} (sat : EntrySat p h l e pd a)
    (ext : PackLogExt l m) : EntrySat p h m e pd a := by
  obtain ⟨past, le, hp⟩ := sat.payload
  exact ⟨sat.toEntryShape, past, packLogExt_trans le ext, hp⟩

def RawHeap.slotWord (ww : WordWidth) (h : RawHeap) : SlotRep → RawVal → Option UInt64
  | .word nz, .word x => if (nz && x.toNat == 0) || x.toNat ≥ ww.maxAddr then none else some x
  | .ptr, .ptr l off | .optPtr, .ptr l off => h.ptrWord ww l off
  | .optPtr, .word x => if x.toNat = 0 then some x else none
  | _, _ => none

theorem RawHeap.slotWord_bound {ww : WordWidth} {h : RawHeap} {r v w}
    (enc : h.slotWord ww r v = some w) : w.toNat < ww.maxAddr := by
  have ptr {l off} (hw : h.ptrWord ww l off = some w) : w.toNat < ww.maxAddr := by
    unfold ptrWord at hw
    cases get : h.getBlock l with
    | none => rw [get] at hw; cases hw
    | some b =>
      rw [get] at hw
      change (do
        guard (off < b.size && 0 < b.baseAddr && b.baseAddr + off < ww.maxAddr)
        return UInt64.ofNat (b.baseAddr + off)) = some w at hw
      cases ok : off < b.size && 0 < b.baseAddr && b.baseAddr + off < ww.maxAddr with
      | false => rw [ok] at hw; cases hw
      | true =>
        rw [ok] at hw
        cases hw
        have lt := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2
        rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le lt ww.maxAddr_le_u64)]
        exact lt
  cases r <;> cases v <;> rw [RawHeap.slotWord] at enc <;> first | contradiction | exact ptr enc | skip
  · split at enc
    · contradiction
    rename_i ok
    cases enc
    exact Nat.lt_of_not_ge fun ge => ok (by rw [decide_eq_true ge,Bool.or_true])
  · split at enc
    · rename_i eq; cases enc; rw [eq]; cases ww <;> decide
    · contradiction

def RawHeap.slotBytes (ww : WordWidth) (h : RawHeap) : List SlotRep → List RawVal → Option (List UInt8)
  | [], [] => some []
  | rep :: rs, x :: xs => do
    let w ← h.slotWord ww rep x
    return encodeWidth ww.intWidth w ++ (← h.slotBytes ww rs xs)
  | _, _ => none

def StoredDisc (reps : List SlotRep) : PackDisc → Prop
  | .unit => True
  | .tag => False
  | .nicheNull j => listGet reps j = some .optPtr
  | .nicheZero j => listGet reps j = some (.word false)

def RawHeap.discArm (ww : WordWidth) (h : RawHeap) (l off : Nat) : DiscSpec → Option Nat
  | .unit => some 0
  | .tag d w => (h.readBytes l (off+d) w.byteWidth).map decodeBytesNat
  | .nicheZero d => do
    let bs ← h.readBytes l (off+d) ww.byteWidth
    return if decodeBytesNat bs = 0 then 0 else 1

/-- Flat denotation alone cannot authorize an initialized inline aggregate.
Even a Cartesian aggregate must validate the bytes of its active arm. -/
def FlatSat (p : Prog) (h : RawHeap) (i : Inst) : CapTy PoolRef → Prop
  | .mem t c lo hi .uninit => ∃ r u, Span p h i t c lo hi r u
  | .mem .. | .packCap .. => False
  | .base c lo hi => ∃ r b, i.byteRange c lo hi = some r ∧ h.getBlock r.loc = some b ∧
      b.alive = true ∧ b.isStatic = false ∧ b.isStack = false ∧ 0 < b.size ∧ r.lo = 0 ∧ r.hi = b.size
  | .stackFrame c lo hi .. => ∃ r b, i.byteRange c lo hi = some r ∧ r.live h ∧
      h.getBlock r.loc = some b ∧ b.isStack = true ∧ 0 < b.size ∧ r.lo = 0 ∧ r.hi = b.size
  | .pad c lo hi _ =>
    ∃ r, i.byteRange c lo hi = some r ∧ r.live h
  | .reclaim p _ c lo hi _ =>
    (∃ n, i.evalPoolRef p = some (.var n)) ∧ ∃ r, i.byteRange c lo hi = some r ∧ r.live h
  | .tagTok t j c lo hi off n m => ∃ r cl b, i.byteRange c lo hi = some r ∧
      h.getBlock r.loc = some b ∧ (0 < n → b.alive = true) ∧ r.lo ≤ r.hi ∧ r.hi ≤ b.size ∧
      p.schema.lookup? t = some cl ∧ r.aligned h cl.align ∧
      j < cl.arms.length ∧ cl.disc ≠ .unit ∧
      (match cl.disc with
       | .unit => False
       | .tag d w => off = d ∧ n = w.byteWidth
       | .nicheZero d => off = d ∧ ((j = 0 ∧ n = p.wordWidth.byteWidth) ∨ (j = 1 ∧ n = 0))) ∧
      (m = .uninit ∨ (cl.disc = .nicheZero off ∧ j = 1 ∧ n = 0) ∨
        h.discArm p.wordWidth r.loc r.lo cl.disc = some j)
  | .atomic t c lo hi _ => ∃ r bs, i.byteRange c lo hi = some r ∧ r.live h ∧
      r.aligned h (t.byteWidth p.wordWidth) ∧ h.readBytes r.loc r.lo (t.byteWidth p.wordWidth) = some bs
  | .poolCap p m mode => i.evalPoolRef p = some .static → m = .imm ∧ mode = .ro true
  | .poolDead p => ∃ n, i.evalPoolRef p = some (.var n)
  | _ => True

mutual
  /-- The world returned by an element excludes the bytes of the element itself. -/
  inductive ElemSat (p : Prog) (h : RawHeap) (log : PackLog) (tid frameId : Nat) :
      Loc → Nat → ElemTy Nat → WorldPerm → Prop where
    | bits {l off b a bs} :
        h.readBytes l off b.byteSize = some bs →
        ElemSat p h log tid frameId l off (.bits b a) .empty
    | data {l off t ps cl j arm w} :
        p.schema.lookup? t = some cl → ps.length = cl.poolArity →
        h.discArm p.wordWidth l off cl.disc = some j → listGet cl.arms j = some arm →
        FieldsSat p h log tid frameId l off ps arm.fields w →
        ElemSat p h log tid frameId l off (.data t ps) w
    | pack {l off k e pd a reps bs} :
        listGet log k = some e → EntrySat p h log e pd a →
        StoredDisc reps pd.disc → reps.length = pd.slotCount →
        h.slotBytes p.wordWidth reps e.slotVals = some bs → h.readBytes l off (reps.length * p.wordWidth.byteWidth) = some bs →
        CapListDenote p h log tid frameId e.armInst (e.caps a) e.innerWorld →
        ElemSat p h log tid frameId l off (.pack e.pid e.pools reps) e.innerWorld

  inductive FieldsSat (p : Prog) (h : RawHeap) (log : PackLog) (tid frameId : Nat) :
      Loc → Nat → List Nat → List FieldLayout → WorldPerm → Prop where
    | nil {l off ps} : FieldsSat p h log tid frameId l off ps [] .empty
    | cons {l off ps f fs u x y w} :
        resolveElem (DeclPool.inst (poolKey .static) ps) f.ty = some u →
        ElemSat p h log tid frameId l (off + f.off) u x →
        FieldsSat p h log tid frameId l off ps fs y → PCM.op x y = some w →
        FieldsSat p h log tid frameId l off ps (f :: fs) w

  inductive ElemRangeSat (p : Prog) (h : RawHeap) (log : PackLog) (tid frameId : Nat) :
      ByteRange → ElemTy Nat → WorldPerm → Prop where
    | nil {l off u} : ElemRangeSat p h log tid frameId ⟨l,off,off⟩ u .empty
    | cons {l off hi u s x y w} :
        u.byteSize? p.wordWidth p.schema = some s → 0 < s →
        ElemSat p h log tid frameId l off u x →
        ElemRangeSat p h log tid frameId ⟨l,off+s,hi⟩ u y → PCM.op x y = some w →
        ElemRangeSat p h log tid frameId ⟨l,off,hi⟩ u w

  inductive CapDenote (p : Prog) (h : RawHeap) (log : PackLog) (tid frameId : Nat) :
      Inst → CapTy PoolRef → WorldPerm → Prop where
    | flat {i cap w} :
        denoteFlatCap p.wordWidth i tid frameId cap = some w → FlatSat p h i cap →
        CapDenote p h log tid frameId i cap w
    | copy {i t c lo hi r u m w} :
        Span p h i t c lo hi r u → t.isCopy p.schema p.packs = true →
        r.readWorld i m = some w → ElemRangeSat p h log tid frameId r u .empty →
        CapDenote p h log tid frameId i (.mem t c lo hi (.read m)) w
    | own {i t c lo hi r u inner w} :
        Span p h i t c lo hi r u → t.isCopy p.schema p.packs = false →
        ElemRangeSat p h log tid frameId r u inner →
        PCM.op (r.world (.share .one)) inner = some w →
        CapDenote p h log tid frameId i (.mem t c lo hi (.read (.share .one))) w
    | packCap {i pid ps v e pd a} :
        LogRef log i pid ps v e → EntrySat p h log e pd a → pd.isCopy = false →
        CapListDenote p h log tid frameId e.armInst (e.caps a) e.innerWorld →
        CapDenote p h log tid frameId i (.packCap pid ps v) e.innerWorld

  inductive CapListDenote (p : Prog) (h : RawHeap) (log : PackLog) (tid frameId : Nat) :
      Inst → List (CapTy PoolRef) → WorldPerm → Prop where
    | nil {i} : CapListDenote p h log tid frameId i [] .empty
    | cons {i c cs x y w} :
        CapDenote p h log tid frameId i c x → CapListDenote p h log tid frameId i cs y →
        PCM.op x y = some w → CapListDenote p h log tid frameId i (c :: cs) w
end

section
variable {p : Prog} {h : RawHeap} {l m : PackLog} {tid frameId : Nat}

theorem CapDenote.mono_log {i cap w} (a : CapDenote p h l tid frameId i cap w)
    (ext : PackLogExt l m) : CapDenote p h m tid frameId i cap w :=
  CapDenote.rec
    (motive_1 := fun loc off t x _ => ElemSat p h m tid frameId loc off t x)
    (motive_2 := fun loc off ps fs x _ => FieldsSat p h m tid frameId loc off ps fs x)
    (motive_3 := fun r u x _ => ElemRangeSat p h m tid frameId r u x)
    (motive_4 := fun j c x _ => CapDenote p h m tid frameId j c x)
    (motive_5 := fun j cs x _ => CapListDenote p h m tid frameId j cs x)
    (fun b => .bits b)
    (fun d n j arm _ fs => .data d n j arm fs)
    (fun get sat disc n bytes read _ caps =>
      .pack (ext.lookup get) (sat.mono_log ext) disc n bytes read caps)
    .nil (fun t _ _ join elem rest => .cons t elem rest join)
    .nil (fun s pos _ _ join elem rest => .cons s pos elem rest join)
    (fun d ok => .flat d ok)
    (fun r cart mode _ elems => .copy r cart mode elems)
    (fun r lin _ join elems => .own r lin elems join)
    (fun ref sat lin _ caps => .packCap (ref.mono_log ext) (sat.mono_log ext) lin caps)
    .nil (fun _ _ join cap rest => .cons cap rest join) a

theorem CapListDenote.mono_log {i cs w} (a : CapListDenote p h l tid frameId i cs w)
    (ext : PackLogExt l m) : CapListDenote p h m tid frameId i cs w := by
  induction cs generalizing w with
  | nil => cases a; exact .nil
  | cons c cs ih =>
    cases a with
    | cons cap rest join => exact .cons (cap.mono_log ext) (ih rest) join

theorem poolCap_share_split {i : Inst} {r : PoolVar} {mode : PoolMode} {w s a b d x y}
    (cap : CapDenote p h l tid frameId i (.poolCap (.var r) (.share s) mode) w)
    (hs : i.evalShare s = some d) (ha : i.evalShare a = some x) (hb : i.evalShare b = some y)
    (sum : x.add? y = some d) :
    ∃ left right,
      CapDenote p h l tid frameId i (.poolCap (.var r) (.share a) mode) left ∧
      CapDenote p h l tid frameId i (.poolCap (.var r) (.share b) mode) right ∧
      PCM.op left right = some w := by
  cases cap with
  | flat hd hfs =>
    dsimp only [denoteFlatCap, Inst.readMode] at hd
    rw [hs] at hd
    cases hpid : i.poolId (.var r) with
    | none => rw [hpid] at hd; cases hd
    | some pid =>
      rw [hpid] at hd
      injection hd with hw
      subst hw
      have hleft : denoteFlatCap p.wordWidth i tid frameId (.poolCap (.var r) (.share a) mode) =
          some (.poolCapPerm pid (.share x)) := by
        dsimp only [denoteFlatCap, Inst.readMode]
        rw [hpid, ha]; rfl
      have hright : denoteFlatCap p.wordWidth i tid frameId (.poolCap (.var r) (.share b) mode) =
          some (.poolCapPerm pid (.share y)) := by
        dsimp only [denoteFlatCap, Inst.readMode]
        rw [hpid, hb]; rfl
      have hnotStatic : i.evalPoolRef (.var r) = some .static → False := fun hst => by
        cases (hfs hst).1
      refine ⟨.poolCapPerm pid (.share x), .poolCapPerm pid (.share y),
        .flat hleft (fun hst => False.elim (hnotStatic hst)),
        .flat hright (fun hst => False.elim (hnotStatic hst)), ?_⟩
      apply SortedFinMap.op_singleton_same (Key.poolCap pid)
      change (x.add? y).map Perm.share = some (.share d)
      rw [sum]; rfl
end

/-- Historical entries retain their declaration and shape after the resources
have been unpacked or freed. Live uses re-establish payload and capability evidence. -/
inductive PackLogWf (p : Prog) : PackLog → Prop where
  | nil : PackLogWf p []
  | append {l e pd a h tid frameId} :
      PackLogWf p l → EntrySat p h l e pd a →
      CapListDenote p h l tid frameId e.armInst (e.caps a) e.innerWorld →
      PackLogWf p (l ++ [e])

def RawHeap.ownsByte (h : RawHeap) (l off : Nat) (m : Perm) : Prop :=
  ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ off < b.size ∧
    (b.isStatic = true → m = .imm)

structure HeapSat (p : Prog) (h : RawHeap) (w : WorldPerm) : Prop where
  geometry : h.wellFormed p.wordWidth = true
  statics : h.staticsOk p = true
  slots : ∀ l off, w.lookup (.slot l off) ≠ .empty →
    h.ownsByte l off (w.lookup (.slot l off))
  bases : ∀ l, w.lookup (.baseOwn l) ≠ .empty →
    ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ b.isStatic = false ∧ b.isStack = false
  stacks : ∀ l, w.lookup (.stackFrame l) ≠ .empty →
    ∃ b, h.getBlock l = some b ∧ b.alive = true ∧ b.isStack = true
  tickets : ∀ r l off, w.lookup (.reclaim r l off) ≠ .empty →
    h.ownsByte l off (w.lookup (.reclaim r l off))
  featImm : ∀ f, w.lookup (.feat f) = .empty ∨ w.lookup (.feat f) = .imm

structure StateWf (p : Prog) (h : RawHeap) (log : PackLog) (tid frameId : Nat)
    (i : Inst) (regs : RegEnv) (vals : ValPorts) (caps : CapPorts) (w : WorldPerm) : Prop where
  heap : HeapSat p h w
  history : PackLogWf p log
  values : ∀ r t, (r,t) ∈ vals → ∃ x, regs.find? r = some x ∧ ValSat p h log i t x
  resources : CapListDenote p h log tid frameId i (caps.map Prod.snd) w

theorem StateWf.initStatics {p : Prog} {h : RawHeap} {code start}
    (init : RawHeap.initStaticHeap p code start = some h) :
    StateWf p h [] 0 0 {} .empty [] [] .empty := by
  unfold RawHeap.initStaticHeap at init
  split at init
  · contradiction
  · split at init
    · rename_i ok
      cases init
      exact ⟨⟨ok.1, ok.2, fun _ _ ne => False.elim (ne rfl),
        fun _ ne => False.elim (ne rfl), fun _ ne => False.elim (ne rfl),
        fun _ _ _ ne => False.elim (ne rfl), fun _ => .inl rfl⟩, .nil, (fun _ _ ha => nomatch ha), .nil⟩
    · contradiction

/-- Program data used by the interpretation of values and packages. Function
bodies and parameter register numbers do not occur in a code pointer's type. -/
structure ProgEquivSchema (p q : Prog) : Prop where
  width : q.wordWidth = p.wordWidth
  schema : q.schema = p.schema
  packs : q.packs = p.packs
  sigs : q.sigs = p.sigs
  funcs : ∀ id f, p.lookupFunc? id = some f →
    ∃ g, q.lookupFunc? id = some g ∧ g.id = f.id ∧ g.cc = f.cc ∧
      FuncSig.mk g.quant (g.paramVals.map Prod.snd) (g.paramCaps.map Prod.snd) g.retVals g.retCaps =
      FuncSig.mk f.quant (f.paramVals.map Prod.snd) (f.paramCaps.map Prod.snd) f.retVals f.retCaps

section
variable {p q : Prog} {h : RawHeap} {log : PackLog} {i : Inst} {tid frame : Nat}

theorem ValSat.mapProg {t x} (sat : ValSat p h log i t x) (eq : ProgEquivSchema p q) :
    ValSat q h log i t x := by
  cases t with
  | fnPtr sid =>
    cases x with
    | word n =>
      obtain ⟨f,get,cc,addr,sig⟩ := sat
      obtain ⟨g,hit,id,fast,same⟩ := eq.funcs _ _ get
      refine ⟨g,by rw [id]; exact hit,fast.trans cc,by rw [id]; exact addr,?_⟩
      rw [eq.sigs,same]
      exact sig
    | _ => exact sat
  | ptr =>
    cases x <;> try exact sat
    rw [ValSat,eq.schema,eq.width]
    exact sat
  | bits b => cases b <;> cases x <;> exact sat
  | _ => cases x <;> first | exact sat | rw [ValSat,eq.width]; exact sat

theorem PayloadSat.mapProg {ts xs} (sat : PayloadSat p h log i ts xs)
    (eq : ProgEquivSchema p q) : PayloadSat q h log i ts xs := by
  induction sat with
  | nil => exact .nil
  | pad _ ih => exact .pad ih
  | cons hd _ ih => exact .cons (hd.mapProg eq) ih

theorem EntryShape.mapProg {e pd a} (shape : EntryShape p e pd a)
    (eq : ProgEquivSchema p q) : EntryShape q e pd a :=
  ⟨by rw [eq.packs]; exact shape.decl, shape.arity, shape.arm, shape.count, shape.disc,
    shape.cartesian⟩

theorem EntrySat.mapProg {e pd a} (sat : EntrySat p h log e pd a)
    (eq : ProgEquivSchema p q) : EntrySat q h log e pd a := by
  obtain ⟨past,le,pl,zw⟩ := sat.payload
  exact ⟨sat.toEntryShape.mapProg eq,past,le,pl.mapProg eq,fun t m => (zw t m).mapProg eq⟩

theorem Span.mapProg {t c lo hi r u} (sp : Span p h i t c lo hi r u)
    (eq : ProgEquivSchema p q) : Span q h i t c lo hi r u := by
  unfold Span
  rw [eq.schema,eq.width]
  exact sp

theorem FlatSat.mapProg {c} (sat : FlatSat p h i c) (eq : ProgEquivSchema p q) :
    FlatSat q h i c := by
  cases c with
  | mem t c lo hi m =>
    cases m with
    | read => exact sat
    | uninit =>
      obtain ⟨r,u,sp⟩ := sat
      exact ⟨r,u,sp.mapProg eq⟩
  | tagTok => rw [FlatSat,eq.schema,eq.width]; exact sat
  | atomic => rw [FlatSat,eq.width]; exact sat
  | _ => exact sat

theorem CapDenote.mapProg {c w} (sat : CapDenote p h log tid frame i c w)
    (eq : ProgEquivSchema p q) : CapDenote q h log tid frame i c w :=
  CapDenote.rec
    (motive_1 := fun l off t x _ => ElemSat q h log tid frame l off t x)
    (motive_2 := fun l off ps fs x _ => FieldsSat q h log tid frame l off ps fs x)
    (motive_3 := fun r u x _ => ElemRangeSat q h log tid frame r u x)
    (motive_4 := fun j c x _ => CapDenote q h log tid frame j c x)
    (motive_5 := fun j cs x _ => CapListDenote q h log tid frame j cs x)
    (fun b => .bits b)
    (fun d n j arm _ fs => .data (by rw [eq.schema]; exact d) n (by rw [eq.width]; exact j) arm fs)
    (fun get ent disc n bytes read _ caps =>
      .pack get (ent.mapProg eq) disc n (by rw [eq.width]; exact bytes) (by rw [eq.width]; exact read) caps)
    .nil (fun t _ _ join elem rest => .cons t elem rest join)
    .nil (fun s pos _ _ join elem rest => .cons (by rw [eq.schema,eq.width]; exact s) pos elem rest join)
    (fun d ok => .flat (by rw [eq.width]; exact d) (ok.mapProg eq))
    (fun r cart mode _ elems =>
      .copy (r.mapProg eq) (by rw [eq.schema,eq.packs]; exact cart) mode elems)
    (fun r lin _ join elems =>
      .own (r.mapProg eq) (by rw [eq.schema,eq.packs]; exact lin) elems join)
    (fun ref ent lin _ caps => .packCap ref (ent.mapProg eq) lin caps)
    .nil (fun _ _ join cap rest => .cons cap rest join) sat

theorem CapListDenote.mapProg {cs w} (sat : CapListDenote p h log tid frame i cs w)
    (eq : ProgEquivSchema p q) : CapListDenote q h log tid frame i cs w := by
  induction cs generalizing w with
  | nil => cases sat; exact .nil
  | cons c cs ih =>
    cases sat with
    | cons hd tl join => exact .cons (hd.mapProg eq) (ih tl) join

theorem PackLogWf.mapProg (wf : PackLogWf p log) (eq : ProgEquivSchema p q) :
    PackLogWf q log := by
  induction wf with
  | nil => exact .nil
  | append _ ent caps ih => exact .append ih (ent.mapProg eq) (caps.mapProg eq)

theorem HeapSat.mapProg {w} (sat : HeapSat p h w) (statics : q.statics = p.statics)
    (width : q.wordWidth = p.wordWidth) :
    HeapSat q h w := by
  refine ⟨by rw [width]; exact sat.geometry,?_,sat.slots,sat.bases,sat.stacks,sat.tickets,sat.featImm⟩
  unfold RawHeap.staticsOk
  rw [statics,width]
  exact sat.statics

end
end LambekSpec
