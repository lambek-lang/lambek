import LambekSpec.Base
import LambekSpec.SimdArith
import LambekSpec.Syntax
import LambekSpec.Verify
import LambekSpec.PackSemantics
import LambekSpec.ConcMemory

/-! Deterministic Solo semantics. Capability transfers and nominal substitution
are static. Only the Cartesian ports have a run-time environment. -/
namespace LambekSpec

structure RawFuncTypes where
  vs : Array (ValTy PoolRef) := #[]
  cs : Array (CapTy PoolRef) := #[]

def RawFuncTypes.valTy (t : RawFuncTypes) (r : VReg) := t.vs[r]?
def RawFuncTypes.capTy (t : RawFuncTypes) (c : CapVar) := t.cs[c]?

abbrev RawProgTypes := Verify.Table RawFuncTypes

namespace RawFuncTypes
open Verify

def appendSlots {α : Type} (src : Array (Option α)) (dst : Array α) :
    Nat → Array α
  | 0 => dst
  | n+1 =>
    let dst := match src[src.size - (n+1)]? with
      | some (some a) => dst.push a
      | _ => dst
    appendSlots src dst n

def record (t : RawFuncTypes) (x : Ctx) : RawFuncTypes :=
  ⟨appendSlots x.vs t.vs (x.vs.size - t.vs.size),
   appendSlots x.cs t.cs (x.cs.size - t.cs.size)⟩

def recordArm (t : RawFuncTypes) (a : Arm) : RawFuncTypes :=
  if a.shared then t else
    ⟨a.vs.foldl (fun v i => v.push i.2) t.vs, a.cs.foldl (fun c i => c.push i.2) t.cs⟩

mutual
def collect (p : Env) (t : RawFuncTypes) (x : Ctx) (e : Expr) :
    Option (RawFuncTypes × Ctx) := do
  let t := t.record x
  match e with
  | .step i next => collect p t (← step p x i) next
  | .call target vs cs ds es σ q next =>
    collect p t (← caller p x target vs cs ds es σ q) next
  | .threadJoin r c vs cs q next =>
    let (.threadHandle h fn σ,y) ← x.take c | none
    guard (y.isV r (.threadId h))
    collect p t (← outputs y (← child p fn) vs cs σ q) next
  | .jp j vs cs q body cont =>
    let tc := if x.names.stackCells.isEmpty then [] else q.cells
    let tp := if x.stackPos.isEmpty then [] else q.pos
    let y ← bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []} vs cs q tc tp
    let (t,y) ← collect p t y body
    let joins := x.joins.put j (ports vs cs q tc tp)
    collect p t (y.unwind {x.toScope with joins} x.undo) cont
  | .loop vs cs w ds es q body =>
    let tc := w.cells.filterMap fun (a,c) => if x.names.stackCells.contains c then some a else none
    let tp := w.pos.filterMap fun (a,e) => if x.stackPos.contains e.baseVar then some a else none
    let target := ports ds es q tc tp
    let y ← complete x target vs cs w
    collect p t (← bindPorts p {y with loop := some target} ds es q tc tp) body
  | .branch cond arms =>
    let (y,specs) ← narrow p x arms.length cond
    collectArms p (specs.foldl recordArm (t.record y)) (← specs.foldlM reserve y) arms specs
  | _ => return (t,x)

def collectArms (p : Env) (t : RawFuncTypes) (x : Ctx) :
    List Expr → List Arm → Option (RawFuncTypes × Ctx)
  | [], [] => some (t,x)
  | e::es, a::as => do
    let (t,y) ← collect p t (← activate x a) e
    collectArms p t (y.unwind x.toScope x.undo) es as
  | _, _ => none
end

def build (p : Env) (f : Func) : Option RawFuncTypes := do
  let s ← f.quant.scope?
  let x ← bindPorts p {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
    f.paramVals f.paramCaps {}
  let (t,y) ← collect p {} (← x.bindC x.cs.size (.stackTop 0 0)) f.body
  guard (t.vs.size == f.numVals && t.cs.size == f.numCaps && y.nextPack == f.numPacks)
  return t
end RawFuncTypes

/-- Replay the binding rules on a verified program, without rechecking terminal edges. -/
def RawProgTypes.build (p : Prog) : Option RawProgTypes := do
  let env ← Verify.index p
  p.funcs.foldlM (fun t f => do return t.put f.id (← RawFuncTypes.build env f)) Verify.Table.nil

/-! ## Recovering slot values from flat memory -/

def containsAddr (a : Nat) (b : AllocBlock) :=
  b.alive && decide (b.baseAddr ≤ a ∧ a < b.baseAddr + b.size)

def resolvePtr (h : RawHeap) (w : UInt64) : Option RawVal := do
  let b ← h.blocks.find? (containsAddr w.toNat)
  return .ptr b.loc (w.toNat - b.baseAddr)

private theorem locatedBlock {xs : List AllocBlock} {l b}
    (get : (RawHeap.mk xs 0 [] []).getBlock l = some b) : b.loc = l ∧ b ∈ xs := by
  induction xs with
  | nil => cases get
  | cons x xs ih =>
    change (if x.loc = l then some x else (RawHeap.mk xs 0 [] []).getBlock l) = _ at get
    split at get
    · cases get; exact ⟨by assumption,.head _⟩
    · exact ⟨(ih get).1,.tail _ (ih get).2⟩

private theorem allBlocks {xs : List AllocBlock} {test : AllocBlock → Bool} {b}
    (ok : xs.all test = true) (mem : b ∈ xs) : test b = true := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ok.1
    · exact ih ok.2 rest

variable {ww : WordWidth}

private theorem findLive {xs : List AllocBlock} {next a b}
    (wf : (RawHeap.mk xs next [] []).wellFormed ww = true)
    (mem : b ∈ xs) (hit : containsAddr a b = true) :
    xs.find? (containsAddr a) = some b := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [hit]
    let apart := fun y : AllocBlock => y.loc != x.loc && (!y.alive || !x.alive ||
      y.baseAddr + y.size ≤ x.baseAddr || x.baseAddr + x.size ≤ y.baseAddr)
    change (decide (x.loc < next) && x.bytes.length == x.size && x.align > 0 &&
      0 < x.baseAddr && x.baseAddr % x.align == 0 && x.baseAddr + x.size < ww.maxAddr &&
      (!x.isStatic || (x.alive && !x.isStack)) && xs.all apart &&
      (RawHeap.mk xs next [] []).wellFormed ww) = true at wf
    obtain ⟨ok,tail⟩ := (Bool.and_eq_true _ _).mp wf
    split
    · rename_i hx
      have sep := allBlocks ((Bool.and_eq_true _ _).mp ok).2 rest
      simp only [containsAddr,Bool.and_eq_true,decide_eq_true_iff] at hit hx
      dsimp only [apart] at sep
      simp only [hit.1,hx.1,Bool.not_true,Bool.false_or,Bool.and_eq_true,
        Bool.or_eq_true,decide_eq_true_iff] at sep
      rcases sep.2 with left | right
      · exact False.elim (Nat.not_lt_of_le (Nat.le_trans left hx.2.1) hit.2.2)
      · exact False.elim (Nat.not_lt_of_le (Nat.le_trans right hit.2.1) hx.2.2)
    · exact ih tail rest

private theorem ptrInverse {h : RawHeap} {l off w} (wf : h.wellFormed ww = true)
    (live : ∀ b, h.getBlock l = some b → b.alive = true)
    (hw : h.ptrWord ww l off = some w) : w.toNat ≠ 0 ∧ resolvePtr h w = some (.ptr l off) := by
  unfold RawHeap.ptrWord at hw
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
      simp only [Bool.and_eq_true,decide_eq_true_iff] at ok
      obtain ⟨loc,mem⟩ := locatedBlock get
      have hit : containsAddr (b.baseAddr + off) b = true :=
        (Bool.and_eq_true _ _).mpr ⟨live b get,decide_eq_true
          ⟨Nat.le_add_right _ _,Nat.add_lt_add_left ok.1.1 _⟩⟩
      constructor
      · rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le ok.2 ww.maxAddr_le_u64)]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le ok.1.2 (Nat.le_add_right _ _))
      unfold resolvePtr
      rw [uint64_toNat_ofNat_lt (Nat.lt_of_lt_of_le ok.2 ww.maxAddr_le_u64),findLive wf mem hit]
      change some (RawVal.ptr b.loc (b.baseAddr + off - b.baseAddr)) = _
      rw [loc,Nat.add_sub_cancel_left]

theorem resolvePtr_ptrWord {h : RawHeap} {l off w} (wf : h.wellFormed ww = true)
    (live : ∀ b, h.getBlock l = some b → b.alive = true)
    (hw : h.ptrWord ww l off = some w) : resolvePtr h w = some (.ptr l off) :=
  (ptrInverse wf live hw).2

def decodeSlot (h : RawHeap) (rep : SlotRep) (w : UInt64) : Option RawVal :=
  match rep with
  | .word nz => if nz && w.toNat == 0 then none else some (.word w)
  | .ptr => resolvePtr h w
  | .optPtr => if w.toNat = 0 then some (.word w) else resolvePtr h w

def decodeSlotBytes (ww : WordWidth) (h : RawHeap) : List SlotRep → List UInt8 → Option (List RawVal)
  | [], bs => if bs.isEmpty then some [] else none
  | r::rs, bs => do
    let v ← decodeSlot h r (← decodeWidth ww.intWidth (bs.take ww.byteWidth))
    return v :: (← decodeSlotBytes ww h rs (bs.drop ww.byteWidth))

private theorem decodeSlot_word {h : RawHeap} {r v w} (wf : h.wellFormed ww = true)
    (live : ∀ l off, v = .ptr l off → ∀ b, h.getBlock l = some b → b.alive = true)
    (enc : h.slotWord ww r v = some w) : decodeSlot h r w = some v := by
  cases r <;> cases v <;> rw [RawHeap.slotWord] at enc <;> try contradiction
  · split at enc
    · contradiction
    · rename_i ok; cases enc; exact ite_eq_right (fun bad => ok (by rw [bad,Bool.true_or]))
  · exact resolvePtr_ptrWord wf (live _ _ rfl) enc
  · split at enc
    · rename_i ok; cases enc; exact ite_eq_left ok
    · contradiction
  · exact (ite_eq_right (ptrInverse wf (live _ _ rfl) enc).1).trans (resolvePtr_ptrWord wf (live _ _ rfl) enc)

theorem decodeSlotBytes_slotBytes {h : RawHeap} {rs vs bs} (wf : h.wellFormed ww = true)
    (live : ∀ l off, RawVal.ptr l off ∈ vs → ∀ b, h.getBlock l = some b → b.alive = true)
    (enc : h.slotBytes ww rs vs = some bs) : decodeSlotBytes ww h rs bs = some vs := by
  induction rs generalizing vs bs with
  | nil => cases vs <;> cases enc; rfl
  | cons r rs ih =>
    cases vs with
    | nil => cases enc
    | cons v vs =>
      rw [RawHeap.slotBytes] at enc
      cases hd : h.slotWord ww r v with
      | none => rw [hd] at enc; cases enc
      | some w =>
        cases ht : h.slotBytes ww rs vs with
        | none => rw [hd,ht] at enc; cases enc
        | some rest =>
          rw [hd,ht] at enc; cases enc
          have len : (encodeWidth ww.intWidth w).length = ww.byteWidth := encodeWidth_length _ _
          have ih' := ih (fun l off hm => live l off (.tail _ hm)) ht
          rw [decodeSlotBytes,List.take_left' len,List.drop_left' len,
            decodeWidth_encodeWidth,WordWidth.trunc64_word (RawHeap.slotWord_bound hd),ih']
          change (do
            let x ← decodeSlot h r w
            return x :: vs) = _
          rw [decodeSlot_word wf (fun l off heq => live l off (heq ▸ .head _)) hd]; rfl

/-! ## State and Cartesian transfers -/

def rawCallFrameOverhead (ww : WordWidth) : Nat := 2 * ww.byteWidth
def rawPaddedStackBytes (bytes align : Nat) : Nat := (bytes + align - 1) / align * align

structure RawFrame where
  funcId : FuncId
  regs : RegEnv
  joins : SortedMap JoinId (List VReg × Expr)
  joinLoops : SortedMap JoinId (Option (List VReg × Expr))
  loopTarget : Option (List VReg × Expr)
  hwStack : List (Loc × Nat)
  outVals : List VReg
  next : Expr

inductive RawStatus where
  | running | halted (vals : List RawVal) | exited (code : UInt64) | trapped | stuck
deriving DecidableEq, Repr

structure RawState where
  heap : RawHeap
  funcId : FuncId
  expr : Expr
  regs : RegEnv := .empty
  joins : SortedMap JoinId (List VReg × Expr) := .empty
  joinLoops : SortedMap JoinId (Option (List VReg × Expr)) := .empty
  loopTarget : Option (List VReg × Expr) := none
  hwStack : List (Loc × Nat) := []
  callStack : List RawFrame := []
  stackUsed : Nat := 0
  nextAddr : PhysAddr
  ioLog : List UInt64 := []
  mmioLog : List MmioEvent := []
  status : RawStatus := .running
  caps : IsaFeat → Bool := fun _ => false

structure RawChoice where
  allocSuccess : Bool := true
  allocAddr : Option PhysAddr := none

abbrev RawMmioOracle := Nat → IntWidth → UInt64 → UInt64
abbrev RawExternOracle := Nat → List RawVal → RawHeap → Option (List RawVal × RawHeap)

inductive RawOutcome where
  | halted (vals : List RawVal) (io : List UInt64) (mmio : List MmioEvent)
  | exited (code : UInt64) (io : List UInt64) (mmio : List MmioEvent)
  | trapped (io : List UInt64) (mmio : List MmioEvent)
  | stuck
deriving DecidableEq, Repr

inductive RawStepResult where
  | ok (st : RawState) | stuck

namespace RawMachine

def bindVals (env : RegEnv) : List VReg → List RawVal → Option RegEnv
  | [], [] => some env
  | d::ds, v::vs => bindVals (env.insert d v) ds vs
  | _, _ => none

def values (s : RawState) (rs : List VReg) := rs.mapM s.regs.find?

def bind (s : RawState) (ds : List VReg) (vs : List RawVal) : Option RawState := do
  return {s with regs := ← bindVals s.regs ds vs}

def put (s : RawState) (d : VReg) (v : RawVal) := {s with regs := s.regs.insert d v}

def word (s : RawState) (r : VReg) : Option UInt64 := do
  let .word w ← s.regs.find? r | none
  return w

def ptr (s : RawState) (r : VReg) : Option (Loc × Nat) := do
  let .ptr l off ← s.regs.find? r | none
  return (l,off)

def addrNat (s : RawState) (r : VReg) : Option Nat := do
  let (l,off) ← ptr s r
  let b ← s.heap.getBlock l
  guard (off ≤ b.size)
  return b.baseAddr + off

def addr (s : RawState) (r : VReg) : Option UInt64 :=
  (addrNat s r).map UInt64.ofNat

def num (n : Nat) := RawVal.word (UInt64.ofNat n)

def evalSimdOp : SimdOp → List RawVal → Option RawVal
  | .bin op sh, [.vec _ x,.vec _ y] => (simdBinOp op sh x y).map (.vec sh)
  | .shift op sh, [.vec _ x,.word n] => (simdShift op sh x n).map (.vec sh)
  | .splat sh, [.word x] => some (.vec sh (simdSplat sh x))
  | .extract sh i, [.vec _ x] => (simdExtractLane sh x i).map .word
  | .insert sh i, [.vec _ x,.word y] => (simdInsertLane sh x i y).map (.vec sh)
  | .bitcast src dst, [.vec _ a] => (simdBitcast src dst a).map (.vec dst)
  | .permute w, [.vec _ a,.vec _ idx] => (simdPermute w a idx).map (.vec ⟨w,.u8⟩)
  | .alignr w i, [.vec _ a,.vec _ b] => (simdAlignr w i a b).map (.vec ⟨w,.u8⟩)
  | .clmul w i, [.vec _ a,.vec _ b] => (simdClmul w i a b).map (.vec ⟨w,.u64⟩)
  | .bitmask sh, [.vec _ a] => (simdBitmask sh a).map .word
  | .widen w l sign hi, [.vec _ a] => (simdWiden w l sign hi a).map (.vec ⟨w,l.nextWidth⟩)
  | .narrow w l sat, [.vec _ a,.vec _ b] => (simdNarrow w l sat a b).map (.vec ⟨w,l.prevWidth⟩)
  | .dot4 w sign, [.vec _ a,.vec _ b] => (simdDot4 w sign a b).map (.vec ⟨w,.u32⟩)
  | .select w, [.vec _ m,.vec _ a,.vec _ b] => (simdSelect w m a b).map (.vec ⟨w,.u8⟩)
  | .hsum sh, [.vec _ x] => (simdHsum sh x).map .word
  | _, _ => none

def evalPure (ww : WordWidth) (t : RawFuncTypes) (s : RawState) : PureOp → List VReg → Option RawVal
  | .const w v, [] => some (.word (w.trunc64 v))
  | .toWord, [x] => (word s x).map .word
  | .unop op, [x] => do return .word (evalUnOp ww op (← word s x))
  | .alu op, [x,y] => do
    let .bits (.int w) ← t.valTy x | none
    return .word (evalAluOp op w (← word s x) (← word s y))
  | .divNz rem signed, [x,y] => do
    let d ← word s y
    guard (d.toNat ≠ 0)
    return .word (evalDivNz ww rem signed (← word s x) d)
  | .ptrAddr, [x] => (addr s x).map .word
  | .select w, [c,a,b] => do
    return .word (evalSelect w (← word s c) (← word s a) (← word s b))
  | .ptrEq, [x,y] => do return num (if (← addr s x).toNat = (← addr s y).toNat then 1 else 0)
  | .simd op _, rs => do evalSimdOp op (← values s rs)
  | _, _ => none

def ghost (s : RawState) : GhostOp → Option RawState
  | .castPosVal d _ r _ | .castMem _ d r .. | .uncastMem d r _ =>
    do return put s d (← s.regs.find? r)
  | .deposit d _ r .. => do
    let (l,o) ← ptr s r
    return put s d (.ptr l o)
  | .alignWeaken d .. | .alignStep d .. => some (put s d .zeroSlot)
  | .promoteAtomic .. | .demoteAtomic .. => none
  | _ => some s

/-! ## Typed byte accesses and stack lifetime -/

def decodeElem (ww : WordWidth) (h : RawHeap) (ty : ElemTy PoolRef) (bs : List UInt8) : Option (List RawVal) :=
  match ty with
  | .bits (.vec sh) _ => do return [.vec sh (← decodeSimdBytes sh bs)]
  | .bits rep _ => if bs.length = rep.byteSize then some [num (decodeBytesNat bs)] else none
  | .pack _ _ reps => decodeSlotBytes ww h reps bs
  | .data .. => none

def encodeElem (ww : WordWidth) (h : RawHeap) : ElemTy PoolRef → List RawVal → Option (List UInt8)
  | .bits (.vec sh) _, [.vec s xs] => if decide (s = sh) && wfVec sh xs then some (encodeSimdBytes sh xs) else none
  | .bits (.int w) _, [.word x] => some (encodeWidth w x)
  | .bits (.float w) _, [.word x] => some (encodeBytesNat w.byteWidth x.toNat)
  | .pack _ _ reps, vs => h.slotBytes ww reps vs
  | _, _ => none

def access (ww : WordWidth) (t : RawFuncTypes) (s : RawState) (r : VReg) (rs : List VReg)
    (write : Bool) : Option RawState := do
  let .ptr ty .. ← t.valTy r | none
  let (l,off) ← ptr s r
  if write then
    let bs ← encodeElem ww s.heap ty (← values s rs)
    guard (0 < bs.length)
    return {s with heap := ← s.heap.writeBytes l off bs}
  let bs ← s.heap.readBytes l off (← ty.byteSize? ww [])
  bind s rs (← decodeElem ww s.heap ty bs)

def allocate (ww : WordWidth) (s : RawState) (a n align : Nat) (stack : Bool) (len r al : VReg) :
    Option RawState := do
  let (l,h) ← s.heap.allocBlock ww a n align stack
  let s := {s with heap := h, nextAddr := max s.nextAddr (a+n)}
  bind s [len,r,al] [num n,.ptr l 0,.zeroSlot]

def push (ww : WordWidth) (s : RawState) (limit : Nat) (c : RawChoice) (n align len r al : Nat) :
    Option RawState := do
  let padded := rawPaddedStackBytes n align
  let a := c.allocAddr.getD (rawPaddedStackBytes s.nextAddr align)
  if s.stackUsed + padded > limit || a+n ≥ ww.maxAddr then
    return {s with status := .trapped}
  let y ← allocate ww s a n align true len r al
  return {y with hwStack := (s.heap.nextLoc,padded)::s.hwStack, stackUsed := s.stackUsed+padded}

def release (s : RawState) (r : VReg) (stack : Bool) : Option RawState := do
  let (l,0) ← ptr s r | none
  let b ← s.heap.getBlock l
  guard (!b.isStatic && b.isStack == stack)
  let h ← s.heap.freeBlock l
  if !stack then return {s with heap := h}
  let (k,n)::rest := s.hwStack | none
  guard (k == l)
  return {s with heap := h, hwStack := rest, stackUsed := s.stackUsed-n}

-- Φ_r changes ownership and the witness list, leaving the payload prefix intact.
def unpack (s : RawState) (slots ds zs : List VReg) : Option RawState := do
  let vs ← values s (slots.take ds.length)
  bind s (ds ++ zs) (vs ++ List.replicate zs.length .zeroSlot)

def field (s : RawState) (l off : Nat) (f : FieldLayout) (d one : VReg) :=
  put (put s d (.ptr l (off+f.off))) one .zeroSlot

def splitIndex (s : RawState) (i n pre one post : Nat) :=
  bind s [pre,one,post] [num i,.zeroSlot,num (n-i-1)]

def memory (p : Prog) (t : RawFuncTypes) (limit : Nat) (c : RawChoice) (s : RawState) :
    MemOp → Option RawState
  | .load r _ _ _ _ ds _ | .take r _ _ _ _ _ ds _ => access p.wordWidth t s r ds false
  | .store r _ _ _ _ vs | .put r _ _ _ _ _ vs _ => access p.wordWidth t s r vs true
  | .putTag tid i r .. => do
    let cl ← p.schema.lookup? tid
    let (d,n) := Verify.discRange p.wordWidth cl.disc i
    if n == 0 then return s
    let (l,off) ← ptr s r
    return {s with heap := ← s.heap.writeBytes l (off+d) (encodeBytesNat n i)}
  | .mkPack pid _ i _ _ tag slots _ rs .. => do
    let pd ← p.packs.lookup? pid
    guard (slots.length == pd.slotCount && rs.length ≤ pd.slotCount)
    let vs ← values s rs
    let y ← bind s slots (vs ++ List.replicate (slots.length-vs.length) (.word 0))
    return match tag with | none => y | some d => put y d (num i)
  | .openPack _ _ _ _ slots _ ds zs _ => unpack s slots ds zs
  | .splitCut a b _ i n => do
    let k ← word s i
    bind s [a,b] [.word k,num ((← word s n).toNat-k.toNat)]
  | .splitIdxPos a b d _ _ i n => do splitIndex s (← word s i).toNat (← word s n).toNat a b d
  | .lenJoin d i j => do return put s d (num ((← word s i).toNat + (← word s j).toNat))
  | .lenBytes d stride i => do return put s d (num ((← word s i).toNat * stride))
  | .oneLen d _ => some (put s d (.word 1))
  | .zeroLen d .. => some (put s d (.word 0))
  | .ptrSplit lo hi stride r n _ => do
    let (l,off) ← ptr s r
    bind s [lo,hi] [.ptr l off,.ptr l (off + stride * (← word s n).toNat)]
  | .ptrJoin d r _ | .mkClosure d _ _ r .. => do return put s d (← s.regs.find? r)
  | .ptrField d one tid i j r _ => do
    let (l,off) ← ptr s r
    let arm ← listGet (← p.schema.lookup? tid).arms i
    return field s l off (← listGet arm.fields j) d one
  | .pushStack n a _ _ _ _ len r al .. => push p.wordWidth s limit c n a len r al
  | .popStack r .. => release s r true
  | .freeCell r .. => release s r false
  | .staticPtr r len _ _ id => do
    let st ← p.lookupStatic? id
    let l ← s.heap.staticLocs.lookup id
    let stride ← st.elemTy.byteSize? p.wordWidth p.schema
    guard (stride > 0)
    bind s [r,len] [.ptr l 0,num (st.bytes.length / stride)]
  | .mkFnPtr d fn _ => do return put s d (num (← s.heap.codeAddrs.lookup fn))

def effect (mmio : RawMmioOracle) (s : RawState) : EffectOp → Option RawState
  | .ioEmit r _ => do return {s with ioLog := s.ioLog ++ [← word s r]}
  | .mmioLoad d w r _ => do
    let a ← word s r
    let v := w.trunc64 (mmio s.mmioLog.length w a)
    return put {s with mmioLog := s.mmioLog ++ [.load w a v]} d (.word v)
  | .mmioStore w r v _ => do
    let a ← word s r
    let x := w.trunc64 (← word s v)
    return {s with mmioLog := s.mmioLog ++ [.store w a x]}
  | _ => none

/-! ## Branch-local evidence -/

def packArm (s : RawState) (tag : Option VReg) (slots : List VReg) : PackDisc → Option Nat
  | .unit => some 0
  | .tag => do return (← word s (← tag)).toNat
  | .nicheZero j => do return if (← word s (← listGet slots j)).toNat == 0 then 0 else 1
  | .nicheNull j => do
    match ← s.regs.find? (← listGet slots j) with
    | .word w => guard (w.toNat == 0); return 0
    | .ptr .. => return 1
    | _ => none

def matchArm (p : Prog) (t : RawFuncTypes) (s : RawState) (tid r : Nat) (specs : MatchArmSpecs) :
    Option (Nat × RawState) := do
  let .ptr (.data k _) owner .. ← t.valTy r | none
  guard (k == tid)
  let cl ← p.schema.lookup? tid
  let (l,off) ← ptr s r
  let (delta,n) := Verify.discRange p.wordWidth cl.disc 0
  let bs ← s.heap.readBytes l (off+delta) n
  let b : AllocBlock := ⟨0,p.wordWidth.byteWidth,bs.length,p.wordWidth.byteWidth,bs.map some,false,false,true⟩
  let image : RawHeap := {blocks := [b], nextLoc := 1}
  let i ← image.discArm p.wordWidth 0 0 (match cl.disc with
    | .unit => .unit
    | .tag _ w => .tag 0 w
    | .nicheZero _ => .nicheZero 0)
  let arm ← listGet cl.arms i
  match owner,specs with
  | .cell _,.cell ss =>
    let _ ← listGet ss i
    return (i,s)
  | .pool ..,.pool arms =>
    let ds ← listGet arms i
    guard (ds.length == arm.fields.length)
    return (i,(ds.zip arm.fields).foldl (fun y ((d,one),f) => field y l off f d one) s)
  | _,_ => none

def binary (s : RawState) (ok : Bool) (d : VReg) (v : RawVal) : Option (Nat × RawState) :=
  some (if ok then (0,put s d v) else (1,s))

def narrow (p : Prog) (t : RawFuncTypes) (c : RawChoice) (s : RawState) :
    NarrowCond → Option (Nat × RawState)
  | .brHasFeat f _ => some (if s.caps f then 0 else 1,s)
  | .brSwitch r n => do return (min (← word s r).toNat n,s)
  | .brNz r d => do
    let w ← word s r
    match ← t.valTy r with
    | .bits (.int _) => binary s (w.toNat != 0) d (.word w)
    | .len .. => binary s (w.toNat != 0) d .zeroSlot
    | _ => none
  | .brLt r n d => do
    let w ← word s r
    binary s (w.toNat < (← word s n).toNat) d (.word w)
  | .brLe r n d => do
    let w ← word s r
    binary s (w.toNat ≤ (← word s n).toNat) d (.word w)
  | .brUnconsLen n _ eq one tail => do
    let k := (← word s n).toNat
    if k == 0 then return (0,put s eq .zeroSlot)
    return (1,← bind s [one,tail] [.zeroSlot,num (k-1)])
  | .brTakeBytes r k _ one tail => do
    let n := (← word s r).toNat
    if k ≤ n then return (0,← bind s [one,tail] [.zeroSlot,num (n-k)])
    return (1,s)
  | .brLtIdx i j n _ _ pre one post rem => do
    let a := (← word s i).toNat
    let b := (← word s j).toNat
    let y ← splitIndex s (min a b) (← word s n).toNat pre one post
    if a == b then return (1,y)
    return (if a < b then 0 else 2,put y rem (num (max a b - min a b - 1)))
  | .brAdj a n b d => do
    let (l,o) ← ptr s a
    let (k,i) ← ptr s b
    binary s (l == k && o + (← word s n).toNat == i) d .zeroSlot
  | .brAligned r a d => do binary s ((← addrNat s r) % a == 0) d .zeroSlot
  | .brDivLen n stride d => do
    let k := (← word s n).toNat
    binary s (k % stride == 0) d (num (k / stride))
  | .brPoolCastPod ty r len d n => do
    let stride ← ty.byteSize? p.wordWidth p.schema
    let align ← ty.align? p.wordWidth p.schema
    let bytes := (← word s len).toNat
    if align == 1 then
      let src ← s.regs.find? r
      if bytes % stride == 0 then return (0,← bind s [d,n] [src,num (bytes / stride)])
      return (1,s)
    if (← addrNat s r) % align != 0 || bytes % stride != 0 then return (1,s)
    return (0,← bind s [d,n] [← s.regs.find? r,num (bytes / stride)])
  | .brAllocCell size ar minA _ _ _ len r al .. => do
    let align := (← word s ar).toNat
    if !c.allocSuccess || !Verify.pow2 align || align < minA then return (1,s)
    let a := c.allocAddr.getD (rawPaddedStackBytes s.nextAddr align)
    let some y := allocate p.wordWidth s a (← word s size).toNat align false len r al | return (1,s)
    return (0,y)
  | .brMatch tid r _ _ specs => matchArm p t s tid r specs
  | .brOpenPack pid _ _ tag slots _ specs => do
    let i ← packArm s tag slots (← p.packs.lookup? pid).disc
    let spec ← listGet specs i
    return (i,← unpack s slots spec.valDsts spec.zeroWitDsts)
  | .brSpawn .. => some (1,s)

/-! ## Structured control -/

def jump (s : RawState) (target : List VReg × Expr) (rs : List VReg) : Option RawState := do
  bind {s with expr := target.2} target.1 (← values s rs)

def codeId (h : RawHeap) (w : UInt64) : Option FuncId :=
  (h.codeAddrs.find? fun entry => entry.2 == w.toNat).map Prod.fst

def enter (p : Prog) (s : RawState) (target : CallTarget) (args : List RawVal) :
    Option RawState := do
  let (fn,vs) ← match target with
    | .direct fn => some (fn,args)
    | .indirect r => do pure (← codeId s.heap (← word s r),args)
    | .closure r => do
      let (l,off) ← ptr s r
      let code ← decodeWidth p.wordWidth.intWidth (← s.heap.readBytes l off p.wordWidth.byteWidth)
      pure (← codeId s.heap code,.ptr l off :: .zeroSlot :: args)
    | .extern _ => none
  let f ← p.lookupFunc? fn
  let regs ← bindVals .empty (f.paramVals.map Prod.fst) vs
  return {s with funcId := fn, expr := f.body, regs, joins := .empty, joinLoops := .empty,
                 loopTarget := none, hwStack := []}

def highWater (h : RawHeap) (start : Nat) :=
  h.blocks.foldl (fun n b => max n (b.baseAddr+b.size)) start

def call (p : Prog) (ext : RawExternOracle) (limit : Nat) (s : RawState) (target : CallTarget)
    (rs ds : List VReg) (next : Expr) : Option RawState := do
  let used := s.stackUsed + rawCallFrameOverhead p.wordWidth
  if used > limit then return {s with status := .trapped}
  if let .extern id := target then
    guard p.hasExtern
    let decl ← p.lookupExtern? id
    if used + decl.stackBytes > limit then return {s with status := .trapped}
    let args ← values s rs
    let (vs,h) ← ext id args s.heap
    bind {s with heap := h, nextAddr := highWater h s.nextAddr, expr := next} ds vs
  else
    let args ← values s rs
    let frame : RawFrame := ⟨s.funcId,s.regs,s.joins,s.joinLoops,s.loopTarget,s.hwStack,ds,next⟩
    enter p {s with callStack := frame::s.callStack, stackUsed := used} target args

def resume (ww : WordWidth) (s : RawState) (vs : List RawVal) : Option RawState := do
  guard s.hwStack.isEmpty
  match s.callStack with
  | [] => return {s with status := .halted vs}
  | f::fs =>
    let regs ← bindVals f.regs f.outVals vs
    return {s with funcId := f.funcId, expr := f.next, regs, joins := f.joins,
                   joinLoops := f.joinLoops, loopTarget := f.loopTarget,
                   hwStack := f.hwStack, callStack := fs,
                   stackUsed := s.stackUsed - rawCallFrameOverhead ww}

def transition (p : Prog) (types : RawProgTypes) (mmio : RawMmioOracle) (ext : RawExternOracle)
    (limit : Nat) (c : RawChoice) (s : RawState) : Option RawState := do
  let t ← types.get s.funcId
  match s.expr with
  | .step i next =>
    let y ← match i with
      | .pure op args d => (evalPure p.wordWidth t s op args).map (put s d)
      | .ghost op => ghost s op
      | .mem op => memory p t limit c s op
      | .effect op => effect mmio s op
    return {y with expr := next}
  | .call target rs _ ds _ _ _ next => call p ext limit s target rs ds next
  | .threadJoin .. => none
  | .jp j vs _ _ body cont =>
    return {s with joins := s.joins.insert j (vs.map Prod.fst,body),
                   joinLoops := s.joinLoops.insert j s.loopTarget, expr := cont}
  | .jmp j rs .. =>
    let loopTarget := (s.joinLoops.find? j).getD none
    jump {s with loopTarget} (← s.joins.find? j) rs
  | .loop rs _ _ vs _ _ body =>
    let target := (vs.map Prod.fst,body)
    jump {s with loopTarget := some target} target rs
  | .contLoop rs .. => jump s (← s.loopTarget) rs
  | .tailCall target rs .. =>
    guard s.hwStack.isEmpty
    enter p s target (← values s rs)
  | .ret rs .. => resume p.wordWidth s (← values s rs)
  | .branch cond arms =>
    let (i,y) ← narrow p t c s cond
    return {y with expr := ← listGet arms i}
  | .exit r _ => return {s with status := .exited (← word s r)}
  | .trap _ => return {s with status := .trapped}

end RawMachine

def initRawState (p : Prog) (args : List RawVal := []) (code : List (FuncId × PhysAddr) := [])
    (start : PhysAddr := 4096) : Option RawState := do
  guard (0 < start)
  let f ← p.lookupFunc? p.main
  let heap ← RawHeap.initStaticHeap p code start
  let regs ← RawMachine.bindVals .empty (f.paramVals.map Prod.fst) args
  return {heap, funcId := f.id, expr := f.body, regs, nextAddr := RawMachine.highWater heap start}

def RawState.outcome? (st : RawState) : Option RawOutcome :=
  match st.status with
  | .running => none
  | .halted vs => some (.halted vs st.ioLog st.mmioLog)
  | .exited code => some (.exited code st.ioLog st.mmioLog)
  | .trapped => some (.trapped st.ioLog st.mmioLog)
  | .stuck => some .stuck

/-- Two sets of completed observations agree in both directions. -/
def RawOutcomesEquiv (left right : RawOutcome → Prop) : Prop := ∀ o, left o ↔ right o

section
variable (p : Prog) (types : RawProgTypes) (mmio : RawMmioOracle) (ext : RawExternOracle)
  (stackSlotBytes : Nat)

def stepRaw (choice : RawChoice) (st : RawState) : RawStepResult :=
  match st.status with
  | .running =>
    match RawMachine.transition p types mmio ext stackSlotBytes choice st with
    | some y => .ok y
    | none => .stuck
  | _ => .ok st

def runRaw (choices : List RawChoice) (st : RawState) : RawState :=
  match choices with
  | [] => st
  | c::cs =>
    match st.status with
    | .running =>
      match stepRaw p types mmio ext stackSlotBytes c st with
      | .ok y => runRaw cs y
      | .stuck => {st with status := .stuck}
    | _ => st

/-- A trace samples the state after every prefix, including the empty prefix.
Terminal states stutter when choices remain. -/
def RawTrace (choices : List RawChoice) (st : RawState) (trace : List RawState)
    (out : Option RawOutcome) : Prop :=
  trace = (List.range (choices.length+1)).map (fun n =>
    runRaw p types mmio ext stackSlotBytes (choices.take n) st) ∧
  out = (runRaw p types mmio ext stackSlotBytes choices st).outcome?

theorem RawDeterminism {choices st xs ys a b}
    (left : RawTrace p types mmio ext stackSlotBytes choices st xs a)
    (right : RawTrace p types mmio ext stackSlotBytes choices st ys b) :
    xs = ys ∧ a = b :=
  ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩

end
end LambekSpec
