import LambekSpec.Base
import LambekSpec.SimdArith
import LambekSpec.RegDep
import LambekSpec.Syntax
import LambekSpec.Verify
import LambekSpec.PackSemantics
import LambekSpec.ConcMemory

/-! Direct small steps on structured ANF. The verifier supplies the static
representations. The dynamic machine threads only values, views and storage. -/
namespace LambekSpec

structure FuncTypes where
  vs : Array (ValTy PoolRef) := #[]
  cs : Array (CapTy PoolRef) := #[]

def FuncTypes.valTy (ft : FuncTypes) (r : VReg) := ft.vs[r]?
def FuncTypes.capTy (ft : FuncTypes) (c : CapVar) := ft.cs[c]?
abbrev ProgTypes := Verify.Table FuncTypes

namespace FuncTypes
open Verify

-- Visit only the new slots, with a structural counter for kernel reduction.
def appendSlots {α : Type} (src : Array (Option α)) (dst : Array α) :
    Nat → Array α
  | 0 => dst
  | n+1 =>
    let dst := match src[src.size - (n+1)]? with
      | some (some a) => dst.push a
      | _ => dst
    appendSlots src dst n

-- Save each new suffix before any capability consumption. Arm reservations
-- are filled directly from their specifications, once per shared port.
def record (t : FuncTypes) (x : Ctx) : FuncTypes :=
  ⟨appendSlots x.vs t.vs (x.vs.size - t.vs.size),
   appendSlots x.cs t.cs (x.cs.size - t.cs.size)⟩

def recordArm (t : FuncTypes) (a : Arm) : FuncTypes :=
  if a.shared then t else
    ⟨a.vs.foldl (fun v i => v.push i.2) t.vs, a.cs.foldl (fun c i => c.push i.2) t.cs⟩

mutual
def collect (p : Env) (t : FuncTypes) (x : Ctx) (e : Expr) :
    Option (FuncTypes × Ctx) := do
  let t := t.record x
  match e with
  | .step i next => collect p t (← step p x i) next
  | .call k vs cs ds es σ q next => collect p t (← caller p x k vs cs ds es σ q) next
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

def collectArms (p : Env) (t : FuncTypes) (x : Ctx) :
    List Expr → List Arm → Option (FuncTypes × Ctx)
  | [], [] => some (t,x)
  | e::es, a::rest => do
    let (t,y) ← collect p t (← activate x a) e
    collectArms p t (y.unwind x.toScope x.undo) es rest
  | _, _ => none
end

def build (p : Env) (f : Func) : Option FuncTypes := do
  let s ← f.quant.scope?
  let x ← bindPorts p {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
    f.paramVals f.paramCaps {}
  let (t,y) ← collect p {} (← x.bindC x.cs.size (.stackTop 0 0)) f.body
  guard (t.vs.size == f.numVals && t.cs.size == f.numCaps && y.nextPack == f.numPacks)
  return t
end FuncTypes

/-- Replay binding on verified input. Terminal edges introduce no registers. -/
def collectProgTypes (p : Prog) : Option ProgTypes := do
  let env ← Verify.index p
  p.funcs.foldlM (fun t f => do return t.put f.id (← FuncTypes.build env f)) Verify.Table.nil

def callFrameOverhead (ww : WordWidth) : Nat := 2 * ww.byteWidth
def paddedStackBytes (bytes align : Nat) := (bytes + align - 1) / align * align

namespace Prog
inductive Feature where
  | threads | atomics | io | mmio | addr

def detects : Feature → Expr → Bool
  | .threads, .threadJoin .. | .threads, .branch (.brSpawn ..) _ => true
  | .atomics, .step (.ghost (.promoteAtomic ..)) _
  | .atomics, .step (.ghost (.demoteAtomic ..)) _ => true
  | .atomics, .step (.effect op) _ => match op with
    | .atomicLoad .. | .atomicStore .. | .atomicRmw .. | .atomicCas ..
    | .fence .. | .atomicWaitEq .. | .cpuRelax .. => true
    | _ => false
  | .io, .step (.effect (.ioEmit ..)) _ => true
  | .mmio, .step (.effect (.mmioLoad ..)) _ | .mmio, .step (.effect (.mmioStore ..)) _ => true
  | .addr, .step (.pure .ptrAddr ..) _ | .addr, .step (.pure .ptrEq ..) _
  | .addr, .branch (.brAligned ..) _ | .addr, .branch (.brAdj ..) _ => true
  | .addr, .branch (.brPoolCastPod ty ..) _ => !ty.isAlign1
  | _, _ => false

mutual
def uses (k : Feature) (e : Expr) : Bool :=
  detects k e || match e with
    | .step _ n | .call _ _ _ _ _ _ _ n | .threadJoin _ _ _ _ _ n | .loop _ _ _ _ _ _ n => uses k n
    | .jp _ _ _ _ b n => uses k b || uses k n
    | .branch _ es => usesArms k es
    | _ => false
def usesArms (k : Feature) : List Expr → Bool
  | [] => false
  | e::es => uses k e || usesArms k es
end

def usesThreads (p : Prog) := p.funcs.any fun f => uses .threads f.body
def usesAtomics (p : Prog) := p.funcs.any fun f => uses .atomics f.body
def usesIo (p : Prog) := p.funcs.any fun f => uses .io f.body
def usesMmio (p : Prog) := p.funcs.any fun f => uses .mmio f.body
def usesAddrObs (p : Prog) := p.funcs.any fun f => uses .addr f.body

-- Ports can permute the stack capabilities. Restore LIFO order by depth.
def frames (cs : CapPorts) : List Nat :=
  let fs := cs.foldl (fun m c => match c.2 with
    | .stackFrame _ _ _ d n .. => m.insert d n
    | _ => m) (SortedMap.empty : SortedMap Nat Nat)
  fs.entries.foldl (fun ns x => x.2 :: ns) []

def callee (p : Prog) (bounds : Verify.Table Nat) : CallTarget → Option Nat
  | .direct k => bounds.get k
  | .extern k => (p.lookupExtern? k).map ExternDecl.stackBytes
  | _ => none

mutual
def peak (p : Prog) (b : Verify.Table Nat) (stk : List Nat) (e : Expr) : Option Nat := do
  let cur := stk.sum
  match e with
  | .step (.mem (.pushStack n a ..)) next => peak p b (paddedStackBytes n a :: stk) next
  | .step (.mem (.popStack ..)) next =>
    let _::rest := stk | none
    return max cur (← peak p b rest next)
  | .step _ next | .threadJoin _ _ _ _ _ next => peak p b stk next
  | .call k _ _ _ _ _ _ next =>
    return max (cur + callFrameOverhead p.wordWidth + (← callee p b k)) (← peak p b stk next)
  | .tailCall k .. => return max cur (← callee p b k)
  | .jp _ _ cs _ body next => return max (← peak p b (frames cs) body) (← peak p b stk next)
  | .loop _ _ _ _ cs _ body => return max cur (← peak p b (frames cs) body)
  | .branch _ es => peakArms p b stk es
  | _ => return cur
def peakArms (p : Prog) (b : Verify.Table Nat) (stk : List Nat) : List Expr → Option Nat
  | [] => some stk.sum
  | e::es => do return max (← peak p b stk e) (← peakArms p b stk es)
end

/-- Each round resolves another call depth, ignoring spawn edges. Unresolved
cycles and indirect or closure calls conservatively have no finite certificate. -/
def bounds (p : Prog) : Verify.Table Nat :=
  (List.range p.funcs.length).foldl (fun b _ => p.funcs.foldl (fun acc f =>
    if (acc.get f.id).isSome then acc else
      match peak p acc [] f.body with
      | some n => acc.put f.id n
      | none => acc) b) Verify.Table.nil

def funcStackBytes (p : Prog) (fid : FuncId) : Option Nat := p.bounds.get fid

def noTrapAt (stackSlotBytes : Nat) (p : Prog) : Bool := Option.isSome do
  guard (!p.hasTau)
  let env ← Verify.index p
  guard (Verify.acyclic (← p.funcs.mapM (Verify.checkFunc env)))
  let b := p.bounds
  guard (p.funcs.all fun f => (b.get f.id).any (· < stackSlotBytes))
end Prog

abbrev JoinTarget := List VReg × Expr

structure ConcFrame where
  funcId : FuncId
  frameId : Nat
  regs : RegEnv
  savedAcq : View
  savedDeps : RegDep savedAcq
  joins : SortedMap JoinId JoinTarget
  joinLoops : SortedMap JoinId (Option JoinTarget)
  loopTarget : Option JoinTarget
  hwStack : List (Loc × Nat)
  outVals : List VReg
  next : Expr

structure ThreadState where
  tid : Nat
  funcId : FuncId
  frameId : Nat := 0
  nextFrameId : Nat := 1
  expr : Expr
  regs : RegEnv := .empty
  joins : SortedMap JoinId JoinTarget := .empty
  -- A jump out of an inner loop resumes the loop enclosing the declaration.
  joinLoops : SortedMap JoinId (Option JoinTarget) := .empty
  loopTarget : Option JoinTarget := none
  hwStack : List (Loc × Nat) := []
  callStack : List ConcFrame := []
  stackUsed : Nat := 0
  curView : View := .empty
  acqView : View := .empty
  deps : RegDep acqView := .empty
  relView : View := .empty
  /-- Only stamps written by this thread, independent of address and read dependencies. -/
  storeView : View := .empty
  storeBound : storeView.le curView := by exact View.bot _
  completed : Option (List RawVal) := none
  joined : Bool := false

inductive ConcStatus where
  | running | halted (vals : List RawVal) | exited (code : UInt64) | trapped | stuck
deriving DecidableEq, Repr

structure ConcState where
  heap : ViewHeap
  threads : SortedMap Nat ThreadState
  nextTid : Nat := 1
  nextAddr : PhysAddr
  status : ConcStatus := .running
  caps : IsaFeat → Bool := fun _ => false

abbrev MmioOracle := Nat → IntWidth → UInt64 → UInt64
abbrev ExternOracle := Nat → List RawVal → ViewHeap → Option (List RawVal × ViewHeap)

structure SchedChoice where
  tid : Nat := 0
  pickTs : Nat := 0
  spuriousFail : Bool := false
  allocSuccess : Bool := true
  allocAddr : Option PhysAddr := none
  spawnSuccess : Bool := true
deriving DecidableEq, Repr

inductive ConcAction where
  | pure | ghost
  | ordLoad (l off n : Nat)
  | ordStore (l off n ts : Nat)
  | alloc (l addr size : Nat) (isStack : Bool)
  | free (l : Loc) (isStack : Bool)
  | promoteAtomic (l off n pid ts : Nat)
  | demoteAtomic (l off n : Nat)
  | atomicLoad (l off n : Nat) (ord : SyncOrder) (ts : Nat)
  | atomicStore (l off n : Nat) (ord : SyncOrder) (ts : Nat)
  | atomicRmw (l off n : Nat) (ord : SyncOrder) (readTs writeTs : Nat)
  | atomicCas (l off n : Nat) (succOrd failOrd : SyncOrder) (ok : Bool) (readTs writeTs : Nat)
  | fence (kind : FenceKind)
  | spawn (childTid : Nat) | join (childTid : Nat)
  | io (val : UInt64) | mmio (ev : MmioEvent)
  | call | ret | branch (armIdx : Nat) | exit (code : UInt64)
  | trap | stackOverflow | extern (id : Nat)
deriving DecidableEq, Repr

structure ConcEvent where
  tid : Nat
  action : ConcAction
deriving DecidableEq, Repr

inductive ConcOutcome where
  | halted (vals : List RawVal) (io : List UInt64) (mmio : List MmioEvent)
  | exited (code : UInt64) (io : List UInt64) (mmio : List MmioEvent)
  | trapped (io : List UInt64) (mmio : List MmioEvent)
  | stuck
deriving DecidableEq, Repr

def OutcomesEquiv (left right : ConcOutcome → Prop) : Prop := ∀ o, left o ↔ right o

def ConcState.outcome (s : ConcState) : Option ConcOutcome :=
  let io := s.heap.ioLog.map Prod.snd
  let mmio := s.heap.mmioLog.map Prod.snd
  match s.status with
  | .running => none
  | .halted vs => some (.halted vs io mmio)
  | .exited code => some (.exited code io mmio)
  | .trapped => some (.trapped io mmio)
  | .stuck => some .stuck

inductive StepResult where
  | ok (st : ConcState) (ev : ConcEvent)
  | stuck

def Clean (r : StepResult) : Prop := ∃ st ev, r = .ok st ev ∧ st.status ≠ .stuck

namespace ThreadState
variable (t : ThreadState)

def effView (r : VReg) : View := t.curView.join (t.deps.get r)

def acquire (v : View) : ThreadState :=
  {t with acqView := t.acqView.join v, deps := t.deps.grow (View.left _ _)}

def advance (v : View) : ThreadState :=
  {t.acquire v with curView := t.curView.join v, storeBound := View.trans t.storeBound (View.left _ _)}

/-- A write advances the two ordinary frontiers and the write-only one.
Address dependencies belong to the access, never to its independent successors. -/
def wrote (stamp : View) : ThreadState :=
  {t with
    acqView := t.acqView.join stamp
    deps := t.deps.grow (View.left _ _)
    curView := t.curView.join stamp
    storeView := t.storeView.join stamp
    storeBound := View.lub (View.trans t.storeBound (View.left _ _)) (View.right _ _)}

def word (r : VReg) : Option UInt64 := do
  let .word x ← t.regs.find? r | none
  return x

def nat (r : VReg) := (t.word r).map UInt64.toNat

def ptr (r : VReg) : Option (Loc × Nat) := do
  let .ptr l o ← t.regs.find? r | none
  return (l,o)

def set (r : VReg) (v : RawVal) : ThreadState :=
  {t with regs := t.regs.insert r v, deps := t.deps.erase r}

def number (r n : Nat) := t.set r (.word (UInt64.ofNat n))

def derived (r : VReg) (v : RawVal) (args : List VReg) : ThreadState :=
  {t with regs := t.regs.insert r v,
          deps := t.deps.set r (t.deps.joinDeps args) (t.deps.joinDeps_bound args)}

def bindVals (ds : List VReg) (vs : List RawVal) : Option ThreadState := do
  guard (ds.length == vs.length)
  return (ds.zip vs).foldl (fun u (d,v) => u.set d v) t

/-- All sources are read from the incoming register file, including on swaps. -/
def moves (ds rs : List VReg) : Option ThreadState := do
  guard (ds.length == rs.length)
  let pairs := ds.zip rs
  let regs ← pairs.foldlM (fun env (d,r) => do return env.insert d (← t.regs.find? r)) t.regs
  let deps := pairs.foldl (fun a (d,r) => a.set d (t.deps.get r) (t.deps.get_le r)) t.deps
  return {t with regs, deps}

def unpack (rs ds zs : List VReg) : Option ThreadState := do
  let u ← t.moves ds (rs.take ds.length)
  return zs.foldl (fun a z => a.set z .zeroSlot) u

def splitIndex (pre one post i n : Nat) : ThreadState :=
  ((t.number pre i).set one .zeroSlot).number post (n-i-1)

def field (l o ptr dst one : Nat) (f : FieldLayout) : ThreadState :=
  (t.derived dst (.ptr l (o+f.off)) [ptr]).set one .zeroSlot
end ThreadState

namespace Conc

def resolvePtr (h : RawHeap) (w : UInt64) : Option RawVal := do
  let [b] := h.blocks.filter fun b =>
    b.alive && b.baseAddr ≤ w.toNat && w.toNat < b.baseAddr + b.size | none
  return .ptr b.loc (w.toNat - b.baseAddr)

def decodeSlotBytes (ww : WordWidth) (h : RawHeap) : List SlotRep → List UInt8 → Option (List RawVal)
  | [], [] => some []
  | [], _ => none
  | rep::rs, bs => do
    let x ← decodeWidth ww.intWidth (bs.take ww.byteWidth)
    let v ← match rep with
      | .word nz => if nz && x.toNat == 0 then none else some (RawVal.word x)
      | .ptr => resolvePtr h x
      | .optPtr => if x.toNat == 0 then some (.word 0) else resolvePtr h x
    return v :: (← decodeSlotBytes ww h rs (bs.drop ww.byteWidth))

def decode (ww : WordWidth) (h : RawHeap) (ty : Verify.E) (bs : List UInt8) : Option (List RawVal) := do
  match ty with
  | .bits (.vec sh) _ => return [.vec sh (← decodeSimdBytes sh bs)]
  | .bits rep _ =>
    guard (bs.length == rep.byteSize)
    return [.word (UInt64.ofNat (decodeBytesNat bs))]
  | .pack _ _ rs => decodeSlotBytes ww h rs bs
  | .data .. => none

def encode (ww : WordWidth) (h : RawHeap) : Verify.E → List RawVal → Option (List UInt8)
  | .bits (.vec sh) _, [.vec s xs] => do
    guard (decide (s = sh) && wfVec sh xs)
    return encodeSimdBytes sh xs
  | .bits (.int w) _, [.word x] => some (encodeWidth w x)
  | .bits (.float w) _, [.word x] => some (encodeBytesNat w.byteWidth x.toNat)
  | .pack _ _ rs, vs => h.slotBytes ww rs vs
  | _, _ => none

def evalSimdOp : SimdOp → List RawVal → Option RawVal
  | .bin op sh, [.vec _ a,.vec _ b] => (simdBinOp op sh a b).map (.vec sh)
  | .shift op sh, [.vec _ a,.word n] => (simdShift op sh a n).map (.vec sh)
  | .splat sh, [.word x] => some (.vec sh (simdSplat sh x))
  | .extract sh i, [.vec _ a] => (simdExtractLane sh a i).map .word
  | .insert sh i, [.vec _ a,.word x] => (simdInsertLane sh a i x).map (.vec sh)
  | .bitcast src dst, [.vec _ a] => (simdBitcast src dst a).map (.vec dst)
  | .permute w, [.vec _ a,.vec _ idx] => (simdPermute w a idx).map (.vec ⟨w,.u8⟩)
  | .alignr w i, [.vec _ a,.vec _ b] => (simdAlignr w i a b).map (.vec ⟨w,.u8⟩)
  | .clmul w i, [.vec _ a,.vec _ b] => (simdClmul w i a b).map (.vec ⟨w,.u64⟩)
  | .bitmask sh, [.vec _ a] => (simdBitmask sh a).map .word
  | .widen w l sign hi, [.vec _ a] => (simdWiden w l sign hi a).map (.vec ⟨w,l.nextWidth⟩)
  | .narrow w l sat, [.vec _ a,.vec _ b] => (simdNarrow w l sat a b).map (.vec ⟨w,l.prevWidth⟩)
  | .dot4 w sign, [.vec _ a,.vec _ b] => (simdDot4 w sign a b).map (.vec ⟨w,.u32⟩)
  | .select w, [.vec _ m,.vec _ a,.vec _ b] => (simdSelect w m a b).map (.vec ⟨w,.u8⟩)
  | .hsum sh, [.vec _ a] => (simdHsum sh a).map .word
  | _, _ => none

def evalPure (ww : WordWidth) (ft : FuncTypes) (h : RawHeap) (t : ThreadState) (args : List VReg) :
    PureOp → Option RawVal
  | .const w x => do guard args.isEmpty; return .word (w.trunc64 x)
  | .simd op _ => do evalSimdOp op (← args.mapM t.regs.find?)
  | op => do
    match op, args with
    | .toWord, [a] => return .word (← t.word a)
    | .unop u, [a] => return .word (evalUnOp ww u (← t.word a))
    | .alu u, [a,b] =>
      let .bits (.int w) ← ft.valTy a | none
      return .word (evalAluOp u w (← t.word a) (← t.word b))
    | .divNz rem sign, [a,b] =>
      let y ← t.word b
      guard (y.toNat != 0)
      return .word (evalDivNz ww rem sign (← t.word a) y)
    | .ptrAddr, [a] =>
      let (l,o) ← t.ptr a
      let b ← h.getBlock l
      guard (o ≤ b.size)
      return .word (UInt64.ofNat (b.baseAddr + o))
    | .select w, [c,a,b] => do
      return .word (evalSelect w (← t.word c) (← t.word a) (← t.word b))
    | .ptrEq, [a,b] =>
      let (l,o) ← t.ptr a
      let (k,i) ← t.ptr b
      let ba ← h.getBlock l
      let bb ← h.getBlock k
      guard (o ≤ ba.size && i ≤ bb.size)
      return .word (if (UInt64.ofNat (ba.baseAddr + o)).toNat == (UInt64.ofNat (bb.baseAddr + i)).toNat then 1 else 0)
    | _, _ => none

abbrev Change := ConcState × ThreadState × ConcAction

def overflow (s : ConcState) (t : ThreadState) : Change :=
  ({s with status := .trapped},t,.stackOverflow)

def address (h : RawHeap) (t : ThreadState) (r : VReg) : Option Nat := do
  let (l,o) ← t.ptr r
  let b ← h.getBlock l
  guard (o ≤ b.size)
  return b.baseAddr + o

def ghost (ww : WordWidth) (ft : FuncTypes) (s : ConcState) (t : ThreadState) : GhostOp → Option Change
  | .castPosVal d _ r _ | .castMem _ d r .. | .uncastMem d r _ => do
    return (s,← t.moves [d] [r],.ghost)
  | .deposit d _ r .. => do
    let _ ← t.ptr r
    return (s,← t.moves [d] [r],.ghost)
  | .alignWeaken d .. | .alignStep d .. => some (s,t.set d .zeroSlot,.ghost)
  | .promoteAtomic r _ _ _ dst => do
    let .atomic ty .. ← ft.capTy dst | none
    let n := (ty.byteWidth ww)
    let (l,o) ← t.ptr r
    guard ((← address s.heap.raw t r) % n == 0)
    if pos : 0 < n then
      let (h,m,pid) ← s.heap.promoteAtomic t.tid l o n t.curView pos
      return ({s with heap := h},t.wrote m.stamp,.promoteAtomic l o n pid m.ts)
    else none
  | .demoteAtomic r _ src .. => do
    let .atomic ty .. ← ft.capTy src | none
    let (l,o) ← t.ptr r
    let h ← s.heap.demoteAtomic l o (ty.byteWidth ww)
    return ({s with heap := h},t,.demoteAtomic l o (ty.byteWidth ww))
  | _ => some (s,t,.ghost)

def attach (t : ThreadState) (d : VReg) (v : View) : ThreadState :=
  {t.acquire v with deps := (t.deps.grow (View.left _ v)).set d v (View.right _ _)}

def load (ww : WordWidth) (ft : FuncTypes) (s : ConcState) (t : ThreadState) (r : VReg) (ds : List VReg) :
    Option Change := do
  let .ptr ty .. ← ft.valTy r | none
  let (l,o) ← t.ptr r
  let n ← ty.byteSize? ww []
  let h := s.heap
  let bs ← h.readBytesAtView (t.effView r) l o n
  let vs ← decode ww h.raw ty bs
  let u ← t.bindVals ds vs
  let u := ds.zipIdx.foldl (fun a (d,i) =>
    let off := slotByteOff ww o i
    let init := (h.sliceInit.find? (l,off)).getD .empty
    let origin := ((h.fieldOrigins.lookupSlot ww l o i).map SlotOrigin.originView).getD .empty
    attach a d (((t.deps.get r).join init).join origin)) u
  return (s,u,.ordLoad l o n)

def store (s : ConcState) (t : ThreadState) (r delta : Nat) (bs : List UInt8) :
    Option Change := do
  let (l,base) ← t.ptr r
  let o := base + delta
  let (h,m) ← s.heap.writeOrdinary? t.tid l o bs
  let h := {h with fieldOrigins := h.fieldOrigins.eraseRange l o bs.length}
  return ({s with heap := h},t.wrote m.stamp,.ordStore l o bs.length m.ts)

def allocate (ww : WordWidth) (s : ConcState) (t : ThreadState) (addr n a len ptr al : Nat) (stack : Bool) :
    Option Change := do
  let (l,h) ← s.heap.allocBlock ww addr n a stack
  let u := ((t.number len n).set ptr (.ptr l 0)).set al .zeroSlot
  let padded := paddedStackBytes n a
  let u := if stack then {u with hwStack := (l,padded)::u.hwStack, stackUsed := u.stackUsed+padded} else u
  return ({s with heap := h, nextAddr := max s.nextAddr (addr+n)},u,.alloc l addr n stack)

def free (s : ConcState) (t : ThreadState) (r : VReg) (stack : Bool) : Option Change := do
  let (l,0) ← t.ptr r | none
  let b ← s.heap.raw.getBlock l
  guard (!b.isStatic && b.isStack == stack)
  let h ← s.heap.freeBlock l
  if !stack then return ({s with heap := h},t,.free l false)
  let (k,n)::rest := t.hwStack | none
  guard (k == l)
  return ({s with heap := h},{t with hwStack := rest, stackUsed := t.stackUsed-n},.free l true)

def memory (p : Prog) (ft : FuncTypes) (limit : Nat) (c : SchedChoice) (s : ConcState)
    (t : ThreadState) (op : MemOp) : Option Change := do
  match op with
  | .load r _ _ _ _ ds _ | .take r _ _ _ _ _ ds _ => load p.wordWidth ft s t r ds
  | .store r _ _ _ _ vs | .put r _ _ _ _ _ vs _ =>
    let .ptr ty .. ← ft.valTy r | none
    store s t r 0 (← encode p.wordWidth s.heap.raw ty (← vs.mapM t.regs.find?))
  | .putTag tid i r .. =>
    let (delta,n) := Verify.discRange p.wordWidth (← p.schema.lookup? tid).disc i
    if n == 0 then return (s,t,.ghost)
    store s t r delta (encodeBytesNat n i)
  | .mkPack pid _ i _ _ tag slots _ vs .. =>
    let pd ← p.packs.lookup? pid
    guard (slots.length == pd.slotCount && vs.length ≤ pd.slotCount)
    let u ← t.moves (slots.take vs.length) vs
    let u := (slots.drop vs.length).foldl (fun a d => a.set d (.word 0)) u
    return (s,tag.elim u (fun d => u.number d i),.pure)
  | .openPack _ _ _ _ rs _ ds zs _ => return (s,← t.unpack rs ds zs,.pure)
  | .splitCut a b _ i n =>
    let k ← t.nat i
    return (s,(t.number a k).number b ((← t.nat n)-k),.pure)
  | .splitIdxPos a b d _ _ i n => return (s,t.splitIndex a b d (← t.nat i) (← t.nat n),.pure)
  | .lenJoin d i j => return (s,t.number d ((← t.nat i)+(← t.nat j)),.pure)
  | .lenBytes d stride i => return (s,t.number d (stride*(← t.nat i)),.pure)
  | .oneLen d _ => return (s,t.number d 1,.pure)
  | .zeroLen d .. => return (s,t.number d 0,.pure)
  | .ptrSplit a b stride r n _ =>
    let (l,o) ← t.ptr r
    let u ← t.moves [a] [r]
    return (s,u.derived b (.ptr l (o+stride*(← t.nat n))) [r,n],.pure)
  | .ptrJoin d a _ | .mkClosure d _ _ a .. => return (s,← t.moves [d] [a],.pure)
  | .ptrField d one tid i j r _ =>
    let (l,o) ← t.ptr r
    let arm ← listGet (← p.schema.lookup? tid).arms i
    return (s,t.field l o r d one (← listGet arm.fields j),.pure)
  | .pushStack n a _ _ _ _ len r al .. =>
    let addr := c.allocAddr.getD (paddedStackBytes s.nextAddr a)
    if t.stackUsed + paddedStackBytes n a > limit || addr+n ≥ p.wordWidth.maxAddr then
      return overflow s t
    allocate p.wordWidth s t addr n a len r al true
  | .popStack r .. => free s t r true
  | .freeCell r .. => free s t r false
  | .staticPtr r len _ _ sid =>
    let st ← p.lookupStatic? sid
    let l ← s.heap.raw.staticLocs.lookup sid
    let stride ← st.elemTy.byteSize? p.wordWidth p.schema
    guard (stride > 0)
    return (s,(t.set r (.ptr l 0)).number len (st.bytes.length / stride),.pure)
  | .mkFnPtr d fn _ => return (s,t.number d (← s.heap.raw.codeAddrs.lookup fn),.pure)

/-! Atomic observations always advance the object frontier. Only a gaining
order imports the message's release view into the current view. -/
def atomSlots (ft : FuncTypes) (r : VReg) (ty : AtomicTy PoolRef) : Option (List SlotRep) := do
  let .ptr (.pack pid ps [rep]) .. ← ft.valTy r | none
  guard (ty = .ptr pid ps)
  return [rep]

def atomRead (ww : WordWidth) (ft : FuncTypes) (h : RawHeap) (r : VReg) (ty : AtomicTy PoolRef)
    (bs : List UInt8) : Option (List RawVal) := do
  match ty with
  | .scalar w => return [.word (← decodeWidth w bs)]
  | .pair128 _ =>
    let lo ← decodeWidth .u64 (bs.take 8)
    let hi ← decodeWidth .u64 (bs.drop 8)
    return [.word lo, .word hi]
  | .ptr .. => decodeSlotBytes ww h (← atomSlots ft r ty) bs

def atomBytes (ww : WordWidth) (ft : FuncTypes) (h : RawHeap) (r : VReg) (ty : AtomicTy PoolRef)
    (vs : List RawVal) : Option (List UInt8) := do
  match ty with
  | .scalar w =>
    let [.word x] := vs | none
    return encodeWidth w x
  | .pair128 _ =>
    let [.word lo, .word hi] := vs | none
    return encodeWidth .u64 lo ++ encodeWidth .u64 hi
  | .ptr .. => h.slotBytes ww (← atomSlots ft r ty) vs

def pick (h : ViewHeap) (t : ThreadState) (r n ts : Nat) (ord : SyncOrder) : Option MemMsg := do
  let (l,o) ← t.ptr r
  let ph ← h.phases.lookupObject l o n
  let eligible := h.eligibleAtomicMsg (t.effView r) l o n ph.phaseId (decide (ord = .seqCst))
  if ts == 0 then h.msgs.find? eligible
  else
    let m ← h.findAtomicMsg l o n ph.phaseId ts
    guard (eligible m)
    return m

def observe (s : ConcState) (t : ThreadState) (_r : VReg) (ord : SyncOrder) (m : MemMsg)
    (ds : List VReg) (vs : List RawVal) : Option (ConcState × ThreadState) := do
  let u := t.advance m.stamp
  let u ← u.bindVals ds vs
  match ord with
  | .relaxed | .release => return (s,ds.foldl (fun a d => attach a d m.relView) (u.acquire m.relView))
  | .acquire | .acqRel => return (s,u.advance m.relView)
  | .seqCst =>
    let h := s.heap
    let u := u.advance (m.relView.join h.scFenceView)
    -- An SC read constrains subsequent SC reads of this object. Only a
    -- fence publishes the reader's entire current view.
    let h := {h with scLoc := h.scLoc.join m.stamp}
    return ({s with heap := h},u)

def publish (s : ConcState) (t : ThreadState) (r : VReg) (ord : SyncOrder) (bs : List UInt8) :
    Option (ConcState × ThreadState × MemMsg) := do
  let (l,o) ← t.ptr r
  let ph ← s.heap.phases.lookupObject l o bs.length
  let sc := decide (ord = .seqCst)
  let u := if sc then t.advance s.heap.scFenceView else t
  let rel := match ord with
    | .release | .acqRel | .seqCst => u.curView.join u.relView
    | _ => u.relView
  if pos : 0 < bs.length then
    let (h,m) ← s.heap.writeAtomic t.tid l o bs pos ph.phaseId rel sc
    return ({s with heap := h},u.wrote m.stamp,m)
  else none

def cas (ww : WordWidth) (ft : FuncTypes) (c : SchedChoice) (s : ConcState) (t : ThreadState)
    (ty : AtomicTy PoolRef) (weak : Bool) (succ fail : SyncOrder) (r : VReg)
    (exp des ds : List VReg) (ok : VReg) : Option Change := do
  let (l,o) ← t.ptr r
  let n := (ty.byteWidth ww)
  let m ← pick s.heap t r n c.pickTs .relaxed
  let old ← atomRead ww ft s.heap.raw r ty m.bytes
  let wins := decide (old = (← exp.mapM t.regs.find?)) && !(weak && c.spuriousFail)
  let ord := if wins then succ else fail
  guard (s.heap.eligibleAtomicMsg (t.effView r) l o n m.phaseId (decide (ord = .seqCst)) m)
  let (s,u) ← observe s t r ord m ds old
  if !wins then return (s,u.number ok 0,.atomicCas l o n succ fail false m.ts 0)
  guard (m.ts == s.heap.maxTsRange l o n)
  let bs ← atomBytes ww ft s.heap.raw r ty (← des.mapM t.regs.find?)
  let (s,u,w) ← publish s u r succ bs
  return (s,u.number ok 1,.atomicCas l o n succ fail true m.ts w.ts)

def barrier (s : ConcState) (t : ThreadState) (kind : FenceKind) : ConcState × ThreadState :=
  let u := if Verify.gaining kind then t.advance t.acqView else t
  match kind with
  | .mem .seqCst _ =>
    let u := u.advance s.heap.scFenceView
    ({s with heap := {s.heap with scFenceView := u.curView}},{u with relView := u.curView})
  | .globalExpedited =>
    let live := s.threads.entries.filter fun x => x.2.completed.isNone
    let v := live.foldl (fun a x => a.join x.2.curView) u.curView
    let threads := live.foldl (fun ts (k,b) => ts.insert k (b.acquire u.curView)) s.threads
    let u := u.advance v
    ({s with threads},{u with relView := u.curView})
  | .mem .storeStore _ => (s,{u with relView := u.relView.join u.storeView})
  | .mem .release _ | .mem .acqRel _ => (s,{u with relView := u.curView})
  | _ => (s,u)

def effect (ww : WordWidth) (ft : FuncTypes) (mmio : MmioOracle) (c : SchedChoice) (s : ConcState)
    (t : ThreadState) (op : EffectOp) : Option Change := do
  let h := s.heap
  match op with
  | .ioEmit r _ =>
    let v ← t.word r
    return ({s with heap := h.appendIo t.tid v},t,.io v)
  | .mmioLoad d w r _ =>
    let a ← t.word r
    let v := w.trunc64 (mmio h.mmioLog.length w a)
    let ev := MmioEvent.load w a v
    return ({s with heap := h.appendMmio t.tid ev},t.set d (.word v),.mmio ev)
  | .mmioStore w r v _ =>
    let ev := MmioEvent.store w (← t.word r) (w.trunc64 (← t.word v))
    return ({s with heap := h.appendMmio t.tid ev},t,.mmio ev)
  | .atomicLoad ty ord _ r _ _ _ _ _ ds _ =>
    let m ← pick h t r (ty.byteWidth ww) c.pickTs ord
    let (s,u) ← observe s t r ord m ds (← atomRead ww ft h.raw r ty m.bytes)
    return (s,u,.atomicLoad m.loc m.off (ty.byteWidth ww) ord m.ts)
  | .atomicStore ty ord _ r _ vs .. =>
    let bs ← atomBytes ww ft h.raw r ty (← vs.mapM t.regs.find?)
    let (s,u,m) ← publish s t r ord bs
    return (s,u,.atomicStore m.loc m.off (ty.byteWidth ww) ord m.ts)
  | .atomicRmw op w ord _ r _ v d .. =>
    let m ← pick h t r w.byteWidth 0 ord
    guard (m.ts == h.maxTsRange m.loc m.off w.byteWidth)
    let old ← decodeWidth w m.bytes
    let bs := encodeWidth w (evalAtomicRmwOp w op old (← t.word v))
    let (s,u) ← observe s t r ord m d.toList (d.toList.map fun _ => .word old)
    let (s,u,a) ← publish s u r ord bs
    return (s,u,.atomicRmw m.loc m.off w.byteWidth ord m.ts a.ts)
  | .atomicCas ty weak succ fail _ r _ exp des ds ok .. => cas ww ft c s t ty weak succ fail r exp des ds ok
  | .fence kind _ rs ds =>
    guard (rs.isEmpty || Verify.gaining kind)
    let (s,u) := barrier s t kind
    return (s,← u.bindVals ds (← rs.mapM t.regs.find?),.fence kind)
  | .atomicWaitEq w r .. =>
    let (l,o) ← t.ptr r
    let _ ← h.phases.lookupObject l o w.byteWidth
    return (s,t,.pure)
  | .cpuRelax _ => return (s,t,.pure)

def packArm (t : ThreadState) (tag : Option VReg) (rs : List VReg) : PackDisc → Option Nat
  | .unit => some 0
  | .tag => tag >>= t.nat
  | .nicheZero i => do return if (← t.nat (← listGet rs i)) == 0 then 0 else 1
  | .nicheNull i => do
    match ← t.regs.find? (← listGet rs i) with
    | .word w => guard (w.toNat == 0); return 0
    | .ptr .. => return 1
    | _ => none

-- Interpret exactly the observed discriminant, even if the latest raw
-- bytes differ. Rebase the discriminant to the start of this short image.
def discArm (ww : WordWidth) (disc : DiscSpec) (bs : List UInt8) : Option Nat :=
  let b : AllocBlock := ⟨0,ww.byteWidth,bs.length,ww.byteWidth,bs.map some,false,false,true⟩
  let image : RawHeap := {blocks := [b], nextLoc := 1}
  image.discArm ww 0 0 (match disc with
    | .unit => .unit
    | .tag _ w => .tag 0 w
    | .nicheZero _ => .nicheZero 0)

def matchArm (p : Prog) (ft : FuncTypes) (s : ConcState) (t : ThreadState)
    (tid r : Nat) (specs : MatchArmSpecs) : Option (Nat × Change) := do
  let .ptr (.data k _) owner .. ← ft.valTy r | none
  guard (k == tid)
  let cl ← p.schema.lookup? tid
  let (l,o) ← t.ptr r
  let (delta,n) := Verify.discRange p.wordWidth cl.disc 0
  let bs ← s.heap.readBytesAtView (t.effView r) l (o+delta) n
  let i ← discArm p.wordWidth cl.disc bs
  let arm ← listGet cl.arms i
  let ev := ConcAction.ordLoad l (o+delta) n
  match owner,specs with
  | .cell _,.cell ss =>
    let _ ← listGet ss i
    return (i,s,t,ev)
  | .pool ..,.pool ss =>
    let ds ← listGet ss i
    guard (ds.length == arm.fields.length)
    let u := (ds.zip arm.fields).foldl (fun u ((d,one),f) => u.field l o r d one f) t
    return (i,s,u,ev)
  | _,_ => none

def startThread (tid : Nat) (f : Func) (vs : List RawVal) : Option ThreadState := do
  let t : ThreadState := {tid, funcId := f.id, expr := f.body}
  t.bindVals (f.paramVals.map Prod.fst) vs

def spawn (p : Prog) (s : ConcState) (t : ThreadState) (fn : FuncId) (rs : List VReg)
    (d : VReg) : Option Change := do
  let f ← p.lookupFunc? fn
  let k := s.nextTid
  let child ← startThread k f (← rs.mapM t.regs.find?)
  -- Send excludes dependent arguments. A child inherits current visibility,
  -- but a fence in the child cannot acquire a pending read in the parent.
  let child := {child with
    curView := t.curView, storeView := .empty, storeBound := View.bot _
    acqView := t.curView, deps := .empty}
  let threads := s.threads.insert k child
  return ({s with threads, nextTid := k+1},t.number d k,.spawn k)

def narrow (p : Prog) (ft : FuncTypes) (c : SchedChoice) (s : ConcState) (t : ThreadState)
    (cond : NarrowCond) : Option (Nat × Change) := do
  let arm := fun (i : Nat) (u : ThreadState) => (i,s,u,ConcAction.branch i)
  let binary := fun (ok : Bool) (u : ThreadState) => if ok then arm 0 u else arm 1 t
  match cond with
  | .brHasFeat f _ => return arm (if s.caps f then 0 else 1) t
  | .brSwitch r n => return arm (min (← t.nat r) n) t
  | .brNz r d =>
    let x ← t.nat r
    match ← ft.valTy r with
    | .bits (.int _) => return binary (x != 0) (← t.moves [d] [r])
    | .len .. => return binary (x != 0) (t.set d .zeroSlot)
    | _ => none
  | .brLt r n d => return binary ((← t.nat r) < (← t.nat n)) (← t.moves [d] [r])
  | .brLe r n d => return binary ((← t.nat r) ≤ (← t.nat n)) (← t.moves [d] [r])
  | .brUnconsLen r _ eq one tail =>
    let n ← t.nat r
    if n == 0 then return arm 0 (t.set eq .zeroSlot)
    return arm 1 ((t.set one .zeroSlot).number tail (n-1))
  | .brTakeBytes r k _ one tail =>
    let n ← t.nat r
    return binary (k ≤ n) ((t.set one .zeroSlot).number tail (n-k))
  | .brLtIdx i j len _ _ pre one post rem =>
    let a ← t.nat i
    let b ← t.nat j
    let u := t.splitIndex pre one post (min a b) (← t.nat len)
    if a == b then return arm 1 u
    return arm (if a < b then 0 else 2) (u.number rem (max a b - min a b - 1))
  | .brAdj a n b eq =>
    let (l,o) ← t.ptr a
    let (k,i) ← t.ptr b
    return binary (l == k && o+(← t.nat n) == i) (t.set eq .zeroSlot)
  | .brAligned r a d => return binary ((← address s.heap.raw t r) % a == 0) (t.set d .zeroSlot)
  | .brDivLen len stride d =>
    let n ← t.nat len
    return binary (n % stride == 0) (t.number d (n/stride))
  | .brPoolCastPod ty r len d n =>
    let stride ← ty.byteSize? p.wordWidth p.schema
    let align ← ty.align? p.wordWidth p.schema
    let bytes ← t.nat len
    if align == 1 then
      return binary (bytes % stride == 0) ((← t.moves [d] [r]).number n (bytes/stride))
    let addr ← address s.heap.raw t r
    return binary (addr % align == 0 && bytes % stride == 0) ((← t.moves [d] [r]).number n (bytes/stride))
  | .brAllocCell size ar minA _ _ _ len r al .. =>
    let a ← t.nat ar
    if !c.allocSuccess || !Verify.pow2 a || a < minA then return arm 1 t
    let addr := c.allocAddr.getD (paddedStackBytes s.nextAddr a)
    let some ch := allocate p.wordWidth s t addr (← t.nat size) a len r al false | return arm 1 t
    return (0,ch)
  | .brMatch tid r _ _ specs => matchArm p ft s t tid r specs
  | .brOpenPack pid _ _ tag rs _ specs =>
    let i ← packArm t tag rs (← p.packs.lookup? pid).disc
    let spec ← listGet specs i
    return arm i (← t.unpack rs spec.valDsts spec.zeroWitDsts)
  | .brSpawn fn rs _ _ _ d .. =>
    if !c.spawnSuccess || s.nextTid ≥ p.wordWidth.maxAddr then return arm 1 t
    return (0,← spawn p s t fn rs d)

def highWater (h : RawHeap) (start : Nat) :=
  h.blocks.foldl (fun n b => max n (b.baseAddr + b.size)) start

def codeId (h : RawHeap) (w : UInt64) : Option FuncId :=
  (h.codeAddrs.find? fun x => x.2 == w.toNat).map Prod.fst

def enter (p : Prog) (h : ViewHeap) (t : ThreadState) (target : CallTarget)
    (rs : List VReg) : Option ThreadState := do
  let (fn,self) ← match target with
    | .direct k => some (k,none)
    | .indirect r => do pure (← codeId h.raw (← t.word r),none)
    | .closure r => do
      let (l,o) ← t.ptr r
      let w ← decodeWidth p.wordWidth.intWidth (← h.readBytesAtView (t.effView r) l o p.wordWidth.byteWidth)
      pure (← codeId h.raw w,some r)
    | .extern _ => none
  let f ← p.lookupFunc? fn
  let ps := f.paramVals.map Prod.fst
  let args ← rs.mapM t.regs.find?
  let (vals,deps) ← match self with
    | none => some (args,t.deps.jump ps rs)
    | some r => do
      let d::_::ds := ps | none
      pure ((← t.regs.find? r) :: .zeroSlot :: args,t.deps.jump (d::ds) (r::rs))
  let u ← startThread t.tid f vals
  return {u with
    frameId := t.nextFrameId, nextFrameId := t.nextFrameId+1,
    callStack := t.callStack, stackUsed := t.stackUsed, curView := t.curView,
    acqView := t.acqView, deps, relView := t.relView, storeView := t.storeView, storeBound := t.storeBound}

def call (p : Prog) (ext : ExternOracle) (limit : Nat) (s : ConcState) (t : ThreadState)
    (target : CallTarget) (rs ds : List VReg) (next : Expr) : Option Change := do
  let used := t.stackUsed + callFrameOverhead p.wordWidth
  if used > limit then return overflow s t
  if let .extern id := target then
    guard p.hasExtern
    let decl ← p.lookupExtern? id
    if used + decl.stackBytes > limit then return overflow s t
    let (vs,h) ← ext id (← rs.mapM t.regs.find?) s.heap
    let u ← t.bindVals ds vs
    return ({s with heap := h, nextAddr := highWater h.raw s.nextAddr},{u with expr := next},.extern id)
  let frame : ConcFrame := ⟨t.funcId,t.frameId,t.regs,t.acqView,t.deps,t.joins,t.joinLoops,
    t.loopTarget,t.hwStack,ds,next⟩
  let u ← enter p s.heap t target rs
  return (s,{u with callStack := frame::t.callStack, stackUsed := used},.call)

def resume (ww : WordWidth) (s : ConcState) (t : ThreadState) (rs : List VReg) : Option Change := do
  guard t.hwStack.isEmpty
  let vs ← rs.mapM t.regs.find?
  match t.callStack with
  | [] =>
    let status := if t.tid == 0 then ConcStatus.halted vs else .running
    return ({s with status},{t with completed := some vs},.ret)
  | f::fs =>
    let acq := t.acqView.join f.savedAcq
    let results : RegDep acq := t.deps.grow (View.left _ _)
    let saved : RegDep acq := f.savedDeps.grow (View.right _ _)
    let deps := (f.outVals.zip rs).foldl (fun d (i,r) =>
      d.set i (results.get r) (results.get_le r)) saved
    let u ← ThreadState.bindVals {t with regs := f.regs} f.outVals vs
    return (s,{u with
      funcId := f.funcId, frameId := f.frameId, expr := f.next,
      joins := f.joins, joinLoops := f.joinLoops, loopTarget := f.loopTarget,
      hwStack := f.hwStack, callStack := fs, stackUsed := t.stackUsed-callFrameOverhead ww,
      acqView := acq, deps},.ret)

def jump (s : ConcState) (t : ThreadState) (target : JoinTarget) (rs : List VReg) :
    Option Change := do
  let u ← t.moves target.1 rs
  return (s,{u with expr := target.2},.pure)

def transition (p : Prog) (ft : FuncTypes) (mmio : MmioOracle) (ext : ExternOracle)
    (limit : Nat) (s : ConcState) (t : ThreadState) (c : SchedChoice) : Option Change := do
  match t.expr with
  | .step instr next =>
    let u := {t with expr := next}
    match instr with
    | .pure op args d =>
      let v ← evalPure p.wordWidth ft s.heap.raw t args op
      return (s,u.derived d v args,.pure)
    | .ghost op => ghost p.wordWidth ft s u op
    | .mem op => memory p ft limit c s u op
    | .effect op => effect p.wordWidth ft mmio c s u op
  | .call k rs _ ds _ _ _ next => call p ext limit s t k rs ds next
  | .threadJoin r _ ds _ _ next =>
    let k ← t.nat r
    let child ← s.threads.find? k
    guard (!child.joined && k != t.tid)
    let vs ← child.completed
    let u ← (t.advance child.curView).bindVals ds vs
    let threads := s.threads.insert k {child with joined := true}
    return ({s with threads},{u with expr := next},.join k)
  | .jp j ps _ _ body cont =>
    let joins := t.joins.insert j (ps.map Prod.fst,body)
    let joinLoops := t.joinLoops.insert j t.loopTarget
    return (s,{t with joins, joinLoops, expr := cont},.pure)
  | .jmp j rs .. =>
    let loopTarget := (t.joinLoops.find? j).getD none
    jump s {t with loopTarget} (← t.joins.find? j) rs
  | .loop rs _ _ ps _ _ body =>
    let target := (ps.map Prod.fst,body)
    jump s {t with loopTarget := some target} target rs
  | .contLoop rs .. => jump s t (← t.loopTarget) rs
  | .tailCall k rs .. =>
    guard t.hwStack.isEmpty
    return (s,← enter p s.heap t k rs,.call)
  | .ret rs .. => resume p.wordWidth s t rs
  | .branch cond arms =>
    let (i,s,u,ev) ← narrow p ft c s t cond
    return (s,{u with expr := ← listGet arms i},ev)
  | .exit r _ =>
    let code ← t.word r
    return ({s with status := .exited code},t,.exit code)
  | .trap _ => return ({s with status := .trapped},t,.trap)

end Conc

def initConcState (p : Prog) (args : List RawVal := []) (code : List (FuncId × PhysAddr) := [])
    (start : PhysAddr := 4096) (caps : IsaFeat → Bool := fun _ => false) : Option ConcState := do
  guard (0 < start)
  let f ← p.lookupFunc? p.main
  let heap ← ViewHeap.initStatic p code start
  let t ← Conc.startThread 0 f args
  return {heap, caps, threads := SortedMap.empty.insert 0 t, nextAddr := Conc.highWater heap.raw start}

def noExtern : ExternOracle := fun _ _ _ => none
def zeroMmio : MmioOracle := fun _ _ _ => 0

section
variable (p : Prog) (types : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle)
  (stackSlotBytes : Nat)

/-- A live join blocks until the child's return. Admissible schedules
select enabled threads and eligible timestamps only. -/
def stepConc (s : ConcState) (c : SchedChoice) : StepResult :=
  match s.status, s.threads.find? c.tid with
  | .running, some t =>
    if t.completed.isSome || t.joined || t.tid != c.tid then .stuck else
    match types.get t.funcId with
    | none => .stuck
    | some ft =>
      match Conc.transition p ft mmio ext stackSlotBytes s t c with
      | none => .stuck
      | some (s,u,ev) => .ok {s with threads := s.threads.insert c.tid u} ⟨c.tid,ev⟩
  | _, _ => .stuck

def runSteps (s : ConcState) : List SchedChoice → ConcState
  | [] => s
  | c::cs =>
    match s.status with
    | .running =>
      match stepConc p types mmio ext stackSlotBytes s c with
      | .ok u _ => runSteps u cs
      | .stuck => {s with status := .stuck}
    | _ => s

def Reachable (initial final : ConcState) : Prop :=
  ∃ schedule, runSteps p types mmio ext stackSlotBytes initial schedule = final

end
end LambekSpec
