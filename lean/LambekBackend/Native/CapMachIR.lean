import LambekBackend.Native.ArchTarget
import LambekSpec.RichFacts

/-! Regime IIa. Source registers retain their numbers, including holes for
proofs. Fresh machine temporaries start at numVals. Δ is threaded by ghost
edges and memory operands until allocation. -/
namespace LambekBackend
open LambekSpec

abbrev MVReg := Nat
abbrev MCallTarget := CallTarget

inductive AddrMode where
  | baseDisp (base : MVReg) (disp : Int)
  | sib (base idx : MVReg) (scale : Nat) (disp : Int)
  | ripStatic (staticId : Nat) (byteOff : Int)
  | stackSlot (slotId : Nat) (byteOff : Int)
deriving DecidableEq, Repr

def AddrMode.regs : AddrMode → List MVReg
  | .baseDisp b _ => [b]
  | .sib b i .. => [b,i]
  | _ => []

def AddrMode.valid : AddrMode → Bool
  | .sib _ _ s _ => [1,2,4,8,16].contains s
  | _ => true

/-- Keep the source pointer even when folding eliminates it from the
effective address. Pool authority is local to this access. -/
structure MemInfo where
  ptr : MVReg
  align : Nat
  capDeps : List CapVar
  scope : SyncScope := .system
  weak : Bool := false
  -- Schedule.expr runs without a program header in the per-function drivers.
  wordWidth : WordWidth := .w64
  valueClass : VClass := .gpr
deriving DecidableEq, Repr

inductive CapMachInstr where
  | movImm (val : UInt64) (dst : MVReg)
  | movReg (src dst : MVReg)
  /-- Low-bit injection/projection of an overlaid sum payload. -/
  | slotCast (src dst : MVReg)
  | leaAddr (addr : AddrMode) (dst : MVReg)
  | alu (op : AluOp) (w : IntWidth) (x y dst : MVReg)
  | aluImm (op : AluOp) (w : IntWidth) (imm : Int) (x dst : MVReg)
  | unop (op : UnOp) (x dst : MVReg)
  | divNz (rem signed : Bool) (x y dst : MVReg)
  | divConst (d magic shift : UInt64) (rem signed : Bool) (x dst : MVReg)
  | select (w : IntWidth) (cond x y dst : MVReg)
  | ptrEq (x y dst : MVReg)
  | fnAddr (fid : FuncId) (dst : MVReg)
  | simdOp (op : SimdOp) (args : List MVReg) (dst : MVReg) (feats : List IsaFeat)
  | load (w : IntWidth) (addr : AddrMode) (dst : MVReg) (isRo isDep : Bool) (info : MemInfo)
  | store (w : IntWidth) (addr : AddrMode) (src : MVReg) (info : MemInfo)
  | loadVec (w : SimdWidth) (addr : AddrMode) (dst : MVReg) (isRo isDep : Bool) (info : MemInfo)
  | storeVec (w : SimdWidth) (addr : AddrMode) (src : MVReg) (info : MemInfo)
  | stackAlloc (slotId bytes align : Nat) (dstPtr : MVReg)
  | stackFree (slotId : Nat)
  | allocCell (size align : MVReg) (minAlign : Nat) (dstPtr : MVReg)
  | freeCell (ptr : MVReg)
  | atomicLoad (w : IntWidth) (ord : SyncOrder) (addr : AddrMode) (dst : MVReg)
      (isDep : Bool) (info : MemInfo)
  | atomicStore (w : IntWidth) (ord : SyncOrder) (addr : AddrMode) (src : MVReg) (info : MemInfo)
  | atomicLoad128 (ord : SyncOrder) (addr : AddrMode) (lo hi : MVReg) (info : MemInfo)
  | atomicStore128 (ord : SyncOrder) (addr : AddrMode) (lo hi : MVReg) (info : MemInfo)
  | atomicRmw (op : AtomicRmwOp) (w : IntWidth) (ord : SyncOrder) (addr : AddrMode)
      (val : MVReg) (dstOld : Option MVReg) (info : MemInfo)
  | atomicCas (w : IntWidth) (succ fail : SyncOrder) (addr : AddrMode)
      (exp des dstOld dstOk : MVReg) (isDep : Bool) (info : MemInfo)
  | atomicCas128 (succ fail : SyncOrder) (addr : AddrMode)
      (expLo expHi desLo desHi dstLo dstHi dstOk : MVReg) (isDep : Bool) (info : MemInfo)
  | fence (kind : FenceKind)
  /-- An edge between existing definitions, never a new definition. -/
  | depPreserve (srcs dsts : List MVReg)
  | atomicWaitEq (w : IntWidth) (addr : AddrMode) (exp : MVReg) (info : MemInfo)
  | cpuRelax (sync : CapVar)
  | ioEmit (val : MVReg) (io : CapVar)
  | mmioLoad (w : IntWidth) (addr dst : MVReg) (cap : CapVar)
  | mmioStore (w : IntWidth) (addr val : MVReg) (cap : CapVar)
  | hasFeat (f : IsaFeat) (dst : MVReg)
  | capGhost (op : GhostOp)
  | capEdge (inputs outputs : List CapVar)
deriving DecidableEq, Repr

namespace CapMachInstr

/-- Branch feature probes use the runtime bit numbering on both targets. -/
def featureCall : CapMachInstr → Option (String × Nat × MVReg)
  | .hasFeat f d => some ("rt_has_feat",isaFeatBit f,d)
  | _ => none

def isZeroByte (arch : ArchId) : CapMachInstr → Bool
  | .fence .compiler | .depPreserve .. | .capGhost .. | .capEdge .. => true
  | .fence (.mem k .system) => arch == .x86_64 && k != .seqCst
  | _ => false

def defs : CapMachInstr → List MVReg
  | .movImm _ d | .movReg _ d | .slotCast _ d | .leaAddr _ d | .alu _ _ _ _ d
  | .aluImm _ _ _ _ d | .unop _ _ d | .divNz _ _ _ _ d | .divConst _ _ _ _ _ _ d
  | .select _ _ _ _ d | .ptrEq _ _ d | .fnAddr _ d | .simdOp _ _ d _
  | .load _ _ d .. | .loadVec _ _ d .. | .stackAlloc _ _ _ d | .allocCell _ _ _ d
  | .atomicLoad _ _ _ d .. | .mmioLoad _ _ d _ | .hasFeat _ d => [d]
  | .atomicRmw _ _ _ _ _ d _ => d.toList
  | .atomicLoad128 _ _ x y _ | .atomicCas _ _ _ _ _ _ x y .. => [x,y]
  | .atomicCas128 _ _ _ _ _ _ _ x y z .. => [x,y,z]
  | _ => []

def address : CapMachInstr → Option AddrMode
  | .leaAddr a _ | .load _ a .. | .loadVec _ a .. | .store _ a .. | .storeVec _ a ..
  | .atomicLoad _ _ a .. | .atomicStore _ _ a .. | .atomicLoad128 _ a ..
  | .atomicStore128 _ a .. | .atomicRmw _ _ _ a .. | .atomicCas _ _ _ a ..
  | .atomicCas128 _ _ a .. | .atomicWaitEq _ a .. => some a
  | _ => none

def operands : CapMachInstr → List MVReg
  | .movReg x _ | .slotCast x _ | .aluImm _ _ _ x _ | .unop _ x _
  | .divConst _ _ _ _ _ x _ | .freeCell x | .ioEmit x _ | .mmioLoad _ x ..
  | .store _ _ x _ | .storeVec _ _ x _ | .atomicStore _ _ _ x _
  | .atomicRmw _ _ _ _ x .. | .atomicWaitEq _ _ x _ => [x]
  | .alu _ _ x y _ | .divNz _ _ x y _ | .ptrEq x y _ | .allocCell x y ..
  | .atomicStore128 _ _ x y _ | .atomicCas _ _ _ _ x y .. | .mmioStore _ x y _ => [x,y]
  | .atomicCas128 _ _ _ a b c d .. => [a,b,c,d]
  | .select _ c x y _ => [c,x,y]
  | .simdOp _ xs .. => xs
  | .depPreserve xs ys => xs ++ ys
  | _ => []

def uses (i : CapMachInstr) := (i.address.map AddrMode.regs).getD [] ++ i.operands

/-- The two fields used for scalar forwarding are checked against the
program target and the actual register file before erasure. -/
def typed (ww : WordWidth) (cs : Array (Option VClass)) : CapMachInstr → Bool
  | .load _ _ d _ _ m | .store _ _ d m =>
    m.wordWidth == ww && cs[d]?.join == some m.valueClass
  | .loadVec w _ d .. | .storeVec w _ d _ => cs[d]?.join == some (.vec w)
  | _ => true

def movable : CapMachInstr → Bool
  | .movImm .. | .movReg .. | .slotCast .. | .leaAddr .. | .alu .. | .aluImm ..
  | .unop .. | .divNz .. | .divConst .. | .select .. | .ptrEq .. | .fnAddr ..
  | .simdOp .. => true
  | .load _ _ _ _ false m | .loadVec _ _ _ _ false m
  | .store _ _ _ m | .storeVec _ _ _ m => !m.capDeps.isEmpty
  | _ => false

def onChain (deps : List MVReg) (i : CapMachInstr) : Bool :=
  match i with
  | .depPreserve .. | .atomicLoad _ _ _ _ true _ | .atomicCas _ _ _ _ _ _ _ _ true _
  | .atomicCas128 _ _ _ _ _ _ _ _ _ _ true _ | .load _ _ _ _ true _
  | .loadVec _ _ _ _ true _ => true
  | _ => (i.uses ++ i.defs).any deps.contains

/-- The write bit and the authority used by an access. Atomic operations
remain barriers regardless of the overlap of their authorities. -/
def access : CapMachInstr → Option (Bool × List CapVar)
  | .load _ _ _ _ _ m | .loadVec _ _ _ _ _ m | .atomicLoad _ _ _ _ _ m
  | .atomicLoad128 _ _ _ _ m | .atomicWaitEq _ _ _ m => some (false,m.capDeps)
  | .store _ _ _ m | .storeVec _ _ _ m | .atomicStore _ _ _ _ m
  | .atomicStore128 _ _ _ _ m | .atomicRmw _ _ _ _ _ _ m
  | .atomicCas _ _ _ _ _ _ _ _ _ m | .atomicCas128 _ _ _ _ _ _ _ _ _ _ _ m =>
    some (true,m.capDeps)
  | _ => none

def conflicts (a b : CapMachInstr) : Bool :=
  a.defs.any (b.uses ++ b.defs).contains || b.defs.any a.uses.contains ||
  match a.access, b.access with
  | some (w,xs), some (v,ys) => (w || v) && (xs.isEmpty || ys.isEmpty || xs.any ys.contains)
  | _, _ => false

/-- A narrow load clears high bits that the stored register need not
have cleared. Two equal loads already agree on them. -/
def forward (i j : CapMachInstr) : Option (MVReg × MVReg) :=
  if i.movable && j.movable then
    match i,j with
    | .store w a x m, .load v b d false false n =>
      if w == v && a == b && m.capDeps == n.capDeps && m.valueClass == n.valueClass &&
        m.wordWidth == n.wordWidth && w == m.wordWidth.intWidth then some (x,d) else none
    | .load w a x _ false m, .load v b d _ false n =>
      if w == v && a == b && m.capDeps == n.capDeps && m.valueClass == n.valueClass &&
        !a.regs.contains x then some (x,d) else none
    | .loadVec w a x _ false m, .loadVec v b d _ false n =>
      if w == v && a == b && m.capDeps == n.capDeps && !a.regs.contains x then some (x,d) else none
    | _,_ => none
  else none

def overwrittenBy (i j : CapMachInstr) : Bool :=
  i.movable && j.movable && match i,j with
  | .store w a _ m, .store v b _ n => w == v && a == b && m.capDeps == n.capDeps
  | .storeVec w a _ m, .storeVec v b _ n => w == v && a == b && m.capDeps == n.capDeps
  | _,_ => false

def independent (i j : CapMachInstr) :=
  i.movable && j.movable && !i.conflicts j && !j.conflicts i

end CapMachInstr

/-- True selects arm zero. Negation complements the comparison result,
preserving operand order, width and signedness. Three-way comparison
returns LT, EQ, GT in order. Switch saturates at the default index. -/
inductive MachCond where
  | cmpImm (op : AluOp) (x : MVReg) (imm : Nat) (w : IntWidth := .u64) (negated : Bool := false)
  | atLeast (x : MVReg) (imm : Nat)
  | cmpReg (op : AluOp) (x y : MVReg) (w : IntWidth := .u64) (negated : Bool := false)
  /-- Arm zero iff the selected bit or all masked bits are clear. -/
  | testBit (x : MVReg) (bit : Nat)
  | testMask (x : MVReg) (mask : Nat)
  | compare3 (x y : MVReg)
  | testNz (x : MVReg)
  | switch (x : MVReg) (last : Nat)
  | aligned (x : MVReg) (align : Nat)
  | hasFeat (f : IsaFeat) (result : MVReg)
  | divisible (len : MVReg) (stride : Nat)
  | pod (ptr len : MVReg) (align stride : Nat)
  | always
deriving DecidableEq, Repr

def MachCond.isComparison : AluOp → Bool
  | .eq | .lt | .le | .slt | .sle => true
  | _ => false

def MachCond.uses : MachCond → List MVReg
  | .cmpReg _ x y .. | .compare3 x y | .pod x y .. => [x,y]
  | .atLeast x _ | .cmpImm _ x .. | .testBit x _ | .testMask x _ | .testNz x | .switch x _ | .aligned x _ | .hasFeat _ x
  | .divisible x _ => [x]
  | .always => []

abbrev MPorts := List (MVReg × VClass)

inductive CapMachExpr where
  | step (i : CapMachInstr) (next : CapMachExpr)
  | call (target : MCallTarget) (args rets : List MVReg) (abi : CallABI) (next : CapMachExpr)
  | spawn (worker : FuncId) (args : List MVReg) (dstHandle : MVReg) (okArm failArm : CapMachExpr)
  | join (handle : MVReg) (rets : List MVReg) (next : CapMachExpr)
  | jp (j : JoinId) (params : MPorts) (body cont : CapMachExpr)
  | loop (initArgs : List MVReg) (params : MPorts) (body : CapMachExpr)
  | branch (cond : MachCond) (arms : List CapMachExpr)
  | jmp (j : JoinId) (args : List MVReg)
  | contLoop (args : List MVReg)
  | tailCall (target : MCallTarget) (args : List MVReg) (abi : CallABI)
  | ret (vals : List MVReg) (abi : CallABI)
  | exit (code : MVReg)
  | trap
deriving Repr

section
-- Compare the underlying lists directly to keep array equality constructive.
local instance {α : Type} [DecidableEq α] : DecidableEq (Array α)
  | ⟨xs⟩, ⟨ys⟩ => decidable_of_iff' (xs = ys) (Iff.of_eq (Array.mk.injEq xs ys))

structure CapMachHeader where
  id : FuncId
  cc : CallConv
  abi : CallABI
  params : MPorts
  paramCaps : CapPorts
  retCaps : List (CapTy PoolRef)
  caps : Array (CapTy PoolRef)
  classes : Array (Option VClass)
  numVals : Nat
  roPtrs : List MVReg
  depRegs : List MVReg
  -- Type interfaces needed to replay Verify on a singleton driver slice.
  imports : List (FuncId × CallConv × FuncSig) := []
deriving DecidableEq, Repr

end

structure CapMachFunc extends CapMachHeader where
  body : CapMachExpr
deriving Repr

abbrev DeadSites := List (FuncId × Nat × Nat)

/-- Root-to-site child indices, as in LambekProof.subtree. -/
abbrev BranchPath := List Nat
abbrev CertLiveSite := FuncId × BranchPath × Nat
abbrev CertLivePlan := List CertLiveSite

structure SelectionConfig where
  arch : ArchId
  certLive : CertLivePlan := []
deriving Repr

-- Keep the six-field positional constructor used by the self-hosted driver.
instance : Coe ArchId SelectionConfig := ⟨fun arch => { arch }⟩

structure CapMachProg extends SelectionConfig where
  funcs : List CapMachFunc
  statics : List StaticDecl
  externs : List ExternDecl
  main : FuncId
  deadArms : DeadSites := []
deriving Repr

end LambekBackend
