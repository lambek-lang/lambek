import LambekBackend.Native.ISel

/-! Regime IIb. Runtime operations have no capability fields. Reloads and
stores name SSA values, never new definitions. On a parallel transfer they
describe the sources and sinks of the simultaneous copy (including memory
operands), so large signatures do not require one register per argument. -/
namespace LambekBackend
open LambekSpec

inductive RematRecipe where
  | imm (val : UInt64)
  | fnAddr (fid : FuncId)
  | staticAddr (id : Nat) (off : Int)
  | roLoad (w : IntWidth) (addr : AddrMode)
  | roLoadVec (w : SimdWidth) (addr : AddrMode)
deriving DecidableEq, Repr

def RematRecipe.bases : RematRecipe → List MVReg
  | .roLoad _ a | .roLoadVec _ a => a.regs
  | _ => []

abbrev RoRematSpec := List (MVReg × RematRecipe)

inductive AllocLoc where
  | reg (r : NativeReg)
  | spill (slot : Nat) (bank : RegBank) (width : SimdWidth := .v128)
  | remat (recipe : RematRecipe)
deriving DecidableEq, Repr

structure AccessInfo where
  ptr : MVReg
  align : Nat
  scope : SyncScope
  weak : Bool
deriving DecidableEq, Repr

def MemInfo.erase (m : MemInfo) : AccessInfo := ⟨m.ptr,m.align,m.scope,m.weak⟩

/-- ABI slots map 1-to-1 with values by VClass. Entry captures the hidden
pointer when present, arguments set up the outgoing result area, and returns
use the captured pointer. -/
inductive ParallelCopy where
  | entry (ds : List MVReg) (abi : CallABI)
  | args (xs : List MVReg) (abi : CallABI)
  | results (ds : List MVReg) (abi : CallABI)
  | returns (xs : List MVReg) (abi : CallABI)
  | edge (moves : List (MVReg × MVReg))
  | fixed (inputs outputs : List (MVReg × NativeReg)) (clobbers : List NativeReg)
deriving DecidableEq, Repr

inductive MSSAInstr where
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
  | load (w : IntWidth) (addr : AddrMode) (dst : MVReg) (isRo isDep : Bool) (info : AccessInfo)
  | store (w : IntWidth) (addr : AddrMode) (src : MVReg) (info : AccessInfo)
  | loadVec (w : SimdWidth) (addr : AddrMode) (dst : MVReg) (isRo isDep : Bool) (info : AccessInfo)
  | storeVec (w : SimdWidth) (addr : AddrMode) (src : MVReg) (info : AccessInfo)
  | stackAlloc (slotId bytes align : Nat) (dstPtr : MVReg)
  | stackFree (slotId : Nat)
  | allocCell (size align : MVReg) (minAlign : Nat) (dstPtr : MVReg)
  | freeCell (ptr : MVReg)
  | atomicLoad (w : IntWidth) (ord : SyncOrder) (addr : AddrMode) (dst : MVReg)
      (isDep : Bool) (info : AccessInfo)
  | atomicStore (w : IntWidth) (ord : SyncOrder) (addr : AddrMode) (src : MVReg) (info : AccessInfo)
  | atomicLoad128 (ord : SyncOrder) (addr : AddrMode) (lo hi : MVReg) (info : AccessInfo)
  | atomicStore128 (ord : SyncOrder) (addr : AddrMode) (lo hi : MVReg) (info : AccessInfo)
  | atomicRmw (op : AtomicRmwOp) (w : IntWidth) (ord : SyncOrder) (addr : AddrMode)
      (val : MVReg) (dstOld : Option MVReg) (info : AccessInfo)
  | atomicCas (w : IntWidth) (succ fail : SyncOrder) (addr : AddrMode)
      (exp des dstOld dstOk : MVReg) (isDep : Bool) (info : AccessInfo)
  | atomicCas128 (succ fail : SyncOrder) (addr : AddrMode)
      (expLo expHi desLo desHi dstLo dstHi dstOk : MVReg) (isDep : Bool) (info : AccessInfo)
  | fence (kind : FenceKind)
  /-- An edge between existing definitions, never a new definition. -/
  | depPreserve (srcs dsts : List MVReg)
  | atomicWaitEq (w : IntWidth) (addr : AddrMode) (exp : MVReg) (info : AccessInfo)
  | cpuRelax
  | ioEmit (val : MVReg)
  | mmioLoad (w : IntWidth) (addr dst : MVReg)
  | mmioStore (w : IntWidth) (addr val : MVReg)
  | hasFeat (f : IsaFeat) (dst : MVReg)
  | spillStore (src : MVReg) (slot : Nat) (bank : RegBank) (width : SimdWidth)
  | spillLoad (dst : MVReg) (slot : Nat) (bank : RegBank) (width : SimdWidth)
  | rematReload (dst : MVReg) (recipe : RematRecipe)
  | parCopy (copy : ParallelCopy)
deriving DecidableEq, Repr

def CapMachInstr.erase : CapMachInstr → Option MSSAInstr
  | .movImm val dst => some (.movImm val dst)
  | .movReg src dst => some (.movReg src dst)
  | .slotCast src dst => some (.slotCast src dst)
  | .leaAddr addr dst => some (.leaAddr addr dst)
  | .alu op w x y dst => some (.alu op w x y dst)
  | .aluImm op w imm x dst => some (.aluImm op w imm x dst)
  | .unop op x dst => some (.unop op x dst)
  | .divNz rem signed x y dst => some (.divNz rem signed x y dst)
  | .divConst d magic shift rem signed x dst => some (.divConst d magic shift rem signed x dst)
  | .select w cond x y dst => some (.select w cond x y dst)
  | .ptrEq x y dst => some (.ptrEq x y dst)
  | .fnAddr fid dst => some (.fnAddr fid dst)
  | .simdOp op args dst feats => some (.simdOp op args dst feats)
  | .load w addr dst isRo isDep info => some (.load w addr dst isRo isDep info.erase)
  | .store w addr src info => some (.store w addr src info.erase)
  | .loadVec w addr dst isRo isDep info => some (.loadVec w addr dst isRo isDep info.erase)
  | .storeVec w addr src info => some (.storeVec w addr src info.erase)
  | .stackAlloc slotId bytes align dstPtr => some (.stackAlloc slotId bytes align dstPtr)
  | .stackFree slotId => some (.stackFree slotId)
  | .allocCell size align minAlign dstPtr => some (.allocCell size align minAlign dstPtr)
  | .freeCell ptr => some (.freeCell ptr)
  | .atomicLoad w ord addr dst isDep info => some (.atomicLoad w ord addr dst isDep info.erase)
  | .atomicStore w ord addr src info => some (.atomicStore w ord addr src info.erase)
  | .atomicLoad128 ord addr lo hi info => some (.atomicLoad128 ord addr lo hi info.erase)
  | .atomicStore128 ord addr lo hi info => some (.atomicStore128 ord addr lo hi info.erase)
  | .atomicRmw op w ord addr val dstOld info => some (.atomicRmw op w ord addr val dstOld info.erase)
  | .atomicCas w succ fail addr exp des dstOld dstOk isDep info => some (.atomicCas w succ fail addr exp des dstOld dstOk isDep info.erase)
  | .atomicCas128 succ fail addr expLo expHi desLo desHi dstLo dstHi dstOk isDep info => some (.atomicCas128 succ fail addr expLo expHi desLo desHi dstLo dstHi dstOk isDep info.erase)
  | .fence kind => some (.fence kind)
  | .depPreserve srcs dsts => some (.depPreserve srcs dsts)
  | .atomicWaitEq w addr exp info => some (.atomicWaitEq w addr exp info.erase)
  | .cpuRelax _ => some (.cpuRelax)
  | .ioEmit val _ => some (.ioEmit val)
  | .mmioLoad w addr dst _ => some (.mmioLoad w addr dst)
  | .mmioStore w addr val _ => some (.mmioStore w addr val)
  | .hasFeat f dst => some (.hasFeat f dst)
  | .capGhost .. | .capEdge .. => none

namespace MSSAInstr

def defs : MSSAInstr → List MVReg
  | .movImm _ d | .movReg _ d | .slotCast _ d | .leaAddr _ d | .alu _ _ _ _ d
  | .aluImm _ _ _ _ d | .unop _ _ d | .divNz _ _ _ _ d | .divConst _ _ _ _ _ _ d
  | .select _ _ _ _ d | .ptrEq _ _ d | .fnAddr _ d | .simdOp _ _ d _
  | .load _ _ d .. | .loadVec _ _ d .. | .stackAlloc _ _ _ d | .allocCell _ _ _ d
  | .atomicLoad _ _ _ d .. | .mmioLoad _ _ d | .hasFeat _ d => [d]
  | .atomicRmw _ _ _ _ _ d _ => d.toList
  | .atomicLoad128 _ _ x y _ | .atomicCas _ _ _ _ _ _ x y .. => [x,y]
  | .atomicCas128 _ _ _ _ _ _ _ x y z .. => [x,y,z]
  | _ => []

def address : MSSAInstr → Option AddrMode
  | .leaAddr a _ | .load _ a .. | .loadVec _ a .. | .store _ a .. | .storeVec _ a ..
  | .atomicLoad _ _ a .. | .atomicStore _ _ a .. | .atomicLoad128 _ a ..
  | .atomicStore128 _ a .. | .atomicRmw _ _ _ a .. | .atomicCas _ _ _ a ..
  | .atomicCas128 _ _ a .. | .atomicWaitEq _ a .. => some a
  | _ => none

def operands : MSSAInstr → List MVReg
  | .movReg x _ | .slotCast x _ | .aluImm _ _ _ x _ | .unop _ x _
  | .divConst _ _ _ _ _ x _ | .freeCell x | .ioEmit x | .mmioLoad _ x ..
  | .store _ _ x _ | .storeVec _ _ x _ | .atomicStore _ _ _ x _
  | .atomicRmw _ _ _ _ x .. | .atomicWaitEq _ _ x _ => [x]
  | .alu _ _ x y _ | .divNz _ _ x y _ | .ptrEq x y _ | .allocCell x y ..
  | .atomicStore128 _ _ x y _ | .atomicCas _ _ _ _ x y .. | .mmioStore _ x y => [x,y]
  | .atomicCas128 _ _ _ a b c d .. => [a,b,c,d]
  | .select _ c x y _ => [c,x,y]
  | .simdOp _ xs .. => xs
  | .depPreserve xs ys => xs ++ ys
  | _ => []

def uses (i : MSSAInstr) := (i.address.map AddrMode.regs).getD [] ++ i.operands

def pureRemovable : MSSAInstr → Bool
  | .divConst n .. => n != 0
  | .movImm .. | .movReg .. | .slotCast .. | .leaAddr .. | .alu .. | .aluImm ..
  | .unop .. | .select .. | .ptrEq .. | .fnAddr .. | .simdOp .. => true
  | _ => false

-- On pure instructions this is exactly CapMachInstr.onChain. All other
-- dependency events and memory operations are retained unconditionally.
def onChain (deps : List MVReg) (i : MSSAInstr) : Bool :=
  match i with
  | .depPreserve .. | .atomicLoad _ _ _ _ true _ | .atomicCas _ _ _ _ _ _ _ _ true _
  | .atomicCas128 _ _ _ _ _ _ _ _ _ _ true _ | .load _ _ _ _ true _
  | .loadVec _ _ _ _ true _ => true
  | _ => !deps.isEmpty && (i.uses.any deps.contains || i.defs.any deps.contains)

end MSSAInstr

inductive MSSAExpr where
  | step (i : MSSAInstr) (next : MSSAExpr)
  | call (target : MCallTarget) (args rets : List MVReg) (abi : CallABI) (next : MSSAExpr)
  | spawn (worker : FuncId) (args : List MVReg) (dstHandle : MVReg) (okArm failArm : MSSAExpr)
  | join (handle : MVReg) (rets : List MVReg) (next : MSSAExpr)
  | jp (j : JoinId) (params : MPorts) (body cont : MSSAExpr)
  | loop (initArgs : List MVReg) (params : MPorts) (body : MSSAExpr)
  | branch (cond : MachCond) (arms : List MSSAExpr)
  | jmp (j : JoinId) (args : List MVReg)
  | contLoop (args : List MVReg)
  | tailCall (target : MCallTarget) (args : List MVReg) (abi : CallABI)
  | ret (vals : List MVReg) (abi : CallABI)
  | exit (code : MVReg)
  | trap
deriving Repr

namespace MSSAExpr

mutual
def joinIds : MSSAExpr → List JoinId
  | .step _ n | .call _ _ _ _ n | .join _ _ n | .loop _ _ n => joinIds n
  | .jp j _ b n => j :: (joinIds b ++ joinIds n)
  | .spawn _ _ _ b n => joinIds b ++ joinIds n
  | .branch _ es => joinIdsArms es
  | _ => []

def joinIdsArms : List MSSAExpr → List JoinId
  | [] => []
  | e :: es => joinIds e ++ joinIdsArms es
end

end MSSAExpr

def MSSAInstr.marker : MSSAInstr → Bool
  | .spillStore .. | .spillLoad .. | .rematReload .. | .parCopy .. => true
  | _ => false

/-- Dependency-bearing reads cannot be duplicated across a barrier. An
address with registers requires an additional availability check at uses. -/
def MSSAInstr.recipe : MSSAInstr → Option (MVReg × RematRecipe)
  | .movImm v d => some (d,.imm v)
  | .fnAddr f d => some (d,.fnAddr f)
  | .leaAddr (.ripStatic k off) d => some (d,.staticAddr k off)
  | .load w a d true false _ => some (d,.roLoad w a)
  | .loadVec w a d true false _ => some (d,.roLoadVec w a)
  | _ => none

-- contLoop always binds to the nearest loop. A nested loop therefore
-- closes the search for backedges to the current binder.
mutual
private def hasBackEdge : CapMachExpr → Bool
  | .contLoop _ => true
  | .step _ n | .call _ _ _ _ n | .join _ _ n => hasBackEdge n
  | .jp _ _ b n | .spawn _ _ _ b n => hasBackEdge b || hasBackEdge n
  | .branch _ es => armBackEdge es
  | .loop .. | .jmp .. | .tailCall .. | .ret .. | .exit .. | .trap => false

private def armBackEdge : List CapMachExpr → Bool
  | [] => false
  | e::es => hasBackEdge e || armBackEdge es
end

mutual
def eraseMut : CapMachExpr → MSSAExpr
  | .step i n =>
    match i.erase with
    | some op => .step op (eraseMut n)
    | none => eraseMut n
  | .call k xs ds a n => .call k xs ds a (eraseMut n)
  | .spawn f xs d a b => .spawn f xs d (eraseMut a) (eraseMut b)
  | .join h ds n => .join h ds (eraseMut n)
  | .jp j ps b n => .jp j ps (eraseMut b) (eraseMut n)
  | .loop xs ps b =>
    let body := eraseMut b
    if hasBackEdge b then .loop xs ps body
    else
      -- Tr(f ∘ inl) = f. The fresh SSA binders make these copies independent.
      (xs.zip (ps.map Prod.fst)).foldr (fun (x,d) n => .step (.movReg x d) n) body
  | .branch q es => .branch q (eraseArms es)
  | .jmp j xs => .jmp j xs
  | .contLoop xs => .contLoop xs
  | .tailCall k xs a => .tailCall k xs a
  | .ret xs a => .ret xs a
  | .exit x => .exit x
  | .trap => .trap

def eraseArms : List CapMachExpr → List MSSAExpr
  | [] => []
  | e::es => eraseMut e :: eraseArms es
end

def RegAlloc.targetRegs : MCallTarget → List Nat
  | .indirect r | .closure r => [r]
  | _ => []

private def markUses (live : Array Bool) (xs : List MVReg) :=
  xs.foldl (fun t x => t.setIfInBounds x true) live

/- Backward demand over SSA definitions, before spill markers exist. Keep
all actuals on every edge, including initial and recurrent loop arguments.
Free uses in either child of a join or any branch arm accumulate before
visiting their dominating definitions. A backedge can only rebind the loop
parameters, so no further demands on local definitions can arise on a
second iteration. Unique SSA names let us union by threading one bitset
without killing bits at binders. -/
mutual
def dceMut (deps : List MVReg) (live : Array Bool) : MSSAExpr → MSSAExpr × Array Bool
  | .step i n =>
    let (n,t) := dceMut deps live n
    if i.pureRemovable && !i.defs.any (fun d => t[d]?.getD true) && !i.onChain deps then
      (n,t)
    else (.step i n,markUses t i.uses)
  | .call k xs ds a n =>
    let (n,t) := dceMut deps live n
    (.call k xs ds a n,markUses t (RegAlloc.targetRegs k ++ xs))
  | .join h ds n =>
    let (n,t) := dceMut deps live n
    (.join h ds n,markUses t [h])
  | .spawn f xs d a b =>
    let (a,t) := dceMut deps live a
    let (b,t) := dceMut deps t b
    (.spawn f xs d a b,markUses t xs)
  | .jp j ps b n =>
    let (b,t) := dceMut deps live b
    let (n,t) := dceMut deps t n
    (.jp j ps b n,t)
  | .loop xs ps b =>
    let (b,t) := dceMut deps live b
    (.loop xs ps b,markUses t xs)
  | .branch q es =>
    let (es,t) := dceArms deps live es
    (.branch q es,markUses t q.uses)
  | .jmp j xs => (.jmp j xs,markUses live xs)
  | .contLoop xs => (.contLoop xs,markUses live xs)
  | .tailCall k xs a => (.tailCall k xs a,markUses live (RegAlloc.targetRegs k ++ xs))
  | .ret xs a => (.ret xs a,markUses live xs)
  | .exit x => (.exit x,markUses live [x])
  | .trap => (.trap,live)

def dceArms (deps : List MVReg) (live : Array Bool) : List MSSAExpr → List MSSAExpr × Array Bool
  | [] => ([],live)
  | e::es =>
    let (e,t) := dceMut deps live e
    let (es,t) := dceArms deps t es
    (e::es,t)
end

mutual
def MSSAExpr.recipes (e : MSSAExpr) (tail : RoRematSpec := []) : RoRematSpec :=
  match e with
  | .step i n => i.recipe.toList ++ MSSAExpr.recipes n tail
  | .call _ _ _ _ n | .join _ _ n | .loop _ _ n => MSSAExpr.recipes n tail
  | .jp _ _ a b | .spawn _ _ _ a b => MSSAExpr.recipes a (MSSAExpr.recipes b tail)
  | .branch _ es => armRecipes es tail
  | _ => tail

def armRecipes : List MSSAExpr → RoRematSpec → RoRematSpec
  | [], t => t
  | e::es, t => e.recipes (armRecipes es t)
end

/-- Sites are numbered in layout preorder before marker insertion. A join
visits the continuation, then the parameter binder and body.
Entry is site zero. Restores precede the transfer of control at exits. -/
structure ShrinkWrapPlan where
  saves : List (Nat × List NativeReg) := []
  restores : List (Nat × List NativeReg) := []
deriving DecidableEq, Repr

structure MSSAFunc where
  id : FuncId
  cc : CallConv
  abi : CallABI
  params : MPorts
  classes : Array (Option VClass)
  numVals : Nat
  depRegs : List MVReg
  body : MSSAExpr
  spilledExpr : MSSAExpr
  /-- Fresh allocation-only definitions start here. -/
  firstSplit : Nat := classes.size
  specialized : Bool := false
  roRemat : RoRematSpec
  alloc : List (MVReg × AllocLoc) := []
  spillCount : Nat := 0
  spillLayout : List (Nat × Nat × Nat) := []
  savedCalleeRegs : List NativeReg := []
  shrinkWrap : ShrinkWrapPlan := {}
  feats : List IsaFeat := []
deriving Repr

structure MSSAProg where
  arch : ArchId
  funcs : List MSSAFunc
  statics : List StaticDecl
  externs : List ExternDecl
  main : FuncId
  deadArms : DeadSites := []
deriving Repr

namespace RegAlloc

/- Allocation preparation runs after scheduling and before V3 replays erasure.
Keep the unmodified erasure for the scalar machine correspondence checker. -/
private abbrev Names := Verify.Table MVReg

private def nameOf (r : Names) (x : Nat) := (r.get x).getD x

private def renameAddr (v : MVReg → MVReg) : AddrMode → AddrMode
  | .baseDisp b k => .baseDisp (v b) k
  | .sib b i s k => .sib (v b) (v i) s k
  | a => a

private def renameTarget (v : MVReg → MVReg) : MCallTarget → MCallTarget
  | .indirect r => .indirect (v r)
  | .closure r => .closure (v r)
  | k => k

private def renameCond (v : MVReg → MVReg) : MachCond → MachCond
  | .cmpImm op x m w b => .cmpImm op (v x) m w b
  | .atLeast x m => .atLeast (v x) m
  | .cmpReg op x y w b => .cmpReg op (v x) (v y) w b
  | .testBit x k => .testBit (v x) k
  | .testMask x m => .testMask (v x) m
  | .compare3 x y => .compare3 (v x) (v y)
  | .testNz x => .testNz (v x)
  | .switch x m => .switch (v x) m
  | .aligned x a => .aligned (v x) a
  | .hasFeat f x => .hasFeat f (v x)
  | .divisible x n => .divisible (v x) n
  | .pod p n a s => .pod (v p) (v n) a s
  | .always => .always

-- AccessInfo.ptr records the original source pointer, even for folded addresses.
private def renameUses (v : MVReg → MVReg) (i : MSSAInstr) : MSSAInstr :=
  let addr := renameAddr v
  match i with
  | .movReg x d => .movReg (v x) d
  | .slotCast x d => .slotCast (v x) d
  | .leaAddr a d => .leaAddr (addr a) d
  | .alu op w x y d => .alu op w (v x) (v y) d
  | .aluImm op w k x d => .aluImm op w k (v x) d
  | .unop op x d => .unop op (v x) d
  | .divNz r s x y d => .divNz r s (v x) (v y) d
  | .divConst k m l r s x d => .divConst k m l r s (v x) d
  | .select w b x y d => .select w (v b) (v x) (v y) d
  | .ptrEq x y d => .ptrEq (v x) (v y) d
  | .simdOp op xs d fs => .simdOp op (xs.map v) d fs
  | .load w a d ro dep m => .load w (addr a) d ro dep m
  | .store w a x m => .store w (addr a) (v x) m
  | .loadVec w a d ro dep m => .loadVec w (addr a) d ro dep m
  | .storeVec w a x m => .storeVec w (addr a) (v x) m
  | .allocCell x y k d => .allocCell (v x) (v y) k d
  | .freeCell x => .freeCell (v x)
  | .atomicLoad w o a d b m => .atomicLoad w o (addr a) d b m
  | .atomicStore w o a x m => .atomicStore w o (addr a) (v x) m
  | .atomicLoad128 o a x y m => .atomicLoad128 o (addr a) x y m
  | .atomicStore128 o a x y m => .atomicStore128 o (addr a) (v x) (v y) m
  | .atomicRmw op w o a x d m => .atomicRmw op w o (addr a) (v x) d m
  | .atomicCas w o f a x y d e b m => .atomicCas w o f (addr a) (v x) (v y) d e b m
  | .atomicCas128 o f a x y z t d e g b m =>
    .atomicCas128 o f (addr a) (v x) (v y) (v z) (v t) d e g b m
  | .atomicWaitEq w a x m => .atomicWaitEq w (addr a) (v x) m
  | .depPreserve xs ys => .depPreserve (xs.map v) (ys.map v)
  | .ioEmit x => .ioEmit (v x)
  | .mmioLoad w x d => .mmioLoad w (v x) d
  | .mmioStore w x y => .mmioStore w (v x) (v y)
  | _ => i

private structure Scope where
  names : Names := .nil
  constants : Verify.Table UInt64 := .nil
  diffs : Verify.Table (MVReg × MVReg) := .nil
  offsets : Verify.Table (MVReg × UInt64) := .nil
  joins : Verify.Table (List MVReg) := .nil
  back : List MVReg := []
  framed : List MVReg := []
  inLoop : Bool := false
  cold : Bool := false
  split : Bool := false

-- Normalize constant arithmetic introduced by instruction selection. The
-- resulting movImm has the existing base-free, zero spill-cost recipe.
private def literalOp (op : AluOp) (w : IntWidth) (a b : UInt64) (d : MVReg) :
    Option MSSAInstr := do
  let z ← match op with
    | .mul => some (a*b)
    | .add => some (a+b)
    | .sub => some (a-b)
    | _ => none
  return .movImm (w.trunc64 z) d

-- Cancel intermediate differences in the full word ring. In particular,
-- (a - k) + (k - b) does not need a materialized k or either partial result.
private def telescope (c : Scope) (x y d : MVReg) : Option MSSAInstr := do
  let (k,b) ← c.diffs.get y
  if let some (a,h) := c.diffs.get x then
    guard (h == k)
    return .alu .sub .u64 a b d
  let (a,h) ← c.offsets.get x
  guard (c.constants.get k == some h)
  return .alu .sub .u64 a b d

-- ISel encodes the unsigned word pattern of a sign-extendible imm32.
-- Subtract in the word ring first so cancellation also works across wrap.
private def immediate (op : AluOp) (x d : MVReg) (k : UInt64) : Option MSSAInstr := do
  if k == 0 then return .movReg x d
  guard (ISel.immediate .w64 op k)
  return .aluImm op .u64 (Int.ofNat k.toNat) x d

private def addConstant (c : Scope) (x d : MVReg) (k : UInt64) : Option MSSAInstr := do
  if k == 0 then return .movReg x d
  if let some (root,h) := c.offsets.get x then
    let folded := if h ≥ k then immediate .sub root d (h-k) else immediate .add root d (k-h)
    if folded.isSome then return ← folded
  immediate .add x d k

private def simplify (c : Scope) : MSSAInstr → Option MSSAInstr
  | .aluImm op w (.ofNat k) x d => do
    if let some a := c.constants.get x then return ← literalOp op w a (UInt64.ofNat k) d
    guard (w == .u64)
    if op == .add then return ← addConstant c x d (UInt64.ofNat k)
    guard (op == .sub && k == 0)
    return .movReg x d
  | .alu op w x y d => do
    if let (some a,some b) := (c.constants.get x,c.constants.get y) then
      return ← literalOp op w a b d
    guard (w == .u64)
    match op with
    | .sub =>
      if let some k := c.constants.get y then return ← immediate .sub x d k
      let (a,b) ← c.diffs.get y
      guard (a == x)
      return .movReg b d
    | .add =>
      if let some k := c.constants.get y then return ← addConstant c x d k
      if let some k := c.constants.get x then return ← addConstant c y d k
      telescope c x y d <|> telescope c y x d
    | _ => none
  | _ => none

mutual
private def hasCall : MSSAExpr → Bool
  | .call .. => true
  | .step _ n | .join _ _ n | .loop _ _ n => hasCall n
  | .jp _ _ b n | .spawn _ _ _ b n => hasCall b || hasCall n
  | .branch _ es => calls es
  | _ => false
private def calls : List MSSAExpr → Bool
  | [] => false
  | e::es => hasCall e || calls es
end

private def coldArms (inside cold : Bool) (es : List MSSAExpr) :=
  cold || (inside && es.any fun b => !hasCall b)

-- Only expose captures at binders whose incoming edges may need a split.
mutual
private def needsSplit (inside cold : Bool) : MSSAExpr → Bool
  | .call _ _ _ _ n => cold || needsSplit inside cold n
  | .step _ n | .join _ _ n => needsSplit inside cold n
  | .loop _ _ n => needsSplit true cold n
  | .jp _ _ b n | .spawn _ _ _ b n => needsSplit inside cold b || needsSplit inside cold n
  | .branch _ es => splitArms inside (coldArms inside cold es) es
  | _ => false
private def splitArms (inside cold : Bool) : List MSSAExpr → Bool
  | [] => false
  | e::es => needsSplit inside cold e || splitArms inside cold es
end

-- Free variables of a subtree include the actuals of any open continuation.
-- At a local binder its body already contributes these variables. Cut the
-- local back edge, as its captures are precisely the solution being computed.
-- For loop work alone, cut returns and jumps out of the loop, tracking
-- demand through identity copies so a forwarded result stays in the frame.
private def minus (xs ds : List Nat) := xs.filter (!ds.contains ·)
mutual
private def free (c : Scope) (work : Bool) : MSSAExpr → List MVReg
  | .step i n =>
    let tail := free c work n
    if work && (i matches .movReg ..) && !i.defs.any tail.contains then tail
    else i.uses.foldr List.insert (minus tail i.defs)
  | .call k xs ds _ n => (targetRegs k ++ xs).foldr List.insert (minus (free c work n) ds)
  | .join x ds n => (minus (free c work n) ds).insert x
  | .spawn _ xs d b n => (xs ++ (free c work b).erase d).foldr List.insert (free c work n)
  | .jp j ps b n =>
    (minus (free c work b) (ps.map Prod.fst)).foldr List.insert
      (free { c with joins := c.joins.put j [] } work n)
  | .loop xs ps b => xs.foldr List.insert (minus (free { c with back := [] } work b) (ps.map Prod.fst))
  | .branch q es => q.uses.foldr List.insert (freeArms c work es)
  | .jmp j xs =>
    let ys := c.joins.get j
    if work && ys.isNone then [] else xs.foldr List.insert (ys.getD [])
  | .contLoop xs => xs.foldr List.insert c.back
  | .tailCall k xs _ => (targetRegs k ++ xs).eraseDups
  | .ret xs _ => if work then [] else xs.eraseDups
  | .exit x => [x]
  | .trap => []
private def freeArms (c : Scope) (work : Bool) : List MSSAExpr → List MVReg
  | [] => []
  | e::es => (free c work e).foldr List.insert (freeArms c work es)
end

private abbrev Banks := Array (Option VClass)

private def fresh (c : Scope) (cs : Banks) (xs : List Nat) : Scope × Banks × MPorts := Id.run do
  let mut names := c.names
  let mut out := cs
  let mut ps := []
  for x in xs do
    let cl := (cs[x]?.join).getD .gpr
    names := names.put x out.size
    ps := (out.size,cl)::ps
    out := out.push (some cl)
  return ({ c with names },out,ps.reverse)

-- A join is in scope only in its continuation. Check this while reserving
-- a disjoint interval of names (join ids need not be dense or global).
mutual
private def joinBound (bound : Verify.Table Unit) (top : Nat) : MSSAExpr → Option Nat
  | .step _ n | .call _ _ _ _ n | .join _ _ n | .loop _ _ n => joinBound bound top n
  | .spawn _ _ _ b n => do joinBound bound (← joinBound bound top b) n
  | .jp j _ b n => do
    guard (bound.get j).isNone
    joinBound (bound.put j ()) (← joinBound bound (max top (j+1)) b) n
  | .jmp j _ => (bound.get j).map fun _ => top
  | .branch _ es => armBound bound top es
  | _ => some top
private def armBound (bound : Verify.Table Unit) (top : Nat) : List MSSAExpr → Option Nat
  | [] => some top
  | e::es => do armBound bound (← joinBound bound top e) es
end

private structure Dispatch where
  cond : MachCond
  index : Nat
  base : JoinId
  projections : List (List Nat)

private def dispatch? (j : JoinId) (ps : MPorts) (b : MSSAExpr) : Option Dispatch := do
  let .branch q es := b | none
  let [x] := q.uses | none
  let k ← ps.findIdx? (·.1 == x)
  let projections := es.map fun e =>
    let live := free {} false e
    (ps.zipIdx.filter (fun (p,_) => live.contains p.1)).map Prod.snd
  return ⟨q,k,j,projections⟩

private structure Specialization where
  classes : Banks
  next : JoinId
  used : Verify.Table Unit := .nil

private def project (xs ks : List Nat) := ks.filterMap (xs[·]?)

-- Reserve base for the residual dispatch and base+1+i for injection i.
-- Process the continuation first, so only reached injections get binders.
private def route (c : Scope) (s : Specialization) (j : JoinId) (xs : List Nat)
    (plan : Option Dispatch) : MSSAExpr × Specialization := Id.run do
  let xs := xs.map (nameOf c.names)
  let some t := plan | return (.jmp j xs,s)
  if let some i := (xs[t.index]? >>= c.constants.get >>= ISel.literalArm t.cond) then
    if let some ks := t.projections[i]? then
      let dst := t.base+1+i
      return (.jmp dst (project xs ks),{ s with used := s.used.put dst () })
  return (.jmp j xs,{ s with used := s.used.put t.base () })

-- Coproduct beta. For mixed input the original branch forwards to the
-- same arm binders as the constant edges, never cloning an SSA definition.
mutual
private def specialize (c : Scope) (env : Verify.Table Dispatch) (s : Specialization)
    (e : MSSAExpr) : MSSAExpr × Specialization :=
  let v := nameOf c.names
  match e with
  | .step i n =>
    let c := match i with
      | .movImm k d => { c with constants := c.constants.put d k }
      | _ => c
    let (n,s) := specialize c env s n
    (.step (renameUses v i) n,s)
  | .call k xs ds a n =>
    let (n,s) := specialize c env s n
    (.call (renameTarget v k) (xs.map v) ds a n,s)
  | .join h ds n =>
    let (n,s) := specialize c env s n
    (.join (v h) ds n,s)
  | .spawn f xs d a b =>
    let (a,s) := specialize c env s a
    let (b,s) := specialize c env s b
    (.spawn f (xs.map v) d a b,s)
  | .loop xs ps b =>
    let (b,s) := specialize c env s b
    (.loop (xs.map v) ps b,s)
  | .jp j ps b n =>
    match dispatch? s.next ps b with
    | none =>
      let (b,s) := specialize c env s b
      let (n,s) := specialize c env s n
      (.jp j ps b n,s)
    | some t =>
      let (n,s) := specialize c (env.put j t) { s with next := s.next+1+t.projections.length } n
      match b with
      | .branch q es =>
        let vs := ps.map Prod.fst
        let (plans,s) := t.projections.zipIdx.foldl (fun (plans,s) (ks,i) =>
          let id := t.base+1+i
          if (s.used.get id).isNone then (none::plans,s) else
            let xs := project vs ks
            let (inner,cs,ports) := fresh c s.classes xs
            (some (inner,id,ports,xs)::plans,{ s with classes := cs })) ([],s)
        let plans := plans.reverse
        let (arms,s) := specializeArms c env s (plans.map (·.map Prod.fst)) es
        let pairs := plans.zip arms
        let residual := if (s.used.get t.base).isNone then n else
          .jp j ps (.branch (renameCond v q) (pairs.map fun
            | (some (_,id,_,xs),_) => .jmp id xs
            | (none,a) => a)) n
        (pairs.foldl (fun tail (plan,a) => match plan with
          | some (_,id,ports,_) => .jp id ports a tail
          | none => tail) residual,s)
      | _ => (.jp j ps b n,s)
  | .branch q es =>
    let (es,s) := specializeArms c env s [] es
    (.branch (renameCond v q) es,s)
  | .jmp j xs => route c s j xs (env.get j)
  | .contLoop xs => (.contLoop (xs.map v),s)
  | .tailCall k xs a => (.tailCall (renameTarget v k) (xs.map v) a,s)
  | .ret xs a => (.ret (xs.map v) a,s)
  | .exit x => (.exit (v x),s)
  | .trap => (.trap,s)
private def specializeArms (c : Scope) (env : Verify.Table Dispatch) (s : Specialization)
    (contexts : List (Option Scope)) : List MSSAExpr → List MSSAExpr × Specialization
  | [] => ([],s)
  | e::es =>
    let (e,s) := specialize (contexts.head?.join.getD c) env s e
    let (es,s) := specializeArms c env s contexts.tail es
    (e::es,s)
end

private def specializeJoins (cs : Banks) (e : MSSAExpr) : MSSAExpr × Banks :=
  match joinBound .nil 0 e with
  | some (n+1) =>
    let (e,s) := specialize {} .nil { classes := cs, next := n+1 } e
    (e,s.classes)
  | _ => (e,cs)

-- Constants already have a call-independent home and need no added ports.
private def captures (c : Scope) (e : MSSAExpr) (ds : List Nat) :=
  (free c false e).filter fun x =>
    !ds.contains x && !c.framed.contains x && (c.constants.get (nameOf c.names x)).isNone

-- Finish independent reductions of the old accumulators before updating
-- them. Only commute pure lane additions past a dot/add pair. With unique
-- SSA definitions, testing both outputs excludes every dependence.
private def sinkDot (dot add : MSSAInstr) (t d : MVReg) : MSSAExpr → MSSAExpr
  | .step (i@(.simdOp (.bin .add _) xs _ _)) n =>
    if xs.contains t || xs.contains d then .step dot (.step add (.step i n))
    else .step i (sinkDot dot add t d n)
  | n => .step dot (.step add n)

private def emitStep (i : MSSAInstr) (n : MSSAExpr) : MSSAExpr :=
  match i,n with
  | .simdOp (.dot4 ..) _ t _, .step (add@(.simdOp (.bin .add _) xs d _)) b =>
    if xs.contains t then sinkDot i add t d b else .step i n
  | _,_ => .step i n

mutual
private def prepare (c : Scope) (cs : Banks) (e : MSSAExpr) : MSSAExpr × Banks :=
  let v := nameOf c.names
  match e with
  | .step i n =>
    let i := renameUses v i
    let i := (simplify c i).getD i
    let copy := match i with
      | .movReg x d | .simdOp (.bitcast ..) [x] d _ =>
        if (c.inLoop || c.split) && cs[x]? == cs[d]? then some (x,d) else none
      | _ => none
    let c := match i with
      | .aluImm .sub .u64 (.ofNat k) x d =>
        -- Both subtractions and cancellation live in ℤ/(2^64), including wraparound.
        let (root,h) := (c.offsets.get x).getD (x,0)
        { c with offsets := c.offsets.put d (root,h + UInt64.ofNat k) }
      | .alu .sub .u64 x y d => { c with diffs := c.diffs.put d (x,y) }
      | .movImm a x => { c with constants := c.constants.put x a }
      | _ => match copy with
        | some (x,d) => { c with names := c.names.put d x }
        | none => c
    let (b,cs) := prepare c cs n
    (if copy.isSome then b else emitStep i b,cs)
  | .call k xs ds a n =>
    let live := if c.cold then captures c n ds else []
    let (inner,cs,ps) := fresh c cs live
    let (b,cs) := prepare inner cs n
    let tail := MSSAExpr.call (renameTarget v k) (xs.map v) ds a b
    ((live.zip ps).foldr (fun (x,d,_) t => .step (.movReg (v x) d) t) tail,cs)
  | .join h ds n =>
    let (b,cs) := prepare c cs n
    (.join (v h) ds b,cs)
  | .spawn f xs d b n =>
    let (b,cs) := prepare c cs b
    let (n,cs) := prepare c cs n
    (.spawn f (xs.map v) d b n,cs)
  | .jp j ps b n =>
    let ys := if c.split && needsSplit c.inLoop c.cold n then captures c b (ps.map Prod.fst) else []
    let (inner,cs,more) := fresh c cs ys
    let (b,cs) := prepare inner cs b
    let (n,cs) := prepare { c with joins := c.joins.put j ys } cs n
    (.jp j (ps ++ more) b n,cs)
  | .loop xs ps b =>
    let loop := { c with inLoop := true, back := [] }
    let live := if c.split && needsSplit true c.cold b then captures loop b (ps.map Prod.fst) else []
    -- Exit-only captures keep their outer name even at nested calls and
    -- joins. Ordinary liveness still sees them across every back edge.
    let used := if live.isEmpty then [] else free {} true b
    let (ys,exits) := live.partition used.contains
    let (inner,cs,more) := fresh loop cs ys
    let (b,cs) := prepare { inner with back := ys, framed := exits ++ c.framed } cs b
    (.loop ((xs ++ ys).map v) (ps ++ more) b,cs)
  | .branch q es =>
    let cold := coldArms c.inLoop c.cold es
    let (es,cs) := prepareArms { c with cold } cs es
    let q := renameCond v q
    let q := match q with
      | .cmpReg op x y w neg =>
        match c.constants.get y with
        | some a => if a.toNat < 2^31 then MachCond.cmpImm op x a.toNat w neg else q
        | none => q
      | _ => q
    (.branch q es,cs)
  | .jmp j xs => (.jmp j ((xs ++ (c.joins.get j).getD []).map v),cs)
  | .contLoop xs => (.contLoop ((xs ++ c.back).map v),cs)
  | .tailCall k xs a => (.tailCall (renameTarget v k) (xs.map v) a,cs)
  | .ret xs a => (.ret (xs.map v) a,cs)
  | .exit x => (.exit (v x),cs)
  | .trap => (.trap,cs)
private def prepareArms (c : Scope) (cs : Banks) : List MSSAExpr → List MSSAExpr × Banks
  | [] => ([],cs)
  | e::es =>
    let (e,cs) := prepare c cs e
    let (es,cs) := prepareArms c cs es
    (e::es,cs)
end

end RegAlloc

private def erased (f : CapMachFunc) (b : MSSAExpr) (cs : Array (Option VClass)) : MSSAFunc :=
  { id := f.id, cc := f.cc, abi := f.abi, params := f.params, classes := cs, firstSplit := f.classes.size
    feats := f.paramCaps.filterMap fun | (_, .feat x) => some x | _ => none
    numVals := f.numVals, depRegs := f.depRegs, body := b, spilledExpr := b, roRemat := b.recipes }

private def rawBody (f : CapMachFunc) : MSSAExpr :=
  (dceMut f.depRegs (Array.replicate f.classes.size false) (eraseMut f.body)).1

-- Skip rebuilding functions with no potential split, constant or dot.
mutual
private def candidate : MSSAExpr → Bool
  | .step (.movImm ..) _ | .step (.simdOp (.dot4 ..) ..) _
  | .step (.aluImm .add .u64 ..) _ | .step (.aluImm .sub .u64 0 ..) _ => true
  | .loop _ _ n => RegAlloc.hasCall n || candidate n
  | .step _ n | .join _ _ n | .call _ _ _ _ n => candidate n
  | .jp _ _ b n | .spawn _ _ _ b n => candidate b || candidate n
  | .branch _ es => candidates es
  | _ => false
private def candidates : List MSSAExpr → Bool
  | [] => false
  | e::es => candidate e || candidates es
end

def eraseFunc (f : CapMachFunc) : MSSAFunc :=
  let b := rawBody f
  if !f.depRegs.isEmpty || !candidate b then erased f b f.classes else
    let (b,classes) := RegAlloc.specializeJoins f.classes b
    let (body,cs) := RegAlloc.prepare { split := RegAlloc.needsSplit false false b } classes b
    { erased f (dceMut [] (Array.replicate cs.size false) body).1 cs with
      firstSplit := classes.size, specialized := classes.size != f.classes.size }

def eraseProg (p : CapMachProg) : MSSAProg :=
  { arch := p.arch, funcs := p.funcs.map fun f => erased f (rawBody f) f.classes
    statics := p.statics, externs := p.externs, main := p.main, deadArms := p.deadArms }

end LambekBackend
