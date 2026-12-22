import LambekBackend.Native.CapMachIR
import LambekSpec.Passes.Local
import LambekBackend.Native.VecAArch64
import LambekBackend.EncodeX86

namespace LambekBackend
open LambekSpec

namespace ISel
abbrev Code := List CapMachInstr

/-- At the native boundary pointers and integers are word-sized bit patterns.
The largest arm determines the physical storage of an overlaid slot. -/
def wider : VClass → VClass → VClass
  | .gpr, y => y
  | x, .gpr => x
  | .float, y => y
  | x, .float => x
  | .vec a, .vec b => .vec (if a.byteSize < b.byteSize then b else a)

def slotClass (ps : PackTable) : Nat → PackId → Nat → VClass
  | 0, _, _ => .gpr
  | n+1, k, i =>
    match ps.lookup? k with
    | none => .gpr
    | some pd => pd.arms.foldl (fun c (arm : PackArm) =>
      wider c (match arm.valTypes[i]? with
        | some (.bits (.vec s)) => .vec s.width
        | some (.bits (.float _)) => .float
        | some (.packSlot id _ _ j ..) => slotClass ps n id j
        | _ => .gpr)) .gpr

def valClass (p : Prog) (t : ValTy PoolRef) : Option VClass :=
  if t.isZeroSlot then none else
    match t with
    | .bits (.vec s) => some (.vec s.width)
    | .bits (.float _) => some .float
    | .packSlot k _ _ i .. => some (slotClass p.packs p.packs.length k i)
    | _ => some .gpr

def valClasses (p : Prog) (ts : List (ValTy PoolRef)) :=
  ts.filterMap (valClass p)

def funcABI (arch : ArchId) (p : Prog) (f : Func) :=
  callABI arch f.cc (valClasses p (f.paramVals.map Prod.snd)) (valClasses p f.retVals)

/-- Spatial restriction, reassembly and representation casts preserve the
cell name (Verify.rerange, appendMem, castMem, ptrSplit and ptrJoin). Only
existential control ports can give the same authority a different name. -/
structure CellUses where
  blocked : Verify.Table Unit := .nil
  links : List (CellVar × CellVar) := []
  callees : List FuncId := []

namespace CellUses

def block (u : CellUses) (c : CellVar) : CellUses :=
  { u with blocked := u.blocked.put c () }

def escape (u : CellUses) (σ : CallSubst) : CellUses :=
  σ.cells.foldl (fun s z => s.block z.2) u

def forbid (u : CellUses) (ft : FuncTypes) (k : CapVar) : CellUses :=
  match ft.capTy k with
  | some (.mem _ c ..) | some (.pad c ..) | some (.tagTok _ _ c ..)
  | some (.base c ..) | some (.reclaim _ _ c ..) | some (.stackFrame c ..)
  | some (.atomic _ c ..) => u.block c
  | some (.threadHandle _ _ σ) => u.escape σ
  | some (.poolCap ..) | some (.poolDead ..) | some (.brand ..) | some (.packCap ..)
  | some (.stackTop ..) | some (.effect ..) | some (.feat ..) | some (.opaque ..)
  | none => u

def forbidAll (u : CellUses) (ft : FuncTypes) (ks : List CapVar) :=
  ks.foldl (fun s k => s.forbid ft k) u

def reference (u : CellUses) (id : FuncId) : CellUses :=
  if u.callees.contains id then u else { u with callees := id :: u.callees }

def step (ft : FuncTypes) (u : CellUses) : Instr → CellUses
  | .pure .. => u
  | .mem m => match m with
    | .store _ _ k .. | .put _ _ k .. | .take _ _ k .. | .putTag _ _ _ _ k _ =>
      u.forbid ft k
    | .freeCell _ b m | .popStack _ _ b m _ => (u.forbid ft b).forbid ft m
    | .mkPack _ _ _ _ w _ _ _ _ _ cs => (u.escape w.toCallSubst).forbidAll ft cs
    | .mkFnPtr _ fn _ => u.reference fn
    | .load .. | .splitCut .. | .splitIdxPos .. | .lenJoin .. | .lenBytes ..
    | .oneLen .. | .zeroLen .. | .ptrSplit .. | .ptrJoin .. | .ptrField ..
    | .staticPtr .. | .pushStack .. | .mkClosure .. | .openPack .. => u
  | .ghost g => match g with
    | .deposit _ _ _ k _ | .reclaimUninit _ k _ | .redeem _ k _
    | .promoteAtomic _ _ k .. | .demoteAtomic _ _ k ..
    | .dropMem k _ | .dropTag k _ | .padUninit k _ | .uninitPad k .. => u.forbid ft k
    -- These only change a view, split/reassemble shares, or act on
    -- unrelated authorities. emptyMem requires an empty interval.
    | .castPosVal .. | .castPosCap .. | .alignWeaken .. | .alignStep ..
    | .memSplit .. | .joinMem .. | .splitCap .. | .joinCap .. | .dupImm ..
    | .dropImm .. | .splitFields .. | .joinFields .. | .splitUninitVariant ..
    | .joinVariant .. | .castMem .. | .uncastMem .. | .emptyMem .. | .brandNew ..
    | .dropBrand .. | .poolNew .. | .staticCap .. | .joinReclaim ..
    | .reclaimSplit .. | .poolDestroy .. => u
  | .effect e => match e with
    | .atomicLoad _ _ _ _ _ k .. | .atomicStore _ _ _ _ _ _ k ..
    | .atomicRmw _ _ _ _ _ _ _ _ k _ | .atomicCas _ _ _ _ _ _ _ _ _ _ _ k ..
    | .atomicWaitEq _ _ _ _ k _ => u.forbid ft k
    | .ioEmit .. | .mmioLoad .. | .mmioStore .. | .fence .. | .cpuRelax .. => u

def branch (ft : FuncTypes) (u : CellUses) : NarrowCond → CellUses
  | .brSpawn fn _ cs _ _ _ _ σ => ((u.reference fn).escape σ).forbidAll ft cs
  | .brMatch .. | .brOpenPack .. | .brAllocCell .. | .brHasFeat .. | .brSwitch ..
  | .brNz .. | .brLt .. | .brLe .. | .brUnconsLen .. | .brTakeBytes .. | .brLtIdx ..
  | .brAdj .. | .brAligned .. | .brDivLen .. | .brPoolCastPod .. => u

def connect (u : CellUses) (w : ExistsWits) := { u with links := w.cells ++ u.links }

mutual
def scan (ft : FuncTypes) (u : CellUses) : Expr → CellUses
  | .step i n => scan ft (step ft u i) n
  | .call k _ cs _ ds σ q n =>
    let u := match k with | .direct id => u.reference id | _ => u
    let u := q.cells.foldl block (u.escape σ)
    scan ft (u.forbidAll ft (cs ++ ds)) n
  | .threadJoin _ k _ ds q n => scan ft ((q.cells.foldl block u).forbidAll ft (k::ds)) n
  | .tailCall _ _ cs σ _ => (u.escape σ).forbidAll ft cs
  | .jp _ _ _ _ b n => scan ft (scan ft u b) n
  | .loop _ _ w _ _ _ n => scan ft (u.connect w) n
  | .branch q es => scanArms ft (branch ft u q) es
  | .jmp _ _ _ w | .contLoop _ _ w => u.connect w
  | .ret .. | .exit .. | .trap .. => u

def scanArms (ft : FuncTypes) (u : CellUses) : List Expr → CellUses
  | [] => u
  | e::es => scanArms ft (scan ft u e) es
end

-- A simple path has at most as many edges as the witness list.
private def close (edges : List (CellVar × CellVar)) (bad : Verify.Table Unit) :
    Nat → Verify.Table Unit
  | 0 => bad
  | n+1 =>
    let (b,changed) := edges.foldl (fun (t,changed) (x,y) =>
      match t.get x,t.get y with
      | some _,none => (t.put y (),true)
      | none,some _ => (t.put x (),true)
      | _,_ => (t,changed)) (bad,false)
    if changed then close edges b n else b

def immutableCells (u : CellUses) (ft : FuncTypes) : Verify.Table Unit :=
  let bad := close u.links u.blocked u.links.length
  ft.cs.foldl (fun t k => match k with
    | .mem _ c .. => if (bad.get c).isNone then t.put c () else t
    | _ => t) Verify.Table.nil

-- A singleton source slice omits direct targets. Retain just the type
-- interfaces read by FuncTypes.build, including imported thread handles.
def interfaces (u : CellUses) (env : Verify.Env) (ft : FuncTypes) (self : FuncId) :=
  let refs := ft.cs.foldl (fun s k => match k with
    | .threadHandle _ fn _ => s.reference fn
    | _ => s) u
  refs.callees.filterMap fun id => do
    guard (id != self)
    let f ← env.functions.get id
    return (id,f.cc,Verify.signature f)

end CellUses

def readOnlyPtrs (facts : RichFacts.FuncFacts) (cells : Verify.Table Unit) :=
  facts.staticLoadPtrs ++ facts.roPoolPtrs ++ facts.valFacts.filterMap fun (r,v) =>
    match v.ty with
    | .ptr _ (.cell c) .. => (cells.get c).map fun _ => r
    | _ => none

structure Context where
  p : Prog
  arch : ArchId
  ft : FuncTypes
  facts : RichFacts.FuncFacts
  immutable : Verify.Table Unit := .nil
  abi : CallABI
  dead : DeadSites
  certLive : CertLivePlan := []
  keepAlways : Bool := false
  revPath : BranchPath := []
  aliases : Verify.Table MVReg := .nil
  constants : Verify.Table UInt64 := .nil
  boolRegs : Verify.Table Unit := .nil
  ranges : Passes.BitRange.Facts := {}
  loopFixed : List Bool := []
  loopJoins : Option (Verify.Table (List MVReg × MachCond × List Bool)) := none
  zeroVectors : List (SimdWidth × MVReg) := []
  addresses : Verify.Table AddrMode := .nil
  scaled : Verify.Table (MVReg × Nat) := .nil
  stackFrames : List (CapVar × Nat) := []

-- Scalar replay and explicit branch plans retain their structural selection.
private def Context.canFold (c : Context) :=
  !c.keepAlways && c.certLive.isEmpty && c.dead.isEmpty

def Context.child (c : Context) (i : Nat) : Context :=
  if c.certLive.isEmpty then c else { c with revPath := i::c.revPath }

def Context.certifiedArm (c : Context) : Option Nat := do
  guard (!c.certLive.isEmpty)
  let path := c.revPath.reverse
  let (_,_,arm) ← c.certLive.find? fun (id,p,_) => id == c.facts.id && p == path
  return arm

/-- A join, loop or position cast can rebind a frame capability. Its
fresh stack name survives substitution, even if its cell is renamed. -/
def Context.stackSlot (c : Context) (frame : CapVar) : Option Nat := do
  let (top,slot) ← c.stackFrames.head?
  if frame != top then
    let .stackFrame _ _ _ _ _ _ _ s ← c.ft.capTy frame | none
    let .stackFrame _ _ _ _ _ _ _ t ← c.ft.capTy top | none
    guard (s == t)
  return slot

-- Aliases are lexical and store the final machine register. Source types
-- stay indexed by the original SSA name, machine facts by its representative.
def Context.resolve (c : Context) (r : VReg) : MVReg := (c.aliases.get r).getD r

def Context.cls (c : Context) (r : VReg) := c.ft.valTy r >>= valClass c.p
def Context.live (c : Context) (rs : List VReg) :=
  rs.filterMap fun r => (c.cls r).map fun _ => c.resolve r
def Context.ports (c : Context) (vs : ValPorts) : MPorts :=
  vs.filterMap fun (r,t) => (valClass c.p t).map (r,·)
def Context.dep (c : Context) (r : VReg) := (c.ft.valTy r).any ValTy.isDep
def Context.width (c : Context) (r : VReg) : IntWidth :=
  match c.ft.valTy r with
  | some (.bits (.int w)) => w
  | _ => c.p.wordWidth.intWidth

-- Only word refinements and their prefix lengths forget to an identity.
-- Preserve an explicit edge for either endpoint of a dependency.
private def Context.wordIdentity (c : Context) (r d : VReg) (rest : Code := []) : Context × Code :=
  let x := c.resolve r
  if c.dep r || c.dep d || c.width r != c.p.wordWidth.intWidth then (c,.movReg x d :: rest)
  else ({ c with aliases := c.aliases.put d x },rest)

def Context.target (c : Context) : CallTarget → MCallTarget
  | .indirect r => .indirect (c.resolve r)
  | .closure r => .closure (c.resolve r)
  | k => k

def Context.args (c : Context) (k : CallTarget) (xs : List VReg) :=
  match k with
  | .closure self => c.resolve self :: c.live xs
  | _ => c.live xs

def Context.targetABI (c : Context) (k : CallTarget) : Option CallABI := do
  let (cc,hidden,sig) ← match k with
    | .direct id => do
      let f ← c.p.lookupFunc? id
      pure (f.cc,[],Verify.signature f)
    | .extern id => do
      let e ← c.p.lookupExtern? id
      pure (e.cc,[],e.sig)
    | .indirect r => do
      let .fnPtr i ← c.ft.valTy r | none
      pure (CallConv.fast,[],← c.p.sigs.lookup? i)
    | .closure r => do
      let .closure _ i .. ← c.ft.valTy r | none
      pure (CallConv.fast,[VClass.gpr],← c.p.sigs.lookup? i)
  return callABI c.arch cc (hidden ++ valClasses c.p sig.paramVals) (valClasses c.p sig.retVals)

-- Verify.bindV requires the next dense SSA name and V1.bind checks
-- freshness on every path. Siblings inherit the same incoming context,
-- so no other definition can inherit a comparison fact.
def Context.observe (c : Context) : CapMachInstr → Context
  | .aluImm .mul w (.ofNat k) r d =>
    if w != c.p.wordWidth.intWidth then c else
    let c := { c with scaled := c.scaled.put d (r,k) }
    match c.constants.get r with
    | some v => { c with constants := c.constants.put d (w.trunc64 (v * UInt64.ofNat k)) }
    | none => c
  | .ptrEq _ _ d => { c with boolRegs := c.boolRegs.put d () }
  | .aluImm .xor _ (.ofNat 1) x d =>
    if c.canFold && (c.boolRegs.get x).isSome then { c with boolRegs := c.boolRegs.put d () }
    else c
  | .alu op _ _ _ d | .aluImm op _ _ _ d =>
    if MachCond.isComparison op then { c with boolRegs := c.boolRegs.put d () } else c
  | .movImm n d => { c with constants := c.constants.put d n }
  | .movReg r d =>
    let c := if (c.boolRegs.get r).isSome then { c with boolRegs := c.boolRegs.put d () } else c
    let c := match c.constants.get r with
      | some v => { c with constants := c.constants.put d v }
      | none => c
    let c := match c.scaled.get r with
      | some v => { c with scaled := c.scaled.put d v }
      | none => c
    match c.addresses.get r with
    | some a => { c with addresses := c.addresses.put d a }
    | none => c
  | .leaAddr a d => { c with addresses := c.addresses.put d a }
  | .stackAlloc slot _ _ d => { c with addresses := c.addresses.put d (.stackSlot slot 0) }
  | _ => c

def Context.addr (c : Context) (r : MVReg) (off : Nat := 0) : AddrMode :=
  let n := Int.ofNat off
  let base := c.resolve r
  if c.dep r then .baseDisp base n else
  match c.addresses.get base with
  | some (.baseDisp b d) => .baseDisp b (d+n)
  | some (.ripStatic k d) => .ripStatic k (d+n)
  | some (.stackSlot k d) => .stackSlot k (d+n)
  | some (.sib b i s d) =>
    match c.arch with
    | .x86_64 => .sib b i s (d+n)
    | .aarch64 | .thumbv8m | .riscv32 | .armv6 =>
      if d+n = 0 then .sib b i s 0 else .baseDisp base n
  | none => .baseDisp base n

/-- A64 and A32 further restrict the scales formed by `offsetCode` by access
size. Keep the defining LEA available when the memory instruction cannot fold it. -/
def Context.accessAddr (c : Context) (r off bytes : Nat) : AddrMode :=
  let a := c.addr r off
  match c.arch with
  | .x86_64 | .thumbv8m | .riscv32 => a
  | .aarch64 | .armv6 =>
    match a with
    | .sib _ _ k _ =>
      if c.arch.supportsIndexedScale bytes k then a else .baseDisp (c.resolve r) (Int.ofNat off)
    | _ => a

def Context.atomicAddr (c : Context) (r : Nat) : AddrMode :=
  match c.arch with
  | .x86_64 => c.addr r
  | .aarch64 | .thumbv8m | .riscv32 | .armv6 => .baseDisp (c.resolve r) 0

def Context.readOnly (c : Context) (r cap : Nat) : Bool :=
  match c.ft.valTy r, c.ft.capTy cap with
  | some (.ptr _ (.cell i) ..), some (.mem _ j ..) => i == j && (c.immutable.get i).isSome
  | some (.ptr _ (.pool .static _) ..), some (.poolCap .static ..) => true
  | some (.ptr _ (.pool (.var i) _) ..), some (.poolCap (.var j) _ (.ro _)) => i == j
  | _, _ => false

def Context.info (c : Context) (ptr off : Nat) (cs : List CapVar)
    (scope : SyncScope := .system) (weak := false) : MemInfo :=
  let natural := match c.ft.valTy ptr with
    | some (.ptr t ..) => (t.align? c.p.wordWidth c.p.schema).getD 1
    | _ => 1
  let a := max natural ((c.facts.alignFacts.lookup ptr).getD 1)
  ⟨ptr,if off == 0 then a else Nat.gcd a off,cs,scope,weak,c.arch.wordWidth,.gpr⟩

def Context.move (c : Context) (src dst : MVReg) : CapMachInstr :=
  if c.cls src == c.cls dst then .movReg (c.resolve src) dst else .slotCast (c.resolve src) dst

def Context.moves (c : Context) (xs ds : List MVReg) : Code :=
  (xs.zip ds).map fun (x,d) => c.move x d

/-- Granlund–Montgomery with the implicit high multiplier bit.
For magnitude n, k = ceil(log₂ n), M = ceil(2^(bits+k)/n).
Compute h = mulhi(x,magic), then ((x-h)/2+h) >> (k-1).
k = 0 is identity. Signed division uses unsigned magnitudes and restores
the sign, including wrapping MIN / -1. -/
def magnitude (ww : WordWidth) (signed : Bool) (x : UInt64) : Nat :=
  if signed && x.toNat ≥ ww.halfAddr then ww.maxAddr - x.toNat else x.toNat

def constantDiv (ww : WordWidth) (d : UInt64) (rem signed : Bool) (x dst : MVReg) : CapMachInstr :=
  let n := magnitude ww signed d
  let k := if n ≤ 1 then 0 else (n-1).log2 + 1
  let m := (2^(ww.bitWidth+k) + n - 1) / n
  .divConst d (UInt64.ofNat (m - ww.maxAddr)) (UInt64.ofNat k) rem signed x dst

def evalDivConst (ww : WordWidth) (d magic shift : UInt64) (rem signed : Bool) (x : UInt64) : UInt64 :=
  let a := magnitude ww signed x
  let h := (evalAluOp .umulhi ww.intWidth (UInt64.ofNat a) magic).toNat
  let q := if shift.toNat == 0 then a else ((a-h)/2 + h) >>> (shift.toNat-1)
  let v := if rem then a - q * magnitude ww signed d else q
  let neg := signed && (decide (x.toNat ≥ ww.halfAddr) != (!rem && d.toNat ≥ ww.halfAddr))
  UInt64.ofNat ((if neg then ww.maxAddr-v else v) % ww.maxAddr)

def powerOfTwo (n : Nat) := n != 0 && n &&& (n-1) == 0

def signedWord (ww : WordWidth) (n : Nat) : Int :=
  if n < ww.halfAddr then Int.ofNat n else Int.ofNat n - Int.ofNat ww.maxAddr

def immediate (ww : WordWidth) (op : AluOp) (n : UInt64) : Bool :=
  let v := n.toNat
  match op with
  | .umulhi | .smulhi => false
  | .shl | .shr | .sar | .rol | .ror => true
  | .and => v < 2^32 || X86.fits32 (signedWord ww v)
  | .mul => powerOfTwo v || X86.fits32 (signedWord ww v)
  | _ => X86.fits32 (signedWord ww v)

-- A low mask is the identity on its range. Outside that range x86
-- has a non-destructive zero extension for each narrow projection.
private def maskCode (c : Context) (a b x y d : MVReg) : Option CapMachInstr := do
  guard (c.canFold && !c.dep a && !c.dep b)
  let (r,n) ← match c.constants.get y with
    | some n => some (x,n)
    | none => (c.constants.get x).map (y,·)
  if powerOfTwo (n.toNat + 1) && c.ranges.maxVal r ≤ n.toNat then
    return .movReg r d
  guard (c.arch == .x86_64)
  if n == IntWidth.u8.mask then return .unop (.trunc .u8) r d
  if n == IntWidth.u16.mask then return .unop (.trunc .u16) r d
  guard (n == IntWidth.u32.mask && c.width a == .u64)
  return .unop (.trunc .u32) r d

def pureCode (c : Context) (d : MVReg) : PureOp → List MVReg → Option Code
  | .const w v, [] => some [.movImm (w.trunc64 v) d]
  | .unop (.trunc w), [x] =>
    let x := c.resolve x
    let fits := c.canFold && c.ranges.maxVal x ≤ w.mask.toNat
    some [if fits || (c.boolRegs.get x).isSome then .movReg x d else .unop (.trunc w) x d]
  | .unop op, [x] => some [.unop op (c.resolve x) d]
  | .toWord, [x] | .ptrAddr, [x] => some [.movReg (c.resolve x) d]
  | .ptrEq, [x,y] => some [.ptrEq (c.resolve x) (c.resolve y) d]
  | .select w, [b,x,y] => some [.select w (c.resolve b) (c.resolve x) (c.resolve y) d]
  | .simd op cs, args => some ((if cs.isEmpty then [] else [.capEdge cs []]) ++
      [.simdOp op (args.map c.resolve) d (Verify.simdFeatures op)])
  | .alu op, [a,b] =>
    let x := c.resolve a
    let y := c.resolve b
    if let some i := (if op == .and then maskCode c a b x y d else none) then some [i]
    else
      let fits := fun n => immediate c.p.wordWidth op n ||
        (c.arch == .aarch64 && op == .and && powerOfTwo (n.toNat + 1))
      match (c.constants.get y).filter fits with
      | some n => some [.aluImm op (c.width a) (Int.ofNat n.toNat) x d]
      | none =>
        let lhs := match op with
          | .add | .mul | .and | .or | .xor | .eq => c.constants.get x
          | _ => none
        match lhs.filter fits with
        | some n => some [.aluImm op (c.width b) (Int.ofNat n.toNat) y d]
        | none => some [.alu op (c.width a) x y d]
  | .divNz rem signed, [a,b] =>
    let x := c.resolve a
    let y := c.resolve b
    match c.constants.get y with
    | some n => if n.toNat == 0 then none else some [constantDiv c.p.wordWidth n rem signed x d]
    | none => some [.divNz rem signed x y d]
  | _, _ => none

def ghostCode (c : Context) (g : GhostOp) : Code :=
  .capGhost g :: match g with
    | .castPosVal d _ r _ | .castMem _ d r .. | .uncastMem d r _ | .deposit d _ r .. =>
      if (c.cls d).isSome then [.movReg (c.resolve r) d] else []
    | _ => []

def fields (ww : WordWidth) (sc : Schema) : Nat → {P : Type} → Nat → ElemTy P → Option (List (Nat × BitsRep))
  | 0, _, _, _ => none
  | n+1, _, off, t => do
    match t with
    | .bits b _ => return [(off,b)]
    | .pack _ _ reps => return (List.range reps.length).map fun j => (off + j*ww.byteWidth,.int ww.intWidth)
    | .data tid _ =>
      let cl ← sc.lookup? tid
      let [arm] := cl.arms | none
      return (← arm.fields.mapM fun f => fields ww sc n (off + f.off) f.ty).flatten

def transfer (c : Context) (write : Bool) (ptr cap : Nat) (extra vs : List Nat) :
    Option Code := do
  let .ptr t .. ← c.ft.valTy ptr | none
  let fs ← fields c.p.wordWidth c.p.schema (c.p.schema.length+1) 0 t
  guard (fs.length == vs.length)
  return (vs.zip fs).map fun (r,off,b) =>
    let info := { c.info ptr off (cap::extra) with valueClass := (c.cls r).getD .gpr }
    let ro := c.readOnly ptr cap
    let dep := c.dep ptr || c.dep r
    let addr := c.accessAddr ptr off b.byteSize
    match b with
    | .vec sh => if write then .storeVec sh.width addr (c.resolve r) info
      else .loadVec sh.width addr r ro dep info
    | .int w => if write then .store w addr (c.resolve r) info else .load w addr r ro dep info
    | .float f =>
      let w := match f with | .f32 => IntWidth.u32 | .f64 => .u64
      if write then .store w addr (c.resolve r) info else .load w addr r ro dep info

def edge (xs ys : List CapVar) : Code :=
  if xs.isEmpty && ys.isEmpty then [] else [.capEdge xs ys]

def splitIndex (ww : WordWidth) (tmp i len post : MVReg) : Code :=
  [.alu .sub ww.intWidth len i tmp, .aluImm .sub ww.intWidth 1 tmp post]

def offsetCode (c : Context) (tmp ptr idx stride dst : Nat) : Code :=
  let idx := c.resolve idx
  match c.constants.get idx with
  | some v => [.leaAddr (c.addr ptr (v.toNat * stride)) dst]
  | none =>
    let (r,s) := match c.scaled.get idx with
      | some (r,k) => (r,k*stride)
      | none => (idx,stride)
    let fold := match c.arch with
      | .x86_64 | .thumbv8m | .riscv32 | .armv6 => [1,2,4,8].contains s
      | .aarch64 => [1,2,4,8,16].contains s
    if fold then [.leaAddr (.sib (c.resolve ptr) r s 0) dst]
    else [.aluImm .mul c.p.wordWidth.intWidth (Int.ofNat stride) idx tmp,
          .alu .add c.p.wordWidth.intWidth (c.resolve ptr) tmp dst]

def memory (c : Context) (tmp : Nat) (op : MemOp) : Option (Context × Code) := do
  let ww := c.p.wordWidth
  let w := ww.intWidth
  match op with
  | .load p _ k ts f ds out =>
    return (c,(← transfer c false p k (ts ++ f.toList) ds) ++ edge [] (out.bind Prod.snd).toList)
  | .take p _ k m ts f ds out =>
    return (c,(← transfer c false p k (ts ++ f.toList) ds) ++ edge [k] (m::(out.bind Prod.snd).toList))
  | .store p _ k ts f xs => return (c,← transfer c true p k (ts ++ f.toList) xs)
  | .put p _ k m ts f xs extra =>
    return (c,(← transfer c true p k (ts ++ f.toList ++ extra.toList) xs) ++
      edge (k::extra.toList) [m])
  | .putTag tid a p _ k m =>
    let cl ← c.p.schema.lookup? tid
    let tag := match cl.disc with
      | .unit => none
      | .tag off w => some (off,w)
      | .nicheZero off => if a == 0 then some (off,w) else none
    let ops : Code := match tag with
      | none => []
      | some (off,w) =>
        [.movImm (UInt64.ofNat a) tmp,.store w (c.accessAddr p off w.byteWidth) tmp (c.info p off [k])]
    return (c,ops ++ edge [k] [m])
  | .mkPack _ _ a _ _ tag ds out xs _ cs =>
    return (c,(tag.toList.map fun d => .movImm (UInt64.ofNat a) d) ++ c.moves xs ds ++
      ((ds.drop xs.length).map fun d => .movImm 0 d) ++ edge cs out.toList)
  | .openPack _ _ _ _ xs k ds _ cs => return (c,edge k.toList cs ++ c.moves xs ds)
  | .splitCut lo hi _ cut len =>
    return c.wordIdentity cut lo [.alu .sub w (c.resolve len) (c.resolve cut) hi]
  | .splitIdxPos pre _ post _ _ i len =>
    return c.wordIdentity i pre (splitIndex ww tmp (c.resolve i) (c.resolve len) post)
  | .lenJoin d x y => return (c,[.alu .add w (c.resolve x) (c.resolve y) d])
  | .lenBytes d stride len => return (c,[.aluImm .mul w (Int.ofNat stride) (c.resolve len) d])
  | .oneLen d _ => return (c,[.movImm 1 d])
  | .zeroLen d .. => return (c,[.movImm 0 d])
  | .ptrSplit lo hi s p n _ => return (c,.movReg (c.resolve p) lo :: offsetCode c tmp p n s hi)
  | .ptrJoin d x _ => return (c,[.movReg (c.resolve x) d])
  | .ptrField d _ tid a j ptr _ =>
    let cl ← c.p.schema.lookup? tid
    let arm ← cl.arms[a]?
    let f ← arm.fields[j]?
    return (c,[.leaAddr (c.addr ptr f.off) d])
  | .pushStack n a _ _ _ _ len ptr _ k m frame mem =>
    let slot ← c.stackSlot frame
    return (c,[.stackAlloc slot n a ptr, .movImm (UInt64.ofNat n) len, .capEdge [k] [m,frame,mem]])
  | .popStack _ k frame mem m =>
    let slot ← c.stackSlot frame
    return (c,[.stackFree slot,.capEdge [k,frame,mem] [m]])
  | .freeCell ptr k m => return (c,[.capEdge [k,m] [],.freeCell (c.resolve ptr)])
  | .staticPtr ptr len _ _ id =>
    let st ← c.p.lookupStatic? id
    let stride ← st.elemTy.byteSize? ww c.p.schema
    return (c,[.leaAddr (.ripStatic id 0) ptr,.movImm (UInt64.ofNat (st.bytes.length / stride)) len])
  | .mkFnPtr d id _ => return (c,[.fnAddr id d])
  | .mkClosure d _ _ ptr _ cap _ => return (c,[.capEdge [cap] [],.movReg (c.resolve ptr) d])


def atomicWidth (ww : WordWidth) : AtomicTy PoolRef → IntWidth
  | .scalar w => w
  | _ => ww.intWidth

/-- A wider LR/SC loop would touch bytes outside the atomic capability. -/
def checkRmwWidth (arch : ArchId) (w : IntWidth) : Except String Unit :=
  match arch with
  | .x86_64 | .aarch64 | .thumbv8m | .armv6 => .ok ()
  | .riscv32 =>
    if w == .u32 then .ok () else .error "sub-word atomic RMW/CAS requires Zabha on riscv32"

private def requireSome {α : Type} : Option α → Except String α
  | some x => .ok x
  | none => .error "invalid instruction selection input"

def effects (c : Context) (op : EffectOp) : Except String Code := do
  match op with
  | .ioEmit r k => return [.ioEmit (c.resolve r) k]
  | .mmioLoad d w r k => return [.mmioLoad w (c.resolve r) d k]
  | .mmioStore w r v k => return [.mmioStore w (c.resolve r) (c.resolve v) k]
  | .atomicLoad ty ord scope p _ k sync pool feat ds _ =>
    let m := c.info p 0 (k::sync::(pool.toList ++ feat.toList)) scope
    match ds with
    | [d] => return [.atomicLoad (atomicWidth c.p.wordWidth ty) ord (c.atomicAddr p) d
        (c.facts.depAtomicDsts.contains d) m]
    | [x,y] => return [.atomicLoad128 ord (c.atomicAddr p) x y m]
    | _ => throw "invalid atomic operands"
  | .atomicStore ty ord scope p _ xs k sync pool feat =>
    let m := c.info p 0 (k::sync::(pool.toList ++ feat.toList)) scope
    match xs with
    | [r] => return [.atomicStore (atomicWidth c.p.wordWidth ty) ord (c.atomicAddr p) (c.resolve r) m]
    | [x,y] => return [.atomicStore128 ord (c.atomicAddr p) (c.resolve x) (c.resolve y) m]
    | _ => throw "invalid atomic operands"
  | .atomicRmw a w ord scope p _ x d k sync =>
    checkRmwWidth c.arch w
    return [.atomicRmw a w ord (c.atomicAddr p) (c.resolve x) d (c.info p 0 [k,sync] scope)]
  | .atomicCas ty weak succ fail scope p _ es ds olds ok k sync pool feat _ =>
    let w := atomicWidth c.p.wordWidth ty
    checkRmwWidth c.arch w
    let m := c.info p 0 (k::sync::(pool.toList ++ feat.toList)) scope weak
    let dep := olds.any c.facts.depAtomicDsts.contains
    match es.map c.resolve,ds.map c.resolve,olds with
    | [x],[y],[z] => return [.atomicCas w succ fail (c.atomicAddr p) x y z ok dep m]
    | [a,b],[d,e],[x,y] => return [.atomicCas128 succ fail (c.atomicAddr p) a b d e x y ok dep m]
    | _,_,_ => throw "invalid atomic operands"
  | .fence kind sync xs ds =>
    return [.capEdge [sync] [],.fence kind] ++ c.moves xs ds
  | .atomicWaitEq w p _ v k sync =>
    return [.atomicWaitEq w (c.atomicAddr p) (c.resolve v) (c.info p 0 [k,sync])]
  | .cpuRelax k => return [.cpuRelax k]

def lower (c : Context) (tmp : Nat) : Instr → Except String (Context × Code)
  | .pure (.simd (.splat sh) cs) [x] d => do
    -- Every lane interpretation of the all-zero bit pattern is identical.
    -- Keep the capability edge at each use, sharing only the Cartesian value.
    if (c.arch == .x86_64 || c.arch == .aarch64) && c.constants.get (c.resolve x) == some 0 then
      let pre := edge cs []
      if let some r := c.zeroVectors.lookup sh.width then
        return ({ c with aliases := c.aliases.put d r },pre)
      return ({ c with zeroVectors := (sh.width,d)::c.zeroVectors },pre ++ [.movImm 0 d])
    return (c,← requireSome (pureCode c d (.simd (.splat sh) cs) [x]))
  | .pure op args d => (requireSome (pureCode c d op args)).map (c,·)
  | .mem m => requireSome (memory c tmp m)
  | .effect e => (effects c e).map (c,·)
  | .ghost g => .ok (c,ghostCode c g)

/-- A dependency is a syntactic path. In particular no acquire is synthesized
for a relaxed dependent result. The gaining fence, if present, is separate. -/
def preserve (c : Context) (i : CapMachInstr) : Code :=
  let xs := i.uses.filter c.dep
  let ys := i.defs.filter c.dep
  if xs.isEmpty && ys.isEmpty then [i]
  else [i,.depPreserve (if xs.isEmpty then i.uses else xs) i.defs]

def test (c : Context) (tmp count : Nat) (cond : NarrowCond) : Option (Code × MachCond) := do
  let ww := c.p.wordWidth
  let w := ww.intWidth
  match cond with
  | .brSwitch r n => return ([],.switch (c.resolve r) n)
  | .brNz x _ => return ([],.testNz (c.resolve x))
  | .brLt x y _ => return ([],.cmpReg .lt (c.resolve x) (c.resolve y) w)
  | .brLe x y _ => return ([],.cmpReg .le (c.resolve x) (c.resolve y) w)
  | .brUnconsLen n .. => return ([],.cmpImm .eq (c.resolve n) 0 w)
  | .brTakeBytes n k .. => return ([],.atLeast (c.resolve n) k)
  | .brLtIdx i j len _ _ pre _ post rem =>
    let i := c.resolve i
    let j := c.resolve j
    let len := c.resolve len
    -- Compute the shared index split once before the 3-way branch so every
    -- MVReg has a single SSA definition (matching RawMachine.narrow).
    let ops : Code := [
      .alu .lt w i j tmp,
      .select w tmp i j pre,
      .select w tmp j i (tmp+1),
      .alu .sub w len pre (tmp+2),
      .aluImm .sub w 1 (tmp+2) post,
      .alu .sub w (tmp+1) pre (tmp+3),
      .aluImm .sub w 1 (tmp+3) rem
    ]
    return (ops,.compare3 i j)
  | .brAdj x len y _ =>
    return ([.alu .add w (c.resolve x) (c.resolve len) tmp],.cmpReg .eq tmp (c.resolve y) w)
  | .brAligned x a _ =>
    let known := a == 1 || (c.facts.alignFacts.lookup x).any (fun n => n % a == 0)
    return ([],if known then .always else .aligned (c.resolve x) a)
  | .brDivLen n s _ => return ([],.divisible (c.resolve n) s)
  | .brPoolCastPod t p n .. =>
    let a ← t.align? ww c.p.schema
    let sz ← t.byteSize? ww c.p.schema
    let rp := c.resolve p
    let rn := c.resolve n
    let alignOk := a == 1 || (c.facts.alignFacts.lookup p).any (fun m => m % a == 0)
    let sizeOk := sz == 1 || (c.constants.get rn).any (fun v => v.toNat % sz == 0)
    return ([], if alignOk && sizeOk then .always
      else if alignOk then .divisible rn sz
      else if sizeOk then .aligned rp a
      else .pod rp rn a sz)
  | .brAllocCell size a minA _ _ _ _ ptr .. =>
    return ([.allocCell (c.resolve size) (c.resolve a) minA ptr],.testNz ptr)
  | .brMatch tid p _ k _ =>
    let cl ← c.p.schema.lookup? tid
    let (off,w,q) ← match cl.disc with
      | .unit => return ([],.always)
      | .tag off w => pure (off,w,MachCond.switch tmp (count-1))
      | .nicheZero off => pure (off,w,MachCond.cmpImm .eq tmp 0 w)
    return ([.load w (c.accessAddr p off w.byteWidth) tmp (c.readOnly p k) (c.dep p) (c.info p off [k])],q)
  | .brOpenPack pid _ _ tag xs .. =>
    let pd ← c.p.packs.lookup? pid
    match pd.disc with
    | .unit => return ([],.always)
    | .tag => return ([],.switch (c.resolve (← tag)) (count-1))
    | .nicheNull i | .nicheZero i => return ([],.cmpImm .eq (c.resolve (← xs[i]?)) 0 w)
  | .brHasFeat f _ => return ([.hasFeat f tmp],.hasFeat f tmp)
  | .brSpawn .. => none

def divideLen (ww : WordWidth) (stride x dst : Nat) : CapMachInstr :=
  if stride ≥ ww.maxAddr then .movImm 0 dst
  else constantDiv ww (UInt64.ofNat stride) false false x dst

def entry (c : Context) (i : Nat) (cond : NarrowCond) : Option (Context × Code) := do
  let ww := c.p.wordWidth
  let w := ww.intWidth
  match cond with
  | .brNz r d =>
    if i != 0 || (c.cls d).isNone then return (c,[])
    -- brNz copies the predicate's RegDep into the success witness.
    -- Keep its SSA name until we know whether the arm uses it.
    if (c.boolRegs.get (c.resolve r)).isSome then return (c,[.movReg (c.resolve r) d])
    return c.wordIdentity r d
  | .brLt r _ d | .brLe r _ d =>
    if i != 0 || (c.cls d).isNone then return (c,[])
    return c.wordIdentity r d
  | .brUnconsLen n _ _ _ d =>
    return (c,if i == 1 then [.aluImm .sub w 1 (c.resolve n) d] else [])
  | .brTakeBytes n k _ _ d =>
    return (c,if i == 0 then [.aluImm .sub w (Int.ofNat k) (c.resolve n) d] else [])
  | .brDivLen n s d => return (c,if i == 0 then [divideLen ww s (c.resolve n) d] else [])
  | .brPoolCastPod t p n d dl =>
    if i != 0 then return (c,[])
    return (c,[.movReg (c.resolve p) d,divideLen ww (← t.byteSize? ww c.p.schema) (c.resolve n) dl])
  | .brAllocCell size _ _ _ _ _ len _ _ mem base =>
    return (c,if i == 0 then [.movReg (c.resolve size) len,.capEdge [] [mem,base]] else [])
  | .brMatch _ _ _ k (.cell ss) =>
    let a ← ss[i]?
    return (c,edge [k] (a.outTag::(a.outFields ++ a.outPads)))
  | .brMatch tid p _ k (.pool ss) =>
    let a ← (← c.p.schema.lookup? tid).arms[i]?
    let ds ← ss[i]?
    return (c,.capEdge [k] [] :: ((ds.zip a.fields).map fun ((d,_),f) => .leaAddr (c.addr p f.off) d))
  | .brOpenPack _ _ _ _ xs cap ss =>
    let a ← ss[i]?
    return (c,edge cap.toList a.capDsts ++ c.moves xs a.valDsts)
  | .brHasFeat _ cap => return (c,if i == 0 then [.capEdge [] [cap]] else [])
  | .brSpawn _ _ cs sync _ _ handle _ =>
    return (c,if i == 0 then edge (sync::cs) [handle] else edge [sync] [])
  | _ => return (c,[])

/-- Straight-line witness construction for exactly LambekProof.Erasable.
The ordinary entry already omits zero-slot witnesses. Only brLtIdx moves
shared definitions out of the test and specializes their order here. -/
def erasedEntry (c : Context) (tmp i : Nat) (cond : NarrowCond) : Option (Context × Code) := do
  let ww := c.p.wordWidth
  let w := ww.intWidth
  match cond with
  | .brLtIdx a b n _ _ pre _ post rem =>
    guard (i < 3)
    let (lo,hi) := if i == 2 then (c.resolve b,c.resolve a) else (c.resolve a,c.resolve b)
    let split := .movReg lo pre :: splitIndex ww tmp lo (c.resolve n) post
    if i == 1 then return (c,split)
    return (c,split ++ [.alu .sub w hi lo (tmp+1),.aluImm .sub w 1 (tmp+1) rem])
  | .brSwitch .. | .brOpenPack .. | .brMatch .. => entry c i cond
  | .brUnconsLen .. | .brHasFeat .. =>
    guard (i < 2)
    entry c i cond
  | .brNz .. | .brLt .. | .brLe .. | .brTakeBytes .. | .brAligned ..
  | .brDivLen .. | .brPoolCastPod .. | .brAdj .. =>
    guard (i == 0)
    entry c i cond
  | .brAllocCell .. | .brSpawn .. => none

-- Only mixed plans need the original preorder offset past a skipped arm.
mutual
private def branchCount : Expr → Nat
  | .step _ n | .call _ _ _ _ _ _ _ n | .threadJoin _ _ _ _ _ n
  | .loop _ _ _ _ _ _ n => branchCount n
  | .jp _ _ _ _ b n => branchCount b + branchCount n
  | .branch _ es => 1 + armCount es
  | _ => 0
private def armCount : List Expr → Nat
  | [] => 0
  | e::es => branchCount e + armCount es
end

private def comparisonArm (op : AluOp) (w : IntWidth) (a b : UInt64) (negated : Bool) : Nat :=
  if ((evalAluOp op w a b).toNat != 0) != negated then 0 else 1

-- Shared by selection and the coproduct reduction after erasure.
def literalArm (q : MachCond) (v : UInt64) : Option Nat :=
  match q with
  | .testNz _ => some (if v == 0 then 1 else 0)
  | .cmpImm op _ k w negated => some (comparisonArm op w v (UInt64.ofNat k) negated)
  | .atLeast _ k => some (if v.toNat ≥ k then 0 else 1)
  | .divisible _ s => some (if v.toNat % s == 0 then 0 else 1)
  | .switch _ last => some (min last v.toNat)
  | _ => none

def knownArm (c : Context) (q : MachCond) : Option Nat := do
  match q with
  | .always => return 0
  | .cmpReg op x y w negated =>
    guard (c.p.wordWidth.admitsInt w)
    return comparisonArm op w (← c.constants.get x) (← c.constants.get y) negated
  | _ =>
    let [x] := q.uses | none
    literalArm q (← c.constants.get x)

structure Cursor where
  tmp : Nat
  site : Nat := 0
  erased : DeadSites := []
  certified : Nat := 0

def Cursor.advance (s : Cursor) (ops : Code) : Cursor :=
  { s with tmp := ops.foldl (fun n i => i.defs.foldl (fun m d => max m (d+1)) n) s.tmp }

def steps (c : Context) (ops : Code) (e : CapMachExpr) :=
  (ops.flatMap (preserve c)).foldr CapMachExpr.step e

/-- Only erase when the actual selected condition certifies the surviving
arm. Site numbering counts branches in preorder, including dead subtrees. -/
def finishBranch (c : Context) (site : Nat) (q : MachCond) (arms : List CapMachExpr)
    (s : Cursor) : Option (CapMachExpr × Cursor) := do
  let dead := c.dead.filter fun (id,b,_) => id == c.facts.id && site == b
  if dead.isEmpty then return (.branch q arms,s)
  let live ← knownArm c q
  guard (dead.all fun (_,_,i) => i < arms.length && i != live)
  return (← arms[live]?,{ s with erased := dead ++ s.erased })

private def readsTarget (r : MVReg) : MCallTarget → Bool
  | .indirect x | .closure x => x == r
  | _ => false

-- Include captured values, indirect callees and recurrent actuals. The
-- machine tree also sees reads introduced by lowering a narrowing witness.
mutual
private def reads (r : MVReg) : CapMachExpr → Bool
  | .step i n => i.uses.contains r || reads r n
  | .call k xs _ _ n => readsTarget r k || xs.contains r || reads r n
  | .join h _ n => h == r || reads r n
  | .spawn _ xs _ a b => xs.contains r || reads r a || reads r b
  | .jp _ _ a b => reads r a || reads r b
  | .loop xs _ b => xs.contains r || reads r b
  | .branch q es => q.uses.contains r || readsArms r es
  | .tailCall k xs _ => readsTarget r k || xs.contains r
  | .jmp _ xs | .contLoop xs | .ret xs _ => xs.contains r
  | .exit x => x == r
  | .trap => false

private def readsArms (r : MVReg) : List CapMachExpr → Bool
  | [] => false
  | e::es => reads r e || readsArms r es
end

private def maskTest (arch : ArchId) (x mask : Nat) : Option MachCond := do
  if powerOfTwo mask then return .testBit x mask.log2
  guard (mask != 0 && match arch with
    | .x86_64 => decide (mask < 2^32)
    | .aarch64 => (VecA64.tstMask? .x0 mask).isSome
    | .thumbv8m | .riscv32 | .armv6 => decide (mask < arch.wordWidth.maxAddr))
  return .testMask x mask

-- A common latch can receive both an exit and a back edge. Specialize its
-- leading test on known actuals, without inlining or traversing the body
-- again at each jump. Unknown discriminants may take any arm.
private def reachesJoin (c : Context) (j : JoinId) (xs : List MVReg) : Bool := Id.run do
  let some (ps,q,arms) := c.loopJoins.bind (·.get j) | return false
  if let .always := q then return arms.any id
  let mut constants := c.constants
  for (p,x) in ps.zip xs do
    if let some v := c.constants.get x then constants := constants.put p v
  let k := knownArm { c with constants } q
  return ((k.bind (arms[·]?)).getD (arms.any id))

mutual
private def reachesContLoop (c : Context) : CapMachExpr → Bool
  | .contLoop _ => true
  | .step _ n | .call _ _ _ _ n | .join _ _ n => reachesContLoop c n
  | .loop .. => false
  | .jp _ _ a b | .spawn _ _ _ a b => reachesContLoop c a || reachesContLoop c b
  | .branch _ es => armsReachContLoop c es
  | .jmp j xs => reachesJoin c j xs
  | .tailCall .. | .ret .. | .exit .. | .trap => false

private def armsReachContLoop (c : Context) : List CapMachExpr → Bool
  | [] => false
  | e::es => reachesContLoop c e || armsReachContLoop c es
end

private def Context.recordJoin (c : Context) (j : JoinId) (ps : MPorts) (b : CapMachExpr) :=
  match c.loopJoins with
  | none => c
  | some joins =>
    let summary := match b with
      | .branch q es => (ps.map Prod.fst,q,es.map (reachesContLoop c))
      | _ => ([],MachCond.always,[reachesContLoop c b])
    { c with loopJoins := some (joins.put j summary) }

private def replacement (c : Context) (i : CapMachInstr) (q : MachCond)
    (a b : CapMachExpr) : Option CapMachExpr := do
  let [d] := i.defs | none
  guard (q.uses == [d] && !reads d a && !reads d b)
  -- On {0,1}, xor 1 exchanges the two injections. Leave the comparison
  -- to the usual producer fusion, including its signedness and width.
  if let .aluImm .xor _ (.ofNat 1) x _ := i then
    guard (c.canFold && (c.boolRegs.get x).isSome)
    match q with
    | .switch _ 1 => return .branch (.switch x 1) [b,a]
    | .testNz _ => return .branch (.testNz x) [b,a]
    | .cmpImm .eq _ k _ neg =>
      guard (k ≤ 1)
      return .branch (.switch x 1) (if (k == 1) != neg then [a,b] else [b,a])
    | _ => none
  if let .cmpImm .eq _ 0 w false := q then
    let (x,m) ← match i with
      | .aluImm .and _ (.ofNat m) x _ => some (x,m)
      | .alu .and _ x y _ => do
        if let some m := c.constants.get y then pure (x,m.toNat)
        else pure (y,(← c.constants.get x).toNat)
      | _ => none
    return .branch (← maskTest c.arch x (m % 2^w.bitWidth)) [a,b]
  let swap ← match q with
    | .switch _ 1 => some true
    | .testNz _ => some false
    | _ => none
  -- Truncation of a known boolean was selected as a move.
  if let .movReg x _ := i then
    return .branch (if swap then .switch x 1 else .testNz x) [a,b]
  -- Switch indexes [false,true]. Keep that order only when the false
  -- arm alone recurs, complementing the predicate to make it fall through.
  let negated := swap && reachesContLoop c a && !reachesContLoop c b
  let cond ← match i with
    | .alu op w x y _ =>
      if MachCond.isComparison op then some (MachCond.cmpReg op x y w negated) else none
    | .aluImm op w (.ofNat n) x _ =>
      if MachCond.isComparison op then some (MachCond.cmpImm op x n w negated) else none
    | _ => none
  return .branch cond (if swap && !negated then [b,a] else [a,b])

-- Only sink a pure predicate through a straight-line prefix. The prefix
-- cannot redefine an SSA input. Stop at every control or call boundary.
private def fuse (c : Context) (i : CapMachInstr) (d : MVReg) :
    CapMachExpr → Option CapMachExpr
  | .step j n => if j.uses.contains d then none else (fuse c i d n).map (.step j ·)
  | .branch q [a,b] => replacement c i q a b
  | _ => none

-- AArch64 cannot combine an index with a nonzero displacement. When the
-- next Q access already names the sum, use that same SSA base for both.
-- No operations move here. Only adjacent physical accesses can pair.
private def nextQBase (store : Bool) : CapMachExpr → Option MVReg
  | .step (.capGhost ..) n | .step (.capEdge ..) n | .step (.movReg ..) n => nextQBase store n
  | .step (.loadVec .v128 (.baseDisp x 16) ..) _ => if store then none else some x
  | .step (.storeVec .v128 (.baseDisp x 16) ..) _ => if store then some x else none
  | _ => none

private def shareQBase (c : Context) (tail : CapMachExpr) (ops : Code) : Code :=
  let base := fun store a =>
    match nextQBase store tail with
    | some x => if c.addresses.get x == some a then AddrMode.baseDisp x 0 else a
    | none => a
  match ops with
  | .loadVec .v128 (a@(.sib ..)) d ro false m :: rest =>
    .loadVec .v128 (base false a) d ro false m :: rest
  | .storeVec .v128 (a@(.sib ..)) x m :: rest =>
    .storeVec .v128 (base true a) x m :: rest
  | _ => ops

private def selectedSteps (c : Context) (ops : Code) (tail : CapMachExpr) :=
  let ops := if c.arch == .aarch64 && c.canFold then shareQBase c tail ops else ops
  let candidate := match ops with
    | [.aluImm .xor _ (.ofNat 1) x d] =>
      if c.canFold && (c.boolRegs.get x).isSome then some d else none
    | [.alu op _ _ _ d] | [.aluImm op _ _ _ d] =>
      if MachCond.isComparison op || op == .and then some d else none
    | [.movReg x d] => if (c.boolRegs.get x).isSome then some d else none
    | _ => none
  match candidate,ops with
  | some d,[i] =>
    if (i.defs ++ i.uses).any c.dep then steps c ops tail
    else (fuse c i d tail).getD (.step i tail)
  | _,_ => steps c ops tail

-- A loop may observe a word exclusively through one low-bit projection.
-- Zero denotes no observations yet, and an incompatible use removes the
-- candidate. Include open continuations, indirect calls and nested loops.
private abbrev Masks := List (VReg × Nat)

private def observeMask (ms : Masks) (x : VReg) (n : Nat) : Masks :=
  ms.filterMap fun (r,k) =>
    if r != x then some (r,k)
    else if n != 0 && (k == 0 || k == n) then some (r,n) else none

private def unmasked (ms : Masks) (xs : List VReg) := ms.filter fun (r,_) => !xs.contains r

mutual
private def loopMasks (cs : Verify.Table UInt64) (ms : Masks) (e : Expr) : Masks :=
  if ms.isEmpty then [] else
  match e with
  | .step (.pure (.const .u64 n) [] d) b => loopMasks (cs.put d n) ms b
  | .step (.pure (.alu .and) [x,y] _) b =>
    let read := fun m r k => observeMask m r ((cs.get k).getD 0).toNat
    loopMasks cs (read (read ms x y) y x) b
  | .step i b => loopMasks cs (unmasked ms (Passes.Ports.instr i).reads) b
  | .branch q es => armMasks cs (unmasked ms (Passes.Ports.narrow q).reads) es
  | .call k xs _ _ _ _ _ b => loopMasks cs (unmasked ms (Passes.targetReads k ++ xs)) b
  | .threadJoin x _ _ _ _ b => loopMasks cs (unmasked ms [x]) b
  | .jp _ _ _ _ b n => loopMasks cs (loopMasks cs ms b) n
  | .loop xs _ _ _ _ _ b => loopMasks cs (unmasked ms xs) b
  | .jmp _ xs .. | .contLoop xs .. | .ret xs .. => unmasked ms xs
  | .tailCall k xs .. => unmasked ms (Passes.targetReads k ++ xs)
  | .exit x _ => unmasked ms [x]
  | .trap _ => ms
private def armMasks (cs : Verify.Table UInt64) (ms : Masks) : List Expr → Masks
  | [] => ms
  | e::es => armMasks cs (loopMasks cs ms e) es
end

-- Slide the idempotent projection to the entry edge. Give its result a
-- fresh name and let the ordinary range meet check every feedback edge.
private def projectEntry (c : Context) (tmp : Nat) (xs : List VReg) (ps : ValPorts) (b : Expr) :
    Option (Code × List MVReg × Passes.BitRange.Facts × List Bool) := do
  guard (c.canFold && (c.arch == .x86_64 || c.arch == .aarch64))
  let candidates := ps.filterMap fun (r,t) =>
    if (t matches .bits (.int .u64)) then some (r,0) else none
  let masks := loopMasks c.constants candidates b
  let mut ranges := c.ranges
  let mut args := []
  let mut ops := []
  let mut next := tmp
  for x in xs, (r,_) in ps do
    let n := (masks.lookup r).getD 0
    if n > 0 && powerOfTwo (n+1) && !c.dep x && ranges.maxVal (ranges.root x) > n &&
        (c.arch == .aarch64 || immediate .w64 .and (UInt64.ofNat n)) then
      ops := CapMachInstr.aluImm .and .u64 n (c.resolve x) next :: ops
      ranges := ranges.define next (.mask n)
      args := next::args
      next := next+1
    else args := x::args
  guard (!ops.isEmpty)
  args := args.reverse
  let (facts,fixed) := ranges.loop c.width args ps b
  guard ((ps.zip args).all fun ((r,_),x) => x < tmp || facts.maxVal r ≤ ranges.maxVal x)
  return (ops.reverse,args,facts,fixed)

-- GVN can expose common incoming values after structural rotation.
def varying {α} (mask : List Bool) (xs : List α) :=
  if mask.isEmpty then xs else (xs.zip mask).filterMap fun (x,fixed) => if fixed then none else some x

mutual
def expr (c : Context) (s : Cursor) (e : Expr) : Except String (CapMachExpr × Cursor) := do
  match e with
  | .step i n =>
    -- LIFO makes the active colors exactly [depth-1, ..., 0].
    -- The successor of the top color is therefore the first free color.
    let c := match i with
      | .mem (.pushStack _ _ _ _ _ _ _ _ _ _ _ frame _) =>
        let k := (c.stackFrames.head?.map (fun z : CapVar × Nat => z.2 + 1)).getD 0
        { c with stackFrames := (frame,k)::c.stackFrames }
      | _ => c
    let c := { c with ranges := c.ranges.step c.width i }
    let (c,ops) ← lower c s.tmp i
    let c := match i with
      | .mem (.popStack ..) => { c with stackFrames := c.stackFrames.tail }
      | _ => c
    let (tail,z) ← expr (ops.foldl Context.observe (c.child 0)) (s.advance ops) n
    return (selectedSteps c ops tail,z)
  | .call k xs cs ds es _ _ n =>
    let (tail,z) ← expr (c.child 0) s n
    return (steps c (edge cs es) (.call (c.target k) (c.args k xs) (c.live ds) (← requireSome (c.targetABI k)) tail),z)
  | .threadJoin tid handle ds es _ n =>
    if c.arch.isBareMetal then
      return (.trap,{ s with site := s.site + branchCount n })
    let (tail,z) ← expr (c.child 0) s n
    return (steps c (edge [handle] es) (.join (c.resolve tid) (c.live ds) tail),z)
  | .jp j ps cs _ b n =>
    let ranges := c.ranges.join c.width j ps n
    let (body,y) ← expr { c.child 0 with ranges } s b
    let ports := c.ports ps
    let (tail,z) ← expr ((c.child 1).recordJoin j ports body) y n
    return (.jp j ports (steps c (edge [] (cs.map Prod.fst)) body) tail,z)
  | .loop xs cs _ ps ds _ b =>
    let (ops,xs,ranges,fixed) := match projectEntry c s.tmp xs ps b with
      | some r => r
      | none => ([],xs,c.ranges.loop c.width xs ps b)
    -- Elide only feedback literals exposed by GVN. Ordinary live inputs
    -- retain their SSA identity for comparison and edge replay.
    let loopFixed := if c.canFold then
      fixed.zipWith (fun ok v => ok && (c.constants.get (c.resolve v)).isSome) xs
      else []
    let aliases := ((ps.zip xs).zip loopFixed).foldl (fun t ((p,v),ok) =>
      if ok then t.put p.1 (c.resolve v) else t) c.aliases
    let loopJoins := if c.canFold then some Verify.Table.nil else none
    let (body,z) ← expr { c.child 0 with ranges,aliases,loopFixed,loopJoins } (s.advance ops) b
    let inputs := (varying loopFixed xs).filterMap fun x =>
      if x >= s.tmp then some x else if (c.cls x).isSome then some (c.resolve x) else none
    return (steps c ops <| .loop inputs (c.ports (varying loopFixed ps))
      (steps c (edge cs (ds.map Prod.fst)) body),z)
  | .branch cond es =>
    let y := { s with site := s.site+1 }
    if let some live := c.certifiedArm then
      unless live < es.length do throw "invalid live arm"
      let (c,ops) ← requireSome (erasedEntry c s.tmp live cond)
      let y := { y.advance ops with certified := y.certified+1 }
      let (body,z) ← liveArm (ops.foldl Context.observe c) y live 0 es
      return (steps c ops body,z)
    match cond with
    | .brSpawn fn xs _ sync _ d .. =>
      -- Fallible spawn may always fail. Visit only the failure path, keeping
      -- the source preorder and certificate path even across a skipped worker.
      if c.arch.isBareMetal then
        unless es.length == 2 do throw "invalid spawn arms"
        let (failArm,z) ← liveArm c y 1 0 es
        return (steps c (edge [sync] []) failArm,z)
      let ([a,b],z) ← arms c y cond 0 es | throw "invalid spawn arms"
      return (.spawn fn (c.live xs) d a b,z)
    | _ =>
      let (ops,q) ← requireSome (test c s.tmp es.length cond)
      let (bs,z) ← arms c (y.advance ops) cond 0 es
      -- The ordinary entry has already bound the index witness. Keep
      -- explicit certificates and dead-site accounting on their own path.
      if c.canFold then
        if q == .always then
          return (steps c ops (← requireSome bs.head?),z)
        if let some arm := c.ranges.selectedArm cond then
          return (← requireSome bs[arm]?,z)
      let (body,z) ← requireSome (finishBranch c s.site q bs z)
      return (steps c ops body,z)
  | .jmp j xs cs _ => return (steps c (edge cs []) (.jmp j (c.live xs)),s)
  | .contLoop xs cs _ => return (steps c (edge cs []) (.contLoop (c.live (varying c.loopFixed xs))),s)
  | .tailCall k xs cs .. =>
    return (steps c (edge cs []) (.tailCall (c.target k) (c.args k xs) (← requireSome (c.targetABI k))),s)
  | .ret xs cs _ => return (steps c (edge cs []) (.ret (c.live xs) c.abi),s)
  | .exit x k => return (steps c (edge [k] []) (.exit (c.resolve x)),s)
  | .trap k => return (steps c (edge [k] []) .trap,s)

-- Descend structurally into just the certified child. When legacy dead
-- sites are also present, count (but never select) skipped subtrees.
def liveArm (c : Context) (s : Cursor) (live i : Nat) :
    List Expr → Except String (CapMachExpr × Cursor)
  | [] => .error "missing live arm"
  | e::es => do
    if i == live then
      let (body,z) ← expr (c.child i) s e
      if c.dead.isEmpty then return (body,z)
      return (body,{ z with site := z.site + armCount es })
    let s := if c.dead.isEmpty then s else { s with site := s.site + branchCount e }
    liveArm c s live (i+1) es

def arms (c : Context) (s : Cursor) (cond : NarrowCond) (i : Nat) :
    List Expr → Except String (List CapMachExpr × Cursor)
  | [] => .ok ([],s)
  | e::es => do
    let (arm,ops) ← requireSome (entry c i cond)
    let arm := { arm with ranges := c.ranges.arm cond i }
    let (body,y) ← expr (ops.foldl Context.observe (arm.child i)) (s.advance ops) e
    -- Only a dead Boolean witness may forget the comparison and allow
    -- predicate fusion. A live one must retain the register edge.
    let ops := match cond,ops with
      | .brNz ..,[.movReg x d] =>
        if (c.boolRegs.get x).isSome && !c.dep x && !c.dep d && !reads d body then
          [.movImm 1 d]
        else ops
      | _,_ => ops
    let (rest,z) ← arms c y cond (i+1) es
    return (steps c ops body :: rest,z)
end

def function (arch : ArchId) (env : Verify.Env) (dead : DeadSites) (f : Func)
    (certLive : CertLivePlan := []) :
    Except String CapMachFunc := do
  let ft ← requireSome (FuncTypes.build env f)
  let facts := RichFacts.funcFacts env f ft
  let abi := funcABI arch env.toProg f
  let certLive := certLive.filter fun t => t.1 == f.id
  let uses := CellUses.scan ft {} f.body
  let immutable := uses.immutableCells ft
  -- The scalar x86 translation validator replays uncertified branches
  -- structurally, including their unreachable arms. SIMD is outside its domain.
  let keepAlways := arch == .x86_64 && !ft.vs.any (· matches .bits (.vec _))
  let c : Context := { p := env.toProg, arch, ft, facts, abi, dead, certLive, immutable, keepAlways }
  let (body,s) ← expr c { tmp := f.numVals } f.body
  unless s.erased.length == (dead.filter fun t => t.1 == f.id).length do throw "invalid dead arms"
  -- Each source path is visited at most once. Reject duplicates, missing
  -- sites and entries below a pruned arm, including conflicting plans.
  unless s.certified == certLive.length do throw "invalid live-arm certificate"
  let classes := ft.vs.map (valClass env.toProg) ++ Array.replicate (s.tmp-f.numVals) (some .gpr)
  return { id := f.id, cc := f.cc, abi, params := c.ports f.paramVals, paramCaps := f.paramCaps
           retCaps := f.retCaps, caps := ft.cs, classes, numVals := f.numVals, body
           roPtrs := readOnlyPtrs facts immutable, imports := uses.interfaces env ft f.id
           depRegs := facts.valFacts.filterMap fun (r,v) => if v.isDep then some r else none }

end ISel

def selectProg (arch : ArchId) (p : Prog) (deadArms : DeadSites := [])
    (certLive : CertLivePlan := []) :
    Except String CapMachProg := do
  unless p.wordWidth == arch.wordWidth do throw "program word width does not match target"
  verifyProg p
  let some env := Verify.index p | throw "invalid declaration index"
  unless deadArms.all (fun t => (env.functions.get t.1).isSome) do throw "unknown dead-arm function"
  unless certLive.all (fun t => (env.functions.get t.1).isSome) do throw "unknown certified function"
  let funcs ← p.funcs.mapM fun f => ISel.function arch env deadArms f certLive
  return { arch, funcs, statics := p.statics, externs := p.externs, main := p.main, deadArms, certLive }


namespace Schedule
open ISel

/-- Linear children have a single consumer. Shared results are roots so
every consumer can read them without duplicating a load or computation. -/
inductive Tree where
  | node (op : CapMachInstr) (children : List Tree)

structure Plan where
  peak : Nat
  hold : Nat
  tree : Tree

def insert (p : Plan) : List Plan → List Plan
  | [] => [p]
  | q::qs => if p.peak - p.hold ≥ q.peak - q.hold then p::q::qs else q::insert p qs

/-- Appel–Supowit order by decreasing maxregs − hold. For a single
result per child this specializes to the Sethi–Ullman number. -/
def combine (i : CapMachInstr) (children : List Plan) : Plan :=
  let (peak,_) := children.foldl (fun (peak,live) p =>
    (max peak (live+p.peak),live+p.hold)) (0,0)
  ⟨max peak i.defs.length,i.defs.length,.node i (children.map Plan.tree)⟩

mutual
def emit (t : Tree) (tail : CapMachExpr) : CapMachExpr :=
  match t with
  | .node i cs => emitChildren cs (.step i tail)
def emitChildren : List Tree → CapMachExpr → CapMachExpr
  | [], tail => tail
  | t::ts, tail => emit t (emitChildren ts tail)
end

structure Segment where
  rev : Code := []
  reads : Verify.Table Nat := .nil
  writes : Verify.Table Unit := .nil
  caps : Verify.Table Bool := .nil

/-- Register RAW edges are handled by grow. Index memory conflicts by
capability, recording whether any access wrote it. Only movable accesses
with known, nonempty authority enter the segment. -/
def Segment.safe (s : Segment) (i : CapMachInstr) : Bool :=
  (i.defs.all fun d => (s.reads.get d).isNone && (s.writes.get d).isNone && !i.uses.contains d) &&
  i.access.all fun (write,ks) =>
    !ks.isEmpty && ks.all fun k => !(s.caps.get k).any (write || ·)

def Segment.add (s : Segment) (i : CapMachInstr) : Segment :=
  { rev := i::s.rev
    reads := i.uses.foldl (fun t x => t.put x ((t.get x).getD 0 + 1)) s.reads
    writes := i.defs.foldl (fun t x => t.put x ()) s.writes
    caps := match i.access with
      | none => s.caps
      | some (write,ks) => ks.foldl (fun t k => t.put k write) s.caps }

structure Forest where
  pending : Verify.Table Plan := .nil
  roots : List Tree := []

def grow (s : Segment) (f : Forest) (i : CapMachInstr) : Forest :=
  let children := i.uses.foldr (fun r ps =>
    match f.pending.get r with
    | none => ps
    | some p => insert p ps) []
  let p := combine i children
  match i.defs with
  | [d] => if s.reads.get d == some 1 then { f with pending := f.pending.put d p }
           else { f with roots := p.tree :: f.roots }
  | _ => { f with roots := p.tree :: f.roots }

def finish (s : Segment) (tail : CapMachExpr) : CapMachExpr :=
  let f := s.rev.reverse.foldl (grow s) {}
  f.roots.foldl (fun e t => emit t e) tail

mutual
def order (deps : List MVReg) (s : Segment) (e : CapMachExpr) : CapMachExpr :=
  match e with
  | .step i n =>
    if i.movable && !i.onChain deps then
      if s.safe i then order deps (s.add i) n
      else finish s (.step i (order deps {} n))
    else finish s (.step i (order deps {} n))
  | .call k xs ds a n => finish s (.call k xs ds a (order deps {} n))
  | .spawn f xs d a b => finish s (.spawn f xs d (order deps {} a) (order deps {} b))
  | .join h ds n => finish s (.join h ds (order deps {} n))
  | .jp j ps b n => finish s (.jp j ps (order deps {} b) (order deps {} n))
  | .loop xs ps b => finish s (.loop xs ps (order deps {} b))
  | .branch q es => finish s (.branch q (arms deps es))
  | _ => finish s e

def arms (deps : List MVReg) : List CapMachExpr → List CapMachExpr
  | [] => []
  | e::es => order deps {} e :: arms deps es
end

/-- Bring the new access back to its producer and return the replacement
to the original position. Checking both directions protects the address,
the forwarded register, and the destination, even outside SSA. An aliasing
read also stops an overwriting store from killing its producer. -/
def seek (i : CapMachInstr) : Code → Option CapMachInstr
  | [] => none
  | j::js =>
    match j.forward i with
    | some (x,d) => some (.movReg x d)
    | none =>
      if j.independent i then
        match seek i js with
        | some r => if r.independent j then some r else none
        | none => none
      else none

-- Sink the earlier store. The later value may be computed in between,
-- so hoisting the overwrite would introduce a use before its definition.
def sink (i : CapMachInstr) : Code → Option (Code × CapMachInstr)
  | [] => none
  | j::js =>
    if j.overwrittenBy i then some (js,j)
    else match sink i js with
      | some (ks,old) => if old.independent j then some (j::ks,old) else none
      | none => none

def push (rev : Code) (i : CapMachInstr) : Code :=
  match i.access with
  | some (false,_) => (seek i rev).getD i :: rev
  | some (true,_) => i :: ((sink i rev).map Prod.fst).getD rev
  | none => i::rev

private def flush (rev : Code) (n : CapMachExpr) :=
  rev.foldl (fun e i => .step i e) n

-- A capability transfer is a boundary even when it emits zero bytes.
-- Do this before counting uses so the forest sees the new RAW edges.
mutual
private def coalesce (deps : List MVReg) (rev : Code) : CapMachExpr → CapMachExpr
  | .step i n =>
    if i.movable && !i.onChain deps then coalesce deps (push rev i) n
    else flush rev (.step i (coalesce deps [] n))
  | .call k xs ds a n => flush rev (.call k xs ds a (coalesce deps [] n))
  | .spawn f xs d a b => flush rev (.spawn f xs d (coalesce deps [] a) (coalesce deps [] b))
  | .join h ds n => flush rev (.join h ds (coalesce deps [] n))
  | .jp j ps b n => flush rev (.jp j ps (coalesce deps [] b) (coalesce deps [] n))
  | .loop xs ps b => flush rev (.loop xs ps (coalesce deps [] b))
  | .branch q es => flush rev (.branch q (coalesceArms deps es))
  | e => flush rev e

private def coalesceArms (deps : List MVReg) : List CapMachExpr → List CapMachExpr
  | [] => []
  | e::es => coalesce deps [] e :: coalesceArms deps es
end

def expr (deps : List MVReg) (s : Segment) (e : CapMachExpr) (coalesceOps : Bool := true) : CapMachExpr :=
  order deps s (if coalesceOps then coalesce deps [] e else e)

end Schedule

def scheduleProg (p : CapMachProg) (coalesceOps : Bool := true) : CapMachProg :=
  { p with funcs := p.funcs.map fun f => { f with body := Schedule.expr f.depRegs {} f.body coalesceOps } }

end LambekBackend
