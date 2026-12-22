import LambekBackend.SeedLayout
import LambekSpec.Base
import LambekSpec.Syntax
import LambekBackend.ArchSpec
import LambekBackend.PhysMachine

/-! Direct structured seed lowering. A label denotes an instruction index, including
barriers whose final encoding is empty. Only placement information is deferred. -/
namespace LambekBackend
open LambekSpec
namespace SeedX86

abbrev Result := Except String
abbrev Elem := ElemTy PoolRef
abbrev Label := Nat

def alignUp (n a : Nat) := (n + a - 1) / a * a

-- Nominal indices do not affect the address calculation.
def layoutTy {P : Type} (t : ElemTy P) : Elem := t.mapPool fun _ => .static
def bytesTy : Elem := .bits (.int .u8) true

inductive Rep where
  | erased
  | int (w : IntWidth)
  | len
  | sse (w : IntWidth)
  | ptr (ty : Elem)
  | fn (sid : SigId)
  | vec (w : SimdWidth) (extra : Nat := 0)

def bitsRep : BitsRep → Rep
  | .int w => .int w
  | .float .f32 => .sse .u32
  | .float .f64 => .sse .u64
  | .vec sh => .vec sh.width

def valRep {P : Type} : ValTy P → Rep
  | .bits b => bitsRep b
  | .len .. => .len
  | .isOne .. | .align .. | .eqPos .. | .ltPos .. => .erased
  | .ptr ty .. => .ptr (layoutTy ty)
  | .fnPtr sid | .closure _ sid .. => .fn sid
  | _ => .int .u64

inductive Patch where
  | jump (l : Label)
  | cond (cc : CondCode) (l : Label)
  | table (ls : List Label)
  | enter | leave
  | cell (off : Nat)
  | incoming (off : Nat) (write : Bool)

structure Out where
  code : Array PhysInstr := #[]
  patches : List (Nat × Patch) := []
  labels : Array Nat := #[]
  reps : Array Rep
  nextSlot : Nat
  slots : Nat
  work : Nat := 0
  cells : Nat := 0
  align : Nat := 16
  incomingBytes : Nat := 0

def Out.emit (s : Out) (i : PhysInstr) : Out := { s with code := s.code.push i }
def Out.add (s : Out) (is : List PhysInstr) : Out := is.foldl Out.emit s
def Out.patch (s : Out) (p : Patch) : Out :=
  { s with patches := (s.code.size, p) :: s.patches, code := s.code.push .trap }

def Out.reserve (s : Out) (n : Nat) : Out :=
  { s with labels := (List.range n).foldl (fun ls _ => ls.push 0) s.labels }

def Out.mark (s : Out) (l : Label) : Out :=
  { s with labels := s.labels.setIfInBounds l s.code.size }

def Out.space (s : Out) (n : Nat) : Out := { s with work := max n s.work }

def Out.rep (s : Out) (v : VReg) : Rep := s.reps.getD v (.int .u64)

-- Each runtime value starts at slot v. A vector's additional words live above
-- the dense name space to avoid overlapping the next vreg. A parallel copy
-- borrows the as yet unused suffix of the very same private slot array.
def Out.bind (s : Out) (v : VReg) (r : Rep) : Out :=
  match r with
  | .vec w _ =>
    let n := s.nextSlot + w.byteSize / 8 - 1
    { s with
      reps := s.reps.setIfInBounds v (.vec w s.nextSlot),
      nextSlot := n, slots := max s.slots n }
  | _ => { s with reps := s.reps.setIfInBounds v r }

def Out.ports (s : Out) (ps : ValPorts) : Out :=
  ps.foldl (fun t p => t.bind p.1 (valRep p.2)) s

def Out.words (s : Out) (v : VReg) : List Nat :=
  match s.rep v with
  | .erased => []
  | .vec w n => v :: List.range' n (w.byteSize / 8 - 1)
  | _ => [v]

def Out.width (s : Out) (v : VReg) : IntWidth :=
  match s.rep v with
  | .int w => w
  | _ => .u64

def Out.pointee (s : Out) (v : VReg) : Result Elem :=
  match s.rep v with
  | .ptr ty => .ok ty
  | _ => .error "expected typed pointer"

def Out.copy (s : Out) (src dst : Nat) : Out :=
  s.add [.loadPrivateSpill src .rax, .storePrivateSpill dst .rax]

def Out.alias (s : Out) (src dst : VReg) (r : Rep) : Out :=
  let xs := s.words src
  let t := s.bind dst r
  (xs.zip (t.words dst)).foldl (fun u p => u.copy p.1 p.2) t

def Out.lit (s : Out) (v n : Nat) : Out :=
  s.add [.movImm .rax (UInt64.ofNat n), .storePrivateSpill v .rax]

def parallel (s : Out) (args : List VReg) (ports : ValPorts) : Result Out := do
  unless args.length == ports.length do throw "edge arity mismatch"
  let src := args.flatMap s.words
  let dst := ports.flatMap fun p => s.words p.1
  unless src.length == dst.length do throw "edge representation mismatch"
  let base := s.nextSlot
  let t := src.zipIdx.foldl (fun u p => u.copy p.1 (base + p.2)) s
  let t := dst.zipIdx.foldl (fun u p => u.copy (base + p.2) p.1) t
  return { t with slots := max t.slots (base + src.length) }

def finish (f : Func) (s : Out) : Result PhysFunc := do
  let cellsAt := if s.cells == 0 then s.work else alignUp s.work s.align
  let used := cellsAt + s.cells + 8 * s.slots
  -- CALL has pushed eight bytes. Overaligned frames also push rbp.
  let frame := if s.align > 16 then alignUp used 16 else alignUp (used + 8) 16 - 8
  if frame ≥ 2^31 || s.align > 2^31 then throw "frame exceeds x86 displacement range"
  let pc := fun l => (f.id, s.labels.getD l 0)
  let code := s.patches.foldl (fun buf (idx, p) =>
    let i : PhysInstr := match p with
      | .jump l => .jmp (pc l)
      | .cond cc l => .jcc cc (pc l)
      | .table ls => .jmpTable .rax (ls.map pc)
      | .enter => .enterFrame frame s.align
      | .leave => .leaveFrame frame s.align
      | .cell off => .leaDisp .rax .rsp (Int.ofNat (cellsAt + off))
      | .incoming off write =>
        let (base, disp) := if s.align > 16 then (X86Reg.rbp, off + 16)
                            else (X86Reg.rsp, frame + 8 + off)
        if write then .storeMem .u64 base (Int.ofNat disp) .rax
        else .loadMem .u64 .rax base (Int.ofNat disp)
    buf.setIfInBounds idx i) s.code
  return { id := f.id, cc := f.cc, frameBytes := frame, maxAlign := s.align,
           spillSlots := s.slots, instrs := code.toList }

-- The temporary byte area below the cells is dead across calls. It also
-- bridges the vector bank and fixed word slots, without aliasing either.
def stage (s : Out) (v off : Nat) (write : Bool) (tmp : X86Reg := .rax) : Out :=
  let ws := s.words v
  ws.zipIdx.foldl (fun t (slot, i) =>
    let d := Int.ofNat (off + i * 8)
    if write then t.add [.loadPrivateSpill slot tmp, .storeMem .u64 .rsp d tmp]
    else t.add [.loadMem .u64 tmp .rsp d, .storePrivateSpill slot tmp])
    (s.space (off + 8 * ws.length))

def laneBin (s : Out) (op : SimdBinOp) (w : IntWidth) : Out :=
  match op with
  | .andnot => s.emit (.lane .andnot w)
  | .uaddSat => s.emit (.lane .uaddSat w)
  | .usubSat => s.emit (.lane .usubSat w)
  | .saddSat => s.emit (.lane .saddSat w)
  | .ssubSat => s.emit (.lane .ssubSat w)
  | .umulhi => s.emit (.lane .umulhi w)
  | .smulhi => s.emit (.lane .smulhi w)
  | .umin | .umax | .smin | .smax =>
    let cmp := if op = .smin ∨ op = .smax then AluOp.slt else .lt
    let l := s.labels.size
    let keep := if op = .umin ∨ op = .smin then CondCode.ne else .eq
    let t := (s.reserve 1).add [.movReg .rdx .rax, .alu cmp w .rdx .rcx, .cmpImm .rdx 0]
    ((t.patch (.cond keep l)).emit (.movReg .rax .rcx)).mark l
  | .eq | .lt | .slt =>
    let cmp := if op = .eq then AluOp.eq else if op = .lt then .lt else .slt
    s.add [.alu cmp w .rax .rcx, .movImm .rdx w.mask, .alu .mul w .rax .rdx]
  | _ =>
    let a := match op with
      | .sub => AluOp.sub | .mul => .mul | .and => .and | .or => .or | .xor => .xor
      | _ => .add
    s.emit (.alu a w .rax .rcx)

def spillOp : SimdOp → Bool
  | .bitcast .. | .permute .. | .alignr .. | .clmul .. | .bitmask .. | .widen ..
  | .narrow .. | .dot4 .. | .select .. => true
  | _ => false

def spillRep : SimdOp → Rep
  | .bitmask .. => .int .u64
  | .bitcast _ sh => .vec sh.width
  | op => .vec op.inputShape.width

def simd (s : Out) (op : SimdOp) (args : List VReg) (d : VReg) : Result Out := do
  if spillOp op then
    let t := s.bind d (spillRep op)
    return t.emit (.spillSimd op (args.map s.words) (t.words d))
  let sh := op.inputShape
  let w := sh.lane
  let n := sh.byteSize
  let lanes := List.range sh.laneCount
  let atLane := fun i => Int.ofNat (i * w.byteWidth)
  let t ← match op, args with
    | .extract _ i, [x] =>
      if i ≥ sh.laneCount then throw "invalid lane"
      return ((stage s x 0 true).bind d (.int w)).add
        [.loadMem w .rax .rsp (atLane i), .storePrivateSpill d .rax]
    | .hsum _, [x] =>
      let t := (stage s x 0 true).emit (.movImm .rax 0)
      let t := lanes.foldl (fun u i =>
        u.add [.loadMem w .rcx .rsp (atLane i), .alu .add w .rax .rcx]) t
      return (t.bind d (.int w)).emit (.storePrivateSpill d .rax)
    | .splat _, [x] =>
      pure (lanes.foldl (fun u i => u.emit (.storeMem w .rsp (atLane i) .rax))
        ((s.space n).emit (.loadPrivateSpill x .rax)))
    | .insert _ i, [x, y] =>
      if i ≥ sh.laneCount then throw "invalid lane"
      pure ((stage s x 0 true).add [.loadPrivateSpill y .rax, .storeMem w .rsp (atLane i) .rax])
    | .shift a _, [x, y] =>
      let k := match a with | .shl => AluOp.shl | .shr => .shr | .sar => .sar
      pure (lanes.foldl (fun u i => u.add [.loadMem w .rax .rsp (atLane i),
        .alu k w .rax .rcx, .storeMem w .rsp (atLane i) .rax])
        ((stage s x 0 true).emit (.loadPrivateSpill y .rcx)))
    | .bin a _, [x, y] =>
      let t := stage (stage s x 0 true) y n true
      pure (lanes.foldl (fun u i =>
        let l := if a = .hadd then 2 * i else i
        let r := if a = .hadd then l + 1 else sh.laneCount + i
        let u := u.add [.loadMem w .rax .rsp (atLane l), .loadMem w .rcx .rsp (atLane r)]
        (laneBin u a w).emit (.storeMem w .rsp (atLane i) .rax)) t)
    | _, _ => throw "invalid SIMD operands"
  return stage (t.bind d (.vec sh.width)) d 0 false

def compute (s : Out) (op : PureOp) (xs : List VReg) (d : VReg) : Result Out := do
  match op, xs with
  | .const w v, [] =>
    return (s.bind d (.int w)).add [.movImm .rax (w.trunc64 v), .storePrivateSpill d .rax]
  | .toWord, [x] | .ptrAddr, [x] => return s.copy x d
  | .unop u, [x] =>
    return (s.bind d (.int (u.resultWidth .w64))).add
      [.loadPrivateSpill x .rax, .unop u .rax .rax, .storePrivateSpill d .rax]
  | .select w, [c,x,y] =>
    return (s.bind d (.int w)).add [.loadPrivateSpill c .rax, .loadPrivateSpill x .rcx,
      .loadPrivateSpill y .rdx, .select w, .storePrivateSpill d .rax]
  | .alu a, [x,y] =>
    let w := s.width x
    return (s.bind d (.int w)).add [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .alu a w .rax .rcx, .storePrivateSpill d .rax]
  | .divNz rem sign, [x,y] =>
    return s.add [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .divNz rem sign .rax .rax .rcx, .storePrivateSpill d .rax]
  | .ptrEq, [x,y] =>
    let l := s.labels.size
    let t := (s.reserve 1).add [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .cmpReg .rax .rcx, .movImm .rax 1]
    let t := ((t.patch (.cond .eq l)).emit (.movImm .rax 0)).mark l
    return t.emit (.storePrivateSpill d .rax)
  | .simd a _, args => simd s a args d
  | _, _ => throw "invalid scalar operands"

def ghost (s : Out) : GhostOp → Out
  | .castPosVal d _ x _ | .deposit d _ x .. => s.alias x d (s.rep x)
  | .castMem ty d x .. => s.alias x d (.ptr (layoutTy ty))
  | .uncastMem d x .. => s.alias x d (.ptr bytesTy)
  | .alignWeaken d .. | .alignStep d .. => s.bind d .erased
  | _ => s

def runtime (p : Prog) (index : Nat) (name : String) : PhysInstr :=
  let id := match p.externs.find? (fun e => decide (e.name = name)) with
    | some e => e.id
    | none => p.externs.foldl (fun n e => max n (e.id + 1)) 0 + index
  .callExtern id name

def layout (p : Prog) (tid : Nat) : Result ContainerLayout :=
  match p.schema.lookup? tid with
  | some cl => .ok cl
  | none => .error "unknown container"

def pack (p : Prog) (pid : Nat) : Result PackDecl :=
  match p.packs.lookup? pid with
  | some pd => .ok pd
  | none => .error "unknown pack"

-- Inline edges consume schema depth. A stored pack terminates the descent.
def fields (p : Prog) (off : Nat) (ty : Elem) :
    Nat → Result (List (Nat × BitsRep))
  | 0 => .error "recursive inline layout"
  | n + 1 => do
    match ty with
    | .bits b _ => return [(off, b)]
    | .pack pid _ reps =>
      let pd ← pack p pid
      unless pd.slotCount == reps.length do throw "pack layout mismatch"
      return (List.range pd.slotCount).map fun i => (off + 8*i, .int .u64)
    | .data tid _ =>
      let cl ← layout p tid
      let [arm] := cl.arms | throw "project the active variant before accessing fields"
      let parts ← arm.fields.mapM fun f => fields p (off + f.off) (layoutTy f.ty) n
      return parts.flatten

def access (s : Out) (write : Bool) (v off : Nat) (b : BitsRep) : Out :=
  let d := Int.ofNat off
  let t := if write then s else s.bind v (bitsRep b)
  match b with
  | .vec sh =>
    if write then
      (stage t v 0 true).add [.loadVec sh.width .xmm0 .rsp 0, .storeVec sh.width .r10 d .xmm0]
    else
      stage (t.add [.loadVec sh.width .xmm0 .r10 d, .storeVec sh.width .rsp 0 .xmm0]) v 0 false
  | _ =>
    let w := match bitsRep b with | .int k | .sse k => k | _ => IntWidth.u64
    if write then t.add [.loadPrivateSpill v .rax, .storeMem w .r10 d .rax]
    else t.add [.loadMem w .rax .r10 d, .storePrivateSpill v .rax]

def transfer (p : Prog) (s : Out) (write : Bool) (ptr : Nat) (vs : List VReg) :
    Result Out := do
  let fs ← fields p 0 (← s.pointee ptr) (p.schema.length + 1)
  unless fs.length == vs.length do throw "memory operand count"
  return (vs.zip fs).foldl (fun t (v, off, b) => access t write v off b)
    (s.emit (.loadPrivateSpill ptr .r10))

def putTag (p : Prog) (s : Out) (tid arm ptr : Nat) : Result Out := do
  let cl ← layout p tid
  let (off,w) ← match cl.disc with
    | .unit => return s
    | .nicheZero off =>
      if arm != 0 then return s
      pure (off, IntWidth.u64)
    | .tag off w => pure (off,w)
  return s.add [.loadPrivateSpill ptr .r10, .movImm .rax (UInt64.ofNat arm),
                .storeMem w .r10 (Int.ofNat off) .rax]

def makePack (p : Prog) (s : Out) (pid arm : Nat) (tag : Option VReg)
    (ds xs : List VReg) : Result Out := do
  let pd ← pack p pid
  let some a := pd.arms[arm]? | throw "unknown pack arm"
  unless ds.length == pd.slotCount && xs.length == a.valTypes.length && xs.length ≤ ds.length do
    throw "pack operand count"
  let t ← match pd.disc, tag with
    | .tag, some v =>
      if arm ≥ 2^64 then throw "pack arm exceeds word range"
      pure (s.lit v arm)
    | .tag, none => throw "missing pack tag"
    | _, _ => pure s
  -- In particular, unused arm-zero slots include the niche itself.
  let t := (xs.zip ds).foldl (fun u (x,d) => u.alias x d (.int .u64)) t
  return (ds.drop xs.length).foldl (fun u d => u.lit d 0) t

def unpack (pd : PackDecl) (s : Out) (arm : Nat) (xs ds zs : List VReg) :
    Result Out := do
  let some a := pd.arms[arm]? | throw "unknown pack arm"
  unless ds.length == a.valTypes.length && ds.length ≤ xs.length do throw "open pack arity"
  let t := (xs.zip (ds.zip a.valTypes)).foldl (fun u (x,d,ty) => u.alias x d (valRep ty)) s
  return zs.foldl (fun u z => u.bind z .erased) t

def splitIndex (s : Out) (i len pre one post : Nat) : Out :=
  ((((s.bind one .erased).bind pre .len).bind post .len).copy i pre).add
    [.loadPrivateSpill len .rax, .loadPrivateSpill i .rcx,
     .alu .sub .u64 .rax .rcx, .leaDisp .rax .rax (-1), .storePrivateSpill post .rax]

def project (s : Out) (ptr d one : Nat) (f : FieldLayout) : Out :=
  ((s.bind d (.ptr (layoutTy f.ty))).bind one .erased).add
    [.loadPrivateSpill ptr .rax, .leaDisp .rax .rax (Int.ofNat f.off), .storePrivateSpill d .rax]

def memory (p : Prog) (s : Out) (op : MemOp) : Result Out := do
  match op with
  | .load ptr _ _ _ _ ds _ | .take ptr _ _ _ _ _ ds _ => transfer p s false ptr ds
  | .store ptr _ _ _ _ xs | .put ptr _ _ _ _ _ xs _ => transfer p s true ptr xs
  | .putTag tid a ptr .. => putTag p s tid a ptr
  | .mkPack pid _ a _ _ tag ds _ xs .. => makePack p s pid a tag ds xs
  | .openPack pid _ _ _ xs _ ds zs _ => unpack (← pack p pid) s 0 xs ds zs
  | .splitCut lo hi _ cut len =>
    return (((s.bind lo .len).bind hi .len).copy cut lo).add
      [.loadPrivateSpill len .rax, .loadPrivateSpill cut .rcx,
       .alu .sub .u64 .rax .rcx, .storePrivateSpill hi .rax]
  | .splitIdxPos pre one post _ _ i len => return splitIndex s i len pre one post
  | .lenJoin d x y =>
    return (s.bind d .len).add [.loadPrivateSpill x .rax, .loadPrivateSpill y .rcx,
      .alu .add .u64 .rax .rcx, .storePrivateSpill d .rax]
  | .lenBytes d stride len =>
    return (s.bind d .len).add [.loadPrivateSpill len .rax, .movImm .rcx (UInt64.ofNat stride),
      .alu .mul .u64 .rax .rcx, .storePrivateSpill d .rax]
  | .oneLen d _ => return (s.bind d .len).lit d 1
  | .zeroLen d .. => return (s.bind d .len).lit d 0
  | .ptrSplit lo hi stride ptr len _ =>
    let r := s.rep ptr
    return ((s.alias ptr lo r).bind hi r).add [.loadPrivateSpill len .rax,
      .movImm .rcx (UInt64.ofNat stride), .alu .mul .u64 .rax .rcx,
      .loadPrivateSpill ptr .rcx, .alu .add .u64 .rax .rcx, .storePrivateSpill hi .rax]
  | .ptrJoin d x _ => return s.alias x d (s.rep x)
  | .ptrField d one tid a i ptr _ =>
    let cl ← layout p tid
    let some arm := cl.arms[a]? | throw "unknown layout arm"
    let some f := arm.fields[i]? | throw "unknown field"
    return project s ptr d one f
  | .pushStack bytes a _ _ _ _ len ptr proof .. =>
    unless a != 0 && (a &&& (a-1)) == 0 do throw "invalid stack alignment"
    let off := alignUp s.cells a
    let t := (((s.bind proof .erased).bind ptr (.ptr bytesTy)).bind len .len).lit len bytes
    let t := (t.patch (.cell off)).emit (.storePrivateSpill ptr .rax)
    return { t with cells := off + bytes, align := max t.align a }
  | .popStack .. => return s
  | .freeCell ptr .. => return s.add [.loadPrivateSpill ptr .rdi, runtime p 1 "rt_free_cell"]
  | .staticPtr ptr len _ _ id =>
    let some st := p.lookupStatic? id | throw "unknown static"
    let some stride := st.elemTy.byteSize? .w64 p.schema | throw "unknown static element size"
    if stride == 0 then throw "zero static stride"
    let t := ((s.bind ptr (.ptr (layoutTy st.elemTy))).bind len .len).lit len (st.bytes.length / stride)
    return t.add [.leaRipStatic .rax id 0, .storePrivateSpill ptr .rax]
  | .mkFnPtr d fid sid =>
    return (s.bind d (.fn sid)).add [.leaRipFn .rax fid, .storePrivateSpill d .rax]
  | .mkClosure d sid _ ptr .. => return s.alias ptr d (.fn sid)

def atomicWidth : AtomicTy PoolRef → IntWidth
  | .scalar w => w
  | _ => .u64

-- CMPXCHG16B reads RDX:RAX, writes RCX:RBX and reports success in RSI.
-- Preserve the callee-saved RBX in a volatile register throughout.
def pairStart (s : Out) (ptr : Nat) : Out :=
  s.add [.loadPrivateSpill ptr .r10, .movReg .r8 .rbx, .movImm .rax 0, .movImm .rdx 0]

def atomicRead (s : Out) (ty : AtomicTy PoolRef) (ord : SyncOrder) (ptr : Nat)
    (ds : List VReg) : Result Out := do
  match ty, ds with
  | .pair128 _, [lo,hi] =>
    -- Compare zero with zero, so either path leaves the original bytes intact.
    return (pairStart s ptr).add [.movImm .rbx 0, .movImm .rcx 0,
      .atomicCas128 ord .rsi .r10 0, .movReg .rbx .r8,
      .storePrivateSpill lo .rax, .storePrivateSpill hi .rdx]
  | .pair128 _, _ => throw "expected two atomic load results"
  | _, [d] =>
    let w := atomicWidth ty
    return (s.bind d (.int w)).add [.loadPrivateSpill ptr .r10, .atomicLoad w ord .rax .r10 0,
      .storePrivateSpill d .rax]
  | _, _ => throw "expected one atomic load result"

def atomicWrite (s : Out) (ty : AtomicTy PoolRef) (ord : SyncOrder) (ptr : Nat)
    (xs : List VReg) : Result Out := do
  match ty, xs with
  | .pair128 _, [lo,hi] =>
    let l := s.labels.size
    let t := ((pairStart s ptr).reserve 1).add [.loadPrivateSpill lo .rbx, .loadPrivateSpill hi .rcx]
    let t := (t.mark l).add [.atomicCas128 ord .rsi .r10 0, .cmpImm .rsi 0]
    return (t.patch (.cond .eq l)).emit (.movReg .rbx .r8)
  | .pair128 _, _ => throw "expected two atomic store inputs"
  | _, [x] => return s.add [.loadPrivateSpill ptr .r10, .loadPrivateSpill x .rax,
      .atomicStore (atomicWidth ty) ord .r10 0 .rax]
  | _, _ => throw "expected one atomic store input"

def compareSwap (s : Out) (ty : AtomicTy PoolRef) (ord : SyncOrder) (ptr : Nat)
    (exp des old : List VReg) (ok : Nat) : Result Out := do
  match ty, exp, des, old with
  | .pair128 _, [a,b], [c,d], [lo,hi] =>
    return s.add [.loadPrivateSpill ptr .r10, .movReg .r8 .rbx,
      .loadPrivateSpill a .rax, .loadPrivateSpill b .rdx,
      .loadPrivateSpill c .rbx, .loadPrivateSpill d .rcx,
      .atomicCas128 ord .rsi .r10 0, .movReg .rbx .r8,
      .storePrivateSpill lo .rax, .storePrivateSpill hi .rdx, .storePrivateSpill ok .rsi]
  | .pair128 _, _, _, _ => throw "expected atomic pairs"
  | _, [a], [b], [d] =>
    let w := atomicWidth ty
    return (s.bind d (.int w)).add [.loadPrivateSpill ptr .r10, .loadPrivateSpill a .rax,
      .loadPrivateSpill b .rcx, .atomicCas w ord .rax .rsi .r10 0 .rax .rcx,
      .storePrivateSpill d .rax, .storePrivateSpill ok .rsi]
  | _, _, _, _ => throw "invalid compare-exchange operands"

def effect (p : Prog) (s : Out) (op : EffectOp) : Result Out := do
  match op with
  | .ioEmit x _ => return s.add [.loadPrivateSpill x .rdi, .ioEmit .rdi]
  | .mmioLoad d w addr _ =>
    return (s.bind d (.int w)).add [.loadPrivateSpill addr .r10, .mmioLoad w .rax .r10,
      .storePrivateSpill d .rax]
  | .mmioStore w addr x _ =>
    return s.add [.loadPrivateSpill addr .r10, .loadPrivateSpill x .rax, .mmioStore w .r10 .rax]
  | .atomicLoad ty ord _ ptr _ _ _ _ _ ds _ => atomicRead s ty ord ptr ds
  | .atomicStore ty ord _ ptr _ xs .. => atomicWrite s ty ord ptr xs
  | .atomicRmw a w ord _ ptr _ x dst .. =>
    let t := s.add [.loadPrivateSpill ptr .r10, .loadPrivateSpill x .rcx,
      .atomicRmw a w ord .rax .r10 0 .rcx]
    match dst with
    | none => return t
    | some d => return (t.bind d (.int w)).emit (.storePrivateSpill d .rax)
  | .atomicCas ty _ ord _ _ ptr _ exp des old ok .. => compareSwap s ty ord ptr exp des old ok
  | .fence kind _ xs ds =>
    unless xs.length == ds.length do throw "fence upgrade arity"
    let i := match kind with
      | .compiler => PhysInstr.compilerFence
      | .mem k scope => .fence k scope
      | .globalExpedited => .globalBarrier
    return (xs.zip ds).foldl (fun u (x,d) => u.alias x d (u.rep x)) (s.emit i)
  | .cpuRelax _ => return s.emit .cpuRelax
  | .atomicWaitEq w ptr _ exp .. =>
    let t := s.add [.loadPrivateSpill ptr .rdi, .loadPrivateSpill exp .rsi]
    if w = .u32 then return t.emit (runtime p 2 "rt_futex_wait_eq")
    let l := s.labels.size
    let t := ((t.reserve 1).mark l).add
      [.cpuRelax, .atomicLoad w .relaxed .rax .rdi 0, .cmpReg .rax .rsi]
    return t.patch (.cond .eq l)

def step (p : Prog) (s : Out) : Instr → Result Out
  | .pure op args d => compute s op args d
  | .mem op => memory p s op
  | .effect op => effect p s op
  | .ghost op => .ok (ghost s op)

-- All arm labels are reserved consecutively. Success is arm zero for
-- binary tests, and uncons selects arm zero for the empty length.
def selectTwo (s : Out) (l : Label) (cc : CondCode) : Out :=
  (s.patch (.cond cc l)).patch (.jump (l+1))

def dispatch (s : Out) (l n : Nat) : Result Out := do
  if n == 0 then throw "empty dispatch"
  if n == 1 then return s.patch (.jump l)
  if n - 1 ≥ 2^31 then throw "dispatch table exceeds x86 immediate range"
  let t := (s.emit (.cmpImm .rax (Int.ofNat (n-1)))).patch (.cond .ge (l+n-1))
  return t.patch (.table (List.range' l (n-1)))

def matchTest (p : Prog) (s : Out) (l n tid ptr : Nat) : Result Out := do
  let cl ← layout p tid
  unless cl.arms.length == n do throw "container arm count"
  match cl.disc with
  | .unit => return s.patch (.jump l)
  | .tag off w =>
    dispatch (s.add [.loadPrivateSpill ptr .r10, .loadMem w .rax .r10 (Int.ofNat off)]) l n
  | .nicheZero off =>
    unless n == 2 do throw "niche arm count"
    return selectTwo (s.add [.loadPrivateSpill ptr .r10, .loadMem .u64 .rax .r10 (Int.ofNat off),
      .cmpImm .rax 0]) l .eq

def packTest (p : Prog) (s : Out) (l n pid : Nat) (tag : Option VReg)
    (xs : List VReg) : Result Out := do
  let pd ← pack p pid
  unless pd.arms.length == n do throw "pack arm count"
  match pd.disc with
  | .unit => return s.patch (.jump l)
  | .tag =>
    let some v := tag | throw "missing tag"
    dispatch (s.emit (.loadPrivateSpill v .rax)) l n
  | .nicheNull i | .nicheZero i =>
    unless n == 2 do throw "niche arm count"
    let some v := xs[i]? | throw "missing niche slot"
    return selectTwo (s.add [.loadPrivateSpill v .rax, .cmpImm .rax 0]) l .eq

def alignment (s : Out) (ptr a : Nat) : Result Out := do
  unless a != 0 && a < 2^64 && (a &&& (a-1)) == 0 do throw "invalid alignment"
  return s.add [.loadPrivateSpill ptr .rax, .movImm .rcx (UInt64.ofNat (a-1)), .testReg .rax .rcx]

def divideLen (s : Out) (l len stride d : Nat) : Result Out := do
  if stride == 0 || stride ≥ 2^64 then throw "invalid stride"
  let t := (s.bind d .len).add [.loadPrivateSpill len .rax, .movImm .rcx (UInt64.ofNat stride),
    .divNz true false .rdx .rax .rcx, .cmpImm .rdx 0]
  let t := (t.patch (.cond .ne (l+1))).add
    [.divNz false false .rax .rax .rcx, .storePrivateSpill d .rax]
  return t.patch (.jump l)

def takeCompare (k : Nat) : List PhysInstr :=
  if k < 2^31 then [.cmpImm .rax (Int.ofNat k)]
  else [.movImm .rcx (UInt64.ofNat k), .cmpReg .rax .rcx]

def takeSubtract (k tail : Nat) : List PhysInstr :=
  let sub := [PhysInstr.alu .sub .u64 .rax .rcx, .storePrivateSpill tail .rax]
  if k < 2^31 then .movImm .rcx (UInt64.ofNat k) :: sub else sub

def binaryTest (p : Prog) (s : Out) (l : Label) (c : NarrowCond) : Result Out := do
  match c with
  | .brNz x d =>
    match s.rep x with
    | .len =>
      return selectTwo ((s.bind d .erased).add [.loadPrivateSpill x .rax, .cmpImm .rax 0]) l .ne
    | _ =>
      return selectTwo (s.add [.loadPrivateSpill x .rax, .storePrivateSpill d .rax,
        .cmpImm .rax 0]) l .ne
  | .brLt x len d | .brLe x len d =>
    let cc := match c with | .brLt .. => CondCode.lt | _ => .le
    return selectTwo (s.add [.loadPrivateSpill x .rax, .storePrivateSpill d .rax,
      .loadPrivateSpill len .rcx, .cmpReg .rax .rcx]) l cc
  | .brUnconsLen len _ eq one tail =>
    let t := (((s.bind eq .erased).bind one .erased).bind tail .len).add
      [.loadPrivateSpill len .rax, .cmpImm .rax 0]
    let t := (t.patch (.cond .eq l)).add [.leaDisp .rax .rax (-1), .storePrivateSpill tail .rax]
    return t.patch (.jump (l+1))
  | .brTakeBytes len k _ one tail =>
    let t := (s.bind one .erased).bind tail .len
    if k ≥ 2^64 then return t.patch (.jump (l+1))
    let t := t.add (.loadPrivateSpill len .rax :: takeCompare k)
    let t := (t.patch (.cond .lt (l+1))).add (takeSubtract k tail)
    return t.patch (.jump l)
  | .brAdj ptr len other eq =>
    return selectTwo ((s.bind eq .erased).add [.loadPrivateSpill ptr .rax,
      .loadPrivateSpill len .rcx, .alu .add .u64 .rax .rcx, .loadPrivateSpill other .rcx,
      .cmpReg .rax .rcx]) l .eq
  | .brAligned ptr a d => return selectTwo (← alignment (s.bind d .erased) ptr a) l .eq
  | .brDivLen len stride d => divideLen s l len stride d
  | .brPoolCastPod ty ptr len d dl =>
    let some a := ty.align? .w64 p.schema | throw "unknown Pod alignment"
    let some n := ty.byteSize? .w64 p.schema | throw "unknown Pod size"
    if a == 1 then return ← divideLen (s.alias ptr d (.ptr (layoutTy ty))) l len n dl
    let t ← alignment s ptr a
    divideLen ((t.patch (.cond .ne (l+1))).alias ptr d (.ptr (layoutTy ty))) l len n dl
  | .brAllocCell bytes a minA _ _ _ len ptr proof .. =>
    -- Reject a small alignment before allocating, so no failure edge leaks.
    let t := (((s.bind proof .erased).bind ptr (.ptr bytesTy)).bind len .len)
    if minA ≥ 2^64 then return t.patch (.jump (l+1))
    let t := t.add [.loadPrivateSpill bytes .rdi, .loadPrivateSpill a .rsi,
      .movImm .rdx (UInt64.ofNat minA), .cmpReg .rsi .rdx]
    let t := (t.patch (.cond .lt (l+1))).add [runtime p 0 "rt_alloc_aligned", .cmpImm .rax 0]
    let t := (t.patch (.cond .eq (l+1))).emit (.storePrivateSpill ptr .rax)
    return (t.copy bytes len).patch (.jump l)
  | .brHasFeat .. | .brSpawn .. => return s.patch (.jump (l+1))
  | _ => throw "expected binary test"

def test (p : Prog) (s : Out) (l n : Nat) (c : NarrowCond) : Result Out := do
  match c with
  | .brSwitch x count =>
    unless n == count + 1 do throw "switch arm count"
    dispatch (s.emit (.loadPrivateSpill x .rax)) l n
  | .brMatch tid ptr .. => matchTest p s l n tid ptr
  | .brOpenPack pid _ _ tag xs .. => packTest p s l n pid tag xs
  | .brLtIdx i j .. =>
    unless n == 3 do throw "index comparison needs three arms"
    let t := s.add [.loadPrivateSpill i .rax, .loadPrivateSpill j .rcx, .cmpReg .rax .rcx]
    return ((t.patch (.cond .lt l)).patch (.cond .eq (l+1))).patch (.jump (l+2))
  | _ =>
    unless n == 2 do throw "binary branch arm count"
    binaryTest p s l c

def armEntry (p : Prog) (s : Out) (c : NarrowCond) (k : Nat) : Result Out := do
  match c with
  | .brLtIdx i j len _ _ pre one post rem =>
    let (a,b) := if k == 2 then (j,i) else (i,j)
    let t := splitIndex s a len pre one post
    if k == 1 then return t
    return t.add [.loadPrivateSpill b .rax, .loadPrivateSpill a .rcx, .alu .sub .u64 .rax .rcx,
      .leaDisp .rax .rax (-1), .storePrivateSpill rem .rax]
  | .brMatch tid ptr _ _ (.pool arms) =>
    let cl ← layout p tid
    let some arm := cl.arms[k]? | throw "unknown arm"
    let some ds := arms[k]? | throw "missing projections"
    unless ds.length == arm.fields.length do throw "projection count"
    return (ds.zip arm.fields).foldl (fun u ((d,one),f) => project u ptr d one f) s
  | .brOpenPack pid _ _ _ xs _ specs =>
    let some a := specs[k]? | throw "missing arm binders"
    unpack (← pack p pid) s k xs a.valDsts a.zeroWitDsts
  | _ => return s

/-! ABI transfers. Register moves finish before stack arguments overwrite
the staging area. Incoming offsets, including tail-call stores, are relative
to the caller's pre-CALL rsp and are resolved by frame placement. -/

inductive Direction where
  | entry | call | tail | receive | send

def Direction.reading : Direction → Bool
  | .entry | .receive => true
  | _ => false

structure Moves where
  out : Out
  gp : List X86Reg
  vec : List X86Xmm
  stack : List (Nat × Nat) := []
  bytes : Nat := 0
  align : Nat := 16

def stacked (m : Moves) (v a : Nat) : Moves :=
  let off := alignUp m.bytes a
  let ws := m.out.words v
  let stack := ws.zipIdx.foldl (fun acc (x,i) => (x, off + 8*i) :: acc) m.stack
  { m with stack, bytes := off + ws.length * 8, align := max a m.align }

def moveOne (dir : Direction) (m : Moves) (v : VReg) : Moves :=
  let s := m.out
  match s.rep v with
  | .erased => m
  | .sse w =>
    -- Scalar SSE ports carry only the low 32 or 64 bits. Initialize the
    -- entire transfer area before a full-width register load.
    match m.vec with
    | [] => stacked m v 8
    | x :: xs =>
      let t := s.space 16
      let t := if dir.reading then
          t.add [.storeVec .v128 .rsp 0 x, .loadMem w .r10 .rsp 0, .storePrivateSpill v .r10]
        else
          t.add [.loadPrivateSpill v .r10, .storeMem .u64 .rsp 0 .r10,
            .movImm .r10 0, .storeMem .u64 .rsp 8 .r10, .loadVec .v128 x .rsp 0]
      { m with out := t, vec := xs }
  | .vec w _ =>
    match m.vec with
    | [] => stacked m v w.align
    | x :: xs =>
      let t := if dir.reading then stage (s.emit (.storeVec w .rsp 0 x)) v 0 false .r10
               else (stage s v 0 true .r10).emit (.loadVec w x .rsp 0)
      { m with out := t, vec := xs }
  | _ =>
    match m.gp with
    | [] => stacked m v 8
    | r :: rs =>
      let i := if dir.reading then PhysInstr.storePrivateSpill v r else .loadPrivateSpill v r
      { m with out := s.emit i, gp := rs }

def marshal (s : Out) (dir : Direction) (cc : CallConv) (vs : List VReg) :
    Result Out := do
  let ret := match dir with | .send | .receive => true | _ => false
  let gp := if ret then x86RetGprs cc else x86ArgGprs cc
  let vec := if ret then x86RetXmms cc else x86ArgXmms cc
  let m := vs.foldl (moveOne dir) { out := s, gp, vec }
  let t := m.out
  match dir with
  | .receive | .send =>
    unless m.stack.isEmpty do throw "return exceeds ABI register banks"
    return t
  | .entry =>
    let t := m.stack.foldl (fun u (v,off) =>
      (u.patch (.incoming off false)).emit (.storePrivateSpill v .rax)) t
    return { t with incomingBytes := m.bytes }
  | .tail =>
    if m.bytes > s.incomingBytes then throw "tail call grows incoming stack area"
    return m.stack.foldl (fun u (v,off) =>
      (u.emit (.loadPrivateSpill v .rax)).patch (.incoming off true)) t
  | .call =>
    let t := m.stack.foldl (fun u (v,off) =>
      u.add [.loadPrivateSpill v .rax, .storeMem .u64 .rsp (Int.ofNat off) .rax]) t
    return { t with work := max t.work m.bytes, align := max t.align m.align }

structure Callee where
  cc : CallConv
  returns : List (ValTy PoolRef)
  jump : PhysInstr
  setup : List PhysInstr := []
  args : List VReg

def resolve (p : Prog) (s : Out) (target : CallTarget) (args : List VReg)
    (tail : Bool) : Result Callee := do
  match target with
  | .direct fid =>
    let some f := p.lookupFunc? fid | throw "unknown function"
    return { cc := f.cc, returns := f.retVals, args,
             jump := if tail then .tailJmpDirect fid else .callDirect fid }
  | .extern id =>
    if tail then throw "external tail call"
    let some e := p.lookupExtern? id | throw "unknown extern"
    return { cc := e.cc, returns := e.sig.retVals, args, jump := .callExtern id e.name }
  | .indirect v | .closure v =>
    let .fn sid := s.rep v | throw "missing function pointer type"
    let some sig := p.sigs.lookup? sid | throw "unknown function signature"
    let (setup,args) := match target with
      | .closure _ => ([PhysInstr.loadPrivateSpill v .r10, .loadMem .u64 .r10 .r10 0], v :: args)
      | _ => ([PhysInstr.loadPrivateSpill v .r10], args)
    return { cc := .fast, returns := sig.retVals, setup, args,
             jump := if tail then .tailJmpIndirect .r10 else .callIndirect .r10 }

def invoke (p : Prog) (s : Out) (target : CallTarget) (args ds : List VReg) :
    Result Out := do
  let c ← resolve p s target args false
  unless ds.length == c.returns.length do throw "call result arity"
  let t ← marshal s .call c.cc c.args
  let t := ((t.add c.setup).emit c.jump).ports (ds.zip c.returns)
  marshal t .receive c.cc ds

structure Scope where
  cc : CallConv
  joins : List (JoinId × Label × ValPorts) := []
  head : Option (Label × ValPorts) := none

mutual
def lower (p : Prog) (ctx : Scope) (s : Out) : Expr → Result Out
  | .step i next => do
    let t ← step p s i
    lower p ctx t next
  | .call target args _ ds _ _ _ next => do
    let t ← invoke p s target args ds
    lower p ctx t next
  | .threadJoin .. =>
    -- The solo runtime never issues a handle. A join is unreachable, even
    -- when the successful spawn arm contains one. Retain its acquire boundary.
    .ok (s.add [.fence .acquire .system, .trap])
  | .jp j ps _ _ body cont => do
    let l := s.labels.size
    let t := (s.reserve 1).ports ps
    let t ← lower p { ctx with joins := (j,l,ps) :: ctx.joins } t cont
    lower p ctx (t.mark l) body
  | .loop init _ _ ps _ _ body => do
    let l := s.labels.size
    let t ← parallel ((s.reserve 1).ports ps) init ps
    lower p { ctx with head := some (l,ps) } (t.mark l) body
  | .branch c arms => do
    let l := s.labels.size
    let n := arms.length
    if n == 0 then throw "empty branch"
    let t ← test p (s.reserve n) l n c
    lowerArms p ctx t c l 0 arms
  | .jmp j args .. => do
    let some (l,ps) := ctx.joins.lookup j | throw "unbound join"
    return (← parallel s args ps).patch (.jump l)
  | .contLoop args .. => do
    let some (l,ps) := ctx.head | throw "no enclosing loop"
    return (← parallel s args ps).patch (.jump l)
  | .tailCall target args .. => do
    let c ← resolve p s target args true
    let t ← marshal s .tail c.cc c.args
    return ((t.add c.setup).patch .leave).emit c.jump
  | .ret vs .. => do
    let t ← marshal s .send ctx.cc vs
    return (t.patch .leave).emit .ret
  | .exit v _ => .ok (s.add [.loadPrivateSpill v .rdi, runtime p 3 "rt_exit"])
  | .trap _ => .ok (s.emit .trap)

def lowerArms (p : Prog) (ctx : Scope) (s : Out) (c : NarrowCond) (l k : Nat) :
    List Expr → Result Out
  | [] => .ok s
  | a :: rest => do
    let t ← armEntry p (s.mark (l+k)) c k
    let t ← lower p ctx t a
    lowerArms p ctx t c l (k+1) rest
end

def function (p : Prog) (f : Func) : Result PhysFunc := do
  let s : Out := { reps := Array.replicate f.numVals (.int .u64),
                   nextSlot := f.numVals, slots := f.numVals }
  let t ← marshal ((s.patch .enter).ports f.paramVals) .entry f.cc (f.paramVals.map Prod.fst)
  finish f (← lower p { cc := f.cc } t f.body)

-- Runtime calls also need declarations for the physical external transition.
def declare (es : List PhysExtern) : PhysInstr → List PhysExtern
  | .callExtern id name =>
    if es.any (fun e => e.id == id) then es else es ++ [⟨id,name,.sysv⟩]
  | _ => es

end SeedX86

/-- Lower verified, preorder-dense ANF directly to physical instructions.
The seed uses the solo execution policy and the two result registers of
each ABI bank. The caller supplies the same program that passed verification. -/
def lowerSeedX86 (prog : Prog) : Except String PhysProg :=
  if prog.wordWidth != .w64 then .error "lowerSeedX86 requires 64-bit words" else do
  unless wordPacks prog.packs do throw "seed pack slots must fit one word"
  let fs ← prog.funcs.mapM (SeedX86.function prog)
  let es := prog.externs.map fun e => PhysExtern.mk e.id e.name e.cc
  let es := fs.foldl (fun ds f => f.instrs.foldl SeedX86.declare ds) es
  let ss := prog.statics.map fun st => PhysStatic.mk st.id st.align st.bytes st.relocs
  return { funcs := fs, main := prog.main, externs := es, statics := ss }

end LambekBackend
