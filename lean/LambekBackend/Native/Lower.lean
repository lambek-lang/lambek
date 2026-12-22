import LambekBackend.Native.LowerArm32
import LambekBackend.Native.LowerThumb2
import LambekBackend.Native.LowerRV32
import LambekBackend.Native.V1V2

namespace LambekBackend
open LambekSpec

namespace NativeLower
open RegAlloc

abbrev Code := List NativeInstr
abbrev Result := Except String

def wordB (a : ArchId) := a.wordWidth.byteWidth
def wordW (a : ArchId) := a.wordWidth.intWidth
def maxA (a : ArchId) := a.wordWidth.maxAddr
def align0 (a : ArchId) := a.stackAlign

def raw (i : A64Instr) := NativeInstr.a (.raw i)
def arm (is : List A64Instr) := is.map raw
def intel (is : List PhysInstr) := is.map NativeInstr.x
def av (is : List VecA64Instr) := is.map NativeInstr.av
def xv (is : List VecX86Instr) := is.map NativeInstr.xv

def imm (d : A64Reg) (n : Nat) : Code :=
  (List.range 4).filterMap fun k =>
    let half := (n >>> (16*k)) % 65536
    if k == 0 then some (raw (.movz .w64 (.reg d) half k))
    else if half == 0 then none else some (raw (.movk .w64 (.reg d) half k))

def plus (d : A64Reg) (b : A64BaseReg) (n : Nat) : Code :=
  if n < 4096 then [raw (.addImm .w64 (.reg d) b n false)]
  else imm d n ++ [raw (.addExtSp (.reg d) b (.reg d))]

def memSize : IntWidth → A64MemSize
  | .u8 => .b8 | .u16 => .h16 | .u32 => .w32 | .u64 => .x64

def amem (store : Bool) (w : IntWidth) (r : A64Reg) (b : A64BaseReg) (n : Nat) : Code :=
  let sz := memSize w
  let op := if store then A64Instr.strUoff else A64Instr.ldrUoff
  if n % w.byteWidth == 0 && n / w.byteWidth < 4096 then
    [raw (op sz (.reg r) b (n / w.byteWidth))]
  else if n < 256 then
    [raw ((if store then A64Instr.stur else A64Instr.ldur) sz (.reg r) b (Int.ofNat n))]
  else
    let tmp := if r == .x17 || b == .reg .x17 then A64Reg.x16 else .x17
    imm tmp n ++ [raw ((if store then A64Instr.strReg else A64Instr.ldrReg) sz (.reg r) b (.reg tmp))]

def qmem (store : Bool) (r : A64Vec) (b : A64BaseReg) (n : Nat) : Code :=
  if h : n / 16 < 4096 then
    if n % 16 == 0 then
      [.av (if store then .strQImm r b (n / 16) h else .ldrQImm r b (n / 16) h)]
    else imm .x17 n ++ [.av (if store then .strQReg r b .x17 else .ldrQReg r b .x17)]
  else imm .x17 n ++ [.av (if store then .strQReg r b .x17 else .ldrQReg r b .x17)]

def slot (store : Bool) (r : NativeReg) (n : Nat) (w : SimdWidth := .v128) : Code :=
  match r with
  | .x86Gpr x => [.x (if store then .storeMem .u64 .rsp n x else .loadMem .u64 x .rsp n)]
  | .a64Gpr x => amem store .u64 x .sp n
  | .x86Vec x => [.x (if store then .storeVec w .rsp n x else .loadVec w x .rsp n)]
  | .a64Vec x => qmem store x .sp n
  | .a32Gpr x => LowerArm32.mem store .u32 x .sp n
  | .t2Gpr x => LowerThumb2.mem store .u32 x .sp n
  | .rv32Gpr x => LowerRV32.mem store .u32 x .sp n

/-- Identity lane shuffle for an XMM copy. All frame transfers use unaligned moves. -/
def copy128 (d x : X86Xmm) : Code :=
  if d == x then [] else xv [.pshufd d x 0xe4]

def mov (d s : NativeReg) (w : SimdWidth := .v128) : Result Code :=
  if d == s then .ok [] else
  match d,s with
  | .x86Gpr a,.x86Gpr b => .ok [.x (.movReg a b)]
  | .a64Gpr a,.a64Gpr b => .ok [raw (.orrReg .w64 (.reg a) .xzr (.reg b))]
  | .x86Vec a,.x86Vec b => .ok (match w with
    | .v128 => copy128 a b
    | .v256 => xv [.vpor a b b]
    | .v512 => [.x (.movXmm .v512 a b)])
  | .a64Vec a,.a64Vec b => .ok [.av (.movVec a b)]
  | .x86Gpr a,.x86Vec b => .ok [.xv (.movqFromXmm a b)]
  | .x86Vec a,.x86Gpr b => .ok [.xv (.movqToXmm a b)]
  | .a64Gpr a,.a64Vec b => .ok [.av (.umov .d a b 0)]
  | .a64Vec a,.a64Gpr b => .ok (av [.eor a a a,.insGpr .d a 0 (.reg b)])
  | .a32Gpr a,.a32Gpr b => .ok (LowerArm32.mov a b)
  | .t2Gpr a,.t2Gpr b => .ok (LowerThumb2.mov a b)
  | .rv32Gpr a,.rv32Gpr b => .ok (LowerRV32.mov a b)
  | _,_ => .error "cross-architecture move"

/-- Clobbers x86 flags on zero. Address formation, rematerialization, transfers,
ALU/SIMD operands and runtime arguments run before any dependent comparison.
The lane clamps and divisibility tests also materialize before CMP. Dispatch,
wait and select consume their flags locally. See alloc for a live-flags move. -/
def literal (d : NativeReg) (v : Nat) (w : SimdWidth := .v128) : Code :=
  match d with
  | .x86Gpr x =>
    if v == 0 then xv [.xor32 x]
    else if v < 2^32 then xv [.movImm32 x (UInt32.ofNat v)]
    else [.x (.movImm x (UInt64.ofNat v))]
  | .a64Gpr x => imm x v
  | .x86Vec x => [.xv (match w with
    | .v128 => .pxor x x | .v256 => .vpxor x x x | .v512 => .vpxord512 x x x)]
  | .a64Vec x => [.av (.eor x x x)]
  | .a32Gpr x => LowerArm32.imm x v
  | .t2Gpr x => LowerThumb2.imm x v
  | .rv32Gpr x => LowerRV32.imm x v

def stackAddr (r : NativeReg) (n : Nat) : Result Code :=
  match r with
  | .x86Gpr x => .ok [.x (.leaDisp x .rsp n)]
  | .a64Gpr x => .ok (plus x .sp n)
  | .a32Gpr x => .ok (LowerArm32.stackAddr x n)
  | .t2Gpr x => .ok (LowerThumb2.stackAddr x n)
  | .rv32Gpr x => .ok (LowerRV32.plus x .sp n)
  | _ => .error "expected address register"

def symbol (r : NativeReg) (id : FuncId) : Result Code :=
  match r with
  | .x86Gpr x => .ok [.x (.leaRipFn x id)]
  | .a64Gpr x => .ok [.a (.symAdrp x (.func id)),.a (.symAddLo12 x x (.func id))]
  | .a32Gpr x => .ok (LowerArm32.symbol x (.func id))
  | .t2Gpr x => .ok (LowerThumb2.symbol x (.func id))
  | .rv32Gpr x => .ok (LowerRV32.symbol x (.func id))
  | _ => .error "expected code pointer register"

def alignUp (n a : Nat) := (n+a-1)/a*a

structure Needs where
  outgoing : Nat := 0
  outAlign : Nat := 1
  resultAlign : Nat := 1
  results : Nat := 0
  packet : Nat := 0
  stack : List (Nat × Nat × Nat) := []
  stage : Nat := 0
  temp : Nat := 0
  calls : Bool := false
  indirect : Bool := false
  workers : List FuncId := []
  globalFence : Bool := false
  usesAvx2 : Bool := false
  dispatchVnni : Bool := false
  ordered : Bool := false
  variableShift : Bool := false

def Needs.dispatchBmi2 (r : Needs) (arch : ArchId) (f : MSSAFunc) :=
  r.variableShift && f.hasBmi2 arch

def wideSlots (slots : List CallSlot) := slots.any fun s => s.cls.width != .v128

def wideRegs (slots : List CallSlot) := slots.any fun
  | .reg _ cl => cl.width != .v128
  | _ => false

def slotAlignment (arch : ArchId) (slots : List CallSlot) :=
  slots.foldl (fun alignment s => match s with
    | .mem _ cl => max alignment (cl.abiBytes arch.wordWidth)
    | _ => alignment) (align0 arch)

def Needs.call (r : Needs) (arch : ArchId) (a : CallABI) :=
  { r with usesAvx2 := r.usesAvx2 || wideSlots a.args || wideSlots a.rets
           calls := true, outgoing := max r.outgoing a.stackBytes, results := max r.results a.sretBytes
           outAlign := max r.outAlign (slotAlignment arch a.args)
           resultAlign := max r.resultAlign (slotAlignment arch a.rets) }

def bytes (ww : WordWidth) (cs : Classes) (xs : List Nat) := (xs.map (fun x => (cls cs x).bytes ww)).sum

def scratch : ArchId → NativeReg
  | .x86_64 => .x86Gpr .r11 | .aarch64 => .a64Gpr .x16
  | .armv6 => .a32Gpr .r12
  | .thumbv8m => .t2Gpr .r12
  | .riscv32 => .rv32Gpr .t0

/-- Before frame layout, memory identities are spill indices. Afterwards
they are disjoint SP offsets. Captures and the cycle slot are fresh. -/
inductive HomeSlot where
  | reg (r : NativeReg)
  | mem (n : Nat)
  | capture (n : Nat)
  | temp
deriving DecidableEq

abbrev HomeMove := HomeSlot × HomeSlot × VClass

def homeSlot (h : Homes) (x : Nat) : Option HomeSlot :=
  match h[x]?.join with
  | some (.reg r) => some (.reg r)
  | some (.spill k ..) => some (.mem k)
  | _ => none

/-- Sinks (including fan-out) drain before a cycle is broken. Put memory
destinations first so every cycle touching memory saves a memory home.
A GPR save then implies a register-only cycle, free to use scratch even
though memCopy clobbers it. The saved width belongs to the old source. -/
def scheduleHomes (ms : List HomeMove) : List HomeMove := Id.run do
  let edges := ms.filter fun (s,d,_) => s != d
  let (mem,regs) := edges.partition fun (_,d,_) => match d with
    | .mem _ => true | _ => false
  let pairs := (mem ++ regs).map fun (s,d,_) => (s,d)
  let mut tmp := HomeSlot.temp
  let mut out := #[]
  for (s,d) in Copies.schedule .temp pairs.length pairs do
    let save := d == .temp
    let edge := edges.find? fun (x,y,_) => if save then x == s else y == d
    let cl := (edge.map (·.2.2)).getD .gpr
    if save then
      tmp := match s with
        | .reg r => if r.bank == .gpr then .reg (scratch r.arch) else .temp
        | _ => .temp
    out := out.push (if s == .temp then tmp else s, if save then tmp else d, cl)
  return out.toList

def cycleBytes (ww : WordWidth) (ms : List HomeMove) :=
  ms.foldl (fun n (_,d,cl) => if d == .temp then max n (cl.abiBytes ww) else n) 0

def stages (h : Homes) (x : Nat) : Bool :=
  match h[x]?.join with
  | some (.remat q) => !q.bases.isEmpty
  | _ => false

def Needs.transfer (r : Needs) (ww : WordWidth) (cs : Classes) (h : Homes) (xs : List Nat) (ps : MPorts := []) :=
  let n := xs.foldl (fun n x => if stages h x then n + ((cls cs x).abiBytes ww) else n) 0
  -- A capture is a source only, so it cannot participate in a cycle.
  let ms := (xs.zip ps).filterMap fun (x,y,cl) => do
    return (← homeSlot h x, ← homeSlot h y, cl)
  { r with stage := max r.stage (n + cycleBytes ww (scheduleHomes ms)) }

-- An indirect return reloads the hidden pointer after each rematerialization.
-- Even an immediate needs scratch, but each field reuses the same address.
def Needs.ret (r : Needs) (ww : WordWidth) (cs : Classes) (h : Homes) (xs : List Nat) (a : CallABI) :=
  match a.returnABI with
  | .sret _ =>
    { r with stage := xs.foldl (fun n (x : Nat) => match h[x]?.join with
      | some (.remat _) => max n ((cls cs x).abiBytes ww)
      | _ => n) r.stage }
  | _ => r.transfer ww cs h xs

def Needs.thread (r : Needs) (ww : WordWidth) (cs : Classes) (xs : List Nat) :=
  { r with calls := true, packet := max r.packet (bytes ww cs xs) }

/-- Actual clobbers of the leaf membarrier stubs, excluding the reserved
veneer and syscall temporaries. BL additionally overwrites the link. -/
def barrierRegs : ArchId → List NativeReg
  | .x86_64 => [.x86Gpr .rax,.x86Gpr .rcx,.x86Gpr .rdi,.x86Gpr .rsi]
  | .aarch64 => [.a64Gpr .x0,.a64Gpr .x1,.a64Gpr .x30]
  | .armv6 => [.a32Gpr .r0,.a32Gpr .r1]
  | .thumbv8m | .riscv32 => []

def wideOp : MSSAInstr → Bool
  | .simdOp op .. => op.inputShape.width == .v256 || op.inputShape.width == .v512
  | .loadVec .v256 .. | .storeVec .v256 .. | .loadVec .v512 .. | .storeVec .v512 .. => true
  | _ => false

-- Mutually exclusive scopes can demand different sizes and alignments.
-- Their common slot must satisfy both maxima independently.
private def reserveColor (k n a : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [(k,n,a)]
  | (j,m,b)::rest =>
    if j == k then (k,max n m,max a b)::rest
    else (j,m,b)::reserveColor k n a rest

def Needs.step (r : Needs) (arch : ArchId) (i : MSSAInstr) :=
  let r := { r with usesAvx2 := r.usesAvx2 || wideOp i }
  let r := match i with
    | .depPreserve .. | .fence .. | .atomicLoad .. => { r with ordered := true }
    | _ => r
  match i with
  | .alu op w .. => { r with variableShift := r.variableShift || bmi2Shift op w }
  | .stackAlloc k n a _ => { r with stack := reserveColor k n a r.stack }
  | .fence .globalExpedited => if arch.isBareMetal then r else { r with calls := true, globalFence := true }
  | .simdOp op .. =>
    let size := op.inputShape.byteSize
    let space := match op with
      | .bitcast .. => 0
      | .splat _ | .clmul .v512 _ => 0
      | .dot4 .v512 _ => 6*size
      | .permute .v256 | .dot4 .v256 _ => 128
      | _ => max 64 (3*size+24)
    let dot := match arch, op with
      | .x86_64, .dot4 .v512 true | .aarch64, .dot4 .v128 _ => true
      | _,_ => false
    { r with temp := max space r.temp, dispatchVnni := r.dispatchVnni || dot }
  | .atomicCas128 .. | .atomicLoad128 .. | .atomicStore128 .. => { r with temp := max 56 r.temp }
  | .unop (.popcnt _) .. =>
    let b := arch.popcntTempBytes
    if b == 0 then r else { r with temp := max b r.temp }
  -- A32 and Thumb pushFrame saves LR whenever the frame is nonempty. Reserve a
  -- word even for CAS so a leaf can use LR as scratch in the exclusive loop.
  | .atomicCas .. =>
    if arch == ArchId.thumbv8m || arch == ArchId.armv6 then { r with temp := max (wordB arch) r.temp } else r
  | .atomicRmw .. | .divConst _ _ _ _ true .. =>
    if arch == ArchId.riscv32 then r else { r with temp := max (wordB arch) r.temp }
  | _ => { r with calls := r.calls || runtimeCall arch i }

structure Scope where
  joins : Verify.Table (Nat × MPorts) := .nil
  back : Option (Nat × MPorts) := none
  avxTargets : Verify.Table Unit := .nil

mutual
def needsIn (arch : ArchId) (env : Scope) (cs : Classes) (h : Homes) (r : Needs) : MSSAExpr → Needs
  | .step i n => needsIn arch env cs h (r.step arch i) n
  | .call k xs _ a n =>
    let r := { r with indirect := r.indirect || !(targetRegs k).isEmpty }
    needsIn arch env cs h ((r.call arch a).transfer arch.wordWidth cs h xs) n
  | .spawn fn xs _ y z =>
    let r := { (r.thread arch.wordWidth cs xs).transfer arch.wordWidth cs h xs with workers := fn::r.workers }
    needsIn arch env cs h (needsIn arch env cs h r y) z
  | .join _ ds n => needsIn arch env cs h (r.thread arch.wordWidth cs ds) n
  | .jp j ps b n =>
    needsIn arch { env with joins := env.joins.put j (0,ps) } cs h (needsIn arch env cs h r b) n
  | .loop xs ps b =>
    needsIn arch { env with back := some (0,ps) } cs h (r.transfer arch.wordWidth cs h xs ps) b
  | .branch _ es => armNeeds arch env cs h r es
  | .exit _ => { r with calls := true }
  | .tailCall (.extern _) xs a => (r.call arch a).transfer arch.wordWidth cs h xs
  | .tailCall k xs _ => { r.transfer arch.wordWidth cs h xs with indirect := r.indirect || !(targetRegs k).isEmpty }
  | .ret xs a => r.ret arch.wordWidth cs h xs a
  | .jmp j xs => r.transfer arch.wordWidth cs h xs (((env.joins.get j).map Prod.snd).getD [])
  | .contLoop xs => r.transfer arch.wordWidth cs h xs ((env.back.map Prod.snd).getD [])
  | _ => r

def armNeeds (arch : ArchId) (env : Scope) (cs : Classes) (h : Homes) (r : Needs) : List MSSAExpr → Needs
  | [] => r
  | e::es => armNeeds arch env cs h (needsIn arch env cs h r e) es
end

def needs (arch : ArchId) (cs : Classes) (h : Homes) (r : Needs) (e : MSSAExpr) :=
  let r := { r with outAlign := max r.outAlign (align0 arch), resultAlign := max r.resultAlign (align0 arch) }
  needsIn arch {} cs h r e

structure Frame where
  spec : NativeFrame
  spills : Array Nat
  stack : List (Nat × Nat)
  saved : List (NativeReg × Nat)
  hidden : Nat
  result : Nat
  packet : Nat
  stage : Nat
  vecTemp : Nat
  temp : Nat
  link : Bool
  target : Nat
  savedAux : Option Nat := none

def reserve (f : NativeFrame) (n a : Nat) : NativeFrame × Nat :=
  let off := alignUp f.bytes a
  if n == 0 then (f,off) else
  ({ f with bytes := off+n, align := max f.align a, slots := ⟨off,n,a⟩ :: f.slots },off)

def frame (arch : ArchId) (f : MSSAFunc) (r : Needs) (keepTempLive := false) : Result Frame := do
  if r.packet > 65504 then throw "worker packet too large"
  let usesAvx2 ← match arch with
    | .x86_64 => pure (r.usesAvx2 || wideSlots f.abi.args || wideSlots f.abi.rets ||
        f.alloc.any (fun (x,_) => (cls f.classes x).width != .v128))
    | .aarch64 | .thumbv8m | .riscv32 | .armv6 => pure false
  let wb := wordB arch
  let alignment := align0 arch
  let (s,_) := reserve ⟨0,alignment,[],usesAvx2⟩ r.outgoing (max alignment r.outAlign)
  let (s,target) := reserve s (if r.indirect then wb else 0) wb
  let vecReload := f.alloc.any fun (_,loc) => match loc with
    | .remat (.roLoadVec ..) => true | _ => false
  let barrierBytes := if r.globalFence then (barrierRegs arch).length * wb else 0
  -- Wrappers spill an explicit link register after any saved packet pointer.
  -- Vector reloads borrow temp during transfers.
  -- An XMM scratch can alias a live YMM or ZMM. Reserve the full
  -- preservation width for up to four scratch registers in mixed code.
  let tempBytes := match arch with
    | .x86_64 => if r.temp < 64 then r.temp else
        f.alloc.foldl (fun n (x,_) => max n (4 * (cls f.classes x).bytes arch.wordWidth)) r.temp
    | _ => r.temp + if keepTempLive && (targetABI arch .sysv).linkReg.isSome then wb else 0
  let (s,temp) := reserve s (max barrierBytes (if vecReload then max 64 tempBytes else tempBytes)) alignment
  let (s,hidden) := reserve s (if f.abi.sretBytes > 0 then wb else 0) wb
  let saveAux := arch.savesAux f.cc
  let (s,auxOff) := reserve s (if saveAux then wb else 0) wb
  let mut s := s
  let mut saved := []
  for reg in (f.shrinkWrap.saves.flatMap Prod.snd).eraseDups do
    let size := if reg.bank == .vec then 16 else wb
    let (next,n) := reserve s size size
    saved := (reg,n)::saved
    s := next
  let mut spills := #[]
  for (_,_,sz) in f.spillLayout do
    let (next,n) := reserve s sz sz
    spills := spills.push n
    s := next
  -- Argument staging ends before the callee writes results. A worker
  -- packet can coexist with staging, but never with a call's results.
  let shared := if r.packet == 0 then r.stage else r.packet
  let (s₁,result) := reserve s (max r.results shared) (max r.resultAlign alignment)
  let (s₁,stage) := if r.packet == 0 then (s₁,result) else reserve s₁ r.stage alignment
  let vecTempBytes := f.alloc.foldl (fun n (x,_) =>
    let cl := cls f.classes x
    if cl.bank == .vec then max n (cl.bytes arch.wordWidth) else n) 0
  let (s₁,vecTemp) := reserve s₁ vecTempBytes (max alignment vecTempBytes)
  s := s₁
  let mut stack := []
  for (k,n,a) in r.stack do
    if a == 0 || a &&& (a-1) != 0 then throw "invalid stack alignment"
    let (next,off) := reserve s (max 1 n) a
    stack := (k,off)::stack
    s := next
  if s.bytes + s.align ≥ 2^31 then throw "frame too large"
  let spec := { s with bytes := alignUp s.bytes alignment, slots := s.slots.reverse }
  return ⟨spec,spills,stack,saved,hidden,result,result,stage,vecTemp,temp,
    r.calls || spec.bytes > 0 || f.abi.stackBytes > 0,target,if saveAux then some auxOff else none⟩

def aux (arch : ArchId) : NativeReg := (targetABI arch .fast).sretReg

def prologue (a : ArchId) (f : Frame) : Code :=
  let n := f.spec.bytes
  let k := f.spec.align
  if !f.link then [] else
  match a with
  | .x86_64 =>
    if k > 16 then [.x (.enterFrame n k)]
    else intel [.pushReg .rbp,.movReg .rbp .rsp] ++ (if n == 0 then [] else [.x (.subRsp n)])
  | .aarch64 =>
    let init := arm [.stpPre (.reg .x29) .xzr .sp (-2),.addImm .w64 (.reg .x29) .sp 0 false]
    if n == 0 then init
    else if n < 4096 && k == 16 then init ++ [raw (.subImm .w64 .sp .sp n false)]
    else init ++ imm .x16 n ++ [raw (.subReg .w64 (.reg .x16) (.reg .x29) (.reg .x16))] ++
      (if k == 16 then [] else imm .x17 (2^64-k) ++ [raw (.andReg .w64 (.reg .x16) (.reg .x16) (.reg .x17))]) ++
      [raw (.addImm .w64 .sp (.reg .x16) 0 false)]
  | .armv6 => LowerArm32.prologue n k f.savedAux
  | .thumbv8m => LowerThumb2.prologue n k f.savedAux
  | .riscv32 => LowerRV32.prologue n k

def epilogue (a : ArchId) (f : Frame) : Code :=
  if !f.link then [] else
  match a with
  | .x86_64 => intel [.movReg .rsp .rbp,.popReg .rbp]
  | .aarch64 => arm [.addImm .w64 .sp (.reg .x29) 0 false,.ldpPost (.reg .x29) .xzr .sp 2]
  | .armv6 => LowerArm32.epilogue f.savedAux
  | .thumbv8m => LowerThumb2.epilogue f.savedAux
  | .riscv32 => LowerRV32.epilogue

def trap : ArchId → Code
  | .x86_64 => [.x .trap] | .aarch64 => [raw (.brk 0)]
  | .armv6 => [LowerArm32.raw (.bkpt 0)]
  | .thumbv8m => [LowerThumb2.raw (.bkpt 0)]
  | .riscv32 => [LowerRV32.raw .ebreak]

def retCode : ArchId → Code
  | .x86_64 => [.x .ret] | .aarch64 => [raw (.ret .x30)]
  | .armv6 => [LowerArm32.raw (.bx .lr)]
  | .thumbv8m => [LowerThumb2.raw (.bx .lr)]
  | .riscv32 => [LowerRV32.raw (.jalr .x0 .ra 0)]

def rt (a : ArchId) (name : String) (id := 0) : Code :=
  match a with
  | .x86_64 => [.x (.callExtern id name)]
  | .aarch64 => [.a (.symBranch true (.extern id name))]
  | .armv6 => [.a32 (.symBranch true (.runtime name))]
  | .thumbv8m => [.t2 (.symBranch true (.runtime name))]
  | .riscv32 => [.rv (.symJal .ra (.runtime name))]

def cc : AluOp → CondCode
  | .lt => .lt | .le => .le | .slt => .slt | .sle => .sle | _ => .eq

def acc : CondCode → A64Cond
  | .eq => .eq | .ne => .ne | .lt => .cc | .le => .ls | .gt => .hi | .ge => .cs
  | .slt => .lt | .sle => .le | .sgt => .gt | .sge => .ge | .sign => .mi
  | .noSign => .pl | .overflow => .vs | .noOverflow => .vc

def bits (d x : A64Reg) (w : IntWidth) (signed := false) : Code :=
  if w == .u64 then
    if d == x then [] else [raw (.orrReg .w64 (.reg d) .xzr (.reg x))]
  else [raw ((if signed then A64Instr.sbfm else A64Instr.ubfm) .w64 (.reg d) (.reg x) 0 (w.bitWidth-1))]

def acmp (x y : A64Reg) := raw (.subsReg .w64 .xzr (.reg x) (.reg y))
def aset (d : A64Reg) (cond : A64Cond) :=
  raw (.csinc .w64 (Phys.invert cond) (.reg d) .xzr .xzr)

def aalu (op : AluOp) (w : IntWidth) (d x y : A64Reg) : Code :=
  let sz := if w == .u64 then A64Width.w64 else .w32
  let z := A64ValReg.reg d
  let l := A64ValReg.reg x
  let r := A64ValReg.reg y
  let finish := if w.byteWidth < 4 then bits d d w else []
  match op with
  | .eq | .lt | .le | .slt | .sle =>
    let sign := op == .slt || op == .sle
    let conv := w != .u64 && sign
    (if conv then bits .x16 x w true ++ bits .x17 y w true else []) ++
      [acmp (if conv then .x16 else x) (if conv then .x17 else y),aset d (acc (cc op))]
  | .umulhi | .smulhi =>
    let signed := op == .smulhi
    if w == .u64 then [raw (if signed then .smulh d x y else .umulh d x y)]
    else bits .x16 x w signed ++ bits .x17 y w signed ++
      arm [.madd .w64 z (.reg .x16) (.reg .x17) .xzr,.ubfm .w64 z z w.bitWidth (2*w.bitWidth-1)]
  | .shl | .shr | .sar | .rol | .ror =>
    let rotate := op == .rol || op == .ror
    let narrow := w.byteWidth < 4
    let k := if narrow || op == .rol then A64ValReg.reg .x17 else r
    let prep := (if op == .rol then [raw (.subReg .w64 k .xzr r)] else []) ++
      (if narrow then [raw (.ubfm .w64 k (if op == .rol then k else r) 0 (w.bitWidth.log2-1))] else [])
    if rotate && narrow then
      prep ++ arm [.lsrv .w64 (.reg .x16) l k,.subReg .w64 k .xzr k,
        .addImm .w64 (.reg .x17) (.reg .x17) w.bitWidth false,
        .lslv .w64 z l k,.orrReg .w64 z z (.reg .x16)] ++ finish
    else
      let extra := narrow && op == .sar
      let fn := if rotate then A64Instr.rorv else if op == .sar then A64Instr.asrv
        else if op == .shr then A64Instr.lsrv else A64Instr.lslv
      prep ++ (if extra then bits .x16 x w true else []) ++
        [raw (fn sz z (if extra then .reg .x16 else l) k)] ++ finish
  | _ =>
    let i := match op with
      | .add => A64Instr.addReg sz z l r
      | .sub => .subReg sz z l r
      | .and => .andReg sz z l r
      | .or => .orrReg sz z l r
      | .xor => .eorReg sz z l r
      | _ => .madd sz z l r .xzr
    raw i :: finish

/-- Bitfield moves rotate in the physical register width. The end of the
source field and the shift count instead use the IR width. -/
def aaluImm (op : AluOp) (w : IntWidth) (d x : A64Reg) (m : Nat) : Option Code := do
  let aw := if w == .u64 then A64Width.w64 else .w32
  let z := A64ValReg.reg d
  let r := A64ValReg.reg x
  let n := w.bitWidth
  if op == .and then
    guard (m != 0 && ISel.powerOfTwo (m+1))
    return [raw (.ubfm aw z r 0 m.log2)]
  if (w == .u64 || w == .u32) && (op == .add || op == .sub) && m < 4096 then
    let fn := if op == .add then A64Instr.addImm else A64Instr.subImm
    return [raw (fn aw (.reg d) (.reg x) m false)]
  let k ← match op with
    | .mul => if ISel.powerOfTwo m then some m.log2 else none
    | .shl | .shr | .sar => some (m % n)
    | _ => none
  if k == 0 then
    if n < 32 then return bits d x w
    return if d == x then [] else [raw (.orrReg aw z .xzr r)]
  if op == .shr then return [raw (.ubfm aw z r k (n-1))]
  if op == .sar then
    return [raw (.sbfm aw z r k (n-1))] ++ (if n < 32 then bits d d w else [])
  return [raw (.ubfm aw z r (A64.bits aw - k) (n-1-k))]

def xalu (op : AluOp) (w : IntWidth) (d x y : X86Reg) : Code :=
  if d == x then [.x (.alu op w d y)]
  else if d == y && [.add,.mul,.umulhi,.smulhi,.and,.or,.xor,.eq].contains op then
    [.x (.alu op w d x)]
  else if op == .add && w == .u64 then [.x (.leaSib d x y 1 0)]
  else if d != y then intel [.movReg d x,.alu op w d y]
  else intel [.movReg .r10 x,.alu op w .r10 y,.movReg d .r10]

def alu (op : AluOp) (w : IntWidth) (d x y : NativeReg) : Result Code :=
  match d,x,y with
  | .x86Gpr d,.x86Gpr x,.x86Gpr y => .ok (xalu op w d x y)
  | .a64Gpr d,.a64Gpr x,.a64Gpr y => .ok (aalu op w d x y)
  | .a32Gpr d,.a32Gpr x,.a32Gpr y => .ok (LowerArm32.alu op w d x y)
  | .t2Gpr d,.t2Gpr x,.t2Gpr y => .ok (LowerThumb2.alu op w d x y)
  | .rv32Gpr d,.rv32Gpr x,.rv32Gpr y => .ok (LowerRV32.alu op w d x y)
  | _,_,_ => .error "expected integer ALU operands"

def aunary (t : Nat) (op : UnOp) (d x : A64Reg) : Code :=
  let z := A64ValReg.reg d
  match op with
  | .trunc w => bits d x w
  | .sext w => bits d x w true
  | .bnot w => raw (.ornReg .w64 z .xzr (.reg x)) :: bits d d w
  | .bswap .u8 => bits d x .u8
  | .bswap .u16 => raw (.rev16 false d x) :: bits d d .u16
  | .bswap w => [raw (.rev (w == .u64) d x)]
  | .clz w => [raw (.clz true d x)] ++
    (if w == .u64 then [] else [raw (.subImm .w64 (.reg d) (.reg d) (64-w.bitWidth) false)])
  | .ctz w =>
    (if w == .u64 then [] else imm .x16 (2^w.bitWidth) ++
      [raw (.orrReg .w64 (.reg .x16) (.reg x) (.reg .x16))]) ++
    arm [.rbit true d (if w == .u64 then x else .x16),.clz true d d]
  | .popcnt _ =>
    qmem true .v31 .sp t ++ av [.eor .v31 .v31 .v31,.insGpr .d .v31 0 (.reg x),
      .cnt .v31 .v31,.addv .b .v31 .v31,.umov .b d .v31 0] ++ qmem false .v31 .sp t

def xshiftImm (op : ShiftImmOp) (w : IntWidth) (d : X86Reg) (n : Nat)
    (h : w = .u32 ∨ w = .u64) : VecX86Instr :=
  .shiftImm op w d (UInt8.ofNat (n % w.bitWidth)) h (by
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ 256) (Nat.mod_lt n (by cases w <;> decide)))

/-- ISel passes unsigned word patterns. Recover the signed representative
before deciding whether sign extension of the encoded imm32 is exact. -/
def xaluImm (op : AluOp) (w : IntWidth) (d x : X86Reg) (n : Nat) : Option Code := do
  let pre := if d == x then [] else intel [.movReg d x]
  let post := if w == .u64 then [] else intel [.unop (.trunc w) d d]
  let signed := ISel.signedWord .w64 n
  if n == 0 && [.add,.sub,.or,.xor,.shl,.shr,.sar,.rol,.ror].contains op then return pre ++ post
  if op == .mul then
    if n == 1 then return pre ++ post
    if ISel.powerOfTwo n then
      if w == .u64 then return pre ++ xv [xshiftImm .shl .u64 d n.log2 (by decide)]
      return pre ++ xv [xshiftImm .shl .u32 d n.log2 (by decide)] ++
        (if w == .u32 then [] else post)
    if w == .u64 && [3,5,9].contains n && x != .rsp then return intel [.leaSib d x x (n-1) 0]
    guard (X86.fits32 signed)
    return xv [.imulImm64 d x (UInt32.ofNat n)] ++ post
  if op == .and && n < 2^32 then
    return pre ++ xv [.andImm32 d (UInt32.ofNat n)]
  let shift : Option ShiftImmOp := match op with
    | .shl => some .shl | .shr => some .shr | .sar => some .sar
    | .rol => some .rol | .ror => some .ror | _ => none
  if let some k := shift then
    if h : w = .u32 ∨ w = .u64 then
      if n % w.bitWidth == 0 then return pre ++ post
      return pre ++ xv [xshiftImm k w d n h]
    else none
  let k ← match op with
    | .add => some AluImmOp.add | .sub => some .sub | .and => some .and
    | .or => some .or | .xor => some .xor | _ => none
  -- Preserve the one-instruction three-address form when the result moves.
  if w == .u64 && d != x && (op == .add || op == .sub) then
    let delta := if op == .add then signed else -signed
    if X86.fits32 delta then return intel [.leaDisp d x delta]
  guard (X86.fits32 signed)
  return pre ++ xv [.aluImm64 k d (UInt32.ofNat n)] ++ post

/-- Compute with unsigned magnitudes. The extra multiplier bit contributes
half the difference between the dividend and the high product. -/
def magicDiv (t : Nat) (d m k : UInt64) (rem signed : Bool) (dst src : NativeReg) : Result Code := do
  let n := ISel.magnitude dst.arch.wordWidth signed d
  let flip := signed && !rem && d.toNat >= dst.arch.wordWidth.halfAddr
  match dst,src with
  | .a32Gpr z,.a32Gpr x => return LowerArm32.magicDiv t n m.toNat k.toNat rem signed flip z x
  | .t2Gpr z,.t2Gpr x => return LowerThumb2.magicDiv t n m.toNat k.toNat rem signed flip z x
  | .rv32Gpr z,.rv32Gpr x => return LowerRV32.magicDiv n m.toNat k.toNat rem signed flip z x
  | _,_ => pure ()
  if !signed && ISel.powerOfTwo n then
    if n == 1 && !rem then return ← mov dst src
    let shift := n.log2
    match dst,src with
    | .x86Gpr z,.x86Gpr x =>
      let pre ← mov dst src
      if !rem then return pre ++ xv [xshiftImm .shr .u64 z shift (by decide)]
      if n ≤ 2^32 then return pre ++ xv [.andImm32 z (UInt32.ofNat (n-1))]
      -- Larger masks cannot be represented by a sign-extended imm32.
      return pre ++ xv [xshiftImm .shl .u64 z (64-shift) (by decide),
        xshiftImm .shr .u64 z (64-shift) (by decide)]
    | .a64Gpr z,.a64Gpr x =>
      if n == 1 then return [raw (.andReg .w64 (.reg z) (.reg x) .xzr)]
      return [raw (.ubfm .w64 (.reg z) (.reg x) (if rem then 0 else shift)
        (if rem then shift-1 else 63))]
    | _,_ => throw "invalid constant division"
  match dst,src with
  | .x86Gpr z,.x86Gpr x =>
    let pre := intel [.movReg .r10 x] ++ (if signed then
      intel [.movReg .rdx .r10] ++ xv [.shiftImm .sar .u64 .rdx 63] ++
      intel [.alu .xor .u64 .r10 .rdx,.alu .sub .u64 .r10 .rdx,.storeMem .u64 .rsp t .rdx] else [])
    let q := if k.toNat == 0 then intel [.movReg .rax .r10] else
      literal (.x86Gpr .rax) m.toNat ++ xv [.mul64NoPush .r10] ++
      intel [.movReg .rax .r10,.alu .sub .u64 .rax .rdx] ++ xv [.shiftImm .shr .u64 .rax 1] ++
      intel [.alu .add .u64 .rax .rdx] ++ xv [xshiftImm .shr .u64 .rax (k.toNat-1) (by decide)]
    return pre ++ q ++ (if rem then literal (.x86Gpr .r11) n ++ intel [
      .alu .mul .u64 .rax .r11,.alu .sub .u64 .r10 .rax,.movReg .rax .r10] else []) ++
      (if signed then [.x (.loadMem .u64 .rdx .rsp t)] ++
        (if flip then [.x (.unop (.bnot .u64) .rdx .rdx)] else []) ++
        intel [.alu .xor .u64 .rax .rdx,.alu .sub .u64 .rax .rdx] else []) ++
      (if z == .rax then [] else [.x (.movReg z .rax)])
  | .a64Gpr z,.a64Gpr x =>
    let a := A64ValReg.reg .x8
    let b := A64ValReg.reg .x16
    let c := A64ValReg.reg .x17
    let out := A64ValReg.reg z
    let pre := if signed then arm [.sbfm .w64 c (.reg x) 63 63,.eorReg .w64 a (.reg x) c,
      .subReg .w64 a a c] ++ amem true .u64 .x17 .sp t else bits .x8 x .u64
    let q := if k.toNat == 0 then bits .x16 .x8 .u64 else imm .x16 m.toNat ++
      arm [.umulh .x16 .x8 .x16,.subReg .w64 c a b,.ubfm .w64 c c 1 63,
        .addReg .w64 b b c,.ubfm .w64 b b (k.toNat-1) 63]
    return pre ++ q ++ (if rem then imm .x17 n ++ [raw (.msub .w64 b b c a)] else []) ++
      (if signed then amem false .u64 .x8 .sp t ++
        (if flip then [raw (.ornReg .w64 a .xzr a)] else []) ++
        arm [.eorReg .w64 b b a,.subReg .w64 out b a] else bits z .x16 .u64)
  | _,_ => throw "invalid constant division"


abbrev LiveVecs := List (NativeReg × SimdWidth)

structure Ctx where
  arch : ArchId
  f : MSSAFunc
  abi : TargetABI
  fr : Frame
  h : Homes
  points : Array Point
  externs : List ExternDecl
  thunks : List (FuncId × FuncId)
  ins : Hints := []
  outs : Hints := []
  liveVecs : LiveVecs := []
  avxActive : Bool := false
  feats : List IsaFeat := []
  bmi2 : Bool := false

-- Parameter witnesses dominate the entire function. Keep them separate
-- from path-local feature tests and wide operations, even at scalar joins.
private def Ctx.enabled (c : Ctx) := c.feats ++ c.f.feats

private def Ctx.avx (c : Ctx) :=
  c.avxActive || (c.arch == .x86_64 &&
    (c.f.feats.contains .avx2 || c.f.feats.contains .avx512))

-- Never run AVX on the fallback path of a feature test, or destroy
-- the high lanes of a register argument or direct vector result.
def upper (c : Ctx) (slots : List CallSlot := []) : Code :=
  if c.fr.spec.usesAvx2 && c.avx && !wideRegs slots then xv [.vzeroupper] else []

def runtime (c : Ctx) (name : String) := upper c ++ rt c.arch name

def Ctx.reg (c : Ctx) (x : Nat) (out := false) : Result NativeReg := do
  if let some r := regAt c.h x then return r
  let some r := (if out then c.outs else c.ins).lookup x | throw s!"missing register {x}"
  return r

def Ctx.stackOff (c : Ctx) (id : Nat) : Result Nat := do
  let some n := c.fr.stack.lookup id | throw "unknown local slot"
  return n

def Ctx.spill (c : Ctx) (k : Nat) : Result Nat := do
  let some n := c.fr.spills[k]? | throw "unknown spill slot"
  return n

def Ctx.width (c : Ctx) (x : Nat) := (cls c.f.classes x).width

def disp (arch : ArchId) (n : Int) := (n % Int.ofNat (maxA arch)).toNat

def addr (c : Ctx) (a : AddrMode) (d : NativeReg) : Result Code := do
  match a,d with
  | .stackSlot k off,_ => stackAddr d (disp c.arch (Int.ofNat (← c.stackOff k) + off))
  | .ripStatic k off,.x86Gpr r => return [.x (.leaRipStatic r k off)]
  | .ripStatic k off,.a64Gpr r =>
    return [.a (.symAdrp r (.static k off)),.a (.symAddLo12 r r (.static k off))]
  | .baseDisp b n,.x86Gpr r =>
    let .x86Gpr x ← c.reg b | throw "invalid base"
    if n = 0 then return ← mov d (.x86Gpr x)
    if X86.fits32 n then return [.x (.leaDisp r x n)]
    return literal (.x86Gpr .r11) (disp c.arch n) ++ [.x (.leaSib r x .r11 1 0)]
  | .baseDisp b n,.a64Gpr r =>
    let .a64Gpr x ← c.reg b | throw "invalid base"
    if n = 0 then return bits r x .u64
    if n > 0 && n < 4096 then return plus r (.reg x) n.toNat
    return imm .x17 (disp c.arch n) ++ [raw (.addReg .w64 (.reg r) (.reg x) (.reg .x17))]
  | .sib b i s n,.x86Gpr r =>
    let .x86Gpr x ← c.reg b | throw "invalid base"
    let .x86Gpr y ← c.reg i | throw "invalid index"
    if s == 16 then throw "invalid x86 scale"
    if X86.fits32 n then return [.x (.leaSib r x y s n)]
    return [.x (.leaSib .r10 x y s 0)] ++ literal (.x86Gpr .r11) (disp c.arch n) ++
      [.x (.leaSib r .r10 .r11 1 0)]
  | .sib b i s n,.a64Gpr r =>
    let .a64Gpr x ← c.reg b | throw "invalid base"
    let .a64Gpr y ← c.reg i | throw "invalid index"
    let shift := s.log2
    let idx := if s == 1 then y else A64Reg.x17
    return (if s == 1 then [] else [raw (.ubfm .w64 (.reg idx) (.reg y) (64-shift) (63-shift))]) ++
      [raw (.addReg .w64 (.reg r) (.reg x) (.reg idx))] ++
      (if n = 0 then [] else imm .x17 (disp c.arch n) ++ [raw (.addReg .w64 (.reg r) (.reg r) (.reg .x17))])
  | .ripStatic k off,.t2Gpr r => return LowerThumb2.symbol r (.static k off)
  | .baseDisp b n,.t2Gpr r =>
    let .t2Gpr x ← c.reg b | throw "invalid base"
    return LowerThumb2.plus r x (disp c.arch n)
  | .sib b i s n,.t2Gpr r =>
    let .t2Gpr x ← c.reg b | throw "invalid base"
    let .t2Gpr y ← c.reg i | throw "invalid index"
    return LowerThumb2.sib r x y s (disp c.arch n)
  | .ripStatic k off,.a32Gpr r => return LowerArm32.symbol r (.static k off)
  | .baseDisp b n,.a32Gpr r =>
    let .a32Gpr x ← c.reg b | throw "invalid base"
    return LowerArm32.plus r x (disp c.arch n)
  | .sib b i s n,.a32Gpr r =>
    let .a32Gpr x ← c.reg b | throw "invalid base"
    let .a32Gpr y ← c.reg i | throw "invalid index"
    return LowerArm32.sib r x y s (disp c.arch n)
  | .ripStatic k off,.rv32Gpr r => return LowerRV32.symbol r (.static k off)
  | .baseDisp b n,.rv32Gpr r =>
    let .rv32Gpr x ← c.reg b | throw "invalid base"
    return LowerRV32.plus r x (disp c.arch n)
  | .sib b i s n,.rv32Gpr r =>
    let .rv32Gpr x ← c.reg b | throw "invalid base"
    let .rv32Gpr y ← c.reg i | throw "invalid index"
    return LowerRV32.sib r x y s (disp c.arch n)
  | _,_ => throw "invalid address destination"

inductive Base where
  | sp | incoming | ptr (r : NativeReg)
deriving DecidableEq

def memory (write : Bool) (r : NativeReg) (b : Base) (off : Nat) (w : IntWidth)
    (vec : Option SimdWidth := none) : Result Code := do
  let n := if b == .incoming then off + r.arch.stackAlign else off
  let xb := match b with
    | .ptr (.x86Gpr x) => x | .incoming => X86Reg.rbp | _ => .rsp
  let ab := match b with
    | .ptr (.a64Gpr x) => A64BaseReg.reg x | .incoming => .reg .x29 | _ => .sp
  match r,vec with
  | .x86Gpr x,_ =>
    return [.x (if write then .storeMem w xb n x else .loadMem w x xb n)]
  | .a64Gpr x,_ => return amem write w x ab n
  | .x86Vec x,some v =>
    return [.x (if write then .storeVec v xb n x else .loadVec v x xb n)]
  | .a64Vec x,some .v128 => return qmem write x ab n
  | .a64Vec _,some _ => return trap .aarch64
  | .x86Vec x,none =>
    if write then return [.xv (.movqFromXmm .r11 x),.x (.storeMem w xb n .r11)]
    return [.x (.loadMem w .r11 xb n),.xv (.movqToXmm x .r11)]
  | .a64Vec x,none =>
    if write then return [.av (.umov .d .x16 x 0)] ++ amem true w .x16 ab n
    return amem false w .x16 ab n ++ av [.eor x x x,.insGpr .d x 0 (.reg .x16)]
  | .t2Gpr x,none =>
    let base ← match b with
      | .ptr (.t2Gpr y) => pure (T2Reg.val y) | .incoming => pure (.val .r7)
      | .sp => pure .sp | _ => throw "invalid Thumb base"
    return LowerThumb2.mem write w x base n
  | .a32Gpr x,none =>
    let base ← match b with
      | .ptr (.a32Gpr y) => pure (Arm32Reg.val y) | .incoming => pure (.val .r11)
      | .sp => pure .sp | _ => throw "invalid A32 base"
    return LowerArm32.mem write w x base n
  | .rv32Gpr x,none =>
    let base ← match b with
      | .ptr (.rv32Gpr y) => pure y | .incoming => pure RV32Reg.s0
      | .sp => pure .sp | _ => throw "invalid RV32 base"
    return LowerRV32.mem write w x base n
  | .t2Gpr _,some _ | .rv32Gpr _,some _ | .a32Gpr _,some _ => throw "vector memory on 32-bit target"

def indexed (store : Bool) (r b i : NativeReg) (scale n : Nat)
    (w : IntWidth) (v : Option SimdWidth) (avxActive := false) : Option Code := do
  match b,i with
  | .x86Gpr base,.x86Gpr idx =>
    guard (X86.fits32 (Int.ofNat n))
    let sc ← match scale with
      | 1 => some X86.Scale.one | 2 => some .two | 4 => some .four | 8 => some .eight
      | _ => none
    let off := UInt32.ofNat n
    if h : idx ≠ .rsp then
      match r,v with
      | .x86Gpr x,none =>
        return xv [if store then .storeMemSib w base idx sc off x h else .loadMemSib w x base idx sc off h]
      | .x86Vec x,some width =>
        if width == .v512 then
          return xv [if store then .storeVecSib512 base idx sc off x h else .loadVecSib512 x base idx sc off h]
        -- Even VEX.128 requires AVX. Baseline paths use SSE2 MOVDQU.
        if width == .v128 && !avxActive then
          return xv [if store then .storeSseSib base idx sc off x h else .loadSseSib x base idx sc off h]
        let wide := width == .v256
        return xv [if store then .storeVecSib wide base idx sc off x h else .loadVecSib wide x base idx sc off h]
      | _,_ => none
    else none
  | .a64Gpr base,.a64Gpr idx =>
    guard (n == 0)
    match r,v with
    | .a64Gpr x,none =>
      let size := memSize w
      if scale == 1 then
        let op := if store then A64Instr.strReg else A64Instr.ldrReg
        return [raw (op size (.reg x) (.reg base) (.reg idx))]
      guard (scale == w.byteWidth)
      let op := if store then VecA64Instr.strRegScaled else VecA64Instr.ldrRegScaled
      return av [op size (.reg x) (.reg base) (.reg idx)]
    | .a64Vec x,some .v128 =>
      if scale == 1 then return av [if store then .strQReg x (.reg base) idx else .ldrQReg x (.reg base) idx]
      guard (scale == 16)
      return av [if store then .strQRegScaled x (.reg base) idx else .ldrQRegScaled x (.reg base) idx]
    | _,_ => none
  | .t2Gpr base,.t2Gpr idx =>
    let .t2Gpr x := r | none
    guard (n == 0 && scale ≤ 8 && v.isNone)
    return LowerThumb2.indexed store w x base idx scale
  | .a32Gpr base,.a32Gpr idx =>
    let .a32Gpr x := r | none
    guard (n == 0 && ArchId.armv6.supportsIndexedScale w.byteWidth scale && v.isNone)
    return LowerArm32.indexed store w x base idx scale
  | .rv32Gpr base,.rv32Gpr idx =>
    let .rv32Gpr x := r | none
    guard (n == 0 && v.isNone)
    return LowerRV32.sib .t0 base idx scale 0 ++ LowerRV32.mem store w x .t0 0
  | _,_ => none

def access (c : Ctx) (store : Bool) (a : AddrMode) (r : NativeReg) (w : IntWidth)
    (v : Option SimdWidth := none) : Result Code := do
  match a with
  | .sib b i scale (.ofNat n) =>
    -- Only vector addressing needs to choose between legacy and VEX encodings.
    let avx := match v with | none => false | some _ => c.avx
    if let some code := indexed store r (← c.reg b) (← c.reg i) scale n w v avx then return code
  | .baseDisp b (.ofNat n) =>
    if n < 2^31 then return ← memory store r (.ptr (← c.reg b)) n w v
  | .stackSlot k (.ofNat n) => return ← memory store r .sp ((← c.stackOff k)+n) w v
  | _ => pure ()
  let b := aux c.arch
  return (← addr c a b) ++ (← memory store r (.ptr b) 0 w v)

def reloadCode (c : Ctx) (x : Nat) (r : NativeReg) : Result Code := do
  match c.h[x]?.join with
  | some (.reg s) => mov r s (c.width x)
  | some (.spill k _ w) => return slot false r (← c.spill k) w
  | some (.remat q) =>
    match q with
    | .imm v => return literal r v.toNat (c.width x)
    | .fnAddr f => symbol r f
    | .staticAddr i n => addr c (.ripStatic i n) r
    | .roLoad w a => access c false a r w
    | .roLoadVec w a => access c false a r .u64 (some w)
  | none => throw s!"unallocated source {x}"

def saveCode (c : Ctx) (x : Nat) (r : NativeReg) : Result Code := do
  match c.h[x]?.join with
  | some (.reg d) => mov d r (c.width x)
  | some (.spill k _ w) => return slot true r (← c.spill k) w
  | some (.remat _) => return []
  | none => throw s!"unallocated destination {x}"

def concat {α : Type} (xs : List α) (fn : α → Result Code) : Result Code := do
  return (← xs.mapM fn).flatten

/-- All vector registers are allocatable. Use the reserved integer identity
as a name for a disjoint frame temporary in the vector permutation. -/
def shuffle (arch : ArchId) (vecTemp : Nat) (ms : List (NativeReg × NativeReg × SimdWidth)) :
    Result Code := do
  concat [RegBank.gpr,.vec] fun bank => do
    let edges := ms.filter fun (s,d,_) => s != d && s.bank == bank
    let tmp := scratch arch
    let moves := parCopy (edges.map fun (s,d,_) => (s,d)) tmp
    concat moves fun (s,d) => do
      let w := if d == tmp then
          edges.foldl (fun w (r,_,k) => if r == s && k.byteSize > w.byteSize then k else w) SimdWidth.v128
        else ((edges.find? (fun m => m.2.1 == d)).map (·.2.2)).getD .v128
      if bank == .vec && d == tmp then return slot true s vecTemp w
      if bank == .vec && s == tmp then return slot false d vecTemp w
      mov d s w

def vecWidth : VClass → Option SimdWidth
  | .vec w => some w | _ => none

def memCopy (arch : ArchId) (src : Base) (i : Nat) (dst : Base) (j n : Nat) : Result Code :=
  let wb := wordB arch
  concat (List.range (n/wb)) fun k => do
    let r := scratch arch
    return (← memory false r src (i+wb*k) (wordW arch)) ++ (← memory true r dst (j+wb*k) (wordW arch))

-- XMM15 is outside both ABI banks but allocatable. Borrow it only for
-- the duration of a memory transfer, disjoint from the cycle slot (stage).
-- Legacy MOVDQU preserves all upper lanes. A YMM write also clears ZMM high.
private def viaVector (c : Ctx) (w : SimdWidth) (body : NativeReg → Result Code) : Result Code := do
  let r := NativeReg.x86Vec .xmm15
  let code ← body r
  if c.liveVecs.isEmpty then return code
  let save := if w == .v256 && c.liveVecs.contains (r,.v512) then SimdWidth.v512 else w
  return slot true r c.fr.vecTemp save ++ code ++ slot false r c.fr.vecTemp save

def copyValue (c : Ctx) (src : Base) (i : Nat) (dst : Base) (j : Nat) (cl : VClass) : Result Code := do
  if let (.x86_64,.vec w) := (c.arch,cl) then
    -- Includes resolved edge homes. Equal offsets alone do not identify
    -- an incoming argument with a local spill.
    if src == dst && i == j then return []
    return ← viaVector c w fun r => do
      return (← memory false r src i .u64 (some w)) ++ (← memory true r dst j .u64 (some w))
  memCopy c.arch src i dst j (cl.abiBytes c.arch.wordWidth)

def toMem (c : Ctx) (x : Nat) (b : Base) (n : Nat) (cl : VClass) : Result Code := do
  if let some r := regAt c.h x then return ← memory true r b n (wordW c.arch) (vecWidth cl)
  if let some (.spill k ..) := c.h[x]?.join then
    return ← copyValue c .sp (← c.spill k) b n cl
  if let (.x86_64,.vec w,some (.remat (.imm 0))) := (c.arch,cl,c.h[x]?.join) then
    return ← viaVector c w fun v => do
      return literal v 0 w ++ (← memory true v b n .u64 (some w))
  let r := scratch c.arch
  match c.h[x]?.join with
  | some (.remat (.roLoadVec w _)) =>
    unless c.arch.hasVec do throw "SIMD unavailable on this target"
    let v := if c.arch == .x86_64 then NativeReg.x86Vec .xmm15 else .a64Vec .v31
    return slot true v c.fr.temp w ++ (← reloadCode c x v) ++
      (← memory true v b n (wordW c.arch) (some w)) ++ slot false v c.fr.temp w
  | _ =>
    return (← reloadCode c x r) ++ (← memory true r b n (wordW c.arch))

def receive (c : Ctx) (ds : List Nat) (slots : List CallSlot) (base : Base) : Result Code := do
  let mut before := #[]
  let mut moves := []
  let mut after := #[]
  for d in ds, s in slots do
    match s, c.h[d]?.join with
    | .reg r cl,some (.reg z) => moves := (r,z,cl.width)::moves
    | .reg r _,_ => before := before.push (← saveCode c d r)
    | .mem n cl,some (.reg z) => after := after.push (← memory false z base n (wordW c.arch) (vecWidth cl))
    | .mem n cl,some (.spill k ..) =>
      before := before.push (← copyValue c base n .sp (← c.spill k) cl)
    | _,_ => throw "invalid incoming slot"
  return before.toList.flatten ++ (← shuffle c.arch c.fr.vecTemp moves) ++ after.toList.flatten

def emitHome (c : Ctx) (captures : Nat) (m : HomeMove) : Result Code := do
  let (s,d,cl) := m
  let resolve := fun h => match h with
    | HomeSlot.reg r => CallSlot.reg r cl
    | .mem n => .mem n cl
    | .capture n => .mem (captures+n) cl
    | .temp => .mem c.fr.stage cl
  match resolve s,resolve d with
  | .reg r _,.reg t _ => mov t r cl.width
  | .reg r _,.mem n _ => memory true r .sp n (wordW c.arch) (vecWidth cl)
  | .mem n _,.reg r _ => memory false r .sp n (wordW c.arch) (vecWidth cl)
  | .mem i _,.mem j _ => copyValue c .sp i .sp j cl

/-- Capture reads before overwriting their address registers. Base-free
recipes can write their destinations after the entire permutation. -/
def sendEdge (c : Ctx) (xs : List Nat) (slots : List CallSlot) : Result Code := do
  let mut pre := #[]
  let mut moves := []
  let mut after := #[]
  let mut pos := 0
  for x in xs, slot in slots do
    let d := match slot with
      | .reg r _ => HomeSlot.reg r
      | .mem n _ => .mem n
    let cl := slot.cls
    match c.h[x]?.join with
    | some (.reg r) => moves := (.reg r,d,cl)::moves
    | some (.spill k ..) => moves := (.mem (← c.spill k),d,cl)::moves
    | some (.remat q) =>
      if q.bases.isEmpty then
        match slot with
        | .reg r _ => after := after.push (← reloadCode c x r)
        | .mem n _ => after := after.push (← toMem c x .sp n cl)
      else
        pre := pre.push (x,pos,cl)
        moves := (.capture pos,d,cl)::moves
        pos := pos + (cl.abiBytes c.arch.wordWidth)
    | none => throw s!"unallocated edge source {x}"
  let code := scheduleHomes moves.reverse
  let captures := c.fr.stage + cycleBytes c.arch.wordWidth code
  let save ← concat pre.toList fun (x,n,cl) => toMem c x .sp (captures+n) cl
  return save ++ (← concat code (emitHome c captures)) ++ after.toList.flatten

/-- ABI slots are disjoint from spills. Stream stores before the register
shuffle and reloads afterwards, without scheduling outgoing memory. -/
def sendValues (c : Ctx) (xs : List Nat) (slots : List CallSlot) (base : Base)
    (overlap := false) : Result Code := do
  if overlap then
    unless base == .sp do throw "expected SP-relative edge"
    return ← sendEdge c xs slots
  let mut pre := #[]
  let mut before := #[]
  let mut moves := []
  let mut after := #[]
  let mut pos := c.fr.stage
  for x in xs, s in slots do
    match s, regAt c.h x with
    | .reg d cl,some r => moves := (r,d,cl.width)::moves
    | .mem n cl,some r => before := before.push (← memory true r base n (wordW c.arch) (vecWidth cl))
    | _,none =>
      if stages c.h x then
        pre := pre.push (← toMem c x .sp pos s.cls)
        match s with
        | .reg d cl => after := after.push (← memory false d .sp pos (wordW c.arch) (vecWidth cl))
        | .mem n cl => before := before.push (← copyValue c .sp pos base n cl)
        pos := pos + s.cls.abiBytes c.arch.wordWidth
      else
        match s with
        | .reg d _ => after := after.push (← reloadCode c x d)
        | .mem n cl => before := before.push (← toMem c x base n cl)
  return pre.toList.flatten ++ before.toList.flatten ++ (← shuffle c.arch c.fr.vecTemp moves) ++ after.toList.flatten

def edgeMoves (c : Ctx) (xs : List Nat) (ps : MPorts) : Result Code := do
  let slots ← ps.mapM fun (x,cl) => do
    match c.h[x]?.join with
    | some (.reg r) => return CallSlot.reg r cl
    | some (.spill k ..) => return CallSlot.mem (← c.spill k) cl
    | _ => throw "invalid edge destination"
  sendValues c xs slots .sp true


def jumpTo (c : Ctx) (l : Nat) : NativeInstr :=
  match c.arch with
  | .x86_64 => .x (.jmp (c.f.id,l))
  | .aarch64 => .a (.symBranch false (.label l))
  | .armv6 => .a32 (.symBranch false (.label l))
  | .thumbv8m => .t2 (.symBranch false (.label l))
  | .riscv32 => .rv (.symJal .x0 (.label l))

def branchTo (c : Ctx) (k : CondCode) (l : Nat) : NativeInstr :=
  match c.arch with
  | .x86_64 => .x (.jcc k (c.f.id,l))
  | .aarch64 => .a (.symCond (acc k) (.label l))
  | .armv6 => .a32 (.symCond (LowerArm32.cond k) (.label l))
  | .thumbv8m => .t2 (.symCond (LowerThumb2.cond k) (.label l))
  | .riscv32 => LowerRV32.branch k .t2 .x0 l

def acquire (o : SyncOrder) := o == .acquire || o == .acqRel || o == .seqCst
def release (o : SyncOrder) := o == .release || o == .acqRel || o == .seqCst

private def atomicBase (c : Ctx) (a : AddrMode) (direct : Bool) : Result (Code × NativeReg) := do
  if direct then
    if let .baseDisp p 0 := a then return ([],← c.reg p)
  let b := aux c.arch
  return (← addr c a b,b)

def atomicMem (c : Ctx) (write : Bool) (a : AddrMode) (w : IntWidth)
    (ord : SyncOrder) (r : NativeReg) : Result Code := do
  let (pre,b) ← atomicBase c a true
  match b,r with
  | .x86Gpr x,.x86Gpr y =>
    return pre ++ [.x (if write then .atomicStore w ord x 0 y else .atomicLoad w ord y x 0)]
  | .a64Gpr x,.a64Gpr y =>
    if ord == .relaxed then return pre ++ amem write w y (.reg x) 0
    return pre ++ [raw ((if write then A64Instr.stlr else A64Instr.ldar) (memSize w) (.reg y) (.reg x))]
  | .a32Gpr x,.a32Gpr y => return pre ++ LowerArm32.atomicMem write w ord x y
  | .t2Gpr x,.t2Gpr y => return pre ++ LowerThumb2.atomicMem write w ord x y
  | .rv32Gpr x,.rv32Gpr y => return pre ++ LowerRV32.atomicMem write w ord x y
  | _,_ => throw "invalid atomic memory access"

def copies (a : ArchId) (rs ds : List NativeReg) : Result Code :=
  shuffle a 0 ((rs.zip ds).map fun (r,d) => (r,d,.v128))

def rmw (c : Ctx) (op : AtomicRmwOp) (w : IntWidth) (o : SyncOrder)
    (a : AddrMode) (v : Nat) (d : Option Nat) : Result Code := do
  let (pre,base) ← atomicBase c a (c.arch == .riscv32)
  let src ← c.reg v
  let dst ← match d with
    | none => pure (scratch c.arch)
    | some x => c.reg x true
  match src,dst with
  | .x86Gpr x,.x86Gpr z => return pre ++ [.x (.atomicRmw op w o z .r10 0 x)]
  | .a64Gpr x,.a64Gpr z =>
    let t := c.fr.temp
    let old := A64ValReg.reg .x16
    let val := A64ValReg.reg .x17
    let fn := match op with
      | .add => A64Instr.addReg | .sub => A64Instr.subReg | .and => A64Instr.andReg
      | .or => A64Instr.orrReg | .xor => A64Instr.eorReg | .xchg => A64Instr.orrReg
    let status := if x == .x0 then A64Reg.x1 else .x0
    return pre ++ amem true .u64 status .sp t ++
      arm [.ldxr (memSize w) (acquire o) old (.reg .x8),
        fn .w64 val (if op == .xchg then .xzr else old) (.reg x),
        .stxr (memSize w) (release o) (.reg status) val (.reg .x8),
        .cbnz .w32 (.reg status) (-3)] ++ amem false .u64 status .sp t ++ bits z .x16 .u64
  | .a32Gpr x,.a32Gpr z => return pre ++ LowerArm32.rmw c.fr.temp op w o z x
  | .t2Gpr x,.t2Gpr z => return pre ++ LowerThumb2.rmw c.fr.temp op w z x
  | .rv32Gpr x,.rv32Gpr z =>
    let .rv32Gpr ptr := base | throw "invalid RV32 atomic address"
    unless w == .u32 do throw "RV32 AMO requires a word"
    return pre ++ LowerRV32.rmw op (acquire o) (release o) z ptr x
  | _,_ => throw "invalid RMW"

def cas (c : Ctx) (w : IntWidth) (o fail : SyncOrder) (a : AddrMode)
    (e v old ok : Nat) : Result Code := do
  let (pre,base) ← atomicBase c a (c.arch == .riscv32)
  let x ← c.reg e
  let y ← c.reg v
  let r ← c.reg old true
  let b ← c.reg ok true
  match x,y,r,b with
  | .x86Gpr x,.x86Gpr y,.x86Gpr r,.x86Gpr b =>
    return pre ++ [.x (.atomicCas w o r b .r10 0 x y)]
  | .a64Gpr x,.a64Gpr y,.a64Gpr r,.a64Gpr b =>
    return pre ++ [raw (.ldxr (memSize w) (acquire o || acquire fail) (.reg .x16) (.reg .x8)),
      acmp .x16 x,raw (.bCond .ne 3),
      raw (.stxr (memSize w) (release o) (.reg .x17) (.reg y) (.reg .x8)),
      raw (.cbnz .w32 (.reg .x17) (-4)),aset b .eq] ++ bits r .x16 .u64
  | .a32Gpr x,.a32Gpr y,.a32Gpr r,.a32Gpr b => return pre ++ LowerArm32.cas w o fail x y r b
  | .t2Gpr x,.t2Gpr y,.t2Gpr r,.t2Gpr b => return pre ++ LowerThumb2.cas w x y r b
  | .rv32Gpr x,.rv32Gpr y,.rv32Gpr r,.rv32Gpr b =>
    let .rv32Gpr ptr := base | throw "invalid RV32 atomic address"
    unless w == .u32 do throw "RV32 LR/SC requires a word"
    return pre ++ LowerRV32.cas (acquire o || acquire fail) (release o) (o == .seqCst) ptr x y r b
  | _,_,_,_ => throw "invalid CAS"

/-- The two halves of LDXP are only guaranteed atomic after a successful
STXP. On mismatch, validate by writing the observed pair back unchanged. -/
def pairA (c : Ctx) (o fail : SyncOrder) (args ds : List NativeReg) : Result Code := do
  let regs := ([.x0,.x1,.x2,.x3,.x4,.x5,.x6] : List A64Reg).map NativeReg.a64Gpr
  let keep := (regs.filter (!ds.contains ·)).zipIdx
  let save := fun wr => keep.flatMap fun (r,i) => slot wr r (c.fr.temp+wordB c.arch*i)
  let casPair := args.length == 4
  let store := ds.isEmpty
  let b := A64BaseReg.reg .x8
  let s := A64ValReg.reg .x6
  let load := raw (.ldxp (acquire o || acquire fail) (.reg .x4) (.reg .x5) b)
  let write := fun l h => raw (.stxp (release o) s (.reg l) (.reg h) b)
  let loopCode := if casPair then
      [load,acmp .x4 .x0,raw (.bCond .ne 5),acmp .x5 .x1,raw (.bCond .ne 3),
       write .x2 .x3,raw (.b 2),write .x4 .x5,raw (.cbnz .w32 s (-8)),aset .x6 .eq]
    else [load,if store then write .x0 .x1 else write .x4 .x5,raw (.cbnz .w32 s (-2))]
  return save true ++ (← copies c.arch args regs) ++ loopCode ++
    (← copies c.arch (regs.drop 4) ds) ++ save false

structure Fragment where
  pre : Code := []
  cycle : Code := []

def pairOp (c : Ctx) (o fail : SyncOrder) (a : AddrMode) (xs ds : List Nat)
    (label : Nat) : Result Fragment := do
  let pre ← addr c a (aux c.arch)
  let args ← xs.mapM fun x => c.reg x
  let outs ← ds.mapM fun x => c.reg x true
  unless c.arch.hasAtomic128 do throw "128-bit atomics unavailable on this target"
  if c.arch == .aarch64 then return { pre := pre ++ (← pairA c o fail args outs) }
  let regs := ([.rax,.rdx,.rbx,.rcx] : List X86Reg).map NativeReg.x86Gpr
  let init := if xs.length == 4 then [] else intel [.movImm .rax 0,.movImm .rdx 0]
  let setup ← if xs.isEmpty then pure (intel [.movImm .rbx 0,.movImm .rcx 0])
    else copies c.arch args (if ds.isEmpty then regs.drop 2 else regs)
  let op := NativeInstr.x (.atomicCas128 o .r11 .r10 0)
  if ds.isEmpty then
    return { pre := pre ++ setup ++ init, cycle := [op, .x (.testReg .r11 .r11),branchTo c .eq label] }
  let result := if ds.length == 3 then [.x (.movReg .r10 .r11)] else ([] : Code)
  return { pre := pre ++ setup ++ init ++ [op] ++ result ++
    (← copies c.arch [.x86Gpr .rax,.x86Gpr .rdx,.x86Gpr .r10] outs) }

def fence (c : Ctx) (k : FenceKind) : Result Code := do
  if Phys.emptyBarrier c.arch k then return [.barrier k]
  match k with
  | .compiler => return [.barrier k]
  | .mem kind scope =>
    match c.arch with
    | .x86_64 => return [.x (.fence kind scope)]
    | .armv6 => return LowerArm32.fence kind scope
    | .thumbv8m => return LowerThumb2.fence kind scope
    | .riscv32 => return LowerRV32.fence kind scope
    | .aarch64 => pure ()
    let opt := if scope == .dma then DmbOpt.sy else match kind with
      | .acquire => .ishld | .storeStore => .ishst | _ => .ish
    return [raw (.dmb opt)]
  | .globalExpedited =>
    -- The syscall clobbers only GPRs. The register allocator treats this
    -- as a fence, so protect volatile values as well as the incoming link.
    let rs := (barrierRegs c.arch).zipIdx
    let save := fun wr => rs.flatMap fun (r,i) => slot wr r (c.fr.temp+wordB c.arch*i)
    let op ← match c.arch with
      | .aarch64 => pure (NativeInstr.a (.symBranch true (.runtime "rt_global_barrier")))
      | .x86_64 => pure (NativeInstr.x .globalBarrier)
      | .armv6 => pure (NativeInstr.a32 (.symBranch true (.runtime "rt_global_barrier")))
      | .thumbv8m => return LowerThumb2.emit [.dmb .sy,.isb]
      | .riscv32 => return LowerRV32.emit [.fence .rwRw,.fenceI]
    return save true ++ [op] ++ save false

def runtimeArgs (c : Ctx) (rs : List NativeReg) : Result Code :=
  copies c.arch rs (targetABI c.arch .sysv).argGprs

def divide (c : Ctx) (rem signed : Bool) (d x y : NativeReg) : Result Code :=
  match d,x,y with
  | .x86Gpr d,.x86Gpr x,.x86Gpr y => .ok [.x (.divNz rem signed d x y)]
  | .a64Gpr d,.a64Gpr x,.a64Gpr y =>
    let div := if signed then A64Instr.sdiv else A64Instr.udiv
    .ok (raw (div .w64 (.reg (if rem then .x16 else d)) (.reg x) (.reg y)) ::
      (if rem then [raw (.msub .w64 (.reg d) (.reg .x16) (.reg y) (.reg x))] else []))
  | .t2Gpr d,.t2Gpr x,.t2Gpr y => .ok (LowerThumb2.divide rem signed d x y)
  | .rv32Gpr d,.rv32Gpr x,.rv32Gpr y => .ok (LowerRV32.divide rem signed d x y)
  | .a32Gpr d,.a32Gpr x,.a32Gpr y => do
    return (← runtimeArgs c [.a32Gpr x,.a32Gpr y]) ++
      rt .armv6 (if signed then "rt_sdivmod" else "rt_udivmod") ++
      (← mov (.a32Gpr d) (.a32Gpr (if rem then .r1 else .r0)))
  | _,_,_ => .error "expected integer division operands"

def runtimeOut (c : Ctx) (d : Nat) : Result Code := do
  let some r := (targetABI c.arch .sysv).retGprs.head? | throw "no runtime result register"
  mov (← c.reg d true) r

def alloc (c : Ctx) (size align minA d : Nat) : Result Code := do
  let pre ← runtimeArgs c [← c.reg size,← c.reg align]
  let check := match c.arch with
    | .x86_64 =>
      if minA >= maxA c.arch then literal (.x86Gpr .rsi) 0 else
      -- Keep CMP flags live through the zero load.
      [.x (.cmpImm .rsi minA),.xv (.movImm32 .r10 0),.xv (.cmov .u64 .lt .rsi .r10)]
    | .aarch64 =>
      if minA >= maxA c.arch then imm .x1 0 else imm .x16 minA ++
      [acmp .x1 .x16,.av (.csel .w64 .cs (.reg .x1) (.reg .x1) .xzr)]
    | .armv6 =>
      if minA >= maxA c.arch then LowerArm32.imm .r1 0 else
        LowerArm32.cmpN .r1 minA ++ [LowerArm32.raw (.movImm .cc .r1 0 0)]
    | .thumbv8m =>
      if minA >= maxA c.arch then LowerThumb2.imm .r1 0 else
        LowerThumb2.cmpN .r1 minA ++ LowerThumb2.emit [.bCondW .cs 2,.movw .r1 0]
    | .riscv32 =>
      if minA >= maxA c.arch then LowerRV32.imm .a1 0 else
        LowerRV32.imm .t0 minA ++ LowerRV32.emit [.bCond .geu .a1 .t0 4,.addi .a1 .x0 0]
  return pre ++ check ++ runtime c "rt_alloc_aligned" ++ (← runtimeOut c d)

def waitEq (c : Ctx) (w : IntWidth) (a : AddrMode) (x l : Nat) : Result Fragment := do
  let (pre,b) ← atomicBase c a c.arch.isBareMetal
  let r ← c.reg x
  if let (.t2Gpr ptr,.t2Gpr z) := (b,r) then return { pre, cycle := LowerThumb2.waitEq w ptr z }
  if let (.rv32Gpr ptr,.rv32Gpr z) := (b,r) then return { pre, cycle := LowerRV32.waitEq w ptr z }
  if w == .u32 then
    return { pre := pre ++ (← runtimeArgs c [b,r]) ++ runtime c "rt_futex_wait_eq" }
  if let (.a32Gpr ptr,.a32Gpr z) := (b,r) then return { pre, cycle := LowerArm32.waitEq w ptr z }
  let loopCode ← match r with
    | .x86Gpr z => pure (intel [.cpuRelax,.atomicLoad w .relaxed .r11 .r10 0,.cmpReg .r11 z])
    | .a64Gpr z => pure [raw .yield,raw (.ldrUoff (memSize w) (.reg .x16) (.reg .x8) 0),acmp .x16 z]
    | _ => throw "invalid wait value"
  return { pre, cycle := loopCode ++ [branchTo c .eq l] }


def elem : IntWidth → VecElem
  | .u8 => .b | .u16 => .h | .u32 => .s | .u64 => .d

def neonBin (op : SimdBinOp) (size : VecElem) (d x y : A64Vec) : Option VecA64Instr :=
  match op with
  | .add => some (.add size d x y) | .sub => some (.sub size d x y)
  | .hadd => some (.addp size d x y)
  | .and => some (.and d x y) | .andnot => some (.bic d y x)
  | .or => some (.orr d x y) | .xor => some (.eor d x y)
  | .saddSat => some (.sqadd size d x y) | .ssubSat => some (.sqsub size d x y)
  | .uaddSat => some (.uqadd size d x y) | .usubSat => some (.uqsub size d x y)
  | .eq => some (.cmeq size d x y) | .lt => some (.cmhi size d y x)
  | .slt => some (.cmgt size d y x)
  | _ => if h : size ≠ .d then match op with
    | .mul => some (.mul size d x y h)
    | .umin => some (.umin size d x y h) | .umax => some (.umax size d x y h)
    | .smin => some (.smin size d x y h) | .smax => some (.smax size d x y h)
    | _ => none
    else none

def neon (op : SimdOp) (rs : List NativeReg) (z : NativeReg) (t : Nat)
    (liveVecs : LiveVecs := []) (feats : List IsaFeat := []) : Option Code := do
  let sz := elem op.inputShape.lane
  let used := z::rs
  let a::b::e::_ := ([A64Vec.v31,.v30,.v29,.v28,.v27,.v26,.v25].filter
    fun r => !used.contains (.a64Vec r)) | none
  let protect := fun (vs : List A64Vec) (code : Code) =>
    let vs := vs.filter fun v => (liveVecs.lookup (.a64Vec v)).isSome
    let save := fun wr => vs.zipIdx.flatMap fun (r,i) => qmem wr r .sp (t+i*16)
    save true ++ code ++ save false
  match op,rs,z with
  | .bin k _,[.a64Vec x,.a64Vec y],.a64Vec d => return [.av (← neonBin k sz d x y)]
  | .permute _,[.a64Vec x,.a64Vec y],.a64Vec d => return [.av (.tbl1 d x y)]
  | .alignr _ n,[.a64Vec x,.a64Vec y],.a64Vec d =>
    if h : n < 16 then return [.av (.ext d x y n h)] else none
  | .splat _,[.a64Gpr x],.a64Vec d => return [.av (.dupGpr sz d (.reg x))]
  | .extract _ i,[.a64Vec x],.a64Gpr d =>
    if h : i < sz.lanes then return [.av (.umov sz d x i h)] else none
  | .insert _ i,[.a64Vec x,.a64Gpr y],.a64Vec d =>
    if h : i < sz.lanes then
      return (if d == x then [] else [.av (.movVec d x)]) ++ [.av (.insGpr sz d i (.reg y) h)]
    else none
  | .hsum _,[.a64Vec x],.a64Gpr d =>
    let reduce := if h : sz ≠ .d then VecA64Instr.addv sz a x h else .addp .d a x x
    if h : 0 < sz.lanes then return protect [a] (av [reduce,.umov sz d a 0 h]) else none
  | .shift k sh,[.a64Vec x,.a64Gpr y],.a64Vec d =>
    let prep := [raw (.ubfm .w64 (.reg .x16) (.reg y) 0 (sh.laneBits.log2-1))] ++
      (if k == .shl then [] else [raw (.subReg .w64 (.reg .x16) .xzr (.reg .x16))])
    return protect [a] (prep ++ av [.dupGpr sz a (.reg .x16),
      if k == .sar then .sshl sz d x a else .ushl sz d x a])
  | .clmul _ i,[.a64Vec x,.a64Vec y],.a64Vec d =>
    if i%2 == (i/16)%2 then return [.av (if i%2 == 0 then .pmull d x y else .pmull2 d x y)]
    if i%2 == 1 then return protect [a] (av [.ext a x x 8,.pmull d a y])
    return protect [a] (av [.ext a y y 8,.pmull d x a])
  | .dot4 .v128 signed,[.a64Vec x,.a64Vec y],.a64Vec d =>
    if feats.contains .vnni then
      let acc := if d == x || d == y then a else d
      -- IR signedB means unsigned × signed. SDOT signs both inputs, so
      -- add the missing 256 * dot(x >>> 7, y) in the 32-bit lane ring.
      let dot := if signed then
          av [.ushrImm .b b x 7, .sdot acc b y, .shlImm .s acc acc 8, .sdot acc x y]
        else av [.udot acc x y]
      let code := [.av (.eor acc acc acc)] ++ dot
      let scratch := if signed then [b] else []
      if acc == d then return protect scratch code
      return protect (a::scratch) (code ++ [.av (.movVec d acc)])
    -- Products fit in a halfword. Widen pair sums before adding adjacent pairs.
    return protect [a,b,e] (av [
      .uxtl .b a x,if signed then .sxtl .b b y else .uxtl .b b y,.mul .h a a b,
      if signed then .saddlp .h a a else .uaddlp .h a a,
      .uxtl2 .b b x,if signed then .sxtl2 .b e y else .uxtl2 .b e y,.mul .h b b e,
      if signed then .saddlp .h b b else .uaddlp .h b b,.addp .s d a b])
  | .widen _ _ signed hi,[.a64Vec x],.a64Vec d =>
    if h : sz ≠ .d then
      return [.av (match signed,hi with
        | true,true => .sxtl2 sz d x h | true,false => .sxtl sz d x h
        | false,true => .uxtl2 sz d x h | false,false => .uxtl sz d x h)]
    else none
  | .narrow _ w sat,[.a64Vec x,.a64Vec y],.a64Vec d =>
    let size := elem w.prevWidth
    if h : size ≠ .d then
      let code := match sat with
        | none => av [.xtn size a x h,.xtn2 size a y h]
        | some false => av [.uqxtn size a x h,.uqxtn2 size a y h]
        | some true => av [.sqxtn size a x h,.sqxtn2 size a y h]
      return protect [a] (code ++ [.av (.movVec d a)])
    else none
  | .select _,[.a64Vec m,.a64Vec x,.a64Vec y],.a64Vec d =>
    if d == m then return [.av (.bsl d x y)]
    return protect [a] (av [.movVec a m,.bsl a x y,.movVec d a])
  | _,_,_ => none

def sse (op : SimdBinOp) (w : IntWidth) (d y : X86Xmm) : Option VecX86Instr :=
  match op,w with
  | .add,_ => some (.padd w d y) | .sub,_ => some (.psub w d y)
  | .and,_ => some (.pand d y) | .andnot,_ => some (.pandn d y)
  | .or,_ => some (.por d y) | .xor,_ => some (.pxor d y)
  | .eq,_ => if h : w ≠ .u64 then some (.pcmpeq w d y h) else none
  | .mul,.u16 => some (.pmullw d y)
  | .umulhi,.u16 => some (.pmulhuw d y) | .smulhi,.u16 => some (.pmulhw d y)
  | .uaddSat,.u8 => some (.paddusb d y) | .uaddSat,.u16 => some (.paddusw d y)
  | .usubSat,.u8 => some (.psubusb d y) | .usubSat,.u16 => some (.psubusw d y)
  | .saddSat,.u8 => some (.paddsb d y) | .saddSat,.u16 => some (.paddsw d y)
  | .ssubSat,.u8 => some (.psubsb d y) | .ssubSat,.u16 => some (.psubsw d y)
  | .umin,.u8 => some (.pminub d y) | .umax,.u8 => some (.pmaxub d y)
  | .smin,.u16 => some (.pminsw d y) | .smax,.u16 => some (.pmaxsw d y)
  | _,_ => none

/-- SSE2 has signed halfword multiply-add. Extend the unsigned left
operand and extend the right according to its signedness, so each product
is exact. Sum adjacent pairs in dwords, avoiding PMADDUBSW saturation. -/
def dotBytes (signed : Bool) (x y d lo hi tmp zero : X86Xmm) : Code :=
  let half := fun (dst : X86Xmm) (high : Bool) =>
    let unpack := if high then VecX86Instr.punpckhbw else VecX86Instr.punpcklbw
    copy128 dst x ++ copy128 tmp y ++
    xv [unpack dst zero,unpack tmp (if signed then tmp else zero)] ++
    (if signed then xv [.psraImm .u16 tmp 8] else []) ++
    xv [.pmaddwd dst tmp,.pshufd tmp dst 0xb1,.padd .u32 dst tmp,.pshufd dst dst 0x88]
  xv [.pxor zero zero] ++ half lo false ++ half hi true ++
    xv [.punpckldq lo hi,.pshufd d lo 0xd8]

/-- Even/odd coset decomposition: `Σ_{k=0..3} x_k y_k = (x_0 y_0 + x_2 y_2) + (x_1 y_1 + x_3 y_3)`.
Two `vpmaddwd` plus one `vpaddd` compute all 8 dwords with zero shuffles (9 insns unsigned, 10 signed). -/
def dotBytes256 (signed : Bool) (x y d lo hi tmp mask : X86Xmm) : Code :=
  let prep := xv [.vpcmpeq .u16 mask mask mask, .vpsrlImm .u16 mask mask 8,
    .vpand lo x mask, .vpsrlImm .u16 hi x 8]
  let body := if signed then
    xv [.vpsllImm .u16 tmp y 8, .vpsraImm .u16 tmp tmp 8, .vpmaddwd lo lo tmp,
      .vpsraImm .u16 tmp y 8, .vpmaddwd hi hi tmp, .vpadd .u32 d lo hi]
  else
    xv [.vpand tmp y mask, .vpmaddwd lo lo tmp,
      .vpsrlImm .u16 tmp y 8, .vpmaddwd hi hi tmp, .vpadd .u32 d lo hi]
  prep ++ body

/-- VPSHUFB operates within each half. Duplicate both source tables and
mask by the complete high nibble, so indices beyond 31 select zero. -/
def permute32 (x y d lo hi mask key : X86Xmm) : Code :=
  let splat := fun (r : X86Xmm) n =>
    literal (.x86Gpr .r10) n ++ xv [.vmovqToXmm r .r10,.vpbroadcastb r r]
  splat mask 240 ++ xv [.vpand mask mask y,.vpxor key key key,
    .vpcmpeq .u8 key key mask,.vperm2i128 lo x x 0,.vpshufb lo lo y,.vpand lo lo key] ++
  splat key 16 ++ xv [.vpcmpeq .u8 key key mask,.vperm2i128 hi x x 0x11,
    .vpshufb hi hi y,.vpand hi hi key,.vpor d lo hi]

def packed (op : SimdOp) (rs : List NativeReg) (z : NativeReg) (t : Nat)
    (liveVecs : LiveVecs := []) (feats : List IsaFeat := []) : Option Code := do
  let sh := op.inputShape
  let w := sh.lane
  let zmm := sh.width == .v512
  let wide := sh.width != .v128
  let free := (x86CallerSavedXmms .fast).reverse.filter
    fun r => !(z::rs).contains (.x86Vec r)
  let scratch := if zmm then
      let (dead,live) := free.partition fun r => (liveVecs.lookup (.x86Vec r)).isNone
      dead ++ live
    else free
  let temp::hi::m::k::rest := scratch | none
  let protect := fun (vs : List X86Xmm) (body : Code) =>
    let live := vs.filterMap fun v => (liveVecs.lookup (.x86Vec v)).map (v,·)
    let width := live.foldl (fun w (_,k) => if k.byteSize > w.byteSize then k else w) sh.width
    let save := fun wr => live.zipIdx.flatMap fun ((r,_),i) =>
      slot wr (.x86Vec r) (t+i*width.byteSize) width
    save true ++ body ++ save false
  let upper256 := fun i => UInt8.ofNat (i / (32 / w.byteWidth))
  let half := fun i => UInt8.ofNat (i / (16 / w.byteWidth) % 2)
  let localIdx := fun i => UInt8.ofNat (i % (16 / w.byteWidth))
  let readLow := fun d r => xv [if wide then .vmovqFromXmm d r else .movqFromXmm d r] ++
    (if w == .u32 then xv [.andImm32 d 0xffffffff] else [])
  match op,rs,z with
  | .dot4 _ signed,[.x86Vec x,.x86Vec y],.x86Vec d =>
    if zmm then
      if signed && feats.contains .vnni then
        -- VPDPBUSD adds to its first operand. Never zero either input.
        let acc := if d == x || d == y then temp else d
        let body := xv [.vpxord512 acc acc acc,.vpdpbusd512 acc x y]
        return if acc == d then body else protect [acc] (body ++ [.x (.movXmm .v512 d acc)])
      -- Dot groups cannot cross a 256-bit boundary. Finish the high
      -- half before writing d, which may alias either source.
      let a::b::_ := rest | none
      return protect [temp,hi,m,k,a,b] (xv [.vextracti64x4 a x 1,.vextracti64x4 b y 1] ++
        dotBytes256 signed a b a temp hi m k ++ dotBytes256 signed x y d temp hi m k ++
        xv [.vinserti64x4 d d a 1])
    let dot := if wide then dotBytes256 else dotBytes
    return protect [temp,hi,m,k] (dot signed x y d temp hi m k)
  | .permute .v128,[.x86Vec x,.x86Vec y],.x86Vec d =>
    -- Saturating +0x70 preserves the low nibble for valid indices and
    -- sets PSHUFB's zero bit for every other byte, including 0xff.
    return protect [temp,hi] (copy128 temp y ++ literal (.x86Gpr .r10) 0x70707070 ++
      xv [.movqToXmm hi .r10,.pshufd hi hi 0,.paddusb temp hi] ++
      copy128 d x ++ xv [.pshufb d temp])
  | .permute .v256,[.x86Vec x,.x86Vec y],.x86Vec d =>
    return protect [temp,hi,m,k] (permute32 x y d temp hi m k)
  | .alignr .v128 i,[.x86Vec x,.x86Vec y],.x86Vec d =>
    -- PALIGNR consumes the low bytes from its source, then its destination.
    let r := if d == x && d != y then temp else d
    let body := copy128 r y ++ xv [.palignr r x (UInt8.ofNat i)]
    return if r == d then body else protect [temp] (body ++ copy128 d r)
  | .alignr .v256 i,[.x86Vec x,.x86Vec y],.x86Vec d =>
    -- Form the middle window [x.high, y.low] to bridge the lane boundary.
    if i == 16 then return xv [.vperm2i128 d x y 0x21]
    return protect [temp] (xv [.vperm2i128 temp x y 0x21,
      if i < 16 then .vpalignr d temp x (UInt8.ofNat i)
      else .vpalignr d y temp (UInt8.ofNat (i-16))])
  | .insert _ i,[.x86Vec x,.x86Gpr y],.x86Vec d =>
    guard (w == .u32 || w == .u64)
    let ins := if w == .u32 then VecX86Instr.pinsrd else VecX86Instr.pinsrq
    if wide then
      let insert := if w == .u32 then VecX86Instr.vpinsrd else VecX86Instr.vpinsrq
      if zmm then
        let j := upper256 i
        let src := if j == 0 then x else hi
        let pre := if j == 0 then [] else xv [.vextracti64x4 hi x j]
        return protect [temp,hi] (pre ++ xv [.vextracti128 temp src (half i),
          insert temp temp y (localIdx i),.vinserti128 hi src temp (half i),.vinserti64x4 d x hi j])
      return protect [temp] (xv [.vextracti128 temp x (half i),insert temp temp y (localIdx i),
        .vinserti128 d x temp (half i)])
    return copy128 d x ++ xv [ins d y (localIdx i)]
  | .extract _ i,[.x86Vec x],.x86Gpr d =>
    guard (w == .u32 || w == .u64)
    if i == 0 && (zmm || (!wide && w == .u64)) then return readLow d x
    let high := zmm && upper256 i != 0
    let pre := (if high then xv [.vextracti64x4 temp x 1] else []) ++
      (if wide then xv [.vextracti128 temp (if high then temp else x) (half i)] else [])
    let r := if wide then temp else x
    let select := if wide then
        if w == .u32 then xv [.vpshufd128 temp r (localIdx i)]
        else if (localIdx i).toNat == 0 then [] else xv [.vpsrldq128 temp r 8]
      else if w == .u32 then xv [.pshufd temp r (localIdx i)]
      else copy128 temp r ++ (if (localIdx i).toNat == 0 then [] else xv [.psrldq temp 8])
    return protect [temp] (pre ++ select ++ readLow d temp)
  | .hsum _,[.x86Vec x],.x86Gpr d =>
    guard (w == .u32 || w == .u64)
    -- Reduce modulo the lane width. Only the low half of VPADD is needed.
    if wide then
      let finish := if w == .u32 then xv [.vpsrldq128 hi temp 4,.vpadd128 w temp temp hi] else []
      let pre := if zmm then xv [.vextracti64x4 temp x 1,.vpadd w temp x temp] else []
      let src := if zmm then temp else x
      return protect [temp,hi] (pre ++ xv [.vextracti128 hi src 1,.vpadd128 w hi hi src,
        .vpsrldq128 temp hi 8,.vpadd128 w temp temp hi] ++ finish ++ readLow d temp)
    let r := x
    let body := copy128 temp r ++ xv [.psrldq temp 8,.padd w temp r]
    let finish := if w == .u32 then copy128 hi temp ++ xv [.psrldq hi 4,.padd w temp hi] else []
    return protect (if w == .u32 then [temp,hi] else [temp])
      (body ++ finish ++ readLow d temp)
  | .bitmask _,[.x86Vec x],.x86Gpr d =>
    guard (!zmm && w == .u8)
    return [.xv (if wide then .vpmovmskb d x else .pmovmskb d x)]
  | .splat _,[.x86Gpr x],.x86Vec d =>
    let pre := xv [if wide then .vmovqToXmm d x else .movqToXmm d x]
    if zmm then return pre ++ [.xv (match w with
      | .u8 => .vpbroadcastb512 d d | .u16 => .vpbroadcastw512 d d
      | .u32 => .vpbroadcastd512 d d | .u64 => .vpbroadcastq512 d d)]
    if wide then return pre ++ [.xv (match w with
      | .u8 => .vpbroadcastb d d | .u16 => .vpbroadcastw d d
      | .u32 => .vpbroadcastd d d | .u64 => .vpbroadcastq d d)]
    return pre ++ xv (match w with
      | .u8 => [.punpcklbw d d,.punpcklwd d d,.pshufd d d 0]
      | .u16 => [.punpcklwd d d,.pshufd d d 0]
      | .u32 => [.pshufd d d 0] | .u64 => [.pshufd d d 0x44])
  | .select _,[.x86Vec m,.x86Vec x,.x86Vec y],.x86Vec d =>
    if zmm then return protect [temp] (xv [.vpxord512 temp x y,.vpandd512 temp temp m,.vpxord512 d temp y])
    if wide then return protect [temp] (xv [.vpxor temp x y,.vpand temp temp m,.vpxor d temp y])
    return protect [temp] (copy128 temp x ++ xv [.pxor temp y,.pand temp m,.pxor temp y] ++
      copy128 d temp)
  | _,[.x86Vec x,.x86Vec y],.x86Vec d =>
    if zmm then
      let instr ← match op with
        | .clmul _ i => some (VecX86Instr.vpclmulqdq512 d x y (UInt8.ofNat i))
        | .bin k _ => match k with
          | .add => some (.vpadd512 w d x y) | .sub => some (.vpsub512 w d x y)
          | .and => some (.vpandd512 d x y) | .andnot => some (.vpandnd512 d x y)
          | .or => some (.vpord512 d x y) | .xor => some (.vpxord512 d x y)
          | _ => none
        | _ => none
      return [.xv instr]
    if wide then
      let instr ← match op with
        | .clmul _ i => some (VecX86Instr.vpclmulqdq d x y (UInt8.ofNat i))
        | .bin k _ => match k with
          | .add => some (.vpadd w d x y) | .sub => some (.vpsub w d x y)
          | .eq => some (.vpcmpeq w d x y) | .and => some (.vpand d x y)
          | .or => some (.vpor d x y) | .xor => some (.vpxor d x y)
          | .andnot => some (.vpandn d x y) | _ => none
        | _ => none
      return [.xv instr]
    let r := if d == y && d != x then temp else d
    let i ← match op with
      | .clmul _ k => some (VecX86Instr.pclmulqdq r y (UInt8.ofNat k))
      | .bin k _ => sse k w r y
      | _ => none
    let body := copy128 r x ++ [.xv i]
    return if r == d then body else protect [temp] (body ++ copy128 d r)
  | _,_,_ => none


private def laneRegs (a : ArchId) : Result (NativeReg × NativeReg × NativeReg) :=
  if !a.hasVec then .error "SIMD unavailable on this target"
  else if a == .x86_64 then .ok (.x86Gpr .rax,.x86Gpr .rcx,.x86Gpr .rdx)
  else .ok (.a64Gpr .x8,.a64Gpr .x9,.a64Gpr .x10)

def scalarLane (k : SimdBinOp) (w : IntWidth) (a : ArchId) : Result Code := do
  let (x,y,_) ← laneRegs a
  match k with
  | .umin | .umax | .smin | .smax =>
    let sign := k == .smin || k == .smax
    let small := k == .umin || k == .smin
    let cond := if sign then (if small then CondCode.sgt else .slt) else if small then .gt else .lt
    if a == .x86_64 then
      return (if sign then intel [.unop (.sext w) .rax .rax,.unop (.sext w) .rcx .rcx] else []) ++
        [.x (.cmpReg .rax .rcx),.xv (.cmov .u64 cond .rax .rcx)]
    return [acmp .x8 .x9,.av (.csel .w64 (acc cond) (.reg .x8) (.reg .x9) (.reg .x8))]
  | .eq | .lt | .slt =>
    let op := if k == .eq then AluOp.eq else if k == .lt then .lt else .slt
    return (← alu op w x x y) ++ intel [.movImm .rcx 0,.alu .sub .u64 .rcx .rax,.movReg .rax .rcx]
  | .uaddSat => return intel [.lane .uaddSat w]
  | .usubSat => return intel [.lane .usubSat w]
  | .saddSat => return intel [.lane .saddSat w]
  | .ssubSat => return intel [.lane .ssubSat w]
  | .andnot => return intel [.lane .andnot w]
  | _ =>
    let op := match k with
      | .add | .hadd => AluOp.add | .sub => .sub | .and => .and | .or => .or | .xor => .xor
      | .umulhi => .umulhi | .smulhi => .smulhi | _ => .mul
    alu op w x x y

/-- Scalar expansion for operations absent from the baseline ISA. Operands
are contiguous in lane order, including across 128-bit AVX sublanes. -/
def lanes (a : ArchId) (op : SimdOp) (rs : List NativeReg) (z : NativeReg) (t : Nat) :
    Result Code := do
  let sh := op.inputShape
  let w := sh.lane
  let n := sh.laneCount
  let size := sh.byteSize
  let out := t+2*size
  let (x,y,b) ← laneRegs a
  let save := fun wr => slot wr x (out+size) ++ slot wr y (out+size+8) ++ slot wr b (out+size+16)
  let pre := rs.zipIdx.flatMap fun (r,i) => slot true r (t+i*size) sh.width
  let read := fun r i => memory false r .sp (t+i*w.byteWidth) w
  let put := fun (k : IntWidth) i => memory true x .sp (out+i*k.byteWidth) k
  let each := List.range n
  let body ← match op with
    | .bin k _ => concat each fun i => do
      let (l,r) := if k == .hadd then (2*i,2*i+1) else (i,i+n)
      return (← read x l) ++ (← read y r) ++ (← scalarLane k w a) ++ (← put w i)
    | .shift k _ => concat each fun i => do
      let fn := match k with | .shl => AluOp.shl | .shr => .shr | .sar => .sar
      return (← read x i) ++ slot false y (t+size) ++ (← alu fn w x x y) ++ (← put w i)
    | .hsum _ => do
      let seq ← concat each fun i => do return (← read y i) ++ (← alu .add w x x y)
      pure (literal x 0 ++ seq ++ slot true x out)
    | .bitmask _ => do
      let seq ← concat each.reverse fun i => do
        return (← read y i) ++ literal b (w.bitWidth-1) ++ (← alu .shr .u64 y y b) ++
          (← alu .add .u64 x x x) ++ (← alu .or .u64 x x y)
      pure (literal x 0 ++ seq ++ slot true x out)
    | .widen _ _ signed hi => concat (List.range (n/2)) fun i => do
      return (← read x (if hi then i+n/2 else i)) ++
        (if signed then intel [.unop (.sext w) .rax .rax] else []) ++ (← put w.nextWidth i)
    | .narrow _ _ sat => concat (List.range (2*n)) fun i => do
      let k := w.prevWidth.bitWidth
      let clamp := fun (cond : CondCode) (lim : Nat) =>
        literal y lim ++ [.x (.cmpReg .rax .rcx),.xv (.cmov .u64 cond .rax .rcx)]
      let code := match sat with
        | none => []
        | some false => clamp .gt (2^k-1)
        | some true => intel [.unop (.sext w) .rax .rax] ++
          clamp .sgt (2^(k-1)-1) ++ clamp .slt (2^64-2^(k-1))
      return (← read x i) ++ code ++ (← put w.prevWidth i)
    | .dot4 _ signed => concat (List.range (n/4)) fun i => do
      let seq ← concat (List.range 4) fun j => do
        return (← read y (4*i+j)) ++ (← read b (n+4*i+j)) ++
          (if signed then intel [.unop (.sext .u8) .rdx .rdx] else []) ++
          intel [.alu .mul .u32 .rcx .rdx,.alu .add .u32 .rax .rcx]
      return literal x 0 ++ seq ++ (← put .u32 i)
    | .permute _ => concat each fun i => do
      -- Clamp indices to a zero sentinel, without reading beyond the input.
      return (← read y (n+i)) ++ intel [.movImm .rdx 0,.cmpImm .rcx n] ++
        [.xv (.cmov .u64 .ge .rcx .rdx),.x (.leaSib .rax .rsp .rcx 1 t),
         .x (.loadMem .u8 .rax .rax 0),.xv (.cmov .u64 .ge .rax .rdx)] ++ (← put w i)
    | .alignr _ i => memCopy a .sp (t+i) .sp out size
    | .splat _ => do
      let seq ← concat each fun i => put w i
      return (← read x 0) ++ seq
    | .extract _ i => do pure ((← read x i) ++ slot true x out)
    | .insert _ i => do
      pure ((← memCopy a .sp t .sp out size) ++ (← read x n) ++ (← put w i))
    | _ => throw "invalid SIMD operands"
  return pre ++ save true ++ body ++ save false ++ slot false z out sh.width

def simd (c : Ctx) (op : SimdOp) (xs : List Nat) (d : Nat) : Result Code := do
  let rs ← xs.mapM fun x => c.reg x
  let z ← c.reg d true
  let w := op.inputShape.width
  unless c.arch.hasVec do throw "SIMD unavailable on this target"
  if c.arch == .aarch64 && w != .v128 then return trap c.arch
  if let .bitcast .. := op then
    let some r := rs.head? | throw "missing SIMD operand"
    return ← mov z r w
  let fast := if c.arch == .x86_64 then packed op rs z c.fr.temp c.liveVecs c.enabled
    else neon op rs z c.fr.temp c.liveVecs c.enabled
  if let some code := fast then return code
  lanes c.arch op rs z c.fr.temp


def choose (w : IntWidth) (dst cond x y : NativeReg) : Result Code := do
  match dst,cond,x,y with
  | .x86Gpr d,.x86Gpr k,.x86Gpr l,.x86Gpr r =>
    let test := NativeInstr.x (.testReg k k)
    let post := if w == .u64 then [] else intel [.unop (.trunc w) d d]
    if d == l then return [test,.xv (.cmov .u64 .eq d r)] ++ post
    return [test] ++ (← mov dst y) ++ [.xv (.cmov .u64 .ne d l)] ++ post
  | .a64Gpr d,.a64Gpr k,.a64Gpr l,.a64Gpr r =>
    return [raw (.subsImm .w64 .xzr (.reg k) 0 false),.av (.csel .w64 .ne (.reg d) (.reg l) (.reg r))] ++
      (if w == .u64 then [] else bits d d w)
  | .a32Gpr d,.a32Gpr k,.a32Gpr l,.a32Gpr r => return LowerArm32.choose d k l r
  | .t2Gpr d,.t2Gpr k,.t2Gpr l,.t2Gpr r => return LowerThumb2.choose d k l r
  | .rv32Gpr d,.rv32Gpr k,.rv32Gpr l,.rv32Gpr r => return LowerRV32.choose d k l r
  | _,_,_,_ => throw "invalid select"

def simple (c : Ctx) (i : MSSAInstr) : Result Code := do
  let src := fun x => c.reg x
  let dst := fun d => c.reg d true
  match i with
  | .movImm v d => return literal (← dst d) v.toNat (c.width d)
  | .movReg x d | .slotCast x d => mov (← dst d) (← src x) (c.width d)
  | .leaAddr a d => addr c a (← dst d)
  | .alu op w x y d => alu op w (← dst d) (← src x) (← src y)
  | .aluImm op w n x d =>
    let m := disp c.arch n % (2^w.bitWidth)
    let l ← src x
    let z ← dst d
    -- Only AlgOpt can prove the input dependency-free. Even a constant
    -- result such as x & 0 or x * 0 must still read x here.
    if w == wordW c.arch && m == 0 && [.add,.sub,.or,.xor,.shl,.shr,.sar].contains op then
      return ← mov z l
    if w == wordW c.arch && op == .mul && m == 1 then return ← mov z l
    match l,z with
    | .x86Gpr r,.x86Gpr v =>
      if let some code := xaluImm op w v r m then return code
    | .a64Gpr r,.a64Gpr v =>
      if let some code := aaluImm op w v r m then return code
    | .a32Gpr r,.a32Gpr v => return LowerArm32.aluImm op w m v r
    | .t2Gpr r,.t2Gpr v => return LowerThumb2.aluImm op w m v r
    | .rv32Gpr r,.rv32Gpr v => return LowerRV32.aluImm op w m v r
    | _,_ => throw "invalid immediate operands"
    let y := aux c.arch
    return literal y m ++ (← alu op w z l y)
  | .unop op x d =>
    match ← dst d,← src x with
    | .x86Gpr r,.x86Gpr v => return [.x (.unop op r v)]
    | .a64Gpr r,.a64Gpr v => return aunary c.fr.temp op r v
    | .a32Gpr r,.a32Gpr v => return LowerArm32.unary op r v
    | .t2Gpr r,.t2Gpr v => return LowerThumb2.unary op r v
    | .rv32Gpr r,.rv32Gpr v => return LowerRV32.unary op r v
    | _,_ => throw "invalid unary operands"
  | .divNz rem sign x y d => divide c rem sign (← dst d) (← src x) (← src y)
  | .divConst n m k rem sign x d => magicDiv c.fr.temp n m k rem sign (← dst d) (← src x)
  | .select w b x y d => choose w (← dst d) (← src b) (← src x) (← src y)
  | .ptrEq x y d => alu .eq (wordW c.arch) (← dst d) (← src x) (← src y)
  | .fnAddr f d => symbol (← dst d) f
  | .simdOp op xs d _ => simd c op xs d
  | .load w a d .. => access c false a (← dst d) w
  | .store w a x _ => access c true a (← src x) w
  | .loadVec w a d .. => access c false a (← dst d) .u64 (some w)
  | .storeVec w a x _ => access c true a (← src x) .u64 (some w)
  | .stackAlloc k _ _ d => stackAddr (← dst d) (← c.stackOff k)
  -- Each verified stack cell is a fixed interval of this activation.
  -- popStack ends its lexical lifetime without moving the physical SP.
  | .stackFree _ => return []
  | .allocCell n a minA d => alloc c n a minA d
  | .freeCell x | .ioEmit x =>
    let name := match i with | .freeCell _ => "rt_free_cell" | _ => "rt_io_emit"
    return (← runtimeArgs c [← src x]) ++ runtime c name
  | .atomicLoad w o a d .. => atomicMem c false a w o (← dst d)
  | .atomicStore w o a x _ => atomicMem c true a w o (← src x)
  | .atomicRmw op w o a v d _ => rmw c op w o a v d
  | .atomicCas w o f a x y d ok .. => cas c w o f a x y d ok
  | .fence k => fence c k
  | .depPreserve xs ys => return [.dep xs ys]
  | .cpuRelax =>
    match c.arch with
    | .x86_64 => return [.x .cpuRelax]
    | .aarch64 => return [raw .yield]
    | .armv6 => return [LowerArm32.raw .yield]
    | .thumbv8m => return [LowerThumb2.raw .yield]
    | .riscv32 => return [LowerRV32.raw (.fence .pause)]
  | .mmioLoad w a d => memory false (← dst d) (.ptr (← src a)) 0 w
  | .mmioStore w a x => memory true (← src x) (.ptr (← src a)) 0 w
  | .hasFeat f d =>
    let bit := isaFeatBit f
    match ← dst d with
    | .x86Gpr r =>
      if f == .neon then return literal (.x86Gpr r) 0
      let shift := if bit == 0 then [] else [xshiftImm .shr .u64 r bit (by decide)]
      return .xFeatLoad r :: xv (shift ++ [.andImm32 r 1])
    | .a64Gpr r => return [.aFeatLoad r,raw (.ubfm .w64 (.reg r) (.reg r) bit bit)]
    | .a32Gpr r => return LowerArm32.imm r 0
    | .t2Gpr r => return LowerThumb2.imm r 0
    | .rv32Gpr r => return LowerRV32.imm r 0
    | _ => throw "invalid feature destination"
  | .atomicWaitEq .. | .atomicCas128 .. | .atomicLoad128 .. | .atomicStore128 .. =>
    throw "exclusive loop requires a block label"
  | .parCopy .. | .spillStore .. | .spillLoad .. | .rematReload .. =>
    throw "unexpected spill marker in unannotated body"

def instr (c : Ctx) (i : MSSAInstr) (l : Nat) : Result Fragment := do
  match i with
  | .atomicLoad128 o a x y _ => pairOp c o .relaxed a [] [x,y] l
  | .atomicStore128 o a x y _ => pairOp c o .relaxed a [x,y] [] l
  | .atomicCas128 o fail a x y u v p q b .. => pairOp c o fail a [x,y,u,v] [p,q,b] l
  | .atomicWaitEq w a x _ => waitEq c w a x l
  | .depPreserve xs ys => return { pre := [.dep xs ys] }
  | .alu op w x y d =>
    -- Keep simple (and its scalar proof templates) as the cold path.
    if h : c.bmi2 && bmi2Shift op w then
      let hw : w = .u32 ∨ w = .u64 := by
        have eligible := (Bool.and_eq_true_iff.mp h).2
        simpa using (Bool.and_eq_true_iff.mp eligible).1
      let kind := if op == .shl then Bmi2ShiftOp.shlx else if op == .shr then .shrx else .sarx
      let .x86Gpr dst ← c.reg d true | throw "invalid shift destination"
      let .x86Gpr src ← c.reg x | throw "invalid shift source"
      let .x86Gpr cnt ← c.reg y | throw "invalid shift count"
      return { pre := [.xv (.bmi2Shift kind w dst src cnt hw)] }
    return { pre := ← simple c i }
  | _ =>
    if let some (x,_) := i.recipe then
      if let some (.remat _) := c.h[x]?.join then return {}
    return { pre := ← simple c i }

def cmpRegs (x y : NativeReg) : Result Code :=
  match x,y with
  | .x86Gpr x,.x86Gpr y => .ok [.x (.cmpReg x y)]
  | .a64Gpr x,.a64Gpr y => .ok [acmp x y]
  | .a32Gpr x,.a32Gpr y => .ok [LowerArm32.raw (.cmpReg x y)]
  | .t2Gpr x,.t2Gpr y => .ok [LowerThumb2.raw (.cmpReg x y)]
  | _,_ => .error "invalid comparison"

def cmpN (r : NativeReg) (n : Nat) : Result Code := do
  match r with
  | .x86Gpr x => return [.x (.cmpImm x (ISel.signedWord .w64 n))]
  | .a64Gpr x =>
    if n < 4096 then return [raw (.subsImm .w64 .xzr (.reg x) n false)]
    return imm .x17 n ++ [acmp x .x17]
  | .a32Gpr x => return LowerArm32.cmpN x n
  | .t2Gpr x => return LowerThumb2.cmpN x n
  | .rv32Gpr x =>
    if n == 0 then return LowerRV32.mov .t2 x
    return LowerRV32.imm .t0 n ++ [LowerRV32.raw (.sub .t2 x .t0)]
  | _ => throw "invalid comparison"

-- RV32 branches consume both operands directly. Only zero tests on
-- computed residues use the reserved t2 result via branchTo.
def branchN (c : Ctx) (r : NativeReg) (n : Nat) (k : CondCode) (l : Nat) : Result Code := do
  if let .rv32Gpr x := r then
    if n == 0 then return [LowerRV32.branch k x .x0 l]
    return LowerRV32.imm .t0 n ++ [LowerRV32.branch k x .t0 l]
  return (← cmpN r n) ++ [branchTo c k l]

def maskFlags (r : NativeReg) (m : Nat) : Option Code := do
  match r with
  | .x86Gpr x =>
    guard (m < 2^32)
    return xv [.testImm32 x (UInt32.ofNat m)]
  | .a64Gpr x => return av [← VecA64.tstMask? x m]
  | .a32Gpr x => return LowerArm32.maskFlags x m
  | .t2Gpr x => return LowerThumb2.imm .r12 m ++
      LowerThumb2.emit [.andReg .r11 x .r12,.cmpImm8 .r11 0]
  | .rv32Gpr x => return LowerRV32.aluImm .and .u32 m .t2 x
  | _ => none

-- Machine comparisons are word-wide. Extend both operands identically
-- before setting flags, without changing either live source register.
def compareOperand (op : AluOp) (w : IntWidth) (r t : NativeReg) : Result (Code × NativeReg) := do
  if w == wordW r.arch then return ([],r)
  let sign := op == .slt || op == .sle
  match r,t with
  | .x86Gpr x,.x86Gpr d =>
    return (intel [.unop (if sign then .sext w else .trunc w) d x],t)
  | .a64Gpr x,.a64Gpr d => return (bits d x w sign,t)
  | .a32Gpr x,.a32Gpr d => return (LowerArm32.bits d x w sign,t)
  | .t2Gpr x,.t2Gpr d => return (LowerThumb2.bits d x w sign,t)
  | .rv32Gpr x,.rv32Gpr d => return (LowerRV32.bits d x w sign,t)
  | _,_ => throw "invalid comparison operand"

def multiple (c : Ctx) (x n : Nat) : Result Code := do
  let r ← c.reg x
  if n == 0 || n >= maxA c.arch then return ← cmpN r 0
  let t := aux c.arch
  let u := scratch c.arch
  if n &&& (n-1) == 0 then
    if let some code := maskFlags r (n-1) then return code
    return literal u (n-1) ++ (← alu .and (wordW c.arch) t r u) ++ (← cmpN t 0)
  if let .a32Gpr v := r then return LowerArm32.multiple v n
  return literal u n ++ (← divide c true false t r u) ++ (← cmpN t 0)

def inverse : CondCode → CondCode
  | .eq => .ne | .ne => .eq | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt
  | .slt => .sge | .sle => .sgt | .sgt => .sle | .sge => .slt | .sign => .noSign
  | .noSign => .sign | .overflow => .noOverflow | .noOverflow => .overflow

def dispatch (c : Ctx) (cond : MachCond) (labels : List Nat) : Result Code := do
  let l::rest := labels | throw "empty branch"
  if cond == .always then return [jumpTo c l]
  if let .switch x last := cond then
    let r ← c.reg x
    let some d := labels[last]? | throw "switch default missing"
    if labels.length >= 4 then
      let targets := (labels.take last).map fun k => (c.f.id,k)
      let table ← match r with
        | .x86Gpr idx => pure (NativeInstr.x (.jmpTable idx targets))
        | .a64Gpr idx => pure (NativeInstr.aJmpTable idx targets)
        | .a32Gpr idx => pure (NativeInstr.a32JmpTable idx targets)
        | .t2Gpr idx => pure (NativeInstr.t2JmpTable idx targets)
        | .rv32Gpr idx => pure (NativeInstr.rvJmpTable idx targets)
        | _ => throw "invalid table index"
      return (← branchN c r last .ge d) ++ [table]
    let tests ← concat (labels.take last).zipIdx fun (id,k) => do
      branchN c r k .eq id
    return tests ++ [jumpTo c d]
  let m::tail := rest | throw "missing false branch"
  let branchFalse := fun code k => code ++ [branchTo c k m,jumpTo c l]
  let binary := fun code k => branchFalse code (inverse k)
  let comparison := fun code op (negated : Bool) =>
    branchFalse code (if negated then cc op else inverse (cc op))
  match cond with
  | .testNz x | .hasFeat _ x =>
    let r ← c.reg x
    -- Layout elides the jump to the first (true) arm after forwarding.
    match r with
    | .a64Gpr v => return [.a (.symCbz .w64 false (.reg v) (.label m)),jumpTo c l]
    | .x86Gpr v => return binary (intel [.testReg v v]) .ne
    | .t2Gpr _ | .rv32Gpr _ | .a32Gpr _ => return (← branchN c r 0 .eq m) ++ [jumpTo c l]
    | _ => throw "invalid zero test"
  | .testBit x k =>
    match ← c.reg x with
    | .x86Gpr v =>
      let bit := UInt8.ofNat k
      if h : bit.toNat < 64 then
        -- BT sets CF, so unsigned ≥ is the clear-bit condition.
        return binary (xv [.btImm v bit h]) .ge
      throw "invalid bit index"
    | .a64Gpr v =>
      let some i := VecA64.tstMask? v (2^k) | throw "invalid bit test"
      return binary (av [i]) .eq
    | .t2Gpr _ | .rv32Gpr _ | .a32Gpr _ =>
      let some code := maskFlags (← c.reg x) (2^k) | throw "invalid mask"
      return binary code .eq
    | _ => throw "invalid bit test register"
  | .testMask x mask =>
    let some code := maskFlags (← c.reg x) mask | throw "invalid test mask"
    return binary code .eq
  | .cmpImm op x n w negated =>
    let (pre,r) ← compareOperand op w (← c.reg x) (aux c.arch)
    let modulus := 2^w.bitWidth
    let v := n % modulus
    let value := if (op == .slt || op == .sle) && v >= modulus/2 then v + maxA c.arch - modulus else v
    let k := if negated then cc op else inverse (cc op)
    return pre ++ (← branchN c r value k m) ++ [jumpTo c l]
  | .atLeast x n =>
    if n >= maxA c.arch then return [jumpTo c m]
    return (← branchN c (← c.reg x) n .lt m) ++ [jumpTo c l]
  | .cmpReg op x y w negated =>
    let (a,r) ← compareOperand op w (← c.reg x) (aux c.arch)
    let (b,s) ← compareOperand op w (← c.reg y) (scratch c.arch)
    if let (.rv32Gpr u,.rv32Gpr v) := (r,s) then
      return a ++ b ++ [LowerRV32.branch (if negated then cc op else inverse (cc op)) u v m,jumpTo c l]
    return comparison (a ++ b ++ (← cmpRegs r s)) op negated
  | .compare3 x y =>
    let some h := tail.head? | throw "missing third arm"
    if let (.rv32Gpr u,.rv32Gpr v) := (← c.reg x,← c.reg y) then
      return [LowerRV32.branch .gt u v h,LowerRV32.branch .eq u v m,jumpTo c l]
    return (← cmpRegs (← c.reg x) (← c.reg y)) ++ [branchTo c .gt h,branchTo c .eq m,jumpTo c l]
  | .aligned x n | .divisible x n => return binary (← multiple c x n) .eq
  | .pod p len a n =>
    let alignCode ← if a == 1 then pure [] else do
      let code ← multiple c p a
      pure (code ++ [branchTo c .ne m])
    if n == 1 then return alignCode ++ [jumpTo c l]
    return alignCode ++ binary (← multiple c len n) .eq
  | _ => throw "invalid condition"


def adjust (base : Nat) : CallSlot → CallSlot
  | .mem n cl => .mem (base+n) cl
  | r => r

def external (c : Ctx) (id : Nat) : Result String := do
  let some e := c.externs.find? (·.id == id) | throw "unknown extern"
  return match e.name with
    | "readFd" => "rt_read_fd" | "writeFd" => "rt_write_fd"
    | "monoNanos" => "rt_mono_nanos" | "futexWaitEq" => "rt_futex_wait_eq"
    | "rt_alloc_cell" => "rt_alloc_aligned" | "rt_atomic_wait_eq" => "rt_futex_wait_eq"
    | n => n

def setupCall (c : Ctx) (k : MCallTarget) (xs : List Nat) (abi : CallABI)
    (tail : Bool) : Result Code := do
  let tmp := scratch c.arch
  let capture ← concat (targetRegs k) fun x => do
    return (← reloadCode c x tmp) ++ slot true tmp c.fr.target
  let args ← sendValues c xs abi.args (if tail then .incoming else .sp)
  let result ← match abi.returnABI with
    | .sret r => if tail then pure (slot false r c.fr.hidden) else stackAddr r c.fr.result
    | _ => pure []
  let restore := if (targetRegs k).isEmpty then [] else slot false tmp c.fr.target
  let deref ← match k with
    | .closure _ => memory false tmp (.ptr tmp) 0 (wordW c.arch)
    | _ => pure []
  return capture ++ args ++ result ++ restore ++ deref

def callCode (c : Ctx) (k : MCallTarget) (tail : Bool) : Result Code := do
  match k,c.arch with
  | .direct f,.x86_64 => return [.x (if tail then .tailJmpDirect f else .callDirect f)]
  | .direct f,.aarch64 => return [.a (.symBranch (!tail) (.func f))]
  | .extern id,.aarch64 => return [.a (.symBranch (!tail) (.extern id (← external c id)))]
  | .extern id,.x86_64 =>
    return rt c.arch (← external c id) id
  | _,.x86_64 => return [.x (if tail then .tailJmpIndirect .r11 else .callIndirect .r11)]
  | _,.aarch64 => return [raw (if tail then .br .x16 else .blr .x16)]
  | .direct f,.armv6 => return [.a32 (.symBranch (!tail) (.func f))]
  | .direct f,.thumbv8m => return [.t2 (.symBranch (!tail) (.func f))]
  | .extern id,.armv6 => return [.a32 (.symBranch (!tail) (.extern id (← external c id)))]
  | .extern id,.thumbv8m => return [.t2 (.symBranch (!tail) (.extern id (← external c id)))]
  | _,.armv6 => return [LowerArm32.raw (if tail then .bx .r12 else .blx .r12)]
  | _,.thumbv8m => return [LowerThumb2.raw (if tail then .bx .r12 else .blx .r12)]
  | .direct f,.riscv32 => return [.rv (.symJal (if tail then .x0 else .ra) (.func f))]
  | .extern id,.riscv32 =>
    return [.rv (.symJal (if tail then .x0 else .ra) (.extern id (← external c id)))]
  | _,.riscv32 => return [LowerRV32.raw (.jalr (if tail then .x0 else .ra) .t0 0)]

def returns (c : Ctx) (xs : List Nat) (a : CallABI) : Result Code := do
  match a.returnABI with
  | .direct => sendValues c xs a.rets .sp
  | .bare => sendValues c xs a.rets .incoming
  | .sret r =>
    let mut code := #[slot false r c.fr.hidden]
    for x in xs, s in a.rets do
      let .mem n cl := s | throw "invalid sret slot"
      if let some (.remat _) := c.h[x]?.join then
        code := code.push (← toMem c x .sp c.fr.stage cl)
        code := code.push (slot false r c.fr.hidden ++ (← copyValue c .sp c.fr.stage (.ptr r) n cl))
      else code := code.push (← toMem c x (.ptr r) n cl)
    return code.toList.flatten

def packetSlots (ww : WordWidth) (cs : List VClass) (start : Nat) : List CallSlot :=
  let (_,slots) := cs.foldl (fun (n,ms) cl => (n+cl.bytes ww,CallSlot.mem n cl::ms)) (start,[])
  slots.reverse

def threadArgs (c : Ctx) (xs : List Nat) : Result Code := do
  let _::b::n::_ := (targetABI c.arch .sysv).argGprs | throw "missing packet registers"
  return (← stackAddr b c.fr.packet) ++ literal n (bytes c.arch.wordWidth c.f.classes xs)

def spawnCode (c : Ctx) (fn : FuncId) (xs : List Nat) (fail : Nat) : Result Code := do
  let some id := c.thunks.lookup fn | throw "worker thunk missing"
  let abi := targetABI c.arch .sysv
  let some r := abi.argGprs.head? | throw "missing worker register"
  let some h := abi.retGprs.head? | throw "missing handle register"
  let slots := packetSlots c.arch.wordWidth (valClasses c.f.classes xs) c.fr.packet
  return (← sendValues c xs slots .sp) ++ (← symbol r id) ++ (← threadArgs c xs) ++
    runtime c "rt_spawn" ++ (← cmpN h 0) ++ [branchTo c .eq fail]

def joinCode (c : Ctx) (h : Nat) (ds : List Nat) : Result Code := do
  let some r := (targetABI c.arch .sysv).argGprs.head? | throw "missing handle register"
  let slots := packetSlots c.arch.wordWidth (valClasses c.f.classes ds) c.fr.packet
  return (← reloadCode c h r) ++ (← threadArgs c ds) ++ runtime c "rt_join" ++
    (← receive c ds slots .sp)

/-- The child receives one pointer to an in-place packet. Spill the pointer
across the call and marshal according to the worker's own entry ABI. -/
def thunk (arch : ArchId) (id : Nat) (f : MSSAFunc) : Result NativeFunc := do
  let a := f.abi
  let g ← frame arch { f with shrinkWrap := {}, spillLayout := [], alloc := [] }
    ({ temp := wordB arch : Needs }.call arch a) (keepTempLive := true)
  let ptr := aux arch
  let some arg := (targetABI arch .sysv).argGprs.head? | throw "missing packet pointer"
  let mut code := prologue arch g ++ (← mov ptr arg) ++ slot true ptr g.temp
  let link := (targetABI arch .sysv).linkReg
  if let some lr := link then code := code ++ slot true lr (g.temp+wordB arch)
  let mut i := 0
  for s in a.args do
    match s with
    | .reg r cl => code := code ++ (← memory false r (.ptr ptr) i (wordW arch) (vecWidth cl))
    | .mem n cl => code := code ++ (← memCopy arch (.ptr ptr) i .sp n (cl.abiBytes arch.wordWidth))
    i := i+s.cls.bytes arch.wordWidth
  if i > 65504 then throw "worker arguments exceed packet"
  if let .sret r := a.returnABI then code := code ++ (← stackAddr r g.result)
  let call ← match arch with
    | .x86_64 => pure (NativeInstr.x (.callDirect f.id))
    | .aarch64 => pure (NativeInstr.a (.symBranch true (.func f.id)))
    | .armv6 => pure (NativeInstr.a32 (.symBranch true (.func f.id)))
    | .thumbv8m => pure (NativeInstr.t2 (.symBranch true (.func f.id)))
    | .riscv32 => pure (NativeInstr.rv (.symJal .ra (.func f.id)))
  code := code ++ [call] ++ slot false ptr g.temp
  i := 0
  for s in a.rets do
    match s with
    | .reg r cl => code := code ++ (← memory true r (.ptr ptr) i (wordW arch) (vecWidth cl))
    | .mem n cl =>
      let base := if a.returnABI == .bare then 0 else g.result
      code := code ++ (← memCopy arch .sp (base+n) (.ptr ptr) i (cl.abiBytes arch.wordWidth))
    i := i+s.cls.bytes arch.wordWidth
  if i > 65504 then throw "worker results exceed packet"
  if let some lr := link then code := code ++ slot false lr (g.temp+wordB arch)
  let zero := if g.spec.usesAvx2 then xv [.vzeroupper] else []
  return ⟨id,g.spec,[⟨0,code ++ epilogue arch g ++ zero ++ retCode arch⟩]⟩


structure Out where
  localDotTest : Bool := false
  blocks : Array NativeBlock := #[]
  rev : Code := []
  label : Nat := 0
  fresh : Nat := 1
  site : Nat := 0

def Out.emit (s : Out) (is : Code) := { s with rev := is.reverseAux s.rev }

def Out.start (s : Out) (l : Nat) : Out :=
  let rev := match s.rev with
    | .a32 (.symBranch false (.label k)) :: is
    | .t2 (.symBranch false (.label k)) :: is | .rv (.symJal .x0 (.label k)) :: is =>
      if k == l then is else s.rev
    | _ => s.rev
  { s with blocks := s.blocks.push ⟨s.label,rev.reverse⟩, rev := [], label := l }

def protect (c : Ctx) (site : Nat) (save : Bool) : Result Code := do
  let plan := c.f.shrinkWrap
  let table := if save then plan.saves else plan.restores
  concat ((table.lookup site).getD []) fun r => do
    let some n := c.fr.saved.lookup r | throw "unassigned callee save"
    return slot save r n

def enter (c : Ctx) (s : Out) : Result (Ctx × Out) := do
  let some pt := c.points[s.site]? | throw "missing allocation point"
  if pt.site != s.site then throw "misnumbered allocation point"
  let some (ins,outs) := temporaries c.abi c.f.classes c.h pt | throw "missing temporaries"
  let s := s.emit (← protect c s.site true)
  -- Protect either endpoint of the parallel copy and all captures.
  -- Widths on unrelated feature-test arms must not enable wider opcodes.
  let liveVecs := if pt.ordinary || c.arch != .x86_64 then [] else
    (pt.liveIn ++ pt.defs ++ pt.moves.map Prod.snd).filterMap fun x => do
      let r ← regAt c.h x
      guard (r == .x86Vec .xmm15)
      return (r,c.width x)
  return ({ c with ins,outs,liveVecs },{ s with site := s.site+1 })

def leave (c : Ctx) (s : Out) : Result Code := do
  return (← protect c (s.site-1) false) ++ epilogue c.arch c.fr

def reloads (c : Ctx) := concat c.ins fun (x,r) => reloadCode c x r

-- Recover one in-place accumulator update from the exact native triple
-- and its two consecutive allocation points. The temporary must be dead
-- on *all* successors. Neither write may alias a multiplicand.
private def dotUpdate (c : Ctx) (site : Nat) (rev : Code) :
    Option (NativeInstr × NativeReg × (MVReg × MVReg)) := do
  let dot ← c.points[site-1]?
  guard dot.dotAdd
  let add ← c.points[site]?
  let [x,y] := dot.uses | none
  let [a,t] := add.uses | none
  let [d] := add.defs | none
  guard (!add.liveOut.contains t && !add.liveOut.contains a)
  let tmp ← regAt c.h t
  let acc ← regAt c.h a
  let l ← regAt c.h x
  let r ← regAt c.h y
  guard (regAt c.h d == some acc && tmp != acc && tmp != l && tmp != r && acc != l && acc != r)
  match rev with
  | .xv (.vpadd512 .u32 z b v) :: .xv (.vpdpbusd512 u i j) ::
      .xv (.vpxord512 k m n) :: _ =>
    guard (acc == .x86Vec z && z == b && tmp == .x86Vec v && v == u && v == k && k == m && m == n &&
           l == .x86Vec i && r == .x86Vec j)
    return (.xv (.vpdpbusd512 z i j),acc,(d,a))
  | .av (.add .s z b v) :: .av (.udot u i j) :: .av (.eor k m n) :: _ =>
    guard (acc == .a64Vec z && z == b && tmp == .a64Vec v && v == u && v == k && k == m && m == n &&
           l == .a64Vec i && r == .a64Vec j)
    return (.av (.udot z i j),acc,(d,a))
  | _ => none

-- Contract in independent pairs only. Each update must return directly
-- to its own accumulator on the same backedge. This excludes unrolled
-- single-accumulator dependency chains even when their colors differ.
private def contractDots (c : Ctx) (site : Nat) (rev : Code) : Option Code := do
  guard (site >= 3 && c.enabled.contains .vnni)
  let (second,b,q) ← dotUpdate c site rev
  let (first,a,p) ← dotUpdate c (site-2) (rev.drop 3)
  guard (a != b && c.points.any fun pt => pt.backEdge && pt.moves.contains p && pt.moves.contains q)
  return second :: first :: rev.drop 6

-- Ordered functions must share each effect, including the reloads and
-- stores of a single allocation site. Version only the pure AArch64 dot.
-- Both alternatives are straight-line NEON code with private vector saves.
private def guardedDot (c : Ctx) (i : MSSAInstr) : Result Fragment := do
  let some tst := VecA64.tstMask? .x16 (2^isaFeatBit .vnni) | throw "invalid DotProd mask"
  let fast ← simple { c with feats := .vnni :: c.feats } i
  let slow ← simple c i
  let size := fun (xs : Code) => (xs.map (Phys.units .aarch64)).sum
  return { pre := [.aFeatLoad .x16,.av tst,raw (.bCond .eq (Int.ofNat (size fast + 2)))] ++
    fast ++ [raw (.b (Int.ofNat (size slow + 1)))] ++ slow }

private def fragmentAt (c : Ctx) (s : Out) (i : MSSAInstr) : Result Fragment :=
  match i with
  | .simdOp (.dot4 .v128 _) .. => if s.localDotTest then guardedDot c i else instr c i s.fresh
  | _ => instr c i s.fresh

def step (c : Ctx) (s : Out) (i : MSSAInstr) : Result Out := do
  -- enter consumed this site already. The next site can be a sibling
  -- or binder, and its through set is unrelated to this instruction.
  let some pt := c.points[s.site-1]? | throw "missing step allocation point"
  if pt.site+1 != s.site || pt.defs != i.defs || pt.uses != i.uses then
    throw "mismatched step allocation point"
  -- A bitcast changes only the lane partition. With identical storage
  -- classes, a coalesced spill needs neither a reload nor a store.
  match i with
  | .simdOp (.bitcast ..) [x] d _ | .movReg x d | .slotCast x d =>
    if let (some (.mem src), some (.mem dst)) := (homeSlot c.h x, homeSlot c.h d) then
      if src == dst && cls c.f.classes x == cls c.f.classes d then return s
  | _ => pure ()
  let liveVecs := match i with
    | .simdOp .. => pt.through.filterMap fun x => do
      let r ← regAt c.h x
      guard (r.bank == .vec)
      return (r,c.width x)
    | _ => []
  let c := { c with liveVecs }
  let part ← fragmentAt c s i
  let loads ← match i with | .depPreserve .. => pure [] | _ => reloads c
  let s := s.emit (loads ++ part.pre)
  let s := if part.cycle.isEmpty then s else
    { ((s.emit [jumpTo c s.fresh]).start s.fresh).emit part.cycle with fresh := s.fresh+1 }
  let rev := match i with
    | .simdOp (.bin .add _) .. => (contractDots c pt.site s.rev).getD s.rev
    | _ => s.rev
  return ({ s with rev } : Out).emit (← concat c.outs fun (x,r) => saveCode c x r)

-- A join or loop may be entered from both sides of a feature test.
-- Clean the wide path on its incoming edge when the shared destination
-- has no wide values. Otherwise the destination owns the cleanup.
def bindTarget (ctx : Ctx) (env : Scope) (l : Nat) (ps : MPorts) : Ctx × Scope :=
  if ctx.avx || ps.any (fun (_,cl) => cl.width != .v128) then
    ({ ctx with avxActive := true },{ env with avxTargets := env.avxTargets.put l () })
  else (ctx,env)

def transferCode (c : Ctx) (env : Scope) (s : Out) (l : Nat) (ps : MPorts)
    (xs : List Nat) : Result Out := do
  let some pt := c.points[s.site-1]? | throw "missing edge allocation point"
  let keep := (env.avxTargets.get l).isSome || ps.any (fun (_,cl) => cl.width != .v128) ||
    pt.through.any (fun x => c.width x != .v128)
  let zero := if keep then [] else upper c
  return s.emit ((← edgeMoves c xs ps) ++ zero ++ [jumpTo c l])

private def dotGuard (c : Ctx) (cold : BlockId) : Result Code := do
  let mask := 2^isaFeatBit .vnni
  if c.arch == .aarch64 then
    let some tst := VecA64.tstMask? .x16 mask | throw "invalid DotProd mask"
    return [.aFeatLoad .x16, .av tst, branchTo c .eq cold]
  return [.xFeatLoad .r11, .xv (.testImm32 .r11 (UInt32.ofNat mask)), branchTo c .eq cold]

mutual
def expr (ctx : Ctx) (env : Scope) (out : Out) (e : MSSAExpr) : Result Out := do
  let (c,s) ← enter ctx out
  match e with
  | .step i n =>
    let active := ctx.avxActive || wideOp i ||
      (ctx.fr.spec.usesAvx2 && i.defs.any (fun x => ctx.width x != .v128))
    let s ← step c s i
    expr { ctx with avxActive := active } env s n
  | .call k xs ds a n =>
    let off := if a.returnABI == .bare then 0 else c.fr.result
    let call ← setupCall c k xs a false
    let recv ← receive c ds (a.rets.map (adjust off)) .sp
    let active := ctx.avxActive || wideSlots a.rets || wideSlots a.args
    expr { ctx with avxActive := active } env
      (s.emit (call ++ upper c a.args ++ (← callCode c k false) ++ recv)) n
  | .tailCall (.extern id) xs a =>
    -- The closed C runtime cannot call back into the program. Its x86
    -- relocations are CALLs, so reuse the outgoing area and return directly.
    match c.arch with
    | .x86_64 => pure ()
    | .thumbv8m | .riscv32 | .aarch64 | .armv6 =>
      let setup ← setupCall c (.extern id) xs a true
      return s.emit (setup ++ (← leave c s) ++ (← callCode c (.extern id) true))
    let setup ← sendValues c xs a.args .sp
    let hidden := match a.returnABI with
      | .sret r => slot false r c.fr.hidden
      | _ => []
    return s.emit (setup ++ hidden ++ upper c a.args ++ (← callCode c (.extern id) false) ++
      (← leave c s) ++ upper c a.rets ++ retCode c.arch)
  | .tailCall k xs a =>
    return s.emit ((← setupCall c k xs a true) ++ (← leave c s) ++ upper c a.args ++ (← callCode c k true))
  | .ret xs a => return s.emit ((← returns c xs a) ++ (← leave c s) ++ upper c a.rets ++ retCode c.arch)
  | .exit x =>
    let args ← runtimeArgs c [← c.reg x]
    -- Keep call alignment until the non-returning exit stub.
    return s.emit ((← reloads c) ++ args ++ (← protect c (s.site-1) false) ++
      runtime c "rt_exit" ++ trap c.arch)
  | .trap => return s.emit ((← leave c s) ++ trap c.arch)
  | .jp j ps b n =>
    let l := s.fresh
    let (bodyCtx,env) := bindTarget ctx env l ps
    let s ← expr ctx { env with joins := env.joins.put j (l,ps) } { s with fresh := l+1 } n
    -- The parameter binder has its own allocation site, after the continuation.
    let (_,s) ← enter ctx (s.start l)
    expr bodyCtx env s b
  | .jmp j xs =>
    let some (l,ps) := env.joins.get j | throw "unknown join point"
    transferCode c env s l ps xs
  | .loop xs ps b =>
    let l := s.fresh
    let s := (s.emit ((← edgeMoves c xs ps) ++ [jumpTo c l])).start l
    let s := match c.arch with
      | .x86_64 => s.emit [.align16]
      | .aarch64 | .thumbv8m | .riscv32 | .armv6 => s
    let (ctx,env) := bindTarget ctx env l ps
    expr ctx { env with back := some (l,ps) } { s with fresh := l+1 } b
  | .contLoop xs =>
    let some (l,ps) := env.back | throw "missing loop header"
    transferCode c env s l ps xs
  | .branch q bs =>
    let labels := (List.range bs.length).map (s.fresh+·)
    let code ← dispatch c q labels
    let s := s.emit ((← reloads c) ++ code)
    arms ctx env { s with fresh := s.fresh+bs.length } labels bs
  | .spawn fn xs d y z =>
    let fail := s.fresh
    let s := s.emit (← spawnCode c fn xs fail)
    let (_,s) ← enter ctx { s with fresh := fail+1 }
    let some r := (targetABI c.arch .sysv).retGprs.head? | throw "missing spawn result"
    let s ← expr ctx env (s.emit (← saveCode c d r)) y
    expr ctx env (s.start fail) z
  | .join h ds n => expr ctx env (s.emit (← joinCode c h ds)) n

def arms (c : Ctx) (env : Scope) (s : Out) (ls : List Nat) : List MSSAExpr → Result Out
  | [] => .ok s
  | e::es => do
    let l::rest := ls | throw "missing branch label"
    arms c env (← expr c env (s.start l) e) rest es
end

private def localJump (fn : FuncId) : NativeInstr → Option BlockId
  | .x (.jmp (f,k)) => if f == fn then some k else none
  | .a (.symBranch false (.label k)) => some k
  | _ => none

private def follow (links : Verify.Table BlockId) : Nat → BlockId → BlockId
  | 0, k => k
  | n+1, k =>
    match links.get k with
    | none => k
    | some t => follow links n t

private def redirect (fn : FuncId) (links : Verify.Table BlockId) (fuel : Nat)
    (i : NativeInstr) : NativeInstr :=
  let dest := follow links fuel
  let pc := fun (p : PC) => if p.1 == fn then (fn,dest p.2) else p
  match i with
  | .x (.jmp t) => .x (.jmp (pc t))
  | .x (.jcc c t) => .x (.jcc c (pc t))
  | .x (.jmpTable r ts) => .x (.jmpTable r (ts.map pc))
  | .a (.symBranch false (.label k)) => .a (.symBranch false (.label (dest k)))
  | .a (.symCond c (.label k)) => .a (.symCond c (.label (dest k)))
  | .a (.symCbz w nz r (.label k)) => .a (.symCbz w nz r (.label (dest k)))
  | .aJmpTable r ts => .aJmpTable r (ts.map pc)
  | _ => i

-- Layout is known after forwarding. If the taken edge falls through,
-- branch on the complement to the other successor instead.
private def fallthrough (fn : FuncId) (next : BlockId) (code : Code) : Code :=
  match code.getLast? >>= localJump fn with
  | none => code
  | some t =>
    if t == next then code.dropLast else
    match code.reverse with
    | .x (.jmp _) :: .x (.jcc c (f,k)) :: rest =>
      if f == fn && k == next then rest.reverseAux [.x (.jcc (inverse c) (fn,t))] else code
    | .a (.symBranch ..) :: .a (.symCond c (.label k)) :: rest =>
      if k == next && c != .al && c != .nv then
        rest.reverseAux [.a (.symCond (Phys.invert c) (.label t))]
      else code
    | .a (.symBranch ..) :: .a (.symCbz w nz r (.label k)) :: rest =>
      if k == next then rest.reverseAux [.a (.symCbz w (!nz) r (.label t))] else code
    | _ => code

/-- All inter-block edges are still explicit here, including loop entry.
Only a singleton local jump is transparent, so even zero-byte dependency
and barrier events stay in place. Never close a cycle in the forwarding
map. Keep one block as a self-loop and elide fallthrough jumps only
once all incoming edges have been redirected. -/
def forwardJumps (fn : FuncId) (blocks : List NativeBlock) : List NativeBlock :=
  let fuel := blocks.length
  let links := blocks.foldr (fun b t =>
    match b.code with
    | [i] =>
      match localJump fn i with
      | some k =>
        let dst := follow t fuel k
        if b.id == 0 || dst == b.id then t else t.put b.id dst
      | none => t
    | _ => t) (Verify.Table.nil : Verify.Table BlockId)
  blocks.foldr (fun b out =>
    if (links.get b.id).isSome then out else
    let code := b.code.map (redirect fn links fuel)
    let code := match out.head? with
      | some next => fallthrough fn next.id code
      | none => code
    { b with code } :: out) []

/-- Pair only adjacent private save slots. Restores may enumerate them
backwards. The signed pair displacement is in units of 8 bytes. -/
private def savePair (fr : Frame) (save : Bool) (x y : A64Reg) (n m : Nat) :
    Option NativeInstr := do
  guard (x != y && fr.saved.lookup (.a64Gpr x) == some (8*n) &&
    fr.saved.lookup (.a64Gpr y) == some (8*m))
  let (r,s,lo,hi) := if n < m then (x,y,n,m) else (y,x,m,n)
  guard (lo+1 == hi && lo < 64)
  let pair := if save then A64Instr.stpOff else A64Instr.ldpOff
  return raw (pair (.reg r) (.reg s) .sp lo)

/-- Both Q addressing modes count 16-byte units. Only fuse adjacent
accesses, preserving their order and the full base register. -/
private def pairQ (store : Bool) (x y : A64Vec) (b c : A64BaseReg) (n m : Nat) :
    Option NativeInstr := do
  guard (b == c && m == n + 1)
  if h : A64.fits 64 (Int.ofNat n) then
    if store then return .av (.stpQ x y b (Int.ofNat n) h)
    if hd : x ≠ y then return .av (.ldpQ x y b (Int.ofNat n) h hd)
  none

/-- Pair adjacent transfers and compose a non-wrapping extract with a low
mask only when the second write kills the entire intermediate register. -/
def foldA64 (fr : Frame) (code : Code) : Code :=
  let fuse := fun (i j : NativeInstr) => match i,j with
    | .av (.ldrQImm x b n _), .av (.ldrQImm y c m _) => pairQ false x y b c n m
    | .av (.strQImm x b n _), .av (.strQImm y c m _) => pairQ true x y b c n m
    | .a (.raw (.ubfm w (.reg d) x lo hi)), .a (.raw (.ubfm v (.reg z) (.reg y) 0 last)) =>
      if w == v && d == y && d == z && lo ≤ hi then
        some (raw (.ubfm w (.reg z) x lo (min hi (lo+last))))
      else none
    | .a (.raw (.strUoff .x64 (.reg x) .sp n)), .a (.raw (.strUoff .x64 (.reg y) .sp m)) =>
      savePair fr true x y n m
    | .a (.raw (.ldrUoff .x64 (.reg x) .sp n)), .a (.raw (.ldrUoff .x64 (.reg y) .sp m)) =>
      savePair fr false x y n m
    | _,_ => none
  code.foldr (fun i rest =>
    match rest with
    | j::tail => match fuse i j with
      | some k => k::tail
      | none => i::rest
    | [] => [i]) []

-- A vector restore followed by the same save needs only the restore
-- unless the next load overwrites that view.
private def foldVectorCopies (fr : Frame) (code : Code) : Code :=
  code.foldr (fun i rest =>
    match i,rest with
    | .x (.loadVec w r .rsp (.ofNat n)), .x (.storeVec v .rsp (.ofNat m) s)::tail =>
      if w == v && r == s && n == m && (n == fr.vecTemp || fr.spills.contains n) then
        match tail with
        | .x (.loadVec u t ..)::_ => if u == w && t == r then tail else i::tail
        | _ => i::tail
      else i::rest
    | _,_ => i::rest) []

-- Only private whole-word slots are eligible. Keep at most one entry
-- per GPR. Clear on unknown effects (including calls, fences, implicit
-- scratch writes and partial or vector stores).
private abbrev SlotCache := List (Nat × X86Reg)

private def killReg (cache : SlotCache) (r : X86Reg) : SlotCache :=
  if r == .rsp then [] else cache.filter (·.2 != r)

private def foldSlots (fr : Frame) (initial : SlotCache) (code : Code) : Code × SlotCache := Id.run do
  let mut cache := initial
  let mut out := []
  for i in foldVectorCopies fr code do
    match i with
    | .x (.storeMem .u64 .rsp (.ofNat n) x) =>
      if fr.spills.contains n && x != .rsp then
        cache := (n,x)::cache.filter (fun (m,r) => m != n && r != x)
      else cache := []
    | .x (.loadMem .u64 d .rsp (.ofNat n)) =>
      if d != .rsp && fr.spills.contains n then
        let hit := cache.lookup n
        cache := (n,d)::cache.filter (fun (m,r) => m != n && r != d)
        if let some x := hit then
          if d != x then out := NativeInstr.x (.movReg d x)::out
          continue
      else cache := killReg cache d
    | .x (.cmpReg ..) | .x (.cmpImm ..) | .x (.testReg ..) | .x (.jcc ..)
    | .xv (.testImm32 ..) | .xv (.btImm ..) | .x (.loadVec ..) => pure ()
    | .x (.movReg d _) | .x (.movImm d _) | .x (.leaDisp d ..) | .x (.leaSib d ..)
    | .x (.loadMem _ d ..) | .x (.unop (.trunc _) d _) | .xv (.movImm32 d _)
    | .xv (.xor32 d) | .xv (.aluImm64 _ d _) | .xv (.andImm32 d _)
    | .xv (.shiftImm _ _ d ..) | .xv (.bmi2Shift _ _ d ..) | .xv (.loadMemSib _ d ..)
    | .x (.alu .add _ d _) | .x (.alu .sub _ d _) | .x (.alu .and _ d _)
    | .x (.alu .or _ d _) | .x (.alu .xor _ d _) => cache := killReg cache d
    | _ => cache := []
    out := i::out
  return (out.reverse,cache)

def foldSlotCopies (fr : Frame) (code : Code) : Code := (foldSlots fr [] code).1

-- After jump forwarding a label without explicit incoming edges can only
-- be reached by falling through the preceding block, including a guard.
def foldSlotBlocks (fr : Frame) (blocks : List NativeBlock) : List NativeBlock := Id.run do
  let mut targets : Verify.Table Unit := .nil
  for b in blocks do
    for i in b.code do
      match i with
      | .x (.jmp (_,k)) | .x (.jcc _ (_,k)) => targets := targets.put k ()
      | .x (.jmpTable _ ts) => for (_,k) in ts do targets := targets.put k ()
      | _ => pure ()
  let mut cache := []
  let mut out := []
  for b in blocks do
    if (targets.get b.id).isSome then cache := []
    let (code,next) := foldSlots fr cache b.code
    out := { b with code }::out
    cache := next
  return out.reverse

-- A specialized arm is shared, but its first incoming edge need not
-- jump over the remaining alternatives. While all edges are explicit,
-- lay out the unconditional successor next when it is still unplaced.
-- Keep the source order for functions with ordering events.
private def joinLayout (fn : FuncId) (blocks : List NativeBlock) : List NativeBlock := Id.run do
  let mut pending : Verify.Table (Option NativeBlock) := .nil
  for b in blocks do pending := pending.put b.id (some b)
  let mut out := []
  for b in blocks do
    let mut next := b.id
    for _ in blocks do
      let some block := (pending.get next).join | break
      pending := pending.put next none
      out := block::out
      let some k := block.code.getLast? >>= localJump fn | break
      next := k
  return out.reverse

-- AVX2 witnesses CPUID leaf 7. Check subleaf 0 EBX[8] separately.
-- RAX is volatile and never an input. Restore both argument registers
-- and callee-saved RBX with flag-preserving pops before receiving inputs.
private def bmi2Guard (fn : FuncId) (cold : BlockId) : Code :=
  intel [.pushReg .rbx,.pushReg .rcx,.pushReg .rdx] ++
  xv [.movImm32 .rax 7,.xor32 .rcx,.cpuid,.testImm32 .rbx 0x100] ++
  intel [.popReg .rdx,.popReg .rcx,.popReg .rbx,.jcc .eq (fn,cold)]

-- Each version replays the same allocation sites with fresh block labels.
-- A cached VNNI test can independently specialize either BMI2 version.
private def version (ctx : Ctx) (s : Out) (dispatchVnni ordered : Bool) : Result Out := do
  if !dispatchVnni || ctx.enabled.contains .vnni then return ← expr ctx {} s ctx.f.body
  if ctx.arch == .aarch64 && ordered then
    return ← expr ctx {} { s with localDotTest := true } ctx.f.body
  let cold := s.fresh
  let test ← dotGuard ctx cold
  let hot ← expr { ctx with feats := .vnni :: ctx.feats } {} { s.emit test with fresh := cold+1 } ctx.f.body
  if hot.site != ctx.points.size then throw "allocation point mismatch"
  expr ctx {} { hot.start cold with site := s.site } ctx.f.body

def function (p : MSSAProg) (thunks : List (FuncId × FuncId)) (f : MSSAFunc) (r : Needs) :
    Result NativeFunc := do
  let fr ← frame p.arch f r
  let ctx : Ctx := ⟨p.arch,f,targetABI p.arch f.cc,fr,homes f,(liveness p.arch f).toArray,
    p.externs,thunks,[],[],[],wideSlots f.abi.args,[],false⟩
  let (c,s) ← enter ctx (Out.emit {} (prologue p.arch fr))
  let hidden := match f.abi.returnABI with
    | .sret reg => slot true reg fr.hidden
    | _ => []
  let entry ← receive c (f.params.map Prod.fst) f.abi.args .incoming
  let receiveArgs := hidden ++ entry
  let s ← if r.dispatchBmi2 p.arch f then do
    let cold := s.fresh
    let start := s.emit (bmi2Guard f.id cold ++ receiveArgs)
    let hot ← version { ctx with bmi2 := true } { start with fresh := cold+1 } r.dispatchVnni r.ordered
    if hot.site != ctx.points.size then throw "allocation point mismatch"
    version ctx ({ hot.start cold with site := s.site }.emit receiveArgs) r.dispatchVnni r.ordered
  else version ctx (s.emit receiveArgs) r.dispatchVnni r.ordered
  if s.site != ctx.points.size then throw "allocation point mismatch"
  let blocks := (s.blocks.push ⟨s.label,s.rev.reverse⟩).toList
  let blocks := if p.arch == .aarch64 then
      blocks.map fun b => { b with code := foldA64 fr b.code }
    else blocks
  let blocks := if (p.arch == .aarch64 || (p.arch == .x86_64 && fr.spec.usesAvx2)) &&
      f.specialized && !r.ordered then joinLayout f.id blocks else blocks
  let blocks := forwardJumps f.id blocks
  let blocks := if p.arch == .x86_64 && fr.spec.usesAvx2 then foldSlotBlocks fr blocks else blocks
  let blocks ← match p.arch with
    | .aarch64 => Phys.relax blocks
    | .x86_64 => pure blocks
    | .armv6 => Phys.a32Relax blocks
    | .thumbv8m => Phys.t2Relax blocks
    | .riscv32 => Phys.rv32Relax blocks
  return ⟨f.id,fr.spec,blocks⟩

/-- The runtime calls a nullary entry and consumes one word. An indirect
result needs an ABI caller even when the program has no other call sites. -/
def startup (arch : ArchId) (f : MSSAFunc) (id : FuncId) : Result NativeFunc := do
  let g ← frame arch { f with shrinkWrap := {}, spillLayout := [], alloc := [] }
    { results := f.abi.sretBytes, resultAlign := slotAlignment arch f.abi.rets, calls := true }
    (keepTempLive := true)
  let init ← stackAddr (aux arch) g.result
  let body := match arch with
    | .x86_64 => intel [.callDirect f.id,.loadMem .u64 .rax .rsp g.result]
    | .aarch64 => slot true (.a64Gpr .x30) g.temp ++ [.a (.symBranch true (.func f.id))] ++
      slot false (.a64Gpr .x30) g.temp ++ slot false (.a64Gpr .x0) g.result
    | .armv6 => [.a32 (.symBranch true (.func f.id))] ++ slot false (.a32Gpr .r0) g.result
    | .thumbv8m => [.t2 (.symBranch true (.func f.id))] ++ slot false (.t2Gpr .r0) g.result
    | .riscv32 => slot true (.rv32Gpr .ra) g.temp ++ [.rv (.symJal .ra (.func f.id))] ++
      slot false (.rv32Gpr .ra) g.temp ++ slot false (.rv32Gpr .a0) g.result
  return ⟨id,g.spec,[⟨0,prologue arch g ++ init ++ body ++ epilogue arch g ++ retCode arch⟩]⟩

def plan (p : MSSAProg) :=
  let rs := p.funcs.map fun f => needs p.arch f.classes (homes f) {} f.body
  let first := p.funcs.foldl (fun n f => max n (f.id+1)) 0
  (rs,(rs.flatMap Needs.workers).eraseDups.zipIdx first)

end NativeLower

open NativeLower in
/-- V3 certifies the marker stream as the unique expansion of the unmarked
tree and its homes. Fuse the loads, fixed operands and copies at each point
to avoid giving simultaneous transfers artificial live ranges. -/
def lowerProg (p : MSSAProg) : Except String NativePhysProg := do
  let (rs,thunks) := plan p
  let fs ← (p.funcs.zip rs).mapM fun (f,r) => function p thunks f r
  let wrappers ← thunks.mapM fun (fn,id) => do
    let some f := p.funcs.find? (·.id == fn) | throw "unknown worker"
    thunk p.arch id f
  let some main := p.funcs.find? (·.id == p.main) | throw "missing main"
  let all := fs ++ wrappers
  if main.abi.sretBytes > 0 then
    let id := all.foldl (fun n f => max n (f.id+1)) 0
    return ⟨p.arch,all ++ [← startup p.arch main id],p.statics,p.externs,p.main,some id⟩
  return ⟨p.arch,all,p.statics,p.externs,p.main,none⟩

end LambekBackend

