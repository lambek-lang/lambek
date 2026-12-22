import LambekBackend.Native.PhysMach
import LambekBackend.Native.ISel

namespace LambekBackend.LowerArm32
open LambekSpec

abbrev Code := List NativeInstr

def raw (i : Arm32Instr) := NativeInstr.a32 (.word i)
def emit (xs : List Arm32Instr) : Code := xs.map raw

def mov (d x : Arm32ValReg) : Code :=
  if d == x then [] else [raw (.movReg .al (.val d) (.val x))]

def imm (d : Arm32ValReg) (n : Nat) : Code := Id.run do
  if let some (rot,b) := Arm32.encodeRotImm8 n then return [raw (.movImm .al d rot b)]
  if let some (rot,b) := Arm32.encodeRotImm8 (n ^^^ 0xffffffff) then return [raw (.mvnImm d rot b)]
  let mut code : Code := []
  for lane in [3,2,1,0] do
    let b := (n >>> (8*lane)) % 256
    if b != 0 then
      let rot := (16-4*lane) % 16
      code := raw (if code.isEmpty then .movImm .al d rot b else .orrImm d d rot b) :: code
  return code.reverse

def symbol (d : Arm32ValReg) (t : Arm32RelocTarget) : Code :=
  [3,2,1,0].map fun lane => .a32 (.symPcAdd lane d t)

def size : IntWidth → Arm32MemSize
  | .u8 => .b8 | .u16 => .h16 | _ => .w32

def plus (d b : Arm32ValReg) (n : Nat) : Code := Id.run do
  if n == 0 then return mov d b
  if let some (k,v) := Arm32.encodeRotImm8 n then
    return [raw (.addImm .al (.val d) (.val b) k v)]
  if let some (k,v) := Arm32.encodeRotImm8 (2^32-n) then
    return [raw (.subImm (.val d) (.val b) k v)]
  let t := if b == .r12 then Arm32ValReg.r10 else .r12
  return imm t n ++ [raw (.addReg d b t)]

def stackAddr (d : Arm32ValReg) (n : Nat) : Code :=
  match Arm32.encodeRotImm8 n with
  | some (k,v) => [raw (.addImm .al (.val d) .sp k v)]
  | none => raw (.movReg .al (.val d) .sp) :: plus d d n

def sib (d b i : Arm32ValReg) (s n : Nat) : Code :=
  raw (if s == 1 then .addReg d b i else .addRegLsl d b i s.log2) :: plus d d n

def indexed (write : Bool) (w : IntWidth) (r b i : Arm32ValReg) (s : Nat) : Code :=
  let shift := if w == .u16 then 0 else s.log2
  [raw ((if write then Arm32Instr.strReg else Arm32Instr.ldrReg) (size w) r (.val b) i shift)]

-- Large frames have saved LR. A32 admits SP as the base, so LR can
-- hold the offset even when r12 carries data and r10 a packet pointer.
def mem (write : Bool) (w : IntWidth) (r : Arm32ValReg) (b : Arm32Reg) (n : Nat) : Code :=
  if n < (if w == .u16 then 256 else 4096) then
    [raw ((if write then Arm32Instr.strImm else Arm32Instr.ldrImm) (size w) true r b n)]
  else match b with
  | .sp =>
    imm .lr n ++ [raw ((if write then Arm32Instr.strReg else Arm32Instr.ldrReg) (size w) r .sp .lr 0)]
  | .val base =>
    let idx := if !write && r != base then r else
      if base != .r12 && r != .r12 then Arm32ValReg.r12 else
      if base != .r10 && r != .r10 then .r10 else .lr
    imm idx n ++ indexed write w r base idx 1

def prologue (n k : Nat) (saveAux : Option Nat) : Code :=
  let alloc := if n == 0 then [] else match Arm32.encodeRotImm8 n with
    | some (rot,b) => [raw (.subImm .sp .sp rot b)]
    | none => imm .r12 n ++ emit [.subReg .r12 .r11 .r12,.movReg .al .sp (.val .r12)]
  emit [.pushFrame,.movReg .al (.val .r11) .sp] ++ alloc ++
    (if k > 8 then emit [.movReg .al (.val .r12) .sp,.lsrImm .r12 .r12 k.log2,
      .lslImm .r12 .r12 k.log2,.movReg .al .sp (.val .r12)] else []) ++
    (match saveAux with | some t => mem true .u32 .r10 .sp t | none => [])

def epilogue (saveAux : Option Nat) : Code :=
  (match saveAux with | some t => mem false .u32 .r10 .sp t | none => []) ++
    emit [.movReg .al .sp (.val .r11),.popFrame]

def cond : CondCode → Arm32Cond
  | .eq => .eq | .ne => .ne | .lt => .cc | .le => .ls | .gt => .hi | .ge => .cs
  | .slt => .lt | .sle => .le | .sgt => .gt | .sge => .ge | .sign => .mi
  | .noSign => .pl | .overflow => .vs | .noOverflow => .vc

def cmpN (r : Arm32ValReg) (n : Nat) : Code :=
  match Arm32.encodeRotImm8 n with
  | some (k,v) => [raw (.cmpImm r k v)]
  | none => imm .r12 n ++ [raw (.cmpReg r .r12)]

def maskFlags (r : Arm32ValReg) (m : Nat) : Code :=
  match Arm32.encodeRotImm8 m with
  | some (k,v) => [raw (.tstImm r k v)]
  | none => imm .r12 m ++ [raw (.tstReg r .r12)]

def bits (d x : Arm32ValReg) (w : IntWidth) (signed := false) : Code :=
  match w with
  | .u8 => [raw (if signed then .sxtb d x else .uxtb d x)]
  | .u16 => [raw (if signed then .sxth d x else .uxth d x)]
  | _ => mov d x

def choose (d k x y : Arm32ValReg) : Code :=
  -- Preserve all three data dependencies even when both arms coincide.
  if x == y then emit [.lsrImm .r12 k 32,.orrReg d x .r12]
  else emit [.clz .r12 k,.lsrImm .r12 .r12 5,.subImm (.val .r12) (.val .r12) 0 1,
    .eorReg .r10 x y,.andReg .r10 .r10 .r12,.eorReg d y .r10]

-- Count in parallel across pairs, nibbles and bytes, then sum the bytes.
def popcnt (d x : Arm32ValReg) (w : IntWidth) : Code :=
  bits d x w ++ imm .r10 0x55555555 ++
    emit [.lsrImm .r12 d 1,.andReg .r12 .r12 .r10,.subReg d d .r12] ++
    imm .r10 0x33333333 ++ emit [.lsrImm .r12 d 2,.andReg d d .r10,
      .andReg .r12 .r12 .r10,.addReg d d .r12,.lsrImm .r12 d 4,.addReg d d .r12] ++
    imm .r10 0x0f0f0f0f ++ [raw (.andReg d d .r10)] ++ imm .r12 0x01010101 ++
    emit [.mul d d .r12,.lsrImm d d 24]

def unary (op : UnOp) (d x : Arm32ValReg) : Code :=
  match op with
  | .trunc w => bits d x w
  | .sext w => bits d x w true
  | .bnot w => raw (.mvnReg d x) :: bits d d w
  | .bswap .u8 => bits d x .u8
  | .bswap .u16 => raw (.rev16 d x) :: bits d d .u16
  | .bswap _ => [raw (.rev d x)]
  | .clz .u32 => [raw (.clz d x)]
  | .clz w => bits d x w ++ emit [.clz d d,.subImm (.val d) (.val d) 0 (32-w.bitWidth)]
  | .ctz .u32 =>
    -- CLZ(x & -x) = 32 at zero. Correct 31 - 32 to 32 without branching.
    emit [.rsbImm .r12 x 0 0,.andReg .r12 x .r12,.clz .r12 .r12,.rsbImm d .r12 0 31,
      .cmpImm .r12 0 32,.addImm .eq (.val d) (.val d) 0 33]
  | .ctz w =>
    emit [.orrImm .r12 x (16-w.bitWidth/2) 1,.rsbImm .r10 .r12 0 0,
      .andReg .r12 .r12 .r10,.clz .r12 .r12,.rsbImm d .r12 0 31]
  | .popcnt w => popcnt d x w

def alu (op : AluOp) (w : IntWidth) (d x y : Arm32ValReg) : Code :=
  let narrow := w.bitWidth < 32
  let signed := op == .slt || op == .sle || op == .smulhi
  let a := if narrow then Arm32ValReg.r12 else x
  let b := if narrow then Arm32ValReg.r10 else y
  let prep := bits a x w signed ++ bits b y w signed
  let finish := bits d d w
  match op with
  | .eq | .lt | .le | .slt | .sle =>
    let c := match op with
      | .lt => Arm32Cond.cc | .le => .ls | .slt => .lt | .sle => .le | _ => .eq
    prep ++ emit [.subsReg d a b,.lsrImm d d 32,.addImm c (.val d) (.val d) 0 1]
  | .umulhi | .smulhi =>
    if narrow then prep ++ emit [.mul d a b,.lsrImm d d w.bitWidth] ++ finish
    else [raw (if signed then .smull .r12 d x y else .umull .r12 d x y)]
  | .shl | .shr | .sar | .rol | .ror =>
    -- A32 consumes the low byte. Mask before extending x into IP,
    -- since an immediate operand can already occupy r10.
    let pre := emit [.movImm .al .r12 0 (w.bitWidth-1),.andReg .r10 y .r12] ++ bits a x w (op == .sar)
    if narrow && (op == .rol || op == .ror) then
      let left := if op == .rol then Arm32Instr.lslReg else Arm32Instr.lsrReg
      let right := if op == .rol then Arm32Instr.lsrReg else Arm32Instr.lslReg
      pre ++ emit [left d a .r10,.rsbImm .r10 .r10 0 w.bitWidth,
        right a a .r10,.orrReg d d a] ++ finish
    else if op == .rol then
      emit [.rsbImm .r12 y 0 0,.movImm .al .r10 0 31,.andReg .r12 .r12 .r10,.rorReg d x .r12]
    else
      let fn := match op with
        | .shl => Arm32Instr.lslReg | .shr => Arm32Instr.lsrReg
        | .sar => Arm32Instr.asrReg | _ => Arm32Instr.rorReg
      pre ++ [raw (fn d a .r10)] ++ finish
  | _ =>
    let fn := match op with
      | .add => Arm32Instr.addReg | .sub => Arm32Instr.subReg | .and => Arm32Instr.andReg
      | .or => Arm32Instr.orrReg | .xor => Arm32Instr.eorReg | _ => Arm32Instr.mul
    raw (fn d x y) :: finish

def aluImm (op : AluOp) (w : IntWidth) (n : Nat) (d x : Arm32ValReg) : Code := Id.run do
  if op == .add || op == .sub then
    return plus d x (if op == .add then n else (2^32-n) % 2^32) ++ bits d d w
  if op == .or then
    if let some (k,b) := Arm32.encodeRotImm8 n then
      return raw (.orrImm d x k b) :: bits d d w
  if op == .mul && n > 1 && ISel.powerOfTwo n then
    return raw (.lslImm d x n.log2) :: bits d d w
  if w == .u32 && [.shl,.shr,.sar,.rol,.ror].contains op then
    let s := n % 32
    if s == 0 then return mov d x
    return [raw (match op with
      | .shl => .lslImm d x s | .shr => .lsrImm d x s | .sar => .asrImm d x s
      | .rol => .rorImm d x (32-s) | _ => .rorImm d x s)]
  return imm .r10 n ++ alu op w d x .r10

-- The low product is dead. Reuse its register for the correction term
-- while the high product remains in IP. The dividend survives for rem.
private def quotient (x : Arm32ValReg) (m k : Nat) : Code :=
  if k == 0 then mov .r10 x else
  imm .r12 m ++ emit [.umull .r10 .r12 x .r12,.subReg .r10 x .r12,
    .lsrImm .r10 .r10 1,.addReg .r10 .r12 .r10] ++
    (if k == 1 then [] else [raw (.lsrImm .r10 .r10 (k-1))])

def magicDiv (t n m k : Nat) (rem signed flip : Bool) (d x : Arm32ValReg) : Code :=
  if !signed && ISel.powerOfTwo n then
    if n == 1 then (if rem then [raw (.lsrImm d x 32)] else mov d x)
    else if rem then aluImm .and .u32 (n-1) d x else [raw (.lsrImm d x n.log2)]
  else
    let a := if signed then d else x
    let pre := if signed then [raw (.asrImm .r10 x 31)] ++ mem true .u32 .r10 .sp t ++
      emit [.eorReg d x .r10,.subReg d d .r10] else []
    pre ++ quotient a m k ++
      (if rem then imm .r12 n ++ emit [.mul .r12 .r10 .r12,.subReg d a .r12] else mov d .r10) ++
      (if signed then mem false .u32 .r10 .sp t ++
        (if flip then [raw (.mvnReg .r10 .r10)] else []) ++
        emit [.eorReg d d .r10,.subReg d d .r10] else [])

/-- Non-power-of-two word divisors have 3 ≤ n < 2^32, hence 2 ≤ k ≤ 32.
A branch has no call boundary or spill space. Only r10 and IP are free. -/
def multiple (r : Arm32ValReg) (n : Nat) : Code :=
  let k := (n-1).log2 + 1
  let m := (2^(32+k) + n - 1) / n - 2^32
  quotient r m k ++ imm .r12 n ++ emit [.mul .r12 .r10 .r12,.cmpReg r .r12]

def cp15Dmb := emit [.movImm .al .r12 0 0,.dmbCp15 .r12]

private def before : SyncOrder → Code
  | .release | .acqRel | .seqCst => cp15Dmb
  | _ => []

private def after : SyncOrder → Code
  | .acquire | .acqRel | .seqCst => cp15Dmb
  | _ => []

def atomicMem (write : Bool) (w : IntWidth) (o : SyncOrder) (b r : Arm32ValReg) : Code :=
  let op := mem write w r (.val b) 0
  let sc := if o == .seqCst then cp15Dmb else []
  if write then before o ++ op ++ sc else sc ++ op ++ after o

-- Every instruction inside these loops is one word. A32 reads PC two
-- words ahead, so a branch over k following words encodes k - 1.
private def back (k : Nat) := -Int.ofNat (k+2)
private def skip (k : Nat) := Int.ofNat k - 1

def rmw (t : Nat) (op : AtomicRmwOp) (w : IntWidth) (o : SyncOrder) (d x : Arm32ValReg) : Code :=
  let s := ([Arm32ValReg.r0,.r1,.r2].find? fun r => r != x && r != d).getD .r3
  let update := match op with
    | .add => Arm32Instr.addReg .lr .r12 x | .sub => .subReg .lr .r12 x
    | .and => .andReg .lr .r12 x | .or => .orrReg .lr .r12 x
    | .xor => .eorReg .lr .r12 x | .xchg => .movReg .al (.val .lr) (.val x)
  let body := emit [.ldrex (size w) .r12 .r10,update,.strex (size w) s .lr .r10,.cmpImm s 0 0]
  mem true .u32 s .sp t ++ before o ++ body ++ [raw (.bCond .ne (back body.length))] ++
    mov d .r12 ++ after o ++ mem false .u32 s .sp t

def cas (w : IntWidth) (o fail : SyncOrder) (x y old ok : Arm32ValReg) : Code :=
  let read := emit [.ldrex (size w) .r12 .r10,.cmpReg .r12 x]
  let write := emit [.strex (size w) .lr y .r10,.cmpImm .lr 0 0]
  -- Consume the loaded value on each exit before the DMB zeroes IP.
  -- Both inputs must survive until the last possible retry.
  let failure := [raw .clrex] ++ mov old .r12 ++ after fail ++ [raw (.movImm .al ok 0 0)]
  let success := mov old .r12 ++ after o ++ emit [.movImm .al ok 0 1,.b (skip failure.length)]
  let attempt := write ++ [raw (.bCond .ne (back (read.length+1+write.length)))] ++ success
  before o ++ read ++ [raw (.bCond .ne (skip attempt.length))] ++ attempt ++ failure

def fence (_ : SyncFenceKind) (_ : SyncScope) : Code := cp15Dmb

def waitEq (w : IntWidth) (ptr x : Arm32ValReg) : Code :=
  let body := emit [.yield,.ldrImm (size w) true .r12 (.val ptr) 0,.cmpReg .r12 x]
  body ++ [raw (.bCond .eq (back body.length))]

end LambekBackend.LowerArm32
