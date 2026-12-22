import LambekBackend.Native.PhysMach
import LambekBackend.Native.ISel

namespace LambekBackend.LowerThumb2
open LambekSpec

abbrev Code := List NativeInstr

def raw (i : T2Instr) := NativeInstr.t2 (.raw i)
def emit (xs : List T2Instr) : Code := xs.map raw

def mov (d x : T2ValReg) : Code :=
  if d == x then [] else [raw (.movReg16 (.val d) (.val x))]

def imm (d : T2ValReg) (n : Nat) : Code :=
  let hi := (n >>> 16) % 65536
  raw (.movw d (n%65536)) :: (if hi == 0 then [] else [raw (.movt d hi)])

def symbol (d : T2ValReg) (t : T2RelocTarget) : Code :=
  [.t2 (.symMovw d t),.t2 (.symMovt d t)]

def size : IntWidth → T2MemSize
  | .u8 => .b8 | .u16 => .h16 | _ => .w32

def plus (d b : T2ValReg) (n : Nat) : Code :=
  if n == 0 then mov d b
  else if n < 4096 then [raw (.addImm12 d b n)]
  else if 2^32 - n < 4096 then [raw (.subImm12 d b (2^32-n))]
  else
    let t := if b == .r12 then T2ValReg.r11 else .r12
    imm t n ++ [raw (.addReg d b t)]

def stackAddr (d : T2ValReg) (n : Nat) : Code :=
  [raw (.movReg16 (.val d) .sp)] ++ plus d d n

def sib (d b i : T2ValReg) (s n : Nat) : Code :=
  let idx := if s == 1 then i else T2ValReg.r12
  (if s == 1 then [] else [raw (.lslImm idx i s.log2)]) ++
    [raw (.addReg d b idx)] ++ plus d d n

def indexed (write : Bool) (w : IntWidth) (r b i : T2ValReg) (s : Nat) : Code :=
  [raw (if write then .strReg (size w) r b i s.log2 else .ldrReg (size w) r b i s.log2)]

-- A large frame necessarily owns a saved LR. Use it as the value-register
-- copy of SP. Loads can consume their destination as the index, preserving
-- both a pending indirect tail target and the hidden result pointer.
def mem (write : Bool) (w : IntWidth) (r : T2ValReg) (b : T2Reg) (n : Nat) : Code :=
  if n < 4096 then
    [raw (if write then .strImm12 (size w) r b n else .ldrImm12 (size w) r b n)]
  else match b with
  | .sp =>
    let idx := if !write then r else if r == .r12 then T2ValReg.r11 else .r12
    [raw (.movReg16 (.val .lr) .sp)] ++ imm idx n ++ indexed write w r .lr idx 1
  | .val base =>
    let idx := if !write && r != base then r else
      if base != .r12 && r != .r12 then T2ValReg.r12 else
      if base != .r11 && r != .r11 then .r11 else .lr
    imm idx n ++ indexed write w r base idx 1

def prologue (n k : Nat) (save : Option Nat) : Code :=
  emit [.pushFrame,.movReg16 (.val .r7) .sp] ++
    (if n == 0 then [] else if n < 4096 then [raw (.subSpImm12 n)]
     else imm .r12 n ++ [raw (.subSpReg .r12)]) ++
    (if k > 8 then emit [.movReg16 (.val .r12) .sp,.lsrImm .r12 .r12 k.log2,
      .lslImm .r12 .r12 k.log2,.movReg16 .sp (.val .r12)] else []) ++
    (match save with | some t => mem true .u32 .r11 .sp t | none => [])

def epilogue (save : Option Nat) : Code :=
  (match save with | some t => mem false .u32 .r11 .sp t | none => []) ++
    emit [.movReg16 .sp (.val .r7),.popFrame]

def cond : CondCode → T2Cond
  | .eq => .eq | .ne => .ne | .lt => .cc | .le => .ls | .gt => .hi | .ge => .cs
  | .slt => .lt | .sle => .le | .sgt => .gt | .sge => .ge | .sign => .mi
  | .noSign => .pl | .overflow => .vs | .noOverflow => .vc

def cmpN (r : T2ValReg) (n : Nat) : Code :=
  if n < 256 then [raw (.cmpImm8 r n)] else imm .r12 n ++ [raw (.cmpReg r .r12)]

def bits (d x : T2ValReg) (w : IntWidth) (signed := false) : Code :=
  if w == .u32 then mov d x else
  [raw (if signed then .sbfx d x 0 w.bitWidth else .ubfx d x 0 w.bitWidth)]

def boolOfFlags (d : T2ValReg) (c : T2Cond) : Code :=
  emit [.movw d 1,.bCondW c 2,.movw d 0]

def choose (d k x y : T2ValReg) : Code :=
  -- RegDep joins all three inputs. CLZ(k) >> 5 is one exactly at zero.
  if x == y then emit [.lsrImm .r12 k 32,.orrReg d x .r12]
  else emit [.clz .r12 k,.lsrImm .r12 .r12 5,.subImm12 .r12 .r12 1,
    .eorReg .r11 x y,.andReg .r11 .r11 .r12,.eorReg d y .r11]

-- Count in parallel across pairs, nibbles and bytes, then sum the bytes.
def popcnt (d x : T2ValReg) (w : IntWidth) : Code :=
  bits d x w ++ imm .r11 0x55555555 ++
    emit [.lsrImm .r12 d 1,.andReg .r12 .r12 .r11,.subReg d d .r12] ++
    imm .r11 0x33333333 ++ emit [.lsrImm .r12 d 2,.andReg d d .r11,
      .andReg .r12 .r12 .r11,.addReg d d .r12,.lsrImm .r12 d 4,.addReg d d .r12] ++
    imm .r11 0x0f0f0f0f ++ [raw (.andReg d d .r11)] ++ imm .r12 0x01010101 ++
    emit [.mul d d .r12,.lsrImm d d 24]

def unary (op : UnOp) (d x : T2ValReg) : Code :=
  match op with
  | .trunc w => bits d x w
  | .sext w => bits d x w true
  | .bnot w => raw (.mvnReg d x) :: bits d d w
  | .bswap .u8 => bits d x .u8
  | .bswap .u16 => raw (.rev16W d x) :: bits d d .u16
  | .bswap _ => [raw (.revW d x)]
  | .clz .u32 => [raw (.clz d x)]
  | .clz w => bits d x w ++ emit [.clz d d,.subImm12 d d (32-w.bitWidth)]
  | .ctz w =>
    let pre := if w == .u32 then [] else imm .r12 (2^w.bitWidth) ++ [raw (.orrReg d x .r12)]
    pre ++ emit [.rbit d (if w == .u32 then x else d),.clz d d]
  | .popcnt w => popcnt d x w

def alu (op : AluOp) (w : IntWidth) (d x y : T2ValReg) : Code :=
  let narrow := w.bitWidth < 32
  let signed := op == .slt || op == .sle || op == .smulhi
  let a := if narrow then T2ValReg.r12 else x
  let b := if narrow then T2ValReg.r11 else y
  let prep := bits a x w signed ++ bits b y w signed
  let finish := bits d d w
  match op with
  | .eq | .lt | .le | .slt | .sle =>
    let c := match op with
      | .lt => T2Cond.cc | .le => .ls | .slt => .lt | .sle => .le | _ => .eq
    -- Keep both inputs in the result on both paths. LSR.W by 32
    -- produces zero from the difference without changing SUBS flags.
    prep ++ emit [.subsReg d a b,.lsrImm d d 32,.bCondW c.invert 2,.addImm12 d d 1]
  | .umulhi | .smulhi =>
    if narrow then prep ++ emit [.mul d a b,.ubfx d d w.bitWidth w.bitWidth]
    else [raw (if signed then .smull .r12 d x y else .umull .r12 d x y)]
  | .shl | .shr | .sar | .rol | .ror =>
    -- Unlike RV32, register shifts consume the low byte, even at word width.
    let pre := bits a x w (op == .sar) ++ [raw (.ubfx .r11 y 0 w.bitWidth.log2)]
    if narrow && (op == .rol || op == .ror) then
      let left := if op == .rol then T2Instr.lslReg else T2Instr.lsrReg
      let right := if op == .rol then T2Instr.lsrReg else T2Instr.lslReg
      pre ++ emit [left d a .r11,.subImm12 .r11 .r11 w.bitWidth,.mvnReg .r11 .r11,
        .addImm12 .r11 .r11 1,right a a .r11,.orrReg d d a] ++ finish
    else if op == .rol then
      emit [.mvnReg .r12 y,.addImm12 .r12 .r12 1,.rorReg d x .r12]
    else
      let fn := match op with
        | .shl => T2Instr.lslReg | .shr => T2Instr.lsrReg | .sar => T2Instr.asrReg | _ => T2Instr.rorReg
      pre ++ [raw (fn d a .r11)] ++ finish
  | _ =>
    let fn := match op with
      | .add => T2Instr.addReg | .sub => T2Instr.subReg | .and => T2Instr.andReg | .or => T2Instr.orrReg
      | .xor => T2Instr.eorReg | _ => T2Instr.mul
    raw (fn d x y) :: finish

def aluImm (op : AluOp) (w : IntWidth) (n : Nat) (d x : T2ValReg) : Code :=
  if (op == .add || op == .sub) && n < 4096 then
    raw (if op == .add then .addImm12 d x n else .subImm12 d x n) :: bits d d w
  else if op == .mul && n > 1 && ISel.powerOfTwo n then raw (.lslImm d x n.log2) :: bits d d w
  else imm .r11 n ++ alu op w d x .r11

def divide (rem signed : Bool) (d x y : T2ValReg) : Code :=
  let fn := if signed then T2Instr.sdiv else T2Instr.udiv
  let q := if y == .r12 then T2ValReg.r11 else .r12
  if rem then emit [fn q x y,.mls d q y x] else [raw (fn d x y)]

def magicDiv (t n m k : Nat) (rem signed flip : Bool) (d x : T2ValReg) : Code :=
  if !signed && ISel.powerOfTwo n then
    if n == 1 then (if rem then [raw (.lsrImm d x 32)] else mov d x)
    else [raw (if rem then .ubfx d x 0 n.log2 else .lsrImm d x n.log2)]
  else
    let pre := if signed then [raw (.asrImm .r11 x 31)] ++ mem true .u32 .r11 .sp t ++
      emit [.eorReg .r12 x .r11,.subReg .r12 .r12 .r11] else mov .r12 x
    let q := if k == 0 then mov d .r12 else imm .r11 m ++
      emit [.umull d .r11 .r12 .r11,.subReg d .r12 .r11,.lsrImm d d 1,.addReg d d .r11] ++
      (if k == 1 then [] else [raw (.lsrImm d d (k-1))])
    pre ++ q ++ (if rem then imm .r11 n ++ [raw (.mls d d .r11 .r12)] else []) ++
      (if signed then mem false .u32 .r11 .sp t ++
        (if flip then [raw (.mvnReg .r11 .r11)] else []) ++
        emit [.eorReg d d .r11,.subReg d d .r11] else [])

def atomicMem (write : Bool) (w : IntWidth) (o : SyncOrder) (b r : T2ValReg) : Code :=
  if o == .relaxed then mem write w r (.val b) 0
  else [raw (if write then .stl (size w) r (.val b) else .lda (size w) r (.val b))]

-- LR is already saved by pushFrame. Borrow one more register for status,
-- keeping the spill outside the exclusive window and both inputs intact.
def rmw (t : Nat) (op : AtomicRmwOp) (w : IntWidth) (d x : T2ValReg) : Code :=
  let s := ([T2ValReg.r0,.r1,.r2].find? fun r => r != x && r != d).getD .r3
  let update := match op with
    | .add => T2Instr.addReg .lr .r12 x | .sub => .subReg .lr .r12 x
    | .and => .andReg .lr .r12 x | .or => .orrReg .lr .r12 x
    | .xor => .eorReg .lr .r12 x | .xchg => .movReg16 (.val .lr) (.val x)
  let loopBody := [T2Instr.ldaex (size w) .r12 (.val .r11),update,
    .stlex (size w) s .lr (.val .r11),.cmpImm8 s 0]
  let back := -Int.ofNat ((loopBody.map T2Instr.halfwords).sum+2)
  mem true .u32 s .sp t ++ emit loopBody ++ [raw (.bCondW .ne back)] ++
    mov d .r12 ++ mem false .u32 s .sp t

def cas (w : IntWidth) (x y old ok : T2ValReg) : Code :=
  emit [.ldaex (size w) .r12 (.val .r11),.cmpReg .r12 x,.bCondW .ne 6,
    .stlex (size w) .lr y (.val .r11),.cmpImm8 .lr 0,.bCondW .ne (-12)] ++
    boolOfFlags ok .eq ++ mov old .r12

def fence (k : SyncFenceKind) (s : SyncScope) : Code :=
  [raw (.dmb (if s == .dma then .sy else if k == .storeStore then .ishst else .ish))]

def waitEq (w : IntWidth) (ptr x : T2ValReg) : Code :=
  emit [.wfe,.ldrImm12 (size w) .r12 (.val ptr) 0,.cmpReg .r12 x,.bCondW .eq (-7)]

end LambekBackend.LowerThumb2
