import LambekBackend.Native.PhysMach
import LambekBackend.Native.ISel

namespace LambekBackend.LowerRV32
open LambekSpec

abbrev Code := List NativeInstr

def raw (i : RV32Instr) := NativeInstr.rv (.word i)
def emit (xs : List RV32Instr) : Code := xs.map raw

def mov (d x : RV32Reg) : Code :=
  if d == x then [] else [raw (.addi d x 0)]

def imm (d : RV32Reg) (n : Nat) : Code :=
  let (hi,lo) := Phys.rvHiLo n
  if hi == 0 then [raw (.addi d .x0 lo)]
  else if lo = 0 then [raw (.lui d hi)]
  else emit [.lui d hi,.addi d d lo]

def symbol (d : RV32Reg) (t : RV32RelocTarget) : Code :=
  [.rv (.symPcrelHi20 d t),.rv (.symPcrelLo12I d d t)]

def prologue (n k : Nat) : Code :=
  let init := emit [.addi .sp .sp (-16),.store .sw .sp .s0 0,.addi .s0 .sp 0]
  if n == 0 then init
  else if n ≤ 2048 && k == 16 then init ++ [raw (.addi .sp .sp (-Int.ofNat n))]
  else init ++ imm .t0 n ++ [raw (.sub .t0 .s0 .t0)] ++
    (if k > 16 then emit [.srli .t0 .t0 k.log2,.slli .t0 .t0 k.log2] else []) ++ mov .sp .t0

def epilogue := emit [.addi .sp .s0 0,.load .lw .s0 .sp 0,.addi .sp .sp 16]

def plus (d b : RV32Reg) (n : Nat) : Code :=
  let off := ISel.signedWord .w32 (n % 2^32)
  if off = 0 then mov d b
  else if RV32.fits 2048 off then [raw (.addi d b off)]
  else
    let t := if b == .t0 then RV32Reg.t1 else .t0
    imm t n ++ [raw (.add d b t)]

def sib (d b i : RV32Reg) (s n : Nat) : Code :=
  let code := match s with
    | 1 => [raw (.add d b i)]
    | 2 => [raw (.sh1add d i b)]
    | 4 => [raw (.sh2add d i b)]
    | 8 => [raw (.sh3add d i b)]
    | _ => emit [.slli .t1 i s.log2,.add d b .t1]
  code ++ plus d d n

def loadKind : IntWidth → RV32LoadKind
  | .u8 => .lbu | .u16 => .lhu | _ => .lw

def storeKind : IntWidth → RV32StoreKind
  | .u8 => .sb | .u16 => .sh | _ => .sw

def mem (write : Bool) (w : IntWidth) (r b : RV32Reg) (n : Nat) : Code :=
  let off := ISel.signedWord .w32 (n % 2^32)
  let op := fun base disp => raw (if write then .store (storeKind w) base r disp
    else .load (loadKind w) r base disp)
  if RV32.fits 2048 off then [op b off] else
  let t := if r == .t0 || b == .t0 then RV32Reg.t1 else .t0
  imm t n ++ [raw (.add t b t),op t 0]

def bits (d x : RV32Reg) (w : IntWidth) (signed := false) : Code :=
  match w with
  | .u8 => [raw (if signed then .sextB d x else .andi d x 255)]
  | .u16 => [raw (if signed then .sextH d x else .zextH d x)]
  | _ => mov d x

def unary (op : UnOp) (d x : RV32Reg) : Code :=
  match op with
  | .trunc w => bits d x w
  | .sext w => bits d x w true
  | .bnot w => raw (.xori d x (-1)) :: bits d d w
  | .bswap .u8 => bits d x .u8
  | .bswap .u16 => emit [.rev8 d x,.srli d d 16]
  | .bswap _ => [raw (.rev8 d x)]
  | .clz .u32 => [raw (.clz d x)]
  | .clz w => bits d x w ++ emit [.clz d d,.addi d d (Int.ofNat w.bitWidth - 32)]
  | .ctz .u8 => emit [.ori d x 256,.ctz d d]
  | .ctz .u16 => emit [.lui .t0 16,.or d x .t0,.ctz d d]
  | .ctz _ => [raw (.ctz d x)]
  | .popcnt .u32 => [raw (.cpop d x)]
  | .popcnt w => bits d x w ++ [raw (.cpop d d)]

def alu (op : AluOp) (w : IntWidth) (d x y : RV32Reg) : Code :=
  let narrow := w.bitWidth < 32
  let signed := op == .slt || op == .sle || op == .smulhi
  let a := if narrow then RV32Reg.t0 else x
  let b := if narrow then RV32Reg.t1 else y
  let prep := bits a x w signed ++ bits b y w signed
  let finish := bits d d w
  match op with
  | .eq => prep ++ emit [.xor d a b,.sltiu d d 1]
  | .lt | .slt => prep ++ [raw (if signed then .slt d a b else .sltu d a b)]
  | .le | .sle => prep ++ emit [if signed then .slt d b a else .sltu d b a,.xori d d 1]
  | .umulhi | .smulhi =>
    if narrow then prep ++ emit [.mul d a b,.srli d d w.bitWidth] ++ finish
    else [raw (if signed then .mulh d x y else .mulhu d x y)]
  | .shl | .shr | .sar | .rol | .ror =>
    let k := bits a x w (op == .sar) ++
      (if narrow then [raw (.andi b y (Int.ofNat (w.bitWidth-1)))] else [])
    if narrow && (op == .rol || op == .ror) then
      let left := if op == .rol then RV32Instr.sll else RV32Instr.srl
      let right := if op == .rol then RV32Instr.srl else RV32Instr.sll
      k ++ emit [left d a b,.sub b .x0 b,.addi b b (Int.ofNat w.bitWidth),
        right a a b,.or d d a] ++ finish
    else
      let fn := match op with
        | .shl => RV32Instr.sll | .shr => RV32Instr.srl | .sar => RV32Instr.sra | .rol => RV32Instr.rol | _ => RV32Instr.ror
      k ++ [raw (fn d a b)] ++ finish
  | _ =>
    let fn := match op with
      | .add => RV32Instr.add | .sub => RV32Instr.sub | .and => RV32Instr.and | .or => RV32Instr.or | .xor => RV32Instr.xor | _ => RV32Instr.mul
    raw (fn d x y) :: finish

def aluImm (op : AluOp) (w : IntWidth) (n : Nat) (d x : RV32Reg) : Code :=
  let v := ISel.signedWord .w32 n
  let i := if op == .sub then -v else v
  if RV32.fits 2048 i && [.add,.sub,.and,.or,.xor].contains op then
    let fn := match op with
      | .and => RV32Instr.andi | .or => RV32Instr.ori | .xor => RV32Instr.xori | _ => RV32Instr.addi
    raw (fn d x i) :: bits d d w
  else if op == .mul && ISel.powerOfTwo n then raw (.slli d x n.log2) :: bits d d w
  else imm .t2 n ++ alu op w d x .t2

def divide (rem signed : Bool) (d x y : RV32Reg) : Code :=
  let fn := if rem then (if signed then RV32Instr.rem else RV32Instr.remu)
    else (if signed then RV32Instr.div else RV32Instr.divu)
  [raw (fn d x y)]

-- t0 retains the magnitude for the remainder, t2 retains the sign mask.
def magicDiv (n m k : Nat) (rem signed flip : Bool) (d x : RV32Reg) : Code :=
  if !signed && ISel.powerOfTwo n then
    if rem then aluImm .and .u32 (n-1) d x else [raw (.srli d x n.log2)]
  else
    let pre := if signed then emit [.srai .t2 x 31,.xor .t0 x .t2,.sub .t0 .t0 .t2] else mov .t0 x
    let q := if k == 0 then mov d .t0 else imm .t1 m ++
      emit [.mulhu .t1 .t0 .t1,.sub d .t0 .t1,.srli d d 1,.add d d .t1,.srli d d (k-1)]
    pre ++ q ++ (if rem then imm .t1 n ++ emit [.mul d d .t1,.sub d .t0 d] else []) ++
      (if signed then (if flip then [raw (.xori .t2 .t2 (-1))] else []) ++
        emit [.xor d d .t2,.sub d d .t2] else [])

def choose (d k x y : RV32Reg) : Code :=
  -- Keep the condition and both arms in the data path, even on aliases.
  if x == y then emit [.andi .t0 k 0,.or d x .t0]
  else emit [.sltu .t0 .x0 k,.sub .t0 .x0 .t0,.xor .t1 x y,
    .and .t1 .t1 .t0,.xor d y .t1]

def branch (c : CondCode) (x y : RV32Reg) (l : Nat) : NativeInstr :=
  let jump := fun k a b => NativeInstr.rv (.symBranch k a b (.label l))
  match c with
  | .eq => jump .eq x y | .ne => jump .ne x y
  | .lt => jump .ltu x y | .ge => jump .geu x y
  | .gt => jump .ltu y x | .le => jump .geu y x
  | .slt | .sign => jump .lt x y | .sge | .noSign => jump .ge x y
  | .sgt => jump .lt y x | .sle => jump .ge y x
  | .overflow | .noOverflow => raw .ebreak

def atomicMem (write : Bool) (w : IntWidth) (o : SyncOrder) (b r : RV32Reg) : Code :=
  let op := mem write w r b 0
  let sc := if o == .seqCst then [raw (.fence .rwRw)] else []
  if o == .relaxed then op
  else if write then [raw (.fence .rwW)] ++ op ++ sc
  else sc ++ op ++ [raw (.fence .rRw)]

def rmw (op : AtomicRmwOp) (aq rl : Bool) (d b x : RV32Reg) : Code :=
  let kind := match op with
    | .add | .sub => RV32AmoOp.add | .xchg => .swap | .or => .or | .xor => .xor | .and => .and
  if op == .sub then emit [.sub .t0 .x0 x,.amoW kind aq rl d b .t0]
  else [raw (.amoW kind aq rl d b x)]

-- A failed SC retries. At either exit the comparison alone determines success.
def cas (aq rl sc : Bool) (b x y old ok : RV32Reg) : Code :=
  emit [.lrW aq sc .t0 b,.bCond .ne .t0 x 6,.scW sc rl .t1 b y,.bCond .ne .t1 .x0 (-6),
        .xor ok .t0 x,.sltiu ok ok 1] ++ mov old .t0

def fence (k : SyncFenceKind) (s : SyncScope) : Code :=
  let kind := if s == .dma then RV32FenceKind.iorw else match k with
    | .acquire => .rRw | .release => .rwW | .storeStore => .wW | _ => .rwRw
  [raw (.fence kind)]

def waitEq (w : IntWidth) (ptr x : RV32Reg) : Code :=
  emit [.fence .pause,.load (loadKind w) .t0 ptr 0,.bCond .eq .t0 x (-4)]

end LambekBackend.LowerRV32
