import LambekSpec.Base
import LambekBackend.ArchSpec
import LambekBackend.PhysMachine

/-! Pre-link x86-64 templates. The inverse of emission targets the canonical
hardware operations, since several source orders and fences coincide on TSO.
All symbolic fields are rel32, with P at the first byte of the field.
The linker writes S + addend - P, including byteOff in S for static targets.
The allocator reserves r11 and accounts for runtime ABI clobbers and call
alignment at globalBarrier and ioEmit. No vector register is reserved. -/
namespace LambekBackend
open LambekSpec

inductive RelocTarget where
  | pc (p : PC)
  | static (id : Nat) (byteOff : Int)
  | func (fid : FuncId)
  | extern (id : Nat) (name : String)
  | runtime (name : String)
  | jmpTable (targets : List PC)
deriving DecidableEq, Repr

structure Fixup where
  off : Nat
  target : RelocTarget
  addend : Int := -4
deriving DecidableEq, Repr

structure EncodedChunk where
  bytes : List UInt8
  fixups : List Fixup := []
deriving DecidableEq, Repr

namespace X86
abbrev Bytes := List UInt8
abbrev Reg := X86Reg

def fits32 (d : Int) : Bool := decide (-2147483648 ≤ d ∧ d < 2147483648)

def dispBytes (size : Nat) (d : Int) : Bytes :=
  encodeBytesNat size (addDisp 0 d).toNat

def ccBits : CondCode → Nat
  | .overflow => 0 | .noOverflow => 1 | .lt => 2 | .ge => 3
  | .eq => 4 | .ne => 5 | .le => 6 | .gt => 7 | .sign => 8 | .noSign => 9
  | .slt => 12 | .sge => 13 | .sle => 14 | .sgt => 15

def rex (wide : Bool) (r x b : Nat) (force := false) : Bytes :=
  let bits := (if wide then 8 else 0) + 4*(r/8) + 2*(x/8) + b/8
  if bits == 0 && !force then [] else [UInt8.ofNat (0x40 + bits)]

def mr (mode reg rm : Nat) : UInt8 :=
  UInt8.ofNat (64*mode + 8*(reg%8) + rm%8)

inductive Scale where
  | one | two | four | eight

def Scale.bits : Scale → Nat
  | .one => 0 | .two => 1 | .four => 2 | .eight => 3

abbrev Index := Option (Reg × Scale)

/-- EVEX uses compressed disp8, so only use the zero and disp32 forms there. -/
def address (r : Nat) (b : Reg) (d : Int) (idx : Index := none) (evex := false) : Bytes :=
  let m := if decide (d = 0) && b.encoding % 8 != 5 then 0
           else if !evex && decide (-128 ≤ d ∧ d < 128) then 1 else 2
  let tail := if m == 0 then [] else dispBytes (if m == 1 then 1 else 4) d
  if idx.isSome || b.encoding % 8 == 4 then
    let (x, sc) := idx.getD (.rsp, .one)
    mr m r 4 :: mr sc.bits x.encoding b.encoding :: tail
  else mr m r b.encoding :: tail

def wordPrefix : IntWidth → Bytes
  | .u16 => [0x66]
  | _ => []

/-- Register-field operations. Width is the operand size for ordinary
operations and the source size for zero/sign extending moves. -/
inductive Op where
  | mov | store | zx | sx | lea | imul | bsr | bsf | add | sub | band | bor | bxor
  | cmp | test | swap | xadd | cas

def Op.head (op : Op) (w : IntWidth) (r x b : Nat) (regMode : Bool) : Bytes :=
  let byte := decide (w = .u8)
  let force := byte && (decide (4 ≤ r) || (regMode && decide (4 ≤ b)))
  let wide := decide (w = .u64)
  match op with
  | .zx => rex false r x b (byte && regMode && decide (4 ≤ b)) ++
      [0x0f, if byte then 0xb6 else 0xb7]
  | .sx => rex true r x b ++
      (if w = .u32 then [0x63] else [0x0f, if byte then 0xbe else 0xbf])
  | _ =>
    let lock := match op with | .xadd | .cas => [0xf0] | _ => ([] : Bytes)
    let opcode : Bytes := match op with
      | .mov => [if byte then 0x8a else 0x8b]
      | .store => [if byte then 0x88 else 0x89]
      | .lea => [0x8d] | .imul => [0x0f,0xaf]
      | .bsr => [0x0f,0xbd] | .bsf => [0x0f,0xbc]
      | .add => [if byte then 0x02 else 0x03]
      | .sub => [if byte then 0x2a else 0x2b]
      | .band => [if byte then 0x22 else 0x23]
      | .bor => [if byte then 0x0a else 0x0b]
      | .bxor => [if byte then 0x32 else 0x33]
      | .cmp => [if byte then 0x3a else 0x3b]
      | .test => [if byte then 0x84 else 0x85]
      | .swap => [if byte then 0x86 else 0x87]
      | .xadd => [0x0f, if byte then 0xc0 else 0xc1]
      | .cas => [0x0f, if byte then 0xb0 else 0xb1]
      | .zx | .sx => []
    lock ++ wordPrefix w ++ rex wide r x b force ++ opcode

inductive Shift where
  | rol | ror | shl | shr | sar

def Shift.digit : Shift → Nat
  | .rol => 0 | .ror => 1 | .shl => 4 | .shr => 5 | .sar => 7

inductive Group where
  | bnot | neg | mul | imul | div | idiv | call | jmp

def Group.digit : Group → Nat
  | .bnot | .call => 2 | .neg => 3 | .mul => 4 | .imul => 5
  | .div => 6 | .idiv => 7 | .jmp => 4

inductive Immediate where
  | cmp | add | sub | band

def Immediate.digit : Immediate → Nat
  | .cmp => 7 | .add => 0 | .sub => 5 | .band => 4

/-- Scalar templates only have GPR operands. No escape for raw opcode strings. -/
inductive Atom where
  | rr (op : Op) (w : IntWidth) (r b : Reg)
  | mem (op : Op) (w : IntWidth) (r b : Reg) (d : Int) (idx : Index := none)
  | movabs (r : Reg) (v : UInt64)
  | stack (pop : Bool) (r : Reg)
  | imm (op : Immediate) (r : Reg) (v : Int)
  | group (g : Group) (r : Reg)
  | shift (op : Shift) (w : IntWidth) (r : Reg)
  | shiftImm (op : Shift) (w : IntWidth) (r : Reg) (count : UInt8)
  | bswap (wide : Bool) (r : Reg)
  | setcc (cc : CondCode) (r : Reg)
  | cas128 (b : Reg) (d : Int)
  | jne (disp : UInt8) | jmpShort (disp : UInt8)
  | cqo | ret | trap | pause | lfence | sfence | mfence

def Atom.bytes : Atom → Bytes
  | .rr op w r b =>
    op.head w r.encoding 0 b.encoding true ++ [mr 3 r.encoding b.encoding]
  | .mem op w r b d idx =>
    let x := (idx.getD (.rsp, .one)).1
    op.head w r.encoding x.encoding b.encoding false ++ address r.encoding b d idx
  | .movabs r v => rex true 0 0 r.encoding ++
      [UInt8.ofNat (0xb8 + r.encoding%8)] ++ encodeLE .u64 v
  | .stack pop r => rex false 0 0 r.encoding ++
      [UInt8.ofNat ((if pop then 0x58 else 0x50) + r.encoding%8)]
  | .imm op r v =>
    let short := decide (-128 ≤ v ∧ v < 128)
    rex true 0 0 r.encoding ++ [if short then 0x83 else 0x81, mr 3 op.digit r.encoding] ++
      dispBytes (if short then 1 else 4) v
  | .group g r =>
    let indirect := match g with | .call | .jmp => true | _ => false
    rex (!indirect) 0 0 r.encoding ++ [if indirect then 0xff else 0xf7, mr 3 g.digit r.encoding]
  | .shift op w r =>
    let byte := decide (w = .u8)
    wordPrefix w ++ rex (decide (w = .u64)) 0 0 r.encoding (byte && decide (4 ≤ r.encoding)) ++
      [if byte then 0xd2 else 0xd3, mr 3 op.digit r.encoding]
  | .shiftImm op w r count =>
    let byte := decide (w = .u8)
    wordPrefix w ++ rex (decide (w = .u64)) 0 0 r.encoding (byte && decide (4 ≤ r.encoding)) ++
      [if byte then 0xc0 else 0xc1, mr 3 op.digit r.encoding, count]
  | .bswap wide r => rex wide 0 0 r.encoding ++ [0x0f, UInt8.ofNat (0xc8 + r.encoding%8)]
  | .setcc cc r => rex false 0 0 r.encoding (decide (4 ≤ r.encoding)) ++
      [0x0f, UInt8.ofNat (0x90 + ccBits cc), mr 3 0 r.encoding]
  | .cas128 b d => [0xf0] ++ rex true 0 0 b.encoding ++ [0x0f,0xc7] ++ address 1 b d
  | .jne d => [0x75,d] | .jmpShort d => [0xeb,d]
  | .cqo => [0x48,0x99] | .ret => [0xc3] | .trap => [0x0f,0x0b] | .pause => [0xf3,0x90]
  | .lfence => [0x0f,0xae,0xe8] | .sfence => [0x0f,0xae,0xf8] | .mfence => [0x0f,0xae,0xf0]

abbrev Code := List Atom

def emit : Code → Bytes
  | [] => []
  | a :: rest => a.bytes ++ emit rest

inductive RelOp where
  | lea (r : Reg) | call | jmp | jcc (cc : CondCode)

def RelOp.bytes : RelOp → Bytes
  | .lea r => rex true r.encoding 0 0 ++ [0x8d, mr 0 r.encoding 5]
  | .call => [0xe8] | .jmp => [0xe9] | .jcc cc => [0x0f, UInt8.ofNat (0x80 + ccBits cc)]

inductive VecOp where
  | mov (w : SimdWidth) (dst src : X86Xmm)
  | load (w : SimdWidth) (dst : X86Xmm) (base : Reg) (d : Int)
  | store (w : SimdWidth) (src : X86Xmm) (base : Reg) (d : Int)

/-- MOVDQA for register copies, unaligned MOVDQU for memory. VEX and
EVEX invert the extension bits. EVEX.W=0 selects VMOVDQU32/VMOVDQA32. -/
def vecHead (w : SimdWidth) (r b : Nat) (copy store : Bool) : Bytes :=
  let opcode : UInt8 := if store then 0x7f else 0x6f
  let ext := 0xe1 - 128*(r/8) - 32*(b/8)
  match w with
  | .v128 => [if copy then 0x66 else 0xf3] ++ rex false r 0 b ++ [0x0f,opcode]
  | .v256 => [0xc4, UInt8.ofNat ext, if copy then 0x7d else 0x7e, opcode]
  | .v512 => [0x62, UInt8.ofNat (ext + 16), if copy then 0x7d else 0x7e, 0x48, opcode]

def VecOp.bytes : VecOp → Bytes
  | .mov w dst src => vecHead w dst.encoding src.encoding true false ++
      [mr 3 dst.encoding src.encoding]
  | .load w r b d => vecHead w r.encoding b.encoding false false ++
      address r.encoding b d none (decide (w = .v512))
  | .store w r b d => vecHead w r.encoding b.encoding false true ++
      address r.encoding b d none (decide (w = .v512))

def relative (head : Bytes) (t : RelocTarget) (tail : Bytes) : EncodedChunk :=
  ⟨head ++ [0,0,0,0] ++ tail, [{ off := head.length, target := t }]⟩

inductive Scalar where
  | plain (body : Code)
  | rel (op : RelOp) (target : RelocTarget) (before after : Code := [])

def Scalar.chunk : Scalar → EncodedChunk
  | .plain body => { bytes := emit body }
  | .rel op t pre post => relative (emit pre ++ op.bytes) t (emit post)

inductive CanonInstr where
  | scalar (s : Scalar)
  | vector (v : VecOp)

def CanonInstr.chunk : CanonInstr → EncodedChunk
  | .scalar s => s.chunk
  | .vector v => { bytes := v.bytes }

def tmp := x86ScratchGpr

def mov (d s : Reg) : Atom := .rr .mov .u64 d s
def copy (d s : Reg) : Code := if d = s then [] else [mov d s]
def push (r : Reg) : Atom := .stack false r
def pop (r : Reg) : Atom := .stack true r

def load (w : IntWidth) (d b : Reg) (off : Int) : Atom :=
  match w with
  | .u8 | .u16 => .mem .zx w d b off
  | .u32 | .u64 => .mem .mov w d b off

def extend (w : IntWidth) (d s : Reg) : Code :=
  match w with
  | .u8 | .u16 => [.rr .zx w d s]
  | .u32 => [.rr .mov .u32 d s]
  | .u64 => copy d s

def result (w : IntWidth) (d : Reg) : Code :=
  match w with
  | .u8 | .u16 => extend w d d
  | _ => []

def set (cc : CondCode) (d : Reg) : Code :=
  [.setcc cc d, .rr .zx .u8 d d]

/-- BSF and BSR have an undefined destination on zero. Skip the scan
entirely in that case, adding the width to the already zero register. -/
def countZeros (leading : Bool) (w : IntWidth) (d s : Reg) : Code :=
  let size := if w = .u64 then IntWidth.u64 else .u32
  let scan : Code := if leading then
      [.rr .bsr size d d, .group .neg d, .imm .add d (Int.ofNat (w.bitWidth - 1))]
    else [.rr .bsf size d d]
  let zero : Code := [.imm .add d (Int.ofNat w.bitWidth), .jmpShort (UInt8.ofNat (emit scan).length)]
  extend w d s ++ [.rr .test size d d, .jne (UInt8.ofNat (emit zero).length)] ++ zero ++ scan

/-- Baseline integer popcount. Each iteration clears the lowest set bit.
Read the input before pushing and restore both temporaries before assigning d. -/
def population (w : IntWidth) (d s : Reg) : Code :=
  let body : Code := [.imm .add .rax 1, .mem .lea .u64 .rdx tmp (-1), .rr .band .u64 tmp .rdx]
  let len := (emit body).length + 2
  extend w tmp s ++ [push .rax, push .rdx, .rr .bxor .u32 .rax .rax,
    .rr .test .u64 tmp tmp, .jne 2, .jmpShort (UInt8.ofNat len)] ++
    body ++ [.jne (UInt8.ofNat (256 - len)), mov tmp .rax, pop .rdx, pop .rax] ++ copy d tmp

def unary (op : UnOp) (d s : Reg) : Code :=
  match op with
  | .popcnt w => population w d s
  | .clz w => countZeros true w d s
  | .ctz w => countZeros false w d s
  | .bswap .u8 => extend .u8 d s
  | .bswap .u16 => extend .u16 d s ++ [.shiftImm .rol .u16 d 8]
  | .bswap w => copy d s ++ [.bswap (decide (w = .u64)) d]
  | .trunc w => extend w d s
  | .sext .u64 => copy d s
  | .sext w => [.rr .sx w d s]
  | .bnot w => copy d s ++ [.group .bnot d] ++ extend w d d

/-- Recover the entry value of rsp after temporary pushes. -/
def readReg (dst src : Reg) (depth : Nat) : Code :=
  if src = .rsp ∧ depth ≠ 0 then [.mem .lea .u64 dst .rsp (Int.ofNat depth)]
  else copy dst src

/-- Hardware masks CL to five or six bits. Narrow shifts require a second
mask, even when CL already holds the count. A zero count can also leave
the upper half of a 32-bit destination unchanged. -/
def shift (op : Shift) (w : IntWidth) (d s : Reg) : Code :=
  let mask : Code := match w with
    | .u8 => [.imm .band .rcx 7] | .u16 => [.imm .band .rcx 15] | _ => []
  if d = .rcx then
    if s = tmp then
      [push tmp, mov tmp d, .mem .mov .u64 .rcx .rsp 0] ++ mask ++
        [.shift op w tmp] ++ extend w d tmp ++ [pop tmp]
    else
      [mov tmp d] ++ copy .rcx s ++ mask ++ [.shift op w tmp] ++ extend w d tmp
  else
    let save := !(decide (s = .rcx) && mask.isEmpty)
    let depth := if save then 8 else 0
    let work := if d = .rsp then tmp else d
    (if save then [push .rcx] else []) ++ readReg .rcx s depth ++
      readReg work d depth ++ mask ++ [.shift op w work] ++
      (if save then [pop .rcx] else []) ++ extend w d work

def compare (cc : CondCode) (w : IntWidth) (d s : Reg) : Code :=
  .rr .cmp w d s :: set cc d

/-- Use the implicit product pair as the two working registers. Multiplication
commutes, so an input already in RAX can stay there. For an RSP destination,
stage the result above both saves and install it with the last pop. -/
def mulHigh (signed : Bool) (w : IntWidth) (d s : Reg) : Code :=
  let saves := (if d = .rsp then [push .rsp] else []) ++
    (if d = .rax then [] else [push .rax]) ++ (if d = .rdx then [] else [push .rdx])
  let depth := 8 * saves.length
  let inputs := if s = .rax then readReg .rdx d depth
    else readReg .rax d depth ++ readReg .rdx s depth
  let core : Code := if w = .u64 then [.group (if signed then .imul else .mul) .rdx]
    else
      let widen := if signed then [Atom.rr .sx w .rax .rax, .rr .sx w .rdx .rdx]
        else extend w .rax .rax ++ extend w .rdx .rdx
      widen ++ [.rr .imul .u64 .rdx .rax, .shiftImm .shr .u64 .rdx (UInt8.ofNat w.bitWidth)] ++
        result w .rdx
  let out := if d = .rsp then [Atom.mem .store .u64 .rdx .rsp 16] else copy d .rdx
  saves ++ inputs ++ core ++ out ++ (if d = .rdx then [] else [pop .rdx]) ++
    (if d = .rax then [] else [pop .rax]) ++ (if d = .rsp then [pop .rsp] else [])

def alu (op : AluOp) (w : IntWidth) (d s : Reg) : Code :=
  match op with
  | .add => .rr .add w d s :: result w d
  | .sub => .rr .sub w d s :: result w d
  | .and => .rr .band w d s :: result w d
  | .or => .rr .bor w d s :: result w d
  | .xor => .rr .bxor w d s :: result w d
  | .umulhi => mulHigh false w d s
  | .smulhi => mulHigh true w d s
  | .mul => .rr .imul (if w = .u64 then .u64 else .u32) d s :: result w d
  | .shl => shift .shl w d s | .shr => shift .shr w d s | .sar => shift .sar w d s
  | .rol => shift .rol w d s | .ror => shift .ror w d s
  | .eq => compare .eq w d s | .lt => compare .lt w d s | .le => compare .le w d s
  | .slt => compare .slt w d s | .sle => compare .sle w d s

/-- NEG wraps on MIN. Bypass IDIV for every divisor of -1, producing
the correct remainder of zero without ever raising divide overflow. -/
def divideCore (signed : Bool) : Code :=
  let zero := Atom.rr .bxor .u32 .rdx .rdx
  if signed then
    let normal : Code := [.cqo, .group .idiv tmp]
    let minusOne : Code := [.group .neg .rax, zero, .jmpShort (UInt8.ofNat (emit normal).length)]
    [.imm .cmp tmp (-1), .jne (UInt8.ofNat (emit minusOne).length)] ++ minusOne ++ normal
  else [zero, .group .div tmp]

def divide (rem signed : Bool) (d num den : Reg) : Code :=
  let saves := (if d = .rax then [] else [push .rax]) ++ (if d = .rdx then [] else [push .rdx])
  let depth := 8 * saves.length
  let inputs := if num = tmp ∧ den ≠ tmp then
      [push tmp] ++ readReg tmp den (depth + 8) ++ [pop .rax]
    else readReg tmp den depth ++ readReg .rax num depth
  let out := if d = .rsp then tmp else d
  saves ++ inputs ++ divideCore signed ++ copy out (if rem then .rdx else .rax) ++
    (if d = .rdx then [] else [pop .rdx]) ++ (if d = .rax then [] else [pop .rax]) ++ copy d out

def fence : SyncFenceKind → SyncScope → Code
  | .seqCst, _ | .acqRel, .dma => [.mfence]
  | .acquire, .dma => [.lfence]
  | .release, .dma | .storeStore, .dma => [.sfence]
  | _, .system => []

def enter (n a : Nat) : Code :=
  let reserve : Code := [.imm .sub .rsp (Int.ofNat n)]
  if a > 16 then [push .rbp, mov .rbp .rsp] ++ reserve ++ [.imm .band .rsp (-Int.ofNat a)]
  else reserve

def leave (n a : Nat) : Code :=
  if a > 16 then [mov .rsp .rbp, pop .rbp] else [.imm .add .rsp (Int.ofNat n)]

/-- Preserve the source of a sequentially consistent store across XCHG. -/
def scStore (w : IntWidth) (b : Reg) (off : Int) (s : Reg) : Code :=
  if b = tmp ∨ s = tmp then
    [push s, .mem .swap w s b (if b = .rsp then off + 8 else off), pop s]
  else [mov tmp s, .mem .swap w tmp b off]

/-- Result-producing bitwise operations retry with the value CMPXCHG
observed. Save the original accumulator when it is also an input. -/
def fetchBits (op : Op) (w : IntWidth) (d b : Reg) (off : Int) (s : Reg) : Code :=
  let saveA := decide (d ≠ .rax)
  let saveB := decide (b = .rax)
  let saveS := decide (s = .rax ∨ s = tmp ∨ (b = .rax ∧ s = .rcx))
  let pre := (if saveA then [push .rax] else []) ++ (if saveS then [push s] else []) ++
             (if saveB then [push .rcx, mov .rcx .rax] else [])
  let base := if saveB then X86Reg.rcx else b
  let delta := (if saveA then 8 else 0) + (if saveS then 8 else 0)
  let addr := if b = .rsp then off + delta else off
  let combine := if saveS then Atom.mem op w tmp .rsp (if saveB then 8 else 0)
                 else Atom.rr op w tmp s
  let body : Code := [mov tmp .rax, combine, .mem .cas w tmp base addr]
  pre ++ [load w .rax base addr] ++ body ++
    [.jne (UInt8.ofNat (256 - (emit body).length - 2))] ++
    (if saveB then [pop .rcx] else []) ++ (if saveS then [pop tmp] else []) ++
    extend w d .rax ++ (if saveA then [pop .rax] else [])

def rmw (op : AtomicRmwOp) (w : IntWidth) (d b : Reg) (off : Int) (s : Reg) : Code :=
  match op with
  | .and => fetchBits .band w d b off s
  | .or => fetchBits .bor w d b off s
  | .xor => fetchBits .bxor w d b off s
  | .xchg | .add | .sub =>
    let r := if d = b then tmp else d
    copy r s ++ (if op = .sub then [.group .neg r] else []) ++
      [.mem (if op = .xchg then .swap else .xadd) w r b off] ++
      (if d = r then result w d else extend w d r)

/-- CMPXCHG consumes the expected value in RAX. Snapshot RAX before
installing it if the address or desired value needs the original RAX.
All moves between CMPXCHG and SETE preserve flags. -/
def cas (w : IntWidth) (d ok b : Reg) (off : Int) (exp des : Reg) : Code :=
  let save := decide (d ≠ .rax ∧ ok ≠ .rax)
  let alias := decide (exp ≠ .rax ∧ (b = .rax ∨ des = .rax))
  let base := if alias && decide (b = .rax) then tmp else b
  let src := if alias && decide (des = .rax) then tmp else des
  let addr := if save && decide (b = .rsp) then off + 8 else off
  (if save then [push .rax] else []) ++ (if alias then [mov tmp .rax] else []) ++
    readReg .rax exp (if save then 8 else 0) ++ [.mem .cas w src base addr] ++
    extend w d .rax ++ set .eq ok ++ (if save then [pop .rax] else [])

/-- A PIE table contains signed 32-bit offsets relative to the table base.
Use the index itself for the loaded offset, restoring it before the jump.
LEA preserves the comparison flags across the entire dispatch. -/
def table (idx : Reg) (targets : List PC) : Scalar :=
  .rel (.lea tmp) (.jmpTable targets) []
    [push idx, .mem .sx .u32 idx tmp 0 (some (idx, .four)),
     .mem .lea .u64 tmp tmp 0 (some (idx, .one)), pop idx, .group .jmp tmp]

/-- Slots are numbered in eight-byte units down from the frame top.
A standalone template uses rbp as the top. In a function the same negative
offset is rebased to the reserved rsp interval, including on aligned frames.
V5 assigns nonoverlapping, naturally aligned ranges for multi-word slots. -/
def spillAddr (frame : Option Nat) (slot size : Nat) : Reg × Int :=
  let below := Int.ofNat (8 * slot + size)
  match frame with
  | none => (.rbp, -below)
  | some n => (.rsp, Int.ofNat n - below)

def supported : Op → IntWidth → Bool
  | .bsr, .u8 | .bsf, .u8 => false
  | .zx, .u32 | .zx, .u64 | .sx, .u64 | .imul, .u8 | .lea, .u8 => false
  | _, _ => true

def indexOK : Index → Bool
  | none => true
  | some (r,_) => decide (r ≠ .rsp)

def regOK : Op → Bool
  | .lea | .xadd | .cas => false
  | _ => true

def shape : Atom → Bool
  | .rr op w .. => supported op w && regOK op
  | .mem op w _ _ _ i => supported op w && indexOK i
  | _ => true

-- NEG sets carry precisely for a nonzero condition. Expand the bit to
-- a mask and use b XOR ((a XOR b) AND mask).
def selectCode (w : IntWidth) : Code :=
  [.group .neg .rax] ++ set .lt .rax ++ [.group .neg .rax, mov tmp .rcx,
    .rr .bxor .u64 tmp .rdx, .rr .band .u64 .rax tmp, .rr .bxor .u64 .rax .rdx] ++
    extend w .rax .rax

def laneCode (op : LaneOp) (w : IntWidth) : Code :=
  let finish := extend w .rax .rax
  match op with
  | .umulhi | .smulhi => mulHigh (decide (op = .smulhi)) w .rax .rcx
  | .andnot => [.group .bnot .rax,.rr .band .u64 .rax .rcx] ++ finish
  | .uaddSat => [.rr .add w .rax .rcx] ++ set .lt tmp ++
    [.group .neg tmp,.rr .bor .u64 .rax tmp] ++ finish
  | .usubSat => [.rr .sub w .rax .rcx] ++ set .ge tmp ++
    [.group .neg tmp,.rr .band .u64 .rax tmp] ++ finish
  | .saddSat | .ssubSat =>
    let k := w.bitWidth - 1
    -- On overflow the sign of the first input selects MAX or MIN.
    [push .rdx,mov tmp .rax,.shiftImm .shr .u64 tmp (UInt8.ofNat k),
     .movabs .rdx (UInt64.ofNat (2^k-1)),.rr .add .u64 tmp .rdx,
     .rr (if op = .saddSat then .add else .sub) w .rax .rcx] ++ set .overflow .rdx ++
    [.group .neg .rdx,.rr .bxor .u64 tmp .rax,.rr .band .u64 tmp .rdx,
     .rr .bxor .u64 .rax tmp,pop .rdx] ++ finish

namespace Spill

-- All offsets are relative to the original frame, above the scratch saves.
def saves : List Reg := [.rax,.rcx,.rdx,.r8,.r9,.r10]

def addr (frame : Option Nat) (slots : List Nat) (w : IntWidth) (i : Nat) : Reg × Int :=
  let off := i * w.byteWidth
  let (base,d) := spillAddr frame (slots[off/8]?.getD 0) 8
  (base,d + Int.ofNat (off%8 + if frame.isSome then 8*saves.length else 0))

def read (frame : Option Nat) (slots : List Nat) (w : IntWidth) (i : Nat) (r : Reg) : Atom :=
  let (b,d) := addr frame slots w i
  load w r b d

def write (frame : Option Nat) (slots : List Nat) (w : IntWidth) (i : Nat) (r : Reg) : Atom :=
  let (b,d) := addr frame slots w i
  .mem .store w r b d

def sign (w : IntWidth) (r : Reg) : Code :=
  if w = .u64 then [] else [.rr .sx w r r]

def clamp (cc : CondCode) (limit : UInt64) : Code :=
  [.movabs .rcx limit,.rr .cmp .u64 .rax .rcx] ++ set cc .rdx ++
  [.group .neg .rdx,.rr .bxor .u64 .rcx .rax,.rr .band .u64 .rcx .rdx,.rr .bxor .u64 .rax .rcx]

def narrow (w : IntWidth) : Option Bool → Code
  | none => []
  | some false => clamp .gt w.prevWidth.mask
  | some true =>
    let k := UInt64.ofNat (2^(w.prevWidth.bitWidth-1))
    sign w .rax ++ clamp .sgt (k-1) ++ clamp .slt (0-k)

-- Shift the multiplicand as a pair and XOR it under the next multiplier bit.
def carryless : Code :=
  let body : Code := [.shiftImm .shr .u64 .rcx 1] ++ set .lt tmp ++
    [.group .neg tmp,mov .rdx tmp,.rr .band .u64 tmp .rax,.rr .band .u64 .rdx .r8,
     .rr .bxor .u64 .r9 tmp,.rr .bxor .u64 .r10 .rdx,mov tmp .rax,
     .shiftImm .shr .u64 tmp 63,.shiftImm .shl .u64 .rax 1,.shiftImm .shl .u64 .r8 1,
     .rr .bor .u64 .r8 tmp,.imm .sub .rsi 1]
  [push .rsi,.movabs .rsi 64,.movabs .r8 0,.movabs .r9 0,.movabs .r10 0] ++ body ++
    [.jne (UInt8.ofNat (256-((emit body).length+2))),pop .rsi]

def body (frame : Option Nat) (op : SimdOp) (src : List (List Nat)) (dst : List Nat) : Code :=
  let x := read frame (src[0]?.getD [])
  let y := read frame (src[1]?.getD [])
  let z := read frame (src[2]?.getD [])
  let out := write frame dst
  let sh := op.inputShape
  let n := sh.laneCount
  match op with
  | .bitcast .. => (List.range dst.length).flatMap fun i => [x .u64 i .rax,out .u64 i .rax]
  | .alignr _ j => (List.range n).flatMap fun i =>
    [if i+j < n then x .u8 (i+j) .rax else y .u8 (i+j-n) .rax,out .u8 i .rax]
  | .permute .. => (List.range n).flatMap fun i =>
    [y .u8 i .rcx,.movabs .rax 0] ++ (List.range n).flatMap (fun j =>
      [.imm .cmp .rcx (Int.ofNat j)] ++ set .eq tmp ++ [.group .neg tmp,x .u8 j .rdx,
        .rr .band .u64 .rdx tmp,.rr .bor .u64 .rax .rdx]) ++ [out .u8 i .rax]
  | .clmul _ imm => (List.range (n/2)).flatMap fun i =>
    [x .u64 (2*i+imm%2) .rax,y .u64 (2*i+(imm/16)%2) .rcx] ++ carryless ++
    [out .u64 (2*i) .r9,out .u64 (2*i+1) .r10]
  | .bitmask .. =>
    [.movabs .rax 0] ++ (List.range n).reverse.flatMap (fun i =>
      [x sh.lane i .rcx,.shiftImm .shr .u64 .rcx (UInt8.ofNat (sh.laneBits-1)),
       .shiftImm .shl .u64 .rax 1,.rr .bor .u64 .rax .rcx]) ++ [out .u64 0 .rax]
  | .widen _ w signed hi => (List.range (n/2)).flatMap fun i =>
    [x w (if hi then i+n/2 else i) .rax] ++ (if signed then sign w .rax else []) ++
    [out w.nextWidth i .rax]
  | .narrow _ w sat => (List.range (2*n)).flatMap fun i =>
    [if i < n then x w i .rax else y w (i-n) .rax] ++ narrow w sat ++ [out w.prevWidth i .rax]
  | .dot4 _ signed => (List.range (n/4)).flatMap fun i =>
    [.movabs .rax 0] ++ (List.range 4).flatMap (fun j =>
      [x .u8 (4*i+j) .rcx,y .u8 (4*i+j) .rdx] ++ (if signed then sign .u8 .rdx else []) ++
      [.rr .imul .u64 .rcx .rdx,.rr .add .u64 .rax .rcx]) ++ [out .u32 i .rax]
  | .select .. => (List.range dst.length).flatMap fun i =>
    [x .u64 i .rax,y .u64 i .rcx,z .u64 i .rdx,.rr .bxor .u64 .rcx .rdx,
     .rr .band .u64 .rax .rcx,.rr .bxor .u64 .rax .rdx,out .u64 i .rax]
  | _ => []

def code (frame : Option Nat) (op : SimdOp) (src : List (List Nat)) (dst : List Nat) : Code :=
  saves.map push ++ body frame op src dst ++ saves.reverse.map pop

end Spill

def plain (code : Code) := CanonInstr.scalar (.plain code)

def lower (frame : Option Nat) : PhysInstr → CanonInstr
  | .movImm d v => plain [.movabs d v]
  | .movReg d s => plain [mov d s]
  | .leaRipStatic d id off => .scalar (.rel (.lea d) (.static id off))
  | .leaRipFn d f => .scalar (.rel (.lea d) (.func f))
  | .leaDisp d b off => plain [.mem .lea .u64 d b off]
  | .leaSib d b x scale off =>
    let sc := match scale with | 2 => Scale.two | 4 => .four | 8 => .eight | _ => .one
    plain [.mem .lea .u64 d b off (some (x, sc))]
  | .loadMem w d b off | .atomicLoad w _ d b off => plain [load w d b off]
  | .storeMem w b off s => plain [.mem .store w s b off]
  | .loadPrivateSpill slot d =>
    let (b, off) := spillAddr frame slot 8
    plain [load .u64 d b off]
  | .storePrivateSpill slot s =>
    let (b, off) := spillAddr frame slot 8
    plain [.mem .store .u64 s b off]
  | .movXmm w d s => .vector (.mov w d s)
  | .loadVec w d b off => .vector (.load w d b off)
  | .storeVec w b off s => .vector (.store w s b off)
  | .loadPrivateVec w slot d =>
    let (b, off) := spillAddr frame slot w.byteSize
    .vector (.load w d b off)
  | .storePrivateVec w slot s =>
    let (b, off) := spillAddr frame slot w.byteSize
    .vector (.store w s b off)
  | .alu op w d s => plain (alu op w d s)
  | .lane op w => plain (laneCode op w)
  | .select w => plain (selectCode w)
  | .spillSimd op src dst => plain (Spill.code frame op src dst)
  | .unop op d s => plain (unary op d s)
  | .divNz rem signed d n den => plain (divide rem signed d n den)
  | .cmpReg a b => plain [.rr .cmp .u64 a b]
  | .cmpImm a v => plain (if fits32 v then [.imm .cmp a v] else
      [.movabs tmp (addDisp 0 v), .rr .cmp .u64 a tmp])
  | .testReg a b => plain [.rr .test .u64 a b]
  | .jmp pc => .scalar (.rel .jmp (.pc pc))
  | .jcc cc pc => .scalar (.rel (.jcc cc) (.pc pc))
  | .jmpTable idx targets => .scalar (table idx targets)
  | .callDirect f => .scalar (.rel .call (.func f))
  | .callIndirect r => plain [.group .call r]
  | .callExtern id name => .scalar (.rel .call (.extern id name))
  | .tailJmpDirect f => .scalar (.rel .jmp (.func f))
  | .tailJmpIndirect r => plain [.group .jmp r]
  | .ret => plain [.ret] | .trap => plain [.trap]
  | .enterFrame n a => plain (enter n a)
  | .leaveFrame n a => plain (leave n a)
  | .pushReg r => plain [push r] | .popReg r => plain [pop r]
  | .subRsp n => plain [.imm .sub .rsp (Int.ofNat n)]
  | .addRsp n => plain [.imm .add .rsp (Int.ofNat n)]
  | .fence kind scope => plain (fence kind scope)
  | .compilerFence => plain []
  | .globalBarrier => .scalar (.rel .call (.runtime "rt_global_barrier"))
  | .atomicStore w ord b off s =>
    plain (if ord = .seqCst then scStore w b off s else [.mem .store w s b off])
  | .atomicRmw op w _ d b off s => plain (rmw op w d b off s)
  | .atomicCas w _ d ok b off exp des => plain (cas w d ok b off exp des)
  | .atomicCas128 _ ok b off => plain (.cas128 b off :: set .eq ok)
  | .cpuRelax => plain [.pause]
  | .ioEmit s => .scalar (.rel .call (.runtime "rt_io_emit") (copy .rdi s))
  | .mmioLoad w d addr => plain [load w d addr 0]
  | .mmioStore w addr val => plain [.mem .store w val addr 0]

def isScalar : PhysInstr → Bool
  | .movXmm .. | .loadVec .. | .storeVec .. | .loadPrivateVec .. | .storePrivateVec .. => false
  | _ => true

/-- Check the actual displacements after accounting for stack saves. -/
def fieldsFit : Code → Bool
  | [] => true
  | .mem _ _ _ _ d _ :: rest | .cas128 _ d :: rest | .imm _ _ d :: rest =>
    fits32 d && fieldsFit rest
  | _ :: rest => fieldsFit rest

def CanonInstr.fieldsFit : CanonInstr → Bool
  | .scalar (.plain body) => X86.fieldsFit body
  | .scalar (.rel _ _ pre post) => X86.fieldsFit pre && X86.fieldsFit post
  | .vector (.mov ..) => true
  | .vector (.load _ _ _ d) | .vector (.store _ _ _ d) => fits32 d

def spillFits (frame : Option Nat) (slot size : Nat) : Bool :=
  match frame with
  | none => true
  | some n => decide (8 * slot + size ≤ n) && (n - (8 * slot + size)) % size == 0

def Spill.valid (frame : Option Nat) (op : SimdOp) (src : List (List Nat)) (dst : List Nat) : Bool :=
  let n := op.inputShape.byteSize / 8
  let arity := match op with
    | .bitcast .. | .widen .. | .bitmask .. => 1
    | .permute .. | .alignr .. | .clmul .. | .narrow .. | .dot4 .. => 2
    | .select .. => 3
    | _ => 0
  let sizes := match op with
    | .bitcast a b => decide (a.width = b.width)
    | .alignr w i => decide (0 < i ∧ i < w.byteSize)
    | .widen _ l .. => l != .u64
    | .narrow _ l .. => l != .u8
    | _ => true
  let out := match op with | .bitmask .. => 1 | _ => n
  sizes && arity != 0 && src.length == arity && src.all (fun xs => xs.length == n) &&
    dst.length == out && decide dst.Nodup && dst.all (fun i => !src.flatten.contains i) &&
    (dst ++ src.flatten).all (fun i => spillFits frame i 8)

/-- Reject unencodable operand combinations before producing any bytes.
The allocator reserves r11. rsp cannot be an ordinary result during an
atomic expansion with outstanding stack saves. -/
def valid (frame : Option Nat) : PhysInstr → Bool
  | .select w => (selectCode w).all shape
  | .lane op w => (laneCode op w).all shape
  | .spillSimd op src dst => Spill.valid frame op src dst && (Spill.code frame op src dst).all shape
  | .leaSib _ _ idx scale _ =>
    decide (idx ≠ .rsp) && (scale == 1 || scale == 2 || scale == 4 || scale == 8)
  | .enterFrame _ a | .leaveFrame _ a =>
    decide (a ≤ 16) || (a &&& (a - 1)) == 0
  | .loadPrivateSpill slot _ | .storePrivateSpill slot _ => spillFits frame slot 8
  | .loadPrivateVec w slot _ | .storePrivateVec w slot _ => spillFits frame slot w.byteSize
  | .cmpImm r v => fits32 v || decide (r ≠ tmp)
  | .jmpTable idx _ => decide (idx ≠ tmp ∧ idx ≠ .rsp)
  | .atomicLoad _ ord .. => ord.validLoad
  | .atomicStore _ ord b _ s => ord.validStore && decide (ord ≠ .seqCst ∨ b ≠ tmp ∨ s ≠ .rsp)
  | .atomicRmw op _ _ d b _ s =>
    decide (d ≠ .rsp) && match op with
    | .and | .or | .xor => decide (b ≠ tmp ∧ s ≠ .rsp)
    | _ => decide (b ≠ tmp ∨ d ≠ b)
  | .atomicCas _ _ d ok b _ exp des =>
    decide (d ≠ ok ∧ d ≠ .rsp ∧ ok ≠ .rsp ∧ des ≠ .rsp) &&
    decide (exp = .rax ∨ (b ≠ .rax ∧ des ≠ .rax) ∨ (b ≠ tmp ∧ des ≠ tmp ∧ exp ≠ tmp))
  | .atomicCas128 _ ok .. => decide (ok ≠ .rax ∧ ok ≠ .rdx)
  | _ => true

def encodeAt (frame : Option Nat) (i : PhysInstr) : Except String EncodedChunk :=
  if valid frame i then
    let c := lower frame i
    if c.fieldsFit then .ok c.chunk else .error "x86 displacement or immediate exceeds signed 32 bits"
  else .error "invalid x86 operands or spill layout"

end X86

/-- All branch targets already carry their function id. Standalone private
spills assume rbp denotes the frame top. Use encodeFunc for placed spills. -/
def encodeInstr (_fid : FuncId) (i : PhysInstr) : Except String EncodedChunk :=
  X86.encodeAt none i

def Fixup.rebase (base : Nat) (f : Fixup) : Fixup := { f with off := base + f.off }

private def prependFixups (base : Nat) (acc : List Fixup) : List Fixup → List Fixup
  | [] => acc
  | x :: xs => prependFixups base (x.rebase base :: acc) xs

private def encodeLoop (fid : FuncId) (frame idx off : Nat) (pcs : List (PC × Nat))
    (bytes : List UInt8) (fixups : List Fixup) :
    List PhysInstr → Except String (List (PC × Nat) × EncodedChunk)
  | [] => .ok (pcs.reverse, ⟨bytes.reverse, fixups.reverse⟩)
  | i :: rest =>
    match X86.encodeAt (some frame) i with
    | .error msg => .error msg
    | .ok chunk =>
      encodeLoop fid frame (idx + 1) (off + chunk.bytes.length) (((fid, idx), off) :: pcs)
        (chunk.bytes.reverseAux bytes) (prependFixups off fixups chunk.fixups) rest

/-- Record every logical PC, including consecutive barriers with equal offsets.
Offsets in both lists are relative to the start of this function. -/
def encodeFunc (f : PhysFunc) : Except String (List (PC × Nat) × EncodedChunk) :=
  encodeLoop f.id f.frameBytes 0 0 [] [] [] f.instrs

theorem encode_system_fence_empty (fid : FuncId) (i : PhysInstr)
    (h : i.zeroByteFence = true) : encodeInstr fid i = .ok ⟨[], []⟩ := by
  cases i <;> try contradiction
  · rename_i kind scope
    cases kind <;> cases scope <;> first | rfl | contradiction
  · rfl

/-- The actual expansion of every scalar instruction factors through an
instruction set with no vector registers or vector opcodes. -/
theorem no_xmm_in_scalar_encode (frame : Option Nat) (i : PhysInstr) (h : X86.isScalar i = true) :
    ∃ code : X86.Scalar, X86.lower frame i = .scalar code := by
  cases i <;> first | contradiction | exact ⟨_, rfl⟩

theorem relative_fixup (head tail : X86.Bytes) (t : RelocTarget) :
    (X86.relative head t tail).fixups = [⟨head.length, t, -4⟩] ∧
    (X86.relative head t tail).bytes.length = head.length + 4 + tail.length := by
  refine ⟨rfl, ?_⟩
  simp only [X86.relative, List.length_append]
  rfl

theorem rebase_fixup (base : Nat) (f : Fixup) :
    f.rebase base = ⟨base + f.off, f.target, f.addend⟩ := rfl

theorem rebase_fixup_compose (textBase funcBase : Nat) (f : Fixup) :
    (f.rebase funcBase).rebase textBase = f.rebase (textBase + funcBase) := by
  unfold Fixup.rebase
  rw [Nat.add_assoc]

theorem encode_fixup_bounds (fid : FuncId) (i : PhysInstr) (c : EncodedChunk)
    (h : encodeInstr fid i = .ok c) :
    c.fixups = [] ∨ ∃ off t, c.fixups = [⟨off, t, -4⟩] ∧ off + 4 ≤ c.bytes.length := by
  unfold encodeInstr X86.encodeAt at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      cases X86.lower none i with
      | vector _ => exact .inl rfl
      | scalar s =>
        cases s with
        | plain _ => exact .inl rfl
        | rel op t pre post =>
          let head := X86.emit pre ++ op.bytes
          refine .inr ⟨head.length, t, rfl, ?_⟩
          change head.length + 4 ≤ (X86.relative head t (X86.emit post)).bytes.length
          rw [(relative_fixup _ _ _).2]
          exact Nat.le_add_right _ _
    · contradiction
  · contradiction

end LambekBackend
