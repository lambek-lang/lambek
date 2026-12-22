import LambekBackend.DecodeAArch64
import LambekBackend.Native.ArchTarget

/-! AArch64 Advanced SIMD, polynomial multiply, DotProd and scalar select.
A word has one representative. Bounds are erased and aliases expand before
encoding. Sizes on widening and narrowing instructions name the narrow end. -/
namespace LambekBackend
open LambekSpec A64

inductive VecElem where
  | b | h | s | d
deriving DecidableEq, Repr

namespace VecElem

def code : VecElem → Nat
  | .b => 0 | .h => 1 | .s => 2 | .d => 3

def bits : VecElem → Nat
  | .b => 8 | .h => 16 | .s => 32 | .d => 64

def lanes (sz : VecElem) := 128 / sz.bits

end VecElem

/-- Element width selected by N:imms. Width one marks a reserved encoding. -/
def logicalWidth (imm13 : Nat) : Nat :=
  let s := imm13 % 64
  if imm13 ≥ 4096 then 64 else if s < 32 then 32 else if s < 48 then 16
  else if s < 56 then 8 else if s < 60 then 4 else if s < 62 then 2 else 1

/-- Only use canonical rotations. The run of ones cannot fill the element. -/
def validLogical (imm13 : Nat) : Bool :=
  let w := logicalWidth imm13
  imm13 / 64 % 64 < w && imm13 % w + 1 < w

inductive VecA64Instr where
  /-- Register offset with option=011, S=1. The S=0 forms are A64Instr.ldrReg/strReg. -/
  | ldrRegScaled (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (rm : A64ValReg)
  | strRegScaled (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (rm : A64ValReg)
  | ldrQRegScaled (rt : A64Vec) (rn : A64BaseReg) (rm : A64Reg)
  | strQRegScaled (rt : A64Vec) (rn : A64BaseReg) (rm : A64Reg)
  /-- ANDS XZR, Xn, #mask. The operand is the concatenation N:immr:imms. -/
  | tstImm (rn : A64Reg) (imm13 : Nat) (h : imm13 < 8192 ∧ validLogical imm13 := by decide)
  | ldrswReg (rt : A64Reg) (rn : A64BaseReg) (rm : A64Reg)
  /-- Displacement in instruction words. Bit 5 of the index selects W or X. -/
  | tbz (nz : Bool) (bit : Nat) (rt : A64Reg) (simm14 : Int)
      (hb : bit < 64 := by decide) (hs : fits 8192 simm14 := by decide)
  /-- Signed offsets count 16-byte units. LDP requires distinct destinations. -/
  | ldpQ (rt rt2 : A64Vec) (rn : A64BaseReg) (simm7 : Int)
      (hs : fits 64 simm7 := by decide) (hd : rt ≠ rt2 := by decide)
  | stpQ (rt rt2 : A64Vec) (rn : A64BaseReg) (simm7 : Int) (hs : fits 64 simm7 := by decide)
  | csel (w : A64Width) (cond : A64Cond) (rd rn rm : A64ValReg)
  | ldrQImm (rt : A64Vec) (rn : A64BaseReg) (imm12 : Nat) (h : imm12 < 4096 := by decide)
  | strQImm (rt : A64Vec) (rn : A64BaseReg) (imm12 : Nat) (h : imm12 < 4096 := by decide)
  | ldurQ (rt : A64Vec) (rn : A64BaseReg) (simm9 : Int) (h : fits 256 simm9 := by decide)
  | sturQ (rt : A64Vec) (rn : A64BaseReg) (simm9 : Int) (h : fits 256 simm9 := by decide)
  | ldrQReg (rt : A64Vec) (rn : A64BaseReg) (rm : A64Reg)
  | strQReg (rt : A64Vec) (rn : A64BaseReg) (rm : A64Reg)
  | dupGpr (sz : VecElem) (vd : A64Vec) (rn : A64ValReg)
  | umov (sz : VecElem) (rd : A64Reg) (vn : A64Vec) (idx : Nat) (h : idx < sz.lanes := by decide)
  | insGpr (sz : VecElem) (vd : A64Vec) (idx : Nat) (rn : A64ValReg) (h : idx < sz.lanes := by decide)
  | and (vd vn vm : A64Vec)
  | bic (vd vn vm : A64Vec)
  | orr (vd vn vm : A64Vec)
  | eor (vd vn vm : A64Vec)
  | bsl (vd vn vm : A64Vec)
  | add (sz : VecElem) (vd vn vm : A64Vec)
  | sub (sz : VecElem) (vd vn vm : A64Vec)
  | uqadd (sz : VecElem) (vd vn vm : A64Vec)
  | uqsub (sz : VecElem) (vd vn vm : A64Vec)
  | sqadd (sz : VecElem) (vd vn vm : A64Vec)
  | sqsub (sz : VecElem) (vd vn vm : A64Vec)
  | cmeq (sz : VecElem) (vd vn vm : A64Vec)
  | cmhi (sz : VecElem) (vd vn vm : A64Vec)
  | cmgt (sz : VecElem) (vd vn vm : A64Vec)
  | addp (sz : VecElem) (vd vn vm : A64Vec)
  /-- DotProd accumulates four byte products per 32-bit lane. Both inputs
  have the same signedness. The accumulator is read before it is written. -/
  | udot (vd vn vm : A64Vec)
  | sdot (vd vn vm : A64Vec)
  | ushl (sz : VecElem) (vd vn vm : A64Vec)
  | sshl (sz : VecElem) (vd vn vm : A64Vec)
  | mul (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | umin (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | umax (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | smin (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | smax (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | umull (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | umull2 (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | smull (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | smull2 (sz : VecElem) (vd vn vm : A64Vec) (h : sz ≠ .d := by decide)
  | uxtl (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | uxtl2 (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | sxtl (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | sxtl2 (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | xtn (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | xtn2 (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | uqxtn (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | uqxtn2 (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | sqxtn (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | sqxtn2 (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | uaddlp (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | saddlp (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | addv (sz : VecElem) (vd vn : A64Vec) (h : sz ≠ .d := by decide)
  | shlImm (sz : VecElem) (vd vn : A64Vec) (i : Nat) (h : i < sz.bits := by decide)
  | ushrImm (sz : VecElem) (vd vn : A64Vec) (i : Nat) (h : 0 < i ∧ i ≤ sz.bits := by decide)
  | sshrImm (sz : VecElem) (vd vn : A64Vec) (i : Nat) (h : 0 < i ∧ i ≤ sz.bits := by decide)
  | cnt (vd vn : A64Vec)
  | tbl1 (vd vn vm : A64Vec)
  | ext (vd vn vm : A64Vec) (imm4 : Nat) (h : imm4 < 16 := by decide)
  | pmull (vd vn vm : A64Vec)
  | pmull2 (vd vn vm : A64Vec)
deriving DecidableEq, Repr

/-- MOV is the diagonal of ORR in the two source operands. -/
def VecA64Instr.movVec (vd vn : A64Vec) : VecA64Instr := .orr vd vn vn

namespace VecA64

/-- Recognize a repeated, rotated nonempty run of ones in a 64-bit mask.
Each element has exactly one rising edge, at bit (-immr) mod width. -/
def tstMask? (rn : A64Reg) (mask : Nat) : Option VecA64Instr := do
  if mask == 0 || mask ≥ 2^64 - 1 then failure
  let some w := [2,4,8,16,32,64].find? (fun w => mask >>> w == mask % (2^(64-w))) | none
  let modulus := 2^w
  let x := mask % modulus
  let prev := (2*x) % modulus + x / (modulus / 2)
  let start := Nat.log2 (x &&& (x ^^^ prev))
  let run := x >>> start ||| (x <<< (w - start)) % modulus
  if run &&& (run + 1) != 0 then failure
  let s := (128 - 2*w) % 64 + (Nat.log2 (run + 1) - 1)
  let imm := pack 4096 (if w == 64 then 1 else 0) (pack 64 ((w - start) % w) s)
  if h : imm < 8192 ∧ validLogical imm then some (.tstImm rn imm h) else none

-- [31:24] class | [23:10] payload | Rn | Rd
private def word (top p n d : Nat) := pack 1024 (pack 16384 top p) (regs n d)

-- [23:22] size | [21] fixed bit | [20:16] Rm or immediate | [15:10] opcode
private def fields (size k m op : Nat) :=
  pack 2048 (pack 2 size k) (pack 64 m op)

-- Unary operations reuse Rm for a fixed opcode extension.
private def aluFields (top size m op : Nat) (d n : A64Vec) :=
  word top (fields size 1 m op) n.encoding d.encoding

private def alu (top size op : Nat) (d n m : A64Vec) :=
  aluFields top size m.encoding op d n

private def shift (top imm op : Nat) (d n : A64Vec) :=
  word top (pack 64 imm op) n.encoding d.encoding

-- imm5 = index : 1 : size-many zero bits
private def lane (sz : VecElem) (i : Nat) : Nat :=
  let b := pack 2 i 1
  let h := pack 2 b 0
  let s := pack 2 h 0
  match sz with
  | .b => b | .h => h | .s => s | .d => pack 2 s 0

private def umovTop : VecElem → Nat
  | .d => 0x4e
  | _ => 0x0e

private def testTop (nz : Bool) (hi : Nat) : Nat :=
  if hi = 0 then (if nz then 0x37 else 0x36) else (if nz then 0xb7 else 0xb6)

private def memTop : A64MemSize → Nat
  | .b8 => 0x38 | .h16 => 0x78 | .w32 => 0xb8 | .x64 => 0xf8

private def raw : VecA64Instr → Nat
  | .ldrRegScaled s t n m => word (memTop s) (pack 2048 3 (pack 64 m.encoding 30)) n.encoding t.encoding
  | .strRegScaled s t n m => word (memTop s) (pack 2048 1 (pack 64 m.encoding 30)) n.encoding t.encoding
  | .ldrQRegScaled t n m => word 0x3c (pack 2048 7 (pack 64 m.encoding 30)) n.encoding t.encoding
  | .strQRegScaled t n m => word 0x3c (pack 2048 5 (pack 64 m.encoding 30)) n.encoding t.encoding
  | .tstImm n imm _ => word 0xf2 (pack 8192 0 imm) n.encoding 31
  -- option=011, S=1 selects Xm, LSL #2.
  | .ldrswReg t n m => word 0xb8 (pack 2048 5 (pack 64 m.encoding 30)) n.encoding t.encoding
  | .tbz nz b t i _ _ =>
    let u := signedBits 8192 i
    word (testTop nz (b / 32)) (pack 512 (b % 32) (u / 32)) (u % 32) t.encoding
  | .ldpQ t t2 n i _ _ =>
    word 0xad (pack 4096 1 (pack 32 (signedBits 64 i) t2.encoding)) n.encoding t.encoding
  | .stpQ t t2 n i _ =>
    word 0xad (pack 4096 0 (pack 32 (signedBits 64 i) t2.encoding)) n.encoding t.encoding
  | .csel w c d n m =>
    word (match w with | .w64 => 0x9a | .w32 => 0x1a) (fields 2 0 m.encoding (pack 4 c.encoding 0))
      n.encoding d.encoding
  | .ldrQImm t n i _ => word 0x3d (pack 4096 3 i) n.encoding t.encoding
  | .strQImm t n i _ => word 0x3d (pack 4096 2 i) n.encoding t.encoding
  | .ldurQ t n i _ => word 0x3c (pack 2048 6 (pack 4 (signedBits 256 i) 0)) n.encoding t.encoding
  | .sturQ t n i _ => word 0x3c (pack 2048 4 (pack 4 (signedBits 256 i) 0)) n.encoding t.encoding
  | .ldrQReg t n m => word 0x3c (pack 2048 7 (pack 64 m.encoding 26)) n.encoding t.encoding
  | .strQReg t n m => word 0x3c (pack 2048 5 (pack 64 m.encoding 26)) n.encoding t.encoding
  | .dupGpr sz d n => word 0x4e (fields 0 0 (lane sz 0) 3) n.encoding d.encoding
  | .umov sz d n i _ =>
    word (umovTop sz) (fields 0 0 (lane sz i) 15) n.encoding d.encoding
  | .insGpr sz d i n _ => word 0x4e (fields 0 0 (lane sz i) 7) n.encoding d.encoding
  | .and d n m => alu 0x4e 0 7 d n m
  | .bic d n m => alu 0x4e 1 7 d n m
  | .orr d n m => alu 0x4e 2 7 d n m
  | .eor d n m => alu 0x6e 0 7 d n m
  | .bsl d n m => alu 0x6e 1 7 d n m
  | .add sz d n m => alu 0x4e sz.code 33 d n m
  | .sub sz d n m => alu 0x6e sz.code 33 d n m
  | .uqadd sz d n m => alu 0x6e sz.code 3 d n m
  | .uqsub sz d n m => alu 0x6e sz.code 11 d n m
  | .sqadd sz d n m => alu 0x4e sz.code 3 d n m
  | .sqsub sz d n m => alu 0x4e sz.code 11 d n m
  | .cmeq sz d n m => alu 0x6e sz.code 35 d n m
  | .cmhi sz d n m => alu 0x6e sz.code 13 d n m
  | .cmgt sz d n m => alu 0x4e sz.code 13 d n m
  | .addp sz d n m => alu 0x4e sz.code 47 d n m
  | .udot d n m => word 0x6e (fields 2 0 m.encoding 37) n.encoding d.encoding
  | .sdot d n m => word 0x4e (fields 2 0 m.encoding 37) n.encoding d.encoding
  | .ushl sz d n m => alu 0x6e sz.code 17 d n m
  | .sshl sz d n m => alu 0x4e sz.code 17 d n m
  | .mul sz d n m _ => alu 0x4e sz.code 39 d n m
  | .umin sz d n m _ => alu 0x6e sz.code 27 d n m
  | .umax sz d n m _ => alu 0x6e sz.code 25 d n m
  | .smin sz d n m _ => alu 0x4e sz.code 27 d n m
  | .smax sz d n m _ => alu 0x4e sz.code 25 d n m
  | .umull sz d n m _ => alu 0x2e sz.code 48 d n m
  | .umull2 sz d n m _ => alu 0x6e sz.code 48 d n m
  | .smull sz d n m _ => alu 0x0e sz.code 48 d n m
  | .smull2 sz d n m _ => alu 0x4e sz.code 48 d n m
  | .uxtl sz d n _ => shift 0x2f sz.bits 41 d n
  | .uxtl2 sz d n _ => shift 0x6f sz.bits 41 d n
  | .sxtl sz d n _ => shift 0x0f sz.bits 41 d n
  | .sxtl2 sz d n _ => shift 0x4f sz.bits 41 d n
  | .xtn sz d n _ => aluFields 0x0e sz.code 1 10 d n
  | .xtn2 sz d n _ => aluFields 0x4e sz.code 1 10 d n
  | .uqxtn sz d n _ => aluFields 0x2e sz.code 1 18 d n
  | .uqxtn2 sz d n _ => aluFields 0x6e sz.code 1 18 d n
  | .sqxtn sz d n _ => aluFields 0x0e sz.code 1 18 d n
  | .sqxtn2 sz d n _ => aluFields 0x4e sz.code 1 18 d n
  | .uaddlp sz d n _ => aluFields 0x6e sz.code 0 10 d n
  | .saddlp sz d n _ => aluFields 0x4e sz.code 0 10 d n
  | .addv sz d n _ => aluFields 0x4e sz.code 17 46 d n
  | .shlImm sz d n i _ => shift 0x4f (sz.bits + i) 21 d n
  | .ushrImm sz d n i _ => shift 0x6f (sz.bits + (sz.bits - i)) 1 d n
  | .sshrImm sz d n i _ => shift 0x4f (sz.bits + (sz.bits - i)) 1 d n
  | .cnt d n => aluFields 0x4e 0 0 22 d n
  | .tbl1 d n m => word 0x4e (fields 0 0 m.encoding 0) n.encoding d.encoding
  | .ext d n m i _ => word 0x6e (fields 0 0 m.encoding (pack 2 i 0)) n.encoding d.encoding
  | .pmull d n m => alu 0x0e 3 56 d n m
  | .pmull2 d n m => alu 0x4e 3 56 d n m

end VecA64
open VecA64

def encodeVecA64 (i : VecA64Instr) : UInt32 := UInt32.ofNat (raw i)

def encodeVecA64Bytes (i : VecA64Instr) : List UInt8 := encodeBytesNat 4 (encodeVecA64 i).toNat

namespace VecA64

private def vec (x : Nat) := (A64Vec.ofEncoding x).getD .v0
private def gp (x : Nat) := (A64Reg.ofEncoding x).getD .x0
private def val (x : Nat) := (A64ValReg.ofEncoding x).getD .xzr
private def base (x : Nat) := (A64BaseReg.ofEncoding x).getD .sp
private def cond (x : Nat) := (A64Cond.ofEncoding x).getD .nv

private def elem : Nat → VecElem
  | 0 => .b | 1 => .h | 2 => .s | _ => .d

private def readLane (x : Nat) : VecElem × Nat :=
  if x % 2 = 1 then (.b, x / 2)
  else if x / 2 % 2 = 1 then (.h, x / 2 / 2)
  else if x / 2 / 2 % 2 = 1 then (.s, x / 2 / 2 / 2)
  else (.d, x / 2 / 2 / 2 / 2)

private def copyOrPermute (top m op n d : Nat) : Option VecA64Instr :=
  if top = 0x6e then
    if h : op / 2 < 16 then some (.ext (vec d) (vec n) (vec m) (op / 2) h) else none
  else
    let (sz, i) := readLane m
    match op with
    | 0 => some (.tbl1 (vec d) (vec n) (vec m))
    | 3 => some (.dupGpr sz (vec d) (val n))
    | 7 => if h : i < sz.lanes then some (.insGpr sz (vec d) i (val n) h) else none
    | 15 => if h : i < sz.lanes then some (.umov sz (gp d) (vec n) i h) else none
    | _ => none

private def narrowOp (top op : Nat) (sz : VecElem) (m n d : A64Vec) (h : sz ≠ .d) :
    Option VecA64Instr :=
  match op, top with
  | 39, 0x4e => some (.mul sz d n m h)
  | 27, 0x6e => some (.umin sz d n m h)
  | 25, 0x6e => some (.umax sz d n m h)
  | 27, 0x4e => some (.smin sz d n m h)
  | 25, 0x4e => some (.smax sz d n m h)
  | 48, 0x2e => some (.umull sz d n m h)
  | 48, 0x6e => some (.umull2 sz d n m h)
  | 48, 0x0e => some (.smull sz d n m h)
  | 48, 0x4e => some (.smull2 sz d n m h)
  | 10, 0x0e => some (.xtn sz d n h)
  | 10, 0x4e => if m = .v1 then some (.xtn2 sz d n h) else some (.saddlp sz d n h)
  | 10, 0x6e => some (.uaddlp sz d n h)
  | 18, 0x2e => some (.uqxtn sz d n h)
  | 18, 0x6e => some (.uqxtn2 sz d n h)
  | 18, 0x0e => some (.sqxtn sz d n h)
  | 18, 0x4e => some (.sqxtn2 sz d n h)
  | 46, 0x4e => some (.addv sz d n h)
  | _, _ => none

private def restricted (top op : Nat) (sz : VecElem) (m n d : A64Vec) : Option VecA64Instr :=
  if h : sz ≠ .d then narrowOp top op sz m n d h else none

private def readAlu (top op : Nat) (sz : VecElem) (m n d : A64Vec) : Option VecA64Instr :=
  match op, top with
  | 7, 0x4e =>
    match sz with
    | .b => some (.and d n m)
    | .h => some (.bic d n m)
    | _ => some (.orr d n m)
  | 7, 0x6e => if sz = .b then some (.eor d n m) else some (.bsl d n m)
  | 33, 0x4e => some (.add sz d n m)
  | 33, 0x6e => some (.sub sz d n m)
  | 3, 0x6e => some (.uqadd sz d n m)
  | 11, 0x6e => some (.uqsub sz d n m)
  | 3, 0x4e => some (.sqadd sz d n m)
  | 11, 0x4e => some (.sqsub sz d n m)
  | 35, 0x6e => some (.cmeq sz d n m)
  | 13, 0x6e => some (.cmhi sz d n m)
  | 13, 0x4e => some (.cmgt sz d n m)
  | 47, 0x4e => some (.addp sz d n m)
  | 17, 0x6e => some (.ushl sz d n m)
  | 17, 0x4e => some (.sshl sz d n m)
  | 22, 0x4e => some (.cnt d n)
  | 56, 0x0e => some (.pmull d n m)
  | 56, 0x4e => some (.pmull2 d n m)
  | _, _ => restricted top op sz m n d

-- The leading one of immh:immb marks the element width.
private def shiftSize (x : Nat) : VecElem :=
  if x < 16 then .b else if x < 32 then .h else if x < 64 then .s else .d

private def readShift (top x op : Nat) (n d : A64Vec) : Option VecA64Instr :=
  let sz := shiftSize x
  let offset := x - sz.bits
  match op with
  | 21 => if h : offset < sz.bits then some (.shlImm sz d n offset h) else none
  | 1 =>
    let i := sz.bits - offset
    if h : 0 < i ∧ i ≤ sz.bits then
      if top = 0x6f then some (.ushrImm sz d n i h) else some (.sshrImm sz d n i h)
    else none
  | 41 =>
    if h : sz ≠ .d then
      match top with
      | 0x2f => some (.uxtl sz d n h)
      | 0x6f => some (.uxtl2 sz d n h)
      | 0x0f => some (.sxtl sz d n h)
      | _ => some (.sxtl2 sz d n h)
    else none
  | _ => none

private def readNeon (top p n d : Nat) : Option VecA64Instr :=
  let mode := p / 2048
  let m := p % 2048 / 64
  let op := p % 2048 % 64
  if mode % 2 = 0 then
    if mode = 4 then
      match top,op with
      | 0x6e,37 => some (.udot (vec d) (vec n) (vec m))
      | 0x4e,37 => some (.sdot (vec d) (vec n) (vec m))
      | _,_ => none
    else copyOrPermute top m op n d
  else readAlu top op (elem (mode / 2)) (vec m) (vec n) (vec d)

private def readShiftFields (top p n d : Nat) : Option VecA64Instr :=
  readShift top (p / 64) (p % 64) (vec n) (vec d)

private def readTest (nz : Bool) (hi p n d : Nat) : Option VecA64Instr :=
  let b := pack 32 hi (p / 512)
  let i := signed 8192 (pack 32 (p % 512) n)
  if h : b < 64 ∧ fits 8192 i then some (.tbz nz b (gp d) i h.1 h.2) else none

private def readPair (p n d : Nat) : Option VecA64Instr :=
  let i := signed 64 (p % 4096 / 32)
  let t2 := vec (p % 4096 % 32)
  if h : fits 64 i then
    if p / 4096 = 1 then
      if hd : vec d ≠ t2 then some (.ldpQ (vec d) t2 (base n) i h hd) else none
    else some (.stpQ (vec d) t2 (base n) i h)
  else none

private def readFields (top p n d : Nat) : Option VecA64Instr :=
  let mode := p / 2048
  let lo := p % 2048
  let m := lo / 64
  let op := lo % 64
  match top with
  | 0x38 | 0x78 | 0xb8 | 0xf8 =>
    if op = 30 then
      let sz := match top with | 0x38 => A64MemSize.b8 | 0x78 => .h16 | 0xb8 => .w32 | _ => .x64
      match mode with
      | 3 => some (.ldrRegScaled sz (val d) (base n) (val m))
      | 1 => some (.strRegScaled sz (val d) (base n) (val m))
      | 5 => some (.ldrswReg (gp d) (base n) (gp m))
      | _ => none
    else none
  | 0xf2 =>
    if h : p < 8192 ∧ validLogical p then some (.tstImm (gp n) p h) else none
  | 0x36 => readTest false 0 p n d
  | 0x37 => readTest true 0 p n d
  | 0xb6 => readTest false 1 p n d
  | 0xb7 => readTest true 1 p n d
  | 0xad => readPair p n d
  | 0x1a | 0x9a =>
    some (.csel (if top = 0x9a then .w64 else .w32) (cond (op / 4)) (val d) (val n) (val m))
  | 0x3d =>
    let i := p % 4096
    have h : i < 4096 := Nat.mod_lt _ (by decide)
    if p / 4096 = 3 then some (.ldrQImm (vec d) (base n) i h)
    else some (.strQImm (vec d) (base n) i h)
  | 0x3c =>
    match mode with
    | 7 => if op = 30 then some (.ldrQRegScaled (vec d) (base n) (gp m))
           else some (.ldrQReg (vec d) (base n) (gp m))
    | 5 => if op = 30 then some (.strQRegScaled (vec d) (base n) (gp m))
           else some (.strQReg (vec d) (base n) (gp m))
    | _ =>
      let i := signed 256 (lo / 4)
      if h : fits 256 i then
        if mode = 6 then some (.ldurQ (vec d) (base n) i h) else some (.sturQ (vec d) (base n) i h)
      else none
  | 0x0f | 0x2f | 0x4f | 0x6f => readShiftFields top p n d
  | 0x0e | 0x2e | 0x4e | 0x6e => readNeon top p n d
  | _ => none

private def candidate (w : Nat) : Option VecA64Instr :=
  readFields (w / 1024 / 16384) (w / 1024 % 16384) (w % 1024 / 32) (w % 1024 % 32)

end VecA64

/-- Check the fixed bits as well as the decoded operands. This excludes
reserved fields, invalid lane tags and register 31 in GPR-only positions. -/
def decodeVecA64 (w : UInt32) : Option VecA64Instr :=
  match candidate w.toNat with
  | some i => if encodeVecA64 i = w then some i else none
  | none => none

def decodeVecA64Bytes : List UInt8 → Option (VecA64Instr × List UInt8)
  | a :: b :: c :: d :: rest =>
    match decodeVecA64 (UInt32.ofNat (decodeBytesNat [a,b,c,d])) with
    | some i => some (i, rest)
    | none => none
  | _ => none

namespace VecA64

private theorem elem_code (sz : VecElem) : elem sz.code = sz := by cases sz <;> rfl
private theorem code_lt (sz : VecElem) : sz.code < 4 := by cases sz <;> decide
private theorem bits_lt (sz : VecElem) : sz.bits < 256 := by cases sz <;> decide
private theorem lane_zero (sz : VecElem) : 0 < sz.lanes := by cases sz <;> decide

private theorem lane_lt {sz : VecElem} {i : Nat} (h : i < sz.lanes) : lane sz i < 32 := by
  cases sz <;> simp only [lane] <;> repeat' first | apply pack_lt | assumption | decide

private theorem readLane_lane (sz : VecElem) (i : Nat) : readLane (lane sz i) = (sz, i) := by
  cases sz <;> simp (disch := decide) only
    [readLane, lane, pack_mod, pack_div, Nat.zero_ne_one, ↓reduceIte]

private theorem shiftSize_bits (sz : VecElem) : shiftSize sz.bits = sz := by cases sz <;> rfl

private theorem shiftSize_add {sz : VecElem} {i : Nat} (h : i < sz.bits) :
    shiftSize (sz.bits + i) = sz := by
  have lo := Nat.le_add_right sz.bits i
  have hi := Nat.add_lt_add_left h sz.bits
  cases sz <;> simp only [VecElem.bits, Nat.reduceAdd] at lo hi ⊢
  · exact ite_eq_left hi
  · unfold shiftSize
    rw [ite_eq_right (Nat.not_lt.mpr lo), ite_eq_left hi]
  · unfold shiftSize
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (by decide : 16 ≤ 32) lo)),
        ite_eq_right (Nat.not_lt.mpr lo), ite_eq_left hi]
  · unfold shiftSize
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (by decide : 16 ≤ 64) lo)),
        ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (by decide : 32 ≤ 64) lo)),
        ite_eq_right (Nat.not_lt.mpr lo)]

private theorem shift_lt {sz : VecElem} {i : Nat} (h : i < sz.bits) : sz.bits + i < 256 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) (by cases sz <;> decide)

private theorem ext_lt {i : Nat} (h : i < 16) : i < 32 := Nat.lt_trans h (by decide)

private def Inverts (w : Nat) (i : VecA64Instr) : Prop :=
  w < 4294967296 ∧ candidate w = some i

-- Cancel the two outer radices once, before inspecting any opcode.
private theorem word_inv {top p n d : Nat} {i : VecA64Instr}
    (ht : top < 256) (hp : p < 16384) (hn : n < 32) (hd : d < 32)
    (e : readFields top p n d = some i) :
    Inverts (word top p n d) i := by
  have hr : regs n d < 1024 := pack_lt hd hn
  constructor
  · exact pack_lt hr (pack_lt hp ht)
  · unfold candidate word
    rw [pack_div hr, pack_mod hr, pack_div hp, pack_mod hp]
    unfold regs
    rw [pack_div hd, pack_mod hd, e]

private theorem gp_lt (r : A64Reg) : r.encoding < 32 := Nat.lt_succ_of_lt r.encoding_lt

private theorem vec_enc (r : A64Vec) : vec r.encoding = r := by
  rw [vec, A64Vec.ofEncoding_encoding]; rfl

private theorem val_enc (r : A64ValReg) : val r.encoding = r := by
  rw [val, A64ValReg.ofEncoding_encoding]; rfl

private theorem base_enc (r : A64BaseReg) : base r.encoding = r := by
  rw [base, A64BaseReg.ofEncoding_encoding]; rfl

private theorem gp_enc (r : A64Reg) : gp r.encoding = r := by
  rw [gp, A64Reg.ofEncoding_encoding]; rfl

private theorem cond_enc (c : A64Cond) : cond c.encoding = c := by
  rw [cond, A64Cond.ofEncoding_encoding]; rfl

-- The class selects the parser by reduction. The operand bounds and
-- cancellations are shared by all opcodes using that layout.
private theorem alu_inv {top size m op : Nat} {n d : A64Vec} {i : VecA64Instr}
    (ht : top < 256) (cls : readFields top = readNeon top)
    (hs : size < 4) (hm : m < 32) (ho : op < 64)
    (e : readAlu top op (elem size) (vec m) n d = some i) :
    Inverts (aluFields top size m op d n) i := by
  have hp : pack 64 m op < 2048 := pack_lt ho hm
  refine word_inv ht (pack_lt hp (pack_lt (by decide : 1 < 2) hs))
    n.encoding_lt d.encoding_lt ?_
  rw [cls]
  unfold readNeon fields
  simp only [pack_div hp, pack_mod hp, pack_mod ho, pack_div ho, pack_div (by decide : 1 < 2),
    pack_mod (by decide : 1 < 2), Nat.one_ne_zero, ↓reduceIte, vec_enc, e]

private theorem copy_inv {top m op n d : Nat} {i : VecA64Instr}
    (ht : top < 256) (cls : readFields top = readNeon top)
    (hm : m < 32) (ho : op < 64) (hn : n < 32) (hd : d < 32)
    (e : copyOrPermute top m op n d = some i) :
    Inverts (word top (fields 0 0 m op) n d) i := by
  have hp : pack 64 m op < 2048 := pack_lt ho hm
  refine word_inv ht (pack_lt hp (by decide : 0 < 8)) hn hd ?_
  rw [cls]
  unfold readNeon fields
  simp only [pack_div hp, pack_mod hp, pack_mod ho, pack_div ho]
  exact e

private theorem shift_inv {top x op : Nat} {n d : A64Vec} {i : VecA64Instr}
    (ht : top < 256) (cls : readFields top = readShiftFields top)
    (hx : x < 256) (ho : op < 64) (e : readShift top x op n d = some i) :
    Inverts (shift top x op d n) i := by
  refine word_inv ht (pack_lt ho hx) n.encoding_lt d.encoding_lt ?_
  rw [cls, readShiftFields, pack_div ho, pack_mod ho, vec_enc, vec_enc, e]

private theorem narrow_inv {top op : Nat} {sz : VecElem} {m n d : A64Vec} {i : VecA64Instr}
    (h : sz ≠ .d) (dispatch : readAlu top op sz m n d = restricted top op sz m n d)
    (e : narrowOp top op sz m n d h = some i) : readAlu top op sz m n d = some i := by
  rw [dispatch, restricted, dite_eq_left h, e]

local macro "vecInv" : tactic => `(tactic|
  (apply alu_inv
   · decide
   · rfl
   · first | exact code_lt _ | decide
   · first | exact A64Vec.encoding_lt _ | decide
   · decide
   · try simp only [elem_code, vec_enc]
     first | rfl | exact narrow_inv ‹_› rfl rfl))

private theorem readTest_top (nz : Bool) (hi : Nat) (h : hi < 2) :
    testTop nz hi < 256 ∧ readFields (testTop nz hi) = readTest nz hi := by
  match hi with
  | 0 | 1 => cases nz <;> exact ⟨by decide, rfl⟩
  | k + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 k) h)

private theorem join32 (x : Nat) : pack 32 (x / 32) (x % 32) = x := Nat.mod_add_div x 32

private theorem inverse (i : VecA64Instr) : Inverts (raw i) i := by
  cases i with
  | tstImm n imm h =>
    refine word_inv (by decide) (pack_lt h.1 (by decide)) (gp_lt n) (by decide) ?_
    change (if h : imm < 8192 ∧ validLogical imm then some (VecA64Instr.tstImm (gp n.encoding) imm h)
            else none) = _
    rw [dite_eq_left h, gp_enc]
  | ldrRegScaled sz t n m | strRegScaled sz t n m =>
    have hp : pack 64 m.encoding 30 < 2048 := pack_lt (by decide) m.encoding_lt
    cases sz <;>
      refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt t.encoding_lt ?_ <;>
      simp only [memTop, readFields, pack_div hp, pack_mod hp, pack_div (by decide : 30 < 64),
        pack_mod (by decide : 30 < 64), base_enc, val_enc, ↓reduceIte]
  | ldrQRegScaled t n m | strQRegScaled t n m =>
    have hp : pack 64 m.encoding 30 < 2048 := pack_lt (by decide) (gp_lt m)
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt t.encoding_lt ?_
    simp only [readFields, pack_div hp, pack_mod hp, pack_div (by decide : 30 < 64),
      pack_mod (by decide : 30 < 64), base_enc, gp_enc, vec_enc, ↓reduceIte]
  | ldrswReg t n m =>
    have hp : pack 64 m.encoding 30 < 2048 := pack_lt (by decide) (gp_lt m)
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt (gp_lt t) ?_
    simp only [readFields, pack_div hp, pack_mod hp, pack_div (by decide : 30 < 64), pack_mod (by decide : 30 < 64),
      base_enc, gp_enc, ↓reduceIte]
  | tbz nz b t i hb hs =>
    have hu : signedBits 8192 i / 32 < 512 :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (signedBits_lt hs)
    obtain ⟨ht, cls⟩ := readTest_top nz (b / 32) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hb)
    refine word_inv ht (pack_lt hu (Nat.mod_lt _ (by decide : 0 < 32)))
      (Nat.mod_lt _ (by decide)) (gp_lt t) ?_
    rw [cls]
    simp only [readTest, pack_div hu, pack_mod hu, join32, signed_signedBits hs, gp_enc,
      hb, hs, and_self, ↓reduceDIte]
  | ldpQ d t n i h hd =>
    have hp : pack 32 (signedBits 64 i) t.encoding < 4096 := pack_lt t.encoding_lt (signedBits_lt h)
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt d.encoding_lt ?_
    simp only [readFields, readPair, pack_div hp, pack_mod hp, pack_div t.encoding_lt,
      pack_mod t.encoding_lt, signed_signedBits h, vec_enc, base_enc, h, ↓reduceDIte, ↓reduceIte]
    rw [dite_eq_left hd]
  | stpQ d t n i h =>
    have hp : pack 32 (signedBits 64 i) t.encoding < 4096 := pack_lt t.encoding_lt (signedBits_lt h)
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt d.encoding_lt ?_
    simp only [readFields, readPair, pack_div hp, pack_mod hp, pack_div t.encoding_lt,
      pack_mod t.encoding_lt, signed_signedBits h, vec_enc, base_enc, h, ↓reduceDIte, Nat.zero_ne_one,
      ↓reduceIte]
  | csel w c d n m =>
    have hc : pack 4 c.encoding 0 < 64 := pack_lt (by decide) c.encoding_lt
    have hm : pack 64 m.encoding (pack 4 c.encoding 0) < 2048 := pack_lt hc m.encoding_lt
    cases w <;>
      refine word_inv (by decide) (pack_lt hm (by decide)) n.encoding_lt d.encoding_lt ?_ <;>
      simp only [readFields, fields, pack_mod hm, pack_div hc, pack_mod hc,
        pack_div (by decide : 0 < 4), cond_enc, val_enc] <;> rfl
  | ldrQImm d n x h | strQImm d n x h =>
    refine word_inv (by decide) (pack_lt h (by decide)) n.encoding_lt d.encoding_lt ?_
    simp only [readFields, pack_mod h, pack_div h, vec_enc, base_enc] <;> rfl
  | ldurQ d n x h | sturQ d n x h =>
    have hp : pack 4 (signedBits 256 x) 0 < 2048 := pack_lt (by decide) (signedBits_lt h)
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt d.encoding_lt ?_
    simp only [readFields, pack_div hp, pack_mod hp, pack_div (by decide : 0 < 4),
      signed_signedBits h, vec_enc, base_enc, h, ↓reduceDIte] <;> rfl
  | ldrQReg d n m | strQReg d n m =>
    have hp : pack 64 m.encoding 26 < 2048 := pack_lt (by decide) (gp_lt m)
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt d.encoding_lt ?_
    simp only [readFields, pack_div hp, pack_mod hp, pack_div (by decide : 26 < 64), pack_mod (by decide : 26 < 64),
      vec_enc, base_enc, gp_enc] <;> rfl
  | dupGpr sz d n =>
    refine copy_inv (by decide) rfl (lane_lt (lane_zero sz)) (by decide) n.encoding_lt d.encoding_lt ?_
    simp only [copyOrPermute, readLane_lane, val_enc, vec_enc]
    rfl
  | umov sz d n x h =>
    cases sz <;>
      refine copy_inv (by decide) rfl (lane_lt h) (by decide) n.encoding_lt (gp_lt d) ?_ <;>
      simp only [copyOrPermute, readLane_lane, gp_enc, vec_enc, h, ↓reduceDIte] <;> rfl
  | insGpr sz d x n h =>
    refine copy_inv (by decide) rfl (lane_lt h) (by decide) n.encoding_lt d.encoding_lt ?_
    simp only [copyOrPermute, readLane_lane, vec_enc, val_enc, h, ↓reduceDIte]
    rfl
  | udot d n m | sdot d n m =>
    have hp : pack 64 m.encoding 37 < 2048 := pack_lt (by decide) m.encoding_lt
    refine word_inv (by decide) (pack_lt hp (by decide)) n.encoding_lt d.encoding_lt ?_
    simp only [readFields, readNeon, fields, pack_div hp, pack_mod hp,
      pack_div (by decide : 37 < 64), pack_mod (by decide : 37 < 64), vec_enc] <;> rfl
  | tbl1 d n m =>
    refine copy_inv (by decide) rfl m.encoding_lt (by decide) n.encoding_lt d.encoding_lt ?_
    simp only [copyOrPermute, vec_enc]
    rfl
  | ext d n m x h =>
    have ho : pack 2 x 0 < 64 := pack_lt (by decide) (ext_lt h)
    refine copy_inv (by decide) rfl m.encoding_lt ho n.encoding_lt d.encoding_lt ?_
    simp only [copyOrPermute, pack_div (by decide : 0 < 2), vec_enc, h, ↓reduceIte, ↓reduceDIte]
  | uxtl sz d n h | uxtl2 sz d n h | sxtl sz d n h | sxtl2 sz d n h =>
    refine shift_inv (by decide) rfl (bits_lt sz) (by decide) ?_
    simp only [readShift, shiftSize_bits]
    rw [dite_eq_left h]
  | shlImm sz d n x h =>
    refine shift_inv (by decide) rfl (shift_lt h) (by decide) ?_
    simp only [readShift, shiftSize_add h, Nat.add_sub_cancel_left, h, ↓reduceDIte]
  | ushrImm sz d n x h | sshrImm sz d n x h =>
    have hi := Nat.sub_lt_self h.1 h.2
    refine shift_inv (by decide) rfl (shift_lt hi) (by decide) ?_
    simp only [readShift, shiftSize_add hi, Nat.add_sub_cancel_left, Nat.sub_sub_self h.2, h] <;> rfl
  | _ => vecInv

end VecA64

theorem decodeVecA64_encodeVecA64 (i : VecA64Instr) :
    decodeVecA64 (encodeVecA64 i) = some i := by
  have hw : (encodeVecA64 i).toNat = raw i := UInt32.toNat_ofNat_of_lt' (inverse i).1
  simp only [decodeVecA64, hw, (inverse i).2, ↓reduceIte]

/-- Exclude the LSE classes by fixed fields alone. CAS and CASP require
bits [29:24] = 001000. LDADD/SWP require [29:24] = 111000 and [11:10] = 00.
Scalar register offsets share the latter class and fix [11:10] = 10. -/
theorem VecA64.zeroLSE (i : VecA64Instr) :
    let w := (encodeVecA64 i).toNat
    w / 1024 / 16384 % 64 ≠ 8 ∧ (w / 1024 / 16384 % 64 ≠ 56 ∨ w / 1024 % 4 ≠ 0) := by
  have hw : (encodeVecA64 i).toNat = raw i := UInt32.toNat_ofNat_of_lt' (inverse i).1
  have valid := (inverse i).2
  suffices safe : ∀ top p n d, readFields top p n d = some i →
      top % 64 ≠ 8 ∧ (top % 64 ≠ 56 ∨ p % 4 ≠ 0) by
    dsimp only
    rw [hw, ← Nat.mod_mul_right_mod (raw i / 1024) 4 4096]
    exact safe _ _ _ _ valid
  intro top p n d ok
  unfold readFields at ok
  dsimp only at ok
  split at ok
  all_goals first | exact ⟨by decide, .inl (by decide)⟩ | contradiction | skip
  all_goals
    split at ok
    · rename_i h
      refine ⟨by decide, .inr ?_⟩
      rw [← Nat.mod_mul_right_mod p 4 512, ← Nat.mod_mul_right_mod (p % 2048) 4 16, h]
      decide
    · contradiction

theorem encodeVecA64_injective {i j : VecA64Instr} (h : encodeVecA64 i = encodeVecA64 j) :
    i = j := by
  have e := congrArg decodeVecA64 h
  rw [decodeVecA64_encodeVecA64, decodeVecA64_encodeVecA64] at e
  exact Option.some.inj e

theorem encodeVecA64_decodeVecA64 {w : UInt32} {i : VecA64Instr}
    (h : decodeVecA64 w = some i) : encodeVecA64 i = w := by
  unfold decodeVecA64 at h
  split at h
  · split at h
    · cases h
      assumption
    · contradiction
  · contradiction

theorem decodeVecA64Bytes_encodeVecA64Bytes (i : VecA64Instr) (rest : List UInt8) :
    decodeVecA64Bytes (encodeVecA64Bytes i ++ rest) = some (i, rest) := by
  have hw : UInt32.ofNat (decodeBytesNat (encodeVecA64Bytes i)) = encodeVecA64 i := by
    rw [encodeVecA64Bytes, decodeBytesNat_encodeBytesNat,
      Nat.mod_eq_of_lt (show (encodeVecA64 i).toNat < 256 ^ 4 from (encodeVecA64 i).toNat_lt),
      UInt32.ofNat_toNat]
  simp only [encodeVecA64Bytes, encodeBytesNat, List.cons_append, List.nil_append] at hw ⊢
  rw [decodeVecA64Bytes, hw, decodeVecA64_encodeVecA64]

theorem encodeVecA64Bytes_decodeVecA64Bytes {bs rest : List UInt8} {i : VecA64Instr}
    (h : decodeVecA64Bytes bs = some (i, rest)) : encodeVecA64Bytes i ++ rest = bs := by
  unfold decodeVecA64Bytes at h
  split at h
  · rename_i a b c d tail
    split at h
    · rename_i j hj
      cases h
      have hb := decodeBytesNat_lt [a,b,c,d]
      rw [show [a,b,c,d].length = 4 from rfl] at hb
      rw [encodeVecA64Bytes, encodeVecA64_decodeVecA64 hj, UInt32.toNat_ofNat_of_lt' hb,
        show encodeBytesNat 4 (decodeBytesNat [a,b,c,d]) = [a,b,c,d] from
          encodeBytesNat_decodeBytesNat [a,b,c,d]]
      rfl
    · contradiction
  · contradiction

end LambekBackend
