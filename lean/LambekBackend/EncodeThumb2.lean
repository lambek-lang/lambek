import LambekBackend.Thumb2Spec

/-! ARMv8-M Thumb encoder. Pack each halfword separately, in fetch order. -/
namespace LambekBackend
open LambekSpec

namespace T2

/-- Concatenate high and low fields, with the low field in radix r. -/
@[inline] def pack (r hi lo : Nat) := lo + r * hi

def signedBits (half : Nat) (d : Int) : Nat :=
  if d < 0 then (d + ↑(half + half)).toNat else d.toNat

def fits (half : Nat) (d : Int) : Prop := - (half : Int) ≤ d ∧ d < (half : Int)
instance (half : Nat) (d : Int) : Decidable (fits half d) :=
  inferInstanceAs (Decidable (- (half : Int) ≤ d ∧ d < (half : Int)))

theorem negative {h : Nat} {d : Int} (a : fits h d) (b : d < 0) :
    h ≤ (d + ↑(h + h)).toNat ∧ (d + ↑(h + h)).toNat < h + h := by
  have lo := Int.add_le_add_right a.1 (↑(h + h) : Int)
  rw [Int.natCast_add, Int.neg_add_cancel_left] at lo
  have nn := Int.le_trans (Int.natCast_nonneg h) lo
  rw [Int.natCast_add]
  constructor
  · apply Int.ofNat_le.mp
    rwa [Int.toNat_of_nonneg nn]
  · apply (Int.toNat_lt nn).mpr
    rw [Int.natCast_add]
    have lt := Int.add_lt_add_right b ((h : Int) + ↑h)
    rwa [Int.zero_add] at lt

theorem signedBits_lt {h : Nat} {d : Int} (a : fits h d) : signedBits h d < h + h := by
  unfold signedBits
  split
  · exact (negative a ‹_›).2
  · exact Nat.lt_of_lt_of_le ((Int.toNat_lt (Int.not_lt.mp ‹_›)).mpr a.2) (Nat.le_add_right h h)

inductive Halfwords where
  | narrow (hw : Nat)
  | wide (hw1 hw2 : Nat)
deriving DecidableEq, Repr

def Halfwords.bytes : Halfwords → List UInt8
  | .narrow a => encodeBytesNat 2 a
  | .wide a b => encodeBytesNat 2 a ++ encodeBytesNat 2 b

@[inline] def regOp (op a d f n m : Nat) : Halfwords :=
  .wide (pack 16 op n) (pack 16 (pack 16 (pack 16 a d) f) m)

@[inline] def alu (op : Nat) (d n m : T2ValReg) : Except String Halfwords :=
  .ok (regOp op 0 d.encoding 0 n.encoding m.encoding)

@[inline] def dataOp (op f : Nat) (d n m : T2ValReg) : Except String Halfwords :=
  .ok (regOp op 15 d.encoding f n.encoding m.encoding)

@[inline] def longMul (op : Nat) (lo hi n m : T2ValReg) : Except String Halfwords :=
  if lo = hi then .error "Thumb: long multiply needs distinct destinations"
  else .ok (regOp op lo.encoding hi.encoding 0 n.encoding m.encoding)

-- 11110 i op:6 Rn | 0 imm3 Rd imm8. MOVW/MOVT put imm4 in Rn.
@[inline] def immOp (op d n u : Nat) : Halfwords :=
  .wide (pack 1024 (pack 2 30 (u / 256 / 8 % 2)) (pack 16 op n))
    (pack 32768 0 (pack 256 (pack 16 (u / 256 % 8) d) (u % 256)))

@[inline] def constant (op : Nat) (d : T2ValReg) (u : Nat) : Except String Halfwords :=
  if u < 65536 then .ok (immOp op d.encoding (u / 256 / 8 / 2) u)
  else .error "Thumb: unsigned 16-bit immediate out of range"

@[inline] def immediate (op d n u : Nat) : Except String Halfwords :=
  if u < 4096 then .ok (immOp op d n u)
  else .error "Thumb: unsigned 12-bit immediate out of range"

-- LSR and ASR use the zero field for a shift of 32.
def shiftBits (n : Nat) := if n = 32 then 0 else n

@[inline] def shift (kind limit : Nat) (d m : T2ValReg) (n : Nat) : Except String Halfwords :=
  if 1 ≤ n ∧ n < limit then
    let s := shiftBits n
    .ok (regOp 0xea4 (s / 4) d.encoding (pack 4 (s % 4) kind) 15 m.encoding)
  else .error "Thumb: shift amount out of range"

@[inline] def extractBits (op : Nat) (d n : T2ValReg) (lsb width : Nat) :
    Except String Halfwords :=
  if lsb < 32 ∧ 1 ≤ width ∧ lsb + width ≤ 32 then
    .ok (.wide (pack 1024 (pack 2 30 0) (pack 16 op n.encoding))
      (pack 32768 0 (pack 64 (pack 4 (pack 16 (lsb / 4) d.encoding) (lsb % 4)) (width - 1))))
  else .error "Thumb: bitfield out of range"

-- 11111000 U size:2 L Rn | Rt offset:12
@[inline] def memOp (pos load : Nat) (sz : T2MemSize) (t : T2ValReg) (n off : Nat) :=
  Halfwords.wide (pack 16 (pack 2 (pack 4 (pack 2 0xf8 pos) sz.encoding) load) n)
    (pack 4096 t.encoding off)

@[inline] def memImm (load : Nat) (sz : T2MemSize) (t : T2ValReg) (n : T2Reg) (u : Nat) :
    Except String Halfwords :=
  if u < 4096 then .ok (memOp 1 load sz t n.encoding u)
  else .error "Thumb: unsigned 12-bit offset out of range"

@[inline] def memNeg (load : Nat) (sz : T2MemSize) (t : T2ValReg) (n : T2Reg) (u : Nat) :
    Except String Halfwords :=
  if u < 256 then .ok (memOp 0 load sz t n.encoding (pack 256 12 u))
  else .error "Thumb: negative offset out of range"

@[inline] def memReg (load : Nat) (sz : T2MemSize) (t n m : T2ValReg) (s : Nat) :
    Except String Halfwords :=
  if s < 4 then .ok (memOp 0 load sz t n.encoding (pack 256 0 (pack 16 s m.encoding)))
  else .error "Thumb: register offset shift out of range"

-- J = NOT (I XOR S). The same operation recovers I from J.
def jBit (s i : Nat) := if s = 0 then 1 - i else i

-- 11110 S imm10 | 1 L J1 1 J2 imm11
def branch (link : Nat) (i : Int) : Except String Halfwords :=
  if fits 8388608 i then
    let u := signedBits 8388608 i
    let hi := u / 2048 / 1024
    let s := hi / 2 / 2
    let j1 := jBit s (hi / 2 % 2)
    let j2 := jBit s (hi % 2)
    .ok (.wide (pack 1024 (pack 2 30 s) (u / 2048 % 1024))
      (pack 32768 1 (pack 2048 (pack 2 (pack 2 (pack 2 link j1) 1) j2) (u % 2048))))
  else .error "Thumb: signed 24-bit branch out of range"

-- 11110 S cond imm6 | 10 J1 0 J2 imm11. Here J2 is more significant than J1.
def condBranch (c : T2Cond) (i : Int) : Except String Halfwords :=
  if fits 524288 i then
    let u := signedBits 524288 i
    let hi := u / 2048 / 64
    .ok (.wide (pack 1024 (pack 2 30 (hi / 2 / 2)) (pack 64 c.encoding (u / 2048 % 64)))
      (pack 32768 1 (pack 2048 (pack 2 (pack 2 (pack 2 0 (hi % 2)) 0) (hi / 2 % 2)) (u % 2048))))
  else .error "Thumb: signed 20-bit branch out of range"

@[inline] def atomicOp (op f : Nat) (sz : T2MemSize) (d : Nat) (t : T2ValReg) (n : T2Reg) :=
  regOp op t.encoding 15 (pack 4 f sz.encoding) n.encoding d

end T2
open T2

def encodeT2Halfwords : T2Instr → Except String Halfwords
  | .movReg16 d m =>
    .ok (.narrow (pack 256 0x46 (pack 128 (d.encoding / 8) (pack 8 m.encoding (d.encoding % 8)))))
  | .bx m => .ok (.narrow (pack 256 0x47 (pack 128 0 (pack 8 m.encoding 0))))
  | .blx m => .ok (.narrow (pack 256 0x47 (pack 128 1 (pack 8 m.encoding 0))))
  | .bkpt u =>
    if u < 256 then .ok (.narrow (pack 256 0xbe u))
    else .error "Thumb: breakpoint immediate out of range"
  | .yield => .ok (.narrow 0xbf10)
  | .wfe => .ok (.narrow 0xbf20)
  | .nop => .ok (.narrow 0xbf00)
  | .movw d u => constant 0x24 d u
  | .movt d u => constant 0x2c d u
  | .addReg d n m => alu 0xeb0 d n m
  | .addsReg d n m => alu 0xeb1 d n m
  | .subReg d n m => alu 0xeba d n m
  | .subsReg d n m => alu 0xebb d n m
  | .andReg d n m => alu 0xea0 d n m
  | .orrReg d n m => alu 0xea4 d n m
  | .eorReg d n m => alu 0xea8 d n m
  | .mvnReg d m => .ok (regOp 0xea6 0 d.encoding 0 15 m.encoding)
  | .mul d n m => dataOp 0xfb0 0 d n m
  | .udiv d n m => dataOp 0xfbb 15 d n m
  | .sdiv d n m => dataOp 0xfb9 15 d n m
  | .mls d n m a => .ok (regOp 0xfb0 a.encoding d.encoding 1 n.encoding m.encoding)
  | .lslReg d n m => dataOp 0xfa0 0 d n m
  | .lsrReg d n m => dataOp 0xfa2 0 d n m
  | .asrReg d n m => dataOp 0xfa4 0 d n m
  | .rorReg d n m => dataOp 0xfa6 0 d n m
  | .umull lo hi n m => longMul 0xfba lo hi n m
  | .smull lo hi n m => longMul 0xfb8 lo hi n m
  | .addImm12 d n u => immediate 0x20 d.encoding n.encoding u
  | .subImm12 d n u => immediate 0x2a d.encoding n.encoding u
  | .addSpImm12 u => immediate 0x20 13 13 u
  | .subSpImm12 u => immediate 0x2a 13 13 u
  | .addSpReg m => .ok (regOp 0xeb0 0 13 0 13 m.encoding)
  | .subSpReg m => .ok (regOp 0xeba 0 13 0 13 m.encoding)
  | .cmpReg n m => .ok (regOp 0xebb 0 15 0 n.encoding m.encoding)
  | .cmpImm8 n u =>
    if u < 256 then .ok (.wide (pack 1024 (pack 2 30 0) (pack 16 0x1b n.encoding))
      (pack 32768 0 (pack 256 15 u)))
    else .error "Thumb: comparison immediate out of range"
  | .lslImm d m n => shift 0 32 d m n
  | .lsrImm d m n => shift 1 33 d m n
  | .asrImm d m n => shift 2 33 d m n
  | .rorImm d m n => shift 3 32 d m n
  | .ubfx d n l w => extractBits 0x3c d n l w
  | .sbfx d n l w => extractBits 0x34 d n l w
  | .clz d m => dataOp 0xfab 8 d m m
  | .rbit d m => dataOp 0xfa9 10 d m m
  | .revW d m => dataOp 0xfa9 8 d m m
  | .rev16W d m => dataOp 0xfa9 9 d m m
  | .ldrImm12 s t n u => memImm 1 s t n u
  | .strImm12 s t n u => memImm 0 s t n u
  | .ldrNeg8 s t n u => memNeg 1 s t n u
  | .strNeg8 s t n u => memNeg 0 s t n u
  | .ldrReg s t n m u => memReg 1 s t n m u
  | .strReg s t n m u => memReg 0 s t n m u
  | .pushFrame => .ok (.wide 0xe92d 0x4080)
  | .popFrame => .ok (.wide 0xe8bd 0x4080)
  | .bW i => branch 0 i
  | .bCondW c i => condBranch c i
  | .bl i => branch 1 i
  | .tbhPc m => .ok (regOp 0xe8d 15 0 1 15 m.encoding)
  | .lda s t n => .ok (atomicOp 0xe8d 2 s 15 t n)
  | .stl s t n => .ok (atomicOp 0xe8c 2 s 15 t n)
  | .ldaex s t n => .ok (atomicOp 0xe8d 3 s 15 t n)
  | .stlex s d t n =>
    if T2Reg.val d ≠ n ∧ d ≠ t then .ok (atomicOp 0xe8c 3 s d.encoding t n)
    else .error "Thumb: STLEX status aliases base or source"
  | .dmb opt => .ok (.wide 0xf3bf (pack 32768 1 (pack 2048 1 (pack 16 0x75 opt.encoding))))
  | .isb => .ok (.wide 0xf3bf 0x8f6f)

def encodeT2Bytes (i : T2Instr) : Except String (List UInt8) :=
  match encodeT2Halfwords i with
  | .error e => .error e
  | .ok hw => .ok hw.bytes

private theorem halfwords_length {i : T2Instr} {hw : Halfwords}
    (h : encodeT2Halfwords i = .ok hw) : hw.bytes.length = 2 * i.halfwords := by
  cases i <;> simp only [encodeT2Halfwords, alu, dataOp, longMul, constant, immediate, shift,
    extractBits, memImm, memNeg, memReg, branch, condBranch] at h
  all_goals try split at h <;> try contradiction
  all_goals cases h <;> rfl

theorem encodeT2_length {i : T2Instr} {bs : List UInt8}
    (h : encodeT2Bytes i = .ok bs) : bs.length = 2 * i.halfwords := by
  unfold encodeT2Bytes at h
  split at h
  · contradiction
  · cases h
    exact halfwords_length ‹_›

end LambekBackend
