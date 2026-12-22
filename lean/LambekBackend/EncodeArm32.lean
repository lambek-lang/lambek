import LambekBackend.Arm32Spec

/-! ARM1176JZF-S A32 little-endian encoder. Branches and SVC have a 24-bit
payload. The other formats refine that payload into opcode and operand fields. -/
namespace LambekBackend
open LambekSpec

namespace Arm32

def fits (half : Nat) (d : Int) : Bool := decide (-(half : Int) ≤ d ∧ d < (half : Int))

def signedBits (half : Nat) (d : Int) : Nat :=
  if d < 0 then (d + ↑(half + half)).toNat else d.toNat

theorem signedBits_lt {half : Nat} {d : Int} (h : fits half d = true) :
    signedBits half d < half + half := by
  simp only [fits, decide_eq_true_eq] at h
  unfold signedBits
  split <;> omega

def ror32 (v k : Nat) : Nat :=
  let x := v % 0x100000000
  let s := k % 32
  (x >>> s) ||| ((x <<< (32 - s)) % 0x100000000)

private def searchRot (n rot : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel + 1 =>
    let byte := ror32 n (32 - 2 * rot)
    if byte < 256 then some (rot, byte) else searchRot n (rot + 1) fuel

/-- Undo each possible rotation, preferring the smallest rotation field. -/
def encodeRotImm8 (n : Nat) : Option (Nat × Nat) := searchRot n 0 16

@[inline] def pack (r hi lo : Nat) := lo + r * hi

@[inline] def wide (c major payload : Nat) :=
  pack 0x1000000 (pack 16 c major) payload

@[inline] def normal (c op payload : Nat) :=
  wide c (op / 16) (pack 0x100000 (op % 16) payload)

-- cond[31:28] | opcode[27:20] | Rn | Rd | operand2
@[inline] def fields (c op n d u : Nat) :=
  normal c op (pack 4096 (pack 16 n d) u)

@[inline] def immediate (c op n d rot byte : Nat) : Except String Nat :=
  if rot < 16 ∧ byte < 256 then .ok (fields c op n d (pack 256 rot byte))
  else .error "A32: invalid rotated immediate"

@[inline] def regOp (op n d tag m : Nat) : Nat :=
  fields 14 op n d (pack 16 tag m)

@[inline] def shiftImm (op n d code m s : Nat) (limit : Nat) : Except String Nat :=
  if 0 < s ∧ s ≤ limit then
    .ok (regOp op n d (pack 8 (s % 32) code) m)
  else .error "A32: shift amount out of range"

@[inline] def longMul (op : Nat) (lo hi n m : Arm32ValReg) : Except String Nat :=
  if lo = hi then .error "A32: long multiply needs distinct destinations"
  else .ok (regOp op hi.encoding lo.encoding (pack 16 m.encoding 9) n.encoding)

-- U preserves the sign even for a zero displacement. Halfword offsets
-- surround the fixed nibble 1011 and use bit 22 to distinguish I from R.
def memImm (load : Bool) (sz : Arm32MemSize) (up : Bool) (t : Arm32ValReg)
    (n : Arm32Reg) (i : Nat) : Except String Nat :=
  let flags := (if up then 8 else 0) + load.toNat
  if sz = .h16 then
    if i < 256 then
      .ok (regOp (0x14 + flags) n.encoding t.encoding (pack 16 (i / 16) 11) (i % 16))
    else .error "A32: halfword offset out of range"
  else if i < 4096 then
    .ok (fields 14 ((if sz = .b8 then 0x54 else 0x50) + flags) n.encoding t.encoding i)
  else .error "A32: offset out of range"

def memReg (load : Bool) (sz : Arm32MemSize) (t : Arm32ValReg) (n : Arm32Reg)
    (m : Arm32ValReg) (s : Nat) : Except String Nat :=
  if sz = .h16 then
    if s = 0 then .ok (regOp (0x18 + load.toNat) n.encoding t.encoding 11 m.encoding)
    else .error "A32: halfword register offset cannot be shifted"
  else if s < 4 then
    let op := (if sz = .b8 then 0x7c else 0x78) + load.toNat
    .ok (regOp op n.encoding t.encoding (pack 8 s 0) m.encoding)
  else .error "A32: register offset shift out of range"

def stack (op mask : Nat) : Except String Nat :=
  if mask ≠ 0 ∧ mask < 65536 ∧ mask &&& 0xa000 = 0 then
    .ok (normal 14 op (pack 65536 13 mask))
  else .error "A32: empty or invalid register list"

def branch (c major : Nat) (z : Int) : Except String Nat :=
  if fits 0x800000 z then .ok (wide c major (signedBits 0x800000 z))
  else .error "A32: signed 24-bit word offset out of range"

def exclusiveOp : Arm32MemSize → Nat
  | .w32 => 0x18 | .b8 => 0x1c | .h16 => 0x1e

end Arm32
open Arm32

def encodeArm32Word : Arm32Instr → Except String Nat
  | .movReg c d m => .ok (fields c.encoding 0x1a 0 d.encoding (pack 16 0 m.encoding))
  | .movImm c d r i => immediate c.encoding 0x3a 0 d.encoding r i
  | .mvnReg d m => .ok (regOp 0x1e 0 d.encoding 0 m.encoding)
  | .mvnImm d r i => immediate 14 0x3e 0 d.encoding r i
  | .addReg d n m => .ok (regOp 0x08 n.encoding d.encoding 0 m.encoding)
  | .addsReg d n m => .ok (regOp 0x09 n.encoding d.encoding 0 m.encoding)
  | .subReg d n m => .ok (regOp 0x04 n.encoding d.encoding 0 m.encoding)
  | .subsReg d n m => .ok (regOp 0x05 n.encoding d.encoding 0 m.encoding)
  | .andReg d n m => .ok (regOp 0x00 n.encoding d.encoding 0 m.encoding)
  | .orrReg d n m => .ok (regOp 0x18 n.encoding d.encoding 0 m.encoding)
  | .eorReg d n m => .ok (regOp 0x02 n.encoding d.encoding 0 m.encoding)
  | .bicReg d n m => .ok (regOp 0x1c n.encoding d.encoding 0 m.encoding)
  | .addRegLsl d n m s => shiftImm 0x08 n.encoding d.encoding 0 m.encoding s 31
  | .addImm c d n r i => immediate c.encoding 0x28 n.encoding d.encoding r i
  | .addsImm d n r i => immediate 14 0x29 n.encoding d.encoding r i
  | .subImm d n r i => immediate 14 0x24 n.encoding d.encoding r i
  | .subsImm d n r i => immediate 14 0x25 n.encoding d.encoding r i
  | .rsbImm d n r i => immediate 14 0x26 n.encoding d.encoding r i
  | .orrImm d n r i => immediate 14 0x38 n.encoding d.encoding r i
  | .addPcImm d r i => immediate 14 0x28 15 d.encoding r i
  | .cmpReg n m => .ok (regOp 0x15 n.encoding 0 0 m.encoding)
  | .cmpImm n r i => immediate 14 0x35 n.encoding 0 r i
  | .tstReg n m => .ok (regOp 0x11 n.encoding 0 0 m.encoding)
  | .tstImm n r i => immediate 14 0x31 n.encoding 0 r i
  | .mul d n m => .ok (regOp 0x00 d.encoding 0 (pack 16 m.encoding 9) n.encoding)
  | .umull lo hi n m => longMul 0x08 lo hi n m
  | .smull lo hi n m => longMul 0x0c lo hi n m
  | .lslImm d m s => shiftImm 0x1a 0 d.encoding 0 m.encoding s 31
  | .lsrImm d m s => shiftImm 0x1a 0 d.encoding 2 m.encoding s 32
  | .asrImm d m s => shiftImm 0x1a 0 d.encoding 4 m.encoding s 32
  | .rorImm d m s => shiftImm 0x1a 0 d.encoding 6 m.encoding s 31
  | .lslReg d n m => .ok (regOp 0x1a 0 d.encoding (pack 16 m.encoding 1) n.encoding)
  | .lsrReg d n m => .ok (regOp 0x1a 0 d.encoding (pack 16 m.encoding 3) n.encoding)
  | .asrReg d n m => .ok (regOp 0x1a 0 d.encoding (pack 16 m.encoding 5) n.encoding)
  | .rorReg d n m => .ok (regOp 0x1a 0 d.encoding (pack 16 m.encoding 7) n.encoding)
  | .uxtb d m => .ok (regOp 0x6e 15 d.encoding 0x07 m.encoding)
  | .uxth d m => .ok (regOp 0x6f 15 d.encoding 0x07 m.encoding)
  | .sxtb d m => .ok (regOp 0x6a 15 d.encoding 0x07 m.encoding)
  | .sxth d m => .ok (regOp 0x6b 15 d.encoding 0x07 m.encoding)
  | .clz d m => .ok (regOp 0x16 15 d.encoding 0xf1 m.encoding)
  | .rev d m => .ok (regOp 0x6b 15 d.encoding 0xf3 m.encoding)
  | .rev16 d m => .ok (regOp 0x6b 15 d.encoding 0xfb m.encoding)
  | .ldrImm sz up t n i => memImm true sz up t n i
  | .strImm sz up t n i => memImm false sz up t n i
  | .ldrReg sz t n m s => memReg true sz t n m s
  | .strReg sz t n m s => memReg false sz t n m s
  | .pushMask mask => stack 0x92 mask
  | .popMask mask => stack 0x8b mask
  | .b z => branch 14 10 z
  | .bCond c z =>
    if c = .al then .error "A32: use b for unconditional branches"
    else branch c.encoding 10 z
  | .bl z => branch 14 11 z
  | .bx m => .ok (normal 14 0x12 (pack 16 0xfff1 m.encoding))
  | .blx m => .ok (normal 14 0x12 (pack 16 0xfff3 m.encoding))
  | .ldrex sz t n => .ok (regOp (exclusiveOp sz + 1) n.encoding t.encoding 0xf9 15)
  | .strex sz d t n =>
    if d = t ∨ d = n then .error "A32: STREX status register aliases an operand"
    else .ok (regOp (exclusiveOp sz) n.encoding d.encoding 0xf9 t.encoding)
  | .clrex => .ok 0xf57ff01f
  | .dmbCp15 t => .ok (fields 14 0xe0 7 t.encoding 0xfba)
  | .dsbCp15 t => .ok (fields 14 0xe0 7 t.encoding 0xf9a)
  | .isbCp15 t => .ok (fields 14 0xe0 7 t.encoding 0xf95)
  | .nop => .ok 0xe320f000
  | .yield => .ok 0xe320f001
  | .svc i =>
    if i < 0x1000000 then .ok (wide 14 15 i) else .error "A32: SVC immediate out of range"
  | .bkpt i =>
    if i < 65536 then .ok (normal 14 0x12 (pack 16 (pack 16 (i / 16) 7) (i % 16)))
    else .error "A32: BKPT immediate out of range"

namespace Arm32

theorem pack_lt {r hi lo limit : Nat} (a : lo < r) (b : hi < limit / r) :
    pack r hi lo < limit := by
  have c := Nat.add_lt_add_right a (r * hi)
  rw [Nat.add_comm r, ← Nat.mul_succ] at c
  exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.mul_le_mul_left r b) (Nat.mul_div_le limit r))

private theorem wide_lt {c major payload : Nat} (a : c < 16) (b : major < 16)
    (e : payload < 0x1000000) : wide c major payload < 2 ^ 32 :=
  pack_lt e (pack_lt b a)

private theorem normal_lt {c op payload : Nat} (a : c < 16) (b : op < 256)
    (e : payload < 0x100000) : normal c op payload < 2 ^ 32 :=
  wide_lt a (by omega) (pack_lt e (Nat.mod_lt _ (by decide)))

private theorem fields_lt {c op n d u : Nat} (a : c < 16) (b : op < 256)
    (x : n < 16) (y : d < 16) (e : u < 4096) : fields c op n d u < 2 ^ 32 :=
  normal_lt a b (pack_lt e (pack_lt y x))

private theorem regOp_lt {op n d tag m : Nat} (b : op < 256)
    (x : n < 16) (y : d < 16) (t : tag < 256) (z : m < 16) :
    regOp op n d tag m < 2 ^ 32 :=
  fields_lt (by decide) b x y (pack_lt z t)

private theorem immediate_lt {c op n d r i w : Nat} (a : c < 16) (b : op < 256)
    (x : n < 16) (y : d < 16) (h : immediate c op n d r i = .ok w) : w < 2 ^ 32 := by
  unfold immediate at h
  split at h
  · rename_i e
    cases h
    exact fields_lt a b x y (pack_lt e.2 e.1)
  · contradiction

private theorem shift_lt {op n d code m s w : Nat} {limit : Nat} (a : op < 256)
    (x : n < 16) (y : d < 16) (b : code < 8) (z : m < 16)
    (h : shiftImm op n d code m s limit = .ok w) : w < 2 ^ 32 := by
  unfold shiftImm at h
  split at h
  · cases h
    exact regOp_lt a x y (pack_lt b (Nat.mod_lt _ (by decide))) z
  · contradiction

private theorem memImm_lt {load up : Bool} {sz : Arm32MemSize} {t : Arm32ValReg}
    {n : Arm32Reg} {i w : Nat} (h : memImm load sz up t n i = .ok w) : w < 2 ^ 32 := by
  unfold memImm at h
  dsimp only at h
  have := load.toNat_lt
  split at h
  · split at h
    · cases h
      exact regOp_lt (by split <;> omega) n.encoding_lt t.encoding_lt
        (pack_lt (by decide) (by change i / 16 < 16; omega)) (Nat.mod_lt _ (by decide))
    · contradiction
  · split at h
    · cases h
      exact fields_lt (by decide) (by split <;> split <;> omega) n.encoding_lt t.encoding_lt ‹_›
    · contradiction

private theorem memReg_lt {load : Bool} {sz : Arm32MemSize} {t m : Arm32ValReg}
    {n : Arm32Reg} {s w : Nat} (h : memReg load sz t n m s = .ok w) : w < 2 ^ 32 := by
  unfold memReg at h
  have := load.toNat_lt
  split at h
  · split at h
    · cases h
      exact regOp_lt (by omega) n.encoding_lt t.encoding_lt (by decide) m.encoding_lt
    · contradiction
  · split at h
    · cases h
      exact regOp_lt (by split <;> omega) n.encoding_lt t.encoding_lt
        (pack_lt (by decide) (by change s < 32; omega)) m.encoding_lt
    · contradiction

private theorem branch_lt {c major w : Nat} {z : Int} (a : c < 16) (b : major < 16)
    (h : branch c major z = .ok w) : w < 2 ^ 32 := by
  unfold branch at h
  split at h
  · cases h
    exact wide_lt a b (signedBits_lt ‹_›)
  · contradiction

private theorem cond_lt (c : Arm32Cond) : c.encoding < 16 :=
  Nat.lt_trans c.encoding_lt (by decide)

end Arm32

local macro "nibble" : tactic => `(tactic|
  (first | exact Arm32ValReg.encoding_lt _ | exact Arm32Reg.encoding_lt _
         | exact cond_lt _ | decide))


theorem encodeArm32Word_lt {i : Arm32Instr} {w : Nat} (h : encodeArm32Word i = .ok w) :
    w < 2 ^ 32 := by
  cases i with
  | movImm | mvnImm | addImm | addsImm | subImm | subsImm | rsbImm | orrImm
  | addPcImm | cmpImm | tstImm =>
    rw [encodeArm32Word] at h
    exact immediate_lt (by nibble) (by decide) (by nibble) (by nibble) h
  | addRegLsl | lslImm | lsrImm | asrImm | rorImm =>
    rw [encodeArm32Word] at h
    exact shift_lt (by decide) (by nibble) (by nibble) (by decide) (by nibble) h
  | movReg c d m =>
    rw [encodeArm32Word] at h
    cases h
    exact fields_lt (cond_lt c) (by decide) (by decide) d.encoding_lt
      (pack_lt m.encoding_lt (by decide))
  | mvnReg | addReg | addsReg | subReg | subsReg | andReg | orrReg | eorReg | bicReg
  | cmpReg | tstReg | uxtb | uxth | sxtb | sxth | clz | rev | rev16 =>
    rw [encodeArm32Word] at h
    cases h
    exact regOp_lt (by decide) (by nibble) (by nibble) (by decide) (by nibble)
  | mul | lslReg | lsrReg | asrReg | rorReg =>
    rw [encodeArm32Word] at h
    cases h
    exact regOp_lt (by decide) (by nibble) (by nibble)
      (pack_lt (by decide) (Arm32ValReg.encoding_lt _)) (by nibble)
  | umull lo hi n m | smull lo hi n m =>
    rw [encodeArm32Word, longMul] at h
    split at h
    · contradiction
    · cases h
      exact regOp_lt (by decide) hi.encoding_lt lo.encoding_lt
        (pack_lt (by decide) m.encoding_lt) n.encoding_lt
  | ldrImm | strImm => rw [encodeArm32Word] at h; exact memImm_lt h
  | ldrReg | strReg => rw [encodeArm32Word] at h; exact memReg_lt h
  | pushMask | popMask =>
    rw [encodeArm32Word, stack] at h
    split at h
    · rename_i e
      cases h
      exact normal_lt (by decide) (by decide) (pack_lt e.2.1 (by decide))
    · contradiction
  | bx m | blx m =>
    rw [encodeArm32Word] at h
    cases h
    exact normal_lt (by decide) (by decide) (pack_lt m.encoding_lt (by decide))
  | b | bl => rw [encodeArm32Word] at h; exact branch_lt (by decide) (by decide) h
  | bCond c =>
    rw [encodeArm32Word] at h
    split at h
    · contradiction
    · exact branch_lt (cond_lt c) (by decide) h
  | ldrex sz t n =>
    rw [encodeArm32Word] at h
    cases h
    exact regOp_lt (by cases sz <;> decide) n.encoding_lt t.encoding_lt (by decide) (by decide)
  | strex sz d t n =>
    rw [encodeArm32Word] at h
    split at h
    · contradiction
    · cases h
      exact regOp_lt (by cases sz <;> decide) n.encoding_lt d.encoding_lt (by decide) t.encoding_lt
  | clrex | nop | yield => rw [encodeArm32Word] at h; cases h; decide
  | dmbCp15 t | dsbCp15 t | isbCp15 t =>
    rw [encodeArm32Word] at h
    cases h
    exact fields_lt (by decide) (by decide) (by decide) t.encoding_lt (by decide)
  | svc =>
    rw [encodeArm32Word] at h
    split at h
    · cases h
      exact wide_lt (by decide) (by decide) ‹_›
    · contradiction
  | bkpt i =>
    rw [encodeArm32Word] at h
    split at h
    · cases h
      exact normal_lt (by decide) (by decide) (pack_lt (Nat.mod_lt _ (by decide))
        (pack_lt (by decide) (by change i / 16 < 4096; omega)))
    · contradiction

def encodeArm32Bytes (i : Arm32Instr) : Except String (List UInt8) :=
  match encodeArm32Word i with
  | .error e => .error e
  | .ok w => .ok (encodeBytesNat 4 w)

theorem encodeArm32Bytes_length {i : Arm32Instr} {bs : List UInt8}
    (h : encodeArm32Bytes i = .ok bs) : bs.length = 4 := by
  unfold encodeArm32Bytes at h
  split at h
  · contradiction
  · cases h
    exact encodeBytesNat_length _ _

/-- Accumulate in reverse so a long function uses constant call stack. -/
def Arm32.emit : List Arm32Instr → List UInt8 → Except String (List UInt8)
  | [], rev => .ok rev.reverse
  | i :: rest, rev =>
    match encodeArm32Bytes i with
    | .error e => .error e
    | .ok bs => emit rest (bs.reverseAux rev)

def encodeArm32Words (is : List Arm32Instr) : Except String (List UInt8) := emit is []

inductive Arm32Item where
  | word (i : Arm32Instr)
  | symBranch (link : Bool) (target : Arm32RelocTarget)
  | symCond (c : Arm32Cond) (target : Arm32RelocTarget)
  | symPcAdd (lane : Nat) (rd : Arm32ValReg) (target : Arm32RelocTarget)
deriving DecidableEq, Repr

/-- Only the high byte reads PC. The other three add into the same register. -/
def Arm32Item.placeholder : Arm32Item → Arm32Instr
  | .word i => i
  | .symBranch link _ => if link then .bl 0 else .b 0
  | .symCond c _ => .bCond c 0
  | .symPcAdd 3 d _ => .addPcImm d 4 0
  | .symPcAdd 2 d _ => .addImm .al (.val d) (.val d) 8 0
  | .symPcAdd 1 d _ => .addImm .al (.val d) (.val d) 12 0
  | .symPcAdd _ d _ => .addImm .al (.val d) (.val d) 0 0

def Arm32Item.fixups (off : Nat) (rev : List Arm32Fixup) : Arm32Item → Except String (List Arm32Fixup)
  | .word _ => .ok rev
  | .symBranch link t => .ok (⟨off, if link then .call24 else .branch24, t⟩ :: rev)
  | .symCond _ t => .ok (⟨off, .cond24, t⟩ :: rev)
  | .symPcAdd 3 _ t => .ok (⟨off, .pcAdd3, t⟩ :: rev)
  | .symPcAdd 2 _ t => .ok (⟨off, .pcAdd2, t⟩ :: rev)
  | .symPcAdd 1 _ t => .ok (⟨off, .pcAdd1, t⟩ :: rev)
  | .symPcAdd 0 _ t => .ok (⟨off, .pcAdd0, t⟩ :: rev)
  | .symPcAdd _ _ _ => .error "A32: invalid PC-relative byte lane"

private def collectFixups : List Arm32Item → Nat → List Arm32Fixup → Except String (List Arm32Fixup)
  | [], _, rev => .ok rev.reverse
  | x :: xs, off, rev =>
    match x.fixups off rev with
    | .error e => .error e
    | .ok fs => collectFixups xs (off + 4) fs

def encodeArm32Items (items : List Arm32Item) : Except String Arm32Chunk :=
  match collectFixups items 0 [] with
  | .error e => .error e
  | .ok fs =>
    match encodeArm32Words (items.map Arm32Item.placeholder) with
    | .error e => .error e
    | .ok bs => .ok ⟨bs, fs⟩

end LambekBackend
