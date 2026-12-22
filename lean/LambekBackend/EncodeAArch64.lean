import LambekBackend.AArch64Spec

/-! ARM DDI 0487B.a, C4 and C6. The outer split is at bit 26 so that
B/BL can use the entire low field. Other classes refine it at bit 24.
Within each class, fields are written from most to least significant. -/
namespace LambekBackend
open LambekSpec

namespace A64

/-- Concatenate high and low fields, with the low field in radix r. -/
@[inline] def pack (r hi lo : Nat) := lo + r * hi

@[inline] def header (op top payload : Nat) :=
  pack 0x4000000 (pack 8 top (op / 4)) (pack 0x1000000 (op % 4) payload)

@[inline] def sfOp (w : A64Width) (op : Nat) := pack 4 w.sf op
@[inline] def sizeOp (s : A64MemSize) (op : Nat) := pack 2 s.encoding op
@[inline] def regs (n d : Nat) := pack 32 n d

def signedBits (half : Nat) (d : Int) : Nat :=
  if d < 0 then (d + ↑(half + half)).toNat else d.toNat

def fits (half : Nat) (d : Int) : Prop := - (half : Int) ≤ d ∧ d < (half : Int)
instance (half : Nat) (d : Int) : Decidable (fits half d) :=
  inferInstanceAs (Decidable (- (half : Int) ≤ d ∧ d < (half : Int)))

def halfwords : A64Width → Nat
  | .w32 => 2 | .w64 => 4

def bits : A64Width → Nat
  | .w32 => 32 | .w64 => 64

@[inline] def aluImm (w : A64Width) (op d : Nat) (n : A64BaseReg) (i : Nat)
    (sh : Bool) : Except String Nat :=
  if i < 4096 then
    .ok (header 0x11 (sfOp w op) (pack 0x400000 sh.toNat (pack 1024 i (regs n.encoding d))))
  else .error "A64: unsigned 12-bit immediate out of range"

@[inline] def move (w : A64Width) (op : Nat) (d : A64ValReg) (i hw : Nat) : Except String Nat :=
  if i < 65536 ∧ hw < halfwords w then
    .ok (header 0x12 (sfOp w op) (pack 0x800000 1 (pack 0x200000 hw (pack 32 i d.encoding))))
  else .error "A64: invalid move immediate or halfword"

@[inline] def address (page : Nat) (d : A64ValReg) (i : Int) : Except String Nat :=
  if fits 1048576 i then
    let u := signedBits 1048576 i
    .ok (header 0x10 (pack 4 page (u % 4)) (pack 32 (u / 4) d.encoding))
  else .error "A64: signed 21-bit address out of range"

-- [23:21] | Rm | [15:10] | Rn | Rd
@[inline] def regOp (op top mode m sub n d : Nat) : Except String Nat :=
  .ok (header op top (pack 0x200000 mode (pack 65536 m (pack 1024 sub (regs n d)))))

@[inline] def aluReg (op : Nat) (w : A64Width) (tag mode sub : Nat)
    (d n m : A64ValReg) : Except String Nat :=
  regOp op (sfOp w tag) mode m.encoding sub n.encoding d.encoding

@[inline] def bitfield (w : A64Width) (op : Nat) (d n : A64ValReg) (r s : Nat) :
    Except String Nat :=
  if r < bits w ∧ s < bits w then
    .ok (header 0x13 (sfOp w op) (pack 0x400000 w.sf
      (pack 65536 r (pack 1024 s (regs n.encoding d.encoding)))))
  else .error "A64: bitfield immediate exceeds operand width"

@[inline] def uoff (sz : A64MemSize) (op : Nat) (t : A64ValReg) (n : A64BaseReg)
    (i : Nat) : Except String Nat :=
  if i < 4096 then
    .ok (header 0x19 (sizeOp sz 1) (pack 0x400000 op (pack 1024 i (regs n.encoding t.encoding))))
  else .error "A64: unsigned 12-bit offset out of range"

@[inline] def unscaled (sz : A64MemSize) (op : Nat) (t : A64ValReg) (n : A64BaseReg)
    (i : Int) : Except String Nat :=
  if fits 256 i then
    .ok (header 0x18 (sizeOp sz 1) (pack 0x200000 op
      (pack 4096 (signedBits 256 i) (regs n.encoding t.encoding))))
  else .error "A64: signed 9-bit offset out of range"

@[inline] def pair (op mode : Nat) (t t2 : A64ValReg) (n : A64BaseReg) (i : Int) :
    Except String Nat :=
  if fits 64 i then
    .ok (header op 5 (pack 0x400000 mode (pack 32768 (signedBits 64 i)
      (pack 1024 t2.encoding (regs n.encoding t.encoding)))))
  else .error "A64: signed 7-bit pair offset out of range"

@[inline] def branch (op : Nat) (i : Int) : Except String Nat :=
  if fits 33554432 i then .ok (pack 0x4000000 (pack 8 op 5) (signedBits 33554432 i))
  else .error "A64: signed 26-bit branch out of range"

@[inline] def condBranch (op top rt : Nat) (i : Int) : Except String Nat :=
  if fits 262144 i then .ok (header op top (pack 32 (signedBits 262144 i) rt))
  else .error "A64: signed 19-bit branch out of range"

@[inline] def exception (op low i : Nat) : Except String Nat :=
  if i < 65536 then .ok (header 0x14 6 (pack 0x200000 op (pack 32 i low)))
  else .error "A64: unsigned 16-bit exception immediate out of range"

end A64
open A64

def encodeWord : A64Instr → Except String Nat
  | .addImm w d n i sh => aluImm w 0 d.encoding n i sh
  | .subImm w d n i sh => aluImm w 2 d.encoding n i sh
  | .addsImm w d n i sh => aluImm w 1 d.encoding n i sh
  | .subsImm w d n i sh => aluImm w 3 d.encoding n i sh
  | .movz w d i h => move w 2 d i h
  | .movk w d i h => move w 3 d i h
  | .movn w d i h => move w 0 d i h
  | .adr d i => address 0 d i
  | .adrp d i => address 1 d i
  | .addReg w d n m => aluReg 0x0b w 0 0 0 d n m
  | .subReg w d n m => aluReg 0x0b w 2 0 0 d n m
  | .addsReg w d n m => aluReg 0x0b w 1 0 0 d n m
  | .subsReg w d n m => aluReg 0x0b w 3 0 0 d n m
  | .andReg w d n m => aluReg 0x0a w 0 0 0 d n m
  | .andsReg w d n m => aluReg 0x0a w 3 0 0 d n m
  | .orrReg w d n m => aluReg 0x0a w 1 0 0 d n m
  | .eorReg w d n m => aluReg 0x0a w 2 0 0 d n m
  | .ornReg w d n m => aluReg 0x0a w 1 1 0 d n m
  | .lslv w d n m => aluReg 0x1a w 0 6 8 d n m
  | .lsrv w d n m => aluReg 0x1a w 0 6 9 d n m
  | .asrv w d n m => aluReg 0x1a w 0 6 10 d n m
  | .rorv w d n m => aluReg 0x1a w 0 6 11 d n m
  | .udiv w d n m => aluReg 0x1a w 0 6 2 d n m
  | .sdiv w d n m => aluReg 0x1a w 0 6 3 d n m
  | .clz b d n => regOp 0x1a (pack 4 b.toNat 2) 6 0 4 n.encoding d.encoding
  | .rbit b d n => regOp 0x1a (pack 4 b.toNat 2) 6 0 0 n.encoding d.encoding
  | .rev b d n => regOp 0x1a (pack 4 b.toNat 2) 6 0 (if b then 3 else 2) n.encoding d.encoding
  | .rev16 b d n => regOp 0x1a (pack 4 b.toNat 2) 6 0 1 n.encoding d.encoding
  | .umulh d n m => regOp 0x1b 4 6 m.encoding 31 n.encoding d.encoding
  | .smulh d n m => regOp 0x1b 4 2 m.encoding 31 n.encoding d.encoding
  | .madd w d n m a => aluReg 0x1b w 0 0 (pack 32 0 a.encoding) d n m
  | .msub w d n m a => aluReg 0x1b w 0 0 (pack 32 1 a.encoding) d n m
  | .sbfm w d n r s => bitfield w 0 d n r s
  | .ubfm w d n r s => bitfield w 2 d n r s
  | .csel w c d n m => aluReg 0x1a w 0 4 (pack 4 c.encoding 0) d n m
  | .csinc w c d n m => aluReg 0x1a w 0 4 (pack 4 c.encoding 1) d n m
  | .addExtSp d n m => regOp 0x0b 4 1 m.encoding 24 n.encoding d.encoding
  | .ldrUoff s t n i => uoff s 1 t n i
  | .strUoff s t n i => uoff s 0 t n i
  | .ldrswUoff t n i => uoff .w32 2 t n i
  | .ldur s t n i => unscaled s 2 t n i
  | .stur s t n i => unscaled s 0 t n i
  | .ldrReg s t n m => regOp 0x18 (sizeOp s 1) 3 m.encoding 26 n.encoding t.encoding
  | .strReg s t n m => regOp 0x18 (sizeOp s 1) 1 m.encoding 26 n.encoding t.encoding
  | .stpOff t u n i => pair 9 0 t u n i
  | .ldpOff t u n i => pair 9 1 t u n i
  | .stpPre t u n i => pair 9 2 t u n i
  | .ldpPost t u n i => pair 8 3 t u n i
  | .b i => branch 0 i
  | .bl i => branch 4 i
  | .bCond c i => condBranch 0x14 2 c.encoding i
  | .cbz w t i => condBranch 0x14 (sfOp w 1) t.encoding i
  | .cbnz w t i => condBranch 0x15 (sfOp w 1) t.encoding i
  | .br n => regOp 0x16 6 0 31 0 n.encoding 0
  | .blr n => regOp 0x16 6 1 31 0 n.encoding 0
  | .ret n => regOp 0x16 6 2 31 0 n.encoding 0
  -- size | 001000 | o2 L o1 | Rs | o0 Rt2 | Rn | Rt
  | .ldar s t n => regOp 8 (sizeOp s 0) 6 31 63 n.encoding t.encoding
  | .stlr s t n => regOp 8 (sizeOp s 0) 4 31 63 n.encoding t.encoding
  | .ldxr s a t n => regOp 8 (sizeOp s 0) 2 31 (pack 32 a.toNat 31) n.encoding t.encoding
  | .stxr s r u t n => regOp 8 (sizeOp s 0) 0 u.encoding (pack 32 r.toNat 31) n.encoding t.encoding
  | .ldxp a t u n => regOp 8 6 3 31 (pack 32 a.toNat u.encoding) n.encoding t.encoding
  | .stxp r s t u n => regOp 8 6 1 s.encoding (pack 32 r.toNat u.encoding) n.encoding t.encoding
  | .dmb opt => .ok (header 0x15 6 (pack 4096 0x033 (pack 256 opt.encoding 0xbf)))
  | .isb => .ok (header 0x15 6 0x033fdf)
  | .yield => .ok (header 0x15 6 0x03203f)
  | .nop => .ok (header 0x15 6 0x03201f)
  | .svc i => exception 0 1 i
  | .brk i => exception 1 0 i

def A64.encodeInstr (i : A64Instr) : Except String (List UInt8) :=
  match encodeWord i with
  | .error e => .error e
  | .ok w => .ok (encodeBytesNat 4 w)

export A64 (encodeInstr)

/-- Accumulate in reverse so a long function uses constant call stack. -/
def A64.emit : List A64Instr → List UInt8 → Except String (List UInt8)
  | [], rev => .ok rev.reverse
  | i :: rest, rev =>
    match A64.encodeInstr i with
    | .error e => .error e
    | .ok bs => emit rest (bs.reverseAux rev)

def encodeWords (is : List A64Instr) : Except String (List UInt8) := emit is []

inductive A64Item where
  | raw (i : A64Instr)
  | symBranch (link : Bool) (t : A64RelocTarget)
  | symCond (cond : A64Cond) (t : A64RelocTarget)
  | symCbz (w : A64Width) (nz : Bool) (rt : A64ValReg) (t : A64RelocTarget)
  | symAdrp (rd : A64Reg) (t : A64RelocTarget)
  | symAddLo12 (rd rn : A64Reg) (t : A64RelocTarget)
deriving DecidableEq, Repr

def A64Item.placeholder : A64Item → A64Instr
  | .raw i => i
  | .symBranch link _ => if link then .bl 0 else .b 0
  | .symCond c _ => .bCond c 0
  | .symCbz w nz t _ => if nz then .cbnz w t 0 else .cbz w t 0
  | .symAdrp d _ => .adrp (.reg d) 0
  | .symAddLo12 d n _ => .addImm .w64 (.reg d) (.reg n) 0 false

def A64Item.fixups (off : Nat) (rev : List A64Fixup) : A64Item → List A64Fixup
  | .raw _ => rev
  | .symBranch _ t => ⟨off, .branch26, t⟩ :: rev
  | .symCond _ t | .symCbz _ _ _ t => ⟨off, .cond19, t⟩ :: rev
  | .symAdrp _ t => ⟨off, .adrp21, t⟩ :: rev
  | .symAddLo12 _ _ t => ⟨off, .addLo12, t⟩ :: rev

private def collectFixups : List A64Item → Nat → List A64Fixup → List A64Fixup
  | [], _, rev => rev.reverse
  | x :: xs, off, rev => collectFixups xs (off + 4) (x.fixups off rev)

def encodeItems (items : List A64Item) : Except String A64Chunk :=
  match encodeWords (items.map A64Item.placeholder) with
  | .error e => .error e
  | .ok bs => .ok ⟨bs, collectFixups items 0 []⟩

/- Replace fields even on previously patched words. The linker checks range
and alignment before supplying the unsigned two's-complement field value.
Branch deltas count words. ADRP deltas count 4096-byte pages regardless
of the kernel page granule. ADD takes the low 12 bits of a byte address. -/
def patchBranch26 (word imm26 : Nat) : Nat :=
  pack 0x4000000 (word / 0x4000000) (imm26 % 0x4000000)

def patchCond19 (word imm19 : Nat) : Nat :=
  pack 0x1000000 (word / 0x1000000) (pack 32 (imm19 % 0x80000) (word % 32))

def patchAdrp21 (word imm21 : Nat) : Nat :=
  pack 0x20000000 (pack 4 (word / 0x80000000) (imm21 % 4))
    (pack 0x1000000 (word / 0x1000000 % 32) (pack 32 (imm21 / 4 % 0x80000) (word % 32)))

def patchAddLo12 (word addr : Nat) : Nat :=
  pack 0x400000 (word / 0x400000) (pack 1024 (addr % 4096) (word % 1024))

end LambekBackend
