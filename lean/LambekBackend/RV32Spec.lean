import LambekSpec.Base

/-! Fixed-width Hazard3 instructions used by the backend. Register zero
is an ordinary operand in every format. ABI names are aliases only. -/
namespace LambekBackend
open LambekSpec

inductive RV32Reg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31
deriving DecidableEq, Repr

namespace RV32Reg

def encoding : RV32Reg → Nat
  | .x0 => 0 | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5
  | .x6 => 6 | .x7 => 7 | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11
  | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17
  | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23
  | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29
  | .x30 => 30 | .x31 => 31

def ofEncoding : Nat → Option RV32Reg
  | 0 => some .x0 | 1 => some .x1 | 2 => some .x2 | 3 => some .x3
  | 4 => some .x4 | 5 => some .x5 | 6 => some .x6 | 7 => some .x7
  | 8 => some .x8 | 9 => some .x9 | 10 => some .x10 | 11 => some .x11
  | 12 => some .x12 | 13 => some .x13 | 14 => some .x14 | 15 => some .x15
  | 16 => some .x16 | 17 => some .x17 | 18 => some .x18 | 19 => some .x19
  | 20 => some .x20 | 21 => some .x21 | 22 => some .x22 | 23 => some .x23
  | 24 => some .x24 | 25 => some .x25 | 26 => some .x26 | 27 => some .x27
  | 28 => some .x28 | 29 => some .x29 | 30 => some .x30 | 31 => some .x31
  | _ => none

theorem ofEncoding_encoding (r : RV32Reg) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : RV32Reg) : r.encoding < 32 := by
  cases r <;> decide

theorem encoding_injective {a b : RV32Reg} (h : a.encoding = b.encoding) : a = b := by
  have e := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at e
  exact Option.some.inj e

abbrev zero : RV32Reg := .x0
abbrev ra : RV32Reg := .x1
abbrev sp : RV32Reg := .x2
abbrev gp : RV32Reg := .x3
abbrev tp : RV32Reg := .x4
abbrev t0 : RV32Reg := .x5
abbrev t1 : RV32Reg := .x6
abbrev t2 : RV32Reg := .x7
abbrev s0 : RV32Reg := .x8
abbrev s1 : RV32Reg := .x9
abbrev a0 : RV32Reg := .x10
abbrev a1 : RV32Reg := .x11
abbrev a2 : RV32Reg := .x12
abbrev a3 : RV32Reg := .x13
abbrev a4 : RV32Reg := .x14
abbrev a5 : RV32Reg := .x15
abbrev a6 : RV32Reg := .x16
abbrev a7 : RV32Reg := .x17
abbrev s2 : RV32Reg := .x18
abbrev s3 : RV32Reg := .x19
abbrev s4 : RV32Reg := .x20
abbrev s5 : RV32Reg := .x21
abbrev s6 : RV32Reg := .x22
abbrev s7 : RV32Reg := .x23
abbrev s8 : RV32Reg := .x24
abbrev s9 : RV32Reg := .x25
abbrev s10 : RV32Reg := .x26
abbrev s11 : RV32Reg := .x27
abbrev t3 : RV32Reg := .x28
abbrev t4 : RV32Reg := .x29
abbrev t5 : RV32Reg := .x30
abbrev t6 : RV32Reg := .x31

end RV32Reg

inductive RV32Cond where
  | eq | ne | lt | ge | ltu | geu
deriving DecidableEq, Repr

namespace RV32Cond

def encoding : RV32Cond → Nat
  | .eq => 0 | .ne => 1 | .lt => 4 | .ge => 5 | .ltu => 6 | .geu => 7

def ofEncoding : Nat → Option RV32Cond
  | 0 => some .eq | 1 => some .ne | 4 => some .lt | 5 => some .ge
  | 6 => some .ltu | 7 => some .geu
  | _ => none

theorem ofEncoding_encoding (r : RV32Cond) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : RV32Cond) : r.encoding < 8 := by
  cases r <;> decide

def invert : RV32Cond → RV32Cond
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .ltu => .geu | .geu => .ltu

theorem invert_invert (c : RV32Cond) : c.invert.invert = c := by cases c <;> rfl

end RV32Cond

inductive RV32LoadKind where
  | lb | lh | lw | lbu | lhu
deriving DecidableEq, Repr

namespace RV32LoadKind

def encoding : RV32LoadKind → Nat
  | .lb => 0 | .lh => 1 | .lw => 2 | .lbu => 4 | .lhu => 5

def ofEncoding : Nat → Option RV32LoadKind
  | 0 => some .lb | 1 => some .lh | 2 => some .lw | 4 => some .lbu
  | 5 => some .lhu
  | _ => none

theorem ofEncoding_encoding (r : RV32LoadKind) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : RV32LoadKind) : r.encoding < 8 := by
  cases r <;> decide

end RV32LoadKind

inductive RV32StoreKind where
  | sb | sh | sw
deriving DecidableEq, Repr

namespace RV32StoreKind

def encoding : RV32StoreKind → Nat
  | .sb => 0 | .sh => 1 | .sw => 2

def ofEncoding : Nat → Option RV32StoreKind
  | 0 => some .sb | 1 => some .sh | 2 => some .sw
  | _ => none

theorem ofEncoding_encoding (r : RV32StoreKind) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : RV32StoreKind) : r.encoding < 8 := by
  cases r <;> decide

end RV32StoreKind

inductive RV32AmoOp where
  | swap | add | xor | and | or
deriving DecidableEq, Repr

namespace RV32AmoOp

def encoding : RV32AmoOp → Nat
  | .swap => 1 | .add => 0 | .xor => 4 | .and => 12 | .or => 8

def ofEncoding : Nat → Option RV32AmoOp
  | 1 => some .swap | 0 => some .add | 4 => some .xor | 12 => some .and
  | 8 => some .or
  | _ => none

theorem ofEncoding_encoding (r : RV32AmoOp) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : RV32AmoOp) : r.encoding < 32 := by
  cases r <;> decide

end RV32AmoOp

inductive RV32FenceKind where
  | rRw | rwW | wW | rwRw | iorw | pause
deriving DecidableEq, Repr

namespace RV32FenceKind

/-- Predecessor and successor masks, in I/O/R/W bit order. -/
def encoding : RV32FenceKind → Nat × Nat
  | .rRw => (2, 3) | .rwW => (3, 1) | .wW => (1, 1)
  | .rwRw => (3, 3) | .iorw => (15, 15) | .pause => (1, 0)

def ofEncoding (p : Nat × Nat) : Option RV32FenceKind :=
  match p.1 with
  | 1 => match p.2 with
    | 0 => some .pause | 1 => some .wW | _ => none
  | 2 => if p.2 = 3 then some .rRw else none
  | 3 => match p.2 with
    | 1 => some .rwW | 3 => some .rwRw | _ => none
  | 15 => if p.2 = 15 then some .iorw else none
  | _ => none

theorem ofEncoding_encoding (k : RV32FenceKind) : ofEncoding k.encoding = some k := by
  cases k <;> rfl

theorem pred_lt (k : RV32FenceKind) : k.encoding.1 < 16 := by cases k <;> decide
theorem succ_lt (k : RV32FenceKind) : k.encoding.2 < 16 := by cases k <;> decide

end RV32FenceKind

inductive RV32RelocTarget where
  | label (id : Nat)
  | pc (fid : FuncId) (idx : Nat)
  | func (fid : FuncId)
  | static (id : Nat) (byteOff : Int)
  | runtime (name : String)
  | extern (id : Nat) (name : String)
deriving DecidableEq, Repr

inductive RV32FixupKind where
  | jal20 | branch12 | hi20 | lo12I | pcrelHi20 | pcrelLo12I
deriving DecidableEq, Repr

structure RV32Fixup where
  off : Nat
  kind : RV32FixupKind
  target : RV32RelocTarget
deriving DecidableEq, Repr

structure RV32Chunk where
  bytes : List UInt8
  fixups : List RV32Fixup := []
deriving DecidableEq, Repr

inductive RV32Instr where
  | lui (rd : RV32Reg) (imm20 : Nat)
  | auipc (rd : RV32Reg) (imm20 : Nat)
  -- JAL and conditional branches count signed halfwords from the current PC.
  -- JALR and memory operations use signed byte offsets.
  | jal (rd : RV32Reg) (imm20 : Int)
  | jalr (rd rs1 : RV32Reg) (imm12 : Int)
  | bCond (c : RV32Cond) (rs1 rs2 : RV32Reg) (imm12 : Int)
  | ebreak
  | load (k : RV32LoadKind) (rd rs1 : RV32Reg) (imm12 : Int)
  | store (k : RV32StoreKind) (rs1 rs2 : RV32Reg) (imm12 : Int)
  | addi (rd rs1 : RV32Reg) (imm12 : Int)
  | sltiu (rd rs1 : RV32Reg) (imm12 : Int)
  | xori (rd rs1 : RV32Reg) (imm12 : Int)
  | ori (rd rs1 : RV32Reg) (imm12 : Int)
  | andi (rd rs1 : RV32Reg) (imm12 : Int)
  | slli (rd rs1 : RV32Reg) (shamt : Nat)
  | srli (rd rs1 : RV32Reg) (shamt : Nat)
  | srai (rd rs1 : RV32Reg) (shamt : Nat)
  | rori (rd rs1 : RV32Reg) (shamt : Nat)
  | add (rd rs1 rs2 : RV32Reg)
  | sub (rd rs1 rs2 : RV32Reg)
  | sll (rd rs1 rs2 : RV32Reg)
  | slt (rd rs1 rs2 : RV32Reg)
  | sltu (rd rs1 rs2 : RV32Reg)
  | xor (rd rs1 rs2 : RV32Reg)
  | srl (rd rs1 rs2 : RV32Reg)
  | sra (rd rs1 rs2 : RV32Reg)
  | or (rd rs1 rs2 : RV32Reg)
  | and (rd rs1 rs2 : RV32Reg)
  | mul (rd rs1 rs2 : RV32Reg)
  | mulh (rd rs1 rs2 : RV32Reg)
  | mulhu (rd rs1 rs2 : RV32Reg)
  | div (rd rs1 rs2 : RV32Reg)
  | divu (rd rs1 rs2 : RV32Reg)
  | rem (rd rs1 rs2 : RV32Reg)
  | remu (rd rs1 rs2 : RV32Reg)
  | sh1add (rd rs1 rs2 : RV32Reg)
  | sh2add (rd rs1 rs2 : RV32Reg)
  | sh3add (rd rs1 rs2 : RV32Reg)
  | rol (rd rs1 rs2 : RV32Reg)
  | ror (rd rs1 rs2 : RV32Reg)
  | clz (rd rs1 : RV32Reg)
  | ctz (rd rs1 : RV32Reg)
  | cpop (rd rs1 : RV32Reg)
  | sextB (rd rs1 : RV32Reg)
  | sextH (rd rs1 : RV32Reg)
  | rev8 (rd rs1 : RV32Reg)
  | zextH (rd rs1 : RV32Reg)
  | lrW (aq rl : Bool) (rd rs1 : RV32Reg)
  | scW (aq rl : Bool) (rd rs1 rs2 : RV32Reg)
  | amoW (op : RV32AmoOp) (aq rl : Bool) (rd rs1 rs2 : RV32Reg)
  | fence (k : RV32FenceKind)
  | fenceI
deriving DecidableEq, Repr

/-- I-format instructions that can consume an absolute low relocation. -/
inductive RV32Lo12Op where
  | addi | lw | jalr
deriving DecidableEq, Repr

inductive RV32Item where
  | word (i : RV32Instr)
  | symJal (rd : RV32Reg) (t : RV32RelocTarget)
  | symBranch (c : RV32Cond) (rs1 rs2 : RV32Reg) (t : RV32RelocTarget)
  | symHi20 (rd : RV32Reg) (t : RV32RelocTarget)
  | symLo12I (op : RV32Lo12Op) (rd rs1 : RV32Reg) (t : RV32RelocTarget)
  | symPcrelHi20 (rd : RV32Reg) (t : RV32RelocTarget)
  -- Paired with the AUIPC at the preceding word.
  | symPcrelLo12I (rd rs1 : RV32Reg) (t : RV32RelocTarget)
deriving DecidableEq, Repr

end LambekBackend
