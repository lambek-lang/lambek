import LambekSpec.Base

/-! ARMv6KZ A32 instructions. The register types exclude PC
and admit SP only at operand positions that allow it. -/
namespace LambekBackend
open LambekSpec

inductive Arm32ValReg where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7
  | r8 | r9 | r10 | r11 | r12 | lr
deriving DecidableEq, Repr

namespace Arm32ValReg

def encoding : Arm32ValReg → Nat
  | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .r4 => 4 | .r5 => 5
  | .r6 => 6 | .r7 => 7 | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .lr => 14

def ofEncoding : Nat → Option Arm32ValReg
  | 0 => some .r0 | 1 => some .r1 | 2 => some .r2 | 3 => some .r3
  | 4 => some .r4 | 5 => some .r5 | 6 => some .r6 | 7 => some .r7
  | 8 => some .r8 | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 14 => some .lr
  | _ => none

theorem ofEncoding_encoding (r : Arm32ValReg) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : Arm32ValReg) : r.encoding < 16 := by
  cases r <;> decide

theorem encoding_ne_13 (r : Arm32ValReg) : r.encoding ≠ 13 := by cases r <;> decide
theorem encoding_ne_15 (r : Arm32ValReg) : r.encoding ≠ 15 := by cases r <;> decide

theorem encoding_injective {a b : Arm32ValReg} (h : a.encoding = b.encoding) : a = b := by
  have e := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at e
  exact Option.some.inj e

end Arm32ValReg

inductive Arm32Reg where
  | val (r : Arm32ValReg)
  | sp
deriving DecidableEq, Repr

namespace Arm32Reg

def encoding : Arm32Reg → Nat
  | .val r => r.encoding
  | .sp => 13

def ofEncoding (n : Nat) : Option Arm32Reg :=
  if n = 13 then some .sp else (Arm32ValReg.ofEncoding n).map val

theorem ofEncoding_encoding (r : Arm32Reg) : ofEncoding r.encoding = some r := by
  cases r with
  | val r => simp only [encoding, ofEncoding, ite_eq_right r.encoding_ne_13,
      Arm32ValReg.ofEncoding_encoding, Option.map_some]
  | sp => rfl

theorem encoding_lt (r : Arm32Reg) : r.encoding < 16 := by
  cases r with
  | val r => exact r.encoding_lt
  | sp => decide

theorem encoding_ne_15 (r : Arm32Reg) : r.encoding ≠ 15 := by
  cases r with
  | val r => exact r.encoding_ne_15
  | sp => decide

theorem encoding_injective {a b : Arm32Reg} (h : a.encoding = b.encoding) : a = b := by
  have e := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at e
  exact Option.some.inj e

end Arm32Reg

inductive Arm32Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le | al
deriving DecidableEq, Repr

namespace Arm32Cond

def encoding : Arm32Cond → Nat
  | .eq => 0 | .ne => 1 | .cs => 2 | .cc => 3 | .mi => 4 | .pl => 5
  | .vs => 6 | .vc => 7 | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11
  | .gt => 12 | .le => 13 | .al => 14

def ofEncoding : Nat → Option Arm32Cond
  | 0 => some .eq | 1 => some .ne | 2 => some .cs | 3 => some .cc
  | 4 => some .mi | 5 => some .pl | 6 => some .vs | 7 => some .vc
  | 8 => some .hi | 9 => some .ls | 10 => some .ge | 11 => some .lt
  | 12 => some .gt | 13 => some .le | 14 => some .al
  | _ => none

theorem ofEncoding_encoding (r : Arm32Cond) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : Arm32Cond) : r.encoding < 15 := by
  cases r <;> decide

theorem encoding_injective {a b : Arm32Cond} (h : a.encoding = b.encoding) : a = b := by
  have e := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at e
  exact Option.some.inj e

/-- Only conditional predicates have a representable complement. -/
def invert : Arm32Cond → Arm32Cond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt | .al => .al

theorem invert_invert (c : Arm32Cond) : c.invert.invert = c := by cases c <;> rfl

theorem invert_ne_al {c : Arm32Cond} (h : c ≠ .al) : c.invert ≠ .al := by
  cases c <;> first | contradiction | decide

end Arm32Cond

abbrev Arm32BranchCond := {c : Arm32Cond // c ≠ .al}

def Arm32BranchCond.invert (c : Arm32BranchCond) : Arm32BranchCond :=
  ⟨c.val.invert, Arm32Cond.invert_ne_al c.property⟩

theorem Arm32BranchCond.invert_invert (c : Arm32BranchCond) : c.invert.invert = c :=
  Subtype.ext (Arm32Cond.invert_invert c.val)

inductive Arm32MemSize where
  | b8 | h16 | w32
deriving DecidableEq, Repr

namespace Arm32MemSize

def encoding : Arm32MemSize → Nat
  | .b8 => 0 | .h16 => 1 | .w32 => 2

def ofEncoding : Nat → Option Arm32MemSize
  | 0 => some .b8 | 1 => some .h16 | 2 => some .w32
  | _ => none

theorem ofEncoding_encoding (r : Arm32MemSize) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : Arm32MemSize) : r.encoding < 4 := by
  cases r <;> decide

end Arm32MemSize

inductive Arm32RelocTarget where
  | label (id : Nat)
  | pc (fid : FuncId) (idx : Nat)
  | func (fid : FuncId)
  | static (id : Nat) (byteOff : Int)
  | runtime (name : String)
  | extern (id : Nat) (name : String)
deriving DecidableEq, Repr

inductive Arm32FixupKind where
  | branch24 | cond24 | call24 | pcAdd3 | pcAdd2 | pcAdd1 | pcAdd0
deriving DecidableEq, Repr

structure Arm32Fixup where
  off : Nat
  kind : Arm32FixupKind
  target : Arm32RelocTarget
deriving DecidableEq, Repr

structure Arm32Chunk where
  bytes : List UInt8
  fixups : List Arm32Fixup := []
deriving DecidableEq, Repr

inductive Arm32Instr where
  -- Preserve the rotation field even when several encodings denote the same value.
  | movReg (c : Arm32Cond) (rd rm : Arm32Reg)
  | movImm (c : Arm32Cond) (rd : Arm32ValReg) (rot4 imm8 : Nat)
  | mvnReg (rd rm : Arm32ValReg)
  | mvnImm (rd : Arm32ValReg) (rot4 imm8 : Nat)
  | addReg (rd rn rm : Arm32ValReg)
  | addsReg (rd rn rm : Arm32ValReg)
  | subReg (rd rn rm : Arm32ValReg)
  | subsReg (rd rn rm : Arm32ValReg)
  | andReg (rd rn rm : Arm32ValReg)
  | orrReg (rd rn rm : Arm32ValReg)
  | eorReg (rd rn rm : Arm32ValReg)
  | bicReg (rd rn rm : Arm32ValReg)
  -- A zero shift belongs to addReg.
  | addRegLsl (rd rn rm : Arm32ValReg) (shift5 : Nat)
  | addImm (c : Arm32Cond) (rd rn : Arm32Reg) (rot4 imm8 : Nat)
  | addsImm (rd rn : Arm32ValReg) (rot4 imm8 : Nat)
  | subImm (rd rn : Arm32Reg) (rot4 imm8 : Nat)
  | subsImm (rd rn : Arm32ValReg) (rot4 imm8 : Nat)
  | rsbImm (rd rn : Arm32ValReg) (rot4 imm8 : Nat)
  | orrImm (rd rn : Arm32ValReg) (rot4 imm8 : Nat)
  | addPcImm (rd : Arm32ValReg) (rot4 imm8 : Nat)
  | cmpReg (rn rm : Arm32ValReg)
  | cmpImm (rn : Arm32ValReg) (rot4 imm8 : Nat)
  | tstReg (rn rm : Arm32ValReg)
  | tstImm (rn : Arm32ValReg) (rot4 imm8 : Nat)
  | mul (rd rn rm : Arm32ValReg)
  | umull (rdLo rdHi rn rm : Arm32ValReg)
  | smull (rdLo rdHi rn rm : Arm32ValReg)
  -- LSL #0 belongs to movReg. LSR and ASR interpret a zero field as 32.
  | lslImm (rd rm : Arm32ValReg) (n : Nat)
  | lsrImm (rd rm : Arm32ValReg) (n : Nat)
  | asrImm (rd rm : Arm32ValReg) (n : Nat)
  | rorImm (rd rm : Arm32ValReg) (n : Nat)
  | lslReg (rd rn rm : Arm32ValReg)
  | lsrReg (rd rn rm : Arm32ValReg)
  | asrReg (rd rn rm : Arm32ValReg)
  | rorReg (rd rn rm : Arm32ValReg)
  | uxtb (rd rm : Arm32ValReg)
  | uxth (rd rm : Arm32ValReg)
  | sxtb (rd rm : Arm32ValReg)
  | sxth (rd rm : Arm32ValReg)
  | clz (rd rm : Arm32ValReg)
  | rev (rd rm : Arm32ValReg)
  | rev16 (rd rm : Arm32ValReg)
  | ldrImm (sz : Arm32MemSize) (up : Bool) (rt : Arm32ValReg) (rn : Arm32Reg) (imm : Nat)
  | strImm (sz : Arm32MemSize) (up : Bool) (rt : Arm32ValReg) (rn : Arm32Reg) (imm : Nat)
  | ldrReg (sz : Arm32MemSize) (rt : Arm32ValReg) (rn : Arm32Reg) (rm : Arm32ValReg) (shift2 : Nat)
  | strReg (sz : Arm32MemSize) (rt : Arm32ValReg) (rn : Arm32Reg) (rm : Arm32ValReg) (shift2 : Nat)
  | pushMask (mask16 : Nat)
  | popMask (mask16 : Nat)
  -- Signed word offsets from PC + 8. AL belongs exclusively to b.
  | b (imm24 : Int)
  | bCond (c : Arm32Cond) (imm24 : Int)
  | bl (imm24 : Int)
  | bx (rm : Arm32ValReg)
  | blx (rm : Arm32ValReg)
  | ldrex (sz : Arm32MemSize) (rt rn : Arm32ValReg)
  | strex (sz : Arm32MemSize) (rd rt rn : Arm32ValReg)
  | clrex
  -- The caller supplies a zero register value for CP15 barriers.
  | dmbCp15 (rt : Arm32ValReg)
  | dsbCp15 (rt : Arm32ValReg)
  | isbCp15 (rt : Arm32ValReg)
  | nop
  | yield
  | svc (imm24 : Nat)
  | bkpt (imm16 : Nat)
deriving DecidableEq, Repr

abbrev Arm32Instr.pushFrame : Arm32Instr := .pushMask 0x4800
abbrev Arm32Instr.popFrame : Arm32Instr := .popMask 0x4800

end LambekBackend
