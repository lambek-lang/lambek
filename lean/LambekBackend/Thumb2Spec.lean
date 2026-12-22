import LambekSpec.Base

/-! ARMv8-M Mainline Thumb instructions. The register types exclude PC
and admit SP only at operand positions that allow it. -/
namespace LambekBackend
open LambekSpec

inductive T2ValReg where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7
  | r8 | r9 | r10 | r11 | r12 | lr
deriving DecidableEq, Repr

namespace T2ValReg

def encoding : T2ValReg → Nat
  | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .r4 => 4 | .r5 => 5
  | .r6 => 6 | .r7 => 7 | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .lr => 14

def ofEncoding : Nat → Option T2ValReg
  | 0 => some .r0 | 1 => some .r1 | 2 => some .r2 | 3 => some .r3
  | 4 => some .r4 | 5 => some .r5 | 6 => some .r6 | 7 => some .r7
  | 8 => some .r8 | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 14 => some .lr
  | _ => none

theorem ofEncoding_encoding (r : T2ValReg) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : T2ValReg) : r.encoding < 16 := by
  cases r <;> decide

theorem encoding_ne_13 (r : T2ValReg) : r.encoding ≠ 13 := by cases r <;> decide
theorem encoding_ne_15 (r : T2ValReg) : r.encoding ≠ 15 := by cases r <;> decide

theorem encoding_injective {a b : T2ValReg} (h : a.encoding = b.encoding) : a = b := by
  have e := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at e
  exact Option.some.inj e

end T2ValReg

inductive T2Reg where
  | val (r : T2ValReg)
  | sp
deriving DecidableEq, Repr

namespace T2Reg

def encoding : T2Reg → Nat
  | .val r => r.encoding
  | .sp => 13

def ofEncoding (n : Nat) : Option T2Reg :=
  if n = 13 then some .sp else (T2ValReg.ofEncoding n).map val

theorem ofEncoding_encoding (r : T2Reg) : ofEncoding r.encoding = some r := by
  cases r with
  | val r => simp only [encoding, ofEncoding, ite_eq_right r.encoding_ne_13,
      T2ValReg.ofEncoding_encoding, Option.map_some]
  | sp => rfl

theorem encoding_lt (r : T2Reg) : r.encoding < 16 := by
  cases r with
  | val r => exact r.encoding_lt
  | sp => decide

theorem encoding_ne_15 (r : T2Reg) : r.encoding ≠ 15 := by
  cases r with
  | val r => exact r.encoding_ne_15
  | sp => decide

theorem encoding_injective {a b : T2Reg} (h : a.encoding = b.encoding) : a = b := by
  have e := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at e
  exact Option.some.inj e

end T2Reg

inductive T2Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le
deriving DecidableEq, Repr

namespace T2Cond

def encoding : T2Cond → Nat
  | .eq => 0 | .ne => 1 | .cs => 2 | .cc => 3 | .mi => 4 | .pl => 5
  | .vs => 6 | .vc => 7 | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11
  | .gt => 12 | .le => 13

def ofEncoding : Nat → Option T2Cond
  | 0 => some .eq | 1 => some .ne | 2 => some .cs | 3 => some .cc
  | 4 => some .mi | 5 => some .pl | 6 => some .vs | 7 => some .vc
  | 8 => some .hi | 9 => some .ls | 10 => some .ge | 11 => some .lt
  | 12 => some .gt | 13 => some .le
  | _ => none

theorem ofEncoding_encoding (r : T2Cond) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : T2Cond) : r.encoding < 14 := by
  cases r <;> decide

def invert : T2Cond → T2Cond
  | .eq => .ne | .ne => .eq | .cs => .cc | .cc => .cs | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs | .hi => .ls | .ls => .hi | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt

theorem invert_invert (c : T2Cond) : c.invert.invert = c := by cases c <;> rfl

end T2Cond

inductive T2MemSize where
  | b8 | h16 | w32
deriving DecidableEq, Repr

namespace T2MemSize

def encoding : T2MemSize → Nat
  | .b8 => 0 | .h16 => 1 | .w32 => 2

def ofEncoding : Nat → Option T2MemSize
  | 0 => some .b8 | 1 => some .h16 | 2 => some .w32
  | _ => none

theorem ofEncoding_encoding (r : T2MemSize) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : T2MemSize) : r.encoding < 4 := by
  cases r <;> decide

end T2MemSize

inductive T2DmbOpt where
  | ishst | ish | sy
deriving DecidableEq, Repr

namespace T2DmbOpt

def encoding : T2DmbOpt → Nat
  | .ishst => 10 | .ish => 11 | .sy => 15

def ofEncoding : Nat → Option T2DmbOpt
  | 10 => some .ishst | 11 => some .ish | 15 => some .sy
  | _ => none

theorem ofEncoding_encoding (r : T2DmbOpt) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : T2DmbOpt) : r.encoding < 16 := by
  cases r <;> decide

end T2DmbOpt

inductive T2RelocTarget where
  | label (id : Nat)
  | pc (fid : FuncId) (idx : Nat)
  | func (fid : FuncId)
  | static (id : Nat) (byteOff : Int)
  | runtime (name : String)
  | extern (id : Nat) (name : String)
deriving DecidableEq, Repr

/-- Code addresses carry the Thumb interworking bit when materialized. -/
def T2RelocTarget.isCode : T2RelocTarget → Bool
  | .func _ | .runtime _ | .extern _ _ => true
  | _ => false

inductive T2FixupKind where
  | branch24 | cond20 | call24 | movw16 | movt16
deriving DecidableEq, Repr

structure T2Fixup where
  off : Nat
  kind : T2FixupKind
  target : T2RelocTarget
deriving DecidableEq, Repr

structure T2Chunk where
  bytes : List UInt8
  fixups : List T2Fixup := []
deriving DecidableEq, Repr

inductive T2Instr where
  | movReg16 (rd rm : T2Reg)
  | bx (rm : T2ValReg)
  | blx (rm : T2ValReg)
  | bkpt (imm8 : Nat)
  | yield
  | wfe
  | nop
  | movw (rd : T2ValReg) (imm16 : Nat)
  | movt (rd : T2ValReg) (imm16 : Nat)
  | addReg (rd rn rm : T2ValReg)
  | addsReg (rd rn rm : T2ValReg)
  | subReg (rd rn rm : T2ValReg)
  | subsReg (rd rn rm : T2ValReg)
  | andReg (rd rn rm : T2ValReg)
  | orrReg (rd rn rm : T2ValReg)
  | eorReg (rd rn rm : T2ValReg)
  | mvnReg (rd rm : T2ValReg)
  | mul (rd rn rm : T2ValReg)
  | udiv (rd rn rm : T2ValReg)
  | sdiv (rd rn rm : T2ValReg)
  | mls (rd rn rm ra : T2ValReg)
  | lslReg (rd rn rm : T2ValReg)
  | lsrReg (rd rn rm : T2ValReg)
  | asrReg (rd rn rm : T2ValReg)
  | rorReg (rd rn rm : T2ValReg)
  | umull (rdLo rdHi rn rm : T2ValReg)
  | smull (rdLo rdHi rn rm : T2ValReg)
  | addImm12 (rd rn : T2ValReg) (imm12 : Nat)
  | subImm12 (rd rn : T2ValReg) (imm12 : Nat)
  | addSpImm12 (imm12 : Nat)
  | subSpImm12 (imm12 : Nat)
  | addSpReg (rm : T2ValReg)
  | subSpReg (rm : T2ValReg)
  | cmpReg (rn rm : T2ValReg)
  | cmpImm8 (rn : T2ValReg) (imm8 : Nat)
  | lslImm (rd rm : T2ValReg) (n : Nat)
  | lsrImm (rd rm : T2ValReg) (n : Nat)
  | asrImm (rd rm : T2ValReg) (n : Nat)
  | rorImm (rd rm : T2ValReg) (n : Nat)
  | ubfx (rd rn : T2ValReg) (lsb width : Nat)
  | sbfx (rd rn : T2ValReg) (lsb width : Nat)
  | clz (rd rm : T2ValReg)
  | rbit (rd rm : T2ValReg)
  | revW (rd rm : T2ValReg)
  | rev16W (rd rm : T2ValReg)
  | ldrImm12 (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg) (imm12 : Nat)
  | strImm12 (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg) (imm12 : Nat)
  -- Magnitudes, including the distinct subtract-zero encoding.
  | ldrNeg8 (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg) (imm8 : Nat)
  | strNeg8 (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg) (imm8 : Nat)
  | ldrReg (sz : T2MemSize) (rt rn rm : T2ValReg) (shift2 : Nat)
  | strReg (sz : T2MemSize) (rt rn rm : T2ValReg) (shift2 : Nat)
  | pushFrame
  | popFrame
  -- Signed halfword displacements relative to the instruction address + 4.
  | bW (imm24 : Int)
  | bCondW (c : T2Cond) (imm20 : Int)
  | bl (imm24 : Int)
  | tbhPc (rm : T2ValReg)
  | lda (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg)
  | stl (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg)
  | ldaex (sz : T2MemSize) (rt : T2ValReg) (rn : T2Reg)
  | stlex (sz : T2MemSize) (rd rt : T2ValReg) (rn : T2Reg)
  | dmb (opt : T2DmbOpt)
  | isb
deriving DecidableEq, Repr

def T2Instr.halfwords : T2Instr → Nat
  | .movReg16 .. | .bx _ | .blx _ | .bkpt _ | .yield | .wfe | .nop => 1
  | _ => 2

end LambekBackend
