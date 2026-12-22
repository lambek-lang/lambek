import LambekSpec.Base

/-! ARMv8.0-A integer and system instructions. Operand types select the
meaning of register 31 at each use site. Immediates count encoded units. -/
namespace LambekBackend
open LambekSpec

inductive A64Reg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30
deriving DecidableEq, Repr

namespace A64Reg

def encoding : A64Reg → Nat
  | .x0 => 0 | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5
  | .x6 => 6 | .x7 => 7 | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11
  | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17
  | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23
  | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29
  | .x30 => 30

def ofEncoding : Nat → Option A64Reg
  | 0 => some .x0 | 1 => some .x1 | 2 => some .x2 | 3 => some .x3
  | 4 => some .x4 | 5 => some .x5 | 6 => some .x6 | 7 => some .x7
  | 8 => some .x8 | 9 => some .x9 | 10 => some .x10 | 11 => some .x11
  | 12 => some .x12 | 13 => some .x13 | 14 => some .x14 | 15 => some .x15
  | 16 => some .x16 | 17 => some .x17 | 18 => some .x18 | 19 => some .x19
  | 20 => some .x20 | 21 => some .x21 | 22 => some .x22 | 23 => some .x23
  | 24 => some .x24 | 25 => some .x25 | 26 => some .x26 | 27 => some .x27
  | 28 => some .x28 | 29 => some .x29 | 30 => some .x30
  | _ => none

theorem ofEncoding_encoding (r : A64Reg) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : A64Reg) : r.encoding < 31 := by
  cases r <;> decide

end A64Reg

inductive A64BaseReg where
  | reg (r : A64Reg)
  | sp
deriving DecidableEq, Repr

namespace A64BaseReg

def encoding : A64BaseReg → Nat
  | .reg r => r.encoding
  | .sp => 31

def ofEncoding (n : Nat) : Option A64BaseReg :=
  if n = 31 then some .sp else (A64Reg.ofEncoding n).map reg

theorem ofEncoding_encoding (r : A64BaseReg) : ofEncoding r.encoding = some r := by
  cases r with
  | reg r => simp only [encoding, ofEncoding, ite_eq_right (Nat.ne_of_lt r.encoding_lt),
      A64Reg.ofEncoding_encoding, Option.map_some]
  | sp => rfl

theorem encoding_lt (r : A64BaseReg) : r.encoding < 32 := by
  cases r with
  | reg r => exact Nat.lt_succ_of_lt r.encoding_lt
  | sp => decide

end A64BaseReg

inductive A64ValReg where
  | reg (r : A64Reg)
  | xzr
deriving DecidableEq, Repr

namespace A64ValReg

def encoding : A64ValReg → Nat
  | .reg r => r.encoding
  | .xzr => 31

def ofEncoding (n : Nat) : Option A64ValReg :=
  if n = 31 then some .xzr else (A64Reg.ofEncoding n).map reg

theorem ofEncoding_encoding (r : A64ValReg) : ofEncoding r.encoding = some r := by
  cases r with
  | reg r => simp only [encoding, ofEncoding, ite_eq_right (Nat.ne_of_lt r.encoding_lt),
      A64Reg.ofEncoding_encoding, Option.map_some]
  | xzr => rfl

theorem encoding_lt (r : A64ValReg) : r.encoding < 32 := by
  cases r with
  | reg r => exact Nat.lt_succ_of_lt r.encoding_lt
  | xzr => decide

end A64ValReg

inductive A64Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le | al | nv
deriving DecidableEq, Repr

namespace A64Cond

def encoding : A64Cond → Nat
  | .eq => 0 | .ne => 1 | .cs => 2 | .cc => 3 | .mi => 4 | .pl => 5
  | .vs => 6 | .vc => 7 | .hi => 8 | .ls => 9 | .ge => 10 | .lt => 11
  | .gt => 12 | .le => 13 | .al => 14 | .nv => 15

def ofEncoding : Nat → Option A64Cond
  | 0 => some .eq | 1 => some .ne | 2 => some .cs | 3 => some .cc
  | 4 => some .mi | 5 => some .pl | 6 => some .vs | 7 => some .vc
  | 8 => some .hi | 9 => some .ls | 10 => some .ge | 11 => some .lt
  | 12 => some .gt | 13 => some .le | 14 => some .al | 15 => some .nv
  | _ => none

theorem ofEncoding_encoding (r : A64Cond) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : A64Cond) : r.encoding < 16 := by
  cases r <;> decide

end A64Cond

inductive DmbOpt where
  | ishld | ishst | ish | sy
deriving DecidableEq, Repr

namespace DmbOpt

def encoding : DmbOpt → Nat
  | .ishld => 9 | .ishst => 10 | .ish => 11 | .sy => 15

def ofEncoding : Nat → Option DmbOpt
  | 9 => some .ishld | 10 => some .ishst | 11 => some .ish | 15 => some .sy
  | _ => none

theorem ofEncoding_encoding (r : DmbOpt) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : DmbOpt) : r.encoding < 16 := by
  cases r <;> decide

end DmbOpt

inductive A64Width where
  | w32 | w64
deriving DecidableEq, Repr

namespace A64Width

def sf : A64Width → Nat
  | .w32 => 0 | .w64 => 1

def ofEncoding : Nat → Option A64Width
  | 0 => some .w32 | 1 => some .w64
  | _ => none

theorem ofEncoding_sf (r : A64Width) : ofEncoding r.sf = some r := by
  cases r <;> rfl

theorem sf_lt (r : A64Width) : r.sf < 2 := by
  cases r <;> decide

end A64Width

inductive A64MemSize where
  | b8 | h16 | w32 | x64
deriving DecidableEq, Repr

namespace A64MemSize

def encoding : A64MemSize → Nat
  | .b8 => 0 | .h16 => 1 | .w32 => 2 | .x64 => 3

def ofEncoding : Nat → Option A64MemSize
  | 0 => some .b8 | 1 => some .h16 | 2 => some .w32 | 3 => some .x64
  | _ => none

theorem ofEncoding_encoding (r : A64MemSize) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_lt (r : A64MemSize) : r.encoding < 4 := by
  cases r <;> decide

end A64MemSize

def A64MemSize.bytes : A64MemSize → Nat
  | .b8 => 1 | .h16 => 2 | .w32 => 4 | .x64 => 8

def a64ArgRegs : List A64Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7]
def a64CalleeSaved : List A64Reg :=
  [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
def a64FramePointer : A64Reg := .x29
def a64LinkReg : A64Reg := .x30
def a64StackAlign : Nat := 16

inductive A64RelocTarget where
  | label (id : Nat)
  | pc (fid : FuncId) (idx : Nat)
  | func (fid : FuncId)
  | static (id : Nat) (byteOff : Int)
  | runtime (name : String)
  | extern (id : Nat) (name : String)
deriving DecidableEq, Repr

inductive A64FixupKind where
  | branch26 | cond19 | adrp21 | addLo12
deriving DecidableEq, Repr

structure A64Fixup where
  off : Nat
  kind : A64FixupKind
  target : A64RelocTarget
deriving DecidableEq, Repr

structure A64Chunk where
  bytes : List UInt8
  fixups : List A64Fixup := []
deriving DecidableEq, Repr

inductive A64Instr where
  | addImm (w : A64Width) (rd rn : A64BaseReg) (imm12 : Nat) (shift12 : Bool)
  | subImm (w : A64Width) (rd rn : A64BaseReg) (imm12 : Nat) (shift12 : Bool)
  | addsImm (w : A64Width) (rd : A64ValReg) (rn : A64BaseReg) (imm12 : Nat) (shift12 : Bool)
  | subsImm (w : A64Width) (rd : A64ValReg) (rn : A64BaseReg) (imm12 : Nat) (shift12 : Bool)
  | movz (w : A64Width) (rd : A64ValReg) (imm16 hw : Nat)
  | movk (w : A64Width) (rd : A64ValReg) (imm16 hw : Nat)
  | movn (w : A64Width) (rd : A64ValReg) (imm16 hw : Nat)
  -- ADR counts bytes, ADRP counts architectural 4 KiB pages.
  | adr (rd : A64ValReg) (imm21 : Int)
  | adrp (rd : A64ValReg) (imm21 : Int)
  | addReg (w : A64Width) (rd rn rm : A64ValReg)
  | subReg (w : A64Width) (rd rn rm : A64ValReg)
  | addsReg (w : A64Width) (rd rn rm : A64ValReg)
  | subsReg (w : A64Width) (rd rn rm : A64ValReg)
  | andReg (w : A64Width) (rd rn rm : A64ValReg)
  | andsReg (w : A64Width) (rd rn rm : A64ValReg)
  | orrReg (w : A64Width) (rd rn rm : A64ValReg)
  | eorReg (w : A64Width) (rd rn rm : A64ValReg)
  | ornReg (w : A64Width) (rd rn rm : A64ValReg)
  | lslv (w : A64Width) (rd rn rm : A64ValReg)
  | lsrv (w : A64Width) (rd rn rm : A64ValReg)
  | asrv (w : A64Width) (rd rn rm : A64ValReg)
  | rorv (w : A64Width) (rd rn rm : A64ValReg)
  | udiv (w : A64Width) (rd rn rm : A64ValReg)
  | sdiv (w : A64Width) (rd rn rm : A64ValReg)
  | clz (is64 : Bool) (rd rn : A64Reg)
  | rbit (is64 : Bool) (rd rn : A64Reg)
  | rev (is64 : Bool) (rd rn : A64Reg)
  | rev16 (is64 : Bool) (rd rn : A64Reg)
  | umulh (rd rn rm : A64Reg)
  | smulh (rd rn rm : A64Reg)
  | madd (w : A64Width) (rd rn rm ra : A64ValReg)
  | msub (w : A64Width) (rd rn rm ra : A64ValReg)
  | sbfm (w : A64Width) (rd rn : A64ValReg) (immr imms : Nat)
  | ubfm (w : A64Width) (rd rn : A64ValReg) (immr imms : Nat)
  | csel (w : A64Width) (cond : A64Cond) (rd rn rm : A64ValReg)
  | csinc (w : A64Width) (cond : A64Cond) (rd rn rm : A64ValReg)
  | addExtSp (rd rn : A64BaseReg) (rm : A64ValReg)
  | ldrUoff (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (imm12 : Nat)
  | strUoff (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (imm12 : Nat)
  | ldrswUoff (rt : A64ValReg) (rn : A64BaseReg) (imm12 : Nat)
  | ldur (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (simm9 : Int)
  | stur (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (simm9 : Int)
  | ldrReg (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (rm : A64ValReg)
  | strReg (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg) (rm : A64ValReg)
  -- Pair offsets count doublewords.
  | stpOff (rt rt2 : A64ValReg) (rn : A64BaseReg) (simm7 : Int)
  | ldpOff (rt rt2 : A64ValReg) (rn : A64BaseReg) (simm7 : Int)
  | stpPre (rt rt2 : A64ValReg) (rn : A64BaseReg) (simm7 : Int)
  | ldpPost (rt rt2 : A64ValReg) (rn : A64BaseReg) (simm7 : Int)
  -- Direct branch offsets count instruction words from the branch itself.
  | b (imm26 : Int)
  | bl (imm26 : Int)
  | bCond (cond : A64Cond) (imm19 : Int)
  | cbz (w : A64Width) (rt : A64ValReg) (imm19 : Int)
  | cbnz (w : A64Width) (rt : A64ValReg) (imm19 : Int)
  | br (rn : A64Reg)
  | blr (rn : A64Reg)
  | ret (rn : A64Reg)
  | ldar (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg)
  | stlr (sz : A64MemSize) (rt : A64ValReg) (rn : A64BaseReg)
  | ldxr (sz : A64MemSize) (acquire : Bool) (rt : A64ValReg) (rn : A64BaseReg)
  | stxr (sz : A64MemSize) (release : Bool) (rs rt : A64ValReg) (rn : A64BaseReg)
  | ldxp (acquire : Bool) (rt rt2 : A64ValReg) (rn : A64BaseReg)
  | stxp (release : Bool) (rs rt rt2 : A64ValReg) (rn : A64BaseReg)
  | dmb (opt : DmbOpt)
  | isb
  | yield
  | nop
  | svc (imm16 : Nat)
  | brk (imm16 : Nat)
deriving DecidableEq, Repr

end LambekBackend
