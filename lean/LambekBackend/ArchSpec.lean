import LambekSpec.Base

/-! First-order target selection, register banks and x86-64 calling conventions. -/

namespace LambekBackend
open LambekSpec

inductive ArchId where
  | x86_64 | aarch64 | thumbv8m | riscv32 | armv6
deriving DecidableEq, Repr

def ArchId.wordWidth : ArchId → WordWidth
  | .x86_64 | .aarch64 => .w64
  | .thumbv8m | .riscv32 | .armv6 => .w32

def ArchId.isBareMetal : ArchId → Bool
  | .x86_64 | .aarch64 | .armv6 => false
  | .thumbv8m | .riscv32 => true

inductive AtomicOrderModel where
  | tso | rcpcLdAr | fenceBased
deriving DecidableEq, Repr

def ArchId.atomicOrderModel : ArchId → AtomicOrderModel
  | .x86_64 => .tso
  | .aarch64 | .thumbv8m => .rcpcLdAr
  | .riscv32 | .armv6 => .fenceBased

/-- RMW and CAS can enforce ordering without separate fences. -/
def ArchId.hasOrderedLlSc : ArchId → Bool
  | .armv6 => false
  | _ => true

def ArchId.hasHwDiv : ArchId → Bool
  | .armv6 => false
  | _ => true

def ArchId.hasVec : ArchId → Bool
  | .x86_64 | .aarch64 => true
  | .thumbv8m | .riscv32 | .armv6 => false

def ArchId.hasAtomic128 : ArchId → Bool
  | .x86_64 | .aarch64 => true
  | .thumbv8m | .riscv32 | .armv6 => false

def ArchId.popcntTempBytes : ArchId → Nat
  | .x86_64 | .aarch64 => 16
  | .thumbv8m | .riscv32 | .armv6 => 0

def ArchId.supportsIndexedScale (arch : ArchId) (bytes scale : Nat) : Bool :=
  match arch with
  | .x86_64 | .thumbv8m | .riscv32 => [1,2,4,8].contains scale
  | .armv6 => scale == 1 || (bytes != 2 && [1,2,4,8].contains scale)
  | .aarch64 => scale == 1 || scale == bytes

def ArchId.savesAux : ArchId → CallConv → Bool
  | .thumbv8m, .sysv | .armv6, .sysv => true
  | _, _ => false

inductive RegBank where
  | gpr | vec
deriving DecidableEq, Repr

/-- A GPR spill saves the full word even for a narrower integer. -/
def RegBank.slotBytes (bank : RegBank) (width : SimdWidth) : Nat :=
  match bank with
  | .gpr => IntWidth.u64.byteWidth
  | .vec => width.byteSize

def RegBank.spillAlign (bank : RegBank) (width : SimdWidth) : Nat :=
  match bank with
  | .gpr => IntWidth.u64.byteWidth
  | .vec => width.align

theorem RegBank.spillAlign_eq_slotBytes (bank : RegBank) (width : SimdWidth) :
    bank.spillAlign width = bank.slotBytes width := by
  cases bank <;> rfl

/-! ## Bank-local machine encodings -/

inductive X86Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
deriving DecidableEq, Repr

namespace X86Reg

def encoding : X86Reg → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def ofEncoding : Nat → Option X86Reg
  | 0 => some .rax | 1 => some .rcx | 2 => some .rdx | 3 => some .rbx
  | 4 => some .rsp | 5 => some .rbp | 6 => some .rsi | 7 => some .rdi
  | 8 => some .r8 | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _ => none

theorem encoding_lt (r : X86Reg) : r.encoding < 16 := by cases r <;> decide

theorem ofEncoding_encoding (r : X86Reg) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_injective {a b : X86Reg} (h : a.encoding = b.encoding) : a = b := by
  have eq := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at eq
  exact Option.some.inj eq

end X86Reg

/-- Wider vector views share the same register number and allocation identity. -/
inductive X86Xmm where
  | xmm0 | xmm1 | xmm2 | xmm3 | xmm4 | xmm5 | xmm6 | xmm7
  | xmm8 | xmm9 | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
deriving DecidableEq, Repr

namespace X86Xmm

def encoding : X86Xmm → Nat
  | .xmm0 => 0 | .xmm1 => 1 | .xmm2 => 2 | .xmm3 => 3
  | .xmm4 => 4 | .xmm5 => 5 | .xmm6 => 6 | .xmm7 => 7
  | .xmm8 => 8 | .xmm9 => 9 | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

def ofEncoding : Nat → Option X86Xmm
  | 0 => some .xmm0 | 1 => some .xmm1 | 2 => some .xmm2 | 3 => some .xmm3
  | 4 => some .xmm4 | 5 => some .xmm5 | 6 => some .xmm6 | 7 => some .xmm7
  | 8 => some .xmm8 | 9 => some .xmm9 | 10 => some .xmm10 | 11 => some .xmm11
  | 12 => some .xmm12 | 13 => some .xmm13 | 14 => some .xmm14 | 15 => some .xmm15
  | _ => none

theorem encoding_lt (r : X86Xmm) : r.encoding < 16 := by cases r <;> decide

theorem ofEncoding_encoding (r : X86Xmm) : ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem encoding_injective {a b : X86Xmm} (h : a.encoding = b.encoding) : a = b := by
  have eq := congrArg ofEncoding h
  rw [ofEncoding_encoding, ofEncoding_encoding] at eq
  exact Option.some.inj eq

end X86Xmm

inductive PhysReg where
  | gpr (r : X86Reg)
  | xmm (r : X86Xmm)
deriving DecidableEq, Repr

def PhysReg.bank : PhysReg → RegBank
  | .gpr _ => .gpr
  | .xmm _ => .vec

def PhysReg.encoding : PhysReg → Nat
  | .gpr r => r.encoding
  | .xmm r => r.encoding

/-- Stage-0 PhysReg only represents x86 registers. -/
def ArchId.decodeReg (arch : ArchId) (bank : RegBank) (n : Nat) : Option PhysReg :=
  match arch, bank with
  | .x86_64, .gpr =>
    match X86Reg.ofEncoding n with
    | some r => some (.gpr r)
    | none => none
  | .x86_64, .vec =>
    match X86Xmm.ofEncoding n with
    | some r => some (.xmm r)
    | none => none
  | .aarch64, _ | .thumbv8m, _ | .riscv32, _ | .armv6, _ => none

theorem x86_decodeReg_encoding (r : PhysReg) :
    ArchId.x86_64.decodeReg r.bank r.encoding = some r := by
  cases r with
  | gpr g => simp only [PhysReg.bank, PhysReg.encoding, ArchId.decodeReg, X86Reg.ofEncoding_encoding]
  | xmm x => simp only [PhysReg.bank, PhysReg.encoding, ArchId.decodeReg, X86Xmm.ofEncoding_encoding]

structure Flags where
  zf : Bool := false
  cf : Bool := false
  sf : Bool := false
  of : Bool := false
deriving DecidableEq, Repr

/-! ## Calling conventions -/

/-- Reserved for the encoder and parallel copies. -/
def x86ScratchGpr : X86Reg := .r11

/-- All 16 vector registers are allocatable. Even XMM0–4 require explicit
operands or clobbers. Scratch storage uses r11 or a reserved stack slot. -/
def x86ScratchXmms : List X86Xmm := []

/-- Fast and SysV share register order. Bare entries have no implicit
argument or result registers. All three use the same preservation rules. -/
def x86ArgGprs : CallConv → List X86Reg
  | .fast | .sysv => [.rdi, .rsi, .rdx, .rcx, .r8, .r9]
  | .bare => []

def x86ArgXmms : CallConv → List X86Xmm
  | .fast | .sysv => [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7]
  | .bare => []

def x86RetGprs : CallConv → List X86Reg
  | .fast | .sysv => [.rax, .rdx]
  | .bare => []

def x86RetXmms : CallConv → List X86Xmm
  | .fast | .sysv => [.xmm0, .xmm1]
  | .bare => []

def x86CallerSavedGprs (_ : CallConv) : List X86Reg :=
  [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

def x86CalleeSavedGprs (_ : CallConv) : List X86Reg :=
  [.rbx, .rbp, .r12, .r13, .r14, .r15]

def x86CallerSavedXmms (_ : CallConv) : List X86Xmm :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

def x86CalleeSavedXmms (_ : CallConv) : List X86Xmm := []

def x86StackPointer : X86Reg := .rsp
def x86FramePointer : X86Reg := .rbp

theorem x86_savedGprs_partition (cc : CallConv) (r : X86Reg) :
    (r ∈ x86CallerSavedGprs cc ∨ r ∈ x86CalleeSavedGprs cc) ↔ r ≠ x86StackPointer := by
  unfold x86CallerSavedGprs x86CalleeSavedGprs
  cases r <;> decide

theorem x86_savedGprs_disjoint (cc : CallConv) (r : X86Reg) :
    r ∈ x86CallerSavedGprs cc → r ∉ x86CalleeSavedGprs cc := by
  unfold x86CallerSavedGprs x86CalleeSavedGprs
  cases r <;> decide

theorem x86_xmm_callerSaved (cc : CallConv) (r : X86Xmm) :
    r ∈ x86CallerSavedXmms cc ∧ r ∉ x86CalleeSavedXmms cc := by
  unfold x86CallerSavedXmms x86CalleeSavedXmms
  cases r <;> decide

theorem x86_scratchGpr_callerSaved (cc : CallConv) :
    x86ScratchGpr ∈ x86CallerSavedGprs cc := by
  unfold x86CallerSavedGprs
  decide

theorem x86_scratchGpr_disjoint (cc : CallConv) :
    x86ScratchGpr ∉ x86ArgGprs cc ∧ x86ScratchGpr ∉ x86RetGprs cc ∧
    x86ScratchGpr ∉ x86CalleeSavedGprs cc := by
  refine ⟨?_, ?_, x86_savedGprs_disjoint cc _ (x86_scratchGpr_callerSaved cc)⟩ <;>
    cases cc <;> decide

theorem x86_argGprs_nodup (cc : CallConv) : (x86ArgGprs cc).Nodup := by
  cases cc <;> decide

theorem x86_argXmms_nodup (cc : CallConv) : (x86ArgXmms cc).Nodup := by
  cases cc <;> decide

/-! ## Stack policy -/

def ArchId.stackAlign : ArchId → Nat
  | .x86_64 | .aarch64 | .riscv32 => 16
  | .thumbv8m | .armv6 => 8

/-- No target may rely on writable storage below the stack pointer. -/
def ArchId.redZoneBytes (_ : ArchId) : Nat := 0

theorem x86_stack_abi :
    ArchId.x86_64.stackAlign = 16 ∧ ArchId.x86_64.redZoneBytes = 0 ∧
    x86StackPointer = .rsp ∧ x86FramePointer = .rbp := ⟨rfl, rfl, rfl, rfl⟩

/-- For a power-of-two maximum above call alignment, save the original
frame base in rbp before realigning with `and rsp, -maxAlign`. -/
def frameAlignFor (maxAlign : Nat) : Nat := max ArchId.x86_64.stackAlign maxAlign

theorem frameAlignFor_standard {maxAlign : Nat} (h : maxAlign ≤ 16) :
    frameAlignFor maxAlign = 16 := Nat.max_eq_left h

theorem frameAlignFor_overaligned {maxAlign : Nat} (h : 16 < maxAlign) :
    frameAlignFor maxAlign = maxAlign := Nat.max_eq_right (Nat.le_of_lt h)

end LambekBackend
