import LambekBackend.ArchSpec

namespace LambekBackend.ArchSpecTests
open LambekSpec

/-! Pin the machine numbering independently of the two inverse laws. -/

theorem gpr_order :
    [X86Reg.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
     .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].map X86Reg.encoding =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

theorem xmm_order :
    [X86Xmm.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
     .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15].map X86Xmm.encoding =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

theorem gpr_roundtrip (r : X86Reg) : X86Reg.ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem xmm_roundtrip (r : X86Xmm) : X86Xmm.ofEncoding r.encoding = some r := by
  cases r <;> rfl

theorem decode_bounds :
    X86Reg.ofEncoding 16 = none ∧ X86Xmm.ofEncoding 16 = none := ⟨rfl, rfl⟩

theorem bank_selection :
    ArchId.x86_64.decodeReg .gpr 11 = some (.gpr .r11) ∧
    ArchId.x86_64.decodeReg .vec 11 = some (.xmm .xmm11) ∧
    ArchId.aarch64.decodeReg .gpr 11 = none := ⟨rfl, rfl, rfl⟩

theorem no_vector_scratch : x86ScratchXmms = [] := rfl

theorem sysv_scratch :
    x86ScratchGpr = .r11 ∧ X86Reg.r11 ∈ x86CallerSavedGprs .sysv ∧
    X86Reg.r11 ∉ x86ArgGprs .sysv ∧ X86Reg.r11 ∉ x86RetGprs .sysv ∧
    X86Reg.r11 ∉ x86CalleeSavedGprs .sysv :=
  ⟨rfl, x86_scratchGpr_callerSaved .sysv, x86_scratchGpr_disjoint .sysv⟩

theorem sysv_ports :
    x86ArgGprs .sysv = [.rdi, .rsi, .rdx, .rcx, .r8, .r9] ∧
    x86ArgXmms .sysv = [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7] ∧
    x86RetGprs .sysv = [.rax, .rdx] ∧ x86RetXmms .sysv = [.xmm0, .xmm1] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fast_ports :
    x86ArgGprs .fast = x86ArgGprs .sysv ∧ x86ArgXmms .fast = x86ArgXmms .sysv ∧
    x86RetGprs .fast = x86RetGprs .sysv ∧ x86RetXmms .fast = x86RetXmms .sysv :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bare_ports :
    x86ArgGprs .bare = [] ∧ x86ArgXmms .bare = [] ∧
    x86RetGprs .bare = [] ∧ x86RetXmms .bare = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem saved_registers (cc : CallConv) :
    x86CallerSavedGprs cc = [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] ∧
    x86CalleeSavedGprs cc = [.rbx, .rbp, .r12, .r13, .r14, .r15] ∧
    x86CallerSavedXmms cc =
      [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
       .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15] ∧
    x86CalleeSavedXmms cc = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem spill_alignment (width : SimdWidth) :
    RegBank.gpr.spillAlign width = 8 ∧ RegBank.vec.spillAlign .v128 = 16 ∧
    RegBank.vec.spillAlign .v256 = 32 ∧ RegBank.vec.spillAlign .v512 = 64 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem frame_alignment :
    frameAlignFor 8 = 16 ∧ frameAlignFor 16 = 16 ∧
    frameAlignFor 32 = 32 ∧ frameAlignFor 64 = 64 := ⟨rfl, rfl, rfl, rfl⟩

example : ArchId.thumbv8m.wordWidth = .w32 ∧ ArchId.riscv32.wordWidth = .w32 ∧
    ArchId.thumbv8m.stackAlign = 8 ∧ ArchId.riscv32.stackAlign = 16 ∧
    ArchId.thumbv8m.isBareMetal ∧ ArchId.riscv32.isBareMetal ∧
    ArchId.thumbv8m.redZoneBytes = 0 ∧ ArchId.riscv32.redZoneBytes = 0 := by decide

example (b : RegBank) (n : Nat) : ArchId.thumbv8m.decodeReg b n = none ∧
    ArchId.riscv32.decodeReg b n = none ∧ ArchId.armv6.decodeReg b n = none := ⟨rfl,rfl,rfl⟩

example : ArchId.armv6.wordWidth = .w32 ∧ ArchId.armv6.stackAlign = 8 ∧
    ArchId.armv6.isBareMetal = false ∧ ArchId.armv6.savesAux .sysv = true ∧
    ArchId.armv6.savesAux .fast = false ∧ ArchId.armv6.savesAux .bare = false := by decide

example (cc : CallConv) : ArchId.x86_64.savesAux cc = false := rfl
example : (!ArchId.x86_64.hasHwDiv) = false := rfl
example : ArchId.thumbv8m.savesAux .sysv = true ∧
    ArchId.thumbv8m.savesAux .fast = false := ⟨rfl,rfl⟩

example :
    [ArchId.x86_64, .aarch64, .thumbv8m, .riscv32, .armv6].map (fun a =>
      (a.atomicOrderModel, a.hasOrderedLlSc, a.hasHwDiv, a.hasVec, a.hasAtomic128, a.popcntTempBytes)) =
    [(.tso, true, true, true, true, 16), (.rcpcLdAr, true, true, true, true, 16),
     (.rcpcLdAr, true, true, false, false, 0), (.fenceBased, true, true, false, false, 0),
     (.fenceBased, false, false, false, false, 0)] := rfl

example (bytes scale : Nat) :
    ArchId.x86_64.supportsIndexedScale bytes scale = [1,2,4,8].contains scale ∧
    ArchId.thumbv8m.supportsIndexedScale bytes scale = [1,2,4,8].contains scale ∧
    ArchId.riscv32.supportsIndexedScale bytes scale = [1,2,4,8].contains scale ∧
    ArchId.aarch64.supportsIndexedScale bytes scale = (scale == 1 || scale == bytes) :=
  ⟨rfl,rfl,rfl,rfl⟩

#guard [1,2,4,8].all fun s =>
  ArchId.armv6.supportsIndexedScale 1 s && ArchId.armv6.supportsIndexedScale 4 s &&
  ArchId.armv6.supportsIndexedScale 2 s == (s == 1)

end LambekBackend.ArchSpecTests
