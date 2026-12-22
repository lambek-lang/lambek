import LambekBackend.Native.ArchTarget

namespace LambekBackend.ArchTargetTests
open LambekSpec

example : (targetABI .x86_64 .sysv).allocGprs.length = 12 ∧
    (targetABI .x86_64 .fast).allocVecs.length = 16 ∧
    (targetABI .aarch64 .sysv).allocGprs.length = 25 ∧
    (targetABI .aarch64 .fast).allocVecs.length = 32 := by decide

example : let a := targetABI .aarch64 .sysv
    a.preserveLow64.length = 8 ∧ .a64Vec .v8 ∈ a.preserveLow64 ∧
    .a64Vec .v15 ∈ a.preserveLow64 ∧ .a64Vec .v15 ∈ a.callerSavedVecs ∧
    .a64Gpr .x18 ∉ a.allocGprs ∧ .a64Gpr .x8 ∉ a.allocGprs ∧
    .x86Gpr .r10 ∉ (targetABI .x86_64 .fast).allocGprs := by decide

example : ArchId.aarch64.decodeNativeReg .gpr 31 = none ∧
    ArchId.aarch64.decodeNativeReg .vec 31 = some (.a64Vec .v31) ∧
    ArchId.aarch64.decodeNativeReg .vec 32 = none ∧
    ArchId.x86_64.decodeNativeReg .vec 16 = none := by decide

example : (callABI .x86_64 .fast [] [.vec .v128, .gpr]).rets =
    [.reg (.x86Vec .xmm0) (.vec .v128), .reg (.x86Gpr .rax) .gpr] := rfl

example : let a := targetABI .x86_64 .fast
    ∀ r ∈ a.retGprs ++ a.retVecs, r ∈ a.callerSaved := by decide

example : let c := callABI .x86_64 .fast [] (List.replicate 7 .gpr ++ List.replicate 4 (.vec .v256))
    c.returnABI = .direct ∧ c.sretBytes = 0 ∧ c.rets =
      (([.rax,.rdx,.rcx,.rsi,.rdi,.r8,.r9] : List X86Reg).map fun r => .reg (.x86Gpr r) .gpr) ++
      (([.xmm0,.xmm1,.xmm2,.xmm3] : List X86Xmm).map fun r => .reg (.x86Vec r) (.vec .v256)) :=
  by decide

example : (callABI .x86_64 .fast [] (List.replicate 8 .gpr)).sretBytes = 64 := rfl
example : (callABI .x86_64 .fast [] (List.replicate 5 (.vec .v128))).sretBytes = 80 := rfl
example : (callABI .x86_64 .sysv [] (List.replicate 3 .gpr)).returnABI = .sret (.x86Gpr .r10) := rfl

example : callABI .x86_64 .sysv (List.replicate 6 .gpr) [.gpr, .vec .v128, .gpr] =
    { args := [.reg (.x86Gpr .rdi) .gpr, .reg (.x86Gpr .rsi) .gpr, .reg (.x86Gpr .rdx) .gpr,
               .reg (.x86Gpr .rcx) .gpr, .reg (.x86Gpr .r8) .gpr, .reg (.x86Gpr .r9) .gpr]
      rets := [.mem 0 .gpr, .mem 16 (.vec .v128), .mem 32 .gpr]
      returnABI := .sret (.x86Gpr .r10), stackBytes := 0, sretBytes := 40 } := rfl

example : (callABI .aarch64 .fast [] (List.replicate 8 .gpr ++ List.replicate 4 (.vec .v128))).returnABI =
    .direct := rfl

example : let c := callABI .aarch64 .sysv [.gpr] (List.replicate 9 .gpr)
    c.args = [.reg (.a64Gpr .x0) .gpr] ∧ c.returnABI = .sret (.a64Gpr .x8) ∧
    c.sretBytes = 72 := by decide

example : (callABI .aarch64 .fast [] (List.replicate 5 (.vec .v128))).sretBytes = 80 := rfl

example : let c := callABI .aarch64 .fast (List.replicate 9 .gpr ++ List.replicate 9 (.vec .v128)) []
    c.args[8]? = some (.mem 0 .gpr) ∧ c.args[9]? = some (.reg (.a64Vec .v0) (.vec .v128)) ∧
    c.args[17]? = some (.mem 16 (.vec .v128)) ∧ c.stackBytes = 48 := by decide

example : (callABI .x86_64 .fast (List.replicate 5 (.vec .v256)) [.gpr]).stackBytes = 0 ∧
    (callABI .aarch64 .fast (List.replicate 5 (.vec .v256)) [.gpr]).stackBytes = 0 ∧
    (callABI .x86_64 .fast (List.replicate 9 (.vec .v256)) [.gpr]).stackBytes = 32 := by decide

example : (callABI .x86_64 .bare [.gpr] [.vec .v128]).args = [.mem 0 .gpr] := rfl

example : ([.cx16, .avx2, .fma3, .avx512, .neon, .ssse3, .pclmul, .vpclmul,
    .vnni, .popcnt] : List IsaFeat).map isaFeatBit = List.range 10 := rfl

example : ArchId.thumbv8m.decodeNativeReg .gpr 13 = none ∧
    ArchId.thumbv8m.decodeNativeReg .gpr 14 = some (.t2Gpr .lr) ∧
    ArchId.riscv32.decodeNativeReg .gpr 31 = some (.rv32Gpr .t6) ∧
    ArchId.riscv32.decodeNativeReg .gpr 32 = none ∧
    ArchId.thumbv8m.decodeNativeReg .vec 0 = none ∧ ArchId.riscv32.decodeNativeReg .vec 0 = none :=
  by decide

example : let a := targetABI .thumbv8m .fast
    a.allocGprs.length = 10 ∧ a.allocVecs = [] ∧ a.stackReg = .sp ∧
    a.linkReg = none ∧ a.stackAlign = 8 ∧ .t2Gpr .r11 ∈ a.callerSaved ∧
    .t2Gpr .r11 ∈ (targetABI .thumbv8m .sysv).calleeSaved := by decide

example : let a := targetABI .riscv32 .fast
    a.allocGprs.length = 23 ∧ a.allocVecs = [] ∧ a.stackReg = .reg (.rv32Gpr .sp) ∧
    a.linkReg = some (.rv32Gpr .ra) ∧ a.stackAlign = 16 ∧ .rv32Gpr .ra ∈ a.calleeSaved ∧
    .rv32Gpr .gp ∉ a.allocGprs ∧ .rv32Gpr .tp ∉ a.allocGprs := by decide

example : (callABI .thumbv8m .fast [] (List.replicate 4 .gpr)).returnABI = .direct ∧
    (callABI .riscv32 .fast [] (List.replicate 8 .gpr)).returnABI = .direct ∧
    (callABI .thumbv8m .fast [] (List.replicate 5 .gpr)).sretBytes = 20 ∧
    (callABI .riscv32 .fast [] (List.replicate 9 .gpr)).sretBytes = 36 ∧
    (callABI .thumbv8m .sysv [] (List.replicate 3 .gpr)).returnABI = .sret (.t2Gpr .r11) ∧
    (callABI .riscv32 .sysv [] (List.replicate 3 .gpr)).returnABI = .sret (.rv32Gpr .t2) :=
  by decide

example : let a := targetABI .armv6 .fast
    a.allocGprs.map NativeReg.encoding = List.range 10 ∧ a.allocVecs = [] ∧ a.stackReg = .sp ∧
    a.frameReg = .a32Gpr .r11 ∧ a.linkReg = none ∧ a.scratchGprs = [.a32Gpr .r12] ∧
    a.sretReg = .a32Gpr .r10 ∧ .a32Gpr .r10 ∈ a.callerSaved ∧
    .a32Gpr .r10 ∈ (targetABI .armv6 .sysv).calleeSaved := by decide

example : ArchId.armv6.decodeNativeReg .gpr 13 = none ∧
    ArchId.armv6.decodeNativeReg .gpr 14 = some (.a32Gpr .lr) ∧
    ArchId.armv6.decodeNativeReg .gpr 15 = none ∧ ArchId.armv6.decodeNativeReg .vec 0 = none ∧
    (callABI .armv6 .fast [] (List.replicate 4 .gpr)).returnABI = .direct ∧
    (callABI .armv6 .fast [] (List.replicate 5 .gpr)).sretBytes = 20 ∧
    (callABI .armv6 .sysv [] (List.replicate 3 .gpr)).returnABI = .sret (.a32Gpr .r10) ∧
    (targetABI .armv6 .bare).argGprs = [] ∧ (targetABI .armv6 .bare).retGprs = [] := by decide

end LambekBackend.ArchTargetTests
