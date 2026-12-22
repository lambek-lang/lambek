import LambekBackend.DecodeAArch64

/-! ARMv8-A reference words assembled with llvm-mc -triple=aarch64-linux-gnu
-mattr=+v8a. Comments give assembler operands in bytes, including PC deltas.
Distinct register numbers make field permutations observable. -/
namespace LambekBackend.DecodeAArch64Tests
open LambekSpec

def vectors : List (A64Instr × Nat) :=
  [
    (.clz false .x3 .x11, 0x5ac01163), -- clz w3, w11
    (.clz true .x3 .x11, 0xdac01163), -- clz x3, x11
    (.rbit false .x3 .x11, 0x5ac00163), -- rbit w3, w11
    (.rbit true .x3 .x11, 0xdac00163), -- rbit x3, x11
    (.rev false .x3 .x11, 0x5ac00963), -- rev w3, w11
    (.rev true .x3 .x11, 0xdac00d63), -- rev x3, x11
    (.rev16 false .x3 .x11, 0x5ac00563), -- rev16 w3, w11
    (.rev16 true .x3 .x11, 0xdac00563), -- rev16 x3, x11
    (.umulh .x3 .x11 .x19, 0x9bd37d63), -- umulh x3, x11, x19
    (.smulh .x3 .x11 .x19, 0x9b537d63), -- smulh x3, x11, x19
    (.addImm .w32 (.reg .x3) (.reg .x11) 2748 true, 0x116af163), -- add w3, w11, #2748, lsl #12
    (.subImm .w32 (.reg .x3) (.reg .x11) 2748 true, 0x516af163), -- sub w3, w11, #2748, lsl #12
    (.addsImm .w32 (.reg .x3) (.reg .x11) 2748 true, 0x316af163), -- adds w3, w11, #2748, lsl #12
    (.subsImm .w32 (.reg .x3) (.reg .x11) 2748 true, 0x716af163), -- subs w3, w11, #2748, lsl #12
    (.movz .w32 (.reg .x3) 0x9abc 1, 0x52b35783), -- movz w3, #0x9abc, lsl #16
    (.movk .w32 (.reg .x3) 0x9abc 1, 0x72b35783), -- movk w3, #0x9abc, lsl #16
    (.movn .w32 (.reg .x3) 0x9abc 1, 0x12b35783), -- movn w3, #0x9abc, lsl #16
    (.addReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x0b130163), -- add w3, w11, w19
    (.subReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x4b130163), -- sub w3, w11, w19
    (.addsReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x2b130163), -- adds w3, w11, w19
    (.subsReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x6b130163), -- subs w3, w11, w19
    (.andReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x0a130163), -- and w3, w11, w19
    (.andsReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x6a130163), -- ands w3, w11, w19
    (.orrReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x2a130163), -- orr w3, w11, w19
    (.eorReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x4a130163), -- eor w3, w11, w19
    (.ornReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x2a330163), -- orn w3, w11, w19
    (.lslv .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x1ad32163), -- lslv w3, w11, w19
    (.lsrv .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x1ad32563), -- lsrv w3, w11, w19
    (.asrv .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x1ad32963), -- asrv w3, w11, w19
    (.rorv .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x1ad32d63), -- rorv w3, w11, w19
    (.udiv .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x1ad30963), -- udiv w3, w11, w19
    (.sdiv .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0x1ad30d63), -- sdiv w3, w11, w19
    (.madd .w32 (.reg .x3) (.reg .x11) (.reg .x19) (.reg .x5), 0x1b131563), -- madd w3, w11, w19, w5
    (.msub .w32 (.reg .x3) (.reg .x11) (.reg .x19) (.reg .x5), 0x1b139563), -- msub w3, w11, w19, w5
    (.sbfm .w32 (.reg .x3) (.reg .x11) 7 18, 0x13074963), -- sbfm w3, w11, #7, #18
    (.ubfm .w32 (.reg .x3) (.reg .x11) 7 18, 0x53074963), -- ubfm w3, w11, #7, #18
    (.csel .w32 .ge (.reg .x3) (.reg .x11) (.reg .x19), 0x1a93a163), -- csel w3, w11, w19, ge
    (.csinc .w32 .ge (.reg .x3) (.reg .x11) (.reg .x19), 0x1a93a563), -- csinc w3, w11, w19, ge
    (.cbz .w32 (.reg .x3) (-13), 0x34fffe63), -- cbz w3, #-52
    (.cbnz .w32 (.reg .x3) (-13), 0x35fffe63), -- cbnz w3, #-52
    (.addImm .w64 (.reg .x3) (.reg .x11) 2748 true, 0x916af163), -- add x3, x11, #2748, lsl #12
    (.subImm .w64 (.reg .x3) (.reg .x11) 2748 true, 0xd16af163), -- sub x3, x11, #2748, lsl #12
    (.addsImm .w64 (.reg .x3) (.reg .x11) 2748 true, 0xb16af163), -- adds x3, x11, #2748, lsl #12
    (.subsImm .w64 (.reg .x3) (.reg .x11) 2748 true, 0xf16af163), -- subs x3, x11, #2748, lsl #12
    (.movz .w64 (.reg .x3) 0x9abc 3, 0xd2f35783), -- movz x3, #0x9abc, lsl #48
    (.movk .w64 (.reg .x3) 0x9abc 3, 0xf2f35783), -- movk x3, #0x9abc, lsl #48
    (.movn .w64 (.reg .x3) 0x9abc 3, 0x92f35783), -- movn x3, #0x9abc, lsl #48
    (.addReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x8b130163), -- add x3, x11, x19
    (.subReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xcb130163), -- sub x3, x11, x19
    (.addsReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xab130163), -- adds x3, x11, x19
    (.subsReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xeb130163), -- subs x3, x11, x19
    (.andReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x8a130163), -- and x3, x11, x19
    (.andsReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xea130163), -- ands x3, x11, x19
    (.orrReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xaa130163), -- orr x3, x11, x19
    (.eorReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xca130163), -- eor x3, x11, x19
    (.ornReg .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0xaa330163), -- orn x3, x11, x19
    (.lslv .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x9ad32163), -- lslv x3, x11, x19
    (.lsrv .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x9ad32563), -- lsrv x3, x11, x19
    (.asrv .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x9ad32963), -- asrv x3, x11, x19
    (.rorv .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x9ad32d63), -- rorv x3, x11, x19
    (.udiv .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x9ad30963), -- udiv x3, x11, x19
    (.sdiv .w64 (.reg .x3) (.reg .x11) (.reg .x19), 0x9ad30d63), -- sdiv x3, x11, x19
    (.madd .w64 (.reg .x3) (.reg .x11) (.reg .x19) (.reg .x5), 0x9b131563), -- madd x3, x11, x19, x5
    (.msub .w64 (.reg .x3) (.reg .x11) (.reg .x19) (.reg .x5), 0x9b139563), -- msub x3, x11, x19, x5
    (.sbfm .w64 (.reg .x3) (.reg .x11) 7 50, 0x9347c963), -- sbfm x3, x11, #7, #50
    (.ubfm .w64 (.reg .x3) (.reg .x11) 7 50, 0xd347c963), -- ubfm x3, x11, #7, #50
    (.csel .w64 .ge (.reg .x3) (.reg .x11) (.reg .x19), 0x9a93a163), -- csel x3, x11, x19, ge
    (.csinc .w64 .ge (.reg .x3) (.reg .x11) (.reg .x19), 0x9a93a563), -- csinc x3, x11, x19, ge
    (.cbz .w64 (.reg .x3) (-13), 0xb4fffe63), -- cbz x3, #-52
    (.cbnz .w64 (.reg .x3) (-13), 0xb5fffe63), -- cbnz x3, #-52
    (.addImm .w64 .sp (.reg .x9) 0 false, 0x9100013f), -- add sp, x9, #0
    (.addImm .w64 (.reg .x9) .sp 0 false, 0x910003e9), -- add x9, sp, #0
    (.subsImm .w32 .xzr .sp 4095 false, 0x713fffff), -- subs wzr, wsp, #4095
    (.orrReg .w64 (.reg .x5) .xzr (.reg .x19), 0xaa1303e5), -- orr x5, xzr, x19
    (.addExtSp .sp (.reg .x11) (.reg .x19), 0x8b33617f), -- add sp, x11, x19
    (.adr (.reg .x3) (-101), 0x70fffcc3), -- adr x3, #-101
    (.adrp (.reg .x3) (-101), 0xf0fffcc3), -- adrp x3, #-413696
    (.adr (.reg .x3) (-1048576), 0x10800003), -- adr x3, #-1048576
    (.adrp (.reg .x3) (-1048576), 0x90800003), -- adrp x3, #-4294967296
    (.adr (.reg .x3) (1048575), 0x707fffe3), -- adr x3, #1048575
    (.adrp (.reg .x3) (1048575), 0xf07fffe3), -- adrp x3, #4294963200
    (.ldrUoff .b8 (.reg .x3) (.reg .x11) 291, 0x39448d63), -- ldrb w3, [x11, #291]
    (.ldur .b8 (.reg .x3) (.reg .x29) (-137), 0x385773a3), -- ldurb w3, [x29, #-137]
    (.ldrReg .b8 (.reg .x3) (.reg .x11) (.reg .x19), 0x38736963), -- ldrb w3, [x11, x19]
    (.strUoff .b8 (.reg .x3) (.reg .x11) 291, 0x39048d63), -- strb w3, [x11, #291]
    (.stur .b8 (.reg .x3) (.reg .x29) (-137), 0x381773a3), -- sturb w3, [x29, #-137]
    (.strReg .b8 (.reg .x3) (.reg .x11) (.reg .x19), 0x38336963), -- strb w3, [x11, x19]
    (.ldar .b8 (.reg .x3) (.reg .x11), 0x08dffd63), -- ldarb w3, [x11]
    (.stlr .b8 (.reg .x3) (.reg .x11), 0x089ffd63), -- stlrb w3, [x11]
    (.ldxr .b8 false (.reg .x3) (.reg .x11), 0x085f7d63), -- ldxrb w3, [x11]
    (.stxr .b8 false (.reg .x19) (.reg .x3) (.reg .x11), 0x08137d63), -- stxrb w19, w3, [x11]
    (.ldxr .b8 true (.reg .x3) (.reg .x11), 0x085ffd63), -- ldaxrb w3, [x11]
    (.stxr .b8 true (.reg .x19) (.reg .x3) (.reg .x11), 0x0813fd63), -- stlxrb w19, w3, [x11]
    (.ldrUoff .h16 (.reg .x3) (.reg .x11) 291, 0x79448d63), -- ldrh w3, [x11, #582]
    (.ldur .h16 (.reg .x3) (.reg .x29) (-137), 0x785773a3), -- ldurh w3, [x29, #-137]
    (.ldrReg .h16 (.reg .x3) (.reg .x11) (.reg .x19), 0x78736963), -- ldrh w3, [x11, x19]
    (.strUoff .h16 (.reg .x3) (.reg .x11) 291, 0x79048d63), -- strh w3, [x11, #582]
    (.stur .h16 (.reg .x3) (.reg .x29) (-137), 0x781773a3), -- sturh w3, [x29, #-137]
    (.strReg .h16 (.reg .x3) (.reg .x11) (.reg .x19), 0x78336963), -- strh w3, [x11, x19]
    (.ldar .h16 (.reg .x3) (.reg .x11), 0x48dffd63), -- ldarh w3, [x11]
    (.stlr .h16 (.reg .x3) (.reg .x11), 0x489ffd63), -- stlrh w3, [x11]
    (.ldxr .h16 false (.reg .x3) (.reg .x11), 0x485f7d63), -- ldxrh w3, [x11]
    (.stxr .h16 false (.reg .x19) (.reg .x3) (.reg .x11), 0x48137d63), -- stxrh w19, w3, [x11]
    (.ldxr .h16 true (.reg .x3) (.reg .x11), 0x485ffd63), -- ldaxrh w3, [x11]
    (.stxr .h16 true (.reg .x19) (.reg .x3) (.reg .x11), 0x4813fd63), -- stlxrh w19, w3, [x11]
    (.ldrUoff .w32 (.reg .x3) (.reg .x11) 291, 0xb9448d63), -- ldr w3, [x11, #1164]
    (.ldur .w32 (.reg .x3) (.reg .x29) (-137), 0xb85773a3), -- ldur w3, [x29, #-137]
    (.ldrReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0xb8736963), -- ldr w3, [x11, x19]
    (.strUoff .w32 (.reg .x3) (.reg .x11) 291, 0xb9048d63), -- str w3, [x11, #1164]
    (.stur .w32 (.reg .x3) (.reg .x29) (-137), 0xb81773a3), -- stur w3, [x29, #-137]
    (.strReg .w32 (.reg .x3) (.reg .x11) (.reg .x19), 0xb8336963), -- str w3, [x11, x19]
    (.ldar .w32 (.reg .x3) (.reg .x11), 0x88dffd63), -- ldar w3, [x11]
    (.stlr .w32 (.reg .x3) (.reg .x11), 0x889ffd63), -- stlr w3, [x11]
    (.ldxr .w32 false (.reg .x3) (.reg .x11), 0x885f7d63), -- ldxr w3, [x11]
    (.stxr .w32 false (.reg .x19) (.reg .x3) (.reg .x11), 0x88137d63), -- stxr w19, w3, [x11]
    (.ldxr .w32 true (.reg .x3) (.reg .x11), 0x885ffd63), -- ldaxr w3, [x11]
    (.stxr .w32 true (.reg .x19) (.reg .x3) (.reg .x11), 0x8813fd63), -- stlxr w19, w3, [x11]
    (.ldrUoff .x64 (.reg .x3) (.reg .x11) 291, 0xf9448d63), -- ldr x3, [x11, #2328]
    (.ldur .x64 (.reg .x3) (.reg .x29) (-137), 0xf85773a3), -- ldur x3, [x29, #-137]
    (.ldrReg .x64 (.reg .x3) (.reg .x11) (.reg .x19), 0xf8736963), -- ldr x3, [x11, x19]
    (.strUoff .x64 (.reg .x3) (.reg .x11) 291, 0xf9048d63), -- str x3, [x11, #2328]
    (.stur .x64 (.reg .x3) (.reg .x29) (-137), 0xf81773a3), -- stur x3, [x29, #-137]
    (.strReg .x64 (.reg .x3) (.reg .x11) (.reg .x19), 0xf8336963), -- str x3, [x11, x19]
    (.ldar .x64 (.reg .x3) (.reg .x11), 0xc8dffd63), -- ldar x3, [x11]
    (.stlr .x64 (.reg .x3) (.reg .x11), 0xc89ffd63), -- stlr x3, [x11]
    (.ldxr .x64 false (.reg .x3) (.reg .x11), 0xc85f7d63), -- ldxr x3, [x11]
    (.stxr .x64 false (.reg .x19) (.reg .x3) (.reg .x11), 0xc8137d63), -- stxr w19, x3, [x11]
    (.ldxr .x64 true (.reg .x3) (.reg .x11), 0xc85ffd63), -- ldaxr x3, [x11]
    (.stxr .x64 true (.reg .x19) (.reg .x3) (.reg .x11), 0xc813fd63), -- stlxr w19, x3, [x11]
    (.ldrswUoff (.reg .x3) .sp 291, 0xb9848fe3), -- ldrsw x3, [sp, #1164]
    (.stpOff (.reg .x3) (.reg .x5) (.reg .x11) (-13), 0xa9399563), -- stp x3, x5, [x11, #-104]
    (.ldpOff (.reg .x3) (.reg .x5) (.reg .x11) 29, 0xa94e9563), -- ldp x3, x5, [x11, #232]
    (.stpPre (.reg .x29) (.reg .x30) .sp (-2), 0xa9bf7bfd), -- stp x29, x30, [sp, #-16]!
    (.ldpPost (.reg .x29) (.reg .x30) .sp 2, 0xa8c17bfd), -- ldp x29, x30, [sp], #16
    (.ldpPost (.reg .x3) (.reg .x5) (.reg .x11) (-13), 0xa8f99563), -- ldp x3, x5, [x11], #-104
    (.b (-29), 0x17ffffe3), -- b #-116
    (.bl (-29), 0x97ffffe3), -- bl #-116
    (.bCond .eq (-17), 0x54fffde0), -- b.eq #-68
    (.bCond .ne (-17), 0x54fffde1), -- b.ne #-68
    (.bCond .cs (-17), 0x54fffde2), -- b.cs #-68
    (.bCond .cc (-17), 0x54fffde3), -- b.cc #-68
    (.bCond .mi (-17), 0x54fffde4), -- b.mi #-68
    (.bCond .pl (-17), 0x54fffde5), -- b.pl #-68
    (.bCond .vs (-17), 0x54fffde6), -- b.vs #-68
    (.bCond .vc (-17), 0x54fffde7), -- b.vc #-68
    (.bCond .hi (-17), 0x54fffde8), -- b.hi #-68
    (.bCond .ls (-17), 0x54fffde9), -- b.ls #-68
    (.bCond .ge (-17), 0x54fffdea), -- b.ge #-68
    (.bCond .lt (-17), 0x54fffdeb), -- b.lt #-68
    (.bCond .gt (-17), 0x54fffdec), -- b.gt #-68
    (.bCond .le (-17), 0x54fffded), -- b.le #-68
    (.bCond .al (-17), 0x54fffdee), -- b.al #-68
    (.bCond .nv (-17), 0x54fffdef), -- b.nv #-68
    (.br .x11, 0xd61f0160), -- br x11
    (.blr .x11, 0xd63f0160), -- blr x11
    (.ret .x11, 0xd65f0160), -- ret x11
    (.ldxp false (.reg .x3) (.reg .x5) (.reg .x11), 0xc87f1563), -- ldxp x3, x5, [x11]
    (.stxp false (.reg .x19) (.reg .x3) (.reg .x5) (.reg .x11), 0xc8331563), -- stxp w19, x3, x5, [x11]
    (.ldxp true (.reg .x3) (.reg .x5) (.reg .x11), 0xc87f9563), -- ldaxp x3, x5, [x11]
    (.stxp true (.reg .x19) (.reg .x3) (.reg .x5) (.reg .x11), 0xc8339563), -- stlxp w19, x3, x5, [x11]
    (.dmb .ishld, 0xd50339bf), -- dmb ishld
    (.dmb .ishst, 0xd5033abf), -- dmb ishst
    (.dmb .ish, 0xd5033bbf), -- dmb ish
    (.dmb .sy, 0xd5033fbf), -- dmb sy
    (.isb, 0xd5033fdf), -- isb
    (.yield, 0xd503203f), -- yield
    (.nop, 0xd503201f), -- nop
    (.svc 0, 0xd4000001), -- svc #0
    (.svc 44257, 0xd4159c21), -- svc #44257
    (.brk 0, 0xd4200000), -- brk #0
    (.brk 44257, 0xd4359c20)] -- brk #44257

def instructions := vectors.map Prod.fst

#guard vectors.all fun (i, w) =>
  (encodeWord i).toOption == some w && decodeWord w == some i &&
  (A64.encodeInstr i).toOption == some (encodeBytesNat 4 w) &&
  decodeBytes (encodeBytesNat 4 w) == some i

#guard ((encodeWords instructions).toOption.bind decodeStream) == some instructions
#guard decodeStream [] == some []
#guard (decodeStream [31, 32, 3, 213, 0]).isNone
#guard (decodeBytes []).isNone && (decodeBytes [31, 32, 3, 213, 0]).isNone

-- Reserved fields, a register branch through 31, unsupported instructions
-- (including CAS), and values outside the 32-bit domain must be rejected.
#guard [0x12000000, 0x52c00003, 0x53008003, 0xd61f03e0, 0xd50330bf,
        0x54000010, 0xc8a07c41, 0x1d503201f].all fun n => (decodeWord n).isNone

private def invalid : List A64Instr :=
  [.addImm .w64 .sp .sp 4096 false, .subsImm .w32 .xzr .sp 4096 true,
   .movz .w32 .xzr 0 2, .movn .w64 .xzr 0 4, .movk .w64 .xzr 65536 0,
   .adr .xzr (-1048577), .adrp .xzr 1048576,
   .sbfm .w32 .xzr .xzr 32 0, .ubfm .w64 .xzr .xzr 0 64,
   .ldrUoff .x64 .xzr .sp 4096, .ldrswUoff .xzr .sp 4096,
   .ldur .w32 .xzr .sp (-257), .stur .b8 .xzr .sp 256,
   .stpPre .xzr .xzr .sp (-65), .ldpOff .xzr .xzr .sp 64,
   .b (-33554433), .bl 33554432, .bCond .ne (-262145), .cbz .w32 .xzr 262144,
   .svc 65536, .brk 65536]

#guard invalid.all fun i => (encodeWord i).toOption.isNone
#guard (encodeWords (.nop :: invalid)).toOption.isNone

private def items : List A64Item :=
  [.raw .nop, .symBranch false (.label 7), .symBranch true (.func 4),
   .symCond .eq (.pc 9 2), .symCbz .w32 false (.reg .x3) (.runtime "rt"),
   .symCbz .w64 true .xzr (.extern 0 "f"), .symAdrp .x9 (.static 3 (-8)),
   .symAddLo12 .x10 .x9 (.static 3 (-8))]

private def expected : List A64Fixup :=
  [⟨4, .branch26, .label 7⟩, ⟨8, .branch26, .func 4⟩,
   ⟨12, .cond19, .pc 9 2⟩, ⟨16, .cond19, .runtime "rt"⟩,
   ⟨20, .cond19, .extern 0 "f"⟩, ⟨24, .adrp21, .static 3 (-8)⟩,
   ⟨28, .addLo12, .static 3 (-8)⟩]

#guard match encodeItems items with
  | .error _ => false
  | .ok c => c.fixups == expected && decodeStream c.bytes == some
    [.nop, .b 0, .bl 0, .bCond .eq 0, .cbz .w32 (.reg .x3) 0, .cbnz .w64 .xzr 0,
     .adrp (.reg .x9) 0, .addImm .w64 (.reg .x10) (.reg .x9) 0 false]

-- Repatch nonzero fields, including both halves of ADRP.
#guard decodeWord (patchBranch26 0x97ffffff 3) == some (.bl 3)
#guard decodeWord (patchCond19 0x54ffffe1 7) == some (.bCond .ne 7)
#guard decodeWord (patchCond19 0xb5000003 0x7fffe) == some (.cbnz .w64 (.reg .x3) (-2))
#guard decodeWord (patchAdrp21 0xf0ffffe9 0x100002) == some (.adrp (.reg .x9) (-1048574))
#guard decodeWord (patchAddLo12 0x913ffd2a 0x123456) ==
  some (.addImm .w64 (.reg .x10) (.reg .x9) 0x456 false)

end LambekBackend.DecodeAArch64Tests
