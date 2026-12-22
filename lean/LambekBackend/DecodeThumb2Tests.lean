import LambekBackend.DecodeThumb2

/-! ARMv8-M Mainline reference bytes from
`llvm-mc -triple=thumbv8m.main-none-eabi -show-encoding`, disassembled with
`llvm-objdump -d --triple=thumbv8m.main-none-eabi`. Branch operands in the
assembly column count bytes, while the Lean operands count halfwords. -/
namespace LambekBackend.DecodeThumb2Tests

private def narrow : List (T2Instr × List UInt8) :=
  [
    (.movReg16 (.val .r0) (.val .r7), [0x38, 0x46]), -- mov r0, r7
    (.movReg16 .sp (.val .lr), [0xf5, 0x46]), -- mov sp, lr
    (.movReg16 (.val .r9) .sp, [0xe9, 0x46]), -- mov r9, sp
    (.movReg16 .sp .sp, [0xed, 0x46]), -- mov sp, sp
    (.bx .lr, [0x70, 0x47]), -- bx lr
    (.blx .r9, [0xc8, 0x47]), -- blx r9
    (.bkpt 0, [0x00, 0xbe]), -- bkpt #0
    (.bkpt 255, [0xff, 0xbe]), -- bkpt #255
    (.yield, [0x10, 0xbf]), -- yield
    (.wfe, [0x20, 0xbf]), -- wfe
    (.nop, [0x00, 0xbf]) -- nop
  ]

private def constants : List (T2Instr × List UInt8) :=
  [
    (.movw .r3 0, [0x40, 0xf2, 0x00, 0x03]), -- movw r3, #0
    (.movw .r3 0xabcd, [0x4a, 0xf6, 0xcd, 0x33]), -- movw r3, #0xabcd
    (.movw .r3 0x0800, [0x40, 0xf6, 0x00, 0x03]), -- movw r3, #0x0800
    (.movw .r3 0xffff, [0x4f, 0xf6, 0xff, 0x73]), -- movw r3, #0xffff
    (.movt .r3 0, [0xc0, 0xf2, 0x00, 0x03]), -- movt r3, #0
    (.movt .r3 0xabcd, [0xca, 0xf6, 0xcd, 0x33]), -- movt r3, #0xabcd
    (.movt .r3 0x0800, [0xc0, 0xf6, 0x00, 0x03]), -- movt r3, #0x0800
    (.movt .r3 0xffff, [0xcf, 0xf6, 0xff, 0x73]) -- movt r3, #0xffff
  ]

private def arithmetic : List (T2Instr × List UInt8) :=
  [
    (.addReg .r3 .r9 .r11, [0x09, 0xeb, 0x0b, 0x03]), -- add.w r3, r9, r11
    (.addsReg .r3 .r9 .r11, [0x19, 0xeb, 0x0b, 0x03]), -- adds.w r3, r9, r11
    (.subReg .r3 .r9 .r11, [0xa9, 0xeb, 0x0b, 0x03]), -- sub.w r3, r9, r11
    (.subsReg .r3 .r9 .r11, [0xb9, 0xeb, 0x0b, 0x03]), -- subs.w r3, r9, r11
    (.andReg .r3 .r9 .r11, [0x09, 0xea, 0x0b, 0x03]), -- and.w r3, r9, r11
    (.orrReg .r3 .r9 .r11, [0x49, 0xea, 0x0b, 0x03]), -- orr.w r3, r9, r11
    (.eorReg .r3 .r9 .r11, [0x89, 0xea, 0x0b, 0x03]), -- eor.w r3, r9, r11
    (.lslReg .r3 .r9 .r11, [0x09, 0xfa, 0x0b, 0xf3]), -- lsl.w r3, r9, r11
    (.lsrReg .r3 .r9 .r11, [0x29, 0xfa, 0x0b, 0xf3]), -- lsr.w r3, r9, r11
    (.asrReg .r3 .r9 .r11, [0x49, 0xfa, 0x0b, 0xf3]), -- asr.w r3, r9, r11
    (.rorReg .r3 .r9 .r11, [0x69, 0xfa, 0x0b, 0xf3]), -- ror.w r3, r9, r11
    (.mvnReg .lr .r11, [0x6f, 0xea, 0x0b, 0x0e]), -- mvn.w lr, r11
    (.mul .r3 .r9 .r11, [0x09, 0xfb, 0x0b, 0xf3]), -- mul r3, r9, r11
    (.udiv .r3 .r9 .r11, [0xb9, 0xfb, 0xfb, 0xf3]), -- udiv r3, r9, r11
    (.sdiv .r3 .r9 .r11, [0x99, 0xfb, 0xfb, 0xf3]), -- sdiv r3, r9, r11
    (.mls .r3 .r9 .r11 .r7, [0x09, 0xfb, 0x1b, 0x73]), -- mls r3, r9, r11, r7
    (.umull .r3 .r7 .r9 .r11, [0xa9, 0xfb, 0x0b, 0x37]), -- umull r3, r7, r9, r11
    (.smull .r3 .r7 .r9 .r11, [0x89, 0xfb, 0x0b, 0x37]), -- smull r3, r7, r9, r11
    (.addImm12 .r3 .r9 0, [0x09, 0xf2, 0x00, 0x03]), -- addw r3, r9, #0
    (.addSpImm12 0, [0x0d, 0xf2, 0x00, 0x0d]), -- addw sp, sp, #0
    (.addImm12 .r3 .r9 0xabc, [0x09, 0xf6, 0xbc, 0x23]), -- addw r3, r9, #0xabc
    (.addSpImm12 0xabc, [0x0d, 0xf6, 0xbc, 0x2d]), -- addw sp, sp, #0xabc
    (.addImm12 .r3 .r9 4095, [0x09, 0xf6, 0xff, 0x73]), -- addw r3, r9, #4095
    (.addSpImm12 4095, [0x0d, 0xf6, 0xff, 0x7d]), -- addw sp, sp, #4095
    (.addSpReg .r10, [0x0d, 0xeb, 0x0a, 0x0d]), -- add.w sp, sp, r10
    (.subImm12 .r3 .r9 0, [0xa9, 0xf2, 0x00, 0x03]), -- subw r3, r9, #0
    (.subSpImm12 0, [0xad, 0xf2, 0x00, 0x0d]), -- subw sp, sp, #0
    (.subImm12 .r3 .r9 0xabc, [0xa9, 0xf6, 0xbc, 0x23]), -- subw r3, r9, #0xabc
    (.subSpImm12 0xabc, [0xad, 0xf6, 0xbc, 0x2d]), -- subw sp, sp, #0xabc
    (.subImm12 .r3 .r9 4095, [0xa9, 0xf6, 0xff, 0x73]), -- subw r3, r9, #4095
    (.subSpImm12 4095, [0xad, 0xf6, 0xff, 0x7d]), -- subw sp, sp, #4095
    (.subSpReg .r10, [0xad, 0xeb, 0x0a, 0x0d]), -- sub.w sp, sp, r10
    (.cmpReg .r9 .r11, [0xb9, 0xeb, 0x0b, 0x0f]), -- cmp.w r9, r11
    (.cmpImm8 .r9 0, [0xb9, 0xf1, 0x00, 0x0f]), -- cmp.w r9, #0
    (.cmpImm8 .r9 255, [0xb9, 0xf1, 0xff, 0x0f]) -- cmp.w r9, #255
  ]

private def shifts : List (T2Instr × List UInt8) :=
  [
    (.lslImm .r3 .r11 1, [0x4f, 0xea, 0x4b, 0x03]), -- lsl.w r3, r11, #1
    (.lslImm .r3 .r11 31, [0x4f, 0xea, 0xcb, 0x73]), -- lsl.w r3, r11, #31
    (.lsrImm .r3 .r11 1, [0x4f, 0xea, 0x5b, 0x03]), -- lsr.w r3, r11, #1
    (.lsrImm .r3 .r11 31, [0x4f, 0xea, 0xdb, 0x73]), -- lsr.w r3, r11, #31
    (.lsrImm .r3 .r11 32, [0x4f, 0xea, 0x1b, 0x03]), -- lsr.w r3, r11, #32
    (.asrImm .r3 .r11 1, [0x4f, 0xea, 0x6b, 0x03]), -- asr.w r3, r11, #1
    (.asrImm .r3 .r11 31, [0x4f, 0xea, 0xeb, 0x73]), -- asr.w r3, r11, #31
    (.asrImm .r3 .r11 32, [0x4f, 0xea, 0x2b, 0x03]), -- asr.w r3, r11, #32
    (.rorImm .r3 .r11 1, [0x4f, 0xea, 0x7b, 0x03]), -- ror.w r3, r11, #1
    (.rorImm .r3 .r11 31, [0x4f, 0xea, 0xfb, 0x73]), -- ror.w r3, r11, #31
    (.ubfx .r3 .r9 0 1, [0xc9, 0xf3, 0x00, 0x03]), -- ubfx r3, r9, #0, #1
    (.ubfx .r3 .r9 0 32, [0xc9, 0xf3, 0x1f, 0x03]), -- ubfx r3, r9, #0, #32
    (.ubfx .r3 .r9 17 15, [0xc9, 0xf3, 0x4e, 0x43]), -- ubfx r3, r9, #17, #15
    (.ubfx .r3 .r9 31 1, [0xc9, 0xf3, 0xc0, 0x73]), -- ubfx r3, r9, #31, #1
    (.sbfx .r3 .r9 0 1, [0x49, 0xf3, 0x00, 0x03]), -- sbfx r3, r9, #0, #1
    (.sbfx .r3 .r9 0 32, [0x49, 0xf3, 0x1f, 0x03]), -- sbfx r3, r9, #0, #32
    (.sbfx .r3 .r9 17 15, [0x49, 0xf3, 0x4e, 0x43]), -- sbfx r3, r9, #17, #15
    (.sbfx .r3 .r9 31 1, [0x49, 0xf3, 0xc0, 0x73]), -- sbfx r3, r9, #31, #1
    (.clz .r3 .r11, [0xbb, 0xfa, 0x8b, 0xf3]), -- clz r3, r11
    (.rbit .r3 .r11, [0x9b, 0xfa, 0xab, 0xf3]), -- rbit r3, r11
    (.revW .r3 .r11, [0x9b, 0xfa, 0x8b, 0xf3]), -- rev.w r3, r11
    (.rev16W .r3 .r11, [0x9b, 0xfa, 0x9b, 0xf3]) -- rev16.w r3, r11
  ]

private def memory8 : List (T2Instr × List UInt8) :=
  [
    (.ldrImm12 .b8 .r3 (.val .r9) 0, [0x99, 0xf8, 0x00, 0x30]), -- ldrb.w r3, [r9, #0]
    (.ldrImm12 .b8 .r3 .sp 4095, [0x9d, 0xf8, 0xff, 0x3f]), -- ldrb.w r3, [sp, #4095]
    (.ldrNeg8 .b8 .r3 (.val .r9) 0, [0x19, 0xf8, 0x00, 0x3c]), -- ldrb r3, [r9, #-0]
    (.ldrNeg8 .b8 .r3 .sp 255, [0x1d, 0xf8, 0xff, 0x3c]), -- ldrb r3, [sp, #-255]
    (.ldrReg .b8 .r3 .r9 .r11 0, [0x19, 0xf8, 0x0b, 0x30]), -- ldrb.w r3, [r9, r11, lsl #0]
    (.ldrReg .b8 .r3 .r9 .r11 3, [0x19, 0xf8, 0x3b, 0x30]), -- ldrb.w r3, [r9, r11, lsl #3]
    (.strImm12 .b8 .r3 (.val .r9) 0, [0x89, 0xf8, 0x00, 0x30]), -- strb.w r3, [r9, #0]
    (.strImm12 .b8 .r3 .sp 4095, [0x8d, 0xf8, 0xff, 0x3f]), -- strb.w r3, [sp, #4095]
    (.strNeg8 .b8 .r3 (.val .r9) 0, [0x09, 0xf8, 0x00, 0x3c]), -- strb r3, [r9, #-0]
    (.strNeg8 .b8 .r3 .sp 255, [0x0d, 0xf8, 0xff, 0x3c]), -- strb r3, [sp, #-255]
    (.strReg .b8 .r3 .r9 .r11 0, [0x09, 0xf8, 0x0b, 0x30]), -- strb.w r3, [r9, r11, lsl #0]
    (.strReg .b8 .r3 .r9 .r11 3, [0x09, 0xf8, 0x3b, 0x30]), -- strb.w r3, [r9, r11, lsl #3]
    (.lda .b8 .r3 .sp, [0xdd, 0xe8, 0x8f, 0x3f]), -- ldab r3, [sp]
    (.lda .b8 .r3 (.val .r9), [0xd9, 0xe8, 0x8f, 0x3f]), -- ldab r3, [r9]
    (.stl .b8 .r3 .sp, [0xcd, 0xe8, 0x8f, 0x3f]), -- stlb r3, [sp]
    (.stl .b8 .r3 (.val .r9), [0xc9, 0xe8, 0x8f, 0x3f]), -- stlb r3, [r9]
    (.ldaex .b8 .r3 .sp, [0xdd, 0xe8, 0xcf, 0x3f]), -- ldaexb r3, [sp]
    (.ldaex .b8 .r3 (.val .r9), [0xd9, 0xe8, 0xcf, 0x3f]), -- ldaexb r3, [r9]
    (.stlex .b8 .r7 .r3 .sp, [0xcd, 0xe8, 0xc7, 0x3f]), -- stlexb r7, r3, [sp]
    (.stlex .b8 .r7 .r3 (.val .r9), [0xc9, 0xe8, 0xc7, 0x3f]) -- stlexb r7, r3, [r9]
  ]

private def memory16 : List (T2Instr × List UInt8) :=
  [
    (.ldrImm12 .h16 .r3 (.val .r9) 0, [0xb9, 0xf8, 0x00, 0x30]), -- ldrh.w r3, [r9, #0]
    (.ldrImm12 .h16 .r3 .sp 4095, [0xbd, 0xf8, 0xff, 0x3f]), -- ldrh.w r3, [sp, #4095]
    (.ldrNeg8 .h16 .r3 (.val .r9) 0, [0x39, 0xf8, 0x00, 0x3c]), -- ldrh r3, [r9, #-0]
    (.ldrNeg8 .h16 .r3 .sp 255, [0x3d, 0xf8, 0xff, 0x3c]), -- ldrh r3, [sp, #-255]
    (.ldrReg .h16 .r3 .r9 .r11 0, [0x39, 0xf8, 0x0b, 0x30]), -- ldrh.w r3, [r9, r11, lsl #0]
    (.ldrReg .h16 .r3 .r9 .r11 3, [0x39, 0xf8, 0x3b, 0x30]), -- ldrh.w r3, [r9, r11, lsl #3]
    (.strImm12 .h16 .r3 (.val .r9) 0, [0xa9, 0xf8, 0x00, 0x30]), -- strh.w r3, [r9, #0]
    (.strImm12 .h16 .r3 .sp 4095, [0xad, 0xf8, 0xff, 0x3f]), -- strh.w r3, [sp, #4095]
    (.strNeg8 .h16 .r3 (.val .r9) 0, [0x29, 0xf8, 0x00, 0x3c]), -- strh r3, [r9, #-0]
    (.strNeg8 .h16 .r3 .sp 255, [0x2d, 0xf8, 0xff, 0x3c]), -- strh r3, [sp, #-255]
    (.strReg .h16 .r3 .r9 .r11 0, [0x29, 0xf8, 0x0b, 0x30]), -- strh.w r3, [r9, r11, lsl #0]
    (.strReg .h16 .r3 .r9 .r11 3, [0x29, 0xf8, 0x3b, 0x30]), -- strh.w r3, [r9, r11, lsl #3]
    (.lda .h16 .r3 .sp, [0xdd, 0xe8, 0x9f, 0x3f]), -- ldah r3, [sp]
    (.lda .h16 .r3 (.val .r9), [0xd9, 0xe8, 0x9f, 0x3f]), -- ldah r3, [r9]
    (.stl .h16 .r3 .sp, [0xcd, 0xe8, 0x9f, 0x3f]), -- stlh r3, [sp]
    (.stl .h16 .r3 (.val .r9), [0xc9, 0xe8, 0x9f, 0x3f]), -- stlh r3, [r9]
    (.ldaex .h16 .r3 .sp, [0xdd, 0xe8, 0xdf, 0x3f]), -- ldaexh r3, [sp]
    (.ldaex .h16 .r3 (.val .r9), [0xd9, 0xe8, 0xdf, 0x3f]), -- ldaexh r3, [r9]
    (.stlex .h16 .r7 .r3 .sp, [0xcd, 0xe8, 0xd7, 0x3f]), -- stlexh r7, r3, [sp]
    (.stlex .h16 .r7 .r3 (.val .r9), [0xc9, 0xe8, 0xd7, 0x3f]) -- stlexh r7, r3, [r9]
  ]

private def memory32 : List (T2Instr × List UInt8) :=
  [
    (.ldrImm12 .w32 .r3 (.val .r9) 0, [0xd9, 0xf8, 0x00, 0x30]), -- ldr.w r3, [r9, #0]
    (.ldrImm12 .w32 .r3 .sp 4095, [0xdd, 0xf8, 0xff, 0x3f]), -- ldr.w r3, [sp, #4095]
    (.ldrNeg8 .w32 .r3 (.val .r9) 0, [0x59, 0xf8, 0x00, 0x3c]), -- ldr r3, [r9, #-0]
    (.ldrNeg8 .w32 .r3 .sp 255, [0x5d, 0xf8, 0xff, 0x3c]), -- ldr r3, [sp, #-255]
    (.ldrReg .w32 .r3 .r9 .r11 0, [0x59, 0xf8, 0x0b, 0x30]), -- ldr.w r3, [r9, r11, lsl #0]
    (.ldrReg .w32 .r3 .r9 .r11 3, [0x59, 0xf8, 0x3b, 0x30]), -- ldr.w r3, [r9, r11, lsl #3]
    (.strImm12 .w32 .r3 (.val .r9) 0, [0xc9, 0xf8, 0x00, 0x30]), -- str.w r3, [r9, #0]
    (.strImm12 .w32 .r3 .sp 4095, [0xcd, 0xf8, 0xff, 0x3f]), -- str.w r3, [sp, #4095]
    (.strNeg8 .w32 .r3 (.val .r9) 0, [0x49, 0xf8, 0x00, 0x3c]), -- str r3, [r9, #-0]
    (.strNeg8 .w32 .r3 .sp 255, [0x4d, 0xf8, 0xff, 0x3c]), -- str r3, [sp, #-255]
    (.strReg .w32 .r3 .r9 .r11 0, [0x49, 0xf8, 0x0b, 0x30]), -- str.w r3, [r9, r11, lsl #0]
    (.strReg .w32 .r3 .r9 .r11 3, [0x49, 0xf8, 0x3b, 0x30]), -- str.w r3, [r9, r11, lsl #3]
    (.lda .w32 .r3 .sp, [0xdd, 0xe8, 0xaf, 0x3f]), -- lda r3, [sp]
    (.lda .w32 .r3 (.val .r9), [0xd9, 0xe8, 0xaf, 0x3f]), -- lda r3, [r9]
    (.stl .w32 .r3 .sp, [0xcd, 0xe8, 0xaf, 0x3f]), -- stl r3, [sp]
    (.stl .w32 .r3 (.val .r9), [0xc9, 0xe8, 0xaf, 0x3f]), -- stl r3, [r9]
    (.ldaex .w32 .r3 .sp, [0xdd, 0xe8, 0xef, 0x3f]), -- ldaex r3, [sp]
    (.ldaex .w32 .r3 (.val .r9), [0xd9, 0xe8, 0xef, 0x3f]), -- ldaex r3, [r9]
    (.stlex .w32 .r7 .r3 .sp, [0xcd, 0xe8, 0xe7, 0x3f]), -- stlex r7, r3, [sp]
    (.stlex .w32 .r7 .r3 (.val .r9), [0xc9, 0xe8, 0xe7, 0x3f]) -- stlex r7, r3, [r9]
  ]

private def branches : List (T2Instr × List UInt8) :=
  [
    (.pushFrame, [0x2d, 0xe9, 0x80, 0x40]), -- stmdb sp!, {r7, lr}
    (.popFrame, [0xbd, 0xe8, 0x80, 0x40]), -- ldmia sp!, {r7, lr}
    (.bW 0, [0x00, 0xf0, 0x00, 0xb8]), -- b.w #0
    (.bW 1, [0x00, 0xf0, 0x01, 0xb8]), -- b.w #2
    (.bW (-1), [0xff, 0xf7, 0xff, 0xbf]), -- b.w #-2
    (.bW 12345, [0x06, 0xf0, 0x39, 0xb8]), -- b.w #24690
    (.bW (-12345), [0xf9, 0xf7, 0xc7, 0xbf]), -- b.w #-24690
    (.bW 2097152, [0x00, 0xf0, 0x00, 0xb0]), -- b.w #4194304
    (.bW 4194304, [0x00, 0xf0, 0x00, 0x98]), -- b.w #8388608
    (.bW (-2097152), [0x00, 0xf4, 0x00, 0xb8]), -- b.w #-4194304
    (.bW (-4194304), [0x00, 0xf4, 0x00, 0xb0]), -- b.w #-8388608
    (.bW (-6291456), [0x00, 0xf4, 0x00, 0x98]), -- b.w #-12582912
    (.bW 8388607, [0xff, 0xf3, 0xff, 0x97]), -- b.w #16777214
    (.bW (-8388608), [0x00, 0xf4, 0x00, 0x90]), -- b.w #-16777216
    (.bl 0, [0x00, 0xf0, 0x00, 0xf8]), -- bl #0
    (.bl 1, [0x00, 0xf0, 0x01, 0xf8]), -- bl #2
    (.bl (-1), [0xff, 0xf7, 0xff, 0xff]), -- bl #-2
    (.bl 12345, [0x06, 0xf0, 0x39, 0xf8]), -- bl #24690
    (.bl (-12345), [0xf9, 0xf7, 0xc7, 0xff]), -- bl #-24690
    (.bl 2097152, [0x00, 0xf0, 0x00, 0xf0]), -- bl #4194304
    (.bl 4194304, [0x00, 0xf0, 0x00, 0xd8]), -- bl #8388608
    (.bl (-2097152), [0x00, 0xf4, 0x00, 0xf8]), -- bl #-4194304
    (.bl (-4194304), [0x00, 0xf4, 0x00, 0xf0]), -- bl #-8388608
    (.bl (-6291456), [0x00, 0xf4, 0x00, 0xd8]), -- bl #-12582912
    (.bl 8388607, [0xff, 0xf3, 0xff, 0xd7]), -- bl #16777214
    (.bl (-8388608), [0x00, 0xf4, 0x00, 0xd0]) -- bl #-16777216
  ]

private def conditional : List (T2Instr × List UInt8) :=
  [
    (.bCondW .eq 0, [0x00, 0xf0, 0x00, 0x80]), -- beq.w #0
    (.bCondW .ne 1, [0x40, 0xf0, 0x01, 0x80]), -- bne.w #2
    (.bCondW .cs (-1), [0xbf, 0xf4, 0xff, 0xaf]), -- bcs.w #-2
    (.bCondW .cc 12345, [0xc6, 0xf0, 0x39, 0x80]), -- bcc.w #24690
    (.bCondW .mi (-12345), [0x39, 0xf5, 0xc7, 0xaf]), -- bmi.w #-24690
    (.bCondW .pl 131072, [0x40, 0xf1, 0x00, 0xa0]), -- bpl.w #262144
    (.bCondW .vs 262144, [0x80, 0xf1, 0x00, 0x88]), -- bvs.w #524288
    (.bCondW .vc (-131072), [0xc0, 0xf5, 0x00, 0xa8]), -- bvc.w #-262144
    (.bCondW .hi (-262144), [0x00, 0xf6, 0x00, 0x88]), -- bhi.w #-524288
    (.bCondW .ls 2047, [0x40, 0xf2, 0xff, 0x87]), -- bls.w #4094
    (.bCondW .ge 2048, [0x81, 0xf2, 0x00, 0x80]), -- bge.w #4096
    (.bCondW .lt (-2048), [0xff, 0xf6, 0x00, 0xa8]), -- blt.w #-4096
    (.bCondW .gt 524287, [0x3f, 0xf3, 0xff, 0xaf]), -- bgt.w #1048574
    (.bCondW .le (-524288), [0x40, 0xf7, 0x00, 0x80]), -- ble.w #-1048576
    (.tbhPc .r11, [0xdf, 0xe8, 0x1b, 0xf0]), -- tbh [pc, r11, lsl #1]
    (.dmb .ishst, [0xbf, 0xf3, 0x5a, 0x8f]), -- dmb ishst
    (.dmb .ish, [0xbf, 0xf3, 0x5b, 0x8f]), -- dmb ish
    (.dmb .sy, [0xbf, 0xf3, 0x5f, 0x8f]), -- dmb sy
    (.isb, [0xbf, 0xf3, 0x6f, 0x8f]) -- isb
  ]

def vectors := narrow ++ constants ++ arithmetic ++ shifts ++ memory8 ++
  memory16 ++ memory32 ++ branches ++ conditional

private def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: xs, b :: ys => Nat.beq a.toNat b.toNat && bytesEq xs ys
  | _, _ => false

private theorem uint8_of_toNat_eq : ∀ {a b : UInt8}, a.toNat = b.toNat → a = b
  | ⟨⟨a⟩⟩, ⟨⟨b⟩⟩, h => by
    have : a = b := Fin.ext h
    cases this
    rfl

private theorem bytesEq_eq : ∀ {xs ys : List UInt8}, bytesEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hab : a = b := uint8_of_toNat_eq (Nat.eq_of_beq_eq_true h1)
    rw [hab, bytesEq_eq h2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

private def agrees (p : T2Instr × List UInt8) : Bool :=
  match encodeT2Bytes p.1 with
  | .error _ => false
  | .ok bs => bytesEq bs p.2

private theorem all_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, h => nomatch h
  | a :: xs, hall, x, hx => by
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hall
    cases hx with
    | head => exact h1
    | tail _ hm => exact all_mem h2 x hm

theorem golden {i : T2Instr} {bs : List UInt8} (h : (i, bs) ∈ vectors) (rest : List UInt8) :
    encodeT2Bytes i = .ok bs ∧ decodeT2 (bs ++ rest) = some (i, rest) := by
  have all_agree : vectors.all agrees = true := by
    simp only [vectors, List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide
  have ok := all_mem all_agree (i, bs) h
  simp only [agrees] at ok
  cases he : encodeT2Bytes i with
  | error _ => rw [he] at ok; exact Bool.noConfusion ok
  | ok bytes =>
    rw [he] at ok
    have e : bytes = bs := bytesEq_eq ok
    cases e
    exact ⟨rfl, decodeT2_encodeT2 he rest⟩

#guard vectors.all fun (i, bs) =>
  (encodeT2Bytes i).toOption == some bs && decodeT2 bs == some (i, [])

-- Truncated input, invalid narrow register fields, reserved wide fields,
-- unsupported aliases and unpredictable operand combinations.
private def malformed : List (List UInt8) :=
  [[], [0xbf], [0x00, 0xf0], [0x00, 0xf0, 0x00],
   [0x00, 0x00], [0x01, 0xbf], [0x71, 0x47], [0x68, 0x47], [0xf8, 0x47],
   [0x78, 0x46], [0x87, 0x46], -- MOV from/to PC
   [0x40, 0xf2, 0x00, 0x0d], [0xc0, 0xf2, 0x00, 0x0f], -- MOVW SP / MOVT PC
   [0x09, 0xeb, 0x0d, 0x03], [0x0d, 0xeb, 0x0b, 0x03], -- SP in regular ADD
   [0x4f, 0xea, 0x0b, 0x03], [0x4f, 0xea, 0x3b, 0x03], -- LSL #0 / RRX
   [0xc9, 0xf3, 0xc1, 0x73], [0x49, 0xf3, 0x20, 0x03], -- bitfield overflow / reserved bit
   [0xbb, 0xfa, 0x8a, 0xf3], [0x9b, 0xfa, 0xaa, 0xf3], -- CLZ / RBIT mismatched Rm
   [0x9b, 0xfa, 0x8a, 0xf3], [0x9b, 0xfa, 0x9a, 0xf3], -- REV / REV16 mismatched Rm
   [0xa9, 0xfb, 0x0b, 0x33], [0x89, 0xfb, 0x0b, 0x33], -- RdLo = RdHi
   [0xdf, 0xf8, 0x00, 0x30], [0xd9, 0xf8, 0x00, 0xf0], -- PC base / target
   [0x59, 0xf8, 0x4b, 0x30], [0x49, 0xf8, 0xff, 0x3d], -- reserved shift / writeback
   [0x2d, 0xe9, 0x80, 0x41], [0xbd, 0xe8, 0x80, 0x80], -- other register lists
   [0x80, 0xf3, 0x00, 0x80], [0xc0, 0xf3, 0x00, 0x80], -- conditions 14 and 15
   [0xdf, 0xe8, 0x0b, 0xf0], [0xdf, 0xe8, 0x1d, 0xf0], -- TBB / TBH with SP
   [0xd9, 0xe8, 0xff, 0x3f], [0xd9, 0xe8, 0xae, 0x3f], -- size 3 / invalid low nibble
   [0xc9, 0xe8, 0xe3, 0x3f], [0xc9, 0xe8, 0xe9, 0x3f], -- STLEX Rd = Rt / Rd = Rn
   [0xbf, 0xf3, 0x59, 0x8f], [0xbf, 0xf3, 0x6b, 0x8f]] -- DMB option 9 / ISB option 11

theorem reject_malformed : malformed.all (fun bs => (decodeT2 bs).isNone) = true := by decide

private def invalid : List T2Instr :=
  [.bkpt 256, .movw .r3 65536, .movt .r3 65536,
   .umull .r3 .r3 .r9 .r11, .smull .lr .lr .r9 .r11,
   .addImm12 .r3 .r9 4096, .subImm12 .r3 .r9 4096, .addSpImm12 4096, .subSpImm12 4096,
   .cmpImm8 .r9 256, .lslImm .r3 .r9 0, .lslImm .r3 .r9 32,
   .lsrImm .r3 .r9 0, .lsrImm .r3 .r9 33, .asrImm .r3 .r9 0, .asrImm .r3 .r9 33,
   .rorImm .r3 .r9 0, .rorImm .r3 .r9 32,
   .ubfx .r3 .r9 32 1, .ubfx .r3 .r9 0 0, .ubfx .r3 .r9 31 2,
   .sbfx .r3 .r9 32 1, .sbfx .r3 .r9 0 0, .sbfx .r3 .r9 0 33,
   .ldrImm12 .b8 .r3 .sp 4096, .strImm12 .w32 .r3 .sp 4096,
   .ldrNeg8 .h16 .r3 .sp 256, .strNeg8 .b8 .r3 .sp 256,
   .ldrReg .w32 .r3 .r9 .r11 4, .strReg .b8 .r3 .r9 .r11 4,
   .bW 8388608, .bW (-8388609), .bl 8388608, .bl (-8388609),
   .bCondW .ne 524288, .bCondW .eq (-524289),
   .stlex .h16 .r3 .r3 .sp, .stlex .b8 .r9 .r3 (.val .r9)]

theorem reject_invalid : invalid.all (fun i => (encodeT2Bytes i).toOption.isNone) = true := by decide

end LambekBackend.DecodeThumb2Tests
