import LambekBackend.DecodeArm32

/-! ARM1176JZF-S A32 golden bytes assembled with
`llvm-mc -triple=armv6kz-unknown-linux-gnueabihf -mcpu=arm1176jzf-s -show-encoding`.
The assembly comments use byte displacements while the codec counts words. -/
namespace LambekBackend.DecodeArm32Tests
open LambekSpec

def vectors : List (Arm32Instr × List UInt8) :=
  [
    (.movReg .al (.val .r3) .sp, [0x0d, 0x30, 0xa0, 0xe1]), -- mov r3, sp
    (.movReg .ne .sp (.val .lr), [0x0e, 0xd0, 0xa0, 0x11]), -- movne sp, lr
    (.movImm .eq .r3 0 255, [0xff, 0x30, 0xa0, 0x03]), -- moveq r3, #255
    (.movImm .al .r3 1 6, [0x06, 0x31, 0xa0, 0xe3]), -- mov r3, #0x80000001
    (.movImm .al .r3 15 1, [0x01, 0x3f, 0xa0, 0xe3]), -- mov r3, #1, 30
    (.mvnReg .r3 .r7, [0x07, 0x30, 0xe0, 0xe1]), -- mvn r3, r7
    (.mvnImm .r4 0 0, [0x00, 0x40, 0xe0, 0xe3]), -- mvn r4, #0
    (.addReg .r3 .r5 .r7, [0x07, 0x30, 0x85, 0xe0]), -- add r3, r5, r7
    (.addsReg .r3 .r5 .r7, [0x07, 0x30, 0x95, 0xe0]), -- adds r3, r5, r7
    (.subReg .r3 .r5 .r7, [0x07, 0x30, 0x45, 0xe0]), -- sub r3, r5, r7
    (.subsReg .r3 .r5 .r7, [0x07, 0x30, 0x55, 0xe0]), -- subs r3, r5, r7
    (.andReg .r3 .r5 .r7, [0x07, 0x30, 0x05, 0xe0]), -- and r3, r5, r7
    (.orrReg .r3 .r5 .r7, [0x07, 0x30, 0x85, 0xe1]), -- orr r3, r5, r7
    (.eorReg .r3 .r5 .r7, [0x07, 0x30, 0x25, 0xe0]), -- eor r3, r5, r7
    (.bicReg .r3 .r5 .r7, [0x07, 0x30, 0xc5, 0xe1]), -- bic r3, r5, r7
    (.addRegLsl .r3 .r5 .r7 1, [0x87, 0x30, 0x85, 0xe0]), -- add r3, r5, r7, lsl #1
    (.addRegLsl .r3 .r5 .r7 31, [0x87, 0x3f, 0x85, 0xe0]), -- add r3, r5, r7, lsl #31
    (.addImm .hi (.val .r3) .sp 12 0xab, [0xab, 0x3c, 0x8d, 0x82]), -- addhi r3, sp, #0xab00
    (.addImm .al .sp .sp 0 16, [0x10, 0xd0, 0x8d, 0xe2]), -- add sp, sp, #16
    (.addsImm .r12 .r0 10 1, [0x01, 0xca, 0x90, 0xe2]), -- adds r12, r0, #4096
    (.subImm .sp .sp 0 64, [0x40, 0xd0, 0x4d, 0xe2]), -- sub sp, sp, #64
    (.subsImm .r3 .r5 8 0xab, [0xab, 0x38, 0x55, 0xe2]), -- subs r3, r5, #0xab0000
    (.rsbImm .r3 .r5 0 0, [0x00, 0x30, 0x65, 0xe2]), -- rsb r3, r5, #0
    (.orrImm .r3 .r5 4 0xab, [0xab, 0x34, 0x85, 0xe3]), -- orr r3, r5, #0xab000000
    (.addPcImm .r3 4 0xab, [0xab, 0x34, 0x8f, 0xe2]), -- add r3, pc, #0xab000000
    (.addPcImm .r3 0 0, [0x00, 0x30, 0x8f, 0xe2]), -- add r3, pc, #0
    (.addImm .al (.val .r3) (.val .r3) 8 0, [0x00, 0x38, 0x83, 0xe2]), -- add r3, r3, #0, 16
    (.addImm .al (.val .r3) (.val .r3) 12 0, [0x00, 0x3c, 0x83, 0xe2]), -- add r3, r3, #0, 24
    (.addImm .al (.val .r3) (.val .r3) 0 0, [0x00, 0x30, 0x83, 0xe2]), -- add r3, r3, #0
    (.cmpReg .r5 .r7, [0x07, 0x00, 0x55, 0xe1]), -- cmp r5, r7
    (.cmpImm .r5 12 255, [0xff, 0x0c, 0x55, 0xe3]), -- cmp r5, #0xff00
    (.tstReg .r5 .r7, [0x07, 0x00, 0x15, 0xe1]), -- tst r5, r7
    (.tstImm .r5 1 2, [0x02, 0x01, 0x15, 0xe3]), -- tst r5, #0x80000000
    (.mul .r3 .r5 .r7, [0x95, 0x07, 0x03, 0xe0]), -- mul r3, r5, r7
    (.mul .r5 .r5 .r7, [0x95, 0x07, 0x05, 0xe0]), -- mul r5, r5, r7
    (.umull .r3 .r4 .r5 .r7, [0x95, 0x37, 0x84, 0xe0]), -- umull r3, r4, r5, r7
    (.smull .r3 .r4 .r5 .r7, [0x95, 0x37, 0xc4, 0xe0]), -- smull r3, r4, r5, r7
    (.umull .r3 .r7 .r5 .r7, [0x95, 0x37, 0x87, 0xe0]), -- umull r3, r7, r5, r7
    (.lslImm .r3 .r7 31, [0x87, 0x3f, 0xa0, 0xe1]), -- lsl r3, r7, #31
    (.lsrImm .r3 .r7 32, [0x27, 0x30, 0xa0, 0xe1]), -- lsr r3, r7, #32
    (.lsrImm .r3 .r7 1, [0xa7, 0x30, 0xa0, 0xe1]), -- lsr r3, r7, #1
    (.asrImm .r3 .r7 32, [0x47, 0x30, 0xa0, 0xe1]), -- asr r3, r7, #32
    (.asrImm .r3 .r7 9, [0xc7, 0x34, 0xa0, 0xe1]), -- asr r3, r7, #9
    (.rorImm .r3 .r7 1, [0xe7, 0x30, 0xa0, 0xe1]), -- ror r3, r7, #1
    (.lslReg .r3 .r5 .r7, [0x15, 0x37, 0xa0, 0xe1]), -- lsl r3, r5, r7
    (.lsrReg .r3 .r5 .r7, [0x35, 0x37, 0xa0, 0xe1]), -- lsr r3, r5, r7
    (.asrReg .r3 .r5 .r7, [0x55, 0x37, 0xa0, 0xe1]), -- asr r3, r5, r7
    (.rorReg .r3 .r5 .r7, [0x75, 0x37, 0xa0, 0xe1]), -- ror r3, r5, r7
    (.uxtb .r3 .r7, [0x77, 0x30, 0xef, 0xe6]), -- uxtb r3, r7
    (.uxth .r3 .r7, [0x77, 0x30, 0xff, 0xe6]), -- uxth r3, r7
    (.sxtb .r3 .r7, [0x77, 0x30, 0xaf, 0xe6]), -- sxtb r3, r7
    (.sxth .r3 .r7, [0x77, 0x30, 0xbf, 0xe6]), -- sxth r3, r7
    (.clz .r3 .r7, [0x17, 0x3f, 0x6f, 0xe1]), -- clz r3, r7
    (.rev .r3 .r7, [0x37, 0x3f, 0xbf, 0xe6]), -- rev r3, r7
    (.rev16 .r3 .r7, [0xb7, 0x3f, 0xbf, 0xe6]), -- rev16 r3, r7
    (.ldrImm .b8 true .r3 (.val .r5) 4095, [0xff, 0x3f, 0xd5, 0xe5]), -- ldrb r3, [r5, #4095]
    (.ldrImm .b8 false .r3 .sp 54, [0x36, 0x30, 0x5d, 0xe5]), -- ldrb r3, [sp, #-54]
    (.ldrImm .h16 true .r3 (.val .r5) 255, [0xbf, 0x3f, 0xd5, 0xe1]), -- ldrh r3, [r5, #255]
    (.ldrImm .h16 false .r3 .sp 171, [0xbb, 0x3a, 0x5d, 0xe1]), -- ldrh r3, [sp, #-171]
    (.ldrImm .w32 true .r3 (.val .r5) 4095, [0xff, 0x3f, 0x95, 0xe5]), -- ldr r3, [r5, #4095]
    (.ldrImm .w32 false .r3 .sp 4, [0x04, 0x30, 0x1d, 0xe5]), -- ldr r3, [sp, #-4]
    (.strImm .b8 true .r3 (.val .r5) 42, [0x2a, 0x30, 0xc5, 0xe5]), -- strb r3, [r5, #42]
    (.strImm .b8 false .r3 .sp 4095, [0xff, 0x3f, 0x4d, 0xe5]), -- strb r3, [sp, #-4095]
    (.strImm .h16 true .r3 (.val .r5) 171, [0xbb, 0x3a, 0xc5, 0xe1]), -- strh r3, [r5, #171]
    (.strImm .h16 false .r3 .sp 255, [0xbf, 0x3f, 0x4d, 0xe1]), -- strh r3, [sp, #-255]
    (.strImm .w32 true .r3 (.val .r5) 0, [0x00, 0x30, 0x85, 0xe5]), -- str r3, [r5, #0]
    (.strImm .w32 false .r3 (.val .r5) 0, [0x00, 0x30, 0x05, 0xe5]), -- str r3, [r5, #-0]
    (.ldrReg .b8 .r3 (.val .r5) .r7 3, [0x87, 0x31, 0xd5, 0xe7]), -- ldrb r3, [r5, r7, lsl #3]
    (.ldrReg .h16 .r3 .sp .r7 0, [0xb7, 0x30, 0x9d, 0xe1]), -- ldrh r3, [sp, r7]
    (.ldrReg .w32 .r3 (.val .r5) .r7 2, [0x07, 0x31, 0x95, 0xe7]), -- ldr r3, [r5, r7, lsl #2]
    (.strReg .b8 .r3 .sp .r7 0, [0x07, 0x30, 0xcd, 0xe7]), -- strb r3, [sp, r7]
    (.strReg .h16 .r3 (.val .r5) .r7 0, [0xb7, 0x30, 0x85, 0xe1]), -- strh r3, [r5, r7]
    (.strReg .w32 .r3 (.val .r5) .r7 1, [0x87, 0x30, 0x85, 0xe7]), -- str r3, [r5, r7, lsl #1]
    (.pushFrame, [0x00, 0x48, 0x2d, 0xe9]), -- push {r11, lr}
    (.popFrame, [0x00, 0x48, 0xbd, 0xe8]), -- pop {r11, lr}
    (.pushMask 0x40f0, [0xf0, 0x40, 0x2d, 0xe9]), -- push {r4-r7, lr}
    (.popMask 0x40f0, [0xf0, 0x40, 0xbd, 0xe8]), -- pop {r4-r7, lr}
    (.b 0, [0x00, 0x00, 0x00, 0xea]), -- b #0
    (.b (-8388608), [0x00, 0x00, 0x80, 0xea]), -- b #-33554432
    (.b 8388607, [0xff, 0xff, 0x7f, 0xea]), -- b #33554428
    (.bCond .eq (-1), [0xff, 0xff, 0xff, 0x0a]), -- beq #-4
    (.bCond .ne 1, [0x01, 0x00, 0x00, 0x1a]), -- bne #4
    (.bCond .cs 2, [0x02, 0x00, 0x00, 0x2a]), -- bcs #8
    (.bCond .cc 2, [0x02, 0x00, 0x00, 0x3a]), -- bcc #8
    (.bCond .mi 2, [0x02, 0x00, 0x00, 0x4a]), -- bmi #8
    (.bCond .pl 2, [0x02, 0x00, 0x00, 0x5a]), -- bpl #8
    (.bCond .vs 2, [0x02, 0x00, 0x00, 0x6a]), -- bvs #8
    (.bCond .vc 2, [0x02, 0x00, 0x00, 0x7a]), -- bvc #8
    (.bCond .hi 2, [0x02, 0x00, 0x00, 0x8a]), -- bhi #8
    (.bCond .ls 2, [0x02, 0x00, 0x00, 0x9a]), -- bls #8
    (.bCond .ge 2, [0x02, 0x00, 0x00, 0xaa]), -- bge #8
    (.bCond .lt 2, [0x02, 0x00, 0x00, 0xba]), -- blt #8
    (.bCond .gt 8388607, [0xff, 0xff, 0x7f, 0xca]), -- bgt #33554428
    (.bCond .le (-8388608), [0x00, 0x00, 0x80, 0xda]), -- ble #-33554432
    (.bl (-2), [0xfe, 0xff, 0xff, 0xeb]), -- bl #-8
    (.bx .lr, [0x1e, 0xff, 0x2f, 0xe1]), -- bx lr
    (.blx .r7, [0x37, 0xff, 0x2f, 0xe1]), -- blx r7
    (.ldrex .w32 .r3 .r5, [0x9f, 0x3f, 0x95, 0xe1]), -- ldrex r3, [r5]
    (.ldrex .b8 .r3 .r5, [0x9f, 0x3f, 0xd5, 0xe1]), -- ldrexb r3, [r5]
    (.ldrex .h16 .r3 .r5, [0x9f, 0x3f, 0xf5, 0xe1]), -- ldrexh r3, [r5]
    (.strex .w32 .r3 .r7 .r5, [0x97, 0x3f, 0x85, 0xe1]), -- strex r3, r7, [r5]
    (.strex .b8 .r3 .r7 .r5, [0x97, 0x3f, 0xc5, 0xe1]), -- strexb r3, r7, [r5]
    (.strex .h16 .r3 .r7 .r5, [0x97, 0x3f, 0xe5, 0xe1]), -- strexh r3, r7, [r5]
    (.clrex, [0x1f, 0xf0, 0x7f, 0xf5]), -- clrex
    (.dmbCp15 .r12, [0xba, 0xcf, 0x07, 0xee]), -- mcr p15, #0, r12, c7, c10, #5
    (.dsbCp15 .r12, [0x9a, 0xcf, 0x07, 0xee]), -- mcr p15, #0, r12, c7, c10, #4
    (.isbCp15 .r12, [0x95, 0xcf, 0x07, 0xee]), -- mcr p15, #0, r12, c7, c5, #4
    (.nop, [0x00, 0xf0, 0x20, 0xe3]), -- nop
    (.yield, [0x01, 0xf0, 0x20, 0xe3]), -- yield
    (.svc 0, [0x00, 0x00, 0x00, 0xef]), -- svc #0
    (.svc 0xffffff, [0xff, 0xff, 0xff, 0xef]), -- svc #0xffffff
    (.bkpt 0, [0x70, 0x00, 0x20, 0xe1]), -- bkpt #0
    (.bkpt 0xabcd, [0x7d, 0xbc, 0x2a, 0xe1]), -- bkpt #0xabcd
    (.bkpt 0xffff, [0x7f, 0xff, 0x2f, 0xe1]) -- bkpt #0xffff
  ]

#guard vectors.all fun (i, bs) =>
  let w := decodeBytesNat bs
  (encodeArm32Word i).toOption == some w && decodeArm32Word w == some i &&
  (encodeArm32Bytes i).toOption == some bs && decodeArm32Bytes bs == some i

private def instructions := vectors.map Prod.fst

#guard ((encodeArm32Words instructions).toOption.bind decodeArm32Stream) == some instructions
#guard decodeArm32Stream [] == some []
#guard (decodeArm32Stream [0x00, 0xf0, 0x20, 0xe3, 0x00]).isNone
#guard (decodeArm32Bytes []).isNone && (decodeArm32Bytes [0, 0, 0]).isNone
#guard (decodeArm32Bytes [0, 0, 0, 0, 0]).isNone

-- Every representable value has a canonical rotation no greater than the
-- original one, including carry-wrapping bytes and the sixteen encodings of zero.
#guard (List.range 16).all fun r => (List.range 256).all fun i =>
  let n := Arm32.ror32 i (2 * r)
  match Arm32.encodeRotImm8 n with
  | none => false
  | some (s, b) => s ≤ r && b < 256 && Arm32.ror32 b (2 * s) == n

#guard Arm32.encodeRotImm8 0x1000000ff == some (0, 255)
#guard Arm32.encodeRotImm8 0x80000001 == some (1, 6)
#guard Arm32.encodeRotImm8 4095 == none
#guard Arm32.encodeRotImm8 0x12345678 == none

private def invalid : List Arm32Instr :=
  [.movImm .al .r3 16 0, .mvnImm .r3 0 256, .addsImm .r12 .r0 0 4095,
   .addRegLsl .r3 .r5 .r7 0, .addRegLsl .r3 .r5 .r7 32,
   .lslImm .r3 .r7 0, .lslImm .r3 .r7 32, .rorImm .r3 .r7 0, .rorImm .r3 .r7 32,
   .lsrImm .r3 .r7 0, .lsrImm .r3 .r7 33, .asrImm .r3 .r7 0, .asrImm .r3 .r7 33,
   .umull .r3 .r3 .r5 .r7, .smull .r3 .r3 .r5 .r7,
   .strex .w32 .r3 .r3 .r5, .strex .b8 .r3 .r7 .r3, .strex .h16 .r3 .r3 .r3,
   .ldrImm .h16 true .r3 .sp 256, .strImm .h16 false .r3 .sp 256,
   .ldrImm .b8 false .r3 .sp 4096, .strImm .w32 true .r3 .sp 4096,
   .ldrReg .h16 .r3 .sp .r7 1, .strReg .h16 .r3 .sp .r7 2,
   .ldrReg .w32 .r3 .sp .r7 4, .strReg .b8 .r3 .sp .r7 4,
   .pushMask 0, .pushMask 0x2000, .pushMask 0x8000, .pushMask 65536,
   .popMask 0, .popMask 0x6000, .popMask 0xc000, .popMask 65536,
   .bCond .al 0, .bCond .lt 8388608, .b (-8388609), .bl 8388608,
   .svc 0x1000000, .bkpt 65536]

#guard invalid.all fun i => (encodeArm32Word i).toOption.isNone
#guard (encodeArm32Words (.nop :: invalid)).toOption.isNone
#guard [13, 15].all fun r => (Arm32ValReg.ofEncoding r).isNone
#guard (Arm32Reg.ofEncoding 15).isNone && (Arm32Cond.ofEncoding 15).isNone

-- Reject aliasing STREX and long multiplies, invalid register classes,
-- shifted halfword offsets, invalid masks, reserved bits and NV outside CLREX.
#guard [0xe1853f93, 0xe1c33f97, 0xe1e33f93, 0xe0833795, 0xe0c33795,
        0xe085d007, 0xe085300f, 0xe12fff1d, 0xe12fff1f, 0xe59f3000,
        0xe19531b7, 0xe18532b7, 0xe7953207, 0xe92d0000, 0xe92d2000,
        0xe92d8000, 0xe8bd0000, 0xe8bd8000, 0xe1553007, 0xe1153007,
        0xe1a03067, 0xf1a03007, 0xfa000000, 0xf57ff01e, 0x1e320f000].all
  fun w => (decodeArm32Word w).isNone

private def items : List Arm32Item :=
  [.word .nop, .symBranch false (.label 7), .symBranch true (.func 4),
   .symCond .ne (.pc 9 2), .symPcAdd 3 .r3 (.static 3 8), .symPcAdd 2 .r3 (.static 3 8),
   .symPcAdd 1 .r3 (.static 3 8), .symPcAdd 0 .r3 (.static 3 8),
   .symBranch true (.runtime "rt"), .symBranch true (.extern 0 "f")]

private def expected : List Arm32Fixup :=
  [⟨4, .branch24, .label 7⟩, ⟨8, .call24, .func 4⟩, ⟨12, .cond24, .pc 9 2⟩,
   ⟨16, .pcAdd3, .static 3 8⟩, ⟨20, .pcAdd2, .static 3 8⟩,
   ⟨24, .pcAdd1, .static 3 8⟩, ⟨28, .pcAdd0, .static 3 8⟩,
   ⟨32, .call24, .runtime "rt"⟩, ⟨36, .call24, .extern 0 "f"⟩]

-- LLVM canonicalizes ADD from PC with zero to ADR with rotation 0.
-- Relocations must preserve rotation 4 even before the high byte is patched.
#guard match encodeArm32Items items with
  | .error _ => false
  | .ok c => c.fixups == expected && decodeChunkArm32 c == some
    [.nop, .b 0, .bl 0, .bCond .ne 0, .addPcImm .r3 4 0,
     .addImm .al (.val .r3) (.val .r3) 8 0, .addImm .al (.val .r3) (.val .r3) 12 0,
     .addImm .al (.val .r3) (.val .r3) 0 0, .bl 0, .bl 0]

#guard (encodeArm32Items [.symPcAdd 4 .r3 (.label 0)]).toOption.isNone
#guard (encodeArm32Items [.symCond .al (.label 0)]).toOption.isNone

end LambekBackend.DecodeArm32Tests
