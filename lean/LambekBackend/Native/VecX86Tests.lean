import LambekBackend.Native.VecX86

/-! Known bytes in Intel operand order. The suffix starts with another opcode
so each check also pins the exact boundary of the instruction. -/
namespace LambekBackend.VecX86Tests
open LambekSpec

private def checks (i : VecX86Instr) (bs : List UInt8) : Bool :=
  decide (encodeVecX86 i = bs) &&
  decide (decodeVecX86 (bs ++ [0xc5,0xf8,0x77]) = some (i, [0xc5,0xf8,0x77]))

theorem cpuid : checks .cpuid [0x0f,0xa2] := by decide
theorem shlx32 : checks (.bmi2Shift .shlx .u32 .rax .r15 .r8) [0xc4,0xc2,0x39,0xf7,0xc7] := by decide
theorem shlx64 : checks (.bmi2Shift .shlx .u64 .r15 .rax .rcx) [0xc4,0x62,0xf1,0xf7,0xf8] := by decide
theorem sarx32 : checks (.bmi2Shift .sarx .u32 .r15 .rax .rcx) [0xc4,0x62,0x72,0xf7,0xf8] := by decide
theorem sarx64 : checks (.bmi2Shift .sarx .u64 .rax .r15 .r8) [0xc4,0xc2,0xba,0xf7,0xc7] := by decide
theorem shrx32 : checks (.bmi2Shift .shrx .u32 .rdi .r9 .r13) [0xc4,0xc2,0x13,0xf7,0xf9] := by decide
theorem shrx64 : checks (.bmi2Shift .shrx .u64 .rdi .r9 .r13) [0xc4,0xc2,0x93,0xf7,0xf9] := by decide

theorem loadSib8 :
    checks (.loadMemSib .u8 .r9 .r13 .r12 .two 0) [0x47,0x0f,0xb6,0x4c,0x65,0x00] := by decide
theorem loadSib16 :
    checks (.loadMemSib .u16 .rax .rbp .rcx .four 0xffffff80) [0x0f,0xb7,0x44,0x8d,0x80] := by decide
theorem loadSib32 :
    checks (.loadMemSib .u32 .r10 .rax .rsi .four 128) [0x44,0x8b,0x94,0xb0,0x80,0x00,0x00,0x00] := by decide
theorem loadSib64 :
    checks (.loadMemSib .u64 .r9 .r12 .r14 .eight 0xfffffff0) [0x4f,0x8b,0x4c,0xf4,0xf0] := by decide
theorem storeSib8 :
    checks (.storeMemSib .u8 .rax .rcx .one 0 .rsi) [0x40,0x88,0x34,0x08] := by decide
theorem storeSib16 :
    checks (.storeMemSib .u16 .r13 .r12 .two 0 .r9) [0x66,0x47,0x89,0x4c,0x65,0x00] := by decide
theorem storeSib32 :
    checks (.storeMemSib .u32 .rax .rsi .four 128 .r10) [0x44,0x89,0x94,0xb0,0x80,0x00,0x00,0x00] := by decide
theorem storeSib64 :
    checks (.storeMemSib .u64 .r12 .r14 .eight 0xfffffff0 .r9) [0x4f,0x89,0x4c,0xf4,0xf0] := by decide
theorem loadSibXmm :
    checks (.loadVecSib false .xmm13 .r12 .r14 .four 32) [0xc4,0x01,0x7a,0x6f,0x6c,0xb4,0x20] := by decide
theorem loadSibYmm :
    checks (.loadVecSib true .xmm13 .r12 .r14 .four 32) [0xc4,0x01,0x7e,0x6f,0x6c,0xb4,0x20] := by decide
theorem storeSibXmm :
    checks (.storeVecSib false .r12 .r14 .four 32 .xmm13) [0xc4,0x01,0x7a,0x7f,0x6c,0xb4,0x20] := by decide
theorem storeSibYmm :
    checks (.storeVecSib true .r12 .r14 .four 32 .xmm13) [0xc4,0x01,0x7e,0x7f,0x6c,0xb4,0x20] := by decide
theorem imulImm64 :
    checks (.imulImm64 .r9 .r10 0xffffff38) [0x4d,0x69,0xca,0x38,0xff,0xff,0xff] := by decide
theorem mul64NoPush :
    checks (.mul64NoPush .r9) [0x49,0xf7,0xe1] := by decide
theorem vpshufd128 :
    checks (.vpshufd128 .xmm15 .xmm8 0xe4) [0xc4,0x41,0x79,0x70,0xf8,0xe4] := by decide
theorem vpsrldq128 :
    checks (.vpsrldq128 .xmm15 .xmm8 8) [0xc4,0xc1,0x01,0x73,0xd8,0x08] := by decide
theorem vpaddb128 :
    checks (.vpadd128 .u8 .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x31,0xfc,0xf8] := by decide
theorem vpaddw128 :
    checks (.vpadd128 .u16 .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x31,0xfd,0xf8] := by decide
theorem vpaddd128 :
    checks (.vpadd128 .u32 .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x31,0xfe,0xf8] := by decide
theorem vpaddq128 :
    checks (.vpadd128 .u64 .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x31,0xd4,0xf8] := by decide
theorem vpinsrd :
    checks (.vpinsrd .xmm15 .xmm9 .r8 3) [0xc4,0x43,0x31,0x22,0xf8,0x03] := by decide
theorem vpinsrq :
    checks (.vpinsrq .xmm15 .xmm9 .r8 1) [0xc4,0x43,0xb1,0x22,0xf8,0x01] := by decide
theorem vmovqFromXmm :
    checks (.vmovqFromXmm .r8 .xmm15) [0xc4,0x41,0xf9,0x7e,0xf8] := by decide
theorem vmovqToXmm :
    checks (.vmovqToXmm .xmm15 .r8) [0xc4,0x41,0xf9,0x6e,0xf8] := by decide

theorem xor32Low :
    checks (.xor32 .rax) [0x31,0xc0] := by decide
theorem movImm32Low :
    checks (.movImm32 .rax 0xfedcba98) [0xb8,0x98,0xba,0xdc,0xfe] := by decide
theorem xor32High :
    checks (.xor32 .r9) [0x45,0x31,0xc9] := by decide
theorem movImm32High :
    checks (.movImm32 .r9 0xfedcba98) [0x41,0xb9,0x98,0xba,0xdc,0xfe] := by decide
theorem addImm64 :
    checks (.aluImm64 .add .r9 0x7f) [0x49,0x83,0xc1,0x7f] := by decide
theorem subImm64 :
    checks (.aluImm64 .sub .r9 0xffffff80) [0x49,0x83,0xe9,0x80] := by decide
theorem andImm64 :
    checks (.aluImm64 .and .r9 0x80) [0x49,0x81,0xe1,0x80,0x00,0x00,0x00] := by decide
theorem orImm64 :
    checks (.aluImm64 .or .r9 0xffffff7f) [0x49,0x81,0xc9,0x7f,0xff,0xff,0xff] := by decide
theorem xorImm64 :
    checks (.aluImm64 .xor .r9 0x80000000) [0x49,0x81,0xf1,0x00,0x00,0x00,0x80] := by decide
theorem andImm32 :
    checks (.andImm32 .r9 0xffffffff) [0x41,0x81,0xe1,0xff,0xff,0xff,0xff] := by decide
theorem shlImm :
    checks (.shiftImm .shl .u64 .r9 63) [0x49,0xc1,0xe1,0x3f] := by decide
theorem shrImm :
    checks (.shiftImm .shr .u32 .rcx 31) [0xc1,0xe9,0x1f] := by decide
theorem sarImm :
    checks (.shiftImm .sar .u64 .r9 7) [0x49,0xc1,0xf9,0x07] := by decide
theorem rolImm :
    checks (.shiftImm .rol .u32 .rcx 0) [0xc1,0xc1,0x00] := by decide
theorem rorImm :
    checks (.shiftImm .ror .u64 .r9 13) [0x49,0xc1,0xc9,0x0d] := by decide
theorem btImm :
    checks (.btImm .r9 63) [0x49,0x0f,0xba,0xe1,0x3f] := by decide
theorem testImm32 :
    checks (.testImm32 .r9 0x80000000) [0x41,0xf7,0xc1,0x00,0x00,0x00,0x80] := by decide
theorem pinsrd :
    checks (.pinsrd .xmm15 .r8 3) [0x66,0x45,0x0f,0x3a,0x22,0xf8,0x03] := by decide
theorem pinsrq :
    checks (.pinsrq .xmm15 .r8 1) [0x66,0x4d,0x0f,0x3a,0x22,0xf8,0x01] := by decide
theorem psrldq :
    checks (.psrldq .xmm15 8) [0x66,0x41,0x0f,0x73,0xdf,0x08] := by decide
theorem vpunpcklbw :
    checks (.vpunpcklbw .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x35,0x60,0xf8] := by decide
theorem vpunpckhbw :
    checks (.vpunpckhbw .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x35,0x68,0xf8] := by decide
theorem vpunpckldq :
    checks (.vpunpckldq .xmm15 .xmm9 .xmm8) [0xc4,0x41,0x35,0x62,0xf8] := by decide
theorem vpshufd :
    checks (.vpshufd .xmm15 .xmm8 0xe4) [0xc4,0x41,0x7d,0x70,0xf8,0xe4] := by decide
theorem vpsraImm16 :
    checks (.vpsraImm .u16 .xmm15 .xmm8 15) [0xc4,0xc1,0x05,0x71,0xe0,0x0f] := by decide
theorem vpsraImm32 :
    checks (.vpsraImm .u32 .xmm15 .xmm8 31) [0xc4,0xc1,0x05,0x72,0xe0,0x1f] := by decide
theorem vpsrlImm16 :
    checks (.vpsrlImm .u16 .xmm15 .xmm8 8) [0xc4,0xc1,0x05,0x71,0xd0,0x08] := by decide
theorem vpsrlImm32 :
    checks (.vpsrlImm .u32 .xmm15 .xmm8 8) [0xc4,0xc1,0x05,0x72,0xd0,0x08] := by decide
theorem vpsllImm16 :
    checks (.vpsllImm .u16 .xmm15 .xmm8 8) [0xc4,0xc1,0x05,0x71,0xf0,0x08] := by decide
theorem vpsllImm32 :
    checks (.vpsllImm .u32 .xmm15 .xmm8 8) [0xc4,0xc1,0x05,0x72,0xf0,0x08] := by decide
theorem vinserti128 :
    checks (.vinserti128 .xmm15 .xmm9 .xmm8 1) [0xc4,0x43,0x35,0x38,0xf8,0x01] := by decide
theorem vextracti128 :
    checks (.vextracti128 .xmm15 .xmm8 1) [0xc4,0x43,0x7d,0x39,0xc7,0x01] := by decide
theorem vpalignr :
    checks (.vpalignr .xmm15 .xmm9 .xmm8 7) [0xc4,0x43,0x35,0x0f,0xf8,0x07] := by decide
theorem maskHighBit :
    checks (.andImm32 .rdx 0x80000000) [0x81,0xe2,0,0,0,0x80] := by decide

theorem cmov32_eq_low :
    checks (.cmov .u32 .eq .rax .rbx) [0x0f,0x44,0xc3] := by decide
theorem cmov32_ne :
    checks (.cmov .u32 .ne .r8 .r15) [0x45,0x0f,0x45,0xc7] := by decide
theorem cmov32_overflow :
    checks (.cmov .u32 .overflow .r10 .r15) [0x45,0x0f,0x40,0xd7] := by decide
theorem cmov32_noOverflow :
    checks (.cmov .u32 .noOverflow .r10 .r15) [0x45,0x0f,0x41,0xd7] := by decide
theorem cmov32_lt :
    checks (.cmov .u32 .lt .r10 .r15) [0x45,0x0f,0x42,0xd7] := by decide
theorem cmov32_ge :
    checks (.cmov .u32 .ge .r10 .r15) [0x45,0x0f,0x43,0xd7] := by decide
theorem cmov32_le :
    checks (.cmov .u32 .le .r10 .r15) [0x45,0x0f,0x46,0xd7] := by decide
theorem cmov32_gt :
    checks (.cmov .u32 .gt .r10 .r15) [0x45,0x0f,0x47,0xd7] := by decide
theorem cmov32_sign :
    checks (.cmov .u32 .sign .r10 .r15) [0x45,0x0f,0x48,0xd7] := by decide
theorem cmov32_noSign :
    checks (.cmov .u32 .noSign .r10 .r15) [0x45,0x0f,0x49,0xd7] := by decide
theorem cmov32_slt :
    checks (.cmov .u32 .slt .r10 .r15) [0x45,0x0f,0x4c,0xd7] := by decide
theorem cmov32_sge :
    checks (.cmov .u32 .sge .r10 .r15) [0x45,0x0f,0x4d,0xd7] := by decide
theorem cmov32_sle :
    checks (.cmov .u32 .sle .r10 .r15) [0x45,0x0f,0x4e,0xd7] := by decide
theorem cmov32_sgt :
    checks (.cmov .u32 .sgt .r10 .r15) [0x45,0x0f,0x4f,0xd7] := by decide
theorem cmov64_lt_low :
    checks (.cmov .u64 .lt .rax .rcx) [0x48,0x0f,0x42,0xc1] := by decide
theorem cmov64_overflow :
    checks (.cmov .u64 .overflow .r9 .r14) [0x4d,0x0f,0x40,0xce] := by decide
theorem cmov64_noOverflow :
    checks (.cmov .u64 .noOverflow .r9 .r14) [0x4d,0x0f,0x41,0xce] := by decide
theorem cmov64_lt :
    checks (.cmov .u64 .lt .r9 .r14) [0x4d,0x0f,0x42,0xce] := by decide
theorem cmov64_ge :
    checks (.cmov .u64 .ge .r9 .r14) [0x4d,0x0f,0x43,0xce] := by decide
theorem cmov64_eq :
    checks (.cmov .u64 .eq .r9 .r14) [0x4d,0x0f,0x44,0xce] := by decide
theorem cmov64_ne :
    checks (.cmov .u64 .ne .r9 .r14) [0x4d,0x0f,0x45,0xce] := by decide
theorem cmov64_le :
    checks (.cmov .u64 .le .r9 .r14) [0x4d,0x0f,0x46,0xce] := by decide
theorem cmov64_gt :
    checks (.cmov .u64 .gt .r9 .r14) [0x4d,0x0f,0x47,0xce] := by decide
theorem cmov64_sign :
    checks (.cmov .u64 .sign .r9 .r14) [0x4d,0x0f,0x48,0xce] := by decide
theorem cmov64_noSign :
    checks (.cmov .u64 .noSign .r9 .r14) [0x4d,0x0f,0x49,0xce] := by decide
theorem cmov64_slt :
    checks (.cmov .u64 .slt .r9 .r14) [0x4d,0x0f,0x4c,0xce] := by decide
theorem cmov64_sge :
    checks (.cmov .u64 .sge .r9 .r14) [0x4d,0x0f,0x4d,0xce] := by decide
theorem cmov64_sle :
    checks (.cmov .u64 .sle .r9 .r14) [0x4d,0x0f,0x4e,0xce] := by decide
theorem cmov64_sgt :
    checks (.cmov .u64 .sgt .r9 .r14) [0x4d,0x0f,0x4f,0xce] := by decide

-- REX.R alone, plus independent checks of B and the form without REX.
theorem padd8_low :
    checks (.padd .u8 .xmm1 .xmm0) [0x66,0x0f,0xfc,0xc8] := by decide
theorem pxor_highSrc :
    checks (.pxor .xmm2 .xmm9) [0x66,0x41,0x0f,0xef,0xd1] := by decide
theorem padd8 :
    checks (.padd .u8 .xmm11 .xmm6) [0x66,0x44,0x0f,0xfc,0xde] := by decide
theorem padd16 :
    checks (.padd .u16 .xmm11 .xmm6) [0x66,0x44,0x0f,0xfd,0xde] := by decide
theorem padd32 :
    checks (.padd .u32 .xmm11 .xmm6) [0x66,0x44,0x0f,0xfe,0xde] := by decide
theorem padd64 :
    checks (.padd .u64 .xmm11 .xmm6) [0x66,0x44,0x0f,0xd4,0xde] := by decide
theorem psub8 :
    checks (.psub .u8 .xmm11 .xmm6) [0x66,0x44,0x0f,0xf8,0xde] := by decide
theorem psub16 :
    checks (.psub .u16 .xmm11 .xmm6) [0x66,0x44,0x0f,0xf9,0xde] := by decide
theorem psub32 :
    checks (.psub .u32 .xmm11 .xmm6) [0x66,0x44,0x0f,0xfa,0xde] := by decide
theorem psub64 :
    checks (.psub .u64 .xmm11 .xmm6) [0x66,0x44,0x0f,0xfb,0xde] := by decide
theorem pmullw :
    checks (.pmullw .xmm11 .xmm6) [0x66,0x44,0x0f,0xd5,0xde] := by decide
theorem pmulhuw :
    checks (.pmulhuw .xmm11 .xmm6) [0x66,0x44,0x0f,0xe4,0xde] := by decide
theorem pmulhw :
    checks (.pmulhw .xmm11 .xmm6) [0x66,0x44,0x0f,0xe5,0xde] := by decide
theorem pmaddwd :
    checks (.pmaddwd .xmm11 .xmm6) [0x66,0x44,0x0f,0xf5,0xde] := by decide
theorem paddusb :
    checks (.paddusb .xmm11 .xmm6) [0x66,0x44,0x0f,0xdc,0xde] := by decide
theorem paddusw :
    checks (.paddusw .xmm11 .xmm6) [0x66,0x44,0x0f,0xdd,0xde] := by decide
theorem psubusb :
    checks (.psubusb .xmm11 .xmm6) [0x66,0x44,0x0f,0xd8,0xde] := by decide
theorem psubusw :
    checks (.psubusw .xmm11 .xmm6) [0x66,0x44,0x0f,0xd9,0xde] := by decide
theorem paddsb :
    checks (.paddsb .xmm11 .xmm6) [0x66,0x44,0x0f,0xec,0xde] := by decide
theorem paddsw :
    checks (.paddsw .xmm11 .xmm6) [0x66,0x44,0x0f,0xed,0xde] := by decide
theorem psubsb :
    checks (.psubsb .xmm11 .xmm6) [0x66,0x44,0x0f,0xe8,0xde] := by decide
theorem psubsw :
    checks (.psubsw .xmm11 .xmm6) [0x66,0x44,0x0f,0xe9,0xde] := by decide
theorem pand :
    checks (.pand .xmm11 .xmm6) [0x66,0x44,0x0f,0xdb,0xde] := by decide
theorem pandn :
    checks (.pandn .xmm11 .xmm6) [0x66,0x44,0x0f,0xdf,0xde] := by decide
theorem por :
    checks (.por .xmm11 .xmm6) [0x66,0x44,0x0f,0xeb,0xde] := by decide
theorem pxor :
    checks (.pxor .xmm11 .xmm6) [0x66,0x44,0x0f,0xef,0xde] := by decide
theorem pcmpeq8 :
    checks (.pcmpeq .u8 .xmm11 .xmm6) [0x66,0x44,0x0f,0x74,0xde] := by decide
theorem pcmpeq16 :
    checks (.pcmpeq .u16 .xmm11 .xmm6) [0x66,0x44,0x0f,0x75,0xde] := by decide
theorem pcmpeq32 :
    checks (.pcmpeq .u32 .xmm11 .xmm6) [0x66,0x44,0x0f,0x76,0xde] := by decide
theorem pcmpgt8 :
    checks (.pcmpgt .u8 .xmm11 .xmm6) [0x66,0x44,0x0f,0x64,0xde] := by decide
theorem pcmpgt16 :
    checks (.pcmpgt .u16 .xmm11 .xmm6) [0x66,0x44,0x0f,0x65,0xde] := by decide
theorem pcmpgt32 :
    checks (.pcmpgt .u32 .xmm11 .xmm6) [0x66,0x44,0x0f,0x66,0xde] := by decide
theorem pminub :
    checks (.pminub .xmm11 .xmm6) [0x66,0x44,0x0f,0xda,0xde] := by decide
theorem pmaxub :
    checks (.pmaxub .xmm11 .xmm6) [0x66,0x44,0x0f,0xde,0xde] := by decide
theorem pminsw :
    checks (.pminsw .xmm11 .xmm6) [0x66,0x44,0x0f,0xea,0xde] := by decide
theorem pmaxsw :
    checks (.pmaxsw .xmm11 .xmm6) [0x66,0x44,0x0f,0xee,0xde] := by decide
theorem psadbw :
    checks (.psadbw .xmm11 .xmm6) [0x66,0x44,0x0f,0xf6,0xde] := by decide
theorem punpcklbw :
    checks (.punpcklbw .xmm11 .xmm6) [0x66,0x44,0x0f,0x60,0xde] := by decide
theorem punpckhbw :
    checks (.punpckhbw .xmm11 .xmm6) [0x66,0x44,0x0f,0x68,0xde] := by decide
theorem punpcklwd :
    checks (.punpcklwd .xmm11 .xmm6) [0x66,0x44,0x0f,0x61,0xde] := by decide
theorem punpckhwd :
    checks (.punpckhwd .xmm11 .xmm6) [0x66,0x44,0x0f,0x69,0xde] := by decide
theorem punpckldq :
    checks (.punpckldq .xmm11 .xmm6) [0x66,0x44,0x0f,0x62,0xde] := by decide
theorem punpckhdq :
    checks (.punpckhdq .xmm11 .xmm6) [0x66,0x44,0x0f,0x6a,0xde] := by decide
theorem packuswb :
    checks (.packuswb .xmm11 .xmm6) [0x66,0x44,0x0f,0x67,0xde] := by decide
theorem packsswb :
    checks (.packsswb .xmm11 .xmm6) [0x66,0x44,0x0f,0x63,0xde] := by decide
theorem packssdw :
    checks (.packssdw .xmm11 .xmm6) [0x66,0x44,0x0f,0x6b,0xde] := by decide

theorem psllImm16 :
    checks (.psllImm .u16 .xmm12 0xff) [0x66,0x41,0x0f,0x71,0xf4,0xff] := by decide
theorem psllImm32 :
    checks (.psllImm .u32 .xmm12 0xff) [0x66,0x41,0x0f,0x72,0xf4,0xff] := by decide
theorem psllImm64 :
    checks (.psllImm .u64 .xmm12 0xff) [0x66,0x41,0x0f,0x73,0xf4,0xff] := by decide
theorem psrlImm16 :
    checks (.psrlImm .u16 .xmm12 0xff) [0x66,0x41,0x0f,0x71,0xd4,0xff] := by decide
theorem psrlImm32 :
    checks (.psrlImm .u32 .xmm12 0xff) [0x66,0x41,0x0f,0x72,0xd4,0xff] := by decide
theorem psrlImm64 :
    checks (.psrlImm .u64 .xmm12 0xff) [0x66,0x41,0x0f,0x73,0xd4,0xff] := by decide
theorem psraImm16 :
    checks (.psraImm .u16 .xmm12 0xff) [0x66,0x41,0x0f,0x71,0xe4,0xff] := by decide
theorem psraImm32 :
    checks (.psraImm .u32 .xmm12 0xff) [0x66,0x41,0x0f,0x72,0xe4,0xff] := by decide
theorem pshufd :
    checks (.pshufd .xmm15 .xmm8 0x1b) [0x66,0x45,0x0f,0x70,0xf8,0x1b] := by decide
theorem movqToXmm :
    checks (.movqToXmm .xmm8 .rsi) [0x66,0x4c,0x0f,0x6e,0xc6] := by decide
theorem movqFromXmm :
    checks (.movqFromXmm .r13 .xmm2) [0x66,0x49,0x0f,0x7e,0xd5] := by decide
theorem pmovmskb :
    checks (.pmovmskb .r12 .xmm9) [0x66,0x45,0x0f,0xd7,0xe1] := by decide
theorem pshufb :
    checks (.pshufb .xmm12 .xmm9) [0x66,0x45,0x0f,0x38,0x00,0xe1] := by decide
theorem pmulld :
    checks (.pmulld .xmm12 .xmm9) [0x66,0x45,0x0f,0x38,0x40,0xe1] := by decide
theorem pcmpeqq :
    checks (.pcmpeqq .xmm12 .xmm9) [0x66,0x45,0x0f,0x38,0x29,0xe1] := by decide
theorem palignr :
    checks (.palignr .xmm12 .xmm9 0) [0x66,0x45,0x0f,0x3a,0x0f,0xe1,0x00] := by decide
theorem pclmulqdq :
    checks (.pclmulqdq .xmm12 .xmm9 0x11) [0x66,0x45,0x0f,0x3a,0x44,0xe1,0x11] := by decide

-- VEX.R/X/B, complemented source and map selection.
theorem vpadd8 :
    checks (.vpadd .u8 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xfc,0xef] := by decide
theorem vpadd16 :
    checks (.vpadd .u16 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xfd,0xef] := by decide
theorem vpadd32 :
    checks (.vpadd .u32 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xfe,0xef] := by decide
theorem vpadd64 :
    checks (.vpadd .u64 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xd4,0xef] := by decide
theorem vpsub8 :
    checks (.vpsub .u8 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xf8,0xef] := by decide
theorem vpsub16 :
    checks (.vpsub .u16 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xf9,0xef] := by decide
theorem vpsub32 :
    checks (.vpsub .u32 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xfa,0xef] := by decide
theorem vpsub64 :
    checks (.vpsub .u64 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xfb,0xef] := by decide
theorem vpand :
    checks (.vpand .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xdb,0xef] := by decide
theorem vpandn :
    checks (.vpandn .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xdf,0xef] := by decide
theorem vpor :
    checks (.vpor .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xeb,0xef] := by decide
theorem vpxor :
    checks (.vpxor .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xef,0xef] := by decide
theorem vpcmpeq8 :
    checks (.vpcmpeq .u8 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0x74,0xef] := by decide
theorem vpcmpeq16 :
    checks (.vpcmpeq .u16 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0x75,0xef] := by decide
theorem vpcmpeq32 :
    checks (.vpcmpeq .u32 .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0x76,0xef] := by decide
theorem vpmaddwd :
    checks (.vpmaddwd .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xf5,0xef] := by decide
theorem vpsubusw :
    checks (.vpsubusw .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xd9,0xef] := by decide
theorem vpaddusw :
    checks (.vpaddusw .xmm13 .xmm10 .xmm15) [0xc4,0x41,0x2d,0xdd,0xef] := by decide
theorem vpcmpeq64 :
    checks (.vpcmpeq .u64 .xmm13 .xmm10 .xmm15) [0xc4,0x42,0x2d,0x29,0xef] := by decide
theorem vpshufb :
    checks (.vpshufb .xmm6 .xmm15 .xmm1) [0xc4,0xe2,0x05,0x00,0xf1] := by decide
theorem vpmovmskb :
    checks (.vpmovmskb .r11 .xmm8) [0xc4,0x41,0x7d,0xd7,0xd8] := by decide
theorem vpbroadcastb :
    checks (.vpbroadcastb .xmm8 .xmm5) [0xc4,0x62,0x7d,0x78,0xc5] := by decide
theorem vpbroadcastw :
    checks (.vpbroadcastw .xmm8 .xmm5) [0xc4,0x62,0x7d,0x79,0xc5] := by decide
theorem vpbroadcastd :
    checks (.vpbroadcastd .xmm8 .xmm5) [0xc4,0x62,0x7d,0x58,0xc5] := by decide
theorem vpbroadcastq :
    checks (.vpbroadcastq .xmm8 .xmm5) [0xc4,0x62,0x7d,0x59,0xc5] := by decide
theorem vperm2i128 :
    checks (.vperm2i128 .xmm0 .xmm8 .xmm11 0x31) [0xc4,0xc3,0x3d,0x46,0xc3,0x31] := by decide
theorem vpclmulqdq :
    checks (.vpclmulqdq .xmm14 .xmm0 .xmm3 0xa5) [0xc4,0x63,0x7d,0x44,0xf3,0xa5] := by decide
theorem vzeroupper :
    checks .vzeroupper [0xc5,0xf8,0x77] := by decide

-- Reject aliases, reserved fields, memory addressing and incomplete tails.
theorem reject_xorDifferent : decodeVecX86 [0x31,0xc1] = none := by decide
theorem reject_movabs : decodeVecX86 [0x48,0xb8,0,0,0,0] = none := by decide
theorem reject_truncatedMov : decodeVecX86 [0xb8,0,0,0] = none := by decide
theorem reject_long127 : decodeVecX86 [0x48,0x81,0xc0,127,0,0,0] = none := by decide
theorem reject_longNeg128 : decodeVecX86 [0x48,0x81,0xe8,128,255,255,255] = none := by decide
theorem reject_shift32 : decodeVecX86 [0xc1,0xe0,32] = none := by decide
theorem reject_shift64 : decodeVecX86 [0x48,0xc1,0xe0,64] = none := by decide
theorem reject_shift16 : decodeVecX86 [0x66,0xc1,0xe0,3] = none := by decide
theorem reject_bt64 : decodeVecX86 [0x48,0x0f,0xba,0xe0,64] = none := by decide
theorem reject_vpsraDigit : decodeVecX86 [0xc4,0x41,5,0x71,0xe0,15] = none := by decide
theorem reject_vpshufdSource : decodeVecX86 [0xc4,0x41,0x75,0x70,0xf8,0] = none := by decide
theorem reject_vextractSource : decodeVecX86 [0xc4,0x43,0x75,0x39,0xc7,1] = none := by decide
theorem reject_redundantRex : decodeVecX86 [0x40,0x0f,0x44,0xc0] = none := by decide
theorem reject_unsupportedCondition : decodeVecX86 [0x0f,0x4a,0xc0] = none := by decide
theorem reject_unusedIndex : decodeVecX86 [0x66,0x42,0x0f,0xfc,0xc0] = none := by decide
theorem reject_unusedWide : decodeVecX86 [0x66,0x48,0x0f,0xfc,0xc0] = none := by decide
theorem reject_memoryOperand : decodeVecX86 [0x66,0x0f,0xfc,0x00] = none := by decide
theorem reject_extendedDigit : decodeVecX86 [0x66,0x44,0x0f,0x71,0xf0,1] = none := by decide
theorem reject_arithmeticQword : decodeVecX86 [0x66,0x0f,0x73,0xe0,1] = none := by decide
theorem reject_missingPclmulImm : decodeVecX86 [0x66,0x0f,0x3a,0x44,0xc0] = none := by decide
theorem reject_vexIndex : decodeVecX86 [0xc4,0xa1,0x7d,0xfc,0xc0] = none := by decide
theorem reject_vexWide : decodeVecX86 [0xc4,0xe1,0xfd,0xfc,0xc0] = none := by decide
theorem reject_vexShort : decodeVecX86 [0xc4,0xe1,0x79,0xf8,0xc0] = none := by decide
theorem reject_noIndex : decodeVecX86 [0x48,0x8b,4,0x20] = none := by decide
theorem reject_noBase : decodeVecX86 [0x48,0x8b,4,0x0d,0,0,0,0] = none := by decide
theorem reject_longDisp : decodeVecX86 [0x48,0x8b,0x84,8,127,0,0,0] = none := by decide
theorem reject_highByte : decodeVecX86 [0x88,0x34,8] = none := by decide
theorem reject_bareRex : decodeVecX86 [0x40,0x88,4,8] = none := by decide
theorem reject_shortImul : decodeVecX86 [0x4d,0x69,0xca,0,0,0] = none := by decide
theorem reject_vmoviSource : decodeVecX86 [0xc4,0x41,0xf1,0x6e,0xf8] = none := by decide
theorem reject_vecNoIndex : decodeVecX86 [0xc4,0xe1,0x7e,0x6f,4,0x20] = none := by decide
theorem reject_vexPrefix : decodeVecX86 [0xc4,0xe1,0x7e,0xfc,0xc0] = none := by decide
theorem reject_broadcastSource : decodeVecX86 [0xc4,0xe2,0x75,0x78,0xc0] = none := by decide
theorem reject_maskSource : decodeVecX86 [0xc4,0xe1,0x75,0xd7,0xc0] = none := by decide
theorem reject_missingPermImm : decodeVecX86 [0xc4,0xe3,0x7d,0x46,0xc0] = none := by decide
theorem reject_shortVzeroupper : decodeVecX86 [0xc5,0xf8] = none := by decide

end LambekBackend.VecX86Tests
