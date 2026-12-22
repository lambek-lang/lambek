import LambekBackend.Native.VecAArch64

/-! Known AArch64 words in architectural operand order, cross-checked with
LLVM with NEON, AES and DotProd enabled. The memory operands in the
scaled forms count 16-byte units. Widening sizes refer to the source. -/
namespace LambekBackend.VecAArch64Tests

private def Checks (i : VecA64Instr) (w : UInt32) : Prop :=
  encodeVecA64 i = w ∧ decodeVecA64 w = some i

private theorem check {i : VecA64Instr} {w : UInt32} (h : encodeVecA64 i = w) : Checks i w :=
  ⟨h, h ▸ decodeVecA64_encodeVecA64 i⟩

-- Scaled register offsets keep S=1 even for byte accesses (LSL #0).
theorem ldrScaled_b8 :
    Checks (.ldrRegScaled .b8 (.reg .x0) (.reg .x1) (.reg .x2)) 0x38627820 := check rfl
theorem strScaled_b8 :
    Checks (.strRegScaled .b8 (.reg .x0) (.reg .x1) (.reg .x2)) 0x38227820 := check rfl
theorem ldrScaled_h16 :
    Checks (.ldrRegScaled .h16 (.reg .x0) (.reg .x1) (.reg .x2)) 0x78627820 := check rfl
theorem strScaled_h16 :
    Checks (.strRegScaled .h16 (.reg .x0) (.reg .x1) (.reg .x2)) 0x78227820 := check rfl
theorem ldrScaled_w32 :
    Checks (.ldrRegScaled .w32 (.reg .x0) (.reg .x1) (.reg .x2)) 0xb8627820 := check rfl
theorem strScaled_w32 :
    Checks (.strRegScaled .w32 (.reg .x0) (.reg .x1) (.reg .x2)) 0xb8227820 := check rfl
theorem ldrScaled_x64 :
    Checks (.ldrRegScaled .x64 (.reg .x0) (.reg .x1) (.reg .x2)) 0xf8627820 := check rfl
theorem strScaled_x64 :
    Checks (.strRegScaled .x64 (.reg .x0) (.reg .x1) (.reg .x2)) 0xf8227820 := check rfl
theorem ldrQScaled : Checks (.ldrQRegScaled .v0 (.reg .x1) .x2) 0x3ce27820 := check rfl
theorem strQScaled : Checks (.strQRegScaled .v31 .sp .x29) 0x3cbd7bff := check rfl
theorem tstLow : Checks (.tstImm .x3 0x1007) 0xf2401c7f := check rfl
theorem tstRepeated : Checks (.tstImm .x7 0x227) 0xf2089cff := check rfl
theorem tstHigh : Checks (.tstImm .x2 0x1040) 0xf241005f := check rfl

theorem masks :
    VecA64.tstMask? .x3 255 = some (.tstImm .x3 0x1007) ∧
    VecA64.tstMask? .x7 0xff00ff00ff00ff00 = some (.tstImm .x7 0x227) ∧
    VecA64.tstMask? .x2 (2^63) = some (.tstImm .x2 0x1040) ∧
    VecA64.tstMask? .x2 0 = none ∧ VecA64.tstMask? .x2 (2^64-1) = none ∧
    VecA64.tstMask? .x2 5 = none := by decide

theorem reject_reservedLogical : decodeVecA64 0xf27ffc1f = none := rfl
theorem reject_redundantRotation : decodeVecA64 0xf2189cff = none := rfl
theorem reject_badScaleOption : decodeVecA64 0xf8625820 = none := rfl

-- Exercise V5's exact masks on the new byte streams. VecA64.zeroLSE proves
-- the fixed-field exclusion for every operand of every constructor.
private def noLSEWords : List UInt8 → Bool
  | [] => true
  | a::b::c::d::rest =>
    let w := LambekSpec.decodeBytesNat [a,b,c,d]
    w &&& 0x3f200c00 != 0x38200000 && w &&& 0x3fa07c00 != 0x08a07c00 &&
      w &&& 0xbfa07c00 != 0x08207c00 && noLSEWords rest
  | _ => false

theorem scaled_noLSE :
    noLSEWords (encodeVecA64Bytes (.ldrRegScaled .b8 (.reg .x0) .sp (.reg .x30)) ++
      encodeVecA64Bytes (.strRegScaled .x64 .xzr .sp (.reg .x15)) ++
      encodeVecA64Bytes (.ldrQRegScaled .v31 .sp .x30) ++
      encodeVecA64Bytes (.strQRegScaled .v0 (.reg .x1) .x2) ++
      encodeVecA64Bytes (.tstImm .x3 0x1007)) := by decide

-- TBZ and TBNZ displacements count words, pair offsets count Q registers.
theorem ldrsw_low : Checks (.ldrswReg .x0 (.reg .x1) .x2) 0xb8a27820 := check rfl
theorem ldrsw_sp : Checks (.ldrswReg .x30 .sp .x29) 0xb8bd7bfe := check rfl
theorem tbz_min : Checks (.tbz false 0 .x0 (-8192)) 0x36040000 := check rfl
theorem tbnz_max : Checks (.tbz true 31 .x30 8191) 0x37fbfffe := check rfl
theorem tbz_high : Checks (.tbz false 32 .x9 (-1)) 0xb607ffe9 := check rfl
theorem tbnz_high : Checks (.tbz true 63 .x30 0) 0xb7f8001e := check rfl
theorem ldpQ_min : Checks (.ldpQ .v0 .v1 .sp (-64)) 0xad6007e0 := check rfl
theorem ldpQ_max : Checks (.ldpQ .v31 .v30 (.reg .x29) 63) 0xad5ffbbf := check rfl
theorem stpQ_min : Checks (.stpQ .v31 .v30 .sp (-64)) 0xad207bff := check rfl
theorem stpQ_max : Checks (.stpQ .v0 .v1 (.reg .x2) 63) 0xad1f8440 := check rfl

theorem csel32_eq : Checks (.csel .w32 .eq (.reg .x0) (.reg .x1) (.reg .x30)) 0x1a9e0020 := check rfl
theorem csel64_ne : Checks (.csel .w64 .ne (.reg .x2) (.reg .x3) (.reg .x29)) 0x9a9d1062 := check rfl
theorem csel32_cs : Checks (.csel .w32 .cs (.reg .x4) (.reg .x5) (.reg .x28)) 0x1a9c20a4 := check rfl
theorem csel64_cc : Checks (.csel .w64 .cc (.reg .x6) (.reg .x7) (.reg .x27)) 0x9a9b30e6 := check rfl
theorem csel32_mi : Checks (.csel .w32 .mi (.reg .x8) (.reg .x9) (.reg .x26)) 0x1a9a4128 := check rfl
theorem csel64_pl : Checks (.csel .w64 .pl (.reg .x10) (.reg .x11) (.reg .x25)) 0x9a99516a := check rfl
theorem csel32_vs : Checks (.csel .w32 .vs (.reg .x12) (.reg .x13) (.reg .x24)) 0x1a9861ac := check rfl
theorem csel64_vc : Checks (.csel .w64 .vc (.reg .x14) (.reg .x15) (.reg .x23)) 0x9a9771ee := check rfl
theorem csel32_hi : Checks (.csel .w32 .hi (.reg .x16) (.reg .x17) (.reg .x22)) 0x1a968230 := check rfl
theorem csel64_ls : Checks (.csel .w64 .ls (.reg .x18) (.reg .x19) (.reg .x21)) 0x9a959272 := check rfl
theorem csel32_ge : Checks (.csel .w32 .ge (.reg .x20) (.reg .x21) (.reg .x20)) 0x1a94a2b4 := check rfl
theorem csel64_lt : Checks (.csel .w64 .lt (.reg .x22) (.reg .x23) (.reg .x19)) 0x9a93b2f6 := check rfl
theorem csel32_gt : Checks (.csel .w32 .gt (.reg .x24) (.reg .x25) (.reg .x18)) 0x1a92c338 := check rfl
theorem csel64_le : Checks (.csel .w64 .le (.reg .x26) (.reg .x27) (.reg .x17)) 0x9a91d37a := check rfl
theorem csel32_al : Checks (.csel .w32 .al (.reg .x28) (.reg .x29) (.reg .x16)) 0x1a90e3bc := check rfl
theorem csel64_nv : Checks (.csel .w64 .nv (.reg .x30) .xzr (.reg .x15)) 0x9a8ff3fe := check rfl

theorem ldrQImm_low : Checks (.ldrQImm .v0 (.reg .x0) 0) 0x3dc00000 := check rfl
theorem ldurQ_low : Checks (.ldurQ .v0 (.reg .x0) (-256)) 0x3cd00000 := check rfl
theorem ldrQReg_low : Checks (.ldrQReg .v0 (.reg .x1) .x2) 0x3ce26820 := check rfl
theorem strQImm_low : Checks (.strQImm .v0 (.reg .x0) 0) 0x3d800000 := check rfl
theorem sturQ_low : Checks (.sturQ .v0 (.reg .x0) (-256)) 0x3c900000 := check rfl
theorem strQReg_low : Checks (.strQReg .v0 (.reg .x1) .x2) 0x3ca26820 := check rfl

theorem and_low : Checks (.and .v0 .v1 .v2) 0x4e221c20 := check rfl
theorem bic_low : Checks (.bic .v0 .v1 .v2) 0x4e621c20 := check rfl
theorem orr_low : Checks (.orr .v0 .v1 .v2) 0x4ea21c20 := check rfl
theorem eor_low : Checks (.eor .v0 .v1 .v2) 0x6e221c20 := check rfl
theorem bsl_low : Checks (.bsl .v0 .v1 .v2) 0x6e621c20 := check rfl
theorem movVec_low : Checks (.movVec .v0 .v1) 0x4ea11c20 := check rfl
theorem cnt_low : Checks (.cnt .v0 .v1) 0x4e205820 := check rfl
theorem tbl1_low : Checks (.tbl1 .v0 .v1 .v2) 0x4e020020 := check rfl
theorem ext_low_0 : Checks (.ext .v0 .v1 .v2 0) 0x6e020020 := check rfl
theorem pmull_low : Checks (.pmull .v0 .v1 .v2) 0x0ee2e020 := check rfl
theorem pmull2_low : Checks (.pmull2 .v0 .v1 .v2) 0x4ee2e020 := check rfl

theorem udot_zero : Checks (.udot .v0 .v0 .v0) 0x6e809400 := check rfl
theorem sdot_zero : Checks (.sdot .v0 .v0 .v0) 0x4e809400 := check rfl
theorem udot_fields : Checks (.udot .v31 .v13 .v25) 0x6e9995bf := check rfl
theorem sdot_fields : Checks (.sdot .v5 .v30 .v1) 0x4e8197c5 := check rfl
theorem udot_high : Checks (.udot .v31 .v31 .v31) 0x6e9f97ff := check rfl
theorem sdot_high : Checks (.sdot .v31 .v31 .v31) 0x4e9f97ff := check rfl
theorem dot_reject_short : decodeVecA64 0x2e809400 = none := rfl
theorem dot_reject_size : decodeVecA64 0x4ec09400 = none := rfl
theorem dot_bytes :
    decodeVecA64Bytes [0xbf,0x95,0x99,0x6e,0xaa] = some (.udot .v31 .v13 .v25,[0xaa]) := rfl
theorem dot_noLSE :
    noLSEWords (encodeVecA64Bytes (.udot .v31 .v13 .v25) ++
      encodeVecA64Bytes (.sdot .v5 .v30 .v1)) := by decide

theorem dupGpr_b_low : Checks (.dupGpr .b .v0 (.reg .x0)) 0x4e010c00 := check rfl
theorem insGpr_b_low_0 : Checks (.insGpr .b .v0 0 (.reg .x0)) 0x4e011c00 := check rfl
theorem umov_b_low_0 : Checks (.umov .b .x0 .v1 0) 0x0e013c20 := check rfl
theorem shl_b_low_0 : Checks (.shlImm .b .v0 .v1 0) 0x4f085420 := check rfl
theorem ushr_b_low_1 : Checks (.ushrImm .b .v0 .v1 1) 0x6f0f0420 := check rfl
theorem sshr_b_low_1 : Checks (.sshrImm .b .v0 .v1 1) 0x4f0f0420 := check rfl
theorem add_b_low : Checks (.add .b .v0 .v1 .v2) 0x4e228420 := check rfl
theorem sqadd_b_low : Checks (.sqadd .b .v0 .v1 .v2) 0x4e220c20 := check rfl
theorem cmgt_b_low : Checks (.cmgt .b .v0 .v1 .v2) 0x4e223420 := check rfl
theorem mul_b_low : Checks (.mul .b .v0 .v1 .v2) 0x4e229c20 := check rfl
theorem smin_b_low : Checks (.smin .b .v0 .v1 .v2) 0x4e226c20 := check rfl
theorem umull_b_low : Checks (.umull .b .v0 .v1 .v2) 0x2e22c020 := check rfl
theorem smull2_b_low : Checks (.smull2 .b .v0 .v1 .v2) 0x4e22c020 := check rfl
theorem sxtl_b_low : Checks (.sxtl .b .v0 .v1) 0x0f08a420 := check rfl
theorem xtn2_b_low : Checks (.xtn2 .b .v0 .v1) 0x4e212820 := check rfl
theorem sqxtn_b_low : Checks (.sqxtn .b .v0 .v1) 0x0e214820 := check rfl
theorem saddlp_b_low : Checks (.saddlp .b .v0 .v1) 0x4e202820 := check rfl

theorem dupGpr_h_low : Checks (.dupGpr .h .v0 (.reg .x0)) 0x4e020c00 := check rfl
theorem insGpr_h_low_0 : Checks (.insGpr .h .v0 0 (.reg .x0)) 0x4e021c00 := check rfl
theorem umov_h_low_0 : Checks (.umov .h .x0 .v1 0) 0x0e023c20 := check rfl
theorem shl_h_low_0 : Checks (.shlImm .h .v0 .v1 0) 0x4f105420 := check rfl
theorem ushr_h_low_1 : Checks (.ushrImm .h .v0 .v1 1) 0x6f1f0420 := check rfl
theorem sshr_h_low_1 : Checks (.sshrImm .h .v0 .v1 1) 0x4f1f0420 := check rfl
theorem sub_h_low : Checks (.sub .h .v0 .v1 .v2) 0x6e628420 := check rfl
theorem sqsub_h_low : Checks (.sqsub .h .v0 .v1 .v2) 0x4e622c20 := check rfl
theorem addp_h_low : Checks (.addp .h .v0 .v1 .v2) 0x4e62bc20 := check rfl
theorem umin_h_low : Checks (.umin .h .v0 .v1 .v2) 0x6e626c20 := check rfl
theorem smax_h_low : Checks (.smax .h .v0 .v1 .v2) 0x4e626420 := check rfl
theorem umull2_h_low : Checks (.umull2 .h .v0 .v1 .v2) 0x6e62c020 := check rfl
theorem uxtl_h_low : Checks (.uxtl .h .v0 .v1) 0x2f10a420 := check rfl
theorem sxtl2_h_low : Checks (.sxtl2 .h .v0 .v1) 0x4f10a420 := check rfl
theorem uqxtn_h_low : Checks (.uqxtn .h .v0 .v1) 0x2e614820 := check rfl
theorem sqxtn2_h_low : Checks (.sqxtn2 .h .v0 .v1) 0x4e614820 := check rfl
theorem addv_h_low : Checks (.addv .h .v0 .v1) 0x4e71b820 := check rfl

theorem dupGpr_s_low : Checks (.dupGpr .s .v0 (.reg .x0)) 0x4e040c00 := check rfl
theorem insGpr_s_low_0 : Checks (.insGpr .s .v0 0 (.reg .x0)) 0x4e041c00 := check rfl
theorem umov_s_low_0 : Checks (.umov .s .x0 .v1 0) 0x0e043c20 := check rfl
theorem shl_s_low_0 : Checks (.shlImm .s .v0 .v1 0) 0x4f205420 := check rfl
theorem ushr_s_low_1 : Checks (.ushrImm .s .v0 .v1 1) 0x6f3f0420 := check rfl
theorem sshr_s_low_1 : Checks (.sshrImm .s .v0 .v1 1) 0x4f3f0420 := check rfl
theorem uqadd_s_low : Checks (.uqadd .s .v0 .v1 .v2) 0x6ea20c20 := check rfl
theorem cmeq_s_low : Checks (.cmeq .s .v0 .v1 .v2) 0x6ea28c20 := check rfl
theorem ushl_s_low : Checks (.ushl .s .v0 .v1 .v2) 0x6ea24420 := check rfl
theorem umax_s_low : Checks (.umax .s .v0 .v1 .v2) 0x6ea26420 := check rfl
theorem smull_s_low : Checks (.smull .s .v0 .v1 .v2) 0x0ea2c020 := check rfl
theorem uxtl2_s_low : Checks (.uxtl2 .s .v0 .v1) 0x6f20a420 := check rfl
theorem xtn_s_low : Checks (.xtn .s .v0 .v1) 0x0ea12820 := check rfl
theorem uqxtn2_s_low : Checks (.uqxtn2 .s .v0 .v1) 0x6ea14820 := check rfl
theorem uaddlp_s_low : Checks (.uaddlp .s .v0 .v1) 0x6ea02820 := check rfl

theorem dupGpr_d_low : Checks (.dupGpr .d .v0 (.reg .x0)) 0x4e080c00 := check rfl
theorem insGpr_d_low_0 : Checks (.insGpr .d .v0 0 (.reg .x0)) 0x4e081c00 := check rfl
theorem umov_d_low_0 : Checks (.umov .d .x0 .v1 0) 0x4e083c20 := check rfl
theorem shl_d_low_0 : Checks (.shlImm .d .v0 .v1 0) 0x4f405420 := check rfl
theorem ushr_d_low_1 : Checks (.ushrImm .d .v0 .v1 1) 0x6f7f0420 := check rfl
theorem sshr_d_low_1 : Checks (.sshrImm .d .v0 .v1 1) 0x4f7f0420 := check rfl
theorem uqsub_d_low : Checks (.uqsub .d .v0 .v1 .v2) 0x6ee22c20 := check rfl
theorem cmhi_d_low : Checks (.cmhi .d .v0 .v1 .v2) 0x6ee23420 := check rfl
theorem sshl_d_low : Checks (.sshl .d .v0 .v1 .v2) 0x4ee24420 := check rfl

theorem ldrQImm_high : Checks (.ldrQImm .v31 .sp 4095) 0x3dffffff := check rfl
theorem ldurQ_high : Checks (.ldurQ .v31 .sp 255) 0x3ccff3ff := check rfl
theorem ldrQReg_high : Checks (.ldrQReg .v31 (.reg .x30) .x29) 0x3cfd6bdf := check rfl
theorem strQImm_high : Checks (.strQImm .v31 .sp 4095) 0x3dbfffff := check rfl
theorem sturQ_high : Checks (.sturQ .v31 .sp 255) 0x3c8ff3ff := check rfl
theorem strQReg_high : Checks (.strQReg .v31 (.reg .x30) .x29) 0x3cbd6bdf := check rfl

theorem and_high : Checks (.and .v31 .v30 .v29) 0x4e3d1fdf := check rfl
theorem bic_high : Checks (.bic .v31 .v30 .v29) 0x4e7d1fdf := check rfl
theorem orr_high : Checks (.orr .v31 .v30 .v29) 0x4ebd1fdf := check rfl
theorem eor_high : Checks (.eor .v31 .v30 .v29) 0x6e3d1fdf := check rfl
theorem bsl_high : Checks (.bsl .v31 .v30 .v29) 0x6e7d1fdf := check rfl
theorem movVec_high : Checks (.movVec .v31 .v30) 0x4ebe1fdf := check rfl
theorem cnt_high : Checks (.cnt .v31 .v30) 0x4e205bdf := check rfl
theorem tbl1_high : Checks (.tbl1 .v31 .v30 .v29) 0x4e1d03df := check rfl
theorem ext_high_15 : Checks (.ext .v31 .v30 .v29 15) 0x6e1d7bdf := check rfl
theorem pmull_high : Checks (.pmull .v31 .v30 .v29) 0x0efde3df := check rfl
theorem pmull2_high : Checks (.pmull2 .v31 .v30 .v29) 0x4efde3df := check rfl

theorem dupGpr_b_high : Checks (.dupGpr .b .v31 (.reg .x30)) 0x4e010fdf := check rfl
theorem insGpr_b_high_15 : Checks (.insGpr .b .v31 15 (.reg .x30)) 0x4e1f1fdf := check rfl
theorem umov_b_high_15 : Checks (.umov .b .x30 .v30 15) 0x0e1f3fde := check rfl
theorem shl_b_high_7 : Checks (.shlImm .b .v31 .v30 7) 0x4f0f57df := check rfl
theorem ushr_b_high_8 : Checks (.ushrImm .b .v31 .v30 8) 0x6f0807df := check rfl
theorem sshr_b_high_8 : Checks (.sshrImm .b .v31 .v30 8) 0x4f0807df := check rfl
theorem uqadd_b_high : Checks (.uqadd .b .v31 .v30 .v29) 0x6e3d0fdf := check rfl
theorem cmeq_b_high : Checks (.cmeq .b .v31 .v30 .v29) 0x6e3d8fdf := check rfl
theorem ushl_b_high : Checks (.ushl .b .v31 .v30 .v29) 0x6e3d47df := check rfl
theorem umin_b_high : Checks (.umin .b .v31 .v30 .v29) 0x6e3d6fdf := check rfl
theorem smax_b_high : Checks (.smax .b .v31 .v30 .v29) 0x4e3d67df := check rfl
theorem umull2_b_high : Checks (.umull2 .b .v31 .v30 .v29) 0x6e3dc3df := check rfl
theorem uxtl_b_high : Checks (.uxtl .b .v31 .v30) 0x2f08a7df := check rfl
theorem sxtl2_b_high : Checks (.sxtl2 .b .v31 .v30) 0x4f08a7df := check rfl
theorem uqxtn_b_high : Checks (.uqxtn .b .v31 .v30) 0x2e214bdf := check rfl
theorem sqxtn2_b_high : Checks (.sqxtn2 .b .v31 .v30) 0x4e214bdf := check rfl
theorem addv_b_high : Checks (.addv .b .v31 .v30) 0x4e31bbdf := check rfl

theorem dupGpr_h_high : Checks (.dupGpr .h .v31 (.reg .x30)) 0x4e020fdf := check rfl
theorem insGpr_h_high_7 : Checks (.insGpr .h .v31 7 (.reg .x30)) 0x4e1e1fdf := check rfl
theorem umov_h_high_7 : Checks (.umov .h .x30 .v30 7) 0x0e1e3fde := check rfl
theorem shl_h_high_15 : Checks (.shlImm .h .v31 .v30 15) 0x4f1f57df := check rfl
theorem ushr_h_high_16 : Checks (.ushrImm .h .v31 .v30 16) 0x6f1007df := check rfl
theorem sshr_h_high_16 : Checks (.sshrImm .h .v31 .v30 16) 0x4f1007df := check rfl
theorem uqsub_h_high : Checks (.uqsub .h .v31 .v30 .v29) 0x6e7d2fdf := check rfl
theorem cmhi_h_high : Checks (.cmhi .h .v31 .v30 .v29) 0x6e7d37df := check rfl
theorem sshl_h_high : Checks (.sshl .h .v31 .v30 .v29) 0x4e7d47df := check rfl
theorem umax_h_high : Checks (.umax .h .v31 .v30 .v29) 0x6e7d67df := check rfl
theorem smull_h_high : Checks (.smull .h .v31 .v30 .v29) 0x0e7dc3df := check rfl
theorem uxtl2_h_high : Checks (.uxtl2 .h .v31 .v30) 0x6f10a7df := check rfl
theorem xtn_h_high : Checks (.xtn .h .v31 .v30) 0x0e612bdf := check rfl
theorem uqxtn2_h_high : Checks (.uqxtn2 .h .v31 .v30) 0x6e614bdf := check rfl
theorem uaddlp_h_high : Checks (.uaddlp .h .v31 .v30) 0x6e602bdf := check rfl

theorem dupGpr_s_high : Checks (.dupGpr .s .v31 (.reg .x30)) 0x4e040fdf := check rfl
theorem insGpr_s_high_3 : Checks (.insGpr .s .v31 3 (.reg .x30)) 0x4e1c1fdf := check rfl
theorem umov_s_high_3 : Checks (.umov .s .x30 .v30 3) 0x0e1c3fde := check rfl
theorem shl_s_high_31 : Checks (.shlImm .s .v31 .v30 31) 0x4f3f57df := check rfl
theorem ushr_s_high_32 : Checks (.ushrImm .s .v31 .v30 32) 0x6f2007df := check rfl
theorem sshr_s_high_32 : Checks (.sshrImm .s .v31 .v30 32) 0x4f2007df := check rfl
theorem add_s_high : Checks (.add .s .v31 .v30 .v29) 0x4ebd87df := check rfl
theorem sqadd_s_high : Checks (.sqadd .s .v31 .v30 .v29) 0x4ebd0fdf := check rfl
theorem cmgt_s_high : Checks (.cmgt .s .v31 .v30 .v29) 0x4ebd37df := check rfl
theorem mul_s_high : Checks (.mul .s .v31 .v30 .v29) 0x4ebd9fdf := check rfl
theorem smin_s_high : Checks (.smin .s .v31 .v30 .v29) 0x4ebd6fdf := check rfl
theorem umull_s_high : Checks (.umull .s .v31 .v30 .v29) 0x2ebdc3df := check rfl
theorem smull2_s_high : Checks (.smull2 .s .v31 .v30 .v29) 0x4ebdc3df := check rfl
theorem sxtl_s_high : Checks (.sxtl .s .v31 .v30) 0x0f20a7df := check rfl
theorem xtn2_s_high : Checks (.xtn2 .s .v31 .v30) 0x4ea12bdf := check rfl
theorem sqxtn_s_high : Checks (.sqxtn .s .v31 .v30) 0x0ea14bdf := check rfl
theorem saddlp_s_high : Checks (.saddlp .s .v31 .v30) 0x4ea02bdf := check rfl

theorem dupGpr_d_high : Checks (.dupGpr .d .v31 (.reg .x30)) 0x4e080fdf := check rfl
theorem insGpr_d_high_1 : Checks (.insGpr .d .v31 1 (.reg .x30)) 0x4e181fdf := check rfl
theorem umov_d_high_1 : Checks (.umov .d .x30 .v30 1) 0x4e183fde := check rfl
theorem shl_d_high_63 : Checks (.shlImm .d .v31 .v30 63) 0x4f7f57df := check rfl
theorem ushr_d_high_64 : Checks (.ushrImm .d .v31 .v30 64) 0x6f4007df := check rfl
theorem sshr_d_high_64 : Checks (.sshrImm .d .v31 .v30 64) 0x4f4007df := check rfl
theorem sub_d_high : Checks (.sub .d .v31 .v30 .v29) 0x6efd87df := check rfl
theorem sqsub_d_high : Checks (.sqsub .d .v31 .v30 .v29) 0x4efd2fdf := check rfl
theorem addp_d_high : Checks (.addp .d .v31 .v30 .v29) 0x4efdbfdf := check rfl

theorem dupGpr_zr : Checks (.dupGpr .d .v16 .xzr) 0x4e080ff0 := check rfl
theorem insGpr_zr : Checks (.insGpr .b .v15 8 .xzr) 0x4e111fef := check rfl

theorem add_v3 : Checks (.add .s .v3 .v28 .v18) 0x4eb28783 := check rfl
theorem add_v4 : Checks (.add .s .v4 .v27 .v19) 0x4eb38764 := check rfl
theorem add_v5 : Checks (.add .s .v5 .v26 .v20) 0x4eb48745 := check rfl
theorem add_v6 : Checks (.add .s .v6 .v25 .v21) 0x4eb58726 := check rfl
theorem add_v7 : Checks (.add .s .v7 .v24 .v22) 0x4eb68707 := check rfl
theorem add_v8 : Checks (.add .s .v8 .v23 .v23) 0x4eb786e8 := check rfl
theorem add_v9 : Checks (.add .s .v9 .v22 .v24) 0x4eb886c9 := check rfl
theorem add_v10 : Checks (.add .s .v10 .v21 .v25) 0x4eb986aa := check rfl
theorem add_v11 : Checks (.add .s .v11 .v20 .v26) 0x4eba868b := check rfl
theorem add_v12 : Checks (.add .s .v12 .v19 .v27) 0x4ebb866c := check rfl
theorem add_v13 : Checks (.add .s .v13 .v18 .v28) 0x4ebc864d := check rfl
theorem add_v14 : Checks (.add .s .v14 .v17 .v29) 0x4ebd862e := check rfl
theorem add_v15 : Checks (.add .s .v15 .v16 .v30) 0x4ebe860f := check rfl

-- A prefix decoder consumes exactly one little-endian word.
theorem pmull_bytes :
    encodeVecA64Bytes (.pmull .v0 .v1 .v2) = [0x20, 0xe0, 0xe2, 0x0e] := rfl

theorem two_words :
    decodeVecA64Bytes [0x20, 0xe0, 0xe2, 0x0e, 0x20, 0xe0, 0xe2, 0x4e] =
      some (.pmull .v0 .v1 .v2, [0x20, 0xe0, 0xe2, 0x4e]) := rfl

theorem reject_truncated : decodeVecA64Bytes [0x20, 0xe0, 0xe2] = none := rfl
theorem reject_unknown : decodeVecA64Bytes [0xff, 0xff, 0xff, 0xff] = none := rfl
theorem reject_ldrsw_unscaled : decodeVecA64 0xb8a26820 = none := rfl
theorem reject_ldrsw_zr : decodeVecA64 0xb8bf7820 = none := rfl
theorem reject_tbz_zr : decodeVecA64 0x3604001f = none := rfl
theorem reject_ldpQ_overlap : decodeVecA64 0xad6003e0 = none := rfl
theorem reject_ldadd : decodeVecA64 0xb8210040 = none := rfl
theorem reject_swp : decodeVecA64 0xb8218040 = none := rfl
theorem reject_cas : decodeVecA64 0x88a17c40 = none := rfl
theorem reject_casp : decodeVecA64 0x08207c82 = none := rfl
theorem reject_csinc : decodeVecA64 0x9a820420 = none := rfl
theorem reject_zero_lane_tag : decodeVecA64 0x4e000c20 = none := rfl
theorem reject_umov_width : decodeVecA64 0x0e083c20 = none := rfl
theorem reject_umov_zr : decodeVecA64 0x0e013c3f = none := rfl
theorem reject_ldrQReg_zr : decodeVecA64 0x3cff6820 = none := rfl
theorem reject_mul_d : decodeVecA64 0x4ee29c20 = none := rfl
theorem reject_shl_zero_immh : decodeVecA64 0x4f005420 = none := rfl
theorem reject_ext_bit10 : decodeVecA64 0x6e020420 = none := rfl
theorem reject_tbl2 : decodeVecA64 0x4e022020 = none := rfl
theorem reject_pmull_byte : decodeVecA64 0x0e22e020 = none := rfl

end LambekBackend.VecAArch64Tests
