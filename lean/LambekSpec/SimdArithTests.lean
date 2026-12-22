import LambekSpec.SimdArith

/-! # Kernel witnesses for SIMD lane semantics -/

namespace LambekSpec.SimdArithTests

/-- Check the layout and the final lane after a broadcast, store and load.
The input has every bit set, including those above each narrow lane. -/
private def probe (sh : SimdShape) :=
  let xs := simdSplat sh 0xffffffffffffffff
  let loaded := decodeSimdBytes sh (encodeSimdBytes sh xs)
  (sh.byteSize, sh.align, sh.laneCount, sh.laneBits, sh.laneMask,
    loaded.bind (fun ys => simdExtractLane sh ys (sh.laneCount - 1)))

theorem v128_u8 : probe ⟨.v128, .u8⟩ = (16, 16, 16, 8, 0xff, some 0xff) := rfl
theorem v128_u16 : probe ⟨.v128, .u16⟩ = (16, 16, 8, 16, 0xffff, some 0xffff) := rfl
theorem v128_u32 : probe ⟨.v128, .u32⟩ = (16, 16, 4, 32, 0xffffffff, some 0xffffffff) := rfl
theorem v128_u64 : probe ⟨.v128, .u64⟩ =
    (16, 16, 2, 64, 0xffffffffffffffff, some 0xffffffffffffffff) := rfl

theorem v256_u8 : probe ⟨.v256, .u8⟩ = (32, 32, 32, 8, 0xff, some 0xff) := rfl
theorem v256_u16 : probe ⟨.v256, .u16⟩ = (32, 32, 16, 16, 0xffff, some 0xffff) := rfl
theorem v256_u32 : probe ⟨.v256, .u32⟩ = (32, 32, 8, 32, 0xffffffff, some 0xffffffff) := rfl
theorem v256_u64 : probe ⟨.v256, .u64⟩ =
    (32, 32, 4, 64, 0xffffffffffffffff, some 0xffffffffffffffff) := rfl

theorem v512_u8 : probe ⟨.v512, .u8⟩ = (64, 64, 64, 8, 0xff, some 0xff) := rfl
theorem v512_u16 : probe ⟨.v512, .u16⟩ = (64, 64, 32, 16, 0xffff, some 0xffff) := rfl
theorem v512_u32 : probe ⟨.v512, .u32⟩ = (64, 64, 16, 32, 0xffffffff, some 0xffffffff) := rfl
theorem v512_u64 : probe ⟨.v512, .u64⟩ =
    (64, 64, 8, 64, 0xffffffffffffffff, some 0xffffffffffffffff) := rfl

private def bytes : SimdShape := ⟨.v128, .u8⟩
private def words : SimdShape := ⟨.v128, .u32⟩
private def longs : SimdShape := ⟨.v128, .u64⟩

private def tile (a b c d : UInt64) : List UInt64 :=
  [a,b,c,d, a,b,c,d, a,b,c,d, a,b,c,d]

private def xs := tile 0x80 0x7f 0xff 5
private def ys := tile 0x7f 0x80 1 5

theorem add_wrap : simdBinOp .add bytes xs ys = some (tile 255 255 0 10) := rfl
theorem sub_wrap : simdBinOp .sub bytes xs ys = some (tile 1 255 254 0) := rfl
theorem mul_wrap : simdBinOp .mul bytes xs ys = some (tile 128 128 255 25) := rfl
theorem mul_wide : simdBinOp .mul longs [0xffffffffffffffff, 0x8000000000000000]
    [0xffffffffffffffff, 2] = some [1, 0] := rfl

theorem bit_and : simdBinOp .and bytes xs ys = some (tile 0 0 1 5) := rfl
theorem bit_or : simdBinOp .or bytes xs ys = some (tile 255 255 255 5) := rfl
theorem bit_xor : simdBinOp .xor bytes xs ys = some (tile 255 255 254 0) := rfl
theorem xor_high : simdBinOp .xor longs [0x8000000000000001, 0xaaaaaaaaaaaaaaaa]
    [1, 0x5555555555555555] = some [0x8000000000000000, 0xffffffffffffffff] := rfl

theorem umin : simdBinOp .umin bytes xs ys = some (tile 127 127 1 5) := rfl
theorem umax : simdBinOp .umax bytes xs ys = some (tile 128 128 255 5) := rfl
theorem smin : simdBinOp .smin bytes xs ys = some (tile 128 128 255 5) := rfl
theorem smax : simdBinOp .smax bytes xs ys = some (tile 127 127 1 5) := rfl
theorem smin_same_sign : simdBinOp .smin words [0xffffffff, 0x80000000, 0, 2]
    [0xfffffffe, 0xffffffff, 1, 1] = some [0xfffffffe, 0x80000000, 0, 1] := rfl
theorem smax_same_sign : simdBinOp .smax words [0xffffffff, 0x80000000, 0, 2]
    [0xfffffffe, 0xffffffff, 1, 1] = some [0xffffffff, 0xffffffff, 1, 2] := rfl

theorem eq_mask : simdBinOp .eq bytes xs ys = some (tile 0 0 0 255) := rfl
theorem lt_mask : simdBinOp .lt bytes xs ys = some (tile 0 255 0 0) := rfl
theorem slt_mask : simdBinOp .slt bytes xs ys = some (tile 255 0 255 0) := rfl
theorem eq_mask16 : simdBinOp .eq ⟨.v128, .u16⟩ [0,1,2,3,4,5,6,7] [1,1,2,0,0,0,6,7] =
    some [0,65535,65535,0,0,0,65535,65535] := rfl
theorem lt_mask32 : simdBinOp .lt words [0, 1, 2, 0xffffffff] [1, 0, 2, 0] =
    some [0xffffffff, 0, 0, 0] := rfl
theorem slt_mask64 : simdBinOp .slt longs [0x8000000000000000, 0x7fffffffffffffff]
    [0x7fffffffffffffff, 0xffffffffffffffff] = some [0xffffffffffffffff, 0] := rfl

theorem hadd_wrap : simdBinOp .hadd bytes xs ys =
    some [255,4,255,4,255,4,255,4, 255,6,255,6,255,6,255,6] := rfl
theorem hadd_order : simdBinOp .hadd ⟨.v256, .u32⟩
    [1,2,3,4,5,6,7,8] [10,20,30,40,50,60,70,80] =
    some [3,7,11,15,30,70,110,150] := rfl
theorem hadd_two : simdBinOp .hadd longs [0xffffffffffffffff, 1] [10,20] = some [0,30] := rfl

/-! ## Masked shifts and reductions -/

theorem shl_masked : simdShift .shl bytes xs 9 = some (tile 0 254 254 10) := rfl
theorem shr_masked : simdShift .shr bytes xs 17 = some (tile 64 63 127 2) := rfl
theorem sar_masked : simdShift .sar bytes xs 9 = some (tile 192 63 255 2) := rfl
theorem shl_period : simdShift .shl bytes xs 8 = some xs := rfl
theorem shr_period : simdShift .shr bytes xs 8 = some xs := rfl
theorem sar_period : simdShift .sar bytes xs 8 = some xs := rfl
theorem sar_sign : simdShift .sar bytes xs 7 = some (tile 255 0 255 0) := rfl
theorem sar_word : simdShift .sar words [0x80000000, 0xfffffff9, 0, 7] 2 =
    some [0xe0000000, 0xfffffffe, 0, 1] := rfl
theorem sar_max : simdShift .sar longs [0x8000000000000000, 0x7fffffffffffffff]
    0xffffffffffffffff = some [0xffffffffffffffff, 0] := rfl
theorem shr_high : simdShift .shr longs [0x8000000000000000, 0x7fffffffffffffff]
    127 = some [1, 0] := rfl
theorem shl_high : simdShift .shl longs [1, 2] 63 = some [0x8000000000000000, 0] := rfl

theorem sum_mixed : simdHsum bytes xs = some 12 := rfl
theorem sum_wrap : simdHsum bytes (simdSplat bytes 0x1ff) = some 240 := rfl
theorem sum_u64 : simdHsum longs [0xffffffffffffffff, 1] = some 0 := rfl
theorem sum_512 : simdHsum ⟨.v512, .u64⟩ [1,2,3,4,5,6,7,8] = some 36 := rfl

/-! ## Raw boundaries, including malformed lanes away from the selected index -/

theorem splat_trunc : simdSplat bytes 0x123 = tile 35 35 35 35 := rfl
theorem extract_first : simdExtractLane bytes xs 0 = some 128 := rfl
theorem extract_last : simdExtractLane bytes xs 15 = some 5 := rfl
theorem extract_oob : simdExtractLane bytes xs 16 = none := rfl
theorem insert_first : simdInsertLane words [1,2,3,4] 0 0x100000005 = some [5,2,3,4] := rfl
theorem insert_last : simdInsertLane words [1,2,3,4] 3 0x100000000 = some [1,2,3,0] := rfl
theorem insert_oob : simdInsertLane words [1,2,3,4] 4 5 = none := rfl

private def bad := tile 0 1 2 256

theorem wf_valid : wfVec bytes xs = true := rfl
theorem wf_high : wfVec bytes bad = false := rfl
theorem wf_short : wfVec words [1,2,3] = false := rfl
theorem wf_long : wfVec words [1,2,3,4,5] = false := rfl
theorem reject_left : simdBinOp .add bytes bad ys = none := rfl
theorem reject_right : simdBinOp .hadd bytes xs bad = none := rfl
theorem reject_short : simdBinOp .mul bytes xs [1] = none := rfl
theorem reject_shift : simdShift .shr bytes bad 8 = none := rfl
theorem reject_extract : simdExtractLane bytes bad 0 = none := rfl
theorem reject_insert : simdInsertLane bytes bad 3 0 = none := rfl
theorem reject_sum : simdHsum bytes bad = none := rfl

/-! ## Exact scalar byte and lane order -/

private def lanes32 : List UInt64 := [0x03020100, 0x07060504, 0x0b0a0908, 0xff0e0d0c]
private def wire : List UInt8 := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,255]

theorem encode_order : encodeSimdBytes words lanes32 = wire := rfl
theorem decode_order : decodeSimdBytes words wire = some lanes32 := rfl
theorem decode_wide : decodeSimdBytes longs wire =
    some [0x0706050403020100, 0xff0e0d0c0b0a0908] := rfl
theorem lanes_roundtrip : decodeSimdBytes words (encodeSimdBytes words lanes32) = some lanes32 := rfl
theorem bytes_roundtrip :
    (decodeSimdBytes longs wire).map (encodeSimdBytes longs) = some wire := rfl
theorem reject_short_bytes : decodeSimdBytes words (wire.drop 1) = none := rfl
theorem reject_long_bytes : decodeSimdBytes words (0 :: wire) = none := rfl
theorem reject_empty_bytes : decodeSimdBytes words [] = none := rfl

example : binLane bytes .andnot 0x55 0x3f = 0x2a := rfl
example : binLane bytes .uaddSat 254 3 = 255 := rfl
example : binLane bytes .usubSat 3 4 = 0 := rfl
example : binLane bytes .saddSat 126 2 = 127 := rfl
example : binLane bytes .ssubSat 129 2 = 128 := rfl
example : binLane bytes .umulhi 255 255 = 254 := rfl
example : binLane bytes .smulhi 255 127 = 255 := rfl
example : simdBitcast words longs lanes32 =
    some [0x0706050403020100,0xff0e0d0c0b0a0908] := rfl
private def inc : List UInt64 := (List.range 16).map UInt64.ofNat
example : simdPermute .v128 inc (List.replicate 16 16) = some (List.replicate 16 0) := rfl
example : simdAlignr .v128 15 inc inc = some (15 :: inc.take 15) := rfl
example : simdClmul .v128 17 [0,0x8000000000000001] [0,3] =
    some [0x8000000000000003,1] := rfl
example : simdBitmask words lanes32 = some 8 := rfl
example : simdWiden .v128 .u8 true true (inc.take 8 ++ List.replicate 8 255) =
    some (List.replicate 8 65535) := rfl
example : simdNarrow .v128 .u16 (some true) (List.replicate 8 128) (List.replicate 8 65407) =
    some (List.replicate 8 127 ++ List.replicate 8 128) := rfl
example : simdDot4 .v128 true (List.replicate 16 1) (List.replicate 16 255) =
    some (List.replicate 4 0xfffffffc) := rfl
example : simdSelect .v128 (List.replicate 16 0xf0) (List.replicate 16 0xaa)
    (List.replicate 16 0x55) = some (List.replicate 16 0xa5) := rfl

end LambekSpec.SimdArithTests
