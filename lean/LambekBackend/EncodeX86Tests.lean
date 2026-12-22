import LambekBackend.EncodeX86

/-! Exact pre-link templates, including the extent and position of rel32 fields. -/
namespace LambekBackend.EncodeX86Tests
open LambekSpec

private def emits (i : PhysInstr) (bs : List UInt8) (fs : List Fixup := []) : Prop :=
  encodeInstr 7 i = .ok ⟨bs, fs⟩

theorem compiler : emits .compilerFence [] := rfl
theorem acquire : emits (.fence .acquire .system) [] := rfl
theorem release : emits (.fence .release .system) [] := rfl
theorem acqRel : emits (.fence .acqRel .system) [] := rfl
theorem storeStore : emits (.fence .storeStore .system) [] := rfl
theorem sc : emits (.fence .seqCst .system) [0x0f,0xae,0xf0] := rfl
theorem dmaLoad : emits (.fence .acquire .dma) [0x0f,0xae,0xe8] := rfl
theorem dmaStore : emits (.fence .release .dma) [0x0f,0xae,0xf8] := rfl
theorem dmaStores : emits (.fence .storeStore .dma) [0x0f,0xae,0xf8] := rfl
theorem dmaBoth : emits (.fence .acqRel .dma) [0x0f,0xae,0xf0] := rfl
theorem dmaSc : emits (.fence .seqCst .dma) [0x0f,0xae,0xf0] := rfl
theorem pause : emits .cpuRelax [0xf3,0x90] := rfl
theorem barrier : emits .globalBarrier [0xe8,0,0,0,0] [⟨1,.runtime "rt_global_barrier",-4⟩] := rfl
theorem output : emits (.ioEmit .r8) [0x49,0x8b,0xf8,0xe8,0,0,0,0]
    [⟨4,.runtime "rt_io_emit",-4⟩] := rfl

theorem imm : emits (.movImm .r13 0xfedcba9876543210)
    [0x49,0xbd,0x10,0x32,0x54,0x76,0x98,0xba,0xdc,0xfe] := rfl
theorem reg : emits (.movReg .r9 .r14) [0x4d,0x8b,0xce] := rfl
theorem ripData : emits (.leaRipStatic .r8 42 (-3)) [0x4c,0x8d,0x05,0,0,0,0]
    [⟨3,.static 42 (-3),-4⟩] := rfl
theorem ripCode : emits (.leaRipFn .rdi 123) [0x48,0x8d,0x3d,0,0,0,0] [⟨3,.func 123,-4⟩] := rfl
theorem disp : emits (.leaDisp .rdx .rbp 0) [0x48,0x8d,0x55,0] := rfl
theorem sib : emits (.leaSib .r10 .r12 .r9 8 (-32)) [0x4f,0x8d,0x54,0xcc,0xe0] := rfl
theorem read : emits (.loadMem .u64 .r9 .rsp 128) [0x4c,0x8b,0x8c,0x24,0x80,0,0,0] := rfl
theorem write : emits (.storeMem .u8 .rdi 0 .rsi) [0x40,0x88,0x37] := rfl
theorem mmioRead : emits (.mmioLoad .u16 .rax .r13) [0x41,0x0f,0xb7,0x45,0] := rfl
theorem mmioWrite : emits (.mmioStore .u32 .rsp .r8) [0x44,0x89,0x04,0x24] := rfl

theorem add : emits (.alu .add .u8 .rdi .rcx) [0x40,0x02,0xf9,0x40,0x0f,0xb6,0xff] := rfl
theorem sub : emits (.alu .sub .u16 .rax .rdx) [0x66,0x2b,0xc2,0x0f,0xb7,0xc0] := rfl
theorem mul : emits (.alu .mul .u32 .r8 .r9) [0x45,0x0f,0xaf,0xc1] := rfl
theorem band : emits (.alu .and .u64 .rdx .rax) [0x48,0x23,0xd0] := rfl
theorem bor : emits (.alu .or .u32 .rax .rcx) [0x0b,0xc1] := rfl
theorem bxor : emits (.alu .xor .u64 .r10 .rdx) [0x4c,0x33,0xd2] := rfl
theorem slt : emits (.alu .slt .u16 .rax .rdx)
    [0x66,0x3b,0xc2,0x0f,0x9c,0xc0,0x0f,0xb6,0xc0] := rfl
theorem shl : emits (.alu .shl .u64 .rax .rcx) [0x48,0xd3,0xe0] := rfl
theorem shr : emits (.alu .shr .u64 .rcx .rdx)
    [0x4c,0x8b,0xd9,0x48,0x8b,0xca,0x49,0xd3,0xeb,0x49,0x8b,0xcb] := rfl
theorem sar : emits (.alu .sar .u8 .rsi .rdx)
    [0x51,0x48,0x8b,0xca,0x48,0x83,0xe1,7,0x40,0xd2,0xfe,0x59,0x40,0x0f,0xb6,0xf6] := rfl
theorem rol : emits (.alu .rol .u16 .rax .rcx)
    [0x51,0x48,0x83,0xe1,15,0x66,0xd3,0xc0,0x59,0x0f,0xb7,0xc0] := rfl
theorem ror : emits (.alu .ror .u64 .r9 .r8)
    [0x51,0x49,0x8b,0xc8,0x49,0xd3,0xc9,0x59] := rfl
theorem bnot : emits (.unop (.bnot .u8) .rax .rdx)
    [0x48,0x8b,0xc2,0x48,0xf7,0xd0,0x0f,0xb6,0xc0] := rfl
theorem trunc : emits (.unop (.trunc .u32) .r9 .rax) [0x44,0x8b,0xc8] := rfl
theorem sext : emits (.unop (.sext .u8) .rdx .rdi) [0x48,0x0f,0xbe,0xd7] := rfl

-- The two short branches skip the NEG path and the CQO/IDIV path respectively.
theorem signedDiv : emits (.divNz false true .rax .rax .rdx)
    [0x52,0x4c,0x8b,0xda,0x49,0x83,0xfb,0xff,0x75,7,0x48,0xf7,0xd8,
     0x33,0xd2,0xeb,5,0x48,0x99,0x49,0xf7,0xfb,0x5a] := rfl
theorem unsignedRem : emits (.divNz true false .rcx .rdx .rax)
    [0x50,0x52,0x4c,0x8b,0xd8,0x48,0x8b,0xc2,0x33,0xd2,0x49,0xf7,0xf3,
     0x48,0x8b,0xca,0x5a,0x58] := rfl

theorem cmp : emits (.cmpReg .rax .r9) [0x49,0x3b,0xc1] := rfl
theorem cmpShort : emits (.cmpImm .rbx (-128)) [0x48,0x83,0xfb,0x80] := rfl
theorem cmpLong : emits (.cmpImm .r15 (-129)) [0x49,0x81,0xff,0x7f,0xff,0xff,0xff] := rfl
theorem cmpWide : emits (.cmpImm .rax 2147483648)
    [0x49,0xbb,0,0,0,0x80,0,0,0,0,0x49,0x3b,0xc3] := rfl
theorem test : emits (.testReg .rcx .rcx) [0x48,0x85,0xc9] := rfl
theorem jump : emits (.jmp (7,2)) [0xe9,0,0,0,0] [⟨1,.pc (7,2),-4⟩] := rfl
theorem branch : emits (.jcc .sge (7,3)) [0x0f,0x8d,0,0,0,0] [⟨2,.pc (7,3),-4⟩] := rfl
theorem table : emits (.jmpTable .rdx [(7,1),(7,2)])
    [0x4c,0x8d,0x1d,0,0,0,0,0x52,0x49,0x63,0x14,0x93,0x4d,0x8d,0x1c,0x13,
     0x5a,0x41,0xff,0xe3] [⟨3,.jmpTable [(7,1),(7,2)],-4⟩] := rfl
theorem call : emits (.callDirect 9) [0xe8,0,0,0,0] [⟨1,.func 9,-4⟩] := rfl
theorem indirect : emits (.callIndirect .r10) [0x41,0xff,0xd2] := rfl
theorem external : emits (.callExtern 2 "foo") [0xe8,0,0,0,0] [⟨1,.extern 2 "foo",-4⟩] := rfl
theorem tail : emits (.tailJmpDirect 8) [0xe9,0,0,0,0] [⟨1,.func 8,-4⟩] := rfl
theorem tailReg : emits (.tailJmpIndirect .rax) [0xff,0xe0] := rfl
theorem ret : emits .ret [0xc3] := rfl
theorem trap : emits .trap [0x0f,0x0b] := rfl

theorem enter16 : emits (.enterFrame 24 16) [0x48,0x83,0xec,24] := rfl
theorem leave16 : emits (.leaveFrame 24 16) [0x48,0x83,0xc4,24] := rfl
theorem enter32 : emits (.enterFrame 96 32)
    [0x55,0x48,0x8b,0xec,0x48,0x83,0xec,96,0x48,0x83,0xe4,0xe0] := rfl
theorem leave32 : emits (.leaveFrame 96 32) [0x48,0x8b,0xe5,0x5d] := rfl
theorem push : emits (.pushReg .r15) [0x41,0x57] := rfl
theorem pop : emits (.popReg .r15) [0x41,0x5f] := rfl
theorem reserve : emits (.subRsp 256) [0x48,0x81,0xec,0,1,0,0] := rfl
theorem releaseStack : emits (.addRsp 256) [0x48,0x81,0xc4,0,1,0,0] := rfl
theorem spill : emits (.storePrivateSpill 1 .r8) [0x4c,0x89,0x45,0xf0] := rfl
theorem reload : emits (.loadPrivateSpill 1 .r8) [0x4c,0x8b,0x45,0xf0] := rfl

theorem sseCopy : emits (.movXmm .v128 .xmm8 .xmm15) [0x66,0x45,0x0f,0x6f,0xc7] := rfl
theorem sseRead : emits (.loadVec .v128 .xmm11 .rsp 16) [0xf3,0x44,0x0f,0x6f,0x5c,0x24,16] := rfl
theorem sseWrite : emits (.storeVec .v128 .rax 0 .xmm0) [0xf3,0x0f,0x7f,0] := rfl
theorem vexCopy : emits (.movXmm .v256 .xmm1 .xmm2) [0xc4,0xe1,0x7d,0x6f,0xca] := rfl
theorem vexRead : emits (.loadVec .v256 .xmm9 .r13 0) [0xc4,0x41,0x7e,0x6f,0x4d,0] := rfl
theorem vexWrite : emits (.storeVec .v256 .r12 32 .xmm15) [0xc4,0x41,0x7e,0x7f,0x7c,0x24,32] := rfl
theorem evexRead : emits (.loadVec .v512 .xmm12 .r13 8)
    [0x62,0x51,0x7e,0x48,0x6f,0xa5,8,0,0,0] := rfl
theorem evexCopy : emits (.movXmm .v512 .xmm10 .xmm13) [0x62,0x51,0x7d,0x48,0x6f,0xd5] := rfl
theorem vecSpill : emits (.storePrivateVec .v256 0 .xmm8) [0xc4,0x61,0x7e,0x7f,0x45,0xe0] := rfl
theorem vecReload : emits (.loadPrivateVec .v128 0 .xmm7) [0xf3,0x0f,0x6f,0x7d,0xf0] := rfl

theorem load8 : emits (.atomicLoad .u8 .relaxed .rdx .rax 0) [0x0f,0xb6,0x10] := rfl
theorem load16 : emits (.atomicLoad .u16 .acquire .rdx .rax 0) [0x0f,0xb7,0x10] := rfl
theorem load32 : emits (.atomicLoad .u32 .seqCst .rdx .rax 0) [0x8b,0x10] := rfl
theorem load64 : emits (.atomicLoad .u64 .acquire .rdx .rax 0) [0x48,0x8b,0x10] := rfl
theorem store8 : emits (.atomicStore .u8 .release .rax 0 .rdi) [0x40,0x88,0x38] := rfl
theorem store16 : emits (.atomicStore .u16 .relaxed .rax 0 .rdx) [0x66,0x89,0x10] := rfl
theorem store32 : emits (.atomicStore .u32 .release .rax 0 .rdx) [0x89,0x10] := rfl
theorem store64 : emits (.atomicStore .u64 .seqCst .rax 0 .rdx)
    [0x4c,0x8b,0xda,0x4c,0x87,0x18] := rfl
theorem exchange : emits (.atomicRmw .xchg .u8 .acqRel .rdx .rax 0 .rdx)
    [0x86,0x10,0x0f,0xb6,0xd2] := rfl
theorem fetchAdd : emits (.atomicRmw .add .u64 .relaxed .rdx .rax 0 .rdx)
    [0xf0,0x48,0x0f,0xc1,0x10] := rfl
theorem fetchSub : emits (.atomicRmw .sub .u16 .release .rdx .rax 0 .rdx)
    [0x48,0xf7,0xda,0xf0,0x66,0x0f,0xc1,0x10,0x0f,0xb7,0xd2] := rfl
theorem fetchAnd : emits (.atomicRmw .and .u64 .seqCst .rax .rdi 0 .rdx)
    [0x48,0x8b,7,0x4c,0x8b,0xd8,0x4c,0x23,0xda,0xf0,0x4c,0x0f,0xb1,0x1f,0x75,0xf3] := rfl
theorem fetchOr : emits (.atomicRmw .or .u32 .acquire .rax .rdi 0 .rdx)
    [0x8b,7,0x4c,0x8b,0xd8,0x44,0x0b,0xda,0xf0,0x44,0x0f,0xb1,0x1f,0x75,0xf3,0x8b,0xc0] := rfl
theorem fetchXor : emits (.atomicRmw .xor .u8 .acqRel .r8 .rax 0 .rcx)
    [0x50,0x51,0x51,0x48,0x8b,0xc8,0x0f,0xb6,1,0x4c,0x8b,0xd8,0x44,0x32,0x5c,0x24,8,
     0xf0,0x44,0x0f,0xb0,0x19,0x75,0xf1,0x59,0x41,0x5b,0x44,0x0f,0xb6,0xc0,0x58] := rfl
theorem cas : emits (.atomicCas .u64 .seqCst .rax .rcx .rdi 0 .rax .rdx)
    [0xf0,0x48,0x0f,0xb1,0x17,0x0f,0x94,0xc1,0x0f,0xb6,0xc9] := rfl
theorem casAlias : emits (.atomicCas .u16 .release .r8 .rax .rax 0 .rcx .rdx)
    [0x4c,0x8b,0xd8,0x48,0x8b,0xc1,0xf0,0x66,0x41,0x0f,0xb1,0x13,
     0x44,0x0f,0xb7,0xc0,0x0f,0x94,0xc0,0x0f,0xb6,0xc0] := rfl
theorem pair : emits (.atomicCas128 .seqCst .r8 .r12 16)
    [0xf0,0x49,0x0f,0xc7,0x4c,0x24,16,0x41,0x0f,0x94,0xc0,0x45,0x0f,0xb6,0xc0] := rfl

theorem layout :
    encodeFunc { id := 7, instrs := [.compilerFence, .jmp (7,4), .fence .release .system,
      .callDirect 9, .ret] } =
    .ok ([((7,0),0), ((7,1),0), ((7,2),5), ((7,3),5), ((7,4),10)],
      ⟨[0xe9,0,0,0,0,0xe8,0,0,0,0,0xc3], [⟨1,.pc (7,4),-4⟩, ⟨6,.func 9,-4⟩]⟩) := rfl

theorem frameLayout :
    encodeFunc {
      id := 2, frameBytes := 96, maxAlign := 32, spillSlots := 5,
      instrs := [.storePrivateVec .v256 0 .xmm8, .loadPrivateSpill 4 .rax] } =
    .ok ([((2,0),0), ((2,1),7)],
      ⟨[0xc4,0x61,0x7e,0x7f,0x44,0x24,64,0x48,0x8b,0x44,0x24,56], []⟩) := rfl

private def rejected (i : PhysInstr) : Bool :=
  match encodeInstr 7 i with | .error _ => true | .ok _ => false

theorem badScale : rejected (.leaSib .rax .rdx .rsi 3 0) = true := rfl
theorem badIndex : rejected (.leaSib .rax .rdx .rsp 1 0) = true := rfl
theorem badDisp : rejected (.loadMem .u8 .rax .rdi 2147483648) = true := rfl
theorem badAlign : rejected (.enterFrame 128 48) = true := rfl
theorem badLoad : rejected (.atomicLoad .u32 .release .rdi .rax 0) = true := rfl
theorem badStore : rejected (.atomicStore .u32 .acquire .rax 0 .rdx) = true := rfl
theorem badPair : rejected (.atomicCas128 .seqCst .rdx .rdi 0) = true := rfl
theorem unreservedSpill :
    encodeFunc { id := 0, instrs := [.storePrivateSpill 0 .rdi] } =
      .error "invalid x86 operands or spill layout" := rfl

theorem spillAliasing :
    rejected (.spillSimd (.select .v128) [[0,3],[1,4],[2,5]] [1,6]) = true := rfl
theorem spillArity :
    rejected (.spillSimd (.permute .v128) [[0,3]] [1,4]) = true := rfl
theorem spillSize :
    X86.valid (some 32) (.spillSimd (.bitmask ⟨.v128,.u8⟩) [[0,4]] [1]) = false := rfl
theorem spillDisjoint :
    X86.valid (some 48) (.spillSimd (.alignr .v128 7) [[0,3],[1,4]] [2,5]) = true := rfl

end LambekBackend.EncodeX86Tests
