import LambekBackend.DecodeX86
import LambekBackend.EncodeX86Tests

/-! Pair the encoder's exact-byte fixtures with independent hardware operation
    expectations. Also exercise the decoder directly on complete streams and
    on malformed inputs with no corresponding encoder result. -/
namespace LambekBackend.DecodeX86Checks
open LambekSpec X86 EncodeX86Tests

private def reads (bs : Bytes) (ops : List HwOp) (fs : List Fixup := []) : Prop :=
  decodeChunk ⟨bs,fs⟩ = some ⟨ops,fs⟩

private def rejects (bs : Bytes) (fs : List Fixup := []) : Prop :=
  decodeChunk ⟨bs,fs⟩ = none

theorem empty : reads [] [] := rfl
theorem bareRex : reads [0x40,0x88,0x37] [.scalar (.mem .store .u8 .rsi .rdi 0)] := rfl
theorem extendedIndex : reads [0x4a,0x8d,0x04,0xa0]
    [.scalar (.mem .lea .u64 .rax .rax 0 (some (.r12,.four)))] := rfl
theorem twoBranches : reads [0xe9,0,0,0,0,0xe8,0,0,0,0,0xc3]
    [.rel .jmp (.pc (7,4)), .rel .call (.func 9), .scalar .ret]
    [⟨1,.pc (7,4),-4⟩,⟨6,.func 9,-4⟩] := rfl

private def yields (i : PhysInstr) (ops : List HwOp) : Prop :=
  ∃ c, encodeInstr 7 i = .ok c ∧ decodeChunk c = some ⟨ops,c.fixups⟩

private theorem fixture {i : PhysInstr} {c : EncodedChunk} (h : encodeInstr 7 i = .ok c) :
    yields i (lower none i).ops :=
  ⟨c,h,decodeChunk_encodeInstr 7 i c h⟩

theorem movImm : yields (.movImm .r13 0xfedcba9876543210)
    [.scalar (.movabs .r13 0xfedcba9876543210)] := fixture imm
theorem movReg : yields (.movReg .r9 .r14) [.scalar (.rr .mov .u64 .r9 .r14)] := fixture reg
theorem leaStatic : yields (.leaRipStatic .r8 42 (-3))
    [.rel (.lea .r8) (.static 42 (-3))] := fixture ripData
theorem leaFn : yields (.leaRipFn .rdi 123) [.rel (.lea .rdi) (.func 123)] := fixture ripCode
theorem leaBase : yields (.leaDisp .rdx .rbp 0) [.scalar (.mem .lea .u64 .rdx .rbp 0)] :=
  fixture disp
theorem leaIndex : yields (.leaSib .r10 .r12 .r9 8 (-32))
    [.scalar (.mem .lea .u64 .r10 .r12 (-32) (some (.r9,.eight)))] := fixture sib
theorem loadMem : yields (.loadMem .u64 .r9 .rsp 128)
    [.scalar (.mem .mov .u64 .r9 .rsp 128)] := fixture read
theorem storeMem : yields (.storeMem .u8 .rdi 0 .rsi)
    [.scalar (.mem .store .u8 .rsi .rdi 0)] := fixture write


private def scalars (i : PhysInstr) (as : Code) := yields i (as.map HwOp.scalar)

theorem spillOut : scalars (.storePrivateSpill 1 .r8) [.mem .store .u64 .r8 .rbp (-16)] :=
  fixture spill
theorem spillIn : scalars (.loadPrivateSpill 1 .r8) [.mem .mov .u64 .r8 .rbp (-16)] :=
  fixture reload
theorem mmioIn : scalars (.mmioLoad .u16 .rax .r13) [.mem .zx .u16 .rax .r13 0] :=
  fixture mmioRead
theorem mmioOut : scalars (.mmioStore .u32 .rsp .r8) [.mem .store .u32 .r8 .rsp 0] :=
  fixture mmioWrite

theorem aluAdd : scalars (.alu .add .u8 .rdi .rcx)
    [.rr .add .u8 .rdi .rcx, .rr .zx .u8 .rdi .rdi] := fixture add
theorem aluSub : scalars (.alu .sub .u16 .rax .rdx)
    [.rr .sub .u16 .rax .rdx, .rr .zx .u16 .rax .rax] := fixture sub
theorem aluMul : scalars (.alu .mul .u32 .r8 .r9) [.rr .imul .u32 .r8 .r9] := fixture mul
theorem aluAnd : scalars (.alu .and .u64 .rdx .rax) [.rr .band .u64 .rdx .rax] := fixture band
theorem aluOr : scalars (.alu .or .u32 .rax .rcx) [.rr .bor .u32 .rax .rcx] := fixture bor
theorem aluXor : scalars (.alu .xor .u64 .r10 .rdx) [.rr .bxor .u64 .r10 .rdx] := fixture bxor
theorem aluSlt : scalars (.alu .slt .u16 .rax .rdx)
    [.rr .cmp .u16 .rax .rdx, .setcc .slt .rax, .rr .zx .u8 .rax .rax] := fixture slt
theorem shiftL : scalars (.alu .shl .u64 .rax .rcx) [.shift .shl .u64 .rax] := fixture shl
theorem shiftR : scalars (.alu .shr .u64 .rcx .rdx)
    [mov .r11 .rcx, mov .rcx .rdx, .shift .shr .u64 .r11, mov .rcx .r11] := fixture shr
theorem shiftA : scalars (.alu .sar .u8 .rsi .rdx)
    [X86.push .rcx, mov .rcx .rdx, .imm .band .rcx 7, .shift .sar .u8 .rsi,
     X86.pop .rcx, .rr .zx .u8 .rsi .rsi] := fixture sar
theorem rotateL : scalars (.alu .rol .u16 .rax .rcx)
    [X86.push .rcx, .imm .band .rcx 15, .shift .rol .u16 .rax, X86.pop .rcx,
     .rr .zx .u16 .rax .rax] := fixture rol
theorem rotateR : scalars (.alu .ror .u64 .r9 .r8)
    [X86.push .rcx, mov .rcx .r8, .shift .ror .u64 .r9, X86.pop .rcx] := fixture ror
theorem complement : scalars (.unop (.bnot .u8) .rax .rdx)
    [mov .rax .rdx, .group .bnot .rax, .rr .zx .u8 .rax .rax] := fixture bnot
theorem narrow : scalars (.unop (.trunc .u32) .r9 .rax) [.rr .mov .u32 .r9 .rax] :=
  fixture trunc
theorem signExtend : scalars (.unop (.sext .u8) .rdx .rdi) [.rr .sx .u8 .rdx .rdi] :=
  fixture sext
theorem quotient : scalars (.divNz false true .rax .rax .rdx)
    [X86.push .rdx, mov .r11 .rdx, .imm .cmp .r11 (-1), .jne 7, .group .neg .rax,
     .rr .bxor .u32 .rdx .rdx, .jmpShort 5, .cqo, .group .idiv .r11, X86.pop .rdx] :=
  fixture signedDiv
theorem remainder : scalars (.divNz true false .rcx .rdx .rax)
    [X86.push .rax, X86.push .rdx, mov .r11 .rax, mov .rax .rdx, .rr .bxor .u32 .rdx .rdx,
     .group .div .r11, mov .rcx .rdx, X86.pop .rdx, X86.pop .rax] := fixture unsignedRem

theorem cmpReg : scalars (.cmpReg .rax .r9) [.rr .cmp .u64 .rax .r9] := fixture cmp
theorem cmp8 : scalars (.cmpImm .rbx (-128)) [.imm .cmp .rbx (-128)] := fixture cmpShort
theorem cmp32 : scalars (.cmpImm .r15 (-129)) [.imm .cmp .r15 (-129)] := fixture cmpLong
theorem cmp64 : scalars (.cmpImm .rax 2147483648)
    [.movabs .r11 0x80000000, .rr .cmp .u64 .rax .r11] := fixture cmpWide
theorem testReg : scalars (.testReg .rcx .rcx) [.rr .test .u64 .rcx .rcx] := fixture test
theorem jmp : yields (.jmp (7,2)) [.rel .jmp (.pc (7,2))] := fixture jump
theorem jcc : yields (.jcc .sge (7,3)) [.rel (.jcc .sge) (.pc (7,3))] := fixture branch
theorem jmpTable : yields (.jmpTable .rdx [(7,1),(7,2)])
    [.rel (.lea .r11) (.jmpTable [(7,1),(7,2)]), .scalar (X86.push .rdx),
     .scalar (.mem .sx .u32 .rdx .r11 0 (some (.rdx,.four))),
     .scalar (.mem .lea .u64 .r11 .r11 0 (some (.rdx,.one))), .scalar (X86.pop .rdx),
     .scalar (.group .jmp .r11)] := fixture EncodeX86Tests.table
theorem callFn : yields (.callDirect 9) [.rel .call (.func 9)] := fixture call
theorem callReg : scalars (.callIndirect .r10) [.group .call .r10] := fixture indirect
theorem callExtern : yields (.callExtern 2 "foo") [.rel .call (.extern 2 "foo")] := fixture external
theorem tailCall : yields (.tailJmpDirect 8) [.rel .jmp (.func 8)] := fixture tail
theorem tailIndirect : scalars (.tailJmpIndirect .rax) [.group .jmp .rax] := fixture tailReg
theorem returnOp : scalars .ret [.ret] := fixture ret
theorem trapOp : scalars .trap [.trap] := fixture trap

theorem enterFrame : scalars (.enterFrame 96 32)
    [X86.push .rbp, mov .rbp .rsp, .imm .sub .rsp 96, .imm .band .rsp (-32)] := fixture enter32
theorem leaveFrame : scalars (.leaveFrame 96 32)
    [mov .rsp .rbp, X86.pop .rbp] := fixture leave32
theorem pushReg : scalars (.pushReg .r15) [.stack false .r15] := fixture EncodeX86Tests.push
theorem popReg : scalars (.popReg .r15) [.stack true .r15] := fixture EncodeX86Tests.pop
theorem subRsp : scalars (.subRsp 256) [.imm .sub .rsp 256] := fixture reserve
theorem addRsp : scalars (.addRsp 256) [.imm .add .rsp 256] := fixture releaseStack

theorem compilerFence : yields .compilerFence [] := fixture compiler
theorem systemAcquire : yields (.fence .acquire .system) [] := fixture acquire
theorem systemRelease : yields (.fence .release .system) [] := fixture release
theorem systemBoth : yields (.fence .acqRel .system) [] := fixture acqRel
theorem systemStores : yields (.fence .storeStore .system) [] := fixture storeStore
theorem systemSC : scalars (.fence .seqCst .system) [.mfence] := fixture sc
theorem loadFence : scalars (.fence .acquire .dma) [.lfence] := fixture dmaLoad
theorem storeFence : scalars (.fence .release .dma) [.sfence] := fixture dmaStore
theorem fullFence : scalars (.fence .acqRel .dma) [.mfence] := fixture dmaBoth
theorem cpuRelax : scalars .cpuRelax [.pause] := fixture pause
theorem globalBarrier : yields .globalBarrier [.rel .call (.runtime "rt_global_barrier")] :=
  fixture barrier
theorem ioEmit : yields (.ioEmit .r8) [.scalar (mov .rdi .r8), .rel .call (.runtime "rt_io_emit")] :=
  fixture output


theorem atomicRead : scalars (.atomicLoad .u8 .relaxed .rdx .rax 0)
    [.mem .zx .u8 .rdx .rax 0] := fixture load8
theorem atomicWrite : scalars (.atomicStore .u64 .seqCst .rax 0 .rdx)
    [mov .r11 .rdx, .mem .swap .u64 .r11 .rax 0] := fixture store64
theorem swap : scalars (.atomicRmw .xchg .u8 .acqRel .rdx .rax 0 .rdx)
    [.mem .swap .u8 .rdx .rax 0, .rr .zx .u8 .rdx .rdx] := fixture exchange
theorem lockedAdd : scalars (.atomicRmw .add .u64 .relaxed .rdx .rax 0 .rdx)
    [.mem .xadd .u64 .rdx .rax 0] := fixture fetchAdd
theorem lockedSub : scalars (.atomicRmw .sub .u16 .release .rdx .rax 0 .rdx)
    [.group .neg .rdx, .mem .xadd .u16 .rdx .rax 0, .rr .zx .u16 .rdx .rdx] := fixture fetchSub
theorem lockedAnd : scalars (.atomicRmw .and .u64 .seqCst .rax .rdi 0 .rdx)
    [.mem .mov .u64 .rax .rdi 0, mov .r11 .rax, .rr .band .u64 .r11 .rdx,
     .mem .cas .u64 .r11 .rdi 0, .jne 0xf3] := fixture fetchAnd
theorem lockedOr : scalars (.atomicRmw .or .u32 .acquire .rax .rdi 0 .rdx)
    [.mem .mov .u32 .rax .rdi 0, mov .r11 .rax, .rr .bor .u32 .r11 .rdx,
     .mem .cas .u32 .r11 .rdi 0, .jne 0xf3, .rr .mov .u32 .rax .rax] := fixture fetchOr
theorem lockedXor : scalars (.atomicRmw .xor .u8 .acqRel .r8 .rax 0 .rcx)
    [X86.push .rax, X86.push .rcx, X86.push .rcx, mov .rcx .rax, .mem .zx .u8 .rax .rcx 0,
     mov .r11 .rax, .mem .bxor .u8 .r11 .rsp 8, .mem .cas .u8 .r11 .rcx 0, .jne 0xf1,
     X86.pop .rcx, X86.pop .r11, .rr .zx .u8 .r8 .rax, X86.pop .rax] := fixture fetchXor
theorem compareSwap : scalars (.atomicCas .u64 .seqCst .rax .rcx .rdi 0 .rax .rdx)
    [.mem .cas .u64 .rdx .rdi 0, .setcc .eq .rcx, .rr .zx .u8 .rcx .rcx] :=
  fixture EncodeX86Tests.cas
theorem comparePair : scalars (.atomicCas128 .seqCst .r8 .r12 16)
    [.cas128 .r12 16, .setcc .eq .r8, .rr .zx .u8 .r8 .r8] := fixture pair

theorem sseMov : yields (.movXmm .v128 .xmm8 .xmm15)
    [.vector (.mov .v128 .xmm8 .xmm15)] := fixture sseCopy
theorem sseLoad : yields (.loadVec .v128 .xmm11 .rsp 16)
    [.vector (.load .v128 .xmm11 .rsp 16)] := fixture sseRead
theorem sseStore : yields (.storeVec .v128 .rax 0 .xmm0)
    [.vector (.store .v128 .xmm0 .rax 0)] := fixture sseWrite
theorem vexMov : yields (.movXmm .v256 .xmm1 .xmm2)
    [.vector (.mov .v256 .xmm1 .xmm2)] := fixture vexCopy
theorem vexLoad : yields (.loadVec .v256 .xmm9 .r13 0)
    [.vector (.load .v256 .xmm9 .r13 0)] := fixture vexRead
theorem vexStore : yields (.storeVec .v256 .r12 32 .xmm15)
    [.vector (.store .v256 .xmm15 .r12 32)] := fixture vexWrite
theorem evexMov : yields (.movXmm .v512 .xmm10 .xmm13)
    [.vector (.mov .v512 .xmm10 .xmm13)] := fixture evexCopy
theorem evexLoad : yields (.loadVec .v512 .xmm12 .r13 8)
    [.vector (.load .v512 .xmm12 .r13 8)] := fixture evexRead
theorem evexStore : reads [0x62,0xf1,0x7e,0x48,0x7f,0x08]
    [.vector (.store .v512 .xmm1 .rax 0)] := rfl
theorem vecOut : yields (.storePrivateVec .v256 0 .xmm8)
    [.vector (.store .v256 .xmm8 .rbp (-32))] := fixture vecSpill
theorem vecIn : yields (.loadPrivateVec .v128 0 .xmm7)
    [.vector (.load .v128 .xmm7 .rbp (-16))] := fixture vecReload

-- A complete prefix must never hide an incomplete suffix.
theorem shortRex : rejects [0xc3,0x48] := rfl
theorem shortEscape : rejects [0x0f] := rfl
theorem shortModRM : rejects [0x48,0x8b] := rfl
theorem shortSib : rejects [0x48,0x8b,0x04] := rfl
theorem shortDisp8 : rejects [0x48,0x8b,0x45] := rfl
theorem shortDisp32 : rejects [0x48,0x8b,0x80,1,2,3] := rfl
theorem shortImm : rejects [0x48,0x83,0xfb] := rfl
theorem shortAbs : rejects [0x49,0xbd,1,2,3,4,5,6,7] := rfl
theorem shortBranch : rejects [0x75] := rfl
theorem shortRel : rejects [0xe8,0,0,0] [⟨1,.func 0,-4⟩] := rfl
theorem shortVex : rejects [0xc4,0xe1,0x7d] := rfl
theorem shortEvex : rejects [0x62,0x51,0x7d,0x48,0x6f] := rfl
theorem unknown : rejects [0x06] := rfl
theorem unknownEscape : rejects [0x0f,0xff,0xc0] := rfl
theorem unknownGroup : rejects [0x48,0xf7,0xc8] := rfl
theorem invalidLock : rejects [0xf0,0x48,0x8b,0xc1] := rfl
theorem missingLock : rejects [0x48,0x0f,0xc1,0x10] := rfl
theorem badVex : rejects [0xc4,0xe1,0x7e,0x6f,0xca] := rfl
theorem badEvex : rejects [0x62,0x51,0x7d,0x49,0x6f,0xd5] := rfl

-- Without REX, byte registers 4–7 name AH through BH, outside the GPR model.
theorem highStore : rejects [0x88,0x37] := rfl
theorem highSource : rejects [0x0f,0xb6,0xc4] := rfl
theorem highDest : rejects [0x0f,0x94,0xc7] := rfl
theorem highShift : rejects [0xd2,0xe5] := rfl
theorem doubleRex : rejects [0x40,0x40,0x88,0x37] := rfl
theorem redundantRex : rejects [0x40,0x88,0x10] := rfl

theorem strayFixup : rejects [] [⟨0,.func 1,-4⟩] := rfl
theorem nonReloc : rejects [0xc3] [⟨0,.func 1,-4⟩] := rfl
theorem absent : rejects [0xe8,0,0,0,0] := rfl
theorem wrongPosition : rejects [0xe8,0,0,0,0] [⟨2,.func 9,-4⟩] := rfl
theorem wrongAddend : rejects [0xe8,0,0,0,0] [⟨1,.func 9,0⟩] := rfl
theorem wrongCallKind : rejects [0xe8,0,0,0,0] [⟨1,.static 1 0,-4⟩] := rfl
theorem wrongBranchKind : rejects [0x0f,0x84,0,0,0,0] [⟨2,.func 9,-4⟩] := rfl
theorem wrongLeaKind : rejects [0x48,0x8d,0x05,0,0,0,0] [⟨3,.pc (7,2),-4⟩] := rfl
theorem dirtyField : rejects [0xe8,0,1,0,0] [⟨1,.func 9,-4⟩] := rfl
theorem duplicate : rejects [0xe8,0,0,0,0] [⟨1,.func 9,-4⟩,⟨1,.func 9,-4⟩] := rfl
theorem outOfOrder : rejects [0xe9,0,0,0,0,0xe8,0,0,0,0]
    [⟨6,.func 9,-4⟩,⟨1,.pc (7,2),-4⟩] := rfl

end LambekBackend.DecodeX86Checks
