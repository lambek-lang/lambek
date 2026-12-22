import LambekBackend.DecodeRV32

/-! RV32IMA + Zba + Zbb + Zifencei + Zihintpause reference words assembled with
`llvm-mc -triple=riscv32 -mattr=+m,+a,+zba,+zbb,+zihintpause,+zifencei -show-encoding`.
Distinct register numbers (`x3`, `x11`, `x19`) make operand permutations observable. -/
namespace LambekBackend.DecodeRV32Tests
open LambekSpec

def vectors : List (RV32Instr × Nat) :=
  [
    (.lui .x3 0xabcde, 0xabcde1b7), -- lui x3, 0xabcde
    (.lui .x3 0, 0x000001b7), -- lui x3, 0
    (.lui .x3 0xfffff, 0xfffff1b7), -- lui x3, 0xfffff
    (.auipc .x11 0x12345, 0x12345597), -- auipc x11, 0x12345
    (.jal .x3 0, 0x000001ef), -- jal x3, 0
    (.jal .x3 1, 0x002001ef), -- jal x3, 2
    (.jal .x3 (-1), 0xfffff1ef), -- jal x3, -2
    (.jal .x3 12345, 0x072061ef), -- jal x3, 24690
    (.jal .x3 (-12345), 0xf8ff91ef), -- jal x3, -24690
    (.jal .x3 524287, 0x7ffff1ef), -- jal x3, 1048574
    (.jal .x3 (-524288), 0x800001ef), -- jal x3, -1048576
    (.jalr .x3 .x11 0, 0x000581e7), -- jalr x3, 0(x11)
    (.jalr .x3 .x11 2047, 0x7ff581e7), -- jalr x3, 2047(x11)
    (.jalr .x3 .x11 (-2048), 0x800581e7), -- jalr x3, -2048(x11)
    (.bCond .eq .x3 .x11 0, 0x00b18063), -- beq x3, x11, 0
    (.bCond .ne .x3 .x11 1, 0x00b19163), -- bne x3, x11, 2
    (.bCond .lt .x3 .x11 (-1), 0xfeb1cfe3), -- blt x3, x11, -2
    (.bCond .ge .x3 .x11 1234, 0x1ab1d2e3), -- bge x3, x11, 2468
    (.bCond .ltu .x3 .x11 2047, 0x7eb1efe3), -- bltu x3, x11, 4094
    (.bCond .geu .x3 .x11 (-2048), 0x80b1f063), -- bgeu x3, x11, -4096
    (.ebreak, 0x00100073), -- ebreak
    (.load .lb .x3 .x11 (-7), 0xff958183), -- lb x3, -7(x11)
    (.load .lh .x3 .x11 14, 0x00e59183), -- lh x3, 14(x11)
    (.load .lw .x3 .x11 2047, 0x7ff5a183), -- lw x3, 2047(x11)
    (.load .lbu .x3 .x11 (-2048), 0x8005c183), -- lbu x3, -2048(x11)
    (.load .lhu .x3 .x11 0, 0x0005d183), -- lhu x3, 0(x11)
    (.store .sb .x11 .x19 (-7), 0xff358ca3), -- sb x19, -7(x11)
    (.store .sh .x11 .x19 2047, 0x7f359fa3), -- sh x19, 2047(x11)
    (.store .sw .x11 .x19 (-2048), 0x8135a023), -- sw x19, -2048(x11)
    (.addi .x3 .x11 (-123), 0xf8558193), -- addi x3, x11, -123
    (.sltiu .x3 .x11 2047, 0x7ff5b193), -- sltiu x3, x11, 2047
    (.xori .x3 .x11 (-2048), 0x8005c193), -- xori x3, x11, -2048
    (.ori .x3 .x11 0x555, 0x5555e193), -- ori x3, x11, 0x555
    (.andi .x3 .x11 0xff, 0x0ff5f193), -- andi x3, x11, 0xff
    (.slli .x3 .x11 19, 0x01359193), -- slli x3, x11, 19
    (.srli .x3 .x11 31, 0x01f5d193), -- srli x3, x11, 31
    (.srai .x3 .x11 7, 0x4075d193), -- srai x3, x11, 7
    (.slli .x0 .x0 31, 0x01f01013), -- slli x0, x0, 0x1f (RISC-V semihosting prefix)
    (.srai .x0 .x0 7, 0x40705013), -- srai x0, x0, 7 (RISC-V semihosting suffix)
    (.add .x3 .x11 .x19, 0x013581b3), -- add x3, x11, x19
    (.sub .x3 .x11 .x19, 0x413581b3), -- sub x3, x11, x19
    (.sll .x3 .x11 .x19, 0x013591b3), -- sll x3, x11, x19
    (.slt .x3 .x11 .x19, 0x0135a1b3), -- slt x3, x11, x19
    (.sltu .x3 .x11 .x19, 0x0135b1b3), -- sltu x3, x11, x19
    (.xor .x3 .x11 .x19, 0x0135c1b3), -- xor x3, x11, x19
    (.srl .x3 .x11 .x19, 0x0135d1b3), -- srl x3, x11, x19
    (.sra .x3 .x11 .x19, 0x4135d1b3), -- sra x3, x11, x19
    (.or .x3 .x11 .x19, 0x0135e1b3), -- or x3, x11, x19
    (.and .x3 .x11 .x19, 0x0135f1b3), -- and x3, x11, x19
    (.mul .x3 .x11 .x19, 0x033581b3), -- mul x3, x11, x19
    (.mulh .x3 .x11 .x19, 0x033591b3), -- mulh x3, x11, x19
    (.mulhu .x3 .x11 .x19, 0x0335b1b3), -- mulhu x3, x11, x19
    (.div .x3 .x11 .x19, 0x0335c1b3), -- div x3, x11, x19
    (.divu .x3 .x11 .x19, 0x0335d1b3), -- divu x3, x11, x19
    (.rem .x3 .x11 .x19, 0x0335e1b3), -- rem x3, x11, x19
    (.remu .x3 .x11 .x19, 0x0335f1b3), -- remu x3, x11, x19
    (.lrW false false .x3 .x11, 0x1005a1af), -- lr.w x3, (x11)
    (.lrW true false .x3 .x11, 0x1405a1af), -- lr.w.aq x3, (x11)
    (.lrW false true .x3 .x11, 0x1205a1af), -- lr.w.rl x3, (x11)
    (.lrW true true .x3 .x11, 0x1605a1af), -- lr.w.aqrl x3, (x11)
    (.scW false false .x3 .x11 .x19, 0x1935a1af), -- sc.w x3, x19, (x11)
    (.scW true true .x3 .x11 .x19, 0x1f35a1af), -- sc.w.aqrl x3, x19, (x11)
    (.amoW .swap false false .x3 .x11 .x19, 0x0935a1af), -- amoswap.w x3, x19, (x11)
    (.amoW .add true false .x3 .x11 .x19, 0x0535a1af), -- amoadd.w.aq x3, x19, (x11)
    (.amoW .xor false true .x3 .x11 .x19, 0x2335a1af), -- amoxor.w.rl x3, x19, (x11)
    (.amoW .and true true .x3 .x11 .x19, 0x6735a1af), -- amoand.w.aqrl x3, x19, (x11)
    (.amoW .or false false .x3 .x11 .x19, 0x4135a1af), -- amoor.w x3, x19, (x11)
    (.fence .rRw, 0x0230000f), -- fence r, rw
    (.fence .rwW, 0x0310000f), -- fence rw, w
    (.fence .wW, 0x0110000f), -- fence w, w
    (.fence .rwRw, 0x0330000f), -- fence rw, rw
    (.fence .iorw, 0x0ff0000f), -- fence iorw, iorw
    (.fence .pause, 0x0100000f), -- pause
    (.fenceI, 0x0000100f), -- fence.i
    (.sh1add .x3 .x11 .x19, 0x2135a1b3), -- sh1add x3, x11, x19
    (.sh2add .x3 .x11 .x19, 0x2135c1b3), -- sh2add x3, x11, x19
    (.sh3add .x3 .x11 .x19, 0x2135e1b3), -- sh3add x3, x11, x19
    (.clz .x3 .x11, 0x60059193), -- clz x3, x11
    (.ctz .x3 .x11, 0x60159193), -- ctz x3, x11
    (.cpop .x3 .x11, 0x60259193), -- cpop x3, x11
    (.sextB .x3 .x11, 0x60459193), -- sext.b x3, x11
    (.sextH .x3 .x11, 0x60559193), -- sext.h x3, x11
    (.zextH .x3 .x11, 0x0805c1b3), -- zext.h x3, x11
    (.rol .x3 .x11 .x19, 0x613591b3), -- rol x3, x11, x19
    (.ror .x3 .x11 .x19, 0x6135d1b3), -- ror x3, x11, x19
    (.rori .x3 .x11 17, 0x6115d193), -- rori x3, x11, 17
    (.rev8 .x3 .x11, 0x6985d193) -- rev8 x3, x11
  ]

def instructions := vectors.map Prod.fst

#guard vectors.all fun (i, w) =>
  (encodeRV32Word i).toOption == some w && decodeRV32Word w == some i &&
  (encodeRV32Bytes i).toOption == some (encodeBytesNat 4 w) &&
  decodeRV32Bytes (encodeBytesNat 4 w) == some i

#guard ((encodeRV32Words instructions).toOption.bind decodeRV32Stream) == some instructions
#guard decodeRV32Stream [] == some []
#guard (decodeRV32Stream [0x13, 0x00, 0x00, 0x00, 0x00]).isNone
#guard (decodeRV32Bytes []).isNone && (decodeRV32Bytes [0x13, 0x00, 0x00]).isNone

-- Invalid opcodes, invalid funct3 on branch/load/store, nonzero rs2 on lr.w / zext.h,
-- RV64 rev8 (imm12 = 0x6b8), unsupported fence mask, and values >= 2^32 must be rejected.
#guard [0x00000000, 0x00b1a063, 0x00b1b063, 0x0005b183, 0x0005f183,
        0x0135b023, 0x1015a1af, 0x0815c1b3, 0x6b85d193, 0x0440000f,
        0x00000073, 0x100000013].all fun n => (decodeRV32Word n).isNone

private def invalid : List RV32Instr :=
  [.lui .x3 1048576, .auipc .x3 1048576,
   .jal .x3 524288, .jal .x3 (-524289),
   .jalr .x3 .x11 2048, .jalr .x3 .x11 (-2049),
   .bCond .eq .x3 .x11 2048, .bCond .ne .x3 .x11 (-2049),
   .load .lw .x3 .x11 2048, .load .lb .x3 .x11 (-2049),
   .store .sw .x11 .x19 2048, .store .sb .x11 .x19 (-2049),
   .addi .x3 .x11 2048, .sltiu .x3 .x11 (-2049),
   .xori .x3 .x11 2048, .ori .x3 .x11 (-2049), .andi .x3 .x11 2048,
   .slli .x3 .x11 32, .srli .x3 .x11 32, .srai .x3 .x11 32, .rori .x3 .x11 32]

#guard invalid.all fun i => (encodeRV32Word i).toOption.isNone
#guard (encodeRV32Words (.ebreak :: invalid)).toOption.isNone

private def items : List RV32Item :=
  [.word .ebreak, .symJal .ra (.func 4), .symBranch .ne .x3 .x11 (.label 7),
   .symHi20 .t0 (.static 3 8), .symLo12I .addi .t0 .t0 (.static 3 8),
   .symLo12I .lw .a0 .t0 (.runtime "rt"), .symLo12I .jalr .ra .t0 (.extern 0 "f"),
   .symPcrelHi20 .t1 (.pc 9 2), .symPcrelLo12I .t1 .t1 (.pc 9 2)]

private def expected : List RV32Fixup :=
  [⟨4, .jal20, .func 4⟩, ⟨8, .branch12, .label 7⟩,
   ⟨12, .hi20, .static 3 8⟩, ⟨16, .lo12I, .static 3 8⟩,
   ⟨20, .lo12I, .runtime "rt"⟩, ⟨24, .lo12I, .extern 0 "f"⟩,
   ⟨28, .pcrelHi20, .pc 9 2⟩, ⟨32, .pcrelLo12I, .pc 9 2⟩]

#guard match encodeRV32Items items with
  | .error _ => false
  | .ok c => c.fixups == expected && decodeChunkRV32 c == some
    [.ebreak, .jal .ra 0, .bCond .ne .x3 .x11 0, .lui .t0 0, .addi .t0 .t0 0,
     .load .lw .a0 .t0 0, .jalr .ra .t0 0, .auipc .t1 0, .addi .t1 .t1 0]

end LambekBackend.DecodeRV32Tests
