import LambekBackend.Native.LowerRV32
import LambekOracles.Elf32

namespace RiscVRuntime
open LambekSpec LambekBackend LambekOracles LowerRV32

def names : List (Nat × String) :=
  [(0,"_start"), (1,"rt_exit"), (3,"rt_io_emit"), (7,"rt_alloc_aligned"), (9,"rt_free_cell")]

private def branch (c : RV32Cond) (x y : RV32Reg) (label : Nat) : NativeInstr :=
  .rv (.symBranch c x y (.label label))

private def host (op : Nat) : Code :=
  imm .a0 op ++ emit [.slli .x0 .x0 31, .ebreak, .srai .x0 .x0 7]

private def boot (cfg : BoardConfig) (main : FuncId) (mmio : Option Nat) : List NativeBlock :=
  [⟨0, imm .sp cfg.stackTop ++ imm .t0 cfg.sramBase ++
     emit [.addi .t1 .t0 16, .store .sw .t0 .t1 0, .addi .a0 .x0 0] ++
     (match mmio with | some addr => imm .a1 addr | none => []) ++
     [.rv (.symJal .ra (.func main))]⟩,
   ⟨1, (if cfg.ioMode == .semihosting then
      imm .t0 0x20026 ++ emit [.addi .sp .sp (-16), .store .sw .sp .t0 0,
        .store .sw .sp .a0 4, .addi .a1 .sp 0] ++ host 0x20
    else []) ++ [raw (.jal .x0 0)]⟩]

private def io (mode : IoMode) : List NativeBlock :=
  [⟨3, emit [.addi .sp .sp (-16), .addi .a1 .sp 14, .addi .t0 .x0 10,
     .store .sb .a1 .x0 1, .store .sb .a1 .t0 0]⟩,
   ⟨4, emit [.remu .t1 .a0 .t0, .divu .a0 .a0 .t0, .addi .t1 .t1 48,
     .addi .a1 .a1 (-1), .store .sb .a1 .t1 0] ++ [branch .ne .a0 .x0 4]⟩] ++
  (match mode with
   | .semihosting => [⟨5, host 4⟩]
   | .uartRp2350 =>
     [⟨5, imm .t2 0x40070000⟩,
      ⟨6, emit [.load .lw .t1 .t2 24, .andi .t1 .t1 32] ++ [branch .ne .t1 .x0 6] ++
        emit [.load .lbu .t1 .a1 0, .store .sw .t2 .t1 0, .addi .a1 .a1 1] ++
        [branch .ne .t1 .t0 6]⟩]) ++
  [⟨10, emit [.addi .sp .sp 16, .jalr .x0 .ra 0]⟩]

private def alloc (cfg : BoardConfig) : List NativeBlock :=
  [⟨7, [branch .eq .a0 .x0 8, branch .eq .a1 .x0 8] ++
     emit [.addi .t0 .a1 (-1), .and .t1 .a1 .t0] ++ [branch .ne .t1 .x0 8] ++
     imm .t2 cfg.sramBase ++ emit [.load .lw .t1 .t2 0, .add .t3 .t1 .t0] ++
     [branch .ltu .t3 .t1 8] ++ emit [.sub .t0 .x0 .a1, .and .t3 .t3 .t0, .add .t1 .t3 .a0] ++
     [branch .ltu .t1 .t3 8] ++ imm .t0 (cfg.stackTop - 4096) ++ [branch .geu .t1 .t0 8] ++
     emit [.store .sw .t2 .t1 0, .addi .a0 .t3 0, .jalr .x0 .ra 0]⟩,
   ⟨8, imm .a0 0⟩,
   ⟨9, [raw (.jalr .x0 .ra 0)]⟩]

def assemble (cfg : BoardConfig) (main : FuncId) (mmio : Option Nat := none) :
    Except String (List (PC × Nat) × RV32Chunk) := do
  let blocks ← Phys.rv32Relax (boot cfg main mmio ++ io cfg.ioMode ++ alloc cfg)
  let (_,pcs,_,chunk) ← Phys.rv32func ⟨0,⟨0,16,[],false⟩,blocks⟩
  return (pcs,chunk)

end RiscVRuntime
