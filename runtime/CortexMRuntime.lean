import LambekBackend.Native.LowerThumb2
import LambekOracles.Elf32

namespace CortexMRuntime
open LambekSpec LambekBackend LambekOracles LowerThumb2

-- Only public block labels become ELF function symbols.
def names : List (Nat × String) :=
  [(0,"Reset_Handler"), (1,"rt_exit"), (2,"Default_Handler"), (3,"rt_io_emit"),
   (7,"rt_alloc_aligned"), (9,"rt_free_cell")]

private def branch (c : T2Cond) (label : Nat) : NativeInstr :=
  .t2 (.symCond c (.label label))

private def boot (cfg : BoardConfig) (main : FuncId) (mmio : Option Nat) : List NativeBlock :=
  -- Fall through to rt_exit with the return value still in r0.
  [⟨0, imm .r1 cfg.sramBase ++ emit [.addImm12 .r2 .r1 8, .strImm12 .w32 .r2 (.val .r1) 0,
    .movw .r0 0] ++ (match mmio with | some addr => imm .r1 addr | none => []) ++
     [.t2 (.symBranch true (.func main))]⟩,
   ⟨1, if cfg.ioMode == .semihosting then
      emit [.subSpImm12 8, .strImm12 .w32 .r0 .sp 4] ++ imm .r2 0x20026 ++
      emit [.strImm12 .w32 .r2 .sp 0, .movReg16 (.val .r1) .sp, .movw .r0 0x20, .bkpt 0xab]
    else [.t2 (.symBranch false (.label 2))]⟩,
   ⟨2, [raw .wfe, .t2 (.symBranch false (.label 2))]⟩]

private def io (mode : IoMode) : List NativeBlock :=
  -- Build up to ten digits backwards before LF and NUL.
  [⟨3, emit [.subSpImm12 16, .movReg16 (.val .r1) .sp, .addImm12 .r1 .r1 14,
     .movw .r2 10, .movw .r3 0, .strImm12 .b8 .r3 (.val .r1) 1,
     .strImm12 .b8 .r2 (.val .r1) 0]⟩,
   ⟨4, emit [.udiv .r3 .r0 .r2, .mls .r0 .r3 .r2 .r0, .addImm12 .r0 .r0 48,
     .subImm12 .r1 .r1 1, .strImm12 .b8 .r0 (.val .r1) 0, .movReg16 (.val .r0) (.val .r3),
     .cmpImm8 .r0 0] ++ [branch .ne 4]⟩] ++
  (match mode with
   | .semihosting => [⟨5, emit [.movw .r0 4, .bkpt 0xab]⟩]
   | .uartRp2350 =>
     -- UARTFR.TXFF gates each write to UARTDR, including the final LF.
     [⟨5, imm .r2 0x40070000⟩,
      ⟨6, emit [.ldrImm12 .w32 .r3 (.val .r2) 24, .ubfx .r3 .r3 5 1, .cmpImm8 .r3 0] ++
        [branch .ne 6] ++ emit [.ldrImm12 .b8 .r0 (.val .r1) 0, .strImm12 .w32 .r0 (.val .r2) 0,
         .addImm12 .r1 .r1 1, .cmpImm8 .r0 10] ++ [branch .ne 6]⟩]) ++
  [⟨10, emit [.addSpImm12 16, .bx .lr]⟩]

private def alloc (cfg : BoardConfig) : List NativeBlock :=
  -- r0 = bytes, r1 = alignment. Commit only after both checked additions.
  [⟨7, [raw (.cmpImm8 .r0 0), branch .eq 8, raw (.cmpImm8 .r1 0), branch .eq 8] ++
     emit [.subImm12 .r2 .r1 1, .andReg .r3 .r1 .r2, .cmpImm8 .r3 0] ++ [branch .ne 8] ++
     imm .r12 cfg.sramBase ++ emit [.ldrImm12 .w32 .r3 (.val .r12) 0, .addsReg .r3 .r3 .r2] ++
     [branch .cs 8] ++ emit [.mvnReg .r2 .r2, .andReg .r1 .r3 .r2, .addsReg .r3 .r1 .r0] ++
     [branch .cs 8] ++ imm .r2 (cfg.stackTop - 4096) ++ [raw (.cmpReg .r3 .r2), branch .cs 8] ++
     emit [.strImm12 .w32 .r3 (.val .r12) 0, .movReg16 (.val .r0) (.val .r1), .bx .lr]⟩,
   ⟨8, imm .r0 0⟩,
   ⟨9, [raw (.bx .lr)]⟩]

def assemble (cfg : BoardConfig) (main : FuncId) (mmio : Option Nat := none) :
    Except String (List (PC × Nat) × T2Chunk) := do
  let blocks ← Phys.t2Relax (boot cfg main mmio ++ io cfg.ioMode ++ alloc cfg)
  let (_,pcs,_,chunk) ← Phys.t2func ⟨0,⟨0,8,[],false⟩,blocks⟩
  return (pcs,chunk)

end CortexMRuntime
