import LinuxSyscallsArm32
import LambekBackend.DecodeArm32

namespace LinuxSyscallsArm32.Tests
open LambekBackend

private def requiredSymbols :=
  ["_start", "rt_exit", "rt_has_feat", "rt_udivmod", "rt_sdivmod",
   "rt_alloc_aligned", "rt_free_cell", "rt_io_emit", "rt_read_fd", "rt_write_fd",
   "rt_mono_nanos", "rt_futex_wait_eq", "rt_global_barrier", "rt_spawn", "rt_join",
   "memset", "memcpy", "memmove", "memcmp", "rt_argc", "rt_argv", "rt_getenv",
   "rt_mmap_ro", "rt_munmap"]

#guard nativeBundle.symbols.map Prod.fst == requiredSymbols
#guard lookupNativeSymbol "_start" == some 0
#guard requiredSymbols.all fun key => (lookupNativeSymbol key).any fun off =>
  off % 4 == 0 && off < nativeBundle.bytes.length
#guard nativeBundle.bytes == nativeStubs.flatMap RtStub.bytes
#guard nativeStubs.filterMap RtStub.callMainRelocOff == [nativeBundle.mainCallPatchOff]
#guard nativeBundle.mainCallPatchOff % 4 == 0
#guard decodeArm32Bytes ((nativeBundle.bytes.drop nativeBundle.mainCallPatchOff).take 4) == some (.bl 0)

private def code := (decodeArm32Stream nativeBundle.bytes).getD []
#guard code.length * 4 == nativeBundle.bytes.length
#guard (encodeArm32Words code).toOption == some nativeBundle.bytes

-- Check completeness as well as the four rotations and register dependencies.
#guard nativeBssSites.map Prod.snd == [4,8,12,4,4,8,12]
#guard nativeBssSites.map Prod.fst == code.zipIdx.filterMap fun (i,k) =>
  match i with | .addPcImm .. => some (4*k) | _ => none
#guard nativeBssSites.all fun (off,slot) =>
  let is := (code.drop (off / 4)).take 4
  match is with
  | .addPcImm r 4 0 :: rest =>
    off % 4 == 0 && [0,4,8,12].contains slot &&
      rest == [8,12,0].map fun k => Arm32Instr.addImm .al (.val r) (.val r) k 0
  | _ => false

private def syscalls (nr : Option Nat) : List Arm32Instr → Option (List Nat)
  | [] => some []
  | .movImm .al .r7 k b :: rest => syscalls (some (Arm32.ror32 b (2*k))) rest
  | .orrImm .r7 .r7 k b :: rest => do
    syscalls (some ((← nr) ||| Arm32.ror32 b (2*k))) rest
  | .svc 0 :: rest => do return (← nr) :: (← syscalls none rest)
  | .svc _ :: _ => none
  | _ :: rest => syscalls none rest

#guard syscalls none code ==
  some [389,248,192,91,4,3,4,263,240,389,192,125,120,91,1,240,91,322,19,192,6,91]

private def stub (name : String) : List Arm32Instr :=
  match nativeStubs.find? (·.name == name) with
  | none => []
  | some s => (decodeArm32Stream s.bytes).getD []

-- A32 BL measures from PC + 8. Every internal call must land at the
-- first word of the intended stub, even when its displacement is negative.
private def calls (name : String) := (stub name).zipIdx.filterMap fun (i,k) =>
  match i with
  | .bl d => some (Int.ofNat ((lookupNativeSymbol name).getD 0 + 4*k + 8) + 4*d)
  | _ => none

#guard ["rt_sdivmod","rt_io_emit"].all fun s =>
  calls s == (lookupNativeSymbol "rt_udivmod").toList.map Int.ofNat
#guard ["rt_spawn","rt_join"].all fun s =>
  calls s == (lookupNativeSymbol "memcpy").toList.map Int.ofNat
#guard stub "rt_has_feat" == [.movImm .al .r0 0 0, .bx .lr]

#guard code.all fun i => match i with
  | .pushMask m | .popMask m =>
    ((List.range 16).filter fun k => m.testBit k).length % 2 == 0
  | _ => true

#guard stub "rt_global_barrier" ==
  [.pushMask 0x4080, .movImm .al .r0 0 8, .movImm .al .r1 0 0,
   .movImm .al .r7 12 1, .orrImm .r7 .r7 0 0x85, .svc 0, .popMask 0x4080,
   .cmpImm .r0 0 0, .bCond .ge 0, .bkpt 0, .bx .lr]
#guard ((stub "rt_spawn").dropWhile (· != .movImm .al .r0 0 1)).take 10 ==
  [.movImm .al .r0 0 1, .strImm .w32 true .r0 (.val .r4) 0,
   .movImm .al .r0 8 0x25, .orrImm .r0 .r0 12 0xf,
   .ldrImm .w32 true .r1 (.val .r4) 4, .addReg .r1 .r4 .r1,
   .movImm .al .r2 0 0, .movImm .al .r3 0 0, .movImm .al .r7 0 120, .svc 0]
#guard List.isSuffixOf
  [.blx .r12, .movImm .al .r12 0 0, .dmbCp15 .r12, .movImm .al .r0 0 0,
   .movImm .al .r7 0 1, .svc 0, .bkpt 0] (stub "rt_spawn")
#guard ((stub "rt_join").drop 4).take 4 ==
  [.ldrImm .w32 true .r2 (.val .r4) 0, .movImm .al .r12 0 0, .dmbCp15 .r12, .cmpImm .r2 0 0]

end LinuxSyscallsArm32.Tests
