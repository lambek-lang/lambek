import LinuxSyscallsA64
import LambekBackend.DecodeAArch64

namespace LinuxSyscallsA64.Tests
open LambekBackend

#guard requiredSymbols.length == 12
#guard rtBundle.symbols.map Prod.fst == requiredSymbols
#guard requiredSymbols.all (fun name => (lookupSymbol name).isSome)
#guard lookupSymbol "main" == none
#guard lookupSymbol "_start" == some 0
#guard rtBundle.bytes == rtStubs.flatMap RtStub.bytes

-- All local jumps stay within their stub. Only the BL to main may have a
-- zero displacement, and it must be exactly at the recorded relocation.
private def validTargets (patch : Option Nat) (size : Nat) :
    Nat → List A64Instr → Bool
  | _, [] => true
  | pc, i :: rest =>
    let valid := match i with
      | .b d | .bCond _ d | .cbz _ _ d | .cbnz _ _ d =>
        let dest := Int.ofNat pc + d
        d != 0 && dest >= 0 && dest < Int.ofNat size
      | .bl d => d == 0 && patch == some (4 * pc)
      | _ => true
    valid && validTargets patch size (pc + 1) rest

private def covers (off : Nat) : List RtStub → List (String × Nat) → Bool
  | [], [] => off == rtBundle.bytes.length
  | s :: more, (name, pos) :: rest =>
    match decodeStream s.bytes with
    | none => false
    | some is =>
      name == s.name && pos == off && lookupSymbol name == some off &&
      !is.isEmpty && validTargets s.callMainRelocOff is.length 0 is &&
      covers (off + s.bytes.length) more rest
  | _, _ => false

#guard covers 0 rtStubs rtBundle.symbols
#guard rtStubs.filterMap RtStub.callMainRelocOff == [rtBundle.mainCallPatchOff]
#guard rtBundle.mainCallPatchOff % 4 == 0
#guard rtBundle.mainCallPatchOff + 4 <= (lookupSymbol "rt_exit").getD 0
#guard decodeBytes ((rtBundle.bytes.drop rtBundle.mainCallPatchOff).take 4) == some (.bl 0)

#guard (decodeStream rtBundle.bytes).isSome
#guard (encodeWords ((decodeStream rtBundle.bytes).getD [])).toOption == some rtBundle.bytes

-- Check the syscall selector at every SVC, including the distinct process
-- and thread exits and the two cleanup paths for the thread mapping.
private def syscalls : List A64Instr → Option (List Nat)
  | [] => some []
  | .movz .w64 (.reg .x8) n 0 :: .svc 0 :: rest => (syscalls rest).map (n :: ·)
  | .svc _ :: _ => none
  | _ :: rest => syscalls rest

#guard (decodeStream rtBundle.bytes).bind syscalls ==
  some [283, 94, 94, 222, 215, 64, 63, 64, 113, 98, 283, 222, 220, 215, 93, 98, 215]

private def instructions (stubs : List RtStub) (name : String) : List A64Instr :=
  match stubs.find? (fun s => s.name == name) with
  | none => []
  | some s => (decodeStream s.bytes).getD []

private def checkSync (stubs : List RtStub) (stackPages : Nat) : Bool :=
  let code := instructions stubs
  let spawn := code "rt_spawn"
  let join := code "rt_join"
  -- Both entry points register before calling main. Only the barrier must trap on error.
  List.isSuffixOf
    [.movz .w64 (.reg .x0) 16 0, .orrReg .w64 (.reg .x1) .xzr .xzr,
     .movz .w64 (.reg .x8) 283 0, .svc 0] ((code "_start").takeWhile (· != .bl 0)) &&
  code "rt_global_barrier" ==
    [.movz .w64 (.reg .x0) 8 0, .orrReg .w64 (.reg .x1) .xzr .xzr,
     .movz .w64 (.reg .x8) 283 0, .svc 0, .subsImm .w64 .xzr (.reg .x0) 0 false,
     .bCond .ge 2, .brk 0, .ret .x30] &&
  -- CLONE_CHILD_CLEARTID with live = 1, tls in x3 and child_tid in x4.
  ((spawn.dropWhile (· != .movz .w32 (.reg .x0) 1 0)).take 10) ==
    [.movz .w32 (.reg .x0) 1 0, .strUoff .w32 (.reg .x0) (.reg .x19) 0,
     .movz .w64 (.reg .x0) 0x0f00 0, .movk .w64 (.reg .x0) 0x25 1,
     .addImm .w64 (.reg .x1) (.reg .x19) stackPages true,
     .orrReg .w64 (.reg .x2) .xzr .xzr, .orrReg .w64 (.reg .x3) .xzr .xzr,
     .orrReg .w64 (.reg .x4) .xzr (.reg .x19), .movz .w64 (.reg .x8) 220 0, .svc 0] &&
  List.isSuffixOf
    [.dmb .ish, .orrReg .w64 (.reg .x0) .xzr .xzr, .movz .w64 (.reg .x8) 93 0, .svc 0, .brk 0] spawn &&
  !spawn.contains (.stlr .w32 (.reg .x0) (.reg .x19)) &&
  -- CBZ skips the entire wait loop. FUTEX_WAIT uses the unchanged observed w2.
  ((join.dropWhile (· != .ldar .w32 (.reg .x2) (.reg .x19))).take 10) ==
    [.ldar .w32 (.reg .x2) (.reg .x19), .cbz .w32 (.reg .x2) 9,
     .orrReg .w64 (.reg .x0) .xzr (.reg .x19), .movz .w64 (.reg .x1) 0 0,
     .orrReg .w64 (.reg .x3) .xzr .xzr, .orrReg .w64 (.reg .x4) .xzr .xzr,
     .orrReg .w64 (.reg .x5) .xzr .xzr, .movz .w64 (.reg .x8) 98 0, .svc 0, .b (-9)]

#guard checkSync rtStubs 16
#guard checkSync nativeStubs 0x820

#guard nativeBundle.symbols.map Prod.fst ==
  ["_start", "rt_exit", "rt_init_feats", "rt_has_feat", "rt_alloc_aligned", "rt_free_cell",
   "rt_io_emit", "rt_read_fd", "rt_write_fd", "rt_mono_nanos", "rt_futex_wait_eq",
   "rt_global_barrier", "rt_spawn", "rt_join", "memset", "memcpy", "memmove", "memcmp",
   "rt_argc", "rt_argv", "rt_getenv", "rt_mmap_ro", "rt_munmap"]
#guard nativeBundle.bytes == nativeStubs.flatMap RtStub.bytes
#guard nativeStubs.filterMap RtStub.callMainRelocOff == [nativeBundle.mainCallPatchOff]
#guard decodeBytes ((nativeBundle.bytes.drop nativeBundle.mainCallPatchOff).take 4) == some (.bl 0)
#guard nativeBssSites.map Prod.snd == [8, 16, 24, 0, 0, 8, 8, 16, 24]
#guard nativeBssSites.all fun (off, slot) =>
  let base := if slot == 0 then A64Reg.x1 else .x4
  decodeBytes ((nativeBundle.bytes.drop off).take 4) == some (.adrp (.reg base) 0)

-- Check every word independently of the decoder. Reject the CAS/CASP
-- and atomic memory operation (including SWP) encoding classes.
private def baseline : List UInt8 → Bool
  | [] => true
  | a :: b :: c :: d :: rest =>
    let w := LambekSpec.decodeBytesNat [a, b, c, d]
    (w &&& 0x3f207c00) != 0x08207c00 && (w &&& 0x3b200c00) != 0x38200000 && baseline rest
  | _ => false

#guard baseline nativeBundle.bytes

private def nativeCode := (decodeStream nativeBundle.bytes).getD []

#guard (encodeWords nativeCode).toOption == some nativeBundle.bytes
#guard syscalls nativeCode ==
  some [283, 94, 222, 215, 64, 63, 64, 113, 98, 283, 222, 226, 220, 215, 93, 98, 215,
        56, 62, 222, 57, 215]

end LinuxSyscallsA64.Tests
