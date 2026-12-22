import LambekBackend.EncodeArm32
import Lean.Elab.Term
import Lean.ToExpr

/-! Freestanding Linux ARM EABI. All code is A32, including the entry point
and the child thunk. Offsets exported to the linker count bytes. -/
namespace LinuxSyscallsArm32
open LambekBackend

def SYS_exit := 1
def SYS_read := 3
def SYS_write := 4
def SYS_close := 6
def SYS_lseek := 19
def SYS_munmap := 91
def SYS_clone := 120
def SYS_mprotect := 125
def SYS_mmap2 := 192
def SYS_futex := 240
def SYS_exit_group := 248
def SYS_clock_gettime := 263
def SYS_openat := 322
def SYS_membarrier := 389

structure RtStub where
  name : String
  bytes : List UInt8
  callMainRelocOff : Option Nat
  bss : List (Nat × Nat)

structure RtBundle where
  bytes : List UInt8
  symbols : List (String × Nat)
  mainCallPatchOff : Nat
  bss : List (Nat × Nat)

-- Local labels and global entries share a word-addressed layout. A32
-- branches read PC two words ahead of the instruction being encoded.
private inductive Part where
  | code (is : List Arm32Instr)
  | label (name : String)
  | jump (c : Arm32Cond) (name : String)
  | call (name : String)
  | bss (rd : Arm32ValReg) (slot : Nat)
  | main

private def Part.width : Part → Nat
  | .code is => is.length
  | .label _ => 0
  | .bss .. => 4
  | _ => 1

private abbrev Stub := String × List Part
private abbrev Labels := List (String × Nat)

private def assembleStub (entries : Labels) (name : String) (parts : List Part) :
    Except String RtStub := do
  let some start := entries.lookup name | throw s!"missing stub {name}"
  let mut labels := entries
  let mut pc := start
  for p in parts do
    if let .label key := p then
      if (labels.lookup key).isSome then throw s!"duplicate label {key}"
      labels := (key,pc) :: labels
    pc := pc + p.width
  pc := start
  let mut rev := []
  let mut bss := []
  let mut patch := none
  for p in parts do
    let off := (pc - start) * 4
    let is ← match p with
      | .code is => pure is
      | .label _ => pure []
      | .main =>
        patch := some off
        pure [.bl 0]
      | .bss rd slot =>
        bss := (off,slot) :: bss
        pure ([3,2,1,0].map fun k => (Arm32Item.symPcAdd k rd (.label 0)).placeholder)
      | .jump c key =>
        let some dest := labels.lookup key | throw s!"unknown branch target {key}"
        let d := Int.ofNat dest - (pc + 2)
        pure [if c == .al then .b d else .bCond c d]
      | .call key =>
        let some dest := entries.lookup key | throw s!"unknown callee {key}"
        pure [.bl (Int.ofNat dest - (pc + 2))]
    rev := is.reverseAux rev
    pc := pc + p.width
  return ⟨name, ← encodeArm32Words rev.reverse, patch, bss.reverse⟩

private def mov (d s : Arm32ValReg) : Arm32Instr := .movReg .al (.val d) (.val s)
private def imm (r : Arm32ValReg) (n : Nat) : Arm32Instr := .movImm .al r 0 n
private def cmp (r : Arm32ValReg) (n : Nat) : Arm32Instr := .cmpImm r 0 n
private def add (d s : Arm32ValReg) (n : Nat) : Arm32Instr := .addImm .al (.val d) (.val s) 0 n
private def sub (d s : Arm32ValReg) (n : Nat) : Arm32Instr := .subImm (.val d) (.val s) 0 n
private def load (d b : Arm32ValReg) (n : Nat) : Arm32Instr := .ldrImm .w32 true d (.val b) n
private def store (d b : Arm32ValReg) (n : Nat) : Arm32Instr := .strImm .w32 true d (.val b) n

private def constant (r : Arm32ValReg) (n : Nat) : List Arm32Instr := Id.run do
  if let some (k,v) := Arm32.encodeRotImm8 n then return [.movImm .al r k v]
  let mut is := []
  for lane in [3,2,1,0] do
    let b := (n >>> (8*lane)) % 256
    let rot := (16-4*lane) % 16
    if b != 0 then
      is := (if is.isEmpty then Arm32Instr.movImm .al r rot b else .orrImm r r rot b) :: is
  return is.reverse

private def syscall (nr : Nat) : List Arm32Instr := constant .r7 nr ++ [.svc 0]
private def save7 : Arm32Instr := .pushMask 0x4080  -- r7, lr
private def restore7 : Arm32Instr := .popMask 0x4080
private def ret : Arm32Instr := .bx .lr

private def start : Stub := ("_start", [
  .code [.ldrImm .w32 true .r0 .sp 0],
  .bss .r3 4, .code [store .r0 .r3 0, .addImm .al (.val .r1) .sp 0 4],
  .bss .r3 8, .code [store .r1 .r3 0, add .r1 .r1 4, .addRegLsl .r1 .r1 .r0 2],
  .bss .r3 12, .code ([store .r1 .r3 0, imm .r0 16, imm .r1 0] ++ syscall SYS_membarrier),
  .main, .jump .al "rt_exit"])

-- Align the highest set bits. Each trial consumes one quotient bit.
-- SUBS leaves the old remainder in r0 until the unsigned comparison succeeds.
private def udivmod : Stub := ("rt_udivmod", [
  .code [.cmpReg .r0 .r1], .jump .cc "small",
  .code [cmp .r1 1], .jump .eq "one",
  .code [.clz .r2 .r1, .clz .r3 .r0, .subReg .r2 .r2 .r3,
         .lslReg .r1 .r1 .r2, imm .r3 0],
  .label "bit",
  .code [.subsReg .r12 .r0 .r1, .movReg .cs (.val .r0) (.val .r12),
         .lslImm .r3 .r3 1, .addImm .cs (.val .r3) (.val .r3) 0 1,
         .lsrImm .r1 .r1 1, .subsImm .r2 .r2 0 1],
  .jump .cs "bit",
  .code [mov .r1 .r0, mov .r0 .r3, ret],
  .label "small", .code [mov .r1 .r0, imm .r0 0, ret],
  .label "one", .code [imm .r1 0, ret]])

-- (x XOR mask) - mask conditionally negates modulo 2^32. In particular
-- abs(INT_MIN) is 0x80000000 and the quotient mask for INT_MIN / -1 is zero.
private def negateIf (x mask : Arm32ValReg) : List Arm32Instr :=
  [.eorReg x x mask, .subReg x x mask]

private def sdivmod : Stub := ("rt_sdivmod", [
  .code ([.pushMask 0x4070, .asrImm .r4 .r0 31, .asrImm .r5 .r1 31] ++
    negateIf .r0 .r4 ++ negateIf .r1 .r5 ++ [.eorReg .r5 .r4 .r5]),
  .call "rt_udivmod",
  .code (negateIf .r0 .r5 ++ negateIf .r1 .r4 ++ [.popMask 0x4070, ret])])

-- Linux preserves r1 (the raw length) across mmap2. Carry detects
-- precisely [-4095,-1], including when successful addresses have bit 31 set.
private def checkMap : List Arm32Instr :=
  [.movImm .al .r12 12 15, .orrImm .r12 .r12 0 255, .addsReg .r12 .r0 .r12]

private def mapRW : List Arm32Instr :=
  [imm .r0 0, imm .r2 3, imm .r3 34, .mvnImm .r4 0 0, imm .r5 0] ++ syscall SYS_mmap2

private def allocAligned : Stub := ("rt_alloc_aligned", [
  .code [.pushMask 0xf0, cmp .r0 0], .jump .eq "fail",
  .code [cmp .r1 0], .jump .eq "fail",
  .code [sub .r2 .r1 1, .tstReg .r2 .r1], .jump .ne "fail",
  .code [.addsImm .r0 .r0 0 8], .jump .cs "fail",
  .code [mov .r6 .r1, .addsReg .r1 .r0 .r1], .jump .cs "fail",
  .code (mapRW ++ checkMap), .jump .cs "fail",
  .code [add .r3 .r0 7, .addReg .r3 .r3 .r6, .rsbImm .r2 .r6 0 0, .andReg .r3 .r3 .r2,
         .strImm .w32 false .r0 (.val .r3) 8, .strImm .w32 false .r1 (.val .r3) 4,
         mov .r0 .r3, .popMask 0xf0, ret],
  .label "fail", .code [imm .r0 0, .popMask 0xf0, ret]])

private def freeCell : Stub := ("rt_free_cell", [
  .code [cmp .r0 0], .jump .eq "done",
  .code ([save7, .ldrImm .w32 false .r1 (.val .r0) 4,
          .ldrImm .w32 false .r0 (.val .r0) 8] ++ syscall SYS_munmap ++ [restore7]),
  .label "done", .code [ret]])

-- r5 anchors the saved registers while SP is rounded down to 16 bytes.
private def ioEmit : Stub := ("rt_io_emit", [
  .code [.pushMask 0x40b0, .movReg .al (.val .r5) .sp, .lsrImm .r4 .r5 4,
         .lslImm .r4 .r4 4, sub .r4 .r4 16, .movReg .al .sp (.val .r4),
         add .r4 .r4 15, imm .r1 10, .strImm .b8 true .r1 (.val .r4) 0],
  .label "digit", .code [imm .r1 10], .call "rt_udivmod",
  .code [add .r1 .r1 48, sub .r4 .r4 1, .strImm .b8 true .r1 (.val .r4) 0, cmp .r0 0],
  .jump .ne "digit",
  .code [mov .r1 .r4, .addImm .al (.val .r2) .sp 0 16, .subReg .r2 .r2 .r1],
  .label "send",
  .code ([imm .r0 1] ++ syscall SYS_write ++ [.addsImm .r12 .r0 0 4]),
  .jump .eq "send", -- -EINTR
  .code [cmp .r0 0], .jump .le "done",
  .code [.addReg .r1 .r1 .r0, .subsReg .r2 .r2 .r0], .jump .ne "send",
  .label "done", .code [.movReg .al .sp (.val .r5), .popMask 0x40b0, ret]])

private def monoNanos : Stub := ("rt_mono_nanos", [
  .code ([save7, .subImm .sp .sp 0 8, imm .r0 1, .movReg .al (.val .r1) .sp] ++
    syscall SYS_clock_gettime ++ [cmp .r0 0]),
  .jump .lt "done",
  .code ([.ldrImm .w32 true .r0 .sp 0, .ldrImm .w32 true .r1 .sp 4] ++
    constant .r2 1000000000 ++ [.mul .r3 .r0 .r2, .addReg .r0 .r3 .r1]),
  .label "done", .code [.addImm .al .sp .sp 0 8, restore7, ret]])

-- r2 remains the observed value. The handle in r4 survives FUTEX_WAIT.
private def futex (op : Nat) : List Arm32Instr :=
  [.pushMask 0x30, imm .r1 op, imm .r3 0, imm .r4 0, imm .r5 0] ++
    syscall SYS_futex ++ [.popMask 0x30]

private def globalBarrier : Stub := ("rt_global_barrier", [
  .code ([save7, imm .r0 8, imm .r1 0] ++ syscall SYS_membarrier ++ [restore7, cmp .r0 0]),
  .jump .ge "done", .code [.bkpt 0], .label "done", .code [ret]])

private def handleBytes := 0x10000
private def guardBytes := 0x1000
private def stackBytes := 0x100000
private def mappingBytes := handleBytes + guardBytes + stackBytes
private def packetOff := 16
private def maxPacket := 65504

private def unmapThread : List Arm32Instr :=
  [mov .r0 .r4, load .r1 .r4 4] ++ syscall SYS_munmap

private def dmb : List Arm32Instr := [imm .r12 0, .dmbCp15 .r12]

-- r4 holds the handle through clone (CLONE_BACKWARDS passes child_tid
-- in r4). Publish live = 1 first so even an immediate join must wait.
private def spawn : Stub := ("rt_spawn", [
  .code ([.pushMask 0x41f0] ++ constant .r3 maxPacket ++ [.cmpReg .r2 .r3]),
  .jump .hi "fail",
  .code ([mov .r6 .r0, mov .r8 .r1, .pushMask 0x0c] ++ constant .r1 mappingBytes ++
    mapRW ++ [.popMask 0x0c] ++ checkMap),
  .jump .cs "fail",
  .code [mov .r4 .r0, store .r1 .r4 4, store .r6 .r4 8, store .r2 .r4 12, cmp .r8 0],
  .jump .eq "guard",
  .code [add .r0 .r4 packetOff, mov .r1 .r8], .call "memcpy",
  .label "guard",
  .code ([.addImm .al (.val .r0) (.val .r4) 8 (handleBytes / 65536)] ++
    constant .r1 guardBytes ++ [imm .r2 0] ++ syscall SYS_mprotect ++ [cmp .r0 0]),
  .jump .lt "unmap",
  .code ([imm .r0 1, store .r0 .r4 0] ++ constant .r0 0x250f00 ++
    [load .r1 .r4 4, .addReg .r1 .r4 .r1, imm .r2 0, imm .r3 0] ++
    syscall SYS_clone ++ [cmp .r0 0]),
  .jump .eq "child", .jump .lt "unmap",
  .code [mov .r0 .r4], .jump .al "restore",
  .label "unmap", .code unmapThread,
  .label "fail", .code [imm .r0 0],
  .label "restore", .code [.popMask 0x41f0, ret],
  -- The kernel installed a fresh stack. Order packet stores before
  -- CLONE_CHILD_CLEARTID clears the live word and wakes the joiner.
  .label "child",
  .code ([add .r0 .r4 packetOff, load .r12 .r4 8, .blx .r12] ++ dmb ++
    [imm .r0 0] ++ syscall SYS_exit ++ [.bkpt 0])])

private def joinThread : Stub := ("rt_join", [
  .code [.pushMask 0x41f0, mov .r4 .r0, mov .r5 .r1, mov .r6 .r2],
  .label "wait", .code ([load .r2 .r4 0] ++ dmb ++ [cmp .r2 0]),
  .jump .eq "ready",
  .code ([mov .r0 .r4] ++ futex 0), .jump .al "wait",
  .label "ready", .code [cmp .r5 0], .jump .eq "unmap",
  -- The result packet can have a different size from the argument packet.
  .code [mov .r0 .r5, add .r1 .r4 packetOff, mov .r2 .r6], .call "memcpy",
  .label "unmap", .code (unmapThread ++ [.popMask 0x41f0, ret])])

-- Preserve the original destination. Backward copies decrement both
-- cursors before loading, including on the final one to three bytes.
private def transfer (fill back : Bool) (sz : Arm32MemSize) : List Arm32Instr :=
  let step := if back then sub else add
  let n := if sz == .w32 then 4 else 1
  let advance := [step .r3 .r3 n] ++ (if fill then [] else [step .r1 .r1 n])
  let rw := (if fill then [] else [Arm32Instr.ldrImm sz true .r12 (.val .r1) 0]) ++
    [.strImm sz true .r12 (.val .r3) 0]
  (if back then advance ++ rw else rw ++ advance) ++ [.subsImm .r2 .r2 0 n]

private def transferLoop (fill back : Bool) : List Part :=
  [.label "words", .code [cmp .r2 4], .jump .cc "tail",
   .code (transfer fill back .w32), .jump .al "words",
   .label "tail", .code [cmp .r2 0], .jump .eq "done",
   .label "byte", .code (transfer fill back .b8), .jump .ne "byte",
   .label "done", .code [ret]]

private def memset : Stub := ("memset", [
  .code [mov .r3 .r0, .uxtb .r1 .r1, .addRegLsl .r12 .r1 .r1 8,
         .addRegLsl .r12 .r12 .r12 16]] ++ transferLoop true false)

private def memcpy : Stub := ("memcpy", [.code [mov .r3 .r0]] ++ transferLoop false false)

private def memmove : Stub := ("memmove", [
  .code [.subReg .r12 .r0 .r1, .cmpReg .r12 .r2], .jump .cs "memcpy",
  .code [.addReg .r3 .r0 .r2, .addReg .r1 .r1 .r2]] ++ transferLoop false true)

-- On a differing word restart at its first byte for lexicographic order.
private def memcmp : Stub := ("memcmp", [
  .label "words", .code [cmp .r2 4], .jump .cc "tail",
  .code [load .r3 .r0 0, load .r12 .r1 0, .cmpReg .r3 .r12], .jump .ne "byte",
  .code [add .r0 .r0 4, add .r1 .r1 4, sub .r2 .r2 4], .jump .al "words",
  .label "tail", .code [cmp .r2 0], .jump .eq "equal",
  .label "byte",
  .code [.ldrImm .b8 true .r3 (.val .r0) 0, .ldrImm .b8 true .r12 (.val .r1) 0,
         .subsReg .r3 .r3 .r12], .jump .ne "diff",
  .code [add .r0 .r0 1, add .r1 .r1 1, .subsImm .r2 .r2 0 1], .jump .ne "byte",
  .label "equal", .code [imm .r0 0, ret],
  .label "diff", .code [mov .r0 .r3, ret]])

-- r3 = C string, r1 = destination, r2 = capacity. Check the entire
-- length before writing and return -1 for missing or oversized strings.
private def copyString : List Part := [
  .code [imm .r0 0],
  .label "length", .code [.ldrReg .b8 .r12 (.val .r3) .r0 0, cmp .r12 0],
  .jump .eq "check", .code [add .r0 .r0 1], .jump .al "length",
  .label "check", .code [.cmpReg .r0 .r2], .jump .hi "fail",
  .code [mov .r2 .r0, cmp .r2 0], .jump .eq "done",
  .label "copy",
  .code [.subsImm .r2 .r2 0 1, .ldrReg .b8 .r12 (.val .r3) .r2 0,
         .strReg .b8 .r12 (.val .r1) .r2 0], .jump .ne "copy",
  .label "done", .code [ret],
  .label "fail", .code [.mvnImm .r0 0 0, ret]]

private def argv : Stub := ("rt_argv", [
  .bss .r3 4, .code [load .r3 .r3 0, .cmpReg .r0 .r3], .jump .cs "fail",
  .bss .r3 8, .code [load .r3 .r3 0, .ldrReg .w32 .r3 (.val .r3) .r0 2, cmp .r3 0],
  .jump .eq "fail"] ++ copyString)

private def getenv : Stub := ("rt_getenv", [
  .code [cmp .r1 0], .jump .eq "fail",
  .code [.pushMask 0x4070],
  .bss .r4 12, .code [load .r4 .r4 0],
  .label "next", .code [load .r5 .r4 0, add .r4 .r4 4, cmp .r5 0],
  .jump .eq "missing",
  .code [imm .r6 0],
  .label "byte", .code [.ldrReg .b8 .r12 (.val .r5) .r6 0, cmp .r12 0], .jump .eq "next",
  .code [cmp .r12 61], .jump .eq "next",
  .code [.ldrReg .b8 .lr (.val .r0) .r6 0, .cmpReg .r12 .lr], .jump .ne "next",
  .code [add .r6 .r6 1, .cmpReg .r6 .r1], .jump .cc "byte",
  .code [.addReg .r5 .r5 .r6, .ldrImm .b8 true .r12 (.val .r5) 0, cmp .r12 61],
  .jump .ne "next",
  .code [mov .r1 .r2, mov .r2 .r3, add .r3 .r5 1, .popMask 0x4070]] ++ copyString ++ [
  .label "missing", .code [.popMask 0x4070], .jump .al "fail"])

private def mmapRO : Stub :=
  let restore := Arm32Instr.addImm .al .sp .sp 10 1
  ("rt_mmap_ro", [
    .code [.pushMask 0xf0, cmp .r1 0], .jump .eq "fail",
    .code [.cmpImm .r1 10 1], .jump .cs "fail",
    .code [.subImm .sp .sp 10 1, imm .r2 0, .strReg .b8 .r2 .sp .r1 0],
    .label "path",
    .code [sub .r1 .r1 1, .ldrReg .b8 .r2 (.val .r0) .r1 0, cmp .r2 0], .jump .eq "badPath",
    .code [.strReg .b8 .r2 .sp .r1 0, cmp .r1 0], .jump .ne "path",
    .code ([.mvnImm .r0 0 99, .movReg .al (.val .r1) .sp, imm .r2 0, imm .r3 0] ++
      syscall SYS_openat ++ [restore, cmp .r0 0]), .jump .lt "fail",
    -- Keep fd in r4, signed file size in r1 and result in r6 across close.
    -- Empty files use a non-null sentinel and require no mapping.
    .code ([mov .r4 .r0, imm .r1 0, imm .r2 2] ++ syscall SYS_lseek ++
      [mov .r1 .r0, imm .r6 8, cmp .r0 0]), .jump .le "close",
    .code ([imm .r0 0, imm .r2 1, imm .r3 2, imm .r5 0] ++ syscall SYS_mmap2 ++ [mov .r6 .r0]),
    .label "close", .code ([mov .r0 .r4] ++ syscall SYS_close ++ [cmp .r1 0]), .jump .lt "fail",
    .code ([mov .r0 .r6] ++ checkMap), .jump .cs "fail",
    .code [.popMask 0xf0, ret],
    .label "badPath", .code [restore],
    .label "fail", .code [imm .r0 0, imm .r1 0, .popMask 0xf0, ret]])

private def returning (nr : Nat) := [save7] ++ syscall nr ++ [restore7, ret]

private def buildNative : Except String (List RtStub) := do
  let stubs : List Stub := [
    start, ("rt_exit", [.code (syscall SYS_exit_group ++ [.bkpt 0])]),
    ("rt_has_feat", [.code [imm .r0 0, ret]]), udivmod, sdivmod, allocAligned, freeCell, ioEmit,
    ("rt_read_fd", [.code (returning SYS_read)]), ("rt_write_fd", [.code (returning SYS_write)]),
    monoNanos, ("rt_futex_wait_eq", [.code ([save7, mov .r2 .r1] ++ futex 128 ++ [restore7, ret])]),
    globalBarrier, spawn, joinThread, memset, memcpy, memmove, memcmp,
    ("rt_argc", [.bss .r0 4, .code [load .r0 .r0 0, ret]]), argv, getenv, mmapRO,
    ("rt_munmap", [.code [cmp .r1 0], .jump .ne "unmap", .code [imm .r0 0, ret],
                   .label "unmap", .code (returning SYS_munmap)])]
  let mut entries : Labels := []
  let mut pc := 0
  for (name,parts) in stubs do
    if (entries.lookup name).isSome then throw s!"duplicate entry {name}"
    entries := (name,pc) :: entries
    for p in parts do pc := pc + p.width
  stubs.mapM fun (name,parts) => assembleStub entries name parts

private def hexNibble (c : UInt8) : UInt8 :=
  if c >= 97 then c - 87 else c - 48

private def hexBytesAux (bs : ByteArray) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | n+1, acc =>
    let i := 2 * n
    let b := hexNibble (bs.get! i) * 16 + hexNibble (bs.get! (i + 1))
    hexBytesAux bs n (b :: acc)

private def hexBytes (s : String) : List UInt8 :=
  let bs := s.toUTF8
  hexBytesAux bs (bs.size / 2) []

private def toHexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def encodeHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [toHexChar (b.toNat / 16), toHexChar (b.toNat % 16)])

-- Stage-0 sees only compact hex literals and the relocation metadata.
def nativeStubs : List RtStub := by_elab do
  match buildNative with
  | .error msg => throwError msg
  | .ok stubs =>
    Lean.Meta.mkListLit (Lean.mkConst ``RtStub) (stubs.map fun s =>
      Lean.mkApp4 (Lean.mkConst ``RtStub.mk) (Lean.toExpr s.name)
        (Lean.mkApp (Lean.mkConst ``hexBytes) (Lean.toExpr (encodeHex s.bytes)))
        (Lean.toExpr s.callMainRelocOff) (Lean.toExpr s.bss))

private def assemble (off : Nat) : List RtStub → RtBundle
  | [] => ⟨[], [], 0, []⟩
  | s :: more =>
    let tail := assemble (off + s.bytes.length) more
    let patch := (s.callMainRelocOff.map (off + ·)).getD tail.mainCallPatchOff
    let sites := s.bss.map fun (p,slot) => (off + p,slot)
    ⟨s.bytes ++ tail.bytes, (s.name, off) :: tail.symbols, patch, sites ++ tail.bss⟩

def nativeBundle := assemble 0 nativeStubs
def nativeBssSites := nativeBundle.bss
def lookupNativeSymbol (name : String) := nativeBundle.symbols.lookup name

end LinuxSyscallsArm32
