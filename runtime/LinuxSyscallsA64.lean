import LambekBackend.EncodeAArch64
import Lean.Elab.Term
import Lean.ToExpr

/-! Freestanding Linux ARMv8.0-A runtime. Symbol and relocation offsets count
bytes. The only external relocation points at the BL instruction itself. -/
namespace LinuxSyscallsA64
open LambekBackend

def SYS_read : Nat := 63
def SYS_write : Nat := 64
def SYS_exit : Nat := 93
def SYS_exit_group : Nat := 94
def SYS_futex : Nat := 98
def SYS_clock_gettime : Nat := 113
def SYS_munmap : Nat := 215
def SYS_clone : Nat := 220
def SYS_mmap : Nat := 222
def SYS_membarrier : Nat := 283

def FUTEX_WAIT : Nat := 0
def FUTEX_WAIT_PRIVATE : Nat := 128
def CLOCK_MONOTONIC : Nat := 1
def CLONE_THREAD_FLAGS : Nat := 0x250f00  -- VM|FS|FILES|SIGHAND|THREAD|SYSVSEM|CHILD_CLEARTID
def MEMBARRIER_CMD_PRIVATE_EXPEDITED : Nat := 8
def MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED : Nat := 16

structure RtStub where
  name : String
  bytes : List UInt8
  callMainRelocOff : Option Nat := none

structure RtBundle where
  bytes : List UInt8
  symbols : List (String × Nat)
  mainCallPatchOff : Nat

-- Labels are local to a stub. Both passes count instruction words, since
-- A64 branches measure displacement from the branch's own PC in words.
private inductive Branch where
  | b
  | cond (c : A64Cond)
  | cbz (w : A64Width) (r : A64Reg)
  | cbnz (w : A64Width) (r : A64Reg)

private def Branch.resolve (delta : Int) : Branch → A64Instr
  | .b => .b delta
  | .cond c => .bCond c delta
  | .cbz w r => .cbz w (.reg r) delta
  | .cbnz w r => .cbnz w (.reg r) delta

private inductive Part where
  | code (is : List A64Instr)
  | label (name : String)
  | jump (kind : Branch) (target : String)

private abbrev Labels := List (String × Nat)

private def lookup (name : String) : Labels → Option Nat
  | [] => none
  | (key, off) :: rest => if name = key then some off else lookup name rest

private def collect : List Part → Nat → Labels → Except String Labels
  | [], _, labels => .ok labels
  | .code is :: rest, pc, labels => collect rest (pc + is.length) labels
  | .jump .. :: rest, pc, labels => collect rest (pc + 1) labels
  | .label name :: rest, pc, labels =>
    if (lookup name labels).isSome then .error ("duplicate label " ++ name)
    else collect rest pc ((name, pc) :: labels)

private def resolve (labels : Labels) :
    List Part → Nat → List A64Instr → Except String (List A64Instr)
  | [], _, rev => .ok rev.reverse
  | .label _ :: rest, pc, rev => resolve labels rest pc rev
  | .code is :: rest, pc, rev => resolve labels rest (pc + is.length) (is.reverseAux rev)
  | .jump kind name :: rest, pc, rev =>
    match lookup name labels with
    | none => .error ("unknown label " ++ name)
    | some dest => resolve labels rest (pc + 1) (kind.resolve (Int.ofNat dest - pc) :: rev)

private def stub (name : String) (parts : List Part) (patch : Option Nat := none) :
    Except String RtStub := do
  let labels ← collect parts 0 []
  let is ← resolve labels parts 0 []
  let bytes ← encodeWords is
  return ⟨name, bytes, patch⟩

private def imm (r : A64Reg) (n : Nat) : A64Instr := .movz .w64 (.reg r) n 0
private def mov (d s : A64Reg) : A64Instr := .orrReg .w64 (.reg d) .xzr (.reg s)
private def zero (r : A64Reg) : A64Instr := .orrReg .w64 (.reg r) .xzr .xzr
private def cmpZero : A64Instr := .subsImm .w64 .xzr (.reg .x0) 0 false
private def syscall (nr : Nat) : List A64Instr := [imm .x8 nr, .svc 0]

private def membarrier (cmd : Nat) : List A64Instr :=
  [imm .x0 cmd, zero .x1] ++ syscall SYS_membarrier

private def exitGroup : List A64Instr := syscall SYS_exit_group ++ [.brk 0]

private def start : Except String RtStub :=
  let init := membarrier MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
  stub "_start" [.code (init ++ [.bl 0] ++ exitGroup)] (some (4 * init.length))

-- x1 holds the unrounded length. Linux rounds the mapping to its page size.
private def mapRW : List A64Instr :=
  [zero .x0, imm .x2 3, imm .x3 34, .movn .w64 (.reg .x4) 0 0, zero .x5] ++
  syscall SYS_mmap

-- Carry iff the result is in the Linux error range [-4095, -1].
private def checkMap : A64Instr := .addsImm .w64 .xzr (.reg .x0) 4095 false

private def allocAligned : Except String RtStub :=
  stub "rt_alloc_aligned" [
    .jump (.cbz .w64 .x1) "fail",
    .code [.subImm .w64 (.reg .x2) (.reg .x1) 1 false,
           .andsReg .w64 .xzr (.reg .x1) (.reg .x2)],
    .jump (.cond .ne) "fail",
    .code [.addsImm .w64 (.reg .x0) (.reg .x0) 16 false],
    .jump (.cond .cs) "fail",
    .code [.addsReg .w64 (.reg .x0) (.reg .x0) (.reg .x1)],
    .jump (.cond .cs) "fail",
    .code ([.stpPre (.reg .x1) (.reg .x0) .sp (-2), mov .x1 .x0] ++ mapRW ++
           [.ldpPost (.reg .x2) (.reg .x1) .sp 2, checkMap]),
    .jump (.cond .cs) "fail",
    -- payload = (base + 15 + align) & -align
    .code [.addImm .w64 (.reg .x3) (.reg .x0) 15 false,
           .addReg .w64 (.reg .x3) (.reg .x3) (.reg .x2),
           .subReg .w64 (.reg .x2) .xzr (.reg .x2),
           .andReg .w64 (.reg .x3) (.reg .x3) (.reg .x2),
           .stur .x64 (.reg .x0) (.reg .x3) (-16),
           .stur .x64 (.reg .x1) (.reg .x3) (-8),
           mov .x0 .x3, .ret .x30],
    .label "fail",
    .code [zero .x0, .ret .x30]]

private def freeCell : Except String RtStub :=
  stub "rt_free_cell" [
    .jump (.cbz .w64 .x0) "done",
    .code ([.ldur .x64 (.reg .x1) (.reg .x0) (-8),
            .ldur .x64 (.reg .x0) (.reg .x0) (-16)] ++ syscall SYS_munmap),
    .label "done",
    .code [.ret .x30]]

private def ioEmit : Except String RtStub :=
  stub "rt_io_emit" [
    .code [.subImm .w64 .sp .sp 32 false,
           .addImm .w64 (.reg .x1) .sp 31 false,
           imm .x3 10, .strUoff .b8 (.reg .x3) (.reg .x1) 0],
    .label "digit",
    .code [.udiv .w64 (.reg .x4) (.reg .x0) (.reg .x3),
           .msub .w64 (.reg .x5) (.reg .x4) (.reg .x3) (.reg .x0),
           .addImm .w64 (.reg .x5) (.reg .x5) 48 false,
           .subImm .w64 (.reg .x1) (.reg .x1) 1 false,
           .strUoff .b8 (.reg .x5) (.reg .x1) 0, mov .x0 .x4],
    .jump (.cbnz .w64 .x0) "digit",
    .code [.addImm .w64 (.reg .x2) .sp 32 false,
           .subReg .w64 (.reg .x2) (.reg .x2) (.reg .x1)],
    .label "send",
    .code ([imm .x0 1] ++ syscall SYS_write ++ [.addsImm .w64 .xzr (.reg .x0) 4 false]),
    .jump (.cond .eq) "send", -- -EINTR
    .code [cmpZero],
    .jump (.cond .le) "done",
    .code [.addReg .w64 (.reg .x1) (.reg .x1) (.reg .x0),
           .subsReg .w64 (.reg .x2) (.reg .x2) (.reg .x0)],
    .jump (.cond .ne) "send",
    .label "done",
    .code [.addImm .w64 .sp .sp 32 false, .ret .x30]]

private def monoNanos : Except String RtStub :=
  stub "rt_mono_nanos" [
    .code ([.subImm .w64 .sp .sp 16 false, imm .x0 CLOCK_MONOTONIC,
            .addImm .w64 (.reg .x1) .sp 0 false] ++ syscall SYS_clock_gettime ++ [cmpZero]),
    .jump (.cond .lt) "done", -- keep -errno
    .code [.ldpOff (.reg .x0) (.reg .x1) .sp 0,
           imm .x2 (1000000000 % 65536), .movk .w64 (.reg .x2) (1000000000 / 65536) 1,
           .madd .w64 (.reg .x0) (.reg .x0) (.reg .x2) (.reg .x1)],
    .label "done",
    .code [.addImm .w64 .sp .sp 16 false, .ret .x30]]

-- x0 = futex address, w2 = expected value.
private def futex (op : Nat) : List A64Instr :=
  [imm .x1 op, zero .x3, zero .x4, zero .x5] ++ syscall SYS_futex

private def futexWaitEq : Except String RtStub :=
  stub "rt_futex_wait_eq" [
    .code ([.orrReg .w32 (.reg .x2) .xzr (.reg .x1)] ++ futex FUTEX_WAIT_PRIVATE ++ [.ret .x30])]

private def globalBarrier : Except String RtStub :=
  stub "rt_global_barrier" [
    .code (membarrier MEMBARRIER_CMD_PRIVATE_EXPEDITED ++ [cmpZero]),
    .jump (.cond .ge) "done",
    .code [.brk 0],
    .label "done",
    .code [.ret .x30]]

-- Both ABIs reserve the first u32 of the handle for Linux to clear on exit.
-- Set it before clone so even a join before the child first runs sees it live.
-- AArch64 uses CLONE_BACKWARDS: x3 = tls, x4 = child_tid.
private def cloneThread (stackPages : Nat) : List A64Instr :=
  [.movz .w32 (.reg .x0) 1 0, .strUoff .w32 (.reg .x0) (.reg .x19) 0,
   imm .x0 (CLONE_THREAD_FLAGS % 65536),
   .movk .w64 (.reg .x0) (CLONE_THREAD_FLAGS / 65536) 1,
   .addImm .w64 (.reg .x1) (.reg .x19) stackPages true,
   zero .x2, zero .x3, mov .x4 .x19] ++ syscall SYS_clone ++ [cmpZero]

-- Order all result stores before the kernel clears child_tid.
private def exitThread : List A64Instr :=
  [.dmb .ish, zero .x0] ++ syscall SYS_exit ++ [.brk 0]

-- Linux issues FUTEX_WAKE on exit. Keep the observed nonzero w2 for FUTEX_WAIT.
private def waitThread : List Part :=
  [.label "wait",
   .code [.ldar .w32 (.reg .x2) (.reg .x19)],
   .jump (.cbz .w32 .x2) "ready",
   .code ([mov .x0 .x19] ++ futex FUTEX_WAIT),
   .jump .b "wait",
   .label "ready"]

-- One 64 KiB mapping for the handle and descending stack. The kernel
-- zeroes any unused argument slots at +96..+152.
private def threadLen : A64Instr := .movz .w64 (.reg .x1) 1 1

private def unmapThread : List A64Instr :=
  [mov .x0 .x19, threadLen] ++ syscall SYS_munmap

private def child : List A64Instr :=
  [.ldrUoff .x64 (.reg .x16) (.reg .x19) 2,
   .ldpOff (.reg .x0) (.reg .x1) (.reg .x19) 12,
   .ldpOff (.reg .x2) (.reg .x3) (.reg .x19) 14,
   .ldpOff (.reg .x4) (.reg .x5) (.reg .x19) 16,
   .ldpOff (.reg .x6) (.reg .x7) (.reg .x19) 18,
   .blr .x16,
   .stpOff (.reg .x0) (.reg .x1) (.reg .x19) 3] ++ exitThread

private def spawn : Except String RtStub :=
  stub "rt_spawn" [
    .code ([.stpPre (.reg .x29) (.reg .x30) .sp (-2),
            .stpPre (.reg .x19) (.reg .x20) .sp (-2),
            .stpPre (.reg .x1) (.reg .x2) .sp (-2),
            mov .x20 .x0, threadLen] ++ mapRW ++
           [.ldpPost (.reg .x1) (.reg .x2) .sp 2, checkMap]),
    .jump (.cond .cs) "fail",
    .code [mov .x19 .x0, .movz .w64 (.reg .x3) 1 1,
           .stpOff (.reg .x3) (.reg .x20) (.reg .x19) 1],
    .jump (.cbz .w64 .x1) "clone",
    .jump (.cbz .w64 .x2) "clone",
    .code [imm .x3 8, .subsReg .w64 .xzr (.reg .x2) (.reg .x3),
           .csel .w64 .hi (.reg .x2) (.reg .x3) (.reg .x2),
           .addImm .w64 (.reg .x3) (.reg .x19) 96 false],
    .label "copy",
    .code [.ldrUoff .x64 (.reg .x4) (.reg .x1) 0,
           .strUoff .x64 (.reg .x4) (.reg .x3) 0,
           .addImm .w64 (.reg .x1) (.reg .x1) 8 false,
           .addImm .w64 (.reg .x3) (.reg .x3) 8 false,
           .subsImm .w64 (.reg .x2) (.reg .x2) 1 false],
    .jump (.cond .ne) "copy",
    .label "clone",
    .code (cloneThread 16),
    .jump (.cond .eq) "child",
    .jump (.cond .lt) "unmap",
    .code [mov .x0 .x19],
    .jump .b "restore",
    .label "unmap",
    .code unmapThread,
    .label "fail",
    .code [zero .x0],
    .label "restore",
    .code [.ldpPost (.reg .x19) (.reg .x20) .sp 2,
           .ldpPost (.reg .x29) (.reg .x30) .sp 2, .ret .x30],
    .label "child",
    .code child]

private def joinThread : Except String RtStub :=
  stub "rt_join" ([
    .code [.stpPre (.reg .x29) (.reg .x30) .sp (-2),
           .stpPre (.reg .x19) (.reg .x20) .sp (-2),
           .stpPre (.reg .x21) (.reg .x22) .sp (-2),
           mov .x19 .x0, mov .x20 .x1]] ++ waitThread ++ [
    .code [.ldpOff (.reg .x21) (.reg .x22) (.reg .x19) 3],
    .jump (.cbz .w64 .x20) "unmap",
    .code [.stpOff (.reg .x21) (.reg .x22) (.reg .x20) 0],
    .label "unmap",
    .code (unmapThread ++
           [mov .x0 .x21, .ldpPost (.reg .x21) (.reg .x22) .sp 2,
            .ldpPost (.reg .x19) (.reg .x20) .sp 2,
            .ldpPost (.reg .x29) (.reg .x30) .sp 2, .ret .x30])])

private def buildStubs : Except String (List RtStub) :=
  [start, stub "rt_exit" [.code exitGroup], allocAligned, freeCell, ioEmit,
   stub "rt_read_fd" [.code (syscall SYS_read ++ [.ret .x30])],
   stub "rt_write_fd" [.code (syscall SYS_write ++ [.ret .x30])],
   monoNanos, futexWaitEq, globalBarrier, spawn, joinThread].mapM id

-- Assemble once at elaboration. Stage-0 extracts only the resulting data,
-- and a bad label or unencodable instruction fails this module's build.
def rtStubs : List RtStub := by_elab do
  match buildStubs with
  | .error msg => throwError msg
  | .ok stubs =>
    Lean.Meta.mkListLit (Lean.mkConst ``RtStub) (stubs.map fun s =>
      Lean.mkApp3 (Lean.mkConst ``RtStub.mk) (Lean.toExpr s.name)
        (Lean.toExpr s.bytes) (Lean.toExpr s.callMainRelocOff))

private def assemble (off : Nat) : List RtStub → RtBundle
  | [] => ⟨[], [], 0⟩
  | s :: more =>
    let tail := assemble (off + s.bytes.length) more
    let patch := match s.callMainRelocOff with
      | some i => off + i
      | none => tail.mainCallPatchOff
    ⟨s.bytes ++ tail.bytes, (s.name, off) :: tail.symbols, patch⟩

def rtBundle : RtBundle := assemble 0 rtStubs

def requiredSymbols : List String :=
  ["_start", "rt_exit", "rt_alloc_aligned", "rt_free_cell", "rt_io_emit",
   "rt_read_fd", "rt_write_fd", "rt_mono_nanos", "rt_futex_wait_eq", "rt_global_barrier",
   "rt_spawn", "rt_join"]

def lookupSymbol (name : String) : Option Nat := lookup name rtBundle.symbols

/-! ## Native packet ABI (ARMv8.0-A)

_start passes envp in X1. Skip the environment, then scan
auxv for AT_HWCAP. No feature instruction executes during detection. -/

private def initFeats : Except String RtStub :=
  stub "rt_init_feats" [
    .label "env",
    .code [.ldrUoff .x64 (.reg .x2) (.reg .x1) 0,
           .addImm .w64 (.reg .x1) (.reg .x1) 8 false],
    .jump (.cbnz .w64 .x2) "env",
    .code [zero .x0],
    .label "aux",
    .code [.ldpPost (.reg .x2) (.reg .x3) (.reg .x1) 2],
    .jump (.cbz .w64 .x2) "publish",
    .code [.subsImm .w64 .xzr (.reg .x2) 16 false],
    .jump (.cond .ne) "aux",
    -- ASIMD supplies NEON and CNT. PMULL and ASIMDDP have separate bits.
    .code [imm .x2 2, .andsReg .w64 .xzr (.reg .x3) (.reg .x2)],
    .jump (.cond .eq) "pmull",
    .code [imm .x0 0x210],
    .label "pmull",
    .code [imm .x2 16, .andsReg .w64 .xzr (.reg .x3) (.reg .x2)],
    .jump (.cond .eq) "dot",
    .code [.addImm .w64 (.reg .x0) (.reg .x0) 0x40 false],
    .label "dot",
    .code [.movz .w64 (.reg .x2) 16 1, .andsReg .w64 .xzr (.reg .x3) (.reg .x2)],
    .jump (.cond .eq) "publish",
    .code [.addImm .w64 (.reg .x0) (.reg .x0) 0x100 false],
    .label "publish",
    .code [.adrp (.reg .x1) 0, .strUoff .x64 (.reg .x0) (.reg .x1) 0, .ret .x30]]

private def hasFeat : Except String RtStub :=
  stub "rt_has_feat" [
    .code [.adrp (.reg .x1) 0, .ldrUoff .x64 (.reg .x1) (.reg .x1) 0,
           .subsImm .w64 .xzr (.reg .x0) 64 false,
           .lsrv .w64 (.reg .x1) (.reg .x1) (.reg .x0),
           .ubfm .w64 (.reg .x1) (.reg .x1) 0 0,
           .csel .w64 .cc (.reg .x0) (.reg .x1) .xzr, .ret .x30]]

private def saveWord (r : A64Reg) : List A64Instr :=
  [.adrp (.reg .x4) 0, .strUoff .x64 (.reg r) (.reg .x4) 0]

private def loadWord (r : A64Reg) : List A64Instr :=
  [.adrp (.reg .x4) 0, .ldrUoff .x64 (.reg r) (.reg .x4) 0]

private def nativeStart : Except String RtStub :=
  let capture : List A64Instr :=
    [.ldrUoff .x64 (.reg .x0) .sp 0] ++ saveWord .x0 ++
    [.addImm .w64 (.reg .x1) .sp 8 false] ++ saveWord .x1 ++
    [.addImm .w64 (.reg .x1) .sp 16 false, imm .x2 3,
     .lslv .w64 (.reg .x0) (.reg .x0) (.reg .x2),
     .addReg .w64 (.reg .x1) (.reg .x1) (.reg .x0)] ++ saveWord .x1
  let register := membarrier MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
  -- Layout is _start, rt_exit, rt_init_feats. B +1 tail-calls rt_exit.
  let init := capture ++ (.bl (Int.ofNat (register.length + 3 + exitGroup.length)) :: register)
  stub "_start" [.code (init ++ [.bl 0, .b 1])] (some (4 * init.length))

def SYS_mprotect : Nat := 226

private def handleBytes := 0x10000
private def guardBytes := 0x10000
private def packet := 32
private def mappingBytes := handleBytes + guardBytes + 8 * 1024 * 1024
private def mappingLen : A64Instr := .movz .w64 (.reg .x1) (mappingBytes / 65536) 1

-- Copy exactly x2 bytes, including an unaligned final byte.
private def copyPacket : List Part :=
  [.jump (.cbz .w64 .x2) "copied",
   .label "copy",
   .code [.ldrUoff .b8 (.reg .x3) (.reg .x1) 0,
          .strUoff .b8 (.reg .x3) (.reg .x0) 0,
          .addImm .w64 (.reg .x1) (.reg .x1) 1 false,
          .addImm .w64 (.reg .x0) (.reg .x0) 1 false,
          .subsImm .w64 (.reg .x2) (.reg .x2) 1 false],
   .jump (.cond .ne) "copy",
   .label "copied"]

private def nativeChild : List A64Instr :=
  [.addImm .w64 (.reg .x0) (.reg .x19) packet false,
   .ldrUoff .x64 (.reg .x16) (.reg .x19) 2, .blr .x16] ++ exitThread

private def nativeSpawn : Except String RtStub :=
  stub "rt_spawn" ([
    .code [.stpPre (.reg .x19) (.reg .x30) .sp (-2),
           imm .x9 (handleBytes - packet), .subsReg .w64 .xzr (.reg .x2) (.reg .x9)],
    .jump (.cond .hi) "fail",
    -- Linux preserves x9..x11 across SVC.
    .code ([mov .x9 .x0, mov .x10 .x1, mov .x11 .x2, mappingLen] ++ mapRW ++ [checkMap]),
    .jump (.cond .cs) "fail",
    .code [mov .x19 .x0, .stpOff (.reg .x1) (.reg .x9) (.reg .x19) 1,
           .strUoff .x64 (.reg .x11) (.reg .x19) 3],
    .jump (.cbz .w64 .x10) "guard",
    .code [.addImm .w64 (.reg .x0) (.reg .x19) packet false, mov .x1 .x10, mov .x2 .x11]
    ] ++ copyPacket ++ [
    .label "guard",
    .code ([.addImm .w64 (.reg .x0) (.reg .x19) (handleBytes / 4096) true,
            .movz .w64 (.reg .x1) (guardBytes / 65536) 1, zero .x2] ++
            syscall SYS_mprotect ++ [cmpZero]), -- mprotect(PROT_NONE)
    .jump (.cond .lt) "unmap",
    .code (cloneThread (mappingBytes / 4096)),
    .jump (.cond .eq) "child",
    .jump (.cond .lt) "unmap",
    .code [mov .x0 .x19],
    .jump .b "restore",
    .label "unmap",
    .code ([mov .x0 .x19, mappingLen] ++ syscall SYS_munmap),
    .label "fail",
    .code [zero .x0],
    .label "restore",
    .code [.ldpPost (.reg .x19) (.reg .x30) .sp 2, .ret .x30],
    .label "child",
    .code nativeChild])

private def nativeJoin : Except String RtStub :=
  stub "rt_join" ([
    .code [.stpPre (.reg .x19) (.reg .x30) .sp (-2),
           mov .x19 .x0, mov .x9 .x1, mov .x10 .x2]] ++ waitThread ++ [
    .jump (.cbz .w64 .x9) "unmap",
    .code [mov .x0 .x9, .addImm .w64 (.reg .x1) (.reg .x19) packet false, mov .x2 .x10]
    ] ++ copyPacket ++ [
    .label "unmap",
    .code ([mov .x0 .x19, .ldrUoff .x64 (.reg .x1) (.reg .x19) 1] ++ syscall SYS_munmap ++
           [.ldpPost (.reg .x19) (.reg .x30) .sp 2, .ret .x30])])

-- Memory intrinsics return the original destination. Use full words
-- while at least eight bytes remain, then finish the exact byte tail.
private def transfer (fill back : Bool) (sz : A64MemSize) : List A64Instr :=
  let step := if back then A64Instr.subImm else A64Instr.addImm
  let advance := [step .w64 (.reg .x3) (.reg .x3) sz.bytes false] ++
    (if fill then [] else [step .w64 (.reg .x1) (.reg .x1) sz.bytes false])
  let rw := if fill then [A64Instr.strUoff sz (.reg .x4) (.reg .x3) 0] else
    [.ldrUoff sz (.reg .x4) (.reg .x1) 0, .strUoff sz (.reg .x4) (.reg .x3) 0]
  (if back then advance ++ rw else rw ++ advance) ++
    [.subsImm .w64 (.reg .x2) (.reg .x2) sz.bytes false]

private def transferLoop (fill back : Bool) : List Part :=
  [.label "check",
   .code [.subsImm .w64 .xzr (.reg .x2) 8 false],
   .jump (.cond .cc) "tail",
   .code (transfer fill back .x64),
   .jump .b "check",
   .label "tail",
   .jump (.cbz .w64 .x2) "done",
   .label "byte",
   .code (transfer fill back .b8),
   .jump (.cond .ne) "byte",
   .label "done", .code [.ret .x30]]

private def memset : Except String RtStub :=
  stub "memset" ([.code [mov .x3 .x0, .ubfm .w64 (.reg .x1) (.reg .x1) 0 7,
    imm .x4 0x0101, .movk .w64 (.reg .x4) 0x0101 1, .movk .w64 (.reg .x4) 0x0101 2,
    .movk .w64 (.reg .x4) 0x0101 3, .madd .w64 (.reg .x4) (.reg .x1) (.reg .x4) .xzr]] ++
    transferLoop true false)

private def memcpy : Except String RtStub :=
  stub "memcpy" ([.code [mov .x3 .x0]] ++ transferLoop false false)

private def memmove : Except String RtStub := do
  -- The immediately preceding memcpy handles non-overlap and forward copies.
  let fwd := Int.ofNat ((← memcpy).bytes.length / 4)
  stub "memmove" ([.code [
    .subReg .w64 (.reg .x4) (.reg .x0) (.reg .x1),
    .subsReg .w64 .xzr (.reg .x4) (.reg .x2), .bCond .cs (-(fwd + 2)),
    .addReg .w64 (.reg .x3) (.reg .x0) (.reg .x2),
    .addReg .w64 (.reg .x1) (.reg .x1) (.reg .x2)]] ++ transferLoop false true)

private def memcmp : Except String RtStub :=
  stub "memcmp" [
    .jump (.cbz .w64 .x2) "equal",
    .label "next",
    .code [.ldrUoff .b8 (.reg .x3) (.reg .x0) 0, .ldrUoff .b8 (.reg .x4) (.reg .x1) 0,
           .subsReg .w32 (.reg .x5) (.reg .x3) (.reg .x4)],
    .jump (.cond .ne) "diff",
    .code [.addImm .w64 (.reg .x0) (.reg .x0) 1 false, .addImm .w64 (.reg .x1) (.reg .x1) 1 false,
           .subsImm .w64 (.reg .x2) (.reg .x2) 1 false],
    .jump (.cond .ne) "next",
    .label "equal", .code [zero .x0, .ret .x30],
    .label "diff", .code [mov .x0 .x5, .ret .x30]]

private def nativeAlloc : Except String RtStub := do
  let body ← allocAligned
  -- CBZ X0 to the final MOV X0, XZR and RET failure path.
  let pre ← encodeWords [.cbz .w64 (.reg .x0) (Int.ofNat (body.bytes.length / 4 - 1))]
  return { body with bytes := pre ++ body.bytes }

-- X4 = NUL-terminated source, X1 = destination, X2 = capacity.
-- Determine the length before writing anything, then copy backwards.
private def copyString : List Part :=
  [.code [zero .x0],
   .label "length",
   .code [.ldrReg .b8 (.reg .x5) (.reg .x4) (.reg .x0)],
   .jump (.cbz .w32 .x5) "check",
   .code [.addImm .w64 (.reg .x0) (.reg .x0) 1 false],
   .jump .b "length",
   .label "check",
   .code [.subsReg .w64 .xzr (.reg .x0) (.reg .x2)],
   .jump (.cond .hi) "fail",
   .code [mov .x2 .x0],
   .jump (.cbz .w64 .x2) "done",
   .label "copy",
   .code [.subImm .w64 (.reg .x2) (.reg .x2) 1 false,
          .ldrReg .b8 (.reg .x5) (.reg .x4) (.reg .x2),
          .strReg .b8 (.reg .x5) (.reg .x1) (.reg .x2)],
   .jump (.cbnz .w64 .x2) "copy",
   .label "done", .code [.ret .x30],
   .label "fail", .code [.movn .w64 (.reg .x0) 0 0, .ret .x30]]

private def argv : Except String RtStub :=
  stub "rt_argv" ([
    .code (loadWord .x4 ++ [.subsReg .w64 .xzr (.reg .x0) (.reg .x4)]),
    .jump (.cond .cs) "fail",
    .code (loadWord .x4 ++ [imm .x3 3, .lslv .w64 (.reg .x0) (.reg .x0) (.reg .x3),
           .ldrReg .x64 (.reg .x4) (.reg .x4) (.reg .x0)]),
    .jump (.cbz .w64 .x4) "fail"] ++ copyString)

private def getenv : Except String RtStub :=
  stub "rt_getenv" ([
    .code (loadWord .x5),
    .jump (.cbz .w64 .x1) "fail",
    .label "next",
    .code [.ldrUoff .x64 (.reg .x4) (.reg .x5) 0, .addImm .w64 (.reg .x5) (.reg .x5) 8 false],
    .jump (.cbz .w64 .x4) "fail",
    .code [zero .x6],
    .label "byte",
    .code [.ldrReg .b8 (.reg .x7) (.reg .x4) (.reg .x6)],
    .jump (.cbz .w32 .x7) "next",
    .code [.subsImm .w32 .xzr (.reg .x7) 61 false],
    .jump (.cond .eq) "next",
    .code [.ldrReg .b8 (.reg .x8) (.reg .x0) (.reg .x6),
           .subsReg .w32 .xzr (.reg .x7) (.reg .x8)],
    .jump (.cond .ne) "next",
    .code [.addImm .w64 (.reg .x6) (.reg .x6) 1 false, .subsReg .w64 .xzr (.reg .x6) (.reg .x1)],
    .jump (.cond .cc) "byte",
    .code [.addReg .w64 (.reg .x4) (.reg .x4) (.reg .x6),
           .ldrUoff .b8 (.reg .x7) (.reg .x4) 0, .subsImm .w32 .xzr (.reg .x7) 61 false],
    .jump (.cond .ne) "next",
    .code [.addImm .w64 (.reg .x4) (.reg .x4) 1 false, mov .x1 .x2, mov .x2 .x3]] ++ copyString)

private def mmapRO : Except String RtStub :=
  let restore := A64Instr.addImm .w64 .sp .sp 1 true
  stub "rt_mmap_ro" [
    .jump (.cbz .w64 .x1) "fail",
    .code [.subsImm .w64 .xzr (.reg .x1) 1 true],
    .jump (.cond .cs) "fail",
    .code [.subImm .w64 .sp .sp 1 true, .strReg .b8 .xzr .sp (.reg .x1)],
    .label "path",
    .code [.subImm .w64 (.reg .x1) (.reg .x1) 1 false,
           .ldrReg .b8 (.reg .x2) (.reg .x0) (.reg .x1)],
    .jump (.cbz .w32 .x2) "badPath",
    .code [.strReg .b8 (.reg .x2) .sp (.reg .x1)],
    .jump (.cbnz .w64 .x1) "path",
    .code ([.movn .w64 (.reg .x0) 99 0, .addImm .w64 (.reg .x1) .sp 0 false,
            zero .x2, zero .x3] ++ syscall 56 ++ [restore, cmpZero]), -- openat
    .jump (.cond .lt) "fail",
    -- X4 retains the descriptor, X1 the signed length and X6 the result.
    .code ([mov .x4 .x0, zero .x1, imm .x2 2] ++ syscall 62 ++ -- lseek
           [mov .x1 .x0, imm .x6 8, cmpZero]),
    .jump (.cond .le) "close",
    .code ([zero .x0, imm .x2 1, imm .x3 2, zero .x5] ++ syscall SYS_mmap ++ [mov .x6 .x0]),
    .label "close",
    .code ([mov .x0 .x4] ++ syscall 57 ++ [.subsImm .w64 .xzr (.reg .x1) 0 false]),
    .jump (.cond .lt) "fail",
    .code [mov .x0 .x6, checkMap],
    .jump (.cond .cs) "fail",
    .code [.ret .x30],
    .label "badPath", .code [restore],
    .label "fail", .code [zero .x0, zero .x1, .ret .x30]]

private def munmap : Except String RtStub :=
  stub "rt_munmap" [
    .jump (.cbz .w64 .x1) "empty",
    .code (syscall SYS_munmap ++ [.ret .x30]),
    .label "empty", .code [zero .x0, .ret .x30]]

private def buildNative : Except String (List RtStub) :=
  [nativeStart, stub "rt_exit" [.code exitGroup], initFeats, hasFeat, nativeAlloc,
   freeCell, ioEmit, stub "rt_read_fd" [.code (syscall SYS_read ++ [.ret .x30])],
   stub "rt_write_fd" [.code (syscall SYS_write ++ [.ret .x30])],
   monoNanos, futexWaitEq, globalBarrier, nativeSpawn, nativeJoin,
   memset, memcpy, memmove, memcmp,
   stub "rt_argc" [.code (loadWord .x0 ++ [.ret .x30])], argv, getenv, mmapRO, munmap].mapM id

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

def nativeStubs : List RtStub := by_elab do
  match buildNative with
  | .error msg => throwError msg
  | .ok stubs =>
    Lean.Meta.mkListLit (Lean.mkConst ``RtStub) (stubs.map fun s =>
      Lean.mkApp3 (Lean.mkConst ``RtStub.mk) (Lean.toExpr s.name)
        (Lean.mkApp (Lean.mkConst ``hexBytes) (Lean.toExpr (encodeHex s.bytes)))
        (Lean.toExpr s.callMainRelocOff))

def nativeBundle : RtBundle := assemble 0 nativeStubs

def lookupNativeSymbol (name : String) := lookup name nativeBundle.symbols

/-- (ADRP relative to the bundle, byte offset in .bss). The linker
patches the following STR/LDR with the scaled low twelve bits. -/
def nativeBssSites : List (Nat × Nat) := by_elab do
  let some probe := lookupNativeSymbol "rt_has_feat" | throwError "missing feature probe"
  let some count := lookupNativeSymbol "rt_argc" | throwError "missing argc"
  let some args := lookupNativeSymbol "rt_argv" | throwError "missing argv"
  let some env := lookupNativeSymbol "rt_getenv" | throwError "missing getenv"
  return Lean.toExpr [(4, 8), (16, 16), (40, 24), (probe - 12, 0), (probe, 0),
                      (count, 8), (args, 8), (args + 16, 16), (env, 24)]

end LinuxSyscallsA64
