/-! Position-independent Linux x86-64 runtime. All offsets are byte offsets
from the start of the corresponding stub or bundle, including the CALL opcode. -/
namespace LinuxSyscalls

def SYS_read : Nat := 0
def SYS_write : Nat := 1
def SYS_open : Nat := 2
def SYS_close : Nat := 3
def SYS_mmap : Nat := 9
def SYS_munmap : Nat := 11
def SYS_futex : Nat := 202
def SYS_clock_gettime : Nat := 228
def SYS_exit_group : Nat := 231
def SYS_membarrier : Nat := 324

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

private abbrev Bytes := List UInt8

-- mov r32, imm32 zero-extends the corresponding syscall register.
private def movImm (opcode : UInt8) (n : Nat) : Bytes :=
  [opcode, n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]

private def syscall (nr : Nat) : Bytes :=
  movImm 0xb8 nr ++ [0x0f, 0x05]

private def membarrier (cmd : Nat) : Bytes :=
  movImm 0xbf cmd ++ [0x31, 0xf6] ++ syscall SYS_membarrier  -- edi = cmd, esi = 0

private def exitGroup : Bytes :=
  syscall SYS_exit_group ++ [0x0f, 0x0b]  -- ud2 if exit_group ever returns

private def start : RtStub :=
  let init : Bytes := [0x48, 0x83, 0xe4, 0xf0] ++  -- and rsp, -16
    membarrier MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
  -- main takes no arguments. Ignore registration failure, including ENOSYS.
  { name := "_start", callMainRelocOff := some init.length
    bytes := init ++ [0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7] ++ exitGroup }

-- rawLen = bytes + 16 + align. The largest possible offset is 16 + align - 1,
-- leaving at least one byte even when bytes = 0. Both additions check carry.
private def allocAligned : Bytes :=
  [0x48, 0x85, 0xf6,                    -- test rsi, rsi
   0x74, 0x56,                          -- jz fail
   0x48, 0x8d, 0x46, 0xff,              -- lea rax, [rsi-1]
   0x48, 0x85, 0xf0,                    -- test rax, rsi
   0x75, 0x4d,                          -- jnz fail
   0x48, 0x83, 0xc7, 0x10, 0x72, 0x47, -- add rdi, 16; jc fail
   0x48, 0x01, 0xf7, 0x72, 0x42,        -- add rdi, rsi; jc fail
   0x56,                                -- push rsi (align)
   0x48, 0x89, 0xfe,                    -- mov rsi, rdi (rawLen)
   0x31, 0xff,                          -- xor edi, edi
   0xba, 3, 0, 0, 0,                    -- edx = PROT_READ | PROT_WRITE
   0x41, 0xba, 34, 0, 0, 0,             -- r10d = MAP_PRIVATE | MAP_ANONYMOUS
   0x49, 0xc7, 0xc0, 255, 255, 255, 255, -- r8 = -1
   0x45, 0x31, 0xc9] ++                 -- xor r9d, r9d
  syscall SYS_mmap ++
  [0x5a,                                -- pop rdx (align)
   0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff, -- cmp rax, -4095
   0x73, 0x17,                          -- jae fail (unsigned)
   0x48, 0x8d, 0x4c, 0x10, 0x0f,        -- lea rcx, [rax+rdx+15]
   0x48, 0xf7, 0xda,                    -- neg rdx
   0x48, 0x21, 0xd1,                    -- and rcx, rdx (aligned payload)
   0x48, 0x89, 0x41, 0xf0,              -- mov [rcx-16], rax
   0x48, 0x89, 0x71, 0xf8,              -- mov [rcx-8], rsi
   0x48, 0x89, 0xc8, 0xc3,              -- mov rax, rcx; ret
   0x31, 0xc0, 0xc3]                    -- fail: xor eax, eax; ret

private def freeCell : Bytes :=
  [0x48, 0x85, 0xff, 0x74, 0x0f,  -- test rdi, rdi; jz return
   0x48, 0x8b, 0x77, 0xf8,        -- mov rsi, [rdi-8]
   0x48, 0x8b, 0x7f, 0xf0] ++     -- mov rdi, [rdi-16]
  syscall SYS_munmap ++ [0xc3]

-- Fill the buffer backwards, always producing at least one digit. RCX is
-- dead before the first syscall, which overwrites both RCX and R11.
private def ioEmit : Bytes :=
  [0x48, 0x83, 0xec, 32,           -- sub rsp, 32
   0x48, 0x8d, 0x74, 0x24, 31,     -- lea rsi, [rsp+31]
   0xc6, 0x06, 10,                 -- mov byte [rsi], LF
   0x48, 0x89, 0xf8,               -- mov rax, rdi
   0xb9, 10, 0, 0, 0,              -- mov ecx, 10
   0x31, 0xd2,                     -- digit: xor edx, edx
   0x48, 0xf7, 0xf1,               -- div rcx
   0x80, 0xc2, 48,                 -- add dl, '0'
   0x48, 0xff, 0xce, 0x88, 0x16,   -- dec rsi; mov [rsi], dl
   0x48, 0x85, 0xc0, 0x75, 0xee,   -- test rax, rax; jnz digit
   0x48, 0x8d, 0x54, 0x24, 32,     -- lea rdx, [rsp+32]
   0x48, 0x29, 0xf2,               -- sub rdx, rsi
   0xbf, 1, 0, 0, 0] ++            -- mov edi, 1
  syscall SYS_write ++             -- send
  [0x48, 0x83, 0xf8, 0xfc, 0x74, 0xf3, -- cmp rax, -EINTR; je send
   0x48, 0x85, 0xc0, 0x7e, 0x08,   -- test rax, rax; jle done
   0x48, 0x01, 0xc6,               -- add rsi, rax
   0x48, 0x29, 0xc2, 0x75, 0xe6,   -- sub rdx, rax; jnz send
   0x48, 0x83, 0xc4, 32, 0xc3]     -- done: add rsp, 32; ret

private def monoNanos : Bytes :=
  [0x48, 0x83, 0xec, 16,           -- sub rsp, 16
   0x48, 0x89, 0xe6,               -- mov rsi, rsp
   0xbf, 1, 0, 0, 0] ++            -- edi = CLOCK_MONOTONIC
  syscall SYS_clock_gettime ++
  [0x48, 0x85, 0xc0, 0x78, 0x0d,   -- test rax, rax; js done (retain -errno)
   0x48, 0x69, 0x04, 0x24, 0, 0xca, 0x9a, 0x3b, -- imul rax, [rsp], 10^9
   0x48, 0x03, 0x44, 0x24, 8,      -- add rax, [rsp+8]
   0x48, 0x83, 0xc4, 16, 0xc3]     -- done: add rsp, 16; ret

private def futexWaitEq : Bytes :=
  [0x89, 0xf2,                     -- mov edx, esi (expected u32)
   0xbe, 128, 0, 0, 0,             -- esi = FUTEX_WAIT_PRIVATE
   0x45, 0x31, 0xd2,               -- xor r10d, r10d
   0x45, 0x31, 0xc0,               -- xor r8d, r8d
   0x45, 0x31, 0xc9] ++            -- xor r9d, r9d
  syscall SYS_futex ++ [0xc3]

private def globalBarrier : Bytes :=
  membarrier MEMBARRIER_CMD_PRIVATE_EXPEDITED ++
  [0x48, 0x85, 0xc0, 0x79, 2,      -- test rax, rax; jns return
   0x0f, 0x0b, 0xc3]               -- ud2 on failure; ret

def rtStubs : List RtStub :=
  [start,
   { name := "rt_exit", bytes := exitGroup },
   { name := "rt_alloc_aligned", bytes := allocAligned },
   { name := "rt_free_cell", bytes := freeCell },
   { name := "rt_io_emit", bytes := ioEmit },
   { name := "rt_read_fd", bytes := syscall SYS_read ++ [0xc3] },
   { name := "rt_write_fd", bytes := syscall SYS_write ++ [0xc3] },
   { name := "rt_mono_nanos", bytes := monoNanos },
   { name := "rt_futex_wait_eq", bytes := futexWaitEq },
   { name := "rt_global_barrier", bytes := globalBarrier }]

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
   "rt_read_fd", "rt_write_fd", "rt_mono_nanos", "rt_futex_wait_eq", "rt_global_barrier"]

private def index : Array (String × Nat) := rtBundle.symbols.toArray

/-- Dispatch by UTF-8 byte count. Only lengths 10 and 16 have two candidates.
Always compare the selected name, including for non-runtime imports. -/
def lookupSymbol (name : String) : Option Nat :=
  let slot := match name.utf8ByteSize with
    | 6 => 0
    | 7 => 1
    | 10 => if name = "rt_io_emit" then 4 else 5
    | 11 => 6
    | 12 => 3
    | 13 => 7
    | 16 => if name = "rt_alloc_aligned" then 2 else 8
    | 17 => 9
    | _ => 10
  match index[slot]? with
  | some (key, off) => if name = key then some off else none
  | none => none

/-! ## Native packet ABI

These position-independent stubs follow llvm_rt_x86_64.s. Local branches
are resolved within each byte list. Only main and the RIP-relative
references to .bss need the final image layout. -/

-- R8D accumulates the public mask. Leaf 7 requires maxLeaf >= 7.
-- OSXSAVE and AVX gate XGETBV. XCR0 must enable all affected lanes.
private def initFeats : Bytes :=
  [0x53,                                             -- 00  pushq %rbx
   0x45, 0x31, 0xc0,                                 -- 01  xorl %r8d, %r8d
   0x31, 0xc0,                                       -- 04  xorl %eax, %eax
   0x0f, 0xa2,                                       -- 06  cpuid
   0x85, 0xc0,                                       -- 08  testl %eax, %eax
   0x0f, 0x84, 0xc6, 0x00, 0x00, 0x00,               -- 0a  je stub+0xd6
   0x41, 0x89, 0xc1,                                 -- 10  movl %eax, %r9d
   0xb8, 0x01, 0x00, 0x00, 0x00,                     -- 13  movl $0x1, %eax
   0x0f, 0xa2,                                       -- 18  cpuid
   0x41, 0x89, 0xca,                                 -- 1a  movl %ecx, %r10d
   0xf7, 0xc1, 0x02, 0x00, 0x00, 0x00,               -- 1d  testl $0x2, %ecx
   0x74, 0x04,                                       -- 23  je stub+0x29
   0x41, 0x83, 0xc8, 0x40,                           -- 25  orl $0x40, %r8d  (PCLMULQDQ)
   0xf7, 0xc1, 0x00, 0x02, 0x00, 0x00,               -- 29  testl $0x200, %ecx
   0x74, 0x04,                                       -- 2f  je stub+0x35
   0x41, 0x83, 0xc8, 0x20,                           -- 31  orl $0x20, %r8d  (SSSE3)
   0xf7, 0xc1, 0x00, 0x20, 0x00, 0x00,               -- 35  testl $0x2000, %ecx
   0x74, 0x04,                                       -- 3b  je stub+0x41
   0x41, 0x83, 0xc8, 0x01,                           -- 3d  orl $0x1, %r8d  (CX16)
   0xf7, 0xc1, 0x00, 0x00, 0x80, 0x00,               -- 41  testl $0x800000, %ecx
   0x74, 0x07,                                       -- 47  je stub+0x50
   0x41, 0x81, 0xc8, 0x00, 0x02, 0x00, 0x00,         -- 49  orl $0x200, %r8d  (POPCNT)
   0x81, 0xe1, 0x00, 0x00, 0x00, 0x18,               -- 50  andl $0x18000000, %ecx
   0x81, 0xf9, 0x00, 0x00, 0x00, 0x18,               -- 56  cmpl $0x18000000, %ecx
   0x75, 0x78,                                       -- 5c  jne stub+0xd6
   0x31, 0xc9,                                       -- 5e  xorl %ecx, %ecx
   0x0f, 0x01, 0xd0,                                 -- 60  xgetbv
   0x41, 0x89, 0xc3,                                 -- 63  movl %eax, %r11d
   0x83, 0xe0, 0x06,                                 -- 66  andl $0x6, %eax
   0x83, 0xf8, 0x06,                                 -- 69  cmpl $0x6, %eax
   0x75, 0x68,                                       -- 6c  jne stub+0xd6
   0x41, 0xf7, 0xc2, 0x00, 0x10, 0x00, 0x00,         -- 6e  testl $0x1000, %r10d
   0x74, 0x04,                                       -- 75  je stub+0x7b
   0x41, 0x83, 0xc8, 0x04,                           -- 77  orl $0x4, %r8d  (FMA3)
   0x41, 0x83, 0xf9, 0x07,                           -- 7b  cmpl $0x7, %r9d
   0x72, 0x55,                                       -- 7f  jb stub+0xd6
   0xb8, 0x07, 0x00, 0x00, 0x00,                     -- 81  movl $0x7, %eax
   0x31, 0xc9,                                       -- 86  xorl %ecx, %ecx
   0x0f, 0xa2,                                       -- 88  cpuid
   0xf7, 0xc3, 0x20, 0x00, 0x00, 0x00,               -- 8a  testl $0x20, %ebx
   0x74, 0x13,                                       -- 90  je stub+0xa5
   0x41, 0x83, 0xc8, 0x02,                           -- 92  orl $0x2, %r8d  (AVX2)
   0xf7, 0xc1, 0x00, 0x04, 0x00, 0x00,               -- 96  testl $0x400, %ecx
   0x74, 0x07,                                       -- 9c  je stub+0xa5
   0x41, 0x81, 0xc8, 0x80, 0x00, 0x00, 0x00,         -- 9e  orl $0x80, %r8d  (VPCLMULQDQ)
   0x41, 0x81, 0xe3, 0xe6, 0x00, 0x00, 0x00,         -- a5  andl $0xe6, %r11d
   0x41, 0x81, 0xfb, 0xe6, 0x00, 0x00, 0x00,         -- ac  cmpl $0xe6, %r11d
   0x75, 0x21,                                       -- b3  jne stub+0xd6
   0x81, 0xe3, 0x00, 0x00, 0x01, 0xc0,               -- b5  andl $0xc0010000, %ebx
   0x81, 0xfb, 0x00, 0x00, 0x01, 0xc0,               -- bb  cmpl $0xc0010000, %ebx
   0x75, 0x13,                                       -- c1  jne stub+0xd6
   0x41, 0x83, 0xc8, 0x08,                           -- c3  orl $0x8, %r8d  (AVX512F/BW/VL)
   0xf7, 0xc1, 0x00, 0x08, 0x00, 0x00,               -- c7  testl $0x800, %ecx
   0x74, 0x07,                                       -- cd  je stub+0xd6
   0x41, 0x81, 0xc8, 0x00, 0x01, 0x00, 0x00,         -- cf  orl $0x100, %r8d  (AVX512VNNI)
   0x4c, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00,         -- d6  movq %r8, rt_feat_mask(%rip)
   0x5b,                                             -- dd  popq %rbx
   0xc3]                                             -- de  retq

private def hasFeat : Bytes :=
  [0x31, 0xc0,                                       -- 00  xorl %eax, %eax
   0x48, 0x83, 0xff, 0x40,                           -- 02  cmpq $0x40, %rdi
   0x73, 0x0f,                                       -- 06  jae stub+0x17
   0x48, 0x8b, 0x05, 0x00, 0x00, 0x00, 0x00,         -- 08  movq rt_feat_mask(%rip), %rax
   0x89, 0xf9,                                       -- 0f  movl %edi, %ecx
   0x48, 0xd3, 0xe8,                                 -- 11  shrq %cl, %rax
   0x83, 0xe0, 0x01,                                 -- 14  andl $0x1, %eax
   0xc3]                                             -- 17  retq

-- [64 KiB handle | 64 KiB PROT_NONE | 8 MiB descending stack].
-- The first u32 is live before clone. Only Linux clears it on thread exit.
-- Mapping length, thunk, input length and packet start at +8, +16, +24 and +32.
private def spawn : Bytes :=
  [0x53,                                             -- 00  pushq %rbx
   0x48, 0x81, 0xfa, 0xe0, 0xff, 0x00, 0x00,         -- 01  cmpq $0xffe0, %rdx
   0x0f, 0x87, 0xa5, 0x00, 0x00, 0x00,               -- 08  ja stub+0xb3
   0x57,                                             -- 0e  pushq %rdi
   0x56,                                             -- 0f  pushq %rsi
   0x52,                                             -- 10  pushq %rdx
   0xbe, 0x00, 0x00, 0x82, 0x00,                     -- 11  movl $0x820000, %esi
   0x31, 0xff,                                       -- 16  xorl %edi, %edi
   0xba, 0x03, 0x00, 0x00, 0x00,                     -- 18  movl $0x3, %edx
   0x41, 0xba, 0x22, 0x00, 0x00, 0x00,               -- 1d  movl $0x22, %r10d
   0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff,         -- 23  movq $-0x1, %r8
   0x45, 0x31, 0xc9,                                 -- 2a  xorl %r9d, %r9d
   0xb8, 0x09, 0x00, 0x00, 0x00,                     -- 2d  movl $0x9, %eax
   0x0f, 0x05,                                       -- 32  syscall
   0x59,                                             -- 34  popq %rcx
   0x5e,                                             -- 35  popq %rsi
   0x5f,                                             -- 36  popq %rdi
   0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff,               -- 37  cmpq $-0xfff, %rax
   0x73, 0x74,                                       -- 3d  jae stub+0xb3
   0x48, 0x89, 0xc3,                                 -- 3f  movq %rax, %rbx
   0x48, 0xc7, 0x43, 0x08, 0x00, 0x00, 0x82, 0x00,   -- 42  movq $0x820000, 0x8(%rbx)
   0x48, 0x89, 0x7b, 0x10,                           -- 4a  movq %rdi, 0x10(%rbx)
   0x48, 0x89, 0x4b, 0x18,                           -- 4e  movq %rcx, 0x18(%rbx)
   0x48, 0x85, 0xf6,                                 -- 52  testq %rsi, %rsi
   0x74, 0x06,                                       -- 55  je stub+0x5d
   0x48, 0x8d, 0x7b, 0x20,                           -- 57  leaq 0x20(%rbx), %rdi
   0xf3, 0xa4,                                       -- 5b  rep movsb (%rsi), %es:(%rdi)
   0x48, 0x8d, 0xbb, 0x00, 0x00, 0x01, 0x00,         -- 5d  leaq 0x10000(%rbx), %rdi
   0xbe, 0x00, 0x00, 0x01, 0x00,                     -- 64  movl $0x10000, %esi
   0x31, 0xd2,                                       -- 69  xorl %edx, %edx
   0xb8, 0x0a, 0x00, 0x00, 0x00,                     -- 6b  movl $0xa, %eax
   0x0f, 0x05,                                       -- 70  syscall
   0x48, 0x85, 0xc0,                                 -- 72  testq %rax, %rax
   0x78, 0x2d,                                       -- 75  js stub+0xa4
   0xc7, 0x03, 0x01, 0x00, 0x00, 0x00,               -- 77  movl $1, (%rbx)
   0xbf, 0x00, 0x0f, 0x25, 0x00,                     -- 7d  movl $0x250f00, %edi (+CLONE_CHILD_CLEARTID)
   0x48, 0x8d, 0xb3, 0x00, 0x00, 0x82, 0x00,         -- 82  leaq 0x820000(%rbx), %rsi
   0x31, 0xd2,                                       -- 89  xorl %edx, %edx
   0x49, 0x89, 0xda,                                 -- 8b  movq %rbx, %r10 (child_tid)
   0x45, 0x31, 0xc0,                                 -- 8e  xorl %r8d, %r8d
   0xb8, 0x38, 0x00, 0x00, 0x00,                     -- 91  movl $0x38, %eax
   0x0f, 0x05,                                       -- 96  syscall
   0x48, 0x85, 0xc0,                                 -- 98  testq %rax, %rax
   0x74, 0x1a,                                       -- 9b  je stub+0xb7
   0x78, 0x05,                                       -- 9d  js stub+0xa4
   0x48, 0x89, 0xd8,                                 -- 9f  movq %rbx, %rax
   0x5b,                                             -- a2  popq %rbx
   0xc3,                                             -- a3  retq
   0x48, 0x89, 0xdf,                                 -- a4  movq %rbx, %rdi
   0xbe, 0x00, 0x00, 0x82, 0x00,                     -- a7  movl $0x820000, %esi
   0xb8, 0x0b, 0x00, 0x00, 0x00,                     -- ac  movl $0xb, %eax
   0x0f, 0x05,                                       -- b1  syscall
   0x31, 0xc0,                                       -- b3  xorl %eax, %eax
   0x5b,                                             -- b5  popq %rbx
   0xc3,                                             -- b6  retq
   0x48, 0x8d, 0x7b, 0x20,                           -- b7  leaq 0x20(%rbx), %rdi
   0xff, 0x53, 0x10,                                 -- bb  callq *0x10(%rbx)
   0x31, 0xff,                                       -- be  xorl %edi, %edi
   0xb8, 0x3c, 0x00, 0x00, 0x00,                     -- c0  movl $0x3c, %eax
   0x0f, 0x05,                                       -- c5  syscall
   0x0f, 0x0b]                                       -- c7  ud2

-- Recheck the TSO acquire load after every futex return. The caller
-- supplies the result byte count, which can differ from the input size.
private def joinThread : Bytes :=
  [0x41, 0x54,                                       -- 00  pushq %r12
   0x41, 0x55,                                       -- 02  pushq %r13
   0x41, 0x56,                                       -- 04  pushq %r14
   0x49, 0x89, 0xfc,                                 -- 06  movq %rdi, %r12
   0x49, 0x89, 0xf5,                                 -- 09  movq %rsi, %r13
   0x49, 0x89, 0xd6,                                 -- 0c  movq %rdx, %r14
   0x41, 0x8b, 0x04, 0x24,                           -- 0f  movl (%r12), %eax
   0x85, 0xc0,                                       -- 13  testl %eax, %eax
   0x74, 0x1c,                                       -- 15  je stub+0x33
   0x4c, 0x89, 0xe7,                                 -- 17  movq %r12, %rdi
   0x89, 0xc2,                                       -- 1a  movl %eax, %edx (expected)
   0xbe, 0x00, 0x00, 0x00, 0x00,                     -- 1c  movl $0, %esi (FUTEX_WAIT)
   0x45, 0x31, 0xd2,                                 -- 21  xorl %r10d, %r10d
   0x45, 0x31, 0xc0,                                 -- 24  xorl %r8d, %r8d
   0x45, 0x31, 0xc9,                                 -- 27  xorl %r9d, %r9d
   0xb8, 0xca, 0x00, 0x00, 0x00,                     -- 2a  movl $0xca, %eax
   0x0f, 0x05,                                       -- 2f  syscall
   0xeb, 0xdc,                                       -- 31  jmp stub+0xf
   0x4d, 0x85, 0xed,                                 -- 33  testq %r13, %r13
   0x74, 0x0d,                                       -- 36  je stub+0x45
   0x4c, 0x89, 0xef,                                 -- 38  movq %r13, %rdi
   0x49, 0x8d, 0x74, 0x24, 0x20,                     -- 3b  leaq 0x20(%r12), %rsi
   0x4c, 0x89, 0xf1,                                 -- 40  movq %r14, %rcx
   0xf3, 0xa4,                                       -- 43  rep movsb (%rsi), %es:(%rdi)
   0x4c, 0x89, 0xe7,                                 -- 45  movq %r12, %rdi
   0x49, 0x8b, 0x74, 0x24, 0x08,                     -- 48  movq 0x8(%r12), %rsi
   0xb8, 0x0b, 0x00, 0x00, 0x00,                     -- 4d  movl $0xb, %eax
   0x0f, 0x05,                                       -- 52  syscall
   0x41, 0x5e,                                       -- 54  popq %r14
   0x41, 0x5d,                                       -- 56  popq %r13
   0x41, 0x5c,                                       -- 58  popq %r12
   0xc3]                                             -- 5a  retq

private def memset : Bytes :=
  [0x49, 0x89, 0xf8,                                 -- 00  movq %rdi, %r8
   0x89, 0xf0,                                       -- 03  movl %esi, %eax
   0x48, 0x89, 0xd1,                                 -- 05  movq %rdx, %rcx
   0xf3, 0xaa,                                       -- 08  rep stosb %al, %es:(%rdi)
   0x4c, 0x89, 0xc0,                                 -- 0a  movq %r8, %rax
   0xc3]                                             -- 0d  retq

private def memcpy : Bytes :=
  [0x48, 0x89, 0xf8,                                 -- 00  movq %rdi, %rax
   0x48, 0x89, 0xd1,                                 -- 03  movq %rdx, %rcx
   0xf3, 0xa4,                                       -- 06  rep movsb (%rsi), %es:(%rdi)
   0xc3]                                             -- 08  retq

private def memmove : Bytes :=
  [0x48, 0x89, 0xf8,                                 -- 00  movq %rdi, %rax
   0x48, 0x85, 0xd2,                                 -- 03  testq %rdx, %rdx
   0x74, 0x29,                                       -- 06  je stub+0x31
   0x48, 0x39, 0xf7,                                 -- 08  cmpq %rsi, %rdi
   0x74, 0x24,                                       -- 0b  je stub+0x31
   0x72, 0x1d,                                       -- 0d  jb stub+0x2c
   0x48, 0x89, 0xf9,                                 -- 0f  movq %rdi, %rcx
   0x48, 0x29, 0xf1,                                 -- 12  subq %rsi, %rcx
   0x48, 0x39, 0xd1,                                 -- 15  cmpq %rdx, %rcx
   0x73, 0x12,                                       -- 18  jae stub+0x2c
   0x48, 0x8d, 0x7c, 0x17, 0xff,                     -- 1a  leaq -0x1(%rdi,%rdx), %rdi
   0x48, 0x8d, 0x74, 0x16, 0xff,                     -- 1f  leaq -0x1(%rsi,%rdx), %rsi
   0x48, 0x89, 0xd1,                                 -- 24  movq %rdx, %rcx
   0xfd,                                             -- 27  std
   0xf3, 0xa4,                                       -- 28  rep movsb (%rsi), %es:(%rdi)
   0xfc,                                             -- 2a  cld
   0xc3,                                             -- 2b  retq
   0x48, 0x89, 0xd1,                                 -- 2c  movq %rdx, %rcx
   0xf3, 0xa4,                                       -- 2f  rep movsb (%rsi), %es:(%rdi)
   0xc3]                                             -- 31  retq

private def memcmp : Bytes :=
  [0x31, 0xc0,                                       -- 00  xorl %eax, %eax
   0x48, 0x85, 0xd2,                                 -- 02  testq %rdx, %rdx
   0x74, 0x1a,                                       -- 05  je stub+0x21
   0x0f, 0xb6, 0x0f,                                 -- 07  movzbl (%rdi), %ecx
   0x44, 0x0f, 0xb6, 0x06,                           -- 0a  movzbl (%rsi), %r8d
   0x44, 0x29, 0xc1,                                 -- 0e  subl %r8d, %ecx
   0x75, 0x0c,                                       -- 11  jne stub+0x1f
   0x48, 0xff, 0xc7,                                 -- 13  incq %rdi
   0x48, 0xff, 0xc6,                                 -- 16  incq %rsi
   0x48, 0xff, 0xca,                                 -- 19  decq %rdx
   0x75, 0xe9,                                       -- 1c  jne stub+0x7
   0xc3,                                             -- 1e  retq
   0x89, 0xc8,                                       -- 1f  movl %ecx, %eax
   0xc3]                                             -- 21  retq

private def captureArgs : Bytes :=
  [0x48, 0x8b, 0x04, 0x24,                       -- 00  mov (%rsp),%rax
   0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00,     -- 04  mov %rax,0x0(%rip)
   0x48, 0x8d, 0x4c, 0x24, 0x08,                 -- 0b  lea 0x8(%rsp),%rcx
   0x48, 0x89, 0x0d, 0x00, 0x00, 0x00, 0x00,     -- 10  mov %rcx,0x0(%rip)
   0x48, 0x8d, 0x4c, 0xc4, 0x10,                 -- 17  lea 0x10(%rsp,%rax,8),%rcx
   0x48, 0x89, 0x0d, 0x00, 0x00, 0x00, 0x00]     -- 1c  mov %rcx,0x0(%rip)

private def copyString : Bytes :=
  [0x31, 0xc0,                                   -- 1c  xor %eax,%eax
   0x41, 0x80, 0x3c, 0x00, 0x00,                 -- 1e  cmpb $0x0,(%r8,%rax,1)
   0x74, 0x05,                                   -- 23  je stub+0x2a
   0x48, 0xff, 0xc0,                             -- 25  inc %rax
   0xeb, 0xf4,                                   -- 28  jmp stub+0x1e
   0x48, 0x39, 0xd0,                             -- 2a  cmp %rdx,%rax
   0x77, 0x0c,                                   -- 2d  ja stub+0x3b
   0x48, 0x89, 0xc1,                             -- 2f  mov %rax,%rcx
   0x48, 0x89, 0xf7,                             -- 32  mov %rsi,%rdi
   0x4c, 0x89, 0xc6,                             -- 35  mov %r8,%rsi
   0xf3, 0xa4,                                   -- 38  rep movsb (%rsi),(%rdi)
   0xc3,                                         -- 3a  ret
   0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff,     -- 3b  mov $0xffffffffffffffff,%rax
   0xc3]                                         -- 42  ret

private def argc : Bytes :=
  [0x48, 0x8b, 0x05, 0x00, 0x00, 0x00, 0x00,     -- 00  mov 0x0(%rip),%rax
   0xc3]                                         -- 07  ret

private def argv : Bytes :=
  [0x48, 0x8b, 0x05, 0x00, 0x00, 0x00, 0x00,     -- 00  mov 0x0(%rip),%rax
   0x48, 0x39, 0xc7,                             -- 07  cmp %rax,%rdi
   0x73, 0x2f,                                   -- 0a  jae stub+0x3b
   0x48, 0x8b, 0x05, 0x00, 0x00, 0x00, 0x00,     -- 0c  mov 0x0(%rip),%rax
   0x4c, 0x8b, 0x04, 0xf8,                       -- 13  mov (%rax,%rdi,8),%r8
   0x4d, 0x85, 0xc0,                             -- 17  test %r8,%r8
   0x74, 0x1f]                                   -- 1a  je stub+0x3b

private def getenv : Bytes :=
  [0x4c, 0x8b, 0x0d, 0x00, 0x00, 0x00, 0x00,     -- 00  mov 0x0(%rip),%r9
   0x48, 0x85, 0xf6,                             -- 07  test %rsi,%rsi
   0x74, 0x5a,                                   -- 0a  je stub+0x66
   0x4d, 0x8b, 0x01,                             -- 0c  mov (%r9),%r8
   0x49, 0x83, 0xc1, 0x08,                       -- 0f  add $0x8,%r9
   0x4d, 0x85, 0xc0,                             -- 13  test %r8,%r8
   0x74, 0x4e,                                   -- 16  je stub+0x66
   0x45, 0x31, 0xd2,                             -- 18  xor %r10d,%r10d
   0x43, 0x8a, 0x04, 0x10,                       -- 1b  mov (%r8,%r10,1),%al
   0x84, 0xc0,                                   -- 1f  test %al,%al
   0x74, 0xe9,                                   -- 21  je stub+0xc
   0x3c, 0x3d,                                   -- 23  cmp $0x3d,%al
   0x74, 0xe5,                                   -- 25  je stub+0xc
   0x42, 0x3a, 0x04, 0x17,                       -- 27  cmp (%rdi,%r10,1),%al
   0x75, 0xdf,                                   -- 2b  jne stub+0xc
   0x49, 0xff, 0xc2,                             -- 2d  inc %r10
   0x49, 0x39, 0xf2,                             -- 30  cmp %rsi,%r10
   0x72, 0xe6,                                   -- 33  jb stub+0x1b
   0x43, 0x80, 0x3c, 0x10, 0x3d,                 -- 35  cmpb $0x3d,(%r8,%r10,1)
   0x75, 0xd0,                                   -- 3a  jne stub+0xc
   0x4f, 0x8d, 0x44, 0x10, 0x01,                 -- 3c  lea 0x1(%r8,%r10,1),%r8
   0x48, 0x89, 0xd6,                             -- 41  mov %rdx,%rsi
   0x48, 0x89, 0xca]                             -- 44  mov %rcx,%rdx

private def mmapRO : Bytes :=
  [0x48, 0x81, 0xec, 0x08, 0x10, 0x00, 0x00,     -- 00  sub $0x1008,%rsp
   0x48, 0x85, 0xf6,                             -- 07  test %rsi,%rsi
   0x0f, 0x84, 0x9f, 0x00, 0x00, 0x00,           -- 0a  je stub+0xaf
   0x48, 0x81, 0xfe, 0x00, 0x10, 0x00, 0x00,     -- 10  cmp $0x1000,%rsi
   0x0f, 0x83, 0x92, 0x00, 0x00, 0x00,           -- 17  jae stub+0xaf
   0x31, 0xc9,                                   -- 1d  xor %ecx,%ecx
   0x8a, 0x04, 0x0f,                             -- 1f  mov (%rdi,%rcx,1),%al
   0x84, 0xc0,                                   -- 22  test %al,%al
   0x0f, 0x84, 0x85, 0x00, 0x00, 0x00,           -- 24  je stub+0xaf
   0x88, 0x04, 0x0c,                             -- 2a  mov %al,(%rsp,%rcx,1)
   0x48, 0xff, 0xc1,                             -- 2d  inc %rcx
   0x48, 0x39, 0xf1,                             -- 30  cmp %rsi,%rcx
   0x72, 0xea,                                   -- 33  jb stub+0x1f
   0xc6, 0x04, 0x0c, 0x00,                       -- 35  movb $0x0,(%rsp,%rcx,1)
   0x48, 0xc7, 0xc7, 0x9c, 0xff, 0xff, 0xff,     -- 39  mov $0xffffffffffffff9c,%rdi
   0x48, 0x89, 0xe6,                             -- 40  mov %rsp,%rsi
   0x31, 0xd2,                                   -- 43  xor %edx,%edx
   0x45, 0x31, 0xd2,                             -- 45  xor %r10d,%r10d
   0xb8, 0x01, 0x01, 0x00, 0x00,                 -- 48  mov $0x101,%eax
   0x0f, 0x05,                                   -- 4d  syscall
   0x48, 0x85, 0xc0,                             -- 4f  test %rax,%rax
   0x78, 0x5b,                                   -- 52  js stub+0xaf
   0x49, 0x89, 0xc0,                             -- 54  mov %rax,%r8
   0x48, 0x89, 0xc7,                             -- 57  mov %rax,%rdi
   0x31, 0xf6,                                   -- 5a  xor %esi,%esi
   0xba, 0x02, 0x00, 0x00, 0x00,                 -- 5c  mov $0x2,%edx
   0xb8, 0x08, 0x00, 0x00, 0x00,                 -- 61  mov $0x8,%eax
   0x0f, 0x05,                                   -- 66  syscall
   0x48, 0x89, 0xc6,                             -- 68  mov %rax,%rsi
   0x41, 0xb9, 0x08, 0x00, 0x00, 0x00,           -- 6b  mov $0x8,%r9d
   0x48, 0x85, 0xf6,                             -- 71  test %rsi,%rsi
   0x7e, 0x1a,                                   -- 74  jle stub+0x90
   0x31, 0xff,                                   -- 76  xor %edi,%edi
   0xba, 0x01, 0x00, 0x00, 0x00,                 -- 78  mov $0x1,%edx
   0x41, 0xba, 0x02, 0x00, 0x00, 0x00,           -- 7d  mov $0x2,%r10d
   0x45, 0x31, 0xc9,                             -- 83  xor %r9d,%r9d
   0xb8, 0x09, 0x00, 0x00, 0x00,                 -- 86  mov $0x9,%eax
   0x0f, 0x05,                                   -- 8b  syscall
   0x49, 0x89, 0xc1,                             -- 8d  mov %rax,%r9
   0x4c, 0x89, 0xc7,                             -- 90  mov %r8,%rdi
   0xb8, 0x03, 0x00, 0x00, 0x00,                 -- 93  mov $0x3,%eax
   0x0f, 0x05,                                   -- 98  syscall
   0x48, 0x85, 0xf6,                             -- 9a  test %rsi,%rsi
   0x78, 0x10,                                   -- 9d  js stub+0xaf
   0x4c, 0x89, 0xc8,                             -- 9f  mov %r9,%rax
   0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff,           -- a2  cmp $0xfffffffffffff001,%rax
   0x73, 0x05,                                   -- a8  jae stub+0xaf
   0x48, 0x89, 0xf2,                             -- aa  mov %rsi,%rdx
   0xeb, 0x04,                                   -- ad  jmp stub+0xb3
   0x31, 0xc0,                                   -- af  xor %eax,%eax
   0x31, 0xd2,                                   -- b1  xor %edx,%edx
   0x48, 0x81, 0xc4, 0x08, 0x10, 0x00, 0x00,     -- b3  add $0x1008,%rsp
   0xc3]                                         -- ba  ret

private def munmap : Bytes :=
  [0x48, 0x85, 0xf6,                             -- 00  test %rsi,%rsi
   0x74, 0x08,                                   -- 03  je stub+0xd
   0xb8, 0x0b, 0x00, 0x00, 0x00,                 -- 05  mov $0xb,%eax
   0x0f, 0x05,                                   -- 0a  syscall
   0xc3,                                         -- 0c  ret
   0x31, 0xc0,                                   -- 0d  xor %eax,%eax
   0xc3]                                         -- 0f  ret

private def nativeStart : RtStub :=
  let register := membarrier MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
  -- CALL init jumps over registration, CALL main, MOV and JMP exit.
  let pre := captureArgs ++ [0x48, 0x83, 0xe4, 0xf0] ++ movImm 0xe8 (register.length + 13) ++ register
  { name := "_start", callMainRelocOff := some pre.length
    bytes := pre ++ movImm 0xe8 0 ++ [0x48, 0x89, 0xc7] ++
      movImm 0xe9 (initFeats.length + hasFeat.length) }

def nativeStubs : List RtStub :=
  [nativeStart,
   { name := "rt_init_feats", bytes := initFeats },
   { name := "rt_has_feat", bytes := hasFeat },
   { name := "rt_exit", bytes := exitGroup },
   -- The native contract also rejects zero-byte allocations.
   { name := "rt_alloc_aligned", bytes := [0x48, 0x85, 0xff, 0x74, 0x5b] ++ allocAligned },
   { name := "rt_free_cell", bytes := freeCell },
   { name := "rt_io_emit", bytes := ioEmit },
   { name := "rt_read_fd", bytes := [0x31, 0xc0, 0x0f, 0x05, 0xc3] },
   { name := "rt_write_fd", bytes := syscall SYS_write ++ [0xc3] },
   { name := "rt_mono_nanos", bytes := monoNanos },
   { name := "rt_futex_wait_eq", bytes := futexWaitEq },
   { name := "rt_global_barrier", bytes := globalBarrier },
   { name := "rt_spawn", bytes := spawn },
   { name := "rt_join", bytes := joinThread },
   { name := "memset", bytes := memset },
   { name := "memcpy", bytes := memcpy },
   { name := "memmove", bytes := memmove },
   { name := "memcmp", bytes := memcmp },
   { name := "rt_argc", bytes := argc },
   { name := "rt_argv", bytes := argv ++ copyString },
   { name := "rt_getenv", bytes := getenv ++ copyString },
   { name := "rt_mmap_ro", bytes := mmapRO },
   { name := "rt_munmap", bytes := munmap }]

def nativeBundle : RtBundle := assemble 0 nativeStubs

def lookupNativeSymbol (name : String) : Option Nat := nativeBundle.symbols.lookup name

/-- (disp32 field relative to the bundle, byte offset in .bss). -/
def nativeBssSites : List (Nat × Nat) :=
  let probe := nativeStart.bytes.length + initFeats.length
  let count := (lookupNativeSymbol "rt_argc").getD 0
  let args := (lookupNativeSymbol "rt_argv").getD 0
  let env := (lookupNativeSymbol "rt_getenv").getD 0
  [(7, 8), (19, 16), (31, 24), (probe - 6, 0), (probe + 11, 0),
   (count + 3, 8), (args + 3, 8), (args + 15, 16), (env + 3, 24)]

end LinuxSyscalls
