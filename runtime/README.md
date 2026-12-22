# Freestanding Linux x86-64 runtime

Copy `LinuxSyscalls.rtBundle.bytes` into executable `.text` at address `B`.
All symbol offsets are relative to `B`. Use `lookupSymbol` for constant-time
lookup and `rtBundle.symbols` for enumeration. Set the ELF entry to `_start`.

The only relocation is the call to `main`. At `P = B + mainCallPatchOff`,
keep the `e8` opcode and write `address(main) - (P + 5)` as a signed
little-endian 32-bit displacement at `P + 1`. Reject out-of-range targets.

## ABI

SysV integer arguments use `rdi, rsi, rdx` in order. Results use `rax`.
Words are 64 bits. Every syscall may clobber `rax, rcx, r11` and flags.
The last column lists additional clobbers. Returning stubs restore `rsp`
and preserve `rbx, rbp, r12–r15` and all XMM registers. No libc is required.

| Symbol and arguments | Linux syscall (number) | Result | Additional clobbers |
|---|---|---|---|
| `_start` | `membarrier` (324), `exit_group` (231) | Calls `main()`, exits with its result | Process entry |
| `rt_exit(status)` | `exit_group` (231) | Never returns | — |
| `rt_alloc_aligned(bytes, align)` | `mmap` (9) | Aligned pointer or zero | rdi, rsi, rdx, r8–r10 |
| `rt_free_cell(ptr)` | `munmap` (11) | Void, zero pointer is a no-op | rdi, rsi |
| `rt_io_emit(val)` | `write` (1) | Void, unsigned decimal and LF to fd 1 | rdi, rsi, rdx |
| `rt_read_fd(fd, ptr, len)` | `read` (0) | Signed byte count or `-errno` | — |
| `rt_write_fd(fd, ptr, len)` | `write` (1) | Signed byte count or `-errno` | — |
| `rt_mono_nanos()` | `clock_gettime` (228) | Monotonic nanoseconds or raw `-errno` bits | rdi, rsi |
| `rt_futex_wait_eq(addr, expected)` | `futex` (202) | Raw status, zero or `-errno` | rsi, rdx, r8–r10 |
| `rt_global_barrier()` | `membarrier` (324) | Void on success, traps on error | rdi, rsi |

The module also defines `SYS_open = 2` and `SYS_close = 3`.
The fd wrappers each issue one syscall, so short transfers and `EINTR`
reach the caller. Decimal output uses 32 stack bytes, retries `EINTR` and
short writes, and stops on other errors or zero progress.

## Cell ownership

For a nonzero power-of-two alignment, the allocator checks both additions in
`rawLen = bytes + 16 + align` for unsigned overflow. It requests
`mmap(0, rawLen, 3, 34, -1, 0)` for a private anonymous read/write mapping.
Invalid alignment, overflow and Linux errors in `[-4095, -1]` return zero.

The payload starts at `p = alignUp(rawBase + 16, align)`. The two preceding
little-endian words hold `rawBase` at `p - 16` and `rawLen` at `p - 8`.
Even a zero-byte request has room for one byte. Free the original pointer
exactly once. The header lets `rt_free_cell` unmap the whole mapping,
including alignment padding.

## Startup and synchronization

Linux `_start` requests `MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED` (16)
with flags zero before calling the entry point. Registration is best effort
so programs that never request a global barrier can run without kernel
support. On x86-64, startup also aligns `rsp` to 16 bytes.

`rt_global_barrier` requests `MEMBARRIER_CMD_PRIVATE_EXPEDITED` (8) with
flags zero. Any negative result traps with `ud2` on x86-64 or `brk #0` on
AArch64. Darwin arm64 always traps because it lacks this cross-core
operation. A local fence cannot establish ordering across all live threads.

`rt_futex_wait_eq` issues one `FUTEX_WAIT_PRIVATE` (128) with no timeout
on an aligned 32-bit word, comparing the low 32 bits of `expected`.
The caller must recheck the condition after return and arrange a wake
when changing the word.

## Linux thread lifetime

The native and LLVM runtimes on both architectures and the AArch64 stage
runtime use the first aligned 32-bit word of each handle as a live flag.
`rt_spawn` sets it to 1 before `clone`, so an immediate join is safe even
if the worker has yet to run. The flags include `CLONE_CHILD_CLEARTID`
(`0x00200000`, combined flags `0x250f00`). The raw `clone` arguments differ
by architecture.

| Linux ABI | flags | stack | parent_tid | tls | child_tid |
|---|---|---|---|---|---|
| x86-64 | rdi | rsi | rdx = 0 | r8 = 0 | r10 = handle |
| AArch64 | x0 | x1 | x2 = 0 | x3 = 0 | x4 = handle |

After writing its results the worker calls `exit(0)`, with a preceding
`dmb ish` on AArch64. Linux clears the word and issues `FUTEX_WAKE` once
the worker can no longer access the stack in user mode. `rt_join` uses an
acquire load (`movl` under x86 TSO or `ldar` on AArch64). For each nonzero
value it issues `FUTEX_WAIT` (0) with that expected value and rechecks on
every return. The kernel wake uses the shared futex operation, so the
private `rt_futex_wait_eq` helper is unsuitable here. Only after observing
zero may the sole joiner copy results and unmap the handle and stack.
