// Freestanding Linux ARMv8.0-A, AAPCS64.
.arch armv8-a
.bss
.balign 32
rt_feat_mask:
    .zero 8
rt_saved_argc:
    .zero 8
rt_saved_argv:
    .zero 8
rt_envp:
    .zero 8
.text
.equ THREAD_LEN, 0x820000
.equ HANDLE_LEN, 0x10000
.equ GUARD_LEN,  0x10000
.equ PACKET,     32
.equ CLONE_THREAD_FLAGS, 0x250f00  // VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | CHILD_CLEARTID

// x1 = raw length, retained across mmap.
.macro map_rw
    mov x0, xzr
    mov x2, #3                     // PROT_READ | PROT_WRITE
    mov x3, #34                    // MAP_PRIVATE | MAP_ANONYMOUS
    mov x4, #-1
    mov x5, xzr
    mov x8, #222                   // mmap
    svc #0
.endm

// x0 = futex address, w2 = expected value.
.macro futex op
    mov x1, #\op
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    mov x8, #98
    svc #0
.endm

// x0 = destination, x1 = source, x2 = exact byte count (possibly unaligned).
.macro copy_packet
    cbz x2, 2f
1:
    ldrb w3, [x1], #1
    strb w3, [x0], #1
    subs x2, x2, #1
    b.ne 1b
2:
.endm

.globl _start
.type _start, %function
_start:
    ldr x0, [sp]
    adrp x4, rt_saved_argc
    str x0, [x4, :lo12:rt_saved_argc]
    add x1, sp, #8
    adrp x4, rt_saved_argv
    str x1, [x4, :lo12:rt_saved_argv]
    add x1, x1, #8
    add x1, x1, x0, lsl #3
    adrp x4, rt_envp
    str x1, [x4, :lo12:rt_envp]
1:  ldr x2, [x1], #8
    cbnz x2, 1b
    mov x0, xzr
2:  ldp x2, x3, [x1], #16
    cbz x2, 5f
    cmp x2, #16                    // AT_HWCAP
    b.ne 2b
    tbz x3, #1, 3f
    mov x0, #0x210                 // ASIMD supplies NEON and CNT
3:  tbz x3, #4, 4f
    orr x0, x0, #0x40              // PMULL
4:  tbz x3, #20, 5f
    orr x0, x0, #0x100             // ASIMDDP
5:  adrp x1, rt_feat_mask
    str x0, [x1, :lo12:rt_feat_mask]
    mov x0, #16                    // REGISTER_PRIVATE_EXPEDITED
    mov x1, xzr
    mov x8, #283                   // membarrier, best effort
    svc #0
    bl lambek_entry
    b rt_exit
.size _start, .-_start

.globl rt_has_feat
.type rt_has_feat, %function
rt_has_feat:
    adrp x1, rt_feat_mask
    ldr x1, [x1, :lo12:rt_feat_mask]
    cmp x0, #64
    lsr x1, x1, x0
    and x1, x1, #1
    csel x0, x1, xzr, lo
    ret
.size rt_has_feat, .-rt_has_feat

.globl rt_exit
.type rt_exit, %function
rt_exit:
    mov x8, #94                    // exit_group
    svc #0
    brk #0
.size rt_exit, .-rt_exit

.globl rt_alloc_aligned
.type rt_alloc_aligned, %function
rt_alloc_aligned:
    cbz x0, .Lalloc_fail
    cbz x1, .Lalloc_fail
    sub x9, x1, #1
    tst x9, x1
    b.ne .Lalloc_fail
    adds x0, x0, #16
    b.cs .Lalloc_fail
    mov x9, x1
    adds x1, x0, x9
    b.cs .Lalloc_fail
    map_rw
    cmn x0, #4095
    b.cs .Lalloc_fail
    add x2, x0, #15                // alignUp(base + 16, align)
    add x2, x2, x9
    neg x9, x9
    and x2, x2, x9
    stp x0, x1, [x2, #-16]
    mov x0, x2
    ret
.Lalloc_fail:
    mov x0, xzr
    ret
.size rt_alloc_aligned, .-rt_alloc_aligned

.globl rt_free_cell
.type rt_free_cell, %function
rt_free_cell:
    cbz x0, .Lfree_done
    ldp x0, x1, [x0, #-16]        // raw base and length including padding
    mov x8, #215                   // munmap
    svc #0
.Lfree_done:
    ret
.size rt_free_cell, .-rt_free_cell

.globl rt_io_emit
.type rt_io_emit, %function
rt_io_emit:
    sub sp, sp, #32
    add x1, sp, #31
    mov x3, #10
    strb w3, [x1]
.Ldigit:
    udiv x4, x0, x3
    msub x5, x4, x3, x0
    add w5, w5, #48
    strb w5, [x1, #-1]!
    mov x0, x4
    cbnz x0, .Ldigit
    add x2, sp, #32
    sub x2, x2, x1
.Lsend:
    mov x0, #1
    mov x8, #64                    // write
    svc #0
    cmn x0, #4                     // -EINTR
    b.eq .Lsend
    cmp x0, #0
    b.le .Lsent
    add x1, x1, x0
    subs x2, x2, x0
    b.ne .Lsend
.Lsent:
    add sp, sp, #32
    ret
.size rt_io_emit, .-rt_io_emit

.globl rt_read_fd
.type rt_read_fd, %function
rt_read_fd:
    mov x8, #63                    // read
    svc #0
    ret
.size rt_read_fd, .-rt_read_fd

.globl rt_write_fd
.type rt_write_fd, %function
rt_write_fd:
    mov x8, #64                    // write
    svc #0
    ret
.size rt_write_fd, .-rt_write_fd

.globl rt_mono_nanos
.type rt_mono_nanos, %function
rt_mono_nanos:
    sub sp, sp, #16
    mov x0, #1                     // CLOCK_MONOTONIC
    mov x1, sp
    mov x8, #113                   // clock_gettime
    svc #0
    tbnz x0, #63, .Ltime_done
    ldp x0, x1, [sp]
    movz x2, #(1000000000 & 65535)
    movk x2, #(1000000000 >> 16), lsl #16
    madd x0, x0, x2, x1
.Ltime_done:
    add sp, sp, #16
    ret
.size rt_mono_nanos, .-rt_mono_nanos

.globl rt_futex_wait_eq
.type rt_futex_wait_eq, %function
rt_futex_wait_eq:
    mov w2, w1
    futex 128                      // WAIT_PRIVATE
    ret
.size rt_futex_wait_eq, .-rt_futex_wait_eq

.globl rt_global_barrier
.type rt_global_barrier, %function
rt_global_barrier:
    mov x0, #8                     // PRIVATE_EXPEDITED
    mov x1, xzr
    mov x8, #283                   // membarrier
    svc #0
    tbz x0, #63, .Lbarrier_done
    brk #0                         // A local fence cannot provide a global barrier.
.Lbarrier_done:
    ret
.size rt_global_barrier, .-rt_global_barrier

.globl rt_spawn
.type rt_spawn, %function
rt_spawn:
    stp x19, x30, [sp, #-16]!
    mov x9, #(HANDLE_LEN-PACKET)
    cmp x2, x9
    b.hi .Lspawn_fail
    mov x9, x0                     // Linux preserves x9-x11 across svc
    mov x10, x1
    mov x11, x2
    mov x1, #THREAD_LEN
    map_rw
    cmn x0, #4095
    b.cs .Lspawn_fail
    mov x19, x0
    stp x1, x9, [x19, #8]
    str x11, [x19, #24]
    cbz x10, .Lguard
    add x0, x19, #PACKET
    mov x1, x10
    mov x2, x11
    copy_packet
.Lguard:
    add x0, x19, #HANDLE_LEN
    mov x1, #GUARD_LEN
    mov x2, xzr                    // PROT_NONE
    mov x8, #226                   // mprotect
    svc #0
    tbnz x0, #63, .Lunmap_failed_spawn
    mov w0, #1
    str w0, [x19]                  // Live before clone, cleared by Linux on exit.
    movz x0, #(CLONE_THREAD_FLAGS & 65535)
    movk x0, #(CLONE_THREAD_FLAGS >> 16), lsl #16
    add x1, x19, #THREAD_LEN       // top of 8 MiB stack
    mov x2, xzr
    mov x3, xzr                    // tls (arg 4)
    mov x4, x19                    // child_tid (arg 5, CLONE_BACKWARDS)
    mov x8, #220                   // clone
    svc #0
    cbz x0, .Lchild
    tbnz x0, #63, .Lunmap_failed_spawn
    mov x0, x19
    b .Lrestore
.Lunmap_failed_spawn:
    mov x0, x19
    mov x1, #THREAD_LEN
    mov x8, #215                   // munmap
    svc #0
.Lspawn_fail:
    mov x0, xzr
.Lrestore:
    ldp x19, x30, [sp], #16
    ret
.Lchild:
    add x0, x19, #PACKET
    ldr x16, [x19, #16]
    blr x16
    dmb ish                        // Order packet stores before the kernel clears child_tid.
    mov x0, xzr
    mov x8, #93                    // exit this thread only
    svc #0
    brk #0
.size rt_spawn, .-rt_spawn

.globl rt_join
.type rt_join, %function
rt_join:
    stp x19, x30, [sp, #-16]!
    mov x19, x0
    mov x9, x1
    mov x10, x2
.Lwait:
    ldar w2, [x19]
    cbz w2, .Lready
    mov x0, x19
    futex 0                        // FUTEX_WAIT matches FUTEX_WAKE from Linux.
    b .Lwait
.Lready:
    cbz x9, .Lunmap
    mov x0, x9
    add x1, x19, #PACKET
    mov x2, x10
    copy_packet
.Lunmap:
    mov x0, x19
    ldr x1, [x19, #8]
    mov x8, #215                   // munmap
    svc #0
    ldp x19, x30, [sp], #16
    ret
.size rt_join, .-rt_join

// Freestanding LLVM compiler-emitted memory intrinsics (AAPCS64, ARMv8.0-A).
.globl memset
.type memset, @function
memset:
    mov x3, x0
    and x1, x1, #0xff
    movz x4, #0x0101
    movk x4, #0x0101, lsl #16
    movk x4, #0x0101, lsl #32
    movk x4, #0x0101, lsl #48
    mul x1, x1, x4
    cmp x2, #8
    b.lo .Lmemset_byte
.Lmemset_word:
    str x1, [x3], #8
    sub x2, x2, #8
    cmp x2, #8
    b.hs .Lmemset_word
.Lmemset_byte:
    cbz x2, .Lmemset_done
.Lmemset_bloop:
    strb w1, [x3], #1
    subs x2, x2, #1
    b.ne .Lmemset_bloop
.Lmemset_done:
    ret
.size memset, .-memset

.globl memcpy
.type memcpy, @function
memcpy:
    mov x3, x0
    cmp x2, #8
    b.lo .Lmemcpy_byte
.Lmemcpy_word:
    ldr x4, [x1], #8
    str x4, [x3], #8
    sub x2, x2, #8
    cmp x2, #8
    b.hs .Lmemcpy_word
.Lmemcpy_byte:
    cbz x2, .Lmemcpy_done
.Lmemcpy_bloop:
    ldrb w4, [x1], #1
    strb w4, [x3], #1
    subs x2, x2, #1
    b.ne .Lmemcpy_bloop
.Lmemcpy_done:
    ret
.size memcpy, .-memcpy

.globl memmove
.type memmove, @function
memmove:
    cbz x2, .Lmemmove_done
    cmp x0, x1
    b.eq .Lmemmove_done
    b.lo memcpy
    sub x4, x0, x1
    cmp x4, x2
    b.hs memcpy
    add x3, x0, x2
    add x1, x1, x2
    cmp x2, #8
    b.lo .Lmemmove_byte
.Lmemmove_word:
    ldr x4, [x1, #-8]!
    str x4, [x3, #-8]!
    sub x2, x2, #8
    cmp x2, #8
    b.hs .Lmemmove_word
.Lmemmove_byte:
    cbz x2, .Lmemmove_done
.Lmemmove_bloop:
    ldrb w4, [x1, #-1]!
    strb w4, [x3, #-1]!
    subs x2, x2, #1
    b.ne .Lmemmove_bloop
.Lmemmove_done:
    ret
.size memmove, .-memmove

.globl memcmp
.type memcmp, @function
memcmp:
    cbz x2, .Lmemcmp_eq
.Lmemcmp_loop:
    ldrb w3, [x0], #1
    ldrb w4, [x1], #1
    subs w5, w3, w4
    b.ne .Lmemcmp_diff
    subs x2, x2, #1
    b.ne .Lmemcmp_loop
.Lmemcmp_eq:
    mov w0, wzr
    ret
.Lmemcmp_diff:
    mov w0, w5
    ret
.size memcmp, .-memcmp

.globl rt_argc
.type rt_argc, %function
rt_argc:
    adrp x4, rt_saved_argc
    ldr x0, [x4, :lo12:rt_saved_argc]
    ret
.size rt_argc, .-rt_argc

// x4 = string, x1 = destination, x2 = capacity. No partial writes.
.macro copy_string
    mov x0, xzr
1:  ldrb w5, [x4, x0]
    cbz w5, 2f
    add x0, x0, #1
    b 1b
2:  cmp x0, x2
    b.hi 4f
    mov x2, x0
    cbz x2, 3f
1:  sub x2, x2, #1
    ldrb w5, [x4, x2]
    strb w5, [x1, x2]
    cbnz x2, 1b
3:  ret
4:  mov x0, #-1
    ret
.endm

.globl rt_argv
.type rt_argv, %function
rt_argv:
    adrp x4, rt_saved_argc
    ldr x4, [x4, :lo12:rt_saved_argc]
    cmp x0, x4
    b.hs 4f
    adrp x4, rt_saved_argv
    ldr x4, [x4, :lo12:rt_saved_argv]
    ldr x4, [x4, x0, lsl #3]
    cbz x4, 4f
    copy_string
.size rt_argv, .-rt_argv

.globl rt_getenv
.type rt_getenv, %function
rt_getenv:
    adrp x4, rt_envp
    ldr x5, [x4, :lo12:rt_envp]
    cbz x1, 4f
.Lenv_next:
    ldr x4, [x5], #8
    cbz x4, 4f
    mov x6, xzr
.Lenv_byte:
    ldrb w7, [x4, x6]
    cbz w7, .Lenv_next
    cmp w7, #61
    b.eq .Lenv_next
    ldrb w8, [x0, x6]
    cmp w7, w8
    b.ne .Lenv_next
    add x6, x6, #1
    cmp x6, x1
    b.lo .Lenv_byte
    add x4, x4, x6
    ldrb w7, [x4], #1
    cmp w7, #61
    b.ne .Lenv_next
    mov x1, x2
    mov x2, x3
    copy_string
.size rt_getenv, .-rt_getenv

.globl rt_mmap_ro
.type rt_mmap_ro, %function
rt_mmap_ro:
    cbz x1, .Lmap_fail
    cmp x1, #4096
    b.hs .Lmap_fail
    sub sp, sp, #4096
    strb wzr, [sp, x1]
.Lpath:
    sub x1, x1, #1
    ldrb w2, [x0, x1]
    cbz w2, .Lpath_fail
    strb w2, [sp, x1]
    cbnz x1, .Lpath
    mov x0, #-100
    mov x1, sp
    mov x2, xzr
    mov x3, xzr
    mov x8, #56                    // openat
    svc #0
    add sp, sp, #4096
    cmp x0, #0
    b.lt .Lmap_fail
    mov x4, x0                     // fd survives lseek and mmap
    mov x1, xzr
    mov x2, #2
    mov x8, #62                    // lseek
    svc #0
    mov x1, x0                     // size survives mmap and close
    mov x6, #8                     // empty file
    cmp x0, #0
    b.le .Lmap_close
    mov x0, xzr
    mov x2, #1
    mov x3, #2
    mov x5, xzr
    mov x8, #222                   // mmap
    svc #0
    mov x6, x0
.Lmap_close:
    mov x0, x4
    mov x8, #57
    svc #0
    cmp x1, #0
    b.lt .Lmap_fail
    mov x0, x6
    cmn x0, #4095
    b.hs .Lmap_fail
    ret
.Lpath_fail:
    add sp, sp, #4096
.Lmap_fail:
    mov x0, xzr
    mov x1, xzr
    ret
.size rt_mmap_ro, .-rt_mmap_ro

.globl rt_munmap
.type rt_munmap, %function
rt_munmap:
    cbz x1, 1f
    mov x8, #215
    svc #0
    ret
1:  mov x0, xzr
    ret
.size rt_munmap, .-rt_munmap

.section .note.GNU-stack,"",%progbits
