# Freestanding Linux x86-64, SysV C ABI.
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
.equ CLONE_THREAD_FLAGS, 0x250f00  # VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | CHILD_CLEARTID

# %rsi = raw length, retained across mmap.
.macro map_rw
    xorl %edi, %edi
    movl $3, %edx                  # PROT_READ | PROT_WRITE
    movl $34, %r10d                # MAP_PRIVATE | MAP_ANONYMOUS
    movq $-1, %r8
    xorl %r9d, %r9d
    movl $9, %eax                  # mmap
    syscall
.endm

# %rdi = futex address, %edx = expected value.
.macro futex op
    movl $\op, %esi
    xorl %r10d, %r10d
    xorl %r8d, %r8d
    xorl %r9d, %r9d
    movl $202, %eax
    syscall
.endm

.globl _start
.type _start, @function
_start:
    movq (%rsp), %rax
    movq %rax, rt_saved_argc(%rip)
    leaq 8(%rsp), %rcx
    movq %rcx, rt_saved_argv(%rip)
    leaq 16(%rsp,%rax,8), %rcx
    movq %rcx, rt_envp(%rip)
    andq $-16, %rsp
    call rt_init_feats
    movl $16, %edi                 # REGISTER_PRIVATE_EXPEDITED
    xorl %esi, %esi
    movl $324, %eax                # membarrier, best effort
    syscall
    call lambek_entry
    movq %rax, %rdi
    jmp rt_exit
.size _start, .-_start

# Publish once, before any worker can be created. r8d holds the mask,
# r9d the maximum basic leaf, r10d leaf 1 ECX, r11d the enabled XCR0 bits.
.type rt_init_feats, @function
rt_init_feats:
    pushq %rbx
    xorl %r8d, %r8d
    xorl %eax, %eax
    cpuid
    testl %eax, %eax
    jz .Lfeat_done
    movl %eax, %r9d
    movl $1, %eax
    cpuid
    movl %ecx, %r10d
    testl $0x2, %ecx
    jz 1f
    orl $64, %r8d                  # PCLMULQDQ
1:  testl $0x200, %ecx
    jz 2f
    orl $32, %r8d                  # SSSE3
2:  testl $0x2000, %ecx
    jz 3f
    orl $1, %r8d                   # CX16
3:  testl $0x800000, %ecx
    jz 4f
    orl $512, %r8d                 # POPCNT
4:  andl $0x18000000, %ecx         # OSXSAVE and AVX
    cmpl $0x18000000, %ecx
    jne .Lfeat_done
    xorl %ecx, %ecx
    xgetbv
    movl %eax, %r11d
    andl $6, %eax
    cmpl $6, %eax
    jne .Lfeat_done
    testl $0x1000, %r10d
    jz 5f
    orl $4, %r8d                   # FMA3
5:  cmpl $7, %r9d
    jb .Lfeat_done
    movl $7, %eax
    xorl %ecx, %ecx
    cpuid
    movl %ebx, %eax
    andl $0x128, %eax              # AVX2 (bit 5) + BMI1 (bit 3) + BMI2 (bit 8)
    cmpl $0x128, %eax
    jne 6f
    orl $2, %r8d                   # AVX2 + BMI1 + BMI2
    testl $0x400, %ecx
    jz 6f
    orl $128, %r8d                 # VPCLMULQDQ
6:  andl $0xe6, %r11d
    cmpl $0xe6, %r11d
    jne .Lfeat_done
    andl $0xc0010000, %ebx
    cmpl $0xc0010000, %ebx
    jne .Lfeat_done
    orl $8, %r8d                   # AVX512F, BW and VL
    testl $0x800, %ecx
    jz .Lfeat_done
    orl $256, %r8d                 # AVX512VNNI
.Lfeat_done:
    movq %r8, rt_feat_mask(%rip)
    popq %rbx
    ret
.size rt_init_feats, .-rt_init_feats

.globl rt_has_feat
.type rt_has_feat, @function
rt_has_feat:
    xorl %eax, %eax
    cmpq $64, %rdi
    jae 1f
    movq rt_feat_mask(%rip), %rax
    movl %edi, %ecx
    shrq %cl, %rax
    andl $1, %eax
1:  ret
.size rt_has_feat, .-rt_has_feat

.globl rt_exit
.type rt_exit, @function
rt_exit:
    movl $231, %eax                # exit_group
    syscall
    ud2
.size rt_exit, .-rt_exit

.globl rt_alloc_aligned
.type rt_alloc_aligned, @function
rt_alloc_aligned:
    testq %rdi, %rdi
    jz .Lalloc_fail
    testq %rsi, %rsi
    jz .Lalloc_fail
    leaq -1(%rsi), %rax
    testq %rsi, %rax
    jnz .Lalloc_fail
    addq $16, %rdi
    jc .Lalloc_fail
    addq %rsi, %rdi
    jc .Lalloc_fail
    pushq %rsi
    movq %rdi, %rsi
    map_rw
    popq %rdx
    cmpq $-4095, %rax
    jae .Lalloc_fail
    leaq 15(%rax,%rdx), %rcx       # alignUp(base + 16, align)
    negq %rdx
    andq %rdx, %rcx
    movq %rax, -16(%rcx)
    movq %rsi, -8(%rcx)
    movq %rcx, %rax
    ret
.Lalloc_fail:
    xorl %eax, %eax
    ret
.size rt_alloc_aligned, .-rt_alloc_aligned

.globl rt_free_cell
.type rt_free_cell, @function
rt_free_cell:
    testq %rdi, %rdi
    jz .Lfree_done
    movq -8(%rdi), %rsi            # raw length includes header and padding
    movq -16(%rdi), %rdi
    movl $11, %eax                 # munmap
    syscall
.Lfree_done:
    ret
.size rt_free_cell, .-rt_free_cell

.globl rt_io_emit
.type rt_io_emit, @function
rt_io_emit:
    subq $32, %rsp
    leaq 31(%rsp), %rsi
    movb $10, (%rsi)
    movq %rdi, %rax
    movl $10, %ecx
.Ldigit:
    xorl %edx, %edx
    divq %rcx
    addb $48, %dl
    decq %rsi
    movb %dl, (%rsi)
    testq %rax, %rax
    jnz .Ldigit
    leaq 32(%rsp), %rdx
    subq %rsi, %rdx
    movl $1, %edi
.Lsend:
    movl $1, %eax                  # write
    syscall
    cmpq $-4, %rax                 # -EINTR
    je .Lsend
    testq %rax, %rax
    jle .Lsent
    addq %rax, %rsi
    subq %rax, %rdx
    jnz .Lsend
.Lsent:
    addq $32, %rsp
    ret
.size rt_io_emit, .-rt_io_emit

.globl rt_read_fd
.type rt_read_fd, @function
rt_read_fd:
    xorl %eax, %eax                # read
    syscall
    ret
.size rt_read_fd, .-rt_read_fd

.globl rt_write_fd
.type rt_write_fd, @function
rt_write_fd:
    movl $1, %eax                  # write
    syscall
    ret
.size rt_write_fd, .-rt_write_fd

.globl rt_mono_nanos
.type rt_mono_nanos, @function
rt_mono_nanos:
    subq $16, %rsp
    movl $1, %edi                  # CLOCK_MONOTONIC
    movq %rsp, %rsi
    movl $228, %eax                # clock_gettime
    syscall
    testq %rax, %rax
    js .Ltime_done
    imulq $1000000000, (%rsp), %rax
    addq 8(%rsp), %rax
.Ltime_done:
    addq $16, %rsp
    ret
.size rt_mono_nanos, .-rt_mono_nanos

.globl rt_futex_wait_eq
.type rt_futex_wait_eq, @function
rt_futex_wait_eq:
    movl %esi, %edx
    futex 128                      # WAIT_PRIVATE
    ret
.size rt_futex_wait_eq, .-rt_futex_wait_eq

.globl rt_global_barrier
.type rt_global_barrier, @function
rt_global_barrier:
    movl $8, %edi                  # PRIVATE_EXPEDITED
    xorl %esi, %esi
    movl $324, %eax                # membarrier
    syscall
    testq %rax, %rax
    jns .Lbarrier_done
    ud2                            # A local fence cannot provide a global barrier.
.Lbarrier_done:
    ret
.size rt_global_barrier, .-rt_global_barrier

.globl rt_spawn
.type rt_spawn, @function
rt_spawn:
    pushq %rbx
    cmpq $(HANDLE_LEN-PACKET), %rdx
    ja .Lspawn_fail
    pushq %rdi
    pushq %rsi
    pushq %rdx
    movl $THREAD_LEN, %esi
    map_rw
    popq %rcx
    popq %rsi
    popq %rdi
    cmpq $-4095, %rax
    jae .Lspawn_fail
    movq %rax, %rbx
    movq $THREAD_LEN, 8(%rbx)
    movq %rdi, 16(%rbx)
    movq %rcx, 24(%rbx)
    testq %rsi, %rsi
    jz .Lguard
    leaq PACKET(%rbx), %rdi
    rep movsb
.Lguard:
    leaq HANDLE_LEN(%rbx), %rdi
    movl $GUARD_LEN, %esi
    xorl %edx, %edx                # PROT_NONE
    movl $10, %eax                 # mprotect
    syscall
    testq %rax, %rax
    js .Lunmap_failed_spawn
    movl $1, (%rbx)                # Live before clone, cleared by Linux on exit.
    movl $CLONE_THREAD_FLAGS, %edi
    leaq THREAD_LEN(%rbx), %rsi    # top of 8 MiB stack
    xorl %edx, %edx
    movq %rbx, %r10                # child_tid (arg 4)
    xorl %r8d, %r8d                # tls (arg 5)
    movl $56, %eax                 # clone
    syscall
    testq %rax, %rax
    jz .Lchild
    js .Lunmap_failed_spawn
    movq %rbx, %rax
    popq %rbx
    ret
.Lunmap_failed_spawn:
    movq %rbx, %rdi
    movl $THREAD_LEN, %esi
    movl $11, %eax                 # munmap
    syscall
.Lspawn_fail:
    xorl %eax, %eax
    popq %rbx
    ret
.Lchild:
    leaq PACKET(%rbx), %rdi
    call *16(%rbx)
    xorl %edi, %edi
    movl $60, %eax                 # exit this thread only
    syscall
    ud2
.size rt_spawn, .-rt_spawn

.globl rt_join
.type rt_join, @function
rt_join:
    pushq %r12
    pushq %r13
    pushq %r14
    movq %rdi, %r12
    movq %rsi, %r13
    movq %rdx, %r14
.Lwait:
    movl (%r12), %eax              # TSO acquire
    testl %eax, %eax
    jz .Lready
    movq %r12, %rdi
    movl %eax, %edx
    futex 0                        # FUTEX_WAIT matches FUTEX_WAKE from Linux.
    jmp .Lwait
.Lready:
    testq %r13, %r13
    jz .Lunmap
    movq %r13, %rdi
    leaq PACKET(%r12), %rsi
    movq %r14, %rcx
    rep movsb
.Lunmap:
    movq %r12, %rdi
    movq 8(%r12), %rsi
    movl $11, %eax                 # munmap
    syscall
    popq %r14
    popq %r13
    popq %r12
    ret
.size rt_join, .-rt_join

# Freestanding LLVM compiler-emitted memory intrinsics (SysV C ABI).
.globl memset
.type memset, @function
memset:
    movq %rdi, %r8
    movl %esi, %eax
    movq %rdx, %rcx
    rep stosb
    movq %r8, %rax
    ret
.size memset, .-memset

.globl memcpy
.type memcpy, @function
memcpy:
    movq %rdi, %rax
    movq %rdx, %rcx
    rep movsb
    ret
.size memcpy, .-memcpy

.globl memmove
.type memmove, @function
memmove:
    movq %rdi, %rax
    testq %rdx, %rdx
    jz .Lmemmove_done
    cmpq %rsi, %rdi
    je .Lmemmove_done
    jb .Lmemmove_fwd
    movq %rdi, %rcx
    subq %rsi, %rcx
    cmpq %rdx, %rcx
    jae .Lmemmove_fwd
    leaq -1(%rdi,%rdx), %rdi
    leaq -1(%rsi,%rdx), %rsi
    movq %rdx, %rcx
    std
    rep movsb
    cld
    ret
.Lmemmove_fwd:
    movq %rdx, %rcx
    rep movsb
.Lmemmove_done:
    ret
.size memmove, .-memmove

.globl memcmp
.type memcmp, @function
memcmp:
    xorl %eax, %eax
    testq %rdx, %rdx
    jz .Lmemcmp_done
.Lmemcmp_loop:
    movzbl (%rdi), %ecx
    movzbl (%rsi), %r8d
    subl %r8d, %ecx
    jnz .Lmemcmp_diff
    incq %rdi
    incq %rsi
    decq %rdx
    jnz .Lmemcmp_loop
    ret
.Lmemcmp_diff:
    movl %ecx, %eax
.Lmemcmp_done:
    ret
.size memcmp, .-memcmp

.globl rt_argc
.type rt_argc, @function
rt_argc:
    movq rt_saved_argc(%rip), %rax
    ret
.size rt_argc, .-rt_argc

# r8 = string, rsi = destination, rdx = capacity. No partial writes.
.macro copy_string
    xorl %eax, %eax
1:  cmpb $0, (%r8,%rax)
    je 2f
    incq %rax
    jmp 1b
2:  cmpq %rdx, %rax
    ja 3f
    movq %rax, %rcx
    movq %rsi, %rdi
    movq %r8, %rsi
    rep movsb
    ret
3:  movq $-1, %rax
    ret
.endm

.globl rt_argv
.type rt_argv, @function
rt_argv:
    movq rt_saved_argc(%rip), %rax
    cmpq %rax, %rdi
    jae 3f
    movq rt_saved_argv(%rip), %rax
    movq (%rax,%rdi,8), %r8
    testq %r8, %r8
    jz 3f
    copy_string
.size rt_argv, .-rt_argv

.globl rt_getenv
.type rt_getenv, @function
rt_getenv:
    movq rt_envp(%rip), %r9
    testq %rsi, %rsi
    jz 3f
.Lenv_next:
    movq (%r9), %r8
    addq $8, %r9
    testq %r8, %r8
    jz 3f
    xorl %r10d, %r10d
.Lenv_byte:
    movb (%r8,%r10), %al
    testb %al, %al
    jz .Lenv_next
    cmpb $61, %al
    je .Lenv_next
    cmpb (%rdi,%r10), %al
    jne .Lenv_next
    incq %r10
    cmpq %rsi, %r10
    jb .Lenv_byte
    cmpb $61, (%r8,%r10)
    jne .Lenv_next
    leaq 1(%r8,%r10), %r8
    movq %rdx, %rsi
    movq %rcx, %rdx
    copy_string
.size rt_getenv, .-rt_getenv

.globl rt_mmap_ro
.type rt_mmap_ro, @function
rt_mmap_ro:
    subq $4104, %rsp               # 4096 bytes plus SysV entry alignment
    testq %rsi, %rsi
    jz .Lmap_fail
    cmpq $4096, %rsi
    jae .Lmap_fail
    xorl %ecx, %ecx
.Lpath:
    movb (%rdi,%rcx), %al
    testb %al, %al
    jz .Lmap_fail
    movb %al, (%rsp,%rcx)
    incq %rcx
    cmpq %rsi, %rcx
    jb .Lpath
    movb $0, (%rsp,%rcx)
    movq $-100, %rdi
    movq %rsp, %rsi
    xorl %edx, %edx
    xorl %r10d, %r10d
    movl $257, %eax                # openat
    syscall
    testq %rax, %rax
    js .Lmap_fail
    movq %rax, %r8                 # fd survives lseek and mmap
    movq %rax, %rdi
    xorl %esi, %esi
    movl $2, %edx
    movl $8, %eax                  # lseek
    syscall
    movq %rax, %rsi                # size survives mmap and close
    movl $8, %r9d                  # empty file
    testq %rsi, %rsi
    jle .Lmap_close
    xorl %edi, %edi
    movl $1, %edx
    movl $2, %r10d
    xorl %r9d, %r9d
    movl $9, %eax                  # mmap
    syscall
    movq %rax, %r9
.Lmap_close:
    movq %r8, %rdi
    movl $3, %eax
    syscall
    testq %rsi, %rsi
    js .Lmap_fail
    movq %r9, %rax
    cmpq $-4095, %rax
    jae .Lmap_fail
    movq %rsi, %rdx
    jmp .Lmap_done
.Lmap_fail:
    xorl %eax, %eax
    xorl %edx, %edx
.Lmap_done:
    addq $4104, %rsp
    ret
.size rt_mmap_ro, .-rt_mmap_ro

.globl rt_munmap
.type rt_munmap, @function
rt_munmap:
    testq %rsi, %rsi
    jz 1f
    movl $11, %eax
    syscall
    ret
1:  xorl %eax, %eax
    ret
.size rt_munmap, .-rt_munmap

.section .note.GNU-stack,"",@progbits
