/* Apple Silicon (arm64-apple-darwin) C runtime for Lambek EmitLLVM and Ring-0 Native Mach-O.
 * Uses only public libSystem APIs (zero raw Darwin syscall numbers). */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/sysctl.h>
#include <time.h>
#include <unistd.h>
#include <os/os_sync_wait_on_address.h>

extern uint64_t lambek_entry(void);

/* Exported for Ring-0 Native Mach-O (loaded via ADRP+LDR against _rt_feat_mask). */
uint64_t rt_feat_mask = 0;

static uint64_t saved_argc = 0;
static char **saved_argv = NULL;
static char **saved_envp = NULL;

static int sysctl_flag(const char *name) {
    int v = 0;
    size_t len = sizeof(v);
    if (sysctlbyname(name, &v, &len, NULL, 0) == 0 && v != 0) return 1;
    return 0;
}

static void rt_init_feats(void) {
    uint64_t mask = (1ULL << 4); /* NEON is mandatory on Apple Silicon arm64 */
    if (sysctl_flag("hw.optional.arm.FEAT_PMULL") || sysctl_flag("hw.optional.arm.FEAT_AES"))
        mask |= (1ULL << 6); /* IsaFeat.pclmul */
    if (sysctl_flag("hw.optional.arm.FEAT_DotProd"))
        mask |= (1ULL << 8); /* IsaFeat.vnni (AArch64 dotprod) */
    rt_feat_mask = mask;
}

uint64_t rt_has_feat(uint64_t bit) {
    if (bit >= 64) return 0;
    return (rt_feat_mask >> bit) & 1ULL;
}

__attribute__((noreturn))
void rt_exit(uint64_t code) {
    _exit((int)(code & 0xff));
}

void *rt_alloc_aligned(uint64_t size, uint64_t align) {
    if (size == 0 || align == 0 || (align & (align - 1)) != 0) return NULL;
    if (size > UINT64_MAX - 16 - align) return NULL;
    size_t raw_len = (size_t)(size + 16 + align);
    void *raw = mmap(NULL, raw_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (raw == MAP_FAILED) return NULL;
    uintptr_t base = (uintptr_t)raw;
    uintptr_t aligned = (base + 16 + (align - 1)) & ~(uintptr_t)(align - 1);
    uint64_t *hdr = (uint64_t *)aligned;
    hdr[-2] = (uint64_t)base;
    hdr[-1] = (uint64_t)raw_len;
    return (void *)aligned;
}

void rt_free_cell(void *ptr, uint64_t unused_size) {
    (void)unused_size;
    if (!ptr) return;
    uint64_t *hdr = (uint64_t *)ptr;
    void *raw = (void *)(uintptr_t)hdr[-2];
    size_t raw_len = (size_t)hdr[-1];
    munmap(raw, raw_len);
}

void rt_io_emit(uint64_t v) {
    char buf[32];
    char *p = buf + sizeof(buf);
    *--p = '\n';
    do {
        *--p = (char)('0' + (v % 10));
        v /= 10;
    } while (v != 0);
    size_t left = (size_t)((buf + sizeof(buf)) - p);
    while (left > 0) {
        ssize_t n = write(1, p, left);
        if (n < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (n == 0) break;
        p += n;
        left -= (size_t)n;
    }
}

int64_t rt_read_fd(uint64_t fd, void *buf, uint64_t len) {
    ssize_t n = read((int)fd, buf, (size_t)len);
    return n < 0 ? -(int64_t)errno : (int64_t)n;
}

int64_t rt_write_fd(uint64_t fd, const void *buf, uint64_t len) {
    ssize_t n = write((int)fd, buf, (size_t)len);
    return n < 0 ? -(int64_t)errno : (int64_t)n;
}

uint64_t rt_mono_nanos(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int64_t rt_futex_wait_eq(void *addr, uint32_t expected) {
    int r = os_sync_wait_on_address(addr, (uint64_t)expected, 4, OS_SYNC_WAIT_ON_ADDRESS_NONE);
    return r < 0 ? -(int64_t)errno : (int64_t)r;
}

void rt_global_barrier(void) {
    /* Darwin has no cross-core membarrier(2). A local dmb ish cannot
     * enforce the global ordering required by the concurrency model. */
    __builtin_trap();
}

#define LAMBEK_PACKET_MAX 65504
#define LAMBEK_WORKER_STACK_SIZE (8 * 1024 * 1024)

typedef struct {
    pthread_t thread;
    void (*fn)(void *);
    uint64_t packet_len;
    _Alignas(16) uint8_t packet[LAMBEK_PACKET_MAX];
} LambekThread;

static void *lambek_worker_start(void *arg) {
    LambekThread *t = (LambekThread *)arg;
    t->fn(t->packet);
    return NULL;
}

void *rt_spawn(void (*fn)(void *), const void *packet, uint64_t len) {
    if (len > LAMBEK_PACKET_MAX) return NULL;
    LambekThread *t = (LambekThread *)malloc(sizeof(LambekThread));
    if (!t) return NULL;
    t->fn = fn;
    t->packet_len = len;
    if (packet && len > 0) memcpy(t->packet, packet, (size_t)len);
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) {
        free(t);
        return NULL;
    }
    int err = pthread_attr_setstacksize(&attr, LAMBEK_WORKER_STACK_SIZE);
    if (err == 0) err = pthread_create(&t->thread, &attr, lambek_worker_start, t);
    pthread_attr_destroy(&attr);
    if (err != 0) {
        free(t);
        return NULL;
    }
    return t;
}

void rt_join(void *handle, void *out_packet, uint64_t len) {
    LambekThread *t = (LambekThread *)handle;
    if (!t) return;
    pthread_join(t->thread, NULL);
    if (out_packet && len > 0) memcpy(out_packet, t->packet, (size_t)len);
    free(t);
}

uint64_t rt_argc(void) {
    return saved_argc;
}

static int64_t copy_cstr(const char *s, void *dst, uint64_t cap) {
    size_t n = strlen(s);
    if ((uint64_t)n > cap) return -1;
    if (n > 0) memcpy(dst, s, n);
    return (int64_t)n;
}

int64_t rt_argv(uint64_t idx, void *dst, uint64_t cap) {
    if (idx >= saved_argc || !saved_argv[idx]) return -1;
    return copy_cstr(saved_argv[idx], dst, cap);
}

int64_t rt_getenv(const char *key, uint64_t klen, void *dst, uint64_t cap) {
    if (klen == 0 || !saved_envp) return -1;
    for (char **ep = saved_envp; *ep; ep++) {
        const char *e = *ep;
        if (strncmp(e, key, (size_t)klen) == 0 && e[klen] == '=') {
            return copy_cstr(e + klen + 1, dst, cap);
        }
    }
    return -1;
}

typedef struct {
    void *ptr;
    uint64_t len;
} MmapRoResult;

MmapRoResult rt_mmap_ro(const char *path, uint64_t plen) {
    MmapRoResult fail = { NULL, 0 };
    if (plen == 0 || plen >= 4096) return fail;
    char cpath[4096];
    for (uint64_t i = 0; i < plen; i++) {
        if (path[i] == '\0') return fail;
        cpath[i] = path[i];
    }
    cpath[plen] = '\0';
    int fd = open(cpath, O_RDONLY);
    if (fd < 0) return fail;
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < 0) {
        close(fd);
        return fail;
    }
    uint64_t sz = (uint64_t)st.st_size;
    void *p = (void *)(uintptr_t)8; /* non-null sentinel for empty file */
    if (sz > 0) {
        p = mmap(NULL, (size_t)sz, PROT_READ, MAP_PRIVATE, fd, 0);
        if (p == MAP_FAILED) {
            close(fd);
            return fail;
        }
    }
    close(fd);
    MmapRoResult ok = { p, sz };
    return ok;
}

int64_t rt_munmap(void *ptr, uint64_t len) {
    if (len == 0) return 0;
    return munmap(ptr, (size_t)len) == 0 ? 0 : -(int64_t)errno;
}

int main(int argc, char **argv, char **envp) {
    saved_argc = (uint64_t)(argc > 0 ? argc : 0);
    saved_argv = argv;
    saved_envp = envp;
    rt_init_feats();
    uint64_t code = lambek_entry();
    return (int)(code & 0xff);
}
