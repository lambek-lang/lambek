#!/usr/bin/env python3
"""Check and benchmark the LambekZip.Main binary stdin protocol on Linux.

    python3 tests/bench_inflate.py --self-test
    python3 tests/bench_inflate.py --lambek-bin ./inflate --leanc-bin ./lean-inflate \
        --hw --lambek-aarch64-bin ./inflate-arm --json /tmp/inflate.json

Supply prebuilt executables. The optional --leanc-aarch64-bin must have its
runtime available on the device. Only the reference and the wait4 launcher
are built here. All corpora are synthetic. MB means 1,000,000 decoded bytes.
Each invocation has a 30 s timeout and 2 MiB stdout limit. A capped rejection
must stay within 64 MiB total process RSS, including any Lean runtime.
"""
import argparse
from dataclasses import dataclass
import gzip
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from typing import Optional
import zlib

SEED = 0x1A3BE4
RAW, ZLIB, GZIP = range(3)
FORMATS = ("raw", "zlib", "gzip")
WBITS = (-15, 15, 31)
KIB = 1024
DEFAULT_CAP = 64 * 1024 * KIB
BOMB_RSS_KIB = 64 * KIB
HEADER = struct.Struct("<B3xI")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compress(data, wbits=-15, level=6, strategy=zlib.Z_DEFAULT_STRATEGY):
    encoder = zlib.compressobj(level, zlib.DEFLATED, wbits, 8, strategy)
    return encoder.compress(data) + encoder.flush()


def zheader(cmf=0x78, flags=0):
    return bytes([cmf, flags + (-(cmf * 256 + flags) % 31)])


def wrap(fmt, raw, data):
    if fmt == RAW:
        return raw
    if fmt == ZLIB:
        return zheader() + raw + struct.pack(">I", zlib.adler32(data))
    return (b"\x1f\x8b\x08\x00" + bytes(5) + b"\xff" + raw
            + struct.pack("<II", zlib.crc32(data), len(data)))


def optional_member(data, bad_crc=False):
    # FEXTRA (one subfield), FNAME, FCOMMENT, FHCRC, in RFC 1952 order.
    header = (b"\x1f\x8b\x08\x1e" + bytes(5) + b"\xff"
              b"\x07\x00LB\x03\x00\x00\x01\x02test.lbk\0a comment\0")
    crc = (zlib.crc32(header) & 0xffff) ^ bad_crc
    return header + struct.pack("<H", crc) + gzip.compress(data, mtime=0)[10:]


class Bits:
    """DEFLATE fields are little-endian, Huffman codes go MSB first."""
    def __init__(self):
        self.data = bytearray()
        self.pending = self.width = 0

    def put(self, value, width):
        self.pending |= value << self.width
        self.width += width
        while self.width >= 8:
            self.data.append(self.pending & 255)
            self.pending >>= 8
            self.width -= 8

    def code(self, value, width):
        self.put(int(f"{value:0{width}b}"[::-1], 2), width)

    def finish(self):
        self.put(0, -self.width % 8)
        return bytes(self.data)


def fixed_match(prefix, distance):
    # Force exactly this distance, even 32768, beyond zlib's match search.
    b = Bits()
    b.put(3, 3)  # final, fixed
    for v in prefix:
        if v < 144:
            b.code(48 + v, 8)
        else:
            b.code(400 + v - 144, 9)
    b.code(0xc5, 8)  # symbol 285, length 258
    extra = max(0, (distance - 1).bit_length() - 2)
    b.code(2 * extra + ((distance - 1) >> extra), 5)
    b.put((distance - 1) % (1 << extra), extra)
    b.code(0, 7)  # end of block
    return b.finish()


def deep_dynamic():
    # Complete literal tree with lengths 1..9,10,10. Both literal 9 and
    # EOB require a secondary lookup with a 9-bit primary table.
    b = Bits()
    chunk = bytes(range(10)) * 2048
    for i in range(7):
        b.put(4 + (i == 6), 3)
        b.put(0, 10)  # 257 literals/lengths and one distance
        b.put(15, 4)
        for width in [0] * 3 + [4] * 16:  # no repeats, CL symbols 0..15
            b.put(width, 3)
        for width in list(range(1, 11)) + [0] * 246 + [10, 1]:
            b.code(width, 4)
        for value in chunk:
            b.code((2 << value) - 2, value + 1)
        b.code(1023, 10)
    return chunk * 7, b.finish()


def stored(data):
    chunks = []
    for pos in range(0, len(data), 65535):
        block = data[pos:pos + 65535]
        n = len(block)
        chunks.append(struct.pack("<BHH", pos + n == len(data), n, n ^ 65535) + block)
    return b"".join(chunks)


def repeat(data, size):
    return (data * (size // len(data) + 1))[:size]


def payloads():
    rng = random.Random(SEED)
    size = 256 * KIB
    text = "".join(
        f"-- Read the next input word and update the rolling checksum for block {i}.\n"
        f"def step{i} (acc word : UInt64) : UInt64 := (acc + word) * {i * 17 + 3}\n"
        for i in range(512)).encode()
    # Keep each run longer than the history window, avoiding a long-distance
    # copy of the preceding sequence of runs.
    overlap = b"".join(repeat(b"abcdefg"[:d], size // 7 + 1) for d in range(1, 8))
    mixed = b"".join(struct.pack("<IIHH", i, i * 4, i % 31, 0)
                     + (rng.randbytes(96) if i % 8 == 0 else bytes(16))
                     for i in range(8192))
    return {"text_code": repeat(text, size), "rle_overlap": overlap[:size],
            "mixed_binary": mixed[:size], "stored_raw": rng.randbytes(size)}


def blocks(bench):
    for n in range(18):
        data = bytes(range(n))
        yield f"size_{n}", data, compress(data)
    data = bench["stored_raw"]
    yield "stored_single", data[:4096], compress(data[:4096], level=0)
    yield "stored_split", data, stored(data)
    for name, data in [("ascii", b"fixed ASCII text"), ("overlap", b"ababababab"),
                       ("rle", b"a" * 10000)]:
        yield name, data, compress(data, strategy=zlib.Z_FIXED)
    rng = random.Random(SEED)
    for d in (1, 2, 3, 5, 7, 8, 9, 15, 16, 17, 31, 32, 258, 32768):
        prefix = rng.randbytes(d)
        yield f"distance_{d}", prefix + repeat(prefix, 258), fixed_match(prefix, d)
    yield "deep_dynamic", *deep_dynamic()
    records = b"".join(b'{"id":%d,"ok":true,"tag":"%s"}\n' % (i, rng.randbytes(8).hex().encode())
                       for i in range(2048))
    for name, data in [("source", bench["text_code"]), ("json", records),
                       ("binary", bench["mixed_binary"]),
                       ("entropy", bytes(rng.randrange(224) for _ in range(64000)))]:
        raw = compress(data)
        require(raw[0] & 6 == 4, f"{name} missing dynamic block")
        yield name, data, raw
    data = bench["stored_raw"]
    yield "incompressible", data, compress(data)


@dataclass(frozen=True)
class Case:
    name: str
    fmt: int
    payload: bytes
    expected: Optional[bytes] = None
    param: int = 0
    kind: str = "valid"

    def packet(self, iters=None):
        if iters is None:
            return HEADER.pack(self.fmt, self.param) + self.payload
        return HEADER.pack(self.fmt + 16, iters) + self.payload


def valid_cases(bench):
    for name, data, raw in blocks(bench):
        for fmt in range(3):
            yield Case(name, fmt, wrap(fmt, raw, data), data)
    members = [b"first\x00" * 500, b"", b"last" * 321]
    multi = b"".join(map(optional_member, members))
    yield Case("members", GZIP, multi, b"".join(members))
    yield Case("members_exact_cap", GZIP, multi, b"".join(members), sum(map(len, members)))
    for fmt in range(3):
        data = b"x" * 4096
        yield Case("exact_cap", fmt, compress(data, WBITS[fmt]), data, len(data))
    prefix = bytes(range(256))
    data = prefix + repeat(prefix, 258)
    window = wrap(ZLIB, fixed_match(prefix, 256), data)
    yield Case("window_limit", ZLIB, zheader(8) + window[2:], data)

    rng = random.Random(SEED)
    strategies = [zlib.Z_DEFAULT_STRATEGY, zlib.Z_FILTERED, zlib.Z_HUFFMAN_ONLY,
                  zlib.Z_RLE, zlib.Z_FIXED]
    for i in range(90):
        wbits = (-15, *range(9, 16), 31)[i % 9]
        fmt = RAW if wbits < 0 else GZIP if wbits == 31 else ZLIB
        level, strategy = i % 10, strategies[(i // 10 + i) % 5]
        n = rng.randrange(1, 1 << (5 + i % 12))
        sample = rng.randbytes(rng.choice([1, 7, 127, n]))
        data = repeat(sample, n)
        yield Case(f"fuzz_{i}_w{wbits}_l{level}_s{strategy}", fmt,
                   compress(data, wbits, level, strategy), data)


def flipped(data, index, mask=1):
    out = bytearray(data)
    out[index] ^= mask
    return bytes(out)


def corrupt_streams():
    data = b"decoded" * 256
    raw = compress(data)
    z = wrap(ZLIB, raw, data)
    g = wrap(GZIP, raw, data)
    for fmt, stream, head, tail in [(ZLIB, z, 2, 4), (GZIP, g, 10, 8)]:
        yield "short_header", fmt, stream[:head - 1]
        yield "short_payload", fmt, stream[:head + len(raw) // 2]
        yield "short_trailer", fmt, stream[:-1]
        yield "checksum", fmt, flipped(stream, -tail)
    yield "fcheck", ZLIB, flipped(z, 1)
    yield "cm", ZLIB, zheader(0x77) + z[2:]
    yield "cinfo", ZLIB, zheader(0x88) + z[2:]
    yield "fdict", ZLIB, zheader(flags=32) + bytes(4) + z[2:]
    prefix = bytes(range(256)) + b"x"
    full = wrap(ZLIB, fixed_match(prefix, 257), prefix + repeat(prefix, 258))
    require(python_decode(ZLIB, full) == prefix + repeat(prefix, 258),
            "distance 257 should be valid before reducing the window")
    yield "small_window", ZLIB, zheader(8) + full[2:]
    yield "magic", GZIP, flipped(g, 0)
    yield "cm", GZIP, flipped(g, 2)
    yield "reserved_flags", GZIP, flipped(g, 3, 0xe0)
    yield "fhcrc", GZIP, optional_member(data, bad_crc=True)
    yield "isize", GZIP, flipped(g, -4)
    yield "bad_second_member", GZIP, g + flipped(g, -8)
    yield "short_payload", RAW, raw[:-1]
    yield "reserved_block", RAW, b"\x07"
    yield "stored_nlen", RAW, flipped(stored(data), 3)
    yield "before_start", RAW, fixed_match(b"a", 2)
    b = Bits()
    b.put(5, 3)
    b.put(0, 14)
    for width in [1, 1, 1, 0]:  # three symbols cannot all have 1-bit codes
        b.put(width, 3)
    yield "oversubscribed", RAW, b.finish() + bytes(8)
    # Symbols 16 and 0 have one-bit codes. The very first symbol is a
    # repeat of a previous length, but there is no previous length.
    b = Bits()
    b.put(5, 3)
    b.put(0, 14)
    for width in [1, 0, 0, 1]:
        b.put(width, 3)
    b.code(1, 1)
    yield "repeat_without_previous", RAW, b.finish() + bytes(8)


def python_decode(fmt, payload):
    """Check EOF explicitly, including the trailer of every gzip member."""
    output = bytearray()
    while True:
        # Some zlib builds check distances against all output of the current
        # call. With a reduced CINFO, force references through the window.
        small = fmt == ZLIB and payload and payload[0] < 0x78
        decoder = zlib.decompressobj(0 if small else WBITS[fmt])
        if small:
            for pos in range(0, len(payload), 128):
                part = payload[pos:pos + 128]
                while part and not decoder.eof:
                    output.extend(decoder.decompress(part, 1))
                    part = decoder.unconsumed_tail
                if decoder.eof:
                    break
        else:
            output.extend(decoder.decompress(payload, DEFAULT_CAP + 1))
        if not decoder.eof or len(output) > DEFAULT_CAP:
            raise zlib.error("incomplete or over limit")
        payload = decoder.unused_data
        if fmt != GZIP or not payload:
            return bytes(output)


def corpus(bench):
    valid = list(valid_cases(bench))
    cases = valid.copy()
    for name, fmt, stream in corrupt_streams():
        try:
            python_decode(fmt, stream)
        except zlib.error:
            cases.append(Case(name, fmt, stream, kind="corrupt"))
        else:
            raise ValueError(f"Python accepted corrupt {FORMATS[fmt]}/{name}")
    bomb = b"A" * (1024 * KIB)
    for fmt in range(3):
        stream = compress(bomb, WBITS[fmt])
        cases.append(Case("bomb_control", fmt, stream, bomb))
        cases.append(Case("bomb", fmt, stream, bomb, 4096, "cap"))
    multi = next(c for c in valid if c.name == "members")
    cases.append(Case("members_short_cap", GZIP, multi.payload, multi.expected,
                      len(multi.expected) - 1, "cap"))
    rng = random.Random(SEED)
    for i, case in enumerate(rng.sample(valid, 64)):
        pos, bit = rng.randrange(len(case.payload)), rng.randrange(8)
        stream = flipped(case.payload, pos, 1 << bit)
        try:
            decoded = python_decode(case.fmt, stream)
        except zlib.error:
            decoded = None
        cases.append(Case(f"flip_{i}_{case.name}_{pos}_{bit}", case.fmt, stream,
                          decoded, kind="flip"))
    for name, data in bench.items():
        raw = compress(data, level=0 if name == "stored_raw" else 6)
        for fmt in range(3):
            cases.append(Case(name, fmt, wrap(fmt, raw, data), data, kind="bench"))
    for case in cases:
        if case.kind in ("valid", "cap", "bench"):
            require(python_decode(case.fmt, case.payload) == case.expected,
                    f"Python mismatch {case.name}")
            require((len(case.expected) > (case.param or DEFAULT_CAP)) == (case.kind == "cap"),
                    f"bad cap fixture {case.name}")
    return cases


ZLIB_C = r"""
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <zlib.h>

static unsigned long long nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) exit(2);
    return 1000000000ULL * t.tv_sec + t.tv_nsec;
}

static int decode(int fmt, Bytef *src, unsigned len, Bytef *out, size_t cap, size_t *n) {
    static const int bits[] = {-15, 15, 31};
    *n = 0;
    do {
        z_stream s = {0};
        if (inflateInit2(&s, bits[fmt]) != Z_OK) return 2;
        // Honor small advertised windows even without INFLATE_STRICT.
        int small = fmt == 1 && len && src[0] < 0x78;
        if (small && inflateReset2(&s, 0) != Z_OK) {
            inflateEnd(&s);
            return 2;
        }
        s.next_in = src;
        s.avail_in = len;
        int rc;
        do {
            size_t room = cap + 1 - *n;  // allow a trailer at the exact cap
            unsigned chunk = small ? 1 : room > UINT_MAX ? UINT_MAX : (unsigned)room;
            s.next_out = out + *n;
            s.avail_out = chunk;
            rc = inflate(&s, Z_NO_FLUSH);
            *n += chunk - s.avail_out;
        } while (rc == Z_OK && *n <= cap);
        src = s.next_in;
        len = s.avail_in;
        inflateEnd(&s);
        if (rc == Z_MEM_ERROR || rc == Z_STREAM_ERROR) return 2;
        if (rc != Z_STREAM_END || *n > cap) return 1;
    } while (fmt == 2 && len);
    return 0;
}

int main(void) {
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) return 2;
    unsigned char h[8];
    if (fread(h, 1, 8, stdin) != 8 || h[1] || h[2] || h[3] ||
        (h[0] > 2 && (h[0] < 16 || h[0] > 18))) return 2;
    uint32_t param = h[4] | h[5] << 8 | h[6] << 16 | (uint32_t)h[7] << 24;
    int bench = h[0] >= 16;
    uint32_t iters = bench && param ? param : 1;
    size_t cap = !bench && param ? param : 64u << 20;
    size_t len = 0, size = 65536, n = 0;
    Bytef *src = malloc(size), *out = malloc(cap + 1);
    if (!src || !out) return 2;
    while (!feof(stdin)) {
        if (len == size) {
            size *= 2;
            src = realloc(src, size);
            if (!src) return 2;
        }
        len += fread(src + len, 1, size - len, stdin);
        if (ferror(stdin) || len > UINT_MAX) return 2;
    }
    unsigned long long start = bench ? nanos() : 0;
    for (uint32_t i = 0; i < iters; i++) {
        int rc = decode(h[0] & 3, src, (unsigned)len, out, cap, &n);
        if (rc) return rc;
    }
    if (bench) {
        if (printf("%llu\n%zu\n", nanos() - start, n) < 0) return 2;
    } else if (fwrite(out, 1, n, stdout) != n) return 2;
    free(src);
    free(out);
    return fflush(stdout) ? 2 : 0;
}
"""


# Batch many independent execs in one Orchard round trip. A tiny Linux parent
# avoids inheriting the Python process's high-water RSS on fork. No target libc,
# Python, time(1), or target compiler is needed to measure the static ELF.
# Input is a sequence of u32-length-prefixed packets. Neither the length nor
# the (wait status, stdout length, ru_maxrss) reply frame reaches the decoder.
LAUNCHER_C = r"""
typedef long word;
typedef unsigned int u32;
#ifdef __aarch64__
enum { READ=63, WRITE=64, CLOSE=57, SEEK=62, COPY=71, MEMFD=279, DUP=24,
       CLONE=220, EXEC=221, WAIT4=260, EXIT=93, SETITIMER=103, PRLIMIT64=261 };
__asm__(".global _start\n_start: mov x0, sp\nb run");
static word call(word id, word a, word b, word c, word d) {
    register word x0 asm("x0") = a, x1 asm("x1") = b, x2 asm("x2") = c,
                  x3 asm("x3") = d, x8 asm("x8") = id;
    asm volatile("svc 0" : "+r"(x0) : "r"(x1),"r"(x2),"r"(x3),"r"(x8) : "memory","cc");
    return x0;
}
#else
enum { READ=0, WRITE=1, CLOSE=3, SEEK=8, COPY=40, MEMFD=319, DUP=292,
       CLONE=56, EXEC=59, WAIT4=61, EXIT=60, SETITIMER=38, PRLIMIT64=302 };
__asm__(".global _start\n_start: mov %rsp,%rdi\ncall run");
static word call(word id, word a, word b, word c, word d) {
    register word r10 asm("r10") = d;
    asm volatile("syscall" : "+a"(id) : "D"(a),"S"(b),"d"(c),"r"(r10)
                 : "rcx","r11","memory","cc");
    return id;
}
#endif

__attribute__((noreturn)) static void quit(int status) {
    call(EXIT,status,0,0,0);
    __builtin_unreachable();
}
static word checked(word result) {
    if (result < 0) quit(120);
    return result;
}
static void copy(int dst, int src, word count) {
    while (count) {
        word n = checked(call(COPY,dst,src,0,count)); // sendfile
        if (!n) quit(121);
        count -= n;
    }
}
void run(word *stack) {
    if (stack[0] != 2) quit(122);
    for (;;) {
        u32 len;
        word got = checked(call(READ,0,(word)&len,4,0));
        if (!got) quit(0);
        if (got != 4) quit(123);
        word in = checked(call(MEMFD,(word)"input",1,0,0));
        word out = checked(call(MEMFD,(word)"output",1,0,0));
        copy(in,0,len);
        checked(call(SEEK,in,0,0,0));
        word pid = checked(call(CLONE,17,0,0,0)); // SIGCHLD, separate address space
        if (!pid) {
            static const word alarm[] = {0,0,30,0}, maxfile[] = {2<<20,2<<20};
            static const word nocore[] = {0,0};
            checked(call(PRLIMIT64,0,4,(word)nocore,0));  // RLIMIT_CORE
            checked(call(PRLIMIT64,0,1,(word)maxfile,0)); // RLIMIT_FSIZE
            checked(call(SETITIMER,0,(word)alarm,0,0));   // ITIMER_REAL
            checked(call(DUP,in,0,0,0));
            checked(call(DUP,out,1,0,0));
            call(EXEC,stack[2],(word)(stack+2),(word)(stack+4),0);
            quit(126);
        }
        struct { int status; u32 size; word rss; } reply;
        word usage[18];  // Linux LP64 struct rusage, ru_maxrss after two timevals
        checked(call(WAIT4,pid,(word)&reply.status,0,(word)usage));
        reply.rss = usage[4];
        reply.size = checked(call(SEEK,out,0,2,0));
        checked(call(SEEK,out,0,0,0));
        if (call(WRITE,1,(word)&reply,sizeof reply,0) != sizeof reply) quit(124);
        copy(1,out,reply.size);
        checked(call(CLOSE,in,0,0,0));
        checked(call(CLOSE,out,0,0,0));
        if (reply.status & 127) quit(0); // report the first crash or timeout
    }
}
"""


def build_launcher(work, arch):
    ld = "ld"
    obj = work / f"launch-{arch}.o"
    exe = obj.with_suffix("")
    flags = ["-mcx16"]
    link = ["-m", "elf_x86_64"]
    if arch == "aarch64":
        ld = shutil.which("ld.lld")
        if not ld:
            prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
            ld = Path(prefix) / "bin/ld.lld"
        flags = ["-march=armv8-a", "-mno-outline-atomics"]
        link = ["-m", "aarch64linux", "-z", "max-page-size=0x10000",
                "-z", "common-page-size=0x10000"]
    subprocess.run(["clang", f"--target={arch}-unknown-linux-gnu", *flags, "-O3",
                    "-ffreestanding", "-fno-stack-protector", "-x", "c", "-c", "-",
                    "-o", obj], input=LAUNCHER_C.encode(), check=True)
    subprocess.run([ld, "--static", "-nostdlib", *link, obj, "-o", exe], check=True)
    return exe


def orchard_run(*args):
    for attempt in range(3):
        p = subprocess.run(["orchard", *args], capture_output=True, timeout=180)
        if p.returncode == 0:
            return p
        if p.returncode not in (14, 255) or attempt == 2:
            raise ValueError(f"orchard {args} returned {p.returncode} "
                             f"{p.stderr[-1000:]!r} {p.stdout[:200]!r}")
        time.sleep(0.3 * (attempt + 1))


def orchard_push(local, path):
    orchard_run("push", local, path)


def remote(*args):
    return orchard_run("exec", "--", *args).stdout


def remote_zlib(work, directory):
    source = work / "driver.c"
    source.write_text(ZLIB_C)
    orchard_push(source, f"{directory}/driver.c")
    # Keep a missing development package separate from a broken driver.
    probe = remote("sh", "-c", f"""
cd {directory} || exit 1
for cc in clang cc gcc; do
    command -v "$cc" >/dev/null 2>&1 || continue
    if printf '#include <zlib.h>\\nint main(void){{return !zlibVersion();}}\\n' |
        "$cc" -O3 -x c - -lz -o probe && ./probe; then
        "$cc" -O3 -march=armv8-a -mno-outline-atomics driver.c -lz -o zlib || exit 1
        echo "$cc"
        exit 0
    fi
done
echo unavailable
""").strip()
    if probe == b"unavailable":
        print("WARN  skipping A10 zlib (no working target C compiler + zlib.h + -lz)",
              file=sys.stderr)
        return False
    require(probe in (b"clang", b"cc", b"gcc"), f"unexpected A10 zlib probe {probe!r}")
    print(f"A10 zlib built with {probe.decode()} -O3 -lz", file=sys.stderr)
    return True


def host_zlib(work, required):
    exe = work / "zlib"
    p = subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-mcx16",
                        "-O3", "-x", "c", "-", "-lz", "-o", exe],
                       input=ZLIB_C.encode(), capture_output=True)
    if p.returncode:
        error = p.stderr.decode(errors="replace")
        if not required and re.search(r"zlib.h.*not found|(?:cannot find|unable to find library).*?-lz",
                                      error):
            print(f"WARN  skipping host zlib\n{error}", file=sys.stderr)
            return None
        raise ValueError(f"host zlib build failed\n{error}")
    return exe


BAD_HEADERS = ([bytes(n) for n in range(8)]
               + [HEADER.pack(mode, 0) + b"\x03\x00" for mode in (3, 255)]
               + [flipped(HEADER.pack(RAW, 0), i) + b"\x03\x00" for i in (1, 2, 3)])
FRAME = struct.Struct("<iIQ")


def write_batch(path, cases, args):
    with path.open("wb") as file:
        def send(packet):
            file.write(struct.pack("<I", len(packet)))
            file.write(packet)

        for packet in BAD_HEADERS:
            send(packet)
        for case in cases:
            send(case.packet())
            if case.kind == "bench":
                send(case.packet(0))  # warm up and check that zero denotes one iteration
                for _ in range(args.runs):
                    send(case.packet(args.iters))


def replies(blob, label, cases, args):
    pos = 0

    def receive(name, allowed):
        nonlocal pos
        where = f"{label} {name}"
        require(pos + FRAME.size <= len(blob), f"{where} missing result frame")
        status, size, rss = FRAME.unpack_from(blob, pos)
        pos += FRAME.size
        require(pos + size <= len(blob), f"{where} short stdout")
        output = blob[pos:pos + size]
        pos += size
        code = os.waitstatus_to_exitcode(status)
        require(code != -14, f"{where} timed out")
        require(code >= 0, f"{where} signal {-code}")
        require(code in allowed, f"{where} exit {code}, expected {allowed}")
        require(not code or not output, f"{where} wrote {size} bytes on failure")
        return code, output, rss

    for i in range(len(BAD_HEADERS)):
        receive(f"bad_header_{i}", (2,))
    rows = []
    accepted = 0
    cap_rss = {}
    for case in cases:
        fmt = FORMATS[case.fmt]
        name = f"{fmt}/{case.name}"
        if case.kind == "flip":
            allowed = (0, 1)
        elif case.kind in ("corrupt", "cap"):
            allowed = (1,)
        else:
            allowed = (0,)
        code, output, rss = receive(name, allowed)
        if not code:
            expected = case.expected
            require(expected is not None, f"{label} {name} accepted an invalid mutation")
            if output != expected:
                first = next((i for i, (a, b) in enumerate(zip(output, expected)) if a != b),
                             min(len(output), len(expected)))
                raise ValueError(f"{label} {name} mismatch at byte {first}, "
                                 f"got {len(output)} bytes, expected {len(expected)}")
            accepted += case.kind == "flip"
        if case.kind == "cap":
            require(rss <= BOMB_RSS_KIB, f"{label} {name} cap rejection used {rss} KiB RSS")
            cap_rss[name] = rss
        if case.kind != "bench":
            continue
        timings = []
        for i in range(args.runs + 1):
            _, result, _ = receive(f"{name} timing {i}", (0,))
            match = re.fullmatch(rb"([0-9]+)\n([0-9]+)\n", result)
            require(match, f"{label} {name} bad timing reply {result[:100]!r}")
            ns, count = map(int, match.groups())
            require(ns > 0 and count == len(output),
                    f"{label} {name} invalid timing or byte count {ns}, {count}")
            if i:
                timings.append(ns)
        mb_s = statistics.median(len(output) * max(1, args.iters) * 1000 / ns for ns in timings)
        rows.append(dict(payload=case.name, format=fmt, compressed_bytes=len(case.payload),
                         decoded_bytes=len(output), elapsed_nanos=timings,
                         mb_s=round(mb_s, 3), peak_rss_kib=rss))
    require(pos == len(blob), f"{label} unexpected {len(blob) - pos} trailing bytes")
    counts = {kind: sum(c.kind == kind for c in cases)
              for kind in ("valid", "corrupt", "cap", "flip", "bench")}
    print(f"PASS  {label}  {len(BAD_HEADERS)} bad headers, {counts['valid']} valid, "
          f"{counts['corrupt']} corrupt, {counts['cap']} capped "
          f"(peak {max(cap_rss.values())} KiB), {counts['flip']} flips "
          f"({accepted} decoded), {len(rows)} benchmarks", file=sys.stderr)
    return dict(counts=dict(counts, bad_header=len(BAD_HEADERS)), accepted_flips=accepted,
                cap_rss_kib=cap_rss, benchmarks=rows)


def host_suite(work, batch, cases, args):
    binaries = {"lambek-inflate": args.lambek_bin, "leanc": args.leanc_bin}
    if not args.skip_zlib:
        binaries["zlib"] = host_zlib(work, args.self_test)
    launcher = build_launcher(work, "x86_64")
    results = {}
    for name, exe in binaries.items():
        if exe:
            with batch.open("rb") as file:
                p = subprocess.run([launcher, exe.resolve()], stdin=file, stdout=subprocess.PIPE,
                                   timeout=180, check=True)
            results[name] = replies(p.stdout, f"x86-64 {name}", cases, args)
    return results


def hardware_suite(work, batch, cases, args):
    launcher = build_launcher(work, "aarch64")
    directory = f"/tmp/{work.name}"
    require(remote("uname", "-m").strip() == b"aarch64", "expected AArch64 Orchard target")
    remote("mkdir", "-m", "700", directory)
    try:
        orchard_push(launcher, f"{directory}/launch")
        orchard_push(batch, f"{directory}/batch")
        names = []
        for name, exe in [("lambek-inflate", args.lambek_aarch64_bin),
                          ("leanc", args.leanc_aarch64_bin)]:
            if exe:
                orchard_push(exe.resolve(), f"{directory}/{name}")
                names.append(name)
        if not args.skip_zlib and remote_zlib(work, directory):
            names.append("zlib")
        results = {}
        for name in names:
            blob = remote("sh", "-c", f"cd {directory} && chmod +x launch {name} "
                          f"&& exec ./launch ./{name} <batch")
            results[name] = replies(blob, f"Apple A10 {name}", cases, args)
        return results
    finally:
        remote("rm", "-rf", directory)


def markdown(report):
    print(f"Median of {report['runs']} runs × {report['iters']} decodes after warmup. "
          "Peak RSS covers one decode.\n")
    for arch, suites in report["results"].items():
        print(f"### {arch}\n")
        print("| Payload | Format | " + " | ".join(
            f"{name} MB/s | {name} KiB" for name in suites) + " |")
        print("|---|---|" + "---:|---:|" * len(suites))
        for group in zip(*(s["benchmarks"] for s in suites.values())):
            print(f"| {group[0]['payload']} | {group[0]['format']} | " + " | ".join(
                f"{r['mb_s']:.2f} | {r['peak_rss_kib']}" for r in group) + " |")
        print()


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--self-test", action="store_true", help="require the host C reference")
    parser.add_argument("--lambek-bin", type=Path, help="host lambek-inflate executable")
    parser.add_argument("--leanc-bin", type=Path, help="host Lean C/RC executable")
    parser.add_argument("--skip-zlib", action="store_true", help="omit both C references")
    parser.add_argument("--runs", type=int, default=3, help="timed samples per case (default 3)")
    parser.add_argument("--iters", type=int, default=8, help="decodes per sample (default 8)")
    parser.add_argument("--json", type=Path, help="also save raw timings and measurements")
    parser.add_argument("--hw", action="store_true", help="also run on Apple A10 via Orchard")
    parser.add_argument("--lambek-aarch64-bin", type=Path, help="AArch64 lambek-inflate ELF")
    parser.add_argument("--leanc-aarch64-bin", type=Path, help="optional AArch64 Lean C/RC ELF")
    args = parser.parse_args()
    if args.runs < 1 or not 0 <= args.iters < 2**32:
        parser.error("expected positive --runs and unsigned 32-bit --iters")
    if args.self_test and args.skip_zlib:
        parser.error("--self-test requires zlib")
    if not (args.self_test or args.lambek_bin or args.leanc_bin or (args.hw and not args.skip_zlib)):
        parser.error("supply --self-test, --lambek-bin or --leanc-bin for the host comparison")
    if args.hw and not args.lambek_aarch64_bin:
        parser.error("--hw requires --lambek-aarch64-bin")
    if not args.hw and (args.lambek_aarch64_bin or args.leanc_aarch64_bin):
        parser.error("AArch64 binaries require --hw")
    if args.hw and not shutil.which("orchard"):
        sys.exit("CIRCUIT_BREAKER: orchard unavailable")
    for path in (args.lambek_bin, args.leanc_bin, args.lambek_aarch64_bin, args.leanc_aarch64_bin):
        if path and not path.is_file():
            parser.error(f"missing executable {path}")
    for path in (args.lambek_bin, args.leanc_bin):
        if path and not os.access(path, os.X_OK):
            parser.error(f"cannot execute {path}")
    cases = corpus(payloads())
    with tempfile.TemporaryDirectory(prefix="lambek_inflate_") as tmp:
        work = Path(tmp)
        batch = work / "batch"
        write_batch(batch, cases, args)
        results = {"x86-64": host_suite(work, batch, cases, args)}
        if args.hw:
            results["Apple A10 ARM64"] = hardware_suite(work, batch, cases, args)
    report = dict(seed=SEED, runs=args.runs, iters=max(1, args.iters), results=results)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    markdown(report)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, zlib.error, subprocess.SubprocessError) as exc:
        sys.exit(f"FAIL  {exc}")
