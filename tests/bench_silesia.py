#!/usr/bin/env python3
"""Silesia whole-buffer benchmark. No Lake invocation in this repository.

Build external/lean-zip's silesiaBench once (see examples/silesia_bench_report.md),
or pass --lean-zip-bin and --silesia-dir explicitly.
Without overrides, use the existing extraction/backend tools and build temporary
binaries. Each Lambek override names one stock Main executable for all levels.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import statistics
import struct
import subprocess
import sys
import tempfile
import threading
import zlib

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".lake/build/bin"
EXTERNAL = ROOT / "external"
LEAN_ZIP = EXTERNAL / "lean-zip"
FORMATS = {"raw": -15, "zlib": 15, "gzip": 31}
LEVELS = (1, 6, 9)
LAMBEK = ("llvm", "native")
# Pin contents as well as file names. Ignore the distribution zip itself.
CORPUS = {
    "dickens": "b24c37886142e11d0ee687db6ab06f936207aa7f2ea1fd1d9a36763c7a507e6a",
    "mozilla": "657fc3764b0c75ac9de9623125705831ebbfbe08fed248df73bc2dc66e2a963b",
    "mr": "68637ed52e3e4860174ed2dc0840ac77d5f1a60abbcb13770d5754e3774d53e6",
    "nci": "fc63a31770947b8c2062d3b19ca94c00485a232bb91b502021948fee983e1635",
    "ooffice": "e7ee013880d34dd5208283d0d3d91b07f442e067454276095ded14f322a656eb",
    "osdb": "60f027179302ca3ad87c58ac90b6be72ec23588aaa7a3b7fe8ecc0f11def3fa3",
    "reymont": "0eac0114a3dfe6e2ee1f345a0f79d653cb26c3bc9f0ed79238af4933422b7578",
    "samba": "93ba07bc44d8267789c1d911992f40b089ffa2140b4a160fac11ccae9a40e7b2",
    "sao": "c2d0ea2cc59d4c21b7fe43a71499342a00cbe530a1d5548770e91ecd6214adcc",
    "webster": "6a68f69b26daf09f9dd84f7470368553194a0b294fcfa80f1604efb11143a383",
    "xml": "0e82e54e695c1938e4193448022543845b33020c8be6bf3bf3ead2224903e08c",
    "x-ray": "7de9fce1405dc44ae5e6813ed21cd5751e761bd4265655a005d39b9685d1c9ad",
}

# Each program links exactly one library. Like Main, warm up once with
# the same state and output allocation before timing one operation.
HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef LIBDEFLATE
#include <libdeflate.h>
#elif defined(ZNG)
#include <zlib-ng.h>
#define z_stream zng_stream
#define deflateInit2 zng_deflateInit2
#define inflateInit2 zng_inflateInit2
#define deflateReset zng_deflateReset
#define inflateReset zng_inflateReset
#define deflate zng_deflate
#define inflate zng_inflate
#define deflateEnd zng_deflateEnd
#define inflateEnd zng_inflateEnd
#else
#include <zlib.h>
#endif

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); exit(1); } } while (0)
static uint64_t now(void) {
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    CHECK(argc == 7 && !strcmp(argv[4], "1"));
    int enc = !strcmp(argv[1], "encode"), level = atoi(argv[3]);
    int raw = !strcmp(argv[2], "raw"), gz = !strcmp(argv[2], "gzip");
    FILE *f = fopen(argv[5], "rb");
    CHECK(f && !fseek(f, 0, SEEK_END));
    long len = ftell(f);
    CHECK(len > 0 && len <= (64 << 20));
    rewind(f);
    size_t n = len, cap = 64 << 20, size = 0;
    unsigned char *in = malloc(n), *out = malloc(cap);
    CHECK(in && out && fread(in, 1, n, f) == n);
    CHECK(!fclose(f));
#ifdef LIBDEFLATE
    struct libdeflate_compressor *c = enc ? libdeflate_alloc_compressor(level) : NULL;
    struct libdeflate_decompressor *d = enc ? NULL : libdeflate_alloc_decompressor();
    CHECK(c || d);
#else
    z_stream s = {0};
    int bits = raw ? -15 : gz ? 31 : 15;
    if (enc) CHECK(deflateInit2(&s, level, Z_DEFLATED, bits, 8, Z_DEFAULT_STRATEGY) == Z_OK);
    else CHECK(inflateInit2(&s, bits) == Z_OK);
#endif
    uint64_t start = 0;
    for (int pass = 0; pass < 2; ++pass) {
#ifndef LIBDEFLATE
        if (pass) CHECK((enc ? deflateReset(&s) : inflateReset(&s)) == Z_OK);
        s.next_in = in;
        s.avail_in = n;
        s.next_out = out;
        s.avail_out = cap;
#endif
        if (pass) start = now();
#ifdef LIBDEFLATE
        if (enc) {
            size = (raw ? libdeflate_deflate_compress : gz ? libdeflate_gzip_compress :
                    libdeflate_zlib_compress)(c, in, n, out, cap);
            CHECK(size);
        } else {
            CHECK((raw ? libdeflate_deflate_decompress : gz ? libdeflate_gzip_decompress :
                   libdeflate_zlib_decompress)(d, in, n, out, cap, &size) == LIBDEFLATE_SUCCESS);
        }
#else
        int status = enc ? deflate(&s, Z_FINISH) : inflate(&s, Z_FINISH);
        CHECK(status == Z_STREAM_END && !s.avail_in);
        size = s.total_out;
#endif
    }
    uint64_t ns = now() - start;
#ifdef LIBDEFLATE
    if (enc) libdeflate_free_compressor(c);
    else libdeflate_free_decompressor(d);
#else
    CHECK((enc ? deflateEnd(&s) : inflateEnd(&s)) == Z_OK);
#endif
    f = fopen(argv[6], "wb");
    CHECK(f && fwrite(out, 1, size, f) == size && !fclose(f));
    printf("%llu %zu\n", (unsigned long long)ns, size);
    free(in);
    free(out);
    return 0;
}
"""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def build(*args):
    subprocess.run(args, cwd=ROOT, check=True, env=dict(os.environ, LEAN_NUM_THREADS="1"))


def binaries(args, work):
    bins = {"lean-zip": args.lean_zip_bin.resolve(strict=True)}
    missing = []
    for backend in LAMBEK:
        override = getattr(args, f"lambek_{backend}_bin")
        if override:
            bins[backend] = override.resolve(strict=True)
        else:
            missing.append(backend)
            bins[backend] = work / backend
    if missing:
        # Refuse to mix backend versions if a concurrent build replaces a tool.
        tools = [TOOLS / f"lambek_{name}" for name in ("extract", *missing)]
        before = {path: path.stat() for path in tools}
        lirb = work / "zip.lirb"
        build(TOOLS / "lambek_extract", "--module", "LambekZip.Main", "--entry", "LambekZip.Main.runMain",
              "--emit", "lirb", "--out", lirb)
        if "native" in missing:
            build(TOOLS / "lambek_native", "--arch", "x86_64", lirb, "-o", bins["native"])
        if "llvm" in missing:
            ir = lirb.with_suffix(".ll")
            build(TOOLS / "lambek_llvm", lirb, "--target", "x86_64", "-o", ir)
            prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
            build("clang", "--target=x86_64-unknown-linux-gnu", "-O3", "-march=native",
                  "-static", "-nostdlib", f"--ld-path={prefix}/bin/ld.lld", "-mcx16",
                  ir, ROOT / "runtime/llvm_rt_x86_64.s", "-o", bins["llvm"])
        for path, old in before.items():
            new = path.stat()
            if (old.st_ino, old.st_mtime_ns) != (new.st_ino, new.st_mtime_ns):
                raise RuntimeError(f"{path} changed while building benchmark programs")
    src = work / "bench.c"
    src.write_text(HARNESS)
    for name, flags in [("zlib", ["-lz"]), ("libdeflate", ["-DLIBDEFLATE", "-ldeflate"]),
                        ("zlib-ng", ["-DZNG", "-lz-ng"])]:
        try:
            build("clang", "-O3", "-march=native", src, *flags, "-o", work / name)
        except subprocess.CalledProcessError:
            if name != "zlib-ng":
                raise
            print("Skipping optional zlib-ng (compile/link failed)", file=sys.stderr)
            continue
        bins[name] = work / name
    return bins


def verify(raw, output, fmt, encode):
    if encode:
        decoder = zlib.decompressobj(FORMATS[fmt])
        decoded = decoder.decompress(output, len(raw) + 1)
        if not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
            raise ValueError("incomplete, excessive or trailing compressed stream")
    else:
        decoded = output
    if decoded != raw:
        raise ValueError(f"expected {len(raw)} bytes {sha(raw)}, got {len(decoded)} {sha(decoded)}")


def sample(bins, codec, fmt, level, src, dst, warmup):
    """Return elapsed ns, output length and (when available) actual output."""
    if codec in LAMBEK:
        mode = list(FORMATS).index(fmt) + (3 if level else 0)
        # Stock mode 0..5 is the correctness gate. Mode 16..21 prints only
        # two integers. Never measure the process or infer time from I/O.
        header = (mode, level) if warmup else (mode + 16, (level << 24) | 1)
        result = subprocess.check_output([bins[codec]], input=struct.pack("<II", *header) + src.read_bytes())
        if warmup:
            return 0, len(result), result
        output = None
    else:
        op = "encode" if level else "decode"
        dst.unlink(missing_ok=True)
        result = subprocess.check_output([bins[codec], op, fmt, str(level), "1", src, dst],
                                         env=dict(os.environ, LEAN_NUM_THREADS="1"))
        output = dst.read_bytes()
    ns, size = map(int, result.split())
    if ns <= 0 or size <= 0 or (output is not None and size != len(output)):
        raise ValueError(f"invalid timer response {result!r}")
    return ns, size, output


def measure_file(args, work, bins, name, cancelled):
    raw_path = args.silesia_dir / name
    raw = raw_path.read_bytes()
    refs = {}
    for fmt, bits in FORMATS.items():
        ref = work / f"{name}.{fmt}"
        enc = zlib.compressobj(6, zlib.DEFLATED, bits)
        ref.write_bytes(enc.compress(raw) + enc.flush())
        refs[fmt] = ref
    codecs = [*LAMBEK, "lean-zip", "zlib", "libdeflate"]
    if "zlib-ng" in bins:
        codecs.append("zlib-ng")
    cases = [(fmt, 0) for fmt in FORMATS]
    cases += [(fmt, level) for level in LEVELS for fmt in ("raw", "zlib")]
    cases.append(("gzip", 6))
    rows = []
    rng = random.Random(name)
    dst = work / f"{name}.out"
    for fmt, level in cases:
        op = "encode" if level else "decode"
        src = raw_path if level else refs[fmt]
        source_hash = sha(src.read_bytes()) if not level else CORPUS[name]
        cells = {}
        for trial in range(args.runs + 1):
            rng.shuffle(codecs)
            for codec in codecs:
                if args.skip_slow_baselines and codec == "lean-zip" and level == 9:
                    continue
                if cancelled.is_set():
                    return []
                try:
                    ns, size, output = sample(bins, codec, fmt, level, src, dst, trial == 0)
                    digest = None
                    if output is not None:
                        verify(raw, output, fmt, level)
                        digest = sha(output)
                        del output
                    if not trial:
                        cells[codec] = dict(file=name, codec=codec, op=op, fmt=fmt, level=level,
                                            raw_bytes=len(raw), packed_bytes=size if level else src.stat().st_size,
                                            input_sha256=source_hash, output_sha256=digest, samples_ns=[])
                        continue
                    cell = cells[codec]
                    if size != (cell["packed_bytes"] if level else len(raw)):
                        raise ValueError(f"timed output length {size} differs from verified length")
                    if digest is not None and digest != cell["output_sha256"]:
                        raise ValueError("output changed across trials")
                    cell["samples_ns"].append(ns)
                except (ValueError, zlib.error, subprocess.CalledProcessError) as err:
                    cancelled.set()
                    raise RuntimeError(f"CIRCUIT_BREAKER: {name} {codec} {op} {fmt} "
                                       f"level={level} trial={trial}: {err}") from err
        if cells["llvm"]["output_sha256"] != cells["native"]["output_sha256"]:
            cancelled.set()
            raise RuntimeError(f"Lambek backends disagree on {name} {op} {fmt} L{level}")
        for cell in cells.values():
            cell["median_ns"] = statistics.median(cell["samples_ns"])
            cell["mb_s"] = len(raw) * 1000 / cell["median_ns"]
            cell["ratio_pct"] = 100 * cell["packed_bytes"] / len(raw)
            rows.append(cell)
        print(f"{name:8} {op} {fmt:4} {level}  " + "  ".join(
            f"{k} {v['mb_s']:.1f}" for k, v in sorted(cells.items())), flush=True)
    return rows


def summarize(rows):
    groups = {}
    for row in rows:
        key = tuple(row[k] for k in ("op", "fmt", "level", "codec"))
        groups.setdefault(key, []).append(row)
    for (op, fmt, level, codec), group in sorted(groups.items()):
        raw = sum(r["raw_bytes"] for r in group)
        packed = sum(r["packed_bytes"] for r in group)
        ns = sum(r["median_ns"] for r in group)
        yield dict(op=op, fmt=fmt, level=level, codec=codec, raw_bytes=raw, packed_bytes=packed,
                   ratio_pct=100 * packed / raw, mb_s=raw * 1000 / ns,
                   geomean_mb_s=statistics.geometric_mean(r["mb_s"] for r in group))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lambek-llvm-bin", type=Path)
    parser.add_argument("--lambek-native-bin", type=Path)
    parser.add_argument("--lean-zip-bin", type=Path, default=LEAN_ZIP / ".lake/build/bin/silesiaBench")
    parser.add_argument("--silesia-dir", type=Path, default=EXTERNAL / "silesia")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--json", type=Path, help="write all samples, sizes, digests and summaries")
    parser.add_argument("--quick", action="store_true", help="smoke test on xml only")
    parser.add_argument("--skip-slow-baselines", action="store_true",
                        help="skip only lean-zip level 9 encoding")
    parser.add_argument("--cpus", help="comma-separated CPU IDs, one independent file worker per CPU")
    args = parser.parse_args()
    if args.runs < (1 if args.quick else 3):
        parser.error("need at least three measured runs (one in quick mode)")
    cpus = [int(s) for s in args.cpus.split(",")] if args.cpus else [None]
    if len(set(cpus)) != len(cpus):
        parser.error("duplicate CPU")
    names = ["xml"] if args.quick else list(CORPUS)
    for name in names:
        if sha((args.silesia_dir / name).read_bytes()) != CORPUS[name]:
            parser.error(f"unexpected corpus contents for {name}")
    cpu_model = next(line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                     if line.startswith("model name"))
    with tempfile.TemporaryDirectory(prefix="silesia-") as tmp:
        work = Path(tmp)
        bins = binaries(args, work)
        info = {k: dict(bytes=p.stat().st_size, sha256=sha(p.read_bytes())) for k, p in bins.items()}
        shards = {cpu: [] for cpu in cpus}
        loads = dict.fromkeys(cpus, 0)
        sizes = {name: (args.silesia_dir / name).stat().st_size for name in names}
        for name in sorted(names, key=sizes.get, reverse=True):
            cpu = min(cpus, key=loads.get)
            shards[cpu].append(name)
            loads[cpu] += sizes[name]
        cancelled = threading.Event()

        def run_shard(cpu):
            if cpu is not None:
                os.sched_setaffinity(0, {cpu})
            rows = []
            for name in shards[cpu]:
                if cancelled.is_set():
                    break
                rows.extend(measure_file(args, work, bins, name, cancelled))
            return rows

        if args.skip_slow_baselines:
            print("Skipping lean-zip level 9 encoding")
        print("File assignments", shards, flush=True)
        with ThreadPoolExecutor(max_workers=len(cpus)) as pool:
            rows = [r for result in pool.map(run_shard, cpus) for r in result]
    totals = list(summarize(rows))
    for row in totals:
        print("{op} {fmt:4} {level} {codec:10} {ratio_pct:6.2f}% {mb_s:8.2f} MB/s "
              "geomean {geomean_mb_s:8.2f}".format(**row))
    if args.json:
        report = dict(cpu=cpu_model, shards=shards, runs=args.runs, python=sys.version,
                      zlib=zlib.ZLIB_RUNTIME_VERSION, binaries=info, rows=rows, totals=totals)
        if args.skip_slow_baselines:
            report["skipped"] = ["lean-zip level 9 encoding"]
        args.json.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
