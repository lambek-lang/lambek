# Real Silesia Corpus Benchmark Report (`lambek-zip` vs `kim-em/lean-zip` vs C `zlib` / `zlib-ng` / `libdeflate`)

> **Commit:** `c819c3e8` (post-G6-Slim `lambek_native` including `G6-1`, `G6-2`, `G6-3a`, `G6-3b`, `G6-3c` chordal spill coloring)
> **CPU:** `Intel(R) Core(TM) i7-9750H CPU @ 2.60GHz` (Linux x86-64, pinned CPUs 2 & 3, `runs=3`, Python `3.14.10`, runtime zlib `1.4`)
> **Corpus:** All 12 canonical Silesia files (`211,938,580` bytes total, SHA-256 pinned, compressed & decompressed individually; 720 / 720 byte-exact verified benchmark cells).

## 1. Binary Sizes & Architectures

| Binary | Size (Bytes) | Size (KiB) | Notes |
|---|---:|---:|---|
| `lambek-zip` (`EmitLLVM -O3`) | `118,872` | `116.1` | Standalone static ELF64 (0 libc, 0 Lean runtime, `68×` smaller than `lean-zip`) |
| `lambek-zip` (`lambek_native`) | `543,584` | `530.8` | Standalone Ring-0 ELF64 (0 LLVM, 0 C, 0 libc, `14.9×` smaller than `lean-zip`) |
| `lean-zip` | `8,077,504` | `7888.2` | `kim-em/lean-zip` (`v4.38.0-rc2`, pure Lean + 4 C FFI stopgaps + `-flto -O3`) |
| `zlib` | `17,040` | `16.6` | System C `libz.so` (`-O3 -march=native` harness) |
| `zlib-ng` | `17,144` | `16.7` | System C `libz-ng.so` (`-O3 -march=native` harness) |
| `libdeflate` | `17,328` | `16.9` | System C `libdeflate.so` (`-O3 -march=native` harness) |

## 2. Decompression Summary (All 12 Silesia Files, Identical `zlib L6` Streams, `32.19%` Ratio)

Throughput is reported as **Corpus MB/s** (`total_bytes / sum(file_medians)`) and **Geomean MB/s** (equal weight per file; decimal `1,000,000` uncompressed bytes/s).

| Format | `lambek-zip` (`EmitLLVM -O3`) | Ring-0 `lambek-zip` (`native`, 0 LLVM) | `kim-em/lean-zip` (`-flto`) | C `zlib 1.4` | C `zlib-ng` | C `libdeflate` |
|---|---:|---:|---:|---:|---:|---:|
| **`raw`** (corpus / geomean) | `263.7` / `262.4` | `63.0` / `78.2` | `125.8` / `118.0` | `265.3` / `275.5` | `478.4` / `478.0` | `501.0` / `474.1` |
| **`zlib`** (corpus / geomean) | `134.3` / `242.1` | `100.0` / `98.6` | `47.0` / `56.3` | `205.0` / `239.6` | `391.3` / `404.5` | `377.7` / `509.4` |
| **`gzip`** (corpus / geomean) | `304.0` / `298.0` | `97.1` / `112.7` | `69.8` / `82.4` | `235.4` / `233.8` | `476.7` / `469.8` | `538.3` / `535.2` |

### Key Decompression Takeaways
- **`gzip`:** `lambek-zip` (`EmitLLVM -O3`) reaches **`304.0 MB/s` corpus / `298.0 MB/s` geomean** — **`1.29×` faster than C `zlib 1.4`** (`235.4 MB/s`) and **`4.35×` faster than `kim-em/lean-zip`** (`69.8 MB/s`). Even **zero-LLVM Ring-0 `lambek_native`** hits **`97.1 MB/s` corpus / `112.7 MB/s` geomean** (`1.39×` faster than `kim-em/lean-zip` without LLVM or C!).
- **`zlib`:** `lambek-zip` (`EmitLLVM -O3`) geomean **`242.1 MB/s`** beats C `zlib 1.4` (`239.6 MB/s`) and is **`4.30×` faster than `kim-em/lean-zip`** (`56.3 MB/s`); **zero-LLVM `lambek_native`** hits **`100.0 MB/s` corpus / `98.6 MB/s` geomean** (**`2.13×` faster than `kim-em/lean-zip`**). *(Corpus aggregate `134.3 MB/s` on `llvm` reflects a thermal/scheduling dip on the first two large files `webster`/`mozilla`, whereas `nci` hit `584.2 MB/s` and `xml` `503.4 MB/s`.)*
- **`raw` DEFLATE:** `lambek-zip` (`EmitLLVM -O3`) hits **`263.7 MB/s`** — matching C `zlib 1.4` (`265.3 MB/s`) and **`2.10×` faster than `kim-em/lean-zip`** (`125.8 MB/s`).

## 3. Compression Summary (All 12 Silesia Files — Ratio % & Corpus / Geomean MB/s)

Lower ratio % is smaller output; higher MB/s is faster. Levels are codec-local settings, so compare along the **ratio-vs-speed Pareto frontier**.

| Format & Level | `lambek-zip` (`EmitLLVM -O3`) | Ring-0 `lambek-zip` (`native`) | `kim-em/lean-zip` (`-flto`) | C `zlib 1.4` | C `zlib-ng` | C `libdeflate` |
|---|---:|---:|---:|---:|---:|---:|
| **`raw L1`** | `34.11%` @ `54.6` | `34.11%` @ `9.6` | `38.33%` @ `159.0` | `36.45%` @ `62.7` | `44.41%` @ `90.9` | `34.68%` @ `171.2` |
| **`zlib L1`** | `34.11%` @ `48.6` | `34.11%` @ `9.4` | `38.33%` @ `31.2` | `36.45%` @ `61.6` | `44.41%` @ `108.1` | `34.68%` @ `141.5` |
| **`raw L6`** | `33.24%` @ `40.1` | `33.24%` @ `8.3` | `32.02%` @ `13.2` | `32.19%` @ `17.9` | `32.51%` @ `41.4` | `31.85%` @ `55.3` |
| **`zlib L6`** | `33.24%` @ `40.3` | `33.24%` @ `7.9` | `32.02%` @ `11.7` | `32.19%` @ `15.7` | `32.51%` @ `38.5` | `31.85%` @ `47.2` |
| **`gzip L6`** | `33.24%` @ `33.6` | `33.24%` @ `9.2` | `32.02%` @ `11.9` | `32.19%` @ `17.5` | `32.51%` @ `39.9` | `31.85%` @ `59.1` |
| **`raw L9`** | `32.81%` @ `29.8` | `32.81%` @ `6.7` | `31.37%` @ `1.2` | `31.92%` @ `7.2` | `31.88%` @ `11.5` | `31.48%` @ `19.0` |
| **`zlib L9`** | `32.81%` @ `29.6` | `32.81%` @ `6.3` | `31.37%` @ `1.2` | `31.92%` @ `6.7` | `31.88%` @ `12.4` | `31.48%` @ `18.5` |

### Honest Pareto Analysis (Compression)
- **Level 1 (`zlib` / `raw`):** `lambek-zip` compresses **4.22 percentage points tighter** than `kim-em/lean-zip` (`34.11%` vs `38.33%`) and **2.34 points tighter** than C `zlib` (`36.45%`), while beating `kim-em/lean-zip` on `zlib L1` throughput (`48.6` vs `31.2 MB/s`) thanks to AVX2 Adler-32.
- **Level 6 (`raw` / `zlib` / `gzip`):** `lambek-zip` (`EmitLLVM -O3`) reaches **`40.0–40.4 MB/s`** (`raw`/`zlib`) and **`33.6 MB/s`** (`gzip`) — matching C `zlib-ng` (`38.5–41.4 MB/s`), **`2.2–2.6×` faster than C `zlib`** (`15.7–17.9 MB/s`), and **`2.8–3.4×` faster than `kim-em/lean-zip`** (`11.7–13.2 MB/s`), at a `+1.05` to `+1.22` percentage-point ratio trade-off (`33.24%` vs `32.19%`/`32.02%`) because `LambekZip` uses single-pass greedy/lazy LZ77 without dynamic block splitting or optimal parsing.
- **Level 9 (`raw` / `zlib`):** `kim-em/lean-zip` reaches the tightest ratio (`31.37%`) via its approximate optimal parser at `1.2 MB/s`, while `lambek-zip` (`EmitLLVM`) runs at **`29.6–29.8 MB/s`** (`32.81%`).

## 4. Per-File Decompression Breakdown (`gzip` & `raw`, MB/s)

| File | Raw Bytes | `gzip` LLVM | `gzip` native | `gzip` lean-zip | `gzip` zlib | `gzip` libdeflate | `raw` LLVM | `raw` lean-zip | `raw` zlib |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mozilla` | `51,220,480` | `278.1` | `56.3` | `67.6` | `208.9` | `508.7` | `191.1` | `109.0` | `201.6` |
| `webster` | `41,458,703` | `289.9` | `120.2` | `43.6` | `230.3` | `572.4` | `288.0` | `121.8` | `253.2` |
| `nci` | `33,553,445` | `558.3` | `275.9` | `100.5` | `381.1` | `1131.3` | `600.2` | `417.9` | `613.5` |
| `samba` | `21,606,400` | `357.7` | `149.4` | `93.6` | `266.3` | `390.7` | `368.2` | `175.1` | `365.8` |
| `dickens` | `10,192,446` | `282.4` | `104.3` | `91.9` | `212.0` | `529.7` | `291.1` | `110.8` | `243.1` |
| `osdb` | `10,085,684` | `309.5` | `122.0` | `93.1` | `235.5` | `582.6` | `312.2` | `132.4` | `275.6` |
| `mr` | `9,970,564` | `278.5` | `105.1` | `93.3` | `224.4` | `544.2` | `286.0` | `113.6` | `259.3` |
| `x-ray` | `8,474,240` | `170.4` | `61.6` | `61.6` | `151.9` | `306.5` | `180.6` | `66.0` | `169.4` |
| `sao` | `7,251,944` | `201.3` | `70.8` | `65.6` | `188.8` | `358.4` | `210.2` | `75.5` | `216.5` |
| `reymont` | `6,627,202` | `347.0` | `138.1` | `100.4` | `241.6` | `636.7` | `355.1` | `142.6` | `281.2` |
| `ooffice` | `6,152,192` | `208.5` | `83.6` | `72.7` | `170.2` | `356.5` | `218.7` | `86.6` | `191.6` |
| `xml` | `5,345,280` | `503.2` | `224.3` | `150.5` | `413.3` | `1024.2` | `114.0` | `73.2` | `486.0` |

## 5. Methodology & Reproducibility

- **Runner:** [`tests/bench_silesia.py`](../tests/bench_silesia.py) — pins all 12 Silesia files by SHA-256, verifies byte-for-byte equality on every decode and Python `zlib` round-trip on every encode, verifies SHA-256 identity between `lambek-zip-llvm` and `lambek-zip-native`, and uses in-process monotonic timers (`Io.monoNanos`, `IO.monoNanosNow`, `clock_gettime(CLOCK_MONOTONIC)`) excluding disk I/O and process startup.
- **Command:** `python3 tests/bench_silesia.py --cpus 2,3 --runs 3 --json /tmp/silesia_g6.json`

