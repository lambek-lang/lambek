# Silesia Corpus Benchmark Report (`LambekZip` vs `kim-em/lean-zip` vs C `zlib` / `zlib-ng` / `libdeflate`)

> **Date:** 2026-12-22 · **HEAD:** `eb665e352a`
> **Corpus:** All 12 canonical Silesia files (`211,938,580` bytes total, SHA-256 pinned, compressed and decompressed individually; 100% SHA-256 verified across every codec, format, and trial).
> **Environments:**
> 1. **Cloud Linux x86-64 (Intel Xeon, AVX-512 / VNNI / VPCLMULQDQ, 4 vCPUs):** strictly matched warmed multi-iteration decode & encode vs `libdeflate` HEAD (`01c8a30`) and system C `zlib`.
> 2. **Local Linux x86-64 (Intel Core i7-9750H @ 2.60 GHz, AVX2 / PCLMULQDQ, pinned CPUs 2 & 3):** `tests/bench_silesia.py --runs 3` against `kim-em/lean-zip`, system C `zlib`, `zlib-ng`, and `libdeflate`.

---

## 1. Binary Sizes & Architectures

| Binary | Size (Bytes) | Size (KiB) | Notes |
|---|---:|---:|---|
| `lambek-zip` (`EmitLLVM -O3`, `-mcx16`) | `146,912` | `143.5` | Standalone static ELF64 (`0` libc, `0` Lean runtime; runtime `cpuid`/`xgetbv` AVX2/AVX-512/VPCLMUL/VNNI dispatch; `55×` smaller than `lean-zip`) |
| `lambek-zip` (`EmitLLVM -O3`, `-march=x86-64-v3`) | `150,560` | `147.0` | Same IR compiled with x86-64-v3 baseline + runtime AVX-512/VNNI/VPCLMUL dispatch |
| `lambek-zip` (`lambek_native`, zero LLVM) | `394,904` | `385.6` | Standalone Ring-0 static PIE ELF64 (`0` LLVM, `0` C, `0` libc; runtime EVEX AVX-512/VNNI/VPCLMUL dispatch; `20.5×` smaller than `lean-zip`) |
| `lambek-zip` (`lambek_native` AArch64) | `304,792` | `297.6` | Standalone Ring-0 static PIE ELF64 (`0` LSE, `0` unknown insns, `64 KiB` `p_align`) |
| `lean-zip` (`kim-em/lean-zip`) | `8,077,504` | `7,888.2` | `v4.38.0-rc2`, Lean + C FFI + `-flto -O3` |
| `zlib` / `zlib-ng` / `libdeflate` harness | `17,040–17,328` | `16.6–16.9` | Dynamically linked C harness (`-O3 -march=native`) against system shared libraries |

---

## 2. Cloud Intel Xeon AVX-512 — Warmed Apples-to-Apples Shootout (5 Runs × Multi-Iter)

Both Lambek and the C harnesses (`libdeflate` HEAD `01c8a30` built with `-O3 -march=native`, and system `zlib`) execute an identical warmup pass before timing `clock_gettime(CLOCK_MONOTONIC)` across `3–10` iterations per run (median of 5 runs; decimal MB/s = `1,000,000` uncompressed bytes/s). All three formats (`raw`, `zlib`, `gzip`) decode identical `zlib -6` streams (`32.19%` aggregate ratio).

### Decompression Summary (All 12 Silesia Files, `211.94 MB`, Warmed Multi-Iter)

| Format | `lambek-zip` LLVM (`-mcx16`) | `lambek-zip` LLVM (`-v3`) | Ring-0 `lambek-zip` Native (0 LLVM) | C `libdeflate` HEAD (`01c8a30`) | C `zlib` | Best Lambek vs `libdeflate` | Native vs `zlib` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`raw`** (corpus / geomean) | `973.6` / `999.1` | **`978.5` / `1,012.1`** | `650.2` / `671.7` | `887.3` / `919.3` | `316.5` / `313.9` | **`1.103×` / `1.101×`** | **`2.05×`** |
| **`zlib`** (corpus / geomean) | **`914.0` / `946.1`** | `870.6` / `916.8` | `625.2` / `643.6` | `877.9` / `917.1` | `287.9` / `284.4` | **`1.041×` / `1.032×`** | **`2.17×`** |
| **`gzip`** (corpus / geomean) | **`924.3` / `944.3`** | `903.1` / `930.7` | `609.8` / `620.9` | `851.7` / `895.8` | `292.8` / `288.1` | **`1.085×` / `1.054×`** | **`2.08×`** |

### Per-File Decompression Breakdown on Xeon AVX-512 (`raw` & `gzip`, MB/s)

| File | Raw Bytes | `raw` LLVM (`-v3`) | `raw` Native | `raw` `libdeflate` | `raw` `zlib` | `gzip` LLVM (`-mcx16`) | `gzip` Native | `gzip` `libdeflate` | `gzip` `zlib` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mozilla` | `51,220,480` | `726.1` | `487.5` | `667.0` | `274.8` | `696.6` | `492.4` | `644.7` | `257.0` |
| `webster` | `41,458,703` | `1,254.6` | `804.3` | `1,123.1` | `305.5` | `1,151.2` | `743.8` | `993.5` | `282.7` |
| `nci` | `33,553,445` | `2,445.1` | `1,677.1` | `2,758.0` | `874.3` | `1,965.6` | `1,119.8` | `2,217.4` | `722.5` |
| `samba` | `21,606,400` | `1,257.5` | `802.6` | `1,284.9` | `412.1` | `1,186.3` | `694.4` | `1,121.6` | `362.3` |
| `dickens` | `10,192,446` | `1,240.9` | `708.6` | `738.8` | `232.3` | `1,179.3` | `705.2` | `952.0` | `248.4` |
| `osdb` | `10,085,684` | `863.1` | `578.7` | `845.8` | `313.8` | `915.5` | `630.7` | `976.6` | `281.0` |
| `mr` | `9,970,564` | `1,063.9` | `671.2` | `883.6` | `285.1` | `943.2` | `618.2` | `824.7` | `250.5` |
| `x-ray` | `8,474,240` | `454.8` | `328.7` | `397.2` | `169.0` | `452.8` | `291.9` | `359.5` | `156.8` |
| `sao` | `7,251,944` | `444.6` | `315.8` | `453.6` | `214.6` | `439.7` | `305.9` | `445.5` | `203.8` |
| `reymont` | `6,627,202` | `1,340.3` | `966.5` | `1,344.7` | `327.2` | `1,246.0` | `852.4` | `1,296.9` | `300.0` |
| `ooffice` | `6,152,192` | `578.5` | `367.1` | `417.1` | `183.7` | `566.3` | `388.5` | `483.5` | `181.8` |
| `xml` | `5,345,280` | `2,307.8` | `1,577.0` | `2,458.1` | `668.7` | `1,879.9` | `1,416.6` | `2,175.4` | `563.8` |

### Compression Summary on Xeon AVX-512 (All 12 Silesia Files, Warmed, 3 Runs)

| Format & Level | `lambek-zip` LLVM (`-v3`) | Ring-0 `lambek-zip` Native | C `libdeflate` HEAD | C `zlib` |
|---|---:|---:|---:|---:|
| **`raw L1`** | `34.11%` @ `83.1` | `34.11%` @ `51.4` | `34.68%` @ `197.1` | `36.45%` @ `93.2` |
| **`zlib L1`** | `34.11%` @ `81.8` | `34.11%` @ `50.6` | `34.68%` @ `190.0` | `36.45%` @ `88.4` |
| **`raw L6`** | `33.24%` @ `64.1` | `33.24%` @ `42.0` | `31.85%` @ `93.0` | `32.19%` @ `28.9` |
| **`zlib L6`** | `33.24%` @ `61.7` | `33.24%` @ `42.5` | `31.85%` @ `90.4` | `32.19%` @ `28.5` |
| **`gzip L6`** | `33.24%` @ `63.0` | `33.24%` @ `42.1` | `31.85%` @ `94.0` | `32.19%` @ `28.7` |
| **`raw L9`** | `32.81%` @ `47.1` | `32.81%` @ `34.8` | `31.48%` @ `42.8` | `31.92%` @ `11.6` |
| **`zlib L9`** | `32.81%` @ `46.9` | `32.81%` @ `35.1` | `31.48%` @ `42.6` | `31.92%` @ `11.6` |

- On Xeon AVX-512, `lambek-zip` LLVM beats `libdeflate` HEAD across all three decompression formats (`1.10×` raw, `1.04×` zlib, `1.09×` gzip) and `>3.0×` over C `zlib`; zero-LLVM Ring-0 native hits `610–650 MB/s` (`2.05–2.17×` C `zlib`, `~72%` of `libdeflate` HEAD).
- On compression, `LambekZip` uses a single-pass greedy/lazy LZ77 parser without dynamic block splitting or optimal parsing, giving a `+1.05` to `+1.39` percentage-point ratio trade-off at L6/L9 (`33.24%` / `32.81%` vs `libdeflate`'s `31.85%` / `31.48%`) while running `2.2×` faster than C `zlib` on LLVM (`1.47×` faster even on zero-LLVM native) at L6 and `3.0–4.1×` faster than C `zlib` at L9.

---

## 3. Local Intel Core i7-9750H (AVX2, Stock `tests/bench_silesia.py`, 720 / 720 Verified)

Both `lambek-zip` (single stock binary per backend, benchmark compression level passed in header) and the C harnesses (`zlib`, `zlib-ng`, `libdeflate`) perform a symmetric untimed warmup pass into `out` before timing (`CPUs 2 & 3`, `runs=3`, `no_turbo=1` 2.6 GHz local host).

### Decompression Summary (`bench_silesia.py`, CPUs 2 & 3, `runs=3`, Symmetric Warmed, Corpus / Geomean MB/s)

| Format | `lambek-zip` LLVM (`-march=native`) | Ring-0 `lambek-zip` Native | `kim-em/lean-zip` (`-flto`) | C `zlib` | C `zlib-ng` | C `libdeflate` |
|---|---:|---:|---:|---:|---:|---:|
| **`raw`** | **`871.0` / `902.2`** | `548.0` / `575.0` | `143.1` / `145.7` | `358.8` / `357.6` | `660.4` / `668.8` | `846.4` / `851.5` |
| **`zlib`** | **`712.0` / `737.0`** | `440.8` / `472.4` | `62.8` / `63.8` | `321.8` / `320.0` | `536.4` / `567.6` | `666.8` / `712.7` |
| **`gzip`** | `764.3` / `750.2` | `474.4` / `466.5` | `82.6` / `87.8` | `253.3` / `261.3` | `580.5` / `562.5` | **`803.2` / `808.2`** |

### Compression Summary (`bench_silesia.py`, CPUs 2 & 3, `runs=3`, Symmetric Warmed, Ratio % @ Corpus MB/s)

| Format & Level | `lambek-zip` LLVM (`-march=native`) | Ring-0 `lambek-zip` Native | `kim-em/lean-zip` (`-flto`) | C `zlib` | C `zlib-ng` | C `libdeflate` |
|---|---:|---:|---:|---:|---:|---:|
| **`raw L1`** | `34.11%` @ `54.8` | `34.11%` @ `23.8` | `38.33%` @ `182.3` | `36.45%` @ `79.3` | `44.41%` @ `155.3` | `34.68%` @ `189.3` |
| **`zlib L1`** | `34.11%` @ `58.4` | `34.11%` @ `26.2` | `38.33%` @ `68.5` | `36.45%` @ `77.0` | `44.41%` @ `191.6` | `34.68%` @ `182.4` |
| **`raw L6`** | `33.24%` @ `42.1` | `33.24%` @ `26.2` | `32.02%` @ `16.6` | `32.19%` @ `23.6` | `32.51%` @ `59.7` | `31.85%` @ `60.7` |
| **`zlib L6`** | `33.24%` @ `36.0` | `33.24%` @ `23.4` | `32.02%` @ `13.7` | `32.19%` @ `19.8` | `32.51%` @ `42.4` | `31.85%` @ `76.5` |
| **`gzip L6`** | **`33.24%` @ `51.3`** | `33.24%` @ `24.6` | `32.02%` @ `13.7` | `32.19%` @ `19.4` | `32.51%` @ `44.5` | `31.85%` @ `42.8` |
| **`raw L9`** | **`32.81%` @ `35.6`** | `32.81%` @ `21.2` | `31.37%` @ `1.3` | `31.92%` @ `7.7` | `31.88%` @ `12.9` | `31.48%` @ `24.6` |
| **`zlib L9`** | **`32.81%` @ `30.6`** | `32.81%` @ `17.2` | `31.37%` @ `1.2` | `31.92%` @ `7.5` | `31.88%` @ `13.5` | `31.48%` @ `21.3` |

### Per-File Local Decompression Breakdown (`bench_silesia.py`, Symmetric Warmed, `gzip` & `raw`, MB/s)

| File | Raw Bytes | `gzip` LLVM | `gzip` Native | `gzip` `lean-zip` | `gzip` `zlib` | `gzip` `zlib-ng` | `gzip` `libdeflate` | `raw` LLVM | `raw` Native | `raw` `zlib` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mozilla` | `51,220,480` | `622.5` | `376.0` | `74.1` | `272.7` | `521.8` | `680.8` | `643.3` | `398.3` | `313.8` |
| `webster` | `41,458,703` | `1,034.5` | `649.0` | `78.5` | `274.6` | `663.9` | `812.8` | `1,157.7` | `753.1` | `330.3` |
| `nci` | `33,553,445` | `2,105.5` | `1,398.5` | `115.6` | `635.1` | `1,761.2` | `2,154.8` | `2,294.9` | `1,677.1` | `889.3` |
| `samba` | `21,606,400` | `1,027.2` | `631.1` | `120.5` | `380.7` | `850.8` | `1,073.0` | `1,094.0` | `690.4` | `468.6` |
| `dickens` | `10,192,446` | `992.0` | `606.7` | `99.4` | `256.6` | `573.5` | `699.4` | `1,053.5` | `662.3` | `288.0` |
| `osdb` | `10,085,684` | `780.4` | `453.3` | `99.3` | `287.3` | `627.0` | `876.0` | `824.5` | `496.5` | `351.3` |
| `mr` | `9,970,564` | `840.0` | `510.5` | `101.0` | `58.0` | `557.2` | `733.1` | `882.8` | `540.8` | `314.2` |
| `x-ray` | `8,474,240` | `404.8` | `244.4` | `69.1` | `186.9` | `307.2` | `377.1` | `397.9` | `248.9` | `206.2` |
| `sao` | `7,251,944` | `369.1` | `211.0` | `25.9` | `217.5` | `346.4` | `439.4` | `365.9` | `216.9` | `258.7` |
| `reymont` | `6,627,202` | `240.0` | `181.5` | `110.9` | `298.9` | `169.2` | `958.6` | `1,212.1` | `807.3` | `355.2` |
| `ooffice` | `6,152,192` | `517.7` | `310.2` | `79.0` | `201.7` | `362.1` | `456.6` | `550.0` | `336.5` | `225.6` |
| `xml` | `5,345,280` | `1,889.9` | `1,209.9` | `165.9` | `535.6` | `1,479.1` | `1,862.8` | `2,089.4` | `1,441.4` | `744.9` |

---

## 4. Reproducibility

- Local runner: [tests/bench_silesia.py](../tests/bench_silesia.py) runs stock without binary overrides (`python3 tests/bench_silesia.py --cpus 2,3 --runs 3`), building one stock `lambek-zip` binary per backend and warming all C and Lambek output buffers symmetrically.
- All 12 Silesia files are SHA-256 pinned, every decode is verified byte-for-byte against the reference file, every encode is cross-decoded with Python `zlib`, and `lambek-zip` LLVM and Ring-0 native outputs are verified bit-for-bit identical across all 720 cells.
