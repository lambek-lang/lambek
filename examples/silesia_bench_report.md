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

## 3. Local Intel Core i7-9750H (AVX2, `tests/bench_silesia.py`, 720 / 720 Verified)

> **Methodological caveat:** Since `LambekZip/Main.lean` added an output-buffer warmup pass before `Io.monoNanos` inside `benchDecode`/`benchEncode`, whereas `tests/bench_silesia.py`'s 1-iteration C harness allocates a cold `malloc(64 MiB)` output buffer per invocation without pre-touching pages, single-shot decode timings in `bench_silesia.py` include minor page faults for C `zlib`/`zlib-ng`/`libdeflate` but not for `lambek-zip`. Use **§2 (Xeon AVX-512)** above — where both Lambek and C pre-warm identically — for strict apples-to-apples decode comparison against `libdeflate`. Compression is compute-bound and largely unaffected by output page faults.

### Decompression Summary (`bench_silesia.py`, CPUs 2 & 3, `runs=3`, Corpus / Geomean MB/s)

| Format | `lambek-zip` LLVM (`-v3`) | Ring-0 `lambek-zip` Native | `kim-em/lean-zip` (`-flto`) | C `zlib` | C `zlib-ng` | C `libdeflate` |
|---|---:|---:|---:|---:|---:|---:|
| **`raw`** | `914.2` / `944.7` | `598.7` / `623.7` | `195.8` / `197.0` | `328.5` / `321.3` | `476.7` / `486.8` | `686.1` / `671.8` |
| **`zlib`** | `850.1` / `872.4` | `567.0` / `587.0` | `74.7` / `77.5` | `279.4` / `275.9` | `542.6` / `535.2` | `652.3` / `638.0` |
| **`gzip`** | `863.8` / `887.9` | `555.6` / `570.1` | `97.9` / `105.2` | `279.2` / `272.9` | `544.2` / `535.3` | `657.2` / `642.1` |

### Compression Summary (`bench_silesia.py`, CPUs 2 & 3, `runs=3`, Ratio % @ Corpus MB/s)

| Format & Level | `lambek-zip` LLVM (`-v3`) | Ring-0 `lambek-zip` Native | `kim-em/lean-zip` (`-flto`) | C `zlib` | C `zlib-ng` | C `libdeflate` |
|---|---:|---:|---:|---:|---:|---:|
| **`raw L1`** | `34.11%` @ `60.1` | `34.11%` @ `33.3` | `38.33%` @ `188.9` | `36.45%` @ `74.6` | `44.41%` @ `173.3` | `34.68%` @ `161.2` |
| **`zlib L1`** | `34.11%` @ `74.9` | `34.11%` @ `36.6` | `38.33%` @ `68.6` | `36.45%` @ `70.4` | `44.41%` @ `214.4` | `34.68%` @ `156.6` |
| **`raw L6`** | `33.24%` @ `53.9` | `33.24%` @ `35.6` | `32.02%` @ `20.6` | `32.19%` @ `23.3` | `32.51%` @ `56.6` | `31.85%` @ `66.6` |
| **`zlib L6`** | `33.24%` @ `48.6` | `33.24%` @ `33.3` | `32.02%` @ `19.1` | `32.19%` @ `24.6` | `32.51%` @ `65.5` | `31.85%` @ `58.0` |
| **`gzip L6`** | `33.24%` @ `51.3` | `33.24%` @ `28.4` | `32.02%` @ `16.2` | `32.19%` @ `20.8` | `32.51%` @ `54.6` | `31.85%` @ `79.4` |
| **`raw L9`** | `32.81%` @ `30.6` | `32.81%` @ `23.1` | `31.37%` @ `1.6` | `31.92%` @ `8.4` | `31.88%` @ `20.2` | `31.48%` @ `24.1` |
| **`zlib L9`** | `32.81%` @ `38.5` | `32.81%` @ `23.1` | `31.37%` @ `1.5` | `31.92%` @ `9.0` | `31.88%` @ `18.0` | `31.48%` @ `26.1` |

### Per-File Local Decompression Breakdown (`bench_silesia.py`, `gzip` & `raw`, MB/s)

| File | Raw Bytes | `gzip` LLVM | `gzip` Native | `gzip` `lean-zip` | `gzip` `zlib` | `gzip` `zlib-ng` | `gzip` `libdeflate` | `raw` LLVM | `raw` Native | `raw` `zlib` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mozilla` | `51,220,480` | `644.5` | `416.3` | `82.5` | `255.5` | `469.6` | `581.6` | `677.0` | `441.7` | `296.5` |
| `webster` | `41,458,703` | `1,112.5` | `741.4` | `87.5` | `259.9` | `561.3` | `667.8` | `1,212.9` | `808.3` | `305.7` |
| `nci` | `33,553,445` | `2,114.2` | `1,428.3` | `120.5` | `501.2` | `1,107.6` | `1,209.7` | `2,480.2` | `1,773.7` | `723.9` |
| `samba` | `21,606,400` | `1,054.6` | `672.6` | `136.0` | `340.3` | `688.6` | `817.5` | `1,129.9` | `744.6` | `416.0` |
| `dickens` | `10,192,446` | `1,043.6` | `657.0` | `110.4` | `235.7` | `504.9` | `596.0` | `1,093.2` | `724.3` | `270.7` |
| `osdb` | `10,085,684` | `804.4` | `497.9` | `112.2` | `273.4` | `533.0` | `694.2` | `882.1` | `551.3` | `320.3` |
| `mr` | `9,970,564` | `887.6` | `547.6` | `110.4` | `256.7` | `495.0` | `629.9` | `936.0` | `594.7` | `294.3` |
| `x-ray` | `8,474,240` | `425.8` | `270.3` | `73.9` | `181.2` | `285.1` | `353.2` | `419.5` | `274.6` | `186.7` |
| `sao` | `7,251,944` | `384.6` | `237.4` | `80.1` | `215.0` | `329.5` | `409.2` | `387.6` | `243.1` | `240.9` |
| `reymont` | `6,627,202` | `1,154.2` | `768.0` | `122.5` | `268.3` | `649.9` | `718.0` | `1,270.8` | `880.6` | `327.1` |
| `ooffice` | `6,152,192` | `531.8` | `333.5` | `86.7` | `186.9` | `334.8` | `405.1` | `542.2` | `341.1` | `201.3` |
| `xml` | `5,345,280` | `2,005.8` | `1,351.0` | `180.9` | `465.9` | `1,011.8` | `1,166.6` | `2,172.4` | `1,544.3` | `586.5` |

---

## 4. Reproducibility

- Local runner: [tests/bench_silesia.py](../tests/bench_silesia.py) (requires passing prebuilt `--lambek-llvm-bin` / `--lambek-native-bin` `{level}` templates until the script's `main.count(call) != 1` check is updated to match `Main.lean`'s two `encodeInto` sites and its C harness is updated to warm `out` symmetrically).
- All 12 Silesia files are SHA-256 pinned, every decode is verified byte-for-byte against the reference file, every encode is cross-decoded with Python `zlib`, and `lambek-zip` LLVM and Ring-0 native outputs are verified bit-for-bit identical across all 720 cells.
