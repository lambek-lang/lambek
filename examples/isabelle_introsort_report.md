# Isabelle Introsort on unsigned 64-bit words

**Intel(R) Core(TM) i7-9750H CPU @ 2.60GHz** · 6 cores / 12 logical CPUs · Linux x86_64 · Python 3.14.10 · HEAD `24721ea98f` (local working tree).

One warmup and **5 measured runs** per cell. All timings below give **median ms / million elements per second**. Speedups divide the baseline median by the measured median. Values above 1× favor the measured sort.

## Sequential sorts on 1,000,000 words

| Implementation | Random | Reversed | Sorted | Organ-pipe | Few-unique | Sawtooth |
|---|---|---|---|---|---|---|
| Native x86-64 | 240.070 / 4.17 | 95.134 / 10.51 | 97.091 / 10.30 | 485.661 / 2.06 | 147.401 / 6.78 | 147.709 / 6.77 |
| LLVM -O3 | 84.412 / 11.85 | 20.252 / 49.38 | 20.357 / 49.12 | 117.457 / 8.51 | 38.954 / 25.67 | 37.740 / 26.50 |
| g++ std::sort | 58.928 / 16.97 | 6.343 / 157.66 | 8.573 / 116.65 | 51.877 / 19.28 | 19.580 / 51.07 | 16.860 / 59.31 |
| clang++ std::sort | 56.812 / 17.60 | 6.542 / 152.86 | 8.555 / 116.89 | 53.858 / 18.57 | 20.600 / 48.54 | 17.665 / 56.61 |
| gcc qsort | 103.744 / 9.64 | 31.771 / 31.48 | 25.032 / 39.95 | 28.934 / 34.56 | 61.727 / 16.20 | 40.296 / 24.82 |
| Opt MLton | 157.002 / 6.37 | 61.570 / 16.24 | 63.135 / 15.84 | 690.587 / 1.45 | 103.844 / 9.63 | 109.002 / 9.17 |
| Opt Poly/ML | 1942.585 / 0.51 | 1491.702 / 0.67 | 1078.926 / 0.93 | 7132.439 / 0.14 | 2145.996 / 0.47 | 2610.324 / 0.38 |

## Parallel scaling

Depth limits the number of fork levels. A slice below 4,096 words or at depth zero goes to the sequential worker. Each worker computes its own introsort depth bound. The task column is an upper bound on leaf tasks. Timings include partitioning, spawn and join. The C++ baselines use one thread.

| Words | Pattern | Backend | Best depth | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|---|
| 1,000,000 | Random | Native x86-64 | 4 | 59.230 / 16.88 | 3.427× | 0.995× | 0.959× |
| 1,000,000 | Random | LLVM -O3 | 4 | 23.720 / 42.16 | 3.475× | 2.484× | 2.395× |
| 1,000,000 | Reversed | Native x86-64 | 4 | 30.407 / 32.89 | 3.140× | 0.209× | 0.215× |
| 1,000,000 | Reversed | LLVM -O3 | 2 | 7.091 / 141.02 | 2.907× | 0.894× | 0.923× |
| 1,000,000 | Few-unique | Native x86-64 | 4 | 50.054 / 19.98 | 2.895× | 0.391× | 0.412× |
| 1,000,000 | Few-unique | LLVM -O3 | 4 | 17.214 / 58.09 | 2.322× | 1.137× | 1.197× |
| 10,000,000 | Random | Native x86-64 | 4 | 837.294 / 11.94 | 2.748× | 0.770× | 0.770× |
| 10,000,000 | Random | LLVM -O3 | 4 | 343.380 / 29.12 | 2.821× | 1.877× | 1.877× |
| 10,000,000 | Reversed | Native x86-64 | 4 | 334.508 / 29.89 | 3.571× | 0.265× | 0.265× |
| 10,000,000 | Reversed | LLVM -O3 | 4 | 77.204 / 129.53 | 3.586× | 1.150× | 1.147× |
| 10,000,000 | Few-unique | Native x86-64 | 4 | 618.872 / 16.16 | 2.731× | 0.336× | 0.365× |
| 10,000,000 | Few-unique | LLVM -O3 | 4 | 185.718 / 53.85 | 2.327× | 1.119× | 1.216× |

### 1,000,000 words · Random

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 58.928 / 16.97 | — | — | — |
| clang++ std::sort | — | 1 | 56.812 / 17.60 | — | — | — |
| Native x86-64 | 0 | 1 | 202.990 / 4.93 | 1.000× | 0.290× | 0.280× |
| Native x86-64 | 1 | 2 | 167.487 / 5.97 | 1.212× | 0.352× | 0.339× |
| Native x86-64 | 2 | 4 | 97.821 / 10.22 | 2.075× | 0.602× | 0.581× |
| Native x86-64 | 3 | 8 | 61.534 / 16.25 | 3.299× | 0.958× | 0.923× |
| Native x86-64 | 4 | 16 | 59.230 / 16.88 | 3.427× | 0.995× | 0.959× |
| LLVM -O3 | 0 | 1 | 82.418 / 12.13 | 1.000× | 0.715× | 0.689× |
| LLVM -O3 | 1 | 2 | 69.581 / 14.37 | 1.184× | 0.847× | 0.816× |
| LLVM -O3 | 2 | 4 | 40.860 / 24.47 | 2.017× | 1.442× | 1.390× |
| LLVM -O3 | 3 | 8 | 26.588 / 37.61 | 3.100× | 2.216× | 2.137× |
| LLVM -O3 | 4 | 16 | 23.720 / 42.16 | 3.475× | 2.484× | 2.395× |

### 1,000,000 words · Reversed

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 6.343 / 157.66 | — | — | — |
| clang++ std::sort | — | 1 | 6.542 / 152.86 | — | — | — |
| Native x86-64 | 0 | 1 | 95.490 / 10.47 | 1.000× | 0.066× | 0.069× |
| Native x86-64 | 1 | 2 | 51.279 / 19.50 | 1.862× | 0.124× | 0.128× |
| Native x86-64 | 2 | 4 | 31.511 / 31.73 | 3.030× | 0.201× | 0.208× |
| Native x86-64 | 3 | 8 | 32.712 / 30.57 | 2.919× | 0.194× | 0.200× |
| Native x86-64 | 4 | 16 | 30.407 / 32.89 | 3.140× | 0.209× | 0.215× |
| LLVM -O3 | 0 | 1 | 20.610 / 48.52 | 1.000× | 0.308× | 0.317× |
| LLVM -O3 | 1 | 2 | 11.617 / 86.08 | 1.774× | 0.546× | 0.563× |
| LLVM -O3 | 2 | 4 | 7.091 / 141.02 | 2.907× | 0.894× | 0.923× |
| LLVM -O3 | 3 | 8 | 7.794 / 128.30 | 2.644× | 0.814× | 0.839× |
| LLVM -O3 | 4 | 16 | 7.180 / 139.27 | 2.870× | 0.883× | 0.911× |

### 1,000,000 words · Few-unique

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 19.580 / 51.07 | — | — | — |
| clang++ std::sort | — | 1 | 20.600 / 48.54 | — | — | — |
| Native x86-64 | 0 | 1 | 144.915 / 6.90 | 1.000× | 0.135× | 0.142× |
| Native x86-64 | 1 | 2 | 99.863 / 10.01 | 1.451× | 0.196× | 0.206× |
| Native x86-64 | 2 | 4 | 64.011 / 15.62 | 2.264× | 0.306× | 0.322× |
| Native x86-64 | 3 | 8 | 63.089 / 15.85 | 2.297× | 0.310× | 0.327× |
| Native x86-64 | 4 | 16 | 50.054 / 19.98 | 2.895× | 0.391× | 0.412× |
| LLVM -O3 | 0 | 1 | 39.972 / 25.02 | 1.000× | 0.490× | 0.515× |
| LLVM -O3 | 1 | 2 | 28.763 / 34.77 | 1.390× | 0.681× | 0.716× |
| LLVM -O3 | 2 | 4 | 19.842 / 50.40 | 2.015× | 0.987× | 1.038× |
| LLVM -O3 | 3 | 8 | 20.180 / 49.55 | 1.981× | 0.970× | 1.021× |
| LLVM -O3 | 4 | 16 | 17.214 / 58.09 | 2.322× | 1.137× | 1.197× |

### 10,000,000 words · Random

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 644.510 / 15.52 | — | — | — |
| clang++ std::sort | — | 1 | 644.481 / 15.52 | — | — | — |
| Native x86-64 | 0 | 1 | 2300.695 / 4.35 | 1.000× | 0.280× | 0.280× |
| Native x86-64 | 1 | 2 | 1409.573 / 7.09 | 1.632× | 0.457× | 0.457× |
| Native x86-64 | 2 | 4 | 1284.746 / 7.78 | 1.791× | 0.502× | 0.502× |
| Native x86-64 | 3 | 8 | 867.007 / 11.53 | 2.654× | 0.743× | 0.743× |
| Native x86-64 | 4 | 16 | 837.294 / 11.94 | 2.748× | 0.770× | 0.770× |
| LLVM -O3 | 0 | 1 | 968.593 / 10.32 | 1.000× | 0.665× | 0.665× |
| LLVM -O3 | 1 | 2 | 573.106 / 17.45 | 1.690× | 1.125× | 1.125× |
| LLVM -O3 | 2 | 4 | 524.516 / 19.07 | 1.847× | 1.229× | 1.229× |
| LLVM -O3 | 3 | 8 | 353.496 / 28.29 | 2.740× | 1.823× | 1.823× |
| LLVM -O3 | 4 | 16 | 343.380 / 29.12 | 2.821× | 1.877× | 1.877× |

### 10,000,000 words · Reversed

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 88.752 / 112.67 | — | — | — |
| clang++ std::sort | — | 1 | 88.524 / 112.96 | — | — | — |
| Native x86-64 | 0 | 1 | 1194.643 / 8.37 | 1.000× | 0.074× | 0.074× |
| Native x86-64 | 1 | 2 | 662.938 / 15.08 | 1.802× | 0.134× | 0.134× |
| Native x86-64 | 2 | 4 | 384.846 / 25.98 | 3.104× | 0.231× | 0.230× |
| Native x86-64 | 3 | 8 | 340.599 / 29.36 | 3.507× | 0.261× | 0.260× |
| Native x86-64 | 4 | 16 | 334.508 / 29.89 | 3.571× | 0.265× | 0.265× |
| LLVM -O3 | 0 | 1 | 276.870 / 36.12 | 1.000× | 0.321× | 0.320× |
| LLVM -O3 | 1 | 2 | 142.694 / 70.08 | 1.940× | 0.622× | 0.620× |
| LLVM -O3 | 2 | 4 | 84.511 / 118.33 | 3.276× | 1.050× | 1.047× |
| LLVM -O3 | 3 | 8 | 87.619 / 114.13 | 3.160× | 1.013× | 1.010× |
| LLVM -O3 | 4 | 16 | 77.204 / 129.53 | 3.586× | 1.150× | 1.147× |

### 10,000,000 words · Few-unique

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 207.780 / 48.13 | — | — | — |
| clang++ std::sort | — | 1 | 225.765 / 44.29 | — | — | — |
| Native x86-64 | 0 | 1 | 1690.177 / 5.92 | 1.000× | 0.123× | 0.134× |
| Native x86-64 | 1 | 2 | 1338.454 / 7.47 | 1.263× | 0.155× | 0.169× |
| Native x86-64 | 2 | 4 | 923.711 / 10.83 | 1.830× | 0.225× | 0.244× |
| Native x86-64 | 3 | 8 | 759.752 / 13.16 | 2.225× | 0.273× | 0.297× |
| Native x86-64 | 4 | 16 | 618.872 / 16.16 | 2.731× | 0.336× | 0.365× |
| LLVM -O3 | 0 | 1 | 432.143 / 23.14 | 1.000× | 0.481× | 0.522× |
| LLVM -O3 | 1 | 2 | 347.564 / 28.77 | 1.243× | 0.598× | 0.650× |
| LLVM -O3 | 2 | 4 | 256.748 / 38.95 | 1.683× | 0.809× | 0.879× |
| LLVM -O3 | 3 | 8 | 217.901 / 45.89 | 1.983× | 0.954× | 1.036× |
| LLVM -O3 | 4 | 16 | 185.718 / 53.85 | 2.327× | 1.119× | 1.216× |

## Binary sizes and dependencies

All five entries passed Ring-0 `verifyProg`. Both native targets passed V1–V5 and emitted static PIEs. Direct and standalone LLVM IR matched byte for byte. LLVM links the freestanding assembly runtime. The LLVM compiler and runtime are trusted for that path.

| Target | Entry | Bytes | KiB | Stripped bytes | Stripped KiB | Libraries |
|---|---|---|---|---|---|---|
| Native x86-64 | smoke | 11,504 | 11.23 | 9,544 | 9.32 | 0 |
| Native AArch64 | smoke | 12,032 | 11.75 | 10,072 | 9.84 | 0 |
| LLVM -O3 | smoke | 7,264 | 7.09 | 5,664 | 5.53 | 0 |
| Native x86-64 | check_seq | 12,144 | 11.86 | 10,272 | 10.03 | 0 |
| Native AArch64 | check_seq | 12,480 | 12.19 | 10,608 | 10.36 | 0 |
| LLVM -O3 | check_seq | 6,352 | 6.20 | 4,800 | 4.69 | 0 |
| Native x86-64 | check_par | 12,800 | 12.50 | 10,864 | 10.61 | 0 |
| Native AArch64 | check_par | 13,184 | 12.88 | 11,248 | 10.98 | 0 |
| LLVM -O3 | check_par | 7,032 | 6.87 | 5,392 | 5.27 | 0 |
| Native x86-64 | bench_seq | 12,328 | 12.04 | 10,392 | 10.15 | 0 |
| Native AArch64 | bench_seq | 12,736 | 12.44 | 10,800 | 10.55 | 0 |
| LLVM -O3 | bench_seq | 6,400 | 6.25 | 4,904 | 4.79 | 0 |
| Native x86-64 | bench_par | 12,976 | 12.67 | 10,984 | 10.73 | 0 |
| Native AArch64 | bench_par | 13,440 | 13.12 | 11,448 | 11.18 | 0 |
| LLVM -O3 | bench_par | 7,136 | 6.97 | 5,528 | 5.40 | 0 |
| g++ std::sort | bench_seq | 17,216 | 16.81 | 14,640 | 14.30 | 4 libstdc++.so.6, libm.so.6, libgcc_s.so.1, libc.so.6 |
| clang++ std::sort | bench_seq | 21,328 | 20.83 | 18,760 | 18.32 | 4 libstdc++.so.6, libm.so.6, libgcc_s.so.1, libc.so.6 |
| gcc qsort | bench_seq | 16,488 | 16.10 | 14,536 | 14.20 | 1 libc.so.6 |
| Opt MLton | bench_seq | 260,704 | 254.59 | 179,432 | 175.23 | 3 libm.so.6, libgmp.so.10, libc.so.6 |
| Opt Poly/ML | bench_seq | 774,752 | 756.59 | 661,768 | 646.26 | 5 libgmp.so.10, libstdc++.so.6, libm.so.6, libgcc_s.so.1, libc.so.6 |

Library counts use `ldd` and exclude the loader and vDSO. Sizes exclude shared objects. Unstripped executables were used throughout. Every Lambek ELF also passed a program-header check for absence of dynamic linking.

## Differential verification

All **2,944** smoke, full-output and malformed-input runs passed. Each output matched Python `sorted()` byte for byte. Both check entries rejected 0-, 7- and 12-byte inputs with exit 1 and no output.

| Target | Smoke | Sequential | Parallel | Malformed |
|---|---|---|---|---|
| Native x86-64 | 1 | 126 | 630 | 6 |
| Native AArch64 | 1 | 126 | 630 | 6 |
| LLVM -O3 | 1 | 126 | 630 | 6 |
| x86-run | 1 | 108 | 540 | 6 |

- Sizes include 0, 1, 2, 3, 15, 16, 17, 31, 32, 33, 64, 257, 4096, 16385 words. QEMU ran the AArch64 ELFs. `x86-run --threads 8` covered sizes through 257. Each parallel input ran at all five depths from 0 to 4.
- Distributions include all equal, binary, sorted, reversed, organ-pipe, sawtooth, median-of-three killer, extremes, pseudorandom.
- **968** benchmark outputs passed sortedness and exact hash checks against Python, including all warmups. The model ran both entries on 257 random words. At 65,536 words all seven sequential builds, AArch64 under QEMU and all five parallel depths on native x86-64, LLVM and QEMU ran all six patterns.
- The 1M suite covers the seven sequential builds and all five native x86-64 and LLVM parallel depths on every pattern. The 10M suite covers the two C++ builds and both parallel builds at every depth on three patterns.

The hash starts at `0xCBF29CE484222325`. Each step XORs one whole word and multiplies by `0x100000001B3` modulo 2⁶⁴.

| Pattern | 65,536 words | 1,000,000 words | 10,000,000 words |
|---|---|---|---|
| 0 · Random | 218000460883056011 | 11230019332869841580 | 162657496466500348 |
| 1 · Reversed | 13777052797345932069 | 16195144546617193701 | 309878728613367461 |
| 2 · Sorted | 13777052797345932069 | 16195144546617193701 | — |
| 3 · Organ-pipe | 11741577088921969445 | 7150788951660730725 | — |
| 4 · Few-unique | 7685514471797414839 | 7871104230244559218 | 14757394813142790576 |
| 5 · Sawtooth | 16981706693465911861 | 6405805607446531501 | — |

## Method and reproduction

- Each binary reads three little-endian u64 words for size, pattern and depth. The clocks bracket only the sort. Startup, input generation, sortedness checks and hashing are excluded. All clocks use Linux `CLOCK_MONOTONIC` in process. Measured rounds alternate execution order to reduce drift.
- Both C++17 builds and the C99 glibc qsort build use `-O3`. LLVM uses `clang -O3 -mcx16` and `ld.lld --static -nostdlib`.
- Isabelle exports the sequential vector sort, generator and hash using `Code_Target_Numeral` and SML `code_printing`. MLton uses Word64Array. Poly/ML uses Word8Array with two PackWord32Little accesses per word. Both use checked constant-time indexing and trust the mappings, linear use, FFI and SML runtimes.
- Input `Introsort.thingol` SHA-256 `e8529163b84d882bd906ef58be095177819af21d7bbe1d26f820615bc2f7a27d`.
- Run [the suite](../tests/test_isabelle_introsort.py) from the repository root with `python3 tests/test_isabelle_introsort.py --runs 5 --report examples/isabelle_introsort_report.md`. Supply `--thingol PATH` to use an existing export.
- Linux cgroup lifetime peak 2,641.9 MiB including builds and other activity, 0 high events, 0 OOM events and 0 OOM kills.
