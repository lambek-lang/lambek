# Isabelle Introsort on unsigned 64-bit words

**Intel(R) Core(TM) i7-9750H CPU @ 2.60GHz** · 6 cores / 12 logical CPUs · Linux x86_64 · Python 3.14.10 · HEAD `7e0b472fd8` (local working tree).

One warmup and **5 measured runs** per cell. All timings below give **median ms / million elements per second**. Speedups divide the baseline median by the measured median. Values above 1× favor the measured sort.

## Sequential sorts on 1,000,000 words

| Implementation | Random | Reversed | Sorted | Organ-pipe | Few-unique | Sawtooth |
|---|---|---|---|---|---|---|
| Native x86-64 | 143.393 / 6.97 | 219.264 / 4.56 | 44.829 / 22.31 | 276.629 / 3.61 | 97.649 / 10.24 | 95.504 / 10.47 |
| LLVM -O3 | 93.671 / 10.68 | 106.744 / 9.37 | 20.989 / 47.65 | 132.131 / 7.57 | 43.883 / 22.79 | 41.571 / 24.06 |
| g++ std::sort | 65.414 / 15.29 | 33.204 / 30.12 | 9.066 / 110.31 | 60.904 / 16.42 | 21.792 / 45.89 | 19.783 / 50.55 |
| clang++ std::sort | 62.709 / 15.95 | 32.417 / 30.85 | 8.921 / 112.09 | 60.705 / 16.47 | 21.867 / 45.73 | 20.178 / 49.56 |
| gcc qsort | 306.114 / 3.27 | 154.354 / 6.48 | 120.735 / 8.28 | 143.909 / 6.95 | 318.413 / 3.14 | 225.719 / 4.43 |
| Opt MLton | 220.235 / 4.54 | 83.686 / 11.95 | 73.538 / 13.60 | 2641.875 / 0.38 | 177.116 / 5.65 | 314.878 / 3.18 |
| Opt Poly/ML | 5512.497 / 0.18 | 3484.727 / 0.29 | 1835.385 / 0.54 | 19542.599 / 0.05 | 5311.867 / 0.19 | 5317.532 / 0.19 |

## Parallel scaling

Depth limits the number of fork levels. A slice below 4,096 words or at depth zero goes to the sequential worker. Each worker computes its own introsort depth bound. The task column is an upper bound on leaf tasks. Timings include partitioning, spawn and join. The C++ baselines use one thread.

| Words | Pattern | Backend | Best depth | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|---|
| 1,000,000 | Random | Native x86-64 | 4 | 40.173 / 24.89 | 3.313× | 1.628× | 1.561× |
| 1,000,000 | Random | LLVM -O3 | 4 | 26.432 / 37.83 | 3.495× | 2.475× | 2.372× |
| 1,000,000 | Reversed | Native x86-64 | 4 | 13.264 / 75.39 | 3.561× | 2.503× | 2.444× |
| 1,000,000 | Reversed | LLVM -O3 | 2 | 7.261 / 137.72 | 3.099× | 4.573× | 4.464× |
| 1,000,000 | Few-unique | Native x86-64 | 4 | 34.330 / 29.13 | 2.717× | 0.635× | 0.637× |
| 1,000,000 | Few-unique | LLVM -O3 | 4 | 19.184 / 52.13 | 2.357× | 1.136× | 1.140× |
| 10,000,000 | Random | Native x86-64 | 3 | 552.676 / 18.09 | 4.047× | 1.385× | 2.971× |
| 10,000,000 | Random | LLVM -O3 | 4 | 388.480 / 25.74 | 2.839× | 1.971× | 4.227× |
| 10,000,000 | Reversed | Native x86-64 | 4 | 151.091 / 66.19 | 3.687× | 0.648× | 0.643× |
| 10,000,000 | Reversed | LLVM -O3 | 4 | 84.379 / 118.51 | 3.377× | 1.159× | 1.151× |
| 10,000,000 | Few-unique | Native x86-64 | 4 | 363.208 / 27.53 | 4.025× | 0.630× | 0.670× |
| 10,000,000 | Few-unique | LLVM -O3 | 4 | 203.955 / 49.03 | 5.264× | 1.121× | 1.193× |

### 1,000,000 words · Random

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 65.414 / 15.29 | — | — | — |
| clang++ std::sort | — | 1 | 62.709 / 15.95 | — | — | — |
| Native x86-64 | 0 | 1 | 133.076 / 7.51 | 1.000× | 0.492× | 0.471× |
| Native x86-64 | 1 | 2 | 110.237 / 9.07 | 1.207× | 0.593× | 0.569× |
| Native x86-64 | 2 | 4 | 62.416 / 16.02 | 2.132× | 1.048× | 1.005× |
| Native x86-64 | 3 | 8 | 46.919 / 21.31 | 2.836× | 1.394× | 1.337× |
| Native x86-64 | 4 | 16 | 40.173 / 24.89 | 3.313× | 1.628× | 1.561× |
| LLVM -O3 | 0 | 1 | 92.394 / 10.82 | 1.000× | 0.708× | 0.679× |
| LLVM -O3 | 1 | 2 | 77.513 / 12.90 | 1.192× | 0.844× | 0.809× |
| LLVM -O3 | 2 | 4 | 44.512 / 22.47 | 2.076× | 1.470× | 1.409× |
| LLVM -O3 | 3 | 8 | 28.396 / 35.22 | 3.254× | 2.304× | 2.208× |
| LLVM -O3 | 4 | 16 | 26.432 / 37.83 | 3.495× | 2.475× | 2.372× |

### 1,000,000 words · Reversed

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 33.204 / 30.12 | — | — | — |
| clang++ std::sort | — | 1 | 32.417 / 30.85 | — | — | — |
| Native x86-64 | 0 | 1 | 47.240 / 21.17 | 1.000× | 0.703× | 0.686× |
| Native x86-64 | 1 | 2 | 25.406 / 39.36 | 1.859× | 1.307× | 1.276× |
| Native x86-64 | 2 | 4 | 15.330 / 65.23 | 3.081× | 2.166× | 2.115× |
| Native x86-64 | 3 | 8 | 13.769 / 72.63 | 3.431× | 2.412× | 2.354× |
| Native x86-64 | 4 | 16 | 13.264 / 75.39 | 3.561× | 2.503× | 2.444× |
| LLVM -O3 | 0 | 1 | 22.505 / 44.43 | 1.000× | 1.475× | 1.440× |
| LLVM -O3 | 1 | 2 | 12.049 / 83.00 | 1.868× | 2.756× | 2.691× |
| LLVM -O3 | 2 | 4 | 7.261 / 137.72 | 3.099× | 4.573× | 4.464× |
| LLVM -O3 | 3 | 8 | 7.748 / 129.07 | 2.905× | 4.286× | 4.184× |
| LLVM -O3 | 4 | 16 | 7.599 / 131.60 | 2.962× | 4.370× | 4.266× |

### 1,000,000 words · Few-unique

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 21.792 / 45.89 | — | — | — |
| clang++ std::sort | — | 1 | 21.867 / 45.73 | — | — | — |
| Native x86-64 | 0 | 1 | 93.270 / 10.72 | 1.000× | 0.234× | 0.234× |
| Native x86-64 | 1 | 2 | 63.940 / 15.64 | 1.459× | 0.341× | 0.342× |
| Native x86-64 | 2 | 4 | 40.940 / 24.43 | 2.278× | 0.532× | 0.534× |
| Native x86-64 | 3 | 8 | 43.359 / 23.06 | 2.151× | 0.503× | 0.504× |
| Native x86-64 | 4 | 16 | 34.330 / 29.13 | 2.717× | 0.635× | 0.637× |
| LLVM -O3 | 0 | 1 | 45.208 / 22.12 | 1.000× | 0.482× | 0.484× |
| LLVM -O3 | 1 | 2 | 33.091 / 30.22 | 1.366× | 0.659× | 0.661× |
| LLVM -O3 | 2 | 4 | 22.674 / 44.10 | 1.994× | 0.961× | 0.964× |
| LLVM -O3 | 3 | 8 | 22.131 / 45.18 | 2.043× | 0.985× | 0.988× |
| LLVM -O3 | 4 | 16 | 19.184 / 52.13 | 2.357× | 1.136× | 1.140× |

### 10,000,000 words · Random

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 765.606 / 13.06 | — | — | — |
| clang++ std::sort | — | 1 | 1642.141 / 6.09 | — | — | — |
| Native x86-64 | 0 | 1 | 2236.655 / 4.47 | 1.000× | 0.342× | 0.734× |
| Native x86-64 | 1 | 2 | 1646.311 / 6.07 | 1.359× | 0.465× | 0.997× |
| Native x86-64 | 2 | 4 | 1595.406 / 6.27 | 1.402× | 0.480× | 1.029× |
| Native x86-64 | 3 | 8 | 552.676 / 18.09 | 4.047× | 1.385× | 2.971× |
| Native x86-64 | 4 | 16 | 1269.872 / 7.87 | 1.761× | 0.603× | 1.293× |
| LLVM -O3 | 0 | 1 | 1102.921 / 9.07 | 1.000× | 0.694× | 1.489× |
| LLVM -O3 | 1 | 2 | 661.107 / 15.13 | 1.668× | 1.158× | 2.484× |
| LLVM -O3 | 2 | 4 | 602.801 / 16.59 | 1.830× | 1.270× | 2.724× |
| LLVM -O3 | 3 | 8 | 403.063 / 24.81 | 2.736× | 1.899× | 4.074× |
| LLVM -O3 | 4 | 16 | 388.480 / 25.74 | 2.839× | 1.971× | 4.227× |

### 10,000,000 words · Reversed

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 97.835 / 102.21 | — | — | — |
| clang++ std::sort | — | 1 | 97.155 / 102.93 | — | — | — |
| Native x86-64 | 0 | 1 | 557.134 / 17.95 | 1.000× | 0.176× | 0.174× |
| Native x86-64 | 1 | 2 | 303.649 / 32.93 | 1.835× | 0.322× | 0.320× |
| Native x86-64 | 2 | 4 | 362.272 / 27.60 | 1.538× | 0.270× | 0.268× |
| Native x86-64 | 3 | 8 | 160.449 / 62.32 | 3.472× | 0.610× | 0.606× |
| Native x86-64 | 4 | 16 | 151.091 / 66.19 | 3.687× | 0.648× | 0.643× |
| LLVM -O3 | 0 | 1 | 284.935 / 35.10 | 1.000× | 0.343× | 0.341× |
| LLVM -O3 | 1 | 2 | 255.487 / 39.14 | 1.115× | 0.383× | 0.380× |
| LLVM -O3 | 2 | 4 | 88.988 / 112.38 | 3.202× | 1.099× | 1.092× |
| LLVM -O3 | 3 | 8 | 92.686 / 107.89 | 3.074× | 1.056× | 1.048× |
| LLVM -O3 | 4 | 16 | 84.379 / 118.51 | 3.377× | 1.159× | 1.151× |

### 10,000,000 words · Few-unique

| Sort | Depth | Tasks ≤ | ms / M elem/s | vs depth 0 | vs g++ | vs clang++ |
|---|---|---|---|---|---|---|
| g++ std::sort | — | 1 | 228.655 / 43.73 | — | — | — |
| clang++ std::sort | — | 1 | 243.351 / 41.09 | — | — | — |
| Native x86-64 | 0 | 1 | 1461.841 / 6.84 | 1.000× | 0.156× | 0.166× |
| Native x86-64 | 1 | 2 | 833.039 / 12.00 | 1.755× | 0.274× | 0.292× |
| Native x86-64 | 2 | 4 | 992.859 / 10.07 | 1.472× | 0.230× | 0.245× |
| Native x86-64 | 3 | 8 | 439.124 / 22.77 | 3.329× | 0.521× | 0.554× |
| Native x86-64 | 4 | 16 | 363.208 / 27.53 | 4.025× | 0.630× | 0.670× |
| LLVM -O3 | 0 | 1 | 1073.710 / 9.31 | 1.000× | 0.213× | 0.227× |
| LLVM -O3 | 1 | 2 | 390.504 / 25.61 | 2.750× | 0.586× | 0.623× |
| LLVM -O3 | 2 | 4 | 281.754 / 35.49 | 3.811× | 0.812× | 0.864× |
| LLVM -O3 | 3 | 8 | 232.191 / 43.07 | 4.624× | 0.985× | 1.048× |
| LLVM -O3 | 4 | 16 | 203.955 / 49.03 | 5.264× | 1.121× | 1.193× |

## Binary sizes and dependencies

All five entries passed Ring-0 `verifyProg`. Both native targets passed V1–V5 and emitted static PIEs. Direct and standalone LLVM IR matched byte for byte. LLVM links the freestanding assembly runtime. The LLVM compiler and runtime are trusted for that path.

| Target | Entry | Bytes | KiB | Stripped bytes | Stripped KiB | Libraries |
|---|---|---|---|---|---|---|
| Native x86-64 | smoke | 9,672 | 9.45 | 7,712 | 7.53 | 0 |
| Native AArch64 | smoke | 9,664 | 9.44 | 7,704 | 7.52 | 0 |
| LLVM -O3 | smoke | 7,640 | 7.46 | 6,032 | 5.89 | 0 |
| Native x86-64 | check_seq | 10,608 | 10.36 | 8,736 | 8.53 | 0 |
| Native AArch64 | check_seq | 10,416 | 10.17 | 8,544 | 8.34 | 0 |
| LLVM -O3 | check_seq | 7,088 | 6.92 | 5,488 | 5.36 | 0 |
| Native x86-64 | check_par | 11,168 | 10.91 | 9,232 | 9.02 | 0 |
| Native AArch64 | check_par | 11,000 | 10.74 | 9,064 | 8.85 | 0 |
| LLVM -O3 | check_par | 7,728 | 7.55 | 6,064 | 5.92 | 0 |
| Native x86-64 | bench_seq | 10,656 | 10.41 | 8,720 | 8.52 | 0 |
| Native AArch64 | bench_seq | 10,432 | 10.19 | 8,496 | 8.30 | 0 |
| LLVM -O3 | bench_seq | 7,000 | 6.84 | 5,480 | 5.35 | 0 |
| Native x86-64 | bench_par | 11,224 | 10.96 | 9,232 | 9.02 | 0 |
| Native AArch64 | bench_par | 11,016 | 10.76 | 9,024 | 8.81 | 0 |
| LLVM -O3 | bench_par | 7,712 | 7.53 | 6,088 | 5.95 | 0 |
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
- Linux cgroup lifetime peak 5,893.3 MiB including builds and other activity, 0 high events, 0 OOM events and 0 OOM kills.
