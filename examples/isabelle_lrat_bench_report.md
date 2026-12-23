# Framed binary LRAT benchmark

**Intel(R) Core(TM) i7-9750H CPU @ 2.60GHz** · Linux x86_64 · Python 3.14.10 · HEAD `eb665e352a` (local working tree) · up to 5 measured runs after one warmup.

The 12 valid frames contain **7,327,618 bytes**. Each checker reads the same little-endian 64-bit CNF length, ASCII DIMACS and binary LRAT from stdin.

## Binary sizes and trust boundaries

| Binary | Bytes | KiB | Stripped bytes | Stripped KiB | Libraries | Safety and TCB |
|---|---|---|---|---|---|---|
| Native x86-64 | 32,920 | 32.15 | 30,480 | 29.77 | Static, zero libc | Ring-0 linearity, V1–V5, static PIE |
| Native AArch64 | 26,552 | 25.93 | 24,112 | 23.55 | Static, zero libc | Ring-0 linearity, V1–V5, static PIE (size only) |
| LLVM -O3 | 13,008 | 12.70 | 11,392 | 11.12 | Static, zero libc | Ring-0 IR, trusted LLVM and assembly runtime |
| Pure MLton | 733,256 | 716.07 | 404,456 | 394.98 | 3 libm.so.6, libgmp.so.10, libc.so.6 | HOL lists, checked SML, GC |
| Pure Poly/ML | 893,824 | 872.88 | 780,840 | 762.54 | 5 libgmp.so.10, libstdc++.so.6, libm.so.6, libgcc_s.so.1, libc.so.6 | HOL lists, checked SML, GC |
| Opt MLton | 238,376 | 232.79 | 171,016 | 167.01 | 3 libm.so.6, libgmp.so.10, libc.so.6 | Checked arrays, GC, trusted mappings and linear use |
| Opt Poly/ML | 786,720 | 768.28 | 673,736 | 657.95 | 5 libgmp.so.10, libstdc++.so.6, libm.so.6, libgcc_s.so.1, libc.so.6 | Checked arrays, GC, trusted mappings and linear use |
| C99 clang | 21,040 | 20.55 | 18,664 | 18.23 | 1 libc.so.6 | Independent C99, manual bounds and memory management |
| C99 gcc | 21,224 | 20.73 | 18,640 | 18.20 | 1 libc.so.6 | Independent C99, manual bounds and memory management |

Library counts include resolved shared libraries from `ldd`, excluding the loader and vDSO. Sizes exclude shared objects. Timings use the original binaries. The native validators check compiler stages. The HOL soundness theorem concerns the checker and its own framed CNF parser. The SML toolchains and the C99 reference remain trusted for their respective measurements.

## Lean 4 cross-prover replay

`leanprover/lean4:v4.36.0` proved all three theorems with `bv_decide` and `acNf := false`. A wrapper copied the exact solver inputs and outputs and returned CaDiCaL’s status 20. Lean checked each proof. Every checker completed a separate accepting replay, including both Pure builds.

| Theorem | BitVec goal | CNF bytes | LRAT bytes | Independent exit 0 | Pure MLton warmup (s) | Pure Poly/ML warmup (s) |
|---|---|---|---|---|---|---|
| bv_hd32 | `(a b : BitVec 32) : a + b = (a ^^^ b) + ((a &&& b) <<< 1)` | 16,618 | 17,811 | 8/8 | 61.118 | 23.134 |
| bv_mul4_comm | `(a b : BitVec 4) : a * b = b * a` | 2,931 | 14,256 | 8/8 | 16.306 | 7.149 |
| bv_dist3 | `(a b c : BitVec 3) : a * (b + c) = a * b + a * c` | 2,871 | 17,744 | 8/8 | 31.651 | 15.124 |

Widths keep the unmodified HOL list replay tractable. Multiplication and distributivity already generate thousands of bytes at four and three bits.

## Valid corpus

| Instance | CNF bytes | LRAT bytes | Framed bytes | Deletion records |
|---|---|---|---|---|
| bv_hd32 | 16,618 | 17,811 | 34,437 | 220 |
| bv_mul4_comm | 2,931 | 14,256 | 17,195 | 146 |
| bv_dist3 | 2,871 | 17,744 | 20,623 | 133 |
| PHP(6,5) | 810 | 4,301 | 5,119 | 37 |
| PHP(7,6) | 1,350 | 41,177 | 42,535 | 327 |
| Tseitin 5×5 | 1,751 | 12,088 | 13,847 | 323 |
| Tseitin 6×6 | 2,855 | 42,168 | 45,031 | 1,008 |
| Tseitin 7×7 | 4,211 | 811,320 | 815,539 | 12,336 |
| Tseitin 7×8 | 4,951 | 1,769,312 | 1,774,271 | 22,542 |
| MC(6) | 1,741 | 1,496 | 3,245 | 5 |
| Horn(32769) | 469,343 | 401,216 | 870,567 | 16,383 |
| Horn(131072) | 2,006,036 | 1,679,165 | 3,685,209 | 65,535 |

CaDiCaL produced the pigeonhole, odd-charge grid and opposite-corner chessboard proofs. Horn chains use the regression suite’s deterministic generator. The Horn parameter counts variables. Each chain has one more input clause.

## Replay performance

Each cell gives **median ms / decimal MB/s / peak RSS KiB**. The aggregate divides total framed bytes by the sum of instance medians. Peak RSS is the maximum over measured children. A dash means the full corpus or ratio was unavailable.

| Checker | Completed medians | Sum ms | Corpus MB/s | Peak KiB |
|---|---|---|---|---|
| Native x86-64 | 12/12 | 126.222 | 58.053 | 7,704 |
| LLVM -O3 | 12/12 | 42.462 | 172.569 | 7,708 |
| Pure MLton | 3/12 | — | — | — |
| Pure Poly/ML | 4/12 | — | — | — |
| Opt MLton | 12/12 | 2761.460 | 2.654 | 292,476 |
| Opt Poly/ML | 12/12 | 1069.930 | 6.849 | 78,104 |
| C99 clang | 12/12 | 36.334 | 201.672 | 8,620 |
| C99 gcc | 12/12 | 38.274 | 191.452 | 8,620 |

### Lambek and C99

| Instance | Native x86-64 | LLVM -O3 | C99 clang | C99 gcc |
|---|---|---|---|---|
| bv_hd32 | 0.983 / 35.050 / 128 | 0.443 / 77.803 / 128 | 0.627 / 54.930 / 1,708 | 0.613 / 56.136 / 1,708 |
| bv_mul4_comm | 0.809 / 21.263 / 128 | 0.423 / 40.610 / 128 | 0.608 / 28.298 / 1,708 | 0.594 / 28.963 / 1,708 |
| bv_dist3 | 0.900 / 22.904 / 128 | 0.463 / 44.499 / 128 | 0.642 / 32.119 / 1,708 | 0.626 / 32.926 / 1,708 |
| PHP(6,5) | 0.538 / 9.514 / 128 | 0.328 / 15.585 / 128 | 0.490 / 10.441 / 1,580 | 0.485 / 10.563 / 1,580 |
| PHP(7,6) | 1.607 / 26.464 / 128 | 0.730 / 58.272 / 128 | 0.880 / 48.314 / 1,708 | 0.875 / 48.609 / 1,708 |
| Tseitin 5×5 | 0.710 / 19.515 / 128 | 0.367 / 37.703 / 128 | 0.535 / 25.905 / 1,708 | 0.519 / 26.664 / 1,708 |
| Tseitin 6×6 | 1.435 / 31.382 / 128 | 0.602 / 74.826 / 128 | 0.738 / 61.007 / 1,708 | 0.718 / 62.756 / 1,708 |
| Tseitin 7×7 | 18.393 / 44.340 / 1,820 | 6.467 / 126.108 / 1,820 | 5.547 / 147.025 / 3,628 | 5.649 / 144.364 / 3,628 |
| Tseitin 7×8 | 38.432 / 46.166 / 4,092 | 13.871 / 127.915 / 4,092 | 11.356 / 156.240 / 5,548 | 11.589 / 153.106 / 5,548 |
| MC(6) | 0.457 / 7.102 / 128 | 0.288 / 11.251 / 128 | 0.465 / 6.982 / 1,580 | 0.461 / 7.047 / 1,580 |
| Horn(32769) | 12.316 / 70.686 / 1,948 | 3.744 / 232.502 / 1,948 | 3.111 / 279.848 / 3,368 | 3.410 / 255.334 / 3,372 |
| Horn(131072) | 49.642 / 74.235 / 7,704 | 14.735 / 250.104 / 7,708 | 11.336 / 325.096 / 8,620 | 12.736 / 289.351 / 8,620 |

### Isabelle export to SML

| Instance | Pure MLton | Pure Poly/ML | Opt MLton | Opt Poly/ML |
|---|---|---|---|---|
| bv_hd32 | >15s (O(n²) list) † | >15s (O(n²) list) † | 13.812 / 2.493 / 5,344 | 8.328 / 4.135 / 9,732 |
| bv_mul4_comm | >15s (O(n²) list) † | 8517.809 / 0.002 / 349,824 | 7.222 / 2.381 / 3,752 | 7.014 / 2.451 / 9,216 |
| bv_dist3 | >15s (O(n²) list) † | >15s (O(n²) list) † | 8.680 / 2.376 / 4,124 | 8.284 / 2.489 / 9,076 |
| PHP(6,5) | 2760.460 / 0.002 / 9,228 | 2588.810 / 0.002 / 71,992 | 2.948 / 1.736 / 3,444 | 4.075 / 1.256 / 7,512 |
| PHP(7,6) | >15s (O(n²) list) | >15s (O(n²) list) | 17.185 / 2.475 / 5,816 | 14.849 / 2.864 / 9,192 |
| Tseitin 5×5 | 36778.442 / 0.000 / 24,276 | 18104.495 / 0.001 / 396,340 | 5.668 / 2.443 / 3,752 | 6.480 / 2.137 / 9,216 |
| Tseitin 6×6 | >15s (O(n²) list) | >15s (O(n²) list) | 16.578 / 2.716 / 6,032 | 13.842 / 3.253 / 9,220 |
| Tseitin 7×7 | >15s (O(n²) list) | >15s (O(n²) list) | 285.525 / 2.856 / 66,808 | 169.978 / 4.798 / 19,672 |
| Tseitin 7×8 | >15s (O(n²) list) | >15s (O(n²) list) | 654.482 / 2.711 / 144,760 | 446.939 / 3.970 / 19,920 |
| MC(6) | 1024.127 / 0.003 / 7,164 | 515.287 / 0.006 / 20,356 | 2.122 / 1.529 / 2,824 | 2.991 / 1.085 / 6,204 |
| Horn(32769) | >15s (O(n²) list) | >15s (O(n²) list) | 339.689 / 2.563 / 74,956 | 78.232 / 11.128 / 20,868 |
| Horn(131072) | >15s (O(n²) list) | >15s (O(n²) list) | 1407.549 / 2.618 / 292,476 | 308.919 / 11.929 / 78,104 |

For Pure SML frames of at least 16 KiB, **>15s (O(n²) list)** means the run exceeded the time limit. **OOM (HOL list)** means the SML runtime exhausted its heap processing the HOL list. † marks an earlier accepting warmup. Without †, neither outcome gives a verdict. Lean warmups and all differential tests require a completed verdict. Repeated linear list traversals can cause quadratic work or worse.

All six fast checkers ran first across the entire corpus. Each frame had one warmup per checker followed by 5 rounds, reversing checker order each round. Pure SML ran last. Each Pure build used 5 timed runs per frame unless its warmup exceeded 5 s, in which case it used min(5, 3). A timeout or heap exhaustion ends sampling for that cell without a median.

### Speedup by instance

Each column divides the comparison time by the named Lambek time. Values above 1 mean Lambek finished sooner.

| Instance | Native vs Pure MLton | Native vs Pure Poly/ML | Native vs Opt MLton | Native vs Opt Poly/ML | LLVM vs C99 clang | LLVM vs C99 gcc |
|---|---|---|---|---|---|---|
| bv_hd32 | — | — | 14.058× | 8.477× | 1.416× | 1.386× |
| bv_mul4_comm | — | 10532.979× | 8.930× | 8.674× | 1.435× | 1.402× |
| bv_dist3 | — | — | 9.640× | 9.201× | 1.385× | 1.351× |
| PHP(6,5) | 5130.737× | 4811.700× | 5.480× | 7.573× | 1.493× | 1.475× |
| PHP(7,6) | — | — | 10.692× | 9.239× | 1.206× | 1.199× |
| Tseitin 5×5 | 51833.256× | 25515.353× | 7.988× | 9.132× | 1.455× | 1.414× |
| Tseitin 6×6 | — | — | 11.553× | 9.646× | 1.227× | 1.192× |
| Tseitin 7×7 | — | — | 15.524× | 9.241× | 0.858× | 0.874× |
| Tseitin 7×8 | — | — | 17.030× | 11.629× | 0.819× | 0.835× |
| MC(6) | 2241.291× | 1127.700× | 4.645× | 6.545× | 1.612× | 1.597× |
| Horn(32769) | — | — | 27.581× | 6.352× | 0.831× | 0.911× |
| Horn(131072) | — | — | 28.354× | 6.223× | 0.769× | 0.864× |
| Corpus | — | — | 21.878× | 8.477× | 0.856× | 0.901× |

## Findings

- Native reached **58.05 MB/s** over all frames. Its speedup was 21.878× against Opt MLton and 8.477× against Opt Poly/ML.
- LLVM reached **172.57 MB/s**. Its speedup was 0.856× against clang and 0.901× against gcc. C uses a byte mark array and a rollback trail. HOL uses generation-stamped 32-bit marks.
- Horn frames account for 62.2% of bytes. Their long propagation chains and the deletion-heavy grids exercise different access patterns. Startup and I/O weigh heavily on the smallest inputs.

## Differential gate

All 8 executables rejected all 20 mutations with exit 1 (**160/160**). All three positive fixtures, including the sparse-ID RAT proof, returned 0 on every executable.

RAT missing candidate, RAT broken chain, RAT reversed candidates, SAT bogus empty clause, RUP missing hint, RUP flipped sign, RUP deleted hint, RUP missing empty clause, addition after empty clause, truncated LEB128, nonminimal LEB128, overflowing LEB128, LRAT negative zero, truncated frame header, oversized CNF length, bad DIMACS header, DIMACS negative zero, DIMACS variable out of range, PHP(6,5) truncated by one byte, bv_mul4_comm truncated by one byte.

## Method and reproduction

- Pure uses `export_code open` to expose constructors without overrides. Opt uses `Code_Target_Numeral` and SML `code_printing`. A phantom width parameter on a Word64 carrier represents HOL’s single word constructor. Operations narrow to their unsigned width and widen the result. Shifts mask their counts. HOL defines division by zero as zero and remainder by zero as the dividend.
- Opt uses zero-copy byte slices, growable vectors and a fixed mark buffer. Poly/ML packs Word32 and Word64 into unboxed Word8Array via PackWord32Little. The checker uses the handles linearly, which makes mutation appropriate here. SML does not enforce that ownership discipline. Lambek checks it in Ring-0.
- Python times release of a ready launcher through child exit with `perf_counter_ns`. A small static Linux launcher uses `CLONE_PARENT` so Python can call `os.wait4` on the checker without charging it Python’s pre-exec RSS. The launcher's small pre-exec footprint sets a floor for tiny images. Timing includes fork, exec, stdin from a cached regular file, and shutdown. Proof generation, compilation and the launcher’s own startup are excluded.
- Input `Lrat.thingol` SHA-256 `c0fb0020fc69258b6491d85a67d1bee8838d82f43fdcafa8e85efe020f849fbe`.
- Both C builds use `-std=c99 -O3 -DNDEBUG`. LLVM uses `clang -O3 -mcx16` and `ld.lld --static -nostdlib`.
- Run [the benchmark](../tests/bench_isabelle_lrat.py) from the repository root with `python3 tests/bench_isabelle_lrat.py --runs 5 --report examples/isabelle_lrat_bench_report.md`. Use `--thingol PATH` to supply a pre-exported file as in this run.
- Linux cgroup lifetime peak 5,163.2 MiB including builds and other activity, 0 OOM events and 0 OOM kills.
