# Framed binary LRAT benchmark

**Intel(R) Core(TM) i7-9750H CPU @ 2.60GHz** · Linux x86_64 · Python 3.14.10 · HEAD `a5e82a382b` (local working tree) · up to 5 measured runs after one warmup.

The 12 valid frames contain **7,327,618 bytes**. Each checker reads the same little-endian 64-bit CNF length, ASCII DIMACS and binary LRAT from stdin.

## Binary sizes and trust boundaries

| Binary | Bytes | KiB | Stripped bytes | Stripped KiB | Libraries | Safety and TCB |
|---|---|---|---|---|---|---|
| Native x86-64 | 37,768 | 36.88 | 35,592 | 34.76 | Static, zero libc | Ring-0 linearity, V1–V5, static PIE |
| Native AArch64 | 32,104 | 31.35 | 29,928 | 29.23 | Static, zero libc | Ring-0 linearity, V1–V5, static PIE (size only) |
| LLVM -O3 | 15,480 | 15.12 | 14,096 | 13.77 | Static, zero libc | Ring-0 IR, trusted LLVM and assembly runtime |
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
| bv_hd32 | `(a b : BitVec 32) : a + b = (a ^^^ b) + ((a &&& b) <<< 1)` | 16,618 | 17,811 | 8/8 | 100.992 | 34.120 |
| bv_mul4_comm | `(a b : BitVec 4) : a * b = b * a` | 2,931 | 14,256 | 8/8 | 25.798 | 10.606 |
| bv_dist3 | `(a b c : BitVec 3) : a * (b + c) = a * b + a * c` | 2,871 | 17,744 | 8/8 | 35.354 | 17.629 |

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
| Native x86-64 | 12/12 | 330.448 | 22.175 | 7,708 |
| LLVM -O3 | 12/12 | 54.286 | 134.981 | 7,704 |
| Pure MLton | 3/12 | — | — | — |
| Pure Poly/ML | 4/12 | — | — | — |
| Opt MLton | 12/12 | 3959.026 | 1.851 | 292,460 |
| Opt Poly/ML | 12/12 | 1453.177 | 5.042 | 78,156 |
| C99 clang | 12/12 | 44.438 | 164.894 | 8,620 |
| C99 gcc | 12/12 | 46.990 | 155.939 | 8,620 |

### Lambek and C99

| Instance | Native x86-64 | LLVM -O3 | C99 clang | C99 gcc |
|---|---|---|---|---|
| bv_hd32 | 2.078 / 16.572 / 128 | 0.544 / 63.259 / 128 | 0.750 / 45.936 / 1,708 | 0.732 / 47.040 / 1,708 |
| bv_mul4_comm | 1.484 / 11.585 / 128 | 0.520 / 33.087 / 128 | 0.723 / 23.780 / 1,708 | 0.705 / 24.396 / 1,708 |
| bv_dist3 | 1.732 / 11.909 / 128 | 0.590 / 34.965 / 128 | 0.764 / 26.993 / 1,708 | 0.788 / 26.165 / 1,708 |
| PHP(6,5) | 0.819 / 6.254 / 128 | 0.389 / 13.171 / 128 | 0.580 / 8.832 / 1,580 | 0.570 / 8.982 / 1,580 |
| PHP(7,6) | 14.956 / 2.844 / 128 | 3.916 / 10.863 / 128 | 4.347 / 9.786 / 1,708 | 4.468 / 9.520 / 1,708 |
| Tseitin 5×5 | 1.144 / 12.109 / 128 | 0.423 / 32.763 / 128 | 0.621 / 22.291 / 1,708 | 0.591 / 23.429 / 1,708 |
| Tseitin 6×6 | 3.028 / 14.873 / 128 | 0.756 / 59.558 / 128 | 0.861 / 52.295 / 1,708 | 0.846 / 53.258 / 1,708 |
| Tseitin 7×7 | 44.771 / 18.216 / 1,820 | 8.018 / 101.709 / 1,872 | 6.429 / 126.850 / 3,628 | 6.697 / 121.777 / 3,628 |
| Tseitin 7×8 | 93.173 / 19.043 / 4,092 | 16.870 / 105.176 / 4,092 | 12.879 / 137.760 / 5,548 | 13.028 / 136.193 / 5,548 |
| MC(6) | 0.565 / 5.742 / 128 | 0.337 / 9.618 / 128 | 0.529 / 6.138 / 1,580 | 0.525 / 6.176 / 1,580 |
| Horn(32769) | 32.034 / 27.177 / 1,948 | 4.533 / 192.048 / 1,948 | 3.419 / 254.635 / 3,372 | 3.826 / 227.557 / 3,372 |
| Horn(131072) | 134.665 / 27.366 / 7,708 | 17.391 / 211.902 / 7,704 | 12.537 / 293.953 / 8,620 | 14.215 / 259.248 / 8,620 |

### Isabelle export to SML

| Instance | Pure MLton | Pure Poly/ML | Opt MLton | Opt Poly/ML |
|---|---|---|---|---|
| bv_hd32 | >15s (O(n²) list) † | >15s (O(n²) list) † | 16.431 / 2.096 / 5,332 | 9.921 / 3.471 / 9,812 |
| bv_mul4_comm | >15s (O(n²) list) † | 11244.164 / 0.002 / 389,944 | 8.409 / 2.045 / 3,680 | 8.176 / 2.103 / 9,220 |
| bv_dist3 | >15s (O(n²) list) † | >15s (O(n²) list) † | 10.421 / 1.979 / 4,064 | 11.136 / 1.852 / 9,384 |
| PHP(6,5) | 2811.446 / 0.002 / 9,228 | 1912.305 / 0.003 / 59,436 | 3.507 / 1.460 / 3,404 | 4.776 / 1.072 / 7,568 |
| PHP(7,6) | >15s (O(n²) list) | >15s (O(n²) list) | 86.360 / 0.493 / 5,860 | 75.012 / 0.567 / 9,204 |
| Tseitin 5×5 | 16977.559 / 0.001 / 24,424 | 7445.086 / 0.002 / 275,648 | 5.883 / 2.354 / 3,752 | 7.162 / 1.933 / 9,176 |
| Tseitin 6×6 | >15s (O(n²) list) | >15s (O(n²) list) | 19.487 / 2.311 / 6,044 | 16.069 / 2.802 / 9,224 |
| Tseitin 7×7 | >15s (O(n²) list) | >15s (O(n²) list) | 324.179 / 2.516 / 66,880 | 195.996 / 4.161 / 19,692 |
| Tseitin 7×8 | >15s (O(n²) list) | >15s (O(n²) list) | 696.542 / 2.547 / 144,696 | 710.816 / 2.496 / 20,344 |
| MC(6) | 786.669 / 0.004 / 7,116 | 524.126 / 0.006 / 20,508 | 2.381 / 1.363 / 2,772 | 3.292 / 0.986 / 6,204 |
| Horn(32769) | >15s (O(n²) list) | >15s (O(n²) list) | 371.494 / 2.343 / 75,012 | 84.468 / 10.306 / 20,896 |
| Horn(131072) | >15s (O(n²) list) | >15s (O(n²) list) | 2413.931 / 1.527 / 292,460 | 326.353 / 11.292 / 78,156 |

For Pure SML frames of at least 16 KiB, **>15s (O(n²) list)** means the run exceeded the time limit. **OOM (HOL list)** means the SML runtime exhausted its heap processing the HOL list. † marks an earlier accepting warmup. Without †, neither outcome gives a verdict. Lean warmups and all differential tests require a completed verdict. Repeated linear list traversals can cause quadratic work or worse.

All six fast checkers ran first across the entire corpus. Each frame had one warmup per checker followed by 5 rounds, reversing checker order each round. Pure SML ran last. Each Pure build used 5 timed runs per frame unless its warmup exceeded 5 s, in which case it used min(5, 3). A timeout or heap exhaustion ends sampling for that cell without a median.

### Speedup by instance

Each column divides the comparison time by the named Lambek time. Values above 1 mean Lambek finished sooner.

| Instance | Native vs Pure MLton | Native vs Pure Poly/ML | Native vs Opt MLton | Native vs Opt Poly/ML | LLVM vs C99 clang | LLVM vs C99 gcc |
|---|---|---|---|---|---|---|
| bv_hd32 | — | — | 7.907× | 4.774× | 1.377× | 1.345× |
| bv_mul4_comm | — | 7575.868× | 5.665× | 5.509× | 1.391× | 1.356× |
| bv_dist3 | — | — | 6.018× | 6.430× | 1.295× | 1.336× |
| PHP(6,5) | 3434.670× | 2336.213× | 4.285× | 5.834× | 1.491× | 1.466× |
| PHP(7,6) | — | — | 5.774× | 5.016× | 1.110× | 1.141× |
| Tseitin 5×5 | 14846.701× | 6510.651× | 5.145× | 6.263× | 1.470× | 1.398× |
| Tseitin 6×6 | — | — | 6.436× | 5.307× | 1.139× | 1.118× |
| Tseitin 7×7 | — | — | 7.241× | 4.378× | 0.802× | 0.835× |
| Tseitin 7×8 | — | — | 7.476× | 7.629× | 0.763× | 0.772× |
| MC(6) | 1392.047× | 927.465× | 4.214× | 5.826× | 1.567× | 1.557× |
| Horn(32769) | — | — | 11.597× | 2.637× | 0.754× | 0.844× |
| Horn(131072) | — | — | 17.926× | 2.423× | 0.721× | 0.817× |
| Corpus | — | — | 11.981× | 4.398× | 0.819× | 0.866× |

## Findings

- Native reached **22.17 MB/s** over all frames. Its speedup was 11.981× against Opt MLton and 4.398× against Opt Poly/ML.
- LLVM reached **134.98 MB/s**. Its speedup was 0.819× against clang and 0.866× against gcc. C uses a byte mark array and a rollback trail. HOL uses generation-stamped 32-bit marks.
- Horn frames account for 62.2% of bytes. Their long propagation chains and the deletion-heavy grids exercise different access patterns. Startup and I/O weigh heavily on the smallest inputs.

## Differential gate

All 8 executables rejected all 20 mutations with exit 1 (**160/160**). All three positive fixtures, including the sparse-ID RAT proof, returned 0 on every executable.

RAT missing candidate, RAT broken chain, RAT reversed candidates, SAT bogus empty clause, RUP missing hint, RUP flipped sign, RUP deleted hint, RUP missing empty clause, addition after empty clause, truncated LEB128, nonminimal LEB128, overflowing LEB128, LRAT negative zero, truncated frame header, oversized CNF length, bad DIMACS header, DIMACS negative zero, DIMACS variable out of range, PHP(6,5) truncated by one byte, bv_mul4_comm truncated by one byte.

## Method and reproduction

- Pure uses `export_code open` to expose constructors without overrides. Opt uses `Code_Target_Numeral` and SML `code_printing`. A phantom width parameter on a Word64 carrier represents HOL’s single word constructor. Operations narrow to their unsigned width and widen the result. Shifts mask their counts. HOL defines division by zero as zero and remainder by zero as the dividend.
- Opt uses zero-copy byte slices, growable vectors and a fixed mark buffer. Poly/ML packs Word32 and Word64 into unboxed Word8Array via PackWord32Little. The checker uses the handles linearly, which makes mutation appropriate here. SML does not enforce that ownership discipline. Lambek checks it in Ring-0.
- Python times release of a ready launcher through child exit with `perf_counter_ns`. A small static Linux launcher uses `CLONE_PARENT` so Python can call `os.wait4` on the checker without charging it Python’s pre-exec RSS. The launcher's small pre-exec footprint sets a floor for tiny images. Timing includes fork, exec, stdin from a cached regular file, and shutdown. Proof generation, compilation and the launcher’s own startup are excluded.
- Input `Lrat.thingol` SHA-256 `c0fb0020fc69258b6491d85a67d1bee8838d82f43fdcafa8e85efe020f849fbe`.
- Both C builds use `-std=c99 -O3 -DNDEBUG`. LLVM uses `clang -O3 -mcx16` and `ld --static -nostdlib`.
- Run [the benchmark](../tests/bench_isabelle_lrat.py) from the repository root with `python3 tests/bench_isabelle_lrat.py --runs 5 --report examples/isabelle_lrat_bench_report.md`. Use `--thingol PATH` to supply a pre-exported file as in this run.
- Linux cgroup lifetime peak 2,063.3 MiB including builds and other activity, 0 OOM events and 0 OOM kills.
