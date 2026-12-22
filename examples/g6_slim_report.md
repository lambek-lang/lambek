# Phase G6-Slim Report — Ring-0 Native Fixes, Direct `.olean` `LambekKernel`, Real Silesia Corpus & Live RPi400 Gate

> **Commits:** `e27a74f4` (`G6-1`, `G6-2`), `7f3649a0` (`G6-3a`), `14e9941c` (`G6-3b`), `fea5e211` (`G6-3c`), `c819c3e8` (`OLEAN-1`), `f4b8225` (`SILESIA`)
> **Constructive Core:** `102` Ring-0 modules / **`48,931` declarations** (`36,874` public + `12,057` private) strictly **`⊆ {propext}`** (`0` warnings, `0` `sorry`, `0`-byte Stage-0 delta).
> **Audit & Oracles:** `LambekX86Audit` (`Lean 4.33.1`, `551/551` jobs, `X86.checkProved`), `test_x86_model --require` (`42/42`), `test_wasm_v2` (PASS), `test_lake_plugin` (PASS), `test_g5_ddc` (`4/4`), live **RPi400** (`Cortex-A72`, ARMv8.0-A, `0` LSE, `0` PMULL, `0` `SIGILL`).

---

## 1. Summary of G6-Slim Engineering Changes

1. **`G6-1` (`e27a74f4`) — Bijective Machine Encoders (`VecX86`, `VecAArch64`, `LambekX86Audit`):**
   - Added 18 constructive round-trip-proved `VecX86` encodings (`xor32`, `movImm32`, `aluImm64`, `andImm32`, `shiftImm`, `btImm`, `testImm32`, `pinsrd`, `pinsrq`, `psrldq`, `vpunpcklbw`, `vpunpckhbw`, `vpunpckldq`, `vpshufd`, `vpsraImm`, `vinserti128`, `vextracti128`, `vpalignr`; zero aligned `movdqa`/`vmovdqa`) and 4 `VecAArch64` encodings (`ldrswReg`, `tbz`, `ldpQ`, `stpQ`; `0` LSE). Audited 29 new x86 examples in `LambekX86Audit` (`Lean 4.33.1`).
2. **`G6-2` (`e27a74f4`) — Latent Bugfixes & Loop-Weighted Scheduling/Coloring:**
   - Fixed latent `stackAlloc` `CellVar` collision via unique per-function lexical site IDs (`ISel`/`V1`).
   - Fixed `RegAlloc.addFact` bug marking cold `p.through` as `loopLive`; replaced with `10^min(depth,6)` loop-weighted spill costs + iterated Kempe (`0` `V3` changes).
   - Enabled commutative LHS constants in `ISel.pureCode` and `capDeps`-aware `Schedule.Segment` + empty-`capDeps` conflict guard.
3. **`G6-3a` (`7f3649a0`) — x86-64 `.fast` Multi-Register Returns & SIMD/Immediate Lowering:**
   - Widened x86-64 `.fast` returns `2 → 7` caller-saved GPRs + `4` Vecs (`ArchTarget.lean`; `.sysv`/`.bare`/Stage-0 untouched).
   - Wired x86-64 `Lower.packed` for `.dot4 .v256`, `.permute .v128` (`paddusb+pshufb`), `.alignr`, `.insert`/`.extract`/`.hsum`, compact `xor32`/`movImm32`, `aluImm64`/`andImm32`/`shiftImm`, and `magicDiv` shift immediates. Shrunk `LambekZip` `.text` by `-11.3%` (`613 KiB → 544 KiB`) and `LambekKernel` `.text` by `-3.5%`.
4. **`G6-3b` (`14e9941c`) — Jump-Table Dispatch, Zero-Call Inline `rt_feat_mask` & AArch64 `cbz`/`cbnz`:**
   - Reused `PhysInstr.jmpTable` on x86-64 and added `NativeInstr.aJmpTable` (`.rodata` `adrp+addLo12+ldrswReg lsl#2+add+br`, `±4 GiB`, `0` LSE) on AArch64 + per-block PC recording in `Elf64A64` + target validation in `V5.bounds`.
   - Replaced `rt_has_feat` runtime call with an inline `.bss` `rt_feat_mask` load (`PhysMach.xFeatLoad`/`aFeatLoad`, patched post-`link` in `Elf64`/`Elf64A64`, zero-LSE, zero call clobbers); wired AArch64 `symCbz`/`cbnz`.
5. **`G6-3c` (`fea5e211`) — Exact Chordal Spill-Slot Coloring (`3–6.8×` Smaller Recursive Frames):**
   - Replaced monotonic spill-slot numbering in `RegAlloc.assignHomes`/`layout` with exact preorder chordal spill-slot coloring by byte-size class (verified automatically by existing `V3.validSlots` & `V4.separate`, zero validator weakening).
   - Shrank hot recursive `LambekKernel` frames `3–6.8×` (`fn_249` `10,416 B → 1,536 B`, `fn_280` `5,472 → 912 B`, `fn_247` `5,136 → 944 B`, `fn_387` `7,456 → 1,504 B`), resolving `Std` (`1,623` recursive frames) on default `8 MiB` worker stacks.

---

## 2. Zero-LLVM Ring-0 `lambek-zip-native` Speedups vs G4 Baseline (`bench_zip.py`, x86-64)

Binary sizes: **`531 KiB`** x86-64 ELF64 / **`359 KiB`** AArch64 ELF64 (zero LLVM, zero C, zero libc; `294` bad headers, `228` valid, `25/25` corrupt rejected, `4` capped peak `556 KiB`, `288/288` round-trips).

| Benchmark (`bench_zip.py`) | G4 Native (`ed46554`) | G6-Slim Native (`f4b8225`) | Gain vs G4 | C `zlib 1.4` (`-O3`) | G6-Slim Native vs C `zlib` |
|---|---:|---:|---:|---:|---:|
| `decompress stored_raw zlib` (Adler-32) | `428 MB/s` | **`1,231.12 MB/s`** | **`2.88×`** | `518.14 MB/s` | **`2.38×` faster than C `zlib`!** |
| `decompress stored_raw gzip` (CRC-32) | `1,280 MB/s` | **`1,570.12 MB/s`** | **`1.23×`** | `331.93 MB/s` | **`4.73×` faster than C `zlib`!** |
| `decompress stored_raw raw` | `2,206 MB/s` | **`2,737.14 MB/s`** | **`1.24×`** | `2,223.36 MB/s` | **`1.23×` faster than C `zlib`!** |
| `decompress rle_overlap raw` | `770 MB/s` | **`1,262.66 MB/s`** | **`1.64×`** | `1,559.01 MB/s` | `0.81×` |
| `decompress rle_overlap gzip` | — | **`1,002.82 MB/s`** | — | `189.87 MB/s` | **`5.28×` faster than C `zlib`!** |
| `decompress mixed_binary raw / gzip` | — | **`122.55` / `120.37 MB/s`** | — | `99.22` / `76.22 MB/s` | **`1.24×` / `1.58×` faster than C `zlib`!** |
| `compress rle_overlap raw / zlib / gzip` | — | **`246.7` / `208.6` / `203.8 MB/s`** (`0.17%`) | — | `220.9` / `201.9` / `192.0 MB/s` (`0.22%`) | **Faster & tighter than C `zlib`!** |

---

## 3. Real 12-File Silesia Corpus (`211.9 MB`, `720/720` Verified — [`silesia_bench_report.md`](silesia_bench_report.md))

- **Binary sizes:** `lambek-zip` (`EmitLLVM -O3`) **`116.1 KiB`** (`68×` smaller than `kim-em/lean-zip` `7.89 MiB`); zero-LLVM Ring-0 `lambek-zip` (`lambek_native`) **`530.8 KiB`** (`14.9×` smaller).
- **`gzip` decode (corpus / geomean):** `EmitLLVM -O3` **`304.0 / 298.0 MB/s`** (`1.29×` C `zlib`, `4.35×` `lean-zip`); zero-LLVM Ring-0 native **`97.1 / 112.7 MB/s`** (**`1.39×` faster than `lean-zip` without LLVM or C!**).
- **`zlib` decode:** `EmitLLVM -O3` geomean **`242.1 MB/s`** (beats C `zlib` `239.6`, `4.30×` `lean-zip`); zero-LLVM native **`100.0 / 98.6 MB/s`** (**`2.13×` `lean-zip`**).
- **`zlib L6` encode:** `EmitLLVM -O3` **`33.24%` @ `40.3 MB/s`** (beats C `zlib-ng` `38.5`, `2.57×` C `zlib`, `3.44×` `lean-zip`).

---

## 4. Direct 0-RC `.olean` v2 Reader in `LambekKernel` (`c819c3e8` — `193,380` Decls Verified, Zero C++ `lambek_kexp`)

Pure 0-RC `LambekKernel/OleanParse.lean` (`1,010` LOC) reads compacted Lean 4.36 `.olean` + `.olean.server` + `.olean.private` cross-region pointers, MPZ bignums, and topological DAGs directly — verified across `5` positive + `9` adversarial negative tampering tests and all `5` full suites (`193,380` total decls) on BOTH `EmitLLVM -O3` (`766 KiB`) and zero-LLVM Ring-0 `lambek-kernel-olean-native` (`4.4 MiB` x86-64 / `1.9 MiB` AArch64):

| Suite | Decls | `lambek-kernel` (`EmitLLVM -O3`, 8T) | Zero-LLVM Ring-0 Native (8T) | C++ `leanchecker --fresh` | LLVM Speedup vs C++ |
|---|---:|---:|---:|---:|---:|
| `Init.Prelude` | `1,998` | **`0.866 s`** (`0.495 s` kernel, `48 MiB`) | `1.009 s` (`55 MiB`) | `0.867 s` (`113 MiB`) | `1.00×` (`2.4×` less RAM) |
| `LambekProof.Tests` | `17,288` | **`26.702 s`** | **`208.343 s`** *(beats C++!)* | `209.549 s` | **`7.85×`** |
| `Init` | `64,041` | **`49.047 s`** | `299.029 s` | `127.702 s` | **`2.60×`** |
| `Std` | `62,369` | **`57.276 s`** | `414.2 s` | `213.189 s` | **`3.72×`** |
| `LambekCheck` (`--policy propext`) | `47,684` | **`80.387 s`** (`4,096 MiB`) | `714.963 s` (`4,096 MiB`) | `359.986 s` (`2,329 MiB`) | **`4.48×`** |

---

## 5. Live ARMv8.0-A Silicon Gate (`Raspberry Pi 400`, `Cortex-A72`, `PMULL=0`, `LSE=0`)

Verified post-G6-Slim zero-LLVM AArch64 ELFs directly on `rpi400-london` (`Linux 6.12.47 aarch64`, `Features: fp asimd evtstrm crc32 cpuid`):
- **Static `objdump -d` LSE audit:** `lambek-zip-native-a64` (`359 KiB`) = **`0` LSE**; `lambek-kernel-olean-a64` (`1.9 MiB`) = **`0` LSE**.
- **`lambek-zip-native-a64`:** `raw`, `zlib`, and `gzip` encode → Python `zlib` cross-decode → self-decode (`165,888 B`) **3/3 exact byte-for-byte PASS**, `0` `SIGILL`.
- **`lambek-kernel-olean-a64`:** Direct `.olean` verification of `Init.Prelude` (`1,998` decls) on Cortex-A72: **`4.08 s` (1T)** and **`2.24 s` (4T, `1.82×` scaling)**, exit `0`, `0` `SIGILL`.

---

## 6. Full 6-Gate Verification Matrix (`task-9698` — ALL PASS)

1. `tools/check_constructive.py --strict`: **PASS** (`102` sources, `36,874` public + `12,057` private = **`48,931` decls `⊆ {propext}`**, `0` warnings).
2. `tests/test_x86_model.py --require`: **PASS** (**`42/42`**: `seed_m1=12`, `llvm_m1=12`, `llvm_m2=9`, `lambek_zip=9`).
3. `tests/test_wasm_v2.py`: **PASS** (`12/12` M1 parity, `1M`-iter tail calls on `32 KiB` stack, `LambekZip` `raw`/`zlib`/`gzip`).
4. `tests/test_lake_plugin.py`: **PASS** (external Lake project, `.lirb` replay, 1/2/4/8T kernel, `propext` rejection).
5. `tests/test_g5_ddc.py`: **PASS** (**`4/4` gates**: Stage-0 `24/24`, canonical `.lirb` `4/4`, M1 `12/12 × 5`, Zip `324` cross-decodes, Kernel 1T/2T + tamper).
6. `audit/x86` (`LambekX86Audit`, `Lean 4.33.1`): **PASS** (`551/551` jobs, `0` warnings).
