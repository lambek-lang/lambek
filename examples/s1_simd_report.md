# Phase S1 + N0 Gate Report — Expanded Algebraic SIMD, `brHasFeat`, and Constructive Kernel Policies

**Date:** 2026-12-20  
**Scope:** Expanded Phase `S1` (`S1-1`, `S1-N0`, `S1-2`, `S1-3`, `S1-4`, `S1-G`) — freezing `LambekIR`'s portable dual-arch algebraic SIMD + scalar vocabulary and `N0` kernel axiom policies before Phase `G4` builds Ring-0 native encoders.

---

## 1. Architectural Summary

| Layer | Additions | TCB / Axiom Class |
|---|---|---|
| **Ring-0 `LambekSpec` + `LambekBackend` (`S1-1`, `ba5cd7c`)** | `UnOp.popcnt`, `PureOp.select`, 7 `SimdBinOp`s (`andnot`, `uaddSat`, `usubSat`, `saddSat`, `ssubSat`, `umulhi`, `smulhi`), 9 `SimdOp`s (`bitcast`, `permute`, `alignr`, `clmul`, `bitmask`, `widen`, `narrow`, `dot4`, `select`), `IsaFeat.{ssse3,pclmul,vpclmul,vnni,popcnt}`, ordered `featCaps`, vector slots in register-only `PackDecl`, and `NarrowCond.brHasFeat` framed constructively via `HeapSat.featImm`. | **Ring 0 `⊆ {propext}`** (`39,798` `LambekCheck` decls, `393` `LambekProof` decls; Stage-0 M1 `12/12` 0-byte parity). |
| **N0 Kernel Policies (`S1-N0`, `7d405ae`)** | `policyNoAxioms` (`3`: `∅`, `--policy none`) and `policyConstructive` (`4`: `{propext, Quot.sound}`, `--policy constructive`) in `LambekKernel`, `LambekKexp`, and `test_kernel.py`. | `0-RC` static `lambek-kernel` (`689 KiB` x86-64). |
| **`EmitLLVM` + Dual-Arch Runtimes (`S1-2`, `da8ee08` + `251c182`)** | Cached startup `cpuid`/`xgetbv` (x86-64) and `AT_HWCAP` (AArch64) probing into immutable `.bss` `rt_feat_mask` (`rt_has_feat` `memory(none)`), per-function LLVM `"target-features"` derived directly from `CapTy.feat` in `paramCaps`, zero-shuffle `dot4` (`pmadd.wd` on x86-64, `mul16+addp` on AArch64; `vpermd` `34 → 2`), exact zero-extending cross-lane `permute`, and `pclmulqdq`/`pmull64`. | Host codegen + freestanding `.s` (`test_llvm_rt.py` 100% PASS on x86-64/QEMU/no-SSSE3/AArch64; `x86-run` **42/42 PASS**). |
| **`LambekStd` + `LambekExtract` (`S1-3`, `b810a19`)** | `BitOps.{popcnt32,popcnt64,select32,select64}`, pure-Lean `Simd128`/`Simd256`, explicit 0-slot `Feat*` capability tokens (`probePclmul`/`probeAvx2`/etc.), 16B `v128` (+ AVX2 32B `v256`) `copyFromRo`, and PCM-slack 16B `v128` `extendWithin` with a 1-instruction `permute` $\mathbb{Z}$-action loop (`pi_d`/`rot_d`) covering all overlapping distances `1 ≤ d ≤ 15` with zero history reloads. | `499` `BitOps`/`Simd`/`LinArray` decls `⊆ {propext, Quot.sound}`; `test_extract.py` 100% PASS (`18` `ConcMachine` runs, `0` leaks). |
| **`LambekZip` Kernels (`S1-4`, `69886b0`)** | Verified 4-stream `clmul` `GF2CRC` (`probePclmul` + verified Slice-by-16 fallback, fold constants proved by $\mathbb{F}_2$-linearity + 64-bit basis `decide`), verified Fubini vertical-accumulator `dot4` Adler-32 (`Simd256` AVX2 + `Simd128` baseline SSE2/NEON), and verified 16B `Simd128` (`eqU8 → bitmaskU8 → ctz64`) `Deflate.matchLen64`. | **0 C FFI, 0 `sorry`**, `3,496` decls across 11 core modules `⊆ {propext, Quot.sound}`; **`5,140` decls of `LambekZip.ZlibEnc` independently audited by `lambek-kernel --policy constructive` (`rc=0`, `23.98s` 1T)**. |

---

## 2. Static Binary Footprint & Disassembly Audit

| Artifact | Target | Size (unstripped static ELF, 0 libc) | Key Verified Vector Instructions |
|---|---|---:|---|
| `lambek-zip-x86` | `x86_64` (`-mcx16`) | **122 KiB** | `pclmulqdq` (`32`), `vpmaddwd` (`16`, `vpermd=2`), `vpshufb` (runtime `cpuid`/`xgetbv` dispatch) |
| `lambek-zip-v3` | `x86_64` (`-march=x86-64-v3`) | **122 KiB** | Same single `.ll` with AVX2/BMI2 baseline (`vpmaddwd=16`, `vpermd=2`, `pclmul=32`, `vpshufb=1`) |
| `lambek-zip-a64` | `aarch64` (`-mcpu=generic`) | **89 KiB** | `pmull`/`pmull2` (`32`, `AT_HWCAP` `HWCAP_PMULL` gated), `umull` (`35`), `tbl` (`8`), **0 LSE** |
| `lambek-kernel` | `x86_64` (`-mcx16`) | **689 KiB** | Standalone 0-RC parallel proof checker (`--policy none/propext/constructive/std/all`) |

---

## 3. x86-64 Throughput vs. C `zlib` and C `libdeflate 1.26` (Host Coffee Lake)

Median of 3 runs × 8 iterations (`bench_zip.py --libdeflate --runs 3`; `288/288` roundtrips, `25/25` corrupt rejections vs. `libdeflate`'s `23/25`, `384–1,052 KiB` RSS vs. `1,920–2,616 KiB` for C):

| Operation | Payload | Format | Pre-S1 (`G2c`) | **S1 `lambek-zip` (`-mcx16`)** | **S1 `lambek-zip-v3`** | C `zlib` | C `libdeflate 1.26` | S1-v3 vs `zlib` | S1-v3 vs `libdeflate` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| decompress | `stored_raw` | `raw` | — | 11,015 MB/s | **11,104 MB/s** | 12,862 MB/s | 13,796 MB/s | 0.86× | 0.80× |
| decompress | `stored_raw` | `zlib` (Adler-32) | 3,830 MB/s | 7,132 MB/s | **7,317 MB/s** | 2,573 MB/s | 10,036 MB/s | **2.84×** | 0.73× *(pure Adler-32: **21.4 GB/s** > `libdeflate` 19.5 GB/s!)* |
| decompress | `stored_raw` | `gzip` (CRC-32) | 2,304 MB/s | 7,189 MB/s | **7,692 MB/s** | 1,709 MB/s | 9,724 MB/s | **4.50×** | 0.79× *(pure CRC-32: **25.0 GB/s**, **3.34×** vs G2c!)* |
| decompress | `text_code` | `raw` | 2,540 MB/s | 2,580 MB/s | **2,721 MB/s** | 1,701 MB/s | 4,544 MB/s | **1.60×** | 0.60× |
| decompress | `text_code` | `zlib` | 1,670 MB/s | 2,272 MB/s | **2,520 MB/s** | 1,138 MB/s | 4,270 MB/s | **2.21×** | 0.59× |
| decompress | `text_code` | `gzip` | 1,324 MB/s | 2,299 MB/s | **2,427 MB/s** | 909 MB/s | 4,229 MB/s | **2.67×** | 0.57× *(**+83%** vs G2c!)* |
| decompress | `rle_overlap` | `raw` | 3,240 MB/s | 3,432 MB/s | **3,476 MB/s** | 1,833 MB/s | 2,472 MB/s | **1.90×** | **1.41×** |
| decompress | `rle_overlap` | `zlib` | — | 2,924 MB/s | **3,295 MB/s** | 1,171 MB/s | 2,309 MB/s | **2.81×** | **1.43×** |
| decompress | `rle_overlap` | `gzip` | 1,595 MB/s | 2,975 MB/s | **3,305 MB/s** | 947 MB/s | 2,294 MB/s | **3.49×** | **1.44×** *(**2.07×** vs G2c!)* |
| decompress | `mixed_binary` | `raw` / `zlib` / `gzip` | 563 MB/s | 502–516 MB/s | **538–551 MB/s** | 428–532 MB/s | 901–910 MB/s | **1.04–1.26×** | 0.60× |
| compress | `text_code` | `raw` / `zlib` / `gzip` | 361 MB/s | 435–450 MB/s | **441–451 MB/s** | 168–181 MB/s | 249–255 MB/s | **2.44–2.69×** | **1.77×** |
| compress | `rle_overlap` | `raw` / `zlib` / `gzip` | 1,059 MB/s | 1,768–1,961 MB/s | **1,712–1,979 MB/s** | 247–277 MB/s | 565–583 MB/s | **6.61–7.14×** | **3.03–3.40×** |
| compress | `mixed_binary` | `raw` / `zlib` / `gzip` | 62 MB/s | 63–64 MB/s | **64–67 MB/s** | 38–39 MB/s | 114–116 MB/s | **1.66–1.74×** | 0.57× |
| compress | `incompressible` | `raw` / `zlib` / `gzip` | 49 MB/s | 50–52 MB/s | **51–52 MB/s** | 46–47 MB/s | 83–84 MB/s | **1.10–1.13×** | 0.62× |

- **23 / 24 wins over C `zlib`** (up to **7.14×** faster, `3–5×` less RAM).
- **Beats C `libdeflate 1.26` on 9 / 24 benchmarks** (`rle_overlap` decompress `1.41–1.44×`, `rle_overlap` compress `3.03–3.40×`, `text_code` compress `1.77×`) and matches/beats `libdeflate`'s pure Adler-32 rate (**21.4 GB/s** vs `19.5 GB/s`).

---

## 4. Live Dual-ARM64 Silicon: Single 89 KiB ELF Across Apple A10 (`PMULL`) & Raspberry Pi 400 (No `PMULL`)

The **exact same byte-for-byte 89 KiB zero-libc `lambek-zip-a64` ELF** passed **288/288 roundtrips + 25/25 corrupt rejections + 294 bad headers** on **two different ARM64 machines**, proving single-binary `brHasFeat .pclmul` dispatch via Linux `AT_HWCAP` on real silicon:

| Operation | Payload | Format | **Apple A10 (iPhone 7, `HWCAP_PMULL=1`, hardware `pmull`)** | **Raspberry Pi 400 (Cortex-A72, `HWCAP_PMULL=0`, Slice-by-16 fallback)** |
|---|---|---|---:|---:|
| decompress | `stored_raw` | `raw` | **10,586.22 MB/s** | **3,378.21 MB/s** |
| decompress | `stored_raw` | `zlib` (NEON `umull`+`addp` Adler-32) | **2,887.37 MB/s** | **887.75 MB/s** |
| decompress | `stored_raw` | `gzip` (`pmull` vs Slice-by-16 fallback) | **6,513.95 MB/s** *(16.9 GB/s pure CRC-32!)* | **637.62 MB/s** *(0 `SIGILL`!)* |
| decompress | `rle_overlap` | `raw` / `zlib` / `gzip` | **3,446 / 989 / 2,713 MB/s** *(beats desktop `libdeflate`!)* | **1,698 / 712 / 569 MB/s** |
| decompress | `text_code` | `raw` / `zlib` / `gzip` | **1,143 / 563 / 866 MB/s** | **1,056 / 576 / 462 MB/s** |
| compress | `rle_overlap` | `raw` / `zlib` / `gzip` | **1,351 / 922 / 1,223 MB/s** *(2.47× desktop `libdeflate`!)* | **617 / 398 / 373 MB/s** |
| compress | `text_code` | `raw` / `zlib` / `gzip` | **263 / 278 / 210 MB/s** | **153 / 136 / 132 MB/s** |
| Peak RSS | all cases | — | **512–1,024 KiB** | **384–1,036 KiB** |

---

## 5. Verification Gates Summary

- `python3 lambek-v2/tools/check_constructive.py --strict`: **PASS** (`74` modules, `39,798` decls strictly `⊆ {propext}`).
- `LambekProof` axiom audit: **PASS** (`393` decls strictly `⊆ {propext}`).
- `LambekStd.{BitOps,Simd,LinArray}` axiom audit: **PASS** (`499` decls strictly `⊆ {propext, Quot.sound}`).
- `LambekZip` core codec axiom audit: **PASS** (`3,496` decls across 11 modules strictly `⊆ {propext, Quot.sound}`); `LambekKernel --policy constructive` independently audited `LambekZip.Checksum` (`3,660` decls, `14.57s`) and `LambekZip.ZlibEnc` (`5,140` decls, `23.98s`) with `rc=0`.
- `python3 lambek-v2/tests/test_llvm_rt.py`: **PASS** (x86-64 `-mcx16`/`-march=x86-64-v3`, QEMU x86-64 no-SSSE3, QEMU AArch64 `max` & `cortex-a53`).
- `python3 lambek-v2/tests/test_extract.py`: **PASS** (Lean, x86-64, QEMU AArch64, `18` `ConcMachine` runs, `0` leaks).
- `python3 lambek-v2/tests/test_kernel.py --self-test --quick`: **PASS** (`6/6` positive, `17/17` negative, `20/20` policy verdicts).
- `python3 lambek-v2/tests/test_x86_model.py --require`: **42 / 42 PASS** (including new S1 SIMD `lambek-zip` with `cpuid`/`xgetbv`/`pclmulqdq`/`vpmaddwd`/`vpshufb`).
- `./lambek-v2/tools/stage0_extract_check.sh --m1`: **PASS** (`0-RC`, `12/12` byte-identical ELF64 parity).
