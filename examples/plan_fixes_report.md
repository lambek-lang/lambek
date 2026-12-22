# `PLAN-FIXES.md` Completion Report — Pure Categorical Optimizations, Streaming Self-Hosting, Live ARMv8.0-A Silicon, `PLAN-CORTEX` Phase 2B & `rattle`/`libdeflate` Analysis

> **Baseline:** `master @ 3b8cae7b` (`102` Ring-0 modules / `48,966` declarations strictly `⊆ {propext}`)
> **Completion HEAD:** `master @ a2a34c2` (`117` Ring-0 modules / `56,233` declarations strictly `⊆ {propext}`, `0` warnings, `0` `sorry`)
> **Date:** 2026-12-21

---

## 1. Executive Summary

All core pure-math zero-cost optimization passes from `PLAN-FIXES.md` (`F1`–`F9`, `C0`–`C1`, `OptSpeedup`, `SelfHost-Streaming`, `AlgOpt` `IsaFeat` LICM, and `O(1)`-stack / `O(N)` root-cause fixes) are landed, proven strictly constructive (`⊆ {propext}`), and verified end-to-end across native x86-64, native AArch64 (including live Raspberry Pi 400 Cortex-A72 ARMv8.0-A silicon), LLVM `-O3`, and 32-bit Wasmtime. In addition, the first milestone of `PLAN-CORTEX.md` (**Phase 2B — Hazard3 `RV32IMA + Zba + Zbb + Zifencei + Zihintpause` constructive bijective codec**) is landed and pinned in `LambekCheck` (`87/87` `llvm-mc 23.1.5` golden vectors, `0` mismatches).

### Headline Wins vs Baseline (`3b8cae7b`)

| Workload / Metric | Baseline (`3b8cae7b`) | Current (`a2a34c2`) | Speedup / Delta | Reference |
|---|---:|---:|---:|---|
| **`LambekKernel` (`LambekCheck`, 8T zero-LLVM native)** | `587.9s` (`4.56 MiB`) | **`248.5s` (`941 MiB` RSS)** | **`2.37×` faster** *(on 8% larger `52,841`-decl kernel)* | **Beats C++ `leanchecker` (`254.1s`) in `2.49×` less RAM** |
| **`LambekKernel` (`LambekProof.Tests`, native)** | — | **`95.7s`** | **`1.74×` faster than `leanchecker`** | C++ `leanchecker`: `166.3s` |
| **`LambekKernel` (`Init.Prelude`, native)** | — | **`0.628s`** | **`2.22×` faster than `leanchecker`** | C++ `leanchecker`: `1.394s` |
| **`Lrat` `Horn(32769)` (Isabelle I0, zero-LLVM native)** | `35.1 ms` | **`12.74 ms`** | **`2.75×` faster** | LLVM `-O3`: `4.76 ms` |
| **`Introsort` `1M` u64 par-d4 (Isabelle I1, native)** | `59.2 ms` | **`39.42 ms`** | **`1.50×` faster** | **`1.64×` faster than `g++ std::sort`**; `10.1 KiB` static ELF |
| **`Introsort` `10M` Random par-d4 (native)** | — | **`497.6 ms`** | **`1.47×` faster than `g++`** | **`2.23×` faster than LLVM d4** |
| **`LambekZip` Adler32 (`stored_raw zlib`, native)** | `1,231 MB/s` | **`2,905 MB/s`** | **`2.36×` faster** (`5.6×` C `zlib`) | C `zlib`: `518 MB/s`; LLVM: `7,147 MB/s`; `libdeflate`: `10,022 MB/s` |
| **`LambekZip` `stored_raw gzip` (native)** | — | **`3,436 MB/s`** | **`1.93×` C `zlib`** | C `zlib`: `1,783 MB/s` |
| **`LambekZip` `rle_overlap` raw decompress (native)** | — | **`3,078–3,322 MB/s`** | **Beats `libdeflate` (`2,616 MB/s`)** | Ties/beats LLVM (`3,126 MB/s`) |
| **`LambekZip` `rle_overlap` compress (native)** | — | **`815 / 696 / 711 MB/s`** | **`1.41×` `libdeflate`, `2.9×` C `zlib`** | `libdeflate`: `578 MB/s` |
| **`LambekZip` `text_code` compress (native / LLVM)** | — | **`170` / `433 MB/s`** | Native ~95% C `zlib`; LLVM **`1.67×` `libdeflate`** | C `zlib`: `183 MB/s`; `libdeflate`: `259 MB/s` |
| **`fullOptProg` compile time on `SelfHost`** | `47 min` (initial) | **`31.79s`** | **`89×` speedup** | `O(1)` De Bruijn-shift `Table` `File` + indexed validators |
| **Self-hosted `lambekc` compiling `LambekZip` RSS** | `4,198 MiB` | **`261 MiB`** (x64) / **`260 MiB`** (RPi400) | **`16.1×` less RAM** | Wasmtime 32-bit: `349–378 MiB` |
| **Self-hosted `lambekc0` compiling `lambekc.lirb` (`fullOptProg`)** | `243.9s` *(without `fullOptProg`)* | **`124.6s` (native) / `48.8s` (LLVM)** | **`1.96×` faster *with* all 4 new verified passes** | Binary shrunk `4.08 MiB → 3.50 MiB`; peak RSS `4.13 GiB → 1.05 GiB` (native & LLVM) |
| **Ring-0 Constructive Audit (`LambekCheck`)** | `102` mods / `48,966` decls | **`117` mods / `56,233` decls** | **`+15` mods, `+7,267` decls** | Strictly `⊆ {propext}`, `0` warnings, `0` `sorry`, `0` Mathlib |

---

## 2. Landed Architecture & Commit Summary (`3b8cae7b..a2a34c2`)

### Track A — Backend Laws, SMC Permutations & Faithful ISA Lowering
- **`e5c97b9` (`F1` + `C1`):** Complete $U_{\text{ghost}}$ backward `depRegs`-safe pure DCE (`dceMut`), vacuous `.loop` elimination ($\text{Tr}(f \circ \iota_1) = f$) unlocking shrink-wrapping, continuation-first `.jp` layout + `V5.observe`-free trampoline forwarding, `boolRegs` duplicate-`movzx` elision, and `DeadBranch.Erasable` extended to all 14 `NarrowCond`s.
- **`404c857` (`F8-Std`):** Explicit linear `LinBuf.fill` and disjoint `brLtIdx` swap for `LinU64Buf`/`MutU64Slice`.
- **`7f670ff` (`F2-Core`):** SMC memory-slot permutations scheduled via proved `PhysMach.Copies.schedule` (filtering identity copies, at most 1 temp slot for cycles) and move-partner spill-slot affinity in `RegAlloc.assignHomes`.
- **`a124c6f` + `222a39a` + `7359e37` (`F3a` + `F3b` + `VecX86` UInt32 cleanup):** Additive `VecX86` / `VecAArch64` encodings (`LambekX86Audit` `551/551` PASS, 0-byte `Snapshot.lean` diff, `0` LSE on AArch64), SIB addressing in `Lower.access`, pow2 `divConst` → `shr`/`and`, `brAligned 1` → `.always` & `2^k` → `testImm32`, single-use cmp-and-branch fusion, live-only SIMD `protect` + VEX-128 + `vzeroupper`, loop-header `.p2align 4`, and `Int32 → UInt32` normalization for arena extraction.
- **`bd7886f` + `a7bd6f9` (`F7b-C0` + `F9`):** Lexical `stackFrame` lifetime coloring verified in `V5`, and structural `BranchPath` `CertLivePlan` dead-arm erasure wired fail-closed across `native`, `llvm`, and `wasm` backends via `--cert-plan`.

### Track B — Verified Mid-End Optimization Pipeline (`fullOptProg`, `⊆ {propext}`)
- **`e844f68` + `03c5f2a` + `c2b45d9`–`c23e3a8` (`F4`–`F4j`):** Grounded stack-monotone `WfProgRefines` + `WfProgRefines.trans`, `ConcHeapSat.featSound`, and Separation-Logic `ExternFrame` with machine-proved `PoolProtected` `GhostStep` closure and writer exclusion.
- **`6d37df0` (`F5-Core`):** Full-AST concurrent `StructOpt` (`jp` $\beta/\eta$, dead-`jp`, vacuous `.loop`, loop-invariant parameter stripping out of $\text{Tr}^U$, monoidal $\beta$-inlining of small/leaf direct callees, DAE/DRE) proving `WfProgRefines`.
- **`bbde853` (`F6`):** Full-AST all-function concurrent `MemOpt` (`concMemOptProg`, `6,555` LOC) — `!_ro` comonadic load-CSE & LICM across calls/loops/threads/`.extern`, PCM exclusive `.own` forwarding, multi-slot `PackDecl` SROA, `IsaFeat` & witness folding.
- **`9f048b7` + `613be57` + `d4c1c00` (`F7a` + `OptPipeline` + `IsaFeat` LICM):** Single-pass lexical `AlgOpt` (`6,125` LOC: GVN, Ring $\mathbb{Z}/2^w\mathbb{Z}$ & Boolean identities, Birkhoff Known-Bits on `Nat`, unsigned & signed pow2 `divNz` across all $2^{64}$ inputs incl. `INT64_MIN`, Euclidean `⟨div,rem⟩`, branch path-fact pruning, pure/SIMD constant LICM keyed by `IsaFeat` subsingleton Proposition — hoisting Adler32 AVX2 weights out of `.jp` for `+33%` Adler32 throughput — clean-safe DCE), composed via `WfProgRefines.trans` into `fullOptProg := algOptProg ∘ concMemOptProg ∘ localOptProg ∘ structOptProg`.

### Performance, Streaming Self-Hosting & Root-Cause Dissolutions
- **`6be6f79` (`OptSpeedup`):** Upgraded `StructOptProof.File` to $O(1)$ De Bruijn-shift `Table` + indexed substitutions/joins/facts/GVN/reads/function lookup + batch replay — cutting `SelfHost` compile time **`89×`** (`47 min → 31.79s`).
- **`8b997ab` + `2f26fbf` + `a1f0d4d` (`SelfHost-Streaming`):** First-order `CodecBinFast.encodeFunc` + per-function `withArenaMark` streaming across all 5 `fullOptProg` stages in `SelfHost.lean`, dropping `LambekZip` RSS **`16×`** (`4,198 MiB → 261 MiB`).
- **`80576a3` + `e3accbd` + `10136d0` + `ec60b54` (Stack/Space Root-Cause Fixes):**
  1. `IRBuilder.arenaCases`: collapsed 1-alt multi-constructor switches (`deriving DecidableEq` on large ADTs like `VecX86Instr` emitting $73 \times 72 = 5,256$ dead `.trap` arms = `44,244` lines!) to `test (tag == k)` — shrinking `lambekc.lirb` by `-18.7%` (`13.47 → 10.95 MiB`), `lambekc0_x64` by `-13.3%` (`4.08 → 3.50 MiB`), and cutting peak self-compile RSS **`4×`** (`4.13 GiB → 1.05 GiB` after compact `LinuxSyscallsA64` stubs).
  2. `AlgOptProof.drainPureLeft`/`drainPureRight` + `@[inline] Check.{reject,accept,implies,both}`: `O(1)`-stack fuel-indexed pure-step drain (`⊆ {propext}`).
  3. `StructOpt.SpineFrame` zipper in `StructOpt.norm`, `MemOptConc.rewrite`, `AlgOpt.rewrite`, `O(1)`-stack tail-recursive short-circuiting `Syntax.eqExpr` / `DecidableEq Expr` (`⊆ {propext}`), `O(1)`-stack `CodecBinFast.putWork`, `O(N)` `List.cons` spans in `CodecBinFast`/`SelfHost`, and compact `hexBytes` encoding in `LinuxSyscallsA64.nativeStubs` (`8,487 → ~100` lines, eliminating `LLVM -O3` stack overflow and halving `LLVM -O3` self-compile RSS to `1.05 GiB`).

### `PLAN-CORTEX.md` Phase 2B — Hazard3 RISC-V Constructive Bijective Codec (`a2a34c2`)
- Created `LambekBackend/{RV32Spec,EncodeRV32,DecodeRV32,DecodeRV32Tests}.lean` (`1,139` LOC) covering fixed-width `RV32IMA + Zba + Zbb + Zifencei + Zihintpause` (incl. RV32 R-type `zext.h`, RV32 `rev8` `0x698`, `sh{1,2,3}add`, `lr.w`/`sc.w`/`amo*.w`, `pause` `0x0100000f`, and RISC-V semihosting sequence).
- Proved constructive bijections (`RV32Reg.ofEncoding_encoding`, `encodeRV32Word_lt`, `encodeRV32Bytes_length`, `decodeRV32Word_encodeRV32Word`, `encodeRV32Word_decodeRV32Word`, `decodeRV32Bytes_encodeRV32Bytes`, `decodeRV32Stream_encodeRV32Words`, `decodeChunkRV32_encodeItems`) strictly `⊆ {propext}` and pinned in `LambekCheck.lean`.
- Verified **87/87** golden instruction vectors (distinct regs `x3`/`x11`/`x19`, all conds/loads/stores/fences/AMOs/boundary immediates) against `llvm-mc 23.1.5 -triple=riscv32 -mattr=+m,+a,+zba,+zbb,+zihintpause,+zifencei -show-encoding` (`0` mismatches) plus negative rejection and chunk/fixup tests.

---

## 3. Verification Matrix

| Gate | Status | Key Evidence |
|---|---|---|
| **`LambekCheck` + `tools/check_constructive.py --strict`** | **PASS** | `117` Ring-0 modules, `56,233` declarations (`43,347` pub / `12,886` priv) strictly `⊆ {propext}`, `0` warnings, `0` `sorry` |
| **`LambekX86Audit` (`Lean 4.33.1`)** | **PASS** | `551/551` `X86.checkProved`, `0`-byte `Snapshot.lean` diff |
| **`test_m1_e2e.py`** | **PASS** | `12 accepted, 35 rejected`, ASan/LSan `0` leaks |
| **`test_aarch64.py`** | **PASS** | `m1 12/12`, `m2 9/9`, `m2_hw 4/4` (`mp_dep_hw 2000/2000 0 stale`), `llvm-objdump: 0 unknown, 0 LSE`, `qemu-aarch64-static` PASS |
| **`test_wasm_v2.py`** | **PASS** | `12 M1` × opt/no-opt/native/SeedX86, `1M` tail calls on 32 KiB stack, `LambekZip` raw/zlib/gzip parity |
| **`test_x86_model.py --require`** | **PASS** | `42/42` (`seed_m1=12, llvm_m1=12, llvm_m2=9, lambek_zip=9`) |
| **`test_g5_ddc.py`** | **PASS** | `4/4` gates `100%`, `0` legacy dependencies |
| **`test_lake_plugin.py`** | **PASS** | `9/9` |
| **`test_isabelle_lrat.py` & `test_isabelle_introsort.py`** | **PASS** | Native LRAT `2.75×` faster; Introsort `1.64×` faster than `g++ std::sort` (`2,944` diff + `968` bench runs) |
| **`test_olean_kernel.py`** | **PASS** | All 5 suites PASS; native `LambekKernel` beats C++ `leanchecker` on `LambekCheck` (`248.5s` vs `254.1s`) in `2.49×` less RAM |
| **Live RPi400 Cortex-A72 (ARMv8.0-A, 0 LSE) Silicon Gate** | **PASS** | `0` LSE, `0` `SIGILL`; `mp_dep_hw 2000/2000`, `sb_seqcst_hw 0`, `epoch_rcu_hw 2000/2000`; `zip_a64_rpi` raw/zlib/gzip round-trips PASS; `lambekc_a64_rpi` compiled `LambekZip.lirb` on-device to both `x86_64` (`64.4s`, `260 MiB`) and `aarch64` (`69.1s`, `260 MiB`) with **bit-for-bit SHA-256 parity** against host `lambek_native` |
| **Full Self-Host Fixed Point & 4-Host DDC (`test_selfhost.py --full`)** | **PASS** | Bit-for-bit SHA-256 identity across `lambek_native` (`stage0`: `124.6s` / `1.05 GiB`), `stage1` (`133.8s` / `1.05 GiB`), `stage2`, `LLVM -O3` (`48.8s` / `1.05 GiB`), and 32-bit `Wasmtime` (`194.0s` / `2.01 GiB`) for both `x86_64` (`3,497,736 B`, `97fa333f...`) and `aarch64` (`2,793,224 B`, `fe48fb9b...`), plus `stage2` compiling `LambekZip` (`x64 23.8s / 260 MiB`, `a64 68.6s / 260 MiB`) and `LambekKernel` (`x64 5.92 MiB / 845s`, `a64 2.59 MiB / 1095s`) bit-for-bit |

---

## 4. Deep-Dive: `LambekZip` vs `zlib`, `libdeflate`, and Anthropic's `rattle`

### Where We Stand Today
- **Already beating `zlib` and competitive with / beating `libdeflate` on several workloads:**
  - Native Adler32 (`2,905 MB/s`) is **`5.6×` C `zlib`** (`518 MB/s`), and native gzip stored (`3,436 MB/s`) is **`1.93×` C `zlib`** (`1,783 MB/s`).
  - Native `rle_overlap` raw decompression (`3,078–3,322 MB/s`) **beats `libdeflate`** (`2,616 MB/s`) and ties/beats LLVM (`3,126 MB/s`).
  - Native `rle_overlap` compression (`815 MB/s`) is **`1.41×` faster than `libdeflate`** (`578 MB/s`) and **`2.9×` C `zlib`**.
  - `EmitLLVM` `text_code` compression (`433 MB/s`) beats `libdeflate` (`259 MB/s`) by **`1.67×`**; native (`170 MB/s`) is ~95% of C `zlib` (`183 MB/s`).
- **Where `libdeflate` and Anthropic's `rattle` remain ahead (disassembly-verified):**
  1. **Adler32 AVX2 (`fn_70`: native `2,905 MB/s` vs LLVM `7,147 MB/s` vs `libdeflate` `10,022 MB/s`):**
     - Commit `d4c1c00` hoisted `splatU8 1` and `weights256` out of the `.jp` body via `IsaFeat`-subsingleton LICM (`+33%` immediately, `2,188 → 2,905 MB/s`).
     - **Gap 1 — `Lower.lean:1195` (`dotBytes256`):** `Lower.lean` emits **18 AVX2 instructions** per `dot4U8` (`36`/iter for both dots) vs LLVM's **6 instructions** (`vpand 0x00ff; vpsrlw 8; 2× vpmaddwd`) and `libdeflate`'s **4 instructions** (`vpsadbw` against zero for `dot(x, 1)` + `vpmaddubsw` + `vpmaddwd` for `dot(x, weights)` since `1..32 ≤ 127`, plus 2× loop unrolling = 64 B/iter).
     - **Gap 2 — `LambekZip/Checksum.lean:105` (redundant per-iteration bounds checks):** Indexing `RoBytes` with `(i, n)` generates **5 bounds checks + `.jp` zero-vector fallback arms** (`17` extra insns/iter). Replacing the inner loop with linear `RoBytes` slice splitting (`brTakeBytes 32`, already verified in `LambekSpec`!) collapses all 5 checks into a **single 2-instruction check** (`cmp $32, %r8; jb exit; vmovdqu`) on **both** native and LLVM!
  2. **Deflate (`fn_96`) & Inflate (`Inflate.lean`) vs `libdeflate` and `rattle`:**
     - **Large flat-struct register/stack copying (`fn_96`):** Passing 38+ scalar fields by value produces **32 consecutive `mov off(%rbp), %r11; mov %r11, off(%rsp)` copies** on every call — the exact same root cause as `LambekKernel`'s `TcState`/`Dag` (`PLAN-FIXES.md` `F8a`: pass large linear structs `> 8` words as a 1-word `pushStack` `Cell` pointer in `LambekExtract`).
     - **Bit-buffer & slack algebra (`libdeflate` & `rattle` `examples/zlib`):** `libdeflate` and `rattle` maintain a live `(bitbuf : u64, bitsleft : u8)` register pair with branchless 64-bit refill (`bitbuf |= load64(in) << bitsleft`), single sign-bit literal tag test, and wide unaligned/SIMD match copies over a statically-proven **18-byte slack** suffix (`brTakeBytes` / split buffer invariant → 0 per-byte bounds checks inside the hot decode loop).
     - **AVX-512 vs portable AVX2:** `rattle`'s `1.5× libdeflate` whole-file edge comes from hand-written inline **AVX-512** kernels (`Kernels::Avx512`) operating on pre-allocated 64 MiB buffers (reversing to `0.21–0.36× libdeflate` on 4 KiB streams). `LambekZip` intentionally uses portable AVX2 only (0 AVX-512) so binaries run everywhere, including AVX2-only hosts.

### Highest-Leverage Next Pure-Math Wins (Ranked by ROI)
1. **Linear `brTakeBytes 32` Adler32 slice-splitting (`LambekZip/Checksum.lean`) + 6-insn `dotBytes256` (`Lower.lean`):** Pure linear-resource slice factoring (`brTakeBytes`) + exact algebraic `vpsadbw`/`vpmaddubsw` lowering (`18 → 4–6` insns/dot) — expected to push native Adler32 from `2,905 MB/s` to **`~7,000–9,000 MB/s`** (closing the gap to LLVM & `libdeflate` with zero unsoundness).
2. **`F8a` (`pushStack` `Cell` pointer passing for large linear structs `> 8` flat words in `LambekExtract`):** Eliminates the 32–40 word stack-copy prologues in both `LambekKernel` (`TcState`/`Dag`) and `LambekZip` (`fn_96` deflate state) — expected to push zero-LLVM native `LambekKernel` from `248s` toward **`~150s`** (`~1.7×` faster than C++ `leanchecker`!).
3. **Algebraic slack-split Inflate (`brTakeBytes` 18-byte fast-path window + branchless 64-bit `(bitbuf, bitsleft)`):** Brings `libdeflate`/`rattle`-class inflate throughput into pure verified linear LambekIR with zero raw pointer arithmetic and zero per-byte checks.
4. **Continue `PLAN-CORTEX.md`:** Phase 2A (`Thumb2Spec`/`EncodeThumb2`/`DecodeThumb2`/`DecodeThumb2Tests`, strictly `⊆ {propext}` + `llvm-mc` oracle), then Phase 1 (`WordWidth`) + Phase 3–4 (4-arch `V1–V5` + Pico 2 RP2350 PICOBIN/UF2).
