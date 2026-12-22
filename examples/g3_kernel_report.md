# G3 Gate Report — Freestanding 0-RC Parallel `LambekKernel`, `P0` RawMachine WP & Rattle `x86-run` Oracle

> **Date:** 2026-12-19 (Refreshed after G3 Polish Passes `G3P-1..G3P-5`, `17 / 17` DAG tasks complete)
> **Scope:** Full Phase `G3` (`X86-T1` + `G3-S1` + `G3-K0..K6` + `G3-P0` + `G3-T1` + Pass A + Pass B + `G3-G` + G3 Polish `G3P-1..G3P-5`: zero-copy 3-`RoBytes` + lock-free atomic `SharedCounter` work-stealing, shrink-on-reset `LocalArena`, 78% smaller `addQuot` stack frame, Lean 4.36 projection/structural-cache parity, full Lean `Std` verification, and file-backed `--hw` harness)
> **Hardware:**
> - Host Linux x86-64: Intel Core i7-9750H @ 2.60 GHz (6C / 12T), Linux `7.3.6-arch1-5-t2`
> - Live Apple A10 ARM64: iPhone 7 (2 physical Hurricane cores, `1,958 MiB` RAM, ARMv8.0-A, `0` LSE, `16 KiB` pages), Linux `7.3.0-rc1-orchard-apple-16k`

## 1. Executive Summary & End-to-End Verification Audit

A single **100% pure-Lean, zero-C++, zero-libc, zero-RC, zero-`sorry`, zero-`@[extern]`** parallel Lean 4.36.0 proof checker (`LambekKernel`, **7,607 LOC** across 12 `Init`-only modules) compiles through `LambekExtract v2` → Ring-0 **`LambekSpec.verifyProg`** (proving memory safety, bounds safety, 0-RC linear ownership, and typed DRF across parallel `brSpawn` workers over 3 zero-copy `PoolMode.ro true` borrows + fractional `CapTy.atomic` `SharedCounter`) → `Passes.optProg` → `EmitLLVM -O3` into freestanding static ELF64 binaries (**`676.9 KiB`** x86-64 with `lock xadd`, **`366.5 KiB`** Apple A10 ARM64 with `ldxr`/`stxr` and `0` LSE / `0 __atomic_*`, **`data = 0 B`, `bss = 0 B`**, `not a dynamic executable`, vs **`5.25 MiB` + `libleanshared.so`** for `leanc -O3` from identical source — **`14.7×` smaller** on ARM64):

- **Verifies ALL FOUR real Lean 4.36 suites (`Init.Prelude`, `Init`, `Std`, AND `LambekCheck --policy propext` — `164,827` declarations total!) on default 8 MiB Linux stacks on BOTH x86-64 AND a 2016 2-core 2 GiB iPhone 7 (Apple A10 ARM64):**
  - **x86-64 `Init.Prelude` (`1,998` decls):** **`0.317 s` (1T, `9.0 MiB`) → `0.098 s` (8T, `3.24×`)** — **`15.16×` (1T) / `51.88×` (8T) faster** (`6.3×` less RAM) than `leanc -O3` (`4.80–5.06 s`, `56.7 MiB`), and **`6.98×` faster** (`12.5×` less RAM) than Lean 4.36 C++ `leanchecker` (`0.681 s`, `113.1 MiB`).
  - **x86-64 `Init` (`64,041` decls, `--policy std`):** **`41.48 s` (8T, `4.61×` scaling, `459.5 MiB` 8T RSS)** — **`2.93×` faster** than C++ `leanchecker` (`121.72 s`, `571.5 MiB`) while using **less RAM on 8 threads than C++ uses on 1 thread** (and **`-64.7%` 8T RSS** vs pre-polish `1,303 MiB`)!
  - **x86-64 `Std` (`62,369` decls, `--policy std`):** **`139.28 s` (1T, `467.7 MiB`) → `52.00 s` (4T) → `41.78 s` (8T, `3.33×`, `468.3 MiB`)** — **faster at 1T** and **`3.41×` faster at 8T** (`1.91×` less RAM) than C++ `leanchecker --fresh Std` (`142.63 s`, `895.1 MiB`)!
  - **x86-64 `LambekCheck` (`38,417` decls, `--policy propext`):** **`143.46 s` (1T, `511.8 MiB`) → `59.46 s` (4T, `513.6 MiB`) → `43.29 s` (8T, `3.31×`, `577.2 MiB`)** — **`5.68×` faster** and **`3.84×` less RAM on 8 threads** than single-threaded C++ `leanchecker` (`245.74 s`, `2,214.4 MiB`, **`-48.9%` 8T RSS** vs pre-polish `1,130 MiB`)!
  - **Live Apple A10 ARM64 (2016 2-core 2 GiB iPhone 7, `366.5 KiB` static ELF, zero-copy 2T work-stealing):**
    - `Init.Prelude`: **`0.284 s` (1T, `8.0 MiB`) → `0.167 s` (2T, `1.70×`, `13.0 MiB`)** — **`4.08×` faster** than x86-64 desktop C++ `leanchecker`!
    - Full `Init` (`64,041` decls): **`125.90 s` (2T, `390.5 MiB` RSS)** — **`-20.6%` time & `-39.8%` RSS** vs pre-polish (`158.5 s`, `648.3 MiB`), matching desktop C++ `leanchecker` (`121.72 s`) at `1.46×` less RAM!
    - Full `Std` (`62,369` decls): **`121.35 s` (2T, `486.0 MiB` RSS)** — **`1.18×` faster and `1.84×` less RAM on a 2016 iPhone 7** than x86-64 desktop C++ `leanchecker` (`142.63 s`, `895.1 MiB`)!
    - Full `LambekCheck` (`38,417` decls, `--policy propext`): **`107.92 s` (2T, `511.6 MiB` RSS)** — **`-43.0%` time & `-36.5%` RSS** vs pre-polish (`189.3 s`, `805.6 MiB`), **`2.28×` faster and `4.33×` less RAM on a 2016 iPhone 7** than x86-64 desktop C++ `leanchecker` (`245.74 s`, `2.16 GiB`)!
- **Constructive `P0` RawMachine WP Calculus (`LambekProof/`, `1,216` LOC):** All **390/390** constants (`320` public + `70` private) audit strictly `⊆ {propext}` (`0` forbidden), composing end-to-end with `SeedX86Proof`.
- **Anthropic Rattle `x86-run` Tier-1 Differential Oracle (`X86-T1`, zero core import):** **42/42 PASS** (`seed_m1=12`, `llvm_m1=12`, `llvm_m2=9`, `lambek_zip=9`).

| Audit Gate | Result |
|---|---|
| **`LambekKernel/` (12 pure-Lean `Init`-only modules)** | **7,607 LOC**, `0` warnings, `0 import Lean` / `0 @[extern]` / `0 sorry` / `0 admit` / `0 axiom` / `0 partial` / `0 unsafe` / `0 _private` |
| **`LambekKexp/` (Lean 4.36 `.kexp v1` host exporter)** | **565 LOC** across 3 modules (`lambek_kexp`), exports `Init.Prelude`, `Init`, `Std`, and `LambekCheck` with `forward_refs=0` and FNV-1a-64 `--self-check` |
| **`LambekExtract v2` + Ring-0 `LambekSpec.verifyProg`** | **PASS before & after `Passes.optProg`**; zero-copy 3-`RoBytes` + `SharedCounter` (`promoteAtomic` / `atomicRmw .add .w64 .relaxed` / `demoteAtomic` + 0-insn `splitCap`/`joinCap`, zero `LambekSpec` changes) |
| **Freestanding Static ELFs (`--static -nostdlib`)** | x86-64: **`693,168 B`** stripped (`676.9 KiB`, `text=688,620`, `data=0`, `bss=0`, `lock xadd`) · Apple A10 ARM64: **`375,344 B`** stripped (`366.5 KiB`, `text=374,770`, `data=0`, `bss=0`, 64 KiB aligned, `4` `ldxr`/`stxr`, `0` LSE / `0 __atomic_*`) · `leanc -O3`: `5,506,312 B` stripped (`5.25 MiB` + dynamic `libleanshared.so`) |
| **Conformance & Adversarial Rejections (`test_kernel.py --hw`)** | **100% PASS** on x86-64 (`lambek-kernel` & `leanc`) and live Apple A10 ARM64 (`lambek-kernel`): `3/3` positive + allow-all control accepted, **`13/13` adversarial negatives rejected** on both raw and 8T |
| **Anthropic Rattle `x86-run` Oracle (`test_x86_model.py --require`)** | **42/42 PASS** (`seed_m1=12`, `llvm_m1=12`, `llvm_m2=9`, `lambek_zip=9`; v4.33.1, zero core import) |
| **`LambekExtract` Regression Suite (`test_extract.py`)** | **100% PASS** (`13` rejection diagnostics, 0-alloc `clear`/`truncate`, 4T distinct & aliased `Par.forkJoin2Work` on x86-64 & AArch64 QEMU, `18` `ConcMachine` runs with `0` live heap blocks) |
| **Constructive Core Gate (`check_constructive.py --strict`)** | **72 modules / 38,982 declarations** (`28,381` public, `10,601` private) strictly `⊆ {propext}` |
| **Constructive `P0` WP Gate (`LambekProof`)** | **1,216 LOC**, `0` warnings, **390/390 declarations** (`320` public, `70` private, `254` using `propext`, `0` forbidden) strictly `⊆ {propext}` |
| **Stage-0 Non-Bloat Gate (`stage0_extract_check.sh --m1`)** | **Exact 0-byte delta**: `2,786` functions, `80,913,180` bytes, byte-for-byte ELF64 parity across all 12 Stage-0 examples |

## 2. Canonical `.kexp v1` Exports (`lambek_kexp --self-check`)

| Module | Axiom Policy | Decls | Names | Levels | Exprs | `.kexp` Size | FNV-1a-64 `sliceHash` | Forward Refs |
|---|---|---:|---:|---:|---:|---:|---|---:|
| `Init.Prelude` | `0` (`std`) | 1,998 | — | — | — | `1,655,768 B` (`1.58 MiB`) | `0x02ca72d8964da030` | `0` |
| `Init` | `0` (`std`) | 64,041 | 345,139 | 581 | 6,380,978 | `162,731,144 B` (`155.2 MiB`) | `0x602d3285f0d90225` | `0` |
| `Std` | `0` (`std`) | 62,369 | 414,175 | 701 | 5,713,717 | `148,243,832 B` (`141.4 MiB`) | `0x94c3418064489f49` | `0` |
| `LambekCheck` | `1` (`propext`) | 38,417 | 788,584 | 161 | 12,301,918 | `310,957,400 B` (`296.6 MiB`) | `0xfcb9ca0ce55dfde5` | `0` |

*Note on `LambekCheck` declaration counts:* `check_constructive.py` audits `38,982` individual Lean environment constants across 72 modules, while `.kexp v1` exports `38,417` source-level declaration records (`Inductive` blocks bundle types/constructors/recursors as raw declarations so `LambekKernel` independently validates strict positivity and synthesizes all recursor/projection/eta/K rules without trusting `.olean` metadata).

## 3. Binary Sizes & Static Linkage Audit (`7b2c813`)

| Binary | Target | Unstripped | Stripped | `.text` | `.data` | `.bss` | Atomics / Linkage |
|---|---|---:|---:|---:|---:|---:|---|
| `lambek-kernel-aarch64` | ARMv8.0-A (64 KiB align) | `383,416 B` | **`375,344 B` (`366.5 KiB`)** | `374,770 B` | `0 B` | `0 B` | `4` `ldxr`/`stxr`, `0` LSE, `not a dynamic executable` |
| `lambek-kernel-x86_64` | x86-64 (`-mcx16`) | `701,072 B` | **`693,168 B` (`676.9 KiB`)** | `688,620 B` | `0 B` | `0 B` | `1` `lock xadd`, `not a dynamic executable` |
| `lambek-kernel-leanc` | x86-64 (`leanc -O3`) | `7,340,368 B` | `5,506,312 B` (`5.25 MiB`) | `5,365,522 B` | `137,776 B` | `111,256 B` | dynamic (`libleanshared.so` + libc/C++ rt) |

## 4. Conformance & Adversarial Negative Matrix (`test_kernel.py --hw`)

All three checkers (`x86-64 lambek-kernel`, `x86-64 leanc`, `Apple A10 ARM64 lambek-kernel`) passed on both raw stdin (1T) and `LKRN` 8T parallel framing across all 17 fixtures:
- **3/3 Positive fixtures accepted:** `id_prop`, `nat_induct`, `quot_valid`.
- **1/1 Policy control accepted:** `axiom_allow_all` (`policyFlags = 2`).
- **13/13 Adversarial negatives rejected:** `bad_magic`, `bad_hash`, `truncated`, `forward_ref_cycle`, `self_cycle`, `bad_level_param`, `has_mvar`, `has_fvar`, `loose_bvar`, `ill_typed_defeq`, `non_positive_inductive`, `bogus_quot_no_eq`, `unauthorized_axiom_propext`.
- **Edge cases:** `0` and `1` base expressions with `0` declarations across `1/2/4/8T` × 2 iterations (**PASS**).

## 5. Host Linux x86-64 Benchmarks (Default 8 MiB Stack, `7b2c813`)

Measured on Intel Core i7-9750H (6C/12T; `Init.Prelude`: `test_kernel.py` median of 3 measured runs after warmup; `Init`, `Std`, `LambekCheck`: measured standalone runs; C++ `leanchecker --fresh` replays `.olean` modules directly).

### `Init.Prelude` (`1,998` decls, `--policy std`)

| Checker | Threads | Check Time (s) | Throughput (decls/s) | Peak RSS | Scaling | vs `leanc -O3` | vs C++ `leanchecker` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`lambek-kernel` (0-RC ELF)** | 1T | **0.317 s** | 6,312 | **9,232 KiB** (`9.0 MiB`) | `1.00×` | **`15.16×`** | **`2.15×`** |
| **`lambek-kernel` (0-RC ELF)** | 2T | **0.191 s** | 10,445 | 14,352 KiB (`14.0 MiB`) | `1.65×` | **`25.31×`** | **`3.56×`** |
| **`lambek-kernel` (0-RC ELF)** | 4T | **0.119 s** | 16,819 | 24,592 KiB (`24.0 MiB`) | `2.66×` | **`41.07×`** | **`5.74×`** |
| **`lambek-kernel` (0-RC ELF)** | 8T | **0.098 s** | **20,477** | 44,816 KiB (`43.8 MiB`) | **`3.24×`** | **`51.88×`** | **`6.98×`** |
| `leanc -O3` (identical Lean source) | 1T / 8T | 4.799 s / 5.062 s | 416 / 395 | 58,052 KiB (`56.7 MiB`) | `0.95×` | `1.00×` | `0.14×` |
| C++ `leanchecker --fresh` (.olean) | — | 0.681 s | — | 115,832 KiB (`113.1 MiB`) | — | — | `1.00×` |

### Full `Init` (`64,041` decls), `Std` (`62,369` decls) & `LambekCheck` (`38,417` decls, `--policy propext`)

| Module | Checker | Threads | Check Time (s) | Throughput (decls/s) | Peak RSS | Scaling | vs C++ `leanchecker` |
|---|---|---:|---:|---:|---:|---:|---:|
| **`Init`** | **`lambek-kernel` (0-RC ELF)** | 1T | 191.277 s | 334.8 | **363,952 KiB** (`355.4 MiB`) | `1.00×` | `0.64×` |
| **`Init`** | **`lambek-kernel` (0-RC ELF)** | 4T | **66.709 s** | 960.0 | **402,672 KiB** (`393.2 MiB`) | `2.87×` | **`1.82×`** |
| **`Init`** | **`lambek-kernel` (0-RC ELF)** | 8T | **41.480 s** | **1,543.9** | **470,488 KiB** (`459.5 MiB`) | **`4.61×`** | **`2.93×`** |
| **`Init`** | `leanc -O3` (identical Lean) | 1T | `> 600 s` (timeout) | `< 107` | 840,140 KiB (at kill) | — | `< 0.20×` |
| **`Init`** | C++ `leanchecker --fresh` | — | 121.723 s | — | 585,188 KiB (`571.5 MiB`) | — | `1.00×` |
| **`Std`** | **`lambek-kernel` (0-RC ELF)** | 1T | **139.278 s** | 447.8 | **478,972 KiB** (`467.7 MiB`) | `1.00×` | **`1.02×`** |
| **`Std`** | **`lambek-kernel` (0-RC ELF)** | 4T | **51.996 s** | 1,199.5 | **480,352 KiB** (`469.1 MiB`) | `2.68×` | **`2.74×`** |
| **`Std`** | **`lambek-kernel` (0-RC ELF)** | 8T | **41.780 s** | **1,492.8** | **479,564 KiB** (`468.3 MiB`) | **`3.33×`** | **`3.41×`** |
| **`Std`** | C++ `leanchecker --fresh` | — | 142.63 s | — | 916,582 KiB (`895.1 MiB`) | — | `1.00×` |
| **`LambekCheck`** | **`lambek-kernel` (0-RC ELF)** | 1T | **143.464 s** | 267.8 | **524,116 KiB** (`511.8 MiB`) | `1.00×` | **`1.71×`** |
| **`LambekCheck`** | **`lambek-kernel` (0-RC ELF)** | 4T | **59.464 s** | 646.1 | **525,972 KiB** (`513.6 MiB`) | `2.41×` | **`4.13×`** |
| **`LambekCheck`** | **`lambek-kernel` (0-RC ELF)** | 8T | **43.292 s** | **887.4** | **591,076 KiB** (`577.2 MiB`) | **`3.31×`** | **`5.68×`** |
| **`LambekCheck`** | `leanc -O3` (identical Lean) | 1T | `> 600 s` (timeout) | `< 64` | 732,856 KiB (at kill) | — | `< 0.41×` |
| **`LambekCheck`** | C++ `leanchecker --fresh` | — | 245.737 s | — | 2,267,504 KiB (`2,214.4 MiB`) | — | `1.00×` |

## 6. Live Apple A10 ARM64 Silicon Benchmarks (iPhone 7, 2 Cores, 1,958 MiB RAM, `366.5 KiB` Static ELF)

Executed live via `orchard` on a 2016 iPhone 7 running Linux `7.3.0-rc1-orchard-apple-16k` (`16 KiB` pages, `1,159 MiB` available RAM, `2` physical Hurricane cores). `Init.Prelude` was measured via `tests/test_kernel.py --hw`; `Init`, `Std`, and `LambekCheck` ran single-pass 2T zero-copy verification streamed from NVMe `/var/tmp`.

| Module | Decls | Policy | Threads | Check Time (s) | Throughput (decls/s) | Peak RSS | vs Pre-Polish A10 2T | vs x86-64 Desktop C++ `leanchecker` |
|---|---:|---|---:|---:|---:|---:|---|---|
| **`Init.Prelude`** | 1,998 | `std` | 1T | **0.284 s** | 7,044 | **8,224 KiB** (`8.0 MiB`) | `−2.2%` time, `−6.2%` RSS | **`2.40×` faster**, **`14.1×` less RAM** |
| **`Init.Prelude`** | 1,998 | `std` | 2T | **0.167 s** | **11,987** | **13,344 KiB** (`13.0 MiB`) | `−6.3%` time, `−15.8%` RSS (`1.70×` 2T) | **`4.08×` faster**, **`8.7×` less RAM** |
| **`Init`** | 64,041 | `std` | 2T | **125.904 s** | **508.7** | **399,888 KiB** (`390.5 MiB`) | **`−20.6%` time, `−39.8%` RSS** | `0.97×` speed, **`1.46×` less RAM** |
| **`Std`** | 62,369 | `std` | 2T | **121.346 s** | **514.0** | **497,648 KiB** (`486.0 MiB`) | *(newly verified!)* | **`1.18×` faster**, **`1.84×` less RAM** |
| **`LambekCheck`** | 38,417 | `propext` | 2T | **107.916 s** | **356.0** | **523,920 KiB** (`511.6 MiB`) | **`−43.0%` time, `−36.5%` RSS** | **`2.28×` faster**, **`4.33×` less RAM** |

## 7. Key Structural Dissolutions Across Pass A, Pass B & G3 Polish (`G3P-1..G3P-5`)

1. **Pass A (`551a7a1`) — Stack-Frame Collapse & Iterative DAG Walks:** Thin `EnvView`, single-slab `LocalArena`, iterative heap-stack `ExprWalk.visit`/`ExprEq.equal`/`TypeChecker.substExpr`, and tail lazy-delta loop cut `TypeChecker.isDefEq`'s x86-64 stack frame **8.1×** (`34,376 B → 4,264 B`), enabling 100% default-8-MiB-stack execution across all modules.
2. **Pass B (`a1bd947`) — Zero-Copy Base + Delta `EnvView`:** Exact-size `LinBuf` `baseHdrs` + 3-field `(ro, baseExprs, baseHdrs)` `EnvView` eliminated ~100 GiB of repeated Phase-1 snapshot copies.
3. **`G3P-1` (`8119758`) + `G3P-4` (`7b2c813`) — Zero-Copy 3-`RoBytes` + Lock-Free Atomic Work-Stealing:** Lowered `SharedCounter` (`promoteAtomic` / `atomicRmw .add .w64 .relaxed` / `demoteAtomic`) and alias-aware 3-`RoBytes` `Par.forkJoin2Work` (`splitCap`/`joinCap`, zero `LambekSpec` edits), unifying `1/2/4/8T` on zero-copy Base+Delta with chunk-8 dynamic work-stealing. Cut 8T worker finish spread from **`10.16 s → 0.016 s`**, cut 8T Peak RSS by **`48.9%–64.7%`**, and cut Apple A10 2T `LambekCheck` time by **`−43.0%`** (`189.3 → 107.9 s`) and RSS by **`−36.5%`** (`805.6 → 511.6 MiB`).
4. **`G3P-2` (`da53bbd`) — Shrink-on-Reset, `Quot` Split & `TypeChecker` Hygiene:** Shrink-on-reset across all 5 growable worker vectors (`16 MiB` exprs / `4 MiB` aux retain cuts `LambekCheck` alloc/free churn `−64.3%`), narrowed `Quot.lean` threading dropped `addQuot`'s stack frame **`−78.0%`** (`25,864 B → 5,688 B`), and explicit fuel witnesses cut `TypeChecker.lean` `maxHeartbeats` **`−75%`** (`16M → 4M`) with byte-identical LLVM IR.
5. **`G3P-4` (`7b2c813`) — Lean 4.36 Projection & Structural-Cache Parity (`Std` Root-Cause Fix):** Aligning `unfoldPair` (`try_unfold_proj_app`), `deltaStep` failure-cache isolation, shared `lazyDeltaProjReduction`, and structural-hash + `exprEqStruct` normalization caching dissolved a `131×` intra-declaration explosion on `Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go._unary.eq_def` (`decl=50768`: `33.5M → 256,178` local exprs) and `decl=51539` (`374,251` exprs), bringing full `Std` (`62,369` decls) down from `> 3 GiB` to **`468 MiB`** at 8T (`41.78 s`, **`3.41×` faster than C++**).
6. **`G3P-3` (`eae1ec0` + `76b6f30`) — File-Backed `--hw` Harness:** Replaced input `memfd` in `test_kernel.py` with unlinked regular files on `--remote-dir /var/tmp` + `--timeout` + `ELAN_TOOLCHAIN` propagation.
