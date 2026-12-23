# Self-Hosting Fixed Point, Multi-Host DDC & Verification Gate Report

> **Date:** 2026-12-23 · **Branch:** `fix/wasm-par-compile-gates` (based on `2b3d569`)
> **Compiler input:** `lambekc.lirb` extracted from `LambekOracles.SelfHost.runMain` via `lambek_extract --arena` (`15,523,008 B`, `5,993` functions, `0` statics, `solo=true`, Ring-0 `Verify.verifyProg` PASS, `568 MiB` peak RSS; SHA-256 `0df22ba8204af89dff30637a7743cadeedb7e85801e4eb3594d1fd148ed233db`).
> **32-bit embedded self-hosting (`ARMv6KZ` Raspberry Pi Zero W):** see [rpi0_report.md](rpi0_report.md) (`143.0 MiB` peak RSS, `0` swap, bit-identical across 3 hosts).

---

## 1. Cross-Architecture Self-Hosting Fixed Point (`flags=3`, Full `--opt` + Symtab)

All compiler hosts — including 32-bit `Wasmtime` with the coalescing boundary-tag allocator in `EmitWasm` — produce **bit-for-bit SHA-256 identical** target binaries from the same `lambekc.lirb` (`tests/test_selfhost.py --full`, `no_turbo=1` 2.6 GHz local host):

| Compiler Host | Host Arch | Target `x86_64` (`5,064,104 B`, `4.83 MiB`) | Target `aarch64` (`3,585,448 B`, `3.42 MiB`) | Target `arm64-darwin` `.o` (`4,537,552 B`, `4.33 MiB`) |
|---|---|---|---|---|
| `leanc` `lambek_native` (`-j 4`) | Linux `x86_64` | `152.8 s` / `738.0 MiB` — **PASS** | `165.1 s` / `728.0 MiB` — **PASS** | `234.9 s` / `827 MiB` — **PASS** *(pre-worktree `eb665e3`)* |
| Self-hosted `stage0 → stage1` | Linux `x86_64` | `220.8 s` / `505.0 MiB` — **PASS** | — | — |
| Self-hosted `stage1 → stage2` | Linux `x86_64` | `325.6 s` / `505.0 MiB` — **PASS** | `725.0 s` / `504.9 MiB` — **PASS** | — |
| `EmitLLVM` + `clang -O3` | Linux `x86_64` | `188.5 s` / `507.7 MiB` — **PASS** | `229.2 s` / `507.8 MiB` — **PASS** | — |
| **`Wasmtime` (`lambekc.wasm`)** | **`wasm32-wasi`** | **`1,489.8 s` / `538.4 MiB` — PASS** | **`2,004.9 s` / `543.3 MiB` — PASS** | — |
| **Live Apple M5 Pro `lambekc0 → stage1.o`** | **macOS `arm64`** | — | — | **`104.5 s` / `504.7 MiB` — PASS** *(pre-worktree `eb665e3`)* |

- **Exact `x86_64` SHA-256 (all 5 Linux/Wasm hosts identical):** `6c4a90c28f8f33ce5471b102891744ffbaee68a5e73589e9f847f71c268c781b`
- **Exact `aarch64` SHA-256 (all 4 hosts identical):** `26e31f47b6a0cc8c5b37f172cc8e719205eac19e0aac9ec75066fd1d05fce8ea`
- **Exact `arm64-darwin` `.o` SHA-256 (Linux `x86_64` host == live Apple M5 Pro `arm64`):** `fcfbd44b1890b27e8bd29248850c41280aee1b2034686120bd37e57d99418062`

### Self-Hosted `lambekc` Compiling `LambekZip` & `LambekKernel` (`flags=3`)

| Host | Input → Target | Output Size | Wall / Peak RSS | SHA-256 Match vs `leanc` |
|---|---|---:|---:|:---:|
| Linux `x86_64` `lambekc0` / `stage2` | `LambekZip` → `x86_64` | `394,904 B` | `48.5 s` / `85.1 MiB` | **PASS** (`b52f88b8...`) |
| Linux `x86_64` `lambekc0` / `stage2` | `LambekZip` → `aarch64` | `304,792 B` | `57.7 s` / `85.1 MiB` | **PASS** (`8461b07f...`) |
| `Wasmtime` (`lambekc.wasm`) | `LambekZip` → `x86_64` | `394,904 B` | `59.0 s` / **`122.9 MiB`** *(was `329.8 MiB`)* | **PASS** (`b52f88b8...`) |
| `Wasmtime` (`lambekc.wasm`) | `LambekZip` → `aarch64` | `304,792 B` | `44.9 s` / **`123.1 MiB`** *(was `330.8 MiB`)* | **PASS** (`8461b07f...`) |
| Linux `x86_64` `stage2` | `LambekKernel` → `x86_64` | `4,421,928 B` | `677.4 s` / `761.4 MiB` | **PASS** (`8e62cf66...`) |
| Linux `x86_64` `stage2` | `LambekKernel` → `aarch64` | `2,337,064 B` | `930.2 s` / `760.4 MiB` | **PASS** (`ad0ee7e6...`) |
| **Apple M5 Pro `lambekc0`** | `LambekZip` → **`arm64-darwin`** | `256,128 B` (`.o`) | **`11.2 s` / `84.7 MiB`** | **PASS** (`1b201749...`) |

All 12 M1 fixtures passed bit-for-bit across `x64`, `qemu-aarch64-static`, and `wasmtime` for both targets and both optimization modes (`flags=2` and `flags=3`), plus indexed LIRB reconstruction across 13 programs (`9.9 s`).

---

## 2. Host Parallel Compiler Scaling (`ParCompile`, `tests/test_par_compile.py`)

`ParCompile` parallelizes all 7 Ring-0-validated mid-end passes (`frame` ×2, `inlineLeaf`, `rotate`, `unfold`, `local`, `memory`, `algebra`) with LPT-balanced `waveWeighted`, threads `(Verify.Env, ProgTypes)` across stages, avoids `lean_mark_mt` AST poisoning on serial builds, and hoists all whole-program scans (`AlgOpt.Replay.cleanEntries`, `Verify.index`, etc.) outside worker lambdas (verified in generated `ParCompile.c` and `objdump -d`). All 53 + 9 parity checks match `-j 1` and `SelfHost` bit-for-bit (`LEAN_NUM_THREADS=1`, 6C/12T host at `no_turbo=1` 2.6 GHz):

| Workload (`x86_64`) | `-j 1` Wall / RSS | `-j 4` Wall / RSS (Speedup) | `-j 8` Wall / RSS (Speedup) | SHA-256 Parity |
|---|---:|---:|---:|:---:|
| `LambekZip` `--opt` | `29.66 s` / `110 MiB` | `15.16 s` / `120 MiB` (`1.96×`) | `10.63 s` / `122 MiB` (**`2.79×`**) | **PASS** |
| `LambekKernel` `--opt` | `219.68 s` / `322 MiB` | `86.16 s` / `360 MiB` (`2.55×`) | `60.31 s` / `369 MiB` (**`3.64×`**) | **PASS** |
| `lambekc` (`5,993` funcs) `--opt` | `259.55 s` / `711 MiB` | `143.91 s` / `742 MiB` (`1.80×`) | `106.68 s` / `738 MiB` (**`2.43×`**) | **PASS** |
| `lambekc` (`5,993` funcs) `--no-opt` | `42.44 s` / `571 MiB` | `14.53 s` / `595 MiB` (`2.92×`) | `11.73 s` / `599 MiB` (**`3.62×`**) | **PASS** |

---

## 3. Canonical Wire Format & 4-Gate DDC (`tests/test_g5_ddc.py`)

| Gate | Status | Evidence |
|---|---|---|
| **1. Seed ELF64 Parity** | **PASS** | `24/24` M1 binaries (`12` x86-64 + `12` AArch64 QEMU) executed with exact exit code & stdout |
| **2. Canonical `.lirt` ↔ `.lirb` Wire** | **PASS** | `LambekZip`: `3,348,089 → 711,436 B` (`4.71×`); `LambekKernel`: `15,192,491 → 4,583,767 B` (`3.31×`); `4/4` byte-identical native ELFs from `.lirt` vs `.lirb` |
| **3. Multi-Backend Parity** | **PASS** | `12/12 × 5` M1 executions identical; `LambekZip` `9/9` identical streams + `324/324` cross-decodes across `native`/`llvm`/`wasm`/`leanc`; `LambekKernel` 1T/2T direct `.olean` `Init.Prelude` identical (`std` rc=0, `1,998` decls; `none` rc=1) |
| **4. Zero Legacy Dependencies** | **PASS** | `0` legacy dependencies across `1,067` checked source, manifest, and runtime files (`Stage-0` / `.lir` retired) |

---

## 4. TCB & End-to-End Verification Gate Summary (`2026-12-23`)

| Suite / Audit | Status | Measured Result |
|---|---|---|
| `tools/check_constructive.py --strict` + `LambekCheck` | **PASS** | `146` modules, `65,632` declarations (`50,505` public, `15,127` private, `9,541` LCNF `.base` bodies) within `{propext, Classical.choice, Quot.sound}`; computable & `Quot`-free; `0` warnings |
| `lake build LambekX86Check` | **PASS** | `18,778` declarations, `1,452` `Quot`-free LCNF `.base` bodies (`2,974` Lake jobs), proving `lambek_native_elf_correct` for Solo scalar x86-64 Linux ELFs against `x86-model` |
| `tools/LeanOverview/spec_sync.py --check-scaffold` | **PASS** | `1,274` interface signatures matched in [SPEC-LAMBEK-IR.md](../SPEC-LAMBEK-IR.md) (`0` drift) |
| `tests/test_m1_e2e.py` | **PASS** | `12` accepted, `35` rejected, `0` leaks |
| `tests/test_aarch64.py` | **PASS** | M1 `12/12`, M2 `9/9`, M2-HW `4/4`, `0` unknown insns, `0` LSE, `0`-barrier `RegDep` |
| `tests/test_wasm_v2.py` | **PASS** | M1 opt & no-opt, 7 Wasm32 coalescing-allocator stress tests (`reuse` `2 MiB`, `growth` `128 MiB`, `merge-split`, `align64/4096/65536`, `failures`), 1M-iter `return_call` on 32 KiB stack, `LambekZip` raw/zlib/gzip parity |
| `tests/test_forest_chase.py --runs 5` | **PASS** | `ForestChaseCert` constructive (`6,744` decls), `6/6` tamper rejections, all 24 ELFs (Lean 4 `+104.9% / +132.7%`, Isabelle/HOL `+104.4% / +107.5%`, `.lbk` `+7.9% / +8.7%`) |
| `tests/test_par_compile.py` | **PASS** | `53/53` SHA-256 parity across `-j 1/2/4/8` and `SelfHost`; positive scaling on Zip, Kernel, and `lambekc` |
| `tests/test_selfhost.py --full` | **PASS** | Full 5-host fixed point (`leanc`, `stage0`, `stage1`, `LLVM -O3`, `Wasmtime`) + `stage2` `LambekZip` & `LambekKernel` parity |
| `tests/test_lake_plugin.py` | **PASS** | External Lake project `--file`/`--module`/`--save-lirb`, 1/2/4/8T kernel audit, diagnostics |
| `tests/test_llvm_rt.py` | **PASS** | x86-64 + QEMU AArch64 (`max` & `cortex-a53`), `0` unknown insns, `0` LSE, `0` dynamic deps |
| `tests/test_extract.py` | **PASS** | `18` codec round-trips & `ConcMachine` runs, `0` live heap blocks |
| `tests/test_x86_model.py --require` | **PASS** | `42/42` (`seed_m1=12`, `llvm_m1=12`, `llvm_m2=9`, `lambek_zip=9`) |
| `tests/test_stop2_elf_cert.py` | **PASS** | Stop-2 certified ELF Linux == `x86-run` == Solo parity + `6/6` negative classes (`850.5 s`) |
| `tests/test_pstt_checker.py` | **PASS** | Gate G-L3: `55` positive, `79` negative, `0` failed |
| `tests/test_lbk_self_cert.py` | **PASS** | Gate G-L4 / G-P2 PASS |
| Cloud Apple M5 Pro (`arm64-darwin`) | **PASS** | `25/25` M1/M2/M2-HW fixtures (`mp_dep_hw` `2000/2000`, `sb_seqcst_hw` `0`), `LambekZip`, `SelfHost` fixed point, `18/18` `LambekKernel` 1/4/8T `Init.Prelude`/`Init`/`Std` |
