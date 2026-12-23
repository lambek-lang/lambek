# Self-Hosting Fixed Point, Multi-Host DDC & Verification Gate Report

> **Date:** 2026-12-22 · **HEAD:** `eb665e352a`
> **Compiler input:** `lambekc.lirb` extracted from `LambekOracles.SelfHost.runMain` via `lambek_extract --arena` (`15,513,419 B`, `5,993` functions, `0` statics, `solo=true`, Ring-0 `Verify.verifyProg` PASS in `1.94 s`, `568 MiB` peak RSS; SHA-256 `123b99aa161d8b6cf1e503cfe3326b0a715b7d843db8155141142e531399e2cc`).
> **32-bit embedded self-hosting (`ARMv6KZ` Raspberry Pi Zero W):** see [rpi0_report.md](rpi0_report.md) (`143.0 MiB` peak RSS, `0` swap, bit-identical across 3 hosts).

---

## 1. Cross-Architecture Self-Hosting Fixed Point (`flags=3`, Full `--opt` + Symtab)

All compiler hosts produce **bit-for-bit SHA-256 identical** target binaries from the same `lambekc.lirb`:

| Compiler Host | Host Arch | Target `x86_64` (`5,064,104 B`, `4.83 MiB`) | Target `aarch64` (`3,585,448 B`, `3.42 MiB`) | Target `arm64-darwin` `.o` (`4,537,552 B`, `4.33 MiB`) |
|---|---|---|---|---|
| `leanc` `lambek_native` (`-j 4`) | Linux `x86_64` | `200.1 s` / `784 MiB` — **PASS** | `193.5 s` / `758 MiB` — **PASS** | `234.9 s` / `827 MiB` — **PASS** |
| Self-hosted `stage0 → stage1` | Linux `x86_64` | `337.9 s` / `505.1 MiB` — **PASS** | — | — |
| Self-hosted `stage1 → stage2` | Linux `x86_64` | `226.5 s` / `505.1 MiB` — **PASS** | `332.6 s` / `505.2 MiB` — **PASS** | — |
| `EmitLLVM` + `clang -O3` | Linux `x86_64` | `103.5 s` / `507.7 MiB` — **PASS** | — | — |
| **Live Apple M5 Pro `lambekc0 → stage1.o`** | **macOS `arm64`** | — | — | **`104.5 s` / `504.7 MiB` — PASS** |

- **Exact `x86_64` SHA-256 (all 4 hosts identical):** `b12c6732e7b6d30f655e8f34218591e6f51ebdab65e326986bcfbdd4409c2144`
- **Exact `aarch64` SHA-256 (`leanc` == `stage1`):** `b8ef709b1943802e6d9bf148b9a07a21af9720f5bfbed892c6d08e22f1057a7e`
- **Exact `arm64-darwin` `.o` SHA-256 (Linux `x86_64` host == live Apple M5 Pro `arm64`):** `fcfbd44b1890b27e8bd29248850c41280aee1b2034686120bd37e57d99418062`

### Self-Hosted `lambekc` Compiling `LambekZip` (`711,294 B` `.lirb`, `flags=3`)

| Host | Target | Output Size | Wall / Peak RSS | SHA-256 Match vs `leanc` |
|---|---|---:|---:|:---:|
| Linux `x86_64` `lambekc0` | `x86_64` | `394,904 B` | `43.2 s` / `85.2 MiB` | **PASS** (`47e5d10b...`) |
| Linux `x86_64` `lambekc0` | `aarch64` | `304,792 B` | `45.5 s` / `85.3 MiB` | **PASS** (`d904b3f2...`) |
| `Wasmtime` (`lambekc.wasm`, `6.23 MiB`) | `x86_64` | `394,904 B` | `60.2 s` / `329.8 MiB` | **PASS** (`47e5d10b...`) |
| `Wasmtime` (`lambekc.wasm`, `6.23 MiB`) | `aarch64` | `304,792 B` | `74.6 s` / `330.8 MiB` | **PASS** (`d904b3f2...`) |
| **Apple M5 Pro `lambekc0`** | **`arm64-darwin`** | `256,128 B` (`.o`) | **`11.2 s` / `84.7 MiB`** | **PASS** (`1b201749...`) |

All 12 M1 fixtures passed bit-for-bit across `x64`, `qemu-aarch64-static`, and `wasmtime` for both targets and both optimization modes (`flags=2` and `flags=3`), plus indexed LIRB reconstruction across 13 programs (`12.4 s`).

---

## 2. Canonical Wire Format & 4-Gate DDC (`tests/test_g5_ddc.py`)

| Gate | Status | Evidence |
|---|---|---|
| **1. Seed ELF64 Parity** | **PASS** | `24/24` M1 binaries (`12` x86-64 + `12` AArch64 QEMU) executed with exact exit code & stdout |
| **2. Canonical `.lirt` ↔ `.lirb` Wire** | **PASS** | `LambekZip`: `3,346,919 → 711,294 B` (`4.71×`); `LambekKernel`: `15,206,737 → 4,588,575 B` (`3.31×`); `4/4` byte-identical native ELFs from `.lirt` vs `.lirb` |
| **3. Multi-Backend Parity** | **PASS** | `12/12 × 5` M1 executions identical; `LambekZip` `9/9` identical streams + `324/324` cross-decodes across `native`/`llvm`/`wasm`/`leanc`; `LambekKernel` 1T/2T direct `.olean` `Init.Prelude` identical (`std` rc=0, `1,998` decls; `none` rc=1) |
| **4. Zero Legacy Dependencies** | **PASS** | `0` legacy dependencies across `1,062` checked source, manifest, and runtime files (`Stage-0` / `.lir` retired) |

---

## 3. TCB & End-to-End Verification Gate Summary (`2026-12-22`)

| Suite / Audit | Status | Measured Result |
|---|---|---|
| `tools/check_constructive.py --strict` + `LambekCheck` | **PASS** | `146` modules, `65,592` declarations (`50,498` public, `15,094` private, `9,511` LCNF `.base` bodies) within `{propext, Classical.choice, Quot.sound}`; computable & `Quot`-free; `0` warnings |
| `lake build LambekX86Check` | **PASS** | `18,778` declarations, `1,452` `Quot`-free LCNF `.base` bodies (`2,974` Lake jobs), proving `lambek_native_elf_correct` for Solo scalar x86-64 Linux ELFs against `x86-model` |
| `tools/LeanOverview/spec_sync.py --check-scaffold` | **PASS** | `1,274` interface signatures matched in [SPEC-LAMBEK-IR.md](../SPEC-LAMBEK-IR.md) (`0` drift) |
| `tests/test_m1_e2e.py` | **PASS** | `12` accepted, `35` rejected, `0` leaks |
| `tests/test_aarch64.py` | **PASS** | M1 `12/12`, M2 `9/9`, M2-HW `4/4`, `0` unknown insns, `0` LSE, `0`-barrier `RegDep` |
| `tests/test_wasm_v2.py` | **PASS** | M1 opt & no-opt, 1M-iter `return_call` on 32 KiB stack, `LambekZip` raw/zlib/gzip parity |
| `tests/test_lake_plugin.py` | **PASS** | External Lake project `--file`/`--module`/`--save-lirb`, 1/2/4/8T kernel audit, diagnostics |
| `tests/test_llvm_rt.py` | **PASS** | x86-64 + QEMU AArch64 (`max` & `cortex-a53`), `0` unknown insns, `0` LSE, `0` dynamic deps |
| `tests/test_extract.py` | **PASS** | `18` codec round-trips & `ConcMachine` runs, `0` live heap blocks |
| `tests/test_x86_model.py --require` | **PASS** | `42/42` (`seed_m1=12`, `llvm_m1=12`, `llvm_m2=9`, `lambek_zip=9`) |
| `tests/test_stop2_elf_cert.py` | **PASS** | Stop-2 certified ELF Linux == `x86-run` == Solo parity + `6/6` negative classes (`850.5 s`) |
| `tests/test_pstt_checker.py` | **PASS** | Gate G-L3: `55` positive, `79` negative, `0` failed |
| `tests/test_lbk_self_cert.py` | **PASS** | Gate G-L4 / G-P2 PASS |
| Cloud Apple M5 Pro (`arm64-darwin`) | **PASS** | `25/25` M1/M2/M2-HW fixtures (`mp_dep_hw` `2000/2000`, `sb_seqcst_hw` `0`), `LambekZip`, `SelfHost` fixed point |

---

## 4. Known Regressions & Open Issues (`2026-12-22`)

1. **32-bit `Wasmtime` self-compilation of `lambekc.lirb` (`5,993` funcs) stalls at OOM:** `lambekc.wasm` compiles M1 and `LambekZip` cleanly (`60 s`, `330 MiB`), but self-compiling the grown `15.5 MiB` `lambekc.lirb` ran past 5 hours at `2.46 GiB` RSS without finishing. Root cause: `EmitWasm` uses a bump-only allocator where both `MemOp.freeCell` (`return []`) and `rt_free_cell` (`body 0 []`) are no-ops, so ~70K+ temporary `withArenaCompact` buffers (`IRBuilder.compactExit`) and grown `LinBuf`/arena buffers accumulate until 32-bit linear memory is exhausted and `ArenaRuntime.room` enters its divergent `exhausted (n + 1)` loop.
2. **Parallel compiler (`-j N`) does not scale under `--opt`:** `lambek_native --no-opt` still scales cleanly (`LambekZip x86_64`: `j=1: 9.04 s` → `j=4: 4.52 s` → `j=8: 2.64 s`, `3.42×`), but `--opt` currently does not scale (`LambekZip x86_64`: `j=1: 20.50 s`, `j=4: 35.21 s`, `j=8: 27.02 s`; `LambekKernel x86_64`: `j=1: 99.01 s`, `j=4: 97.52 s`, `j=8: 113.22 s`). Root cause: `ParCompile.prepare` spawns `Task.spawn` over `Verify.checkFunc` first (triggering Lean's `lean_mark_mt` across the entire `Prog` AST, disabling `lean_is_exclusive` and forcing atomic RC), and then runs the entire `Passes.fullOptWithPlan` pipeline single-threaded over the MT-marked AST; static contiguous chunking in `ParCompile.wave` adds straggler imbalance.
3. **`tests/test_forest_chase.py` (`check_asm` Clang 23 inlining drift):** All Ring-0 native checks, `check_ir` LLVM IR bounds-check assertions, and `ForestChaseCert` constructive audits pass; `check_asm` fails only on `lean_forest`/`isa_forest` LLVM ELFs because Clang 23 `-O2` inlines `chaseRoot` alongside `fillForest` into `fn_0`, folding `N=64`/`4096` bounds checks to `cmp $0x3f; ja` / `cmp $0xfff; ja` alongside `fillForest`'s `cmp $0x3c; jb` loop backedge, which trips the test's `jae`-only regex.
