# `LambekKernel` Standalone 0-RC Proof Checker Report

> **Date:** 2026-12-22 · **HEAD:** `eb665e352a` (with local working-tree `LambekKernel` updates)
> **Source:** Pure Lean 4 `LambekKernel` (`16` modules, `11,184` LOC), `0` C++, `0` libc, `0` GC, `0` reference counting; extracted to `1,301` functions, `61` statics, `solo=false` (parallel work-stealing over zero-copy `RoMap` `mmap` + fractional atomic `SharedCounter`; `17,411,710 B` `.lirt` → `4,583,767 B` `.lirb`, `3.80×` compression).
> **Environments:**
> 1. **Local Linux x86-64:** Intel Core i7-9750H (6C/12T), `tests/test_olean_kernel.py` + `tests/test_kernel.py`. *(Note: a concurrent `lean` build ran on the host during the local run, elevating absolute wall times for all checkers including `leanchecker --fresh`; relative ratios and peak RSS are unaffected.)*
> 2. **Cloud Linux x86-64:** Intel Xeon (4 vCPUs, unloaded), `.kexp` `Init.Prelude` 1T–8T.
> 3. **Cloud macOS `arm64-darwin`:** Apple M5 Pro (Virtual, 6 cores, unloaded, Lean `4.36.0`), direct `.olean` `RoMap` `mmap`.

---

## 1. Binary Sizes & Static Audits

| Binary | Target | Unstripped | Stripped | Linkage & Audit |
|---|---|---:|---:|---|
| `lambek-kernel-llvm-x64` | Linux `x86_64` (`-O3 -mcx16`) | `1,278,824 B` (`1.22 MiB`) | `1,264,728 B` (`1.21 MiB`) | Static, `0` libc; IR: `0 inttoptr`, `0 __atomic_*`, `2,274` `noalias`, `4,768` `nonnull`, `291` `readonly` |
| `lambek-kernel-native-x64` | Linux `x86_64` (Ring-0, 0 LLVM) | `4,421,928 B` (`4.22 MiB`) | `4,380,208 B` (`4.18 MiB`) | Static PIE, `0` libc, V1–V5 verified |
| `lambek-kernel-llvm-a64` | Linux `aarch64` (`-O3`) | `772,416 B` (`754.3 KiB`) | `758,168 B` (`740.4 KiB`) | Static, `0` libc, `0` LSE, `0` `<unknown>`, `64 KiB` `p_align` |
| `lambek-kernel-native-a64` | Linux `aarch64` (Ring-0, 0 LLVM) | `2,337,064 B` (`2.23 MiB`) | `2,295,344 B` (`2.19 MiB`) | Static PIE, `0` libc, `0` LSE, `0` `<unknown>`, `64 KiB` `p_align` |
| `lambek-kernel-llvm-darwin` | macOS `arm64-darwin` (`-O3`) | `822,280 B` (`803.0 KiB`) | — | Linked against `libSystem.B.dylib` only |
| `lambek-kernel-native-darwin` | macOS `arm64-darwin` (Ring-0, 0 LLVM) | `2,348,472 B` (`2.24 MiB`) | — | Linked against `libSystem.B.dylib` only |
| `lambek-kernel-leanc` | Linux `x86_64` (`leanc -O3`) | `8,176,056 B` (`7.80 MiB`) | `6,242,696 B` (`5.95 MiB`) | Dynamic (`libleanshared.so` + libc/C++ runtime) |

---

## 2. Conformance, Adversarial Rejections & Cryptographic Spec Pinning

- **`tests/test_kernel.py`:** `12/12` positive fixtures + `1/1` allow-all control accepted, **`55/55` adversarial negative `.kexp` proofs rejected** across raw 1T and 8T on `lambek-kernel-olean-llvm`, `lambek-kernel-olean-native`, and `leanc`.
- **`tests/test_olean_kernel.py`:**
  - `34` standalone direct-`.olean` CLI cases + `RoMap` ownership/OS primitives on LLVM and native (x86-64 and AArch64) — **PASS**.
  - Cryptographic `--spec-hash` / `--spec-root` / `--cert-expect` verification (matching, 1-bit flipped, missing root, and KEXP dump round-trip) on both LLVM and native — **PASS** for:
    - `ClosedDeadArmBundle` (`80bdf066d4568a9292718edba10123a3ed3521b0ec921a45f5ea14334877da8f`)
    - `ConcDeadArmBundle` (`d8f4befac2fb6679e6b5d91d10536fd6accbab9f156be2c0a2cbe04311a3e545`)
    - `ClosedCertFactBundle` (`e3aa21901898fd70acc1ee0566dccd7dfe53dc110dd0e7c7fc3a05eaa0e9b475`)

---

## 3. Direct `.olean` Benchmarks — Linux x86-64 (`tests/test_olean_kernel.py`, 8 Threads, `--policy std`)

All five Lean 4.36.0 suites (`210,102` total declarations checked, including the full `64,244`-declaration `LambekCheck` TCB) verified with zero errors on default 8 MiB Linux stacks:

| Module | Decls | `EmitLLVM -O3` (8T) Wall / RSS | Ring-0 Native (8T, 0 LLVM) Wall / RSS | C++ `leanchecker --fresh` Wall / RSS | LLVM vs C++ | Native vs C++ |
|---|---:|---:|---:|---:|---:|---:|
| **`Init.Prelude`** | `1,998` | `0.405 s` / `67.2 MiB` | `1.543 s` / `67.2 MiB` | `1.885 s` / `115.0 MiB` | `4.66×` (`1.71×` less RAM) | `1.22×` (`1.71×` less RAM) |
| **`LambekProof.Tests`** | `17,450` | `33.27 s` / `432.6 MiB` | `80.69 s` / `433.9 MiB` | `246.97 s` / `1,043.6 MiB` | `7.42×` (`2.41×` less RAM) | `3.06×` (`2.40×` less RAM) |
| **`Init`** | `64,041` | `69.31 s` / `608.9 MiB` | `153.04 s` / `570.3 MiB` | `148.42 s` / `570.0 MiB` | `2.14×` | `0.97×` |
| **`Std`** | `62,369` | `73.11 s` / `733.9 MiB` | `178.43 s` / `742.8 MiB` | `245.38 s` / `888.0 MiB` | `3.36×` (`1.21×` less RAM) | `1.38×` (`1.20×` less RAM) |
| **`LambekCheck`** | `64,244` | `151.24 s` / `1,045.2 MiB` | `319.36 s` / `1,037.8 MiB` | `589.78 s` / `2,424.3 MiB` | `3.90×` (`2.32×` less RAM) | `1.85×` (`2.34×` less RAM) |

Additional 1T / 4T direct-`.olean` thread-scaling measurements (`EmitLLVM -O3`, same host):
- `Init`: `314.09 s` (1T, `416.9 MiB`) → `117.87 s` (4T, `492.5 MiB`) → `69.31 s` (8T, `608.9 MiB`, `4.53×` scaling).
- `Std`: `320.38 s` (1T, `633.6 MiB`) → `107.17 s` (4T, `678.4 MiB`) → `73.11 s` (8T, `733.9 MiB`, `4.38×` scaling).
- `LambekCheck`: `349.93 s` (1T, `1,007.3 MiB`) → `173.74 s` (4T, `1,007.1 MiB`) → `151.24 s` (8T, `1,045.2 MiB`).

---

## 4. Unloaded Cloud Benchmarks — Intel Xeon x86-64 & Apple M5 Pro `arm64-darwin`

### Cloud Intel Xeon (4 vCPUs, Unloaded, `.kexp` `Init.Prelude`, Median of 5 Runs)

| Checker | 1T | 2T | 4T | 8T | 4T Throughput |
|---|---:|---:|---:|---:|---:|
| `EmitLLVM -O3` | `0.465 s` | `0.331 s` | `0.274 s` | `0.279 s` | `7,289 decls/s` |
| Ring-0 Native (0 LLVM) | `0.942 s` | `0.625 s` | `0.468 s` | `0.544 s` | `4,273 decls/s` |

### Cloud Apple M5 Pro `arm64-darwin` (6 Cores, Unloaded, Direct `.olean` `RoMap`)

With `8 MiB` worker stacks configured in `runtime/llvm_rt_darwin_arm64.c` (matching Linux `clone`), all `1T`/`4T`/`8T` runs across `Init.Prelude`, `Init`, and `Std` pass cleanly on both LLVM and Ring-0 Native Mach-O:

| Module | Decls | Threads | `EmitLLVM -O3` Wall / RSS | Ring-0 Native Mach-O Wall / RSS | C++ `leanchecker --fresh` Wall / RSS |
|---|---:|---:|---:|---:|---:|
| `Init.Prelude` | `1,998` | 1T | `0.172 s` / `10.6 MiB` | `0.467 s` / `11.4 MiB` | `0.239 s` / `60.2 MiB` |
| `Init.Prelude` | `1,998` | 4T | `0.113 s` / `26.1 MiB` | `0.244 s` / `26.5 MiB` | — |
| `Init.Prelude` | `1,998` | 8T | `0.106 s` / `46.1 MiB` | `0.226 s` / `46.3 MiB` | — |
| `Init` | `64,041` | 1T | `49.33 s` / `418.3 MiB` | `153.95 s` / `418.5 MiB` | `24.69 s` / `529.0 MiB` |
| `Init` | `64,041` | 4T | `15.07 s` / `497.2 MiB` | `42.64 s` / `574.5 MiB` | — |
| **`Init`** | **`64,041`** | **8T** | **`11.16 s` / `638.0 MiB`** (`2.21×` C++) | **`31.52 s` / `566.0 MiB`** (`4.88×` vs 1T) | — |
| `Std` | `62,369` | 1T | `48.02 s` / `635.5 MiB` | `149.83 s` / `635.1 MiB` | `40.79 s` / `853.3 MiB` |
| `Std` | `62,369` | 4T | `15.13 s` / `681.4 MiB` | **`42.75 s` / `680.6 MiB`** | — |
| **`Std`** | **`62,369`** | **8T** | **`11.34 s` / `754.5 MiB`** (`3.60×` C++) | `52.88 s` / `672.8 MiB` | — |

---

## 5. Reproduction

```sh
python3 tests/test_olean_kernel.py
python3 tests/test_kernel.py --kernel-bin .lake/build/bin/lambek-kernel-olean-llvm \
  --lean4checker-bin "$(lean --print-prefix)/bin/leanchecker" --modules Init.Prelude --threads 1,2,4,8
```
