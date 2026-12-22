# Phase G7 Report — True Self-Hosting `lambekc` Fixed Point, 6-Way / 3-Arch DDC, Monoidal Parallelism, Standalone `RoMap` `lambek-kernel` & Disjoint Frame Overlay

> **Commits:** `d0fe44b8` (`SH-P1`), `a5e82a38` (`SH-P2a`), `1f33ce62` (`SH-P3a`), `70e4d2a6` (`SH-1a`), `a19e1835` (`SH-1b`), `9b58a250` (`SH-1c`), `aa50b55c` (`EmitWasm` lexical locals), `643911c0` (`SH-P2b`), `f6543075` (`SH-3`), `92f44b71` (`SH-P3b`), `aa5cfcbc` (`CodecBinFast` tail-rec & `SH-4` harness)
> **Constructive Ring-0 Core:** `102` Ring-0 modules / **`48,966` declarations** (`36,880` public + `12,086` private) strictly **`⊆ {propext}`** (`0` warnings, `0` `sorry`, **`0`-byte Stage-0 delta**).
> **Oracles & Silicon:** `LambekX86Audit` (`Lean 4.33.1`, `551/551` jobs), `test_x86_model --require` (`42/42`), `test_wasm_v2`, `test_lake_plugin`, `test_g5_ddc` (`4/4`), `stage0_extract_check.sh --m1` (`12/12`), and live **Raspberry Pi 400** (`Cortex-A72`, ARMv8.0-A, `0` LSE, `0` PMULL, `0` `SIGILL`).

---

## 1. True Self-Hosting Fixed Point & 6-Way / 3-Architecture DDC (`lambekc.lirb`)

Extracted directly from the verified Ring-0 native compiler via `lambek_extract --arena` (`LambekOracles.SelfHost.runMain` → `lambekc.lirb`, **`10,205,589 B`**, **`3,282` functions**, `0` statics, `solo=true`, Ring-0 `Verify.verifyProg` PASS in `1.86 s`, **`0` edits to `LambekSpec`**):

- **Architectural breakthroughs enabling `1.01 GiB` peak self-compilation & 32-bit Wasmtime DDC:**
  1. **Dense `LinU64Vec` Word Arena (`SH-1a`/`SH-1b`, `0` `LambekSpec` edits):** Odd `(v << 1) | 1` immediates/`u63` `Nat`s vs even `(idx << 1)` arena word indices, arbitrary-precision `BigNat`, `Int`, packed UTF-8 `String`, and persistent 16-way radix `Array` / 64B-leaf `ByteArray` (`ArenaRuntime.lean`, `730` LOC).
  2. **Rank-2 Region Exit Law (`LambekStd.withArenaMark`, `SH-3`):** Statically rejects any arena-bearing return type in `Mono.lean` and lowers to `mark := arena.len` → `arenaCall` → `arena.truncate mark` (`1` instruction, `0` syscalls, `0` `freeCell` needed — works identically in 32-bit Wasmtime!).
  3. **First-Order `RoBytes` Streaming LIRB v1 Reader (`CodecBinFast.lean`, `SH-1c`/`SH-3`/`aa5cfcbc`):** Zero `Wire` closures, zero `24×` `List UInt8` blowup, tail-recursive linear-prefix `.step`/`.call`/`.threadJoin` decoding (`O(1)` stack depth), and function-span `indexProgRo`/`decodeFuncAtRo`.
  4. **`O(|e|)` Lexical-Scope Wasm Local Reuse (`EmitWasm.lean`, `aa50b55c`, `⊆ {propext}`):** Resets the `i64` local watermark across disjoint sibling `branch` arms and `jp` scopes (`63,751 → 28,491` max locals, `wasm-validate --enable-all` PASS, `lambekc.wasm` = `3.82 MiB`).

### 6-Way / 3-Architecture SHA-256 Identity Matrix (`tests/test_selfhost.py --full --rpi400`)

| Compiler Host | Host Arch | Target `x86_64` (`3,250,592 B`, `3.10 MiB`) | Target `aarch64` (`2,652,576 B`, `2.53 MiB`) |
|---|---|---|---|
| `leanc` `lambek_native` | `x86_64` | `11.62 s` / `627 MiB` — **PASS** | `12.79 s` / `600 MiB` — **PASS** |
| Self-hosted `stage0 → lambekc1` | `x86_64` | `287.35 s` / `1,041 MiB` — **PASS** | — |
| Self-hosted `stage1 → lambekc2` | `x86_64` | `243.88 s` / `1,040 MiB` — **PASS** | `286.74 s` / `1,040 MiB` — **PASS** |
| `EmitLLVM` + `clang -O3` | `x86_64` | `36.83 s` / `1,064 MiB` — **PASS** | `62.14 s` / `1,063 MiB` — **PASS** |
| **`Wasmtime` (`lambekc.wasm`, 0 `freeCell`)** | **`wasm32`** | `548.67 s` / `1,946 MiB` — **PASS** | `220.56 s` / `1,977 MiB` — **PASS** |
| **Live Raspberry Pi 400 (`Cortex-A72`, `0` LSE)** | **`aarch64`** | **`393.35 s` — PASS** | **`457.26 s` — PASS** *(live ARM64 fixed point!)* |

- **Exact `x86_64` SHA-256 (all 6 hosts identical):** `e9b24f9b4bd3b7c6f83d61f11800e49fe8652035be30ce1c8554072c902c36d4`
- **Exact `aarch64` SHA-256 (all 5 hosts identical):** `3f389d0b0e7331894b0c53b928e885f2633f12a5635a3f49cb985da60e532e27`

### Pure Self-Hosted `stage2` (`lambekc2`, Zero LLVM / Zero C++ / Zero `catc`) Compiling Production Applications

| Target Application | Target Arch | Output Size | `stage2` Wall / Peak RSS | Bit-for-Bit Parity vs `leanc` |
|---|---|---:|---:|:---:|
| **`LambekZip`** (`488,052 B` `.lirb`) | `x86_64` | `543,848 B` | `63.44 s` / `259.5 MiB` | **PASS** (`dca92197...`) |
| **`LambekZip`** (`488,052 B` `.lirb`) | `aarch64` | `367,720 B` | `97.04 s` / `259.7 MiB` | **PASS** (`a6fa56d2...`) |
| **`LambekKernel`** (`4,192,773 B` `.lirb`) | `x86_64` | `7,039,040 B` | `1,715.71 s` / `2,060 MiB` | **PASS** (`202a94c5...`) |
| **`LambekKernel`** (`4,192,773 B` `.lirb`) | `aarch64` | `3,180,608 B` | `1,348.87 s` / `2,058 MiB` | **PASS** (`c4569240...`) |
| **M1 Corpus (`12` fixtures × `opt`/`no-opt`)** | `x86_64` & `aarch64` | — | `x64`, `qemu`, `wasmtime` | **156 / 156 PASS** |

---

## 2. Standalone Zero-Python `lambek-kernel` CLI via Existential `RoMap` `mmap` (`SH-P3a`, `SH-P2b`, `SH-P3b`)

- **OS runtime (`SH-P3a`, `1f33ce62`):** Widened native `.bss` (`8 B → 32 B`: `+0 rt_feat_mask`, `+8 rt_argc`, `+16 rt_argv`, `+24 rt_envp`), captured `(argc, argv, envp)` before SP alignment, appended 5 native-only leaf stubs (`rt_argc`, `rt_argv`, `rt_getenv`, `rt_mmap_ro` via `openat` + `lseek` + `(8, 0)` empty sentinel + 2-reg `(ptr, len)` return, `rt_munmap`) with `0`-byte Stage-0 delta, `0` LSE on AArch64, and `LambekX86Audit` (`Lean 4.33.1`) proofs (`munmap_empty`, `munmap_syscall_wp`).
- **Typed `RoMap` & 3-file streaming (`SH-P3b`, `92f44b71`):** 2-arm existential `.nicheNull 0` `Option RoMap` (zero `LambekSpec`/`LambekBackend` edits!), borrowed zero-copy `RoBytes` access, explicit `RoMap.close`, at most 3 mappings `(pub, srv, prv)` open simultaneously, and drop-in `lambek-kernel [--policy ...] [--threads N] [--olean-path ...] <Module>` CLI (preserving no-arg stdin modes verbatim).

### Standalone Zero-Python Benchmarks (`x86-64`, `--threads 8 --bench`)

| Module | Declarations | `EmitLLVM -O3` Wall / Peak RSS | Zero-LLVM Native Wall / Peak RSS | Pre-G7 Stdin RSS | C++ `leanchecker --fresh` |
|---|---:|---:|---:|---:|---:|
| **`Init.Prelude`** | `1,998` | **`0.124 s`** / **`44.2 MiB`** | `1.438 s` / **`48.7 MiB`** | `55 MiB` | `0.867 s` / `113 MiB` |
| **`LambekProof.Tests`** | `17,288` | **`34.06 s`** / **`427.7 MiB`** | **`205.00 s`** / **`431.3 MiB`** | `1,501 MiB` | `209.55 s` |
| **`Init`** | `64,041` | **`54.00 s`** / **`507.8 MiB`** | `294.37 s` / **`554.3 MiB`** | `910 MiB` | `128.10 s` / `572 MiB` |
| **`Std`** | `62,369` | **`39.19 s`** / **`610.3 MiB`** | `262.13 s` / **`605.8 MiB`** | `1,210 MiB` | `213.19 s` |
| **`LambekCheck`** (`--policy propext`) | **`47,725`** | **`59.59 s`** / **`854.8 MiB`** | **`587.94 s`** / **`882.5 MiB`** | **`4,096 MiB`** | `360.0 s` / `2,329 MiB` |

- **`LambekCheck` peak RSS cut `4.8×` (`4,096 → 854.8 MiB` LLVM / `882.5 MiB` native)**; **`EmitLLVM -O3` is `6.04×` faster and uses `2.72×` less RAM than C++ `leanchecker --fresh`!**
- **Live Raspberry Pi 400 (`Cortex-A72`, ARMv8.0-A, `0` LSE, zero Python):** standalone `lambek-kernel-a64` verified `Init.Prelude` (`1,998` decls) directly via `--olean-path` `RoMap` `mmap` in **`4.087 s` (1T)** and **`1.882 s` (4T, `2.17×` scaling)**, `0` `SIGILL`.

---

## 3. 3-Wave Monoidal Parallel Compiler (`-j N`, `SH-P2a`, `a5e82a38`)

`LambekOracles/ParCompile.lean` (`136` LOC, `0` Ring-0 edits) runs 3 deterministic parallel waves with canonical `FuncId`-ordered joins and full per-function `V1–V5` validation (`24/24` bit-for-bit SHA-256 identical across `-j 1`, `-j 4`, `-j 8` and original `V5.compileNative + image`):

| Program | Target | Original | `-j 1` | `-j 4` | `-j 8` | Speedup |
|---|---|---:|---:|---:|---:|---:|
| `LambekKernel` | `x86_64` | `111.94 s` | `88.59 s` | `32.56 s` | **`21.53 s`** | **`5.20×`** |
| `LambekKernel` | `aarch64` | `114.61 s` | `92.03 s` | `33.51 s` | **`23.54 s`** | **`4.87×`** |
| `LambekZip` | `x86_64` | `9.77 s` | `6.55 s` | `3.37 s` | **`2.09 s`** | **`4.68×`** |
| `LambekZip --no-opt` | `x86_64` | `9.01 s` | `7.06 s` | `3.55 s` | **`1.35 s`** | **`6.69×`** |
| `LambekZip` | `aarch64` | `9.08 s` | `8.03 s` | `3.89 s` | **`2.37 s`** | **`3.83×`** |

---

## 4. Exact `Needs.stage` & Disjoint Frame Scratch Overlay (`SH-P1`, `d0fe44b8`)

Shared staging predicate `stages h x overlap`, exact `.sret` staging (`Needs.ret`), dedicated `vecTemp ∈ {0, 16, 32, 64}` (`0 B` non-SIMD), single-`FrameSlot` overlay of `max(result, stage)` (`packet == 0`) / `max(result, packet)` (`packet > 0`), and `keepTempLive` guard for `thunk`/`startup` (`V5.frameOK` **100% untouched**):
- **`574 / 758` x86-64 frames and `454 / 758` AArch64 frames in `LambekKernel` shrank (`0` increased):**
  - `fn_249`: `1,536 → 1,104 B` x86-64 (`-28.1%`, `9.43×` smaller than pre-G6 `10,416 B`; exact overlay floor since `result = 280 B > stage = 160 B`) and `1,472 → 1,040 B` AArch64 (`-29.3%`).
  - Largest frames: `fn_78` `3,920 → 2,832 B`, `fn_61` `3,872 → 2,800 B`, `fn_525/575/579` `3,840 → 2,768 B`.

---

## 5. Final 7-Gate Verification Matrix (`task-10181` on `aa5cfcbc` — ALL PASS)

1. `tools/check_constructive.py --strict`: **PASS** (`102` sources, `36,880` public + `12,086` private = **`48,966` decls `⊆ {propext}`**, `0` warnings).
2. `tools/stage0_extract_check.sh --m1`: **PASS** (`12/12` byte-for-byte ELF64 parity, **`0`-byte Stage-0 delta**).
3. `tests/test_wasm_v2.py`: **PASS** (`12/12` M1 both opt modes, `1M`-iter tail calls on `32 KiB` stack, `LambekZip` raw/zlib/gzip).
4. `tests/test_lake_plugin.py`: **PASS** (external Lake project, `.lirb` replay, 1/2/4/8T kernel, `propext` rejection).
5. `tests/test_g5_ddc.py`: **PASS** (`4/4` gates, 100%).
6. `tests/test_x86_model.py --require`: **PASS** (`42/42`: `seed_m1=12`, `llvm_m1=12`, `llvm_m2=9`, `lambek_zip=9`).
7. `audit/x86` (`LambekX86Audit`, `Lean 4.33.1`): **PASS** (`551/551` jobs, `0` warnings).
