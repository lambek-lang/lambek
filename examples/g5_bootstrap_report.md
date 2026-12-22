# Phase G5 Report: Binary `.lirb`, Ring-0 `EmitWasm`, Drop-In `lambek-lake`, `PhysMachineTSO`/`A64`, and 3-Host DDC Bootstrap Gate

**Date:** 2026-12-20
**Status:** **G5 COMPLETE (`6 / 6` tasks, `102` Ring-0 modules / `48,321` declarations strictly `⊆ {propext}`, all verification gates green)**

## 1. Executive Summary

Phase G5 completes the production packaging, binary wire format, third Solo backend (`EmitWasm`), physical weak-memory refinement layer (`PhysMachineTSO` & `PhysMachineA64`), and multi-host Diverse Double-Compiling (DDC) bootstrap verification for `lambek-v2`:

1. **Bijective Canonical Binary `.lirb` v1 Codec (`bfc231d`, `⊆ {propext}`):** `LambekSpec/{CodecBin,CodecBinProof,CodecBinTests}.lean` proves total round-trip (`decodeProg_encodeProg`), canonical uniqueness (`encodeProg_decodeProg`, rejecting overlong LEB128 varints), and injectivity across the complete `Prog` AST. Shrinks `LambekZip` by **`3.66×`** (`1,785,180 → 488,052 B`, `41 ms` native encode+decode) and `LambekKernel` by **`3.36×`** (`8,008,833 → 2,384,285 B`).
2. **Ring-0 Direct `EmitWasm` Backend (`9221a45`, `⊆ {propext}`):** `LambekBackend/EmitWasm.lean` (`726` LOC) directly emits WebAssembly 2.0 + tail-call (`return_call` / `return_call_indirect`) binaries with WASI Preview 1 (`fd_read`/`fd_write`/`clock_time_get`/`proc_exit`) and zero external LLVM/wat2wasm/Binaryen tools. Verified across `12/12` M1 fixtures (both opt & no-opt), `1,000,000`-iteration direct & indirect tail calls on a `32 KiB` Wasm stack, `2,800` arithmetic checks, and full `LambekZip` (`344 KiB` `.wasm`) raw/zlib/gzip parity against `lambek_native` and Python `zlib`.
3. **Drop-In `lake exe lambek` Plugin & Universal `.lirb` CLI Support (`9e71c09`):** Wired `--emit lirb` into `lambek_extract` and automatic `"LIRB"` magic detection into `lambek_llvm`, `lambek_wasm`, and `lambek_native` (byte-identical ELF64/Wasm/LLVM output between `.lir` and `.lirb`). Shipped unified `LambekTool/Main.lean` (`lake exe lambek build|verify|convert|audit-kexp`), verified from a fresh standalone external Lake project building identical x86-64 native, AArch64 native, x86-64 LLVM, and Wasmtime Wasm binaries, PLUS live RPi400 silicon execution (`477 KiB` `.lirb` → `359 KiB` zero-LLVM AArch64 ELF, `0` `SIGILL`).
4. **M8a Multi-Thread `PhysMachineTSO` & `PhysMachineA64` Weak-Memory Proofs (`0f26f01`, `⊆ {propext}`):** Proved x86-64 TSO store-buffer forwarding/coalescing, solo collapse (`tso_solo_collapse`, `tso_solo_trace_eq`), Store-Buffering reordering (`sb_relaxed_reorders_in_tso`), `MFENCE` restoration (`sb_mfence_forbids_zero_zero`), and 0-byte `release`/`acquire` Message-Passing preservation (`mp_tso_forbids_stale_read`); plus ARMv8.0-A relaxed MP staleness (`a64_mp_relaxed_allows_stale`), **0-barrier `stlr` + syntactic `RegDep` safety (`a64_mp_stlr_regdep_forbids_stale`)**, and LL/SC (`ldxr`/`stxr`, `0` LSE) CAS progress/contention (`26` executable litmus `#guard`s).
5. **3-Host DDC Bootstrap Gate & Legacy Retirement Audit (`d4ddaf0`):** Verified `4/4` DDC gates across `leanc`, Stage-0 (`lean2minspec --no-rc` + `catc`), `EmitLLVM -O3`, Ring-0 `lambek_native`, and Ring-0 `EmitWasm`, confirming **`0` production legacy dependencies** across `199` files and all `9` production tools.

---

## 2. Delivered G5 Modules & Commits

| Task | Commit | Scope & Constructive Status |
|---|---|---|
| **`G5-1`** | `bfc231d` | `LambekSpec/{CodecBin,CodecBinProof,CodecBinTests}.lean` (`7,649` decls `⊆ {propext}`, `66` `#guard`s, `5` bijection/uniqueness/injectivity theorems). |
| **`G5-2`** | `9221a45` | `LambekBackend/{EmitWasm,EmitWasmTests}.lean` (`10,234` decls `⊆ {propext}`), `LambekEmit/WasmMain.lean` (`lambek_wasm`), `tests/test_wasm_v2.py`. |
| **`G5-3`** | `9e71c09` | `.lirb` wiring in `LambekExtract/Main`, `LambekEmit/{Main,WasmMain}`, `LambekOracles/NativeMain`; `LambekTool/Main.lean` (`lake exe lambek`), `tests/test_lake_plugin.py`. |
| **`G5-4`** | `0f26f01` | `LambekBackend/{PhysMachineTSO,PhysMachineTSOProof,PhysMachineA64,PhysMachineTSOTests}.lean` (`11,122` decls `⊆ {propext}`, `26` `#guard`s). |
| **`G5-5`** | `d4ddaf0` | `tools/stage0_native_ddc.sh` & `tests/test_g5_ddc.py` (4/4 DDC gates + retirement audit). |
| **`G5-G`** | *(this commit)* | `LambekSpec.lean`, `LambekBackend.lean`, `LambekCheck.lean` (`102` modules / `48,321` decls `⊆ {propext}`), full regression & RPi400 smoke gate, `g5_bootstrap_report.md`. |

---

## 3. 3-Host DDC Gate & Retirement Audit Results (`tests/test_g5_ddc.py`)

| Gate | Result | Measured Evidence |
|---|---|---|
| **1. Stage-0 vs `leanc` M1 DDC** | **PASS** | `24/24` byte-for-byte SHA-256 identical ELF64s (`12` x86-64 + `12` AArch64) between `leanc`-built `lambekc_m1` and Stage-0 (`lean2minspec --no-rc` + `catc`) `lambekc_m1_s0`. |
| **2. Canonical `.lir` ↔ `.lirb` Wire** | **PASS** | `LambekZip`: `1,785,180 → 488,052 B` (**`3.66×`**); `LambekKernel`: `8,008,833 → 2,384,285 B` (**`3.36×`**); `4/4` byte-identical native ELFs (`x64`/`a64`) from `.lir` vs `.lirb`. |
| **3. 6-Executable 3-Host Parity** | **PASS** | Across `leanc`, `EmitLLVM -O3` (`x64`/`a64`), Ring-0 `lambek_native` (`x64`/`a64`), and Ring-0 `EmitWasm` (`wasmtime`): `12/12` M1 × `5` executions identical; `LambekZip` **`9/9` byte-identical SHA-256 streams + `324/324` cross-decodes**; `LambekKernel` **`5/5` identical verdicts** on valid `Init.Prelude` (1T/2T, `rc=0`, `decls=1998`) and tampered `sliceHash` (1T/2T, `rc=1`). |
| **4. Legacy Retirement Audit** | **PASS** | **`0` production legacy dependencies** across `199` files and all `9` production tools (`lambek`, `lambekc_m1`, `lambek_native`, `lambek_llvm`, `lambek_wasm`, `lambek_extract`, `lambek_kexp`, `LambekZip`, `LambekKernel`). Only `tools/stage0_extract_check.sh` and `tools/stage0_native_ddc.sh` reference Stage-0. |

### Legacy `catc` / `CoreIR v4` Retirement Readiness Note
- Zero production `lambek-v2` binaries or build paths depend on `compiler/catc/` or `lean/MinimalSpec*`.
- Full Stage-0 extraction of `LambekOracles.NativeMain` via legacy `lean2minspec --no-rc` currently encounters 6 specialized `lcAny` binders (`LambekSpec.instDecidableEqCapTy.decEq`, `instDecidableEqList`, `List.beq`, `_f.2`, 2 `eta`), whereas `lambekc_m1` extracts cleanly (`2,910` functions, `modal_0rc`, `24/24` byte-identical ELFs).
- **No legacy directories (`compiler/catc/`, `lean/MinimalSpec*`) were deleted automatically** — Stage-0 remains intact for M1 bootstrap DDC until explicitly retired after user review.

---

## 4. Full Final Verification Gate Summary

| Suite / Audit | Result |
|---|---|
| `lake --wfail build` (all libraries & CLIs) | **355 jobs, 0 warnings** |
| `check_constructive.py --strict` | **102 modules / 48,321 declarations (`36,438` public, `11,883` private) strictly `⊆ {propext}`** |
| `tests/test_wasm_v2.py` | **PASS** (`12/12` M1 opt+no-opt, `1M`-iter direct/indirect `return_call` on `32 KiB` stack, `LambekZip` raw/zlib/gzip parity) |
| `tests/test_lake_plugin.py` | **PASS** (all 5 CLIs, `.lir`/`.lirb` byte parity, external Lake project 4-backend parity, 1/2/4/8T kernel audit) |
| `tests/test_g5_ddc.py` | **PASS** (`4/4` gates, `24/24` Stage-0 M1 ELFs, `324/324` Zip cross-decodes, `0` legacy prod deps) |
| `tests/test_x86_model.py --require` | **42/42 PASS** |
| `tests/test_llvm_rt.py` & `tests/test_extract.py` | **PASS** (`0` unknown insns, `0` LSE, `0` dynamic deps, `18` `ConcMachine` runs, `0` leaks) |
| `tools/stage0_extract_check.sh --m1` | **PASS** (`0-RC`, `12/12` byte-for-byte ELF64 parity) |
| `LambekX86Audit` (`audit/x86`, `v4.33.1`) | **PASS** (`551` jobs, `0` warnings, `181` `X86.checkProved` theorems, `0` core refs) |
| Live RPi400 silicon (`lake exe lambek build --save-lirb`) | **PASS** (`477 KiB` `.lirb` → `359 KiB` zero-LLVM AArch64 ELF, raw/zlib/gzip round-trips, `0` `SIGILL`) |
