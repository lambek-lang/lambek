# Raspberry Pi Zero W (`ARMv6KZ` / `ARM1176JZF-S`) — Live Self-Hosting Benchmark & Verification Notes

> **Date:** 2026-12-22
> **Target:** `armv6` — Freestanding static Linux ARM EABI ELF32 (`EF_ARM_EABI_VER5 = 0x05000000`, `EM_ARM = 40`, PIE by default, zero libc / zero LLVM)
> **Compiler input:** `lambekc_w32.lirb` extracted from `LambekOracles.SelfHost.runMain` via `lambek_extract --arena --word-width w32` (`5,997` functions, `0` statics, `solo=true`, `~16 MiB` LIRB v1)

---

## 1. Hardware Under Test

| Property | Measured Value |
|---|---|
| Board | **Raspberry Pi Zero W Rev 1.1** |
| SoC / Core | Broadcom **BCM2835** — single-core **ARM1176JZF-S** (`CPU part 0xb76`, ARMv6KZ, 1 GHz, in-order) |
| OS / Kernel | Linux `6.18.65+rpt-rpi-v6 armv6l` |
| Usable RAM / Swap | `426 MiB` physical RAM + `425 MiB` zram swap |
| Storage | Root SD card (`~/lambek-bench/`, not `tmpfs`, so files do not consume RAM) |
| Link | USB CDC ACM serial (`/dev/ttyACM0`, framed base64 transfer at `~1.8 MiB/s`, SHA-256 verified) |

---

## 2. Live Self-Compilation Results (On-Device `stage0 → stage1`)

The stage-0 native ARMv6 compiler (`lambekc_armv6_s0`, `4,192,636 B`, `sha256 = dd8886096e2f4eab68935701252dd3f874bf528f820aad3b7ec808c47751735a`, built with `--opt` on x86-64 host and audited with `llvm-objdump -d --mcpu=arm1176jzf-s`: `1,011,235` lines, **`0` forbidden ARMv7/Thumb-2 instructions**, **`0` `<unknown>`**) ran directly on the Raspberry Pi Zero W:

| Benchmark (live RPi Zero W silicon) | Flags | Input | Output | Wall | User / Sys CPU | Peak RSS (`VmHWM`) | Peak Swap | SHA-256 Match |
|---|---:|---|---:|---:|---:|---:|---:|---|
| `warmup_vtable_opt` (`stage0`) | `3` (`--opt`, symtab) | `examples/w32/vtable.lirt → .lirb` | `5,264 B` | **`0.289s`** | `0.048s` / `0.016s` | `3.04 MiB` (`ru_maxrss 12.90 MiB`) | **`0.00 MiB`** | **PASS** (`292e2f4f...`) |
| **`selfhost_stage0_to_stage1_noopt`** (`stage0 → stage1`) | `2` (`--no-opt`, symtab) | `lambekc_w32.lirb` (`5,997` funcs, `16 MiB`) | **`4,282,748 B`** | **`2,692.861s`** (`44m 52.9s`) | `2,651.242s` / `8.964s` | **`143.04 MiB`** | **`0.00 MiB`** | **PASS** (`7889c820...`) |
| `stage1_noopt_smoke_vtable` (`stage1` built on Pi!) | `3` (`--opt`, symtab) | `examples/w32/vtable.lirt → .lirb` | `5,264 B` | **`0.255s`** | `0.047s` / `0.028s` | `15.23 MiB` | **`0.00 MiB`** | **PASS** (`292e2f4f...`) |

### 3-Host Bit-for-Bit Reproducibility (`lambekc_w32.lirb → armv6 ELF32`, `flags=2`)

All three independent compiler hosts produced the **exact same `4,282,748`-byte static ARMv6 ELF32 binary** (`sha256 = 7889c8209faca581a0257988690f3351ce84e5f322aeef19f4af99b0e1909b32`):

| Host Compiler | Arch / Word Width | Threads | Wall Time | Peak RSS | Peak Swap | Output Size & SHA-256 |
|---|---|---:|---:|---:|---:|---|
| Host `leanc` `lambek_native --arch armv6 --no-opt` | x86-64 / 64-bit | 4 | `37.33s` | — | — | `4,282,748 B`, `7889c820...` |
| Host self-hosted `lambekc_x64_noopt` (target `3`, flags `2`) | x86-64 / `w64` | 1 | `544.39s` | `265.7 MiB` | `0.00 MiB` | `4,282,748 B`, `7889c820...` |
| **Live RPi Zero W `lambekc_armv6_s0`** (target `3`, flags `2`) | **ARMv6KZ / `w32`** | **1** | **`2,692.86s`** (`44m 53s`) | **`143.04 MiB`** | **`0.00 MiB`** | **`4,282,748 B`, `7889c820...`** |

### Why It Fits in `143 MiB` RAM (Zero Swap on a 512 MiB Board)

- **32-bit Arena Runtime (`LambekExtract/ArenaRuntime32.lean`):** Uses `LinU32Vec` / `UInt32` arena words (`4 B/word` instead of `8 B/word`) with 31-bit tagged immediates (`0x80000000`), 32-bit `BigNat` limbs (`BitOps.umulhi32`), 4-byte/word `String` & 64 B `ByteArray` leaves, and hybrid `UInt64` lowering (unboxed 2-register `[lo, hi]` in registers/packs so `arenaFree` `withArenaMark`/`LinBuf`/`RoBytes`/`Io` work unchanged; 1-word tagged-boxed in arena ADT slots and `Array UInt64`).
- **Streaming ELF32 Linker (`Elf32Linux.emitNativeProgArm32Stream`):** Reuses a single linear `LinBuf`, streams chunk fixups via per-site `withArenaMark`, normalizes layout-order `Phys.a32func` block offsets with `denseBlockOffs` for `.rodata` jump tables, and places 20-byte A32 branch veneers without inflating peak RSS.
- **Measured `w32` vs `w64` RAM win:** On the exact same `5,997`-function `lambekc_w32.lirb` input (`flags=2`), 32-bit `lambekc_armv6_s0` peaked at **`143.04 MiB`** (`0.00 MiB` swap — fitting nearly `3×` inside the Pi's `426 MiB` usable RAM) vs `265.7 MiB` on 64-bit `lambekc_x64_noopt` (`1.86×` less RAM). Early observation of the `--opt` run (`flags=3`) on the Pi also stayed inside `142.7 MiB` HWM / `0.00 MiB` swap through `verifyStream`, `frameOne`, and `inlineStage` (vs `505.6 MiB` on 64-bit `lambekc_x64`).

---

## 3. On-Device Hardware Functional Suite

All **47/47** ARMv6 differential tests from `tests/test_armv6.py` were executed natively on the same Raspberry Pi Zero W Rev 1.1:

- **Result:** **47/47 PASS in `0.33s`** (zero failures, zero `SIGILL`, zero leaks).
- **Hardware paths exercised:** ARMv6K `ldrexb`/`ldrexh`/`ldrex` + `strex*` atomic RMW/CAS loops, CP15 DMB (`mcr p15, 0, r12, c7, c10, 5` with `r12 = 0` SBZ), Linux `clone` multi-threading (`counter`), `futex` (`rt_futex_wait_eq`), `membarrier(389)` (`rt_global_barrier`), `mmap2` linear heap, PIE `.rodata` jump tables (`switch`), `rt_udivmod`/`rt_sdivmod`, UMULL constant divisibility, `sret` (`r10`), and hosted EABI syscalls (`rt_argc`, `rt_argv`, `rt_getenv`, `rt_read_fd`, `rt_write_fd`, `rt_mono_nanos`).

---

## 4. Reproducing Locally

From the repository root (with `.lirt` / `.lirb` as the sole IR formats):

```sh
# 1. Build tools & SelfHost
lake --wfail build lambek lambek_native lambek_extract LambekOracles.SelfHost

# 2. Extract 32-bit self-hosting compiler LIRB and verify Solo
.lake/build/bin/lambek_extract --arena --word-width w32 \
  --module LambekOracles.SelfHost --entry LambekOracles.SelfHost.runMain \
  --emit lirb --out /tmp/lambekc_w32.lirb
.lake/build/bin/lambek verify /tmp/lambekc_w32.lirb

# 3. Compile stage-0 native ARMv6 ELF32 binaries (optimized compiler + no-opt reference)
.lake/build/bin/lambek_native --arch armv6 --opt    -j 4 /tmp/lambekc_w32.lirb -o /tmp/lambekc_armv6_s0
.lake/build/bin/lambek_native --arch armv6 --no-opt -j 4 /tmp/lambekc_w32.lirb -o /tmp/lambekc_armv6_s0_noopt

# 4. Run on Raspberry Pi Zero W (wire header: target=3 linuxArmv6, flags=2 --no-opt+symtab or 3 --opt+symtab)
(printf '\x03\x02'; cat lambekc_w32.lirb) | ./lambekc_armv6_s0 > lambekc_armv6_s1_noopt
sha256sum lambekc_armv6_s1_noopt   # matches host lambekc_armv6_s0_noopt byte-for-byte
```
