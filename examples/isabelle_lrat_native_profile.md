# Where the native LRAT checker spends its instructions

> **Date:** 2026-12-22 · **HEAD:** `eb665e352a` (refreshed from the pre-`fullOptProg` baseline where Horn(32769) took `35.135 ms` native / `193.3M` instructions).

**Horn(32769) took `15.199 ms` native and `4.724 ms` LLVM, a `3.22×` gap with file-backed stdin** (down from `35.135 ms` / `7.13×` prior to `fullOptProg` and the backend passes). With a pipe the ratio was `2.83×`. In an independent QEMU instruction trace of the same file, native executed `98.46M` instructions vs LLVM's `29.47M` (`3.34×`, down from `193.27M` / `6.65×`). About `44%` of the remaining wall-time difference is already present with the proof removed (`7.393 ms` vs `2.787 ms`).

Compared to the pre-optimization profile, Ring-0 mid-end optimization (`fullOptProg`: monoidal β-inlining, framing, memory/algebraic passes) and backend passes (`Lower` immediate/SIB/branch-fusion/bool-reg/loop-align and chordal spill-slot coloring) cut total native instructions by **`49.1%`**, inter-function calls by **`75.7%`** (`3.58M → 868K`), unconditional jumps by **`76.3%`** (`14.59M → 3.47M`), and adjacent duplicate `movzx` instructions from **`7.24M → 0`**. The remaining `3.22×` gap is now concentrated in four concrete places: uninlined hot-loop helpers (`leb`, `decimal`, `probe`, `infer`), explicit `[rsp+…]` stack traffic (`15.9M` loads+stores vs LLVM's `1.51M`), redundant bounds checks on cursor-checked reads, and baseline variable-shift setup (`push rcx; mov rcx, r9; shl; pop rcx`) without BMI2 `shlx`.

## Measurements

Intel Core i7-9750H, Linux x86-64, Clang 23.1.5, LLD 23.1.1, CaDiCaL 2.1.2. Each ELF was timed directly with Python `perf_counter_ns` around `subprocess.run`, including launch, input, allocation and exit. Preframed files were rewound before starting the timer, pinned to logical CPU 4, alternating backend order each round and reversing workload order every two rounds. Four warm-up rounds preceded 31 measured rounds. Values are median milliseconds with interquartile ranges. Ratios divide medians. Every invocation checked the exit code.

| Input | CNF + proof bytes (excl. header) | Exit | Native ms [Q1, Q3] | LLVM ms [Q1, Q3] | Ratio | Pre-opt Native Ratio |
|---|---:|---:|---:|---:|---:|---:|
| Same Horn CNF, empty proof | 469,328 + 0 | 1 | `7.393` `[7.08, 8.59]` | `2.787` `[2.61, 4.00]` | `2.65×` | `6.05×` (`18.42 ms`) |
| Horn(32769) | 469,328 + 401,213 | 0 | `15.199` `[14.59, 16.69]` | `4.724` `[4.45, 7.02]` | `3.22×` | `7.13×` (`35.14 ms`) |
| CaDiCaL PHP(7,6) | 1,350 + 41,177 | 0 | `2.052` `[1.94, 2.87]` | `0.994` `[0.90, 1.37]` | `2.06×` | `3.67×` (`3.67 ms`) |
| Horn(65536) | 960,833 + 827,174 | 0 | `29.561` `[28.81, 33.80]` | `9.028` `[8.77, 11.80]` | `3.27×` | `7.22×` (`69.85 ms`) |

- **DIMACS parsing (`parse`):** Empty LRAT reaches EOF without deriving the empty clause, paying for input, [`load_cnf`, `dimacs`, `decimal`](../isabelle/Lrat/Lrat.thy#L898), pool/table pushes, mark allocation and cleanup. Its `4.606 ms` gap is `44.0%` of the full `10.475 ms` Horn(32769) gap.
- **Proof replay:** Subtracting the empty-proof medians leaves `7.806 ms` native vs `1.937 ms` LLVM (`4.03×`, down from `8.87×`).
- **Growth scaling:** Near-doubling the clause count (`Horn(32769) → Horn(65536)`) scaled time by `1.94×` native and `1.91×` LLVM.
- **Separate sparse-ID growth control:** With unit clauses `1` and `-1`, changing the final empty-clause ID from `3` to `65,536` (hints `[1, 2]`) took `0.540 → 0.903 ms` native (`1.44× → 1.52×` vs LLVM `0.374 → 0.595 ms`), confirming table extension is not the bottleneck.

**Pipe sensitivity.** A separate run used `subprocess.run(input=frame, stdout=PIPE, stderr=PIPE)` on CPUs `{2, 3}`, 3 warm-ups and 31 alternating pairs per case. In table order the medians were `8.156 / 3.420`, `14.677 / 5.184`, `1.895 / 0.891`, and `31.440 / 11.091 ms` (`2.38×`, `2.83×`, `2.13×`, `2.83×`).

## What survives optimization

`lambek_extract --opt` invokes `Passes.fullOptProg` (`algOptProg ∘ concMemOptProg ∘ localOptProg ∘ structOptProg`), and `lambek_native` also runs `fullOptWithPlan` by default. At the extractor boundary (`.lirt v1`):

| Metric | Unoptimized `.lirt` | Optimized `.lirt` |
|---|---:|---:|
| File bytes | `201,881` | `261,311` |
| Functions | `45` | `45` |
| Direct calls (`call &fn`) | `115` | **`58`** (`-49.6%` via `StructOpt` β-inlining) |
| External calls | `1` | `1` |
| Join definitions (`jp`) / jumps (`jmp`) | `87` / `193` | `108` / `284` |
| Switches | `101` | `153` |

The emitted `.ll` (`258,828 B`) has `45` internal definitions, `59` `call fastcc` sites (down from `116`), `120` conditional branches, `177` switches, and `1` `llvm.trap` (unreachable stub).

| Linked image | ELF type | File bytes | `.text` bytes | `fn_N` symbols | Calls between `fn_N` bodies / all calls |
|---|---|---:|---:|---:|---:|
| Native x86-64 | `DYN`, static PIE | `32,920` *(was `37,776`)* | `29,833` *(was `34,960`)* | `45` | `59` / `151` *(was `115` / `171`)* |
| LLVM x86-64 | `EXEC`, static | `13,008` *(was `11,808`)* | `10,583` *(was `9,728`)* | `8` | `13` / `68` |
| Native AArch64 | `DYN`, static PIE | `26,552` *(was `32,104`)* | `23,468` *(was `29,284`)* | `45` | — |

Native x86-64 `.text` shrunk by `14.7%` (`34,960 → 29,833 B`, now `2.82×` LLVM `.text` vs `3.59×` before), and native AArch64 `.text` shrunk by `19.9%` (`29,284 → 23,468 B`). LLVM retains 8 standalone functions (`fn_0`, `fn_11`, `fn_14`, `fn_15`, `fn_29`, `fn_35`, `fn_43`, `fn_44`), inlining the rest.

## Executed instructions and hot paths

Guest instruction counts were collected with `qemu-x86_64-static -d exec,nochain,in_asm` (QEMU 11), concatenating `OBJD-T` hex chunks to determine exact translation-block byte spans, normalizing PIE addresses by `_start`, and weighting disassembled `objdump` instructions inside each half-open block span by `Trace` visit counts. All timings above ran on bare-metal host silicon.

| Horn(32769), complete run | Pre-opt Native | **Current Native** | Current LLVM | Native Delta |
|---|---:|---:|---:|---:|
| **Guest instruction appearances** | `193,270,071` | **`98,461,996`** | `29,474,927` | **`-49.1%`** (`3.34×` vs LLVM) |
| **Calls between numbered functions** | `3,578,685` | **`868,375`** | `32,778` | **`-75.7%`** |
| **Explicit scalar `mov` loads from `[rsp+…]`** | `16,150,362` | **`8,634,461`** | `1,130,530` | **`-46.5%`** |
| **Explicit scalar `mov` stores to `[rsp+…]`** | `12,920,537` | **`7,307,366`** | `376,855` | **`-43.4%`** |
| **Register-to-register `mov`** | `28,834,540` | **`13,127,158`** | `2,028,092` | **`-54.5%`** |
| **Conditional / unconditional jumps** | `13.81M` / `14.59M` | **`12.17M` / `3.47M`** | `6.68M` / `0.36M` | `-11.9%` / **`-76.3%`** |
| **Adjacent identical `movzx`** | `7,243,617` | **`0`** | `0` | **`-100.0%`** |

On `PHP(7,6)`, native instruction appearances dropped from `19,515,725 → 9,852,571` (`-49.5%`) vs LLVM's `2,566,465` (`3.84×`), with `94,716` inter-function calls (vs `2,208` LLVM), `1,053,176` stack loads (`79,000` LLVM), `899,266` stack stores (`21,168` LLVM), and `0` duplicate `movzx`.

### Hot-function breakdown (exclusive counts)

| Native ID & Entry PC | Source Function | Horn(32769) Insns (Current / Pre-opt) | PHP(7,6) Insns (Current / Pre-opt) |
|---|---|---:|---:|
| `fn_25`, `3889` | `Lrat.decimal` | `20,736,875` / `28,211,067` (`-26.5%`) | — |
| `fn_16`, `2ba9` | [`Lrat.leb`](../isabelle/Lrat/Lrat.thy#L330) | `18,727,432` / `39,736,122` (`-52.9%`) | `2,269,065` / `4,391,914` (`-48.3%`) |
| `fn_12`, `24c9` | `Lrat.skip_ws` | `9,306,622` | — |
| `fn_15`, `2719` | `Lrat.dimacs` | `8,126,597` / `14,581,968` (`-44.3%`) | — |
| `fn_0`, `6a9` | `Lrat.entry_lrat` | `6,882,431` | `917,707` |
| `fn_35`, `4f29` | [`Lrat.chain`](../isabelle/Lrat/Lrat.thy#L382) | `5,095,424` / `7,372,800` (`-30.9%`) | `1,376,053` / `1,972,070` (`-30.2%`) |
| `fn_39`, `5e99` | `Lrat.infer` | `4,440,064` / `6,946,816` (`-36.1%`) | `1,547,005` / `2,386,752` (`-35.2%`) |
| `fn_42`, `6dd9` | [`Lrat.probe`](../isabelle/Lrat/Lrat.thy#L298) | `3,751,913` / `9,289,644` (`-59.6%`) | `1,885,730` / `5,219,609` (`-63.9%`) |

On Horn(32769), `decimal` (`fn_25`), `leb` (`fn_16`), `skip_ws` (`fn_12`), and `dimacs` (`fn_15`) account for `57.8%` of native instructions. On PHP(7,6), `leb` (`fn_16`), `probe` (`fn_42`), `infer` (`fn_39`), and `chain` (`fn_35`) account for `71.8%`. LLVM folds `decimal`/`skip_ws` into `fn_15` (`16.18M` Horn insns) and `leb`/`infer`/`probe`/`stamp` into `fn_35` (`5.76M` Horn / `1.89M` PHP insns).

### Inside the hot LEB loop (`fn_16` native vs `fn_35` LLVM)

Disassembly (`objdump -d -Mintel --no-show-raw-insn`) of the entry and first iteration of `Lrat.leb` (`fn_16` native) alongside LLVM's inlined loop in `fn_35`:

```text
native fn_16 (0x2ba9, frame 0x30 B)   LLVM fn_35 (inlined LEB loop)
2be0: xor    r10d,r10d                201e88: cmp    r12,rbp
2be3: mov    rcx,r13                  201e8b: jae    202113 <fn_35+0x323>
2be6: cmp    rcx,r10                  201e91: movzx  r10d,BYTE PTR [rbx+r12*1]
2be9: sete   cl                       201e96: mov    ecx,r10d
2bec: movzx  ecx,cl                   201e99: and    r10d,0x7f
2bef: cmp    rcx,0x0                  201e9d: test   cl,cl
2bf3: jne    2cdc <fn_16+0x133>       201e9f: js     201eb0 <fn_35+0xc0>
2bf9: cmp    rdx,r12                  201ea1: inc    r12
2bfc: jae    2cdc <fn_16+0x133>       201ea4: test   r10,r10
2c02: cmp    rdx,rsi
2c05: jae    2c15 <fn_16+0x6c>
2c0b: movzx  r14d,BYTE PTR [rdi+rdx*1]
2c10: jmp    2c18 <fn_16+0x6f>
2c15: mov    r14,rbx
2c18: mov    r15,r14
2c1b: and    r15d,0x7f
2c22: push   rcx
2c23: mov    rcx,r9
2c26: shl    r15,cl
2c29: pop    rcx
2c2a: or     r8,r15
```

All small-helper calls (`fn_9` Boolean negation), adjacent duplicate `movzx` instructions, and inner-loop stack spills from the pre-optimization profile are now gone (`fn_16`'s loop variables stay completely in registers with a `.p2align 4`-aligned header at `2be0`).

## Remaining optimization opportunities

1. **Inline medium loop-calling helpers (`leb`, `decimal`, `probe`, `infer`):** `StructOpt.inlineLeaf` eliminated half of static direct calls (`115 → 58`) and `75.7%` of dynamic calls, but still skips looping/non-leaf helpers (`leb`, `decimal`, `probe`, `infer`). Inlining `probe` into `infer` and `infer`/`leb` into `chain` (or bounded loop-unrolling `leb` at fuel 5) would eliminate most of the remaining `868K` calls and `15.9M` stack transfers (`chain`/`infer`/`dimacs` call-boundary spills).
2. **Fuse zero-comparison flags in `ISel`/`Lower` (`2be0..2bf3`):** `fuel == 0` still materializes `sete cl; movzx ecx, cl; cmp rcx, 0; jne` (`6` instructions) instead of `test r13, r13; je` (`2` instructions).
3. **Eliminate secondary bounds check on `RoBytes.getByte` (`2bf9..2c15`):** `fn_16` checks `rdx < r12` (EOF) and immediately checks `rdx < rsi` (buffer bounds, where `r12 == rsi`) plus a dead zero-fallback arm (`2c15: mov r14, rbx`). Carrying the equality/bounds fact across the branch (`AlgOpt` path-fact propagation or certified `DeadArmBundle`) removes the duplicate check and fallback jump.
4. **Shift-register allocation / `rcx` affinity (`2c22..2c29`):** Baseline x86-64 without `FeatBmi2` wraps variable shifts in `push rcx; mov rcx, r9; shl r15, cl; pop rcx` (`4` instructions + 2 stack touches per byte). Giving shift-count virtual registers `rcx` preference in `RegAlloc` (or unrolling `leb` with constant shifts `0, 7, 14, 21, 28`) eliminates this overhead without needing BMI2.

## Reproduction

From the repository root with `T` set to the `Lrat.thingol` export (SHA-256 `c0fb0020fc69258b6491d85a67d1bee8838d82f43fdcafa8e85efe020f849fbe`):

```sh
R=$PWD
B=$R/.lake/build/bin
LD="$(lean --print-prefix)/bin/ld.lld"
cd "$(mktemp -d)"
"$B/lambek_extract" --thingol "$T" --entry Lrat.entry_lrat --emit lirt --out entry_lrat_unopt.lirt
"$B/lambek_extract" --thingol "$T" --entry Lrat.entry_lrat --opt --emit lirt --out entry_lrat.lirt
"$B/lambek_extract" --thingol "$T" --entry Lrat.entry_lrat --opt --emit ll --out entry_lrat.ll
"$B/lambek_native" --arch x86_64 entry_lrat.lirt -o entry_lrat.x86_64
"$B/lambek_native" --arch aarch64 entry_lrat.lirt -o entry_lrat.aarch64
clang --target=x86_64-unknown-linux-gnu -O3 -mcx16 -c entry_lrat.ll -o entry_lrat.o
clang --target=x86_64-unknown-linux-gnu -c "$R/runtime/llvm_rt_x86_64.s" -o rt.o
"$LD" --static -nostdlib -m elf_x86_64 entry_lrat.o rt.o -o entry_lrat.llvm
```

See [isabelle_lrat_bench_report.md](isabelle_lrat_bench_report.md) for the full 8-implementation benchmark across all 12 valid frames and 20 adversarial mutations.
