# Where the native LRAT checker spends its instructions

**Horn(32769) took 35.135 ms native and 4.930 ms LLVM, a 7.13× gap with file-backed stdin.** With a pipe the ratio was 4.71×. In an independent instruction trace of the same file, native executed 6.65× as many x86 instructions. About half the wall-time difference was already present with the proof removed.

Start with inlining and loop transfers. On a two-byte positive hint that propagates a binary clause, the native checker executes 12 calls and 149 explicit stack accesses. LLVM executes zero calls and five stack accesses. Both still check that the input bytes, clause, literals and marks are accessible.

## Measurements

Intel Core i7-9750H, Linux x86-64, Clang 23.1.5, LLD 23.1.1, CaDiCaL 2.1.2. I timed the ELF directly with Python `perf_counter_ns` around `subprocess.run`, including launch, input, allocation and exit. I rewound preframed files before starting the timer, pinned the harness and children to logical CPU 4, alternated backend order each round and reversed workload order every two rounds. Four warm-up rounds preceded 31 measured rounds. Values are median milliseconds with interquartile ranges. Ratios divide medians. Every invocation checked the exit code.

| Input | CNF + proof bytes, excluding header | Exit | Native ms [Q1, Q3] | LLVM ms [Q1, Q3] | Ratio |
|---|---:|---:|---:|---:|---:|
| Same Horn CNF, empty proof | 469,328 + 0 | 1 | 18.424 [17.56, 22.01] | 3.045 [2.86, 4.76] | 6.05× |
| Horn(32769) | 469,328 + 401,213 | 0 | 35.135 [33.63, 44.35] | 4.930 [4.77, 8.07] | 7.13× |
| CaDiCaL PHP(7,6) | 1,350 + 41,177 | 0 | 3.674 [3.50, 4.70] | 1.000 [0.93, 1.37] | 3.67× |
| Horn(65536) | 960,833 + 827,174 | 0 | 69.853 [67.15, 93.38] | 9.670 [9.36, 17.39] | 7.22× |

- **DIMACS.** Empty LRAT reaches EOF without deriving the empty clause. It still pays for input, [`load_cnf`, `dimacs`, `decimal`](../isabelle/Lrat/Lrat.thy#L898), pool and table pushes, mark allocation and cleanup. Its 15.379 ms gap is 50.9% of the full 30.206 ms gap. `db_pool_push` is a preservation lemma. The executable push is `lin_u32_vec_push`.
- **Proof replay.** Subtracting the empty-proof medians leaves 16.711 vs 1.884 ms (8.87×). This includes reading the extra bytes and growing buffers. The [test generator](../tests/test_isabelle_lrat.py) derives units to the midpoint, deletes premises and finishes with a long chain. The subtraction estimates the incremental cost of the whole workload.
- **CDCL.** Decoding the generated binary proof gives 1,099 additions, 6,226 learned literals, 16,729 hints and 327 deletion records removing 872 IDs. The short runtime makes fixed costs important. The trace below shows a shift from decimal parsing to clause evaluation.
- **Growth.** Near-doubling the clause count scaled time by 1.99× native and 1.96× LLVM. The literal pool starts with capacity equal to the frame length. On Horn(32769) both traces reached `rt_alloc_aligned` nine times, including four calls from `fn_43` (input reserve) and one from `fn_44` (table reserve). Reallocation on every push cannot explain this gap.
- **Separate growth control.** With just unit clauses `1` and `-1`, change the final empty-clause ID from 3 to 65,536, keeping hints [1, 2]. The 33- and 35-byte frames took 0.495 → 1.041 ms native and 0.386 → 0.556 ms LLVM. [`extend_table` and `install`](../isabelle/Lrat/Lrat.thy#L665) reserve once and fill the gap with inactive slots. This exercises sparse growth without a long decimal or propagation loop.

**Pipe sensitivity.** A separate run used `subprocess.run(input=frame, stdout=PIPE, stderr=PIPE)` on CPUs {2, 3}, three warm-ups and 31 alternating pairs per case. In table order the medians were 24.698 / 6.339, 50.116 / 10.636, 5.906 / 1.791 and 100.841 / 20.995 ms (3.90×, 4.71×, 3.30×, 4.80×). Short reads can trigger more iterations of the checker's zero-fill/read loop. Affinity and scheduling also differ, so these runs do not measure a pure pipe surcharge. No run includes Python CLI startup, extraction or solving.

## What survives optimization

The [Isabelle frontend](../lean/LambekExtract/Isabelle/Frontend.lean) invokes [`Passes.optProg`](../lean/LambekSpec/Passes/Pipeline.lean#L8357) for `--opt`. This composes `localOptProg` (`pureProp`, `deadPureDCE`, renumbering) with `memOptProg`. [`compileNative`](../lean/LambekBackend/Native/V5.lean#L198) also runs the pipeline by default before selection. The following comparison is at the extractor boundary.

| Serialized LambekIR | Unoptimized | Optimized |
|---|---:|---:|
| File bytes | 212,882 | 212,491 |
| Functions | 45 | 45 |
| Total `Expr` nodes | 2,133 | 2,124 |
| `step` (pure / memory / ghost) | 1,355 (626 / 464 / 265) | 1,348 (619 / 464 / 265) |
| `loop` / `contLoop` | 23 / 29 | 23 / 29 |
| `jp` / `jmp` / `ret` | 87 / 193 / 120 | 87 / 192 / 120 |
| `call` (direct / external) | 116 (115 / 1) | 116 (115 / 1) |
| `branch` / `trap` | 210 / 0 | 209 / 0 |
| `brLt` / `brLe` / `brTakeBytes` / `brUnconsLen` | 24 / 9 / 5 / 14 | 24 / 9 / 5 / 14 |
| `brNz` / `brDivLen` / `brAligned` / `brPoolCastPod` | 16 / 5 / 4 / 1 | 15 / 5 / 4 / 1 |
| `brSwitch` / `brOpenPack` / `brAllocCell` | 101 / 24 / 7 | 101 / 24 / 7 |

Count whitespace-delimited constructor tokens in the v1 text format. Total nodes sum steps, calls, join definitions, jumps, loops, continuations, returns and branches. The other [`Expr` constructors](../lean/LambekSpec/Syntax.lean) are absent. The 52 index, byte and length branches remain. Some source comparisons also become ALU operations feeding switches. The seven removed pure steps, one `brNz` and one jump are in `fn_0`. No helper calls disappear. The emitted `.ll` has 45 internal definitions, 116 `call fastcc` sites including the entry wrapper, 84 conditional branches, 125 switches and zero calls to `llvm.trap`.

| Linked image | ELF type | File bytes | `.text` bytes | `fn_N` symbols | Calls between `fn_N` bodies / all calls |
|---|---|---:|---:|---:|---:|
| Native x86-64 | DYN, static PIE | 37,776 | 34,960 | 45 | 115 / 171 |
| LLVM x86-64 | EXEC, static | 11,808 | 9,728 | 6 | 9 / 62 |
| Native AArch64 | DYN, static PIE | 32,104 | 29,284 | — | — |

The native x86 text is 3.59× larger. LLVM retains only IDs 0, 15, 29, 35, 43 and 44. The 39 missing standalone helpers reflect inlining and dead-function elimination. Static call differences also include duplication at specialized sites. Both x86 images contain two runtime `ud2` instructions, outside the checker functions. **No measured inner loop branches to a trap.** Out-of-range operations can yield zero, skip a write or reject the proof.

## Executed instructions and hot paths

I used QEMU x86-64 11.1.3 solely for guest instruction traces. All timings above ran on the host. For each translated block I matched the `in_asm` bytes to the ELF, normalized PIE addresses by the first `_start` PC, then weighted the corresponding `objdump` instructions by `exec,nochain` visits. This counts instruction appearances in executed blocks. A `rep stos` counts once per appearance regardless of how many bytes it writes. These counts do not measure cycles, retired micro-ops, cache misses or branch predictions.

| Horn(32769), complete run | Native | LLVM |
|---|---:|---:|
| Guest instruction appearances | 193,270,071 | 29,070,989 |
| Calls between numbered functions | 3,578,685 | 32,774 |
| Explicit scalar `mov` loads from [rsp+…] | 16,150,362 | 1,515,504 |
| Explicit scalar `mov` stores to [rsp+…] | 12,920,537 | 606,243 |
| Register-to-register `mov` | 28,834,540 | 1,548,229 |
| Conditional / unconditional jumps | 13,809,513 / 14,594,609 | 6,851,867 / 524,126 |
| Second of two identical adjacent `movzx` | 7,243,617 | 0 |

### Mapping source to the ELF

Match `func N` to `@fn_N` in the emitted LLVM IR and `fn_N` in `nm -nS`. Use the call graph, constants and operand widths to identify the source operation. File order alone is misleading, e.g. ID 9 precedes ID 7. The counts here are exclusive, so a caller excludes all instructions in its callees.

| Native ID and entry PC | Source and identifying evidence | Horn(32769) | PHP(7,6) |
|---|---|---:|---:|
| 16, `354a` | [`leb`](../isabelle/Lrat/Lrat.thy#L330), mask 127, shifts by 7, fifth-byte test at 28 | 39,736,122 | 4,391,914 |
| 25, `4397` | `decimal`, ×10, −48, limit 2,147,483,647 | 28,211,067 | 67,821 |
| 15, `2dcb` | `dimacs`, calls `skip_to` (11) and `number_at` (14), pushes u32 literals and u64 descriptors | 14,581,968 | 63,988 |
| 42, `80c5` | [`probe`](../isabelle/Lrat/Lrat.thy#L298), two indexed u32 loads and a generation comparison | 9,289,644 | 5,219,609 |
| 35, `60b4` | [`chain`](../isabelle/Lrat/Lrat.thy#L382), decodes a token then calls `infer` (39) | 7,372,800 | 1,972,070 |
| 39, `6fee` | `infer`, splits packed offset and count, calls 42 and `stamp` (37) | 6,946,816 | 2,386,752 |

On Horn, IDs 16, 25 and 15 together with `skip_ws` (12), `space_byte` (13) and `digit_byte` (24) account for **60.6%** of native instructions. On PHP, 42, 16, 39 and 35 account for **71.6%**. The PHP totals are 19,515,725 vs 2,865,760. LLVM folds decimal parsing into 15 and the hint decoder, inference, probe and stamp into 35. The LLVM `fn_35` alone accounts for 2,153,491 PHP instructions.

### Matched iterations

For exact path lengths I retained the ordered block trace of `horn(128)` (129 clauses), which has both one- and two-byte tokens. Each pair below follows one observed path, including any calls through their returns, until the next iteration or unrolled byte. N / L means native / LLVM. Rows overlap.

| Work per iteration | Instructions N / L | Stack loads N / L | Stack stores N / L | Calls N / L | Register moves N / L | Unconditional jumps N / L |
|---|---:|---:|---:|---:|---:|---:|
| Decimal digit, more input | 114 / 20 | 2 / 2 | 1 / 0 | 3 / 0 | 14 / 0 | 8 / 0 |
| First LEB byte, continuation bit set | 106 / 10 | 5 / 2 | 4 / 0 | 1 / 0 | 14 / 1 | 12 / 0 |
| Already marked literal, another literal follows | 84 / 17 | 7 / 0 | 3 / 0 | 0 / 0 | 12 / 0 | 11 / 0 |
| Two-byte positive hint, binary clause, propagate unit | 753 / 109 | 83 / 5 | 66 / 0 | 12 / 0 | 128 / 10 | 56 / 2 |
| Space, two-digit positive DIMACS literal, push | 692 / 121 | 53 / 7 | 37 / 1 | 16 / 0 | 104 / 3 | 53 / 3 |

Stack columns count explicit `[rsp]` and `[rsp+…]` reads and writes, including comparisons. They exclude `lea`, implicit push/pop effects, incoming `[rbp+…]` arguments and results via other pointers. They include spills, temporary copies, ABI traffic and saves. A disassembler cannot classify every stack reference as an allocator spill. Register moves count plain `mov reg,reg` only. For the whole-program table I restricted stack counts to scalar `mov` for direct comparison.

The inclusive PC endpoints below specify the paths in table order. Follow taken control flow, including calls, between endpoints. The two-byte binary-clause path occurred 64 times in each trace.

| Path | Native PCs | LLVM PCs | Bounds and capacity tests on this path |
|---|---|---|---|
| Digit | `43c8…448d` | `201305…20136c` | Native tests EOF and then `i < len` at `452e`. LLVM tests the end at the latch. One extra read guard given the cursor invariant. |
| LEB | `3580…366a` | `201ca8…201cd0` | Two tests of the same byte index vs one. LLVM unrolls the bounded decoder. |
| Probe | `80fd…81fc` | `201e18…201e16` via `201e10` | Two checks on each side, pool and mark index. Neither follows from the other. |
| Hint | `61d4…64c4` | `201ca8…201ca2` via `201c9f` | Native tests two byte indices twice each, the table index twice, four probe indices and one stamp index. LLVM tests each once, 11 vs 8 in total. |
| DIMACS | `2e56…30ad` | `2011e0…2012e8` | Native checks spare capacity at `3186` and again at `30b2`, LLVM once at `2012af…2012c5`. The two whitespace-loop reads and three decimal reads also have secondary native guards. |

### The most expensive Horn function

Here is the start of the continuation path from `objdump -d -Mintel --no-show-raw-insn`. The native column follows executed caller blocks, omitting the five instructions inside Boolean negation `fn_9`. The LLVM column continues into the second byte. Addresses are hexadecimal.

```text
native fn_16                          LLVM fn_35
3580: xor    eax,eax                  201ca8: cmp    r12,QWORD PTR [rsp+0x18]
3582: mov    rax,QWORD PTR [rsp+0x30]  201cad: jae    201f39 <fn_35+0x339>
3587: xor    r10d,r10d                201cb3: mov    rax,QWORD PTR [rsp+0x10]
358a: cmp    rax,r10                  201cb8: movzx  r11d,BYTE PTR [rax+r12*1]
358d: sete   al                       201cbd: mov    r10d,r11d
3590: movzx  eax,al                   201cc0: and    r10d,0x7f
3593: movzx  eax,al                   201cc4: test   r11,r11
3596: jmp    37bf <fn_16+0x275>       201cc7: je     201d9a <fn_35+0x19a>
37bf: cmp    rax,0x0                  201ccd: test   r11b,r11b
37c3: je     37ce <fn_16+0x284>       201cd0: jns    201da3 <fn_35+0x1a3>
37ce: mov    rax,r12                  201cd6: lea    rcx,[r12+0x1]
37d1: mov    r10,r13                  201cdb: cmp    rcx,QWORD PTR [rsp+0x18]
37d4: cmp    r10,rax                  201ce0: jae    201f39 <fn_35+0x339>
37d7: setb   r10b                     201ce6: mov    rax,QWORD PTR [rsp+0x10]
37db: movzx  r10d,r10b                201ceb: movzx  edx,BYTE PTR [rax+rcx*1]
37df: mov    rax,r10                  201cef: mov    esi,edx
37e2: movzx  edi,al                   201cf1: and    edx,0x7f
37e5: call   1e2a <fn_9>              201cf4: shl    edx,0x7
37ea: jmp    359b <fn_16+0x51>        201cf7: or     r10,rdx
359b: cmp    rax,0x0                  201cfa: test   sil,sil
359f: je     35aa <fn_16+0x60>        201cfd: je     201d97 <fn_35+0x197>
35aa: jmp    3756 <fn_16+0x20c>       201d03: js     201d0d <fn_35+0x10d>
3756: cmp    r13,r12
3759: jae    3793 <fn_16+0x249>
```

At `37d4` the native decoder computes `i < len`, calls negation, then at `3756` compares the same values again. The emitted `.ll` contains the same `icmp ult i64 %t9, %t8` at lines 2244 and 2260. LLVM retains one guard per byte. Native then executes three address calculations at `377d…3786` before the byte load. LLVM loads the first byte at `201cb8` and uses an immediate shift at `201cf4`. Its constant shift replaces native variable-shift setup, including a push and pop of RCX.

### Which stack transfers are provably avoidable?

[`NativeLower.edgeMoves`](../lean/LambekBackend/Native/Lower.lean#L648) passes `overlap = true` to `sendValues`. Register shuffles already filter identities. Non-register sources can go through staging slots even when source and destination are identical. In `leb`, `3651…3660` copies `[rsp+0x28] → r11 → [rsp+0x40] → r11 → [rsp+0x28]`. This leaves the accumulator unchanged. The following store at `3665` really updates fuel.

| Backedge in the native Horn(32769) trace | Executions | Explicit stack loads / stores per edge | Moves returning unchanged values to the same slot |
|---|---:|---:|---:|
| `leb` at `3651…366a` | 204,610 | 2 / 3 | 4 |
| `dimacs` literal at `2fdd…30ad` | 65,536 | 14 / 15 | 24 |
| `chain` at `6406…64c4` | 49,152 | 8 / 15 | 16 |

These three edges alone execute **3,177,736** such moves. In `dimacs`, six of seven staged sources return to the same offset. In `chain`, all four do. LLVM has no such round trip on the matched latches. A separate cost in `chain` is the call to `infer` at `6304`, followed by twelve consecutive loads of its result at `6309…6361`. The caller reserves 0x220 bytes and the callee 0x200. LLVM's `fn_35` reserves 0x38 bytes besides its pushes.

## Ranked experiments

The speedups below are **instruction-based sensitivity estimates** for Horn(32769). No backend changes were made. To compare opportunities consistently, suppose a pass removes half of a measured instruction population W and average cost per instruction stays fixed. The resulting factor is `193270071 / (193270071 − W/2)`. The 50% is a scenario assumption. Some operations must remain, and eliminating calls can expose more simplifications. The populations overlap and the factors cannot be multiplied. Validate each change by rerunning both Horn and PHP and checking V1–V5.

| Rank | Experiment | Measured basis for W | Scenario |
|---|---|---|---:|
| 1 | Inline small direct helpers, then specialize hot loop calls | 29,214,796 instructions in IDs 9, 13, 17, 18, 23, 24, 28, 32 plus 2,661,157 calls to them | 1.090× |
| 2 | Coalesce loop homes and eliminate redundant spill transfers | 26,949,152 excess scalar `mov` stack accesses vs LLVM | 1.075× |
| 3 | Fuse comparisons with branches, remove redundant extensions and jump chains | 7,243,617 duplicate extensions, three other instructions in each of 3,730,873 `setcc/movzx/movzx/cmp/jcc` sequences, 900,742 unconditional jumps targeting another jump | 1.053× |
| 4 | Lower contiguous fill loops to a bulk operation | 983,040 iterations of the 11-instruction input clear at `743…772` | 1.029× |
| 5 | Erase proved redundant guards | 1,116,306 candidate repeated tests across five sites, budgeting only one compare and one branch each | 1.006× |

1. **Inlining.** Start before [ISel](../lean/LambekBackend/Native/ISel.lean#L489) with an expansion budget, rerun local simplification and verify the transformed program. Negation alone has 1,067,150 entries. Then specialize `leb` at fuel 5 and expose the `chain → infer → probe` path to remove wide result transfers. Keep the error exits and linear capability flow. PHP is the best probe for the latter change.
2. **Register allocation and lowering.** Prefer matching homes in [RegAlloc](../lean/LambekBackend/Native/RegAlloc.lean), then filter identity spill transfers in `NativeLower.edgeMoves` before staging. Respect overlapping ranges and rematerialization dependencies. Stage cycles as needed. Check spill and allocation validation, shrink wrapping and V5 physical replay. The measured same-slot copies are a narrower initial target than the full stack difference.
3. **Selection and layout.** Match single-use comparisons feeding two-way switches in `ISel.expr`. Preserve the condition directly for [`NativeLower.dispatch`](../lean/LambekBackend/Native/Lower.lean#L1264). Remove dead address and split-length calculations after selection, preserving dependency and ordering edges. Prefer fallthrough at join points. Inspect `43c8…43db` and `375f…378a` after the change.
4. **Fill.** Recognize unit-stride initialization before the read and retain the initialization semantics on short reads and EOF. LLVM calls the freestanding [runtime](../runtime/llvm_rt_x86_64.s) `memset` 15 times at `202043`, using `rep stos` at `2036fd`. Compare wall time separately because a repeated instruction can do substantial work.
5. **Certification.** The five candidate sites are `skip_ws` (`2c06`, 196,618), `decimal` (`4531`, 436,554), `leb` (`3759`, 368,446), `dimacs` (`30b2`, 65,536) and the table test pair in `infer` (`75cd` / `7081`, 49,152). In `infer`, preserve the initial checked lookup and use its zero fallback or propagate the branch fact to simplify the subsequent test. The first lookup itself can fail on untrusted input.

A branch-certificate design (C0) would bind `DeadArmCert` to the optimized program by function, structural `BranchPath`, condition and live arm. Prove the second `brLt` unreachable on its failure arm in `leb` and `skip_ws` directly from the first check. For `decimal`, first establish the cursor invariant `i ≤ len` across the loop. The spare-slot case needs C1's `brUnconsLen` extension. Today's [`finishBranch`](../lean/LambekBackend/Native/ISel.lean#L465) relies on `knownArm` and constants. A checked plan would bypass dead test setup before selection, permitting longer scheduling segments. C3 would let [`MemOpt.draft`](../lean/LambekSpec/Passes/MemOpt.lean#L1864) retain facts across certified memory-pure branches and enrich `RichFacts`. C4 could automate local arithmetic obligations. Keep all original checks on missing or rejected evidence. Trace frequency alone never proves a dead arm.

## Reproduction

The pre-exported `Lrat.thingol` had SHA-256 `c0fb0020fc69258b6491d85a67d1bee8838d82f43fdcafa8e85efe020f849fbe`. From the repository root, set `T` to its absolute path and use a temporary working directory. The pinned Lean toolchain provided `ld.lld` and `cadical`.

```bash
set -e
R=$PWD
B=$R/.lake/build/bin
E=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin
cd "$(mktemp -d)"
extract=("$B/lambek_extract" --thingol "$T" --entry Lrat.entry_lrat)
"${extract[@]}" --emit lirt --out entry_lrat_unopt.lirt
"${extract[@]}" --opt --emit lirt --out entry_lrat.lirt
"${extract[@]}" --opt --emit ll --out entry_lrat.ll
for arch in x86_64 aarch64; do
  "$B/lambek_native" --arch "$arch" entry_lrat.lirt -o "entry_lrat.$arch"
done
"$B/lambek_llvm" entry_lrat.lirt --target x86_64 -o compare.ll
cmp entry_lrat.ll compare.ll
clang --target=x86_64-unknown-linux-gnu -O3 -mcx16 -c entry_lrat.ll -o entry_lrat.o
clang --target=x86_64-unknown-linux-gnu -c "$R/runtime/llvm_rt_x86_64.s" -o rt.o
"$E/ld.lld" --static -nostdlib -m elf_x86_64 entry_lrat.o rt.o -o entry_lrat.llvm
for elf in entry_lrat.x86_64 entry_lrat.llvm; do
  readelf -WS "$elf"
  nm -nS "$elf"
  objdump -d -Mintel --no-show-raw-insn "$elf" > "$elf.dis"
done
```

Generate files with the existing harness and no Isabelle process. Horn labels count clauses, so the argument to `horn` is one smaller.

```bash
PYTHONPATH="$R/tests" python3 -B - <<'PY'
from pathlib import Path
import test_isabelle_lrat as t
for n in (128, 32768, 65535):
    cnf, proof = t.horn(n)
    Path(f"h{n+1}").write_bytes(t.frame(cnf, proof))
    if n == 32768:
        Path("parse").write_bytes(t.frame(cnf, b""))
cnf, _ = t.pigeonhole(6)
Path("php").write_bytes(t.frame(cnf, t.solve(t.find_cadical(), Path.cwd(), cnf)))
for cid in (3, 65536):
    cnf = t.dimacs(1, [(1,), (-1,)])
    Path(f"gap{cid}").write_bytes(t.frame(cnf, t.add(cid, [], [1, 2])))
PY
```

For the path samples, run `qemu-x86_64-static -d exec,nochain,in_asm -D trace ./entry_lrat.x86_64 < h129` and repeat for LLVM. For full workloads, stream stderr and aggregate by guest PC to avoid very large logs. Concatenate consecutive `OBJD-T` hex chunks for each translation, use the PC between the first two slashes in each `Trace` line and count disassembled PCs in the half-open block byte interval. Native file offsets equal normalized PCs. For this LLVM link subtract `0x201000` from the virtual address for the file offset.

The optimized `.ll` matched `lambek_llvm` byte for byte. The [CLI](../tools/isabelle_lrat_check.py) built identical x86 images and an identical native AArch64 image. Both x86 images passed the harness's small valid and malformed cases. The CLI file-pair self-test passed on both architectures with both backends, using QEMU for AArch64.
