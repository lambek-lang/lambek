<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/social-preview-dark.png">
  <source media="(prefers-color-scheme: light)" srcset="assets/social-preview-light.png">
  <img alt="Lambek — Proofs in. Bare-metal out." src="assets/social-preview-light.png">
</picture>

# Lambek

Research preview. Maintained and accepting contributions!

Lambek is a formally verified, GC-free, zero-reference-counting systems compiler
stack built in Lean 4. It targets bare-metal and freestanding native execution
with zero hidden allocations, copies, or destructors, combining a minimal
categorical intermediate representation (**LambekIR**) with a standalone
proof-checking waist (**LambekKernel**).

See [SPEC-LAMBEK-IR.md](SPEC-LAMBEK-IR.md) for the self-contained normative
specification and machine-checked Lean interfaces.

## TCB and Limitations

Lambek is an early research preview with much left to do, and there are still a
lot of performance optimizations left on the table across the optimizer,
register allocator, and native backends.

- **Proved end-to-end to machine code:** Closed, single-threaded, scalar x86-64
  Linux ELFs (`compileNativeElfCertified`) are proved correct against
  Anthropic's `x86-model` (`X86.User.Linux.Correct`) via post-link translation
  validation — taking the native compiler, register allocator, and ELF linker
  out of the TCB on that path (assuming an eager, non-demand-paged host
  allocator and allowing honest `ENOMEM`/stack-guard aborts).
- **Proved at the IR / validator level, not yet to hardware binaries:**
  Concurrency/weak-memory (`ConcMachine`, DRF, placement independence, parallel
  determinism), SIMD, `aarch64` / `armv6` / `thumbv8m` / `riscv32`, LLVM, Wasm,
  and the non-`Solo` runtime stubs (`clone`/`futex`, non-x86 runtimes).
- **Unverified (in the TCB or oracle layer):**
  - **Frontends & extractors:** Lean 4, Isabelle/HOL, and `.lbk` extractors are
    not yet certifying (no proof yet that source semantics match extracted
    LambekIR; `.lbk` is still M0-sized). Emitted optimization certificates
    (`.kexp`) are re-checked against the exact extracted IR.
  - **Standalone `LambekKernel`:** Audited for axiom shapes, 33 magic-reducer
    hashes, and `--spec-hash` pinning, but not itself proved sound against
    Lean's metatheory.
  - **Host trust:** Lean 4.36's kernel (TCB proofs use standard
    `{propext, Classical.choice, Quot.sound}` with computable `Quot`-free defs
    and zero `sorry`/`unsafe`/`partial`), `x86-model`, the `lambek`
    CLI/ELF/runtime glue, and Linux/hardware.

## Architecture

Lambek is structured as a **dual hourglass**:

- **Program frontends**
  - **`.lbk` (`LambekLang`)**: Surface systems language with explicit linear
    capability rails (`#`/`##`) and a predicative constructive simple type
    theory (**`pSTT`**) proof checker.
  - **Lean 4 (`LambekExtract`)**: Extracts pure 0-RC Lean 4 (`LCNF .base`)
    directly into LambekIR.
  - **Isabelle/HOL (`LambekExtract/Isabelle`, `isabelle/`)**: Extracts
    Isabelle/HOL `Thingol` definitions into LambekIR.
- **Program waist (`LambekIR` — `LambekSpec`)**
  - Strict 2-sort Benton LNL typing context `Γ ∣ Δ` pairing immutable Cartesian
    SSA values (`ValTy`) with strictly linear 0-bit separating capabilities
    (`CapTy`), plus explicit contraction/weakening (`dupImm`/`dropImm`) for
    eternal (`imm`) capabilities.
  - Canonical positive-dyadic + idempotent `imm` separation algebra (`PCM`),
    unified `PoolMode.{rw, ro}` arenas and reversible read-only borrow pools,
    purely geometric `ContainerLayout`s, existential `PackDecl`s with niche
    elision, and structured Join-Point ANF (`12` `Expr` constructors) preserved
    through register allocation.
  - Single decidable verifier (`verifyProg`), weak-memory `ConcMachine`
    semantics directly over structured `Expr` (collapsing to `RawHeap` under
    `Solo`), certified `RichFacts` metadata, verified concurrent optimization
    passes (`fullOptProg`, `certMemOptProg`), and a proved-bijection canonical
    binary codec (`.lirb`), paired with the human-readable `.lirt` text format
    in `LambekText`.
- **Proof waist (`LambekProof`, `LambekKernel`)**
  - Weakest-precondition reasoning (`RawWP`, `CallWP`), verified VC generation
    (`VCGen`), certified fact bundles (`CertFacts`), and Solo/concurrent
    dead-arm erasure certificates (`ClosedDeadArmBundle`, `ConcDeadArmBundle`).
  - Standalone 0-RC proof checker (`LambekKernel`) auditing `.olean` / `.kexp`
    certificates with explicit axiom policies (`none`, `propext`,
    `constructive`, `std`) and SHA-256 specification pinning.
- **Backends (`LambekBackend`, `LambekOracles`, `LambekEmit`, `runtime/`)**
  - **Validated native compiler (`lambek_native`)**: Targets `x86_64` and
    `aarch64` (`w64`, Linux ELF64 and Darwin arm64 Mach-O), hosted 32-bit Linux
    ARM EABI `armv6` (Raspberry Pi Zero / ARMv6KZ A32), and bare-metal 32-bit
    `thumbv8m` (Cortex-M33) and `riscv32` (Hazard3 RV32IMA+Zba+Zbb),
    using untrusted solvers checked by five decidable validators (`V1`–`V5`)
    and `checkMach`, with bijective/left-inverse ISA & SIMD instruction codecs
    and freestanding syscall / bare-metal runtimes (`runtime/`).
  - **LLVM & Wasm32**: Host LLVM IR emitter (`LambekEmit/EmitLLVM`, consuming
    verified `RichFacts`) and verified-input Wasm32 emitter (`EmitWasm`, direct
    structured `block`/`loop`/`br` with no Relooper).

## Verification & Trusted Computing Base

`LambekCheck` audits every `.lean` file under `LambekSpec`, `LambekBackend`,
and `LambekProof` via a fail-closed directory walk:

- **Axiom & hygiene gate**: Every audited declaration (public, private,
  generated, and test) must stay within standard Lean 4 axioms
  `{propext, Classical.choice, Quot.sound}` — with zero `Mathlib`, `sorry`,
  `admit`, custom `axiom`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
  `native_decide`, user-written `unsafe`/`partial`, or compiled-code overrides
  (`@[implemented_by]`, `@[extern]`, `@[export]`, `@[init]`, `@[builtin_init]`).
- **Computability gate**: Every executable `def` in audited modules must
  satisfy `!Lean.isNoncomputable` and have a `Quot`-free LCNF `.base` body.
- **Key proved results** (see [SPEC-LAMBEK-IR.md §6](SPEC-LAMBEK-IR.md#6-verified-theorems-and-open-obligations)
  for full statements and open obligations):
  - Concurrent memory/type safety (`conc_sound_no_stuck`), trap freedom and
    progress (`conc_trap_free`, `conc_progress`), typed data-race freedom
    (`conc_typed_drf`), single-thread collapse (`conc_solo_collapse`), parallel
    determinism (`par_drf_deterministic_verified`), and placement independence
    (`placement_independent`).
  - Concurrent refinement of the full optimization pipeline (`fullOptProg_refines`,
    `certMemOptProg_refines_conc`), sound VCGen (`vcgen_sound`), and
    Solo/concurrent dead-arm erasure (`concDeadArmPlan_sound`).
  - Native validation (`compileNative_sound`, `compileNativeCertified_sound`,
    `compileNative_zero_ghosts`, `compileNative_zero_lse_aarch64`,
    `compileNative_regdep_zero_barrier_*`), Solo seed lowering soundness
    (`seedX86_conc_solo_sound_verified`), ISA and IR codec round trips, and
    operational `PhysMachineTSO` / `PhysMachineA64` memory-model theorems.
  - **End-to-end x86-64 Linux ELF bridge (`LambekX86Proof`)**: Independently
    audited by `LambekX86Check` against `x86-model`, proving partial and total
    correctness (`lambek_native_elf_correct`) for `compileNativeElfCertified`
    on closed Solo scalar programs.

## Quick Start

Requires Lean `4.36.0` (pinned in [lean-toolchain](lean-toolchain)) and Python 3.

```sh
# Build and run the trusted specification, backend, and proof audit
lake build LambekCheck

# Run the strict source & compiled-module trust scan
python3 tools/check_constructive.py --strict

# Verify SPEC-LAMBEK-IR.md interface excerpts against compiled .olean files
python3 tools/LeanOverview/spec_sync.py --check-scaffold

# Build the unified CLI and standalone tools
lake build lambek lambek_native lambek_lang lambek_vm
```

To build the independent x86-64 ELF machine-code proof audit (requires the
`x86-model` packages configured in [lakefile.toml](lakefile.toml)):

```sh
lake build LambekX86Check
```

To try the self-hosting compiler and all four freestanding Hello World ELFs
(`.lirt`, Lean 4, Isabelle/HOL, and `.lbk`) without installing Lean or Isabelle
locally, use the multi-stage [Dockerfile](Dockerfile) (see
[examples/hello/README.md](examples/hello/README.md) for details):

```sh
docker build -t lambek-selfhost .
docker run --rm lambek-selfhost

# Full optimized 2-stage fixed point (stage0 == stage1 == stage2):
docker build --build-arg SELFHOST_OPT=1 --build-arg SELFHOST_STAGES=2 -t lambek-selfhost .
```

## Repository Layout

| Path | Role |
|---|---|
| [SPEC-LAMBEK-IR.md](SPEC-LAMBEK-IR.md) | Normative LambekIR specification and checked Lean interface excerpts |
| `lean/LambekSpec/` | Core calculus, PCM, verifier, `RawMachine`/`ConcMachine`, soundness theorems, `RichFacts`, verified `Passes`, and `.lirb` binary codec |
| `lean/LambekBackend/` | Target ISA specs & codecs (`x86_64`, `aarch64`, `armv6`, `thumbv8m`, `riscv32`), native validators (`V1`–`V5`, `checkMach`), `SeedX86`/`SeedAArch64`, `EmitWasm`, and `PhysMachineTSO`/`PhysMachineA64` |
| `lean/LambekProof/` | Weakest-precondition logic (`RawWP`/`CallWP`), `VCGen`, `CertFacts`, and Solo/concurrent dead-arm certificates |
| `lean/LambekCheck.lean` | Fail-closed TCB audit covering `LambekSpec`, `LambekBackend`, and `LambekProof` |
| `lean/LambekX86Proof/` & `lean/LambekX86Check.lean` | End-to-end Solo x86-64 Linux ELF proofs against `x86-model` and audit gate |
| `lean/LambekLang/` | `.lbk` frontend and predicative simple type theory (`PSTT`) proof checker |
| `lean/LambekExtract/` & `isabelle/` | Lean 4 LCNF and Isabelle/HOL `Thingol` extractors |
| `lean/LambekKernel/` & `lean/LambekKexp/` | Standalone 0-RC proof kernel and `.kexp` certificate quoting/merging |
| `lean/LambekOracles/`, `lean/LambekEmit/`, `lean/LambekTool/` | Untrusted linkers (ELF64/ELF32/Mach-O/UF2), `EmitLLVM`, parallel compiler driver, and `lambek` CLI |
| `lean/LambekStd/`, `lean/LambekZip/`, `lean/LambekVM/`, `lean/LambekText/`, `lean/LambekFixtureTests/` | 0-RC standard library, verified deflate/inflate benchmark, interpreter/litmus VM, `.lirt` text format, and non-TCB `.lirt` fixture tests |
| `runtime/` | Freestanding Linux (`x86_64`/`aarch64`/`armv6`), Cortex-M, RISC-V, and LLVM runtime bundles |
| `tests/`, `examples/`, `docker/`, `tools/` | End-to-end test suites, four-frontend [Hello Worlds](examples/hello/README.md) & self-hosting [Dockerfile](Dockerfile), benchmark reports, and trust/spec-sync tooling |

## Contributing & License

Licensed under the **Apache License, Version 2.0 with LLVM Exceptions**
(`Apache-2.0 WITH LLVM-exception`); see [LICENSE](LICENSE) and
[COPYRIGHT](COPYRIGHT). Contributions follow the [Developer Certificate of
Origin 1.1](DCO) (`git commit -s`); see [CONTRIBUTING.md](CONTRIBUTING.md) for
guidelines.

## Acknowledgements

Lambek's design stands on decades of research in category theory, logic,
programming languages, formal verification, and systems engineering:

- **Category theory, substructural logic & separation algebra:**
  Joachim Lambek and Philip J. Scott (categorical logic, multicategories, and
  higher-order internal languages); Nick Benton (Linear/Non-Linear logic,
  `Γ ∣ Δ`); Neel Krishnaswami, Pierre Pradic, and Nick Benton (dependent LNL)
  together with Conor McBride and Robert Atkey (Quantitative Type Theory,
  erased $0$-usage fibers); Michael Abbott, Thorsten Altenkirch, and Neil Ghani
  (containers separating geometric layout shapes from recursion); Peter O'Hearn
  and David Pym (Bunched Implications); John Reynolds, Peter O'Hearn, Stephen
  Brookes, Cristiano Calcagno, and Hongseok Yang (Separation Logic and
  separation algebras / PCMs); John Boyland, Robert Dockins, Aquinas Hobor, and
  Andrew Appel (fractional and dyadic share accounting); John Power and Edmund
  Robinson (Freyd / premonoidal centrality) alongside Paul Blain Levy
  (Call-By-Push-Value); and Calvin Elgot, Stephen Bloom, Zoltán Ésik, André
  Joyal, Ross Street, and Dominic Verity (iteration theories and traced
  monoidal categories).
- **Predicative Simple Type Theory (`pSTT`) & `.lbk` proofs:**
  Alonzo Church and Lambek–Scott (simple higher-order logic); Maria Emilia
  Maietti and Giuseppe Rosolini (the Minimalist Foundation's 4-sort predicative
  stratification, proof-irrelevant `Prop`, restricted elimination, and
  elementary quotient completions, along with follow-up work by Ishihara,
  Maschio, Streicher, Contente, and Sabelli); Gaëtan Gilbert, Jesper Cockx,
  Matthieu Sozeau, Nicolas Tabareau, Théo Winterhalter, Thorsten Altenkirch,
  Simon Boulier, Ambrus Kaposi, Loïc Pujet, Alberto Fiori, and Claudio
  Sacerdoti Coen (decidable proof irrelevance `SProp`, eliminating equality
  reflection, and observational extensionality); Francesco Dagnino and Fabio
  Pasquali (linear and relational doctrines, and the algebraic collapse of
  exact linear equality to Cartesian equality); Makarius Wenzel (Isabelle/Isar)
  and K. Rustan M. Leino (Dafny) for structured declarative proof style; Arthur
  Charguéraud (locally nameless binders); and the broader Rust verification
  community (including Creusot and RustHornBelt) for illuminating mutable-borrow
  specification patterns.
- **Capabilities, memory models & concurrency:**
  Karl Crary, David Walker, and Greg Morrisett (Capability Calculus and Typed
  Assembly Language); Jeehoon Kang, Chung-Kil Hur, Ori Lahav, Viktor Vafeiadis,
  and Derek Dreyer (Promising Semantics / view-based RC11); Ralf Jung, Robbert
  Krebbers, Jacques-Henri Jourdan, Aleš Bizjak, Lars Birkedal, and Derek Dreyer
  (Iris and RustBelt); Peter Sewell, Susmit Sarkar, Scott Owens, Francesco
  Zappa Nardelli, Magnus Myreen, and Jade Alglave (operational x86-TSO and
  ARMv8 memory models); and the Rust language community (`Send`/`Sync` markers,
  niche layout optimization, and borrow ergonomics).
- **IR design, code generation & verified compilation:**
  Luke Maurer, Paul Downen, Zena M. Ariola, Simon Peyton Jones, and Andrew
  Kennedy (Join-Point ANF); Ravi Sethi, Jeffrey Ullman, Andrew Appel, and
  Kenneth Supowit (tree-structured scheduling); Sebastian Hack, Daniel Grund,
  Gerhard Goos, and Matthias Braun (chordal SSA register allocation and
  spilling); Laurence Rideau, Bernard Paul Serpette, and Xavier Leroy (verified
  parallel moves); Torbjörn Granlund and Peter L. Montgomery (invariant integer
  division by multiplication); Xavier Leroy (CompCert); Ramana Kumar, Magnus O.
  Myreen, Michael Norrish, and Scott Owens (CakeML); Amir Pnueli, Michael
  Siegel, Eli Singerman, and George Necula (Translation Validation); Leonardo
  de Moura and Sebastian Ullrich (Lean 4 and *Counting Immutable Beans*)
  alongside Daan Leijen and collaborators (Perceus / Koka); Tobias Nipkow,
  Lawrence Paulson, Makarius Wenzel, Florian Haftmann, and Peter Lammich
  (Isabelle/HOL, `Thingol`, and Imperative/HOL / Sepref); and Anthropic's
  `x86-model` (and `rattle` contract/certificate ideas).
- **AI models:**
  Development, proof engineering, auditing, and documentation of Lambek 0.2 were
  assisted extensively by `google/gemini-4-neon` and `openai/gpt-6.3-astra`.

Finally, sincere thanks to the many other researchers, compiler authors, proof
engineers, and open-source contributors whose ideas, papers, tools, and
discussions shaped Lambek directly or indirectly.
