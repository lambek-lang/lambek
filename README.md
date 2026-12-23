<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/social-preview-dark.png">
  <source media="(prefers-color-scheme: light)" srcset="assets/social-preview-light.png">
  <img alt="Lambek — Proofs in. Bare-metal out." src="assets/social-preview-light.png">
</picture>

# Lambek

Research preview. Maintained and accepting contributions!

Lambek is a formally verified, GC-free, zero-reference-counting systems compiler
stack built in Lean 4. It compiles pure Lean 4, Isabelle/HOL, and its own
`.lbk`/`.lbkc` surface language through a minimal substructural IR
(**LambekIR**) into freestanding, zero-libc native binaries — with zero hidden
allocations, copies, or destructors — paired with a standalone proof-checking
waist (**LambekKernel**).

See [SPEC-LAMBEK-IR.md](SPEC-LAMBEK-IR.md) for the normative specification and
machine-checked Lean interfaces.

## Highlights

- **End-to-end verified x86-64 machine code:** Closed, single-threaded scalar
  x86-64 Linux ELFs are proved correct down to machine bytes against Anthropic's
  `x86-model` via post-link translation validation, taking the native compiler,
  register allocator, and ELF linker out of the TCB on that path.
- **Bit-identical self-hosting (including 32-bit embedded):** The compiler
  self-hosts to a fixed point (`stage0 == stage1 == stage2`) with bit-for-bit
  identical output across `x86_64`, `aarch64`, Wasm32, and a 512 MiB Raspberry
  Pi Zero W (`armv6`) — zero libc, zero swap
  ([self-hosting report](examples/selfhost_report.md),
  [Pi Zero report](examples/rpi0_report.md)).
- **Real GC-free, 0-RC systems workloads:**
  - **`LambekZip`:** Pure Lean 4 deflate/inflate compiled to freestanding native
    code, benchmarked against `zlib`, `zlib-ng`, and `libdeflate` on the Silesia
    corpus ([Silesia](examples/silesia_bench_report.md),
    [cross-arch report](examples/lambek_zip_bench_report.md)).
  - **`LambekKernel`:** Standalone parallel 0-RC proof kernel auditing `.olean`,
    `.kexp`, and `lean4export` `--ndjson` certificates
    ([kernel report](examples/lambek_kernel_report.md)).
  - **Isabelle/HOL extraction:** Freestanding Introsort and binary LRAT SAT
    proof checking ([Introsort](examples/isabelle_introsort_report.md),
    [LRAT](examples/isabelle_lrat_bench_report.md)).
- **Multi-target freestanding codegen:** Validated native backends for
  `x86_64` and `aarch64` (Linux ELF64 and macOS Mach-O), Linux `armv6`, and
  bare-metal 32-bit `thumbv8m` (Cortex-M33) and `riscv32` (Hazard3/RP2350),
  plus optimizing LLVM IR and direct structured Wasm32 emitters.

## Architecture

Lambek is structured as a **dual hourglass**:

- **Frontends**
  - **`.lbk` / `.lbkc` (`LambekLang`)**: Surface systems language with explicit
    linear capability rails (`#`), erased proof rails (`##`) checked by a
    predicative simple type theory (`pSTT`), and LIR-faithful data declarations
    ([`lir_data.lbkc`](examples/lir_data/README.md)) — plus an Emacs major mode
    in [`editors/emacs/`](editors/emacs/README.md).
  - **Lean 4 (`LambekExtract`)**: Extracts pure 0-RC Lean 4 directly into
    LambekIR.
  - **Isabelle/HOL (`LambekExtract/Isabelle`, `isabelle/`)**: Extracts
    Isabelle/HOL `Thingol` definitions into LambekIR.
- **Program waist (`LambekIR`)**
  - Strict Linear/Non-Linear context `Γ ∣ Δ` pairing immutable SSA values with
    0-bit linear separating capabilities (fractional/dyadic shares plus eternal
    `imm` shares with explicit contraction and weakening).
  - Unified arena and reversible read-only borrow pools, purely geometric
    container layouts, existential packs with niche elision, and structured
    Join-Point ANF preserved through register allocation.
  - Single decidable verifier, weak-memory concurrent semantics (collapsing to
    sequential heap semantics for single-threaded programs), verified
    optimization passes, and canonical binary/text codecs (`.lirb` / `.lirt`).
- **Proof waist (`LambekProof`, `LambekKernel`)**
  - Weakest-precondition reasoning, verified VC generation, certified fact
    bundles, and dead-arm erasure certificates.
  - Standalone 0-RC proof kernel (`LambekKernel`) auditing `.olean`, `.kexp`,
    and `--ndjson` certificates under explicit axiom policies (`none`,
    `propext`, `constructive`, `std`, `allow`) with SHA-256 specification
    pinning.
- **Backends**
  - **Validated native compiler (`lambek_native`)**: Untrusted compilation,
    scheduling, and linking checked by decidable validators and bijective /
    left-inverse ISA codecs, paired with freestanding syscall and bare-metal
    runtimes (`runtime/`).
  - **LLVM & Wasm32**: LLVM IR emitter consuming verified IR facts, and a
    verified-input structured Wasm32 emitter.

## Verification & TCB

Lambek is an early research preview — substantial optimization headroom and
engineering work remain across the optimizer, register allocator, native
backends, and surface language.

- **Proved in Lean 4** (see
  [SPEC-LAMBEK-IR.md §6](SPEC-LAMBEK-IR.md#6-verified-theorems-and-open-obligations)
  for full statements and open obligations):
  - **Core IR & concurrency:** Memory and type safety, trap freedom and
    progress, typed data-race freedom (DRF), single-thread collapse, parallel
    determinism, placement independence, and concurrent refinement of the
    optimization pipeline.
  - **Proofs & native validation:** Sound VC generation, certified dead-arm
    erasure, native translation validation, zero-ghost / zero-barrier lowering
    properties, and ISA/IR codec round-trips.
  - **End-to-end machine code (`LambekX86Proof`):** Partial and total
    correctness (`lambek_native_elf_partial`, `lambek_native_elf_correct`) of
    certified closed, single-threaded scalar x86-64 Linux ELFs against
    `x86-model`.
- **Automated trust gates:** `LambekCheck` (covering `LambekSpec`,
  `LambekBackend`, and `LambekProof`) and `LambekX86Check` (`LambekX86Proof`)
  enforce standard Lean axioms only (`{propext, Classical.choice, Quot.sound}`),
  with zero `Mathlib`, `sorry`, `unsafe`, `partial`, or compiler overrides, and
  computable `Quot`-free executable definitions.
- **Still in the TCB / not yet proved to binaries:**
  - **IR / validator level only:** Concurrency/weak-memory, SIMD, `aarch64`,
    `armv6`, `thumbv8m`, `riscv32`, LLVM, Wasm32, and multi-threaded or non-x86
    runtime stubs are not yet proved down to hardware binaries.
  - **Frontends & standalone kernel:** Lean 4, Isabelle/HOL, and `.lbk`/`.lbkc`
    extractors are not yet certifying (emitted optimization certificates are
    re-checked against the exact extracted IR). `LambekKernel` audits axiom
    shapes and pinned prelude hashes, but is not itself proved sound against
    Lean's metatheory.
  - **Host stack:** Lean 4.38's kernel, `x86-model`, the `lambek`
    CLI/ELF/runtime glue, and Linux/hardware.

## Getting Started

### Try it with Docker (no Lean or Isabelle install)

The multi-stage [Dockerfile](Dockerfile) self-hosts `lambekc` and compiles and
runs all four freestanding Hello World ELFs (`.lirt`, Lean 4, Isabelle/HOL, and
`.lbk` — see [examples/hello/README.md](examples/hello/README.md)):

```sh
docker build -t lambek-selfhost .
docker run --rm lambek-selfhost

# Full optimized 2-stage fixed point (stage0 == stage1 == stage2):
docker build --build-arg SELFHOST_OPT=1 --build-arg SELFHOST_STAGES=2 -t lambek-selfhost .
```

### Build and verify locally

Requires Lean 4.38 (pinned in [lean-toolchain](lean-toolchain)) and Python 3.

```sh
# Build the unified CLI and standalone tools
lake build lambek lambek_native lambek_lang lambek_vm

# Check the proof spec and compile a freestanding Hello World (zero libc)
.lake/build/bin/lambek build --lbk examples/hello/hello.lbk --check-spec -o /tmp/hello
/tmp/hello

# Run the full TCB, constructive, and spec-sync audits
lake build LambekCheck
python3 tools/check_constructive.py --strict
python3 tools/LeanOverview/spec_sync.py --check-scaffold
```

To run the independent x86-64 ELF machine-code proof audit (requires the
`x86-model` packages configured in [lakefile.toml](lakefile.toml)):

```sh
lake build LambekX86Check
```

## Repository Layout

| Path | Role |
|---|---|
| [SPEC-LAMBEK-IR.md](SPEC-LAMBEK-IR.md) | Normative LambekIR specification and checked Lean interface excerpts |
| `lean/LambekSpec/` | Core calculus, PCM, verifier, concurrent/sequential semantics, verified passes, and `.lirb` codec |
| `lean/LambekBackend/` | Target ISA specs & codecs (`x86_64`, `aarch64`, `armv6`, `thumbv8m`, `riscv32`), native validators, `EmitWasm`, and physical memory models |
| `lean/LambekProof/` | Weakest-precondition logic, VCGen, certified facts, and dead-arm certificates |
| `lean/LambekCheck.lean` | Fail-closed TCB audit covering `LambekSpec`, `LambekBackend`, and `LambekProof` |
| `lean/LambekX86Proof/` & `lean/LambekX86Check.lean` | End-to-end Solo x86-64 Linux ELF proofs against `x86-model` and audit gate |
| `lean/LambekLang/` | `.lbk`/`.lbkc` frontend and predicative simple type theory (`pSTT`) proof checker |
| `lean/LambekExtract/` & `isabelle/` | Lean 4 LCNF and Isabelle/HOL `Thingol` extractors |
| `lean/LambekKernel/` & `lean/LambekKexp/` | Standalone 0-RC proof kernel (`.olean`, `.kexp`, `--ndjson`) and certificate tooling |
| `lean/LambekOracles/`, `lean/LambekEmit/`, `lean/LambekTool/` | Linkers (ELF64/ELF32/Mach-O/UF2), LLVM emitter, parallel compiler driver, and `lambek` CLI |
| `lean/LambekStd/`, `lean/LambekZip/`, `lean/LambekVM/`, `lean/LambekText/`, `lean/LambekFixtureTests/` | 0-RC standard library, deflate/inflate benchmark, interpreter/litmus VM, `.lirt` text format, and fixture tests |
| `runtime/` | Freestanding Linux (`x86_64`/`aarch64`/`armv6`), Cortex-M, RISC-V, and LLVM runtimes |
| `editors/` | Editor support, including Emacs [`lambek-mode`](editors/emacs/README.md) for `.lbk`/`.lbkc` |
| `tests/`, `examples/`, `docker/`, `tools/` | Test suites, [Hello Worlds](examples/hello/README.md), [Dockerfile](Dockerfile), benchmark reports, and audit/spec-sync tooling |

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
- **Bootstrapping:**
  The Racket contributors, for building Racket, which was used to bootstrap
  Lambek.
- **AI models:**
  Development, proof engineering, auditing, and documentation of Lambek 0.2 were
  assisted extensively by `google/gemini-4-neon` and `openai/gpt-6.3-astra`.

Finally, sincere thanks to the many other researchers, compiler authors, proof
engineers, and open-source contributors whose ideas, papers, tools, and
discussions shaped Lambek directly or indirectly.
