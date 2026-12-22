# Lambek v2 Hello World Examples & Self-Hosting Docker Build

This directory contains four minimal Hello World programs—one for each Lambek v2
frontend—all compiled through verified LambekIR (`LIRB v1`) into freestanding,
zero-libc, zero-GC, zero-RC Linux ELF64 binaries:

| Frontend | Source | Notes |
|---|---|---|
| **LambekIR text** (`.lirt`) | [hello.lirt](hello.lirt) | Canonical LambekIR v1 with `.rodata` static bytes + `extern "writeFd"` + `effect[io]` |
| **Lean 4** | [Hello.lean](Hello.lean) | Pure 0-RC Lean 4 using `LambekStd.LinBuf` + `LambekStd.Io.writeAllStdout` |
| **Isabelle/HOL** | [isabelle/Hello.thy](isabelle/Hello.thy) | `ro_of_string`, kernel-checked `by simp` proofs (zero oracles), audited `Thingol` export |
| **Lambek** (`.lbk`) | [hello.lbk](hello.lbk) | Explicit linear blocking-I/O capability token `# w: IoWait` + `write_stdout` |

## Self-Hosting Docker Build

From the repository root:

```sh
# Fast default: parallel Lake + --no-opt self-host fixed point (stage0 == stage1)
# + full --opt for all four Hello World ELFs
docker build -t lambek-selfhost .
docker run --rm lambek-selfhost

# Full optimized 2-stage fixed point (stage0 == stage1 == stage2 with --opt):
docker build --build-arg SELFHOST_OPT=1 --build-arg SELFHOST_STAGES=2 -t lambek-selfhost .
```

The multi-stage [Dockerfile](../../Dockerfile):
1. Verifies and exports `isabelle/Hello.thy` using `Isabelle2026`.
2. Builds the Stage-0 host tools (`lambek_extract`, `lambek_native`, and
   `LambekLang.Lower`) in parallel with Lean `4.36.0` (standalone, without
   out-of-tree `x86-model`, the umbrella `lambek` CLI, or the `PSTT`/`Kexp`
   proof-certificate closure).
3. Extracts `LambekOracles.SelfHost.runMain` (`lambekc.lirb`) and verifies the
   byte-identical self-hosting fixed point (`stage0 == stage1`, or
   `stage0 == stage1 == stage2` with `SELFHOST_STAGES=2`).
4. Lowers all four Hello Worlds to verified `.lirb` and compiles them (always
   with full `--opt`, `flags=3`) into standalone ELF64 binaries using the
   self-hosted `lambekc` (cross-checked byte-for-byte against `lambek_native`).
5. Produces a minimal `busybox` final image (~10 MB) containing only
   `/lambek/bin/lambekc`, the four Hello World ELFs, `SHA256SUMS`, and these
   sources.
