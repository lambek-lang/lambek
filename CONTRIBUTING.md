# Contributing to Lambek

Thank you for your interest in contributing to Lambek.

## License (Inbound = Outbound)

This repository is licensed under the **Apache License, Version 2.0 with LLVM
Exceptions** (`SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`). See
[LICENSE](LICENSE) for the full text.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this repository shall be licensed under **Apache-2.0 WITH
LLVM-exception** (both the Apache License, Version 2.0 and the LLVM Exceptions
in [LICENSE](LICENSE)), without any additional terms or conditions.

## Developer Certificate of Origin (DCO)

We do not require a Contributor License Agreement (CLA). Instead, every commit
must certify adherence to the [Developer Certificate of Origin 1.1](DCO)
(https://developercertificate.org/) by including a `Signed-off-by` trailer:

```text
Signed-off-by: Your Real Name <you@example.com>
```

Use `git commit -s` to add this line automatically. Use your real name (not an
anonymous handle or pseudonym) and an email address matching your commit author.
Pull requests are checked automatically for valid `Signed-off-by` trailers by CI
([.github/workflows/dco.yml](.github/workflows/dco.yml)).

## Copyright and File Headers

- See [COPYRIGHT](COPYRIGHT) for the repository copyright notice and
  [CONTRIBUTORS](CONTRIBUTORS) for the list of contributors.
- Contributors retain copyright to their own contributions. Git history is the
  canonical record of authorship; do not add individual contributor names to
  source file headers or create a `NOTICE` file for contributor credits.
- New source files may optionally carry a single SPDX header:

  ```text
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
  ```

## Third-Party Code and LLVM Exception Hygiene

- Do not submit copyleft code (GPL, LGPL, AGPL, MPL, etc.) anywhere in this
  repository.
- Do not copy plain `Apache-2.0` (without `LLVM-exception`) code into
  `runtime/`, `lean/LambekStd/`, or backend/emitter code that can be embedded
  into compiled user outputs; doing so breaks the LLVM Exception guarantee for
  downstream binaries.
- Any vendored permissive code (such as MIT, BSD-2-Clause, BSD-3-Clause, Zlib,
  CC0, or `Apache-2.0 WITH LLVM-exception`) must be clearly isolated and retain
  its original copyright and license notices.

## AI-Assisted Contributions

AI-assisted and agent-assisted contributions are welcome — no tool disclosure is
required. Contributions are judged on correctness, simplicity, and provenance,
not on which tools produced them:

- **Human accountability:** A human contributor must review the diff, stand
  behind changes to specifications, the TCB, runtime code, or tests, and sign
  off every commit under the [DCO](DCO). Do not submit unreviewed agent dumps.
- **Verification over process:** Lean proofs (`LambekCheck`), strict TCB audits,
  validators, and tests are the primary bar. Changes that alter specifications,
  trusted boundaries, or unverified runtime/oracle code must explain why
  soundness is preserved.
- **Clean-room provenance:** Do not copy, translate, or prompt-extract code from
  GPL or proprietary compilers, runtimes, or libraries. DCO and LLVM Exception
  requirements apply identically regardless of tooling.

## Technical Requirements

Review [SPEC-LAMBEK-IR.md](SPEC-LAMBEK-IR.md) before making architectural
changes. Before submitting a pull request:

1. Run the foundation build and strict TCB audit:

   ```sh
   lake build LambekSpec.Base LambekCheck
   python3 tools/check_constructive.py --strict
   ```

2. Run the relevant test suites under `tests/`.
3. Keep `LambekSpec`, `LambekBackend`, and `LambekProof` warning-free and within
   standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`
   (`LambekKernel --policy std`) — with zero `Mathlib`, `sorry`, `admit`, custom
   `axiom`, `native_decide`, `unsafe`/`partial`, or compiled-code overrides, and
   with `Quot`-free computable executable definitions.
4. Include a concise, informative commit message body summarizing changes and
   verification evidence.
