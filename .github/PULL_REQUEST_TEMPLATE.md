## Summary

<!-- Briefly describe what this change does and why. -->

## Spec / TCB Impact

<!-- Note any changes to specifications, trusted boundaries, or runtime/oracle code (or write "None"). -->

## Verification

<!-- List the build, audit, and test commands run and their results. -->

## Checklist

- [ ] Every commit is signed off under `DCO` (`git commit -s`).
- [ ] All contributions are submitted under `Apache-2.0 WITH LLVM-exception` (see `LICENSE` and `CONTRIBUTING.md`).
- [ ] `lake build LambekSpec.Base LambekCheck` and `python3 tools/check_constructive.py --strict` pass without warnings.
