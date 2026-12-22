#!/bin/sh
set -eu

echo "=== Lambek v2 Self-Hosted Compiler & Hello World ELFs ==="
echo "(freestanding static PIE ELF64 binaries — zero libc, zero GC, zero RC)"
echo ""
echo "--- SHA-256 verification ---"
grep '^#' /lambek/SHA256SUMS
(cd /lambek/bin && grep -v '^#' /lambek/SHA256SUMS | sha256sum -c -)
echo ""
echo "--- Binary sizes ---"
ls -lh /lambek/bin/
echo ""
echo "--- Running all four Hello World executables ---"
for name in hello-lirt hello-lean hello-isabelle hello-lbk; do
  printf "  %-16s -> " "$name"
  "/lambek/bin/$name"
done
