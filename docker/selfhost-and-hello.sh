#!/usr/bin/env bash
set -euo pipefail

BIN=/src/.lake/build/bin
SELFHOST_OPT="${SELFHOST_OPT:-0}"
SELFHOST_STAGES="${SELFHOST_STAGES:-1}"

case "$SELFHOST_OPT" in
  0) SH_FLAGS_OCT='\002'; SH_NATIVE_OPTS=(--no-opt); SH_OPT_LABEL="no-opt (flags=2)" ;;
  1) SH_FLAGS_OCT='\003'; SH_NATIVE_OPTS=();         SH_OPT_LABEL="opt (flags=3)" ;;
  *) echo "SELFHOST_OPT must be 0 or 1 (got: $SELFHOST_OPT)" >&2; exit 1 ;;
esac

case "$SELFHOST_STAGES" in
  1|2) ;;
  *) echo "SELFHOST_STAGES must be 1 or 2 (got: $SELFHOST_STAGES)" >&2; exit 1 ;;
esac

ARCH="$(uname -m)"
case "$ARCH" in
  x86_64)  ARCH_OCT='\000'; ELF_MACH="Advanced Micro Devices X86-64" ;;
  aarch64) ARCH_OCT='\001'; ELF_MACH="AArch64" ;;
  *) echo "Unsupported architecture: $ARCH" >&2; exit 1 ;;
esac

mkdir -p /out/bin /out/ir /out/stages /out/examples/hello

check_static_elf() {
  local elf="$1"
  if readelf -lW "$elf" | grep -qE "INTERP|DYNAMIC"; then
    echo "ERROR: $elf is dynamically linked" >&2
    exit 1
  fi
  if ! readelf -h "$elf" | grep -q "$ELF_MACH"; then
    echo "ERROR: $elf has unexpected ELF machine header" >&2
    exit 1
  fi
}

compile_with_lambekc() {
  local compiler="$1" flags_oct="$2" lirb="$3" out="$4"
  { printf "${ARCH_OCT}${flags_oct}"; cat "$lirb"; } | "$compiler" > "$out"
  chmod 0755 "$out"
  check_static_elf "$out"
}

echo "=== [1/4] Extracting LambekOracles.SelfHost -> lambekc.lirb ==="
"$BIN/lambek_extract" --arena \
  --module LambekOracles.SelfHost \
  --entry LambekOracles.SelfHost.runMain \
  --emit lirb --out /out/ir/lambekc.lirb
lake env lean --run docker/lir-tool.lean check-solo /out/ir/lambekc.lirb

echo "=== [2/4] Self-hosting fixed point (stages=${SELFHOST_STAGES}, ${SH_OPT_LABEL}) ==="
t0=$(date +%s)
"$BIN/lambek_native" -j "$(nproc)" --arch "$ARCH" "${SH_NATIVE_OPTS[@]}" \
  /out/ir/lambekc.lirb -o /out/stages/lambekc0
chmod 0755 /out/stages/lambekc0
check_static_elf /out/stages/lambekc0
t1=$(date +%s)
echo "  stage0 ($((t1 - t0))s): $(sha256sum /out/stages/lambekc0)"

compile_with_lambekc /out/stages/lambekc0 "$SH_FLAGS_OCT" /out/ir/lambekc.lirb /out/stages/lambekc1
t2=$(date +%s)
echo "  stage1 ($((t2 - t1))s): $(sha256sum /out/stages/lambekc1)"
cmp -s /out/stages/lambekc0 /out/stages/lambekc1

FINAL_COMPILER=/out/stages/lambekc1
FIXED_POINT_LABEL="stage0 == stage1 (${SH_OPT_LABEL})"

if [ "$SELFHOST_STAGES" = "2" ]; then
  compile_with_lambekc /out/stages/lambekc1 "$SH_FLAGS_OCT" /out/ir/lambekc.lirb /out/stages/lambekc2
  t3=$(date +%s)
  echo "  stage2 ($((t3 - t2))s): $(sha256sum /out/stages/lambekc2)"
  cmp -s /out/stages/lambekc1 /out/stages/lambekc2
  FINAL_COMPILER=/out/stages/lambekc2
  FIXED_POINT_LABEL="stage0 == stage1 == stage2 (${SH_OPT_LABEL})"
fi

cp "$FINAL_COMPILER" /out/bin/lambekc
echo "  FIXED POINT VERIFIED: ${FIXED_POINT_LABEL}"

echo "=== [3/4] Lowering all four Hello Worlds to verified LIRB v1 ==="
lake env lean --run docker/lir-tool.lean lirt-to-lirb examples/hello/hello.lirt /out/ir/hello-lirt.lirb

"$BIN/lambek_extract" --lean-path .lake/build/lib/lean \
  --file examples/hello/Hello.lean --entry Hello.runMain \
  --emit lirb --out /out/ir/hello-lean.lirb
lake env lean --run docker/lir-tool.lean verify /out/ir/hello-lean.lirb

"$BIN/lambek_extract" --thingol /out/ir/Hello.thingol --entry Hello.entry_hello \
  --emit lirb --out /out/ir/hello-isabelle.lirb
lake env lean --run docker/lir-tool.lean verify /out/ir/hello-isabelle.lirb

lake env lean --run docker/lir-tool.lean lbk-to-lirb examples/hello/hello.lbk main /out/ir/hello-lbk.lirb

echo "=== [4/4] Compiling all four Hello Worlds with self-hosted lambekc (opt, flags=3) ==="
for pair in \
  "hello-lirt:Hello, world! (.lirt)" \
  "hello-lean:Hello, world! (Lean 4)" \
  "hello-isabelle:Hello, world! (Isabelle/HOL)" \
  "hello-lbk:Hello, world! (Lambek .lbk)"; do
  name="${pair%%:*}"
  expected="${pair#*:}"
  compile_with_lambekc /out/bin/lambekc '\003' "/out/ir/${name}.lirb" "/out/bin/${name}"
  "$BIN/lambek_native" --arch "$ARCH" "/out/ir/${name}.lirb" -o "/out/stages/${name}.ref"
  cmp -s "/out/bin/${name}" "/out/stages/${name}.ref"
  actual="$("/out/bin/${name}")"
  if [ "$actual" != "$expected" ]; then
    echo "ERROR: $name printed [$actual], expected [$expected]" >&2
    exit 1
  fi
  echo "  PASS $name ($(wc -c < "/out/bin/${name}") bytes): $actual"
done

cp -r examples/hello/* /out/examples/hello/
{
  echo "# Self-hosted fixed point: ${FIXED_POINT_LABEL}"
  echo "# arch=${ARCH}"
  (cd /out/bin && sha256sum lambekc hello-lirt hello-lean hello-isabelle hello-lbk)
} > /out/SHA256SUMS
cat /out/SHA256SUMS
