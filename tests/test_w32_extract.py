#!/usr/bin/env python3
"""End-to-end w32 extraction, ArenaRuntime32, and SelfHost ARMv6 tests.

Build lambek_extract, lambek_native, lambek, LambekExtract.Tests, and
LambekOracles.SelfHost before running.
"""

import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin"
EXAMPLES_W32 = ROOT / "examples/w32"

ARENA_CASES = [
    "trees", "big", "arrays", "strings", "compiler",
    "marks", "markProduct", "compactData", "compactSmall",
    "compactProduct", "compactLong", "compactBounded", "compactReplicate",
]

U64_RUNTIME_TEST = r"""
import LambekExtract.ArenaRuntime32
import LambekStd.BitOps

open LambekExtract.ArenaRuntime32 LambekStd

private def mk (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

private def split (x : UInt64) : UInt32 × UInt32 :=
  (x.toUInt32, (x >>> 32).toUInt32)

def main : IO Unit := do
  let edges : List UInt64 := [
    0, 1, 2, 3, 7, 15, 31, 32, 63, 64,
    0x7ffffffe, 0x7fffffff, 0x80000000, 0x80000001,
    0xfffffffe, 0xffffffff, 0x100000000, 0x100000001,
    0x7fffffffffffffff, 0x8000000000000000, 0xfffffffffffffffe, 0xffffffffffffffff
  ]
  let some init := LinU32Vec.alloc 64 | throw (IO.userError "alloc failed")
  let mut v := init
  let mut checked := 0
  for a in edges do
    let (a0, a1) := split a
    -- pack / unpack roundtrip
    let (v1, packed) := u64Pack v a0 a1
    let o := u64Unpack v1 packed
    v := o.v
    if mk o.lo o.hi != a then
      throw (IO.userError s!"pack/unpack mismatch for {a}")
    -- toNat / fromNat roundtrip
    let (v2, n) := u64ToNat v a0 a1
    let o2 := u64FromNat v2 n
    v := o2.v
    if mk o2.lo o2.hi != a then
      throw (IO.userError s!"toNat/fromNat mismatch for {a}")
    -- shifts
    for s in [0, 1, 2, 15, 31, 32, 33, 63, 64, 65, 127] do
      let shl := u64Shl a0 a1 (UInt32.ofNat s)
      let shr := u64Shr a0 a1 (UInt32.ofNat s)
      if mk shl.lo shl.hi != (a <<< UInt64.ofNat s) then
        throw (IO.userError s!"u64Shl mismatch a={a} s={s}")
      if mk shr.lo shr.hi != (a >>> UInt64.ofNat s) then
        throw (IO.userError s!"u64Shr mismatch a={a} s={s}")
    -- pairwise div/mod/umulhi/smulhi
    for b in edges do
      let (b0, b1) := split b
      let q := u64DivMod a0 a1 b0 b1 0
      let r := u64DivMod a0 a1 b0 b1 1
      let eq := if b == 0 then 0 else a / b
      let er := if b == 0 then a else a % b
      if mk q.lo q.hi != eq || mk r.lo r.hi != er then
        throw (IO.userError s!"u64DivMod mismatch a={a} b={b}")
      let uh := u64Umulhi a0 a1 b0 b1
      if mk uh.lo uh.hi != BitOps.umulhi64 a b then
        throw (IO.userError s!"u64Umulhi mismatch a={a} b={b}")
      let sh := u64Smulhi a0 a1 b0 b1
      if mk sh.lo sh.hi != BitOps.smulhi64 a b then
        throw (IO.userError s!"u64Smulhi mismatch a={a} b={b}")
      checked := checked + 1
  let _ := v.freeThen (0 : UInt64)
  IO.println s!"PASS ArenaRuntime32 {checked} UInt64 edge pairs + pack/nat/shift roundtrips"
"""

U64_EDGE_LEAN = r"""
import LambekStd.BitOps
import LambekStd.Io
import LambekStd.LinBuf
import LambekExtract.IRBuilder

open LambekStd LambekExtract

inductive U64Box where
  | pair (a b : UInt64)
  | tag (k : UInt32) (v : UInt64)

@[noinline] def selCheck (c : UInt32) (x y : UInt64) : UInt64 :=
  if c != 0 then x else y

@[noinline] def markPair (b : LinBuf) (x : UInt64) : Option (LinBuf × UInt64) :=
  withArenaMark b fun buf =>
    let xs := List.replicate 16 x
    let h := xs.headD 0
    let buf := buf.push (h &&& 0xff).toUInt8
    some (buf, h / 0x8000000000000001 + h % 0x8000000000000001)

def entryW32Edge : BaseIO UInt64 := do
  let bigA : UInt64 := 0xffffffffffffffff
  let bigB : UInt64 := 0x8000000000000001
  -- Non-boolean condition (c = 7, not 1) exercises selNz lowering
  let s1 := selCheck 7 bigA 123
  let s2 := selCheck 0 bigA 456
  if s1 != bigA || s2 != 456 then return 11
  -- Division with b > 2^63 (rCarry bit) + umulhi64/smulhi64/clz64/ctz64
  if bigA / bigB != 1 || bigA % bigB != 0x7ffffffffffffffe then return 12
  if BitOps.umulhi64 bigA bigB != 0x8000000000000000 then return 13
  if BitOps.smulhi64 bigA bigB != 0 then return 14
  if BitOps.clz64 0 != 64 || BitOps.clz64 bigB != 0 || BitOps.clz64 0x80000000 != 32 then return 15
  if BitOps.ctz64 0 != 64 || BitOps.ctz64 0x100000000 != 32 || BitOps.ctz64 0x8000000000000000 != 63 then return 16
  -- Boxed UInt64 (< 2^31 immediate AND >= 2^31 2-word box) in ADT + Array across withArenaCompact
  let (bx, arr) := withArenaCompact bigA fun x =>
    let _dead := List.replicate 64 x
    (U64Box.pair 42 x, #[0, 0x7fffffff, 0x80000000, x, bigB])
  match bx with
  | .pair a b =>
    if a != 42 || b != bigA then return 17
  | _ => return 18
  if arr.size != 5 || arr[1]! != 0x7fffffff || arr[2]! != 0x80000000 || arr[3]! != bigA || arr[4]! != bigB then
    return 19
  -- withArenaMark returning Option (LinBuf × UInt64)
  match LinBuf.alloc 8 with
  | none => return 20
  | some buf =>
    match markPair buf bigA with
    | none => return 21
    | some (buf, v) =>
      let b0 := buf.getByte 0
      let ok := b0 == 0xff && v == 0x7fffffffffffffff
      return buf.freeThen (if ok then 0 else 22)
"""

SELFHOST_ARMV6_TEST = r"""
import LambekOracles.SelfHost
import LambekStd.RoBytes

open LambekOracles.SelfHost LambekStd

def main (args : List String) : IO Unit := do
  match args with
  | [optFlag, symFlag, inp, out] =>
    let bytes ← IO.FS.readBinFile inp
    let runOpt := optFlag == "1"
    let symtab := symFlag == "1"
    match compileSelfHost .linuxArmv6 runOpt symtab (RoBytes.ofByteArray bytes) with
    | none => throw (IO.userError s!"compileSelfHost .linuxArmv6 failed on {inp}")
    | some buf =>
      let arr := ByteArray.mk buf.toList.toArray
      let _ := buf.freeThen (0 : UInt64)
      IO.FS.writeBinFile out arr
  | _ => throw (IO.userError "usage: <opt 0|1> <sym 0|1> <in.lirb> <out.elf>")
"""


def run(*cmd, data=b"", check=True):
    p = subprocess.run(cmd, input=data, capture_output=True, cwd=ROOT)
    if check and p.returncode != 0:
        raise RuntimeError(
            f"{cmd} exited {p.returncode}\nstdout: {p.stdout.decode(errors='replace')}\n"
            f"stderr: {p.stderr.decode(errors='replace')}"
        )
    return p


def test_arena_runtime32():
    out = run("lake", "env", "lean", "--stdin", "--run", "-",
              data=U64_RUNTIME_TEST.encode()).stdout.decode().strip()
    print(out, flush=True)
    assert "PASS ArenaRuntime32" in out


def test_w32_arena_extraction(work: Path):
    qemu = shutil.which("qemu-arm-static") or shutil.which("qemu-arm")
    if not qemu:
        raise RuntimeError("qemu-arm-static or qemu-arm is required")

    # 1. Verify w32 rejects LinU64Vec (vecGrowth)
    rej = run(
        BIN / "lambek_extract", "--arena", "--word-width", "w32",
        "--module", "LambekExtract.Tests",
        "--entry", "LambekExtract.Tests.Arena.vecGrowth",
        "--emit", "lirb", "--out", work / "rej.lirb",
        check=False,
    )
    assert rej.returncode != 0, "expected w32 extraction to reject LinU64Vec"
    print("PASS w32 rejects LinU64Vec (vecGrowth)", flush=True)

    # 2. Extract, verify solo=true, compile to ARMv6 ELF32, and run on QEMU arm1176
    for name in ARENA_CASES:
        lirb = work / f"{name}.lirb"
        elf = work / f"{name}.elf"
        run(
            BIN / "lambek_extract", "--arena", "--word-width", "w32",
            "--module", "LambekExtract.Tests",
            "--entry", f"LambekExtract.Tests.Arena.{name}",
            "--emit", "lirb", "--out", lirb,
        )
        ver = run(BIN / "lambek", "verify", lirb).stdout.decode().strip()
        assert "solo=true" in ver, f"{name}: expected solo=true, got {ver}"
        opt_flag = "--opt" if name in ("compactData", "big", "markProduct", "compiler") else "--no-opt"
        run(BIN / "lambek_native", "--arch", "armv6", opt_flag, "-j", "2", lirb, "-o", elf)
        res = run(qemu, "-cpu", "arm1176", elf)
        assert res.returncode == 0, f"{name} failed on QEMU arm1176"
    print(f"PASS {len(ARENA_CASES)}/{len(ARENA_CASES)} w32 Arena cases verified solo & passed on QEMU arm1176", flush=True)

    # 3. Standalone w32 UInt64/withArenaMark/withArenaCompact edge cases (both --no-opt and --opt)
    edge_lean = work / "W32Edge.lean"
    edge_lean.write_text(U64_EDGE_LEAN)
    edge_lirb = work / "edge.lirb"
    run(
        BIN / "lambek_extract", "--arena", "--word-width", "w32",
        "--file", edge_lean, "--entry", "entryW32Edge",
        "--emit", "lirb", "--out", edge_lirb,
    )
    ver = run(BIN / "lambek", "verify", edge_lirb).stdout.decode().strip()
    assert "solo=true" in ver, ver
    for opt_flag in ("--no-opt", "--opt"):
        elf = work / f"edge_{opt_flag.strip('-')}.elf"
        run(BIN / "lambek_native", "--arch", "armv6", opt_flag, "-j", "2", edge_lirb, "-o", elf)
        run(qemu, "-cpu", "arm1176", elf)
    print("PASS w32 UInt64/selNz/divCarry/compact/markPair edge module (--no-opt and --opt) on QEMU arm1176", flush=True)


def test_selfhost_armv6_stream_parity(work: Path):
    fixtures = sorted(EXAMPLES_W32.glob("*.lirt"))
    assert fixtures, f"no fixtures in {EXAMPLES_W32}"
    driver = work / "run_sh_armv6.lean"
    driver.write_text(SELFHOST_ARMV6_TEST)
    inputs = []
    for src in fixtures:
        lirb = work / f"{src.stem}.lirb"
        run(BIN / "lambek", "convert", src, "-o", lirb)
        inputs.append((src.name, lirb, [(0, 0), (0, 1), (1, 0), (1, 1)]))
    # Also test a large extracted program with multi-block switches/jump tables
    # (catches any layout-order vs block-ID mismatch in Elf32Linux.denseBlockOffs).
    compact_lirb = work / "compactData.lirb"
    assert compact_lirb.is_file(), "expected compactData.lirb from arena extraction step"
    inputs.append(("compactData.lirb", compact_lirb, [(0, 1), (1, 1)]))
    count = 0
    for name, lirb, modes in inputs:
        for opt, sym in modes:
            ref = work / f"{lirb.stem}_ref_{opt}_{sym}.elf"
            got = work / f"{lirb.stem}_got_{opt}_{sym}.elf"
            args = [BIN / "lambek_native", "--arch", "armv6", "-j", "2", lirb, "-o", ref]
            if not opt:
                args.append("--no-opt")
            if not sym:
                args.append("--no-symtab")
            run(*args)
            run("lake", "env", "lean", "--run", driver, str(opt), str(sym), str(lirb), str(got))
            h_ref = hashlib.sha256(ref.read_bytes()).hexdigest()
            h_got = hashlib.sha256(got.read_bytes()).hexdigest()
            if h_ref != h_got:
                raise AssertionError(
                    f"SelfHost linuxArmv6 mismatch on {name} opt={opt} sym={sym}: {h_got} != {h_ref}"
                )
            count += 1
    print(f"PASS {count}/{count} SelfHost target-3 (linuxArmv6) streaming ELF32 SHA-256 parity vs lambek_native", flush=True)


def main():
    test_arena_runtime32()
    with tempfile.TemporaryDirectory(prefix="lambek-w32-extract-") as tmp:
        work = Path(tmp)
        test_w32_arena_extraction(work)
        test_selfhost_armv6_stream_parity(work)


if __name__ == "__main__":
    main()
