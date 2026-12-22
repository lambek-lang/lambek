#!/usr/bin/env python3
"""Check the LambekSmoke session export against Smoke.thy's by-eval lemmas.

Build lambek_extract, lambek_vm, lambek_native and lambek_llvm first.
Use --thingol to test an existing export without a local Isabelle session.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from test_m2_vm import BIN, ROOT, VM, require, run
from test_x86_model import build_llvm_rt, find_linker, find_x86_run, run_x86

EXTRACT = BIN / "lambek_extract"
NATIVE = BIN / "lambek_native"
LLVM = BIN / "lambek_llvm"
GOLDEN = {
    "arith": 458,
    "bool_if": 49,
    "option_niche": 25,
    "linu32buf": 44,
    "linbuf_vec": 74,
    "borrow_move": 4,
    "crc32": 0xCBF43926,
    "bsearch": 5,
    "fork_join2": 77,
}
ECHO = b"hello lambek isabelle\n"


def export_smoke(work):
    require(shutil.which("isabelle"), "isabelle unavailable, supply --thingol Smoke.thingol")
    run("isabelle", "export", "-n", "-d", ROOT / "isabelle", "-O", work, "-p", "2",
        "-x", "LambekSmoke.Smoke:code/Smoke.thingol", "LambekSmoke", timeout=90)
    path = work / "Smoke.thingol"
    require(path.is_file(), "missing Smoke.thingol in the built LambekSmoke session")
    return path


def reject(message, *args):
    p = run(EXTRACT, *args, code=1)
    require(not p.stdout and message.encode() in p.stderr, f"expected {message}, got {p.stderr!r}")


def check_cli(work, path):
    src = path.read_text(encoding="ascii")
    entries = re.search(r'\(entries(?:\s+\(const "[^"]+"\))+\s*\)', src)
    names = [f"Smoke.entry_{n}" for n in (*GOLDEN, "echo_io")]
    require(entries and sorted(re.findall(r'"([^"]+)"', entries[0])) == sorted(names),
            "expected the ten Smoke.thy entries")
    source = ["--thingol", path]
    check = ["--opt", "--out", "/dev/null"]
    require(not run(EXTRACT, *source, *check).stdout, "check mode wrote to stdout")
    reject("--entry", *source)
    out = work / "ambiguous.lirt"
    reject("--entry", *source, "--out", out)
    require(not out.exists(), "ambiguous output created a file")
    reject("choose exactly one", *source, "--module", "Smoke")
    reject("choose exactly one", "--file", "Smoke.lean", *source)
    bad = work / "tampered.thingol"
    bad.write_text(src.replace("(sorry false)", "(sorry true)", 1))
    reject("audit failed", "--thingol", bad, *check)
    # A bad signature in the last entry must fail even with a valid header.
    bad.write_text(src.replace('"LambekStd.io_emit_u64"', '"LambekStd.io_error_code"', 1))
    reject("Smoke.entry_echo_io", "--thingol", bad, *check)

    single = work / "single.thingol"
    single.write_text(src.replace(entries[0], '(entries (const "Smoke.entry_arith"))', 1))
    args = [EXTRACT, "--thingol", single, "--opt"]
    lirt = run(*args).stdout
    require(lirt.startswith(b"lirt v1 ") and lirt == run(EXTRACT, *source, "--opt", "--entry",
            "Smoke.entry_arith").stdout, "single-entry default differs from explicit selection")
    lirb = work / "single.lirb"
    run(*args, "--emit", "lirb", "--out", lirb)
    require(lirb.read_bytes().startswith(b"LIRB\x01"), "expected LIRB v1 header")
    run(NATIVE, "--verify-only", lirb)
    arm = run(*args, "--emit", "ll", "--arch", "aarch64").stdout
    require(b'target triple = "aarch64-unknown-linux-gnu"' in arm, "wrong LLVM target")
    print("PASS  all-entry verification, CLI selection, audit rejection, lirb and AArch64 ll")


def check_loops(lirt):
    # Calls to helpers such as crc_nibble are legal.
    loops = 0
    for fid, body in re.findall(r"^fn \S+ (&[^\s=]+)(.*?)^end-fn", lirt.read_text(), re.M | re.S):
        targets = re.findall(r"\b(?:tail-)?call (\S+)", body)
        require(fid not in targets, f"{lirt.name} self-call in function {fid}")
        tokens = body.split()
        if "loop" in tokens and "cont-loop" in tokens:
            loops += 1
    require(loops, f"{lirt.name} missing loop and cont-loop in the same function")


def check_vm(lirt, golden):
    if lirt.stem != "fork_join2":
        lines = run(VM, "--solo", lirt).stdout.decode().splitlines()
        require(lines[:2] == [f"OUTCOME halted {golden}", "IO"] and "LEAKS 0" in lines,
                f"{lirt.name} expected {golden} and zero leaks, got {lines}")
        return
    # Solo schedules only tid 0. Explore real parent/child interleavings, then
    # replay the VM's witness because --explore does not print liveHeapBlocks.
    lines = run(VM, "--explore", "--trace", "--max-depth", "4096", "--max-states", "4096",
                lirt).stdout.decode().splitlines()
    require([s for s in lines if s.startswith("OUTCOME")] == [f"OUTCOME halted {golden}"]
            and "STUCK false" in lines and "TRAPPED false" in lines
            and "EVENT 0 LambekSpec.ConcAction.spawn 1" in lines
            and "EVENT 0 LambekSpec.ConcAction.join 1" in lines, f"{lirt.name} {lines}")
    tids = [int(s.split()[1]) for s in lines if s.startswith("EVENT ")]
    require(1 in tids, "no child steps in VM trace")
    replay = f"""import LambekVM.VM
#eval show IO Unit from do
  let src ← IO.FS.readFile {json.dumps(str(lirt))}
  let tids : List Nat := {tids}
  let schedule := tids.map fun tid => ({{ tid }} : LambekSpec.SchedChoice)
  let r := LambekVM.runLirText src [] {{ mode := .trace schedule }}
  unless r.outcome == some (.halted [.word {golden}] [] []) && r.liveHeapBlocks == 0 do
    throw (IO.userError s!"fork replay {{repr r.outcome}}, leaks {{r.liveHeapBlocks}}, {{repr r.error}}")
"""
    run("lake", "env", "lean", "--stdin", data=replay.encode(), timeout=60)


def native(lirt, arch):
    elf = lirt.with_suffix(f".{arch}")
    run(NATIVE, "--arch", arch, lirt, "-o", elf, timeout=60)
    data = elf.read_bytes()
    machine = {"x86_64": 62, "aarch64": 183}[arch]
    require(data.startswith(b"\x7fELF\x02\x01") and struct.unpack_from("<HH", data, 16) == (3, machine),
            f"{elf.name} expected {arch} PIE")
    phoff = struct.unpack_from("<Q", data, 32)[0]
    size, count = struct.unpack_from("<HH", data, 54)
    types = [struct.unpack_from("<I", data, phoff + i * size)[0] for i in range(count)]
    require(1 in types and 2 not in types and 3 not in types, f"{elf.name} expected standalone ELF")
    return elf


def execute(command, name):
    stdin = ECHO if name == "echo_io" else b""
    expected = ECHO + f"{len(ECHO)}\n".encode() if stdin else b""
    status = 0 if stdin else GOLDEN[name] & 0xff
    p = run(*command, code=status, data=stdin, timeout=30)
    require(p.stdout == expected, f"{command} stdout {p.stdout!r}, expected {expected!r}")


def check_llvm(lirt, args, rt):
    ll = lirt.with_suffix(".ll")
    run(LLVM, lirt, "--target", "x86_64", "-o", ll)
    ir = ll.read_bytes()
    require(b"define i64 @lambek_entry()" in ir and ir == run(*args, "--emit", "ll").stdout,
            f"{ll.name} missing LLVM entry or direct emission mismatch")
    if shutil.which("opt"):
        run("opt", "-passes=verify", "-disable-output", ll)
    elif not rt:
        raise ValueError("LLVM verification requires opt or clang")
    if rt:
        obj, elf = lirt.with_suffix(".o"), lirt.with_suffix(".llvm")
        run("clang", "--target=x86_64-unknown-linux-gnu", "-mcx16", "-O3", "-c", ll, "-o", obj)
        run(find_linker(), "--static", "-nostdlib", "-m", "elf_x86_64", obj, rt, "-o", elf)
        execute([elf], lirt.stem)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thingol", type=Path, help="existing Smoke.thingol export")
    opts = parser.parse_args()
    runner = ROOT / ".lake/packages/x86/x86-run"
    x86 = runner if runner.is_file() else find_x86_run(None)
    qemu = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
    with tempfile.TemporaryDirectory(prefix="lambek_isabelle_") as tmp:
        work = Path(tmp)
        path = opts.thingol.resolve() if opts.thingol else export_smoke(work)
        check_cli(work, path)
        rt = build_llvm_rt(work) if shutil.which("clang") else None
        print(f"x86-run={x86}, qemu={qemu}, clang={shutil.which('clang')}, opt={shutil.which('opt')}")
        for name in (*GOLDEN, "echo_io"):
            lirt = work / f"{name}.lirt"
            args = [EXTRACT, "--thingol", path, "--entry", f"Smoke.entry_{name}", "--opt"]
            run(*args, "--emit", "lirt", "--out", lirt)
            if name in ("bsearch", "crc32"):
                check_loops(lirt)
            if name in GOLDEN:
                check_vm(lirt, GOLDEN[name])
            host = native(lirt, "x86_64")
            arm = native(lirt, "aarch64")
            execute([host], name)
            if qemu:
                execute([qemu, arm], name)
            if x86 and name in GOLDEN:
                code, out, err = run_x86(x86, host, threads=2 if name == "fork_join2" else 1)
                require(code == (GOLDEN[name] & 0xff) and not out,
                        f"{name} x86-run {code} {out!r} {err!r}")
            check_llvm(lirt, args, rt)
            result = f"VM {GOLDEN[name]}, leaks 0" if name in GOLDEN else f"echo {len(ECHO)} bytes"
            print(f"PASS  Smoke.entry_{name}  {result}, x86_64 + aarch64 V1–V5, LLVM", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"FAIL  {exc}")
