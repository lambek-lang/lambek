#!/usr/bin/env python3
"""Build and audit the direct Wasm emitter, then run the Solo parity gate."""

import argparse
import gzip
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
CORPUS = ROOT / "examples/m1"
LAKE = ("flock", "/tmp/lambek-v2-lake.lock", "lake")
ENV = dict(os.environ, LEAN_NUM_THREADS="1")
WASMTIME = ("wasmtime", "run", "-W", "tail-call")
MODULES = ("LambekBackend.EmitWasm", "LambekBackend.EmitWasmTests")


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def execute(*args, data=b""):
    return subprocess.run(args, cwd=ROOT, env=ENV, input=data, capture_output=True, timeout=120)


def checked(*args, data=b""):
    proc = execute(*args, data=data)
    require(proc.returncode == 0,
            f"{args} returned {proc.returncode}\n{proc.stderr.decode(errors='replace')}"
            f"\n{proc.stdout[:1024]!r}")
    return proc.stdout


def build(fast, no_build):
    tools = ["lambek_wasm", "lambek", "lambek_native"]
    modules = list(MODULES)
    if not fast:
        tools.append("lambek_extract")
        modules.append("LambekZip.Main")
    artifacts = [BIN / tool for tool in tools]
    artifacts += [BIN.parent / "lib/lean" / (m.replace(".", "/") + ".olean") for m in modules]
    missing = [path for path in artifacts if not path.is_file()]
    if no_build and missing:
        sys.exit(f"--no-build requires built artifacts, missing {', '.join(map(str, missing))}")
    if no_build or (fast and not missing):
        print("Reusing existing Lake artifacts without checking freshness", flush=True)
    else:
        subprocess.run([*LAKE, "--wfail", "build", *modules[1:], *tools], cwd=ROOT, env=ENV, check=True)
    subprocess.run([sys.executable, "tools/check_constructive.py", "--strict", "--modules", *MODULES],
                   cwd=ROOT, env=ENV, check=True)


def compile_wasm(src, tmp, *options):
    out = tmp / (src.stem + ("-no-opt" if "--no-opt" in options else "") + ".wasm")
    checked(BIN / "lambek_wasm", *options, "-o", out, src)
    checked("wasm-validate", "--enable-all", out)
    return out


def native(src, tmp, *options):
    out = tmp / (src.stem + ".native")
    checked(BIN / "lambek_native", *options, "--arch", "x86_64", "-o", out, src)
    return out


def check_guest_exit(module, expected):
    """Observe proc_exit at the import boundary on hosts reserving 126 and up.

    Wasmtime 51 refuses these statuses before forwarding them to the OS.
    Instantiate the same binary under Wasmtime's test runner. Only proc_exit
    may set the status. Any other import traps without setting it.
    """
    binary = "".join(f"\\{b:02x}" for b in module.read_bytes())
    script = module.with_suffix(".wast")
    script.write_text(f"""
(module $host
  (global $code (export "status") (mut i32) (i32.const -1))
  (func (export "fd_read") (param i32 i32 i32 i32) (result i32) unreachable)
  (func (export "fd_write") (param i32 i32 i32 i32) (result i32) unreachable)
  (func (export "clock_time_get") (param i32 i64 i32) (result i32) unreachable)
  (func (export "proc_exit") (param i32) local.get 0 global.set $code unreachable))
(register "wasi_snapshot_preview1" $host)
(module binary "{binary}")
(assert_trap (invoke "_start") "unreachable")
(assert_return (get $host "status") (i32.const {expected}))
""")
    checked("wasmtime", "wast", "-W", "tail-call", script)


def fixtures(tmp):
    cases = json.loads((CORPUS / "manifest.json").read_text())["fixtures"]
    cases = {c["file"]: c for c in cases if c["verify_ok"]}
    require(len(cases) == 12 and cases.keys() == {p.name for p in CORPUS.glob("*.lirt")},
            "expected all 12 M1 fixtures")
    for filename, case in cases.items():
        src = CORPUS / filename
        seed = tmp / (src.stem + ".seed")
        checked(BIN / "lambek", "build", "--ir", src, "--backend", "seed", "-o", seed)
        code, stdout = case["exit_code"], case["stdout"].encode()
        for exe in (native(src, tmp), seed):
            proc = execute(exe)
            require((proc.returncode, proc.stdout) == (code, stdout),
                    f"{exe.name} returned {proc.returncode}, stdout {proc.stdout!r}")
        for flags in [(), ("--no-opt",)]:
            module = compile_wasm(src, tmp, *flags)
            proc = execute(*WASMTIME, module)
            require(proc.stdout == stdout, f"{module.name} stdout {proc.stdout!r}")
            if (code >= 126 and not stdout and proc.returncode == 1
                    and b"exit with invalid exit status outside of [0..126)" in proc.stderr):
                check_guest_exit(module, code)
                print(f"{module.name} verified proc_exit({code}) with Wasmtime WAST")
            else:
                require(proc.returncode == code and not proc.stderr,
                        f"{module.name} returned {proc.returncode}, stderr {proc.stderr!r}")
    print("All 12 M1 fixtures agree across Wasm (both optimization modes), native and SeedX86")


# Serialize the same verified trees exercised by the constructive guards.
EXTRA_INPUTS = b"""
import LambekText.PrintLirt
import LambekBackend.EmitWasmTests
open LambekSpec LambekBackend.EmitWasmTests
def main (files : List String) : IO Unit := do
  let tests := [countdown false, countdown true, staticClosure, VerifyTests.vectorDispatch, signedBoundary,
                reuse, growth, mergeSplit, alignedCell 64, alignedCell 4096, alignedCell 65536, failures]
  for path in files, p in tests do
    IO.FS.writeFile path (LambekText.printLirt p)
"""


def extra_cases(tmp):
    # Wasmtime refuses memory.grow beyond these page budgets. The pinned
    # four-cell case leaves less than a page for all allocator metadata.
    pages = {"reuse": 32, "growth": 2048, "merge-split": 65, "align64": 2,
             "align4096": 2, "align65536": 2, "failures": 32}
    paths = [tmp / f"{stem}.lirt" for stem in ("direct", "indirect", "closure", "vector", "boundary", *pages)]
    checked(*LAKE, "env", "lean", "--stdin", "--run", "-", *paths, data=EXTRA_INPUTS)
    direct, indirect, closure, vector, boundary, *heap = paths
    for src in heap:
        module = compile_wasm(src, tmp, "--no-opt")
        limit = pages[src.stem] * 65536
        out = checked(*WASMTIME, "-W", f"max-memory-size={limit}", module)
        require(not out, f"unexpected output from {module.name}")
        print(f"{module.name} passed with a {limit // 1024} KiB linear memory limit")
    for src, op in [(direct, b"return_call"), (indirect, b"return_call_indirect")]:
        module = compile_wasm(src, tmp, "--no-opt")
        listing = checked("wasm-objdump", "-d", module)
        require(op in listing.split(), f"missing {op!r} in {module.name}")
        out = checked(*WASMTIME, "-W", "max-wasm-stack=32768", module)
        require(out == b"1000000\n", f"{module.name} count {out!r}")
    module = compile_wasm(closure, tmp, "--no-opt")
    proc = execute(*WASMTIME, module)
    require((proc.returncode, proc.stdout) == (42, b""), f"closure tail call failed {proc.stderr!r}")
    require(checked(*WASMTIME, compile_wasm(vector, tmp, "--no-opt")) == b"",
            "unexpected vectorDispatch output")
    require(checked(*WASMTIME, compile_wasm(boundary, tmp, "--no-opt")) == b"9223372036854775808\n",
            "signed division or switch boundary mismatch")
    print("Direct and indirect tail calls each completed 1,000,000 iterations on a 32 KiB stack")


def zip_parity(tmp):
    src = tmp / "zip.lirb"
    checked(*LAKE, "env", BIN / "lambek_extract", "--module", "LambekZip.Main",
            "--entry", "LambekZip.Main.runMain", "--emit", "lirb", "--out", src)
    module = compile_wasm(src, tmp, "-j", "4")
    exe = native(src, tmp, "-j", "4")

    def request(mode, param, data):
        packet = struct.pack("<II", mode, param) + data
        wasm = checked(*WASMTIME, module, data=packet)
        host = checked(exe, data=packet)
        require(wasm == host, f"native/Wasm byte mismatch for mode {mode} on {len(data)} bytes")
        return wasm

    # Short literal streams have a common encoding. Longer streams may
    # choose different matches and Huffman trees, so cross-decode both ways.
    short = b"abc"
    large = bytes(range(256)) * 1000 + b"\x00LambekZip\xff" * 987
    for fmt, bits in enumerate((-15, 15, 31)):
        for data in (b"", short, large):
            encoded = request(fmt + 3, 6, data)
            reference = zlib.compress(data, level=6, wbits=bits)
            if data != large:
                # gzip.compress uses OS=255, as does LambekZip's fixed header.
                literal = gzip.compress(data, compresslevel=6, mtime=0) if bits == 31 else reference
                require(encoded == literal, f"literal stream mismatch for wbits={bits}")
            require(zlib.decompress(encoded, bits) == data, f"zlib decode failed for wbits={bits}")
            for stream in (encoded, reference):
                require(request(fmt, 0, stream) == data, f"round trip failed for wbits={bits}")
        print(f"LambekZip wbits={bits} passed native byte parity and Python zlib cross-decoding")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true",
                        help="reuse available builds and skip LambekZip parity")
    parser.add_argument("--no-build", action="store_true",
                        help="require existing artifacts and skip Lake builds")
    args = parser.parse_args()
    if args.fast:
        print("FAST (LambekZip parity skipped)", flush=True)
    build(args.fast, args.no_build)
    with tempfile.TemporaryDirectory(prefix="lambek-wasm-") as dirname:
        tmp = Path(dirname)
        fixtures(tmp)
        extra_cases(tmp)
        if not args.fast:
            zip_parity(tmp)


if __name__ == "__main__":
    main()
