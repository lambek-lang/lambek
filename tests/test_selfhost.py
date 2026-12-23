#!/usr/bin/env python3
"""SH-3 Solo compiler parity and SH-4 fixed point.

Run --quick for M1 and Zip parity. Run --full to add self-compilation.
On Linux, --full checks Wasmtime self-compilation for x86-64 and
--release adds the AArch64 target.
On Apple Silicon, use only Lake, Lambek and cc; --output-dir DIR keeps
lambekc and lambekc.lirb. On Linux, --full also checks LLVM and Kernel;
pass --rpi400 [SSH_HOST] to repeat both target builds on the board.
LAMBEK_SELFHOST_RSS_MIB sets the compiler RSS limit (default 2650 MiB,
checked at exit on macOS).
LAMBEK_SELFHOST_TIMEOUT_S limits each child to 1800 seconds by default.
"""

import argparse
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import time

from test_g5_ddc import BIN, CORPUS, ROOT, WASMTIME, check_elf, fixtures

ARCHES = ("x86_64", "aarch64")
DARWIN = "arm64-darwin"
TARGETS = (*ARCHES, DARWIN)  # SelfHost.runMain wire order
ON_MAC = platform.system() == "Darwin"
LAKE = ("flock", "/tmp/lambek-v2-lake.lock", "env", "LEAN_NUM_THREADS=1",
        "lake", "--wfail", "build")
MODULE = "LambekOracles.SelfHost"
RSS_LIMIT_MIB = int(os.environ.get("LAMBEK_SELFHOST_RSS_MIB", "2650"))
TIMEOUT_S = int(os.environ.get("LAMBEK_SELFHOST_TIMEOUT_S", "1800"))


def run(*cmd, data=b"", output=None, expected=0, label=None, limit_mib=None):
    """Use files for binary streams so wait4 can measure each child separately."""
    with tempfile.TemporaryFile() as src, (output.open("wb") if output else
                                           tempfile.TemporaryFile()) as dst:
        src.write(data)
        src.seek(0)
        start = time.monotonic()
        stopped = None
        with subprocess.Popen(cmd, cwd=ROOT, stdin=src, stdout=dst) as proc:
            try:
                while True:
                    pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        break
                    if time.monotonic() - start >= TIMEOUT_S:
                        raise subprocess.TimeoutExpired(cmd, TIMEOUT_S)
                    if limit_mib and not ON_MAC:
                        memory = Path(f"/proc/{proc.pid}/status").read_text()
                        peak = re.search(r"^VmHWM:\s+(\d+)", memory, re.M)
                        if peak and int(peak[1]) >= limit_mib * 1024:
                            stopped = next((s for s in memory.splitlines() if s.startswith("VmSize:")), "")
                            proc.kill()
                            _, status, usage = os.wait4(proc.pid, 0)
                            break
                    time.sleep(0.01)
                proc.returncode = os.waitstatus_to_exitcode(status)
            except BaseException:
                proc.kill()
                raise
        elapsed = time.monotonic() - start
        peak_kib = usage.ru_maxrss // 1024 if ON_MAC else usage.ru_maxrss
        if label or proc.returncode != expected:
            print(f"{label or cmd[0]}  {elapsed:.3f}s  peak {peak_kib} KiB", flush=True)
        if ON_MAC and limit_mib and peak_kib >= limit_mib * 1024:
            stopped = f"peak {peak_kib} KiB"
        if stopped is not None:
            raise RuntimeError(f"{label or cmd[0]} reached the {limit_mib} MiB RSS limit ({stopped})")
        if proc.returncode != expected:
            raise RuntimeError(f"{cmd} returned {proc.returncode}, expected {expected}")
        if output is None:
            dst.seek(0)
            return dst.read()


def report(path):
    data = path.read_bytes()
    print(f"{path.name}  {len(data)} bytes  sha256 {hashlib.sha256(data).hexdigest()}", flush=True)


def extract(module, path):
    options = ["--arena"] if module == MODULE else []
    run(BIN / "lambek_extract", *options, "--module", module, "--entry", module + ".runMain",
        "--emit", "lirb", "--out", path, label=f"extract {module}")
    report(path)
    if module == MODULE:
        verified = run(BIN / "lambek", "verify", path, label="verifyProg").decode().strip()
        print(verified, flush=True)
        if "solo=true" not in verified:
            raise AssertionError("lambekc must be Solo")
    return path


def native(src, arch, path, flags=3):
    options = []
    if not flags & 1:
        options.append("--no-opt")
    if not flags & 2:
        options.append("--no-symtab")
    label = f"leanc {src.stem} {arch}" if src.stat().st_size > 65536 else None
    if arch == DARWIN:
        run(BIN / "lambek", "build", "--ir", src, "--target", arch, "--jobs", "4",
            "--emit-obj", *options, "-o", path, label=label)
    else:
        run(BIN / "lambek_native", "-j", "4", "--arch", arch, *options, src, "-o", path,
            label=label)
        check_elf(path, arch)
    return path


def compare(host, cmd, src, arch, ref, out, flags=3):
    label = f"{host} {src.stem} {arch} flags={flags}"
    packet = bytes((TARGETS.index(arch), flags)) + src.read_bytes()
    run(*cmd, data=packet, output=out, label=label, limit_mib=RSS_LIMIT_MIB)
    actual, expected = out.read_bytes(), ref.read_bytes()
    digest = hashlib.sha256(actual).hexdigest()
    wanted = hashlib.sha256(expected).hexdigest()
    if digest != wanted or actual != expected:
        raise AssertionError(f"{label} sha256 {digest} != {wanted}")
    print(f"  PASS {len(actual)} bytes  sha256 {digest}", flush=True)
    if arch != DARWIN:
        out.chmod(0o700)
    return out


def wasm_host(work, compiler):
    module = work / "lambekc.wasm"
    run(BIN / "lambek_wasm", "-j", "4", "-o", module, compiler, label="EmitWasm")
    run("wasm-validate", "--enable-all", module, label="wasm-validate")
    report(module)
    # Compile once in the private work directory. Serial Cranelift compilation
    # keeps the largest function from competing for RAM with other workers.
    compiled = module.with_suffix(".cwasm")
    run("wasmtime", "compile", "-W", "tail-call", "-C", "parallel-compilation=n",
        "-o", compiled, module, label="Wasmtime compile", limit_mib=RSS_LIMIT_MIB)
    return (*WASMTIME, "-W", "max-wasm-stack=16777216", "--allow-precompiled", compiled)


def check_protocol(exe, valid, arch):
    header = bytes((TARGETS.index(arch), 3))
    packet = header + valid
    for data, expected in [(b"", 2), (header[:1], 2), (b"\x04\x03" + valid, 2),
                           (header, 1), (packet[:-1], 1), (packet + b"x", 1)]:
        if run(exe, data=data, expected=expected):
            raise AssertionError("invalid input produced output")


INDEX_TEST = """
import LambekOracles.CodecBinFast
open LambekOracles.CodecBinFast LambekStd

def main (files : List String) : IO Unit := do
  for file in files do
    let r := RoBytes.ofByteArray (← IO.FS.readBinFile file)
    let p ← IO.ofExcept (decodeProgRo r)
    let (h, spans) ← IO.ofExcept (indexProgRo r)
    unless h.funcs == p.funcs.map (fun f => {f with body := .trap 0}) do
      throw (IO.userError s!"incorrect function headers in {file}")
    let mut fs := []
    for (a,b) in spans do
      let f ← IO.ofExcept (decodeFuncAtRo r a b)
      if let .ok _ := decodeFuncAtRo r a (b-1) then
        throw (IO.userError s!"accepted shortened span in {file}")
      fs := f :: fs
    unless {h with funcs := fs.reverse} == p do
      throw (IO.userError s!"indexed decode mismatch in {file}")
"""


def check_index(inputs):
    run(*LAKE[:-1], "env", "lean", "--stdin", "--run", "-", *inputs,
        data=INDEX_TEST.encode(), label="indexed LIRB reconstruction")
    print(f"PASS indexed reconstruction of {len(inputs)} programs", flush=True)


def m1_inputs(work, exe, arch):
    for filename, case in fixtures().items():
        src = work / Path(filename).with_suffix(".lirb")
        run(BIN / "lambek", "convert", CORPUS / filename, "-o", src)
        if src.stem == "fib":
            check_protocol(exe, src.read_bytes(), arch)
        yield src, case, [3, 2, 1, 0] if src.stem == "fib" else [3, 2]


def quick(work, x64, a64, wasm):
    out = work / "actual"
    hosts = [("x64", (x64,)), ("qemu", ("qemu-aarch64-static", a64)), ("wasmtime", wasm)]
    inputs = []
    for src, _, modes in m1_inputs(work, x64, "x86_64"):
        inputs.append(src)
        for arch in ARCHES:
            for flags in modes:
                ref = native(src, arch, work / "reference", flags)
                for host, cmd in hosts:
                    compare(host, cmd, src, arch, ref, out, flags)
    print("M1 passed on three hosts for all 12 fixtures, both targets and both optimization modes",
          flush=True)
    src = extract("LambekZip.Main", work / "LambekZip.lirb")
    check_index([*inputs, src])
    for arch in ARCHES:
        ref = native(src, arch, work / f"zip-{arch}")
        compare("x64", (x64,), src, arch, ref, out)
    for arch in ARCHES:
        compare("wasmtime", wasm, src, arch, work / f"zip-{arch}", out)
    return src


def llvm_host(work, compiler):
    ir, exe = work / "compiler.ll", work / "compiler-llvm"
    linker = Path(run("lean", "--print-prefix").decode().strip()) / "bin/ld.lld"
    if not linker.is_file():
        linker = shutil.which("ld.lld")
        if not linker:
            raise RuntimeError("LLVM comparison requires ld.lld")
    run(BIN / "lambek_llvm", compiler, "--target", "x86_64", "-o", ir, label="EmitLLVM")
    run("clang", "--target=x86_64-unknown-linux-gnu", "-O3", "-mcx16", "-static", "-nostdlib",
        f"--ld-path={linker}", ir, ROOT / "runtime/llvm_rt_x86_64.s", "-o", exe, label="clang -O3")
    check_elf(exe, "x86_64")
    return exe


def on_board(work, host, compiler, x64, a64, ssh_key=None):
    ssh = ["ssh", "-T", "-o", "BatchMode=yes"]
    if ssh_key:
        ssh += ["-i", str(ssh_key)]
    ssh += ["--", host]
    ssh = tuple(ssh)
    remote = run(*ssh, "mktemp -d /tmp/lambek-sh4.XXXXXXXXXX").decode().strip()
    if not re.fullmatch(r"/tmp/lambek-sh4\.[a-zA-Z0-9]{10}", remote):
        raise RuntimeError(f"unexpected remote directory {remote!r}")
    try:
        run(*ssh, f"umask 077 && cat > {remote}/cc && chmod 700 {remote}/cc",
            data=a64.read_bytes())
        for arch, ref in zip(ARCHES, (x64, a64)):
            compare("RPi400", (*ssh, f"{remote}/cc"), compiler, arch, ref, work / "board")
    finally:
        run(*ssh, f"rm -f {remote}/cc && rmdir {remote}")


def full(work, compiler, x64, a64, wasm, app, host, ssh_key=None, *, release=False):
    # compare checks both the digest and the bytes, establishing the fixed point.
    stage1 = compare("stage0", (x64,), compiler, "x86_64", x64, work / "lambekc1")
    arm = compare("stage1", (stage1,), compiler, "aarch64", a64, work / "lambekc-a64")
    llvm = llvm_host(work, compiler)
    for arch, ref in zip(ARCHES, (x64, arm)):
        compare("LLVM -O3", (llvm,), compiler, arch, ref, work / "from-llvm")
        if arch == "x86_64" or release:
            compare("wasmtime", wasm, compiler, arch, ref, work / "from-wasm")
    if host:
        on_board(work, host, compiler, stage1, arm, ssh_key)
    kernel = extract("LambekKernel.Main", work / "LambekKernel.lirb")
    for arch in ARCHES:
        compare("stage1", (stage1,), app, arch, work / f"zip-{arch}", work / "actual")
        ref = native(kernel, arch, work / "kernel")
        compare("stage1", (stage1,), kernel, arch, ref, work / "actual")


def darwin(work, full_build, output_dir):
    subprocess.run(["lake", "--wfail", "build", MODULE, "lambek_extract", "lambek",
                    "LambekZip.Main"], cwd=ROOT, check=True)
    compiler = extract(MODULE, work / "lambekc.lirb")
    runtime = work / "runtime.o"
    run("cc", "-O2", "-c", ROOT / "runtime/llvm_rt_darwin_arm64.c", "-o", runtime)

    def link_compiler(obj):
        # Keep the basename stable: it is part of the ad-hoc code signature.
        stage = obj.with_suffix("")
        stage.mkdir()
        run("cc", obj, runtime, "-o", stage / "lambekc")
        return stage / "lambekc"

    seed = native(compiler, DARWIN, work / "stage0.o")
    report(seed)
    exe = stage0 = link_compiler(seed)
    if full_build:
        for i in (1, 2):
            obj = compare(f"stage{i-1}", (exe,), compiler, DARWIN, seed, work / f"stage{i}.o")
            exe = link_compiler(obj)
            if exe.read_bytes() != stage0.read_bytes():
                raise AssertionError(f"stage{i} linked executable differs from stage0")
        print("PASS stage0 == stage1 == stage2 (Mach-O objects and executables)", flush=True)
    report(exe)

    for src, case, modes in m1_inputs(work, exe, DARWIN):
        for flags in modes:
            ref = native(src, DARWIN, work / "reference.o", flags)
            obj = compare("macOS", (exe,), src, DARWIN, ref, work / "actual.o", flags)
            app = work / src.stem
            run("cc", obj, runtime, "-o", app)
            if run(app, expected=case["exit_code"]) != case["stdout"].encode():
                raise AssertionError(f"{src.stem}: unexpected stdout")
    src = extract("LambekZip.Main", work / "LambekZip.lirb")
    ref = native(src, DARWIN, work / "zip.o")
    compare("macOS", (exe,), src, DARWIN, ref, work / "actual.o")
    if output_dir:
        output_dir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(compiler, output_dir)
        shutil.copy2(exe, output_dir)
    print("macOS arm64 self-host checks passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--quick", action="store_true", help="run application parity (default)")
    modes.add_argument("--full", action="store_true", help="also run fixed point (and Linux DDC)")
    modes.add_argument("--release", action="store_true",
                       help="run --full plus Wasmtime AArch64 self-compilation on Linux")
    parser.add_argument("--output-dir", type=Path, help="keep macOS compiler and LIRB here")
    parser.add_argument("--rpi400", nargs="?", const="rpi400", metavar="SSH_HOST")
    parser.add_argument("--ssh-key", type=Path, default=None, help="optional SSH identity file for --rpi400")
    args = parser.parse_args()
    full_build = args.full or args.release
    if ON_MAC:
        if platform.machine() != "arm64" or args.rpi400 or args.ssh_key:
            parser.error("macOS self-hosting requires native arm64 and no remote board")
        with tempfile.TemporaryDirectory(prefix="lambek-darwin-") as tmp:
            return darwin(Path(tmp), full_build, args.output_dir)
    if args.output_dir:
        parser.error("--output-dir requires macOS arm64")
    if args.rpi400 and not full_build:
        parser.error("--rpi400 requires --full or --release")
    targets = [MODULE, "lambek_extract", "lambek_native", "lambek_wasm", "lambek", "LambekZip.Main"]
    if full_build:
        targets += ["lambek_llvm", "LambekKernel.Main"]
    subprocess.run([*LAKE, *targets], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="lambek-sh3-") as tmp:
        work = Path(tmp)
        compiler = extract(MODULE, work / "lambekc.lirb")
        x64 = native(compiler, "x86_64", work / "lambekc0_x64")
        a64 = native(compiler, "aarch64", work / "lambekc0_a64")
        for path in (x64, a64):
            report(path)
        wasm = wasm_host(work, compiler)
        app = quick(work, x64, a64, wasm)
        if full_build:
            full(work, compiler, x64, a64, wasm, app, args.rpi400, args.ssh_key, release=args.release)
        tier = "release" if args.release else "full" if args.full else "quick"
        print(f"Self-host checks passed ({tier})", flush=True)


if __name__ == "__main__":
    main()
