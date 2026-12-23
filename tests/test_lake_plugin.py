#!/usr/bin/env python3
"""Exercise the installed compiler tools and a separate Lake dependency consumer."""

import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
M1 = ROOT / "examples/m1"
LOCK = ("flock", "/tmp/lambek-v2-lake.lock")
LAKE = (*LOCK, "lake")
CLI = (*LAKE, "exe", "lambek")
TOOLS = ("lambek", "lambek_extract", "lambek_llvm", "lambek_wasm", "lambek_native")
ENV = dict(os.environ, LEAN_NUM_THREADS="1")
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAMBEK_RUNTIME_DIR"):
    ENV.pop(key, None)


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def run(*cmd, cwd=ROOT, code=0, env=ENV):
    proc = subprocess.run(cmd, cwd=cwd, env=env, input=b"", capture_output=True, timeout=600)
    require(proc.returncode == code,
            f"{cmd} returned {proc.returncode}, expected {code}\n"
            f"{proc.stderr.decode(errors='replace')}\n{proc.stdout[:1024]!r}")
    return proc


def same(left, right):
    require(left.read_bytes() == right.read_bytes(), f"byte mismatch: {left} vs {right}")


def execute(path, target, code, stdout):
    if target == "wasm32":
        run("wasm-validate", "--enable-all", path)
        runner = ("wasmtime", "run", "-W", "tail-call")
    else:
        elf = path.read_bytes()
        machine = {"x86_64": 62, "aarch64": 183}[target]
        require(elf.startswith(b"\x7fELF\x02\x01") and struct.unpack_from("<H", elf, 18)[0] == machine,
                f"{path} is not a {target} ELF64")
        headers = run("readelf", "-l", path).stdout
        require(b"INTERP" not in headers and b"DYNAMIC" not in headers, f"dynamic linkage in {path}")
        runner = ("qemu-aarch64-static",) if target == "aarch64" else ()
    proc = run(*runner, path, code=code)
    require(proc.stdout == stdout and not proc.stderr,
            f"{path}: stdout {proc.stdout!r}, stderr {proc.stderr!r}")


def extraction(work):
    text, binary = work / "test.lirt", work / "test.lirb"
    extract = (*LOCK, BIN / "lambek_extract", "--module", "LambekExtract.Tests",
               "--entry", "LambekExtract.Tests.entryStaticRoWide")
    run(*extract, "--emit", "lirt", "--out", text)
    run(*extract, "--emit", "lirb", "--out", binary)
    require(binary.read_bytes().startswith(b"LIRB\x01"), "missing LIRB v1 header")
    require(run(*extract).stdout == text.read_bytes(), "changed default extraction")
    require(run(*extract, "--emit", "lirb").stdout == binary.read_bytes(), "binary stdout")
    # Debug names are text-only. Compare canonical text after parsing.
    tmp = work / "canonical.lirt"
    run(*CLI, "convert", binary, "-o", tmp, "--to", "lirt")
    require(run(*CLI, "print", text).stdout == tmp.read_bytes(), "canonical print")
    back = work / "roundtrip.lirb"
    run(*CLI, "convert", tmp, "--to", "lirb", "-o", back)
    same(binary, back)
    require(run(*CLI, "verify", back).stdout == run(*CLI, "verify", text).stdout, "verify parity")
    ll = run(*extract, "--emit", "ll", "--arch", "aarch64").stdout
    require(ll == run(BIN / "lambek_llvm", back, "--target", "aarch64").stdout, "LLVM extraction")
    parallel = work / "parallel.lirb"
    run(*extract[:-1], "LambekExtract.Tests.entryParallel", "--opt", "--emit", "lirb", "--out", parallel)
    require(run(*CLI, "verify", parallel).stdout.endswith(b"solo=false\n"), "parallel summary")
    print("PASS  canonical extraction, binary stdout, canonical printing and both conversions", flush=True)


def parity(work):
    for name in ("fib", "box", "vtable"):
        text, binary = M1 / f"{name}.lirt", work / f"{name}.lirb"
        run(*CLI, "convert", text, "-o", binary)
        back = work / f"{name}.lirt"
        run(*CLI, "convert", binary, "-o", back)
        same(text, back)
        for kind, tool, flags in [
            ("x86", "lambek_native", ["--arch", "x86_64"]),
            ("arm", "lambek_native", ["--arch", "aarch64"]),
            ("wasm", "lambek_wasm", []),
            ("ll", "lambek_llvm", ["--target", "x86_64"]),
            ("arm.ll", "lambek_llvm", ["--target", "aarch64"]),
        ]:
            outputs = []
            for src in (text, binary):
                out = work / f"{src.name}.{kind}"
                cmd = (BIN / tool, *flags, "-o", out, src)
                if tool == "lambek_llvm":
                    cmd = (BIN / tool, src, *flags, "-o", out)
                run(*cmd)
                outputs.append(out)
            same(*outputs)
            magic = b"target triple" if tool == "lambek_llvm" else (
                b"\0asm" if kind == "wasm" else b"\x7fELF\x02")
            require(magic in outputs[0].read_bytes()[:512], f"invalid {kind} for {name}")
        require(run(BIN / "lambek_native", "--verify-only", binary).stdout == b"OK\n",
                "binary native verification")
    print("PASS  fib, box, vtable byte parity for both ELF64 targets, Wasm and both LLVM targets",
          flush=True)


def seed_backend(work):
    tool = BIN / "lambek"
    for case in json.loads((M1 / "manifest.json").read_text())["fixtures"]:
        src = M1 / case["file"]
        run(tool, "verify", src, code=0 if case["verify_ok"] else 1)
        if case["verify_ok"]:
            require(run(tool, "print", src).stdout == src.read_bytes(), f"seed print {src}")
            elf = work / "seed"
            run(tool, "build", "--ir", src, "--backend", "seed", "-o", elf)
            execute(elf, "x86_64", case["exit_code"], case["stdout"].encode())
    print("PASS  seed backend verify, canonical print and execution against the M1 manifest", flush=True)


def build_ir(work):
    fib = work / "fib.lirb"
    for src in (fib, M1 / "fib.lirt"):
        summary = run(*CLI, "verify", src).stdout
        require(summary == b"OK: 1 funcs, 0 statics, solo=true\n", f"verify {src}: {summary!r}")
    for backend, target, extra in [
        ("native", "x86_64", ["--opt", "--save-lirb", work / "saved.lirb"]),
        ("native", "aarch64", []),
        ("wasm", "wasm32", []),
        ("llvm", "x86_64", ["--opt-level", "O2", "--runtime-dir", ROOT / "runtime"]),
        ("llvm", "aarch64", ["--no-opt"]),
    ]:
        out = work / f"fib-{backend}-{target}"
        env = dict(ENV, LAMBEK_RUNTIME_DIR=str(ROOT / "runtime")) if target == "aarch64" else ENV
        run(*CLI, "build", "--ir", fib, "--backend", backend, "--target", target,
            *extra, "-o", out, env=env)
        execute(out, target, 55, b"55\n")
        if backend == "native":
            require(stat.S_IMODE(out.stat().st_mode) == 0o755, f"wrong permissions on {out}")
            same(out, work / ("fib.lirt.x86" if target == "x86_64" else "fib.lirt.arm"))
        if backend == "wasm":
            same(out, work / "fib.lirt.wasm")
    same(fib, work / "saved.lirb")
    run(*CLI, "build", "--ir", M1 / "box.lirt", "--no-opt", "-o", work / "plain")
    run(BIN / "lambek_native", "--no-opt", "-o", work / "reference", work / "box.lirb")
    same(work / "plain", work / "reference")
    print("PASS  lake exe lambek build --ir, static linking, execution and optimization flags",
          flush=True)


DEMO = """import LambekStd.LinBuf
import LambekStd.Io

namespace DemoApp
open LambekStd

def runMain : BaseIO UInt64 := do
  let some b := LinBuf.alloc 3 | return 101
  let b := ((b.push 79).push 75).push 10
  let (b, ok) ← Io.writeAllStdout b
  return b.freeThen (if ok then 7 else 102)

end DemoApp
"""


def external(project):
    project.mkdir()
    # A non-default build directory ensures --module really honors Lake's LEAN_PATH.
    (project / "lakefile.toml").write_text(f"""name = "demo-app"
buildDir = "artifacts"

[[require]]
name = "lambek"
path = {json.dumps(str(ROOT))}

[[lean_lib]]
name = "DemoApp"

[[lean_lib]]
name = "DemoProof"

[[lean_exe]]
name = "kernel"
root = "Kernel"
""")
    (project / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
    src = project / "DemoApp.lean"
    src.write_text(DEMO)
    run(*LAKE, "--wfail", "build", "DemoApp", cwd=project)
    entry = "DemoApp.runMain"
    for backend, target in [("native", "x86_64"), ("native", "aarch64"),
                            ("llvm", "x86_64"), ("wasm", "wasm32")]:
        out = project / f"{backend}-{target}"
        args = [] if backend == "wasm" else ["--target", target]
        if out.name == "native-x86_64":
            args += ["--save-lirb", "demo.lirb"]
        run(*CLI, "build", "--module", "DemoApp", "--entry", entry, "--backend", backend,
            *args, "-o", out.name, cwd=project)
        execute(out, target, 7, b"OK\n")
    print("PASS  external Lake dependency, all four artifacts printed OK and exited 7", flush=True)

    # Exercise the file loader and explicit search paths outside the consumer's Lake environment.
    ref = project / "native-x86_64"
    for name, args in [
        ("file", ["--file", src, "--entry", entry]),
        ("module", ["--module", "DemoApp", "--entry", entry, "--lean-path", project,
                    "--lean-path", project / "artifacts/lib/lean"]),
        ("replay", ["--ir", project / "demo.lirb"]),
    ]:
        out = project / name
        run(*CLI, "build", *args, "-o", out)
        same(ref, out)
    print("PASS  identical binaries from --file, --module with --lean-path and --save-lirb replay",
          flush=True)


def audit(project):
    (project / "Kernel.lean").write_text("import LambekKernel.Main\n")
    (project / "DemoProof.lean").write_text(
        "theorem demo (a b : Prop) (h : a ↔ b) : a = b := propext h\n")
    for target in ("kernel", "DemoProof"):
        run(*LAKE, "--wfail", "build", target, cwd=project)
    cmd = (*CLI, "audit", "DemoProof")
    kernel = project / "artifacts/bin/kernel"
    for threads, policy in [(1, "std"), (2, "propext"), (4, "constructive"), (8, "allow-all")]:
        result = run(*cmd, "--kernel-bin", kernel, "--policy", policy, "--threads", str(threads),
                     cwd=project)
        require(b"OK: DemoProof (" in result.stdout and b"decls," in result.stdout,
                f"kernel check: {result.stdout!r}")
    result = run(*cmd, "--kernel-bin", kernel, "--policy", "none", code=1, cwd=project)
    require(b"kernel rejected DemoProof" in result.stderr, result.stderr)
    print("PASS  direct .olean kernel audit at 1/2/4/8 threads and propext rejection under none",
          flush=True)


def diagnostics(work):
    tool = BIN / "lambek"
    help_text = run(tool, "--help").stdout
    require(b"audit" in help_text and help_text == run(tool, "-h").stdout, "usage")
    out = work / "untouched.lirb"
    binary = (work / "fib.lirb").read_bytes()
    for suffix, payload, diagnostic in [
        ("lirt", b"\xff", b"UTF-8"), ("lirb", b"LIRB\x01", b"truncated LIRB"),
        ("lirb", binary + b"\0", b"trailing LIRB"),
        ("lirb", (M1 / "fib.lirt").read_bytes(), b"expected LIRB"),
        ("unknown", binary, b"expected .lirt or .lirb"),
    ]:
        bad = work / f"malformed.{suffix}"
        bad.write_bytes(payload)
        for args in [(tool, "verify", bad), (tool, "convert", bad, "-o", out),
                     (BIN / "lambek_native", "--verify-only", bad),
                     (BIN / "lambek_wasm", "-o", out, bad),
                     (BIN / "lambek_llvm", bad, "--target", "x86_64", "-o", out)]:
            proc = run(*args, code=1)
            require(diagnostic in proc.stderr, f"{args}: {proc.stderr!r}")
    invalid = M1 / "reject/double_use.lirt"
    fib = M1 / "fib.lirt"
    for args in [
        ("verify", invalid), ("convert", invalid, "-o", out),
        ("convert", fib, "--to", "ll", "-o", out),
        ("build", "--ir", invalid, "-o", out),
        ("build", "--ir", fib, "--module", "X", "-o", out),
        ("build", "--ir", fib, "--opt", "--no-opt", "-o", out),
        ("build", "--ir", fib, "--backend", "wasm", "--target", "aarch64", "-o", out),
        ("build", "--ir", fib, "--backend", "llvm", "--opt-level", "O1", "-o", out),
        ("build", "--ir", fib, "--save-lirb", out, "-o", out),
        ("build", "--ir", fib), ("build", "--module", "DemoApp", "-o", out),
        ("audit", "X", "--kernel-bin", "/bin/true", "--threads", "3"),
        ("audit", "X", "--kernel-bin", "/bin/true", "--policy", "bad"),
        ("audit", "X"),
    ]:
        proc = run(tool, *args, code=1)
        require(proc.stderr.startswith(b"lambek: ") and not proc.stdout, f"{args}: {proc}")
    require(not out.exists(), "rejected command wrote output")
    print("PASS  malformed LIRT and LIRB, invalid ownership and command line diagnostics", flush=True)


def main():
    for target in (*TOOLS, "LambekExtract.Tests"):
        run(*LAKE, "--wfail", "build", target)
    print("PASS  warning-free Lake builds", flush=True)
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="lambek-plugin-") as tmp:
        work = Path(tmp)
        extraction(work)
        parity(work)
        seed_backend(work)
        build_ir(work)
        external(work / "project")
        audit(work / "project")
        diagnostics(work)


if __name__ == "__main__":
    main()
