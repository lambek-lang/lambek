#!/usr/bin/env python3
"""G5-5. Bootstrap output identity, canonical wires and executable parity.

Run from any directory with python3 .../test_g5_ddc.py [--json report.json].
The two compiler hosts must emit the same bytes. Independently implemented
backends must agree on observations, including the bytes emitted by Zip.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".lake/build"
BIN = BUILD / "bin"
CORPUS = ROOT / "examples/m1"
TOOLS = ("lambek", "lambek_native", "lambek_llvm", "lambek_wasm", "lambek_extract")
APPS = ("LambekZip", "LambekKernel")
ARCHES = {"x86_64": "x64", "aarch64": "a64"}
LAKE = ("flock", "/tmp/lambek-v2-lake.lock", "lake")
WASMTIME = ("wasmtime", "run", "-W", "tail-call")


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def run(*cmd, data=b"", check=True, timeout=300):
    proc = subprocess.run(cmd, input=data, cwd=ROOT, capture_output=True, timeout=timeout)
    if check and proc.returncode:
        raise RuntimeError(f"{' '.join(map(str, cmd))} exited {proc.returncode}\n"
                           + (proc.stdout + proc.stderr).decode(errors="replace")[-4096:])
    return proc


def sha(data):
    return hashlib.sha256(data).hexdigest()


def identical(label, left, right):
    a, b = sha(left), sha(right)
    require(a == b and left == right, f"CIRCUIT_BREAKER: {label} {a} != {b}")
    return a


def fixtures():
    manifest = json.loads((CORPUS / "manifest.json").read_text())["fixtures"]
    cases = {c["file"]: c for c in manifest if c["verify_ok"]}
    require(len(cases) == 12 and cases.keys() == {p.name for p in CORPUS.glob("*.lirt")},
            "expected the 12 verified M1 fixtures")
    return cases


def check_elf(path, arch):
    head = path.read_bytes()[:20]
    require(head[:6] == b"\x7fELF\x02\x01" and
            int.from_bytes(head[18:20], "little") == {"x86_64": 62, "aarch64": 183}[arch],
            f"{path} expected {arch} ELF64")
    headers = run("readelf", "-lW", path).stdout
    require(b"INTERP" not in headers and b"DYNAMIC" not in headers, f"{path} needs runtime linking")


def native(src, arch, exe):
    run(BIN / "lambek_native", "-j", "4", "--arch", arch, src, "-o", exe)
    check_elf(exe, arch)
    return exe


def llvm(src, arch, exe, linker):
    ir = exe.with_suffix(".ll")
    run(BIN / "lambek_llvm", src, "--target", arch, "-o", ir)
    flags = (["-mcx16"] if arch == "x86_64" else
             ["-march=armv8-a", "-mno-outline-atomics",
              "-Wl,-z,max-page-size=0x10000,-z,common-page-size=0x10000"])
    run("clang", f"--target={arch}-unknown-linux-gnu", "-O3", "-static", "-nostdlib",
        f"--ld-path={linker}", *flags, ir, ROOT / f"runtime/llvm_rt_{arch}.s", "-o", exe)
    check_elf(exe, arch)
    return exe


def wasm(src, module):
    run(BIN / "lambek_wasm", "-j", "4", "-o", module, src)
    return (*WASMTIME, module)


def runner(exe, arch):
    return ("qemu-aarch64-static", exe) if arch == "aarch64" else (exe,)


def leanc(app, exe):
    # Independent reference from the same Lean source (leanc cannot read LIRB).
    # Follow the module imports in Lake's generated C, excluding unrelated tests.
    todo = [app + ".Main"]
    sources = {}
    while todo:
        module = todo.pop()
        if module in sources:
            continue
        path = (BUILD / "ir").joinpath(*module.split(".")).with_suffix(".c")
        sources[module] = path
        with path.open() as f:
            imports = next(line for line in f if line.startswith("// Imports:"))
        todo.extend(re.findall(r"\bimport (Lambek[\w.]+)", imports))
    run("leanc", "-O3", *sources.values(), "-o", exe)
    return (exe,)


def wire_gate(work):
    results = {}
    for app in APPS:
        stem = "lambek_" + app[6:].lower()
        text, binary = (work / f"{stem}.{ext}" for ext in ("lirt", "lirb"))
        for path in (text, binary):
            run(BIN / "lambek_extract", "--module", app + ".Main", "--entry", app + ".Main.runMain",
                "--emit", path.suffix[1:], "--out", path)
        encoded, decoded = work / "converted.lirb", work / "converted.lirt"
        run(BIN / "lambek", "convert", text, "-o", encoded)
        run(BIN / "lambek", "convert", encoded, "-o", decoded)
        a, b = run(BIN / "lambek", "print", text).stdout, binary.read_bytes()
        require(0 < len(b) < len(a), f"{app} LIRB did not compress")
        row = dict(lirt_bytes=len(a), lirb_bytes=len(b), compression_ratio=len(a) / len(b),
                   lirt_sha256=identical(app + " text round trip", a, decoded.read_bytes()),
                   lirb_sha256=identical(app + " binary extraction", b, encoded.read_bytes()),
                   elf_sha256={})
        for arch, suffix in ARCHES.items():
            ref = native(text, arch, work / "from-text")
            out = native(binary, arch, work / f"{stem.replace('_', '-')}-native-{suffix}")
            row["elf_sha256"][arch] = identical(f"{app} {arch} native LIRT vs LIRB",
                                               ref.read_bytes(), out.read_bytes())
        results[app] = row
        print(f"  {app} {len(a):,} → {len(b):,} bytes ({len(a)/len(b):.2f}×)", flush=True)
    return results


def seed_gate(work, cases):
    hashes = {}
    for arch in ARCHES:
        for name, case in cases.items():
            exe = work / f"seed-{arch}-{Path(name).stem}"
            run(BIN / "lambek", "build", "--ir", CORPUS / name, "--backend", "seed",
                "--target", arch, "-o", exe)
            check_elf(exe, arch)
            p = run(*runner(exe, arch), check=False)
            require(p.returncode == case["exit_code"] and p.stdout.decode() == case["stdout"]
                    and not p.stderr,
                    f"seed {arch} {name} rc={p.returncode} out={p.stdout!r} err={p.stderr!r}")
            hashes[f"{arch}/{name}"] = sha(exe.read_bytes())
    return dict(sha256=hashes, verified=f"{len(hashes)}/{2 * len(cases)}")


def wast_exit(module, expected):
    # Wasmtime reserves host statuses >= 126. Run the exact module again,
    # permitting only proc_exit to set the observed exit code. Any write traps.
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
    run("wasmtime", "wast", "-W", "tail-call", script)


def m1_gate(work, cases, linker):
    results = {}
    for filename, case in cases.items():
        name = Path(filename).stem
        src = work / Path(filename).with_suffix(".lirb")
        run(BIN / "lambek", "convert", CORPUS / filename, "-o", src)
        commands = {}
        for arch, suffix in ARCHES.items():
            n, l = f"native-{suffix}", f"llvm-{suffix}"
            commands[n] = runner(native(src, arch, work / f"{name}-{n}"), arch)
            commands[l] = runner(llvm(src, arch, work / f"{name}-{l}", linker), arch)
        module = work / f"{name}.wasm"
        commands["wasm"] = wasm(src, module)
        results[name] = {}
        for backend, cmd in commands.items():
            p = run(*cmd, check=False)
            code = p.returncode
            via_wast = (backend == "wasm" and name == "ro_arena" and case["exit_code"] == 126
                        and code == 1 and not p.stdout
                        and b"exit with invalid exit status outside of [0..126)" in p.stderr)
            if via_wast:
                wast_exit(module, 126)
                code = 126
            else:
                require(code >= 0 and not p.stderr, f"{name} {backend} rc={code} {p.stderr!r}")
            results[name][backend] = dict(rc=code, stdout=p.stdout.decode(), wast=via_wast)
        outputs = {(r["rc"], r["stdout"]) for r in results[name].values()}
        require(len(outputs) == 1, f"CIRCUIT_BREAKER: {name} {results[name]}")
        require(outputs == {(case["exit_code"], case["stdout"])}, f"{name} vs manifest {outputs}")
    return results


def app_commands(work, app, linker):
    name = "lambek-" + app[6:].lower()
    src = work / (name.replace("-", "_") + ".lirb")
    commands = {}
    for arch, suffix in ARCHES.items():
        commands["native-" + suffix] = runner(work / f"{name}-native-{suffix}", arch)
        exe = llvm(src, arch, work / f"{name}-llvm-{suffix}", linker)
        commands["llvm-" + suffix] = runner(exe, arch)
    if app == "LambekZip":
        commands["wasm"] = wasm(src, work / f"{name}.wasm")
    commands["leanc"] = leanc(app, work / f"{name}-leanc")
    return commands


def zip_gate(commands):
    samples = {"empty": b"", "literal": b"abc",
               "multi_block": bytes(range(256)) * 300 + b"\x00LambekZip\xff" * 987}
    streams = {}
    checks = 0
    for fmt, (label, bits) in enumerate((("raw", -15), ("zlib", 15), ("gzip", 31))):
        for sample, data in samples.items():
            key = f"{label}/{sample}"
            packet = struct.pack("<II", fmt + 3, 6) + data
            encoded = {name: run(*cmd, data=packet).stdout for name, cmd in commands.items()}
            ref = encoded["native-x64"]
            for producer, stream in encoded.items():
                identical(f"{key} native-x64 vs {producer}", ref, stream)
                require(zlib.decompress(stream, bits) == data, f"zlib rejected {key} {producer}")
                packet = struct.pack("<II", fmt, 0) + stream
                for consumer, cmd in commands.items():
                    decoded = run(*cmd, data=packet).stdout
                    require(decoded == data, f"{key} {producer} → {consumer} decode mismatch")
                    checks += 1
            streams[key] = sha(ref)
    return dict(executables=list(commands), stream_sha256=streams, cross_decodes=checks)


def kernel_gate(commands):
    sysroot = Path(run("lean", "--print-prefix").stdout.decode().strip())
    olean_path = str(sysroot / "lib/lean")
    results = {}
    for threads in (1, 2):
        for label, policy in (("valid", "std"), ("no_axioms", "none")):
            case = f"{label}/{threads}T"
            verdicts = {}
            for name, cmd in commands.items():
                p = run(*cmd, "--olean-path", olean_path, "--policy", policy,
                        "--threads", str(threads), "--bench", "Init.Prelude", check=False)
                require(p.returncode >= 0 and not p.stderr, f"{case} {name} {p.returncode} {p.stderr!r}")
                if p.returncode == 0:
                    match = re.fullmatch(rb"[0-9]+\n([0-9]+)\n", p.stdout)
                    require(match, f"{case} {name} invalid timing/count {p.stdout!r}")
                    count = int(match[1])
                else:
                    require(not p.stdout, f"{case} {name} output on rejection {p.stdout!r}")
                    count = None
                verdicts[name] = (p.returncode, count)
            observed = set(verdicts.values())
            require(len(observed) == 1, f"CIRCUIT_BREAKER: {case} {verdicts}")
            require(observed == ({(0, 1998)} if label == "valid" else {(1, None)}),
                    f"unexpected verdict {case} {verdicts}")
            results[case] = verdicts
    return dict(verdicts=results)


def retirement_audit():
    # Check source references (including subprocess paths), Lake's package
    # manifest and actual linker inputs, and the resulting dynamic sections.
    legacy = re.compile(r"\bcatc\b|compiler/catc|MinimalSpec|LeanExtract|lean2minspec|"
                        r"CatBootstrap|stage0_(?:extract_check|native_ddc)", re.I)
    files = [ROOT / "lakefile.toml", ROOT / "lake-manifest.json"]
    files.extend(BIN / f"{tool}.rsp" for tool in TOOLS)
    for tree in ("lean", "runtime", "tools"):
        for path in sorted((ROOT / tree).rglob("*")):
            if path.suffix not in (".lean", ".s", ".sh", ".py", ".c", ".h"):
                continue
            files.append(path)
    hits = []
    for path in files:
        for i, line in enumerate(path.read_text().splitlines(), 1):
            if legacy.search(line):
                hits.append(f"{path.relative_to(ROOT)}:{i} {line.strip()}")
    for tool in TOOLS:
        for line in run("readelf", "-dW", BIN / tool).stdout.decode().splitlines():
            if legacy.search(line):
                hits.append(f"{tool} {line}")
    require(not hits, "legacy production dependencies\n" + "\n".join(hits))
    return dict(production=[*TOOLS, *APPS], files_checked=len(files), legacy_dependencies=hits,
                retirement="zero legacy dependencies (Stage-0 retired)")


def suite(work, report):
    os.environ.update(LEAN_NUM_THREADS="1", TMPDIR=str(work), XDG_CACHE_HOME=str(work / "cache"))
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LAMBEK_RUNTIME_DIR"):
        os.environ.pop(var, None)
    for tool in ("lake", "lean", "leanc", "clang", "wasmtime", "qemu-aarch64-static", "readelf", "flock"):
        require(shutil.which(tool), f"missing {tool}")
    linker = Path(run("lean", "--print-prefix").stdout.decode().strip()) / "bin/ld.lld"
    if not linker.is_file():
        linker = shutil.which("ld.lld")
        require(linker, "missing ld.lld")
    cases = fixtures()
    print("1/4  Building leanc tools and verifying Seed x86-64/AArch64 parity", flush=True)
    for target in (*TOOLS, *(app + ".Main" for app in APPS)):
        run(*LAKE, "--wfail", "build", target, timeout=1800)
    seed = report["seed"] = seed_gate(work, cases)
    print("2/4  Extracting both wire formats and comparing native ELFs", flush=True)
    wire = report["wire"] = wire_gate(work)
    print("3/4  Running independent backends on M1", flush=True)
    report["m1"] = m1_gate(work, cases, linker)
    print("     Cross-decoding LambekZip streams", flush=True)
    zip_results = report["zip"] = zip_gate(app_commands(work, "LambekZip", linker))
    print("     Checking Init.Prelude via direct .olean RoMap CLI at 1T and 2T", flush=True)
    report["kernel"] = kernel_gate(app_commands(work, "LambekKernel", linker))
    print("4/4  Auditing zero legacy dependencies", flush=True)
    audit = report["audit"] = retirement_audit()
    print("\nGate                 Result  Evidence")
    print(f"1  Seed ELF64        PASS    M1 {seed['verified']} x86-64 + AArch64 executed")
    ratios = ", ".join(f"{app} {row['compression_ratio']:.2f}×" for app, row in wire.items())
    print(f"2  Canonical wire    PASS    4/4 identical ELFs, {ratios}")
    print("3  M1                PASS    12/12 × 5 executions, stdout and exit codes")
    print(f"   LambekZip         PASS    {len(zip_results['stream_sha256'])} identical streams, "
          f"{zip_results['cross_decodes']} cross-decodes")
    print("   LambekKernel      PASS    1T/2T direct .olean, valid rc=0 decls=1998, none rc=1")
    print(f"4  Retirement audit  PASS    0 legacy dependencies across {audit['files_checked']} files")
    print("4/4 gates passed (100%)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write the evidence and SHA-256 digests")
    args = parser.parse_args()
    report = {"passed": False}
    try:
        with tempfile.TemporaryDirectory(prefix="lambek-ddc-") as tmp:
            suite(Path(tmp), report)
        report["passed"] = True
    except (AssertionError, OSError, RuntimeError, subprocess.TimeoutExpired) as exc:
        report["error"] = str(exc)
        print(f"FAIL  {exc}", file=sys.stderr)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
