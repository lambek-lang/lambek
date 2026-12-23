#!/usr/bin/env python3
"""Build both static checkers, exercise CLI + KEXP wire formats and benchmark import DAGs.

Time the static executables directly, including discovery, mapped input,
translation, KEXP validation and both checking phases.
leanchecker --fresh replays the entire imported environment.
"""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time

from test_kernel import (ALLOW_ALL, AX, BVAR, DEFN, LAM, PARAM, SORT, STRICT_PROP, THM,
                         KexpBuilder, flipped, propext, with_policy)

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
HEADER = b"olean\x05\x004.38.0-rc2\0"
U64 = struct.Struct("<Q")

LLVM = BIN / "lambek-kernel-olean-llvm"
NATIVE = BIN / "lambek-kernel-olean-native"
THREADS = ("--threads", "8")
SOLO_HASH = "21c3f0c667bb8b6c864ac0d2cb85df0b9b0137a0d8072bdc0667a7ae79e07261"
MODULES = ("Init.Prelude", "LambekProof.Tests", "Init", "Std", "LambekCheck")


def run(*cmd):
    subprocess.run(cmd, check=True, cwd=ROOT)


def toolchain():
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    name = os.environ.get("ELAN_TOOLCHAIN") or (ROOT / "lean-toolchain").read_text().strip()
    return elan / "toolchains" / name.replace("/", "--").replace(":", "---")


def search_path():
    paths = [Path.cwd() / ".lake/build/lib/lean", ROOT / ".lake/build/lib/lean"]
    paths.extend(Path(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)
    paths.append(toolchain() / "lib/lean")
    return list(dict.fromkeys(paths))


def word(data, pos):
    return U64.unpack_from(data, pos)[0]


def build(work):
    for target in ("lambek_extract", "lambek", "LambekKernel.Main", "LambekProof.Tests",
                   "LambekProof.CertFacts", "LambekKexp.QuoteProg"):
        run("flock", "/tmp/lambek-v2-lake.lock", "env", "LEAN_NUM_THREADS=1",
            "lake", "--wfail", "build", target)
    lirb, ll = work / "kernel.lirb", work / "kernel.ll"
    run(BIN / "lambek_extract", "--module", "LambekKernel.Main", "--entry",
        "LambekKernel.Main.runMain", "--emit", "lirb", "--out", lirb)
    run(BIN / "lambek", "build", "--ir", lirb, "--backend", "llvm", "--target", "x86_64",
        "--emit-ll", "-o", ll)
    run("clang", "--target=x86_64-unknown-linux-gnu", "-O3", "-static", "-nostdlib",
        "-mcx16", ll, ROOT / "runtime/llvm_rt_x86_64.s", "-o", LLVM)
    run(BIN / "lambek", "build", "--ir", lirb, "--backend", "native", "--target", "x86_64",
        "-j", "2", "-o", NATIVE)
    for exe in LLVM, NATIVE:
        headers = subprocess.check_output(["readelf", "-lW", exe])
        if b"INTERP" in headers or b"DYNAMIC" in headers:
            raise AssertionError(f"{exe} needs dynamic linking")
    print("PASS extraction, LLVM -O3 and native static ELF", flush=True)


MAP_SMOKE = r"""
import LambekStd.Io
open LambekStd

def key : ByteArray := "LAMBEK_SMOKE".toUTF8

@[noinline] def reads (r : RoBytes) (v : UInt64) : Bool :=
  if v == 0 then r.len == 0 && r.getByte 0 == 0 else
  r.len == 8 && r.getByte 0 == 1 && r.readU32LE 0 == 0x04030201 && r.readU64LE 0 == v

def file (i v : UInt64) : BaseIO Bool := do
  let some b := LinBuf.alloc 4096 | return false
  let (b,n) ← Io.argv i b 4096
  if n == Io.errorCode || n != b.len then return b.freeThen false
  let some m ← Io.mmapRo b.toRoBytes | return v == 1
  let ok := reads m.asRoBytes v
  let rc ← m.close
  return rc == 0 && ok

def smoke : BaseIO UInt64 := do
  if (← Io.argc) != 4 then return 1
  let some b := LinBuf.alloc 8 | return 2
  let (b,n) ← Io.getenv (RoBytes.ofByteArray key) b 8
  if n != 2 || b.len != 2 || b.readU16LE 0 != 0x6261 then return b.freeThen 3
  let (b,n) ← Io.argv 4 b 8
  if n != Io.errorCode || b.len != 2 then return b.freeThen 4
  let (b,n) ← Io.argv 1 b 1
  if n != Io.errorCode || b.readU16LE 0 != 0x6261 then return b.freeThen 5
  if !(← file 1 0x0807060504030201) then return b.freeThen 6
  if !(← file 2 0) then return b.freeThen 7
  if !(← file 3 1) then return b.freeThen 8
  return b.freeThen 0

def escape : BaseIO (Option RoBytes) := do
  let some m ← Io.mmapRo (RoBytes.ofByteArray key) | return none
  let view := m.asRoBytes
  let _ ← m.close
  return some view

def twice : BaseIO UInt64 := do
  let some m ← Io.mmapRo (RoBytes.ofByteArray key) | return 1
  let _ ← m.close
  m.close
"""


def map_smoke(work):
    src, lirb = work / "MapSmoke.lean", work / "map.lirb"
    src.write_text(MAP_SMOKE)
    extract = [BIN / "lambek_extract", "--file", src, "--entry"]
    for entry, diagnostic in [("escape", b"escaping"), ("twice", b"use after move")]:
        result = subprocess.run([*extract, entry], cwd=ROOT, capture_output=True)
        if result.returncode != 1 or diagnostic not in result.stderr:
            raise AssertionError(f"{entry} failed ownership check: {result!r}")
    run(*extract, "smoke", "--emit", "lirb", "--out", lirb)
    full, empty, missing = (work / name for name in ("full", "empty", "missing"))
    full.write_bytes(bytes(range(1, 9)))
    empty.touch()
    for arch in ("x86_64", "aarch64"):
        ll, llvm, native = (work / f"map-{arch}.{suffix}" for suffix in ("ll", "llvm", "native"))
        run(BIN / "lambek", "build", "--ir", lirb, "--backend", "llvm", "--target", arch,
            "--emit-ll", "-o", ll)
        run("clang", f"--target={arch}-unknown-linux-gnu", "-O3", "-static", "-nostdlib",
            f"--ld-path={toolchain() / 'bin/ld.lld'}", ll, ROOT / f"runtime/llvm_rt_{arch}.s",
            "-o", llvm)
        run(BIN / "lambek", "build", "--ir", lirb, "--backend", "native", "--target", arch,
            "-j", "2", "-o", native)
        runner = [] if arch == "x86_64" else ["qemu-aarch64-static"]
        for exe in (llvm, native):
            subprocess.run([*runner, exe, full, empty, missing], check=True, timeout=30,
                           env=dict(os.environ, LAMBEK_SMOKE="ab"))
    print("PASS map ownership and OS primitives on LLVM and native, x86-64 and AArch64", flush=True)


def raw_axiom(name, imports=()):
    """Standalone region with one safe axiom of type Prop."""
    base = 0x40000000
    data = bytearray(HEADER.ljust(80, b"\0") + struct.pack("<QQQ", base, 0, 0))

    def obj(tag, fields=(), tail=b"", special=False):
        ptr = base + len(data)
        body = struct.pack("<" + "Q"*len(fields), *fields) + tail
        body += bytes(-len(body) % 8)
        data.extend(struct.pack("<IHBB", 0, 1 if special else 8+len(body), len(fields), tag))
        data.extend(body)
        return ptr

    def array(*items):
        return obj(246, tail=struct.pack("<QQ" + "Q"*len(items), len(items), len(items), *items),
                   special=True)

    def symbol(value):
        parent = 1
        for part in value.split(b"."):
            text = obj(249, tail=struct.pack("<QQQ", len(part)+1, len(part)+1, len(part))
                       + part + b"\0", special=True)
            parent = obj(1, (parent, text), bytes(8))
        return parent

    label = symbol(name)
    ty = obj(3, (1,), bytes(8))
    cv = obj(0, (label, 1, ty))
    ax = obj(0, (obj(0, (cv,), bytes(8)),))
    empty = array()
    deps = array(*(obj(0, (symbol(i),), bytes(8)) for i in imports)) if imports else empty
    md = obj(0, (deps, array(label), array(ax), empty, empty, empty, empty), bytes(8))
    struct.pack_into("<QQ", data, 88, len(data) - 104, md)
    return bytes(data)


def write_damaged_prelude(dst_dir):
    """Copy Init.Prelude with one theorem proof term replaced by its own type."""
    base_path = toolchain() / "lib/lean/Init/Prelude.olean"
    exts = ("", ".server", ".private")
    parts = []
    for ext in exts:
        p = Path(str(base_path) + ext)
        parts.append(bytearray(p.read_bytes()) if p.is_file() else bytearray())
    regions = [(word(d, 80), d) for d in parts if d]

    def locate(ptr, size):
        for base, data in regions:
            off = ptr - base
            if off % 8 == 0 and 104 <= off <= len(data) - size:
                return data, off
        raise ValueError(f"invalid region pointer {ptr:#x}")

    def field(ptr, i, tag, count):
        data, off = locate(ptr, 8 + count * 8)
        if data[off+7] != tag or data[off+6] != count:
            raise ValueError("unexpected constructor")
        return word(data, off + 8 + i * 8)

    last = next(d for d in reversed(parts) if d)
    cs = field(word(last, 96), 2, 0, 7)
    adata, aoff = locate(cs, 24)
    n = word(adata, aoff + 8)
    for idx in range(n):
        ci = word(adata, aoff + 24 + idx * 8)
        data, i = locate(ci, 16)
        if data[i+7] != 2:
            continue
        val = field(ci, 0, 2, 1)
        cv = field(val, 0, 0, 3)
        ty = field(cv, 2, 0, 3)
        data, off = locate(val, 32)
        struct.pack_into("<Q", data, off+16, ty)
        for ext, part in zip(exts, parts):
            if part:
                (dst_dir / ("Tampered.olean" + ext)).write_bytes(part)
        return
    raise AssertionError("no theorem found")


def check(exe, name, data, expected_rc):
    p = subprocess.run([exe, *THREADS], input=data, capture_output=True, timeout=90)
    if p.returncode != expected_rc:
        raise AssertionError(f"{exe.name} {name} expected exit {expected_rc}, got {p.returncode} {p.stderr!r}")
    return p.stdout


def kexp_fixtures():
    kexp = propext()
    sealed = kexp.encode()
    corrupt = flipped(sealed, 40)
    framed0 = struct.pack("<4sIII", b"LKRN", 0, 0, 1)
    framed2 = struct.pack("<4sIII", b"LKRN", 2, 0, 1)
    for exe in LLVM, NATIVE:
        check(exe, "KEXP", sealed, 0)
        check(exe, "mode0", framed0 + sealed, 0)
        check(exe, "bad KEXP digest", corrupt, 1)
        check(exe, "bad mode0 digest", framed0 + corrupt, 1)
        check(exe, "bad mode1 digest", struct.pack("<4sIII", b"LKRN", 1, 0, 2) + corrupt, 1)
        check(exe, "retired mode2", framed2 + sealed, 3)
        for iters in (0, 1, 2):
            header = struct.pack("<4sIII", b"LKRN", 1, 0, iters)
            out = check(exe, f"mode 1 x{iters}", header + sealed, 0)
            nanos, nd = map(int, out.split())
            if nanos <= 0 or nd != kexp.counts()[3]:
                raise AssertionError(f"{exe.name} mode 1 x{iters} returned {out!r}")
    print("PASS KEXP stdin positive, negative and mode-1 benchmark cases on both backends", flush=True)


# Use Lean's own serializer for the positive fixtures. Keep raw_axiom for
# malformed inputs and correctly encoded axioms with spoofed types.
EQ = """inductive Eq.{u} {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a
"""
PROPEXT = EQ + """inductive Iff (a b : Prop) : Prop where
  | intro (mp : a → b) (mpr : b → a) : Iff a b
axiom propext {a b : Prop} : Iff a b → Eq a b
"""
CHOICE = """inductive Nonempty.{u} (α : Sort u) : Prop where
  | intro (a : α) : Nonempty α
axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α
"""
SOUND = EQ + """init_quot
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} :
    r a b → Eq (Quot.mk r a) (Quot.mk r b)
"""


def lean_stdin(work, source, *args):
    paths = os.pathsep.join(map(str, [work, *search_path()]))
    subprocess.run([toolchain() / "bin/lean", "--stdin", *args], input=source, text=True,
                   cwd=work, env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=paths),
                   check=True, timeout=90)


def standalone(work):
    first, second = work / "first", work / "second"
    first.mkdir()
    second.mkdir()
    raw = raw_axiom(b"propext")
    for name, body in [("Example", PROPEXT), ("Choice", CHOICE), ("Sound", SOUND),
                       ("Shared", "axiom badname : Prop"),
                       ("Target", "import Shared\nimport Shared\n" + PROPEXT)]:
        lean_stdin(first, "prelude\n" + body, "-o", name + ".olean")
    (second / "Example.olean").write_bytes(raw_axiom(b"badname"))
    (first / "FakeExt.olean").write_bytes(raw)
    (first / "FakeChoice.olean").write_bytes(raw_axiom(b"Classical.choice"))
    (first / "FakeSound.olean").write_bytes(raw_axiom(b"Quot.sound"))
    (first / "Empty.olean").touch()
    (first / "Cycle.olean").write_bytes(raw_axiom(b"propext", [b"Cycle"]))
    (first / "BadUtf8.olean").write_bytes(raw_axiom(b"\xff"))
    (first / "Truncated.olean").write_bytes(raw[:-8])
    (first / "BadMagic.olean").write_bytes(b"X" + raw[1:])
    (first / "OobRoot.olean").write_bytes(raw[:96] + bytes([255]) * 8 + raw[104:])
    (first / "WrongVer.olean").write_bytes(raw[:5] + b"\x03" + raw[6:])
    write_damaged_prelude(first)

    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (first, second))))
    cases = [
        (3, "Missing"), (3, "--bad-flag", "Example"), (3, "--threads", "3", "Example"),
        (3, "--policy", "bad", "Example"), (3, "Example", "Choice"), (3, "Cycle"),
        (3, "Empty"), (3, "A..B"), (3, "../Example"), (3, "--olean-path"),
        (3, "Truncated"), (3, "BadMagic"), (3, "WrongVer"), (3, "OobRoot"),
        (1, "Tampered"), (1, "BadUtf8", "--policy", "allow-all"),
        (1, "--policy", "none", "Example"),
        (1, "Choice", "--policy", "propext"), (1, "--policy", "constructive", "Choice"),
        (1, "--olean-path", str(second), "Example"),
        (1, "Sound", "--policy", "propext"), (0, "Sound", "--policy", "constructive"),
        (0, "Choice"), (0, "Example", "--threads", "2"),
        (0, "--policy", "constructive", "Example"), (0, "--policy", "propext", "Target"),
        (0, "--policy", "allow-all", "--olean-path", str(second), "Example"),
        (0, "--threads", "4", "--olean-path", env["LEAN_PATH"], "Example"),
    ]
    for fake in ("FakeExt", "FakeChoice", "FakeSound"):
        cases.extend([(1, fake), (0, fake, "--policy", "allow-all")])
    for exe in LLVM, NATIVE:
        for expected, *args in cases:
            proc = subprocess.run([exe, *THREADS, *args], env=env, input=b"unused stdin",
                                  capture_output=True, timeout=90)
            if proc.returncode != expected or proc.stdout:
                raise AssertionError(f"{exe.name} {args} expected {expected}, got {proc!r}")
        bench = subprocess.run([exe, *THREADS, "--bench", "--policy", "propext", "Example"],
                               env=env, capture_output=True, timeout=90, check=True)
        nanos, nd = map(int, bench.stdout.split())
        if nanos <= 0 or nd != 5:  # Eq, Iff, their generated declarations, propext
            raise AssertionError(f"{exe.name} --bench Example returned {bench.stdout!r}")
    print(f"PASS {len(cases)} standalone CLI cases + --bench on both backends", flush=True)


def cli(exe, expected, *args, output=False):
    p = subprocess.run([exe, *THREADS, *args], cwd=ROOT, stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=300)
    if p.returncode != expected or (p.stdout and not output):
        raise AssertionError(f"{exe.name} {args} expected {expected}, got {p.returncode}, "
                             f"stdout={p.stdout[:80]!r}, stderr={p.stderr[:500]!r}")
    return p.stdout


def cert_fixture():
    """Give the definition and theorem identical types and bodies."""
    b = KexpBuilder(STRICT_PROP)
    prop, x = b.expr(SORT, 0), b.expr(BVAR, 0)
    ty = b.pi("P", prop, b.pi("h", x, b.expr(BVAR, 1)))
    val = b.expr(LAM, b.name("P"), 0, prop, b.expr(LAM, b.name("h"), 0, x, x))
    b.decl(DEFN, "Test.defn", ty, val)
    b.decl(THM, "Test.mono", ty, val)
    u = b.name("u")
    sort = b.expr(SORT, b.level(PARAM, u))
    b.decl(THM, "Test.poly", b.pi("α", sort, ty),
           b.expr(LAM, b.name("α"), 0, sort, val), params=(u,))
    return b.encode()


def expectation(kind):
    b = KexpBuilder()
    prop = b.expr(SORT, 0)
    if kind == "match":
        root = b.pi("A", prop, b.pi("a", b.expr(BVAR, 0), b.expr(BVAR, 1)))
    elif kind == "wrong":
        root = b.pi("A", prop, b.expr(BVAR, 0))
    elif kind == "param":
        root = b.expr(SORT, b.level(PARAM, b.name("u")))
    elif kind in ("litStr", "litByteArray"):
        b.pool.extend(b"x")
        root = b.expr(8 if kind == "litStr" else 9, 0, 1)
    else:
        raise ValueError(kind)
    b.decl(AX, "_expect", root)
    return b.encode()


def hardened_cli(work):
    cert = work / "cert.kexp"
    target = work / "expected.kexp"
    dump = work / "dump.kexp"
    args = ("--policy", "propext", "--kexp", cert)
    for exe in LLVM, NATIVE:
        # Even with no axioms, an allow-all header cannot satisfy a stricter CLI policy.
        cert.write_bytes(with_policy(cert_fixture(), ALLOW_ALL))
        cli(exe, 0, "--kexp", cert, "--policy", "allow-all")
        cli(exe, 1, *args)
        cert.write_bytes(cert_fixture())
        cli(exe, 0, *args)
        cli(exe, 3, *args, "--spec-root")
        cli(exe, 3, *args, "--spec-root", "")
        cli(exe, 3, *args, "--spec-root", "--print-spec-hash")
        cli(exe, 3, *args, "--spec-root", "Test.mono", "--spec-root", "Test.mono")
        cli(exe, 3, *args, "--cert-expect", target)
        cli(exe, 3, *args, "--olean-path", work)
        for decl in ("Test.defn", "Test.missing", "Test.poly"):
            cli(exe, 1, *args, "--cert-decl", decl)
        checked = (*args, "--cert-decl", "Test.mono")
        cli(exe, 0, *checked)
        for kind in ("match", "wrong", "litStr", "litByteArray", "param"):
            target.write_bytes(expectation(kind))
            cli(exe, int(kind != "match"), *checked, "--cert-expect", target)
        source = ("--olean-path", work / "first", "--policy", "propext", "Example")
        cli(exe, 3, *source, "--dump-kexp", "--bench")
        cli(exe, 3, *args, "--dump-kexp")
        data = cli(exe, 0, *source, "--dump-kexp", output=True)
        if KexpBuilder.parse(data).policy != STRICT_PROP:
            raise AssertionError("incorrect dump policy")
        dump.write_bytes(data)
        cli(exe, 0, "--policy", "propext", "--kexp", dump)
        dump.write_bytes(flipped(data, 64))
        cli(exe, 1, "--policy", "propext", "--kexp", dump)
    print("PASS KEXP file policy, dump round-trip, tamper, flags and certificate cases", flush=True)


BUNDLE_EXPECT = """
import LambekProof.Tests
import LambekKexp.QuoteProg
import LambekTool.SpecHash
open LambekProof
#eval show IO Unit from do
  IO.FS.writeFile "ConcDeadBranch.sha256" LambekTool.SpecHash.expectedConcSpecHash
  IO.FS.writeFile "CertFacts.sha256" LambekTool.SpecHash.expectedFactsSpecHash
  let p := Examples.singleton Tests.Closed.fn
  match LambekKexp.encodeClosedDeadArmBundleExpect p [(0, [0], 0)] with
  | .error msg => throw (IO.userError msg)
  | .ok bytes => IO.FS.writeBinFile "bundle.kexp" bytes
"""


def audit_proof(work):
    lean_stdin(work, BUNDLE_EXPECT)
    target = work / "bundle.kexp"
    KexpBuilder.parse(target.read_bytes())
    common = ("--policy", "std")
    module = (*common, "LambekProof.Tests")
    cert = ("--cert-decl", "LambekProof.Tests.Closed.bundle")
    digest = SOLO_HASH.encode()
    for exe in LLVM, NATIVE:
        cli(exe, 3, *module, "--spec-hash", "0" * 63 + "g")
        cli(exe, 3, *module, "--spec-hash", "0" * 63)
        out = cli(exe, 0, *module, *cert, "--print-spec-hash", output=True)
        if out != digest + b"\n":
            raise AssertionError(f"{exe.name} invalid or inconsistent spec hash {out!r}")
        print(f"PASS {exe.name} LambekProof.Tests std, Closed.bundle, "
              f"spec hash {digest.decode()}", flush=True)
        cli(exe, 0, *module, *cert, "--cert-expect", target, "--spec-hash", digest,
            "--spec-root", "LambekProof.ClosedDeadArmBundle")
        changed = f"{int(digest, 16) ^ 1:064x}"
        cli(exe, 1, *module, "--spec-hash", changed)
        print(f"PASS {exe.name} quoted bundle type, matching and flipped spec hash", flush=True)

    for mod, root in (("ConcDeadBranch", "ConcDeadArmBundle"), ("CertFacts", "ClosedCertFactBundle")):
        module = "LambekProof." + mod
        selected = ("--spec-root", "LambekProof." + root)
        dump = work / (mod + ".kexp")
        digest = (work / (mod + ".sha256")).read_bytes()
        for exe in LLVM, NATIVE:
            out = cli(exe, 0, *selected, "--spec-hash", digest, "--print-spec-hash", module,
                      output=True)
            if out != digest + b"\n":
                raise AssertionError(f"{exe.name} invalid or inconsistent {root} hash {out!r}")
            cli(exe, 1, *selected, "--spec-hash", f"{int(digest, 16) ^ 1:064x}", module)
            cli(exe, 1, "--spec-root", "LambekProof.Missing", "--print-spec-hash", module)
            dump.write_bytes(cli(exe, 0, *selected, "--dump-kexp", module, output=True))
            cli(exe, 0, *selected, "--spec-hash", digest, "--kexp", dump)
            print(f"PASS {exe.name} {root} matching, flipped, missing and KEXP {digest.decode()}",
                  flush=True)


def measured(cmd, env, stdin=None):
    with tempfile.TemporaryFile() as output:
        start = time.monotonic_ns()
        with subprocess.Popen(cmd, cwd=ROOT, env=env, stdin=stdin, stdout=output) as p:
            _, status, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
        elapsed = (time.monotonic_ns() - start) / 1e9
        output.seek(0)
        data = output.read()
        if p.returncode:
            raise AssertionError(f"{cmd} exited {p.returncode} {data[-500:]!r}")
        return elapsed, usage.ru_maxrss / 1024, data


def benchmark(module):
    policy = "std"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search_path())))
    print(f"Checking {module} ({policy})", flush=True)
    counts = []
    for label, exe in (("EmitLLVM", LLVM), ("native", NATIVE)):
        elapsed, rss, data = measured([exe, "--threads", "8", "--policy", policy,
                                       "--bench", module], env, stdin=subprocess.DEVNULL)
        nanos, nd = map(int, data.split())
        if nd <= 0 or nanos <= 0:
            raise AssertionError(f"{label} {module} returned {data!r}")
        counts.append(nd)
        if module == "LambekCheck" and rss > 1400:
            raise AssertionError(f"{label} {module} peak {rss} MiB exceeds 1400 MiB")
        print(f"PASS {label:12} {nd} decls, {elapsed:.9f}s wall, {rss*1024:.0f} KiB peak,"
              f" {nanos/1e9:.3f}s kernel", flush=True)
    if counts[0] != counts[1]:
        raise AssertionError(f"{module} decl count mismatch: {counts}")
    lc = toolchain() / "bin/leanchecker"
    probe = subprocess.run([lc, "--help"], capture_output=True, text=True)
    if "--fresh" in (probe.stdout + probe.stderr):
        elapsed, rss, _ = measured([lc, "--fresh", module], env)
        print(f"PASS leanchecker --fresh {elapsed:.3f}s wall, {rss:.1f} MiB peak", flush=True)
    else:
        print(f"SKIP leanchecker --fresh (Lean 4.38 leanchecker only accepts --from-export)", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-lambek-check", action="store_true",
                        help="leave the largest import DAG for a separate run")
    parser.add_argument("--verify-frozen", action="store_true",
                        help="run kernel conformance and proof audit on existing static ELFs")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="kernel-olean-") as folder:
        work = Path(folder)
        if not args.verify_frozen:
            build(work)
            map_smoke(work)
        kexp_fixtures()
        standalone(work)
        hardened_cli(work)
        audit_proof(work)
        for module in (() if args.verify_frozen else MODULES):
            if args.skip_lambek_check and module == "LambekCheck":
                continue
            benchmark(module)
