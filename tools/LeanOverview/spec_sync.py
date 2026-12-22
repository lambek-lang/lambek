#!/usr/bin/env python3
"""Check LeanOverview BEGIN/END excerpts against built LambekIR interfaces.

Runs the bundled tools/LeanOverview port without building or modifying the
inspected libraries.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIB = ROOT / ".lake/build/lib/lean"
SPEC = ROOT / "SPEC-LAMBEK-IR.md"
NAME = r"[\w']+(?:\.[\w']+)+"
MARKER = re.compile(rf"<!--\s*LeanOverview\s+(BEGIN|END)\s+({NAME})\s*-->")
DECL = re.compile(rf"(?:def|theorem|abbrev|opaque|structure|inductive|class|instance) ({NAME})(?=\s|$)")


def excerpts(text):
    """Each fenced excerpt contains qualified signatures with indented continuations."""
    expected = {}
    module = None
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if re.search(r"<!--\s*LeanOverview", line, re.I):
            match = MARKER.fullmatch(stripped)
            if not match:
                raise ValueError(f"line {number}: malformed LeanOverview marker")
            op, name = match.groups()
            if op == "BEGIN" and not module:
                module, body = name, []
                continue
            if op != "END" or name != module:
                raise ValueError(f"line {number}: nested or mismatched marker for {name}")
            if len(body) < 3 or body[0] not in ("```text", "```lean") or body[-1] != "```":
                raise ValueError(f"expected a nonempty fenced excerpt in {module}")
            key = None
            for row in body[1:-1]:
                if row[0].isspace() and key:
                    expected[key] += " " + row.strip()
                    continue
                decl = row.split()[0]
                key = module, decl
                if not re.fullmatch(NAME, decl) or key in expected or row[0].isspace():
                    raise ValueError(f"invalid or duplicate signature in {module}: {row}")
                expected[key] = row
            module = None
        elif module and stripped:
            body.append(line.rstrip())
    if module or not expected:
        raise ValueError(f"unclosed or missing LeanOverview excerpt: {module}")
    return expected


def overview(modules, _local=True):
    # iface opens its first module's root namespace. Use Init for stable,
    # fully qualified references even in excerpts spanning both V2 libraries.
    args = ["iface", "Init.Prelude", *modules, "--lib", str(LIB), "--src-root",
            str(ROOT / "lean"), "--no-doc", "--no-pred-bodies", "--include-instances"]
    env = dict(os.environ, LEAN_PATH=str(LIB), LEAN_NUM_THREADS="1")
    # Keep the host tool independent of the trusted Lake package.
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        target = Path(tmp) / "LeanOverview"
        target.mkdir()
        env["LEAN_PATH"] = os.pathsep.join((tmp, str(LIB)))
        for part in ("Env", "Format", "Analysis"):
            subprocess.run(["lean", "-R", HERE.parent, "-o", target / f"{part}.olean",
                            HERE / f"{part}.lean"], cwd=ROOT, env=env, check=True)
        return subprocess.check_output(["lean", "--run", HERE / "Main.lean", *args],
                                       cwd=ROOT, env=env, text=True)


def signatures(markdown):
    actual = {}
    module = key = None
    for line in markdown.splitlines():
        if line.startswith("# `"):
            module = line.split("`")[1]
        if match := DECL.match(line):
            key = module, match[1]
            actual[key] = line.split(" ", 1)[1]
        elif key and line.startswith(" "):
            actual[key] += " " + line.strip()
        else:
            key = None
    return actual


def check(path, local, scaffold):
    expected = excerpts(path.read_text(encoding="utf-8"))
    modules = sorted({m for m, _ in expected})
    for module in modules:
        rel = Path(*module.split("."))
        src = ROOT / "lean" / rel.with_suffix(".lean")
        obj = LIB / rel.with_suffix(".olean")
        if not src.is_file():
            raise ValueError(f"missing marked module {src}")
        if not obj.is_file() or src.stat().st_mtime_ns > obj.stat().st_mtime_ns:
            raise ValueError(f"missing or stale interface, run lake build {module}")
    if scaffold and "LambekSpec.Base" not in modules:
        raise ValueError("missing LambekSpec.Base scaffold")
    actual = signatures(overview(modules, local))
    errors = []
    for key, wanted in expected.items():
        found = actual.get(key)
        if found is None:
            errors.append(f"{key[0]}: missing declaration {key[1]}")
        elif " ".join(wanted.split()) != " ".join(found.split()):
            errors.append(f"{key[0]}: signature drift\n- {wanted}\n+ {found}")
    if errors:
        raise ValueError("\n".join(errors))
    print(f"LeanOverview matched {len(expected)} signatures across {', '.join(modules)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, default=SPEC)
    parser.add_argument("--check-scaffold", action="store_true", help="also require the Base excerpt")
    parser.add_argument("--local", action="store_true", help="compile and run the bundled port")
    args = parser.parse_args()
    try:
        check(args.spec, args.local, args.check_scaffold)
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"ERROR: {err}")
