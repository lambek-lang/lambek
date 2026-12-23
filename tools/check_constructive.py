#!/usr/bin/env python3
"""Scan the trusted Lean sources. With --strict, audit compiled modules under a
shared Lake lock so audits can run concurrently while builds retain exclusive access.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LIB = ROOT / ".lake/build/lib/lean"
TRUSTED = ("LambekSpec", "LambekBackend", "LambekProof")
IMPORT = re.compile(r"^import\s+([A-Za-z_]\w*(?:\.[A-Za-z_][\w']*)+)", re.M)
BANS = """sorry admit axiom Lean.ofReduceBool Lean.trustCompiler
native_decide set_option unsafe partial implemented_by noncomputable""".split()
TOKEN = re.compile(r"\b(?:" + "|".join(map(re.escape, BANS)) + r")\b")
ATTR_BAN = re.compile(r"@\[[^\]]*\b(?:extern|export|init|builtin_init|implemented_by)\b")
SPECIAL = re.compile(r'''--|/-|\br#*"|(?:\b\w+!)?"|'(?:\\.|[^'\n])'|[{}]''')


def code(src):
    """Mask comments and literal text, retaining interpolated expressions and offsets."""
    out = list(src)
    i = 0
    stack = []
    while i < len(src):
        start = i
        if stack and stack[-1] == '"':
            while i < len(src):
                ch = src[i]
                i += 1
                if ch == '\\':
                    i += 1
                elif ch == '"':
                    stack.pop()
                    break
                elif ch == '{' and stack[-2] == '!':
                    stack.append('{')
                    break
            if stack and stack[-1] in ('!', 'plain'):
                stack.pop()
        else:
            m = SPECIAL.search(src, i)
            if not m:
                break
            start, i = m.span()
            t = m.group()
            if t == '--':
                i = src.find('\n', i)
                if i < 0:
                    i = len(src)
            elif t == '/-':
                depth = 1
                while depth:
                    if i >= len(src):
                        raise ValueError("unterminated comment")
                    if src.startswith('/-', i):
                        depth += 1
                        i += 2
                    elif src.startswith('-/', i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            elif t.startswith('r') and '!' not in t:
                end = '"' + t[1:-1]
                i = src.index(end, i) + len(end)
            elif t.endswith('"'):
                stack.extend(['!' if '!' in t else 'plain', '"'])
            elif t in ('{', '}'):
                if stack:
                    if t == '{':
                        stack.append(t)
                    else:
                        stack.pop()
                continue
        out[start:i] = ['\n' if c == '\n' else ' ' for c in src[start:i]]
    if stack:
        raise ValueError("unterminated string or interpolation")
    return ''.join(out)


def trusted_files(directory, suffix):
    """Propagate directory read errors, including those in untracked subtrees."""
    def visit(folder):
        with os.scandir(folder) as entries:
            for entry in entries:
                path = Path(entry.path)
                if entry.is_symlink():
                    raise ValueError(f"unexpected symlink {path}")
                if entry.is_dir():
                    yield from visit(path)
                elif path.suffix == suffix:
                    if not entry.is_file():
                        raise ValueError(f"invalid file {path}")
                    yield path

    with os.scandir(directory) as entries:
        for entry in entries:
            if entry.name in TRUSTED:
                if entry.is_symlink():
                    raise ValueError(f"unexpected symlink {entry.path}")
                yield from visit(Path(entry.path))


def module_name(path):
    return ".".join(path.relative_to(LEAN).with_suffix("").parts)


def scan(importers=None):
    paths = sorted(trusted_files(LEAN, ".lean"))
    if not paths:
        raise ValueError("no trusted Lean sources found")
    for path in paths:
        try:
            clean = code(path.read_text(encoding="utf-8"))
        except ValueError as exc:
            raise ValueError(f"{path}: {exc}") from exc
        match = TOKEN.search(clean) or ATTR_BAN.search(clean)
        if match:
            line = 1 + clean.count("\n", 0, match.start())
            raise ValueError(f"{path.relative_to(ROOT)}:{line}: banned {match.group()}")
        if importers is not None:
            name = module_name(path)
            for dependency in IMPORT.findall(clean):
                importers.setdefault(dependency, set()).add(name)
    print(f"Trust scan passed for {len(paths)} sources", flush=True)
    return {module_name(p) for p in paths}


def changed_modules(base, importers):
    """Follow changed trusted sources through their direct and indirect importers."""
    roots = [f"lean/{name}" for name in TRUSTED]
    changed = set()
    for args in (["diff", "--name-only", "-z", "--end-of-options", base],
                 ["ls-files", "--others", "--exclude-standard", "-z"]):
        paths = subprocess.check_output(["git", *args, "--", *roots], cwd=ROOT, text=True)
        changed.update(module_name(ROOT / p) for p in paths.split("\0") if p.endswith(".lean"))
    pending = list(changed)
    while pending:
        for name in importers.get(pending.pop(), ()):
            if name not in changed:
                changed.add(name)
                pending.append(name)
    return changed


# Iterate by defining module, including generated names and declarations made
# outside the module's namespace. Matches LambekCheck.lean (Option B + Option 1):
# standard Lean axioms {propext, Classical.choice, Quot.sound}, no user unsafe,
# no compiled-code overrides, !isNoncomputable, and Quot-free LCNF .base.
AUDIT = """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let roots : List Name := [`LambekSpec, `LambekBackend, `LambekProof]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let replaces : List Name := [``externAttr, ``exportAttr, ``regularInitAttr, ``builtinInitAttr]
  let noncomputableSpecModules : List Name := []
  let rec codeUsesQuot : Nat → Compiler.LCNF.Code .pure → Bool
    | 0, _ => true
    | fuel + 1, .let d k =>
      let hit := match d.value with
        | .const n .. => n.getRoot == `Quot
        | _ => false
      hit || codeUsesQuot fuel k
    | fuel + 1, .fun d k | fuel + 1, .jp d k =>
      codeUsesQuot fuel d.value || codeUsesQuot fuel k
    | fuel + 1, .cases cs =>
      cs.alts.any fun a => codeUsesQuot fuel a.getCode
    | _ + 1, .jmp .. | _ + 1, .return .. | _ + 1, .unreach .. => false
  let declUsesQuot (d : Compiler.LCNF.Decl .pure) : Bool :=
    match d.value with
    | .code c => codeUsesQuot 8192 c
    | .extern .. => true
  let mut total := 0
  let mut priv := 0
  let mut baseChecked := 0
  let checkEnv := env.setExporting false
  let checked := checkEnv.checked.get
  let mut visited : Std.HashSet Name := {}
  let direct := env.header.imports.foldl (fun (s : NameSet) i => s.insert i.module) {}
  for idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    if m.getRoot == `Mathlib then throwError m!"forbidden import {m}"
    unless roots.contains m.getRoot do continue
    if %(direct_only)s && !direct.contains m then continue
    let data := env.header.moduleData[idx]!
    for (ext, entries) in data.entries do
      if replaces.contains ext && !entries.isEmpty then
        logError m!"{m}: replaces compiled code via {ext}"
    for (decl, impl) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
      let autoCtorIdx := (isCtorIdxCore? env decl).isSome &&
        impl == Name.mkStr decl "_impl" && (← findDeclarationRanges? impl).isNone
      unless autoCtorIdx do
        logError m!"{m}: replaces compiled code ({decl} -> {impl})"
    for ci in data.constants do
      if ci.isUnsafe then
        if (← findDeclarationRanges? ci.name).isSome ||
            (← liftTermElabM (Meta.isProp ci.type)) then
          logError m!"{m}: unsafe {ci.name}"
        let autoCtorIdx := match ci.name with
          | .str parent "_impl" => (isCtorIdxCore? env parent).isSome
          | _ => false
        unless autoCtorIdx do
          match Compiler.isUnsafeRecName? ci.name with
          | none => logError m!"{m}: unsafe {ci.name}"
          | some base =>
            unless (← getConstInfo base) matches .opaqueInfo _ ||
                (← liftCoreM (Meta.isRecursiveDefinition base)) do
              logError m!"{m}: non-recursive unsafe helper {ci.name}"
      else
        if !visited.contains ci.name then
          let mut stack : Array Name := #[ci.name]
          while h : stack.size > 0 do
            let c := stack[stack.size - 1]
            stack := stack.pop
            if visited.contains c then continue
            visited := visited.insert c
            match checked.find? c with
            | some (.axiomInfo v) =>
              if (checkEnv.getModuleIdxFor? c).isSome &&
                  !(Lean.getOriginalConstKind? checkEnv c matches some .axiom) then
                logError m!"unresolved imported body in {m}, {ci.name}: {c}"
              else if !allowedAxioms.contains c then
                logError m!"forbidden axiom in {m}, {ci.name}: {c}"
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.defnInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for n in v.value.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.thmInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for n in v.value.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.opaqueInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for n in v.value.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.quotInfo _) => pure ()
            | some (.ctorInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.recInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
            | some (.inductInfo v) =>
              for n in v.type.getUsedConstants do
                if !visited.contains n then stack := stack.push n
              for ctor in v.ctors do
                if !visited.contains ctor then stack := stack.push ctor
            | none => pure ()
        if ci matches .defnInfo _ then
          if Lean.isNoncomputable env ci.name && !noncomputableSpecModules.contains m then
            logError m!"{m}: executable def {ci.name} is noncomputable"
          if let some bd ← liftCoreM <| Compiler.LCNF.getBaseDecl? ci.name then
            baseChecked := baseChecked + 1
            if declUsesQuot bd then
              logError m!"{m}: executable def {ci.name} uses Quot/extern in LCNF .base"
      total := total + 1
      if isPrivateName ci.name then priv := priv + 1
    IO.println s!"MODULE {m}"
  IO.println s!"AUDITED {total} {priv} {baseChecked}"
"""


def built_modules():
    return {".".join(p.relative_to(LIB).with_suffix("").parts)
            for p in trusted_files(LIB, ".olean")}


def audit(modules, *, direct_only=False):
    built = built_modules()
    selected = set(modules) if modules else built
    if not selected:
        raise ValueError("no built trusted modules, run lake build first")
    if missing := selected - built:
        raise ValueError(f"unbuilt or untrusted modules: {sorted(missing)}")
    imports = ["import Lean"]
    for name in sorted(selected):
        if not re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_][\w']*)+", name):
            raise ValueError(f"unsupported module name: {name!r}")
        imports.append(f"import {name}")
    script = AUDIT % {"direct_only": "true" if direct_only else "false"}
    result = subprocess.run(
        ["flock", "-s", "/tmp/lambek-v2-lake.lock", "lake", "env", "lean", "--stdin"],
        input="\n".join(imports) + "\n" + script, cwd=ROOT, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    loaded = set(re.findall(r"^MODULE (\S+)$", result.stdout, re.M))
    counts = re.findall(r"^AUDITED (\d+) (\d+) (\d+)$", result.stdout, re.M)
    if result.returncode or selected - loaded or len(counts) != 1 or int(counts[0][0]) == 0:
        raise ValueError(f"failed or incomplete Lean audit (exit {result.returncode})\n{result.stdout}")
    if not modules and built_modules() != built:
        raise ValueError("built module set changed during audit, rerun --strict")
    total, private, base_checked = map(int, counts[0])
    print(f"Audited {len(loaded)} modules, {total - private} public and {private} private "
          f"declarations ({base_checked} LCNF .base checked) within "
          "{propext, Classical.choice, Quot.sound}; computable & Quot-free")
    return loaded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--modules", nargs="+", help="restrict strict imports to built module names")
    group.add_argument("--changed", nargs="?", const="HEAD", default=None, metavar="BASE",
                       help="audit trusted modules changed since BASE (default HEAD) and their importers")
    args = parser.parse_args()
    if args.modules and not args.strict:
        parser.error("--modules requires --strict")
    if args.changed is not None and not args.strict:
        parser.error("--changed requires --strict")
    try:
        importers = {} if args.changed is not None else None
        sources = scan(importers)
        if args.changed is not None:
            selected = changed_modules(args.changed, importers) & sources
            if not selected:
                print(f"No changed trusted modules relative to {args.changed}")
                return 0
            audit(selected, direct_only=True)
        elif args.strict:
            loaded = audit(args.modules)
            if not args.modules and (unbuilt := sources - loaded):
                raise ValueError("unbuilt trusted modules (run lake build first): " +
                                 ", ".join(sorted(unbuilt)))
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"ERROR: {exc}")


if __name__ == "__main__":
    main()
