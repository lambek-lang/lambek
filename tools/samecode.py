#!/usr/bin/env python3
"""Compare x86-64 ELF .text, treating functions as scalar unless listed with --vector."""
import argparse
import difflib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LABEL = re.compile(r"^[0-9a-f]+ <(.+)>:$")
INSN = re.compile(r"^\s*([0-9a-f]+):\s*(.+)$")
NOP = re.compile(r"(?:(?:data16|cs|ds|ss|es|fs|gs|addr32|rex\.W) )*nop[wlq]?\b")
BAD = re.compile(r"\(bad\)|\bud2\w*\b|\.byte\b")
SCRATCH = re.compile(r"%[xyz]mm[0-4]\b|\bvzero(?:upper|all)\b")
ADDRESS = re.compile(r"\b([0-9a-f]+) <(.+)>$")
RIP = re.compile(r"-?(?:0x[0-9a-f]+|[0-9]+)?\(%rip\)")


def normalize(dump, vectors):
    # Assign targets instruction indices before resolving forward branches.
    # A branch to a padding NOP has the same target as its fall-through.
    targets, instructions = {}, []
    function = ".text"
    for line in dump.splitlines():
        if label := LABEL.fullmatch(line):
            function = label[1]
            continue
        match = INSN.fullmatch(line)
        if not match:
            continue
        addr, raw = match.groups()
        insn, _, comment = raw.partition("#")
        insn = " ".join(insn.split())
        targets[int(addr, 16)] = len(instructions)
        if NOP.match(insn) or insn == "xchg %ax,%ax":  # 66 90
            continue
        if BAD.search(insn):
            raise ValueError(f"{function} at {addr}: invalid opcode {insn}")
        if function not in vectors and SCRATCH.search(insn):
            raise ValueError(f"{function} at {addr}: scalar XMM0..4 scratch use: {insn}")
        instructions.append((insn, comment.strip()))
    if not instructions:
        raise ValueError("no instructions in .text")

    def target(match):
        index = targets.get(int(match[1], 16))
        return f"@{index}" if index is not None else f"<{match[2]}>"

    result = []
    for insn, comment in instructions:
        if ref := ADDRESS.fullmatch(comment):
            insn = RIP.sub(lambda _: target(ref) + "(%rip)", insn)
        result.append(ADDRESS.sub(target, insn))
    return result


def disassemble(path, vectors):
    result = subprocess.run(["objdump", "-d", "--no-show-raw-insn", "-j", ".text",
                             "--", path], text=True, capture_output=True,
                            env=dict(os.environ, LC_ALL="C"))
    if result.returncode or "file format elf64-x86-64" not in result.stdout:
        raise ValueError(f"{path}: expected x86-64 ELF .text: {result.stderr.strip()}")
    try:
        return normalize(result.stdout, vectors)
    except ValueError as exc:
        raise ValueError(f"{path}: {exc}") from exc


def compare(left, right, vectors=()):
    a, b = disassemble(left, vectors), disassemble(right, vectors)
    if a != b:
        diff = difflib.unified_diff(a, b, str(left), str(right), lineterm="")
        raise ValueError("instruction mismatch\n" + "\n".join(diff))
    return len(a)


def self_test():
    # Use the same objdump path as CI on independently linked fixtures.
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        def link(name, body, base="0x401000"):
            path = Path(tmp) / name
            obj = path.with_suffix(".o")
            subprocess.run(["as", "--64", "-o", obj, "-"], text=True, check=True,
                           input=".text\n.globl _start\n_start:\n" + body + "\n")
            subprocess.run(["ld", "-Ttext", base, "-o", path, obj], check=True)
            return path

        body = "test %edi,%edi; je 1f; mov $42,%eax; 1: ret"
        ref = link("ref", body)
        padded = link("padded", body.replace("1:", ".byte 0x66,0x90; .p2align 5; 1:"), "0x501000")
        compare(ref, padded)
        for name, variant, why in [
            ("extra", "push %rbx; " + body, "instruction mismatch"),
            ("operand", body.replace("42", "41"), "instruction mismatch"),
            ("target", body.replace("1f", "_start"), "instruction mismatch"),
            ("ud2", "ud2", "invalid opcode"),
            ("bad", ".byte 0x06", "invalid opcode"),
            ("scratch", "movq %rax,%xmm4; ret", "scalar XMM"),
        ]:
            other = link(name, variant)
            try:
                compare(ref, other)
            except ValueError as exc:
                if why not in str(exc):
                    raise
            else:
                raise ValueError(f"self-test accepted {name}")
        vector = link("vector", "pxor %xmm0,%xmm0; ret")
        compare(vector, vector, {"_start"})
    print("samecode self-test passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--vector", action="append", default=[], metavar="SYMBOL",
                        help="allow low vector registers in this function (repeatable)")
    parser.add_argument("files", nargs="*", type=Path)
    args = parser.parse_args()
    try:
        if args.self_test and not args.files:
            self_test()
        elif not args.self_test and len(args.files) == 2:
            count = compare(*args.files, set(args.vector))
            print(f"samecode passed for {count} instructions")
        else:
            parser.error("provide two ELF files or --self-test")
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"ERROR: {err}")
