#!/usr/bin/env python3
"""Stage 1 declaration, erasure, verifier and native regression checks."""
from pathlib import Path
import tempfile

from test_forest_chase import LANG, LAMBEK, ROOT, require, run

EXAMPLE = ROOT / "examples/lir_data/lir_data.lbkc"

TABLES = """package test.tables
copy pack NzWord by unit slots 1 {
    Nz(v: NzU64)
}
layout OptNz align 8 size 8 by niche_zero at 0 {
    None = 0 {},
    Some = 1 { val: NzWord at 0 }
}
layout Padded[r: Pool] align 8 size 24 {
    wide: U64 at 8,
    narrow: U8 at 0,
}
copy pack Link[r: Pool] by unit slots 1 nosend nosync {
    Link[lo: Pos](p: Ptr@r[U64, lo..lo+8]) zero(one: IsOne[8, lo..lo+8], same: EqPos[lo..lo], lt: LtPos[lo..lo+8])
}
copy pack Maybe by niche_zero(0) slots 1 {
    None()
    Some(n: NzU64)
}
sig Reader[c: Cell, l: Pos, h: Pos](ptr: Ptr@c[U64, l..h]) -> U64  # m: Memory@c[Unique; U64, l..h] -> m
extern "sysv" fn out(x: U64) -> U64 stack 16  # io: IoWait -> io
extern "bare" fn noop() -> ()
fn main() -> U64 { return 0 }
"""

READER = """package test.reader
sig Reader[l: Pos, h: Pos](p: Ptr@static[U64, l..h], one: IsOne[8, l..h]) -> U64  # rom: PoolRo@static[Imm] -> rom
static Word align 8 : U64 = bytes "2a00000000000000"
fn read[l: Pos, h: Pos](p: Ptr@static[U64, l..h], one: IsOne[8, l..h]) -> U64 {  # rom: PoolRo@static[Imm] -> rom
    x := load(p, one)  # rom
    return x  # rom
}
fn main() -> U64 {
    fp := mk_fn_ptr[Reader](read)
    (p, n) := static_ptr[Word] wits[start, end]
    match br_uncons_len(n) {
    case Empty(eq) =>
        return 1
    case Cons[mid](one, rest) =>
        static_cap()  # -> rom
        len := one_len(one)
        (head, tail) := ptr_split(p, len, rest)
        x := call_indirect(fp, head, one) wits[start, mid]  # rom -> rom
        drop_imm()  # rom
        return x - 42
    }
}
"""

SIGNED = """package test.signed
fn main() -> U64 {
    x := sext(U8(249))
    if !slt(x, 0) { return 1 }
    if !sle(x, x) { return 2 }
    if sar(x, 1) != 0 - 4 { return 3 }
    match br_nz(3) {
    case Nonzero(d: NzU64) =>
        if sdiv_nz(x, d) != 0 - 2 { return 4 }
        if srem_nz(x, d) != 0 - 1 { return 5 }
        return 0
    case Zero =>
        return 6
    }
}
"""


def check(work, src, native=True):
    expanded = work / "expanded.lbkc"
    ir = work / "data.lirt"
    run(LANG, src, "--check-erasure", "--fmt", "expand", "-o", expanded)
    require(run(LANG, expanded, "--fmt", "expand") == expanded.read_text(), "unstable format")
    run(LANG, expanded, "--check-erasure", "--check-spec", "--emit", "lirt", "-o", ir)
    require(run(LANG, src, "--emit", "lirt") == ir.read_text(), "format changed LIR")
    run(LAMBEK, "verify", ir)
    if native:
        exe = work / "exe"
        run(LAMBEK, "build", "--lbk", src, "--check-spec", "-o", exe)
        run(exe)
    print("PASS", src.name)
    return ir.read_text()


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        check(work, EXAMPLE)
        src = work / "signed.lbkc"
        src.write_text(SIGNED)
        check(work, src)
        src = work / "reader.lbkc"
        src.write_text(READER)
        check(work, src)
        src = work / "padding.lbkc"
        padded = (EXAMPLE.read_text().replace("size 16", "size 24")
                  .replace("push_stack(16", "push_stack(24").replace("br_div_len[16]", "br_div_len[24]")
                  .replace("pt -> x, y", "pt -> x, y, pad\n"
                           "                pad_uninit()  # pad -> rawPad\n"
                           "                uninit_pad[Unique]()  # rawPad -> pad")
                  .replace("x, y -> pt", "x, y, pad -> pt"))
        src.write_text(padded)
        check(work, src)
        src = work / "tables.lbkc"
        src.write_text(TABLES)
        ir = check(work, src, native=False)
        require("pads (1+7 16+8)" in ir, "incorrect padding")
        require("sysv" in ir and "bare" in ir and "stack 16" in ir, "extern metadata")
        src.write_text(TABLES.replace("{ return 0 }", "\n    ## ensures false\n{\n    return 0\n}"))
        run(LANG, src, "--check-spec", code=1, diagnostic="postcondition")
        print("PASS rejected false contract in data module")
        example = EXAMPLE.read_text()
        for source, old, new, diagnostic in [
            (TABLES, "wide: U64 at 8", "wide: U64 at 0", "overlap"),
            (TABLES, "wide: U64 at 8", "wide: U64 at 4", "misaligned"),
            (TABLES, "size 24", "size 25", "invalid size"),
            (TABLES, "val: NzWord at 0", "val: U64 at 0", "invalid schema"),
            (example, "pack OptBox by", "copy pack OptBox by", "copy pack"),
            (example, "zero(one) wits", "zero(n) wits", "invalid operands"),
            (example, "load(px, ox)  # x", "load(px, ox)  # y", "invalid operands"),
            (example, "div_nz(x, d)", "div_nz(x, y)", "invalid operands"),
            (example, "(q: U64, r: U64)", "(q: U8, r: U64)", "incorrect type"),
            (example, "return (0, x)", "return 0", "invalid function"),
            (example, "fn_ptr(0, add5)", "fn_ptr(0, point)", "invalid static"),
        ]:
            require(old in source, old)
            src.write_text(source.replace(old, new, 1))
            run(LANG, src, "--check-erasure")
            for flags in (["--check-spec"], ["--emit", "lirb"]):
                run(LANG, src, *flags, code=1, diagnostic=diagnostic)
            print("PASS rejected", new)


if __name__ == "__main__":
    main()
