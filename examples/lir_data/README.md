# LIR data in canonical Lambek

Run from the repository root.

```sh
lake build LambekLang lambek_lang lambek
src=examples/lir_data/lir_data.lbkc
.lake/build/bin/lambek_lang "$src" --check-erasure --check-spec --fmt expand
.lake/build/bin/lambek build --lbk "$src" -o /tmp/lir_data
/tmp/lir_data
```

The example checks each result in `main`. Exit 0 means every check passed.
Exits 1 through 5 identify the point, color, heap box, register sum and
dispatch checks in order. Exits 6 and 7 identify the quotient and remainder.

## Reading the three columns

- The first column binds values. A tuple lists LIR outputs in order.
  A register pack with an explicit tag binds the tag before its payload slots.
  An opened arm binds the payload before its zero-slot witnesses.
- The `#` column names capabilities. In `# x, y -> z` the instruction receives
  `x` and `y` and produces `z`. Reusing a name on the right binds a fresh
  capability. A read such as `load` keeps the input live. A case lists its
  new capabilities after `=>`. Every function starts with an implicit
  stack capability named `top` and must restore the empty stack on return.
- The `##` column is for erased specifications. This example uses the LIR
  verifier for resource and type checking. It has no proof obligations.

## Positions, fields and cases

A range `lo..hi` uses byte positions. `IsOne[8, lo..hi]` witnesses that
the range covers exactly one eight-byte element. In `point` and `box`,
the first `br_uncons_len` produces a witness for the head and a tail
length. The empty case of the second branch proves that the head ends at
the original upper bound. `cast_pos_val` transports the witness across
that equality.

Use `wits[c, lo, hi]` after `push_stack` or `[c, lo, hi]` after an allocation
case label to name fresh indices. For `mk_pack`, supply existing witnesses
in declaration order, optionally naming each formal as in `box`. An
indirect call can also supply `wits[...]` for its signature parameters.

Layout fields give byte offsets as in `x: U64 at 0`. A discriminant uses
`by tag U8 at 0` or `by niche_zero at 0`. A signature with one result
uses `sig UnaryU64(x: U64) -> U64`.

Field capabilities follow increasing byte offset, then padding capabilities
follow in increasing offset order. A variant places its tag capability first.
Cases follow LIR order. For layouts that means numeric tag order, and for
packs it means declaration order. The other branch pairs in this example
are `Nonzero/Zero`, `Divisible/Remainder`, `Empty/Cons` and `Some/None` for
allocation. Numeric case indices starting at zero also work.
