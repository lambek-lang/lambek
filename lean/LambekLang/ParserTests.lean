import LambekLang.Lower
import LambekProof.DeadBranch
import LambekSpec.CodecBin
import LambekText.PrintLirt

namespace LambekLang.ParserTests
open Ast

private def roundTrip (src : String) : Bool := Id.run do
  let .ok m := parse src | return false
  let .ok () := checkErasure src | return false
  for s in [formatClean m, formatExpand m] do
    let .ok () := checkErasure s | return false
    unless (parse s).toOption == some m do return false
  return true

#guard roundTrip "package forms
## def Pair[A, B]: Type := A * B
## def HProp: LargeType := WorldPerm -> Proposition
## def Triv: Proposition := true
## def both: Nat -> Nat -> Nat := (x, y) => (x + y)
## subobject Pos: Type := Nat where (n) => (n > 0) { witness positive }
## subobject Pers: LargeType := HProp where persistent
## theorem ok ensures Triv { show Triv by decide }
fn f(x: U64) -> U64
    ## ensures result == x
{ return x }"
#guard (parse "package forms\n## def x: Nat := 1\n\n## + 1").toOption.isNone
#guard (parse "package forms\n## def f: Nat -> Nat := fn(x) => x").toOption.isNone
#guard (parse "package forms\n## def x: Nat := { 1 }").toOption.isNone
#guard (parse "package forms\nfn f() {\n    ## ensures true\n    return\n}").toOption.isNone
#guard (parse "package forms\nfn f() { for x := 1 { continue(0) } }").toOption.isNone
#guard (parse "package forms\nfn f() { if Some(i) := check_index(j, p) { return } }").toOption.isNone
#guard (parse "package forms\nlayout T align 1 size 1 by tag @0 : U8 { A = 0 {} }").toOption.isNone

private def signatures := "package a.b
fn f(x: U64) -> U32 { return U32(x) }
pub fn many(a: A) -> B, C, D { }
fn empty() { return }
fn explicit() -> Unit { return }"

#guard roundTrip signatures
#guard roundTrip "package a.b\nfn f(x: U64) -> U64\n    ## ensures result == x\n{\n    return x\n}"
#guard roundTrip "package a\nfn f()\n    ## ensures true\n{\n    return\n}"
#guard (parse signatures).toOption.any fun m =>
  m.funcs.map (·.results) == [[.u32], [.named "B", .named "C", .named "D"], [], [.unit]] &&
  (m.funcs.drop 2).all (·.result == .unit)
#guard match parse "package a\nfn f(x: U64) U32 { return U32(x) }" with
  | .error msg => msg == "expected -> or { after )"
  | _ => false
#guard (parse "package a\nfn f() -> { }").toOption.isNone
#guard (parse "package a\nfn f() -> U32, { }").toOption.isNone
#guard ((parse signatures).bind (lower · "empty")).toOption.isNone
-- Grouped parameter syntax is intentionally rejected (unpacked parameters only).
#guard (parse "package a\nfn f(x, y: U64) -> U64 { return x }").toOption.isNone
-- Old 'c region binder syntax is intentionally rejected.
#guard (parse "package a\nfn f['c](p: Slice@c[U32]) { return }").toOption.isNone

private def examples := r#"package proof.examples

## pub quotient Multiset[T] := Sequence[T] by Permutation[T] {
##     equivalence perm_is_equiv
## }

## theorem union_comm[T](a: Multiset[T], b: Multiset[T])
##     ensures union(a, b) == union(b, a)
## {
##     match a, b {
##         case [xs], [ys] =>
##             chain {
##                 union([xs], [ys]) == Multiset.mk(append(xs, ys)) by unfold union
##                 == Multiset.mk(append(ys, xs)) by extensionality(perm_append_comm(xs, ys))
##                 == union([ys], [xs]) by unfold union
##             }
##     }
## }

## pub theorem forest_step(xs: Sequence[U32], cur: U64)
##     requires hv: ValidForest(xs)
##     requires hcur: cur.toNat < xs.len
##     ensures xs[cur.toNat].toNat < xs.len
## {
##     show xs[cur.toNat].toNat < xs.len by hv(cur.toNat, hcur)
## }

## theorem par_sum_ok(xs: Sequence[U64])
##     requires xs.len > 0
##     ensures par_sum_spec(xs) == seq_sum(xs)
## {
##     extern lean "ParSumCert.par_sum_ok"
## }

## pub theorem hol[T: Inhabited](x: T)
##     ensures x == x
## {
##     extern isabelle "HOL.refl"
## }

fn main() -> U64 { return 0 }"#

#guard roundTrip examples
#guard (parse examples).toOption.any fun m =>
  match m.specs with
  | [.quot .., .proof _ _ _ (.steps [.cases _ [([.quot _, .quot _], [.calc _ links])]]),
     .proof h _ c (.steps [.showGoal _ (.exact (.app (.var "hv") _))]),
     .proof _ _ _ (.external .lean "ParSumCert.par_sum_ok"),
     .proof hol _ _ (.external .isabelle "HOL.refl")] =>
    links.length == 3 && h.isPublic && c.requires.map Prod.fst == [some "hv", some "hcur"] &&
    hol.typeParams == [("T", some "Inhabited")]
  | _ => false

private def structured := "package p
## def HProp: LargeType := WorldPerm -> Proposition
## pub def P(f: Nat -> Proposition): LargeProposition :=
##     forall (g: Nat -> Proposition) (exists (x: Nat) g(x)) <-> !f(0) || f(1) && g(1)
## def Same[T](x: T, y: T): Proposition :=
##     x == y
## def choose(x: Nat): Nat -> Nat :=
##     (y) => if x != 0 then x * y / 2 % 3 + (y << 2) else y >> 1
## inductive Color {
##     Red,
##     Blue(Nat)
## }
## def sum_nat(xs: Sequence[Nat]): Nat :=
##     match xs {
##         case nil => 0
##         case cons(h, t) => h + sum_nat(t)
##     }
## theorem iter(n: Nat, x: Nat, y: Nat)
##     requires h1: x >= 0
##     requires h2: x == y
##     ensures n == n
## {
##     induction n generalizing x, y {
##         case 0 => show 0 == 0 by decide
##         case succ(k, ih) =>
##             assume i: Nat
##             assume he: P(i)
##             obtain a, ha from he
##             have h: y == x by symmetry(h2)
##             assert i >= 0
##             if hpos: i > 0 {
##                 split { show x == y by h2 } { show y == x by rewrite [h1, <- h2] }
##             } else {
##                 if x == x { show Q.mk(x) == [x] by extensionality } else { show false by auto }
##             }
##             match a { case Some(b) => show b == b by reflexivity case None => show true by decide }
##             chain { x == y by h2; <= y by auto; < y + 1 by auto }
##     }
## }
fn demo(x: U64) -> U64
    ## requires hx: x < value(r, s).len
    ## ensures result == old(value(m))[x]
    ## ensures put(w)(value(m)) == value(r, s).get?(x)
{
    for i := x { ## invariant i <= x; decreases i
        match check_index(i, p) {
        case Some(j) =>
            return i
        case None => ## unreachable by auto
            return 0
        }
    }
}"

-- Expansion also inserts runtime loop, region, and index types. Both normal forms
-- preserve all ghosts and return to the same clean module.
private def checkFormats (src : String) : Bool := Id.run do
  let .ok m := parse src | return false
  let .ok () := checkErasure src | return false
  let clean := formatClean m
  let expanded := formatExpand m
  let .ok full := parse expanded true | return false
  let .ok short := parse clean | return false
  return (checkErasure clean).toOption.isSome && (checkErasure expanded).toOption.isSome &&
    formatExpand full == expanded && formatClean full == clean && formatClean short == clean &&
    short.specs == m.specs && full.specs == m.specs

#guard checkFormats structured
#guard checkFormats (structured.replace "; decreases i" "\n        ## decreases i")
#guard (parse structured).toOption.any fun m => (parse (formatClean m)).toOption == some m
#guard (parse structured).toOption.any fun m =>
  match m.specs with
  | [_, _, _, _, _, _, .proof _ _ _ (.steps [.induction "n" ["x", "y"] [_, (_, body)]])] =>
    body.any fun s => (s matches
      .casesIf (some "hpos") _ [.split _ [.showGoal _ (.rw [(false, _), (true, _)])]] _)
  | _ => false

-- Newline-terminated quantifier binders also parse cleanly.
#guard roundTrip "package p
## def AllPos(xs: Sequence[Nat]): Proposition :=
##     forall i: Nat
##     i < xs.len -> xs[i] >= 0"

#guard ((lex "package p\n## def P(): Proposition :=\n##   true\nfn f() { return }" >>= rows).toOption).any fun ls =>
  ls.map (·.topGhost) == [false, true, true, false, false, false]
#guard (parse "package p\n## pub theorem f() { split { } { }").toOption.isNone
#guard (parse "package p\n## theorem f() { extern other \"sym\" }").toOption.isNone
#guard (parse "package p\n## theorem f() { extern lean \"sym\"; assert true }").toOption.isNone
#guard (parse "package p\n## def X: Type := { x: A | P(x) }").toOption.isNone
#guard (parse "package p\nfn f() { return  ## unreachable by auto\n}").toOption.isNone
-- Elided region in .lbkc strict mode is rejected.
#guard (parse "package p\nfn f(p: Slice@c[U32]) { # m: Memory@c[Unique; U32]\n return\n}" true).toOption.isNone
#guard (parse "package p\nfn f[c: Region](p: Slice@c[U32]) { # m: Memory@c[Unique; U32]\n return\n}" true).toOption.isSome

private def forest := include_str "../../examples/forest_chase/forest_chase.lbk"
private def lirt := include_str "../../examples/forest_chase/lbk_forest.lirt"
private def bench := include_str "../../examples/forest_chase/lbk_forest_bench.lirt"
private def initPath := List.replicate 6 0 ++ [1, 0, 0, 0, 0, 1, 0, 0, 0, 0]

#guard checkFormats forest

private def checkForest (entry expected : String) : Bool := Id.run do
  let .ok m := parse forest | return false
  let .ok (p, _, info) := lowerWithSpecMap m entry | return false
  unless LambekText.printLirt p == expected do return false
  unless info.plan == [(2, [0, 0], 0)] do return false
  unless info.funcs.map (·.name) == m.funcs.map (·.name) do return false
  unless info.funcs.map (·.funcId) == List.range 7 do return false
  let [_, fill, chase, sum, rounds, main, bmain] := info.funcs | return false
  unless chase.params == [("p", 0), ("cur", 2), ("rem", 3), ("hops", 4)] &&
    chase.sliceLengths == [("p", 1)] && chase.sites == [⟨[0, 0], 0, .auto⟩] do return false
  unless info.funcs.map (·.loops.map (·.path)) == [[], [[0]], [[]], [[0, 0]], [[0]], [initPath], [initPath]] do
    return false
  unless info.funcs.map (·.loops.map (·.headers)) ==
    [[], [[4]], [[5, 6, 7]], [[5, 6]], [[5, 6]], [[18, 19]], [[18, 19]]] do return false
  for f in [fill, chase, sum, rounds] do
    let [l] := f.loops | return false
    unless l.spec matches [.invariant _, .decreases _] do return false
  unless chase.loops.head?.any (·.bindings == [("cur", 5), ("rem", 6), ("hops", 7)]) do return false
  for f in [main, bmain] do
    unless f.loops.head?.any (·.zeroInit == some ⟨18, 19, 11, 12⟩) do return false
  for f in info.funcs do
    let some fn := p.lookupFunc? f.funcId | return false
    for l in f.loops do
      let some (.loop _ _ _ vs _ _ _) := LambekProof.subtree l.path fn.body | return false
      unless vs.map Prod.fst == l.headers do return false
    for s in f.sites do
      let some (.branch (.brLt 5 1 9) _) := LambekProof.subtree s.path fn.body | return false
  return true

#guard checkForest "main" lirt
#guard checkForest "bench_main" bench
#guard (parse (forest.replace "by auto" "by forest_in_bounds")).toOption.any fun m =>
  (lowerWithSpecMap m "main").toOption.any fun (p, _, info) =>
    info.funcs.flatMap (·.sites) == [⟨[0, 0], 0, .proof (.var "forest_in_bounds")⟩] && LambekText.printLirt p == lirt
#guard (parse forest).toOption.any fun m =>
  (lowerWithSpecMap m "main").toOption.any fun (p, _, info) =>
    info.funcs.flatMap (·.sites) == [⟨[0, 0], 0, .auto⟩] && LambekText.printLirt p == lirt

private def helloIo := "package hello
pub fn greet() -> U64 {  # w: IoWait
    n := write_stdout(\"Hello, world!\\n\")  # w
    return n
}
pub fn main() -> U64 {  # w: IoWait
    n := greet()  # w
    if n == 14 {
        return 0
    } else {
        return 1
    }
}"

#guard checkFormats helloIo
#guard (parse helloIo).toOption.any fun m =>
  (lower m "main").toOption.any fun (p, _, _) =>
    p.hasExtern && p.statics.length == 1 && p.externs.length == 1 &&
    p.statics.head?.map (·.bytes) == some "Hello, world!\n".toUTF8.toList &&
    (LambekSpec.verifyProg p).isOk
#guard match (parse "package bad\nfn main() -> U64 {\n  n := write_stdout(\"hi\")\n  return n\n}").bind (lower · "main") with
  | .error msg => msg == "main: write_stdout requires IoWait"
  | _ => false
#guard match (parse "package bad\nfn greet() -> U64 { # w: IoWait\n  return write_stdout(\"hi\") # w\n}\nfn main() -> U64 {\n  return greet()\n}").bind (lower · "main") with
  | .error msg => msg == "main: missing IoWait"
  | _ => false
#guard match (parse "package bad\nfn main() -> U64 { # w: IoWait\n  n := write_stdout(\"hi\") # wrong\n  return n\n}").bind (lower · "main") with
  | .error msg => msg.startsWith "main: capability mismatch"
  | _ => false
end LambekLang.ParserTests
