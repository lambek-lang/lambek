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

private def signatures := "package a.b
func f(x: U64) -> U32 { return U32(x) }
pub func many(a: A) -> B, C, D { }
func empty() { return }
func explicit() -> Unit { return }"

#guard roundTrip signatures
#guard roundTrip "package a.b\nfunc f(x: U64) -> U64 { spec { ensures result == x } return x }"
#guard roundTrip "package a\nfunc f() { spec {\nensures true\n} return }"
#guard (parse signatures).toOption.any fun m =>
  m.funcs.map (·.results) == [[.u32],[.named "B",.named "C",.named "D"],[],[.unit]] &&
  (m.funcs.drop 2).all (·.result == .unit)
#guard match parse "package a\nfunc f(x: U64) U32 { return U32(x) }" with
  | .error msg => msg == "expected -> or { after )"
  | _ => false
#guard (parse "package a\nfunc f() -> { }").toOption.isNone
#guard (parse "package a\nfunc f() -> U32, { }").toOption.isNone
#guard ((parse signatures).bind (lower · "empty")).toOption.isNone

private def examples := r#"package proof.examples
pub spec quot Multiset[T] := Seq[T] / Perm[T] {
    proof equiv := perm_is_equiv
}
proof union_comm[T](a, b: Multiset[T]) {
    ensures union(a, b) == union(b, a)
    match a, b {
    case [xs], [ys] =>
        calc {
            union([xs], [ys]) == Multiset.mk(append(xs, ys)) by unfold union
            == Multiset.mk(append(ys, xs)) by ext(perm_append_comm(xs, ys))
            == union([ys], [xs]) by unfold union
        }
    }
}

pub proof forest_step(xs: Seq[U32], cur: U64) {
    requires hv: ValidForest(xs)
    requires hcur: cur.toNat < xs.len
    ensures xs[cur.toNat].toNat < xs.len
    show xs[cur.toNat].toNat < xs.len by hv(cur.toNat, hcur)
}

proof par_sum_ok(xs: Seq[U64]) {
    requires xs.len > 0
    ensures par_sum_spec(xs) == seq_sum(xs)
    extern lean "ParSumCert.par_sum_ok"
}
pub proof hol[T: Inhabited](x: T) {
    ensures x == x; extern isabelle "HOL.refl"
}
func main() -> U64 { return 0 }"#

#guard roundTrip examples
#guard (parse examples).toOption.any fun m =>
  match m.specs with
  | [.quot .., .proof _ _ _ (.steps [.cases _ [([.quot _, .quot _], [.calc _ links])]]),
     .proof h _ c (.steps [.showGoal _ (.exact (.app (.var "hv") _))]),
     .proof _ _ _ (.external .lean "ParSumCert.par_sum_ok"),
     .proof hol _ _ (.external .isabelle "HOL.refl")] =>
    links.length == 3 && h.isPublic && c.requires.map Prod.fst == [some "hv",some "hcur"] &&
    hol.typeParams == [("T",some "Inhabited")]
  | _ => false

private def structured := "package p
spec type HProp := WorldPerm -> Prop
pub spec large prop P(f: Nat -> Prop) : Prop {
    forall g: Nat -> Prop, (exists x: Nat, g(x)) <-> !f(0) || f(1) && g(1)
}
spec prop Same[T](x, y: T): Prop := x == y
spec func choose(x: Nat) : Nat -> Nat {
    fn(y) => if x != 0 then x * y / 2 % 3 + (y << 2) else y >> 1
}
proof iter(n, x, y: Nat) {
    requires h1: x >= 0; requires h2: x == y; ensures n == n
    induction n generalizing x, y {
    case 0 => show 0 == 0 by decide
    case succ(k, ih) =>
        assume i: Nat; assume he: P(i)
        obtain a, ha from he
        have h: y == x by symm(h2)
        assert i >= 0
        if hpos: i > 0 {
            split { show x == y by h2 } { show y == x by rw [h1, <- h2] }
        } else {
            if x == x { show Q.mk(x) == [x] by ext } else { show false by auto }
        }
        match a { case Some(b) => show b == b by refl case None => show true by decide }
        calc { x == y by h2; <= y by auto; < y + 1 by auto }
    }
}
func demo(x: U64) -> U64 {
    spec {
        requires hx: x < val(r, s).len; ensures result == old(val(m))[x]
        ensures put(w)(val(m)) == val(r, s).get?(x)
    }
    for i := x { ## invariant i <= x; decreases i
        if Some(j) := lt_idx(i, p) {
            return i
        } else { ## unreachable by auto
            return 0
        }
    }
}"
-- Expansion also inserts runtime loop and index types. Both normal forms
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
  | [_,_,_,_,.proof _ _ _ (.steps [.induction "n" ["x","y"] [_,(_,body)]])] =>
    body.any fun s => (s matches
      .casesIf (some "hpos") _ [.split _ [.showGoal _ (.rw [(false,_),(true,_)])]] _)
  | _ => false

#guard (lex "pub spec prop P() :=\n a :=\nfunc f() { return }").toOption.any fun ls =>
  ls.map (·.ghost) == [true,false]
#guard (lex "spec prop P() :=\n\nfunc f() { return }").toOption.any fun ls =>
  ls.map (·.ghost) == [true,false]
#guard (lex "spec { xs.len | Q.mk(i) <-> a != b && c >= d || e << f >> g }").toOption.any fun ls =>
  ls.map (·.code) == [["spec","{","xs",".","len","|","Q",".","mk","(","i",")","<->","a",
    "!=","b","&&","c",">=","d","||","e","<<","f",">>","g","}"]]
#guard (parse "package p\npub proof f() { split { } { }").toOption.isNone
#guard (parse "package p\nproof f() { extern other \"sym\" }").toOption.isNone
#guard (parse "package p\nproof f() { extern lean \"sym\"; assert true }").toOption.isNone
#guard (parse "package p\nspec type X := { x: A | P(x) }").toOption.isNone
#guard (parse "package p\nfunc f() { return  ## unreachable by auto\n}").toOption.isNone

private def forest := include_str "../../examples/forest_chase/forest_chase.lbk"
private def lirt := include_str "../../examples/forest_chase/lbk_forest.lirt"
private def bench := include_str "../../examples/forest_chase/lbk_forest_bench.lirt"
private def initPath := List.replicate 6 0 ++ [1,0,0,0,0,1,0,0,0,0]

#guard checkFormats forest

private def checkForest (entry expected : String) : Bool := Id.run do
  let .ok m := parse forest | return false
  let .ok (p,_,info) := lowerWithSpecMap m entry | return false
  unless LambekText.printLirt p == expected do return false
  unless info.plan == [(2,[0,0],0)] do return false
  unless info.funcs.map (·.name) == m.funcs.map (·.name) do return false
  unless info.funcs.map (·.funcId) == List.range 7 do return false
  let [_,fill,chase,sum,rounds,main,bmain] := info.funcs | return false
  unless chase.params == [("p",0),("cur",2),("rem",3),("hops",4)] &&
    chase.sliceLengths == [("p",1)] && chase.sites == [⟨[0,0],0,.auto⟩] do return false
  unless info.funcs.map (·.loops.map (·.path)) == [[],[[0]],[[]],[[0,0]],[[0]],[initPath],[initPath]] do
    return false
  unless info.funcs.map (·.loops.map (·.headers)) ==
    [[],[[4]],[[5,6,7]],[[5,6]],[[5,6]],[[18,19]],[[18,19]]] do return false
  for f in [fill,chase,sum] do
    let [l] := f.loops | return false
    unless l.spec matches [.invariant _] do return false
  unless chase.loops.head?.any (·.bindings == [("cur",5),("rem",6),("hops",7)]) do return false
  unless rounds.loops.head?.any (·.spec == [.decreases (.var "rem")]) do return false
  for f in [main,bmain] do
    unless f.loops.head?.any (·.zeroInit == some ⟨18,19,11,12⟩) do return false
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
  (lowerWithSpecMap m "main").toOption.any fun (p,_,info) =>
    info.funcs.flatMap (·.sites) == [⟨[0,0],0,.named "forest_in_bounds"⟩] && LambekText.printLirt p == lirt
#guard (parse forest).toOption.any fun m =>
  (lowerWithSpecMap m "main").toOption.any fun (p,_,info) =>
    info.funcs.flatMap (·.sites) == [⟨[0,0],0,.auto⟩] && LambekText.printLirt p == lirt

private def helloIo := "package hello
pub func greet() -> U64 {  # w: IoWait
    n := write_stdout(\"Hello, world!\\n\")  # w
    return n
}
pub func main() -> U64 {  # w: IoWait
    n := greet()  # w
    if n == 14 {
        return 0
    } else {
        return 1
    }
}"

#guard checkFormats helloIo
#guard (parse helloIo).toOption.any fun m =>
  (lower m "main").toOption.any fun (p,_,_) =>
    p.hasExtern && p.statics.length == 1 && p.externs.length == 1 &&
    p.statics.head?.map (·.bytes) == some "Hello, world!\n".toUTF8.toList &&
    (LambekSpec.verifyProg p).isOk
#guard match (parse "package bad\nfunc main() -> U64 {\n  n := write_stdout(\"hi\")\n  return n\n}").bind (lower · "main") with
  | .error msg => msg == "main: write_stdout requires IoWait"
  | _ => false
#guard match (parse "package bad\nfunc greet() -> U64 { # w: IoWait\n  return write_stdout(\"hi\") # w\n}\nfunc main() -> U64 {\n  return greet()\n}").bind (lower · "main") with
  | .error msg => msg == "main: missing IoWait"
  | _ => false
#guard match (parse "package bad\nfunc main() -> U64 { # w: IoWait\n  n := write_stdout(\"hi\") # wrong\n  return n\n}").bind (lower · "main") with
  | .error msg => msg.startsWith "main: capability mismatch"
  | _ => false
end LambekLang.ParserTests
