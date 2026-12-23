import LambekLang.PSTT.FuncVC
import LambekLang.Parser

namespace LambekLang.PSTT.CoreTests

private def run (s : String) (enums : List EnumSig := []) : Res CheckedModule := do
  checkModule (← parse ("package p\n" ++ s)) enums

private def ok (s : String) (floor : PolicyFloor := .none) : Bool := Id.run do
  let .ok m := run s | return false
  let mut policy := PolicyFloor.none
  for p in m.proofs do
    if p.pending then return false
    policy := policy.join p.floor
  for sp in m.specs do policy := policy.join sp.floor
  return policy == floor

-- Negative inputs must get through the parser first.
private def bad (s : String) : Bool := Id.run do
  let .ok m := parse ("package p\n" ++ s) | return false
  return (checkModule m).toOption.isNone

private def forest := "## proposition ValidForest(xs: Sequence[U32]) {
##     forall (i: Nat) i < xs.len -> xs[i].toNat < xs.len
## }
## proof forest_step(xs: Sequence[U32], cur: U64) {
##     requires hv: ValidForest(xs)
##     requires hcur: cur.toNat < xs.len
##     ensures xs[cur.toNat].toNat < xs.len
##     show xs[cur.toNat].toNat < xs.len by hv(cur.toNat, hcur)
## }"
#guard ok forest

#guard ok "## large alias HProp := WorldPerm -> Proposition
## definition sep(p: HProp, q: HProp) -> HProp { fn(w) => p(w) && q(w) }
## large proposition Same(p: HProp, q: HProp) { p == q }
## proof self(p: HProp) { ensures Same(p, p); show p == p by reflexivity }"
-- `## alias` rejects LargeType bodies; `## large alias` is required.
#guard bad "## alias HProp := WorldPerm -> Proposition"
#guard ok "## definition id[T: Type](x: T) -> T { x }
## proof eq[T](x: T) { ensures id(x) == x; show id(x) == x by unfold id }
## proof useEq(n: Nat) { ensures n == n; show n == n by eq(n) }"
#guard ok "## definition id(x: Nat) -> Nat { x }
## proof calcTest(a: Nat, b: Nat, c: Nat) {
##   requires h1: a == b
##   requires h2: c == b
##   ensures id(a) == c
##   have back: b == c by symmetry(h2)
##   have both: a == c by rewrite [h1, <- h2]
##   chain { id(a) == a by unfold id; == b by h1; == c by back }
## }"
#guard ok "## proof chainTest(a: Nat, b: Nat, c: Nat) {
##   requires h: a <= b
##   requires k: b < c
##   ensures a < c
##   chain { a == a by reflexivity; <= b by h; < c by k }
## }"
#guard ok "## proof natInd(n: Nat, y: Nat) { ensures y == y
##   induction n generalizing y {
##     case 0 => show y == y by reflexivity
##     case succ(k, ih) => show y == y by ih(y)
##   }
## }"
#guard ok "## proof listInd(xs: Sequence[Nat], y: Nat) { ensures xs == xs && y == y
##   induction xs generalizing y {
##     case nil => split { show nil == nil by reflexivity } { show y == y by reflexivity }
##     case cons(a, tl, ih) =>
##       have fact: tl == tl && y == y by ih(y)
##       split { show cons(a, tl) == cons(a, tl) by reflexivity } { show y == y by fact.right }
##   }
## }"
#guard ok "## proof extP(P: Proposition) { ensures P == P; show P == P by extensionality }" .propext
#guard ok "## proof extQ(P: Proposition, Q: Proposition) {
##   requires h: P <-> Q; ensures P == Q; show P == Q by extensionality(h)
## }
## proof uses(P: Proposition) {
##   requires h: P <-> P; ensures P == P; show P == P by extQ(P, P, h)
## }" .propext
#guard ok "## proof extF(f: Nat -> Nat) { ensures f == f; show f == f by extensionality }" .constructive
#guard ok "## proof extG(f: Nat -> Proposition, g: Nat -> Proposition) {
##   requires h: forall (i: Nat) f(i) == g(i)
##   ensures f == g
##   show f == g by extensionality(h)
## }" .constructive
#guard ok "## definition eta(f: Nat -> Nat) -> Nat -> Nat { fn(x) => f(x) }
## definition bind(x: Nat) -> Nat -> Nat { fn(y) => x }
## proof alpha(f: Nat -> Nat, y: Nat) {
##   ensures eta(f) == f
##   ensures bind(y)(0) == y
##   split { show eta(f) == f by reflexivity } { show bind(y)(0) == y by reflexivity }
## }"
#guard ok "## proof quantifier() {
##   ensures forall (x: Nat) x == x -> x == x
##   assume y: Nat; assume h: y == y; show y == y by h
## }"
#guard ok "## proof obtainTest(P: Nat -> Proposition) {
##   requires h: exists (x: Nat) P(x) && false
##   ensures false
##   obtain y, hp from h; show false by hp.right
## }"
#guard ok "## proof byCases(n: Nat) { ensures n == n
##   if h: n == 0 { show n == n by reflexivity } else { show n == n by reflexivity }
## }"
#guard ok "## proof orTest(P: Proposition) { requires h: P || P; ensures P
##   match h { case Left(a) => show P by a; case Right(b) => show P by b }
## }"
#guard ok "## proof multi(b: Bool, x: Option[Nat]) { ensures b == b
##   match b, x {
##     case true, None => show true == true by reflexivity
##     case true, Some(y) => show true == true by reflexivity
##     case false, None => show false == false by reflexivity
##     case false, Some(y) => show false == false by reflexivity
##   }
## }"
-- First-class ## inductive inside Ast.Module (no external EnumSig parameter needed!).
#guard ok "## inductive Color { Red, Blue(Nat) }
## proof color(x: Color) {
##   ensures x == x
##   match x {
##     case Red => show Red == Red by reflexivity
##     case Blue(i) => show Blue(i) == Blue(i) by reflexivity
##   }
## }"
-- Structurally recursive ## definition + constructor-guarded iota-reduction!
#guard ok "## definition sum_nat(xs: Sequence[Nat]) -> Nat {
##   match xs {
##     case nil => 0
##     case cons(h, t) => h + sum_nat(t)
##   }
## }
## proof sum_nil() {
##   ensures sum_nat(nil) == 0
##   show sum_nat(nil) == 0 by reflexivity
## }
## proof sum_one(x: Nat) {
##   ensures sum_nat(cons(x, nil)) == x + 0
##   show sum_nat(cons(x, nil)) == x + 0 by reflexivity
## }"
-- Non-structurally-decreasing recursive definitions must be rejected!
#guard bad "## definition loop_bad(n: Nat) -> Nat {
##   match n {
##     case 0 => 0
##     case succ(k) => loop_bad(n)
##   }
## }"
#guard bad "## definition inf_bad(n: Nat) -> Nat { inf_bad(n) }"

#guard ok "## proof d() { ensures U8(255) == U8(255); show U8(255) == U8(255) by reflexivity }"
#guard ok "## proof d() { ensures 1 + 1 == 2; show 1 + 1 == 2 by decide }"
#guard ok "## definition read[T](xs: Sequence[T]) -> Option[T] { xs.get?(0) }
## definition edit(xs: Sequence[U64]) -> Sequence[U64] { append(xs.take(2), xs.drop(2)).set(0, U64(1)) }
## definition inc(x: U32) -> U32 { x + 1 }
## definition flag(b: Bool) -> Bool { true && !b }"
#guard (run r#"## proof leanOk() { ensures true; extern lean "A.ok" }
## proof hol[T: Inhabited](x: T) { ensures x == x; extern isabelle "HOL.refl" }"#).toOption.any
  fun m => match m.proofs with
    | [a, b] => a.external == some (.lean, "A.ok") && b.external == some (.isabelle, "HOL.refl") &&
      b.inhabited == ["T"] && a.pending && b.pending
    | _ => false

private def func := "## proof bound() { ensures true; show true by decide }
fn f(p: Slice@c[U32], n: U64) -> U64 { # m: Memory@c[Unique; U32] -> m
  ## requires h: value(m).len == n.toNat
  ## ensures result.toNat == old(value(m)).len
  ## ensures value(m).len == old(value(m)).len
  for i := n { ## invariant i.toNat <= old(value(m)).len; decreases i
    if i < n { return i } else { ## unreachable by bound
      return 0
    }
  }
}"
#guard (run func).toOption.any fun m => m.funcs.any fun f =>
  f.sites.length == 3 && f.requires.length == 1 && f.ensures.length == 2
#guard ok (func.replace "by bound" "by auto")
#guard ok "fn f() { # m: Memory@c[Unique; U32] ->
  ## ensures old(value(m)).len == 0
  return
}"
#guard ok "fn f() { # a: Atomic@c[1; U32]
  ## requires value(a) == 1
  return
}"
#guard ok "fn f(p: Slice@c[U32]) { # c: Pool[1]
  ## requires value(c, p).len == 1
  ## ensures value(c) == old(value(c))
  return
}"
#guard ok "fn f() { # w: Wand[U32, U64]
  ## ensures put(w)(U32(0)) == U64(0)
  return
}"
#guard ok "fn f() { # m: Memory@c[Read 1/2; U32]
  ## requires value(m).len == 1
  return
}"
#guard (run "## proof later(n: Nat) { ensures n >= 0; assert n >= 0; show n >= 0 by auto }").toOption.any
  fun m => m.proofs.any (·.pending)

-- Predicativity, formation, and absence of implicit conversions.
#guard bad "## proposition impred() { forall (P: Proposition) P }"
#guard bad "## proposition impred() { exists (P: Proposition) P }"
#guard bad "## alias Bad := Sequence[Proposition]"
#guard bad "## large alias HProp := WorldPerm -> Proposition
## alias Bad := Option[HProp]"
#guard bad "## alias Bad := Proposition -> Nat"
#guard bad "## alias Bad := Option[Nat -> Proposition]"
#guard bad "## proposition bad[T: LargeType](x: T) { true }"
#guard bad "## definition id[T](x: T) -> T { x }
## definition bad(x: Proposition) -> Proposition { id(x) }"
#guard bad "## large proposition Large() { forall (P: Proposition) P }
## proposition small(p: Proposition) { p }
## proposition bad() { small(Large()) }"
#guard bad "## definition bad() -> Nat -> Proposition { fn(i) => forall (P: Proposition) P }"
#guard bad "## proposition bad(f: Nat -> Proposition, g: Nat -> Proposition) { f == g }"
#guard bad "## proposition bad(n: U64, xs: Sequence[U32]) { n < xs.len }"
#guard bad "## definition bad(n: U64) -> Nat { n + 1 }"
#guard bad "## definition bad[T](xs: Sequence[T]) -> T { xs[0] }"
#guard bad "## proposition bad(n: Nat) { result == n }"
#guard bad "## definition bad(n: Nat) -> Nat { old(n) }"
#guard bad "## definition bad(P: Proposition) -> Nat { if P then 1 else 0 }"
#guard bad "## proof bad(P: Proposition) { ensures P || !P; show P || !P by LEM(P) }"
#guard bad "## proof bad(P: Proposition) { ensures P || !P; show P || !P by Classical.em(P) }"
#guard bad "## proof bad(P: Proposition) { ensures true; if P { show true by decide } else { show true by decide } }"
#guard bad "## proof bad() { ensures false; show false by decide }"
#guard bad "## proof bad(x: Nat, y: Nat) { requires h: x == y; ensures x == y; show x == y by reflexivity }"
#guard bad "## proof bad(x: Nat) { ensures old(x) == x; show x == x by reflexivity }"
#guard bad "## proof bad() { ensures result == 0; show result == 0 by reflexivity }"
#guard bad "## proof bad(m: Memory[U32]) { ensures true; show true by decide }"
#guard (parse "package p\n## proof bad() { # m: Memory@c[Unique; U32]\n## ensures true; show true by decide }").toOption.isNone
#guard bad r#"## proof bad[T](x: T) { ensures x == x; extern isabelle "HOL.refl" }"#
#guard bad "## proof bad(x: Nat) { ensures x == x; show x == x by bad(x) }"
#guard bad "## proof bad(x: Bool) { ensures true; match x { case true => show true by decide } }"
#guard bad "## proof bad(x: Nat) { ensures true; assume h: false; show true by decide }"
#guard bad "## proof bad(x: Nat) { ensures true; have h: false by reflexivity; show true by decide }"
#guard bad "## proof q(x: Nat) { ensures true; match x { case [a] => show true by decide } }"
#guard bad (func.replace "by bound" "by nonexistent_lemma")
#guard bad (func.replace "Unique" "Uninit")
#guard bad (func.replace "-> m" "->")
#guard bad (func.replace "-> m" "-> out: Memory@c[Unique; U32]")
#guard bad (func.replace "h: value(m)" "h: old(value(m))")
#guard bad (func.replace "h: value(m).len" "h: result.toNat")
#guard bad "fn f() { # a: Atomic@c[1/2; U32]
  ## requires value(a) == 1
  return
}"
#guard bad "fn f() { # m: Memory@c[Unique; U32]
  ## ensures value(m).len == 0
  free() # m
  return
}"

-- FuncVC contract verification: reject false postconditions, broken decreases, and missing preconditions.
private def verifyOk (s : String) : Bool := Id.run do
  let .ok m := parse ("package p\n" ++ s) | return false
  let .ok c := checkModule m >>= Discharger.dischargeModule | return false
  return (FuncVC.verifyModule m c).toOption.isSome

private def verifyBad (s : String) : Bool := Id.run do
  let .ok m := parse ("package p\n" ++ s) | return false
  let .ok c := checkModule m >>= Discharger.dischargeModule | return false
  return (FuncVC.verifyModule m c).toOption.isNone

#guard verifyOk "fn id64(x: U64) -> U64 {
  ## ensures result == x
  return x
}"
#guard verifyBad "fn bad_post(x: U64) -> U64 {
  ## ensures result == x + 1
  return x
}"
#guard verifyBad "fn bad_dec(n: U64) -> U64 {
  for i := n { ## decreases i.toNat
    if i == 0 { return 0 }
    continue(i)
  }
}"
#guard verifyBad "fn need_pos(x: U64) -> U64 {
  ## requires x.toNat > 0
  return x
}
fn caller() -> U64 {
  return need_pos(0)
}"
#guard verifyOk "fn need_pos(x: U64) -> U64 {
  ## requires x.toNat > 0
  return x
}
fn caller() -> U64 {
  return need_pos(1)
}"

-- Even well-formed major premises cannot authorize large elimination.
private def disj := form "||" (truth true) (truth false)
private def existsNat := quant false .nat (truth true)
private def ctx : Context :=
  { facts := [("h", disj), ("e", existsNat), ("bot", truth false)] }
private def absurd := prove (truth false) (.var "bot")
private def noElim (r : Rule) (t : Ty) : Bool := Id.run do
  let k := CoreProofTerm.node (.value t) .falseElim [absurd]
  let ps := if r matches .orElim then [prove disj (.var "h"), k, k]
    else [prove existsNat (.var "e"), k]
  let .error msg := Check.checkProofTerm ctx (.node (.value t) r ps) | return false
  return msg == "only False can eliminate into Type or LargeType"
#guard noElim .orElim .nat
#guard noElim .orElim .prop
#guard noElim .exElim .nat
#guard noElim .exElim (.arrow .nat .prop)
#guard (Check.checkClosed ctx (.node (.value .nat) .falseElim [absurd])).toOption == some .none
#guard (Check.checkClosed ctx (.node (.value .prop) .falseElim [absurd])).toOption == some .none
#guard (Check.checkClosed ctx (prove (truth true) .falseElim [absurd])).toOption == some .none
#guard (Check.checkClosed ctx (prove (quant true .prop (truth true)) .falseElim [absurd])).toOption ==
  some .none
#guard (Check.checkClosed ctx (prove (truth false) .byAutoPlaceholder)).toOption.isNone
#guard (Check.checkProofTerm ctx (prove (truth false) (.externRef .lean "bad"))).toOption.isNone
#guard (Check.checkProofTerm ctx (prove (truth false) .trueIntro)).toOption.isNone
#guard (Check.checkProofTerm ctx (prove (.mk (.quant true .prop) (.val .prop) [truth true])
  .falseElim [absurd])).toOption.isNone

#guard ok "## proof wrap() { ensures U8(255) + 1 == U8(0); show U8(255) + 1 == U8(0) by decide }"
#guard bad "## proof wrap() { ensures U8(255) + 1 > 0; show U8(255) + 1 > 0 by decide }"
#guard ok "## proof arithmetic() { ensures 9 / 2 == 4; show 9 / 2 == 4 by decide }"
#guard ok "## proof boolCase(b: Bool, c: Bool) { ensures true
##   if b && c { show true by decide } else { show true by decide }
## }"
#guard ok "## proof above(x: Nat, y: Nat) { requires h: x == y; ensures y == x; show y == x by symmetry(h) }"
#guard bad "## definition f(x: Nat) -> Nat { x }
## proof bad() { ensures 1 == 1; show 1 == 1 by unfold f }"
#guard bad "## definition keep(x: Nat) -> Nat -> Nat { fn(y) => x }
## proof bad(x: Nat) { ensures keep(x)(0) == 0; show keep(x)(0) == 0 by reflexivity }"
#guard ok "## proof cases(xs: Sequence[Nat]) { ensures xs == xs
##   match xs {
##     case nil => show nil == nil by reflexivity
##     case cons(a, tl) => show cons(a, tl) == cons(a, tl) by reflexivity
##   }
## }"
#guard ok "## proof iff(P: Proposition, Q: Proposition) {
##   requires h: P <-> Q; requires hp: P; ensures Q; show Q by rewrite [<- h]
## }"
#guard ok "## proof chainImpl(P: Proposition, Q: Proposition, R: Proposition) {
##   requires h: P -> Q; requires h2: Q -> R; ensures P -> R
##   chain { P -> Q by h; -> R by h2 }
## }"
#guard (run "fn f(i: U64) {
  for i := i { ## invariant i == old(i)
    return
  }
}").toOption.any fun m => match m.funcs with
  | [f] => match f.sites with
    | [⟨_, _, _, .invariant (.mk _ _ [.mk (.var "i") .., .mk (.input "i") ..])⟩] => true
    | _ => false
  | _ => false
#guard (Check.proofEq {} (prove (truth true) .trueIntro)
  (prove (truth true) .byDecide)).toOption.isSome
#guard (Check.proofEq {} (prove (truth false) .trueIntro)
  (prove (truth false) .byDecide)).toOption.isNone
#guard (Check.checkProofTerm {} (prove (truth true) (.lemmaRef "unknown" []))).toOption.isNone
#guard (Check.checkProofTerm {} (prove (truth true) .eqRefl)).toOption.isNone

private def zero := Term.mk (.lit 0) (.val .nat) []
private def idNat := Term.mk (.lam .nat) (.val (.arrow .nat .nat))
  [.mk (.bound 0) (.val .nat) []]
private def appZero := Term.prim "app" (.val .nat) [idNat, zero]
private def zeroRefl := prove (eqn zero zero) .eqRefl
private def trivial := prove (truth true) .trueIntro
#guard (Check.checkClosed {} (prove existsNat (.exIntro zero) [trivial])).toOption == some .none
#guard (Check.checkClosed {} (prove disj .orInl [trivial])).toOption == some .none
#guard (Check.checkClosed {} (prove (eqn appZero appZero) (.congrArg idNat)
  [zeroRefl])).toOption == some .none
#guard (Check.checkClosed {} (prove (eqn zero zero) .eqTrans [zeroRefl, zeroRefl])).toOption ==
  some .none
#guard (Check.checkClosed {} (prove existsNat (.exIntro (truth true)) [trivial])).toOption.isNone
#guard (Check.checkClosed {} (prove (truth false) (.congrArg idNat) [zeroRefl])).toOption.isNone
#guard ok "## proof elim(P: Proposition) { requires h: P || P; ensures forall (Q: Proposition) P
##   match h {
##     case Left(a) => assume Q: Proposition; show P by a
##     case Right(b) => assume Q: Proposition; show P by b
##   }
## }"
#guard ok "## proof unpack(P: Proposition) { requires h: exists (i: Nat) P; ensures forall (Q: Proposition) P
##   obtain i, hp from h; assume Q: Proposition; show P by hp
## }"
#guard ok "fn f(s: Slice@r[U32]) { # r: PoolRo[1/2]
  ## requires value(r, s).len == 0
  return
}"
#guard bad "fn f(s: Slice@r[U32]) { # c: PoolRo[1/2]
  ## requires value(c, s).len == 0
  return
}"
#guard bad "## proof bad() { ensures true; have h: true by decide; show true by symmetry(h) }"
#guard bad "## proof bad(x: Nat) { ensures x == 0
##   induction x {
##     case 0 => show 0 == 0 by reflexivity
##     case succ(k, ih) => show succ(k) == 0 by ih
##   }
## }"

#guard ok "## proof extFact(f: Nat -> Nat, g: Nat -> Nat) {
##   requires h: forall (x: Nat) f(x) == g(x)
##   ensures f == g
##   show f == g by extensionality
## }" .constructive
#guard ok "fn f() { # m: Memory@c[Unique; U32] -> out
  ## ensures value(out) == old(value(m))
  return
}"
#guard bad "fn f() { # m: Memory@c[Unique; U32] -> out
  ## ensures value(out) == value(m)
  return
}"
#guard bad "fn f() { # m: Memory@c[Uninit; U32] -> m: Memory@c[Unique; U32]
  ## ensures value(m) == old(value(m))
  return
}"
#guard bad "## proof fnBad(f: Nat -> Nat, g: Nat -> Nat) {
##   requires h: f == g; ensures f == g; show f == g by extensionality(h)
## }"

private def closed (c : Context) (p : CoreProofTerm) :=
  (Check.checkClosed c p).toOption == some .none

#guard Prelude.entries.length == 81
#guard (Prelude.entries.map PreludeEntry.name).eraseDups.length == Prelude.entries.length
#guard Prelude.entries.all fun d =>
  (Check.formula { tvars := d.typeParams } d.statement).toOption.isSome
#guard Prelude.entries.all fun d =>
  closed { tvars := d.typeParams } (prove d.statement (.preludeRef d.name (d.typeParams.map Ty.tvar)))
#guard Prelude.entries.all fun d =>
  let ts := d.typeParams.map fun _ => Ty.u32
  closed {} (prove (d.statement.inst (d.typeParams.zip ts) []) (.preludeRef d.name ts))

private def rejectRef (name : String) (ts : List Ty) (msg : String) : Bool :=
  match Check.checkClosed {} (prove (truth true) (.preludeRef name ts)) with
  | .error e => e == msg
  | .ok _ => false
#guard rejectRef "unknown" [] "unknown prelude theorem"
#guard rejectRef "Nat.le_refl" [.nat] "wrong number of type arguments"
#guard rejectRef "Seq.length_set" [] "wrong number of type arguments"
#guard rejectRef "Seq.length_set" [.prop] "type argument must be a Type"
#guard rejectRef "Seq.length_set" [.tvar "T"] "ill-formed type or non-Type argument"
#guard rejectRef "Nat.le_refl" [] "definitional equality failed"

private def one := Term.mk (.lit 1) (.val .nat) []
private def test := eqn zero one
private def refute := prove (neg test) .byDecide
private def pos := Rule.ifPos (truth true) zero one
private def negRule := Rule.ifNeg test zero one
private def branch (p result : Term) := eqn (.prim "if" (.val .nat) [p, zero, one]) result
private def rejected (p : Term) (r : Rule) (ps : List CoreProofTerm) :=
  (Check.checkClosed {} (prove p r ps)).toOption.isNone
#guard closed {} (prove (branch (truth true) zero) pos [trivial])
#guard closed {} (prove (branch test one) negRule [refute])
#guard rejected (branch (truth true) one) pos [trivial]
#guard rejected (branch test zero) negRule [refute]
#guard rejected (branch (truth true) zero) pos [refute]
#guard rejected (branch test one) negRule [trivial]
#guard rejected (branch (truth true) zero) pos []
#guard rejected (branch test one) negRule [refute, refute]
#guard rejected (branch test one) negRule [prove (neg test) .byAutoPlaceholder]
#guard rejected (branch (truth true) zero) (.ifPos (truth true) zero test) [trivial]
#guard rejected (branch test one) (.ifNeg test test one) [refute]
#guard rejected (branch existsNat zero) (.ifPos existsNat zero one)
  [prove existsNat (.exIntro zero) [trivial]]
private def predNat (b : Bool) := Term.mk (.lam .nat) (.val (.arrow .nat .prop)) [truth b]
#guard closed {} (prove (eqn (.prim "if" (predNat true).kind [test, predNat true, predNat false])
  (predNat false)) (.ifNeg test (predNat true) (predNat false)) [refute])

end LambekLang.PSTT.CoreTests
