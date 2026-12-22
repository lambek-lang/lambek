import LambekLang.PSTT.ProofElab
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
  return policy == floor

-- Negative inputs must get through the parser first.
private def bad (s : String) : Bool := Id.run do
  let .ok m := parse ("package p\n" ++ s) | return false
  return (checkModule m).toOption.isNone

private def forest := "spec prop ValidForest(xs: Seq[U32]): Prop :=
    forall i: Nat, i < xs.len -> xs[i].toNat < xs.len
proof forest_step(xs: Seq[U32], cur: U64) {
    requires hv: ValidForest(xs)
    requires hcur: cur.toNat < xs.len
    ensures xs[cur.toNat].toNat < xs.len
    show xs[cur.toNat].toNat < xs.len by hv(cur.toNat, hcur)
}"
#guard ok forest

#guard ok "spec type HProp := WorldPerm -> Prop
spec func sep(p, q: HProp): HProp := fn(w) => p(w) && q(w)
spec large prop Same(p,q: HProp) := p == q
proof self(p: HProp) { ensures Same(p,p) show p == p by refl }"
#guard ok "spec func id[T: Set](x: T): T := x
proof eq[T](x: T) { ensures id(x) == x show id(x) == x by unfold id }
proof useEq(n: Nat) { ensures n == n show n == n by eq(n) }"
#guard ok "spec func id(x: Nat): Nat := x
proof calcTest(a,b,c: Nat) { requires h1: a == b requires h2: c == b ensures id(a) == c
  have back: b == c by symm(h2)
  have both: a == c by rw [h1, <- h2]
  calc { id(a) == a by unfold id; == b by h1; == c by back } }"
#guard ok "proof chain(a,b,c: Nat) { requires h: a <= b requires k: b < c ensures a < c
  calc { a == a by refl; <= b by h; < c by k } }"
#guard ok "proof natInd(n,y: Nat) { ensures y == y
  induction n generalizing y {
    case 0 => show y == y by refl
    case succ(k, ih) => show y == y by ih(y) } }"
#guard ok "proof listInd(xs: Seq[Nat], y: Nat) { ensures xs == xs && y == y
  induction xs generalizing y {
    case nil => split { show nil == nil by refl } { show y == y by refl }
    case cons(a,tl,ih) =>
      have fact: tl == tl && y == y by ih(y)
      split { show cons(a,tl) == cons(a,tl) by refl } { show y == y by fact.right } } }"
#guard ok "proof extP(P: Prop) { ensures P == P show P == P by ext }" .propext
#guard ok "proof extQ(P,Q: Prop) { requires h: P <-> Q ensures P == Q show P == Q by ext(h) }
proof uses(P: Prop) { requires h: P <-> P ensures P == P show P == P by extQ(P,P,h) }" .propext
#guard ok "proof extF(f: Nat -> Nat) { ensures f == f show f == f by ext }" .constructive
#guard ok "proof extG(f,g: Nat -> Prop) {
  requires h: forall i: Nat, f(i) == g(i) ensures f == g show f == g by ext(h)
}" .constructive
#guard ok "spec func eta(f: Nat -> Nat): Nat -> Nat := fn(x) => f(x)
spec func bind(x: Nat): Nat -> Nat := fn(y) => x
proof alpha(f: Nat -> Nat, y: Nat) { ensures eta(f) == f ensures bind(y)(0) == y
  split { show eta(f) == f by refl } { show bind(y)(0) == y by refl } }"
#guard ok "proof quantifier() { ensures forall x: Nat, x == x -> x == x
  assume y: Nat assume h: y == y show y == y by h }"
#guard ok "proof obtainTest(P: Nat -> Prop) { requires h: exists x: Nat, P(x) && false ensures false
  obtain y,hp from h show false by hp.right }"
#guard ok "proof byCases(n: Nat) { ensures n == n
  if h: n == 0 { show n == n by refl } else { show n == n by refl } }"
#guard ok "proof orTest(P: Prop) { requires h: P || P ensures P
  match h { case Left(a) => show P by a case Right(b) => show P by b } }"
#guard ok "proof multi(b: Bool, x: Opt[Nat]) { ensures b == b
  match b,x {
    case true,None => show true == true by refl
    case true,Some(y) => show true == true by refl
    case false,None => show false == false by refl
    case false,Some(y) => show false == false by refl } }"
#guard (run "proof color(x: Color) {
  ensures true match x { case Red => show true by decide case Blue => show true by decide }
}" [⟨"Color",[("Red",[]),("Blue",[])]⟩]).toOption.isSome
#guard ok "proof d() { ensures U8(255) == U8(255) show U8(255) == U8(255) by refl }"
#guard ok "proof d() { ensures 1 + 1 == 2 show 1 + 1 == 2 by decide }"
#guard ok "spec func read[T](xs: Seq[T]): Opt[T] := xs.get?(0)
spec func edit(xs: Seq[U64]): Seq[U64] := append(xs.take(2),xs.drop(2)).set(0,U64(1))
spec func inc(x: U32): U32 := x + 1
spec func flag(b: Bool): Bool := true && !b"
#guard (run r#"proof leanOk() { ensures true extern lean "A.ok" }
proof hol[T: Inhabited](x: T) { ensures x == x extern isabelle "HOL.refl" }"#).toOption.any
  fun m => match m.proofs with
    | [a,b] => a.external == some (.lean,"A.ok") && b.external == some (.isabelle,"HOL.refl") &&
      b.inhabited == ["T"] && a.pending && b.pending
    | _ => false

private def func := "proof bound() { ensures true show true by decide }
func f['c](p: Slice@c[U32], n: U64) -> U64 { # m: Mem@c[Unique; U32] -> m
  spec { requires h: val(m).len == n.toNat ensures result.toNat == old(val(m)).len
         ensures val(m).len == old(val(m)).len }
  for i := n { ## invariant i.toNat <= old(val(m)).len; decreases i
    if i < n { return i } else { ## unreachable by bound
      return 0
    }
  }
}"
#guard (run func).toOption.any fun m => m.funcs.any fun f =>
  f.sites.length == 3 && f.requires.length == 1 && f.ensures.length == 2
#guard ok (func.replace "by bound" "by auto")
#guard ok "func f() { # m: Mem@c[Unique; U32] ->
  spec { ensures old(val(m)).len == 0 }
  return
}"
#guard ok "func f() { # a: Atomic@c[1; U32]
  spec { requires val(a) == 1 }
  return
}"
#guard ok "func f['c](p: Slice@c[U32]) { # c: Pool[1]
  spec { requires val(c,p).len == 1 ensures val(c) == old(val(c)) }
  return
}"
#guard ok "func f() { # w: Wand[U32,U64]
  spec { ensures put(w)(U32(0)) == U64(0) }
  return
}"
#guard ok "func f() { # m: Mem@c[Read 1/2; U32]
  spec { requires val(m).len == 1 }
  return
}"
#guard (run "proof later(n: Nat) { ensures n >= 0 assert n >= 0 show n >= 0 by auto }").toOption.any
  fun m => m.proofs.any (·.pending)

-- Predicativity, formation, and absence of implicit conversions.
#guard bad "spec prop impred() := forall P: Prop, P"
#guard bad "spec prop impred() := exists P: Prop, P"
#guard bad "spec type Bad := Seq[Prop]"
#guard bad "spec type HProp := WorldPerm -> Prop
spec type Bad := Opt[HProp]"
#guard bad "spec type Bad := Prop -> Nat"
#guard bad "spec type Bad := Opt[Nat -> Prop]"
#guard bad "spec prop bad[T: Col](x:T) := true"
#guard bad "spec func id[T](x:T): T := x
spec func bad(x: Prop): Prop := id(x)"
#guard bad "spec large prop Large() := forall P: Prop, P
spec prop small(p: Prop) := p
spec prop bad() := small(Large())"
#guard bad "spec func bad(): Nat -> Prop := fn(i) => forall P: Prop, P"
#guard bad "spec prop bad(f,g: Nat -> Prop) := f == g"
#guard bad "spec prop bad(n: U64, xs: Seq[U32]) := n < xs.len"
#guard bad "spec func bad(n: U64): Nat := n + 1"
#guard bad "spec func bad[T](xs: Seq[T]): T := xs[0]"
#guard bad "spec prop bad(n: Nat) := result == n"
#guard bad "spec func bad(n: Nat): Nat := old(n)"
#guard bad "spec func bad(P: Prop): Nat := if P then 1 else 0"
#guard bad "proof bad(P: Prop) { ensures P || !P show P || !P by LEM(P) }"
#guard bad "proof bad(P: Prop) { ensures P || !P show P || !P by Classical.em(P) }"
#guard bad "proof bad(P: Prop) { ensures true if P { show true by decide } else { show true by decide } }"
#guard bad "proof bad() { ensures false show false by decide }"
#guard bad "proof bad(x,y: Nat) { requires h: x == y ensures x == y show x == y by refl }"
#guard bad "proof bad(x: Nat) { ensures old(x) == x show x == x by refl }"
#guard bad "proof bad() { ensures result == 0 show result == 0 by refl }"
#guard bad "proof bad(m: Mem[U32]) { ensures true show true by decide }"
#guard (parse "package p\nproof bad() { # m: Mem@c[Unique; U32]\n ensures true show true by decide }").toOption.isNone
#guard bad r#"proof bad[T](x: T) { ensures x == x extern isabelle "HOL.refl" }"#
#guard bad "proof bad(x: Nat) { ensures x == x show x == x by bad(x) }"
#guard bad "proof bad(x: Bool) { ensures true match x { case true => show true by decide } }"
#guard bad "proof bad(x: Nat) { ensures true assume h: false show true by decide }"
#guard bad "proof bad(x: Nat) { ensures true have h: false by refl show true by decide }"
#guard match run "proof q(x: Nat) { ensures true match x { case [a] => show true by decide } }" with
  | .error msg => msg == "quotient proofs require PSTT.Quot"
  | _ => false
#guard bad (func.replace "by bound" "by nonexistent_lemma")
#guard bad (func.replace "Unique" "Uninit")
#guard bad (func.replace "-> m" "->")
#guard bad (func.replace "-> m" "-> out: Mem@c[Unique; U32]")
#guard bad (func.replace "h: val(m)" "h: old(val(m))")
#guard bad (func.replace "h: val(m).len" "h: result.toNat")
#guard bad "func f() { # a: Atomic@c[1/2; U32]
  spec { requires val(a) == 1 }
  return
}"
#guard bad "func f() { # m: Mem@c[Unique; U32]
  spec { ensures val(m).len == 0 }
  free() # m
  return
}"

-- Even well-formed major premises cannot authorize large elimination.
private def disj := form "||" (truth true) (truth false)
private def existsNat := quant false .nat (truth true)
private def ctx : Context :=
  { facts := [("h",disj),("e",existsNat),("bot",truth false)] }
private def absurd := prove (truth false) (.var "bot")
private def noElim (r : Rule) (t : Ty) : Bool := Id.run do
  let k := CoreProofTerm.node (.value t) .falseElim [absurd]
  let ps := if r matches .orElim then [prove disj (.var "h"),k,k]
    else [prove existsNat (.var "e"),k]
  let .error msg := Check.checkProofTerm ctx (.node (.value t) r ps) | return false
  return msg == "only False can eliminate into Set or Col"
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

#guard ok "proof wrap() { ensures U8(255) + 1 == U8(0) show U8(255) + 1 == U8(0) by decide }"
#guard bad "proof wrap() { ensures U8(255) + 1 > 0 show U8(255) + 1 > 0 by decide }"
#guard ok "proof arithmetic() { ensures 9 / 2 == 4 show 9 / 2 == 4 by decide }"
#guard ok "proof boolCase(b,c: Bool) { ensures true
  if b && c { show true by decide } else { show true by decide } }"
#guard ok "proof above(x,y: Nat) { requires h: x == y ensures y == x
  show y == x by symm(h) }"
#guard bad "spec func f(x: Nat): Nat := x
proof bad() { ensures 1 == 1 show 1 == 1 by unfold f }"
#guard bad "spec func keep(x: Nat): Nat -> Nat := fn(y) => x
proof bad(x: Nat) { ensures keep(x)(0) == 0 show keep(x)(0) == 0 by refl }"
#guard ok "proof cases(xs: Seq[Nat]) { ensures xs == xs match xs {
    case nil => show nil == nil by refl
    case cons(a,tl) => show cons(a,tl) == cons(a,tl) by refl } }"
#guard ok "proof iff(P,Q: Prop) { requires h: P <-> Q requires hp: P
  ensures Q show Q by rw [<- h] }"
#guard ok "proof chain(P,Q,R: Prop) { requires h: P -> Q requires h2: Q -> R ensures P -> R
  calc { P -> Q by h; -> R by h2 } }"
#guard (run "func f(i: U64) {
  for i := i { ## invariant i == old(i)
    return
  }
}").toOption.any fun m => match m.funcs with
  | [f] => match f.sites with
    | [⟨_,_,_,.invariant (.mk _ _ [.mk (.var "i") ..,.mk (.input "i") ..])⟩] => true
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
private def appZero := Term.prim "app" (.val .nat) [idNat,zero]
private def zeroRefl := prove (eqn zero zero) .eqRefl
private def trivial := prove (truth true) .trueIntro
#guard (Check.checkClosed {} (prove existsNat (.exIntro zero) [trivial])).toOption == some .none
#guard (Check.checkClosed {} (prove disj .orInl [trivial])).toOption == some .none
#guard (Check.checkClosed {} (prove (eqn appZero appZero) (.congrArg idNat)
  [zeroRefl])).toOption == some .none
#guard (Check.checkClosed {} (prove (eqn zero zero) .eqTrans [zeroRefl,zeroRefl])).toOption ==
  some .none
#guard (Check.checkClosed {} (prove existsNat (.exIntro (truth true)) [trivial])).toOption.isNone
#guard (Check.checkClosed {} (prove (truth false) (.congrArg idNat) [zeroRefl])).toOption.isNone
#guard ok "proof elim(P: Prop) { requires h: P || P ensures forall Q: Prop, P
  match h {
    case Left(a) => assume Q: Prop show P by a
    case Right(b) => assume Q: Prop show P by b } }"
#guard ok "proof unpack(P: Prop) { requires h: exists i: Nat, P ensures forall Q: Prop, P
  obtain i,hp from h assume Q: Prop show P by hp }"
#guard ok "func f['r](s: Slice@r[U32]) { # r: PoolRo[1/2]
  spec { requires val(r,s).len == 0 }
  return
}"
#guard bad "func f['r](s: Slice@r[U32]) { # c: PoolRo[1/2]
  spec { requires val(c,s).len == 0 }
  return
}"
#guard bad "proof bad() { ensures true
  have h: true by decide show true by symm(h) }"
#guard bad "proof bad(x: Nat) { ensures x == 0
  induction x {
    case 0 => show 0 == 0 by refl
    case succ(k,ih) => show succ(k) == 0 by ih } }"

#guard ok "proof extFact(f,g: Nat -> Nat) { requires h: forall x: Nat, f(x) == g(x)
  ensures f == g show f == g by ext }" .constructive
#guard ok "func f() { # m: Mem@c[Unique; U32] -> out
  spec { ensures val(out) == old(val(m)) }
  return
}"
#guard bad "func f() { # m: Mem@c[Unique; U32] -> out
  spec { ensures val(out) == val(m) }
  return
}"
#guard bad "func f() { # m: Mem@c[Uninit; U32] -> m: Mem@c[Unique; U32]
  spec { ensures val(m) == old(val(m)) }
  return
}"
#guard bad "proof fn(f,g: Nat -> Nat) { requires h: f == g ensures f == g show f == g by ext(h) }"

private def closed (c : Context) (p : CoreProofTerm) :=
  (Check.checkClosed c p).toOption == some .none

#guard Prelude.entries.length == 61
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
#guard rejectRef "Seq.length_set" [.prop] "type argument must be a Set"
#guard rejectRef "Seq.length_set" [.tvar "T"] "ill-formed type or non-Set argument"
#guard rejectRef "Nat.le_refl" [] "definitional equality failed"

private def one := Term.mk (.lit 1) (.val .nat) []
private def test := eqn zero one
private def refute := prove (neg test) .byDecide
private def pos := Rule.ifPos (truth true) zero one
private def negRule := Rule.ifNeg test zero one
private def branch (p result : Term) := eqn (.prim "if" (.val .nat) [p,zero,one]) result
private def rejected (p : Term) (r : Rule) (ps : List CoreProofTerm) :=
  (Check.checkClosed {} (prove p r ps)).toOption.isNone
#guard closed {} (prove (branch (truth true) zero) pos [trivial])
#guard closed {} (prove (branch test one) negRule [refute])
#guard rejected (branch (truth true) one) pos [trivial]
#guard rejected (branch test zero) negRule [refute]
#guard rejected (branch (truth true) zero) pos [refute]
#guard rejected (branch test one) negRule [trivial]
#guard rejected (branch (truth true) zero) pos []
#guard rejected (branch test one) negRule [refute,refute]
#guard rejected (branch test one) negRule [prove (neg test) .byAutoPlaceholder]
#guard rejected (branch (truth true) zero) (.ifPos (truth true) zero test) [trivial]
#guard rejected (branch test one) (.ifNeg test test one) [refute]
#guard rejected (branch existsNat zero) (.ifPos existsNat zero one)
  [prove existsNat (.exIntro zero) [trivial]]
private def predNat (b : Bool) := Term.mk (.lam .nat) (.val (.arrow .nat .prop)) [truth b]
#guard closed {} (prove (eqn (.prim "if" (predNat true).kind [test,predNat true,predNat false])
  (predNat false)) (.ifNeg test (predNat true) (predNat false)) [refute])

end LambekLang.PSTT.CoreTests
