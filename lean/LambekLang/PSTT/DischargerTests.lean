import LambekLang.PSTT.Discharger
import LambekLang.Parser

namespace LambekLang.PSTT.DischargerTests

private def closed (c : Context) (p : Term) (h : CoreProofTerm) : Bool :=
  h.goal == .proves p && (Check.checkClosed c h).toOption == some .none

private def checkVC (vc : LambekProof.ArithVC) : Bool :=
  match dischargeArithVC vc with
  | .ok h => closed {} (Discharger.arithGoal vc) h
  | .error _ => false

open LambekProof.ForestChaseVC
#guard checkVC parentOfVC
#guard checkVC stepVC
#guard checkVC preserveVC

private def checked (src : String) : Res CheckedModule := do
  checkModule (← parse ("package p\n" ++ src))

private def run (src : String) : Bool := Id.run do
  let .ok m := checked src | return false
  let .ok out := dischargeModule m | return false
  if m.proofs.isEmpty || m.proofs.length != out.proofs.length then return false
  let mut prev := { out with proofs := [] }
  for d in out.proofs, initial in m.proofs do
    let ctx : Context := { globals := prev, tvars := d.header.typeParams.map Prod.fst }
    if d.pending || d.floor != .none || !closed ctx initial.statement d.term then return false
    prev := { prev with proofs := prev.proofs ++ [d] }
  return true

private def exampleSrc (args p : String) :=
  "proof test(" ++ args ++ ") { ensures " ++ p ++ " show " ++ p ++ " by auto }"

private def ok (args p : String) := run (exampleSrc args p)

private def bad (args p : String) : Bool := Id.run do
  let .ok m := checked (exampleSrc args p) | return false
  let [d] := m.proofs | return false
  if !d.pending || (Check.checkClosed {} d.term).toOption.isSome then return false
  let .error e := dischargeModule m | return false
  return e == "auto could not derive the goal"

#guard ok "" "true"
#guard ok "P: Prop" "P -> P"
#guard ok "P,Q: Prop" "P && Q -> Q && P"
#guard ok "P,Q: Prop" "(P && Q) <-> (Q && P)"
#guard ok "P,Q: Prop" "(P -> Q) && P -> Q"
#guard ok "P,Q,R: Prop" "(P && Q -> R) -> P -> Q -> R"
#guard ok "P,Q,R: Prop" "(P || Q -> R) -> Q -> R"
#guard ok "P,Q: Prop" "(P <-> Q) && Q -> P"
#guard ok "P,Q: Prop" "P || Q -> Q || P"
#guard ok "P,Q: Prop" "P && !P -> Q"
#guard ok "Q: Prop" "false -> Q"
#guard ok "i,j: Nat" "i == j || i != j"
#guard ok "a,b: Nat" "a < b && b <= a -> false"
#guard ok "a: Nat" "a < a -> false"
#guard ok "a: Nat" "a < 0 -> false"

private def abc := "a,b,c: Nat"
#guard ok abc "a < b && b <= c -> a < c"
#guard ok abc "a <= b && b < c -> a < c"
#guard ok abc "a <= b && b <= c -> a <= c"
#guard ok abc "a < b && b < c -> a < c"
#guard ok abc "a == b && c == b -> c == a"
#guard ok abc "a == b && b < c -> a < c"
#guard ok abc "a <= b && b <= a -> a == b"
#guard ok abc "a < b -> a <= b"
#guard ok abc "a == b -> a <= b"
#guard ok "i: Nat" "i < 16 -> i < 32"
#guard ok "i: U64" "((i + 1) >> 1).toNat == (i + 1).toNat / 2"
#guard ok "P: Nat -> Prop, a,b: Nat" "a == b && P(a) -> P(b)"
#guard ok "a,b,c,d,e: Nat" "a <= b && b == c && c < d && d <= e -> a < e"
#guard ok "a,b,c: U64" "a < b && b <= c -> a < c"
#guard ok "a,b,c: U32" "a <= b && b < c -> a < c"
#guard ok abc "a < b -> a + c < b + c"
#guard ok abc "a <= b -> c + a <= c + b"
#guard ok "a,b,c,d: Nat" "a <= c && b < d -> a + b < c + d"
#guard ok "a,b,c,d: Nat" "a <= c && b <= d -> a + b <= c + d"
#guard ok abc "a <= a && 0 <= a"
#guard ok "j,n: Nat" "j < n -> j + 1 <= n"
#guard ok "i,n: Nat" "i < n -> i / 2 < n"
#guard ok "i,k: Nat" "i / k <= i"
#guard ok "i,k: Nat" "i % k <= i"
#guard ok "i,k: Nat" "0 < k -> i % k < k"
#guard ok "i: Nat" "0 < i -> i / 2 < i"
#guard ok "i,n: Nat" "i < n -> (if i < 16 then i else i / 2) < n"
#guard ok "i,n: Nat" "i < 16 && i < n -> (if i < 16 then i else i / 2) < n"
#guard ok "lo,hi: Nat" "lo < hi -> lo + (hi - lo) / 2 < hi"

#guard ok "i: U64" "U32(i >> 1).toNat <= i.toNat"
#guard ok "i: U64" "(i >> 1).toNat == i.toNat / 2"
#guard ok "i: U64" "(i >> U64(1)).toNat == i.toNat / 2"
#guard ok "i: U64" "(if i < 16 then U32(i) else U32(i >> 1)).toNat <= i.toNat"
#guard ok "i: U32" "(i >> 1).toNat <= i.toNat"
#guard ok "i: U32" "U64(i).toNat == i.toNat"
#guard ok "i: U64" "i.toNat < 4294967296 -> U32(i).toNat == i.toNat"
#guard ok "i: U32" "i.toNat < 4294967296"
#guard ok "i: U64" "i.toNat < 18446744073709551616"
#guard ok "i: Nat" "U32(i).toNat <= i"
#guard ok "i: Nat" "U64(i).toNat <= i"
#guard ok "i: Nat" "i < 4294967296 -> U32(i).toNat == i"
#guard ok "i: Nat" "i < 18446744073709551616 -> U64(i).toNat == i"
#guard ok "i,k: U64" "(i / k).toNat <= i.toNat"
#guard ok "i,k: U32" "(i / k).toNat <= i.toNat"

private def valid := "spec prop ValidForest(xs: Seq[U32]): Prop :=
    forall i: Nat, i < xs.len -> xs[i].toNat < xs.len
"
#guard run (valid ++ "proof step(xs: Seq[U32], cur: U64) {
    requires ValidForest(xs) && cur.toNat < xs.len
    ensures xs[cur.toNat].toNat < xs.len
    show xs[cur.toNat].toNat < xs.len by auto
}")
#guard run (valid ++ "proof fill_forest(xs: Seq[U32], j: Nat, v: U32) {
    requires ValidForest(xs)
    requires j < xs.len
    requires v.toNat < xs.len
    ensures ValidForest(xs.set(j,v))
    show ValidForest(xs.set(j,v)) by auto
}")

#guard ok "f: Nat -> Nat, a,b: Nat" "a == b -> f(a) == f(b)"
#guard ok "xs: Seq[Nat], i,v: Nat" "i < xs.len -> xs.set(i,v)[i] == v"
#guard ok "xs: Seq[Nat], i,j,v: Nat" "i != j -> xs.set(i,v)[j] == xs[j]"
#guard ok "xs: Seq[U64], i: Nat, v: U64" "i < xs.len -> xs.set(i,v)[i] == v"
#guard ok "xs: Seq[U64], i,j: Nat, v: U64" "j != i -> xs.set(i,v)[j] == xs[j]"
#guard ok "xs: Seq[U32], i: Nat, v: U32" "xs.set(i,v).len == xs.len"
#guard ok "xs,ys: Seq[Nat]" "append(xs,ys).len == xs.len + ys.len"
#guard ok "xs: Seq[Nat]" "xs == append(nil,xs)"
#guard ok "xs: Seq[Nat]" "append(xs,nil) == xs"
#guard ok "xs,ys,zs: Seq[Nat]" "append(append(xs,ys),zs) == append(xs,append(ys,zs))"
#guard run "proof read[T](xs: Seq[T], i: Nat, v: T) {
    requires i < xs.len
    ensures xs.set(i,v).get?(i) == Some(v)
    show xs.set(i,v).get?(i) == Some(v) by auto
}"
#guard run "proof other[T](xs: Seq[T], i,j: Nat, v: T) {
    requires i != j
    ensures xs.set(i,v).get?(j) == xs.get?(j)
    show xs.set(i,v).get?(j) == xs.get?(j) by auto
}"

#guard run "proof bound(i,n: Nat) {
    requires h: i < n
    ensures i + 1 <= n
    assert 0 <= i
    show i + 1 <= n by auto
}
proof reuse(i,n: Nat) {
    requires h: i < n
    ensures i + 1 <= n
    show i + 1 <= n by bound(i,n,h)
}"
#guard run "proof step(n: Nat) { ensures 0 <= n
    induction n {
        case 0 => show 0 <= 0 by auto
        case succ(k, ih) => show 0 <= succ(k) by auto
    }
}"
#guard bad "i,n: Nat" "i < n -> (i << 1) < n"
#guard bad "i: U64" "U32(i << 1).toNat <= i.toNat"
#guard bad "lo,hi: Nat" "lo <= hi -> lo + (hi - lo) / 2 < hi"
#guard bad "a,b: Nat" "a <= b -> b <= a"
#guard bad "P,Q: Prop" "P || Q -> P"
#guard bad "P: Prop" "P || !P"
#guard bad "xs: Seq[Nat], i,v: Nat" "xs.set(i,v)[i] == v"
#guard bad "x: Nat" "U32(x).toNat == x"

-- Inspect the certificate too. A positive replay must include the actual
-- case split and branch reductions, and use only closed prelude references.
private def evidence (h : CoreProofTerm) : List String := Id.run do
  let .node _ r ps := h
  let mut names := match r with
    | .preludeRef n _ => [n]
    | .decIf _ => ["split"]
    | .ifPos .. => ["positive"]
    | .ifNeg .. => ["negative"]
    | .eqSubst .. => ["subst"]
    | _ => []
  for k in ps do names := names ++ evidence k
  return names

private def uses (src : String) (names : List String) : Bool := Id.run do
  let .ok m := checked src | return false
  let [d] := m.proofs | return false
  let .ok h := dischargeGoal { globals := m } d.statement | return false
  if !closed { globals := m } d.statement h then return false
  let used := evidence h
  for n in names do
    if !used.contains n then return false
  return true

#guard uses (exampleSrc "i,n: Nat" "i < n -> (if i < 16 then i else i / 2) < n")
  ["split","positive","negative","subst","Nat.div_lt_of_lt"]
#guard uses (valid ++ exampleSrc "xs: Seq[U32], j: Nat, v: U32"
  "ValidForest(xs) && j < xs.len && v.toNat < xs.len -> ValidForest(xs.set(j,v))")
  ["split","Seq.index_set_eq_u32","Seq.index_set_ne_u32","Seq.length_set"]
#guard uses (exampleSrc "lo,hi: Nat" "lo < hi -> lo + (hi - lo) / 2 < hi") ["Nat.bsearch_mid"]

-- The allRange binder shadows #v0 only in the body, even when its bound
-- is itself #v0. Check the translation against an independent statement.
#guard Id.run do
  let vc : LambekProof.ArithVC :=
    ⟨[.lt (.var 0) (.const 16)],.allRange 0 (.var 0) (.lt (.var 0) (.const 16))⟩
  let n := Term.var "n" .nat
  let i := Term.var "i" .nat
  let limit := Term.mk (.lit 16) (.val .nat) []
  let p := forallVar "n" .nat (form "->" (form "<" n limit)
    (forallVar "i" .nat (form "->" (form "<" i n) (form "<" i limit))))
  let .ok h := dischargeArithVC vc | return false
  return closed {} p h

#guard Id.run do
  let vc : LambekProof.ArithVC :=
    ⟨[.lt (.var 0) (.var 1)],.lt (.u32Trunc (.mul (.var 0) (.const 2))) (.var 1)⟩
  let p := Discharger.arithGoal vc
  if (Check.formula {} p).toOption.isNone then return false
  if (Check.checkClosed {} (prove p .byAutoPlaceholder)).toOption.isSome then return false
  let .error e := dischargeArithVC vc | return false
  return e == "auto could not derive the goal"

end LambekLang.PSTT.DischargerTests
