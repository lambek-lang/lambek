import LambekLang.PSTT.ToKexp
import LambekLang.PSTT.Discharger
import LambekLang.Parser

namespace LambekLang.PSTT.Quot.Tests
open ToKexp LambekKernel LambekKernel.Kexp LambekStd

def bag := "package bags
## pub quotient Multiset[T] {
##     base Sequence[T]
##     by Permutation[T]
##     equivalence perm_is_equiv
## }
"

def exactProof := "## proof roundtrip[T](xs: Sequence[T], ys: Sequence[T]) {
##     requires h: Multiset.mk(xs) == [ys]
##     ensures Permutation(xs, ys)
##     show Permutation(xs, ys) by Quotient.exact(h)
## }
"

def soundProof := "## proof sound[T](xs: Sequence[T], ys: Sequence[T]) {
##     requires h: Permutation(xs, ys)
##     ensures Multiset.mk(xs) == Multiset.mk(ys)
##     show [xs] == Multiset.mk(ys) by Quotient.sound(h)
## }
"

def operations := "## proof append_respects[T](xs: Sequence[T], xs2: Sequence[T], ys: Sequence[T], ys2: Sequence[T]) {
##     requires hx: Permutation(xs, xs2)
##     requires hy: Permutation(ys, ys2)
##     ensures Multiset.mk(append(xs, ys)) == Multiset.mk(append(xs2, ys2))
##     show Multiset.mk(append(xs, ys)) == Multiset.mk(append(xs2, ys2))
##         by extensionality(perm_append(xs, xs2, ys, ys2, hx, hy))
## }
## definition union[T](a: Multiset[T], b: Multiset[T]) -> Multiset[T] {
##     Quotient.lift(fn(xs, ys) => [append(xs, ys)], append_respects, a, b)
## }
"

def observers := "## definition size[T](a: Multiset[T]) -> Nat {
##     Quotient.lift(fn(xs) => xs.len, length_respects, a)
## }
## proposition nonempty[T](a: Multiset[T]) {
##     Quotient.lift(fn(xs) => xs.len == 0 -> false, nonempty_respects, a)
## }
"

def commutativity := "## proof union_comm[T](a: Multiset[T], b: Multiset[T]) {
##     ensures union(a, b) == union(b, a)
##     match a, b {
##         case [xs], [ys] =>
##             chain {
##                 union([xs], [ys]) == Multiset.mk(append(xs, ys)) by unfold union
##                 == Multiset.mk(append(ys, xs)) by extensionality(perm_append_comm(xs, ys))
##                 == union([ys], [xs]) by unfold union
##             }
##     }
## }
"

def induction := "## proof small[T](a: Multiset[T]) {
##     ensures size(a) == size(a)
##     match a { case [xs] => show size([xs]) == xs.len by unfold size }
## }
## proof predicate[T](xs: Sequence[T]) {
##     ensures nonempty([xs]) == (xs.len == 0 -> false)
##     show nonempty([xs]) == (xs.len == 0 -> false) by unfold nonempty
## }
## proof large[T](a: Multiset[T], f: Multiset[T] -> Nat -> Proposition) {
##     ensures f(a) == f(a)
##     match a { case [xs] => show f([xs]) == f([xs]) by reflexivity }
## }
## proof self[T](xs: Sequence[T]) {
##     ensures Multiset.mk(xs) == [xs]
##     show Multiset.mk(xs) == [xs] by reflexivity
## }
## proof direct[T](a: Multiset[T]) {
##     ensures a == a
##     show a == a by Quotient.induction(a, fn(xs) => self(xs))
## }
"

def sample := bag ++ operations ++ observers ++ commutativity ++ exactProof ++ soundProof ++ induction

def userRelation := "package eq
## proposition Same[T](x: T, y: T) { x == y }
## proof reflexive_law[T](x: T) { ensures Same(x, x); show x == x by reflexivity }
## proof reverse_law[T](x: T, y: T) { requires h: Same(x, y); ensures Same(y, x); show y == x by symmetry(h) }
## proof compose_law[T](x: T, y: T, z: T) {
##     requires h: Same(x, y); requires k: Same(y, z); ensures Same(x, z)
##     chain { x == y by h; == z by k }
## }
## quotient Box[T: Type] {
##     base T
##     by Same[T]
##     reflexive reflexive_law
##     symmetric reverse_law
##     transitive compose_law
## }
## definition identity[T](x: T) -> T { x }
## proof respects[T](x: T, y: T) {
##     requires h: Same(x, y); ensures identity(x) == identity(y); show x == y by h
## }
## definition unbox[T](a: Box[T]) -> T { Quotient.lift(identity, respects, a) }
## definition read[T]() -> Box[T] -> T { Quotient.lift(identity, respects) }
## proof beta[T](x: T) { ensures unbox([x]) == x; show unbox([x]) == x by unfold unbox }
"

-- Check the Type and LargeType lifts and both induction sorts with no logical
-- assumptions even when the main example also exports constructive proofs.
def pureSample := userRelation ++ "\n" ++ (bag.replace "package bags" "") ++ observers ++ induction

private def checkSrc (src : String) : Res CheckedModule := do
  checkModule (← LambekLang.parse src) >>= Discharger.dischargeModule

private def passes (src : String) (expected : PolicyFloor) (ax : Nat) : Bool := Id.run do
  let .ok m := checkSrc src | return false
  let .ok (b, floor) := emitDelta m | return false
  let ro := RoBytes.ofByteArray b
  let some sec := KexpParse.sections ro (verifyDigest := true) | return false
  let kinds := (List.range sec.nd.toNat).map fun i =>
    ro.readU32LE (sec.decls + (i * declRecSize).toUInt64)
  let code := match expected with
    | .none => policyNoAxioms
    | .propext => policyStrictPropext
    | .constructive => policyConstructive
    | .std => policyStdAxioms
  return floor == expected && ro.readU32LE 8 == code && kinds.count DeclKind.quot == 1 &&
    kinds.count DeclKind.ax == ax && (parseKexp ro).isSome

private def policies : Bool := Id.run do
  let .ok s := checkSrc sample | return false
  for (n, f) in [("size", PolicyFloor.none), ("nonempty", .none), ("union", .constructive)] do
    unless (s.specs.find? (·.header.name == n)).any (·.floor == f) do return false
  for (n, f) in [("small", PolicyFloor.none), ("large", .none), ("direct", .none),
      ("append_respects", .constructive), ("union_comm", .constructive),
      ("roundtrip", .propext), ("sound", .constructive)] do
    unless (s.proofs.find? (·.header.name == n)).any (·.floor == f) do return false
  return true

#guard passes pureSample .none 0
#guard passes (bag ++ exactProof) .propext 1
#guard passes (bag ++ soundProof) .constructive 1
#guard passes sample .constructive 2
#guard policies

-- Require parser success before testing rejection in the unified pSTT checker.
def rejected (src : String) : Bool := Id.run do
  let .ok m := LambekLang.parse src | return false
  return (checkModule m >>= Discharger.dischargeModule >>= emitDelta).toOption.isNone

def badCarrier := "package p
## quotient Bad { base Proposition; by Eq; equivalence eq_is_equiv }"

def badRelation := "package p
## large proposition R(x: Nat, y: Nat) { forall (P: Proposition) P }
## quotient Bad { base Nat; by R; equivalence eq_is_equiv }"

private def largeEq := userRelation.replace "## proposition Same" "## large proposition Same"

def noRespect := bag ++ "## definition bad[T](a: Multiset[T]) -> Nat { Quotient.lift(fn(x) => x.len, a) }"
def wrongRespect := bag ++ "## definition bad[T](a: Multiset[T]) -> Nat { Quotient.lift(fn(xs) => 0, length_respects, a) }"
def nonRespecting := bag ++ "## proof leak_respects[T](xs: Sequence[T], ys: Sequence[T]) {
##   requires h: xs == ys; ensures xs == ys; show xs == ys by h
## }
## definition leak[T](a: Multiset[T]) -> Sequence[T] { Quotient.lift(fn(xs) => xs, leak_respects, a) }"
def badInd := bag ++ "## definition bad[T](a: Multiset[T]) -> Sequence[T] { Quotient.induction(a, fn(xs) => xs) }"

#guard rejected badCarrier
#guard rejected badRelation
#guard rejected largeEq
#guard rejected noRespect
#guard rejected wrongRespect
#guard rejected badInd
#guard rejected "package p
## quotient Bad[T: LargeType] { base Sequence[T]; by Permutation; equivalence perm_is_equiv }"
#guard rejected "package p
## quotient Bad { base Sequence[Proposition]; by Permutation; equivalence perm_is_equiv }"
#guard rejected nonRespecting
#guard rejected "package p
## quotient Bad[T] { base Sequence[T]; by Permutation; equivalence eq_is_equiv }"
#guard rejected "package p
## quotient Bad[T] { base Sequence[T]; by Permutation[Nat]; equivalence perm_is_equiv }"
#guard rejected (userRelation.replace "transitive compose_law" "transitive reverse_law")
#guard rejected (bag ++ "## definition leak[T](a: Multiset[T]) -> Sequence[T] { Quotient.lift(fn(xs) => xs, length_respects, a) }")
#guard rejected (bag ++ "## proposition bad[T](a: Multiset[T]) { Quotient.lift(fn(xs) => forall (P: Proposition) P, nonempty_respects, a) }")
#guard rejected (bag ++ "## definition bad(a: Multiset[Proposition]) -> Nat { 0 }")
#guard rejected (bag ++ "## proof bad[T](x: Sequence[T]) { ensures [x] == [x]; show [x] == [x] by reflexivity }")
#guard rejected (bag ++ "## proof bad[T](x: Sequence[T], y: Sequence[T]) {
##   requires h: Permutation(x, x); ensures Multiset.mk(x) == [y]
##   show Multiset.mk(x) == [y] by extensionality(h) }")
#guard rejected (bag ++ exactProof.replace "Permutation(xs, ys)" "Permutation(ys, xs)")
#guard rejected (bag ++ operations ++ commutativity.replace "comm(xs, ys)" "comm(ys, xs)")
#guard rejected (bag ++ operations ++ commutativity.replace "case [xs], [ys]" "case [xs]")
#guard rejected (bag ++ operations.replace "append_respects, a, b" "length_respects, a, b")

private def verify (path : System.FilePath) (label policy : String) (accept : Bool) : IO Unit := do
  for backend in ["native", "llvm"] do
    let exe := s!".lake/build/bin/lambek-kernel-olean-{backend}"
    let r ← IO.Process.output { cmd := exe, args := #["--kexp", path.toString, "--policy", policy] }
    IO.println s!"{backend} {label} --policy {policy} rc={r.exitCode}"
    unless r.exitCode == (if accept then 0 else 1) do
      throw (IO.userError s!"unexpected kernel result {r.stdout} {r.stderr}")

/-- Exercise the CLI header check and the independent declaration policy via unified ToKexp. -/
def runFrozen : IO Unit := IO.FS.withTempDir fun dir => do
  for src in [badCarrier, badRelation, noRespect, wrongRespect, nonRespecting, badInd] do
    unless rejected src do throw (IO.userError "negative case escaped the checker")
  let base ← IO.FS.readBinFile "build/mf-init-base.kexp"
  for (src, policy, expected) in [(sample, "constructive", PolicyFloor.constructive),
      (bag ++ exactProof, "propext", .propext), (pureSample, "none", .none)] do
    let checked ← IO.ofExcept (checkSrc src)
    let (b, floor) ← IO.ofExcept (emitStandalone base checked)
    unless floor == expected do throw (IO.userError "unexpected policy floor")
    let path := dir / (policy ++ ".kexp")
    IO.FS.writeBinFile path b
    IO.println s!"{policy} {b.size} bytes"
    verify path policy policy true
    if floor == .constructive then
      for (lower, code) in [("propext", policyStrictPropext), ("none", policyNoAxioms)] do
        verify path policy lower false
        let forged := dir / ("forged-" ++ lower ++ ".kexp")
        IO.FS.writeBinFile forged (b.set! Header.policyFlags code.toUInt8)
        verify forged ("forged-" ++ lower) lower false

end LambekLang.PSTT.Quot.Tests
