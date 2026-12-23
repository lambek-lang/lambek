import LambekLang.PSTT.ToKexp
import LambekLang.PSTT.Discharger
import LambekLang.Parser

namespace LambekLang.PSTT.Tests
open ToKexp LambekKernel LambekKernel.Kexp LambekStd

private def checked (s : String) (enums : List EnumSig := []) (bits := 64) : Res CheckedModule := do
  checkModule (← parse ("package Sample\n" ++ s)) enums bits

private def forest := "## def ValidForest(xs: Sequence[U32]): Proposition :=
##   forall (i: Nat) i < xs.len -> xs[i].toNat < xs.len
## theorem forest_step(xs: Sequence[U32], cur: U64)
##   requires hv: ValidForest(xs)
##   requires hcur: cur.toNat < xs.len
##   ensures xs[cur.toNat].toNat < xs.len
## {
##   show xs[cur.toNat].toNat < xs.len by hv(cur.toNat, hcur)
## }"

private def induction := "## theorem natInd(n: Nat, y: Nat) ensures n == n && y == y
## {
##   induction n generalizing y {
##     case 0 => split { show 0 == 0 by reflexivity } { show y == y by reflexivity }
##     case succ(k, ih) =>
##       have fact: k == k && y == y by ih(y)
##       split { show succ(k) == succ(k) by reflexivity } { show y == y by fact.right }
##   }
## }
## theorem listInd[T](xs: Sequence[T], y: Nat) ensures xs == xs && y == y
## {
##   induction xs generalizing y {
##     case nil => split { show nil == nil by reflexivity } { show y == y by reflexivity }
##     case cons(a, tl, ih) =>
##       have fact: tl == tl && y == y by ih(y)
##       split { show cons(a, tl) == cons(a, tl) by reflexivity } { show y == y by fact.right }
##   }
## }"

private def calcSteps := "## def ident[T: Inhabited](x: T): T := x
## theorem same[T: Inhabited](x: T) ensures ident(x) == x { show ident(x) == x by unfold ident }
## theorem useSame(x: Nat) ensures ident(x) == x { show ident(x) == x by same(x) }
## theorem calcTest(a: Nat, b: Nat, c: Nat)
##   requires h1: a == b
##   requires h2: c == b
##   ensures ident(a) == c
## {
##   have back: b == c by symmetry(h2)
##   have both: a == c by rewrite [h1, <- h2]
##   chain { ident(a) == a by unfold ident; == b by h1; == c by back }
## }
## theorem chainOrder(a: Nat, b: Nat, c: Nat)
##   requires h: a <= b
##   requires k: b < c
##   ensures a < c
## {
##   chain { a == a by reflexivity; <= b by h; < c by k; == c by reflexivity }
## }
## theorem impl(P: Proposition, Q: Proposition, R: Proposition)
##   requires h: P <-> Q
##   requires k: Q -> R
##   ensures P -> R
## {
##   chain { P <-> Q by h; -> R by k }
## }
## theorem equiv(P: Proposition, Q: Proposition, R: Proposition)
##   requires h: P <-> Q
##   requires k: Q <-> R
##   ensures P <-> R
## {
##   chain { P <-> Q by h; <-> R by k }
## }"

private def higher := "## def HProp: LargeType := WorldPerm -> Proposition
## def sep(p: HProp, q: HProp): HProp := (w) => p(w) && q(w)
## def Same(p: HProp, q: HProp): LargeProposition := p == q
## theorem self(p: HProp) ensures Same(p, p) { show p == p by reflexivity }
## theorem logical(p: HProp, q: HProp)
##   ensures Same(sep(p, q), sep(p, q))
## {
##   show Same(sep(p, q), sep(p, q)) by self(sep(p, q))
## }
## theorem big()
##   ensures forall (P: Proposition) P -> P
## {
##   assume Q: Proposition; assume h: Q; show Q by h
## }"

private def logic := "## theorem obtainTest(P: Nat -> Proposition)
##   requires h: exists (x: Nat) P(x) && false
##   ensures true
## {
##   obtain y, hp from h; show true by hp.right
## }
## theorem orTest(P: Proposition)
##   requires h: P || P
##   ensures P
## {
##   match h { case Left(a) => show P by a; case Right(b) => show P by b }
## }
## theorem conj(P: Proposition, Q: Proposition)
##   requires h: P && Q; ensures P { show P by h.left
## }
## theorem iffSelf(P: Proposition)
##   ensures P <-> P
## {
##   split { assume h: P; show P by h } { assume k: P; show P by k }
## }
## theorem both(P: Proposition, Q: Proposition)
##   requires h: P <-> Q; requires l: P; requires r: Q; ensures P && Q
## {
##   split { show P by rewrite [h] } { show Q by rewrite [<- h] }
## }
## theorem byCases(n: Nat)
##   ensures n == n
## {
##   if h: n == 0 { show n == n by reflexivity } else { show n == n by reflexivity }
## }
## theorem arithmetic() ensures 1 + 1 == 2 { show 1 + 1 == 2 by decide }
## theorem modular() ensures U8(255) + 1 == U8(0) { show U8(255) + 1 == U8(0) by decide }
## theorem decision()
##   ensures (0 < 1 && !(2 <= 1)) || false
## {
##   show (0 < 1 && !(2 <= 1)) || false by decide
## }"

private def matchesSrc := "## inductive Color { Red, Blue(Nat) }
## theorem multi(b: Bool, x: Option[Nat])
##   ensures b == b
## {
##   match b, x {
##     case true, None => show true == true by reflexivity
##     case true, Some(y) => show true == true by reflexivity
##     case false, None => show false == false by reflexivity
##     case false, Some(y) => show false == false by reflexivity
##   }
## }
## theorem cases(xs: Sequence[Nat])
##   ensures xs == xs
## {
##   match xs {
##     case nil => show nil == nil by reflexivity
##     case cons(a, tl) => show cons(a, tl) == cons(a, tl) by reflexivity
##   }
## }
## theorem color(x: Color)
##   ensures x == x
## {
##   match x {
##     case Red => show Red == Red by reflexivity
##     case Blue(i) => show Blue(i) == Blue(i) by reflexivity
##   }
## }
## def sum_nat(xs: Sequence[Nat]): Nat :=
##   match xs {
##     case nil => 0
##     case cons(h, t) => h + sum_nat(t)
##   }
## theorem sum_nil() ensures sum_nat(nil) == 0 { show sum_nat(nil) == 0 by reflexivity }"

private def functions := "## def read[T](xs: Sequence[T]): Option[T] := xs.get?(0)
## def edit(xs: Sequence[U64]): Sequence[U64] := append(xs.take(2), xs.drop(2)).set(0, U64(1))
## def flag(xs: Sequence[Bool]): Bool := xs[1] && !xs[2]
## def words(x: U16, y: U16): U16 := (x << y) % (x / (y >> x))
## def size(x: Usize): Nat := x.toNat
## def first(x: Nat * Proposition): Nat := fst(x)
## def second(x: Nat * Proposition): Proposition := snd(x)
## def mk(x: Nat, y: Proposition): Nat * Proposition := pair(x, y)
## def signedVal(x: I8, y: I16, z: I32, w: I64): Int := Int(x) + Int(y) + Int(z) + Int(w)
## def intOps(x: Int, y: Int): Int := ((x << y) % y) >> x
## def signedOps(x: I32, y: I32): I32 := (x / y) + ((x % y) >> x)
## def condition(x: U64, y: U64): U64 := if x <= y && x != y then x else y"

private def comparisons := "## theorem unsignedOrder(a: U32, b: U32, c: U32)
##   requires h: a < b; requires k: b <= c; ensures a < c
## {
##   chain { a < b by h; <= c by k }
## }
## theorem signedOrder(a: I32, b: I32, c: I32)
##   requires h: a <= b; requires k: b < c; ensures a < c
## {
##   chain { a <= b by h; < c by k }
## }
## theorem intOrder(a: Int, b: Int, c: Int)
##   requires h: a < b; requires k: b < c; ensures a < c
## {
##   chain { a < b by h; < c by k }
## }
## theorem compound(x: Sequence[Option[Nat * Unit]], y: Sequence[Option[Nat * Unit]])
##   ensures true
## {
##   if h: x == y { show true by decide } else { show true by decide }
## }
## theorem implications(a: Int, b: Int)
##   ensures true
## {
##   if h: (a == b -> a <= b) <-> b >= a { show true by decide } else { show true by decide }
## }"

private def extP := "## theorem extP(P: Proposition, Q: Proposition)
##   requires h: P <-> Q; ensures P == Q { show P == Q by extensionality(h)
## }
## theorem uses(P: Proposition)
##   requires h: P <-> P; ensures P == P { show P == P by extP(P, P, h)
## }"

private def extF := "## theorem extF(f: Nat -> Nat) ensures f == f { show f == f by extensionality }
## theorem extG(f: Nat -> Nat, g: Nat -> Nat)
##   requires h: forall (x: Nat) f(x) == g(x); ensures f == g { show f == g by extensionality(h)
## }"

private def theoremOf (n : String) (p : Term) (pf : CoreProofTerm) : CheckedProof :=
  ⟨⟨true, n, []⟩, [], [], [p], p, pf, .none, false, none, []⟩

private def preludeProofs := Prelude.entries.map fun d =>
  let ts := d.typeParams.map fun _ => Ty.u32
  let p := d.statement.inst (d.typeParams.zip ts) []
  theoremOf ("test_" ++ d.name) p (prove p (.preludeRef d.name ts))

private def core : List CheckedProof := Id.run do
  let z := Term.mk (.lit 0) (.val .nat) []
  let o := Term.mk (.lit 1) (.val .nat) []
  let yes := truth true
  let trivial := prove yes .trueIntro
  let test := eqn z o
  let branch := fun q v => eqn (.prim "if" (.val .nat) [q, z, o]) v
  let pos := branch yes z
  let bad := branch test o
  let existsN := quant false .nat (eqn (.mk (.bound 0) (.val .nat) []) z)
  let refl := prove (eqn z z) .eqRefl
  let idN := Term.mk (.lam .nat) (.val (.arrow .nat .nat)) [.mk (.bound 0) (.val .nat) []]
  let app := Term.prim "app" (.val .nat) [idN, z]
  let disj := form "||" yes yes
  return [theoremOf "pos" pos (prove pos (.ifPos yes z o) [trivial]),
    theoremOf "neg" bad (prove bad (.ifNeg test z o) [prove (neg test) .byDecide]),
    theoremOf "existsN" existsN (prove existsN (.exIntro z) [refl]),
    theoremOf "leftOr" disj (prove disj .orInl [trivial]),
    theoremOf "rightOr" disj (prove disj .orInr [trivial]),
    theoremOf "congr" (eqn app app) (prove (eqn app app) (.congrArg idN) [refl])]

def sample : PolicyFloor → Res CheckedModule
  | .none => do
    let m ← checked (String.intercalate "\n"
      [forest, induction, calcSteps, higher, logic, matchesSrc, functions, comparisons])
    return { m with proofs := m.proofs ++ preludeProofs ++ core }
  | .propext => checked extP
  | .constructive => checked extF
  | .std => throw "external proofs are not closed"

def standalone (base : ByteArray) (floor : PolicyFloor) : Res ByteArray := do
  let (bytes, actual) ← emitStandalone base (← sample floor)
  unless actual == floor do throw "unexpected policy"
  return bytes

private def passes (m : Res CheckedModule) (expected := PolicyFloor.none) : Bool := Id.run do
  let .ok (b, floor) := m >>= emitDelta | return false
  let src := RoBytes.ofByteArray b
  let some layout := KexpParse.sections src | return false
  let (policy, axs, quot) := match expected with
    | .none => (policyNoAxioms, 0, 0)
    | .propext => (policyStrictPropext, 1, 0)
    | .constructive => (policyConstructive, 2, 1)
    | .std => (policyStdAxioms, 0, 0)
  let kinds := (List.range layout.nd.toNat).map fun i =>
    src.readU32LE (layout.decls + (i * declRecSize).toUInt64)
  return floor == expected && (parseKexp src).isSome &&
    src.readU32LE 8 == policy && kinds.count DeclKind.ax == axs && kinds.count DeclKind.quot == quot

#guard passes (checked forest)
#guard passes (checked induction)
#guard passes (checked calcSteps)
#guard passes (checked higher)
#guard passes (checked logic)
#guard passes (checked matchesSrc)
#guard passes (checked functions)
#guard passes (checked functions [] 32)
#guard passes (checked comparisons)
#guard passes (.ok { proofs := core })
#guard preludeProofs.length == 81
#guard ["Nat.bsearch_mid", "Nat.div_le_self", "Seq.index_set_eq_u32", "UInt64.add_toNat_eq",
  "perm_append_comm", "length_respects"].all fun n =>
  preludeProofs.any (·.header.name == "test_" ++ n)
#guard passes (.ok { proofs := preludeProofs })
#guard passes (sample .propext) .propext
#guard passes (sample .constructive) .constructive

private def rejected (src : String) : Bool := Id.run do
  let .ok m := checked src | return false
  return (emitDelta m).toOption.isNone

#guard rejected "## theorem pending() ensures false { show false by auto }"
#guard rejected r#"## theorem foreign() ensures true { extern lean "Foreign.thm" }"#
#guard rejected r#"## theorem hol() ensures true { extern isabelle "HOL.id" }"#

private def invalid (src : String) : Bool := Id.run do
  let .ok m := parse ("package p\n" ++ src) | return false
  return (checkModule m >>= emitDelta).toOption.isNone

#guard invalid "## def Bad: Type := Sequence[Proposition]"
#guard invalid "## def Small(): Proposition := forall (P: Proposition) P"
#guard invalid "## theorem bad() ensures false { show false by decide }"
#guard invalid "## theorem bad(P: Proposition) ensures P || !P { show P || !P by LEM(P) }"

private def forged (r : Rule) : Bool :=
  let p := truth true
  (emitDelta { proofs := [theoremOf "forged" p (prove p r)] }).toOption.isNone

#guard forged .byAutoPlaceholder
#guard forged (.externRef .lean "Foreign.thm")
#guard forged (.lemmaRef "forged" [])
#guard forged (.preludeRef "bogus" [])
#guard forged .eqRefl
#guard (emitDelta { wordBits := 16 }).toOption.isNone
#guard (emitDelta { aliases := [⟨⟨true, "Bad", []⟩, false, .seq .prop⟩] }).toOption.isNone
#guard (standalone .empty .propext).toOption.isNone
#guard (standalone (LambekKexp.KexpBuilder.init.finish policyNoAxioms) .constructive).toOption.any
  fun b => (RoBytes.ofByteArray b).readU32LE 8 == policyConstructive

-- Test closing an `extern lean` proof via `emitStandaloneWithImports`.
private def importTest : Bool := Id.run do
  let .ok impMod := checked "## theorem ext_id(n: Nat) ensures n == n { show n == n by reflexivity }" | return false
  let .ok (impBytes, _) := emitDelta impMod | return false
  let .ok extMod := checked r#"## theorem closed_by_import(n: Nat)
##   ensures n == n
## {
##   extern lean "PSTT.Sample.ext_id"
## }"# | return false
  let emptyBase := LambekKexp.KexpBuilder.init.finish policyNoAxioms
  match emitStandaloneWithImports emptyBase [impBytes] extMod with
  | .ok (bytes, fl) => fl == .std && (parseKexp (RoBytes.ofByteArray bytes)).isSome
  | .error _ => false

#guard importTest

private def verify (path : System.FilePath) (policy : String) (accept : Bool) : IO Unit := do
  for backend in ["native", "llvm"] do
    let exe := s!".lake/build/bin/lambek-kernel-olean-{backend}"
    let result ← IO.Process.output { cmd := exe, args := #["--kexp", path.toString, "--policy", policy] }
    unless result.exitCode == (if accept then 0 else 1) do
      throw (IO.userError s!"{exe} {path} {policy} exited {result.exitCode} {result.stderr}")

/-- Run from the repository root after building both frozen kernels and mf-init-base.
The CLI checks header equality first. Also test the same payload with a
matching lower header, to exercise the declaration policy in EnvCheck. -/
def runFrozen : IO Unit := IO.FS.withTempDir fun dir => do
  let base ← IO.FS.readBinFile "build/mf-init-base.kexp"
  let policies := [("none", PolicyFloor.none, policyNoAxioms),
    ("propext", .propext, policyStrictPropext), ("constructive", .constructive, policyConstructive)]
  for (label, floor, flag) in policies do
    let bytes ← IO.ofExcept (standalone base floor)
    unless (RoBytes.ofByteArray bytes).readU32LE 8 == flag do throw (IO.userError "wrong header")
    let path := dir / (label ++ ".kexp")
    IO.FS.writeBinFile path bytes
    verify path label true
    for (lower, _, code) in policies.takeWhile (fun (_, f, _) => f != floor) do
      verify path lower false
      let copy := dir / (label ++ "-" ++ lower ++ ".kexp")
      IO.FS.writeBinFile copy (bytes.set! Header.policyFlags code.toUInt8)
      verify copy lower false
    IO.println s!"{label} passed both frozen kernels ({bytes.size} bytes)"
  -- Also verify `--import-kexp` closing an `extern lean` proof in BOTH frozen kernels!
  let impMod ← IO.ofExcept (checked "## theorem ext_id(n: Nat) ensures n == n { show n == n by reflexivity }")
  let (impBytes, _) ← IO.ofExcept (emitDelta impMod)
  let extMod ← IO.ofExcept (checked r#"## theorem closed_by_import(n: Nat)
##   ensures n == n
## {
##   extern lean "PSTT.Sample.ext_id"
## }"#)
  let (closedBytes, fl) ← IO.ofExcept (emitStandaloneWithImports base [impBytes] extMod)
  unless fl == .std do throw (IO.userError "expected std policy for imported external proof")
  let impPath := dir / "imported.kexp"
  IO.FS.writeBinFile impPath closedBytes
  verify impPath "std" true
  IO.println s!"import-kexp (std) passed both frozen kernels ({closedBytes.size} bytes)"

end LambekLang.PSTT.Tests
