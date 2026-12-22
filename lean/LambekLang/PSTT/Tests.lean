import LambekLang.PSTT.ToKexp
import LambekLang.PSTT.ProofElab
import LambekLang.Parser

namespace LambekLang.PSTT.Tests
open ToKexp LambekKernel LambekKernel.Kexp LambekStd

private def checked (s : String) (enums : List EnumSig := []) (bits := 64) : Res CheckedModule := do
  checkModule (← parse ("package Sample\n" ++ s)) enums bits

private def forest := "spec prop ValidForest(xs: Seq[U32]): Prop :=
  forall i: Nat, i < xs.len -> xs[i].toNat < xs.len
proof forest_step(xs: Seq[U32], cur: U64) {
  requires hv: ValidForest(xs)
  requires hcur: cur.toNat < xs.len
  ensures xs[cur.toNat].toNat < xs.len
  show xs[cur.toNat].toNat < xs.len by hv(cur.toNat,hcur)
}"

private def induction := "proof natInd(n,y: Nat) { ensures n == n && y == y
  induction n generalizing y {
    case 0 => split { show 0 == 0 by refl } { show y == y by refl }
    case succ(k,ih) =>
      have fact: k == k && y == y by ih(y)
      split { show succ(k) == succ(k) by refl } { show y == y by fact.right } } }
proof listInd[T](xs: Seq[T], y: Nat) { ensures xs == xs && y == y
  induction xs generalizing y {
    case nil => split { show nil == nil by refl } { show y == y by refl }
    case cons(a,tl,ih) =>
      have fact: tl == tl && y == y by ih(y)
      split { show cons(a,tl) == cons(a,tl) by refl } { show y == y by fact.right } } }"

private def calcSteps := "spec func ident[T: Inhabited](x:T): T := x
proof same[T: Inhabited](x:T) { ensures ident(x) == x show ident(x) == x by unfold ident }
proof useSame(x:Nat) { ensures ident(x) == x show ident(x) == x by same(x) }
proof calcTest(a,b,c: Nat) { requires h1: a == b requires h2: c == b ensures ident(a) == c
  have back: b == c by symm(h2)
  have both: a == c by rw [h1, <- h2]
  calc { ident(a) == a by unfold ident; == b by h1; == c by back } }
proof chain(a,b,c: Nat) { requires h: a <= b requires k: b < c ensures a < c
  calc { a == a by refl; <= b by h; < c by k; == c by refl } }
proof impl(P,Q,R: Prop) { requires h: P <-> Q requires k: Q -> R ensures P -> R
  calc { P <-> Q by h; -> R by k } }
proof equiv(P,Q,R: Prop) { requires h: P <-> Q requires k: Q <-> R ensures P <-> R
  calc { P <-> Q by h; <-> R by k } }"

private def higher := "spec type HProp := WorldPerm -> Prop
spec func sep(p,q: HProp): HProp := fn(w) => p(w) && q(w)
spec large prop Same(p,q: HProp) := p == q
proof self(p: HProp) { ensures Same(p,p) show p == p by refl }
proof logical(p,q: HProp) { ensures Same(sep(p,q),sep(p,q))
  show Same(sep(p,q),sep(p,q)) by self(sep(p,q)) }
proof big() { ensures forall P: Prop, P -> P
  assume Q: Prop assume h: Q show Q by h }"

private def logic := "proof obtainTest(P: Nat -> Prop) { requires h: exists x: Nat, P(x) && false
  ensures true obtain y,hp from h show true by hp.right }
proof orTest(P: Prop) { requires h: P || P ensures P
  match h { case Left(a) => show P by a case Right(b) => show P by b } }
proof conj(P,Q: Prop) { requires h: P && Q ensures P show P by h.left }
proof iffSelf(P: Prop) { ensures P <-> P
  split { assume h: P show P by h } { assume k: P show P by k } }
proof both(P,Q: Prop) { requires h: P <-> Q requires l: P requires r: Q ensures P && Q
  split { show P by rw [h] } { show Q by rw [<- h] } }
proof byCases(n: Nat) { ensures n == n
  if h: n == 0 { show n == n by refl } else { show n == n by refl } }
proof arithmetic() { ensures 1 + 1 == 2 show 1 + 1 == 2 by decide }
proof modular() { ensures U8(255) + 1 == U8(0) show U8(255) + 1 == U8(0) by decide }
proof decision() { ensures (0 < 1 && !(2 <= 1)) || false
  show (0 < 1 && !(2 <= 1)) || false by decide }"

private def matchesSrc := "proof multi(b: Bool, x: Opt[Nat]) { ensures b == b
  match b,x {
    case true,None => show true == true by refl
    case true,Some(y) => show true == true by refl
    case false,None => show false == false by refl
    case false,Some(y) => show false == false by refl } }
proof cases(xs: List[Nat]) { ensures xs == xs match xs {
    case nil => show nil == nil by refl
    case cons(a,tl) => show cons(a,tl) == cons(a,tl) by refl } }
proof color(x: Color) { ensures x == x match x {
  case Red => show Red == Red by refl
  case Blue(i) => show Blue(i) == Blue(i) by refl } }"

private def colors : List EnumSig := [⟨"Color",[("Red",[]),("Blue",[.nat])]⟩]

private def functions := "spec func read[T](xs: Seq[T]): Opt[T] := xs.get?(0)
spec func edit(xs: Seq[U64]): Seq[U64] := append(xs.take(2),xs.drop(2)).set(0,U64(1))
spec func flag(xs: Seq[Bool]): Bool := xs[1] && !xs[2]
spec func words(x,y: U16): U16 := (x << y) % (x / (y >> x))
spec func size(x: Usize): Nat := x.toNat
spec func first(x: Nat * Prop): Nat := fst(x)
spec func second(x: Nat * Prop): Prop := snd(x)
spec func mk(x: Nat, y: Prop): Nat * Prop := pair(x,y)
spec func signedVal(x: I8,y: I16,z: I32,w: I64): Int := Int(x) + Int(y) + Int(z) + Int(w)
spec func intOps(x,y: Int): Int := ((x << y) % y) >> x
spec func signedOps(x,y: I32): I32 := (x / y) + ((x % y) >> x)
spec func condition(x,y: U64): U64 := if x <= y && x != y then x else y"

private def comparisons := "proof unsignedOrder(a,b,c: U32) {
  requires h: a < b requires k: b <= c ensures a < c
  calc { a < b by h; <= c by k } }
proof signedOrder(a,b,c: I32) {
  requires h: a <= b requires k: b < c ensures a < c
  calc { a <= b by h; < c by k } }
proof intOrder(a,b,c: Int) {
  requires h: a < b requires k: b < c ensures a < c
  calc { a < b by h; < c by k } }
proof compound(x,y: Seq[Opt[Nat * Unit]]) { ensures true
  if h: x == y { show true by decide } else { show true by decide } }
proof implications(a,b: Int) { ensures true
  if h: (a == b -> a <= b) <-> b >= a { show true by decide } else { show true by decide } }"

private def extP := "proof extP(P,Q: Prop) { requires h: P <-> Q ensures P == Q
  show P == Q by ext(h) }
proof uses(P: Prop) { requires h: P <-> P ensures P == P show P == P by extP(P,P,h) }"

private def extF := "proof extF(f: Nat -> Nat) { ensures f == f show f == f by ext }
proof extG(f,g: Nat -> Nat) { requires h: forall x: Nat, f(x) == g(x) ensures f == g
  show f == g by ext(h) }"

private def theoremOf (n : String) (p : Term) (pf : CoreProofTerm) : CheckedProof :=
  ⟨⟨true,n,[]⟩,[],[],[p],p,pf,.none,false,none,[]⟩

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
  let branch := fun q v => eqn (.prim "if" (.val .nat) [q,z,o]) v
  let pos := branch yes z
  let bad := branch test o
  let existsN := quant false .nat (eqn (.mk (.bound 0) (.val .nat) []) z)
  let refl := prove (eqn z z) .eqRefl
  let idN := Term.mk (.lam .nat) (.val (.arrow .nat .nat)) [.mk (.bound 0) (.val .nat) []]
  let app := Term.prim "app" (.val .nat) [idN,z]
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
      [forest,induction,calcSteps,higher,logic,matchesSrc,functions,comparisons]) colors
    return {m with proofs := m.proofs ++ preludeProofs ++ core}
  | .propext => checked extP
  | .constructive => checked extF
  | .std => throw "external proofs are not closed"

def standalone (base : ByteArray) (floor : PolicyFloor) : Res ByteArray := do
  let (bytes,actual) ← emitStandalone base (← sample floor)
  unless actual == floor do throw "unexpected policy"
  return bytes

private def passes (m : Res CheckedModule) (expected := PolicyFloor.none) : Bool := Id.run do
  let .ok (b,floor) := m >>= emitDelta | return false
  let src := RoBytes.ofByteArray b
  let some layout := KexpParse.sections src | return false
  let (policy,axs,quot) := match expected with
    | .none => (policyNoAxioms,0,0)
    | .propext => (policyStrictPropext,1,0)
    | .constructive => (policyConstructive,2,1)
    | .std => (policyStdAxioms,0,0)
  let kinds := (List.range layout.nd.toNat).map fun i =>
    src.readU32LE (layout.decls + (i * declRecSize).toUInt64)
  return floor == expected && (parseKexp src).isSome &&
    src.readU32LE 8 == policy && kinds.count DeclKind.ax == axs && kinds.count DeclKind.quot == quot

#guard passes (checked forest)
#guard passes (checked induction)
#guard passes (checked calcSteps)
#guard passes (checked higher)
#guard passes (checked logic)
#guard passes (checked matchesSrc colors)
#guard passes (checked functions)
#guard passes (checked functions [] 32)
#guard passes (checked comparisons)
#guard passes (.ok {proofs := core})
#guard preludeProofs.length >= 58
#guard ["Nat.bsearch_mid","Nat.div_le_self","Seq.index_set_eq_u32"].all fun n =>
  preludeProofs.any (·.header.name == "test_" ++ n)
#guard passes (.ok {proofs := preludeProofs})
#guard passes (sample .propext) .propext
#guard passes (sample .constructive) .constructive

private def rejected (src : String) : Bool := Id.run do
  let .ok m := checked src | return false
  return (emitDelta m).toOption.isNone

#guard rejected "proof pending() { ensures false show false by auto }"
#guard rejected r#"proof foreign() { ensures true extern lean "Foreign.thm" }"#
#guard rejected r#"proof hol() { ensures true extern isabelle "HOL.id" }"#

private def invalid (src : String) : Bool := Id.run do
  let .ok m := parse ("package p\n" ++ src) | return false
  return (checkModule m >>= emitDelta).toOption.isNone

#guard invalid "spec type Bad := Seq[Prop]"
#guard invalid "spec prop Small() := forall P: Prop, P"
#guard invalid "proof bad() { ensures false show false by decide }"
#guard invalid "proof bad(P: Prop) { ensures P || !P show P || !P by LEM(P) }"

private def forged (r : Rule) : Bool :=
  let p := truth true
  (emitDelta {proofs := [theoremOf "forged" p (prove p r)]}).toOption.isNone

#guard forged .byAutoPlaceholder
#guard forged (.externRef .lean "Foreign.thm")
#guard forged (.lemmaRef "forged" [])
#guard forged (.preludeRef "bogus" [])
#guard forged .eqRefl
#guard (emitDelta {wordBits := 16}).toOption.isNone
#guard (emitDelta {aliases := [⟨⟨true,"Bad",[]⟩,.seq .prop⟩]}).toOption.isNone
#guard (standalone .empty .propext).toOption.isNone
#guard (standalone (LambekKexp.KexpBuilder.init.finish policyNoAxioms) .constructive).toOption.any
  fun b => (RoBytes.ofByteArray b).readU32LE 8 == policyConstructive

private def verify (path : System.FilePath) (policy : String) (accept : Bool) : IO Unit := do
  for backend in ["native","llvm"] do
    let exe := s!".lake/build/bin/lambek-kernel-olean-{backend}"
    let result ← IO.Process.output {cmd := exe, args := #["--kexp",path.toString,"--policy",policy]}
    unless result.exitCode == (if accept then 0 else 1) do
      throw (IO.userError s!"{exe} {path} {policy} exited {result.exitCode} {result.stderr}")

/-- Run from the repository root after building both frozen kernels and mf-init-base.
The CLI checks header equality first. Also test the same payload with a
matching lower header, to exercise the declaration policy in EnvCheck. -/
def runFrozen : IO Unit := IO.FS.withTempDir fun dir => do
  let base ← IO.FS.readBinFile "build/mf-init-base.kexp"
  let policies := [("none",PolicyFloor.none,policyNoAxioms),
    ("propext",.propext,policyStrictPropext),("constructive",.constructive,policyConstructive)]
  for (label,floor,flag) in policies do
    let bytes ← IO.ofExcept (standalone base floor)
    unless (RoBytes.ofByteArray bytes).readU32LE 8 == flag do throw (IO.userError "wrong header")
    let path := dir / (label ++ ".kexp")
    IO.FS.writeBinFile path bytes
    verify path label true
    for (lower,_,code) in policies.takeWhile (fun (_,f,_) => f != floor) do
      verify path lower false
      let copy := dir / (label ++ "-" ++ lower ++ ".kexp")
      IO.FS.writeBinFile copy (bytes.set! Header.policyFlags code.toUInt8)
      verify copy lower false
    IO.println s!"{label} passed both frozen kernels ({bytes.size} bytes)"

end LambekLang.PSTT.Tests
