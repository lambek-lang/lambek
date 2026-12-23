import LambekLang.PSTT.EmitVC
import LambekLang.PSTT.ProofElab
import LambekLang.Parser

namespace LambekLang.PSTT.EmitVCTests

private def checked (s : String) (bits := 64) (enums : List EnumSig := []) : Res CheckedModule := do
  checkModule (← parse ("package Sample\n" ++ s)) enums bits

private def files (s : String) (bits := 64) := do
  emitAllVCs (← checked s bits)

private def leanText (s : String) (bits := 64) : String :=
  ((checked s bits >>= emitLeanVC).toOption).getD ""

private def thyText (s : String) (bits := 64) : String :=
  ((checked s bits >>= emitIsabelleVC).toOption).getD ""

-- External theorem interface with PSTT.Sample.* aligned naming.
private def parSum := r#"## def seq_sum(xs: Sequence[U64]): U64 := xs[0] + xs[1]
## def par_sum_spec(xs: Sequence[U64]): U64 := seq_sum(xs)
## theorem par_sum_ok(xs: Sequence[U64])
##     requires xs.len > 0
##     ensures par_sum_spec(xs) == seq_sum(xs)
## {
##     extern lean "ParSumCert.par_sum_ok"
## }"#

#guard (files parSum).toOption == some (some (leanText parSum), none)
#guard (leanText parSum).contains "theorem ParSumCert.par_sum_ok : Sample_VC.par_sum_ok_stmt"
#guard (leanText parSum).contains "def par_sum_ok_stmt : Prop :="
#guard (leanText parSum).contains "∀ (_b0 : (List UInt64)), (((List.length _b0) > (0 : Nat)) → ((PSTT.Sample.par_sum_spec _b0) = (PSTT.Sample.seq_sum _b0)))"
#guard (leanText parSum).contains "structure LeanVCObligations : Prop where\n  prove_par_sum_ok : par_sum_ok_stmt"
#guard (leanText parSum).contains "LambekKexp.MfInitBase.Seq.getD"
#guard (leanText parSum).contains "def PSTT.Sample.seq_sum"
#guard (leanText parSum).contains "def PSTT.Sample.par_sum_spec"

private def poly := r#"## def Items[T]: Type := Sequence[T]
## def first[T: Inhabited](xs: Items[T]): Option[T] := xs.get?(0)
## theorem first_ok[T: Inhabited](xs: Items[T])
##     ensures first(xs) == xs.get?(0)
## {
##     extern isabelle "first_ok"
## }"#

#guard (files poly).toOption == some (none, some (thyText poly))
#guard (thyText poly).startsWith "theory Sample_VC\n  imports Main\nbegin"
#guard (thyText poly).contains "type_synonym ('tT) Alias_Items"
#guard (thyText poly).contains "definition spec_first :: \"('tT list) => ('tT option)\""
#guard (thyText poly).contains "lemma \"first_ok\": \"(ALL b0::('tT list)."
#guard (thyText poly).contains "then Some (xs ! i) else None"
#guard (thyText poly).endsWith "  oops\n\nend\n"

private def polyLean := poly.replace "extern isabelle" "extern lean"
#guard (leanText polyLean).contains "∀ (_T : Type 0) [_inst_T : Nonempty _T],"
#guard (leanText polyLean).contains "abbrev Alias_Items"
#guard (leanText polyLean).contains "def PSTT.Sample.first (_T : Type 0) (_inst_T : Nonempty _T)"
#guard (leanText polyLean).contains "(Option _T)"

private def unconstrained := r#"## theorem reflexive[T](x: T)
##     ensures x == x
## {
##     extern isabelle "reflVC"
## }"#
#guard (parse ("package Sample\n" ++ unconstrained)).toOption.isSome
#guard (checked unconstrained).toOption.isNone
#guard (leanText (unconstrained.replace "isabelle" "lean")).contains "∀ (_T : Type 0),"

-- Exercise both directions of the boundary independently of ProofElab.
private def missingEvidence (dropHeader : Bool) : Bool := Id.run do
  let .ok m := checked poly | return false
  let [p] := m.proofs | return false
  let q := if dropHeader then { p with header := { p.header with typeParams := [("T", none)] } }
           else { p with inhabited := [] }
  let bad := { m with proofs := [q] }
  let .error e := emitIsabelleVC bad | return false
  return e.contains "Inhabited" && (emitAllVCs bad).toOption.isNone

#guard missingEvidence true
#guard missingEvidence false

private def mixed := r#"## def Index: Type := Nat
## def inc(x: Index): Nat := x + 1
## def grows(x: Index): Proposition := inc(x) > x
## def unused(x: Nat): Nat := x
## def onlyLean(p: Nat -> Proposition, q: Nat -> Proposition): LargeProposition := p == q
## theorem local_ok(x: Nat) ensures x == x { show x == x by reflexivity }
## theorem bigger(x: Nat)
##     requires x == 0
##     requires x < 3
##     ensures grows(x)
##     ensures x == x
## {
##     extern lean "Local.bigger"
## }
## theorem same(p: Nat -> Proposition) ensures onlyLean(p, p) { extern lean "Local.same" }
## theorem more(x: Nat) ensures grows(x) { extern isabelle "Example.more" }"#

#guard (files mixed).toOption == some (some (leanText mixed), some (thyText mixed))
#guard (leanText mixed).contains "abbrev Alias_Index := Nat"
#guard (leanText mixed).contains "def PSTT.Sample.inc"
#guard (leanText mixed).contains "def PSTT.Sample.grows"
#guard (leanText mixed).contains "def PSTT.Sample.onlyLean"
#guard (leanText mixed).contains "((_b0 = (0 : Nat)) → ((_b0 < (3 : Nat)) → ((PSTT.Sample.grows _b0) ∧ (_b0 = _b0))))"
#guard (leanText mixed).contains "prove_bigger : bigger_stmt\n  prove_same : same_stmt"
#guard !(leanText mixed).contains "local_ok" && !(leanText mixed).contains "Example.more"
#guard !(leanText mixed).contains "unused" && !(thyText mixed).contains "unused"
#guard (thyText mixed).contains "definition spec_inc"
#guard (thyText mixed).contains "definition spec_grows"
#guard (thyText mixed).contains "lemma \"Example_more\": \"(ALL b0::nat. (spec_grows b0))\""
#guard !(thyText mixed).contains "onlyLean" && !(thyText mixed).contains "local_ok"
#guard !(thyText mixed).contains "bigger"

private def higher := r#"## def pred(p: Nat -> Proposition): Nat -> Proposition := (i) => p(i)
## def ext(p: Nat -> Proposition, q: Nat -> Proposition): LargeProposition :=
##     (forall (i: Nat) p(i) == q(i)) -> pred(p) == q
## theorem higher_ok(p: Nat -> Proposition, q: Nat -> Proposition)
##     ensures ext(p, q) { extern isabelle "Ext"
## }"#
#guard (thyText higher).contains "(nat => bool)"
#guard (thyText higher).contains "(% b0::nat. (v_p b0))"
#guard (thyText higher).contains "((ALL b0::nat. ((v_p b0) = (v_q b0))) --> ((spec_pred v_p) = v_q))"

private def heap := r#"## def HProp: LargeType := WorldPerm -> Proposition
## def sep(p: HProp, q: HProp): HProp := (w) => p(w) && q(w)
## theorem heap_ok(p: HProp) ensures sep(p, p) == p { extern lean "Heap.ok" }"#
#guard (leanText heap).contains "def PSTT.Sample.sep (WorldPerm : Type)"
#guard (leanText heap).contains "WorldPerm → Prop"
#guard match files (heap.replace "extern lean" "extern isabelle") with
  | .error e => e.contains "HProp"
  | _ => false
#guard (thyText (heap ++ "\n" ++ poly)).contains "lemma \"first_ok\""

private def words := r#"## def step(x: Usize): Usize := ((x << 1) >> 2) / 3 % 4
## theorem wrap(x: Usize, y: U64)
##     ensures step(x).toNat == y.toNat
## {
##     extern lean "Word.wrap"
## }"#
private def wordsHOL := words.replace "extern lean" "extern isabelle"

#guard (leanText words 32).contains "MfInitBase.UInt32.shl"
#guard (leanText words 32).contains "MfInitBase.UInt32.shr"
#guard (leanText words 32).contains "MfInitBase.UInt32.div"
#guard (leanText words 32).contains "MfInitBase.UInt32.mod"
#guard (leanText words 32).contains "UInt32.toNat (PSTT.Sample.step _b0)"
#guard (leanText words 64).contains "MfInitBase.UInt64.shl"
#guard (thyText wordsHOL 32).contains "imports Main \"HOL-Library.Word\""
#guard (thyText wordsHOL 32).contains "b0::(32 word)"
#guard (thyText wordsHOL 32).contains "b1::(64 word)"
#guard (thyText wordsHOL 32).contains "push_bit (unat (1 :: (32 word)) mod 32)"
#guard (thyText wordsHOL 32).contains "(unat (spec_step b0))"

private def nested := r#"## theorem nested[T: Inhabited, U: Inhabited](x: T, f: T -> U)
##     ensures exists (y: U) y == f(x)
## {
##     extern lean "Nest.goal"
## }"#
#guard (leanText nested).contains "∀ (_T : Type 0) [_inst_T : Nonempty _T] (_U : Type 0) [_inst_U : Nonempty _U],"
#guard (leanText nested).contains "(∃ (_b2 : _U), (_b2 = (_b1 _b0)))"
#guard (thyText (nested.replace "extern lean" "extern isabelle")).contains "(EX b2::'tU. (b2 = (b1 b0)))"

private def signedWords := r#"## def divmod(x: I16, y: I16): I16 := (x / y) + (x % y)
## theorem arith_ok(x: I16, y: I16, a: Int, b: Int)
##     ensures divmod(x, y) >= (x >> y)
##     ensures a / b == a % b
##     ensures U8(a) == U8(y)
## {
##     extern lean "Words.round"
## }"#
private def signedHOL := signedWords.replace "extern lean" "extern isabelle"
#guard (leanText signedWords).contains "UInt8.ofInt (Int16.toInt _b1)"
#guard (thyText signedHOL).contains "(sgn b3 * (b2 div abs b3))"
#guard (thyText signedHOL).contains "(b2 mod abs b3)"
#guard (thyText signedHOL).contains "sgn i * sgn j * (abs i div abs j)"
#guard (thyText signedHOL).contains "sgn i * (abs i mod abs j)"
#guard (thyText signedHOL).contains "signed_drop_bit (unat b1 mod 16) b0"

private def lists := r#"## def edit(xs: Sequence[U8]): Sequence[U8] := append(xs.take(2), xs.drop(2)).set(0, U8(1))
## def fits(x: Nat): Proposition := x < 42
## def pick(xs: Sequence[U8], i: Nat): U8 := if fits(i) then edit(xs)[i] else 0
## theorem read_ok(xs: Sequence[U8], i: Nat)
##     ensures pick(xs, i) == xs.slice(1, 3)[0]
## {
##     extern lean "Seq.ok"
## }"#
private def listsHOL := lists.replace "extern lean" "extern isabelle"
#guard (leanText lists).contains "@List.set.{0} @UInt8 (@List.append.{0} @UInt8 (@List.take"
#guard (leanText lists).contains "List.take ((3 : Nat) - (1 : Nat)) (List.drop"
#guard (leanText lists).contains "@PSTT.Sample.fits _v_i"
#guard (thyText listsHOL).contains "list_update ((take (2 :: nat) v_xs) @ (drop"
#guard (thyText listsHOL).contains "let xs = (spec_edit v_xs); i = v_i in if i < length xs then xs ! i else 0"

private def flags := r#"## def flags(x: Bool): Bool := true && !x
## theorem foo(x: Bool, n: Nat, k: Int)
##     ensures flags(x) == false
##     ensures (n >> 3) < 10
##     ensures (k << 1) >= 0
## {
##     extern lean "Test.foo"
## }"#
#guard (leanText flags).contains "@Bool.and @Bool.true (@Bool.not _v_x)"
#guard (thyText (flags.replace "extern lean" "extern isabelle")).contains "((True :: bool) & (~ v_x))"

private def color := r#"## inductive Color { Black, ColorRB(U8, U8) }
## theorem rgb(r: U8, b: U8) ensures ColorRB(r, b) == ColorRB(r, b) { extern lean "Color.ok" }"#
private def emptyEnum : List EnumSig := [⟨"Zero", []⟩]
#guard (checked color >>= emitLeanVC).toOption.any
  (·.contains "C_ColorRB : UInt8 → UInt8 → PSTT.Sample.Color")
#guard (checked (color.replace "extern lean" "extern isabelle") >>= emitIsabelleVC).toOption.any
  (·.contains "datatype Data_Color = C_Black | C_ColorRB")
#guard match checked r#"## theorem empty(x: Zero) ensures true { extern isabelle "Z" }"# 64 emptyEnum >>= emitIsabelleVC with
  | .error e => e.contains "nonempty"
  | _ => false

private def collisions := r#"## theorem one() ensures true { extern isabelle "One.Two" }
## theorem two() ensures true { extern isabelle "One_Two" }"#
#guard match files collisions with
  | .error e => e.contains "duplicate external symbol"
  | _ => false

private def shadow := r#"## def other_stmt(): Proposition := true
## theorem spec_other() ensures other_stmt() { extern lean "Scope.other" }"#
#guard (leanText shadow).contains "def Goal.vc_spec_other_stmt : Prop"

#guard (files "").toOption == some (none, none)
#guard (files "## def ok(): Proposition := true\n## theorem local_ok() ensures true { show true by decide }").toOption == some (none, none)
#guard (files (parSum.replace "ParSumCert.par_sum_ok" "bad*)end")).toOption.isNone

private def matchGoal := r#"## theorem head(xs: Sequence[Nat])
##   ensures (match xs { case nil => 0 case cons(h, t) => h }) == 0
## {
##   extern lean "Sample.head"
## }"#
#guard (leanText matchGoal).contains "List.cons _b2 _b1 => _b2"
#guard (thyText (matchGoal.replace "extern lean" "extern isabelle")).contains "Cons b2 b1 => b2"

private def positive := r#"## def Positive(n: Nat): Proposition := n > 0
## theorem inhabited ensures exists (x: Nat) Positive(x) {
##   show exists (x: Nat) Positive(x) by Exists.intro(1, decide)
## }
## subobject Pos: Type := Nat where Positive { witness inhabited }
## theorem hol_pos(s: Pos) ensures Pos.mk(1, decide).val <= s.val {
##   extern isabelle "Positive.lower"
## }"#

#guard (thyText positive).contains "typedef Data_Pos"
#guard (thyText positive).contains "Rep_Data_Pos (Abs_Data_Pos (1 :: nat))"
#guard match files (positive.replace " { witness inhabited }" "") with
  | .error e => e.contains "requires a witness"
  | _ => false

end LambekLang.PSTT.EmitVCTests
