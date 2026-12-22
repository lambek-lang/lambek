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

-- PLAN-LOGIC-UPDATE §5.1, with concrete supporting definitions for the fixture.
private def parSum := r#"spec func seq_sum(xs: Seq[U64]): U64 := xs[0] + xs[1]
spec func par_sum_spec(xs: Seq[U64]): U64 := seq_sum(xs)
proof par_sum_ok(xs: Seq[U64]) {
    requires xs.len > 0
    ensures par_sum_spec(xs) == seq_sum(xs)
    extern lean "ParSumCert.par_sum_ok"
}"#

#guard (files parSum).toOption == some (some (leanText parSum), none)
#guard (leanText parSum).contains "theorem ParSumCert.par_sum_ok : Sample_VC.par_sum_ok_stmt"
#guard (leanText parSum).contains "def par_sum_ok_stmt : Prop :="
#guard (leanText parSum).contains "∀ (_b0 : (List UInt64)), (((List.length _b0) > (0 : Nat)) → ((spec_par_sum_spec _b0) = (spec_seq_sum _b0)))"
#guard (leanText parSum).contains "structure LeanVCObligations : Prop where\n  prove_par_sum_ok : par_sum_ok_stmt"
#guard (leanText parSum).contains "LambekKexp.MfInitBase.Seq.getD"
#guard (leanText parSum).contains "def spec_seq_sum"
#guard (leanText parSum).contains "def spec_par_sum_spec"

private def poly := r#"spec type Items[T] := Seq[T]
spec func first[T: Inhabited](xs: Items[T]): Opt[T] := xs.get?(0)
proof first_ok[T: Inhabited](xs: Items[T]) {
  ensures first(xs) == xs.get?(0)
  extern isabelle "first_ok"
}"#

#guard (files poly).toOption == some (none, some (thyText poly))
#guard (thyText poly).startsWith "theory Sample_VC\n  imports Main\nbegin"
#guard (thyText poly).contains "type_synonym ('tT) Alias_Items"
#guard (thyText poly).contains "definition spec_first :: \"('tT list) => ('tT option)\""
#guard (thyText poly).contains "lemma \"first_ok\": \"(ALL b0::('tT list)."
#guard (thyText poly).contains "then Some (xs ! i) else None"
#guard (thyText poly).endsWith "  oops\n\nend\n"

private def polyLean := poly.replace "extern isabelle" "extern lean"
#guard (leanText polyLean).contains "∀ (_T : Type 0) [Nonempty _T],"
#guard (leanText polyLean).contains "abbrev Alias_Items"
#guard (leanText polyLean).contains "def spec_first (_T : Type 0) [Nonempty _T]"
#guard (leanText polyLean).contains "(Option _T)"

private def unconstrained := r#"proof reflexive[T](x: T) {
  ensures x == x
  extern isabelle "reflVC"
}"#
#guard (parse ("package Sample\n" ++ unconstrained)).toOption.isSome
#guard (checked unconstrained).toOption.isNone
#guard (leanText (unconstrained.replace "isabelle" "lean")).contains "∀ (_T : Type 0),"

-- Exercise both directions of the boundary independently of ProofElab.
private def missingEvidence (dropHeader : Bool) : Bool := Id.run do
  let .ok m := checked poly | return false
  let [p] := m.proofs | return false
  let q := if dropHeader then {p with header := {p.header with typeParams := [("T",none)]}}
           else {p with inhabited := []}
  let bad := {m with proofs := [q]}
  let .error e := emitIsabelleVC bad | return false
  return e.contains "Inhabited" && (emitAllVCs bad).toOption.isNone

#guard missingEvidence true
#guard missingEvidence false

private def mixed := r#"spec type Index := Nat
spec func inc(x: Index): Nat := x + 1
spec prop grows(x: Index) := inc(x) > x
spec func unused(x: Nat): Nat := x
spec large prop onlyLean(p,q: Nat -> Prop) := p == q
proof local_ok(x: Nat) { ensures x == x show x == x by refl }
proof bigger(x: Nat) {
  requires x == 0
  requires x < 3
  ensures grows(x)
  ensures x == x
  extern lean "Local.bigger"
}
proof same(p: Nat -> Prop) { ensures onlyLean(p,p) extern lean "Local.same" }
proof more(x: Nat) { ensures grows(x) extern isabelle "Example.more" }"#

#guard (files mixed).toOption == some (some (leanText mixed), some (thyText mixed))
#guard (leanText mixed).contains "abbrev Alias_Index := Nat"
#guard (leanText mixed).contains "def spec_inc"
#guard (leanText mixed).contains "def spec_grows"
#guard (leanText mixed).contains "def spec_onlyLean"
#guard (leanText mixed).contains "((_b0 = (0 : Nat)) → ((_b0 < (3 : Nat)) → ((spec_grows _b0) ∧ (_b0 = _b0))))"
#guard (leanText mixed).contains "prove_bigger : bigger_stmt\n  prove_same : same_stmt"
#guard !(leanText mixed).contains "local_ok" && !(leanText mixed).contains "Example.more"
#guard !(leanText mixed).contains "unused" && !(thyText mixed).contains "unused"
#guard (thyText mixed).contains "definition spec_inc"
#guard (thyText mixed).contains "definition spec_grows"
#guard (thyText mixed).contains "lemma \"Example_more\": \"(ALL b0::nat. (spec_grows b0))\""
#guard !(thyText mixed).contains "onlyLean" && !(thyText mixed).contains "local_ok"
#guard !(thyText mixed).contains "bigger"

private def higher := r#"spec func pred(p: Nat -> Prop): Nat -> Prop := fn(i) => p(i)
spec large prop ext(p,q: Nat -> Prop) := (forall i: Nat, p(i) == q(i)) -> pred(p) == q
proof higher_ok(p,q: Nat -> Prop) { ensures ext(p,q) extern isabelle "Ext" }"#
#guard (thyText higher).contains "(nat => bool)"
#guard (thyText higher).contains "(% b0::nat. (v_p b0))"
#guard (thyText higher).contains "((ALL b0::nat. ((v_p b0) = (v_q b0))) --> ((spec_pred v_p) = v_q))"

private def heap := r#"spec type HProp := WorldPerm -> Prop
spec func sep(p,q: HProp): HProp := fn(w) => p(w) && q(w)
proof heap_ok(p: HProp) { ensures sep(p,p) == p extern lean "Heap.ok" }"#
#guard (leanText heap).contains "import LambekSpec.PCM"
#guard (leanText heap).contains "LambekSpec.WorldPerm → Prop"
#guard match files (heap.replace "extern lean" "extern isabelle") with
  | .error e => e.contains "HProp"
  | _ => false
#guard (thyText (heap ++ "\n" ++ poly)).contains "lemma \"first_ok\""

private def words := r#"spec func step(x: Usize): Usize := ((x << 1) >> 2) / 3 % 4
proof wrap(x: Usize, y: U64) {
  ensures step(x).toNat == y.toNat
  extern lean "Word.wrap"
}"#
private def wordsHOL := words.replace "extern lean" "extern isabelle"

#guard (leanText words 32).contains "MfInitBase.UInt32.shl"
#guard (leanText words 32).contains "MfInitBase.UInt32.shr"
#guard (leanText words 32).contains "MfInitBase.UInt32.div"
#guard (leanText words 32).contains "MfInitBase.UInt32.mod"
#guard (leanText words 32).contains "UInt32.toNat (spec_step _b0)"
#guard (leanText words 64).contains "MfInitBase.UInt64.shl"
#guard (thyText wordsHOL 32).contains "imports Main \"HOL-Library.Word\""
#guard (thyText wordsHOL 32).contains "b0::(32 word)"
#guard (thyText wordsHOL 32).contains "b1::(64 word)"
#guard (thyText wordsHOL 32).contains "push_bit (unat (1 :: (32 word)) mod 32)"
#guard (thyText wordsHOL 32).contains "(unat (spec_step b0))"

private def nested := r#"proof nested[T: Inhabited, U: Inhabited](x: T, f: T -> U) {
  ensures exists y: U, y == f(x)
  extern lean "Nest.goal"
}"#
#guard (leanText nested).contains "∀ (_T : Type 0) [Nonempty _T] (_U : Type 0) [Nonempty _U],"
#guard (leanText nested).contains "(∃ (_b2 : _U), (_b2 = (_b1 _b0)))"
#guard (thyText (nested.replace "extern lean" "extern isabelle")).contains "(EX b2::'tU. (b2 = (b1 b0)))"

private def signedWords := r#"spec func quotient(x,y: I16): I16 := (x / y) + (x % y)
proof arith_ok(x,y: I16, a,b: Int) {
  ensures quotient(x,y) >= (x >> y)
  ensures a / b == a % b
  ensures U8(a) == U8(y)
  extern lean "Words.round"
}"#
private def signedHOL := signedWords.replace "extern lean" "extern isabelle"
#guard (leanText signedWords).contains "UInt8.ofInt (Int16.toInt _b1)"
#guard (thyText signedHOL).contains "(sgn b3 * (b2 div abs b3))"
#guard (thyText signedHOL).contains "(b2 mod abs b3)"
#guard (thyText signedHOL).contains "sgn i * sgn j * (abs i div abs j)"
#guard (thyText signedHOL).contains "sgn i * (abs i mod abs j)"
#guard (thyText signedHOL).contains "signed_drop_bit (unat b1 mod 16) b0"

private def lists := r#"spec func edit(xs: Seq[U8]): Seq[U8] := append(xs.take(2),xs.drop(2)).set(0,U8(1))
spec prop fits(x: Nat) := x < 42
spec func pick(xs: Seq[U8],i: Nat): U8 := if fits(i) then edit(xs)[i] else 0
proof read_ok(xs: Seq[U8],i: Nat) {
  ensures pick(xs,i) == xs.slice(1,3)[0]
  extern lean "Seq.ok"
}"#
private def listsHOL := lists.replace "extern lean" "extern isabelle"
#guard (leanText lists).contains "List.set (List.append (List.take"
#guard (leanText lists).contains "List.take ((3 : Nat) - (1 : Nat)) (List.drop"
#guard (leanText lists).contains "if (spec_fits _v_i) then"
#guard (thyText listsHOL).contains "list_update ((take (2 :: nat) v_xs) @ (drop"
#guard (thyText listsHOL).contains "let xs = (spec_edit v_xs); i = v_i in if i < length xs then xs ! i else 0"

private def flags := r#"spec func flags(x: Bool): Bool := true && !x
proof foo(x: Bool, n: Nat, k: Int) {
  ensures flags(x) == false
  ensures (n >> 3) < 10
  ensures (k << 1) >= 0
  extern lean "Test.foo"
}"#
#guard (leanText flags).contains "((true : Bool) && (!_v_x))"
#guard (thyText (flags.replace "extern lean" "extern isabelle")).contains "((True :: bool) & (~ v_x))"

private def color := r#"proof rgb(r,b: U8) { ensures ColorRB(r,b) == ColorRB(r,b) extern lean "Color.ok" }"#
private def enums : List EnumSig := [⟨"Color",[("Black",[]),("ColorRB",[.u8,.u8])]⟩,⟨"Zero",[]⟩]
#guard (checked color 64 enums >>= emitLeanVC).toOption.any
  (·.contains "C_ColorRB : UInt8 → UInt8 → Data_Color")
#guard (checked (color.replace "extern lean" "extern isabelle") 64 enums >>= emitIsabelleVC).toOption.any
  (·.contains "datatype Data_Color = C_Black | C_ColorRB")
#guard match checked r#"proof empty(x: Zero) { ensures true extern isabelle "Z" }"# 64 enums >>= emitIsabelleVC with
  | .error e => e.contains "nonempty"
  | _ => false

private def collisions := r#"proof one() { ensures true extern isabelle "One.Two" }
proof two() { ensures true extern isabelle "One_Two" }"#
#guard match files collisions with
  | .error e => e.contains "duplicate external symbol"
  | _ => false

private def shadow := r#"spec prop other_stmt() := true
proof spec_other() { ensures other_stmt() extern lean "Scope.other" }"#
#guard (leanText shadow).contains "def Goal.vc_spec_other_stmt : Prop"

#guard (files "").toOption == some (none,none)
#guard (files "spec prop ok() := true
proof local_ok() { ensures true show true by decide }").toOption == some (none,none)
#guard (files (parSum.replace "ParSumCert.par_sum_ok" "bad*)end")).toOption.isNone

end LambekLang.PSTT.EmitVCTests
