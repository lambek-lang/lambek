import LambekLang.PSTT.Quot

namespace LambekLang.PSTT.Quot.Tests
open LambekKernel LambekKernel.Kexp LambekStd

def bag := "package bags
pub spec quot Multiset[T] := Seq[T] / Perm[T] {
  proof equiv := perm_is_equiv
}
"

def exactProof := "proof roundtrip[T](xs,ys: Seq[T]) {
  requires h: Multiset.mk(xs) == [ys]
  ensures Perm(xs,ys)
  show Perm(xs,ys) by quot_exact(h)
}
"

def soundProof := "proof sound[T](xs,ys: Seq[T]) {
  requires h: Perm(xs,ys)
  ensures Multiset.mk(xs) == Multiset.mk(ys)
  show [xs] == Multiset.mk(ys) by quot_sound(h)
}
"

def operations := "proof append_respects[T](xs,xs2,ys,ys2: Seq[T]) {
  requires hx: Perm(xs,xs2)
  requires hy: Perm(ys,ys2)
  ensures Multiset.mk(append(xs,ys)) == Multiset.mk(append(xs2,ys2))
  show Multiset.mk(append(xs,ys)) == Multiset.mk(append(xs2,ys2))
    by ext(perm_append(xs,xs2,ys,ys2,hx,hy))
}
spec func union[T](a,b: Multiset[T]): Multiset[T] :=
  quot_lift(fn(xs,ys) => [append(xs,ys)],append_respects,a,b)
"

def observers := "spec func size[T](a: Multiset[T]): Nat := quot_lift(fn(xs) => xs.len,length_respects,a)
spec prop nonempty[T](a: Multiset[T]): Prop :=
  quot_lift(fn(xs) => xs.len == 0 -> false,nonempty_respects,a)
"

def commutativity := "proof union_comm[T](a, b: Multiset[T]) {
    ensures union(a, b) == union(b, a)
    match a, b {
    case [xs], [ys] =>
        calc {
            union([xs], [ys]) == Multiset.mk(append(xs, ys)) by unfold union
            == Multiset.mk(append(ys, xs))                   by ext(perm_append_comm(xs, ys))
            == union([ys], [xs])                             by unfold union
        }
    }
}
"

def induction := "proof small[T](a: Multiset[T]) {
  ensures size(a) == size(a)
  match a { case [xs] => show size([xs]) == xs.len by unfold size }
}
proof predicate[T](xs: Seq[T]) {
  ensures nonempty([xs]) == (xs.len == 0 -> false)
  show nonempty([xs]) == (xs.len == 0 -> false) by unfold nonempty
}
proof large[T](a: Multiset[T], f: Multiset[T] -> Nat -> Prop) {
  ensures f(a) == f(a)
  match a { case [xs] => show f([xs]) == f([xs]) by refl }
}
proof self[T](xs: Seq[T]) {
  ensures Multiset.mk(xs) == [xs] show Multiset.mk(xs) == [xs] by refl
}
proof direct[T](a: Multiset[T]) {
  ensures a == a show a == a by quot_ind(a,fn(xs) => self(xs))
}
"

def sample := bag ++ operations ++ observers ++ commutativity ++ exactProof ++ soundProof ++ induction

def userRelation := "package eq
spec prop Same[T](x,y:T) := x == y
proof reflexive[T](x:T) { ensures Same(x,x) show x == x by refl }
proof reverse[T](x,y:T) { requires h: Same(x,y) ensures Same(y,x) show y == x by symm(h) }
proof compose[T](x,y,z:T) {
  requires h: Same(x,y) requires k: Same(y,z)
  ensures Same(x,z) calc { x == y by h; == z by k }
}
spec quot Box[T:Set] := T / Same[T] { proof equiv := equiv(reflexive,reverse,compose) }
spec func identity[T](x:T): T := x
proof respects[T](x,y:T) {
  requires h: Same(x,y) ensures identity(x) == identity(y)
  show x == y by h
}
spec func unbox[T](a: Box[T]): T := quot_lift(identity,respects,a)
spec func read[T](): Box[T] -> T := quot_lift(identity,respects)
proof beta[T](x:T) { ensures unbox([x]) == x show unbox([x]) == x by unfold unbox }
"

-- Check the Set and Col lifts and both induction sorts with no logical
-- assumptions even when the main example also exports constructive proofs.
def pureSample := userRelation ++ "\n" ++ (bag.replace "package bags" "") ++ observers ++ induction

def raw : QuotModule :=
  let h : Ast.GhostHeader := ⟨true,"Bag",[("T",some "Set")]⟩
  let t := Ast.GhostTy.named "T" []
  ⟨"raw",[.quot h (.named "Seq" [t]) (.named "Perm" []) (some (.var "perm_is_equiv"))]⟩

private def passes (m : Res QuotModule) (expected : PolicyFloor) (ax : Nat) : Bool := Id.run do
  let .ok (b,floor) := m >>= emitDelta | return false
  let src := RoBytes.ofByteArray b
  let some sec := KexpParse.sections src (verifyDigest := true) | return false
  let kinds := (List.range sec.nd.toNat).map fun i =>
    src.readU32LE (sec.decls + (i * declRecSize).toUInt64)
  let code := match expected with
    | .none => policyNoAxioms
    | .propext => policyStrictPropext
    | .constructive => policyConstructive
    | .std => policyStdAxioms
  return floor == expected && src.readU32LE 8 == code && kinds.count DeclKind.quot == 1 &&
    kinds.count DeclKind.ax == ax && (parseKexp src).isSome

private def policies : Bool := Id.run do
  let .ok s := parseModule sample >>= checkModule | return false
  for (n,f) in [("Multiset",PolicyFloor.none),("Multiset.mk",.none),("size",.none),
      ("nonempty",.none),("small",.none),("large",.none),("direct",.none),
      ("append_respects",.constructive),("union",.constructive),("union_comm",.constructive),
      ("roundtrip",.propext),("sound",.constructive)] do
    unless (s.find n).any (·.floor == f) do return false
  return true

#guard passes (.ok raw) .none 0
#guard passes (parseModule pureSample) .none 0
#guard passes (parseModule (bag ++ exactProof)) .propext 1
#guard passes (parseModule (bag ++ soundProof)) .constructive 1
#guard passes (parseModule sample) .constructive 2
#guard policies

-- Require parser success before testing rejection in the quotient checker.
def rejected (src : String) : Bool := Id.run do
  let .ok m := parseModule src | return false
  return (emitDelta m).toOption.isNone

def badCarrier := "package p
spec quot Bad := Prop / Eq { proof equiv := eq_is_equiv }"

def badRelation := "package p
spec large prop R(x,y: Nat) := forall P: Prop, P
spec quot Bad := Nat / R { proof equiv := eq_is_equiv }"

private def largeEq := userRelation.replace "spec prop Same" "spec large prop Same"

def noRespect := bag ++ "spec func bad[T](a: Multiset[T]): Nat := quot_lift(fn(x) => x.len,a)"
def wrongRespect := bag ++ "spec func bad[T](a: Multiset[T]): Nat :=
  quot_lift(fn(xs) => 0,length_respects,a)"
def nonRespecting := bag ++ "proof leak_respects[T](xs,ys:Seq[T]) {
  requires h: xs == ys ensures xs == ys show xs == ys by h
}
spec func leak[T](a:Multiset[T]):Seq[T] := quot_lift(fn(xs) => xs,leak_respects,a)"
def missingLaws := "package p
spec quot Bad[T] := Seq[T] / Perm"
def badInd := bag ++ "spec func bad[T](a: Multiset[T]): Seq[T] := quot_ind(a,fn(xs) => xs)"

#guard rejected badCarrier
#guard rejected badRelation
#guard rejected largeEq
#guard rejected noRespect
#guard rejected wrongRespect
#guard rejected badInd
#guard rejected "package p
spec quot Bad[T:Col] := Seq[T] / Perm { proof equiv := perm_is_equiv }"
#guard rejected "package p
spec quot Bad := Seq[Prop] / Perm { proof equiv := perm_is_equiv }"
#guard rejected missingLaws
#guard rejected nonRespecting
#guard rejected "package p
spec quot Bad[T] := Seq[T] / Perm { proof equiv := eq_is_equiv }"
#guard rejected "package p
spec quot Bad[T] := Seq[T] / Perm[Nat] { proof equiv := perm_is_equiv }"
#guard rejected (userRelation.replace "reverse,compose" "reverse,reverse")
#guard rejected (bag ++ "spec func leak[T](a: Multiset[T]): Seq[T] :=
  quot_lift(fn(xs) => xs,length_respects,a)")
#guard rejected (bag ++ "spec func bad[T](a: Multiset[T]): Prop :=
  quot_lift(fn(xs) => forall P: Prop, P,nonempty_respects,a)")
#guard rejected (bag ++ "spec func bad(a: Multiset[Prop]): Nat := 0")
#guard rejected (bag ++ "proof bad[T](x: Seq[T]) { ensures [x] == [x] show [x] == [x] by refl }")
#guard rejected (bag ++ "proof bad[T](x,y: Seq[T]) {
  requires h: Perm(x,x) ensures Multiset.mk(x) == [y]
  show Multiset.mk(x) == [y] by ext(h) }")
#guard rejected (bag ++ exactProof.replace "Perm(xs,ys)" "Perm(ys,xs)")
#guard rejected (bag ++ operations ++ commutativity.replace "comm(xs, ys)" "comm(ys, xs)")
#guard rejected (bag ++ operations ++ commutativity.replace "case [xs], [ys]" "case [xs]")
#guard rejected (bag ++ operations.replace "append_respects,a,b" "length_respects,a,b")
#guard (steps 1 {pkg := "raw"} ⟨.val .nat,Lean.mkRawNatLit 0⟩ []).toOption.isNone
#guard (emitStandalone .empty raw).toOption.isNone

private def verify (path : System.FilePath) (label policy : String) (accept : Bool) : IO Unit := do
  for backend in ["native","llvm"] do
    let exe := s!".lake/build/bin/lambek-kernel-olean-{backend}"
    let r ← IO.Process.output {cmd := exe, args := #["--kexp",path.toString,"--policy",policy]}
    IO.println s!"{backend} {label} --policy {policy} rc={r.exitCode}"
    unless r.exitCode == (if accept then 0 else 1) do
      throw (IO.userError s!"unexpected kernel result {r.stdout} {r.stderr}")

/-- Exercise the CLI header check and the independent declaration policy.
    Files live only for the duration of the gate. -/
def runFrozen : IO Unit := IO.FS.withTempDir fun dir => do
  for src in [badCarrier,badRelation,missingLaws,noRespect,wrongRespect,nonRespecting,badInd] do
    unless rejected src do throw (IO.userError "negative case escaped the checker")
  let base ← IO.FS.readBinFile "build/mf-init-base.kexp"
  for (src,policy,expected) in [(sample,"constructive",PolicyFloor.constructive),
      (bag ++ exactProof,"propext",.propext),(pureSample,"none",.none)] do
    let m ← IO.ofExcept (LambekLang.parse src)
    let (b,floor) ← IO.ofExcept (compile base m)
    unless floor == expected do throw (IO.userError "unexpected policy floor")
    let path := dir / (policy ++ ".kexp")
    IO.FS.writeBinFile path b
    IO.println s!"{policy} {b.size} bytes"
    verify path policy policy true
    if floor == .constructive then
      for (lower,code) in [("propext",policyStrictPropext),("none",policyNoAxioms)] do
        verify path policy lower false
        let forged := dir / ("forged-" ++ lower ++ ".kexp")
        IO.FS.writeBinFile forged (b.set! Header.policyFlags code.toUInt8)
        verify forged ("forged-" ++ lower) lower false

end LambekLang.PSTT.Quot.Tests
