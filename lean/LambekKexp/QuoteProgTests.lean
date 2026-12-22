import LambekKexp.QuoteProg
import LambekText.ParseLirt

namespace LambekKexp.QuoteProgTests
open Lean LambekSpec LambekKernel LambekKernel.Kexp LambekStd

private def share : ShareExpr :=
  ⟨some ⟨3, 2, rfl, by decide⟩, [(2, ⟨5, -3, rfl⟩), (9, ⟨7, 4, rfl⟩)],
    List.pairwise_pair.mpr (by decide), Or.inl rfl⟩

private def sites : List (Nat × List Nat × Nat) := [(7, [], 0), (7, [0, 1, 0], 1)]

-- A quotation test, independent of the verifier's well-formedness rules.
private def rich (ww : WordWidth) (bytes : List UInt8) : Prog :=
  let sig : FuncSig := {
    quant := { forallShares := [2, 9] }
    paramVals := [.bits (.float .f32), .packSlot 3 [.static] 1 0 true (.ro .static)]
    paramCaps := [.poolCap (.var 4) (.share share) (.ro false)]
    retVals := [.nz], retCaps := [.effect .io] }
  let arm : PackArm := {
    existsQuant := { pools := [1] }
    valTypes := [.ptr (.data 1 [.param 0]) (.pool (.local 1) true) (.var 1) (.offset 1 2)]
    hiddenCaps := [.opaque 4 5 .half true] }
  let body := LambekSpec.Expr.step (.pure (.const .u64 18446744073709551615) [] 9) <|
    .branch (.brSwitch 9 2) [
      .branch (.brMatch 1 2 3 4 (.pool [[(1, 2)]])) [.ret [1] [] {}, .trap 1],
      .step (.ghost (.splitCap 2 3 4 (.varExpr 8) share)) <|
        .branch (.brHasFeat .avx2 9) [.exit 0 1, .ret [] [3] {}]]
  { schema := [(1, ⟨16, 8, .tag 0 .u8, [⟨[⟨8, .bits (.int .u64)⟩], [(1, 7)]⟩], 1⟩)]
    packs := [(3, ⟨1, .nicheNull 0, 1, [arm], false, true⟩)]
    sigs := [(5, sig)]
    statics := [⟨6, 32, .bits (.int .u8), bytes, [.fnPtr 0 7, .staticPtr 8 6 16]⟩]
    externs := [⟨2, .sysv, "λ_external_猫", sig, 32⟩]
    funcs := [⟨7, .fast, {}, [(0, .nz)], [(1, .effect .tau)], [], [], body, 10, 5, 1⟩]
    main := 7, hasTau := true, hasRec := true, hasExtern := true
    iface := some ⟨[("out", 7, .fast, sig)], [("in", 2, .bare, sig)], [], [], [(5, sig)]⟩
    wordWidth := ww }

private def checkKexp (bytes : ByteArray) (policy : UInt32) : MetaM Unit := do
  let src := RoBytes.ofByteArray bytes
  unless (LambekKernel.parseKexp src).isSome do throwError "parseKexp rejected target"
  let some s := KexpParse.sections src false | throwError "missing KEXP sections"
  let d := s.decls
  unless src.readU32LE 8 == policy && s.nd == 1 && src.readU32LE d == DeclKind.ax &&
      src.readU32LE (d+12) == 0 && (src.readU32LE (d+16)).toUInt64 < s.ne do
    throwError "invalid expectation declaration"
  let name := s.names + nameRecSize.toUInt64 * (src.readU32LE (d+4)).toUInt64
  let label := src.slice (headerSize.toUInt64 + (src.readU32LE (name+8)).toUInt64)
    (src.readU32LE (name+12)).toUInt64
  unless src.readU32LE name == NameTag.str && src.readU32LE (name+4) == 0 &&
      label.data == "_expect".toUTF8 do throwError "unexpected placeholder name"
  for i in [:s.nl.toNat] do
    let tag := src.readU32LE (s.levels + (i * levelRecSize).toUInt64)
    if tag == LevelTag.param || tag == LevelTag.mvar then throwError "open level {i}"
  for i in [:s.ne.toNat] do
    let tag := src.readU32LE (s.exprs + (i * exprRecSize).toUInt64)
    if tag == ExprTag.litStr || tag == ExprTag.litByteArray || tag == ExprTag.mdata ||
        tag == ExprTag.fvar || tag == ExprTag.mvar then throwError "forbidden node {i}"

private def requireEq (label : String) (actual expected : Lean.Expr) : MetaM Unit := do
  unless ← Meta.isDefEq actual expected do throwError "{label} failed definitional equality"

private def checkBundle (p : Prog) (expected : Lean.Expr) (policy := policyStdAxioms) :
    MetaM Unit := do
  let target := quoteClosedDeadArmBundle p sites
  if target.hasLooseBVars || target.hasFVar || target.hasMVar || target.hasLevelParam then
    throwError "target is open"
  for n in target.getUsedConstants do
    unless quoteRootNames.contains n do throwError "missing root {n}"
  Meta.check target
  requireEq "bundle sort" (← Meta.inferType target) (mkSort 0)
  requireEq "program" target.appFn!.appArg! expected
  requireEq "sites" target.appArg! (Lean.toExpr sites)
  requireEq "bundle" target (mkApp2 (mkConst ``LambekProof.ClosedDeadArmBundle) expected
    (Lean.toExpr sites))
  let .ok data := encodeClosedDeadArmBundleExpect p sites policy
    | throwError "encoding bundle failed"
  checkKexp data policy

private def checkTranslator : MetaM Unit := do
  let nat := mkConst ``Nat
  let invalid : List Lean.Expr := [
    .bvar 0, .lam `x nat (.bvar 1) .default, .letE `x nat (.bvar 0) (.bvar 0) false,
    .fvar ⟨`x⟩, .mvar ⟨`m⟩, .sort (.param `u), .const ``List [.succ (.mvar ⟨`u⟩)],
    .lit (.strVal "x"), .mdata {} nat, .proj ``Prod 2 nat, .proj ``Prod (2^32) nat]
  for e in invalid do
    if (leanExprToKexp e).isOk then throwError "accepted invalid expression {repr e}"
  let pair := Lean.toExpr ((2^100 + 17, 0) : Nat × Nat)
  let proj := Lean.Expr.proj ``Prod 0 pair
  let idFn := mkLambda `x .default nat (.bvar 0)
  let body := mkApp3 (mkConst ``Eq [1]) nat (mkApp idFn (.bvar 0)) (.bvar 1)
  let e := mkForall `n .implicit nat (mkLet `v nat proj body)
  Meta.check e
  let .ok data := leanExprToKexp e policyNoAxioms | throwError "closed binder rejected"
  checkKexp data policyNoAxioms

private def synthetic : MetaM UInt32 := do
  unless quoteRootNames.eraseDups.length == quoteRootNames.length do throwError "duplicate roots"
  for n in quoteRootNames do discard (getConstInfo n)
  checkTranslator
  Meta.check (Lean.toExpr share)
  requireEq "share" (Lean.toExpr share) (mkConst ``share)
  let word : UInt64 := 18446744073709551615
  let quotedWord := (Lean.toExpr (PureOp.const .u64 word)).appArg!
  Meta.check quotedWord
  requireEq "UInt64" quotedWord (Lean.toExpr word)
  let bytes := (List.range 4096).map Nat.toUInt8
  let [decl] := (rich .w64 bytes).statics | throwError "expected one static table"
  let tree := (Lean.toExpr decl).getAppArgs[3]!
  unless tree.approxDepth < 64 do throwError "deep static table {tree.approxDepth}"
  Meta.check tree
  -- The independent flat reference alone needs a large recursion budget.
  withAtLeastMaxRecDepth 20000 do
    requireEq "static declaration bytes" tree (Lean.toExpr bytes)
  for bs in [[], [0, 255], bytes.take 32, bytes.take 33] do
    requireEq "static bytes" (quoteBytes bs) (Lean.toExpr bs)
  for ww in [WordWidth.w32, .w64] do
    let width := mkConst (if ww == .w32 then ``WordWidth.w32 else ``WordWidth.w64)
    let p := rich ww bytes
    checkBundle p (mkApp2 (mkConst ``rich) width tree) policyConstructive
  return tree.approxDepth

run_meta discard synthetic

private def fixture (path : System.FilePath) : MetaM Unit := do
  let text ← IO.FS.readFile path
  let .ok p := LambekText.parseLirt text | throwError "could not parse {path}"
  let .ok decoded := CodecBin.decodeProg (CodecBin.encodeProg p)
    | throwError "LIRB round trip failed for {path}"
  unless p == decoded do throwError "LIRB changed {path}"
  checkBundle decoded (Lean.toExpr p)

/-- Run from the repository root via `run_meta do LambekKexp.QuoteProgTests.runTests (← Lean.getEnv)`. -/
def runTests (env : Environment) : IO Unit := do
  let ctx : Core.Context := { fileName := "QuoteProgTests", fileMap := default }
  let (depth, _) ← synthetic.run'.toIO ctx { env }
  IO.println s!"PASS synthetic w32/w64, 4096 bytes (depth {depth}), {quoteRootNames.length} roots"
  for dir in ["examples/forest_chase", "examples/w32"] do
    let paths := (← System.FilePath.readDir dir).map (·.path) |>.filter (·.extension == some "lirt")
    if paths.isEmpty then throw (IO.userError s!"no LIRT fixtures in {dir}")
    for path in paths.qsort (·.toString < ·.toString) do
      discard <| (fixture path).run'.toIO ctx { env }
      IO.println s!"PASS {path}"

end LambekKexp.QuoteProgTests
