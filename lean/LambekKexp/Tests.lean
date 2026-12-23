import LambekKexp.KexpMerge

namespace LambekKexp.Tests
open LambekKernel LambekKernel.Kexp LambekStd

private def accepted (data : ByteArray) : Bool :=
  (LambekKernel.parseKexp (RoBytes.ofByteArray data)).isSome

private def idProp (builder : KexpBuilder) : KexpBuilder :=
  let (builder, name) := builder.addLeanName `id_prop
  let (builder, predName) := builder.addLeanName `P
  let (builder, prop) := builder.addExpr (.sort 0)
  let (builder, bound) := builder.addExpr (.bvar 0)
  let (builder, outer) := builder.addExpr (.bvar 1)
  let (builder, arrow) := builder.addExpr (.forallE 0 BinderTag.explicit bound outer)
  let (builder, type) := builder.addExpr (.forallE predName BinderTag.explicit prop arrow)
  let (builder, identity) := builder.addExpr (.lam 0 BinderTag.explicit bound bound)
  let (builder, proof) := builder.addExpr (.lam predName BinderTag.explicit prop identity)
  builder.addThm name type proof

private def headerTest : Bool := Id.run do
  let empty := KexpBuilder.init.finish policyStdAxioms
  unless accepted empty && empty.size == headerSize + nameRecSize + levelRecSize do return false
  let builder := idProp .init
  let parent := 0x87654321fedcba98
  let data := builder.finish policyNoAxioms parent
  let src := RoBytes.ofByteArray data
  let some layout := KexpParse.sections src | return false
  return accepted data && layout.nd == 1 && layout.nn == 3 && layout.nl == 1 && layout.ne == 7 &&
    src.readU32LE layout.decls == DeclKind.thm && src.readU32LE 8 == policyNoAxioms &&
    src.readU32LE 12 == hasParentHash && src.readU64LE 48 == parent &&
    src.readU64LE 40 == 0x6d6a8661aa0d1d65 && src.readU64LE 56 == src.len - 64

#guard headerTest

private def initDecls (builder : KexpBuilder) : KexpBuilder :=
  let (builder, nat) := builder.addLeanName `Nat
  let (builder, zero) := builder.addLeanName `Nat.zero
  let (builder, succ) := builder.addLeanName `Nat.succ
  let (builder, one) := builder.addLevel (.succ 0)
  let (builder, type) := builder.addExpr (.sort one)
  let (builder, natRef) := builder.addConst nat
  let (builder, succType) := builder.addExpr (.forallE 0 0 natRef natRef)
  let (builder, univ) := builder.addLeanName `u
  let (builder, level) := builder.addLevel (.param univ)
  let (builder, eq) := builder.addLeanName `Eq
  let (builder, refl) := builder.addLeanName `Eq.refl
  let (builder, alpha) := builder.addLeanName `α
  let (builder, elem) := builder.addLeanName `a
  let (builder, relName) := builder.addLeanName `r
  let (builder, sort) := builder.addExpr (.sort level)
  let (builder, prop) := builder.addExpr (.sort 0)
  let (builder, bound) := builder.addExpr (.bvar 0)
  let (builder, outer) := builder.addExpr (.bvar 1)
  let (builder, pred) := builder.addExpr (.forallE elem 0 outer prop)
  let (builder, relation) := builder.addExpr (.forallE elem 0 bound pred)
  let (builder, eqType) := builder.addExpr (.forallE alpha BinderTag.implicit sort relation)
  let (builder, eqRef) := builder.addConst eq #[level]
  let (builder, eqAlpha) := builder.addExpr (.app eqRef outer)
  let (builder, eqLeft) := builder.addExpr (.app eqAlpha bound)
  let (builder, eqSelf) := builder.addExpr (.app eqLeft bound)
  let (builder, reflBody) := builder.addExpr (.forallE elem 0 bound eqSelf)
  let (builder, reflType) := builder.addExpr (.forallE alpha BinderTag.implicit sort reflBody)
  let (builder, quotBody) := builder.addExpr (.forallE relName 0 relation sort)
  let (builder, quotType) := builder.addExpr (.forallE alpha BinderTag.implicit sort quotBody)
  let builder := builder.addInduct ⟨nat, type, #[(zero, natRef), (succ, succType)], 0⟩
  let builder := builder.addInduct ⟨eq, eqType, #[(refl, reflType)], 0⟩ (numParams := 2) (lparams := #[univ])
  builder.addQuot quotType #[univ]

private def externalTarget : Bool := Id.run do
  let (builder, name) := (idProp .init).addLeanName `LambekProof.ClosedDeadArmBundle
  let (builder, ref) := builder.addConst name
  let (builder, arg) := builder.addLitNat (2^80 + 17)
  let (builder, target) := builder.addExpr (.app ref arg)
  let data := encodeExpect policyConstructive builder target
  let src := RoBytes.ofByteArray data
  let some layout := KexpParse.sections src | return false
  let decl := layout.decls
  let pos := layout.names + 16 * (src.readU32LE (decl+4)).toUInt64
  let label := src.slice (64 + (src.readU32LE (pos+8)).toUInt64) (src.readU32LE (pos+12)).toUInt64
  return accepted data && layout.nd == 1 && src.readU32LE decl == DeclKind.ax &&
    src.readU32LE (decl+12) == 0 && src.readU32LE (decl+16) == target &&
    src.readU32LE pos == NameTag.str && src.readU32LE (pos+4) == 0 && label.data == "_expect".toUTF8

#guard externalTarget

private def shifted (builder : KexpBuilder) : KexpBuilder :=
  let (builder, _) := builder.addLevel (.max 0 0)
  idProp builder

private def extras (builder : KexpBuilder) : KexpBuilder :=
  let (builder, nat) := builder.addLeanName `Nat
  let (builder, eq) := builder.addLeanName `Eq
  let (builder, refl) := builder.addLeanName `Eq.refl
  let (builder, quot) := builder.addLeanName `Quot
  let (builder, theoremName) := builder.addLeanName `large_refl
  let (builder, defName) := builder.addLeanName `small
  let (builder, opaqueName) := builder.addLeanName `large
  let (builder, numeric) := builder.addLeanName (.num (.num `test (2^64-1)) (2^96+1))
  let (builder, tree) := builder.addLeanName `Tree
  let (builder, leaf) := builder.addLeanName `Tree.leaf
  let (builder, forest) := builder.addLeanName `Forest
  let (builder, nil) := builder.addLeanName `Forest.nil
  let (builder, cons) := builder.addLeanName `Forest.cons
  let (builder, univ) := builder.addLeanName `v
  let (builder, one) := builder.addLevel (.succ 0)
  let (builder, param) := builder.addLevel (.param univ)
  let (builder, maxLevel) := builder.addLevel (.max one param)
  let (builder, imaxLevel) := builder.addLevel (.imax param maxLevel)
  let (builder, _) := builder.addConst quot #[imaxLevel]
  let (builder, natRef) := builder.addConst nat
  let (builder, eqRef) := builder.addConst eq #[one]
  let (builder, reflRef) := builder.addConst refl #[one]
  let (builder, _) := builder.addLitNat 0
  let (builder, small) := builder.addLitNat (2^63-1)
  let (builder, _) := builder.addLitNat (2^63)
  let (builder, large) := builder.addLitNat (2^140 + 2^67 + 7)
  let (builder, _) := builder.addLitStr "λ→🐈"
  let (builder, _) := builder.addLitByteArray [0xff, 0x80, 0, 7].toByteArray
  let (builder, _) := builder.addExpr (.bvar (2^46+5))
  let (builder, eqNat) := builder.addExpr (.app eqRef natRef)
  let (builder, eqLeft) := builder.addExpr (.app eqNat large)
  let (builder, target) := builder.addExpr (.app eqLeft large)
  let (builder, reflNat) := builder.addExpr (.app reflRef natRef)
  let (builder, proof) := builder.addExpr (.app reflNat large)
  let (builder, annotated) := builder.addExpr (.mdata proof)
  let (builder, bound) := builder.addExpr (.bvar 0)
  let (builder, value) := builder.addExpr (.letE defName natRef small bound false)
  let (builder, type) := builder.addExpr (.sort one)
  let (builder, treeRef) := builder.addConst tree #[param]
  let (builder, forestRef) := builder.addConst forest #[param]
  let (builder, leafType) := builder.addExpr (.forallE 0 0 natRef treeRef)
  let (builder, tail) := builder.addExpr (.forallE 0 0 forestRef forestRef)
  let (builder, consType) := builder.addExpr (.forallE 0 0 treeRef tail)
  let (builder, _) := builder.addExpr (.proj tree 3 bound)
  let builder := builder.addThm theoremName target annotated
  let builder := builder.addDefn defName natRef value (height := 12)
  let builder := builder.addOpaque opaqueName natRef large
  let builder := builder.addAxiom numeric natRef
  builder.addInduct ⟨tree, type, #[(leaf, leafType)], 0⟩ #[⟨forest, type, #[(nil, forestRef), (cons, consType)], 0⟩]
    (lparams := #[univ])

private def base := initDecls .init
private def delta := extras (shifted .init)
private def repeated := extras (initDecls (shifted .init))

#guard accepted (base.finish policyStdAxioms)
#guard accepted (delta.finish policyConstructive)
#guard accepted (repeated.finish policyAllowAll)

private def withNames (builder : KexpBuilder) (names : Array Lean.Name) : KexpBuilder :=
  names.foldl (fun acc name => (acc.addLeanName name).1) builder

private def expected : KexpBuilder :=
  let builder := withNames base #[`Nat.rec, `Eq.rec, `Quot.mk, `Quot.lift, `Quot.ind]
  withNames (extras (shifted builder)) #[`Tree.rec, `Forest.rec]

private def mergeTest (input : KexpBuilder) : Bool := Id.run do
  let left := base.finish policyStdAxioms
  let right := input.finish policyAllowAll 17
  let .ok data := mergeKexp left right policyConstructive | return false
  let src := RoBytes.ofByteArray data
  let some layout := KexpParse.sections src | return false
  let .ok twice := mergeKexp data right policyConstructive | return false
  let .ok repacked := mergeKexp data (KexpBuilder.init.finish policyStdAxioms) policyConstructive
    | return false
  return accepted data && layout.nd == 9 && src.readU32LE 8 == policyConstructive &&
    src.readU32LE 12 == 0 && src.readU64LE 48 == 0 && data == expected.finish policyConstructive &&
    accepted twice && twice == repacked

#guard mergeTest delta
#guard mergeTest repeated

private def conflict (name : Lean.Name) : Bool :=
  let (builder, id) := KexpBuilder.init.addLeanName name
  let (builder, type) := builder.addExpr (.sort 0)
  let input := (builder.addAxiom id type).finish policyStdAxioms
  accepted input && (mergeKexp (repeated.finish policyStdAxioms) input policyStdAxioms).toOption.isNone

#guard #[`id_prop, `Nat, `Nat.zero, `Eq.refl, `Nat.rec, `Quot, `Quot.mk, `Quot.lift, `Quot.ind,
  `Forest, `Forest.cons, `Forest.rec, `Tree.rec].all conflict

private def definition (value : Nat) (height : UInt32) : ByteArray :=
  let (builder, name) := KexpBuilder.init.addLeanName `number
  let (builder, nat) := builder.addLeanName `Nat
  let (builder, type) := builder.addConst nat
  let (builder, body) := builder.addLitNat value
  (builder.addDefn name type body (height := height)).finish policyStdAxioms

private def sameKindConflicts : Bool :=
  let initial := definition 1 1
  let changedBody := definition 2 1
  let changedHint := definition 1 2
  let (builder, nat) := KexpBuilder.init.addLeanName `Nat
  let (builder, one) := builder.addLevel (.succ 0)
  let (builder, type) := builder.addExpr (.sort one)
  let noCtors := (builder.addInduct ⟨nat, type, #[], 0⟩).finish policyStdAxioms
  accepted initial && accepted changedBody && accepted changedHint && accepted noCtors &&
    (mergeKexp initial changedBody 0).toOption.isNone &&
    (mergeKexp initial changedHint 0).toOption.isNone &&
    (mergeKexp (base.finish 0) noCtors 0).toOption.isNone

#guard sameKindConflicts

private def rejectsInvalid : Bool :=
  let data := base.finish policyStdAxioms
  let corrupt := data.set! Header.sliceHash (data[Header.sliceHash]! ^^^ 1)
  let malformed := (KexpBuilder.init.addExpr (.app 0 0)).1.finish policyStdAxioms
  (mergeKexp corrupt data 0).toOption.isNone && (mergeKexp data corrupt 0).toOption.isNone &&
    (mergeKexp data malformed 0).toOption.isNone && (mergeKexp data data 5).toOption.isNone

#guard rejectsInvalid

end LambekKexp.Tests
