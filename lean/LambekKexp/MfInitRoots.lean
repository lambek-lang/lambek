import Lean
import LambekKexp.KexpEmit
import LambekKexp.MfInitBase

/-! After building LambekKexp.MfInitBase, run from the repository root with
    lake env lean --run lean/LambekKexp/MfInitRoots.lean

The normal module dumper adds certificate-specific roots. Standalone proofs
use only the ordered closure below. Keep the host serializer outside it. -/
namespace LambekKexp.MfInitRoots
open Lean LambekKernel.Kexp

private def words : List Name := [`UInt8, `UInt16, `UInt32, `UInt64]

private def signedRoots : List Name :=
  [`Int8, `Int16, `Int32, `Int64].flatMap fun w =>
    let unsigned := "U" ++ w.toString
    [w, .mkSimple ("instDecidableEq" ++ w.toString), (Name.mkSimple unsigned).str ("to" ++ w.toString)] ++
    ["ofNat", "toInt", "of" ++ unsigned, "to" ++ unsigned, "minValue", "maxValue",
     "neg", "add", "sub", "mul", "lt", "le", "decEq", "decLt", "decLe"].map w.str

-- Lean synthesizes forall_prop_decidable with a constant predicate for implication.
private def decisionRoots : List Name :=
  [``instDecidableEqNat, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``instDecidableEqBool, ``Bool.decEq,
   ``instDecidableEqUInt32, ``UInt32.decEq, ``UInt32.decLt, ``UInt32.decLe,
   ``instDecidableEqUInt64, ``UInt64.decEq, ``UInt64.decLt, ``UInt64.decLe,
   ``instDecidableAnd, ``instDecidableOr, ``instDecidableNot, ``forall_prop_decidable]

private def initRoots : List Name :=
  [``Nat, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd,
   ``Nat.beq, ``Nat.ble, ``Nat.shiftLeft, ``Nat.shiftRight, ``Bool, ``List, ``Option,
   ``Int, ``Int.add, ``Int.sub, ``Int.mul, ``Int.ediv, ``Int.tdiv, ``Eq, ``Iff, ``And,
   ``Or, ``Exists, ``True, ``False, ``Not, ``Decidable.byCases, ``ite, ``Array, ``String,
   ``Prod, ``Prod.mk, ``Prod.fst, ``Prod.snd, ``Eq.subst, ``Nonempty, ``Nonempty.intro,
   ``And.left, ``And.right, ``Exists.elim, ``Iff.mp, ``Iff.mpr,
   ``ByteArray, ``eagerReduce] ++ decisionRoots ++ signedRoots ++ words.flatMap fun w =>
    w :: ["ofNat", "add", "sub", "mul", "toNat"].map w.str

private def proofRoots : List Name :=
  [``Nat.lt_of_le_of_lt, ``Nat.lt_of_lt_of_le, ``Nat.le_trans, ``Nat.lt_trans,
   ``Nat.le_add_right, ``Nat.le_add_left, ``Nat.add_le_add_left, ``Nat.add_le_add_right,
   ``Nat.add_lt_add_left, ``Nat.add_lt_add_right, ``Nat.succ_le_of_lt, ``Nat.lt_of_succ_le,
   ``Nat.lt_irrefl, ``Nat.not_lt_of_le, ``Nat.not_lt_zero, ``Nat.zero_lt_succ,
   ``Nat.le_refl, ``Nat.le_antisymm, ``Nat.zero_le, ``Nat.sub_le, ``Nat.add_comm,
   ``Nat.add_assoc, ``Nat.mul_comm, ``Nat.mul_add, ``List.length, ``List.append,
   ``List.take, ``List.drop, ``List.set, ``List.take_append_drop,
   ``List.Perm, ``List.Perm.refl, ``List.Perm.symm,
   ``MfInitBase.Nat.div_le_self, ``MfInitBase.Nat.mod_le,
   ``MfInitBase.ite_pos, ``MfInitBase.ite_neg,
   ``MfInitBase.Nat.add_sub_cancel, ``MfInitBase.Nat.sub_add_cancel,
   ``MfInitBase.Nat.div_lt_of_lt, ``MfInitBase.Nat.div_lt_self, ``MfInitBase.Nat.bsearch_mid,
   ``MfInitBase.Nat.mod_lt, ``MfInitBase.Nat.lt_add_right, ``MfInitBase.Nat.le_of_lt,
   ``MfInitBase.Nat.succ_le_of_lt, ``MfInitBase.Nat.lt_irrefl, ``MfInitBase.Nat.not_lt_of_le,
   ``MfInitBase.Nat.eq_of_le_of_le, ``MfInitBase.UInt32.toNat_lt, ``MfInitBase.UInt64.toNat_lt,
   ``MfInitBase.UInt32.toNat_ofNat_le, ``MfInitBase.UInt64.toNat_ofNat_le,
   ``MfInitBase.UInt32.toNat_ofNat_eq, ``MfInitBase.UInt64.toNat_ofNat_eq,
   ``MfInitBase.UInt32.shr_toNat_le, ``MfInitBase.UInt64.shr_toNat_le,
   ``MfInitBase.UInt32.div_toNat_le, ``MfInitBase.UInt64.div_toNat_le, ``MfInitBase.UInt64.shr_one_eq,
   ``MfInitBase.UInt32.toNat_ofUInt64_le, ``MfInitBase.UInt32.toNat_ofUInt64_eq,
   ``MfInitBase.UInt64.toNat_ofUInt32_eq,
   ``MfInitBase.Seq.getElem?, ``MfInitBase.Seq.getD, ``MfInitBase.Seq.nil_append,
   ``MfInitBase.Seq.append_nil, ``MfInitBase.Seq.append_assoc, ``MfInitBase.Seq.length_append,
   ``MfInitBase.Seq.length_set, ``MfInitBase.Seq.getElem?_set_eq, ``MfInitBase.Seq.getElem?_set_ne,
   ``MfInitBase.Seq.getD_set_eq, ``MfInitBase.Seq.getD_set_ne] ++
  words.flatMap fun w => ["div", "mod", "shr", "shl"].map ((`LambekKexp.MfInitBase ++ w).str ·)

-- The serializer uses the same level and binder tags as HolPrelude.
private abbrev Emit := StateT KexpBuilder (Except String)

private def putId (f : KexpBuilder → KexpBuilder × UInt32) : Emit UInt32 := do
  let (b, i) := f (← get)
  set b
  return i

private def nameId (n : Name) : Emit UInt32 := putId (·.addLeanName n)

private def level : Level → Emit UInt32
  | .zero => pure 0
  | .param n => do
    let i ← nameId n
    putId (·.addLevel (.param i))
  | .succ u => do
    let i ← level u
    putId (·.addLevel (.succ i))
  | .imax u v => do
    let i ← level u
    let j ← level v
    putId (·.addLevel (.imax i j))
  | .max u v => do
    let i ← level u
    let j ← level v
    putId (·.addLevel (.max i j))
  | .mvar _ => throw "unresolved universe"

private def tag : BinderInfo → UInt32
  | .default => BinderTag.explicit
  | .implicit => BinderTag.implicit
  | .strictImplicit => BinderTag.strictImplicit
  | .instImplicit => BinderTag.instImplicit

private def node (e : ExprEntry) : Emit UInt32 := putId (·.addExpr e)

private def expr : Expr → Emit UInt32
  | .bvar i => node (.bvar i.toUInt64)
  | .sort u => do node (.sort (← level u))
  | .const n us => do
    let i ← nameId n
    let ls ← us.mapM level
    putId (·.addConst i ls.toArray)
  | .app f x => do node (.app (← expr f) (← expr x))
  | .lam _ t b bi => do node (.lam 0 (tag bi) (← expr t) (← expr b))
  | .forallE _ t b bi => do node (.forallE 0 (tag bi) (← expr t) (← expr b))
  | .letE _ t v b nd => do node (.letE 0 (← expr t) (← expr v) (← expr b) nd)
  | .proj n i x => do node (.proj (← nameId n) i.toUInt32 (← expr x))
  | .mdata _ x => do node (.mdata (← expr x))
  | .lit (.natVal n) => putId (·.addLitNat n)
  | .lit (.strVal s) => putId (·.addLitStr s)
  | _ => throw "open expression in prelude"

private def lookup (env : Environment) (n : Name) : Emit ConstantInfo := do
  let some ci := env.find? n | throw s!"missing declaration {n}"
  if ci.isUnsafe then throw s!"invalid safety for {n}"
  return ci

private def emit (env : Environment) (ci : ConstantInfo) : Emit Unit := do
  let n ← nameId ci.name
  let t ← expr ci.type
  let us := (← ci.levelParams.mapM nameId).toArray
  match ci with
  | .inductInfo ind =>
    let mut ctors := #[]
    for c in ind.ctors do
      ctors := ctors.push (← nameId c, ← expr (← lookup env c).type)
    let fl : UInt32 :=
      (if ind.isImpredicative then InductFlags.isImpredicative else 0) |||
      (if ind.isK then InductFlags.isK else 0) |||
      (if ind.hasProjections then InductFlags.hasProjections else 0) |||
      (if ind.hasEta then InductFlags.hasEta else 0) |||
      (if ind.hasLargeElim then InductFlags.hasLargeElim else 0)
    modify (·.addInduct ⟨n,t,ctors,fl⟩ #[] ind.numParams.toUInt32 us)
  | .defnInfo d =>
    unless d.safety == .safe do throw s!"invalid safety for {ci.name}"
    let hint := match d.hints with
      | .opaque => hintOpaque
      | .abbrev => hintAbbrev
      | .regular _ => hintRegular
    let v ← expr d.value
    modify (·.addDefn n t v us hint safetySafe d.hints.getHeightEx)
  | .thmInfo th =>
    let v ← expr th.value
    modify (·.addThm n t v us)
  | .opaqueInfo op =>
    let v ← expr op.value
    modify (·.addOpaque n t v us)
  | _ => throw s!"unexpected primitive {ci.name}"

-- Constructors and recursors share their family's declaration row. Visit
-- constructor signatures before emitting that row, skipping self references.
private def visit (env : Environment) : Nat → Name → NameSet → Emit NameSet
  | 0, n, _ => throw s!"dependency depth exceeded at {n}"
  | depth+1, n, seen => do
    if seen.contains n then return seen
    let ci ← lookup env n
    let mut seen := seen.insert n
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .ctorInfo c => return ← visit env depth c.induct seen
    | .recInfo r =>
      let [family] := r.all | throw s!"unexpected mutual recursor {n}"
      return ← visit env depth family seen
    | .inductInfo ind =>
      unless ind.all == [n] do throw s!"unexpected mutual inductive {n}"
      for c in ind.ctors do
        deps := deps ++ (← lookup env c).type.getUsedConstants
    | _ =>
      let some v := ci.value? (allowOpaque := true) | throw s!"missing body for {n}"
      deps := deps ++ v.getUsedConstants
    for dep in deps do
      seen ← visit env depth dep seen
    emit env ci
    return seen

private def build (env : Environment) : Emit NameSet := do
  let mut seen := {}
  for n in initRoots ++ proofRoots do
    seen ← visit env 1024 n seen
  return seen

def generate : CoreM ByteArray := do
  let env ← getEnv
  let (seen, b) ← match build env .init with
    | .ok result => pure result
    | .error msg => throwError "{msg}"
  -- Also audit private helpers and generated declarations outside the exported closure.
  let some idx := env.getModuleIdx? `LambekKexp.MfInitBase | throwError "missing MfInitBase"
  let names := env.header.moduleData[idx.toNat]!.constNames
  for n in names.foldl NameSet.insert seen do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "{n} depends on {deps}"
  IO.println s!"{b.decls.size} declarations, {seen.size} closure constants, {names.size} module constants checked"
  return b.finish policyNoAxioms
end LambekKexp.MfInitRoots

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `LambekKexp.MfInitBase}] {}
  let data ← LambekKexp.MfInitRoots.generate.toIO'
    {fileName := "MfInitRoots", fileMap := default} {env}
  IO.FS.createDirAll "build"
  let path := "build/mf-init-base.kexp"
  IO.FS.writeBinFile path data
  for backend in ["native", "llvm"] do
    let kernel := s!".lake/build/bin/lambek-kernel-olean-{backend}"
    let child ← IO.Process.spawn {cmd := kernel, args := #["--kexp", path, "--policy", "none"]}
    let rc ← child.wait
    unless rc == 0 do throw (IO.userError s!"{kernel} exited with status {rc}")
    IO.println s!"{backend} accepted {data.size} bytes under --policy none"
