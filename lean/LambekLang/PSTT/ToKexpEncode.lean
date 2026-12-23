import Lean.Elab.Term
import LambekKexp.KexpMerge
import LambekLang.PSTT.ToKexpSupport

namespace LambekLang.PSTT.ToKexp
open Lean LambekKexp LambekKernel.Kexp

abbrev Emit := StateT KexpBuilder (Except String)

private def intern (f : KexpBuilder → KexpBuilder × UInt32) : Emit UInt32 := do
  let (b,i) := f (← get)
  set b
  return i

def nameId (n : Name) : Emit UInt32 := intern (·.addLeanName n)

private def levelId : Level → Emit UInt32
  | .zero => pure 0
  | .param n => do
    let i ← nameId n
    intern (·.addLevel (.param i))
  | .succ u => do
    let i ← levelId u
    intern (·.addLevel (.succ i))
  | .imax u v => do
    let i ← levelId u
    let j ← levelId v
    intern (·.addLevel (.imax i j))
  | .max u v => do
    let i ← levelId u
    let j ← levelId v
    intern (·.addLevel (.max i j))
  | .mvar _ => throw "unresolved universe"

private def tag : BinderInfo → UInt32
  | .default => BinderTag.explicit
  | .implicit => BinderTag.implicit
  | .strictImplicit => BinderTag.strictImplicit
  | .instImplicit => BinderTag.instImplicit

private def node (e : ExprEntry) : Emit UInt32 := intern (·.addExpr e)

def encode : Expr → Emit UInt32
  | .bvar i => node (.bvar i.toUInt64)
  | .sort u => do node (.sort (← levelId u))
  | .const n us => do
    let id ← nameId n
    let ls ← us.mapM levelId
    intern (·.addConst id ls.toArray)
  | .app f x => do node (.app (← encode f) (← encode x))
  | .lam _ t b bi => do node (.lam 0 (tag bi) (← encode t) (← encode b))
  | .forallE _ t b bi => do node (.forallE 0 (tag bi) (← encode t) (← encode b))
  | .letE _ t v b nd => do node (.letE 0 (← encode t) (← encode v) (← encode b) nd)
  | .proj n i x => do node (.proj (← nameId n) i.toUInt32 (← encode x))
  | .mdata _ x => encode x
  | .lit (.natVal n) => intern (·.addLitNat n)
  | _ => throw "open or unsupported CIC expression"

def declare (n : Name) (ty body : Expr) (thm : Bool) : Emit Unit := do
  if ty.hasLooseBVars || body.hasLooseBVars then throw s!"unbound index in {n}"
  let i ← nameId n
  let t ← encode ty
  let v ← encode body
  modify fun b => if thm then b.addThm i t v else b.addDefn i t v

/- Quote small optional extensions at build time. The runtime emitter needs
no elaborator, environment, paths or access to the prelude generator. The
boundary below consists of roots already exported by mf-init-base. -/
private def imports : List Name :=
  [`Nonempty, `Nonempty.intro, `Prod.mk, `Eq, `Eq.refl, `Eq.subst, `Eq.symm, `Eq.trans, `Eq.mpr, `Eq.ndrec, `congrArg, `id,
   `rfl, `Or.elim, `False.elim, `absurd, `And.left, `And.right, `Iff.mp, `Iff.mpr,
   `Decidable.byCases, `instDecidableAnd, `instDecidableOr, `instDecidableNot,
   `forall_prop_decidable, `Nat.le_trans, `Nat.lt_trans, `Nat.le_succ, `Nat.not_lt_zero,
   `Nat.le_refl, `Nat.zero_le, `Nat.succ_sub_succ_eq_sub, `Nat.decLt, `Nat.decLe, `Nat.decEq,
   `Nat.lt_of_le_of_lt, `Nat.lt_of_lt_of_le, `Nat.le_add_right, `Nat.le_add_left,
   `Nat.not_lt_of_le, `Nat.sub_le, `Nat.add_comm, `Nat.add_assoc, `Nat.mul_comm, `Nat.mul_add,
   `Nat.add_le_add_left, `Nat.add_le_add_right, `Nat.add_lt_add_left, `Nat.add_lt_add_right,
   `Nat.succ_le_of_lt, `Nat.lt_of_succ_le, `Nat.lt_irrefl, `Nat.zero_lt_succ, `Nat.le_antisymm,
   `Nat.div, `Nat.mod, `Nat.shiftLeft, `Nat.shiftRight, `Nat.mod_lt,
   `Int.decLe, `Int.decLt, `Int.ediv, `Int.tdiv, `Int.mul,
   `Int8.decLt, `Int8.decLe, `UInt32.decLt, `UInt64.decLe, `Bool.decEq, `List.length,
   `UInt32.add, `UInt32.sub, `UInt32.mul, `UInt32.ofNat, `UInt32.toNat,
   `UInt64.add, `UInt64.sub, `UInt64.mul, `UInt64.ofNat, `UInt64.toNat,
   `ite, `Option.getD, `Prod.fst, `Prod.snd, `Unit.unit, `Quot.lift, `Quot.mk]

private def visit (env : Environment) (fuel : Nat) (n : Name) (seen : NameSet)
    (base : Bool) : Emit NameSet := do
  match fuel with
  | 0 => throw s!"dependency depth exceeded at {n}"
  | f+1 =>
    if seen.contains n then return seen
    let some ci := env.find? n | throw s!"missing constant {n}"
    if ci.isUnsafe then throw s!"invalid safety at {n}"
    let mut seen := seen.insert n
    match ci with
    | .ctorInfo c => return ← visit env f c.induct seen base
    | .recInfo r =>
      let [family] := r.all | throw s!"unexpected mutual recursor {n}"
      return ← visit env f family seen base
    | .quotInfo _ => if base then return seen
    | _ => pure ()
    let mut deps := ci.type.getUsedConstants
    let mut ctors := #[]
    if let .inductInfo ind := ci then
      unless ind.all == [n] do throw s!"unexpected mutual inductive {n}"
      for ctor in ind.ctors do
        let some info := env.find? ctor | throw s!"missing constructor {ctor}"
        deps := deps ++ info.type.getUsedConstants
        ctors := ctors.push (ctor,info.type)
    let body := ci.value? (allowOpaque := true)
    if let some v := body then deps := deps ++ v.getUsedConstants
    for d in deps do seen ← visit env f d seen base
    if base then return seen
    let id ← nameId n
    let us := (← ci.levelParams.mapM nameId).toArray
    let t ← encode ci.type
    match ci with
    | .inductInfo ind =>
      let cs ← ctors.mapM fun (ctor,ty) => do pure (← nameId ctor, ← encode ty)
      let fl : UInt32 :=
        (if ind.isImpredicative then InductFlags.isImpredicative else 0) |||
        (if ind.isK then InductFlags.isK else 0) |||
        (if ind.hasProjections then InductFlags.hasProjections else 0) |||
        (if ind.hasEta then InductFlags.hasEta else 0) |||
        (if ind.hasLargeElim then InductFlags.hasLargeElim else 0)
      modify (·.addInduct ⟨id,t,cs,fl⟩ #[] ind.numParams.toUInt32 us)
    | .quotInfo _ =>
      unless n == `Quot do throw s!"unexpected primitive {n}"
      modify (·.addQuot t us)
    | .axiomInfo _ =>
      unless n == `propext || n == `Quot.sound do throw s!"forbidden dependency {n}"
      modify (·.addAxiom id t us)
    | .defnInfo d =>
      let v ← encode d.value
      let hint := match d.hints with
        | .opaque => hintOpaque
        | .abbrev => hintAbbrev
        | .regular _ => hintRegular
      modify (·.addDefn id t v us hint safetySafe d.hints.getHeightEx)
    | .thmInfo th =>
      let v ← encode th.value
      modify (·.addThm id t v us)
    | _ => throw s!"unexpected declaration {n}"
    return seen

private def bundle (env : Environment) (roots : List Name) : Emit Unit := do
  let mut seen := {}
  for n in imports do seen ← visit env 512 n seen true
  for n in roots do seen ← visit env 512 n seen false

private def unpack (s : String) : ByteArray :=
  s.foldl (fun b c => b.push c.toNat.toUInt8) (ByteArray.emptyWithCapacity (s.utf8ByteSize / 2))

elab "psttSlice%[" ns:ident,* "]" : term => do
  let roots := ns.getElems.toList.map (·.getId)
  match bundle (← getEnv) roots .init with
  | .error msg => throwError "{msg}"
  | .ok (_,b) =>
    let policy := if roots.contains `Quot.sound then policyConstructive
      else if roots.contains `propext then policyStrictPropext else policyNoAxioms
    if policy == policyNoAxioms && b.decls.any (·.kind == DeclKind.ax) then
      throwError "nonconstructive dependency in standalone support"
    let bytes := b.finish policy
    return mkApp (mkConst ``unpack) (mkStrLit (String.ofList
      (bytes.data.toList.map fun x => Char.ofNat (256 + x.toNat))))

def nonemptySlice : ByteArray := psttSlice%[LambekLang.PSTT.Support.mapNonempty, LambekLang.PSTT.Support.prodNonempty]
def subobjSlice : ByteArray := psttSlice%[Subtype, Subtype.mk, Subtype.val, Subtype.property, Subtype.eq]

def propExtSlice : ByteArray := psttSlice%[propext]
def funExtSlice : ByteArray := psttSlice%[propext, Quot, Quot.sound, LambekLang.PSTT.Support.funExt]
def orderSlice : ByteArray := psttSlice%[LambekLang.PSTT.Support.leTrans,
  LambekLang.PSTT.Support.ltTrans, LambekLang.PSTT.Support.leLt, LambekLang.PSTT.Support.ltLe,
  of_decide_eq_true, decide_eq_true]
def intSlice : ByteArray := psttSlice%[Int.decEq, Int.toNat, Int.emod, Int.tmod,
  Int.shiftLeft, Int.shiftRight]
def decisionSlice : ByteArray := psttSlice%[instDecidableEqList, Option.instDecidableEq,
  instDecidableEqProd, instDecidableEqPUnit, instDecidableIff]
def wordArithSlice : ByteArray := psttSlice%[
  LambekLang.PSTT.Support.natLtAddOne,
  LambekLang.PSTT.Support.natSubOneLt, LambekLang.PSTT.Support.natLeSubOneOfLt,
  LambekLang.PSTT.Support.natSubLtSubLeft, LambekLang.PSTT.Support.natSubLtSubRight,
  LambekLang.PSTT.Support.natSubLeSubLeft, LambekLang.PSTT.Support.natSubLeSubRight,
  LambekLang.PSTT.Support.u64AddToNatEq, LambekLang.PSTT.Support.u64SubToNatEq,
  LambekLang.PSTT.Support.u32AddToNatEq, LambekLang.PSTT.Support.u32SubToNatEq,
  LambekLang.PSTT.Support.u64NeZeroPos, LambekLang.PSTT.Support.u32NeZeroPos]

end LambekLang.PSTT.ToKexp
