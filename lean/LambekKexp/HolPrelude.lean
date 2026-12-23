import Lean.Elab.Term
import LambekKexp.KexpMerge

/-! A closed CIC interpretation of HOL. The declarations in Hol are quoted
during elaboration. The article compiler only runs the serializer, never the
choice functions. Keep the dependency list explicit and reject missing edges. -/
namespace Hol

def Bool := Prop
def Fun (A B : Type) := A → B
def eq (A : Type) := @Eq A
def imp (p q : Prop) := p → q
def all (A : Type) (p : A → Prop) := ∀ x, p x

theorem boolNE : Nonempty Prop := ⟨True⟩
theorem funNE (A B : Type) (h : Nonempty B) : Nonempty (A → B) :=
  ⟨fun _ => Classical.choice h⟩

theorem funext (A B : Type) (f g : A → B) (h : ∀ x, f x = g x) : f = g :=
  let R := fun u v : A → B => ∀ x, u x = v x
  let eval := fun (q : Quot R) (x : A) => Quot.lift (fun u => u x) (fun _ _ e => e x) q
  congrArg eval (Quot.sound (r := R) h)

theorem antisym (p q : Prop) (qp : q → p) (pq : p → q) : p = q :=
  propext ⟨pq, qp⟩

theorem subtypeNE (A : Type) (p : A → Prop) (h : Exists p) : Nonempty (Subtype p) :=
  Exists.rec (motive := fun _ => Nonempty (Subtype p)) (fun x hx => ⟨⟨x, hx⟩⟩) h

-- Keep the host definitions executable by factoring out the choice map.
-- The KEXP specializations below supply precisely Classical.choice.{1}.
def pickWith (choose : {X : Type} → Nonempty X → X) (A : Type) (p : A → Prop) (h : Exists p) : A :=
  (choose (subtypeNE A p h)).val

local notation "pick" => pickWith (@Classical.choice)

theorem pick_spec (A : Type) (p : A → Prop) (h : Exists p) : p (pick A p h) :=
  (Classical.choice (subtypeNE A p h)).property

theorem pick_eq (p q : Prop → Prop) (e : p = q) :
    ∀ h k, pick Prop p h = pick Prop q k :=
  Eq.rec (motive := fun r _ => ∀ h k, pick Prop p h = pick Prop r k)
    (fun _ _ => Eq.refl _) e

-- Diaconescu on the two predicates {True} ∪ p and {False} ∪ p.
theorem em (p : Prop) : p ∨ ¬p :=
  let u := fun x : Prop => x = True ∨ p
  let v := fun x : Prop => x = False ∨ p
  have a : Exists u := ⟨True, Or.inl (Eq.refl _)⟩
  have b : Exists v := ⟨False, Or.inl (Eq.refl _)⟩
  have collapse : p → pick Prop u a = pick Prop v b := fun hp =>
    pick_eq u v (funext Prop Prop u v (fun _ =>
      antisym _ _ (fun _ => Or.inr hp) (fun _ => Or.inr hp))) a b
  Or.rec (motive := fun _ => p ∨ ¬p) (fun ht =>
    Or.rec (motive := fun _ => p ∨ ¬p) (fun hf =>
      Or.inr (fun hp => Eq.mp (Eq.trans (Eq.symm ht) (Eq.trans (collapse hp) hf)) True.intro))
      Or.inl (pick_spec Prop v b)) Or.inl (pick_spec Prop u a)

theorem selectable (A : Type) (h : Nonempty A) (p : A → Prop) :
    ∃ x, Exists p → p x :=
  Or.rec (motive := fun _ => ∃ x, Exists p → p x)
    (fun e => ⟨pick A p e, fun _ => pick_spec A p e⟩)
    (fun n => ⟨Classical.choice h, fun e => False.elim (n e)⟩) (em (Exists p))

def selectWith (choose : {X : Type} → Nonempty X → X) (A : Type) (h : Nonempty A) (p : A → Prop) : A :=
  pickWith choose A (fun x => Exists p → p x) (selectable A h p)

local notation "select" => selectWith (@Classical.choice)

theorem select_spec (A : Type) (h : Nonempty A) (p : A → Prop) (x : A) (hx : p x) :
    p (select A h p) :=
  pick_spec A (fun y => Exists p → p y) (selectable A h p) ⟨x, hx⟩

def typedef (A : Type) (p : A → Prop) := Subtype p
def rep (A : Type) (p : A → Prop) (a : typedef A p) : A := a.val
def absWith (choose : {X : Type} → Nonempty X → X) (A : Type) (p : A → Prop) (h : Exists p) (r : A) : typedef A p :=
  selectWith choose _ (subtypeNE A p h) (fun a => rep A p a = r)

local notation "abs" => absWith (@Classical.choice)

theorem abs_rep (A : Type) (p : A → Prop) (h : Exists p) (a : typedef A p) :
    abs A p h (rep A p a) = a :=
  let b := abs A p h (rep A p a)
  have e : b.val = a.val :=
    select_spec _ (subtypeNE A p h) (fun z => rep A p z = rep A p a) a (Eq.refl _)
  have aux : ∀ (x y : A), x = y → ∀ hx hy, (Subtype.mk x hx : Subtype p) = ⟨y, hy⟩ :=
    fun x _ he => Eq.rec (motive := fun y _ =>
      ∀ hx hy, (Subtype.mk x hx : Subtype p) = ⟨y, hy⟩) (fun _ _ => Eq.refl _) he
  aux _ _ e b.property a.property

theorem rep_abs (A : Type) (p : A → Prop) (h : Exists p) (r : A) :
    p r ↔ rep A p (abs A p h r) = r :=
  ⟨fun hr => select_spec _ (subtypeNE A p h) (fun a => rep A p a = r) ⟨r, hr⟩ (Eq.refl _),
   fun e => Eq.ndrec (motive := p) (abs A p h r).property e⟩

inductive Ind where
  | zero
  | succ : Ind → Ind

theorem indNE : Nonempty Ind := ⟨Ind.zero⟩
theorem succ_inj (x y : Ind) (h : Ind.succ x = Ind.succ y) : x = y :=
  congrArg (Ind.rec (motive := fun _ => Ind) Ind.zero (fun n _ => n)) h
theorem succ_ne_zero (x : Ind) (h : Ind.succ x = Ind.zero) : False :=
  Eq.ndrec (motive := Ind.rec (motive := fun _ => Prop) False (fun _ _ => True))
    True.intro h

def inj (A B : Type) (f : A → B) := ∀ x y, f x = f y → x = y
def surj (A B : Type) (f : A → B) := ∀ y, ∃ x, f x = y

theorem eta (A B : Type) (f : A → B) : (fun x => f x) = f := Eq.refl f

theorem infinity : ∃ f : Ind → Ind,
    (∀ x y, f x = f y → x = y) ∧ ¬(∀ y, ∃ x, f x = y) :=
  ⟨Ind.succ, succ_inj, fun onto =>
    Exists.rec (motive := fun _ => False) succ_ne_zero (onto Ind.zero)⟩

end Hol

namespace LambekKexp.HolPrelude
open Lean LambekKernel LambekKernel.Kexp

abbrev Emit := StateT KexpBuilder (Except String)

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
  | .mdata _ x => expr x
  | _ => throw "unexpected open expression or literal"

def declare (n : Name) (ty val : Expr) (thm : Bool) (params : List Name := []) : Emit Unit := do
  if ty.hasLooseBVars || val.hasLooseBVars then throw s!"unbound variable in {n}"
  let i ← nameId n
  let t ← expr ty
  let v ← expr val
  let us ← params.mapM nameId
  modify fun b => if thm then b.addThm i t v us.toArray else b.addDefn i t v us.toArray

private def foundation : List Name :=
  [`Eq, `Iff, `propext, `Nonempty, `Classical.choice, `Quot, `Quot.sound,
   `True, `False, `Not, `And, `Or, `Exists, `PUnit, `Subtype, `Subtype.val, `Subtype.property,
   `False.elim, `rfl, `Eq.ndrec, `Eq.trans, `Eq.symm, `Eq.mp, `congrArg, `congr,
   `Hol.Bool, `Hol.Fun, `Hol.eq, `Hol.imp, `Hol.all, `Hol.boolNE, `Hol.funNE,
   `Hol.funext, `Hol.antisym, `Hol.subtypeNE, `Hol.pickWith, `Hol.pick_spec, `Hol.pick_eq,
   `Hol.em, `Hol.selectable, `Hol.selectWith, `Hol.select_spec, `Hol.typedef, `Hol.rep, `Hol.absWith,
   `Hol.abs_rep, `Hol.rep_abs, `Hol.Ind, `Hol.indNE, `Hol.succ_inj, `Hol.succ_ne_zero,
   `Hol.inj, `Hol.surj, `Hol.eta, `Hol.infinity]

private def build (env : Environment) : Emit Unit := do
  let mut known := [`Quot.mk, `Quot.lift, `Quot.ind]
  for n in foundation do
    let some info := env.find? n | throw s!"missing declaration {n}"
    let check := fun (e : Expr) => do
      for dep in e.getUsedConstants do
        unless known.contains dep do throw s!"missing dependency {dep} of {n}"
    check info.type
    match info with
    | .inductInfo ind =>
      let mut ctors := #[]
      known := (n.str "rec") :: n :: known
      for ctor in ind.ctors do
        let some ci := env.find? ctor | throw s!"missing constructor {ctor}"
        ctors := ctors.push (← nameId ctor, ← expr ci.type)
        known := ctor :: known
      let fl : UInt32 :=
        (if ind.isImpredicative then InductFlags.isImpredicative else 0) |||
        (if ind.isK then InductFlags.isK else 0) |||
        (if ind.hasProjections then InductFlags.hasProjections else 0) |||
        (if ind.hasEta then InductFlags.hasEta else 0) |||
        (if ind.hasLargeElim then InductFlags.hasLargeElim else 0)
      let entry := InductType.mk (← nameId n) (← expr info.type) ctors fl
      let us ← ind.levelParams.mapM nameId
      modify (·.addInduct entry #[] ind.numParams.toUInt32 us.toArray)
    | .quotInfo _ | .axiomInfo _ =>
      let i ← nameId n
      let t ← expr info.type
      let us ← info.levelParams.mapM nameId
      if n == `Quot then modify (·.addQuot t us.toArray)
      else if [`propext, `Classical.choice, `Quot.sound].contains n then
        modify (·.addAxiom i t us.toArray)
      else throw s!"unapproved primitive {n}"
    | _ =>
      let some v := info.value? (allowOpaque := true) | throw s!"no body for {n}"
      check v
      declare n info.type v info.isTheorem info.levelParams
    known := n :: known
  for (generic, specialized) in [(`Hol.pickWith, `Hol.pick), (`Hol.selectWith, `Hol.select),
                                 (`Hol.absWith, `Hol.abs)] do
    let some info := env.find? generic | throw s!"missing {generic}"
    let .forallE _ _ body _ := info.type | throw s!"missing choice argument in {generic}"
    let choice := mkConst `Classical.choice [Level.one]
    declare specialized (body.instantiate1 choice) (mkApp (mkConst generic) choice) false

-- Store one compact string literal (U+0100..U+01FF) in the olean, avoiding
-- a dependency on an Environment, file paths or external dumps at run time.
def unpack (s : String) : ByteArray :=
  s.foldl (fun b c => b.push c.toNat.toUInt8) (ByteArray.emptyWithCapacity (s.utf8ByteSize / 2))

elab "holPreludeBytes%" : term => do
  match build (← getEnv) .init with
  | .error msg => throwError msg
  | .ok (_, b) =>
    let data := b.finish policyStdAxioms
    return mkApp (mkConst ``unpack) (mkStrLit (String.ofList
      (data.data.toList.map (fun x => Char.ofNat (256 + x.toNat)))))

def bytes : ByteArray := holPreludeBytes%

#guard (LambekKernel.parseKexp (LambekStd.RoBytes.ofByteArray bytes)).isSome

end LambekKexp.HolPrelude
