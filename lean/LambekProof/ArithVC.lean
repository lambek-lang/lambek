import LambekSpec.Base
import LambekSpec.Syntax

namespace LambekProof
open LambekSpec

structure AbsBuf where
  len : Nat
  get : Nat → Nat

def AbsBuf.set (buf : AbsBuf) (idx val : Nat) : AbsBuf :=
  { buf with get := fun pos => if pos = idx then val else buf.get pos }

@[simp] theorem AbsBuf.get_set_same (buf : AbsBuf) (idx val : Nat) :
    (buf.set idx val).get idx = val :=
  ite_eq_left rfl

@[simp] theorem AbsBuf.get_set_ne (buf : AbsBuf) {idx pos : Nat} (val : Nat)
    (hne : pos ≠ idx) : (buf.set idx val).get pos = buf.get pos :=
  ite_eq_right hne

@[simp] theorem AbsBuf.len_set (buf : AbsBuf) (idx val : Nat) :
    (buf.set idx val).len = buf.len := rfl

structure AbsEnv where
  vals : Nat → Nat
  bufs : Nat → AbsBuf

def AbsEnv.bind (env : AbsEnv) (name val : Nat) : AbsEnv :=
  { env with vals := fun key => if key = name then val else env.vals key }

mutual
  inductive AExpr where
    | var (name : Nat)
    | const (val : Nat)
    | add (lhs rhs : AExpr)
    | sub (lhs rhs : AExpr)
    | mul (lhs rhs : AExpr)
    | divConst (arg : AExpr) (divisor : Nat)
    | modConst (arg : AExpr) (modulus : Nat)
    | u32Trunc (arg : AExpr)
    | u64Trunc (arg : AExpr)
    | ite (cond : APred) (yes no : AExpr)
    | bufLen (bufId : Nat)
    | bufGet (bufId : Nat) (idx : AExpr)
  deriving DecidableEq, Repr

  inductive APred where
    | tt
    | ff
    | lt (lhs rhs : AExpr)
    | le (lhs rhs : AExpr)
    | eq (lhs rhs : AExpr)
    | ne (lhs rhs : AExpr)
    | and (lhs rhs : APred)
    | or (lhs rhs : APred)
    | not (arg : APred)
    | imp (lhs rhs : APred)
    | allRange (name : Nat) (bound : AExpr) (body : APred)
  deriving DecidableEq, Repr
end

private structure Denotation where
  holds : Prop
  decision : Decidable holds

attribute [local instance] Denotation.decision

private def reflectProp (claim : Prop) [inst : Decidable claim] : Denotation :=
  ⟨claim, inst⟩

mutual
  def AExpr.eval (env : AbsEnv) : AExpr → Nat
    | .var name => env.vals name
    | .const val => val
    | .add lhs rhs => lhs.eval env + rhs.eval env
    | .sub lhs rhs => lhs.eval env - rhs.eval env
    | .mul lhs rhs => lhs.eval env * rhs.eval env
    | .divConst arg divisor => arg.eval env / divisor
    | .modConst arg modulus => arg.eval env % modulus
    | .u32Trunc arg => arg.eval env % (2 ^ 32)
    | .u64Trunc arg => arg.eval env % (2 ^ 64)
    | .ite cond yes no => if (cond.denote env).holds then yes.eval env else no.eval env
    | .bufLen bufId => (env.bufs bufId).len
    | .bufGet bufId idx => (env.bufs bufId).get (idx.eval env)

  private def APred.denote (env : AbsEnv) : APred → Denotation
    | .tt => reflectProp True
    | .ff => reflectProp False
    | .lt lhs rhs => reflectProp (lhs.eval env < rhs.eval env)
    | .le lhs rhs => reflectProp (lhs.eval env ≤ rhs.eval env)
    | .eq lhs rhs => reflectProp (lhs.eval env = rhs.eval env)
    | .ne lhs rhs => reflectProp (lhs.eval env ≠ rhs.eval env)
    | .and lhs rhs => reflectProp ((lhs.denote env).holds ∧ (rhs.denote env).holds)
    | .or lhs rhs => reflectProp ((lhs.denote env).holds ∨ (rhs.denote env).holds)
    | .not arg => reflectProp (¬(arg.denote env).holds)
    | .imp lhs rhs => reflectProp ((lhs.denote env).holds → (rhs.denote env).holds)
    | .allRange name bound body =>
      reflectProp (∀ idx < bound.eval env, (body.denote (env.bind name idx)).holds)
end

def APred.eval (env : AbsEnv) (pred : APred) : Prop := (pred.denote env).holds

instance APred.decEval (env : AbsEnv) (pred : APred) : Decidable (pred.eval env) :=
  (pred.denote env).decision

theorem APred.eval_allRange (env : AbsEnv) (name : Nat) (bound : AExpr) (body : APred) :
    (allRange name bound body).eval env ↔ ∀ idx < bound.eval env, body.eval (env.bind name idx) :=
  Iff.rfl

theorem AExpr.eval_ite (env : AbsEnv) (cond : APred) (yes no : AExpr) :
    (AExpr.ite cond yes no).eval env = if cond.eval env then yes.eval env else no.eval env := rfl

def AExpr.getAfterSet (bufId : Nat) (idx val pos : AExpr) : AExpr :=
  .ite (.eq pos idx) val (.bufGet bufId pos)

theorem AExpr.eval_getAfterSet (env : AbsEnv) (bufId : Nat) (idx val pos : AExpr) :
    (getAfterSet bufId idx val pos).eval env =
      ((env.bufs bufId).set (idx.eval env) (val.eval env)).get (pos.eval env) := rfl

structure ArithVC where
  assums : List APred
  goal : APred
deriving DecidableEq, Repr

namespace ArithVC

def Holds (vc : ArithVC) : Prop :=
  ∀ env : AbsEnv, (∀ hyp ∈ vc.assums, hyp.eval env) → vc.goal.eval env

def allHold (vcs : List ArithVC) : Prop := ∀ vc ∈ vcs, vc.Holds

def imply (hyp goal : APred) : ArithVC := ⟨[hyp], goal⟩

theorem nil_allHold : allHold [] := by
  intro vc mem
  cases mem

theorem cons_allHold {vc : ArithVC} {vcs : List ArithVC} :
    allHold (vc :: vcs) ↔ vc.Holds ∧ allHold vcs := by
  constructor
  · intro valid
    exact ⟨valid vc (.head _), fun rest mem => valid rest (.tail _ mem)⟩
  · intro valid item mem
    cases mem with
    | head => exact valid.1
    | tail _ mem => exact valid.2 item mem

end ArithVC

structure BufSpec where
  bufId : Nat
  ptr : VReg
  len : VReg
deriving DecidableEq, Repr

structure LoopInvAnn where
  funcId : FuncId
  path : List Nat
  inv : APred
  bufs : List BufSpec := []
deriving DecidableEq, Repr

structure FnSpecAnn where
  funcId : FuncId
  pre : APred
  post : APred
  bufs : List BufSpec := []
deriving DecidableEq, Repr

structure LoopAnns where
  fnSpecs : List FnSpecAnn := []
  loopInvs : List LoopInvAnn := []
deriving DecidableEq, Repr

namespace ForestChaseVC

def parentOf (idx : AExpr) : AExpr :=
  .u32Trunc (.ite (.lt idx (.const 16)) idx (.divConst idx 2))

def parentOfVC : ArithVC :=
  .imply (.and (.lt (.var 0) (.var 1)) (.lt (.var 1) (.const (2 ^ 32))))
    (.lt (parentOf (.var 0)) (.var 1))

theorem parentOf_le (env : AbsEnv) (idx : AExpr) :
    (parentOf idx).eval env ≤ idx.eval env := by
  change (if idx.eval env < 16 then idx.eval env else idx.eval env / 2) % (2 ^ 32) ≤ idx.eval env
  apply Nat.le_trans (Nat.mod_le _ _)
  split
  · exact Nat.le_refl _
  · exact Nat.div_le_self _ _

theorem parentOfVC_holds : parentOfVC.Holds := by
  intro env hyps
  have bounds : env.vals 0 < env.vals 1 ∧ env.vals 1 < 2 ^ 32 := hyps _ (.head _)
  exact Nat.lt_of_le_of_lt (parentOf_le env (.var 0)) bounds.1

def ValidForest (buf : AbsBuf) : Prop := ∀ idx < buf.len, buf.get idx < buf.len

def validForest (bufId : Nat) : APred :=
  .allRange 1 (.bufLen bufId) (.lt (.bufGet bufId (.var 1)) (.bufLen bufId))

theorem eval_validForest (env : AbsEnv) (bufId : Nat) :
    (validForest bufId).eval env ↔ ValidForest (env.bufs bufId) := Iff.rfl

def stepVC : ArithVC where
  assums := [validForest 0, .lt (.var 0) (.bufLen 0)]
  goal := .lt (.bufGet 0 (.var 0)) (.bufLen 0)

theorem stepVC_holds : stepVC.Holds := by
  intro env hyps
  have valid := (eval_validForest env 0).mp (hyps _ (.head _))
  exact valid (env.vals 0) (hyps _ (.tail _ (.head _)))

def preserveVC : ArithVC where
  assums := [validForest 0, .lt (.var 0) (.bufLen 0)]
  goal := .allRange 1 (.bufLen 0)
    (.lt (.getAfterSet 0 (.var 0) (parentOf (.var 0)) (.var 1)) (.bufLen 0))

theorem eval_preserveGoal (env : AbsEnv) :
    preserveVC.goal.eval env ↔
      ValidForest ((env.bufs 0).set (env.vals 0) ((parentOf (.var 0)).eval env)) := Iff.rfl

theorem ValidForest.set {buf : AbsBuf} {idx val : Nat} (valid : ValidForest buf)
    (bound : val < buf.len) : ValidForest (buf.set idx val) := by
  intro pos inRange
  by_cases same : pos = idx
  · subst pos
    rw [AbsBuf.get_set_same]
    exact bound
  · rw [AbsBuf.get_set_ne buf val same]
    exact valid pos inRange

theorem preserveVC_holds : preserveVC.Holds := by
  intro env hyps
  have valid := (eval_validForest env 0).mp (hyps _ (.head _))
  have bound : env.vals 0 < (env.bufs 0).len := hyps _ (.tail _ (.head _))
  exact (eval_preserveGoal env).mpr
    (valid.set (Nat.lt_of_le_of_lt (parentOf_le env (.var 0)) bound))

theorem allHold : ArithVC.allHold [parentOfVC, stepVC, preserveVC] :=
  ArithVC.cons_allHold.mpr ⟨parentOfVC_holds, ArithVC.cons_allHold.mpr
    ⟨stepVC_holds, ArithVC.cons_allHold.mpr ⟨preserveVC_holds, ArithVC.nil_allHold⟩⟩⟩

end ForestChaseVC

end LambekProof
