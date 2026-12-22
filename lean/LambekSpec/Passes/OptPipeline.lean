import LambekSpec.Passes.WfRefines
import LambekSpec.Passes.StructOptProof
import LambekSpec.Passes.MemOptProof
import LambekSpec.Passes.AlgOptProof

namespace LambekSpec.Passes

def fullOptProg (p : Prog) : Prog :=
  algOptProg (concMemOptProg (localOptProg (structOptProg p)))

theorem fullOptProg_refines {p : Prog} : WfProgRefines p (fullOptProg p) :=
  ((structOptProg_refines.trans .of_localOptProg).trans concMemOptProg_refines).trans
    algOptProg_refines

theorem fullOptProg_verify {p : Prog} (h : verifyProg p = .ok ()) :
    verifyProg (fullOptProg p) = .ok () :=
  fullOptProg_refines.verify h

namespace CertTransport

/-- Quotient paths by step edges. pureProp selects an arm using its
lexical constant table. deadPureDCE can delete only steps, so it acts
as the identity on this quotient, as does renumberProg. -/
def controlPath (ww : WordWidth) (k : Constants) (e : Expr) : List Nat → Option (List Nat)
  | [] => do
    let .branch c es := e | none
    guard ((selected k c >>= listGet es).isNone)
    return []
  | i::is => do
    let next ← childExpr i e
    match e with
    | .step (.pure op args d) _ =>
      let k := match foldValue ww k op args with
        | some v => k.put d v
        | none => k
      controlPath ww k next is
    | .step .. => controlPath ww k next is
    | .branch c es =>
      if let some j := selected k c then
        if (listGet es j).isSome then
          guard (i == j)
          return ← controlPath ww k next is
      return i :: (← controlPath ww k next is)
    | _ => return i :: (← controlPath ww k next is)

def skipSteps (rev : List Nat) : Expr → List Nat × Expr
  | .step _ e => skipSteps (0::rev) e
  | e => (rev,e)

def restoreSteps (rev : List Nat) (e : Expr) : List Nat → Option (List Nat)
  | [] => do
    let (rev,.branch ..) := skipSteps rev e | none
    return rev.reverse
  | i::is => do
    let (rev,e) := skipSteps rev e
    restoreSteps (i::rev) (← childExpr i e) is

def localPhase (src dst : Prog) (plan : CertLivePlan) : Option CertLivePlan := do
  let mut out : CertLivePlan := []
  for (fid,path,i) in plan do
    let f ← src.lookupFunc? fid
    if let some path := controlPath src.wordWidth .nil f.body path then
      let d ← dst.lookupFunc? fid
      out := (fid,← restoreSteps [] d.body path,i)::out
  normalize dst out.reverse

def pipeline (p : Prog) (plan : CertLivePlan) : Option (Prog × CertLivePlan) := do
  let (a,plan) ← structural p (← normalize p plan)
  let b := localOptProg a
  let (c,plan) ← memory b (← localPhase a b plan)
  algebra c plan

end CertTransport

def transportLocalOpt (src : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  if plan.isEmpty then some [] else CertTransport.localPhase src (localOptProg src) plan

def transportFullOpt (p : Prog) (plan : CertLivePlan) : Option CertLivePlan :=
  if plan.isEmpty then some [] else (CertTransport.pipeline p plan).map Prod.snd

/-- An empty plan takes the ordinary optimizer path. Failure leaves the
program and its original certificate together. -/
def fullOptWithPlan (p : Prog) (plan : CertLivePlan) : Prog × CertLivePlan :=
  if plan.isEmpty then (fullOptProg p,[])
  else (CertTransport.pipeline p plan).getD (p,plan)

theorem fullOptWithPlan_empty (p : Prog) : fullOptWithPlan p [] = (fullOptProg p,[]) := rfl

namespace CertTransport

theorem structural_result {p plan q out} (h : structural p plan = some (q,out)) :
    q = structOptProg p := by
  unfold structural at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  rfl

theorem memory_result {p plan q out} (h : memory p plan = some (q,out)) :
    q = concMemOptProg p := by
  unfold memory MemOptConc.Replay.runWith at h
  unfold concMemOptProg MemOptConc.Replay.run MemOptConc.Replay.runWith
  dsimp only at h ⊢
  repeat' split at h <;> split <;> try contradiction
  all_goals
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    rfl

theorem algebra_result {p plan q out} (h : algebra p plan = some (q,out)) :
    q = algOptProg p := by
  unfold algebra at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  cases h
  rfl

theorem pipeline_result {p plan q out} (h : pipeline p plan = some (q,out)) :
    q = fullOptProg p := by
  unfold pipeline at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨⟨a,_⟩,s,h⟩ := option_bind_some h
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨⟨c,_⟩,m,h⟩ := option_bind_some h
  have eq := memory_result m
  rw [algebra_result h,eq,structural_result s]
  rfl

end CertTransport

theorem fullOptWithPlan_result (p : Prog) (plan : CertLivePlan) :
    fullOptWithPlan p plan = match transportFullOpt p plan with
      | some out => (fullOptProg p,out)
      | none => (p,plan) := by
  unfold fullOptWithPlan transportFullOpt
  split
  · rfl
  cases h : CertTransport.pipeline p plan with
  | none => rfl
  | some pair =>
    obtain ⟨q,out⟩ := pair
    cases CertTransport.pipeline_result h
    rfl

theorem fullOptWithPlan_refines (p : Prog) (plan : CertLivePlan) :
    WfProgRefines p (fullOptWithPlan p plan).1 := by
  rw [fullOptWithPlan_result]
  split
  · exact fullOptProg_refines
  · exact .refl

end LambekSpec.Passes
