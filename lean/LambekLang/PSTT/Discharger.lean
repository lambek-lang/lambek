import LambekLang.PSTT.DischargerLogic
import LambekLang.PSTT.ProofElab
import LambekProof.ArithVC

namespace LambekLang.PSTT
namespace Discharger

/-- Mirror the lexical transitions of Check.replay. In particular a let
    cannot use its own proof, and induction drops generalized hypotheses. -/
private def fill (fuel : Nat) (c : Context) (term : Proof) : Res Proof := do
  match fuel with
  | 0 => throw "proof nesting limit"
  | f+1 =>
    let .node g r ps := term
    match g,r,ps with
    | .proves p,.byAutoPlaceholder,[] => dischargeGoal c p
    | .proves p,.lam x,[k] =>
      let (ctx,_) ← Check.intro c p x
      return prove p r [← fill f ctx k]
    | .proves p,.letIn x,[h,k] =>
      let v ← fill f c h
      let ctx ← c.assume x (← Check.conclusion v)
      return prove p r [v,← fill f ctx k]
    | .proves p,.natRec x ys,[l,h] | .proves p,.listRec x ys,[l,h] =>
      let plan ← Check.recursion c p x ys
      return prove p r [← fill f plan.ctx l,← fill f plan.ctx h]
    | _,_,_ =>
      let mut children := #[]
      for k in ps do children := children.push (← fill f c k)
      return .node g r children.toList

def dischargeTerm (c : Context) (term : CoreProofTerm) : Res CoreProofTerm := do
  discard <| Check.checkProofTerm c term
  let h ← fill 512 c term
  discard <| Check.checkClosed c h
  return h

private def finalizeProof (m : CheckedModule) (d : CheckedProof) : Res CheckedProof := do
  let ctx : Context := { globals := m, tvars := d.header.typeParams.map Prod.fst, inhabited := d.inhabited }
  Check.expect ctx d.term d.statement
  if d.external.isSome then
    let a ← Check.checkProofTerm ctx d.term d.external
    return { d with floor := a.floor, pending := a.pending }
  let term ← dischargeTerm ctx d.term
  return { d with term, floor := ← Check.checkClosed ctx term, pending := false }

/-- Resolve automation in source order before subsequent declarations can
    consume the theorem as a subobject witness. -/
def checkAndDischarge (m : Ast.Module) : Res CheckedModule :=
  checkModule m (finalize := finalizeProof)

def dischargeModule (m : CheckedModule) : Res CheckedModule := do
  let mut out := { m with proofs := [] }
  for d in m.proofs do
    out := { out with proofs := out.proofs ++ [← finalizeProof out d] }
  return out

open LambekProof (AExpr APred ArithVC)

private def scalar (n : Nat) := Term.var ("#v" ++ toString n) .nat
private def binary (op : String) (x y : Term) := Term.prim op (.val .nat) [x,y]

-- AbsBuf.get is arbitrary even beyond len. Give each buffer two independent
-- parameters and keep truncation as the exact Nat modulus from AExpr.eval.
mutual
  private def expr : AExpr → Term
    | .var i => scalar i
    | .const n => lit n
    | .add a b => binary "+" (expr a) (expr b)
    | .sub a b => binary "-" (expr a) (expr b)
    | .mul a b => binary "*" (expr a) (expr b)
    | .divConst a k => binary "/" (expr a) (lit k)
    | .modConst a k => binary "%" (expr a) (lit k)
    | .u32Trunc a => binary "%" (expr a) (lit (2^32))
    | .u64Trunc a => binary "%" (expr a) (lit (2^64))
    | .ite p a b => .prim "if" (.val .nat) [pred p,expr a,expr b]
    | .bufLen i => .var ("#len" ++ toString i) .nat
    | .bufGet i x => binary "app" (.var ("#get" ++ toString i) (.arrow .nat .nat)) (expr x)

  private def pred : APred → Term
    | .tt => truth true
    | .ff => truth false
    | .lt a b => lt (expr a) (expr b)
    | .le a b => le (expr a) (expr b)
    | .eq a b => eqn (expr a) (expr b)
    | .ne a b => neg (eqn (expr a) (expr b))
    | .and p q => form "&&" (pred p) (pred q)
    | .or p q => form "||" (pred p) (pred q)
    | .not p => neg (pred p)
    | .imp p q => imp (pred p) (pred q)
    | .allRange i bound p =>
      -- The variable is in scope only in p. The bound sees the old env.
      let guard := lt (.mk (.bound 0) (.val .nat) []) (expr bound)
      quant true .nat (imp guard (Term.replace (scalar i) none 0 (pred p)))
end

private def freeVars (vs : Params) (e : Term) : Params := Id.run do
  let .mk op k es := e
  if let .var x := op then
    if let .val t := k then
      if (vs.lookup x).isNone then return (x,t) :: vs
  let mut out := vs
  for a in es do out := freeVars out a
  return out

def arithGoal (vc : ArithVC) : PropExpr := Id.run do
  let mut p := pred vc.goal
  for h in vc.assums.reverse do p := imp (pred h) p
  return close (freeVars [] p).reverse [] p

def dischargeArithVC (vc : LambekProof.ArithVC) : Res CoreProofTerm :=
  dischargeGoal {} (arithGoal vc)

end Discharger

export Discharger (checkAndDischarge dischargeGoal dischargeTerm dischargeModule dischargeArithVC)

end LambekLang.PSTT
