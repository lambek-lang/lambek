import LambekLang.PSTT.EmitDeadArmKexpRules
namespace LambekLang.PSTT.EmitDeadArmKexp
open LambekSpec RawMachine LambekProof VCGenReplay Lean
local instance verifyNat : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩

open Verify Examples.Replay

private structure Verification where
  y : Ctx
  z : Ctx
  slots : RawFuncTypes
  proof : Lean.Expr

private def replay (p : Env) (f : Func) (pe fe : Lean.Expr) :
    Nat → Ctx → RawFuncTypes → LambekSpec.Expr → Emit Verification
  | 0,_,_,_ => throw "verifier replay depth exceeded"
  | fuel+1,x,t,e => do
    let recNext := replay p f pe fe fuel
    let v := t.record x
    let a := reflArg
    let xe := toExpr x
    let te := toExpr t
    let ve := toExpr v
    match e with
    | .step .. =>
      let (ops,next) := segment 4 e
      let (y,w) ← requireSome (verifySteps p ops x t)
      let r ← recNext y w next
      let h ← applyRule (inlineProof := true) (replayRule% instrs) #[pe,fe,xe,toExpr r.y,toExpr r.z,toExpr y,te,toExpr r.slots,
        toExpr w,toExpr next,toExpr ops,a,r.proof]
      return {r with proof := h}
    | .call dst vs cs ds es sub q next =>
      let y ← requireSome (caller p x dst vs cs ds es sub q)
      let r ← recNext y v next
      let h ← applyRule (replayRule% MultiReplay.call) #[pe,fe,toExpr r.slots,toExpr dst,toExpr vs,
        toExpr cs,toExpr ds,toExpr es,toExpr sub,toExpr q,toExpr next,xe,toExpr y,toExpr r.y,
        toExpr r.z,te,ve,a,a,r.proof]
      return {r with proof := h}
    | .loop vs cs w ds es q body =>
      let port := ports ds es q
      let y ← requireSome (complete x port vs cs w)
      let z ← requireSome (bindPorts p {y with loop := some port} ds es q)
      let r ← recNext z v body
      let h ← applyRule (replayRule% enterLoop) #[pe,fe,xe,toExpr r.y,toExpr r.z,toExpr y,toExpr z,
        te,toExpr r.slots,ve,toExpr body,toExpr ds,toExpr es,toExpr q,toExpr vs,toExpr cs,
        toExpr w,a,a,a,a,a,r.proof]
      return {r with proof := h}
    | .jp j vs cs q body next =>
      let y ← requireSome (bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []} vs cs q)
      let l ← recNext y v body
      let b := restore x l.y j vs cs q
      let r ← recNext b l.slots next
      let h ← applyRule (replayRule% joinPoint) #[pe,fe,xe,toExpr y,toExpr l.y,toExpr l.z,toExpr b,
        toExpr r.y,toExpr r.z,te,ve,toExpr l.slots,toExpr r.slots,toExpr j,toExpr vs,
        toExpr cs,toExpr q,toExpr body,toExpr next,a,a,a,a,a,l.proof,a,a,r.proof]
      return {r with proof := h}
    | .branch test [lhs,rhs] =>
      let (base,specs) ← requireSome (narrow p x 2 test)
      let [first,second] := specs | throw "expected two arms"
      let res ← requireSome (specs.foldlM reserve base)
      let s := specs.foldl RawFuncTypes.recordArm (v.record base)
      let left ← requireSome (activate res first)
      let l ← recNext left s lhs
      let mid := l.y.unwind res.toScope res.undo
      let right ← requireSome (activate mid second)
      let r ← recNext right l.slots rhs
      let fin := r.y.unwind mid.toScope mid.undo
      let h ← applyRule (replayRule% VCGenReplay.fork) #[pe,fe,xe,toExpr base,toExpr res,toExpr left,
        toExpr right,toExpr l.y,toExpr l.z,toExpr mid,toExpr r.y,toExpr r.z,toExpr fin,te,
        toExpr s,toExpr l.slots,toExpr r.slots,toExpr test,toExpr lhs,toExpr rhs,toExpr specs,
        toExpr first,toExpr second,a,a,a,a,a,l.proof,a,a,a,r.proof,a,a]
      return ⟨fin,fin,r.slots,h⟩
    | _ =>
      let y ← requireSome (verifyExpr p f x e)
      let h ← applyRule (inlineProof := true) (replayRule% terminal) #[pe,fe,xe,toExpr y,te,ve,toExpr e,a,a]
      return ⟨y,x,v,h⟩

def verifyAll (p : Prog) (pe : Lean.Expr) : Emit Lean.Expr := do
  let env := envOfProg p
  let ee := mkApp (mkConst ``envOfProg) pe
  let mut table : RawProgTypes := .nil
  let mut rows := #[]
  let a := reflArg
  for f in p.funcs do
    let some scope := f.quant.scope? | throw "bad signature"
    let x ← requireSome (bindPorts env {names := scope.addNom .stack 0, nextPack := scope.noms.pack.length}
      f.paramVals f.paramCaps {})
    let y ← requireSome (x.bindC x.cs.size (.stackTop 0 0))
    let fe := toExpr f
    let r ← replay env f ee fe 160 y {} f.body
    let ok ← applyRule (replayRule% MultiReplay.Checked.ofBody) #[ee,fe,toExpr r.y.calls,toExpr r.slots,
      toExpr scope,toExpr x,toExpr y,toExpr r.y,toExpr r.z,a,a,a,a,a,r.proof,a,a,a]
    rows := rows.push (f,r.y.calls,r.slots,table,ok)
    table := table.put f.id r.slots
  let ts := toExpr table
  let mut h := mkApp2 (mkConst ``MultiReplay.CheckedFuncs.nil) ee ts
  let mut graph : MultiReplay.Graph := []
  let mut fs : List Func := []
  for (f,calls,slots,t,ok) in rows.reverse do
    h ← applyRule (replayRule% MultiReplay.CheckedFuncs.cons) #[ee,toExpr f,toExpr calls,toExpr slots,
      toExpr fs,toExpr graph,toExpr t,ts,ok,h]
    fs := f :: fs
    graph := (f.id,calls) :: graph
  applyRule (replayRule% MultiReplay.replayProg) #[ee,toExpr graph,ts,pe,a,a,a,a,a,a,a,a,h,a]


end LambekLang.PSTT.EmitDeadArmKexp
