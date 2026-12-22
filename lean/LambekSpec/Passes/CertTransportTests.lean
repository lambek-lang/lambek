import LambekSpec.Passes.OptPipeline

namespace LambekSpec.Passes.CertTransportTests
open Verify

private def word : V := .bits (.int .u64)
private def len : V := .len 1 (.var 0) (.var 1)
private def ret : Expr := .ret [1] [] {}
private def base : Func := {
  id := 0, quant := { forallPos := [0,1] }
  paramVals := [(0,len),(1,word)], paramCaps := [], retVals := [word], retCaps := []
  body := ret, numVals := 2, numCaps := 1, numPacks := 0 }

private def program (fs : List Func) : Prog :=
  { funcs := fs, main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

private def valid (p : Prog) := match verifyProg p with
  | .ok () => true
  | .error _ => false

private def counted : Func := { base with
  numVals := 6, numCaps := 2
  body := .loop [1] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
    .branch (.brLt 2 0 3) [
      .step (.pure (.const .u64 1) [] 4) <|
      .step (.pure (.alu .add) [2,4] 5) (.contLoop [5] [1] {}),
      .ret [2] [] {}] }

private def caller : Func := { base with
  numVals := 3
  body := .call (.direct 1) [0,1] [] [2] [] {pos := [(0,.var 0),(1,.var 1)]} {}
    (.ret [2] [] {}) }

private def folded : Func := { base with
  numVals := 5
  body := .step (.pure (.const .u64 1) [] 2) <|
    .branch (.brNz 2 3) [ret,.branch (.brLt 1 0 4) [ret,ret]] }

private def nested : Func := { base with
  numVals := 3
  body := .branch (.brSwitch 1 1) [ret,.branch (.brLt 1 0 2) [ret,ret]] }

private def dominated : Func := { base with
  numVals := 4
  body := .branch (.brLt 1 0 2) [.branch (.brLt 1 0 3) [ret,ret],ret] }

-- Rotation puts a copy before the loop. The four backedge guards
-- follow the constants hoisted by the algebraic pass.
private def copies (fid : FuncId) (pre : List Nat) : CertLivePlan :=
  [0,7,9,11,13].map fun n => (fid,pre ++ List.replicate n 0,0)

private def transported (p : Prog) (src expected : CertLivePlan) : Bool :=
  let q := fullOptProg p
  let (actual,plan) := fullOptWithPlan p src
  valid p && valid q && decide (actual = q) && plan == expected &&
    transportFullOpt p src == some expected

#guard transported (program [counted]) [(0,[0],0)] (copies 0 [])
#guard transported (program [caller,{counted with id := 1}]) [(1,[0],0)]
  (copies 0 [1] ++ copies 1 [])

-- AlgOpt prunes the nonzero guard, deleting the entire arm containing
-- brLt. The memory pass can also discharge brLt itself by dominance.
#guard transportAlgOpt (program [folded]) [(0,[0,1],0)] == some []
#guard transported (program [folded]) [(0,[0,1],0)] []
#guard transportMemOpt (program [dominated]) [(0,[0],0)] == some []
#guard transported (program [dominated]) [(0,[0],0)] []

-- The inner site precedes its parent in the input, with a repeated
-- parent. Only the outer certificate may be consumed by ISel.
#guard transported (program [nested]) [(0,[1],0),(0,[],0),(0,[],0)] [(0,[],0)]

private def selectedArm : Func := { base with
  numVals := 4
  body := .step (.pure (.const .u64 1) [] 2) <|
    .branch (.brSwitch 2 1) [ret,.branch (.brLt 1 0 3) [ret,ret]] }

-- Constant selection removes the branch and DCE removes its operand.
#guard transportLocalOpt (program [selectedArm]) [(0,[0,1],0)] == some [(0,[],0)]
#guard transported (program [selectedArm]) [(0,[0,1],0)] [(0,[],0)]

-- A straight-line callee resumes at the caller's child zero.
private def resumed : Prog :=
  let callee := { base with
    id := 1 }
  let f := { base with
    numVals := 4
    body := .call (.direct 1) [0,1] [] [2] [] {pos := [(0,.var 0),(1,.var 1)]} {}
      (.branch (.brLt 1 0 3) [.ret [2] [] {},ret]) }
  program [f,callee]

private def joinBody : Prog :=
  program [{ base with
    numVals := 4, numCaps := 2
    body := .jp 3 [(2,word)] [(1,.stackTop 0 0)] {}
      (.branch (.brLt 2 0 3) [ret,ret]) (.jmp 3 [1] [0] {}) }]

private def repeated : Prog :=
  program [{ base with
    numVals := 5
    body := .step (.pure (.const .u64 0) [] 2) <|
      .branch (.brSwitch 1 1) [.branch (.brLt 1 0 3) [ret,ret],
        .branch (.brLt 1 0 4) [ret,ret]] }]

#guard transported resumed [(0,[0],0)] [(0,[],0)]
#guard transported joinBody [(0,[0],0)] [(0,[],0)]
-- Both arms have the same test. Only the second occurrence is certified.
#guard transported repeated [(0,[0,1],0)] [(0,[1],0)]
#guard transportFullOpt repeated [(0,[0,1],2)] == none
#guard decide (fullOptWithPlan repeated [(0,[0,1],2)] = (repeated,[(0,[0,1],2)]))

end LambekSpec.Passes.CertTransportTests
