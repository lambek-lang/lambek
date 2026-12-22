import LambekProof.VCGenReplay
import LambekSpec.Passes.StructOpt

namespace LambekProof.VCGenTests
open LambekSpec Verify

def elt : E := .bits (.int .u32)
def lo := PosExpr.var 0
def hi := PosExpr.var 1
def whole : C := .mem elt 0 lo hi full
def top : C := .stackTop 0 0
def wordTy (w : WordWidth) : V := .bits (.int w.intWidth)

namespace Replay
open Examples.Replay

-- Keep the qualified names used by the forest certificate elaborator.
export VCGenReplay (unwind unwind_ok fork)

def part (t : RawFuncTypes) (v c : Nat) : RawFuncTypes :=
  ⟨⟨t.vs.toList.take v⟩,⟨t.cs.toList.take c⟩⟩

def arm (env : Env) (x : Ctx) (test : NarrowCond) (i : Nat) : Arm :=
  (listGet ((narrow env x 2 test).getD (x,[])).2 i).getD {}

theorem binary {env : Env} {fn : Func} {x res l r y z mid u v fin : Ctx}
    {t start next out : RawFuncTypes} {test : NarrowCond} {lhs rhs : Expr}
    (testOk : narrow env x 2 test = some (x,[arm env x test 0,arm env x test 1]))
    (reserveOk : [arm env x test 0,arm env x test 1].foldlM reserve x = some res)
    (slots : [arm env x test 0,arm env x test 1].foldl RawFuncTypes.recordArm
      ((t.record x).record x) = start)
    (left : activate res (arm env x test 0) = some l)
    (checkLeft : Checked env fn l start lhs y z next)
    (dropLeft : unwind y res = mid)
    (resetLeft : unwind z res = mid)
    (right : activate mid (arm env x test 1) = some r)
    (checkRight : Checked env fn r next rhs u v out)
    (dropRight : unwind u mid = fin)
    (resetRight : unwind v mid = fin) :
    Checked env fn x t (.branch test [lhs,rhs]) fin fin out :=
  fork _ _ _ testOk rfl reserveOk slots left checkLeft dropLeft resetLeft right checkRight
    dropRight resetRight

/-- A replay snapshot records the live indices and the undo log. The
actual types come from the explicit, independently checked slot tables. -/
def checkpoint (t : RawFuncTypes) (target : Ports)
    (nv : Nat) (holes : List Nat) (nc : Nat) (live : List Nat)
    (top : Option Nat) (cells pos : List Nat) (ne : List (Nat × Nat))
    (loop : Bool) (undo : List Verify.Edit) (calls packs : List Nat) : Ctx where
  names := {noms := ⟨cells,[],[],packs,[],[0]⟩,pos}
  nonempty := ne.map fun (a,b) => (.var a,.var b)
  vs := ⟨(List.range nv).map fun i => if holes.contains i then none else t.vs[i]?⟩
  cs := ⟨(List.range nc).map fun i => if live.contains i then t.cs[i]? else none⟩
  live := live.length
  top := top
  loop := if loop then some target else none
  undo := undo
  calls := calls
  nextPack := packs.length

def taken (t : RawFuncTypes) (i : Nat) := Verify.Edit.cap i t.cs[i]?

end Replay

namespace Forest

def slice (w : WordWidth) : ValPorts :=
  [(0,.ptr elt (.cell 0) lo hi),(1,.len 4 lo hi),(2,wordTy w)]

def quant : FuncQuant := {forallNoms := ⟨[0],[],[],[],[],[]⟩,forallPos := [0,1]}

def accessMem (cap first : Nat) (op : MemOp) (next : Expr) : Expr :=
  .step (.ghost (.memSplit cap first (first+1) 5 9)) <|
  .step (.ghost (.memSplit (first+1) (first+2) (first+3) 8 7)) <|
  .step (.mem op) <|
  .step (.ghost (.joinMem (first+2) (first+3) (first+4))) <|
  .step (.ghost (.joinMem first (first+4) (first+5))) next

def access (cap first : Nat) (op : MemOp) (next : Expr) : Expr :=
  .step (.mem (.splitIdxPos 5 6 7 2 3 4 1)) <|
  .step (.mem (.oneLen 8 6)) <|
  .step (.mem (.lenJoin 9 8 7)) <|
  .step (.mem (.ptrSplit 10 11 4 0 5 9)) <|
  .step (.mem (.ptrSplit 12 13 4 11 8 7)) <|
  accessMem cap first op next

def parentOf (w : WordWidth) : Func where
  id := 3
  paramVals := [(0,wordTy w)]
  paramCaps := []
  retVals := [.bits (.int .u32)]
  retCaps := []
  numVals := 2
  numCaps := 1
  numPacks := 0
  body := .step (.pure (.unop (.trunc .u32)) [0] 1) (.ret [1] [] {})

def fill (w : WordWidth) : Func where
  id := 1
  paramVals := slice w
  paramCaps := [(0,whole)]
  retVals := []
  retCaps := [whole]
  quant := quant
  numVals := 14
  numCaps := 8
  numPacks := 0
  body := .call (.direct 3) [2] [] [3] [] {} {} <|
    .branch (.brLt 2 1 4)
      [access 0 2 (.store 12 6 4 [] none [3]) (.ret [] [7] {}),.ret [] [0] {}]

def follow : Expr :=
  .step (.pure .toWord [14] 15) <|
  .branch (.brSwitch 15 1) [.ret [15] [9] {},.contLoop [15] [9,3] {}]

def chase (w : WordWidth) : Func where
  id := 2
  paramVals := slice w
  paramCaps := [(0,whole)]
  retVals := [wordTy w]
  retCaps := [whole]
  quant := quant
  numVals := 16
  numCaps := 10
  numPacks := 0
  body := .loop [2] [0,1] {} [(3,wordTy w)] [(2,whole),(3,top)] {} <|
    .branch (.brLt 3 1 4)
      [access 2 4 (.load 12 6 6 [] none [14] none) follow,.ret [2] [2] {}]

def subst : CallSubst := {cells := [(0,0)],pos := [(0,lo),(1,hi)]}

def invoke : Expr :=
  .call (.direct 1) [8,7,0] [14] [] [15] subst {} <|
  .call (.direct 2) [8,7,0] [15] [16] [16] subst {} <|
  .step (.ghost (.dropMem 16 17)) <|
  .step (.ghost (.uncastMem 17 8 (some (17,18)))) <|
  .step (.mem (.freeCell 17 9 18)) <|
  .ret [16] [] {}

def run : Expr :=
  .step (.ghost (.castPosCap 13 true 8 11)) <|
  .step (.ghost (.emptyMem true 11 12)) <|
  .step (.ghost (.joinMem 7 12 13)) <|
  .step (.ghost (.castPosCap 13 false 13 14)) <|
  invoke

def putZero : Expr :=
  .step (.ghost (.memSplit 8 19 20 18 15)) <|
  .step (.mem (.put 21 14 19 21 [] none [9] none)) <|
  .step (.ghost (.joinMem 7 21 22)) <|
  .step (.mem (.lenJoin 23 11 18)) <|
  .contLoop [23,15] [22,20,9,10] {pos := [(2,.var 3)]}

def zero : Expr :=
  .step (.mem (.oneLen 18 14)) <|
  .step (.mem (.ptrSplit 19 20 4 8 11 12)) <|
  .step (.mem (.ptrSplit 21 22 4 20 18 15)) <|
  putZero

def initLoop : Expr :=
  .loop [10,7] [6,5,2,0] {pos := [(2,lo)]}
    [(11,.len 4 lo (.var 2)),(12,.len 4 (.var 2) hi)]
    [(7,.mem elt 0 lo (.var 2) full),(8,.mem elt 0 (.var 2) hi .uninit),
     (9,.base 0 lo hi),(10,top)] {pos := [2]} <|
  .branch (.brUnconsLen 12 3 13 14 15) [run,zero]

def init : Expr :=
  .step (.ghost (.castMem elt 8 5 6 7 1 3)) <|
  .step (.pure (.const .u32 0) [] 9) <|
  .step (.mem (.zeroLen 10 4 7 false)) <|
  .step (.ghost (.memSplit 3 4 5 10 7)) <|
  .step (.ghost (.emptyMem true 4 6)) <|
  initLoop

def allocate : Expr :=
  .branch (.brAllocCell 3 1 4 0 0 1 4 5 6 1 2) [
    .branch (.brDivLen 4 4 7) [init,.step (.mem (.freeCell 5 2 1)) (.ret [0] [] {})],
    .ret [0] [] {}]

def main (w : WordWidth) : Func where
  id := 0
  paramVals := []
  paramCaps := []
  retVals := [wordTy w]
  retCaps := []
  numVals := 24
  numCaps := 23
  numPacks := 0
  body := .step (.pure (.const w.intWidth 0) [] 0) <|
    .step (.pure (.const w.intWidth 4) [] 1) <|
    .step (.pure (.const w.intWidth 8) [] 2) <|
    .branch (.brNz 2 3) [allocate,.ret [0] [] {}]

def program (w : WordWidth) : Prog :=
  {schema := [],packs := [],sigs := [],statics := [],externs := [],main := 0,
   funcs := [main w,fill w,chase w,parentOf w],wordWidth := w}

def env (w : WordWidth) : Env :=
  ⟨program w,.nil,.nil,.nil,.nil,
    (((Table.nil.put 0 (main w)).put 1 (fill w)).put 2 (chase w)).put 3 (parentOf w),.nil,.nil⟩


def p (i j : Nat) : V := .ptr elt (.cell 0) (.var i) (.var j)
def len (i j : Nat) : V := .len 4 (.var i) (.var j)
def mem (i j : Nat) (perm := full) : C := .mem elt 0 (.var i) (.var j) perm
def u32 : V := .bits (.int .u32)
def idx : V := .idx 4 lo hi
def one : V := .isOne 4 (.var 2) (.var 3)

def fillT (w : WordWidth) : RawFuncTypes :=
  ⟨#[p 0 1,len 0 1,wordTy w,u32,idx,len 0 2,one,len 3 1,len 2 3,len 2 1,
      p 0 2,p 2 1,p 2 3,p 3 1],
   #[whole,top,mem 0 2,mem 2 1,mem 2 3,mem 3 1,mem 2 1,whole]⟩

def chaseT (w : WordWidth) : RawFuncTypes :=
  ⟨#[p 0 1,len 0 1,wordTy w,wordTy w,idx,len 0 2,one,len 3 1,len 2 3,len 2 1,
      p 0 2,p 2 1,p 2 3,p 3 1,u32,wordTy w],
   #[whole,top,whole,top,mem 0 2,mem 2 1,mem 2 3,mem 3 1,mem 2 1,whole]⟩

def mainT (w : WordWidth) : RawFuncTypes :=
  let raw : V := .ptr byte (.cell 0) lo hi
  let base : C := .base 0 lo hi
  let bytes : C := .mem byte 0 lo hi .uninit
  ⟨#[wordTy w,wordTy w,wordTy w,.nz,.len 1 lo hi,raw,.align 0 lo 4,len 0 1,p 0 1,u32,
     len 0 0,len 0 2,len 2 1,.eqPos (.var 2) hi,one,len 3 1,wordTy w,raw,
     len 2 3,p 0 2,p 2 1,p 2 3,p 3 1,len 0 3],
   #[top,bytes,base,mem 0 1 .uninit,mem 0 0 .uninit,mem 0 1 .uninit,mem 0 0,
     mem 0 2,mem 2 1 .uninit,base,top,mem 2 2 .uninit,mem 2 2,mem 0 2,whole,whole,
     whole,mem 0 1 .uninit,bytes,mem 2 3 .uninit,mem 3 1 .uninit,mem 2 3,mem 0 3]⟩

def parentT (w : WordWidth) : RawFuncTypes := ⟨#[wordTy w,u32],#[top]⟩

def types (w : WordWidth) : RawProgTypes :=
  (((Table.nil.put 0 (mainT w)).put 1 (fillT w)).put 2 (chaseT w)).put 3 (parentT w)

def plan : DeadArmPlan := [⟨2,[0],.brLt 3 1 4,0⟩]
def buf : BufSpec := ⟨0,0,1⟩
def two : AExpr := .const 2
def valid : APred := ForestChaseVC.validForest 0
def cell : APred := .and (.eq (.bufLen 0) two) (.and (.eq (.bufLen 1) two) valid)
def filled : APred := .and (.eq (.var 1) two) cell
def initInv : APred :=
  .and (.eq (.var 7) two) (.and (.eq (.bufLen 0) two)
    (.and (.eq (.add (.var 11) (.var 12)) two) (.and (.eq (.bufLen 1) (.var 11)) valid)))

def anns : LoopAnns where
  fnSpecs := [
    ⟨1,filled,filled,[buf]⟩,
    ⟨2,.and filled (.lt (.var 2) two),.lt (.var 16) two,[buf]⟩,
    ⟨3,.tt,.le (.var 2) (.var 0),[]⟩]
  loopInvs := [
    ⟨0,List.replicate 11 0,initInv,[]⟩,
    ⟨2,[],.and filled (.lt (.var 3) two),[]⟩]

def generated (w : WordWidth) := checkDeadArmVCs (program w) (types w) plan anns

def u := AExpr.u64Trunc
def z := AExpr.const 0
def oneVal := AExpr.const 1
def size := AExpr.bufLen 0
def front := AExpr.bufLen 1
def indexOf (i : Nat) := AExpr.add z (u (u (.var i)))
def test (i : Nat) := APred.lt (u (.var i)) (u (.var 1))
def forest (i : Nat) (x : AExpr) := APred.allRange i size (.lt x size)
def stored (i : Nat) (j x : AExpr) := forest i (.getAfterSet 0 j (.modConst (u x) 4294967296) (.var i))
def contents (i : Nat) := forest i (.bufGet 0 (.var i))
def ready (len : AExpr) (p : APred) : APred :=
  .and (.eq len two) (.and (.eq size two) (.and (.eq front two) p))

def fillFacts (cond : APred) := [cond,APred.le (.var 4) (u (.var 2)),filled]
def loopFacts := [test 3,APred.and filled (.lt (.var 3) two)]
def loaded := AExpr.bufGet 0 (indexOf 3)
def armFact (v : AExpr) := APred.eq (.ite (.le (u loaded) oneVal) (u loaded) oneVal) v
def bytes := u (.const 8)
def count := u (.divConst (u bytes) 4)
def entryFacts := [APred.eq (.modConst (u bytes) 4) z,.tt,.ne bytes z]
def doneFact := APred.eq (u (.var 12)) z
def callFacts := [ready (u (.var 7)) (contents 16),doneFact]
def spanGoal := APred.and (.eq z z) (.eq (u (.var 7)) size)
def moreFacts := [APred.ne (u (.var 12)) z,initInv]
def pos := AExpr.add z (u (.var 11))
def inc := u (.add (u (.var 11)) (u oneVal))
def dec := u (.sub (u (.var 12)) oneVal)

def expectedVCs : List ArithVC := [
  ⟨[filled],.tt⟩,
  ⟨fillFacts (test 2),.lt (indexOf 2) size⟩,
  ⟨fillFacts (test 2),ready (.var 1) (stored 5 (indexOf 2) (.var 4))⟩,
  ⟨fillFacts (.not (test 2)),ready (.var 1) (contents 5)⟩,
  ⟨[.and filled (.lt (.var 2) two)],.and (ready (.var 1) (contents 3)) (.lt (u (.var 2)) two)⟩,
  ⟨loopFacts,.lt (indexOf 3) front⟩,
  ⟨armFact oneVal :: loopFacts,.and (ready (.var 1) (contents 4)) (.lt (u loaded) two)⟩,
  ⟨armFact z :: loopFacts,.lt loaded two⟩,
  ⟨[.and filled (.lt (.var 3) two)],.not (.not (test 3))⟩,
  ⟨[.tt],.le (.modConst (u (.var 0)) 4294967296) (.var 0)⟩,
  ⟨entryFacts,.eq bytes (.mul count (.const 4))⟩,
  ⟨entryFacts,.and (.eq count two) (.and (.eq count two)
    (.and (.eq (.add (u z) count) two) (.and (.eq z (u z)) (.allRange 0 count (.lt z count)))))⟩,
  ⟨[doneFact,initInv],spanGoal⟩,
  ⟨[doneFact,initInv],ready (u (.var 7)) (contents 8)⟩,
  ⟨callFacts,spanGoal⟩,
  ⟨callFacts,.and (ready (u (.var 7)) (contents 8)) (.lt (u z) two)⟩,
  ⟨moreFacts,.and (.eq pos front) (.lt pos size)⟩,
  ⟨moreFacts,.and (.eq (u (.var 7)) two) (.and (.eq size two)
    (.and (.eq (.add inc dec) two) (.and (.eq (.add pos oneVal) inc) (stored 13 pos z))))⟩]

theorem miniCheck64 : generated .w64 = some expectedVCs := rfl
theorem miniCheck32 : generated .w32 = some expectedVCs := rfl

open Examples.Replay Replay
variable (w : WordWidth)

/- Fix the context and slot prefix for each instruction before splitting on
the width. This keeps reduction of the register tables on closed terms. -/
def sliceScope : NomScope := {noms := ⟨[0],[],[],[],[],[]⟩,pos := [0,1]}

def sliceArgs (t : RawFuncTypes) : Ctx :=
  checkpoint t (ports [] [] {}) 3 [] 1 [0] none [0] [0,1] [] false
    [.cap 0 none,.val 2,.val 1,.val 0] [] []

def sliceStart (t : RawFuncTypes) : Ctx :=
  {sliceArgs t with
   cs := #[some whole,some top],live := 2,top := some 1
   undo := .cap 1 none :: (sliceArgs t).undo}

def fillGuard := {sliceStart (fillT w) with
  vs := ⟨(fillT w).vs.toList.take 4 |>.map some⟩
  undo := .val 3 :: (sliceStart (fillT w)).undo
  calls := [3]}

def reserveIdx (x : Ctx) := {x with vs := x.vs.push none}

def withIdx (x : Ctx) :=
  {x with vs := x.vs.push (some idx),nonempty := [(lo,hi)],undo := [.val 4]}

/-- The first five instructions are identical for the read and write paths. -/
def splitCtx (t : RawFuncTypes) (x : Ctx) (n : Nat) : Ctx :=
  {x with vs := ⟨(t.vs.toList.take n).map some⟩
          names := {x.names with pos := [2,3,0,1]}
          nonempty := [(.var 2,.var 3),(lo,hi)]
          undo := ((List.range' 4 (n-4)).reverse.map Verify.Edit.val)}

def fillPtr (n : Nat) := splitCtx (fillT w) (fillGuard w) n

def fillMem (nc : Nat) (live : List Nat) (edits : List Verify.Edit) :=
  checkpoint (fillT w) (ports [] [] {}) 14 [] nc live (some 1) [0] [2,3,0,1]
    [(2,3),(0,1)] false edits [3] []

def fillSplit := fillMem w 4 [1,2,3]
  (.cap 3 none :: .cap 2 none :: taken (fillT w) 0 :: (fillPtr w 14).undo)
def fillCell := fillMem w 6 [1,2,4,5]
  (.cap 5 none :: .cap 4 none :: taken (fillT w) 3 :: (fillSplit w).undo)
def fillSuffix := fillMem w 7 [1,2,6]
  (.cap 6 none :: taken (fillT w) 5 :: taken (fillT w) 4 :: (fillCell w).undo)
def fillJoined := fillMem w 8 [1,7]
  (.cap 7 none :: taken (fillT w) 6 :: taken (fillT w) 2 :: (fillSuffix w).undo)
def fillRet := fillMem w 8 [1] (taken (fillT w) 7 :: (fillJoined w).undo)

theorem storeChecked :
    Checked (env w) (fill w) (fillPtr w 14) (part (fillT w) 12 2)
      (accessMem 0 2 (.store 12 6 4 [] none [3]) (.ret [] [7] {}))
      (fillRet w) (fillJoined w) (fillT w) := by
  refine instr (a := fillSplit w) (v := part (fillT w) 14 2) ?_ ?_ <|
    instr (a := fillCell w) (v := part (fillT w) 14 4) ?_ ?_ <|
    instr (a := fillCell w) (v := part (fillT w) 14 6) ?_ ?_ <|
    instr (a := fillSuffix w) (v := part (fillT w) 14 6) ?_ ?_ <|
    instr (a := fillJoined w) (v := part (fillT w) 14 7) ?_ ?_ <|
    ⟨?_,?_⟩
  all_goals cases w <;> rfl

theorem fillAccess :
    Checked (env w) (fill w) (withIdx (fillGuard w)) (part (fillT w) 5 2)
      (access 0 2 (.store 12 6 4 [] none [3]) (.ret [] [7] {}))
      (fillRet w) (fillJoined w) (fillT w) := by
  refine instr (a := fillPtr w 8) (v := part (fillT w) 5 2) ?_ ?_ <|
    instr (a := fillPtr w 9) (v := part (fillT w) 8 2) ?_ ?_ <|
    instr (a := fillPtr w 10) (v := part (fillT w) 9 2) ?_ ?_ <|
    instr (a := fillPtr w 12) (v := part (fillT w) 10 2) ?_ ?_ <|
    instr (a := fillPtr w 14) (v := part (fillT w) 12 2) ?_ ?_ (storeChecked w)
  all_goals cases w <;> rfl

def fillDone := checkpoint (fillT w) (ports [] [] {}) 14 (List.range' 4 10) 8 [0,1]
  (some 1) [0] [0,1] [] false (fillGuard w).undo [3] []

def withoutMem (x : Ctx) (i : Nat) := {x with
  cs := x.cs.setIfInBounds i none
  live := 1
  undo := [.cap i (some whole)]}

theorem fillBody :
    Checked (env w) (fill w) (sliceStart (fillT w)) {} (fill w).body
      (fillDone w) (fillDone w) (fillT w) := by
  refine MultiReplay.call (after := fillGuard w) (current := part (fillT w) 3 2) ?_ ?_ <|
    Replay.binary (res := reserveIdx (fillGuard w)) (mid := fillDone w)
    (r := {fillDone w with undo := []}) (u := withoutMem (fillDone w) 0)
    (v := {fillDone w with undo := []}) (next := fillT w)
    ?_ ?_ ?_ ?_ (fillAccess w) ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals cases w <;> rfl

theorem fillChecked : MultiReplay.Checked (env w) (fill w) [3] (fillT w) :=
  MultiReplay.Checked.ofBody (scope := sliceScope) (params := sliceArgs (fillT w)) (start := sliceStart (fillT w))
    (by cases w <;> rfl) rfl rfl (by cases w <;> rfl) rfl (fillBody w) rfl rfl rfl

def chaseTarget := ports [(3,wordTy w)] [(2,whole),(3,top)] {}
def chaseMoved := checkpoint (chaseT w) (chaseTarget w) 3 [] 2 [] none [0] [0,1] [] false
  (taken (chaseT w) 1 :: taken (chaseT w) 0 :: (sliceStart (chaseT w)).undo) [] []
def chaseGuard := checkpoint (chaseT w) (chaseTarget w) 4 [] 4 [2,3] (some 3) [0] [0,1] [] true
  (.cap 3 none :: .cap 2 none :: .val 3 :: (chaseMoved w).undo) [] []
def chasePtr (n : Nat) := splitCtx (chaseT w) (chaseGuard w) n

def chaseMem (nv nc : Nat) (live : List Nat) (edits : List Verify.Edit) :=
  checkpoint (chaseT w) (chaseTarget w) nv [] nc live (some 3) [0] [2,3,0,1]
    [(2,3),(0,1)] true edits [] []

def chaseSplit := chaseMem w 14 6 [3,4,5]
  (.cap 5 none :: .cap 4 none :: taken (chaseT w) 2 :: (chasePtr w 14).undo)
def chaseCell := chaseMem w 14 8 [3,4,6,7]
  (.cap 7 none :: .cap 6 none :: taken (chaseT w) 5 :: (chaseSplit w).undo)
def chaseLoad := chaseMem w 15 8 [3,4,6,7] (.val 14 :: (chaseCell w).undo)
def chaseSuffix := chaseMem w 15 9 [3,4,8]
  (.cap 8 none :: taken (chaseT w) 7 :: taken (chaseT w) 6 :: (chaseLoad w).undo)
def chaseJoined := chaseMem w 15 10 [3,9]
  (.cap 9 none :: taken (chaseT w) 8 :: taken (chaseT w) 4 :: (chaseSuffix w).undo)
def chaseSwitch := chaseMem w 16 10 [3,9] (.val 15 :: (chaseJoined w).undo)
def chaseArm := {chaseSwitch w with undo := []}
def chaseBack := {chaseArm w with
  cs := ⟨List.replicate 10 none⟩
  top := none
  live := 0
  undo := [taken (chaseT w) 3,taken (chaseT w) 9]}

theorem followChecked :
    Checked (env w) (chase w) (chaseJoined w) (part (chaseT w) 15 9) follow
      (chaseSwitch w) (chaseSwitch w) (chaseT w) := by
  refine instr (a := chaseSwitch w) (v := part (chaseT w) 15 10) ?_ ?_ <|
    Replay.binary (res := chaseSwitch w) (mid := chaseSwitch w)
    (l := chaseArm w) (r := chaseArm w) (start := chaseT w) (next := chaseT w)
    (y := withoutMem (chaseArm w) 9) (z := chaseArm w) (u := chaseBack w) (v := chaseArm w)
    ?_ ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals cases w <;> rfl

theorem loadChecked :
    Checked (env w) (chase w) (chasePtr w 14) (part (chaseT w) 12 4)
      (accessMem 2 4 (.load 12 6 6 [] none [14] none) follow)
      (chaseSwitch w) (chaseSwitch w) (chaseT w) := by
  refine instr (a := chaseSplit w) (v := part (chaseT w) 14 4) ?_ ?_ <|
    instr (a := chaseCell w) (v := part (chaseT w) 14 6) ?_ ?_ <|
    instr (a := chaseLoad w) (v := part (chaseT w) 14 8) ?_ ?_ <|
    instr (a := chaseSuffix w) (v := part (chaseT w) 15 8) ?_ ?_ <|
    instr (a := chaseJoined w) (v := part (chaseT w) 15 9) ?_ ?_ (followChecked w)
  all_goals cases w <;> rfl

theorem chaseAccess :
    Checked (env w) (chase w) (withIdx (chaseGuard w)) (part (chaseT w) 5 4)
      (access 2 4 (.load 12 6 6 [] none [14] none) follow)
      (chaseSwitch w) (chaseSwitch w) (chaseT w) := by
  refine instr (a := chasePtr w 8) (v := part (chaseT w) 5 4) ?_ ?_ <|
    instr (a := chasePtr w 9) (v := part (chaseT w) 8 4) ?_ ?_ <|
    instr (a := chasePtr w 10) (v := part (chaseT w) 9 4) ?_ ?_ <|
    instr (a := chasePtr w 12) (v := part (chaseT w) 10 4) ?_ ?_ <|
    instr (a := chasePtr w 14) (v := part (chaseT w) 12 4) ?_ ?_ (loadChecked w)
  all_goals cases w <;> rfl

def chaseDone := checkpoint (chaseT w) (chaseTarget w) 16 (List.range' 4 12) 10 [2,3]
  (some 3) [0] [0,1] [] true (chaseGuard w).undo [] []

theorem chaseBody :
    Checked (env w) (chase w) (sliceStart (chaseT w)) {} (chase w).body
      (chaseDone w) (chaseDone w) (chaseT w) := by
  refine enterLoop (a := chaseMoved w) (b := chaseGuard w) (v := part (chaseT w) 3 2)
    ?_ ?_ ?_ ?_ ?_ <|
    Replay.binary (res := reserveIdx (chaseGuard w)) (mid := chaseDone w)
    (r := {chaseDone w with undo := []}) (u := withoutMem (chaseDone w) 2)
    (v := {chaseDone w with undo := []}) (next := chaseT w)
    ?_ ?_ ?_ ?_ (chaseAccess w) ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals cases w <;> rfl

theorem chaseChecked : MultiReplay.Checked (env w) (chase w) [] (chaseT w) :=
  MultiReplay.Checked.ofBody (scope := sliceScope) (params := sliceArgs (chaseT w))
    (start := sliceStart (chaseT w)) (by cases w <;> rfl) rfl rfl (by cases w <;> rfl) rfl
    (chaseBody w) rfl rfl rfl

def parentArgs := add emptyCtx 0 (wordTy w)
def parentStart := {initial with
  vs := #[some (wordTy w)]
  undo := [.cap 0 none,.val 0]}
def parentDone := add (parentStart w) 1 u32

theorem parentBody :
    Checked (env w) (parentOf w) (parentStart w) {} (parentOf w).body
      (parentDone w) (parentDone w) (parentT w) := by
  refine instr (a := parentDone w) (v := part (parentT w) 1 1) ?_ ?_ <|
    ⟨?_,?_⟩
  all_goals cases w <;> rfl

theorem parentChecked : MultiReplay.Checked (env w) (parentOf w) [] (parentT w) :=
  MultiReplay.Checked.ofBody (scope := {}) (params := parentArgs w) (start := parentStart w)
    (by cases w <;> rfl) rfl rfl (by cases w <;> rfl) rfl (parentBody w) rfl rfl rfl

/- Main first splits off an empty initialized prefix. The loop carries
that prefix, the remaining uninitialized suffix, the base and the stack. -/
def initTarget := ports [(11,len 0 2),(12,len 2 1)]
  [(7,mem 0 2),(8,mem 2 1 .uninit),(9,.base 0 lo hi),(10,top)] {pos := [2]}

def mainCtx (nv : Nat) (holes : List Nat) (nc : Nat) (live : List Nat)
    (edits : List Verify.Edit) (calls : List Nat := []) :=
  checkpoint (mainT w) initTarget nv holes nc live (some 0) [0] [0,1] [] false edits calls []

def divisible := mainCtx w 8 [] 3 [0,1,2] [.val 7]
def cast := mainCtx w 9 [] 4 [0,2,3] [.cap 3 none,.val 8,taken (mainT w) 1,.val 7]
def constant := add (cast w) 9 u32
def emptyLen := add (constant w) 10 (len 0 0)
def emptySplit := mainCtx w 11 [] 6 [0,2,4,5]
  (.cap 5 none :: .cap 4 none :: taken (mainT w) 3 :: (emptyLen w).undo)
def initStart := mainCtx w 11 [] 7 [0,2,5,6]
  (.cap 6 none :: taken (mainT w) 4 :: (emptySplit w).undo)
def initMoved := checkpoint (mainT w) initTarget 11 [] 7 [] none [0] [0,1] [] false
  ([0,2,5,6].map (taken (mainT w)) ++ (initStart w).undo) [] []

def atLoop (nv : Nat) (holes : List Nat) (nc : Nat) (live : List Nat)
    (edits : List Verify.Edit) (calls : List Nat := []) :=
  checkpoint (mainT w) initTarget nv holes nc live (some 10) [0] [2,0,1] [] true edits calls []

def initHead := atLoop w 13 [] 11 [7,8,9,10]
  (.cap 10 none :: .cap 9 none :: .cap 8 none :: .cap 7 none ::
    .val 12 :: .val 11 :: (initMoved w).undo)
def initReserved := atLoop w 16 [13,14,15] 11 [7,8,9,10] (initHead w).undo
def initEmpty := atLoop w 16 [14,15] 11 [7,8,9,10] [.val 13]
def suffixEmpty := atLoop w 16 [14,15] 12 [7,9,10,11] [.cap 11 none,taken (mainT w) 8,.val 13]
def suffixFull := atLoop w 16 [14,15] 13 [7,9,10,12]
  (.cap 12 none :: taken (mainT w) 11 :: (suffixEmpty w).undo)
def prefixFull := atLoop w 16 [14,15] 14 [9,10,13]
  (.cap 13 none :: taken (mainT w) 12 :: taken (mainT w) 7 :: (suffixFull w).undo)
def readyToCall := atLoop w 16 [14,15] 15 [9,10,14]
  (.cap 14 none :: taken (mainT w) 13 :: (prefixFull w).undo)
def afterFill := atLoop w 16 [14,15] 16 [9,10,15]
  (.cap 15 none :: taken (mainT w) 14 :: (readyToCall w).undo) [1]
def afterChase := atLoop w 17 [14,15] 17 [9,10,16]
  (.cap 16 none :: .val 16 :: taken (mainT w) 15 :: (afterFill w).undo) [2,1]
def dropped := atLoop w 17 [14,15] 18 [9,10,17]
  (.cap 17 none :: taken (mainT w) 16 :: (afterChase w).undo) [2,1]
def uncast := atLoop w 18 [14,15] 19 [9,10,18]
  (.cap 18 none :: .val 17 :: taken (mainT w) 17 :: (dropped w).undo) [2,1]
def freed := atLoop w 18 [14,15] 19 [10]
  (taken (mainT w) 18 :: taken (mainT w) 9 :: (uncast w).undo) [2,1]

theorem invokeChecked :
    Checked (env w) (main w) (readyToCall w) (part (mainT w) 16 14)
      invoke (freed w) (freed w) (part (mainT w) 18 19) := by
  refine MultiReplay.call (after := afterFill w) (current := part (mainT w) 16 15) ?_ ?_ <|
    MultiReplay.call (after := afterChase w) (current := part (mainT w) 16 16) ?_ ?_ <|
    instr (a := dropped w) (v := part (mainT w) 17 17) ?_ ?_ <|
    instr (a := uncast w) (v := part (mainT w) 17 18) ?_ ?_ <|
    instr (a := freed w) (v := part (mainT w) 18 19) ?_ ?_ <|
    ⟨?_,?_⟩
  all_goals cases w <;> rfl

theorem runChecked :
    Checked (env w) (main w) (initEmpty w) (part (mainT w) 16 11)
      run (freed w) (freed w) (part (mainT w) 18 19) := by
  refine instr (a := suffixEmpty w) (v := part (mainT w) 16 11) ?_ ?_ <|
    instr (a := suffixFull w) (v := part (mainT w) 16 12) ?_ ?_ <|
    instr (a := prefixFull w) (v := part (mainT w) 16 13) ?_ ?_ <|
    instr (a := readyToCall w) (v := part (mainT w) 16 14) ?_ ?_ (invokeChecked w)
  all_goals cases w <;> rfl

def initMid := atLoop w 18 (List.range' 13 5) 19 [7,8,9,10] (initHead w).undo [2,1]
def initDone := atLoop w 24 (List.range' 13 11) 23 [7,8,9,10] (initHead w).undo [2,1]
def atZero (nv nc : Nat) (live : List Nat) (edits : List Verify.Edit) :=
  checkpoint (mainT w) initTarget nv [13,16,17] nc live (some 10) [0] [3,2,0,1]
    [(2,3)] true edits [2,1] []

def initMore := atZero w 18 19 [7,8,9,10] [.val 15,.val 14]
def singleLen := add (initMore w) 18 (len 2 3)
def tailPtr := add (add (singleLen w) 19 (p 0 2)) 20 (p 2 1)
def singlePtr := add (add (tailPtr w) 21 (p 2 3)) 22 (p 3 1)
def singleMem := atZero w 23 21 [7,9,10,19,20]
  (.cap 20 none :: .cap 19 none :: taken (mainT w) 8 :: (singlePtr w).undo)
def putMem := atZero w 23 22 [7,9,10,20,21]
  (.cap 21 none :: taken (mainT w) 19 :: (singleMem w).undo)
def extendMem := atZero w 23 23 [9,10,20,22]
  (.cap 22 none :: taken (mainT w) 21 :: taken (mainT w) 7 :: (putMem w).undo)
def extendLen := add (extendMem w) 23 (len 0 3)
def initBack := {extendLen w with
  cs := ⟨List.replicate 23 none⟩
  top := none
  live := 0
  undo := [10,9,20,22].map (taken (mainT w)) ++ (extendLen w).undo}

theorem putChecked :
    Checked (env w) (main w) (singlePtr w) (part (mainT w) 21 19)
      putZero (initBack w) (extendLen w) (mainT w) := by
  refine instr (a := singleMem w) (v := part (mainT w) 23 19) ?_ ?_ <|
    instr (a := putMem w) (v := part (mainT w) 23 21) ?_ ?_ <|
    instr (a := extendMem w) (v := part (mainT w) 23 22) ?_ ?_ <|
    instr (a := extendLen w) (v := part (mainT w) 23 23) ?_ ?_ <|
    ⟨?_,?_⟩
  all_goals cases w <;> rfl

theorem zeroChecked :
    Checked (env w) (main w) (initMore w) (part (mainT w) 18 19)
      zero (initBack w) (extendLen w) (mainT w) := by
  refine instr (a := singleLen w) (v := part (mainT w) 18 19) ?_ ?_ <|
    instr (a := tailPtr w) (v := part (mainT w) 19 19) ?_ ?_ <|
    instr (a := singlePtr w) (v := part (mainT w) 21 19) ?_ ?_ (putChecked w)
  all_goals cases w <;> rfl

theorem initLoopChecked :
    Checked (env w) (main w) (initStart w) (part (mainT w) 11 6)
      initLoop (initDone w) (initDone w) (mainT w) := by
  refine enterLoop (a := initMoved w) (b := initHead w) (v := part (mainT w) 11 7)
    ?_ ?_ ?_ ?_ ?_ <|
    Replay.binary (res := initReserved w) (mid := initMid w)
      ?_ ?_ ?_ ?_ (runChecked w) ?_ ?_ ?_ (zeroChecked w) ?_ ?_
  all_goals cases w <;> rfl

theorem initChecked :
    Checked (env w) (main w) (divisible w) (part (mainT w) 8 3)
      init (initDone w) (initDone w) (mainT w) := by
  refine instr (a := cast w) (v := part (mainT w) 8 3) ?_ ?_ <|
    instr (a := constant w) (v := part (mainT w) 9 4) ?_ ?_ <|
    instr (a := emptyLen w) (v := part (mainT w) 10 4) ?_ ?_ <|
    instr (a := emptySplit w) (v := part (mainT w) 11 4) ?_ ?_ <|
    instr (a := initStart w) (v := part (mainT w) 11 6) ?_ ?_ (initLoopChecked w)
  all_goals cases w <;> rfl

def allocated := mainCtx w 7 [] 3 [0,1,2] [.cap 2 none,.cap 1 none,.val 6,.val 5,.val 4]
def divReserved := reserveIdx (allocated w)
def divDone := mainCtx w 24 (List.range' 7 17) 23 [0,1,2] (allocated w).undo [2,1]
def divFail := {divDone w with undo := []}
def freeFail := mainCtx w 24 (List.range' 7 17) 23 [0]
  [taken (mainT w) 1,taken (mainT w) 2] [2,1]

theorem divChecked :
    Checked (env w) (main w) (allocated w) (part (mainT w) 7 3)
      (.branch (.brDivLen 4 4 7) [init,.step (.mem (.freeCell 5 2 1)) (.ret [0] [] {})])
      (divDone w) (divDone w) (mainT w) := by
  refine Replay.binary (res := divReserved w) (mid := divDone w)
    (r := divFail w) (u := freeFail w) (v := freeFail w)
    ?_ ?_ ?_ ?_ (initChecked w) ?_ ?_ ?_
    (instr (a := freeFail w) (v := mainT w) ?_ ?_ ⟨?_,?_⟩) ?_ ?_
  all_goals cases w <;> rfl

def mainConst := add initial 0 (wordTy w)
def mainAlign := add (mainConst w) 1 (wordTy w)
def mainSize := add (mainAlign w) 2 (wordTy w)
def nonzero := add {mainSize w with undo := []} 3 .nz
def allocReserved := checkpoint (mainT w) initTarget 7 [4,5,6] 3 [0] (some 0)
  [] [] [] false [.val 3] [] []
def allocDone := checkpoint (mainT w) initTarget 24 (List.range' 4 20) 23 [0] (some 0)
  [] [] [] false [.val 3] [2,1] []
def mainDone := checkpoint (mainT w) initTarget 24 (List.range' 3 21) 23 [0] (some 0)
  [] [] [] false (mainSize w).undo [2,1] []

theorem allocChecked :
    Checked (env w) (main w) (nonzero w) (part (mainT w) 4 1)
      allocate (allocDone w) (allocDone w) (mainT w) := by
  let fail := {allocDone w with undo := []}
  refine Replay.binary (res := allocReserved w) (mid := allocDone w)
    (r := fail) (u := fail) (v := fail)
    ?_ ?_ ?_ ?_ (divChecked w) ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals cases w <;> rfl

theorem mainBody :
    Checked (env w) (main w) initial {} (main w).body (mainDone w) (mainDone w) (mainT w) := by
  let fail := {mainDone w with undo := []}
  refine instr (a := mainConst w) (v := part (mainT w) 0 1) ?_ ?_ <|
    instr (a := mainAlign w) (v := part (mainT w) 1 1) ?_ ?_ <|
    instr (a := mainSize w) (v := part (mainT w) 2 1) ?_ ?_ <|
    Replay.binary (res := reserveIdx (mainSize w)) (mid := mainDone w)
    (r := fail) (u := fail) (v := fail)
    ?_ ?_ ?_ ?_ (allocChecked w) ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals cases w <;> rfl

theorem mainChecked : MultiReplay.Checked (env w) (main w) [2,1] (mainT w) :=
  MultiReplay.Checked.ofBody (scope := {}) (params := emptyCtx) (start := initial)
    (by cases w <;> rfl) rfl rfl rfl rfl (mainBody w) rfl rfl rfl

theorem replay :
    verifyProg (program w) = .ok () ∧ RawProgTypes.build (program w) = some (types w) :=
  MultiReplay.replayProg (env := env w) (by cases w <;> rfl) rfl rfl rfl rfl rfl rfl rfl
    (MultiReplay.CheckedFuncs.cons (mainChecked w)
      (.cons (fillChecked w) (.cons (chaseChecked w) (.cons (parentChecked w) .nil))))
    (by cases w <;> rfl)

open ForestChaseVC

def CellOK (e : AbsEnv) : Prop :=
  (e.bufs 0).len = 2 ∧ (e.bufs 1).len = 2 ∧ ValidForest (e.bufs 0)
def FilledOK (e : AbsEnv) : Prop := e.vals 1 = 2 ∧ CellOK e

theorem small {x : Nat} (h : x ≤ 2) : x % (2^64) = x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

theorem inRange {e : AbsEnv} {i : Nat} (f : FilledOK e) (h : (test i).eval e) :
    e.vals i % (2^64) < 2 := by
  change e.vals i % (2^64) < e.vals 1 % (2^64) at h
  rw [f.1] at h
  exact h

theorem indexBound {e : AbsEnv} {i : Nat} (f : FilledOK e) (h : (test i).eval e) :
    (indexOf i).eval e < 2 := by
  change 0 + e.vals i % (2^64) % (2^64) < 2
  rw [Nat.zero_add,Nat.mod_mod]
  exact inRange f h

theorem loadBound {e : AbsEnv} (f : FilledOK e) (h : (test 3).eval e) :
    loaded.eval e < 2 := by
  have bound := indexBound f h
  rw [← f.2.1] at bound ⊢
  exact f.2.2.2 _ bound

def InitOK (e : AbsEnv) : Prop :=
  e.vals 7 = 2 ∧ (e.bufs 0).len = 2 ∧ e.vals 11 + e.vals 12 = 2 ∧
  (e.bufs 1).len = e.vals 11 ∧ ValidForest (e.bufs 0)

theorem initLengths {e : AbsEnv} (h : InitOK e) :
    e.vals 11 ≤ 2 ∧ e.vals 12 ≤ 2 := by
  rw [← h.2.2.1]
  exact ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩

theorem finished {e : AbsEnv} (h : InitOK e) (done : doneFact.eval e) :
    (u (.var 7)).eval e = 2 ∧ CellOK e := by
  change e.vals 12 % (2^64) = 0 at done
  rw [small (initLengths h).2] at done
  have sum := h.2.2.1
  rw [done,Nat.add_zero] at sum
  refine ⟨?_,h.2.1,h.2.2.2.1.trans sum,h.2.2.2.2⟩
  change e.vals 7 % (2^64) = 2
  rw [h.1]

theorem progress {e : AbsEnv} (h : InitOK e) (more : ¬doneFact.eval e) :
    pos.eval e = (e.bufs 1).len ∧ pos.eval e < (e.bufs 0).len ∧
    inc.eval e + dec.eval e = 2 ∧ pos.eval e + 1 = inc.eval e := by
  obtain ⟨left,right⟩ := initLengths h
  change e.vals 12 % (2^64) ≠ 0 at more
  rw [small right] at more
  have step : e.vals 11 + 1 + (e.vals 12 - 1) = 2 := by
    rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.pos_of_ne_zero more),h.2.2.1]
  have next : e.vals 11 + 1 ≤ 2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq step)
  have tail : e.vals 12 - 1 ≤ 2 := Nat.le_trans (Nat.sub_le _ _) right
  change 0 + e.vals 11 % (2^64) = _ ∧ 0 + e.vals 11 % (2^64) < _ ∧
    (e.vals 11 % (2^64) + 1) % (2^64) + (e.vals 12 % (2^64) - 1) % (2^64) = 2 ∧
    0 + e.vals 11 % (2^64) + 1 = (e.vals 11 % (2^64) + 1) % (2^64)
  rw [small left,small right,small next,small tail,Nat.zero_add,h.2.1,h.2.2.2.1]
  exact ⟨rfl,next,step,rfl⟩

theorem count_eq (e : AbsEnv) : count.eval e = 2 := by
  change ((u bytes).eval e / 4) % (2^64) = 2
  rw [show (u bytes).eval e = 8 from rfl]

theorem allVCs : ArithVC.allHold expectedVCs := by
  simp only [expectedVCs,ArithVC.cons_allHold]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ArithVC.nil_allHold⟩
  · exact fun _ _ => True.intro
  · intro e hs
    have f : FilledOK e := hs _ (.tail _ (.tail _ (.head _)))
    have h := indexBound (i := 2) f (hs _ (.head _))
    exact Nat.lt_of_lt_of_eq h f.2.1.symm
  · intro e hs
    have f : FilledOK e := hs _ (.tail _ (.tail _ (.head _)))
    have arg : e.vals 4 ≤ e.vals 2 % (2^64) := hs _ (.tail _ (.head _))
    have parent := Nat.lt_of_le_of_lt arg (inRange (i := 2) f (hs _ (.head _)))
    rw [← f.2.1] at parent
    have bound := Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.mod_le (e.vals 4 % (2^64)) 4294967296) (Nat.mod_le _ _)) parent
    exact ⟨f.1,f.2.1,f.2.2.1,f.2.2.2.set (idx := (indexOf 2).eval e) bound⟩
  · intro e hs
    exact (show FilledOK e from hs _ (.tail _ (.tail _ (.head _))))
  · intro e hs
    have h : FilledOK e ∧ e.vals 2 < 2 := hs _ (.head _)
    exact ⟨h.1,Nat.lt_of_le_of_lt (Nat.mod_le _ _) h.2⟩
  · intro e hs
    have h : FilledOK e ∧ e.vals 3 < 2 := hs _ (.tail _ (.head _))
    have bound := indexBound (i := 3) h.1 (hs _ (.head _))
    rw [← h.1.2.2.1] at bound
    exact bound
  · intro e hs
    have h : FilledOK e ∧ e.vals 3 < 2 := hs _ (.tail _ (.tail _ (.head _)))
    have bound := loadBound h.1 (hs _ (.tail _ (.head _)))
    exact ⟨h.1,Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound⟩
  · intro e hs
    have h : FilledOK e ∧ e.vals 3 < 2 := hs _ (.tail _ (.tail _ (.head _)))
    exact loadBound h.1 (hs _ (.tail _ (.head _)))
  · intro e hs
    have h : FilledOK e ∧ e.vals 3 < 2 := hs _ (.head _)
    change ¬¬ (e.vals 3 % (2^64) < e.vals 1 % (2^64))
    rw [h.1.1]
    exact fun no => no (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h.2)
  · intro e _
    exact Nat.le_trans (Nat.mod_le (e.vals 0 % (2^64)) 4294967296) (Nat.mod_le _ _)
  · intro e _
    change 8 = count.eval e * 4
    rw [count_eq]
  · intro e _
    have n := count_eq e
    refine ⟨n,n,?_,rfl,?_⟩
    · change 0 + count.eval e = 2
      rw [Nat.zero_add,n]
    · intro i _
      change 0 < count.eval (e.bind 0 i)
      rw [count_eq]
      exact Nat.zero_lt_succ 1
  · intro e hs
    have h := finished (e := e) (hs _ (.tail _ (.head _))) (hs _ (.head _))
    exact ⟨rfl,h.1.trans h.2.1.symm⟩
  · intro e hs
    exact finished (e := e) (hs _ (.tail _ (.head _))) (hs _ (.head _))
  · intro e hs
    have h : (u (.var 7)).eval e = 2 ∧ CellOK e := hs _ (.head _)
    exact ⟨rfl,h.1.trans h.2.1.symm⟩
  · intro e hs
    have h : (u (.var 7)).eval e = 2 ∧ CellOK e := hs _ (.head _)
    exact ⟨h,Nat.zero_lt_succ 1⟩
  · intro e hs
    have h := progress (e := e) (hs _ (.tail _ (.head _))) (hs _ (.head _))
    exact ⟨h.1,h.2.1⟩
  · intro e hs
    have h : InitOK e := hs _ (.tail _ (.head _))
    have step := progress h (hs _ (.head _))
    have sizePos : 0 < (e.bufs 0).len := by rw [h.2.1]; exact Nat.zero_lt_succ 1
    have len : e.vals 7 % (2^64) = 2 := by rw [h.1]
    exact ⟨len,h.2.1,step.2.2.1,step.2.2.2,h.2.2.2.2.set (idx := pos.eval e) sizePos⟩

theorem bundle (w : WordWidth) : ClosedDeadArmBundle (program w) [(2,[0],0)] :=
  vcgen_sound (program w) (types w) plan anns expectedVCs ⟨rfl,rfl⟩ rfl
    (replay w).1 (replay w).2 (by cases w with
      | w32 => exact miniCheck32
      | w64 => exact miniCheck64) allVCs

end Forest

namespace Rotated

/-- P.Option packages a byte span together with its linear base and memory. -/
def optionDecl : PackDecl where
  disc := .nicheNull 0
  slotCount := 2
  arms := [{valTypes := []},
    {existsQuant := {cells := [0],pos := [0,1]}
     valTypes := [.ptr (.bits (.int .u8) true) (.cell 0) lo hi,.len 1 lo hi]
     hiddenCaps := [.base 0 lo hi,.mem (.bits (.int .u8) true) 0 lo hi .uninit]}]

def openTest : NarrowCond := .brOpenPack 0 [] 0 none [5,6] (some 3)
  [⟨{},[],[],[]⟩,⟨{cells := [1],pos := [2,3]},[7,8],[],[4,5]⟩]

def done : Expr := .ret [0] [] {}
def entryTest := NarrowCond.brLt 9 8 10

def inner : Expr :=
  .loop [9] [0] {} [(11,wordTy .w64)] [(6,top)] {} <|
    .branch (.brLt 0 8 12) [.contLoop [0] [6] {},done]

def rotated : Expr := .branch entryTest [inner,.ret [9] [] {}]

def original : Expr :=
  .loop [9] [0] {} [(10,wordTy .w64)] [(6,top)] {} <|
    .branch (.brLt 10 8 11) [.contLoop [0] [6] {},.ret [10] [] {}]

def wrap (body : Expr) (n : Nat) : Func where
  id := 0
  paramVals := []
  paramCaps := []
  retVals := [wordTy .w64]
  retCaps := []
  numVals := n
  numCaps := 7
  numPacks := 1
  body := .step (.pure (.const .u64 1) [] 0) <|
    .branch (.brNz 0 1) [
      .branch (.brAllocCell 1 0 1 0 0 1 2 3 4 1 2) [
        .step (.mem (.mkPack 0 [] 1 0 {cells := [(0,0)],pos := [(0,lo),(1,hi)]}
          none [5,6] (some 3) [3,2] [] [2,1])) <|
        .branch openTest [done,
          .step (.mem (.freeCell 7 4 5)) <|
          .step (.pure (.const .u64 0) [] 9) body],
        done],done]

def fn := wrap rotated 13
def program : Prog :=
  {schema := [],packs := [(0,optionDecl)],sigs := [],statics := [],externs := [],main := 0,
   funcs := [fn],wordWidth := .w64}

def env : Env :=
  let packs := Table.nil.put 0 optionDecl
  ⟨program,.nil,packs,representations packs [0],.nil,Table.nil.put 0 fn,.nil,.nil⟩

def span : V := .ptr byte (.cell 1) (.var 2) (.var 3)
def range : V := .len 1 (.var 2) (.var 3)
def indexTy : V := .idx 1 (.var 2) (.var 3)
def slots : RawFuncTypes :=
  ⟨#[wordTy .w64,.nz,.len 1 lo hi,.ptr byte (.cell 0) lo hi,.align 0 lo 1,
     .packSlot 0 [] 0 0 false .own,.packSlot 0 [] 0 1 false .own,span,range,
     wordTy .w64,indexTy,wordTy .w64,indexTy],
   #[top,.mem byte 0 lo hi .uninit,.base 0 lo hi,.packCap 0 [] 0,
     .base 1 (.var 2) (.var 3),.mem byte 1 (.var 2) (.var 3) .uninit,top]⟩

def types : RawProgTypes := Table.nil.put 0 slots
def path : BranchPath := [0,0,0,0,1,0,0]
def plan : DeadArmPlan := [⟨0,path,entryTest,0⟩]
def anns : LoopAnns := {loopInvs := [⟨0,path ++ [0],.eq (.var 8) (.const 1),[]⟩]}

/-- O3 hoists the first guard and substitutes the next index on the back edge. -/
theorem rotation : Passes.StructOpt.rotate (wrap original 12) = some fn := rfl

open Examples.Replay Replay

def target := ports [(11,wordTy .w64)] [(6,top)] {}
def outer (nv : Nat) (holes : List Nat) (nc : Nat) (live cells pos : List Nat)
    (edits : List Verify.Edit) (packs : List Nat := []) :=
  checkpoint slots target nv holes nc live (some 0) cells pos [] false edits [] packs

def start := add initial 0
def nz := add {start with undo := []} 1 .nz
def allocRes := outer 5 [2,3,4] 3 [0] [] [] [.val 1]
def alloc := outer 5 [] 3 [0,1,2] [0] [0,1] [.cap 2 none,.cap 1 none,.val 4,.val 3,.val 2]
def packed := outer 7 [] 4 [0,3] [0] [0,1]
  (.cap 3 none :: .val 6 :: .val 5 :: taken slots 1 :: taken slots 2 :: alloc.undo) [0]
def consumed := outer 7 [] 4 [0] [0] [0,1] (taken slots 3 :: packed.undo) [0]
def reserved := outer 9 [7,8] 6 [0] [0] [0,1] consumed.undo [0]
def opened := outer 9 [] 6 [0,4,5] [1,0] [2,3,0,1]
  [.cap 5 none,.cap 4 none,.val 8,.val 7] [0]
def released := outer 9 [] 6 [0] [1,0] [2,3,0,1] (taken slots 5 :: taken slots 4 :: opened.undo) [0]
def guardCtx := add released 9
def inside := checkpoint slots target 11 [] 6 [0] (some 0) [1,0] [2,3,0,1]
  [(2,3)] false [.val 10] [] [0]
def loopDone := checkpoint slots target 13 [12] 7 [6] (some 6) [1,0] [2,3,0,1]
  [(2,3)] true [.cap 6 none,.val 11,taken slots 0,.val 10] [] [0]
def guardDone := outer 13 [10,11,12] 7 [0] [1,0] [2,3,0,1] guardCtx.undo [0]
def packDone := outer 13 (List.range' 7 6) 7 [0] [0] [0,1] consumed.undo [0]
def allocDone := {outer 13 (List.range' 2 11) 7 [0] [] [] nz.undo with nextPack := 1}
def finalCtx := {outer 13 (List.range' 1 12) 7 [0] [] [] start.undo with nextPack := 1}

theorem innerChecked :
    Checked env fn inside (part slots 11 6) inner loopDone loopDone slots := by
  let moved := checkpoint slots target 11 [] 6 [] none [1,0] [2,3,0,1]
    [(2,3)] false [taken slots 0,.val 10] [] [0]
  let head := {loopDone with vs := ⟨(slots.vs.toList.take 12).map some⟩}
  let back := {loopDone with
    vs := ⟨slots.vs.toList.map some⟩
    nonempty := (.var 2,.var 3) :: loopDone.nonempty
    undo := [.val 12]}
  let sent := {back with
    cs := ⟨List.replicate 7 none⟩
    live := 0
    top := none
    undo := [taken slots 6,.val 12]}
  let exit := {loopDone with undo := []}
  refine enterLoop (a := moved) (b := head) (v := part slots 11 6) rfl rfl rfl rfl rfl ?_
  refine Replay.binary (res := loopDone) (mid := loopDone) (start := slots) (next := slots)
    (l := back) (y := sent) (z := back) (r := exit) (u := exit) (v := exit)
    ?_ ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals rfl

theorem openedChecked :
    Checked env fn opened (part slots 9 6)
      (.step (.mem (.freeCell 7 4 5)) (.step (.pure (.const .u64 0) [] 9) rotated))
      guardDone guardDone slots := by
  refine instr (a := released) (v := part slots 9 6) rfl rfl ?_
  refine instr (a := guardCtx) (v := part slots 9 6) rfl rfl ?_
  let fail := {guardDone with undo := []}
  refine Replay.binary (res := {guardCtx with vs := guardCtx.vs.push none}) (mid := guardDone)
    (r := fail) (u := fail) (v := fail)
    ?_ ?_ ?_ ?_ innerChecked ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_
  all_goals rfl

theorem bodyChecked : Checked env fn initial {} fn.body finalCtx finalCtx slots := by
  let zeroSize := {finalCtx with undo := []}
  let failed := {allocDone with undo := []}
  refine instr (a := start) (v := part slots 0 1) rfl rfl ?_
  refine Replay.binary (res := {start with vs := start.vs.push none}) (mid := finalCtx)
    (l := nz) (start := part slots 2 1) (y := allocDone) (z := allocDone) (next := slots)
    (r := zeroSize) (u := zeroSize) (v := zeroSize) rfl rfl rfl rfl ?_ rfl rfl rfl ⟨rfl,rfl⟩ rfl rfl
  refine Replay.binary (res := allocRes) (mid := allocDone)
    (l := alloc) (start := part slots 5 3) (y := packDone) (z := packDone) (next := slots)
    (r := failed) (u := failed) (v := failed) rfl rfl rfl rfl ?_ rfl rfl rfl ⟨rfl,rfl⟩ rfl rfl
  refine instr (a := packed) (v := part slots 5 3) rfl rfl ?_
  let empty := {reserved with undo := []}
  refine fork (base := consumed) (res := reserved) (mid := reserved)
    (l := empty) (y := empty) (z := empty) (start := part slots 9 6)
    [arm env packed openTest 0,arm env packed openTest 1] _ _ ?_ rfl
    ?_ ?_ ?_ ⟨?_,?_⟩ ?_ ?_ ?_ openedChecked ?_ ?_
  all_goals rfl

theorem checked : MultiReplay.Checked env fn [] slots :=
  MultiReplay.Checked.ofBody (scope := {}) (params := emptyCtx) (start := initial)
    rfl rfl rfl rfl rfl bodyChecked rfl rfl rfl

theorem replay : verifyProg program = .ok () ∧ RawProgTypes.build program = some types :=
  MultiReplay.replayProg (env := env) rfl rfl rfl rfl rfl rfl rfl rfl
    (MultiReplay.CheckedFuncs.cons checked .nil) rfl

def one := AExpr.const 1
def size := AExpr.u64Trunc one
def len := AExpr.u64Trunc size
def lt := APred.lt (.u64Trunc (.const 0)) len
def facts := [APred.tt,.tt,.ne size (.const 0)]
def vcs : List ArithVC := [
  ⟨lt :: facts,.eq len one⟩,
  ⟨[.lt size (.u64Trunc (.var 8)),.eq (.var 8) one],.eq (.u64Trunc (.var 8)) one⟩,
  ⟨facts,.not (.not lt)⟩]

theorem generated : checkDeadArmVCs program types plan anns = some vcs := rfl

theorem allVCs : ArithVC.allHold vcs := by
  simp only [vcs,ArithVC.cons_allHold]
  refine ⟨fun _ _ => rfl,?_,fun _ _ no => no (Nat.zero_lt_succ 0),ArithVC.nil_allHold⟩
  intro e hs
  have inv : e.vals 8 = 1 := hs _ (.tail _ (.head _))
  change e.vals 8 % (2^64) = 1
  rw [inv]

theorem bundle : ClosedDeadArmBundle program [(0,path,0)] :=
  vcgen_sound program types plan anns vcs ⟨rfl,rfl⟩ rfl replay.1 replay.2 generated allVCs

end Rotated
end LambekProof.VCGenTests
