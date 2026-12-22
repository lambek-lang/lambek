import LambekBackend.Native.V1V2

namespace LambekBackend.V1V2Tests
open LambekSpec

private def arches := [ArchId.x86_64,.aarch64]

def run (arch : ArchId) (p : Prog) (dead : DeadSites := [])
    (certLive : CertLivePlan := []) : Option CapMachProg := do
  let before ← (selectProg arch p dead certLive).toOption
  let after := scheduleProg before
  guard (checkISel arch p before certLive && checkISel arch p after certLive && checkSched arch before after)
  return after

private def both (p : Prog) := arches.all fun arch => (run arch p).isSome
private def word : ValTy PoolRef := .bits (.int .u64)
private def done : Expr := .ret [] [] {}
private def base : Func :=
  { id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
    body := done, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (f : Func) : Prog :=
  { funcs := [f], main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

private def many (n : Nat) : Prog :=
  let ts := List.replicate n word
  let ds := List.range n
  let g := { base with id := 1, retVals := ts, numVals := 1
                       body := .step (.pure (.const .u64 9) [] 0) (.ret (List.replicate n 0) [] {}) }
  let f := { base with retVals := ts, numVals := n
                       body := .call (.direct 1) [] [] ds [] {} {} (.ret ds [] {}) }
  { program f with funcs := [f,g] }

private def indirect (arch : ArchId) (n : Nat) :=
  (run arch (many n)).any fun p => p.funcs.all fun f =>
    f.abi.returnABI == .sret (targetABI arch .fast).sretReg && f.abi.sretBytes == 8*n

#guard !indirect .x86_64 7
#guard indirect .x86_64 8
#guard indirect .aarch64 9
#guard both (many 12)

private def simd := program { base with
  numVals := 6, numCaps := 2
  body := .step (.pure (.const .u8 5) [] 0) <|
    .step (.pure (.simd (.splat ⟨.v128,.u8⟩)) [0] 1) <|
    .step (.pure (.simd (.permute .v128)) [1,1] 2) <|
    .step (.pure (.simd (.dot4 .v128 false)) [1,2] 3) <|
    .branch (.brHasFeat .pclmul 1) [
      .step (.pure (.simd (.bitcast ⟨.v128,.u32⟩ ⟨.v128,.u64⟩)) [3] 4) <|
      .step (.pure (.simd (.clmul .v128 0) [1]) [4,4] 5) <|
      .step (.ghost (.dropImm 1)) done, done] }

#guard both simd
example : (CapMachInstr.hasFeat .pclmul 6).featureCall = some ("rt_has_feat",6,6) := rfl


private def instructions (p : CapMachProg) :=
  (V2.trace p).filterMap fun
    | .instr i _ => some i
    | _ => none

-- Sibling scopes inherit the same depth and reuse the same color.
private def siblingStacks := program { base with
  paramVals := [(0,word)], numVals := 7, numCaps := 9
  body := .branch (.brSwitch 0 1) [
    .step (.mem (.pushStack 16 8 0 0 1 1 1 2 3 0 1 2 3)) <|
      .step (.mem (.popStack 2 1 2 3 4)) done,
    .step (.mem (.pushStack 64 8 0 0 1 1 4 5 6 0 5 6 7)) <|
      .step (.mem (.popStack 5 5 6 7 8)) done] }

#guard arches.all fun arch => (run arch siblingStacks).any fun p =>
  let ops := instructions p
  ops.filterMap (fun | .stackAlloc k n .. => some (k,n) | _ => none) == [(0,16),(0,64)] &&
    ops.filterMap (fun | .stackFree k => some k | _ => none) == [0,0]

-- V1 independently rejects a mismatched pop or a noncanonical color.
private def badSlots (arch : ArchId) (alloc free : Nat) : Bool := Option.isSome do
  let p ← run arch siblingStacks
  let [f] := p.funcs | none
  let .branch q [left,.step (.stackAlloc _ n a d) (.step len (.step edge (.step (.stackFree _) tail)))] :=
    f.body | none
  let right := CapMachExpr.step (.stackAlloc alloc n a d) <|
    .step len <| .step edge <| .step (.stackFree free) tail
  let bad := { p with funcs := [{ f with body := .branch q [left,right] }] }
  guard (!V1.wellFormed arch siblingStacks bad && !checkISel arch siblingStacks bad)

#guard arches.all fun arch => badSlots arch 0 1 && badSlots arch 1 1

private def reboundFrame := program { base with
  numVals := 3, numCaps := 8
  body := .step (.mem (.pushStack 16 8 7 0 1 1 0 1 2 0 1 2 3)) <|
    .loop [] [1,2,3] {} []
      [(4,.stackTop 1 1),(5,.stackFrame 7 (.var 0) (.var 1) 0 16 8 0 1),
       (6,.mem Verify.byte 7 (.var 0) (.var 1) .uninit)] {} <|
      .step (.mem (.popStack 1 4 5 6 7)) done }

#guard arches.all fun arch => (run arch reboundFrame).any fun p =>
  (instructions p).contains (.stackFree 0)

private def lhsConstant (op : AluOp) := program { base with
  paramVals := [(0,word)], numVals := 3
  body := .step (.pure (.const .u64 7) [] 1) <| .step (.pure (.alu op) [1,0] 2) done }

#guard arches.all fun arch =>
  [AluOp.add,.mul,.and,.or,.xor,.eq].all fun op =>
    (run arch (lhsConstant op)).any fun p => (instructions p).contains (.aluImm op .u64 7 0 2)

#guard arches.all fun arch =>
  [AluOp.sub,.lt,.le,.slt,.sle].all fun op =>
    (run arch (lhsConstant op)).any fun p => (instructions p).contains (.alu op .u64 1 0 2)

#guard arches.all fun arch => (run arch simd).any fun p =>
  let ops := instructions p
  ops.contains (.hasFeat .pclmul 6) &&
    ops.contains (.simdOp (.permute .v128) [1,1] 2 []) &&
    ops.contains (.simdOp (.dot4 .v128 false) [1,2] 3 []) &&
    ops.contains (.simdOp (.clmul .v128 0) [4,4] 5 [.pclmul])

-- Large constants must stay shared by register consumers.
private def sharedWord := program { base with
  paramVals := [(0,word)], numVals := 4, retVals := [word,word]
  body := .step (.pure (.const .u64 0x1234567887654321) [] 1) <|
    .step (.pure (.alu .add) [0,1] 2) <|
    .step (.pure (.alu .xor) [1,0] 3) (.ret [2,3] [] {}) }

#guard arches.all fun arch => (run arch sharedWord).any fun p =>
  let ops := instructions p
  ops.contains (.alu .add .u64 0 1 2) && ops.contains (.alu .xor .u64 1 0 3)

-- When either successor reads the predicate, it must stay materialized.
private def sharedPredicate := program { base with
  paramVals := [(0,word),(1,word)], numVals := 3, retVals := [word]
  body := .step (.pure (.alu .slt) [0,1] 2) <|
    .branch (.brSwitch 2 1) [.ret [2] [] {},.ret [1] [] {}] }

#guard arches.all fun arch => (run arch sharedPredicate).any fun p =>
  (instructions p).contains (.alu .slt .u64 0 1 2) &&
    (V2.trace p).contains (.branch (.switch 2 1) 2)

-- Distinct actuals identify each source arm even when both recur or both
-- return. Replay must reject changing just the comparison or just the order.
private def polarity (arch : ArchId) (left right : Bool) : Bool := Option.isSome do
  let arm := fun (again : Bool) i =>
    if again then Expr.contLoop [i] [1] {} else .ret [i] [] {}
  let src := program { base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 4, numCaps := 2
    body := .loop [0] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
      .step (.pure (.alu .eq) [2,1] 3) <|
      .branch (.brSwitch 3 1) [arm left 0,arm right 1] }
  let p ← run arch src
  let [f] := p.funcs | none
  let .loop xs ps (.step edge (.branch q [a,b])) := f.body | none
  let negated := left && !right
  guard (q == .cmpReg .eq 2 1 .u64 negated)
  let actual := fun (e : CapMachExpr) => match e with
    | .step _ (.contLoop args) | .ret args _ => args
    | _ => []
  guard ([actual a,actual b] == if negated then [[0],[1]] else [[1],[0]])
  let accepts := fun cond arms => checkISel arch src { p with funcs :=
    [{ f with body := .loop xs ps (.step edge (.branch cond arms)) }] }
  guard (!accepts (.cmpReg .eq 2 1 .u64 (!negated)) [a,b] && !accepts q [b,a])

#guard arches.all fun arch => [false,true].all fun l => [false,true].all (polarity arch l)

example : (CapMachInstr.fence (.mem .release .system)).isZeroByte .x86_64 = true := rfl
example : (CapMachInstr.fence (.mem .seqCst .system)).isZeroByte .x86_64 = false := rfl
example : (CapMachInstr.fence (.mem .release .dma)).isZeroByte .x86_64 = false := rfl
example : (CapMachInstr.fence (.mem .acquire .system)).isZeroByte .aarch64 = false := rfl
example : (CapMachInstr.fence .compiler).isZeroByte .aarch64 = true := rfl
example : (CapMachInstr.depPreserve [0] [1]).isZeroByte .aarch64 = true := rfl

private def division := program { base with
  paramVals := [(0,word)], numVals := 4, retVals := [word]
  body := .step (.pure (.const .u64 7) [] 1) <|
    .branch (.brNz 1 2) [
      .step (.pure (.divNz false false) [0,2] 3) (.ret [3] [] {}),
      .ret [0] [] {}] }

#guard arches.all fun arch =>
  (run arch division [(0,0,1)]).any fun p =>
    !(V2.trace p).any (fun | .branch .. => true | _ => false) &&
      (instructions p).contains (ISel.constantDiv .w64 7 false false 0 3) &&
      (selectProg arch division [(0,0,0)]).toOption.isNone

-- Identical sibling branches have different paths. Selecting the second
-- skips site 1, but the surviving constant test still has preorder site 2.
private def mixedPlans := program { base with
  numVals := 1
  body := .step (.pure (.const .u64 1) [] 0) <|
    .branch (.brSwitch 0 1) (List.replicate 2 (.branch (.brSwitch 0 1) [done,done])) }

#guard arches.all fun arch => (run arch mixedPlans [(0,2,0)] [(0,[0],1)]).any fun p =>
  !(V2.trace p).any (fun | .branch .. => true | _ => false) &&
    !checkISel arch mixedPlans { p with certLive := [] } &&
    !checkSched arch p { p with certLive := [] }

#guard arches.all fun arch =>
  (run arch mixedPlans [] [(0,[0],1),(0,[0,1],1)]).isSome &&
  (run arch mixedPlans [] [(0,[0,0],1)]).any (fun p =>
    (V2.trace p).countP (fun | .branch .. => true | _ => false) == 2) &&
  [[(0,[0],1),(0,[0,0],1)], [(0,[0],1),(0,[0],0)], [(0,[0],2)],
   [(0,[],1)], [(1,[0],1)]].all (fun plan => (selectProg arch mixedPlans [] plan).toOption.isNone) &&
  (selectProg arch division [] [(0,[0],1)]).toOption.isNone

private def values : List UInt64 :=
  [0,1,2,3,7,10,31,255,4294967295,9223372036854775807,9223372036854775808,
   9223372036854775809,18446744073709551614,18446744073709551615]

#guard [true,false].all fun signed => [true,false].all fun rem =>
  values.tail.all fun d => values.all fun x =>
    match ISel.constantDiv .w64 d rem signed 0 1 with
    | .divConst _ m k .. =>
      (ISel.evalDivConst .w64 d m k rem signed x).toNat == (evalDivNz .w64 rem signed x d).toNat
    | _ => false

-- A linear tree with register demands 1 and 2. Computing the larger
-- subtree first saves one live register at the second leaf.
private def tree := program { base with
  paramVals := [(0,word),(1,word)], numVals := 7, retVals := [word]
  body := .step (.pure (.unop (.bnot .u64)) [0] 2) <|
    .step (.pure (.unop (.clz .u64)) [0] 3) <|
    .step (.pure (.unop (.ctz .u64)) [1] 4) <|
    .step (.pure (.alu .add) [3,4] 5) <|
    .step (.pure (.alu .mul) [2,5] 6) <| .ret [6] [] {} }

#guard arches.all fun arch => (run arch tree).any fun p =>
  (instructions p).flatMap CapMachInstr.defs == [3,4,5,2,6]

private def block (arch : ArchId) (ops : ISel.Code) (deps : List MVReg := []) : CapMachProg :=
  let abi := callABI arch .fast [] []
  let f : CapMachFunc :=
    { id := 0, cc := .fast, abi, params := [], paramCaps := [], retCaps := []
      caps := #[], classes := Array.replicate 6 (some .gpr), numVals := 6
      depRegs := deps, roPtrs := [0], body := ops.foldr CapMachExpr.step (.ret [] abi) }
  { arch, funcs := [f], statics := [], externs := [], main := 0 }

private def rejects (a b : ISel.Code) (deps : List Nat := []) :=
  arches.all fun arch => !checkSched arch (block arch a deps) (block arch b deps)

private def a : CapMachInstr := .movImm 4 1
private def b : CapMachInstr := .movReg 1 2
private def c : CapMachInstr := .movImm 5 3
private def info : MemInfo := { ptr := 0, align := 8, capDeps := [0] }
private def ro : CapMachInstr := .load .u64 (.baseDisp 0 0) 4 true false info
private def acquire : CapMachInstr := .atomicLoad .u64 .acquire (.baseDisp 0 0) 5 false info

private def readCell : CapMachInstr := .load .u64 (.baseDisp 0 0) 4 false false info
private def writeCell : CapMachInstr := .store .u64 (.baseDisp 0 0) 2 info
private def other : MemInfo := { info with ptr := 1, capDeps := [1] }
private def writeOther : CapMachInstr := .store .u64 (.baseDisp 1 0) 2 other
private def unknown : CapMachInstr := .store .u64 (.baseDisp 1 0) 2 { other with capDeps := [] }

-- The single-use load sinks to its consumer across an independent store.
private def scheduled (xs ys : ISel.Code) :=
  arches.all fun arch =>
    let p := block arch xs
    let q := scheduleProg p
    checkSched arch p q && instructions q == ys

private def consume : CapMachInstr := .movReg 4 5
#guard scheduled [readCell,writeOther,consume] [writeOther,readCell,consume]
#guard scheduled [readCell,writeCell,consume] [readCell,writeCell,consume]
#guard scheduled [readCell,writeOther,writeCell,consume] [readCell,writeOther,writeCell,consume]
#guard rejects [writeCell,readCell] [readCell,writeCell]
#guard rejects [writeCell,.storeVec .v128 (.baseDisp 0 0) 3 info]
  [.storeVec .v128 (.baseDisp 0 0) 3 info,writeCell]
#guard !readCell.conflicts (.loadVec .v128 (.baseDisp 0 0) 5 false false info)
#guard !unknown.movable && unknown.conflicts readCell && readCell.conflicts unknown
#guard rejects [readCell,unknown] [unknown,readCell]
#guard arches.all fun arch => (run arch tree).any fun p => p.funcs.all fun f =>
  !V1.instr f.toCapMachHeader unknown &&
  !V1.instr f.toCapMachHeader (.load .u64 (.baseDisp 0 0) 4 false false { info with capDeps := [] })
#guard writeCell.conflicts (.loadVec .v128 (.baseDisp 1 0) 5 false false { other with capDeps := [1,0] })
#guard [CapMachInstr.capEdge [0] [1], .capGhost (.dropImm 1),
        .load .u64 (.baseDisp 0 0) 5 false true info,
        .loadVec .v128 (.baseDisp 0 0) 5 true true info].all fun barrier =>
  !barrier.movable && rejects [barrier,writeOther] [writeOther,barrier]

#guard rejects [a,b] [b,a]
#guard rejects [b,a] [a,b]
#guard rejects [a,.movImm 5 1] [.movImm 5 1,a]
#guard rejects [a,c,c] [a,a,c]
#guard rejects [acquire,ro] [ro,acquire]
#guard rejects [ro,.fence .compiler] [.fence .compiler,ro]
#guard rejects [ro,.fence (.mem .release .system)] [.fence (.mem .release .system),ro]
#guard rejects [ro,.store .u64 (.baseDisp 0 0) 2 info] [.store .u64 (.baseDisp 0 0) 2 info,ro]
#guard rejects [b,c] [c,b] [1]
#guard rejects [a,.depPreserve [1] [1]] [.depPreserve [1] [1],a]
#guard arches.all fun arch => checkSched arch (block arch [a,ro]) (block arch [ro,a])

#guard arches.all fun arch => (run arch (many 9)).any fun p =>
  let bad := { p with funcs := p.funcs.map fun f => { f with abi := callABI arch .fast [] [] } }
  !checkISel arch (many 9) bad && !checkSched arch p bad

#guard arches.all fun arch => (run arch tree).any fun p =>
  let bad := { p with funcs := p.funcs.map fun f => { f with body := .step b f.body } }
  !checkISel arch tree bad && !V1.wellFormed arch tree bad


private def mixed : Prog :=
  let decl : PackDecl := {
    disc := .tag, slotCount := 1
    arms := [{ valTypes := [.bits (.int .u64)] },
             { valTypes := [.bits (.vec ⟨.v256,.u8⟩)] },
             { valTypes := [.mmioPtr .u64] }] }
  let f := { base with numVals := 6, numPacks := 1
                       body := .step (.pure (.const .u64 5) [] 0) <|
                         .step (.mem (.mkPack 0 [] 0 0 {} (some 1) [2] none [0] [] [])) <|
                         .branch (.brOpenPack 0 [] 0 (some 1) [2] none
                           [⟨{},[3],[],[]⟩,⟨{},[4],[],[]⟩,⟨{},[5],[],[]⟩]) [done,done,done] }
  { program f with packs := [(0,decl)] }

#guard arches.all fun arch => (run arch mixed).any fun p =>
  let ops := instructions p
  ops.contains (.slotCast 0 2) && ops.contains (.slotCast 2 3) &&
    ops.contains (.movReg 2 4) && ops.contains (.slotCast 2 5)

private def badScale := CapMachInstr.leaAddr (.sib 0 1 3 0) 2
#guard arches.all fun arch => (run arch tree).any fun p =>
  p.funcs.all fun f => !V1.instr f.toCapMachHeader badScale &&
    !V1.instr f.toCapMachHeader ro && !V1.instr f.toCapMachHeader (.movReg 0 10)

private def bareTargets := [ArchId.thumbv8m,.riscv32]
private def targets32 := ArchId.armv6 :: bareTargets
private def word32 : ValTy PoolRef := .bits (.int .u32)
private def prog32 (f : Func) := { program f with wordWidth := .w32 }

private def division32 := prog32 { base with
  paramVals := [(0,word32)], numVals := 4, retVals := [word32]
  body := .step (.pure (.const .u32 7) [] 1) <|
    .branch (.brNz 1 2) [
      .step (.pure (.divNz false false) [0,2] 3) (.ret [3] [] {}),
      .ret [0] [] {}] }

#guard targets32.all fun arch => (run arch division32 [(0,0,1)]).any fun p =>
  (instructions p).contains (.divConst 7 0x24924925 3 false false 0 3) &&
    !checkISel arch division p && (selectProg arch division).toOption.isNone
#guard arches.all fun arch => (selectProg arch division32).toOption.isNone

private def values32 : List UInt64 :=
  [0,1,2,3,7,10,31,255,65536,0x7fffffff,0x80000000,0x80000001,0xfffffffe,0xffffffff]

#guard [true,false].all fun signed => [true,false].all fun rem =>
  values32.tail.all fun d => values32.all fun x =>
    match ISel.constantDiv .w32 d rem signed 0 1 with
    | .divConst _ m k .. =>
      ISel.evalDivConst .w32 d m k rem signed x == evalDivNz .w32 rem signed x d
    | _ => false

private def spawn32 : Prog :=
  let parent := { base with
    paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync], numCaps := 3, numVals := 1
    body := .branch (.brSpawn 1 [] [] 0 0 0 2 {}) [
      .threadJoin 0 2 [] [] {} (.ret [] [0] {}),.ret [] [0] {}] }
  { prog32 parent with funcs := [parent,{ base with id := 1 }] }

#guard bareTargets.all fun arch => (run arch spawn32).any fun p => p.funcs.head?.any fun f =>
  match f.body with
  | .step (.capEdge [0] []) (.step (.capEdge [0] []) (.ret [] _)) => true
  | _ => false

#guard (run .armv6 spawn32).any fun p => p.funcs.head?.any fun f =>
  match f.body with
  | .spawn 1 [] 0 .. => true
  | _ => false

private def stackCall32 (n : Nat) : Prog :=
  let xs := List.range n
  let g := { base with id := 1, numVals := n, paramVals := xs.map fun i => (i,word32) }
  let f := { base with
    numVals := 1, body := .step (.pure (.const .u32 5) [] 0) <|
      .call (.direct 1) (List.replicate n 0) [] [] [] {} {} done }
  { prog32 f with funcs := [f,g] }

#guard targets32.all fun arch => (run arch (stackCall32 12)).any fun p =>
  let n := (targetABI arch .fast).argGprs.length
  p.funcs[1]?.any fun f =>
    f.abi.args.drop n == (List.range (12-n)).map (fun i => .mem (i*4) .gpr) &&
    f.abi.stackBytes == Verify.stackArgs .w32 .fast (List.replicate 12 word32)

-- A single capability covers exactly one scalar, including the sub-word cases.
private def atomic32 (w : IntWidth) (op : Option Bool) : Prog :=
  let t := AtomicTy.scalar (P := PoolRef) w
  let cap := CapTy.atomic t 0 (.var 0) (.var 1) .one
  let ret := Expr.ret [] [0,1] {}
  let (n,tail) := match op with
    | none => (3,ret)
    | some false => (4,Expr.step (.effect (.atomicRmw .add w .relaxed .system 0 1 2 (some 3) 1 0)) ret)
    | some true => (5,Expr.step (.effect (.atomicCas t false .acqRel .acquire .system 0 1
        [2] [2] [3] 4 1 0 none none none)) ret)
  prog32 { base with
    quant := { forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr (.bits (.int w)) (.cell 0) (.var 0) (.var 1)),
                  (1,.isOne w.byteWidth (.var 0) (.var 1))]
    paramCaps := [(0,.effect .sync),(1,cap)], retCaps := [.effect .sync,cap]
    numVals := n, numCaps := 3
    body := .step (.effect (.atomicLoad t .acquire .system 0 1 1 0 none none [2] none)) <|
      .step (.effect (.atomicStore t .release .system 0 1 [2] 1 0 none none)) <|
      .step (.effect (.atomicWaitEq w 0 1 2 1 0)) tail }

#guard targets32.all fun arch =>
  [IntWidth.u8,.u16,.u32].all (fun w => (run arch (atomic32 w none)).isSome) &&
  [true,false].all fun cas => (run arch (atomic32 .u32 (some cas))).isSome

#guard [IntWidth.u8,.u16].all fun w => [true,false].all fun cas =>
  let p := atomic32 w (some cas)
  (run .armv6 p).isSome && (run .thumbv8m p).any fun selected =>
    !checkISel .riscv32 p { selected with arch := .riscv32 } &&
    match selectProg .riscv32 p with
    | .error msg => msg == "sub-word atomic RMW/CAS requires Zabha on riscv32"
    | .ok _ => false

example : (targetABI .thumbv8m .fast).stackArgBytes .w32 (List.replicate 5 .gpr) =
    Verify.stackArgs .w32 .fast (List.replicate 5 word32) := rfl
example : (targetABI .riscv32 .fast).stackArgBytes .w32 (List.replicate 9 .gpr) =
    Verify.stackArgs .w32 .fast (List.replicate 9 word32) := rfl

example : (callABI .thumbv8m .fast (List.replicate 5 .gpr) []).stackBytes = 8 := rfl
example : (callABI .riscv32 .fast (List.replicate 9 .gpr) []).stackBytes = 32 := rfl

private def ptrCas32 : Prog :=
  let lo := PosExpr.var 0
  let hi := PosExpr.var 1
  let pd : PackDecl := {
    poolArity := 1, disc := .nicheNull 0, slotCount := 1
    arms := [{ valTypes := [] }, {
      existsQuant := { pos := [0,1] }
      valTypes := [.ptr (.bits (.int .u32)) (.pool (.param 0)) lo hi]
      zeroValWits := [.isOne 4 lo hi] }] }
  let t := AtomicTy.ptr 0 [PoolRef.var 0]
  let caps : List (CapTy PoolRef) :=
    [.effect .sync,.atomic t 0 lo hi .one,.poolCap (.var 0) (.share .one) (.ro true)]
  let f := { base with
    quant := { forallNoms := ⟨[0],[0],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr (.pack 0 [.var 0] [.optPtr]) (.cell 0) lo hi),(1,.isOne 4 lo hi)]
    paramCaps := caps.zipIdx.map Prod.swap, retCaps := caps
    numVals := 5, numCaps := 4, numPacks := 2
    body := .step (.effect (.atomicLoad t .acquire .system 0 1 1 0 (some 2) none [2] (some 0))) <|
      .step (.effect (.atomicCas t false .release .relaxed .system 0 1 [2] [2] [3] 4 1 0
        (some 2) none (some 1))) <| .ret [] [0,1,2] {} }
  { prog32 f with packs := [(0,pd)] }

#guard targets32.all fun arch => (run arch ptrCas32).any fun p =>
  (instructions p).any fun
    | .atomicCas .u32 _ _ (.baseDisp 0 0) _ _ _ _ true m => m.align == 4
    | _ => false

private def cellFn : Func :=
  let lo := PosExpr.var 0
  let hi := PosExpr.var 1
  let t := ElemTy.bits (P := PoolRef) (.int .u64)
  let k := CapTy.mem t 0 lo hi Verify.full
  { base with
    quant := { forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr t (.cell 0) lo hi),(1,.isOne 8 lo hi)]
    paramCaps := [(0,k)], retCaps := [k], retVals := [word], numVals := 3, numCaps := 2
    body := .step (.mem (.load 0 1 0 [] none [2] none)) (.ret [2] [0] {}) }

private def mutated := program { cellFn with
  body := .step (.mem (.load 0 1 0 [] none [2] none)) <|
    .step (.mem (.store 0 1 0 [] none [2])) (.ret [2] [0] {}) }

private def passed : Prog :=
  let g := { cellFn with id := 1 }
  let σ : CallSubst := { cells := [(0,0)], pos := [(0,.var 0),(1,.var 1)] }
  let f := { cellFn with numVals := 4, numCaps := 3
                         body := .step (.mem (.load 0 1 0 [] none [2] none)) <|
                           .call (.direct 1) [0,1] [0] [3] [2] σ {} (.ret [2] [2] {}) }
  { program f with funcs := [f,g] }

-- A control edge can rename a cell even when the pointer never escapes.
private def reboundCell := program { cellFn with
  numVals := 4, numCaps := 4
  body := .step (.mem (.load 0 1 0 [] none [2] none)) <|
    .loop [0] [0,1] {cells := [(1,0)]}
      [(3,.ptr (.bits (.int .u64)) (.cell 1) (.var 0) (.var 1))]
      [(2,.mem (.bits (.int .u64)) 1 (.var 0) (.var 1) Verify.full),(3,.stackTop 0 0)]
      {cells := [1]} <| .step (.mem (.store 3 1 2 [] none [2])) <|
      .contLoop [3] [2,3] {cells := [(1,1)]} }

private def checkRead (arch : ArchId) (src : Prog) (expected : Bool) : Bool := Option.isSome do
  let p ← (selectProg arch src).toOption
  let f::fs := p.funcs | none
  let g:: _ := src.funcs | none
  let .step (.load w addr d ro dep m) n := f.body | none
  guard (ro == expected && f.roPtrs.contains 0 == expected && V1.wellFormed arch src p)
  -- Exercise the singleton interfaces used by SelfHost and ParCompile.
  guard (V1.wellFormed arch { src with funcs := [g] } { p with funcs := [f] })
  let bad := { f with body := .step (.load w addr d (!ro) dep m) n }
  guard (!V1.wellFormed arch src { p with funcs := bad::fs })
  let forged := { bad with roPtrs := if expected then [] else [0] }
  guard (!V1.wellFormed arch src { p with funcs := forged::fs })

#guard arches.all fun arch => checkRead arch (program cellFn) true &&
  [mutated,passed,reboundCell].all (fun p => checkRead arch p false)

private def again : CapMachInstr := .load .u64 (.baseDisp 0 0) 5 false false info
private def overwrite : CapMachInstr := .store .u64 (.baseDisp 0 0) 3 info
private def aliasStore : CapMachInstr := .store .u64 (.baseDisp 1 0) 3 info

#guard scheduled [readCell,writeOther,again] [writeOther,readCell,consume]
#guard scheduled [writeCell,writeOther,again] [writeCell,writeOther,.movReg 2 5]
#guard scheduled [writeCell,writeOther,overwrite] [writeOther,overwrite]
#guard scheduled [readCell,writeCell,again] [readCell,writeCell,.movReg 2 5]
#guard scheduled [readCell,aliasStore,again] [readCell,aliasStore,again]
#guard rejects [readCell,aliasStore,again] [readCell,aliasStore,consume]
#guard rejects [writeCell,overwrite,again] [overwrite,.movReg 2 5]
#guard rejects [writeCell,.load .u32 (.baseDisp 0 0) 5 false false info] [writeCell,.movReg 2 5]
#guard rejects [writeCell,.load .u64 (.baseDisp 0 0) 5 true false info] [writeCell,.movReg 2 5]
#guard rejects [writeCell,again] [writeCell,.movReg 2 5] [2]
-- V2 uses the target width from the trace header even if both memory
-- operands claim that a 32-bit store fills the register.
#guard let m := { info with wordWidth := WordWidth.w32 }
       let x := CapMachInstr.store .u32 (.baseDisp 0 0) 2 m
       rejects [x,.load .u32 (.baseDisp 0 0) 5 false false m] [x,.movReg 2 5]
#guard rejects [readCell,writeCell,again] [readCell,writeCell,consume]
#guard rejects [writeCell,aliasStore,again] [writeCell,aliasStore,.movReg 2 5]
#guard rejects [writeCell,aliasStore,overwrite] [aliasStore,overwrite]
#guard rejects [writeCell,.load .u8 (.baseDisp 0 0) 4 false false info,overwrite]
  [.load .u8 (.baseDisp 0 0) 4 false false info,overwrite]
#guard rejects [writeCell,.movImm 9 2,again] [writeCell,.movImm 9 2,.movReg 2 5]
#guard rejects [readCell,.movImm 9 4,again] [readCell,.movImm 9 4,consume]
#guard rejects [readCell,.movImm 9 0,again] [readCell,.movImm 9 0,consume]
#guard rejects [readCell,.load .u64 (.baseDisp 0 8) 5 false false info] [readCell,consume]
#guard rejects [readCell,.load .u64 (.baseDisp 0 0) 5 false false other] [readCell,consume]
#guard rejects [readCell,.load .u64 (.baseDisp 0 0) 5 false true info] [readCell,consume]
#guard rejects [readCell,.load .u64 (.baseDisp 0 0) 5 false false {info with valueClass := .float}]
  [readCell,consume]
#guard [0,4,5].all fun d => rejects [readCell,again] [readCell,consume] [d]
#guard [acquire,.fence .compiler,.depPreserve [2] [3],.capEdge [0] [1],unknown].all fun i =>
  rejects [readCell,i,again] [readCell,i,consume] &&
  rejects [writeCell,i,overwrite] [i,overwrite]

#guard [IntWidth.u8,.u16,.u32,.u64].all fun w =>
  let x := CapMachInstr.load w (.baseDisp 0 0) 4 true false info
  let y := CapMachInstr.load w (.baseDisp 0 0) 5 true false info
  scheduled [x,y] [x,consume]

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  let x := CapMachInstr.store w (.baseDisp 0 0) 2 info
  let y := CapMachInstr.load w (.baseDisp 0 0) 5 false false info
  scheduled [x,y] [x,y] && rejects [x,y] [x,.movReg 2 5]

#guard arches.all fun arch =>
  let x := CapMachInstr.loadVec .v128 (.baseDisp 0 0) 4 true false info
  let y := CapMachInstr.loadVec .v128 (.baseDisp 0 0) 5 true false info
  let p := block arch [x,writeOther,y]
  let cs := Array.replicate 4 (some VClass.gpr) ++ #[some (.vec .v128),some (.vec .v128)]
  let src := { p with funcs := p.funcs.map fun f => { f with classes := cs } }
  let dst := scheduleProg src
  checkSched arch src dst && instructions dst == [writeOther,x,consume] &&
    !checkSched arch p (scheduleProg p)

end LambekBackend.V1V2Tests
