import LambekSpec.Passes.Pipeline
import LambekSpec.Passes.WfRefines

namespace LambekSpec.Passes.Tests

private def program (body : Expr) (n : Nat) (rets : Nat := 1) : Prog :=
  { schema := [], packs := [], sigs := [], statics := [], externs := [], main := 0
    funcs := [{ id := 0, paramVals := [], paramCaps := [], retVals := List.replicate rets (.bits (.int .u64)),
                retCaps := [], body, numVals := n, numCaps := 1, numPacks := 0 }] }

private def arithmetic : Prog := program
  (.step (.pure (.const .u64 3) [] 0) <|
   .step (.pure (.const .u64 5) [] 1) <|
   .step (.pure (.alu .add) [0,1] 2) <|
   .step (.pure (.alu .mul) [0,2] 3) <|
   .step (.pure (.unop (.clz .u64)) [3] 4) <|
   .step (.pure (.unop (.ctz .u64)) [3] 5) <|
   .step (.pure (.unop (.bswap .u64)) [3] 6) <|
   .step (.pure (.const .u64 0xffffffffffffffff) [] 7) <|
   .step (.pure (.alu .umulhi) [7,7] 8) <|
   .step (.pure (.alu .smulhi) [7,7] 9) <|
   .ret [2,3,4,5,6,8,9] [] {}) 10 7

private def branches : Prog := program
  (.step (.pure (.const .u8 256) [] 0) <|
   .step (.pure (.const .u64 99) [] 1) <|
   .branch (.brSwitch 1 1) [
     .step (.pure (.const .u64 111) [] 2) (.ret [2] [] {}),
     .branch (.brNz 0 3) [
       .step (.pure .toWord [3] 4) (.ret [4] [] {}),
       .step (.pure (.const .u64 44) [] 5) <|
       .step (.pure .toWord [0] 6) (.ret [6] [] {})]]) 7

-- Run a child as soon as it is created. All three threaded fixtures have
-- one leaf worker. Using live threads keeps the choice valid across DCE.
private def execute (p : Prog) (ts : ProgTypes) (s : ConcState) : Nat → Option ConcOutcome
  | 0 => s.outcome
  | n+1 =>
    if s.status != .running then s.outcome else
    let child := (s.threads.find? 1).any fun t => t.completed.isNone
    match stepConc p ts zeroMmio noExtern 65536 s {tid := if child then 1 else 0} with
    | .ok u _ => execute p ts u n
    | .stuck => some .stuck

private def run (p : Prog) : Option ConcOutcome := do
  let ts ← collectProgTypes p
  let s ← initConcState p
  execute p ts s 2048

def check (p : Prog) : Bool := Option.isSome do
  let _ ← (verifyProg p).toOption
  guard (decide (renumberProg p = p))
  let q := optProg p
  let _ ← (verifyProg q).toOption
  let out ← run p
  let .halted .. := out | none
  guard (run q == some out)

#guard check arithmetic
#guard run arithmetic == some (.halted
  ([8,24,59,3,0x1800000000000000,0xfffffffffffffffe,0].map RawVal.word) [] [])
#guard ((optProg arithmetic).lookupFunc? 0).any fun f => f.numVals == 7
#guard check branches
#guard decide (optProg branches = program
  (.step (.pure (.const .u64 0) [] 0) (.ret [0] [] {})) 1)

section
open BitRange

-- Scale a non-mask endpoint, then split off the scaled prefix. The
-- remaining length proves exactly one more access of the same stride.
#guard
  let s : Facts := {}
  let s := ((s.define 0 (.literal 16)).define 1 (.mask 3)).define 2 (.literal 2)
  let s := (s.observe .u64 (.alu .add) [0,1] 3).observe .u64 (.alu .shl) [3,2] 4
  let s := s.atLeast 5 80
  let t := s.memory (.splitCut 6 7 0 4 5)
  s.maxVal 4 == 76 && s.mask 4 .u64 == IntWidth.u64.mask.toNat &&
    s.selectedArm (.brLe 4 5 6) == some 0 && t.hasBytes 7 4 && !t.hasBytes 7 5

-- Counts reduce modulo the operand width. An unknown count or possible
-- overflow cannot justify a non-wrapping bound.
#guard
  let s : Facts := {}
  let s := ((s.define 0 (.mask 37)).define 1 (.literal 10)).define 2 (.bound 64)
  let t := s.observe .u8 (.alu .shl) [0,1] 3
  t.mask 3 .u8 == 148 && t.maxVal 3 == 148 &&
    (s.alu .u8 .shl 2 1).isNone && (s.alu .u8 .shl 0 2).isNone

-- Multiplication scales both endpoints in either operand order. A bound
-- on the product does not imply bit inclusion in its upper endpoint.
#guard
  let s : Facts := {}
  let s := ((s.define 0 (.bound 51)).atLeast 0 3).define 1 (.literal 5)
  let t := (s.observe .u8 (.alu .mul) [0,1] 2).observe .u8 (.alu .mul) [1,0] 3
  t.minVal 2 == 15 && t.maxVal 2 == 255 && t.minVal 3 == 15 && t.maxVal 3 == 255 &&
    ((s.define 0 (.bound 52)).alu .u8 .mul 1 0).isNone && (s.alu .u8 .mul 0 0).isNone

-- A lexical strict bound suffices to cut a scaled prefix and take
-- one full element from the residual, including at the last index.
#guard
  let s : Facts := {}
  let s := ((s.define 1 (.literal 16)).define 2 (.literal 256)).atLeast 0 1
  let s := (s.assume .le 1 0 false).observe .u64 (.alu .mul) [0,1] 3
  let t := s.memory (.splitCut 4 5 0 3 2)
  let shifted := (s.define 6 (.literal 4)).observe .u64 (.alu .shl) [0,6] 7
  s.minVal 3 == 16 && s.maxVal 3 == 240 && s.mask 3 .u64 == IntWidth.u64.mask.toNat &&
    shifted.maxVal 7 == s.maxVal 3 &&
    s.selectedArm (.brLe 3 2 6) == some 0 && t.hasBytes 5 16 && !t.hasBytes 5 17

#guard
  let s : Facts := {}
  let s := s.define 0 (.literal 0)
  (s.alu .u64 .mul 0 1 matches some (.literal 0)) &&
    (s.alu .u64 .mul 1 0 matches some (.literal 0))

-- Negating a strict comparison gives an inclusive endpoint, independent
-- of the registers used for the subsequent capacity check.
#guard
  let s : Facts := {}
  let s := ((s.define 1 (.literal 258)).atLeast 2 302).observe .u64 (.alu .lt) [1,0] 3
  let t := s.arm (.brSwitch 3 1) 0
  t.maxVal 0 == 258 && t.selectedArm (.brLe 0 2 4) == some 0 &&
    (s.selectedArm (.brLe 0 2 4)).isNone && (s.arm (.brSwitch 3 1) 1).minVal 0 == 259

-- Both halves fit. Only a non-wrapping subtraction inherits the bound.
#guard
  let s : Facts := {}
  let s := ((s.define 0 (.mask 255)).define 1 (.literal 16)).define 2 (.literal 32)
  let small := s.assume .le 0 1 true
  let big := (s.assume .le 0 1 false).assume .le 0 2 true
  let t := big.observe .u64 (.alu .sub) [0,1] 3
  small.maxVal 0 == 16 && small.mask 0 .u64 == 255 && t.maxVal 3 == 16 &&
    t.selectedArm (.brLe 3 1 4) == some 0 &&
    ((small.observe .u64 (.alu .sub) [0,1] 3).selectedArm (.brLe 3 1 4)).isNone

#guard
  let s : Facts := {}
  let s := ((s.gap 1 0 3).define 2 (.literal 10)).assume .lt 1 2 true
  s.maxVal 1 == 9 && s.maxVal 0 == 6 && (s.atMost 0 8).maxVal 0 == 6

-- Two integer edges meet in the convex hull. Only common gaps to
-- dominating wires survive, with the smaller of the two margins.
#guard
  let s : Facts := {}
  let s := ((s.define 2 (.mask 7)).define 3 (.bound 11)).atLeast 1 12
  let s := ((s.gap 2 0 5).gap 3 0 2).gap 2 4 1
  let ps : ValPorts := [(5,.bits (.int .u64))]
  let u := (s.loop (fun _ => .u64) [2] ps (.contLoop [3] [] {})).1
  let t := s.join (fun _ => .u64) 0 ps
    (.branch (.brSwitch 4 1) [.jmp 0 [2] [] {},.jmp 0 [3] [] {}])
  u.maxVal 5 == 11 && t.maxVal 5 == 11 && t.selectedArm (.brLt 5 1 6) == some 0 &&
    t.gap? 5 0 == some 2 && (t.gap? 5 4).isNone

-- No continuation-local register may escape through a join.
#guard
  let s : Facts := {}
  let t := s.join (fun _ => .u64) 0 [(2,.bits (.int .u64))]
    (.step (.pure (.const .u64 3) [] 3) <|
      .branch (.brLe 3 1 4) [.jmp 0 [1] [] {},.trap 0])
  t.minVal 2 == 3 && (t.gap? 2 3).isNone

-- A common translation can be factored into two subtractions on one
-- side. Neither underflow nor an unequal displacement licenses the rule.
#guard
  let s : Facts := {}
  let s := (((s.gap 1 0 2).define 2 (.literal 6)).define 3 (.literal 3)).define 4 (.literal 7)
  let wrap := s.observe .u64 (.alu .sub) [0,2] 5
  let s := s.assume .lt 2 0 true
  let t := (s.observe .u64 (.alu .sub) [0,2] 5).arm (.brTakeBytes 1 3 0 6 7) 0
  let t := (t.observe .u64 (.alu .sub) [7,3] 8).observe .u64 (.alu .sub) [1,4] 9
  (wrap.offset? 5).isNone && t.minVal 7 == 6 &&
    t.offset? 8 == some (1,6) && t.gap? 8 5 == some 2 && (t.gap? 9 5).isNone

-- Check induction against the actual feedback tuple, including a growing
-- endpoint, a pair of decreasing endpoints, and a failing back edge.
#guard
  let s : Facts := {}
  let s := ((s.gap 1 0 1).gap 3 2 0).define 4 (.literal 5)
  let ps : ValPorts := [5,6,7].map fun r => (r,.bits (.int .u64))
  let body := fun high => Expr.branch (.brLt 4 6 8) [
    .step (.mem (.lenJoin 9 5 4)) <|
    .step (.pure (.alu .sub) [6,4] 10) <|
    .step (.pure (.alu .sub) [7,4] 11) (.contLoop [9,10,high] [] {}),.trap 0]
  let good := (s.loop (fun _ => .u64) [1,2,3] ps (body 11)).1
  let bad := (s.loop (fun _ => .u64) [1,2,3] ps (body 4)).1
  good.gap? 5 0 == some 1 && good.gap? 7 6 == some 0 && (bad.gap? 7 6).isNone

end

-- Pruning the first alternative shifts all three sorts. The surviving
-- tail call instantiates the callee's universal pack and opens its result
-- under a new common fresh name. The existential keys are signature-local.
private def compactAll : Prog :=
  let decl : PackDecl := {
    disc := .unit, slotCount := 1, arms := [{valTypes := [.bits (.int .u64)]}]}
  let callee : Func := {
    id := 1, paramVals := [(0,.packSlot 0 [] 0 0)], paramCaps := []
    quant := {forallNoms := ⟨[],[],[],[0],[],[]⟩, existsQuant := {packs := [8]}}
    retVals := [.packSlot 0 [] 8 0], retCaps := []
    body := .ret [0] [] {packs := [(8,0)]}, numVals := 1, numCaps := 1, numPacks := 1 }
  let arm := fun (d c p : Nat) =>
    Expr.step (.ghost (.staticCap c)) <|
    .step (.ghost (.dropImm c)) <|
    .step (.mem (.mkPack 0 [] 0 p {} none [d] none [0] [] [])) <|
    .tailCall (.direct 1) [d] [] {packs := [(0,p)]} {}
  let entry : Func := {
    id := 0, paramVals := [], paramCaps := [], quant := {existsQuant := {packs := [7]}}
    retVals := [.packSlot 0 [] 7 0], retCaps := []
    body := .step (.pure (.const .u64 1) [] 0) (.branch (.brSwitch 0 1) [arm 1 1 0,arm 2 2 1])
    numVals := 3, numCaps := 3, numPacks := 2 }
  { schema := [], packs := [(0,decl)], sigs := [], statics := [], externs := [], main := 0,
    funcs := [entry,callee] }

#guard check compactAll
#guard ((optProg compactAll).lookupFunc? 0).any fun f =>
  f.numVals == 2 && f.numCaps == 2 && f.numPacks == 1

-- The caller returns its universal pack alongside the fresh result.
-- Pruning decreases the common opening from 3 to 2 while pack 0 stays fixed.
private def universalTail : Prog :=
  let callee : Func := {
    id := 3, paramVals := [(0,.packSlot 0 [] 0 0),(1,.packSlot 0 [] 1 0)], paramCaps := []
    quant := {forallNoms := ⟨[],[],[],[0,1],[],[]⟩, existsQuant := {packs := [8]}}
    retVals := [.packSlot 0 [] 0 0,.packSlot 0 [] 8 0], retCaps := []
    body := .ret [0,1] [] {packs := [(8,1)]}, numVals := 2, numCaps := 1, numPacks := 2 }
  let arm := fun (d pv : Nat) =>
    Expr.step (.mem (.mkPack 0 [] 0 pv {} none [d] none [1] [] [])) <|
    .tailCall (.direct 3) [0,d] [] {packs := [(0,0),(1,pv)]} {}
  let caller : Func := {
    id := 2, paramVals := [(0,.packSlot 0 [] 0 0)], paramCaps := []
    quant := {forallNoms := ⟨[],[],[],[0],[],[]⟩, existsQuant := {packs := [7]}}
    retVals := [.packSlot 0 [] 0 0,.packSlot 0 [] 7 0], retCaps := []
    body := .step (.pure (.const .u64 1) [] 1) (.branch (.brSwitch 1 1) [arm 2 1,arm 3 2])
    numVals := 4, numCaps := 1, numPacks := 3 }
  let entry : Func := {
    id := 0, paramVals := [], paramCaps := [], quant := {existsQuant := {packs := [6,7]}}
    retVals := [.packSlot 0 [] 6 0,.packSlot 0 [] 7 0], retCaps := []
    body := .step (.pure (.const .u64 42) [] 0) <|
      .step (.mem (.mkPack 0 [] 0 0 {} none [1] none [0] [] [])) <|
      .call (.direct 2) [1] [] [2,3] [] {packs := [(0,0)]} {packs := [1]}
        (.ret [2,3] [] {packs := [(6,0),(7,1)]})
    numVals := 4, numCaps := 1, numPacks := 2 }
  {compactAll with funcs := [entry,caller,callee]}

#guard check universalTail
#guard run (optProg universalTail) == some (.halted [.word 42,.word 1] [] [])
#guard ((optProg universalTail).lookupFunc? 2).any fun f =>
  f.numPacks == 2 && decide (f.body =
    .step (.pure (.const .u64 1) [] 1) (.step (.mem (.mkPack 0 [] 0 1 {} none [2] none [1] [] []))
      (.tailCall (.direct 3) [0,2] [] {packs := [(0,0),(1,1)]} {})))

private def known : Constants :=
  (((Verify.Table.nil : Constants).put 0 (.u16,256)).put 1 (.u8,42)).put 2 (.u8,0)

example : foldValue .w64 known (.select .u8) [0,1,2] = some (.u8,42) := rfl
example : foldValue .w64 known (.select .u8) [2,1,2] = some (.u8,0) := rfl
example : foldValue .w64 known (.unop (.popcnt .u8)) [1] = some (.u8,3) := rfl
example : selected known (.brHasFeat .popcnt 1) = none := rfl


private def sized (body : Expr) (vals caps packs : Nat) : Prog :=
  let p := program body vals
  {p with funcs := p.funcs.map fun f => {f with numCaps := caps, numPacks := packs}}

private def folded (p : Prog) (expected : UInt64) (n : Nat) : Bool :=
  check p && run p == some (.halted [.word expected] [] []) &&
  decide (renumberProg (optProg p) = optProg p) &&
  !decide (localOptProg p = optProg p) &&
  ((optProg p).lookupFunc? 0).any fun f => f.numVals == n && f.numPacks == 0

private def unitPack :=
  let p := sized (.step (.pure (.const .u64 23) [] 0) <|
    .step (.mem (.mkPack 0 [] 0 0 {} none [1] none [0] [] [])) <|
    .step (.mem (.openPack 0 [] 0 {} [1] none [2] [] [])) (.ret [2] [] {})) 3 1 1
  {p with packs := [(0,{disc := .unit,slotCount := 1,arms := [{valTypes := [.bits (.int .u64)]}]})]}

private def tagged :=
  let p := sized (.step (.pure (.const .u64 37) [] 0) <|
    .step (.mem (.mkPack 0 [] 1 0 {} (some 1) [2] none [0] [] [])) <|
    .branch (.brOpenPack 0 [] 0 (some 1) [2] none [⟨{},[],[],[]⟩,⟨{},[3],[],[]⟩])
      [.step (.pure (.const .u64 7) [] 4) (.ret [4] [] {}),.ret [3] [] {}]) 5 1 1
  {p with packs := [(0,{disc := .tag,slotCount := 1,arms := [{valTypes := []},{valTypes := [.bits (.int .u64)]}]})]}

#guard folded unitPack 23 1
#guard folded tagged 37 1

private def featureScope :=
  let ret := fun (i : Nat) (v : UInt64) => Expr.step (.pure (.const .u64 v) [] i) (.ret [i] [] {})
  sized (.branch (.brHasFeat .popcnt 1) [
    .branch (.brHasFeat .popcnt 2) [
      .step (.ghost (.dropImm 2)) (.step (.ghost (.dropImm 1)) (ret 0 42)),
      .step (.ghost (.dropImm 1)) (ret 1 90)],
    .branch (.brHasFeat .popcnt 3) [
      .step (.ghost (.dropImm 3)) (ret 2 80),ret 3 11]]) 4 4 0

#guard folded featureScope 11 2
#guard ((optProg featureScope).lookupFunc? 0).any fun f =>
  match f.body with
  | .branch (.brHasFeat .popcnt 1)
      [.step (.ghost (.dupImm 1 2 3)) _, .step (.pure (.const .u64 11) [] 1) _] => true
  | _ => false

private def withFeature (p : Prog) : Option ConcOutcome := do
  let ts ← collectProgTypes p
  let s ← initConcState p
  execute p ts {s with caps := fun _ => true} 128

#guard withFeature featureScope == some (.halted [.word 42] [] [])
#guard withFeature featureScope == withFeature (optProg featureScope)

private def staticRead (loop : Bool) :=
  let c := if loop then 3 else 1
  let rest := Expr.step (.mem (.load 5 2 c [] none [8] none)) <|
    .step (.ghost (.dropImm c)) <| .step (.pure .toWord [8] 9) (.ret [9] [] {})
  let success := Expr.step (.mem (.oneLen 4 2)) <|
    .step (.mem (.ptrSplit 5 6 1 0 4 3)) <|
    .step (.mem (.load 5 2 1 [] none [7] none)) <|
    if loop then .loop [] [0,1] {} [] [(2,.stackTop 0 0),(3,.poolCap .static .imm (.ro true))] {} rest
    else rest
  let fail := Expr.step (.ghost (.dropImm 1)) <| .step (.pure (.const .u64 0) [] 10) (.ret [10] [] {})
  let p := sized (.step (.ghost (.staticCap 1)) <| .step (.mem (.staticPtr 0 1 0 1 0)) <|
    .branch (.brTakeBytes 1 1 2 2 3) [success,fail]) 11 (if loop then 4 else 2) 0
  {p with statics := [⟨0,1,.bits (.int .u8) true,[73],[]⟩]}

#guard folded (staticRead false) 73 10
#guard folded (staticRead true) 73 10

private def cell (store : Bool) :=
  let cap := 7
  let out := if store then 12 else 11
  let read := Expr.step (.mem (.load 9 3 cap [] none [out] none)) <|
    .step (.ghost (.dropMem cap (cap+1))) <|
    .step (.ghost (.uncastMem (out+1) 9 (some (cap+1,cap+2)))) <|
    .step (.ghost (.joinMem (cap+2) 5 (cap+3))) <|
    .step (.mem (.popStack 1 1 2 (cap+3) (cap+4))) (.ret [out] [] {})
  let yes := Expr.step (.mem (.oneLen 5 3)) <| .step (.mem (.lenBytes 6 8 5)) <|
    .step (.mem (.ptrSplit 7 8 1 1 6 4)) <| .step (.ghost (.memSplit 3 4 5 6 4)) <|
    .step (.ghost (.castMem (.bits (.int .u64)) 9 7 2 5 4 6)) <|
    .step (.pure (.const .u64 61) [] 10) <|
    .step (.mem (.put 9 3 6 7 [] none [10] none)) <|
    if store then .step (.pure (.const .u64 91) [] 11) (.step (.mem (.store 9 3 7 [] none [11])) read)
    else read
  let no := Expr.step (.mem (.popStack 1 1 2 3 (cap+5))) <|
    .step (.pure (.const .u64 0) [] (out+2)) (.ret [out+2] [] {})
  sized (.step (.mem (.pushStack 8 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .branch (.brTakeBytes 0 8 2 3 4) [yes,no]) (out+3) (cap+6) 0

#guard folded (cell false) 61 13
#guard folded (cell true) 91 14

-- Start at 1, continue once with 0, then return the byte read on the second visit.
private def staticLoop (preload : Bool) :=
  let n := if preload then 8 else 7
  let rest := Expr.step (.mem (.load 5 2 3 [] none [n+3] none)) <|
    .branch (.brSwitch (n+2) 1) [
      .step (.ghost (.dropImm 3)) <| .step (.pure .toWord [n+3] (n+4)) (.ret [n+4] [] {}),
      .contLoop [n] [2,3] {}]
  let entry := Expr.step (.pure (.const .u64 0) [] n) <|
    .step (.pure (.const .u64 1) [] (n+1)) <|
    .loop [n+1] [0,1] {} [(n+2,(.bits (.int .u64)))] [(2,.stackTop 0 0),(3,.poolCap .static .imm (.ro true))] {} rest
  let success := Expr.step (.mem (.oneLen 4 2)) <| .step (.mem (.ptrSplit 5 6 1 0 4 3)) <|
    if preload then .step (.mem (.load 5 2 1 [] none [7] none)) entry else entry
  let fail := Expr.step (.ghost (.dropImm 1)) <| .step (.pure (.const .u64 0) [] (n+5)) (.ret [n+5] [] {})
  let p := sized (.step (.ghost (.staticCap 1)) <| .step (.mem (.staticPtr 0 1 0 1 0)) <|
    .branch (.brTakeBytes 1 1 2 2 3) [success,fail]) (n+6) 4 0
  {p with statics := [⟨0,1,.bits (.int .u8) true,[73],[]⟩]}

#guard folded (staticLoop true) 73 13

#guard folded (staticLoop false) 73 13
#guard ((optProg (staticLoop false)).lookupFunc? 0).any fun f =>
  match f.body with
  | .step _ (.step _ (.branch _ [.step _ (.step _ (.step _ (.step _
      (.step (.mem (.load 5 2 1 [] none [9] none)) (.loop _ _ _ _ _ _
        (.branch (.brSwitch 10 1) _)))))),_])) => true
  | _ => false

-- A capability parameter supplies no evidence about the dynamic feature map.
private def featureParam :=
  let arm := fun (i : Nat) (v : UInt64) => Expr.step (.ghost (.dropImm 0)) <|
    .step (.pure (.const .u64 v) [] i) (.ret [i] [] {})
  let p := sized (.branch (.brHasFeat .popcnt 2)
    [.step (.ghost (.dropImm 2)) (arm 0 42),arm 1 11]) 2 3 0
  {p with funcs := p.funcs.map fun (f : Func) => {f with paramCaps := [(0,.feat .popcnt)]}}

#guard check featureParam
#guard decide (optProg featureParam = localOptProg featureParam)
#guard run (optProg featureParam) == some (.halted [.word 11] [] [])
#guard withFeature (optProg featureParam) == some (.halted [.word 42] [] [])

private def stored : MemOpt.Draft := {cell := some (9,7,10)}
#guard stored.reuse 9 7 == some 10
#guard (stored.reuse 8 7).isNone && (stored.reuse 9 6).isNone
#guard !MemOpt.lossless (.int .u8)

-- Scalar replacement through an unrelated live definition.
private def separated :=
  let p := sized (.step (.pure (.const .u64 23) [] 0) <|
    .step (.mem (.mkPack 0 [] 0 0 {} none [1] none [0] [] [])) <|
    .step (.pure (.const .u64 19) [] 2) <|
    .step (.mem (.openPack 0 [] 0 {} [1] none [3] [] [])) <|
    .step (.pure (.alu .add) [2,3] 4) (.ret [4] [] {})) 5 1 1
  {p with packs := unitPack.packs}

#guard folded separated 42 3

-- A running target prefix exposes the order even when outcome is none.
private def machine : Execution :=
  ⟨program (.ret [] [] {}) 0 0,Verify.Table.nil.put 0 {},zeroMmio,noExtern,4096⟩

private def stateAt (e : Expr) : ConcState :=
  {heap := {}, nextAddr := 4096, threads := SortedMap.empty.insert 0
    {tid := 0, funcId := 0, expr := e, regs := SortedMap.empty.insert 0 (.word 7),
     loopTarget := some ([],.contLoop [] [] {})}}

private def emit := stateAt <|
  .step (.effect (.ioEmit 0 0)) <| .step (.effect (.mmioStore .u8 0 0 0)) <|
    .step (.effect (.ioEmit 0 0)) (.contLoop [] [] {})

#guard (machine.run emit [{},{},{}]).outcome == none
#guard decide (machine.obsTrace emit [{},{},{}] =
  [.io 7,.mmio (.store .u8 7 7),.io 7])

private def spin := stateAt (.contLoop [] [] {})

example : machine.Diverges spin [] := by
  have runs (xs : List SchedChoice) (zero : ∀ c ∈ xs, c = {}) :
      machine.legal spin xs ∧ machine.run spin xs = spin ∧ machine.obsTrace spin xs = [] := by
    induction xs with
    | nil => exact ⟨Execution.nil _ _,rfl,rfl⟩
    | cons c xs ih =>
      have eq := zero c (.head _)
      subst c
      obtain ⟨legal,run,obs⟩ := ih (fun c m => zero c (.tail _ m))
      have ad : AdmissibleChoice machine.prog spin {} := ⟨rfl,_,rfl,rfl,rfl,rfl,trivial⟩
      have step : machine.step spin {} = .ok spin ⟨0,.pure⟩ := by rfl
      exact ⟨Execution.cons ad step legal,run,obs⟩
  have prefixRun (n) := runs (streamPrefix (fun _ => {}) n) (by
    intro c mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl)
  exact ⟨fun _ => {},fun n => ⟨(prefixRun n).1,by rw [(prefixRun n).2.1]; rfl⟩,
    0,fun n _ => (prefixRun n).2.2⟩

example : machine.Terminates (stateAt (.ret [] [] {})) [] (.halted [] [] []) := by
  let s := stateAt (.ret [] [] {})
  have ad : AdmissibleChoice machine.prog s {} := ⟨rfl,_,rfl,rfl,rfl,rfl,trivial⟩
  have step : machine.step s {} = .ok (machine.run s [{}]) ⟨0,.ret⟩ := by rfl
  exact ⟨[{}],Execution.cons ad step (Execution.nil _ _),rfl,rfl⟩

private def send : Expr := .step (.effect (.ioEmit 0 0)) (.contLoop [] [] {})

private def sender (h : ViewHeap) (pc := send) : ConcState :=
  {heap := h, nextAddr := 4096, threads := SortedMap.empty.insert 0
    {tid := 0, funcId := 0, expr := pc, regs := SortedMap.empty.insert 0 (.word 7),
     loopTarget := some ([],send)}}

-- Each two steps give one more IO event on the same infinite schedule.
example : machine.Reacts (sender {}) (fun _ => .io 7) := by
  let f : Nat → SchedChoice := fun _ => {}
  let tr : Nat → ObsEvent := fun _ => .io 7
  have rounds (n : Nat) : ∃ h, machine.Path (sender {}) (streamPrefix f (2*n))
      (sender h) (streamPrefix tr n) := by
    induction n with
    | zero => exact ⟨{},.nil⟩
    | succ n ih =>
      obtain ⟨h,p⟩ := ih
      let h' := h.appendIo 0 7
      let mid := sender h' (.contLoop [] [] {})
      have ad : AdmissibleChoice machine.prog (sender h) {} := ⟨rfl,_,rfl,rfl,rfl,rfl,trivial⟩
      have back : AdmissibleChoice machine.prog mid {} := ⟨rfl,_,rfl,rfl,rfl,rfl,trivial⟩
      have emit : machine.step (sender h) {} = .ok mid ⟨0,.io 7⟩ := by rfl
      have jump : machine.step mid {} = .ok (sender h') ⟨0,.pure⟩ := by rfl
      refine ⟨h',?_⟩
      rw [Nat.mul_succ,Execution.prefixNext f,Execution.prefixNext f,Execution.prefixNext tr]
      simpa only [observeAction,List.append_nil] using (p.snoc ad emit).snoc back jump
  refine ⟨f,?_,?_,?_⟩
  · intro n
    obtain ⟨_,p⟩ := rounds n
    exact p.runningPrefix rfl (Execution.streamMono f (by omega))
  · intro n
    obtain ⟨_,p⟩ := rounds n
    refine ⟨n,?_⟩
    change _ <+: streamPrefix tr n
    rw [← p.trace]
    exact Execution.obsMono (Execution.streamMono f (by omega))
  intro n
  obtain ⟨_,p⟩ := rounds n
  exact ⟨2*n,p.trace.symm ▸ List.prefix_refl _⟩

-- An infinite schedule with bounded observations cannot witness reactivity.
example (tr : Nat → ObsEvent) : ¬ InfiniteTrace (fun _ => [.io 7]) tr := by
  intro h
  obtain ⟨_,p⟩ := h.2 2
  have bad := p.length_le
  simp [streamPrefix] at bad

section
variable {a b d : Execution} {s t u : ConcState} (h : a.Refines b s t) (k : b.Refines d t u)
include h k

example {tr out} (term : d.Terminates u tr out) :
    a.Terminates s tr out ∨ ∃ cs, sourceHitStackOverflow a s cs ∧ a.obsTrace s cs <+: tr :=
  (h.trans k).terminates term

example {tr} (div : d.Diverges u tr) :
    a.Diverges s tr ∨ ∃ cs, sourceHitStackOverflow a s cs ∧ a.obsTrace s cs <+: tr :=
  (h.trans k).diverges tr div

example {tr} (react : d.Reacts u tr) :
    a.Reacts s tr ∨ ∃ cs, sourceHitStackOverflow a s cs ∧ IsPrefixOfStream (a.obsTrace s cs) tr :=
  (h.trans k).reacts tr react

-- An overflow on a different first output cannot discharge this schedule.
example {ds} (hit : sourceHitStackOverflow d u ds) (trace : d.obsTrace u ds = [.io 7])
    (wrong : ∀ cs, sourceHitStackOverflow a s cs → a.obsTrace s cs = [.io 8]) : False := by
  obtain ⟨cs,over,p⟩ := (h.trans k).overflow hit
  rw [trace,wrong cs over] at p
  have eq := p.eq_of_length rfl
  cases eq
end

end LambekSpec.Passes.Tests
