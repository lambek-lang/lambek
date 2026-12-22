import LambekSpec.Passes.OptPipeline

/-! Executable regressions for structural optimization. Each positive
case checks the certificates and inspects the final, verified output. -/
namespace LambekSpec.Passes.StructOptTests
open Verify StructOpt

private def word : V := .bits (.int .u64)

private def done : Expr := .ret [] [] {}
private def top : C := .stackTop 0 0
private def base : Func := {
  id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
  body := done, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (fs : List Func) : Prog :=
  {funcs := fs, main := 0, schema := [], packs := [], sigs := [], externs := [], statics := []}

private def valid (p : Prog) := match verifyProg p with
  | .ok () => true
  | .error _ => false

-- All three replay engines must reject a target-only backedge, even
-- though the destination is well typed and every finite prefix is safe.
private def rejectsSpin : Bool := Id.run do
  let p := program [base]
  let spin := {base with numCaps := 2, body := .loop [] [0] {} [] [(1,.stackTop 0 0)] {} (.contLoop [] [1] {})}
  let q := program [spin]
  let rejected := match col : collectProgTypes p with
    | none => false
    | some src => match attempt p src col (funcIndex q) with
      | .error _ => true
      | .ok _ => false
  return valid p && valid q && rejected &&
    decide ((MemOptConc.Replay.validateDraft q p).val.funcs = p.funcs) &&
    decide ((AlgOpt.Replay.validateDraft q p).val.funcs = p.funcs)

#guard rejectsSpin

private def certified (p : Prog) (phase : Phase) : Bool := Id.run do
  let d := draft p phase
  let some ts := collectProgTypes p | return false
  let some us := collectProgTypes d | return false
  return valid d && (validate p phase ts us).ok

private def checkProgram (p : Prog) (expected : Expr → Bool) (atRotation := false) : Bool :=
  let rotated := rotateProg (inlineProg (jpLoopOptProg p))
  let q := unfoldProg rotated
  valid p && certified p .frame && certified (jpLoopOptProg p) .inlineLeaf &&
    certified (inlineProg (jpLoopOptProg p)) .rotate &&
    certified rotated .unfold && valid q &&
    ((if atRotation then rotated else q).lookupFunc? 0).any (fun f => expected f.body)

private def octet : E := .bits (.int .u8)
private def u8 : V := .bits (.int .u8)
private def buffer (id lo hi : Nat) : C := .mem octet id (.var lo) (.var hi) full
private def ptr (id lo hi : Nat) : V := .ptr octet (.cell id) (.var lo) (.var hi)
private def len (lo hi : Nat) : V := .len 1 (.var lo) (.var hi)
private def one (lo hi : Nat) : V := .isOne 1 (.var lo) (.var hi)
private def quant (id lo hi : Nat) : FuncQuant :=
  {forallNoms := ⟨[id],[],[],[],[],[]⟩,forallPos := [lo,hi]}

private def cell : Func := {base with
  quant := quant 0 0 1, paramVals := [(0,ptr 0 0 1),(1,one 0 1)]
  paramCaps := [(0,buffer 0 0 1)],retVals := [u8],retCaps := [buffer 0 0 1]
  numVals := 3,numCaps := 2
  body := .step (.mem (.load 0 1 0 [] none [2] none)) <|
    .step (.mem (.store 0 1 0 [] none [2])) <| .ret [2] [0] {}}

private def dead : Func := {cell with
  numCaps := 4,numVals := 4
  body := .jp 17 [(2,u8)] [(2,top),(3,buffer 0 0 1)] {} (.ret [2] [3] {}) <|
    .step (.mem (.load 0 1 0 [] none [3] none)) <|
    .step (.mem (.store 0 1 0 [] none [3])) <| .ret [3] [0] {}}

private def identityFn : Func := {base with
  paramVals := [(0,word)],retVals := [word],numVals := 1,body := .ret [0] [] {}}

-- Both paths share the forwarding join. Its target must remain shared.
private def eta : Func := {identityFn with
  numVals := 3,numCaps := 3
  body := .jp 4 [(1,word)] [(1,top)] {} (.ret [1] [] {}) <|
    .jp 9 [(2,word)] [(2,top)] {} (.jmp 4 [2] [2] {}) <|
    .branch (.brSwitch 0 1) [.jmp 9 [0] [0] {},.jmp 9 [0] [0] {}]}

private def single : Func := {identityFn with
  numVals := 3,numCaps := 2
  body := .jp 5 [(1,word)] [(1,top)] {}
    (.step (.pure (.alu .add) [1,0] 2) (.ret [2] [] {})) (.jmp 5 [0] [0] {})}

private def vacuous : Func := {cell with
  paramVals := [(0,ptr 0 0 1),(1,one 0 1),(2,len 0 1)]
  numVals := 7,numCaps := 4
  body := .loop [0,2] [0,1] {} [(3,ptr 0 0 1),(4,len 0 1)] [(2,buffer 0 0 1),(3,top)] {} <|
    .step (.mem (.load 3 1 2 [] none [5] none)) <|
    .step (.mem (.lenBytes 6 1 4)) <| .ret [5] [2] {}}

-- The four incoming values are the base pointer, length, index and increment.
-- Only the index changes on a backedge. The split permissions are reassembled.
private def scan : Func := {cell with
  paramVals := [(0,ptr 0 0 1),(1,len 0 1),(2,word),(3,word)]
  retVals := [word],numVals := 20,numCaps := 10
  body := .loop [0,1,2,3] [0,1] {} [(4,ptr 0 0 1),(5,len 0 1),(6,word),(7,word)]
    [(2,buffer 0 0 1),(3,top)] {} <|
    .branch (.brLt 6 5 8) [
      .step (.mem (.splitIdxPos 9 10 11 2 3 8 5)) <|
      .step (.mem (.oneLen 12 10)) <|
      .step (.mem (.lenJoin 13 12 11)) <|
      .step (.mem (.ptrSplit 14 15 1 4 9 13)) <|
      .step (.mem (.ptrSplit 16 17 1 15 12 11)) <|
      .step (.ghost (.memSplit 2 4 5 9 13)) <|
      .step (.ghost (.memSplit 5 6 7 12 11)) <|
      .step (.mem (.load 16 10 6 [] none [18] none)) <|
      .step (.mem (.store 16 10 6 [] none [18])) <|
      .step (.ghost (.joinMem 6 7 8)) <|
      .step (.ghost (.joinMem 4 8 9)) <|
      .step (.pure (.alu .add) [6,7] 19) <| .contLoop [4,5,19,7] [9,3] {},
      .ret [6] [2] {}]}

private def helper : Func := {cell with
  id := 1, paramVals := [(0,ptr 0 0 1),(1,one 0 1),(2,len 0 1),(3,word)]
  numVals := 10
  body := .branch (.brLt 3 2 4) [
    .step (.mem (.splitIdxPos 5 6 7 2 3 4 2)) <|
    .step (.mem (.load 0 1 0 [] none [8] none)) (.ret [8] [0] {}),
    .step (.pure (.const .u8 0) [] 9) (.ret [9] [0] {})]}

private def caller : Func := {cell with
  quant := quant 7 2 1000
  paramVals := [(0,ptr 7 2 1000),(1,one 2 1000),(2,len 2 1000),(3,word)]
  paramCaps := [(0,buffer 7 2 1000)],retCaps := [buffer 7 2 1000]
  numVals := 5,numCaps := 3
  body := .call (.direct 1) [0,1,2,3] [0] [4] [2]
    {cells := [(0,7)],pos := [(0,.var 2),(1,.var 1000)]} {} (.ret [4] [2] {})}

-- The position names are fresh in two sibling scopes. Substituting
-- the join body into the continuation would bind the same names twice.
private def collision : Func := {helper with
  numVals := 13,numCaps := 4
  body := .branch (.brLt 3 2 4) [
    .jp 5 [] [(2,top),(3,buffer 0 0 1)] {}
      (.step (.mem (.splitIdxPos 5 6 7 2 3 4 2)) <|
       .step (.mem (.load 0 1 3 [] none [8] none)) (.ret [8] [3] {}))
      (.step (.mem (.splitIdxPos 9 10 11 2 3 4 2)) (.jmp 5 [] [1,0] {})),
    .step (.pure (.const .u8 0) [] 12) (.ret [12] [0] {})]}

private def isolated : Bool :=
  let p := program [dead,collision]
  !verifyFunc p (normalize collision) &&
    checkProgram p (fun e => decide (e = cell.body)) &&
    decide ((structOptProg p).lookupFunc? 1 = some collision)

private def foreignCall : Func := {identityFn with
  numVals := 2,body := .call (.extern 0) [0] [] [1] [] {} {} (.ret [1] [] {})}

private def recurse : Func := {identityFn with
  numVals := 5
  body := .branch (.brNz 0 1) [
    .step (.pure (.const .u64 1) [] 2) <| .step (.pure (.alu .sub) [0,2] 3) <|
    .call (.direct 0) [3] [] [4] [] {} {} (.ret [4] [] {}),
    .ret [0] [] {}]}

private def indirect : Func := {identityFn with
  numVals := 3
  body := .step (.mem (.mkFnPtr 1 1 0)) <| .call (.indirect 1) [0] [] [2] [] {} {} <|
    .tailCall (.indirect 1) [2] [] {} {}}

private def pool : C := .poolCap (.var 0) (.share .one) .rw
private def poolQuant : FuncQuant := {forallNoms := ⟨[],[0],[],[],[],[]⟩}
private def poolArgs : CallSubst := {pools := [(0,.var 0)]}
private def closureCaller : Func := {base with
  quant := poolQuant,paramVals := [(0,.closure (.var 0) 0 0 [])],numVals := 1
  paramCaps := [(0,pool)],retCaps := [pool],numCaps := 3
  body := .call (.closure 0) [] [0] [] [2] poolArgs {} <|
    .tailCall (.closure 0) [] [2] poolArgs {}}

private def closures : Prog :=
  let target := {base with
    id := 1,quant := {poolQuant with forallPos := [0,1]},
    paramVals := [(0,.ptr (.data 0) (.pool (.var 0)) (.var 0) (.var 1)),(1,.isOne 8 (.var 0) (.var 1))],
    numVals := 2,paramCaps := [(0,pool)],retCaps := [pool],numCaps := 2,body := .ret [] [0] {}}
  let sig := {signature target with paramVals := [],quant := poolQuant}
  {program [closureCaller,target] with
    sigs := [(0,sig)],schema := [(0,⟨8,8,.unit,[⟨[⟨0,.bits (.int .u64)⟩],[]⟩],0⟩)]}

private def stack : Func := {base with
  numVals := 3,numCaps := 5
  body := .step (.mem (.pushStack 9 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .step (.mem (.popStack 1 1 2 3 4)) done}

private def nestedStack : Func := {stack with
  body := .step (.mem (.pushStack 9 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .call (.direct 1) [] [] [] [] {} {} <| .step (.mem (.popStack 1 1 2 3 4)) done}

private def shared : Func := {identityFn with
  id := 1, numCaps := 2,numVals := 2
  body := .jp 17 [(1,word)] [(1,top)] {} (.ret [1] [] {})
    (.branch (.brSwitch 0 1) [.jmp 17 [0] [0] {}, .jmp 17 [0] [0] {}])}

private def framed : Func := {identityFn with
  paramCaps := [(0,.effect .sync)],retCaps := [.effect .sync],numCaps := 2,numVals := 2
  body := .call (.direct 1) [0] [] [1] [] {} {} (.ret [1] [0] {})}

private def countdown : Func := {identityFn with
  id := 1,numCaps := 2,numVals := 5
  body := .loop [0] [0] {} [(1,word)] [(1,top)] {} <|
    .branch (.brNz 1 2) [
      .step (.pure (.const .u64 1) [] 3) <|
      .step (.pure (.alu .sub) [1,3] 4) (.contLoop [4] [1] {}),
      .ret [1] [] {}]}

-- A shared backedge inside the trace needs a third, distinct frame.
private def joinedCountdown : Func := {countdown with
  numCaps := 3,numVals := 6
  body := .loop [0] [0] {} [(1,word)] [(1,top)] {} <|
    .jp 17 [(2,word)] [(2,top)] {} (.contLoop [2] [2] {}) <|
    .branch (.brNz 1 3) [
      .step (.pure (.const .u64 1) [] 4) <|
      .step (.pure (.alu .sub) [1,4] 5) <|
      .branch (.brSwitch 5 1) [.jmp 17 [5] [1] {},.jmp 17 [5] [1] {}],
      .ret [1] [] {}]}

private def packedResult (opened : Bool) (zero := false) : Prog :=
  let witness := if zero then one else len
  let arm : PackArm := {
    existsQuant := {cells := [0],pos := [0,1]}
    valTypes := [.ptr (.bits (.int .u8)) (.cell 0) (.var 0) (.var 1)] ++
      (if zero then [] else [.len 1 (.var 0) (.var 1)])
    zeroValWits := if zero then [.isOne 1 (.var 0) (.var 1)] else []
    hiddenCaps := [.base 0 (.var 0) (.var 1),.mem (.bits (.int .u8)) 0 (.var 0) (.var 1) full]}
  let slots := if zero then [2] else [2,3]
  let d := 2 + slots.length
  let g := {base with
    id := 1,quant := {quant 0 0 1 with existsQuant := {packs := [9]}},
    paramVals := [(0,ptr 0 0 1),(1,witness 0 1)]
    paramCaps := [(0,.base 0 (.var 0) (.var 1)),(1,buffer 0 0 1)]
    retVals := slots.zipIdx.map fun (_,i) => .packSlot 0 [] 9 i,retCaps := [.packCap 0 [] 9]
    numVals := d,numCaps := 4,numPacks := 1
    body := .step (.mem (.mkPack 0 [] 0 0 {cells := [(0,0)],pos := [(0,.var 0),(1,.var 1)]}
      none slots (some 3) (if zero then [0] else [0,1]) (if zero then [1] else []) [0,1])) <|
      .ret slots [3] {packs := [(9,0)]}}
  let call := Expr.call (.direct 1) [0,1] [0,1] slots [3]
    {cells := [(0,0)],pos := [(0,.var 0),(1,.var 1)]} {packs := [0]}
  let ex : NomQuant := {cells := [1],pos := [2,3]}
  let f := if opened then {g with
    id := 0,quant := {quant 0 0 1 with existsQuant := ex},
    retVals := [ptr 1 2 3,witness 2 3],retCaps := [.base 1 (.var 2) (.var 3),buffer 1 2 3]
    numVals := d+2,numCaps := 6
    body := call <| .step (.mem (.openPack 0 [] 0 ex slots (some 3)
      (if zero then [d] else [d,d+1]) (if zero then [d+1] else []) [4,5])) <|
      .ret [d,d+1] [4,5] {cells := [(1,1)],pos := [(2,.var 2),(3,.var 3)]}}
    else {g with id := 0,body := call (.ret slots [3] {packs := [(9,0)]})}
  {program [f,g] with packs := [(0,{disc := .unit,slotCount := slots.length,arms := [arm]})]}

private def openedResult (zero : Bool) : Bool :=
  let p := packedResult true zero
  let s := structOptProg p
  let d := concMemOptProg s
  let inlined := checkProgram p fun
    | .jp _ _ _ _ (.ret ..) (.step (.mem (.mkPack ..)) (.step (.mem (.openPack ..)) (.jmp ..))) => true
    | _ => false
  -- The machine produces zeroSlot on open. The original input symbol
  -- need not denote that literal in the validator's abstract entry.
  inlined && valid d && (d.lookupFunc? 0).any fun f =>
    if zero then decide (s.lookupFunc? 0 = some f) else match f.body with
      | .jp j _ _ _ (.ret ..) (.jmp k [0,1] [0,1,2] _) => j == k
      | _ => false

private def worker : Func := {base with
  id := 1, paramCaps := [(0,.effect .sync)],retCaps := [.effect .sync],numCaps := 2
  body := .step (.effect (.cpuRelax 0)) <| .ret [] [0] {}}

private def concurrent : Func := {cell with
  paramCaps := [(0,.effect .sync),(1,buffer 0 0 1)]
  retCaps := [.effect .sync,.atomic (.scalar .u8) 0 (.var 0) (.var 1) .one]
  numVals := 5,numCaps := 5
  body := .step (.ghost (.promoteAtomic 0 1 1 none 3)) <|
    .branch (.brSpawn 1 [] [] 0 0 2 4 {}) [
      .step (.effect (.atomicLoad (.scalar .u8) .acquire .system 0 1 3 0 none none [3] none)) <|
      .threadJoin 2 4 [] [] {} <| .step (.effect (.fence .globalExpedited 0)) (.ret [3] [0,3] {}),
      .step (.pure (.const .u8 0) [] 4) (.ret [4] [0,3] {})]}

private def execute (p : Prog) (limit : Nat) (args : List RawVal := []) : Option ConcOutcome := do
  let types ← collectProgTypes p
  let s ← initConcState p args
  (runSteps p types zeroMmio noExtern limit s (List.replicate 64 {})).outcome

private def checkCountdown (g : Func) (expected : Expr → Bool) : Bool :=
  let p := program [framed,g]
  let result := some (ConcOutcome.halted [.word 0] [] [])
  checkProgram p expected true && decide (execute p 64 [.word 3] = result) &&
    decide (execute (structOptProg p) 64 [.word 3] = result)

-- Check both the isolated sliding phase and its composition with framing
-- and inlining. Exercise the initial exit, one trip and repeated back edges.
private def checkRotation (p : Prog) (expected : Expr → Bool) (result : UInt64 → UInt64) : Bool :=
  let q := rotateProg p
  let r := structOptProg p
  checkProgram p expected true && certified p .rotate && valid q &&
    ((q.lookupFunc? 0).any fun f => expected f.body) &&
    [0,1,3].all fun n => [p,q,r].all fun prog =>
      decide (execute prog 64 [.word n] = some (.halted [.word (result n)] [] []))

private def counted := {identityFn with
  numVals := 6,numCaps := 2
  body := .step (.pure (.const .u64 0) [] 1) <|
    .step (.pure (.const .u64 1) [] 2) <|
    .loop [1] [0] {} [(3,word)] [(1,top)] {} <|
    .step (.pure (.alu .lt) [3,0] 4) <|
    .branch (.brSwitch 4 1) [.ret [3] [] {},
      .step (.pure (.alu .add) [3,2] 5) (.contLoop [5] [1] {})]}

private def countedTest := checkRotation (program [counted]) (fun
  | .step _ (.step _ (.step (.pure (.alu .lt) [1,0] a) (.branch (.brSwitch b 1) [
      .ret [1] ..,.loop _ _ _ _ _ _ (.step (.pure (.alu .add) _ i)
        (.step (.pure (.alu .lt) [j,0] c) (.branch (.brSwitch d 1) [
          .ret [k] ..,.contLoop [l] ..])))]))) =>
    a == b && c == d && i == j && j == k && k == l
  | _ => false) id

private def nzTest := checkRotation (program [{countdown with id := 0}]) (fun
  | .branch (.brNz 0 _) [.loop _ _ _ _ _ _ (.step _ (.step _
      (.branch (.brNz i _) [.contLoop [j] ..,.ret [k] ..]))),.ret [0] ..] => i == j && j == k
  | _ => false) (fun _ => 0)

private def liveNzTest :=
  let f := {identityFn with
    numVals := 6,numCaps := 2
    body := .loop [0] [0] {} [(1,word)] [(1,top)] {} <|
      .branch (.brNz 1 2) [
        .step (.pure .toWord [2] 3) <| .step (.pure (.const .u64 1) [] 4) <|
        .step (.pure (.alu .sub) [3,4] 5) (.contLoop [5] [1] {}),.ret [1] [] {}]}
  checkRotation (program [f]) (fun e => decide (e = f.body)) (fun _ => 0)

-- The exit opens the current existential and packs the result under the
-- function's own quantifier. Both copies must get distinct pack binders.
private def packedLoop : Prog :=
  let decl : PackDecl := {disc := .unit,slotCount := 1,arms := [{valTypes := [.bits (.int .u64)]}]}
  let f := {identityFn with
    quant := {existsQuant := {packs := [9]}},retVals := [.packSlot 0 [] 9 0]
    numVals := 10,numCaps := 2,numPacks := 4
    body := .step (.mem (.mkPack 0 [] 0 0 {} none [1] none [0] [] [])) <|
      .loop [0,1] [0] {packs := [(1,0)]} [(2,word),(3,.packSlot 0 [] 1 0)]
        [(1,top)] {packs := [1]} <| .branch (.brNz 2 4) [
        .step (.pure (.const .u64 1) [] 5) <|
        .step (.pure (.alu .sub) [2,5] 6) <|
        .step (.mem (.mkPack 0 [] 0 2 {} none [7] none [2] [] [])) <|
        .contLoop [6,7] [1] {packs := [(1,2)]},
        .step (.mem (.openPack 0 [] 1 {} [3] none [8] [] [])) <|
        .step (.mem (.mkPack 0 [] 0 3 {} none [9] none [8] [] [])) <|
        .ret [9] [] {packs := [(9,3)]}]}
  {program [f] with packs := [(0,decl)]}

private def packedTest := checkRotation packedLoop (fun
  | .step _ (.branch _ [.loop _ _ _ _ _ q (.step _ (.step _ (.step _ (.branch _ [
      .contLoop ..,.step _ (.step (.mem (.mkPack _ _ _ i ..)) (.ret _ _ w))])))),
      .step _ (.step (.mem (.mkPack _ _ _ j ..)) (.ret _ _ v))]) =>
    !q.packs.isEmpty && i != j && w.packs == [(9,i)] && v.packs == [(9,j)]
  | _ => false) (fun n => if n.toNat == 0 then 0 else 1)

-- A jump out of the inner loop resumes the outer iteration. Its own
-- contLoop must be guarded by the inner counter alone.
private def nested := {identityFn with
  numVals := 8,numCaps := 4
  body := .step (.pure (.const .u64 1) [] 1) <|
    .loop [0] [0] {} [(2,word)] [(1,top)] {} <| .branch (.brNz 2 3) [
      .jp 17 [] [(2,top)] {}
        (.step (.pure (.alu .sub) [2,1] 4) (.contLoop [4] [2] {})) <|
        .loop [1] [1] {} [(5,word)] [(3,top)] {} <| .branch (.brNz 5 6) [
          .step (.pure (.alu .sub) [5,1] 7) (.contLoop [7] [3] {}),.jmp 17 [] [3] {}],
      .ret [2] [] {}]}

private def nestedTest := checkRotation (program [nested]) (fun
  | .step _ (.branch (.brNz 0 _) [.loop _ _ _ _ _ _ (.jp _ _ _ _
      (.step _ (.branch (.brNz a _) [.contLoop [b] ..,.ret ..]))
      (.branch (.brNz 1 _) [.loop _ _ _ _ _ _ (.step _
        (.branch (.brNz c _) [.contLoop [d] ..,.jmp ..])),.jmp ..])),.ret ..]) =>
    a == b && c == d && a != c
  | _ => false) (fun _ => 0)

-- Two padded allocations consume 32 bytes. Only the original execution
-- also needs the 16-byte call frame between the allocations.
private def limits : Bool :=
  let p := program [nestedStack,{stack with id := 1}]
  let q := structOptProg p
  decide (execute p 48 = some (.halted [] [] [])) &&
    decide (execute p 32 = some (.trapped [] [])) &&
    decide (execute q 32 = some (.halted [] [] [])) &&
    decide (execute q 31 = some (.trapped [] []))

private def negative : Bool := Id.run do
  let f := {identityFn with numVals := 2,body := .step (.pure (.const .u64 1) [] 1) (.ret [1] [] {})}
  let d := {f with body := .step (.pure (.const .u64 2) [] 1) (.ret [1] [] {})}
  let p := program [f]
  let q := program [d]
  let some ts := collectProgTypes p | return false
  let some us := collectProgTypes q | return false
  let g : World := ⟨p,q,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  return valid p && valid q && !(check g (checkFuel f d) false [] (Start f) (Start d)).ok

-- Shared bodies must be tried once. Retrying a failed cut by walking
-- its incoming jump would revisit the bad literal 2^24 times.
private def nestedJoins : Nat → Nat → Expr → Expr
  | 0, _, e => e
  | n+1, cap, e => .jp n [] [(cap+1,top)] {} (nestedJoins n (cap+1) e) (.jmp n [] [cap] {})

private def deepRejection : Bool := Id.run do
  let make := fun v => {identityFn with
    numVals := 2, numCaps := 25
    body := nestedJoins 24 0 (.step (.pure (.const .u64 v) [] 1) (.ret [1] [] {}))}
  let f := make 1
  let d := make 2
  let p := program [f]
  let q := program [d]
  let some ts := collectProgTypes p | return false
  let some us := collectProgTypes q | return false
  let g : World := ⟨p,q,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  return valid p && valid q && !(check g (checkFuel f d) false [] (Start f) (Start d)).ok

-- Mirror the two lowered U32-slice functions. Inlining must introduce
-- a shared return join inside the outer loop, before rotation and unfolding.
private def chaseMem : C := .mem (.bits (.int .u32)) 0 (.var 0) (.var 1) full

private def score (cur hops cap d : Nat) : Expr :=
  .step (.pure (.const .u64 31) [] d) <|
  .step (.pure (.alu .mul) [cur,d] (d+1)) <|
  .step (.pure (.alu .add) [d+1,hops] (d+2)) (.ret [d+2] [cap] {})

private def slice : Func := {base with
  quant := quant 0 0 1
  paramVals := [(0,.ptr (.bits (.int .u32)) (.cell 0) (.var 0) (.var 1)),
                (1,.len 4 (.var 0) (.var 1)),(2,word)]
  paramCaps := [(0,chaseMem)],retVals := [word],retCaps := [chaseMem]}

private def chase : Func := {slice with
  id := 1,paramVals := slice.paramVals ++ [(3,word),(4,word)],numVals := 33,numCaps := 10
  body := .loop [2,3,4] [0,1] {} [(5,word),(6,word),(7,word)] [(2,chaseMem),(3,top)] {} <|
    .branch (.brNz 6 8) [.branch (.brLt 5 1 9) [
      .step (.mem (.splitIdxPos 10 11 12 2 3 9 1)) <|
      .step (.mem (.oneLen 13 11)) <|
      .step (.mem (.lenJoin 14 13 12)) <|
      .step (.mem (.ptrSplit 15 16 4 0 10 14)) <|
      .step (.mem (.ptrSplit 17 18 4 16 13 12)) <|
      .step (.ghost (.memSplit 2 4 5 10 14)) <|
      .step (.ghost (.memSplit 5 6 7 13 12)) <|
      .step (.mem (.load 17 11 6 [] none [19] none)) <|
      .step (.ghost (.joinMem 6 7 8)) <|
      .step (.ghost (.joinMem 4 8 9)) <|
      .step (.pure .toWord [19] 20) <| .step (.pure (.alu .eq) [20,5] 21) <|
      .branch (.brSwitch 21 1) [
        .step (.pure (.const .u64 1) [] 22) <| .step (.pure (.alu .sub) [6,22] 23) <|
        .step (.pure (.const .u64 1) [] 24) <| .step (.pure (.alu .add) [7,24] 25) <|
        .contLoop [20,23,25] [9,3] {},score 5 7 9 26],
      .step (.pure (.const .u64 0) [] 29) (.ret [29] [2] {})],score 5 7 2 30]}

private def sumRoots : Func := {slice with
  numVals := 14,numCaps := 5
  body := .step (.pure (.const .u64 0) [] 3) <| .step (.pure (.const .u64 0) [] 4) <|
    .loop [3,4] [0,1] {} [(5,word),(6,word)] [(2,chaseMem),(3,top)] {} <|
    .step (.pure (.alu .lt) [5,2] 7) <| .branch (.brSwitch 7 1) [.ret [6] [2] {},
      .step (.pure (.const .u64 64) [] 8) <| .step (.pure (.const .u64 0) [] 9) <|
      .call (.direct 1) [0,1,5,8,9] [2] [10] [4]
        {cells := [(0,0)],pos := [(0,.var 0),(1,.var 1)]} {} <|
      .step (.pure (.const .u64 1) [] 11) <| .step (.pure (.alu .add) [5,11] 12) <|
      .step (.pure (.alu .add) [6,10] 13) (.contLoop [12,13] [4,3] {})]}

private def forest : Prog :=
  {program [sumRoots,chase] with statics := [⟨0,4,.bits (.int .u32),
    [0,0,0,0,0,0,0,0,1,0,0,0,2,0,0,0,3,0,0,0,4,0,0,0,7,0,0,0,6,0,0,0],[]⟩]}

private def chaseRun (p : Prog) (n : UInt64) : Option ConcOutcome := do
  let types ← collectProgTypes p
  let heap ← ViewHeap.initStatic p
  let l ← heap.raw.staticLocs.lookup 0
  let s ← initConcState p [.ptr l 0,.word 8,.word n]
  (runSteps p types zeroMmio noExtern 1024 s (List.replicate 4096 {})).outcome

private def rotatedForest := rotateProg (inlineProg (jpLoopOptProg forest))

private inductive Event where
  | load
  | guardNz (src : Nat)
  | dec (byN dst : Nat)
  | inc (byN dst : Nat) (exitOnly : Bool)
  | back (rem hops : Nat)

-- Follow all arms, distinguishing exit-only increments from the recurrence.
private def events (env : Verify.Table Nat) (rem hops : Nat) (cold : Bool) : Expr → List Event
  | .step (.pure (.const _ v) _ d) e => events (env.put d v.toNat) rem hops cold e
  | .step (.pure (.alu .sub) [x,y] d) e =>
    .dec (if x == rem then (env.get y).getD 0 else 0) d :: events env rem hops cold e
  | .step (.pure (.alu .add) [x,y] d) e =>
    let tail := events env rem hops cold e
    if x == hops && (env.get y).isSome then .inc ((env.get y).getD 0) d cold :: tail
    else tail
  | .step (.mem (.load ..)) e => .load :: events env rem hops cold e
  | .step _ e | .jp _ _ _ _ _ e => events env rem hops cold e
  | .loop _ _ _ [_,(r,_),(h,_)] _ _ e => events env r h false e
  | .loop _ _ _ _ _ _ e => events env rem hops cold e
  | .branch k [a,b] =>
    let tail := events env rem hops cold a ++ events env rem hops true b
    match k with
    | .brNz i _ => .guardNz i :: tail
    | _ => tail
  | .contLoop [_,r,h] .. => [.back r h]
  | _ => []

private def traceOf (p : Prog) :=
  ((p.lookupFunc? 0).map fun f => events .nil 0 0 false f.body).getD []

private def chaseOutcomes (unfolded optimized : Prog) :=
  -- 0 through 5 reach the fixed point at 0. The cycle 6 ↔ 7
  -- exhausts the full budget. The ninth lookup takes the bounds miss.
  [(0,0),(1,0),(2,1),(3,3),(4,6),(5,10),(6,15),(7,265),(8,546),(9,546)].all fun (n,total) =>
    [forest,unfolded,optimized].all fun prog =>
      decide (chaseRun prog (UInt64.ofNat n) = some (.halted [.word (UInt64.ofNat total)] [] []))

private def chaseTest : Bool := Id.run do
  let unfolded := unfoldProg rotatedForest
  let optimized := fullOptProg forest
  let [.guardNz _,.load,.dec 1 _,.inc 1 _ false,.guardNz _,.load,.dec ..,.guardNz _,
       .load,.dec ..,.guardNz _,.load,.dec _ r,.guardNz g,.back b _] := traceOf unfolded | return false
  if r != g || g != b then return false
  let [.load,.load,.load,.load,.dec 4 d,.inc 4 h false,.guardNz i,.back j k,
       .inc 3 _ true,.inc 2 _ true,.inc 1 _ true] := traceOf optimized | return false
  return valid forest && certified rotatedForest .unfold && valid unfolded && valid optimized &&
    d == i && i == j && h == k &&
    chaseOutcomes unfolded optimized

private def paddedCountdown (padding : Nat) : Prog :=
  let body := (List.range padding).foldr (fun i e => Expr.step (.pure (.const .u64 1) [] (5+i)) e)
    (.contLoop [4] [1] {})
  program [{countdown with
    id := 0,numVals := 5+padding
    body := .loop [0] [0] {} [(1,word)] [(1,top)] {} <|
      .branch (.brNz 1 2) [
        .step (.pure (.const .u64 1) [] 3) <| .step (.pure (.alu .sub) [1,3] 4) body,
        .ret [1] [] {}]}]

private def budgetTest :=
  let p := paddedCountdown 28
  let q := unfoldProg p
  let large := paddedCountdown 36
  valid p && certified p .unfold && valid q &&
    (q.lookupFunc? 0).any (fun f => cost f.body == 66) &&
    decide (execute q 64 [.word 1] = some (.halted [.word 0] [] [])) &&
    valid large && decide ((unfoldProg large).funcs = large.funcs)

private def joinCopies :=
  let p := program [{joinedCountdown with id := 0}]
  let q := unfoldProg p
  valid p && certified p .unfold && valid q &&
    (q.lookupFunc? 0).any (fun f => (names f.body).joins.length == 4) &&
    decide (execute q 64 [.word 3] = some (.halted [.word 0] [] []))

#guard chaseTest
#guard joinCopies
#guard budgetTest
#guard countedTest && nzTest && liveNzTest && packedTest && nestedTest

private def tests : List (String × Bool) := [
  ("guarded four-copy chase",chaseTest),("two-copy unfolding budget",budgetTest),
  ("fresh joins in unfolded loops",joinCopies),
  ("counted loop rotation",countedTest),
  ("nonzero loop rotation",nzTest),
  ("live nonzero witness blocks rotation",liveNzTest),
  ("existential loop rotation",packedTest),
  ("nested loop rotation",nestedTest),
  ("dead join",checkProgram (program [dead]) fun e => decide (e = cell.body)),
  ("join eta",checkProgram (program [eta]) fun
    | .jp 4 _ _ _ _ (.branch _ [.jmp 4 ..,.jmp 4 ..]) => true
    | _ => false),
  ("join beta",checkProgram (program [single]) fun
    | .step (.pure (.alu .add) [0,0] 1) (.ret [1] [] _) => true
    | _ => false),
  ("vacuous loop",checkProgram (program [vacuous]) fun
    | .step (.mem (.load 0 1 0 _ _ [3] _)) (.step (.mem (.lenBytes 4 1 2)) (.ret [3] [0] _)) => true
    | _ => false),
  ("invariant scan",checkProgram (program [scan]) fun
    | .loop [2] [0,1] _ [(_, .bits (.int .u64))] [_,_] _ (.branch (.brLt _ 1 _) [body,_]) =>
      (backs body).any fun rs => rs.length == 1
    | _ => false),
  ("polymorphic leaf",checkProgram (program [caller,helper]) fun
    | .jp _ _ _ _ (.ret ..) (.branch (.brLt ..)
        [.step (.mem (.splitIdxPos _ _ _ l h ..)) (.step (.mem (.load ..)) (.jmp ..)),.step _ (.jmp ..)]) =>
      l > 1000 && h > 1000
    | _ => false),
  ("per-function fallback",isolated),
  ("changed literal rejected",negative),
  ("bad literal under 24 join cuts",deepRejection),
  ("recursion",let p := {program [recurse] with hasRec := true}
    checkProgram p (fun e => decide (e = recurse.body)) &&
      decide (execute (structOptProg p) 64 [.word 4] = some (.halted [.word 0] [] []))),
  ("external call",checkProgram {program [foreignCall] with
    hasExtern := true,externs := [{id := 0,sig := signature identityFn}]} fun e => decide (e = foreignCall.body)),
  ("indirect and tail",checkProgram {program [indirect,{identityFn with id := 1}] with
    sigs := [(0,signature identityFn)], hasRec := true} fun e => decide (e = indirect.body)),
  ("closure and tail",checkProgram closures fun e => decide (e = closureCaller.body)),
  ("stack",checkProgram (program [stack]) fun e => decide (e = stack.body)),
  ("inlined stack",checkProgram (program [{base with body := .call (.direct 1) [] [] [] [] {} {} done},
    {stack with id := 1}]) fun
    | .step (.mem (.pushStack ..)) (.step (.mem (.popStack ..)) (.ret ..)) => true
    | _ => false),
  ("stack overflow boundary",limits),
  ("nested stack",checkProgram (program [nestedStack,{stack with id := 1}]) fun
    | .step (.mem (.pushStack ..)) (.step (.mem (.pushStack ..))
        (.step (.mem (.popStack ..)) (.step (.mem (.popStack ..)) (.ret ..)))) => true
    | _ => false),
  ("inlined join with caller frame",checkProgram (program [framed,shared]) fun
    | .jp _ _ [_,_] _ (.ret ..) (.jp _ _ [_,_] _ (.jmp ..) (.branch ..)) => true
    | _ => false),
  ("inlined loop with caller frame",checkCountdown countdown fun
    | .jp j _ [_,_] _ (.ret ..) (.branch (.brNz 0 _) [
        .loop _ [1,0] _ _ [_,_] _ (.step _ (.step _ (.branch (.brNz 5 _) [
          .contLoop [5] [4,5] _,.jmp k [5] [4,5] _]))),.jmp l [0] [1,0] _]) => j == k && k == l
    | _ => false),
  ("inlined loop and join with caller frame",checkCountdown joinedCountdown fun
    | .jp _ _ [_,_] _ (.ret ..) (.loop _ [1,0] _ _ [_,_] _
        (.jp _ _ [_,_] _ (.contLoop _ [6,7] _) (.branch _ [_,.jmp _ _ [4,5] _]))) => true
    | _ => false),
  ("existential return join",checkProgram (packedResult false) fun
    | .jp j _ _ q (.ret ..) (.step _ (.jmp k _ _ w)) =>
      j == k && q.packs == [0] && w.packs == [(0,1)]
    | _ => false),
  ("linear pack opened after inlining",openedResult false),
  ("erased witness preserved after inlining",openedResult true),
  ("atomics and threads",checkProgram (program [concurrent,worker]) fun e => decide (e = concurrent.body))]

def runTests := tests.all Prod.snd

def report : IO UInt32 := do
  for (name,ok) in tests do
    IO.println ((if ok then "PASS " else "FAIL ") ++ name)
  return if runTests then 0 else 1

def main : IO UInt32 := report

end LambekSpec.Passes.StructOptTests

