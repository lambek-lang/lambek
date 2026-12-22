import LambekVM.VM
import LambekText.PrintLirt

/-! M2 litmus programs. Registers and capabilities are numbered independently,
in verifier preorder. The main thread participates in the tests. The explorer
chooses successful allocation and spawn, with exit 8 reserved for failure. -/
namespace LambekVM.Litmus
open LambekSpec Verify

private def syncCap : C := .effect .sync
private def word : V := .bits (.int .u64)
private def u64 : E := .bits (.int .u64)
private def quarter := ShareExpr.constExpr PosDyadic.halfOne.half
private def failArm : Expr := .exit 0 1
private def done (vs : List Nat) : Expr := .ret vs [0,1] {}
private def steps (ops : List Instr) (body : Expr) := ops.foldr Expr.step body
private def constant (d : Nat) (v : UInt64) : Instr := .pure (.const .u64 v) [] d

private def program (workers : List Func) (body : Expr) (results nv nc : Nat)
    (np : Nat := 0) (packs : PackTable := []) : Prog :=
  let entry : Func := {
    id := 0, paramVals := [], paramCaps := [(0,syncCap),(1,.effect .exit)]
    retVals := List.replicate results word, retCaps := [syncCap,.effect .exit]
    body := steps [constant 0 8, constant 1 0, constant 2 1, constant 3 42] body
    numVals := nv, numCaps := nc, numPacks := np }
  {funcs := entry::workers, main := 0, schema := [], packs, sigs := [], externs := [], statics := []}

-- An eight-byte allocation yields a singleton witness by unconsing twice.
-- The resulting witness and typed pointer are v+10 and v+11, respectively.
private def singletonCell (ty : E) (v pos mem out : Nat) (next : Expr) : Expr :=
  .branch (.brDivLen v 8 (v+3)) [
    .branch (.brUnconsLen (v+3) (pos+2) (v+4) (v+5) (v+6)) [failArm,
      .branch (.brUnconsLen (v+6) (pos+3) (v+7) (v+8) (v+9)) [
        steps [.ghost (.castPosVal (v+10) (v+7) (v+5) false),
               .ghost (.castMem ty (v+11) (v+1) (v+2) (v+3) mem out)] next,
        failArm]], failArm]

private def pushX (next : Expr) : Expr :=
  .step (.mem (.pushStack 8 8 0 0 1 1 4 5 6 2 3 4 5)) (singletonCell u64 4 0 5 6 next)

private def pushXY (next : Expr) : Expr :=
  pushX <| .step (.mem (.pushStack 8 8 1 4 5 2 16 17 18 3 7 8 9)) <|
    singletonCell u64 16 4 9 10 next

private def pop (ptr top frame mem cap v : Nat) (next : Expr) : Expr :=
  steps [.ghost (.dropMem mem cap), .ghost (.uncastMem v ptr (some (cap,cap+1))),
         .mem (.popStack v top frame (cap+1) (cap+2))] next

private def popXY (x y cap v : Nat) (vs : List Nat) : Expr :=
  pop 27 7 8 y cap v <| pop 15 (cap+2) 4 x (cap+3) (v+1) (done vs)

private def initAtomic (ptr src cap : Nat) : Expr → Expr :=
  steps [.mem (.put ptr (ptr-1) src cap [] none [1] none),
         .ghost (.promoteAtomic ptr (ptr-1) cap none (cap+1)),
         .ghost (.splitCap (cap+1) (cap+2) (cap+3) .half .half)]

-- X and Y have pointer/witness pairs (15,14), (27,26) and halves
-- (13,14), (17,18). Restore full authority before leaving either phase.
private def atomics (next : Expr) : Expr :=
  pushXY <| initAtomic 15 6 11 <| initAtomic 27 10 15 next

private def finishXY (x y cap v : Nat) (vs : List Nat) : Expr :=
  steps [.ghost (.joinCap 13 x cap), .ghost (.joinCap 17 y (cap+1)),
         .ghost (.demoteAtomic 15 14 cap none (cap+2)),
         .ghost (.demoteAtomic 27 26 (cap+1) none (cap+3))] <|
    popXY (cap+2) (cap+3) (cap+4) v vs

private def cellQuant : FuncQuant :=
  {forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1]}
private def xyQuant : FuncQuant :=
  {forallNoms := ⟨[0,1],[],[],[],[],[]⟩, forallPos := [0,1,2,3]}
private def cellSub (c pos : Nat) : CallSubst :=
  {cells := [(0,c)], pos := [(0,.var pos),(1,.var (pos+1))]}
private def xySub : CallSubst :=
  {cells := [(0,0),(1,1)], pos := [(0,.var 0),(1,.var 1),(2,.var 4),(3,.var 5)]}

private def xPorts : ValPorts :=
  [(0,.ptr u64 (.cell 0) (.var 0) (.var 1)),(1,.isOne 8 (.var 0) (.var 1))]
private def xyPorts : ValPorts :=
  xPorts ++ [(2,.ptr u64 (.cell 1) (.var 2) (.var 3)),(3,.isOne 8 (.var 2) (.var 3))]
private def atomic (i : Nat) (q : ShareExpr) : C :=
  .atomic (.scalar .u64) i (.var (2*i)) (.var (2*i+1)) q

private def spawnWorker (fn : Nat) (vs cs : List Nat) (h tid tok : Nat)
    (sub : CallSubst) (next : Expr) : Expr :=
  .branch (.brSpawn fn vs cs 0 h tid tok sub) [next,failArm]

private def store (ord : SyncOrder) (ptr one cap val : Nat) : Instr :=
  .effect (.atomicStore (.scalar .u64) ord .system ptr one [val] cap 0 none none)
private def load (ord : SyncOrder) (ptr one cap dst : Nat) : Instr :=
  .effect (.atomicLoad (.scalar .u64) ord .system ptr one cap 0 none none [dst] none)

-- EpochRCU uses X for reader activity and Y for retirement. If the reader
-- hasn't announced itself at the expedited fence, its later acquire fence
-- must import retirement. Otherwise the reclaimer must see the announcement.
private def buffering (wr rd : SyncOrder) (epoch : Bool := false) : Prog :=
  let reader := if epoch then [Instr.effect (.fence (.mem .acquire .system) 0 [] [])] else []
  let reclaimer := if epoch then [Instr.effect (.fence .globalExpedited 0 [] [])] else []
  let worker : Func := {
    id := 1, quant := xyQuant, paramVals := xyPorts ++ [(4,word)]
    paramCaps := [(0,syncCap),(1,atomic 0 .half),(2,atomic 1 .half)]
    retVals := [word], retCaps := [syncCap,atomic 0 .half,atomic 1 .half]
    numVals := 6, numCaps := 4, numPacks := 0
    body := steps ([store wr 2 3 2 4] ++ reclaimer ++ [load rd 0 1 1 5]) (.ret [5] [0,1,2] {}) }
  let body := atomics <| spawnWorker 1 [15,14,27,26,2] [14,18] 0 28 19 xySub <|
    steps ([store wr 15 14 13 2] ++ reader ++ [load rd 27 26 17 29]) <|
    .threadJoin 28 19 [30] [20,21] {} <| finishXY 20 21 22 31 [29,30]
  program [worker] body 2 33 32

def sbRelaxed := buffering .relaxed .relaxed
def sbSeqCst := buffering .seqCst .seqCst
def epochRCU := buffering .relaxed .relaxed true

-- Spawn a chain before performing each thread's memory actions. Thus no
-- spawn carries a write to either reader, and no join precedes a read.
-- This keeps exhaustive DFS small while allowing all four threads to race.
private def iriw (wr rd : SyncOrder) : Prog :=
  let sub : CallSubst :=
    {cells := [(0,0),(1,1)], pos := [(0,.var 0),(1,.var 1),(2,.var 2),(3,.var 3)]}
  let x := atomic 0 quarter
  let y := atomic 1 quarter
  let last : Func := {
    id := 3, quant := xyQuant, paramVals := xyPorts
    paramCaps := [(0,syncCap),(1,x),(2,y)], retVals := [word,word], retCaps := [syncCap,x,y]
    numVals := 6, numCaps := 4, numPacks := 0
    body := steps [load rd 2 3 2 4,load rd 0 1 1 5] (.ret [4,5] [0,1,2] {}) }
  let first : Func := {
    id := 2, quant := xyQuant, paramVals := xyPorts
    paramCaps := [(0,syncCap),(1,x),(2,y),(3,x),(4,y)]
    retVals := [word,word,word,word], retCaps := [syncCap,x,y,x,y]
    numVals := 10, numCaps := 9, numPacks := 0
    body := .branch (.brSpawn 3 [0,1,2,3] [3,4] 0 0 4 6 sub) [
      steps [load rd 0 1 1 5,load rd 2 3 2 6] <|
      .threadJoin 4 6 [7,8] [7,8] {} (.ret [5,6,7,8] [0,1,2,7,8] {}),
      .step (constant 9 8) (.ret [9,9,9,9] [0,1,2,3,4] {})] }
  let writer : Func := {
    id := 1, quant := xyQuant, paramVals := xyPorts ++ [(4,word),(5,word)]
    paramCaps := first.paramCaps ++ [(5,atomic 1 .half)]
    retVals := first.retVals, retCaps := first.retCaps ++ [atomic 1 .half]
    numVals := 11, numCaps := 12, numPacks := 0
    body := .branch (.brSpawn 2 [0,1,2,3] [1,2,3,4] 0 0 6 7 sub) [
      .step (store wr 2 3 5 4) <|
      .threadJoin 6 7 [7,8,9,10] [8,9,10,11] {} (.ret [7,8,9,10] [0,8,9,10,11,5] {}),
      .ret [5,5,5,5] [0,1,2,3,4,5] {}] }
  let body := atomics <|
    steps [.ghost (.splitCap 14 19 20 quarter quarter), .ghost (.splitCap 18 21 22 quarter quarter)] <|
    spawnWorker 1 [15,14,27,26,2,0] [19,21,20,22,17] 0 28 23 xySub <|
    .step (store wr 15 14 13 2) <|
    .threadJoin 28 23 [29,30,31,32] [24,25,26,27,28] {} <|
    steps [.ghost (.joinCap 24 26 29), .ghost (.joinCap 25 27 30),
           .ghost (.joinCap 13 29 31), .ghost (.joinCap 28 30 32),
           .ghost (.demoteAtomic 15 14 31 none 33), .ghost (.demoteAtomic 27 26 32 none 34)] <|
    popXY 33 34 35 33 [29,30,31,32]
  program [writer,first,last] body 4 35 41

def iriwRelAcq := iriw .release .acquire
def iriwSeqCst := iriw .seqCst .seqCst

-- Read the flag before joining. The join returns exclusive ordinary memory
-- authority, so only the published branch reads the payload.
def mpRelAcq : Prog :=
  let payload := fun m => CapTy.mem u64 1 (.var 2) (.var 3) m
  let producer : Func := {
    id := 1, quant := xyQuant, paramVals := xyPorts ++ [(4,word),(5,word)]
    paramCaps := [(0,syncCap),(1,atomic 0 .half),(2,payload .uninit)]
    retVals := [], retCaps := [syncCap,atomic 0 .half,payload full]
    numVals := 6, numCaps := 5, numPacks := 0
    body := steps [.mem (.put 2 3 2 4 [] none [4] none),store .release 0 1 1 5] (.ret [] [0,1,4] {}) }
  let body := pushXY <| initAtomic 15 6 11 <|
    spawnWorker 1 [15,14,27,26,3,2] [14,10] 0 28 15 xySub <|
    .step (load .acquire 15 14 13 29) <| .threadJoin 28 15 [] [16,17] {} <|
    steps [.ghost (.joinCap 13 16 18),.ghost (.demoteAtomic 15 14 18 none 19)] <|
    .branch (.brNz 29 30) [
      .step (.mem (.load 27 26 17 [] none [31] none)) (popXY 19 17 20 32 [29,31]),
      popXY 19 17 26 34 [29,1]]
  program [producer] body 2 36 32

def stackBorrowSpawn : Prog :=
  let mem := CapTy.mem u64 0 (.var 0) (.var 1) full
  let child : Func := {
    id := 1, quant := cellQuant, paramVals := xPorts, paramCaps := [(0,mem)]
    retVals := [word], retCaps := [mem], numVals := 3, numCaps := 2, numPacks := 0
    body := .step (.mem (.load 0 1 0 [] none [2] none)) (.ret [2] [0] {}) }
  let body := pushX <| .step (.mem (.put 15 14 6 7 [] none [3] none)) <|
    spawnWorker 1 [15,14] [7] 0 16 8 (cellSub 0 0) <|
    .threadJoin 16 8 [17] [9] {} <| pop 15 3 4 9 10 18 (done [17])
  program [child] body 1 19 13

private def pool : PoolRef := .var 0
private def poolShare (q : ShareExpr) : C := .poolCap pool (.share q) (.ro true)
private def poolQuant : FuncQuant :=
  {forallNoms := ⟨[],[0],[],[],[],[]⟩, forallPos := [0,1]}
private def poolSub : CallSubst := {pools := [(0,pool)], pos := [(0,.var 0),(1,.var 1)]}

-- A null niche represents the unpublished pointer. A hit projects a pointer
-- into the Sync pool. The consumer both dereferences and returns the upgraded
-- slot, so omitting the fence would violate the declared return type.
private def optionalPtr : PackDecl := {
  poolArity := 1, disc := .nicheNull 0, slotCount := 1
  arms := [{valTypes := []}, {
    existsQuant := {pos := [0,1]}
    valTypes := [.ptr (.bits (.int .u64)) (.pool (.param 0)) (.var 0) (.var 1)]
    zeroValWits := [.isOne 8 (.var 0) (.var 1)]}] }

private def slotTy : E := .pack 0 [pool] [.optPtr]
private def slotAtom : AtomicTy PoolRef := .ptr 0 [pool]

private def consumer : Func :=
  let flag := CapTy.atomic slotAtom 0 (.var 0) (.var 1) .half
  let ret := fun flag v => Expr.ret [3,flag,v] [0,1,2] {packs := [(0,0)]}
  { id := 1, quant := {poolQuant with forallNoms := ⟨[0],[0],[],[],[],[]⟩, existsQuant := {packs := [0]}}
    paramVals := [(0,.ptr slotTy (.cell 0) (.var 0) (.var 1)),(1,.isOne 8 (.var 0) (.var 1))]
    paramCaps := [(0,syncCap),(1,flag),(2,poolShare .half)]
    retVals := [.packSlot 0 [pool] 0 0 false,word,word], retCaps := [syncCap,flag,poolShare .half]
    numVals := 9, numCaps := 4, numPacks := 1
    body := steps [.effect (.atomicLoad slotAtom .relaxed .system 0 1 1 0 (some 2) none [2] (some 0)),
                   .effect (.fence (.mem .acquire .system) 0 [2] [3])] <|
      .branch (.brOpenPack 0 [pool] 0 none [3] none
        [⟨{},[],[],[]⟩,⟨{pos := [2,3]},[4],[5],[]⟩]) [
          .step (constant 6 0) (ret 6 6),
          steps [constant 7 1,.mem (.load 4 5 2 [] none [8] none)] (ret 7 8)] }

-- The heap allocation has non-stack bounds suitable for existential packing.
private def heapCell (ty : E) (size c pos v cap : Nat) (next : Expr) : Expr :=
  .branch (.brAllocCell size 0 8 c pos (pos+1) v (v+1) (v+2) cap (cap+1))
    [singletonCell ty v pos cap (cap+2) next, failArm]

def mpDepFence : Prog :=
  let finish := steps [
    .ghost (.joinCap 12 20 22), .ghost (.joinCap 8 21 23),
    .ghost (.demoteAtomic 15 14 22 (some 23) 24),
    .mem (.take 15 14 24 25 [23] none [36] (some (3,none))),
    .ghost (.uncastMem 37 15 (some (25,26))), .mem (.popStack 37 4 5 26 27),
    .ghost (.poolDestroy 23 28), .ghost (.redeem 28 19 29), .ghost (.dropImm 28),
    .ghost (.dropMem 29 30), .ghost (.uncastMem 38 29 (some (30,31))), .mem (.freeCell 38 15 31)]
    (done [34,35])
  let publish := spawnWorker 1 [15,14] [13,9] 0 30 17 {poolSub with cells := [(0,0)]} <|
    steps [.mem (.put 29 28 16 18 [] none [3] none),
           .ghost (.deposit 31 8 29 18 19),
           .mem (.mkPack 0 [pool] 1 1 {pos := [(0,.var 4),(1,.var 5)]} none [32] none [31] [28] []),
           .effect (.atomicStore slotAtom .release .system 15 14 [32] 12 0 (some 8) none)] <|
    .threadJoin 30 17 [33,34,35] [20,21] {packs := [2]} finish
  let body := .step (.ghost (.poolNew 0 3 (.ro true))) <|
    .step (.mem (.pushStack 8 8 0 0 1 1 4 5 6 2 4 5 6)) <| singletonCell slotTy 4 0 6 7 <|
    steps [.ghost (.splitCap 3 8 9 .half .half),
           .mem (.mkPack 0 [pool] 0 0 {} none [16] none [] [] []),
           .mem (.put 15 14 7 10 [8] none [16] none),
           .ghost (.promoteAtomic 15 14 10 (some 8) 11),
           .ghost (.splitCap 11 12 13 .half .half)] <|
    .branch (.brNz 0 17) [heapCell u64 17 1 4 18 14 publish,failArm]
  program [consumer] body 2 39 32 4 [(0,optionalPtr)]

-- The hidden base and full memory make Box non-Copy. Only the owner can
-- recover them. Opening a borrowed slot projects the pointer through Φ_r.
private def box : PackDecl := {
  disc := .unit, slotCount := 1
  arms := [{
    existsQuant := {cells := [0],pos := [0,1]}
    valTypes := [.ptr (.bits (.int .u64)) (.cell 0) (.var 0) (.var 1)]
    zeroValWits := [.isOne 8 (.var 0) (.var 1)]
    hiddenCaps := [.base 0 (.var 0) (.var 1),.mem (.bits (.int .u64)) 0 (.var 0) (.var 1) full]}] }

private def boxTy : E := .pack 0 [] [.ptr]

private def borrow : Func := {
  id := 1, quant := poolQuant
  paramVals := [(0,.ptr boxTy (.pool pool) (.var 0) (.var 1)),(1,.isOne 8 (.var 0) (.var 1))]
  paramCaps := [(0,poolShare quarter)], retCaps := [poolShare quarter], retVals := [word]
  numVals := 6, numCaps := 2, numPacks := 1
  body := steps [.mem (.load 0 1 0 [] none [2] (some (0,none))),
                 .mem (.openPack 0 [] 0 {pos := [2,3]} [2] (some 0) [3] [4] []),
                 .mem (.load 3 4 0 [] none [5] none)] (.ret [5] [0] {}) }

def arcPoolRo4th : Prog :=
  let finish := steps [
    .pure (.alu .add) [35,36] 39, .pure (.alu .add) [37,38] 40, .pure (.alu .add) [39,40] 41,
    .ghost (.joinCap 24 25 28), .ghost (.joinCap 26 27 29), .ghost (.joinCap 28 29 30),
    .ghost (.poolDestroy 30 31), .ghost (.redeem 31 13 32), .ghost (.dropImm 31),
    .mem (.take 16 15 32 33 [] none [42] (some (1,some 34))),
    .ghost (.uncastMem 43 16 (some (33,35))), .mem (.freeCell 43 4 35),
    .mem (.openPack 0 [] 1 {cells := [2],pos := [8,9]} [42] (some 34) [44] [45] [36,37]),
    .ghost (.dropMem 37 38), .ghost (.uncastMem 46 44 (some (38,39))), .mem (.freeCell 46 36 39)]
    (done [41])
  let readers := spawnWorker 1 [30,15] [16] 0 31 20 poolSub <|
    spawnWorker 1 [30,15] [17] 1 32 21 poolSub <|
    spawnWorker 1 [30,15] [18] 2 33 22 poolSub <|
    spawnWorker 1 [30,15] [19] 3 34 23 poolSub <|
    .threadJoin 31 20 [35] [24] {} <| .threadJoin 32 21 [36] [25] {} <|
    .threadJoin 33 22 [37] [26] {} <| .threadJoin 34 23 [38] [27] {} finish
  let setup := steps [
    .mem (.put 28 27 8 9 [] none [3] none),
    .mem (.mkPack 0 [] 0 0 {cells := [(0,1)],pos := [(0,.var 4),(1,.var 5)]}
      none [29] (some 10) [28] [27] [7,9]),
    .mem (.put 16 15 5 11 [] none [29] (some 10)), .ghost (.poolNew 0 12 (.ro true)),
    .ghost (.deposit 30 12 16 11 13),
    .ghost (.splitCap 12 14 15 .half .half),
    .ghost (.splitCap 14 16 17 quarter quarter), .ghost (.splitCap 15 18 19 quarter quarter)] readers
  let body := Expr.branch (.brNz 0 4)
    [heapCell boxTy 4 0 0 5 3 (heapCell u64 4 1 4 17 6 setup),failArm]
  program [borrow] body 1 47 40 2 [(0,box)]

-- Exploration reports one event list per outcome, without a heap counter.
-- Replay those exact reads (including old messages) to inspect the final heap.
private def choice (event : ConcEvent) : SchedChoice :=
  { tid := event.tid
    pickTs := match event.action with
      | .atomicLoad _ _ _ _ ts => ts
      | _ => 0 }

-- All four workers first load the same linear pack, then all open their
-- borrows, then all read the payload, then all return. Keep the parent's
-- setup and teardown in their original order around those four rounds.
private def checkConcurrentBorrows (events : List ConcEvent) : IO Unit := do
  let parent := events.filter (·.tid == 0)
  let firstJoin := parent.findIdx fun e => match e.action with
    | .join _ => true
    | _ => false
  let round := [1,2,3,4].map fun tid => ({tid} : SchedChoice)
  let schedule := (parent.take firstJoin).map choice ++ (List.replicate 4 round).flatten ++
    (parent.drop firstJoin).map choice
  let r := runSolo arcPoolRo4th [] {mode := .trace schedule}
  unless r.outcome == some (.halted [.word 168] [] []) && r.liveHeapBlocks == 0 do
    throw (IO.userError "Interleaved PoolRo borrow failed or leaked")

private def checkLitmus (name : String) (p : Prog) (expected : List (List UInt64))
    (states : Nat := 4096) : IO Unit := do
  let src ← IO.FS.readFile s!"examples/m2/{name}.lirt"
  unless LambekText.printLirt p == src do
    throw (IO.userError s!"{name} differs from its Lean definition")
  let parsed ← IO.ofExcept (LambekText.parseLirt src)
  let r := exploreSchedules parsed [] {mode := .explore 96 states, trace := true}
  if let some msg := r.error then throw (IO.userError s!"{name} failed verification. {msg}")
  let wanted := expected.map fun ws => ConcOutcome.halted (ws.map RawVal.word) [] []
  unless !r.stuckFound && !r.trappedFound && r.completedTraces > 0 &&
      r.traces.length == wanted.length && r.distinctOutcomes.length == wanted.length &&
      wanted.all r.distinctOutcomes.contains do
    throw (IO.userError s!"{name} unexpected outcomes {repr r.distinctOutcomes}")
  for events in r.traces, out in r.distinctOutcomes do
    let replay := runSolo p [] {mode := .trace (events.map choice)}
    unless replay.outcome == some out && replay.liveHeapBlocks == 0 && replay.events == events do
      throw (IO.userError s!"{name} replay failed or leaked for {repr out}")
    if name == "arc_poolro_4th" then checkConcurrentBorrows events

/-- Run from the repository root. Keep the interpreter checks bounded and let the
native CLI test exhaust the weak-memory schedules. -/
def runAllLitmus : IO Unit := do
  let fib ← IO.ofExcept (LambekText.parseLirt (← IO.FS.readFile "examples/m1/fib.lirt"))
  let solo := runSolo fib
  unless solo.outcome == some (.halted [.word 55] [55] []) && solo.liveHeapBlocks == 0 do
    throw (IO.userError "Solo Fibonacci mismatch")
  let pairs : List (List UInt64) := [[0,0],[0,1],[1,0],[1,1]]
  let quads := pairs.flatMap fun a => pairs.map (a ++ ·)
  checkLitmus "sb_relaxed" sbRelaxed pairs
  checkLitmus "sb_seqcst" sbSeqCst pairs.tail
  checkLitmus "epoch_rcu" epochRCU pairs.tail
  checkLitmus "mp_rel_acq" mpRelAcq [[0,0],[1,42]]
  checkLitmus "mp_dep_fence" mpDepFence [[0,0],[1,42]]
  checkLitmus "iriw_rel_acq" iriwRelAcq quads
  checkLitmus "iriw_seqcst" iriwSeqCst (quads.erase [1,0,1,0]) 25000
  checkLitmus "arc_poolro_4th" arcPoolRo4th [[168]]
  checkLitmus "stack_borrow_spawn" stackBorrowSpawn [[42]]

end LambekVM.Litmus
