import LambekSpec.ConcMachine
import LambekSpec.RawMachine

namespace LambekSpec.ConcMachineTests
open Verify

private def word : V := .bits (.int .u64)

private def base : Func := {
  id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
  body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (fs : List Func) : Prog :=
  {funcs := fs, main := 0, schema := [], packs := [], sigs := [], externs := [], statics := []}

private def poolCast (w : IntWidth) (align1 : Bool) : Prog :=
  program [{base with
    quant := {forallPos := [0,1]}, numVals := 4
    paramVals := [(0,.ptr byte (.pool .static) (.var 0) (.var 1)),(1,.len 1 (.var 0) (.var 1))]
    body := .branch (.brPoolCastPod (.bits (.int w) align1) 0 1 2 3) [base.body,base.body]}]

theorem poolCastByteAligned : verifyProg (poolCast .u64 true) = .ok () ∧
    (poolCast .u64 true).usesAddrObs = false := ⟨rfl,rfl⟩
theorem poolCastNatural : verifyProg (poolCast .u64 false) = .ok () ∧
    (poolCast .u64 false).usesAddrObs = true := ⟨rfl,rfl⟩
theorem poolCastByte : (poolCast .u8 false).usesAddrObs = false := rfl

private def run (p : Prog) (limit fuel : Nat) (args : List RawVal := []) : Option ConcOutcome := do
  let types ← collectProgTypes p
  let s ← initConcState p args
  (runSteps p types zeroMmio noExtern limit s (List.replicate fuel {})).outcome

-- The join exits the countdown loop by a tail transfer. The ordinary
-- caller then adds the original argument to the result.
private def finish : Func := {base with
  id := 2, paramVals := [(0,word)], retVals := [word], numVals := 1
  body := .ret [0] [] {}}

private def countdown : Func := {finish with
  id := 1, numVals := 9, numCaps := 3
  body := .step (.pure (.const .u64 1) [] 1) <|
    .step (.pure (.const .u64 0) [] 2) <|
    .jp 7 [(3,word)] [(1,.stackTop 0 0)] {} (.tailCall (.direct 2) [3] [] {} {}) <|
    .loop [0,2] [0] {} [(4,word),(5,word)] [(2,.stackTop 0 0)] {} <|
    .branch (.brNz 4 6) [
      .step (.pure (.alu .sub) [4,1] 7) <|
      .step (.pure (.alu .add) [5,4] 8) <| .contLoop [7,8] [2] {},
      .jmp 7 [5] [2] {}]}

private def solo : Prog := program [{finish with
  id := 0, numVals := 3
  body := .call (.direct 1) [0] [] [1] [] {} {} <|
    .step (.pure (.alu .add) [0,1] 2) <| .ret [2] [] {}},countdown,finish]

theorem soloVerified : verifyProg solo = .ok () := rfl

-- Reduce the machine equalities directly in the kernel to avoid expanding
-- the intermediate verifier contexts during elaboration.
theorem reservedAndLocal :
    (collectProgTypes solo >>= fun ts => do
      let f ← ts.get 1
      return (← f.valTy 3, ← f.valTy 6, ← f.valTy 8, ← f.capTy 1)) =
      some (word,.nz,word,.stackTop 0 0) := by decide +kernel
theorem soloRun : run solo 16 32 [.word 3] = some (.halted [.word 9] [] []) := by decide +kernel
theorem callOverflow : run solo 15 1 [.word 3] = some (.trapped [] []) := by decide +kernel

private def stack : Prog := program [{base with
  numVals := 3, numCaps := 5
  body := .step (.mem (.pushStack 9 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .step (.mem (.popStack 1 1 2 3 4)) <| .ret [] [] {}}]

theorem stackVerified : verifyProg stack = .ok () := rfl
theorem paddedOverflow : run stack 15 1 = some (.trapped [] []) := by decide +kernel
theorem exactFit : run stack 16 3 = some (.halted [] [] []) := by decide +kernel

private def first (p : Prog) (limit : Nat) (c : SchedChoice) (args : List RawVal := []) :
    Option (ConcStatus × ConcAction) := do
  let types ← collectProgTypes p
  let s ← initConcState p args
  let .ok u ev := stepConc p types zeroMmio noExtern limit s c | none
  return (u.status,ev.action)

theorem callOverflowEvent : first solo 15 {} [.word 3] = some (.trapped,.stackOverflow) :=
  by decide +kernel
theorem cleanOverflow : first stack 15 {} = some (.trapped,.stackOverflow) := by decide +kernel
theorem addressOverflow : first stack 16 {allocAddr := some (WordWidth.w64.maxAddr-8)} =
    some (.trapped,.stackOverflow) := by decide +kernel

theorem bounds :
    solo.funcStackBytes 0 = some 16 ∧ solo.funcStackBytes 1 = some 0 ∧
    stack.funcStackBytes 0 = some 16 ∧ stack.noTrapAt 16 = false ∧ stack.noTrapAt 17 = true ∧
    solo.usesThreads = false ∧ solo.usesAtomics = false ∧ solo.usesAddrObs = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def observed := program [{base with
  numVals := 4, numCaps := 6
  body := .jp 0 [] [(1,.stackTop 0 0)] {}
    (.step (.mem (.pushStack 9 8 0 0 1 1 0 1 2 1 2 3 4)) <|
     .step (.pure .ptrEq [1,1] 3) <| .step (.mem (.popStack 1 2 3 4 5)) base.body)
    (.jmp 0 [] [0] {})}]

theorem observedVerified : verifyProg observed = .ok () := rfl
theorem nestedAddressObservation : observed.usesAddrObs = true := rfl

-- Cell 0 holds the flag and cell 1 holds the payload. Each is one byte.
private def octet : E := .bits (.int .u8)
private def syncCap : C := .effect .sync
private def flag (q : ShareExpr) : C := .atomic (.scalar .u8) 0 (.var 0) (.offset 0 1) q
private def buffer (i : Nat) (m : MemPerm) : C := .mem octet i (.var i) (.offset i 1) m
private def portsFn : Func := {base with
  quant := {forallNoms := ⟨[0,1],[],[],[],[],[]⟩, forallPos := [0,1]}
  paramVals := [(0,.ptr octet (.cell 0) (.var 0) (.offset 0 1)),(1,.isOne 1 (.var 0) (.offset 0 1)),
                (2,.ptr octet (.cell 1) (.var 1) (.offset 1 1)),(3,.isOne 1 (.var 1) (.offset 1 1))]}

private def sender : Func := {portsFn with
  id := 1, numVals := 6, numCaps := 5
  paramCaps := [(0,syncCap),(1,flag .half),(2,buffer 1 .uninit)]
  retCaps := [syncCap,flag .half,buffer 1 full]
  body := .step (.pure (.const .u8 42) [] 4) <|
    .step (.mem (.put 2 3 2 4 [] none [4] none)) <|
    .step (.pure (.const .u8 1) [] 5) <|
    .step (.effect (.atomicStore (.scalar .u8) .release .system 0 1 [5] 1 0 none none)) <|
    .ret [] [0,1,4] {}}

private def receiver : Func := {portsFn with
  numVals := 8, numCaps := 14
  paramCaps := [(0,syncCap),(1,buffer 0 .uninit),(2,buffer 1 .uninit)]
  retCaps := [syncCap,flag .one,buffer 1 .uninit], retVals := [.bits (.int .u8),.bits (.int .u8)]
  body := .step (.pure (.const .u8 0) [] 4) <|
    .step (.mem (.put 0 1 1 4 [] none [4] none)) <|
    .step (.ghost (.promoteAtomic 0 1 4 none 5)) <|
    .step (.ghost (.splitCap 5 6 7 .half .half)) <|
    .branch (.brSpawn 1 [0,1,2,3] [7,2] 0 0 5 8
      {cells := [(0,0),(1,1)], pos := [(0,.var 0),(1,.var 1)]}) [
      .step (.effect (.atomicLoad (.scalar .u8) .acquire .system 0 1 6 0 none none [6] none)) <|
      .threadJoin 5 8 [] [9,10] {} <|
      .step (.mem (.take 2 3 10 11 [] none [7] none)) <|
      .step (.ghost (.joinCap 6 9 12)) <| .ret [6,7] [0,12,11] {},
      .step (.ghost (.joinCap 6 7 13)) <| .ret [4,4] [0,13,2] {}]}

private def messages := program [receiver,sender]

theorem messagesVerified : verifyProg messages = .ok () := rfl
theorem concurrentFeatures :
    messages.usesThreads = true ∧ messages.usesAtomics = true ∧ messages.usesAddrObs = false :=
  ⟨rfl,rfl,rfl⟩

-- Check the parent's view *before* join imports the child's final view.
-- Timestamp 2 is the initial promotion and 3 is the child's release.
private def receive (messages : Prog) (ts : Nat) : Option (Nat × ConcOutcome) := do
  let types ← collectProgTypes messages
  let s ← initConcState messages [.ptr 0 0,.zeroSlot,.ptr 1 0,.zeroSlot]
  let (0,h) ← s.heap.allocBlock messages.wordWidth 4096 1 1 | none
  let (1,h) ← h.allocBlock messages.wordWidth 4097 1 1 | none
  let s := {s with heap := h, nextAddr := 4098}
  let s := runSteps messages types zeroMmio noExtern 16 s
    (List.replicate 5 {tid := 0} ++ List.replicate 5 {tid := 1} ++ [{pickTs := ts}])
  let parent ← s.threads.find? 0
  let final := runSteps messages types zeroMmio noExtern 16 s (List.replicate 4 {})
  return (parent.curView.get (1,0), ← final.outcome)

theorem messagePassing :
    receive messages 3 = some (1,.halted [.word 1,.word 42] [] []) := by decide +kernel
theorem initialFlag :
    receive messages 2 = some (0,.halted [.word 0,.word 42] [] []) := by decide +kernel

private def featureProgram : Prog :=
  let fallback := Expr.step (.pure (.const .u64 0) [] 2) (.ret [2] [] {})
  let success := Expr.step (.ghost (.dropImm 1)) (.ret [1] [] {})
  let body := Expr.step (.pure (.const .u64 13) [] 0) <|
    .step (.pure (.unop (.popcnt .u64)) [0] 1) <|
    .branch (.brHasFeat .popcnt 1) [success,fallback]
  let f := {base with body, numCaps := 2, numVals := 3, retVals := [.bits (.int .u64)]}
  program [f]

example : verifyProg featureProgram = .ok () := rfl

private def onMachine (enabled : Bool) : Option ConcOutcome := do
  let types ← collectProgTypes featureProgram
  let s ← initConcState featureProgram
  (runSteps featureProgram types zeroMmio noExtern 128 {s with caps := fun _ => enabled}
    (List.replicate 5 {})).outcome

example : onMachine true = some (.halted [.word 3] [] []) := by decide +kernel
example : onMachine false = some (.halted [.word 0] [] []) := by decide +kernel

private def messages32 := {messages with wordWidth := .w32}
example : verifyProg messages32 = .ok () := rfl
example : receive messages32 3 = some (1,.halted [.word 1,.word 42] [] []) := by decide +kernel

private def port32 : Prog :=
  let f := {base with
    paramVals := [(0,.mmioPtr .u32)], paramCaps := [(0,.effect .mmio)]
    retVals := [.bits (.int .u32)], retCaps := [.effect .mmio], numVals := 5, numCaps := 2
    body := .step (.pure (.const .u8 255) [] 1) <|
      .step (.pure (.unop (.sext .u8)) [1] 2) <|
      .step (.effect (.mmioStore .u32 0 2 0)) <|
      .step (.effect (.mmioLoad 3 .u32 0 0)) <|
      .step (.pure (.alu .add) [2,3] 4) <| .ret [4] [0] {}}
  {program [f] with wordWidth := .w32}

private def runPortRaw : Option RawOutcome := do
  let types ← RawProgTypes.build port32
  let s ← initRawState port32 [.word 4]
  (runRaw port32 types zeroMmio (fun _ _ _ => none) 16 (List.replicate 6 {}) s).outcome?

example : verifyProg port32 = .ok () := rfl
example : run port32 16 6 [.word 4] = some (.halted [.word 0xffffffff] []
    [(.store .u32 4 0xffffffff),(.load .u32 4 0)]) := by decide +kernel
example : runPortRaw = some (.halted [.word 0xffffffff] []
    [(.store .u32 4 0xffffffff),(.load .u32 4 0)]) := by decide +kernel
example : evalDivNz .w32 false true 0x80000000 0xffffffff = 0x80000000 := by decide
example : evalDivNz .w32 false true 0xfffffff8 2 = 0xfffffffc := by decide

private def packed32 : Prog :=
  let decl : PackDecl := {disc := .nicheZero 0, slotCount := 1, arms := [{valTypes := []},{valTypes := [.nz]}]}
  let f := {base with
    paramVals := [(0,.nz)], retVals := [.bits (.int .u16)], numVals := 5, numPacks := 1
    body := .step (.mem (.mkPack 0 [] 1 0 {} none [1] none [0] [] [])) <|
      .branch (.brOpenPack 0 [] 0 none [1] none [⟨{},[],[],[]⟩,⟨{},[2],[],[]⟩])
        [.step (.pure (.const .u16 0) [] 3) (.ret [3] [] {}),
         .step (.pure (.const .u16 65535) [] 4) (.ret [4] [] {})]}
  {program [f] with wordWidth := .w32, packs := [(0,decl)]}

private def runPackedRaw : Option RawOutcome := do
  let types ← RawProgTypes.build packed32
  let s ← initRawState packed32 [.word 0xffffffff]
  (runRaw packed32 types zeroMmio (fun _ _ _ => none) 16 (List.replicate 4 {}) s).outcome?

example : verifyProg packed32 = .ok () := rfl
example : run packed32 16 4 [.word 0xffffffff] = some (.halted [.word 65535] [] []) := by decide +kernel
example : runPackedRaw = some (.halted [.word 65535] [] []) := by decide +kernel

private def bytes32 : Option (List UInt8 × List RawVal) := do
  let h : RawHeap := {}
  let reps := [SlotRep.word false]
  let bs ← h.slotBytes .w32 reps [.word 0x12345678]
  return (bs, ← Conc.decodeSlotBytes .w32 h reps bs)

example : bytes32 = some ([0x78,0x56,0x34,0x12],[.word 0x12345678]) := by decide +kernel
example : Conc.discArm .w32 (.nicheZero 0) [0,0,0,0] = some 0 := by decide +kernel
example : Conc.discArm .w32 (.nicheZero 0) [0,0,0,1] = some 1 := by decide +kernel

private def relocate32 (addr : Nat) :=
  let h : RawHeap := {codeAddrs := [(0,addr)]}
  h.relocate .w32 [1,2,3,4,0,0,0,0] [] [.fnPtr 4 0]

example : relocate32 0x12345679 = some [1,2,3,4,0x79,0x56,0x34,0x12] := by decide +kernel
example : relocate32 (2^32) = none := by decide +kernel
example : (RawHeap.mk [] 0 [] []).allocBlock .w32 0xfffffffc 4 4 = none := by decide +kernel

-- A pair always has two 64-bit halves, independent of the slot codec.
private def pairBytes := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16].map UInt8.ofNat
private def halves := [RawVal.word 0x0807060504030201, .word 0x100f0e0d0c0b0a09]
example : Conc.atomBytes .w64 {} {} 0 (.pair128 0) halves = some pairBytes := by decide +kernel
example : Conc.atomRead .w64 {} {} 0 (.pair128 0) pairBytes = some halves := by decide +kernel

private def clocks : Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let s : ConcState := {heap := {raw := {}}, threads := .empty, nextAddr := 1}
  let t : ThreadState := {tid := 0, funcId := 0, expr := base.body}
  let t := t.wrote (.singleton (1,0) 4)
  let m : MemMsg := ⟨2,0,[0],by decide,5,by decide,.singleton (3,0) 6,true,1,1⟩
  let (s,t) ← Conc.observe s t 0 .seqCst m [] []
  let (_,u) := Conc.barrier s t (.mem .storeStore .system)
  return (s.heap.scFenceView.get (1,0), s.heap.scLoc.get (2,0), t.curView.get (3,0),
    u.relView.get (1,0), u.relView.get (2,0), u.relView.get (3,0))

theorem scReadAndStoreFence : clocks = some (0,5,6,4,0,0) := by decide +kernel

theorem storeFencePreservesRelease (s : ConcState) (t : ThreadState) :
    t.relView.le (Conc.barrier s t (.mem .storeStore .system)).2.relView :=
  View.left _ _

private def pendingRead : Option (Nat × Nat × Nat × Nat × Nat × Nat) := do
  let s : ConcState := {heap := {raw := {}}, threads := .empty, nextAddr := 1}
  let t : ThreadState := {tid := 0, funcId := 0, expr := base.body}
  let t := t.wrote (.singleton (1,0) 4)
  let m : MemMsg := ⟨2,0,[0],by decide,5,by decide,.singleton (3,0) 6,true,1,1⟩
  let (s,t) ← Conc.observe s t 0 .relaxed m [1] [.ptr 3 0]
  let (_,u) := Conc.barrier s t (.mem .acquire .system)
  let (s,_,_) ← Conc.spawn (program [base]) s t 0 [] 2
  let child ← s.threads.find? 1
  let (_,v) := Conc.barrier s child (.mem .acquire .system)
  return ((t.effView 1).get (3,0), (t.effView 2).get (3,0), u.curView.get (3,0),
    v.curView.get (3,0), v.curView.get (1,0), v.storeView.get (1,0))

theorem pendingReadStaysLocal : pendingRead = some (6,0,6,0,4,0) := by decide +kernel

theorem scReadPreservesFenceView (s : ConcState) (t : ThreadState) (r : Nat) (m : MemMsg)
    (ds : List VReg) (vs : List RawVal) (q : ConcState) (u : ThreadState)
    (obs : Conc.observe s t r .seqCst m ds vs = some (q,u)) :
    q.heap.scFenceView = s.heap.scFenceView := by
  obtain ⟨_,_,eq⟩ := option_bind_some obs
  cases eq
  rfl

end LambekSpec.ConcMachineTests
