import LambekBackend.EmitWasm
import LambekSpec.VerifyTests

namespace LambekBackend.EmitWasmTests
open LambekSpec

private def emits (p : Prog) : Bool :=
  (emitWasm p).toOption.any fun bs =>
    (bs.take 8).map UInt8.toNat == [0x00,0x61,0x73,0x6d,0x01,0x00,0x00,0x00] && bs.length > 8

#guard emits VerifyTests.vectorDispatch

-- A two-result tail cycle. The caller observes both the final counter
-- and the accumulator, so merely skipping the recursive edge cannot pass.
def countdown (indirect : Bool) : Prog :=
  let word := (ValTy.bits (P := PoolRef) (.int .u64))
  let edge := if indirect then
      Expr.step (.mem (.mkFnPtr 6 41 9)) (.tailCall (.indirect 6) [4,5] [] {} {})
    else Expr.tailCall (.direct 41) [4,5] [] {} {}
  let worker : Func := {
    id := 41, paramVals := [(0,word),(1,word)], paramCaps := [], retVals := [word,word]
    retCaps := [], numVals := if indirect then 7 else 6, numCaps := 1, numPacks := 0
    body := .step (.pure (.const .u64 1) [] 2) <| .branch (.brNz 0 3) [
      .step (.pure (.alu .sub) [0,2] 4) <| .step (.pure (.alu .add) [1,2] 5) edge,
      .ret [0,1] [] {}] }
  let main : Func := {
    id := 7, paramVals := [], paramCaps := [(0,.effect .io)], retVals := [word]
    retCaps := [.effect .io], numVals := 4, numCaps := 2, numPacks := 0
    body := .step (.pure (.const .u64 1000000) [] 0) <|
      .step (.pure (.const .u64 0) [] 1) <|
      .call (.direct 41) [0,1] [] [2,3] [] {} {} <|
      .step (.effect (.ioEmit 3 0)) (.ret [2] [0] {}) }
  { schema := [], packs := [], sigs := [(9,Verify.signature worker)], externs := []
    statics := [], funcs := [main,worker], main := 7, hasRec := true }

#guard emits (countdown false)
#guard emits (countdown true)

-- A static reference to the second of two closures. The indirect tail
-- call must supply self, but no runtime argument for its isOne witness.
def staticClosure : Prog :=
  let word := (ValTy.bits (P := PoolRef) (.int .u64))
  let lo := PosExpr.var 0
  let hi := PosExpr.var 1
  let sig : FuncSig := {
    quant := { forallNoms := ⟨[],[0],[],[],[],[]⟩ }
    paramVals := [], paramCaps := [.poolCap (.var 0) .imm (.ro true)]
    retVals := [word], retCaps := [] }
  let code : Func := {
    id := 53, quant := {sig.quant with forallPos := [0,1]}
    paramVals := [(0,.ptr (.data 2) (.pool (.var 0)) lo hi),(1,.isOne 16 lo hi)]
    paramCaps := [(0,.poolCap (.var 0) .imm (.ro true))]
    retVals := [word], retCaps := [], numVals := 5, numCaps := 2, numPacks := 0
    body := .step (.mem (.ptrField 2 3 2 0 1 0 1)) <|
      .step (.mem (.load 2 3 0 [] none [4])) <|
      .step (.ghost (.dropImm 0)) (.ret [4] [] {}) }
  let invoke := Expr.step (.ghost (.staticCap 1)) <|
    .step (.mem (.oneLen 6 3)) <| .step (.mem (.ptrSplit 7 8 8 0 6 4)) <|
    .step (.mem (.load 7 3 1 [] none [9] (some (0,none)))) <|
    .step (.mem (.openPack 1 [] 0 {pos := [3,4]} [9] none [10] [11] [])) <|
    .step (.mem (.mkClosure 12 0 0 10 11 1)) <|
    .tailCall (.closure 12) [] [1] {pools := [(0,.static)]} {}
  let main : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [word], retCaps := []
    numVals := 13, numCaps := 2, numPacks := 1
    body := .step (.mem (.staticPtr 0 1 0 1 7)) <|
      .branch (.brUnconsLen 1 2 2 3 4) [.step (.pure .toWord [1] 5) (.ret [5] [] {}),invoke] }
  let layout : ContainerLayout := {
    byteSize := 16, align := 8, disc := .unit
    arms := [⟨[⟨0,.pack 0 [] [.word false]⟩,⟨8,.bits (.int .u64)⟩],[]⟩] }
  let pointer : PackArm := {
    existsQuant := {pos := [0,1]}, valTypes := [.ptr (.data 2) (.pool .static) lo hi]
    zeroValWits := [.isOne 16 lo hi] }
  { schema := [(2,layout)], externs := [], funcs := [main,code], main := 0
    sigs := [(0,sig),(1,Verify.signature code)]
    packs := [(0,{disc := .unit, slotCount := 1, arms := [{valTypes := [.fnPtr 1]}]}),
              (1,{disc := .unit, slotCount := 1, arms := [pointer]})]
    statics := [⟨7,8,.pack 1 [] [.ptr],List.replicate 8 0,[.staticPtr 0 8 16]⟩,
                ⟨8,16,.data 2,List.replicate 24 0 ++ encodeBytesNat 8 42,
                  [.fnPtr 16 53,.fnPtr 0 53]⟩] }

#guard emits staticClosure

-- MIN / -1 wraps, MIN % -1 is zero. A high word must take the default
-- edge, and an elided singleton switch must preserve the outer join depth.
def signedBoundary : Prog :=
  let word := (ValTy.bits (P := PoolRef) (.int .u64))
  let failure := Expr.jmp 7 [1] [0,1] {}
  let success := Expr.branch (.brSwitch 0 0) [.jmp 7 [5] [0,1] {}]
  let divide := Expr.step (.pure (.divNz false true) [0,3] 4) <|
    .step (.pure (.divNz true true) [0,3] 5) <|
    .step (.effect (.ioEmit 4 0)) (.branch (.brSwitch 0 1) [failure,success])
  let main : Func := {
    id := 0, paramVals := [], paramCaps := [(0,.effect .io)], retVals := [word]
    retCaps := [.effect .io], numVals := 6, numCaps := 4, numPacks := 0
    body := .step (.pure (.const .u64 0x8000000000000000) [] 0) <|
      .step (.pure (.const .u64 0xffffffffffffffff) [] 1) <|
      .jp 7 [(2,word)] [(2,.effect .io),(3,.stackTop 0 0)] {} (.ret [2] [2] {})
        (.branch (.brNz 1 3) [divide,failure]) }
  { schema := [], packs := [], sigs := [], externs := [], statics := [], funcs := [main], main := 0 }

#guard emits signedBoundary

-- Certified dead-arm erasure eliminates the branch in Wasm bytecode and
-- fails closed when a site path or function ID does not match.
#guard match emitWasm signedBoundary, emitWasm signedBoundary [(0, [0, 0, 1], 0)] with
  | .ok full, .ok erased => erased.length < full.length
  | _, _ => false

#guard match emitWasm signedBoundary [(0, [0, 0, 1], 2)] with
  | .error _ => true
  | .ok _ => false

#guard match emitWasm signedBoundary [(999, [], 0)] with
  | .error _ => true
  | .ok _ => false

-- Each allocation site binds six values and two capabilities. Keep the
-- success and failure arms observable even with the optimization pipeline.
private def cell (i r c bytes align tau : Nat) (ok fail : Expr) : Expr :=
  .step (.pure (.const .u64 bytes.toUInt64) [] r) <|
  .step (.pure (.const .u64 align.toUInt64) [] (r+1)) <|
  .branch (.brNz r (r+2)) [
    .branch (.brAllocCell (r+2) (r+1) 1 i (2*i) (2*i+1) (r+3) (r+4) (r+5) c (c+1))
      [ok,fail], .trap tau]

private def heapTest (vs cs : Nat) (body : Expr) : Prog :=
  let main : Func := {
    id := 0, paramVals := [], paramCaps := [(0,.effect .tau)], retVals := []
    retCaps := [.effect .tau], numVals := vs, numCaps := cs, numPacks := 0, body }
  { schema := [], packs := [], sigs := [], externs := [], statics := []
    funcs := [main], main := 0, hasTau := true }

private def request (i bytes : Nat) (rest : Expr) :=
  cell i (5+6*i) (4+2*i) bytes 16 2 rest (.trap 2)

private def release (i : Nat) (rest : Expr) : Expr :=
  .step (.mem (.freeCell (9+6*i) (5+2*i) (4+2*i))) rest

private def repeatHeap (n sites : Nat) (step : Expr → Expr) : Prog :=
  let word : Verify.V := .bits (.int .u64)
  heapTest (5+6*sites) (4+2*sites) <|
    .step (.pure (.const .u64 n.toUInt64) [] 0) <|
    .step (.pure (.const .u64 1) [] 1) <|
    .loop [0] [0,1] {} [(2,word)] [(2,.effect .tau),(3,.stackTop 0 0)] {} <|
    .branch (.brNz 2 3) [
      .step (.pure (.alu .sub) [2,1] 4) (step (.contLoop [4] [2,3] {})),
      .ret [] [2] {}]

def reuse := repeatHeap 100000 1 fun done => request 0 32768 (release 0 done)

-- Allocate the replacement before releasing its predecessor, as in reserve.
def growth : Prog :=
  let mib := 1024*1024
  let sizes := (List.range 19).map (fun i => mib * 5^i / 4^i) ++ [64*mib]
  repeatHeap 10 sizes.length fun done =>
    sizes.zipIdx.foldr (fun (n,i) rest =>
      request i n (if i == 0 then rest else release (i-1) rest))
      (release (sizes.length-1) done)

-- Pin the top with a fourth cell. Only a three-way merge fits 2.5 MiB,
-- then the split tail must fit 0.5 MiB. The last request is larger than
-- all four old cells together and requires retracting hp under the cap.
def mergeSplit := repeatHeap 10 7 fun done =>
  let mib := 1024*1024
  request 0 mib <| request 1 mib <| request 2 mib <| request 3 mib <|
  release 0 <| release 2 <| release 1 <|
  request 4 (5*mib/2) <| request 5 (mib/2) <|
  release 4 <| release 5 <| release 3 <|
  request 6 (4*mib+1024) (release 6 done)

def alignedCell (align : Nat) : Prog :=
  heapTest 16 9 <| cell 0 0 2 4097 align 0
    (.branch (.brAligned 4 align 6) [
      .branch (.brUnconsLen 3 2 7 8 9) [.trap 0,
        .step (.mem (.oneLen 10 8)) <|
        .step (.mem (.ptrSplit 11 12 1 4 10 9)) <|
        .step (.ghost (.memSplit 2 4 5 10 9)) <|
        .step (.pure (.const .u8 173) [] 13) <|
        .step (.mem (.put 11 8 4 6 [] none [13] none)) <|
        .step (.mem (.take 11 8 6 7 [] none [14] none)) <|
        .step (.ghost (.joinMem 7 5 8)) <|
        .step (.mem (.freeCell 4 3 8)) <|
        .step (.pure (.alu .eq) [13,14] 15) <|
        .branch (.brSwitch 15 1) [.trap 0,.ret [] [0] {}]], .trap 0]) (.trap 0)

def failures : Prog :=
  let word : Verify.V := .bits (.int .u64)
  let nullFree : ExternDecl := {
    id := 0, name := "rt_free_cell"
    sig := { paramVals := [word,word], paramCaps := [.effect .tau]
             retVals := [], retCaps := [.effect .tau] } }
  -- Reject invalid inputs, need overflow, hp overflow and failed growth.
  -- A subsequent allocation still has nearly the full 2 MiB budget.
  let bad := [(64,0),(64,3),(64,2^32),(2^64-1,16),(2^32-16,16),(2^32-64,16),(8*1024*1024,16)]
  let r := 1+6*bad.length
  let c := 3+2*bad.length
  let last := cell bad.length r c (2*1024*1024-1024) 16 2
    (.step (.mem (.freeCell (r+4) (c+1) c)) (.ret [] [2] {})) (.trap 2)
  let body := bad.zipIdx.foldr (fun ((n,a),i) rest =>
    cell i (1+6*i) (3+2*i) n a 2 (.trap 2) rest) last
  let p := heapTest (r+6) (c+2) <|
    .step (.pure (.const .u64 0) [] 0) <| .call (.extern 0) [0,0] [0] [] [2] {} {} body
  { p with externs := [nullFree], hasExtern := true }

#guard emits reuse
#guard emits growth
#guard emits mergeSplit
#guard emits (alignedCell 65536)
#guard emits failures

end LambekBackend.EmitWasmTests
