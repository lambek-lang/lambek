import LambekSpec.Passes.OptPipeline

namespace LambekSpec.Passes.AlgOptTests
open Verify AlgOpt

private def word : V := .bits (.int .u64)

def valid (p : Prog) := match verifyProg p with
  | .ok () => true
  | _ => false

def changed (p q : Prog) :=
  ((p.funcs.zip q.funcs).filter fun z => decide (z.1.body ≠ z.2.body)).length

private def ret (vs : List Nat) := Expr.ret vs [] {}
private def base : Func := {
  id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
  body := ret [], numVals := 0, numCaps := 1, numPacks := 0 }

private def program (fs : List Func) : Prog :=
  {funcs := fs, main := 0, schema := [], packs := [], sigs := [], externs := [], statics := []}

private def scalar (n m : Nat) (e : Expr) (out := 1) : Func :=
  {base with
    paramVals := (List.range n).map (fun i => (i,word)), retVals := List.replicate out word,
    body := e,numVals := m}

private def check (f : Func) (pred : Expr → Bool) : Bool :=
  let p := program [f]
  let q := algOptProg p
  valid p && valid q && (q.lookupFunc? 0).any fun d => decide (d.body ≠ f.body) && pred d.body

private def lit := literal .u64
private def unary (op : UnOp) (a d : Nat) := Instr.pure (.unop op) [a] d

def gvnScalar := check (scalar 2 4 (prepend [alu .add 0 1 2,alu .add 1 0 3] (ret [2,3])) 2)
  (fun e => decide (e = .step (alu .add 0 1 2) (ret [2,2])))

def gvnVector :=
  let sh : SimdShape := ⟨.v128,.u32⟩
  let v : V := .bits (.vec sh)
  let op := PureOp.simd (.bin .add sh) []
  check {base with paramVals := [(0,v),(1,v)],retVals := [v,v],numVals := 4
                   body := prepend [.pure op [0,1] 2,.pure op [1,0] 3] (ret [2,3])}
    (fun e => decide (e = .step (.pure op [0,1] 2) (ret [2,2])))

def vectorFold :=
  let sh : SimdShape := ⟨.v128,.u64⟩
  check (scalar 0 3 (prepend [lit 42 0,.pure (.simd (.splat sh) []) [0] 1,
    .pure (.simd (.extract sh 1) []) [1] 2] (ret [2])))
    (fun e => decide (e = .step (lit 42 0) (ret [0])))

def wire (is : List Instr) :=
  check (scalar 1 (1+is.length) (prepend is (ret [is.length]))) (fun e => decide (e = ret [0]))

def scalarIdentities := wire [lit 0 1,alu .add 0 1 2,lit 1 3,alu .mul 3 2 4,
  lit (mask 64) 5,alu .and 4 5 6,unary (.bnot .u64) 6 7,unary (.bnot .u64) 7 8,
  .pure (.select .u64) [1,5,8] 9,unary (.trunc .u64) 9 10,.pure .toWord [10] 11]

def collapse (is : List Instr) (v : Nat) :=
  check (scalar 1 (1+is.length) (prepend is (ret [is.length])))
    (fun e => decide (e = .step (lit v 1) (ret [1])))

def booleanIdentities := collapse [lit 0 1,alu .mul 0 1 2] 0 &&
  collapse [alu .eq 0 0 1] 1 && collapse [lit 0 1,alu .lt 0 1 2] 0 &&
  wire [alu .and 0 0 1,alu .or 1 0 2]

def shiftMul := check (scalar 1 3 (prepend [lit 8 1,alu .mul 0 1 2] (ret [2])))
  fun e => decide (e = prepend [lit 3 1,alu .shl 0 1 2] (ret [2]))

def redundant := check (scalar 1 5 (prepend [lit 15 1,alu .and 0 1 2,
    lit 255 3,alu .and 2 3 4] (ret [4])))
  fun e => decide (e = prepend [lit 15 1,alu .and 0 1 2] (ret [2]))

def disjoint := collapse [lit 255 1,alu .and 0 1 2,lit 256 3,alu .and 0 3 4,alu .and 2 4 5] 0

def paths := check (scalar 2 4 (.branch (.brSwitch 0 1) [
    .branch (.brSwitch 0 1) [ret [1],ret [0]],
    .branch (.brNz 0 2) [ret [0],.branch (.brNz 0 3) [ret [0],ret [1]]]])) fun
  | .branch _ [.ret [1] ..,.branch _ [.ret [0] ..,.ret [1] ..]] => true
  | _ => false

def invariant := check {scalar 1 3 (.loop [] [0] {} [] [(1,.stackTop 0 0)] {}
    (prepend [lit 17 1,alu .add 0 1 2] (ret [2]))) with numCaps := 2} fun
  | .step (.pure (.const ..) ..) (.step (.pure (.alu .add) ..) (.loop ..)) => true
  | _ => false

def adler :=
  let sh : SimdShape := ⟨.v256,.u8⟩
  let vec : V := .bits (.vec sh)
  let yes := prepend [literal .u8 1 6,.pure (.simd (.splat sh) [2]) [6] 7,
    .pure (.simd (.bin .add sh) [2]) [3,7] 8] (.contLoop [5,8] [2,3] {pos := [(2,.var 3)]})
  let f := {base with
    id := 1, quant := {forallPos := [0,1]},
    paramVals := [(0,.len 1 (.var 0) (.var 1)),(1,vec)], retVals := [vec],
    paramCaps := [(0,.feat .avx2)],retCaps := [.feat .avx2],numVals := 9,numCaps := 4,
    body := .loop [0,1] [0,1] {pos := [(2,.var 0)]} [(2,.len 1 (.var 2) (.var 1)),(3,vec)]
      [(2,.feat .avx2),(3,.stackTop 0 0)] {pos := [2]} <|
      .branch (.brTakeBytes 2 32 3 4 5) [yes,.ret [3] [2] {}]}
  let p := program [base,f]
  let q := algOptProg p
  valid p && valid q && (q.lookupFunc? 1).any fun d => match d.body with
  | .step (.pure (.const ..) ..) (.step (.pure (.simd (.splat _) [0]) ..)
      (.loop _ _ _ _ _ _ (.branch (.brTakeBytes ..) [.step (.pure (.simd (.bin ..) [2]) ..) (.contLoop ..),.ret ..]))) => true
  | _ => false

def run (p : Prog) (args : List UInt64) (fuel := 32) : Option (List RawVal) := do
  let ts ← collectProgTypes p
  let s ← initConcState p (args.map RawVal.word)
  let .halted vs := (runSteps p ts zeroMmio noExtern 1024 s (List.replicate fuel {})).status | none
  return vs

private def narrowArithmetic : Prog :=
  let f := {base with
    numVals := 5, retVals := [.bits (.int .u32), .bits (.int .u32)]
    body := .step (.pure (.const .u8 248) [] 0) <|
      .step (.pure (.unop (.sext .u8)) [0] 1) <|
      .step (.pure (.const .u16 2) [] 2) <|
      .step (.pure .toWord [2] 3) <|
      .step (.pure (.alu .add) [1,3] 4) (ret [1,4])}
  {program [f] with wordWidth := .w32}

#guard valid narrowArithmetic && (let q := fullOptProg narrowArithmetic
  valid q && q.wordWidth == .w32 && run q [] == some [.word 0xfffffff8,.word 0xfffffffa])

def samples : List UInt64 := [0,1,7,8,9,0xffffffffffffffff,0xfffffffffffffff9,
  0xfffffffffffffff8,0xfffffffffffffff7,0x8000000000000000]

private def syncWorker := {base with
  id := 1,paramCaps := [(0,.effect .sync)],retCaps := [.effect .sync],numCaps := 2
  body := .step (.effect (.cpuRelax 0)) (.ret [] [0] {})}

def pairDiv (sign : Bool) :=
  let f := scalar 2 5 (.branch (.brNz 1 2) [prepend [
    .pure (.divNz false sign) [0,2] 3,.pure (.divNz true sign) [0,2] 4]
    (ret [3,4]),ret [0,0]]) 2
  let p := program [f,syncWorker]
  let q := algOptProg p
  valid p && valid q && ((q.lookupFunc? 0).any fun d => match d.body with
    | .branch _ [.step (.pure (.divNz false _) ..) (.step (.pure .toWord ..)
        (.step (.pure (.alu .mul) ..) (.step (.pure (.alu .sub) ..) _))),_] => true
    | _ => false) &&
  samples.all fun x => [3,0xffffffffffffffff,0xfffffffffffffff9].all fun y =>
    decide (run q [x,y] = some [.word (evalDivNz .w64 false sign x y),.word (evalDivNz .w64 true sign x y)])

def widthExtern :=
  let narrow : V := .bits (.int .u8)
  let f := {base with
    paramVals := [(0,narrow)],retVals := [narrow],numVals := 4,
    body := .call (.extern 0) [0] [] [1] [] {} {} <|
      prepend [literal .u8 0 2,alu .add 1 2 3] (ret [3])}
  let p := {program [f] with hasExtern := true,externs := [{id := 0,sig := signature f}]}
  let q := algOptProg p
  valid p && valid q && (q.lookupFunc? 0).any fun d =>
    decide (d.body = .call (.extern 0) [0] [] [1] [] {} {} (ret [1]))

def tamper :=
  let f := scalar 1 3 (prepend [lit 0 1,alu .add 0 1 2] (ret [2]))
  let g := {f with id := 1}
  let p := program [f,g]
  let d := program [{f with numVals := 2,body := .step (lit 99 1) (ret [1])},
    {g with numVals := 1,body := ret [0]}]
  let q := (AlgOpt.Replay.validateDraft d p).val
  valid p && valid d && valid q && decide (q.lookupFunc? 0 = some f) &&
    (q.lookupFunc? 1).any fun fn => decide (fn.body = ret [0])

private def powerFunc (d : Nat) (sign rem : Bool) :=
  scalar 1 4 (.step (lit d 1) (.branch (.brNz 1 2) [
    .step (.pure (.divNz rem sign) [0,2] 3) (ret [3]),ret [0]]))

def pruneNz :=
  let f := scalar 1 3 (.step (lit 64 1) (.branch (.brNz 1 2) [ret [0],ret [1]]))
  check f (fun e => decide (e = ret [0])) &&
    decide (run (algOptProg (program [f])) [42] = some [.word 42])

def peeledNz :=
  let loop := Expr.loop [0] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
    .step (lit 1 3) <| .step (alu .sub 2 3 4) <|
    .branch (.brNz 4 5) [.contLoop [4] [1] {},ret [4]]
  let f := {scalar 0 6 (.step (lit 3 0) (.branch (.brNz 0 1) [loop,ret [0]])) with numCaps := 2}
  check f (fun
    | .step _ (.step _ (.loop _ _ _ _ _ _ (.step _ (.branch (.brNz ..) [.contLoop ..,.ret ..])))) => true
    | _ => false) && decide (run (algOptProg (program [f])) [] = some [.word 0])

def keepNz :=
  let f := powerFunc 7 false false
  let p := program [f]
  let q := algOptProg p
  valid p && valid q && decide ((draft p).lookupFunc? 0 = some f) &&
    decide (q.lookupFunc? 0 = some f) && decide (run q [42] = some [.word 6])

private def hasDiv : Expr → Bool
  | .step (.pure (.divNz ..) ..) _ => true
  | .step _ e => hasDiv e
  | _ => false

def powers (sign rem : Bool) :=
  [1,2,8,2^(if sign then 62 else 63)].all fun d =>
    let f := powerFunc d sign rem
    let p := program [f]
    let q := algOptProg p
    valid p && valid q && ((q.lookupFunc? 0).any fun g => match g.body with
      | .step _ (.branch _ [yes,_]) => !hasDiv yes
      | _ => false) &&
      samples.all fun x =>
        decide (run q [x] = some [.word (evalDivNz .w64 rem sign x (UInt64.ofNat d))])

def nonnegative :=
  let f := scalar 1 6 (prepend [lit (mask 63) 1,alu .and 0 1 2,lit 8 3]
    (.branch (.brNz 3 4) [.step (.pure (.divNz false true) [2,4] 5) (ret [5]),ret [0]]))
  check f fun
    | .step _ (.step _ (.step _ (.branch _
        [.step _ (.step (.pure (.alu .shr) ..) (.ret ..)),_]))) => true
    | _ => false


private def countMask (u : UnOp) :=
  check (scalar 1 4 (prepend [unary u 0 1,lit 127 2,alu .and 1 2 3] (ret [3])))
    fun e => decide (e = .step (unary u 0 1) (ret [1]))

def counts := countMask (.clz .u64) && countMask (.ctz .u64) && countMask (.popcnt .u64)

def signExtend :=
  let is := [literal .u8 128 1,alu .or 0 1 2,unary (.sext .u8) 2 3]
  let f := {base with
    paramVals := [(0,.bits (.int .u8))],retVals := [word],numVals := 6,
    body := prepend (is ++ [lit (2^63) 4,alu .or 3 4 5]) (ret [5])}
  check f fun e => decide (e = prepend is (ret [3]))

def maskOps :=
  collapse [lit 8 1,alu .shl 0 1 2,lit 255 3,alu .and 2 3 4] 0 &&
  collapse [lit 8 1,alu .shr 0 1 2,lit (2^63) 3,alu .and 2 3 4] 0 &&
  collapse [lit 7 1,alu .and 0 1 2,unary (.bnot .u64) 2 3,lit 7 4,alu .or 3 4 5] (mask 64) &&
  collapse [unary (.trunc .u8) 0 1,.pure .toWord [1] 2,lit 256 3,alu .and 2 3 4] 0 &&
  collapse [lit 0 1,alu .le 1 0 2] 1

def meet :=
  let is := [lit 15 1,alu .and 0 1 2,lit 31 3,alu .and 0 3 4,
    Instr.pure (.select .u64) [0,2,4] 5,lit 32 6,alu .and 5 6 7]
  collapse is 0

def cleanCall :=
  let f := {scalar 1 2 (Expr.call (.direct 1) [0] [] [1] [] {} {} (ret [1])) with id := 0}
  let g := {scalar 1 2 (Expr.step (alu .sub 0 0 1) (ret [1])) with id := 1}
  let p := program [f,g]
  let q := algOptProg p
  valid p && valid q && (q.lookupFunc? 1).any fun d => decide (d.body = .step (lit 0 1) (ret [1]))


private def simdOp (op : SimdOp) (args : List Nat) (d : Nat) := Instr.pure (.simd op []) args d

def vectorChain :=
  let bytes : SimdShape := ⟨.v128,.u8⟩
  let longs : SimdShape := ⟨.v128,.u64⟩
  let steps := [literal .u8 7 0,lit 1 1,simdOp (.splat bytes) [0] 2,
    simdOp (.bin .add bytes) [2,2] 3,simdOp (.shift .shl bytes) [3,1] 4,
    simdOp (.insert bytes 1) [4,0] 5,simdOp (.permute .v128) [5,2] 6,
    simdOp (.alignr .v128 3) [6,4] 7,simdOp (.select .v128) [2,5,7] 8,
    simdOp (.bitmask bytes) [8] 9,simdOp (.widen .v128 .u8 true true) [8] 10,
    simdOp (.narrow .v128 .u16 (some true)) [10,10] 11,simdOp (.dot4 .v128 true) [2,11] 12,
    simdOp (.bitcast ⟨.v128,.u32⟩ longs) [12] 13,simdOp (.hsum longs) [13] 14,
    alu .add 9 14 15]
  let f := scalar 0 16 (prepend steps (ret [15]))
  let p := program [f]
  check f fun e => match e with
  | .step (.pure (.const .u64 v) [] _) (.ret ..) => decide (run p [] = some [.word v])
  | _ => false

def dependencies :=
  let f := scalar 1 5 (prepend [lit 0 1,alu .mul 0 1 2,alu .xor 0 0 3,alu .add 2 1 4] (ret [4]))
  let p := program [f,syncWorker]
  let q := algOptProg p
  let want := prepend [lit 0 1,alu .mul 0 1 2,alu .xor 0 0 3] (ret [2])
  valid p && valid q && p.usesAtomics && (q.lookupFunc? 0).any fun d => decide (d.body = want)

def lengthFacts :=
  let f := {base with
    quant := {forallPos := [0,1]}, paramVals := [(0,.len 1 (.var 0) (.var 1)),(1,word)],
    retVals := [word],numVals := 8,
    body := .branch (.brUnconsLen 0 2 2 3 4)
      [.branch (.brNz 0 5) [ret [1],ret [1]],
       .branch (.brNz 4 6) [ret [1],.branch (.brNz 4 7) [ret [1],ret [1]]]]}
  check f fun
    | .branch _ [.ret ..,.branch _ [.ret ..,.ret ..]] => true
    | _ => false

def scalarMatrix :=
  [AluOp.shl,.shr,.sar,.rol,.ror].all (fun op => wire [lit 128 1,alu op 0 1 2]) &&
  [AluOp.eq,.le,.sle].all (fun op => collapse [alu op 0 0 1] 1) &&
  [AluOp.lt,.slt,.sub,.xor].all (fun op => collapse [alu op 0 0 1] 0) &&
  [AluOp.add,.xor,.or,.sub].all (fun op => wire [lit 0 1,alu op 0 1 2]) &&
  collapse [lit (mask 64) 1,alu .le 0 1 2] 1 &&
  collapse [lit (mask 64) 1,alu .or 0 1 2] (mask 64) &&
  wire [lit 9 1,.pure (.select .u64) [1,0,1] 2] && wire [.pure (.select .u64) [0,0,0] 1]


private def arithmeticBits (n : Nat) :=
  let rem : KnownBits := ⟨3,0⟩
  let one := KnownBits.exactWord 1
  let four := KnownBits.exactWord 4
  let minus := rem.binary one n .sub
  let plus := rem.binary one n .add
  (minus.ones &&& 3) == 3 && (plus.ones &&& 3) == 1 && (plus.zeros &&& 3) == 2 &&
    ((rem.binary four n .sub).zeros &&& 3) == 3 &&
    ((rem.binary four n .add).zeros &&& 3) == 3 &&
    ((KnownBits.exactWord (UInt64.ofNat (mask n))).binary one n .add).value.map UInt64.toNat == some 0

private def ring (ww : WordWidth) (o : AluOp) (n : Nat) (p : AluOp) (k : Nat)
    (out : AluOp) (u : Nat) :=
  let w := ww.intWidth
  let t : V := .bits (.int w)
  let f := {base with
    paramVals := [(0,t)],retVals := [t],numVals := 5,
    body := prepend [literal w n 1,alu o 0 1 2,literal w k 3,alu p 2 3 4] (ret [4])}
  let src := {program [f] with wordWidth := ww}
  let dst := algOptProg src
  let want := if u == 0 then ret [0] else prepend [literal w u 1,alu out 0 1 2] (ret [2])
  valid src && valid dst && (dst.lookupFunc? 0).any (fun g => decide (g.body = want)) &&
    [0,1,UInt64.ofNat (mask w.bitWidth)].all fun v => run src [v] == run dst [v]

private def ringCases (ww : WordWidth) :=
  ring ww .sub 1 .sub 1 .sub 2 && ring ww .add 3 .sub 1 .add 2 &&
  ring ww .add 2 .add 1 .add 3 && ring ww .sub 3 .add 1 .sub 2 &&
  ring ww .add 3 .sub 3 .add 0 && ring ww .add (mask ww.bitWidth) .add 2 .add 1

private def sinkExit :=
  let f := scalar 2 4 (prepend [lit 1 2,alu .add 1 2 3]
    (.branch (.brSwitch 0 1) [ret [1],ret [3]]))
  check f (fun e => decide (e = .branch (.brSwitch 0 1)
    [ret [1],prepend [lit 1 2,alu .add 1 2 3] (ret [3])]))

private def stepFour (start : Nat) :=
  {base with
   retVals := [word],numVals := 8,numCaps := 2
   body := .step (lit start 0) <| .loop [0] [0] {} [(1,word)] [(1,.stackTop 0 0)] {} <|
    prepend [lit 1 2,alu .sub 1 2 3] <| .branch (.brNz 3 4) [
      prepend [lit 4 5,alu .sub 1 5 6] <| .branch (.brNz 6 7) [.contLoop [6] [1] {},ret [6]],
      ret [1]]}

private def alignedLoop :=
  let f := stepFour 64
  let bad := program [stepFour 65]
  let q := algOptProg (program [f])
  -- At 65 the intermediate exit is reachable. Keep the same entry
  -- literal on both sides when challenging the loop cut.
  let forged := {q with funcs := q.funcs.map fun g => match g.body with
    | .step _ e => {g with body := .step (lit 65 0) e}
    | _ => g}
  check f (fun
    | .step _ (.step (.pure (.const _ 4) [] _) (.loop _ _ _ _ _ _
        (.step (.pure (.alu .sub) ..) (.branch (.brNz ..) [.contLoop ..,.ret ..])))) => true
    | _ => false) &&
    run q [] 200 == some [.word 0] &&
    valid forged && run bad [] 200 == some [.word 1] &&
    decide ((AlgOpt.Replay.validateDraft forged bad).val.funcs = bad.funcs)

-- The second backedge can preserve evenness or destroy it. The
-- later subtraction must not be justified by the first edge alone.
private def twoBacks (stride : Nat) :=
  let arm (step d : Nat) := prepend [lit step d,alu .sub 2 d (d+1)]
    (.branch (.brNz (d+1) (d+2)) [.contLoop [d+1] [1] {},ret [d+1]])
  let f := {scalar 1 12 (.step (lit 64 1) <|
    .loop [1] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
    prepend [lit 1 3,alu .sub 2 3 4] <| .branch (.brNz 4 5) [
      .branch (.brSwitch 0 1) [arm 4 6,arm stride 9],ret [2]]) with numCaps := 2}
  let p := program [f]
  let q := algOptProg p
  let rec switchFirst : Expr → Bool
    | .step _ e | .loop _ _ _ _ _ _ e => switchFirst e
    | .branch (.brSwitch ..) _ => true
    | _ => false
  valid p && valid q && (q.lookupFunc? 0).any (fun g => switchFirst g.body == (stride == 2)) &&
    [0,1].all fun n => run p [n] 800 == run q [n] 800

-- A value can be numerically zero while retaining a dependency view.
private def dirtyOffset :=
  let f := scalar 2 7 (prepend [lit 0 2,alu .and 1 2 3,lit 1 4,alu .add 0 4 5,alu .sub 5 3 6] (ret [6]))
  let p := program [f,syncWorker]
  valid p && decide ((draft p).lookupFunc? 0 = some f) && decide ((algOptProg p).lookupFunc? 0 = some f)

#guard twoBacks 2 && twoBacks 1
#guard dirtyOffset
#guard arithmeticBits 32 && arithmeticBits 64
#guard ringCases .w32
#guard ringCases .w64
#guard sinkExit
#guard alignedLoop
#guard peeledNz && pruneNz && keepNz && dependencies && nonnegative && invariant && adler

def regressions : List (String × Bool) :=
  [("carry and borrow",arithmeticBits 32 && arithmeticBits 64),
    ("modular translations",ringCases .w32 && ringCases .w64),("dirty offset",dirtyOffset),
    ("aligned countdown",alignedLoop),("two backedges",twoBacks 2 && twoBacks 1),
    ("single-arm sinking",sinkExit),("scalar GVN",gvnScalar),("vector GVN",gvnVector),("SIMD constants",vectorFold),
    ("SIMD chain",vectorChain),
    ("identities",scalarIdentities),("booleans",booleanIdentities),("shift multiply",shiftMul),
    ("unsigned quotient",powers false false),("unsigned remainder",powers false true),
    ("signed quotient",powers true false),("signed remainder",powers true true),
    ("nonnegative",nonnegative),("counts",counts),("sign extension",signExtend),
    ("mask ops",maskOps),("meet",meet),("clean call",cleanCall),("mask",redundant),
    ("disjoint",disjoint),("paths",paths),("loop",invariant),("dependencies",dependencies),
    ("unused nonzero witness",pruneNz),("live nonzero witness",keepNz),
    ("peeled nonzero guard",peeledNz),
    ("length facts",lengthFacts),("scalar matrix",scalarMatrix),
    ("AVX2",adler),("unsigned pair",pairDiv false),("signed pair",pairDiv true),
    ("extern widths",widthExtern),("tamper",tamper)]

end LambekSpec.Passes.AlgOptTests
