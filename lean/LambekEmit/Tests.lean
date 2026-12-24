import LambekEmit.EmitLLVM
import LambekText.ParseLirt
import LambekSpec.RawMachine

namespace LambekEmit.Tests
open LambekSpec LambekSpec.Verify

private def word : V := .bits (.int .u64)

private def corpus : List (String × String) := [
  ("arena",include_str "../../examples/m1/arena.lirt"),
  ("array",include_str "../../examples/m1/array.lirt"),
  ("bitops_mulhi",include_str "../../examples/m1/bitops_mulhi.lirt"),
  ("box",include_str "../../examples/m1/box.lirt"),
  ("brand_scope",include_str "../../examples/m1/brand_scope.lirt"),
  ("fib",include_str "../../examples/m1/fib.lirt"),
  ("option_box",include_str "../../examples/m1/option_box.lirt"),
  ("ro_arena",include_str "../../examples/m1/ro_arena.lirt"),
  ("stack_align32",include_str "../../examples/m1/stack_align32.lirt"),
  ("vtable",include_str "../../examples/m1/vtable.lirt"),
  ("wbox",include_str "../../examples/m1/wbox.lirt"),
  ("wide_take_bytes",include_str "../../examples/m1/wide_take_bytes.lirt"),
  ("arc_poolro_4th",include_str "../../examples/m2/arc_poolro_4th.lirt"),
  ("epoch_rcu",include_str "../../examples/m2/epoch_rcu.lirt"),
  ("iriw_rel_acq",include_str "../../examples/m2/iriw_rel_acq.lirt"),
  ("iriw_seqcst",include_str "../../examples/m2/iriw_seqcst.lirt"),
  ("mp_dep_fence",include_str "../../examples/m2/mp_dep_fence.lirt"),
  ("mp_rel_acq",include_str "../../examples/m2/mp_rel_acq.lirt"),
  ("sb_relaxed",include_str "../../examples/m2/sb_relaxed.lirt"),
  ("sb_seqcst",include_str "../../examples/m2/sb_seqcst.lirt"),
  ("stack_borrow_spawn",include_str "../../examples/m2/stack_borrow_spawn.lirt"),
  ("epoch_rcu_hw",include_str "../../examples/m2_hw/epoch_rcu_hw.lirt"),
  ("mp_dep_hw",include_str "../../examples/m2_hw/mp_dep_hw.lirt"),
  ("sb_relaxed_hw",include_str "../../examples/m2_hw/sb_relaxed_hw.lirt"),
  ("sb_seqcst_hw",include_str "../../examples/m2_hw/sb_seqcst_hw.lirt")]

private def checkFixture (name src : String) : Bool := Id.run do
  let .ok p := LambekText.parseLirt src | return false
  for a in [TargetArch.x86_64,.aarch64,.aarch64Darwin] do
    let .ok ir := emitLLVM p a | return false
    unless ir.contains a.triple && ir.contains a.dataLayout && ir.contains entrySignature &&
        !ir.contains "inttoptr" && !ir.contains "getelementptr i8," &&
        ir.contains "!invariant.load" == (name == "vtable") do
      return false
    if ["array","arena","vtable"].contains name && !ir.contains "getelementptr inbounds i8," then
      return false
    if name == "vtable" then
      unless ir.contains "load ptr, ptr @static_9" && !ir.contains "ptrtoint" do return false
    if name == "mp_dep_fence" || name == "mp_dep_hw" then
      let loads := (ir.splitOn "\n").filter (·.contains "load atomic ptr")
      unless !loads.isEmpty && loads.all (·.contains " acquire,") do return false
    if name == "stack_borrow_spawn" && !ir.contains "@fn_1(ptr noalias nonnull %v0)" then return false
    if name == "arc_poolro_4th" && !ir.contains "@fn_1(ptr readonly nonnull %v0)" then return false
  return true

#guard corpus.length == 25 && corpus.all fun (name,src) => checkFixture name src

private def program (fs : List Func) : Prog :=
  {schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := fs, main := 0}

private def fnProgram (main : Func) (extra : PackTable := []) : Prog :=
  let callee : Func := {
    id := 1, paramVals := [(0,word)], paramCaps := [], retVals := [word], retCaps := []
    numVals := 1, numCaps := 1, numPacks := 0, body := .ret [0] [] {} }
  let pd : PackDecl := {disc := .unit, slotCount := 1, arms := [{valTypes := [.fnPtr 0]}]}
  {program [main,callee] with packs := (0,pd)::extra, sigs := [(0,signature callee)]}

-- A stored word whose only payload is a function pointer stays a pointer
-- through construction, the stack round trip and the indirect call.
private def storedFn : Prog :=
  let ops : List Instr := [
    .ghost (.castPosVal 11 8 6 false),
    .ghost (.castMem (.pack 0 [] [.word false]) 12 2 3 4 4 5),
    .mem (.mkFnPtr 13 1 0),
    .mem (.mkPack 0 [] 0 0 {} none [14] none [13] [] []),
    .mem (.put 12 11 5 6 [] none [14]),
    .mem (.take 12 11 6 7 [] none [15] (some (1,none))),
    .mem (.openPack 0 [] 1 {} [15] none [16] [] []),
    .ghost (.uncastMem 17 12 (some (7,8))),
    .mem (.popStack 17 2 3 8 9)]
  let done := ops.foldr Expr.step <| .call (.indirect 16) [0] [] [18] [] {} {} (.ret [18] [0] {})
  let fail := Expr.exit 0 0
  let one := Expr.branch (.brUnconsLen 7 3 8 9 10) [done,fail]
  let nonempty := Expr.branch (.brUnconsLen 4 2 5 6 7) [fail,one]
  fnProgram {
    id := 0, paramVals := [], paramCaps := [(0,.effect .exit)], retVals := [word]
    retCaps := [.effect .exit], numVals := 19, numCaps := 10, numPacks := 2
    body := .step (.pure (.const .u64 42) [] 0) <|
      .step (.mem (.pushStack 8 8 0 0 1 1 1 2 3 1 2 3 4)) <|
      .branch (.brDivLen 1 8 4) [nonempty,fail] }

#guard (emitLLVM storedFn .x86_64).toOption.any fun ir =>
  ir.contains "store ptr @fn_1, ptr %slot" && ir.contains "load ptr, ptr %slot" &&
  ir.contains "call fastcc i64 %" && !ir.contains "ptrtoint" && !ir.contains "inttoptr" &&
  !ir.contains "select i1"

-- A niche sum can overlay the same unit pack with an integer word.
-- Only this outer slot needs the closed-world code pointer lookup.
private def mixedFn : Prog :=
  let pd : PackDecl := {
    disc := .nicheZero 1, slotCount := 2
    arms := [{existsQuant := {packs := [0]}, valTypes := [.packSlot 0 [] 0 0]},
             {valTypes := [.bits (.int .u64),.nz]}] }
  let invoke := Expr.step (.mem (.openPack 0 [] 2 {} [4] none [7] [] [])) <|
    .step (.pure (.const .u64 42) [] 8) <|
    .call (.indirect 7) [8] [] [9] [] {} {} (.ret [9] [] {})
  fnProgram {
    id := 0, paramVals := [], paramCaps := [], retVals := [word], retCaps := []
    numVals := 10, numCaps := 1, numPacks := 3
    body := .step (.mem (.mkFnPtr 0 1 0)) <|
      .step (.mem (.mkPack 0 [] 0 0 {} none [1] none [0] [] [])) <|
      .step (.mem (.mkPack 1 [] 0 1 {packs := [(0,0)]} none [2,3] none [1] [] [])) <|
      .branch (.brOpenPack 1 [] 1 none [2,3] none
        [⟨{packs := [2]},[4],[],[]⟩,⟨{},[5,6],[],[]⟩]) [invoke,.ret [5] [] {}] } [(1,pd)]

#guard (emitLLVM mixedFn .x86_64).toOption.any fun ir =>
  ir.contains "ptrtoint ptr @fn_1" && ir.contains ", ptr @fn_1, ptr null" && !ir.contains "inttoptr"

-- A nullary tail edge followed by an edge that adds an argument. Both
-- edge kinds are legal LambekIR. Only the first qualifies for musttail.
def tails : Prog :=
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [word], retCaps := [],
    body := .tailCall (.direct 1) [] [] {} {}, numVals := 0, numCaps := 1, numPacks := 0}
  let g := {f with
    id := 1, numVals := 1, body :=
      .step (.pure (.const .u64 42) [] 0) (.tailCall (.direct 2) [0] [] {} {})}
  let h := {f with
    id := 2, paramVals := [(0,word)], numVals := 2, numCaps := 2, body :=
      .jp 0 [(1,word)] [(1,.stackTop 0 0)] {} (.ret [1] [] {}) (.jmp 0 [0] [0] {})}
  program [f,g,h]

#guard (emitLLVM tails .x86_64).toOption.any fun ir =>
  ir.contains "musttail call fastcc i64 @fn_1()" && ir.contains "= tail call fastcc i64 @fn_2(i64 42)"

-- Two independent recurrences, with both operand orders. Feeding the first
-- result to the second add or reusing its dot must disable contraction.
private def dotFeedback (signedB : Bool) (rhs : VReg) (next : List VReg) (extra := 2) : Prog :=
  let bytes : V := .bits (.vec ⟨.v128,.u8⟩)
  let sums : V := .bits (.vec ⟨.v128,.u32⟩)
  let dot := PureOp.simd (.dot4 .v128 signedB)
  let add := PureOp.simd (.bin .add ⟨.v128,.u32⟩)
  let f : Func := {
    id := 3, paramVals := [(0,bytes),(1,bytes),(2,sums),(3,sums)]
    paramCaps := [(0,.feat .vnni),(1,.feat .avx512)], retVals := [], retCaps := []
    numCaps := 3, numVals := 9, numPacks := 0
    body := .step (.pure dot [0,1] 4) <| .step (.pure add [2,4] 5) <|
      .step (.pure dot [1,0] 6) <| .step (.pure add [6,rhs] 7) <|
      .step (.pure add [extra,3] 8) <| .tailCall (.direct 3) ([0,1] ++ next) [0,1] {} {} }
  {program (tails.funcs ++ [f]) with hasRec := true}

#guard (emitLLVM (dotFeedback true 3 [5,7]) .x86_64).toOption.any fun ir =>
  ir.contains "vpdpbusd.128(<4 x i32> %v2" && ir.contains "vpdpbusd.128(<4 x i32> %v3"
#guard (emitLLVM (dotFeedback false 3 [5,7]) .aarch64).toOption.any fun ir =>
  ir.contains "udot.v4i32.v16i8(<4 x i32> %v2" && ir.contains "udot.v4i32.v16i8(<4 x i32> %v3"
#guard [(5,[7,3],2), (3,[5,7],4), (3,[5,7],5), (3,[7,5],2), (3,[5,3],2)].all fun (rhs,next,extra) =>
  (emitLLVM (dotFeedback false rhs next extra) .aarch64).toOption.any fun ir =>
    (ir.splitOn "udot.v4i32.v16i8(<4 x i32> zeroinitializer").length == 3

-- Exercise i128 lowering on escaping heap memory. An alloca would let LLVM
-- prove thread locality and fold away the very atomics being audited.
def pair : Prog :=
  let sh : SimdShape := ⟨.v128,.u64⟩
  let cl : ContainerLayout := ⟨16,16,.unit,[⟨[⟨0,.bits (.vec sh)⟩],[]⟩],0⟩
  let t : AtomicTy PoolRef := .pair128 0
  let fail := Expr.exit 0 2
  let ops : List Instr := [
    .ghost (.castPosVal 13 10 8 false),
    .ghost (.castMem (.data 0) 14 4 5 6 4 6),
    .pure (.simd (.splat sh)) [0] 15,
    .mem (.ptrField 16 17 0 0 0 14 13),
    .ghost (.splitFields 6 13 [7] []),
    .mem (.put 16 17 7 8 [] none [15]),
    .ghost (.joinFields 0 0 full [8] [] 13 9),
    .ghost (.promoteAtomic 14 13 9 none 10),
    .effect (.atomicStore t .release .system 14 13 [0,1] 10 0 none (some 1)),
    .effect (.atomicLoad t .acquire .system 14 13 10 0 none (some 1) [18,19] none),
    .effect (.atomicCas t false .acqRel .acquire .system 14 13 [18,19] [1,0] [20,21] 22
      10 0 none (some 1) none),
    .pure (.alu .add) [20,21] 23,
    .pure (.alu .add) [23,22] 24,
    .ghost (.demoteAtomic 14 13 10 none 11),
    .ghost (.dropMem 11 12),
    .ghost (.uncastMem 25 14 (some (12,13))),
    .mem (.freeCell 25 5 13)]
  let done := ops.foldr Expr.step (.ret [24] [0,1,2] {})
  let one := Expr.branch (.brUnconsLen 9 3 10 11 12) [done,fail]
  let nonempty := Expr.branch (.brUnconsLen 6 2 7 8 9) [fail,one]
  let len := Expr.branch (.brDivLen 3 16 6) [nonempty,fail]
  let alloc := Expr.branch (.brAllocCell 2 0 16 0 0 1 3 4 5 4 5) [len,fail]
  let cs : List C := [.effect .sync,.feat .cx16,.effect .exit]
  let f : Func := {
    id := 0, paramVals := [], paramCaps := cs.zipIdx.map Prod.swap,
    retVals := [word], retCaps := cs, numVals := 26, numCaps := 14, numPacks := 0,
    body := .step (.pure (.const .u64 16) [] 0) <|
      .step (.pure (.const .u64 26) [] 1) <| .branch (.brNz 0 2) [alloc,fail]}
  {program [f] with schema := [(0,cl)]}

#guard (emitLLVM pair .aarch64).toOption.any fun ir =>
  ir.contains "load atomic i128" && ir.contains "store atomic i128" && ir.contains "cmpxchg ptr"

-- Reuse the verified pointer pack from the litmus, with release/relaxed
-- success/failure orderings. The old value is dependent on either path.
def casProbe : Except String Prog := do
  let p ← LambekText.parseLirt (include_str "../../examples/m2/mp_dep_fence.lirt")
  let some f := p.lookupFunc? 1 | throw "missing reader"
  let t := AtomicTy.ptr 0 [PoolRef.var 0]
  let reader := { f with
    numVals := 6, numPacks := 2
    body := .step (.effect (.atomicLoad t .acquire .system 0 1 1 0 (some 2) none [2] (some 0))) <|
      .step (.effect (.atomicCas t false .release .relaxed .system 0 1 [2] [2] [3] 4 1 0
        (some 2) none (some 1))) <|
      .step (.effect (.fence (.mem .acquire .system) 0 [3] [5])) <|
      .ret [5,4,4] [0,1,2] {packs := [(0,1)]} }
  return {p with funcs := p.funcs.map fun g => if g.id == 1 then reader else g}

#guard (casProbe >>= (emitLLVM · .aarch64)).toOption.any fun ir =>
  (ir.splitOn "\n").any fun s => s.contains "cmpxchg ptr" && s.contains "acq_rel acquire"
#guard (emitLLVM {tails with funcs := []} .x86_64).isOk == false

-- Tag 1 contains a reference to the second byte of another static.
def relocated : Prog :=
  let a : PackArm := {
    existsQuant := {pos := [0,1]}
    valTypes := [.ptr (.bits (.int .u8) true) (.pool .static) (.var 0) (.var 1)]
    zeroValWits := [.isOne 1 (.var 0) (.var 1)] }
  let pd : PackDecl := {disc := .unit, slotCount := 1, arms := [a]}
  let cl : ContainerLayout := ⟨16,8,.tag 0 .u8,
    [⟨[],[(1,15)]⟩,⟨[⟨8,.pack 0 [] [.ptr]⟩],[(1,7)]⟩],0⟩
  let data : StaticDecl := ⟨0,1,.bits (.int .u8) true,[0,42],[]⟩
  let ref : StaticDecl := ⟨1,8,.data 0,1 :: List.replicate 15 0,[.staticPtr 8 0 1]⟩
  let fail := Expr.exit 0 0
  let body := Expr.step (.mem (.load 9 10 2 [] none [11] (some (0,none)))) <|
    .step (.mem (.openPack 0 [] 0 {pos := [3,4]} [11] none [12] [13] [])) <|
    .step (.mem (.load 12 13 2 [] none [14])) <|
    .step (.pure .toWord [14] 15) <|
    .step (.ghost (.dropImm 2)) (.ret [15] [0] {})
  let inspect := Expr.step (.mem (.oneLen 6 4)) <|
    .step (.mem (.ptrSplit 7 8 16 1 6 5)) <|
    .step (.ghost (.staticCap 2)) <|
    .branch (.brMatch 0 7 4 2 (.pool [[],[(9,10)]])) [fail,body]
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [(0,.effect .exit)], retVals := [word],
    retCaps := [.effect .exit], numVals := 16, numCaps := 3, numPacks := 1,
    body := .step (.pure (.const .u64 99) [] 0) <|
      .step (.mem (.staticPtr 1 2 0 1 1)) <|
      .branch (.brUnconsLen 2 2 3 4 5) [fail,inspect]}
  {program [f] with schema := [(0,cl)], packs := [(0,pd)], statics := [ref,data]}

-- Check the signed overflow case, masked scalar and vector shifts, and
-- horizontal operations. The two input vectors sum to 32 + 1.
def arithmetic : Prog :=
  let sh : SimdShape := ⟨.v128,.u8⟩
  let ops : List Instr := [
    .pure (.divNz false true) [0,2] 3,
    .pure (.divNz true true) [0,2] 4,
    .pure (.alu .eq) [3,0] 5,
    .pure (.alu .add) [5,4] 6,
    .pure (.unop (.trunc .u8)) [6] 7,
    .pure (.const .u8 9) [] 8,
    .pure (.alu .rol) [7,8] 9,
    .pure (.alu .ror) [9,8] 10,
    .pure (.simd (.splat sh)) [10] 11,
    .pure (.simd (.insert sh 0)) [11,9] 12,
    .pure (.simd (.bin .hadd sh)) [11,12] 13,
    .pure (.simd (.hsum sh)) [13] 14,
    .pure .toWord [8] 15,
    .pure (.simd (.shift .shl sh)) [13,15] 16,
    .pure (.simd (.extract sh 8)) [16] 17,
    .pure (.alu .add) [14,17] 18,
    .pure .toWord [18] 19]
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [word], retCaps := [],
    numVals := 20, numCaps := 1, numPacks := 0,
    body := .step (.pure (.const .u64 9223372036854775808) [] 0) <|
      .step (.pure (.const .u64 18446744073709551615) [] 1) <|
      .branch (.brNz 1 2) [ops.foldr Expr.step (.ret [19] [] {}),.ret [1] [] {}]}
  program [f]

#guard (emitLLVM relocated .x86_64).isOk && (emitLLVM arithmetic .aarch64).isOk

-- The executable probes print their seed and every result word. Replaying
-- that seed through RawMachine prevents LLVM from folding away the test.
private structure Probe where
  next : Nat := 1
  ops : Array Instr := #[]
  widthCaps : List Nat := []

private abbrev Build := StateM Probe

private def pushOp (i : Instr) : Build Unit :=
  modify fun s => {s with ops := s.ops.push i}

private def resultReg (op : PureOp) (args : List Nat) : Build Nat := do
  let d := (← get).next
  modify fun s => {s with next := d+1}
  pushOp (.pure op args d)
  return d

private def vector (op : SimdOp) (args : List Nat) : Build Nat := do
  resultReg (.simd op (← get).widthCaps) args

private def printWord (r : Nat) : Build Unit := pushOp (.effect (.ioEmit r 0))

private def printVec (sh : SimdShape) (r : Nat) : Build Unit := do
  let longs : SimdShape := ⟨sh.width,.u64⟩
  let v ← vector (.bitcast sh longs) [r]
  for i in [:longs.laneCount] do printWord (← vector (.extract longs i) [v])

private def inputVec (w : SimdWidth) (seed : Nat) (pattern : UInt64) : Build Nat := do
  let sh : SimdShape := ⟨w,.u64⟩
  let mut v ← vector (.splat sh) [seed]
  for i in [1:sh.laneCount] do
    let x ← resultReg (.const .u64 (pattern + UInt64.ofNat i)) []
    v ← vector (.insert sh i) [v,x]
  return v

private def scalarProbe : Build Unit := do
  let low ← resultReg (.const .u64 0) []
  let high ← resultReg (.const .u64 256) []
  for w in [IntWidth.u8,.u16,.u32,.u64] do
    let x ← resultReg (.unop (.trunc w)) [0]
    let n ← resultReg (.unop (.popcnt w)) [x]
    printWord (← resultReg .toWord [n])
    for c in [low,high] do
      let v ← resultReg (.select w) [c,x,n]
      printWord (← resultReg .toWord [v])

private def permuteProbe (w : SimdWidth) (a b : Nat) : Build Unit := do
  let sh : SimdShape := ⟨w,.u8⟩
  let idx ← resultReg (.const .u64 0xff807f201f100f00) []
  let indices ← inputVec w idx 0x0011203f40107e00
  let table ← vector (.bitcast ⟨w,.u64⟩ sh) [indices]
  for r in [table,b] do printVec sh (← vector (.permute w) [a,r])

private def algebra (w : SimdWidth) (a b : Nat) : Build Unit := do
  let bytes : SimdShape := ⟨w,.u8⟩
  let mut a := a
  if w == .v128 then
    scalarProbe
    let d := (← get).next
    pushOp (.mem (.mkPack 0 [] 0 0 {} none [d] none [a] [] []))
    pushOp (.mem (.openPack 0 [] 0 {} [d] none [d+1] [] []))
    modify fun s => {s with next := d+2}
    a := d+1
  permuteProbe w a b
  let shifted ← vector (.alignr w 9) [a,b]
  printVec bytes shifted
  printVec bytes (← vector (.select w) [b,a,shifted])
  for sign in [false,true] do
    printVec ⟨w,.u32⟩ (← vector (.dot4 w sign) [a,b])
    for hi in [false,true] do
      printVec ⟨w,.u16⟩ (← vector (.widen w .u8 sign hi) [a])
  for lane in [IntWidth.u8,.u16,.u32,.u64] do
    let sh : SimdShape := ⟨w,lane⟩
    let x ← vector (.bitcast bytes sh) [a]
    let y ← vector (.bitcast bytes sh) [b]
    printWord (← vector (.bitmask sh) [x])
    for op in [SimdBinOp.andnot,.uaddSat,.usubSat,.saddSat,.ssubSat,.umulhi,.smulhi] do
      printVec sh (← vector (.bin op sh) [x,y])
    if lane != .u8 then
      for sat in [none,some false,some true] do
        printVec ⟨w,lane.prevWidth⟩ (← vector (.narrow w lane sat) [x,y])

private inductive Suite where
  | algebra | permute | polynomial
  deriving DecidableEq

private def exercise (w : SimdWidth) (suite : Suite) (caps : List Nat) : Build Unit := do
  let other ← resultReg (.const .u64 0xa5790180ff017fff) []
  let seed ← resultReg (.alu .xor) [0,other]
  let x ← inputVec w 0 0x7f80ff010007ffff
  let y ← inputVec w seed 0xff7f80fe00ff8001
  if suite == .polynomial then
    for imm in [0,1,16,17,255] do
      printVec ⟨w,.u64⟩ (← resultReg (.simd (.clmul w imm) caps) [x,y])
  else
    let bytes : SimdShape := ⟨w,.u8⟩
    let a ← vector (.bitcast ⟨w,.u64⟩ bytes) [x]
    let b ← vector (.bitcast ⟨w,.u64⟩ bytes) [y]
    if suite == .algebra then algebra w a b else permuteProbe w a b

private def finishProbe (caps : List Nat) : Expr :=
  caps.foldr (fun c e => .step (.ghost (.dropImm c)) e) (.ret [] [0] {})

private def guardProbe (fs : List IsaFeat) (yes : Expr) : Expr :=
  fs.zipIdx.foldr (fun (f,i) e =>
    .branch (.brHasFeat f (i+2)) [e,finishProbe (List.range' 2 i)]) yes

-- Pass wide arguments and a wide result between functions with different
-- target features. The returned token licenses extraction in the caller.
private def wideCall (id : Nat) (w : SimdWidth) (feat : IsaFeat) : List Func :=
  let sh : SimdShape := ⟨w,.u8⟩
  let v : V := .bits (.vec sh)
  let kernel : Func := {
    id := id+1, paramVals := [(0,v),(1,v)], paramCaps := [(0,.feat feat)],
    retVals := [v], retCaps := [.feat feat], numCaps := 2, numVals := 3, numPacks := 0,
    body := .step (.pure (.simd (.permute w) [0]) [0,1] 2) (.ret [2] [0] {}) }
  let inputs : Build (Nat × Nat) := do
    let x ← inputVec w 0 0x7f80ff010007ffff
    let y ← inputVec w 0 0x1f00103e3f7eff01
    let a ← vector (.bitcast ⟨w,.u64⟩ sh) [x]
    let b ← vector (.bitcast ⟨w,.u64⟩ sh) [y]
    return (a,b)
  let ((a,b),ins) := inputs.run {widthCaps := [2]}
  let (_,outs) := (printVec sh ins.next).run {next := ins.next+1, widthCaps := [3]}
  let finish := outs.ops.toList.foldr Expr.step (finishProbe [3])
  let call := Expr.call (.direct (id+1)) [a,b] [2] [ins.next] [3] {} {} finish
  let caller : Func := {
    id, paramVals := [(0,word)], paramCaps := [(0,.effect .io)], retVals := [],
    retCaps := [.effect .io], numVals := outs.next, numCaps := 4, numPacks := 0,
    body := guardProbe [feat] (ins.ops.toList.foldr Expr.step call) }
  [caller,kernel]


-- Generate both a local branch and a call across a capability boundary.
private def probeFuncs (id : Nat) (w : SimdWidth) (suite : Suite) (direct : Bool) : List Func :=
  let width := simdFeatures (.permute w)
  if let (.permute,[feat]) := (suite,width) then wideCall id w feat else
  let fs := match suite with
    | .polynomial => simdFeatures (.clmul w 0)
    | .permute => if w == .v128 then [.ssse3] else width
    | .algebra => width
  let localCaps := List.range' 2 fs.length
  let caps := if direct then List.range' 1 fs.length else localCaps
  let (_,s) := (exercise w suite caps).run {widthCaps := caps.take width.length}
  let body := s.ops.toList.foldr Expr.step (finishProbe caps)
  let f : Func := {
    id, paramVals := [(0,word)], paramCaps := [(0,.effect .io)], retVals := [],
    retCaps := [.effect .io], numVals := s.next, numCaps := 2+fs.length,
    numPacks := if w == .v128 && suite == .algebra then 1 else 0
    body := guardProbe fs body }
  if !direct then [f] else
    let call := Expr.tailCall (.direct (id+1)) [0] (0::localCaps) {} {}
    [{f with numVals := 1, numPacks := 0, body := guardProbe fs call},
     {f with id := id+1, paramCaps := f.paramCaps ++ (caps.zip (fs.map CapTy.feat)), body}]

def simdProgram : Prog := Id.run do
  let mut funcs := #[]
  let mut ids := #[]
  for w in [SimdWidth.v128,.v256,.v512] do
    for (suite,direct) in [(Suite.algebra,false),(.permute,true),
        (.polynomial,false),(.polynomial,true)] do
      let id := funcs.size+1
      ids := ids.push id
      funcs := funcs ++ (probeFuncs id w suite direct).toArray
  let io : C := .effect .io
  let clock : ExternDecl := {
    id := 0, name := "monoNanos",
    sig := {paramVals := [], paramCaps := [io], retVals := [word], retCaps := [io]}}
  let calls := ids.toList.zipIdx.foldr (fun (id,i) e =>
      Expr.call (.direct id) [0] [i+2] [] [i+3] {} {} e) (.ret [] [ids.size+2] {})
  let main : Func := {
    id := 0, paramVals := [], paramCaps := [(0,io)], retVals := [], retCaps := [io],
    numVals := 1, numCaps := ids.size+3, numPacks := 0,
    body := .call (.extern 0) [] [0] [0] [2] {} {} (.step (.effect (.ioEmit 0 2)) calls) }
  let pack : PackDecl := {
    disc := .unit, slotCount := 1,
    arms := [{valTypes := [.bits (.vec ⟨.v128,.u8⟩)]}]}
  return {program (main::funcs.toList) with packs := [(0,pack)], externs := [clock], hasExtern := true}

def simdOracle (seed mask : Nat) : Option (List UInt64) := do
  let p := simdProgram
  let types ← RawProgTypes.build p
  let s ← initRawState p
  let s := {s with caps := fun f => mask.testBit f.bit}
  let ext : RawExternOracle := fun _ _ h => some ([.word (UInt64.ofNat seed)],h)
  let some (.halted [] io []) := (runRaw p types (fun _ _ _ => 0) ext 4096
    (List.replicate 8192 {}) s).outcome? | none
  return io

#guard (verifyProg simdProgram).isOk
#guard [IsaFeat.cx16,.avx2,.fma3,.avx512,.neon,.ssse3,.pclmul,.vpclmul,.vnni,.popcnt].map
  IsaFeat.bit == List.range 10
#guard (emitLLVM simdProgram .x86_64).toOption.any fun ir =>
  ir.contains "@llvm.x86.avx2.pshuf.b" && ir.contains "@llvm.x86.pclmulqdq.512" &&
  ir.contains "noinline nounwind \"target-features\"=\"+ssse3\"" &&
  ir.contains "@rt_has_feat(i64 5)" && ir.contains "@llvm.ctpop.i64"
#guard (emitLLVM simdProgram .aarch64).toOption.any fun ir =>
  ir.contains "@llvm.aarch64.neon.tbl1.v16i8" && ir.contains "@llvm.aarch64.neon.pmull64" &&
  !ir.contains "@llvm.x86."
#guard (emitLLVM simdProgram .aarch64Darwin).toOption.any fun ir =>
  ir.contains "arm64-apple-darwin" && ir.contains "e-m:o-" &&
  ir.contains "@llvm.aarch64.neon.tbl1.v16i8" && ir.contains "@llvm.aarch64.neon.pmull64" &&
  !ir.contains "@llvm.x86."
#guard (emitLLVM relocated .aarch64Darwin).toOption.any fun ir =>
  ir.contains "section \"__TEXT,__const\"" && ir.contains "section \"__DATA_CONST,__const\"" &&
  ir.contains "getelementptr inbounds (i8, ptr @static_0, i64 1)" &&
  !ir.contains "section \".rodata\""


end LambekEmit.Tests
