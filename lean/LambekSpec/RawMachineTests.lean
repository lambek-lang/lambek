import LambekSpec.RawMachine

namespace LambekSpec.RawMachineTests
open Verify

private def word : V := .bits (.int .u64)

private def base : Func := {
  id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
  body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (f : Func) : Prog :=
  { funcs := [f], main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

private def run (p : Prog) (s : RawState) (steps : Nat) (limit := 128)
    (first : RawChoice := {}) : Option RawOutcome := do
  let types ← RawProgTypes.build p
  let choices := match steps with
    | 0 => []
    | n+1 => first :: List.replicate n {}
  (runRaw p types (fun _ _ _ => 0) (fun _ _ _ => none) limit choices s).outcome?

private def execute (p : Prog) (args : List RawVal) (steps : Nat) (limit := 128)
    (first : RawChoice := {}) : Option RawOutcome := do
  run p (← initRawState p args) steps limit first

-- The next edge simultaneously reads b, a+b and n-1 before overwriting a,b,n.
private def fib : Prog := program { base with
  paramVals := [(0,word)], retVals := [word], numVals := 10, numCaps := 3
  body := .step (.pure (.const .u64 0) [] 1) <|
    .step (.pure (.const .u64 1) [] 2) <|
    .jp 0 [(3,word)] [(1,.stackTop 0 0)] {} (.ret [3] [] {}) <|
    .loop [1,2,0] [0] {} [(4,word),(5,word),(6,word)] [(2,.stackTop 0 0)] {} <|
    .branch (.brNz 6 7) [
      .step (.pure (.alu .add) [4,5] 8) <|
      .step (.pure (.alu .sub) [6,2] 9) <| .contLoop [5,8,9] [2] {},
      .jmp 0 [4] [2] {}] }

-- Reduce the closed runs directly in the kernel, sharing type replay across cases.
theorem fibSix :
    execute fib [.word 6] 31 = some (.halted [.word 8] [] []) := by decide +kernel

private def quotient : Prog := program { base with
  paramVals := [(0,word),(1,.nz)], retVals := [word], numVals := 3
  body := .step (.pure (.divNz false false) [0,1] 2) (.ret [2] [] {}) }

-- A malformed raw argument can violate the divisor's static nz refinement.
theorem division :
    execute quotient [.word 21,.word 3] 2 = some (.halted [.word 7] [] []) ∧
    execute quotient [.word 21,.word 0] 2 = some .stuck := by decide +kernel

-- Split off one byte and return the suffix unmodified, including when empty.
private def box : Prog := { program {base with
  paramVals := [(0,.nz),(1,word),(2,.bits (.int .u8))]
  paramCaps := [(0,.effect .tau)], retCaps := [.effect .tau]
  retVals := [.bits (.int .u8),.bits (.int .u8),word]
  numVals := 15, numCaps := 9
  body := .branch (.brAllocCell 0 1 1 0 0 1 3 4 5 2 3) [
    .branch (.brUnconsLen 3 2 6 7 8) [.trap 0,
      .step (.mem (.oneLen 9 7)) <|
      .step (.mem (.ptrSplit 10 11 1 4 9 8)) <|
      .step (.ghost (.memSplit 2 4 5 9 8)) <|
      .step (.mem (.put 10 7 4 6 [] none [2] none)) <|
      .step (.mem (.load 10 7 6 [] none [12] none)) <|
      .step (.mem (.take 10 7 6 7 [] none [13] none)) <|
      .step (.pure .ptrAddr [4] 14) <|
      .step (.ghost (.joinMem 7 5 8)) <|
      .step (.mem (.freeCell 4 3 8)) <| .ret [12,13,14] [0] {}],
    .trap 0] } with hasTau := true }

theorem boxRoundTrip :
    execute box [.word 1,.word 8,.word 42] 12 =
      some (.halted [.word 42,.word 42,.word 4096] [] []) ∧
    execute box [.word 3,.word 8,.word 17] 12 128 {allocAddr := some 8192} =
      some (.halted [.word 17,.word 17,.word 8192] [] []) ∧
    execute box [.word 1,.word 8,.word 42] 2 128 {allocSuccess := false} =
      some (.trapped [] []) := by decide +kernel

private def lo := PosExpr.var 0
private def hi := PosExpr.var 1

private def packed : E := .pack 0 [] [.ptr]
private def owned : C := .mem packed 0 lo hi full
private def arm : PackArm := {
  existsQuant := {cells := [0], pos := [0,1]}
  valTypes := [.ptr (.bits (.int .u64)) (.cell 0) lo hi], zeroValWits := [.isOne 8 lo hi]
  hiddenCaps := [.base 0 lo hi,.mem (.bits (.int .u64)) 0 lo hi full] }

-- Borrow the packed pointer, read through it, and return the redeemed capability.
private def poolRo : Prog := { program {base with
  quant := {forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1]}
  paramVals := [(0,.ptr packed (.cell 0) lo hi),(1,.isOne 8 lo hi)]
  paramCaps := [(0,owned)], retVals := [word], retCaps := [owned]
  numVals := 7, numCaps := 6, numPacks := 1
  body := .step (.ghost (.poolNew 0 2 (.ro true))) <|
    .step (.ghost (.deposit 2 2 0 0 3)) <|
    .step (.mem (.load 2 1 2 [] none [3] (some (0,none)))) <|
    .step (.mem (.openPack 0 [] 0 {pos := [2,3]} [3] (some 2) [4] [5] [])) <|
    .step (.mem (.load 4 5 2 [] none [6] none)) <|
    .step (.ghost (.poolDestroy 2 4)) <|
    .step (.ghost (.redeem 4 3 5)) <|
    .step (.ghost (.dropImm 4)) (.ret [6] [5] {}) } with
  packs := [(0,{disc := .unit, slotCount := 1, arms := [arm]})] }

private def borrow : Option RawOutcome := do
  let (inner,h) ← RawHeap.allocBlock .w64 {} 4096 8 8
  let (outer,h) ← h.allocBlock .w64 4104 8 8
  let h ← h.writeBytes inner 0 (encodeWidth .u64 42)
  let h ← h.writeBytes outer 0 (← h.slotBytes .w64 [.ptr] [.ptr inner 0])
  let s ← initRawState poolRo [.ptr outer 0,.zeroSlot] [] 4112
  run poolRo {s with heap := h} 9

theorem poolRoRoundTrip :
    borrow = some (.halted [.word 42] [] []) := by decide +kernel

private def positive : Prog := { program {base with
  quant := {forallPos := [0,1]}, paramVals := [(0,.len 8 lo hi)], paramCaps := [(0,.effect .tau)]
  retVals := [.ltPos lo hi], retCaps := [.effect .tau], numVals := 2, numCaps := 2
  body := .branch (.brNz 0 1) [.ret [1] [0] {},.trap 0]} with hasTau := true }

theorem lenEvidence :
    execute positive [.word 3] 2 = some (.halted [.zeroSlot] [] []) := by decide +kernel

private def stack : Prog := program { base with
  numVals := 3, numCaps := 5
  body := .step (.mem (.pushStack 9 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .step (.mem (.popStack 1 1 2 3 4)) <| .ret [] [] {} }

theorem stackBounds :
    execute stack [] 1 15 = some (.trapped [] []) ∧
    execute stack [] 3 16 = some (.halted [] [] []) ∧
    execute stack [] 1 16 {allocAddr := some (WordWidth.w64.maxAddr-8)} =
      some (.trapped [] []) := by decide +kernel

-- Check the fixtures separately from the kernel proofs of machine outcomes.
#guard [fib,quotient,box,poolRo,positive,stack].all fun p => (verifyProg p).toOption.isSome

private def featureProgram : Prog :=
  let fallback := Expr.step (.pure (.const .u64 0) [] 2) (.ret [2] [] {})
  let success := Expr.step (.ghost (.dropImm 1)) (.ret [1] [] {})
  let body := Expr.step (.pure (.const .u64 13) [] 0) <|
    .step (.pure (.unop (.popcnt .u64)) [0] 1) <|
    .branch (.brHasFeat .popcnt 1) [success,fallback]
  let f := {base with body, numCaps := 2, numVals := 3, retVals := [.bits (.int .u64)]}
  program f

example : verifyProg featureProgram = .ok () := rfl

private def onMachine (enabled : Bool) : Option RawOutcome := do
  let s ← initRawState featureProgram
  run featureProgram {s with caps := fun _ => enabled} 5

example : evalSelect .u8 0 42 257 = 1 := rfl
example : evalSelect .u8 256 511 0 = 255 := rfl

example : onMachine true = some (.halted [.word 3] [] []) := by decide +kernel
example : onMachine false = some (.halted [.word 0] [] []) := by decide +kernel

end LambekSpec.RawMachineTests
