import LambekBackend.SeedX86
import LambekBackend.EncodeX86
import LambekSpec.VerifyTests

namespace LambekBackend.SeedX86Tests
open LambekSpec

private def word : ValTy PoolRef := .bits (.int .u64)
private def literal (d n : Nat) (next : Expr) :=
  Expr.step (.pure (.const .u64 (UInt64.ofNat n)) [] d) next

private def entry (body : Expr) (nv nc : Nat) (np := 0) : Func :=
  { id := 0, paramVals := [], paramCaps := [], retVals := [word], retCaps := [],
    body, numVals := nv, numCaps := nc, numPacks := np }

private def program (f : Func) : Prog :=
  { schema := [], packs := [], sigs := [], statics := [], externs := [], funcs := [f], main := 0 }

-- Each iteration first swaps (a,b), then replaces the second component by
-- the sum and decrements the counter. Both edges return to the same header.
def fib (n : Nat) : Prog :=
  let update := Expr.step (.pure (.alu .add) [3,4] 9) <|
    .step (.pure (.alu .sub) [5,1] 10) (.contLoop [3,9,10,0] [1] {})
  let swap := Expr.contLoop [4,3,5,1] [1] {}
  let body := Expr.branch (.brNz 5 7)
    [.branch (.brNz 6 8) [update,swap], .ret [3] [] {}]
  program (entry (literal 0 0 <| literal 1 1 <| literal 2 n <|
    .loop [0,1,2,0] [0] {} [(3,word),(4,word),(5,word),(6,word)]
      [(1,.stackTop 0 0)] {} body) 11 2)

private def checkFib : Bool :=
  match lowerSeedX86 (fib 10) with
  | .ok ⟨_,_,[f],_⟩ =>
    let targets := f.instrs.filterMap fun i => match i with
      | .jmp pc => some pc.2
      | _ => none
    -- One prologue, three two-instruction constants, then four copies in
    -- each direction. The header starts at PC 1 + 6 + 16.
    f.spillSlots == 15 && (targets.filter (· == 23)).length == 2 &&
      f.instrs.any (fun i => match i with | .storePrivateSpill 14 .rax => true | _ => false)
  | _ => false

theorem fibParallel : checkFib = true := rfl

-- The default and both table entries must reach the same forward join.
def switchJoin (n : Nat) : Prog :=
  let dispatch := Expr.branch (.brSwitch 0 2)
    [.jmp 7 [1] [0] {}, .jmp 7 [2] [0] {}, .jmp 7 [0] [0] {}]
  let body := literal 0 n <| literal 1 43 <| literal 2 72 <|
    .jp 7 [(3,word)] [(1,.stackTop 0 0)] {} (.ret [3] [] {}) dispatch
  program (entry body 4 2)

private def checkJoin : Bool :=
  match lowerSeedX86 (switchJoin 1) with
  | .ok ⟨_,_,[f],_⟩ =>
    let edges := f.instrs.filterMap fun i => match i with
      | .jmp pc => some pc
      | _ => none
    let tables := f.instrs.filterMap fun i => match i with
      | .jmpTable _ pcs => some pcs
      | _ => none
    match edges, tables with
    | [(0,x),(0,y),(0,z)], [[(0,a),(0,b)]] =>
      x == y && y == z && a < b && b < x && match listGet f.instrs x with
        | some (.loadPrivateSpill 3 .rax) => true
        | _ => false
    | _, _ => false
  | _ => false

theorem forwardJoin : checkJoin = true := rfl

private def optionDecl : PackDecl :=
  let l := PosExpr.var 0
  let h := PosExpr.var 1
  let byte : ElemTy PackPool := .bits (.int .u8) true
  let box : PackArm := {
    existsQuant := { cells := [0], pos := [0,1] }
    valTypes := [.ptr byte (.cell 0) l h]
    hiddenCaps := [.mem byte 0 l h .uninit, .base 0 l h] }
  { disc := .nicheNull 0, slotCount := 1, arms := [{ valTypes := [] },box] }

def optionBox : Prog :=
  let arms : List OpenPackArmSpec := [
    { binders := {}, valDsts := [], zeroWitDsts := [], capDsts := [] },
    { binders := { cells := [1], pos := [2,3] }, valDsts := [7],
      zeroWitDsts := [], capDsts := [4,5] }]
  let w : ExistsWits := { cells := [(0,0)], pos := [(0,.var 0),(1,.var 1)] }
  let someBox := Expr.step (.mem (.mkPack 0 [] 1 0 w none [6] (some 3) [4] [] [1,2])) <|
    .branch (.brOpenPack 0 [] 0 none [6] (some 3) arms)
      [.ret [0] [] {}, .step (.mem (.freeCell 7 5 4)) (.ret [1] [] {})]
  let main := literal 0 24 <| literal 1 8 <|
    .branch (.brNz 0 2)
      [.branch (.brAllocCell 2 1 8 0 0 1 3 4 5 1 2) [someBox,.ret [0] [] {}], .ret [0] [] {}]
  { (program (entry main 8 6 1)) with packs := [(0,optionDecl)] }

private def checkBox : Bool :=
  match lowerSeedX86 optionBox with
  | .ok p =>
    let calls := p.funcs.flatMap fun f => f.instrs.filterMap fun i => match i with
      | .callExtern _ name => some name
      | _ => none
    decide (calls = ["rt_alloc_aligned","rt_free_cell"]) && p.externs.length == 2
  | _ => false

theorem optionSome : checkBox = true := rfl

def noBox : Prog :=
  let specs : List OpenPackArmSpec := [
    { binders := {}, valDsts := [], zeroWitDsts := [], capDsts := [] },
    { binders := { cells := [0], pos := [0,1] }, valDsts := [2],
      zeroWitDsts := [], capDsts := [2,3] }]
  let body := literal 0 21 <|
    .step (.mem (.mkPack 0 [] 0 0 {} none [1] (some 1) [] [] [])) <|
    .branch (.brOpenPack 0 [] 0 none [1] (some 1) specs)
      [.ret [0] [] {}, .step (.mem (.freeCell 2 3 2)) (.ret [0] [] {})]
  { (program (entry body 3 4 1)) with packs := [(0,optionDecl)] }

private def checkPadding : Bool :=
  match lowerSeedX86 noBox with
  | .ok ⟨_,_,[f],_⟩ => match f.instrs.drop 3 with
    | .movImm .rax n :: .storePrivateSpill 1 .rax :: .loadPrivateSpill 1 .rax ::
        .cmpImm .rax 0 :: .jcc .eq _ :: _ => decide (n = 0)
    | _ => false
  | _ => false

theorem optionNone : checkPadding = true := rfl

def vtable : Prog :=
  let code := { (entry (.ret [0] [] {}) 1 1) with id := 1, paramVals := [(0,word)] }
  let sig : FuncSig := { paramVals := [word], paramCaps := [], retVals := [word], retCaps := [] }
  let table : StaticDecl := {
    id := 9, align := 8, elemTy := .pack 0 [] [.word false],
    bytes := List.replicate 8 0, relocs := [.fnPtr 0 1] }
  let pd : PackDecl := { disc := .unit, slotCount := 1, arms := [{ valTypes := [.fnPtr 0] }] }
  let invoke := Expr.step (.mem (.oneLen 6 4)) <|
    .step (.mem (.ptrSplit 7 8 8 0 6 5)) <|
    .step (.mem (.load 7 4 1 [] none [9] (some (0,none)))) <|
    .step (.ghost (.dropImm 1)) <|
    .step (.mem (.openPack 0 [] 0 {} [9] none [10] [] [])) <|
    .call (.indirect 10) [2] [] [11] [] {} {} (.ret [11] [] {})
  let main := Expr.step (.mem (.staticPtr 0 1 0 1 9)) <|
    literal 2 37 <| .branch (.brUnconsLen 1 2 3 4 5)
      [.ret [2] [] {}, .step (.ghost (.staticCap 1)) invoke]
  { schema := [], packs := [(0,pd)], sigs := [(0,sig)], statics := [table],
    externs := [], funcs := [entry main 12 2 1,code], main := 0 }

private def checkTable : Bool :=
  match lowerSeedX86 vtable with
  | .ok ⟨[⟨9,8,_,[.fnPtr 0 1]⟩],_,f :: _,_⟩ =>
    f.instrs.any fun i => match i with | .callIndirect .r10 => true | _ => false
  | _ => false

theorem vtableIndirect : checkTable = true := rfl

def aligned : Prog :=
  let main := Expr.step (.mem (.pushStack 32 32 0 0 1 1 0 1 2 0 1 2 3)) <|
    .step (.mem (.popStack 1 1 2 3 4)) <| .step (.pure .toWord [0] 3) (.ret [3] [] {})
  program (entry main 4 5)

private def checkFrame : Bool :=
  match lowerSeedX86 aligned with
  | .ok ⟨_,_,[f],_⟩ => match f.instrs with
    | .enterFrame n 32 :: _ => f.maxAlign == 32 && f.frameBytes == n && n == 64
    | _ => false
  | _ => false

theorem alignedFrame : checkFrame = true := rfl

def releaseFence : Prog :=
  let main := literal 0 0 <| .step (.effect (.fence (.mem .release .system) 0)) (.ret [0] [0] {})
  program { (entry main 1 2) with paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync] }

private def checkFence : Bool :=
  match lowerSeedX86 releaseFence with
  | .ok ⟨_,_,[f],_⟩ => f.instrs.any fun i => match i with
    | .fence .release .system => true
    | _ => false
  | _ => false

theorem logicalRelease : checkFence = true := rfl

private def featureProgram : Prog :=
  let fallback := Expr.step (.pure (.const .u64 0) [] 2) (.ret [2] [] {})
  let success := Expr.step (.ghost (.dropImm 1)) (.ret [1] [] {})
  let body := Expr.step (.pure (.const .u64 13) [] 0) <|
    .step (.pure (.unop (.popcnt .u64)) [0] 1) <|
    .branch (.brHasFeat .popcnt 1) [success,fallback]
  program (entry body 3 2)

private def baseline : Bool :=
  match lowerSeedX86 featureProgram with
  | .ok ⟨_,_,[f],_⟩ =>
    f.instrs.any (fun i => match i with | .unop (.popcnt .u64) .. => true | _ => false) &&
      f.instrs.any (fun i => match i with | .jmp .. => true | _ => false)
  | _ => false

example : baseline = true := rfl
example : (lowerSeedX86 {featureProgram with packs := [(0,
    {disc := .unit,slotCount := 1,arms := [{valTypes := [.bits (.vec ⟨.v128,.u8⟩)]}]})]}).toOption =
    none := rfl

#guard (lowerSeedX86 VerifyTests.vectorDispatch).toOption.any fun p =>
  p.funcs.all fun f => (encodeFunc f).toOption.isSome

end LambekBackend.SeedX86Tests
