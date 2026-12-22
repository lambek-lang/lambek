import LambekSpec.Passes.MemOptProof
import LambekSpec.CodecBin

namespace LambekSpec.Passes.MemOptTests
open Verify MemOptConc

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

private def octet : E := .bits (.int .u8)
private def roCell (rep : BitsRep) : Func :=
  let ty : E := .bits rep
  let cap : C := .mem ty 0 (.var 0) (.var 1) (.read .imm)
  {base with
    id := 1, quant := {forallNoms := ⟨[0],[],[],[],[],[]⟩,forallPos := [0,1]}
    paramVals := [(0,.ptr ty (.cell 0) (.var 0) (.var 1)),(1,.isOne rep.byteSize (.var 0) (.var 1))]
    paramCaps := [(0,cap)],retCaps := [cap],retVals := [.bits rep],numCaps := 2,numVals := 4
    body := .step (.mem (.load 0 1 0 [] none [2] none)) <|
      .step (.mem (.load 0 1 0 [] none [3] none)) <| .ret [3] [0] {}}

private def fired (p : Prog) (id : Nat) (expect : Expr → Bool) : Bool := Id.run do
  let q := concMemOptProg p
  let some f := p.lookupFunc? id | return false
  let some d := q.lookupFunc? id | return false
  return valid p && valid q && decide (d.body ≠ f.body) && expect d.body

private def cse (rep : BitsRep) := fired (program [base,roCell rep]) 1 fun
  | .step (.mem (.load _ _ _ _ _ [2] _)) (.ret [2] ..) => true
  | _ => false


private def loopFn : Func :=
  let f := roCell (.int .u8)
  {f with
    numCaps := 4,numVals := 4
    body := .loop [] [0,1] {} [] [(2,.mem octet 0 (.var 0) (.var 1) (.read .imm)),(3,top)] {} <|
      .step (.mem (.load 0 1 2 [] none [2] none)) <|
      .branch (.brNz 2 3) [.contLoop [] [2,3] {},.ret [2] [2] {}]}

private def licm := fired (program [base,loopFn]) 1 fun
  | .step (.mem (.load _ _ 0 _ _ [2] _)) (.loop _ _ _ _ _ _ (.branch (.brNz 2 _) _)) => true
  | _ => false

private def staticFn : Func := {base with
  id := 2, numVals := 11,numCaps := 2
  body := .step (.ghost (.staticCap 1)) <| .step (.mem (.staticPtr 0 1 0 1 0)) <|
    .branch (.brUnconsLen 1 2 2 3 4) [
      .step (.ghost (.dropImm 1)) done,
      .step (.mem (.oneLen 5 3)) <| .step (.mem (.ptrSplit 6 7 1 0 5 4)) <|
      .step (.mem (.load 6 3 1 [] none [8] none)) <|
      .step (.mem (.load 6 3 1 [] none [9] none)) <|
      .step (.pure (.alu .add) [8,9] 10) <| .step (.ghost (.dropImm 1)) done]}

private def staticP := {program [base,staticFn] with statics := [⟨0,1,.bits (.int .u8),[42],[]⟩]}

private def staticCse := fired staticP 2 fun
  | .step _ (.step _ (.branch _ [_,.step _ (.step _ (.step (.mem (.load ..))
      (.step (.pure _ [8,8] _) _)))])) => true
  | _ => false

private def untagged : Prog :=
  let f := {base with
    paramVals := [(0,word),(1,word)],retVals := [word,word],numVals := 6,numPacks := 1
    body := .step (.mem (.mkPack 0 [] 0 0 {} none [2,3] none [1,0] [] [])) <|
      .step (.mem (.openPack 0 [] 0 {} [2,3] none [4,5] [] [])) <| .ret [4,5] [] {}}
  {program [f] with packs := [(0,{disc := .unit,slotCount := 2,arms := [{valTypes := [.bits (.int .u64),.bits (.int .u64)]}]})]}

private def tagged : Prog :=
  let a : PackArm := {
    existsQuant := {pos := [0,1]}
    valTypes := [.bits (.int .u64),.bits (.int .u64),.bits (.int .u64)]
    zeroValWits := [.ltPos (.var 0) (.var 1)]}
  let f := {base with
    quant := {forallPos := [0,1]}
    paramVals := [(0,word),(1,word),(2,.ltPos (.var 0) (.var 1))]
    retVals := [word,word,word],numVals := 11,numPacks := 1
    body := .step (.mem (.mkPack 0 [] 1 0 {pos := [(0,.var 0),(1,.var 1)]}
      (some 3) [4,5,6] none [1,0,1] [2] [])) <|
      .branch (.brOpenPack 0 [] 0 (some 3) [4,5,6] none
        [⟨{},[],[],[]⟩,⟨{pos := [2,3]},[7,8,9],[10],[]⟩])
        [.ret [0,0,0] [] {},.ret [8,9,7] [] {}]}
  {program [f] with packs := [(0,{disc := .tag,slotCount := 3,arms := [{valTypes := []},a]})]}

private def cellArm : PackArm := {
  existsQuant := {cells := [0],pos := [0,1]}
  valTypes := [.ptr (.bits (.int .u8)) (.cell 0) (.var 0) (.var 1)]
  zeroValWits := [.isOne 1 (.var 0) (.var 1)]
  hiddenCaps := [.base 0 (.var 0) (.var 1),.mem (.bits (.int .u8)) 0 (.var 0) (.var 1) full]}

private def cellWits (c l h : Nat) : ExistsWits :=
  {cells := [(0,c)],pos := [(0,.var l),(1,.var h)]}

private def cellFn : Func := {base with
  quant := {forallNoms := ⟨[0],[],[],[],[],[]⟩,forallPos := [0,1]}
  paramVals := [(0,.ptr octet (.cell 0) (.var 0) (.var 1)),(1,.isOne 1 (.var 0) (.var 1))]
  paramCaps := [(0,.mem octet 0 (.var 0) (.var 1) full),(1,.base 0 (.var 0) (.var 1))]}

-- Repack the fresh names and the two linear outputs, in reverse parameter order.
private def linearRepack : Bool :=
  let pack := fun pv dst tok w r z b m =>
    Instr.mem (.mkPack 0 [] 0 pv w none [dst] (some tok) [r] [z] [b,m])
  let make := pack 0 2 3 (cellWits 0 0 1) 0 1 1 0
  let f := {cellFn with
    quant := {cellFn.quant with existsQuant := {packs := [0]}}
    retVals := [.packSlot 0 [] 0 0],retCaps := [.packCap 0 [] 0]
    numVals := 6,numCaps := 7,numPacks := 2
    body := .step make <|
      .step (.mem (.openPack 0 [] 0 {cells := [1],pos := [2,3]} [2] (some 3) [3] [4] [4,5])) <|
      .step (pack 1 5 6 (cellWits 1 2 3) 3 4 4 5) (.ret [5] [6] {packs := [(0,1)]})}
  let p := {program [f] with packs := [(0,{disc := .unit,slotCount := 1,arms := [cellArm]})]}
  fired p 0 fun e => decide (e = .step make (.ret [2] [3] {packs := [(0,0)]}))

private def linearTagged : Bool :=
  let f := {cellFn with
    numVals := 7,numCaps := 8,numPacks := 1
    body := .step (.mem (.mkPack 0 [] 1 0 (cellWits 0 0 1) (some 2) [3] (some 3) [0] [1] [1,0])) <|
      .branch (.brOpenPack 0 [] 0 (some 2) [3] (some 3)
        [⟨{},[],[],[]⟩,⟨{cells := [1],pos := [2,3]},[4],[5],[4,5]⟩])
        [done,.step (.ghost (.dropMem 5 6)) <| .step (.ghost (.uncastMem 6 4 (some (6,7)))) <|
          .step (.mem (.freeCell 6 4 7)) done]}
  let p := {program [f] with packs := [(0,{disc := .tag,slotCount := 1,arms := [{valTypes := []},cellArm]})]}
  fired p 0 fun e => decide (e = .step (.ghost (.dropMem 0 3))
    (.step (.ghost (.uncastMem 2 0 (some (3,4)))) (.step (.mem (.freeCell 2 1 4)) done)))

private def packGuards : Bool :=
  let canFold := fun tok r => consumed 0 (some 3) (mark .nil [2])
    (.step (.mem (.openPack 0 [] 0 {cells := [1],pos := [2,3]} [2] (some tok) [3] [4] [4,5]))
      (.ret [r] [4,5] {}))
  canFold 3 3 && !canFold 3 2 && !canFold 1 3

private def aligned (a : Nat) (w : Option Nat) : Prog :=
  let args : ValPorts := [(0,.ptr (.bits (.int .u64)) (.cell 0) (.var 0) (.var 1))] ++
    w.toList.map (fun n => (1,.align 0 (.var 0) n))
  program [{base with
    quant := {forallNoms := ⟨[0],[],[],[],[],[]⟩,forallPos := [0,1]}
    paramVals := args,numVals := args.length+1+w.toList.length
    body := .branch (.brAligned 0 a args.length) [
      w.elim done (fun _ => .step (.ghost (.alignWeaken 3 2 4)) done),done]}]

private def positive := program [{base with
  quant := {forallPos := [0,1]}
  paramVals := [(0,.len 1 (.var 0) (.var 1)),(1,.ltPos (.var 0) (.var 1))]
  numVals := 3,body := .branch (.brNz 0 2) [done,done]}]

private def nz := program [{base with
  paramVals := [(0,word)],numVals := 4
  body := .branch (.brNz 0 1) [
    .branch (.brNz 0 2) [done,done],.branch (.brNz 0 3) [done,done]]}]

private def bound (strict : Bool) :=
  let test := fun d => if strict then NarrowCond.brLt 0 1 d else .brLe 0 1 d
  program [{base with
    quant := {forallPos := [0,1]}
    paramVals := [(0,word),(1,.len 1 (.var 0) (.var 1))],numVals := 5
    body := .branch (test 2) [.branch (test 3) [done,done],.branch (test 4) [done,done]]}]

private def singleTest (p : Prog) := fired p 0 fun
  | .branch _ [.ret ..,.ret ..] => true
  | _ => false

private def onlyReturn (p : Prog) (rs : List Nat := []) :=
  fired p 0 fun e => decide (e = .ret rs [] {})


private def worker : Func := {base with
  id := 1, paramCaps := [(0,.effect .sync)],retCaps := [.effect .sync],numCaps := 2
  body := .step (.effect (.cpuRelax 0)) <| .ret [] [0] {}}

private def host : Func := {base with
  quant := {forallNoms := ⟨[0,1],[],[],[],[],[]⟩,forallPos := [0,1,2,3]}
  paramVals := [(0,.ptr octet (.cell 0) (.var 0) (.var 1)),(1,.isOne 1 (.var 0) (.var 1)),
    (2,.ptr octet (.cell 1) (.var 2) (.var 3)),(3,.isOne 1 (.var 2) (.var 3))]
  paramCaps := [(0,.effect .sync),(1,.mem octet 0 (.var 0) (.var 1) full),
    (2,.mem octet 1 (.var 2) (.var 3) (.read .imm))]
  retVals := [.bits (.int .u8)]
  retCaps := [.effect .sync,.atomic (.scalar .u8) 0 (.var 0) (.var 1) .one,
    .mem octet 1 (.var 2) (.var 3) (.read .imm)]
  numVals := 8,numCaps := 6
  body := .step (.mem (.load 2 3 2 [] none [4] none)) <|
    .step (.ghost (.promoteAtomic 0 1 1 none 4)) <|
    .branch (.brSpawn 1 [] [] 0 0 5 5 {}) [
      .step (.effect (.atomicLoad (.scalar .u8) .acquire .system 0 1 4 0 none none [6] none)) <|
      .threadJoin 5 5 [] [] {} <| .step (.effect (.fence .globalExpedited 0)) <|
      .call (.extern 0) [] [] [] [] {} {} <|
      .step (.mem (.load 2 3 2 [] none [7] none)) <| .ret [7] [0,4,2] {},
      .ret [4] [0,4,2] {}]}

private def pop (m d : Nat) : Expr := .step (.mem (.popStack 1 1 2 m d)) done

private def own : Func := {base with
  id := 2,numVals := 17,numCaps := 9
  body := .step (.mem (.pushStack 1 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .branch (.brUnconsLen 0 2 3 4 5) [pop 3 4,
      .branch (.brUnconsLen 5 3 6 7 8) [
        .step (.ghost (.castPosVal 9 6 4 false)) <|
        .step (.pure (.const .u8 61) [] 10) <|
        .step (.mem (.put 1 9 3 5 [] none [10] none)) <|
        .step (.pure (.const .u8 17) [] 11) <|
        .step (.mem (.load 1 9 5 [] none [12] none)) <|
        .step (.mem (.store 1 9 5 [] none [11])) <|
        .step (.pure (.alu .add) [11,12] 13) <|
        .step (.mem (.load 1 9 5 [] none [14] none)) <|
        .step (.pure (.alu .add) [13,14] 15) <|
        .step (.mem (.take 1 9 5 6 [] none [16] none)) (pop 6 7),
        pop 3 8]]}

private def feat : Func := {base with
  id := 3,paramCaps := [(0,.feat .avx2)],retCaps := [.feat .avx2],numCaps := 5
  body := .loop [] [0,1] {} [] [(2,.feat .avx2),(3,top)] {} <|
    .call (.extern 0) [] [] [] [] {} {} <|
    .branch (.brHasFeat .avx2 4) [
      .step (.ghost (.dropImm 4)) (.ret [] [2] {}),.ret [] [2] {}]}

private def seeded : Func := {base with
  id := 4,paramCaps := [(0,.feat .avx2)],retCaps := [.feat .avx2],numCaps := 3
  body := .branch (.brHasFeat .avx2 2) [
    .step (.ghost (.dropImm 2)) (.ret [] [0] {}),.ret [] [0] {}]}

private def negativeFeat : Func := {base with
  id := 5,numCaps := 3
  body := .branch (.brHasFeat .avx2 1) [
    .step (.ghost (.dropImm 1)) done,.branch (.brHasFeat .avx2 2) [
      .step (.ghost (.dropImm 2)) done,done]]}

private def concurrent : Prog := {program [host,worker,own,feat,seeded,negativeFeat] with
  hasExtern := true,externs := [{id := 0,sig := signature base}]}

private def sharedCse := concurrent.usesThreads && concurrent.hasExtern && concurrent.usesAtomics &&
  fired concurrent 0 fun
    | .step _ (.step _ (.branch (.brSpawn ..)
        [.step _ (.threadJoin _ _ _ _ _ (.step _ (.call (.extern 0) _ _ _ _ _ _ (.ret [4] ..)))),_])) => true
    | _ => false

private def forwarded := fired concurrent 2 fun
  | .step _ (.branch _ [_,.branch _ [
      .step _ (.step _ (.step (.mem (.put ..)) (.step (.pure ..)
        (.step (.mem (.store ..)) (.step (.pure _ [11,10] 12)
          (.step (.pure _ [12,11] 13) (.step (.ghost (.dropMem 5 6)) _))))))),_]]) => true
  | _ => false

private def division := program [{base with
  paramVals := [(0,word)],retVals := [word],numVals := 4
  body := .branch (.brNz 0 1) [
    .branch (.brNz 0 2) [.step (.pure (.divNz false false) [0,2] 3) (.ret [3] [] {}),
      .ret [0] [] {}],.ret [0] [] {}]}]

private def tamper : Bool := Id.run do
  let f := {base with
    paramVals := [(0,word),(1,word)],retVals := [word],numVals := 2,
    body := .ret [0] [] {}}
  let bad := {f with body := .ret [1] [] {}}
  let p := program [f,roCell (.int .u8)]
  let q := program [bad,roCell (.int .u8)]
  let some ts := collectProgTypes p | return false
  let some us := collectProgTypes q | return false
  let g : StructOpt.World := ⟨p,q,ts,us,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let result := (Replay.validateDraft (program [bad,{roCell (.int .u8) with
    numVals := 3,
    body := .step (.mem (.load 0 1 0 [] none [2] none)) (.ret [2] [0] {})}]) p).val
  return valid p && valid q && valid result && decide (result.lookupFunc? 0 = some f) &&
    decide (result.lookupFunc? 1 ≠ p.lookupFunc? 1) &&
    !(Replay.check g (Replay.checkFuel f bad) false [] (Replay.Start f) (Replay.Start bad)).ok


private def throughJoin : Prog :=
  let f := roCell (.int .u8)
  let cap : C := .mem octet 0 (.var 0) (.var 1) (.read .imm)
  let body := Expr.step (.mem (.load 0 1 0 [] none [2] none)) <|
    .jp 7 [] [(2,cap),(3,top)] {}
      (.step (.mem (.load 0 1 2 [] none [3] none)) (.ret [3] [2] {}))
      (.call (.direct 0) [] [] [] [] {} {} (.jmp 7 [] [0,1] {}))
  program [base,{f with body,numCaps := 4}]

private def lengthTest := program [{base with
  quant := {forallPos := [0,1]},paramVals := [(0,.len 1 (.var 0) (.var 1))],numVals := 4
  body := .branch (.brNz 0 1) [.branch (.brNz 0 2) [done,done],.branch (.brNz 0 3) [done,done]]}]

private def writesEnd : Bool :=
  let s := ({} : Facts).remember 0 1 2 true
  let ro := s.remember 3 4 5
  let i := Instr.mem (.store 8 9 10 [] none [11])
  let ft : FuncTypes := {}
  let t := ro.after ft i
  (t.read 0 1).isNone && (t.read 3 4 == some 5)

def tests : List (String × Bool) := [
  ("immutable across direct call and join",fired throughJoin 1 fun
    | .step _ (.jp _ _ _ _ (.ret [2] ..) (.call (.direct 0) ..)) => true
    | _ => false),
  ("dominated length",singleTest lengthTest), ("write invalidation",writesEnd),
  ("threads and extern",sharedCse),("own put/load, store/load and store/take",forwarded),
  ("feature across loop and extern",fired concurrent 3 fun
    | .loop _ _ _ _ _ _ (.call (.extern _) _ _ _ _ _ _ (.step (.ghost (.dupImm ..)) _)) => true
    | _ => false),
  ("seeded feature",fired concurrent 4 fun
    | .step (.ghost (.dupImm 0 ..)) _ => true
    | _ => false),
  ("negative feature",fired concurrent 5 fun
    | .branch (.brHasFeat ..) [_,.ret ..] => true
    | _ => false),
  ("nz witness alias",fired division 0 fun
    | .branch _ [.step (.pure (.divNz ..) [0,1] 2) _,_] => true
    | _ => false),
  ("tampering and independent fallback",tamper),
  ("LICM",licm), ("static",staticCse),
  ("two slots",onlyReturn untagged [1,0]), ("tag and witness",onlyReturn tagged [0,1,1]),
  ("linear existential repack",linearRepack), ("linear tagged open",linearTagged),
  ("pack slot escape and token mismatch",packGuards),
  ("align alias",fired (aligned 16 (some 16)) 0 fun
    | .step (.ghost (.alignWeaken 2 1 4)) (.ret ..) => true
    | _ => false),
  ("align weaken",fired (aligned 16 (some 32)) 0 fun
    | .step (.ghost (.alignWeaken 2 1 16)) (.step (.ghost (.alignWeaken 3 2 4)) (.ret ..)) => true
    | _ => false),
  ("align one",onlyReturn (aligned 1 none)), ("element alignment",onlyReturn (aligned 8 none)),
  ("positive length",onlyReturn positive), ("dominated nz",singleTest nz),
  ("dominated lt",singleTest (bound true)), ("dominated le",singleTest (bound false)),
  ("scalar helper",cse (.int .u8)), ("SIMD helper",cse (.vec ⟨.v128,.u32⟩))]

def smoke (path : String) : IO Bool := do
  let .ok p := CodecBin.decodeProg (← IO.FS.readBinFile path) | return false
  let q := concMemOptProg p
  let changed := (p.funcs.zip q.funcs).filter fun z => decide (z.1.body ≠ z.2.body)
  IO.println s!"Changed IDs {changed.map fun pair => pair.1.id}"
  IO.println s!"{changed.length}/{p.funcs.length} functions changed, input {valid p}, output {valid q}"
  return valid p && valid q

def main (args : List String) : IO UInt32 := do
  for (label,ok) in tests do
    IO.println s!"{label} {ok}"
  let mut ok := tests.all Prod.snd
  for path in args do
    let pass ← smoke path
    ok := ok && pass
  return if ok then 0 else 1

end LambekSpec.Passes.MemOptTests
