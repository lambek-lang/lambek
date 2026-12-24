import LambekBackend.Native.V3V4
import LambekBackend.Native.ISel

namespace LambekBackend.V3V4Tests
open LambekSpec

private def arches := [ArchId.x86_64,.aarch64]

def pipeline (arch : ArchId) (p : Prog) : Except String MSSAProg := do
  let src := scheduleProg (← selectProg arch p)
  let dst ← allocateProg src
  unless checkSpill src dst do throw "V3 rejected spill insertion"
  unless checkAlloc dst do throw "V4 rejected allocation"
  unless verifySW dst do throw "V4 rejected shrink wrapping"
  return dst

private def both (p : Prog) := arches.all fun arch => (pipeline arch p).toOption.isSome

/-- Check the full optimized program emitted by lambek_extract for LambekZip.Main.runMain. -/
def lambekZip (p : Prog) : Except String (List (ArchId × Nat × Nat × Nat)) := do
  unless p.funcs.length == 194 do throw "expected the full 194-function LambekZip program"
  arches.mapM fun arch => do
    let dst ← pipeline arch p
    let spills := (dst.funcs.map MSSAFunc.spillCount).sum
    let remats := (dst.funcs.flatMap MSSAFunc.alloc).countP fun
      | (_, .remat _) => true
      | _ => false
    return (arch,dst.funcs.length,spills,remats)

private def word : ValTy PoolRef := .bits (.int .u64)
private def base : Func :=
  { id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
    body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (fs : List Func) : Prog :=
  { funcs := fs, main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

private def pressure : Prog :=
  let args := (List.range 32).map fun i => (i,word)
  let outs := List.replicate 34 word
  let g := { base with id := 1, paramVals := args, retVals := outs, numVals := 34
                       body := .step (.pure (.const .u64 7) [] 32) <|
                               .step (.pure (.const .u64 8) [] 33) <| .ret (List.range 34) [] {} }
  let f := { base with paramVals := args, retVals := outs, numVals := 66
                       body := .call (.direct 1) (List.range 32) [] (List.range' 32 34) [] {} {} <|
                         .ret (List.range' 32 34) [] {} }
  program [f,g]

#guard arches.all fun arch => (pipeline arch pressure).toOption.any fun p =>
  p.funcs.all (fun f => f.abi.returnABI == .sret (targetABI arch .fast).sretReg &&
    f.abi.sretBytes == 34*8 && f.spillCount > 0) &&
  p.funcs.any fun f => !(V3.reloads f.spilledExpr).isEmpty

private def leaf : Prog := program [{ base with
  paramVals := [(0,word),(1,word)], retVals := [word], numVals := 3
  body := .step (.pure (.alu .add) [0,1] 2) (.ret [2] [] {}) }]

#guard arches.all fun arch => (pipeline arch leaf).toOption.any fun p =>
  p.funcs.all fun f => f.savedCalleeRegs.isEmpty && f.shrinkWrap == {}

private def early : Prog :=
  let f := { base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 4
    body := .branch (.brNz 0 2) [
      .step (.pure (.alu .add) [0,1] 3) <| .call (.direct 1) [] [] [] [] {} {} (.ret [3] [] {}), .ret [1] [] {}] }
  program [f,{ base with id := 1 }]

#guard arches.all fun arch => (pipeline arch early).toOption.any fun p =>
  p.funcs.head?.any fun f =>
    !f.savedCalleeRegs.isEmpty && f.shrinkWrap.saves.length == 1 &&
    f.shrinkWrap.saves.all (·.1 != 0) && f.shrinkWrap.restores.length == 1

private def changeFirst (p : MSSAProg) (f : MSSAFunc → MSSAFunc) :=
  { p with funcs := p.funcs.modify 0 f }

-- Lower resolves jumps lexically, while MSSASem updates its join table dynamically.
#guard arches.all fun arch => (pipeline arch (program [base])).toOption.any fun p =>
  let nested (j : JoinId) := changeFirst p fun f =>
    let g := { f with body := .jp 0 [] f.body (.jp j [] (.jmp 0 []) (.jmp j [])) }
    { g with spilledExpr := RegAlloc.spillExpr arch g (RegAlloc.homes g) }
  !checkAlloc (nested 0) && checkAlloc (nested 1)

#guard arches.all fun arch => (pipeline arch leaf).toOption.any fun p =>
  let r := (targetABI arch .fast).argGprs.headD (.x86Gpr .rax)
  !checkAlloc (changeFirst p fun f =>
    { f with alloc := f.alloc.map fun (x,l) => (x,if x < 2 then .reg r else l) })

#guard arches.all fun arch => (pipeline arch early).toOption.any fun p =>
  let bad := changeFirst p fun f => { f with shrinkWrap := { f.shrinkWrap with restores := [] } }
  let volatileReg := (targetABI arch .fast).retGprs.headD (.x86Gpr .rax)
  !verifySW bad && !checkAlloc (changeFirst p fun f =>
    { f with alloc := f.alloc.map fun (x,l) => (x,if x == 3 then .reg volatileReg else l) })

#guard arches.all fun arch => (selectProg arch pressure).toOption.any fun q =>
  let src := scheduleProg q
  (allocateProg src).toOption.any fun p =>
    let fake := changeFirst p fun f =>
      { f with spilledExpr := .step (.rematReload 0 (.imm 123)) f.spilledExpr }
    let slot := changeFirst p fun f =>
      { f with spilledExpr := .step (.spillLoad 0 0 .vec .v512) f.spilledExpr }
    let abi := changeFirst p fun f => { f with abi := callABI arch .fast [] [] }
    let forged := changeFirst p fun f => { f with feats := [.avx2] }
    !checkSpill src forged && !checkSpill src fake && !checkSpill src slot && !checkAlloc abi

private def vectors (w : SimdWidth) : Prog :=
  let ty := ValTy.bits (P := PoolRef) (.vec ⟨w,.u64⟩)
  let xs := List.range 36
  program [{ base with paramVals := xs.map fun x => (x,ty)
                       retVals := List.replicate 36 ty, numVals := 36
                       body := .ret xs [] {} }]

#guard arches.all fun arch => (pipeline arch (vectors .v128)).toOption.any fun p =>
  p.funcs.all fun f =>
    f.spillCount == 36 - (targetABI arch .fast).allocVecs.length &&
    f.spillLayout.all (fun (_,off,a) => a == 16 && off % 16 == 0) &&
    (targetABI arch .fast).preserveLow64.all f.savedCalleeRegs.contains

-- XMM, YMM and ZMM views share the same 16 colors. Spilled
-- simultaneous parameters nevertheless occupy full, aligned ZMM slots.
#guard (pipeline .x86_64 (vectors .v512)).toOption.any fun p =>
  p.funcs.all fun f => f.spillCount == 20 &&
    f.spillLayout == (List.range 20).map (fun i => (i,64*i,64))

private def block (arch : ArchId) (ps : MPorts) (cs : List VClass)
    (ops : List CapMachInstr) (xs : List Nat) : CapMachProg :=
  let classes := (cs.map some).toArray
  let abi := callABI arch .fast (ps.map Prod.snd) (RegAlloc.valClasses classes xs)
  let f : CapMachFunc :=
    { id := 0, cc := .fast, abi, params := ps, paramCaps := [], retCaps := []
      caps := #[], classes, numVals := cs.length, roPtrs := [0], depRegs := []
      body := ops.foldr CapMachExpr.step (.ret xs abi) }
  { arch, funcs := [f], statics := [], externs := [], main := 0 }

private def checkedBlock (p : CapMachProg) : Option MSSAFunc := do
  let dst ← (allocateProg p).toOption
  guard (checkSpill p dst && checkAlloc dst && verifySW dst)
  dst.funcs.head?

-- Two distinct literals choose the same arm. A dynamic predecessor
-- retains the dispatcher, with a forwarding edge instead of a cloned body.
private def tagged (arch : ArchId) (mixed : Bool) : CapMachProg :=
  let p := block arch [(0,.gpr),(1,.gpr)] (List.replicate 9 .gpr) [] [0]
  { p with funcs := p.funcs.map fun f => { f with
    body := .jp 17 [(2,.gpr),(3,.gpr),(4,.gpr)]
      (.branch (.testNz 3) [.step (.aluImm .add .u64 1 2 5) (.ret [5] f.abi),.ret [4] f.abi])
      (.branch (.switch 0 2) [
        .step (.movImm 1 6) (.jmp 17 [0,6,6]),
        .step (.movImm 2 7) (.jmp 17 [1,7,7]),
        .step (.movImm 0 8) (.jmp 17 [1,if mixed then 0 else 8,0])]) } }

#guard arches.all fun arch => [false,true].all fun mixed =>
  (checkedBlock (tagged arch mixed)).any fun f =>
    let ds := (RegAlloc.liveness arch f).flatMap RegAlloc.Point.defs
    V3.scopeOK arch f && Verify.unique ds && f.roRemat.isEmpty &&
    f.firstSplit == f.classes.size && (match f.body with
      | .jp a [(x,.gpr)] (.step (.aluImm .add .u64 1 y 5) _)
          (.jp 17 _ (.branch (.testNz 3) [.jmp b [2],_])
            (.branch _ [.jmp u [0],.jmp v [1],.jmp 17 [1,0,0]])) =>
        mixed && x >= 9 && x == y && a == b && u == a && v == a && a != 17
      | .jp b [(z,.gpr)] (.ret [w] _) (.jp a [(x,.gpr)] (.step (.aluImm .add .u64 1 y 5) _)
          (.branch _ [.jmp u [0],.jmp v [1],.jmp t [0]])) =>
        !mixed && x >= 9 && z >= 9 && x == y && z == w && a != b && u == a && v == a && t == b
      | _ => false)

-- Exercise the post-selection constants, including a commuted add and
-- both signs of a residual displacement. A large positive word must not
-- be encoded by a sign-extending imm32.
#guard arches.all fun arch =>
  let p := block arch [(0,.gpr)] (List.replicate 12 .gpr)
    [.movImm 13 1,.aluImm .sub .u64 13 1 2,.alu .add .u64 0 2 3,
     .alu .add .u64 2 0 4,.alu .sub .u64 0 2 5,.alu .sub .u64 0 1 6,
     .alu .add .u64 1 6 7,.aluImm .add .u64 11 6 8,.aluImm .add .u64 16 6 9,
     .movImm (2^31+1) 10,.alu .add .u64 0 10 11] [3,4,5,7,8,9,11]
  (checkedBlock p).any fun f =>
    V3.same f.body (.step (.movReg 0 3) <| .step (.movReg 0 4) <| .step (.movReg 0 5) <|
      .step (.movReg 0 7) <| .step (.aluImm .sub .u64 2 0 8) <| .step (.aluImm .add .u64 3 0 9) <|
      .step (.movImm (2^31+1) 10) <| .step (.alu .add .u64 0 10 11) (.ret [3,4,5,7,8,9,11] f.abi))

-- A dying left operand wins even over an ABI hint for the right operand.
-- If it remains live, choose another free color before the subtrahend.
#guard [false,true].all fun live =>
  let p := block .x86_64 [(0,.gpr),(1,.gpr)] (List.replicate 3 .gpr)
    [.alu .sub .u64 0 1 2] (if live then [0,2] else [2])
  (checkedBlock p).any fun f =>
    let ps := RegAlloc.liveness .x86_64 f
    let a := targetABI .x86_64 .fast
    let facts := RegAlloc.facts f ps
    let ev := RegAlloc.spillFunc a f.classes facts ps
    let colors := ps.foldl (RegAlloc.paint a f.classes facts ev) (Array.replicate 3 none)
    let home := RegAlloc.regAt colors
    f.spillCount == 0 && home 2 != home 1 && (home 2 == home 0) != live

-- The scalar and vector operands split at the header, call and join.
-- The other inputs are forwarded only to the return, one via a copy.
#guard arches.all fun arch => Id.run do
  let cs := List.replicate 7 VClass.gpr ++ [.vec .v128]
  let p := block arch (cs.zipIdx.map Prod.swap) (cs ++ [.gpr,.gpr,.gpr,.vec .v128,.gpr]) [] (List.range 8)
  let [f] := p.funcs | return false
  let a := callABI arch .fast [] []
  let callee := { f with id := 1, params := [], abi := a, body := .ret [] a }
  let p := { p with funcs := [{ f with
    body := .loop [0] [(8,.gpr)] <|
      .jp 0 [(9,.gpr)] (.step (.alu .add .u64 9 1 10) <|
        .step (.simdOp (.bin .xor ⟨.v128,.u8⟩) [7,7] 11 []) <|
        .branch (.testNz 9) [.step (.movReg 2 12) (.ret [9,10,12,3,4,5,6,11] f.abi),.contLoop [10]]) <|
        .branch (.testNz 8) [.call (.direct 1) [] [] a (.jmp 0 [8]),.jmp 0 [8]] },callee] }
  let some g := checkedBlock p | return false
  let ps := RegAlloc.liveness arch g
  let s := RegAlloc.facts g ps
  let some call := ps.find? (·.cross) | return false
  let some header := ps.find? (·.loopKey.isSome) | return false
  let h := RegAlloc.homes g
  let passive := List.range' 2 5
  let copies := call.through.filter (· >= g.firstSplit)
  return (eraseProg p).funcs.all (·.classes.size == 13) && call.through.length == 8 &&
    passive.all header.through.contains && passive.all call.through.contains &&
    copies.length == 3 && copies.all (fun x => (RegAlloc.fact s x).across && RegAlloc.cost s x == 1) &&
    call.through.any (fun x => (RegAlloc.cls g.classes x).bank == .vec) &&
    header.defs.length == 3 &&
    ps.any (fun pt => pt.defs.any fun x => x >= g.firstSplit && !(RegAlloc.fact s x).across &&
      RegAlloc.cost s x >= pt.frequency && pt.depth > 0) &&
    header.defs.all (fun x => !(RegAlloc.fact s x).across && (RegAlloc.regAt h x).isSome)

-- Full-word differences telescope in the machine ring, even when the
-- combined offset crosses zero. A different constant must not cancel.
#guard arches.all fun arch =>
  ([(3,5),(UInt64.ofNat (2^64-1),2)] : List (UInt64 × UInt64)).all fun (i,j) =>
  [false,true].all fun miss =>
    let p := block arch [(0,.gpr),(1,.gpr)] (List.replicate 7 .gpr)
      [.aluImm .sub .u64 (Int.ofNat i.toNat) 0 2,.aluImm .sub .u64 (Int.ofNat j.toNat) 2 3,
       .movImm (i+j+if miss then 1 else 0) 4,.alu .sub .u64 4 1 5,.alu .add .u64 5 3 6] [6]
    (checkedBlock p).any fun f => match f.body with
      | .step (.alu .sub .u64 0 1 6) (.ret [6] _) => !miss
      | .step (.aluImm .sub .u64 _ 0 2) (.step (.aluImm .sub .u64 _ 2 3) _) => miss
      | _ => false

-- A constant product exposed by selection is rematerializable without
-- bases. The low-width ring wraps before the recipe is recorded.
#guard arches.all fun arch =>
  let p := block arch [] [.gpr,.gpr] [.movImm 129 0,.aluImm .mul .u8 2 0 1] [1]
  (checkedBlock p).any fun f =>
    f.roRemat == [(1,.imm 2)] && (RematRecipe.imm 2).bases.isEmpty

#guard Id.run do
  let v := VClass.vec .v512
  let p := block .x86_64 [(0,v),(1,v)] [v,v,v,v,v]
    [.simdOp (.clmul .v512 17) [0,1] 2 [.avx512,.vpclmul],
     .simdOp (.dot4 .v512 true) [0,1] 3 [.avx512],
     .simdOp (.bin .xor ⟨.v512,.u32⟩) [2,3] 4 [.avx512]] [4]
  let some f := checkedBlock p | return false
  return f.spillCount == 0 && f.alloc.all fun
    | (_, .reg (.x86Vec r)) => r.encoding < 16
    | _ => false

-- A dead witness chain may disappear, but an unused operation touching
-- either end of a dependency and the inputs to that operation must stay.
#guard arches.all fun arch =>
  let p := block arch [(0,.gpr)] (List.replicate 6 .gpr)
    [.movImm 9 1,.alu .sub .u64 1 0 2,.movImm 3 3,.movReg 3 4,.movReg 4 5] [0]
  let p := { p with funcs := p.funcs.map fun f => { f with depRegs := [4] } }
  (checkedBlock p).any fun f =>
    V3.same f.body (.step (.movImm 3 3) <| .step (.movReg 3 4) <|
      .step (.movReg 4 5) (.ret [0] f.abi)) && f.roRemat == [(3,.imm 3)]

-- The inner backedge does not bind to the outer loop. The exit join
-- captures one value, while its argument and the backedge use distinct
-- definitions in sibling arms.
#guard arches.all fun arch =>
  let p := block arch [(0,.gpr)] (List.replicate 8 .gpr) [] [0]
  let p := { p with funcs := p.funcs.map fun f => { f with
    body := .loop [0] [(1,.gpr)] <| .step (.aluImm .add .u64 8 1 2) <|
      .jp 0 [(3,.gpr)] (.step (.alu .add .u64 2 3 4) (.ret [4] f.abi)) <|
        .loop [1] [(5,.gpr)] <| .branch (.testNz 5) [
          .step (.aluImm .sub .u64 1 5 6) (.contLoop [6]),
          .step (.movImm 9 7) (.jmp 0 [7])] } }
  (checkedBlock p).any fun f =>
    let ps := RegAlloc.liveness arch f
    ps.countP (·.loopKey.isSome) == 1 && ps.any (·.moves == [(0,1)]) &&
      ps.any (·.moves == [(6,5)]) && ps.any (·.moves == [(7,3)]) &&
      ps.flatMap RegAlloc.Point.defs == [0,1,2,5,6,7,3,4]

private def readAcross (arch : ArchId) (ro dep keep : Bool) :=
  let info : MemInfo := { ptr := 0, align := 16, capDeps := [0] }
  block arch [(0,.gpr)] [.gpr,.vec .v128,.gpr]
    [.loadVec .v128 (.baseDisp 0 16) 1 ro dep info,.allocCell 0 0 1 2]
    (if keep then [0,1] else [1])

-- The base is a live callee-save. No full Q register survives the call.
#guard arches.all fun arch =>
  (checkedBlock (readAcross arch true false true)).any fun f =>
    f.spillCount == 0 && V3.reloads f.spilledExpr == [(1,.roLoadVec .v128 (.baseDisp 0 16))]

#guard arches.all fun arch =>
  [(false,false,true),(true,true,true),(true,false,false)].all fun (ro,dep,keep) =>
    (checkedBlock (readAcross arch ro dep keep)).any fun f =>
      f.spillCount == 1 && f.roRemat.isEmpty && (V3.reloads f.spilledExpr).isEmpty

-- Inline feature loads leave unrelated caller-saved values live.
#guard arches.all fun arch =>
  (checkedBlock (block arch [(0,.gpr)] [.gpr,.gpr] [.hasFeat .ssse3 1] [0,1])).any fun f =>
    (RegAlloc.liveness arch f).all (fun p => !p.cross) &&
    (RegAlloc.regAt (RegAlloc.homes f) 0).any (targetABI arch f.cc).callerSaved.contains

#guard [IntWidth.u8,.u16,.u32,.u64].all fun w =>
  [AluOp.shl,.shr,.sar,.rol,.ror].all fun op =>
    let i := MSSAInstr.alu op w 0 1 2
    let cl := NativeReg.x86Gpr .rcx
    let legacy := RegAlloc.fixed .x86_64 i
    let guarded := RegAlloc.fixed .x86_64 i true
    legacy.inputs == [(1,cl)] && legacy.clobbers == [cl] &&
      if w == .u8 || w == .u16 || op == .rol || op == .ror then
        guarded.inputs == legacy.inputs && guarded.clobbers == legacy.clobbers
      else guarded.inputs.isEmpty && guarded.clobbers.isEmpty

-- Check the greedy choice as well as the final checked Kempe coloring.
private def shiftCountInCl (p : CapMachProg) (count : Nat) : Bool :=
  (checkedBlock p).any fun f =>
    let ps := RegAlloc.liveness .x86_64 f
    let a := targetABI .x86_64 f.cc
    let facts := RegAlloc.facts f ps
    let ev := RegAlloc.spillFunc a f.classes facts ps
    let colors := ps.foldl (RegAlloc.paint a f.classes facts ev) (Array.replicate f.classes.size none)
    let cl := NativeReg.x86Gpr .rcx
    !f.hasBmi2 .x86_64 && RegAlloc.regAt colors count == some cl &&
      RegAlloc.regAt (RegAlloc.homes f) count == some cl

-- All four join parameters compete for the same incoming register.
-- The first three die before the shift and could otherwise take RCX.
#guard
  let p := block .x86_64 [(0,.gpr)] (List.replicate 8 .gpr) [] [0]
  shiftCountInCl { p with funcs := p.funcs.map fun f => { f with
    body := .jp 0 [(1,.gpr),(2,.gpr),(3,.gpr),(4,.gpr)]
      (.step (.alu .add .u64 1 2 5) <| .step (.alu .add .u64 5 3 6) <|
       .step (.alu .shl .u64 6 4 7) (.ret [7] f.abi))
      (.jmp 0 [0,0,0,0]) } } 4

-- The inner count comes from the outer header. Its shift runs one
-- loop level deeper than the incoming parallel copy.
#guard
  let p := block .x86_64 [(0,.gpr),(1,.gpr)] (List.replicate 5 .gpr) [] [0]
  shiftCountInCl { p with funcs := p.funcs.map fun f => { f with
    body := .loop [0] [(2,.gpr)] <| .branch (.testNz 2) [
      .loop [2] [(3,.gpr)] <| .step (.alu .shl .u64 1 3 4) <|
        .branch (.testNz 4) [.contLoop [4],.ret [4] f.abi],
      .contLoop [1]] } } 3

private def constrained (arch : ArchId) :=
  block arch [(0,.gpr),(1,.gpr),(2,.gpr)] (List.replicate 5 .gpr)
    [.divNz false false 0 1 3, .alu .shl .u64 3 1 4] [2,4]

#guard arches.all fun arch => (checkedBlock (constrained arch)).any fun f =>
  let h := RegAlloc.homes f
  (RegAlloc.regAt h 2).any fun r =>
    arch == .aarch64 || ![NativeReg.x86Gpr .rax,.x86Gpr .rdx,.x86Gpr .rcx].contains r

#guard (allocateProg (constrained .x86_64)).toOption.any fun p =>
  !checkAlloc (changeFirst p fun f =>
    { f with alloc := f.alloc.map fun (x,l) => (x,if x == 2 then .reg (.x86Gpr .rdx) else l) })

-- The value used only on the exit edge must survive the call on the
-- other arm, because that arm can continue around the loop.
private def backEdge (arch : ArchId) : CapMachProg :=
  let p := block arch [(0,.gpr),(1,.gpr)] (List.replicate 4 .gpr) [] [0]
  { p with funcs := p.funcs.map fun f =>
      { f with body := .loop [1] [(2,.gpr)] (.branch (.testNz 2) [
          .step (.allocCell 2 2 1 3) (.contLoop [3]),.ret [0] f.abi]) } }

#guard arches.all fun arch => (checkedBlock (backEdge arch)).any fun f =>
  let a := targetABI arch f.cc
  let ps := RegAlloc.liveness arch f
  ps.any (fun pt => pt.cross && pt.through == [0]) &&
    (RegAlloc.regAt (RegAlloc.homes f) 0).any a.calleeSaved.contains

-- The exit join captures 0. Only parameter 2 is tested in the loop.
-- Passive parameters remain live but pay only the entry cost.
private def loopPressure (k : Nat) : Prog :=
  let ds := List.range' 2 k
  let top : CapTy PoolRef := .stackTop 0 0
  program [{ base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := k+2, numCaps := 3
    body := .jp 0 [] [(1,top)] {} (.ret [0] [] {}) <|
      .loop (List.replicate k 1) [0] {} (ds.map (·,word)) [(2,top)] {} <|
        .branch (.brSwitch 2 1) [.jmp 0 [] [2] {},.contLoop ds [2] {}] }]

#guard arches.all fun arch =>
  let k := (targetABI arch .fast).allocGprs.length
  (pipeline arch (loopPressure k)).toOption.any fun p => p.funcs.any fun f =>
    let ps := RegAlloc.liveness arch f
    let s := RegAlloc.facts f ps
    let h := RegAlloc.homes f
    f.spillCount == 1 && (RegAlloc.regAt h 0).isSome && RegAlloc.cost s 0 == 2 &&
      ps.any (fun pt => pt.loopKey.isSome && pt.through == [0] && pt.liveOut.getLast? == some (k+1)) &&
      (RegAlloc.regAt h 2).isSome && RegAlloc.cost s 2 == 11 &&
      (List.range' 3 (k-1)).all (fun x => RegAlloc.cost s x == 1) &&
      ps.any fun pt => pt.backEdge && pt.moves.isEmpty && pt.carried.isEmpty &&
        (List.range' 2 k).all pt.liveIn.contains

-- A repeated source may be passive in one position and active in another.
open RegAlloc in
#guard Id.run do
  let c : Env := ⟨.x86_64,#[some .gpr,some .gpr],2,.nil,some ⟨[(0,.gpr),(1,.gpr)],[]⟩,false⟩
  let .node pt _ := analyze c (.contLoop [0,0])
  let s := addFact #[{},{}] { pt with depth := 1 }
  return pt.moves == [(0,1)] && pt.carried == [0] && pt.uses == [0,0] &&
    cost s 0 == 20 && cost s 1 == 0

-- A common incoming argument forwards the header wire. A single
-- differing arm restores the charge on both sides of the join.
#guard arches.all fun arch => [2,3].all fun last => Id.run do
  let t : CapTy PoolRef := .stackTop 0 0
  let p := program [{ base with
    paramVals := [(0,word),(1,word)], numVals := 5, numCaps := 3
    body := .loop [0,1] [0] {} [(2,word),(3,word)] [(1,t)] {} <|
      .jp 0 [(4,word)] [(2,t)] {} (.contLoop [4,3] [2] {}) <|
        .branch (.brSwitch 3 1) [.jmp 0 [2] [1] {},.jmp 0 [last] [1] {}] }]
  let .ok r := pipeline arch p | return false
  let some f := r.funcs.head? | return false
  let s := RegAlloc.facts f (RegAlloc.liveness arch f)
  return RegAlloc.cost s 2 == (if last == 2 then 1 else 11) &&
    RegAlloc.cost s 4 == (if last == 2 then 10 else 30)

#guard RegAlloc.cost (RegAlloc.addFact #[{}] {
  depth := 2, uses := [0,0], defs := [0], carried := [0] }) 0 == 400

-- A three-vertex path. Swapping only the root would collide with its
-- neighbor. The other end must also change color.
private def exchange (a : TargetABI) :=
  match a.argGprs with
  | r::q::_ =>
    let homes : RegAlloc.Homes := #[some (.reg r),some (.reg q),some (.reg r)]
    let facts : RegAlloc.Facts := #[{ hint := [q] }, {}, {}]
    let ps : List RegAlloc.Point :=
      [{ defs := [0], liveOut := [0] },{ defs := [1], liveOut := [0,1] },
       { defs := [2], liveOut := [1,2] }]
    let h := RegAlloc.kempe a facts homes ps
    [0,1,2].filterMap (RegAlloc.regAt h) == [q,r,q]
  | _ => false

#guard arches.all fun arch => exchange (targetABI arch .fast)

-- Two moves compete for the same color. Start with the back edge, then
-- use the next pass to bring the remaining independent vertex to it.
private def weightedExchange (a : TargetABI) :=
  match a.argGprs with
  | r::q::u::_ =>
    let h : RegAlloc.Homes := #[some (.reg r),some (.reg q),some (.reg u)]
    let ps : List RegAlloc.Point :=
      [{ defs := [0] },{ defs := [1] },{ defs := [2] },
       { moves := [(0,2)] },{ moves := [(0,1)], depth := 1 }]
    let t := RegAlloc.kempe a #[{},{},{}] h ps
    [0,1,2].filterMap (RegAlloc.regAt t) == [q,q,q]
  | _ => false

#guard arches.all fun arch => weightedExchange (targetABI arch .fast)

#guard arches.all fun arch => (pipeline arch leaf).toOption.any fun p =>
  let abi := targetABI arch .fast
  (abi.frameReg :: abi.sretReg :: abi.scratchGprs).all fun r =>
    let bad := changeFirst p fun f =>
      { f with alloc := f.alloc.map fun (x,l) => (x,if x == 0 then .reg r else l) }
    abi.allocGprs.contains r || !checkAlloc bad

-- Regression: brLtIdx shares pre/post/rem across arms; hoisting the branchless
-- split before compare3 guarantees unique MVReg definitions for V1–V4.
private def brLtIdxProg : Prog :=
  let br := Expr.branch (.brLtIdx 4 5 1 2 3 6 7 8 9) [
    .step (.pure .toWord [9] 10) (.ret [10] [] {}),
    .step (.pure .toWord [6] 11) (.ret [11] [] {}),
    .step (.pure .toWord [8] 12) (.step (.pure .toWord [9] 13)
      (.step (.pure (.alu .add) [12, 13] 14) (.ret [14] [] {})))
  ]
  let f : Func := {
    id := 0, paramVals := [], paramCaps := [], retVals := [word], retCaps := []
    numVals := 15, numCaps := 1, numPacks := 0
    body := .step (.mem (.staticPtr 0 1 0 1 0)) <|
      .step (.pure (.const .u64 0) [] 2) <|
      .step (.pure (.const .u64 1) [] 3) <|
      .branch (.brLt 2 1 4) [.branch (.brLt 3 1 5) [br, .ret [2] [] {}], .ret [3] [] {}] }
  { schema := [], packs := [], sigs := [], externs := [], main := 0, funcs := [f]
    statics := [⟨0, 1, .bits (.int .u8) true, [1, 2], []⟩] }

#guard both brLtIdxProg

-- Regression: sret (nine-word return) must not shrink GPR argument registers
-- below Verify.stackArgs's 6-GPR budget, and AArch64 must preserve the 6-GPR
-- stack-argument floor for cross-bank tail calls (8 GPR -> 9 Vec).
private def sretTailProg : Prog :=
  let mainFn : Func :=
    { base with id := 0, retVals := [word], numVals := 9
                body := .call (.direct 1) [] [] (List.range 9) [] {} {} (.ret [8] [] {}) }
  let f : Func :=
    { base with id := 1, retVals := List.replicate 9 word, numVals := 1
                body := .step (.pure (.const .u64 42) [] 0)
                  (.tailCall (.direct 2) [0,0,0,0,0,0] [] {} {}) }
  let g : Func :=
    { base with id := 2, paramVals := (List.range 6).map fun i => (i,word)
                retVals := List.replicate 9 word, numVals := 6
                body := .ret [0,1,2,3,4,5,0,1,5] [] {} }
  program [mainFn,f,g]

private def crossBankTailProg : Prog :=
  let vty : ValTy PoolRef := .bits (.vec ⟨.v128,.u8⟩)
  let mainFn : Func :=
    { base with id := 0, retVals := [word], numVals := 2
                body := .step (.pure (.const .u64 7) [] 0)
                  (.call (.direct 1) (List.replicate 8 0) [] [1] [] {} {} (.ret [1] [] {})) }
  let f : Func :=
    { base with id := 1, paramVals := (List.range 8).map fun i => (i,word)
                retVals := [word], numVals := 10
                body := .step (.pure (.const .u8 3) [] 8)
                  (.step (.pure (.simd (.splat ⟨.v128,.u8⟩)) [8] 9)
                    (.tailCall (.direct 2) (List.replicate 9 9) [] {} {})) }
  let g : Func :=
    { base with id := 2, paramVals := (List.range 9).map fun i => (i,vty)
                retVals := [word], numVals := 10
                body := .step (.pure (.const .u64 1) [] 9) (.ret [9] [] {}) }
  program [mainFn,f,g]

#guard both sretTailProg
#guard both crossBankTailProg

-- Regression: wide v256 vectors occupy one vector ABI slot (matching
-- Verify.stackArgs), never two 128-bit pieces, so 5 v256 args stay in regs.
private def v256TailProg : Prog :=
  let v : ValTy PoolRef := .bits (.vec ⟨.v256,.u64⟩)
  let f : Func :=
    { base with id := 0, retVals := [word], numVals := 2, numCaps := 2
                body := .step (.pure (.const .u64 7) [] 0) <|
                  .branch (.brHasFeat .avx2 1) [
                    .step (.pure (.simd (.splat ⟨.v256,.u64⟩) [1]) [0] 1) <|
                      .step (.ghost (.dropImm 1)) <|
                        .tailCall (.direct 1) [1,1,1,1,1] [] {} {},
                    .ret [0] [] {}] }
  let g : Func :=
    { base with id := 1, paramVals := (List.range 5).map fun i => (i,v)
                retVals := [word], numVals := 6, numCaps := 1
                body := .step (.pure (.const .u64 42) [] 5) (.ret [5] [] {}) }
  program [f,g]

#guard both v256TailProg

-- Regression: chordal spill-slot coloring reuses spill slots across disjoint
-- branch arms so spillCount stays strictly below total spilled SSA values.
private def siblingSpillProg : Prog :=
  let arm := fun (baseId : Nat) =>
    let xs := List.range' baseId 16
    let sum := (List.range' 1 15).foldr (fun k e =>
      .step (.pure (.alu .add) [if k == 1 then baseId else baseId+15+k-1, baseId+k] (baseId+15+k)) e)
      (.ret [baseId+30] [] {})
    xs.foldr (fun i e => .step (.pure (.alu .add) [0,i-baseId+1] i) e) <|
      .call (.direct 1) [] [] [] [] {} {} sum
  let params := (List.range 17).map fun i => (i,word)
  let f : Func :=
    { base with id := 0, paramVals := params, retVals := [word], numVals := 79
                body := .branch (.brSwitch 0 1) [arm 17, arm 48] }
  program [f, { base with id := 1 }]

#guard arches.all fun arch => (pipeline arch siblingSpillProg).toOption.any fun p =>
  p.funcs.head?.any fun f =>
    let spilled := f.alloc.countP fun (_,l) => match l with | .spill .. => true | _ => false
    spilled > 0 && f.spillCount < spilled

-- A clique of simultaneous parameters exhausts each register file. The
-- remaining values must occupy distinct, consecutive four-byte slots.
private def pressure32 (n : Nat) : Prog :=
  let ty : ValTy PoolRef := .bits (.int .u32)
  let xs := List.range n
  let f := { base with paramVals := xs.map fun x => (x,ty)
                       retVals := List.replicate n ty, numVals := n
                       body := .ret xs [] {} }
  { program [f] with wordWidth := .w32 }

private def colors32 (arch : ArchId) (k : Nat) :=
  [0,3].all fun extra =>
    (pipeline arch (pressure32 (k+extra))).toOption.any fun p => p.funcs.head?.any fun f =>
      let regs := f.alloc.filterMap fun | (_, .reg r) => some r | _ => none
      regs.eraseDups.length == k && f.spillCount == extra &&
        f.spillLayout == (List.range extra).map (fun i => (i,4*i,4)) &&
        (extra == 0 || !V3.validSlots .w64 f)

#guard colors32 .armv6 10
#guard colors32 .thumbv8m 10
#guard colors32 .riscv32 23

#guard [ArchId.thumbv8m,.riscv32].all fun arch =>
  let p := block arch [(0,.gpr),(1,.gpr)] [.gpr,.gpr]
    [.atomicWaitEq .u8 (.baseDisp 0 0) 1 { ptr := 0, align := 1, capDeps := [0] }] [0,1]
  (checkedBlock p).any fun f => (RegAlloc.liveness arch f).all (!·.cross)

example (i : MSSAInstr) (bmi : Bool) : RegAlloc.fixed .armv6 i bmi = {} := rfl
example (r s : Bool) (x y d : Nat) :
    RegAlloc.runtimeCall .x86_64 (.divNz r s x y d) = false ∧
    RegAlloc.runtimeCall .armv6 (.divNz r s x y d) = true := ⟨rfl,rfl⟩

#guard
  let p := block .armv6 [(0,.gpr),(1,.gpr)] [.gpr,.gpr,.gpr]
    [.divNz false false 0 1 2] [0,2]
  (checkedBlock p).any fun f => (RegAlloc.liveness .armv6 f).any (·.cross)

end LambekBackend.V3V4Tests
