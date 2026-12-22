import LambekBackend.Native.V5
import LambekBackend.PhysMachineA64

namespace LambekBackend.NativeTests
open LambekSpec

private def arches := [ArchId.x86_64,.aarch64]

private def both (p : Prog) (opt := true) := arches.all fun a =>
  (compileNative a p [] opt).toOption.any fun r => checkPhys a r.allocated r.phys

private def word : ValTy PoolRef := .bits (.int .u64)
private def base : Func :=
  { id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
    body := .ret [] [] {}, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (fs : List Func) : Prog :=
  { funcs := fs, main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

-- A recursive function with a vacuous entry loop and a join in the
-- recursive arm. Only that arm needs to save registers across the calls.
private def recursiveFibFor (ww : WordWidth) : Prog :=
  let word : ValTy PoolRef := .bits (.int ww.intWidth)
  let mainFn := { base with retVals := [word], numVals := 2
                            body := .step (.pure (.const ww.intWidth 10) [] 0) <|
                              .call (.direct 1) [0] [] [1] [] {} {} (.ret [1] [] {}) }
  let f := { base with
    id := 1, paramVals := [(0,word)], retVals := [word], numVals := 13, numCaps := 3
    body := .loop [0] [0] {} [(1,word)] [(1,.stackTop 0 0)] {} <|
      .step (.pure (.const ww.intWidth 2) [] 2) <|
      .step (.pure (.alu .lt) [1,2] 3) <|
      .step (.pure (.unop (.trunc .u8)) [3] 4) <|
      .branch (.brNz 4 5) [.ret [1] [] {},
        .jp 0 [(6,word)] [(2,.stackTop 0 0)] {} (.ret [6] [] {}) <|
          .step (.pure (.const ww.intWidth 1) [] 7) <|
          .step (.pure (.alu .sub) [1,7] 8) <|
          .step (.pure (.alu .sub) [1,2] 9) <|
          .call (.direct 1) [8] [] [10] [] {} {} <|
          .call (.direct 1) [9] [] [11] [] {} {} <|
          .step (.pure (.alu .add) [10,11] 12) (.jmp 0 [12] [1] {})] }
  { program [mainFn,f] with wordWidth := ww, hasRec := true }

def recursiveFib : Prog := recursiveFibFor .w64

#guard arches.all fun a => Id.run do
  let .ok p := compileNative a recursiveFib [] false | return false
  let some f := p.allocated.funcs[1]? | return false
  let some g := p.phys.funcs[1]? | return false
  let ps := RegAlloc.liveness a f
  return !f.shrinkWrap.saves.isEmpty && f.shrinkWrap.saves.all (·.1 != 0) &&
    f.shrinkWrap.restores.length == 1 && ps.all (·.loopKey.isNone) &&
    ps.all (fun pt => !pt.defs.contains 3 && !pt.defs.contains 4) &&
    (V2.trace p.selected).contains (.instr (.movImm 1 5) false) &&
    (V2.trace p.selected).any (fun | .branch (.cmpImm .lt 1 2 .u64 false) 2 => true | _ => false) &&
    !(g.blocks.any fun b => b.code.any fun
      | .x (.jmp ..) | .a (.raw (.b _)) => true
      | _ => false)

-- Only comparisons produce canonical zero or one. A neighboring
-- arithmetic result must still be narrowed.
#guard arches.all fun arch => [AluOp.eq,.lt,.le,.slt,.sle].all fun op =>
  let f := { base with
    paramVals := [(0,word),(1,word)], retVals := [.bits (.int .u16),.bits (.int .u8)], numVals := 6
    body := .step (.pure (.alu op) [0,1] 2) <|
      .step (.pure (.unop (.trunc .u16)) [2] 3) <|
      .step (.pure (.alu .add) [0,1] 4) <|
      .step (.pure (.unop (.trunc .u8)) [4] 5) (.ret [3,5] [] {}) }
  (selectProg arch (program [f])).toOption.any fun p => p.funcs.any fun g =>
    match g.body with
    | .step _ (.step (.movReg 2 3) (.step _ (.step (.unop (.trunc .u8) 4 5) _))) =>
      (V1.bind g.toCapMachHeader (Verify.Table.nil.put 2 ()) [2]).isNone
    | _ => false

-- Distinct ordering events on the two sides of the binder pin layout
-- independently of the replay in V5.
private def orderedJoin : Prog :=
  program [{ base with
    paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync], numCaps := 4
    body := .jp 0 [] [(2,.effect .sync),(3,.stackTop 0 0)] {}
      (.step (.effect (.fence (.mem .storeStore .system) 2 [] [])) (.ret [] [2] {})) <|
      .step (.effect (.fence (.mem .acquire .system) 0 [] [])) (.jmp 0 [] [0,1] {}) }]

#guard (compileNative .aarch64 orderedJoin [] false).toOption.any fun p =>
  V5.regdepZeroBarrier p.allocated p.phys && p.phys.funcs.any fun f =>
    f.blocks.flatMap (fun b => b.code.filterMap V5.observe) == [.fenceIshld,.fenceIshst]

-- The jump-only block 2 disappears before the conditional edge to 3
-- becomes fallthrough. Preserve the dependency marker before the pair.
private def backEdge (a : ArchId) (test jump expected : NativeInstr) : Bool :=
  let blocks := NativeLower.forwardJumps 7 [
    ⟨0,[.align16]⟩,⟨1,[.dep [1] [2],test,jump]⟩,⟨2,[jump]⟩,⟨3,[.align16]⟩]
  match blocks with
  | [_,⟨1,[.dep [1] [2],i]⟩,⟨3,_⟩] => V5.sameInstr a i expected
  | _ => false

#guard backEdge .x86_64 (.x (.jcc .ge (7,3))) (.x (.jmp (7,0))) (.x (.jcc .lt (7,0)))
#guard backEdge .aarch64 (.a (.symCond .cs (.label 3))) (.a (.symBranch false (.label 0)))
  (.a (.symCond .cc (.label 0)))
#guard [false,true].all fun nz =>
  backEdge .aarch64 (.a (.symCbz .w64 nz (.reg .x4) (.label 3))) (.a (.symBranch false (.label 0)))
    (.a (.symCbz .w64 (!nz) (.reg .x4) (.label 0)))

-- Executable with --no-opt. k counts value arms, followed by default.
private def switchProbeFor (ww : WordWidth) (k : Nat) (key : UInt64) : Prog :=
  let word : ValTy PoolRef := .bits (.int ww.intWidth)
  let arms := (List.range (k+1)).map fun i =>
    Expr.step (.pure (.const ww.intWidth (UInt64.ofNat (31+i))) [] (i+1)) (.ret [i+1] [] {})
  let f := { base with
    retVals := [word], numVals := k+2
    body := .step (.pure (.const ww.intWidth key) [] 0) (.branch (.brSwitch 0 k) arms) }
  { program [f] with wordWidth := ww }

def switchProbe (k : Nat) (key : UInt64) : Prog := switchProbeFor .w64 k key

private def checkedCode (a : ArchId) (p : Prog) : Option (List NativeInstr) := do
  let r ← (compileNative a p [] false).toOption
  guard (checkPhys a r.allocated r.phys)
  if a == .aarch64 then guard (V5.zeroLSE r.phys && V5.regdepZeroBarrier r.allocated r.phys)
  return (← r.phys.funcs.head?).blocks.flatMap (·.code)

#guard arches.all fun a => [3,4,12,20].all fun k =>
  [0,k/2,k-1,k,k+1,2^64-1].all fun key =>
    (checkedCode a (switchProbe k (UInt64.ofNat key))).any fun xs =>
      let targets := (List.range' 1 k).map fun i => (0,i)
      let dispatch := xs.dropWhile fun
        | .x (.cmpImm ..) | .a (.raw (.subsImm ..)) => false
        | _ => true
      match dispatch with
      | .x (.cmpImm _ n)::.x (.jcc .ge d)::.x (.jmpTable _ ts)::_ =>
        n == Int.ofNat k && d == (0,k+1) && ts == targets
      | .a (.raw (.subsImm _ _ _ n _))::.a (.raw (.bCond .cs _))::.aJmpTable _ ts::_ =>
        n == k && ts == targets
      | _ => false

-- Keep five caller-saved values live. Return their sum (15) plus the
-- feature bit. The true arm also forces table and mask linking together.
def featureProbe (feat : IsaFeat) : Prog :=
  let sum := fun (d : Nat) (e : Expr) =>
    (List.range 4).foldr (fun i body =>
      .step (.pure (.alu .add) [if i == 0 then 0 else d+i-1,i+1] (d+i)) body) e
  let yes := Expr.step (.ghost (.dropImm 1)) <| sum 5 <|
    .step (.pure (.alu .add) [8,0] 9) <|
      -- The adds fold constants into immediates. Separate return uses
      -- keep all five constants live across the feature test.
      .branch (.brSwitch 0 4) [.ret [1] [] {},.ret [9] [] {},.ret [2] [] {},.ret [3] [] {},.ret [4] [] {}]
  let body := (List.range 5).foldr (fun i e =>
    Expr.step (.pure (.const .u64 (UInt64.ofNat (i+1))) [] i) e) <|
      .branch (.brHasFeat feat 1) [yes,sum 10 (.ret [13] [] {})]
  program [{ base with retVals := [word], numVals := 14, numCaps := 2, body }]

#guard arches.all fun a => [IsaFeat.cx16,.avx2,.pclmul,.neon,.popcnt,.avx512,.vpclmul,.vnni].all fun feat =>
  (checkedCode a (featureProbe feat)).any fun xs =>
    let bit := isaFeatBit feat
    let body := xs.drop 5
    if a == .x86_64 && feat == .neon then
      body.head?.any (fun | .xv (.xor32 _) => true | _ => false)
    else match body with
    | .xFeatLoad r::.xv (.andImm32 s 1)::_ => bit == 0 && r == s
    | .xFeatLoad r::.xv (.shiftImm .shr .u64 s n ..)::.xv (.andImm32 t 1)::_ =>
      r == s && r == t && n.toNat == bit
    | .aFeatLoad r::.a (.raw (.ubfm .w64 (.reg s) (.reg t) lo hi))::
        .a (.raw (.cbz .w64 (.reg v) _))::_ =>
      r == s && r == t && r == v && lo == bit && hi == bit
    | _ => false

#guard [X86Reg.rax,.r8,.r11].all fun r =>
  V5.sameInstr .x86_64 (.xFeatLoad r) (.xFeatLoad r)

-- Forward chains through both branch forms and tables, even when the
-- destination begins with a zero-byte event. Leave a cycle executable.
open NativeLower in
#guard (match forwardJumps 7 [
    ⟨0,[.x (.jcc .eq (7,1)),.x (.jmpTable .rcx [(7,1),(7,2)])]⟩,
    ⟨1,[.x (.jmp (7,2))]⟩,⟨2,[.x (.jmp (7,3))]⟩,
    ⟨3,[.dep [1] [2],.x (.jmp (7,4))]⟩,
    ⟨4,[.x (.jmp (7,5))]⟩,⟨5,[.x (.jmp (7,4))]⟩] with
  | [⟨0,[.x (.jcc .eq (7,3)),.x (.jmpTable .rcx [(7,3),(7,3)])]⟩,
     ⟨3,[.dep [1] [2]]⟩,⟨k,[.x (.jmp (7,t))]⟩] => k == t
  | _ => false)

open NativeLower in
#guard (match forwardJumps 7 [
    ⟨0,[.a (.symCbz .w64 false (.reg .x0) (.label 1)),.a (.symCond .eq (.label 2)),
        .aJmpTable .x0 [(7,2)]]⟩,
    ⟨1,[.a (.symBranch false (.label 3))]⟩,⟨2,[.a (.symBranch false (.label 1))]⟩,
    ⟨3,[.barrier (.mem .acquire .system),.a (.symBranch false (.label 3))]⟩] with
  | [⟨0,[.a (.symCbz _ _ _ (.label 3)),.a (.symCond .eq (.label 3)),.aJmpTable _ [(7,3)]]⟩,
     ⟨3,[.barrier _,.a (.symBranch false (.label 3))]⟩] => true
  | _ => false)

private def tableBounds (a : ArchId) (target : PC) :=
  let ts := [(7,0),target]
  let i := if a == .x86_64 then NativeInstr.x (.jmpTable .rcx ts) else .aJmpTable .x1 ts
  V5.bounds a ⟨7,⟨0,16,[],false⟩,[⟨0,[i]⟩]⟩

#guard arches.all fun a =>
  tableBounds a (7,0) && !tableBounds a (7,1) && !tableBounds a (8,0)

-- The two multiword sequences put CBZ exactly one word beyond its
-- positive range. Relaxation must invert it and branch over >1 MiB.
def longDispatch (key : Nat) : Except String NativeFunc := do
  let result := fun n => [NativeLower.raw (.movz .w64 (.reg .x0) n 0),NativeLower.raw (.ret .x30)]
  let blocks ← Phys.relax [
    ⟨0,[.a (.raw (.movz .w64 (.reg .x0) key 0)),.a (.symCbz .w64 false (.reg .x0) (.label 2)),
        .aFeatLoad .x2,.aJmpTable .x0 [(0,2),(0,3)]]⟩,
    ⟨1,List.replicate 262136 (.a (.raw .yield))⟩,⟨2,result 41⟩,⟨3,result 42⟩]
  return ⟨0,⟨0,16,[],false⟩,blocks⟩

#guard (longDispatch 1).toOption.any fun f =>
  V5.bounds .aarch64 f && f.blocks.head?.any fun b =>
    match b.code with
    | [_, .a (.raw (.cbnz .w64 (.reg .x0) 2)), .a (.raw (.b 262144)),
       .aFeatLoad .x2, .aJmpTable .x0 _] => true
    | _ => false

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

#guard both pressure false

-- A wide call followed by a simultaneous edge copy forces spills on both
-- targets. Coalesced homes need no staging alongside the result area.
def overlayProbe : Prog :=
  let ids := List.range 34
  let ds := List.range' 34 34
  let outs := List.replicate 34 word
  let worker := { base with id := 1, numVals := 34, retVals := outs
                            body := ids.foldr (fun i e =>
                              .step (.pure (.const .u64 (UInt64.ofNat (42+i))) [] i) e)
                              (.ret ids [] {}) }
  let caller := { base with numVals := 68, numCaps := 2, retVals := outs
                            body := .jp 0 (ids.map (·,word)) [(1,.stackTop 0 0)] {} (.ret ids [] {}) <|
                              .call (.direct 1) [] [] ds [] {} {} (.jmp 0 ds [0] {}) }
  program [caller,worker]

open NativeLower in
#guard arches.all fun a => Id.run do
  let .ok p := compileNative a overlayProbe [] false | return false
  let some f := p.allocated.funcs.head? | return false
  let some r := (plan p.allocated).1.head? | return false
  let .ok fr := frame a f r | return false
  let h := RegAlloc.homes f
  let spilled := (List.range' 34 34).countP fun x => (RegAlloc.regAt h x).isNone
  return r.packet == 0 && r.results == 272 && 0 < spilled && spilled < 34 &&
    r.stage == 0 && fr.stage == fr.result && V5.frameOK a fr.spec &&
    fr.spec.slots.getLast? == some ⟨fr.result,272,16⟩ &&
    fr.spec.bytes == alignUp (fr.result+272) 16

-- One backedge with 33 live payloads. Swap payload k with the last,
-- then return the sum of the first 32 minus the last (561 - 2*k).
-- k = 33 is the identity, 32 swaps spills, 1 exchanges a register and spill.
def spillLoop (k : Nat) : Prog :=
  let ids := List.range 34
  let ps := ids.map fun i => (34+i,word)
  let back := ids.map fun i =>
    if i == 0 then 162 else if i == k then 67 else if i == 33 then 34+k else 34+i
  -- Give the first 31 payloads four actual reads apiece. This keeps
  -- the swapped tail colder than the prefix even with passive backedges.
  let value := fun i => if i < 32 then 67+2*i else 34+i
  let sum := (List.range' 2 32).foldr (fun i e =>
    Expr.step (.pure (.alu (if i == 33 then .sub else .add))
      [if i == 2 then value 1 else 127+i,value i] (128+i)) e) (.ret [161] [] {})
  let finish := (List.range' 1 31).foldr (fun i e =>
    let x := 34+i
    Expr.step (.pure (.alu .or) [x,x] (value i-1)) <|
      .step (.pure (.select .u64) [x,x,value i-1] (value i)) e) sum
  let body := ids.foldr (fun i e =>
    Expr.step (.pure (.const .u64 (UInt64.ofNat (max 1 i))) [] i) e) <|
    .loop ids [0] {} ps [(1,.stackTop 0 0)] {} <|
      .branch (.brSwitch 34 1) [finish,
        .step (.pure (.const .u64 0) [] 162) (.contLoop back [1] {})]
  program [{ base with retVals := [word], numVals := 163, numCaps := 2, body }]

open NativeLower in
private def checkSpillLoop (a : ArchId) (k : Nat) : Bool := Id.run do
  let .ok p := compileNative a (spillLoop k) [] false | return false
  let some f := p.allocated.funcs.head? | return false
  let some g := p.phys.funcs.head? | return false
  let some b := g.blocks.getLast? | return false
  let some r := (plan p.allocated).1.head? | return false
  let .ok fr := frame a f r | return false
  let h := RegAlloc.homes f
  let some (AllocLoc.spill j ..) := h[67]?.join | return false
  let some y := fr.spills[j]? | return false
  let copy := fun i n => slot false (scratch a) i ++ slot true (scratch a) n
  let expected : Code ← match k,h[34+k]?.join with
    | 33,_ => pure []
    | 32,some (.spill i ..) => do
      let some x := fr.spills[i]? | return false
      pure (copy x fr.stage ++ copy y x ++ copy fr.stage y)
    | 1,some (.reg x) =>
      pure (copy y fr.stage ++ slot true x y ++ slot false x fr.stage)
    | _,_ => return false
  -- Exclude the two counter instructions and the final branch.
  let actual := (b.code.drop 2).dropLast
  return V5.frameOK a g.frame && r.stage == (if k == 33 then 0 else 8) &&
    b.code.length == expected.length+3 &&
    (actual.zip expected).all fun (i,j) => V5.sameInstr a i j

#guard arches.all fun a => [33,32,1].all (checkSpillLoop a)

-- Both slots are free at the new definition. Prefer the backedge partner
-- in slot 1 over slot 0, unless that partner is still live.
open RegAlloc in
#guard [false,true].all fun busy =>
  let cs : Classes := Array.replicate 3 (some .gpr)
  let ps : List Point := [{ defs := [0,1] }, { defs := [2], liveOut := if busy then [1,2] else [2] },
    { uses := [2], moves := [(2,1)], carried := [2] }]
  let s := ps.foldl addFact (Array.replicate 3 {})
  let hs := assignHomes .w64 cs s ps (Array.replicate 3 none)
  hs.lookup 1 == some (.spill 1 .gpr) && hs.lookup 2 == some (.spill (if busy then 0 else 1) .gpr)

-- Calling and spawning the same nine-word worker exercises both wrappers.
-- The main function also returns indirectly, through startup.
def workerProbe : Prog :=
  let outs := List.replicate 9 word
  let worker := { base with id := 1, paramVals := [(0,word)], numVals := 1, retVals := outs
                            body := .ret (List.replicate 9 0) [] {} }
  let caller := { base with
    paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync], numCaps := 3
    numVals := 20, retVals := outs
    body := .step (.pure (.const .u64 42) [] 0) <|
      .call (.direct 1) [0] [] (List.range' 1 9) [] {} {} <|
        .branch (.brSpawn 1 [9] [] 0 0 10 2 {}) [
          .threadJoin 10 2 (List.range' 11 9) [] {} (.ret (List.range' 11 9) [0] {}),
          .ret (List.replicate 9 0) [0] {}] }
  program [caller,worker]

open NativeLower in
#guard arches.all fun a => Id.run do
  let .ok p := compileNative a workerProbe [] false | return false
  let some f := p.allocated.funcs.head? | return false
  let some r := (plan p.allocated).1.head? | return false
  let .ok fr := frame a f r | return false
  let [_,_,child,entry] := p.phys.funcs | return false
  let link := if a == .aarch64 then 8 else 0
  let wrapper := fun (g : NativeFunc) (live : Nat) =>
    V5.frameOK a g.frame && g.frame.slots.getLast?.any fun s =>
      s.size == 72 && s.offset >= live && (live == 0 || g.frame.slots.head? == some ⟨0,live,16⟩)
  return r.results == 72 && r.packet == 72 && fr.result == fr.packet &&
    fr.spec.slots.contains ⟨fr.packet,72,16⟩ && wrapper child (8+link) && wrapper entry link

-- Fix the homes to force a register cycle and two captures of the same
-- dependent vector read. The register and immediate bypass staging on spawn.
open NativeLower in
private def vectorScratch (a : ArchId) (w : SimdWidth) : Bool := Id.run do
  let abi := targetABI a .fast
  let b::_ := abi.argGprs | return false
  let x::y::z::_ := abi.retVecs | return false
  let v := VClass.vec w
  let n := w.byteSize
  let xs := [0,1,1,4]
  let f : MSSAFunc := {
    id := 0, cc := .fast, abi := callABI a .fast [] [], params := [], numVals := 6
    classes := #[some .gpr,some v,some v,some v,some .gpr,some v], depRegs := [], roRemat := []
    alloc := [(0,.reg b),(1,.remat (.roLoadVec w (.baseDisp 0 0))),
              (2,.reg y),(3,.reg x),(4,.remat (.imm 7)),(5,.reg z)]
    body := .spawn 1 xs 0 .trap .trap, spilledExpr := .trap }
  let h := RegAlloc.homes f
  let call := callABI a .fast [] (List.replicate 9 .gpr)
  let r := needs a f.classes h (Needs.call {} a call) f.body
  let .ok fr := frame a f r | return false
  let c : Ctx := ⟨a,f,abi,fr,h,#[],[],[(1,2)],[],[],[],false,[],false⟩
  let .ok code := receive c [2,3] [.reg x v,.reg y v] .sp | return false
  let .ok copy := mov x y w | return false
  let expected := slot true x fr.vecTemp w ++ copy ++ slot false y fr.vecTemp w
  let .ok send := sendValues c xs (packetSlots a.wordWidth [.gpr,v,v,.gpr] fr.packet) .sp | return false
  -- The edge captures the indexed read, swaps x and y through one
  -- disjoint slot, then overwrites the address register with a constant.
  let ps := [(2,v),(3,v),(5,v),(0,VClass.gpr)]
  let args := [3,2,1,4]
  let .ok edge := edgeMoves c args ps | return false
  let .ok capture := toMem c 1 .sp (fr.stage+n) v | return false
  let .ok moveY := mov y x w | return false
  let permutation := capture ++ slot false z (fr.stage+n) w ++ slot true y fr.stage w ++
    moveY ++ slot false x fr.stage w ++ literal b 7
  let tmp := if a == .x86_64 then NativeReg.x86Vec .xmm15 else .a64Vec .v31
  let containsStore := fun off => (slot true tmp off w).all fun i => send.any (V5.sameInstr a i)
  return V5.frameOK a fr.spec && r.stage == 2*n && r.packet == 16+2*n &&
    fr.temp+64 <= fr.packet && fr.packet == fr.result && fr.packet+max 72 r.packet <= fr.stage &&
    fr.stage+2*n <= fr.vecTemp && fr.spec.slots.getLast? == some ⟨fr.vecTemp,n,n⟩ &&
    containsStore fr.temp && containsStore fr.stage && containsStore (fr.stage+n) &&
    code.length == expected.length && (code.zip expected).all (fun (i,j) => V5.sameInstr a i j) &&
    (needs a f.classes h {} (.jp 0 ps .trap (.jmp 0 args))).stage == 2*n &&
    edge.length == permutation.length && (edge.zip permutation).all (fun (i,j) => V5.sameInstr a i j) &&
    (needs a f.classes h {} (.ret (List.replicate 9 4) call)).stage == 8

#guard [SimdWidth.v128,.v256,.v512].all (vectorScratch .x86_64)
#guard vectorScratch .aarch64 .v128

def brLtIdxProg (x y : UInt64) : Prog :=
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
      .step (.pure (.const .u64 x) [] 2) <|
      .step (.pure (.const .u64 y) [] 3) <|
      .branch (.brLt 2 1 4) [.branch (.brLt 3 1 5) [br, .ret [2] [] {}], .ret [3] [] {}] }
  { schema := [], packs := [], sigs := [], externs := [], main := 0, funcs := [f]
    statics := [⟨0, 1, .bits (.int .u8) true, List.replicate 8 0, []⟩] }

#guard both (brLtIdxProg 0 1) false

-- Two sequential scopes followed by sibling scopes. The largest size
-- and alignment come from different sites. Both arms return their length.
def stackColors (key : UInt64) : Prog :=
  program [{ base with
    retVals := [word], numVals := 15, numCaps := 17
    body := .step (.pure (.const .u64 key) [] 0) <|
      .step (.mem (.pushStack 16 8 0 0 1 1 1 2 3 0 1 2 3)) <|
      .step (.mem (.popStack 2 1 2 3 4)) <|
      .step (.mem (.pushStack 32 32 1 2 3 2 4 5 6 4 5 6 7)) <|
      .step (.mem (.popStack 5 5 6 7 8)) <|
      .branch (.brSwitch 0 1) [
        .step (.mem (.pushStack 64 8 2 4 5 3 7 8 9 8 9 10 11)) <|
          .step (.mem (.popStack 8 9 10 11 12)) <|
          .step (.pure .toWord [7] 10) (.ret [10] [] {}),
        .step (.mem (.pushStack 48 16 2 4 5 3 11 12 13 8 13 14 15)) <|
          .step (.mem (.popStack 12 13 14 15 16)) <|
          .step (.pure .toWord [11] 14) (.ret [14] [] {})] }]

#guard arches.all fun a => [0,1].all fun key => Option.isSome do
  let r ← (compileNative a (stackColors key) [] false).toOption
  let [f] := r.phys.funcs | none
  let colors := (V2.trace r.selected).filterMap fun
    | .instr (.stackAlloc k ..) _ => some k
    | _ => none
  guard (colors == [0,0,0,0] && V5.frameOK a f.frame && f.frame.bytes == 64 &&
    f.frame.slots == [⟨0,64,32⟩])

private def sliceProbe (take : Bool) : Prog :=
  let test := if take then NarrowCond.brTakeBytes 1 3 2 3 4 else .brLt 2 1 3
  let d := if take then 4 else 3
  let f := { base with
    retVals := [word], numVals := d+3
    body := .step (.mem (.staticPtr 0 1 0 1 0)) <|
      .step (.pure (.const .u64 2) [] 2) <|
      .branch test [.step (.pure .toWord [d] (d+1)) (.ret [d+1] [] {}),
        .step (.pure (.const .u64 99) [] (d+2)) (.ret [d+2] [] {})] }
  { program [f] with statics := [⟨0,1,.bits (.int .u8) true,List.replicate 8 0,[]⟩] }

-- A word, its index or cut, and the prefix length share one register.
-- brNz on the prefix binds only a proof. The final toWord still defines a register.
private def prefixProbe (strict : Bool) : Prog :=
  let cond := if strict then NarrowCond.brLt 2 1 3 else .brLe 2 1 3
  let split := if strict then MemOp.splitIdxPos 4 5 6 2 3 3 1 else .splitCut 4 5 2 3 1
  let d := if strict then 7 else 6
  let fail := Expr.ret [2] [] {}
  let f := { base with
    retVals := [word], numVals := d+2
    body := .step (.mem (.staticPtr 0 1 0 1 0)) <|
      .step (.pure (.const .u64 2) [] 2) <|
      .branch cond [.step (.mem split) <|
        .branch (.brNz 4 d) [.step (.pure .toWord [4] (d+1)) (.ret [d+1] [] {}),fail],fail] }
  { program [f] with statics := [⟨0,1,.bits (.int .u8) true,List.replicate 8 0,[]⟩] }

#guard arches.all fun a => [false,true].all fun strict =>
  [[],[(0,[0,0],0)]].all fun plan =>
    (compileNative a (prefixProbe strict) [] false plan).toOption.any fun r =>
      let trace := V2.trace r.selected
      let moves := trace.filterMap fun
        | .instr (.movReg x d) _ => some (x,d)
        | _ => none
      moves == [(2,if strict then 8 else 7)] && trace.contains (.branch (.testNz 2) 2)

-- A narrow integer still materializes its nz witness. Only a full word
-- may be used directly as the divisor, including on a certified path.
#guard arches.all fun a => [IntWidth.u8,.u16,.u32,.u64].all fun w =>
  let p := program [{ base with
    paramVals := [(0,word)], numVals := 4, retVals := [word]
    body := .step (.pure (.const w 7) [] 1) <|
      .branch (.brNz 1 2) [
        .step (.pure (.divNz false false) [0,2] 3) (.ret [3] [] {}),.ret [0] [] {}] }]
  [[],[(0,[0],0)]].all fun plan =>
    (compileNative a p [] false plan).toOption.any fun r =>
      let trace := V2.trace r.selected
      trace.contains (.instr (.movReg 1 2) false) == (w != .u64) &&
        trace.contains (.instr (ISel.constantDiv .w64 7 false false 0 3) false)

-- Tag 1 and payload 42 occupy adjacent bytes. Only the payload may load.
private def taggedProbe : Prog :=
  let layout : ContainerLayout := ⟨2,1,.tag 0 .u8,
    [⟨[],[(1,1)]⟩,⟨[⟨1,.bits (.int .u8) true⟩],[]⟩],0⟩
  let fail := Expr.ret [0] [] {}
  let f := { base with
    retVals := [word], numVals := 13, numCaps := 2
    body := .step (.pure (.const .u64 99) [] 0) <|
      .step (.mem (.staticPtr 1 2 0 1 0)) <|
      .branch (.brUnconsLen 2 2 3 4 5) [fail,
        .step (.mem (.oneLen 6 4)) <|
        .step (.mem (.ptrSplit 7 8 2 1 6 5)) <|
        .step (.ghost (.staticCap 1)) <|
        .branch (.brMatch 0 7 4 1 (.pool [[],[(9,10)]])) [
          .step (.ghost (.dropImm 1)) fail,
          .step (.mem (.load 9 10 1 [] none [11])) <|
            .step (.ghost (.dropImm 1)) <|
            .step (.pure .toWord [11] 12) (.ret [12] [] {})]] }
  { program [f] with schema := [(0,layout)], statics := [⟨0,1,.data 0,[1,42],[]⟩] }

private def neonProbe : Prog :=
  program [{ base with
    retVals := [word], numVals := 2, numCaps := 2
    body := .branch (.brHasFeat .neon 1) [
      .step (.ghost (.dropImm 1)) <| .step (.pure (.const .u64 7) [] 0) (.ret [0] [] {}),
      .step (.pure (.const .u64 9) [] 1) (.ret [1] [] {})] }]

def certProbes (a : ArchId) : List (String × Prog × CertLivePlan) :=
  let idx := fun (x y : UInt64) (i : Nat) =>
    ("brLtIdx" ++ toString i,brLtIdxProg x y,[(0,[0,0,0],0),(0,[0,0,0,0],0),(0,[0,0,0,0,0],i)])
  [("brLt",sliceProbe false,[(0,[0,0],0)]),
   ("brTakeBytes",sliceProbe true,[(0,[0,0],0)]),
   ("brMatch",taggedProbe,[(0,[0,0],1),(0,[0,0,1,0,0,0],1)]),
   ("brHasFeat",neonProbe,[(0,[],if a == .aarch64 then 0 else 1)]),
   idx 2 6 0,idx 3 3 1,idx 6 2 2]

-- Restrict the entire validated block to data movement, arithmetic and
-- return. The match has exactly one byte load, from payload offset 1.
private def straightOp : NativeInstr → Bool
  | .x (.movReg ..) | .xv (.movImm32 ..) | .x (.alu .add ..) | .x (.alu .sub ..)
  | .xv (.aluImm64 .sub ..) | .x .ret
  | .a (.raw (.movz ..)) | .a (.raw (.orrReg ..)) | .a (.raw (.addReg ..))
  | .a (.raw (.subReg ..)) | .a (.raw (.subImm ..)) | .a (.raw (.ret ..)) => true
  | _ => false

private def payloadOnly : List NativeInstr → Bool
  | [.x (.leaRipStatic _ 0 1),.x (.loadMem .u8 _ _ 0),.x .ret]
  | [.a (.symAdrp _ (.static 0 1)),.a (.symAddLo12 _ _ (.static 0 1)),
     .a (.raw (.ldrUoff .b8 _ _ 0)),.a (.raw (.ret ..))] => true
  | _ => false

#guard arches.all fun a => (certProbes a).all fun (name,p,cert) => Option.isSome do
  let r ← (compileNative a p [] false cert).toOption
  let [f] := r.phys.funcs | none
  let [b] := f.blocks | none
  guard (checkPhys a r.allocated r.phys && r.scheduled.certLive == cert)
  guard (!(V2.trace r.selected).any fun
    | .branch .. | .instr (.hasFeat ..) _ | .instr (.select ..) _ | .instr (.alu .lt ..) _ => true
    | _ => false)
  guard (if name == "brMatch" then payloadOnly b.code else b.code.all straightOp)

-- Reverse distinct parameters through a tail call and a normal return.
-- Fold the results as hexadecimal digits so ordering mistakes are visible.
private def returnProgFor (ww : WordWidth) (n : Nat) : Prog :=
  let word : ValTy PoolRef := .bits (.int ww.intWidth)
  let ids := List.range n
  let ps := ids.map fun i => (i,word)
  let ts := List.replicate n word
  let expected := ids.reverse.foldl (fun acc i => 16*acc+i+1) 0
  let check := Expr.step (.pure (.const ww.intWidth (UInt64.ofNat (expected % ww.maxAddr))) [] (4*n-1)) <|
    .step (.pure (.alu .eq) [4*n-2,4*n-1] (4*n)) (.ret [4*n] [] {})
  let fold := ids.tail.foldr (fun i e =>
    let d := 2*n+2*i
    let prev := if i == 1 then n else d-2
    .step (.pure (.alu .mul) [prev,2*n] (d-1)) <|
      .step (.pure (.alu .add) [d-1,n+i] d) e) check
  let mainFn : Func :=
    { base with retVals := [word], numVals := 4*n+1
                body := ids.foldr (fun i e => .step (.pure (.const ww.intWidth (UInt64.ofNat (i+1))) [] i) e) <|
                  .call (.direct 1) ids [] (List.range' n n) [] {} {} <|
                  .step (.pure (.const ww.intWidth 16) [] (2*n)) fold }
  let f : Func :=
    { base with id := 1, paramVals := ps, retVals := ts, numVals := n
                body := .tailCall (.direct 2) ids [] {} {} }
  let g : Func :=
    { base with id := 2, paramVals := ps, retVals := ts, numVals := n, body := .ret ids.reverse [] {} }
  { program [mainFn,f,g] with wordWidth := ww }

def returnProg (n : Nat) : Prog := returnProgFor .w64 n

private def sretTailProg := returnProg 9

#guard [3,5,7,8,9].all fun n => arches.all fun a =>
  (compileNative a (returnProg n) [] false).toOption.any fun r =>
    let limit := if a == .x86_64 then 7 else 8
    (r.allocated.funcs.drop 1).all fun f =>
      f.abi.returnABI == (if n ≤ limit then .direct else .sret (targetABI a .fast).sretReg) &&
      f.abi.sretBytes == (if n ≤ limit then 0 else n*8)

-- Fill both direct return banks at once. Sum 1..7 and four splats
-- of 1..4 (two lanes each) after the caller receives all eleven values.
private def mixedReturns : Prog :=
  let sh : SimdShape := ⟨.v128,.u64⟩
  let ts := List.replicate 7 word ++ List.replicate 4 (.bits (.vec sh))
  let mainFn : Func :=
    { base with retVals := [word], numVals := 27
                body := .call (.direct 1) [] [] (List.range 11) [] {} {} <|
                  (List.range 4).foldr (fun i e =>
                    .step (.pure (.simd (.hsum sh)) [7+i] (11+i)) e) <|
                  ((List.range' 1 6 ++ List.range' 11 4).zipIdx.foldr (fun (x,i) e =>
                    .step (.pure (.alu .add) [if i == 0 then 0 else 14+i,x] (15+i)) e) <|
                    .step (.pure (.const .u64 48) [] 25) <|
                    .step (.pure (.alu .eq) [24,25] 26) (.ret [26] [] {})) }
  let f := { base with id := 1, retVals := ts, body := .tailCall (.direct 2) [] [] {} {} }
  let g : Func :=
    { base with id := 2, retVals := ts, numVals := 11
                body := (List.range 7).foldr (fun i e =>
                  .step (.pure (.const .u64 (UInt64.ofNat (i+1))) [] i) e) <|
                  (List.range 4).foldr (fun i e =>
                    .step (.pure (.simd (.splat sh)) [i] (7+i)) e) (.ret (List.range 11) [] {}) }
  program [mainFn,f,g]

#guard both mixedReturns false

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

#guard both sretTailProg false
#guard both crossBankTailProg false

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

#guard both v256TailProg false

private def simd := program [{ base with
  numVals := 8, numCaps := 2, retVals := [word]
  body := .step (.pure (.const .u8 5) [] 0) <|
    .step (.pure (.simd (.splat ⟨.v128,.u8⟩)) [0] 1) <|
    .step (.pure (.simd (.permute .v128)) [1,1] 2) <|
    .step (.pure (.simd (.dot4 .v128 false)) [1,2] 3) <|
    .branch (.brHasFeat .pclmul 1) [
      .step (.pure (.simd (.bitcast ⟨.v128,.u32⟩ ⟨.v128,.u64⟩)) [3] 4) <|
      .step (.pure (.simd (.clmul .v128 0) [1]) [4,4] 5) <|
      .step (.ghost (.dropImm 1)) <|
      .step (.pure (.simd (.extract ⟨.v128,.u64⟩ 0)) [5] 6) (.ret [6] [] {}),
      .step (.pure (.simd (.bitmask ⟨.v128,.u32⟩)) [3] 7) (.ret [7] [] {})] }]
#guard both simd false

private def laneOps : Prog :=
  let sh : SimdShape := ⟨.v128,.u8⟩
  program [{ base with numVals := 13, retVals := [word]
                       body := .step (.pure (.const .u8 3) [] 0) <|
                         .step (.pure (.const .u64 1) [] 1) <|
                         .step (.pure (.simd (.splat sh)) [0] 2) <|
                         .step (.pure (.simd (.shift .shl sh)) [2,1] 3) <|
                         .step (.pure (.simd (.insert sh 2)) [3,0] 4) <|
                         .step (.pure (.simd (.alignr .v128 1)) [4,2] 5) <|
                         .step (.pure (.simd (.widen .v128 .u8 true false)) [5] 6) <|
                         .step (.pure (.simd (.narrow .v128 .u16 (some false))) [6,6] 7) <|
                         .step (.pure (.simd (.bin .add sh)) [7,2] 8) <|
                         .step (.pure (.simd (.select .v128)) [2,8,7] 9) <|
                         .step (.pure (.simd (.hsum sh)) [9] 10) <|
                         .step (.pure .toWord [10] 11) <|
                         .step (.pure (.simd (.bitmask sh)) [9] 12) (.ret [11] [] {}) }]

#guard both laneOps false

-- Executable scalar-reference fixtures. Each program returns one iff every
-- comparison succeeds. Compile with --no-opt so the instructions stay live.
private abbrev Build := StateM (Array Instr)

private def emit (op : PureOp) (args : List Nat := []) : Build Nat := do
  let d := (← get).size + 1
  modify (·.push (.pure op args d))
  return d

private def vec (op : SimdOp) (args : List Nat) : Build Nat :=
  emit (.simd op (if op.inputShape.width == .v256 then [1] else [])) args

private def checkWord (ok x : Nat) (v : UInt64) : Build Nat := do
  let got ← emit .toWord [x]
  let eq ← emit (.alu .eq) [got,← emit (.const .u64 v)]
  emit (.alu .and) [ok,eq]

private def probe (wide : Bool) (build : Build Nat) : Prog :=
  let (ok,code) := build.run #[]
  let ret := Expr.ret [ok] [] {}
  let body := code.toList.foldr Expr.step (if wide then .step (.ghost (.dropImm 1)) ret else ret)
  program [{ base with retVals := [word], numVals := code.size+1, numCaps := if wide then 2 else 1
                       body := .step (.pure (.const .u64 0) [] 0) <|
                         if wide then .branch (.brHasFeat .avx2 1) [body,.ret [0] [] {}] else body }]

private def makeVec (sh : SimdShape) (values : List UInt64) : Build Nat := do
  let mut x ← vec (.splat sh) [← emit (.const sh.lane 0)]
  for (v,i) in values.zipIdx do
    x ← vec (.insert sh i) [x,← emit (.const sh.lane v)]
  return x

private def checkVec (ok : Nat) (sh : SimdShape) (x : Nat) (expected : Option (List UInt64)) :
    Build Nat := do
  let some values := expected | return 0
  let mut ok := ok
  for (v,i) in values.zipIdx do
    ok ← checkWord ok (← vec (.extract sh i) [x]) v
  return ok

def laneProbe (width : SimdWidth) (w : IntWidth) := probe (width == .v256) do
  let sh : SimdShape := ⟨width,w⟩
  let vs := (List.range sh.laneCount).map fun i => UInt64.ofNat (2^w.bitWidth-1-17*i)
  let x ← makeVec sh vs
  let ok ← checkVec (← emit (.const .u64 1)) sh x (some vs)
  let some sum := simdHsum sh vs | return 0
  checkWord ok (← vec (.hsum sh) [x]) sum

private def makeBytes (w : SimdWidth) (vs : List UInt64) : Build Nat := do
  let q : SimdShape := ⟨w,.u64⟩
  let some words := simdBitcast ⟨w,.u8⟩ q vs | return 0
  vec (.bitcast q ⟨w,.u8⟩) [← makeVec q words]

private def checkBytes (ok : Nat) (w : SimdWidth) (x : Nat) (vs : Option (List UInt64)) : Build Nat := do
  let q : SimdShape := ⟨w,.u64⟩
  checkVec ok q (← vec (.bitcast ⟨w,.u8⟩ q) [x]) (vs.bind (simdBitcast ⟨w,.u8⟩ q))

def dotProbe (signed : Bool) := probe true do
  let a := (List.range 32).map fun i => UInt64.ofNat (255-5*i)
  let b := (List.range 32).map fun i => UInt64.ofNat ((128+73*i)%256)
  let d ← vec (.dot4 .v256 signed) [← makeBytes .v256 a,← makeBytes .v256 b]
  checkVec (← emit (.const .u64 1)) ⟨.v256,.u32⟩ d (simdDot4 .v256 signed a b)

def permuteProbe (block : Nat) := probe false do
  let a := (List.range 16).map fun i => UInt64.ofNat (i+11)
  let b := (List.range 16).map fun i => UInt64.ofNat (16*block+i)
  let d ← vec (.permute .v128) [← makeBytes .v128 a,← makeBytes .v128 b]
  checkBytes (← emit (.const .u64 1)) .v128 d (simdPermute .v128 a b)

def alignProbe (w : SimdWidth) (i : Nat) := probe (w == .v256) do
  let a := (List.range w.byteSize).map UInt64.ofNat
  let b := (List.range w.byteSize).map fun j => UInt64.ofNat (255-j)
  let d ← vec (.alignr w i) [← makeBytes w a,← makeBytes w b]
  checkBytes (← emit (.const .u64 1)) w d (simdAlignr w i a b)

def aluProbe (w : IntWidth) := probe false do
  let x := w.trunc64 0xabcdef01876543f1
  let r ← emit (.const w x)
  let mut ok ← emit (.const .u64 1)
  for (op,k) in ([(.mul,0),(.mul,1),(.mul,3),(.mul,5),(.mul,9),(.mul,37),(.mul,64),
      (.and,0),(.or,0),(.xor,0),(.shl,0),(.shr,0),(.sar,0),(.and,0xffffffff),(.add,99),(.sub,0x7fffffff),(.or,0x80000000),
      (.xor,0xffffffff80000000),(.shl,67),(.shr,65),(.sar,68),(.rol,63),(.ror,32)] :
      List (AluOp × UInt64)) do
    let d ← emit (.alu op) [r,← emit (.const w (w.trunc64 k))]
    ok ← checkWord ok d (evalAluOp op w x k)
  return ok

def divProbe (rem signed : Bool) (divisor : UInt64 := 7) : Prog :=
  let x := 0xfedcba9876543210
  let d := if signed then 0xfffffffffffffff9 else divisor
  program [{ base with retVals := [word], numVals := 6
                       body := .step (.pure (.const .u64 x) [] 0) <|
                         .step (.pure (.const .u64 d) [] 1) <|
                         .branch (.brNz 1 2) [
                           .step (.pure (.divNz rem signed) [0,2] 3) <|
                           .step (.pure (.const .u64 (evalDivNz .w64 rem signed x d)) [] 4) <|
                           .step (.pure (.alu .eq) [3,4] 5) (.ret [5] [] {}),
                           .ret [1] [] {}] }]

-- Each execution probe returns one. Use the high bit of an 8-bit
-- signed operand so a word-wide unsigned comparison gives the wrong arm.
def cmpProbe (switch : Bool) (w : IntWidth) (op : AluOp) (x y : UInt64) : Prog :=
  let truth := (evalAluOp op w x y).toNat == 1
  let arm := fun i b => Expr.step (.pure (.const .u64 (if b == truth then 1 else 0)) [] i)
    (.ret [i] [] {})
  let branch := if switch then Expr.branch (.brSwitch 3 1) [arm 4 false,arm 5 true]
    else .branch (.brNz 3 4) [arm 5 true,arm 6 false]
  program [{ base with retVals := [word], numVals := if switch then 6 else 7
                       body := .step (.pure (.const w x) [] 0) <|
                         .step (.pure (.const w y) [] 1) <|
                         .step (.pure (.alu op) [0,1] 2) <|
                         .step (.pure (.unop (.trunc .u8)) [2] 3) branch }]

def maskProbe (mask value : UInt64) : Prog :=
  let zero := mask.toNat &&& value.toNat == 0
  let arm := fun i b => Expr.step (.pure (.const .u64 (if b == zero then 1 else 0)) [] i)
    (.ret [i] [] {})
  program [{ base with retVals := [word], numVals := 7
                       body := .step (.pure (.const .u64 value) [] 0) <|
                         .step (.pure (.const .u64 mask) [] 1) <|
                         .step (.pure (.alu .and) [0,1] 2) <|
                         .step (.pure (.const .u64 0) [] 3) <|
                         .step (.pure (.alu .eq) [2,3] 4) <|
                         .branch (.brSwitch 4 1) [arm 5 false,arm 6 true] }]

-- Keep fifteen vectors live across the first horizontal reduction.
-- Every high half matters to the eventual sum.
def pressureProbe := probe true do
  let sh : SimdShape := ⟨.v256,.u32⟩
  let mut vs := []
  for i in List.range 16 do
    let x ← vec (.splat sh) [← emit (.const .u32 (UInt64.ofNat (i+1)))]
    vs := x::vs
  let mut acc ← emit (.const .u32 0)
  for x in vs do
    acc ← emit (.alu .add) [acc,← vec (.hsum sh) [x]]
  checkWord (← emit (.const .u64 1)) acc (8*136)

def avxCallProbe : Prog :=
  let sh : SimdShape := ⟨.v256,.u64⟩
  let f := { base with numVals := 4, numCaps := 2, retVals := [word]
                       body := .step (.pure (.const .u64 1) [] 0) <|
                         .branch (.brHasFeat .avx2 1) [
                           .step (.pure (.simd (.splat sh) [1]) [0] 1) <|
                           .step (.pure (.simd (.extract sh 3) [1]) [1] 2) <|
                           .step (.ghost (.dropImm 1)) <|
                           .call (.direct 1) [2] [] [3] [] {} {} (.ret [3] [] {}),
                           .ret [0] [] {}] }
  let g := { base with id := 1, numVals := 1, paramVals := [(0,word)], retVals := [word]
                       body := .ret [0] [] {} }
  program [f,g]

def regProbe : Prog :=
  let f := { base with numVals := 3, retVals := [word]
                       body := .step (.pure (.const .u8 128) [] 0) <|
                         .step (.pure (.const .u8 1) [] 1) <|
                         .call (.direct 1) [0,1] [] [2] [] {} {} (.ret [2] [] {}) }
  let g := { base with id := 1, numVals := 5, retVals := [word]
                       paramVals := [(0,.bits (.int .u8)),(1,.bits (.int .u8))]
                       body := .step (.pure (.alu .slt) [0,1] 2) <|
                         .branch (.brSwitch 2 1) [
                           .step (.pure (.const .u64 0) [] 3) (.ret [3] [] {}),
                           .step (.pure (.const .u64 1) [] 4) (.ret [4] [] {})] }
  program [f,g]

def scalarProbes : List Prog :=
  [regProbe] ++
  [false,true].flatMap (fun rem => [1,8,4294967296,0x8000000000000000].map (fun d => divProbe rem false d)) ++
  [false,true].flatMap (fun sw => [AluOp.eq,.lt,.le,.slt,.sle].flatMap fun op =>
    [cmpProbe sw .u8 op 128 1,cmpProbe sw .u16 op 0 0xffff]) ++
  [8,0x8000000000000000,0x3c].flatMap fun m => [maskProbe m m,maskProbe m 0]

def probes : List Prog :=
  scalarProbes ++ [pressureProbe,avxCallProbe,dotProbe true,dotProbe false,mixedReturns] ++ (List.range 16).map permuteProbe ++
  [SimdWidth.v128,.v256].flatMap (fun w =>
    [laneProbe w .u32,laneProbe w .u64] ++
    (if w == .v128 then [1,15] else [1,15,16,17,31]).map (alignProbe w)) ++
  [IntWidth.u8,.u16,.u32,.u64].map aluProbe ++
  [false,true].flatMap fun rem => [divProbe rem true,divProbe rem false]

#guard probes.all fun p => (compileNative .x86_64 p [] false).toOption.isSome

-- A scalar fallback would also produce correct values. Require packed code
-- for both aliases and a fresh destination, including high register numbers.
#guard [SimdOp.dot4 .v256 true,.dot4 .v256 false,.permute .v128,
        .alignr .v128 7,.alignr .v256 19].all fun op =>
  [X86Xmm.xmm15,.xmm14,.xmm13].all fun d =>
    (NativeLower.packed op [.x86Vec .xmm15,.x86Vec .xmm14] (.x86Vec d) 0).any fun code =>
      !code.isEmpty && code.all fun i => V5.sameInstr .x86_64 i i

#guard [SimdWidth.v128,.v256,.v512].all fun width => [IntWidth.u32,.u64].all fun w =>
  let sh : SimdShape := ⟨width,w⟩
  let x := NativeReg.x86Vec .xmm15
  let y := NativeReg.x86Gpr .r9
  (NativeLower.packed (.hsum sh) [x] y 0).isSome &&
  (List.range sh.laneCount).all fun i =>
    (NativeLower.packed (.extract sh i) [x] y 0).isSome &&
    (NativeLower.packed (.insert sh i) [x,y] x 0).isSome &&
    (NativeLower.packed (.insert sh i) [x,y] (.x86Vec .xmm14) 0).isSome

open NativeLower in
#guard (match literal (.x86Gpr .rcx) 0, literal (.x86Gpr .r8) 0xffffffff,
              literal (.x86Gpr .rax) (2^32) with
  | [.xv (.xor32 .rcx)], [.xv (.movImm32 .r8 0xffffffff)], [.x (.movImm .rax 4294967296)] => true
  | _,_,_ => false)

open NativeLower in
#guard (match xaluImm .and .u64 .rax .rcx 0xffffffff, xaluImm .xor .u64 .rax .rax (2^64-1),
              xaluImm .ror .u32 .rax .rax 63, xaluImm .add .u64 .rax .rax 0x80000000 with
  | some [.x (.movReg .rax .rcx),.xv (.andImm32 .rax 0xffffffff)],
    some [.xv (.aluImm64 .xor .rax 0xffffffff)], some [.xv (.shiftImm .ror .u32 .rax 31 ..)],none => true
  | _,_,_,_ => false)

#guard (compileNative .x86_64 (divProbe false true) [] false).toOption.any fun r =>
  let xs := r.phys.funcs.flatMap fun f => f.blocks.flatMap (·.code)
  (xs.filter fun | .xv (.shiftImm ..) => true | _ => false).length == 3

private def alignmentProbe (n : Nat) := program [{ base with
  numVals := 4, numCaps := 6
  body := .step (.mem (.pushStack 16 8 0 0 1 1 0 1 2 0 1 2 3)) <|
    .branch (.brAligned 1 n 3) [
      .step (.mem (.popStack 1 1 2 3 4)) (.ret [] [] {}),
      .step (.mem (.popStack 1 1 2 3 5)) (.ret [] [] {})] }]

#guard arches.all fun a => [1,4,32,4294967296].all fun n =>
  (compileNative a (alignmentProbe n) [] false).toOption.any fun r =>
    let q := if n ≤ 8 then MachCond.always else .aligned 1 n
    let code := r.phys.funcs.flatMap fun f => f.blocks.flatMap (·.code)
    ((V2.trace r.selected).contains (.branch q 2) == (a == .x86_64 || n > 8)) &&
      code.countP (fun | .xv (.testImm32 ..) | .av (.tstImm ..) => true | _ => false) ==
        (if n ≤ 8 then 0 else 1)

#guard arches.all fun a => [false,true].all fun sw =>
  (compileNative a (cmpProbe sw .u8 .slt 128 1) [] false).toOption.any fun r =>
    (V2.trace r.selected).contains (.branch (.cmpImm .slt 0 1 .u8) 2)

-- A false backedge falls through. The conditional jump to the return
-- must therefore use the original comparison, including signed narrow ops.
private def loopCmp (op : AluOp) (imm : Bool) : Prog :=
  let byte : ValTy PoolRef := .bits (.int .u8)
  program [{ base with
    paramVals := [(0,byte),(1,byte)], retVals := [byte], numVals := 6, numCaps := 2
    body := .loop [0] [0] {} [(2,byte)] [(1,.stackTop 0 0)] {} <|
      .step (.pure (.const .u8 128) [] 3) <|
      .step (.pure (.alu op) [2,if imm then 3 else 1] 4) <|
      .branch (.brSwitch 4 1) [
        .step (.pure (.alu .add) [2,1] 5) (.contLoop [5] [1] {}),.ret [2] [] {}] }]

-- The upper bound must fit, including the endpoint. Keep a real truncation
-- one bit beyond it, and keep the scalar x86 replay structural in both cases.
#guard arches.all fun a => [47,48].all fun n =>
  let p := program [{ base with
    paramVals := [(0,word)], retVals := [.bits (.int .u16)], numVals := 4
    body := .step (.pure (.const .u64 n) [] 1) <|
      .step (.pure (.alu .shr) [0,1] 2) <|
      .step (.pure (.unop (.trunc .u16)) [2] 3) (.ret [3] [] {}) }]
  (selectProg a p).toOption.any fun s =>
    let fits := a == .aarch64 && n == 48
    let i := if fits then CapMachInstr.movReg 2 3 else .unop (.trunc .u16) 2 3
    (V2.trace s).contains (.instr i false)

-- A vector puts x86 outside scalar replay. An explicit branch plan still
-- requires the original instruction on both architectures.
#guard arches.all fun a =>
  let p := program [{ base with
    paramVals := [(0,word),(1,.bits (.vec ⟨.v128,.u8⟩))]
    retVals := [.bits (.int .u16)], numVals := 5
    body := .step (.pure (.const .u64 48) [] 2) <|
      .step (.pure (.alu .shr) [0,2] 3) <|
      .step (.pure (.unop (.trunc .u16)) [3] 4) <|
      .branch (.brSwitch 2 1) [.ret [4] [] {},.ret [4] [] {}] }]
  let has := fun dead cert i => (selectProg a p dead cert).toOption.any fun s =>
    (V2.trace s).contains (.instr i false)
  has [] [] (.movReg 3 4) &&
    has [(0,0,0)] [] (.unop (.trunc .u16) 3 4) &&
    has [] [(0,[0,0,0],1)] (.unop (.trunc .u16) 3 4)

-- A low mask is redundant at the inclusive range endpoint. Otherwise
-- select a nondestructive narrow projection only on vector-capable x86.
#guard arches.all fun a => [IntWidth.u8,.u16,.u32].all fun w =>
  [false,true].all fun bounded => [false,true].all fun commute =>
    let shift := 64 - w.bitWidth - (if bounded then 0 else 1)
    let p := program [{ base with
      paramVals := [(0,word),(1,.bits (.vec ⟨.v128,.u8⟩))], retVals := [word], numVals := 6
      body := .step (.pure (.const .u64 (UInt64.ofNat shift)) [] 2) <|
        .step (.pure (.alu .shr) [0,2] 3) <|
        .step (.pure (.const .u64 w.mask) [] 4) <|
        .step (.pure (.alu .and) (if commute then [4,3] else [3,4]) 5) (.ret [5] [] {}) }]
    (compileNative a p [] false).toOption.any fun r =>
      let expected := if bounded then CapMachInstr.movReg 3 5
        else if a == .x86_64 then .unop (.trunc w) 3 5
        else .aluImm .and .u64 w.mask.toNat 3 5
      (V2.trace r.selected).contains (.instr expected false) && checkPhys a r.allocated r.phys

-- Entry projection needs both exclusive masked use and a closed
-- feedback range. Returning the raw wire or feeding a wider word blocks it.
#guard arches.all fun a => [false,true].all fun raw => [false,true].all fun wide =>
  let p := program [{ base with
    paramVals := [(0,word),(1,word),(2,.bits (.vec ⟨.v128,.u8⟩))]
    retVals := [word], numVals := 7, numCaps := 2
    body := .step (.pure (.const .u64 31) [] 3) <|
      .loop [0] [0] {} [(4,word)] [(1,.stackTop 0 0)] {} <|
      .step (.pure (.alu .and) [4,3] 5) <|
      .step (.pure (.alu .and) [3,1] 6) <|
      .branch (.brSwitch 1 1) [.ret [if raw then 4 else 5] [] {},
        .contLoop [if wide then 1 else 6] [1] {}] }]
  (compileNative a p [] false).toOption.any fun r =>
    let t := V2.trace r.selected
    let slide := !raw && !wide
    t.contains (.instr (.aluImm .and .u64 31 0 7) false) == slide &&
      t.contains (.instr (.movReg 4 5) false) == slide && checkPhys a r.allocated r.phys

-- Scalar x86 replay retains the low mask even on an already bounded word.
#guard Id.run do
  let p := program [{ base with
    paramVals := [(0,word)], retVals := [word], numVals := 5
    body := .step (.pure (.const .u64 60) [] 1) <|
      .step (.pure (.alu .shr) [0,1] 2) <|
      .step (.pure (.const .u64 255) [] 3) <|
      .step (.pure (.alu .and) [2,3] 4) <|
      .branch (.brSwitch 1 1) [.ret [0] [] {},.ret [4] [] {}] }]
  let .ok r := compileNative .x86_64 p [] false | return false
  let t := V2.trace r.selected
  return t.contains (.instr (.aluImm .and .u64 255 2 4) false) &&
    t.contains (.branch (.switch 1 1) 2)

-- Only complement a predicate. A general integer xor and a predicate
-- with a second consumer both have to materialize their result.
#guard arches.all fun a => [AluOp.eq,.add].all fun op => [false,true].all fun shared =>
  let p := program [{ base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 5
    body := .step (.pure (.const .u64 1) [] 2) <|
      .step (.pure (.alu op) [0,1] 3) <|
      .step (.pure (.alu .xor) [3,2] 4) <|
      .branch (.brSwitch 4 1) [.ret [if shared then 4 else 0] [] {},.ret [1] [] {}] }]
  (selectProg a p).toOption.any fun s =>
    let fused := a == .aarch64 && op == .eq && !shared
    let t := V2.trace s
    t.contains (.branch (.cmpReg .eq 0 1 .u64 false) 2) == fused &&
      t.contains (.branch (.switch 4 1) 2) != fused &&
      (t.filterMap fun | .ret xs _ => some xs | _ => none) == [[if shared then 4 else 0],[1]]

-- Both arms jump to the same join, but only one selects the back edge.
#guard arches.all fun a => [false,true].all fun rev =>
  let jump := fun i => Expr.jmp 0 [i] [1] {}
  let p := program [{ base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 8, numCaps := 3
    body := .loop [0] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
      .step (.pure (.const .u64 0) [] 3) <|
      .step (.pure (.const .u64 1) [] 4) <|
      .jp 0 [(5,word)] [(2,.stackTop 0 0)] {}
        (.step (.pure (.alu .eq) [5,4] 6) <|
          .branch (.brSwitch 6 1) [.ret [2] [] {},.contLoop [2] [2] {}]) <|
      .step (.pure (.alu .lt) [2,1] 7) <|
      .branch (.brSwitch 7 1) (if rev then [jump 3,jump 4] else [jump 4,jump 3]) }]
  (selectProg a p).toOption.any fun s =>
    (V2.trace s).contains (.branch (.cmpReg .lt 2 1 .u64 (a == .aarch64 && !rev)) 2)

-- The two incoming tags select disjoint payloads. Validate all the way
-- through the physical layout while scalar erasure retains the dispatch.
#guard arches.all fun a => Id.run do
  let p := program [{ base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 7, numCaps := 2
    body := .jp 2 [(2,word),(3,word),(4,word)] [(1,.stackTop 0 0)] {}
      (.branch (.brSwitch 2 1) [.ret [3] [] {},.ret [4] [] {}]) <|
      .branch (.brSwitch 0 1) [
        .step (.pure (.const .u64 0) [] 5) (.jmp 2 [5,0,5] [0] {}),
        .step (.pure (.const .u64 1) [] 6) (.jmp 2 [6,6,1] [0] {})] }]
  let .ok r := compileNative a p [] false | return false
  let [f] := r.allocated.funcs | return false
  let [raw] := (eraseProg r.scheduled).funcs | return false
  return f.specialized && f.roRemat.isEmpty && !raw.specialized &&
    checkSpill r.scheduled r.allocated && checkAlloc r.allocated && verifySW r.allocated &&
    checkPhys a r.allocated r.phys

-- A recurrence under another loop binder cannot bias the outer comparison.
#guard arches.all fun a =>
  let p := program [{ base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 5, numCaps := 3
    body := .loop [0] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
      .step (.pure (.alu .lt) [2,1] 3) <|
      .branch (.brSwitch 3 1) [
        .loop [2] [1] {} [(4,word)] [(2,.stackTop 0 0)] {} (.contLoop [4] [2] {}),
        .ret [2] [] {}] }]
  (selectProg a p).toOption.any fun s =>
    (V2.trace s).contains (.branch (.cmpReg .lt 2 1 .u64 false) 2)

-- Masking feeds maskTest under cmpImm eq 0, never cmpReg/cmpImm under brNz
-- even after O1b erases an unused brNz witness.
#guard arches.all fun a => [false,true].all fun imm =>
  let p := program [{ base with
    paramVals := [(0,word),(1,word)], retVals := [word], numVals := 5, numCaps := 1
    body := .step (.pure (.const .u64 1) [] 2) <|
      .step (.pure (.alu .and) [0,if imm then 2 else 1] 3) <|
      .branch (.brNz 3 4) [.ret [0] [] {},.ret [1] [] {}] }]
  (compileNative a p [] false).isOk

#guard arches.all fun a => [false,true].all fun imm =>
  [(AluOp.eq,CondCode.eq,A64Cond.eq),(.lt,.lt,.cc),(.le,.le,.ls),
   (.slt,.slt,.lt),(.sle,.sle,.le)].all fun (op,x,k) =>
    (checkedCode a (loopCmp op imm)).any fun code => code.any fun
      | .x (.jcc c _) => c == x
      | .a (.raw (.bCond c _)) => c == k
      | _ => false

#guard arches.all fun a => [8,0x8000000000000000,0x3c].all fun m =>
  (checkedCode a (maskProbe m m)).any fun code => code.any fun
    | .xv (.btImm _ bit _) => m.toNat == 2^bit.toNat
    | .xv (.testImm32 _ mask) => mask.toNat == m.toNat && m.toNat == 0x3c
    | .av (.tstImm ..) => true
    | _ => false

open NativeLower in
#guard (match magicDiv 0 8 0 3 false false (.x86Gpr .rax) (.x86Gpr .rax),
              magicDiv 0 8 0 3 true false (.x86Gpr .rax) (.x86Gpr .rax),
              magicDiv 0 1 0 0 false false (.x86Gpr .rax) (.x86Gpr .rax),
              magicDiv 0 1 0 0 true false (.x86Gpr .rax) (.x86Gpr .rax) with
  | .ok [.xv (.shiftImm .shr .u64 .rax 3 ..)],.ok [.xv (.andImm32 .rax 7)],
    .ok [],.ok [.xv (.andImm32 .rax 0)] => true
  | _,_,_,_ => false)

open NativeLower in
#guard [false,true].all fun wr =>
  let x := indexed wr (.x86Vec .xmm2) (.x86Gpr .rcx) (.x86Gpr .r12) 4 16 .u64 (some .v256)
  let a := indexed wr (.a64Vec .v2) (.a64Gpr .x1) (.a64Gpr .x2) 16 0 .u64 (some .v128)
  x.any (fun xs => xs.length == 1 && xs.all (fun i => V5.sameInstr .x86_64 i i)) &&
    a.any (fun xs => xs.length == 1 && xs.all (fun i => V5.sameInstr .aarch64 i i)) &&
    (indexed wr (.x86Gpr .rax) (.x86Gpr .rcx) (.x86Gpr .rsp) 1 0 .u64 none).isNone &&
    (indexed wr (.a64Gpr .x0) (.a64Gpr .x1) (.a64Gpr .x2) 4 0 .u64 none).isNone

open NativeLower in
#guard [false,true].all fun live =>
  let vs := if live then [(NativeReg.x86Vec .xmm15,SimdWidth.v256)] else []
  (packed (.dot4 .v256 false) [.x86Vec .xmm0,.x86Vec .xmm1] (.x86Vec .xmm2) 0 vs).any fun code =>
    code.countP (fun | .x (.storeVec .v256 ..) | .x (.loadVec .v256 ..) => true | _ => false) ==
      (if live then 2 else 0)

#guard [laneProbe .v256 .u32,laneProbe .v256 .u64,dotProbe true].all fun p =>
  (checkedCode .x86_64 p).any fun code =>
    code.countP (fun | .xv .vzeroupper => true | _ => false) == 1 &&
    code.all fun
      | .xv (.shiftImm ..) | .xv (.movImm32 ..) | .xv (.andImm32 ..) | .xv (.xor32 ..) | .xv (.aluImm64 ..) => true
      | .xv v => (encodeVecX86 v).head?.any fun b => b == 0xc4 || b == 0xc5
      | .x (.storeVec ..) | .x (.loadVec ..) | .x (.movXmm ..) => false
      | _ => true

#guard arches.all fun a =>
  (compileNative a regProbe [] false).toOption.any fun r =>
    (V2.trace r.selected).contains (.branch (.cmpReg .slt 0 1 .u8) 2)

#guard (checkedCode .x86_64 avxCallProbe).any fun code =>
  (code.zip code.tail).any (fun | (.xv .vzeroupper,.x (.callDirect 1)) => true | _ => false) &&
    code.countP (fun | .xv .vzeroupper => true | _ => false) == 2

#guard (checkedCode .x86_64 (divProbe false false)).any fun code =>
  code.any (fun | .xv (.mul64NoPush ..) => true | _ => false) &&
    !code.any (fun | .x (.pushReg .rdx) | .x (.popReg .rdx) => true | _ => false)

private def rejects (a : ArchId) : Bool := Id.run do
  let .ok r := compileNative a sretTailProg [] false | return false
  let p := r.phys
  let f::fs := p.funcs | return false
  let b::bs := f.blocks | return false
  let bad := fun g => !checkPhys a r.allocated { p with funcs := g::fs }
  let prepend := fun i => bad { f with blocks := { b with code := i::b.code }::bs }
  return bad { f with frame := { f.frame with bytes := f.frame.bytes+1 } } &&
    bad { f with blocks := bs } && prepend .align16 && prepend (.dep [100] [101]) &&
    prepend (.a (.raw (.bCond .eq 262144))) && prepend (.a (.raw (.dmb .ish))) &&
    prepend (.x (.jmp (f.id,100000))) && !checkPhys a r.allocated { p with main := 42 }

#guard arches.all rejects
#guard !V5.noLSEWord 0xf8200001 && !V5.noLSEWord 0xc8a07c01
#guard (Phys.conditional 262144 (.bCond .eq) (.bCond .ne)).length == 2
#guard (Phys.conditional (-33554433) (.cbz .w64 .xzr) (.cbnz .w64 .xzr)).length == 8

private def bare32 := [ArchId.thumbv8m,.riscv32]
private def targets32 := ArchId.armv6 :: bare32
private def word32 : ValTy PoolRef := .bits (.int .u32)
private def prog32 (f : Func) := { program [f] with wordWidth := .w32 }

-- Exercise both translation validation and the final function encoders.
def native32 (a : ArchId) (p : Prog) (opt := false) : Option NativeArtifact := do
  let r ← (compileNative a p [] opt).toOption
  guard (checkPhys a r.allocated r.phys && V5.regdepZeroBarrier r.allocated r.phys)
  for f in r.phys.funcs do
    let n := (Phys.layout a f).2
    match a with
    | .thumbv8m =>
      let (_,_,_,c) ← (Phys.t2func f).toOption
      guard (c.bytes.length == 2*n)
    | .armv6 =>
      let (_,_,_,c) ← (Phys.a32func f).toOption
      guard (c.bytes.length == 4*n && (decodeChunkArm32 c).isSome)
    | .riscv32 =>
      let (_,_,_,c) ← (Phys.rv32func f).toOption
      guard (c.bytes.length == 4*n && (decodeChunkRV32 c).isSome)
    | _ => none
  return r

private def all32 (p : Prog) := targets32.all fun a => (native32 a p).isSome

#guard targets32.all fun a => (native32 a (recursiveFibFor .w32)).any fun r =>
  r.allocated.funcs[1]?.any fun f =>
    !f.shrinkWrap.saves.isEmpty && f.shrinkWrap.saves.all (·.1 != 0) &&
    (a != .riscv32 || (f.shrinkWrap.saves.flatMap Prod.snd).contains (.rv32Gpr .ra))

private def allCode (p : NativeArtifact) :=
  p.phys.funcs.flatMap fun f => f.blocks.flatMap NativeBlock.code

#guard targets32.all fun a => [5,9,12].all fun n =>
  (native32 a (returnProgFor .w32 n)).any fun p =>
    let args := (targetABI a .fast).argGprs.length
    (p.allocated.funcs.drop 1).all (fun f =>
      f.abi.sretBytes == (if n > args then 4*n else 0)) &&
    (n ≤ args || (allCode p).any fun
      | .a32 (.word (.ldrImm .w32 true _ (.val .r11) 8)) => a == .armv6
      | .t2 (.raw (.ldrImm12 .w32 _ (.val .r7) 8)) => a == .thumbv8m
      | .rv (.word (.load .lw _ .x8 16)) => a == .riscv32
      | _ => false)

private def div32 (rem signed : Bool) (constant : Option UInt64) : Prog :=
  let branch := Expr.branch (.brNz 1 2) [
    .step (.pure (.divNz rem signed) [0,2] 3) (.ret [3] [] {}),.ret [0] [] {}]
  let (params,body) := match constant with
    | none => ([(0,word32),(1,word32)],branch)
    | some d => ([],Expr.step (.pure (.const .u32 0x80000000) [] 0) <|
        .step (.pure (.const .u32 d) [] 1) branch)
  prog32 { base with paramVals := params, retVals := [word32], numVals := 4, body }

#guard targets32.all fun a => [false,true].all fun signed => [false,true].all fun rem =>
  [none,some 7,some 8,some 0xffffffff].all fun k =>
    (native32 a (div32 rem signed k)).any fun r =>
      (V2.trace r.selected).any fun
        | .instr (.divNz ..) _ => k.isNone
        | .instr (.divConst ..) _ => k.isSome
        | _ => false

private def bitops32 (w : IntWidth) : Prog :=
  let build : Build Nat := do
    let z ← emit (.const w 0)
    let y ← emit (.const w (w.trunc64 0x80008083))
    let mut acc ← emit .toWord [0]
    for x in [0,z] do
      for op in [UnOp.clz w,.ctz w,.bswap w,.popcnt w,.sext w,.bnot w] do
        let v ← emit (.unop op) [x]
        acc ← emit (.alu .xor) [acc,← emit .toWord [v]]
    for op in [AluOp.umulhi,.smulhi,.rol,.ror,.sar,.shl,.shr,.slt,.sle] do
      let v ← emit (.alu op) [0,y]
      acc ← emit (.alu .xor) [acc,← emit .toWord [v]]
    emit (.select .u32) [0,acc,← emit .toWord [y]]
  let (v,code) := build.run #[]
  prog32 { base with paramVals := [(0,.bits (.int w))], retVals := [word32], numVals := code.size+1
                     body := code.toList.foldr Expr.step (.ret [v] [] {}) }

#guard [IntWidth.u8,.u16,.u32].all fun w => all32 (bitops32 w)

#guard targets32.all fun a => Option.isSome do
  let p ← native32 a (switchProbeFor .w32 7 3)
  let [f] := p.phys.funcs | none
  match a with
  | .thumbv8m =>
    let (_,pcs,[(lo,hi)],c) ← (Phys.t2func f).toOption | none
    guard (lo % 4 == 0 && hi == lo+14)
    for k in List.range 7 do
      let t ← pcs.lookup (0,k+1)
      guard (t == lo + 2 * decodeBytesNat ((c.bytes.drop (lo+2*k)).take 2))
  | .armv6 =>
    let (_,pcs,[(off,ts)],c) ← (Phys.a32func f).toOption | none
    guard (ts == (List.range' 1 7).map fun i => (0,i))
    guard (pcs.lookup (0,1) == some (off+28) && c.fixups.isEmpty)
    let some (.a32JmpTable idx _) := (allCode p).find? (fun
      | .a32JmpTable .. => true | _ => false) | none
    let words ← decodeArm32Stream ((c.bytes.drop off).take 28)
    guard (words == [.addPcImm .r10 4 0,.addImm .al (.val .r10) (.val .r10) 8 0,
      .addImm .al (.val .r10) (.val .r10) 12 0,.addImm .al (.val .r10) (.val .r10) 0 0,
      .ldrReg .w32 .r12 (.val .r10) idx 2,.addReg .r12 .r10 .r12,.bx .r12])
  | .riscv32 =>
    let (_,_,[(_,ts)],_) ← (Phys.rv32func f).toOption | none
    guard (ts == (List.range' 1 7).map fun i => (0,i))
  | _ => none

-- Each arm is at least two words, putting the default just beyond B range.
#guard (native32 .riscv32 (switchProbeFor .w32 520 519)).any fun r =>
  match (allCode r).dropWhile (fun | .rv (.word (.bCond ..)) => false | _ => true) with
  | .rv (.word (.bCond .ltu _ _ 4)) :: .rv (.word (.jal .x0 d)) :: .rvJmpTable .. :: _ =>
    d > 2047
  | _ => false

private def badTarget32 (a : ArchId) (code : List NativeInstr) :=
  !V5.bounds a ⟨0,⟨0,a.stackAlign,[],false⟩,[⟨0,code⟩]⟩

#guard badTarget32 .thumbv8m (LowerThumb2.emit [.bW 1,.movw .r0 0,.bx .lr])
#guard badTarget32 .thumbv8m [LowerThumb2.raw (.bW 2),.t2JmpTable .r0 [(0,0)]]
#guard badTarget32 .riscv32 (LowerRV32.emit [.jal .x0 1,.ebreak])
#guard badTarget32 .riscv32 [.rvJmpTable .a0 [(0,2)]]

private def spawn32 : Prog :=
  let parent := { base with
    paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync], numCaps := 3, numVals := 1
    body := .branch (.brSpawn 1 [] [] 0 0 0 2 {}) [
      .threadJoin 0 2 [] [] {} (.ret [] [0] {}),.ret [] [0] {}] }
  { program [parent,{ base with id := 1 }] with wordWidth := .w32 }

#guard bare32.all fun a => (native32 a spawn32).any fun p =>
  p.phys.funcs.length == 2 && (allCode p).all fun
    | .t2 (.raw (.bx .lr)) | .rv (.word (.jalr .x0 .x1 0)) => true
    | _ => false

private def atomic32 (w : IntWidth) (o : SyncOrder) (rmw : Option AtomicRmwOp) (cas : Bool) : Prog :=
  let ty := AtomicTy.scalar (P := PoolRef) w
  let cap := CapTy.atomic ty 0 (.var 0) (.var 1) .one
  let ret := Expr.ret [] [0,1] {}
  let (n,tail) := match rmw with
    | some op => (4,Expr.step (.effect (.atomicRmw op w .acqRel .system 0 1 2 (some 3) 1 0)) ret)
    | none => if cas then (5,Expr.step (.effect (.atomicCas ty false .seqCst .acquire .system 0 1
        [2] [2] [3] 4 1 0 none none none)) ret) else (3,ret)
  prog32 { base with
    quant := { forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr (.bits (.int w)) (.cell 0) (.var 0) (.var 1)),
                  (1,.isOne w.byteWidth (.var 0) (.var 1))]
    paramCaps := [(0,.effect .sync),(1,cap)], retCaps := [.effect .sync,cap]
    numVals := n, numCaps := 3
    body := .step (.effect (.atomicLoad ty o .system 0 1 1 0 none none [2] none)) <|
      .step (.effect (.atomicStore ty (if o == .acquire then .release else o) .system 0 1 [2] 1 0 none none)) <|
      .step (.effect (.atomicWaitEq w 0 1 2 1 0)) tail }

#guard targets32.all fun a => [IntWidth.u8,.u16,.u32].all fun w =>
  [SyncOrder.relaxed,.acquire,.seqCst].all fun o =>
    (native32 a (atomic32 w o none false)).any fun p =>
      let isWait := (allCode p).any fun
        | .a32 (.symBranch true (.runtime "rt_futex_wait_eq")) => w == .u32
        | .a32 (.word .yield) => w != .u32
        | .t2 (.raw .wfe) | .rv (.word (.fence .pause)) => true
        | _ => false
      isWait && (o != .relaxed || ((allCode p).filterMap V5.observe).isEmpty)

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  [none,some AtomicRmwOp.add,some .sub,some .xchg,some .or,some .and,some .xor].all fun op =>
    let p := atomic32 w .relaxed op op.isNone
    (native32 .thumbv8m p).isSome &&
      ((native32 .armv6 p).any fun r =>
        let is := allCode r
        let sz := LowerArm32.size w
        is.any (fun | .a32 (.word (.ldrex s .r12 .r10)) => s == sz | _ => false) &&
        is.any (fun
          | .a32 (.word (.strex s status v .r10)) =>
            s == sz && status != v && status != .r10 && (status == .lr) == op.isNone
          | _ => false) &&
        is.filterMap V5.observe == List.replicate (if op.isNone then 3 else 2) .fenceSy) &&
      (if w == .u32 then (native32 .riscv32 p).any fun r =>
        r.phys.funcs.all (·.frame.bytes == 0)
       else (selectProg .riscv32 p).toOption.isNone)

-- A relaxed pointer read opens the four-byte niche, then addresses a pool
-- payload through that dependent slot. There is no gaining fence.
private def dep32 : Prog :=
  let lo := PosExpr.var 0
  let hi := PosExpr.var 1
  let pd : PackDecl := {
    poolArity := 1, disc := .nicheNull 0, slotCount := 1
    arms := [{ valTypes := [] }, {
      existsQuant := { pos := [0,1] }
      valTypes := [.ptr (.bits (.int .u32)) (.pool (.param 0)) lo hi]
      zeroValWits := [.isOne 4 lo hi] }] }
  let t := AtomicTy.ptr 0 [PoolRef.var 0]
  let caps : List (CapTy PoolRef) :=
    [.effect .sync,.atomic t 0 lo hi .one,.poolCap (.var 0) (.share .one) (.ro true)]
  let specs : List OpenPackArmSpec := [⟨{},[],[],[]⟩,⟨{ pos := [2,3] },[4],[5],[]⟩]
  let f := { base with
    quant := { forallNoms := ⟨[0],[0],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr (.pack 0 [.var 0] [.optPtr]) (.cell 0) lo hi),(1,.isOne 4 lo hi)]
    paramCaps := caps.zipIdx.map Prod.swap, retCaps := caps, retVals := [word32]
    numVals := 7, numCaps := 4, numPacks := 1
    body := .step (.effect (.atomicLoad t .relaxed .system 0 1 1 0 (some 2) none [2] (some 0))) <|
      .step (.pure (.const .u32 0) [] 3) <|
      .branch (.brOpenPack 0 [.var 0] 0 none [2] none specs) [
        .ret [3] [0,1,2] {},
        .step (.mem (.load 4 5 2 [] none [6] none)) (.ret [6] [0,1,2] {})] }
  { prog32 f with packs := [(0,pd)] }

#guard targets32.all fun a => (native32 a dep32).any fun r =>
  let events := (allCode r).filterMap V5.observe
  events.contains (.dep [0] [2]) && events.all (fun | .dep .. => true | _ => false) &&
    (V2.trace r.selected).any fun
      | .instr (.load .u32 (.baseDisp 4 0) 6 true true _) _ => true
      | _ => false

private def fences32 : Prog :=
  let ks := [FenceKind.compiler,.mem .acquire .system,.mem .release .system,.mem .acqRel .system,
    .mem .seqCst .system,.mem .storeStore .system,.mem .seqCst .dma,.globalExpedited]
  prog32 { base with
    paramCaps := [(0,.effect .sync)], retCaps := [.effect .sync], numCaps := 2
    body := ks.foldr (fun k e => .step (.effect (.fence k 0 [] [])) e) (.ret [] [0] {}) }

#guard bare32.all fun a => (native32 a fences32).any fun p =>
  p.phys.funcs.all (·.frame.bytes == 0) &&
  (allCode p).filterMap V5.observe == (if a == .thumbv8m then
    [.fenceIsh,.fenceIsh,.fenceIsh,.fenceIsh,.fenceIshst,.fenceSy,.fenceSy,.isb]
    else [.fenceRRw,.fenceRwW,.fenceRwRw,.fenceRwRw,.fenceWW,.fenceIorw,.fenceRwRw,.fenceI])

private def tailRec32 (n : Nat) : Prog :=
  let ids := List.range n
  let f := { base with
    paramVals := ids.map (·,word32), retVals := [word32], numVals := n+3
    body := .branch (.brNz 0 n) [
      .step (.pure (.const .u32 1) [] (n+1)) <|
        .step (.pure (.alu .sub) [0,n+1] (n+2)) <|
          .tailCall (.direct 0) ((n+2)::ids.tail.reverse) [] {} {},
      .ret [n-1] [] {}] }
  { prog32 f with hasRec := true }

#guard targets32.all fun a => [5,9,12].all fun n =>
  (native32 a (tailRec32 n)).any fun p => (allCode p).any fun
    | .a32 (.symBranch false (.func 0)) | .t2 (.symBranch false (.func 0)) | .rv (.symJal .x0 (.func 0)) => true
    | _ => false

#guard (native32 .thumbv8m (prog32 { base with cc := .sysv })).any fun p =>
  let code := allCode p
  p.phys.funcs.all (fun f => f.frame.slots == [⟨0,4,4⟩] && f.frame.bytes == 8) &&
    code.any (fun | .t2 (.raw (.strImm12 .w32 .r11 .sp 0)) => true | _ => false) &&
    code.any (fun | .t2 (.raw (.ldrImm12 .w32 .r11 .sp 0)) => true | _ => false)

-- Check the carry out of signed lo12 and both ends of the JAL range.
#guard match LowerRV32.imm .a0 0x7ffff800, LowerRV32.imm .a0 0xffffffff with
  | [.rv (.word (.lui .x10 0x80000)),.rv (.word (.addi .x10 .x10 lo))],
    [.rv (.word (.addi .x10 .x0 neg))] => decide (lo = -2048 ∧ neg = -1)
  | _,_ => false

#guard [(-262145 : Int),-262144,262143,262144].all fun d =>
  (Phys.rvJump .x0 d).toOption.any fun js =>
    js.length == (if RV32.fits 262144 d then 1 else 2) &&
    js.all fun i => V5.sameInstr .riscv32 i i

#guard (Phys.t2Relax [⟨0,[.t2JmpTable .r0 [(0,0)]]⟩]).toOption.isNone
#guard !V5.bounds .thumbv8m ⟨0,⟨0,8,[],false⟩,
  [⟨0,[LowerThumb2.raw (.bW 2),.t2JmpTable .r0 [(0,1)]]⟩,⟨1,[LowerThumb2.raw (.bx .lr)]⟩]⟩

#guard targets32.all fun a => Id.run do
  let some r := native32 a dep32 | return false
  let [f] := r.phys.funcs | return false
  let b::bs := f.blocks | return false
  let extra := match a with
    | .armv6 => LowerArm32.raw (.dmbCp15 .r12)
    | .thumbv8m => LowerThumb2.raw (.dmb .ish)
    | _ => LowerRV32.raw (.fence .rRw)
  let changed := { f with blocks := { b with code := extra :: b.code } :: bs }
  let bad := { r.phys with funcs := [changed] }
  return !V5.regdepZeroBarrier r.allocated bad && !checkPhys a r.allocated bad

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  all32 (prog32 { base with
    paramVals := [(0,.mmioPtr w)], paramCaps := [(0,.effect .mmio)], retCaps := [.effect .mmio]
    numVals := 2, numCaps := 2
    body := .step (.effect (.mmioLoad 1 w 0 0)) <|
      .step (.effect (.mmioStore w 0 1 0)) (.ret [] [0] {}) })

#guard targets32.all fun a =>
  let p := prog32 { base with
    numCaps := 2, body := .branch (.brHasFeat .avx2 1) [
      .step (.ghost (.dropImm 1)) (.ret [] [] {}),.ret [] [] {}] }
  (native32 a p).any fun r => (allCode r).any fun
    | .a32 (.word (.movImm .al _ 0 0)) | .t2 (.raw (.movw _ 0)) | .rv (.word (.addi _ .x0 0)) => true
    | _ => false

-- The second cell lies beyond both immediate-offset ranges.
#guard all32 (prog32 { base with
  numVals := 7, numCaps := 9, retVals := [word32]
  body := .step (.mem (.pushStack 70000 32 0 0 1 1 0 1 2 0 1 2 3)) <|
    .step (.mem (.pushStack 8 16 1 2 3 2 3 4 5 1 4 5 6)) <|
    .step (.pure .ptrAddr [4] 6) <|
    .step (.mem (.popStack 4 4 5 6 7)) <|
    .step (.mem (.popStack 1 7 2 3 8)) (.ret [6] [] {}) })

private def liveDiv32 (rem signed : Bool) : Prog :=
  prog32 { base with paramVals := [(0,word32),(1,word32),(2,word32)]
                     retVals := [word32], numVals := 6
                     body := .branch (.brNz 0 3) [
                       .step (.pure (.divNz rem signed) [1,3] 4) <|
                         .step (.pure (.alu .add) [2,4] 5) (.ret [5] [] {}),
                       .ret [2] [] {}] }

private def divLen32 (n : Nat) : Prog :=
  prog32 { base with quant := { forallPos := [0,1] }
                     paramVals := [(0,.len 1 (.var 0) (.var 1))], numVals := 2
                     body := .branch (.brDivLen 0 n 1) [base.body,base.body] }

private def pod32 : Prog :=
  let layout : ContainerLayout := {
    byteSize := 6, align := 2, disc := .unit
    arms := [⟨[⟨0,.bits (.int .u16)⟩,⟨2,.bits (.int .u16)⟩,⟨4,.bits (.int .u16)⟩],[]⟩] }
  let f := { base with
    quant := { forallPos := [0,1] }, numVals := 4
    paramVals := [(0,.ptr Verify.byte (.pool .static) (.var 0) (.var 1)),(1,.len 1 (.var 0) (.var 1))]
    body := .branch (.brPoolCastPod (.data 0) 0 1 2 3) [base.body,base.body] }
  { prog32 f with schema := [(0,layout)] }

private def indexed32 (w : IntWidth) : Prog :=
  let lo := PosExpr.var 0
  let hi := PosExpr.var 1
  let t := ElemTy.bits (P := PoolRef) (.int w)
  let s := w.byteWidth
  let load := Expr.step (.mem (.splitIdxPos 5 6 7 2 3 4 1)) <|
    .step (.mem (.oneLen 8 6)) <|
    .step (.mem (.lenJoin 9 8 7)) <|
    .step (.mem (.ptrSplit 10 11 s 0 5 9)) <|
    .step (.mem (.ptrSplit 12 13 s 11 8 7)) <|
    .step (.ghost (.staticCap 1)) <|
    .step (.mem (.load 12 6 1 [] none [14] none)) <|
    .step (.ghost (.dropImm 1)) <|
    .step (.pure .toWord [14] 15) (.ret [15] [] {})
  prog32 { base with
    quant := { forallPos := [0,1] }, numVals := 16, numCaps := 2
    paramVals := [(0,.ptr t (.pool .static) lo hi),(1,.len s lo hi),(2,word32)]
    retVals := [word32]
    body := .step (.pure (.const .u32 0) [] 3) <|
      .branch (.brLt 2 1 4) [load,.ret [3] [] {}] }

private def armItems (p : NativeArtifact) :=
  (allCode p).filterMap fun | .a32 i => some i | _ => none

private def armCalls (p : NativeArtifact) :=
  (armItems p).filterMap fun | .symBranch true t => some t | _ => none

-- Input 2 crosses the call. Inputs 1 and 0 require a parallel swap.
#guard [false,true].all fun signed => [false,true].all fun rem => Option.isSome do
  let p ← native32 .armv6 (liveDiv32 rem signed)
  let [f] := p.allocated.funcs | none
  let .reg r ← f.alloc.lookup 2 | none
  guard ((targetABI .armv6 .sysv).calleeSavedGprs.contains r &&
    (f.shrinkWrap.saves.flatMap Prod.snd).contains r)
  let call := Arm32RelocTarget.runtime (if signed then "rt_sdivmod" else "rt_udivmod")
  let is := armItems p
  guard (armCalls p == [call] && is.contains (.word .pushFrame))
  guard (is.contains (.word (.movReg .al (.val .r12) (.val .r0))) &&
    is.contains (.word (.movReg .al (.val .r1) (.val .r12))))
  let next ← (is.dropWhile (· != .symBranch true call))[1]?
  guard ((next == .word (.movReg .al (.val .r0) (.val .r1))) == rem)

#guard [false,true].all fun signed => [false,true].all fun rem =>
  (native32 .armv6 (div32 rem signed (some 7))).any fun p =>
    let is := armItems p
    (armCalls p).isEmpty &&
    is.any (fun | .word (.umull .r10 .r12 _ .r12) => true | _ => false) &&
    (is.any (fun | .word (.mul .r12 .r10 .r12) => true | _ => false)) == rem &&
    (is.any (fun | .word (.strImm .w32 true .r10 .sp _) => true | _ => false)) == signed

-- No caller-save boundary is available between the branch and its arms.
#guard [(divLen32 3,MachCond.divisible 0 3),(divLen32 0xffffffff,.divisible 0 0xffffffff),
        (pod32,.pod 0 1 2 6)].all fun (src,cond) =>
  (native32 .armv6 src).any fun p =>
    let is := armItems p
    (V2.trace p.selected).contains (.branch cond 2) &&
    p.phys.funcs.all (·.frame.bytes == 0) && (armCalls p).isEmpty &&
    is.any (fun | .word (.umull .r10 .r12 _ .r12) => true | _ => false) &&
    is.contains (.word (.mul .r12 .r10 .r12)) &&
    is.any (fun | .word (.cmpReg _ .r12) => true | _ => false)

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  (native32 .armv6 (indexed32 w)).any fun p =>
    let is := armItems p
    if w == .u16 then
      is.any (fun | .word (.addRegLsl _ _ _ 1) => true | _ => false) &&
      is.any (fun | .word (.ldrImm .h16 true _ _ 0) => true | _ => false) &&
      !is.any (fun | .word (.ldrReg .h16 ..) => true | _ => false)
    else is.any fun
      | .word (.ldrReg sz _ _ _ k) => sz == LowerArm32.size w && k == w.byteWidth.log2
      | _ => false

#guard (native32 .armv6 (prog32 { base with cc := .sysv })).any fun p =>
  p.phys.funcs.all (fun f => f.frame.slots == [⟨0,4,4⟩] && f.frame.bytes == 8) &&
    (armItems p).contains (.word (.strImm .w32 true .r10 .sp 0)) &&
    (armItems p).contains (.word (.ldrImm .w32 true .r10 .sp 0))

#guard (native32 .armv6 spawn32).any fun p =>
  p.phys.funcs.length == 3 && armCalls p == [.runtime "rt_spawn",.runtime "rt_join",.func 1] &&
  ((armItems p).filterMap fun | .symPcAdd k .r0 (.func 2) => some k | _ => none) == [3,2,1,0]

#guard (native32 .armv6 fences32).any fun p =>
  ((allCode p).filterMap V5.observe == List.replicate 6 .fenceSy ++ [.global]) &&
  ((armItems p).filter fun
    | .word (.strImm ..) | .word (.ldrImm ..) | .symBranch .. => true
    | _ => false) == [.word (.strImm .w32 true .r0 .sp 0),.word (.strImm .w32 true .r1 .sp 4),
      .symBranch true (.runtime "rt_global_barrier"),
      .word (.ldrImm .w32 true .r0 .sp 0),.word (.ldrImm .w32 true .r1 .sp 4)]

-- Check actual PC+8 destinations as well as range. The sentinel is the
-- first instruction of the continuation after a successful CAS.
private def armBranches (code : List NativeInstr) (targets : List Arm32Instr) : Bool := Id.run do
  let is := code ++ [LowerArm32.raw (.bx .lr)]
  if badTarget32 .armv6 is || !is.all (fun i => V5.sameInstr .armv6 i i) then return false
  let mut dests := []
  for (i,pc) in is.zipIdx do
    if let some d := V5.localDelta i then
      let some (.a32 (.word op)) := is[(Int.ofNat pc + d).toNat]? | return false
      dests := op :: dests
  return dests.reverse == targets

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  let read := Arm32Instr.ldrex (LowerArm32.size w) .r12 .r10
  armBranches (LowerArm32.waitEq w .r10 .r1) [.yield] &&
  [SyncOrder.relaxed,.acquire,.release,.acqRel,.seqCst].all fun o =>
    armBranches (LowerArm32.rmw 0 .add w o .r0 .r1) [read] &&
    [SyncOrder.relaxed,.acquire].all fun fail =>
      let is := LowerArm32.cas w o fail .r0 .r1 .r0 .r1
      armBranches is [.clrex,read,.bx .lr] &&
      (is.filterMap V5.observe).length == (NativeLower.release o).toNat +
        (NativeLower.acquire o).toNat + (NativeLower.acquire fail).toNat

#guard badTarget32 .armv6 [LowerArm32.raw (.b (-3))]
#guard badTarget32 .armv6 [LowerArm32.raw (.bCond .eq (-1))]
#guard badTarget32 .armv6 [.a32 (.symBranch true (.label 0))]
#guard badTarget32 .armv6 [.a32 (.symCond .ne (.label 0))]
#guard badTarget32 .armv6 [.a32JmpTable .r0 [(0,2)]]
#guard [Arm32ValReg.r10,.r12].all fun r =>
  let i := NativeInstr.a32JmpTable r [(0,0)]
  !V5.sameInstr .armv6 i i && (Phys.a32chunk i).toOption.isNone

#guard Option.isSome do
  let bs ← (Phys.a32Relax [⟨0,[.a32 (.symCond .ne (.label 1)),.a32 (.symBranch true (.label 0))]⟩,
    ⟨1,[.a32 (.symBranch false (.label 0))]⟩]).toOption
  guard (V5.bounds .armv6 ⟨0,⟨0,8,[],false⟩,bs⟩)
  guard ((bs.flatMap NativeBlock.code).filterMap V5.localDelta == [2,-1,-2])

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  let sz := LowerArm32.size w
  let dmb := [Arm32Instr.movImm .al .r12 0 0,.dmbCp15 .r12]
  [SyncOrder.relaxed,.acquire,.seqCst].all fun o =>
    (native32 .armv6 (atomic32 w o none false)).any fun p =>
      let ops : List Arm32Instr := (armItems p).filterMap fun
        | .word (.ldrImm s true r (.val b) 0) => if b == .r10 then none else some (.ldrImm s true r (.val b) 0)
        | .word (.strImm s true r (.val b) 0) => some (.strImm s true r (.val b) 0)
        | .word (.movImm .al .r12 0 0) => some (.movImm .al .r12 0 0)
        | .word (.dmbCp15 r) => some (Arm32Instr.dmbCp15 r)
        | _ => none
      let sc := if o == .seqCst then dmb else []
      let ordered := if o == .relaxed then [] else dmb
      match ops[sc.length]? with
      | some (.ldrImm s true r b 0) => s == sz && ops ==
          sc ++ [.ldrImm sz true r b 0] ++ ordered ++ ordered ++ [.strImm sz true r b 0] ++ sc
      | _ => false

#guard (native32 .armv6 (prog32 { base with
    retVals := List.replicate 5 word32, numVals := 1
    body := .step (.pure (.const .u32 42) [] 0) (.ret [0,0,0,0,0] [] {}) })).any fun p =>
  p.phys.startup == some 1 && armCalls p == [.func 0] &&
    (armItems p).contains (.word (.addImm .al (.val .r10) .sp 0 8)) &&
    (armItems p).contains (.word (.ldrImm .w32 true .r0 .sp 8)) &&
    (armItems p).contains (.word (.strImm .w32 true .r0 (.val .r10) 16))

private def armWords (is : List NativeInstr) :=
  is.filterMap fun | .a32 (.word i) => some i | _ => none

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  let lim := if w == .u16 then 256 else 4096
  let sz := LowerArm32.size w
  let small := LowerArm32.mem false w .r0 .sp (lim-1)
  let large := LowerArm32.mem true w .r12 .sp lim
  armWords small == [.ldrImm sz true .r0 .sp (lim-1)] &&
    armWords large == armWords (LowerArm32.imm .lr lim) ++ [.strReg sz .r12 .sp .lr 0] &&
    (small ++ large).all (fun i => V5.sameInstr .armv6 i i)

#guard [IntWidth.u8,.u16,.u32].all fun w =>
  [AluOp.shl,.shr,.sar,.rol,.ror].all fun op =>
    let is := LowerArm32.alu op w .r1 .r0 .r1
    (armWords is).any (fun | .movImm .al _ 0 m => m == w.bitWidth-1 | _ => false) &&
      is.all (fun i => V5.sameInstr .armv6 i i)

#guard armWords (LowerArm32.imm .r2 0x80000000) == [.movImm .al .r2 1 2] &&
  armWords (LowerArm32.imm .r2 0xfffffffe) == [.mvnImm .r2 0 1] &&
  armWords (LowerArm32.imm .r2 0x12345678) ==
    [.movImm .al .r2 4 0x12,.orrImm .r2 .r2 8 0x34,.orrImm .r2 .r2 12 0x56,.orrImm .r2 .r2 0 0x78]

#guard [AluOp.eq,.lt,.le,.slt,.sle].all fun op =>
  armWords (LowerArm32.alu op .u32 .r1 .r0 .r1) ==
    [.subsReg .r1 .r0 .r1,.lsrImm .r1 .r1 32,
     .addImm (LowerArm32.cond (NativeLower.cc op)) (.val .r1) (.val .r1) 0 1]

#guard armWords (LowerArm32.choose .r0 .r0 .r1 .r1) ==
    [.lsrImm .r12 .r0 32,.orrReg .r0 .r1 .r12] &&
  armWords (LowerArm32.unary (.ctz .u32) .r0 .r0) ==
    [.rsbImm .r12 .r0 0 0,.andReg .r12 .r0 .r12,.clz .r12 .r12,.rsbImm .r0 .r12 0 31,
      .cmpImm .r12 0 32,.addImm .eq (.val .r0) (.val .r0) 0 33]

-- Keep all three results live. The first store is overwritten after a
-- disjoint read, and only the final load needs a full-width producer.
private def memoryProbe (ww : WordWidth) (w : IntWidth) : Prog :=
  let lo := PosExpr.var 0
  let hi := PosExpr.var 1
  let t := ElemTy.bits (P := PoolRef) (.int w)
  let v := ValTy.bits (P := PoolRef) (.int w)
  let caps := [CapTy.mem t 0 lo hi Verify.full,CapTy.mem t 1 lo hi Verify.full]
  let f := { base with
    quant := { forallNoms := ⟨[0,1],[],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr t (.cell 0) lo hi),(1,.ptr t (.cell 1) lo hi),
                  (2,.isOne w.byteWidth lo hi),(3,v)]
    paramCaps := caps.zipIdx.map Prod.swap, retCaps := caps, retVals := [v]
    numVals := 9, numCaps := 3
    body := .step (.mem (.load 0 2 0 [] none [4] none)) <|
      .step (.mem (.store 1 2 1 [] none [3])) <|
      .step (.mem (.load 0 2 0 [] none [5] none)) <|
      .step (.mem (.store 1 2 1 [] none [5])) <|
      .step (.mem (.load 1 2 1 [] none [6] none)) <|
      .step (.pure (.alu .add) [4,5] 7) <|
      .step (.pure (.alu .add) [7,6] 8) (.ret [8] [0,1] {}) }
  { program [f] with wordWidth := ww }

private def memoryRoundTrip (arch : ArchId) (w : IntWidth) : Bool := Option.isSome do
  let src := memoryProbe arch.wordWidth w
  let r ← (compileNative arch src [] false).toOption
  let [t] := r.scheduled.funcs | none
  let [f] := r.allocated.funcs | none
  let [raw] := (eraseProg r.scheduled).funcs | none
  let before := V2.trace r.selected
  let after := V2.trace r.scheduled
  let full := w == arch.wordWidth.intWidth
  guard (V1.wellFormed arch src r.selected && V2.replay before after &&
    V3.checkPair arch (t,f) && V4.valid r.allocated f && checkPhys arch r.allocated r.phys &&
    V5.regdepZeroBarrier r.allocated r.phys)
  guard (t.roPtrs == [0] && raw.roRemat.contains (4,.roLoad w (.baseDisp 0 0)))
  guard (before.countP (fun | .instr (.load ..) _ => true | _ => false) == 3 &&
    before.countP (fun | .instr (.store ..) _ => true | _ => false) == 2 &&
    after.countP (fun | .instr (.store ..) _ => true | _ => false) == 1 &&
    after.contains (.instr (.movReg 4 5) false) &&
    after.contains (.instr (.movReg 5 6) false) == full)
  let loads := (allCode r).countP fun
    | .x (.loadMem _ _ _ 0) | .a (.raw (.ldrUoff _ _ (.reg _) 0))
    | .a32 (.word (.ldrImm _ true _ (.val _) 0)) | .t2 (.raw (.ldrImm12 _ _ (.val _) 0)) => true
    | .rv (.word (.load _ _ b 0)) => b != .sp
    | _ => false
  guard (loads == if full then 1 else 2)

#guard (arches ++ targets32).all fun arch =>
  memoryRoundTrip arch arch.wordWidth.intWidth && memoryRoundTrip arch .u8

-- The callee receives no authority over the cell. Keep the pointer live
-- across its call so the allocator can reconstruct the vector in place.
private def immutableVector : Prog :=
  let t := ElemTy.bits (P := PoolRef) (.vec ⟨.v128,.u32⟩)
  let ptr := ValTy.ptr t (.cell 0) (.var 0) (.var 1)
  let cap := CapTy.mem t 0 (.var 0) (.var 1) Verify.full
  let f := { base with
    quant := { forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,ptr),(1,.isOne 16 (.var 0) (.var 1))]
    paramCaps := [(0,cap)], retCaps := [cap], retVals := [ptr,.bits (.vec ⟨.v128,.u32⟩)]
    numVals := 3, numCaps := 2
    body := .step (.mem (.load 0 1 0 [] none [2] none)) <|
      .call (.direct 1) [] [] [] [] {} {} (.ret [0,2] [0] {}) }
  program [f,{base with id := 1}]

#guard arches.all fun arch => Option.isSome do
  let r ← (compileNative arch immutableVector [] false).toOption
  let t::_ := r.scheduled.funcs | none
  let f::_ := r.allocated.funcs | none
  guard (V3.checkPair arch (t,f) && f.spillCount == 0 &&
    V3.reloads f.spilledExpr == [(2,.roLoadVec .v128 (.baseDisp 0 0))])

-- O5a end-to-end: compileNative with opt = true transports a pre-opt
-- CertLivePlan across fullOptProg (including rotation and Elgot unfolding)
-- and still rejects tampered plans fail-closed.
private def optCertLoop : Prog :=
  let f := { base with
    quant := { forallPos := [0,1] }
    paramVals := [(0,.len 1 (.var 0) (.var 1)),(1,word)]
    retVals := [word], numVals := 6, numCaps := 2
    body :=
      .loop [1] [0] {} [(2,word)] [(1,.stackTop 0 0)] {} <|
        .branch (.brLt 2 0 3) [
          .step (.pure (.const .u64 1) [] 4) <|
          .step (.pure (.alu .add) [2,4] 5) (.contLoop [5] [1] {}),
          .ret [2] [] {}] }
  program [f]

#guard arches.all fun arch => Id.run do
  let .ok r := compileNative arch optCertLoop [] true [(0,[0],0)] | return false
  let badArm := (compileNative arch optCertLoop [] true [(0,[0],9)]).isOk
  let badPath := (compileNative arch optCertLoop [] true [(0,[1],0)]).isOk
  return checkPhys arch r.allocated r.phys &&
    r.selected.certLive.length > 1 &&
    !(V2.trace r.selected).any (fun | .branch (.cmpReg .lt ..) _ => true | _ => false) &&
    !badArm && !badPath

-- An identity on a dependent pointer retains the dependency on the
-- original register. A loop-local position prevents the same framing.
open Passes.StructOpt in
#guard Id.run do
  let ptr : Verify.V := .ptr (.bits (.int .u8)) (.pool .static true) (.var 0) (.var 1)
  let len : Verify.V := .len 1 (.var 0) (.var 1)
  let f := { base with
    quant := { forallPos := [0,1] }
    paramVals := [(0,ptr),(1,len),(2,word)], retVals := [ptr,len], numVals := 6, numCaps := 2
    body := .loop [0,1,2] [0] {} [(3,ptr),(4,len),(5,word)] [(1,.stackTop 0 0)] {} <|
      .branch (.brSwitch 5 1) [.contLoop [3,4,5] [1] {},.ret [3,4] [] {}] }
  let p := program [f]
  let q := Passes.jpLoopOptProg p
  let some g := q.lookupFunc? 0 | return false
  let .loop [] _ _ [] _ _ (.branch _ [_,.ret [0,1] ..]) := g.body | return false
  return !independent { pos := [1] } ptr && !independent { pos := [0] } len &&
    (verifyProg p).isOk && (verifyProg q).isOk && both p

-- The shift count wraps modulo word width. The upper endpoint itself
-- must still fail the strict test.
private def maskedIndex (threshold : UInt64) : Prog :=
  let fail := Expr.ret [1] [] {}
  program [{ base with
    quant := { forallPos := [0,1] }
    paramVals := [(0,.len 1 (.var 0) (.var 1)),(1,word)], retVals := [word], numVals := 12
    body := .step (.pure (.const .u64 threshold) [] 2) <|
      .branch (.brLe 2 0 3) [
        .step (.pure (.const .u64 14) [] 4) <|
        .step (.pure (.alu .and) [1,4] 5) <|
        .step (.pure (.const .u64 65) [] 6) <|
        .step (.pure (.alu .shr) [5,6] 7) <|
        .step (.pure (.const .u64 16) [] 8) <|
        .step (.pure (.alu .or) [7,8] 9) <|
        .branch (.brLt 9 0 10) [.step (.pure .toWord [10] 11) (.ret [11] [] {}),fail],fail] }]

#guard arches.all fun a => [23,24].all fun n => Id.run do
  let .ok r := compileNative a (maskedIndex n) [] false | return false
  let trace := V2.trace r.selected
  return checkPhys a r.allocated r.phys &&
    (trace.any fun | .branch (.cmpReg .lt ..) _ => true | _ => false) == (a == .x86_64 || n == 23) &&
    trace.contains (.instr (.movReg 9 11) false)

private def zeroPair (w : SimdWidth) : Prog :=
  let sh : SimdShape := ⟨w,.u8⟩
  let cs := if w == .v128 then [] else [0]
  let ty := ValTy.bits (P := PoolRef) (.vec sh)
  program [{ base with
    numVals := 4, numCaps := 2, retVals := [ty,ty], paramCaps := [(0,.feat (if w == .v512 then .avx512 else .avx2))]
    body := .step (.pure (.const .u8 0) [] 0) <|
      .step (.pure (.simd (.splat sh) cs) [0] 1) <|
      .step (.pure (.const .u8 0) [] 2) <|
      .step (.pure (.simd (.splat sh) cs) [2] 3) <|
      .step (.ghost (.dropImm 0)) (.ret [1,3] [] {}) }]

#guard [SimdWidth.v128,.v256,.v512].all fun w => Id.run do
  let .ok r := compileNative .x86_64 (zeroPair w) [] false | return false
  let some f := r.phys.funcs.head? | return false
  let code := f.blocks.flatMap (·.code)
  return checkPhys .x86_64 r.allocated r.phys && (code.countP fun
    | .xv (.pxor d x) => w == .v128 && x == d
    | .xv (.vpxor d x y) => w == .v256 && x == d && y == d
    | .xv (.vpxord512 d x y) => w == .v512 && x == d && y == d
    | _ => false) == 1

#guard (checkedCode .aarch64 (zeroPair .v128)).any fun code =>
  code.countP (fun | .av (.eor d x y) => x == d && y == d | _ => false) == 1

open NativeLower in
#guard [SimdWidth.v128,.v256,.v512].all fun w => Id.run do
  let a := ArchId.x86_64
  let .ok r := compileNative a (zeroPair w) [] false | return false
  let some f := r.allocated.funcs.head? | return false
  let tmp := NativeReg.x86Vec .xmm15
  let f := { f with alloc := [(1,.reg tmp)] }
  let .ok fr := frame a f { stage := 2*w.byteSize } | return false
  let c : Ctx := ⟨a,f,targetABI a .fast,fr,RegAlloc.homes f,#[],[],[],[],[],[(tmp,w)],false,[],false⟩
  let src := fr.stage
  let dst := src+w.byteSize
  -- A scratch restore followed by another save writes back the same
  -- bits. Keep the restored value until an equal-width load kills it.
  let restore := slot false tmp fr.vecTemp w
  let save := slot true tmp fr.vecTemp w
  let next := slot false tmp src w
  let [live] := foldSlotCopies fr (restore ++ save) | return false
  let [dead] := foldSlotCopies fr (restore ++ save ++ next) | return false
  unless restore.head?.any (V5.sameInstr a live) && next.head?.any (V5.sameInstr a dead) do return false
  unless (foldSlotCopies fr (restore ++ slot true tmp src w)).length == 2 do return false
  unless (foldSlotCopies fr (next ++ slot true tmp src w)).length == 2 do return false
  unless (foldSlotCopies fr (restore ++ [.dep [] []] ++ save)).length == 3 do return false
  let .ok [] := emitHome c 0 (.mem src,.mem src,.vec w) | return false
  let .ok (_::_) := copyValue c .incoming src .sp src (.vec w) | return false
  let .ok code := emitHome c 0 (.mem src,.mem dst,.vec w) | return false
  let expected := slot true tmp fr.vecTemp w ++ slot false tmp src w ++
    slot true tmp dst w ++ slot false tmp fr.vecTemp w
  let c := { c with h := c.h.setIfInBounds 1 (some (.remat (.imm 0))) }
  let .ok zeros := toMem c 1 .sp dst (.vec w) | return false
  let want := slot true tmp fr.vecTemp w ++ literal tmp 0 w ++
    slot true tmp dst w ++ slot false tmp fr.vecTemp w
  return V5.frameOK a fr.spec && code.length == 4 && zeros.length == 4 &&
    (zeros.zip want).all (fun (i,j) => V5.sameInstr a i j) &&
    (code.zip expected).all fun (i,j) => V5.sameInstr a i j

private def singleX86 (code : List NativeInstr) (i : NativeInstr) :=
  code.length == 1 && code.head?.any (V5.sameInstr .x86_64 i)

-- SIB on a baseline arm has no AVX witness even when another arm uses ZMMs.
open NativeLower in
#guard [false,true].all fun wr =>
  let code := fun active => indexed wr (.x86Vec .xmm13) (.x86Gpr .r12) (.x86Gpr .r14)
    4 32 .u64 (some .v128) active
  let op : UInt8 := if wr then 0x7f else 0x6f
  let check := fun active bs => (code active).any fun
    | [.xv i] => encodeVecX86 i == bs && V5.sameInstr .x86_64 (.xv i) (.xv i)
    | _ => false
  check false [0xf3,0x47,0x0f,op,0x6c,0xb4,0x20] &&
  check true [0xc4,0x01,0x7a,op,0x6c,0xb4,0x20]

-- Fixed bytes from the assembler, independent of the decoder.
private def evexCases : List (VecX86Instr × X86.Bytes) :=
  [(.vpxord512 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xef,0xc4]),
   (.vpord512 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xeb,0xc4]),
   (.vpandnd512 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xdf,0xc4]),
   (.vpandd512 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xdb,0xc4]),
   (.vpdpbusd512 .xmm1 .xmm2 .xmm3, [0x62,0xf2,0x6d,0x48,0x50,0xcb]),
   (.vpadd512 .u8 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xfc,0xc4]),
   (.vpadd512 .u16 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xfd,0xc4]),
   (.vpadd512 .u32 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xfe,0xc4]),
   (.vpadd512 .u64 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x85,0x48,0xd4,0xc4]),
   (.vpsub512 .u8 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xf8,0xc4]),
   (.vpsub512 .u16 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xf9,0xc4]),
   (.vpsub512 .u32 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x05,0x48,0xfa,0xc4]),
   (.vpsub512 .u64 .xmm8 .xmm15 .xmm12, [0x62,0x51,0x85,0x48,0xfb,0xc4]),
   (.vpbroadcastb512 .xmm8 .xmm12, [0x62,0x52,0x7d,0x48,0x78,0xc4]),
   (.vpbroadcastw512 .xmm8 .xmm12, [0x62,0x52,0x7d,0x48,0x79,0xc4]),
   (.vpbroadcastd512 .xmm8 .xmm12, [0x62,0x52,0x7d,0x48,0x58,0xc4]),
   (.vpbroadcastq512 .xmm8 .xmm12, [0x62,0x52,0xfd,0x48,0x59,0xc4]),
   (.vextracti64x4 .xmm12 .xmm8 1, [0x62,0x53,0xfd,0x48,0x3b,0xc4,1]),
   (.vinserti64x4 .xmm8 .xmm15 .xmm12 1, [0x62,0x53,0x85,0x48,0x3a,0xc4,1]),
   (.vpclmulqdq512 .xmm8 .xmm15 .xmm12 17, [0x62,0x53,0x05,0x48,0x44,0xc4,17]),
   (.loadVecSib512 .xmm13 .r13 .rbp .eight 0, [0x62,0x51,0x7e,0x48,0x6f,0x6c,0xed,0]),
   (.loadVecSib512 .xmm9 .r9 .r12 .eight 0, [0x62,0x11,0x7e,0x48,0x6f,0x0c,0xe1]),
   (.storeVecSib512 .r9 .r12 .eight 16 .xmm9, [0x62,0x11,0x7e,0x48,0x7f,0x8c,0xe1,16,0,0,0]),
   (.loadVecSib512 .xmm9 .r9 .r12 .eight 0xffffffc0, [0x62,0x11,0x7e,0x48,0x6f,0x4c,0xe1,255])]

#guard evexCases.all fun (i,bs) => encodeVecX86 i == bs && decodeVecX86 (bs ++ [42]) == some (i,[42])
#guard [1,2,3,4,127].all fun n =>
  encodeVecX86 (.storeVecSib512 .r9 .r12 .eight (UInt32.ofNat (64*n)) .xmm9) ==
    [0x62,0x11,0x7e,0x48,0x7f,0x4c,0xe1,UInt8.ofNat n]
#guard (decodeVecX86 [0x62,0x52,0x7d,0x48,0x59,0xc4]).isNone
#guard (decodeVecX86 [0x62,0xf2,0x6d,0x49,0x50,0xcb]).isNone

open NativeLower in
#guard [X86Xmm.xmm15,.xmm14,.xmm13].all fun d =>
  let args := [NativeReg.x86Vec .xmm15,.x86Vec .xmm14]
  let dot := fun signed fs => packed (.dot4 .v512 signed) args (.x86Vec d) 0 [] fs
  (dot true [.vnni]).any (fun code =>
    match code with
    | .xv (.vpxord512 a b c) :: .xv (.vpdpbusd512 e .xmm15 .xmm14) :: tail =>
      a == b && b == c && c == e && a != .xmm15 && a != .xmm14 &&
        (if a == d then tail.isEmpty else singleX86 tail (.x (.movXmm .v512 d a)))
    | _ => false) &&
  [dot true [],dot false [.vnni]].all fun alt => alt.any fun code =>
    code.countP (fun | .xv (.vpmaddwd ..) => true | _ => false) == 4 &&
    code.all fun i => V5.sameInstr .x86_64 i i

open NativeLower in
#guard Id.run do
  let d := NativeReg.x86Vec .xmm15
  let g := NativeReg.x86Gpr .r9
  let x := NativeReg.x86Vec .xmm8
  let y := NativeReg.x86Vec .xmm9
  let ops := [SimdBinOp.add,.sub,.and,.andnot,.xor,.or].map fun k => SimdOp.bin k ⟨.v512,.u32⟩
  return singleX86 (literal d 0 .v512) (.xv (.vpxord512 .xmm15 .xmm15 .xmm15)) &&
    (indexed false d g (.x86Gpr .r12) 1 192 .u64 (some .v512)).any
      (singleX86 · (.xv (.loadVecSib512 .xmm15 .r9 .r12 .one 192))) &&
    (indexed true d g (.x86Gpr .r12) 1 16 .u64 (some .v512)).any
      (singleX86 · (.xv (.storeVecSib512 .r9 .r12 .one 16 .xmm15))) &&
    (SimdOp.clmul .v512 17 :: ops).all (fun op =>
      (packed op [x,y] d 0).any fun code => code.length == 1 && code.all fun i => V5.sameInstr .x86_64 i i) &&
    [IntWidth.u8,.u16,.u32,.u64].all fun w =>
      (packed (.splat ⟨.v512,w⟩) [g] d 0).any fun code => code.length == 2

-- A width witness alone permits signed dot4. Require the entry test
-- and both implementations, with cleanup on both scalar return paths.
private def dot512 : Prog :=
  let v : ValTy PoolRef := .bits (.vec ⟨.v512,.u8⟩)
  program [{ base with
    paramVals := [(0,v),(1,v)], paramCaps := [(0,.feat .avx512)], numCaps := 2
    retVals := [word], numVals := 5
    body := .step (.pure (.simd (.dot4 .v512 true) [0]) [0,1] 2) <|
      .step (.pure (.simd (.hsum ⟨.v512,.u32⟩) [0]) [2] 3) <|
      .step (.pure .toWord [3] 4) <|
      .step (.ghost (.dropImm 0)) (.ret [4] [] {}) }]

#guard (checkedCode .x86_64 dot512).any fun code =>
  code.countP (fun | .xFeatLoad _ => true | _ => false) == 1 &&
  code.any (fun | .xv (.testImm32 .r11 256) => true | _ => false) &&
  code.countP (fun | .xv (.vpdpbusd512 ..) => true | _ => false) == 1 &&
  code.countP (fun | .xv (.vpmaddwd ..) => true | _ => false) == 4 &&
  code.countP (fun | .xv .vzeroupper => true | _ => false) == 2

private def shiftProbe (feat : IsaFeat) (w : IntWidth) (op : AluOp) : Prog :=
  let t : ValTy PoolRef := .bits (.int w)
  program [{ base with
    paramVals := [(0,t),(1,t)], paramCaps := [(0,.feat feat)], numCaps := 2
    retVals := [t], numVals := 3
    body := .step (.pure (.alu op) [0,1] 2) <|
      .step (.ghost (.dropImm 0)) (.ret [2] [] {}) }]

#guard [IntWidth.u32,.u64].all fun w =>
  [(AluOp.shl,Bmi2ShiftOp.shlx),(.sar,.sarx),(.shr,.shrx)].all fun (op,kind) =>
    (checkedCode .x86_64 (shiftProbe .avx2 w op)).any fun code =>
      code.countP (fun | .xv .cpuid => true | _ => false) == 1 &&
      code.countP (fun | .xv (.bmi2Shift k width ..) => k == kind && width == w | _ => false) == 1 &&
      code.countP (fun | .x (.alu k width ..) => k == op && width == w | _ => false) == 1

#guard [shiftProbe .avx2 .u16 .shl, shiftProbe .avx2 .u64 .ror,
        shiftProbe .ssse3 .u64 .shr, zeroPair .v256].all fun p =>
  (checkedCode .x86_64 p).any fun code =>
    !code.any fun | .xv .cpuid | .xv (.bmi2Shift ..) => true | _ => false

-- Both tests must reach their own fallbacks. Each of the four versions
-- must consume the same allocation sites and have distinct block labels.
private def dotShift : Prog :=
  let v : ValTy PoolRef := .bits (.vec ⟨.v512,.u8⟩)
  program [{ base with
    paramVals := [(0,v),(1,v),(2,word)], paramCaps := [(0,.feat .avx512),(1,.feat .avx2)]
    numCaps := 3, retVals := [word], numVals := 7
    body := .step (.pure (.simd (.dot4 .v512 true) [0]) [0,1] 3) <|
      .step (.pure (.simd (.hsum ⟨.v512,.u32⟩) [0]) [3] 4) <|
      .step (.pure .toWord [4] 5) <|
      .step (.pure (.alu .shr) [5,2] 6) <|
      .step (.ghost (.dropImm 0)) <| .step (.ghost (.dropImm 1)) (.ret [6] [] {}) }]

#guard (checkedCode .x86_64 dotShift).any fun code =>
  code.countP (fun | .xv .cpuid => true | _ => false) == 1 &&
  code.countP (fun | .xFeatLoad _ => true | _ => false) == 2 &&
  code.countP (fun | .xv (.vpdpbusd512 ..) => true | _ => false) == 2 &&
  code.countP (fun | .xv (.bmi2Shift .shrx ..) => true | _ => false) == 2 &&
  code.countP (fun | .x (.alu .shr ..) => true | _ => false) == 2

-- Validate the branch erasure on both vector targets, including the
-- ordinary entry bindings and the explicit dead-site path.
#guard arches.all fun arch => Id.run do
  let p := program [{ base with
    numVals := 5, numCaps := 6, paramVals := [(0,.bits (.vec ⟨.v128,.u8⟩))]
    body := .step (.mem (.pushStack 16 8 0 0 1 1 1 2 3 0 1 2 3)) <|
      .branch (.brAligned 2 1 4) [
        .step (.mem (.popStack 2 1 2 3 4)) (.ret [] [] {}),
        .step (.mem (.popStack 2 1 2 3 5)) (.ret [] [] {})] }]
  let .ok r := compileNative arch p [] false | return false
  return !(V2.trace r.selected).any (fun | .branch .. => true | _ => false) &&
    (compileNative arch p [(0,0,1)] false).isOk && (selectProg arch p [(0,0,0)]).toOption.isNone

open NativeLower in
#guard [IntWidth.u32,.u64].all fun w =>
  let n := w.bitWidth
  let aw := if w == .u64 then A64Width.w64 else .w32
  let one := fun op m want => (aaluImm op w .x4 .x5 m).any fun
    | [i] => V5.sameInstr .aarch64 i (raw want)
    | _ => false
  let d := A64ValReg.reg .x4
  let x := A64ValReg.reg .x5
  one .add 4095 (.addImm aw (.reg .x4) (.reg .x5) 4095 false) &&
  one .sub 4095 (.subImm aw (.reg .x4) (.reg .x5) 4095 false) &&
  [AluOp.add,.sub].all (fun op => (aaluImm op w .x4 .x5 4096).isNone) &&
  [AluOp.shl,.shr,.sar].all (fun op =>
    (aaluImm op w .x4 .x4 0).any List.isEmpty && one op n (.orrReg aw d .xzr x)) &&
  (List.range' 1 (n-1)).all (fun k =>
    one .shr k (.ubfm aw d x k (n-1)) && one .sar k (.sbfm aw d x k (n-1)) &&
    one .shl k (.ubfm aw d x (n-k) (n-1-k)) && one .and (2^k-1) (.ubfm aw d x 0 (k-1))) &&
  [0,5,10].all (fun m => (aaluImm .and w .x4 .x5 m).isNone)

-- Both overflow and underflow must clear the upper half of Xd, even in place.
open NativeLower in
#guard [AluOp.add,.sub].all fun op =>
  [0,1,4095].all fun k =>
    [0,0xffffffff,0xffffffffffffffff].all fun x =>
      let t : A64Thread := { tid := 0, gprs := fun _ => x }
      (aaluImm op .u32 .x4 .x4 k).any fun
        | [.a (.raw i)] => (a64Exec [] t i).head?.any fun e =>
          e.thread.gprs .x4 == evalAluOp op .u32 x (UInt64.ofNat k)
        | _ => false

open NativeLower in
#guard Id.run do
  let .ok r := compileNative .aarch64 (alignmentProbe 1) [] false | return false
  let some f := r.allocated.funcs.head? | return false
  let .ok fr := frame .aarch64 f {} | return false
  let fold := fun n code => foldA64 { fr with saved := [(.a64Gpr .x19,n*8),(.a64Gpr .x20,n*8+8)] } code
  let ld := fun x b => NativeInstr.av (.ldrQImm x b 64)
  let lo := NativeInstr.av (.ldrQImm .v0 (.reg .x0) 63)
  let hi := ld .v1 (.reg .x0)
  let [.av (.ldpQ .v0 .v1 (.reg .x0) 63 ..)] := fold 0 [lo,hi] | return false
  let [.av (.stpQ .v1 .v1 .sp 0 _)] :=
    fold 0 [.av (.strQImm .v1 .sp 0),.av (.strQImm .v1 .sp 1)] | return false
  unless [[lo,ld .v0 (.reg .x0)],[lo,ld .v1 .sp],[hi,lo],[lo,.dep [] [],hi],
      [lo,.av (.ldrQImm .v1 (.reg .x0) 65)],[hi,.av (.ldrQImm .v0 (.reg .x0) 65)]].all
      (fun xs => (fold 0 xs).length == xs.length) do return false
  let save := fun wr n => slot wr (.a64Gpr .x19) (8*n) ++ slot wr (.a64Gpr .x20) (8*n+8)
  let [.a (.raw (.stpOff (.reg .x19) (.reg .x20) .sp 63))] := fold 63 (save true 63) | return false
  let [.a (.raw (.ldpOff (.reg .x19) (.reg .x20) .sp 63))] := fold 63 (save false 63).reverse | return false
  let shr := raw (.ubfm .w64 (.reg .x1) (.reg .x0) 32 63)
  let mask := fun d => raw (.ubfm .w64 (.reg d) (.reg .x1) 0 15)
  let [.a (.raw (.ubfm .w64 (.reg .x1) (.reg .x0) 32 47))] := fold 0 [shr,mask .x1] | return false
  return (fold 64 (save true 64)).length == 2 && (fold 0 (save false 1)).length == 2 &&
    (fold 0 [shr,mask .x2]).length == 2 && (fold 0 [shr,.dep [] [],mask .x1]).length == 3

open NativeLower in
#guard [A64Vec.v0,.v1,.v2].all fun d =>
  let rs := [NativeReg.a64Vec .v0,.a64Vec .v1]
  let dot := fun signed => neon (.dot4 .v128 signed) rs (.a64Vec d) 0 [] [.vnni]
  let acc := if d == .v2 then d else A64Vec.v31
  let result := fun (tail : Code) => match tail with
    | [] => d == acc
    | [.av (.orr z x y)] => d != acc && z == d && x == acc && y == acc
    | _ => false
  (dot false).any (fun
    | .av (.eor a b c) :: .av (.udot z .v0 .v1) :: tail =>
      a == acc && b == acc && c == acc && z == acc && result tail
    | _ => false) &&
  (dot true).any (fun
    | .av (.eor a b c) :: .av (.ushrImm .b h .v0 7 _) :: .av (.sdot u k .v1) ::
      .av (.shlImm .s v w 8 _) :: .av (.sdot z .v0 .v1) :: tail =>
      [a,b,c,u,v,w,z].all (· == acc) && h == k && h != acc && result tail
    | _ => false)

open NativeLower in
#guard (neon (.dot4 .v128 false) [.a64Vec .v0,.a64Vec .v1] (.a64Vec .v0) 0
    [(.a64Vec .v31,.v128)] [.vnni]).any fun
  | [.av (.strQImm .v31 .sp 0 _),.av (.eor .v31 .v31 .v31),.av (.udot .v31 .v0 .v1),
     .av (.orr .v0 .v31 .v31),.av (.ldrQImm .v31 .sp 0 _)] => true
  | _ => false

-- Two independent feedback wires permit destructive dot instructions.
-- Retaining the first dot at an exit, feeding the second add from the
-- first, or using just one accumulator must disable contraction.
private def dotLoop (arch : ArchId) (single chained live : Bool) : Option NativeLower.Code := do
  let wide := arch == .x86_64
  let w := if wide then SimdWidth.v512 else .v128
  let v := VClass.vec w
  let ps := [(0,v),(1,v),(2,v),(3,v),(4,VClass.gpr)]
  let abi := callABI arch .fast (ps.map Prod.snd) [v,v]
  let fs := if wide then [IsaFeat.avx512,.vnni] else [.vnni]
  let dot := SimdOp.dot4 w wide
  let add := SimdOp.bin .add ⟨w,.u32⟩
  let a := if live then 7 else 8
  let b := if single then 6 else 10
  let endLoop := CapMachExpr.branch (.testNz 4) [.contLoop [8,b],.ret [a,b] abi]
  let body := CapMachExpr.loop [0,1] [(5,v),(6,v)] <|
    .step (.simdOp dot [2,3] 7 fs) <|
    .step (.simdOp add [5,7] 8 fs) <|
    if single then endLoop else
      .step (.simdOp dot [3,2] 9 fs) <|
      .step (.simdOp add [if chained then 8 else 6,9] 10 fs) endLoop
  let f : CapMachFunc :=
    { id := 0, cc := .fast, abi, params := ps, retCaps := [], caps := #[]
      paramCaps := fs.zipIdx.map fun (feat,i) => (i,.feat feat)
      classes := ((ps.map Prod.snd ++ List.replicate 6 v).map some).toArray
      numVals := 11, roPtrs := [], depRegs := [], body }
  let src : CapMachProg := ⟨arch,[f],[],[],0,[]⟩
  let dst ← (allocateProg src).toOption
  guard (checkSpill src dst && checkAlloc dst)
  let phys ← (lowerProg dst).toOption
  guard (checkPhys arch dst phys)
  return (← phys.funcs.head?).blocks.flatMap (·.code)

#guard arches.all fun arch =>
  [(false,false,false),(true,false,false),(false,true,false),(false,false,true)].all
    fun (single,chained,live) => (dotLoop arch single chained live).any fun code =>
      let n := if single then 1 else 2
      let extra := if single || chained || live then n else 0
      code.countP (fun | .xv (.vpdpbusd512 ..) | .av (.udot ..) => true | _ => false) == n &&
      code.countP (fun | .xv (.vpadd512 .u32 ..) | .av (.add .s ..) => true | _ => false) == extra &&
      code.countP (fun | .xv (.vpxord512 ..) | .av (.eor ..) => true | _ => false) == extra

private def dot128 (signed witnessed ordered : Bool) : Prog :=
  let v : ValTy PoolRef := .bits (.vec ⟨.v128,.u8⟩)
  let caps : List (CapTy PoolRef) := if witnessed then [.feat .vnni] else []
  let caps := if ordered then .effect .sync :: caps else caps
  let ret := Expr.ret [2] (if ordered then [0] else []) {}
  let body := Expr.step (.pure (.simd (.dot4 .v128 signed)) [0,1] 2) <|
    if witnessed then .step (.ghost (.dropImm (if ordered then 1 else 0))) ret else ret
  program [{ base with
    paramVals := [(0,v),(1,v)], paramCaps := caps.zipIdx.map Prod.swap, numCaps := caps.length+1
    retVals := [.bits (.vec ⟨.v128,.u32⟩)], numVals := 3, retCaps := if ordered then [.effect .sync] else []
    body := if ordered then .step (.effect (.fence (.mem .acquire .system) 0 [] [])) body else body }]

#guard [false,true].all fun signed => [false,true].all fun witnessed => [false,true].all fun ordered =>
  (checkedCode .aarch64 (dot128 signed witnessed ordered)).any fun code =>
    code.countP (fun | .aFeatLoad .x16 => true | _ => false) == (if witnessed then 0 else 1) &&
    code.countP (fun | .av (.udot ..) => true | _ => false) == (if signed then 0 else 1) &&
    code.countP (fun | .av (.sdot ..) => true | _ => false) == (if signed then 2 else 0) &&
    code.any (fun | .av (.uxtl ..) => true | _ => false) == !witnessed

#guard Id.run do
  let [f] := dot512.funcs | return false
  let f := { f with paramCaps := f.paramCaps ++ [(1,.feat .vnni)], numCaps := 3,
                    body := .step (.ghost (.dropImm 1)) f.body }
  let some code := checkedCode .x86_64 (program [f]) | return false
  return !code.any (fun | .xFeatLoad .. | .xv (.vpmaddwd ..) => true | _ => false) &&
    code.countP (fun | .xv (.vpdpbusd512 ..) => true | _ => false) == 1

-- A scalar join within a witnessed function remains AVX-capable. Cleanup
-- belongs after the scalar arithmetic at the return boundary.
#guard [(IsaFeat.avx2,SimdWidth.v256),(.avx512,.v512)].all fun (feat,w) =>
  let sh : SimdShape := ⟨w,.u64⟩
  let f := { base with
    numVals := 5, numCaps := 3, paramVals := [(0,word)], paramCaps := [(0,.feat feat)], retVals := [word]
    body := .jp 0 [(1,word)] [(2,.stackTop 0 0)] {}
      (.step (.pure (.alu .add) [1,1] 2) (.ret [2] [] {})) <|
      .step (.pure (.simd (.splat sh) [0]) [0] 3) <|
      .step (.pure (.simd (.extract sh 0) [0]) [3] 4) <|
      .step (.ghost (.dropImm 0)) (.jmp 0 [4] [1] {}) }
  (checkedCode .x86_64 (program [f])).any fun code =>
    code.countP (fun | .xv .vzeroupper => true | _ => false) == 1 &&
    (code.zip code.tail).any (fun | (.xv .vzeroupper,.x .ret) => true | _ => false)

open NativeLower in
#guard Id.run do
  let .ok r := compileNative .x86_64 (zeroPair .v256) [] false | return false
  let some f := r.allocated.funcs.head? | return false
  let .ok fr := frame .x86_64 f {} | return false
  let fold := foldSlotCopies { fr with spills := #[16,24] }
  let store := NativeInstr.x (.storeMem .u64 .rsp 16 .r8)
  let load := NativeInstr.x (.loadMem .u64 .r9 .rsp 16)
  let [s,.x (.movReg .r9 .r8)] := fold [store,load] | return false
  let [t] := fold [store,.x (.loadMem .u64 .r8 .rsp 16)] | return false
  return V5.sameInstr .x86_64 s store && V5.sameInstr .x86_64 t store &&
    (fold [store,.dep [] [],load]).length == 3 &&
    (fold [store,.x (.loadMem .u32 .r8 .rsp 16)]).length == 2 &&
    (fold [store,.x (.loadMem .u64 .r8 .rsp 24)]).length == 2 &&
    (foldSlotCopies { fr with spills := #[] } [store,.x (.loadMem .u64 .r8 .rsp 16)]).length == 2

-- A reload through two fallthrough guards may reuse the first GPR.
-- A second predecessor, clobber, partial write or barrier breaks the fact.
open NativeLower in
#guard Id.run do
  let .ok r := compileNative .x86_64 (zeroPair .v256) [] false | return false
  let some f := r.allocated.funcs.head? | return false
  let .ok fr := frame .x86_64 f {} | return false
  let fr := { fr with spills := #[16,24] }
  let load := NativeInstr.x (.loadMem .u64 .r8 .rsp 16)
  let reload := NativeInstr.x (.loadMem .u64 .rdx .rsp 16)
  let guarded := fun target => foldSlotBlocks fr [
    ⟨0,[load,.x (.cmpReg .rax .r8),.x (.jcc .lt (0,target))]⟩,
    ⟨1,[.x (.cmpImm .rbx 7),.x (.jcc .lt (0,3))]⟩,
    ⟨2,[reload]⟩,⟨3,[.x .ret]⟩]
  let [_,_,⟨_,[.x (.movReg .rdx .r8)]⟩,_] := guarded 3 | return false
  let [_,_,⟨_,[.x (.loadMem ..)]⟩,_] := guarded 2 | return false
  let [_,_,.x (.movReg .rdx .rax)] := foldSlotCopies fr
    [load,.x (.storeMem .u64 .rsp 16 .rax),reload] | return false
  let [_,_,.x (.movReg .rdx .r8)] := foldSlotCopies fr
    [load,.x (.storeMem .u64 .rsp 24 .rax),reload] | return false
  return [NativeInstr.x (.movReg .r8 .rax),.xv (.xor32 .r8),.x (.callDirect 1),
    .x (.storeMem .u8 .rsp 17 .rax),.x .compilerFence,.dep [] []].all fun i =>
      match foldSlotCopies fr [load,i,reload] with
      | [_,_,.x (.loadMem ..)] => true
      | _ => false

end LambekBackend.NativeTests
