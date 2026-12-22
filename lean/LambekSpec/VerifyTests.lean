import LambekSpec.Verify

namespace LambekSpec.VerifyTests
open Verify

private def word : V := .bits (.int .u64)

private def done : Expr := .ret [] [] {}
private def top : C := .stackTop 0 0
private def base : Func := {
  id := 0, paramVals := [], paramCaps := [], retVals := [], retCaps := []
  body := done, numVals := 0, numCaps := 1, numPacks := 0 }

private def program (f : Func) : Prog :=
  { funcs := [f], main := 0, schema := [], packs := [], sigs := [], externs := [], statics := [] }

private def rejects (p : Prog) : Bool :=
  match verifyProg p with
  | .error _ => true
  | .ok _ => false

private def bad (f : Func) := rejects (program f)

-- (a,b,n) ↦ (b,a+b,n-1), with the enclosing join as the zero case.
private def fib : Func := { base with
  paramVals := [(0,word)], retVals := [word], numVals := 10, numCaps := 3
  body := .step (.pure (.const .u64 0) [] 1) <|
    .step (.pure (.const .u64 1) [] 2) <|
    .jp 0 [(3,word)] [(1,top)] {} (.ret [3] [] {}) <|
    .loop [1,2,0] [0] {} [(4,word),(5,word),(6,word)] [(2,top)] {} <|
    .branch (.brNz 6 7) [
      .step (.pure (.alu .add) [4,5] 8) <|
      .step (.pure (.alu .sub) [6,2] 9) <| .contLoop [5,8,9] [2] {},
      .jmp 0 [4] [2] {}] }

theorem fibonacci : verifyProg (program fib) = .ok () := rfl

private def l := PosExpr.var 0
private def h := PosExpr.var 1
private def q : FuncQuant := { forallNoms := ⟨[0],[],[],[],[],[]⟩, forallPos := [0,1] }
private def takeWindow (stride k mid : Nat) : Func := { base with
  quant := q, paramVals := [(0,.len stride l h)], numVals := 3
  body := .branch (.brTakeBytes 0 k mid 1 2) [done,done] }

theorem takeWindowOk : verifyProg (program (takeWindow 1 8 2)) = .ok () := rfl
theorem takeZeroReject : bad (takeWindow 1 0 2) = true := rfl
theorem takeStridedReject : bad (takeWindow 8 8 2) = true := rfl
theorem takeStaleMidReject : bad (takeWindow 1 8 1) = true := rfl

private def u : E := .bits (.int .u64)
private def boxArm : PackArm := {
  existsQuant := { cells := [0], pos := [0,1] }
  valTypes := [.ptr (.bits (.int .u64)) (.cell 0) l h], zeroValWits := [.isOne 8 l h]
  hiddenCaps := [.base 0 l h,.mem (.bits (.int .u64)) 0 l h full] }
private def empty : PackArm := {valTypes := []}
private def box : PackDecl := { disc := .unit, slotCount := 1, arms := [boxArm] }
private def optBox : PackDecl := {box with disc := .nicheNull 0, arms := [empty,boxArm]}
private def boxes (f : Func) : Prog := { program f with packs := [(0,box)] }
private def wit : ExistsWits := {cells := [(0,0)], pos := [(0,l),(1,h)]}

private def wrap : Func := { base with
  quant := q, paramVals := [(0,.ptr u (.cell 0) l h),(1,.isOne 8 l h)]
  paramCaps := [(0,.base 0 l h),(1,.mem u 0 l h full)]
  numVals := 6, numCaps := 8, numPacks := 1
  body := .step (.mem (.mkPack 0 [] 0 0 wit none [2] (some 3) [0] [1] [0,1])) <|
    .step (.mem (.openPack 0 [] 0 {cells := [1],pos := [2,3]} [2] (some 3) [3] [4] [4,5])) <|
    .step (.ghost (.dropMem 5 6)) <| .step (.ghost (.uncastMem 5 3 (some (6,7)))) <|
    .step (.mem (.freeCell 5 4 7)) done }

private def dispose (r b m j k : Nat) : Expr :=
  .step (.ghost (.dropMem m j)) <| .step (.ghost (.uncastMem (r+2) r (some (j,k)))) <|
  .step (.mem (.freeCell (r+2) b k)) done

theorem boxRoundTrip : verifyProg (boxes wrap) = .ok () := rfl

private def optionBox : Func := { base with
  numVals := 4, numCaps := 6, numPacks := 1
  body := .step (.mem (.mkPack 1 [] 0 0 {} none [0] (some 1) [] [] [])) <|
    .branch (.brOpenPack 1 [] 0 none [0] (some 1)
      [⟨{},[],[],[]⟩,⟨{cells := [0],pos := [0,1]},[1],[2],[2,3]⟩]) [done,dispose 1 2 3 4 5] }

theorem optionRoundTrip : verifyProg {program optionBox with packs := [(1,optBox)]} = .ok () := rfl

private def push (next : Expr) : Expr := .step (.mem (.pushStack 16 8 0 0 1 1 0 1 2 0 1 2 3)) next
private def pop (next : Expr) : Expr := .step (.mem (.popStack 1 1 2 3 4)) next
private def stack : Func := { base with
  numVals := 6, numCaps := 9
  body := push <| .step (.mem (.pushStack 8 8 1 2 3 2 3 4 5 1 4 5 6)) <|
    .step (.mem (.popStack 4 4 5 6 7)) <| .step (.mem (.popStack 1 7 2 3 8)) done }

theorem lifo : verifyProg (program stack) = .ok () := rfl

private def linear : E := .pack 0 [] [.ptr]
private def mem (m : MemPerm) : C := .mem linear 0 l h m
private def loan : Func := { base with
  quant := q
  paramVals := [(0,.ptr linear (.cell 0) l h),(1,.isOne 8 l h)]
  paramCaps := [(0,mem full)], retVals := [word], retCaps := [mem full]
  numVals := 7, numCaps := 9, numPacks := 1
  body := .step (.ghost (.poolNew 0 2 (.ro true))) <|
    .step (.ghost (.deposit 2 2 0 0 3)) <|
    .step (.ghost (.splitCap 2 4 5 .half .half)) <|
    .step (.mem (.load 2 1 4 [] none [3] (some (0,none)))) <|
    .step (.mem (.openPack 0 [] 0 {pos := [2,3]} [3] (some 5) [4] [5] [])) <|
    .step (.mem (.load 4 5 4 [] none [6] none)) <|
    .step (.ghost (.joinCap 4 5 6)) <|
    .step (.ghost (.poolDestroy 6 7)) <|
    .step (.ghost (.redeem 7 3 8)) <|
    .step (.ghost (.dropImm 7)) (.ret [6] [8] {}) }

theorem poolRoDeepBorrow : verifyProg (boxes loan) = .ok () := rfl

private def branded : Func := { base with
  numCaps := 2, body := .step (.ghost (.brandNew 7 1)) (.step (.ghost (.dropBrand 1)) done) }

theorem brand : verifyProg (program branded) = .ok () := rfl

private def cast : Func := { base with
  numVals := 7, numCaps := 9
  body := push <| .branch (.brAligned 1 8 3) [
    .branch (.brDivLen 0 8 4) [
      .step (.ghost (.castMem u 5 1 3 4 3 4)) <|
      .step (.ghost (.uncastMem 6 5 (some (4,5)))) <| .step (.mem (.popStack 6 1 2 5 6)) done,
      .step (.mem (.popStack 1 1 2 3 7)) done],
    .step (.mem (.popStack 1 1 2 3 8)) done] }

theorem alignedCast : verifyProg (program cast) = .ok () := rfl

private def pair (f g : Func) : Prog := { program f with funcs := [f,{g with id := 1}] }
private def tailFn : Func := { base with body := .tailCall (.direct 1) [] [] {} {} }
theorem tailCall : verifyProg (pair tailFn base) = .ok () := rfl

private def sync : C := .effect .sync
private def parent : Func := { base with
  paramCaps := [(0,sync)], retCaps := [sync], numCaps := 3, numVals := 1
  body := .branch (.brSpawn 1 [] [] 0 0 0 2 {}) [
    .threadJoin 0 2 [] [] {} (.ret [] [0] {}),.ret [] [0] {}] }

theorem forkJoin : verifyProg (pair parent base) = .ok () := rfl

private def fnPack : PackDecl := { box with arms := [{valTypes := [.fnPtr 0]}] }
private def ptrArm : PackArm := {
  existsQuant := {pos := [0,1]}, valTypes := [.ptr (.bits (.int .u64)) (.pool .static) l h]
  zeroValWits := [.isOne 8 l h] }
private def bufArm : PackArm := { ptrArm with
  valTypes := ptrArm.valTypes ++ [.len 8 l h], zeroValWits := [.ltPos l h] }
private def rptr : PackDecl := { box with arms := [ptrArm] }
private def rbuf : PackDecl := { optBox with slotCount := 2, arms := [empty,bufArm] }
private def target : StaticDecl :=
  ⟨0,8,.bits (.int .u64),List.replicate 24 0,[]⟩
private def table : StaticDecl :=
  ⟨1,8,.pack 0 [] [.word false],List.replicate 8 0,[.fnPtr 0 0]⟩
private def ref : StaticDecl :=
  ⟨2,8,.pack 1 [] [.ptr],List.replicate 8 0,[.staticPtr 0 0 8]⟩
private def buf : StaticDecl :=
  ⟨3,8,.pack 2 [] [.optPtr,.word false],List.replicate 8 0 ++ encodeBytesNat 8 2,[.staticPtr 0 0 8]⟩
private def rodata : Prog := { program base with
  sigs := [(0,signature base)], packs := [(0,fnPack),(1,rptr),(2,rbuf)]
  statics := [target,table,ref,buf,{buf with id := 4, bytes := List.replicate 16 0, relocs := []}] }

theorem typedStatics : verifyProg rodata = .ok () := rfl

-- Use one indexed environment for the thirteen malformed declarations.
private def malformed : List StaticDecl := [
  {ref with relocs := []}, -- missingReloc
  {ref with relocs := ref.relocs ++ ref.relocs}, -- duplicateReloc
  {table with relocs := [.fnPtr 0 7]}, -- unknownFunction
  {table with relocs := [.staticPtr 0 0 0]}, -- wrongReloc
  {table with relocs := [.fnPtr 1 0]}, -- misalignedSlot
  {target with bytes := [0]}, -- shortArray
  {ref with align := 4}, -- weakAlign
  {ref with relocs := [.staticPtr 0 0 24]}, -- onePast
  {ref with relocs := [.staticPtr 0 0 3]}, -- unaligned
  {ref with relocs := [.staticPtr 0 1 0]}, -- wrongType
  {buf with relocs := [.staticPtr 0 0 16]}, -- overrun
  {buf with relocs := []}, -- nonzeroPadding
  {target with relocs := [.fnPtr 0 0]} -- stray
]

theorem staticRejections : (index rodata).any (fun e =>
    malformed.all fun d => !staticOK e d) = true := rfl

private def withCap (t : C) : Func := { base with paramCaps := [(0,t)], numCaps := 2 }
theorem leak : bad (withCap sync) = true := rfl
theorem doubleUse : bad {withCap sync with retCaps := [sync,sync], body := .ret [] [0,0] {}} =
    true := rfl
theorem noWeakening : bad {withCap sync with body := .step (.ghost (.dropImm 0)) done} = true := rfl
theorem noContraction : bad {withCap sync with
    body := .step (.ghost (.dupImm 0 2 3)) (.ret [] [2,3] {}), retCaps := [sync,sync],
    numCaps := 4} = true := rfl
theorem valueGap : bad {base with
    body := .step (.pure (.const .u64 0) [] 1) done, numVals := 2} = true := rfl
theorem capGap : bad {base with
    body := .step (.ghost (.brandNew 1 2)) (.step (.ghost (.dropBrand 2)) done), numCaps := 3} =
    true := rfl
private def freshOption (pv : Nat) : Prog :=
  let f := {base with
    body := .step (.mem (.mkPack 0 [] 0 pv {} none [0] none [] [] [])) done
    numVals := 1, numPacks := pv+1}
  {program f with packs := [(0,{rptr with disc := .nicheNull 0, arms := [empty,ptrArm]})]}
theorem packageGap : rejects (freshOption 1) = true := rfl
theorem packageDense : verifyProg (freshOption 0) = .ok () := rfl
theorem wrongCount : bad {base with numVals := 1} = true := rfl
theorem loopFrame : bad {withCap sync with
    body := .loop [] [1] {} [] [(2,top)] {} done, numCaps := 3} = true := rfl
theorem capture : bad {withCap sync with
    body := .jp 0 [] [(2,top)] {} (.ret [] [0] {}) (.ret [] [0] {}), numCaps := 3,
    retCaps := [sync]} = true := rfl
theorem convention : rejects (pair tailFn {base with cc := .sysv}) = true := rfl
theorem tailCycle : bad {base with body := .tailCall (.direct 0) [] [] {} {}} = true := rfl
theorem indirectCycle : rejects {program base with
    sigs := [(0,signature base)], funcs := [{base with
      numVals := 1, body := .step (.mem (.mkFnPtr 0 0 0)) (.call (.indirect 0) [] [] [] [] {} {} done)}]} =
    true := rfl
theorem tauDisabled : bad {withCap (.effect .tau) with body := .trap 0} = true := rfl
theorem stackInSig : bad (withCap top) = true := rfl
theorem unbalanced : bad {base with body := push done, numVals := 3, numCaps := 4} = true := rfl
theorem escapes : bad {base with
    quant := {existsQuant := {cells := [0],pos := [0,1]}}, retVals := [.ptr byte (.cell 0) l h]
    body := push (pop (.ret [1] [] wit)), numVals := 3, numCaps := 5} = true := rfl
theorem escapesOffset : bad {base with
    quant := {existsQuant := {pos := [1]}}
    body := push (pop (.ret [] [] {pos := [(1,.offset 0 1)]})), numVals := 3, numCaps := 5} =
    true := rfl

theorem linearDrop : rejects (boxes {loan with
    paramVals := [], retVals := [], numVals := 0, numPacks := 0, numCaps := 3,
    body := .step (.ghost (.dropMem 0 2)) (.ret [] [2] {}), retCaps := [mem .uninit]}) =
    true := rfl
theorem roStoreReject : rejects (program { base with
    quant := q, paramVals := [(0,.ptr u (.cell 0) l h),(1,.isOne 8 l h),(2,word)]
    paramCaps := [(0,.mem u 0 l h full)], retCaps := [.mem u 0 l h full]
    numVals := 4, numCaps := 6
    body := .step (.ghost (.poolNew 0 2 (.ro true))) <|
      .step (.ghost (.deposit 3 2 0 0 3)) <|
      .step (.mem (.store 3 1 2 [] none [2])) <|
      .step (.ghost (.poolDestroy 2 4)) <|
      .step (.ghost (.redeem 4 3 5)) <|
      .step (.ghost (.dropImm 4)) (.ret [] [5] {}) }) = true := rfl
theorem roStoreBorrowedPackReject : rejects (boxes { base with
    quant := { forallNoms := ⟨[0,1],[],[],[],[],[]⟩, forallPos := [0,1,2,3] }
    paramVals := [(0,.ptr linear (.cell 0) l h),(1,.isOne 8 l h),
      (2,.ptr linear (.cell 1) (.var 2) (.var 3)),(3,.isOne 8 (.var 2) (.var 3))]
    paramCaps := [(0,mem full),(1,.mem linear 1 (.var 2) (.var 3) .uninit)]
    retCaps := [mem full,.mem linear 1 (.var 2) (.var 3) full]
    numVals := 6, numCaps := 9, numPacks := 1
    body := .step (.ghost (.poolNew 0 3 (.ro true))) <|
      .step (.ghost (.deposit 4 3 0 0 4)) <|
      .step (.mem (.load 4 1 3 [] none [5] (some (0,none)))) <|
      .step (.mem (.put 2 3 1 5 [] none [5] (some 3))) <|
      .step (.ghost (.poolDestroy 3 6)) <|
      .step (.ghost (.redeem 6 4 7)) <|
      .step (.ghost (.dropImm 6)) (.ret [] [7,5] {}) }) = true := rfl
private def uninitBox : PackDecl := { box with
  arms := [{ boxArm with hiddenCaps := [.base 0 l h, .mem (.bits (.int .u64)) 0 l h .uninit] }] }
theorem roUninitBoxReject : rejects { program { loan with
    body := .step (.ghost (.poolNew 0 2 (.ro true))) <|
      .step (.ghost (.deposit 2 2 0 0 3)) <|
      .step (.mem (.load 2 1 2 [] none [3] (some (0,none)))) <|
      .step (.mem (.openPack 0 [] 0 {pos := [2,3]} [3] (some 2) [4] [5] [])) <|
      .step (.ghost (.poolDestroy 2 4)) <|
      .step (.ghost (.redeem 4 3 5)) <|
      .step (.ghost (.dropImm 4)) (.ret [3] [5] {})
    numVals := 6, numCaps := 6 } with packs := [(0,uninitBox)] } = true := rfl
private def atomicBox : PackDecl := { box with
  arms := [{ boxArm with hiddenCaps := [.base 0 l h, .atomic (.scalar .u64) 0 l h .one] }] }
theorem packableAtomic : verifyProg { program { base with
    quant := q, paramVals := [(0,.ptr u (.cell 0) l h),(1,.isOne 8 l h)]
    paramCaps := [(0,.base 0 l h),(1,.atomic (.scalar .u64) 0 l h .one)]
    numVals := 6, numCaps := 9, numPacks := 1
    body := .step (.mem (.mkPack 0 [] 0 0 wit none [2] (some 3) [0] [1] [0,1])) <|
      .step (.mem (.openPack 0 [] 0 {cells := [1],pos := [2,3]} [2] (some 3) [3] [4] [4,5])) <|
      .step (.ghost (.demoteAtomic 3 4 5 none 6)) <|
      .step (.ghost (.dropMem 6 7)) <|
      .step (.ghost (.uncastMem 5 3 (some (7,8)))) <|
      .step (.mem (.freeCell 5 4 8)) done } with packs := [(0,atomicBox)] } = .ok () := rfl
theorem roAtomicBoxReject : rejects { program { loan with
    body := .step (.ghost (.poolNew 0 2 (.ro true))) <|
      .step (.ghost (.deposit 2 2 0 0 3)) <|
      .step (.mem (.load 2 1 2 [] none [3] (some (0,none)))) <|
      .step (.mem (.openPack 0 [] 0 {pos := [2,3]} [3] (some 2) [4] [5] [])) <|
      .step (.ghost (.poolDestroy 2 4)) <|
      .step (.ghost (.redeem 4 3 5)) <|
      .step (.ghost (.dropImm 4)) (.ret [3] [5] {})
    numVals := 6, numCaps := 6 } with packs := [(0,atomicBox)] } = true := rfl
theorem fractionalLinear : rejects (boxes {loan with
    paramCaps := [(0,mem (.read (.share .half)))]}) = true := rfl
private def capValid (p : Prog) (s : NomScope) (c : C) := (index p).any fun e => validC e s c
theorem staticRwRejected : capValid (program base) (q.scope?.getD {})
    (.poolCap .static .imm .rw) = false := rfl
private def outer : PackArm := {ptrArm with
  valTypes := [.ptr (.bits (.int .u64)) (.pool (.param 0)) l h], hiddenCaps := [.poolCap (.param 0) .imm (.ro true)] }
theorem outerLinear : storableKind? {box with poolArity := 1, arms := [outer]} = none := rfl
theorem emptyPointer : storableKind? {box with arms := [{ptrArm with zeroValWits := []}]} = none := rfl
theorem unusedNz : storableKind? {rbuf with
    arms := [empty,{ptrArm with valTypes := ptrArm.valTypes ++ [.nz]}]} = none := rfl
theorem cycle : verifySchema {program base with
    schema := [(0,⟨8,8,.unit,[⟨[⟨0,.data 0⟩],[]⟩],0⟩)]} = false := rfl
theorem overlap : verifySchema {program base with
    schema := [(0,⟨8,8,.unit,[⟨[⟨0,.bits (.int .u64)⟩],[(4,4)]⟩],0⟩)]} = false := rfl

private def localCap : C := .opaque 1 2
private def localChild : Func := {withCap localCap with retCaps := [localCap], body := .ret [] [0] {}}
private def localParent : Func := {parent with
  paramCaps := [(0,sync),(1,localCap)], retCaps := [sync,localCap], numCaps := 5
  body := .branch (.brSpawn 1 [] [1] 0 0 0 3 {}) [
    .threadJoin 0 3 [] [4] {} (.ret [] [0,4] {}),.ret [] [0,1] {}] }
theorem noSend : rejects (pair localParent localChild) = true := rfl

private def childBrand : Func := {base with quant := {forallNoms := ⟨[],[],[0],[],[],[]⟩}}
private def escapeBrand : Func := {parent with
  quant := {existsQuant := {handles := [0]}}
  retCaps := [sync,.threadHandle 0 1 {brands := [(0,7)]}]
  body := .step (.ghost (.brandNew 7 2)) <| .branch (.brSpawn 1 [] [] 0 0 0 3 {brands := [(0,7)]})
    [.step (.ghost (.dropBrand 2)) (.ret [] [0,3] {handles := [(0,0)]}),done]
  numCaps := 4 }
theorem suspendedBrand : rejects (pair escapeBrand childBrand) = true := rfl

-- The arm-zero prefix must end before its niche.
private def taggedPayload : PackDecl := {rbuf with
  arms := [{valTypes := [.nz]},{ptrArm with valTypes := ptrArm.valTypes ++ [.nz]}] }
theorem overwrittenNiche : storableKind? taggedPayload = none := rfl
theorem trailingNiche : storableKind? {taggedPayload with
    disc := .nicheNull 1, arms := [{valTypes := [.nz]},
      {ptrArm with valTypes := .nz :: ptrArm.valTypes}]} = some [.word true,.optPtr] := rfl

private def ranged : PackArm := {
  existsQuant := {pos := [0]}
  valTypes := [.ptr (.bits (.int .u64)) (.pool .static) l (.offset 0 16),.len 8 l (.offset 0 16)] }
private def slice (n : Nat) : Bool :=
  verifyStaticBytes {rodata with packs := [(2,{rbuf with arms := [empty,ranged]})]}
    {buf with bytes := List.replicate 8 0 ++ encodeBytesNat 8 n}
theorem concreteLength : slice 2 = true := rfl
theorem inconsistentLength : slice 3 = false := rfl

private def loanChild (move : Bool) : Func := {base with
  quant := q, paramVals := [(0,.ptr byte (.cell 0) l h)]
  paramCaps := if move then [(0,.mem byte 0 l h .uninit)] else []
  retCaps := if move then [.mem byte 0 l h .uninit] else []
  body := .ret [] (if move then [0] else []) {}, numVals := 1, numCaps := if move then 2 else 1 }

private def stackLoan (move : Bool) : Prog :=
  let sub : CallSubst := {cells := [(0,0)], pos := [(0,l),(1,h)]}
  let restore := fun m j => Expr.step (.mem (.popStack 1 2 3 m j)) (.ret [] [0] {})
  let f := {parent with
    body := .step (.mem (.pushStack 8 8 0 0 1 1 0 1 2 1 2 3 4)) <|
      .branch (.brSpawn 1 [1] (if move then [4] else []) 0 0 3 5 sub)
        [.threadJoin 3 5 [] (if move then [6] else []) {}
          (if move then restore 6 7 else restore 4 6), restore 4 (if move then 8 else 7)]
    numVals := 4, numCaps := if move then 9 else 8 }
  pair f (loanChild move)

theorem stackTransferred : verifyProg (stackLoan true) = .ok () := rfl
theorem stackUnprotected : rejects (stackLoan false) = true := rfl

-- A1: exit and trap are true initial objects (no guard y.finish).
theorem exitWithLiveCaps : verifyProg (program { base with
    paramVals := [(0,word)], paramCaps := [(0,.effect .exit),(1,.effect .io)]
    numVals := 4, numCaps := 6
    body := .step (.mem (.pushStack 16 8 0 0 1 1 1 2 3 2 3 4 5)) (.exit 0 0) }) = .ok () := rfl
theorem trapWithLiveCaps : verifyProg { program { base with
    paramCaps := [(0,.effect .tau),(1,.effect .io)], numCaps := 3
    body := .trap 0 } with hasTau := true } = .ok () := rfl

-- A2: recursive .unit niche forwarding in PackDecl and ContainerLayout.
private def wrapBox : PackDecl := {
  disc := .unit, slotCount := 1
  arms := [{ existsQuant := {packs := [0]}, valTypes := [.packSlot 0 [] 0 0 false .own],
             hiddenCaps := [.packCap 0 [] 0] }] }
private def optWrapBox : PackDecl := {
  disc := .nicheNull 0, slotCount := 1
  arms := [empty, { existsQuant := {packs := [0]}, valTypes := [.packSlot 1 [] 0 0 false .own],
                    hiddenCaps := [.packCap 1 [] 0] }] }
theorem recursivePackNiche : verifyPacks { program base with
    packs := [(0,box),(1,wrapBox),(2,optWrapBox)] } = true := rfl
private def innerStruct : ContainerLayout :=
  ⟨16, 8, .unit, [⟨[⟨0,.bits (.int .u64)⟩, ⟨8,.pack 0 [] [.ptr]⟩], []⟩], 0⟩
private def nicheOuter : ContainerLayout :=
  ⟨16, 8, .nicheZero 8, [⟨[], [(0,8)]⟩, ⟨[⟨0,.data 0⟩], []⟩], 0⟩
theorem recursiveContainerNiche : verifySchema { program base with
    schema := [(0,innerStruct),(1,nicheOuter)], packs := [(0,box)] } = true := rfl

-- A3: uncastMem on .pool (Pod -> byte, preserving dep).
theorem poolUncastPod : verifyProg (program { base with
    quant := { forallNoms := ⟨[],[0],[],[],[],[]⟩, forallPos := [0,1] }
    paramVals := [(0,.ptr u (.pool (.var 0) true) l h)]
    retVals := [.ptr byte (.pool (.var 0) true) l h]
    numVals := 2, numCaps := 1
    body := .step (.ghost (.uncastMem 1 0 none)) (.ret [1] [] {}) }) = .ok () := rfl

-- A4 + 4b-I: brNz on len yields ltPos (0-slot), and static .bits/.cut/.ltPos.
theorem brNzLenLtPos : verifyProg { program { base with
    quant := { forallPos := [0,1] }
    paramVals := [(0,.ptr u (.pool .static) l h),(1,.len 8 l h)]
    numVals := 5, numCaps := 1, numPacks := 1
    body := .branch (.brNz 1 2) [
      .step (.mem (.mkPack 2 [] 1 0 {pos := [(0,l),(1,h)]} none [3,4] none [0,1] [2] [])) done,
      done] } with packs := [(2,rbuf)] } = .ok () := rfl

-- A7: existential loop over a stack buffer works, while escaping through jp still fails.
private def stackPosLoop : Func := { base with
  numVals := 7, numCaps := 8
  body := push <|
    .loop [0] [1,2,3] {pos := [(2,l)]}
      [(3,.len 1 (.var 2) h)]
      [(4,.stackTop 1 1),(5,.stackFrame 0 l h 0 16 8 0 1),(6,.mem byte 0 l h .uninit)]
      {pos := [2]} <|
    .branch (.brUnconsLen 3 3 4 5 6) [
      .step (.mem (.popStack 1 4 5 6 7)) done,
      .contLoop [6] [4,5,6] {pos := [(2,.var 3)]} ] }
theorem stackPosLoopOk : verifyProg (program stackPosLoop) = .ok () := rfl
theorem stackJpEscapeReject : bad { base with
  quant := {existsQuant := {cells := [0], pos := [0,1]}}
  retVals := [.ptr byte (.cell 0) l h]
  numVals := 4, numCaps := 6
  body := push <|
    .jp 0 [(3,.ptr byte (.cell 1) (.var 2) (.var 3))] [(4,top)]
      {cells := [1], pos := [2,3]}
      (.ret [3] [] {cells := [(0,1)], pos := [(0,.var 2),(1,.var 3)]}) <|
    pop (.jmp 0 [1] [5] {cells := [(1,0)], pos := [(2,l),(3,h)]}) } = true := rfl

-- A8: mkFnPtr rejects .bare, and ModuleIface checks sigs.
theorem bareFnPtrReject : rejects { program base with
    sigs := [(0,signature base)]
    funcs := [{ base with numVals := 1, body := .step (.mem (.mkFnPtr 0 1 0)) done },
              { base with id := 1, cc := .bare }] } = true := rfl
theorem ifaceSigsMismatch : rejects { program base with
    sigs := [(0,signature base)]
    iface := some ⟨[],[],[],[],[]⟩ } = true := rfl

private def bytesV : V := .bits (.vec ⟨.v128,.u8⟩)
private def halfV : V := .bits (.vec ⟨.v128,.u16⟩)
private def wideV : V := .bits (.vec ⟨.v256,.u64⟩)
private def env64 : Env := ⟨program base,.nil,.nil,.nil,.nil,.nil,.nil,.nil⟩
private def inputs : Ctx := {
  vs := #[some bytesV,some halfV,some wideV,some word,some (.bits (.int .u8))]
  cs := #[some (.feat .avx2),some (.feat .vpclmul),some (.feat .pclmul)] }

example : pureType env64 inputs (.unop (.popcnt .u8)) [4] = some (.bits (.int .u8)) := rfl
example : pureType env64 inputs (.unop (.popcnt .u8)) [3] = none := rfl
example : pureType env64 inputs (.select .u64) [4,3,3] = some word := rfl
example : pureType env64 inputs (.select .u64) [4,4,3] = none := rfl
example : pureType env64 inputs (.simd (.clmul .v256 17) [0,1]) [2,2] = some wideV := rfl
example : pureType env64 inputs (.simd (.clmul .v256 17) [0]) [2,2] = none := rfl
example : pureType env64 inputs (.simd (.clmul .v256 17) [1,0]) [2,2] = none := rfl
example : pureType env64 inputs (.simd (.clmul .v256 17) [0,2]) [2,2] = none := rfl
example : pureType env64 inputs (.simd (.permute .v128) [0]) [0,0] = none := rfl
example : simd env64 inputs [0] (.bitcast ⟨.v128,.u8⟩ ⟨.v128,.u16⟩) [] = some halfV := rfl
example : simd env64 inputs [0] (.bitcast ⟨.v128,.u8⟩ ⟨.v256,.u16⟩) [] = none := rfl
example : simd env64 inputs [0,0] (.permute .v128) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.alignr .v128 1) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.alignr .v128 0) [] = none := rfl
example : simd env64 inputs [0,0] (.alignr .v128 16) [] = none := rfl
example : simd env64 inputs [0] (.bitmask ⟨.v128,.u8⟩) [] = some word := rfl
example : simd env64 inputs [0] (.widen .v128 .u8 true true) [] = some halfV := rfl
example : simd env64 inputs [2] (.widen .v256 .u64 true true) [0] = none := rfl
example : simd env64 inputs [1,1] (.narrow .v128 .u16 none) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.narrow .v128 .u8 none) [] = none := rfl
example : simd env64 inputs [0,0] (.dot4 .v128 false) [] = some (.bits (.vec ⟨.v128,.u32⟩)) := rfl
example : simd env64 inputs [0,0,0] (.select .v128) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .andnot ⟨.v128,.u8⟩) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .uaddSat ⟨.v128,.u8⟩) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .usubSat ⟨.v128,.u8⟩) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .saddSat ⟨.v128,.u8⟩) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .ssubSat ⟨.v128,.u8⟩) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .umulhi ⟨.v128,.u8⟩) [] = some bytesV := rfl
example : simd env64 inputs [0,0] (.bin .smulhi ⟨.v128,.u8⟩) [] = some bytesV := rfl

private def detect (fallback : Expr) : Func := {base with
  numCaps := 2, numVals := 2, paramVals := [(0,word)]
  body := .branch (.brHasFeat .avx2 1) [
    .step (.pure (.simd (.splat ⟨.v256,.u64⟩) [1]) [0] 1) (.step (.ghost (.dropImm 1)) done),
    fallback] }

example : verifyProg (program (detect done)) = .ok () := rfl
example : bad (detect (.step (.ghost (.dropImm 1)) done)) = true := rfl
example : verifyProg {program base with packs := [(0,
    {disc := .unit,slotCount := 1,arms := [{valTypes := [.bits (.vec ⟨.v128,.u8⟩)]}]})]} =
    .ok () := rfl

/-- A verified register-only workload shared by both seed encoding tests. -/
def vectorDispatch : Prog :=
  let bytes : SimdShape := ⟨.v128,.u8⟩
  let longs : SimdShape := ⟨.v128,.u64⟩
  let yes := Expr.step (.pure (.simd (.clmul .v128 17) [1]) [12,12] 13) <|
    .step (.ghost (.dropImm 1)) done
  let body := Expr.step (.pure (.const .u8 129) [] 0) <|
    .step (.pure (.unop (.popcnt .u8)) [0] 1) <|
    .step (.pure (.select .u8) [1,0,1] 2) <|
    .step (.pure (.simd (.splat bytes)) [2] 3) <|
    .step (.pure (.simd (.bin .saddSat bytes)) [3,3] 4) <|
    .step (.pure (.simd (.permute .v128)) [4,3] 5) <|
    .step (.pure (.simd (.alignr .v128 5)) [4,5] 6) <|
    .step (.pure (.simd (.select .v128)) [3,4,6] 7) <|
    .step (.pure (.simd (.bitmask bytes)) [7] 8) <|
    .step (.pure (.simd (.widen .v128 .u8 true true)) [7] 9) <|
    .step (.pure (.simd (.narrow .v128 .u16 (some true))) [9,9] 10) <|
    .step (.pure (.simd (.dot4 .v128 true)) [3,10] 11) <|
    .step (.pure (.simd (.bitcast ⟨.v128,.u32⟩ longs)) [11] 12) <|
    .branch (.brHasFeat .pclmul 1) [yes,done]
  program {base with body,numVals := 14,numCaps := 2}

#guard (verifyProg vectorDispatch).toOption.isSome

private def narrowProg (v : V) : Prog :=
  {program {base with paramVals := [(0,v)], numVals := 1} with wordWidth := .w32}

example : verifyProg (narrowProg (.bits (.int .u8))) = .ok () := rfl
example : verifyProg (narrowProg (.bits (.int .u16))) = .ok () := rfl
example : verifyProg (narrowProg (.bits (.int .u32))) = .ok () := rfl
example : rejects (narrowProg (.bits (.int .u64))) = true := rfl
example : rejects (narrowProg (.bits (.float .f32))) = true := rfl
example : rejects (narrowProg (.bits (.float .f64))) = true := rfl
example : rejects (narrowProg bytesV) = true := rfl
example : rejects (narrowProg (.mmioPtr .u64)) = true := rfl
example : stackArgs .w32 .fast (List.replicate 5 (.bits (.int .u32))) = 4 := rfl
example : stackArgs .w64 .fast (List.replicate 5 word) = 0 := rfl

private def narrowEnv : Env := {env64 with wordWidth := .w32}
example : atomicElem narrowEnv (.scalar .u64) = none := rfl
private def pairLayout : ContainerLayout :=
  ⟨16,16,.unit,[⟨[⟨0,.bits (.int .u32)⟩,⟨4,.bits (.int .u32)⟩,
    ⟨8,.bits (.int .u32)⟩,⟨12,.bits (.int .u32)⟩],[]⟩],0⟩

private def pairElem (ww : WordWidth) :=
  (index {program base with wordWidth := ww, schema := [(0,pairLayout)]}).bind
    (fun env => atomicElem env (.pair128 0))

example : pairElem .w64 = some (.data 0) := rfl
example : pairElem .w32 = none := rfl
example : pureType narrowEnv {} (.const .u64 0) [] = none := rfl

private def table32 (offset : Nat) : Prog :=
  {program base with
    wordWidth := .w32, sigs := [(0,signature base)], packs := [(0,fnPack)]
    statics := [{table with align := 4, relocs := [.fnPtr 0 0, .fnPtr offset 0]}]}

example : verifyProg (table32 4) = .ok () := rfl
example : rejects (table32 2) = true := rfl
example : rejects (table32 8) = true := rfl

end LambekSpec.VerifyTests
