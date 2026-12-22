import LambekSpec.Passes.Local

/-! Framing out of trace and substitution at direct call sites. Drafts are
compacted in verifier order before validation. Only Cartesian wires are
eligible for framing. In particular every retained trace still transports
the entire linear context. -/
namespace LambekSpec.Passes.StructOpt

def funcIndex (p : Prog) : Verify.Table Func :=
  p.funcs.foldr (fun f t => t.put f.id f) .nil

abbrev Sub := Verify.Table Nat

-- Extend a simultaneous substitution. The first binding shadows later ones.
def extendSub (s : Sub) (pairs : List (Nat × Nat)) : Sub :=
  pairs.foldr (fun z t => t.put z.1 z.2) s

def image (s : Sub) (i : Nat) := (s.get i).getD i

-- A projection forgets only Cartesian arguments and existential binders.
-- Linear arguments are always transported, in their original order.
structure Projection where
  mask : List Bool
  fixed : ExistsWits

structure Wires where
  projections : Verify.Table Projection := .nil
  vs : Sub := .nil
  cs : Sub := .nil
  js : Sub := .nil
  base : Nat := 0
  σ : CallSubst := {}
  stacks : Sub := .nil
  stackBase : Nat := 0
  root : Nat := 0
  depth : Nat := 0

namespace Wires
def vMap (ρ : Wires) (i : Nat) := (ρ.vs.get i).getD (ρ.base + i)
def cMap (ρ : Wires) (i : Nat) := (ρ.cs.get i).getD (ρ.base + i)
def pMap (ρ : Wires) := ρ.σ.substPack
def pools (ρ : Wires) (ps : List PoolRef) := ps.map (PoolRef.subst ρ.σ.pools)
def pos (ρ : Wires) (i : Nat) := ((PosExpr.var i).substPos ρ.σ.pos).baseVar
def pool (ρ : Wires) (i : Nat) := match (PoolRef.var i).subst ρ.σ.pools with
  | .var j => j
  | _ => i
def quant (ρ : Wires) (q : NomQuant) : NomQuant :=
  ⟨q.cells.map ρ.σ.substCell,q.pools.map ρ.pool,q.packs.map ρ.pMap,
   q.handles.map ρ.σ.substHandle,q.pos.map ρ.pos⟩
def call (ρ : Wires) (σ : CallSubst) := (ρ.σ.substCall σ).getD σ
def witsAt (ρ : Wires) (q : NomQuant) (w : ExistsWits) : ExistsWits :=
  let σ := ρ.call w.toCallSubst
  ⟨q.cells.zip (σ.cells.map Prod.snd),q.pools.zip (σ.pools.map Prod.snd),
   q.packs.zip (σ.packs.map Prod.snd),q.handles.zip (σ.handles.map Prod.snd),
   q.pos.zip (σ.pos.map Prod.snd)⟩
def wits (ρ : Wires) (localDom : Bool) (w : ExistsWits) : ExistsWits :=
  ρ.witsAt (if localDom then ρ.quant w.domain else w.domain) w
def perm (ρ : Wires) (m : MemPerm) := (m.subst ρ.σ.shares).getD m
def atom (ρ : Wires) (ty : AtomicTy PoolRef) := ty.mapPool (PoolRef.subst ρ.σ.pools)
def stack (ρ : Wires) (s : Nat) := if s == 0 then ρ.root else (ρ.stacks.get s).getD (ρ.stackBase + s)

def capPair (ρ : Wires) (p : Option (CapVar × CapVar)) :=
  p.map fun (i,j) => (ρ.cMap i,ρ.cMap j)
def packOut (ρ : Wires) (p : Option (PackVar × Option CapVar)) :=
  p.map fun (i,j) => (ρ.pMap i,j.map ρ.cMap)

def matchArms (ρ : Wires) : MatchArmSpecs → MatchArmSpecs
  | .cell ss => .cell (ss.map fun s =>
    ⟨ρ.cMap s.outTag, s.outFields.map ρ.cMap, s.outPads.map ρ.cMap⟩)
  | .pool ss => .pool (ss.map fun ds => ds.map fun (i,j) => (ρ.vMap i,ρ.vMap j))

def openArm (ρ : Wires) (s : OpenPackArmSpec) : OpenPackArmSpec :=
  ⟨ρ.quant s.binders, s.valDsts.map ρ.vMap, s.zeroWitDsts.map ρ.vMap, s.capDsts.map ρ.cMap⟩

def ghost (ρ : Wires) : GhostOp → GhostOp
  | .castPosVal dst eqReg src sym => .castPosVal (ρ.vMap dst) (ρ.vMap eqReg) (ρ.vMap src) sym
  | .castPosCap eqReg sym inCap outCap =>
    .castPosCap (ρ.vMap eqReg) sym (ρ.cMap inCap) (ρ.cMap outCap)
  | .alignWeaken dst src a => .alignWeaken (ρ.vMap dst) (ρ.vMap src) a
  | .alignStep dst alignReg lenReg => .alignStep (ρ.vMap dst) (ρ.vMap alignReg) (ρ.vMap lenReg)
  | .memSplit inCap outLo outHi lenLo lenHi =>
    .memSplit (ρ.cMap inCap) (ρ.cMap outLo) (ρ.cMap outHi) (ρ.vMap lenLo) (ρ.vMap lenHi)
  | .joinMem capLo capHi outCap => .joinMem (ρ.cMap capLo) (ρ.cMap capHi) (ρ.cMap outCap)
  | .splitCap inCap out1 out2 s1 s2 => .splitCap (ρ.cMap inCap) (ρ.cMap out1) (ρ.cMap out2) ((substShare ρ.σ.shares s1).getD s1)
      ((substShare ρ.σ.shares s2).getD s2)
  | .joinCap cap1 cap2 outCap => .joinCap (ρ.cMap cap1) (ρ.cMap cap2) (ρ.cMap outCap)
  | .dupImm inCap out1 out2 => .dupImm (ρ.cMap inCap) (ρ.cMap out1) (ρ.cMap out2)
  | .dropImm inCap => .dropImm (ρ.cMap inCap)
  | .splitFields inCap one outFields outPads =>
    .splitFields (ρ.cMap inCap) (ρ.vMap one) (outFields.map ρ.cMap) (outPads.map ρ.cMap)
  | .joinFields tid c m inFields inPads one outCap pools =>
    .joinFields tid (ρ.σ.substCell c) (ρ.perm m) (inFields.map ρ.cMap) (inPads.map ρ.cMap) (ρ.vMap one) (ρ.cMap outCap)
      (ρ.pools pools)
  | .splitUninitVariant tid armIdx inCap one outTag outFields outPads =>
    .splitUninitVariant tid armIdx (ρ.cMap inCap) (ρ.vMap one) (ρ.cMap outTag)
      (outFields.map ρ.cMap) (outPads.map ρ.cMap)
  | .dropTag inTag outTag => .dropTag (ρ.cMap inTag) (ρ.cMap outTag)
  | .joinVariant tid armIdx c m inTag inFields inPads one outCap pools =>
    .joinVariant tid armIdx (ρ.σ.substCell c) (ρ.perm m) (ρ.cMap inTag) (inFields.map ρ.cMap) (inPads.map ρ.cMap)
      (ρ.vMap one) (ρ.cMap outCap) (ρ.pools pools)
  | .padUninit inCap outCap => .padUninit (ρ.cMap inCap) (ρ.cMap outCap)
  | .uninitPad inCap outCap m => .uninitPad (ρ.cMap inCap) (ρ.cMap outCap) (ρ.perm m)
  | .dropMem inCap outCap => .dropMem (ρ.cMap inCap) (ρ.cMap outCap)
  | .emptyMem toShare inCap outCap => .emptyMem toShare (ρ.cMap inCap) (ρ.cMap outCap)
  | .castMem targetTy dstPtr ptr alignR lenR inCap outCap =>
    .castMem (ρ.σ.substElem targetTy) (ρ.vMap dstPtr) (ρ.vMap ptr) (ρ.vMap alignR) (ρ.vMap lenR) (ρ.cMap inCap)
      (ρ.cMap outCap)
  | .uncastMem dstPtr ptr caps => .uncastMem (ρ.vMap dstPtr) (ρ.vMap ptr) (ρ.capPair caps)
  | .brandNew r outCap => .brandNew (ρ.σ.substBrand r) (ρ.cMap outCap)
  | .dropBrand cv => .dropBrand (ρ.cMap cv)
  | .poolNew r outCap mode => .poolNew (ρ.pool r) (ρ.cMap outCap) mode
  | .staticCap outCap => .staticCap (ρ.cMap outCap)
  | .deposit dstPtr poolCap ptr memCap outReclaim =>
    .deposit (ρ.vMap dstPtr) (ρ.cMap poolCap) (ρ.vMap ptr) (ρ.cMap memCap) (ρ.cMap outReclaim)
  | .reclaimUninit poolCap memCap outReclaim =>
    .reclaimUninit (ρ.cMap poolCap) (ρ.cMap memCap) (ρ.cMap outReclaim)
  | .joinReclaim capLo capHi outCap => .joinReclaim (ρ.cMap capLo) (ρ.cMap capHi) (ρ.cMap outCap)
  | .reclaimSplit inCap outLo outHi lenLo lenHi =>
    .reclaimSplit (ρ.cMap inCap) (ρ.cMap outLo) (ρ.cMap outHi) (ρ.vMap lenLo) (ρ.vMap lenHi)
  | .poolDestroy poolCap outDead => .poolDestroy (ρ.cMap poolCap) (ρ.cMap outDead)
  | .redeem deadCap reclaimCap outMem =>
    .redeem (ρ.cMap deadCap) (ρ.cMap reclaimCap) (ρ.cMap outMem)
  | .promoteAtomic ptr one src tgtPool dst =>
    .promoteAtomic (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap src) (tgtPool.map ρ.cMap) (ρ.cMap dst)
  | .demoteAtomic ptr one src tgtPool dst =>
    .demoteAtomic (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap src) (tgtPool.map ρ.cMap) (ρ.cMap dst)

def memory (ρ : Wires) : MemOp → MemOp
  | .load ptr one cap tgtPools featCap dsts outPack =>
    .load (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap cap) (tgtPools.map ρ.cMap) (featCap.map ρ.cMap)
      (dsts.map ρ.vMap) (ρ.packOut outPack)
  | .store ptr one cap tgtPools featCap vals =>
    .store (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap cap) (tgtPools.map ρ.cMap) (featCap.map ρ.cMap)
      (vals.map ρ.vMap)
  | .put ptr one inCap outCap tgtPools featCap vals inPackCap =>
    .put (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap inCap) (ρ.cMap outCap) (tgtPools.map ρ.cMap)
      (featCap.map ρ.cMap) (vals.map ρ.vMap) (inPackCap.map ρ.cMap)
  | .take ptr one inCap outCap tgtPools featCap dsts outPack =>
    .take (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap inCap) (ρ.cMap outCap) (tgtPools.map ρ.cMap)
      (featCap.map ρ.cMap) (dsts.map ρ.vMap) (ρ.packOut outPack)
  | .putTag tid armIdx ptr one inTag outTag =>
    .putTag tid armIdx (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap inTag) (ρ.cMap outTag)
  | .mkPack pid pools armIdx pv wits tagDst slotDsts capDst valArgs zeroWitArgs capArgs =>
    .mkPack pid (ρ.pools pools) armIdx (ρ.pMap pv) (ρ.wits false wits) (tagDst.map ρ.vMap)
      (slotDsts.map ρ.vMap) (capDst.map ρ.cMap) (valArgs.map ρ.vMap) (zeroWitArgs.map ρ.vMap)
      (capArgs.map ρ.cMap)
  | .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWitDsts capDsts =>
    .openPack pid (ρ.pools pools) (ρ.pMap pv) (ρ.quant binders) (slotSrcs.map ρ.vMap) (capSrc.map ρ.cMap)
      (valDsts.map ρ.vMap) (zeroWitDsts.map ρ.vMap) (capDsts.map ρ.cMap)
  | .splitCut dstLoLen dstHiLen mid cutR lenR =>
    .splitCut (ρ.vMap dstLoLen) (ρ.vMap dstHiLen) (ρ.pos mid) (ρ.vMap cutR) (ρ.vMap lenR)
  | .splitIdxPos dstPre dstOne dstPost i0 i1 idxR lenR =>
    .splitIdxPos (ρ.vMap dstPre) (ρ.vMap dstOne) (ρ.vMap dstPost) (ρ.pos i0) (ρ.pos i1) (ρ.vMap idxR)
      (ρ.vMap lenR)
  | .lenJoin dst len1 len2 => .lenJoin (ρ.vMap dst) (ρ.vMap len1) (ρ.vMap len2)
  | .lenBytes dst stride lenR => .lenBytes (ρ.vMap dst) stride (ρ.vMap lenR)
  | .oneLen dst oneR => .oneLen (ρ.vMap dst) (ρ.vMap oneR)
  | .zeroLen dst stride anchorR useHi => .zeroLen (ρ.vMap dst) stride (ρ.vMap anchorR) useHi
  | .ptrSplit dstLo dstHi stride ptr lenLo lenHi =>
    .ptrSplit (ρ.vMap dstLo) (ρ.vMap dstHi) stride (ρ.vMap ptr) (ρ.vMap lenLo) (ρ.vMap lenHi)
  | .ptrJoin dst ptrLo ptrHi => .ptrJoin (ρ.vMap dst) (ρ.vMap ptrLo) (ρ.vMap ptrHi)
  | .ptrField dstPtr dstOne tid armIdx fieldIdx ptr one =>
    .ptrField (ρ.vMap dstPtr) (ρ.vMap dstOne) tid armIdx fieldIdx (ρ.vMap ptr) (ρ.vMap one)
  | .pushStack bytes align c lo hi sNext dstLen dstPtr dstAlign inTop outTop outFrame outMem =>
    .pushStack bytes align (ρ.σ.substCell c) (ρ.pos lo) (ρ.pos hi) (ρ.stack sNext) (ρ.vMap dstLen) (ρ.vMap dstPtr) (ρ.vMap dstAlign)
      (ρ.cMap inTop) (ρ.cMap outTop) (ρ.cMap outFrame) (ρ.cMap outMem)
  | .popStack ptr inTop inFrame inMem outTop =>
    .popStack (ρ.vMap ptr) (ρ.cMap inTop) (ρ.cMap inFrame) (ρ.cMap inMem) (ρ.cMap outTop)
  | .freeCell ptr baseCap memCap => .freeCell (ρ.vMap ptr) (ρ.cMap baseCap) (ρ.cMap memCap)
  | .staticPtr dstPtr dstLen lo hi staticId =>
    .staticPtr (ρ.vMap dstPtr) (ρ.vMap dstLen) (ρ.pos lo) (ρ.pos hi) staticId
  | .mkFnPtr dst fid sid => .mkFnPtr (ρ.vMap dst) fid sid
  | .mkClosure dst sid envPoolIdx cellPtr cellOne poolCap extraPools =>
    .mkClosure (ρ.vMap dst) sid envPoolIdx (ρ.vMap cellPtr) (ρ.vMap cellOne) (ρ.cMap poolCap)
      (extraPools.map fun (p,n) => (p.subst ρ.σ.pools,n))

def effect (ρ : Wires) : EffectOp → EffectOp
  | .ioEmit val ioCap => .ioEmit (ρ.vMap val) (ρ.cMap ioCap)
  | .mmioLoad dst w addr mmioCap => .mmioLoad (ρ.vMap dst) w (ρ.vMap addr) (ρ.cMap mmioCap)
  | .mmioStore w addr val mmioCap => .mmioStore w (ρ.vMap addr) (ρ.vMap val) (ρ.cMap mmioCap)
  | .atomicLoad ty ord scope ptr one cap syncCap tgtPool featCap dsts outPack =>
    .atomicLoad (ρ.atom ty) ord scope (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap cap) (ρ.cMap syncCap)
      (tgtPool.map ρ.cMap) (featCap.map ρ.cMap) (dsts.map ρ.vMap) (outPack.map ρ.pMap)
  | .atomicStore ty ord scope ptr one vals cap syncCap tgtPool featCap =>
    .atomicStore (ρ.atom ty) ord scope (ρ.vMap ptr) (ρ.vMap one) (vals.map ρ.vMap) (ρ.cMap cap)
      (ρ.cMap syncCap) (tgtPool.map ρ.cMap) (featCap.map ρ.cMap)
  | .atomicRmw op w ord scope ptr one val dstOld cap syncCap =>
    .atomicRmw op w ord scope (ρ.vMap ptr) (ρ.vMap one) (ρ.vMap val) (dstOld.map ρ.vMap)
      (ρ.cMap cap) (ρ.cMap syncCap)
  | .atomicCas ty isWeak succOrd failOrd scope ptr one exp des dstOld dstOk cap syncCap tgtPool featCap outPack =>
    .atomicCas (ρ.atom ty) isWeak succOrd failOrd scope (ρ.vMap ptr) (ρ.vMap one) (exp.map ρ.vMap)
      (des.map ρ.vMap) (dstOld.map ρ.vMap) (ρ.vMap dstOk) (ρ.cMap cap) (ρ.cMap syncCap)
      (tgtPool.map ρ.cMap) (featCap.map ρ.cMap) (outPack.map ρ.pMap)
  | .fence kind syncCap upgradeSrcs upgradeDsts =>
    .fence kind (ρ.cMap syncCap) (upgradeSrcs.map ρ.vMap) (upgradeDsts.map ρ.vMap)
  | .atomicWaitEq w ptr one exp cap syncCap =>
    .atomicWaitEq w (ρ.vMap ptr) (ρ.vMap one) (ρ.vMap exp) (ρ.cMap cap) (ρ.cMap syncCap)
  | .cpuRelax syncCap => .cpuRelax (ρ.cMap syncCap)

def narrow (ρ : Wires) : NarrowCond → NarrowCond
  | .brHasFeat f d => .brHasFeat f (ρ.cMap d)
  | .brSwitch scrut numArms => .brSwitch (ρ.vMap scrut) numArms
  | .brNz src dstNz => .brNz (ρ.vMap src) (ρ.vMap dstNz)
  | .brLt val len dstIdx => .brLt (ρ.vMap val) (ρ.vMap len) (ρ.vMap dstIdx)
  | .brLe val len dstCut => .brLe (ρ.vMap val) (ρ.vMap len) (ρ.vMap dstCut)
  | .brUnconsLen len mid dstEq dstOne dstTail =>
    .brUnconsLen (ρ.vMap len) (ρ.pos mid) (ρ.vMap dstEq) (ρ.vMap dstOne) (ρ.vMap dstTail)
  | .brTakeBytes len k mid dstOne dstTail =>
    .brTakeBytes (ρ.vMap len) k (ρ.pos mid) (ρ.vMap dstOne) (ρ.vMap dstTail)
  | .brLtIdx i j len p0 p1 dstPre dstOne dstPost dstRemIdx =>
    .brLtIdx (ρ.vMap i) (ρ.vMap j) (ρ.vMap len) (ρ.pos p0) (ρ.pos p1) (ρ.vMap dstPre) (ρ.vMap dstOne)
      (ρ.vMap dstPost) (ρ.vMap dstRemIdx)
  | .brAdj ptr1 len1 ptr2 dstEq => .brAdj (ρ.vMap ptr1) (ρ.vMap len1) (ρ.vMap ptr2) (ρ.vMap dstEq)
  | .brAligned ptr a dstAlign => .brAligned (ρ.vMap ptr) a (ρ.vMap dstAlign)
  | .brDivLen len stride dstLen => .brDivLen (ρ.vMap len) stride (ρ.vMap dstLen)
  | .brPoolCastPod targetTy ptr len dstPtr dstLen =>
    .brPoolCastPod (ρ.σ.substElem targetTy) (ρ.vMap ptr) (ρ.vMap len) (ρ.vMap dstPtr) (ρ.vMap dstLen)
  | .brAllocCell bytes alignReg minAlign c lo hi dstLen dstPtr dstAlign memCap baseCap =>
    .brAllocCell (ρ.vMap bytes) (ρ.vMap alignReg) minAlign (ρ.σ.substCell c) (ρ.pos lo) (ρ.pos hi) (ρ.vMap dstLen) (ρ.vMap dstPtr)
      (ρ.vMap dstAlign) (ρ.cMap memCap) (ρ.cMap baseCap)
  | .brMatch tid ptr one cap armSpecs =>
    .brMatch tid (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap cap) (ρ.matchArms armSpecs)
  | .brOpenPack pid pools pv tagSrc slotSrcs capSrc armSpecs =>
    .brOpenPack pid (ρ.pools pools) (ρ.pMap pv) (tagSrc.map ρ.vMap) (slotSrcs.map ρ.vMap)
      (capSrc.map ρ.cMap) (armSpecs.map ρ.openArm)
  | .brSpawn fn argVals argCaps syncCap hVar dstId handle subst =>
    .brSpawn fn (argVals.map ρ.vMap) (argCaps.map ρ.cMap) (ρ.cMap syncCap) (ρ.σ.substHandle hVar) (ρ.vMap dstId)
      (ρ.cMap handle) (ρ.call subst)

def pureOp (ρ : Wires) : PureOp → PureOp
  | .simd op c => .simd op (c.map ρ.cMap)
  | op => op

def instr (ρ : Wires) : Instr → Instr
  | .pure op args d => .pure (ρ.pureOp op) (args.map ρ.vMap) (ρ.vMap d)
  | .ghost g => .ghost (ρ.ghost g)
  | .mem m => .mem (ρ.memory m)
  | .effect e => .effect (ρ.effect e)

def target (ρ : Wires) : CallTarget → CallTarget
  | .indirect r => .indirect (ρ.vMap r)
  | .closure r => .closure (ρ.vMap r)
  | k => k
end Wires

mutual
def usesJoin (j : Nat) : Expr → Bool
  | .jmp k .. => j == k
  | .step _ e | .threadJoin _ _ _ _ _ e | .call _ _ _ _ _ _ _ e
  | .loop _ _ _ _ _ _ e => usesJoin j e
  | .jp k _ _ _ b e => usesJoin j b || (j != k && usesJoin j e)
  | .branch _ es => armsUse j es
  | _ => false
def armsUse (j : Nat) : List Expr → Bool
  | [] => false
  | e::es => usesJoin j e || armsUse j es
end

-- Enumerate binders, including sparse user-chosen ids. A single fresh
-- interval suffices because the nominal sorts have disjoint namespaces.
structure Names where
  q : NomQuant := {}
  brands : List Nat := []
  stacks : List Nat := []
  joins : List Nat := []

def Names.add (a b : Names) : Names :=
  ⟨a.q.append b.q,a.brands ++ b.brands,a.stacks ++ b.stacks,a.joins ++ b.joins⟩

def Names.bound (a : Names) :=
  (a.q.cells ++ a.q.pools ++ a.q.packs ++ a.q.handles ++ a.q.pos ++
    a.brands ++ a.stacks ++ a.joins).foldl max 0 + 1

def Names.step (i : Instr) : Names :=
  let q : NomQuant := {packs := (Ports.instr i).packs}
  match i with
  | .ghost (.brandNew r _) => {brands := [r]}
  | .ghost (.poolNew r ..) => {q := {pools := [r]}}
  | .mem (.openPack _ _ _ b ..) => {q := b}
  | .mem (.splitCut _ _ m ..) => {q := {pos := [m]}}
  | .mem (.splitIdxPos _ _ _ l h ..) | .mem (.staticPtr _ _ l h _) => {q := {pos := [l,h]}}
  | .mem (.pushStack _ _ c l h s ..) => {q := {cells := [c],pos := [l,h]},stacks := [s]}
  | _ => {q}

def Names.cond : NarrowCond → NomQuant
  | .brUnconsLen _ m .. | .brTakeBytes _ _ m .. => {pos := [m]}
  | .brLtIdx _ _ _ a b .. => {pos := [a,b]}
  | .brAllocCell _ _ _ c l h .. => {cells := [c],pos := [l,h]}
  | .brOpenPack _ _ _ _ _ _ ss => ss.foldl (fun q s => q.append s.binders) {}
  | .brSpawn _ _ _ _ h .. => {handles := [h]}
  | _ => {}

mutual
def names : Expr → Names
  | .step i e => (Names.step i).add (names e)
  | .call _ _ _ _ _ _ q e | .threadJoin _ _ _ _ q e
  | .loop _ _ _ _ _ q e => (names e).add {q}
  | .jp j _ _ q b e => ((names b).add (names e)).add {q,joins := [j]}
  | .branch c es => (armNames es).add {q := Names.cond c}
  | _ => {}
def armNames : List Expr → Names
  | [] => {}
  | e::es => (names e).add (armNames es)
end

abbrev Edge := List VReg × List CapVar × ExistsWits

-- A join remains visible under a trace, feedback does not.
mutual
def incoming (j : Option JoinId) : Expr → List Edge
  | .jmp k vs cs w => if j == some k then [(vs,cs,w)] else []
  | .contLoop vs cs w => if j.isNone then [(vs,cs,w)] else []
  | .step _ e | .threadJoin _ _ _ _ _ e | .call _ _ _ _ _ _ _ e => incoming j e
  | .loop _ _ _ _ _ _ e => if j.isSome then incoming j e else []
  | .jp k _ _ _ b e => incoming j b ++ (if j == some k then [] else incoming j e)
  | .branch _ es => incomingArms j es
  | _ => []
def incomingArms (j : Option JoinId) : List Expr → List Edge
  | [] => []
  | e::es => incoming j e ++ incomingArms j es
end

def backs (e : Expr) := (incoming none e).map Prod.fst

def independent (q : NomQuant) (v : Verify.V) : Bool :=
  let shift := fun (i : Nat) => (i,i+1)
  let σ : CallSubst := {
    cells := q.cells.map shift, packs := q.packs.map shift, handles := q.handles.map shift
    pools := q.pools.map fun i => (i,.var (i+1))
    pos := q.pos.map fun i => (i,.var (i+1)) }
  -- Reindexing tests nominal support. A pool dependency is part of the
  -- type itself and travels unchanged on the very same incoming wire.
  decide (σ.substVal v = v)

def retain {α} (maskOpt : List Bool) (xs : List α) : List α :=
  (xs.zip maskOpt).filterMap fun (x,b) => if b then none else some x

def forward (ps : ValPorts) (cs : CapPorts) (q : NomQuant) : Expr → Option Nat
  | .jmp k rs ts w =>
    if q.isEmpty && w.domain.isEmpty && rs == ps.map Prod.fst && ts == cs.map Prod.fst
    then some k else none
  | _ => none

def Projection.project (π : Projection) (w : ExistsWits) : ExistsWits :=
  let q := π.fixed.domain
  { cells := w.cells.filter fun z => !q.cells.contains z.1
    pools := w.pools.filter fun z => !q.pools.contains z.1
    packs := w.packs.filter fun z => !q.packs.contains z.1
    handles := w.handles.filter fun z => !q.handles.contains z.1
    pos := w.pos.filter fun z => !q.pos.contains z.1 }

def Projection.pairs (π : Projection) (ps : ValPorts) (vs : List VReg) :=
  ((ps.zip vs).zip π.mask).filterMap fun ((p,v),fixed) => if fixed then some (p.1,v) else none

-- Witness domains are ordered by the verifier. On a trace compare against
-- the identity, then instantiate with the entry witness. At a join require
-- the common witness to be free outside the entire continuation.
def specializeQuant (entry test : ExistsWits) (es : List Edge) (bound : NomQuant) : ExistsWits :=
  let common := fun (α : Type) [DecidableEq α] (get : ExistsWits → List (Nat × α))
      (outer : α → Bool) =>
    (get entry).filter fun (x,v) => outer v && es.all fun e =>
      decide ((get e.2.2).lookup x = (get test).lookup x)
  { cells := common _ ExistsWits.cells fun v => !bound.cells.contains v
    pools := common _ ExistsWits.pools fun v => match v with
      | .static => true
      | .var r => !bound.pools.contains r
    packs := common _ ExistsWits.packs fun v => !bound.packs.contains v
    handles := common _ ExistsWits.handles fun v => !bound.handles.contains v
    pos := common _ ExistsWits.pos fun v => !bound.pos.contains v.baseVar }

def projection (ps : ValPorts) (entry : ExistsWits) (es : List Edge)
    (test : List VReg) (w : ExistsWits) (bound : NomQuant) : Projection :=
  let fixed := specializeQuant entry w es bound
  let q := (Projection.project ⟨[],fixed⟩ entry).domain
  let mask := es.foldl (fun mask e =>
    List.zipWith (fun (ok,r) v => ok && r == v) (mask.zip test) e.1)
    (ps.map fun p => independent q (fixed.toCallSubst.substVal p.2))
  ⟨mask,fixed⟩

def loopProjection (ps : ValPorts) (w : ExistsWits) (body : Expr) :=
  projection ps w (incoming none body) (ps.map Prod.fst)
    ((Verify.rename w.domain w.domain).getD {}) {}

def joinProjection (ps : ValPorts) (e : Expr) (first : Edge) (rest : List Edge) :=
  let w := first.2.2
  let bound := if w.domain.isEmpty then {} else (names e).q
  let π := projection ps w rest first.1 w bound
  -- Dense preorder places all continuation definitions after the header.
  let start := (ps.map Prod.fst).headD 0
  {π with mask := (π.mask.zip first.1).map fun (ok,v) => ok && v < start}

def Wires.specialize (ρ : Wires) (π : Projection) (ps : ValPorts) (vs : List VReg) : Wires :=
  {ρ with σ := Verify.combine ρ.σ (ρ.wits false π.fixed)
          vs := extendSub ρ.vs (π.pairs ps (vs.map ρ.vMap))}

def Wires.valPorts (ρ : Wires) (ps : ValPorts) := ps.map fun (v,t) => (v,ρ.σ.substVal t)
def Wires.capPorts (ρ : Wires) (cs : CapPorts) := cs.map fun (v,t) => (v,(ρ.σ.substCap t).getD t)

inductive JumpEdit where
  | inlineBody (e : Expr)
  | capture (vs : List VReg) (w : ExistsWits)

def JumpEdit.apply (edit : JumpEdit) (j : JoinId) (vs cs : List Nat) (w : ExistsWits) :=
  match edit with
  | .inlineBody e => e
  | .capture extra u => Expr.jmp j (extra ++ vs) cs
      ⟨u.cells ++ w.cells,u.pools ++ w.pools,u.packs ++ w.packs,
        u.handles ++ w.handles,u.pos ++ w.pos⟩

mutual
def plug (j : Nat) (body : JumpEdit) : Expr → Expr
  | .jmp k vs cs w => if j == k then body.apply k vs cs w else .jmp k vs cs w
  | .jp k vs cs q b e => .jp k vs cs q (plug j body b) (if j == k then e else plug j body e)
  | .loop vs cs w ps ks q e => .loop vs cs w ps ks q (plug j body e)
  | .call t vs cs ds es σ q e => .call t vs cs ds es σ q (plug j body e)
  | .threadJoin r c vs cs q e => .threadJoin r c vs cs q (plug j body e)
  | .step i e => .step i (plug j body e)
  | .branch c es => .branch c (plugArms j body es)
  | e => e
def plugArms (j : Nat) (body : JumpEdit) : List Expr → List Expr
  | [] => []
  | e::es => plug j body e :: plugArms j body es
end

inductive SpineFrame where
  | step (i : Instr)
  | steps (is : List Instr)
  | call (t : CallTarget) (vs : List VReg) (cs : List CapVar) (ds : List VReg) (es : List CapVar)
      (σ : CallSubst) (q : NomQuant)
  | threadJoin (r : VReg) (c : CapVar) (ds : List VReg) (es : List CapVar) (q : NomQuant)

def unwindSpine : List SpineFrame → Expr → Expr
  | [], tail => tail
  | .step i :: fs, tail => unwindSpine fs (.step i tail)
  | .steps is :: fs, tail => unwindSpine fs (is.foldr .step tail)
  | .call t vs cs ds es σ q :: fs, tail => unwindSpine fs (.call t vs cs ds es σ q tail)
  | .threadJoin r c ds es q :: fs, tail => unwindSpine fs (.threadJoin r c ds es q tail)

mutual
def normAux (ρ : Wires) (loopπ : Option Projection) (acc : List SpineFrame) : Expr → Expr
  | .jp j ps cs q b e =>
    if !usesJoin j e then normAux ρ loopπ acc e else
    match forward ps cs q b with
    | some k => normAux {ρ with js := ρ.js.put j (image ρ.js k)} loopπ acc e
    | none =>
      let next := {ρ with js := ρ.js.put j j}
      let body := match incoming (some j) e with
        | [] => normAux next loopπ [] e
        | (vs,ks,w)::rest =>
          if rest.isEmpty && q.isEmpty && w.domain.isEmpty then
            let sub := {ρ with vs := extendSub ρ.vs ((ps.map Prod.fst).zip (vs.map ρ.vMap)),
                               cs := extendSub ρ.cs ((cs.map Prod.fst).zip (ks.map ρ.cMap))}
            plug j (.inlineBody (normAux sub loopπ [] b)) (normAux next loopπ [] e)
          else
            let π := joinProjection ps e (vs,ks,w) rest
            let s := ρ.specialize π ps vs
            let cont := normAux {next with projections := ρ.projections.put j π} loopπ [] e
            .jp j (s.valPorts (retain π.mask ps)) (s.capPorts cs) (π.project w).domain
              (normAux s loopπ [] b) cont
      unwindSpine acc body
  | .loop rs ks w ps cs q b =>
    let vs := rs.map ρ.vMap
    let ts := ks.map ρ.cMap
    let π := loopProjection ps w b
    let s := ρ.specialize π ps rs
    if q.isEmpty && w.domain.isEmpty && (backs b).isEmpty then
      normAux {s with cs := extendSub ρ.cs ((cs.map Prod.fst).zip ts)} none acc b
    else
      let w := ρ.wits false (π.project w)
      unwindSpine acc <| .loop (retain π.mask vs) ts w (s.valPorts (retain π.mask ps))
        (s.capPorts cs) w.domain (normAux s (some π) [] b)
  | .branch c es => unwindSpine acc (.branch (ρ.narrow c) (normArms ρ loopπ es))
  | .step i e => normAux ρ loopπ (.step (ρ.instr i) :: acc) e
  | .call t vs cs ds es σ q e =>
    normAux ρ loopπ
      (.call (ρ.target t) (vs.map ρ.vMap) (cs.map ρ.cMap) ds es (ρ.call σ) q :: acc) e
  | .threadJoin r c ds es q e =>
    normAux ρ loopπ (.threadJoin (ρ.vMap r) (ρ.cMap c) ds es q :: acc) e
  | .jmp j rs cs w =>
    let k := image ρ.js j
    let π := ρ.projections.get k
    unwindSpine acc (.jmp k ((π.elim rs (retain ·.mask rs)).map ρ.vMap) (cs.map ρ.cMap)
      (ρ.wits false (π.elim w (·.project w))))
  | .contLoop rs cs w =>
    unwindSpine acc (.contLoop ((loopπ.elim rs (retain ·.mask rs)).map ρ.vMap) (cs.map ρ.cMap)
      (ρ.wits false (loopπ.elim w (·.project w))))
  | .ret rs cs w => unwindSpine acc (.ret (rs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits false w))
  | .tailCall k rs cs σ w => unwindSpine acc (.tailCall (ρ.target k) (rs.map ρ.vMap)
      (cs.map ρ.cMap) (ρ.call σ) (ρ.wits false w))
  | .exit r c => unwindSpine acc (.exit (ρ.vMap r) (ρ.cMap c))
  | .trap c => unwindSpine acc (.trap (ρ.cMap c))
def normArms (ρ : Wires) (loopπ : Option Projection) : List Expr → List Expr
  | [] => []
  | e::es => normAux ρ loopπ [] e :: normArms ρ loopπ es
end

def norm (ρ : Wires) (loopπ : Option Projection) (e : Expr) := normAux ρ loopπ [] e

def compact (f : Func) (e : Expr) : Func :=
  let g := renumberFunc {f with body := e}
  {f with body := g.body, numVals := g.numVals, numCaps := g.numCaps, numPacks := g.numPacks}

def normalize (f : Func) := compact f (normAux {} none [] f.body)


mutual
def cost : Expr → Nat
  | .step _ e | .threadJoin _ _ _ _ _ e | .call _ _ _ _ _ _ _ e
  | .loop _ _ _ _ _ _ e => cost e + 1
  | .jp _ _ _ _ b e => cost b + cost e + 1
  | .branch _ es => armCost es + 1
  | _ => 1
def armCost : List Expr → Nat
  | [] => 0
  | e::es => cost e + armCost es
end

def straight : Expr → Bool
  | .ret .. => true
  | .step _ e => straight e
  | _ => false

mutual
def spliceable : Expr → Bool
  | .step _ e | .loop _ _ _ _ _ _ e => spliceable e
  | .branch _ es => spliceableArms es
  | .jp _ _ _ _ b e => spliceable b && spliceable e
  | .jmp .. | .contLoop .. | .ret .. => true
  | _ => false
def spliceableArms : List Expr → Bool
  | [] => true
  | e::es => spliceable e && spliceableArms es
end

mutual
def hasLoop : Expr → Bool
  | .loop .. => true
  | .step _ e | .call _ _ _ _ _ _ _ e | .threadJoin _ _ _ _ _ e => hasLoop e
  | .jp _ _ _ _ b e => hasLoop b || hasLoop e
  | .branch _ es => hasLoopArms es
  | _ => false
def hasLoopArms : List Expr → Bool
  | [] => false
  | e::es => hasLoop e || hasLoopArms es
end

-- Callee-side eligibility shared by StructOpt.beta and SelfHost.leaves.
-- Non-existential leaves inline up to cost 48; existential leaves inline
-- tiny constructors (cost <= 12) or loop leaves (cost <= 48, gated in
-- beta on an immediate Opening destructor so MemOptConc cancels the pack).
def inlineable (g : Func) : Bool :=
  g.numVals ≤ 256 && g.numCaps ≤ 256 && spliceable g.body &&
  let n := cost g.body
  if g.quant.existsQuant.isEmpty then n ≤ 48
  else n ≤ 12 || (hasLoop g.body && n ≤ 48)

-- Postcompose a whole, immediately opened result with its destructor.
-- Only this one step moves to the exits. The caller suffix stays shared.
structure Opening where
  pid : Nat
  pools : List PoolRef
  binders : NomQuant
  vals : ValPorts
  zeros : ValPorts
  caps : CapPorts
  next : Expr

def opening? (p : Verify.Env) (x : Verify.Ctx) (ds es : List Nat) (q : NomQuant)
    (next : Expr) : Option Opening := do
  let .step (.mem (.openPack pid pools pv binders slots tok vs zs cs)) e := next | none
  guard (decide (q = {packs := [pv]}) && ds == slots && es == tok.toList)
  let y ← Verify.memory p x (.openPack pid pools pv binders slots tok vs zs cs)
  let vals ← vs.mapM fun i => do return (i,← y.val i)
  let zeros ← zs.mapM fun i => do return (i,← y.val i)
  let caps ← cs.mapM fun i => do return (i,← y.cap i)
  return ⟨pid,pools,binders,vals,zeros,caps,e⟩

structure Return where
  ds : List Nat
  es : List Nat
  next : Expr
  jump : Option (JoinId × NomQuant)
  entryTop : Nat
  top : Nat
  frame : CapPorts
  fresh : Nat
  opening : Option Opening := none

def Return.afterStep (k : Return) : Instr → Return
  | .mem (.pushStack _ _ _ _ _ _ _ _ _ _ top ..)
  | .mem (.popStack _ _ _ _ top) => {k with top}
  | _ => k

def stackPort (z : Nat × Verify.C) := match z.2 with
  | .stackTop .. => true
  | _ => false

def instantiate (a : Names) (σ : CallSubst) (base : Nat) : CallSubst :=
  let shift := fun i => (i,base+i)
  {σ with
   cells := a.q.cells.map shift ++ σ.cells
   pools := (a.q.pools.map fun i => (i,.var (base+i))) ++ σ.pools
   brands := a.brands.map shift ++ σ.brands
   packs := a.q.packs.map shift ++ σ.packs
   handles := a.q.handles.map shift ++ σ.handles
   pos := (a.q.pos.map fun i => (i,.var (base+i))) ++ σ.pos}

def Wires.cap (ρ : Wires) (c : Verify.C) : Option Verify.C := do
  match ← ρ.σ.substCap c with
  | .stackTop d s => return .stackTop (ρ.depth+d) (ρ.stack s)
  | .stackFrame c l h d n a s t => return .stackFrame c l h (ρ.depth+d) n a (ρ.stack s) (ρ.stack t)
  | other => return other

-- Every header has a distinct SSA top port i < g.numCaps. Its block
-- [fresh + i * width, fresh + (i+1) * width) is independent of nesting.
def Return.header (k : Return) (ρ : Wires) (ps : ValPorts) (ds : CapPorts) :
    Option (ValPorts × CapPorts × Return) := do
  let (i,_) ← ds.find? stackPort
  let vals := ps.map fun (r,t) => (ρ.vMap r,ρ.σ.substVal t)
  let caps ← ds.mapM fun (c,t) => do return (ρ.cMap c,← ρ.cap t)
  let frame := k.frame.zipIdx.map fun ((_,ty),n) => (k.fresh+i*k.frame.length+n,ty)
  return (vals,caps ++ frame,{k with top := ρ.cMap i, frame})

-- Allocate fresh destinations for each copy of the destructor. The join
-- abstracts its witnesses again, so no loop-local name escapes.
def Opening.exit (a : Opening) (j : JoinId) (slots tokens frame : List Nat)
    (w : ExistsWits) (fresh : Nat) : Option (Expr × Nat) := do
  let [(_,pv)] := w.packs | none
  let ns : Names := {q := a.binders}
  let localQ := Wires.quant {σ := instantiate ns {} fresh} a.binders
  let vs := List.range' fresh a.vals.length
  let zs := List.range' (fresh + vs.length) a.zeros.length
  let cs := List.range' fresh a.caps.length
  let openOp := MemOp.openPack a.pid a.pools pv localQ slots tokens.head? vs zs cs
  let jump := Expr.jmp j (vs ++ zs) (cs ++ frame) (← Verify.rename a.binders localQ)
  return (.step (.mem openOp) jump,fresh + max ns.bound (max (vs.length + zs.length) cs.length))

mutual
def splice (ρ : Wires) (k : Return) (fresh : Nat) : Expr → Option (Expr × Nat)
  | .step i e => do
    let step := ρ.instr i
    let (e,fresh) ← splice ρ (k.afterStep step) fresh e
    return (.step step e,fresh)
  | .branch c es => do
    let (es,fresh) ← spliceArms ρ k fresh es
    return (.branch (ρ.narrow c) es,fresh)
  | .jp j ps ds q body cont => do
    let (vals,caps,target) ← k.header ρ ps ds
    let (body,fresh) ← splice ρ target fresh body
    let (cont,fresh) ← splice ρ k fresh cont
    return (.jp (ρ.base+j) vals caps (ρ.quant q) body cont,fresh)
  | .jmp j vs cs w => some (.jmp (ρ.base+j) (vs.map ρ.vMap)
      (cs.map ρ.cMap ++ k.frame.map Prod.fst) (ρ.wits true w),fresh)
  | .loop rs cs w ps ds q body => do
    let (vals,caps,target) ← k.header ρ ps ds
    let (body,fresh) ← splice ρ target fresh body
    return (.loop (rs.map ρ.vMap) (cs.map ρ.cMap ++ k.frame.map Prod.fst)
      (ρ.wits true w) vals caps (ρ.quant q) body,fresh)
  | .contLoop rs cs w => some (.contLoop (rs.map ρ.vMap)
      (cs.map ρ.cMap ++ k.frame.map Prod.fst) (ρ.wits true w),fresh)
  | .ret rs cs w => do
    let vals := rs.map ρ.vMap
    let caps := cs.map ρ.cMap
    match k.jump with
    | some (j,q) =>
      let frame := k.top :: k.frame.map Prod.fst
      let wit := ρ.witsAt q w
      match k.opening with
      | some a => a.exit j vals caps frame wit fresh
      | none => return (.jmp j vals (caps ++ frame) wit,fresh)
    | none =>
      guard w.domain.isEmpty
      let sub : Wires := {
        vs := extendSub .nil (k.ds.zip vals)
        cs := (extendSub .nil (k.es.zip caps)).put k.entryTop k.top}
      return (norm sub none k.next,fresh)
  | _ => none
def spliceArms (ρ : Wires) (k : Return) (fresh : Nat) : List Expr → Option (List Expr × Nat)
  | [] => some ([],fresh)
  | e::es => do
    let (e,fresh) ← splice ρ k fresh e
    let (es,fresh) ← spliceArms ρ k fresh es
    return (e::es,fresh)
end

structure Budget where
  fresh : Nat
  left : Nat := 160

-- A straight-line leaf returns by substitution. For multiple exits the
-- continuation is a join with the result ports, the current stack token
-- and all caller capabilities outside the callee's input footprint.
def beta (g : Func) (live : CapPorts) (vs cs ds es : List Nat) (σ : CallSubst)
    (q : NomQuant) (next : Expr) (b : Budget) (opening : Option Opening := none) :
    Option (Expr × Budget) := do
  guard (inlineable g)
  let n := cost g.body
  guard (n ≤ b.left)
  guard (q.isEmpty || n ≤ 12 || opening.isSome)
  let retSub := Verify.combine σ (← Verify.rename g.quant.existsQuant q)
  let localNames := names g.body
  let top ← live.find? stackPort
  let .stackTop depth root := top.2 | none
  let ρ : Wires := {
    σ := instantiate localNames σ b.fresh, stackBase := b.fresh, depth, root,
    vs := extendSub .nil ((g.paramVals.map Prod.fst).zip vs),
    cs := (extendSub .nil ((g.paramCaps.map Prod.fst).zip cs)).put g.paramCaps.length top.1, base := b.fresh}
  let j := b.fresh + g.numVals + g.numCaps + localNames.bound
  let frame := live.filter (fun z => !stackPort z && !cs.contains z.1)
  let fresh := j + 2 + frame.length
  let k : Return := ⟨ds,es,next,none,top.1,top.1,frame,fresh,opening⟩
  let start := fresh + g.numCaps * frame.length
  if q.isEmpty && straight g.body then
    let (out,post) ← splice ρ k start g.body
    return (out,⟨post,b.left - n⟩)
  let extra := (top::frame).zipIdx.map fun ((_,ty),i) => (j+1+i,ty)
  let (vals,caps,ex,suffix) ← match opening with
    | some a => pure (a.vals ++ a.zeros,a.caps,a.binders,a.next)
    | none => do
      let caps ← g.retCaps.mapM retSub.substCap
      pure (ds.zip (g.retVals.map retSub.substVal),es.zip caps,q,next)
  let (cont,post) ← splice ρ {k with jump := some (j,q)} start g.body
  let preserve := (top::frame).map Prod.fst
  let body := norm {cs := extendSub .nil (preserve.zip (extra.map Prod.fst))} none suffix
  return (.jp j vals (caps ++ extra) ex body cont,⟨post,b.left - n⟩)

-- Replay verifier scopes to recover the actual frame at each call,
-- including the implicit stack token and capabilities created in arms.
def frameAt (x : Verify.Ctx) : CapPorts :=
  (List.range' x.floor (x.cs.size-x.floor)).filterMap fun i => (x.cap i).map (i,·)

open Verify in
mutual
def inlineExpr (p : Env) (f : Func) (x : Ctx) (budget : Budget) :
    Expr → Option (Expr × Budget × Ctx)
  | .step i e => do
    let (a,b,y) ← inlineExpr p f (← step p x i) budget e
    return (.step i a,b,y)
  | .branch c es => do
    let (x,specs) ← narrow p x es.length c
    let (as,b,y) ← inlineArms p f (← specs.foldlM reserve x) budget es specs
    return (.branch c as,b,y)
  | .call t vs cs ds es σ q e => do
    let after ← caller p x t vs cs ds es σ q
    let (a,b,y) ← inlineExpr p f after budget e
    let keep := (Expr.call t vs cs ds es σ q a,b,y)
    let .direct id := t | return keep
    if id == f.id || b.left == 0 then return keep
    let some g := p.functions.get id | return keep
    let some (out,b) := beta g (frameAt x) vs cs ds es σ q a b (opening? p after ds es q a) | return keep
    return (out,b,y)
  | .threadJoin r c ds es q e => do
    let (.threadHandle _ fn σ,y) ← x.take c | none
    let (a,b,y) ← inlineExpr p f (← outputs y (← child p fn) ds es σ q) budget e
    return (.threadJoin r c ds es q a,b,y)
  | .jp j ps cs q body cont => do
    let tc := if x.names.stackCells.isEmpty then [] else q.cells
    let tp := if x.stackPos.isEmpty then [] else q.pos
    let y ← bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []} ps cs q tc tp
    let (a,b,y) ← inlineExpr p f y budget body
    let joins := x.joins.put j (ports ps cs q tc tp)
    let (d,b,y) ← inlineExpr p f (y.unwind {x.toScope with joins} x.undo) b cont
    return (.jp j ps cs q a d,b,y)
  | .loop rs ks w ps cs q body => do
    let tc := w.cells.filterMap fun (a,c) => if x.names.stackCells.contains c then some a else none
    let tp := w.pos.filterMap fun (a,e) => if x.stackPos.contains e.baseVar then some a else none
    let t := ports ps cs q tc tp
    let y ← complete x t rs ks w
    let (a,b,y) ← inlineExpr p f (← bindPorts p {y with loop := some t} ps cs q tc tp) budget body
    return (.loop rs ks w ps cs q a,b,y)
  | e => some (e,budget,x)
def inlineArms (p : Env) (f : Func) (x : Ctx) (budget : Budget) :
    List Expr → List Arm → Option (List Expr × Budget × Ctx)
  | [],[] => some ([],budget,x)
  | e::es,a::as => do
    let (d,b,y) ← inlineExpr p f (← activate x a) budget e
    let (ds,b,y) ← inlineArms p f (y.unwind x.toScope x.undo) b es as
    return (d::ds,b,y)
  | _,_ => none
end

def freshStart (f : Func) (s : NomScope) : Nat :=
  let ns := s.noms
  let outer : Names := ⟨⟨ns.cell,ns.pool,ns.pack,ns.handle,s.pos⟩,ns.brand,ns.stack,[]⟩
  f.numVals + f.numCaps + (outer.add (names f.body)).bound

def expandIn (p : Verify.Env) (f : Func) : Option Func := do
  guard (cost f.body ≤ 1024)
  let s ← f.quant.scope?
  let x ← Verify.bindPorts p {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
    f.paramVals f.paramCaps {}
  let b : Budget := {fresh := freshStart f s}
  let (e,_,_) ← inlineExpr p f (← x.bindC x.cs.size (.stackTop 0 0)) b f.body
  return compact f e

def expand (p : Prog) (f : Func) := ((Verify.index p).bind (expandIn · f)).getD f

/-! Elgot sliding. The pure test is evaluated once per incoming edge.
Only the continuing arm crosses the new loop binder. -/

mutual
def usesVal (r : VReg) : Expr → Bool
  | .step i e => (Ports.instr i).reads.contains r || usesVal r e
  | .branch c es => (Ports.narrow c).reads.contains r || armsUseVal r es
  | .call t vs _ _ _ _ _ e => (targetReads t).contains r || vs.contains r || usesVal r e
  | .threadJoin i _ _ _ _ e => i == r || usesVal r e
  | .jp _ _ _ _ b e => usesVal r b || usesVal r e
  | .loop vs _ _ _ _ _ e => vs.contains r || usesVal r e
  | .jmp _ vs .. | .contLoop vs .. | .ret vs .. => vs.contains r
  | .tailCall t vs .. => (targetReads t).contains r || vs.contains r
  | .exit i _ => i == r
  | .trap _ => false
def armsUseVal (r : VReg) : List Expr → Bool
  | [] => false
  | e::es => usesVal r e || armsUseVal r es
end

structure LoopTest where
  pre : List (PureOp × List VReg × VReg)
  cond : NarrowCond
  left : Expr
  right : Expr

def LoopTest.temps (h : LoopTest) := h.pre.map fun z => z.2.2

def peelTest : Expr → Option LoopTest
  | .step (.pure (.simd _ (_::_)) _ _) _ => none
  | .step (.pure op args d) next => do
    let h ← peelTest next
    return {h with pre := (op,args,d)::h.pre}
  | .branch c [a,b] =>
    match c with
    | .brSwitch _ 1 | .brNz .. | .brLt .. | .brLe .. => some ⟨[],c,a,b⟩
    | _ => none
  | _ => none

-- Leave free wires fixed. Extend only at definitions, with a disjoint
-- interval for each group of local binders, including sparse nominals.
def Wires.bindFresh (ρ : Wires) (p : Ports) (ns : Names) (fresh : Nat) : Wires × Nat :=
  let vs := extendSub ρ.vs (p.vals.zip (List.range' fresh p.vals.length))
  let cs := extendSub ρ.cs (p.caps.zip (List.range' fresh p.caps.length))
  let stacks := extendSub ρ.stacks (ns.stacks.map fun i => (i,fresh+i))
  ({ρ with vs,cs,stacks,σ := instantiate ns ρ.σ fresh},
    fresh + max ns.bound (max p.vals.length p.caps.length))

def Wires.freshHeader (ρ : Wires) (ps : ValPorts) (cs : CapPorts) (q : NomQuant)
    (fresh : Nat) : Option (ValPorts × CapPorts × Wires × Nat) := do
  let (s,n) := ρ.bindFresh (.params ps cs q) {q} fresh
  let vals := ps.map fun (r,t) => (s.vMap r,s.σ.substVal t)
  let caps ← cs.mapM fun (c,t) => do return (s.cMap c,← s.cap t)
  return (vals,caps,s,n)

-- The witness domain belongs to the target, not the scope at the
-- jump. In particular a join binds its quantifier only in its body.
abbrev CloneJoins := Verify.Table (JoinId × NomQuant)

mutual
def cloneExit (ρ : Wires) (js : CloneJoins) (loopDom : Option NomQuant) (fresh : Nat) :
    Expr → Option (Expr × Nat)
  | .step i e => do
    let (s,n) := ρ.bindFresh (.instr i) (.step i) fresh
    let (e,n) ← cloneExit s js loopDom n e
    return (.step (s.instr i) e,n)
  | .branch c es => do
    let (s,n) := ρ.bindFresh (.narrow c) {q := Names.cond c} fresh
    let (es,n) ← cloneExitArms s js loopDom n es
    return (.branch (s.narrow c) es,n)
  | .call t vs cs ds es σ q e => do
    let (s,n) := ρ.bindFresh ⟨[],ds,es,q.packs⟩ {q} fresh
    let (e,n) ← cloneExit s js loopDom n e
    return (.call (ρ.target t) (vs.map ρ.vMap) (cs.map ρ.cMap) (ds.map s.vMap)
      (es.map s.cMap) (ρ.call σ) (s.quant q) e,n)
  | .threadJoin r c ds es q e => do
    let (s,n) := ρ.bindFresh ⟨[],ds,es,q.packs⟩ {q} fresh
    let (e,n) ← cloneExit s js loopDom n e
    return (.threadJoin (ρ.vMap r) (ρ.cMap c) (ds.map s.vMap) (es.map s.cMap) (s.quant q) e,n)
  | .jp j ps cs q b e => do
    let (ps,cs,s,n) ← ρ.freshHeader ps cs q (fresh+1)
    let (b,n) ← cloneExit s js loopDom n b
    let (e,n) ← cloneExit ρ (js.put j (fresh,s.quant q)) loopDom n e
    return (.jp fresh ps cs (s.quant q) b e,n)
  | .loop vs ks w ps cs q b => do
    let (ps,cs,s,n) ← ρ.freshHeader ps cs q fresh
    let (b,n) ← cloneExit s js (some (s.quant q)) n b
    return (.loop (vs.map ρ.vMap) (ks.map ρ.cMap) (ρ.witsAt (s.quant q) w) ps cs (s.quant q) b,n)
  | .jmp j vs cs w =>
    let (k,q) := (js.get j).getD (j,w.domain)
    some (.jmp k (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.witsAt q w),fresh)
  | .contLoop vs cs w =>
    some (.contLoop (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.witsAt (loopDom.getD w.domain) w),fresh)
  | .ret vs cs w => some (.ret (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits false w),fresh)
  | .tailCall t vs cs σ w => some (.tailCall (ρ.target t) (vs.map ρ.vMap) (cs.map ρ.cMap)
      (ρ.call σ) (ρ.wits false w),fresh)
  | .exit r c => some (.exit (ρ.vMap r) (ρ.cMap c),fresh)
  | .trap c => some (.trap (ρ.cMap c),fresh)
def cloneExitArms (ρ : Wires) (js : CloneJoins) (loopDom : Option NomQuant) (fresh : Nat) :
    List Expr → Option (List Expr × Nat)
  | [] => some ([],fresh)
  | e::es => do
    let (e,n) ← cloneExit ρ js loopDom fresh e
    let (es,n) ← cloneExitArms ρ js loopDom n es
    return (e::es,n)
end

structure GuardStep where
  test : LoopTest
  bodyFirst : Bool

def GuardStep.out (g : GuardStep) := if g.bodyFirst then g.test.right else g.test.left

structure GuardChain where
  tests : List GuardStep
  temps : List VReg
  body : Expr

-- A guard literal can also be used by the body. Transfer its value
-- explicitly across the cut, until GVN identifies the incoming wires.
def GuardChain.carried (g : GuardChain) : ValPorts :=
  g.tests.flatMap fun t => t.test.pre.filterMap fun
    | (.const w _,[],d) => if usesVal d g.body then some (d,.bits (.int w)) else none
    | _ => none

-- Accumulate a single short-circuit path. A test may use all earlier
-- temporaries. Only the residual body crosses the new feedback binder.
def peelGuards : Nat → Nat → Expr → GuardChain
  | 0,_,e => ⟨[],[],e⟩
  | depth+1,budget,e => Id.run do
    let stop : GuardChain := ⟨[],[],e⟩
    let some h := peelTest e | return stop
    let first := (backs h.right).isEmpty
    let g : GuardStep := ⟨h,first⟩
    let next := if first then h.left else h.right
    let charge := cost g.out
    if !(backs g.out).isEmpty || charge > budget then return stop
    let rest := peelGuards depth (budget-charge) next
    let ds := h.temps ++ (Ports.narrow h.cond).vals
    let literals := h.pre.filterMap fun
      | (.const ..,[],d) => some d
      | _ => none
    if (ds.any fun d => !literals.contains d && usesVal d rest.body) ||
        (names rest.body).joins.any (usesJoin · g.out) then
      return stop
    return ⟨g::rest.tests,ds ++ rest.temps,rest.body⟩

def guardPrefix : Expr → Expr
  | e@(.jp _ _ _ _ out inner) => if (backs out).isEmpty then inner else e
  | e => e

def peelGuardChain (e : Expr) : Option GuardChain := do
  let chain := peelGuards 8 24 (guardPrefix e)
  let count := (backs chain.body).length
  guard (!chain.tests.isEmpty && 1 ≤ count && count ≤ 2)
  return chain

structure LoopGuard where
  chain : GuardChain
  vals : List VReg
  caps : List CapVar

def cloneTests (ρ : Wires) (onBody : Expr) (fresh : Nat) :
    List GuardStep → Option (Expr × Nat)
  | [] => some (onBody,fresh)
  | g::gs => do
    let (out,n) ← cloneExit ρ .nil none fresh g.out
    let (next,n) ← cloneTests ρ onBody n gs
    let arms := if g.bodyFirst then [next,out] else [out,next]
    let e := g.test.pre.foldr (fun (op,args,d) e => Expr.step (ρ.instr (.pure op args d)) e)
      (.branch (ρ.narrow g.test.cond) arms)
    return (e,n)

def cloneGuard (g : LoopGuard) (vals : List VReg) (caps : List CapVar) (wits : ExistsWits)
    (onBody : Expr) (fresh : Nat) : Option (Expr × Nat) :=
  let ds := g.chain.temps
  let ρ : Wires := {
    vs := extendSub (extendSub .nil (g.vals.zip vals)) (ds.zip (List.range' fresh ds.length))
    cs := extendSub .nil (g.caps.zip caps)
    σ := wits.toCallSubst }
  let extra := g.chain.carried.map fun p => ρ.vMap p.1
  let next := match onBody with
    | .contLoop rs cs w => Expr.contLoop (rs ++ extra) cs w
    | .loop rs cs w ps ks q b => .loop (rs ++ extra) cs w (ps ++ g.chain.carried) ks q b
    | e => e
  cloneTests ρ next (fresh+ds.length) g.chain.tests

-- Map just the edges counted by backs. A nested trace binds its own edges.
inductive BackEdit where
  | slide (g : LoopGuard)
  | copy (vals caps : List Nat) (body : Expr)

def BackEdit.apply (g : BackEdit) (vs cs : List Nat) (w : ExistsWits) (fresh : Nat) :=
  match g with
  | .slide h => cloneGuard h vs cs w (.contLoop vs cs w) fresh
  | .copy vals caps body =>
    let ρ : Wires := {vs := extendSub .nil (vals.zip vs),cs := extendSub .nil (caps.zip cs),
                      σ := w.toCallSubst}
    cloneExit ρ .nil none fresh body

mutual
def slideBacks (g : BackEdit) (fresh : Nat) : Expr → Option (Expr × Nat)
  | .contLoop vs cs w => g.apply vs cs w fresh
  | .step i e => do
    let (e,n) ← slideBacks g fresh e
    return (.step i e,n)
  | .call t vs cs ds es σ q e => do
    let (e,n) ← slideBacks g fresh e
    return (.call t vs cs ds es σ q e,n)
  | .threadJoin r c ds es q e => do
    let (e,n) ← slideBacks g fresh e
    return (.threadJoin r c ds es q e,n)
  | .jp j ps cs q b e => do
    let (b,n) ← slideBacks g fresh b
    let (e,n) ← slideBacks g n e
    return (.jp j ps cs q b e,n)
  | .branch c es => do
    let (es,n) ← slideArms g fresh es
    return (.branch c es,n)
  | e => some (e,fresh)
def slideArms (g : BackEdit) (fresh : Nat) : List Expr → Option (List Expr × Nat)
  | [] => some ([],fresh)
  | e::es => do
    let (e,n) ← slideBacks g fresh e
    let (es,n) ← slideArms g n es
    return (e::es,n)
end

def rotateChain (vs : List VReg) (ks : List CapVar) (w : ExistsWits) (ps : ValPorts)
    (cs : CapPorts) (q : NomQuant) (b : Expr) (fresh : Nat) : Option (Expr × Nat) := do
  let chain ← peelGuardChain b
  let g : LoopGuard := ⟨chain,ps.map Prod.fst,cs.map Prod.fst⟩
  let (body,n) ← slideBacks (.slide g) fresh chain.body
  let (e,n) ← cloneGuard g vs ks w (.loop vs ks w ps cs q body) n
  return (e,n)

def rotateLoop (vs : List VReg) (ks : List CapVar) (w : ExistsWits) (ps : ValPorts)
    (cs : CapPorts) (q : NomQuant) (b : Expr) (fresh : Nat) : Option (Expr × Nat) := do
  let .jp j eps ecs eq out inner := b | rotateChain vs ks w ps cs q b fresh
  guard (backs out).isEmpty
  -- A join already abstracts its entire linear context. Reindex its
  -- capability types along the fresh copy of the loop quantifier and
  -- abstract exactly the free Cartesian loop parameters it reads.
  let captures := ps.filter fun p => usesVal p.1 out
  let (extra,_,s,n) ← Wires.freshHeader {} captures [] q fresh
  let u ← Verify.rename (s.quant q) q
  let (out,n) ← cloneExit s .nil none n out
  let inner := plug j (.capture (captures.map Prod.fst) u) inner
  let (e,n) ← rotateChain vs ks w ps cs q inner n
  return (.jp j (extra ++ s.valPorts eps) (s.capPorts ecs) ((s.quant q).append eq) out e,n)

mutual
def nonGhostCost : Expr → Nat
  | .step (.ghost _) e => nonGhostCost e
  -- A transfer to a shared continuation contributes no inlined body.
  -- The separate total cost budget still charges every jump.
  | .jmp .. => 0
  | .step _ e | .threadJoin _ _ _ _ _ e | .call _ _ _ _ _ _ _ e
  | .loop _ _ _ _ _ _ e => nonGhostCost e + 1
  | .jp _ _ _ _ b e => nonGhostCost b + nonGhostCost e + 1
  | .branch _ es => nonGhostArms es + 1
  | _ => 1
def nonGhostArms : List Expr → Nat
  | [] => 0
  | e::es => nonGhostCost e + nonGhostArms es
end

mutual
def hasCallOrLoop : Expr → Bool
  | .call .. | .tailCall .. | .threadJoin .. | .loop .. => true
  | .step _ e => hasCallOrLoop e
  | .jp _ _ _ _ b e => hasCallOrLoop b || hasCallOrLoop e
  | .branch _ es => armsCallOrLoop es
  | _ => false
def armsCallOrLoop : List Expr → Bool
  | [] => false
  | e::es => hasCallOrLoop e || armsCallOrLoop es
end

def unfoldOnce (vals caps : List Nat) (body stepBody : Expr) (fresh : Nat) :=
  slideBacks (.copy vals caps body) fresh stepBody

-- Substitute only at the recursive summand. All early exits retain
-- their guards, even when the trip count is not a multiple of k.
def unfoldLoop (vs : List VReg) (ks : List CapVar) (w : ExistsWits) (ps : ValPorts)
    (cs : CapPorts) (q : NomQuant) (b : Expr) (fresh : Nat) : Option (Expr × Nat) := do
  guard (!hasCallOrLoop b && (backs b).length == 1)
  let ng := nonGhostCost b
  let c := cost b
  guard (ng ≤ 40 && c ≤ 96)
  let vals := ps.map Prod.fst
  let caps := cs.map Prod.fst
  let (twice,n) ← unfoldOnce vals caps b b fresh
  let (body,n) ← if ng ≤ 32 && c ≤ 72 then unfoldOnce vals caps twice twice n else some (twice,n)
  return (.loop vs ks w ps cs q body,n)

mutual
def loopExpr (copies : Bool) (fresh : Nat) : Expr → Expr × Nat
  | .loop vs ks w ps cs q b =>
    let (b,n) := loopExpr copies fresh b
    let change := if copies then unfoldLoop vs ks w ps cs q b n else rotateLoop vs ks w ps cs q b n
    change.getD (.loop vs ks w ps cs q b,n)
  | .step i e =>
    let (e,n) := loopExpr copies fresh e
    (.step i e,n)
  | .call t vs cs ds es σ q e =>
    let (e,n) := loopExpr copies fresh e
    (.call t vs cs ds es σ q e,n)
  | .threadJoin r c ds es q e =>
    let (e,n) := loopExpr copies fresh e
    (.threadJoin r c ds es q e,n)
  | .jp j ps cs q b e =>
    let (b,n) := loopExpr copies fresh b
    let (e,n) := loopExpr copies n e
    (.jp j ps cs q b e,n)
  | .branch c es =>
    let (es,n) := loopArms copies fresh es
    (.branch c es,n)
  | e => (e,fresh)
def loopArms (copies : Bool) (fresh : Nat) : List Expr → List Expr × Nat
  | [] => ([],fresh)
  | e::es =>
    let (e,n) := loopExpr copies fresh e
    let (es,n) := loopArms copies n es
    (e::es,n)
end

def editLoops (copies : Bool) (f : Func) : Option Func := do
  guard (hasLoop f.body && cost f.body ≤ 1024)
  let start := freshStart f (← f.quant.scope?)
  let (e,_) := loopExpr copies start f.body
  return compact f e

def rotate (f : Func) := editLoops false f
def unfold (f : Func) := editLoops true f

end LambekSpec.Passes.StructOpt
