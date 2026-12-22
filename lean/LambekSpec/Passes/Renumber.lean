import LambekSpec.SoundnessMemPack

/-! Compact the three SSA namespaces independently. A first traversal enumerates
definitions, including reservations for all alternatives before the first body.
A second traversal acts on names, including the domains of local edge witnesses.
Function and package signatures have their own binders and stay fixed. -/
namespace LambekSpec.Passes

/-- Value reads for liveness and new names in verifier order. -/
structure Ports where
  reads : List VReg
  vals : List VReg
  caps : List CapVar
  packs : List PackVar

namespace Ports

def matchPorts (r one : VReg) : MatchArmSpecs → Ports
  | .cell ss => ⟨[r, one], [], ss.flatMap fun s => s.outTag :: (s.outFields ++ s.outPads), []⟩
  | .pool ss => ⟨[r, one], ss.flatMap fun ds => ds.flatMap fun (a,b) => [a,b], [], []⟩

def openPorts (rs : List VReg) (ss : List OpenPackArmSpec) : Ports :=
  ⟨rs, ss.flatMap fun s => s.valDsts ++ s.zeroWitDsts, ss.flatMap (·.capDsts),
   ss.flatMap (·.binders.packs)⟩

def ghost : GhostOp → Ports
  | .castPosVal dst eqReg src _ => ⟨[eqReg, src], [dst], [], []⟩
  | .castPosCap eqReg _ _ outCap => ⟨[eqReg], [], [outCap], []⟩
  | .alignWeaken dst src _ => ⟨[src], [dst], [], []⟩
  | .alignStep dst alignReg lenReg => ⟨[alignReg, lenReg], [dst], [], []⟩
  | .memSplit _ outLo outHi lenLo lenHi => ⟨[lenLo, lenHi], [], [outLo, outHi], []⟩
  | .joinMem _ _ outCap => ⟨[], [], [outCap], []⟩
  | .splitCap _ out1 out2 .. => ⟨[], [], [out1, out2], []⟩
  | .joinCap _ _ outCap => ⟨[], [], [outCap], []⟩
  | .dupImm _ out1 out2 => ⟨[], [], [out1, out2], []⟩
  | .dropImm _ => ⟨[], [], [], []⟩
  | .splitFields _ one outFields outPads => ⟨[one], [], outFields ++ outPads, []⟩
  | .joinFields _ _ _ _ _ one outCap _ => ⟨[one], [], [outCap], []⟩
  | .splitUninitVariant _ _ _ one outTag outFields outPads =>
    ⟨[one], [], [outTag] ++ outFields ++ outPads, []⟩
  | .dropTag _ outTag => ⟨[], [], [outTag], []⟩
  | .joinVariant _ _ _ _ _ _ _ one outCap _ => ⟨[one], [], [outCap], []⟩
  | .padUninit _ outCap => ⟨[], [], [outCap], []⟩
  | .uninitPad _ outCap _ => ⟨[], [], [outCap], []⟩
  | .dropMem _ outCap => ⟨[], [], [outCap], []⟩
  | .emptyMem _ _ outCap => ⟨[], [], [outCap], []⟩
  | .castMem _ dstPtr ptr alignR lenR _ outCap => ⟨[ptr, alignR, lenR], [dstPtr], [outCap], []⟩
  | .uncastMem dstPtr ptr caps => ⟨[ptr], [dstPtr], (caps.map Prod.snd).toList, []⟩
  | .brandNew _ outCap => ⟨[], [], [outCap], []⟩
  | .dropBrand _ => ⟨[], [], [], []⟩
  | .poolNew _ outCap _ => ⟨[], [], [outCap], []⟩
  | .staticCap outCap => ⟨[], [], [outCap], []⟩
  | .deposit dstPtr _ ptr _ outReclaim => ⟨[ptr], [dstPtr], [outReclaim], []⟩
  | .reclaimUninit _ _ outReclaim => ⟨[], [], [outReclaim], []⟩
  | .joinReclaim _ _ outCap => ⟨[], [], [outCap], []⟩
  | .reclaimSplit _ outLo outHi lenLo lenHi => ⟨[lenLo, lenHi], [], [outLo, outHi], []⟩
  | .poolDestroy _ outDead => ⟨[], [], [outDead], []⟩
  | .redeem _ _ outMem => ⟨[], [], [outMem], []⟩
  | .promoteAtomic ptr one _ _ dst => ⟨[ptr, one], [], [dst], []⟩
  | .demoteAtomic ptr one _ _ dst => ⟨[ptr, one], [], [dst], []⟩

def memory : MemOp → Ports
  | .load ptr one _ _ _ dsts outPack =>
    ⟨[ptr, one], dsts, (outPack.bind Prod.snd).toList, (outPack.map Prod.fst).toList⟩
  | .store ptr one _ _ _ vals => ⟨[ptr, one] ++ vals, [], [], []⟩
  | .put ptr one _ outCap _ _ vals _ => ⟨[ptr, one] ++ vals, [], [outCap], []⟩
  | .take ptr one _ outCap _ _ dsts outPack =>
    ⟨[ptr, one], dsts, [outCap] ++ (outPack.bind Prod.snd).toList, (outPack.map Prod.fst).toList⟩
  | .putTag _ _ ptr one _ outTag => ⟨[ptr, one], [], [outTag], []⟩
  | .mkPack _ _ _ pv _ tagDst slotDsts capDst valArgs zeroWitArgs _ =>
    ⟨valArgs ++ zeroWitArgs, tagDst.toList ++ slotDsts, capDst.toList, [pv]⟩
  | .openPack _ _ _ binders slotSrcs _ valDsts zeroWitDsts capDsts =>
    ⟨slotSrcs, valDsts ++ zeroWitDsts, capDsts, binders.packs⟩
  | .splitCut dstLoLen dstHiLen _ cutR lenR => ⟨[cutR, lenR], [dstLoLen, dstHiLen], [], []⟩
  | .splitIdxPos dstPre dstOne dstPost _ _ idxR lenR =>
    ⟨[idxR, lenR], [dstPre, dstOne, dstPost], [], []⟩
  | .lenJoin dst len1 len2 => ⟨[len1, len2], [dst], [], []⟩
  | .lenBytes dst _ lenR => ⟨[lenR], [dst], [], []⟩
  | .oneLen dst oneR => ⟨[oneR], [dst], [], []⟩
  | .zeroLen dst _ anchorR _ => ⟨[anchorR], [dst], [], []⟩
  | .ptrSplit dstLo dstHi _ ptr lenLo lenHi => ⟨[ptr, lenLo, lenHi], [dstLo, dstHi], [], []⟩
  | .ptrJoin dst ptrLo ptrHi => ⟨[ptrLo, ptrHi], [dst], [], []⟩
  | .ptrField dstPtr dstOne _ _ _ ptr one => ⟨[ptr, one], [dstPtr, dstOne], [], []⟩
  | .pushStack _ _ _ _ _ _ dstLen dstPtr dstAlign _ outTop outFrame outMem =>
    ⟨[], [dstLen, dstPtr, dstAlign], [outTop, outFrame, outMem], []⟩
  | .popStack ptr _ _ _ outTop => ⟨[ptr], [], [outTop], []⟩
  | .freeCell ptr .. => ⟨[ptr], [], [], []⟩
  | .staticPtr dstPtr dstLen .. => ⟨[], [dstPtr, dstLen], [], []⟩
  | .mkFnPtr dst .. => ⟨[], [dst], [], []⟩
  | .mkClosure dst _ _ cellPtr cellOne .. => ⟨[cellPtr, cellOne], [dst], [], []⟩

def effect : EffectOp → Ports
  | .ioEmit val _ => ⟨[val], [], [], []⟩
  | .mmioLoad dst _ addr _ => ⟨[addr], [dst], [], []⟩
  | .mmioStore _ addr val _ => ⟨[addr, val], [], [], []⟩
  | .atomicLoad _ _ _ ptr one _ _ _ _ dsts outPack => ⟨[ptr, one], dsts, [], outPack.toList⟩
  | .atomicStore _ _ _ ptr one vals .. => ⟨[ptr, one] ++ vals, [], [], []⟩
  | .atomicRmw _ _ _ _ ptr one val dstOld .. => ⟨[ptr, one, val], dstOld.toList, [], []⟩
  | .atomicCas _ _ _ _ _ ptr one exp des dstOld dstOk _ _ _ _ outPack =>
    ⟨[ptr, one] ++ exp ++ des, dstOld ++ [dstOk], [], outPack.toList⟩
  | .fence _ _ upgradeSrcs upgradeDsts => ⟨upgradeSrcs, upgradeDsts, [], []⟩
  | .atomicWaitEq _ ptr one exp .. => ⟨[ptr, one, exp], [], [], []⟩
  | .cpuRelax _ => ⟨[], [], [], []⟩

def narrow : NarrowCond → Ports
  | .brHasFeat _ d => ⟨[], [], [d], []⟩
  | .brSwitch scrut _ => ⟨[scrut], [], [], []⟩
  | .brNz src dstNz => ⟨[src], [dstNz], [], []⟩
  | .brLt val len dstIdx => ⟨[val, len], [dstIdx], [], []⟩
  | .brLe val len dstCut => ⟨[val, len], [dstCut], [], []⟩
  | .brUnconsLen len _ dstEq dstOne dstTail => ⟨[len], [dstEq, dstOne, dstTail], [], []⟩
  | .brTakeBytes len _ _ dstOne dstTail => ⟨[len], [dstOne, dstTail], [], []⟩
  | .brLtIdx i j len _ _ dstPre dstOne dstPost dstRemIdx =>
    ⟨[i, j, len], [dstPre, dstOne, dstPost, dstRemIdx], [], []⟩
  | .brAdj ptr1 len1 ptr2 dstEq => ⟨[ptr1, len1, ptr2], [dstEq], [], []⟩
  | .brAligned ptr _ dstAlign => ⟨[ptr], [dstAlign], [], []⟩
  | .brDivLen len _ dstLen => ⟨[len], [dstLen], [], []⟩
  | .brPoolCastPod _ ptr len dstPtr dstLen => ⟨[ptr, len], [dstPtr, dstLen], [], []⟩
  | .brAllocCell bytes alignReg _ _ _ _ dstLen dstPtr dstAlign memCap baseCap =>
    ⟨[bytes, alignReg], [dstLen, dstPtr, dstAlign], [memCap, baseCap], []⟩
  | .brMatch _ ptr one _ armSpecs => matchPorts ptr one armSpecs
  | .brOpenPack _ _ _ tagSrc slotSrcs _ armSpecs => openPorts (tagSrc.toList ++ slotSrcs) armSpecs
  | .brSpawn _ argVals _ _ _ dstId handle _ => ⟨argVals, [dstId], [handle], []⟩

def instr : Instr → Ports
  | .pure _ args d => ⟨args, [d], [], []⟩
  | .ghost g => ghost g
  | .mem m => memory m
  | .effect e => effect e

def params (vs : ValPorts) (cs : CapPorts) (q : NomQuant) : Ports :=
  ⟨[], vs.map Prod.fst, cs.map Prod.fst, q.packs⟩

end Ports

/-- Each assigned index identifies one original name. Out-of-domain lookups
are placed above the entire image so a missing definition cannot capture a use. -/
structure Numbering where
  next : Nat
  ids : Verify.Table Nat
  unchanged : Bool
  bound : ∀ i j, ids.get i = some j → j < next
  inj : ∀ i k j, ids.get i = some j → ids.get k = some j → i = k

namespace Numbering

def empty : Numbering := by
  have miss (i j : Nat) (h : (Verify.Table.nil : Verify.Table Nat).get i = some j) : False := by
    unfold Verify.Table.get at h
    generalize (i+1).log2 = n at h
    cases n <;> cases h
  exact ⟨0, .nil, true, fun i j h => (miss i j h).elim, fun i _ j h => (miss i j h).elim⟩

def bind (s : Numbering) (r : Nat) : Numbering :=
  ⟨s.next + 1, s.ids.put r s.next, s.unchanged && r == s.next, by
    intro i j h
    by_cases eq : i = r
    · subst i
      rw [Verify.Table.get_put_same] at h
      cases h
      exact Nat.lt_succ_self _
    rw [Verify.Table.get_put_ne _ _ eq] at h
    exact Nat.lt_succ_of_lt (s.bound _ _ h), by
    intro i k j a b
    by_cases e : i = r
    · subst i
      rw [Verify.Table.get_put_same] at a
      cases a
      by_cases ne : k = r
      · exact ne.symm
      rw [Verify.Table.get_put_ne _ _ ne] at b
      exact False.elim (Nat.lt_irrefl _ (s.bound _ _ b))
    rw [Verify.Table.get_put_ne _ _ e] at a
    by_cases ne : k = r
    · subst k
      rw [Verify.Table.get_put_same] at b
      cases b
      exact False.elim (Nat.lt_irrefl _ (s.bound _ _ a))
    rw [Verify.Table.get_put_ne _ _ ne] at b
    exact s.inj _ _ _ a b⟩

def image (s : Numbering) (i : Nat) := (s.ids.get i).getD (s.next + i)

theorem injective (s : Numbering) {i k} (h : s.image i = s.image k) : i = k := by
  unfold image at h
  cases a : s.ids.get i <;> cases b : s.ids.get k <;> rw [a,b] at h <;>
    dsimp only [Option.getD] at h
  · exact Nat.add_left_cancel h
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ i) (h.symm ▸ s.bound _ _ b))
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ k) (h ▸ s.bound _ _ a))
  · cases h
    exact s.inj _ _ _ a b

end Numbering

structure Renaming where
  vs : Numbering := .empty
  cs : Numbering := .empty
  ps : Numbering := .empty

namespace Renaming

def vMap (ρ : Renaming) := ρ.vs.image
def cMap (ρ : Renaming) := ρ.cs.image
def pMap (ρ : Renaming) := ρ.ps.image

def bind (ρ : Renaming) (p : Ports) : Renaming :=
  ⟨p.vals.foldl Numbering.bind ρ.vs, p.caps.foldl Numbering.bind ρ.cs,
   p.packs.foldl Numbering.bind ρ.ps⟩

mutual
def scan (ρ : Renaming) : Expr → Renaming
  | .step i e => scan (ρ.bind (.instr i)) e
  | .call _ _ _ vs cs _ q e | .threadJoin _ _ vs cs q e =>
    scan (ρ.bind ⟨[],vs,cs,q.packs⟩) e
  | .jp _ vs cs q body cont => scan (scan (ρ.bind (.params vs cs q)) body) cont
  | .loop _ _ _ vs cs q body => scan (ρ.bind (.params vs cs q)) body
  | .branch c es => scanArms (ρ.bind (.narrow c)) es
  | _ => ρ
def scanArms (ρ : Renaming) : List Expr → Renaming
  | [] => ρ
  | e::es => scanArms (scan ρ e) es
end

def ofFunc (f : Func) : Renaming :=
  let first : Ports := ⟨[], f.paramVals.map Prod.fst,
    f.paramCaps.map Prod.fst ++ [f.paramCaps.length], f.quant.forallNoms.pack⟩
  scan (bind {} first) f.body

def quant (ρ : Renaming) (q : NomQuant) := {q with packs := q.packs.map ρ.pMap}
def call (ρ : Renaming) (σ : CallSubst) :=
  {σ with packs := σ.packs.map fun (k,r) => (k,ρ.pMap r)}

def wits (ρ : Renaming) (localDomain : Bool) (w : ExistsWits) :=
  {w with packs := w.packs.map fun (k,r) => (if localDomain then ρ.pMap k else k,ρ.pMap r)}

def val (ρ : Renaming) : Verify.V → Verify.V
  | .packTag k ps r o => .packTag k ps (ρ.pMap r) o
  | .packSlot k ps r i dep o => .packSlot k ps (ρ.pMap r) i dep o
  | v => v

def cap (ρ : Renaming) : Verify.C → Verify.C
  | .packCap k ps r => .packCap k ps (ρ.pMap r)
  | .threadHandle h fn σ => .threadHandle h fn (ρ.call σ)
  | c => c

def vals (ρ : Renaming) (xs : ValPorts) : ValPorts := xs.map fun (i,t) => (ρ.vMap i,ρ.val t)
def caps (ρ : Renaming) (xs : CapPorts) : CapPorts := xs.map fun (i,t) => (ρ.cMap i,ρ.cap t)
def capPair (ρ : Renaming) (p : Option (CapVar × CapVar)) :=
  p.map fun (i,j) => (ρ.cMap i,ρ.cMap j)
def packOut (ρ : Renaming) (p : Option (PackVar × Option CapVar)) :=
  p.map fun (i,j) => (ρ.pMap i,j.map ρ.cMap)

def matchArms (ρ : Renaming) : MatchArmSpecs → MatchArmSpecs
  | .cell ss => .cell (ss.map fun s =>
    ⟨ρ.cMap s.outTag, s.outFields.map ρ.cMap, s.outPads.map ρ.cMap⟩)
  | .pool ss => .pool (ss.map fun ds => ds.map fun (i,j) => (ρ.vMap i,ρ.vMap j))

def openArm (ρ : Renaming) (s : OpenPackArmSpec) : OpenPackArmSpec :=
  ⟨ρ.quant s.binders, s.valDsts.map ρ.vMap, s.zeroWitDsts.map ρ.vMap, s.capDsts.map ρ.cMap⟩

def ghost (ρ : Renaming) : GhostOp → GhostOp
  | .castPosVal dst eqReg src sym => .castPosVal (ρ.vMap dst) (ρ.vMap eqReg) (ρ.vMap src) sym
  | .castPosCap eqReg sym inCap outCap =>
    .castPosCap (ρ.vMap eqReg) sym (ρ.cMap inCap) (ρ.cMap outCap)
  | .alignWeaken dst src a => .alignWeaken (ρ.vMap dst) (ρ.vMap src) a
  | .alignStep dst alignReg lenReg => .alignStep (ρ.vMap dst) (ρ.vMap alignReg) (ρ.vMap lenReg)
  | .memSplit inCap outLo outHi lenLo lenHi =>
    .memSplit (ρ.cMap inCap) (ρ.cMap outLo) (ρ.cMap outHi) (ρ.vMap lenLo) (ρ.vMap lenHi)
  | .joinMem capLo capHi outCap => .joinMem (ρ.cMap capLo) (ρ.cMap capHi) (ρ.cMap outCap)
  | .splitCap inCap out1 out2 s1 s2 => .splitCap (ρ.cMap inCap) (ρ.cMap out1) (ρ.cMap out2) s1 s2
  | .joinCap cap1 cap2 outCap => .joinCap (ρ.cMap cap1) (ρ.cMap cap2) (ρ.cMap outCap)
  | .dupImm inCap out1 out2 => .dupImm (ρ.cMap inCap) (ρ.cMap out1) (ρ.cMap out2)
  | .dropImm inCap => .dropImm (ρ.cMap inCap)
  | .splitFields inCap one outFields outPads =>
    .splitFields (ρ.cMap inCap) (ρ.vMap one) (outFields.map ρ.cMap) (outPads.map ρ.cMap)
  | .joinFields tid c m inFields inPads one outCap pools =>
    .joinFields tid c m (inFields.map ρ.cMap) (inPads.map ρ.cMap) (ρ.vMap one) (ρ.cMap outCap)
      pools
  | .splitUninitVariant tid armIdx inCap one outTag outFields outPads =>
    .splitUninitVariant tid armIdx (ρ.cMap inCap) (ρ.vMap one) (ρ.cMap outTag)
      (outFields.map ρ.cMap) (outPads.map ρ.cMap)
  | .dropTag inTag outTag => .dropTag (ρ.cMap inTag) (ρ.cMap outTag)
  | .joinVariant tid armIdx c m inTag inFields inPads one outCap pools =>
    .joinVariant tid armIdx c m (ρ.cMap inTag) (inFields.map ρ.cMap) (inPads.map ρ.cMap)
      (ρ.vMap one) (ρ.cMap outCap) pools
  | .padUninit inCap outCap => .padUninit (ρ.cMap inCap) (ρ.cMap outCap)
  | .uninitPad inCap outCap m => .uninitPad (ρ.cMap inCap) (ρ.cMap outCap) m
  | .dropMem inCap outCap => .dropMem (ρ.cMap inCap) (ρ.cMap outCap)
  | .emptyMem toShare inCap outCap => .emptyMem toShare (ρ.cMap inCap) (ρ.cMap outCap)
  | .castMem targetTy dstPtr ptr alignR lenR inCap outCap =>
    .castMem targetTy (ρ.vMap dstPtr) (ρ.vMap ptr) (ρ.vMap alignR) (ρ.vMap lenR) (ρ.cMap inCap)
      (ρ.cMap outCap)
  | .uncastMem dstPtr ptr caps => .uncastMem (ρ.vMap dstPtr) (ρ.vMap ptr) (ρ.capPair caps)
  | .brandNew r outCap => .brandNew r (ρ.cMap outCap)
  | .dropBrand cv => .dropBrand (ρ.cMap cv)
  | .poolNew r outCap mode => .poolNew r (ρ.cMap outCap) mode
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

def memory (ρ : Renaming) : MemOp → MemOp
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
    .mkPack pid pools armIdx (ρ.pMap pv) (ρ.wits false wits) (tagDst.map ρ.vMap)
      (slotDsts.map ρ.vMap) (capDst.map ρ.cMap) (valArgs.map ρ.vMap) (zeroWitArgs.map ρ.vMap)
      (capArgs.map ρ.cMap)
  | .openPack pid pools pv binders slotSrcs capSrc valDsts zeroWitDsts capDsts =>
    .openPack pid pools (ρ.pMap pv) (ρ.quant binders) (slotSrcs.map ρ.vMap) (capSrc.map ρ.cMap)
      (valDsts.map ρ.vMap) (zeroWitDsts.map ρ.vMap) (capDsts.map ρ.cMap)
  | .splitCut dstLoLen dstHiLen mid cutR lenR =>
    .splitCut (ρ.vMap dstLoLen) (ρ.vMap dstHiLen) mid (ρ.vMap cutR) (ρ.vMap lenR)
  | .splitIdxPos dstPre dstOne dstPost i0 i1 idxR lenR =>
    .splitIdxPos (ρ.vMap dstPre) (ρ.vMap dstOne) (ρ.vMap dstPost) i0 i1 (ρ.vMap idxR)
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
    .pushStack bytes align c lo hi sNext (ρ.vMap dstLen) (ρ.vMap dstPtr) (ρ.vMap dstAlign)
      (ρ.cMap inTop) (ρ.cMap outTop) (ρ.cMap outFrame) (ρ.cMap outMem)
  | .popStack ptr inTop inFrame inMem outTop =>
    .popStack (ρ.vMap ptr) (ρ.cMap inTop) (ρ.cMap inFrame) (ρ.cMap inMem) (ρ.cMap outTop)
  | .freeCell ptr baseCap memCap => .freeCell (ρ.vMap ptr) (ρ.cMap baseCap) (ρ.cMap memCap)
  | .staticPtr dstPtr dstLen lo hi staticId =>
    .staticPtr (ρ.vMap dstPtr) (ρ.vMap dstLen) lo hi staticId
  | .mkFnPtr dst fid sid => .mkFnPtr (ρ.vMap dst) fid sid
  | .mkClosure dst sid envPoolIdx cellPtr cellOne poolCap extraPools =>
    .mkClosure (ρ.vMap dst) sid envPoolIdx (ρ.vMap cellPtr) (ρ.vMap cellOne) (ρ.cMap poolCap)
      extraPools

def effect (ρ : Renaming) : EffectOp → EffectOp
  | .ioEmit val ioCap => .ioEmit (ρ.vMap val) (ρ.cMap ioCap)
  | .mmioLoad dst w addr mmioCap => .mmioLoad (ρ.vMap dst) w (ρ.vMap addr) (ρ.cMap mmioCap)
  | .mmioStore w addr val mmioCap => .mmioStore w (ρ.vMap addr) (ρ.vMap val) (ρ.cMap mmioCap)
  | .atomicLoad ty ord scope ptr one cap syncCap tgtPool featCap dsts outPack =>
    .atomicLoad ty ord scope (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap cap) (ρ.cMap syncCap)
      (tgtPool.map ρ.cMap) (featCap.map ρ.cMap) (dsts.map ρ.vMap) (outPack.map ρ.pMap)
  | .atomicStore ty ord scope ptr one vals cap syncCap tgtPool featCap =>
    .atomicStore ty ord scope (ρ.vMap ptr) (ρ.vMap one) (vals.map ρ.vMap) (ρ.cMap cap)
      (ρ.cMap syncCap) (tgtPool.map ρ.cMap) (featCap.map ρ.cMap)
  | .atomicRmw op w ord scope ptr one val dstOld cap syncCap =>
    .atomicRmw op w ord scope (ρ.vMap ptr) (ρ.vMap one) (ρ.vMap val) (dstOld.map ρ.vMap)
      (ρ.cMap cap) (ρ.cMap syncCap)
  | .atomicCas ty isWeak succOrd failOrd scope ptr one exp des dstOld dstOk cap syncCap tgtPool featCap outPack =>
    .atomicCas ty isWeak succOrd failOrd scope (ρ.vMap ptr) (ρ.vMap one) (exp.map ρ.vMap)
      (des.map ρ.vMap) (dstOld.map ρ.vMap) (ρ.vMap dstOk) (ρ.cMap cap) (ρ.cMap syncCap)
      (tgtPool.map ρ.cMap) (featCap.map ρ.cMap) (outPack.map ρ.pMap)
  | .fence kind syncCap upgradeSrcs upgradeDsts =>
    .fence kind (ρ.cMap syncCap) (upgradeSrcs.map ρ.vMap) (upgradeDsts.map ρ.vMap)
  | .atomicWaitEq w ptr one exp cap syncCap =>
    .atomicWaitEq w (ρ.vMap ptr) (ρ.vMap one) (ρ.vMap exp) (ρ.cMap cap) (ρ.cMap syncCap)
  | .cpuRelax syncCap => .cpuRelax (ρ.cMap syncCap)

def narrow (ρ : Renaming) : NarrowCond → NarrowCond
  | .brHasFeat f d => .brHasFeat f (ρ.cMap d)
  | .brSwitch scrut numArms => .brSwitch (ρ.vMap scrut) numArms
  | .brNz src dstNz => .brNz (ρ.vMap src) (ρ.vMap dstNz)
  | .brLt val len dstIdx => .brLt (ρ.vMap val) (ρ.vMap len) (ρ.vMap dstIdx)
  | .brLe val len dstCut => .brLe (ρ.vMap val) (ρ.vMap len) (ρ.vMap dstCut)
  | .brUnconsLen len mid dstEq dstOne dstTail =>
    .brUnconsLen (ρ.vMap len) mid (ρ.vMap dstEq) (ρ.vMap dstOne) (ρ.vMap dstTail)
  | .brTakeBytes len k mid dstOne dstTail =>
    .brTakeBytes (ρ.vMap len) k mid (ρ.vMap dstOne) (ρ.vMap dstTail)
  | .brLtIdx i j len p0 p1 dstPre dstOne dstPost dstRemIdx =>
    .brLtIdx (ρ.vMap i) (ρ.vMap j) (ρ.vMap len) p0 p1 (ρ.vMap dstPre) (ρ.vMap dstOne)
      (ρ.vMap dstPost) (ρ.vMap dstRemIdx)
  | .brAdj ptr1 len1 ptr2 dstEq => .brAdj (ρ.vMap ptr1) (ρ.vMap len1) (ρ.vMap ptr2) (ρ.vMap dstEq)
  | .brAligned ptr a dstAlign => .brAligned (ρ.vMap ptr) a (ρ.vMap dstAlign)
  | .brDivLen len stride dstLen => .brDivLen (ρ.vMap len) stride (ρ.vMap dstLen)
  | .brPoolCastPod targetTy ptr len dstPtr dstLen =>
    .brPoolCastPod targetTy (ρ.vMap ptr) (ρ.vMap len) (ρ.vMap dstPtr) (ρ.vMap dstLen)
  | .brAllocCell bytes alignReg minAlign c lo hi dstLen dstPtr dstAlign memCap baseCap =>
    .brAllocCell (ρ.vMap bytes) (ρ.vMap alignReg) minAlign c lo hi (ρ.vMap dstLen) (ρ.vMap dstPtr)
      (ρ.vMap dstAlign) (ρ.cMap memCap) (ρ.cMap baseCap)
  | .brMatch tid ptr one cap armSpecs =>
    .brMatch tid (ρ.vMap ptr) (ρ.vMap one) (ρ.cMap cap) (ρ.matchArms armSpecs)
  | .brOpenPack pid pools pv tagSrc slotSrcs capSrc armSpecs =>
    .brOpenPack pid pools (ρ.pMap pv) (tagSrc.map ρ.vMap) (slotSrcs.map ρ.vMap)
      (capSrc.map ρ.cMap) (armSpecs.map ρ.openArm)
  | .brSpawn fn argVals argCaps syncCap hVar dstId handle subst =>
    .brSpawn fn (argVals.map ρ.vMap) (argCaps.map ρ.cMap) (ρ.cMap syncCap) hVar (ρ.vMap dstId)
      (ρ.cMap handle) (ρ.call subst)

def pureOp (ρ : Renaming) : PureOp → PureOp
  | .simd op c => .simd op (c.map ρ.cMap)
  | op => op

def instr (ρ : Renaming) : Instr → Instr
  | .pure op args d => .pure (ρ.pureOp op) (args.map ρ.vMap) (ρ.vMap d)
  | .ghost g => .ghost (ρ.ghost g)
  | .mem m => .mem (ρ.memory m)
  | .effect e => .effect (ρ.effect e)

def target (ρ : Renaming) : CallTarget → CallTarget
  | .indirect r => .indirect (ρ.vMap r)
  | .closure r => .closure (ρ.vMap r)
  | k => k

end Renaming

mutual
def renumberExpr (ρ : Renaming) : Expr → Expr
  | .step i e => .step (ρ.instr i) (renumberExpr ρ e)
  | .call k rs cs ds ts σ q e =>
    .call (ρ.target k) (rs.map ρ.vMap) (cs.map ρ.cMap) (ds.map ρ.vMap) (ts.map ρ.cMap)
      (ρ.call σ) (ρ.quant q) (renumberExpr ρ e)
  | .threadJoin r c vs cs q e =>
    .threadJoin (ρ.vMap r) (ρ.cMap c) (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.quant q)
      (renumberExpr ρ e)
  | .jp j vs cs q body cont =>
    .jp j (ρ.vals vs) (ρ.caps cs) (ρ.quant q) (renumberExpr ρ body) (renumberExpr ρ cont)
  | .loop vs cs w ds ts q body =>
    .loop (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits true w) (ρ.vals ds) (ρ.caps ts)
      (ρ.quant q) (renumberExpr ρ body)
  | .branch c es => .branch (ρ.narrow c) (renumberArms ρ es)
  | .jmp j rs cs w => .jmp j (rs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits true w)
  | .contLoop rs cs w => .contLoop (rs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits true w)
  | .tailCall k rs cs σ w =>
    .tailCall (ρ.target k) (rs.map ρ.vMap) (cs.map ρ.cMap) (ρ.call σ) (ρ.wits false w)
  | .ret rs cs w => .ret (rs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits false w)
  | .exit r c => .exit (ρ.vMap r) (ρ.cMap c)
  | .trap c => .trap (ρ.cMap c)
def renumberArms (ρ : Renaming) : List Expr → List Expr
  | [] => []
  | e::es => renumberExpr ρ e :: renumberArms ρ es
end

def renumberFunc (f : Func) : Func :=
  let ρ := Renaming.ofFunc f
  if ρ.vs.unchanged && ρ.cs.unchanged && ρ.ps.unchanged then
    {f with numVals := ρ.vs.next, numCaps := ρ.cs.next, numPacks := ρ.ps.next}
  else
  {f with paramVals := ρ.vals f.paramVals, paramCaps := ρ.caps f.paramCaps,
          body := renumberExpr ρ f.body, numVals := ρ.vs.next, numCaps := ρ.cs.next,
          numPacks := ρ.ps.next}

def renumberProg (p : Prog) : Prog := {p with funcs := p.funcs.map renumberFunc}

private theorem detects_step (ρ : Renaming) (k : Prog.Feature) (i : Instr) (e e' : Expr) :
    Prog.detects k (.step (ρ.instr i) e') = Prog.detects k (.step i e) := by
  cases i with
  | pure op => cases op <;> cases k <;> rfl
  | ghost g => cases g <;> cases k <;> rfl
  | mem => cases k <;> rfl
  | effect op => cases op <;> cases k <;> rfl

private theorem detects_branch (ρ : Renaming) (k : Prog.Feature) (c : NarrowCond)
    (es es' : List Expr) :
    Prog.detects k (.branch (ρ.narrow c) es') = Prog.detects k (.branch c es) := by
  cases c <;> cases k <;> rfl

mutual
theorem renumberExpr_uses (ρ : Renaming) (k : Prog.Feature) (e : Expr) :
    Prog.uses k (renumberExpr ρ e) = Prog.uses k e := by
  cases e with
  | step i e =>
    conv => rhs; rw [Prog.uses]
    rw [renumberExpr,Prog.uses,detects_step,renumberExpr_uses ρ k e]
  | branch c es =>
    conv => rhs; rw [Prog.uses]
    rw [renumberExpr,Prog.uses,detects_branch,renumberArms_uses ρ k es]
  | jp j vs cs q b e =>
    rw [renumberExpr,Prog.uses,Prog.uses]
    rw [renumberExpr_uses ρ k b,renumberExpr_uses ρ k e]
    cases k <;> rfl
  | call _ _ _ _ _ _ _ e | threadJoin _ _ _ _ _ e | loop _ _ _ _ _ _ e =>
    rw [renumberExpr,Prog.uses,Prog.uses]
    rw [renumberExpr_uses ρ k e]
    cases k <;> rfl
  | _ => cases k <;> rfl

theorem renumberArms_uses (ρ : Renaming) (k : Prog.Feature) (es : List Expr) :
    Prog.usesArms k (renumberArms ρ es) = Prog.usesArms k es := by
  cases es with
  | nil => rfl
  | cons e es =>
    rw [renumberArms,Prog.usesArms,Prog.usesArms,renumberExpr_uses ρ k e,
        renumberArms_uses ρ k es]
end

theorem renumberProg_uses (p : Prog) (k : Prog.Feature) :
    ((renumberProg p).funcs.any fun f => Prog.uses k f.body) =
      (p.funcs.any fun f => Prog.uses k f.body) := by
  change ((p.funcs.map renumberFunc).any _) = _
  generalize p.funcs = fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,ih]
    unfold renumberFunc
    dsimp only
    split
    · rfl
    exact congrArg (· || _) (renumberExpr_uses (Renaming.ofFunc f) k f.body)

theorem renumberProg_features (p : Prog) :
    (renumberProg p).usesThreads = p.usesThreads ∧
    (renumberProg p).usesAtomics = p.usesAtomics ∧
    (renumberProg p).usesIo = p.usesIo ∧
    (renumberProg p).usesMmio = p.usesMmio ∧
    (renumberProg p).usesAddrObs = p.usesAddrObs ∧
    (renumberProg p).hasExtern = p.hasExtern ∧
    (renumberProg p).hasTau = p.hasTau ∧
    (renumberProg p).hasRec = p.hasRec :=
  ⟨renumberProg_uses p .threads,renumberProg_uses p .atomics,renumberProg_uses p .io,
    renumberProg_uses p .mmio,renumberProg_uses p .addr,rfl,rfl,rfl⟩

namespace Dense
open Verify

/-- At each checkpoint the next three fresh names agree with the
verifier. Names allocated so far were in preorder, and no earlier call
edge has been lost, even across a lexical unwind. -/
structure Follows (P : Table Verify.Ports → Prop) (prior : List Nat) (ρ : Renaming) (x : Ctx) : Prop where
  vs : ρ.vs.next = x.vs.size
  cs : ρ.cs.next = x.cs.size
  ps : ρ.ps.next = x.nextPack
  v : ρ.vs.unchanged = true
  c : ρ.cs.unchanged = true
  p : ρ.ps.unchanged = true
  calls : prior ⊆ x.calls
  control : P x.joins

abbrev Fits := Follows (fun _ => True)

variable {P : Table Verify.Ports → Prop} {prior : List Nat}
variable {ρ : Renaming} {x y : Ctx}

theorem Follows.move (h : Follows P prior ρ x) (v : y.vs.size = x.vs.size)
    (c : y.cs.size = x.cs.size) (p : y.nextPack = x.nextPack) (calls : x.calls ⊆ y.calls)
    (control : P x.joins → P y.joins := by exact id) : Follows P prior ρ y :=
  ⟨h.vs.trans v.symm,h.cs.trans c.symm,h.ps.trans p.symm,h.v,h.c,h.p,h.calls.trans calls,control h.control⟩

theorem Follows.take (h : Follows P prior ρ x) {i t} (run : x.take i = some (t,y)) : Follows P prior ρ y := by
  refine h.move (congrArg Array.size (Ctx.take_preserves_vs run)) (Ctx.take_size run) ?_ ?_ ?_
  all_goals
    obtain ⟨_,_,eq⟩ := option_bind_some run
    cases eq
    first | rfl | exact fun {_} m => m | exact id

theorem Follows.useC (h : Follows P prior ρ x) {i t} (run : x.useC i t = some y) : Follows P prior ρ y :=
  h.take (Ctx.useC_iff.mp run)

theorem Follows.bindV (h : Follows P prior ρ x) {i t} (run : x.bindV i t = some y) :
    Follows P prior {ρ with vs := ρ.vs.bind i} y := by
  obtain ⟨eq,_,cc,_⟩ := Ctx.bindV_inv run
  refine ⟨(congrArg Nat.succ h.vs).trans (Ctx.bindV_size run).symm,
    h.cs.trans (congrArg Array.size cc.symm),?_,?_,h.c,h.p,?_,?_⟩
  · obtain ⟨_,_,e⟩ := option_bind_some run
    cases e
    exact h.ps
  · exact Bool.and_eq_true _ _ |>.mpr ⟨h.v,Nat.beq_eq.mpr (eq.trans h.vs.symm)⟩
  all_goals
    obtain ⟨_,_,e⟩ := option_bind_some run
    cases e; first | exact h.calls | exact h.control

theorem Follows.bindC (h : Follows P prior ρ x) {i t} (run : x.bindC i t = some y) :
    Follows P prior {ρ with cs := ρ.cs.bind i} y := by
  obtain ⟨eq,_,vv,_⟩ := Ctx.bindC_inv run
  refine ⟨h.vs.trans (congrArg Array.size vv.symm),
    (congrArg Nat.succ h.cs).trans (Ctx.bindC_size run).symm,?_,h.v,?_,h.p,?_,?_⟩
  · obtain ⟨_,_,a⟩ := option_bind_some run
    dsimp only at a
    split at a
    · obtain ⟨_,_,b⟩ := option_bind_some a
      cases b
      exact h.ps
    · cases a
      exact h.ps
  · exact Bool.and_eq_true _ _ |>.mpr ⟨h.c,Nat.beq_eq.mpr (eq.trans h.cs.symm)⟩
  all_goals
    obtain ⟨_,_,a⟩ := option_bind_some run
    dsimp only at a
    split at a
    · obtain ⟨_,_,b⟩ := option_bind_some a
      cases b; first | exact h.calls | exact h.control
    · cases a; first | exact h.calls | exact h.control

theorem Follows.values (h : Follows P prior ρ x) {vs : ValPorts}
    (run : vs.foldlM (fun u (i,t) => u.bindV i t) x = some y) :
    Follows P prior {ρ with vs := (vs.map Prod.fst).foldl Numbering.bind ρ.vs} y := by
  induction vs generalizing x ρ with
  | nil => cases run; exact h
  | cons p vs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact ih (h.bindV b) run

theorem Follows.caps (h : Follows P prior ρ x) {cs : CapPorts}
    (run : cs.foldlM (fun u (i,t) => u.bindC i t) x = some y) :
    Follows P prior {ρ with cs := (cs.map Prod.fst).foldl Numbering.bind ρ.cs} y := by
  induction cs generalizing x ρ with
  | nil => cases run; exact h
  | cons p cs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact ih (h.bindC b) run

theorem Follows.bindVs (h : Follows P prior ρ x) {ids ts} (run : x.bindVs ids ts = some y) :
    Follows P prior {ρ with vs := ids.foldl Numbering.bind ρ.vs} y := by
  have len := (Ctx.bindVs_inv run).1
  obtain ⟨_,_,run⟩ := option_bind_some run
  have a := h.values run
  rw [List.map_fst_zip (Nat.le_of_eq len)] at a
  exact a

theorem Follows.bindCs (h : Follows P prior ρ x) {ids ts} (run : x.bindCs ids ts = some y) :
    Follows P prior {ρ with cs := ids.foldl Numbering.bind ρ.cs} y := by
  obtain ⟨_,gd,run⟩ := option_bind_some run
  have len : ids.length = ts.length := by
    by_cases e : ids.length = ts.length
    · exact e
    unfold guard at gd
    split at gd
    · exact Nat.eq_of_beq_eq_true (by assumption)
    · cases gd
  have a := h.caps run
  rw [List.map_fst_zip (Nat.le_of_eq len)] at a
  exact a

theorem Follows.consume (h : Follows P prior ρ x) {ids ts} (run : x.consume ids ts = some y) : Follows P prior ρ y := by
  obtain ⟨_,_,rest⟩ := option_bind_some run
  clear run
  generalize ids.zip ts = cs at rest
  induction cs generalizing x with
  | nil => cases rest; exact h
  | cons a cs ih =>
    rw [List.foldlM_cons] at rest
    obtain ⟨_,b,more⟩ := option_bind_some rest
    exact ih (h.useC b) more

theorem range (s : Numbering) (n : Nat) (ok : s.unchanged = true) :
    let a := (List.range' s.next n).foldl Numbering.bind s
    a.next = s.next + n ∧ a.unchanged = true := by
  induction n generalizing s with
  | zero => exact ⟨rfl,ok⟩
  | succ n ih =>
    rw [List.range'_succ,List.foldl_cons]
    have b := ih (s.bind s.next) ((Bool.and_eq_true ..).mpr ⟨ok,Nat.beq_eq.mpr rfl⟩)
    exact ⟨b.1.trans (Nat.succ_add _ _),b.2⟩

theorem Follows.fresh (h : Follows P prior ρ x) {q} (run : x.fresh q = some y) :
    Follows P prior {ρ with ps := q.packs.foldl Numbering.bind ρ.ps} y := by
  obtain ⟨eq,_,out⟩ := Ctx.fresh_inv run
  have a := range ρ.ps q.packs.length h.p
  dsimp only at a
  rw [h.ps,← eq] at a
  rw [out]
  exact ⟨h.vs,h.cs,a.1,h.v,h.c,a.2,h.calls,h.control⟩

variable {env : Env}

theorem Follows.divide (h : Follows P prior ρ x) {ticket i a b u v}
    (run : Verify.divide env x ticket i a b u v = some y) :
    Follows P prior {ρ with cs := (ρ.cs.bind a).bind b} y := by
  obtain ⟨⟨_,_⟩,take,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,_,run⟩ := option_bind_some run
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,lo,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact ((h.take take).bindC lo).bindC run

theorem Follows.appendMem (h : Follows P prior ρ x) {ticket i j k}
    (run : Verify.appendMem env x ticket i j k = some y) :
    Follows P prior {ρ with cs := ρ.cs.bind k} y := by
  obtain ⟨⟨_,_⟩,a,run⟩ := option_bind_some run
  obtain ⟨⟨_,_⟩,b,run⟩ := option_bind_some run
  iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
  exact ((h.take a).take b).bindC run

theorem Follows.splitFields (h : Follows P prior ρ x) {src one fs ds tag}
    (run : Verify.splitFields env x src one fs ds tag = some y) :
    Follows P prior {ρ with cs := (tag.toList.map (·.2.2) ++ fs ++ ds).foldl Numbering.bind ρ.cs} y := by
  obtain ⟨_,take,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  exact (h.take take).bindCs run

theorem Follows.joinFields (h : Follows P prior ρ x) {t c m fs ds one dst ps tag}
    (run : Verify.joinFields env x t c m fs ds one dst ps tag = some y) :
    Follows P prior {ρ with cs := ρ.cs.bind dst} y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,con,run⟩ := option_bind_some run
  exact (h.consume con).bindC run

theorem Follows.phase (h : Follows P prior ρ x) {promote ptr one i target j}
    (run : Verify.phase env x promote ptr one i target j = some y) :
    Follows P prior {ρ with cs := ρ.cs.bind j} y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  split at run
  all_goals
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,use,run⟩ := option_bind_some run
    exact (h.useC use).bindC run

theorem Follows.castMem (h : Follows P prior ρ x) {t dst ptr i j proofs}
    (run : Verify.castMem env x t dst ptr i j proofs = some y) :
    Follows P prior {ρ with vs := ρ.vs.bind dst, cs := ρ.cs.bind j} y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨_,take,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run
  all_goals
    try obtain ⟨_,_,run⟩ := option_bind_some run
    split at run
    · iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,v,run⟩ := option_bind_some run
      exact ((h.take take).bindV v).bindC run
    · obtain ⟨_,v,run⟩ := option_bind_some run
      exact ((h.take take).bindV v).bindC run

theorem Follows.ghost (h : Follows P prior ρ x) {op} (run : Verify.ghost env x op = some y) :
    Follows P prior (ρ.bind (.ghost op)) y := by
  cases op <;> rw [Verify.ghost.eq_def] at run
  case castPosVal =>
    iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  case castPosCap =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.take tk).bindC run
  case alignWeaken | alignStep =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    try
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  case memSplit | reclaimSplit => exact h.divide run
  case joinMem | joinReclaim => exact h.appendMem run
  case dupImm =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.take tk).bindCs run
  case splitCap =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    iterate 4 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.take tk).bindCs run
  case joinCap =>
    obtain ⟨⟨_,_⟩,a,run⟩ := option_bind_some run
    obtain ⟨⟨_,_⟩,b,run⟩ := option_bind_some run
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    exact ((h.take a).take b).bindC run
  case dropImm =>
    obtain ⟨⟨_,_⟩,tk,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.take tk
  case splitFields | splitUninitVariant => exact h.splitFields run
  case joinFields | joinVariant => exact h.joinFields run
  case dropTag | padUninit | uninitPad | dropMem | emptyMem | poolDestroy | redeem =>
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.take tk).bindC run
  case reclaimUninit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.take tk).bindC run
  case castMem => exact h.castMem run
  case uncastMem d r caps =>
    cases caps with
    | some pair =>
      cases pair
      exact h.castMem run
    | none =>
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      exact h.bindV run
  case brandNew r d =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    have d0 : Follows P prior ρ {x with names := x.names.addNom .brand r} := h.move rfl rfl rfl (fun {_} m => m)
    exact d0.bindC run
  case dropBrand =>
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    cases run
    exact h.take tk
  case poolNew =>
    obtain ⟨_,fr,run⟩ := option_bind_some run
    exact (h.fresh fr).bindC run
  case staticCap => exact h.bindC run
  case deposit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,tk,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run
    all_goals
      try split at run <;> try contradiction
      obtain ⟨_,_,run⟩ := option_bind_some run
      obtain ⟨_,v,run⟩ := option_bind_some run
      exact ((h.take tk).bindV v).bindC run
  case promoteAtomic | demoteAtomic => exact h.phase run

theorem Follows.optV (h : Follows P prior ρ x) {d : Option Nat} {t}
    (run : d.toList.foldlM (fun u i => u.bindV i t) x = some y) :
    Follows P prior {ρ with vs := d.toList.foldl Numbering.bind ρ.vs} y := by
  cases d with
  | none => cases run; exact h
  | some d =>
    rw [Option.toList_some,List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    cases run
    exact h.bindV b

theorem Follows.slots (h : Follows P prior ρ x) {ds : List (Nat × Nat)} {f : Nat → V}
    (run : ds.foldlM (fun u (d,i) => u.bindV d (f i)) x = some y) :
    Follows P prior {ρ with vs := (ds.map Prod.fst).foldl Numbering.bind ρ.vs} y := by
  induction ds generalizing x ρ with
  | nil => cases run; exact h
  | cons a ds ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact ih (h.bindV b) run

theorem fold_append (as bs : List Nat) (s : Numbering) :
    (as ++ bs).foldl Numbering.bind s = bs.foldl Numbering.bind (as.foldl Numbering.bind s) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (s.bind a)

theorem Follows.packOut (h : Follows P prior ρ x) {pd k ps pv tag slots tok dep owner}
    (run : Verify.packOut x pd k ps pv tag slots tok dep owner = some y) :
    Follows P prior (ρ.bind ⟨[],tag.toList ++ slots,tok.toList,[pv]⟩) y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,tg,run⟩ := option_bind_some run
  obtain ⟨_,ds,run⟩ := option_bind_some run
  have b := ((h.fresh fr).optV tg).slots (f := fun i => .packSlot k ps pv i dep owner) ds
  have idx (xs : List Nat) (n) : (xs.zipIdx n).map Prod.fst = xs := by
    induction xs generalizing n with
    | nil => rfl
    | cons a xs ih => rw [List.zipIdx_cons,List.map_cons,ih]
  rw [idx] at b
  unfold Renaming.bind
  dsimp only
  rw [fold_append]
  cases tok with
  | none => cases run; exact b
  | some d =>
    rw [Option.toList_some,List.foldlM_cons] at run
    obtain ⟨_,c,run⟩ := option_bind_some run
    cases run
    exact b.bindC c

theorem Follows.packIn (h : Follows P prior ρ x) {pd k ps pv tag slots tok ds owner}
    (run : Verify.packIn x pd k ps pv tag slots tok = some (ds,owner,y)) : Follows P prior ρ y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  have later (o : PackOwner PoolRef)
      (step : (do
        guard (tag.all (fun r => x.isV r (.packTag k ps pv o)))
        SoundnessMemPack.Opening.slotDeps x k ps pv slots o >>= SoundnessMemPack.Opening.afterSlots x pd k ps pv tok o)
          = some (ds,owner,y)) : Follows P prior ρ y := by
    obtain ⟨_,_,step⟩ := option_bind_some step
    obtain ⟨_,_,last⟩ := option_bind_some step
    cases o with
    | own =>
      obtain ⟨_,_,use⟩ := option_bind_some last
      obtain ⟨_,bind,eq⟩ := option_bind_some use; cases eq
      cases tok with
      | none => cases bind; exact h
      | some d =>
        rw [Option.toList_some,List.foldlM_cons] at bind
        obtain ⟨_,u,out⟩ := option_bind_some bind
        cases out
        exact h.useC u
    | ro =>
      obtain ⟨_,_,last⟩ := option_bind_some last
      cases tok <;> try contradiction
      obtain ⟨_,_,eq⟩ := option_bind_some last; cases eq; exact h
  cases tag with
  | some d =>
    dsimp only at run
    cases get : x.val d <;> rw [get] at run <;> try cases run
    rename_i v
    cases v <;> try cases run
    rename_i _ _ _ o
    cases o with
    | own => exact later .own run
    | ro r => cases tok <;> exact later (.ro r) run
  | none =>
    cases slots with
    | nil =>
      cases tok with
      | none => cases run
      | some d =>
        dsimp only at run
        cases get : x.cap d <;> rw [get] at run <;> try cases run
        rename_i c
        cases c <;> try cases run
        exact later .own run
    | cons d ds =>
      dsimp only at run
      cases get : x.val d <;> rw [get] at run <;> try cases run
      rename_i v
      cases v <;> try cases run
      rename_i _ _ _ _ _ o
      cases o with
      | own => exact later .own run
      | ro r => cases tok <;> exact later (.ro r) run

theorem Follows.access (h : Follows P prior ρ x) {r o c ts f out write t d po}
    (run : Verify.access env x r o c ts f out write = some (t,d,po,y)) :
    Follows P prior {ρ with cs := out.toList.foldl Numbering.bind ρ.cs} y := by
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  · obtain ⟨_,u,run⟩ := option_bind_some run
    obtain ⟨_,b,run⟩ := option_bind_some run
    cases run
    exact (h.useC u).bindC b
  · obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h
  · split at run
    · obtain ⟨_,_,run⟩ := option_bind_some run
      cases run; exact h
    split at run <;> obtain ⟨_,_,run⟩ := option_bind_some run <;> cases run <;> exact h

theorem Follows.dataIn (h : Follows P prior ρ x) {t vs tok}
    (run : Verify.dataIn env x t vs tok = some y) : Follows P prior ρ y := by
  unfold Verify.dataIn at run
  split at run <;> try contradiction
  · obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact h
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨⟨_,_,_⟩,pk,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact h.packIn pk

theorem Follows.dataOut (h : Follows P prior ρ x) {t ds pk dep owner}
    (run : Verify.dataOut env x t ds pk dep owner = some y) :
    Follows P prior (ρ.bind ⟨[],ds,(pk.bind Prod.snd).toList,(pk.map Prod.fst).toList⟩) y := by
  unfold Verify.dataOut at run
  split at run <;> try contradiction
  · exact h.bindVs run
  · obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.packOut run

theorem Follows.atomOut (h : Follows P prior ρ x) {t ds pk dep}
    (run : Verify.atomOut env x t ds pk dep = some y) :
    Follows P prior (ρ.bind ⟨[],ds,[],pk.toList⟩) y := by
  unfold Verify.atomOut at run
  split at run
  · obtain ⟨_,gd,run⟩ := option_bind_some run
    cases pk with
    | none => exact h.bindVs run
    | some => cases gd
  cases pk <;> exact h.dataOut run

theorem Follows.effects (h : Follows P prior ρ x) {op} (run : Verify.effects env x op = some y) :
    Follows P prior (ρ.bind (.effect op)) y := by
  cases op <;> rw [Verify.effects.eq_def] at run
  case ioEmit | mmioStore | cpuRelax =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact h
  case mmioLoad =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  case atomicStore | atomicWaitEq =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    cases run; exact h
  case atomicLoad =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.atomOut run
  case atomicRmw =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.optV run
  case atomicCas =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,a,run⟩ := option_bind_some run
    simp only [Ports.effect,Renaming.bind,fold_append]
    exact (h.atomOut a).bindV run
  case fence =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindVs run

theorem Follows.openPack (h : Follows P prior ρ x) {k ps pv q slots tok vs zs cs}
    (run : Verify.memory env x (.openPack k ps pv q slots tok vs zs cs) = some y) :
    Follows P prior (ρ.bind ⟨[],vs ++ zs,cs,q.packs⟩) y := by
  rw [Verify.memory] at run
  obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨⟨_,o,_⟩,pk,run⟩ := option_bind_some run
  simp only [Renaming.bind,fold_append]
  cases o <;> dsimp only at run
  case own =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,v,run⟩ := option_bind_some run
    obtain ⟨_,z,run⟩ := option_bind_some run
    exact ((((h.packIn pk).fresh fr).bindVs v).bindVs z).bindCs run
  case ro =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,v,run⟩ := option_bind_some run
    obtain ⟨_,z,run⟩ := option_bind_some run
    exact ((((h.packIn pk).fresh fr).bindVs v).bindVs z).bindCs run

theorem Follows.closure (h : Follows P prior ρ x) {d sid idx ptr one cap xs}
    (run : Verify.closure env x d sid idx ptr one cap xs = some y) :
    Follows P prior {ρ with vs := ρ.vs.bind d} y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  iterate 2
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
  iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
  dsimp only at run
  split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := option_bind_some run
  exact h.bindV run

theorem Follows.memory (h : Follows P prior ρ x) {op} (run : Verify.memory env x op = some y) :
    Follows P prior (ρ.bind (.memory op)) y := by
  cases op
  case openPack => exact h.openPack run
  all_goals rw [Verify.memory.eq_def] at run
  case load | take =>
    obtain ⟨⟨_,_,_,_⟩,a,run⟩ := option_bind_some run
    exact (h.access a).dataOut run
  case store | put =>
    obtain ⟨⟨_,_,_,_⟩,a,run⟩ := option_bind_some run
    exact (h.access a).dataIn run
  case putTag =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,u,run⟩ := option_bind_some run
    exact (h.useC u).bindC run
  case mkPack =>
    iterate 5 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,u,run⟩ := option_bind_some run
    exact (h.consume u).packOut run
  case splitCut | splitIdxPos =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,f,run⟩ := option_bind_some run
    dsimp only at run
    split at run
    · exact Follows.bindVs (by exact (h.fresh f).move rfl rfl rfl (fun {_} m => m)) run
    · exact (h.fresh f).bindVs run
  case lenJoin | ptrJoin =>
    iterate 2
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  case lenBytes =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  case oneLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    exact h.bindV run
  case zeroLen =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> first | exact h.bindV run | contradiction
  case ptrSplit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindVs run
  case ptrField =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindVs run
  case pushStack =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,t,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,a,run⟩ := option_bind_some run
    obtain ⟨_,_,a⟩ := option_bind_some a
    obtain ⟨_,f,a⟩ := option_bind_some a
    have stack := ((h.take t).fresh f).bindVs a
    exact Follows.bindCs (by exact stack.move rfl rfl rfl (fun {_} m => m)) run
  case popStack =>
    obtain ⟨_,t,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,a,run⟩ := option_bind_some run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact (((h.take t).useC a).useC b).bindC run
  case freeCell =>
    obtain ⟨_,t,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.take t).useC run
  case staticPtr =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,f,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact (h.fresh f).bindVs run
  case mkFnPtr =>
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  case mkClosure => exact h.closure run

def bindArm (ρ : Renaming) (a : Arm) : Renaming :=
  if a.shared then ρ else ρ.bind (.params a.vs a.cs a.q)

private theorem checked {b : Bool} {u} (h : (guard (b = true) : Option Unit) = some u) :
    b = true := by
  cases b
  · cases h
  · rfl

theorem blanks {α} {xs : List (Nat × α)} {a b : Array (Option α)}
    (run : xs.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) a = some b)
    {s : Numbering} (eq : s.next = a.size) (ok : s.unchanged = true) :
    let n := (xs.map Prod.fst).foldl Numbering.bind s
    n.next = b.size ∧ n.unchanged = true := by
  induction xs generalizing s a with
  | nil => cases run; exact ⟨eq,ok⟩
  | cons p xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,u,v⟩ := option_bind_some run
    obtain ⟨_,gd,u⟩ := option_bind_some u
    cases u
    refine ih v (s := s.bind p.1) ?_ ?_
    · rw [Array.size_push]; exact congrArg Nat.succ eq
    exact (Bool.and_eq_true ..).mpr ⟨ok,Nat.beq_eq.mpr
      ((Nat.eq_of_beq_eq_true (checked gd)).symm.trans eq.symm)⟩

theorem Follows.reserve (h : Follows P prior ρ x) {a} (run : Verify.reserve x a = some y) :
    Follows P prior (bindArm ρ a) y := by
  unfold Verify.reserve at run
  unfold bindArm
  split at run
  · rename_i eq; rw [ite_eq_left eq]; cases run; exact h
  rename_i ne
  rw [ite_eq_right ne]
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨_,v,run⟩ := option_bind_some run
  obtain ⟨_,c,run⟩ := option_bind_some run
  cases run
  have vs := blanks v h.vs h.v
  have cs := blanks c h.cs h.c
  have ps := range ρ.ps a.q.packs.length h.p
  dsimp only at ps
  rw [h.ps,← of_decide_eq_true (checked gd)] at ps
  exact ⟨vs.1,cs.1,ps.1,vs.2,cs.2,ps.2,h.calls,h.control⟩

theorem Follows.reserveAll (h : Follows P prior ρ x) {ls : List Arm}
    (run : ls.foldlM Verify.reserve x = some y) : Follows P prior (ls.foldl bindArm ρ) y := by
  induction ls generalizing x ρ with
  | nil => cases run; exact h
  | cons a ls ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact ih (h.reserve b) run

theorem Follows.activate (h : Follows P prior ρ x) {a} (run : Verify.activate x a = some y) : Follows P prior ρ y := by
  obtain ⟨_,_,start⟩ := option_bind_some run
  clear run
  obtain ⟨z,m,run⟩ := option_bind_some start
  clear start
  have take (xs : List Nat) {u : Ctx} (ok : Follows P prior ρ u)
      (run : xs.foldlM (fun r i => do return (← r.take i).2) u = some z) : Follows P prior ρ z := by
    induction xs generalizing u with
    | nil => cases run; exact ok
    | cons i xs ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨_,b,run⟩ := option_bind_some run
      obtain ⟨⟨_,_⟩,t,b⟩ := option_bind_some b
      cases b
      exact ih (ok.take t) run
  have hz := take _ (by exact h.move rfl rfl rfl (fun {_} m => m)) m
  cases run
  clear m take
  generalize a.vs = vs
  generalize a.cs = cs
  induction vs generalizing z with
  | cons p vs ih =>
    rw [List.foldl_cons]
    apply ih
    exact hz.move (Array.size_setIfInBounds ..) rfl rfl (fun {_} m => m)
  | nil =>
    rw [List.foldl_nil]
    induction cs generalizing z with
    | nil => exact hz
    | cons p cs ih =>
      rw [List.foldl_cons]
      apply ih
      exact hz.move rfl (Array.size_setIfInBounds ..) rfl (fun {_} m => m)

theorem Follows.unwind (h : Fits prior ρ x) (s prev) : Fits prior ρ (x.unwind s prev) := by
  have sizes (es : List Edit) (a : Ctx.Arrays) :
      (es.foldl Ctx.restore a).1.size = a.1.size ∧ (es.foldl Ctx.restore a).2.size = a.2.size := by
    induction es generalizing a with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih =>
      rw [List.foldl_cons,(ih _).1,(ih _).2]
      cases e <;> simp only [Ctx.restore,Array.size_setIfInBounds,and_self]
  exact h.move (sizes x.undo x.arrays).1 (sizes x.undo x.arrays).2 rfl (fun {_} m => m)

def concat {α : Type} (xs : List α) (get : α → Passes.Ports) : Passes.Ports :=
  ⟨[],xs.flatMap (fun x => (get x).vals),xs.flatMap (fun x => (get x).caps),
      xs.flatMap (fun x => (get x).packs)⟩

theorem bindMany {α : Type} {xs : List α} {f : α → Option Arm} {ls}
    (get : α → Passes.Ports) (run : xs.mapM f = some ls)
    (step : ∀ a b, f a = some b → ∀ r, bindArm r b = r.bind (get a)) (r : Renaming) :
    ls.foldl bindArm r = r.bind (concat xs get) := by
  induction xs generalizing r ls with
  | nil => cases run; rfl
  | cons a xs ih =>
    rw [Verify.mapM_cons] at run
    obtain ⟨_,u,more⟩ := option_bind_some run
    obtain ⟨_,v,out⟩ := option_bind_some more
    cases out
    rw [List.foldl_cons,step _ _ u,ih v]
    simp only [concat,List.flatMap_cons,Renaming.bind,fold_append]

theorem armOf_bind {vs ts cs us q a} (run : armOf vs ts cs us q = some a) (ρ : Renaming) :
    bindArm ρ a = ρ.bind ⟨[],vs,cs,q.packs⟩ := by
  obtain ⟨_,gd,out⟩ := option_bind_some run
  obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp (checked gd)
  cases out
  change ρ.bind (.params (vs.zip ts) (cs.zip us) q) = _
  rw [Passes.Ports.params,List.map_fst_zip (Nat.le_of_eq (Nat.eq_of_beq_eq_true u)),
      List.map_fst_zip (Nat.le_of_eq (Nat.eq_of_beq_eq_true v))]

theorem Follows.openArms (h : Follows P prior ρ x) {k ps pv tag slots tok specs ls z}
    (run : Verify.openArms env x k ps pv tag slots tok specs = some (z,ls))
    (rs : ls.foldlM Verify.reserve z = some y) :
    Follows P prior (ρ.bind (.openPorts (tag.toList ++ slots) specs)) y := by
  obtain ⟨pd,_,run⟩ := option_bind_some run
  obtain ⟨_,gd,run⟩ := option_bind_some run
  obtain ⟨⟨_,o,_⟩,pk,run⟩ := option_bind_some run
  obtain ⟨_,arms,out⟩ := option_bind_some run
  cases out
  have b := (h.packIn pk).reserveAll rs
  let get := fun (s : OpenPackArmSpec) =>
    Passes.Ports.mk [] (s.valDsts ++ s.zeroWitDsts) s.capDsts s.binders.packs
  have eq := bindMany (fun a => get a.2) arms
  have len := Nat.eq_of_beq_eq_true ((Bool.and_eq_true ..).mp (checked gd)).2
  have ids := List.map_snd_zip (l₁ := pd.arms) (l₂ := specs) (Nat.le_of_eq len.symm)
  rw [eq] at b
  · have same (xs : List (PackArm × OpenPackArmSpec)) :
        concat xs (fun a => get a.2) = concat (xs.map Prod.snd) get := by
      simp only [concat,List.flatMap_map]
    rw [same,ids] at b
    exact b
  rintro ⟨a,s⟩ d hit r
  cases o <;> dsimp only at hit
  case own =>
    iterate 3 obtain ⟨_,_,hit⟩ := option_bind_some hit
    exact armOf_bind hit r
  case ro =>
    iterate 2 obtain ⟨_,_,hit⟩ := option_bind_some hit
    exact armOf_bind hit r

theorem pairs {α : Type} {ds : List (VReg × VReg)} {fs : List α} {out}
    {f : (VReg × VReg) × α → Option ValPorts}
    (len : ds.length = fs.length) (run : (ds.zip fs).mapM f = some out)
    (step : ∀ i j a b, f ((i,j),a) = some b → b.map Prod.fst = [i,j]) :
    out.flatten.map Prod.fst = ds.flatMap fun p => [p.1,p.2] := by
  induction ds generalizing fs out with
  | nil => cases run; rfl
  | cons p ds ih =>
    cases fs with
    | nil => cases len
    | cons a fs =>
      cases p
      rw [List.zip_cons_cons,Verify.mapM_cons] at run
      obtain ⟨_,u,more⟩ := option_bind_some run
      obtain ⟨_,v,out⟩ := option_bind_some more
      cases out
      rw [List.flatten_cons,List.map_append,step _ _ _ _ u,ih (Nat.succ.inj len) v]
      rfl

theorem noNames {α : Type} (xs : List α) : (xs.flatMap fun _ => ([] : List Nat)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,ih]; rfl

theorem Follows.matchArms (h : Follows P prior ρ x) {t r one c specs ls z}
    (run : Verify.matchArms env x t r one c specs = some (z,ls))
    (rs : ls.foldlM Verify.reserve z = some y) :
    Follows P prior (ρ.bind (.matchPorts r one specs)) y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  obtain ⟨cl,_,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  split at run <;> try contradiction
  · obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,u,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,arms,out⟩ := option_bind_some run
    cases out
    have b := (h.useC u).reserveAll rs
    let get := fun (s : MatchArmSpec) =>
      Passes.Ports.mk [] [] (s.outTag :: (s.outFields ++ s.outPads)) []
    have idx (xs : List MatchArmSpec) (n) : (xs.zipIdx n).map Prod.fst = xs := by
      induction xs generalizing n with
      | nil => rfl
      | cons a xs ih => rw [List.zipIdx_cons,List.map_cons,ih]
    have same (xs : List (MatchArmSpec × Nat)) :
        concat xs (fun a => get a.1) = concat (xs.map Prod.fst) get := by
      simp only [concat,List.flatMap_map]
    rw [bindMany (fun a => get a.1) arms,same,idx] at b
    · simp only [concat,get,noNames] at b
      exact b
    rintro ⟨s,i⟩ a hit g
    obtain ⟨_,_,hit⟩ := option_bind_some hit
    exact armOf_bind hit g
  · obtain ⟨_,gd,run⟩ := option_bind_some run
    obtain ⟨_,arms,out⟩ := option_bind_some run
    cases out
    have b := h.reserveAll rs
    let get := fun (ds : List (VReg × VReg)) =>
      Passes.Ports.mk [] (ds.flatMap fun p => [p.1,p.2]) [] []
    have len := Nat.eq_of_beq_eq_true ((Bool.and_eq_true ..).mp (checked gd)).2
    have ids := List.map_fst_zip (Nat.le_of_eq len)
    have same (xs : List (List (VReg × VReg) × ArmLayout)) :
        concat xs (fun a => get a.1) = concat (xs.map Prod.fst) get := by
      simp only [concat,List.flatMap_map]
    rw [bindMany (fun a => get a.1) arms,same,ids] at b
    · simp only [concat,get,noNames] at b
      exact b
    rintro ⟨ds,a⟩ port hit g
    obtain ⟨_,gd,hit⟩ := option_bind_some hit
    obtain ⟨vs,fields,out⟩ := option_bind_some hit
    cases out
    change g.bind (.params vs.flatten [] {}) = _
    rw [Passes.Ports.params,pairs (Nat.eq_of_beq_eq_true (checked gd)) fields]
    · rfl
    intro i j f b hit
    obtain ⟨⟨_,_⟩,_,eq⟩ := option_bind_some hit
    cases eq
    rfl

theorem Follows.narrow (h : Follows P prior ρ x) {n cond z ls}
    (run : Verify.narrow env x n cond = some (z,ls))
    (rs : ls.foldlM Verify.reserve z = some y) :
    Follows P prior (ρ.bind (.narrow cond)) y := by
  cases cond <;> rw [Verify.narrow] at run
  case brHasFeat => cases run; exact h.reserveAll rs
  case brSwitch =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    have same (k) : (List.replicate k ({} : Arm)).foldl bindArm ρ = ρ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ,List.foldl_cons]; exact ih
    have b := h.reserveAll rs
    rw [same] at b
    exact b
  case brNz =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> first | contradiction | (cases run; exact h.reserveAll rs) | (obtain ⟨_,_,eq⟩ := option_bind_some run; cases eq; exact h.reserveAll rs)
  case brLt | brLe | brTakeBytes | brAligned | brDivLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.reserveAll rs
  case brUnconsLen =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    cases run
    exact h.reserveAll rs
  case brLtIdx =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,fr,run⟩ := option_bind_some run
    obtain ⟨_,bind,run⟩ := option_bind_some run
    cases run
    have b := h.fresh fr
    split at bind
    · have a := Follows.bindVs (ρ := ρ) (by exact b.move rfl rfl rfl (fun {_} m => m)) bind
      exact a.reserveAll rs
    · exact (b.bindVs bind).reserveAll rs
  case brAdj =>
    iterate 2
      obtain ⟨_,_,run⟩ := option_bind_some run
      split at run <;> try contradiction
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.reserveAll rs
  case brPoolCastPod =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.reserveAll rs
  case brAllocCell =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.reserveAll rs
  case brMatch => exact h.matchArms run rs
  case brOpenPack => exact h.openArms run rs
  case brSpawn =>
    obtain ⟨_,ok,run⟩ := option_bind_some run
    cases run
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    obtain ⟨_,_,ok⟩ := option_bind_some ok
    iterate 2 obtain ⟨_,_,ok⟩ := option_bind_some ok
    cases ok
    exact Follows.reserveAll (ρ := ρ) (by exact h.move rfl rfl rfl (fun {_} m => .tail _ m)) rs

theorem Follows.bindPorts (h : Follows P prior ρ x) {vs cs q tc tp}
    (run : Verify.bindPorts env x vs cs q tc tp = some y) :
    Follows P prior (ρ.bind (.params vs cs q)) y := by
  obtain ⟨_,f,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,v,run⟩ := option_bind_some run
  have a := Follows.values (ρ := {ρ with ps := q.packs.foldl Numbering.bind ρ.ps})
    (by exact (h.fresh f).move rfl rfl rfl (fun {_} m => m)) v
  exact a.caps run

theorem Follows.transfer (h : Follows P prior ρ x) {t vs cs w}
    (run : Verify.transfer x t vs cs w = some y) : Follows P prior ρ y := by
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  exact h.consume run

theorem Follows.complete (h : Follows P prior ρ x) {t vs cs w}
    (run : Verify.complete x t vs cs w = some y) : Follows P prior ρ y := by
  obtain ⟨_,a,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact h.transfer a

theorem Follows.inputs (h : Follows P prior ρ x) {sig vs cs σ}
    (run : Verify.inputs x sig vs cs σ = some y) : Follows P prior ρ y := by
  iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
  exact h.consume run

theorem Follows.outputs (h : Follows P prior ρ x) {sig vs cs σ q}
    (run : Verify.outputs x sig vs cs σ q = some y) :
    Follows P prior (ρ.bind ⟨[],vs,cs,q.packs⟩) y := by
  obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,fr,run⟩ := option_bind_some run
  obtain ⟨_,v,run⟩ := option_bind_some run
  obtain ⟨_,_,run⟩ := option_bind_some run
  have a := Follows.bindVs (ρ := {ρ with ps := q.packs.foldl Numbering.bind ρ.ps})
    (by exact (h.fresh fr).move rfl rfl rfl (fun {_} m => m)) v
  exact a.bindCs run

theorem Follows.tail (h : Follows P prior ρ x) {f k vs cs σ w}
    (run : Verify.tail env f x k vs cs σ w = some y) : Follows P prior ρ y := by
  unfold Verify.tail at run
  split at run <;> try contradiction
  iterate 3 obtain ⟨_,_,run⟩ := option_bind_some run
  obtain ⟨_,u,run⟩ := option_bind_some run
  iterate 8 obtain ⟨_,_,run⟩ := option_bind_some run
  cases run
  exact (h.inputs u).move rfl rfl rfl (fun {_} m => List.mem_append.mpr (.inr m))

theorem Follows.step (h : Follows P prior ρ x) {i}
    (run : Verify.step env x i = some y) : Follows P prior (ρ.bind (.instr i)) y := by
  cases i with
  | pure =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.bindV run
  | ghost => exact h.ghost run
  | mem => exact h.memory run
  | effect => exact h.effects run

mutual
theorem Follows.scan {ρ : Renaming} {x y : Ctx} (h : Fits prior ρ x) {f} (e : Expr)
    (run : verifyExpr env f x e = some y) : Fits prior (ρ.scan e) y := by
  cases e <;> rw [verifyExpr] at run <;> rw [Renaming.scan.eq_def]
  case step i next =>
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact (h.step b).scan next run
  case call _ _ _ _ _ _ _ next =>
    obtain ⟨_,c,run⟩ := option_bind_some run
    obtain ⟨_,_,c⟩ := option_bind_some c
    obtain ⟨_,u,c⟩ := option_bind_some c
    exact (Follows.outputs (ρ := ρ) (by exact (h.inputs u).move rfl rfl rfl (fun {_} m => List.mem_append.mpr (.inr m))) c).scan next run
  case threadJoin _ _ _ _ _ next =>
    obtain ⟨_,t,run⟩ := option_bind_some run
    split at run <;> try contradiction
    iterate 2 obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,out,run⟩ := option_bind_some run
    exact ((h.take t).outputs out).scan next run
  case jp _ _ _ _ body cont =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    obtain ⟨_,b,run⟩ := option_bind_some run
    obtain ⟨_,sub,run⟩ := option_bind_some run
    have a := Follows.bindPorts (ρ := ρ) (by exact h.move rfl rfl rfl (fun {_} m => m)) b
    exact ((a.scan body sub).unwind _ _).scan cont run
  case loop _ _ _ _ _ _ body =>
    obtain ⟨_,u,run⟩ := option_bind_some run
    obtain ⟨_,b,run⟩ := option_bind_some run
    exact (Follows.bindPorts (ρ := ρ) (by exact (h.complete u).move rfl rfl rfl (fun {_} m => m)) b).scan body run
  case branch _ arms =>
    obtain ⟨⟨_,_⟩,n,run⟩ := option_bind_some run
    obtain ⟨_,rs,run⟩ := option_bind_some run
    exact (h.narrow n rs).scanArms arms run
  case jmp | contLoop =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.complete run
  case ret =>
    obtain ⟨_,u,run⟩ := option_bind_some run
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    exact h.transfer u
  case tailCall => exact h.tail run
  case trap | exit =>
    obtain ⟨_,_,run⟩ := option_bind_some run
    exact h.useC run

theorem Follows.scanArms {ρ : Renaming} {x y : Ctx} (h : Fits prior ρ x) {f ls} (es : List Expr)
    (run : verifyArms env f x es ls = some y) : Fits prior (ρ.scanArms es) y := by
  cases es <;> cases ls <;> rw [verifyArms] at run <;> try contradiction
  · cases run; exact h
  rename_i e es a ls
  obtain ⟨_,b,run⟩ := option_bind_some run
  obtain ⟨_,sub,run⟩ := option_bind_some run
  exact (((h.activate b).scan e sub).unwind _ _).scanArms es run
end

/-- Start a fresh scan at an arbitrary checkpoint to track its call edges. -/
theorem checkpoint (x : Ctx) : ∃ ρ, Fits x.calls ρ x := by
  let start := fun n => (List.range' Numbering.empty.next n).foldl Numbering.bind .empty
  have fit (n : Nat) : (start n).next = n ∧ (start n).unchanged = true := by
    have h := range Numbering.empty n rfl
    exact ⟨h.1.trans (Nat.zero_add _),h.2⟩
  exact ⟨⟨start x.vs.size,start x.cs.size,start x.nextPack⟩,
    (fit _).1,(fit _).1,(fit _).1,(fit _).2,(fit _).2,(fit _).2,(fun {_} m => m),trivial⟩

theorem calls {f e} (run : verifyExpr env f x e = some y) : x.calls ⊆ y.calls := by
  obtain ⟨_,h⟩ := checkpoint x
  exact (h.scan _ run).calls

theorem armCalls {f es ls} (run : verifyArms env f x es ls = some y) : x.calls ⊆ y.calls := by
  obtain ⟨_,h⟩ := checkpoint x
  exact (h.scanArms _ run).calls

theorem bind_count (s : Numbering) (xs : List Nat) :
    (xs.foldl Numbering.bind s).next = s.next + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    exact Nat.succ_add _ _

theorem initial {f : Func} {s : NomScope} (scope : f.quant.scope? = some s)
    (dense : s.noms.pack = List.range s.noms.pack.length)
    (params : Verify.bindPorts env {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
      f.paramVals f.paramCaps {} = some x)
    (top : x.bindC x.cs.size (.stackTop 0 0) = some y) :
    Fits [] (Renaming.bind {} ⟨[], f.paramVals.map Prod.fst,
      f.paramCaps.map Prod.fst ++ [f.paramCaps.length], f.quant.forallNoms.pack⟩) y := by
  have eq : f.quant.forallNoms.pack = s.noms.pack := by
    unfold FuncQuant.scope? at scope
    split at scope <;> cases scope
    rfl
  have ps := range Numbering.empty s.noms.pack.length rfl
  have rng : List.range' Numbering.empty.next s.noms.pack.length = f.quant.forallNoms.pack :=
    List.range_eq_range'.symm.trans (dense.symm.trans eq.symm)
  dsimp only at ps
  rw [rng,show Numbering.empty.next = 0 from rfl,Nat.zero_add] at ps
  have init : Fits [] {ps := f.quant.forallNoms.pack.foldl Numbering.bind .empty}
      {names := s.addNom .stack 0, nextPack := s.noms.pack.length} :=
    ⟨rfl,rfl,ps.1,rfl,rfl,ps.2,(fun {_} m => nomatch m),trivial⟩
  have a := init.bindPorts params
  have n := a.cs
  change ((f.paramCaps.map Prod.fst).foldl Numbering.bind .empty).next = x.cs.size at n
  rw [bind_count,List.length_map] at n
  have len : f.paramCaps.length = x.cs.size := (Nat.zero_add _).symm.trans n
  simp only [Renaming.bind,fold_append,len]
  exact a.bindC top

end Dense

/-- A successful check allocates exactly the names enumerated by the scan.
This also covers the implicit activation capability and the universal packs. -/
theorem renumberFunc_sound {env : Verify.Env} {f : Func} {g}
    (h : Verify.checkFunc env f = some g) : renumberFunc f = f := by
  obtain ⟨_,_,h⟩ := option_bind_some h
  obtain ⟨s,scope,h⟩ := option_bind_some h
  obtain ⟨_,dense,h⟩ := option_bind_some h
  obtain ⟨_,params,h⟩ := option_bind_some h
  obtain ⟨_,top,h⟩ := option_bind_some h
  obtain ⟨y,body,h⟩ := option_bind_some h
  obtain ⟨_,counts,_⟩ := option_bind_some h
  have fits : Dense.Fits [] (Renaming.ofFunc f) y :=
    (Dense.initial (f := f) scope (of_decide_eq_true (Dense.checked dense)) params top).scan _ body
  obtain ⟨a,p⟩ := (Bool.and_eq_true ..).mp (Dense.checked counts)
  obtain ⟨v,c⟩ := (Bool.and_eq_true ..).mp a
  unfold renumberFunc
  dsimp only
  rw [fits.v,fits.c,fits.p,ite_eq_left (show (true && true && true) = true from rfl),fits.vs,fits.cs,fits.ps,
      Nat.eq_of_beq_eq_true v,Nat.eq_of_beq_eq_true c,Nat.eq_of_beq_eq_true p]

theorem renumberProg_eq {p : Prog} (h : verifyProg p = .ok ()) : renumberProg p = p := by
  obtain ⟨env,g,_,_,_,_,checks⟩ := checked_program h
  have same (fs : List Func) {graph} (ok : fs.mapM (Verify.checkFunc env) = some graph) :
      fs.map renumberFunc = fs := by
    induction fs generalizing graph with
    | nil => rfl
    | cons f fs ih =>
      rw [Verify.mapM_cons] at ok
      obtain ⟨_,u,more⟩ := option_bind_some ok
      obtain ⟨_,v,_⟩ := option_bind_some more
      rw [List.map_cons,renumberFunc_sound u,ih v]
  rw [renumberProg,same _ checks]

theorem renumberProg_verify {p : Prog} (h : verifyProg p = .ok ()) :
    verifyProg (renumberProg p) = .ok () := by
  rw [renumberProg_eq h,h]

theorem renumberProg_refines {p : Prog} (h : verifyProg p = .ok ())
    (ts : ProgTypes) (mmio : MmioOracle) (ext : ExternOracle) (limit : Nat)
    (s : ConcState) (cs : List SchedChoice) :
    runSteps (renumberProg p) ts mmio ext limit s cs = runSteps p ts mmio ext limit s cs := by
  rw [renumberProg_eq h]

end LambekSpec.Passes
