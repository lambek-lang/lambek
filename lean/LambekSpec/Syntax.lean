import LambekSpec.Base
import LambekSpec.PCM
import LambekSpec.SimdArith
import LambekSpec.Index

/-! LambekIR separates Cartesian value ports from linear capability ports.
Pool atoms vary between inline layouts, existential arms and function bodies. -/

namespace LambekSpec

inductive Owner (P : Type) where
  | cell (c : CellVar) | pool (r : P) (dep : Bool := false)
deriving DecidableEq, Repr

inductive SlotRep where
  | word (isNz : Bool) | ptr | optPtr
deriving DecidableEq, Repr

inductive DiscSpec where
  | unit | tag (off : Nat) (w : IntWidth) | nicheZero (off : Nat)
deriving DecidableEq, Repr

inductive PackDisc where
  | unit | tag | nicheNull (idx : Nat) | nicheZero (idx : Nat)
deriving DecidableEq, Repr

inductive ElemTy (P : Type) where
  | bits (rep : BitsRep) (align1 : Bool := false)
  | data (tid : TypeId) (pools : List P := [])
  | pack (pid : PackId) (pools : List P := []) (reps : List SlotRep)
deriving DecidableEq, Repr

structure FieldLayout where
  off : Nat
  ty : ElemTy DeclPool
deriving DecidableEq, Repr

structure ArmLayout where
  fields : List FieldLayout
  pads : List (Nat × Nat)
deriving DecidableEq, Repr

structure ContainerLayout where
  byteSize : Nat
  align : Nat
  disc : DiscSpec
  arms : List ArmLayout
  poolArity : Nat := 0
deriving DecidableEq, Repr

inductive AtomicTy (P : Type) where
  | scalar  (w : IntWidth)
  | pair128 (tid : TypeId)
  | ptr     (pid : PackId) (pools : List P)
deriving DecidableEq, Repr

inductive ValTy (P : Type) where
  | bits     (rep : BitsRep)
  | nz
  | fnPtr    (sid : SigId)
  | closure  (r : P) (sid : SigId) (envPoolIdx : Nat) (extraPools : List (P × Nat) := [])
  | mmioPtr  (w : IntWidth)
  | ptr      (ty : ElemTy P) (o : Owner P) (lo hi : PosExpr)
  | len      (stride : Nat) (lo hi : PosExpr)
  | idx      (stride : Nat) (lo hi : PosExpr)
  | cut      (stride : Nat) (lo hi : PosExpr)
  | isOne    (stride : Nat) (lo hi : PosExpr)
  | eqPos    (p1 p2 : PosExpr)
  | ltPos    (lo hi : PosExpr)
  | align    (c : CellVar) (p : PosExpr) (a : Nat)
  | packTag  (pid : PackId) (pools : List P := []) (pv : PackVar) (owner : PackOwner P := .own)
  | packSlot (pid : PackId) (pools : List P := []) (pv : PackVar) (idx : Nat) (dep : Bool := false)
      (owner : PackOwner P := .own)
  | threadId (hVar : HandleVar)
deriving DecidableEq, Repr

inductive CapTy (P : Type) where
  | mem          (ty : ElemTy P) (c : CellVar) (lo hi : PosExpr) (m : MemPerm)
  | pad          (c : CellVar) (lo hi : PosExpr) (m : MemPerm)
  | tagTok       (tid : TypeId) (armIdx : Nat) (c : CellVar) (lo hi : PosExpr)
      (discOff discLen : Nat) (m : MemPerm)
  | base         (c : CellVar) (lo hi : PosExpr)
  | poolCap      (r : P) (p : ReadPerm) (mode : PoolMode := .rw)
  | poolDead     (r : P)
  | reclaim      (r : P) (ty : ElemTy P) (c : CellVar) (lo hi : PosExpr) (m : MemPerm := .uninit)
  | brand        (r : BrandVar)
  | packCap      (pid : PackId) (pools : List P := []) (pv : PackVar)
  | stackTop     (depth : Nat) (s : StackVar)
  | stackFrame   (c : CellVar) (lo hi : PosExpr) (prevDepth paddedBytes align : Nat)
      (prev next : StackVar)
  | effect       (e : EffectKind)
  | feat         (f : IsaFeat)
  | opaque       (oid tag : Nat) (p : ShareExpr := .one) (send : Bool := false)
  | atomic       (ty : AtomicTy P) (c : CellVar) (lo hi : PosExpr) (p : ShareExpr)
  | threadHandle (hVar : HandleVar) (fn : FuncId) (subst : CallSubst)
deriving DecidableEq, Repr

structure PackArm where
  existsQuant : NomQuant := {}
  valTypes    : List (ValTy PackPool)
  zeroValWits : List (ValTy PackPool) := []
  hiddenCaps  : List (CapTy PackPool) := []
deriving DecidableEq, Repr

structure PackDecl where
  poolArity : Nat := 0
  disc : PackDisc
  slotCount : Nat
  arms : List PackArm
  -- Both claims are checked against the entire pack table.
  isSend : Bool := true
  isSync : Bool := true
deriving DecidableEq, Repr

abbrev Schema    := List (TypeId × ContainerLayout)
abbrev PackTable := List (PackId × PackDecl)

structure FuncSig where
  quant : FuncQuant := {}
  paramVals : List (ValTy PoolRef)
  paramCaps : List (CapTy PoolRef)
  retVals : List (ValTy PoolRef)
  retCaps : List (CapTy PoolRef)
deriving DecidableEq, Repr

abbrev SigTable := List (SigId × FuncSig)

structure StaticDecl where
  id : Nat
  align : Nat
  elemTy : ElemTy DeclPool
  bytes : List UInt8
  relocs : List StaticReloc := []
deriving DecidableEq, Repr

structure ExternDecl where
  id : Nat
  cc : CallConv := .sysv
  name : String := ""
  sig : FuncSig
  stackBytes : Nat := 0
deriving DecidableEq, Repr

/-! ## Instruction families -/

inductive PureOp where
  | const  (w : IntWidth) (val : UInt64)
  | toWord
  | unop   (op : UnOp)
  | alu    (op : AluOp)
  | divNz  (isRem isSigned : Bool)
  | ptrAddr | ptrEq
  | simd   (op : SimdOp) (featCaps : List CapVar := [])
  | select (w : IntWidth)
deriving DecidableEq, Repr

inductive GhostOp where
  | castPosVal (dst eqReg src : VReg) (sym : Bool)
  | castPosCap (eqReg : VReg) (sym : Bool) (inCap outCap : CapVar)
  | alignWeaken (dst src : VReg) (a : Nat)
  | alignStep   (dst alignReg lenReg : VReg)

  | memSplit  (inCap outLo outHi : CapVar) (lenLo lenHi : VReg)
  | joinMem   (capLo capHi outCap : CapVar)
  | splitCap  (inCap out1 out2 : CapVar) (s1 s2 : ShareExpr)
  | joinCap   (cap1 cap2 outCap : CapVar)
  | dupImm    (inCap out1 out2 : CapVar)
  | dropImm   (inCap : CapVar)

  | splitFields        (inCap : CapVar) (one : VReg) (outFields outPads : List CapVar)
  | joinFields         (tid : TypeId) (c : CellVar) (m : MemPerm) (inFields inPads : List CapVar)
      (one : VReg) (outCap : CapVar) (pools : List PoolRef := [])
  | splitUninitVariant (tid : TypeId) (armIdx : Nat) (inCap : CapVar) (one : VReg) (outTag : CapVar)
      (outFields outPads : List CapVar)
  | dropTag            (inTag outTag : CapVar)
  | joinVariant        (tid : TypeId) (armIdx : Nat) (c : CellVar) (m : MemPerm) (inTag : CapVar)
      (inFields inPads : List CapVar) (one : VReg) (outCap : CapVar) (pools : List PoolRef := [])
  | padUninit          (inCap outCap : CapVar)
  | uninitPad          (inCap outCap : CapVar) (m : MemPerm)

  | dropMem     (inCap outCap : CapVar)
  | emptyMem    (toShare : Bool) (inCap outCap : CapVar)
  | castMem     (targetTy : ElemTy PoolRef) (dstPtr ptr alignR lenR : VReg) (inCap outCap : CapVar)
  | uncastMem   (dstPtr ptr : VReg) (caps : Option (CapVar × CapVar))
  | brandNew    (r : BrandVar) (outCap : CapVar)
  | dropBrand   (cv : CapVar)

  | poolNew       (r : PoolVar) (outCap : CapVar) (mode : PoolMode := .rw)
  | staticCap     (outCap : CapVar)
  | deposit       (dstPtr : VReg) (poolCap : CapVar) (ptr : VReg) (memCap outReclaim : CapVar)
  | reclaimUninit (poolCap memCap outReclaim : CapVar)
  | joinReclaim   (capLo capHi outCap : CapVar)
  | reclaimSplit  (inCap outLo outHi : CapVar) (lenLo lenHi : VReg)
  | poolDestroy   (poolCap outDead : CapVar)
  | redeem        (deadCap reclaimCap outMem : CapVar)

  | promoteAtomic (ptr one : VReg) (src : CapVar) (tgtPool : Option CapVar) (dst : CapVar)
  | demoteAtomic  (ptr one : VReg) (src : CapVar) (tgtPool : Option CapVar) (dst : CapVar)
deriving DecidableEq, Repr

inductive MemOp where
  | load   (ptr one : VReg) (cap : CapVar) (tgtPools : List CapVar := [])
      (featCap : Option CapVar := none) (dsts : List VReg)
      (outPack : Option (PackVar × Option CapVar) := none)
  | store  (ptr one : VReg) (cap : CapVar) (tgtPools : List CapVar := [])
      (featCap : Option CapVar := none) (vals : List VReg)
  | put    (ptr one : VReg) (inCap outCap : CapVar) (tgtPools : List CapVar := [])
      (featCap : Option CapVar := none) (vals : List VReg) (inPackCap : Option CapVar := none)
  | take   (ptr one : VReg) (inCap outCap : CapVar) (tgtPools : List CapVar := [])
      (featCap : Option CapVar := none) (dsts : List VReg)
      (outPack : Option (PackVar × Option CapVar) := none)
  | putTag (tid : TypeId) (armIdx : Nat) (ptr one : VReg) (inTag outTag : CapVar)
  | mkPack   (pid : PackId) (pools : List PoolRef) (armIdx : Nat) (pv : PackVar) (wits : ExistsWits)
      (tagDst : Option VReg) (slotDsts : List VReg) (capDst : Option CapVar)
      (valArgs zeroWitArgs : List VReg) (capArgs : List CapVar)
  | openPack (pid : PackId) (pools : List PoolRef) (pv : PackVar) (binders : NomQuant)
      (slotSrcs : List VReg) (capSrc : Option CapVar) (valDsts zeroWitDsts : List VReg)
      (capDsts : List CapVar)
  | splitCut    (dstLoLen dstHiLen : VReg) (mid : PosVar) (cutR lenR : VReg)
  | splitIdxPos (dstPre dstOne dstPost : VReg) (i0 i1 : PosVar) (idxR lenR : VReg)
  | lenJoin     (dst len1 len2 : VReg)
  | lenBytes    (dst : VReg) (stride : Nat) (lenR : VReg)
  | oneLen      (dst oneR : VReg)
  | zeroLen     (dst : VReg) (stride : Nat) (anchorR : VReg) (useHi : Bool)
  | ptrSplit    (dstLo dstHi : VReg) (stride : Nat) (ptr lenLo lenHi : VReg)
  | ptrJoin     (dst ptrLo ptrHi : VReg)
  | ptrField    (dstPtr dstOne : VReg) (tid : TypeId) (armIdx fieldIdx : Nat) (ptr one : VReg)
  | pushStack   (bytes align : Nat) (c : CellVar) (lo hi : PosVar) (sNext : StackVar)
      (dstLen dstPtr dstAlign : VReg) (inTop outTop outFrame outMem : CapVar)
  | popStack    (ptr : VReg) (inTop inFrame inMem outTop : CapVar)
  | freeCell    (ptr : VReg) (baseCap memCap : CapVar)
  | staticPtr   (dstPtr dstLen : VReg) (lo hi : PosVar) (staticId : Nat)
  | mkFnPtr     (dst : VReg) (fid : FuncId) (sid : SigId)
  | mkClosure   (dst : VReg) (sid : SigId) (envPoolIdx : Nat) (cellPtr cellOne : VReg)
      (poolCap : CapVar) (extraPools : List (PoolRef × Nat) := [])
deriving DecidableEq, Repr

inductive FenceKind where
  | compiler
  | mem (kind : SyncFenceKind) (scope : SyncScope)
  | globalExpedited
deriving DecidableEq, Repr

inductive EffectOp where
  | ioEmit       (val : VReg) (ioCap : CapVar)
  | mmioLoad     (dst : VReg) (w : IntWidth) (addr : VReg) (mmioCap : CapVar)
  | mmioStore    (w : IntWidth) (addr val : VReg) (mmioCap : CapVar)
  | atomicLoad   (ty : AtomicTy PoolRef) (ord : SyncOrder) (scope : SyncScope) (ptr one : VReg)
      (cap syncCap : CapVar) (tgtPool featCap : Option CapVar) (dsts : List VReg)
      (outPack : Option PackVar)
  | atomicStore  (ty : AtomicTy PoolRef) (ord : SyncOrder) (scope : SyncScope) (ptr one : VReg)
      (vals : List VReg) (cap syncCap : CapVar) (tgtPool featCap : Option CapVar)
  | atomicRmw    (op : AtomicRmwOp) (w : IntWidth) (ord : SyncOrder) (scope : SyncScope)
      (ptr one val : VReg) (dstOld : Option VReg) (cap syncCap : CapVar)
  | atomicCas    (ty : AtomicTy PoolRef) (isWeak : Bool) (succOrd failOrd : SyncOrder)
      (scope : SyncScope) (ptr one : VReg) (exp des dstOld : List VReg) (dstOk : VReg)
      (cap syncCap : CapVar) (tgtPool featCap : Option CapVar) (outPack : Option PackVar)
  /-- Bind fresh independent destinations for the dependent sources. -/
  | fence        (kind : FenceKind) (syncCap : CapVar) (upgradeSrcs upgradeDsts : List VReg := [])
  | atomicWaitEq (w : IntWidth) (ptr one exp : VReg) (cap syncCap : CapVar)
  | cpuRelax     (syncCap : CapVar)
deriving DecidableEq, Repr

inductive Instr where
  | pure (op : PureOp) (args : List VReg) (dst : VReg)
  | ghost (op : GhostOp)
  | mem (op : MemOp)
  | effect (op : EffectOp)
deriving DecidableEq, Repr

/-! ## Narrowing and join-point ANF -/

structure MatchArmSpec where
  outTag : CapVar
  outFields : List CapVar
  outPads : List CapVar
deriving DecidableEq, Repr

/-- All arms share the scrutinee's owner. Pool matches keep the input cap.
Each pair binds a field pointer with the original pool dependency and an
`isOne` witness. There is no independent dependency bit to forge. -/
inductive MatchArmSpecs where
  | cell (arms : List MatchArmSpec)
  | pool (arms : List (List (VReg × VReg)))
deriving DecidableEq, Repr

structure OpenPackArmSpec where
  binders : NomQuant
  valDsts : List VReg
  zeroWitDsts : List VReg
  capDsts : List CapVar
deriving DecidableEq, Repr

inductive NarrowCond where
  | brSwitch      (scrut : VReg) (numArms : Nat)
  | brNz          (src dstNz : VReg)
  | brLt          (val len dstIdx : VReg)
  | brLe          (val len dstCut : VReg)
  | brUnconsLen   (len : VReg) (mid : PosVar) (dstEq dstOne dstTail : VReg)
  | brTakeBytes   (len : VReg) (k : Nat) (mid : PosVar) (dstOne dstTail : VReg)
  | brLtIdx       (i j len : VReg) (p0 p1 : PosVar) (dstPre dstOne dstPost dstRemIdx : VReg)
  | brAdj         (ptr1 len1 ptr2 dstEq : VReg)
  | brAligned     (ptr : VReg) (a : Nat) (dstAlign : VReg)
  | brDivLen      (len : VReg) (stride : Nat) (dstLen : VReg)
  | brPoolCastPod (targetTy : ElemTy PoolRef) (ptr len dstPtr dstLen : VReg)
  | brAllocCell   (bytes alignReg : VReg) (minAlign : Nat := 1) (c : CellVar) (lo hi : PosVar)
      (dstLen dstPtr dstAlign : VReg) (memCap baseCap : CapVar)
  | brMatch       (tid : TypeId) (ptr one : VReg) (cap : CapVar) (armSpecs : MatchArmSpecs)
  | brOpenPack    (pid : PackId) (pools : List PoolRef) (pv : PackVar) (tagSrc : Option VReg)
      (slotSrcs : List VReg) (capSrc : Option CapVar) (armSpecs : List OpenPackArmSpec)
  | brSpawn       (fn : FuncId) (argVals : List VReg) (argCaps : List CapVar) (syncCap : CapVar)
      (hVar : HandleVar) (dstId : VReg) (handle : CapVar) (subst : CallSubst)
  | brHasFeat     (f : IsaFeat) (dstCap : CapVar)
deriving DecidableEq, Repr

inductive CallTarget where
  | direct (fn : FuncId)
  | indirect (fnReg : VReg)
  | closure (clReg : VReg)
  | extern (id : Nat)
deriving DecidableEq, Repr

abbrev ValPorts := List (VReg × ValTy PoolRef)
abbrev CapPorts := List (CapVar × CapTy PoolRef)

/-- Every join and loop edge passes all live capabilities explicitly. -/
inductive Expr where
  | step       (i : Instr) (next : Expr)
  | call       (target : CallTarget) (args : List VReg) (caps : List CapVar)
               (outVals : List VReg) (outCaps : List CapVar) (subst : CallSubst)
               (fresh : NomQuant) (next : Expr)
  | threadJoin (tid : VReg) (handle : CapVar) (outVals : List VReg) (outCaps : List CapVar)
               (fresh : NomQuant) (next : Expr)
  | jp         (j : JoinId) (paramVals : ValPorts) (paramCaps : CapPorts)
               (ex : NomQuant) (joinBody cont : Expr)
  | loop       (initVals : List VReg) (initCaps : List CapVar) (initWits : ExistsWits)
               (paramVals : ValPorts) (paramCaps : CapPorts) (ex : NomQuant) (body : Expr)
  | branch     (cond : NarrowCond) (arms : List Expr)
  | jmp        (j : JoinId) (argVals : List VReg) (argCaps : List CapVar) (wits : ExistsWits)
  | contLoop   (nextVals : List VReg) (nextCaps : List CapVar) (wits : ExistsWits)
  | tailCall   (target : CallTarget) (args : List VReg) (caps : List CapVar) (subst : CallSubst)
               (wits : ExistsWits)
  | ret        (vals : List VReg) (caps : List CapVar) (wits : ExistsWits)
  | exit       (code : VReg) (exitCap : CapVar)
  | trap       (tauCap : CapVar)
deriving Repr

-- Tail-recursive, short-circuiting boolean equality over Expr spines,
-- paired with a constructive reflection proof so DecidableEq Expr uses O(1)
-- stack on straight-line step/call/threadJoin/loop/jp chains.
mutual
private def eqExpr : Expr → Expr → Bool
  | .step i e, .step i' e' => if decide (i = i') then eqExpr e e' else false
  | .call t vs cs ds es σ q e, .call t' vs' cs' ds' es' σ' q' e' =>
    if decide (t = t' ∧ vs = vs' ∧ cs = cs' ∧ ds = ds' ∧ es = es' ∧ σ = σ' ∧ q = q')
    then eqExpr e e' else false
  | .threadJoin r c ds es q e, .threadJoin r' c' ds' es' q' e' =>
    if decide (r = r' ∧ c = c' ∧ ds = ds' ∧ es = es' ∧ q = q')
    then eqExpr e e' else false
  | .loop vs cs w ds ts q b, .loop vs' cs' w' ds' ts' q' b' =>
    if decide (vs = vs' ∧ cs = cs' ∧ w = w' ∧ ds = ds' ∧ ts = ts' ∧ q = q')
    then eqExpr b b' else false
  | .jp j ds ts q b e, .jp j' ds' ts' q' b' e' =>
    if decide (j = j' ∧ ds = ds' ∧ ts = ts' ∧ q = q') then
      if eqExpr b b' then eqExpr e e' else false
    else false
  | .branch k es, .branch k' es' => if decide (k = k') then eqExprs es es' else false
  | .jmp j vs cs w, .jmp j' vs' cs' w' => decide (j = j' ∧ vs = vs' ∧ cs = cs' ∧ w = w')
  | .contLoop vs cs w, .contLoop vs' cs' w' => decide (vs = vs' ∧ cs = cs' ∧ w = w')
  | .tailCall t vs cs σ w, .tailCall t' vs' cs' σ' w' =>
    decide (t = t' ∧ vs = vs' ∧ cs = cs' ∧ σ = σ' ∧ w = w')
  | .ret vs cs w, .ret vs' cs' w' => decide (vs = vs' ∧ cs = cs' ∧ w = w')
  | .exit r c, .exit r' c' => decide (r = r' ∧ c = c')
  | .trap c, .trap c' => decide (c = c')
  | _, _ => false
private def eqExprs : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => if eqExpr x y then eqExprs xs ys else false
  | _, _ => false
end

mutual
private theorem eqExpr_iff (a b : Expr) : eqExpr a b = true ↔ a = b := by
  cases a <;> cases b <;> try (constructor <;> intro h <;> cases h)
  case step.step i e i' e' =>
    dsimp only [eqExpr]
    by_cases hi : i = i'
    · subst hi; simp only [decide_true, ↓reduceIte, eqExpr_iff e e', Expr.step.injEq, true_and]
    · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte, false_iff, Expr.step.injEq]
      intro ⟨h, _⟩; exact hi h
  case call.call t vs cs ds es σ q e t' vs' cs' ds' es' σ' q' e' =>
    dsimp only [eqExpr]
    by_cases h : t = t' ∧ vs = vs' ∧ cs = cs' ∧ ds = ds' ∧ es = es' ∧ σ = σ' ∧ q = q'
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [and_self, decide_true, ↓reduceIte, eqExpr_iff e e', Expr.call.injEq, true_and]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, false_iff, Expr.call.injEq]
      intro ⟨h1, h2, h3, h4, h5, h6, h7, _⟩; exact h ⟨h1, h2, h3, h4, h5, h6, h7⟩
  case threadJoin.threadJoin r c ds es q e r' c' ds' es' q' e' =>
    dsimp only [eqExpr]
    by_cases h : r = r' ∧ c = c' ∧ ds = ds' ∧ es = es' ∧ q = q'
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [and_self, decide_true, ↓reduceIte, eqExpr_iff e e', Expr.threadJoin.injEq, true_and]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, false_iff, Expr.threadJoin.injEq]
      intro ⟨h1, h2, h3, h4, h5, _⟩; exact h ⟨h1, h2, h3, h4, h5⟩
  case loop.loop vs cs w ds ts q b vs' cs' w' ds' ts' q' b' =>
    dsimp only [eqExpr]
    by_cases h : vs = vs' ∧ cs = cs' ∧ w = w' ∧ ds = ds' ∧ ts = ts' ∧ q = q'
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [and_self, decide_true, ↓reduceIte, eqExpr_iff b b', Expr.loop.injEq, true_and]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, false_iff, Expr.loop.injEq]
      intro ⟨h1, h2, h3, h4, h5, h6, _⟩; exact h ⟨h1, h2, h3, h4, h5, h6⟩
  case jp.jp j ds ts q b e j' ds' ts' q' b' e' =>
    dsimp only [eqExpr]
    by_cases h : j = j' ∧ ds = ds' ∧ ts = ts' ∧ q = q'
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [and_self, decide_true, ↓reduceIte, Expr.jp.injEq, true_and]
      cases hb : eqExpr b b'
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        intro ⟨h1, _⟩; exact Bool.false_ne_true (hb ▸ (eqExpr_iff b b').mpr h1)
      · simp only [↓reduceIte, eqExpr_iff e e', (eqExpr_iff b b').mp hb, true_and]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, false_iff, Expr.jp.injEq]
      intro ⟨h1, h2, h3, h4, _, _⟩; exact h ⟨h1, h2, h3, h4⟩
  case branch.branch k es k' es' =>
    dsimp only [eqExpr]
    by_cases h : k = k'
    · subst h; simp only [decide_true, ↓reduceIte, eqExprs_iff es es', Expr.branch.injEq, true_and]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, false_iff, Expr.branch.injEq]
      intro ⟨hk, _⟩; exact h hk
  case jmp.jmp => dsimp only [eqExpr]; simp only [decide_eq_true_eq, Expr.jmp.injEq]
  case contLoop.contLoop => dsimp only [eqExpr]; simp only [decide_eq_true_eq, Expr.contLoop.injEq]
  case tailCall.tailCall => dsimp only [eqExpr]; simp only [decide_eq_true_eq, Expr.tailCall.injEq]
  case ret.ret => dsimp only [eqExpr]; simp only [decide_eq_true_eq, Expr.ret.injEq]
  case exit.exit => dsimp only [eqExpr]; simp only [decide_eq_true_eq, Expr.exit.injEq]
  case trap.trap => dsimp only [eqExpr]; simp only [decide_eq_true_eq, Expr.trap.injEq]
private theorem eqExprs_iff (xs ys : List Expr) : eqExprs xs ys = true ↔ xs = ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | cons x xs =>
    cases ys with
    | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | cons y ys =>
      dsimp only [eqExprs]
      cases hx : eqExpr x y
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, List.cons.injEq]
        intro ⟨h1, _⟩; exact Bool.false_ne_true (hx ▸ (eqExpr_iff x y).mpr h1)
      · simp only [↓reduceIte, eqExprs_iff xs ys, (eqExpr_iff x y).mp hx, List.cons.injEq, true_and]
end

private def decExpr (a b : Expr) : Decidable (a = b) :=
  if h : eqExpr a b = true then isTrue ((eqExpr_iff a b).mp h)
  else isFalse (fun eq => h ((eqExpr_iff a b).mpr eq))

instance : DecidableEq Expr := decExpr

structure Func where
  id : FuncId
  cc : CallConv := .fast
  quant : FuncQuant := {}
  paramVals : ValPorts
  paramCaps : CapPorts
  retVals : List (ValTy PoolRef)
  retCaps : List (CapTy PoolRef)
  body : Expr
  -- Preorder-dense counts for the three SSA namespaces.
  numVals : Nat
  numCaps : Nat
  numPacks : Nat
deriving DecidableEq, Repr

structure ModuleIface where
  exports : List (String × FuncId × CallConv × FuncSig)
  imports : List (String × Nat × CallConv × FuncSig)
  schema  : Schema
  packs : PackTable
  sigs : SigTable := []
deriving DecidableEq, Repr

structure Prog where
  schema : Schema
  packs : PackTable
  sigs : SigTable
  statics : List StaticDecl
  externs : List ExternDecl
  funcs : List Func
  main : FuncId
  hasTau : Bool := false
  hasRec : Bool := false
  hasExtern : Bool := false
  iface : Option ModuleIface := none
  wordWidth : WordWidth := .w64
deriving DecidableEq, Repr

/-! ## Declaration lookup and representation -/

def Schema.lookup? (sc : Schema) (tid : TypeId) := sc.lookup tid
def PackTable.lookup? (packs : PackTable) (pid : PackId) := packs.lookup pid
def SigTable.lookup? (sigs : SigTable) (sid : SigId) := sigs.lookup sid

def Prog.lookupFunc? (p : Prog) (id : FuncId) := p.funcs.find? (fun f => f.id == id)
def Prog.lookupStatic? (p : Prog) (id : Nat) := p.statics.find? (fun s => s.id == id)
def Prog.lookupExtern? (p : Prog) (id : Nat) := p.externs.find? (fun e => e.id == id)

variable {P Q : Type}

def PackDecl.isCopy (pd : PackDecl) : Bool :=
  pd.arms.all (fun a => a.hiddenCaps.isEmpty)

def ValTy.isZeroSlot : ValTy P → Bool
  | .isOne .. | .eqPos .. | .ltPos .. | .align .. => true
  | _ => false

def ValTy.isDep : ValTy P → Bool
  | .ptr _ (.pool _ dep) _ _ | .packSlot _ _ _ _ dep _ => dep
  | _ => false

def ElemTy.byteSize? (ww : WordWidth) (sc : Schema) : ElemTy P → Option Nat
  | .bits rep _ => some rep.byteSize
  | .data tid _ => (sc.lookup? tid).map ContainerLayout.byteSize
  | .pack _ _ reps => some (reps.length * ww.byteWidth)

def ElemTy.align? (ww : WordWidth) (sc : Schema) : ElemTy P → Option Nat
  | .bits rep align1 => some (if align1 then 1 else rep.align)
  | .data tid _ => (sc.lookup? tid).map ContainerLayout.align
  | .pack .. => some ww.byteWidth

/-- Byte alignment known without consulting a schema. -/
def ElemTy.isAlign1 {P : Type} : ElemTy P → Bool
  | .bits _ true | .bits (.int .u8) false => true
  | _ => false

/-! ## Structural and coinductive properties -/

private inductive Property where
  | copy | pod | send | sync

private def Property.pack (prop : Property) (pd : PackDecl) : Bool :=
  match prop with
  | .copy => pd.isCopy
  | .pod => false
  | .send => pd.isSend
  | .sync => pd.isSync

-- Pod requires unrestricted bit patterns, a single arm and no padding.
private def Property.geometry (prop : Property) (cl : ContainerLayout) : Bool :=
  match prop with
  | .pod => match cl.disc, cl.arms with
    | .unit, [arm] => arm.pads.isEmpty
    | _, _ => false
  | _ => true

/-- Only inline edges consume fuel. A path in an acyclic schema visits at
most one layout per declaration. At a pack boundary consult its claim. -/
private def checkDeclElem (sc : Schema) (packs : PackTable) (prop : Property)
    (fuel : Nat) (ty : ElemTy DeclPool) : Bool :=
  match ty with
  | .bits .. => true
  | .pack pid .. => (packs.lookup? pid).any prop.pack
  | .data tid _ =>
    match fuel with
    | 0 => false
    | n + 1 => (sc.lookup? tid).any fun cl =>
      prop.geometry cl && cl.arms.all fun arm =>
        arm.fields.all fun f => checkDeclElem sc packs prop n f.ty

private def checkElem (sc : Schema) (packs : PackTable) (prop : Property)
    (fuel : Nat) {A : Type} (ty : ElemTy A) : Bool :=
  match ty with
  | .bits .. => true
  | .pack pid .. => (packs.lookup? pid).any prop.pack
  | .data tid _ => checkDeclElem sc packs prop fuel (.data tid [])

def ElemTy.isCopy (sc : Schema) (packs : PackTable) (ty : ElemTy P) : Bool :=
  checkElem sc packs .copy sc.length ty

def ElemTy.isPod (sc : Schema) (ty : ElemTy P) : Bool :=
  checkElem sc [] .pod sc.length ty

def ElemTy.isSend (sc : Schema) (packs : PackTable) (ty : ElemTy P) : Bool :=
  checkElem sc packs .send sc.length ty

def ElemTy.isSync (sc : Schema) (packs : PackTable) (ty : ElemTy P) : Bool :=
  checkElem sc packs .sync sc.length ty

private def checkVal (sc : Schema) (packs : PackTable) (prop : Property) (v : ValTy P) : Bool :=
  !v.isDep && match v with
    | .ptr ty (.pool ..) _ _ => checkElem sc packs .sync sc.length ty
    | .ptr ty (.cell _) _ _ => checkElem sc packs prop sc.length ty
    | .packTag pid _ _ (.ro _) | .packSlot pid _ _ _ _ (.ro _) =>
      (packs.lookup? pid).any Property.sync.pack
    | .packTag pid _ _ .own | .packSlot pid _ _ _ _ .own =>
      (packs.lookup? pid).any prop.pack
    | _ => true

def ValTy.isSend (sc : Schema) (packs : PackTable) (v : ValTy P) : Bool :=
  checkVal sc packs .send v

def ValTy.isSync (sc : Schema) (packs : PackTable) (v : ValTy P) : Bool :=
  checkVal sc packs .sync v

def CapTy.isImm : CapTy P → Bool
  | .feat _ | .poolDead _ | .poolCap _ .imm _
  | .mem _ _ _ _ (.read .imm) | .pad _ _ _ (.read .imm)
  | .tagTok _ _ _ _ _ _ _ (.read .imm) => true
  | _ => false

def CapTy.allowedInSig : CapTy P → Bool
  | .stackTop .. | .stackFrame .. => false
  | _ => true

def CapTy.packable : CapTy P → Bool
  | .brand _ | .threadHandle .. | .effect .sync => false
  | cap => cap.allowedInSig

/-- A fractional read may be shared and may later participate in reconstituting full ownership. -/
private def sendMem (sc : Schema) (packs : PackTable) (ty : ElemTy P) : MemPerm → Bool
  | .uninit => true
  | .read .imm => ty.isSync sc packs
  | .read (.share p) => ty.isSend sc packs && (decide (p = .one) || ty.isSync sc packs)

def CapTy.isSend (sc : Schema) (packs : PackTable) : CapTy P → Bool
  | .mem ty _ _ _ m => sendMem sc packs ty m
  | .tagTok tid _ _ _ _ _ _ m => sendMem sc packs (.data (P := P) tid []) m
  | .reclaim _ ty _ _ _ m => sendMem sc packs ty m
  | .poolCap _ _ (.ro sync) => sync
  | .packCap pid .. => (packs.lookup? pid).any PackDecl.isSend
  | .stackTop .. | .stackFrame .. | .threadHandle .. => false
  | .effect .exit | .effect .tau | .effect .sync => false
  | .opaque _ _ _ send => send
  | .pad .. | .base .. | .poolCap _ _ .rw | .poolDead .. | .brand ..
  | .effect .io | .effect .mmio | .feat .. | .atomic .. => true

def CapTy.isSync (sc : Schema) (packs : PackTable) : CapTy P → Bool
  | .mem ty .. => ty.isSync sc packs
  | .tagTok tid .. => (ElemTy.data (P := P) tid []).isSync sc packs
  | .reclaim _ ty _ _ _ m => decide (m = .uninit) || ty.isSync sc packs
  | .packCap pid .. => (packs.lookup? pid).any PackDecl.isSync
  | .opaque .. => false
  | cap => cap.isSend sc packs

/-- Check that the declared Send and Sync sets form a post-fixed point.
A recursive occurrence uses the table hypothesis. Every claimed property
must hold on every arm, including its witnesses and hidden resources. -/
def PackTable.checkCoinductiveSendSync (packs : PackTable) (sc : Schema) : Bool :=
  packs.all fun (_, pd) =>
    pd.arms.all fun a =>
      (!pd.isSend || (a.valTypes.all (ValTy.isSend sc packs) &&
                      a.zeroValWits.all (ValTy.isSend sc packs) &&
                      a.hiddenCaps.all (CapTy.isSend sc packs))) &&
      (!pd.isSync || (a.valTypes.all (ValTy.isSync sc packs) &&
                      a.zeroValWits.all (ValTy.isSync sc packs) &&
                      a.hiddenCaps.all (CapTy.isSync sc packs)))

/-! ## Instruction metadata -/

/-- No machine register alias, tag invalidation or atomic phase transition.
Alignment witnesses occupy zero slots and erase with capability operations. -/
def GhostOp.isPureCapOnly : GhostOp → Bool
  | .castPosVal .. | .castMem .. | .uncastMem .. | .deposit ..
  | .dropTag .. | .promoteAtomic .. | .demoteAtomic .. => false
  | _ => true

def Instr.isGhost : Instr → Bool
  | .ghost _ => true
  | _ => false

/-- Framed reads and writes commute on disjoint resources. Lifecycle,
atomic phase changes, tag invalidation and effect operations do not. -/
def Instr.isCentral : Instr → Bool
  | .ghost (.dropTag ..) | .ghost (.promoteAtomic ..) | .ghost (.demoteAtomic ..)
  | .mem (.pushStack ..) | .mem (.popStack ..) | .mem (.freeCell ..)
  | .effect _ => false
  | _ => true

/-! ## Free names -/

def ElemTy.closedIn (Γ : NomScope) : ElemTy PoolRef → Bool
  | .bits .. => true
  | .data _ ps | .pack _ ps _ => ps.all Γ.closedPoolRef

def AtomicTy.closedIn (Γ : NomScope) : AtomicTy PoolRef → Bool
  | .scalar .. | .pair128 .. => true
  | .ptr _ ps => ps.all Γ.closedPoolRef

def Owner.closedIn (Γ : NomScope) : Owner PoolRef → Bool
  | .cell c => Γ.memNom .cell c
  | .pool r _ => Γ.closedPoolRef r

def PackOwner.closedIn (Γ : NomScope) : PackOwner PoolRef → Bool
  | .own => true
  | .ro r => Γ.closedPoolRef r

private def closedRange (Γ : NomScope) (lo hi : PosExpr) : Bool :=
  Γ.closedPosExpr lo && Γ.closedPosExpr hi

def ValTy.closedIn (Γ : NomScope) : ValTy PoolRef → Bool
  | .bits .. | .nz | .fnPtr .. | .mmioPtr .. => true
  | .closure r _ _ extras => Γ.closedPoolRef r && extras.all (fun e => Γ.closedPoolRef e.1)
  | .ptr ty o lo hi => ty.closedIn Γ && o.closedIn Γ && closedRange Γ lo hi
  | .len _ lo hi | .idx _ lo hi | .cut _ lo hi | .isOne _ lo hi | .eqPos lo hi | .ltPos lo hi =>
    closedRange Γ lo hi
  | .align c p _ => Γ.memNom .cell c && Γ.closedPosExpr p
  | .packTag _ ps pv o | .packSlot _ ps pv _ _ o =>
    Γ.memNom .pack pv && ps.all Γ.closedPoolRef && o.closedIn Γ
  | .threadId h => Γ.memNom .handle h

def ReadPerm.closedIn (Γ : NomScope) : ReadPerm → Bool
  | .imm => true
  | .share p => p.varsIn Γ.shares

def MemPerm.closedIn (Γ : NomScope) : MemPerm → Bool
  | .uninit => true
  | .read p => p.closedIn Γ

private def closedCellRange (Γ : NomScope) (c : CellVar) (lo hi : PosExpr) : Bool :=
  Γ.memNom .cell c && closedRange Γ lo hi

def CapTy.closedIn (Γ : NomScope) : CapTy PoolRef → Bool
  | .mem ty c lo hi m => ty.closedIn Γ && closedCellRange Γ c lo hi && m.closedIn Γ
  | .pad c lo hi m | .tagTok _ _ c lo hi _ _ m => closedCellRange Γ c lo hi && m.closedIn Γ
  | .base c lo hi => closedCellRange Γ c lo hi
  | .poolCap r p _ => Γ.closedPoolRef r && p.closedIn Γ
  | .poolDead r => Γ.closedPoolRef r
  | .reclaim r ty c lo hi m =>
    Γ.closedPoolRef r && ty.closedIn Γ && closedCellRange Γ c lo hi && m.closedIn Γ
  | .brand r => Γ.memNom .brand r
  | .packCap _ ps pv => Γ.memNom .pack pv && ps.all Γ.closedPoolRef
  | .stackTop _ s => Γ.memNom .stack s
  | .stackFrame c lo hi _ _ _ prev next =>
    closedCellRange Γ c lo hi && Γ.memNom .stack prev && Γ.memNom .stack next
  | .effect .. | .feat .. => true
  | .opaque _ _ p _ => p.varsIn Γ.shares
  | .atomic ty c lo hi p => ty.closedIn Γ && closedCellRange Γ c lo hi && p.varsIn Γ.shares
  -- closedCallSubst checks every image, including the brands column.
  | .threadHandle h _ σ => Γ.memNom .handle h && Γ.closedCallSubst σ

/-! ## Pool maps and simultaneous substitution -/

@[inline] def ElemTy.mapPool (f : P → Q) : ElemTy P → ElemTy Q
  | .bits rep a => .bits rep a
  | .data tid ps => .data tid (ps.map f)
  | .pack pid ps reps => .pack pid (ps.map f) reps

@[inline] def AtomicTy.mapPool (f : P → Q) : AtomicTy P → AtomicTy Q
  | .scalar w => .scalar w
  | .pair128 tid => .pair128 tid
  | .ptr pid ps => .ptr pid (ps.map f)

-- Combine the pool map with the other columns in one traversal.
@[inline] private def reindexVal (σ : CallSubst) (f : P → Q) : ValTy P → ValTy Q
  | .bits rep => .bits rep
  | .nz => .nz
  | .fnPtr sid => .fnPtr sid
  | .closure r sid i extras => .closure (f r) sid i (extras.map fun (p, j) => (f p, j))
  | .mmioPtr w => .mmioPtr w
  | .ptr ty o lo hi =>
    let owner := match o with
      | .cell c => Owner.cell (σ.substCell c)
      | .pool r dep => Owner.pool (f r) dep
    .ptr (ty.mapPool f) owner (lo.substPos σ.pos) (hi.substPos σ.pos)
  | .len s lo hi => .len s (lo.substPos σ.pos) (hi.substPos σ.pos)
  | .idx s lo hi => .idx s (lo.substPos σ.pos) (hi.substPos σ.pos)
  | .cut s lo hi => .cut s (lo.substPos σ.pos) (hi.substPos σ.pos)
  | .isOne s lo hi => .isOne s (lo.substPos σ.pos) (hi.substPos σ.pos)
  | .eqPos a b => .eqPos (a.substPos σ.pos) (b.substPos σ.pos)
  | .ltPos a b => .ltPos (a.substPos σ.pos) (b.substPos σ.pos)
  | .align c p a => .align (σ.substCell c) (p.substPos σ.pos) a
  | .packTag pid ps pv o => .packTag pid (ps.map f) (σ.substPack pv) (o.mapPool f)
  | .packSlot pid ps pv i dep o => .packSlot pid (ps.map f) (σ.substPack pv) i dep (o.mapPool f)
  | .threadId h => .threadId (σ.substHandle h)

@[inline] def ValTy.mapPool (f : P → Q) (v : ValTy P) : ValTy Q :=
  reindexVal {} f v

/-- A handle carries an already instantiated call in the concrete PoolRef
language. Changing the ambient pool alphabet leaves that call intact. -/
@[inline] def CapTy.mapPool (f : P → Q) : CapTy P → CapTy Q
  | .mem ty c l h m => .mem (ty.mapPool f) c l h m
  | .pad c l h m => .pad c l h m
  | .tagTok t i c l h o n m => .tagTok t i c l h o n m
  | .base c l h => .base c l h
  | .poolCap r p mode => .poolCap (f r) p mode
  | .poolDead r => .poolDead (f r)
  | .reclaim r ty c l h m => .reclaim (f r) (ty.mapPool f) c l h m
  | .brand b => .brand b
  | .packCap pid ps pv => .packCap pid (ps.map f) pv
  | .stackTop d s => .stackTop d s
  | .stackFrame c l h d n a s t => .stackFrame c l h d n a s t
  | .effect e => .effect e
  | .feat isa => .feat isa
  | .opaque oid tag p send => .opaque oid tag p send
  | .atomic ty c l h p => .atomic (ty.mapPool f) c l h p
  | .threadHandle h fn τ => .threadHandle h fn τ

namespace CallSubst

def substElem (σ : CallSubst) (ty : ElemTy PoolRef) : ElemTy PoolRef :=
  ty.mapPool (PoolRef.subst σ.pools)

def substVal (σ : CallSubst) (v : ValTy PoolRef) : ValTy PoolRef :=
  reindexVal σ (PoolRef.subst σ.pools) v

/-- Reindex only the actual arguments of a suspended call. The formal
parameters belong to the child. Any overflowing dyadic sum rejects the call. -/
def substCall (σ τ : CallSubst) : Option CallSubst := do
  let shares ← τ.shares.mapM fun (v, p) => do
    return (v, ← substShare σ.shares p)
  return {
    cells := τ.cells.map fun (k, c) => (k, σ.substCell c)
    pools := τ.pools.map fun (k, r) => (k, r.subst σ.pools)
    brands := τ.brands.map fun (k, b) => (k, σ.substBrand b)
    packs := τ.packs.map fun (k, p) => (k, σ.substPack p)
    handles := τ.handles.map fun (k, h) => (k, σ.substHandle h)
    pos := τ.pos.map fun (k, p) => (k, p.substPos σ.pos)
    shares := shares
  }

def substCap (σ : CallSubst) (cap : CapTy PoolRef) : Option (CapTy PoolRef) := do
  match cap with
  | .mem ty c l h m =>
    return .mem (σ.substElem ty) (σ.substCell c) (l.substPos σ.pos) (h.substPos σ.pos)
      (← m.subst σ.shares)
  | .pad c l h m =>
    return .pad (σ.substCell c) (l.substPos σ.pos) (h.substPos σ.pos) (← m.subst σ.shares)
  | .tagTok tid i c l h off n m =>
    return .tagTok tid i (σ.substCell c) (l.substPos σ.pos) (h.substPos σ.pos)
      off n (← m.subst σ.shares)
  | .base c l h => return .base (σ.substCell c) (l.substPos σ.pos) (h.substPos σ.pos)
  | .poolCap r p mode => return .poolCap (r.subst σ.pools) (← p.subst σ.shares) mode
  | .poolDead r => return .poolDead (r.subst σ.pools)
  | .reclaim r ty c l h m =>
    return .reclaim (r.subst σ.pools) (σ.substElem ty) (σ.substCell c)
      (l.substPos σ.pos) (h.substPos σ.pos) (← m.subst σ.shares)
  | .brand b => return .brand (σ.substBrand b)
  | .packCap pid ps pv =>
    return .packCap pid (ps.map (PoolRef.subst σ.pools)) (σ.substPack pv)
  | .stackTop d s => return .stackTop d s
  | .stackFrame c l h d n a s t =>
    return .stackFrame (σ.substCell c) (l.substPos σ.pos) (h.substPos σ.pos) d n a s t
  | .effect e => return .effect e
  | .feat isa => return .feat isa
  | .opaque oid tag p send => return .opaque oid tag (← substShare σ.shares p) send
  | .atomic ty c l h p =>
    return .atomic (ty.mapPool (PoolRef.subst σ.pools)) (σ.substCell c)
      (l.substPos σ.pos) (h.substPos σ.pos) (← substShare σ.shares p)
  | .threadHandle h fn τ => return .threadHandle (σ.substHandle h) fn (← σ.substCall τ)

end CallSubst

def ExistsWits.substElem (w : ExistsWits) (ty : ElemTy PoolRef) := w.toCallSubst.substElem ty
def ExistsWits.substVal (w : ExistsWits) (v : ValTy PoolRef) := w.toCallSubst.substVal v
def ExistsWits.substCap (w : ExistsWits) (cap : CapTy PoolRef) := w.toCallSubst.substCap cap

end LambekSpec
