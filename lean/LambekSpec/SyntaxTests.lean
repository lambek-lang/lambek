import LambekSpec.Syntax

namespace LambekSpec.SyntaxTests

/-! Bound every constructor index by exhaustive elimination and exhibit the
last index. Together these catch both added and removed constructors. -/

theorem elemCount : (∀ x : ElemTy PoolRef, x.ctorIdx < 3) ∧
    (ElemTy.pack (P := PoolRef) 0 [] []).ctorIdx = 2 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem atomicCount : (∀ x : AtomicTy PoolRef, x.ctorIdx < 3) ∧
    (AtomicTy.ptr (P := PoolRef) 0 []).ctorIdx = 2 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem valCount : (∀ x : ValTy PoolRef, x.ctorIdx < 16) ∧
    (ValTy.threadId (P := PoolRef) 0).ctorIdx = 15 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem capCount : (∀ x : CapTy PoolRef, x.ctorIdx < 16) ∧
    (CapTy.threadHandle (P := PoolRef) 0 0 {}).ctorIdx = 15 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem pureCount : (∀ x : PureOp, x.ctorIdx < 9) ∧
    (PureOp.select .u32).ctorIdx = 8 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem ghostCount : (∀ x : GhostOp, x.ctorIdx < 33) ∧
    (GhostOp.demoteAtomic 0 1 2 none 3).ctorIdx = 32 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem memCount : (∀ x : MemOp, x.ctorIdx < 22) ∧
    (MemOp.mkClosure 0 1 2 3 4 5).ctorIdx = 21 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem effectCount : (∀ x : EffectOp, x.ctorIdx < 10) ∧
    (EffectOp.cpuRelax 0).ctorIdx = 9 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem instrCount : (∀ x : Instr, x.ctorIdx < 4) ∧
    (Instr.effect (.cpuRelax 0)).ctorIdx = 3 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem narrowCount : (∀ x : NarrowCond, x.ctorIdx < 16) ∧
    (NarrowCond.brHasFeat .popcnt 1).ctorIdx = 15 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem exprCount : (∀ x : Expr, x.ctorIdx < 12) ∧ (Expr.trap 0).ctorIdx = 11 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

/-! ## Cartesian and linear storage -/

private def lo := PosExpr.var 0
private def hi := PosExpr.var 1
private def word : ElemTy PackPool := .bits (.int .u64)
private def emptyArm : PackArm := { valTypes := [] }

private def ptrArm : PackArm := {
  existsQuant := { pos := [0, 1] }
  valTypes := [.ptr word (.pool (.param 0)) lo hi]
  zeroValWits := [.isOne 8 lo hi]
}

private def optionPtr : PackDecl :=
  { poolArity := 1, disc := .nicheNull 0, slotCount := 1, arms := [emptyArm, ptrArm] }

private def rptr : PackDecl :=
  { poolArity := 1, disc := .unit, slotCount := 1, arms := [ptrArm] }

-- Exact 16-byte C-ABI (ptr, len) slice with a 0-slot non-emptiness witness.
private def rbuf : PackDecl := {
  poolArity := 1
  disc := .nicheNull 0
  slotCount := 2
  arms := [emptyArm, {
    existsQuant := { pos := [0, 1] }
    valTypes := [.ptr word (.pool (.param 0)) lo hi, .len 8 lo hi]
    zeroValWits := [.ltPos lo hi]
  }]
}

private def boxArm (ty : ElemTy PackPool) (stride : Nat := 8) : PackArm := {
  existsQuant := { cells := [0], pos := [0, 1] }
  valTypes := [.ptr ty (.cell 0) lo hi]
  zeroValWits := [.isOne stride lo hi]
  hiddenCaps := [.base 0 lo hi, .mem ty 0 lo hi (.read (.share .one))]
}

private def box : PackDecl := { disc := .unit, slotCount := 1, arms := [boxArm word] }

-- Recursive ownership passes through the pointer slot, never an inline edge.
private def wbox : PackDecl :=
  { disc := .nicheNull 0, slotCount := 1, arms := [emptyArm, boxArm (.data 9)] }

private def node : ContainerLayout :=
  ⟨8, 8, .unit, [⟨[⟨0, .pack 4 [] [.optPtr]⟩], []⟩], 0⟩

private def packs : PackTable := [(0, optionPtr), (1, rptr), (2, rbuf), (3, box), (4, wbox)]
private def schema : Schema := [(9, node)]

example : optionPtr.isCopy = true ∧ rptr.isCopy = true ∧ rbuf.isCopy = true :=
  ⟨rfl, rfl, rfl⟩
example : box.isCopy = false ∧ wbox.isCopy = false := ⟨rfl, rfl⟩
example : packs.checkCoinductiveSendSync schema = true := rfl
example : packs.checkCoinductiveSendSync [] = false := rfl

private def buffer : ElemTy DeclPool := .pack 2 [.param 0] [.optPtr, .word false]
example : buffer.byteSize? .w64 schema = some 16 ∧ buffer.align? .w64 schema = some 8 := ⟨rfl, rfl⟩
example : buffer.isCopy schema packs = true ∧ buffer.isPod schema = false := ⟨rfl, rfl⟩

private def tree : ElemTy PoolRef := .data 9
example : tree.isCopy schema packs = false ∧ tree.isSend schema packs = true ∧
    tree.isSync schema packs = true := ⟨rfl, rfl, rfl⟩

private def inlineCycle : Schema := [(9, { node with arms := [⟨[⟨0, .data 9⟩], []⟩] })]
example : tree.isCopy inlineCycle packs = false ∧ tree.isSend inlineCycle packs = false :=
  ⟨rfl, rfl⟩
example : tree.byteSize? .w64 [] = none ∧ tree.align? .w64 [] = none := ⟨rfl, rfl⟩

private def flat : ContainerLayout := ⟨8, 8, .unit, [⟨[⟨0, .bits (.int .u64)⟩], []⟩], 0⟩
private def padded : ContainerLayout := ⟨8, 4, .unit, [⟨[⟨0, .bits (.int .u32)⟩], [(4, 4)]⟩], 0⟩
example : tree.isPod [(9, flat)] = true ∧ tree.isPod [(9, padded)] = false := ⟨rfl, rfl⟩
example : (ElemTy.bits (P := PoolRef) (.int .u64) true).align? .w64 [] = some 1 := rfl

private def opaquePack : PackDecl :=
  { disc := .unit, slotCount := 0, arms := [{ valTypes := [], hiddenCaps := [.opaque 0 1] }] }
example : PackTable.checkCoinductiveSendSync [(0, opaquePack)] [] = false := rfl
example : PackTable.checkCoinductiveSendSync
    [(0, { opaquePack with isSend := false, isSync := false })] [] = true := rfl

-- A recursive reference cannot hide a non-Sync resource elsewhere in the node.
private def badNode : ContainerLayout :=
  ⟨16, 8, .unit, [⟨[⟨0, .pack 4 [] [.optPtr]⟩, ⟨8, .pack 5 [] [.word false]⟩], []⟩], 0⟩
private def foreignWord : PackDecl := {
  disc := .unit
  slotCount := 1
  arms := [{ valTypes := [.bits (.int .u64)], hiddenCaps := [.opaque 0 1 .one true] }]
  isSync := false
}
example : PackTable.checkCoinductiveSendSync [(5, foreignWord)] [] = true := rfl
private def wideTree := { wbox with arms := [emptyArm, boxArm (.data 9) 16] }
example : PackTable.checkCoinductiveSendSync [(4, wideTree), (5, foreignWord)] [(9, badNode)] =
    false := rfl

private def slot (dep : Bool) : ValTy PoolRef := .packSlot 0 [.static] 0 0 dep
example : (slot false).isSend schema packs = true ∧ (slot false).isSync schema packs = true :=
  ⟨rfl, rfl⟩

theorem dependentSlot (sc : Schema) (pt : PackTable) :
    (slot true).isSend sc pt = false ∧ (slot true).isSync sc pt = false := ⟨rfl, rfl⟩

private def depArm : PackArm := { ptrArm with valTypes := [.ptr word (.pool (.param 0) true) lo hi] }
example : PackTable.checkCoinductiveSendSync [(1, { rptr with arms := [depArm] })] [] = false := rfl

/-! ## Separating capabilities and non-escape -/

private def top : CapTy PoolRef := .stackTop 0 0
private def frame : CapTy PoolRef := .stackFrame 0 lo hi 0 16 8 0 1

example : top.packable = false ∧ top.allowedInSig = false ∧ top.isSend [] [] = false :=
  ⟨rfl, rfl, rfl⟩
example : frame.packable = false ∧ frame.allowedInSig = false ∧ frame.isSend [] [] = false :=
  ⟨rfl, rfl, rfl⟩

private def suspended : CapTy PoolRef := .threadHandle 5 1 { brands := [(2, 7)] }
private def unpackable : List (CapTy PoolRef) :=
  [.brand 0, suspended, .effect .sync]
example : unpackable.any CapTy.packable = false := rfl
example : unpackable.all CapTy.allowedInSig = true := rfl
example : (CapTy.atomic (P := PoolRef) (.scalar .u64) 0 lo hi .one).packable = true := rfl
example : (ValTy.ltPos (P := PoolRef) lo hi).isZeroSlot = true := rfl

private def imm : List (CapTy PoolRef) :=
  [.feat .cx16, .poolDead (.var 1), .poolCap .static .imm (.ro true),
   .mem (.bits (.int .u8)) 0 lo hi (.read .imm), .pad 0 lo hi (.read .imm),
   .tagTok 0 0 0 lo hi 0 1 (.read .imm)]
example : imm.all CapTy.isImm = true ∧ imm.all CapTy.packable = true := ⟨rfl, rfl⟩

private def outer : NomScope := ({} : NomScope).addNom .handle 5
example : suspended.closedIn (outer.addNom .brand 7) = true := rfl
example : suspended.closedIn (outer.addNom .brand 2) = false := rfl
theorem noBrandEscape : suspended.closedIn outer = false := rfl

theorem capturedBrandClosed {Γ : NomScope} {h : HandleVar} {fn : FuncId} {τ : CallSubst}
    {formal actual : BrandVar}
    (closed : (CapTy.threadHandle h fn τ).closedIn Γ = true)
    (bound : τ.brands.lookup formal = some actual) : Γ.memNom .brand actual = true := by
  have hτ : Γ.closedCallSubst τ = true :=
    ((Bool.and_eq_true (Γ.memNom .handle h) (Γ.closedCallSubst τ)).mp closed).2
  have hbrand := NomScope.closed_substNom hτ .brand formal (.inr (by
    change (τ.brands.lookup formal).isSome = true
    rw [bound]
    rfl))
  change Γ.memNom .brand ((τ.brands.lookup formal).getD formal) = true at hbrand
  rw [bound] at hbrand
  exact hbrand

private def σ : CallSubst := {
  cells := [(0, 3)]
  pools := [(0, .static)]
  brands := [(7, 8)]
  handles := [(5, 6)]
  packs := [(2, 4)]
  pos := [(0, .offset 3 5)]
  shares := [(0, .half)]
}

example : σ.substCap suspended = some (.threadHandle 6 1 { brands := [(2, 8)] }) := rfl
example : σ.substVal (.align 0 (.offset 0 2) 8) = .align 3 (.offset 3 7) 8 := rfl
example : σ.substVal (.packSlot 1 [.var 0] 2 0 true) = .packSlot 1 [.static] 4 0 true := rfl
example : σ.substVal (.ptr (.data 9 [.var 0]) (.pool (.var 0) true) lo hi) =
    .ptr (.data 9 [.static]) (.pool .static true) (.offset 3 5) hi := rfl
example : σ.substCap (.atomic (.ptr 0 [.var 0]) 0 lo hi (.varExpr 0)) =
    some (.atomic (.ptr 0 [.static]) 3 (.offset 3 5) hi .half) := rfl

private def wit : ExistsWits := { pools := [(0, .static)], cells := [(0, 3)] }
example : wit.substElem (.data 0 [.var 0]) = .data 0 [.static] := rfl
example : wit.substVal (.align 0 lo 8) = .align 3 lo 8 := rfl
example : wit.substCap (.reclaim (.var 0) (.bits (.int .u8)) 0 lo hi .uninit) =
    some (.reclaim .static (.bits (.int .u8)) 3 lo hi .uninit) := rfl
example : buffer.mapPool DeclPool.toPackPool = .pack 2 [.param 0] [.optPtr, .word false] := rfl
example : (ValTy.closure (DeclPool.param 0) 1 0 [(.static, 1)]).mapPool DeclPool.toPackPool =
    .closure (.param 0) 1 0 [(.static, 1)] := rfl
example : (CapTy.poolCap (DeclPool.param 0) .imm).mapPool DeclPool.toPackPool =
    .poolCap (.param 0) .imm := rfl

/-! ## Metadata and nested equality -/

example : (Instr.ghost (.splitCap 0 1 2 .half .half)).isGhost = true := rfl
example : (GhostOp.splitCap 0 1 2 .half .half).isPureCapOnly = true := rfl
example : (GhostOp.deposit 1 2 3 4 5).isPureCapOnly = false := rfl
example : (Instr.ghost (.dropTag 0 1)).isCentral = false := rfl
example : (Instr.mem (.freeCell 0 1 2)).isCentral = false := rfl
example : (Instr.mem (.load 0 1 2 (dsts := [3]))).isCentral = true := rfl
example : (Instr.effect (.fence .compiler 0)).isCentral = false := rfl

private def branch (r : VReg) : Expr :=
  .branch (.brSwitch 0 2) [.trap 1, .step (.pure .toWord [0] r) (.ret [r] [] {})]
example : decide (branch 1 = branch 1) = true := rfl
example : decide (branch 1 = branch 2) = false := rfl

theorem simdBinCount : (∀ x : SimdBinOp, x.ctorIdx < 21) ∧ SimdBinOp.smulhi.ctorIdx = 20 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

theorem simdCount : (∀ x : SimdOp, x.ctorIdx < 15) ∧ (SimdOp.select .v128).ctorIdx = 14 :=
  ⟨by intro x; cases x <;> exact of_decide_eq_true rfl, rfl⟩

example : (PureOp.unop (.popcnt .u8)) ≠ .select .u8 := by decide
example : (PureOp.simd (.clmul .v256 0) [1,2]) ≠ .simd (.clmul .v256 0) [2,1] := by decide
example : ({
    disc := .unit, slotCount := 1, arms := [{valTypes := [.bits (.vec ⟨.v128,.u8⟩)]}]} : PackDecl).arms.length = 1 := rfl

example : [SimdBinOp.andnot,.uaddSat,.usubSat,.saddSat,.ssubSat,.umulhi,.smulhi].map
    SimdBinOp.ctorIdx = [14,15,16,17,18,19,20] := rfl

private def extended : List SimdOp :=
  [.bitcast ⟨.v128,.u16⟩ ⟨.v128,.u8⟩,.permute .v128,.alignr .v128 1,.clmul .v128 0,
   .bitmask ⟨.v128,.u32⟩,.widen .v128 .u16 false true,.narrow .v128 .u32 none,
   .dot4 .v128 true,.select .v128]

example : extended.map (fun op => op.inputShape.lane) =
    [.u16,.u8,.u8,.u64,.u32,.u16,.u32,.u8,.u8] := rfl

end LambekSpec.SyntaxTests
