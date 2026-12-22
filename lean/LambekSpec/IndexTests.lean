import LambekSpec.Index

/-! Reduction checks and applications of the six-sort index laws. -/

namespace LambekSpec.IndexTests

private def columns : NomMap Nat := ⟨0, 1, 2, 3, 4, 5⟩

theorem sortOrder : NomSort.all.map columns.get = [0, 1, 2, 3, 4, 5] := rfl

theorem mapReducers :
    columns.all (· < 6) = true ∧ columns.all (· < 5) = false ∧
    columns.any (· == 5) = true ∧ columns.any (· == 6) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem mapUpdate (s : NomSort) :
    (columns.modify s Nat.succ).get s = (columns.get s).succ :=
  NomMap.get_set_same _ _ _

theorem mapOther {s t : NomSort} (h : t ≠ s) :
    (columns.set s 42).get t = columns.get t := NomMap.get_set_other _ _ h

theorem mapIdentity : columns.map id = columns := columns.map_id

theorem mapComposition :
    (columns.map Nat.succ).map Nat.succ = columns.map (Nat.succ ∘ Nat.succ) :=
  NomMap.map_comp _ _ _

theorem addColumns : columns.zipWith Nat.add columns = columns.map (fun n => n + n) := by
  apply NomMap.ext
  intro s
  rw [NomMap.zipWith_get, NomMap.map_get]
  rfl

/-! ## Pool parameters, arm locals and byte positions -/

private def args : List PoolRef := [.var 0, .static]
private def locals : List (PoolVar × PoolRef) := [(0, .var 9), (4, .static)]

theorem instantiateDecl :
    DeclPool.inst .static args .static = some .static ∧
    DeclPool.inst .static args (.param 0) = some (.var 0) ∧
    DeclPool.inst .static args (.param 2) = none :=
  ⟨rfl, rfl, rfl⟩

theorem liftDecl (p : DeclPool) :
    p.toPackPool.inst args locals = p.inst .static args := p.inst_toPackPool _ _

theorem distinguishPoolBinders :
    PackPool.inst args locals (.param 0) = some (.var 0) ∧
    PackPool.inst args locals (.local 0) = some (.var 9) ∧
    PackPool.inst args locals (.local 4) = some .static ∧
    PackPool.inst args locals (.local 1) = none ∧
    PackPool.inst args locals (.param 4) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem poolSubstitution :
    PoolRef.static.subst locals = .static ∧ (PoolRef.var 0).subst locals = .var 9 ∧
    (PoolRef.var 1).subst locals = .var 1 ∧ (PoolRef.var 4).subst locals = .static :=
  ⟨rfl, rfl, rfl, rfl⟩

private def offsets : List (PosVar × PosExpr) := [(1, .offset 2 7), (2, .var 3)]

theorem simultaneousOffsets :
    (PosExpr.var 1).substPos offsets = .offset 2 7 ∧
    (PosExpr.offset 1 4).substPos offsets = .offset 2 11 ∧
    (PosExpr.offset 9 0).substPos offsets = .offset 9 0 :=
  ⟨rfl, rfl, rfl⟩

theorem shiftLaws (e : PosExpr) (a b : Nat) :
    e.shift 0 = e ∧ (e.shift a).shift b = e.shift (a + b) ∧
    (e.shift b).baseVar = e.baseVar ∧ (e.shift b).delta = e.delta + b ∧
    e.substPos [] = e ∧ (e.shift a).substPos offsets = (e.substPos offsets).shift a :=
  ⟨e.shift_zero, e.shift_add a b, e.baseVar_shift b, e.delta_shift b,
   e.substPos_nil, e.substPos_shift offsets a⟩

/-! ## Memory permissions -/

private def x := ShareExpr.varExpr 1
private def y := ShareExpr.varExpr 2
private def renameShare : List (ShareVar × ShareExpr) := [(1, y)]
private def halve : List (ShareVar × ShareExpr) := [(2, .half)]

theorem permissionFlags :
    MemPerm.uninit.isReadable = false ∧ (MemPerm.read .imm).isReadable = true ∧
    (MemPerm.read (.share x)).isReadable = true :=
  ⟨rfl, rfl, rfl⟩

theorem permissionSubstitution :
    MemPerm.uninit.subst halve = some .uninit ∧
    (MemPerm.read .imm).subst halve = some (.read .imm) ∧
    (MemPerm.read (.share y)).subst halve = some (.read (.share .half)) ∧
    ((MemPerm.read (.share x)).subst renameShare >>= MemPerm.subst halve) =
      some (.read (.share .half)) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rejectExcessShare :
    ((x.add? x) >>= fun e => (MemPerm.read (.share e)).subst [(1, .one)]) = none := rfl

theorem mixedShare :
    ((y.add? .half) >>= substShare halve) = some .one ∧
    ((y.add? .one) >>= substShare halve) = none ∧
    substShare halve x = some x :=
  ⟨rfl, rfl, rfl⟩

theorem permissionLaws (r : ReadPerm) (p : MemPerm) :
    r.subst [] = some r ∧ p.subst [] = some p ∧
    (p.subst renameShare >>= MemPerm.subst halve) =
      p.mapShare (fun e => substShare renameShare e >>= substShare halve) :=
  ⟨r.subst_nil, p.subst_nil, p.subst_comp _ _⟩

/-! ## Binders and scope closure -/

private def quant : NomQuant :=
  { cells := [10], pools := [11], packs := [12], handles := [13], pos := [14] }

private def wits : ExistsWits :=
  { cells := [(10, 0)], pools := [(11, .var 1)], packs := [(12, 3)],
    handles := [(13, 4)], pos := [(14, .offset 6 8)] }

private def scope : NomScope :=
  { noms := ⟨[0], [1], [2], [3], [4], [5]⟩, pos := [6], shares := [1] }

private def call : CallSubst :=
  { wits.toCallSubst with brands := [(15, 2)], shares := [(16, x)] }

theorem binderDomains :
    ({} : NomQuant).isEmpty = true ∧ quant.isEmpty = false ∧ wits.domain = quant ∧
    quant.toNomSet = ⟨[10], [11], [], [12], [13], []⟩ ∧
    quant.append { cells := [20], pos := [21] } =
      { quant with cells := [10, 20], pos := [14, 21] } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem frameLocal :
    FuncQuant.scope? { forallNoms := scope.noms } = none ∧
    FuncQuant.scope? { forallNoms := quant.toNomSet, forallPos := [6], forallShares := [1] } =
      some { noms := quant.toNomSet, pos := [6], shares := [1] } ∧
    call.substNom .stack 5 = 5 :=
  ⟨rfl, rfl, rfl⟩

theorem closedImages :
    scope.closedCallSubst call = true ∧ scope.closedExistsWits wits = true ∧
    scope.closedExistsWits { wits with pools := [(11, .static)] } = true :=
  ⟨rfl, rfl, rfl⟩

theorem rejectFreeWitness :
    scope.closedExistsWits { wits with cells := [(10, 1)] } = false ∧
    scope.closedExistsWits { wits with pools := [(11, .var 0)] } = false ∧
    scope.closedExistsWits { wits with packs := [(12, 4)] } = false ∧
    scope.closedExistsWits { wits with handles := [(13, 3)] } = false ∧
    scope.closedExistsWits { wits with pos := [(14, .offset 5 8)] } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rejectFreeShare : scope.closedCallSubst { call with shares := [(16, y)] } = false := rfl

private def capture : CallSubst := { call with brands := [(15, 2), (17, 7)] }

theorem brandEscape :
    (scope.addNom .brand 7).closedCallSubst capture = true ∧
    scope.closedCallSubst capture = false ∧
    (scope.addNom .cell 7).closedCallSubst capture = false :=
  ⟨rfl, rfl, rfl⟩

theorem substColumns :
    call.substNom .cell 10 = 0 ∧ call.substNom .pool 11 = PoolRef.var 1 ∧
    call.substNom .brand 15 = 2 ∧ call.substNom .pack 12 = 3 ∧
    call.substNom .handle 13 = 4 ∧ call.substNom .stack 10 = 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closedOffset : scope.closedPosExpr ((PosExpr.offset 14 2).substPos call.pos) = true :=
  NomScope.closed_substPos (σ := call) rfl (.inr rfl)

/-! ## Runtime interpretation and agreement -/

private def runtime : Inst :=
  let i : Inst := { pos := SortedMap.empty.insert 6 100, shares := SortedMap.empty.insert 1 .halfOne }
  ((i.setNom .pool 1 1).setNom .pool 3 0).setNom .brand 2 99

theorem runtimePools :
    runtime.evalPoolRef .static = some .static ∧
    runtime.evalPoolRef (.var 1) = some (.var 0) ∧
    runtime.evalPoolRef (.var 3) = some .static ∧
    runtime.evalPoolRef (.var 0) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem overwriteSameSort :
    (runtime.setNom .pool 1 7).evalNom .pool 1 = some 7 ∧
    (runtime.setNom .pool 1 7).evalNom .pool 2 = none ∧
    (runtime.setNom .pool 2 7).evalNom .brand 2 = some 99 :=
  ⟨rfl, rfl, rfl⟩

theorem runtimeOffsets :
    runtime.evalPos ((PosExpr.offset 14 2).substPos call.pos) = some 110 ∧
    runtime.evalPos (.var 14) = none :=
  ⟨rfl, rfl⟩

theorem runtimeShares :
    runtime.evalShare x = some .halfOne ∧ runtime.evalShare y = none ∧
    (x.add? x >>= runtime.evalShare) = some .one ∧
    (x.add? .one >>= runtime.evalShare) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem freshAllSorts (s : NomSort) :
    (scope.addNom s 7).memNom s 7 = true ∧ (scope.addNom s 7).freshNom s 7 = false ∧
    (scope.addNom s 7).freshNom s 8 = scope.freshNom s 8 :=
  ⟨scope.memNom_add_same s 7, scope.freshNom_add_same s 7,
   scope.freshNom_add_other (.inr (by decide))⟩

theorem extendAllSorts {Γ : NomScope} {i j : Inst} (h : InstStable Γ i j)
    (s : NomSort) (n v : Nat) (hf : Γ.freshNom s n = true) :
    InstStable Γ i (j.setNom s n v) ∧
    InstStable (Γ.addNom s n) (i.setNom s n v) (j.setNom s n v) ∧
    (i.setNom s n v).evalNom s n = some v :=
  ⟨h.trans (InstStable.set_fresh j v hf), h.extend s n v, i.evalNom_set_same s n v⟩

private def formals : NomMap Nat := ⟨10, 11, 15, 12, 13, 5⟩

theorem stableSubstitution {i j : Inst} (h : InstStable scope i j) (s : NomSort) :
    i.evalAtom s (call.substNom s (formals.get s)) =
    j.evalAtom s (call.substNom s (formals.get s)) := by
  apply h.substNom (σ := call) rfl
  cases s <;> first | exact .inr rfl | exact .inl rfl

theorem stableImages {i j : Inst} (h : InstStable scope i j) :
    i.evalAtom .brand (call.substNom .brand 15) = j.evalAtom .brand (call.substNom .brand 15) ∧
    i.evalPoolRef (.var 1) = j.evalPoolRef (.var 1) ∧
    i.evalPos (.offset 6 8) = j.evalPos (.offset 6 8) ∧
    i.evalShare x = j.evalShare x :=
  ⟨h.substNom (σ := call) rfl .brand 15 (.inr rfl), h.evalPoolRef rfl,
   h.evalPos rfl, h.evalShare rfl⟩

end LambekSpec.IndexTests
