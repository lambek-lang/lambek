import LambekLang.DataLower
import LambekLang.PSTT.Discharger

/-! Verification condition generator for `.lbk` runtime functions.

Walks every `Ast.FnDecl` against its `CheckedFunc` contracts (`requires`,
`ensures`), loop `invariant` / `decreases` annotations, and `unreachable by`
dead-arm justifications. Every emitted VC is discharged into a closed `pSTT`
`CoreProofTerm` checked by `Check.checkProofTerm` (never by heuristics or
unchecked assumptions). -/
namespace LambekLang.PSTT.FuncVC
open Check Discharger

structure AuditResult where
  floor : PolicyFloor := .none
  pending : Nat := 0
  vcsChecked : Nat := 0
deriving BEq

private def toNatTerm (x : Term) : Term :=
  match x.kind with
  | .val .nat => x
  | _ => Term.prim "Nat" (.val .nat) [x]

private def lenTerm (s : Term) : Term :=
  Term.prim "len" (.val .nat) [s]

private def wordLit (t : Ty) (n : Nat) : Term :=
  match t with
  | .u64 => Term.prim "U64" (.val .u64) [lit n]
  | .u32 => Term.prim "U32" (.val .u32) [lit n]
  | .u16 => Term.prim "U16" (.val .u16) [lit n]
  | .u8 => Term.prim "U8" (.val .u8) [lit n]
  | .nat => lit n
  | _ => lit n

private def proofHead : Ast.GhostExpr → Option String
  | .var n => some n
  | .app fn _ => proofHead fn
  | .field obj _ => proofHead obj
  | _ => none

private def isUnsignedWord : Ty → Bool
  | .u8 | .u16 | .u32 | .u64 => true
  | _ => false

/-- Substitute runtime environments, entry snapshots, current capabilities, and
    optional `result` into a `CheckedFunc` term, removing all `.input`/`.snapshot`
    nodes and normalizing unsigned word orderings (`<`, `<=`, `>`, `>=`) to their
    definitional `Nat` orderings on `.toNat`. -/
private partial def instantiate (entryVars env entryCaps curCaps : List (String × Term))
    (resultTerm : Option Term) : Term → Res Term
  | .mk op k es => do
    let args ← es.mapM (instantiate entryVars env entryCaps curCaps resultTerm)
    match op with
    | .input x =>
      match entryVars.lookup x with
      | some v => pure v
      | none => throw s!"FuncVC: unbound entry parameter {x}"
    | .var "result" =>
      match resultTerm with
      | some v => pure v
      | none => throw "FuncVC: result used outside return"
    | .var x =>
      match env.lookup x with
      | some v => pure v
      | none => pure (.mk (.var x) k args)
    | .snapshot cap old false =>
      let table := if old then entryCaps else curCaps
      match table.lookup cap with
      | some v =>
        if args.isEmpty then pure v
        else throw s!"FuncVC: unexpected projection args on value({cap})"
      | none => throw s!"FuncVC: unknown capability snapshot {cap}"
    | .snapshot cap _ true =>
      throw s!"FuncVC: unsupported put({cap}) snapshot in FuncVC"
    | .prim cmp =>
      if ["<", "<=", ">", ">="].contains cmp then
        if let [a, b] := args then
          if let .val t := a.kind then
            if isUnsignedWord t then
              let na := toNatTerm a
              let nb := toNatTerm b
              return match cmp with
                | "<" => form "<" na nb
                | "<=" => form "<=" na nb
                | ">" => form "<" nb na
                | _ => form "<=" nb na
            else if t == .nat && (cmp == ">" || cmp == ">=") then
              return if cmp == ">" then form "<" b a else form "<=" b a
      pure (.mk op k args)
    | _ => pure (.mk op k args)

/-- Replace a temporary local assumption variable (`#hint_n`) in a discharged proof
    tree with a real `.lemmaRef` or `.preludeRef` so `Check.checkProofTerm` validates
    the dependency and policy floor honestly. -/
private partial def substHintProof (tmpName : String) (replacement : Rule) :
    CoreProofTerm → CoreProofTerm
  | .node g (.var x) [] =>
    if x == tmpName then .node g replacement [] else .node g (.var x) []
  | .node g r ps => .node g r (ps.map (substHintProof tmpName replacement))

private structure LoopFrame where
  invExprs : List PropExpr
  decExpr : Option Term
  entryMeasure : Option Term
  paramNames : List String
  loopEnv : List (String × Term)
  loopCaps : List (String × Term)
  mutCapNames : List String

private structure SymState where
  astMod : Ast.Module
  checked : CheckedModule
  fn : Ast.FnDecl
  cf : CheckedFunc
  ctx : Context
  entryVars : List (String × Term)
  env : List (String × Term)
  entryCaps : List (String × Term)
  curCaps : List (String × Term)
  capOfSlice : List (String × String)
  capDefs : List (String × Capability)
  activeLoop : Option LoopFrame := none
  freshId : Nat := 0
  floor : PolicyFloor := .none
  pending : Nat := 0
  vcsChecked : Nat := 0

private abbrev M := StateT SymState Res

private def freshName (pfx : String) : M String := do
  let s ← get
  set { s with freshId := s.freshId + 1 }
  return s!"#{pfx}_{s.freshId}"

private def bindFreshVar (pfx : String) (t : Ty) : M Term := do
  let n ← freshName pfx
  let s ← get
  let ctx ← liftM (s.ctx.bindVar n t)
  set { s with ctx }
  return Term.var n t

private def assumeFact (name : String) (p : Term) : M Unit := do
  let s ← get
  let p ← liftM (reduce s.ctx 128 p)
  liftM (Check.formula s.ctx p)
  let ctx ← liftM (s.ctx.assume name p)
  set { s with ctx }

private def assumeFresh (pfx : String) (p : Term) : M Unit := do
  let n ← freshName pfx
  assumeFact n p

private def recordAudit (a : Audit) : M Unit :=
  modify fun s => {
    s with
    floor := s.floor.join a.floor
    pending := s.pending + (if a.pending then 1 else 0)
    vcsChecked := s.vcsChecked + 1
  }

/-- Discharge a VC using `Discharger.dischargeGoal` and verify the resulting
    proof term with `Check.checkProofTerm`. -/
private def proveAuto (label : String) (goal : PropExpr) : M Unit := do
  let s ← get
  let goal ← liftM (reduce s.ctx 128 goal)
  let pf ← match dischargeGoal s.ctx goal with
    | .ok h => pure h
    | .error e => throw s!"{s.fn.name}: {label}: {e}"
  let a ← liftM (Check.checkProofTerm s.ctx pf)
  recordAudit a

/-- Discharge a dead-arm VC (`## unreachable by auto` or `## unreachable by <proof>`).
    Supports both direct proof terms and named module/prelude lemmas whose statement
    is seeded into `Discharger` and re-checked via `Check.checkProofTerm`. -/
private def proveDeadArm (label : String) (reason : Ast.DeadReason) (goal : PropExpr) : M Unit := do
  let s ← get
  let goal ← liftM (reduce s.ctx 128 goal)
  match reason with
  | .auto =>
    -- Try proving either `goal` (the live condition) or `False` directly.
    match dischargeGoal s.ctx goal with
    | .ok pf =>
      let a ← liftM (Check.checkProofTerm s.ctx pf)
      recordAudit a
    | .error e1 =>
      match dischargeGoal s.ctx (truth false) with
      | .ok pf =>
        let a ← liftM (Check.checkProofTerm s.ctx pf)
        recordAudit a
      | .error _ => throw s!"{s.fn.name}: {label}: {e1}"
  | .proof expr =>
    let some head := proofHead expr
      | throw s!"{s.fn.name}: {label}: invalid unreachable proof expression"
    -- 1. If the user gave a direct closed reference (or local requires label), try it first.
    if let .ok pf := ProofElab.reference 128 s.ctx expr then
      if (Check.expect s.ctx pf goal).isOk || (Check.expect s.ctx pf (truth false)).isOk then
        let a ← liftM (Check.checkProofTerm s.ctx pf)
        recordAudit a
        return
    -- 2. Otherwise seed the named module proof / prelude lemma / local fact into Discharger,
    --    then replace the temporary variable with the actual lemma reference and check it.
    if s.ctx.facts.any (·.1 == head) then
      proveAuto label goal
      return
    if let some d := s.checked.proofs.find? (·.header.name == head) then
      unless d.header.typeParams.isEmpty do
        throw s!"{s.fn.name}: {label}: polymorphic unreachable lemma {head} requires explicit arguments"
      let tmp := "#hint_" ++ head
      let ctx' ← liftM (s.ctx.assume tmp d.statement)
      let pf ← match dischargeGoal ctx' goal with
        | .ok h => pure h
        | .error _ =>
          match dischargeGoal ctx' (truth false) with
          | .ok h => pure h
          | .error e => throw s!"{s.fn.name}: {label} (using {head}): {e}"
      let realPf := substHintProof tmp (.lemmaRef head []) pf
      let a ← liftM (Check.checkProofTerm s.ctx realPf)
      recordAudit { floor := a.floor.join d.floor, pending := a.pending || d.pending }
      return
    if let some d := Prelude.lookup head then
      unless d.typeParams.isEmpty do
        throw s!"{s.fn.name}: {label}: polymorphic prelude lemma {head} requires explicit arguments"
      let tmp := "#hint_" ++ head
      let ctx' ← liftM (s.ctx.assume tmp d.statement)
      let pf ← match dischargeGoal ctx' goal with
        | .ok h => pure h
        | .error _ =>
          match dischargeGoal ctx' (truth false) with
          | .ok h => pure h
          | .error e => throw s!"{s.fn.name}: {label} (using {head}): {e}"
      let realPf := substHintProof tmp (.preludeRef head []) pf
      let a ← liftM (Check.checkProofTerm s.ctx realPf)
      recordAudit a
      return
    throw s!"{s.fn.name}: {label}: unknown unreachable proof {head}"

private def sliceCapFor (p : String) : M (String × Term) := do
  let s ← get
  let some capName := s.capOfSlice.lookup p
    | throw s!"{s.fn.name}: no capability mapped to slice {p}"
  let some seqTerm := s.curCaps.lookup capName
    | throw s!"{s.fn.name}: missing current capability term for {capName}"
  return (capName, seqTerm)

private def castWordTerm (castName : String) (targetTy : Ty) (v : Term) : M Term := do
  let srcTy ← liftM v.ty
  if srcTy == targetTy then return v
  return Term.prim castName (.val targetTy) [v]

private def matchCallCaps (callee : Ast.FnDecl) (calleeCF : CheckedFunc)
    (argExprs : List Ast.Expr) (railCaps : Ast.Tokens) : M (List (String × String)) := do
  let s ← get
  let mut mapping : List (String × String) := []
  -- Match slice arguments directly by region.
  for ((_, paramTy), argE) in callee.params.zip argExprs do
    if let .slice r _ := paramTy then
      if let .var argSlice := argE then
        if let some callerCap := s.capOfSlice.lookup argSlice then
          for (calleeCap, c) in calleeCF.snapshots.entry do
            if c.region == r && (mapping.lookup calleeCap).isNone then
              mapping := (calleeCap, callerCap) :: mapping
  -- Match any remaining entry capabilities positionally from the call rail or single caller cap.
  let railNames := (railCaps.filter fun t => t != "," && t != "->")
  let mut remainingCaller := railNames.filter fun n => (s.curCaps.lookup n).isSome
  if remainingCaller.isEmpty then
    remainingCaller := s.curCaps.map Prod.fst
  for (calleeCap, _) in calleeCF.snapshots.entry do
    if (mapping.lookup calleeCap).isNone then
      if let c :: rest := remainingCaller then
        mapping := (calleeCap, c) :: mapping
        remainingCaller := rest
  return mapping

private def isTrue (v : Term) := eqn v (.mk (.ctor "true") (.val .bool) [])

private def comparisonFacts (op : String) (x y : Term) : Res (PropExpr × PropExpr) := do
  let t ← x.ty
  unless t == (← y.ty) && (isUnsignedWord t || (t == .bool && ["==","!="].contains op)) do
    throw "expected like-width integers or Bool equality"
  let nx := toNatTerm x
  let ny := toNatTerm y
  match op with
  | "<"  => return (form "<" nx ny, form "<=" ny nx)
  | "<=" => return (form "<=" nx ny, form "<" ny nx)
  | ">"  => return (form "<" ny nx, form "<=" nx ny)
  | ">=" => return (form "<=" ny nx, form "<" nx ny)
  | "==" => return (eqn x y, neg (eqn x y))
  | "!=" => return (neg (eqn x y), eqn x y)
  | _ => throw s!"expected comparison, got {op}"

private def comparisonValue (facts : PropExpr × PropExpr) : M Term := do
  let b ← bindFreshVar "cmp" .bool
  assumeFresh "cmp_then" (form "->" (isTrue b) facts.1)
  assumeFresh "cmp_else" (form "->" (neg (isTrue b)) facts.2)
  return b

mutual
private partial def evalExpr (e : Ast.Expr) (railCaps : Ast.Tokens := []) : M Term := do
  match e with
  | .var x =>
    let s ← get
    match s.env.lookup x with
    | some v => pure v
    | none =>
      match s.ctx.vars.lookup x with
      | some t => pure (Term.var x t)
      | none => throw s!"{s.fn.name}: unbound variable {x}"
  | .lit n => pure (wordLit .u64 n)
  | .boolLit b => pure (.mk (.ctor (if b then "true" else "false")) (.val .bool) [])
  | .str _ => bindFreshVar "str" (.seq .u8)
  | .get p i =>
    let s ← get
    let (_, seqTerm) ← sliceCapFor p
    let idxTerm ← evalExpr (.var i)
    let .seq elemTy ← liftM seqTerm.ty | throw s!"{s.fn.name}: expected sequence for {p}"
    pure (Term.prim "index" (.val elemTy) [seqTerm, toNatTerm idxTerm])
  | .unary "!" a =>
    let v ← evalExpr a
    let t ← liftM v.ty
    if t == .bool then return Term.prim "!" (.val .bool) [v]
    comparisonValue (← liftM (comparisonFacts "==" v (wordLit t 0)))
  | .unary op _ =>
    let s ← get
    throw s!"{s.fn.name}: unsupported unary op {op}"
  | .bin op a b =>
    let x ← evalExpr a
    let y ← evalExpr b
    if ["<", "<=", ">", ">=", "==", "!="].contains op then
      return ← comparisonValue (← liftM (comparisonFacts op x y))
    let tx ← liftM x.ty
    unless isUnsignedWord tx && tx == (← liftM y.ty) do throw "expected like-width integers"
    if ["+", "-", "*", ">>", "<<"].contains op then return Term.prim op (.val tx) [x, y]
    if ["&", "|", "^"].contains op then return ← bindFreshVar "bit" tx
    throw s!"unsupported runtime operator {op}"
  | .op f .. => throw s!"unsupported data operation in contract: {f}"
  | .call "U64" [a] => castWordTerm "U64" .u64 (← evalExpr a)
  | .call "U32" [a] => castWordTerm "U32" .u32 (← evalExpr a)
  | .call "U16" [a] => castWordTerm "U16" .u16 (← evalExpr a)
  | .call "U8" [a] => castWordTerm "U8" .u8 (← evalExpr a)
  | .call "write_stdout" _ => bindFreshVar "io" .u64
  | .call f args => evalCall f args railCaps

private partial def evalCall (calleeName : String) (args : List Ast.Expr)
    (railCaps : Ast.Tokens) : M Term := do
  let s ← get
  let some callee := s.astMod.funcs.find? (·.name == calleeName)
    | throw s!"{s.fn.name}: unknown callee {calleeName}"
  let some calleeCF := s.checked.funcs.find? (·.name == calleeName)
    | throw s!"{s.fn.name}: missing checked contract for {calleeName}"
  unless args.length == callee.params.length do
    throw s!"{s.fn.name}: arity mismatch calling {calleeName}"
  let mut paramMap : List (String × Term) := []
  for ((pname, pty), argE) in callee.params.zip args do
    if !(pty matches .slice _ _) then
      paramMap := (pname, ← evalExpr argE) :: paramMap
  let capMap ← matchCallCaps callee calleeCF args railCaps
  let s ← get
  let mut calleeEntryCaps : List (String × Term) := []
  for (calleeCap, callerCap) in capMap do
    if let some t := s.curCaps.lookup callerCap then
      calleeEntryCaps := (calleeCap, t) :: calleeEntryCaps
  -- 1. Verify all callee preconditions.
  for (lbl, req) in calleeCF.requires do
    let reqInst ← liftM (instantiate paramMap paramMap calleeEntryCaps calleeEntryCaps none req)
    let tag := if lbl.isEmpty then s!"call {calleeName} requires" else s!"call {calleeName} requires {lbl}"
    proveAuto tag reqInst
  -- 2. Havoc mutable (`Unique`) capabilities passed to the callee, preserving slice lengths.
  let mut calleePostCaps : List (String × Term) := []
  for (calleeCap, callerCap) in capMap do
    let some preTerm := s.curCaps.lookup callerCap | continue
    let isMut := match calleeCF.snapshots.entry.lookup calleeCap with
      | some cap => cap.regime == Regime.unique || cap.regime == Regime.uninit
      | none => false
    if isMut then
      let preTy ← liftM preTerm.ty
      let postTerm ← bindFreshVar ("post_" ++ callerCap) preTy
      if preTy matches .seq _ then
        assumeFresh "len_pres" (eqn (lenTerm postTerm) (lenTerm preTerm))
      modify fun (st : SymState) => { st with curCaps := (callerCap, postTerm) :: st.curCaps }
      calleePostCaps := (calleeCap, postTerm) :: calleePostCaps
    else
      calleePostCaps := (calleeCap, preTerm) :: calleePostCaps
  -- 3. Bind fresh return value (if non-unit).
  let retTy := calleeCF.snapshots.result.getD .unit
  let retTerm ← if retTy == .unit then pure (Term.mk (.ctor "unit") (.val .unit) [])
                else bindFreshVar ("ret_" ++ calleeName) retTy
  -- 4. Assume callee postconditions.
  for ens in calleeCF.ensures do
    let ensInst ← liftM (instantiate paramMap paramMap calleeEntryCaps calleePostCaps (some retTerm) ens)
    assumeFresh ("ens_" ++ calleeName) ensInst
  return retTerm
end

/-- Translate a runtime boolean condition into `(thenProp, elseProp)`.
    For unsigned comparisons, directly emits `Nat` comparisons (`<`, `<=`) so
    both `then` and `else` carry exact total-order facts for `Discharger`. -/
private partial def evalCond : Ast.Expr → M (PropExpr × PropExpr)
  | .unary "!" e => do
    let (t, f) ← evalCond e
    return (f, t)
  | .boolLit true => return (truth true, truth false)
  | .boolLit false => return (truth false, truth true)
  | e => do
    if let .bin op a b := e then
      if ["<", "<=", ">", ">=", "==", "!="].contains op then
        let x ← evalExpr a
        let y ← evalExpr b
        return ← liftM (comparisonFacts op x y)
    let v ← evalExpr e
    let tv ← liftM v.ty
    if tv == .bool then return (isTrue v, neg (isTrue v))
    unless tv == .u64 do throw "expected Bool or U64 condition"
    let p := eqn v (wordLit tv 0)
    return (neg p, p)

private def lookupSiteAnns (cf : CheckedFunc) (path : List Nat) : List CheckedAnnotation :=
  (cf.sites.filter (·.path == path)).map (·.annotation)

private partial def exprCallsMut (astMod : Ast.Module) (checked : CheckedModule)
    (capOfSlice : List (String × String)) (capName : String) : Ast.Expr → Bool
  | .call callee args =>
    let argMut := args.any (exprCallsMut astMod checked capOfSlice capName)
    let callMut := match astMod.funcs.find? (·.name == callee), checked.funcs.find? (·.name == callee) with
      | some fn, some cf =>
        (fn.params.zip args).any fun ((_, pTy), argE) =>
          match pTy, argE with
          | .slice r _, .var argSlice =>
            capOfSlice.lookup argSlice == some capName &&
              cf.snapshots.entry.any fun (_, c) => c.region == r && (c.regime == Regime.unique || c.regime == Regime.uninit)
          | _, _ => false
      | _, _ => false
    argMut || callMut
  | .bin _ a b => exprCallsMut astMod checked capOfSlice capName a ||
                  exprCallsMut astMod checked capOfSlice capName b
  | .unary _ a => exprCallsMut astMod checked capOfSlice capName a
  | _ => false

private partial def stmtsMutateCap (astMod : Ast.Module) (checked : CheckedModule)
    (capOfSlice : List (String × String)) (capName : String) : List Ast.Stmt → Bool
  | [] => false
  | .node cmd _ body :: tail =>
    let here := match cmd with
      | .store p _ e => capOfSlice.lookup p == some capName ||
                        exprCallsMut astMod checked capOfSlice capName e
      | .bind _ e | .eval e | .test e | .inspect e =>
        exprCallsMut astMod checked capOfSlice capName e
      | .ret es | .next es => es.any (exprCallsMut astMod checked capOfSlice capName)
      | .loop xs => xs.any fun (_, e) => exprCallsMut astMod checked capOfSlice capName e
      | .narrow _ e _ => exprCallsMut astMod checked capOfSlice capName e
      | _ => false
    here || stmtsMutateCap astMod checked capOfSlice capName body ||
            stmtsMutateCap astMod checked capOfSlice capName tail

private partial def verifyStmts (path : List Nat) (ss : List Ast.Stmt) : M Unit := do
  match ss with
  | [] => throw "expected return or continue"
  | .node cmd rail body :: tail =>
    match cmd with
    | .ret .. | .next .. | .loop .. | .inspect .. =>
      unless tail.isEmpty do throw "statement after terminator"
    | _ => pure ()
    let idx := path.getLastD 0
    match cmd with
    | .bind [(x, _)] e =>
      let v ← evalExpr e rail.cap
      modify fun s => { s with env := (x, v) :: s.env }
      verifyStmts (path.dropLast ++ [idx + 1]) tail
    | .store p i e =>
      let v ← evalExpr e rail.cap
      let idxTerm ← evalExpr (.var i)
      let (capName, oldSeq) ← sliceCapFor p
      let newSeq := Term.prim "set" oldSeq.kind [oldSeq, toNatTerm idxTerm, v]
      modify fun s => { s with curCaps := (capName, newSeq) :: s.curCaps }
      verifyStmts (path.dropLast ++ [idx + 1]) tail
    | .eval (.call "free_u32_buf" [.var _]) =>
      verifyStmts (path.dropLast ++ [idx + 1]) tail
    | .eval e =>
      discard <| evalExpr e rail.cap
      verifyStmts (path.dropLast ++ [idx + 1]) tail
    | .ret optE =>
      let retTerm ← match optE with
        | [e] => do pure (some (← evalExpr e rail.cap))
        | [] => pure none
        | _ => throw "multi-value postconditions require tuple reasoning"
      let s ← get
      for ens in s.cf.ensures do
        let goal ← liftM (instantiate s.entryVars s.env s.entryCaps s.curCaps retTerm ens)
        proveAuto "postcondition (ensures)" goal
    | .narrow (i, _) cur p =>
      let curTerm ← evalExpr cur
      let (_, seqTerm) ← sliceCapFor p
      let inBounds := form "<" (toNatTerm curTerm) (lenTerm seqTerm)
      let saved ← get
      -- Then branch: in-bounds index narrowed.
      assumeFresh "idx" inBounds
      modify fun s => { s with env := (i, curTerm) :: s.env }
      verifyStmts (path ++ [0]) body
      let afterThen ← get
      -- Else branch: out-of-bounds.
      set { saved with floor := afterThen.floor, pending := afterThen.pending,
                       vcsChecked := afterThen.vcsChecked, freshId := afterThen.freshId }
      assumeFresh "oob" (neg inBounds)
      match tail with
      | [.node .otherwise elseRail elseBody] =>
        let elseAnns := lookupSiteAnns saved.cf (path.dropLast ++ [idx + 1])
        match elseAnns.findSome? fun a => match a with | .unreachable r => some r | _ => none with
        | some reason => proveDeadArm "unreachable check_index arm" reason inBounds
        | none =>
          if elseRail.spec.any (fun a => a matches .unreachable _) then
            throw s!"{saved.fn.name}: missing checked unreachable site"
          verifyStmts (path.dropLast ++ [idx + 1, 0]) elseBody
      | _ =>
        verifyStmts (path.dropLast ++ [idx + 1]) tail
    | .test cond =>
      let (thenProp, elseProp) ← evalCond cond
      let saved ← get
      -- Then branch
      assumeFresh "branch" thenProp
      verifyStmts (path ++ [0]) body
      let afterThen ← get
      -- Else branch
      set { saved with floor := afterThen.floor, pending := afterThen.pending,
                       vcsChecked := afterThen.vcsChecked, freshId := afterThen.freshId }
      assumeFresh "else" elseProp
      match tail with
      | [.node .otherwise _ elseBody] =>
        let elseAnns := lookupSiteAnns saved.cf (path.dropLast ++ [idx + 1])
        match elseAnns.findSome? fun a => match a with | .unreachable r => some r | _ => none with
        | some reason => proveDeadArm "unreachable else arm" reason thenProp
        | none => verifyStmts (path.dropLast ++ [idx + 1, 0]) elseBody
      | _ =>
        verifyStmts (path.dropLast ++ [idx + 1]) tail
    | .loop args =>
      let s ← get
      let anns := lookupSiteAnns s.cf path
      let invExprs := anns.filterMap fun a => match a with | .invariant p => some p | _ => none
      let decExpr := anns.findSome? fun a => match a with | .decreases d => some d | _ => none
      let initVals ← args.mapM fun (_, initE) => evalExpr initE
      let paramNames := args.map (·.1.1)
      let entryEnv := paramNames.zip initVals ++ s.env
      -- 1. Check loop invariant at loop entry.
      let s ← get
      for inv in invExprs do
        let goal ← liftM (instantiate s.entryVars entryEnv s.entryCaps s.curCaps none inv)
        proveAuto "loop invariant entry" goal
      -- 2. Create fresh inductive state for loop header vars and mutable capabilities.
      let mut loopHeaderVars : List (String × Term) := []
      for (name, initV) in paramNames.zip initVals do
        let t ← liftM initV.ty
        let v ← bindFreshVar ("loop_" ++ name) t
        loopHeaderVars := (name, v) :: loopHeaderVars
      let mut loopCaps := s.curCaps
      let mut mutCapNames : List String := []
      for (capName, preTerm) in s.curCaps do
        let isMut := (match s.capDefs.lookup capName with
          | some cap => cap.regime == .unique || cap.regime == .uninit
          | none => true) && stmtsMutateCap s.astMod s.checked s.capOfSlice capName body
        if isMut && !mutCapNames.contains capName then
          let preTy ← liftM preTerm.ty
          let freshCap ← bindFreshVar ("loop_" ++ capName) preTy
          if preTy matches .seq _ then
            assumeFresh "loop_len" (eqn (lenTerm freshCap) (lenTerm preTerm))
          loopCaps := (capName, freshCap) :: loopCaps
          mutCapNames := capName :: mutCapNames
      let loopEnv := loopHeaderVars ++ s.env
      modify fun st => { st with env := loopEnv, curCaps := loopCaps }
      -- 3. Assume loop invariants at the start of an arbitrary iteration.
      let st ← get
      for inv in invExprs do
        let invInst ← liftM (instantiate st.entryVars loopEnv st.entryCaps loopCaps none inv)
        assumeFresh "inv" invInst
      let entryMeasure ← match decExpr with
        | some d =>
          let st ← get
          let m0 ← liftM (instantiate st.entryVars loopEnv st.entryCaps loopCaps none d)
          pure (some m0)
        | none => pure none
      let frame : LoopFrame := {
        invExprs, decExpr, entryMeasure, paramNames,
        loopEnv := s.env, loopCaps, mutCapNames
      }
      modify fun st => { st with activeLoop := some frame }
      verifyStmts (path ++ [0]) body
    | .next nextArgs =>
      let s ← get
      let some frame := s.activeLoop
        | throw s!"{s.fn.name}: continue outside loop"
      unless nextArgs.length == frame.paramNames.length do
        throw s!"{s.fn.name}: continue arity mismatch"
      let nextVals ← nextArgs.mapM (evalExpr ·)
      let nextEnv := frame.paramNames.zip nextVals ++ frame.loopEnv
      let s ← get
      -- 1. Check loop invariant preservation.
      for inv in frame.invExprs do
        let goal ← liftM (instantiate s.entryVars nextEnv s.entryCaps s.curCaps none inv)
        proveAuto "loop invariant preservation" goal
      -- 2. Check decreases measure strictly decreases (and is non-negative for Int).
      if let (some d, some m0) := (frame.decExpr, frame.entryMeasure) then
        let m1 ← liftM (instantiate s.entryVars nextEnv s.entryCaps s.curCaps none d)
        let mt ← liftM m0.ty
        if mt == .int then
          let zeroInt := Term.mk (.lit 0) (.val .int) []
          proveAuto "decreases non-negative" (form "<=" zeroInt m0)
          proveAuto "loop decreases" (form "<" m1 m0)
        else if isUnsignedWord mt then
          proveAuto "loop decreases" (form "<" (toNatTerm m1) (toNatTerm m0))
        else
          proveAuto "loop decreases" (form "<" m1 m0)
    | .inspect (.call "alloc_u32_buf" [sizeE]) =>
      unless body.length == 2 && body.any (· matches .node (.arm "None" [] []) ..) &&
          body.any (· matches .node (.arm "Some" [] [(_,none)]) ..) do throw "expected exactly None and Some(p)"
      let sizeVal ← evalExpr sizeE
      let saved ← get
      for (arm, armIdx) in body.zipIdx do
        set { saved with floor := (← get).floor, pending := (← get).pending,
                         vcsChecked := (← get).vcsChecked, freshId := (← get).freshId }
        match arm with
        | .node (.arm "None" [] []) _ noBody =>
          verifyStmts (path ++ [armIdx, 0]) noBody
        | .node (.arm "Some" [] [(p,none)]) sr yesBody =>
          let [_, ",", m] := sr.cap
            | throw s!"{saved.fn.name}: expected # base, mem on Some({p})"
          let mVar ← bindFreshVar m (.seq .u32)
          -- Zero-init buffer postconditions guaranteed by Lower.zeroInit:
          assumeFresh "alloc_len" (eqn (lenTerm mVar) (toNatTerm sizeVal))
          let iB := Term.mk (.bound 0) (.val .nat) []
          let zeroInitProp := quant true .nat (form "->"
            (form "<" iB (lenTerm mVar))
            (eqn (toNatTerm (Term.prim "index" (.val .u32) [mVar, iB])) (lit 0)))
          assumeFresh "alloc_zero" zeroInitProp
          modify fun st => {
            st with
            capOfSlice := (p, m) :: st.capOfSlice
            curCaps := (m, mVar) :: st.curCaps
            entryCaps := (m, mVar) :: st.entryCaps
            capDefs := (m, ⟨.unique, .seq .u32, p⟩) :: st.capDefs
          }
          verifyStmts (path ++ [armIdx, 0]) yesBody
        | _ => throw s!"{saved.fn.name}: expected None/Some arms on alloc_u32_buf"
    | .bind .. | .otherwise | .arm .. | .inspect _ =>
      throw s!"{ (← get).fn.name }: unexpected statement form in FuncVC"

private def isRuntimeHandle : Ty → Bool
  | .data n _ => n.startsWith "Slice@" || n.startsWith "Ptr@"
  | _ => false

private def verifyFunc (astMod : Ast.Module) (checked : CheckedModule)
    (fn : Ast.FnDecl) (cf : CheckedFunc) : Res AuditResult := do
  let mut ctx : Context := { globals := checked }
  let mut entryVars : List (String × Term) := []
  for (x, t) in cf.snapshots.inputs do
    if !isRuntimeHandle t then
      ctx ← ctx.bindVar x t
      entryVars := (x, Term.var x t) :: entryVars
  let mut entryCaps : List (String × Term) := []
  for (m, cap) in cf.snapshots.entry do
    let sym := "#entry_" ++ m
    ctx ← ctx.bindVar sym cap.ty
    entryCaps := (m, Term.var sym cap.ty) :: entryCaps
  let mut capOfSlice : List (String × String) := []
  for (p, ty) in fn.params do
    if let .slice r _ := ty then
      for (m, cap) in cf.snapshots.entry do
        if cap.region == r then
          capOfSlice := (p, m) :: capOfSlice
  let init : SymState := {
    astMod, checked, fn, cf, ctx,
    entryVars, env := entryVars,
    entryCaps, curCaps := entryCaps,
    capOfSlice, capDefs := cf.snapshots.entry
  }
  let (_, finalState) ← (do
    for ((lbl, req), i) in cf.requires.zipIdx do
      let lbl : String := lbl
      let reqInst ← liftM (instantiate entryVars entryVars entryCaps entryCaps none req)
      let name := if lbl.isEmpty then s!"#req_{i}" else lbl
      assumeFact name reqInst
    verifyStmts [0] fn.body
  ).run init
  return ⟨finalState.floor, finalState.pending, finalState.vcsChecked⟩

private def calls : Ast.Expr → List String
  | .call f args => f :: args.flatMap calls
  | .bin _ a b => calls a ++ calls b
  | .unary _ a => calls a
  | _ => []

private def callees : Ast.Stmt → List String
  | .node cmd _ body => cmd.expressions.flatMap calls ++ body.flatMap callees

/-- Repeatedly remove functions whose callees have already been checked
    for cycles. A nonempty fixed point contains a recursive component. -/
private def checkAcyclic (fs : List Ast.FnDecl) : Res Unit := do
  let mut graph := fs.map fun f => (f.name, f.body.flatMap callees)
  if (graph.map Prod.fst).eraseDups.length != fs.length then throw "duplicate runtime function"
  for _ in fs do
    let names := graph.map Prod.fst
    let rest := graph.filter fun (_, cs) => cs.any names.contains
    if rest.isEmpty then return
    if rest.length == graph.length then throw s!"runtime recursion involving {names}"
    graph := rest

/-- Verify every function in `astMod` against its contracts, invariants,
    `decreases` measures, and `unreachable by` justifications. -/
def verifyModule (astMod : Ast.Module) (checked : CheckedModule) : Res AuditResult := do
  checkAcyclic astMod.funcs
  if astMod.isData then
    if astMod.funcs.isEmpty then
      let (_,p) ← Data.declarations astMod 0
      let some env := LambekSpec.Verify.index p | throw "invalid declaration index"
      unless LambekSpec.Verify.schemaOK env && LambekSpec.Verify.packsOK env &&
          p.sigs.all (LambekSpec.Verify.validSig env ·.2) &&
          p.externs.all (LambekSpec.Verify.validSig env ·.sig) &&
          p.statics.all (LambekSpec.Verify.staticOK env) do throw "invalid LIR declarations"
    else discard (Data.program astMod 0)
    if Check.lirOnly astMod then return {}
  let mut floor := PolicyFloor.none
  let mut pending := 0
  let mut vcsChecked := 0
  for fn in astMod.funcs do
    let some cf := checked.funcs.find? (·.name == fn.name)
      | throw s!"FuncVC: missing checked function {fn.name}"
    let res ← verifyFunc astMod checked fn cf
    floor := floor.join res.floor
    pending := pending + res.pending
    vcsChecked := vcsChecked + res.vcsChecked
  return ⟨floor, pending, vcsChecked⟩

end LambekLang.PSTT.FuncVC
