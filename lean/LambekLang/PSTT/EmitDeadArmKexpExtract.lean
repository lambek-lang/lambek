import LambekLang.Lower
import LambekLang.PSTT.FuncVC
import LambekProof.VCGenReplay

namespace LambekLang.PSTT.EmitDeadArmKexp
open LambekSpec LambekProof VCGenReplay VCGen

-- VCGen.Store.sub assigns the active view and its readable frontier to
-- abstract buffers 0 and 1. These are independent of SSA numbering.
def size := AExpr.bufLen 0
def front := AExpr.bufLen 1
def forest := ForestChaseVC.validForest 0
private def word (i : VReg) := AExpr.u64Trunc (.var i)

def numeral (x : AExpr) : Option Nat := do
  guard (x.bufFree && need x == 0)
  return x.eval ⟨fun _ => 0,fun _ => ⟨0,fun _ => 0⟩⟩

/- Predict the continuations for the branch forms used here. The equality
in walkFork/walkPack checks these predictions against branches and route. -/
def legs (b : Block) (x : Store) (ps : List APred) (test : NarrowCond) :
    Option (Leg × Option Leg) := do
  let pair := fun y p z q => (Leg.live 0 y (p::ps),some (Leg.live 1 z (q::ps)))
  let put := fun d v => {x with regs := x.regs.putV d v}
  match test with
  | .brSwitch r 1 =>
    let a ← x.regs.read r
    let t := AExpr.ite (.le a (.const 1)) a (.const 1)
    return (.live 1 x (.eq t (.const 1)::ps),some (.live 0 x (.eq t (.const 0)::ps)))
  | .brLt r n d =>
    let v ← x.regs.scalar r
    let p := APred.lt (.u64Trunc v) (← x.regs.read n)
    let other := if want b.ctx.plan b.id test 1 then Leg.live 1 x (.not p::ps)
      else .dead ⟨ps,.not (.not p)⟩
    return (.live 0 (put d (.scalar v)) (p::ps),some other)
  | .brNz r d =>
    let v ← x.regs.scalar r
    let p := APred.ne (.u64Trunc v) (.const 0)
    let dst := match ← b.slots.valTy r with | .len .. => Val.ghost | _ => .scalar v
    return pair (put d dst) p x (.not p)
  | .brDivLen r stride d =>
    let a ← x.regs.read r
    let p := APred.eq (.modConst a stride) (.const 0)
    return pair (put d (.scalar (.divConst a stride))) p x (.not p)
  | .brUnconsLen r _ eq one tail =>
    let a ← x.regs.read r
    let z := (put one .ghost).regs.putV tail (.scalar (.sub a (.const 1)))
    return pair (put eq .ghost) (.eq a (.const 0)) {x with regs := z} (.ne a (.const 0))
  | .brAllocCell size _ _ _ _ _ len r al .. =>
    let a ← x.regs.read size
    let regs := ((put len (.scalar a)).regs.putV r (.pointer 1 (.const 0))).putV al .ghost
    return pair ⟨regs,.cell .u8 (.zero a) (.const 0)⟩ .tt x .tt
  | .brOpenPack pid _ _ _ slots _ specs =>
    let .nicheNull j := (← b.ctx.prog.packs.lookup? pid).disc | none
    let i ← niche (← x.regs.get (← listGet slots j))
    let spec ← listGet specs i
    let ed ← unpackEdit x slots spec.valDsts spec.zeroWitDsts
    return (.live i ed.toStore (.tt::ps),none)
  | _ => none

/-- Interpret the entry prefix at the actual allocation path. The size
equation is a candidate invariant and must be proved on the initial edge. -/
private def atLoop (b : Block) : List Nat → Expr → Store → Option Store
  | [],.loop ..,x => some x
  | 0::path,.step op k,x => do
    atLoop b path k (← instr b.ctx.prog b.slots x op).toStore
  | 1::path,.jp _ _ _ _ _ k,x => atLoop b path k x
  | i::path,.branch test arms,x => do
    let (a,c) ← legs b x [] test
    for leg in a :: c.toList do
      if let .live j y _ := leg then
        if j == i then return ← atLoop b path (← listGet arms i) y
    none
  | _,_,_ => none

private def all : List APred → APred
  | [] => .tt
  | [p] => p
  | p::ps => .and p (all ps)

private def initialization (b : Block) (fn : Func) (loop : LowerLoop) (z : ZeroInit) :
    Option APred := do
  let x ← atLoop b loop.path fn.body VCGen.start
  let .pointer _ (.const 0) ← x.regs.get z.buf | none
  let k ← numeral (← x.regs.read z.len)
  guard (k > 0 && loop.headers == [z.counter,z.remaining])
  return all [.eq size (.const k),.eq (word z.len) size,
    .eq (.add (word z.counter) (word z.remaining)) size,.eq front (word z.counter),forest]

private structure Bindings where
  inputs : List (String × VReg)
  locals : List (String × VReg)
  result : Option VReg := none
  entry : Bool := false

private def scalar (b : Bindings) : Term → Res AExpr
  | .mk (.prim "Nat") _ [x] => scalar b x
  | .mk (.prim "U64") _ [x] => return .u64Trunc (← scalar b x)
  | .mk (.prim "U32") _ [x] => return .u32Trunc (← scalar b x)
  | .mk (.lit n) _ [] => return .const n
  | .mk (.var "result") _ [] => do
    let some r := b.result | throw "no scalar result"
    return word r
  | .mk (.var x) _ [] => do
    let some i := b.locals.lookup x | throw s!"no register for {x}"
    return word i
  | .mk (.input x) _ [] => do
    let some i := b.inputs.lookup x | throw s!"no parameter for {x}"
    return word i
  -- A fixed-length slice has the same length at entry and at every use.
  | .mk (.prim "len") _ [.mk (.snapshot _ _ false) _ []] => pure size
  | .mk (.prim "+") _ [x, y] => return .add (← scalar b x) (← scalar b y)
  | .mk (.prim "-") _ [x, y] => return .sub (← scalar b x) (← scalar b y)
  | .mk (.prim "*") _ [x, y] => return .mul (← scalar b x) (← scalar b y)
  | .mk (.prim "/") _ [x, .mk (.lit k) _ []] => return .divConst (← scalar b x) k
  | .mk (.prim "%") _ [x, .mk (.lit k) _ []] => return .modConst (← scalar b x) k
  | .mk (.prim ">>") _ [x, .mk (.lit 1) _ []]
  | .mk (.prim ">>") _ [x, .mk (.prim "U64") _ [.mk (.lit 1) _ []]] =>
    return .divConst (← scalar b x) 2
  | _ => throw "unsupported contract scalar"

/-- Recognize the unfolded bounded predicate, including its binder and
snapshot. A declaration spelling alone never authorizes a buffer fact. -/
private def isForest (b : Bindings) : Term → Bool
  | .mk (.quant true .nat) _ [.mk (.prim "->") _
      [.mk (.prim "<") _ [i,n],.mk (.prim "<") _
        [.mk (.prim "Nat") _ [.mk (.prim "index") _ [s,j]],m]]] =>
    match n,s with
    | .mk (.prim "len") _ [t],.mk (.snapshot _ old false) _ [] =>
      b.entry == old && s == t && m == n && i == j && i == .mk (.bound 0) (.val .nat) []
    | _,_ => false
  | _ => false

private def predicates (b : Bindings) : Term → Res (List APred)
  | .mk (.prim "&&") _ [a,c] => return (← predicates b a) ++ (← predicates b c)
  | .mk (.prim "true") _ [] => return []
  | .mk (.prim "->") _ [a, .mk (.prim "false") _ []] => do
    match ← predicates b a with
    | [p] => return [.not p]
    | _ => throw "unsupported negated predicate"
  | .mk (.prim op) _ [a,c] => do
    let x ← scalar b a
    let y ← scalar b c
    match op with
    | "==" => return [.eq x y]
    | "!=" => return [.ne x y]
    | "<" => return [.lt x y]
    | "<=" => return [.le x y]
    | ">" => return [.lt y x]
    | ">=" => return [.le y x]
    | _ => throw s!"unsupported relation {op}"
  | p => if isForest b p then pure [forest] else throw "unsupported contract predicate"

private def translate (c : PSTT.Context) (b : Bindings) (ps : List Term) : Res (List APred) := do
  return (← ps.mapM fun t => do predicates b (← reduce c 128 t)).flatten

private def loopFacts (c : PSTT.Context) (f : CheckedFunc) (l : LowerLoop)
    (vs : ValPorts) (b : Bindings) : Res (List APred) := do
  let mut ctx := { c with
    vars := f.snapshots.inputs,
    snapshots := some { f.snapshots with current := f.snapshots.entry, result := none, allowOld := true } }
  for (x,i) in l.bindings do
    let ty ← match vs.lookup i with
      | some (.bits (.int .u64)) => pure Ty.u64
      | some (.bits (.int .u32)) => pure Ty.u32
      | _ => throw s!"unsupported loop binding {x}"
    ctx := {ctx with vars := (x,ty) :: ctx.vars}
  let mut ps := []
  for a in l.spec do
    if let .invariant p := a then ps := (← propExpr ctx p) :: ps
  translate c { b with locals := l.bindings ++ b.locals } ps.reverse

private def writes : Expr → Bool
  | .step (.mem (.store ..)) _ => true
  | .step _ k | .loop _ _ _ _ _ _ k | .call _ _ _ _ _ _ _ k => writes k
  | .branch _ arms => arms.any writes
  | .jp _ _ _ _ a b => writes a || writes b
  | _ => false

private def functionAnns (c : PSTT.Context) (fn : Func) (lf : LowerFunc) (f : CheckedFunc) :
    Res (FnSpecAnn × List LoopInvAnn) := do
  let b : Bindings := ⟨lf.params,lf.params,none,false⟩
  let req ← translate c {b with entry := true} (f.requires.map Prod.snd)
  let ens ← translate c {b with result := some fn.numVals} f.ensures
  let mut pre := req
  let mut post := ens
  let mut bufs := []
  let mut frame := []
  for (x,len) in lf.sliceLengths do
    let some ptr := lf.params.lookup x | throw "unknown slice parameter"
    bufs := [BufSpec.mk 0 ptr len]
    let ready : List APred := [.eq (word len) size,.eq front size]
    pre := ready ++ pre
    post := ready ++ post ++ req.filter (fun p => p == forest || p matches .eq _ (.bufLen 0))
    -- VCGen.returnFacts can retain this scalar equality across a call.
    for p in req do
      if let .eq a (.bufLen 0) := p then frame := APred.eq a (word len) :: frame
  let mut invs := #[]
  for l in lf.loops do
    let some (.loop _ _ _ vs ..) := subtree l.path fn.body | throw "invalid loop path"
    unless vs.map Prod.fst == l.headers do throw "loop header mismatch"
    let ps ← loopFacts c f l vs b
    -- Retain scalar bounds across calls that can mutate the buffer.
    let mut loopFrame := frame
    for (_,len) in lf.sliceLengths do
      for p in ps do
        match p with
        | .le a (.bufLen 0) => if a.bufFree then loopFrame := .le a (word len) :: loopFrame
        | .lt a (.bufLen 0) => if a.bufFree then loopFrame := .lt a (word len) :: loopFrame
        | _ => pure ()
    let inv := all (pre ++ ps).eraseDups
    let inv := if loopFrame.isEmpty then inv else .and inv (all loopFrame)
    invs := invs.push (LoopInvAnn.mk fn.id l.path inv [])
  return (⟨fn.id,all pre.eraseDups,all post.eraseDups,bufs⟩,invs.toList)

def extract (m : Ast.Module) (entry : String) (opt : Bool) :
    Res (VCGen.Context × LambekText.DebugNames × Plan × List ArithVC) := do
  let checked ← dischargeModule (← checkModule m)
  if checked.proofs.any (fun d => d.pending || d.external.isSome) then throw "open module proof"
  let audit ← FuncVC.verifyModule m checked
  if audit.pending != 0 then throw "open function VC"
  let (p,names,info) ← lowerWithSpecMap m entry opt
  let some types := RawProgTypes.build p | throw "slot collection failed"
  let mut plan := #[]
  let mut specs := #[]
  let mut loops := #[]
  for lf in info.funcs do
    let some fn := p.lookupFunc? lf.funcId | throw "missing function"
    let some f := checked.funcs.find? (·.name == lf.name) | throw "missing contract"
    for s in lf.sites do
      let some (.branch test _) := subtree s.path fn.body | throw "invalid branch path"
      plan := plan.push (DeadArmEntry.mk fn.id s.path test s.liveArm)
    if fn.id == p.main then
      unless f.requires.isEmpty && f.ensures.isEmpty do throw "entry must have no contract"
      let some slots := types.get fn.id | throw "missing entry layout"
      let b : Block := ⟨⟨p,types,[],{}⟩,fn.id,slots,0,halt⟩
      for l in lf.loops do
        let some z := l.zeroInit | throw "unsupported entry loop"
        let some inv := initialization b fn l z | throw "cannot derive allocation invariant"
        loops := loops.push (LoopInvAnn.mk fn.id l.path inv [])
    else if !fn.paramVals.isEmpty || !f.requires.isEmpty || !f.ensures.isEmpty || !lf.sites.isEmpty then
      let (spec,invs) ← functionAnns {globals := checked} fn lf f
      specs := specs.push spec
      loops := loops ++ invs.toArray
  if plan.isEmpty then throw "no dead arms"
  let ctx : VCGen.Context := ⟨p,types,plan.toList,⟨specs.toList,loops.toList⟩⟩
  let some vcs := checkDeadArmVCs p types ctx.plan ctx.ann | throw "VCGen rejected program"
  return (ctx,names,info.plan,vcs)

end LambekLang.PSTT.EmitDeadArmKexp
