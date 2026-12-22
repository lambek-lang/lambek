import LambekSpec.Passes.StructOpt

/-! A proposal is scoped to one function. Values are substituted in the original
SSA namespaces, then numbered once in verifier order. Only the validator may
accept a change to a program. -/
namespace LambekSpec.Passes.MemOptConc
open StructOpt

structure Read where
  ptr : Nat
  cap : Nat
  result : Nat

structure Package where
  pid : Nat
  arm : Nat
  witnesses : ExistsWits
  tag : Option Nat
  slots : List Nat
  token : Option Nat
  vals : List Nat
  zeros : List Nat
  caps : List Nat

structure Facts where
  wires : Wires := {}
  -- Immutable loads survive transfers. Only the most recent exclusive
  -- store can survive, since every store first invalidates earlier writes.
  reads : Verify.Table (Nat × Sub) := .nil
  write : Option Read := none
  packs : Verify.Table Package := .nil
  features : List (IsaFeat × Option Nat) := []
  witnesses : Verify.Table (List Nat) := .nil
  tests : Verify.Table (Verify.Table (Option Nat)) := .nil
  clean : Registers := .nil
  probeBase : Option Nat := none

def immutable (ft : FuncTypes) (r c : Nat) : Bool :=
  match ft.valTy r, ft.capTy c with
  | some (.ptr (.bits ..) (.cell ..) ..), some (.mem _ _ _ _ (.read .imm))
  | some (.ptr (.bits ..) (.pool ..) ..), some (.poolCap _ .imm (.ro _)) => true
  | _, _ => false

def exclusive (ft : FuncTypes) (r c : Nat) : Bool :=
  match ft.valTy r, ft.capTy c with
  | some (.ptr (.bits ..) (.cell ..) ..), some (.mem _ _ _ _ (.read (.share .one))) => true
  | _, _ => false

def Facts.bind (s : Facts) (ft : FuncTypes) (vs cs : List Nat) : Facts :=
  let ws := vs.foldr (fun r t =>
    let add (k : Nat) := t.put k (r::(t.get k).getD [])
    match ft.valTy r with
    | some (.align c ..) => add (2*c)
    | some (.ltPos l _) => add (2*l.baseVar+1)
    | _ => t) s.witnesses
  let fs := cs.filterMap fun c => match ft.capTy c with
    | some (.feat isa) => some (isa,some c)
    | _ => none
  {s with witnesses := ws, features := fs ++ s.features}

def Facts.consume (s : Facts) (cs : List Nat) : Facts :=
  if cs.isEmpty then s else
  {s with
    write := s.write.filter fun a => !cs.contains a.cap
    features := s.features.filter fun a => !a.2.any cs.contains}

def Facts.link (s : Facts) (d v : Nat) : Facts :=
  {s with wires := {s.wires with vs := s.wires.vs.put d (s.wires.vMap v)}}

-- A transferred immutable capability may have a fresh SSA number at a
-- join. The paired validator checks the pointer and the new read authority.
def Facts.read (s : Facts) (r c : Nat) (ro := false) : Option Nat := do
  if let some a := s.write then
    if a.ptr == r && a.cap == c then return a.result
  let (latest,byCap) ← s.reads.get r
  if ro then return latest
  byCap.get c

def Facts.remember (s : Facts) (r c v : Nat) (own := false) : Facts :=
  if own then {s with write := some ⟨r,c,v⟩} else
  let byCap := ((s.reads.get r).getD (v,.nil)).2
  {s with reads := s.reads.put r (v,byCap.put c v)}

def Facts.forgetWrites (s : Facts) : Facts :=
  {s with write := none}

def Facts.open (s : Facts) (v k : Nat) (tag : Option Nat) (rs : List Nat) (tok : Option Nat) :
    Option Package := do
  let a ← s.packs.get v
  guard (a.pid == k && decide (a.tag = tag ∧ a.slots = rs ∧ a.token = tok))
  return a

def Facts.unpack (s : Facts) (a : Package) (q : NomQuant) (ds zs cs : List Nat) : Facts :=
  let w := a.witnesses
  let sub : ExistsWits := {
    cells := q.cells.zip (w.cells.map Prod.snd), pools := q.pools.zip (w.pools.map Prod.snd)
    packs := q.packs.zip (w.packs.map Prod.snd), handles := q.handles.zip (w.handles.map Prod.snd)
    pos := q.pos.zip (w.pos.map Prod.snd) }
  let vs := extendSub s.wires.vs (ds.zip a.vals ++ zs.zip a.zeros)
  let cs := extendSub s.wires.cs (cs.zip a.caps)
  {s with wires := {s.wires with vs, cs, σ := Verify.combine s.wires.σ sub}}

-- Stop at a use outside the destructor. In particular, a copyable pack can
-- still escape after an open. Check its continuation before removing the maker.
def hasReg (rs : Registers) (r : Nat) := (rs.get r).isSome

mutual
def escapes (rs : Registers) : Expr → Bool
  | .step i e => (Ports.instr i).reads.any (hasReg rs) || escapes rs e
  | .branch k es => (Ports.narrow k).reads.any (hasReg rs) || escapesArms rs es
  | .jp _ _ _ _ b e => escapes rs b || escapes rs e
  | .loop vs _ _ _ _ _ b => vs.any (hasReg rs) || escapes rs b
  | .threadJoin r _ _ _ _ e => (hasReg rs) r || escapes rs e
  | .call k vs _ _ _ _ _ e =>
    (targetReads k ++ vs).any (hasReg rs) || escapes rs e
  | .tailCall k vs .. => (targetReads k ++ vs).any (hasReg rs)
  | .ret vs .. | .jmp _ vs .. | .contLoop vs .. => vs.any (hasReg rs)
  | .exit r _ => (hasReg rs) r
  | .trap _ => false
def escapesArms (rs : Registers) : List Expr → Bool
  | [] => false
  | e::es => escapes rs e || escapesArms rs es
end

-- For an owned linear pack, Verify.packIn consumes this exact token once.
-- Only the Cartesian tag and slots need a separate escape check.
def consumed (pv : Nat) (tok : Option Nat) (rs : Registers) : Expr → Bool
  | .step (.mem (.openPack _ _ v _ _ c ..)) e =>
    pv == v && tok == c && !escapes rs e
  | .branch (.brOpenPack _ _ v _ _ c _) es => pv == v && tok == c && !escapesArms rs es
  | .step op e => !(Ports.instr op).reads.any (hasReg rs) && consumed pv tok rs e
  | .call k vs _ _ _ _ _ e => !(targetReads k ++ vs).any (hasReg rs) && consumed pv tok rs e
  | .threadJoin i _ _ _ _ e => !(hasReg rs) i && consumed pv tok rs e
  | _ => false

-- Retire facts when a linear input is consumed. In particular a packed
-- feature is no longer available as the source of a dupImm.
def consumedCaps : Instr → List Nat
  | .ghost (.dropImm c) | .ghost (.dupImm c ..) | .ghost (.splitCap c ..)
  | .ghost (.memSplit c ..) | .ghost (.dropMem c _) | .ghost (.emptyMem _ c _)
  | .ghost (.castPosCap _ _ c _) | .ghost (.castMem _ _ _ _ _ c _)
  | .ghost (.uncastMem _ _ (some (c,_))) | .ghost (.promoteAtomic _ _ c ..)
  | .ghost (.deposit _ _ _ c _) | .ghost (.splitFields c ..)
  | .mem (.take _ _ c ..) => [c]
  | .ghost (.joinCap c d _) | .ghost (.joinMem c d _) => [c,d]
  | .ghost (.joinFields _ _ _ cs _ ..) | .ghost (.joinVariant _ _ _ _ _ cs ..)
  | .mem (.mkPack _ _ _ _ _ _ _ _ _ _ cs) => cs
  | _ => []

/-- A write is local to a straight-line prefix. In particular even a write
using a different capability ends the prefix. -/
def preservesWrite : Instr → Bool
  | .pure .. | .ghost (.castPosVal ..) | .ghost (.alignWeaken ..)
  | .ghost (.alignStep ..) | .ghost (.uncastMem _ _ none)
  | .mem (.load ..) | .mem (.mkPack ..) | .mem (.openPack ..)
  | .mem (.splitCut ..) | .mem (.splitIdxPos ..) | .mem (.lenJoin ..)
  | .mem (.lenBytes ..) | .mem (.oneLen ..) | .mem (.zeroLen ..)
  | .mem (.ptrSplit ..) | .mem (.ptrJoin ..) | .mem (.ptrField ..)
  | .mem (.staticPtr ..) | .mem (.mkFnPtr ..) | .mem (.mkClosure ..)
  | .effect (.ioEmit ..) | .effect (.mmioLoad ..) | .effect (.mmioStore ..)
  | .effect (.cpuRelax ..) => true
  | _ => false

def Facts.isClean (s : Facts) (r : Nat) := (s.clean.get r).isSome

def Facts.after (s : Facts) (ft : FuncTypes) (i : Instr) : Facts :=
  let out := Ports.instr i
  let t := (s.consume (consumedCaps i)).bind ft out.vals out.caps
  let t := if preservesWrite i then t else t.forgetWrites
  let clean := match i with
    | .pure _ args _ => args.all s.isClean
    | .ghost (.alignWeaken ..) | .ghost (.alignStep ..) | .mem (.pushStack ..)
    | .mem (.staticPtr ..) | .mem (.mkFnPtr ..) | .effect (.fence ..)
    | .effect (.mmioLoad ..) => true
    | .mem (.load r ..) | .mem (.take r ..) => s.isClean r
    | _ => false
  if clean then {t with clean := mark t.clean out.vals} else t

def action (ft : FuncTypes) (plain : Bool) (s : Facts) (i : Instr) (next : Expr) :
    Option Instr × Facts :=
  let t := s.after ft i
  let keep := some (s.wires.instr i)
  match i with
  | .mem (.load r _ c _ _ [d] none) =>
    match s.read r c (immutable ft r c) with
    | some v => (none,t.link d v)
    | none => (keep, if immutable ft r c then t.remember r c d else t)
  | .mem (.take r _ c k _ _ [d] none) =>
    match s.read r c with
    | some v => (some (.ghost (.dropMem (s.wires.cMap c) k)),t.link d v)
    | none => (keep,t)
  | .mem (.store r _ c _ _ [v]) | .mem (.put r _ _ c _ _ [v] none) =>
    if exclusive ft r c && (plain || (s.isClean r && s.isClean v)) then
      (keep,t.remember r c v true)
    else (keep,t)
  | .mem (.mkPack k _ arm pv w tag rs tok vs zs cs) =>
    if consumed pv tok (mark .nil (tag.toList ++ rs)) next then
      let a : Package := ⟨k,arm,s.wires.wits false w,tag,rs,tok,
        vs.map s.wires.vMap,zs.map s.wires.vMap,cs.map s.wires.cMap⟩
      (none,{t with packs := t.packs.put pv a})
    else (keep,t)
  | .mem (.openPack k _ pv q rs tok ds zs cs) =>
    match s.open pv k none rs tok with
    | some a => (none,t.unpack a q ds zs cs)
    | none => (keep,t)
  | _ => (keep,t)

def testKey : NarrowCond → Option (Nat × Nat × Nat)
  | .brNz r d => some (r,0,d)
  | .brLt r n d => some (r,2*n+1,d)
  | .brLe r n d => some (r,2*n+2,d)
  | _ => none

def arm (ft : FuncTypes) (s : Facts) (k : NarrowCond) (i : Nat) : Facts :=
  let s := s.forgetWrites
  let s := match testKey k with
    | none => s
    | some (r,key,d) =>
      let row := (s.tests.get r).getD .nil
      {s with tests := s.tests.put r (row.put key (if i == 0 then some d else none))}
  match k with
  | .brHasFeat isa c => {s with features := (isa,if i == 0 then some c else none)::s.features}
  | .brAligned _ _ d | .brNz _ d | .brAllocCell _ _ _ _ _ _ _ _ d .. =>
    if i == 0 then s.bind ft [d] [] else s
  | .brSpawn _ _ cs .. => if i == 0 then s.consume cs else s
  | .brOpenPack _ _ _ _ _ _ specs =>
    match listGet specs i with
    | some a => s.bind ft (a.valDsts ++ a.zeroWitDsts) a.capDsts
    | none => s
  | _ => s

structure Fold where
  index : Nat
  facts : Facts
  before : Option Instr := none
  evidence : Option (Nat × Nat × Nat) := none

def select (p : Prog) (ft : FuncTypes) (fresh : Nat) (s : Facts) (k : NarrowCond)
    (es : List Expr) : Option Fold := do
  match k with
  | .brHasFeat isa d =>
    match ← s.features.lookup isa with
    | none => return ⟨1,s,none,none⟩
    | some outer =>
      let name := fresh+d
      let w := {s.wires with cs := s.wires.cs.put outer name}
      return ⟨0,{s with wires := w},some (.ghost (.dupImm (s.wires.cMap outer) name d)),none⟩
  | .brOpenPack k _ pv tag rs tok specs =>
    let a ← s.open pv k tag rs tok
    let spec ← listGet specs a.arm
    return ⟨a.arm,s.unpack a spec.binders spec.valDsts spec.zeroWitDsts spec.capDsts,none,none⟩
  | .brAligned r a d =>
    let .ptr ty (.cell c) l _ ← ft.valTy r | none
    for v in (s.witnesses.get (2*c)).getD [] do
      if let some (.align b x n) := ft.valTy v then
        if b == c && decide (x = l) && n % a == 0 then
          if n == a then return ⟨0,s.link d v,none,s.probeBase.map fun base => (base+d,r,v)⟩
          return ⟨0,s.bind ft [d] [],some (.ghost (.alignWeaken d (s.wires.vMap v) a)),
            s.probeBase.map fun base => (base+d,r,v)⟩
    guard (a == 1 || (ty.align? p.wordWidth p.schema).any fun n => n % a == 0)
    guard (!escapes (mark .nil [d]) (← es.head?))
    return ⟨0,s,none,none⟩
  | _ =>
    let (r,key,d) ← testKey k
    if let some hit := (s.tests.get r).bind (·.get key) then
      return hit.elim ⟨1,s,none,none⟩ (fun w => ⟨0,s.link d w,none,none⟩)
    let .brNz r _ := k | none
    let .len _ l h ← ft.valTy r | none
    let w ← ((s.witnesses.get (2*l.baseVar+1)).getD []).find? fun i => decide (ft.valTy i = some (.ltPos l h))
    return ⟨0,s.link d w,none,s.probeBase.map fun base => (base+d,r,w)⟩

mutual
def backCaps : Expr → List (List Nat)
  | .contLoop _ cs _ => [cs]
  | .step _ e | .threadJoin _ _ _ _ _ e | .call _ _ _ _ _ _ _ e => backCaps e
  | .jp _ _ _ _ b e => backCaps b ++ backCaps e
  | .branch _ es => armCaps es
  | _ => []
def armCaps : List Expr → List (List Nat)
  | [] => []
  | e::es => backCaps e ++ armCaps es
end

def loadHead : Expr → Option MemOp
  | .step (.mem m) _ => some m
  | .step (.pure ..) e | .step (.ghost ..) e => loadHead e
  | _ => none

def hoist (ft : FuncTypes) (s : Facts) (inner : Facts) (vs cs : List Nat)
    (ds : ValPorts) (ts : CapPorts) (body : Expr) : Option (Option Instr × Facts) := do
  let .load r one c targets feat [d] none ← loadHead body | none
  guard (immutable ft r c)
  let inputs := (ds.map Prod.fst).zip vs
  let caps := (ts.map Prod.fst).zip cs
  let (idx,outer) ← (caps.zipIdx.find? fun z => z.1.1 == c).map fun z => (z.2,z.1.2)
  guard ((backCaps body).all fun bs => bs[idx]? == some c)
  if let some (_,i) := ds.zipIdx.find? (fun z => z.1.1 == r) then
    guard ((backs body).all fun bs => bs[i]? == some r)
  let inputs := extendSub .nil inputs
  let caps := extendSub .nil caps
  let ptr := image inputs r
  if let some v := s.read ptr outer true then return (none,inner.remember r c v)
  let w := s.wires
  let instr := w.instr (.mem (.load ptr (image inputs one) outer
    (targets.map (image caps)) (feat.map (image caps)) [d] none))
  return (some instr,inner.remember r c d)

def prepend (op : Option Instr) (e : Expr) : Expr := op.elim e fun i => .step i e

def Facts.header (s : Facts) (ft : FuncTypes) (ds : ValPorts) (ts : CapPorts) : Facts :=
  let fs := s.features.filter fun z => z.2.isNone
  let inner := {s.forgetWrites with features := fs}
  inner.bind ft (ds.map Prod.fst) (ts.map Prod.fst)

def capPorts (w : Wires) (ts : CapPorts) : CapPorts :=
  ts.map fun (c,t) => (c,(w.σ.substCap t).getD t)

/-- The intermediate verifier sees both operands in a dead join body.
The empty port list keeps the ambient values and frames all linear inputs.
The second validated edit removes this join. -/
def evidence (ft : FuncTypes) (w : Wires) (ev : Option (Nat × Nat × Nat)) (next : Expr) : Expr :=
  match ev with
  | none => next
  | some (j,r,v) =>
    match ft.valTy r, ft.valTy v with
    | some a, some b =>
      let i := 2*j
      .jp j [] [] {}
        (.loop [w.vMap r,w.vMap v] [] {} [(i,w.σ.substVal a),(i+1,w.σ.substVal b)] [] {}
          (.contLoop [i,i+1] [] {})) next
    | _,_ => next

mutual
def rewriteAux (p : Prog) (ft : FuncTypes) (plain : Bool) (fresh : Nat) (s : Facts)
    (acc : List StructOpt.SpineFrame) : Expr → Expr
  | .step i e =>
    let (op,t) := action ft plain s i e
    let acc' := match op with | some j => .step j :: acc | none => acc
    rewriteAux p ft plain fresh t acc' e
  | .branch k es =>
    let s := s.forgetWrites
    let out := match select p ft fresh s k es with
      | some fold =>
        let arms := rewriteArms p ft plain fresh fold.facts none 0 es
        evidence ft s.wires fold.evidence <| prepend fold.before ((listGet arms fold.index).getD (.branch k es))
      | none => .branch (s.wires.narrow k) (rewriteArms p ft plain fresh s (some k) 0 es)
    StructOpt.unwindSpine acc out
  | .jp j ds ts q b e =>
    let s := s.forgetWrites
    let w := s.wires
    StructOpt.unwindSpine acc <| .jp j (ds.map fun (r,t) => (r,w.σ.substVal t)) (capPorts w ts) q
      (rewriteAux p ft plain fresh (s.header ft ds ts) [] b) (rewriteAux p ft plain fresh s [] e)
  | .loop vs cs w ds ts q b =>
    let s := s.forgetWrites
    let ρ := s.wires
    let inner := s.header ft ds ts
    let (op,t) := (hoist ft s inner vs cs ds ts b).getD (none,inner)
    StructOpt.unwindSpine acc <| prepend op (.loop (vs.map ρ.vMap) (cs.map ρ.cMap) (ρ.wits false w)
      (ds.map fun (r,v) => (r,ρ.σ.substVal v)) (capPorts ρ ts) q (rewriteAux p ft plain fresh t [] b))
  | .call k vs cs ds ts σ q e =>
    let w := s.wires
    let t := ((s.consume cs).forgetWrites.bind ft ds ts)
    let t := match k with | .extern _ => {t with clean := mark t.clean ds} | _ => t
    rewriteAux p ft plain fresh t
      (.call (w.target k) (vs.map w.vMap) (cs.map w.cMap) ds ts (w.call σ) q :: acc) e
  | .threadJoin r c ds ts q e =>
    let t := s.forgetWrites.bind ft ds ts
    rewriteAux p ft plain fresh {t with clean := mark t.clean ds}
      (.threadJoin (s.wires.vMap r) c ds ts q :: acc) e
  | .jmp j vs cs w =>
    StructOpt.unwindSpine acc (.jmp j (vs.map s.wires.vMap) (cs.map s.wires.cMap) (s.wires.wits false w))
  | .contLoop vs cs w =>
    StructOpt.unwindSpine acc (.contLoop (vs.map s.wires.vMap) (cs.map s.wires.cMap) (s.wires.wits false w))
  | .tailCall k vs cs σ w =>
    StructOpt.unwindSpine acc (.tailCall (s.wires.target k) (vs.map s.wires.vMap)
      (cs.map s.wires.cMap) (s.wires.call σ) (s.wires.wits false w))
  | .ret vs cs w =>
    StructOpt.unwindSpine acc (.ret (vs.map s.wires.vMap) (cs.map s.wires.cMap) (s.wires.wits false w))
  | .exit r c => StructOpt.unwindSpine acc (.exit (s.wires.vMap r) c)
  | .trap c => StructOpt.unwindSpine acc (.trap c)
def rewriteArms (p : Prog) (ft : FuncTypes) (plain : Bool) (fresh : Nat) (s : Facts)
    (k : Option NarrowCond) (i : Nat) : List Expr → List Expr
  | [] => []
  | e::es => rewriteAux p ft plain fresh (k.elim s fun cond => arm ft s cond i) [] e ::
      rewriteArms p ft plain fresh s k (i+1) es
end

def rewrite (p : Prog) (ft : FuncTypes) (plain : Bool) (fresh : Nat) (s : Facts) (e : Expr) : Expr :=
  rewriteAux p ft plain fresh s [] e

def propose (p : Prog) (ft : FuncTypes) (plain : Bool) (f : Func) (probes := false) : Func :=
  let probeBase := if probes then some (1 + (names f.body).joins.foldl max f.numVals) else none
  let s := ({probeBase} : Facts).bind ft (f.paramVals.map Prod.fst) (f.paramCaps.map Prod.fst)
  compact f (rewrite p ft plain f.numCaps s f.body)

def preflight (p : Prog) (env : Verify.Env) (ts : ProgTypes) (plain : Bool) (f : Func) (probes := false) :
    Option Func := do
  let d := propose p (← ts.get f.id) plain f probes
  guard (decide (d.body ≠ f.body))
  let _ ← Verify.checkFunc env d
  return d

def draft (p : Prog) (skipClear : List Nat → Bool := fun _ => false) (probes := false) : Prog :=
  match Verify.index p, collectProgTypes p with
  | some env, some ts =>
    let plain := !p.usesAtomics
    {p with funcs := p.funcs.map fun f =>
      if skipClear [f.id] then f else (preflight p env ts plain f probes).getD f}
  | _,_ => p

end LambekSpec.Passes.MemOptConc
