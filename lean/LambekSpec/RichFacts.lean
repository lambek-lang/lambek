import LambekSpec.ConcStateWf
import LambekProof.CertFacts

/-! Lowering facts indexed by the verifier's original SSA numbers. A pool mode
describes a capability in scope, never a promise about later lifetimes. -/
namespace LambekSpec.RichFacts
open Verify

inductive PtrAliasClass where
  | exclusiveCell (c : CellVar)
  | sharedCell (c : CellVar)
  | staticPool
  | dynamicPool (r : PoolVar) (mode : Option PoolMode)
deriving DecidableEq, Repr

inductive PoolImmutKind where
  | staticEternal
  | reversibleRo (sync : Bool)
  | mutableRw
deriving DecidableEq, Repr

def PtrAliasClass.immutKind : PtrAliasClass → Option PoolImmutKind
  | .staticPool => some .staticEternal
  | .dynamicPool _ (some (.ro sync)) => some (.reversibleRo sync)
  | .dynamicPool _ (some .rw) => some .mutableRw
  | _ => none

structure ValFact where
  ty : ValTy PoolRef
  align : Option Nat
  isNz : Bool
  isDep : Bool
  ptrClass : Option PtrAliasClass
deriving DecidableEq, Repr

structure AtomicFact where
  dst : VReg
  needsAcquireForLLVM : Bool
deriving DecidableEq, Repr

structure FuncFacts where
  id : FuncId
  noaliasParams : List Nat
  nonnullParams : List Nat
  readonlyPoolParams : List Nat
  staticLoadPtrs : List VReg
  roPoolPtrs : List VReg
  depAtomicDsts : List VReg
  nzVals : List VReg
  alignFacts : List (VReg × Nat)
  valFacts : List (VReg × ValFact)
  sigMatchTailCalls : List FuncId
  atomicFacts : List AtomicFact
deriving DecidableEq, Repr

structure ProgFacts where
  solo : Bool
  noAddrObs : Bool
  hasRec : Bool
  funcs : List FuncFacts
deriving DecidableEq, Repr

def ProgFacts.lookupFunc? (pf : ProgFacts) (fid : FuncId) :=
  pf.funcs.find? fun ff => ff.id == fid

variable {P : Type}

/-- Identity of a pointer port in one binder. Borrowed slots participate
in the duplicate check even though only owned slots can be certified. -/
inductive ParamKey where
  | cell (c : CellVar)
  | slot (pv : PackVar) (j : Nat)
deriving DecidableEq

def paramKey : ValTy P → Option ParamKey
  | .ptr _ (.cell c) .. => some (.cell c)
  | .packSlot _ _ pv j .. => some (.slot pv j)
  | _ => none

def uniquePort (vs : List (ValTy P)) (i : Nat) (key : ParamKey) : Bool :=
  vs.zipIdx.all fun (ty,j) => i == j || decide (paramKey ty ≠ some key)

/-- Exactly one whole memory port or an adjacent full prefix and uninitialized
suffix. Base capabilities are separate from the byte permissions. -/
def coversCell (eqP : DecidableEq P) (cs : List (CapTy P)) (t : ElemTy P) (c : CellVar)
    (lo hi : PosExpr) : Bool :=
  letI := eqP
  let ports := cs.filter fun
    | .mem _ d .. => c == d
    | _ => false
  ports.any fun
    | .mem t' c' l mid m =>
      decide (t' = t ∧ c' = c ∧ l = lo) &&
        (decide (ports.length = 1 ∧ mid = hi ∧ (m = .uninit ∨ m = full)) ||
         (decide (ports.length = 2 ∧ m = full) &&
           ports.any fun k => decide (k = .mem t c mid hi .uninit)))
    | _ => false

def unitArm (packs : PackTable) (k : PackId) (linear : Bool) : Option PackArm := do
  let pd ← packs.lookup? k
  guard (pd.disc = .unit ∧ (linear = true → pd.isCopy = false))
  let [a] := pd.arms | none
  return a

def exclusiveAt (packs : PackTable) : Nat → {P : Type} → DecidableEq P →
    List (ValTy P) → List (CapTy P) → Nat → Bool
  | fuel, _, eqP, vs, cs, i =>
    letI := eqP
    match vs[i]? with
    | some (.ptr t (.cell c) lo hi) =>
      uniquePort vs i (.cell c) && coversCell eqP cs t c lo hi
    | some (.packSlot k ps pv j _ .own) =>
      match fuel with
      | 0 => false
      | n+1 =>
        let owners := cs.filter fun
          | .packCap _ _ v => pv == v
          | _ => false
        uniquePort vs i (.slot pv j) && decide (owners = [.packCap k ps pv]) &&
          (unitArm packs k true).any fun a => exclusiveAt packs n inferInstance a.valTypes a.hiddenCaps j
    | _ => false

def isExclusiveCellParam (packs : PackTable) (f : Func) : Nat → Bool :=
  exclusiveAt packs packs.length inferInstance (f.paramVals.map Prod.snd) (f.paramCaps.map Prod.snd)

/-- Only owned slots unconditionally expose their entry. A read-only slot
requires a separate proof that its pool is live. -/
def nonnullTy (packs : PackTable) : Nat → {P : Type} → ValTy P → Bool
  | _, _, .ptr .. => true
  | n+1, _, .packSlot k _ _ j _ .own =>
    (unitArm packs k false).any fun a => a.valTypes[j]?.any (nonnullTy packs n)
  | _, _, _ => false

def isNonnullValTy (packs : PackTable) (fuel : Nat) (t : V) : Bool :=
  nonnullTy packs fuel t

def poolModeAt (cs : CapPorts) (r : PoolVar) : Option PoolMode :=
  cs.findSome? fun
    | (_, .poolCap (.var k) _ mode) => if k == r then some mode else none
    | _ => none

def readonlyParam (f : Func) (i : Nat) : Bool :=
  match f.paramVals[i]? with
  | some (_, .ptr _ (.pool .static _) ..) => true
  | some (_, .ptr _ (.pool (.var r) _) ..) =>
    match poolModeAt f.paramCaps r with
    | some (.ro _) => true
    | _ => false
  | _ => false

/-! A dense type table alone forgets lexical scope. In particular two sibling
arms may reuse a nominal name. Replay the verifier's binding operations and
check only the sparse witness candidates still visible at each definition.
An arm-local brAligned cannot strengthen an outer pointer unconditionally. -/
private structure Candidates where
  aligns : Table ValPorts
  pools : Table CapPorts

private def candidates (ft : FuncTypes) : Candidates :=
  let aligns := ft.vs.zipIdx.foldl (fun (acc : Table ValPorts) (t,v) =>
    match t with
    | .align c .. => acc.put c ((v,t) :: (acc.get c).getD [])
    | _ => acc) .nil
  let pools := ft.cs.zipIdx.foldl (fun (acc : Table CapPorts) (t,k) =>
    match t with
    | .poolCap (.var r) .. => acc.put r ((k,t) :: (acc.get r).getD [])
    | _ => acc) .nil
  ⟨aligns,pools⟩

private structure Hints where
  align : Table VReg := .nil
  mode : Table CapVar := .nil

private def observe (w : Candidates) (x : Ctx) (h : Hints) (v : VReg) : Hints :=
  match x.val v with
  | some (.ptr _ (.cell c) l _) =>
    let best := ((w.aligns.get c).getD []).foldl (fun (b : Option (Nat × VReg)) (u,t) =>
      match t with
      | .align d m a =>
        if decide (c = d ∧ l = m) && b.all (fun z => z.1 < a) && x.isV u t
        then some (a,u) else b
      | _ => b) none
    match best with
    | some (_,u) => {h with align := h.align.put v u}
    | none => h
  | some (.ptr _ (.pool (.var r) _) ..) =>
    match ((w.pools.get r).getD []).find? (fun (k,t) => x.has k t) with
    | some (k,_) => {h with mode := h.mode.put v k}
    | none => h
  | _ => h

mutual
private def scopeWalk (p : Env) (w : Candidates) (h : Hints) (start : Nat)
    (x : Ctx) (e : Expr) : Option (Hints × Ctx) := do
  let h := (List.range' start (x.vs.size - start)).foldl (observe w x) h
  match e with
  | .step i n => scopeWalk p w h x.vs.size (← step p x i) n
  | .call k vs cs ds es σ q n =>
    scopeWalk p w h x.vs.size (← caller p x k vs cs ds es σ q) n
  | .threadJoin _ c vs cs q n =>
    let (.threadHandle _ fn σ,y) ← x.take c | none
    scopeWalk p w h x.vs.size (← outputs y (← child p fn) vs cs σ q) n
  | .jp j vs cs q b n =>
    let tc := if x.names.stackCells.isEmpty then [] else q.cells
    let tp := if x.stackPos.isEmpty then [] else q.pos
    let y ← bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []} vs cs q tc tp
    let (h,y) ← scopeWalk p w h x.vs.size y b
    let joins := x.joins.put j (ports vs cs q tc tp)
    scopeWalk p w h y.vs.size (y.unwind {x.toScope with joins} x.undo) n
  | .loop vs cs σ ds es q b =>
    let tc := σ.cells.filterMap fun (k,c) => if x.names.stackCells.contains c then some k else none
    let tp := σ.pos.filterMap fun (k,e) => if x.stackPos.contains e.baseVar then some k else none
    let t := ports ds es q tc tp
    let y ← complete x t vs cs σ
    scopeWalk p w h x.vs.size (← bindPorts p {y with loop := some t} ds es q tc tp) b
  | .branch cond es =>
    let (y,arms) ← narrow p x es.length cond
    scopeArms p w h (← arms.foldlM reserve y) es arms
  | _ => return (h,x)

private def scopeArms (p : Env) (w : Candidates) (h : Hints) (x : Ctx) :
    List Expr → List Arm → Option (Hints × Ctx)
  | [], [] => some (h,x)
  | e::es, a::arms => do
    let y ← activate x a
    let h := a.vs.foldl (fun acc z => observe w y acc z.1) h
    let (h,y) ← scopeWalk p w h y.vs.size y e
    scopeArms p w h (y.unwind x.toScope x.undo) es arms
  | _, _ => none
end

private def hints (p : Env) (f : Func) (ft : FuncTypes) : Option Hints := do
  let w := candidates ft
  if let (.nil,.nil) := (w.aligns,w.pools) then return {}
  let s ← f.quant.scope?
  let x ← bindPorts p {names := s.addNom .stack 0, nextPack := s.noms.pack.length}
    f.paramVals f.paramCaps {}
  let (h,_) ← scopeWalk p w {} 0 (← x.bindC x.cs.size (.stackTop 0 0)) f.body
  return h

private def alignment (ft : FuncTypes) (h : Hints) (v : VReg) : Option Nat :=
  match ft.valTy v, h.align.get v >>= ft.valTy with
  | some (.ptr _ (.cell c) lo _), some (.align d l a) =>
    if c = d ∧ lo = l then some a else none
  | _, _ => none

private def modeAt (ft : FuncTypes) (h : Hints) (v : VReg) (r : PoolVar) : Option PoolMode :=
  match h.mode.get v >>= ft.capTy with
  | some (.poolCap (.var k) _ m) => if k = r then some m else none
  | _ => none

private def classify (exclusive : List Nat) (f : Func) (ft : FuncTypes) (h : Hints)
    (v : VReg) : V → Option PtrAliasClass
  | .ptr t (.cell c) l u =>
    if exclusive.any (· == v) && decide (f.paramVals[v]? = some (v,.ptr t (.cell c) l u))
    then some (.exclusiveCell c) else some (.sharedCell c)
  | .ptr _ (.pool .static _) .. => some .staticPool
  | .ptr _ (.pool (.var r) _) .. => some (.dynamicPool r (modeAt ft h v r))
  | _ => none

private def valueFact (exclusive : List Nat) (f : Func) (ft : FuncTypes) (h : Hints)
    (v : VReg) : Option (VReg × ValFact) := do
  let t ← ft.valTy v
  return (v,⟨t,alignment ft h v,decide (t = .nz),t.isDep,classify exclusive f ft h v t⟩)

inductive Site where
  | atomic (ds : List VReg)
  | tail (fid : FuncId)
deriving DecidableEq, Repr

def instrSites : Instr → List Site
  | .effect (.atomicLoad _ _ _ _ _ _ _ _ _ ds _)
  | .effect (.atomicCas _ _ _ _ _ _ _ _ _ ds _ _ _ _ _ _) => [.atomic ds]
  | _ => []

mutual
def sites : Expr → List Site
  | .step i n => instrSites i ++ sites n
  | .call _ _ _ _ _ _ _ n | .threadJoin _ _ _ _ _ n | .loop _ _ _ _ _ _ n => sites n
  | .jp _ _ _ _ b n => sites b ++ sites n
  | .branch _ es => armSites es
  | .tailCall (.direct k) .. => [.tail k]
  | _ => []
def armSites : List Expr → List Site
  | [] => []
  | e::es => sites e ++ armSites es
end

def atomicFact (ft : FuncTypes) (v : VReg) : AtomicFact :=
  ⟨v,(ft.valTy v).any ValTy.isDep⟩

def atomicDsts (ss : List Site) := ss.flatMap fun
  | .atomic ds => ds
  | _ => []

/-- Lower proof slots away. Preserve widths and vector shapes. An unresolved
pack representation can only match the very same pack slot. -/
inductive Lowered where
  | bits (rep : BitsRep)
  | ptr
  | pack (k : PackId) (j : Nat)
deriving DecidableEq, Repr

def lowerVal (p : Env) : V → Option Lowered
  | .isOne .. | .ltPos .. | .align .. | .eqPos .. => none
  | .ptr .. | .fnPtr .. | .closure .. | .mmioPtr .. => some .ptr
  | .bits b => some (.bits b)
  | .packSlot k _ _ j .. =>
    match (p.reps.get k >>= fun row => row[j]?).map Slot.rep with
    | some .ptr | some .optPtr => some .ptr
    | some (.word _) => some (.bits (.int p.wordWidth.intWidth))
    | none => some (.pack k j)
  | _ => some (.bits (.int p.wordWidth.intWidth))

def sigMatch (p : Env) (f g : Func) : Bool :=
  decide (f.cc = g.cc ∧
    (f.paramVals.map Prod.snd).filterMap (lowerVal p) =
      (g.paramVals.map Prod.snd).filterMap (lowerVal p) ∧
    f.retVals.filterMap (lowerVal p) = g.retVals.filterMap (lowerVal p))

def staticPtr : Option V → Bool
  | some (.ptr _ (.pool .static _) ..) => true
  | _ => false

def funcFacts (p : Env) (f : Func) (ft : FuncTypes) : FuncFacts :=
  let ids := List.range ft.vs.size
  let params := List.range f.paramVals.length
  let h := (hints p f ft).getD {}
  let exclusive := params.filter (isExclusiveCellParam p.packs f)
  let vals := ids.filterMap (valueFact exclusive f ft h)
  let ss := sites f.body
  let atoms := (atomicDsts ss).map (atomicFact ft)
  { id := f.id
    noaliasParams := exclusive
    nonnullParams := params.filter fun i =>
      f.paramVals[i]?.any fun port => isNonnullValTy p.packs p.packs.length port.2
    readonlyPoolParams := params.filter (readonlyParam f)
    staticLoadPtrs := ids.filter fun v => staticPtr (ft.valTy v)
    roPoolPtrs := vals.filterMap fun (v,z) =>
      match z.ptrClass with
      | some (.dynamicPool _ (some (.ro _))) => some v
      | _ => none
    depAtomicDsts := (atoms.filter AtomicFact.needsAcquireForLLVM).map AtomicFact.dst
    nzVals := ids.filter fun v => decide (ft.valTy v = some .nz)
    alignFacts := vals.filterMap fun (v,z) => z.align.map (v,·)
    valFacts := vals
    sigMatchTailCalls := ss.filterMap fun
      | .tail k => if (p.functions.get k).any (sigMatch p f) then some k else none
      | _ => none
    atomicFacts := atoms }

def programFacts (p : Prog) (env : Env) (types : ProgTypes) : ProgFacts :=
  { solo := !p.usesThreads && !p.usesAtomics
    noAddrObs := !p.usesAddrObs
    hasRec := p.hasRec
    funcs := p.funcs.map fun f => funcFacts env f ((types.get f.id).getD {}) }

def extractProgFacts (p : Prog) : Option ProgFacts := do
  let _ ← (verifyProg p).toOption
  let env ← index p
  let types ← collectProgTypes p
  return programFacts p env types

/-! Verification and lookup. The default type table in the executable map is
unreachable for every function of a successful extraction. -/

theorem extractProgFacts_some_of_verifyProg {p : Prog} (ok : verifyProg p = .ok ()) :
    ∃ pf, extractProgFacts p = some pf := by
  obtain ⟨env,_,idx,_⟩ := checked_program ok
  obtain ⟨ts,col⟩ := verifyProg_collectProgTypes ok
  refine ⟨programFacts p env ts,?_⟩
  unfold extractProgFacts
  rw [ok,idx,col]
  rfl

theorem extracted {p pf} (run : extractProgFacts p = some pf) :
    verifyProg p = .ok () ∧ ∃ env ts, index p = some env ∧ collectProgTypes p = some ts ∧
      pf = programFacts p env ts := by
  unfold extractProgFacts at run
  cases ok : verifyProg p with
  | error msg => rw [ok] at run; cases run
  | ok u =>
    obtain ⟨env,_,idx,_⟩ := checked_program ok
    obtain ⟨ts,col⟩ := verifyProg_collectProgTypes ok
    rw [ok,idx,col] at run
    exact ⟨rfl,env,ts,idx,col,(Option.some.inj run).symm⟩

theorem solo_iff {p pf} (run : extractProgFacts p = some pf) :
    pf.solo = true ↔ p.usesThreads = false ∧ p.usesAtomics = false := by
  obtain ⟨_,env,ts,_,_,rfl⟩ := extracted run
  change (!p.usesThreads && !p.usesAtomics) = true ↔ _
  rw [Bool.and_eq_true_iff, Bool.not_eq_true', Bool.not_eq_true']

theorem noAddrObs_iff {p pf} (run : extractProgFacts p = some pf) :
    pf.noAddrObs = true ↔ p.usesAddrObs = false := by
  obtain ⟨_,env,ts,_,_,rfl⟩ := extracted run
  exact Iff.of_eq (Bool.not_eq_true' _)

theorem lookup_verified {p pf fid ff} (run : extractProgFacts p = some pf)
    (get : pf.lookupFunc? fid = some ff) :
    ∃ env ts f ft x, index p = some env ∧ collectProgTypes p = some ts ∧
      p.lookupFunc? fid = some f ∧ ts.get f.id = some ft ∧ ff = funcFacts env f ft ∧
      ConcInit.EntryCtx env f x ∧ ft.Agrees x ∧ TypeReplay.CheckedExpr env f ft x f.body := by
  obtain ⟨ok,env,ts,idx,col,rfl⟩ := extracted run
  unfold ProgFacts.lookupFunc? programFacts at get
  rw [List.find?_map] at get
  change (p.lookupFunc? fid).map (fun f => funcFacts env f ((ts.get f.id).getD {})) = some ff at get
  cases fn : p.lookupFunc? fid with
  | none => rw [fn] at get; cases get
  | some f =>
    obtain ⟨ft,x,ty,ctx,agree,body,_⟩ :=
      verifyProg_entry_agrees ok col idx (List.mem_of_find?_eq_some fn)
    rw [fn,Option.map_some,ty] at get
    exact ⟨env,ts,f,ft,x,idx,col,rfl,ty,(Option.some.inj get).symm,ctx,agree,body⟩

variable {env : Env} {f : Func} {ft : FuncTypes} {v : VReg}

theorem staticLoadPtrs_are_static (m : v ∈ (funcFacts env f ft).staticLoadPtrs) :
    ∃ t d l r, ft.valTy v = some (.ptr t (.pool .static d) l r) := by
  have h : staticPtr (ft.valTy v) = true := (List.mem_filter.mp m).2
  unfold staticPtr at h
  split at h
  · exact ⟨_,_,_,_,by assumption⟩
  · cases h

theorem nzVals_nonzero (m : v ∈ (funcFacts env f ft).nzVals) :
    ft.valTy v = some .nz :=
  of_decide_eq_true (List.mem_filter.mp m).2

/-- Only live SSA names have a runtime interpretation. -/
theorem nzVals_runtime {p ts h log pools atoms tid frame fid regs cur eff stk a}
    (m : v ∈ (funcFacts env f ft).nzVals)
    (wf : ActivationWf p ts h log pools atoms tid frame fid regs cur eff stk a)
    (ty : ts.get fid = some ft) {t} (live : a.ctx.val v = some t) :
    ∃ n, regs.find? v = some (.word n) ∧ n.toNat ≠ 0 := by
  obtain ⟨ft',get,agree⟩ := wf.agreement
  rw [ty] at get
  cases get
  have eq := agree.values _ _ live
  rw [nzVals_nonzero m] at eq
  cases eq
  obtain ⟨x,hx,sat,_⟩ := wf.regsSat _ _ live
  cases x with
  | word n => exact ⟨n,hx,sat.1⟩
  | _ => cases sat

/-! An occurrence relation independent of the executable traversal. -/
inductive Occurs (i : Instr) : Expr → Prop where
  | here : Occurs i (.step i n)
  | step : Occurs i n → Occurs i (.step j n)
  | call : Occurs i n → Occurs i (.call t vs cs ds es σ q n)
  | threadJoin : Occurs i n → Occurs i (.threadJoin r c vs cs q n)
  | loop : Occurs i n → Occurs i (.loop vs cs w ds es q n)
  | join : Occurs i b → Occurs i (.jp j vs cs q b n)
  | cont : Occurs i n → Occurs i (.jp j vs cs q b n)
  | arm : e ∈ es → Occurs i e → Occurs i (.branch c es)

private theorem arm_mem {s e es} (m : e ∈ es) (h : s ∈ sites e) : s ∈ armSites es := by
  induction es with
  | nil => cases m
  | cons a as ih =>
    rw [armSites]
    cases m with
    | head => exact List.mem_append.mpr (.inl h)
    | tail _ m => exact List.mem_append.mpr (.inr (ih m))

theorem Occurs.sites_mem {i e s} (atSite : Occurs i e) (m : s ∈ instrSites i) :
    s ∈ sites e := by
  induction atSite with
  | here => rw [sites]; exact List.mem_append.mpr (.inl m)
  | step _ ih | cont _ ih => rw [sites]; exact List.mem_append.mpr (.inr ih)
  | join _ ih => rw [sites]; exact List.mem_append.mpr (.inl ih)
  | call _ ih | threadJoin _ ih | loop _ ih => rw [sites]; exact ih
  | arm mem _ ih => rw [sites]; exact arm_mem mem ih

inductive AtomicResult (v : VReg) : Instr → Prop where
  | load : v ∈ ds → AtomicResult v (.effect (.atomicLoad t o s r one c sync pool feat ds pk))
  | cas : v ∈ ds → AtomicResult v
      (.effect (.atomicCas t weak succ fail s r one exp des ds ok c sync pool feat pk))

private theorem dst_mem {ds ss} (site : Site.atomic ds ∈ ss) (dst : v ∈ ds) :
    v ∈ atomicDsts ss := by
  induction ss with
  | nil => cases site
  | cons a as ih =>
    unfold atomicDsts
    rw [List.flatMap_cons]
    cases site with
    | head => exact List.mem_append.mpr (.inl dst)
    | tail _ m => exact List.mem_append.mpr (.inr (ih m))

theorem depAtomicDsts_complete {i t} (occ : Occurs i f.body) (dst : AtomicResult v i)
    (ty : ft.valTy v = some t) (dep : t.isDep = true) :
    v ∈ (funcFacts env f ft).depAtomicDsts := by
  have m : v ∈ atomicDsts (sites f.body) := by
    cases dst with
    | load d | cas d => exact dst_mem (occ.sites_mem List.mem_cons_self) d
  have flag : (atomicFact ft v).needsAcquireForLLVM = true := by
    change (ft.valTy v).any ValTy.isDep = true
    rw [ty]
    exact dep
  exact mem_map_of_mem AtomicFact.dst
    (List.mem_filter.mpr ⟨mem_map_of_mem (atomicFact ft) m, flag⟩)

private theorem anyWitness {α} {xs : List α} {q : α → Bool} (h : xs.any q = true) :
    ∃ x ∈ xs, q x = true := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases (Bool.or_eq_true _ _).mp h with ha | hs
    · exact ⟨a,.head _,ha⟩
    obtain ⟨x,m,hx⟩ := ih hs
    exact ⟨x,.tail _ m,hx⟩

private theorem index_mem {j n : Nat} (lt : j < n) : j ∈ List.range n := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [List.range_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · exact List.mem_append.mpr (.inl (ih l))
    · exact List.mem_append.mpr (.inr (.head _))

inductive ExclusiveCapSpec (cs : List (CapTy P)) (t : ElemTy P) (c : CellVar)
    (lo hi : PosExpr) : Prop where
  | whole {m} : .mem t c lo hi m ∈ cs → (m = .uninit ∨ m = full) →
      ExclusiveCapSpec cs t c lo hi
  | split {mid} : .mem t c lo mid full ∈ cs → .mem t c mid hi .uninit ∈ cs →
      ExclusiveCapSpec cs t c lo hi

theorem coversCell_sound {eqP : DecidableEq P} {cs : List (CapTy P)} {t c lo hi}
    (ok : coversCell eqP cs t c lo hi = true) : ExclusiveCapSpec cs t c lo hi := by
  obtain ⟨cap,mem,check⟩ := anyWitness ok
  cases cap <;> try cases check
  rename_i ty cell l mid m
  obtain ⟨same,cover⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true same
  rcases (Bool.or_eq_true _ _).mp cover with whole | parts
  · obtain ⟨_,rfl,mode⟩ := of_decide_eq_true whole
    exact .whole (List.mem_filter.mp mem).1 mode
  obtain ⟨mode,spare⟩ := Bool.and_eq_true_iff.mp parts
  cases (of_decide_eq_true mode).2
  obtain ⟨cap,tail,eq⟩ := anyWitness spare
  cases of_decide_eq_true eq
  exact .split (List.mem_filter.mp mem).1 (List.mem_filter.mp tail).1

def UniquePort (vs : List (ValTy P)) (i : Nat) (key : ParamKey) : Prop :=
  ∀ j t, i ≠ j → vs[j]? = some t → paramKey t ≠ some key

private theorem uniquePort_sound {vs : List (ValTy P)} {i key}
    (ok : uniquePort vs i key = true) : UniquePort vs i key := by
  intro j t ne get
  have atIndex : vs.zipIdx[j]? = some (t,j) := by
    rw [List.getElem?_zipIdx,get,Nat.zero_add]
    rfl
  have disj := eachTrue ok _ (List.mem_of_getElem? atIndex)
  rcases (Bool.or_eq_true _ _).mp disj with eq | neq
  · exact False.elim (ne (Nat.beq_eq.mp eq))
  exact of_decide_eq_true neq

private theorem unitArm_sound {packs k linear a} (ok : unitArm packs k linear = some a) :
    ∃ pd, packs.lookup? k = some pd ∧ pd.disc = .unit ∧ pd.arms = [a] ∧
      (linear = true → pd.isCopy = false) := by
  obtain ⟨pd,get,rest⟩ := option_bind_some ok
  obtain ⟨u,guarded,arm⟩ := option_bind_some rest
  unfold guard at guarded
  split at guarded
  · rename_i h
    split at arm
    · cases arm
      exact ⟨pd,get,h.1,by assumption,h.2⟩
    · cases arm
  · cases guarded

/-- Each step checks uniqueness in its own binder. Entering an existential
instantiates both columns with the very same pool substitution. -/
inductive ExclusiveAt (packs : PackTable) :
    Nat → {P : Type} → List (ValTy P) → List (CapTy P) → Nat → Prop where
  | cell {n} {P : Type} {vs : List (ValTy P)} {cs i t c lo hi} :
      vs[i]? = some (.ptr t (.cell c) lo hi) → UniquePort vs i (.cell c) →
      ExclusiveCapSpec cs t c lo hi → ExclusiveAt packs n vs cs i
  | slot {n} {P : Type} {vs : List (ValTy P)} {cs i k ps pv j d pd a} :
      vs[i]? = some (.packSlot k ps pv j d .own) → UniquePort vs i (.slot pv j) →
      .packCap k ps pv ∈ cs → packs.lookup? k = some pd → pd.disc = .unit →
      pd.arms = [a] → pd.isCopy = false →
      (∀ e : PackEntry, ExclusiveAt packs n (a.valTypes.map (ValTy.mapPool e.ref)) (e.caps a) j) →
      ExclusiveAt packs (n+1) vs cs i

private theorem UniquePort.mapPool {vs : List (ValTy P)} {i key}
    (unique : UniquePort vs i key) (g : P → PoolRef) :
    UniquePort (vs.map (ValTy.mapPool g)) i key := by
  intro j t ne get
  rw [List.getElem?_map] at get
  cases ht : vs[j]? with
  | none => rw [ht] at get; cases get
  | some u =>
    rw [ht] at get
    cases get
    have same : paramKey (u.mapPool g) = paramKey u := by
      cases u <;> try rfl
      rename_i o _ _
      cases o <;> rfl
    rw [same]
    exact unique j u ne ht

private theorem ExclusiveAt.mapPool {packs n} {vs : List (ValTy P)} {cs i}
    (ex : ExclusiveAt packs n vs cs i) (g : P → PoolRef) :
    ExclusiveAt packs n (vs.map (ValTy.mapPool g)) (cs.map (CapTy.mapPool g)) i := by
  cases ex with
  | cell get unique spec =>
    rename_i c l u t
    refine .cell (t := t.mapPool g) (lo := l) (hi := u) ?_ (unique.mapPool g) ?_
    · rw [List.getElem?_map,get]; rfl
    cases spec with
    | whole mem mode => exact .whole (mem_map_of_mem (CapTy.mapPool g) mem) mode
    | split left right =>
      exact .split (mem_map_of_mem (CapTy.mapPool g) left) (mem_map_of_mem (CapTy.mapPool g) right)
  | slot get unique mem decl disc arms lin inner =>
    rename_i k pv j d pd a ps
    refine .slot (ps := ps.map g) (d := d) ?_ (unique.mapPool g)
      (mem_map_of_mem (CapTy.mapPool g) mem) decl disc arms lin inner
    rw [List.getElem?_map,get]; rfl

private theorem exclusiveAt_sound {packs n} {eqP : DecidableEq P} {vs : List (ValTy P)} {cs i}
    (ok : exclusiveAt packs n eqP vs cs i = true) : ExclusiveAt packs n vs cs i := by
  induction n generalizing P i with
  | zero =>
    rw [exclusiveAt] at ok
    split at ok
    · obtain ⟨u,c⟩ := Bool.and_eq_true_iff.mp ok
      exact .cell (by assumption) (uniquePort_sound u) (coversCell_sound c)
    · cases ok
    · cases ok
  | succ n ih =>
    rw [exclusiveAt] at ok
    split at ok
    · obtain ⟨u,c⟩ := Bool.and_eq_true_iff.mp ok
      exact .cell (by assumption) (uniquePort_sound u) (coversCell_sound c)
    · rename_i k ps pv j d get
      obtain ⟨both,child⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨u,owners⟩ := Bool.and_eq_true_iff.mp both
      have mem : CapTy.packCap k ps pv ∈ cs :=
        (List.mem_filter.mp ((of_decide_eq_true owners).symm ▸
          (List.mem_cons_self : CapTy.packCap k ps pv ∈ [CapTy.packCap k ps pv]))).1
      cases arm : unitArm packs k true with
      | none => rw [arm] at child; cases child
      | some a =>
        rw [arm] at child
        obtain ⟨pd,decl,disc,arms,lin⟩ := unitArm_sound arm
        have sub := ih (P := PackPool) (eqP := inferInstance) (vs := a.valTypes) (cs := a.hiddenCaps) (i := j) child
        exact .slot get (uniquePort_sound u) mem decl disc arms (lin rfl)
          (fun e => sub.mapPool e.ref)
    · cases ok

theorem noaliasParams_exclusive {i} (m : i ∈ (funcFacts env f ft).noaliasParams) :
    ExclusiveAt env.packs env.packs.length (f.paramVals.map Prod.snd) (f.paramCaps.map Prod.snd) i :=
  exclusiveAt_sound (n := env.packs.length) (eqP := inferInstance) (List.mem_filter.mp m).2

/-! Nominal inequality need not imply unequal runtime locations. Use the
separating product in ActivationWf.resources to exclude a common byte. -/

def OwnsRange (w : WorldPerm) (r : ByteRange) : Prop :=
  ∀ off, r.lo ≤ off → off < r.hi →
    PCM.Exclusive (w.lookup (.slot r.loc off)) ∧ w.lookup (.slot r.loc off) ≠ .empty

theorem OwnsRange.frame {x y w : WorldPerm} {r : ByteRange}
    (own : OwnsRange x r) (join : PCM.op x y = some w) : OwnsRange w r := by
  intro off l u
  have byte := own off l u
  have atByte := SortedFinMap.op_lookup join (.slot r.loc off)
  rw [byte.1 _ _ atByte,PCM.op_unit_right] at atByte
  rw [← Option.some.inj atByte]
  exact byte

private theorem ownsOuter {w inner : WorldPerm} {r : ByteRange} {q : Perm}
    (join : PCM.op (r.world q) inner = some w) (ex : PCM.Exclusive q) (ne : q ≠ .empty) :
    OwnsRange w r := by
  refine OwnsRange.frame ?_ join
  intro off l u
  unfold ByteRange.world slotRange
  rw [WorldPerm.lookup_slotRange_eq,ite_eq_left ⟨l,u⟩]
  exact ⟨ex,ne⟩

private theorem ownsFlat {w : WorldPerm} {r : ByteRange} {q : Perm}
    (eq : (if r.lo == r.hi then some WorldPerm.empty else some (r.world q)) = some w)
    (ex : PCM.Exclusive q) (ne : q ≠ .empty) : OwnsRange w r := by
  split at eq
  · rename_i same
    intro off lo hi
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt lo hi) (Nat.beq_eq.mp same))
  cases eq
  exact ownsOuter (PCM.op_unit_right _) ex ne

private theorem capRange {p h pools atoms log R tid frame cur inst t c l u m w}
    (vis : CapVis p h pools atoms log R tid frame cur inst (.mem t c l u m) w)
    (fullMode : m = .uninit ∨ m = full) :
    ∃ r, inst.byteRange c l u = some r ∧ r.live h.raw ∧ OwnsRange w r := by
  rcases fullMode with rfl | rfl
  · cases vis with
    | flat den sat _ _ =>
      obtain ⟨r,_,span⟩ := sat
      refine ⟨r,span.1,span.2.2.1,?_⟩
      have e : denoteFlatCap p.wordWidth inst tid frame (.mem t c l u .uninit) =
          ((inst.byteRange c l u).bind fun b => b.flatWorld inst .uninit) := by cases t <;> rfl
      rw [e] at den
      rw [span.1] at den
      exact ownsFlat (q := .uninit) den Perm.exclusive_uninit (by intro eq; cases eq)
  · cases vis with
    | flat _ sat _ _ => cases sat
    | copy span _ den _ =>
      exact ⟨_,span.1,span.2.2.1,ownsFlat (q := .share .one) den Perm.exclusive_share_one
        (by intro eq; cases eq)⟩
    | own span _ _ join =>
      exact ⟨_,span.1,span.2.2.1,ownsOuter join Perm.exclusive_share_one (by intro eq; cases eq)⟩

/-- Permute a named factor to the front of the separating product. -/
private theorem takeCap {p h pools atoms log R tid frame cur inst cs w cap}
    (vis : CapListVis p h pools atoms log R tid frame cur inst cs w) (mem : cap ∈ cs) :
    ∃ x ds y, CapVis p h pools atoms log R tid frame cur inst cap x ∧
      CapListVis p h pools atoms log R tid frame cur inst ds y ∧ PCM.op x y = some w ∧
      ∀ {d}, d ≠ cap → d ∈ cs → d ∈ ds := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
  have perm : (a ++ cap :: b).Perm (cap :: (a ++ b)) := List.perm_middle
  cases CapListVis_perm perm vis with
  | cons hd tl join =>
    exact ⟨_,_,_,hd,tl,join,fun ne other => (List.mem_cons.mp (perm.subset other)).resolve_left ne⟩

theorem takeMemRange {p h pools atoms log R tid frame cur inst cs w t c l u m}
    (vis : CapListVis p h pools atoms log R tid frame cur inst cs w)
    (mem : .mem t c l u m ∈ cs) (mode : m = .uninit ∨ m = full) :
    ∃ r x ds y, inst.byteRange c l u = some r ∧ r.live h.raw ∧ OwnsRange x r ∧
      CapListVis p h pools atoms log R tid frame cur inst ds y ∧ PCM.op x y = some w ∧
      ∀ {d}, d ≠ .mem t c l u m → d ∈ cs → d ∈ ds := by
  obtain ⟨_,_,_,hd,tl,join,keep⟩ := takeCap vis mem
  obtain ⟨r,br,live,own⟩ := capRange hd mode
  exact ⟨r,_,_,_,br,live,own,tl,join,keep⟩

/-- Extract the entire typed interval as one PCM factor. A split is adjacent
because both ports evaluate the same cell and midpoint in the same instance. -/
theorem takeExclusiveRange {p h pools atoms log R tid frame cur inst cs w t c l u}
    (vis : CapListVis p h pools atoms log R tid frame cur inst cs w)
    (spec : ExclusiveCapSpec cs t c l u) :
    ∃ r x ds y, inst.byteRange c l u = some r ∧ OwnsRange x r ∧
      CapListVis p h pools atoms log R tid frame cur inst ds y ∧ PCM.op x y = some w ∧
      ∀ {d}, (∀ t' l' u' m', d ≠ .mem t' c l' u' m') → d ∈ cs → d ∈ ds := by
  cases spec with
  | whole mem mode =>
    obtain ⟨r,x,ds,y,br,_,own,rest,join,keep⟩ := takeMemRange vis mem mode
    exact ⟨r,x,ds,y,br,own,rest,join,fun diff => keep (diff _ _ _ _)⟩
  | split left right =>
    obtain ⟨⟨loc,lo,mid⟩,_,_,_,br,⟨_,_,_,le,_⟩,first,rest,j₁,keep₁⟩ :=
      takeMemRange vis left (.inr rfl)
    obtain ⟨⟨loc',mid',hi⟩,_,ds,y,br',⟨_,_,_,le',_⟩,last,tail,j₂,keep₂⟩ :=
      takeMemRange rest (keep₁ (by intro eq; cases eq) right) (.inl rfl)
    obtain ⟨cell,start,cut⟩ := byteRange_inv br
    obtain ⟨cell',cut',stop⟩ := byteRange_inv br'
    cases Option.some.inj (cell.symm.trans cell')
    cases Option.some.inj (cut.symm.trans cut')
    obtain ⟨x,parts,join⟩ := PCM.op_assoc_left j₂ j₁
    refine ⟨⟨loc,lo,hi⟩,x,ds,y,?_,?_,tail,join,fun diff other =>
      keep₂ (diff _ _ _ _) (keep₁ (diff _ _ _ _) other)⟩
    · unfold Inst.byteRange
      rw [cell,Option.bind_eq_bind,Option.bind_some,start,Option.bind_some,stop,Option.bind_some]
      rw [guard,ite_eq_left (Nat.le_trans le le')]
      rfl
    · intro off low high
      rcases Nat.lt_or_ge off mid with before | after
      · exact first.frame parts off low before
      rw [PCM.op_comm] at parts
      exact last.frame parts off after high

/-- Reconstruct the interval using the actual log entry and its existential
witnesses at each step. Cell and position names are local to the arm. -/
inductive RangeAt (p : Prog) (log : PackLog) : Inst → List V → Nat → ByteRange → Prop where
  | cell {inst vs i t c l u r} :
      vs[i]? = some (.ptr t (.cell c) l u) → inst.byteRange c l u = some r →
      RangeAt p log inst vs i r
  | slot {inst vs i k ps pv j d e pd a r} :
      vs[i]? = some (.packSlot k ps pv j d .own) → LogRef log inst k ps pv e →
      p.packs.lookup? k = some pd → pd.disc = .unit → pd.arms = [a] →
      RangeAt p log e.armInst (a.valTypes.map (ValTy.mapPool e.ref)) j r →
      RangeAt p log inst vs i r

def ParamRange (p : Prog) (log : PackLog) (f : Func) (inst : Inst) (i : Nat) (r : ByteRange) :=
  RangeAt p log inst (f.paramVals.map Prod.snd) i r

private theorem unitEntry {p h pools log e pd a k pd' a'}
    (sat : ConcEntrySat p h pools log e pd' a') (pid : e.pid = k)
    (decl : p.packs.lookup? k = some pd) (disc : pd.disc = .unit) (arms : pd.arms = [a]) :
    a' = a := by
  have found := sat.decl
  rw [pid,decl] at found
  cases found
  have idx := sat.disc
  rw [disc] at idx
  have get := sat.arm
  rw [arms,show e.armIdx = 0 from idx] at get
  exact (Option.some.inj get).symm

private theorem takePack {p h pools atoms log R tid frame cur inst cs w k ps pv pd a}
    (vis : CapListVis p h pools atoms log R tid frame cur inst cs w)
    (mem : .packCap k ps pv ∈ cs) (decl : p.packs.lookup? k = some pd)
    (disc : pd.disc = .unit) (arms : pd.arms = [a]) :
    ∃ e ds y, LogRef log inst k ps pv e ∧
      CapListVis p h pools atoms log R tid frame cur e.armInst (e.caps a) e.innerWorld ∧
      CapListVis p h pools atoms log R tid frame cur inst ds y ∧
      PCM.op e.innerWorld y = some w ∧ ∀ {d}, d ≠ .packCap k ps pv → d ∈ cs → d ∈ ds := by
  obtain ⟨_,_,_,hd,tl,join,keep⟩ := takeCap vis mem
  cases hd with
  | flat den _ _ _ => cases den
  | packCap ref sat _ inner _ =>
    have ⟨_,_,_,pid,_⟩ := ref
    cases unitEntry sat pid decl disc arms
    exact ⟨_,_,_,ref,inner,tl,join,keep⟩

private theorem ownsAt {p h pools atoms log R tid frame cur inst cs w n vs i}
    (vis : CapListVis p h pools atoms log R tid frame cur inst cs w)
    (ex : ExclusiveAt p.packs n vs cs i) :
    ∃ r, RangeAt p log inst vs i r ∧ OwnsRange w r := by
  induction n generalizing inst cs w vs i with
  | zero =>
    cases ex with
    | cell get _ spec =>
      obtain ⟨r,_,_,_,br,own,_,join,_⟩ := takeExclusiveRange vis spec
      exact ⟨r,.cell get br,own.frame join⟩
  | succ n ih =>
    cases ex with
    | cell get _ spec =>
      obtain ⟨r,_,_,_,br,own,_,join,_⟩ := takeExclusiveRange vis spec
      exact ⟨r,.cell get br,own.frame join⟩
    | slot get _ mem decl disc arms _ inner =>
      obtain ⟨e,_,_,ref,sub,_,join,_⟩ := takePack vis mem decl disc arms
      obtain ⟨r,range,own⟩ := ih sub (inner e)
      exact ⟨r,.slot get ref decl disc arms range,own.frame join⟩

def DisjointBytes (r s : ByteRange) : Prop :=
  ∀ off, r.loc = s.loc → r.lo ≤ off → off < r.hi → s.lo ≤ off → off < s.hi → False

private theorem separated {x y w : WorldPerm} {r s : ByteRange}
    (join : PCM.op x y = some w) (hr : OwnsRange x r) (hs : OwnsRange y s) :
    DisjointBytes r s := by
  intro off loc rl rh sl sh
  have atByte := SortedFinMap.op_lookup join (.slot r.loc off)
  have empty := (hr off rl rh).1 _ _ atByte
  rw [loc] at empty
  exact (hs off sl sh).2 empty

private theorem cellDisjoint {p h pools atoms log R tid frame cur inst cs w n i j t c l u}
    {vs : List V} (vis : CapListVis p h pools atoms log R tid frame cur inst cs w)
    (get : vs[i]? = some (.ptr t (.cell c) l u)) (unique : UniquePort vs i (.cell c))
    (spec : ExclusiveCapSpec cs t c l u) (other : ExclusiveAt p.packs n vs cs j) (ne : i ≠ j) :
    ∃ r s, RangeAt p log inst vs i r ∧ RangeAt p log inst vs j s ∧ DisjointBytes r s := by
  obtain ⟨r,_,ds,_,br,own,rest,join,keep⟩ := takeExclusiveRange vis spec
  have tail : ExclusiveAt p.packs n vs ds j := by
    cases other with
    | cell get' u' spec' =>
      have diff := unique _ _ ne get'
      refine .cell get' u' ?_
      cases spec' with
      | whole mem mode =>
        exact .whole (keep (by intros; intro eq; cases eq; exact diff rfl) mem) mode
      | split left right =>
        exact .split (keep (by intros; intro eq; cases eq; exact diff rfl) left)
          (keep (by intros; intro eq; cases eq; exact diff rfl) right)
    | slot get' u' mem decl disc arms lin inner =>
      exact .slot get' u' (keep (by intros; intro eq; cases eq) mem) decl disc arms lin inner
  obtain ⟨s,range,own'⟩ := ownsAt rest tail
  exact ⟨r,s,.cell get br,range,separated join own own'⟩

/-- Distinct factors separate immediately. Two slots using the same factor
descend together, with the unique slot indices as the new inequality. -/
private theorem disjointAt {p h pools atoms log R tid frame cur inst cs w n vs i j}
    (vis : CapListVis p h pools atoms log R tid frame cur inst cs w)
    (left : ExclusiveAt p.packs n vs cs i) (right : ExclusiveAt p.packs n vs cs j) (ne : i ≠ j) :
    ∃ r s, RangeAt p log inst vs i r ∧ RangeAt p log inst vs j s ∧ DisjointBytes r s := by
  induction n generalizing inst cs w vs i j with
  | zero =>
    cases left with
    | cell get u spec => exact cellDisjoint vis get u spec right ne
  | succ n ih =>
    cases left with
    | cell get u spec => exact cellDisjoint vis get u spec right ne
    | slot get u mem decl disc arms lin inner =>
      rename_i k pv slot d pd a ps
      obtain ⟨e,_,_,ref,sub,rest,join,keep⟩ := takePack vis mem decl disc arms
      cases right with
      | cell get' u' spec' =>
        obtain ⟨s,r,rs,rr,disj⟩ :=
          cellDisjoint vis get' u' spec' (.slot get u mem decl disc arms lin inner) (Ne.symm ne)
        exact ⟨r,s,rr,rs,fun off loc rl rh sl sh => disj off loc.symm sl sh rl rh⟩
      | slot get' u' mem' decl' disc' arms' lin' inner' =>
        rename_i k' pv' slot' d' pd' a' ps'
        by_cases same : CapTy.packCap k' ps' pv' = CapTy.packCap k ps pv
        · cases same
          cases Option.some.inj (decl.symm.trans decl')
          cases (List.cons.inj (arms.symm.trans arms')).1
          have diff : slot ≠ slot' := by
            intro eq
            cases eq
            exact u _ _ ne get' rfl
          obtain ⟨r,s,rr,rs,disj⟩ := ih sub (inner e) (inner' e) diff
          exact ⟨r,s,.slot get ref decl disc arms rr,.slot get' ref decl disc arms rs,disj⟩
        · obtain ⟨r,rr,own⟩ := ownsAt sub (inner e)
          obtain ⟨s,rs,own'⟩ := ownsAt rest
            (.slot get' u' (keep same mem') decl' disc' arms' lin' inner')
          exact ⟨r,s,.slot get ref decl disc arms rr,rs,separated join own own'⟩

theorem noaliasParams_disjoint {ts h log pools atoms tid frame fid regs cur eff stk a i j}
    (wf : ActivationWf env.toProg ts h log pools atoms tid frame fid regs cur eff stk a)
    (entry : ConcInit.EntryCtx env f a.ctx)
    (mi : i ∈ (funcFacts env f ft).noaliasParams)
    (mj : j ∈ (funcFacts env f ft).noaliasParams) (ne : i ≠ j) :
    ∃ r s, ParamRange env.toProg log f a.inst i r ∧ ParamRange env.toProg log f a.inst j s ∧
      DisjointBytes r s := by
  obtain ⟨_,perm⟩ := (ConcInit.entry_context entry).2.2.2.2.2.2.2
  cases CapListVis_perm (ConcInit.perms perm) wf.resources with
  | cons _ rest _ =>
    exact disjointAt rest (noaliasParams_exclusive mi) (noaliasParams_exclusive mj) ne

/-! Non-null parameters. The binders assign dense register numbers, so the
parameter index itself is the register in the entry activation. -/

private theorem boundValues {vs : ValPorts} {x y : Ctx}
    (run : vs.foldlM (fun z (k,t) => z.bindV k t) x = some y) :
    (∀ r, r < x.vs.size → y.val r = x.val r) ∧
    ∀ i r t, vs[i]? = some (r,t) → r = x.vs.size + i ∧ y.val r = some t := by
  induction vs generalizing x with
  | nil => cases run; exact ⟨fun _ _ => rfl,fun _ _ _ get => nomatch get⟩
  | cons port vs ih =>
    obtain ⟨k,v⟩ := port
    rw [List.foldlM_cons] at run
    obtain ⟨z,bind,tail⟩ := option_bind_some run
    obtain ⟨low,get⟩ := ih tail
    have key := (Ctx.bindV_inv bind).1
    constructor
    · intro r lt
      rw [low r (by rw [Ctx.bindV_size bind]; exact Nat.lt_succ_of_lt lt)]
      exact Ctx.bindV_val_ne bind (Nat.ne_of_lt (by rw [key]; exact lt))
    intro i r t atPort
    cases i with
    | zero =>
      cases atPort
      refine ⟨key,?_⟩
      rw [low _ (by rw [Ctx.bindV_size bind,key]; exact Nat.lt_succ_self _)]
      exact Ctx.bindV_val_same bind
    | succ i =>
      obtain ⟨eq,ty⟩ := get i r t atPort
      rw [Ctx.bindV_size bind,Nat.add_right_comm] at eq
      exact ⟨eq,ty⟩

private theorem boundCaps {cs : CapPorts} {x y : Ctx}
    (run : cs.foldlM (fun z (k,t) => z.bindC k t) x = some y) : y.vs = x.vs := by
  induction cs generalizing x with
  | nil => cases run; rfl
  | cons port cs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨z,bind,tail⟩ := option_bind_some run
    exact (ih tail).trans (Ctx.bindC_inv bind).2.2.1

private theorem entryValue {x i r t} (entry : ConcInit.EntryCtx env f x)
    (get : f.paramVals[i]? = some (r,t)) : x.val i = some t := by
  obtain ⟨ns,y,_,bind,top⟩ := entry
  obtain ⟨u,fresh,bind⟩ := option_bind_some bind
  obtain ⟨_,_,bind⟩ := option_bind_some bind
  obtain ⟨v,hv,hc⟩ := option_bind_some bind
  obtain ⟨eq,ty⟩ := (boundValues hv).2 i r t get
  have empty : u.vs.size = 0 := by rw [(Ctx.fresh_inv fresh).2.2]; rfl
  change r = u.vs.size + i at eq
  rw [empty,Nat.zero_add] at eq
  subst r
  unfold Ctx.val
  rw [(Ctx.bindC_inv top).2.2.1,boundCaps hc]
  exact ty

private theorem payloadAt {p h pools log inst ts xs j t x}
    (sat : ConcPayloadSat p h pools log inst ts xs)
    (ty : ts[j]? = some t) (get : listGet xs j = some x) :
    ConcValSat p h pools log inst t x := by
  induction sat generalizing j with
  | nil | pad => cases ty
  | cons head _ ih =>
    cases j with
    | zero => cases ty; cases get; exact head
    | succ j => exact ih (j := j) ty get

def Nonnull (ww : WordWidth) (h : RawHeap) (x : RawVal) : Prop :=
  ∃ loc off b, x = .ptr loc off ∧ h.getBlock loc = some b ∧
    0 < b.baseAddr + off ∧ b.baseAddr + off < ww.maxAddr

private theorem ptrNonnull {p h pools log inst t o l u x} (heap : h.wellFormed p.wordWidth = true)
    (sat : ConcValSat p h pools log inst (.ptr t o l u) x) : Nonnull p.wordWidth h x := by
  cases x with
  | ptr loc off =>
    obtain ⟨b,stop,_,_,get,_,_,_,lo,hi,_⟩ := sat
    obtain ⟨_,pos,bound,_⟩ := block_geometry heap get
    exact ⟨loc,off,b,rfl,get,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans lo hi) _) bound⟩
  | _ => cases sat

private theorem optionWitness {α} {q : α → Bool} {v : Option α} (ok : v.any q = true) :
    ∃ t, v = some t ∧ q t = true := by
  cases v with
  | none => cases ok
  | some t => exact ⟨t,rfl,ok⟩

private theorem ownedNonnull {p h pools atoms log v e a j x n}
    (heap : h.raw.wellFormed p.wordWidth = true) (own : OwnedEntry p h pools atoms log v e)
    (arm : unitArm p.packs e.pid false = some a) (get : listGet e.slotVals j = some x)
    (check : a.valTypes[j]?.any (nonnullTy p.packs n) = true) : Nonnull p.wordWidth h.raw x := by
  induction n generalizing e a j with
  | zero | succ n ih =>
    obtain ⟨pd,decl,disc,arms,_⟩ := unitArm_sound arm
    obtain ⟨_,_,sat,visible⟩ := own.unfold
    cases unitEntry sat rfl decl disc arms
    obtain ⟨t,ty,ok⟩ := optionWitness check
    cases t with
    | ptr _ _ _ _ =>
      obtain ⟨_,_,payload,_⟩ := sat.payload
      have val := payloadAt payload (by rw [List.getElem?_map,ty]; rfl) get
      exact ptrNonnull heap val
    | packSlot k ps pv idx dep owner =>
      cases owner with
      | ro => cases ok
      | own =>
        first
        | cases ok
        | rw [nonnullTy] at ok
          obtain ⟨sub,arm',check'⟩ := optionWitness ok
          rw [← listGet_eq] at ty
          obtain ⟨inner,ref,slot,owned,_⟩ :=
            (visible _ _ _ ty get).2.2 k (ps.map e.ref) pv idx dep .own rfl
          have ⟨_,_,_,pid,_⟩ := ref.toLogRef
          rw [← pid] at arm'
          exact ih (owned rfl) arm' slot check'
    | _ => cases ok

theorem nonnullParams_nonnull {ts h log pools atoms tid frame fid regs cur eff stk a i}
    (wf : ActivationWf env.toProg ts h log pools atoms tid frame fid regs cur eff stk a)
    (entry : ConcInit.EntryCtx env f a.ctx) (heap : h.raw.wellFormed env.wordWidth = true)
    (m : i ∈ (funcFacts env f ft).nonnullParams) :
    ∃ loc off b, regs.find? i = some (.ptr loc off) ∧ h.raw.getBlock loc = some b ∧
      0 < b.baseAddr + off ∧ b.baseAddr + off < env.wordWidth.maxAddr := by
  have check : f.paramVals[i]?.any (fun port => isNonnullValTy env.packs env.packs.length port.2)
      = true := (List.mem_filter.mp m).2
  obtain ⟨⟨r,t⟩,get,ok⟩ := optionWitness check
  obtain ⟨x,reg,sat,vis⟩ := wf.regsSat _ _ (entryValue entry get)
  have nonnull : Nonnull env.wordWidth h.raw x := by
    change nonnullTy env.packs env.packs.length t = true at ok
    generalize env.packs.length = n at ok
    cases n <;> cases t <;> try cases ok
    case zero.packSlot o => cases o <;> cases ok
    case zero.ptr | succ.ptr => exact ptrNonnull heap sat
    case succ.packSlot k ps pv j d o =>
      cases o with
      | ro => cases ok
      | own =>
        rw [nonnullTy] at ok
        obtain ⟨a,arm,check⟩ := optionWitness ok
        obtain ⟨e,ref,slot,owned⟩ := vis
        have ⟨_,_,_,pid,_⟩ := ref.toLogRef
        rw [← pid] at arm
        exact ownedNonnull heap owned arm slot check
  obtain ⟨loc,off,b,rfl,block,pos,lt⟩ := nonnull
  exact ⟨loc,off,b,reg,block,pos,lt⟩

/-! Evidence for the remaining projections. -/

private theorem filterMapWitness {α β} {xs : List α} {q : α → Option β} {y}
    (m : y ∈ xs.filterMap q) : ∃ x ∈ xs, q x = some y := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    rw [List.filterMap_cons] at m
    have tail (h : y ∈ xs.filterMap q) : ∃ x ∈ a :: xs, q x = some y := by
      obtain ⟨x,hx,eq⟩ := ih h
      exact ⟨x,.tail _ hx,eq⟩
    cases eq : q a with
    | none => rw [eq] at m; exact tail m
    | some b =>
      rw [eq] at m
      cases m with
      | head => exact ⟨a,.head _,eq⟩
      | tail _ h => exact tail h

private theorem valueRow {z : ValFact} (m : (v,z) ∈ (funcFacts env f ft).valFacts) :
    ft.valTy v = some z.ty ∧ z.isDep = z.ty.isDep ∧ z.isNz = decide (z.ty = .nz) ∧
    z.align = alignment ft ((hints env f ft).getD {}) v ∧
    z.ptrClass = classify (funcFacts env f ft).noaliasParams f ft ((hints env f ft).getD {}) v z.ty := by
  obtain ⟨u,_,eq⟩ := filterMapWitness m
  unfold valueFact at eq
  cases ty : ft.valTy u with
  | none => rw [ty] at eq; cases eq
  | some t =>
    rw [ty] at eq
    cases eq
    exact ⟨ty,rfl,rfl,rfl,rfl⟩

theorem valFacts_typed {z : ValFact} (m : (v,z) ∈ (funcFacts env f ft).valFacts) :
    ft.valTy v = some z.ty ∧ z.isDep = z.ty.isDep ∧ z.isNz = decide (z.ty = .nz) := by
  obtain ⟨ty,d,n,_⟩ := valueRow m
  exact ⟨ty,d,n⟩

theorem exclusiveCell_is_param {z : ValFact} {c}
    (m : (v,z) ∈ (funcFacts env f ft).valFacts) (ex : z.ptrClass = some (.exclusiveCell c)) :
    v ∈ (funcFacts env f ft).noaliasParams ∧
      ∃ t l u, z.ty = .ptr t (.cell c) l u ∧ f.paramVals[v]? = some (v,z.ty) := by
  have cl := (valueRow m).2.2.2.2
  rw [cl] at ex
  unfold classify at ex
  split at ex
  · rename_i t d l u ty
    split at ex
    · rename_i check
      cases ex
      obtain ⟨found,port⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨i,mem,eq⟩ := anyWitness found
      cases Nat.beq_eq.mp eq
      exact ⟨mem,t,l,u,ty,by rw [ty]; exact of_decide_eq_true port⟩
    · cases ex
  · cases ex
  · cases ex
  · cases ex

theorem valFacts_complete {t} (ty : ft.valTy v = some t) :
    ∃ z, (v,z) ∈ (funcFacts env f ft).valFacts ∧ z.ty = t := by
  have add {α β} {xs : List α} {q : α → Option β} {x y}
      (m : x ∈ xs) (eq : q x = some y) : y ∈ xs.filterMap q := by
    induction m with
    | head => rw [List.filterMap_cons,eq]; exact .head _
    | tail a _ ih =>
      rw [List.filterMap_cons]
      cases q a with
      | none => exact ih
      | some _ => exact .tail _ ih
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp ty
  let h := (hints env f ft).getD {}
  let exclusive := (funcFacts env f ft).noaliasParams
  let z : ValFact := ⟨t,alignment ft h v,decide (t = .nz),t.isDep,classify exclusive f ft h v t⟩
  have eq : valueFact exclusive f ft h v = some (v,z) := by unfold valueFact; rw [ty]; rfl
  exact ⟨z,add (index_mem lt) eq,rfl⟩

theorem alignFacts_witness {a} (m : (v,a) ∈ (funcFacts env f ft).alignFacts) :
    ∃ t c l u w, ft.valTy v = some (.ptr t (.cell c) l u) ∧ ft.valTy w = some (.align c l a) := by
  obtain ⟨⟨r,z⟩,row,eq⟩ := filterMapWitness m
  obtain ⟨_,_,_,al,_⟩ := valueRow row
  change z.align.map (r,·) = some (v,a) at eq
  rw [al] at eq
  unfold alignment at eq
  split at eq
  · rename_i t c l u d lo n ptr wit
    split at eq
    · rename_i same
      obtain ⟨rfl,rfl⟩ := same
      obtain ⟨w,_,ht⟩ := option_bind_some wit
      cases eq
      exact ⟨_,_,_,_,w,ptr,ht⟩
    · cases eq
  · cases eq

theorem roPoolPtrs_are_dynamic {v} (m : v ∈ (funcFacts env f ft).roPoolPtrs) :
    ∃ t r d l u k q sync, ft.valTy v = some (.ptr t (.pool (.var r) d) l u) ∧
      ft.capTy k = some (.poolCap (.var r) q (.ro sync)) := by
  obtain ⟨⟨w,z⟩,row,eq⟩ := filterMapWitness m
  obtain ⟨ty,_,_,_,cl⟩ := valueRow row
  change (match z.ptrClass with
    | some (.dynamicPool _ (some (.ro _))) => some w
    | _ => none) = some v at eq
  rw [cl] at eq
  split at eq
  case h_2 => cases eq
  rename_i pool sync result
  cases eq
  unfold classify at result
  split at result
  · split at result <;> cases result
  · cases result
  · rename_i t r d l u ptr
    rw [ptr] at ty
    unfold modeAt at result
    split at result
    · rename_i k q mode cap
      split at result
      · rename_i same
        subst k
        obtain ⟨key,_,hk⟩ := option_bind_some cap
        cases result
        exact ⟨_,_,_,_,_,key,_,_,ty,hk⟩
      · cases result
    · cases result
  · cases result

theorem sigMatchTailCalls_match {k} (m : k ∈ (funcFacts env f ft).sigMatchTailCalls) :
    Site.tail k ∈ sites f.body ∧ ∃ g, env.functions.get k = some g ∧ f.cc = g.cc ∧
      (f.paramVals.map Prod.snd).filterMap (lowerVal env) =
        (g.paramVals.map Prod.snd).filterMap (lowerVal env) ∧
      f.retVals.filterMap (lowerVal env) = g.retVals.filterMap (lowerVal env) := by
  obtain ⟨s,site,eq⟩ := filterMapWitness m
  cases s with
  | atomic => cases eq
  | tail id =>
    change (if (env.functions.get id).any (sigMatch env f) then some id else none) = some k at eq
    split at eq
    · rename_i check
      cases eq
      cases get : env.functions.get k with
      | none => rw [get] at check; cases check
      | some g =>
        rw [get] at check
        change sigMatch env f g = true at check
        exact ⟨site,g,rfl,of_decide_eq_true check⟩
    · cases eq

private theorem poolMode_witness {cs r mode} (h : poolModeAt cs r = some mode) :
    ∃ k q, (k,CapTy.poolCap (.var r) q mode) ∈ cs := by
  induction cs with
  | nil => cases h
  | cons a cs ih =>
    unfold poolModeAt at h
    rw [List.findSome?_cons] at h
    split at h
    · rename_i m check
      cases h
      split at check
      · rename_i i s q t
        split at check
        · rename_i same
          have sr := Nat.beq_eq.mp same
          subst s
          cases check
          exact ⟨i,q,.head _⟩
        · cases check
      · cases check
    · obtain ⟨k,q,mem⟩ := ih h
      exact ⟨k,q,.tail _ mem⟩

theorem readonlyPoolParams_typed {i} (m : i ∈ (funcFacts env f ft).readonlyPoolParams) :
    ∃ v t r d l u, f.paramVals[i]? = some (v,.ptr t (.pool r d) l u) ∧
      (r = .static ∨ ∃ k q sync, (k,CapTy.poolCap r q (.ro sync)) ∈ f.paramCaps) := by
  have check : readonlyParam f i = true := (List.mem_filter.mp m).2
  unfold readonlyParam at check
  split at check
  · exact ⟨_,_,_,_,_,_,by assumption,.inl rfl⟩
  · rename_i v t r d l u ptr
    split at check
    · rename_i sync mode
      obtain ⟨k,q,cap⟩ := poolMode_witness mode
      exact ⟨v,t,_,d,l,u,ptr,.inr ⟨k,q,sync,cap⟩⟩
    · cases check
  · cases check

theorem depAtomicDsts_typed (m : v ∈ (funcFacts env f ft).depAtomicDsts) :
    ∃ t, ft.valTy v = some t ∧ t.isDep = true := by
  obtain ⟨a,ma,rfl⟩ := mem_map_elim m
  obtain ⟨mem,flag⟩ := List.mem_filter.mp ma
  obtain ⟨u,_,rfl⟩ := mem_map_elim mem
  change (ft.valTy u).any ValTy.isDep = true at flag
  cases ty : ft.valTy u with
  | none => rw [ty] at flag; cases flag
  | some t => rw [ty] at flag; exact ⟨t,ty,flag⟩

end LambekSpec.RichFacts

namespace LambekSpec.RichFacts
open LambekProof

/-- One row per (function, path). Two occurrences of the same value can have
different bounds. Only the instruction at this path may use this row. -/
structure CertFuncFacts where
  path : BranchPath := []
  noWrapSites : List (VReg × ArithWrapKind) := []
  certAlignFacts : List (VReg × Nat) := []
  rangeFacts : List (VReg × Nat × Nat) := []
deriving DecidableEq, Repr

abbrev CertProgFacts := List (FuncId × CertFuncFacts)

def certFactsAt (facts : CertFactPlan) (f : FuncId) (path : BranchPath) : CertFuncFacts :=
  let here := facts.filter fun a => decide (a.funcId = f ∧ a.path = path)
  { path
    noWrapSites := here.filterMap fun
      | .noWrap _ _ d k => some (d,k)
      | _ => none
    certAlignFacts := here.filterMap fun
      | .align _ _ r n => some (r,n)
      | _ => none
    rangeFacts := here.filterMap fun
      | .range _ _ r l h => some (r,l,h)
      | _ => none }

def mergeCertFacts (facts : CertFactPlan) : CertProgFacts :=
  (facts.map fun a => (a.funcId,a.path)).eraseDups.map fun (f,p) => (f,certFactsAt facts f p)

/-- Preserve the verifier-only projection, including its type witnesses. -/
def extractCertProgFacts (p : Prog) (facts : CertFactPlan) : Option (ProgFacts × CertProgFacts) :=
  if checkFactSites p facts then
    (extractProgFacts p).map fun pf => (pf,mergeCertFacts facts)
  else none

/-- Nonzero at this occurrence. The verifier's nzVals still denotes exactly
registers of type nz, which can be passed as divisors without a guard. -/
def CertFuncFacts.nzVals (cf : CertFuncFacts) : List VReg :=
  (cf.rangeFacts.filter fun row => decide (0 < row.2.1)).map Prod.fst

variable {p : Prog} {facts : CertFactPlan} {pf : ProgFacts} {rows : CertProgFacts}
  {fid : FuncId} {cf : CertFuncFacts} {r : VReg}

theorem extractCertProgFacts_some (b : ClosedCertFactBundle p facts) :
    ∃ pf, extractCertProgFacts p facts = some (pf,mergeCertFacts facts) := by
  obtain ⟨pf,run⟩ := extractProgFacts_some_of_verifyProg b.verified
  exact ⟨pf,by rw [extractCertProgFacts,b.sound.valid,ite_eq_left rfl,run]; rfl⟩

theorem cert_extracted (run : extractCertProgFacts p facts = some (pf,rows)) :
    extractProgFacts p = some pf ∧ checkFactSites p facts = true ∧ rows = mergeCertFacts facts := by
  unfold extractCertProgFacts at run
  split at run
  · obtain ⟨_,get,eq⟩ := Option.map_eq_some_iff.mp run
    cases eq
    exact ⟨get,by assumption,rfl⟩
  contradiction

private theorem cert_row (run : extractCertProgFacts p facts = some (pf,rows))
    (row : (fid,cf) ∈ rows) : ∃ path, cf = certFactsAt facts fid path := by
  rw [(cert_extracted run).2.2] at row
  obtain ⟨⟨f,path⟩,_,eq⟩ := List.mem_map.mp row
  cases eq
  exact ⟨path,rfl⟩

theorem noWrapSites_site {k} (run : extractCertProgFacts p facts = some (pf,rows))
    (row : (fid,cf) ∈ rows) (hit : (r,k) ∈ cf.noWrapSites) :
    CertFactSite.noWrap fid cf.path r k ∈ facts := by
  obtain ⟨path,rfl⟩ := cert_row run row
  obtain ⟨a,m,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨mem,ok⟩ := List.mem_filter.mp m
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  cases a <;> cases eq
  exact mem

theorem certAlignFacts_site {n} (run : extractCertProgFacts p facts = some (pf,rows))
    (row : (fid,cf) ∈ rows) (hit : (r,n) ∈ cf.certAlignFacts) :
    CertFactSite.align fid cf.path r n ∈ facts := by
  obtain ⟨path,rfl⟩ := cert_row run row
  obtain ⟨a,m,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨mem,ok⟩ := List.mem_filter.mp m
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  cases a <;> cases eq
  exact mem

theorem rangeFacts_site {l h} (run : extractCertProgFacts p facts = some (pf,rows))
    (row : (fid,cf) ∈ rows) (hit : (r,l,h) ∈ cf.rangeFacts) :
    CertFactSite.range fid cf.path r l h ∈ facts := by
  obtain ⟨path,rfl⟩ := cert_row run row
  obtain ⟨a,m,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨mem,ok⟩ := List.mem_filter.mp m
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  cases a <;> cases eq
  exact mem

theorem rangeFacts_nzVals {l h} (hit : (r,l,h) ∈ cf.rangeFacts) (pos : 0 < l) :
    r ∈ cf.nzVals :=
  List.mem_map.mpr ⟨(r,l,h),List.mem_filter.mpr ⟨hit,decide_eq_true pos⟩,rfl⟩

section
variable {ts : ProgTypes} {mm : MmioOracle} {limit : Nat} {z : ErasedConcMachine}
    {c : SchedChoice} {t : ThreadState}

theorem certAlignFacts_witness {n} (bundle : ClosedCertFactBundle p facts)
    (run : extractCertProgFacts p facts = some (pf,rows))
    (row : (fid,cf) ∈ rows) (hit : (r,n) ∈ cf.certAlignFacts)
    (built : collectProgTypes p = some ts)
    (reach : ConcReached ⟨p,ts,mm,noConcExtern,limit⟩ (ConcEntryCaps ⟨p,ts,mm,noConcExtern,limit⟩) z)
    (live : z.conc.status = .running) (get : z.conc.threads.find? c.tid = some t)
    (enabled : EnabledThread c t) (id : t.funcId = fid) (path : (z.pc c.tid).path = cf.path) :
    0 < n ∧ n &&& (n-1) = 0 ∧ ∃ v, CertFactSite.address z.conc.heap.raw t.regs r = some v ∧
      v < p.wordWidth.maxAddr ∧ v % n = 0 :=
  bundle.sound.conc ts built mm limit _ (certAlignFacts_site run row hit)
    z reach live c t get enabled id path

theorem certNzVals_runtime (bundle : ClosedCertFactBundle p facts)
    (run : extractCertProgFacts p facts = some (pf,rows))
    (row : (fid,cf) ∈ rows) (hit : r ∈ cf.nzVals)
    (built : collectProgTypes p = some ts)
    (reach : ConcReached ⟨p,ts,mm,noConcExtern,limit⟩ (ConcEntryCaps ⟨p,ts,mm,noConcExtern,limit⟩) z)
    (live : z.conc.status = .running) (get : z.conc.threads.find? c.tid = some t)
    (enabled : EnabledThread c t) (id : t.funcId = fid) (path : (z.pc c.tid).path = cf.path) :
    ∃ v, t.regs.find? r = some (.word v) ∧ v.toNat ≠ 0 := by
  obtain ⟨⟨r,l,h⟩,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨m,pos⟩ := List.mem_filter.mp mem
  obtain ⟨v,read,lo,_⟩ := bundle.sound.conc ts built mm limit _ (rangeFacts_site run row m)
    z reach live c t get enabled id path
  exact ⟨v,read,Nat.ne_of_gt (Nat.lt_of_lt_of_le (of_decide_eq_true pos) lo)⟩
end

end LambekSpec.RichFacts
