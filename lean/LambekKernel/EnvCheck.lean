import LambekKernel.AxiomCheck
import LambekKernel.OleanParse
import LambekKernel.KexpParse
import LambekKernel.Inductive
import LambekStd.Par

namespace LambekKernel.EnvCheck
open LambekStd Kexp

def axiomAllowed (view : EnvView) (d : DeclRec) : Bool :=
  let pol := view.policyFlags
  if pol == policyAllowAll then true else
  let allowed :=
    ((pol == policyStrictPropext || pol == policyConstructive || pol == policyStdAxioms) &&
      d.nameId == view.readWellKnown WellKnown.propext) ||
    ((pol == policyConstructive || pol == policyStdAxioms) &&
      d.nameId == view.readWellKnown WellKnown.Quot_sound) ||
    (pol == policyStdAxioms && d.nameId == view.readWellKnown WellKnown.Classical_choice)
  allowed && AxiomCheck.checkAllowedAxiom view d

/-- Every worker uses the original declaration index as its visibility bound. -/
def checkOneDecl (view : EnvView) (st : TcState) (idx : UInt32) (fuel : UInt64) :
    TcState × Bool :=
  let d := view.readDecl idx
  if d.kind == DeclKind.ax then
    if !axiomAllowed view d then (st, false) else
    TypeChecker.checkAxiom view st idx d.typeExprId d.lparamsOff d.lparamsLen (d.metaA != 0) fuel
  else if d.kind == DeclKind.defn then
    let allowUnsafe := (d.metaA >>> safetyShift) != safetySafe
    TypeChecker.checkDefnOrThm view st idx d.typeExprId d.valExprId d.lparamsOff d.lparamsLen
      allowUnsafe false fuel
  else if d.kind == DeclKind.thm then
    TypeChecker.checkDefnOrThm view st idx d.typeExprId d.valExprId d.lparamsOff d.lparamsLen
      false true fuel
  else if d.kind == DeclKind.opaqueDecl then
    TypeChecker.checkDefnOrThm view st idx d.typeExprId d.valExprId d.lparamsOff d.lparamsLen
      (d.metaA != 0) false fuel
  else
    -- Phase 1 has already checked and published these two kinds.
    (st, d.kind == DeclKind.quot || d.kind == DeclKind.induct)

/-- Check a half-open range, returning the worker state for its next claim. -/
def checkRange (view : EnvView) (st : TcState) (i stop fuel : UInt64) : TcState × Bool :=
  if i >= stop then (st, true) else
  if fuel = 0 then (st, false) else
  let (st, ok) := checkOneDecl view st i.toUInt32 16000000
  if !ok then (st, false) else
  checkRange view st (i + 1) stop (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def checkChunk (view : EnvView) (st : TcState) (start count : UInt64) : TcState × Bool :=
  checkRange view st start (start + count) count

def claimChunks (view : EnvView) (st : TcState) (ctr : SharedCounter)
    (total chunk fuel : UInt64) : SharedCounter × UInt64 :=
  if fuel = 0 then (ctr, st.freeThen 1) else
  let (ctr, start) := ctr.fetchAdd chunk
  if start >= total then (ctr, st.freeThen 0) else
  let remaining := total - start
  let count := if remaining < chunk then remaining else chunk
  let (st, ok) := checkChunk view st start count
  if !ok then
    -- Advance past the last index so siblings stop on their next claim.
    let (ctr, _) := ctr.fetchAdd total
    (ctr, st.freeThen 1)
  else
    claimChunks view st ctr total chunk (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] def allocWorker (numDecls : UInt64) (mask : UInt64) : Option TcState :=
  if numDecls < 64 then TcState.alloc 1024 2048 256 256 256 mask
  else TcState.alloc 65536 131072 2048 4096 2048 mask

@[noinline] def runDepth0 (deltaRo src baseHdrs : RoBytes) (ctr : SharedCounter)
    (total mask : UInt64) : SharedCounter × UInt64 :=
  let view := EnvView.ofDelta deltaRo src baseHdrs
  match allocWorker total mask with
  | none => (ctr, 3)
  | some st =>
    let chunk : UInt64 := 256
    -- At most one short final chunk and one claim past the end.
    claimChunks view st ctr total chunk (total / chunk + 2)

@[noinline] def runDepth1 (deltaRo src baseHdrs : RoBytes) (ctr : SharedCounter)
    (total mask : UInt64) : SharedCounter × UInt64 :=
  let (ctr, a, b) := Par.forkJoin2Work runDepth0 deltaRo src baseHdrs ctr total mask total mask
  (ctr, if a == 0 && b == 0 then 0 else 1)

@[noinline] def runDepth2 (deltaRo src baseHdrs : RoBytes) (ctr : SharedCounter)
    (total mask : UInt64) : SharedCounter × UInt64 :=
  let (ctr, a, b) := Par.forkJoin2Work runDepth1 deltaRo src baseHdrs ctr total mask total mask
  (ctr, if a == 0 && b == 0 then 0 else 1)

@[noinline] def runDepth3 (deltaRo src baseHdrs : RoBytes) (ctr : SharedCounter)
    (total mask : UInt64) : SharedCounter × UInt64 :=
  let (ctr, a, b) := Par.forkJoin2Work runDepth2 deltaRo src baseHdrs ctr total mask total mask
  (ctr, if a == 0 && b == 0 then 0 else 1)

def runPhase2Work (deltaRo src baseHdrs : RoBytes) (numDecls : UInt64)
    (threadsLog2 : UInt32) (mask : UInt64) : UInt64 :=
  if threadsLog2 == 0 then
    let view := EnvView.ofDelta deltaRo src baseHdrs
    match allocWorker numDecls mask with
    | none => 3
    | some st =>
      let (st, ok) := checkRange view st 0 numDecls numDecls
      st.freeThen (if ok then 0 else 1)
  else
    match SharedCounter.alloc 0 with
    | none => 3
    | some ctr =>
      let (ctr, rc) :=
        if threadsLog2 == 1 then runDepth1 deltaRo src baseHdrs ctr numDecls mask
        else if threadsLog2 == 2 then runDepth2 deltaRo src baseHdrs ctr numDecls mask
        else runDepth3 deltaRo src baseHdrs ctr numDecls mask
      ctr.freeThen rc

/-- Close the builder and its worker before starting the declaration checks. -/
@[noinline] def prepare (src baseHdrs : RoBytes) (consts : LinU32Vec) (wellKnown : LinU32Buf) :
    Option (LinBuf × UInt64 × UInt64 × UInt64) :=
  match Phase1Env.ofParsed src baseHdrs consts wellKnown with
  | none => none
  | some env =>
    let nd := env.src.numDecls.toUInt64
    let stOpt := if nd < 64 then TcState.alloc 2048 4096 256 256 256 0
      else TcState.alloc 131072 262144 4096 4096 2048 0
    match stOpt with
    | none => env.freeThen none
    | some st =>
      match Inductive.runPhase1 env st (nd * 2 + 1024) with
      | none => none
      | some (env, st, _, _, mask, tried) =>
        let env := st.freeThen env
        match env.snapshotDelta with
        | none => none
        | some (env, delta) => env.freeThen (some (delta, nd, mask, tried))

namespace Expect
open TypeChecker

structure Source where
  ro : RoBytes
  sec : KexpParse.Sections

@[noinline] def Source.name (x : Source) (i : UInt32) : NameRec :=
  NameRec.read x.ro (x.sec.names + 16*i.toUInt64)
@[noinline] def Source.expr (x : Source) (i : UInt64) : ExprRec :=
  ExprRec.read x.ro (x.sec.exprs + 24*i)
@[noinline] def Source.level (x : Source) (i : UInt64) : LevelRec :=
  LevelRec.read x.ro (x.sec.levels + 16*i)
@[noinline] def Source.arg (x : Source) (i : UInt32) : UInt32 :=
  x.ro.readU32LE (x.sec.aux + 4*i.toUInt64)

def equalBytes (r s : RoBytes) (i j n : UInt64) : Bool :=
  if n = 0 then true else
  r.getByte i == s.getByte j && equalBytes r s (i+1) (j+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- Compare components directly. A numeric component and its decimal
-- spelling, or a dotted string and a chain of strings, must stay distinct.
def sameName (v : EnvView) (x : Source) (i j : UInt32) (fuel : UInt64) : Bool :=
  if i == 0 || j == 0 then i == j else
  if fuel = 0 then false else
  let a := v.readName i
  let b := x.name j
  if a.tag != b.tag || a.b != b.b then false else
  let ok := if a.tag == NameTag.num then a.a == b.a else
    equalBytes v.ro x.ro (v.bytePoolOff + a.a.toUInt64) (64 + b.a.toUInt64) a.b.toUInt64
  ok && sameName v x a.parent b.parent (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def resolve (v : EnvView) (x : Source) (name : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  let id := (v.readConst (fuel-1).toUInt32).nameId
  if sameName v x id name name.toUInt64 then
    if (visible v id v.numDecls false).isSome then id else NONE_ID
  else resolve v x name (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

-- The parser guarantees children precede parents. Mark backwards, then
-- replace each mark with its local ID in one forward pass over each DAG.
-- Scratch layout is [levels | expressions | resolved constant names].
def markArgs (x : Source) (ids : LinU32Buf) (off : UInt32) (n : UInt64) : LinU32Buf :=
  if n = 0 then ids else
  markArgs x (ids.set (x.arg off).toUInt64 1) (off+1) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def markExprs (x : Source) (ids : LinU32Buf) (n : UInt64) : LinU32Buf :=
  if n = 0 then ids else
  let p := x.sec.nl
  let ids := if ids.get (p+n-1) == 0 then ids else
    let e := x.expr (n-1)
    if e.tag == ExprTag.sort then ids.set e.a.toUInt64 1
    else if e.tag == ExprTag.const then markArgs x ids e.b e.c.toUInt64
    else if e.tag == ExprTag.app then (ids.set (p+e.a.toUInt64) 1).set (p+e.b.toUInt64) 1
    else if e.tag == ExprTag.lam || e.tag == ExprTag.forallE || e.tag == ExprTag.letE then
      let ids := if e.tag == ExprTag.letE then ids.set (p+e.b.toUInt64) 1 else ids
      (ids.set (p+e.c.toUInt64) 1).set (p+e.d.toUInt64) 1
    else if e.tag == ExprTag.mdata then ids.set (p+e.a.toUInt64) 1
    else if e.tag == ExprTag.proj then ids.set (p+e.c.toUInt64) 1
    else ids
  markExprs x ids (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def markLevels (x : Source) (ids : LinU32Buf) (n : UInt64) : LinU32Buf :=
  if n = 0 then ids.set 0 0 else
  let l := x.level n
  let ids := if ids.get n == 0 then ids else
    if l.tag == LevelTag.succ then ids.set l.a.toUInt64 1
    else if l.tag == LevelTag.max || l.tag == LevelTag.imax then
      (ids.set l.a.toUInt64 1).set l.b.toUInt64 1
    else ids
  markLevels x ids (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def levels (v : LevelEnvView) (x : Source) (ids : LinU32Buf) (l : LevelArena)
    (n : UInt64) : Option (LinU32Buf × LevelArena) :=
  if n = 0 then some (ids,l) else
  let i := x.sec.nl-n
  if ids.get i == 0 then levels v x ids l (n-1) else
  let u := x.level i
  if u.tag != LevelTag.succ && u.tag != LevelTag.max && u.tag != LevelTag.imax then
    ids.freeThen (l.words.freeThen none) else
  let a := ids.get u.a.toUInt64
  let next := if u.tag == LevelTag.succ then Level.mkSucc v l a
    else Level.mkBinary v l u.tag a (ids.get u.b.toUInt64)
  match next with
  | none => ids.freeThen none
  | some (l,id) => levels v x (ids.set i id) l (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def args (v : EnvView) (x : Source) (ids : LinU32Buf) (s : TcState)
    (src dst sums : UInt32) (n : UInt64) : LinU32Buf × TcState :=
  if n = 0 then (ids,s) else
  let u := ids.get (x.arg src).toUInt64
  let s := putSummary v (put s dst u) sums u
  args v x ids s (src+1) (dst+1) (sums+2) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

@[noinline] def bigLit (x : Source) (s : TcState) (e : ExprRec) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    match BigNat.fromLeRoBytes n x.ro (64+e.a.toUInt64) e.b.toUInt64 with
    | none => a.freeThen (l.words.freeThen ({s with storage := .exhausted}, NONE_ID))
    | some (n,r) =>
      let (n,h) := BigNat.natHash n r
      let (a,id) := allocExpr a ⟨h &&& 0xffffffff, ExprTag.litNat, 0, 0, r.toUInt32, highWord r, 2⟩
      ({s with storage := .live a l n}, id)

@[noinline] def constOrProj (v : EnvView) (x : Source) (ids : LinU32Buf) (s : TcState)
    (e : ExprRec) : LinU32Buf × TcState × UInt32 :=
  let p := x.sec.nl
  let key := p + x.sec.ne + e.a.toUInt64
  let cachedId := ids.get key
  let name := if cachedId == 0 then resolve v x e.a v.numConsts.toUInt64 else cachedId
  if name == NONE_ID then (ids,s,NONE_ID) else
  let ids := ids.set key name
  if e.tag == ExprTag.proj then (ids, proj v s name e.b (ids.get (p+e.c.toUInt64))) else
  if e.c > ID_MASK / 3 then (ids,s,NONE_ID) else
  let (s,off) := reserveSlice s (3*e.c)
  if off == NONE_ID then (ids,s,NONE_ID) else
  let (ids,s) := args v x ids s e.b off (off+e.c) e.c.toUInt64
  (ids, constExpr v s name (LOCAL_BIT ||| off) e.c (off+e.c))

@[noinline] def node (v : EnvView) (x : Source) (ids : LinU32Buf) (s : TcState) (e : ExprRec) :
    LinU32Buf × TcState × UInt32 :=
  let p := x.sec.nl
  if e.tag == ExprTag.bvar then
    match s.storage with
    | .exhausted => (ids, {s with storage := .exhausted}, NONE_ID)
    | .live a l n =>
      let (a,id) := mkBVar a (packWords e.a e.b)
      (ids, {s with storage := .live a l n}, id)
  else if e.tag == ExprTag.sort then (ids, sortExpr v s (ids.get e.a.toUInt64))
  else if e.tag == ExprTag.const || e.tag == ExprTag.proj then constOrProj v x ids s e
  else if e.tag == ExprTag.app then
    (ids, app v s (ids.get (p+e.a.toUInt64)) (ids.get (p+e.b.toUInt64)))
  else if e.tag == ExprTag.lam || e.tag == ExprTag.forallE then
    (ids, binary v s e.tag 0 e.b (ids.get (p+e.c.toUInt64)) (ids.get (p+e.d.toUInt64)))
  else if e.tag == ExprTag.letE then
    (ids, letExpr v s 0 (ids.get (p+e.b.toUInt64)) (ids.get (p+e.c.toUInt64))
      (ids.get (p+e.d.toUInt64)) e.e)
  else if e.tag == ExprTag.litNat then
    (ids, if e.e == 1 then litSmall s (packWords e.c e.d) else bigLit x s e)
  else if e.tag == ExprTag.mdata then (ids,s,ids.get (p+e.a.toUInt64))
  else (ids,s,NONE_ID)

def exprs (v : EnvView) (x : Source) (ids : LinU32Buf) (s : TcState) (i n : UInt64) : Result :=
  let k := x.sec.nl+i
  if n = 0 then ids.freeThen (s,ids.get (k-1)) else
  if ids.get k == 0 then exprs v x ids s (i+1) (n-1) else
  let (ids,s,id) := node v x ids s (x.expr i)
  if id == NONE_ID then ids.freeThen (s,NONE_ID) else
  exprs v x (ids.set k id) s (i+1) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

-- Keep LCNF from reusing the consumed TcStorage on allocation failure.
@[noinline] def rejoin (a : LocalArena) (l : LevelArena) (n : NatArena) : TcStorage :=
  .live a l n

def internalize (v : EnvView) (x : Source) (s : TcState) (root : UInt64) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    match LinU32Buf.allocTag 731 (x.sec.nl+x.sec.ne+x.sec.nn) with
    | none => ({s with storage := rejoin a l n}, NONE_ID)
    | some ids =>
      let ids := markExprs x ((ids.fill 0).set (x.sec.nl+root) 1) (root+1)
      let count := x.sec.nl-1
      match levels (levelViewOfEnv v) x (markLevels x ids count) l count with
      | none => a.freeThen (n.limbs.freeThen ({s with storage := .exhausted}, NONE_ID))
      | some (ids,l) => exprs v x ids {s with storage := .live a l n} 0 (root+1)

def verify (v : EnvView) (target : UInt32) (x : Source) (hdrs : LinBuf) : Bool :=
  let r := x.ro
  let d := x.sec.decls
  if x.sec.nd != 1 || r.readU32LE d != DeclKind.ax || r.readU32LE (d+12) != 0 ||
      r.readU32LE (d+24) != 0 then hdrs.freeThen false else
  let root := (r.readU32LE (d+16)).toUInt64
  let h := hdrs.readU64LE (8*root)
  if hdrs.freeThen (hdrHasLooseBVars h || hdrHasFVar h || hdrHasMVar h || hdrHasUnivParam h) then
    false else
  match TcState.alloc 65536 131072 2048 4096 2048 (AxiomCheck.computeMagicMask v) with
  | none => false
  | some s =>
    let (s,id) := internalize v x (s.beginDecl v.numDecls 0 0 false) root
    if id == NONE_ID then s.freeThen false else
    let (s,ok) := checkTypeIsSort v s id 16000000
    if !ok || s.missedConst then s.freeThen false else
    let (s,eq) := isDefEq v s target id 16000000
    s.freeThen (eq && !s.missedConst)

def check (v : EnvView) (target : UInt32) (r : RoBytes) : Bool :=
  match parseKexp r with
  | none => false
  | some (src,hdrs,cs,wk) =>
    match cs.freeThen (wk.freeThen (KexpParse.sections src false)) with
    | none => hdrs.freeThen false
    | some sec => verify v target ⟨src,sec⟩ hdrs

end Expect

-- Seeds in quoteRootNames order. The bundle reaches the program families.
-- Constructors and recursors (including List.rec and List.Mem.rec) share
-- their inductive's declIdx. The And projections are separate definitions.
def defaultSpecRoot : ByteArray := "LambekProof.ClosedDeadArmBundle".toUTF8

def quoteSpecRootNames : ByteArray :=
  "List\nTrue\nAnd\nAnd.left\nAnd.right\nList.cons_ne_nil\nNat.pow_le_pow_right\nList.Mem\n".toUTF8

def collectRoots (v : EnvView) (names : RoBytes) (roots : LinU32Vec) (start n : UInt64) :
    Option LinU32Vec :=
  if n = 0 then
    if start == names.len then some roots else roots.freeThen none
  else
    let i := names.len-n
    if names.getByte i != 10 then collectRoots v names roots start (n-1) else
    let id := AxiomCheck.findNameIdByStr v (names.slice start (i-start))
    if id == NONE_ID || roots.spare == 0 then roots.freeThen none else
    collectRoots v names (roots.push id) (i+1) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def specHash (v : EnvView) (root : RoBytes) : Option Sha256.Digest :=
  let id := if root.len == 0 then AxiomCheck.findNameIdByStr v (RoBytes.ofByteArray defaultSpecRoot)
            else AxiomCheck.findNameIdByStr v root
  if id == NONE_ID then none else
  let names := RoBytes.ofByteArray quoteSpecRootNames
  match LinU32Vec.allocTag 732 9 with
  | none => none
  | some roots =>
    match collectRoots v names (roots.push id) 0 names.len with
    | none => none
    | some roots =>
      let (roots,hash) := AxiomCheck.hashDeclClosure v roots
      roots.freeThen hash

structure Checks where
  cert : RoBytes
  expect : RoBytes
  specRoot : RoBytes
  spec : Option Sha256.Digest
  printSpec : Bool

def checkCert (v : EnvView) (o : Checks) : Bool :=
  if o.cert.len == 0 then o.expect.len == 0 else
  match AxiomCheck.findConstByStr v o.cert with
  | none => false
  | some c =>
    if c.kind != ConstKind.thm || c.declIdx >= v.numDecls then false else
    let d := v.readDecl c.declIdx
    d.kind == DeclKind.thm && d.lparamsLen == 0 &&
      (o.expect.len == 0 || Expect.check v d.typeExprId o.expect)

structure Verdict where
  rc : UInt64
  count : UInt64
  digest : Option Sha256.Digest

def rejected : Verdict := ⟨1,0,none⟩

/-- All checks borrow the same sealed delta until the last worker and
certificate check have finished. Only scalars leave this scope. -/
@[noinline] def checkDelta (delta : LinBuf) (src baseHdrs : RoBytes) (numDecls mask tried : UInt64)
    (threadsLog2 : UInt32) (o : Checks) : Verdict :=
  let deltaRo := delta.toRoBytes
  let v := EnvView.ofDelta deltaRo src baseHdrs
  let (magicOk, mask) := AxiomCheck.verifyAndUpdateMagicMask v mask tried
  if !magicOk then rejected else
  let rc := runPhase2Work deltaRo src baseHdrs numDecls threadsLog2 mask
  if rc != 0 then ⟨rc,0,none⟩ else
  if !checkCert v o then rejected else
  if !o.printSpec && o.spec.isNone then ⟨0,numDecls,none⟩ else
  match specHash v o.specRoot with
  | none => rejected
  | some digest =>
    match o.spec with
    | some expected => if digest.beq expected then ⟨0,numDecls,some digest⟩ else rejected
    | none => ⟨0,numDecls,some digest⟩

@[noinline] def checkWithBaseHdrs (src : RoBytes) (baseHdrsBuf : LinBuf) (consts : LinU32Vec)
    (wellKnown : LinU32Buf) (threadsLog2 : UInt32) (o : Checks) : Verdict :=
  let baseHdrs := baseHdrsBuf.toRoBytes
  match prepare src baseHdrs consts wellKnown with
  | none => rejected
  | some (delta, nd, mask, tried) => checkDelta delta src baseHdrs nd mask tried threadsLog2 o

def checkParsed (parsed : Option ParsedKexp) (threadsLog2 : UInt32) (o : Checks) : Verdict :=
  match parsed with
  | none => rejected
  | some (src, baseHdrsBuf, consts, wellKnown) =>
    checkWithBaseHdrs src baseHdrsBuf consts wellKnown threadsLog2 o

def checkKexp (src : RoBytes) (threadsLog2 : UInt32) (o : Checks) : Verdict :=
  if threadsLog2 > 3 then ⟨3,0,none⟩ else
  checkParsed (parseKexp src) threadsLog2 o

def checkTranslated (buf : LinBuf) (threadsLog2 : UInt32) (o : Checks) : Verdict :=
  if threadsLog2 > 3 then buf.freeThen ⟨3,0,none⟩ else
  checkParsed (KexpParse.parseKexpTrusted buf.toRoBytes) threadsLog2 o

def checkTranslatedNdjson (buf : LinBuf) (threadsLog2 : UInt32) (o : Checks) : Verdict :=
  if threadsLog2 > 3 then buf.freeThen ⟨3,0,none⟩ else
  checkParsed (KexpParse.parseKexpFromNdjson buf.toRoBytes) threadsLog2 o

end LambekKernel.EnvCheck
