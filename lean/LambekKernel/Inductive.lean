import LambekKernel.TypeChecker
import LambekKernel.Quot
import LambekKernel.AxiomCheck

/-! Sequential checking of mutual inductive declarations. All section-local
objects live in the worker slab. Only closed terms reach the LENV suffix. -/
namespace LambekKernel.Inductive
open LambekStd Kexp TypeChecker

/-- Transient O(1) hash indices for Phase 1 name interning and constant
duplicate checking, replacing O(N^2) linear scans over all names/constants. -/
structure Phase1Idx where
  nameMap : LinU32Buf
  nameSynced : UInt32
  constMap : LinU32Buf
  constSynced : UInt32

@[noinline] def Phase1Idx.rejoin (nm : LinU32Buf) (ns : UInt32) (cm : LinU32Buf) (cs : UInt32) :
    Phase1Idx := ⟨nm, ns, cm, cs⟩

def Phase1Idx.freeThen {α : Type} (idx : Phase1Idx) (x : α) : α :=
  let ⟨nm, _, cm, _⟩ := idx
  nm.freeThen (cm.freeThen x)

inductive WaveStep where
  | failed
  | done (env : Phase1Env) (pidx : Phase1Idx) (st : TcState) (quotInit : Bool) (snapCount : UInt32)
      (mask tried : UInt64)
  | resnap (env : Phase1Env) (pidx : Phase1Idx) (st : TcState) (quotInit : Bool) (nextIdx : UInt32)
      (snapCount : UInt32) (mask tried : UInt64)

abbrev Attempt := Option (Phase1Env × Phase1Idx × TcState × Bool)

/- A section fixes the common parameters. Every family is represented by
a rigid local already applied to these parameters. This makes uniformity
a precondition of translation and keeps type checking independent of
future projections, eta and computation rules.

The queue and its rows live in auxU32. Zero is the end link (the queue
header is allocated first). Each family owns a contiguous constructor
table. Nested specializations append to the same queue during traversal. -/
namespace Q
def first : UInt32 := 0
def last : UInt32 := 1
def count : UInt32 := 2
def minors : UInt32 := 3
def flags : UInt32 := 4
def level : UInt32 := 5
def majorName : UInt32 := 6
def size : UInt32 := 7
end Q
namespace Family
def next : UInt32 := 0
def name : UInt32 := 1
def head : UInt32 := 2
def key : UInt32 := 3
def arity : UInt32 := 4
def indices : UInt32 := 5
def ctors : UInt32 := 6
def count : UInt32 := 7
def major : UInt32 := 8
def motive : UInt32 := 9
def recFn : UInt32 := 10
def recTy : UInt32 := 11
def recName : UInt32 := 12
def inputFlags : UInt32 := 13
def size : UInt32 := 14
end Family
namespace Intro
def name : UInt32 := 0
def typeId : UInt32 := 1
def head : UInt32 := 2
def fields : UInt32 := 3
def count : UInt32 := 4
def result : UInt32 := 5
def minor : UInt32 := 6
def rhs : UInt32 := 7
def size : UInt32 := 8
end Intro

/-- Parallel columns of expressions, local IDs, domains, names and
annotations. Reverse abstraction uses exactly the preceding ID slice. -/
structure Binders where
  off : UInt32
  len : UInt32

structure Block where
  decl : DeclRec
  params : Binders
  idx : UInt32
  depth : UInt64

def allocBinders (s : TcState) (len : UInt32) : Result :=
  if len > ID_MASK / 5 then (s, NONE_ID) else reserveSlice s (5*len)

def bindAt (v : EnvView) (s : TcState) (bs : Binders) (i ty name bi : UInt32) : Result :=
  let (s, x) := push s ty NONE_ID bi
  if x == NONE_ID then (s, NONE_ID) else
  let (s, t) := inspect v s x
  let p := bs.off+i
  let s := put (put s p x) (p+bs.len) t.a
  let s := put (put s (p+2*bs.len) ty) (p+3*bs.len) name
  (put s (p+4*bs.len) bi, x)

/-- Match Lean's consumeTypeAnnotations only at the binder domain root.
Check convertibility before erasing a wrapper from emitted terms. -/
def annotation (v : EnvView) (name arity : UInt32) : Bool :=
  let n := v.readName name
  if n.parent != 0 || n.tag != NameTag.str || n.b < 8 then false else
  let p := v.bytePoolOff+n.a.toUInt64
  let x := v.ro.readU64LE p
  if arity == 1 then
    (n.b == 8 && x == 0x6d6172615074756f) || -- outParam
    (n.b == 12 && x == 0x5074754f696d6573 && v.ro.readU32LE (p+8) == 0x6d617261) -- semiOutParam
  else
    (n.b == 8 && x == 0x6d6172615074706f) || -- optParam
    (n.b == 9 && x == 0x617261506f747561 && v.ro.getByte (p+8) == 109) -- autoParam

def consumeAnnotations (v : EnvView) (s : TcState) (ty : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s,NONE_ID) else
  let (s, t) := inspect v s ty
  if t.tag != ExprTag.app then (s,ty) else
  let (s, f) := inspect v s t.a
  let (s, h) := inspect v s (if f.tag == ExprTag.app then f.a else t.a)
  let arity : UInt32 := if f.tag == ExprTag.app then 2 else 1
  if h.tag != ExprTag.const || !annotation v h.a arity then (s,ty) else
  let arg := if arity == 1 then t.b else f.b
  let (s, ok) := isDefEq v s ty arg fuel
  if !ok then (s,NONE_ID) else consumeAnnotations v s arg (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def wrap (v : EnvView) (s : TcState) (bs : Binders) (tag body : UInt32) (depth fuel : UInt64) : Result :=
  if fuel = 0 then (s, body) else
  let i := (fuel-1).toUInt32
  let p := bs.off+i
  let (s, ty) := get s (p+2*bs.len)
  let (s, name) := get s (p+3*bs.len)
  let (s, bi) := get s (p+4*bs.len)
  let (s, ty) := consumeAnnotations v s ty depth
  let (s, dom) := closeMany v s ty (bs.off+bs.len) i depth
  let (s, e) := binary v s tag name bi dom body
  if e == NONE_ID then (s, NONE_ID) else wrap v s bs tag e depth (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def enclose (v : EnvView) (s : TcState) (bs : Binders) (tag body : UInt32) (depth : UInt64) : Result :=
  let (s, body) := closeMany v s body (bs.off+bs.len) bs.len depth
  wrap v s bs tag body depth bs.len.toUInt64

def takeParams (v : EnvView) (s : TcState) (b : Block) (ty i : UInt32)
    (first : Bool) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, ty) else
  let (s, t) := inspect v s ty
  if t.tag != ExprTag.forallE then (s, NONE_ID) else
  if first then
    -- Clean the common domains once, before handing the cache to relocation.
    let (s, dom) := consumeAnnotations v s t.c b.depth
    let (s, x) := bindAt v s b.params i dom t.a t.b
    let (s, r) := inst v s t.d x b.depth
    takeParams v s b r (i+1) first (fuel-1)
  else
    let (s, ok) := checkTypeIsSort v s t.c b.depth
    if !ok then (s, NONE_ID) else
    let (s, expected) := get s (b.params.off+2*b.params.len+i)
    let (s, eq) := isDefEq v s t.c expected b.depth
    if !eq then (s, NONE_ID) else
    let (s, x) := get s (b.params.off+i)
    let (s, r) := inst v s t.d x b.depth
    takeParams v s b r (i+1) first (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

/-- Count a dependent telescope modulo reduction. For constructor fields
the spine is syntactic, as in the wire declaration. -/
def countPi (v : EnvView) (s : TcState) (e acc : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, NONE_ID) else
  let (s, w) := whnf v s e fuel
  let (s, t) := inspect v s w
  if w == NONE_ID then (s, NONE_ID) else
  if t.tag != ExprTag.forallE then (s, acc) else
  let (s, x) := push s t.c NONE_ID t.b
  let (s, r) := inst v s t.d x fuel
  countPi v s r (acc+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def openPi (v : EnvView) (s : TcState) (bs : Binders) (e i : UInt32)
    (reduce : Bool) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, NONE_ID) else
  let (s, w) := if reduce then whnf v s e fuel else result s e
  if i == bs.len then result s w else
  let (s, t) := inspect v s w
  if t.tag != ExprTag.forallE then (s, NONE_ID) else
  let (s, x) := bindAt v s bs i t.c t.a t.b
  let (s, r) := inst v s t.d x fuel
  openPi v s bs r (i+1) reduce (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def telescope (v : EnvView) (s : TcState) (e : UInt32) (reduce : Bool) (depth : UInt64) :
    TcState × Binders × UInt32 :=
  let (s, mark) := save s
  let (s, len) := if reduce then countPi v s e 0 depth else countBinders v s e ExprTag.forallE 0 depth
  let (s, off) := allocBinders (restore s mark) len
  if off == NONE_ID then (s, ⟨0,0⟩, NONE_ID) else
  let bs : Binders := ⟨off,len⟩
  let (s, r) := openPi v s bs e 0 reduce depth
  (s, bs, r)

def setFlag (s : TcState) (mask : UInt32) : TcState :=
  let (s, flags) := get s Q.flags
  put s Q.flags (flags ||| mask)

def levelsFit (v : EnvView) (s : TcState) (u w : UInt32) : Decision :=
  if u == NONE_ID || w == NONE_ID then (s, false) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    match Level.isGeq (levelViewOfEnv v) l u w with
    | none => a.freeThen (n.limbs.freeThen ({s with storage := .exhausted}, false))
    | some (l, ok) => ({s with storage := .live a l n}, ok)

def initLevel (v : EnvView) (s : TcState) (u : UInt32) : Decision :=
  let (s, flags) := get s Q.flags
  let s := put s Q.level u
  if flags &&& InductFlags.isImpredicative != 0 then equiv v s u 0
  else (s, true)

/-- The key is absent for source families, and is the original specialized
type former (including its parameters) for each nested copy. -/
def enqueue (v : EnvView) (s : TcState) (b : Block) (name ty key nc inputFlags : UInt32) : Result :=
  if nc > ID_MASK / Intro.size then (s, NONE_ID) else
  let (s, bs, r) := telescope v s ty true b.depth
  let (s, t) := inspect v s r
  if t.tag != ExprTag.sort then (s, NONE_ID) else
  let (s, count) := get s Q.count
  let (s, level) := get s Q.level
  let (s, ok) := if count == 0 then initLevel v s t.a else equiv v s t.a level
  if !ok then (s, NONE_ID) else
  let (s, head) := push s ty NONE_ID 0
  let (s, p) := reserveSlice s Family.size
  let (s, cs) := reserveSlice s (nc*Intro.size)
  if head == NONE_ID || p == NONE_ID || cs == NONE_ID then (s, NONE_ID) else
  let (s, last) := get s Q.last
  let (s, minors) := get s Q.minors
  let s := put (put s (if count == 0 then Q.first else last+Family.next) p) Q.last p
  let s := put (put s Q.count (count+1)) Q.minors (minors+nc)
  let s := put (put s (p+Family.name) name) (p+Family.head) head
  let s := put (put s (p+Family.key) key) (p+Family.arity) bs.len
  let s := put (put s (p+Family.indices) bs.off) (p+Family.ctors) cs
  let s := put (put s (p+Family.count) nc) (p+Family.inputFlags) inputFlags
  (s, p)

def initCtors (v : EnvView) (s : TcState) (cs off : UInt32) (fuel : UInt64) : TcState :=
  if fuel = 0 then s else
  let s := put (put s (cs+Intro.name) (v.readAuxU32 off)) (cs+Intro.typeId) (v.readAuxU32 (off+1))
  initCtors v s (cs+Intro.size) (off+2) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

@[noinline] def positive (s : TcState) : Decision := (s, true)

def reservedName (v : EnvView) (id : UInt32) (fuel : UInt64) : Bool :=
  if fuel = 0 then false else
  let a := v.readName id
  if a.parent != 0 then reservedName v a.parent (fuel-1) else
  a.tag == NameTag.str && a.b == 7 &&
    ExprHeader.tailWord v.ro (v.bytePoolOff+a.a.toUInt64) 7 0 == 0x64657473656e5f
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

@[noinline] def cacheAllowed (s : TcState) (id : UInt32) (ok : Bool) : Decision :=
  if ok then (walkPut s id.toUInt64 1, true) else negative s

set_option wf.preprocess false in
/-- Reject access to the reserved _nested namespace, including through
structure names on projections. Inspect the wire terms before reduction. -/
def allowedNamesLoop (v : EnvView) (s : TcState) (id : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then negative s else
  let (s, hit) := walkGet s id.toUInt64
  if hit != NONE_ID then positive s else
  let t := v.readExpr id
  if t.tag == ExprTag.const then cacheAllowed s id (!reservedName v t.a t.a.toUInt64)
  else if t.tag == ExprTag.proj then
    if reservedName v t.a t.a.toUInt64 then negative s else
    let (s, ok) := allowedNamesLoop v s t.c (fuel-1)
    cacheAllowed s id ok
  else if t.tag == ExprTag.app then
    let (s, ok) := allowedNamesLoop v s t.a (fuel-1)
    if !ok then negative s else
    let (s, ok) := allowedNamesLoop v s t.b (fuel-1)
    cacheAllowed s id ok
  else if t.tag == ExprTag.lam || t.tag == ExprTag.forallE then
    let (s, ok) := allowedNamesLoop v s t.c (fuel-1)
    if !ok then negative s else
    let (s, ok) := allowedNamesLoop v s t.d (fuel-1)
    cacheAllowed s id ok
  else if t.tag == ExprTag.letE then
    let (s, ok) := allowedNamesLoop v s t.b (fuel-1)
    if !ok then negative s else
    let (s, ok) := allowedNamesLoop v s t.c (fuel-1)
    if !ok then negative s else
    let (s, ok) := allowedNamesLoop v s t.d (fuel-1)
    cacheAllowed s id ok
  else if t.tag == ExprTag.mdata then
    let (s, ok) := allowedNamesLoop v s t.a (fuel-1)
    cacheAllowed s id ok
  else cacheAllowed s id true
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt _hf

def allowedNames (v : EnvView) (s : TcState) (id : UInt32) (fuel : UInt64) : Decision :=
  allowedNamesLoop v (startWalk s) id fuel

def checkInductiveTypes (v : EnvView) (s : TcState) (b : Block) (off : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let name := v.readAuxU32 off
  let ty := v.readAuxU32 (off+1)
  let nc := v.readAuxU32 (off+3)
  let fl := v.readAuxU32 (off+4)
  let blockMask := InductFlags.isImpredicative ||| InductFlags.hasLargeElim
  let (s, allowOk) := allowedNames v s ty b.depth
  if !allowOk then negative s else
  let (s, ok) := checkTypeIsSort v s ty b.depth
  if !ok || (v.findConst name).isSome then negative s else
  let (s, qFlags) := get s Q.flags
  let first := off == b.decl.valExprId
  if !first && (fl &&& blockMask) != (qFlags &&& blockMask) then negative s else
  let s := if first then put s Q.flags (fl &&& blockMask) else s
  let (s, r) := takeParams v s b ty 0 first b.params.len.toUInt64
  let (s, p) := enqueue v s b name r NONE_ID nc fl
  if p == NONE_ID then negative s else
  let (s, cs) := get s (p+Family.ctors)
  let s := initCtors v s cs (v.readAuxU32 (off+2)) nc.toUInt64
  checkInductiveTypes v s b (off+5) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def findRow (s : TcState) (p col val : UInt32) (fuel : UInt64) : Result :=
  if p == 0 then (s, 0) else
  if fuel = 0 then (s, NONE_ID) else
  let (s, x) := get s (p+col)
  if x == val then (s, p) else
  let (s, next) := get s (p+Family.next)
  findRow s next col val (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

@[noinline] def cacheOccurs (s : TcState) (key : UInt64) (yes : Bool) : Decision :=
  if yes then positive s else (walkPut s key 0, false)

set_option wf.preprocess false in
/-- With target NONE_ID search for any rigid family local. Otherwise
search for a loose de Bruijn index (used by strict implicit inference). -/
def occursLoop (v : EnvView) (s : TcState) (e target : UInt32) (fuel : UInt64) : Decision :=
  if _hf : fuel = 0 then (markMissed s, true) else
  let (s, t) := inspect v s e
  let rigid := target == NONE_ID
  if t.tag == NONE_ID then (markMissed s, true) else
  if (if rigid then !hdrHasFVar t.hdr else hdrLooseBVarRange t.hdr <= target) then negative s else
  let key := packWords e target
  let (s, hit) := walkGet s key
  if hit != NONE_ID then negative s else
  if t.tag == ExprTag.bvar then cacheOccurs s key (!rigid && t.a == target)
  else if t.tag == ExprTag.fvar then
    let (s, first) := get s Q.first
    let (s, n) := get s Q.count
    let (s, p) := findRow s first Family.head e n.toUInt64
    cacheOccurs s key (p != 0)
  else if t.tag == ExprTag.app then
    let (s, yes) := occursLoop v s t.a target (fuel-1)
    if yes then positive s else
    let (s, yes) := occursLoop v s t.b target (fuel-1)
    cacheOccurs s key yes
  else if t.tag == ExprTag.mdata then
    let (s, yes) := occursLoop v s t.a target (fuel-1)
    cacheOccurs s key yes
  else if t.tag == ExprTag.proj then
    let (s, yes) := occursLoop v s t.c target (fuel-1)
    cacheOccurs s key yes
  else if t.tag == ExprTag.letE then
    let (s, yes) := occursLoop v s t.b target (fuel-1)
    if yes then positive s else
    let (s, yes) := occursLoop v s t.c target (fuel-1)
    if yes then positive s else
    let (s, yes) := occursLoop v s t.d (if rigid then target else target+1) (fuel-1)
    cacheOccurs s key yes
  else if t.tag == ExprTag.forallE || t.tag == ExprTag.lam then
    let (s, yes) := occursLoop v s t.c target (fuel-1)
    if yes then positive s else
    let (s, yes) := occursLoop v s t.d (if rigid then target else target+1) (fuel-1)
    cacheOccurs s key yes
  else cacheOccurs s key false
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt _hf

def occurs (v : EnvView) (s : TcState) (e target : UInt32) (fuel : UInt64) : Decision :=
  occursLoop v (startWalk s) e target fuel

def checkUniformLevels (v : EnvView) (off params : UInt32) (fuel : UInt64) : Bool :=
  if fuel = 0 then true else
  let l := v.readLevel (v.readAuxU32 off)
  l.tag == LevelTag.param && l.a == v.readAuxU32 params &&
    checkUniformLevels v (off+1) (params+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def checkUniformArgs (s : TcState) (args params : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let (s, a) := get s args
  let (s, p) := get s params
  if a != p then negative s else checkUniformArgs s (args+1) (params+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def sourceFamily (s : TcState) (p name : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, 0) else
  let (s, x) := get s (p+Family.name)
  if x == name then (s, p) else
  let (s, next) := get s (p+Family.next)
  sourceFamily s next name (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

/-- Only consume the parameter application. The outer applications and
their indices are visited separately, including under lambdas and lets. -/
def uniformHead (v : EnvView) (s : TcState) (b : Block) (e : UInt32) : Result :=
  let (s, h, n) := spine v s e b.depth
  if h == NONE_ID then (s, NONE_ID) else
  if n > b.params.len then (s, e) else
  let (s, f) := inspect v s h
  if f.tag != ExprTag.const then (s, e) else
  let (s, first) := get s Q.first
  let (s, p) := sourceFamily s first f.a b.decl.metaB.toUInt64
  if p == 0 then (s, e) else
  if p == NONE_ID || n != b.params.len || f.c != b.decl.lparamsLen ||
     !checkUniformLevels v f.b b.decl.lparamsOff f.c.toUInt64 then (s, NONE_ID) else
  let (s, fn, args, _) := collect v s e b.depth
  if fn == NONE_ID then (s, NONE_ID) else
  let (s, ok) := checkUniformArgs s args b.params.off n.toUInt64
  if !ok then (s, NONE_ID) else get s (p+Family.head)

def hasRecArg (v : EnvView) (s : TcState) (args : UInt32) (depth fuel : UInt64) : Decision :=
  if fuel = 0 then negative s else
  let (s, arg) := get s args
  let (s, yes) := occurs v s arg NONE_ID depth
  if yes then positive s else hasRecArg v s (args+1) depth (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def findNested (v : EnvView) (s : TcState) (p key : UInt32) (depth fuel : UInt64) : Result :=
  if p == 0 then (s, 0) else
  if fuel = 0 then (s, NONE_ID) else
  let (s, old) := get s (p+Family.key)
  let (s, same) := structEq v s old key depth
  if same then (s, p) else
  let (s, next) := get s (p+Family.next)
  findNested v s next key depth (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def specializeNested (v : EnvView) (s : TcState) (d : ConstRec) (f : ExprNode)
    (args : UInt32) (depth : UInt64) : Result :=
  let (s, ty) := specialize v s d f d.typeExprId depth
  applyParams v s ty args d.metaB depth

def copyCtors (v : EnvView) (s : TcState) (b : Block) (f : ExprNode)
    (args cs off : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let name := v.readInductAux off
  let (s, found) := lookupVisible v s name
  match found with
  | none => negative s
  | some d =>
    let (s, ty) := specializeNested v s d f args b.depth
    if ty == NONE_ID then negative s else
    let s := put (put s (cs+Intro.name) name) (cs+Intro.typeId) ty
    copyCtors v s b f args (cs+Intro.size) (off+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

/-- Recover the whole previous mutual declaration from declIdx, including
siblings which are absent from this particular occurrence. -/
def copyFamilies (v : EnvView) (s : TcState) (b : Block) (f : ExprNode)
    (args off : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let name := v.readAuxU32 off
  let (s, found) := lookupVisible v s name
  match found with
  | none => negative s
  | some d =>
    let (s, h) := sameLevels v s name f
    let (s, key) := apps v s h args d.metaB
    let (s, ok) := checkNestedKey v s key b.depth
    if !ok then negative s else
    let (s, ty) := specializeNested v s d f args b.depth
    let (s, bad) := occurs v s ty NONE_ID b.depth
    if bad then negative s else
    let (s, ok) := checkTypeIsSort v s ty b.depth
    if !ok then negative s else
    let (s, p) := enqueue v s b name ty key d.extraLen 0
    if p == NONE_ID then negative s else
    let (s, cs) := get s (p+Family.ctors)
    let (s, ok) := copyCtors v s b f args cs d.extraOff d.extraLen.toUInt64
    if !ok then negative s else copyFamilies v s b f args (off+5) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)
where
  checkNestedKey (v : EnvView) (s : TcState) (key : UInt32) (depth : UInt64) : Decision :=
    let (s, t) := inspect v s key
    if hdrHasLooseBVars t.hdr then negative s else
    let (s, ty) := inferType v s key false depth
    (s, ty != NONE_ID)

def nestedHead (v : EnvView) (s : TcState) (b : Block) (e : UInt32) : Result :=
  let (s, h, args, n) := collect v s e b.depth
  let (s, f) := inspect v s h
  if h == NONE_ID then (s, NONE_ID) else
  if f.tag != ExprTag.const then (s, e) else
  let (s, found) := lookupVisible v s f.a
  match found with
  | none => (s, NONE_ID)
  | some d =>
    if d.kind != ConstKind.induct || n < d.metaB then (s, e) else
    let (s, nested) := hasRecArg v s args b.depth d.metaB.toUInt64
    if !nested then (s, e) else
    let (s, key) := apps v s h args d.metaB
    if key == NONE_ID then (s, NONE_ID) else
    let (s, first) := get s Q.first
    let (s, p) := findNested v s first key b.depth b.depth
    if p == NONE_ID then (s, NONE_ID) else
    if p != 0 then
      let (s, x) := get s (p+Family.head)
      apps v s x (args+d.metaB) (n-d.metaB)
    else
      let prev := v.readDecl d.declIdx
      let (s, ok) := copyFamilies v s b f args prev.valExprId prev.metaB.toUInt64
      if !ok then (s, NONE_ID) else
      let (s, p) := findNested v s first key b.depth b.depth
      if p == 0 || p == NONE_ID then (s, NONE_ID) else
      let (s, x) := get s (p+Family.head)
      apps v s x (args+d.metaB) (n-d.metaB)

def tMemoProbe (memo : LinU64Buf) (key : UInt32) (slot fuel : UInt64) : LinU64Buf × UInt32 :=
  let entry := memo.get slot
  if entry == 0xffffffffffffffff then (memo, NONE_ID)
  else if entry.toUInt32 == key then (memo, highWord entry)
  else if fuel = 0 then (memo, NONE_ID)
  else tMemoProbe memo key ((slot + 1) &&& 4095) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def tMemoPutProbe (memo : LinU64Buf) (key val : UInt32) (slot fuel : UInt64) : LinU64Buf :=
  let entry := memo.get slot
  if entry == 0xffffffffffffffff || entry.toUInt32 == key then
    memo.set slot (packWords key val)
  else if fuel = 0 then
    memo.set slot (packWords key val)
  else tMemoPutProbe memo key val ((slot + 1) &&& 4095) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

@[noinline] def tMemoGet (memo : LinU64Buf) (key : UInt32) : LinU64Buf × UInt32 :=
  tMemoProbe memo key ((ExprHeader.mixHash32 0 key).toUInt64 &&& 4095) 7

@[noinline] def tMemoPut (memo : LinU64Buf) (key val : UInt32) : LinU64Buf :=
  if val == NONE_ID then memo else
  tMemoPutProbe memo key val ((ExprHeader.mixHash32 0 key).toUInt64 &&& 4095) 7

structure TransWork where
  st : TcState
  memo : LinU64Buf
  stack : LinU32Vec

inductive TransStep where
  | finish (s : TcState) (res : UInt32)
  | next (w : TransWork) (cur : UInt32) (up : Bool)

@[noinline] def pushFrame (stack : LinU32Vec) (e stage r0 r1 : UInt32) : Option LinU32Vec :=
  match stack.reserve 4 with
  | none => none
  | some stack => some ((((stack.push e).push stage).push r0).push r1)

@[noinline] def twFinish (s : TcState) (memo : LinU64Buf) (stack : LinU32Vec) (res : UInt32) : TransStep :=
  memo.freeThen (stack.freeThen (.finish s res))

@[noinline] def twPush (s : TcState) (memo : LinU64Buf) (stack : LinU32Vec)
    (e stage r0 r1 nextCur : UInt32) : TransStep :=
  match pushFrame stack e stage r0 r1 with
  | none => memo.freeThen (.finish s NONE_ID)
  | some stack => .next ⟨s, memo, stack⟩ nextCur false

@[noinline] def translateStep (v : EnvView) (w : TransWork) (b : Block) (nested : Bool)
    (cur : UInt32) (up : Bool) : TransStep :=
  let ⟨s, memo, stack⟩ := w
  if up then
    if stack.len == 0 then twFinish s memo stack cur else
    let base := stack.len - 4
    let orig := stack.get base
    let stage := stack.get (base + 1)
    let r0 := stack.get (base + 2)
    let r1 := stack.get (base + 3)
    let stack := stack.truncate base
    let (s, t) := inspect v s orig
    if stage == 0 then
      let unchanged := if t.tag == ExprTag.proj then cur == t.c else cur == t.a
      let (s, out) := if unchanged then (s, orig)
        else if t.tag == ExprTag.proj then proj v s t.a t.b cur
        else metadataExpr v s cur
      .next ⟨s, tMemoPut memo orig out, stack⟩ out true
    else if stage == 1 then
      let right := if t.tag == ExprTag.app then t.b else t.d
      twPush s memo stack orig 2 cur 0 right
    else if stage == 2 then
      let l := if t.tag == ExprTag.app then t.a else t.c
      let r := if t.tag == ExprTag.app then t.b else t.d
      let (s, out) := if r0 == l && cur == r then (s, orig)
        else binary v s t.tag t.a t.b r0 cur
      .next ⟨s, tMemoPut memo orig out, stack⟩ out true
    else if stage == 3 then
      twPush s memo stack orig 4 cur 0 t.c
    else if stage == 4 then
      twPush s memo stack orig 5 r0 cur t.d
    else
      let (s, out) := if r0 == t.b && r1 == t.c && cur == t.d then (s, orig)
        else letExpr v s t.a r0 r1 cur t.e
      .next ⟨s, tMemoPut memo orig out, stack⟩ out true
  else
    let (memo, hit) := tMemoGet memo cur
    if hit != NONE_ID then .next ⟨s, memo, stack⟩ hit true else
    let (s, t) := inspect v s cur
    if t.tag == NONE_ID then twFinish s memo stack NONE_ID else
    if nested && !hdrHasFVar t.hdr then .next ⟨s, memo, stack⟩ cur true else
    let (s, r) := if t.tag == ExprTag.app || t.tag == ExprTag.const then
        if nested then nestedHead v s b cur else uniformHead v s b cur
      else result s cur
    if r == NONE_ID then twFinish s memo stack NONE_ID else
    if r != cur then .next ⟨s, tMemoPut memo cur r, stack⟩ r true else
    if t.tag == ExprTag.app || t.tag == ExprTag.forallE || t.tag == ExprTag.lam then
      let l := if t.tag == ExprTag.app then t.a else t.c
      twPush s memo stack cur 1 0 0 l
    else if t.tag == ExprTag.letE then
      twPush s memo stack cur 3 0 0 t.b
    else if t.tag == ExprTag.proj then
      twPush s memo stack cur 0 0 0 t.c
    else if t.tag == ExprTag.mdata then
      twPush s memo stack cur 0 0 0 t.a
    else .next ⟨s, tMemoPut memo cur cur, stack⟩ cur true

def translateIter (v : EnvView) (w : TransWork) (b : Block) (nested : Bool)
    (cur : UInt32) (up : Bool) (steps : UInt64) : Result :=
  if steps = 0 then
    let ⟨s, memo, stack⟩ := w
    memo.freeThen (stack.freeThen (s, NONE_ID))
  else if cur == NONE_ID then
    let ⟨s, memo, stack⟩ := w
    memo.freeThen (stack.freeThen (s, NONE_ID))
  else
  match translateStep v w b nested cur up with
  | .finish s res => (s, res)
  | .next w cur up => translateIter v w b nested cur up (steps - 1)
termination_by steps.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def translateSmall (v : EnvView) (s : TcState) (b : Block) (e : UInt32)
    (nested : Bool) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, NONE_ID) else
  let (s, t) := inspect v s e
  if t.tag == NONE_ID then (s, NONE_ID) else
  if nested && !hdrHasFVar t.hdr then (s, e) else
  let (s, r) := if t.tag == ExprTag.app || t.tag == ExprTag.const then
      if nested then nestedHead v s b e else uniformHead v s b e
    else result s e
  if r != e then result s r else
  if t.tag == ExprTag.app || t.tag == ExprTag.forallE || t.tag == ExprTag.lam then
    let l := if t.tag == ExprTag.app then t.a else t.c
    let r := if t.tag == ExprTag.app then t.b else t.d
    let (s, x) := translateSmall v s b l nested (fuel-1)
    if x == NONE_ID then (s, NONE_ID) else
    let (s, y) := translateSmall v s b r nested (fuel-1)
    if x == l && y == r then (s, e) else binary v s t.tag t.a t.b x y
  else if t.tag == ExprTag.letE then
    let (s, ty) := translateSmall v s b t.b nested (fuel-1)
    let (s, x) := translateSmall v s b t.c nested (fuel-1)
    let (s, y) := translateSmall v s b t.d nested (fuel-1)
    if ty == t.b && x == t.c && y == t.d then (s, e) else letExpr v s t.a ty x y t.e
  else if t.tag == ExprTag.proj then
    let (s, x) := translateSmall v s b t.c nested (fuel-1)
    if x == t.c then (s, e) else proj v s t.a t.b x
  else if t.tag == ExprTag.mdata then
    let (s, x) := translateSmall v s b t.a nested (fuel-1)
    if x == t.a then (s, e) else metadataExpr v s x
  else (s, e)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def translate (v : EnvView) (s : TcState) (b : Block) (e : UInt32)
    (nested : Bool) (fuel : UInt64) : Result :=
  let (s, t) := inspect v s e
  if t.tag == NONE_ID then (s, NONE_ID) else
  if nested && !hdrHasFVar t.hdr then (s, e) else
  if hdrDepth t.hdr < 10 then translateSmall v s b e nested fuel else
  match LinU64Buf.allocTag 701 4096 with
  | none => (s, NONE_ID)
  | some memo =>
    match LinU32Vec.allocTag 702 256 with
    | none => memo.freeThen (s, NONE_ID)
    | some stack =>
      translateIter v ⟨s, memo.fill 0xffffffffffffffff, stack⟩ b nested e false (fuel * 8 + 1024)

def validApp (v : EnvView) (s : TcState) (e : UInt32) (depth : UInt64) :
    TcState × UInt32 × UInt32 × UInt32 :=
  let (s, h, args, n) := collect v s e depth
  let (s, first) := get s Q.first
  let (s, p) := findRow s first Family.head h depth
  if h == NONE_ID || p == 0 || p == NONE_ID then (s, NONE_ID, 0, 0) else
  let (s, arity) := get s (p+Family.arity)
  let (s, bad) := hasRecArg v s args depth n.toUInt64
  (s, if bad || n != arity then NONE_ID else p, args, n)

def checkPositivity (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then negative s else
  let (s, w) := whnf v s e fuel
  if w == NONE_ID then negative s else
  let (s, yes) := occurs v s w NONE_ID fuel
  if !yes then positive s else
  let (s, t) := inspect v s w
  if t.tag != ExprTag.forallE then
    let (s, p, _, _) := validApp v s w fuel
    (s, p != NONE_ID)
  else
    let (s, bad) := occurs v s t.c NONE_ID fuel
    if bad then negative s else
    let (s, x) := push s t.c NONE_ID t.b
    let (s, body) := inst v s t.d x fuel
    checkPositivity v s body (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def inIndices (s : TcState) (x args : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then negative s else
  let (s, y) := get s args
  if x == y then positive s else inIndices s x (args+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def checkField (v : EnvView) (s : TcState) (b : Block) (ty : UInt32) : Decision :=
  let (s, u) := typeLevel v s ty false b.depth
  if u == NONE_ID then negative s else
  let (s, flags) := get s Q.flags
  let (s, level) := get s Q.level
  let (s, fits) := if flags &&& InductFlags.isImpredicative != 0 then (s, true)
    else levelsFit v s level u
  if !fits then negative s else
  let (s, yes) := occurs v s ty NONE_ID b.depth
  if !yes then positive s else
  let s := setFlag s InductFlags.isRec
  let (s, w) := whnf v s ty b.depth
  let (s, t) := inspect v s w
  let (s, recArg) := occurs v s w NONE_ID b.depth
  let s := if t.tag == ExprTag.forallE && recArg then setFlag s InductFlags.isReflexive else s
  if b.decl.metaA != 0 then positive s else checkPositivity v s w b.depth

def checkFields (v : EnvView) (s : TcState) (b : Block) (fs : Binders) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let i := fs.off+(fuel-1).toUInt32
  let (s, ty) := get s (i+2*fs.len)
  let (s, ok) := checkField v s b ty
  if !ok then negative s else checkFields v s b fs (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def prepareCtor (v : EnvView) (s : TcState) (b : Block) (ty : UInt32) (original : Bool) : Result :=
  if !original then (s, ty) else
  let (s, allowOk) := allowedNames v s ty b.depth
  if !allowOk then (s, NONE_ID) else
  let (s, t) := takeParams v s b ty 0 false b.params.len.toUInt64
  let (s, t) := translate v s b t false b.depth
  let (s, ok) := checkTypeIsSort v s t b.depth
  (s, if ok then t else NONE_ID)

def checkConstructors (v : EnvView) (s : TcState) (b : Block) (p cs : UInt32)
    (original : Bool) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let (s, name) := get s (cs+Intro.name)
  if original && (v.findConst name).isSome then negative s else
  let (s, ty) := get s (cs+Intro.typeId)
  let (s, ty) := prepareCtor v s b ty original
  let (s, ty) := translate v s b ty true b.depth
  let (s, ok) := checkTypeIsSort v s ty b.depth
  if !ok then negative s else
  let (s, head) := push s ty NONE_ID 0
  let (s, fs, r) := telescope v s ty false b.depth
  let (s, owner, _, _) := validApp v s r b.depth
  if head == NONE_ID || owner != p then negative s else
  let (s, ok) := checkFields v s b fs fs.len.toUInt64
  if !ok then negative s else
  let s := put (put s (cs+Intro.head) head) (cs+Intro.fields) fs.off
  let s := put (put s (cs+Intro.count) fs.len) (cs+Intro.result) r
  checkConstructors v s b p (cs+Intro.size) original (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def checkQueue (v : EnvView) (s : TcState) (b : Block) (p : UInt32) (fuel : UInt64) : Decision :=
  if p == 0 then positive s else
  if fuel = 0 then negative s else
  let (s, cs) := get s (p+Family.ctors)
  let (s, nc) := get s (p+Family.count)
  let (s, key) := get s (p+Family.key)
  let (s, ok) := checkConstructors v s b p cs (key == NONE_ID) nc.toUInt64
  if !ok then negative s else
  let (s, next) := get s (p+Family.next)
  checkQueue v s b next (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def levelNeverZero (v : EnvView) (s : TcState) (u : UInt32) : Decision :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, false)
  | .live a l n =>
    let (l, nz) := Level.isNeverZero (levelViewOfEnv v) l u
    ({s with storage := .live a l n}, nz)

def validateSourceFlags (s : TcState) (b : Block) (p : UInt32)
    (isImp isRec isNested isPropLevel : Bool) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let (s, fl) := get s (p+Family.inputFlags)
  let (s, ni) := get s (p+Family.arity)
  let (s, cs) := get s (p+Family.ctors)
  let (s, nc) := get s (p+Family.count)
  let wantK := fl &&& InductFlags.isK != 0
  let wantProj := fl &&& InductFlags.hasProjections != 0
  let wantEta := fl &&& InductFlags.hasEta != 0
  let (s, kOk) := if !wantK then positive s else
    if b.decl.metaB != 1 || isNested || !isPropLevel || nc != 1 then negative s else
    let (s, nf) := get s (cs+Intro.count)
    (s, nf == 0)
  let projOk := !wantProj || (!isImp && nc == 1 && ni == 0)
  let etaOk := !wantEta || (wantProj && !isRec && !isNested)
  if !kOk || !projOk || !etaOk then negative s else
  let full := fl ||| (if isRec then InductFlags.isRec else 0) |||
    (if isNested then InductFlags.isNested else 0)
  let s := put s (p+Family.inputFlags) full
  let (s, next) := get s (p+Family.next)
  validateSourceFlags s b next isImp isRec isNested isPropLevel (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def validateFlags (v : EnvView) (s : TcState) (b : Block) (first : UInt32) : TcState × Option UInt32 :=
  let (s, qFlags) := get s Q.flags
  let (s, n) := get s Q.count
  let (s, level) := get s Q.level
  let isImp := qFlags &&& InductFlags.isImpredicative != 0
  let hasLarge := qFlags &&& InductFlags.hasLargeElim != 0
  let isRec := qFlags &&& InductFlags.isRec != 0
  let isNested := n > b.decl.metaB
  let (s, isPropLevel) := equiv v s level 0
  let (s, neverZero) := levelNeverZero v s level
  if isImp && (!isPropLevel || hasLarge) then (s, none) else
  let (s, ok) := validateSourceFlags s b first isImp isRec isNested isPropLevel b.decl.metaB.toUInt64
  if !ok then (s, none) else
  let (s, firstFl) := get s (first+Family.inputFlags)
  let (s, firstNc) := get s (first+Family.count)
  let largeOk := !hasLarge || (!isImp && (neverZero ||
    (b.decl.metaB == 1 && !isNested &&
      (firstNc == 0 || firstFl &&& InductFlags.isK != 0 || firstFl &&& InductFlags.hasEta != 0))))
  if !largeOk then (s, none) else
  let blockFlags := (qFlags &&& (InductFlags.isRec ||| InductFlags.isImpredicative ||| InductFlags.hasLargeElim)) |||
    (if isNested then InductFlags.isNested else 0) |||
    (if b.decl.metaB == 1 && !isNested then (firstFl &&& InductFlags.isK) else 0)
  (s, some blockFlags)

structure RecContext where
  block : Block
  pre : Binders
  motives : UInt32
  flags : UInt32
  target : UInt32

def getFields (s : TcState) (c : UInt32) : TcState × Binders :=
  let (s, off) := get s (c+Intro.fields)
  let (s, len) := get s (c+Intro.count)
  (s, ⟨off,len⟩)

def getIndices (s : TcState) (p : UInt32) : TcState × Binders :=
  let (s, off) := get s (p+Family.indices)
  let (s, len) := get s (p+Family.arity)
  (s, ⟨off,len⟩)

def bindOne (v : EnvView) (s : TcState) (x tag name body : UInt32) (depth : UInt64) : Result :=
  let (s, f) := inspect v s x
  if f.tag != ExprTag.fvar then (s, NONE_ID) else
  let (s, ty) := lookupLocal s f.a false
  let (s, r) := closeOne v s body f.a depth
  binary v s tag name 0 ty r

/- Name recipes are local handles too. Defer interning until the
snapshot attempt has succeeded. Slots hold kind, argument, owner and
a memoized absolute name ID. -/
namespace BinderName
def major : UInt32 := 0
def motive : UInt32 := 1
def minor : UInt32 := 2
def ih : UInt32 := 3
end BinderName

def binderName (s : TcState) (kind arg parent : UInt32) : Result :=
  let (s, off) := reserveSlice s 4
  if off == NONE_ID then (markMissed s,0) else
  let s := put (put (put s off kind) (off+1) arg) (off+2) parent
  (s,LOCAL_BIT ||| off)

/-- All motive types are formed before any minor premise. -/
def makeMotives (v : EnvView) (s : TcState) (ctx : RecContext) (p i : UInt32)
    (fuel : UInt64) : Decision :=
  if p == 0 then (s, i == ctx.motives) else
  if fuel = 0 then negative s else
  let (s, idx) := getIndices s p
  let (s, h) := get s (p+Family.head)
  let (s, ty) := apps v s h idx.off idx.len
  let (s, major) := push s ty NONE_ID 0
  let (s, t) := get s Q.majorName
  let (s, r) := binary v s ExprTag.forallE t 0 ty ctx.target
  let (s, r) := enclose v s idx ExprTag.forallE r ctx.block.depth
  let (s, name) := binderName s BinderName.motive (if ctx.motives == 1 then 0 else i+1) 0
  let (s, motive) := bindAt v s ctx.pre i r name 0
  if major == NONE_ID || motive == NONE_ID then negative s else
  let s := put (put s (p+Family.major) major) (p+Family.motive) motive
  let (s, next) := get s (p+Family.next)
  makeMotives v s ctx next (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def conclusion (v : EnvView) (s : TcState) (ctx : RecContext)
    (p args n obj : UInt32) (call : Bool) : Result :=
  let (s, fn) := get s (p + if call then Family.recFn else Family.motive)
  let (s, fn) := if call then apps v s fn ctx.pre.off ctx.pre.len else result s fn
  let (s, fn) := apps v s fn args n
  app v s fn obj

/-- A recursive field has shape Π xs, I is. In a minor premise add
Π xs, motive is (f xs). In a rule pass λ xs, rec pre is (f xs).
Returning zero as the field owner means no induction hypothesis. -/
def recursiveField (v : EnvView) (s : TcState) (ctx : RecContext) (x ty : UInt32)
    (call : Bool) : TcState × UInt32 × UInt32 :=
  let depth := ctx.block.depth
  let (s, yes) := occurs v s ty NONE_ID depth
  if !yes then (s, 0, 0) else
  let (s, xs, body) := telescope v s ty true depth
  if body == NONE_ID then (s, 0, NONE_ID) else
  let (s, p, args, n) := validApp v s body depth
  if p == NONE_ID then (s, 0, 0) else
  let (s, obj) := apps v s x xs.off xs.len
  let (s, e) := conclusion v s ctx p args n obj call
  let (s, r) := enclose v s xs (if call then ExprTag.lam else ExprTag.forallE) e depth
  (s, p, r)

def hypotheses (v : EnvView) (s : TcState) (ctx : RecContext) (fs : Binders)
    (body : UInt32) (call : Bool) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, body) else
  let i := if call then fs.len-fuel.toUInt32 else (fuel-1).toUInt32
  let (s, x) := get s (fs.off+i)
  let (s, dom) := get s (fs.off+2*fs.len+i)
  let (s, p, ih) := recursiveField v s ctx x dom call
  if ih == NONE_ID then (s, NONE_ID) else
  if p == 0 then hypotheses v s ctx fs body call (fuel-1) else
  let (s, r) := if call then app v s body ih else
    let (s, field) := get s (fs.off+3*fs.len+i)
    let (s, name) := binderName s BinderName.ih field 0
    binary v s ExprTag.forallE name 0 ih body
  hypotheses v s ctx fs r call (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def introResult (v : EnvView) (s : TcState) (ctx : RecContext) (c : UInt32)
    (fs : Binders) (call : Bool) : Result :=
  let (s, x) := get s (c+Intro.head)
  let (s, obj) := apps v s x fs.off fs.len
  let (s, r) := get s (c+Intro.result)
  let (s, p, args, n) := validApp v s r ctx.block.depth
  if p == NONE_ID then (s, NONE_ID) else conclusion v s ctx p args n obj call

def makeMinor (v : EnvView) (s : TcState) (ctx : RecContext) (c i parent : UInt32) : Decision :=
  let (s, fs) := getFields s c
  let (s, r) := introResult v s ctx c fs false
  let (s, r) := hypotheses v s ctx fs r false fs.len.toUInt64
  let (s, r) := enclose v s fs ExprTag.forallE r ctx.block.depth
  let (s, ctor) := get s (c+Intro.name)
  let (s, name) := binderName s BinderName.minor ctor parent
  let (s, x) := bindAt v s ctx.pre i r name 0
  (put s (c+Intro.minor) x, x != NONE_ID)

def makeRecType (v : EnvView) (s : TcState) (ctx : RecContext) (p : UInt32) : Decision :=
  let (s, idx) := getIndices s p
  let (s, m) := get s (p+Family.major)
  let (s, r) := conclusion v s ctx p idx.off idx.len m false
  let (s, t) := get s Q.majorName
  let (s, r) := bindOne v s m ExprTag.forallE t r ctx.block.depth
  let (s, r) := enclose v s idx ExprTag.forallE r ctx.block.depth
  let (s, r) := enclose v s ctx.pre ExprTag.forallE r ctx.block.depth
  let (s, ok) := checkTypeIsSort v s r ctx.block.depth
  if !ok then negative s else
  let (s, x) := push s r NONE_ID 0
  (put (put s (p+Family.recFn) x) (p+Family.recTy) r, x != NONE_ID)

/-- Compare the type of the beta-reduced RHS with the type inferred
from the actual recursive application at this constructor. In particular,
a well-typed but underapplied minor is insufficient. -/
def checkRule (v : EnvView) (s : TcState) (ctx : RecContext) (c : UInt32)
    (fs : Binders) (rhs : UInt32) : Decision :=
  let depth := ctx.block.depth
  let (s, lhs) := introResult v s ctx c fs true
  let (s, expected) := inferType v s lhs false depth
  let (s, body) := dropLams v s rhs (ctx.pre.len.toUInt64+fs.len.toUInt64)
  let (s, body) := instMany v s body fs.off fs.len depth
  let (s, body) := instMany v s body ctx.pre.off ctx.pre.len depth
  let (s, actual) := inferType v s body false depth
  isDefEq v s actual expected depth

def makeRule (v : EnvView) (s : TcState) (ctx : RecContext) (c : UInt32) : Decision :=
  let (s, fs) := getFields s c
  let (s, minor) := get s (c+Intro.minor)
  let (s, r) := apps v s minor fs.off fs.len
  let (s, r) := hypotheses v s ctx fs r true fs.len.toUInt64
  let (s, r) := enclose v s fs ExprTag.lam r ctx.block.depth
  let (s, r) := enclose v s ctx.pre ExprTag.lam r ctx.block.depth
  let (s, ok) := checkRule v s ctx c fs r
  (put s (c+Intro.rhs) r, ok)

inductive Stage where
  | minors | types | rules

def makeClauses (v : EnvView) (s : TcState) (ctx : RecContext) (parent c i : UInt32)
    (rules : Bool) (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let (s, ok) := if rules then makeRule v s ctx c else makeMinor v s ctx c i parent
  if !ok then negative s else makeClauses v s ctx parent (c+Intro.size) (i+1) rules (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def makeStage (v : EnvView) (s : TcState) (ctx : RecContext) (p i : UInt32)
    (stage : Stage) (fuel : UInt64) : Decision :=
  if p == 0 then (s, i == ctx.pre.len) else
  if fuel = 0 then negative s else
  let (s, cs) := get s (p+Family.ctors)
  let (s, nc) := get s (p+Family.count)
  let (s, parent) := get s (p+Family.name)
  let (s, ok) := match stage with
    | .minors => makeClauses v s ctx parent cs i false nc.toUInt64
    | .types => makeRecType v s ctx p
    | .rules => makeClauses v s ctx parent cs i true nc.toUInt64
  if !ok then negative s else
  let (s, next) := get s (p+Family.next)
  makeStage v s ctx next (i+nc) stage (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def synthesize (v : EnvView) (s : TcState) (ctx : RecContext) (first : UInt32) : Decision :=
  let n := ctx.motives
  let depth := ctx.block.depth
  let (s, name) := binderName s BinderName.major 0 0
  let (s, ok) := makeMotives v (put s Q.majorName name) ctx first 0 depth
  if !ok then negative s else
  let (s, ok) := makeStage v s ctx first n .minors depth
  if !ok then negative s else
  let (s, ok) := makeStage v s ctx first n .types depth
  if !ok then negative s else
  if ctx.flags &&& InductFlags.hasLargeElim == 0 then positive s else
  makeStage v s ctx first n .rules depth

/-- Alpha-rename the fresh universe to an unused wire name while checking.
The definitionally transparent local keeps the extra level out of the
wire parameter slice. Only its final spelling is interned at publication. -/
def unusedParam (v : EnvView) (d : DeclRec) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then NONE_ID else
  let id := (fuel-1).toUInt32
  let off := v.auxU32Off + 4*d.lparamsOff.toUInt64
  let n := d.lparamsLen.toUInt64
  if Level.findParam v.ro off 0 n id == n then id else unusedParam v d (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def motiveSort (v : EnvView) (s : TcState) (d : DeclRec) (flags : UInt32) : Result :=
  if flags &&& InductFlags.hasLargeElim == 0 then sortExpr v s 0 else
  let id := unusedParam v d v.numNames.toUInt64
  if id == NONE_ID then (s,NONE_ID) else
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    match Level.mkParam l id with
    | none => a.freeThen (n.limbs.freeThen ({s with storage := .exhausted}, NONE_ID))
    | some (l,u) =>
      let (s, val) := sortExpr v {s with storage := .live a l n} u
      let (s, ty) := sortSuccessor v s u
      if val == NONE_ID then (s,NONE_ID) else push s ty val 0

def validate (v : EnvView) (s : TcState) (b : Block) : TcState × Option RecContext :=
  let d := b.decl
  let (s, ok) := checkInductiveTypes v s b d.valExprId d.metaB.toUInt64
  if !ok then (s, none) else
  let (s, first) := get s Q.first
  let (s, ok) := checkQueue v s b first b.depth
  if !ok then (s, none) else
  let (s, flagsOpt) := validateFlags v s b first
  match flagsOpt with
  | none => (s, none)
  | some flags =>
    let (s, n) := get s Q.count
    let (s, m) := get s Q.minors
    let (s, off) := allocBinders s (n+m)
    if off == NONE_ID then (s, none) else
    let (s, target) := motiveSort v s d flags
    let ctx : RecContext := ⟨b, ⟨off,n+m⟩, n, flags, target⟩
    let (s, ok) := synthesize v s ctx first
    if !ok || s.missedConst then (s, none) else (s, some ctx)

/- Name interning. The numeric suffix is decimal, including for indices
larger than nine. The same bytes feed the name hash and the LENV pool. -/
structure Label where
  stem : UInt64
  len : UInt32
  index : UInt32

def decimalScale (fuel : UInt64) : UInt32 :=
  if fuel = 0 then 1 else
  10 * decimalScale (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def digits (n acc : UInt32) (fuel : UInt64) : UInt32 :=
  if fuel = 0 then acc else
  if n < 10 then acc+1 else digits (n/10) (acc+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def labelLen (l : Label) : UInt32 :=
  if l.index == 0 then l.len else digits l.index (l.len+1) 10

def labelByte (l : Label) (i : UInt32) : UInt8 :=
  if i < l.len then (l.stem >>> (8*i.toUInt64)).toUInt8
  else if i == l.len then 95
  else ((l.index / decimalScale (labelLen l-i-1).toUInt64) % 10).toUInt8 + 48

def labelWord (l : Label) (start : UInt32) (fuel : UInt64) : UInt64 :=
  if fuel = 0 then 0 else
  (labelWord l (start+1) (fuel-1) <<< 8) ||| (labelByte l start).toUInt64
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

open ExprHeader in
def labelHash (parent : UInt64) (l : Label) : UInt64 :=
  let n := (labelLen l).toUInt64
  let h := 11 ^^^ (n * multiplier)
  let k := (if n < 8 then 0 else labelWord l 0 8) * multiplier
  let h := if n >= 8 then (h ^^^ ((k ^^^ (k >>> 47)) * multiplier)) * multiplier else h
  let h := if n%8 == 0 then h else
    (h ^^^ labelWord l (if n < 8 then 0 else 8) (n%8)) * multiplier
  let h := (h ^^^ (h >>> 47)) * multiplier
  mixHash64 parent (h ^^^ (h >>> 47))

/-- A component is a slice of the input followed by an optional
synthesized suffix, or an unchanged numeric component. -/
structure Component where
  src : NameRec
  tail : Label

def componentByte (v : KexpView) (c : Component) (i : UInt32) : UInt8 :=
  if i < c.src.b then v.ro.getByte (v.bytePoolOff+c.src.a.toUInt64+i.toUInt64)
  else labelByte c.tail (i-c.src.b)

def sameComponent (v : KexpView) (bs : LinBuf) (off : UInt64) (c : Component) (fuel : UInt64) :
    LinBuf × Bool :=
  if fuel = 0 then (bs, true) else
  let p := off+fuel-1
  let x := if p < v.numStrBytes.toUInt64 then v.ro.getByte (v.bytePoolOff+p)
    else bs.getByte (p-v.numStrBytes.toUInt64)
  if componentByte v c (fuel-1).toUInt32 != x then (bs, false) else sameComponent v bs off c (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def hashByteSeq (v : KexpView) (bs : LinBuf) (off : UInt64) (i fuel h : UInt64) : LinBuf × UInt64 :=
  if fuel = 0 then (bs, h) else
  let p := off + i
  let x := if p < v.numStrBytes.toUInt64 then v.ro.getByte (v.bytePoolOff + p)
    else bs.getByte (p - v.numStrBytes.toUInt64)
  hashByteSeq v bs off (i + 1) (fuel - 1) ((h ^^^ x.toUInt64) * 0x100000001b3)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def hashComponentSeq (v : KexpView) (c : Component) (i fuel h : UInt64) : UInt64 :=
  if fuel = 0 then h else
  let x := componentByte v c i.toUInt32
  hashComponentSeq v c (i + 1) (fuel - 1) ((h ^^^ x.toUInt64) * 0x100000001b3)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

@[inline] def nameSeed (parent tag : UInt32) : UInt64 :=
  ((parent.toUInt64 ||| (tag.toUInt64 <<< 32)) ^^^ 0xcbf29ce484222325) * 0x100000001b3

def hashExistingName (v : KexpView) (ns : LinU32Vec) (bs : LinBuf) (id : UInt32) :
    LinU32Vec × LinBuf × UInt64 :=
  let src := decide (id < v.numNames)
  let p := 4 * (id - v.numNames).toUInt64
  let a := if src then v.readName id else NameRec.mk (ns.get p) (ns.get (p+1)) (ns.get (p+2)) (ns.get (p+3))
  let seed := nameSeed a.parent a.tag
  if a.tag == NameTag.num then
    let v64 := a.a.toUInt64 ||| (a.b.toUInt64 <<< 32)
    (ns, bs, (seed ^^^ v64) * 0x100000001b3)
  else
    let (bs, h) := hashByteSeq v bs a.a.toUInt64 0 a.b.toUInt64 seed
    (ns, bs, h)

def hashComponentKey (v : KexpView) (parent : UInt32) (c : Component) (len : UInt32) : UInt64 :=
  let seed := nameSeed parent c.src.tag
  if c.src.tag == NameTag.num then
    let v64 := c.src.a.toUInt64 ||| (len.toUInt64 <<< 32)
    (seed ^^^ v64) * 0x100000001b3
  else
    hashComponentSeq v c 0 len.toUInt64 seed

@[inline] def nextPow2AtLeast (n : UInt64) : UInt64 :=
  if n <= 64 then 64 else (1 : UInt64) <<< (64 - BitOps.clz64 (n - 1))

def nameMapInsertId (nm : LinU32Buf) (id : UInt32) (slot mask fuel : UInt64) : LinU32Buf :=
  if fuel = 0 then nm else
  let old := nm.get slot
  if old == 0 || old == id then nm.set slot id
  else nameMapInsertId nm id ((slot + 1) &&& mask) mask (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def nameMapFillRange (v : KexpView) (ns : LinU32Vec) (bs : LinBuf) (nm : LinU32Buf)
    (i count mask : UInt64) : LinU32Vec × LinBuf × LinU32Buf :=
  if count = 0 then (ns, bs, nm) else
  let id := i.toUInt32
  let (ns, bs, h) := hashExistingName v ns bs id
  let slot := (h ^^^ (h >>> 32)) &&& mask
  let nm := nameMapInsertId nm id slot mask (mask + 1)
  nameMapFillRange v ns bs nm (i + 1) (count - 1) mask
termination_by count.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def syncNameMap (v : KexpView) (ns : LinU32Vec) (bs : LinBuf) (nm : LinU32Buf) (synced : UInt32) :
    Option (LinU32Vec × LinBuf × LinU32Buf × UInt32) :=
  let total := v.numNames.toUInt64 + ns.len / 4
  if synced.toUInt64 >= total then some (ns, bs, nm, synced) else
  if (total + 1) * 2 >= nm.len then
    let newCap := nextPow2AtLeast (total * 4)
    match LinU32Buf.allocTag 121 newCap with
    | none => ns.freeThen (bs.freeThen (nm.freeThen none))
    | some fresh =>
      let nm := nm.freeThen fresh
      let start : UInt64 := if total > 1 then 1 else total
      let (ns, bs, nm) := nameMapFillRange v ns bs (nm.fill 0) start (total - start) (newCap - 1)
      some (ns, bs, nm, total.toUInt32)
  else
    let start : UInt64 := if synced == 0 && total > 1 then 1 else synced.toUInt64
    let (ns, bs, nm) := nameMapFillRange v ns bs nm start (total - start) (nm.len - 1)
    some (ns, bs, nm, total.toUInt32)

def probeNameMap (v : KexpView) (ns : LinU32Vec) (bs : LinBuf) (nm : LinU32Buf)
    (parent : UInt32) (c : Component) (len : UInt32) (slot mask fuel : UInt64) :
    LinU32Vec × LinBuf × LinU32Buf × UInt32 :=
  if fuel = 0 then (ns, bs, nm, NONE_ID) else
  let id := nm.get slot
  if id == 0 then (ns, bs, nm, NONE_ID) else
  let src := decide (id < v.numNames)
  let p := 4 * (id - v.numNames).toUInt64
  let par := if src then v.ro.readU32LE (v.namesOff + 16 * id.toUInt64 + 4) else ns.get (p + 1)
  if par != parent then
    probeNameMap v ns bs nm parent c len ((slot + 1) &&& mask) mask (fuel - 1)
  else
    let a := if src then v.readName id else NameRec.mk (ns.get p) par (ns.get (p+2)) (ns.get (p+3))
    if a.tag != c.src.tag || a.b != len then
      probeNameMap v ns bs nm parent c len ((slot + 1) &&& mask) mask (fuel - 1)
    else
      let (bs, ok) := if a.tag == NameTag.num then (bs, a.a == c.src.a)
        else sameComponent v bs a.a.toUInt64 c len.toUInt64
      if ok then (ns, bs, nm, id)
      else probeNameMap v ns bs nm parent c len ((slot + 1) &&& mask) mask (fuel - 1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def constMapInsertName (cm : LinU32Buf) (nameId : UInt32) (slot mask fuel : UInt64) : LinU32Buf :=
  if fuel = 0 then cm else
  let old := cm.get slot
  if old == 0 || old == nameId then cm.set slot nameId
  else constMapInsertName cm nameId ((slot + 1) &&& mask) mask (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def constMapFillRange (cs : LinU32Vec) (cm : LinU32Buf) (i count mask : UInt64) :
    LinU32Vec × LinU32Buf :=
  if count = 0 then (cs, cm) else
  let nameId := cs.get (12 * i + 2)
  let slot := (EnvView.mapStart nameId mask.toUInt32).toUInt64
  let cm := if nameId == 0 then cm else constMapInsertName cm nameId slot mask (mask + 1)
  constMapFillRange cs cm (i + 1) (count - 1) mask
termination_by count.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def syncConstMap (cs : LinU32Vec) (cm : LinU32Buf) (synced : UInt32) :
    Option (LinU32Vec × LinU32Buf × UInt32) :=
  let total := cs.len / 12
  if synced.toUInt64 >= total then some (cs, cm, synced) else
  if (total + 1) * 2 >= cm.len then
    let newCap := nextPow2AtLeast (total * 4)
    match LinU32Buf.allocTag 122 newCap with
    | none => cs.freeThen (cm.freeThen none)
    | some fresh =>
      let cm := cm.freeThen fresh
      let (cs, cm) := constMapFillRange cs (cm.fill 0) 0 total (newCap - 1)
      some (cs, cm, total.toUInt32)
  else
    let (cs, cm) := constMapFillRange cs cm synced.toUInt64 (total - synced.toUInt64) (cm.len - 1)
    some (cs, cm, total.toUInt32)

def probeConstMap (cm : LinU32Buf) (nameId : UInt32) (slot mask fuel : UInt64) : LinU32Buf × Bool :=
  if fuel = 0 then (cm, false) else
  let old := cm.get slot
  if old == 0 then (cm, true)
  else if old == nameId then (cm, false)
  else probeConstMap cm nameId ((slot + 1) &&& mask) mask (fuel - 1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def Phase1Idx.alloc (v : KexpView) : Option Phase1Idx :=
  let nCap := nextPow2AtLeast (2 * v.numNames.toUInt64 + 64)
  let cCap := nextPow2AtLeast (2 * v.numDecls.toUInt64 + 64)
  match LinU32Buf.allocTag 121 nCap with
  | none => none
  | some nm =>
    match LinU32Buf.allocTag 122 cCap with
    | none => nm.freeThen none
    | some cm => some ⟨nm.fill 0, 0, cm.fill 0, 0⟩

def writeComponent (v : KexpView) (e : Phase1Env) (c : Component) (i : UInt32) (fuel : UInt64) :
    Option Phase1Env :=
  if fuel = 0 then some e else
  match e.addByte (componentByte v c i) with
  | none => none
  | some e => writeComponent v e c (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def internComponentFast (e : Phase1Env) (pidx : Phase1Idx) (parent : UInt32) (c : Component) :
    Option (Phase1Env × Phase1Idx × UInt32) := do
  let ⟨v,h,cs,wk,ns,ls,es,a,ia,bs⟩ := e
  let ⟨nm, nSynced, cm, cSynced⟩ := pidx
  let count := v.numNames.toUInt64+ns.len/4
  let off := v.numStrBytes+bs.len.toUInt32
  let len := c.src.b+labelLen c.tail
  match syncNameMap v ns bs nm nSynced with
  | none =>
    h.freeThen (cs.freeThen (wk.freeThen (ls.freeThen (es.freeThen (a.freeThen (ia.freeThen
      (cm.freeThen none)))))))
  | some (ns, bs, nm, nSynced) =>
    let mask := nm.len - 1
    let kh := hashComponentKey v parent c len
    let slot := (kh ^^^ (kh >>> 32)) &&& mask
    let (ns, bs, nm, id) := probeNameMap v ns bs nm parent c len slot mask nm.len
    let e := QuotInit.rejoin v h cs wk ns ls es a ia bs
    let pidx := Phase1Idx.rejoin nm nSynced cm cSynced
    if id != NONE_ID then return (e, pidx, id)
    if len < c.src.b then e.freeThen (pidx.freeThen none) else
    if c.tail.len == 0 then
      match e.addExtraName {c.src with parent := parent} with
      | none => pidx.freeThen none
      | some e => return (e, pidx, count.toUInt32)
    else
      match writeComponent v e c 0 len.toUInt64 with
      | none => pidx.freeThen none
      | some e =>
        match e.addExtraName ⟨NameTag.str,parent,off,len⟩ with
        | none => pidx.freeThen none
        | some e => return (e, pidx, count.toUInt32)

def internFast (e : Phase1Env) (pidx : Phase1Idx) (parent : UInt32) (l : Label) :
    Option (Phase1Env × Phase1Idx × UInt32) :=
  internComponentFast e pidx parent ⟨⟨NameTag.str,0,0,0⟩,l⟩

def matchesBytes (v : EnvView) (l : Label) (off : UInt32) (fuel : UInt64) : Bool :=
  if fuel = 0 then true else
  v.ro.getByte (v.bytePoolOff+off.toUInt64+fuel-1) == labelByte l (fuel-1).toUInt32 &&
    matchesBytes v l off (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def used (v : EnvView) (l : Label) (off : UInt32) (fuel : UInt64) : Bool :=
  if fuel = 0 then false else
  let a := v.readName (v.readAuxU32 off)
  if a.tag == NameTag.str && a.parent == 0 && a.b == labelLen l &&
      matchesBytes v l a.a a.b.toUInt64 then true else used v l (off+1) (fuel-1)
termination_by fuel.toNat
decreasing_by exact LambekStd.pred64_lt (by assumption)

def freshU (v : EnvView) (d : DeclRec) (i : UInt32) (fuel : UInt64) : Label :=
  if fuel = 0 then ⟨117,1,i⟩ else
  if used v ⟨117,1,i⟩ d.lparamsOff d.lparamsLen.toUInt64 then freshU v d (i+1) (fuel-1)
  else ⟨117,1,i⟩
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def appendLevel (e : Phase1Env) (r : LevelRec) : QuotInit.Added := do
  let ⟨v,h,cs,wk,ns,ls,es,a,ia,bs⟩ := e
  let id := v.numLevels+(ls.len/4).toUInt32
  let e ← (QuotInit.rejoin v h cs wk ns ls es a ia bs).addExtraLevel r
  return (e,id)

def auxPos (e : Phase1Env) : Phase1Env × UInt32 :=
  let ⟨v,h,cs,wk,ns,ls,es,a,ia,bs⟩ := e
  let pos := v.numAuxU32+a.len.toUInt32
  (QuotInit.rejoin v h cs wk ns ls es a ia bs,pos)

def copyParams (v : EnvView) (e : Phase1Env) (off : UInt32) (fuel : UInt64) : Option Phase1Env :=
  if fuel = 0 then some e else
  match e.addAuxU32 (v.readAuxU32 off) with
  | none => none
  | some e => copyParams v e (off+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

open ExprHeader in
def paramLevels (v : EnvView) (e : Phase1Env) (off : UInt32) (h r fuel : UInt64) :
    Option (Phase1Env × UInt64 × UInt64) :=
  if fuel = 0 then some (e,h,r) else
  let name := v.readAuxU32 off
  let hash := mixHash64 2239 (nameHash (viewOfEnv v) name) &&& 0xffffffff
  match appendLevel e ⟨LevelTag.param,name,0⟩ with
  | none => none
  | some (e,u) =>
    match e.addAuxU32 u with
    | none => none
    | some e => paramLevels v e (off+1) (mixHash64 h hash) (mixHash64 r hash) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

structure Universes where
  params : UInt32
  count : UInt32
  levels : UInt32
  hash : UInt64
  recHash : UInt64
  motive : UInt32
  summary : UInt64

open ExprHeader in
def universes (v : EnvView) (e : Phase1Env) (pidx : Phase1Idx) (ctx : RecContext) :
    Option (Phase1Env × Phase1Idx × Universes) := do
  let d := ctx.block.decl
  let (e, pos) := auxPos e
  let n := d.lparamsLen
  if pos.toUInt64 + 2*n.toUInt64 + 2 >= LOCAL_BIT.toUInt64 then e.freeThen (pidx.freeThen none) else
  if ctx.flags &&& InductFlags.hasLargeElim == 0 then
    match paramLevels v e d.lparamsOff 7 7 n.toUInt64 with
    | none => pidx.freeThen none
    | some (e,h,r) => return (e,pidx,⟨d.lparamsOff,n,pos,h,r,0,2221⟩)
  else
    let l := freshU v d 0 n.toUInt64
    let (e,pidx,name) ← internFast e pidx 0 l
    match e.addAuxU32 name with
    | none => pidx.freeThen none
    | some e =>
      match copyParams v e d.lparamsOff n.toUInt64 with
      | none => pidx.freeThen none
      | some e =>
        match appendLevel e ⟨LevelTag.param,name,0⟩ with
        | none => pidx.freeThen none
        | some (e,u) =>
          match e.addAuxU32 u with
          | none => pidx.freeThen none
          | some e =>
            let hash := mixHash64 2239 (labelHash 1723 l) &&& 0xffffffff
            match paramLevels v e d.lparamsOff 7 (mixHash64 7 hash) n.toUInt64 with
            | none => pidx.freeThen none
            | some (e,h,r) => return (e,pidx,⟨pos,n+1,pos+n+1,h,r,u,hash ||| univParamBit⟩)

def allocateNode (s : TcState) (t : ExprNode) : Result :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, NONE_ID)
  | .live a l n =>
    let (a, id) := allocExpr a t
    ({s with storage := .live a l n}, id)

structure Discharge where
  ctx : RecContext
  us : Universes
  ids : UInt32
  vals : UInt32
  count : UInt32

open ExprHeader in
def sectionConst (v : EnvView) (s : TcState) (d : Discharge) (name : UInt32)
    (hash : UInt64) (recFn : Bool) : Result :=
  let n := if recFn then d.us.count else d.ctx.block.decl.lparamsLen
  let off := d.us.levels + (d.us.count-n)
  let h := mixHash64 5 (mixHash64 hash (if recFn then d.us.recHash else d.us.hash))
  let hdr := pack h.toUInt32 (if n == 0 then 0 else univParamBit) 0 0
  let (s, x) := allocateNode s ⟨hdr, ExprTag.const, name, off, n, 0, 0⟩
  let ps := d.ctx.block.params
  apps v s x ps.off ps.len

def assign (v : EnvView) (s : TcState) (d : Discharge) (i x value : UInt32) : Decision :=
  let (s, f) := inspect v s x
  if f.tag != ExprTag.fvar || value == NONE_ID then negative s else
  (put (put s (d.ids+i) f.a) (d.vals+i) value, true)

def replaceSection (v : EnvView) (s : TcState) (d : Discharge) (e n : UInt32) : Result :=
  let (s, e) := closeMany v s e d.ids n d.ctx.block.depth
  instMany v s e d.vals n d.ctx.block.depth

def restoreHead (v : EnvView) (s : TcState) (d : Discharge) (key name : UInt32) (ctor : Bool) : Result :=
  if key == NONE_ID then sectionConst v s d name (ExprHeader.nameHash (viewOfEnv v) name) false else
  let (s, key) := replaceSection v s d key d.ctx.block.decl.metaB
  if !ctor then result s key else
  let (s, h, args, n) := collect v s key d.ctx.block.depth
  if h == NONE_ID then (s, NONE_ID) else
  let (s, f) := inspect v s h
  let (s, head) := sameLevels v s name f
  apps v s head args n

def restoreCtors (v : EnvView) (s : TcState) (d : Discharge) (cs key i : UInt32)
    (fuel : UInt64) : Decision :=
  if fuel = 0 then positive s else
  let (s, name) := get s (cs+Intro.name)
  let (s, x) := get s (cs+Intro.head)
  let (s, r) := restoreHead v s d key name true
  let (s, ok) := assign v s d i x r
  if !ok then negative s else restoreCtors v s d (cs+Intro.size) key (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def inductPos (e : Phase1Env) : Phase1Env × UInt32 :=
  let ⟨v,h,cs,wk,ns,ls,es,a,ia,bs⟩ := e
  let pos := ia.len.toUInt32
  (QuotInit.rejoin v h cs wk ns ls es a ia bs,pos)

abbrev Output := Option (Phase1Env × TcState × UInt32)

@[noinline] def saved (e : Phase1Env) (s : TcState) (x : UInt32) : Output := some (e,s,x)

@[always_inline] def abortOutput (e : Phase1Env) (s : TcState) : Output :=
  e.freeThen (s.freeThen none)

def emitCtors (e : Phase1Env) (s : TcState) (b : Block) (parent cs i : UInt32)
    (fuel : UInt64) : Output :=
  if fuel = 0 then some (e,s,i) else
  let d := b.decl
  let (s, name) := get s (cs+Intro.name)
  let (s, ty) := get s (cs+Intro.typeId)
  let (s, nf) := get s (cs+Intro.count)
  match e.addInductAux name with
  | none => s.freeThen none
  | some e =>
    match e.addConst ⟨ConstKind.ctor,b.idx,name,d.lparamsOff,d.lparamsLen,ty,parent,
        nf,b.params.len,i,0,0⟩ with
    | none => s.freeThen none
    | some e => emitCtors e s b parent (cs+Intro.size) (i+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def emitFamilies (v : EnvView) (e : Phase1Env) (s : TcState) (ctx : RecContext)
    (p off : UInt32) (fuel : UInt64) : Output :=
  if fuel = 0 then some (e,s,0) else
  let d := ctx.block.decl
  let (s, name) := get s (p+Family.name)
  let (s, ni) := get s (p+Family.arity)
  let (s, cs) := get s (p+Family.ctors)
  let (s, nc) := get s (p+Family.count)
  let (s, famFlags) := get s (p+Family.inputFlags)
  let (s, next) := get s (p+Family.next)
  let (e, pos) := inductPos e
  match e.addConst ⟨ConstKind.induct,ctx.block.idx,name,d.lparamsOff,d.lparamsLen,
      v.readAuxU32 (off+1),NONE_ID,ni,d.typeExprId,pos,nc,famFlags⟩ with
  | none => s.freeThen none
  | some e =>
    match emitCtors e s ctx.block name cs 0 nc.toUInt64 with
    | none => none
    | some (e,s,_) => emitFamilies v e s ctx next (off+5) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def freeNameFast (e : Phase1Env) (pidx : Phase1Idx) (name : UInt32) :
    Option (Phase1Env × Phase1Idx × Bool) :=
  let ⟨v,h,cs,wk,ns,ls,es,a,ia,bs⟩ := e
  let ⟨nm, nSynced, cm, cSynced⟩ := pidx
  match syncConstMap cs cm cSynced with
  | none =>
    h.freeThen (wk.freeThen (ns.freeThen (ls.freeThen (es.freeThen (a.freeThen (ia.freeThen (bs.freeThen
      (nm.freeThen none))))))))
  | some (cs, cm, cSynced) =>
    let mask := cm.len - 1
    let slot := (EnvView.mapStart name mask.toUInt32).toUInt64
    let (cm, ok) := probeConstMap cm name slot mask cm.len
    some (QuotInit.rejoin v h cs wk ns ls es a ia bs, Phase1Idx.rejoin nm nSynced cm cSynced, ok)

/-- The first segment restores the original families. Nested keys use
only that segment. The second restores recursors and the third restores
constructor applications, using each nested head's own level arguments. -/
def restoreFamilies (v : EnvView) (e : Phase1Env) (pidx : Phase1Idx) (s : TcState) (d : Discharge)
    (p i j : UInt32) (fuel : UInt64) : Option (Phase1Env × Phase1Idx × TcState × UInt32) :=
  if fuel = 0 then some (e,pidx,s,j) else
  let decl := d.ctx.block.decl
  let (s, name) := get s (p+Family.name)
  let (s, key) := get s (p+Family.key)
  let (s, x) := get s (p+Family.head)
  let (s, r) := restoreHead v s d key name false
  let (s, ok) := assign v s d i x r
  if !ok then e.freeThen (pidx.freeThen (s.freeThen none)) else
  let parent := if i < decl.metaB then name else decl.nameId
  let label : Label := ⟨0x636572,3,if i < decl.metaB then 0 else i-decl.metaB+1⟩
  match internFast e pidx parent label with
  | none => s.freeThen none
  | some (e, pidx, recName) =>
    match freeNameFast e pidx recName with
    | none => s.freeThen none
    | some (e, pidx, ok) =>
      if !ok then e.freeThen (pidx.freeThen (s.freeThen none)) else
      let s := put s (p+Family.recName) recName
      let (s, fn) := get s (p+Family.recFn)
      let hash := labelHash (ExprHeader.nameHash (viewOfEnv v) parent) label
      let (s, fnVal) := sectionConst v s d recName hash true
      let (s, ok) := assign v s d (d.ctx.motives+i) fn fnVal
      if !ok then e.freeThen (pidx.freeThen (s.freeThen none)) else
      let (s, cs) := get s (p+Family.ctors)
      let (s, nc) := get s (p+Family.count)
      let (s, ok) := restoreCtors v s d cs key j nc.toUInt64
      if !ok then e.freeThen (pidx.freeThen (s.freeThen none)) else
      let (s, next) := get s (p+Family.next)
      restoreFamilies v e pidx s d next (i+1) (j+nc) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def inferDomain (v : EnvView) (s : TcState) (e idx : UInt32) (fuel : UInt64) : Decision :=
  if fuel = 0 then (markMissed s, false) else
  let (s, t) := inspect v s e
  if t.tag != ExprTag.forallE then negative s else
  let (s, yes) := occurs v s t.c idx fuel
  if yes && t.b == BinderTag.explicit then positive s else
  if yes then
    let (s, trans) := inferDomain v s t.d 0 (fuel-1)
    if trans then positive s else inferDomain v s t.d (idx+1) (fuel-1)
  else inferDomain v s t.d (idx+1) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def inferImplicit (v : EnvView) (s : TcState) (e : UInt32) (fuel : UInt64) : Result :=
  if fuel = 0 then (s, NONE_ID) else
  let (s, t) := inspect v s e
  if t.tag != ExprTag.forallE then (s,e) else
  let (s, body) := inferImplicit v s t.d (fuel-1)
  let (s, yes) := if t.b == BinderTag.explicit then inferDomain v s body 0 fuel else negative s
  let bi := if yes then BinderTag.implicit else t.b
  if bi == t.b && body == t.d then (s,e) else binary v s ExprTag.forallE t.a bi t.c body
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def discharge (v : EnvView) (s : TcState) (d : Discharge) (e tag : UInt32) : Result :=
  let b := d.ctx.block
  let (s, e) := replaceSection v s d e d.count
  let (s, e) := enclose v s b.params tag e b.depth
  let (s, e) := if tag == ExprTag.forallE then inferImplicit v s e b.depth else result s e
  let (s, t) := inspect v s e
  if hdrHasFVar t.hdr || hdrHasLooseBVars t.hdr || hdrHasMVar t.hdr then (s, NONE_ID) else (s,e)

def readLevelNode (v : EnvView) (s : TcState) (u : UInt32) : TcState × Level.Node :=
  match s.storage with
  | .exhausted => ({s with storage := .exhausted}, ⟨NONE_ID,0,0,0⟩)
  | .live a l n =>
    let (l, node) := Level.read (levelViewOfEnv v) l u
    ({s with storage := .live a l n}, node)

def saveLevel (v : EnvView) (e : Phase1Env) (s : TcState) (u : UInt32) (fuel : UInt64) : Output :=
  if u < LOCAL_BIT then some (e,s,u) else
  if fuel = 0 then abortOutput e s else
  let (s, t) := readLevelNode v s u
  if t.tag == NONE_ID then abortOutput e s else
  if t.tag == LevelTag.param then
    match appendLevel e ⟨t.tag,t.x,0⟩ with
    | none => s.freeThen none
    | some (e,id) => some (e,s,id)
  else
    match saveLevel v e s t.x (fuel-1) with
    | none => none
    | some (e,s,x) =>
      match saveLevel v e s t.y (fuel-1) with
      | none => none
      | some (e,s,y) =>
        match appendLevel e ⟨t.tag,x,y⟩ with
        | none => s.freeThen none
        | some (e,id) => some (e,s,id)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def saveArgs (v : EnvView) (e : Phase1Env) (s : TcState) (off pos : UInt32) (depth fuel : UInt64) :
    Output :=
  if fuel = 0 then some (e,s,pos) else
  let (s, u) := levelArg v s off 0
  match saveLevel v e s u depth with
  | none => none
  | some (e,s,u) =>
    match e.addAuxU32 u with
    | none => s.freeThen none
    | some e => saveArgs v e s (off+1) pos depth (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def saveRaw (e : Phase1Env) (s : TcState) (id : UInt32) (t : ExprNode) : Output :=
  match QuotInit.node e ⟨t.tag,t.a,t.b,t.c,t.d,t.e⟩ t.hdr with
  | none => s.freeThen none
  | some (e,x) =>
    let (s, _) := record s .unfold id x
    some (e,s,x)

def saveNode (e : Phase1Env) (s : TcState) (id : UInt32) (t : ExprNode) : Output :=
  if t.a < LOCAL_BIT || (t.tag != ExprTag.forallE && t.tag != ExprTag.lam) then saveRaw e s id t else
  saveRaw e s id {t with a := 0}

/-- Relocate just the reachable sub-DAG. The worker has left checking
mode, so its freshly cleared unfold table can memoize the renaming.
Relocation changes no hashes, depths, flags or binder ranges. -/
def saveExpr (v : EnvView) (e : Phase1Env) (s : TcState) (id : UInt32) (fuel : UInt64) : Output :=
  if id < LOCAL_BIT then some (e,s,id) else
  if fuel = 0 then abortOutput e s else
  let (s, hit) := cached s .unfold id
  if hit != NONE_ID then saved e s hit else
  let (s, t) := inspect v s id
  if t.tag == NONE_ID || hdrHasFVar t.hdr || hdrHasMVar t.hdr then abortOutput e s else
  if t.tag == ExprTag.app || t.tag == ExprTag.lam || t.tag == ExprTag.forallE then
    let isApp := t.tag == ExprTag.app
    match saveExpr v e s (if isApp then t.a else t.c) (fuel-1) with
    | none => none
    | some (e,s,x) =>
      match saveExpr v e s (if isApp then t.b else t.d) (fuel-1) with
      | none => none
      | some (e,s,y) =>
        saveNode e s id (if isApp then {t with a := x, b := y} else {t with c := x, d := y})
  else if t.tag == ExprTag.letE then
    match saveExpr v e s t.b (fuel-1) with
    | none => none
    | some (e,s,ty) =>
      match saveExpr v e s t.c (fuel-1) with
      | none => none
      | some (e,s,x) =>
        match saveExpr v e s t.d (fuel-1) with
        | none => none
        | some (e,s,y) => saveNode e s id {t with b := ty, c := x, d := y}
  else if t.tag == ExprTag.proj || t.tag == ExprTag.mdata then
    let isProj := t.tag == ExprTag.proj
    match saveExpr v e s (if isProj then t.c else t.a) (fuel-1) with
    | none => none
    | some (e,s,x) => saveNode e s id (if isProj then {t with c := x} else {t with a := x})
  else if t.tag == ExprTag.sort then
    match saveLevel v e s t.a fuel with
    | none => none
    | some (e,s,u) => saveNode e s id {t with a := u}
  else if t.tag == ExprTag.const && t.b >= LOCAL_BIT then
    let (e, pos) := auxPos e
    if pos.toUInt64+t.c.toUInt64 >= LOCAL_BIT.toUInt64 then abortOutput e s else
    match saveArgs v e s t.b pos fuel t.c.toUInt64 with
    | none => none
    | some (e,s,off) => saveNode e s id {t with b := off}
  else saveNode e s id t
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def saveClosed (v : EnvView) (e : Phase1Env) (s : TcState) (d : Discharge) (id tag : UInt32) :
    Output :=
  let (s, r) := discharge v s d id tag
  if r == NONE_ID || s.missedConst then abortOutput e s else
  saveExpr v e s r d.ctx.block.depth

def ruleHeader (e : Phase1Env) (ctx : RecContext) (ni nc : UInt32) : Option Phase1Env := do
  let e ← e.addInductAux ni
  let e ← e.addInductAux ctx.motives
  let e ← e.addInductAux (ctx.pre.len-ctx.motives)
  let e ← e.addInductAux (ctx.block.params.len+ctx.pre.len+ni)
  e.addInductAux nc

def ruleEntry (e : Phase1Env) (name nf rhs : UInt32) : Option Phase1Env := do
  let e ← e.addInductAux name
  let e ← e.addInductAux nf
  e.addInductAux rhs

def emitRules (v : EnvView) (e : Phase1Env) (s : TcState) (d : Discharge)
    (c : UInt32) (fuel : UInt64) : Output :=
  if fuel = 0 then some (e,s,0) else
  let (s, name) := get s (c+Intro.name)
  let (s, nf) := get s (c+Intro.count)
  let (s, rhs) := get s (c+Intro.rhs)
  match saveClosed v e s d rhs ExprTag.lam with
  | none => none
  | some (e,s,id) =>
    match ruleEntry e name nf id with
    | none => s.freeThen none
    | some e => emitRules v e s d (c+Intro.size) (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def emitRecursors (v : EnvView) (e : Phase1Env) (s : TcState) (d : Discharge)
    (p : UInt32) (fuel : UInt64) : Output :=
  if fuel = 0 then some (e,s,0) else
  let (s, parent) := get s (p+Family.name)
  let (s, name) := get s (p+Family.recName)
  let (s, ty) := get s (p+Family.recTy)
  let (s, ni) := get s (p+Family.arity)
  let (s, cs) := get s (p+Family.ctors)
  let (s, nc) := get s (p+Family.count)
  let (s, next) := get s (p+Family.next)
  let (e, pos) := inductPos e
  let large := d.ctx.flags &&& InductFlags.hasLargeElim != 0
  let numRules := if large then nc else 0
  match saveClosed v e s d ty ExprTag.forallE with
  | none => none
  | some (e,s,id) =>
    match ruleHeader e d.ctx ni numRules with
    | none => s.freeThen none
    | some e =>
      let res := if large then emitRules v e s d cs nc.toUInt64 else some (e,s,0)
      match res with
      | none => none
      | some (e,s,_) =>
        match e.addConst ⟨ConstKind.recursor,d.ctx.block.idx,name,d.us.params,d.us.count,id,
            parent,0,d.ctx.block.params.len,pos,5+3*numRules,d.ctx.flags &&& InductFlags.isK⟩ with
        | none => s.freeThen none
        | some e => emitRecursors v e s d next (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact LambekStd.pred64_lt (by assumption)

def clearMemo (s : TcState) : TcState :=
  match s.storage with
  | .exhausted => {s with storage := .exhausted}
  | .live a l n => {s with storage := .live a.clearMemo l n}

open ExprHeader in
def bindTarget (v : EnvView) (s : TcState) (d : Discharge) : Decision :=
  if d.us.motive == 0 then (s,true) else
  let h := mixHash64 11 (d.us.summary &&& 0xffffffff)
  let hdr := pack h.toUInt32 d.us.summary 0 0
  let (s, u) := allocateNode s ⟨hdr,ExprTag.sort,d.us.motive,0,0,0,0⟩
  assign v s d (d.count-1) d.ctx.target u

def publish (v : EnvView) (e : Phase1Env) (pidx : Phase1Idx) (s : TcState) (ctx : RecContext) :
    Option (Phase1Env × Phase1Idx × TcState × UInt32) :=
  let (s, first) := get s Q.first
  let decl := ctx.block.decl
  match universes v e pidx ctx with
  | none => s.freeThen none
  | some (e,pidx,us) =>
    let k := ctx.motives+ctx.pre.len+(if us.motive == 0 then 0 else 1)
    let (s, off) := reserveSlice s (2*k)
    if off == NONE_ID then e.freeThen (pidx.freeThen (s.freeThen none)) else
    let d : Discharge := ⟨ctx,us,off,off+k,k⟩
    let (s, ok) := bindTarget v s d
    if !ok then e.freeThen (pidx.freeThen (s.freeThen none)) else
    match emitFamilies v e s ctx first decl.valExprId decl.metaB.toUInt64 with
    | none => pidx.freeThen none
    | some (e,s,_) =>
      match restoreFamilies v e pidx s d first 0 (2*ctx.motives) ctx.motives.toUInt64 with
      | none => none
      | some (e,pidx,s,_) =>
        match emitRecursors v e (clearMemo s) d first ctx.motives.toUInt64 with
        | none => pidx.freeThen none
        | some (e,s,r) => some (e,pidx,s,r)

def tryAddInductive (view : EnvView) (env : Phase1Env) (pidx : Phase1Idx) (st : TcState)
    (idx : UInt32) (fuel : UInt64) : Attempt :=
  let d := view.readDecl idx
  let s := st.beginDecl idx d.lparamsOff d.lparamsLen (d.metaA != 0)
  let (s, q) := reserveSlice s Q.size
  let (s, params) := allocBinders s d.typeExprId
  if q != 0 || params == NONE_ID || d.kind != DeclKind.induct then some (env,pidx,s,false) else
  let b : Block := ⟨d,⟨params,d.typeExprId⟩,idx,fuel⟩
  let (s, checked) := validate view s b
  match checked with
  | none => some (env,pidx,s,false)
  | some ctx =>
    match publish view env pidx s ctx with
    | none => none
    | some (env,pidx,s,_) => some (env,pidx,s,true)

/-- The sealed prefix and the live builder agree on every successful
lookup. A negative lookup invalidates the entire attempt, including any
cached answers. A retry therefore starts a new worker generation. -/
def runWaveLoop (view : EnvView) (env : Phase1Env) (pidx : Phase1Idx) (st : TcState)
    (quotInit dirty : Bool) (idx snapCount : UInt32) (mask tried fuel : UInt64) : WaveStep :=
  if idx == view.numDecls then .done env pidx st.reset quotInit snapCount mask tried else
  if fuel = 0 then env.freeThen (pidx.freeThen (st.freeThen .failed)) else
  let d := view.readDecl idx
  if d.kind == DeclKind.quot then
    match addQuot env idx quotInit with
    | none => pidx.freeThen (st.freeThen .failed)
    | some (env, q) =>
      if !quotInit then .resnap env pidx st q (idx+1) snapCount mask tried
      else runWaveLoop view env pidx st q dirty (idx+1) snapCount mask tried (fuel-1)
  else if d.kind == DeclKind.induct then
    match tryAddInductive view env pidx st idx fuel with
    | none => .failed
    | some (env, pidx, st, ok) =>
      if ok then runWaveLoop view env pidx st quotInit true (idx+1) snapCount mask tried (fuel-1)
      else if dirty then .resnap env pidx st quotInit idx snapCount mask tried
      else env.freeThen (pidx.freeThen (st.freeThen .failed))
  else runWaveLoop view env pidx st quotInit dirty (idx+1) snapCount mask tried (fuel-1)
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[noinline] def runWaveWithSnap (snapBuf : LinBuf) (env : Phase1Env) (pidx : Phase1Idx)
    (st : TcState) (quotInit : Bool) (idx snapCount : UInt32) (mask tried fuel : UInt64) :
    WaveStep :=
  let view := EnvView.ofDelta snapBuf.toRoBytes env.src.ro env.src.baseHdrs
  let (mask, tried) := AxiomCheck.updateMagicMask view mask tried idx
  let st := {st with magicMask := mask}
  runWaveLoop view env pidx st quotInit false idx snapCount mask tried fuel

def runPhase1Wavefronts (env : Phase1Env) (pidx : Phase1Idx) (st : TcState) (quotInit : Bool)
    (idx snapCount : UInt32) (mask tried fuel : UInt64) :
    Option (Phase1Env × TcState × Bool × UInt32 × UInt64 × UInt64) :=
  if fuel = 0 then env.freeThen (pidx.freeThen (st.freeThen none)) else
  match env.snapshotDelta with
  | none => pidx.freeThen (st.freeThen none)
  | some (env, b) =>
    match runWaveWithSnap b env pidx st quotInit idx (snapCount+1) mask tried fuel with
    | .failed => none
    | .done env pidx st q n m t => pidx.freeThen (some (env, st, q, n, m, t))
    | .resnap env pidx st q i n m t => runPhase1Wavefronts env pidx st q i n m t (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

/-- Process the complete declaration stream. Return the live builder,
a cleared worker, the quotient initialization bit, snapshot count,
and incrementally verified magic mask / tried mask. -/
def runPhase1 (env : Phase1Env) (st : TcState) (fuel : UInt64) :
    Option (Phase1Env × TcState × Bool × UInt32 × UInt64 × UInt64) :=
  match Phase1Idx.alloc env.src with
  | none => env.freeThen (st.freeThen none)
  | some pidx => runPhase1Wavefronts env pidx st false 0 0 0 0 fuel

end LambekKernel.Inductive
