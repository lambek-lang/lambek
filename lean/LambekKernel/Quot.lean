import LambekKernel.Env
import LambekKernel.Level
import LambekKernel.ExprOps

/-! Phase-one quotient initialization. The precondition is syntactic, so
inspect the two fixed expression spines directly in the unsealed tables.
Each read returns its owner, including on a failed shape check. -/
namespace LambekKernel
open LambekStd Kexp

namespace QuotInit

@[noinline] def rejoin (v : KexpView) (h : LinU64Vec) (cs : LinU32Vec) (wk : LinU32Buf)
    (ns ls es aux ind : LinU32Vec) (bs : LinBuf) : Phase1Env :=
  ⟨v, h, cs, wk, ns, ls, es, aux, ind, bs⟩

-- Keep none in the caller's scope so its absent RoBytes arm inherits
-- the same input pool as the successful return.
@[always_inline] def reject (env : Phase1Env) : Option (Phase1Env × Bool) :=
  let ⟨_, h, cs, wk, ns, ls, es, aux, ind, bs⟩ := env
  h.freeThen (cs.freeThen (wk.freeThen (ns.freeThen (ls.freeThen (es.freeThen (
    aux.freeThen (ind.freeThen (bs.freeThen none))))))))

-- The name map is built only at sealing. Search backwards since the
-- inductive and its constructor were appended after ordinary declarations.
def find (cs : LinU32Vec) (name : UInt32) (n : UInt64) : LinU32Vec × UInt64 :=
  if n = 0 then (cs, cs.len) else
  let p := 12 * (n-1)
  if cs.get (p+2) == name then (cs, p) else find cs name (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def readAux (v : KexpView) (xs : LinU32Vec) (i : UInt32) : LinU32Vec × UInt32 :=
  if i < v.numAuxU32 then (xs, v.readAuxU32 i) else
  let p := (i-v.numAuxU32).toUInt64
  (xs, if p < xs.len then xs.get p else NONE_ID)

def isParam (v : KexpView) (ls : LinU32Vec) (i name : UInt32) : LinU32Vec × Bool :=
  if i < v.numLevels then
    let l := v.readLevel i
    (ls, l.tag == LevelTag.param && l.a == name)
  else
    let p := 4 * (i-v.numLevels).toUInt64
    (ls, p < ls.len && ls.get p == LevelTag.param && ls.get (p+1) == name)

def readNode (v : KexpView) (es : LinU32Vec) (i : UInt32) : LinU32Vec × ExprRec :=
  if i < v.numExprs then (es, v.readExpr i) else
  let p := 6 * (i-v.numExprs).toUInt64
  if p >= es.len then (es, ⟨NONE_ID, 0, 0, 0, 0, 0⟩) else
  (es, ⟨es.get p, es.get (p+1), es.get (p+2), es.get (p+3), es.get (p+4), es.get (p+5)⟩)

def isVar (e : ExprRec) (idx : UInt32) : Bool :=
  e.tag == ExprTag.bvar && e.a == idx && e.b == 0

/-- Both declarations start with ∀ α : Sort u, ∀ a : α, ... .
The constructor may use its own universe parameter name. -/
def checkSpine (v : KexpView) (es ls aux : LinU32Vec) (ty off eq : UInt32) (ctor : Bool) :
    LinU32Vec × LinU32Vec × LinU32Vec × Bool :=
  let (aux, u) := readAux v aux off
  let (es, alpha) := readNode v es ty
  let (es, sort) := readNode v es alpha.c
  let (ls, param) := isParam v ls sort.a u
  let (es, a) := readNode v es alpha.d
  let (es, dom) := readNode v es a.c
  if u == NONE_ID || alpha.tag != ExprTag.forallE || sort.tag != ExprTag.sort ||
      !param || a.tag != ExprTag.forallE || !isVar dom 0 then (es, ls, aux, false) else
  let (es, body) := readNode v es a.d
  if !ctor then
    let (es, b) := readNode v es body.c
    let (es, prop) := readNode v es body.d
    (es, ls, aux, body.tag == ExprTag.forallE && isVar b 1 &&
      prop.tag == ExprTag.sort && prop.a == 0)
  else
    -- @Eq.{u} #1 #0 #0. Equal subterms need not share an ID.
    let (es, lhs) := readNode v es body.a
    let (es, fn) := readNode v es lhs.a
    let (es, head) := readNode v es fn.a
    let (es, x) := readNode v es fn.b
    let (es, y) := readNode v es lhs.b
    let (es, z) := readNode v es body.b
    let (aux, l) := readAux v aux head.b
    let (ls, same) := isParam v ls l u
    (es, ls, aux, body.tag == ExprTag.app && lhs.tag == ExprTag.app &&
      fn.tag == ExprTag.app && head.tag == ExprTag.const && head.a == eq &&
      head.c == 1 && same && isVar x 1 && isVar y 0 && isVar z 0)

end QuotInit

open QuotInit

/-- Return the unchanged builder and the result of the two shape checks.
Binder names and annotations are immaterial to kernel alpha equality. -/
@[noinline] def checkEqType (env : Phase1Env) : Phase1Env × Bool :=
  let ⟨v, h, cs, wk, ns, ls, es, aux, ind, bs⟩ := env
  let eq := wk.get WellKnown.Eq.toUInt64
  let refl := wk.get WellKnown.Eq_refl.toUInt64
  let (cs, p) := find cs eq (cs.len / 12)
  let (cs, q) := find cs refl (cs.len / 12)
  let i := if p == cs.len then ind.len else (cs.get (p+9)).toUInt64
  if eq == NONE_ID || refl == NONE_ID || p == cs.len || q == cs.len ||
      cs.get p != ConstKind.induct || cs.get (p+4) != 1 || cs.get (p+10) != 1 ||
      i >= ind.len || ind.get i != refl || cs.get q != ConstKind.ctor || cs.get (q+4) != 1 then
    (rejoin v h cs wk ns ls es aux ind bs, false)
  else
    let (es, ls, aux, ok) := checkSpine v es ls aux (cs.get (p+5)) (cs.get (p+3)) eq false
    let (es, ls, aux, ctor) := checkSpine v es ls aux (cs.get (q+5)) (cs.get (q+3)) eq true
    (rejoin v h cs wk ns ls es aux ind bs, ok && ctor)

namespace QuotInit

def available (cs : LinU32Vec) (quot mk lift ind : UInt32) (n : UInt64) : LinU32Vec × Bool :=
  if n = 0 then (cs, true) else
  let id := cs.get (12*(n-1)+2)
  if id == quot || id == mk || id == lift || id == ind then (cs, false)
  else available cs quot mk lift ind (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

-- Components used by quot.cpp fit in one little-endian word, including
-- the two UTF-8 bytes of each Greek binder.
structure Component where
  word : UInt32
  len : UInt32

def quotName : Component := ⟨0x746f7551, 4⟩
def mkName   : Component := ⟨0x6b6d, 2⟩
def liftName : Component := ⟨0x7466696c, 4⟩
def indName  : Component := ⟨0x646e69, 3⟩
def uName    : Component := ⟨0x75, 1⟩
def vName    : Component := ⟨0x76, 1⟩

def component (v : KexpView) (bs : LinBuf) (off n acc : UInt64) : LinBuf × UInt32 :=
  if n = 0 then (bs, acc.toUInt32) else
  let p := off+n-1
  let b := if p < v.numStrBytes.toUInt64 then v.ro.getByte (v.bytePoolOff+p)
    else bs.getByte (p-v.numStrBytes.toUInt64)
  component v bs off (n-1) ((acc <<< 8) ||| b.toUInt64)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def findName (v : KexpView) (ns : LinU32Vec) (bs : LinBuf) (parent : UInt32) (key : Component)
    (i n : UInt64) : LinU32Vec × LinBuf × UInt32 :=
  if n = 0 then (ns, bs, NONE_ID) else
  let name := if i < v.numNames.toUInt64 then v.readName i.toUInt32 else
    let p := 4 * (i-v.numNames.toUInt64)
    NameRec.mk (ns.get p) (ns.get (p+1)) (ns.get (p+2)) (ns.get (p+3))
  if name.tag != NameTag.str || name.parent != parent || name.b != key.len then
    findName v ns bs parent key (i+1) (n-1)
  else
    let (bs, x) := component v bs name.a.toUInt64 key.len.toUInt64 0
    if x == key.word then (ns, bs, i.toUInt32) else findName v ns bs parent key (i+1) (n-1)
termination_by n.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

abbrev Added := Option (Phase1Env × UInt32)

-- Frame out all tables except the name suffix while interning binders.
structure NameTables where
  wellKnown : LinU32Buf
  names : LinU32Vec
  bytes : LinBuf

@[noinline] def NameTables.rejoin (wk : LinU32Buf) (ns : LinU32Vec) (bs : LinBuf) : NameTables :=
  ⟨wk, ns, bs⟩

def writeComponent (bs : LinBuf) (word : UInt32) (n : UInt64) : LinBuf :=
  if n = 0 then bs else writeComponent (bs.push word.toUInt8) (word >>> 8) (n-1)
termination_by n.toNat
decreasing_by exact pred64_lt (by assumption)

def appendName (v : KexpView) (env : NameTables) (parent : UInt32) (key : Component) :
    Option (NameTables × UInt32) :=
  let ⟨wk, ns, bs⟩ := env
  let next := v.numNames.toUInt64 + ns.len / 4
  let off := v.numStrBytes.toUInt64 + bs.len
  if next >= LOCAL_BIT.toUInt64 || off + key.len.toUInt64 > NONE_ID.toUInt64 then
    wk.freeThen (ns.freeThen (bs.freeThen none))
  else
    match ns.reserve 4 with
    | none => wk.freeThen (bs.freeThen none)
    | some ns =>
      match bs.reserve key.len.toUInt64 with
      | none => wk.freeThen (ns.freeThen none)
      | some bs =>
        let ns := (((ns.push NameTag.str).push parent).push off.toUInt32).push key.len
        some (⟨wk, ns, writeComponent bs key.word key.len.toUInt64⟩, next.toUInt32)

def intern (v : KexpView) (env : NameTables) (key : Component) : Option (NameTables × UInt32) :=
  let ⟨wk, ns, bs⟩ := env
  let count := v.numNames.toUInt64 + ns.len / 4
  let (ns, bs, id) := findName v ns bs 0 key 0 count
  if id == NONE_ID then appendName v ⟨wk, ns, bs⟩ 0 key else some (⟨wk, ns, bs⟩, id)

-- The parser resolves the entire wire table. Earlier phase-one additions
-- may also have interned a component without updating its well-known slot.
def resolve (v : KexpView) (ns : LinU32Vec) (bs : LinBuf) (wk : LinU32Buf)
    (slot parent : UInt32) (key : Component) : LinU32Vec × LinBuf × LinU32Buf × UInt32 :=
  let id := wk.get slot.toUInt64
  if id != NONE_ID || parent == NONE_ID then (ns, bs, wk, id) else
  let (ns, bs, id) := findName v ns bs parent key v.numNames.toUInt64 (ns.len / 4)
  (ns, bs, wk.set slot.toUInt64 id, id)

def known (v : KexpView) (env : NameTables) (slot parent : UInt32) (key : Component) :
    Option (NameTables × UInt32) := do
  let ⟨wk, ns, bs⟩ := env
  let id := wk.get slot.toUInt64
  let env := NameTables.rejoin wk ns bs
  if id != NONE_ID then return (env, id)
  let (env, id) ← appendName v env parent key
  return ({ env with wellKnown := env.wellKnown.set slot.toUInt64 id }, id)

structure Names where
  eq : UInt32
  quot : UInt32
  quotMk : UInt32
  lift : UInt32
  ind : UInt32
  u : UInt32
  v : UInt32
  alpha : UInt32
  beta : UInt32
  r : UInt32
  a : UInt32
  b : UInt32
  f : UInt32
  q : UInt32
  caseMk : UInt32

@[noinline] def ensureNames (src : KexpView) (env : NameTables) : Option (NameTables × Names) := do
  let (env, quot) ← known src env WellKnown.Quot 0 quotName
  let (env, mk) ← known src env WellKnown.Quot_mk quot mkName
  let (env, lift) ← known src env WellKnown.Quot_lift quot liftName
  let (env, ind) ← known src env WellKnown.Quot_ind quot indName
  let (env, u) ← intern src env uName
  let (env, v) ← intern src env vName
  let (env, alpha) ← intern src env ⟨0xb1ce, 2⟩
  let (env, beta) ← intern src env ⟨0xb2ce, 2⟩
  let (env, r) ← intern src env ⟨0x72, 1⟩
  let (env, a) ← intern src env ⟨0x61, 1⟩
  let (env, b) ← intern src env ⟨0x62, 1⟩
  let (env, f) ← intern src env ⟨0x66, 1⟩
  let (env, q) ← intern src env ⟨0x71, 1⟩
  let (env, caseMk) ← intern src env mkName
  let ⟨wk, ns, bs⟩ := env
  let eq := wk.get WellKnown.Eq.toUInt64
  return (NameTables.rejoin wk ns bs,
    ⟨eq, quot, mk, lift, ind, u, v, alpha, beta, r, a, b, f, q, caseMk⟩)

def fresh (env : Phase1Env) : Phase1Env × Bool :=
  let ⟨v, h, cs, wk, ns, ls, es, aux, ind, bs⟩ := env
  let (ns, bs, wk, quot) := resolve v ns bs wk WellKnown.Quot 0 quotName
  let (ns, bs, wk, mk) := resolve v ns bs wk WellKnown.Quot_mk quot mkName
  let (ns, bs, wk, lift) := resolve v ns bs wk WellKnown.Quot_lift quot liftName
  let (ns, bs, wk, qi) := resolve v ns bs wk WellKnown.Quot_ind quot indName
  let (cs, ok) := available cs quot mk lift qi (cs.len / 12)
  -- Level slices in constant expressions reserve bit 31 for the local arena.
  let room : Bool := v.numAuxU32.toUInt64 + aux.len + 4 <= LOCAL_BIT.toUInt64 &&
    v.numLevels.toUInt64 + ls.len / 4 + 4 <= LOCAL_BIT.toUInt64
  (rejoin v h cs wk ns ls es aux ind bs, ok && room)

open ExprHeader

-- Specialize stringHash to a single nonempty tail word. This works
-- before sealing, even when the name was just added to the byte suffix.
def shortNameHash (parent : UInt64) (key : Component) : UInt64 :=
  let h := (11 ^^^ (key.len.toUInt64 * multiplier) ^^^ key.word.toUInt64) * multiplier
  let h := (h ^^^ (h >>> 47)) * multiplier
  mixHash64 parent (h ^^^ (h >>> 47))

def paramSummary (key : Component) : UInt64 :=
  pack (mixHash64 2239 (shortNameHash 1723 key)).toUInt32 univParamBit 0 0

def node (env : Phase1Env) (e : ExprRec) (hdr : UInt64) : Added := do
  let ⟨v, h, cs, wk, ns, ls, es, aux, ind, bs⟩ := env
  let id := v.numExprs + h.len.toUInt32
  let env ← (rejoin v h cs wk ns ls es aux ind bs).addExtraExpr e hdr
  return (env, id)

-- All children of a quotient expression are earlier nodes in this suffix.
-- Keep the source, constants and unrelated owners out of every node result.
structure Exprs where
  base : UInt32
  headers : LinU64Vec
  nodes : LinU32Vec

abbrev Built := Option (Exprs × ExprId)

def appendExpr (base : UInt32) (h : LinU64Vec) (es : LinU32Vec) (e : ExprRec) (hdr : UInt64) : Built :=
  let id := base.toUInt64 + h.len
  if id >= LOCAL_BIT.toUInt64 then h.freeThen (es.freeThen none) else
  match es.reserve 6 with
  | none => h.freeThen none
  | some es =>
    match h.reserve 1 with
    | none => es.freeThen none
    | some h =>
      let es := (((((es.push e.tag).push e.a).push e.b).push e.c).push e.d).push e.e
      some (⟨base, h.push hdr, es⟩, id.toUInt32)

def bvar (env : Exprs) (i : UInt32) : Built :=
  appendExpr env.base env.headers env.nodes ⟨ExprTag.bvar, i, 0, 0, 0, 0⟩
    (pack (mixHash64 7 i.toUInt64).toUInt32 0 (i.toUInt64+1) 0)

def sortE (env : Exprs) (u : UInt32) (s : UInt64) : Built :=
  appendExpr env.base env.headers env.nodes ⟨ExprTag.sort, u, 0, 0, 0, 0⟩
    (pack (mixHash64 11 (s &&& 0xffffffff)).toUInt32 s 0 0)

def constE (env : Exprs) (name off : UInt32) (nameHash summary : UInt64) : Built :=
  let hash := mixHash64 5 (mixHash64 nameHash (mixHash64 7 (summary &&& 0xffffffff)))
  appendExpr env.base env.headers env.nodes ⟨ExprTag.const, name, off, 1, 0, 0⟩ (pack hash.toUInt32 summary 0 0)

def binaryE (env : Exprs) (e : ExprRec) (x y : ExprId) : Built :=
  let ⟨base, h, es⟩ := env
  let hdr := binary e.tag (h.get (x-base).toUInt64) (h.get (y-base).toUInt64)
  appendExpr base h es e hdr

def app (env : Exprs) (fn arg : ExprId) : Built :=
  binaryE env ⟨ExprTag.app, fn, arg, 0, 0, 0⟩ fn arg

def app2 (env : Exprs) (fn x y : ExprId) : Built := do
  let (env, fx) ← app env fn x
  app env fx y

def pi (env : Exprs) (name : UInt32) (dom body : ExprId)
    (bi : UInt32 := BinderTag.explicit) : Built :=
  binaryE env ⟨ExprTag.forallE, name, bi, dom, body, 0⟩ dom body

structure Context where
  names : Names
  sortU : ExprId
  sortMax1U : ExprId
  sortV : ExprId
  prop : ExprId
  quot : ExprId
  quotMk : ExprId
  eq : ExprId
  rel : ExprId
  x0 : ExprId
  x1 : ExprId
  x2 : ExprId
  x3 : ExprId
  x4 : ExprId

@[noinline] def prepare (env : Exprs) (n : Names) (params u : UInt32) :
    Option (Exprs × Context) := do
  let v := u+1
  let max1u := u+3
  let su := paramSummary uName
  let sv := paramSummary vName
  let hOne := mixHash64 2243 2221 &&& 0xffffffff
  let sMax1U := pack (mixHash64 2251 (mixHash64 hOne (su &&& 0xffffffff))).toUInt32 univParamBit 0 0
  let (env, sortU) ← sortE env u su
  let (env, sortMax1U) ← sortE env max1u sMax1U
  let (env, sortV) ← sortE env v sv
  let (env, prop) ← sortE env 0 2221
  let qh := shortNameHash 1723 quotName
  let (env, quot) ← constE env n.quot (params+2) qh su
  let (env, mk) ← constE env n.quotMk (params+2) (shortNameHash qh mkName) su
  let (env, eq) ← constE env n.eq (params+3) (shortNameHash 1723 ⟨0x7145, 2⟩) sv
  let (env, x0) ← bvar env 0
  let (env, x1) ← bvar env 1
  let (env, x2) ← bvar env 2
  let (env, x3) ← bvar env 3
  let (env, x4) ← bvar env 4
  -- In the context α, the relation domain is #0 → #1 → Prop.
  let (env, tail) ← pi env n.a x1 prop
  let (env, rel) ← pi env n.a x0 tail
  return (env, ⟨n, sortU, sortMax1U, sortV, prop, quot, mk, eq, rel, x0, x1, x2, x3, x4⟩)

def bindParams (env : Exprs) (c : Context) (body : ExprId) (bi : UInt32) : Built := do
  let (env, ty) ← pi env c.names.r c.rel body bi
  pi env c.names.alpha c.sortU ty BinderTag.implicit

@[noinline] def addMk (env : Exprs) (c : Context) : Built := do
  -- α r a ⊢ @Quot.{u} α r
  let (env, result) ← app2 env c.quot c.x2 c.x1
  let (env, body) ← pi env c.names.a c.x1 result
  bindParams env c body BinderTag.explicit

@[noinline] def addLift (env : Exprs) (c : Context) : Built := do
  let n := c.names
  -- α r β f a b ⊢ r a b
  let (env, rab) ← app2 env c.x4 c.x1 c.x0
  -- α r β f a b h ⊢ @Eq.{v} β (f a) (f b)
  let (env, fa) ← app env c.x3 c.x2
  let (env, fb) ← app env c.x3 c.x1
  let (env, lhs) ← app2 env c.eq c.x4 fa
  let (env, eq) ← app env lhs fb
  let (env, step) ← pi env n.a rab eq
  let (env, step) ← pi env n.b c.x4 step
  let (env, sanity) ← pi env n.a c.x3 step
  -- α r β f sanity ⊢ Quot r → β
  let (env, qr) ← app2 env c.quot c.x4 c.x3
  let (env, result) ← pi env n.a qr c.x3
  let (env, body) ← pi env n.a sanity result
  let (env, fn) ← pi env n.a c.x2 c.x1
  let (env, body) ← pi env n.f fn body
  let (env, body) ← pi env n.beta c.sortV body BinderTag.implicit
  bindParams env c body BinderTag.implicit

@[noinline] def addInd (env : Exprs) (c : Context) : Built := do
  let n := c.names
  let (env, qr) ← app2 env c.quot c.x1 c.x0
  let (env, motive) ← pi env n.a qr c.prop
  -- α r β a ⊢ β (@Quot.mk.{u} α r a)
  let (env, mk) ← app2 env c.quotMk c.x3 c.x2
  let (env, mkA) ← app env mk c.x0
  let (env, step) ← app env c.x1 mkA
  let (env, allQuot) ← pi env n.a c.x2 step
  -- α r β mk ⊢ ∀ q : Quot r, β q
  let (env, qr) ← app2 env c.quot c.x3 c.x2
  let (env, betaQ) ← app env c.x2 c.x0
  let (env, result) ← pi env n.q qr betaQ
  let (env, body) ← pi env n.caseMk allQuot result
  let (env, body) ← pi env n.beta motive body BinderTag.implicit
  bindParams env c body BinderTag.implicit

structure QuotTypes where
  quot : ExprId
  quotMk : ExprId
  lift : ExprId
  ind : ExprId

def buildTypes (env : Exprs) (n : Names) (params u : UInt32) : Option (Exprs × QuotTypes) := do
  let (env, c) ← prepare env n params u
  let (env, quot) ← bindParams env c c.sortMax1U BinderTag.explicit
  let (env, mk) ← addMk env c
  let (env, lift) ← addLift env c
  let (env, ind) ← addInd env c
  return (env, ⟨quot, mk, lift, ind⟩)

-- The two parameter lists share a prefix. Reserve their complete suffix
-- once, including the two singleton slices for constant nodes and the
-- levels 1 and max 1 u for Quot.{u} : ... → Sort (max 1 u).
def addParams (ls aux : LinU32Vec) (n : Names) (u : UInt32) : Option (LinU32Vec × LinU32Vec) :=
  match ls.reserve 16 with
  | none => aux.freeThen none
  | some ls =>
    match aux.reserve 4 with
    | none => ls.freeThen none
    | some aux =>
      let ls := (((ls.push LevelTag.param).push n.u).push 0).push 0
      let ls := (((ls.push LevelTag.param).push n.v).push 0).push 0
      let ls := (((ls.push LevelTag.succ).push 0).push 0).push 0
      let ls := (((ls.push LevelTag.max).push (u+2)).push u).push 0
      some (ls, (((aux.push n.u).push n.v).push u).push (u+1))

-- Publish in primitive-kind order, reusing one addConst result slot.
def register (env : Phase1Env) (idx params : UInt32) (n : Names) (t : QuotTypes)
    (left : UInt64) : Option Phase1Env :=
  if left = 0 then some env else
  let kind := 4 - left.toUInt32
  let (name, ty) := if kind == 0 then (n.quot, t.quot)
    else if kind == 1 then (n.quotMk, t.quotMk)
    else if kind == 2 then (n.lift, t.lift)
    else (n.ind, t.ind)
  match env.addConst ⟨ConstKind.quot, idx, name, params, if kind == 2 then 2 else 1,
      ty, NONE_ID, kind, 0, 0, 0, 0⟩ with
  | none => none
  | some env => register env idx params n t (left-1)
termination_by left.toNat
decreasing_by exact pred64_lt (by assumption)

end QuotInit

/-- Initialize the four primitives once. Every failure consumes the builder. -/
def addQuot (env : Phase1Env) (declIdx : UInt32) (quotInit : Bool) : Option (Phase1Env × Bool) := do
  if quotInit then return (env, true)
  let (env, ok) := checkEqType env
  if !ok then reject env else
  let (env, ok) := fresh env
  if !ok then reject env else
  let ⟨src, h, cs, wk, ns, ls, es, aux, ia, bs⟩ := env
  let some (⟨wk, ns, bs⟩, n) := ensureNames src ⟨wk, ns, bs⟩
    | h.freeThen (cs.freeThen (ls.freeThen (es.freeThen (aux.freeThen (ia.freeThen none)))))
  let u := src.numLevels + (ls.len / 4).toUInt32
  let params := src.numAuxU32 + aux.len.toUInt32
  let some (⟨_, h, es⟩, t) := buildTypes ⟨src.numExprs, h, es⟩ n params u
    | cs.freeThen (wk.freeThen (ns.freeThen (ls.freeThen (aux.freeThen (ia.freeThen (bs.freeThen none))))))
  let some (ls, aux) := addParams ls aux n u
    | h.freeThen (cs.freeThen (wk.freeThen (ns.freeThen (es.freeThen (ia.freeThen (bs.freeThen none))))))
  let env ← register (rejoin src h cs wk ns ls es aux ia bs) declIdx params n t 4
  return (env, true)

end LambekKernel
