import LambekKernel.Arena
import LambekKernel.BigNat

/-! Local expressions have a four-word stride. Their last three words have
the same little-endian layout as the sealed KEXP records. The result ID
NONE_ID signals exhaustion of the slab, index space or traversal fuel. -/
namespace LambekKernel
open LambekStd Arena Kexp ExprHeader

structure ExprNode where
  hdr : UInt64
  tag : UInt32
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

def ExprNode.decode (hdr x y z : UInt64) : ExprNode :=
  ⟨hdr, x.toUInt32, highWord x, y.toUInt32, highWord y, z.toUInt32, highWord z⟩

@[always_inline] def LocalArena.readWord (a : LocalArena) (i : UInt64) : UInt64 :=
  match a.storage with
  | .exhausted => 0
  | .live w .. => w.get i

@[always_inline] def readExprHdr (v : ExprView) (a : LocalArena) (id : UInt32) : UInt64 :=
  if id < LOCAL_BIT then v.readExprHdr id
  else a.readWord ((id &&& ID_MASK).toUInt64 * 4)

@[always_inline] def readExprWords (v : ExprView) (w : LinU64Vec) (id : UInt32) : ExprNode :=
  if id < LOCAL_BIT then
    let hdr := v.readExprHdr id
    let base := v.baseNumExprs
    if id < base then
      let p := v.baseExprsOff + 24 * id.toUInt64
      ExprNode.decode hdr (v.baseExprs.readU64LE p) (v.baseExprs.readU64LE (p + 8))
        (v.baseExprs.readU64LE (p + 16))
    else
      let p := v.exprsOff + 24 * (id - base).toUInt64
      ExprNode.decode hdr (v.ro.readU64LE p) (v.ro.readU64LE (p + 8)) (v.ro.readU64LE (p + 16))
  else
    let p := (id &&& ID_MASK).toUInt64 * 4
    ExprNode.decode (w.get p) (w.get (p + 1)) (w.get (p + 2)) (w.get (p + 3))

@[always_inline] def readExpr (v : ExprView) (a : LocalArena) (id : UInt32) : ExprNode :=
  match a.storage with
  | .exhausted => ⟨0, NONE_ID, 0, 0, 0, 0, 0⟩
  | .live w .. => readExprWords v w id

/-- Thread the owner through a read when the caller crosses a function boundary. -/
@[noinline] def inspectExpr (v : ExprView) (a : LocalArena) (id : UInt32) :
    LocalArena × ExprNode :=
  match a.storage with
  | .exhausted => (LocalArena.exhausted, ⟨0, NONE_ID, 0, 0, 0, 0, 0⟩)
  | .live w u l slab =>
    let node := readExprWords v w id
    ({a with storage := LocalArena.rejoin w u l slab}, node)

@[noinline] def inspectHdr (v : ExprView) (a : LocalArena) (id : UInt32) :
    LocalArena × UInt64 :=
  if id < LOCAL_BIT then (a, v.readExprHdr id) else
  match a.storage with
  | .exhausted => (LocalArena.exhausted, 0)
  | .live w u l slab =>
    let h := w.get ((id &&& ID_MASK).toUInt64 * 4)
    ({a with storage := LocalArena.rejoin w u l slab}, h)

abbrev ExprResult := LocalArena × ExprId

-- The header selects a candidate only. Equality requires the entire record,
-- and a constant pointing into the local auxiliary slab is never interned.
def allocExpr (a : LocalArena) (n : ExprNode) : ExprResult :=
  match a.storage with
  | .exhausted => (LocalArena.exhausted, NONE_ID)
  | .live w u l slab =>
    let eligible := !(n.tag == ExprTag.const && n.b >= LOCAL_BIT)
    let slot := consBase + ((n.hdr.toUInt32 ^^^ (n.tag * 0x9e3779b1)).toUInt64 &&& (consN-1))
    let x := packWords n.tag n.a
    let y := packWords n.b n.c
    let z := packWords n.d n.e
    let entry := slab.get slot
    let cand := if eligible && highWord entry == a.consGen then entry.toUInt32 else NONE_ID
    let p := cand.toUInt64 * 4
    if p + 3 < w.len && w.get p == n.hdr && w.get (p+1) == x &&
        w.get (p+2) == y && w.get (p+3) == z then
      ({a with storage := LocalArena.rejoin w u l slab}, LOCAL_BIT ||| cand)
    else
      let i := w.len >>> 2
      if i >= ID_MASK.toUInt64 then ({a with storage := LocalArena.rejoin w u l slab}, NONE_ID) else
      match LocalArena.ensureWords w 4 with
      | none => u.freeThen (l.freeThen (slab.freeThen
          (LocalArena.exhausted, NONE_ID)))
      | some w =>
        let w := (((w.push n.hdr).push x).push y).push z
        let slab := if eligible then slab.set slot (packWords i.toUInt32 a.consGen) else slab
        ({a with storage := LocalArena.rejoin w u l slab}, LOCAL_BIT ||| i.toUInt32)

namespace ExprHeader

def multiplier : UInt64 := 0xc6a4a7935bd1e995

def mixHash64 (h k : UInt64) : UInt64 :=
  let x := k * multiplier
  (h ^^^ x ^^^ (x >>> 47) ^^^ multiplier) * multiplier

def tailWord (r : RoBytes) (p fuel acc : UInt64) : UInt64 :=
  if fuel = 0 then acc else
  tailWord r p (fuel - 1) ((acc <<< 8) ||| (r.getByte (p + fuel - 1)).toUInt64)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def stringWords (r : RoBytes) (p fuel h : UInt64) : UInt64 :=
  if fuel = 0 then h else
  let k := r.readU64LE p * multiplier
  stringWords r (p + 8) (fuel - 1) ((h ^^^ ((k ^^^ (k >>> 47)) * multiplier)) * multiplier)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def stringHash (r : RoBytes) (p len : UInt64) : UInt64 :=
  let h := stringWords r p (len >>> 3) (11 ^^^ (len * multiplier))
  let rem := len &&& 7
  let h := if rem == 0 then h else (h ^^^ tailWord r (p + len - rem) rem 0) * multiplier
  let h := (h ^^^ (h >>> 47)) * multiplier
  h ^^^ (h >>> 47)

/-- LENV v1 stores the name table base at byte 88. The name IDs decrease
strictly along parent links. -/
def nameHashLoop (v : ExprView) (base id fuel : UInt64) : UInt64 :=
  if fuel = 0 then 1723 else if id == 0 then 1723 else
  let p := base + 16 * id
  let parent := (v.ro.readU32LE (p + 4)).toUInt64
  let tag := v.ro.readU32LE p
  let k := if tag == NameTag.str then
      stringHash v.ro (v.bytePoolOff + (v.ro.readU32LE (p + 8)).toUInt64)
        (v.ro.readU32LE (p + 12)).toUInt64
    else if tag == NameTag.num then v.ro.readU64LE (p + 8) else 17
  mixHash64 (nameHashLoop v base parent (fuel - 1)) k
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def nameHash (v : ExprView) (id : UInt32) : UInt64 :=
  nameHashLoop v v.namesOff id.toUInt64 id.toUInt64

end ExprHeader

def mkBVar (a : LocalArena) (i : UInt64) : ExprResult :=
  let r := if i >= rangeMax then rangeMax else i + 1
  let h := (mixHash64 7 i).toUInt32
  allocExpr a ⟨pack h 0 r 0, ExprTag.bvar, i.toUInt32, highWord i, 0, 0, 0⟩

def mkFVar (a : LocalArena) (id : UInt32) : ExprResult :=
  if id == NONE_ID then (a, NONE_ID) else
  allocExpr a ⟨pack (mixHash64 13 id.toUInt64).toUInt32 fvarBit 0 0, ExprTag.fvar, id, 0, 0, 0, 0⟩

def mkLitNatSmall (a : LocalArena) (n : UInt64) : ExprResult :=
  if n >>> 63 != 0 then (a, NONE_ID) else
  let h := (mixHash64 3 n).toUInt32
  allocExpr a ⟨h.toUInt64, ExprTag.litNat, 0, 0, n.toUInt32, highWord n, 1⟩

/-- A large literal references the minimal little-endian magnitude in the byte pool. -/
def mkLitNatBig (v : ExprView) (a : LocalArena) (off len : UInt32) : ExprResult :=
  let p := v.bytePoolOff + off.toUInt64
  if len < 8 || len > 134217728 || p > v.ro.len || len.toUInt64 > v.ro.len - p then
    (a, NONE_ID)
  else
  let n := v.ro.readU64LE p
  if (len == 8 && n >>> 63 == 0) || v.ro.getByte (p + len.toUInt64 - 1) == 0 then (a, NONE_ID) else
  allocExpr a ⟨(mixHash64 3 n) &&& 0xffffffff, ExprTag.litNat, off, len, 0, 0, 0⟩

namespace ExprHeader

@[inline] def larger (x y : UInt64) : UInt64 := if x < y then y else x

@[inline] def bindingRange (h : UInt64) : UInt64 :=
  let r := looseBVarRange h
  if r == 0 || r == rangeMax then r else r - 1

def binary (tag : UInt32) (x y : UInt64) : UInt64 :=
  let app := tag == ExprTag.app
  let d := 1 + larger (depth x) (depth y)
  let h := if app then mixHash64 x y else mixHash64 d (mixHash64 (x &&& 0xffffffff) (y &&& 0xffffffff))
  let r := larger (looseBVarRange x) (if app then looseBVarRange y else bindingRange y)
  pack h.toUInt32 (x ||| y) r d

def letHeader (t x b : UInt64) : UInt64 :=
  let d := 1 + larger (larger (depth t) (depth x)) (depth b)
  let h := mixHash64 d (mixHash64 (t &&& 0xffffffff) (mixHash64 (x &&& 0xffffffff) (b &&& 0xffffffff)))
  let r := larger (larger (looseBVarRange t) (looseBVarRange x)) (bindingRange b)
  pack h.toUInt32 (t ||| x ||| b) r d

end ExprHeader

def mkBinary (v : ExprView) (a : LocalArena) (tag name bi x y : UInt32) : ExprResult :=
  if x == NONE_ID || y == NONE_ID then (a, NONE_ID) else
  let (a, hx) := inspectHdr v a x
  let (a, hy) := inspectHdr v a y
  let h := binary tag hx hy
  if tag == ExprTag.app then allocExpr a ⟨h, tag, x, y, 0, 0, 0⟩
  else allocExpr a ⟨h, tag, name, bi, x, y, 0⟩

def mkApp (v : ExprView) (a : LocalArena) (fn arg : UInt32) : ExprResult :=
  mkBinary v a ExprTag.app 0 0 fn arg

def mkLam (v : ExprView) (a : LocalArena) (name bi dom body : UInt32) : ExprResult :=
  mkBinary v a ExprTag.lam name bi dom body

def mkForallE (v : ExprView) (a : LocalArena) (name bi dom body : UInt32) : ExprResult :=
  mkBinary v a ExprTag.forallE name bi dom body

def mkLetE (v : ExprView) (a : LocalArena) (name ty val body nonDep : UInt32) : ExprResult :=
  if ty == NONE_ID || val == NONE_ID || body == NONE_ID then (a, NONE_ID) else
  let (a, t) := inspectHdr v a ty
  let (a, x) := inspectHdr v a val
  let (a, b) := inspectHdr v a body
  allocExpr a ⟨letHeader t x b, ExprTag.letE, name, ty, val, body, nonDep⟩

def mkProj (v : ExprView) (a : LocalArena) (name idx obj : UInt32) : ExprResult :=
  if obj == NONE_ID then (a, NONE_ID) else
  let (a, t) := inspectHdr v a obj
  let key := mixHash64 (nameHash v name) (mixHash64 idx.toUInt64 (t &&& 0xffffffff))
  let h := mixHash64 (depth t + 1) key
  allocExpr a ⟨pack h.toUInt32 t (looseBVarRange t) (depth t + 1), ExprTag.proj, name, idx, obj, 0, 0⟩

def mkMData (v : ExprView) (a : LocalArena) (inner : UInt32) : ExprResult :=
  if inner == NONE_ID then (a, NONE_ID) else
  let (a, t) := inspectHdr v a inner
  allocExpr a ⟨t, ExprTag.mdata, inner, 0, 0, 0, 0⟩

namespace ExprWalk

/-- An absent slice denotes the single inline argument. Range arguments
are in binder order, so the last element corresponds to index zero. -/
structure Action where
  kind : UInt8
  off : UInt32
  len : UInt32
  arg : UInt32

def inst : UInt8 := 0
def abstr : UInt8 := 1
def lift : UInt8 := 2

def indexOf (u : LinU32Vec) (off id : UInt32) (fuel : UInt64) : LinU32Vec × UInt32 :=
  if fuel = 0 then (u, NONE_ID) else
  if u.get (off.toUInt64 + fuel - 1) == id then (u, (fuel - 1).toUInt32)
  else indexOf u off id (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def abstractVar (a : LocalArena) (op : Action) (e id : UInt32) (offset : UInt64) : ExprResult :=
  if op.off == NONE_ID then
    if op.arg == id then mkBVar a offset else (a, e)
  else
    match a.storage with
    | .exhausted => (LocalArena.exhausted, NONE_ID)
    | .live w u l slab =>
      let (u, i) := indexOf u op.off id op.len.toUInt64
      let a := {a with storage := LocalArena.rejoin w u l slab}
      if i == NONE_ID then (a, e) else mkBVar a (offset + (op.len - i - 1).toUInt64)

def substArg (a : LocalArena) (op : Action) (idx : UInt64) : ExprResult :=
  if op.off == NONE_ID then (a, op.arg) else
  a.getAux (op.off + op.len - 1 - idx.toUInt32)

def skip (op : Action) (offset h : UInt64) : Bool :=
  if op.kind == abstr then !hasFVar h else looseBVarRange h <= offset

@[noinline] def result (a : LocalArena) (r : UInt32) : ExprResult := (a, r)

def remember (memo : Bool) (key : UInt64) (res : ExprResult) : ExprResult :=
  let (a, r) := res
  if memo && r != NONE_ID then (a.walkInsert key r, r) else result a r

/-- On descent id is the next expression, on ascent it is the completed
child. A nonzero shift denotes a lift inside instantiation. The lift uses
a delimiter frame and bypasses the outer action's memo table. -/
structure Cursor where
  id : UInt32
  offset : UInt32
  shift : UInt32
  up : Bool

abbrev Step := LocalArena × Cursor

def done (shift : UInt32) (res : ExprResult) : Step :=
  let (a, r) := res
  (a, ⟨r, 0, shift, true⟩)

/-- One frame per parent. The two saved results are filled left to right.
Never rely on a child still being in the bounded cache when returning. -/
def enter (a : LocalArena) (c : Cursor) (n : ExprNode) : Step :=
  let child := if n.tag == ExprTag.app || n.tag == ExprTag.mdata then n.a
    else if n.tag == ExprTag.letE then n.b
    else if n.tag == ExprTag.lam || n.tag == ExprTag.forallE || n.tag == ExprTag.proj then n.c
    else NONE_ID
  if child == NONE_ID then done c.shift (a, c.id) else
  (a.pushFrame c.id c.offset NONE_ID NONE_ID, ⟨child, c.offset, c.shift, false⟩)

def rebuild (v : ExprView) (a : LocalArena) (f : LocalArena.Frame) (n : ExprNode)
    (r : UInt32) : ExprResult :=
  if n.tag == ExprTag.proj then
    if r == n.c then (a, f.e) else mkProj v a n.a n.b r
  else if n.tag == ExprTag.mdata then
    if r == n.a then (a, f.e) else mkMData v a r
  else if n.tag == ExprTag.letE then
    if f.x == n.b && f.y == n.c && r == n.d then (a, f.e) else mkLetE v a n.a f.x f.y r n.e
  else
    let same := if n.tag == ExprTag.app then f.x == n.a && r == n.b else f.x == n.c && r == n.d
    if same then (a, f.e) else mkBinary v a n.tag n.a n.b f.x r

/-- Level substitution ignores binder depth. Term walks increment it
only for the body of a lambda, Pi or let. -/
def resume (v : ExprView) (a : LocalArena) (c : Cursor) (binders memo : Bool) : Step :=
  let (a, f) := a.popFrame
  if f.e == NONE_ID then done 0 (a, c.id) else
  let (a, n) := inspectExpr v a f.e
  let first := f.x == NONE_ID
  if first && n.tag == ExprTag.letE then
    (a.pushFrame f.e f.offset c.id NONE_ID, ⟨n.c, f.offset, c.shift, false⟩)
  else if first && n.tag == ExprTag.app then
    (a.pushFrame f.e f.offset c.id NONE_ID, ⟨n.b, f.offset, c.shift, false⟩)
  else if (n.tag == ExprTag.letE && f.y == NONE_ID) ||
      (first && (n.tag == ExprTag.lam || n.tag == ExprTag.forallE)) then
    if binders && f.offset == NONE_ID then done c.shift (a, NONE_ID) else
    let x := if n.tag == ExprTag.letE then f.x else c.id
    let offset := if binders then f.offset + 1 else f.offset
    (a.pushFrame f.e f.offset x c.id, ⟨n.d, offset, c.shift, false⟩)
  else
    done c.shift (remember memo (packWords f.e f.offset) (rebuild v a f n c.id))

def descend (v : ExprView) (a : LocalArena) (op : Action) (c : Cursor)
    (atLimit memo : Bool) : Step :=
  let op := if c.shift == 0 then op else ⟨lift, NONE_ID, 0, c.shift⟩
  let offset := c.offset.toUInt64
  let (a, h) := inspectHdr v a c.id
  if skip op offset h then done c.shift (a, c.id) else
  let (a, hit) := if memo then a.walkLookup (packWords c.id c.offset) else (a, NONE_ID)
  if hit != NONE_ID then done c.shift (a, hit) else
  if atLimit then done c.shift (a, NONE_ID) else
  let (a, n) := inspectExpr v a c.id
  if n.tag == ExprTag.bvar then
    let i := packWords n.a n.b
    if i < offset || op.kind == abstr then done c.shift (a, c.id)
    else if op.kind == lift then
      let j := i + op.arg.toUInt64
      done c.shift (if j < i then (a, NONE_ID) else mkBVar a j)
    else if i - offset >= op.len.toUInt64 then done 0 (mkBVar a (i - op.len.toUInt64))
    else if offset == 0 then done 0 (substArg a op i)
    else
      let (a, val) := substArg a op (i - offset)
      (a.pushFrame NONE_ID 0 0 0, ⟨val, 0, c.offset, false⟩)
  else if n.tag == ExprTag.fvar then done c.shift (abstractVar a op c.id n.a offset)
  else enter a c n

-- Keep the caller's depth budget independent of the number of siblings.
-- The separate step counter bounds even a walk with repeated cache eviction.
def visitLoop (v : ExprView) (a : LocalArena) (op : Action) (c : Cursor)
    (mark fuel steps : UInt64) (useCache : Bool) : ExprResult :=
  if steps = 0 then (a, NONE_ID) else
  if c.id == NONE_ID || a.isExhausted then (a, NONE_ID) else
  let (a, pos) := a.mark
  if c.up && pos == mark then (a, c.id) else
  let memo := useCache && c.shift == 0
  let (a, next) := if c.up then resume v a c true memo
    else descend v a op c (decide ((pos - mark) / 4 >= fuel)) memo
  visitLoop v a op next mark fuel (steps - 1) useCache
termination_by steps.toNat
decreasing_by exact pred64_lt (by assumption)

def visit (v : ExprView) (a : LocalArena) (op : Action) (e : UInt32)
    (offset fuel : UInt64) (useCache : Bool) : ExprResult :=
  if offset > 0xffffffff then (a, NONE_ID) else
  let (a, mark) := a.mark
  let (a, r) := visitLoop v a op ⟨e, offset.toUInt32, 0, false⟩ mark fuel Arena.walkSteps useCache
  (a.restoreLen mark, r)

def range (v : ExprView) (a : LocalArena) (kind : UInt8) (e off len : UInt32)
    (fuel : UInt64) : ExprResult :=
  if len == 0 then (a, e) else
  let (a, size) := a.auxLen
  if off.toUInt64 + len.toUInt64 <= size then
    visit v a ⟨kind, off, len, 0⟩ e 0 fuel true
  else (a, NONE_ID)

end ExprWalk

def instantiate1 (v : ExprView) (a : LocalArena) (e substVal : UInt32) (fuel : UInt64) :
    ExprResult :=
  ExprWalk.visit v a.nextWalkGen ⟨ExprWalk.inst, NONE_ID, 1, substVal⟩ e 0 fuel true

def instantiateRev (v : ExprView) (a : LocalArena) (e substOff substLen : UInt32)
    (fuel : UInt64) : ExprResult :=
  ExprWalk.range v a.nextWalkGen ExprWalk.inst e substOff substLen fuel

/-- The slice contains local FVar IDs, in order of introduction. -/
def abstractRange (v : ExprView) (a : LocalArena) (e fvarsOff fvarsLen : UInt32)
    (fuel : UInt64) : ExprResult :=
  ExprWalk.range v a.nextWalkGen ExprWalk.abstr e fvarsOff fvarsLen fuel

def abstract1 (v : ExprView) (a : LocalArena) (e fvarId : UInt32) (fuel : UInt64) :
    ExprResult :=
  ExprWalk.visit v a.nextWalkGen ⟨ExprWalk.abstr, NONE_ID, 1, fvarId⟩ e 0 fuel true

def liftLooseBVars (v : ExprView) (a : LocalArena) (e s d : UInt32) (fuel : UInt64) :
    ExprResult :=
  if d == 0 then (a, e) else
  ExprWalk.visit v a.nextWalkGen ⟨ExprWalk.lift, NONE_ID, 0, d⟩ e s.toUInt64 fuel true

namespace AppSpine

def scan (v : ExprView) (a : LocalArena) (e count : UInt32) (fuel : UInt64) :
    LocalArena × UInt32 × UInt32 :=
  if e == NONE_ID then (a, NONE_ID, NONE_ID) else
  let (a, n) := inspectExpr v a e
  if n.tag != ExprTag.app then (a, e, count) else
  if fuel = 0 then (a, NONE_ID, NONE_ID) else
  scan v a n.a (count + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

-- Scan first so failure leaves the auxiliary stack untouched. Fill the
-- reserved slice from the end, in one pass without an in-place reversal.
def collect (v : ExprView) (a : LocalArena) (e off : UInt32) (fuel : UInt64) : LocalArena :=
  if fuel = 0 then a else
  let (a, n) := inspectExpr v a e
  collect v (a.putAux (off + (fuel-1).toUInt32) n.b) n.a off (fuel-1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def rebuild (v : ExprView) (a : LocalArena) (fn : UInt32) (off fuel : UInt64) : ExprResult :=
  if fuel = 0 then (a, fn) else
  let (a, arg) := a.getAux off.toUInt32
  let (a, e) := mkApp v a fn arg
  if e == NONE_ID then (a, NONE_ID) else rebuild v a e (off + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

end AppSpine

def getAppFn (v : ExprView) (a : LocalArena) (e : UInt32) (fuel : UInt64) : ExprResult :=
  let (a, fn, _) := AppSpine.scan v a e 0 fuel
  (a, fn)

def getAppNumArgs (v : ExprView) (a : LocalArena) (e : UInt32) (fuel : UInt64) : ExprResult :=
  let (a, _, len) := AppSpine.scan v a e 0 fuel
  (a, len)

/-- Returns the head and a left-to-right slice (raw word offset, count).
On failure the auxiliary stack is restored to the entry mark. -/
def collectAppArgs (v : ExprView) (a : LocalArena) (e : UInt32) (fuel : UInt64) :
    LocalArena × UInt32 × UInt32 × UInt32 :=
  let (a, head, len) := AppSpine.scan v a e 0 fuel
  if head == NONE_ID then (a, NONE_ID, 0, 0) else
  let (a, off) := a.reserveAux len
  if off == NONE_ID then (a, NONE_ID, 0, 0) else
  (AppSpine.collect v a e off len.toUInt64, head, off, len)

def mkAppN (v : ExprView) (a : LocalArena) (fn argsOff argsLen : UInt32) : ExprResult :=
  let (a, size) := a.auxLen
  if argsOff.toUInt64 + argsLen.toUInt64 <= size then
    AppSpine.rebuild v a fn argsOff.toUInt64 argsLen.toUInt64
  else (a, NONE_ID)

namespace ExprLevels

/-- Level summaries carry the low hash word and the two universe flags.
Pass the summary from the level worker for a local ID. -/
def summary (v : ExprView) (id : UInt32) (fuel : UInt64) : UInt64 :=
  if id == 0 then 2221 else
  if fuel = 0 then 0 else
  let p := v.levelsOff + id.toUInt64 * 16
  let tag := v.ro.readU32LE p
  let x := v.ro.readU32LE (p + 4)
  if tag == LevelTag.param then pack (mixHash64 2239 (nameHash v x)).toUInt32 univParamBit 0 0
  else if tag == LevelTag.mvar then pack (mixHash64 2237 x.toUInt64).toUInt32 univMVarBit 0 0
  else
    let a := summary v x (fuel - 1)
    if tag == LevelTag.succ then pack (mixHash64 2243 (a &&& 0xffffffff)).toUInt32 a 0 0
    else
      let y := v.ro.readU32LE (p + 8)
      let b := if x == y then a else summary v y (fuel - 1)
      let h := mixHash64 (if tag == LevelTag.max then 2251 else 2267)
        (mixHash64 (a &&& 0xffffffff) (b &&& 0xffffffff))
      pack h.toUInt32 (a ||| b) 0 0
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

@[always_inline] def get (v : ExprView) (u : LinU32Vec) (off : UInt32) (i : UInt64) : UInt32 :=
  if off < LOCAL_BIT then v.ro.readU32LE (v.auxU32Off + (off.toUInt64 + i) * 4)
  else u.get ((off &&& ID_MASK).toUInt64 + i)

/-- Local level summaries are supplied in two auxiliary words per argument
when the level belongs to a separate worker-owned level arena. -/
def fold (v : ExprView) (u : LinU32Vec) (off summaries : UInt32) (i fuel h flags : UInt64) :
    LinU32Vec × UInt64 × UInt64 :=
  if fuel = 0 then (u, h, flags) else
  let id := get v u off i
  if id == NONE_ID || (id >= LOCAL_BIT && summaries == NONE_ID) then (u, 0, 1) else
  let p := summaries.toUInt64 + i * 2
  let s := if id < LOCAL_BIT then summary v id (id.toUInt64 + 1)
    else packWords (u.get p) (u.get (p + 1))
  fold v u off summaries (i + 1) (fuel - 1) (mixHash64 h (s &&& 0xffffffff))
    (flags ||| (s &&& (univParamBit ||| univMVarBit)))
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def equal (v : ExprView) (x y : UInt32) (fuel : UInt64) : Bool :=
  if x == y then true else
  if fuel = 0 then false else
  if x >= v.numLevels || y >= v.numLevels then false else
  let p := v.levelsOff + x.toUInt64 * 16
  let q := v.levelsOff + y.toUInt64 * 16
  let t := v.ro.readU32LE p
  if t != v.ro.readU32LE q then false else
  let a := v.ro.readU32LE (p + 4)
  let b := v.ro.readU32LE (q + 4)
  if t == LevelTag.param || t == LevelTag.mvar then a == b
  else if t == LevelTag.zero then true
  else equal v a b (fuel - 1) && (t == LevelTag.succ ||
    equal v (v.ro.readU32LE (p + 8)) (v.ro.readU32LE (q + 8)) (fuel - 1))
termination_by fuel.toNat
decreasing_by all_goals exact pred64_lt (by assumption)

def equalSlice (v : ExprView) (u : LinU32Vec) (x y : UInt32) (fuel : UInt64) :
    LinU32Vec × Bool :=
  if fuel = 0 then (u, true) else
  let a := get v u x (fuel - 1)
  let b := get v u y (fuel - 1)
  if equal v a b v.numLevels.toUInt64 then equalSlice v u x y (fuel - 1) else (u, false)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

end ExprLevels

def mkSort (v : ExprView) (a : LocalArena) (level : UInt32) (localSummary : UInt64 := 0) :
    ExprResult :=
  if level == NONE_ID || (level >= LOCAL_BIT && localSummary == 0) then (a, NONE_ID) else
  let s := if level >= LOCAL_BIT then localSummary else ExprLevels.summary v level (level.toUInt64 + 1)
  let h := pack (mixHash64 11 (s &&& 0xffffffff)).toUInt32 s 0 0
  allocExpr a ⟨h, ExprTag.sort, level, 0, 0, 0, 0⟩

/-- Bit 31 of off selects auxU32. A clear bit selects the sealed aux table.
The optional summary slice is temporary and is never retained by the node. -/
def mkConstLocal (v : ExprView) (a : LocalArena) (name off len : UInt32)
    (summaries : UInt32 := NONE_ID) : ExprResult :=
  match a.storage with
  | .exhausted => (LocalArena.exhausted, NONE_ID)
  | .live w u l slab =>
    if (off >= LOCAL_BIT && (off &&& ID_MASK).toUInt64 + len.toUInt64 > u.len) ||
        (summaries != NONE_ID && summaries.toUInt64 + 2 * len.toUInt64 > u.len) then
      ({a with storage := LocalArena.rejoin w u l slab}, NONE_ID)
    else
      let (u, h, flags) := ExprLevels.fold v u off summaries 0 len.toUInt64 7 0
      let a : LocalArena := {a with storage := LocalArena.rejoin w u l slab}
      if flags == 1 then (a, NONE_ID) else
      let hash := mixHash64 5 (mixHash64 (nameHash v name) h)
      allocExpr a ⟨pack hash.toUInt32 flags 0 0, ExprTag.const, name, off, len, 0, 0⟩

namespace ExprEq

@[noinline] def different (a : LocalArena) : LocalArena × Bool := (a, false)

def bytes (r : RoBytes) (i j fuel : UInt64) : Bool :=
  if fuel = 0 then true else
  r.getByte i == r.getByte j && bytes r (i + 1) (j + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by exact pred64_lt (by assumption)

def literal (v : ExprView) (x y : ExprNode) : Bool :=
  if x.tag == ExprTag.litNat && (x.e != 0 || y.e != 0) then
    x.e == y.e && x.c == y.c && x.d == y.d
  else x.b == y.b && (x.a == y.a ||
    bytes v.ro (v.bytePoolOff + x.a.toUInt64) (v.bytePoolOff + y.a.toUInt64) x.b.toUInt64)

def literalNat (v : ExprView) (n : NatArena) (x y : ExprNode) : NatArena × Bool :=
  let xe := x.e
  let ye := y.e
  if xe == 1 then
    if ye == 1 then (n, x.c == y.c && x.d == y.d)
    else if ye == 0 then
      (n, BigNat.eqU64LeRoBytes (packWords x.c x.d) v.ro (v.bytePoolOff + y.a.toUInt64) y.b.toUInt64)
    else
      BigNat.eqU64 n (packWords y.c y.d) (packWords x.c x.d)
  else if xe == 0 then
    if ye == 0 then
      (n, BigNat.eqRoBytes v.ro (v.bytePoolOff + x.a.toUInt64) x.b.toUInt64
        (v.bytePoolOff + y.a.toUInt64) y.b.toUInt64)
    else if ye == 1 then
      (n, BigNat.eqU64LeRoBytes (packWords y.c y.d) v.ro (v.bytePoolOff + x.a.toUInt64) x.b.toUInt64)
    else
      BigNat.eqLeRoBytes n (packWords y.c y.d) v.ro (v.bytePoolOff + x.a.toUInt64) x.b.toUInt64
  else
    if ye == 2 then
      BigNat.natEq n (packWords x.c x.d) (packWords y.c y.d)
    else if ye == 1 then
      BigNat.eqU64 n (packWords x.c x.d) (packWords y.c y.d)
    else
      BigNat.eqLeRoBytes n (packWords x.c x.d) v.ro (v.bytePoolOff + y.a.toUInt64) y.b.toUInt64

def compareConst (v : ExprView) (a : LocalArena) (x y : ExprNode) : LocalArena × Bool :=
  if x.a != y.a || x.c != y.c then (a, false)
  else if x.b == y.b then (a, true)
  else
    match a.storage with
    | .exhausted => (LocalArena.exhausted, false)
    | .live w u l slab =>
      let (u, ok) := ExprLevels.equalSlice v u x.b y.b x.c.toUInt64
      ({a with storage := LocalArena.rejoin w u l slab}, ok)

-- Metadata inherits its child's full header and all Nat literal encodings
-- hash their low 64-bit magnitude, so structurally equal terms below range
-- saturation always share the same 32-bit hash at every depth.
def mismatch (h k : UInt64) : Bool :=
  h >>> 40 != k >>> 40 ||
    (h.toUInt32 != k.toUInt32 && looseBVarRange h < rangeMax && looseBVarRange k < rangeMax)

def pairKey (x y : UInt32) : UInt64 :=
  if x < y then packWords x y else packWords y x

structure Pair where
  left : UInt32
  right : UInt32
  up : Bool

abbrev Step := LocalArena × NatArena × Pair

def verdict (a : LocalArena) (n : NatArena) (ok : Bool) : Step :=
  (a, n, ⟨if ok then 1 else NONE_ID, 0, true⟩)

-- The parent pair becomes reusable only after the last child succeeds.
-- The stage selects the next sibling, preserving argument-first app
-- comparison and type, value, body order for let.
def finish : UInt32 := 0
def appFn : UInt32 := 1
def letVal : UInt32 := 2
def body : UInt32 := 3

def child (a : LocalArena) (n : NatArena) (p : Pair) (stage x y : UInt32) : Step :=
  (a.pushFrame p.left p.right stage 0, n, ⟨x, y, false⟩)

def resume (v : ExprView) (a : LocalArena) (n : NatArena) : Step :=
  let (a, f) := a.popFrame
  if f.x == finish then verdict (a.walkInsert (pairKey f.e f.offset) 1) n true else
  let (a, x) := inspectExpr v a f.e
  let (a, y) := inspectExpr v a f.offset
  let p : Pair := ⟨f.e, f.offset, false⟩
  if f.x == appFn then child a n p finish x.a y.a
  else if f.x == letVal then child a n p body x.c y.c
  else child a n p finish x.d y.d

def descend (v : ExprView) (a : LocalArena) (n : NatArena) (p : Pair) (atLimit : Bool) : Step :=
  if p.left == p.right then verdict a n true else
  let (a, hit) := a.walkLookup (pairKey p.left p.right)
  if hit != NONE_ID then verdict a n true else
  if atLimit then verdict a n false else
  let (a, x) := inspectExpr v a p.left
  if x.tag == ExprTag.mdata then child a n p finish x.a p.right else
  let (a, y) := inspectExpr v a p.right
  if y.tag == ExprTag.mdata then child a n p finish p.left y.a
  else if x.tag != y.tag || mismatch x.hdr y.hdr then verdict a n false
  else if x.tag == ExprTag.app then child a n p appFn x.b y.b
  else if x.tag == ExprTag.lam || x.tag == ExprTag.forallE then child a n p body x.c y.c
  else if x.tag == ExprTag.letE then
    if x.e != y.e then verdict a n false else child a n p letVal x.b y.b
  else if x.tag == ExprTag.proj then
    if x.a == y.a && x.b == y.b then child a n p finish x.c y.c else verdict a n false
  else if x.tag == ExprTag.const then
    let (a, ok) := compareConst v a x y
    verdict a n ok
  else if x.tag == ExprTag.sort then verdict a n (ExprLevels.equal v x.a y.a v.numLevels.toUInt64)
  else if x.tag == ExprTag.litNat then
    let (n, ok) := literalNat v n x y
    verdict a n ok
  else if x.tag == ExprTag.litStr || x.tag == ExprTag.litByteArray then
    verdict a n (literal v x y)
  else verdict a n (x.a == y.a && x.b == y.b)

def equalLoop (v : ExprView) (a : LocalArena) (n : NatArena) (p : Pair) (mark fuel steps : UInt64) :
    LocalArena × NatArena × Bool :=
  if steps = 0 then (a, n, false) else
  if p.left == NONE_ID || p.right == NONE_ID || a.isExhausted then (a, n, false) else
  let (a, pos) := a.mark
  if p.up && pos == mark then (a, n, true) else
  let (a, n, next) :=
    if p.up then resume v a n else descend v a n p (decide ((pos - mark) / 4 >= fuel))
  equalLoop v a n next mark fuel (steps - 1)
termination_by steps.toNat
decreasing_by exact pred64_lt (by assumption)

def equal (v : ExprView) (a : LocalArena) (n : NatArena) (e1 e2 : UInt32) (fuel : UInt64) :
    LocalArena × NatArena × Bool :=
  let (a, mark) := a.mark
  let (a, n, ok) := equalLoop v a n ⟨e1, e2, false⟩ mark fuel Arena.walkSteps
  (a.restoreLen mark, n, ok)

end ExprEq

/-- Alpha equality respects let nonDep, ignores binder annotations,
erases metadata at every depth, and compares Nat literals by value.
A failed comparison never proves defEq. -/
def exprEqStruct (v : ExprView) (a : LocalArena) (n : NatArena) (e1 e2 : UInt32) (fuel : UInt64) :
    LocalArena × NatArena × Bool :=
  if e1 == NONE_ID || e2 == NONE_ID then (a, n, false) else
  if e1 == e2 then (a, n, true) else
  ExprEq.equal v a.nextWalkGen n e1 e2 fuel

end LambekKernel
