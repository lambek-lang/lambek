import LambekSpec.Base
import LambekSpec.PCM
import LambekSpec.SimdArith
import LambekSpec.Index
import LambekSpec.Syntax

/-! A single verifier for the Cartesian and separating contexts of LambekIR.
    Declaration indices are sparse. Only value, capability and package binders
    in a function consume preorder numbers. -/

namespace LambekSpec
namespace Verify

abbrev V := ValTy PoolRef
abbrev C := CapTy PoolRef
abbrev E := ElemTy PoolRef

def byte : E := .bits (.int .u8) true
def full : MemPerm := .read (.share .one)
def pow2 (a : Nat) := a != 0 && (a &&& (a - 1)) == 0

def signature (f : Func) : FuncSig :=
  ⟨f.quant, f.paramVals.map Prod.snd, f.paramCaps.map Prod.snd, f.retVals, f.retCaps⟩

-- Sparse keys take one branch per significant bit, with no allocation
-- proportional to an untrusted ID. The leading 1 of key+1 is the root.
inductive Table (α : Type) where
  | nil
  | node (v : Option α) (left right : Table α)

namespace Table
variable {α : Type}
def read (k : Nat) : Nat → Table α → Option α
  | _, .nil => none
  | 0, .node x _ _ => x
  | n+1, .node _ l r => read k n (if k.testBit n then r else l)

def insertAt (k : Nat) (x : α) : Nat → Table α → Table α
  | 0, .nil => .node (some x) .nil .nil
  | 0, .node _ l r => .node (some x) l r
  | n+1, t =>
    let (a,l,r) := match t with
      | .nil => (none, .nil, .nil)
      | .node a l r => (a,l,r)
    if k.testBit n then .node a l (insertAt k x n r)
    else .node a (insertAt k x n l) r

def put (t : Table α) (k : Nat) (x : α) := insertAt (k+1) x (k+1).log2 t
def get (t : Table α) (k : Nat) := read (k+1) (k+1).log2 t

def make (xs : List (Nat × α)) : Option (Table α) :=
  xs.foldlM (fun t (k,x) => do
    guard (t.get k).isNone
    return t.put k x) Table.nil
end Table

def unique (xs : List Nat) := (Table.make (xs.map fun x => (x, ()))).isSome

-- White, grey and black DFS. Finishing order also gives the dependency
-- order for computing representation joins once per declaration.
structure Search where
  seen : Table Bool := .nil
  finished : List Nat := []

def visit (g : Table (List Nat)) : Nat → Search → Nat → Option Search
  | fuel, s, k => do
    match s.seen.get k with
    | some true => return s
    | some false => none
    | none =>
      let n+1 := fuel | none
      let edges ← g.get k
      let d ← edges.foldlM (visit g n) { s with seen := s.seen.put k false }
      return ⟨d.seen.put k true,k::d.finished⟩

def order (xs : List (Nat × List Nat)) : Option (List Nat) := do
  let g ← Table.make xs
  let s ← (xs.map Prod.fst).foldlM (visit g xs.length) {}
  return s.finished.reverse

def acyclic (xs : List (Nat × List Nat)) := (order xs).isSome

def extend (s : NomScope) (q : NomQuant) : Option NomScope := do
  guard (NomSort.all.all fun i =>
    let ns := q.toNomSet.get i
    unique ns && ns.all (s.freshNom i))
  guard (unique q.pos && q.pos.all fun x => !s.pos.contains x)
  return { s with noms := q.toNomSet.zipWith List.append s.noms, pos := q.pos ++ s.pos }

def instantiates (s : NomScope) (q : FuncQuant) (σ : CallSubst) : Bool :=
  s.closedCallSubst σ &&
  decide (σ.cells.map Prod.fst = q.forallNoms.cell) &&
  decide (σ.pools.map Prod.fst = q.forallNoms.pool) &&
  decide (σ.brands.map Prod.fst = q.forallNoms.brand) &&
  decide (σ.packs.map Prod.fst = q.forallNoms.pack) &&
  decide (σ.handles.map Prod.fst = q.forallNoms.handle) &&
  q.forallNoms.stack.isEmpty &&
  decide (σ.pos.map Prod.fst = q.forallPos) &&
  decide (σ.shares.map Prod.fst = q.forallShares) &&
  σ.shares.all fun p => p.2.isAlwaysTotal

def witnesses (s : NomScope) (q : NomQuant) (w : ExistsWits) :=
  decide (w.domain = q) && s.closedExistsWits w

def rename (q r : NomQuant) : Option ExistsWits := do
  let w : ExistsWits := {
    cells := q.cells.zip r.cells, pools := q.pools.zip (r.pools.map PoolRef.var)
    packs := q.packs.zip r.packs, handles := q.handles.zip r.handles
    pos := q.pos.zip (r.pos.map PosExpr.var) }
  guard (q.cells.length == r.cells.length && q.pools.length == r.pools.length &&
    q.packs.length == r.packs.length && q.handles.length == r.handles.length &&
    q.pos.length == r.pos.length)
  return w

def combine (σ : CallSubst) (w : ExistsWits) : CallSubst :=
  { σ with
    cells := w.cells ++ σ.cells, pools := w.pools ++ σ.pools,
    packs := w.packs ++ σ.packs, handles := w.handles ++ σ.handles, pos := w.pos ++ σ.pos }

def strictRange (a : PackArm) (l h : PosExpr) : Bool :=
  (l.baseVar == h.baseVar && l.delta < h.delta) ||
  a.zeroValWits.any (fun
    | .isOne s x y => s != 0 && decide (l = x ∧ h = y)
    | .ltPos x y => decide (l = x ∧ h = y)
    | _ => false) ||
  a.valTypes.any (fun
    | .idx s x y => s != 0 && decide (l = x ∧ h = y)
    | _ => false)

def owned (a : PackArm) (c : CellVar) (start : Option PosExpr) :=
  a.hiddenCaps.any fun
    | .base d l _ => c == d && start.all fun x => decide (x = l)
    | .mem _ d l h _ => c == d && strictRange a l h && start.all fun x => decide (x = l)
    | .atomic _ d l h _ => c == d && strictRange a l h && start.all fun x => decide (x = l)
    | _ => false

structure Slot where
  rep : SlotRep
  target : Option DeclPool := none

def poolSlot (copy : Bool) : PackPool → Option Slot
  | .static => some ⟨.ptr, some .static⟩
  | .param i => if copy then some ⟨.ptr, some (.param i)⟩ else none
  | .local _ => none

abbrev Reps := Table (Array Slot)

def slot (known : Reps) (copy : Bool) (a : PackArm) : ValTy PackPool → Option Slot
  | .nz => some ⟨.word true, none⟩
  | .bits (.int _) | .len .. | .idx .. | .cut .. | .fnPtr _ => some ⟨.word false, none⟩
  | .ptr _ (.cell c) l _ => if owned a c (some l) then some ⟨.ptr, none⟩ else none
  | .ptr _ (.pool r false) l h => if strictRange a l h then poolSlot copy r else none
  | .closure r .. => poolSlot copy r
  | .packSlot k ps _ i false .own => do
    let row ← known.get k
    let s ← row[i]?
    match s.target with
    | some (.param j) =>
      let r ← poolSlot copy (← listGet ps j)
      return { s with target := r.target }
    | _ => return s
  | _ => none

def joinSlot (i k : Nat) (nullNiche : Bool) (a : Option Slot) (b : Slot) : Option Slot := do
  if i == k then
    guard a.isNone
    if nullNiche then
      guard (decide (b.rep = .ptr))
      return { b with rep := .optPtr }
    guard (decide (b.rep = .word true))
    return ⟨.word false, none⟩
  match a, b.rep with
  | none, .word false | none, .optPtr => return b
  | some ⟨.word x, _⟩, .word y => return ⟨.word (x && y), none⟩
  | some ⟨.ptr,t⟩, .optPtr | some ⟨.optPtr,t⟩, .ptr =>
    guard (decide (t = b.target))
    return ⟨.optPtr,t⟩
  | some x, _ => guard (decide (x.target = b.target ∧ x.rep = b.rep)); return b
  | _, _ => none

def storage (pd : PackDecl) (known : Reps := .nil) : Option (List Slot) := do
  guard (pd.slotCount != 0)
  match pd.disc, pd.arms with
  | .unit, [a] =>
    guard (a.valTypes.length == pd.slotCount)
    a.valTypes.mapM (slot known pd.isCopy a)
  | .nicheNull k, [a,b] | .nicheZero k, [a,b] =>
    guard (k < pd.slotCount && a.valTypes.length ≤ k && b.valTypes.length == pd.slotCount)
    let xs ← a.valTypes.mapM (slot known pd.isCopy a)
    let ys ← b.valTypes.mapM (slot known pd.isCopy b)
    let xs := xs.toArray
    ys.zipIdx.mapM fun (y,i) => joinSlot i k (decide (pd.disc = .nicheNull k))
      xs[i]? y
  | _, _ => none

end Verify
open Verify

def storableKind? (pd : PackDecl) (known : Reps := .nil) : Option (List SlotRep) :=
  (storage pd known).map (List.map Slot.rep)

namespace Verify

structure Env extends Prog where
  layouts : Table ContainerLayout
  packIndex : Table PackDecl
  reps : Reps
  sigIndex : Table FuncSig
  functions : Table Func
  foreign : Table ExternDecl
  constants : Table StaticDecl

def Env.word (p : Env) : V := .bits (.int p.wordWidth.intWidth)

def packEdges (pd : PackDecl) := pd.arms.flatMap fun a =>
  (a.valTypes.filterMap fun
    | .packSlot k .. | .packTag k .. => some k
    | _ => none) ++ a.hiddenCaps.filterMap fun
    | .packCap k .. => some k
    | _ => none

def representations (ds : Table PackDecl) (ids : List Nat) : Reps :=
  ids.foldl (fun rows k =>
    match ds.get k >>= (fun pd => storage pd rows) with
    | some rs => rows.put k rs.toArray
    | none => rows) .nil

def index (p : Prog) : Option Env := do
  let ds ← Table.make p.packs
  let ids ← order (p.packs.map fun (k,pd) => (k,packEdges pd))
  return ⟨p, ← Table.make p.schema, ds, representations ds ids, ← Table.make p.sigs,
    ← Table.make (p.funcs.map fun f => (f.id,f)), ← Table.make (p.externs.map fun e => (e.id,e)),
    ← Table.make (p.statics.map fun s => (s.id,s))⟩

def Env.sizeOfElem (p : Env) {P : Type} (t : ElemTy P) : Option Nat :=
  match t with
  | .data k _ => (p.layouts.get k).map ContainerLayout.byteSize
  | _ => t.byteSize? p.wordWidth []

def Env.alignOfElem (p : Env) {P : Type} (t : ElemTy P) : Option Nat :=
  match t with
  | .data k _ => (p.layouts.get k).map ContainerLayout.align
  | _ => t.align? p.wordWidth []

def validElem (p : Env) {P : Type} : ElemTy P → Bool
  | .bits rep _ => p.wordWidth.admitsBits rep
  | .data t ps => (p.layouts.get t).any fun cl => ps.length == cl.poolArity
  | .pack k ps rs => (p.packIndex.get k).any fun pd =>
    ps.length == pd.poolArity && (p.reps.get k).any fun row => decide (row.toList.map Slot.rep = rs)

def discRange (ww : WordWidth) (d : DiscSpec) (i : Nat) : Nat × Nat :=
  match d with
  | .unit => (0,0)
  | .tag off w => (off,w.byteWidth)
  | .nicheZero off => (off,if i == 0 then ww.byteWidth else 0)

def covers (size : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat) → Nat × Nat → Bool
  | 0, pos, [], [], (_,0) => pos == size
  | 0, _, _, _, _ => false
  | n+1, pos, xs, ys, (off,len) =>
    if off == pos && len != 0 then covers size n (pos+len) xs ys (0,0)
    else match xs, ys with
    | (i,j)::rest, _ =>
      if i == pos then j > 0 && covers size n (pos+j) rest ys (off,len)
      else match ys with
        | (k,l)::tail => k == pos && l > 0 && covers size n (pos+l) xs tail (off,len)
        | [] => false
    | [], (k,l)::tail => k == pos && l > 0 && covers size n (pos+l) [] tail (off,len)
    | [], [] => false

def elemHasNonZeroAt (p : Env) : Nat → ElemTy DeclPool → Nat → Bool
  | _, .pack _ _ reps, off =>
    off % p.wordWidth.byteWidth == 0 && match listGet reps (off / p.wordWidth.byteWidth) with
      | some .ptr | some (.word true) => true
      | _ => false
  | 0, _, _ => false
  | fuel + 1, .data tid _, off =>
    (p.layouts.get tid).any fun cl =>
      match cl.disc, cl.arms with
      | .unit, [arm] =>
        arm.fields.any fun f => f.off ≤ off && elemHasNonZeroAt p fuel f.ty (off - f.off)
      | _, _ => false
  | _, _, _ => false

def geometry (p : Env) (cl : ContainerLayout) (a : ArmLayout) (i : Nat) : Bool := Option.isSome do
  let fs ← a.fields.mapM fun f => do
    guard (validElem p f.ty)
    let t := f.ty
    let ps := match t with
      | .data _ ps | .pack _ ps _ => ps
      | _ => []
    guard (ps.all fun | .static => true | .param i => i < cl.poolArity)
    let align ← p.alignOfElem t
    guard (align != 0 && cl.align % align == 0 && f.off % align == 0)
    return (f.off, ← p.sizeOfElem t)
  let d := discRange p.wordWidth cl.disc i
  guard (covers cl.byteSize (fs.length + a.pads.length + (if d.2 == 0 then 0 else 1)) 0 fs a.pads d)
  if let .nicheZero off := cl.disc then
    if i == 1 then
      guard (a.fields.any fun f =>
        f.off ≤ off && elemHasNonZeroAt p p.schema.length f.ty (off - f.off))

def layout (p : Env) (cl : ContainerLayout) : Bool :=
  pow2 cl.align && cl.byteSize != 0 && cl.byteSize % cl.align == 0 &&
  (match cl.disc with
   | .unit => cl.arms.length == 1
   | .tag off w => p.wordWidth.admitsInt w && cl.arms.length > 1 && cl.arms.length ≤ 256 ^ w.byteWidth &&
     off % w.byteWidth == 0 && cl.align % w.byteWidth == 0
   | .nicheZero off => cl.arms.length == 2 && off % p.wordWidth.byteWidth == 0 && cl.align % p.wordWidth.byteWidth == 0) &&
  cl.arms.zipIdx.all fun (a,i) => geometry p cl a i

def edges (cl : ContainerLayout) := cl.arms.flatMap fun a => a.fields.filterMap fun f =>
  match f.ty with
  | .data k _ => some k
  | _ => none

def atomicElem (p : Env) : AtomicTy PoolRef → Option E
  | .scalar w => if p.wordWidth.admitsInt w then some (.bits (.int w)) else none
  | .pair128 t => do
    let cl ← p.layouts.get t
    let e : E := .data t
    guard (p.wordWidth == .w64 && cl.byteSize == 16 && cl.align == 16 && cl.poolArity == 0 && e.isPod p.schema)
    return e
  | .ptr k ps => do
    let pd ← p.packIndex.get k
    guard (pd.isCopy && ps.length == pd.poolArity && ps.length ≤ 1)
    let row ← p.reps.get k
    let [⟨r,some _⟩] := row.toList | none
    guard (decide (r = .ptr) || decide (r = .optPtr))
    return .pack k ps [r]

def closureIndices (sig : FuncSig) (idxs : List Nat) : Bool :=
  unique idxs && idxs.all fun i => (listGet sig.quant.forallNoms.pool i).any fun r =>
    sig.paramCaps.any fun
      | .poolCap (.var x) _ _ => x == r
      | _ => false

def validV (p : Env) (s : NomScope) (v : V) : Bool :=
  v.closedIn s && match v with
  | .bits rep => p.wordWidth.admitsBits rep
  | .mmioPtr w => p.wordWidth.admitsInt w
  | .ptr t .. => validElem p t
  | .len n .. | .idx n .. | .cut n .. | .isOne n .. => n != 0
  | .align _ _ a => pow2 a
  | .fnPtr i => (p.sigIndex.get i).isSome
  | .closure _ i k xs => (p.sigIndex.get i).any fun sig => closureIndices sig (k :: xs.map Prod.snd)
  | .packTag k ps _ o => (p.packIndex.get k).any fun pd =>
    pd.poolArity == ps.length && decide (pd.disc = .tag) &&
      (decide (o = .own) || (!pd.isCopy && !decide (o = .ro .static)))
  | .packSlot k ps _ i _ o => (p.packIndex.get k).any fun pd =>
    pd.poolArity == ps.length && i < pd.slotCount &&
      (decide (o = .own) || (!pd.isCopy && !decide (o = .ro .static)))
  | _ => true

def allowed (p : Env) (t : E) : MemPerm → Bool
  | .uninit => true
  | .read q => decide (q = .share .one) || t.isCopy p.schema p.packs

def validC (p : Env) (s : NomScope) (c : C) : Bool :=
  c.closedIn s && match c with
  | .mem t _ _ _ m => validElem p t && allowed p t m
  | .pad .. => true
  | .tagTok t i _ _ _ off n _ => (p.layouts.get t).any fun cl =>
    i < cl.arms.length && !decide (cl.disc = .unit) && decide (discRange p.wordWidth cl.disc i = (off,n))
  | .poolCap .static q mode => decide (q = .imm) && decide (mode = .ro true)
  | .poolDead .static | .reclaim .static .. => false
  | .reclaim _ t _ _ _ m => validElem p t && allowed p t m
  | .packCap k ps _ => (p.packIndex.get k).any fun pd => !pd.isCopy && ps.length == pd.poolArity
  | .atomic ty .. => (atomicElem p ty).isSome
  | .threadHandle _ fn σ => (p.functions.get fn).any fun f => instantiates s f.quant σ
  | .stackFrame _ _ _ _ n a _ _ => pow2 a && n % a == 0
  | _ => true

def validSig (p : Env) (sig : FuncSig) : Bool := Option.isSome do
  let s ← sig.quant.scope?
  guard (s.noms.all unique && unique s.pos && unique s.shares)
  let r ← extend s sig.quant.existsQuant
  guard (sig.paramVals.all (validV p s) && sig.retVals.all (validV p r))
  guard (sig.paramCaps.all (fun c => c.allowedInSig && validC p s c) &&
    sig.retCaps.all fun c => c.allowedInSig && validC p r c)

-- Closure checking needs membership only. Distinguish well-scoped
-- parameters from unbound ones without enumerating the declared arity.
-- Actual substitution below retains every individual parameter index.
def armRef (arity : Nat) : PackPool → PoolRef
  | .static => .static
  | .param i => .var (if i < arity then 0 else 1)
  | .local i => .var (i+2)

def validArm (p : Env) (pd : PackDecl) (a : PackArm) : Bool := Option.isSome do
  let q := a.existsQuant
  guard (q.handles.isEmpty && a.valTypes.length ≤ pd.slotCount &&
    a.zeroValWits.all ValTy.isZeroSlot && !a.valTypes.any ValTy.isZeroSlot &&
    a.hiddenCaps.all CapTy.packable)
  let s ← extend {} { q with pools := q.pools.map (fun i => i+2) }
  let s := { s with noms := { s.noms with pool := 0 :: s.noms.pool } }
  guard ((a.valTypes ++ a.zeroValWits).all fun v => !v.isDep && validV p s (v.mapPool (armRef pd.poolArity)))
  guard (a.hiddenCaps.all fun c => validC p s (c.mapPool (armRef pd.poolArity)))
  guard (q.cells.all fun c => owned a c none)
  guard (a.valTypes.all fun
    | .packSlot k ps pv _ _ .own | .packTag k ps pv .own =>
      (p.packIndex.get k).any fun sub => sub.isCopy ||
        a.hiddenCaps.any fun c => decide (c = .packCap k ps pv)
    | .packSlot _ _ _ _ _ (.ro _) | .packTag _ _ _ (.ro _) => true
    | _ => true)

def slotHasNiche (packs : Table PackDecl) (nullNiche : Bool) : Nat → ValTy PackPool → Bool
  | _, .ptr .. | _, .closure .. => nullNiche
  | _, .nz => !nullNiche
  | 0, _ => false
  | fuel + 1, .packSlot k _ _ idx false .own =>
    (packs.get k).any fun sub =>
      match sub.disc, sub.arms with
      | .unit, [a] => (listGet a.valTypes idx).any (slotHasNiche packs nullNiche fuel)
      | _, _ => false
  | _, _ => false

def packShape (p : Env) (pd : PackDecl) : Bool :=
  match pd.disc, pd.arms with
  | .unit, [a] => a.valTypes.length == pd.slotCount && (pd.slotCount != 0 || !pd.isCopy)
  | .tag, _::_::_ => decide (pd.arms.length < p.wordWidth.maxAddr)
  | .nicheNull i, [a,b] =>
    a.valTypes.length ≤ i && b.valTypes.length == pd.slotCount &&
      (listGet b.valTypes i).any (slotHasNiche p.packIndex true p.packs.length)
  | .nicheZero i, [a,b] =>
    a.valTypes.length ≤ i && b.valTypes.length == pd.slotCount &&
      (listGet b.valTypes i).any (slotHasNiche p.packIndex false p.packs.length)
  | _, _ => false

end Verify

def Verify.schemaOK (p : Env) : Bool :=
  acyclic (p.schema.map fun (k,cl) => (k, edges cl)) && p.schema.all fun x => layout p x.2

def Verify.packsOK (p : Env) : Bool :=
  (p.packs.all fun (_,pd) => packShape p pd && pd.arms.all (validArm p pd)) &&
  p.packs.checkCoinductiveSendSync p.schema

namespace Verify


def atReloc : StaticReloc → Nat
  | .fnPtr i _ | .staticPtr i .. => i

structure Image where
  bytes : Array UInt8
  reloc : Table StaticReloc

def Image.num (img : Image) (off n : Nat) :=
  decodeBytesNat ((img.bytes.extract off (off+n)).toList)

def toStatic (_ : DeclPool) := PoolRef.static

def bindPos (env : Table Nat) (x : PosExpr) (v : Nat) : Option (Table Nat) := do
  guard (x.delta ≤ v && (env.get x.baseVar).all fun n => n + x.delta == v)
  return env.put x.baseVar (v-x.delta)

def pos (env : Table Nat) (x : PosExpr) := (env.get x.baseVar).map (· + x.delta)

def extent (ww : WordWidth) (img : Image) (off stride : Nat) (a : PackArm) (l h : PosExpr) : Option Nat :=
  if a.zeroValWits.any (fun v => decide (v = .isOne stride l h)) then some stride
  else if l.baseVar == h.baseVar then some (h.delta - l.delta)
  else
    let vs := a.valTypes.zipIdx
    (vs.findSome? fun (v,i) =>
      if decide (v = .len stride l h) then some (img.num (off + ww.byteWidth*i) ww.byteWidth * stride) else none)
    <|> vs.findSome? fun (v,i) =>
      if decide (v = .idx stride l h) then some ((img.num (off + ww.byteWidth*i) ww.byteWidth + 1) * stride) else none

def staticSlot (p : Env) (img : Image) (off : Nat) (a : PackArm)
    (env : Table Nat × Nat) (entry : ValTy PackPool × Nat) : Option (Table Nat × Nat) := do
  let (v,i) := entry
  let j := off + i*p.wordWidth.byteWidth
  match v with
  | .fnPtr sid =>
    let .fnPtr _ fid ← img.reloc.get j | none
    let f ← p.functions.get fid
    guard (decide (f.cc = .fast) && decide (p.sigIndex.get sid = some (signature f)))
    return (env.1,env.2+1)
  | .ptr ty (.pool .static false) l h =>
    let .staticPtr _ id b ← img.reloc.get j | none
    let target ← p.constants.get id
    guard (decide (ty = target.elemTy.mapPool DeclPool.toPackPool))
    let align ← p.alignOfElem ty
    let stride ← p.sizeOfElem ty
    let n ← extent p.wordWidth img off stride a l h
    guard (align != 0 && target.align % align == 0 && b % align == 0 &&
      stride != 0 && b % stride == 0 && n % stride == 0 && n > 0 && b+n ≤ target.bytes.length)
    let e ← bindPos env.1 l b
    return (← bindPos e h (b+n),env.2+1)
  | .bits (.int w) =>
    guard (p.wordWidth.admitsInt w && img.num j p.wordWidth.byteWidth < 2 ^ w.bitWidth)
    return env
  | .nz => guard (img.num j p.wordWidth.byteWidth != 0); return env
  | .len .. | .idx .. | .cut .. => return env
  | _ => none

def validStaticRange (ww : WordWidth) (e : Table Nat) (v : ValTy PackPool) (n : Nat) : Bool := Option.isSome do
  match v with
  | .eqPos l h => guard ((← pos e l) == (← pos e h))
  | .ltPos l h => guard ((← pos e l) < (← pos e h))
  | .isOne s l h =>
    let x ← pos e l
    let y ← pos e h
    guard (x+s == y && y < ww.maxAddr)
  | .len s l h =>
    let x ← pos e l
    let y ← pos e h
    guard (x+n*s == y && y < ww.maxAddr)
  | .idx s l h =>
    let x ← pos e l
    let y ← pos e h
    guard (x+n*s < y && y < ww.maxAddr && (y-x) % s == 0)
  | .cut s l h =>
    let x ← pos e l
    let y ← pos e h
    guard (x+n*s ≤ y && y < ww.maxAddr && (y-x) % s == 0)
  | .bits (.int _) | .nz | .fnPtr _ | .ptr .. => pure ()
  | _ => none

-- The arm payload is a prefix. Every unused slot, including the
-- discriminant of arm zero, is physically present and zero-filled.
def staticPack (p : Env) (img : Image) (off k : Nat) : Option Nat := do
  let pd ← p.packIndex.get k
  guard pd.isCopy
  let i := match pd.disc with
    | .nicheNull j | .nicheZero j =>
      if (img.reloc.get (off+j*p.wordWidth.byteWidth)).isSome || img.num (off+j*p.wordWidth.byteWidth) p.wordWidth.byteWidth != 0 then 1 else 0
    | _ => 0
  let a ← listGet pd.arms i
  guard ({ a.existsQuant with pos := [] }.isEmpty && a.hiddenCaps.isEmpty)
  let entries := a.valTypes.zipIdx
  let (e,count) ← entries.foldlM (staticSlot p img off a) (.nil,0)
  guard (a.existsQuant.pos.all (fun v => (e.get v).isSome))
  guard (a.zeroValWits.all (fun v => validStaticRange p.wordWidth e v 0))
  guard (entries.all fun (v,j) => validStaticRange p.wordWidth e v (img.num (off+j*p.wordWidth.byteWidth) p.wordWidth.byteWidth))
  let used := a.valTypes.length
  guard ((List.range (pd.slotCount-used)).all fun j => img.num (off+(used+j)*p.wordWidth.byteWidth) p.wordWidth.byteWidth == 0)
  return count

-- Count the relocations actually consumed by typed slots. Geometry has
-- already established disjointness. Any stray relocation fails the total.
def staticElement (p : Env) (img : Image) : Nat → Nat → ElemTy DeclPool → Option Nat
  | _, _, .bits .. => some 0
  | _, off, .pack k .. => staticPack p img off k
  | 0, _, .data .. => none
  | n+1, off, .data t ps => do
    let cl ← p.layouts.get t
    let i := match cl.disc with
      | .unit => 0
      | .tag j w => img.num (off+j) w.byteWidth
      | .nicheZero j => if img.num (off+j) p.wordWidth.byteWidth != 0 || (img.reloc.get (off+j)).isSome then 1 else 0
    let a ← listGet cl.arms i
    a.fields.foldlM (fun acc f => do
      let ty := f.ty.mapPool fun r => (r.inst .static ps).getD .static
      return acc + (← staticElement p img n (off+f.off) ty)) 0

def staticArray (p : Env) (img : Image) (ty : ElemTy DeclPool) (stride : Nat)
    (fuel : Nat) (off count : Nat) : Option Nat := do
  match fuel with
  | 0 => return count
  | n+1 =>
    let used ← staticElement p img p.schema.length off ty
    staticArray p img ty stride n (off+stride) (count+used)

end Verify

def Verify.staticOK (p : Env) (s : StaticDecl) : Bool := Option.isSome do
  guard (validElem p s.elemTy && pow2 s.align && s.elemTy.isCopy p.schema p.packs)
  match s.elemTy with
  | .data _ ps | .pack _ ps _ => guard (ps.all fun r => decide (r = .static))
  | _ => pure ()
  let a ← p.alignOfElem s.elemTy
  let n ← p.sizeOfElem s.elemTy
  let size := s.bytes.length
  guard (a > 0 && s.align % a == 0 && n > 0 && size % n == 0)
  guard (s.relocs.all fun r => atReloc r % p.wordWidth.byteWidth == 0 && atReloc r + p.wordWidth.byteWidth ≤ size)
  let rs ← Table.make (s.relocs.map fun r => (atReloc r,r))
  let count ← staticArray p ⟨s.bytes.toArray,rs⟩ s.elemTy n (size/n) 0 0
  guard (count == s.relocs.length)

namespace Verify


/-! Dense environments. The array sizes are the next value and capability
    numbers. Checkpoints retain only lexical metadata. Undo restores visibility
    without recycling a single SSA number or copying either array. -/
structure Ports where
  vs : List V
  cs : List C
  ex : NomQuant
  taintedCells : List Nat := []
  taintedPos : List Nat := []

structure Scope where
  names : NomScope := {}
  stackPos : List Nat := []
  nonempty : List (PosExpr × PosExpr) := []
  joins : Table Ports := .nil
  loop : Option Ports := none
  live : Nat := 0
  top : Option CapVar := none
  floor : Nat := 0

inductive Edit where
  | val (r : Nat)
  | cap (c : Nat) (old : Option C)

structure Ctx extends Scope where
  vs : Array (Option V) := #[]
  cs : Array (Option C) := #[]
  nextPack : Nat := 0
  undo : List Edit := []
  calls : List Nat := []

namespace Ctx

def val (x : Ctx) (r : Nat) := x.vs.getD r none
def cap (x : Ctx) (c : Nat) := if c < x.floor then none else x.cs.getD c none
def has (x : Ctx) (c : Nat) (t : C) := decide (x.cap c = some t)
def isV (x : Ctx) (r : Nat) (t : V) := decide (x.val r = some t)

def unwind (x : Ctx) (s : Scope) (prev : List Edit) : Ctx :=
  let (vs,cs) := x.undo.foldl (fun (vs,cs) edit => match edit with
    | .val i => (vs.setIfInBounds i none,cs)
    | .cap i v => (vs,cs.setIfInBounds i v)) (x.vs,x.cs)
  { x with toScope := s, vs, cs, undo := prev }

def bindV (x : Ctx) (i : Nat) (v : V) : Option Ctx := do
  guard (i == x.vs.size)
  let nonempty := match v with
    | .isOne _ l h | .idx _ l h | .ltPos l h => (l,h)::x.nonempty
    | _ => x.nonempty
  return { x with vs := x.vs.push (some v), undo := .val i :: x.undo, nonempty }

def bindC (x : Ctx) (i : Nat) (c : C) : Option Ctx := do
  guard (i == x.cs.size)
  let top ← match c with
    | .stackTop .. => guard x.top.isNone; some (some i)
    | _ => some x.top
  return { x with
    cs := x.cs.push (some c), undo := .cap i none :: x.undo, live := x.live+1, top }

def take (x : Ctx) (i : Nat) : Option (C × Ctx) := do
  let c ← x.cap i
  return (c,{ x with
    cs := x.cs.setIfInBounds i none, undo := .cap i (some c) :: x.undo, live := x.live-1
    top := if decide (x.top = some i) then none else x.top })

def useC (x : Ctx) (i : Nat) (c : C) : Option Ctx := do
  let (t,y) ← x.take i
  guard (decide (c = t))
  return y

def bindVs (x : Ctx) (ids : List Nat) (ts : List V) : Option Ctx := do
  guard (ids.length == ts.length)
  (ids.zip ts).foldlM (fun y (i,v) => y.bindV i v) x

def bindCs (x : Ctx) (ids : List Nat) (ts : List C) : Option Ctx := do
  guard (ids.length == ts.length)
  (ids.zip ts).foldlM (fun y (i,c) => y.bindC i c) x

def args (x : Ctx) (ids : List Nat) (ts : List V) :=
  ids.length == ts.length && (ids.zip ts).all fun (i,t) => x.isV i t

def consume (x : Ctx) (ids : List Nat) (ts : List C) : Option Ctx := do
  guard (ids.length == ts.length)
  (ids.zip ts).foldlM (fun y (i,c) => y.useC i c) x

def fresh (x : Ctx) (q : NomQuant) : Option Ctx := do
  guard (decide (q.packs = List.range' x.nextPack q.packs.length))
  let s ← extend x.names q
  return { x with names := s, nextPack := x.nextPack + q.packs.length }

def pool (x : Ctx) (c : Nat) (r : PoolRef) : Bool :=
  match x.cap c with
  | some (.poolCap t _ _) => decide (r = t)
  | _ => false

def poolRo (x : Ctx) (c : Nat) (r : PoolRef) : Bool :=
  match x.cap c with
  | some (.poolCap t _ (.ro _)) => decide (r = t)
  | _ => false

def feat (x : Ctx) (i : Option Nat) (f : Option IsaFeat) : Bool :=
  match i, f with
  | none, none => true
  | some k, some a => x.has k (.feat a)
  | _, _ => false

def external (x : Ctx) (σ : CallSubst) : Bool :=
  !(σ.cells.any fun (_,c) => x.names.stackCells.contains c) &&
  !(σ.pos.any fun (_,e) => x.stackPos.contains e.baseVar)

def finish (x : Ctx) : Bool :=
  x.live == 1 && x.top.any fun i => x.has i (.stackTop 0 0)

end Ctx

def feature : BitsRep → Option IsaFeat
  | .vec ⟨.v256,_⟩ => some .avx2
  | .vec ⟨.v512,_⟩ => some .avx512
  | _ => none

/-- Width evidence comes first. Portable 128-bit operations need no token.
Polynomial multiplication additionally requires the corresponding ISA extension. -/
def simdFeatures (op : SimdOp) : List IsaFeat :=
  match op with
  | .clmul .v128 _ => [.pclmul]
  | .clmul .v256 _ => [.avx2, .vpclmul]
  | .clmul .v512 _ => [.avx512, .vpclmul]
  | _ => (feature (.vec op.inputShape)).toList

def checkFeatures (cap : Nat → Option C) : List CapVar → List IsaFeat → Bool
  | [], [] => true
  | c::cs, f::fs => decide (cap c = some (.feat f)) && checkFeatures cap cs fs
  | _, _ => false

def simd (p : Env) (x : Ctx) (args : List Nat) (op : SimdOp) (f : List Nat) : Option V := do
  let sh := op.inputShape
  let vec : V := .bits (.vec sh)
  let lane : V := .bits (.int sh.lane)
  guard (checkFeatures x.cap f (simdFeatures op))
  match op with
  | .bin .. | .permute .. | .clmul .. => guard (x.args args [vec,vec]); return vec
  | .alignr w i => guard ((0 < i && i < w.byteSize) && x.args args [vec,vec]); return vec
  | .select .. => guard (x.args args [vec,vec,vec]); return vec
  | .bitcast src dst =>
    guard (decide (src.width = dst.width) && x.args args [vec])
    return .bits (.vec dst)
  | .bitmask .. => guard (x.args args [vec]); return p.word
  | .widen w l .. =>
    guard (l != .u64 && x.args args [vec])
    return .bits (.vec ⟨w,l.nextWidth⟩)
  | .narrow w l .. =>
    guard (l != .u8 && x.args args [vec,vec])
    return .bits (.vec ⟨w,l.prevWidth⟩)
  | .dot4 w _ => guard (x.args args [vec,vec]); return .bits (.vec ⟨w,.u32⟩)
  | .shift .. => guard (x.args args [vec,p.word]); return vec
  | .splat .. => guard (x.args args [lane]); return vec
  | .extract _ i => guard (i < sh.laneCount && x.args args [vec]); return lane
  | .insert _ i => guard (i < sh.laneCount && x.args args [vec,lane]); return vec
  | .hsum .. => guard (x.args args [vec]); return lane

def pureType (p : Env) (x : Ctx) (op : PureOp) (args : List Nat) : Option V := do
  match op with
  | .const w _ => guard (args.isEmpty && p.wordWidth.admitsBits (.int w)); return .bits (.int w)
  | .simd a f => do guard (p.wordWidth.admitsBits (.vec a.inputShape)); simd p x args a f
  | .divNz .. => guard (x.args args [p.word,.nz]); return p.word
  | _ =>
    let vs ← args.mapM x.val
    match op, vs with
    | .toWord, [.bits (.int w)] => guard (p.wordWidth.admitsBits (.int w)); return p.word
    | .toWord, [.nz] | .toWord, [.len ..]
    | .toWord, [.idx ..] | .toWord, [.cut ..] => return p.word
    | .unop u, [.bits (.int w)] =>
      match u with
      | .trunc k => guard (k.byteWidth ≤ w.byteWidth)
      | .sext k | .bnot k | .clz k | .ctz k | .bswap k | .popcnt k => guard (decide (k = w))
      return .bits (.int (u.resultWidth p.wordWidth))
    | .alu _, [.bits (.int w), .bits (.int k)] =>
      guard (decide (w = k))
      return .bits (.int w)
    | .select w, [.bits (.int _), .bits (.int a), .bits (.int b)] =>
      guard (decide (a = w ∧ b = w))
      return .bits (.int w)
    | .ptrAddr, [.ptr ..] | .ptrEq, [.ptr .., .ptr ..] => return p.word
    | _, _ => none


def replacePos (a b e : PosExpr) :=
  if a.baseVar == e.baseVar && a.delta ≤ e.delta then b.shift (e.delta-a.delta) else e

def castV (a b : PosExpr) : V → Option V
  | .ptr t o l h => some (.ptr t o (replacePos a b l) (replacePos a b h))
  | .len n l h => some (.len n (replacePos a b l) (replacePos a b h))
  | .idx n l h => some (.idx n (replacePos a b l) (replacePos a b h))
  | .cut n l h => some (.cut n (replacePos a b l) (replacePos a b h))
  | .isOne n l h => some (.isOne n (replacePos a b l) (replacePos a b h))
  | .eqPos l h => some (.eqPos (replacePos a b l) (replacePos a b h))
  | .ltPos l h => some (.ltPos (replacePos a b l) (replacePos a b h))
  | .align c e n => some (.align c (replacePos a b e) n)
  | _ => none

def rerange (l h : PosExpr) : C → Option C
  | .mem t c _ _ m => some (.mem t c l h m)
  | .base c .. => some (.base c l h)
  | .reclaim r t c _ _ m => some (.reclaim r t c l h m)
  | .pad c _ _ m => some (.pad c l h m)
  | .tagTok t i c _ _ o n m => some (.tagTok t i c l h o n m)
  | .atomic t c _ _ q => some (.atomic t c l h q)
  | .stackFrame c _ _ d n a s z => some (.stackFrame c l h d n a s z)
  | _ => none

def endpoints : C → Option (PosExpr × PosExpr)
  | .mem _ _ l h _ | .base _ l h | .reclaim _ _ _ l h _ | .pad _ l h _
  | .tagTok _ _ _ l h .. | .atomic _ _ l h _ | .stackFrame _ l h .. => some (l,h)
  | _ => none

def share : C → Option ShareExpr
  | .mem _ _ _ _ (.read (.share q))
  | .pad _ _ _ (.read (.share q)) | .tagTok _ _ _ _ _ _ _ (.read (.share q))
  | .poolCap _ (.share q) _ | .opaque _ _ q _ | .atomic _ _ _ _ q => some q
  | _ => none

def reshare (q : ShareExpr) : C → Option C
  | .mem t c l h (.read (.share _)) => some (.mem t c l h (.read (.share q)))
  | .pad c l h (.read (.share _)) => some (.pad c l h (.read (.share q)))
  | .tagTok t i c l h o n (.read (.share _)) => some (.tagTok t i c l h o n (.read (.share q)))
  | .poolCap r (.share _) mode => some (.poolCap r (.share q) mode)
  | .opaque i j _ s => some (.opaque i j q s)
  | .atomic t c l h _ => some (.atomic t c l h q)
  | _ => none

def partition (x : Ctx) (s : Nat) (l h : PosExpr) (i j : Nat) : Option PosExpr := do
  let .len n a b ← x.val i | none
  guard (n == s && decide (a = l) && x.isV j (.len s b h))
  return b

def horizontal (p : Env) (ticket : Bool) : C → Option Nat
  | .reclaim _ t .. => if ticket then p.sizeOfElem t else none
  | .mem t .. => if ticket then none else p.sizeOfElem t
  | _ => none

def divide (p : Env) (x : Ctx) (ticket : Bool) (i a b u v : Nat) : Option Ctx := do
  let (t,y) ← x.take i
  let s ← horizontal p ticket t
  let (l,h) ← endpoints t
  let m ← partition y s l h u v
  let y ← y.bindC a (← rerange l m t)
  y.bindC b (← rerange m h t)

def appendMem (p : Env) (x : Ctx) (ticket : Bool) (i j k : Nat) : Option Ctx := do
  let (t,x) ← x.take i
  let (u,x) ← x.take j
  let _ ← horizontal p ticket t
  let (l,m) ← endpoints t
  let (_,h) ← endpoints u
  guard (decide (rerange m h t = some u))
  x.bindC k (← rerange l h t)

def fieldType (ps : List PoolRef) (f : FieldLayout) : E :=
  f.ty.mapPool fun r => (r.inst .static ps).getD .static

def pieces (p : Env) (x : Ctx) (t : Nat) (ps : List PoolRef) (c one : Nat)
    (m : MemPerm) (i : Option Nat) (fs ds : List Nat) : Option (List C) := do
  let cl ← p.layouts.get t
  let ty : E := .data t ps
  guard (validElem p ty && ty.closedIn x.names && x.names.memNom .cell c &&
    allowed p ty m && decide (i.isNone = decide (cl.disc = .unit)))
  let .isOne n l h ← x.val one | none
  guard (n == cl.byteSize)
  let a ← listGet cl.arms (i.getD 0)
  guard (fs.length == a.fields.length && ds.length == a.pads.length)
  let fields ← a.fields.mapM fun f => do
    let e := fieldType ps f
    let size ← p.sizeOfElem e
    return CapTy.mem e c (l.shift f.off) (l.shift (f.off+size)) m
  let pads := a.pads.map fun (j,k) => CapTy.pad (P := PoolRef) c (l.shift j) (l.shift (j+k)) m
  let tags := i.toList.map fun j =>
    let (o,z) := discRange p.wordWidth cl.disc j
    CapTy.tagTok (P := PoolRef) t j c l h o z m
  return tags ++ fields ++ pads

def splitFields (p : Env) (x : Ctx) (src one : Nat) (fs ds : List Nat)
    (tag : Option (Nat × Nat × Nat)) : Option Ctx := do
  let (.mem (.data t ps) c l h m,x) ← x.take src | none
  guard (tag.all (fun z => z.1 == t && decide (m = .uninit)))
  let cl ← p.layouts.get t
  guard (x.isV one (.isOne cl.byteSize l h))
  let ts ← pieces p x t ps c one m (tag.map (·.2.1)) fs ds
  x.bindCs (tag.toList.map (·.2.2) ++ fs ++ ds) ts

def joinFields (p : Env) (x : Ctx) (t c : Nat) (m : MemPerm) (fs ds : List Nat)
    (one dst : Nat) (ps : List PoolRef) (tag : Option (Nat × Nat)) : Option Ctx := do
  let .isOne _ l h ← x.val one | none
  let cl ← p.layouts.get t
  let a ← listGet cl.arms ((tag.map Prod.fst).getD 0)
  guard (tag.isSome || cl.align == 1 ||
    a.fields.any fun f => p.alignOfElem (fieldType ps f) == some cl.align)
  let ts ← pieces p x t ps c one m (tag.map Prod.fst) fs ds
  let y ← x.consume (tag.toList.map Prod.snd ++ fs ++ ds) ts
  y.bindC dst (.mem (.data t ps) c l h m)

def targets (p : Env) : E → Option (List PoolRef)
  | .pack k ps _ => do
    let rs ← p.reps.get k
    let is := rs.toList.filterMap fun r => match r.target with
      | some (.param i) => some i
      | _ => none
    is.mapM (listGet ps)
  | _ => some []

def authorities (p : Env) (x : Ctx) (ty : E) (is : List Nat) : Bool := Option.isSome do
  let rs ← targets p ty
  guard (rs.length == is.length && (is.zip rs).all fun (i,r) => x.pool i r)

def phase (p : Env) (x : Ctx) (promote : Bool) (ptr one i : Nat) (target : Option Nat)
    (j : Nat) : Option Ctx := do
  let .ptr ty (.cell c) l h ← x.val ptr | none
  let atTy ← match ty with
    | .bits (.int w) false => some (AtomicTy.scalar w)
    | .data t [] => some (.pair128 t)
    | .pack k ps _ => some (.ptr k ps)
    | _ => none
  guard (decide (atomicElem p atTy = some ty) && authorities p x ty target.toList)
  guard (x.isV one (.isOne (← p.sizeOfElem ty) l h))
  let a : C := .atomic atTy c l h .one
  let b : C := .mem ty c l h full
  let x ← x.useC i (if promote then b else a)
  x.bindC j (if promote then a else b)

def castMem (p : Env) (x : Ctx) (t : E) (dst ptr i j : Nat) (proofs : Option (Nat × Nat)) :
    Option Ctx := do
  let .ptr src (.cell c) l h ← x.val ptr | none
  let (.mem u d a b m,x) ← x.take i | none
  guard (decide (src = u ∧ c = d ∧ a = l ∧ b = h) && validElem p t && t.closedIn x.names)
  match m with
  | .uninit => pure ()
  | .read _ => guard (src.isPod p.schema && t.isPod p.schema)
  if let some (ar,lr) := proofs then
    guard (decide (src = byte) && x.isV ar (.align c l (← p.alignOfElem t)) &&
      x.isV lr (.len (← p.sizeOfElem t) l h))
  let x ← x.bindV dst (.ptr t (.cell c) l h)
  x.bindC j (.mem t c l h m)

def castPair (x : Ctx) (r : Nat) (sym : Bool) : Option (PosExpr × PosExpr) := do
  let .eqPos a b ← x.val r | none
  return if sym then (b,a) else (a,b)

def ghost (p : Env) (x : Ctx) : GhostOp → Option Ctx
  | .castPosVal d e i sym => do
    let (a,b) ← castPair x e sym
    x.bindV d (← castV a b (← x.val i))
  | .castPosCap e sym i j => do
    let (a,b) ← castPair x e sym
    let (t,y) ← x.take i
    let (l,h) ← endpoints t
    y.bindC j (← rerange (replacePos a b l) (replacePos a b h) t)
  | .alignWeaken d i a => do
    let .align c l b ← x.val i | none
    guard (pow2 a && b % a == 0)
    x.bindV d (.align c l a)
  | .alignStep d i j => do
    let .align c l a ← x.val i | none
    let .len s b h ← x.val j | none
    guard (decide (l = b) && s % a == 0)
    x.bindV d (.align c h a)
  | .memSplit i a b u v => divide p x false i a b u v
  | .joinMem i j k => appendMem p x false i j k
  | .splitCap i j k a b => do
    let (t,y) ← x.take i
    let q ← share t
    guard (decide (a.add? b = some q))
    let l ← reshare a t
    let r ← reshare b t
    guard (validC p y.names l && validC p y.names r)
    y.bindCs [j,k] [l,r]
  | .joinCap i j k => do
    let (t,y) ← x.take i
    let (u,y) ← y.take j
    let a ← share t
    let b ← share u
    guard (decide (reshare a u = some t))
    y.bindC k (← reshare (← a.add? b) t)
  | .dupImm i j k => do
    let (t,y) ← x.take i
    guard t.isImm
    y.bindCs [j,k] [t,t]
  | .dropImm i => do
    let (t,y) ← x.take i
    guard t.isImm
    return y
  | .splitFields i o fs ds => splitFields p x i o fs ds none
  | .joinFields t c m fs ds o d ps => joinFields p x t c m fs ds o d ps none
  | .splitUninitVariant t k i o tag fs ds => splitFields p x i o fs ds (some (t,k,tag))
  | .joinVariant t k c m tag fs ds o d ps => joinFields p x t c m fs ds o d ps (some (k,tag))
  | .dropTag i j => do
    let (.tagTok t k c l h o n m,y) ← x.take i | none
    guard (decide (m = full))
    y.bindC j (.tagTok t k c l h o n .uninit)
  | .padUninit i j => do
    let (.pad c l h m,y) ← x.take i | none
    guard (decide (m = full) || decide (m = .uninit))
    y.bindC j (.mem byte c l h .uninit)
  | .uninitPad i j m => do
    let (.mem t c l h .uninit,y) ← x.take i | none
    guard (decide (t = byte) && (decide (m = full) || decide (m = .uninit)))
    y.bindC j (.pad c l h m)
  | .dropMem i j => do
    let (.mem t c l h m,y) ← x.take i | none
    guard (decide (m = full) && t.isCopy p.schema p.packs)
    y.bindC j (.mem t c l h .uninit)
  | .emptyMem b i j => do
    let (.mem t c l h m,y) ← x.take i | none
    guard (decide (l = h ∧ m = if b then .uninit else full))
    y.bindC j (.mem t c l h (if b then full else .uninit))
  | .castMem t d r a n i j => castMem p x t d r i j (some (a,n))
  | .uncastMem d r (some (i,j)) => castMem p x byte d r i j none
  | .uncastMem d r none => do
    let .ptr src (.pool pool dep) l h ← x.val r | none
    guard (src.isPod p.schema)
    x.bindV d (.ptr byte (.pool pool dep) l h)
  | .brandNew r i => do
    guard (x.names.freshNom .brand r)
    Ctx.bindC { x with names := x.names.addNom .brand r } i (.brand r)
  | .dropBrand i => do
    let (.brand _,y) ← x.take i | none
    return y
  | .poolNew r i mode => do
    let y ← x.fresh { pools := [r] }
    y.bindC i (.poolCap (.var r) (.share .one) mode)
  | .staticCap i => x.bindC i (.poolCap .static .imm (.ro true))
  | .deposit dst pc ptr i j => do
    let .poolCap r (.share _) mode ← x.cap pc | none
    let (.mem t c l h m,y) ← x.take i | none
    guard (y.isV ptr (.ptr t (.cell c) l h))
    match mode with
    | .rw =>
      guard (decide (m = full) && t.isCopy p.schema p.packs &&
        t.isSend p.schema p.packs && t.isSync p.schema p.packs)
      let y ← y.bindV dst (.ptr t (.pool r) l h)
      y.bindC j (.reclaim r byte c l h .uninit)
    | .ro sync =>
      let .read _ := m | none
      guard (!sync || t.isSync p.schema p.packs)
      let y ← y.bindV dst (.ptr t (.pool r) l h)
      y.bindC j (.reclaim r t c l h m)
  | .reclaimUninit pc i j => do
    let .poolCap r (.share _) .rw ← x.cap pc | none
    let (.mem t c l h .uninit,y) ← x.take i | none
    guard (decide (t = byte))
    y.bindC j (.reclaim r byte c l h .uninit)
  | .joinReclaim i j k => appendMem p x true i j k
  | .reclaimSplit i a b u v => divide p x true i a b u v
  | .poolDestroy i j => do
    let (.poolCap r (.share q) _,y) ← x.take i | none
    guard (decide (q = .one))
    y.bindC j (.poolDead r)
  | .redeem d i j => do
    let (.reclaim r t c l h m,y) ← x.take i | none
    guard (y.has d (.poolDead r))
    y.bindC j (.mem t c l h m)
  | .promoteAtomic v o i r j => phase p x true v o i r j
  | .demoteAtomic v o i r j => phase p x false v o i r j


def depVal (dep : Bool) : V → Option V
  | .ptr t (.pool r d) l h => some (.ptr t (.pool r (d || dep)) l h)
  | .packSlot k ps v i d o => some (.packSlot k ps v i (d || dep) o)
  | .closure r sid idx xs => if dep then none else some (.closure r sid idx xs)
  | .packTag k ps v o => if dep then none else some (.packTag k ps v o)
  | v => some v

def elemMapPoolM {P Q : Type} (f : P → Option Q) : ElemTy P → Option (ElemTy Q)
  | .bits r a => some (.bits r a)
  | .data tid ps => do return .data tid (← ps.mapM f)
  | .pack pid ps rs => do return .pack pid (← ps.mapM f) rs

def armTypes (ps : List PoolRef) (a : PackArm) (w : ExistsWits) (ds : List Bool) :
    Option (List V × List V × List C) := do
  let σ := w.toCallSubst
  let pool := fun r => (PackPool.inst ps w.pools r).getD .static
  let σ := { σ with pools := [] }
  let vs ← a.valTypes.zipIdx.mapM fun (v,i) =>
    depVal ((listGet ds i).getD false) (σ.substVal (v.mapPool pool))
  let zs := a.zeroValWits.map fun v => σ.substVal (v.mapPool pool)
  let cs ← a.hiddenCaps.mapM fun c => σ.substCap (c.mapPool pool)
  return (vs,zs,cs)

def roArmTypes (p : Env) (pool : PoolRef) (ps : List PoolRef) (a : PackArm) (q : NomQuant)
    (ds : List Bool) : Option (List V × List V × List C) := do
  guard (pool != .static && q.cells.isEmpty && q.pools.isEmpty && q.handles.isEmpty &&
    q.packs.length == a.existsQuant.packs.length && q.pos.length == a.existsQuant.pos.length)
  let σ : CallSubst := {
    packs := a.existsQuant.packs.zip q.packs
    pos := a.existsQuant.pos.zip (q.pos.map PosExpr.var)
  }
  let exactP : PackPool → Option PoolRef
    | .static => some .static
    | .param i => listGet ps i
    | .local _ => none
  let mapP : PackPool → Option PoolRef
    | .static => some .static
    | .param i => listGet ps i
    | .local u =>
      if a.existsQuant.pools.contains u &&
         a.hiddenCaps.any (fun | .poolCap (.local v) _ _ => v == u | _ => false)
      then some pool else none
  let findInitHi (ty : ElemTy PackPool) (c : CellVar) (l h : PosExpr) : Option PosExpr :=
    if a.hiddenCaps.any (fun
        | .mem u d a0 b0 (.read _) => decide (u = ty ∧ d = c ∧ a0 = l ∧ b0 = h)
        | _ => false)
    then some h
    else a.hiddenCaps.findSome? fun
      | .mem u d a0 b0 (.read _) =>
        if decide (u = ty ∧ d = c ∧ a0 = l) &&
           a.valTypes.any (fun | .len _ x y => decide (x = l ∧ y = b0) | _ => false)
        then some b0 else none
      | _ => none
  let vs ← a.valTypes.zipIdx.mapM fun (v,i) => do
    let dep := (listGet ds i).getD false
    match v with
    | .bits r => return .bits r
    | .nz => return .nz
    | .fnPtr sid => return .fnPtr sid
    | .mmioPtr w => return .mmioPtr w
    | .closure u sid idx extras => do
      guard (!dep)
      let u' ← exactP u
      let ex' ← extras.mapM fun (q0, j) => do return (← exactP q0, j)
      return .closure u' sid idx ex'
    | .ptr ty (.cell c) l h => do
      guard (a.existsQuant.cells.contains c)
      let hi ← findInitHi ty c l h
      let ty' ← elemMapPoolM exactP ty
      return .ptr ty' (.pool pool dep) (l.substPos σ.pos) (hi.substPos σ.pos)
    | .ptr ty (.pool u d) l h => do
      let ty' ← elemMapPoolM exactP ty
      let u' ← mapP u
      return .ptr ty' (.pool u' (d || dep)) (l.substPos σ.pos) (h.substPos σ.pos)
    | .len s l h => return .len s (l.substPos σ.pos) (h.substPos σ.pos)
    | .idx s l h => return .idx s (l.substPos σ.pos) (h.substPos σ.pos)
    | .cut s l h => return .cut s (l.substPos σ.pos) (h.substPos σ.pos)
    | .packTag k ps' pv o => do
      guard (!dep)
      let pd' ← p.packIndex.get k
      let ps'' ← ps'.mapM exactP
      let o' ← match o with
        | .ro u => do let u' ← mapP u; guard (u' != .static); some (.ro u')
        | .own =>
          if pd'.isCopy then some PackOwner.own
          else if a.existsQuant.packs.contains pv &&
              a.hiddenCaps.any (fun
                | .packCap k0 ps0 pv0 => decide (k0 = k ∧ ps0 = ps' ∧ pv0 = pv)
                | _ => false)
          then some (PackOwner.ro pool) else none
      return .packTag k ps'' (σ.substPack pv) o'
    | .packSlot k ps' pv idx d o => do
      let pd' ← p.packIndex.get k
      let ps'' ← ps'.mapM exactP
      let o' ← match o with
        | .ro u => do let u' ← mapP u; guard (u' != .static); some (.ro u')
        | .own =>
          if pd'.isCopy then some PackOwner.own
          else if a.existsQuant.packs.contains pv &&
              a.hiddenCaps.any (fun
                | .packCap k0 ps0 pv0 => decide (k0 = k ∧ ps0 = ps' ∧ pv0 = pv)
                | _ => false)
          then some (PackOwner.ro pool) else none
      return .packSlot k ps'' (σ.substPack pv) idx (d || dep) o'
    | _ => none
  let zs ← a.zeroValWits.foldrM (fun v acc => match v with
    | .align c _ _ => if a.existsQuant.cells.contains c then some acc else none
    | .isOne s l h => some (.isOne s (l.substPos σ.pos) (h.substPos σ.pos) :: acc)
    | .eqPos l h => some (.eqPos (l.substPos σ.pos) (h.substPos σ.pos) :: acc)
    | .ltPos l h => some (.ltPos (l.substPos σ.pos) (h.substPos σ.pos) :: acc)
    | _ => none) []
  return (vs,zs,[])

def packOut (x : Ctx) (pd : PackDecl) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (tag : Option Nat) (slots : List Nat) (tok : Option Nat) (dep : Bool)
    (owner : PackOwner PoolRef := .own) : Option Ctx := do
  let needTok := decide (owner = .own) && !pd.isCopy
  guard (slots.length == pd.slotCount && tok.isSome == needTok &&
    tag.isSome == decide (pd.disc = .tag))
  let x ← x.fresh { packs := [pv] }
  let x ← tag.toList.foldlM (fun y d => y.bindV d (.packTag k ps pv owner)) x
  let x ← slots.zipIdx.foldlM (fun y (d,i) => y.bindV d (.packSlot k ps pv i dep owner)) x
  tok.toList.foldlM (fun y c => y.bindC c (.packCap k ps pv)) x

def packIn (x : Ctx) (pd : PackDecl) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (tag : Option Nat) (slots : List Nat) (tok : Option Nat) :
    Option (List Bool × PackOwner PoolRef × Ctx) := do
  guard (slots.length == pd.slotCount && tag.isSome == decide (pd.disc = .tag) &&
    ps.length == pd.poolArity && ps.all x.names.closedPoolRef && x.names.memNom .pack pv)
  let owner ← match tag, slots with
    | some r, _ => match x.val r with
      | some (.packTag _ _ _ o) => some o
      | _ => none
    | none, r :: _ => match x.val r with
      | some (.packSlot _ _ _ _ _ o) => some o
      | _ => none
    | none, [] => match tok with
      | some c => match x.cap c with
        | some (.packCap ..) => some .own
        | _ => none
      | none => none
  guard (tag.all (fun r => x.isV r (.packTag k ps pv owner)))
  let ds ← slots.zipIdx.mapM fun (r,i) => do
    let v ← x.val r
    guard (decide (v = .packSlot k ps pv i v.isDep owner))
    return v.isDep
  let y ← match owner with
    | .own =>
      guard (tok.isNone == pd.isCopy)
      tok.toList.foldlM (fun z c => z.useC c (.packCap k ps pv)) x
    | .ro r =>
      guard (!pd.isCopy)
      let some c := tok | none
      guard (x.poolRo c r)
      pure x
  return (ds,owner,y)

def dataOut (p : Env) (x : Ctx) (t : E) (ds : List Nat) (pk : Option (Nat × Option Nat))
    (dep : Bool) (owner : PackOwner PoolRef := .own) : Option Ctx := do
  match t, pk with
  | .bits r _, none => x.bindVs ds [.bits r]
  | .pack k ps _, some (pv,c) => packOut x (← p.packIndex.get k) k ps pv none ds c dep owner
  | _, _ => none

def dataIn (p : Env) (x : Ctx) (t : E) (vs : List Nat) (tok : Option Nat) : Option Ctx := do
  match t with
  | .bits r _ => guard (tok.isNone && x.args vs [.bits r]); return x
  | .pack k ps _ =>
    let i::_ := vs | none
    let .packSlot _ _ pv .. ← x.val i | none
    let (ds,owner,y) ← packIn x (← p.packIndex.get k) k ps pv none vs tok
    guard (decide (owner = .own) && !ds.any id)
    return y
  | _ => none

structure Address where
  ty : E
  owner : Owner PoolRef
  lo : PosExpr
  hi : PosExpr

def address (p : Env) (x : Ctx) (ptr one : Nat) : Option Address := do
  let .ptr t o l h ← x.val ptr | none
  guard (x.isV one (.isOne (← p.sizeOfElem t) l h))
  return ⟨t,o,l,h⟩

def access (p : Env) (x : Ctx) (ptr one cap : Nat) (ts : List Nat)
    (f out : Option Nat) (write : Bool) : Option (E × Bool × PackOwner PoolRef × Ctx) := do
  let ⟨t,o,l,h⟩ ← address p x ptr one
  let isa := match t with | .bits r _ => feature r | _ => none
  guard (x.feat f isa && authorities p x t ts)
  match out, o with
  | some d, .cell c =>
    let y ← x.useC cap (.mem t c l h (if write then .uninit else full))
    return (t,false,.own,← y.bindC d (.mem t c l h (if write then full else .uninit)))
  | none, .cell c =>
    let .mem _ _ _ _ (.read r) ← x.cap cap | none
    guard (x.has cap (.mem t c l h (.read r)) && t.isCopy p.schema p.packs &&
      (!write || decide (r = .share .one)))
    return (t,false,.own,x)
  | none, .pool r dep =>
    if write then
      guard (x.has cap (.poolCap r (.share .one) .rw) && t.isCopy p.schema p.packs)
      return (t,dep,.own,x)
    else if t.isCopy p.schema p.packs then
      guard (x.pool cap r)
      return (t,dep,.own,x)
    else
      guard (x.poolRo cap r)
      return (t,dep,.ro r,x)
  | _, _ => none

def alloc (x : Ctx) (c l h a len ptr al : Nat) : Option Ctx := do
  guard (pow2 a)
  let y ← x.fresh { cells := [c], pos := [l,h] }
  y.bindVs [len,ptr,al] [.len 1 (.var l) (.var h), .ptr byte (.cell c) (.var l) (.var h),
    .align c (.var l) a]

def fieldVals (p : Env) (ps : List PoolRef) (o : Owner PoolRef) (l : PosExpr)
    (f : FieldLayout) : Option (V × V) := do
  let t := fieldType ps f
  let n ← p.sizeOfElem t
  let a := l.shift f.off
  let b := l.shift (f.off+n)
  return (.ptr t o a b,.isOne n a b)

def project (p : Env) (x : Ctx) (t i j ptr one : Nat) : Option (V × V) := do
  let ⟨.data k ps,o,l,_⟩ ← address p x ptr one | none
  let cl ← p.layouts.get t
  guard (k == t)
  if let .pool .. := o then guard (decide (cl.disc = .unit))
  let a ← listGet cl.arms i
  fieldVals p ps o l (← listGet a.fields j)

def closure (p : Env) (x : Ctx) (dst sid idx ptr one cap : Nat)
    (xs : List (PoolRef × Nat)) : Option Ctx := do
  let ⟨.data t ps,.pool r false,_,_⟩ ← address p x ptr one | none
  let cl ← p.layouts.get t
  let [⟨⟨0,.pack k [] _⟩::_,_⟩] := cl.arms | none
  let pd ← p.packIndex.get k
  let [⟨_,[.fnPtr code],_,_⟩] := pd.arms | none
  let sig ← p.sigIndex.get sid
  let impl ← p.sigIndex.get code
  let v : V := .closure r sid idx xs
  guard (validV p x.names v && x.pool cap r && pd.isCopy && decide (cl.disc = .unit))
  let bindings := (r,idx)::xs
  let formals := sig.quant.forallNoms.pool
  let env ← listGet formals idx
  let args ← ps.mapM fun q => do
    if let .static := q then return PoolRef.static
    let [(_,i)] := bindings.filter fun z => decide (q = z.1) | none
    return .var (← listGet formals i)
  let a::b::_ := impl.quant.forallPos | none
  let self : V := .ptr (.data t args) (.pool (.var env)) (.var a) (.var b)
  let w : V := .isOne cl.byteSize (.var a) (.var b)
  let expected := { sig with
    quant := { sig.quant with forallPos := a::b::sig.quant.forallPos }
    paramVals := self::w::sig.paramVals }
  guard (decide (expected = impl))
  x.bindV dst v


def memory (p : Env) (x : Ctx) : MemOp → Option Ctx
  | .load r o c ts f ds pk => do
    let (t,d,po,y) ← access p x r o c ts f none false
    dataOut p y t ds pk d po
  | .store r o c ts f vs => do
    let (t,_,_,y) ← access p x r o c ts f none true
    dataIn p y t vs none
  | .put r o c j ts f vs tok => do
    let (t,_,_,y) ← access p x r o c ts f (some j) true
    dataIn p y t vs tok
  | .take r o c j ts f ds pk => do
    let (t,d,po,y) ← access p x r o c ts f (some j) false
    dataOut p y t ds pk d po
  | .putTag t i r o c j => do
    let ⟨.data k _,.cell cell,l,h⟩ ← address p x r o | none
    guard (t == k)
    let cl ← p.layouts.get t
    let (off,n) := discRange p.wordWidth cl.disc i
    let y ← x.useC c (.tagTok t i cell l h off n .uninit)
    y.bindC j (.tagTok t i cell l h off n full)
  | .mkPack k ps i pv w tag slots tok vs zs cs => do
    let pd ← p.packIndex.get k
    let a ← listGet pd.arms i
    guard (ps.length == pd.poolArity && ps.all x.names.closedPoolRef &&
      witnesses x.names a.existsQuant w && x.external w.toCallSubst)
    let (v,z,c) ← armTypes ps a w []
    guard (x.args vs v && x.args zs z)
    let y ← x.consume cs c
    packOut y pd k ps pv tag slots tok false
  | .openPack k ps pv q slots tok vs zs cs => do
    let pd ← p.packIndex.get k
    let (.unit,[a]) := (pd.disc,pd.arms) | none
    let (ds,po,y) ← packIn x pd k ps pv none slots tok
    let (v,z,c) ← match po with
      | .own => armTypes ps a (← rename a.existsQuant q) ds
      | .ro pool => roArmTypes p pool ps a q ds
    let y ← y.fresh q
    let y ← y.bindVs vs v
    let y ← y.bindVs zs z
    y.bindCs cs c
  | .splitCut a b m r n => do
    let .len s l h ← x.val n | none
    guard (x.isV r (.cut s l h))
    let y ← x.fresh { pos := [m] }
    let y := if x.stackPos.contains l.baseVar || x.stackPos.contains h.baseVar
      then { y with stackPos := m :: y.stackPos } else y
    y.bindVs [a,b] [.len s l (.var m), .len s (.var m) h]
  | .splitIdxPos a b d i j r n => do
    let .len s l h ← x.val n | none
    guard (x.isV r (.idx s l h))
    let y ← x.fresh { pos := [i,j] }
    let y := if x.stackPos.contains l.baseVar || x.stackPos.contains h.baseVar
      then { y with stackPos := i :: j :: y.stackPos } else y
    y.bindVs [a,b,d] [.len s l (.var i), .isOne s (.var i) (.var j), .len s (.var j) h]
  | .lenJoin d i j => do
    let .len s l m ← x.val i | none
    let .len t b h ← x.val j | none
    guard (decide (s = t ∧ m = b))
    x.bindV d (.len s l h)
  | .lenBytes d s i => do
    let .len n l h ← x.val i | none
    guard (s == n)
    x.bindV d (.len 1 l h)
  | .oneLen d i => do
    let .isOne n l h ← x.val i | none
    x.bindV d (.len n l h)
  | .zeroLen d s i useHi => do
    guard (s > 0)
    match ← x.val i with
    | .len _ l h | .idx _ l h | .cut _ l h | .isOne _ l h | .ptr _ _ l h =>
      let a := if useHi then h else l
      x.bindV d (.len s a a)
    | _ => none
  | .ptrSplit a b s r u v => do
    let .ptr t o l h ← x.val r | none
    guard (decide (p.sizeOfElem t = some s))
    let m ← partition x s l h u v
    x.bindVs [a,b] [.ptr t o l m,.ptr t o m h]
  | .ptrJoin d a b => do
    let .ptr t (.cell c) l m ← x.val a | none
    let .ptr _ _ _ h ← x.val b | none
    guard (x.isV b (.ptr t (.cell c) m h))
    x.bindV d (.ptr t (.cell c) l h)
  | .ptrField d u t i j ptr one => do
    let (v,w) ← project p x t i j ptr one
    x.bindVs [d,u] [v,w]
  | .pushStack n a c l h s len ptr al i j frame mem => do
    guard (n > 0 && x.names.freshNom .stack s)
    let (.stackTop depth prev,y) ← x.take i | none
    let y ← alloc y c l h a len ptr al
    let ns := y.names.addNom .stack s
    let y := { y with
      names := { ns with stackCells := c::ns.stackCells }
      stackPos := l::h::y.stackPos, nonempty := (.var l,.var h)::y.nonempty }
    let size := (n+a-1)/a*a
    y.bindCs [j,frame,mem] [.stackTop (depth+1) s,
      .stackFrame c (.var l) (.var h) depth size a prev s,.mem byte c (.var l) (.var h) .uninit]
  | .popStack ptr i frame mem j => do
    let (.stackFrame c l h depth _ _ prev s,y) ← x.take frame | none
    guard (y.isV ptr (.ptr byte (.cell c) l h) && y.names.stackCells.contains c)
    let y ← y.useC i (.stackTop (depth+1) s)
    let y ← y.useC mem (.mem byte c l h .uninit)
    y.bindC j (.stackTop depth prev)
  | .freeCell ptr i j => do
    let (.base c l h,y) ← x.take i | none
    guard (y.isV ptr (.ptr byte (.cell c) l h) && !y.names.stackCells.contains c)
    y.useC j (.mem byte c l h .uninit)
  | .staticPtr ptr len l h id => do
    let s ← p.constants.get id
    let t := s.elemTy.mapPool toStatic
    let y ← x.fresh { pos := [l,h] }
    y.bindVs [ptr,len] [.ptr t (.pool .static) (.var l) (.var h),
      .len (← p.sizeOfElem t) (.var l) (.var h)]
  | .mkFnPtr d fn sid => do
    let f ← p.functions.get fn
    guard (decide (f.cc = .fast) && decide (p.sigIndex.get sid = some (signature f)))
    x.bindV d (.fnPtr sid)
  | .mkClosure d sid i r o c xs => closure p x d sid i r o c xs


def atom (p : Env) (x : Ctx) (t : AtomicTy PoolRef) (r o c sync : Nat)
    (feat : Option Nat) : Option E := do
  let ⟨e,.cell cell,l,h⟩ ← address p x r o | none
  let .atomic _ _ _ _ q ← x.cap c | none
  guard (x.has sync (.effect .sync) && x.has c (.atomic t cell l h q) &&
    decide (atomicElem p t = some e) && x.feat feat (if let .pair128 _ := t then some .cx16 else none))
  return e

def atomOut (p : Env) (x : Ctx) (t : E) (ds : List Nat) (pk : Option Nat)
    (dep : Bool) : Option Ctx := do
  match t with
  | .data .. => guard pk.isNone; x.bindVs ds [p.word,p.word]
  | _ => dataOut p x t ds (pk.map (·,none)) dep

def atomIn (p : Env) (x : Ctx) (t : E) (vs : List Nat) : Bool :=
  match t with
  | .data .. => x.args vs [p.word,p.word]
  | _ => (dataIn p x t vs none).isSome

def gaining : FenceKind → Bool
  | .mem .acquire _ | .mem .acqRel _ | .mem .seqCst _ | .globalExpedited => true
  | _ => false

def independent : V → Option V
  | .ptr t (.pool r true) l h => some (.ptr t (.pool r) l h)
  | .packSlot k ps pv i true o => some (.packSlot k ps pv i false o)
  | _ => none

def effects (p : Env) (x : Ctx) : EffectOp → Option Ctx
  | .ioEmit r c => do
    guard (x.has c (.effect .io) && x.isV r p.word)
    return x
  | .mmioLoad d w r c => do
    guard (p.wordWidth.admitsBits (.int w) && x.has c (.effect .mmio) && x.isV r (.mmioPtr w))
    x.bindV d (.bits (.int w))
  | .mmioStore w r v c => do
    guard (p.wordWidth.admitsBits (.int w) && x.has c (.effect .mmio) && x.isV r (.mmioPtr w) && x.isV v (.bits (.int w)))
    return x
  | .atomicLoad t ord _ r o c s pool feat ds pk => do
    let e ← atom p x t r o c s feat
    guard (ord.validLoad && authorities p x e pool.toList)
    atomOut p x e ds pk (decide (ord = .relaxed))
  | .atomicStore t ord _ r o vs c s pool feat => do
    let e ← atom p x t r o c s feat
    let ptrOrd := match t with | .ptr .. => decide (ord = .release ∨ ord = .seqCst) | _ => true
    guard (ord.validStore && ptrOrd && authorities p x e pool.toList && atomIn p x e vs)
    return x
  | .atomicRmw _ w ord _ r o v d c s => do
    let _ ← atom p x (.scalar w) r o c s none
    guard (ord.validRmw && x.isV v (.bits (.int w)))
    d.toList.foldlM (fun y i => y.bindV i (.bits (.int w))) x
  | .atomicCas t _ success fail _ r o exp des ds ok c s pool feat pk => do
    let e ← atom p x t r o c s feat
    let ptrOrd := match t with
      | .ptr .. => decide (success = .release ∨ success = .acqRel ∨ success = .seqCst)
      | _ => true
    guard (success.validCas fail && ptrOrd && authorities p x e pool.toList &&
      atomIn p x e exp && atomIn p x e des)
    let dep := decide (fail = .relaxed) || decide (success = .relaxed) || decide (success = .release)
    let y ← atomOut p x e ds pk dep
    y.bindV ok p.word
  | .fence kind c vs ds => do
    guard (x.has c (.effect .sync) && (vs.isEmpty || gaining kind))
    let ts ← vs.mapM fun i => x.val i >>= independent
    x.bindVs ds ts
  | .atomicWaitEq w r o v c s => do
    let _ ← atom p x (.scalar w) r o c s none
    guard (x.isV v (.bits (.int w)))
    return x
  | .cpuRelax c => do guard (x.has c (.effect .sync)); return x

def step (p : Env) (x : Ctx) : Instr → Option Ctx
  | .pure op args d => do x.bindV d (← pureType p x op args)
  | .mem op => memory p x op
  | .ghost op => ghost p x op
  | .effect op => effects p x op


def ports (vs : ValPorts) (cs : CapPorts) (ex : NomQuant)
    (tc tp : List Nat := []) : Ports :=
  ⟨vs.map Prod.snd, cs.map Prod.snd, ex, tc, tp⟩

def transfer (x : Ctx) (t : Ports) (vs cs : List Nat) (w : ExistsWits) : Option Ctx := do
  let okCells := !(w.cells.any fun (a,c) => x.names.stackCells.contains c && !t.taintedCells.contains a)
  let okPos := !(w.pos.any fun (a,e) => x.stackPos.contains e.baseVar && !t.taintedPos.contains a)
  guard (witnesses x.names t.ex w && okCells && okPos && x.args vs (t.vs.map w.substVal))
  x.consume cs (← t.cs.mapM w.substCap)

def inputs (x : Ctx) (sig : FuncSig) (vs cs : List Nat) (σ : CallSubst) : Option Ctx := do
  guard (instantiates x.names sig.quant σ && x.args vs (sig.paramVals.map σ.substVal))
  x.consume cs (← sig.paramCaps.mapM σ.substCap)

def outputs (x : Ctx) (sig : FuncSig) (vs cs : List Nat) (σ : CallSubst) (q : NomQuant) :
    Option Ctx := do
  let hasStackCell := σ.cells.any fun (_,c) => x.names.stackCells.contains c
  let hasStackPos := hasStackCell || σ.pos.any fun (_,e) => x.stackPos.contains e.baseVar
  let σ := combine σ (← rename sig.quant.existsQuant q)
  let x ← x.fresh q
  let x := { x with
    names := { x.names with
      stackCells := if hasStackCell then q.cells ++ x.names.stackCells else x.names.stackCells }
    stackPos := if hasStackPos then q.pos ++ x.stackPos else x.stackPos }
  let x ← x.bindVs vs (sig.retVals.map σ.substVal)
  x.bindCs cs (← sig.retCaps.mapM σ.substCap)

def child (p : Env) (fn : Nat) : Option FuncSig := do
  let f ← p.functions.get fn
  let sig := signature f
  let ordinary := fun c : C => !decide (c = .effect .sync)
  let ins := sig.paramCaps.filter ordinary
  let outs := sig.retCaps.filter ordinary
  let n := sig.paramCaps.length-ins.length
  guard (n ≤ 1 && n == sig.retCaps.length-outs.length &&
    outs.all (CapTy.isSend p.schema p.packs) && sig.retVals.all (ValTy.isSend p.schema p.packs))
  return { sig with paramCaps := ins, retCaps := outs }

def protectedArg (x : Ctx) (cs : List Nat) (v : V) : Bool :=
  match v with
  | .ptr _ (.cell c) .. =>
    !x.names.stackCells.contains c || cs.any fun i => match x.cap i with
      | some (.mem _ d l h _) | some (.atomic _ d l h _) =>
        d == c &&
        ((l.baseVar == h.baseVar && l.delta < h.delta) ||
         x.nonempty.any fun z => decide (z = (l,h)))
      | _ => false
  | _ => true

-- A function pointer ranges over matching definitions. A closure hides two
-- additional self ports and their universally quantified byte bounds.
def implements (sig : FuncSig) (f : Func) : Bool :=
  decide (f.cc = .fast) &&
  let t := signature f
  match t.paramVals, t.quant.forallPos with
  | .ptr (.data ..) (.pool ..) .. :: .isOne .. :: vs, _::_::ps =>
    decide ({ t with paramVals := vs, quant := { t.quant with forallPos := ps } } = sig)
  | _, _ => false

def resolve (p : Env) (x : Ctx) (σ : CallSubst) : CallTarget → Option (FuncSig × List Func)
  | .direct k => do
    let f ← p.functions.get k
    return (signature f,[f])
  | .extern k => do
    guard p.hasExtern
    return ((← p.foreign.get k).sig,[])
  | .indirect i => do
    let .fnPtr sid ← x.val i | none
    let sig ← p.sigIndex.get sid
    return (sig,p.funcs.filter fun f => decide (f.cc = .fast) && decide (signature f = sig))
  | .closure i => do
    let .closure r sid idx xs ← x.val i | none
    let sig ← p.sigIndex.get sid
    guard (((r,idx)::xs).all fun (q,k) => (listGet σ.pools k).any fun z => decide (z.2 = q))
    return (sig,p.funcs.filter (implements sig))

-- Count physical stack arguments only. Witnesses and Δ have no ABI slots.
-- Use the common register floor for all targets of this width.
def stackArgs (ww : WordWidth) (cc : CallConv) (vs : List V) : Nat :=
  let (gp,vec) := match cc with | .bare => (0,0) | .fast | .sysv => (ww.argGprFloor,ww.argVecFloor)
  let (_,_,size) := vs.foldl (fun (g,b,n) v =>
    if v.isZeroSlot then (g,b,n)
    else match v with
      | .bits (.vec sh) =>
        let a := sh.byteSize
        (g,b+1,if b < vec then n else (n+a-1)/a*a+a)
      | .bits (.float _) => (g,b+1,if b < vec then n else n+ww.byteWidth)
      | _ => (g+1,b,if g < gp then n else n+ww.byteWidth)) (0,0,0)
  size

def caller (p : Env) (x : Ctx) (target : CallTarget) (vs cs ds es : List Nat)
    (σ : CallSubst) (q : NomQuant) : Option Ctx := do
  let (sig,fs) ← resolve p x σ target
  let y ← inputs x sig vs cs σ
  outputs { y with calls := fs.map Func.id ++ y.calls } sig ds es σ q

def minus (q w : NomQuant) : NomQuant :=
  ⟨q.cells.filter (!w.cells.contains ·), q.pools.filter (!w.pools.contains ·),
   q.packs.filter (!w.packs.contains ·), q.handles.filter (!w.handles.contains ·),
   q.pos.filter (!w.pos.contains ·)⟩

def tail (p : Env) (f : Func) (x : Ctx) (target : CallTarget) (vs cs : List Nat)
    (σ : CallSubst) (w : ExistsWits) : Option Ctx := do
  if let .extern _ := target then none
  let (sig,fs) ← resolve p x σ target
  let here := stackArgs p.wordWidth f.cc (signature f).paramVals
  guard (!fs.isEmpty && fs.all fun g => decide (g.cc = f.cc) && stackArgs p.wordWidth g.cc (signature g).paramVals ≤ here)
  guard (x.external σ && x.external w.toCallSubst && x.names.closedExistsWits w)
  let y ← inputs x sig vs cs σ
  guard y.finish
  let ex := f.quant.existsQuant
  let rest := minus ex w.domain
  guard (decide (minus ex rest = w.domain))
  -- Compare under one common fresh opening, disjoint from all actuals.
  let names := y.names
  let start := (names.pos ++ names.noms.cell ++ names.noms.pool ++ names.noms.pack ++
    names.noms.handle).foldl max 0 + 1
  let q := NomQuant.mk (List.range' start rest.cells.length) (List.range' start rest.pools.length)
    (List.range' start rest.packs.length) (List.range' start rest.handles.length)
    (List.range' start rest.pos.length)
  let lhs := combine w.toCallSubst (← rename rest q)
  let rhs := combine σ (← rename sig.quant.existsQuant q)
  guard (decide (f.retVals.map lhs.substVal = sig.retVals.map rhs.substVal))
  let a ← f.retCaps.mapM lhs.substCap
  let b ← sig.retCaps.mapM rhs.substCap
  guard (decide (a = b))
  return { y with calls := fs.map Func.id ++ y.calls }


/-! Narrowing defines names at the condition in syntactic order. The
    alternatives activate only the subset justified by their evidence. -/
structure Arm where
  vs : ValPorts := []
  cs : CapPorts := []
  q : NomQuant := {}
  move : List Nat := []
  shared : Bool := false
  stackPos : List Nat := []

def armOf (vs : List Nat) (ts : List V) (cs : List Nat) (us : List C)
    (q : NomQuant := {}) : Option Arm := do
  guard (vs.length == ts.length && cs.length == us.length)
  return { vs := vs.zip ts, cs := cs.zip us, q }

def spawn (p : Env) (x : Ctx) (fn : Nat) (vs cs : List Nat) (sync hv dst tok : Nat)
    (σ : CallSubst) : Option Arm := do
  let sig ← child p fn
  guard (x.has sync (.effect .sync) && !cs.contains sync && instantiates x.names sig.quant σ)
  let ts := sig.paramVals.map σ.substVal
  let us ← sig.paramCaps.mapM σ.substCap
  guard (x.args vs ts && cs.length == us.length && (cs.zip us).all (fun (i,c) => x.has i c))
  guard (ts.all (fun v => v.isSend p.schema p.packs && protectedArg x cs v) &&
    us.all (CapTy.isSend p.schema p.packs))
  return { vs := [(dst,.threadId hv)], cs := [(tok,.threadHandle hv fn σ)],
           q := { handles := [hv] }, move := cs }

def openArms (p : Env) (x : Ctx) (k : Nat) (ps : List PoolRef) (pv : Nat)
    (tag : Option Nat) (slots : List Nat) (tok : Option Nat) (specs : List OpenPackArmSpec) :
    Option (Ctx × List Arm) := do
  let pd ← p.packIndex.get k
  guard (!decide (pd.disc = .unit) && pd.arms.length == specs.length)
  let (ds,po,y) ← packIn x pd k ps pv tag slots tok
  let arms ← (pd.arms.zip specs).mapM fun (a,s) => do
    let (vs,zs,cs) ← match po with
      | .own => armTypes ps a (← rename a.existsQuant s.binders) ds
      | .ro pool => roArmTypes p pool ps a s.binders ds
    guard (s.valDsts.length == vs.length)
    armOf (s.valDsts ++ s.zeroWitDsts) (vs ++ zs) s.capDsts cs s.binders
  return (y,arms)

def matchArms (p : Env) (x : Ctx) (t r o cap : Nat) (specs : MatchArmSpecs) :
    Option (Ctx × List Arm) := do
  let ⟨.data k ps,owner,l,h⟩ ← address p x r o | none
  let cl ← p.layouts.get t
  guard (k == t && !decide (cl.disc = .unit))
  match owner,specs with
  | .cell c,.cell ss =>
    let .mem _ _ _ _ m ← x.cap cap | none
    let y ← x.useC cap (.mem (.data t ps) c l h m)
    guard (m.isReadable && ss.length == cl.arms.length)
    let arms ← ss.zipIdx.mapM fun (s,i) => do
      let cs ← pieces p y t ps c o m (some i) s.outFields s.outPads
      armOf [] [] (s.outTag::(s.outFields ++ s.outPads)) cs
    return (y,arms)
  | .pool pool _,.pool ss =>
    guard (x.pool cap pool && ss.length == cl.arms.length)
    let arms ← (ss.zip cl.arms).mapM fun (ds,a) => do
      guard (ds.length == a.fields.length)
      let vs ← (ds.zip a.fields).mapM fun ((u,v),f) => do
        let (a,b) ← fieldVals p ps owner l f
        return [(u,a),(v,b)]
      return { vs := vs.flatten : Arm }
    return (x,arms)
  | _, _ => none

def binary (x : Ctx) (vs : ValPorts) (q : NomQuant := {}) : Option (Ctx × List Arm) :=
  some (x,[{vs,q},{}])

def narrow (p : Env) (x : Ctx) (count : Nat) : NarrowCond → Option (Ctx × List Arm)
  | .brHasFeat f d => some (x,[{cs := [(d,.feat f)]},{}])
  | .brSwitch r n => do
    let .bits (.int _) ← x.val r | none
    guard (count == n+1)
    return (x,List.replicate count {})
  | .brNz r d => do
    match ← x.val r with
    | .bits (.int w) => do guard (p.wordWidth.admitsInt w); binary x [(d,.nz)]
    | .len _ l h => binary x [(d,.ltPos l h)]
    | _ => none
  | .brLt r n d => do
    let .len s l h ← x.val n | none
    guard (x.isV r p.word)
    binary x [(d,.idx s l h)]
  | .brLe r n d => do
    let .len s l h ← x.val n | none
    guard (x.isV r p.word)
    binary x [(d,.cut s l h)]
  | .brUnconsLen n m eq one tail => do
    let .len s l h ← x.val n | none
    let sp := if x.stackPos.contains l.baseVar || x.stackPos.contains h.baseVar then [m] else []
    return (x,[{vs := [(eq,.eqPos l h)]},
      {q := {pos := [m]}, vs := [(one,.isOne s l (.var m)),(tail,.len s (.var m) h)], stackPos := sp}])
  | .brTakeBytes n k m one tail => do
    let .len 1 l h ← x.val n | none
    guard (k > 0)
    let sp := if x.stackPos.contains l.baseVar || x.stackPos.contains h.baseVar then [m] else []
    return (x,[{
      q := {pos := [m]}, vs := [(one,.isOne k l (.var m)),(tail,.len 1 (.var m) h)],
      stackPos := sp},{}])
  | .brLtIdx i j n a b pre one post rem => do
    let .len s l h ← x.val n | none
    guard (x.isV i (.idx s l h) && x.isV j (.idx s l h))
    let y ← x.fresh {pos := [a,b]}
    let y := if x.stackPos.contains l.baseVar || x.stackPos.contains h.baseVar
      then { y with stackPos := a :: b :: y.stackPos } else y
    let y ← y.bindVs [pre,one,post] [.len s l (.var a),.isOne s (.var a) (.var b),.len s (.var b) h]
    let extra : Arm := { vs := [(rem,.idx s (.var b) h)] }
    return (y,[extra,{},{ extra with shared := true }])
  | .brAdj a n b eq => do
    let .ptr t (.cell c) l h ← x.val a | none
    let .ptr u (.cell d) r _ ← x.val b | none
    guard (decide (c = d ∧ t = byte ∧ u = byte) && x.isV n (.len 1 l h))
    binary x [(eq,.eqPos h r)]
  | .brAligned i a d => do
    let .ptr _ (.cell c) l _ ← x.val i | none
    guard (pow2 a)
    binary x [(d,.align c l a)]
  | .brDivLen n s d => do
    let .len 1 l h ← x.val n | none
    guard (s > 0)
    binary x [(d,.len s l h)]
  | .brPoolCastPod t ptr len d n => do
    let .ptr u (.pool r dep) l h ← x.val ptr | none
    guard (decide (u = byte) && x.isV len (.len 1 l h) && validElem p t &&
      t.closedIn x.names && t.isPod p.schema)
    binary x [(d,.ptr t (.pool r dep) l h),(n,.len (← p.sizeOfElem t) l h)]
  | .brAllocCell size ar a c l h len ptr al mem base => do
    guard (pow2 a && x.isV size .nz && x.isV ar p.word)
    let ok : Arm := {
      q := {cells := [c],pos := [l,h]}
      vs := [(len,.len 1 (.var l) (.var h)),(ptr,.ptr byte (.cell c) (.var l) (.var h)),
        (al,.align c (.var l) a)]
      cs := [(mem,.mem byte c (.var l) (.var h) .uninit),(base,.base c (.var l) (.var h))] }
    return (x,[ok,{}])
  | .brMatch t r o c ss => matchArms p x t r o c ss
  | .brOpenPack k ps pv tag slots tok ss => openArms p x k ps pv tag slots tok ss
  | .brSpawn fn vs cs sync h d tok σ => do
    let ok ← spawn p x fn vs cs sync h d tok σ
    return ({ x with calls := fn::x.calls },[ok,{}])


def reserve (x : Ctx) (a : Arm) : Option Ctx := do
  if a.shared then return x
  guard (decide (a.q.packs = List.range' x.nextPack a.q.packs.length))
  let vs ← a.vs.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) x.vs
  let cs ← a.cs.foldlM (fun ar (i,_) => do guard (ar.size == i); return ar.push none) x.cs
  return { x with vs,cs,nextPack := x.nextPack+a.q.packs.length }

def activate (x : Ctx) (a : Arm) : Option Ctx := do
  let names ← extend x.names a.q
  let y ← a.move.foldlM (fun z i => do return (← z.take i).2)
    { x with names, stackPos := a.stackPos ++ x.stackPos, undo := [] }
  let y := a.vs.foldl (fun z (i,t) =>
    let nonempty := match t with
      | .isOne _ l h | .idx _ l h | .ltPos l h => (l,h)::z.nonempty
      | _ => z.nonempty
    { z with vs := z.vs.setIfInBounds i (some t), undo := .val i :: z.undo, nonempty }) y
  return a.cs.foldl (fun z (i,t) =>
    { z with
      cs := z.cs.setIfInBounds i (some t), undo := .cap i none :: z.undo
      live := z.live+1 }) y

def bindPorts (p : Env) (x : Ctx) (vs : ValPorts) (cs : CapPorts) (q : NomQuant)
    (tc tp : List Nat := []) : Option Ctx := do
  let y ← x.fresh q
  let y := { y with
    names := { y.names with stackCells := tc ++ y.names.stackCells }
    stackPos := tp ++ y.stackPos }
  guard (vs.all (fun (_,v) => validV p y.names v) && cs.all (fun (_,c) => validC p y.names c))
  let y ← vs.foldlM (fun z (i,t) => z.bindV i t) y
  cs.foldlM (fun z (i,t) => z.bindC i t) y

def complete (x : Ctx) (t : Ports) (vs cs : List Nat) (w : ExistsWits) : Option Ctx := do
  let y ← transfer x t vs cs w
  guard (y.live == 0)
  return y

mutual
def verifyExpr (p : Env) (f : Func) (x : Ctx) : Expr → Option Ctx
  | .step i next => do verifyExpr p f (← step p x i) next
  | .call target vs cs ds es σ q next => do
    verifyExpr p f (← caller p x target vs cs ds es σ q) next
  | .threadJoin r c vs cs q next => do
    let (.threadHandle h fn σ,y) ← x.take c | none
    guard (y.isV r (.threadId h))
    let sig ← child p fn
    verifyExpr p f (← outputs y sig vs cs σ q) next
  | .jp j vs cs q body cont => do
    guard (x.joins.get j).isNone
    let prev := x.undo
    let outer := x.toScope
    let tc := if x.names.stackCells.isEmpty then [] else q.cells
    let tp := if x.stackPos.isEmpty then [] else q.pos
    let y ← bindPorts p { x with floor := x.cs.size, top := none, live := 0, undo := [] } vs cs q tc tp
    let y ← verifyExpr p f y body
    let joins := outer.joins.put j (ports vs cs q tc tp)
    verifyExpr p f (y.unwind { outer with joins } prev) cont
  | .loop vs cs w ds es q body => do
    let tc := w.cells.filterMap fun (a,c) => if x.names.stackCells.contains c then some a else none
    let tp := w.pos.filterMap fun (a,e) => if x.stackPos.contains e.baseVar then some a else none
    let t := ports ds es q tc tp
    let y ← complete x t vs cs w
    let y ← bindPorts p { y with loop := some t } ds es q tc tp
    verifyExpr p f y body
  | .branch cond arms => do
    let (x,specs) ← narrow p x arms.length cond
    let y ← specs.foldlM reserve x
    verifyArms p f y arms specs
  | .jmp j vs cs w => do complete x (← x.joins.get j) vs cs w
  | .contLoop vs cs w => do complete x (← x.loop) vs cs w
  | .tailCall t vs cs σ w => tail p f x t vs cs σ w
  | .ret vs cs w => do
    let y ← transfer x ⟨f.retVals,f.retCaps,f.quant.existsQuant,[],[]⟩ vs cs w
    guard y.finish
    return y
  | .exit r i => do
    guard (x.isV r p.word)
    x.useC i (.effect .exit)
  | .trap i => do
    guard p.hasTau
    x.useC i (.effect .tau)

def verifyArms (p : Env) (f : Func) (x : Ctx) : List Expr → List Arm → Option Ctx
  | [], [] => some x
  | e::es, a::as => do
    let prev := x.undo
    let outer := x.toScope
    let y ← verifyExpr p f (← activate x a) e
    verifyArms p f (y.unwind outer prev) es as
  | _, _ => none
end

def checkFunc (p : Env) (f : Func) : Option (Nat × List Nat) := do
  guard (validSig p (signature f))
  let s ← f.quant.scope?
  guard (decide (s.noms.pack = List.range s.noms.pack.length))
  let x ← bindPorts p { names := s.addNom .stack 0, nextPack := s.noms.pack.length }
    f.paramVals f.paramCaps {}
  -- The implicit activation token follows the declared input capabilities.
  let x ← x.bindC x.cs.size (.stackTop 0 0)
  let y ← verifyExpr p f x f.body
  guard (y.vs.size == f.numVals && y.cs.size == f.numCaps && y.nextPack == f.numPacks)
  return (f.id,y.calls)

def distinctNames : List String → Bool
  | [] => true
  | n::ns => !decide (n = "") && !ns.any (fun m => decide (n = m)) && distinctNames ns

def links (p : Env) (m : ModuleIface) : Bool :=
  decide (m.schema = p.schema ∧ m.packs = p.packs ∧ m.sigs = p.sigs) &&
  distinctNames (m.exports.map Prod.fst ++ m.imports.map Prod.fst) &&
  (m.exports.all fun (_,id,cc,sig) => (p.functions.get id).any fun f =>
    decide (f.cc = cc ∧ signature f = sig)) &&
  m.imports.all fun (name,id,cc,sig) => (p.foreign.get id).any fun e =>
    decide (e.cc = cc ∧ e.sig = sig) && (decide (e.name = "") || decide (e.name = name))

end Verify

def verifySchema (p : Prog) := (index p).any schemaOK
def verifyPacks (p : Prog) := (index p).any packsOK
def verifyStaticBytes (p : Prog) (s : StaticDecl) := (index p).any fun e => staticOK e s
def verifyFunc (p : Prog) (f : Func) := (index p).any fun e => (checkFunc e f).isSome

def verifyProg (p : Prog) : Except String Unit := do
  let some p := index p | throw "duplicate ID or invalid pack dependency"
  if !schemaOK p then throw "invalid schema"
  if !packsOK p then throw "invalid pack table"
  if (p.functions.get p.main).isNone then throw "invalid function table"
  if !p.sigs.all (fun e => validSig p e.2) then
    throw "invalid signature table"
  if !p.statics.all (staticOK p) then
    throw "invalid static declaration"
  if (!p.hasExtern && !p.externs.isEmpty) ||
      !p.externs.all (fun e => validSig p e.sig) then throw "invalid extern declaration"
  if !p.iface.all (links p) then throw "invalid interface"
  let some g := p.funcs.mapM (checkFunc p) | throw "invalid function"
  if !p.hasRec && !acyclic g then throw "recursive call graph"

end LambekSpec
