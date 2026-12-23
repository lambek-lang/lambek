import LambekExtract.Linear
import LambekExtract.Layout
import LambekSpec.Passes.Renumber
import LambekText.DebugNames

namespace LambekExtract
open LambekSpec

namespace IRBuilder

abbrev V := ValTy PoolRef
abbrev C := CapTy PoolRef
abbrev E := ElemTy PoolRef

private def widthOf (ww : WordWidth) : FoTy → IntWidth
  | .scalar s => s.width
  | .arena _ => ww.intWidth
  | .handle .linU16Buf => .u16
  | .handle .linU32Buf | .handle .linU32Vec => .u32
  | .handle .linU64Buf | .handle .linU64Vec | .handle .sharedCounter | .handle .mutU64Slice => .u64
  | _ => .u8

private def width : FoTy → IntWidth := widthOf .w64

private def elem {P : Type} (w : IntWidth) : ElemTy P := .bits (.int w) (decide (w = .u8))

/-- Layout numbers direct cells in field order. Give each pointer and
its two adjacent length ports the same stride as the corresponding
memory capabilities. Nested packs have their own cell binders. -/
private def typedArm (packs : PackTable) (ctor : FoCtor) (a : PackArm) : PackArm :=
  let fields := ctor.retained.filter fun
    | .handle k => k.owned && k != .roMap
    | _ => false
  -- Layout provides three buffer endpoints. For a counter retain only
  -- the outer two, replacing the lengths by an erased singleton proof.
  let counter := fun c => fields[c]? == some (.handle .sharedCounter)
  let mids := a.hiddenCaps.filterMap fun
    | .mem _ c _ m (.read _) => if counter c then some m.baseVar else none
    | _ => none
  let zs := a.hiddenCaps.filterMap fun
    | .base c l h => if counter c then some (ValTy.isOne (P := PackPool) 8 l h) else none
    | _ => none
  let cs := a.hiddenCaps.flatMap fun
    | .base c l h => if counter c then [.base c l h, .atomic (.scalar .u64) c l h .one]
        else [.base c l h]
    | .mem _ c l h perm => if counter c then [] else [CapTy.mem (elem (width fields[c]!)) c l h perm]
    | t => [t]
  let vs := (ports fields a.valTypes).filter fun
    | .packSlot k _ _ i .. => (packs.lookup? k).all (i < ·.slotCount)
    | _ => true
  {a with valTypes := vs, hiddenCaps := cs, zeroValWits := zs
          existsQuant.pos := a.existsQuant.pos.filter (!mids.contains ·)}
where
  ports (fields : List FoTy) : List (ValTy PackPool) → List (ValTy PackPool)
    | .ptr _ (.cell c) l h :: .len _ a b :: .len _ u v :: rest =>
      let w := width fields[c]!
      let tail := ports fields rest
      .ptr (elem w) (.cell c) l h :: (if fields[c]! == .handle .sharedCounter then tail
        else .len w.byteWidth a b :: .len w.byteWidth u v :: tail)
    | x :: rest => x :: ports fields rest
    | [] => []

private def typedPack (adt : FoAdt) (d : PackDecl) (packs : PackTable := []) : PackDecl :=
  let arms := adt.ctors.zipWith (typedArm packs) d.arms
  {d with arms, slotCount := arms.foldl (fun n a => max n a.valTypes.length) 0}

private def sliceTy := FoTy.handle .mutU64Slice
private def counterTy := FoTy.handle .sharedCounter
private def wordTyOf (ww : WordWidth) := FoTy.scalar (if ww == .w32 then .u32 else .u64)
private def vecTyOf (ww : WordWidth) := FoTy.handle (if ww == .w32 then .linU32Vec else .linU64Vec)
private def bufTy := FoTy.handle .linBuf
private def roTy := FoTy.handle .roBytes

/-- A bundle has ordered runtime registers, logical capability names and
the names witnessing its existential indices. The frame maps each logical
capability to its current SSA definition, even across a shared read. -/
private structure Value where
  ty : FoTy := .erased
  vs : List Nat := []
  cs : List Nat := []
  q : NomQuant := {}
  ps : List PoolRef := []
  vt : List V := []
  ct : List C := []
deriving Inhabited

/-- At the single-register boundary the only record is Simd512. Other
records go through PackDecl. Mono already gives the smaller widths dedicated
FoTy constructors. -/
private def registerWidth? : FoTy → Option SimdWidth
  | .adt _ => some .v512
  | t => t.simdWidth?

private def scalarOf (ww : WordWidth) (t : FoTy) (v : Nat) : Value :=
  let rep := match registerWidth? t with
    | some w => BitsRep.vec ⟨w,.u8⟩
    | none => .int (widthOf ww t)
  { ty := t, vs := [v], vt := [.bits rep] }

private def u64Pair (lo hi : Nat) : Value :=
  { ty := .scalar .u64, vs := [lo, hi], vt := [.bits (.int .u32), .bits (.int .u32)] }

private def Value.reg (v : Value) := v.vs[0]!

private def view (r : PoolRef) (p n l h : Nat) : Value :=
  { ty := roTy, vs := [p,n], q := {pos := [l,h]}, ps := [r]
    vt := [.ptr Verify.byte (.pool r) (.var l) (.var h), .len 1 (.var l) (.var h)] }

private def buffer (ty : FoTy) (p n s base init spare c l m h : Nat) : Value :=
  let w := width ty
  let e := elem w
  let a := PosExpr.var l
  let b := PosExpr.var m
  let d := PosExpr.var h
  { ty, vs := [p,n,s], cs := [base,init,spare], q := {cells := [c], pos := [l,m,h]}
    vt := [.ptr e (.cell c) a d, .len w.byteWidth a b, .len w.byteWidth b d]
    ct := [.base c a d, .mem e c a b Verify.full, .mem e c b d .uninit] }

private def counter (p one c l h atom : Nat) (share : ShareExpr) (base : Option Nat) : Value :=
  let a := PosExpr.var l
  let b := PosExpr.var h
  { ty := counterTy, vs := [p,one], cs := base.toList ++ [atom], q := {cells := [c], pos := [l,h]}
    vt := [.ptr (elem .u64) (.cell c) a b, .isOne 8 a b]
    ct := (base.toList.map fun _ => .base c a b) ++ [.atomic (.scalar .u64) c a b share] }

/-- In a worker the counter's identity is universally bound. Only its
share moves through joins and returns, never a fresh existential cell. -/
private def Value.fractional (v : Value) := v.ct.head?.any fun
  | .atomic .. => true
  | _ => false

private def sliceArg (ptr len key c l h : Nat) : Value :=
  let a := PosExpr.var l
  let b := PosExpr.var h
  { ty := sliceTy, vs := [ptr,len], cs := [key], q := {cells := [c], pos := [l,h]}
    vt := [.ptr (elem .u64) (.cell c) a b, .len 8 a b]
    ct := [.mem (elem .u64) c a b Verify.full] }

private def Value.isSlice (v : Value) : Bool :=
  v.ty == sliceTy || v.ct.head?.any fun
    | .mem e _ _ _ p => decide (e = elem .u64 ∧ p = Verify.full)
    | _ => false

private def values (xs : List Value) := xs.flatMap Value.vs
private def keys (xs : List Value) := xs.flatMap Value.cs
private def names (xs : List Value) := xs.foldl (fun q x => q.append x.q) ({} : NomQuant)
private def pools (xs : List Value) := xs.flatMap Value.ps
private def witnesses (q r : NomQuant) : ExistsWits :=
  { cells := q.cells.zip r.cells, packs := q.packs.zip r.packs
    pools := q.pools.zip (r.pools.map PoolRef.var)
    pos := q.pos.zip (r.pos.map PosExpr.var) }

private structure Binding where
  key : Nat
  id : Nat
  ty : C

private structure Cleanup where
  buf : Value
  ref : PoolVar
  pool : Nat
  ticket : Nat

private structure Local where
  arena : Option Value := none
  live : List Binding := []
  clean : List Cleanup := []
  vars : Std.HashMap Nat Value := {}
  fields : Std.HashMap Nat (List Value) := {}
  -- A Cartesian source value can contain a linear packCap hiding only
  -- immutable witnesses. Index its current representative by its first key.
  copies : List (Nat × Value) := []
  captures : Std.HashMap Nat (List Nat) := {}
  depths : Std.HashMap Nat Nat := {}
  singles : Std.HashMap Nat (List (Nat × FoTy) × FoExpr) := {}
  code : List (Expr → Expr) := []

private structure Target where
  id : Nat
  args : List Value
  frame : List Binding
  vals : ValPorts
  caps : CapPorts
  q : NomQuant

private structure Instance where
  fn : Nat
  id : Nat
  ps : List PoolRef
  worker : Bool := false
deriving Inhabited

private structure World where
  ww : WordWidth := .w64
  p : FoProg
  layouts : Layouts
  summaries : Linear.Summaries
  io : List Nat
  sync : List Nat
  todo : Array Instance := #[]
  nextFunc : FuncId
  arenaStart : Option Nat := none
  runtime : Std.HashMap Lean.Name FoFunc := {}
  compact : Array (ArenaTy × FuncId) := #[]
  grow : List (FoTy × FuncId × FoTy) := []
  extendExactFn : Option FuncId := none
  statics : List StaticDecl := []
  externs : List ExternDecl := []
  loc : Local := {}
  v : Nat := 0
  c : Nat := 0
  cell : Nat := 0
  pos : Nat := 0
  pool : Nat := 0
  pack : Nat := 0
  j : Nat := 0
  joins : Std.HashMap Nat Target := {}
  pending : Std.HashMap Nat (List Cleanup) := {}
  uses : Std.HashMap Nat Nat := {}
  recur : Option Target := none
  ret : Value := {}
  extra : List Nat := []
  self : Instance := default
  shared : Value := {}
  slice : Value := {}

private abbrev M := StateT World (Except String)

private def getWW : M WordWidth := return (← get).ww
private def isW32 : M Bool := return (← get).ww == .w32
private def wordInt : M IntWidth := return (← get).ww.intWidth
private def wordTyM : M FoTy := return wordTyOf (← getWW)
private def vecTyM : M FoTy := return vecTyOf (← getWW)
private def wordBytes : M Nat := return (← get).ww.byteWidth
private def wordMax : M Nat := return (← get).ww.maxAddr - 1
private def scalar (t : FoTy) (v : Nat) : M Value := do return scalarOf (← getWW) t v
private def word (v : Nat) : M Value := do scalar (← wordTyM) v

private def localMap (f : Local → Local) : M Unit :=
  modify fun s => { s with loc := f s.loc }

private def emit (op : Expr → Expr) := localMap fun l => { l with code := op :: l.code }
private def mem (op : MemOp) := emit (.step (.mem op) ·)
private def ghost (op : GhostOp) := emit (.step (.ghost op) ·)

private def block (body : M Expr) : M Expr := do
  let prev := (← get).loc
  localMap fun l => { l with code := [] }
  let endExpr ← body
  let out := (← get).loc.code.foldl (fun e f => f e) endExpr
  localMap fun _ => prev
  return out

private def branch (op : NarrowCond) (yes no : M Expr) : M Expr := do
  return .branch op [← block yes, ← block no]

private def vr : M Nat := do
  let n := (← get).v
  modify fun s => { s with v := n+1 }
  return n
private def cr : M Nat := do
  let n := (← get).c
  modify fun s => { s with c := n+1 }
  return n
private def pos : M Nat := do
  let n := (← get).pos
  modify fun s => { s with pos := n+1 }
  return n
private def cell : M Nat := do
  let n := (← get).cell
  modify fun s => { s with cell := n+1 }
  return n
private def packId : M Nat := do
  let n := (← get).pack
  modify fun s => { s with pack := n+1 }
  return n

private def findCap (key : Nat) : M Nat := do
  let some b := (← get).loc.live.find? (·.key == key) | throw s!"missing capability {key}"
  return b.id

private def authority (t : C) : M Nat := do
  let some b := (← get).loc.live.find? (fun b => decide (b.ty = t))
    | throw s!"missing authority {repr t}"
  return b.key

private def bindCap (key id : Nat) (t : C) : M Unit :=
  localMap fun l => { l with live := ⟨key,id,t⟩ :: l.live }

private def track (v : Value) : M Value := do
  for (k,t) in v.cs.zip v.ct do bindCap k k t
  return v

private def release (ks : List Nat) : M (List Nat) := do
  let ids ← ks.mapM findCap
  localMap fun l => { l with live := l.live.filter (!ks.contains ·.key) }
  return ids

private def pd? (i : Nat) : M (Option PackDecl) := do
  return (← get).layouts.packs.lookup? i

private def freshPool : M PoolVar := do
  let r := (← get).pool
  modify fun s => { s with pool := r+1 }
  return r

private def fresh (ty : FoTy) (ps : List PoolRef := []) : M Value := do
  match ty with
  | .arena _ => scalar ty (← vr)
  | .erased | .handle .ioToken => return { ty }
  | .scalar .u64 =>
    if ← isW32 then return u64Pair (← vr) (← vr)
    else scalar ty (← vr)
  | .scalar _ | .simd128 | .simd256 => scalar ty (← vr)
  | .handle (.feat f) => return { ty, cs := [← cr], ct := [.feat f] }
  | .handle .roBytes =>
    let [r] := ps | throw "missing RoBytes pool"
    return view r (← vr) (← vr) (← pos) (← pos)
  | .handle .roMap =>
    let r ← freshPool
    let x := view (.var r) (← vr) (← vr) (← pos) (← pos)
    return { x with ty, ps := [], q.pools := [r], cs := [← cr]
                    ct := [.poolCap (.var r) (.share .one) (.ro true)] }
  | .handle .mutU64Slice =>
    let k := (← get).slice
    unless k.ty == sliceTy do throw "MutU64Slice outside its scope"
    return { ty, cs := [← cr], ct := k.ct }
  | .handle .sharedCounter =>
    let base ← cr
    return counter (← vr) (← vr) (← cell) (← pos) (← pos) (← cr) .one (some base)
  | .handle _ =>
    return buffer ty (← vr) (← vr) (← vr) (← cr) (← cr) (← cr) (← cell) (← pos) (← pos) (← pos)
  | .adt i =>
    let name := (← get).p.adts[i]!.name
    if name == `LambekStd.Simd512 then return ← scalar ty (← vr)
    if name == `LambekStd.FeatAvx512 then
      return { ty := .handle (.feat .avx512), cs := [← cr], ct := [.feat .avx512] }
    let some d ← pd? i | return { ty }
    let pv ← packId
    let tag := if d.disc = .tag then [ValTy.packTag i ps pv] else []
    let vt := tag ++ (List.range d.slotCount).map fun j => ValTy.packSlot i ps pv j
    let ct := if d.isCopy then [] else [CapTy.packCap i ps pv]
    return { ty, vs := ← vt.mapM fun _ => vr, cs := ← ct.mapM fun _ => cr
             q := { packs := [pv] }, ps, vt, ct }

-- A share variable cannot be hidden in a closed PackDecl. Keep the
-- leading counter of a threaded product alongside its ordinary payload.
private def payload (ty : FoTy) : M FoTy := do
  let adts := (← get).p.adts
  if let some t := Linear.slicePayload? adts ty then return t
  let some t := Linear.counterPayload? adts ty
    | throw "a shared counter must be returned as the leading field"
  return t

private def threaded (ty : FoTy) (k x : Value) : Value :=
  { x with ty, cs := k.cs ++ x.cs, ct := k.ct ++ x.ct }

private def freshThreaded (ty : FoTy) (ps : List PoolRef) : M Value := do
  let s ← get
  let k := if (Linear.slicePayload? s.p.adts ty).isSome then s.slice else s.shared
  return threaded ty { k with cs := [← cr] } (← fresh (← payload ty) ps)

private def freshLike (v : Value) (ps : List PoolRef) : M Value :=
  if v.fractional || v.isSlice then freshThreaded v.ty ps else fresh v.ty ps

private def params (ts : List FoTy) (ps : List PoolRef) (share : Option ShareExpr := none) :
    M (List Value) := do
  let mut rest := ps
  let mut out := []
  for t in ts do
    let n := Linear.arity (← get).p.adts t
    if t == sliceTy then
      let k := sliceArg (← vr) (← vr) (← cr) (← cell) (← pos) (← pos)
      modify fun s => { s with slice := k }
      out := k :: out
      continue
    if let some q := share then
      if t == counterTy then
        let k := counter (← vr) (← vr) (← cell) (← pos) (← pos) (← cr) q none
        modify fun s => { s with shared := k }
        out := k :: out
        continue
    out := (← fresh t (rest.take n)) :: out
    rest := rest.drop n
  return out.reverse

private def target (args : List Value) (moved : List Nat) : M Target := do
  let j := (← get).j
  modify fun s => { s with j := j+1 }
  let frame ← ((← get).loc.live.filter (!moved.contains ·.key)).mapM fun b => do
    return { b with id := ← cr }
  let vs := args.flatMap fun a => a.vs.zip a.vt
  let cs := args.flatMap fun a => a.cs.zip a.ct
  return ⟨j,args,frame,vs,cs ++ frame.map (fun b => (b.id,b.ty)),names args⟩

private def enter (t : Target) : M Unit := do
  localMap fun l => { l with live := t.frame }
  for a in t.args do discard <| track a

private def edge (t : Target) (xs : List Value) : M (List Nat × List Nat × ExistsWits) := do
  let cs ← (keys xs ++ t.frame.map Binding.key).mapM findCap
  return (values xs,cs,witnesses t.q (names xs))

private def jump (t : Target) (xs : List Value) : M Expr := do
  let (vs,cs,w) ← edge t xs
  return .jmp t.id vs cs w

private def again (t : Target) (xs : List Value) : M Expr := do
  let (vs,cs,w) ← edge t xs
  return .contLoop vs cs w

private def loopWith (xs ports : List Value) (body : Target → List Value → M Expr) : M Expr := do
  let t ← target ports (keys xs)
  let (vs,cs,w) ← edge t xs
  let e ← block do
    enter t
    body t t.args
  return .loop vs cs w t.vals t.caps t.q e

private def loop (xs : List Value) (body : Target → List Value → M Expr) : M Expr := do
  loopWith xs (← xs.mapM fun x => freshLike x x.ps) body

/-- Share the entire continuation, including its linear frame. -/
private def region (args : List Value) (moved : List Nat) (body : Target → M Expr) :
    M (List Value) := do
  let t ← target args moved
  let cont ← block (body t)
  enter t
  emit fun e => .jp t.id t.vals t.caps t.q e cont
  return args

private def result (ty : FoTy) (moved : List Nat) (body : Target → M Expr)
    (ps : List PoolRef := []) : M Value := do
  return (← region [← fresh ty ps] moved body)[0]!

private def op (o : PureOp) (args : List Nat) : M Nat := do
  let d ← vr
  emit (.step (.pure o args d) ·)
  return d

private def litW (n : Nat) (w : IntWidth) := op (.const w (UInt64.ofNat n)) []
private def lit (n : Nat) : M Nat := do litW n (← wordInt)
private def alu (o : AluOp) (x y : Nat) := op (.alu o) [x,y]
private def toWord (r : Nat) := op .toWord [r]
private def trunc (w : IntWidth) (r : Nat) : M Nat := do
  if w == (← wordInt) then pure r else op (.unop (.trunc w)) [r]
private def test (r : Nat) (yes no : M Expr) : M Expr := do
  branch (.brNz r (← vr)) yes no
private def select (r a b : Nat) : M Nat := do
  let mask ← alu .sub (← lit 0) r
  alu .xor b (← alu .and mask (← alu .xor a b))
private def smaller (a b : Nat) : M Nat := do select (← alu .lt a b) a b

private def selNz (cond a b : Nat) : M Nat := do
  select (← alu .lt (← lit 0) cond) a b

private def fromWordU64 (r : Nat) : M Value := do
  if ← isW32 then return u64Pair r (← litW 0 .u32)
  else scalar (.scalar .u64) r

private def fromWordErrU64 (r : Nat) : M Value := do
  if ← isW32 then
    let ff ← litW 0xffffffff .u32
    let hi ← select (← alu .eq r ff) ff (← litW 0 .u32)
    return u64Pair r hi
  else scalar (.scalar .u64) r

private def u64ErrorCode : M Value := do
  if ← isW32 then
    let ff ← litW 0xffffffff .u32
    return u64Pair ff ff
  else scalar (.scalar .u64) (← litW (2^64-1) .u64)

private def u64SizeReg (v : Value) : M Nat := do
  if (← isW32) && v.ty == .scalar .u64 then
    selNz v.vs[1]! (← litW 0xffffffff .u32) v.vs[0]!
  else pure v.reg

private def splitTag (d : PackDecl) (v : Value) : Option Nat × List Nat :=
  if d.disc = .tag then (v.vs.head?,v.vs.drop 1) else (none,v.vs)

/-- Layout prepends each new field's binders. Witness associations follow
the declaration's order, while actual values follow the source telescope. -/
private def armWits (q actual : NomQuant) : ExistsWits :=
  { cells := q.cells.map fun i => (i,actual.cells[i]!)
    packs := q.packs.map fun i => (i,actual.packs[i]!)
    pools := q.pools.map fun i => (i,.var actual.pools[i]!)
    -- Only counter arms have gaps where the spare endpoint was removed.
    pos := if q.pos.all (· < actual.pos.length) then
        q.pos.map fun i => (i,.var actual.pos[i]!)
      else q.pos.map fun i => (i,.var actual.pos[(q.pos.countP (· < i))]!) }

private def packRegs (args : List Value) : List Nat × List Nat :=
  let (vs,zs) := (args.flatMap fun v => v.vs.zip v.vt).partition (!·.2.isZeroSlot)
  (vs.map Prod.fst,zs.map Prod.fst)

private def construct (ty : FoTy) (arm : Nat) (args : List Value) : M Value := do
  let .adt i := ty | throw "expected constructor result"
  if args.any Value.isSlice then
    let [k,x] := args | throw "cannot pack MutU64Slice"
    unless k.ty == sliceTy && Linear.slicePayload? (← get).p.adts ty == some x.ty do
      throw "invalid MutU64Slice product"
    return threaded ty k x
  if args.any Value.fractional then
    let [k,x] := args | throw "cannot pack fractional SharedCounter"
    unless k.ty == counterTy && k.fractional && !x.fractional && (← payload ty) == x.ty do
      throw "cannot hide fractional SharedCounter in a pack"
    return threaded ty k x
  let some d ← pd? i | return { ty }
  let start := Linear.offset (← get).p.adts i arm 0
  let ret := (← get).ret
  -- Unoccupied arms still have pool parameters. A returned none must
  -- agree with the corresponding some even though it has no pointer.
  let other := if ret.ty == ty then ret.ps else List.replicate d.poolArity .static
  let ps := other.take start ++ pools args ++ other.drop (start + (pools args).length)
  let out ← fresh ty ps
  let (tag,slots) := splitTag d out
  let some decl := d.arms[arm]? | throw "invalid arm"
  let w := armWits decl.existsQuant (names args)
  let cs ← release (keys args)
  let (vs,zs) := packRegs args
  mem (.mkPack i ps arm out.q.packs[0]! w tag slots out.cs.head? vs zs cs)
  track out

private def openArm (i k : Nat) (ps : List PoolRef) : M (OpenPackArmSpec × List Value) := do
  let some d ← pd? i | throw "missing pack"
  let a := (← get).p.adts
  let xs ← params a[i]!.ctors[k]!.retained (ps.drop (Linear.offset a i k 0))
  let some decl := d.arms[k]? | throw "invalid arm"
  let w := armWits decl.existsQuant (names xs)
  let q : NomQuant := {cells := w.cells.map Prod.snd, packs := w.packs.map Prod.snd,
                       pools := decl.existsQuant.pools.map (fun j => (names xs).pools[j]!),
                       pos := w.pos.map (·.2.baseVar)}
  let (vs,zs) := packRegs xs
  return (⟨q,vs,zs,keys xs⟩,xs)

private def unpack (v : Value) : M (List Value) := do
  let .adt i := v.ty | throw "expected record"
  if v.fractional || v.isSlice then
    let k : Value := { ty := if v.isSlice then sliceTy else counterTy, cs := v.cs.take 1, ct := v.ct.take 1 }
    return [k,{ v with ty := ← payload v.ty, cs := v.cs.drop 1, ct := v.ct.drop 1 }]
  let some _ ← pd? i | return ← params (← get).p.adts[i]!.ctors[0]!.retained []
  let (a,xs) ← openArm i 0 v.ps
  let cs ← release v.cs
  mem (.openPack i v.ps v.q.packs[0]! a.binders v.vs cs.head? a.valDsts a.zeroWitDsts a.capDsts)
  xs.mapM track

private def casesOf (v : Value) (body : Nat → List Value → M Expr) : M Expr := do
  if v.ty == .scalar .bool then return .branch (.brSwitch v.reg 1) [← block (body 0 []),← block (body 1 [])]
  let .adt i := v.ty | throw "unsupported scrutinee"
  if (← get).p.adts[i]!.ctors.length == 1 then return ← body 0 (← unpack v)
  let some d ← pd? i | throw "missing sum"
  let (tag,slots) := splitTag d v
  let cs ← release v.cs
  let arms ← (List.range d.arms.length).mapM fun k => openArm i k v.ps
  let cond := NarrowCond.brOpenPack i v.ps v.q.packs[0]! tag slots cs.head? (arms.map Prod.fst)
  let es ← arms.zipIdx.mapM fun ((_,xs),k) => block do body k (← xs.mapM track)
  return .branch cond es


private def literal : FoLit → M Nat
  | .string _ => throw "String literal requires --arena"
  | .nat x => pure x
  | .uint8 x => pure x.toNat
  | .uint16 x => pure x.toNat
  | .uint32 x => pure x.toNat
  | .uint64 x => pure x.toNat
  | .bool b => pure (if b then 1 else 0)

private def reverseBits (bits x : Nat) : M Nat := do
  let mut v ← op (.unop (.bswap .u32)) [x]
  for (n,m) in [(1,0x55555555),(2,0x33333333),(4,0x0f0f0f0f)] do
    let mask ← litW m .u32
    let k ← litW n .u32
    v ← alu .or (← alu .shl (← alu .and v mask) k) (← alu .and (← alu .shr v k) mask)
  -- Shifts wrap modulo 32. Mask both ends of the extended [1,63] domain.
  let n ← litW 32 .u32
  let right ← alu .shr v (← alu .sub n bits)
  let left ← alu .shl v (← alu .sub bits n)
  let z ← litW 0 .u32
  let low ← alu .and (← alu .lt z bits) (← alu .le bits n)
  let high ← alu .and (← alu .lt n bits) (← alu .lt bits (← litW 64 .u32))
  alu .or (← alu .and right (← alu .sub z low)) (← alu .and left (← alu .sub z high))

private def u64Lt (a b : Value) : M Nat := do
  let hiLt ← alu .lt a.vs[1]! b.vs[1]!
  let hiEq ← alu .eq a.vs[1]! b.vs[1]!
  let loLt ← alu .lt a.vs[0]! b.vs[0]!
  alu .or hiLt (← alu .and hiEq loLt)

private def u64Le (a b : Value) : M Nat := do
  let hiLt ← alu .lt a.vs[1]! b.vs[1]!
  let hiEq ← alu .eq a.vs[1]! b.vs[1]!
  let loLe ← alu .le a.vs[0]! b.vs[0]!
  alu .or hiLt (← alu .and hiEq loLe)

private def u64Eq (a b : Value) : M Nat := do
  alu .and (← alu .eq a.vs[0]! b.vs[0]!) (← alu .eq a.vs[1]! b.vs[1]!)

private def u64Add (a0 a1 b0 b1 : Nat) : M Value := do
  let s0 ← alu .add a0 b0
  let c ← alu .lt s0 a0
  let s1 ← alu .add (← alu .add a1 b1) c
  return u64Pair s0 s1

private def u64Sub (a0 a1 b0 b1 : Nat) : M Value := do
  let d0 ← alu .sub a0 b0
  let br ← alu .lt a0 b0
  let d1 ← alu .sub (← alu .sub a1 b1) br
  return u64Pair d0 d1

private def u64Arithmetic (ty : FoTy) (n : Lean.Name) (args : List Value)
    (callHelper : Lean.Name → List Nat → M Value) : M Value := do
  let opName := n.getString!
  let some a := args.head? | throw s!"missing operand for {n}"
  if opName == "toUInt64" then
    if a.ty == .scalar .u64 then return a
    return u64Pair (← toWord a.reg) (← litW 0 .u32)
  if opName == "toUInt8" || opName == "toUInt16" || opName == "toUInt32" then
    return ← scalar ty (← trunc (widthOf .w32 ty) a.vs[0]!)
  let a0 := a.vs[0]!
  let a1 := a.vs[1]!
  let b := args[1]?.getD a
  let b0 := b.vs[0]!
  let b1 := b.vs[1]!
  match opName with
  | "compare" =>
    result ty [] fun t => do
      let arm := fun k => do jump t [← construct ty k []]
      test (← u64Lt a b) (arm 0) (do test (← u64Eq a b) (arm 1) (arm 2))
  | "add" => u64Add a0 a1 b0 b1
  | "sub" => u64Sub a0 a1 b0 b1
  | "neg" => u64Sub (← litW 0 .u32) (← litW 0 .u32) a0 a1
  | "mul" =>
    let lo ← alu .mul a0 b0
    let hi0 ← alu .umulhi a0 b0
    let hi ← alu .add hi0 (← alu .add (← alu .mul a0 b1) (← alu .mul a1 b0))
    return u64Pair lo hi
  | "and" | "land" => return u64Pair (← alu .and a0 b0) (← alu .and a1 b1)
  | "or" | "lor" => return u64Pair (← alu .or a0 b0) (← alu .or a1 b1)
  | "xor" => return u64Pair (← alu .xor a0 b0) (← alu .xor a1 b1)
  | "complement" => return u64Pair (← op (.unop (.bnot .u32)) [a0]) (← op (.unop (.bnot .u32)) [a1])
  | "decEq" | "beq" => scalar ty (← trunc .u8 (← u64Eq a b))
  | "decLt" | "blt" => scalar ty (← trunc .u8 (← u64Lt a b))
  | "decLe" | "ble" => scalar ty (← trunc .u8 (← u64Le a b))
  | "select64" =>
    let some x := args[1]? | throw s!"missing operand for {n}"
    let some y := args[2]? | throw s!"missing operand for {n}"
    let cond ← alu .or a0 a1
    return u64Pair (← selNz cond x.vs[0]! y.vs[0]!) (← selNz cond x.vs[1]! y.vs[1]!)
  | "bswap64" =>
    return u64Pair (← op (.unop (.bswap .u32)) [a1]) (← op (.unop (.bswap .u32)) [a0])
  | "clz64" =>
    let c1 ← op (.unop (.clz .u32)) [a1]
    let c0 ← op (.unop (.clz .u32)) [a0]
    let r ← selNz a1 c1 (← alu .add c0 (← litW 32 .u32))
    return u64Pair r (← litW 0 .u32)
  | "ctz64" =>
    let c0 ← op (.unop (.ctz .u32)) [a0]
    let c1 ← op (.unop (.ctz .u32)) [a1]
    let r ← selNz a0 c0 (← alu .add c1 (← litW 32 .u32))
    return u64Pair r (← litW 0 .u32)
  | "popcnt64" =>
    let p0 ← op (.unop (.popcnt .u32)) [a0]
    let p1 ← op (.unop (.popcnt .u32)) [a1]
    return u64Pair (← alu .add p0 p1) (← litW 0 .u32)
  | "shiftLeft" => callHelper `u64Shl [a0, a1, b0]
  | "shiftRight" => callHelper `u64Shr [a0, a1, b0]
  | "div" => callHelper `u64DivMod [a0, a1, b0, b1, ← litW 0 .u32]
  | "mod" => callHelper `u64DivMod [a0, a1, b0, b1, ← litW 1 .u32]
  | "umulhi64" => callHelper `u64Umulhi [a0, a1, b0, b1]
  | "smulhi64" => callHelper `u64Smulhi [a0, a1, b0, b1]
  | _ => throw s!"unsupported w32 UInt64 intrinsic {n}"

private def arithmetic (ty : FoTy) (n : Lean.Name) (args : List Value)
    (callHelper : Lean.Name → List Nat → M Value := fun h _ => throw s!"missing helper {h}") : M Value := do
  if (← isW32) && (ty == .scalar .u64 || args.any (·.ty == .scalar .u64)) then
    return ← u64Arithmetic ty n args callHelper
  let opName := n.getString!
  let w := widthOf (← getWW) ty
  let some a := args.head? | throw s!"missing operand for {n}"
  let x := a.reg
  let y := (args[1]?.map Value.reg).getD x
  if opName == "compare" then
    return ← result ty [] fun t => do
      let arm := fun k => do jump t [← construct ty k []]
      test (← alu .lt x y) (arm 0) (do test (← alu .eq x y) (arm 1) (arm 2))
  if opName == "div" || opName == "mod" then
    let rem := opName == "mod"
    let a ← toWord x
    let b ← toWord y
    let nz ← vr
    return ← result ty [] fun t =>
      branch (.brNz b nz) (do
        jump t [← scalar ty (← trunc w (← op (.divNz rem false) [a,nz]))]) (do
        let z ← litW 0 w
        jump t [← scalar ty (if rem then x else z)])
  let r ← match opName with
    | "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" => do trunc w (← toWord x)
    | "neg" => do alu .sub (← litW 0 w) x
    | "not" => do alu .xor x (← litW 1 w)
    | "complement" => op (.unop (.bnot w)) [x]
    | "clz32" | "clz64" => op (.unop (.clz w)) [x]
    | "popcnt32" | "popcnt64" => op (.unop (.popcnt w)) [x]
    | "select32" | "select64" => op (.select w) (values args)
    | "ctz32" | "ctz64" => op (.unop (.ctz w)) [x]
    | "bswap16" | "bswap32" | "bswap64" => op (.unop (.bswap w)) [x]
    | "bitReverse" => reverseBits x y
    | "umulhi32" | "umulhi64" => alu .umulhi x y
    | "smulhi32" | "smulhi64" => alu .smulhi x y
    | "add" => alu .add x y
    | "sub" => alu .sub x y
    | "mul" => alu .mul x y
    | "and" | "land" => alu .and x y
    | "or" | "lor" => alu .or x y
    | "xor" => alu .xor x y
    | "shiftLeft" => alu .shl x y
    | "shiftRight" => alu .shr x y
    | "decEq" | "beq" => do trunc .u8 (← alu .eq x y)
    | "decLt" | "blt" => do trunc .u8 (← alu .lt x y)
    | "decLe" | "ble" => do trunc .u8 (← alu .le x y)
    | _ => throw s!"unsupported intrinsic {n}"
  scalar ty r

private def probe (ty : FoTy) (f : IsaFeat) : M Value := do
  result ty [] fun t => do
    let token ← fresh (.handle (.feat f))
    branch (.brHasFeat f token.cs[0]!) (do
      jump t [← construct ty 1 [← track token]]) (do
      jump t [← construct ty 0 []])

private def simdOp? (w : SimdWidth) : String → Option SimdOp
  | "splatU8" => some (.splat ⟨w,.u8⟩)
  | "splatU16" => some (.splat ⟨w,.u16⟩)
  | "splatU32" => some (.splat ⟨w,.u32⟩)
  | "splatU64" => some (.splat ⟨w,.u64⟩)
  | "extractU64_0" => some (.extract ⟨w,.u64⟩ 0)
  | "extractU64_1" => some (.extract ⟨w,.u64⟩ 1)
  | "extractU32_0" => some (.extract ⟨w,.u32⟩ 0)
  | "extractU32_1" => some (.extract ⟨w,.u32⟩ 1)
  | "extractU32_2" => some (.extract ⟨w,.u32⟩ 2)
  | "extractU32_3" => some (.extract ⟨w,.u32⟩ 3)
  | "xor" => some (.bin .xor ⟨w,.u8⟩)
  | "and" => some (.bin .and ⟨w,.u8⟩)
  | "or" => some (.bin .or ⟨w,.u8⟩)
  | "andnot" => some (.bin .andnot ⟨w,.u8⟩)
  | "eqU8" => some (.bin .eq ⟨w,.u8⟩)
  | "eqU16" => some (.bin .eq ⟨w,.u16⟩)
  | "eqU32" => some (.bin .eq ⟨w,.u32⟩)
  | "ltU8" => some (.bin .lt ⟨w,.u8⟩)
  | "uminU8" => some (.bin .umin ⟨w,.u8⟩)
  | "umaxU8" => some (.bin .umax ⟨w,.u8⟩)
  | "addU8" => some (.bin .add ⟨w,.u8⟩)
  | "addU16" => some (.bin .add ⟨w,.u16⟩)
  | "addU32" => some (.bin .add ⟨w,.u32⟩)
  | "addU64" => some (.bin .add ⟨w,.u64⟩)
  | "subU8" => some (.bin .sub ⟨w,.u8⟩)
  | "subU16" => some (.bin .sub ⟨w,.u16⟩)
  | "subU32" => some (.bin .sub ⟨w,.u32⟩)
  | "usubSatU8" => some (.bin .usubSat ⟨w,.u8⟩)
  | "usubSatU16" => some (.bin .usubSat ⟨w,.u16⟩)
  | "uaddSatU8" => some (.bin .uaddSat ⟨w,.u8⟩)
  | "uaddSatU16" => some (.bin .uaddSat ⟨w,.u16⟩)
  | "mulU16" => some (.bin .mul ⟨w,.u16⟩)
  | "mulU32" => some (.bin .mul ⟨w,.u32⟩)
  | "umulhiU16" => some (.bin .umulhi ⟨w,.u16⟩)
  | "shlU16" => some (.shift .shl ⟨w,.u16⟩)
  | "shrU16" => some (.shift .shr ⟨w,.u16⟩)
  | "shlU32" => some (.shift .shl ⟨w,.u32⟩)
  | "shrU32" => some (.shift .shr ⟨w,.u32⟩)
  | "hsumU32" => some (.hsum ⟨w,.u32⟩)
  | "bitmaskU8" => some (.bitmask ⟨w,.u8⟩)
  | "permute" => some (.permute w)
  | "select" => some (.select w)
  | "dot4U8" => some (.dot4 w false)
  | "dot4I8" | "dot4U8S" => some (.dot4 w true)
  | "widenU8ToU16Lo" => some (.widen w .u8 false false)
  | "widenU8ToU16Hi" => some (.widen w .u8 false true)
  | "widenU16ToU32Lo" => some (.widen w .u16 false false)
  | "widenU16ToU32Hi" => some (.widen w .u16 false true)
  | "widenI8ToI16Lo" => some (.widen w .u8 true false)
  | "widenI8ToI16Hi" => some (.widen w .u8 true true)
  | "widenI16ToI32Lo" => some (.widen w .u16 true false)
  | "widenI16ToI32Hi" => some (.widen w .u16 true true)
  | "narrowU16ToU8" => some (.narrow w .u16 none)
  | "narrowU16ToU8Sat" => some (.narrow w .u16 (some false))
  | "narrowU32ToU16" => some (.narrow w .u32 none)
  | "narrowU32ToU16Sat" => some (.narrow w .u32 (some false))
  | "clmul00" => some (.clmul w 0)
  | "clmul01" => some (.clmul w 1)
  | "clmul10" => some (.clmul w 16)
  | "clmul11" => some (.clmul w 17)
  | "extractU64_2" => some (.extract ⟨w,.u64⟩ 2)
  | "extractU64_3" => some (.extract ⟨w,.u64⟩ 3)
  | "extractU32_4" => some (.extract ⟨w,.u32⟩ 4)
  | "extractU32_5" => some (.extract ⟨w,.u32⟩ 5)
  | "extractU32_6" => some (.extract ⟨w,.u32⟩ 6)
  | "extractU32_7" => some (.extract ⟨w,.u32⟩ 7)
  | "lo" | "loU64" => some (.extract ⟨w,.u64⟩ 0)
  | "hi" | "hiU64" => some (.extract ⟨w,.u64⟩ 1)
  | _ => none

/-- Only the width proof is needed for a change of lane shape. In particular
the polynomial extension is consumed by neither bitcast around clmul. -/
private def vectorOp (o : SimdOp) (tokens xs : List Value) (ty : FoTy) : M Value := do
  let sh := o.inputShape
  let canon : SimdShape := ⟨sh.width,.u8⟩
  let features := tokens.filterMap fun v => match v.ty with
    | .handle (.feat f) => some f
    | _ => none
  unless features == Verify.simdFeatures o do throw s!"wrong SIMD witnesses for {repr o}"
  let caps ← (keys tokens).mapM findCap
  let widthCaps := caps.take (Verify.feature (.vec canon)).toList.length
  let bitcast := fun (src dst : SimdShape) (v : Nat) =>
    if src == dst then pure v else op (.simd (.bitcast src dst) widthCaps) [v]
  let args ← xs.mapM fun v => do
    if (registerWidth? v.ty).isSome then bitcast canon sh v.reg else pure v.reg
  let r ← op (.simd o caps) args
  if (registerWidth? ty).isNone then return ← scalar ty r
  let dst : SimdShape := match o with
    | .widen w l .. => ⟨w,l.nextWidth⟩
    | .narrow w l .. => ⟨w,l.prevWidth⟩
    | .dot4 w _ => ⟨w,.u32⟩
    | _ => sh
  scalar ty (← bitcast dst canon r)

private def vectorCtor (ty : FoTy) (sh : SimdShape) (caps xs : List Nat) : M Value := do
  let x :: rest := xs | throw "missing SIMD constructor operands"
  let mut v ← op (.simd (.splat sh) caps) [x]
  for (r,i) in rest.zipIdx do
    v ← op (.simd (.insert sh (i+1)) caps) [v,r]
  if sh.lane != .u8 then
    v ← op (.simd (.bitcast sh ⟨sh.width,.u8⟩) caps) [v]
  scalar ty v

private def vectorIntrinsic (ty : FoTy) (n : Lean.Name) (args : List Value) : M Value := do
  let w : SimdWidth := match n.getPrefix with
    | `LambekStd.Simd128 => .v128
    | `LambekStd.Simd256 => .v256
    | _ => .v512
  let name := n.getString!
  let (tokens,xs) := args.partition (fun v => v.ty matches .handle (.feat _))
  if let some o := simdOp? w name then return ← vectorOp o tokens xs ty
  let caps ← (keys tokens).mapM findCap
  let words (src : SimdWidth) (cs : List Nat) (x off count : Nat) := do
    let sh : SimdShape := ⟨src,.u64⟩
    let v ← op (.simd (.bitcast ⟨src,.u8⟩ sh) cs) [x]
    (List.range count).mapM fun i => op (.simd (.extract sh (off+i)) cs) [v]
  match name,xs with
  | "zero",[] => vectorCtor ty ⟨w,.u8⟩ caps [← litW 0 .u8]
  | "fromU64x2",_ | "fromU64x4",_ | "fromU64x8",_ | "mk",_ => vectorCtor ty ⟨w,.u64⟩ caps (values xs)
  | "fromU32x4",_ => vectorCtor ty ⟨w,.u32⟩ caps (values xs)
  | "fromSimd128x2",_ | "fromSimd128x4",_ =>
    vectorCtor ty ⟨w,.u64⟩ caps (← xs.mapM fun x => words .v128 [] x.reg 0 2).flatten
  | "fromSimd256x2",[a,b] =>
    vectorCtor ty ⟨w,.u64⟩ (caps.take 1)
      ((← words .v256 (caps.drop 1) a.reg 0 4) ++ (← words .v256 (caps.drop 1) b.reg 0 4))
  | "lo256",[v] | "hi256",[v] =>
    vectorCtor ty ⟨.v256,.u64⟩ (caps.drop 1)
      (← words w (caps.take 1) v.reg (if name == "lo256" then 0 else 4) 4)
  | "lo128",[v] | "hi128",[v] | "lane0",[v] | "lane1",[v] | "lane2",[v] | "lane3",[v] =>
    let off := match name with
      | "hi128" | "lane1" => 2
      | "lane2" => 4
      | "lane3" => 6
      | _ => 0
    vectorCtor ty ⟨.v128,.u64⟩ [] (← words w caps v.reg off 2)
  | _,_ => throw s!"unsupported SIMD intrinsic {n}"

private def memV (f : Nat → MemOp) : M Nat := do
  let r ← vr
  mem (f r)
  return r

private def ghostC (f : Nat → GhostOp) : M Nat := do
  let c ← cr
  ghost (f c)
  return c

private def ptrSplit (p a b : Nat) (s := 1) : M (Nat × Nat) := do
  let x ← vr
  let y ← vr
  mem (.ptrSplit x y s p a b)
  return (x,y)

private def memSplit (c a b : Nat) : M (Nat × Nat) := do
  let x ← cr
  let y ← cr
  ghost (.memSplit c x y a b)
  return (x,y)

private def joinMem (a b : Nat) := ghostC (.joinMem a b ·)
private def oneLen (r : Nat) := memV (.oneLen · r)
private def lenJoin (a b : Nat) := memV (.lenJoin · a b)
private def zeroLen (n : Nat) (s := 1) := memV (.zeroLen · s n false)
private def load (p one cap : Nat) (feat : Option Nat := none) : M Nat := do
  let f ← feat.mapM findCap
  memV fun d => .load p one cap [] f [d]

private def put (p one cap x : Nat) (feat : Option Nat := none) : M Nat := do
  let out ← cr
  mem (.put p one cap out [] (← feat.mapM findCap) [x])
  return out

private def cut (n x : Nat) (yes : Nat → Nat → Nat → M Expr) (no : M Expr) : M Expr := do
  let d ← vr
  branch (.brLe x n d) (do
    let a ← vr
    let b ← vr
    let m ← pos
    mem (.splitCut a b m d n)
    yes a b m) no

private def indexAt (n x : Nat) (yes : Nat → Nat → Nat → M Expr) (no : M Expr) : M Expr := do
  let d ← vr
  branch (.brLt x n d) (do
    let a ← vr
    let b ← vr
    let c ← vr
    mem (.splitIdxPos a b c (← pos) (← pos) d n)
    yes a b c) no

private def takeBytes (n k : Nat) (yes : Nat → Nat → Nat → Nat → Nat → M Expr) (no : M Expr) :
    M Expr := do
  let m ← pos
  let one ← vr
  let tail ← vr
  branch (.brTakeBytes n k m one tail) (do
    let len ← oneLen one
    let bytes ← memV (.lenBytes · k len)
    yes one len bytes tail m) no

private def staticBytes (bytes : List UInt8) : M Value := do
  let id := (← get).statics.length
  let decl : StaticDecl := {id, align := 1, elemTy := .bits (.int .u8) true, bytes}
  modify fun s => { s with statics := decl :: s.statics }
  let v ← fresh roTy [.static]
  mem (.staticPtr v.reg v.vs[1]! v.q.pos[0]! v.q.pos[1]! id)
  return v

private def poolTy (r : PoolRef) (q : ShareExpr := .one) : C := .poolCap r (.share q) (.ro true)

/-- Formal input pools are universally quantified. Local deposits always
start at full permission, including deposits carried through a join. -/
private def poolShare (r : PoolRef) : M ShareExpr := do
  let .var i := r | throw "static pools are immutable"
  return if (← get).self.ps.contains r then .varExpr i else .one

private def poolLoad (v : Value) (p one : Nat) (feat : Option Nat := none) : M Nat := do
  match v.ps with
  | [.static] =>
    let c ← ghostC .staticCap
    let d ← load p one c feat
    ghost (.dropImm c)
    return d
  | [r] => load p one (← findCap (← authority (poolTy r (← poolShare r)))) feat
  | _ => throw "invalid pool view"

private def accessSize (ty : FoTy) : Nat :=
  (registerWidth? ty).elim (width ty).byteWidth SimdWidth.byteSize

private def unaligned (ty : FoTy) : E :=
  match registerWidth? ty with
  | some w => .bits (.vec ⟨w,.u8⟩) true
  | none => .bits (.int (width ty)) true

private def zeroValue (ty : FoTy) (feat : Option Nat) : M Value := do
  if let some w := registerWidth? ty then
    return ← vectorCtor ty ⟨w,.u8⟩ (← feat.toList.mapM findCap) [← litW 0 .u8]
  if (← isW32) && ty == .scalar .u64 then
    let z ← litW 0 .u32
    return u64Pair z z
  scalar ty (← litW 0 (widthOf (← getWW) ty))

private def packVecGroup (resTy : FoTy) (vs : List Value) : M Value := do
  match vs with
  | [a, b] => construct resTy 0 [a, b]
  | [a, b, c, d] =>
    let adts := (← get).p.adts
    let some (t0, t1) := Linear.product? adts resTy | throw "expected nested product of vectors"
    construct resTy 0 [← construct t0 0 [a, b], ← construct t1 0 [c, d]]
  | _ => throw "unsupported vector group arity"

private def readRoGroup (k : Nat) (elemTy resTy : FoTy) (v : Value) (off : Nat)
    (feat : Option Nat := none) : M Value := do
  let n := v.vs[1]!
  let s := accessSize elemTy
  let total := k * s
  result resTy [] fun t => do
    let oob : M Expr := do
      let z ← zeroValue elemTy feat
      jump t [← packVecGroup resTy (List.replicate k z)]
    let rec go : Nat → Nat → Nat → List Value → M Expr
      | 0, _, _, acc => do jump t [← packVecGroup resTy acc.reverse]
      | m+1, curPtr, curBytes, acc =>
        takeBytes curBytes s (fun one _ piece remBytes _ => do
          let (p, nextPtr) ← ptrSplit curPtr piece remBytes
          let wide ← vr
          branch (.brPoolCastPod (unaligned elemTy) p piece wide (← vr))
            (do let x ← poolLoad v wide one feat; go m nextPtr remBytes ((← scalar elemTy x) :: acc))
            oob) oob
    cut n off (fun a b _ => do
      let (_,rest) ← ptrSplit v.reg a b
      takeBytes b total (fun _ _ allBytes tail _ => do
        let (chunk,_) ← ptrSplit rest allBytes tail
        go k chunk allBytes []) oob) oob

private def readRo (ty : FoTy) (v : Value) (off : Nat) (feat : Option Nat := none) : M Value := do
  if (← isW32) && ty == .scalar .u64 then
    let n := v.vs[1]!
    return ← result ty [] fun t => do
      let oob : M Expr := do jump t [← zeroValue ty feat]
      cut n off (fun a b _ => do
        let (_,rest) ← ptrSplit v.reg a b
        takeBytes b 8 (fun _ _ allBytes tail _ => do
          let (chunk,_) ← ptrSplit rest allBytes tail
          takeBytes allBytes 4 (fun one0 _ b0 rem0 _ => do
            let (p0,p1) ← ptrSplit chunk b0 rem0
            let w0 ← vr
            branch (.brPoolCastPod (unaligned (.scalar .u32)) p0 b0 w0 (← vr)) (do
              let lo ← poolLoad v w0 one0 feat
              takeBytes rem0 4 (fun one1 _ b1 tail1 _ => do
                let (q1,_) ← ptrSplit p1 b1 tail1
                let w1 ← vr
                branch (.brPoolCastPod (unaligned (.scalar .u32)) q1 b1 w1 (← vr)) (do
                  let hi ← poolLoad v w1 one1 feat
                  jump t [u64Pair lo hi]) oob) oob) oob) oob) oob) oob
  let n := v.vs[1]!
  result ty [] fun t => do
    let oob : M Expr := do jump t [← zeroValue ty feat]
    if accessSize ty == 1 then
      return ← indexAt n off (fun a one b => do
        let len ← oneLen one
        let (_,rest) ← ptrSplit v.reg a (← lenJoin len b)
        let (p,_) ← ptrSplit rest len b
        jump t [← scalar ty (← poolLoad v p one)]) oob
    cut n off (fun a b _ => do
      let (_,rest) ← ptrSplit v.reg a b
      takeBytes b (accessSize ty) (fun one _ bytes tail _ => do
        let (p,_) ← ptrSplit rest bytes tail
        let wide ← vr
        branch (.brPoolCastPod (unaligned ty) p bytes wide (← vr))
          (do jump t [← scalar ty (← poolLoad v wide one feat)]) oob) oob) oob

private def slice (v : Value) (off count : Nat) : M Value := do
  let [r] := v.ps | throw "missing slice pool"
  result roTy [] (fun t => do
    let n := v.vs[1]!
    let empty : M Expr := do
      let z ← zeroLen n
      let (p,_) ← ptrSplit v.reg z n
      jump t [view r p z v.q.pos[0]! v.q.pos[0]!]
    cut n off (fun a b m => do
      let (_,p) ← ptrSplit v.reg a b
      cut b count (fun u w h => do
        let (x,_) ← ptrSplit p u w
        jump t [view r x u m h]) (jump t [view r p b m v.q.pos[1]!])) empty) v.ps

private def free (b : Value) : M Unit := do
  let [base,init,spare] ← release b.cs | throw "expected owned buffer"
  let all ← joinMem (← ghostC (.dropMem init ·)) spare
  if b.ty == bufTy then mem (.freeCell b.reg base all)
  else
    let ptr ← vr
    let c ← cr
    ghost (.uncastMem ptr b.reg (some (all,c)))
    mem (.freeCell ptr base c)

private def reclaimTy (b : Value) (r : PoolVar) : C :=
  .reclaim (.var r) Verify.byte b.q.cells[0]! (.var b.q.pos[0]!) (.var b.q.pos[1]!) Verify.full

private def deposit (b : Value) : M Value := do
  let r ← freshPool
  let (p,_) ← ptrSplit b.reg b.vs[1]! b.vs[2]!
  let pc ← ghostC (.poolNew r · (.ro true))
  bindCap pc pc (poolTy (.var r))
  let [init] ← release [b.cs[1]!] | throw "missing initialized prefix"
  let d ← vr
  let ticket ← ghostC (.deposit d pc p init ·)
  let l := b.q.pos[0]!
  let m := b.q.pos[1]!
  bindCap ticket ticket (reclaimTy b r)
  localMap fun s => { s with clean := ⟨b,r,pc,ticket⟩ :: s.clean }
  return view (.var r) d b.vs[1]! l m

private def redeem (a : Cleanup) : M Unit := do
  let [pc,ticket] ← release [a.pool,a.ticket] | throw "missing cleanup"
  let dead ← ghostC (.poolDestroy pc ·)
  let init ← ghostC (.redeem dead ticket ·)
  ghost (.dropImm dead)
  let b := a.buf
  let some ct := b.ct[1]? | throw "missing deposited memory type"
  bindCap b.cs[1]! init ct
  free b

private def cleanup : M Unit := do
  for a in (← get).loc.clean do redeem a
  localMap fun l => { l with clean := [] }

/-- Isolate a singleton and retain the suffix pointer for a possible second split. -/
private def splitCell (p c stride a one z : Nat) : M (Nat × Nat × Nat × Nat × Nat) := do
  let len ← oneLen one
  let rem ← lenJoin len z
  let (_,q) ← ptrSplit p a rem stride
  let (r,tailPtr) ← ptrSplit q len z stride
  let (pre,tail) ← memSplit c a rem
  let (mid,post) ← memSplit tail len z
  return (r,tailPtr,pre,mid,post)

private def access (ty : FoTy) (b : Value) (off : Nat) (set : Option Nat) : M Value := do
  let scope := (← get).slice
  let ptr := if b.isSlice then scope else b
  let n := ptr.vs[1]!
  let idx := if b.isSlice then 0 else 1
  let w := width b.ty
  let s := w.byteWidth
  result ty (if set.isSome then b.cs else []) fun t => do
    indexAt n off (fun a one z => do
      let p ← if b.isSlice then pure ptr.reg else Prod.fst <$> ptrSplit b.reg n b.vs[2]! s
      let key := b.cs[idx]!
      let [c] ← release [key] | throw "missing mem"
      let (r,_,pre,mid,post) ← splitCell p c s a one z
      let v ← match set with
        | some x => do mem (.store r one mid [] none [x]); pure b
        | none => do scalar ty (← load r one mid)
      let some ct := b.ct[idx]? | throw "missing prefix type"
      bindCap key (← joinMem pre (← joinMem mid post)) ct
      jump t [v]) (do
        if set.isSome then jump t [b] else jump t [← scalar ty (← litW 0 w)])

/-- Both strict arms get the same suffix-relative index for the larger
position. Each arm splits only the initialized interval and rejoins it
before the continuation. Equality and either bounds miss keep it intact. -/
private def swapU64 (b : Value) (i j : Nat) : M Value := do
  let scope := (← get).slice
  let ptr := if b.isSlice then scope else b
  let n := ptr.vs[1]!
  let idx := if b.isSlice then 0 else 1
  let key := b.cs[idx]!
  let some ct := b.ct[idx]? | throw "missing swap interval type"
  discard <| region [] [] fun done => do
    let unchanged := jump done []
    let x ← vr
    let y ← vr
    branch (.brLt i n x) (do
      branch (.brLt j n y) (do
        let pre ← vr
        let one ← vr
        let post ← vr
        let rem ← vr
        let cmp := NarrowCond.brLtIdx x y n (← pos) (← pos) pre one post rem
        let exchange : M Expr := do
          let gap ← vr
          let other ← vr
          let endLen ← vr
          mem (.splitIdxPos gap other endLen (← pos) (← pos) rem post)
          let p ← if b.isSlice then pure ptr.reg else Prod.fst <$> ptrSplit b.reg n b.vs[2]! 8
          let [c] ← release [key] | throw "missing swap interval"
          let (lo,q,left,a,tail) ← splitCell p c 8 pre one post
          let (hi,_,between,d,right) ← splitCell q tail 8 gap other endLen
          let u ← load lo one a
          let v ← load hi other d
          mem (.store lo one a [] none [v])
          mem (.store hi other d [] none [u])
          let rest ← joinMem between (← joinMem d right)
          bindCap key (← joinMem left (← joinMem a rest)) ct
          jump done []
        return .branch cmp [← block exchange, ← block unchanged, ← block exchange]) unchanged)
      unchanged
  return b


private def clear (b : Value) : M Value := do
  let [base,init,spare] ← release b.cs | throw "expected owned buffer"
  let n ← lenJoin b.vs[1]! b.vs[2]!
  let z ← zeroLen n (width b.ty).byteWidth
  let c ← joinMem (← ghostC (.dropMem init ·)) spare
  let (a,d) ← memSplit c z n
  let l := b.q.pos[0]!
  track (buffer b.ty b.reg z n base (← ghostC (.emptyMem true a ·)) d b.q.cells[0]! l l b.q.pos[2]!)

private def truncateVec (b : Value) (n : Nat) : M Value := do
  result b.ty b.cs fun t =>
    cut b.vs[1]! n (fun keep excess m => do
      let [base,init,spare] ← release b.cs | throw "expected vector"
      let (pre,tail) ← memSplit init keep excess
      let rest ← joinMem (← ghostC (.dropMem tail ·)) spare
      let next ← track (buffer b.ty b.reg keep (← lenJoin excess b.vs[2]!) base pre rest
        b.q.cells[0]! b.q.pos[0]! m b.q.pos[2]!)
      jump t [next]) (jump t [b])

private def pushVec (b : Value) (x : Nat) : M Value := do
  result b.ty b.cs fun t => do
    let m ← pos
    let one ← vr
    let tail ← vr
    let stride := (width b.ty).byteWidth
    let n := b.vs[1]!
    let s := b.vs[2]!
    branch (.brUnconsLen s m (← vr) one tail) (jump t [b]) (do
      let len ← oneLen one
      let (_,dst) ← ptrSplit b.reg n s stride
      let (p,_) ← ptrSplit dst len tail stride
      let [base,init,spare] ← release b.cs | throw "expected vector"
      let (first,rest) ← memSplit spare len tail
      let pre ← joinMem init (← put p one first x)
      let next ← track (buffer b.ty b.reg (← lenJoin n len) tail base pre rest
        b.q.cells[0]! b.q.pos[0]! m b.q.pos[2]!)
      jump t [next])

private def cast (e : E) (p al n c : Nat) : M (Nat × Nat) := do
  let x ← vr
  let y ← ghostC (.castMem e x p al n c ·)
  return (x,y)

private def uncast (p c : Nat) : M Nat := do
  let q ← vr
  ghostC fun d => .uncastMem q p (some (c,d))

private def appendWordSingle (b x : Value) (feat : Option Nat := none) : M Value := do
  result bufTy b.cs fun t => do
    let n := b.vs[1]!
    let s := b.vs[2]!
    takeBytes s (accessSize x.ty) (fun one len bytes tail m => do
      let (_,dst) ← ptrSplit b.reg n s
      let (p,_) ← ptrSplit dst bytes tail
      let write := fun (al : Option Nat) => do
        let [base,init,spare] ← release b.cs | throw "expected buffer"
        let (a,d) ← memSplit spare bytes tail
        let written ← match al with
          | none => put p one a x.reg
          | some proof => do
            let (q,c) ← cast (unaligned x.ty) p proof len a
            uncast q (← put q one c x.reg feat)
        let v ← track (buffer b.ty b.reg (← lenJoin n bytes) tail base (← joinMem init written)
          d b.q.cells[0]! b.q.pos[0]! m b.q.pos[2]!)
        jump t [v]
      if accessSize x.ty == 1 then return ← write none
      let al ← vr
      branch (.brAligned p 1 al) (write (some al)) (jump t [b])) (jump t [b])

private def appendWord (b x : Value) (feat : Option Nat := none) : M Value := do
  if (← isW32) && x.ty == .scalar .u64 then
    return ← result bufTy b.cs fun t => do
      let ok ← alu .le (← lit 8) (← toWord b.vs[2]!)
      test ok (do
        let b1 ← appendWordSingle b (← scalar (.scalar .u32) x.vs[0]!) feat
        let b2 ← appendWordSingle b1 (← scalar (.scalar .u32) x.vs[1]!) feat
        jump t [b2]) (jump t [b])
  appendWordSingle b x feat

private def readAfterCut (b : Value) (a z : Nat) (ty : FoTy) (feat : Option Nat)
    (yes : Nat → M Expr) (miss : M Expr) : M Expr := do
  let (p,_) ← ptrSplit b.reg b.vs[1]! b.vs[2]!
  let (_,src) ← ptrSplit p a z
  takeBytes z (accessSize ty) (fun one len bytes tail _ => do
    let (r,_) ← ptrSplit src bytes tail
    let al ← vr
    branch (.brAligned r 1 al) (do
      let key := b.cs[1]!
      let [init] ← release [key] | throw "missing prefix"
      let (pre,rest) ← memSplit init a z
      let (piece,post) ← memSplit rest bytes tail
      let (q,c) ← cast (unaligned ty) r al len piece
      let x ← load q one c feat
      let out ← joinMem pre (← joinMem (← uncast q c) post)
      let some ct := b.ct[1]? | throw "missing prefix type"
      bindCap key out ct
      yes x) miss) miss

private def readWideCellGroup (k : Nat) (elemTy resTy : FoTy) (b : Value) (off : Nat)
    (feat : Option Nat := none) : M Value := do
  let s := accessSize elemTy
  let total := k * s
  result resTy [] fun t => do
    let oob : M Expr := do
      let z ← zeroValue elemTy feat
      jump t [← packVecGroup resTy (List.replicate k z)]
    cut b.vs[1]! off (fun a z _ => do
      let (p,_) ← ptrSplit b.reg b.vs[1]! b.vs[2]!
      let (_,src) ← ptrSplit p a z
      takeBytes z total (fun _ _ allBytes tail _ => do
        let (chunk,_) ← ptrSplit src allBytes tail
        let key := b.cs[1]!
        let some ct := b.ct[1]? | throw "missing prefix type"
        let [init] ← release [key] | throw "missing prefix"
        let (pre,rest) ← memSplit init a z
        let (chunkMem,post) ← memSplit rest allBytes tail
        let finish (cMem : Nat) (kBody : M Expr) : M Expr := do
          let out ← joinMem pre (← joinMem cMem post)
          bindCap key out ct
          kBody
        let rec go : Nat → Nat → Nat → Nat → List Value →
            (Nat → List Value → M Expr) → (Nat → M Expr) → M Expr
          | 0, _, _, cMem, acc, ok, _ => ok cMem acc.reverse
          | m+1, curPtr, curBytes, cMem, acc, ok, err =>
            takeBytes curBytes s (fun one len piece remBytes _ => do
              let (r, nextPtr) ← ptrSplit curPtr piece remBytes
              let al ← vr
              branch (.brAligned r 1 al) (do
                let (pieceMem, remMem) ← memSplit cMem piece remBytes
                let (q, c) ← cast (unaligned elemTy) r al len pieceMem
                let x ← load q one c feat
                let pieceMem' ← uncast q c
                go m nextPtr remBytes remMem ((← scalar elemTy x) :: acc)
                  (fun remMem' vals => do ok (← joinMem pieceMem' remMem') vals)
                  (fun remMem' => do err (← joinMem pieceMem' remMem')))
                (err cMem)) (err cMem)
        go k chunk allBytes chunkMem []
          (fun cMem vals => finish cMem (do jump t [← packVecGroup resTy vals]))
          (fun cMem => finish cMem oob)) oob) oob

private def readWideCellSingle (ty : FoTy) (b : Value) (off : Nat) (feat : Option Nat := none) : M Value := do
  result ty [] fun t => do
    let miss : M Expr := do jump t [← zeroValue ty feat]
    cut b.vs[1]! off (fun a z _ =>
      readAfterCut b a z ty feat (fun x => do jump t [← scalar ty x]) miss) miss

private def readWideCell (ty : FoTy) (b : Value) (off : Nat) (feat : Option Nat := none) : M Value := do
  if (← isW32) && ty == .scalar .u64 then
    return ← result ty [] fun t => do
      let miss : M Expr := do jump t [← zeroValue ty feat]
      cut b.vs[1]! off (fun _ z _ => do
        test (← alu .le (← lit 8) (← toWord z)) (do
          let lo ← readWideCellSingle (.scalar .u32) b off feat
          let hi ← readWideCellSingle (.scalar .u32) b (← alu .add off (← lit 4)) feat
          jump t [u64Pair lo.reg hi.reg]) miss) miss
  readWideCellSingle ty b off feat

/-- Cut in element units before changing the view. The empty byte suffix
identifies the end of one vector with the end of the UInt16 slice. The
original alignment and element length witness the inverse change of view. -/
private def block16 (ty : FoTy) (b : Value) (off : Nat) (write feat : Option Nat) : M Value := do
  let k := accessSize ty
  result (if write.isSome then b.ty else ty) (if write.isSome then b.cs else []) fun t => do
    let miss : M Expr := do
      if write.isSome then jump t [b] else jump t [← zeroValue ty feat]
    let n := b.vs[1]!
    cut n off (fun a z _ => do
      cut z (← lit (k / 2)) (fun len tail _ => do
        let (p,_) ← ptrSplit b.reg n b.vs[2]! 2
        let (_,rest) ← ptrSplit p a z 2
        let (ptr,_) ← ptrSplit rest len tail 2
        let al ← vr
        branch (.brAligned ptr 2 al) (do
          let bytes ← memV (.lenBytes · 2 len)
          takeBytes bytes k (fun one _ _ extra _ => do
            let eq ← vr
            branch (.brUnconsLen extra (← pos) eq (← vr) (← vr)) (do
              let single ← vr
              ghost (.castPosVal single eq one false)
              let weak ← vr
              ghost (.alignWeaken weak al 1)
              let key := b.cs[1]!
              let [init] ← release [key] | throw "missing UInt16 storage"
              let (pre,rest) ← memSplit init a z
              let (piece,post) ← memSplit rest len tail
              let raw ← vr
              let cap ← ghostC fun c => .uncastMem raw ptr (some (piece,c))
              let (q,c) ← cast (unaligned ty) raw weak (← oneLen single) cap
              let out ← match write with
                | some x => do mem (.store q single c [] (← feat.mapM findCap) [x]); pure b
                | none => do scalar ty (← load q single c feat)
              let (_,restored) ← cast (elem .u16) raw al len (← uncast q c)
              let some ct := b.ct[1]? | throw "missing UInt16 range"
              bindCap key (← joinMem pre (← joinMem restored post)) ct
              jump t [out]) miss) miss) miss) miss) miss

/-- Fill exactly [l,h). The loop quantifies only the advancing midpoint.
On the empty edge the equality witness identifies it with h. -/
private def fillRange (w : IntWidth) (cellId l h p n cap x : Nat) : M Nat := do
  let e := elem w
  let stride := w.byteWidth
  let full := fun a b => CapTy.mem e cellId (.var a) (.var b) Verify.full
  let dst : Value := { cs := [← cr], ct := [full l h] }
  let _ ← region [dst] [cap] fun done => do
    let [c] ← release [cap] | throw "missing uninitialized range"
    let z ← zeroLen n stride
    let (a,b) ← memSplit c z n
    let init ← ghostC (.emptyMem true a ·)
    let m ← pos
    let pre ← vr
    let tail ← vr
    let state : Value := {
      q := {pos := [m]}, vs := [pre,tail], cs := [← cr,← cr]
      vt := [.len stride (.var l) (.var m), .len stride (.var m) (.var h)]
      ct := [full l m, .mem e cellId (.var m) (.var h) .uninit] }
    let t ← target [state] []
    let frame ← t.frame.mapM fun v => findCap v.key
    enter t
    let eq ← vr
    let next ← pos
    let one ← vr
    let rest ← vr
    let body ← block do
      branch (.brUnconsLen tail next eq one rest) (do
        let empty ← ghostC (.castPosCap eq true state.cs[1]! ·)
        let whole ← joinMem state.cs[0]! (← ghostC (.emptyMem true empty ·))
        let out ← ghostC (.castPosCap eq false whole ·)
        jump done [← track { dst with cs := [out] }]) (do
        let len ← oneLen one
        let (_,q) ← ptrSplit p pre tail stride
        let (r,_) ← ptrSplit q len rest stride
        let (u,v) ← memSplit state.cs[1]! len rest
        let filled ← joinMem state.cs[0]! (← put r one u x)
        let acc ← lenJoin pre len
        return .contLoop [acc,rest] (filled :: v :: t.frame.map Binding.id)
          {pos := [(m,.var next)]})
    return .loop [z,n] (init :: b :: frame) {pos := [(m,.var l)]} t.vals t.caps t.q body
  return dst.cs[0]!

/-- For LinBuf the second length is spare capacity. Only the first
interval is dropped and filled, exactly as for a fixed-size table. -/
private def fillBuffer (b : Value) (x : Nat) : M Value := do
  let key := b.cs[1]!
  let [c] ← release [key] | throw "missing array"
  let u ← ghostC (.dropMem c ·)
  let w := width b.ty
  let (p,_) ← ptrSplit b.reg b.vs[1]! b.vs[2]! w.byteWidth
  let l := b.q.pos[0]!
  let h := b.q.pos[1]!
  let a := b.q.cells[0]!
  bindCap u u (.mem (elem w) a (.var l) (.var h) .uninit)
  let out ← fillRange w a l h p b.vs[1]! u x
  return { b with cs := [b.cs[0]!,out,b.cs[2]!] }

private def allocate (ty : FoTy) (n : Nat) (yes : Value → M Expr) (no : M Expr) : M Expr := do
  let w := width ty
  let s := w.byteWidth
  let al ← lit s
  let size ← if s == 1 then pure n else do
    let valid ← alu .le n (← lit ((← wordMax)/s))
    alu .mul (← alu .mul n al) valid
  let nz ← vr
  branch (.brNz size nz) (do
    let c ← cell
    let l ← pos
    let h ← pos
    let bytes ← vr
    let ptr ← vr
    let proof ← vr
    let raw ← cr
    let base ← cr
    branch (.brAllocCell nz al s c l h bytes ptr proof raw base) (do
      if s == 1 then
        let z ← zeroLen bytes
        let (a,b) ← memSplit raw z bytes
        return ← yes (← track (buffer ty ptr z bytes base (← ghostC (.emptyMem true a ·)) b c l l h))
      let len ← vr
      branch (.brDivLen bytes s len) (do
        let (p,u) ← cast (elem w) ptr proof len raw
        if ty matches .handle .linU32Vec | .handle .linU64Vec then
          let z ← zeroLen len s
          let (a,b) ← memSplit u z len
          return ← yes (← track (buffer ty p z len base (← ghostC (.emptyMem true a ·)) b c l l h))
        bindCap base base (.base c (.var l) (.var h))
        bindCap u u (.mem (elem w) c (.var l) (.var h) .uninit)
        let out ← fillRange w c l h p len u (← litW 0 w)
        let z ← memV (.zeroLen · s len true)
        let [a,b] ← release [base,out] | throw "missing array"
        let (d,f) ← memSplit b len z
        yes (← track (buffer ty p len z a d (← ghostC (.emptyMem false f ·)) c l h h)))
        (do mem (.freeCell ptr base raw); no)) no) no

/-- Allocate exactly eight aligned bytes. Narrow the byte length to one
word and transport its witness across the empty suffix. -/
private def allocCounter (ty : FoTy) (init : Nat) : M Value := do
  result ty [] fun done => do
    let fail : M Expr := do jump done [← construct ty 0 []]
    let size ← lit 8
    let nz ← vr
    branch (.brNz size nz) (do
      let c ← cell
      let l ← pos
      let h ← pos
      let bytes ← vr
      let ptr ← vr
      let proof ← vr
      let raw ← cr
      let base ← cr
      branch (.brAllocCell nz size 8 c l h bytes ptr proof raw base) (do
        let discardCell : M Expr := do
          mem (.freeCell ptr base raw)
          fail
        let one ← vr
        let tail ← vr
        branch (.brTakeBytes bytes 8 (← pos) one tail) (do
          let eq ← vr
          branch (.brUnconsLen tail (← pos) eq (← vr) (← vr)) (do
            let witness ← vr
            ghost (.castPosVal witness eq one false)
            let (p,u) ← cast (elem .u64) ptr proof (← oneLen witness) raw
            let full ← put p witness u init
            let atom ← ghostC (.promoteAtomic p witness full none ·)
            let k ← track (counter p witness c l h atom .one (some base))
            jump done [← construct ty 1 [k]]) discardCell) discardCell) fail) fail

private def freeCounter (k : Value) : M Unit := do
  let [.base ..,.atomic _ _ _ _ q] := k.ct | throw "cannot free fractional SharedCounter"
  unless q == .one do throw "cannot free fractional SharedCounter"
  let [base,atom] ← release k.cs | throw "missing counter authority"
  let full ← ghostC (.demoteAtomic k.reg k.vs[1]! atom none ·)
  let ptr ← vr
  let u ← ghostC (.dropMem full ·)
  let raw ← ghostC fun d => .uncastMem ptr k.reg (some (u,d))
  mem (.freeCell ptr base raw)

private def expandCounter (k : Value) : M Value := do
  if !k.fractional then return k
  unless k.ty == counterTy do throw "unpack the threaded counter before passing it to a worker"
  return { (← get).shared with cs := k.cs }

private def fetchAdd (ty : FoTy) (k : Value) (delta : Nat) : M Value := do
  let ptr ← expandCounter k
  let atom ← findCap ptr.cs.getLast!
  let sync ← findCap (← authority (.effect .sync))
  let old ← vr
  emit (.step (.effect (.atomicRmw .add .u64 .relaxed .system ptr.reg ptr.vs[1]!
    delta (some old) atom sync)) ·)
  construct ty 0 [k,← word old]

private def allocOption (ty kind : FoTy) (n : Nat) : M Value := do
  result ty [] fun done =>
    allocate kind n (fun v => do jump done [← construct ty 1 [v]])
      (do jump done [← construct ty 0 []])

/-- The non-overlapping sources shrink in lockstep with the destination.
A history window keeps its length by admitting each newly written piece. -/
private inductive CopySource where
  | pool (src : Value)
  | cell (src : Value)
  | history
  | pattern
  | rotate (indices : Nat)

private structure CopyRange where
  buf : Value
  stop : Nat
  source : CopySource

private def fullRange (w : IntWidth) (c l h : Nat) : C := .mem (elem w) c (.var l) (.var h) Verify.full
private def fullBytes := fullRange .u8

/-- Only the advancing positions are existential. The base, unused spare,
and both outer endpoints stay in the frame. For history, the initialized
prefix is split at the read cursor into past bytes and a readable window. -/
private def copyPorts (r : CopyRange) : M (List Value) := do
  let w := width r.buf.ty
  let c := r.buf.q.cells[0]!
  let l := r.buf.q.pos[0]!
  let m ← pos
  let i ← pos
  let past := match r.source with | .history => i | _ => m
  let dst : Value := {
    vs := [← vr,← vr], cs := [← cr,← cr], q := {pos := [m]}
    vt := [.ptr (elem w) (.cell c) (.var m) (.var r.stop), .len w.byteWidth (.var m) (.var r.stop)]
    ct := [fullRange w c l past, .mem (elem w) c (.var m) (.var r.stop) .uninit] }
  let src ← match r.source with
    | .pattern => fresh (← wordTyM)
    | .rotate _ => fresh .simd128
    | .pool v => do
      let h := v.q.pos[1]!
      let [pool] := v.ps | throw "missing copy pool"
      pure { vs := [← vr,← vr], q := {pos := [i]}
             vt := [.ptr (elem w) (.pool pool) (.var i) (.var h), .len w.byteWidth (.var i) (.var h)] }
    | .cell v => do
      let a := v.q.cells[0]!
      let h := v.q.pos[1]!
      pure { vs := [← vr,← vr], cs := [← cr,← cr], q := {pos := [i]}
             vt := [.ptr (elem w) (.cell a) (.var i) (.var h), .len w.byteWidth (.var i) (.var h)]
             ct := [fullRange w a v.q.pos[0]! i, fullRange w a i h] }
    | .history => do
      pure { vs := [← vr,← vr], cs := [← cr], q := {pos := [i]}
             vt := [.ptr (elem w) (.cell c) (.var i) (.var m), .len w.byteWidth (.var i) (.var m)]
             ct := [fullRange w c i m] }
  return [dst,src]

private structure Piece where
  ptr : Nat
  rest : Nat
  one : Nat
  len : Nat
  bytes : Nat
  tail : Nat
  next : Nat

private def splitPiece (stride : Nat) (v : Value) (yes : Piece → M Expr) (one len bytes tail next : Nat) :
    M Expr := do
  let (p,q) ← ptrSplit v.reg bytes tail stride
  yes ⟨p,q,one,len,bytes,tail,next⟩

private def takeWide (ty : FoTy) (v : Value) (yes : Piece → M Expr) (short : M Expr) :=
  takeBytes v.vs[1]! (accessSize ty) (splitPiece 1 v yes) short

private def takeElem (stride : Nat) (v : Value) (yes : Piece → M Expr) (empty : Nat → M Expr) : M Expr := do
  let eq ← vr
  let m ← pos
  let one ← vr
  let tail ← vr
  branch (.brUnconsLen v.vs[1]! m eq one tail) (empty eq) (do
    let len ← oneLen one
    splitPiece stride v yes one len len tail m)

/-- Read before writing. All narrowing branches precede the linear splits.
Keep the filled piece separate from the past, spare and unread source until
the caller decides how much of it belongs to the logical result. -/
private def copyPiece (r : CopyRange) (dst src : Value) (ty : FoTy) (d : Piece)
    (commit : Nat → Nat → Nat → Value → M Expr) (short : M Expr)
    (feat : Option Nat := none) : M Expr := do
  let wide := decide (accessSize ty > 1)
  let write := fun (al : Option Nat) (x : Nat) => do
    let (u,rest) ← memSplit dst.cs[1]! d.bytes d.tail
    let filled ← match al with
      | none => put d.ptr d.one u x feat
      | some a => do
        let (p,c) ← cast (unaligned ty) d.ptr a d.len u
        uncast p (← put p d.one c x feat)
    pure (filled,rest)
  let step := fun (al : Option Nat) => do
    if let .rotate _ := r.source then
      let (filled,rest) ← write al src.reg
      return ← commit dst.cs[0]! filled rest src
    if let .pattern := r.source then
      -- A whole word preserves the phase. At most seven byte steps remain.
      let x ← if wide then pure src.reg else trunc .u8 src.reg
      let next ← if wide then pure src.reg else do alu .shr src.reg (← lit 8)
      let (filled,rest) ← write al x
      return ← commit dst.cs[0]! filled rest (← word next)
    let consume := fun (s : Piece) => do
      let next : Value := { vs := [s.rest,s.tail], q := {pos := [s.next]} }
      if let .pool v := r.source then
        let read := fun p => do
          let (filled,rest) ← write al (← poolLoad v p s.one feat)
          commit dst.cs[0]! filled rest next
        if !wide then return ← read s.ptr
        let p ← vr
        return ← branch (.brPoolCastPod (unaligned ty) s.ptr s.bytes p (← vr)) (read p) short
      let read := fun (proof : Option Nat) => do
        let (piece,tail) ← memSplit src.cs.getLast! s.bytes s.tail
        let (x,used) ← match proof with
          | none => do pure (← load s.ptr s.one piece feat, piece)
          | some a => do
            let (p,c) ← cast (unaligned ty) s.ptr a s.len piece
            pure (← load p s.one c feat, ← uncast p c)
        let (filled,rest) ← write al x
        if let .history := r.source then
          return ← commit (← joinMem dst.cs[0]! used) filled rest {next with cs := [tail]}
        commit dst.cs[0]! filled rest {next with cs := [← joinMem src.cs[0]! used,tail]}
      if !wide then return ← read none
      let a ← vr
      branch (.brAligned s.ptr 1 a) (read (some a)) short
    if wide then takeWide ty src consume short else takeElem (width r.buf.ty).byteWidth src consume (fun _ => short)
  if !wide then return ← step none
  let a ← vr
  branch (.brAligned d.ptr 1 a) (step (some a)) short

/-- Extend the sliding window with the newly initialized piece before the next
read. At distance equal to the step size the unread tail can be empty. -/
private def advancePiece (r : CopyRange) (d : Piece) (past filled spare : Nat) (src : Value) :
    M (Value × Value) := do
  let dst : Value := { vs := [d.rest,d.tail], cs := [past,spare], q := {pos := [d.next]} }
  if let .history := r.source then
    let ptr ← memV (.ptrJoin · src.reg d.ptr)
    let len ← lenJoin src.vs[1]! d.bytes
    return (dst, {src with vs := [ptr,len], cs := [← joinMem src.cs[0]! filled]})
  let next ← match r.source with
    | .rotate indices => do
      scalar .simd128 (← op (.simd (.permute .v128)) [src.reg,indices])
    | _ => pure src
  return ({dst with cs := [← joinMem past filled,spare]}, next)

private def copyStep (r : CopyRange) (t : Target) (dst src : Value)
    (ty : FoTy) (d : Piece) (short : M Expr) : M Expr := do
  copyPiece r dst src ty d (fun past filled spare next => do
    let (dst',src') ← advancePiece r d past filled spare next
    return .contLoop (dst'.vs ++ src'.vs) (dst'.cs ++ src'.cs ++ t.frame.map Binding.id)
      (witnesses t.q (dst'.q.append src'.q))) short

private def copyLoop (r : CopyRange) (dst src : Value) (wideGuard : Option Nat) (done : Target)
    (out : Value) : M Expr := do
  let stage := fun (start : List Value) (ty : FoTy) => do
    region (← copyPorts r) (keys start) fun tail => do
      let words : M Expr := do
        loopWith start (← copyPorts r) fun t args => do
          let short := jump tail args
          takeWide ty args[0]! (fun d => copyStep r t args[0]! args[1]! ty d short) short
      match wideGuard with
      | some guardReg => test guardReg words (jump tail start)
      | none => words
  let start := [dst,src]
  let cursors ← if r.buf.ty != bufTy then pure start else do
    let rest ← if !(← isW32) && (r.source matches .pool _ | .cell _) then stage start .simd128 else pure start
    stage rest (← wordTyM)
  loopWith cursors (← copyPorts r) fun t args => do
    let dst := args[0]!
    let src := args[1]!
    -- A nonempty destination implies a nonempty source (equal remainders
    -- or a positive history distance). As for .unreachable, no normal exit.
    let impossible := loop [] fun j _ => again j []
    takeElem (width r.buf.ty).byteWidth dst (fun d => copyStep r t dst src (.scalar .u8) d impossible) fun eq => do
      let mut init := dst.cs[0]!
      match r.source with
      | .history => init ← joinMem init src.cs[0]!
      | .cell b =>
        let restored ← joinMem src.cs[0]! src.cs[1]!
        let some ct := b.ct[1]? | throw "missing reserve source"
        bindCap b.cs[1]! restored ct
      | _ => pure ()
      let empty ← ghostC (.castPosCap eq true dst.cs[1]! ·)
      let whole ← joinMem init (← ghostC (.emptyMem true empty ·))
      let full ← ghostC (.castPosCap eq false whole ·)
      jump done [← track {out with cs := [full]}]

/-- Cut exactly once. The result port demands a full prefix through stop,
so no path can expose bytes beyond the last put. -/
private def copyInto (b : Value) (count : Nat)
    (run : Value → Nat → Target → Value → M Expr) : M Value := do
  let w := width b.ty
  result b.ty b.cs fun t => do
    let [l,m,h] := b.q.pos | throw "expected buffer positions"
    let c := b.q.cells[0]!
    let n := b.vs[1]!
    let s := b.vs[2]!
    cut s count (fun size rest stop => do
      let (_,spare) ← ptrSplit b.reg n s w.byteWidth
      let (p,_) ← ptrSplit spare size rest w.byteWidth
      let [raw] ← release [b.cs[2]!] | throw "missing spare"
      let (u,v) ← memSplit raw size rest
      bindCap u u (.mem (elem w) c (.var m) (.var stop) .uninit)
      bindCap v v (.mem (elem w) c (.var stop) (.var h) .uninit)
      let dst : Value := { vs := [p,size], cs := [b.cs[1]!,u], q := {pos := [m]} }
      let out : Value := { cs := [← cr], ct := [fullRange w c l stop] }
      discard <| region [out] dst.cs fun done => run dst stop done out
      let [base,init,tail] ← release [b.cs[0]!,out.cs[0]!,v] | throw "missing copy result"
      jump t [← track (buffer b.ty b.reg (← lenJoin n size) rest base init tail c l stop h)])
      (jump t [b])

private def copyFromRo (b src : Value) (off count : Nat) : M Value := do
  let [pool] := src.ps | throw "missing copy pool"
  result bufTy b.cs fun t => do
    let miss := jump t [b]
    cut src.vs[1]! off (fun a z i => do
      let (_,p) ← ptrSplit src.reg a z
      cut z count (fun n rest h => do
        let (q,_) ← ptrSplit p n rest
        let v := view pool q n i h
        let next ← copyInto b count fun dst stop done out => do
          let start : Value := { vs := v.vs, q := {pos := [i]} }
          copyLoop ⟨b,stop,.pool v⟩ dst start none done out
        jump t [next]) miss) miss

/-- Reallocation copies the entire initialized slice, which already has
the requested length. Keep the old base and spare for free. -/
private def copyCell (b src : Value) (count : Nat) : M Value := do
  copyInto b count fun dst stop done out => do
    let w := width b.ty
    let n := src.vs[1]!
    let (p,_) ← ptrSplit src.reg n src.vs[2]! w.byteWidth
    let [init] ← release [src.cs[1]!] | throw "missing reserve source"
    let (pre,rem) ← memSplit init (← zeroLen n w.byteWidth) n
    let l := src.q.pos[0]!
    let c := src.q.cells[0]!
    let start ← track {
      vs := [p,n], cs := [pre,rem], q := {pos := [l]}
      ct := [fullRange w c l l, fullRange w c l src.q.pos[1]!] }
    copyLoop ⟨b,stop,.cell src⟩ dst start none done out

private def broadcast (b : Value) (a z one two : Nat) : M Value := do
  let w32 ← isW32
  result (← wordTyM) [] fun t => do
    let miss : M Expr := do jump t [← word (← lit 0)]
    let repeatLow := fun (w : ScalarTy) (factor : Nat) =>
      readAfterCut b a z (.scalar w) none (fun x => do
        jump t [← word (← alu .mul (← toWord x) (← lit factor))]) miss
    test one (repeatLow .u8 (if w32 then 0x01010101 else 0x0101010101010101))
      (test two (repeatLow .u16 (if w32 then 0x00010001 else 0x0001000100010001))
        (readAfterCut b a z (.scalar .u32) none (fun v => do
          let x ← toWord v
          if w32 then jump t [← word x]
          else jump t [← word (← alu .or x (← alu .shl x (← lit 32)))]) miss))

private def withPattern (b : Value) (a z dist : Nat) (yes : Value → M Expr) (no : M Expr) :
    M Expr := do
  let one ← alu .eq dist (← lit 1)
  let two ← alu .eq dist (← lit 2)
  let four ← alu .eq dist (← lit 4)
  test (← alu .or one (← alu .or two four)) (do yes (← broadcast b a z one two)) no

private def historyWindow (b dst : Value) (a z i : Nat) : M (Value × Value) := do
  let (p,_) ← ptrSplit b.reg b.vs[1]! b.vs[2]!
  let (_,window) ← ptrSplit p a z
  let [init] ← release [b.cs[1]!] | throw "missing history"
  let (past,rem) ← memSplit init a z
  let c := b.q.cells[0]!
  bindCap past past (fullBytes c b.q.pos[0]! i)
  bindCap rem rem (fullBytes c i b.q.pos[1]!)
  let dst := {dst with cs := [past,dst.cs[1]!]}
  let src : Value := { vs := [window,z], cs := [rem], q := {pos := [i]} }
  return (dst,src)

private def extendExact (b : Value) (dist count : Nat) : M Value := do
  result bufTy b.cs fun t => do
    let n := b.vs[1]!
    let off ← alu .sub (← toWord n) dist
    let miss := jump t [b]
    -- For unsigned subtraction, off ≤ n iff dist ≤ n, even on wraparound.
    test dist (cut n off (fun a z i => do
      let next ← copyInto b count fun dst stop done out => do
        withPattern b a z dist (fun bits =>
          copyLoop ⟨b,stop,.pattern⟩ dst bits none done out) (do
          let (dst,src) ← historyWindow b dst a z i
          let wide ← alu .le (← lit (← wordBytes)) dist
          copyLoop ⟨b,stop,.history⟩ dst src (some wide) done out)
      jump t [next]) miss) miss

/-- The destination spans all spare bytes. Each continuing step decreases
both spare and remaining by `accessSize stepTy`. Only the last piece can cross
the logical end, and its excess is forgotten before the buffer leaves this region. -/
private def overwriteStep (stepTy : FoTy) (feat : Option Nat) (r : CopyRange)
    (done slow : Target) (dst src : Value) (n left : Nat)
    (more : Value → Value → Nat → Nat → M Expr) : M Expr := do
  let b := r.buf
  let sz := accessSize stepTy
  let pack := fun (len spare init tail mid : Nat) => do
    let base ← findCap b.cs[0]!
    track (buffer bufTy b.reg len spare base init tail b.q.cells[0]! b.q.pos[0]! mid r.stop)
  let prefixCap := fun (past : Nat) (unread : Value) => do
    if let .history := r.source then joinMem past unread.cs[0]! else pure past
  -- Narrow before splitting either capability. A miss can resume the
  -- exact copy with the entire current buffer and the outstanding count.
  let short : M Expr := do
    let init ← prefixCap dst.cs[0]! src
    let cur ← pack n dst.vs[1]! init dst.cs[1]! dst.q.pos[0]!
    jump slow [cur,← word left]
  takeWide stepTy dst (fun d => do
    copyPiece r dst src stepTy d (fun past filled rest unread => do
      cut d.bytes left (fun keep excess stop => do
        let (used,slack) ← memSplit filled keep excess
        let init ← joinMem (← prefixCap past unread) used
        let tail ← joinMem (← ghostC (.dropMem slack ·)) rest
        let out ← pack (← lenJoin n keep) (← lenJoin excess d.tail) init tail stop
        jump done [out]) (do
        let (dst',src') ← advancePiece r d past filled rest unread
        more dst' src' (← lenJoin n d.bytes) (← alu .sub left (← lit sz)))) short feat) short

/-- Write `k` consecutive 8-byte `u64` history chunks (overlapping safely whenever
`dist ≥ 8`) before checking `left ≤ 8 * k` once at the end. Eliminates both
`dist ≥ 16` and per-chunk `count ≤ 16` branch mispredictions on hot LZ77 copies. -/
private def overwriteWordBatch (k : Nat) (r : CopyRange) (done slow : Target)
    (dst src : Value) (n left : Nat)
    (more : Value → Value → Nat → Nat → M Expr) : M Expr := do
  let b := r.buf
  let pack := fun (len spare init tail mid : Nat) => do
    let base ← findCap b.cs[0]!
    track (buffer bufTy b.reg len spare base init tail b.q.cells[0]! b.q.pos[0]! mid r.stop)
  let finishOrContinue := fun (d s : Value) (writtenLen : Nat) (cont : M Expr) => do
    cut writtenLen left (fun keep excess stop => do
      let allInit ← joinMem d.cs[0]! s.cs[0]!
      let newLen ← lenJoin n keep
      let (init,slack) ← memSplit allInit newLen excess
      let tail ← joinMem (← ghostC (.dropMem slack ·)) d.cs[1]!
      let out ← pack newLen (← lenJoin excess d.vs[1]!) init tail stop
      jump done [out]) cont
  let wb ← wordBytes
  let wty ← wordTyM
  let rec go (rem : Nat) (d s : Value) (written : Option (Nat × Nat)) : M Expr := do
    let short : M Expr :=
      match written with
      | none => do
        let init ← joinMem d.cs[0]! s.cs[0]!
        let cur ← pack n d.vs[1]! init d.cs[1]! d.q.pos[0]!
        jump slow [cur,← word left]
      | some (wLen, wBytes) =>
        finishOrContinue d s wLen (do
          let allInit ← joinMem d.cs[0]! s.cs[0]!
          let cur ← pack (← lenJoin n wLen) d.vs[1]! allInit d.cs[1]! d.q.pos[0]!
          jump slow [cur,← word (← alu .sub left (← lit wBytes))])
    match rem with
    | 0 =>
      let some (wLen, wBytes) := written | throw "empty word batch"
      finishOrContinue d s wLen (more d s (← lenJoin n wLen) (← alu .sub left (← lit wBytes)))
    | rem' + 1 =>
      takeWide wty d (fun piece => do
        copyPiece r d s wty piece (fun past filled rest unread => do
          let (d',s') ← advancePiece r piece past filled rest unread
          let written' ← match written with
            | none => pure (some (piece.bytes, wb))
            | some (wLen, wBytes) => pure (some (← lenJoin wLen piece.bytes, wBytes + wb))
          go rem' d' s' written') short) short
  let short0 : M Expr := do
    let init ← joinMem dst.cs[0]! src.cs[0]!
    let cur ← pack n dst.vs[1]! init dst.cs[1]! dst.q.pos[0]!
    jump slow [cur,← word left]
  test (← alu .le (← lit (wb * k)) (← toWord dst.vs[1]!)) (go k dst src none) short0

/-- Peel one `5 × 8B = 40B` batch, then iterate 40 bytes per step for long matches. -/
private def overwriteMatchBatch (k : Nat) (r : CopyRange) (done slow : Target)
    (dst src : Value) (count : Nat) : M Expr := do
  let [past,spare] ← release dst.cs | throw "missing match destination"
  let dst := {dst with cs := [past,spare]}
  let src := {src with cs := ← release src.cs}
  let step := overwriteWordBatch k r done slow
  step dst src r.buf.vs[1]! count fun d s n left => do
    let [dst,src] ← copyPorts r | throw "missing match ports"
    let len : Value := {vs := [← vr], vt := [.len 1 (.var r.buf.q.pos[0]!) (.var dst.q.pos[0]!)]}
    let rem ← fresh (← wordTyM)
    let t ← target [dst,src,len,rem] []
    let frame ← t.frame.mapM fun v => findCap v.key
    let body ← block do
      enter t
      step dst src len.reg rem.reg fun next window pre remaining => do
        return .contLoop (next.vs ++ window.vs ++ [pre,remaining])
          (next.cs ++ window.cs ++ t.frame.map Binding.id) (witnesses t.q (next.q.append window.q))
    return .loop (d.vs ++ s.vs ++ [n,left]) (d.cs ++ s.cs ++ frame)
      (witnesses t.q (d.q.append s.q)) t.vals t.caps t.q body

/-- Peel `peels` (1 or 2) chunks, then iterate with the same window and prefix
invariant. Only the write cursor and (for history) the read cursor change positions. -/
private def overwriteMatch (stepTy : FoTy) (feat : Option Nat) (peels : Nat)
    (r : CopyRange) (done slow : Target) (dst src : Value) (count : Nat) : M Expr := do
  let [past,spare] ← release dst.cs | throw "missing match destination"
  let dst := {dst with cs := [past,spare]}
  let src := {src with cs := ← release src.cs}
  let step := overwriteStep stepTy feat r done slow
  let runLoop := fun (d s : Value) (n left : Nat) => do
    let [dst,src] ← copyPorts r | throw "missing match ports"
    let len : Value := {vs := [← vr], vt := [.len 1 (.var r.buf.q.pos[0]!) (.var dst.q.pos[0]!)]}
    let rem ← fresh (← wordTyM)
    let t ← target [dst,src,len,rem] []
    let frame ← t.frame.mapM fun v => findCap v.key
    let body ← block do
      enter t
      step dst src len.reg rem.reg fun next window pre remaining => do
        return .contLoop (next.vs ++ window.vs ++ [pre,remaining])
          (next.cs ++ window.cs ++ t.frame.map Binding.id) (witnesses t.q (next.q.append window.q))
    return .loop (d.vs ++ s.vs ++ [n,left]) (d.cs ++ s.cs ++ frame)
      (witnesses t.q (d.q.append s.q)) t.vals t.caps t.q body
  if peels ≤ 1 then
    step dst src r.buf.vs[1]! count runLoop
  else
    step dst src r.buf.vs[1]! count fun d s n left =>
      step d s n left runLoop

/-- Rows are indexed by distance. The initial pullback selects the last d
bytes of history cyclically. The second implements addition by 16 in ℤ/dℤ. -/
private def matchTable (rotate : Bool) : List UInt8 :=
  (List.range 256).map fun j =>
    let d := j / 16
    let i := j % 16
    UInt8.ofNat (if d == 0 then 0 else if rotate then (16+i) % d else 16-d + i%d)

private def dynamic (ps : List PoolRef) := ps.eraseDups.filter (· != .static)

private def actuals (args : List Value) (shares : List ShareExpr) : CallSubst :=
  let q := names args
  let zip := fun {α : Type} (xs : List α) => (List.range xs.length).zip xs
  { cells := zip q.cells, packs := zip q.packs, pos := zip (q.pos.map PosExpr.var)
    pools := zip (dynamic (pools args) ++ q.pools.map PoolRef.var), shares := zip shares }

private def directCall (id : FuncId) (args : List Value) (out : Value) (ts : List C := []) :
    M Value := do
  let ks ← ts.mapM authority
  let explicit ← release (keys args)
  let frame ← release ks
  -- A local map retains half the permission while the callee reads it.
  -- Repeated slices have one pool parameter. Deposits already have a
  -- separate reclaim ticket and formal shares are simply threaded.
  let clean := (← get).loc.clean
  let mut cs := explicit
  let mut saved := []
  let mut shares := []
  for (t,c) in ts.zip frame do
    if let .poolCap r (.share q) _ := t then
      if q == .one && !clean.any (fun a => r == .var a.ref) then
        let half := q.scale .halfOne
        let a ← cr
        let b ← cr
        ghost (.splitCap c a b half half)
        cs := cs ++ [a]
        saved := saved ++ [some b]
        shares := shares ++ [half]
        continue
      shares := shares ++ [q]
    cs := cs ++ [c]
    saved := saved ++ [none]
  shares := shares ++ args.filterMap fun a => match a.ct with
    | [.atomic _ _ _ _ q] => some q
    | _ => none
  let ds ← ts.mapM fun _ => cr
  emit (.call (.direct id) (values args) cs out.vs (out.cs ++ ds) (actuals args shares) out.q ·)
  for ((k,d),t) in (ks.zip ds).zip ts, held in saved do
    match held with
    | none => bindCap k d t
    | some b => bindCap k (← ghostC (.joinCap d b ·)) t
  track out

/-- The helper and all extra pool specializations share the IDs above the source functions. -/
private def freshFunc : M FuncId := do
  let id := (← get).nextFunc
  modify fun s => { s with nextFunc := id + 1 }
  return id

private def requestExtendExact : M FuncId := do
  if let some id := (← get).extendExactFn then return id
  let id ← freshFunc
  modify fun s => { s with extendExactFn := some id }
  return id

private def extendWithin (b : Value) (dist count : Nat) : M Value := do
  result bufTy b.cs fun done => do
    let [cur,left] ← region [← fresh bufTy,← fresh (← wordTyM)] b.cs (fun slow => do
      let fallback := do jump slow [b,← word count]
      let miss := jump done [b]
      let n := b.vs[1]!
      let s := b.vs[2]!
      let spare ← toWord s
      -- Guard the unsigned difference with count ≤ spare to exclude wraparound.
      -- 40 bytes of slack licenses a single 5×8B unrolled batch with one exit check.
      let fits ← alu .le count spare
      let slack ← alu .le (← lit 40) (← alu .sub spare count)
      let fast := fun a z i => do
        let (_,p) ← ptrSplit b.reg n s
        let dst : Value := {vs := [p,s], cs := [b.cs[1]!,b.cs[2]!], q := {pos := [b.q.pos[1]!]}}
        let h := b.q.pos[2]!
        let batchCopy : M Expr := do
          let (dst,src) ← historyWindow b dst a z i
          overwriteMatchBatch 5 ⟨b,h,.history⟩ done slow dst src count
        let shortCopy : M Expr := do
          if ← isW32 then return ← fallback
          let step ← lit 16
          -- A wrapped offset fails the cut when fewer than 16 bytes exist.
          let off ← alu .sub (← toWord n) step
          cut n off (fun pre window _ =>
            readAfterCut b pre window .simd128 none (fun hist => do
              let row ← alu .mul dist step
              let pi ← readRo .simd128 (← staticBytes (matchTable false)) row
              let rot ← readRo .simd128 (← staticBytes (matchTable true)) row
              let pat ← op (.simd (.permute .v128)) [hist,pi.reg]
              overwriteMatch .simd128 none 1 ⟨b,h,.rotate rot.reg⟩ done slow dst
                (← scalar .simd128 pat) count)
              fallback) fallback
        test (← alu .le (← lit 16) dist) batchCopy shortCopy
      test dist (test count (test (← alu .and fits slack) (do
        let off ← alu .sub (← toWord n) dist
        cut n off fast miss) fallback) miss) miss)
      | throw "missing exact match arguments"
    let id ← requestExtendExact
    jump done [← directCall id [cur,← word dist,left] (← fresh bufTy)]

private structure StepPiece extends Piece where
  al : Nat

private def takeStepPiece (ty : FoTy) (p n : Nat) (yes : StepPiece → M Expr) (miss : M Expr) :=
  takeWide ty {vs := [p,n]} (fun piece => do
    let al ← vr
    branch (.brAligned piece.ptr 1 al) (yes ⟨piece,al⟩) miss) miss

private def takeStepPair (ty : FoTy) (src win dst spare : Nat)
    (yes : StepPiece → StepPiece → M Expr) (miss : M Expr) :=
  takeStepPiece ty src win (fun s => takeStepPiece ty dst spare (yes s) miss) miss

private def putStepPiece (ty : FoTy) (d : StepPiece) (raw x : Nat) (feat : Option Nat := none) :
    M (Nat × Nat) := do
  let (piece,rest) ← memSplit raw d.bytes d.tail
  let (p,c) ← cast (unaligned ty) d.ptr d.al d.len piece
  return (← uncast p (← put p d.one c x feat),rest)

private def loadStepPiece (ty : FoTy) (s : StepPiece) (win : Nat) (feat : Option Nat := none) :
    M (Nat × Nat × Nat) := do
  let (piece,tail) ← memSplit win s.bytes s.tail
  let (p,c) ← cast (unaligned ty) s.ptr s.al s.len piece
  let x ← load p s.one c feat
  return (x, ← uncast p c, tail)

/-- Advance the initialized boundary by just the logical part of a wide store. -/
private def keepStep (init filled rest keep slack : Nat) : M (Nat × Nat) := do
  let (used,extra) ← memSplit filled keep slack
  return (← joinMem init used, ← joinMem (← ghostC (.dropMem extra ·)) rest)

/-- Narrow against the post-literal lengths. Delay even the literal store until
every cut and cast witness is available, so all misses retain the original buffer. -/
private def copyHistChunk (wide : Bool) (b : Value) (done : Target) (n spare dist run : Nat)
    (literals : Nat → Nat → M (Nat × Nat)) : M Expr := do
  let miss := jump done [b]
  -- A 16-byte transfer needs one baseline piece. A 32-byte transfer
  -- needs either one AVX2 piece or two disjoint baseline pieces.
  let live := (← get).loc.live
  let feat := if wide then (live.find? (fun a => a.ty matches .feat .avx2)).map Binding.key else none
  let ty := if feat.isSome then FoTy.simd256 else .simd128
  let off ← alu .sub (← toWord n) dist
  cut n off (fun past win _ => do
    let (history,dst) ← ptrSplit b.reg n spare
    let (_,src) ← ptrSplit history past win
    takeStepPair ty src win dst spare (fun s d => do
      let commit := fun (bytes tail : Nat) (second : Option (StepPiece × StepPiece)) =>
        cut bytes run (fun keep slack stop => do
          let [base,init,raw] ← release b.cs | throw "expected buffer"
          let (init,raw) ← literals init raw
          let (pre,window) ← memSplit init past win
          let (x,used,rem) ← loadStepPiece ty s window feat
          let (window,filled,rest) ← match second with
            | none => do
              let (filled,rest) ← putStepPiece ty d raw x feat
              pure (← joinMem used rem,filled,rest)
            | some (s',d') => do
              -- Read both halves before either store so NEON can pair the accesses.
              let (y,used',rem') ← loadStepPiece ty s' rem
              let (filled,rest) ← putStepPiece ty d raw x
              let (filled',rest') ← putStepPiece ty d' rest y
              pure (← joinMem used (← joinMem used' rem'), ← joinMem filled filled',rest')
          let (init,raw) ← keepStep (← joinMem pre window) filled rest keep slack
          let out ← track (buffer bufTy b.reg (← lenJoin n keep) (← lenJoin slack tail)
            base init raw b.q.cells[0]! b.q.pos[0]! stop b.q.pos[2]!)
          jump done [out]) miss
      if !wide || feat.isSome then return ← commit d.bytes d.tail none
      -- Take the second half directly from each tail, with no empty residual slice.
      takeStepPair ty s.rest s.tail d.rest d.tail (fun s' d' => do
        commit (← lenJoin d.bytes d'.bytes) d'.tail (some (s',d'))) miss) miss) miss

private def copyHist (wide : Bool) (b : Value) (dist run : Nat) : M Value := do
  result bufTy b.cs fun done =>
    copyHistChunk wide b done b.vs[1]! b.vs[2]! dist run (fun init raw => pure (init,raw))

private def writeStep (b : Value) (low count run dist : Nat) : M Value := do
  result bufTy b.cs fun done => do
    let miss := jump done [b]
    let n := b.vs[1]!
    let spare := b.vs[2]!
    -- Check the window before introducing either post-literal length.
    let width ← lit (accessSize .simd256)
    test (← alu .lt dist width) miss do
      test (← alu .lt width run) miss do
        let (_,dst) ← ptrSplit b.reg n spare
        takeStepPiece (.scalar .u16) dst spare (fun two =>
          cut two.bytes count (fun keep slack _ => do
            let n' ← lenJoin n keep
            let spare' ← lenJoin slack two.tail
            copyHistChunk true b done n' spare' dist run fun init raw => do
              let (filled,rest) ← putStepPiece (.scalar .u16) two raw low
              keepStep init filled rest keep slack) miss) miss

/-- The internal sum has no ADT dependencies. Lay it out in isolation and
install it at the next ADT index, even when the source pack table is sparse. -/
private def requestGrow (buf : FoTy) : M (FuncId × FoTy) := do
  if let some grow := (← get).grow.lookup buf then return grow
  let adt : FoAdt := ⟨`GrowResultPack, [], [⟨`none, []⟩, ⟨`some, [buf]⟩]⟩
  let layout ← liftM (computeLayouts #[adt] false (← getWW))
  let some decl := layout.packs.lookup? 0 | throw "missing GrowResultPack"
  let i := (← get).p.adts.size
  let grow := (← freshFunc, FoTy.adt i)
  modify fun s => { s with
    grow := (buf,grow) :: s.grow, p.adts := s.p.adts.push adt,
    layouts.packs := (i,typedPack adt decl) :: s.layouts.packs }
  return grow

private def reserve (b : Value) (extra : Nat) (yes : Value → M Expr) (no : M Expr) : M Expr := do
  let spare ← toWord b.vs[2]!
  test (← alu .le extra spare) (yes b) (do
    let (id,ty) ← requestGrow b.ty
    let out ← directCall id [b,← word extra] (← fresh ty)
    casesOf out fun
      | 0, [] => no
      | 1, [next] => yes next
      | _, _ => throw "invalid GrowResultPack arm")

private def declareExtern (name : String) (sig : FuncSig) : M Nat := do
  let es := (← get).externs
  if let some e := es.find? (fun e => e.name == name && decide (e.sig = sig)) then return e.id
  let id := es.length
  modify fun s => { s with externs := {id,name,sig} :: es }
  return id

private def external (name : String) : M Nat := do
  let clock := name == "monoNanos" || name == "rt_argc"
  let w ← wordInt
  let q : NomQuant := {cells := [0], pos := [0,1]}
  let caps : List C := if clock then [.effect .io] else
    [.mem Verify.byte 0 (.var 0) (.var 1) Verify.full, .effect .io]
  let sig : FuncSig := {
    quant := if clock then {} else {forallNoms := q.toNomSet, forallPos := q.pos}
    paramVals := if clock then [] else [(ValTy.bits (P := PoolRef) (.int w)),
      .ptr Verify.byte (.cell 0) (.var 0) (.var 1), .len 1 (.var 0) (.var 1)]
    paramCaps := caps, retVals := [(ValTy.bits (P := PoolRef) (.int w))], retCaps := caps }
  declareExtern name sig

private def syscall (name : String) (vs memIn : List Nat) (subst : CallSubst) :
    M (Nat × List Nat) := do
  let key ← authority (.effect .io)
  let io ← release [key]
  let d ← vr
  let out ← memIn.mapM fun _ => cr
  let next ← cr
  let id ← external name
  emit (.call (.extern id) vs (memIn ++ io) [d] (out ++ [next]) subst {} ·)
  bindCap key next (.effect .io)
  return (d,out)

private def fdCall (name : String) (fd p n cap c l h : Nat) : M (Nat × Nat) := do
  let (r,[out]) ← syscall name [fd,p,n] [cap]
    {cells := [(0,c)], pos := [(0,.var l),(1,.var h)]} | throw "missing syscall result"
  return (r,out)

/-- The path/key is an immutable view with a threaded share. A map
returns a single existential pack, while unmapping consumes its entire
opened pool. Static keys have no dynamic permission parameter. -/
private def fileCall (name : String) (src out : Value) (dst : Option Value := none) :
    M Value := do
  let close := name == "rt_munmap"
  let shared := !close && src.ps != [.static]
  let [r] := (if close then src.q.pools.map PoolRef.var else src.ps) | throw "expected a file view"
  let formal := if r == .static then PoolRef.static else .var 0
  let ps := if formal == .static then [] else [0]
  let caps := if close then [poolTy formal] else if shared then [poolTy formal (.varExpr 0)] else []
  let ks ← if close then pure src.cs else if shared then
      do pure [← authority (poolTy r (← poolShare r))] else pure []
  let args := (view formal 0 0 0 1).vt
  let memCaps : List C := if dst.isSome then [.mem Verify.byte 0 (.var 2) (.var 3) Verify.full] else []
  let tail : List V := if dst.isSome then [.ptr Verify.byte (.cell 0) (.var 2) (.var 3),
    .len 1 (.var 2) (.var 3)] else []
  let io ← authority (.effect .io)
  let frame := dst.toList.flatMap (·.cs) ++ [io]
  let cells := dst.toList.map (·.q.cells[0]!)
  let positions := src.q.pos ++ dst.toList.flatMap (·.q.pos)
  let q := List.range positions.length
  let threads := memCaps ++ [.effect .io]
  let id ← declareExtern name {
    quant := { forallNoms := NomQuant.toNomSet { pools := ps, cells := List.range cells.length }
               forallPos := q, forallShares := if shared then [0] else []
               existsQuant := out.q }
    paramVals := args ++ tail, paramCaps := caps ++ threads
    retVals := out.vt, retCaps := out.ct ++ (if close then [] else caps) ++ threads }
  let shares ← if shared then do pure [(0,← poolShare r)] else pure []
  let σ : CallSubst := {
    cells := (List.range cells.length).zip cells, pos := q.zip (positions.map PosExpr.var)
    pools := ps.map (·,r), shares }
  let keep := (if close then [] else ks) ++ frame
  let tys ← keep.mapM fun k => do
    let some b := (← get).loc.live.find? (·.key == k) | throw "missing file capability"
    return b.ty
  let cs ← release (ks ++ frame)
  let ds ← keep.mapM fun _ => cr
  emit (.call (.extern id) (src.vs ++ dst.toList.flatMap (·.vs)) cs out.vs (out.cs ++ ds) σ out.q ·)
  for ((k,d),t) in (keep.zip ds).zip tys do bindCap k d t
  track out

/-- Both string stubs write atomically. Keep the initialized prefix on
failure and use the returned length to repartition the buffer on success. -/
private def copyString (ty : FoTy) (src b : Value) (limit : Nat) : M Value := do
  result ty b.cs fun t => do
    let n := b.vs[1]!
    let s := b.vs[2]!
    let c := b.q.cells[0]!
    let l := b.q.pos[0]!
    let m := b.q.pos[1]!
    let h := b.q.pos[2]!
    let total ← lenJoin n s
    let req ← smaller limit (← toWord total)
    cut total req (fun a z k => do
      let (_,tail) ← ptrSplit b.reg n s
      let filled ← fillRange .u8 c m h tail s b.cs[2]! (← litW 0 .u8)
      let [base,init,rest] ← release [b.cs[0]!,b.cs[1]!,filled] | throw "string destination"
      let (full,unused) ← memSplit (← joinMem init rest) a z
      let (p,_) ← ptrSplit b.reg a z
      let (r,f) ← if src.ty == .scalar .u64 then fdCall "rt_argv" src.reg p a full c l k else do
        let d : Value := { vs := [p,a], cs := [full], q := {cells := [c], pos := [l,k]}
                           ct := [.mem Verify.byte c (.var l) (.var k) Verify.full] }
        let v ← fileCall "rt_getenv" src (← fresh (← wordTyM)) (some (← track d))
        let [f] ← release d.cs | throw "missing getenv destination"
        pure (v.reg,f)
      let finish := fun used spare mid cap => do
        let (u,v) ← memSplit cap used spare
        let b ← track (buffer bufTy b.reg used spare base u (← ghostC (.dropMem v ·)) c l mid h)
        jump t [← construct ty 0 [b,← fromWordErrU64 r]]
      let all ← joinMem f unused
      cut total r (fun u v j => finish u v j all) (finish n s m all))
      (do jump t [← construct ty 0 [b,← u64ErrorCode]])

private def errorCode : M Nat := do lit (← wordMax)

/-- Linux may leave any suffix untouched. Initialize only the requested
span, keep the full → full contract, then forget the unread suffix. -/
private def readFd (fd : Nat) (b : Value) (limit : Nat) : M (Value × Nat) := do
  let out ← region [← fresh bufTy,← fresh (← wordTyM)] b.cs fun t => do
    let bad : M Expr := do jump t [b,← word (← errorCode)]
    let c := b.q.cells[0]!
    let l := b.q.pos[0]!
    let m := b.q.pos[1]!
    let h := b.q.pos[2]!
    let n := b.vs[1]!
    let s := b.vs[2]!
    let req ← smaller limit (← toWord s)
    test fd bad (test req (cut s req (fun a z k => do
      let (_,dst) ← ptrSplit b.reg n s
      let (p,_) ← ptrSplit dst a z
      let [spare] ← release [b.cs[2]!] | throw "missing spare"
      let (u,v) ← memSplit spare a z
      bindCap u u (.mem Verify.byte c (.var m) (.var k) .uninit)
      bindCap v v (.mem Verify.byte c (.var k) (.var h) .uninit)
      let filled ← fillRange .u8 c m k p a u (← litW 0 .u8)
      let [base,init,rest,full] ← release [b.cs[0]!,b.cs[1]!,v,filled] | throw "read frame"
      let (r,f) ← fdCall "readFd" fd p a full c m k
      cut a r (fun got left j => do
        let (used,unused) ← memSplit f got left
        let spare ← joinMem (← ghostC (.dropMem unused ·)) rest
        let next ← track (buffer bufTy b.reg (← lenJoin n got) (← lenJoin left z)
          base (← joinMem init used) spare c l j h)
        jump t [next,← word r]) (do
          let spare ← joinMem (← ghostC (.dropMem f ·)) rest
          jump t [← track (buffer bufTy b.reg n s base init spare c l m h),← word (← errorCode)]))
        bad) (do jump t [b,← word req]))
  return (out[0]!,out[1]!.reg)

private def writeFd (fd : Nat) (b : Value) (off count : Nat) : M Nat := do
  let out ← result (← wordTyM) [] fun t => do
    let bad : M Expr := do jump t [← word (← errorCode)]
    let ok ← alu .or (← alu .eq fd (← lit 1)) (← alu .eq fd (← lit 2))
    let n := b.vs[1]!
    test ok (cut n off (fun a z l => do
      let (src,_) ← ptrSplit b.reg n b.vs[2]!
      let (_,p) ← ptrSplit src a z
      cut z count (fun u v h => do
        let (q,_) ← ptrSplit p u v
        let key := b.cs[1]!
        let [init] ← release [key] | throw "write frame"
        let (pre,rest) ← memSplit init a z
        let (piece,post) ← memSplit rest u v
        let (r,f) ← fdCall "writeFd" fd q u piece b.q.cells[0]! l h
        let some ct := b.ct[1]? | throw "missing prefix type"
        bindCap key (← joinMem pre (← joinMem f post)) ct
        jump t [← word (← select (← alu .le r count) r (← errorCode))]) bad) bad) bad
  return out.reg

private def readAll (ty : FoTy) (limit : Nat) : M Value := do
  result ty [] fun done => do
    let fail : M Expr := do jump done [← construct ty 0 []]
    let finish := fun v => do jump done [← construct ty 1 [v]]
    let chunk ← smaller limit (← lit 65536)
    allocate bufTy chunk (fun initial =>
      loop [initial] fun t args => do
        let b := args[0]!
        let rem ← alu .sub limit (← toWord b.vs[1]!)
        test rem (do
          let req ← smaller rem chunk
          let dst ← result bufTy b.cs fun join => reserve b req (fun x => jump join [x]) fail
          let (next,n) ← readFd (← lit 0) dst req
          test (← alu .eq n (← errorCode)) (do free next; fail)
            (test n (again t [next]) (finish next))) (finish b)) fail

private def writeAll (ty : FoTy) (b : Value) : M Value := do
  result ty b.cs fun done => do
    let total ← toWord b.vs[1]!
    loop [b,← word (← lit 0)] fun t args => do
      let src := args[0]!
      let off := args[1]!.reg
      let finish := fun flag => do
        let ok ← scalar (.scalar .bool) (← litW flag .u8)
        jump done [← construct ty 0 [src,ok]]
      let rem ← alu .sub total off
      test rem (do
        let n ← writeFd (← lit 1) src off rem
        let ok ← alu .and (← alu .lt (← lit 0) n) (← alu .le n rem)
        test ok (do again t [src,← word (← alu .add off n)]) (finish 0)) (finish 1)

private def intrinsic (ty : FoTy) (n : Lean.Name) (args : List Value)
    (callHelper : Lean.Name → List Nat → M Value := fun h _ => throw s!"missing helper {h}") : M Value := do
  let ns := n.getPrefix
  let name := n.getString!
  if ns == `LambekStd.Simd then
    match name with
    | "probePclmul" => probe ty .pclmul
    | "probeAvx512" => probe ty .avx512
    | "probeAvx2" => probe ty .avx2
    | "probeVpclmul" => probe ty .vpclmul
    | "probeSsse3" => probe ty .ssse3
    | "probeVnni" => probe ty .vnni
    | "probeNeon" => probe ty .neon
    | _ => throw s!"unknown feature probe {n}"
  else if ns == `LambekStd.Simd128 || ns == `LambekStd.Simd256 || ns == `LambekStd.Simd512 then
    vectorIntrinsic ty n args
  else if ns == `LambekStd.RoBytes then
    match name,args with
    | "mk",[b] | "ofByteArray",[b] => return b
    | "empty",[] => staticBytes []
    | "len",[b] => fromWordU64 (← toWord b.vs[1]!)
    | "readSimd128",[b,i] => readRo ty b (← u64SizeReg i)
    | "readSimd512",[tok,b,i] | "readSimd256",[tok,b,i] => readRo ty b (← u64SizeReg i) tok.cs.head?
    | "readSimd128x4",[b,i] => readRoGroup 4 .simd128 ty b (← u64SizeReg i)
    | "readSimd256x2",[tok,b,i] => readRoGroup 2 .simd256 ty b (← u64SizeReg i) tok.cs.head?
    | "readSimd256x4",[tok,b,i] => readRoGroup 4 .simd256 ty b (← u64SizeReg i) tok.cs.head?
    | "readSimd512x4",[tok,b,i] =>
      let adts := (← get).p.adts
      let some (pair,_) := Linear.product? adts ty | throw "missing SIMD pair"
      let some (vec,_) := Linear.product? adts pair | throw "missing SIMD vector"
      readRoGroup 4 vec ty b (← u64SizeReg i) tok.cs.head?
    | "slice",[b,i,k] => slice b (← u64SizeReg i) (← u64SizeReg k)
    | "getByte",[b,i] | "readU16LE",[b,i] | "readU32LE",[b,i] | "readU64LE",[b,i] =>
      readRo ty b (← u64SizeReg i)
    | _,_ => throw s!"unsupported read-only intrinsic {n}"
  else if ns == `LambekStd.SharedCounter then
    match name,args with
    | "alloc",[init] => allocCounter ty init.reg
    | "fetchAdd",[k,d] => fetchAdd ty k d.reg
    | "free",[k] | "freeThen",[k] => do freeCounter k; return { ty }
    | "freeThen",[k,x] => do freeCounter k; return x
    | _,_ => throw s!"unsupported counter intrinsic {n}"
  else if ns == `LambekStd.RoMap then
    match name,args with
    | "asRoBytes",[b] => return view (.var b.q.pools[0]!) b.reg b.vs[1]! b.q.pos[0]! b.q.pos[1]!
    | "close",[b] => do
      let v ← fileCall "rt_munmap" b (← fresh (← wordTyM))
      fromWordErrU64 v.reg
    | _,_ => throw s!"unsupported map intrinsic {n}"
  else if ns == `LambekStd.Io then
    match name,args with
    | "argc",[] => fromWordU64 (← syscall "rt_argc" [] [] {}).1
    | "argv",[i,b,k] | "getenv",[i,b,k] => copyString ty i b (← u64SizeReg k)
    | "mmapRo",[path] => do fileCall "rt_mmap_ro" path (← fresh ty)
    | "monoNanos",[] => fromWordU64 (← syscall name [] [] {}).1
    | "errorCode",[] => u64ErrorCode
    | "emitU64",[v] =>
      let io ← findCap (← authority (.effect .io))
      emit (.step (.effect (.ioEmit v.reg io)) ·)
      return { ty }
    | "readFd",[fd,b,k] =>
      let (out,r) ← readFd fd.reg b (← u64SizeReg k)
      construct ty 0 [out,← fromWordErrU64 r]
    | "writeFd",[fd,b,i,k] =>
      construct ty 0 [b,← fromWordErrU64 (← writeFd fd.reg b (← u64SizeReg i) (← u64SizeReg k))]
    | "readAllStdin",[k] => readAll ty (← u64SizeReg k)
    | "writeAllStdout",[b] => writeAll ty b
    | _,_ => throw s!"unsupported IO intrinsic {n}"
  else if let some kind := handleKind? ns then
    match name,args with
    | "alloc",[k] => allocOption ty (.handle kind) (← u64SizeReg k)
    | "free",[b] | "freeThen",[b] => do free b; return { ty }
    | "freeThen",[b,x] => do free b; return x
    | "len",[b] =>
      let scope := (← get).slice
      fromWordU64 (← toWord (if b.isSlice then scope else b).vs[1]!)
    | "spare",[b] => fromWordU64 (← toWord b.vs[2]!)
    | "cap",[b] => fromWordU64 (← toWord (← lenJoin b.vs[1]! b.vs[2]!))
    | "clear",[b] => clear b
    | "truncate",[b,k] => truncateVec b (← u64SizeReg k)
    | "toRoBytes",[b] => deposit b
    | "get",[b,i] | "getByte",[b,i] => access ty b (← u64SizeReg i) none
    | "readU16LE",[b,i] | "readU32LE",[b,i] | "readU64LE",[b,i] => readWideCell ty b (← u64SizeReg i)
    | "set",[b,i,x] | "setByte",[b,i,x] => access ty b (← u64SizeReg i) (some x.reg)
    | "swap",[b,i,j] => swapU64 b (← u64SizeReg i) (← u64SizeReg j)
    | "fill",[b,v] => fillBuffer b v.reg
    | "readSimd128",[b,i] =>
      if kind == .linU16Buf then block16 ty b (← u64SizeReg i) none none else readWideCell ty b (← u64SizeReg i)
    | "readSimd512",[tok,b,i] | "readSimd256",[tok,b,i] =>
      if kind == .linU16Buf then block16 ty b (← u64SizeReg i) none tok.cs.head?
      else readWideCell ty b (← u64SizeReg i) tok.cs.head?
    | "readSimd128x4",[b,i] => readWideCellGroup 4 .simd128 ty b (← u64SizeReg i)
    | "readSimd256x2",[tok,b,i] => readWideCellGroup 2 .simd256 ty b (← u64SizeReg i) tok.cs.head?
    | "readSimd256x4",[tok,b,i] => readWideCellGroup 4 .simd256 ty b (← u64SizeReg i) tok.cs.head?
    | "readSimd512x4",[tok,b,i] =>
      let adts := (← get).p.adts
      let some (pair,_) := Linear.product? adts ty | throw "missing SIMD pair"
      let some (vec,_) := Linear.product? adts pair | throw "missing SIMD vector"
      readWideCellGroup 4 vec ty b (← u64SizeReg i) tok.cs.head?
    | "writeSimd128",[b,x] => appendWord b x
    | "writeSimd512",[tok,b,x] | "writeSimd256",[tok,b,x] => appendWord b x tok.cs.head?
    | "writeSimd128",[b,i,x] => block16 x.ty b (← u64SizeReg i) (some x.reg) none
    | "writeSimd256",[tok,b,i,x] => block16 x.ty b (← u64SizeReg i) (some x.reg) tok.cs.head?
    | "writeU16LE",[b,x] => appendWord b x
    | "push",[b,x] => if kind.isVec then pushVec b x.reg else appendWord b x
    | "writeU32LE",[b,x] | "writeU64LE",[b,x] => appendWord b x
    | "copyFromRo",[b,src,i,k] => copyFromRo b src (← u64SizeReg i) (← u64SizeReg k)
    | "extendWithin",[b,d,k] => extendWithin b (← u64SizeReg d) (← u64SizeReg k)
    | "writeStep",[b,low,count,run,dist] => writeStep b low.reg (← u64SizeReg count) (← u64SizeReg run) (← u64SizeReg dist)
    | "copyHist32",[b,dist,run] => copyHist true b (← u64SizeReg dist) (← u64SizeReg run)
    | "copyHist16",[b,dist,run] => copyHist false b (← u64SizeReg dist) (← u64SizeReg run)
    | "reserve",[b,k] =>
      result ty b.cs fun t => do
        reserve b (← u64SizeReg k) (fun v => do jump t [← construct ty 1 [v]])
          (do jump t [← construct ty 0 []])
    | _,_ => throw s!"unsupported buffer intrinsic {n}"
  else if [`UInt8,`UInt16,`UInt32,`UInt64,`Bool,`LambekStd.BitOps].contains ns then
    arithmetic ty n args callHelper
  else throw s!"unsupported intrinsic {n}"


private def extras (f : Nat) (ps : List PoolRef) : M (List C) := do
  let io := if (← get).io.contains f then [CapTy.effect (P := PoolRef) .io] else []
  let sync := if (← get).sync.contains f then [CapTy.effect (P := PoolRef) .sync] else []
  let pcs ← (dynamic ps).mapM fun r => do return poolTy r (← poolShare r)
  return pcs ++ io ++ sync

/-- Specialize on static versus borrowed pools and on repeated pool
arguments. Aliased immutable views share one threaded authority. -/
private def schedule (fn : Nat) (ps : List PoolRef) (worker := false) : M Instance := do
  let ds := dynamic ps
  let formal := ps.map fun r => if r = .static then PoolRef.static else .var (ds.idxOf r)
  let todo := (← get).todo
  if let some inst := todo.find? (fun i => i.fn == fn && i.ps == formal && i.worker == worker) then return inst
  let id ← if todo.any (·.fn == fn) then freshFunc else pure fn
  let inst : Instance := ⟨fn,id,formal,worker⟩
  modify fun s => { s with todo := todo.push inst }
  return inst

private def retPools (fn : Nat) (ps : List PoolRef) : M (List PoolRef) := do
  let os := (← get).summaries[fn]?.getD []
  os.mapM fun group => do
    let sources ← group.mapM fun i => do
      if i == 1 then return PoolRef.static
      let some r := ps[i-2]? | throw s!"missing pool argument in function {fn}"
      return r
    match sources.eraseDups with
    | [] => return .static
    | [r] => return r
    | _ => throw s!"function {fn} returns a view from different pools in the same result slot"

private def call (ty : FoTy) (fn : Nat) (args : List Value) : M Value := do
  let ps := pools args
  let borrowed := args.any Value.fractional
  let inst ← schedule fn ps borrowed
  let rs ← retPools fn ps
  let out ← if borrowed || args.any Value.isSlice then freshThreaded ty rs else fresh ty rs
  let args ← args.mapM fun a => do
    if a.isSlice then return { (← get).slice with cs := a.cs }
    expandCounter a
  directCall inst.id args out (← extras fn ps)

/-- Spawn transfers only the worker's resource shares. A normal call instead
threads the parent's sync token if the worker can itself fork. -/
private def workerCaps (id : FuncId) (vs pc : List Nat) (σ : CallSubst) (sync : Bool)
    (vals : List Nat) : M (List Nat) := do
  let keys ← if sync then do pure [← authority (.effect .sync)] else pure []
  let cs ← release keys
  let ds ← keys.mapM fun _ => cr
  let out ← pc.mapM fun _ => cr
  emit (.call (.direct id) vs (pc ++ cs) vals (out ++ ds) σ {} ·)
  for (k,d) in keys.zip ds do bindCap k d (.effect .sync)
  return out

private def callWorker (id : FuncId) (vs pc : List Nat) (σ : CallSubst) (sync : Bool) :
    M (Nat × List Nat) := do
  let v ← vr
  return (v,← workerCaps id vs pc σ sync [v])

/-- Frame the base and spare. Only the initialized interval crosses the call. -/
private def withMutSlice (fn : Nat) (b arg : Value) : M Value := do
  let inst ← schedule fn []
  let [base,init,spare] := b.cs | throw "expected a vector"
  let [l,m,_] := b.q.pos | throw "missing vector interval"
  let (p,_) ← ptrSplit b.reg b.vs[1]! b.vs[2]! 8
  let x := sliceArg p b.vs[1]! init b.q.cells[0]! l m
  let out : Value := { ty := sliceTy, cs := [← cr], ct := x.ct }
  discard <| directCall inst.id [x,arg] out (← extras fn [])
  return { b with cs := [base,out.cs[0]!,spare] }

/-- The midpoint remains local to each arm. Both the spawn and sequential
paths restore the original full interval before leaving the region. -/
private def forkJoin2Mut (fn : Nat) (s mid d1 d2 : Value) : M Value := do
  if (← get).io.contains fn then throw "forkJoin2Mut: worker requires IO"
  let inst ← schedule fn []
  let sync := (← get).sync.contains fn
  let ptr := (← get).slice
  let len := ptr.vs[1]!
  let [ct@(.mem _ c lo hi _)] := s.ct | throw "missing slice authority"
  let key := s.cs[0]!
  discard <| region [] [] fun done => do
    let [cap] ← release [key] | throw "missing slice capability"
    let runSplit := fun (a b : Nat) (m : PosExpr) => do
      let (p,q) ← ptrSplit ptr.reg a b 8
      let (left,right) ← memSplit cap a b
      let subst := fun l h => ({ cells := [(0,c)], pos := [(0,l),(1,h)] } : CallSubst)
      let σ := subst lo m
      let vs := [p,a,d1.reg]
      let second := workerCaps inst.id [q,b,d2.reg] [right] (subst m hi) sync []
      let parent ← findCap (← authority (.effect .sync))
      let tid ← vr
      let handle ← cr
      let finishSplit := fun x y => do
        bindCap key (← joinMem x y) ct
        jump done []
      branch (.brSpawn inst.id vs [left] parent tid tid handle σ) (do
        let [y] ← second | throw "missing right interval"
        let x ← cr
        emit (.threadJoin tid handle [] [x] {} ·)
        finishSplit x y) (do
        let [x] ← workerCaps inst.id vs [left] σ sync [] | throw "missing left interval"
        let [y] ← second | throw "missing right interval"
        finishSplit x y)
    cut len mid.reg (fun a b m => runSplit a b (.var m)) (do
      runSplit len (← memV (.zeroLen · 8 len true)) hi)
  return s

/-- Split each authority exactly once, in the same order as the specialized
worker signature. The parent frames the allocation base across both calls. -/
private def forkJoin2 (ty : FoTy) (fn : Nat) (views : List Value) (ctr : Option Value)
    (lo hi lo' hi' : Value) : M Value := do
  let ps := pools views
  let inst ← schedule fn ps ctr.isSome
  let sync := (← get).sync.contains fn
  if (← get).io.contains fn then throw "forkJoin2: worker requires IO"
  let pair ← if ctr.isSome then payload ty else pure ty
  let shared ← ctr.toList.mapM expandCounter
  let left := views ++ shared ++ [lo,hi]
  let right := views ++ shared ++ [lo',hi']
  let out ← result pair [] fun done => do
    let mut splits := []
    for k in shared do
      let some (.atomic t c l h q) := k.ct.getLast? | throw "missing atomic authority"
      splits := [(k.cs.getLast!,CapTy.atomic t c l h q,q)]
    -- Static views need no authority. Repeated pool references receive a
    -- single share even when the pointer ranges differ.
    for r in dynamic ps do
      let q ← poolShare r
      let t := poolTy r q
      splits := splits ++ [(← authority t,t,q)]
    let mut pc1 := []
    let mut pc2 := []
    for (key,_,q) in splits do
      let [pc] ← release [key] | throw "forkJoin2: missing share"
      let a ← cr
      let b ← cr
      let half := q.scale .halfOne
      ghost (.splitCap pc a b half half)
      pc1 := pc1 ++ [a]
      pc2 := pc2 ++ [b]
    -- Pool variables precede the counter variable in forallShares.
    let halves := splits.map fun (_,_,q) => q.scale .halfOne
    let σ := actuals left (halves.drop shared.length ++ halves.take shared.length)
    let parent ← findCap (← authority (.effect .sync))
    let tid ← vr
    let handle ← cr
    let finishPair := fun (x y : Nat) (a b : List Nat) => do
      for (k,t,_) in splits, u in a, v in b do
        bindCap k (← ghostC (.joinCap u v ·)) t
      jump done [← construct pair 0 [← word x,← word y]]
    let second := callWorker inst.id (values right) pc2 σ sync
    branch (.brSpawn inst.id (values left) pc1 parent tid tid handle σ) (do
      let (y,b) ← second
      let x ← vr
      let a ← pc1.mapM fun _ => cr
      emit (.threadJoin tid handle [x] a {} ·)
      finishPair x y a b) (do
      let (x,a) ← callWorker inst.id (values left) pc1 σ sync
      let (y,b) ← second
      finishPair x y a b)
  if let some k := ctr then construct ty 0 [k,out] else return out

/-- Open linear records once, before any split in control. A whole-record
move repackages the fields. Projections transfer individual field bundles. -/
private partial def weaken (v : Value) : M Unit := do
  if v.cs.isEmpty then return
  if let .handle (.feat _) := v.ty then
    let [c] ← release v.cs | throw "expected feature witness"
    ghost (.dropImm c)
    return
  discard <| region [] v.cs fun t => casesOf v fun _ fields => do
    fields.forM weaken
    jump t []

/-- Contraction distributes over tensor and follows the selected coproduct
arm. Never duplicate a packCap itself, even when it hides only features. -/
private partial def duplicate (v : Value) : M (Value × Value) := do
  if v.cs.isEmpty then return (v,v)
  if let .handle (.feat _) := v.ty then
    let [c] ← release v.cs | throw "expected feature witness"
    let a ← fresh v.ty
    let b ← fresh v.ty
    ghost (.dupImm c a.cs[0]! b.cs[0]!)
    return (← track a,← track b)
  let [a,b] ← region [← fresh v.ty v.ps,← fresh v.ty v.ps] v.cs (fun t =>
    casesOf v fun k fields => do
      let pairs ← fields.mapM duplicate
      jump t [← construct v.ty k (pairs.map Prod.fst), ← construct v.ty k (pairs.map Prod.snd)])
    | throw "expected two copies"
  return (a,b)

private def remember (v : Value) : M Unit := do
  let [key] := v.cs | return
  unless Linear.isLinearTy (← get).p.adts v.ty do
    localMap fun l => { l with copies := (key,v)::l.copies }

private def operand (v : Value) (borrow single : Bool) : M Value := do
  let [key] := v.cs | return v
  let l := (← get).loc
  let some current := l.copies.lookup key | return v
  if borrow then return current
  let rest := l.copies.eraseP (·.1 == key)
  if single && !l.captures.toList.any (fun (_,ks) => ks.contains key) then
    localMap fun s => { s with copies := rest }
    return current
  let (a,b) ← duplicate current
  localMap fun s => { s with copies := (key,a)::rest }
  return b

private def discardExcept (ks : List Nat := []) : M Unit := do
  for (k,v) in (← get).loc.copies do
    unless ks.contains k do weaken v

private def bindVar (x : Nat) (v : Value) : M Unit := do
  localMap fun l => { l with vars := l.vars.insert x v }
  if let .adt i := v.ty then
    if !v.cs.isEmpty && (← get).p.adts[i]!.ctors.length == 1 then
      let xs ← unpack v
      xs.forM remember
      localMap fun l => { l with fields := l.fields.insert x xs }
      return
  remember v

private def bindVars (ps : List (Nat × FoTy)) (vs : List Value) : M Unit := do
  for ((x,_),v) in ps.zip vs do bindVar x v

private def lookup (x : Nat) (borrow := false) : M Value := do
  let l := (← get).loc
  let some v := l.vars[x]? | throw s!"unbound variable %{x}"
  let single := (← get).uses[x]? == some 1
  if let some xs := l.fields[x]? then
    return ← construct v.ty 0 (← xs.mapM fun a => operand a false single)
  operand v borrow single

private def bytesLE (n k : Nat) : List UInt8 :=
  (List.range k).map fun i => UInt8.ofNat (n >>> (8*i))

private def arena : M Value := do
  let some v := (← get).loc.arena | throw "missing linear arena"
  return v

private def setArena (v : Value) := localMap fun l => { l with arena := some v }

private def tensor (v x : Value) : Value :=
  { x with vs := v.vs ++ x.vs, vt := v.vt ++ x.vt, cs := v.cs ++ x.cs,
           ct := v.ct ++ x.ct, q := v.q.append x.q }

/-- Runtime helpers are ordinary checked 0-RC functions with an explicit
vector argument and a linear result pack. Link only reachable helpers. -/
private def runtimeCall (name : Lean.Name) (args : List Value) : M Value := do
  let some f := (← get).runtime[name]? | throw s!"missing runtime helper {name}"
  unless f.params.map Prod.snd == args.map Value.ty do throw s!"bad helper signature {name}"
  let inst ← schedule f.id []
  directCall inst.id args (← fresh f.retTy)

private def helper (name : Lean.Name) (xs : List Nat) : M Value := do
  runtimeCall name ((← arena) :: (← xs.mapM word))

private def u64Helper (name : Lean.Name) (xs : List Nat) : M Value := do
  let [lo,hi] ← unpack (← runtimeCall name (← xs.mapM word)) | throw s!"bad u64 helper {name}"
  return u64Pair lo.reg hi.reg

private def runOp (name : Lean.Name) (args : List Nat) : M Nat := do
  let [v,x] ← unpack (← helper name args) | throw s!"bad result from {name}"
  setArena v
  return x.reg

private def writeWords (v : Value) (xs : List Nat) : M Value := do
  let mut dst := v
  let mut rest := xs
  while !rest.isEmpty do
    let group := rest.take 4
    rest := rest.drop 4
    dst ← runtimeCall (Lean.Name.mkSimple s!"write{group.length}") (dst :: (← group.mapM word))
  return dst

private def object (xs : List Nat) : M Nat := do
  let p ← toWord (← arena).vs[1]!
  setArena (← writeWords (← arena) xs)
  alu .add p p

private def readAt (i : Nat) : M Nat := runOp `readWord [i]

private def halfWord (x : Nat) : M Nat := do alu .shr x (← lit 1)
private def odd (x : Nat) : M Nat := do alu .and x (← lit 1)
private def tagged (x : Nat) : M Nat := do alu .add (← alu .add x x) (← lit 1)

private def fieldWord (x i : Nat) : M Nat := do
  readAt (← alu .add (← halfWord x) (← lit (i+1)))

private def tagWord (x : Nat) : M Nat := runOp `readTag [x]

private def wide (v : Value) : M Nat := do
  let w32 ← isW32
  match v.ty with
  | .arena _ => return v.reg
  | .scalar .u64 =>
    if w32 then runOp `u64Pack [v.vs[0]!, v.vs[1]!] else return v.reg
  | .scalar .u32 =>
    if w32 then return v.reg else toWord v.reg
  | .scalar _ => toWord v.reg
  | _ => throw s!"not an arena field: {repr v.ty}"

private def narrow (ty : FoTy) (x : Nat) : M Value := do
  let w32 ← isW32
  match ty with
  | .scalar .u64 =>
    if w32 then
      let [v,lo,hi] ← unpack (← helper `u64Unpack [x]) | throw "bad u64Unpack result"
      setArena v
      return u64Pair lo.reg hi.reg
    scalar ty (← trunc (widthOf .w64 ty) x)
  | .arena _ | .scalar _ => scalar ty (← trunc (widthOf (← getWW) ty) x)
  | .erased => return { ty }
  | _ => throw s!"not an arena result: {repr ty}"

private def arenaLiteral (ty : FoTy) (l : FoLit) : M Value := do
  let w32 ← isW32
  match l with
  | .nat n =>
    let bits := if w32 then 32 else 64
    let lim := if w32 then 2^31 else 2^63
    if n < lim then return ← scalar ty (← lit (2*n+1))
    let k := n.log2 / bits + 1
    let limbs ← (List.range k).mapM fun i => lit (n >>> (bits*i))
    scalar ty (← object ((← lit k)::limbs))
  | .string s =>
    if s.isEmpty then return ← scalar ty (← lit 1)
    let bs := s.toUTF8
    let bpw := if w32 then 4 else 8
    let ws ← (List.range ((bs.size+bpw-1)/bpw)).mapM fun i => do
      let mut w := 0
      for j in [:bpw] do
        if let some b := bs[bpw*i+j]? then w := w + (b.toNat <<< (8*j))
      lit w
    scalar ty (← object ((← lit bs.size)::ws))
  | _ => throw "invalid arena literal"

private def natIndex (x : Nat) : M Nat := do
  -- A boxed natural exceeds the largest addressable array.
  let lim := if ← isW32 then 2^31-1 else 2^63-1
  select (← odd x) (← halfWord x) (← lit lim)

private def relation (opName : String) (c : Nat) : M Nat := do
  match opName with
  | "beq" | "decEq" => alu .eq c (← lit 1)
  | "blt" | "decLt" => alu .eq c (← lit 0)
  | "ble" | "decLe" => alu .le c (← lit 1)
  | _ => throw s!"unknown comparison {opName}"

private def natural (name : String) (xs : List Nat) : M Nat := do
  match name,xs with
  | "zero",[] => lit 1
  | "succ",[x] => runOp `add [x,← lit 3]
  | "log2",_ => runOp `log xs
  | "repr",[x] => runOp `decimal [x,← lit 0]
  | "toUInt8",_ | "toUInt16",_ | "toUInt32",_ | "toUInt64",_ | "toUSize",_ => runOp `low xs
  | "add",_ | "sub",_ | "mul",_ | "testBit",_ | "pow",_ | "gcd",_ => runOp name.toName xs
  | "div",_ | "mod",_ => runOp `divide (xs ++ [← lit (if name == "div" then 0 else 1)])
  | "shiftLeft",_ | "shiftRight",_ =>
    runOp `shift (xs ++ [← lit (if name == "shiftLeft" then 1 else 0)])
  | "land",_ | "lor",_ | "xor",_ =>
    runOp `combine ((← lit (2+["land","lor","xor"].idxOf name))::xs)
  | _,_ => relation name (← runOp `cmp xs)

private def integer (name : String) (xs : List Nat) : M Nat := do
  match name,xs with
  | "ofNat",[x] | "negSucc",[x] => runOp `box [← lit (if name == "ofNat" then 0 else 1),x]
  | "natAbs",_ => runOp `absNat xs
  | "neg",_ => runOp `intNeg xs
  | "toNat",[x] => select (← readAt (← halfWord x)) (← lit 1) (← fieldWord x 0)
  | "repr",[x] =>
    let sign ← readAt (← halfWord x)
    runOp `decimal [← runOp `absNat xs,sign]
  | _,_ =>
    let ops := ["add","sub","mul","tdiv","tmod","ediv","emod"]
    if ops.contains name then runOp `signed (xs ++ [← lit (ops.idxOf name)])
    else relation name (← runOp `intCmp xs)

private def stringOp (name : String) (xs : List Nat) : M Nat := do
  match name,xs with
  | "mk",_ | "ofList",_ => runOp `strOfList xs
  | "toList",_ => runOp `strList xs
  | "append",_ => runOp `strAppend xs
  | "toUTF8",_ | "toByteArray",_ => runOp `utf xs
  | "ofByteArray",_ => runOp `strOfBytes xs
  | "utf8ByteSize",[s] => tagged (← readAt (← halfWord s))
  | "isEmpty",[s] => alu .eq s (← lit 1)
  | "beq",_ | "decEq",_ => runOp `strEq xs
  | "length",_ => runOp `length xs
  | "push",_ => runOp `strPush xs
  | "memcmpStr",[a,b,i,j,k] =>
    let start := fun x => do alu .add (← halfWord x) (← lit 1)
    let posOff := fun x => do halfWord (← fieldWord x 0)
    runOp `memcmp [← start a,← start b,← posOff i,← posOff j,← posOff k]
  | _,_ => throw s!"unsupported String operation {name}"

private def arrayOp (byte : Bool) (name : String) (args : List Value) : M Nat := do
  let xs ← args.mapM fun v => do
    if v.ty == .arena .nat then return (v.reg,true)
    return (← wide v,false)
  let index := fun (x : Nat × Bool) => if x.2 then natIndex x.1 else pure x.1
  let b ← lit (if byte then 1 else 0)
  let one ← lit 1
  let zeroReg ← lit 0
  match name,xs with
  | "empty",_ | "mkEmpty",_ | "emptyWithCapacity",_ => return one
  | "mk",[a] =>
    if byte then runOp `convert [a.1,zeroReg,one,zeroReg] else runOp `ofList [a.1,one,b]
  | "size",[a] | "usize",[a] =>
    let n ← readAt (← halfWord a.1)
    if name == "usize" then return n else tagged n
  | "push",[a,x] => runOp `push [a.1,x.1,b]
  | "push",[a] => runOp `push [a.1,one,b]
  | "get!",[d,a,i] | "get!Internal",[d,a,i] => runOp `arrayGet [a.1,← index i,b,d.1,zeroReg]
  | "getD",[a,i,d] => runOp `arrayGet [a.1,← index i,b,d.1,zeroReg]
  | "get?",[a,i] => runOp `arrayGet [a.1,← index i,b,one,one]
  | "get",[a,i] | "getInternal",[a,i] | "get!",[a,i] | "get!Internal",[a,i] | "uget",[a,i] =>
    runOp `getAt [a.1,← index i,b]
  | "set",[a,i,x] | "uset",[a,i,x] | "set!",[a,i,x] | "setIfInBounds",[a,i,x] =>
    runOp `arraySet [a.1,← index i,x.1,b]
  -- Array.modify clears an erased slot before computing its replacement.
  | "set",[a,_] | "uset",[a,_] => return a.1
  | "replicate",[n,x] => runOp `replicate [← index n,x.1,b]
  | "replicate",[n] => runOp `replicate [← index n,one,b]
  | "extract",[a,i,j] => runOp `slice [a.1,← index i,← index j,b]
  | "append",[a,d] => runOp `append [a.1,d.1,b]
  | "toList",[a] => runOp `convert [a.1,b,← lit 2,one]
  | "reverse",[a] => runOp `convert [a.1,b,b,one]
  | "data",[a] => runOp `convert [a.1,one,zeroReg,zeroReg]
  | "copySlice",[a,i,d,j,n,_] => runOp `copySlice [a.1,← index i,d.1,← index j,← index n]
  | "swap",[a,i,j] | "swapIfInBounds",[a,i,j] => runOp `swap [a.1,← index i,← index j,b]
  | "pop",[a] => runOp `pop [a.1,b]
  | _,_ => throw s!"unsupported array operation {name} with {args.length} arguments"

private def arenaIntrinsic (ty : FoTy) (n : Lean.Name) (args : List Value) : M Value := do
  let ns := n.getPrefix
  let name := n.getString!
  let w32 ← isW32
  if (`LambekStd).isPrefixOf n then return ← intrinsic ty n args u64Helper
  if n == `outOfBounds || n == `panicCore then
    if ty == .erased then return { ty }
    let some d := args.head? | throw s!"missing default for {n}"
    return d
  if ns == `Array || ns == `ByteArray then
    return ← narrow ty (← arrayOp (ns == `ByteArray) name args)
  if w32 && (n == `Nat.toUInt64 || ((name == "ofNat" || name == "ofNatLT") && ty == .scalar .u64)) then
    let [v,lo,hi] ← unpack (← helper `u64FromNat [args[0]!.reg]) | throw "bad u64FromNat result"
    setArena v
    return u64Pair lo.reg hi.reg
  if w32 && name == "toNat" && args[0]!.ty == .scalar .u64 then
    return ← scalar ty (← runOp `u64ToNat [args[0]!.vs[0]!, args[0]!.vs[1]!])
  if w32 && name == "toUSize" then
    let x := args[0]!
    return ← scalar ty (← if x.ty == .scalar .u64 then pure x.vs[0]! else toWord x.reg)
  if w32 && name == "compare" && args[0]!.ty == .scalar .u64 then
    let k ← alu .add (← u64Lt args[1]! args[0]!) (← u64Le args[1]! args[0]!)
    return ← narrow ty (← tagged k)
  if [`UInt8,`UInt16,`UInt32,`UInt64,`Bool,`Char,`USize].contains ns &&
      !["ofNat","ofNatLT","toNat","toUSize","repr","compare","mk","ofNatAux"].contains name then
    return ← arithmetic ty n args u64Helper
  let xs ← args.mapM wide
  if ns == `Nat then return ← narrow ty (← natural name xs)
  if ns == `Int then return ← narrow ty (← integer name xs)
  if ns == `String || n == `String.Slice.Pattern.Internal.memcmpStr then
    return ← narrow ty (← stringOp name xs)
  if n == `List.toArray then return ← narrow ty (← arrayOp false "mk" args)
  if n == `getObjTagNat then return ← narrow ty (← tagged (← tagWord xs[0]!))
  if n == `System.Platform.getNumBits then
    return ← narrow ty (← object [← lit 0,← lit (if w32 then 65 else 129)])
  if ns == `Char then
    if name == "mk" then return ← narrow ty xs[0]!
    if name == "ofNat" || name == "ofNatAux" then
      let x ← natIndex xs[0]!
      let ok ← alu .or (← alu .lt x (← lit 0xd800))
        (← alu .and (← alu .le (← lit 0xe000) x) (← alu .lt x (← lit 0x110000)))
      return ← narrow ty (← select ok x (← lit 0))
  if name == "ofNat" || name == "ofNatLT" then return ← narrow ty (← runOp `low xs)
  if name == "toNat" then return ← narrow ty (← runOp `fromWord xs)
  if name == "toUSize" then return ← narrow ty xs[0]!
  if n == `USize.repr then
    return ← narrow ty (← runOp `decimal [← runOp `fromWord xs,← lit 0])
  if name == "compare" then
    let x := xs[0]!
    let y := xs[1]!
    let k ← alu .add (← alu .lt y x) (← alu .le y x)
    return ← narrow ty (← tagged k)
  if ns == `Char || ns == `USize then return ← arithmetic ty n args u64Helper
  intrinsic ty n args u64Helper

private def arenaCall (ty : FoTy) (fn : Nat) (args : List Value) : M Value := do
  let ps := pools args
  let inst ← schedule fn ps
  let v ← fresh (← vecTyM)
  let x ← fresh ty (← retPools fn ps)
  discard <| directCall inst.id ((← arena)::args) (tensor v x) (← extras fn ps)
  setArena v
  return x

private def arenaCases (v : Value) (kind : ArenaTy) (alts : List FoAlt)
    (fallback : Option FoExpr) (lowerBody : FoExpr → M Expr) : M Expr := do
  let count ← match kind with
    | .adt i => pure (← get).p.adts[i]!.ctors.length
    | .nat | .int => pure 2
    | _ => throw "invalid arena case"
  if alts.isEmpty then return ← lowerBody (fallback.getD .unreachable)
  let tag ← if kind == .nat then do alu .lt (← lit 1) v.reg else tagWord v.reg
  if count > 2 then
    if let [.alt k ps b] := alts then
      let hit ← alu .eq tag (← lit k)
      return ← test hit (do
        for ((x,ty),j) in ps.zipIdx do
          let r ← fieldWord v.reg j
          bindVar x (← narrow ty r)
        lowerBody b) (lowerBody (fallback.getD .unreachable))
  let mut shared := none
  if let some other := fallback then
    if count > alts.length + 1 && !(other matches .unreachable) then
      let t ← target [] []
      let body ← block do
        enter t
        lowerBody other
      emit (.jp t.id t.vals t.caps t.q body ·)
      shared := some t
  let branches ← (List.range count).mapM fun i => block do
    for .alt k ps b in alts do
      if k != i then continue
      for ((x,ty),j) in ps.zipIdx do
        let r ← if kind == .nat then do runOp `sub [v.reg,← lit 3] else fieldWord v.reg j
        bindVar x (← narrow ty r)
      return ← lowerBody b
    if let some t := shared then return ← jump t []
    lowerBody (fallback.getD .unreachable)
  return .branch (.brSwitch tag (count-1)) branches

/-- Register the kind before lowering its children, including recursive
and mutually recursive ADTs. The source vector stays in the arena port. -/
private def compactCall (k : ArenaTy) (mark : Nat) (dst : Value) (w : Nat) : M (Value × Nat) := do
  let id ← match (← get).compact.find? (·.1 == k) with
    | some (_,id) => pure id
    | none => do
      let id ← freshFunc
      modify fun s => { s with compact := s.compact.push (k,id) }
      pure id
  let vt ← vecTyM
  let src' ← fresh vt
  let dst' ← fresh vt
  let out ← fresh (← wordTyM)
  discard <| directCall id [← arena,← word mark,dst,← word w] (tensor src' (tensor dst' out))
  setArena src'
  return (dst',out.reg)

private def compactExit (k : ArenaTy) (mark : Nat) (res : Value) : M Value := do
  let vt ← vecTyM
  let src ← arena
  let after ← toWord src.vs[1]!
  let [next,x] ← region [← fresh vt,← fresh res.ty] src.cs (fun done => do
    let keep := jump done [src,res]
    -- Every ArenaTy encodes references as doubled indices. An odd root
    -- has no outgoing arena edges, so the whole suffix can be discarded.
    let rewind := do jump done [← truncateVec src mark,res]
    test (← alu .le after mark) keep (do
      test (← odd res.reg) rewind (do
        allocate vt (← lit 4096) (fun tmp => do
          let (tmp,w) ← compactCall k mark tmp res.reg
          let pre ← truncateVec (← arena) mark
          let out ← runtimeCall `appendVec [pre,tmp]
          jump done [out,← scalar res.ty w]) keep)))
    | throw "invalid compact exit"
  setArena next
  return x

-- Linking can promote a product to registers, for example when it
-- carries a linear buffer. Rewinding is safe only for a reference-free pack.
private partial def arenaFree (adts : Array FoAdt) : FoTy → Bool
  | .arena _ => false
  | .adt i => adts[i]!.ctors.all fun c => c.retained.all (arenaFree adts)
  | _ => true

private def lowerRhs (ty : FoTy) : FoRhs → M Value
  | .erased => return { ty }
  | .var x => lookup x
  | .lit l => do
    if ty matches .arena _ then return ← arenaLiteral ty l
    let v ← literal l
    if (← isW32) && ty == .scalar .u64 then
      return u64Pair (← litW (v % 2^32) .u32) (← litW (v / 2^32) .u32)
    scalar ty (← litW v (widthOf (← getWW) ty))
  | .staticBytes bs => staticBytes bs
  | .staticU16s xs => staticBytes (xs.flatMap fun x => bytesLE x.toNat 2)
  | .staticU32s xs => staticBytes (xs.flatMap fun x => bytesLE x.toNat 4)
  | .alignr imm a b => do vectorOp (.alignr .v128 imm) [] [← lookup a,← lookup b] ty
  | .intrinsic n xs => do
    let borrow := n.getString! != "freeThen"
    let args ← xs.mapM fun x => lookup x borrow
    if (← get).loc.arena.isSome then arenaIntrinsic ty n args else intrinsic ty n args
  | .arenaCompact f xs | .arenaMark f xs => do
    let mark ← toWord (← arena).vs[1]!
    let res ← arenaCall ty f (← xs.mapM lookup)
    if let .arena k := ty then return ← compactExit k mark res
    unless arenaFree (← get).p.adts ty do throw "arena reference in register pack at region exit"
    setArena (← truncateVec (← arena) mark)
    return res
  | .call f xs => do
    let args ← xs.mapM lookup
    if (← get).loc.arena.isSome then arenaCall ty f args else call ty f args
  | .withMutSlice f v a => do withMutSlice f (← lookup v) (← lookup a)
  | .forkJoin2Mut f s m a b => do
    forkJoin2Mut f (← lookup s) (← lookup m) (← lookup a) (← lookup b)
  | .forkJoin2 f r l h a b => do
    forkJoin2 ty f [← lookup r] none (← lookup l) (← lookup h) (← lookup a) (← lookup b)
  | .forkJoin2Work f r s t k l h a b => do
    forkJoin2 ty f (← [r,s,t].mapM lookup) (some (← lookup k))
      (← lookup l) (← lookup h) (← lookup a) (← lookup b)
  | .ctor _ k xs => do
    let args ← xs.mapM lookup
    if ty matches .arena _ then
      if args.isEmpty then return ← scalar ty (← lit (2*k+1))
      return ← scalar ty (← object ((← lit k)::(← args.mapM wide)))
    construct ty k args
  | .proj _ _ i x => do
    if (← get).loc.vars[x]?.any (fun v => v.ty matches .arena _) then
      return ← narrow ty (← fieldWord (← lookup x).reg i)
    if let some fs := (← get).loc.fields[x]? then
      return ← operand fs[i]! false ((← get).uses[x]? == some 1)
    let fs ← unpack (← lookup x)
    return fs[i]!

private def finish (v : Value) : M Expr := do
  discardExcept
  cleanup
  let ret := (← get).ret
  let v := (← get).loc.arena.elim v (tensor · v)
  let cs ← (v.cs ++ (← get).extra).mapM findCap
  return .ret v.vs cs (witnesses ret.q v.q)

/-- A deposit created inside an arm can outlive that arm. Quantify its
backing cell and pool together at the join. Only the original pointer
needs a runtime slot, even if the argument is a slice of the deposit. -/
private def cleanupArg (a : Cleanup) : M Value := do
  let b := a.buf
  let some ptr := b.vt.head? | throw "missing cleanup pointer"
  let some spare := b.ct[2]? | throw "missing spare type"
  let some base := b.ct.head? | throw "missing base type"
  return { q := { b.q with pools := [a.ref] }, vs := [b.reg], vt := [ptr]
           cs := [b.cs[0]!,b.cs[2]!,a.pool,a.ticket]
           ct := [base,spare,poolTy (.var a.ref),reclaimTy b a.ref] }

private def sourceJump (j : Nat) (args : List Value) : M Expr := do
  let some depth := (← get).loc.depths[j]? | throw s!"unknown join {j}"
  let l := (← get).loc
  let args := l.arena.toList ++ args
  let captures := l.captures[j]?.getD []
  discardExcept captures
  let args := args ++ (← captures.mapM fun key => do
    let some v := l.copies.lookup key | throw "missing captured feature"
    pure v)
  let all := (← get).loc.clean
  let inner := all.take (all.length - depth)
  let ps := (pools args).eraseDups
  for a in inner do
    unless ps.contains (.var a.ref) do redeem a
  let kept := ps.filterMap fun r => inner.find? (fun a => decide (r = .var a.ref))
  let actual := args ++ (← kept.mapM cleanupArg)
  if let some t := (← get).joins[j]? then return ← jump t actual
  let hidden ← kept.mapM fun _ => do
    return Cleanup.mk (← fresh bufTy) (← freshPool) (← cr) (← cr)
  let subst := (kept.zip hidden).map fun (a,b) => (a.ref,PoolRef.var b.ref)
  let formals ← args.mapM fun a => freshLike a (a.ps.map (PoolRef.subst subst))
  let t ← target (formals ++ (← hidden.mapM cleanupArg)) (keys actual)
  modify fun s => { s with joins := s.joins.insert j t, pending := s.pending.insert j hidden }
  jump t actual

/-- Mono gives values and joins distinct IDs. Count both in one traversal so
literal tags erased by allocTag normalization never reach even unoptimized IR. -/
private partial def countUses (m : Std.HashMap Nat Nat) : FoExpr → Std.HashMap Nat Nat
  | .jmp j xs => add (j :: xs)
  | .ret x => add [x]
  | .letVal _ _ r k =>
    let xs := match r with
      | .var x | .proj _ _ _ x => [x]
      | .alignr _ a b => [a,b]
      | .withMutSlice _ v a => [v,a]
      | .forkJoin2Mut _ s m a b => [s,m,a,b]
      | .forkJoin2 _ r l h a b => [r,l,h,a,b]
      | .forkJoin2Work _ r s t k l h a b => [r,s,t,k,l,h,a,b]
      | .intrinsic _ xs | .call _ xs | .arenaMark _ xs | .arenaCompact _ xs | .ctor _ _ xs => xs
      | _ => []
    countUses (add xs) k
  | .letJp _ _ a b => countUses (countUses m a) b
  | .cases x _ arms d =>
    let counts := arms.foldl (fun acc (.alt _ _ b) => countUses acc b) (add [x])
    d.elim counts (countUses counts)
  | .unreachable => m
where
  add (xs : List Nat) : Std.HashMap Nat Nat :=
    xs.foldl (fun acc x => acc.insert x (acc[x]?.getD 0 + 1)) m

private partial def lower : FoExpr → M Expr
  | .unreachable =>
    -- No trap authority is implicit. The empty path has no normal exit.
    loop [] fun t _ => again t []
  | .ret x => do finish (← lookup x)
  | .jmp j xs => do
    let args ← xs.mapM lookup
    if let some (ps,body) := (← get).loc.singles[j]? then
      bindVars ps args
      return ← lower body
    sourceJump j args
  | .letVal x ty r k => do
    if (r matches .lit _) && !(← get).uses.contains x then return ← lower k
    if let .call f xs := r then
      if let .ret y := k then
        if let some t := (← get).recur then
          if x == y && f == (← get).self.fn then
            let args ← xs.mapM lookup
            if pools args == pools t.args then
              discardExcept
              cleanup
              return ← again t ((← get).loc.arena.toList ++ args)
            if (← get).loc.arena.isSome then return ← finish (← arenaCall ty f args)
            return ← finish (← call ty f args)
    bindVar x (← lowerRhs ty r)
    lower k
  | .letJp j ps body cont => do
    if (← get).uses[j]? == some 1 then
      localMap fun l => { l with singles := l.singles.insert j (ps,body) }
      return ← lower cont
    -- Native join points have no call ABI or stack-argument restrictions.
    -- The first incoming edge establishes their exact residual frame.
    let captures := (← get).loc.copies.map Prod.fst
    let e ← block do
      localMap fun l => { l with depths := l.depths.insert j l.clean.length
                                 captures := l.captures.insert j captures }
      lower cont
    let some t := (← get).joins[j]? | return e
    let b ← block do
      enter t
      let hidden := (← get).pending[j]?.getD []
      let args := t.args.drop (← get).loc.arena.toList.length
      if (← get).loc.arena.isSome then setArena t.args[0]!
      localMap fun l => { l with clean := hidden ++ l.clean
                                 copies := captures.zip (args.drop ps.length) }
      bindVars ps args
      lower body
    return .jp t.id t.vals t.caps t.q b e
  | .cases x _ alts fallback => do
    if let some fields := (← get).loc.fields[x]? then
      for .alt k ps b in alts do
        if k == 0 then
          bindVars ps (← fields.mapM fun f => do operand f false ((← get).uses[x]? == some 1))
          return ← lower b
      return ← lower (fallback.getD .unreachable)
    let v ← lookup x
    if let .arena kind := v.ty then return ← arenaCases v kind alts fallback lower
    let mut shared := none
    if let .adt i := v.ty then
      if let some other := fallback then
        if (← get).p.adts[i]!.ctors.length > alts.length + 1 && !(other matches .unreachable) then
          let t ← target [] v.cs
          let body ← block do
            enter t
            lower other
          emit (.jp t.id t.vals t.caps t.q body ·)
          shared := some t
    casesOf v fun i fields => do
      for .alt k ps b in alts do
        if k == i then
          bindVars ps fields
          return ← lower b
      fields.forM weaken
      if let some t := shared then return ← jump t []
      lower (fallback.getD .unreachable)

/-- Renumber handles registers, capabilities and package binders. Number
the two range namespaces here too. A join body precedes its incoming
edges even though the builder sees the edges first. Signature binders and
the formal side of call and pack substitutions stay fixed. -/
private structure Ranges where
  cell : Passes.Numbering := .empty
  pos : Passes.Numbering := .empty

private abbrev R := StateM Ranges

private def newCell (c : Nat) : R Nat := do
  let s ← get
  set { s with cell := s.cell.bind c }
  return s.cell.next

private def newPos (p : Nat) : R Nat := do
  let s ← get
  set { s with pos := s.pos.bind p }
  return s.pos.next

private def bindRanges (q : NomQuant) : R NomQuant := do
  return { q with cells := ← q.cells.mapM newCell, pos := ← q.pos.mapM newPos }

private def Ranges.atPos (r : Ranges) (p : PosExpr) :=
  PosExpr.shift p.delta (.var (r.pos.image p.baseVar))

private def Ranges.wits (r : Ranges) (w : ExistsWits) (edge : Bool) : ExistsWits :=
  { w with
    cells := w.cells.map fun (k,c) => (if edge then r.cell.image k else k, r.cell.image c)
    pos := w.pos.map fun (k,p) => (if edge then r.pos.image k else k, r.atPos p) }

private def Ranges.val (r : Ranges) : V → V
  | .ptr e (.cell c) l h => .ptr e (.cell (r.cell.image c)) (r.atPos l) (r.atPos h)
  | .ptr e o l h => .ptr e o (r.atPos l) (r.atPos h)
  | .len s l h => .len s (r.atPos l) (r.atPos h)
  | .isOne s l h => .isOne s (r.atPos l) (r.atPos h)
  | v => v

private def Ranges.cap (r : Ranges) : C → C
  | .base c l h => .base (r.cell.image c) (r.atPos l) (r.atPos h)
  | .atomic t c l h q => .atomic t (r.cell.image c) (r.atPos l) (r.atPos h) q
  | .mem e c l h m => .mem e (r.cell.image c) (r.atPos l) (r.atPos h) m
  | .reclaim p e c l h m => .reclaim p e (r.cell.image c) (r.atPos l) (r.atPos h) m
  | c => c

private def rangeMem : MemOp → R MemOp
  | .splitCut a b m i n => return .splitCut a b (← newPos m) i n
  | .splitIdxPos a b d l h i n => return .splitIdxPos a b d (← newPos l) (← newPos h) i n
  | .staticPtr p n l h id => return .staticPtr p n (← newPos l) (← newPos h) id
  | .openPack k ps pv q xs c vs zs cs =>
    return .openPack k ps pv (← bindRanges q) xs c vs zs cs
  | .mkPack k ps i pv w tag ds tok xs zs cs =>
    return .mkPack k ps i pv ((← get).wits w false) tag ds tok xs zs cs
  | m => pure m

private def Ranges.subst (r : Ranges) (σ : CallSubst) : CallSubst :=
  { σ with cells := σ.cells.map fun (i,c) => (i,r.cell.image c)
           pos := σ.pos.map fun (i,p) => (i,r.atPos p) }

private def rangeCond : NarrowCond → R NarrowCond
  | .brSpawn f vs cs sync h d t σ => return .brSpawn f vs cs sync h d t ((← get).subst σ)
  | .brAllocCell n a s c l h d p al m b =>
    return .brAllocCell n a s (← newCell c) (← newPos l) (← newPos h) d p al m b
  | .brTakeBytes n k m a b => return .brTakeBytes n k (← newPos m) a b
  | .brUnconsLen n m eq a b => return .brUnconsLen n (← newPos m) eq a b
  | .brLtIdx i j n l h pre one post rem =>
    return .brLtIdx i j n (← newPos l) (← newPos h) pre one post rem
  | .brOpenPack k ps pv tag xs tok arms => do
    let arms ← arms.mapM fun a => do return { a with binders := ← bindRanges a.binders }
    return .brOpenPack k ps pv tag xs tok arms
  | c => pure c

private partial def numberRanges : Expr → R Expr
  | .step (.mem m) k => return .step (.mem (← rangeMem m)) (← numberRanges k)
  | .step i k => return .step i (← numberRanges k)
  | .call f vs cs ds es σ q k => do
    let σ := (← get).subst σ
    return .call f vs cs ds es σ (← bindRanges q) (← numberRanges k)
  | .threadJoin tid h vs cs q k =>
    return .threadJoin tid h vs cs (← bindRanges q) (← numberRanges k)
  | .jp j vs cs q body cont => do
    let q ← bindRanges q
    let r ← get
    return .jp j (vs.map fun (i,v) => (i,r.val v)) (cs.map fun (i,c) => (i,r.cap c)) q
      (← numberRanges body) (← numberRanges cont)
  | .loop xs ys w vs cs q body => do
    let q ← bindRanges q
    let r ← get
    return .loop xs ys (r.wits w true) (vs.map fun (i,v) => (i,r.val v))
      (cs.map fun (i,c) => (i,r.cap c)) q (← numberRanges body)
  | .branch c arms => return .branch (← rangeCond c) (← arms.mapM numberRanges)
  | .jmp j vs cs w => return .jmp j vs cs ((← get).wits w true)
  | .contLoop vs cs w => return .contLoop vs cs ((← get).wits w true)
  | .ret vs cs w => return .ret vs cs ((← get).wits w false)
  | e => pure e


private def buildFunction (inst : Instance) (paramTys : List FoTy) (retTy : FoTy)
    (body : List Value → M Expr) (retVecs := 0) : M Func := do
  let count := (dynamic inst.ps).length
  modify fun s => { s with
    loc := {}, v := 0, c := 0, cell := 0, pos := 0, pack := 0,
    pool := count, j := 0, joins := {}, pending := {}, uses := {},
    recur := none, self := inst, shared := {}, slice := {} }
  let share := if inst.worker then some (ShareExpr.varExpr count) else none
  let args ← params paramTys inst.ps share
  let q := names args
  let paramVals := args.flatMap fun a => a.vs.zip a.vt
  let ts ← extras inst.fn inst.ps
  let ks ← ts.mapM fun _ => cr
  let paramCaps := (args.flatMap fun a => a.cs.zip a.ct) ++ ks.zip ts
  for (k,t) in paramCaps do bindCap k k t
  let top ← cr
  bindCap top top (.stackTop 0 0)
  let rs ← retPools inst.fn inst.ps
  let vectors ← (List.replicate retVecs (← vecTyM)).mapM fun t => fresh t
  let ret ← if inst.worker || paramTys.contains sliceTy then freshThreaded retTy rs else fresh retTy rs
  let ret := vectors.foldr tensor ret
  modify fun s => { s with ret, extra := ks }
  let quant : FuncQuant := { forallNoms := { q.toNomSet with pool := List.range count ++ q.pools }
                             forallPos := q.pos, forallShares := List.range (count + share.toList.length)
                             existsQuant := ret.q }
  -- Keep the worker pointer and singleton witness invariant even through
  -- recursive loops. The capability itself remains an explicit linear port.
  let locals := args.map fun v => if v.fractional || v.isSlice then { v with vs := [], vt := [], q := {} } else v
  let body ← block (body locals)
  let ordered : R Expr := do
    discard <| bindRanges (q.append ret.q)
    numberRanges body
  let body := (ordered.run {}).1
  return { id := inst.id, paramVals, paramCaps, quant, retVals := ret.vt, retCaps := ret.ct ++ ts
           body, numVals := 0, numCaps := 0, numPacks := 0 }

-- Compaction keeps the input in the ordinary linear arena port. All
-- destination indices stay relative to the temporary vector until encoded.
private def relocated (mark offset : Nat) : M Nat := do
  let i ← alu .add mark offset
  alu .add i i

private def compactReturn (dst : Value) (x : Nat) : M Expr := do
  finish (tensor dst (← word x))

private def compactObject (mark : Nat) (dst : Value) (xs : List Nat) : M Expr := do
  let p ← toWord dst.vs[1]!
  compactReturn (← writeWords dst xs) (← relocated mark p)

private def copyRaw (dst : Value) (start count : Nat) : M Value := do
  let [src,dst] ← unpack (← runtimeCall `copyRawWords [← arena,dst,← word start,← word count])
    | throw "invalid raw copy result"
  setArena src
  return dst

private def compactField (ty : FoTy) (mark : Nat) (dst : Value) (w : Nat) : M (Value × Nat) := do
  match ty with
  | .arena k => compactCall k mark dst w
  | .scalar .u64 => if ← isW32 then compactCall .u64 mark dst w else pure (dst,w)
  | .scalar _ => pure (dst,w)
  | _ => throw s!"unsupported compact field {repr ty}"

private def keepWord (w mark : Nat) : M Nat := do
  alu .or (← odd w) (← alu .lt (← halfWord w) mark)

/-- The spine is a loop even when the head is itself a recursive ADT.
A zero slot denotes the first node, whose address becomes the result. -/
private def compactList (headTy : FoTy) (mark : Nat) (dst : Value) (w : Nat) : M Expr := do
  let zero ← word (← lit 0)
  loop [← arena,dst,← word w,zero,zero] fun t args => do
    let [src,dst,cur,first,slot] := args | throw "invalid spine loop"
    setArena src
    let initial ← alu .eq slot.reg zero.reg
    test (← keepWord cur.reg mark) (do
      let dst ← runtimeCall `linkTail [dst,slot,cur]
      compactReturn dst (← select initial cur.reg first.reg)) (do
      let hd ← fieldWord cur.reg 0
      let tl ← fieldWord cur.reg 1
      let (dst,hd) ← compactField headTy mark dst hd
      let p ← toWord dst.vs[1]!
      let one ← lit 1
      let dst ← writeWords dst [one,hd,one]
      let ptr ← relocated mark p
      let dst ← runtimeCall `linkTail [dst,slot,← word ptr]
      let first ← select initial ptr first.reg
      again t [← arena,dst,← word tl,← word first,← word (← alu .add p (← lit 2))])

/-- Allocate the entire table before traversing children. Recursive growth
may move both buffers, so only word offsets are live across calls. -/
private def compactTable (kind : ArenaTy) (mark : Nat) (dst : Value)
    (base root count slots : Nat) : M Value := do
  let vt ← vecTyM
  let dst ← runtimeCall `blank [dst,← word slots]
  let src ← arena
  let [src,dst] ← region [← fresh vt,← fresh vt] (src.cs ++ dst.cs) (fun done => do
    loop [src,dst,← word (← lit 0)] fun t args => do
      let [src,dst,i] := args | throw "invalid table loop"
      setArena src
      test (← alu .lt i.reg count) (do
        let child ← readAt (← alu .add root i.reg)
        let (dst,x) ← compactCall kind mark dst child
        let dst ← access vt dst (← alu .add base i.reg) (some x)
        again t [← arena,dst,← word (← alu .add i.reg (← lit 1))]) (jump done [src,dst]))
    | throw "invalid table result"
  setArena src
  return dst

private def compactArray (kind : ArenaTy) (elemTy : Option ArenaTy) (mark : Nat)
    (dst : Value) (w n : Nat) : M Expr := do
  let shift ← fieldWord w 0
  let root ← fieldWord w 1
  let p ← toWord dst.vs[1]!
  let header := fun (v : Value) (offset : Nat) => do
    compactObject mark v [n,shift,← alu .add mark offset]
  test shift (do
    let one ← lit 1
    let count ← readAt (← alu .sub root one)
    let base ← alu .add p one
    let dst ← writeWords dst [count]
    header (← compactTable kind mark dst base root count count) base) (do
    let slots ← lit (if kind == .byteArray && !(← isW32) then 8 else 16)
    let dst ← match elemTy with
      | none => copyRaw dst root slots
      | some k => compactTable k mark dst p root n slots
    header dst p)

private def compactAdt (ctors : List FoCtor) (mark : Nat) (dst : Value) (w tag : Nat) : M Expr := do
  let arms ← ctors.mapM fun c => block do
    -- Nullary constructors are immediate and cannot reach this switch.
    if c.retained.isEmpty then return ← compactReturn dst w
    let mut out := dst
    let mut fields := []
    for (ty,i) in c.retained.zipIdx do
      let (next,x) ← compactField ty mark out (← fieldWord w i)
      out := next
      fields := x :: fields
    compactObject mark out (tag :: fields.reverse)
  if let [arm] := arms then return arm
  return .branch (.brSwitch tag (arms.length-1)) arms

private def compactFunction (kind : ArenaTy) (id : FuncId) : M Func := do
  let vt ← vecTyM
  let wt ← wordTyM
  buildFunction ⟨id,id,[],false⟩ [vt,wt,vt,wt] wt (fun args => do
    let [src,m,dst,x] := args | throw "invalid compact parameters"
    setArena src
    let mark := m.reg
    let w := x.reg
    if let .adt i := kind then
      if let [[],[hd,.arena (.adt tail)]] := (← get).p.adts[i]!.ctors.map FoCtor.retained then
        if tail == i then return ← compactList hd mark dst w
    test (← keepWord w mark) (compactReturn dst w) (do
      let idx ← halfWord w
      if kind == .u64 then
        let p ← toWord dst.vs[1]!
        let dst ← copyRaw dst idx (← lit 2)
        return ← compactReturn dst (← relocated mark p)
      let h ← readAt idx
      match kind with
      | .nat | .string =>
        let n ← if kind == .nat then pure h else
          if ← isW32 then alu .shr (← alu .add h (← lit 3)) (← lit 2)
          else alu .shr (← alu .add h (← lit 7)) (← lit 3)
        let p ← toWord dst.vs[1]!
        let dst ← copyRaw dst idx (← alu .add n (← lit 1))
        compactReturn dst (← relocated mark p)
      | .int =>
        let (dst,mag) ← compactCall .nat mark dst (← fieldWord w 0)
        compactObject mark dst [h,mag]
      | .byteArray => compactArray kind none mark dst w h
      | .array k => compactArray kind k mark dst w h
      | .adt i => compactAdt (← get).p.adts[i]!.ctors mark dst w h
      | .u64 => throw "unreachable")) 2

private def function (inst : Instance) (f : FoFunc) : M Func := do
  let withArena := (← get).arenaStart.any (· ≤ f.id)
  let bindInputs := fun (args : List Value) => do
    if withArena then setArena args[0]!
    bindVars f.params (if withArena then args.drop 1 else args)
  let tys := f.params.map Prod.snd
  let vt ← vecTyM
  buildFunction inst (if withArena then vt::tys else tys) f.retTy (fun args => do
    modify fun s => { s with uses := countUses {} f.body }
    if f.isRecursive then
      return ← loop args fun t vs => do
        modify fun s => { s with recur := some t }
        bindInputs vs
        lower f.body
    bindInputs args
    lower f.body) (if withArena then 1 else 0)

private def arenaEntry (entry : FoFunc) (id : FuncId) : M Func := do
  let ps := (← get).todo[0]!.ps
  let vt ← vecTyM
  let w32 ← isW32
  let retTy := if w32 && entry.retTy == .scalar .u64 then .scalar .u32 else entry.retTy
  buildFunction ⟨entry.id,id,ps,false⟩ (entry.params.map Prod.snd) retTy fun args => do
    allocate vt (← lit 1024) (fun initial => do
      setArena (← pushVec initial (← lit 0))
      let x ← arenaCall entry.retTy entry.id args
      free (← arena)
      localMap fun l => { l with arena := none }
      if w32 && entry.retTy == .scalar .u64 then
        finish (← scalar (.scalar .u32) x.vs[0]!)
      else finish x) (loop [] fun t _ => again t [])

/-- linbuf_grow consumes the old cell on every path. Only the initialized
prefix is copied, and only the success arm owns the replacement cell. -/
private def linbuf_grow (id : FuncId) (buf ty : FoTy) : M Func := do
  let wt ← wordTyM
  let vt ← vecTyM
  buildFunction ⟨id,id,[],false⟩ [buf,wt] ty fun args => do
    let [b,extra] := args | throw "invalid linbuf_grow parameters"
    let n ← toWord b.vs[1]!
    let need ← alu .add n extra.reg
    let cap ← alu .add n (← toWord b.vs[2]!)
    let step ← if buf == vt then do
        select (← alu .lt cap (← lit 4194304)) cap (← alu .shr cap (← lit 2))
      else pure cap
    let grown ← alu .add cap step
    let limit ← lit ((← wordMax)/(width buf).byteWidth)
    -- Typed capacities are bounded by the byte limit divided by the stride,
    -- so only a byte buffer can wrap when doubling.
    let sat ← if buf == bufTy then do select (← alu .lt grown cap) limit grown
      else smaller grown limit
    let size ← select (← alu .lt need sat) sat need
    let fail : M Expr := do
      free b
      finish (← construct ty 0 [])
    test (← alu .le n need) (allocate buf size (fun dst => do
      let next ← copyCell dst b n
      free b
      finish (← construct ty 1 [next])) fail) fail

private def linbuf_extend_exact (id : FuncId) : M Func := do
  let wt ← wordTyM
  buildFunction ⟨id,id,[],false⟩ [bufTy,wt,wt] bufTy fun args => do
    let [b,dist,count] := args | throw "invalid linbuf_extend_exact parameters"
    finish (← extendExact b dist.reg count.reg)

private def generate : M Prog := do
  let p := (← get).p
  let mut funcs := []
  let mut i := 0
  let some entry := p.funcs.find? (·.id == p.entry) | throw "missing entry function"
  -- Discover reachable specializations from the entry first. This avoids
  -- emitting unused generic copies of static-only table readers.
  let inArena := (← get).arenaStart.isSome
  let mut j := 0
  for root in (if inArena then [entry] else entry :: p.funcs.toList) do
    if (← get).todo.any (·.fn == root.id) then continue
    let n := (root.params.map fun (_,t) => Linear.arity p.adts t).sum
    discard <| schedule root.id ((List.range n).map PoolRef.var)
    -- Each worklist can discover functions in the other one.
    while i < (← get).todo.size || j < (← get).compact.size do
      if i == (← get).todo.size then
        let (kind,id) := (← get).compact[j]!
        funcs := (← compactFunction kind id) :: funcs
        j := j+1
        continue
      let inst := (← get).todo[i]!
      let some f := p.funcs.find? (·.id == inst.fn) | throw s!"unknown function {inst.fn}"
      let g ← try function inst f catch msg => throw s!"{f.origName}: {msg}"
      funcs := g :: funcs
      i := i+1
  let mut main := p.entry
  if inArena then
    main ← freshFunc
    funcs := (← arenaEntry entry main) :: funcs
  for (buf,id,ty) in (← get).grow do
    funcs := (← linbuf_grow id buf ty) :: funcs
  if let some id := (← get).extendExactFn then
    funcs := (← linbuf_extend_exact id) :: funcs
  let s ← get
  return { wordWidth := s.ww, schema := s.layouts.schema, packs := s.layouts.packs, sigs := [], main
           statics := s.statics.reverse, externs := s.externs.reverse, funcs := funcs.reverse
           hasExtern := !s.externs.isEmpty, hasRec := !s.compact.isEmpty || p.funcs.any (·.isRecursive) }

private def valHint : ValTy PoolRef → String
  | .ptr .. => "ptr"
  | .len .. => "len"
  | .idx .. => "idx"
  | .cut .. => "cut"
  | .isOne .. => "one"
  | .eqPos .. => "eqp"
  | .ltPos .. => "ltp"
  | .align .. => "al"
  | .nz => "nz"
  | .fnPtr .. => "fn"
  | .closure .. => "clos"
  | .packTag .. => "tag"
  | .packSlot .. => "slot"
  | .threadId .. => "tid"
  | _ => "arg"

private def capHint : CapTy PoolRef → String
  | .mem .. => "mem"
  | .base .. => "base"
  | .pad .. => "pad"
  | .tagTok .. => "tag"
  | .poolCap .. => "pool"
  | .poolDead .. => "dead"
  | .reclaim .. => "rec"
  | .packCap .. => "pcap"
  | .effect .io => "io"
  | .effect .sync => "sync"
  | .effect .exit => "exit"
  | .effect .tau => "tau"
  | .effect .mmio => "mmio"
  | .feat .. => "feat"
  | .atomic .. => "atom"
  | .opaque .. => "opq"
  | .brand .. => "brand"
  | .stackTop .. => "top"
  | .stackFrame .. => "frame"
  | .threadHandle .. => "th"

private def compactName : ArenaTy → String
  | .nat => "nat"
  | .int => "int"
  | .string => "string"
  | .byteArray => "byteArray"
  | .u64 => "u64"
  | .array none => "array_raw"
  | .array (some k) => "array_" ++ compactName k
  | .adt i => s!"adt_{i}"

private def collectDebugNames (p : FoProg) (s : World) (prog : Prog) (attachParams : Bool) :
    LambekText.DebugNames := Id.run do
  let mut dn : LambekText.DebugNames := {}
  for (tid, _) in prog.schema do
    if let some adt := p.adts[tid]? then
      dn := dn.addType tid adt.name.toString
  for (pid, _) in prog.packs do
    if let some adt := p.adts[pid]? then
      dn := dn.addPack pid adt.name.toString
  for ex in prog.externs do
    if !ex.name.isEmpty then dn := dn.addExtern ex.id ex.name
  for f in prog.funcs do
    let baseName :=
      match s.todo.find? (·.id == f.id) with
      | some inst =>
        match p.funcs.find? (·.id == inst.fn) with
        | some ff => ff.origName.toString
        | none => s!"fn_{f.id}"
      | none =>
        if s.grow.any (fun (_, gid, _) => gid == f.id) then s!"linbuf_grow_{f.id}"
        else if let some (k,_) := s.compact.find? (·.2 == f.id) then s!"compact_{compactName k}"
        else if s.extendExactFn == some f.id then s!"linbuf_extend_exact_{f.id}"
        else if f.id == prog.main && s.arenaStart.isSome then "arena_entry"
        else s!"fn_{f.id}"
    let mut fn : LambekText.FuncNames := { name := baseName }
    if attachParams then
      for (v, vt) in f.paramVals do
        fn := fn.addVal v s!"{valHint vt}_{v}"
      for (c, ct) in f.paramCaps do
        fn := fn.addCap c s!"{capHint ct}_{c}"
    dn := dn.addFunc f.id fn
  return dn

/-- Mono preserves the two new records by name. Give a feature field its
zero-slot capability layout and a 512-bit field one vector slot. Layout only
needs the slot count and copyability. Restore exact widths in field order
before emitting any packs, including nested products of four vectors. -/
private def wideLayouts (p : FoProg) (layouts : Layouts) : Except String Layouts := do
  let named (t : FoTy) (n : Lean.Name) : Bool := match t with
    | .adt i => p.adts[i]?.any (·.name == n)
    | _ => false
  unless p.adts.any (fun a => a.name == `LambekStd.Simd512 || a.name == `LambekStd.FeatAvx512) do
    return layouts
  let field (t : FoTy) :=
    if named t `LambekStd.FeatAvx512 then FoTy.handle (.feat .avx512)
    else if named t `LambekStd.Simd512 then .simd256
    else t
  let adts := p.adts.map fun a =>
    { a with ctors := a.ctors.map fun c => { c with fields := c.fields.map field } }
  let ls ← computeLayouts adts
  let widen (ctor : FoCtor) (arm : PackArm) : PackArm := Id.run do
    let mut widths := ctor.fields.filterMap fun t =>
      if named t `LambekStd.Simd512 then some SimdWidth.v512 else t.simdWidth?
    let mut vs := []
    for v in arm.valTypes do
      if let .bits (.vec sh) := v then
        vs := ValTy.bits (.vec { sh with width := widths.headD sh.width }) :: vs
        widths := widths.drop 1
      else vs := v :: vs
    return { arm with valTypes := vs.reverse }
  let packs := ls.packs.map fun (i,d) => (i,{ d with arms := p.adts[i]!.ctors.zipWith widen d.arms })
  validateLayouts ls.schema packs
  return { ls with packs }

/-- Project wide buffer accesses onto the existing byte-buffer borrow and
append rules for ownership checking. Preserve every operand, putting the
unique buffer first. Lowering still sees the original typed intrinsic. -/
private partial def ownershipView : FoExpr → FoExpr
  | .letVal v t r body =>
    let r := match r with
      | .intrinsic n [tok,b,i] =>
        if [`LambekStd.LinBuf.readSimd512,`LambekStd.LinBuf.readSimd512x4,
            `LambekStd.LinBuf.readSimd256x4].contains n then
          FoRhs.intrinsic `LambekStd.LinBuf.readU64LE [b,i,tok]
        else if n == `LambekStd.LinBuf.writeSimd512 then
          .intrinsic `LambekStd.LinBuf.writeU64LE [b,i,tok]
        else r
      | _ => r
    .letVal v t r (ownershipView body)
  | .letJp j ps k b => .letJp j ps (ownershipView k) (ownershipView b)
  | .cases x t alts d =>
    .cases x t (alts.map fun | .alt i ps b => .alt i ps (ownershipView b)) (d.map ownershipView)
  | e => e

private def buildWithNames (p : FoProg) (layouts : Layouts) (summaries : Linear.Summaries)
    (arenaStart : Option Nat := none) (ww : WordWidth := .w64) :
    Except String (Prog × LambekText.DebugNames) := do
  let layouts ← wideLayouts p layouts
  let nextFunc := p.funcs.foldl (fun a f => max a (f.id + 1)) 0
  let packs := layouts.packs.foldr (fun (i,d) ps => (i,typedPack p.adts[i]! d ps) :: ps) []
  let mut runtime := {}
  if let some start := arenaStart then
    for f in p.funcs do
      if f.id < start then runtime := Std.HashMap.insert runtime f.origName.getString!.toName f
  let (raw,st) ← generate.run {
    ww, arenaStart, runtime,
    p, layouts := { layouts with packs }, summaries,
    io := Linear.usesIo p, sync := Linear.usesSync p, nextFunc }
  let prog := Passes.renumberProg raw
  verifyProg prog
  let names := collectDebugNames p st prog true
  return (prog, names)

private def build (p : FoProg) (layouts : Layouts) (summaries : Linear.Summaries)
    (arenaStart : Option Nat := none) (ww : WordWidth := .w64) : Except String Prog :=
  (buildWithNames p layouts summaries arenaStart ww).map Prod.fst

end IRBuilder

def buildProgWithNames (p : FoProg) (layouts : Layouts) (arenaStart : Option Nat := none)
    (ww : WordWidth := .w64) : Except String (LambekSpec.Prog × LambekText.DebugNames) := do
  let ownership := { p with funcs := p.funcs.map fun f => { f with body := IRBuilder.ownershipView f.body } }
  if p.funcs.any (fun f => Linear.arity p.adts f.retTy != 0) then
    IRBuilder.buildWithNames p layouts (← Linear.analyze ownership) arenaStart ww
  else
    Linear.checkProg ownership
    IRBuilder.buildWithNames p layouts {} arenaStart ww

/-- Lower only ownership-checked first-order programs. No unchecked IR
leaves this entry point. -/
def buildProg (p : FoProg) (layouts : Layouts) (arenaStart : Option Nat := none)
    (ww : WordWidth := .w64) : Except String LambekSpec.Prog :=
  (buildProgWithNames p layouts arenaStart ww).map Prod.fst

def buildArenaProgWithNames (p rt : FoProg) (ww : WordWidth := .w64) :
    Except String (LambekSpec.Prog × LambekText.DebugNames) := do
  let (linked,kept) ← Linear.Arena.link rt p
  let layouts ← computeLayouts (linked.adts.mapIdx fun i a =>
    if kept.contains i then a else ⟨a.name,[],[⟨a.name,[]⟩]⟩) false ww
  buildProgWithNames linked { layouts with schema := layouts.schema.filter (fun (i,_) => kept.contains i) }
    (some rt.funcs.size) ww

def buildArenaProg (p rt : FoProg) (ww : WordWidth := .w64) : Except String LambekSpec.Prog :=
  (buildArenaProgWithNames p rt ww).map Prod.fst

end LambekExtract

