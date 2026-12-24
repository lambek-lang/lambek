import LambekBackend.Native.StructMSSA

namespace LambekBackend
open LambekSpec

/-- Eligibility for entry dispatch. AVX2 witnesses leaf 7, not its BMI2 bit. -/
def MSSAFunc.hasBmi2 (arch : ArchId) (f : MSSAFunc) : Bool :=
  arch == .x86_64 && f.feats.contains .avx2

namespace RegAlloc

abbrev Homes := Array (Option AllocLoc)
abbrev Classes := Array (Option VClass)
abbrev Moves := List (MVReg × MVReg)
abbrev Hints := List (MVReg × NativeReg)

def cls (cs : Classes) (x : Nat) := (cs[x]?.join).getD .gpr

def valClasses (cs : Classes) (xs : List Nat) := xs.map (cls cs)

def hints (xs : List Nat) (slots : List CallSlot) : Hints :=
  (xs.zip slots).filterMap fun
    | (x,.reg r _) => some (x,r)
    | _ => none

structure Fixed where
  inputs : Hints := []
  outputs : Hints := []
  clobbers : List NativeReg := []

def bmi2Shift (op : AluOp) (w : IntWidth) : Bool :=
  (w == .u32 || w == .u64) && [.shl,.shr,.sar].contains op

def fixed (arch : ArchId) (i : MSSAInstr) (bmi2 := false) : Fixed :=
  match arch with
  | .aarch64 | .thumbv8m | .riscv32 | .armv6 => {}
  | .x86_64 =>
    let a := NativeReg.x86Gpr .rax
    let d := NativeReg.x86Gpr .rdx
    let b := NativeReg.x86Gpr .rbx
    let c := NativeReg.x86Gpr .rcx
    match i with
    | .divNz rem _ x _ z => ⟨[(x,a)],[(z,if rem then d else a)],[a,d]⟩
    | .divConst n _ _ _ signed x z =>
      if !signed && n.toNat != 0 && n.toNat &&& (n.toNat-1) == 0 then {}
      else ⟨[(x,a)],[(z,a)],[a,d]⟩
    | .alu .umulhi _ x _ z | .alu .smulhi _ x _ z => ⟨[(x,a)],[(z,d)],[a,d]⟩
    | .alu op w _ y _ =>
      -- The cold CL template saves live RCX when installing a different count.
      if bmi2 && bmi2Shift op w then {}
      else if [.shl,.shr,.sar,.rol,.ror].contains op then ⟨[(y,c)],[],[c]⟩ else {}
    | .atomicCas _ _ _ _ x _ old .. => ⟨[(x,a)],[(old,a)],[a]⟩
    | .atomicCas128 _ _ _ x y u v lo hi .. =>
      ⟨[(x,a),(y,d),(u,b),(v,c)],[(lo,a),(hi,d)],[a,d,b,c]⟩
    | .atomicLoad128 _ _ x y _ => ⟨[],[(x,a),(y,d)],[a,d,b,c]⟩
    | .atomicStore128 _ _ x y _ => ⟨[(x,b),(y,c)],[],[a,d,b,c]⟩
    | _ => {}

def runtimeCall (arch : ArchId) : MSSAInstr → Bool
  | .allocCell .. | .freeCell .. | .ioEmit .. => true
  | .divNz .. => !arch.hasHwDiv
  | .atomicWaitEq .. => !arch.isBareMetal
  | _ => false

def unionLive (xs ys : List Nat) := xs ++ ys.filter (!xs.contains ·)

structure Point where
  uses : List Nat := []
  defs : List Nat := []
  liveOut : List Nat := []
  cross : Bool := false
  ordinary : Bool := false
  dotAdd : Bool := false
  /-- Destructive input and, when exchanging inputs is illegal, the other input. -/
  twoAddr : Option (MVReg × Option MVReg) := none
  constraint : Fixed := {}
  prefs : Hints := []
  moves : Moves := []
  loopKey : Option Nat := none
  carried : List Nat := []
  backEdge : Bool := false
  terminal : Bool := false
  closed : Bool := false
  valid : Bool := true
  site : Nat := 0
  regions : List Nat := []
  depth : Nat := 0

def Point.frequency (p : Point) : Nat := 10 ^ min p.depth 6

def Point.through (p : Point) := p.liveOut.filter (!p.defs.contains ·)
def Point.liveIn (p : Point) := unionLive p.uses.eraseDups p.through

inductive Tree where
  | node (point : Point) (children : List Tree)

def Tree.input : Tree → List Nat
  | .node p _ => p.liveIn

structure Target where
  params : MPorts
  captures : List Nat

structure Env where
  arch : ArchId
  cs : Classes
  key : Nat
  joins : Verify.Table Target := .nil
  back : Option Target := none
  bmi2 : Bool := false

def envFor (arch : ArchId) (f : MSSAFunc) : Env :=
  { arch, cs := f.classes, key := f.classes.size, bmi2 := f.hasBmi2 arch }

def transfer (cs : Classes) (xs : List Nat) (t : Option Target) : Point :=
  match t with
  | none => { valid := false }
  | some dst =>
    { uses := xs, liveOut := dst.captures, moves := xs.zip (dst.params.map Prod.fst)
      valid := xs.map (cls cs) == dst.params.map Prod.snd }

def binder (ps : MPorts) (b : Tree) : Tree :=
  .node { defs := ps.map Prod.fst, liveOut := b.input } [b]

/- A loop's free variables F satisfy F = B ∪ F on a back edge, where B
is computed by the body with that edge cut. Keep one formal variable per
lexical depth until the binder removes it. Substitution in preorder also
handles jumps from an inner loop to an enclosing continuation. -/
mutual
def analyze (c : Env) : MSSAExpr → Tree
  | .step i n =>
    let b := analyze c n
    let fx := fixed c.arch i c.bmi2
    let moves := match i with
      | .movReg x y | .slotCast x y => [(x,y)]
      | .divConst _ _ _ _ false x y => if fx.clobbers.isEmpty then [(x,y)] else []
      | _ => []
    -- Retain adjacency for physical contraction. A zero-instruction copy
    -- between the operations must not let us consult the wrong live set.
    let dotAdd := match i,n with
      | .simdOp (.dot4 w signed) [_,_] t _,
          .step (.simdOp (.bin .add sh) [_,u] _ _) _ =>
        t == u && sh.width == w && sh.lane == .u32 &&
          ((c.arch == .x86_64 && w == .v512 && signed) ||
           (c.arch == .aarch64 && w == .v128 && !signed))
      | _,_ => false
    let twoAddr := match i with
      | .alu op w x y _ =>
        -- Word addition already has a three-address LEA lowering.
        if c.arch != .x86_64 || (op == .add && w == .u64) ||
            (c.bmi2 && bmi2Shift op w) || op == .umulhi || op == .smulhi then none
        else some (x,if [.sub,.shl,.shr,.sar,.rol,.ror].contains op then some y else none)
      | _ => none
    .node { dotAdd, twoAddr, uses := i.uses, defs := i.defs, liveOut := b.input, cross := runtimeCall c.arch i
            constraint := fx, moves, ordinary := true
            valid := !i.marker } [b]
  | .call k xs ds a n =>
    let b := analyze c n
    .node { uses := targetRegs k ++ xs, defs := ds, liveOut := b.input, cross := true
            prefs := hints xs a.args ++ hints ds a.rets } [b]
  | .join h ds n =>
    let b := analyze c n
    let a := callABI c.arch .fast [.gpr] (valClasses c.cs ds)
    .node { uses := [h], defs := ds, liveOut := b.input, cross := true
            prefs := hints [h] a.args ++ hints ds a.rets } [b]
  | .spawn _ xs d ok fail =>
    let a := callABI c.arch .fast (valClasses c.cs xs) [.gpr]
    let y := analyze c ok
    let z := analyze c fail
    let r := Tree.node { defs := [d], liveOut := y.input, prefs := hints [d] a.rets } [y]
    .node { uses := xs, cross := true, liveOut := unionLive r.input z.input
            prefs := hints xs a.args } [r,z]
  | .jp j ps body cont =>
    let b := binder ps (analyze c body)
    let n := analyze { c with joins := c.joins.put j ⟨ps,b.input⟩ } cont
    -- Compute captures from the binder first, then number sites in layout order.
    .node { liveOut := n.input, closed := true } [n,b]
  | .loop xs ps body =>
    let next := { c with key := c.key+1, back := some ⟨ps,[c.key]⟩ }
    let b := analyze next body
    let ds := ps.map Prod.fst
    let out := b.input.erase c.key
    .node { uses := xs, defs := ds, liveOut := out, moves := xs.zip ds
            loopKey := some c.key, closed := true
            valid := xs.map (cls c.cs) == ps.map Prod.snd } [b]
  | .branch q arms =>
    let bs := analyzeArms c arms
    .node { uses := q.uses, ordinary := true, liveOut := bs.foldr (fun b t => unionLive b.input t) [] } bs
  | .jmp j xs => .node (transfer c.cs xs (c.joins.get j)) []
  | .contLoop xs =>
    -- Identity wires are still operands for scope, interference and V3.
    -- Only nonidentity components of this parallel copy do work.
    let p := transfer c.cs xs c.back
    let moves := p.moves.filter fun (x,y) => x != y
    .node { p with moves, carried := moves.map Prod.fst, backEdge := true } []
  | .tailCall k xs a =>
    .node { uses := targetRegs k ++ xs, prefs := hints xs a.args, terminal := true } []
  | .ret xs a => .node { uses := xs, prefs := hints xs a.rets, terminal := true } []
  | .exit x => .node { uses := [x], terminal := true, ordinary := true } []
  | .trap => .node { terminal := true } []

def analyzeArms (c : Env) : List MSSAExpr → List Tree
  | [] => []
  | a::as => analyze c a :: analyzeArms c as
end

abbrev Captures := Verify.Table (List Nat)

mutual
def numberTree (env : Captures) (regions : List Nat) (sealedScope : Bool) (depth : Nat)
    (acc : Array Point) : Tree → Array Point
  | .node p children =>
    let out := match env with
      | .nil => p.liveOut
      | _ => p.liveOut.foldr (fun x t => match env.get x with
        | some vs => unionLive vs t
        | none => if t.contains x then t else x::t) []
    let p := { p with liveOut := out, site := acc.size, regions, depth }
    let env := match p.loopKey with
      | some k => env.put k p.through
      | none => env
    let locked := sealedScope || p.closed
    let inside := if p.loopKey.isSome then depth+1 else depth
    numberArms env regions locked (!locked && children.length > 1) inside (acc.push p) children

def numberArms (env : Captures) (regions : List Nat) (locked split : Bool) (depth : Nat)
    (acc : Array Point) : List Tree → Array Point
  | [] => acc
  | b::bs =>
    let rs := if split then acc.size::regions else regions
    numberArms env regions locked split depth (numberTree env rs locked depth acc b) bs
end

def liveness (arch : ArchId) (f : MSSAFunc) : List Point :=
  let b := analyze (envFor arch f) f.body
  let ds := f.params.map Prod.fst
  let entry := Tree.node { defs := ds, liveOut := b.input, prefs := hints ds f.abi.args } [b]
  (numberTree .nil [0] false 0 #[] entry).toList

def pool (a : TargetABI) : RegBank → List NativeReg
  | .gpr => a.allocGprs
  | .vec => a.allocVecs

def regAt (h : Homes) (x : Nat) : Option NativeReg :=
  match h[x]?.join with
  | some (.reg r) => some r
  | _ => none

def homes (f : MSSAFunc) : Homes :=
  f.alloc.foldl (fun h (x,l) => h.setIfInBounds x (some l)) (Array.replicate f.classes.size none)

structure Fact where
  hint : List NativeReg := []
  fixedHints : List (NativeReg × Nat) := []
  partners : List Nat := []
  avoid : List NativeReg := []
  across : Bool := false
  weight : Nat := 0
  split : Bool := false
  recipe : Option RematRecipe := none

-- Sum dynamic uses per physical register, keeping the hottest first.
private def Fact.addFixed (f : Fact) (r : NativeReg) (w : Nat) : Fact :=
  let total := (f.fixedHints.lookup r).getD 0 + w
  let rest := f.fixedHints.filter (·.1 != r)
  let (before,after) := rest.partition (·.2 > total)
  { f with fixedHints := before ++ (r,total)::after }

private def Fact.score (f : Fact) (r : NativeReg) :=
  (f.fixedHints.lookup r).getD 0 + f.hint.count r

abbrev Facts := Array Fact

def fact (s : Facts) (x : Nat) : Fact := s[x]?.getD {}

def addFact (s : Facts) (p : Point) (ids : Verify.Table Nat := .nil) : Facts := Id.run do
  let mut t := s
  let w := p.frequency
  let fx := p.constraint
  for (x,r) in fx.inputs ++ fx.outputs do
    t := t.modify x fun f => f.addFixed r w
  for (x,r) in p.prefs do
    t := t.modify x fun f => { f with hint := r::f.hint }
  for (x,y) in p.moves do
    t := t.modify x fun f => { f with partners := y::f.partners }
    t := t.modify y fun f => { f with partners := x::f.partners }
  -- Live-through values consume capacity but do no work at this point.
  let charged := if p.backEdge then
      (p.moves.filter fun (x,y) => ids.get x != some y).map Prod.fst
    else if !p.ordinary && p.defs.isEmpty && !p.moves.isEmpty then
      (p.moves.filter fun (x,y) => ids.get y != some x).map Prod.fst
    else p.uses
  for x in p.defs ++ (if p.backEdge then charged else p.carried) do
    t := t.modify x fun f => { f with weight := f.weight + w }
  for x in charged do
    t := t.modify x fun f => { f with weight := f.weight + w }
  let live := p.liveIn
  for x in p.uses do
    t := t.modify x fun f =>
      let bad := fx.clobbers.filter fun r => !fx.inputs.contains (x,r)
      { f with avoid := (bad ++ f.avoid).eraseDups
               recipe := f.recipe.filter fun q => q.bases.all live.contains }
  if p.cross || !fx.clobbers.isEmpty then
    for x in p.through do
      t := t.modify x fun f =>
        { f with across := f.across || p.cross
                 avoid := (fx.clobbers ++ f.avoid).eraseDups }
  return t

-- A join parameter y with the same argument x on every incoming edge
-- forwards x. If the feedback sends y to x, the composite is also an
-- identity. Keep both edges for coalescing, including spill-slot coloring.
private def forwarding (ps : List Point) : Verify.Table Nat := Id.run do
  let mut common : Verify.Table (Option Nat) := .nil
  let mut backs : Moves := []
  for p in ps do
    if p.backEdge then
      backs := p.moves ++ backs
    else if !p.ordinary && p.defs.isEmpty then
      for (x,y) in p.moves do
        let src := match common.get y with
          | none => some x
          | some v => v.filter (· == x)
        common := common.put y src
  let mut ids : Verify.Table Nat := .nil
  for (y,x) in backs do
    if common.get y == some (some x) then ids := ids.put y x
  return ids

def facts (f : MSSAFunc) (ps : List Point) : Facts :=
  let init : Facts := Array.replicate f.classes.size {}
  let t := f.roRemat.foldl (fun a (x,q) => a.modify x fun g => { g with recipe := some q }) init
  let ids := forwarding ps
  let t := ps.foldl (fun s p => addFact s p ids) t
  if f.firstSplit == f.classes.size then t else Id.run do
    -- A split transfer is a possible copy, not a new use on the hot path.
    -- Do not inflate spill priorities at every predecessor of a join.
    let mut t := t
    for p in ps do
      for (x,y) in p.moves do
        if y >= f.firstSplit then
          t := t.modify x fun m => { m with weight := m.weight - p.frequency }
    for i in [f.firstSplit:f.classes.size] do
      -- Only the live-through fragment pays the cold call's spill cost.
      -- A header or join parameter can still have hot, ordinary uses.
      t := t.modify i fun m => { m with split := true, weight := if m.across then 1 else m.weight }
    return t

def legal (a : TargetABI) (f : Fact) (r : NativeReg) : Bool :=
  !f.avoid.contains r && (!f.across || a.calleeSaved.contains r)

/-- Next-use lists run nearest first. Replacing the last minimum on ties
therefore evicts the farthest use in a straight-line block. -/
def cost (s : Facts) (x : Nat) : Nat :=
  let f := fact s x
  if f.recipe.isSome then 0 else f.weight

abbrev Evicted := Array Bool

def limit (s : Facts) (k : Nat) (xs : List Nat) (ev : Evicted)
    (cold : Bool := false) : Evicted := Id.run do
  let price := fun x => if cold && !(fact s x).split then 0 else cost s x
  let mut out := ev
  let mut keep := []
  for x in xs do
    if !out[x]?.getD true then
      if keep.length < k then keep := x::keep
      else
        let victim := keep.foldl (fun y z => if price z < price y then z else y) x
        out := out.setIfInBounds victim true
        if victim != x then keep := x::keep.erase victim
  return out

def pressure (a : TargetABI) (cs : Classes) (s : Facts) (ev : Evicted) (p : Point) : Evicted :=
  [RegBank.gpr,.vec].foldl (fun acc b =>
    let same := fun x => (cls cs x).bank == b
    let k := (pool a b).length
    let thru := p.through.filter same
    let acc := if p.cross then
        -- At a split call, prefer the active fragments for scarce saved
        -- registers. An unsplit frame value already has one outer home.
        -- Keep its ordinary use cost for pressure outside the call.
        let cold := thru.any fun x => (fact s x).split
        limit s ((pool a b).filter a.calleeSaved.contains).length thru acc cold
      else acc
    if p.ordinary then
      let us := p.uses.eraseDups.filter same
      let avail := k - p.constraint.clobbers.length * (if b == .gpr then 1 else 0)
      let acc := limit s (avail - us.length) (thru.filter (!us.contains ·)) acc
      limit s (k - (p.defs.filter same).length) thru acc
    else
      let acc := limit s k (p.liveIn.filter same) acc
      limit s k ((unionLive p.liveOut p.defs).filter same) acc) ev

private def forwardSpills (s : Facts) (ev : Evicted) (p : Point) : Evicted := Id.run do
  let mut ev := ev
  unless p.backEdge do
    for (x,y) in p.moves do
      let src := fact s x
      if (fact s y).split && !(src.split && src.across) && ev[x]?.getD false then
        ev := ev.setIfInBounds y true
  return ev

def spillFunc (a : TargetABI) (cs : Classes) (s : Facts) (ps : List Point) : Evicted :=
  -- Account for a spilled input at the header before charging its
  -- identity copy against register capacity throughout the loop.
  let ev := ps.foldl (fun ev p =>
    pressure a cs s (if p.loopKey.isSome then forwardSpills s ev p else ev) p)
    (Array.replicate cs.size false)
  if !(s.back?.any (·.split)) then ev else Id.run do
    -- Keep spilled captures in memory along the identity wires. Propagate
    -- forward from the header, stopping at call-crossing fragments and
    -- feedback edges so a cold spill cannot force a hot home into memory.
    let mut ev := ev
    for p in ps.reverse do
      if p.loopKey.isSome then
        for (x,y) in p.moves do
          if (fact s y).split && ev[y]?.getD false then ev := ev.setIfInBounds x true
    return ps.foldl (forwardSpills s) ev

private def orderPool (rs saved : List NativeReg) :=
  rs.filter (!saved.contains ·) ++ rs.filter saved.contains

def ordered (a : TargetABI) (b : RegBank) :=
  orderPool (pool a b) (a.calleeSaved ++ a.preserveLow64)

private structure Palettes where
  gprOrd : List NativeReg
  vecOrd : List NativeReg
  saved : List NativeReg

private def palettes (a : TargetABI) : Palettes :=
  let saved := a.calleeSaved ++ a.preserveLow64
  let gprOrd := orderPool (pool a .gpr) saved
  let vecOrd := orderPool (pool a .vec) saved
  ⟨gprOrd, vecOrd, saved⟩

private def Palettes.bank (rs : Palettes) : RegBank → List NativeReg
  | .gpr => rs.gprOrd
  | .vec => rs.vecOrd

/-- Each definition sees only its already colored clique. The finite
physical palettes bound work per neighbor independently of function size.
A constrained palette can force an extra eviction even below bank capacity. -/
private def paintWith (regs : Palettes) (a : TargetABI) (cs : Classes) (s : Facts) (ev : Evicted) (h : Homes)
    (p : Point) : Homes := Id.run do
  let mut t := h
  let mut active := p.through.filterMap fun x => (regAt t x).map (x,·)
  let ds := if p.defs.length > 1 then
      let (fixed,rest) := p.defs.partition fun x => !(fact s x).fixedHints.isEmpty
      let (hinted,other) := rest.partition fun x => !(fact s x).hint.isEmpty
      fixed ++ hinted ++ other
    else p.defs
  for x in ds do
    unless ev[x]?.getD true do
      let f := fact s x
      let allowed := (regs.bank (cls cs x).bank).filter (legal a f)
      let partners := f.partners.filterMap (regAt t)
      -- A loop-local binder is reached by weighted parallel copies.
      -- Prefer coalescing those edges to satisfying a unit ABI hint.
      let soft := if p.depth > 0 && !p.cross && !p.ordinary then partners ++ f.hint
                  else f.hint ++ partners
      let fixed := f.fixedHints.map Prod.fst
      let want := fixed ++ soft
      let free := allowed.filter fun r => !active.any (·.2 == r)
      -- The through clique excludes a live left operand. For commutative
      -- operations either input works, so preserve existing copy affinities.
      -- Use a nonexchangeable right operand only as a last resort.
      let choice := match p.twoAddr with
        | none => (want.find? free.contains).orElse (fun _ => free.head?)
        | some (lhs,rhs) =>
          let avoid := rhs.bind (regAt t)
          let preferred := free.filter fun r => some r != avoid
          let reuse := if rhs.isSome || (f.hint.isEmpty && f.partners.isEmpty) then
              (regAt t lhs).filter preferred.contains
            else none
          (fixed.find? preferred.contains).orElse fun _ => reuse.orElse fun _ =>
            (soft.find? preferred.contains).orElse fun _ => preferred.head?.orElse fun _ => free.head?
      match choice with
      | some r =>
        t := t.setIfInBounds x (some (.reg r))
        active := (x,r)::active
      | none =>
        let swap := active.foldl (fun best (y,r) =>
          if allowed.contains r && cost s y < cost s best then y else best) x
        if swap != x then
          if let some r := regAt t swap then
            t := (t.setIfInBounds swap none).setIfInBounds x (some (.reg r))
            active := (x,r)::active.filter (·.1 != swap)
  return t

def paint (a : TargetABI) (cs : Classes) (s : Facts) (ev : Evicted) (h : Homes)
    (p : Point) : Homes :=
  paintWith (palettes a) a cs s ev h p

/-- Bucket moves by capped loop depth once, including transfers without
definitions. Keep incident edges for scoring a component in either direction. -/
private structure Affinities where
  moves : Moves
  incident : Array (List (Nat × Nat))

private def affinities (size : Nat) (ps : List Point) : Affinities := Id.run do
  let mut buckets : Array Moves := Array.replicate 7 []
  let mut incident := Array.replicate size []
  for p in ps do
    unless p.moves.isEmpty do
      let w := p.frequency
      for (x,y) in p.moves do
        if x != y then
          buckets := buckets.modify (min p.depth 6) ((x,y) :: ·)
          incident := incident.modify x ((y,w) :: ·)
          incident := incident.modify y ((x,w) :: ·)
  return ⟨buckets.toList.reverse.flatMap List.reverse,incident⟩

private abbrev Swaps := List (NativeReg × NativeReg)

private def pairs (a : TargetABI) (s : Facts) (h : Homes) (ds : List Nat)
    (edges : Moves) : Swaps := Id.run do
  let mut swaps : Swaps := []
  for (x,y) in edges do
    if let some r := regAt h x then
      if let some q := regAt h y then
        if r != q && r.bank == q.bank && (swaps.lookup r).isNone && (swaps.lookup q).isNone &&
            (legal a (fact s x) q || legal a (fact s y) r) then
          swaps := (r,q)::(q,r)::swaps
  for x in ds do
    if let some r := regAt h x then
      if (swaps.lookup r).isNone then
        let f := fact s x
        let want := f.fixedHints.map Prod.fst ++ f.hint
        if let some q := want.find? (fun q => q != r && (pool a r.bank).contains q &&
            (swaps.lookup q).isNone && legal a f q) then
          swaps := (r,q)::(q,r)::swaps
  return swaps

/-- In a chordal graph each vertex has at most one earlier neighbor of
the other color. Propagate roots in preorder, then score each component
against the current homes. Internal moves are invariant under a swap.
Updating homes between components prevents swapping both ends of a move
and losing the coalescing just achieved. -/
private def exchange (a : TargetABI) (s : Facts) (h : Homes) (sites : List Point)
    (ds : List Nat) (edges : Affinities) : Homes := Id.run do
  let swaps := pairs a s h ds edges.moves
  if swaps.isEmpty then return h
  let mut roots := Array.replicate h.size 0
  let mut groups : Array (List Nat) := Array.replicate h.size []
  for p in sites do
    let mut prev := p.through.filterMap fun x => (regAt h x).map (·,x)
    for x in p.defs do
      if let some r := regAt h x then
        if let some q := swaps.lookup r then
          let root := ((prev.lookup q).bind fun y => roots[y]?).getD x
          roots := roots.setIfInBounds x root
          groups := groups.modify root (x :: ·)
          prev := (r,x)::prev
  let mut t := h
  for root in ds do
    let group := groups[root]?.getD []
    unless group.isEmpty do
      let mut yes := 0
      let mut no := 0
      let mut ok := true
      for x in group do
        if let some r := regAt h x then
          if let some q := swaps.lookup r then
            let f := fact s x
            ok := ok && legal a f q
            yes := yes + f.score q
            no := no + f.score r
            for (y,w) in edges.incident[x]?.getD [] do
              if roots[y]? != some root then
                if let some v := regAt t y then
                  if v == q then yes := yes + w
                  if v == r then no := no + w
      if ok && yes > no then
        for x in group do
          if let some q := (regAt h x).bind (fun r => swaps.lookup r) then
            t := t.setIfInBounds x (some (.reg q))
  return t

private def iterateKempe (a : TargetABI) (s : Facts) (sites : List Point)
    (ds : List Nat) (edges : Affinities) : Nat → Homes → Homes
  | 0, h => h
  | fuel+1, h =>
    let next := exchange a s h sites ds edges
    if ds.all (fun x => regAt next x == regAt h x) then h
    else iterateKempe a s sites ds edges fuel next

def kempe (a : TargetABI) (s : Facts) (h : Homes) (ps : List Point) : Homes :=
  let sites := ps.filter (!·.defs.isEmpty)
  let ds := sites.flatMap Point.defs
  iterateKempe a s sites ds (affinities h.size ps) 3 h

private def colorWith (regs : Palettes) (a : TargetABI) (cs : Classes) (s : Facts)
    (ps : List Point) (ev : Evicted) : Homes :=
  let h := ps.foldl (fun h p => if p.defs.isEmpty then h else paintWith regs a cs s ev h p)
    (Array.replicate cs.size none)
  kempe a s h ps

def colorFunc (a : TargetABI) (cs : Classes) (s : Facts) (ps : List Point) (ev : Evicted) : Homes :=
  colorWith (palettes a) a cs s ps ev

abbrev Layout := List (Nat × Nat × Nat)

def layout (ww : WordWidth) (cs : Classes) (xs : List (Nat × AllocLoc)) : Layout := Id.run do
  let n := xs.foldl (fun m (_,l) => match l with | .spill k .. => max m (k+1) | _ => m) 0
  let mut sizes : Array Nat := Array.replicate n 0
  for (x,l) in xs do
    if let .spill k .. := l then
      let a := (cls cs x).bytes ww
      sizes := sizes.modify k (max · a)
  let mut off := 0
  let mut rev : Layout := []
  for i in List.range n do
    let a := sizes[i]?.getD 0
    if a > 0 then
      let pos := off + (a - off % a) % a
      off := pos + a
      rev := (i,pos,a)::rev
  return rev.reverse

/-- Color spill slots in the same chordal preorder sweep as physical registers.
Each spilled definition avoids slots live across its point or assigned to
sibling definitions at the same point, reusing slots of matching byte width. -/
def assignHomes (ww : WordWidth) (cs : Classes) (s : Facts) (ps : List Point) (colors : Homes) := Id.run do
  let mut slotOf : Array (Option Nat) := Array.replicate cs.size none
  let mut slotBytes : Array Nat := #[]
  let mut rev : List (Nat × AllocLoc) := []
  for p in ps do
    let mut busy := p.through.filterMap fun y => slotOf[y]?.join
    -- Give existing partner slots first refusal at a parallel definition.
    let ds := if p.defs.length > 1 && s.back?.any (·.split) then
        let (preferred,other) := p.defs.partition fun x =>
          (fact s x).partners.any fun y => slotOf[y]?.join.isSome
        preferred ++ other
      else p.defs
    for x in ds do
      match regAt colors x with
      | some r => rev := (x,AllocLoc.reg r)::rev
      | none =>
        match (fact s x).recipe.filter (fun q => q.bases.all fun b => (regAt colors b).isSome) with
        | some q => rev := (x,.remat q)::rev
        | none =>
          let c := cls cs x
          let sz := c.bytes ww
          let free := fun (k : Nat) => slotBytes[k]?.getD 0 == sz && !busy.contains k
          let partner := (fact s x).partners.findSome? fun y => slotOf[y]?.join.filter free
          let chosen := partner.orElse fun _ => (List.range slotBytes.size).find? free
          let k ← match chosen with
            | some k => pure k
            | none => do
              let k := slotBytes.size
              slotBytes := slotBytes.push sz
              pure k
          slotOf := slotOf.setIfInBounds x (some k)
          busy := k::busy
          rev := (x,.spill k c.bank c.width)::rev
  return rev.reverse

def reload (h : Homes) (x : Nat) : Option MSSAInstr :=
  match h[x]?.join with
  | some (.spill k b w) => some (.spillLoad x k b w)
  | some (.remat q) => some (.rematReload x q)
  | _ => none

def store (h : Homes) (x : Nat) : Option MSSAInstr :=
  match h[x]?.join with
  | some (.spill k b w) => some (.spillStore x k b w)
  | _ => none

def loads (h : Homes) (xs : List Nat) (e : MSSAExpr) :=
  (xs.eraseDups.filterMap (reload h)).foldr MSSAExpr.step e

def stores (h : Homes) (xs : List Nat) (e : MSSAExpr) :=
  (xs.filterMap (store h)).foldr MSSAExpr.step e

def copyStep (c : ParallelCopy) (e : MSSAExpr) := MSSAExpr.step (.parCopy c) e

def accept (h : Homes) (ds : List Nat) (a : CallABI) (e : MSSAExpr) :=
  copyStep (.results ds a) (stores h ds e)

def send (h : Homes) (xs args : List Nat) (a : CallABI) (e : MSSAExpr) :=
  loads h xs (copyStep (.args args a) e)

def edge (h : Homes) (xs : List Nat) (ps : MPorts) (e : MSSAExpr) :=
  loads h xs (copyStep (.edge (xs.zip (ps.map Prod.fst))) e)

mutual
def insert (c : Env) (h : Homes) : MSSAExpr → MSSAExpr
  | .step i n =>
    let fx := fixed c.arch i c.bmi2
    let body := MSSAExpr.step i (stores h i.defs (insert c h n))
    loads h i.uses (if fx.clobbers.isEmpty then body else
      copyStep (.fixed fx.inputs fx.outputs fx.clobbers) body)
  | .call k xs ds a n =>
    send h (targetRegs k ++ xs) xs a (.call k xs ds a (accept h ds a (insert c h n)))
  | .join x ds n =>
    let a := callABI c.arch .fast [.gpr] (valClasses c.cs ds)
    send h [x] [x] a (.join x ds (accept h ds a (insert c h n)))
  | .spawn f xs d y z =>
    let a := callABI c.arch .fast (valClasses c.cs xs) [.gpr]
    send h xs xs a (.spawn f xs d (accept h [d] a (insert c h y)) (insert c h z))
  | .jp j ps b n =>
    .jp j ps (stores h (ps.map Prod.fst) (insert c h b))
      (insert { c with joins := c.joins.put j ⟨ps,[]⟩ } h n)
  | .loop xs ps b =>
    let body := insert { c with back := some ⟨ps,[]⟩ } h b
    edge h xs ps (.loop xs ps (stores h (ps.map Prod.fst) body))
  | .branch q es => loads h q.uses (.branch q (insertArms c h es))
  | .jmp j xs => edge h xs (((c.joins.get j).map Target.params).getD []) (.jmp j xs)
  | .contLoop xs => edge h xs ((c.back.map Target.params).getD []) (.contLoop xs)
  | .tailCall k xs a => send h (targetRegs k ++ xs) xs a (.tailCall k xs a)
  | .ret xs a => loads h xs (copyStep (.returns xs a) (.ret xs a))
  | .exit x => loads h [x] (.exit x)
  | .trap => .trap

def insertArms (c : Env) (h : Homes) : List MSSAExpr → List MSSAExpr
  | [] => []
  | b::bs => insert c h b :: insertArms c h bs
end

def spillExpr (arch : ArchId) (f : MSSAFunc) (h : Homes) :=
  let ds := f.params.map Prod.fst
  copyStep (.entry ds f.abi) (stores h ds (insert (envFor arch f) h f.body))

/-- Per-instruction transient registers. Inputs die before outputs are
written. Copy bundles instead stream directly between homes and ABI slots. -/
private def scratchWith (order : RegBank → List NativeReg) (cs : Classes) (h : Homes)
    (busy : List NativeReg) (xs : List Nat) : Option Hints :=
  xs.foldlM (fun t x => do
    if (regAt h x).isSome then return t
    let r ← (order (cls cs x).bank).find? fun r =>
      !busy.contains r && !t.any (fun m => m.2 == r)
    return (x,r)::t) []

def scratch (a : TargetABI) (cs : Classes) (h : Homes) (busy : List NativeReg)
    (xs : List Nat) : Option Hints :=
  scratchWith (palettes a).bank cs h busy xs

private def temporariesWith (order : RegBank → List NativeReg) (cs : Classes) (h : Homes)
    (p : Point) : Option (Hints × Hints) := do
  unless p.ordinary do return ([],[])
  let before := p.constraint.clobbers ++ p.liveIn.filterMap (regAt h)
  let after := (p.through ++ p.defs).filterMap (regAt h)
  return (← scratchWith order cs h before p.uses.eraseDups, ← scratchWith order cs h after p.defs)

def temporaries (a : TargetABI) (cs : Classes) (h : Homes) (p : Point) : Option (Hints × Hints) :=
  -- External single-point callers need no palette at all in the absence
  -- of spills. The function-wide traversals below pass the cached lists.
  temporariesWith (ordered a) cs h p

private def writesWith (regs : Palettes) (a : TargetABI) (cs : Classes) (h : Homes)
    (p : Point) : List NativeReg :=
  let (ins,outs) := (temporariesWith regs.bank cs h p).getD ([],[])
  let rs := p.defs.filterMap (regAt h) ++ (ins ++ outs).map Prod.snd ++ p.constraint.clobbers
  let link := if p.cross then a.linkReg.toList else []
  (link ++ rs.filter regs.saved.contains).eraseDups

def writes (a : TargetABI) (cs : Classes) (h : Homes) (p : Point) : List NativeReg :=
  writesWith (palettes a) a cs h p

def protectedRegs (a : TargetABI) (f : MSSAFunc) :=
  let pool := a.calleeSaved ++ a.preserveLow64
  pool.filter fun r => f.alloc.any fun (_,l) => l == .reg r

def regionRegs (table : Array (List NativeReg)) (rs : List Nat) :=
  (rs.flatMap fun i => table[i]?.getD []).eraseDups

/-- Only split at forks with disjoint exits. A join or loop seals the
region, so all predecessors agree on the saved state even on back edges. -/
private def shrinkWrapWith (regs : Palettes) (a : TargetABI) (f : MSSAFunc)
    (ps : List Point) : ShrinkWrapPlan := Id.run do
  let h := homes f
  let mut table : Array (List NativeReg) := Array.replicate ps.length []
  for p in ps do
    let rs := writesWith regs a f.classes h p
    table := table.modify (p.regions.headD 0) fun old => (rs ++ old).eraseDups
  let mut plan : ShrinkWrapPlan := {}
  for p in ps do
    let outer := regionRegs table p.regions.tail
    if p.regions.head? == some p.site then
      let save := (table[p.site]?.getD []).filter (!outer.contains ·)
      if !save.isEmpty then plan := { plan with saves := (p.site,save)::plan.saves }
    if p.terminal then
      let restore := (regionRegs table p.regions.reverse).reverse
      if !restore.isEmpty then plan := { plan with restores := (p.site,restore)::plan.restores }
  return { saves := plan.saves.reverse, restores := plan.restores.reverse }

def shrinkWrapFunc (a : TargetABI) (f : MSSAFunc) (ps : List Point) : ShrinkWrapPlan :=
  shrinkWrapWith (palettes a) a f ps

end RegAlloc
open RegAlloc

def allocateFunc (arch : ArchId) (f : MSSAFunc) : Except String MSSAFunc := do
  let ps := liveness arch f
  let a := targetABI arch f.cc
  let s := facts f ps
  let ev := spillFunc a f.classes s ps
  let regs := palettes a
  let colors := colorWith regs a f.classes s ps ev
  let xs := assignHomes arch.wordWidth f.classes s ps colors
  let slots := layout arch.wordWidth f.classes xs
  let g := { f with alloc := xs, spillCount := slots.length, spillLayout := slots
                    roRemat := f.roRemat.filter fun (x,q) => (fact s x).recipe == some q }
  let h := homes g
  unless ps.all (fun p => p.valid && (temporariesWith regs.bank f.classes h p).isSome) do
    throw s!"unsatisfied machine constraints in function {f.id}"
  return { g with spilledExpr := spillExpr arch g h, savedCalleeRegs := protectedRegs a g
                  shrinkWrap := shrinkWrapWith regs a g ps }

def allocateProg (p : CapMachProg) : Except String MSSAProg := do
  let fs ← p.funcs.mapM fun f => allocateFunc p.arch (eraseFunc f)
  return ⟨p.arch,fs,p.statics,p.externs,p.main,p.deadArms⟩

end LambekBackend
