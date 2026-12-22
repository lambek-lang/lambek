import LambekSpec.Passes.StructOpt

/-! Lexical algebraic simplification in the original SSA namespaces.
The validator replays the compacted code independently. -/
namespace LambekSpec.Passes.AlgOpt
open StructOpt

structure KnownBits where
  zeros : Nat := 0
  ones : Nat := 0
  deriving DecidableEq, Repr

def mask (n : Nat) := 2^n - 1

namespace KnownBits

def exactWord (v : UInt64) : KnownBits := ⟨mask 64 ^^^ v.toNat,v.toNat⟩
def high (n : Nat) : Nat := mask 64 ^^^ mask n
def bounded (n : Nat) : KnownBits := ⟨high n,0⟩
def narrow (a : KnownBits) (n : Nat) : KnownBits :=
  ⟨a.zeros ||| high n,a.ones &&& mask n⟩
def value (a : KnownBits) : Option UInt64 :=
  if (a.zeros ||| a.ones) == mask 64 then some (UInt64.ofNat a.ones) else none

def unary (a : KnownBits) : UnOp → KnownBits
  | .trunc w => a.narrow w.bitWidth
  | .bnot w => narrow ⟨a.ones,a.zeros⟩ w.bitWidth
  | .sext w =>
    let sign := 2^(w.bitWidth-1)
    if decide ((a.zeros / sign) % 2 = 1) then a.narrow w.bitWidth
    else ⟨a.zeros &&& mask w.bitWidth,
      (a.ones &&& mask w.bitWidth) ||| (if decide ((a.ones / sign) % 2 = 1) then high w.bitWidth else 0)⟩
  | .popcnt w | .ctz w | .clz w => bounded (1 + w.bitWidth.log2)
  | .bswap w => bounded w.bitWidth

-- Both endpoints include the same incoming carry. Subtraction adds
-- the complemented subtrahend with carry one.
def carry (n aMin aMax bMin bMax c : Nat) : KnownBits :=
  let m := mask n
  let l := aMin + bMin + c
  let h := aMax + bMax + c
  let unk := (aMin ^^^ aMax) ||| (bMin ^^^ bMax) ||| (l ^^^ h)
  let known := m ^^^ (unk &&& m)
  ⟨((m ^^^ (l &&& m)) &&& known) ||| high n,l &&& known⟩

def lower (a : KnownBits) (n : Nat) := a.ones &&& mask n
def upper (a : KnownBits) (n : Nat) := mask n ^^^ (a.zeros &&& mask n)

def binary (a b : KnownBits) (n : Nat) (op : AluOp) : KnownBits :=
  match op with
  | .add => carry n (a.lower n) (a.upper n) (b.lower n) (b.upper n) 0
  | .sub => carry n (a.lower n) (a.upper n) (b.zeros &&& mask n)
      (mask n ^^^ (b.ones &&& mask n)) 1
  | .and => ⟨a.zeros ||| b.zeros,a.ones &&& b.ones⟩
  | .or => ⟨a.zeros &&& b.zeros,a.ones ||| b.ones⟩
  | .xor => ⟨(a.zeros &&& b.zeros) ||| (a.ones &&& b.ones),
            (a.ones &&& b.zeros) ||| (a.zeros &&& b.ones)⟩
  | .shl | .shr =>
    match b.value with
    | none => bounded n
    | some c =>
      let k := c.toNat % n
      if op = .shl then narrow ⟨(a.zeros <<< k) ||| mask k,a.ones <<< k⟩ n
      else narrow ⟨a.zeros >>> k,a.ones >>> k⟩ (n-k)
  | .eq => if ((a.ones &&& b.zeros) ||| (a.zeros &&& b.ones)) != 0 then exactWord 0 else bounded 1
  | .lt | .le | .slt | .sle => bounded 1
  | _ => bounded n

def meet (a b : KnownBits) : KnownBits := ⟨a.zeros &&& b.zeros,a.ones &&& b.ones⟩
end KnownBits

def independent : PureOp → Bool
  | .ptrAddr | .ptrEq => false
  | _ => true

def comm : PureOp → Bool
  | .alu op => match op with
    | .add | .mul | .umulhi | .smulhi | .and | .or | .xor | .eq => true
    | _ => false
  | .simd (.bin op _) _ => match op with
    | .add | .and | .or | .xor | .umin | .umax | .smin | .smax | .eq | .mul
    | .uaddSat | .saddSat | .umulhi | .smulhi => true
    | _ => false
  | _ => false

def canonical (op : PureOp) : List VReg → List VReg
  | [a,b] => if comm op && b < a then [b,a] else [a,b]
  | rs => rs

def scalarWidth (ft : FuncTypes) (r : Nat) : IntWidth :=
  match ft.valTy r with
  | some (.bits (.int w)) => w
  | _ => .u64

def evalAt (ww : WordWidth) (w : IntWidth) : PureOp → List RawVal → Option RawVal
  | .const k v, [] => some (.word (k.trunc64 v))
  | .toWord, [.word a] => some (.word a)
  | .unop u, [.word a] => some (.word (evalUnOp ww u a))
  | .alu o, [.word a,.word b] => some (.word (evalAluOp o w a b))
  | .divNz r s, [.word a,.word b] =>
    if b.toNat == 0 then none else some (.word (evalDivNz ww r s a b))
  | .select k, [.word c,.word a,.word b] => some (.word (evalSelect k c a b))
  | .simd o _, vs => Conc.evalSimdOp o vs
  | _, _ => none

-- Keys select candidate buckets. Full equality disambiguates collisions.
def wordKey (v : UInt64) := v.toNat % 65521
def appKey (op : PureOp) (args : List Nat) : Nat :=
  match op with
  | .const _ v => wordKey v
  | _ => args.foldl (fun k i => (k * 257 + i) % 65521) 0

abbrev Equation := PureOp × List Nat
abbrev Gvn := Verify.Table (List (Equation × Nat))

def lookupEq (t : Gvn) (key : Equation) :=
  ((t.get (appKey key.1 key.2)).getD []).lookup key

def recordEq (t : Gvn) (key : Equation) (r : Nat) :=
  let k := appKey key.1 key.2
  t.put k ((key,r)::(t.get k).getD [])

structure Facts where
  wires : Wires := {}
  gvn : Gvn := .nil
  complements : Verify.Table (List (IntWidth × Nat)) := .nil
  affine : Verify.Table (VReg × IntWidth × Nat) := .nil
  known : Verify.Table KnownBits := .nil
  constVals : Verify.Table RawVal := .nil
  divMap : Verify.Table Sub := .nil
  clean : Registers := .nil
  scope : Registers := .nil

def Facts.bits (s : Facts) (ft : FuncTypes) (r : Nat) : KnownBits :=
  (s.known.get r).getD (.bounded (scalarWidth ft r).bitWidth)

def Facts.word (s : Facts) (r : Nat) : Option Nat := do
  let .word x ← s.constVals.get r | none
  return x.toNat

def Facts.free (s : Facts) (r : Nat) := (s.clean.get r).isSome
def Facts.bind (s : Facts) (ds : List Nat) (safe := false) : Facts :=
  {s with scope := mark s.scope ds, clean := if safe then mark s.clean ds else s.clean}

def Facts.link (s : Facts) (d r : Nat) : Facts :=
  {s with wires := {s.wires with vs := s.wires.vs.put d r}}

def Facts.record (s : Facts) (r : Nat) (kb : KnownBits) (v : Option RawVal) : Facts :=
  {s with known := s.known.put r kb, constVals := v.elim s.constVals (s.constVals.put r)}

def Facts.learn (s : Facts) (r n : Nat) : Facts :=
  let v := UInt64.ofNat n
  s.record r (.exactWord v) (some (.word v))

def Facts.path (s : Facts) (ft : FuncTypes) (k : NarrowCond) (i : Nat) : Facts :=
  let t := s.bind (Ports.narrow k).vals
  match k,i with
  | .brSwitch r n,_ => if i < n then t.learn r i else t
  | .brNz r _,1 | .brUnconsLen r ..,0 => t.learn r 0
  | .brNz r d,0 | .brLt r _ d,0 | .brLe r _ d,0 =>
    match ft.valTy r with
    | some (.bits (.int _)) =>
      inheritClean (t.record d (s.bits ft r) (s.constVals.get r)) r d
    | _ => t
  | _,_ => t
where
  inheritClean (a : Facts) (r d : Nat) := if a.free r then {a with clean := a.clean.put d ()} else a

def Facts.arm (s : Facts) (ft : FuncTypes) (original arms : List Expr) : NarrowCond → Option Nat
  | .brSwitch r n => do return min (← s.word r) n
  | .brNz r d => do
    match s.word r with
    | some 0 => return 1
    | some _ => pure ()
    | none => guard ((s.bits ft r).ones != 0)
    -- Removing the branch also removes the binder for its refinement.
    guard (!usesVal d (← original.head?) && !usesVal d (← arms.head?))
    return 0
  | _ => none

def Facts.transfer (s : Facts) (ft : FuncTypes) (w : IntWidth) : PureOp → List Nat → KnownBits
  | .toWord,[r] => s.bits ft r
  | .unop u,[r] => ((s.bits ft r).unary u).narrow w.bitWidth
  | .alu o,[r,v] => (s.bits ft r).binary (s.bits ft v) w.bitWidth o
  | .select _,[_,a,b] => (s.bits ft a).meet (s.bits ft b)
  | _,_ => .bounded w.bitWidth

def fresh (base d i : Nat) := base + 8*d + i
def literal (w : IntWidth) (v d : Nat) := Instr.pure (.const w (UInt64.ofNat v)) [] d
def alu (o : AluOp) (a b d : Nat) := Instr.pure (.alu o) [a,b] d

inductive Edit where
  | wire (src : Nat)
  | code (is : List Instr)

def powLog (x : Nat) : Option Nat :=
  let k := x.log2
  if 2^k == x then some k else none

def strength (base d : Nat) (w : IntWidth) (a k : Nat) (o : AluOp) : Edit :=
  let r := fresh base d 0
  .code [literal w k r,alu o a r d]

def signedPower (ww : WordWidth) (base d a k : Nat) (rem : Bool) : Edit :=
  let r := fresh base d
  let q := if rem then r 6 else d
  let steps := [literal ww.intWidth (ww.bitWidth-1) (r 0),alu .sar a (r 0) (r 1),
    literal ww.intWidth (ww.bitWidth-k) (r 2),alu .shr (r 1) (r 2) (r 3),alu .add a (r 3) (r 4),
    literal ww.intWidth k (r 5),alu .sar (r 4) (r 5) q]
  .code (if rem then steps ++ [alu .shl q (r 5) (r 7),alu .sub a (r 7) d] else steps)

def Facts.division (s : Facts) (ww : WordWidth) (ft : FuncTypes) (base d a b : Nat) (rem sign : Bool) :
    Option Edit := do
  if rem then
    if let some q := (s.divMap.get a).bind (fun t => t.get (2*b+sign.toNat)) then
      let x := fresh base d 0
      let y := fresh base d 1
      return .code [.pure .toWord [b] x,alu .mul q x y,alu .sub a y d]
  guard (s.free b)
  let k ← powLog (← s.word b)
  guard (k < (if sign then (ww.bitWidth-1) else ww.bitWidth))
  if k == 0 then
    if !rem then return .wire a
    guard (s.free a)
    return .code [literal ww.intWidth 0 d]
  if sign && (s.bits ft a).zeros &&& (ww.halfAddr) == 0 then
    return signedPower ww base d a k rem
  return if rem then strength base d ww.intWidth a (mask k) .and else strength base d ww.intWidth a k .shr

-- A residue denotes translation by that element of Z/(2^width).
def delta (w : IntWidth) (o : AluOp) (n : Nat) :=
  if o == .sub then 2^w.bitWidth - n else n

def Facts.translation (s : Facts) (w : IntWidth) (o : AluOp) (a b : Nat) :
    Option (Nat × IntWidth × Nat) := do
  guard ((o == .add || o == .sub) && s.free b)
  let k := delta w o (← s.word b)
  let m := 2^w.bitWidth
  if let some (x,t,u) := s.affine.get a then
    if w == t && (s.scope.get x).isSome then return (x,w,(u+k)%m)
  return (a,w,k%m)

def Facts.fuse (s : Facts) (base d a b : Nat) (w : IntWidth) (o : AluOp) : Option Edit := do
  let (x,_,k) ← s.translation w o a b
  guard (x != a)
  if k == 0 then return .wire x
  let neg := 2^w.bitWidth - k
  return if k ≤ neg then strength base d w x k .add else strength base d w x neg .sub

def Facts.right (s : Facts) (ft : FuncTypes) (base d a b : Nat) (w : IntWidth)
    (o : AluOp) : Option Edit := do
  guard (s.free b)
  let n ← s.word b
  let m := mask w.bitWidth
  let keep := Edit.wire a
  let lit := fun v => if s.free a then some (Edit.code [literal w v d]) else none
  match o with
  | .add | .sub => if n == 0 then return keep else s.fuse base d a b w o
  | .xor => guard (n == 0); return keep
  | .mul =>
    if n == 0 then lit 0
    else if n == 1 then return keep
    else
      let k ← powLog n
      guard (0 < k && k < w.bitWidth)
      return strength base d w a k .shl
  | .and =>
    if n == 0 then lit 0
    else
      guard ((s.bits ft a).zeros ||| n == mask 64)
      return keep
  | .or =>
    if n == m then lit m
    else
      guard ((s.bits ft a).ones &&& n == n)
      return keep
  | .shl | .shr | .sar | .ror | .rol => guard (n % w.bitWidth == 0); return keep
  | .lt => guard (n == 0); lit 0
  | .le => guard (n == m); lit 1
  | _ => none

def Facts.rule (s : Facts) (ww : WordWidth) (ft : FuncTypes) (base d : Nat) (w : IntWidth)
    (op : PureOp) (rs : List Nat) : Option Edit := do
  match op,rs with
  | .toWord,[r] =>
    guard (decide (ft.valTy r = some (.bits (.int ww.intWidth))))
    return .wire r
  | .unop (.trunc k),[r] =>
    guard (decide (ft.valTy r = some (.bits (.int k))))
    return .wire r
  | .unop (.bnot k),[r] =>
    let a ← ((s.complements.get r).getD []).lookup k
    return .wire a
  | .alu o,[a,b] =>
    if a == b then
      match o with
      | .and | .or => return .wire a
      | .eq | .le | .sle => guard (s.free a); return .code [literal w 1 d]
      | .sub | .xor | .lt | .slt => guard (s.free a); return .code [literal w 0 d]
      | _ => pure ()
    if o = .le ∧ s.word a = some 0 ∧ s.free a ∧ s.free b then
      return .code [literal w 1 d]
    s.right ft base d a b w o <|> (if comm op then s.right ft base d b a w o else none)
  | .select _,[c,a,b] =>
    guard (s.free c)
    if a == b then return .wire a
    if (← s.word c) == 0 then guard (s.free a); return .wire b
    guard (s.free b)
    return .wire a
  | .divNz r sign,[a,b] => s.division ww ft base d a b r sign
  | _,_ => none

def cleared : Instr → Bool
  | .mem (.pushStack ..) | .mem (.staticPtr ..) | .mem (.mkFnPtr ..)
  | .mem (.oneLen ..) | .mem (.zeroLen ..) | .mem (.splitCut ..)
  | .mem (.splitIdxPos ..) | .mem (.lenJoin ..) | .mem (.lenBytes ..)
  | .effect (.fence ..) => true
  | _ => false

def Facts.action (s : Facts) (ww : WordWidth) (ft : FuncTypes) (base : Nat) (i : Instr) : List Instr × Facts :=
  let step := s.wires.instr i
  let keep := ([step],s.bind (Ports.instr i).vals (cleared i))
  match step with
  | .pure op args d =>
    if !independent op then keep else
    let rs := canonical op args
    let key := (op,rs)
    match lookupEq s.gvn key with
    | some a => ([],s.link d a)
    | none =>
      let w := scalarWidth ft d
      let safe := rs.all s.free
      let v := (rs.mapM s.constVals.get).bind (evalAt ww w op)
      let kb := match v with
        | some (.word x) => KnownBits.exactWord x
        | _ => s.transfer ft w op rs
      let value := v <|> (kb.value.map RawVal.word)
      let change := match value with
        | some (.word x) => if safe then some (Edit.code [.pure (.const w x) [] d]) else none
        | _ => none
      let edit := (change <|> s.rule ww ft base d w op rs).getD (.code [.pure op rs d])
      -- A folded result may already have a dominating literal.
      let edit := match edit with
        | .code [.pure (.const k x) [] _] =>
          match lookupEq s.gvn (PureOp.const k x,([] : List Nat)) with
          | some a => Edit.wire a
          | none => edit
        | _ => edit
      let r := match edit with | .wire a => a | .code _ => d
      let dm := match op,rs with
        | .divNz false sign,[a,b] => s.divMap.put a (((s.divMap.get a).getD .nil).put (2*b+sign.toNat) r)
        | _,_ => s.divMap
      let inv := match op,rs with
        | .unop (.bnot k),[a] => s.complements.put r ((k,a)::(s.complements.get r).getD [])
        | _,_ => s.complements
      let t := {s with gvn := recordEq s.gvn key r,divMap := dm,complements := inv}
      match edit with
      | .wire a => ([],t.link d a)
      | .code is =>
        let t := (t.bind [d] safe).record d kb value
        let t := match op,rs with
          | .alu o,[a,b] =>
            let tr := s.translation w o a b <|> (if o == .add then s.translation w o b a else none)
            match tr with
            | some z => {t with affine := t.affine.put d z}
            | none => t
          | _,_ => t
        let t := match is with
          | [.pure (.const k x) [] _] =>
            {t with gvn := recordEq t.gvn (.const k x,[]) d} |>.learn d x.toNat
          | _ => t
        (is,t)
  | _ => keep

def prepend (is : List Instr) (e : Expr) := is.foldr Expr.step e

/-- Only borrow features that cross the loop header. The collector walks
the already simplified body, extending its scope only for lifted results. -/
structure Hoist where
  outer : Registers
  feats : List (IsaFeat × CapVar)
  rev : List Instr := []

def Hoist.liftOp (h : Hoist) : PureOp → Option PureOp
  | .ptrAddr | .ptrEq | .divNz .. => none
  | .simd op _ => do
    return .simd op (← (Verify.simdFeatures op).mapM fun f => h.feats.lookup f)
  | op => some op

mutual
def hoist (h : Hoist) : Expr → Hoist × Expr
  | .step (.pure op rs d) e =>
    match h.liftOp op with
    | some lifted =>
      if rs.all (fun r => (h.outer.get r).isSome) then
        hoist {h with outer := h.outer.put d (),rev := .pure lifted rs d :: h.rev} e
      else
        let (t,b) := hoist h e
        (t,.step (.pure op rs d) b)
    | none =>
      let (t,b) := hoist h e
      (t,.step (.pure op rs d) b)
  | .step i e =>
    let (t,b) := hoist h e
    (t,.step i b)
  | .call k vs cs ds ts σ q e =>
    let (t,b) := hoist h e
    (t,.call k vs cs ds ts σ q b)
  | .threadJoin r c vs cs q e =>
    let (t,b) := hoist h e
    (t,.threadJoin r c vs cs q b)
  | .jp k vs cs q b e =>
    let (h,b) := hoist h b
    let (t,e) := hoist h e
    (t,.jp k vs cs q b e)
  | .branch k es =>
    let (t,bs) := hoistArms h es
    (t,.branch k bs)
  | e => (h,e)
def hoistArms (h : Hoist) : List Expr → Hoist × List Expr
  | [] => (h,[])
  | e::es =>
    let (h,b) := hoist h e
    let (t,bs) := hoistArms h es
    (t,b::bs)
end

def informative (k : KnownBits) := k.zeros != 0 || k.ones != 0

def seedBits (s : Facts) (ds : List Nat) (ks : List KnownBits) : Facts :=
  {s with known := (ds.zip ks).foldl (fun t (r,k) => t.put r k) s.known}

-- Only the immediately enclosing trace receives a contLoop. A join
-- continuation and its body are both in scope for that trace.
mutual
def meetBacks (ft : FuncTypes) (s : Facts) (ks : List KnownBits) : Expr → List KnownBits
  | .contLoop rs .. => ks.zipWith KnownBits.meet (rs.map fun r => s.bits ft (s.wires.vMap r))
  | .step (.pure op rs d) e =>
    let w := scalarWidth ft d
    let k := match op with
      | .const t v => KnownBits.exactWord (t.trunc64 v)
      | _ => s.transfer ft w op (rs.map s.wires.vMap)
    meetBacks ft (s.record d k none) ks e
  | .step _ e | .call _ _ _ _ _ _ _ e | .threadJoin _ _ _ _ _ e => meetBacks ft s ks e
  | .jp _ _ _ _ b e => meetBacks ft s (meetBacks ft s ks b) e
  | .branch _ es => meetBackArms ft s ks es
  | _ => ks
def meetBackArms (ft : FuncTypes) (s : Facts) (ks : List KnownBits) : List Expr → List KnownBits
  | [] => ks
  | e::es => meetBackArms ft s (meetBacks ft s ks e) es
end

-- Widen still-changing ports separately, then recheck the result.
-- For instance hops can lose high bits long after rem stabilizes.
def loopBits (ft : FuncTypes) (s : Facts) (ds : List Nat) (body : Expr) :
    Nat → List KnownBits → List KnownBits
  | 0,_ => ds.map fun _ => {}
  | fuel+1,ks =>
    if !ks.any informative then ks else
    let next := meetBacks ft (seedBits s ds ks) ks body
    if next = ks then ks else
    loopBits ft s ds body fuel (if fuel ≤ 2 then
      ks.zipWith (fun k l => if k = l then k else {}) next else next)

mutual
def rewriteAux (ww : WordWidth) (ft : FuncTypes) (base : Nat) (s : Facts)
    (acc : List StructOpt.SpineFrame) : Expr → Expr
  | .step i e =>
    let (is,t) := s.action ww ft base i
    let acc' := match is with | [] => acc | [j] => .step j :: acc | _ => .steps is :: acc
    rewriteAux ww ft base t acc' e
  | .branch k es =>
    let k := s.wires.narrow k
    let arms := rewriteArms ww ft base s k 0 es
    StructOpt.unwindSpine acc (((s.arm ft es arms k).bind (listGet arms)).getD (.branch k arms))
  | .jp j ds ts q b e =>
    StructOpt.unwindSpine acc <|
      .jp j ds ts q (rewriteAux ww ft base (s.bind (ds.map Prod.fst)) [] b) (rewriteAux ww ft base s [] e)
  | .loop vs cs w ds ts q b =>
    let ids := ds.map Prod.fst
    let init := vs.map fun r => s.bits ft (s.wires.vMap r)
    let ks := loopBits ft s ids b 6 init
    let b := rewriteAux ww ft base (seedBits (s.bind ids) ids ks) [] b
    let feats := (ts.zip cs).filterMap fun ((_, ty), c) =>
      match ty with
      | .feat f => some (f, c)
      | _ => none
    let (h,b) := hoist ⟨s.scope,feats,[]⟩ b
    StructOpt.unwindSpine acc <| prepend h.rev.reverse (.loop (vs.map s.wires.vMap) cs w ds ts q b)
  | .call k vs cs ds ts σ q e =>
    rewriteAux ww ft base (s.bind ds) (.call (s.wires.target k) (vs.map s.wires.vMap) cs ds ts σ q :: acc) e
  | .threadJoin r c ds ts q e =>
    rewriteAux ww ft base (s.bind ds) (.threadJoin (s.wires.vMap r) c ds ts q :: acc) e
  | .jmp j vs cs w => StructOpt.unwindSpine acc (.jmp j (vs.map s.wires.vMap) cs w)
  | .contLoop vs cs w => StructOpt.unwindSpine acc (.contLoop (vs.map s.wires.vMap) cs w)
  | .tailCall k vs cs σ w =>
    StructOpt.unwindSpine acc (.tailCall (s.wires.target k) (vs.map s.wires.vMap) cs σ w)
  | .ret vs cs w => StructOpt.unwindSpine acc (.ret (vs.map s.wires.vMap) cs w)
  | .exit r c => StructOpt.unwindSpine acc (.exit (s.wires.vMap r) c)
  | .trap c => StructOpt.unwindSpine acc (.trap c)
def rewriteArms (ww : WordWidth) (ft : FuncTypes) (base : Nat) (s : Facts) (k : NarrowCond) (i : Nat) :
    List Expr → List Expr
  | [] => []
  | e::es => rewriteAux ww ft base (s.path ft k i) [] e :: rewriteArms ww ft base s k (i+1) es
end

def rewrite (ww : WordWidth) (ft : FuncTypes) (base : Nat) (s : Facts) (e : Expr) : Expr :=
  rewriteAux ww ft base s [] e

/- Compute the extra clean roots once. Dense SSA makes their names disjoint
across arms. The existing backwards pass then tracks all surviving reads. -/
mutual
def roots (s : Registers) : Expr → Registers
  | .step (.pure op rs d) e => roots (if removable s op rs then s.put d () else s) e
  | .step i e => roots (if cleared i then mark s (Ports.instr i).vals else s) e
  | .call _ _ _ _ _ _ _ e | .threadJoin _ _ _ _ _ e | .loop _ _ _ _ _ _ e => roots s e
  | .jp _ _ _ _ b e => roots (roots s b) e
  | .branch (.brNz i d) es | .branch (.brLt i _ d) es | .branch (.brLe i _ d) es =>
    armRoots (if (s.get i).isSome then s.put d () else s) es
  | .branch _ es => armRoots s es
  | _ => s
def armRoots (s : Registers) : List Expr → Registers
  | [] => s
  | e::es => armRoots (roots s e) es
end

def sinkable : PureOp → Bool
  | .const .. | .toWord | .unop .. | .alu .. | .select .. => true
  | _ => false

-- Keep the original position unless a branch actually separates uses.
mutual
def sinkOne (i : Instr) (d : Nat) : Expr → Option Expr
  | .branch k es => do
    guard (!(Ports.narrow k).reads.contains d)
    return .branch k (← sinkArm i d es)
  | .step j e => do
    guard (!(Ports.instr j).reads.contains d)
    return .step j (← sinkOne i d e)
  | _ => none
def sinkArm (i : Instr) (d : Nat) : List Expr → Option (List Expr)
  | [] => none
  | e::es => do
    if usesVal d e then
      guard (!armsUseVal d es)
      return (sinkOne i d e).getD (.step i e) :: es
    return e :: (← sinkArm i d es)
end

mutual
def sinkPure : Expr → Expr
  | .step (.pure op rs d) e =>
    let b := sinkPure e
    let i := Instr.pure op rs d
    -- Fusion and guard pruning can leave an unused translation of a
    -- loop port. Its base need not be clean, so ordinary DCE keeps it.
    if (op matches .alu .add | .alu .sub) && !usesVal d b then b
    else if sinkable op && (b matches .branch ..) then (sinkOne i d b).getD (.step i b)
    else .step i b
  | .step i e => .step i (sinkPure e)
  | .call k vs cs ds ts σ q e => .call k vs cs ds ts σ q (sinkPure e)
  | .threadJoin r c ds ts q e => .threadJoin r c ds ts q (sinkPure e)
  | .jp j ps cs q b e => .jp j ps cs q (sinkPure b) (sinkPure e)
  | .loop vs cs w ps ts q b => .loop vs cs w ps ts q (sinkPure b)
  | .branch k es => .branch k (sinkArms es)
  | e => e
def sinkArms : List Expr → List Expr
  | [] => []
  | e::es => sinkPure e :: sinkArms es
end

def propose (ww : WordWidth) (ft : FuncTypes) (plain : Bool) (f : Func) : Func :=
  let s := ({} : Facts).bind (f.paramVals.map Prod.fst) plain
  let e := sinkPure (rewrite ww ft f.numVals s f.body)
  compact f (deadPureDCE (roots s.clean e) .nil e).1

def draftIn (p : Prog) (types : Option ProgTypes) : Prog :=
  match types with
  | none => p
  | some ts =>
    let plain := !p.usesThreads && !p.usesAtomics
    {p with funcs := p.funcs.map fun f =>
      match ts.get f.id with
      | some ft => propose p.wordWidth ft plain f
      | none => f}

def draft (p : Prog) := draftIn p (collectProgTypes p)

end LambekSpec.Passes.AlgOpt
