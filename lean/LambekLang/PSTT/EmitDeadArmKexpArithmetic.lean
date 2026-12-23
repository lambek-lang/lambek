import LambekLang.PSTT.EmitDeadArmKexpBridge

namespace LambekLang.PSTT.EmitDeadArmKexp
open Lean LambekProof VCGenReplay VCGenReplay.Arithmetic
local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩

/- Proof synthesis uses two bound variables, the environment and the
hypotheses. All applications below are checked in the kernel. -/
private def env := mkBVar 1
private def ev (a : AExpr) := mkApp2 (mkConst ``AExpr.eval) env (toExpr a)
private def cell := mkApp2 (mkConst ``AbsEnv.bufs) env (toExpr 0)
private def cap := ev size
private def M : Nat := 2 ^ 64
private def numEq (n : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) n
private def yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def naturalLt (a b : Nat) :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (toExpr (a+1)) (toExpr b) yes

private abbrev Given := List (APred × Lean.Expr)
private def asWord : AExpr → AExpr
  | .modConst a k => if k == M then .u64Trunc a else .modConst a k
  | a => a

private def splitFacts (p : APred) (h : E) : Given :=
  match p with
  | .and a b =>
    let proj := fun n => mkApp4 (mkConst n) env (toExpr a) (toExpr b) h
    splitFacts a (proj ``Arithmetic.left) ++ splitFacts b (proj ``Arithmetic.right)
  | .eq (.ite (.le t (.const 1)) s (.const 1)) (.const 1) =>
    match t with
    | .u64Trunc (.modConst (.ite (.lt a b) (.const 1) (.const 0)) k) =>
      if t == s && k == M then
        [(.lt (asWord a) (asWord b),mkApp3 (mkConst ``less) (ev a) (ev b) h)]
      else []
    | _ => []
  | _ => [(p,h)]

private def given (ps : List APred) : Given := Id.run do
  let mut out := []
  let qs := toExpr ps
  for (p,i) in ps.zipIdx do
    let eq := mkApp2 (mkConst ``Eq.refl [1]) (toTypeExpr (Option APred)) (toExpr (some p))
    let h := mkApp6 (mkConst ``fact) env qs (mkBVar 0) (toExpr i) (toExpr p) eq
    out := out ++ splitFacts p h
  return out

private def directSize (hs : Given) (x : AExpr) : Option Lean.Expr := do
  if x = size then return numEq cap
  if let some h := hs.lookup (.eq x size) then return h
  if let .u64Trunc (.u64Trunc a) := x then
    if let some h := hs.lookup (.eq (.u64Trunc a) size) then
      return mkApp3 (mkConst ``twice) (ev a) cap h
  if let .u64Trunc a := x then
    if let some h := hs.lookup (.eq (.u64Trunc x) size) then
      return mkApp3 (mkConst ``once) (ev a) cap h
  for (p,h) in hs do
    if let .eq (.bufLen 0) (.const n) := p then
      if numeral x == some n then
        return mkApp4 (mkConst ``Eq.symm [1]) (mkConst ``Nat) cap (toExpr n) h
  none

private def viaSize (hs : Given) (x : AExpr) : Option Lean.Expr := do
  if let some h := directSize hs x then return h
  for (p,h) in hs do
    if let .eq a b := p then
      if a = x then
        if let some g := directSize hs b then
          return mkApp5 (mkConst ``via) (ev a) (ev b) cap h g
  none

private def equalsSize (hs : Given) (x : AExpr) : Option E := do
  if let some h := viaSize hs x then return h
  let .u64Trunc (.u64Trunc a) := x | none
  return mkApp3 (mkConst ``twice) (ev a) cap (← viaSize hs (.u64Trunc a))

private def valid (hs : Given) : Option E := do
  for (p,h) in hs do
    if let .allRange i (.bufLen 0) (.lt (.bufGet 0 (.var j)) (.bufLen 0)) := p then
      if i == j then return h
  none

private def smaller (hs : Given) : Nat → AExpr → Option Lean.Expr
  | 0,_ => none
  | fuel+1,x => do
    for (p,h) in hs do
      if let .lt a b := p then
        if a = x then
          if let some eq := equalsSize hs b then
            return mkApp5 (mkConst ``bound) (ev a) (ev b) cap h eq
          if let some hLe := hs.lookup (.le b size) then
            return mkApp5 (mkConst ``Nat.lt_of_lt_of_le) (ev a) (ev b) cap h hLe
      if let .le a b := p then
        if a = x then
          if let some g := smaller hs fuel b then
            return mkApp5 (mkConst ``narrower) (ev a) (ev b) cap h g
    match x with
    | .add (.const 0) a => return mkApp3 (mkConst ``offset) (ev a) cap (← smaller hs fuel a)
    | .bufGet 0 i => return mkApp4 (mkConst ``Arithmetic.follow) cell (ev i) (← valid hs) (← smaller hs fuel i)
    | .u64Trunc a => return mkApp4 (mkConst ``smallMod) (ev a) (toExpr M) cap (← smaller hs fuel a)
    | .modConst a k => return mkApp4 (mkConst ``smallMod) (ev a) (toExpr k) cap (← smaller hs fuel a)
    | .divConst a k => return mkApp4 (mkConst ``smallDiv) (ev a) (toExpr k) cap (← smaller hs fuel a)
    | .const 0 =>
      for (p,h) in hs do
        if let .eq (.bufLen 0) (.const n) := p then
          guard (n > 0)
          return mkApp4 (mkConst ``positive) cap (toExpr n) h (naturalLt 0 n)
      none
    | _ => none

/-- Each conditional read is definitionally a lookup in a functional update.
Check the new value against the size at every layer. -/
private def stores (hs : Given) (binder : Nat) : AExpr → Option (E × E)
  | .bufGet 0 (.var j) => do
    guard (j == binder)
    return (cell,← valid hs)
  | .ite (.eq (.var j) i) x rest => do
    guard (j == binder && VCGen.need i ≤ binder && VCGen.need x ≤ binder)
    let (b,h) ← stores hs binder rest
    let proof ← updateForest b (ev i) (ev x) h (← smaller hs 32 x)
    return (mkApp3 (mkConst ``AbsBuf.set) b (ev i) (ev x),proof)
  | _ => none

private structure Position where
  l : AExpr
  r : AExpr
  f : AExpr
  proof : Lean.Expr

private def position (hs : Given) (stop : Option AExpr := none) : Option Position := do
  let some (.eq (.add l r) (.bufLen 0),sum) := hs.find? (fun (p,_) =>
    match p with | .eq (.add ..) _ => true | _ => false) | none
  let some (.eq _ (.const n),eq) := hs.find? (fun (p,_) =>
    match p with | .eq (.bufLen 0) (.const _) => true | _ => false) | none
  guard (n < M)
  let lim := mkApp4 (mkConst ``bySize) cap (toExpr n) eq (naturalLt n M)
  let mut c : Position := ⟨l,r,front,mkApp7 (mkConst ``start) cap (ev l) (ev r) (ev front)
    sum (← hs.lookup (.eq front l)) lim⟩
  for _ in [:hs.length] do
    if stop == some c.l then break
    let some more := hs.lookup (.ne c.r (.const 0)) | break
    let h := mkApp6 (mkConst ``advance) cap (ev c.l) (ev c.r) (ev c.f) c.proof more
    c := ⟨.u64Trunc (.add c.l (.u64Trunc (.const 1))),.u64Trunc (.sub c.r (.const 1)),
      .add (.add (.const 0) c.l) (.const 1),h⟩
  return c

/-- Abstract a chain of truncations and divisions relative to its input.
The only other accepted base is a successor, justified by a strict bound. -/
private def peel (x : AExpr) (y : AExpr) : Option (AExpr × Option AExpr) := do
  if x == y then return (.var 0,none)
  if numeral x == some 0 then return (.const 0,none)
  match x with
  | .u64Trunc a =>
    let (v,i) ← peel a y
    return (.u64Trunc v,i)
  | .modConst a k =>
    let (v,i) ← peel a y
    return (.modConst v k,i)
  | .divConst a k =>
    let (v,i) ← peel a y
    return (.divConst v k,i)
  | .add a k =>
    guard (numeral k == some 1)
    return (.add (.var 0) (.const 1),some (asWord a))
  | _ => none

private def atMost (hs : Given) (x y : AExpr) : Option E := do
  let (v,i) ← peel x y
  match i with
  | none => specializeVC ⟨[],.le v (.var 0)⟩ #[ev y]
  | some a =>
    let h := mkApp5 (mkConst ``changeBound) (ev a) (ev y) cap (← smaller hs 32 a) (← equalsSize hs y)
    specializeVC ⟨[.lt (.var 0) (.var 1)],.le v (.var 1)⟩ #[ev a,ev y,h]

private def equal (hs : Given) (x y : AExpr) : Option E := do
  if let some h := hs.lookup (.eq x y) then return h
  if x == y || (numeral x).any (fun n => numeral y == some n) then return numEq (ev y)
  if let some h := equalsSize hs x then
    if let some g := equalsSize hs y then
      return mkApp5 (mkConst ``Arithmetic.agree) (ev x) (ev y) cap h g
  let c ← position hs
  if x == c.f && y == size then
    return mkApp6 (mkConst ``done) cap (ev c.l) (ev c.r) (ev c.f) c.proof
      (← hs.lookup (.eq c.r (.const 0)))
  let .u64Trunc l := c.l | none
  if x == c.f && y == .u64Trunc c.l then
    return mkApp5 (mkConst ``frontier) cap (ev l) (ev c.r) (ev c.f) c.proof
  let .u64Trunc r := c.r | none
  guard (x == .add (.u64Trunc c.l) (.u64Trunc c.r) && y == size)
  return mkApp5 (mkConst ``Arithmetic.sum) cap (ev l) (ev r) (ev c.f) c.proof

private def arithmetic (hs : Given) : APred → Option E
  | .tt => some (mkConst ``True.intro)
  | .and (.eq (.add (.const 0) l) f) (.lt i (.bufLen 0)) => do
    let c ← position hs (some l)
    guard (l == c.l && f == c.f && i == .add (.const 0) l)
    return mkApp6 (mkConst ``Arithmetic.put) cap (ev c.l) (ev c.r) (ev c.f) c.proof
      (← hs.lookup (.ne c.r (.const 0)))
  | .and p q => do
    return mkApp5 (mkConst ``pair) env (toExpr p) (toExpr q) (← arithmetic hs p) (← arithmetic hs q)
  | .lt x y => do
    return mkApp5 (mkConst ``changeBound) (ev x) (ev y) cap (← smaller hs 32 x) (← equalsSize hs y)
  | .not (.not (.lt x y)) => do
    return mkApp5 (mkConst ``live) (ev x) (ev y) cap (← smaller hs 32 x) (← equalsSize hs y)
  | .allRange i (.bufLen 0) (.lt x (.bufLen 0)) => do return (← stores hs i x).2
  | .allRange _ n (.lt (.const 0) m) => do
    let k ← numeral n
    guard (n == m && k > 0)
    return mkApp2 (mkConst ``zeroed) (toExpr k) (naturalLt 0 k)
  | .eq x y => equal hs x y
  | .le x y => atMost hs x y
  | _ => none

def holdsProof (vc : ArithVC) : Except String E := do
  let some proof := arithmetic (given vc.assums) vc.goal | throw s!"unsolved VC {repr vc.goal}"
  let ht := mkApp2 (mkConst ``VCGen.Facts) (mkBVar 0) (toExpr vc.assums)
  return mkLambda `e .default (mkConst ``AbsEnv) (mkLambda `hs .default ht proof)

def certifyVCs (vcs : List ArithVC) : Emit Unit := do
  for (v,i) in vcs.zipIdx do
    let h ← (holdsProof v).mapError fun msg => s!"VC {i}: {msg}"
    let ref ← save (mkApp (mkConst ``ArithVC.Holds) (toExpr v)) h
    modify fun s => {s with proofs := (v,ref)::s.proofs}

def evidence (v : ArithVC) : Emit E := do
  let some h := (← get).proofs.lookup v | throw "replay requested a VC outside VCGen"
  return h

def discharge : Nat → List ArithVC → Emit (E × E)
  | _,[] => return (toExpr ([] : List ArithVC),mkConst ``ArithVC.nil_allHold)
  | _,[v] => do return (toExpr [v],mkApp2 (mkConst ``single) (toExpr v) (← evidence v))
  | 0,_ => throw "VC tree too deep"
  | k+1,vs => do
    let (a,b) := vs.splitAt (vs.length / 2)
    let (xs,h) ← discharge k a
    let (ys,g) ← discharge k b
    return (toExpr vs,mkApp4 (mkConst ``combine) xs ys h g)

end LambekLang.PSTT.EmitDeadArmKexp
