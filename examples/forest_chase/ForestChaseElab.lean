import LambekText.ParseLirt
import LambekProof.VCGen
import LambekProof.VCGenTests
import LambekKexp.QuoteProg

/-! # Forest chase IR elaboration and proof replay -/

namespace ForestChaseCert
open LambekSpec RawMachine LambekProof

/-! The elaborator reads the original IR and returns the same constructor tree
as the external bundle expectation. Parsing never enters the proof term. -/
open Lean Elab Term in
elab "forest_lirt " src:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok p := LambekText.parseLirt (← IO.FS.readFile (dir / src.getString))
    | throwError "could not parse {src}"
  return Lean.toExpr p

def zeros (k : Nat) := List.replicate k 0
def inner := [0,0,1] ++ zeros 12 ++ [1]
def optPlan : DeadArmPlan := [
  ⟨4, inner ++ [0,1], .brLt 40 24 78, 0⟩,
  ⟨4, inner ++ zeros 10 ++ [1], .brLt 44 24 63, 0⟩,
  ⟨5, zeros 14 ++ [1], .brLt 18 1 74, 0⟩,
  ⟨5, zeros 24 ++ [1], .brLt 22 1 49, 0⟩]
def lbkPlan : DeadArmPlan := [⟨2,[0,0],.brLt 5 1 9,0⟩]

def size := AExpr.bufLen 0
def front := AExpr.bufLen 1
def u (i : Nat) := AExpr.u64Trunc (.var i)
def forest := ForestChaseVC.validForest 0
def ready (len : Nat) : APred :=
  .and (.eq (u len) size) (.and (.eq front size) forest)
def initInv (len left right n : Nat) : APred :=
  .and (.eq size (.const n)) (.and (.eq (u len) size)
    (.and (.eq (.add (u left) (u right)) size) (.and (.eq front (u left)) forest)))
def running (len count : Nat) : APred := .and (ready len) (.eq (u count) size)
def chasing (len cur : Nat) : APred := .and (ready len) (.lt (u cur) size)
def summing (len : Nat) : APred := .and (running len 4) (.lt (u 26) size)
def buf : List BufSpec := [⟨0,0,1⟩]

def filled (len n : Nat) : APred := .and (ready len) (.eq size (.const n))

-- The returned length is result slot 1, at fn.numVals + 1 in postSub.
def fillSpec (n : Nat) : FnSpecAnn := ⟨1,filled 1 n,filled 102 n,buf⟩

def optAnns (isa : Bool) (n : Nat) : LoopAnns where
  fnSpecs := [
    fillSpec n,
    ⟨if isa then 2 else 3,running 1 3,.tt,buf⟩,
    ⟨4,running 1 4,running 92 4,buf⟩,
    ⟨5,chasing 1 3,.tt,buf⟩]
  loopInvs := [
    ⟨0,(if isa then [] else [0]) ++ [1] ++ zeros 10,initInv 28 32 33 n,[]⟩,
    ⟨1,[0,0,1] ++ zeros 9,filled 1 n,[]⟩,
    ⟨if isa then 2 else 3,zeros 5,running 11 3,[]⟩,
    ⟨4,[0,0,1] ++ zeros 11,summing 24,[]⟩,
    ⟨4,inner,.and (summing 24) (.lt (u 40) size),[]⟩,
    ⟨5,zeros 13,chasing 1 18,[]⟩]

def lbkAnns (main n : Nat) : LoopAnns where
  fnSpecs := [
    ⟨0,.tt,.le (u 7) (u 0),[]⟩,
    ⟨1,filled 1 n,filled 1 n,buf⟩,
    ⟨2,chasing 1 2,ready 1,buf⟩,
    ⟨3,running 1 2,running 1 2,buf⟩,
    ⟨4,running 1 2,.tt,buf⟩]
  loopInvs := [
    ⟨main,zeros 6 ++ [1] ++ zeros 4 ++ [1] ++ zeros 4,initInv 11 18 19 n,[]⟩,
    ⟨1,[0],filled 1 n,[]⟩,
    ⟨2,[],chasing 1 5,[]⟩,
    ⟨3,[0,0],.and (running 1 2) (.eq (u 2) (u 1)),[]⟩,
    ⟨4,[0],running 1 2,[]⟩]

namespace Replay
open Verify Examples.Replay

def envOfProg (p : Prog) := (index p).getD ⟨p,.nil,.nil,.nil,.nil,.nil,.nil,.nil⟩

theorem terminal {p : Env} {f : Func} {x y : Ctx} {t u : RawFuncTypes} {e : Expr}
    (ok : verifyExpr p f x e = some y)
    (col : RawFuncTypes.collect p t x e = some (u,x)) :
    Checked p f x t e y x u := ⟨ok,col⟩

def restore (x y : Ctx) (j : Nat) (vs : ValPorts) (cs : CapPorts) (q : NomQuant) :=
  { VCGenTests.Replay.unwind y x with joins := x.joins.put j (ports vs cs q) }

theorem joinPoint {p : Env} {f : Func} {x a y z b u v : Ctx} {t s r w : RawFuncTypes}
    {j : Nat} {vs : ValPorts} {cs : CapPorts} {q : NomQuant} {body cont : Expr}
    (fresh : (x.joins.get j).isNone = true)
    (tc : x.names.stackCells.isEmpty = true) (tp : x.stackPos.isEmpty = true)
    (bind : bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []}
      vs cs q = some a)
    (slots : t.record x = s)
    (left : Checked p f a s body y z r)
    (drop : restore x y j vs cs q = b)
    (reset : restore x z j vs cs q = b)
    (right : Checked p f b r cont u v w) :
    Checked p f x t (.jp j vs cs q body cont) u v w := by
  have move (d : Ctx) : d.unwind {x.toScope with joins := x.joins.put j (ports vs cs q)} x.undo =
      restore x d j vs cs q := by
    unfold restore
    rw [← VCGenTests.Replay.unwind_ok]
    rfl
  constructor
  · rw [verifyExpr,fresh,tc,tp]
    simp only [ite_true,Option.bind_eq_bind]
    rw [bind,show (guard True : Option Unit) = some () from rfl]
    dsimp only [Option.bind_some]
    rw [left.1]
    rw [← move] at drop
    subst b
    exact right.1
  · rw [RawFuncTypes.collect,tc,tp,slots]
    simp only [ite_true,Option.bind_eq_bind]
    rw [bind,Option.bind_some,left.2,Option.bind_some]
    dsimp only
    rw [move,reset]
    exact right.2

/-- A bounded straight-line segment ends before any control transfer. -/
private def segment : Nat → Expr → List Instr × Expr
  | k+1,.step op e =>
    let (ops,tail) := segment k e
    (op::ops,tail)
  | _,e => ([],e)

def verifySteps (p : Env) : List Instr → Ctx → RawFuncTypes → Option (Ctx × RawFuncTypes)
  | [],x,t => some (x,t)
  | i::is,x,t => do verifySteps p is (← Verify.step p x i) (t.record x)

theorem instrs (p : Env) (f : Func) (x y z a : Ctx) (t u v : RawFuncTypes)
    (next : Expr) (ops : List Instr) (go : verifySteps p ops x t = some (a,v))
    (rest : Checked p f a v next y z u) :
    Checked p f x t (ops.foldr Expr.step next) y z u := by
  induction ops generalizing x t with
  | nil => cases go; exact rest
  | cons i is ih =>
    rw [verifySteps] at go
    obtain ⟨mid,eq,h⟩ := option_bind_some go
    exact instr eq rfl (ih _ _ h)

open Lean Meta
local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩
deriving instance ToExpr for NomScope
deriving instance ToExpr for Ports
deriving instance ToExpr for Table
deriving instance ToExpr for Edit
deriving instance ToExpr for Verify.Scope
deriving instance ToExpr for Ctx
deriving instance ToExpr for Arm
deriving instance ToExpr for RawFuncTypes

/- Reify the verifier checkpoints. The only evidence supplied for each
local transition is reflexivity at its proposed output. -/
private def reflArg := mkConst `_reflArg

/-- All four optimized programs use the same fill body. Abstract the
surrounding context and the allocation length in each of its checkpoints. -/
structure FillInput where
  prog : Prog
  types : RawProgTypes
  isa : Bool
  n : Nat

private def saveProof (ty h : Lean.Expr) : MetaM Lean.Expr := do
  let (t,v) := ShareCommon.shareCommon' (ty,h)
  if !v.hasFVar then return mkConst (← mkAuxLemma [] t v)
  let some decl := (← getLCtx).findFromUserName? `fillInput | throwError "unexpected open replay"
  let arg := decl.toExpr
  -- Only replace the length expression in the symbolic predicates. Every
  -- rewritten checkpoint is checked under a universally quantified input.
  let sample := mkApp (mkConst ``AExpr.const) (mkRawNatLit 4096)
  let len := mkApp (mkConst ``AExpr.const) (mkApp (mkConst ``FillInput.n) arg)
  let abstractLength := fun (e : Lean.Expr) =>
    (e.replace fun a => if a == sample then some len else none).abstract #[arg]
  let t := mkForall `input .default decl.type (abstractLength t)
  let v := mkLambda `input .default decl.type (abstractLength v)
  return mkApp (mkConst (← mkAuxLemma [] t v)) arg

private def applyRule (rule : Name) (args : Array Lean.Expr) (inlineProof := false) : MetaM Lean.Expr := do
  let mut ty := (← getConstInfo rule).type
  let mut actual := #[]
  for arg in args do
    let .forallE _ dom body _ := ty | throwError "too many arguments to {rule}"
    if arg == reflArg then
      let some (t,_,rhs) := dom.eq? | throwError "expected equality in {rule}"
      actual := actual.push (mkApp2 (mkConst ``Eq.refl [1]) (t.instantiateRev actual)
        (rhs.instantiateRev actual))
    else actual := actual.push arg
    ty := body
  let h := mkAppN (mkConst rule) actual
  if inlineProof then return h
  saveProof (ty.instantiateRev actual) h

private def requireSome {α : Type} (x : Option α) : MetaM α := do
  let some v := x | throwError "verification replay failed"
  return v

private structure Result where
  y : Ctx
  z : Ctx
  slots : RawFuncTypes
  proof : Lean.Expr

private def replay (p : Env) (f : Func) (pe fe : Lean.Expr) :
    Nat → Ctx → RawFuncTypes → LambekSpec.Expr → MetaM Result
  | 0,_,_,_ => throwError "forest replay depth exceeded"
  | fuel+1,x,t,e => do
    let recNext := replay p f pe fe fuel
    let v := t.record x
    let a := reflArg
    let xe := toExpr x
    let te := toExpr t
    let ve := toExpr v
    match e with
    | .step .. =>
      let (ops,next) := segment 4 e
      let (y,w) ← requireSome (verifySteps p ops x t)
      let r ← recNext y w next
      let h ← applyRule (inlineProof := true) ``instrs #[pe,fe,xe,toExpr r.y,toExpr r.z,toExpr y,te,toExpr r.slots,
        toExpr w,toExpr next,toExpr ops,a,r.proof]
      return {r with proof := h}
    | .call dst vs cs ds es sub q next =>
      let y ← requireSome (caller p x dst vs cs ds es sub q)
      let r ← recNext y v next
      let h ← applyRule ``MultiReplay.call #[pe,fe,toExpr r.slots,toExpr dst,toExpr vs,
        toExpr cs,toExpr ds,toExpr es,toExpr sub,toExpr q,toExpr next,xe,toExpr y,toExpr r.y,
        toExpr r.z,te,ve,a,a,r.proof]
      return {r with proof := h}
    | .loop vs cs w ds es q body =>
      let port := ports ds es q
      let y ← requireSome (complete x port vs cs w)
      let z ← requireSome (bindPorts p {y with loop := some port} ds es q)
      let r ← recNext z v body
      let h ← applyRule ``enterLoop #[pe,fe,xe,toExpr r.y,toExpr r.z,toExpr y,toExpr z,
        te,toExpr r.slots,ve,toExpr body,toExpr ds,toExpr es,toExpr q,toExpr vs,toExpr cs,
        toExpr w,a,a,a,a,a,r.proof]
      return {r with proof := h}
    | .jp j vs cs q body next =>
      let y ← requireSome (bindPorts p {x with floor := x.cs.size, top := none, live := 0, undo := []} vs cs q)
      let l ← recNext y v body
      let b := restore x l.y j vs cs q
      let r ← recNext b l.slots next
      let h ← applyRule ``joinPoint #[pe,fe,xe,toExpr y,toExpr l.y,toExpr l.z,toExpr b,
        toExpr r.y,toExpr r.z,te,ve,toExpr l.slots,toExpr r.slots,toExpr j,toExpr vs,
        toExpr cs,toExpr q,toExpr body,toExpr next,a,a,a,a,a,l.proof,a,a,r.proof]
      return {r with proof := h}
    | .branch test [lhs,rhs] =>
      let (base,specs) ← requireSome (narrow p x 2 test)
      let [first,second] := specs | throwError "expected two arms"
      let res ← requireSome (specs.foldlM reserve base)
      let s := specs.foldl RawFuncTypes.recordArm (v.record base)
      let left ← requireSome (activate res first)
      let l ← recNext left s lhs
      let mid := l.y.unwind res.toScope res.undo
      let right ← requireSome (activate mid second)
      let r ← recNext right l.slots rhs
      let fin := r.y.unwind mid.toScope mid.undo
      let h ← applyRule ``VCGenTests.Replay.fork #[pe,fe,xe,toExpr base,toExpr res,toExpr left,
        toExpr right,toExpr l.y,toExpr l.z,toExpr mid,toExpr r.y,toExpr r.z,toExpr fin,te,
        toExpr s,toExpr l.slots,toExpr r.slots,toExpr test,toExpr lhs,toExpr rhs,toExpr specs,
        toExpr first,toExpr second,a,a,a,a,a,l.proof,a,a,a,r.proof,a,a]
      return ⟨fin,fin,r.slots,h⟩
    | _ =>
      let y ← requireSome (verifyExpr p f x e)
      let h ← applyRule (inlineProof := true) ``terminal #[pe,fe,xe,toExpr y,te,ve,toExpr e,a,a]
      return ⟨y,x,v,h⟩

private def verifyAll (p : Prog) (pe : Lean.Expr) : MetaM Lean.Expr := do
  let env := envOfProg p
  let ee := mkApp (mkConst ``envOfProg) pe
  let mut table : RawProgTypes := .nil
  let mut rows := #[]
  let a := reflArg
  for f in p.funcs do
    let some scope := f.quant.scope? | throwError "bad signature"
    let x ← requireSome (bindPorts env {names := scope.addNom .stack 0, nextPack := scope.noms.pack.length}
      f.paramVals f.paramCaps {})
    let y ← requireSome (x.bindC x.cs.size (.stackTop 0 0))
    let fe := toExpr f
    let r ← replay env f ee fe 160 y {} f.body
    let ok ← applyRule ``MultiReplay.Checked.ofBody #[ee,fe,toExpr r.y.calls,toExpr r.slots,
      toExpr scope,toExpr x,toExpr y,toExpr r.y,toExpr r.z,a,a,a,a,a,r.proof,a,a,a]
    rows := rows.push (f,r.y.calls,r.slots,table,ok)
    table := table.put f.id r.slots
  let ts := toExpr table
  let mut h := mkApp2 (mkConst ``MultiReplay.CheckedFuncs.nil) ee ts
  let mut graph : MultiReplay.Graph := []
  let mut fs : List Func := []
  for (f,calls,slots,t,ok) in rows.reverse do
    h ← applyRule ``MultiReplay.CheckedFuncs.cons #[ee,toExpr f,toExpr calls,toExpr slots,
      toExpr fs,toExpr graph,toExpr t,ts,ok,h]
    fs := f :: fs
    graph := (f.id,calls) :: graph
  applyRule ``MultiReplay.replayProg #[ee,toExpr graph,ts,pe,a,a,a,a,a,a,a,a,h,a]

deriving instance ToExpr for AExpr, APred
deriving instance ToExpr for ArithVC
deriving instance ToExpr for BufSpec
deriving instance ToExpr for FnSpecAnn

end Replay

namespace Arithmetic
open ForestChaseVC

theorem fact {e : AbsEnv} (ps : List APred) (h : VCGen.Facts e ps) (i : Nat) (p : APred)
    (eq : listGet ps i = some p) : p.eval e := by
  apply h
  clear h
  induction ps generalizing i with
  | nil => cases i <;> contradiction
  | cons a ps ih =>
    cases i with
    | zero => cases eq; exact .head _
    | succ i => exact .tail _ (ih i eq)

theorem left (e : AbsEnv) (a b : APred) (h : (APred.and a b).eval e) : a.eval e := h.1
theorem right (e : AbsEnv) (a b : APred) (h : (APred.and a b).eval e) : b.eval e := h.2
theorem pair (e : AbsEnv) (a b : APred) (h : a.eval e) (g : b.eval e) :
    (APred.and a b).eval e := ⟨h,g⟩

def U (x : Nat) := x % 18446744073709551616
theorem via (a b c : Nat) (h : a = b) (g : b = c) : a = c := h.trans g
theorem agree (a b c : Nat) (h : a = c) (g : b = c) : a = b := h.trans g.symm
theorem twice (x n : Nat) (h : U x = n) : U (U x) = n := (Nat.mod_mod ..).trans h
theorem once (x n : Nat) (h : U (U x) = n) : U x = n := (Nat.mod_mod ..).symm.trans h
theorem smallMod (x k n : Nat) (h : x < n) : x % k < n := Nat.lt_of_le_of_lt (Nat.mod_le ..) h
theorem smallDiv (x k n : Nat) (h : x < n) : x / k < n := Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
theorem offset (x n : Nat) (h : x < n) : 0 + x < n := by rw [Nat.zero_add]; exact h
theorem narrower (x y n : Nat) (h : x ≤ y) (g : y < n) : x < n := Nat.lt_of_le_of_lt h g
theorem bound (x y n : Nat) (h : x < y) (g : y = n) : x < n := Nat.lt_of_lt_of_eq h g
theorem changeBound (x y n : Nat) (h : x < n) (g : y = n) : x < y := Nat.lt_of_lt_of_eq h g.symm
theorem live (x y n : Nat) (h : x < n) (g : y = n) : ¬¬ x < y :=
  fun bad => bad (changeBound x y n h g)
theorem follow (b : AbsBuf) (i : Nat) (f : ValidForest b) (h : i < b.len) : b.get i < b.len :=
  f i h
theorem parent (x : Nat) : U (U x % 4294967296) ≤ U x :=
  Nat.le_trans (Nat.mod_le ..) (Nat.mod_le ..)
theorem half (x : Nat) : U (U (U (U (U x) / 2)) % 4294967296) ≤ U x := by
  apply Nat.le_trans (parent _)
  unfold U
  rw [Nat.mod_mod,Nat.mod_mod]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.div_le_self ..)

def flag (x y : Nat) := if x < y then 1 else 0
def switch (x : Nat) := if x ≤ 1 then x else 1
theorem less (x y : Nat) (h : switch (U (U (flag x y))) = 1) : x < y := by
  by_cases lt : x < y
  · exact lt
  · unfold flag at h; rw [ite_eq_right lt] at h; contradiction
theorem lessByte (x y : Nat) (h : switch (U (U (U (flag x y)) % 256)) = 1) : x < y := by
  by_cases lt : x < y
  · exact lt
  · unfold flag at h; rw [ite_eq_right lt] at h; contradiction

/-- Each unrolled initialization step advances the readable prefix by one.
Both lengths are bounded by the allocation, so word truncation is exact. -/
def Cursor (n l r f : Nat) := l + r = n ∧ f = l ∧ n < 18446744073709551616
theorem start (n l r f : Nat) (sum : l + r = n) (eq : f = l)
    (lt : n < 18446744073709551616) : Cursor n l r f := ⟨sum,eq,lt⟩
theorem put (n l r f : Nat) (c : Cursor n l r f) (more : r ≠ 0) : 0 + l = f ∧ 0 + l < n := by
  rw [Nat.zero_add,c.2.1,← c.1]
  exact ⟨rfl,Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero more)⟩
theorem advance (n l r f : Nat) (c : Cursor n l r f) (more : r ≠ 0) :
    Cursor n (U (l + 1)) (U (r - 1)) (0 + l + 1) := by
  obtain ⟨sum,_,le⟩ := c
  unfold U
  rw [Nat.mod_eq_of_lt (by omega : l + 1 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : r - 1 < 18446744073709551616)]
  exact ⟨by omega,by omega,le⟩
theorem done (n l r f : Nat) (c : Cursor n l r f) (endR : r = 0) : f = n :=
  c.2.1.trans (by rw [← c.1,endR,Nat.add_zero])
theorem sum (n l r f : Nat) (c : Cursor n (U l) (U r) f) : U (U l) + U (U r) = n := by
  rw [show U (U l) = U l from Nat.mod_mod ..,show U (U r) = U r from Nat.mod_mod ..]
  exact c.1
theorem frontier (n l r f : Nat) (c : Cursor n (U l) r f) : f = U (U l) :=
  c.2.1.trans (Nat.mod_mod ..).symm
theorem bySize (n k : Nat) (h : n = k) (lt : k < 18446744073709551616) :
    n < 18446744073709551616 := h.symm ▸ lt
theorem positive (n k : Nat) (h : n = k) (lt : 0 < k) : 0 < n := h.symm ▸ lt
theorem bytes (x : Nat) (eq : U (U x) % 4 = 0) : U x = U (U (U x) / 4) * 4 := by
  have sm : U (U x) / 4 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ (by decide))
  have a : U (U (U x) / 4) = U (U x) / 4 := Nat.mod_eq_of_lt sm
  have h := Nat.div_add_mod (U (U x)) 4
  rw [eq,Nat.add_zero,Nat.mul_comm] at h
  rw [a,h]
  exact (Nat.mod_mod ..).symm

theorem zeroed (k : Nat) (lt : 0 < k) : ∀ _i : Nat, _i < k → 0 < k := fun _ _ => lt
end Arithmetic


namespace Replay
open Lean Meta Arithmetic
local instance : ToExpr Nat := ⟨mkRawNatLit,mkConst ``Nat⟩

/- Proof synthesis uses two bound variables, the environment and the
hypotheses. All applications below are checked in the kernel. -/
private def env := mkBVar 1
private def ev (a : AExpr) := mkApp2 (mkConst ``AExpr.eval) env (toExpr a)
private def cell := mkApp2 (mkConst ``AbsEnv.bufs) env (toExpr 0)
private def cap := ev size
private def M := 18446744073709551616
private def numEq (n : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) n
private def yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def naturalLt (a b : Nat) :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (toExpr (a+1)) (toExpr b) yes

private abbrev Given := List (APred × Lean.Expr)
private def asWord : AExpr → AExpr
  | .modConst a 18446744073709551616 => .u64Trunc a
  | a => a

private def splitFacts (p : APred) (h : Lean.Expr) : Given :=
  match p with
  | .and a b =>
    let proj := fun n => mkApp4 (mkConst n) env (toExpr a) (toExpr b) h
    splitFacts a (proj ``Arithmetic.left) ++ splitFacts b (proj ``Arithmetic.right)
  | .eq (.ite (.le t _) _ _) (.const 1) =>
    match t with
    | .u64Trunc (.modConst (.ite (.lt a b) _ _) _) =>
      [(.lt (asWord a) (asWord b),mkApp3 (mkConst ``less) (ev a) (ev b) h)]
    | .u64Trunc (.modConst (.u64Trunc (.modConst (.ite (.lt a b) _ _) _)) _) =>
      [(.lt (asWord a) (asWord b),mkApp3 (mkConst ``lessByte) (ev a) (ev b) h)]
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
      if x = .u64Trunc (.u64Trunc (.const n)) then
        return mkApp4 (mkConst ``Eq.symm [1]) (mkConst ``Nat) cap (toExpr n) h
  none

private def equalsSize (hs : Given) (x : AExpr) : Option Lean.Expr := do
  if let some h := directSize hs x then return h
  for (p,h) in hs do
    if let .eq a b := p then
      if a = x then
        if let some g := directSize hs b then
          return mkApp5 (mkConst ``via) (ev a) (ev b) cap h g
  none

private def valid (hs : Given) : Option Lean.Expr :=
  (hs.find? fun (p,_) => match p with | .allRange .. => true | _ => false).map Prod.snd

private def smaller (hs : Given) : Nat → AExpr → Option Lean.Expr
  | 0,_ => none
  | fuel+1,x => do
    for (p,h) in hs do
      if let .lt a b := p then
        if a = x then
          if let some eq := equalsSize hs b then
            return mkApp5 (mkConst ``bound) (ev a) (ev b) cap h eq
      if let .le a b := p then
        if a = x then
          return mkApp5 (mkConst ``narrower) (ev a) (ev b) cap h (← smaller hs fuel b)
    match x with
    | .add (.const 0) a => return mkApp3 (mkConst ``offset) (ev a) cap (← smaller hs fuel a)
    | .bufGet 0 i => return mkApp4 (mkConst ``Arithmetic.follow) cell (ev i) (← valid hs) (← smaller hs fuel i)
    | .u64Trunc a => return mkApp4 (mkConst ``smallMod) (ev a) (toExpr M) cap (← smaller hs fuel a)
    | .modConst a k => return mkApp4 (mkConst ``smallMod) (ev a) (toExpr k) cap (← smaller hs fuel a)
    | .divConst a k => return mkApp4 (mkConst ``smallDiv) (ev a) (toExpr k) cap (← smaller hs fuel a)
    | .const 0 =>
      for (p,h) in hs do
        if let .eq (.bufLen 0) (.const n) := p then
          return mkApp4 (mkConst ``positive) cap (toExpr n) h (naturalLt 0 n)
      none
    | _ => none

/-- Each conditional read is definitionally a lookup in a functional update.
Check the new value against the size at every layer. -/
private def stores (hs : Given) : AExpr → Option (Lean.Expr × Lean.Expr)
  | .bufGet .. => do return (cell,← valid hs)
  | .ite (.eq _ i) x rest => do
    let (b,h) ← stores hs rest
    let p := mkApp5 (mkConst ``ForestChaseVC.ValidForest.set) b (ev i) (ev x) h
      (← smaller hs 32 x)
    return (mkApp3 (mkConst ``AbsBuf.set) b (ev i) (ev x),p)
  | _ => none

private structure Position where
  l : AExpr
  r : AExpr
  f : AExpr
  proof : Lean.Expr

private def position (hs : Given) : Option Position := do
  let some (.eq (.add l r) _,sum) := hs.find? (fun (p,_) =>
    match p with | .eq (.add ..) _ => true | _ => false) | none
  let some (.eq _ (.const n),eq) := hs.find? (fun (p,_) =>
    match p with | .eq (.bufLen 0) (.const _) => true | _ => false) | none
  let lim := mkApp4 (mkConst ``bySize) cap (toExpr n) eq (naturalLt n M)
  let mut c : Position := ⟨l,r,front,mkApp7 (mkConst ``start) cap (ev l) (ev r) (ev front)
    sum (← hs.lookup (.eq front l)) lim⟩
  for _ in [:4] do
    let some more := hs.lookup (.ne c.r (.const 0)) | break
    let h := mkApp6 (mkConst ``advance) cap (ev c.l) (ev c.r) (ev c.f) c.proof more
    c := ⟨.u64Trunc (.add c.l (.const 1)),.u64Trunc (.sub c.r (.const 1)),
      .add (.add (.const 0) c.l) (.const 1),h⟩
  return c

private def arithmetic (hs : Given) : APred → Option Lean.Expr
  | .tt => some (mkConst ``True.intro)
  | .and (.eq (.add (.const 0) _) _) (.lt _ (.bufLen 0)) => do
    let c ← position (hs.drop 1)
    return mkApp6 (mkConst ``Arithmetic.put) cap (ev c.l) (ev c.r) (ev c.f) c.proof
      (← hs.lookup (.ne c.r (.const 0)))
  | .and p q => do
    return mkApp5 (mkConst ``pair) env (toExpr p) (toExpr q) (← arithmetic hs p) (← arithmetic hs q)
  | .lt x y => do
    return mkApp5 (mkConst ``changeBound) (ev x) (ev y) cap (← smaller hs 32 x) (← equalsSize hs y)
  | .not (.not (.lt x y)) => do
    return mkApp5 (mkConst ``live) (ev x) (ev y) cap (← smaller hs 32 x) (← equalsSize hs y)
  | .allRange _ (.bufLen 0) (.lt x _) => do return (← stores hs x).2
  | .allRange _ n _ => do
    let k := n.eval ⟨fun _ => 0,fun _ => ⟨0,fun _ => 0⟩⟩
    return mkApp2 (mkConst ``zeroed) (toExpr k) (naturalLt 0 k)
  | .eq x (.bufLen 0) => do
    if let some h := equalsSize hs x then return h
    let c ← position hs
    if let some endR := hs.lookup (.eq c.r (.const 0)) then
      return mkApp6 (mkConst ``done) cap (ev c.l) (ev c.r) (ev c.f) c.proof endR
    let .u64Trunc l := c.l | none
    let .u64Trunc r := c.r | none
    return mkApp5 (mkConst ``Arithmetic.sum) cap (ev l) (ev r) (ev c.f) c.proof
  | .eq (.add ..) (.u64Trunc (.u64Trunc _)) => do
    let c ← position hs
    let .u64Trunc l := c.l | none
    return mkApp5 (mkConst ``frontier) cap (ev l) (ev c.r) (ev c.f) c.proof
  | .eq (.u64Trunc x) (.mul ..) => do
    let some (_,h) := hs.head? | none
    return mkApp2 (mkConst ``bytes) (ev x) h
  | .eq x y => do
    if let some h := hs.lookup (.eq x y) then return h
    if let some h := equalsSize hs x then
      if let some g := equalsSize hs y then
        return mkApp5 (mkConst ``Arithmetic.agree) (ev x) (ev y) cap h g
    return numEq (ev y)
  | .le (.u64Trunc (.modConst (.u64Trunc (.var i)) _)) _ =>
    some (mkApp (mkConst ``parent) (ev (.var i)))
  | .le .. => some (mkApp (mkConst ``half) (ev (.var 0)))
  | _ => none

private def prove (vc : ArithVC) : MetaM Lean.Expr := do
  let some proof := arithmetic (given vc.assums) vc.goal | throwError "unsolved VC {repr vc}"
  let ht := mkApp2 (mkConst ``VCGen.Facts) (mkBVar 0) (toExpr vc.assums)
  return mkLambda `e .default (mkConst ``AbsEnv) (mkLambda `hs .default ht proof)

theorem single (v : ArithVC) (h : v.Holds) : ArithVC.allHold [v] :=
  ArithVC.cons_allHold.mpr ⟨h,ArithVC.nil_allHold⟩

theorem combine (vs ws : List ArithVC) (h : ArithVC.allHold vs) (g : ArithVC.allHold ws) :
    ArithVC.allHold (vs ++ ws) := by
  intro vc mem
  exact (List.mem_append.mp mem).elim (h vc) (g vc)

/-- Balance concatenations so proof depth grows logarithmically in the
number of paths through the unrolled stores. -/
private def discharge : Nat → List ArithVC → MetaM (Lean.Expr × Lean.Expr)
  | _,[] => return (toExpr ([] : List ArithVC),mkConst ``ArithVC.nil_allHold)
  | _,[v] => do return (ShareCommon.shareCommon' (toExpr [v]),mkApp2 (mkConst ``single) (toExpr v) (← prove v))
  | 0,_ => throwError "VC tree too deep"
  | k+1,vs => do
    let (a,b) := vs.splitAt (vs.length / 2)
    let (xs,h) ← discharge k a
    let (ys,g) ← discharge k b
    let zs := ShareCommon.shareCommon' (toExpr vs)
    let proof := mkApp4 (mkConst ``combine) xs ys h g
    return (zs,proof)

open VCGen
deriving instance ToExpr for VCGen.View
deriving instance ToExpr for VCGen.Val
deriving instance ToExpr for Region
deriving instance ToExpr for Store

/- Keep the list of obligations existential at every node. In particular,
a join with many incoming paths never reifies the concatenated VC list. -/
theorem together {a b : VCs} (ha : Pass a) (hb : Pass b) : Pass (both a b) := by
  obtain ⟨xs,rfl,h⟩ := ha
  obtain ⟨ys,rfl,g⟩ := hb
  exact ⟨_,rfl,combine xs ys h g⟩

theorem leaf (o : VCs) (vs : List ArithVC) (eq : o = some vs) (ok : ArithVC.allHold vs) :
    Pass o := ⟨vs,eq,ok⟩

section
variable (b : Block) (js : Joins) (back : Handler) (path : BranchPath)
  (x : Store) (ps : List APred)

theorem walkStep (op : Instr) (next : LambekSpec.Expr) (ed : VCGen.Edit)
    (eq : instr b.ctx.prog b.slots x op = some ed)
    (valid : ArithVC.Holds ⟨ps,ed.goal⟩)
    (h : Pass (walk b js back (path ++ [0]) next ed.toStore ps)) :
    Pass (walk b js back path (.step op next) x ps) := by
  rw [walk,eq,stepVC,Option.bind_eq_bind,Option.bind_some]
  split
  · exact h
  · obtain ⟨vs,eqv,hv⟩ := h
    unfold VCGen.emit
    rw [eqv]
    exact ⟨_,rfl,ArithVC.cons_allHold.mpr ⟨valid,hv⟩⟩

def runSteps (b : Block) (ps : List APred) : List Instr → Store → Option (Store × List ArithVC)
  | [],x => some (x,[])
  | op::ops,x => do
    let ed ← instr b.ctx.prog b.slots x op
    let (y,vs) ← runSteps b ps ops ed.toStore
    return (y,match ed.goal with | .tt => vs | g => ⟨ps,g⟩::vs)

theorem walkSteps (ops : List Instr) (next : LambekSpec.Expr) (y : Store) (vs : List ArithVC)
    (eq : runSteps b ps ops x = some (y,vs)) (ok : ArithVC.allHold vs)
    (h : Pass (walk b js back (ops.foldl (fun p _ => p ++ [0]) path) next y ps)) :
    Pass (walk b js back path (ops.foldr LambekSpec.Expr.step next) x ps) := by
  induction ops generalizing path x vs with
  | nil => cases eq; exact h
  | cons op ops ih =>
    rw [runSteps] at eq
    obtain ⟨ed,hit,g⟩ := option_bind_some eq
    obtain ⟨⟨z,ws⟩,go,r⟩ := option_bind_some g
    cases r
    have parts : ArithVC.Holds ⟨ps,ed.goal⟩ ∧ ArithVC.allHold ws := by
      cases hg : ed.goal <;> rw [hg] at ok
      · exact ⟨fun _ _ => True.intro,ok⟩
      all_goals exact ArithVC.cons_allHold.mp ok
    exact walkStep b js back path x ps op _ ed hit parts.1 (ih _ _ _ go parts.2 h)

def pushJoin (j : Nat) (vs : ValPorts) (body : LambekSpec.Expr) : Joins :=
  (j,useArgs (vs.map Prod.fst) (walk b js back (path ++ [0]) body)) :: js

theorem walkJoin (j : Nat) (vs : ValPorts) (cs : CapPorts) (q : NomQuant)
    (body next : LambekSpec.Expr) (fresh : js.lookup j = none)
    (h : Pass (walk b (pushJoin b js back path j vs body) back (path ++ [1]) next x ps)) :
    Pass (walk b js back path (.jp j vs cs q body next) x ps) := by
  rw [walk,fresh]
  exact h

theorem walkJump (j : Nat) (rs cs : List Nat) (w : ExistsWits) (ds : List Nat)
    (k : Check) (y : Store) (hit : js.lookup j = some (useArgs ds k))
    (bind : x.bind ds rs = some y) (h : Pass (k y ps)) :
    Pass (walk b js back path (.jmp j rs cs w) x ps) := by
  rw [walk,hit,Option.bind_eq_bind,Option.bind_some]
  dsimp only [useArgs]
  rw [bind]
  exact h

def loopBack (shape : Store) (fixed : Nat) (ds : List Nat) (inv : APred) : Handler :=
  useArgs ds fun y qs => y.cut shape fixed ds qs inv

theorem walkLoop (rs cs : List Nat) (w : ExistsWits) (vs : ValPorts) (es : CapPorts)
    (q : NomQuant) (body : LambekSpec.Expr) (shape : Store) (inv : APred) (a c : List ArithVC)
    (eq : (fun k => loopVC b.ctx b.id b.fixed path (vs.map Prod.fst) rs k x ps) =
      fun k => both (some a) (both (some c)
        (k (loopBack shape b.fixed (vs.map Prod.fst) inv) (shape.header (vs.map Prod.fst)) [inv])))
    (ha : ArithVC.allHold a) (hc : ArithVC.allHold c)
    (h : Pass (walk b js (loopBack shape b.fixed (vs.map Prod.fst) inv) (path ++ [0])
      body (shape.header (vs.map Prod.fst)) [inv])) :
    Pass (walk b js back path (.loop rs cs w vs es q body) x ps) := by
  rw [walk,show loopVC _ _ _ _ _ _ _ _ _ = _ from
    congrFun eq (fun back => walk b js back (path ++ [0]) body)]
  exact together ⟨_,rfl,ha⟩ (together ⟨_,rfl,hc⟩ h)

theorem walkCall (id : Nat) (rs cs ds es : List Nat) (sub : CallSubst) (q : NomQuant)
    (next : LambekSpec.Expr) (y : Store) (qs : List APred) (a c : List ArithVC) (pre : APred)
    (eq : (fun k => callVC b.ctx b.fixed id rs ds k x ps) =
      fun k => both (some a) (both (some c) (VCGen.emit ps pre (k y qs))))
    (ha : ArithVC.allHold a) (hc : ArithVC.allHold c) (hp : ArithVC.Holds ⟨ps,pre⟩)
    (h : Pass (walk b js back (path ++ [0]) next y qs)) :
    Pass (walk b js back path (.call (.direct id) rs cs ds es sub q next) x ps) := by
  rw [walk]
  change Pass (callVC _ _ _ _ _ _ _ _)
  rw [show callVC _ _ _ _ _ _ _ _ = _ from congrFun eq (walk b js back (path ++ [0]) next)]
  refine together ⟨_,rfl,ha⟩ (together ⟨_,rfl,hc⟩ ?_)
  obtain ⟨vs,g,v⟩ := h
  unfold VCGen.emit
  rw [g]
  exact ⟨_,rfl,ArithVC.cons_allHold.mpr ⟨hp,v⟩⟩

/-- Keep the continuation abstract while reducing branches and route.
The switch visits arm 1 first. A planned dead arm emits a single VC. -/
inductive Leg where
  | live (i : Nat) (y : Store) (qs : List APred)
  | dead (v : ArithVC)
deriving ToExpr

def Leg.run (k : Arms) : Leg → VCs
  | .live i y qs => k i y qs
  | .dead v => some [v]

abbrev armsOf (l r : LambekSpec.Expr) : Arms := walkArms b js back path [l,r]

theorem liveLeg (l r : LambekSpec.Expr) (i : Nat) (y : Store) (qs : List APred)
    (h : Pass (walk b js back (path ++ [i]) (if i = 0 then l else r) y qs))
    (small : decide (i < 2) = true) : Pass (Leg.run (armsOf b js back path l r) (.live i y qs)) := by
  match i with
  | 0 => exact h
  | 1 => exact h
  | n+2 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (of_decide_eq_true small))))

theorem deadLeg (k : Arms) (v : ArithVC) (h : v.Holds) : Pass (Leg.run k (.dead v)) :=
  ⟨_,rfl,single v h⟩

theorem walkFork (test : NarrowCond) (l r : LambekSpec.Expr) (a c : Leg)
    (eq : (fun k => branches b.ctx.prog b.slots x (route b.ctx.plan b.id path test ps k) test) =
      fun k => both (a.run k) (c.run k))
    (ha : Pass (a.run (armsOf b js back path l r))) (hc : Pass (c.run (armsOf b js back path l r))) :
    Pass (walk b js back path (.branch test [l,r]) x ps) := by
  rw [walk,show branches _ _ _ _ _ = _ from congrFun eq (armsOf b js back path l r)]
  exact together ha hc

theorem walkPack (test : NarrowCond) (l r : LambekSpec.Expr) (a : Leg)
    (eq : (fun k => branches b.ctx.prog b.slots x (route b.ctx.plan b.id path test ps k) test) =
      fun k => a.run k)
    (ha : Pass (a.run (armsOf b js back path l r))) :
    Pass (walk b js back path (.branch test [l,r]) x ps) := by
  rw [walk,show branches _ _ _ _ _ = _ from congrFun eq (armsOf b js back path l r)]
  exact ha
end

def contract (ctx : VCGen.Context) (fn : Func) (t : RawFuncTypes) (spec : FnSpecAnn)
    (region : Region) : Block :=
  ⟨ctx,fn.id,t,fn.paramVals.length,returns ctx.prog fn spec region⟩

theorem checkOne (ctx : VCGen.Context) (fn : Func) (t : RawFuncTypes) (spec : FnSpecAnn)
    (region : Region) (eq : resolve ctx spec = some (fn,t,region))
    (h : Pass (walk (contract ctx fn t spec region) [] missing [] fn.body
      ⟨params fn,region⟩ [spec.pre])) : Pass (checkFn ctx spec) := by
  rw [checkFn,eq]
  exact h

theorem checkNil (ctx : VCGen.Context) : Pass (checkFns ctx []) := ⟨[],rfl,ArithVC.nil_allHold⟩
theorem checkCons (ctx : VCGen.Context) (s : FnSpecAnn) (ss : List FnSpecAnn)
    (h : Pass (checkFn ctx s)) (g : Pass (checkFns ctx ss)) : Pass (checkFns ctx (s::ss)) :=
  together h g

theorem checkSplit (ctx : VCGen.Context) (fn : Func) (slots : RawFuncTypes)
    (validPlan : ctx.plan.all (VCGen.valid ctx.prog) = true)
    (init : (initRawState ctx.prog [] [] 4096).isSome = true)
    (entry : ctx.prog.lookupFunc? ctx.prog.main = some fn)
    (args : fn.paramVals.isEmpty = true)
    (layout : ctx.types.get fn.id = some slots)
    (fs : Pass (checkFns ctx ctx.ann.fnSpecs))
    (main : Pass (walk ⟨ctx,fn.id,slots,0,halt⟩ [] missing [] fn.body VCGen.start [])) :
    Pass (generate ctx) := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp init
  unfold generate
  rw [validPlan,ite_eq_left rfl,hit,Option.bind_eq_bind,Option.bind_some,entry,
    Option.bind_eq_bind,Option.bind_some,args,ite_eq_left rfl,layout,Option.bind_eq_bind,
    Option.bind_some]
  exact together fs main

theorem finish (ctx : VCGen.Context)
    (solo : ctx.prog.usesThreads = false) (plain : ctx.prog.usesAtomics = false)
    (ext : ctx.prog.hasExtern = false)
    (verified : verifyProg ctx.prog = .ok () ∧ RawProgTypes.build ctx.prog = some ctx.types)
    (checked : Pass (generate ctx)) :
    ClosedDeadArmBundle ctx.prog (ctx.plan.map fun a => (a.funcId,a.path,a.liveArm)) := by
  obtain ⟨vs,h,g⟩ := checked
  exact vcgen_sound _ _ _ _ vs ⟨solo,plain⟩ ext verified.1 verified.2 h g

private def checkpoint (v : Lean.Expr) : MetaM Lean.Expr := do
  mkAuxDefinitionFor (← mkAuxDeclName (kind := `_state)) (ShareCommon.shareCommon' v)
    (compile := false)

/- Predict the continuations for the branch forms used here. The equality
in walkFork/walkPack checks these predictions against branches and route. -/
private def legs (b : Block) (x : Store) (ps : List APred) (test : NarrowCond) :
    Option (Leg × Option Leg) := do
  let pair := fun y p z q => (Leg.live 0 y (p::ps),some (Leg.live 1 z (q::ps)))
  let put := fun d v => {x with regs := x.regs.putV d v}
  match test with
  | .brSwitch r 1 =>
    let a ← x.regs.read r
    let t := AExpr.ite (.le a (.const 1)) a (.const 1)
    return (.live 1 x (.eq t (.const 1)::ps),some (.live 0 x (.eq t (.const 0)::ps)))
  | .brLt r n d =>
    let v ← x.regs.scalar r
    let p := APred.lt (.u64Trunc v) (← x.regs.read n)
    let other := if want b.ctx.plan b.id test 1 then Leg.live 1 x (.not p::ps)
      else .dead ⟨ps,.not (.not p)⟩
    return (.live 0 (put d (.scalar v)) (p::ps),some other)
  | .brNz r d =>
    let v ← x.regs.scalar r
    let p := APred.ne (.u64Trunc v) (.const 0)
    let dst := match ← b.slots.valTy r with | .len .. => Val.ghost | _ => .scalar v
    return pair (put d dst) p x (.not p)
  | .brDivLen r stride d =>
    let a ← x.regs.read r
    let p := APred.eq (.modConst a stride) (.const 0)
    return pair (put d (.scalar (.divConst a stride))) p x (.not p)
  | .brUnconsLen r _ eq one tail =>
    let a ← x.regs.read r
    let z := (put one .ghost).regs.putV tail (.scalar (.sub a (.const 1)))
    return pair (put eq .ghost) (.eq a (.const 0)) {x with regs := z} (.ne a (.const 0))
  | .brAllocCell size _ _ _ _ _ len r al .. =>
    let a ← x.regs.read size
    let regs := ((put len (.scalar a)).regs.putV r (.pointer 1 (.const 0))).putV al .ghost
    return pair ⟨regs,.cell .u8 (.zero a) (.const 0)⟩ .tt x .tt
  | .brOpenPack pid _ _ _ slots _ specs =>
    let .nicheNull j := (← b.ctx.prog.packs.lookup? pid).disc | none
    let i ← niche (← x.regs.get (← listGet slots j))
    let spec ← listGet specs i
    let ed ← unpackEdit x slots spec.valDsts spec.zeroWitDsts
    return (.live i ed.toStore (.tt::ps),none)
  | _ => none

private structure Jump where
  ds : List Nat
  k : Lean.Expr
  resume : Store → List APred → MetaM Lean.Expr

private def replayWalk (b : Block) (be : Lean.Expr) :
    Nat → List (Nat × Jump) → Lean.Expr → Handler → Lean.Expr → BranchPath →
    LambekSpec.Expr → Store → List APred → MetaM Lean.Expr
  | 0,_,_,_,_,_,_,_,_ => throwError "forest walk depth exceeded"
  | fuel+1,js,je,back,bk,path,e,x,ps => do
    let go := replayWalk b be fuel
    let descend := fun i => go js je back bk (path ++ [i])
    let base := #[be,je,bk,toExpr path]
    let args := base ++ #[toExpr x,toExpr ps]
    let a := reflArg
    match e with
    | .step .. =>
      let (ops,next) := segment 4 e
      let (y,vs) ← requireSome (runSteps b ps ops x)
      let (vsE,g) ← discharge 16 vs
      let h ← go js je back bk (path ++ zeros ops.length) next y ps
      applyRule (inlineProof := true) ``walkSteps (args ++ #[toExpr ops,toExpr next,toExpr y,vsE,a,g,h])
    | .jp j vs cs q body next =>
      let k := mkAppN (mkConst ``walk) (base.set! 3 (toExpr (path ++ [0])) |>.push (toExpr body))
      let jump : Jump := ⟨vs.map Prod.fst,k,descend 0 body⟩
      let push := mkAppN (mkConst ``pushJoin) (base ++ #[toExpr j,toExpr vs,toExpr body])
      let h ← go ((j,jump)::js) push back bk (path ++ [1]) next x ps
      applyRule (inlineProof := true) ``walkJoin (args ++ #[toExpr j,toExpr vs,toExpr cs,toExpr q,toExpr body,toExpr next,a,h])
    | .jmp j rs cs w =>
      let dest ← requireSome (js.lookup j)
      let y ← requireSome (x.bind dest.ds rs)
      let h ← dest.resume y ps
      applyRule (inlineProof := true) ``walkJump (args ++ #[toExpr j,toExpr rs,toExpr cs,toExpr w,toExpr dest.ds,dest.k,toExpr y,a,a,h])
    | .branch test [l,r] =>
      let (u,v) ← requireSome (legs b x ps test)
      let arms := base ++ #[toExpr l,toExpr r]
      let proveLeg := fun leg => do
        match leg with
        | Leg.live i y qs =>
          let h ← descend i (if i == 0 then l else r) y qs
          applyRule (inlineProof := true) ``liveLeg (arms ++ #[toExpr i,toExpr y,toExpr qs,h,a])
        | .dead vc =>
          applyRule (inlineProof := true) ``deadLeg #[mkAppN (mkConst ``armsOf) arms,toExpr vc,← prove vc]
      let branch := args ++ #[toExpr test,toExpr l,toExpr r,toExpr u]
      let h ← proveLeg u
      match v with
      | none => applyRule ``walkPack (branch ++ #[a,h])
      | some z => applyRule ``walkFork (branch ++ #[toExpr z,a,h,← proveLeg z])
    | .loop rs cs w vs es q body =>
      let ds := vs.map Prod.fst
      let ann ← requireSome (b.ctx.ann.loopInvs.find? fun i => decide (i.funcId = b.id ∧ i.path = path))
      let shape ← requireSome (x.bind ds rs)
      let head := shape.header ds
      let (us,hu) ← discharge 16 (← requireSome (shape.cut shape b.fixed ds ps ann.inv))
      let (ws,hw) ← discharge 16 (← requireSome (bufferVC head [ann.inv] ann.bufs))
      let k := mkApp4 (mkConst ``loopBack) (toExpr shape) (toExpr b.fixed) (toExpr ds) (toExpr ann.inv)
      let h ← go js je (loopBack shape b.fixed ds ann.inv) k (path ++ [0]) body head [ann.inv]
      applyRule ``walkLoop (args ++ #[toExpr rs,toExpr cs,toExpr w,toExpr vs,toExpr es,toExpr q,
        toExpr body,toExpr shape,toExpr ann.inv,us,ws,a,hu,hw,h])
    | .call (.direct id) rs cs ds es sub q next =>
      let spec ← requireSome (b.ctx.ann.fnSpecs.find? (·.funcId == id))
      let (fn,_,region) ← requireSome (resolve b.ctx spec)
      let r ← requireSome (File.assign [] (fn.paramVals.map Prod.fst) (← requireSome (x.regs.args rs)))
      let input : Store := ⟨r,if region.isPure then .pure else x.region⟩
      let n := nextFresh b.fixed x input ps
      let xs := symbols (n + fn.paramVals.length) ds.length
      let kept := if region.isPure then x.regs else x.regs.keep
      let out ← requireSome (kept.assign ds (retTemplate b.ctx.prog fn xs))
      let y : Store := ⟨out,if region.isPure then x.region else region⟩
      let post := (postSub fn (resumeSub fn region input n) xs).inst spec.post
      let qs := post :: returnFacts region.isPure ps
      let (us,hu) ← discharge 16 (← requireSome (bufferVC input ps spec.bufs))
      let (ws,hw) ← discharge 16 (← requireSome (matchFile ps (input.sub 0) r (params fn)))
      let pre := (input.sub 0).inst spec.pre
      let h ← descend 0 next y qs
      applyRule ``walkCall (args ++ #[toExpr id,toExpr rs,toExpr cs,toExpr ds,toExpr es,toExpr sub,
        toExpr q,toExpr next,toExpr y,toExpr qs,us,ws,toExpr pre,a,hu,hw,← prove ⟨ps,pre⟩,h])
    | .ret .. | .contLoop .. =>
      let (vs,h) ← discharge 16 (← requireSome (walk b [] back path e x ps))
      let o := mkAppN (mkConst ``walk) (base ++ #[toExpr e,toExpr x,toExpr ps])
      applyRule (inlineProof := true) ``leaf #[o,vs,a,h]
    | _ => throwError "unsupported forest control flow"

private def replayBody (b : Block) (block : Lean.Expr) (fn : Func) (x : Store) (ps : List APred) :
    MetaM Lean.Expr := do
  let be ← if block.hasFVar then pure block else checkpoint block
  let je := mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Handler))
  replayWalk b be 256 [] je missing (mkConst ``missing) [] fn.body x ps

def fillBlock (data : Func × RawFuncTypes) (a : FillInput) : Block :=
  contract ⟨a.prog,a.types,optPlan,optAnns a.isa a.n⟩ data.1 data.2
    (fillSpec a.n) (.cell .u32 (.input 0) front)

def FillProof (data : Func × RawFuncTypes) : Prop :=
  ∀ a, Pass (walk (fillBlock data a) [] missing [] data.1.body
    ⟨params data.1,.cell .u32 (.input 0) front⟩ [filled 1 a.n])

private def fillExample : Lean.Elab.Term.TermElabM (VCGen.Context × Func × RawFuncTypes × FnSpecAnn × Region) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok p := LambekText.parseLirt (← IO.FS.readFile (dir / "lean_forest.lirt")) | throwError "bad lirt"
  let ctx : VCGen.Context := ⟨p,← requireSome (RawProgTypes.build p),optPlan,optAnns false 4096⟩
  let spec ← requireSome ctx.ann.fnSpecs.head?
  let (fn,t,r) ← requireSome (resolve ctx spec)
  return (ctx,fn,t,spec,r)

open Lean.Elab Term in
elab "forest_fill_data" : term => do
  let (_,fn,t,_,_) ← fillExample
  return toExpr (fn,t)

open Lean.Elab Term in
elab "certify_fill " id:ident : term => do
  let (ctx,fn,t,s,r) ← fillExample
  let data ← elabTerm id none
  withLocalDeclD `fillInput (mkConst ``FillInput) fun a => do
    let block := mkApp2 (mkConst ``fillBlock) data a
    let h ← replayBody (contract ctx fn t s r) block fn ⟨params fn,r⟩ [s.pre]
    let body ← saveProof (← inferType h) h
    mkLambdaFVars #[a] body

private def replayFns (ctx : VCGen.Context) (ce fill : Lean.Expr) : List FnSpecAnn → MetaM Lean.Expr
  | [] => return mkApp (mkConst ``checkNil) ce
  | s::ss => do
    let (fn,t,reg) ← requireSome (resolve ctx s)
    let args := #[ce,toExpr fn,toExpr t,toExpr s,toExpr reg]
    let h ← if ctx.prog.main == 0 && s.funcId == 1 then pure fill else
      replayBody (contract ctx fn t s reg) (mkAppN (mkConst ``contract) args)
        fn ⟨params fn,reg⟩ [s.pre]
    let head ← applyRule ``checkOne (args ++ #[reflArg,h])
    applyRule ``checkCons #[ce,toExpr s,toExpr ss,head,← replayFns ctx ce fill ss]

open Lean.Elab Term in
elab "certify_ir " id:ident src:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := src.getString
  let .ok p := LambekText.parseLirt (← IO.FS.readFile (dir / file)) | throwError "bad lirt"
  let some types := RawProgTypes.build p | throwError "slot replay failed"
  let n := if file.endsWith "_bench.lirt" then 4096 else 64
  let isa := file.startsWith "isa"
  let ann := if p.main == 0 then optAnns isa n else lbkAnns p.main n
  let plan := if p.main == 0 then optPlan else lbkPlan
  let pe ← elabTerm id (some (mkConst ``Prog))
  let ae := if p.main == 0 then mkApp2 (mkConst ``optAnns) (toExpr isa) (toExpr n)
            else mkApp2 (mkConst ``lbkAnns) (toExpr p.main) (toExpr n)
  let de := Lean.mkConst (if p.main == 0 then ``optPlan else ``lbkPlan)
  let verified ← verifyAll p pe
  let a := reflArg
  let ctx : VCGen.Context := ⟨p,types,plan,ann⟩
  let te ← checkpoint (toExpr types)
  let ce ← checkpoint (mkApp4 (mkConst ``VCGen.Context.mk) pe te de ae)
  let input := mkApp4 (mkConst ``FillInput.mk) pe te (toExpr isa) (toExpr n)
  let fs ← replayFns ctx ce (mkApp (mkConst `ForestChaseCert.sharedFill) input) ann.fnSpecs
  let fn ← requireSome (p.lookupFunc? p.main)
  let slots ← requireSome (types.get fn.id)
  let block := mkApp5 (mkConst ``Block.mk) ce (toExpr fn.id) (toExpr slots) (toExpr 0) (mkConst ``halt)
  let main ← replayBody ⟨ctx,fn.id,slots,0,halt⟩ block fn VCGen.start []
  let chk ← applyRule ``checkSplit #[ce,toExpr fn,toExpr slots,a,a,a,a,a,fs,main]
  applyRule ``finish #[ce,a,a,a,verified,chk]

end Replay
end ForestChaseCert
