import LambekProof.MultiReplay

/-! Local verification and slot collection share the same control-flow checkpoints. -/
namespace LambekProof.VCGenReplay
open LambekSpec RawMachine Verify Examples.Replay

/-- Replaying each undo on the list spine avoids repeated size tests
under nested array updates. -/
def update {α : Type} : Nat → α → List α → List α
  | _,_,[] => []
  | 0,v,_::vs => v::vs
  | i+1,v,x::vs => x::update i v vs

theorem update_eq {α : Type} (i : Nat) (v : α) (xs : List α) :
    update i v xs = xs.set i v := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (x :: ·) (ih xs)

def reset : List Verify.Edit → Array (Option V) → Array (Option C) →
    Array (Option V) × Array (Option C)
  | [],vs,cs => (vs,cs)
  | .val i::es,vs,cs => reset es ⟨update i none vs.toList⟩ cs
  | .cap i v::es,vs,cs => reset es vs ⟨update i v cs.toList⟩

theorem reset_ok (edits : List Verify.Edit) (vs : Array (Option V)) (cs : Array (Option C)) :
    edits.foldl (fun (vs,cs) edit => match edit with
      | .val i => (vs.setIfInBounds i none,cs)
      | .cap i v => (vs,cs.setIfInBounds i v)) (vs,cs) = reset edits vs cs := by
  induction edits generalizing vs cs with
  | nil => rfl
  | cons ed es ih =>
    cases ed <;> rw [List.foldl_cons,reset] <;> dsimp only <;> rw [ih]
    all_goals rw [update_eq,← Array.toList_setIfInBounds]

def unwind (x z : Ctx) : Ctx :=
  let (vs,cs) := reset x.undo x.vs x.cs
  {x with vs,cs,toScope := z.toScope,undo := z.undo}

theorem unwind_ok (x z : Ctx) : x.unwind z.toScope z.undo = unwind x z := by
  unfold Ctx.unwind
  erw [reset_ok x.undo x.vs x.cs]
  rfl

/-- Both arms start in the scope left by narrowing. Opening a linear pack
consumes its token before either arm reserves its witnesses. Verification
and collection must unwind to the same scope between arms. -/
theorem fork {env : Env} {fn : Func} {x base res l r y z mid u v fin : Ctx}
    {t start next out : RawFuncTypes} {test : NarrowCond} {lhs rhs : Expr}
    (specs : List Arm) (a b : Arm)
    (testOk : narrow env x 2 test = some (base,specs)) (pair : specs = [a,b])
    (reserveOk : specs.foldlM reserve base = some res)
    (slots : specs.foldl RawFuncTypes.recordArm ((t.record x).record base) = start)
    (left : activate res a = some l)
    (checkLeft : Checked env fn l start lhs y z next)
    (dropLeft : unwind y res = mid)
    (resetLeft : unwind z res = mid)
    (right : activate mid b = some r)
    (checkRight : Checked env fn r next rhs u v out)
    (dropRight : unwind u mid = fin)
    (resetRight : unwind v mid = fin) :
    Checked env fn x t (.branch test [lhs,rhs]) fin fin out := by
  rw [← unwind_ok] at dropLeft resetLeft dropRight resetRight
  subst specs
  constructor
  · rw [verifyExpr,show [lhs,rhs].length = 2 from rfl,testOk]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [reserveOk,Option.bind_some,verifyArms,left,Option.bind_eq_bind,Option.bind_some,
      checkLeft.1,Option.bind_some,dropLeft,verifyArms,right,Option.bind_eq_bind,Option.bind_some,
      checkRight.1,Option.bind_some,dropRight]
    rfl
  · rw [RawFuncTypes.collect,show [lhs,rhs].length = 2 from rfl,testOk]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [reserveOk,Option.bind_some,slots,RawFuncTypes.collectArms,left,Option.bind_eq_bind,
      Option.bind_some,checkLeft.2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [resetLeft,RawFuncTypes.collectArms,right,Option.bind_eq_bind,Option.bind_some,checkRight.2]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [resetRight]
    rfl

def envOfProg (p : Prog) := (index p).getD ⟨p,.nil,.nil,.nil,.nil,.nil,.nil,.nil⟩

theorem terminal {p : Env} {f : Func} {x y : Ctx} {t u : RawFuncTypes} {e : Expr}
    (ok : verifyExpr p f x e = some y)
    (col : RawFuncTypes.collect p t x e = some (u,x)) :
    Checked p f x t e y x u := ⟨ok,col⟩

def restore (x y : Ctx) (j : Nat) (vs : ValPorts) (cs : CapPorts) (q : NomQuant) :=
  { unwind y x with joins := x.joins.put j (ports vs cs q) }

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
    rw [← unwind_ok]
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
def segment : Nat → Expr → List Instr × Expr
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

end LambekProof.VCGenReplay
