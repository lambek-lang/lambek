import LambekProof.VCGen
import LambekProof.VCGenReplayVerify

/-! Replay a certificate one transition at a time. The verifier and VC walk
share the same program, but each transition has its own reduction boundary. -/
namespace LambekProof.VCGenReplay
open LambekSpec RawMachine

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

theorem single (v : ArithVC) (h : v.Holds) : ArithVC.allHold [v] :=
  ArithVC.cons_allHold.mpr ⟨h,ArithVC.nil_allHold⟩

theorem combine (vs ws : List ArithVC) (h : ArithVC.allHold vs) (g : ArithVC.allHold ws) :
    ArithVC.allHold (vs ++ ws) := by
  intro vc mem
  exact (List.mem_append.mp mem).elim (h vc) (g vc)

open VCGen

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

end LambekProof.VCGenReplay
