import LambekBackend.Native.RegAlloc

namespace LambekBackend
open LambekSpec RegAlloc

private theorem eachTrue {α : Type} {xs : List α} {test : α → Bool}
    (h : xs.all test = true) (x : α) (hx : x ∈ xs) : test x = true := by
  induction hx with
  | head => exact (Bool.and_eq_true_iff.mp h).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp h).2

namespace V3

mutual
def same : MSSAExpr → MSSAExpr → Bool
  | .step i n, .step j m => i == j && same n m
  | .call k xs ds a n, .call l ys es b m =>
    k == l && xs == ys && ds == es && a == b && same n m
  | .spawn f xs d a b, .spawn g ys e c m =>
    f == g && xs == ys && d == e && same a c && same b m
  | .join h ds n, .join k es m => h == k && ds == es && same n m
  | .jp j ps b n, .jp k qs c m => j == k && ps == qs && same b c && same n m
  | .loop xs ps b, .loop ys qs c => xs == ys && ps == qs && same b c
  | .branch q es, .branch r fs => q == r && sameArms es fs
  | .jmp j xs, .jmp k ys => j == k && xs == ys
  | .contLoop xs, .contLoop ys => xs == ys
  | .tailCall k xs a, .tailCall l ys b => k == l && xs == ys && a == b
  | .ret xs a, .ret ys b => xs == ys && a == b
  | .exit x, .exit y => x == y
  | .trap, .trap => true
  | _, _ => false

def sameArms : List MSSAExpr → List MSSAExpr → Bool
  | [], [] => true
  | x::xs, y::ys => same x y && sameArms xs ys
  | _, _ => false
end

mutual
def reloads (e : MSSAExpr) (tail : RoRematSpec := []) : RoRematSpec :=
  match e with
  | .step (.rematReload d q) n => (d,q)::reloads n tail
  | .step _ n | .call _ _ _ _ n | .join _ _ n | .loop _ _ n => reloads n tail
  | .jp _ _ a b | .spawn _ _ _ a b => reloads a (reloads b tail)
  | .branch _ es => armReloads es tail
  | _ => tail

def armReloads : List MSSAExpr → RoRematSpec → RoRematSpec
  | [], t => t
  | e::es, t => reloads e (armReloads es t)
end

/- Lexical dominance is checked independently of liveness. In particular
the handle is bound only on success and a join's parameters only in its
body. Each private slot has one writer at its owning value's binder. -/
mutual
def scopedTree (cs : Classes) (s : Verify.Table Unit) : Tree → Bool
  | .node p bs =>
    p.valid && p.uses.all (fun x => (s.get x).isSome) &&
    p.defs.all (fun d => cs[d]?.join.isSome) &&
    scopedArms cs (p.defs.foldl (fun t d => t.put d ()) s) bs

def scopedArms (cs : Classes) (s : Verify.Table Unit) : List Tree → Bool
  | [] => true
  | b::bs => scopedTree cs s b && scopedArms cs s bs
end

def scopeOK (arch : ArchId) (f : MSSAFunc) :=
  let t := analyze (envFor arch f) f.body
  scopedTree f.classes .nil (.node { defs := f.params.map Prod.fst } [t])

def spec (f : MSSAFunc) (ps : List Point) : RoRematSpec :=
  let raw := f.body.recipes
  let recipes := raw.foldl (fun t (x,q) => t.put x q) (Verify.Table.nil : Verify.Table RematRecipe)
  let unavailable := ps.foldl (fun bad pt =>
    let live := pt.liveIn
    pt.uses.foldl (fun t x =>
      match recipes.get x with
      | some q => if q.bases.all live.contains then t else t.put x ()
      | none => t) bad) (Verify.Table.nil : Verify.Table Unit)
  raw.filter fun (x,_) => (unavailable.get x).isNone

/-- Count homes before assigning physical identities. For an ordinary
instruction each evicted operand needs a transient register. Parallel
copies can transfer directly to or from a slot. -/
def capacity (a : TargetABI) (cs : Classes) (h : Homes) (pt : Point) : Bool :=
  let resident := fun x => (regAt h x).isSome
  let keep := pt.through.filter resident
  let inputs := if pt.ordinary then unionLive pt.uses.eraseDups keep else pt.liveIn.filter resident
  let outputs := (if pt.ordinary then pt.defs else pt.defs.filter resident) ++ keep
  [RegBank.gpr,.vec].all fun b =>
    let inBank := fun x => (cls cs x).bank == b
    let k := (pool a b).length
    inputs.countP inBank ≤ k && outputs.countP inBank ≤ k

def validSlots (ww : WordWidth) (f : MSSAFunc) :=
  let slots := layout ww f.classes f.alloc
  slots.map Prod.fst == List.range slots.length &&
    f.spillLayout == slots && f.spillCount == slots.length

def homeOK (cs : Classes) (h : Homes) (rs : Verify.Table RematRecipe) (x : Nat) (l : AllocLoc) :=
  match l with
  | .reg _ => true
  | .spill _ b w => b == (cls cs x).bank && w == (cls cs x).width
  | .remat q => rs.get x == some q && q.bases.all fun b => (regAt h b).isSome

/-- Replay only marker insertion for the submitted homes. No spilling
heuristic, color choice or register preference is trusted. -/
def valid (arch : ArchId) (f : MSSAFunc) (ps : List Point) (h : Homes) : Bool :=
  let ds := ps.flatMap Point.defs
  let rs := f.roRemat.foldl (fun t (x,q) => t.put x q) (Verify.Table.nil : Verify.Table RematRecipe)
  scopeOK arch f && Verify.unique ds && Verify.unique (f.alloc.map Prod.fst) &&
    f.alloc.length == ds.length && ds.all (fun x => h[x]?.join.isSome) &&
    validSlots arch.wordWidth f && f.roRemat == spec f ps &&
    f.alloc.all (fun (x,l) => homeOK f.classes h rs x l) &&
    ps.all (capacity (targetABI arch f.cc) f.classes h) &&
    same (spillExpr arch f h) f.spilledExpr

def preserved (src : CapMachFunc) (f : MSSAFunc) :=
  let g := eraseFunc src
  g.id == f.id && g.cc == f.cc && g.abi == f.abi && g.params == f.params &&
    g.classes.toList == f.classes.toList && g.numVals == f.numVals && g.depRegs == f.depRegs &&
    g.feats == f.feats && same g.body f.body

def recorded (r : MVReg × RematRecipe) : RoRematSpec → Bool
  | [] => false
  | t::ts => if r = t then true else recorded r ts

theorem recorded_mem {r : MVReg × RematRecipe} {rs : RoRematSpec}
    (h : recorded r rs = true) : r ∈ rs := by
  induction rs with
  | nil => cases h
  | cons t ts ih =>
    rw [recorded] at h
    split at h
    · subst t
      exact .head _
    · exact .tail _ (ih h)

def checkPair (arch : ArchId) (pair : CapMachFunc × MSSAFunc) :=
  let (src,f) := pair
  let raw := (eraseFunc src).roRemat
  preserved src f && valid arch f (liveness arch f) (homes f) &&
    (reloads f.spilledExpr).all fun r => recorded r f.roRemat && recorded r raw

end V3

def checkSpill (before : CapMachProg) (after : MSSAProg) : Bool :=
  before.arch == after.arch && before.main == after.main && before.deadArms == after.deadArms &&
    before.statics == after.statics && before.externs == after.externs &&
    before.funcs.length == after.funcs.length &&
    (before.funcs.zip after.funcs).all (V3.checkPair before.arch)

theorem checkSpill_preserves_ro_remat {before : CapMachProg} {after : MSSAProg}
    (h : checkSpill before after = true) {src : CapMachFunc} {f : MSSAFunc}
    (hf : (src,f) ∈ before.funcs.zip after.funcs) {x : MVReg} {q : RematRecipe}
    (hr : (x,q) ∈ V3.reloads f.spilledExpr) :
    (x,q) ∈ f.roRemat ∧ (x,q) ∈ (eraseFunc src).roRemat := by
  have hp := eachTrue (Bool.and_eq_true_iff.mp h).2 _ hf
  have hs := (Bool.and_eq_true_iff.mp hp).2
  have pair := Bool.and_eq_true_iff.mp (eachTrue hs _ hr)
  exact ⟨V3.recorded_mem pair.1,V3.recorded_mem pair.2⟩

namespace V4

def callee (p : MSSAProg) (id : FuncId) := p.funcs.find? (·.id == id)

def callOK (p : MSSAProg) (k : MCallTarget) (args rets : List VClass) (a : CallABI) : Bool :=
  match k with
  | .direct id => (callee p id).any fun g =>
    g.abi == a && a == callABI p.arch g.cc args rets
  | .extern id => (p.externs.find? (·.id == id)).any fun e =>
    a == callABI p.arch e.cc args rets
  | .closure _ | .indirect _ => a == callABI p.arch .fast args rets

def portsOK (cs : Classes) (ps : MPorts) :=
  ps.all fun (x,c) => cs[x]?.join == some c

mutual
def abiExpr (p : MSSAProg) (f : MSSAFunc) : MSSAExpr → Bool
  | .step _ n => abiExpr p f n
  | .call k xs ds a n =>
    callOK p k (valClasses f.classes xs) (valClasses f.classes ds) a && abiExpr p f n
  | .spawn id xs d y z =>
    (callee p id).any (fun g => valClasses f.classes xs == g.abi.args.map CallSlot.cls) &&
    cls f.classes d == .gpr && abiExpr p f y && abiExpr p f z
  | .join h _ n => cls f.classes h == .gpr && abiExpr p f n
  | .jp _ ps b n => portsOK f.classes ps && abiExpr p f b && abiExpr p f n
  | .loop _ ps b => portsOK f.classes ps && abiExpr p f b
  | .branch _ es => abiArms p f es
  | .tailCall k xs a =>
    callOK p k (valClasses f.classes xs) (f.abi.rets.map CallSlot.cls) a &&
    a.returnABI == f.abi.returnABI && a.rets == f.abi.rets && a.stackBytes ≤ f.abi.stackBytes
  | .ret xs a => a == f.abi && valClasses f.classes xs == a.rets.map CallSlot.cls
  | _ => true

def abiArms (p : MSSAProg) (f : MSSAFunc) : List MSSAExpr → Bool
  | [] => true
  | e::es => abiExpr p f e && abiArms p f es
end

def classOK (arch : ArchId) (a : TargetABI) (cs : Classes) (m : Nat × AllocLoc) :=
  match m.2 with
  | .reg r =>
    r.arch == arch && r.bank == (cls cs m.1).bank && (pool a r.bank).contains r &&
    StackReg.reg r != a.stackReg && r != a.frameReg && !a.scratchGprs.contains r
  | _ => true

def survives (a : TargetABI) (h : Homes) (pt : Point) (x : Nat) :=
  match regAt h x with
  | some r => (!pt.cross || a.calleeSaved.contains r) && !pt.constraint.clobbers.contains r
  | none => true

def fixedOK (h : Homes) (pt : Point) :=
  pt.uses.all fun x => (regAt h x).all fun r =>
    !pt.constraint.clobbers.contains r || pt.constraint.inputs.contains (x,r)

def respectsABI (p : MSSAProg) (f : MSSAFunc) (ps : List Point) (h : Homes) :=
  let a := targetABI p.arch f.cc
  portsOK f.classes f.params &&
    f.abi == callABI p.arch f.cc (f.params.map Prod.snd) (f.abi.rets.map CallSlot.cls) &&
    abiExpr p f f.body && f.alloc.all (classOK p.arch a f.classes) &&
    ps.all fun pt => fixedOK h pt && (temporaries a f.classes h pt).isSome &&
      pt.through.all (survives a h pt)

def separate (h : Homes) (x y : Nat) : Bool :=
  match h[x]?.join, h[y]?.join with
  | some (.reg r), some (.reg s) => r != s
  | some (.spill i ..), some (.spill j ..) => i != j
  | none, _ | _, none => false
  | _, _ => true

def independent (h : Homes) (xs : List Nat) :=
  xs.all fun x => xs.all fun y => x == y || separate h x y

/-- Include dead outputs too. Their writes must not destroy live values. -/
def cliques (pt : Point) := [pt.liveIn, pt.liveOut, pt.defs ++ pt.through]

def valid (p : MSSAProg) (f : MSSAFunc) :=
  let ps := liveness p.arch f
  let h := homes f
  Verify.unique f.body.joinIds && V3.valid p.arch f ps h && respectsABI p f ps h &&
    ps.all fun pt => (cliques pt).all (independent h)

end V4

def checkAlloc (p : MSSAProg) : Bool :=
  Verify.unique (p.funcs.map MSSAFunc.id) && p.funcs.all (V4.valid p)

theorem checkAlloc_unique_joinIds {p : MSSAProg} (h : checkAlloc p = true)
    {f : MSSAFunc} (hf : f ∈ p.funcs) : Verify.unique f.body.joinIds = true := by
  have ok := eachTrue (Bool.and_eq_true_iff.mp h).2 _ hf
  simp only [V4.valid,Bool.and_eq_true] at ok
  exact ok.1.1.1

theorem checkAlloc_no_interference {p : MSSAProg} (h : checkAlloc p = true)
    {f : MSSAFunc} (hf : f ∈ p.funcs) {pt : Point} (hp : pt ∈ liveness p.arch f)
    {xs : List MVReg} (hs : xs ∈ V4.cliques pt) {x y : MVReg}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) : V4.separate (homes f) x y = true := by
  have ok := eachTrue (Bool.and_eq_true_iff.mp h).2 _ hf
  have c := eachTrue (Bool.and_eq_true_iff.mp ok).2 _ hp
  have i := eachTrue c _ hs
  have pair := eachTrue (eachTrue i _ hx) _ hy
  have no : (x == y) = false := by
    cases e : x == y with
    | false => rfl
    | true => exact False.elim (ne (Nat.eq_of_beq_eq_true e))
  rw [no] at pair
  exact pair

theorem checkAlloc_respects_abi {p : MSSAProg} (h : checkAlloc p = true)
    {f : MSSAFunc} (hf : f ∈ p.funcs) :
    V4.respectsABI p f (liveness p.arch f) (homes f) = true ∧
    ∀ pt ∈ liveness p.arch f, pt.cross = true → ∀ x ∈ pt.through,
      ∀ r, regAt (homes f) x = some r → r ∈ (targetABI p.arch f.cc).calleeSaved := by
  have ok := eachTrue (Bool.and_eq_true_iff.mp h).2 _ hf
  have abi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  refine ⟨abi, ?_⟩
  intro pt hp cross x hx r hr
  have atPt := eachTrue (Bool.and_eq_true_iff.mp abi).2 _ hp
  have safe := eachTrue (Bool.and_eq_true_iff.mp atPt).2 _ hx
  unfold V4.survives at safe
  rw [hr, cross] at safe
  exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp safe).1

namespace SW

def savedAt (plan : ShrinkWrapPlan) (pt : Point) :=
  pt.regions.reverse.flatMap fun i => (plan.saves.lookup i).getD []

def restoredAt (plan : ShrinkWrapPlan) (pt : Point) :=
  (plan.restores.lookup pt.site).getD []

def balanced (a : TargetABI) (cs : Classes) (h : Homes) (plan : ShrinkWrapPlan) (pt : Point) :=
  let saved := savedAt plan pt
  saved.eraseDups == saved && (writes a cs h pt).all saved.contains &&
    decide (restoredAt plan pt = if pt.terminal then saved.reverse else [])

/-- Inside a sealed join/loop region all points have the same ancestor
stack. Restrict saves to region entries and restores to exits, so no edge
can enter or leave a partially saved region. -/
def valid (arch : ArchId) (f : MSSAFunc) :=
  let ps := liveness arch f
  let a := targetABI arch f.cc
  let h := homes f
  let plan := f.shrinkWrap
  f.savedCalleeRegs == protectedRegs a f &&
    Verify.unique (plan.saves.map Prod.fst) && Verify.unique (plan.restores.map Prod.fst) &&
    (plan.saves.all fun (i,rs) => !rs.isEmpty &&
      ps.any (fun pt => pt.site == i && pt.regions.head? == some i) &&
      rs.all fun r => ps.any fun pt =>
        pt.regions.contains i && (writes a f.classes h pt).contains r) &&
    (plan.restores.all fun (i,rs) => !rs.isEmpty && ps.any fun pt => pt.site == i && pt.terminal) &&
    ps.all (balanced a f.classes h plan)

end SW

def verifySW (p : MSSAProg) := p.funcs.all (SW.valid p.arch)

theorem verifySW_balanced {p : MSSAProg} (h : verifySW p = true)
    {f : MSSAFunc} (hf : f ∈ p.funcs) {pt : Point} (hp : pt ∈ liveness p.arch f) :
    (∀ r ∈ writes (targetABI p.arch f.cc) f.classes (homes f) pt,
      r ∈ SW.savedAt f.shrinkWrap pt) ∧
    SW.restoredAt f.shrinkWrap pt =
      (if pt.terminal then (SW.savedAt f.shrinkWrap pt).reverse else []) := by
  have ok := eachTrue h _ hf
  have b := eachTrue (Bool.and_eq_true_iff.mp ok).2 _ hp
  obtain ⟨covered,restore⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨?_, of_decide_eq_true restore⟩
  intro r hr
  exact List.contains_iff_mem.mp (eachTrue (Bool.and_eq_true_iff.mp covered).2 _ hr)

end LambekBackend
