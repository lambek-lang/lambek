import LambekSpec.Passes.CertMemOpt
import LambekProof.ConcDeadBranch

namespace LambekSpec.Passes
open LambekProof

variable {p q : Prog} {plan : CertLivePlan}

theorem CertMemOpt.check_sound {phase} (ok : CertMemOpt.check phase p q = true) :
    WfProgRefines p q := by
  have eq : (CertMemOpt.replay phase p q).val = q := of_decide_eq_true ok
  exact eq ▸ (CertMemOpt.replay phase p q).property

theorem certMemOptProg_empty (p : Prog) : certMemOptProg p [] = p := rfl

theorem certMemOptWithPlan_empty (p : Prog) : certMemOptWithPlan p [] = (p,[]) := rfl

theorem certMemOptWithPlan_result (p : Prog) (plan : CertLivePlan) :
    (certMemOptWithPlan p plan).1 = certMemOptProg p plan := rfl

theorem certMemOptProg_invalid (bad : CertTransport.normalize p plan = none) :
    certMemOptProg p plan = p := by
  cases plan with
  | nil => rfl
  | cons => rw [certMemOptProg,CertMemOpt.run,bad]; rfl

/-- Replay discharges every proposed cut independently of the external proof.
Thus even an arbitrary plan cannot create a new behavior. -/
theorem certMemOptProg_refines : WfProgRefines p (certMemOptProg p plan) :=
  (CertMemOpt.run p plan).1.property

theorem certMemOptProg_verify (ok : verifyProg p = .ok ()) :
    verifyProg (certMemOptProg p plan) = .ok () :=
  certMemOptProg_refines.verify ok

theorem certMemOptProg_refines_solo (_ok : verifyProg p = .ok ())
    (_bundle : ClosedDeadArmBundle p plan) : WfProgRefines p (certMemOptProg p plan) :=
  certMemOptProg_refines

theorem certMemOptProg_refines_conc (_ok : verifyProg p = .ok ())
    (_bundle : ConcDeadArmBundle p plan) : WfProgRefines p (certMemOptProg p plan) :=
  certMemOptProg_refines

theorem certMemOptProg_behaviors {ts us : ProgTypes} {s t : ConcState}
    {args code start caps f log i w0 w mm ext limit}
    (bundle : ClosedDeadArmBundle p plan ∨ ConcDeadArmBundle p plan)
    (col : collectProgTypes p = some ts)
    (col' : collectProgTypes (certMemOptProg p plan) = some us)
    (init : initConcState p args code start caps = some s)
    (init' : initConcState (certMemOptProg p plan) args code start caps = some t)
    (addr : CodeAddrsOk p s.heap.raw.codeAddrs) (main : p.lookupFunc? p.main = some f)
    (entry : InitEntryOk p f args s.heap.raw log i w0 w) :
    Execution.Refines ⟨p,ts,mm,ext,limit⟩ ⟨certMemOptProg p plan,us,mm,ext,limit⟩ s t := by
  have ok := bundle.elim ClosedDeadArmBundle.verifyProg ConcDeadArmBundle.verifyProg
  have closed : p.hasExtern = false := bundle.elim (fun h => h.2.1) And.left
  refine certMemOptProg_refines.behaviors ok col col' init init' addr main entry ?_
  rw [closed]
  exact ExternOracleWf.closed _ _

namespace CertMemOptTests
open Verify

def byteTy : E := Verify.byte
def ro : C := .poolCap .static .imm (.ro true)
def load (d : VReg) := Instr.mem (.load 0 1 0 [] none [d] none)
def ret (r : VReg) := Expr.ret [r] [0] {}
def test (d : VReg) := NarrowCond.brLt 2 3 d
def success := Expr.step (load 7) (ret 7)
def inner := Expr.branch (test 6) [success,ret 4]
def outer := Expr.branch (test 5) [inner,ret 4]

def fn : Func := {
  id := 0, quant := {forallPos := [0,1]}
  paramVals := [(0,.ptr byteTy (.pool .static) (.var 0) (.var 1)),(1,.isOne 1 (.var 0) (.var 1)),
    (2,.bits (.int .u64)),(3,.len 1 (.var 0) (.var 1))]
  paramCaps := [(0,ro)],retCaps := [ro],retVals := [.bits (.int .u8)]
  numCaps := 2,numVals := 8,numPacks := 0,body := .step (load 4) outer }

def single (f : Func) : Prog :=
  {funcs := [f],main := 0,schema := [],packs := [],sigs := [],externs := [],statics := []}

def source := Examples.singleton fn [Examples.roTable]
def sites : CertLivePlan := [(0,[0,0],0)]
def expected := Examples.singleton {fn with
  numVals := 6,
  body := .step (load 4) (.branch (test 5) [ret 4,ret 4])} [Examples.roTable]

def verified (p : Prog) : Bool := (verifyProg p).toOption.isSome

#guard verified source && verified expected
#guard decide (certMemOptWithPlan source sites = (expected,[]))
#guard decide (certMemOptProg source [] = source)
#guard decide (certMemOptProg source [(0,[0,0],1)] = source)
#guard decide (certMemOptProg source [(0,[0,0,9],0)] = source)

def halt : Func := {
  id := 0,paramVals := [],paramCaps := [],retVals := [],retCaps := [],
  numVals := 0,numCaps := 1,numPacks := 0,body := .ret [] [] {}}
def spin := {halt with
  numCaps := 2,
  body := .loop [] [0] {} [] [(1,.stackTop 0 0)] {} (.contLoop [] [1] {})}

#guard verified (single halt) && verified (single spin)
#guard !CertMemOpt.check .memory (single halt) (single spin)
#guard !CertMemOpt.check .constants (single halt) (single spin)

-- With no dominating comparison the guard stays, but the live load
-- still disappears. If the other arm is also a load, leave it alone.
def eitherLoad := single {fn with
  numVals := 8
  body := .step (load 4) (.branch (test 5)
    [.step (load 6) (ret 6),.step (load 7) (ret 7)])}

def oneLoad := single {fn with
  numVals := 7
  body := .step (load 4) (.branch (test 5) [ret 4,.step (load 6) (ret 6)])}

#guard verified eitherLoad && verified oneLoad
#guard decide (certMemOptWithPlan eitherLoad [(0,[0],0)] = (oneLoad,[(0,[0],0)]))

def constFn (e : Expr) := single {halt with
  retVals := [.bits (.int .u64)],numVals := 2
  body := .step (.pure (.const .u64 3) [] 0) e}

def arithmetic := constFn (.branch (.brSwitch 0 1)
  [.ret [0] [] {},.step (.pure (.alu .mul) [0,0] 1) (.ret [1] [] {})])
def folded := constFn (.step (.pure (.const .u64 9) [] 1) (.ret [1] [] {}))

#guard verified arithmetic && verified folded
#guard decide (certMemOptWithPlan arithmetic [(0,[0],1)] = (folded,[]))
#guard decide (certMemOptProg arithmetic [(0,[0],0)] = arithmetic)

/-! This certificate quantifies over all inputs, including inputs for which
the first load or comparison fails. Only reaching the second comparison
requires an inequality, and the intervening witness write preserves it. -/
section
open RawMachine

def site : DeadArmEntry := ⟨0,[0,0],test 6,0⟩

def Bound (s : RawState) : Prop :=
  ∃ x y, RawMachine.word s 2 = some x ∧ RawMachine.word s 3 = some y ∧ x.toNat < y.toNat

def AtInner (s : RawState) : Prop :=
  s.status = .running → ∀ arms, s.expr = .branch (test 6) arms → Bound s

variable {m : Machine} {s : RawState} {cs : Fuel}

private theorem straightTail {e} (tail : Straight m e)
    (pc : s.expr = e) (empty : s.callStack = []) : WP m cs s AtInner := by
  intro run arms eq
  exact False.elim (tail s pc empty cs run _ arms eq)

private theorem next (c : RawChoice)
    (go : ∀ y, RawMachine.transition m.prog m.types m.mmio m.ext m.limit c s = some y →
      WP m cs y AtInner) : WP m (c::cs) s AtInner := by
  unfold WP Machine.run
  rw [runRaw]
  cases st : s.status <;> try (intro h; exact False.elim (by rw [st] at h; contradiction))
  rw [stepRaw,st]
  cases tr : RawMachine.transition m.prog m.types m.mmio m.ext m.limit c s with
  | none => intro h; contradiction
  | some y => exact go y tr

private theorem tested {ft c} (ok : Bound s) :
    ∃ y, RawMachine.narrow m.prog ft c s (test 6) = some (0,y) ∧ y.callStack = s.callStack := by
  obtain ⟨x,y,hx,hy,lt⟩ := ok
  refine ⟨put s 6 (.word x),?_,rfl⟩
  rw [test,RawMachine.narrow,hx]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [hy]
  dsimp only [Option.bind_some,RawMachine.binary]
  rw [ite_eq_left (decide_eq_true lt)]

private theorem innerSafe (pc : s.expr = inner) (empty : s.callStack = [])
    (bound : Bound s) : WP m cs s AtInner := by
  cases cs with
  | nil => exact fun _ _ _ => bound
  | cons c cs =>
    apply next
    intro y tr
    rw [RawMachine.transition,pc,inner] at tr
    obtain ⟨ft,_,tr⟩ := option_bind_some tr
    obtain ⟨u,narr,frame⟩ := tested (m := m) (ft := ft) (c := c) bound
    dsimp only at tr
    rw [narr] at tr
    cases tr
    exact straightTail (e := success) (.step KeepsStack.load .ret) rfl (frame.trans empty)

private theorem outerSafe (pc : s.expr = outer) (empty : s.callStack = []) :
    WP m cs s AtInner := by
  cases cs with
  | nil => intro _ _ eq; change s.expr = _ at eq; rw [pc,outer,test,test] at eq; cases eq
  | cons c cs =>
    apply next
    intro y tr
    rw [RawMachine.transition,pc,outer] at tr
    obtain ⟨_,_,tr⟩ := option_bind_some tr
    obtain ⟨⟨i,u⟩,narr,tr⟩ := option_bind_some tr
    rw [test,RawMachine.narrow] at narr
    obtain ⟨x,hx,narr⟩ := option_bind_some narr
    obtain ⟨v,hv,narr⟩ := option_bind_some narr
    unfold RawMachine.binary at narr
    split at narr
    · rename_i lt
      cases narr; cases tr
      refine innerSafe rfl empty ⟨x,v,?_,?_,of_decide_eq_true lt⟩
      · change RawMachine.word (put s 5 (.word x)) 2 = _
        unfold RawMachine.word put
        rw [SortedMap.find?_insert_ne _ _ (by decide : 2 ≠ 5)]
        exact hx
      · change RawMachine.word (put s 5 (.word x)) 3 = _
        unfold RawMachine.word put
        rw [SortedMap.find?_insert_ne _ _ (by decide : 3 ≠ 5)]
        exact hv
    · cases narr; cases tr
      exact straightTail (e := ret 4) .ret rfl empty

private theorem safe (pc : s.expr = fn.body) (empty : s.callStack = []) :
    WP m cs s AtInner := by
  cases cs with
  | nil => intro _ _ eq; change s.expr = _ at eq; rw [pc] at eq; contradiction
  | cons c cs =>
    apply next
    intro y tr
    rw [RawMachine.transition,pc,show fn.body = .step (load 4) outer from rfl,load] at tr
    obtain ⟨ft,_,tr⟩ := option_bind_some tr
    obtain ⟨u,ev,tr⟩ := option_bind_some tr
    cases tr
    have same := KeepsStack.load (m := m) (t := ft) (s := s) (c := c)
      (r := 0) (one := 1) (cap := 0) (pools := []) (feat := none) (ds := [4]) (pk := none) (y := u) ev
    exact outerSafe rfl (same.trans empty)

theorem live (prog : m.prog = source) : LiveAt m (EntryCaps m) site := by
  rintro _ ⟨s,cs,⟨args,code,addr,caps,h⟩,rfl⟩ run _ _ arms pc ft _ c
  rw [run_empty] at run pc ⊢
  cases init : initRawState m.prog args code addr <;> rw [init] at h <;> cases h
  rw [prog] at init
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨f,get,init⟩ := option_bind_some init
  change some fn = some f at get
  cases get
  obtain ⟨_,_,init⟩ := option_bind_some init
  obtain ⟨_,_,init⟩ := option_bind_some init
  cases init
  have bound := safe (m := m) (cs := cs) (s := _) rfl rfl run arms pc
  obtain ⟨y,hit,_⟩ := tested (m := m) (ft := ft) (c := c) bound
  exact ⟨y,hit⟩

def args : List RawVal := [.ptr 0 0,.zeroSlot,.word 0,.word 1]
def first : RawState :=
  {heap := Examples.roHeap,funcId := 0,expr := fn.body,nextAddr := 4100,
   regs := (bindVals .empty [0,1,2,3] args).getD .empty}

theorem init : initRawState source args = some first := rfl
theorem checked : verifyProg source = .ok () := rfl

theorem bundle : ClosedDeadArmBundle source sites := by
  obtain ⟨types,built⟩ := (collectRawProgTypes_iff source).mp (verifyProg_collectProgTypes checked)
  refine ⟨⟨rfl,rfl⟩,rfl,types,[site],rfl,?_⟩
  intro mm limit
  let m : Machine := ⟨source,types,mm,noRawExtern,limit⟩
  refine ⟨⟨_,EntryCaps.of_initRawState (m := m) init⟩,checked,built,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨.lt,fn,[success,ret 4],success,rfl,rfl,rfl⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact live rfl

end
end CertMemOptTests
end LambekSpec.Passes
