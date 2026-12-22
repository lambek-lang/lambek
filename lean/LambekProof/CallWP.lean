import LambekProof.RawWP

namespace LambekProof
open LambekSpec RawMachine

def PrefixSafe (m : Machine) (Safe : Assertion) (fuel : Nat) (state : RawState) : Prop :=
  ∀ choices : Fuel, choices.length ≤ fuel → WP m choices state Safe

variable {m : Machine} {Safe Post : Assertion} {fuel left : Nat} {state caller : RawState}
  {outs : List VReg} {next : Expr} {types : RawFuncTypes}

namespace PrefixSafe

theorem mono (proof : PrefixSafe m Safe fuel state) (le : left ≤ fuel) :
    PrefixSafe m Safe left state := fun choices len => proof choices (Nat.le_trans len le)

theorem zero (now : Safe state) : PrefixSafe m Safe 0 state := by
  intro choices len
  cases choices with
  | nil => exact WP.nil now
  | cons => exact False.elim (Nat.not_succ_le_zero _ len)

theorem of_status_ne_running (stopped : state.status ≠ .running) (now : Safe state) :
    PrefixSafe m Safe fuel state := by
  intro choices _
  cases choices with
  | nil => exact WP.nil now
  | cons =>
    unfold WP Machine.run
    rw [runRaw]
    cases status : state.status <;> first | exact now | exact False.elim (stopped status)

theorem guarded (stopped : state.status ≠ .running) :
    PrefixSafe m (fun current => current.status = .running → Safe current) fuel state :=
  of_status_ne_running stopped (fun running => False.elim (stopped running))

theorem succ (now : Safe state)
    (more : ∀ choice, ∀ tail : Fuel, tail.length ≤ fuel → WP m (choice :: tail) state Safe) :
    PrefixSafe m Safe (fuel + 1) state := by
  intro choices len
  cases choices with
  | nil => exact WP.nil now
  | cons choice tail => exact more choice tail (Nat.le_of_succ_le_succ len)

theorem step (now : Safe state) (running : state.status = .running)
    (more : ∀ choice, ∃ after,
      transition m.prog m.types m.mmio m.ext m.limit choice state = some after ∧
      PrefixSafe m Safe fuel after) : PrefixSafe m Safe (fuel + 1) state := by
  refine succ now ?_
  intro choice tail len
  obtain ⟨after,go,rest⟩ := more choice
  exact WP.step running go (rest tail len)

/-- At the header, a back edge may reuse the invariant at any smaller
budget, independently of the choices made in this iteration. -/
theorem loop (inv : Assertion) (now : ∀ current, inv current → Safe current)
    (body : ∀ budget, budget < fuel →
      (∀ current, inv current → PrefixSafe m Safe budget current) →
      ∀ current, inv current → PrefixSafe m Safe (budget + 1) current)
    (init : inv state) : PrefixSafe m Safe fuel state := by
  suffices ∀ bound, bound ≤ fuel → ∀ current, inv current → PrefixSafe m Safe bound current from
    this fuel (Nat.le_refl _) state init
  intro bound
  induction bound with
  | zero => exact fun _ current holds => zero (now current holds)
  | succ budget ih => exact fun le => body budget le (ih (Nat.le_of_succ_le le))

end PrefixSafe

namespace Preserves
variable {region smaller : Loc → Prop} {before after : RawHeap}

theorem restrict (frame : Preserves region before after)
    (subset : ∀ loc, smaller loc → region loc) : Preserves smaller before after := by
  refine ⟨frame.1,fun loc block get protectedBlock => frame.2 loc block get ?_⟩
  exact protectedBlock.imp_left (subset loc)

theorem block (frame : Preserves region before after) (keep : region loc)
    (get : before.getBlock loc = some saved) : after.getBlock loc = some saved :=
  frame.2 loc saved get (.inl keep)

theorem readBytes (frame : Preserves region before after) (keep : region loc)
    (read : before.readBytes loc offset size = some bytes) :
    after.readBytes loc offset size = some bytes := by
  unfold RawHeap.readBytes at read ⊢
  cases get : before.getBlock loc with
  | none => rw [get] at read; contradiction
  | some saved => rw [frame.block keep get,← get]; exact read

end Preserves

def savedFrame (caller : RawState) (outs : List VReg) (next : Expr) : RawFrame :=
  ⟨caller.funcId,caller.regs,caller.joins,caller.joinLoops,caller.loopTarget,caller.hwStack,outs,next⟩

/-- The restored control and Cartesian ports are fixed by the call site.
Heap and effects flow forward from the callee and are constrained by Post. -/
structure Resumed (caller : RawState) (outs : List VReg) (next : Expr) (after : RawState) : Prop where
  running : after.status = .running
  funcId : after.funcId = caller.funcId
  expr : after.expr = next
  regs : ∃ vals, bindVals caller.regs outs vals = some after.regs
  joins : after.joins = caller.joins
  joinLoops : after.joinLoops = caller.joinLoops
  loopTarget : after.loopTarget = caller.loopTarget
  hwStack : after.hwStack = caller.hwStack
  callStack : after.callStack = caller.callStack
  stackUsed : after.stackUsed = caller.stackUsed

theorem bindVals_frame {before after : RegEnv} {vals : List RawVal} {reg : VReg}
    (bound : bindVals before outs vals = some after) (keep : reg ∉ outs) :
    after.find? reg = before.find? reg := by
  induction outs generalizing before vals with
  | nil => cases vals <;> cases bound; rfl
  | cons dst rest ih =>
    cases vals with
    | nil => contradiction
    | cons val tail =>
      have ne : reg ≠ dst := fun eq => keep (List.mem_cons.mpr (.inl eq))
      exact (ih (before := before.insert dst val) (vals := tail) bound
        (fun mem => keep (.tail _ mem))).trans (SortedMap.find?_insert_ne _ _ ne)

theorem Resumed.reg {after : RawState} {reg : VReg} (back : Resumed caller outs next after)
    (keep : reg ∉ outs) : after.regs.find? reg = caller.regs.find? reg := by
  obtain ⟨_,bound⟩ := back.regs
  exact bindVals_frame bound keep

/-- Stop at the first return to caller depth. In particular exhausted fuel
cannot hide a return at the very last step. No return or progress bound is
required: a callee may run for the whole budget, or trap. -/
inductive CallContract (m : Machine) (Safe : Assertion) (caller : RawState)
    (outs : List VReg) (next : Expr) (Post : Assertion) : Nat → RawState → Prop where
  | exhausted {current} (now : Safe current)
      (inside : caller.callStack.length < current.callStack.length) :
      CallContract m Safe caller outs next Post 0 current
  | stopped {budget current} (now : Safe current) (done : current.status ≠ .running) :
      CallContract m Safe caller outs next Post budget current
  | returned {budget current} (back : Resumed caller outs next current) (post : Post current) :
      CallContract m Safe caller outs next Post budget current
  | step {budget current} (now : Safe current) (running : current.status = .running)
      (inside : caller.callStack.length < current.callStack.length)
      (after : RawChoice → RawState)
      (go : ∀ choice, transition m.prog m.types m.mmio m.ext m.limit choice current =
        some (after choice))
      (tail : ∀ choice, CallContract m Safe caller outs next Post budget (after choice)) :
      CallContract m Safe caller outs next Post (budget + 1) current

theorem CallContract.mono (proof : CallContract m Safe caller outs next Post fuel state)
    (le : left ≤ fuel) : CallContract m Safe caller outs next Post left state := by
  induction proof generalizing left with
  | exhausted now inside => rw [Nat.eq_zero_of_le_zero le]; exact .exhausted now inside
  | stopped now done => exact .stopped now done
  | returned back post => exact .returned back post
  | step now running inside after go _ ih =>
    cases left with
    | zero => exact .exhausted now inside
    | succ => exact .step now running inside after go fun choice => ih choice (Nat.le_of_succ_le_succ le)

/-- Compose a helper's contract with the rest of the enclosing function.
Only the inner return discharges the inner frame; the outer cut stays live. -/
theorem CallContract.bind {outer : RawState} {dests : List VReg} {resumeAt : Expr} {final : Assertion}
    (proof : CallContract m Safe caller outs next Post fuel state)
    (nested : outer.callStack.length < caller.callStack.length)
    (cont : ∀ budget, budget ≤ fuel → ∀ after, Resumed caller outs next after → Post after →
      CallContract m Safe outer dests resumeAt final budget after) :
    CallContract m Safe outer dests resumeAt final fuel state := by
  induction proof with
  | exhausted now inside => exact .exhausted now (Nat.lt_trans nested inside)
  | stopped now done => exact .stopped now done
  | returned back post => exact cont _ (Nat.le_refl _) _ back post
  | step now running inside after go _ ih =>
    exact .step now running (Nat.lt_trans nested inside) after go fun choice =>
      ih choice fun budget le => cont budget (Nat.le_succ_of_le le)

theorem CallContract.continueWith (proof : CallContract m Safe caller outs next Post fuel state)
    (cont : ∀ budget, budget ≤ fuel → ∀ after, Resumed caller outs next after → Post after →
      PrefixSafe m Safe budget after) : PrefixSafe m Safe fuel state := by
  induction proof with
  | exhausted now _ => exact .zero now
  | stopped now done => exact .of_status_ne_running done now
  | returned back post => exact cont _ (Nat.le_refl _) _ back post
  | step now running _ after go _ ih =>
    exact .step now running fun choice => ⟨after choice,go choice,
      ih choice fun budget le => cont budget (Nat.le_succ_of_le le)⟩

theorem call_stackTrap (overflow : caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth > m.limit) :
    RawMachine.call m.prog m.ext m.limit caller target args outs next =
      some {caller with status := .trapped} := by
  unfold RawMachine.call
  rw [ite_eq_left overflow]; rfl

def directEntry (width : WordWidth) (caller : RawState) (outs : List VReg) (next : Expr)
    (fn : Func) (regs : RegEnv) : RawState :=
  {caller with
    funcId := fn.id, expr := fn.body, regs, joins := .empty, joinLoops := .empty,
    loopTarget := none, hwStack := [], callStack := savedFrame caller outs next :: caller.callStack,
    stackUsed := caller.stackUsed + rawCallFrameOverhead width}

theorem call_direct {fn : Func} {regs : RegEnv}
    (fits : caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth ≤ m.limit)
    (argsOk : values caller args = some vals) (lookup : m.prog.lookupFunc? fn.id = some fn)
    (params : bindVals .empty (fn.paramVals.map Prod.fst) vals = some regs) :
    RawMachine.call m.prog m.ext m.limit caller (.direct fn.id) args outs next =
      some (directEntry m.prog.wordWidth caller outs next fn regs) := by
  unfold RawMachine.call
  rw [ite_eq_right (Nat.not_lt_of_ge fits)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [argsOk,Option.bind_some,enter]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [lookup,Option.bind_some,params]
  rfl

def restored (caller last : RawState) (next : Expr) (regs : RegEnv) : RawState :=
  {last with
    funcId := caller.funcId, expr := next, regs, joins := caller.joins,
    joinLoops := caller.joinLoops, loopTarget := caller.loopTarget, hwStack := caller.hwStack,
    callStack := caller.callStack, stackUsed := caller.stackUsed}

theorem CallContract.ret {regs : RegEnv}
    (now : Safe state) (running : state.status = .running)
    (typed : m.types.get state.funcId = some types) (atRet : state.expr = .ret args caps wit)
    (argsOk : values state args = some vals) (empty : state.hwStack = [])
    (frames : state.callStack = savedFrame caller outs next :: caller.callStack)
    (used : state.stackUsed = caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth)
    (bound : bindVals caller.regs outs vals = some regs)
    (post : Post (restored caller state next regs)) :
    CallContract m Safe caller outs next Post (fuel + 1) state := by
  refine .step now running ?_ (fun _ => restored caller state next regs) ?_ ?_
  · rw [frames]; exact Nat.lt_succ_self _
  · intro choice
    rw [transition,typed,atRet]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [argsOk,Option.bind_some,resume,empty,frames]
    dsimp only [savedFrame,Option.bind_eq_bind,Option.bind_some]
    rw [bound,used,Nat.add_sub_cancel]
    rfl
  · exact fun _ => .returned ⟨running,rfl,rfl,⟨vals,bound⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩ post

theorem PrefixSafe.call (now : Safe caller) (running : caller.status = .running)
    (typed : m.types.get caller.funcId = some types)
    (atCall : caller.expr = .call target args caps outs outCaps subst quant next)
    (trap : caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth > m.limit →
      Safe {caller with status := .trapped})
    (callee : caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth ≤ m.limit →
      ∃ entry, RawMachine.call m.prog m.ext m.limit caller target args outs next = some entry ∧
        CallContract m Safe caller outs next Post fuel entry)
    (cont : ∀ budget, budget < fuel + 1 → ∀ after, Resumed caller outs next after → Post after →
      PrefixSafe m Safe budget after) : PrefixSafe m Safe (fuel + 1) caller := by
  refine step now running ?_
  intro choice
  rw [transition,typed,atCall]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  by_cases overflow : caller.stackUsed + rawCallFrameOverhead m.prog.wordWidth > m.limit
  · exact ⟨_,call_stackTrap overflow,of_status_ne_running (by intro eq; cases eq) (trap overflow)⟩
  · obtain ⟨entry,go,contract⟩ := callee (Nat.le_of_not_gt overflow)
    exact ⟨entry,go,contract.continueWith fun budget le => cont budget (Nat.lt_succ_of_le le)⟩

namespace CallExample

def finish : Expr := .ret [1] [] {}

def identityFn : Func :=
  {id := 1, paramVals := [(0,.bits (.int .u32))], paramCaps := [],
   retVals := [.bits (.int .u32)], retCaps := [], body := .ret [0] [] {},
   numVals := 1, numCaps := 1, numPacks := 0}

def mainFn : Func :=
  {identityFn with id := 0, body := .call (.direct 1) [0] [] [1] [] {} {} finish, numVals := 2}

def slots : RawFuncTypes := ⟨#[.bits (.int .u32)],#[.stackTop 0 0]⟩
def mainSlots : RawFuncTypes := {slots with vs := slots.vs.push (.bits (.int .u32))}

def machine (width : WordWidth) (limit : Nat) : Machine :=
  ⟨{schema := [], packs := [], sigs := [], statics := [], externs := [],
    funcs := [mainFn,identityFn], main := 0, wordWidth := width},
   (Verify.Table.nil.put 0 mainSlots).put 1 slots,fun _ _ _ => 0,fun _ _ _ => none,limit⟩

def input : RegEnv := SortedMap.empty.insert 0 (.word 7)
def start : RawState := {heap := {}, funcId := 0, expr := mainFn.body, regs := input, nextAddr := 4096}

def safe (current : RawState) : Prop :=
  current.regs.find? 0 = some (.word 7) ∧ current.status ≠ .stuck ∧
    ∀ result, current.status = .halted result → result = [.word 7]

theorem runningSafe (run : state.status = .running) (arg : state.regs.find? 0 = some (.word 7)) :
    safe state := by
  refine ⟨arg,?_,?_⟩ <;> rw [run] <;> nofun

theorem identityContract (width : WordWidth) (limit budget : Nat) :
    CallContract (machine width limit) safe start [1] finish
      (fun after => values after [1] = some [.word 7]) budget
      (directEntry width start [1] finish identityFn input) := by
  cases budget with
  | zero => exact .exhausted (runningSafe rfl rfl) (Nat.lt_succ_self _)
  | succ =>
    exact .ret (types := slots) (args := [0]) (caps := []) (wit := {}) (vals := [.word 7])
      (regs := input.insert 1 (.word 7)) (runningSafe rfl rfl) rfl
      (show (machine width limit).types.get 1 = some slots from rfl) rfl rfl rfl rfl rfl rfl rfl

/-- One choice can exhaust fuel inside the identity function. At two
choices we have resumed; at three we halt with its result, unless trapped. -/
theorem twoFunctions (width : WordWidth) (limit budget : Nat) :
    PrefixSafe (machine width limit) safe budget start := by
  cases budget with
  | zero => exact .zero (runningSafe rfl rfl)
  | succ budget =>
    refine PrefixSafe.call (types := mainSlots) (target := .direct 1) (args := [0])
      (caps := []) (outs := [1]) (outCaps := []) (subst := {}) (quant := {}) (next := finish)
      (Post := fun after => values after [1] = some [.word 7]) (runningSafe rfl rfl) rfl rfl rfl ?_ ?_ ?_
    · exact fun _ => ⟨rfl,by nofun,by nofun⟩
    · intro fits
      exact ⟨_,call_direct (fn := identityFn) (vals := [.word 7]) (regs := input) fits rfl rfl rfl,
        identityContract width limit budget⟩
    · intro remaining _ after back result
      have arg : after.regs.find? 0 = some (.word 7) :=
        back.reg (reg := 0) (fun mem => nomatch List.mem_singleton.mp mem)
      cases remaining with
      | zero => exact .zero (runningSafe back.running arg)
      | succ =>
        refine .succ (runningSafe back.running arg) ?_
        intro choice tail _
        exact WP.halt (t := mainSlots) (caps := []) (wit := {}) back.running
          (by rw [back.funcId]; rfl) back.expr result back.hwStack back.callStack
          ⟨arg,by nofun,fun _ eq => RawStatus.halted.inj eq.symm⟩

end CallExample
end LambekProof
