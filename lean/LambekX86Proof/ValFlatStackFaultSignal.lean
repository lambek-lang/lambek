import LambekX86Proof.Base

/-! Synchronous stack faults in a one-thread process. A blocked or ignored
SIGSEGV is reset and unblocked by forceInfo, including for process 1. -/
namespace LambekX86Proof.Flat.StackFault
open X86 X86.User X86.User.Linux

variable {ω : Type} {W : World interface ω} {f : Footprint} {goal : TraceSpec interface}
  {Q : UserRegs → View interface State → Prop} {u : UserRegs}
  {v : View interface State} {i : Nat} {S : Scope}

private theorem deliverOne {g : SigInfo} {trap : Overlay}
    (alive : v.kernel.groupExit = none) (going : v.kernel.stopped = false)
    (unseen : v.kernel.exitObservable = false) (root : v.kernel.isRoot = true)
    (alone : v.kernel.alone = true)
    (kill : v.kernel.disposition g.signo = .kill)
    (doomed : v.kernel.Doomed i g) (dies : goal.post v.trace (.killed g.signo)) :
    KernelProgWp f S.linux W goal i Q (deliver i trap fun _ => u) []
      (holding v [g]) := by
  generalize e : holding v [g] = w
  have task : w.kernel.task i = v.kernel.task i := e ▸ rfl
  have live : w.kernel.groupExit = none := e ▸ alive
  have runs : w.kernel.stopped = false := e ▸ going
  have held : w.kernel.pending = [g] := e ▸ rfl
  have kills : w.kernel.effectiveDisposition g.signo = .kill := e ▸ doomed.kills
  have all : w.kernel.deliverable i true = v.kernel.unblocked i := by
    simp [State.deliverable, State.unblocked, ThreadGroup.dying, live, task]
  have next : w.kernel.nextSignal i (v.kernel.unblocked i) = some g := by
    simp [State.nextSignal, task, held, doomed.unblocked, isFor, doomed.own]
  have handled {set} : (dequeueSignal i set w.kernel).disposition g.signo = .kill := e ▸ kill
  have taken : dequeueForDelivery i true w.kernel =
      dequeueSignal i (v.kernel.unblocked i) w.kernel := by
    simp [dequeueForDelivery, runs, all, next, kills, Option.filter, doomed.untimed, spendHandler,
      handled]
  refine get_wp rfl fun _ _ => ?_
  simp only [KernelProg.bind, State.deliveryFuel, Nat.add_right_comm _ 2, deliverLoop, void, bind,
    unlessGroupExit, KernelProg.bind_assoc]
  refine get_wp rfl ?_
  simp only [live, pure, KernelProg.bind]
  refine change_wp taken ⟨rfl, switchTo_kept rfl rfl rfl⟩ ?_
  simp only [runs, all, next, checkTimer, lookUpAction, doomed.untimed, Option.isSome,
    Bool.and_false, Bool.false_eq_true, ite_false, ite_true, pure, KernelProg.bind, kills]
  subst w
  exact unseenEnd_wp alive unseen root alone rfl dies

private theorem queued {g : SigInfo} {trap : Overlay}
    (alive : v.kernel.groupExit = none) (going : v.kernel.stopped = false)
    (unseen : v.kernel.exitObservable = false) (root : v.kernel.isRoot = true)
    (alone : v.kernel.alone = true) (empty : v.kernel.pending = [])
    (kill : v.kernel.disposition g.signo = .kill)
    (init : v.kernel.unkillable = false) (own : v.kernel.tasks = [v.kernel.task i])
    (target : g.target = (v.kernel.task i).tid) (direct : g.processDirected = false)
    (time : timerOf g = none) (number : g.signo = SIGSEGV)
    (free : sigismember (v.kernel.unblocked i) g.signo = true)
    (dies : goal.post v.trace (.killed SIGSEGV)) :
    KernelProgWp f S.linux W goal i Q (deliver i trap fun _ => u) []
      {v with kernel := queueSignal g v.kernel} := by
  have kills : v.kernel.effectiveDisposition g.signo = .kill := by
    simp [State.effectiveDisposition, init, kill]
  have valid : validSigno g.signo = true := number ▸ (by decide : validSigno SIGSEGV = true)
  have keep : v.kernel.keepsSignal g = true := by
    simp [State.keepsSignal, valid, own, target, kills, empty]
  rw [show queueSignal g v.kernel = {v.kernel with pending := [g]} by
    simp [queueSignal, empty, keep]]
  exact deliverOne alive going unseen root alone kill
    ⟨⟨target,direct⟩,time,free,kills⟩ (number ▸ dies)

private theorem forced {trap : Overlay} {code : Bits 32} {detail : Bits 256}
    (plain : v.kernel.Plain i) (empty : v.kernel.pending = [])
    (time : (code == SI_TIMER) = false) (dies : goal.post v.trace (.killed SIGSEGV)) :
    KernelProgWp f S.linux W goal i Q (deliver i trap fun _ => u) []
      {v with kernel := forceSignal i SIGSEGV code detail v.kernel} := by
  let t := v.kernel.task i
  let g : SigInfo := ⟨t.tid,false,SIGSEGV,some code,detail,none⟩
  have timer : timerOf g = none := by simp [timerOf,g,time]
  have tid : (t.thread == i) = true := by
    unfold t State.task
    cases h : v.kernel.tasks.find? (·.thread == i) with
    | none => exact beq_self_eq_true i
    | some a => exact List.find?_some (p := fun x : KernelTask => x.thread == i) h
  let bare := {v.kernel with unkillable := false}
  let y := updateTask i (·.setBlocked (t.blocked &&& ~~~sigset [SIGSEGV]))
    (setHandler SIGSEGV SIG_DFL bare)
  let t' := t.setBlocked (t.blocked &&& ~~~sigset [SIGSEGV])
  have tasks : y.tasks = [t'] := by
    change (v.kernel.tasks.map _) = _
    rw [plain.own]
    simp only [List.map_cons,List.map_nil,show (v.kernel.task i).thread == i from tid,↓reduceIte]
    rfl
  have task : y.task i = t' := by
    rw [State.task, tasks]
    simp [show (t'.thread == i) = true from tid]
  have notHandle := plain.noHandlers SIGSEGV
  simp only [forceSignal, forceInfo, beq_eq_false_iff_ne.mpr notHandle, Bool.false_eq_true, ite_false]
  split
  · have invisible := plain.unseen
    rw [State.exitObservable,plain.own] at invisible
    have unseen : y.exitObservable = false := by
      rw [State.exitObservable,tasks]
      exact invisible
    have kill : y.disposition SIGSEGV = .kill := by
      unfold State.disposition
      rw [show y.actions = v.kernel.actions.set SIGSEGV
        {v.kernel.actions.get SIGSEGV with handler := SIG_DFL} from rfl, Table.get_set_self]
      rfl
    refine queued (v := {v with kernel := y}) (g := g) plain.alive plain.going unseen
      plain.root plain.stores.2 empty kill rfl (by change y.tasks = _; rw [tasks,task])
      (by change _ = (y.task i).tid; rw [task]; rfl) rfl timer rfl ?_ dies
    change sigismember (~~~(y.task i).blocked) SIGSEGV = true
    rw [task]
    simp [t',KernelTask.setBlocked,blockable,sigismember,Bits.bit,SIGSEGV,sigset,Bits.ofFlags,
      Bits.setBit,Bits.splice,Bits.zext]
    exact .inr (by decide)
  · rename_i h
    obtain ⟨free,nign⟩ := Bool.or_eq_false_iff.mp (Bool.not_eq_true _ |>.mp h)
    have kill : v.kernel.disposition SIGSEGV = .kill := by
      have stop : v.kernel.disposition SIGSEGV ≠ .stop := by
        simp only [State.disposition,show stopSignals.contains SIGSEGV = false from rfl]
        repeat' split
        all_goals first | contradiction | decide
      cases eq : v.kernel.disposition SIGSEGV with
      | ignore => rw [eq] at nign; contradiction
      | stop => exact (stop eq).elim
      | handle => exact (notHandle eq).elim
      | kill => rfl
    refine queued (v := {v with kernel := bare}) (g := g) plain.alive plain.going plain.unseen
      plain.root plain.stores.2 empty kill rfl plain.own rfl rfl timer rfl ?_ dies
    change sigismember (~~~t.blocked) SIGSEGV = true
    simpa [sigismember,Bits.bit] using free

theorem signalPageFault_wp {sp : U64} {mm : MmState}
    (plain : v.kernel.Plain i) (empty : v.kernel.pending = [])
    (regular : mm.pastEof .write (pageOf sp) = false)
    (dies : goal.post v.trace (.killed SIGSEGV)) :
    KernelProgWp f S.linux W goal i Q (signalPageFault i u sp .write mm) [] v := by
  refine fun _ _ _ _ => ?_
  simp only [regular,Bool.false_eq_true,ite_false]
  refine change_wp rfl ⟨rfl,fun _ => ?_⟩ (forced plain empty (by split <;> rfl) dies)
  apply switchTo_alone
  have queue (g : SigInfo) (x : State) : (queueSignal g x).alone = x.alone := by
    simp only [queueSignal]
    repeat' split
    all_goals rfl
  simp only [forceSignal,forceInfo,beq_eq_false_iff_ne.mpr (plain.noHandlers SIGSEGV),
    Bool.false_eq_true,ite_false]
  split <;> rw [queue] <;> exact plain.stores.2

end LambekX86Proof.Flat.StackFault
