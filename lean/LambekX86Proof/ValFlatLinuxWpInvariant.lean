-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from X86Demo.ProofInfra, with the Linux translation rule.
import LambekX86Proof.RuntimeWP

/-! The two translation steps of the user machine are different. An
answer respects MayReach. A paging delay may report any fault cause. -/
namespace LambekX86Proof.Flat
open X86 X86.User X86.User.Linux

section Requests
variable {I : Interface} {κ α β : Type} {h : UserConfig} {K : Kernel I κ} {z : κ}
  {f : Footprint} {x : InstrState}

def LinuxReqWp (h : UserConfig) (K : Kernel I κ) (z : κ) (f : Footprint) (x : InstrState) :
    (q : Req) → (q.Ans → InstrState → Prop) → Prop
  | .translate la acc, Q =>
    (∀ (s : UserMachine I κ) i a, s.kernel = z →
      UserAnswer h K s i x.saved (.translate la acc) a x.saved s.mem → Q a x) ∧
    ∀ c, Q (.pageFault c) {x with delayed := true}
  | q, Q => ReqWp h (K.space z) f x q Q

def LinuxWp (h : UserConfig) (K : Kernel I κ) (z : κ) (f : Footprint)
    (Q : α → InstrState → Prop) (E : Exception → InstrState → Prop) : Prog α → InstrState → Prop
  | .ret a, x => Q a x
  | .exit (.raise e), x => E e x
  | .exit _, _ => False
  | .ask q k, x => Req.Modelled (K.space z) x.saved q ∧
    LinuxReqWp h K z f x q fun a => LinuxWp h K z f Q E (k a)

theorem LinuxReqWp.ofReq {q Q} (w : ReqWp h (K.space z) f x q Q) :
    LinuxReqWp h K z f x q Q := by
  cases q <;> try exact w
  refine ⟨?_,w.2.1⟩
  rintro s i a rfl ans
  cases ans with
  | translate => exact w.1
  | unpromised may => exact w.2.2 _ may.1

theorem LinuxReqWp.answer {s : UserMachine I κ} {i seen r r' d q a m Q}
    (valid : f.Valid) (sees : Sees f s.mem (.processor i) seen)
    (none : ∀ j, (s.threads.get j).pinned = [])
    (wp : LinuxReqWp h K s.kernel f ⟨r,seen,d⟩ q Q)
    (ans : UserAnswer h K s i r q a r' m) :
    ∃ seen', Sees f m (.processor i) seen' ∧ Q a ⟨r',seen',d⟩ := by
  cases q <;> try exact ReqWp.answer valid sees none wp ans
  cases ans with
  | translate => exact ⟨_,sees,wp.1 s i _ rfl .translate⟩
  | unpromised may => exact ⟨_,sees,wp.1 s i _ rfl (.unpromised may)⟩

theorem LinuxReqWp.mono {q : Req} {P Q : q.Ans → InstrState → Prop}
    (w : LinuxReqWp h K z f x q P) (k : ∀ a y, P a y → Q a y) :
    LinuxReqWp h K z f x q Q := by
  cases q <;> unfold LinuxReqWp at w ⊢ <;> try exact ReqWp.mono w k
  exact ⟨fun s i a eq ans => k _ _ (w.1 s i a eq ans),fun c => k _ _ (w.2 c)⟩

theorem LinuxWp.ofWp {t : Prog α} {Q E} (w : Wp h (K.space z) f Q E t x) :
    LinuxWp h K z f Q E t x := by
  induction t generalizing x with
  | ret => exact w
  | exit e => cases e <;> exact w
  | ask _ _ ih => exact ⟨w.1,.ofReq (w.2.mono fun a _ => ih a)⟩

theorem LinuxWp.bind {t : Prog α} {g : α → Prog β} {Q E}
    (w : LinuxWp h K z f (fun a => LinuxWp h K z f Q E (g a)) E t x) :
    LinuxWp h K z f Q E (t.bind g) x := by
  induction t generalizing x with
  | ret => exact w
  | exit e => cases e <;> exact w
  | ask _ _ ih => exact ⟨w.1,w.2.mono fun a _ => ih a⟩

end Requests
end LambekX86Proof.Flat

/-! The plan invariant for LinuxWp. Only running threads use the new WP.
The kernel, world, memory and progress obligations are unchanged. -/
namespace LambekX86Proof.Flat
open X86 X86.User
variable {I : Interface} {κ σ ω : Type}
variable (isa : Isa) (h : UserConfig) (f : Footprint) (K : Kernel I κ) (W : World I ω)
  (goal : TraceSpec I) (i : Nat) (p : Spec I κ σ)

structure LinuxRefines : Prop where
  valid : f.Valid
  quiet : W.Passive
  answers : ∀ x, ∃ a, I.allows x a
  instruction : ∀ x r v j, p.Inv x r.user v → ThreadMode h (K.hasTiles v.kernel i) r.system →
    NothingPending r.hidden →
    LinuxWp h K v.kernel f (p.Done f K W goal i x v) (p.Raised f K W goal i x v)
      (isa (h.cfg.cpu j) r .instruction) ⟨r, v.mem, false⟩
  interrupt : ∀ x u v, p.Inv x u v →
    KernelProgWp f K W goal i (p.After x true) (K.enter i u .interrupt) [] v
  calm : ∀ x u v, p.Inv x u v → K.signalPending v.kernel i = false
  current : ∀ x u v, p.Inv x u v → v.Current K i

/-- A thread that follows a plan. -/
structure LinuxFollower (I : Interface) (κ σ ω : Type) where
  isa : Isa
  h : UserConfig
  f : Footprint
  K : Kernel I κ
  W : World I ω
  goal : TraceSpec I
  i : Nat
  p : Spec I κ σ
  follows : LinuxRefines isa h f K W goal i p

namespace LinuxFollower
variable (T : LinuxFollower I κ σ ω)

abbrev Step := Closed.Step T.isa T.h T.K T.W

/-- What is left of the step from `x` ends well. -/
def Owes (x : σ) (delayed : Bool) (v : View I κ) : Thread I κ → Prop
  | .absent => T.goal.mayWait
  | .ready u => T.p.After x delayed u v
  | .running saved delayed rest => v.Current T.K T.i ∧
    LinuxWp T.h T.K v.kernel T.f (T.p.Done T.f T.K T.W T.goal T.i x v)
      (T.p.Raised T.f T.K T.W T.goal T.i x v) rest ⟨saved, v.mem, delayed⟩
  | .inKernel pins rest =>
    (T.f.Writes pins.written ∧ pins.contested = []) ∧
      (v.Intact T.K pins.held ∧ v.Current T.K T.i) ∧
      KernelProgWp T.f T.K T.W T.goal T.i (T.p.After x delayed) rest pins.held v

structure Holds (x : σ) (delayed : Bool) (s : Closed I κ ω) (seen : Contents) : Prop where
  others : ∀ j, j ≠ T.i → s.threads.get j = .absent
  running : s.status = none
  mem : Sees T.f s.mem (.processor T.i) seen
  allowed : T.goal.allowed s.trace
  after : T.W.Reachable s.trace s.world
  owes : T.Owes x delayed ⟨s.kernel, seen, s.trace⟩ (s.threads.get T.i)

def Inv (x : σ) (delayed : Bool) (s : Closed I κ ω) : Prop := ∃ seen, T.Holds x delayed s seen

/-- The step from `x` is over. -/
def Past (x : σ) (s : Closed I κ ω) : Prop :=
  T.goal.Finished s ∨ ∃ y delayed, T.p.Next x y ∧ T.Inv y delayed s

end LinuxFollower

namespace LinuxFollower.Holds
variable {T : LinuxFollower I κ σ ω} {x : σ} {d : Bool} {s t : Closed I κ ω} {seen : Contents}
  (holds : T.Holds x d s seen)
include holds

theorem owing {thread} (e : s.threads.get T.i = thread) :
    T.Owes x d ⟨s.kernel, seen, s.trace⟩ thread :=
  e ▸ holds.owes

theorem uncontested (j) : (s.threads.get j).contested = [] := by
  by_cases own : j = T.i
  · subst own
    cases e : s.threads.get T.i <;> try rfl
    rw [Thread.contested, (holds.owing e).1.2]; rfl
  · exact holds.others j own ▸ rfl

theorem undisturbed (j) : s.disturbed j = none := s.undisturbed (holds.uncontested j)

theorem change {y d' thread k m seen' trace w} (mem : Sees T.f m (.processor T.i) seen')
    (allowed : T.goal.allowed trace) (after : T.W.Reachable trace w)
    (owes : T.Owes y d' ⟨k, seen', trace⟩ thread) :
    T.Inv y d' ⟨⟨s.threads.set T.i thread, k, m, s.status⟩, w, trace⟩ := by
  refine ⟨seen', fun j other => ?_, holds.running, mem, allowed, after, ?_⟩
  · rw [Threads.get_set', ite_eq_right other, holds.others j other]
  · rwa [Threads.get_set', ite_eq_left rfl]

theorem set {y d' thread k} (owes : T.Owes y d' ⟨k, seen, s.trace⟩ thread) :
    T.Inv y d' ⟨⟨s.threads.set T.i thread, k, s.mem, s.status⟩, s.world, s.trace⟩ :=
  holds.change holds.mem holds.allowed holds.after owes

theorem background {k} (step : T.Step s ⟨.background, k⟩ t) : T.Inv x d t := by
  have keep {m} (mem : Sees T.f m (.processor T.i) seen) : T.Inv x d { s with mem := m } :=
    ⟨seen, { holds with mem }⟩
  cases step with
  | ofWorld _ step => exact ⟨seen, { holds with after := holds.after.silent step }⟩
  | sync step heard =>
    exact absurd heard (T.follows.quiet.unheard holds.undisturbed step)
  | ofMachine step =>
    cases step with
    | user _ step => cases step
    | @contest i j _ other race =>
      by_cases own : j = T.i
      · cases holds.others i (own ▸ other) ▸ race
      · have drained := holds.mem.drained (.processor j) fun e => own (Agent.processor.inj e)
        simp [not_contests (holds.others j own) drained] at race
    | memory step => exact keep (holds.mem.internal step)
    | prefetch => exact keep (holds.mem.addCopy T.follows.valid)
    | forget => exact keep (holds.mem.setPrefetched nofun)
    | stutter => exact ⟨seen, holds⟩

/-- Leaving `ready`, from whichever point of the plan holds. -/
theorem begin {u d' thread} (ready : s.threads.get T.i = .ready u)
    (owes : ∀ y, T.p.Inv y u ⟨s.kernel, seen, s.trace⟩ →
      T.Owes y d' ⟨s.kernel, seen, s.trace⟩ thread) :
    T.Past x { s with machine := s.setThread T.i thread } ∨
      T.Inv x d' { s with machine := s.setThread T.i thread } := by
  obtain ⟨y, next, here⟩ | ⟨-, here⟩ := holds.owing ready
  · exact .inl (.inr ⟨y, d', next, holds.set (owes y here)⟩)
  · exact .inr (holds.set (owes x here))

theorem retire {k} (step : T.Step s ⟨.commit T.i, k⟩ t) : T.Inv x false t := by
  cases step with
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | ofMachine step =>
    obtain ⟨finished, step⟩ := step
    cases step with
    | commit user =>
      have retired := (holds.owing finished).2.2
      rw [user] at retired
      exact holds.set retired
    | syscall entered =>
      have retired := (holds.owing finished).2.2
      rw [entered] at retired
      exact holds.set ⟨⟨nofun, rfl⟩, ⟨rfl, (holds.owing finished).1⟩, retired⟩
    | fault => exact holds.set ⟨⟨nofun, rfl⟩, (holds.owing finished).imp_left (.intro rfl)⟩

theorem delay {k} (step : T.Step s ⟨.delay T.i, k⟩ t) : T.Past x t ∨ T.Inv x true t := by
  cases step with
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | ofMachine step =>
    obtain ⟨now, step⟩ := step
    cases step with
    | pageFault => exact .inr (holds.set ((holds.owing now).imp_right (·.2.2 _)))
    | delayedFault => exact .inr (holds.set ⟨⟨nofun, rfl⟩, (holds.owing now).imp_left (.intro rfl)⟩)
    | interrupt =>
      exact holds.begin now fun y here =>
        ⟨⟨nofun, rfl⟩, ⟨rfl, T.follows.current y _ _ here⟩, T.follows.interrupt y _ _ here⟩

theorem kernel {pins rest p} (inside : s.threads.get T.i = .inKernel pins rest)
    (work : KernelStep T.h T.K (s.seenBy T.K T.i) T.i pins rest none p) :
    T.goal.Finished { s with machine := p } ∨ T.Inv x d { s with machine := p } := by
  have ⟨filled, granted, wp⟩ := holds.owing inside
  have keeps {x rest} (wp : View.Keeps T.K T.i _ x pins.held ∧ rest) :=
    And.intro filled (wp.imp_left (And.imp_right (· granted.2)))
  have more {x} (wp : View.Grants T.K _ [x]) := granted.imp_left wp.pin
  have place {x} (wp : View.Grants T.K ⟨s.kernel, seen, s.trace⟩ [x]) :
      x.loc (s.reach T.K) = x.loc (T.K.space s.kernel) :=
    Kernel.loc_reach (Bool.and_eq_true_iff.1 wp).1
  rw [UserMachine.seenBy_eq granted.2] at work
  generalize shown : none = e at work
  cases work with
  | resume => exact .inr (holds.set wp)
  | endThread goesOn => exact .inr (holds.set (goesOn ▸ wp.2 : T.goal.Ended _ none))
  | endAll over =>
    have ended : T.goal.Ended _ (some _) := over ▸ wp.2
    exact .inl ⟨rfl, holds.allowed, _, rfl, (withNotice_none shown ▸ ended :)⟩
  | answer answer =>
    subst shown
    cases answer with
    | choose allowed => exact .inr (holds.set ⟨filled, granted, wp _ allowed⟩)
    | scanNonzero => exact .inr (holds.set (keeps (wp _)))
    | getModify => exact .inr (holds.set (keeps wp))
    | pinRead =>
      simp only [KernelReq.pinsAfter, KernelReq.pinnedAfter, Buffer.pin, place wp.1]
      exact .inr (holds.set ⟨filled, more wp.1, wp.2 _ holds.mem.same⟩)
    | pin =>
      simp only [KernelReq.pinsAfter, KernelReq.pinnedAfter, Buffer.pin, place wp.1]
      exact .inr (holds.set ⟨filled, more wp.1, wp.2⟩)
    | pinLoose =>
      have none j : ((s.setThread T.i .absent).threads.get j).pinned = [] := by
        by_cases own : j = T.i <;>
          simp [UserMachine.setThread, Threads.get_set', Thread.pinned, own, holds.others]
      rw [s.input_one fun _ _ => unpinned none]
      simp only [KernelReq.pinsAfter, KernelReq.pinnedAfter, Buffer.pin, place wp.1]
      exact .inr (holds.set
        ⟨filled.imp_right (congrArg (List.filter _)), more wp.1, wp.2 _ holds.mem.same⟩)
    | unpin => exact .inr (holds.set ⟨filled, granted.imp_left (·.filter), wp⟩)
    | load served =>
      simp only [place wp.1] at served
      have size := Buffer.size_loc (Bool.and_eq_true_iff.1 wp.1).1
      obtain ⟨rfl, -⟩ := holds.mem.load (congrArg (8 * ·) size).symm served
      exact .inr (holds.set (keeps (wp.2 _ holds.mem.same)))
    | store served =>
      simp only [place wp.1] at served
      have mem := holds.mem.store T.follows.valid (wp.2.1.zip _) served
      exact .inr (holds.change mem holds.allowed holds.after ⟨filled, granted, wp.2.2⟩)
    | drain | drainOther => exact .inr (holds.set ⟨filled, granted, wp⟩)
    | flushCode =>
      exact .inr (holds.change holds.mem.dropCopies holds.allowed holds.after
        ⟨filled, granted, wp⟩)
    | wake => exact .inr (holds.set ⟨filled, granted, wp.2⟩)
    | peek | rmw | noSpawn => exact wp.elim
    | noFork inModel => exact nomatch inModel.symm.trans wp.1.1
    | noReply released => exact nomatch released.symm.trans wp.1
  | copyOut _ target _ same =>
    cases target.trans (place wp.1)
    have writes := List.forall_mem_append.2 ⟨wp.2.1, filled.1⟩
    have mem := holds.mem.enqueueAll T.follows.valid
      (fun a inside => writes a (s.fills_within same inside).2)
      ((s.fills_same (holds.uncontested _) same).symm ▸ holds.mem.same.write _)
    exact .inr (holds.change mem holds.allowed holds.after ⟨⟨writes, filled.2⟩, granted, wp.2.2⟩)

theorem exchange {pins rest e p k w} (inside : s.threads.get T.i = .inKernel pins rest)
    (work : KernelStep T.h T.K (s.seenBy T.K T.i) T.i pins rest (some e) p)
    (heard : T.W.Step s.world (k, some e) w) :
    T.goal.Finished ⟨p, w, s.trace ++ [e]⟩ ∨ T.Inv x d ⟨p, w, s.trace ++ [e]⟩ := by
  have ⟨filled, granted, wp⟩ := holds.owing inside
  have after := holds.after.event heard
  rw [UserMachine.seenBy_eq granted.2] at work
  generalize shown : some e = e' at work
  cases work with
  | resume | copyOut => cases shown
  | endThread goesOn =>
    exact .inr (holds.change holds.mem (withNotice_some shown ▸ wp.1 holds.allowed) after
      (goesOn ▸ wp.2 : T.goal.Ended _ none))
  | endAll over =>
    have ended : T.goal.Ended _ (some _) := over ▸ wp.2
    exact .inl
      ⟨rfl, withNotice_some shown ▸ wp.1 holds.allowed, _, rfl, withNotice_some shown ▸ ended⟩
  | answer answer =>
    subst shown
    refine .inr ?_
    cases answer with
    | spawn | exec => exact wp.elim
    | fork _ inModel => exact nomatch inModel.symm.trans wp.1.1
    | forkOutside => exact holds.change holds.mem wp.1.2 after ⟨filled, granted, wp.2⟩
    | notify => exact holds.change holds.mem wp.1 after ⟨filled, granted, wp.2⟩
    | send =>
      exact holds.change holds.mem wp.1.1 after ⟨filled, wp.1.2.imp_right (· granted.2), wp.2⟩
    | receive fitting =>
      cases heard with
      | reply replies =>
        have wp := (wp.2 _ holds.after).2.2 _ _ _ fitting replies
        exact holds.change holds.mem wp.1.1 after ⟨filled, wp.1.2.imp_right (· granted.2), wp.2⟩

theorem work {k} (step : T.Step s ⟨.progress T.i, k⟩ t) : T.Past x t ∨ T.Inv x d t := by
  cases step with
  | sync step heard =>
    cases step with
    | kernel inside work => exact (holds.exchange inside work heard).imp_left .inl
    | user asking step =>
      cases step with
      | @sample _ _ x => cases x <;> exact (holds.owing asking).2.2.elim
  | ofMachine step =>
    cases step with
    | user now step =>
      cases step with
      | start j mode settled =>
        exact holds.begin now fun y here =>
          have current := T.follows.current y _ _ here
          ⟨current, T.follows.instruction y _ _ j here
            (by rwa [UserMachine.seenBy_eq current] at mode) settled⟩
      | answer answer =>
        have none j : (s.threads.get j).pinned = [] :=
          if own : j = T.i then own ▸ now ▸ rfl else holds.others j own ▸ rfl
        have ⟨current, _, wp⟩ := holds.owing now
        rw [UserMachine.seenBy_eq current] at answer
        have ⟨_, mem, wp⟩ := wp.answer T.follows.valid holds.mem none answer
        exact .inr (holds.change mem holds.allowed holds.after ⟨current, wp⟩)
    | kernel inside work => exact (holds.kernel inside work).imp_left .inl

theorem only {j thread} (e : s.threads.get j = thread) (present : thread ≠ .absent) : j = T.i :=
  Decidable.byContradiction fun other => present (e ▸ holds.others j other)

theorem calm {j k} : ¬ T.Step s ⟨.signal j, k⟩ t := by
  intro step
  cases step with
  | sync step => obtain ⟨_, ⟨⟩⟩ := step
  | ofMachine step =>
    obtain ⟨ready, step⟩ := step
    cases step with
    | signal due =>
      cases holds.only ready nofun
      obtain ⟨_, -, here⟩ | ⟨-, here⟩ := holds.owing ready
      all_goals
        rw [UserMachine.seenBy_eq (T.follows.current _ _ _ here)] at due
        exact nomatch due.symm.trans (T.follows.calm _ _ _ here)

theorem idle {l} (step : T.Step s l t) (other : l.1.owner ≠ some T.i) :
    T.Inv x d t ∧ (t.threads.get T.i).isRunning = (s.threads.get T.i).isRunning := by
  have ⟨_, alone⟩ := step.machine
  obtain ⟨l, _⟩ := l
  cases l with
  | background =>
    have ⟨_, e⟩ := alone.threads T.i
    exact ⟨holds.background step, by rw [e]; cases s.threads.get T.i <;> rfl⟩
  | signal => exact absurd step holds.calm
  | _ => exact absurd (congrArg some (holds.only rfl (alone.present rfl))) other

theorem step {l} (step : T.Step s l t) : T.Past x t ∨ ∃ d', T.Inv x d' t := by
  obtain ⟨l, _⟩ := l
  obtain other | rfl | rfl | rfl := l.by_cases T.i
  · exact .inr ⟨_, (holds.idle step other).1⟩
  · exact (holds.work step).imp_right (.intro _)
  · exact .inr ⟨_, holds.retire step⟩
  · exact (holds.delay step).imp_right (.intro _)

end LinuxFollower.Holds
end LambekX86Proof.Flat
