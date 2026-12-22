import LambekX86Proof.EndToEndEvents

namespace LambekX86Proof.Bridge
open LambekSpec LambekSpec.Passes

abbrev machine (p : Prog) (ct : ProgTypes) (lim : Nat) : Execution :=
  ⟨p,ct,zeroMmio,noExtern,lim⟩

abbrev raw (p : Prog) (rt : RawProgTypes) (lim : Nat) :=
  runRaw p rt zeroMmio noRawExtern lim

variable {p : Prog} {ct : ProgTypes} {rt : RawProgTypes} {lim k : Nat}
  {s u : ConcState} {r y : RawState} {c : RawChoice} {d : SchedChoice} {ev : ConcEvent}

theorem projection (eq : RawEquiv s r) {t} (get : s.threads.find? 0 = some t) :
    r = Solo.project s t t.expr := by
  unfold RawEquiv projectRawState at eq
  rw [get] at eq
  exact (Option.some.inj eq).symm

theorem running (eq : RawEquiv s r) (live : r.status = .running) : s.status = .running := by
  rw [eq.status] at live
  cases h : s.status <;> rw [h] at live <;> first | rfl | cases live

theorem projectLogs (eq : RawEquiv s r) :
    r.ioLog = s.heap.ioLog.map Prod.snd ∧ r.mmioLog = s.heap.mmioLog.map Prod.snd := by
  unfold RawEquiv projectRawState at eq
  cases h : s.threads.find? 0 <;> rw [h] at eq <;> cases eq
  exact ⟨rfl,rfl⟩

/-- An inadmissible explicit placement either sticks or traps before
allocation. The latter can contribute no new output to a prefix. -/
theorem placement (solo : SoloState p s) (eq : RawEquiv s r) (live : r.status = .running)
    (step : stepRaw p rt zeroMmio noRawExtern lim c r = .ok y) :
    AdmissibleChoice p s c.toSolo ∨
      (y.status = .trapped ∧ y.ioLog = r.ioLog ∧ y.mmioLog = r.mmioLog) := by
  have run := running eq live
  obtain ⟨t,get,ready,safe⟩ := solo.thread
  obtain ⟨done,joined⟩ := ready.ready run
  rw [projection eq get] at step ⊢
  rw [stepRaw,show (Solo.project s t t.expr).status = .running from
    (congrArg RawState.status (projection eq get)).symm.trans live] at step
  dsimp only at step
  split at step <;> try contradiction
  rename_i go
  have ident := RawStepResult.ok.inj step
  rw [ident] at go
  unfold RawMachine.transition at go
  obtain ⟨ft,_,go⟩ := option_bind_some go
  by_cases bad : y.status = .trapped ∧ y.ioLog = (Solo.project s t t.expr).ioLog ∧ y.mmioLog = (Solo.project s t t.expr).mmioLog
  · exact .inr bad
  left
  refine ⟨run,t,get,ready.tid,done,joined,?_⟩
  split
  · rename_i pc; rw [pc] at safe; cases safe.1
  · exact .inl rfl
  · exact .inl rfl
  · rename_i pc
    intro addr atAddr
    dsimp only [Solo.project] at go
    rw [pc] at go
    obtain ⟨_,push,go⟩ := option_bind_some go
    rw [RawMachine.memory,RawMachine.push] at push
    dsimp only at push
    split at push
    · cases push; cases go; exact (bad ⟨rfl,rfl,rfl⟩).elim
    obtain ⟨_,alloc,_⟩ := option_bind_some push
    obtain ⟨_,block,_⟩ := option_bind_some alloc
    change c.allocAddr = some addr at atAddr
    rw [atAddr] at block
    exact Option.isSome_iff_exists.mpr ⟨_,block⟩
  · trivial

/-- Only the stack tests read the limit. A different successful step
therefore requires one of the transitions to be an overflow. -/
private theorem limits {ft t x z}
    (a : Conc.transition p ft zeroMmio noExtern lim s t d = some x)
    (b : Conc.transition p ft zeroMmio noExtern k s t d = some z)
    (na : x.2.2 ≠ .stackOverflow) (nb : z.2.2 ≠ .stackOverflow) : x = z := by
  unfold Conc.transition at a b
  cases h : t.expr <;> rw [h] at a b <;> try exact Option.some.inj (a.symm.trans b)
  case step i next =>
    cases i <;> dsimp only at a b <;> try exact Option.some.inj (a.symm.trans b)
    case mem op =>
      cases op <;> rw [Conc.memory] at a b <;> try exact Option.some.inj (a.symm.trans b)
      dsimp only at a b
      split at a
      · cases a; exact (na rfl).elim
      split at b
      · cases b; exact (nb rfl).elim
      exact Option.some.inj (a.symm.trans b)
  case call =>
    dsimp only at a b
    unfold Conc.call at a b
    dsimp only at a b
    split at a
    · cases a; exact (na rfl).elim
    split at b
    · cases b; exact (nb rfl).elim
    split at a <;> split at b <;> try contradiction
    all_goals try exact Option.some.inj (a.symm.trans b)
    all_goals
      iterate 2
        obtain ⟨_,_,a⟩ := option_bind_some a
      split at a
      · cases a; exact (na rfl).elim
      obtain ⟨_,_,a⟩ := option_bind_some a
      obtain ⟨_,impossible,_⟩ := option_bind_some a
      cases impossible

theorem sameStep {v ev'}
    (a : stepConc p ct zeroMmio noExtern lim s d = .ok u ev)
    (b : stepConc p ct zeroMmio noExtern k s d = .ok v ev')
    (na : ev.action ≠ .stackOverflow) (nb : ev'.action ≠ .stackOverflow) : u = v ∧ ev = ev' := by
  unfold stepConc at a b
  split at a <;> try contradiction
  rename_i status get
  rw [status,get] at b
  dsimp only at b
  split at a <;> try contradiction
  rename_i good
  rw [ite_eq_right good] at b
  split at a <;> try contradiction
  rename_i ty
  rw [ty] at b
  split at a <;> try contradiction
  rename_i left
  dsimp only at b
  split at b <;> try contradiction
  rename_i right
  cases a; cases b
  cases limits left right na nb
  exact ⟨rfl,rfl⟩

def ReturnsWord (u : ConcState) : Prop :=
  ∀ vs, u.status = .halted vs → ∃ w rest, vs = .word w :: rest

theorem wordStep (entry : entryOK p = true) (wf : ConcStateWf p ct s)
    (solo : SoloState p s) (ad : AdmissibleChoice p s d)
    (go : stepConc p ct zeroMmio noExtern lim s d = .ok u ev) : ReturnsWord u := by
  intro vs halt
  obtain ⟨f,main,ports⟩ := Entry.ports entry
  obtain ⟨width,tail,first⟩ := ports.word
  obtain ⟨t,get,live,_⟩ := solo.thread
  obtain ⟨rs,ks,w,pc,stack,values⟩ := (facts solo ad get go).halted _ halt
  obtain ⟨_,_,a,_,act⟩ := SoundnessControl.select wf ad (by rw [solo.unique_tid ad]; exact get)
  obtain ⟨_,xs,_,read,_,sat⟩ := SoundnessControl.Transfer.satisfiesAt act pc
  cases values.symm.trans read
  have frames := act.frames
  rw [stack] at frames
  have nil : a.saved = [] := by cases e : a.saved <;> rw [e] at frames <;> first | rfl | cases frames
  have ret := act.ret
  rw [nil] at ret
  obtain ⟨_,_,_,_,vals,_⟩ := ret.1.2.2 _ _ _ _ _ _ _ _ _ _ _ sat
  rw [(ret.2.1 live.tid f main).1,first] at vals
  cases vs <;> cases rs <;> try cases vals
  all_goals
    rename_i v _ _ _ sat _
    cases v <;> first | exact ⟨_,_,rfl⟩ | cases sat

end LambekX86Proof.Bridge
