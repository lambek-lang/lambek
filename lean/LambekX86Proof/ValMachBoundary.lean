import LambekX86Proof.ValMachOutput

/-! Scheduling has a unique endpoint even when several valuations agree
on the names already defined. This permits reopening the interpretation
for new definitions in a branch successor. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s t : MSSAState} {c d : Ctx} {w z : World}
  {v : Values} {b e : MSSAExpr}

inductive ToControl (a : MSSAMachine) : MSSAState → MSSAState → Prop where
  | stop {s : MSSAState} : (∀ i n, s.expr = .step i n → Ctx.stopsBlock i = true) → ToControl a s s
  | step {s u t : MSSAState} {i n} : s.expr = .step i n → Ctx.stopsBlock i = false → MSSAStep a s u →
      ToControl a u t → ToControl a s t

theorem ToControl.star (h : ToControl a s t) : MSSAStar a s t := by
  induction h with
  | stop => exact .refl _
  | step _ _ go _ ih => exact .cons go ih

theorem ToControl.unique {u} (h : ToControl a s t) (other : ToControl a s u) : t = u := by
  induction h with
  | stop endPc =>
    cases other with
    | stop => rfl
    | step pc plain => cases (endPc _ _ pc).symm.trans plain
  | step pc plain go _ ih =>
    cases other with
    | stop endPc => cases (endPc _ _ pc).symm.trans plain
    | step _ _ act path =>
      cases mssaStep_deterministic go act
      exact ih path

theorem Schedule.boundary (sched : Schedule (model a v) v c w b d z e)
    (pc : s.expr = b) (run : s.status = .running)
    (atS : At w s) (regs : Available c v s.toMSSACore) :
    ∃ t, ToControl a s t ∧ t.expr = e ∧ t.status = .running ∧ At z t ∧ Available d v t.toMSSACore := by
  induction sched generalizing s with
  | stop done =>
    exact ⟨s,.stop (by rw [pc]; exact done),pc,run,atS,regs⟩
  | step ready act _ ih =>
    obtain ⟨_,go,pc',run',atU,regs'⟩ := act.emits.step ready pc run atS regs
    obtain ⟨t,path,done⟩ := ih pc' run' atU regs'
    exact ⟨t,.step pc ready.2.2 go path,done⟩

theorem Schedule.reset (sched : Schedule (model a v) v c w b d z e) (h : Facts c v) :
    d.ft = c.ft ∧ d.aliases = c.aliases ∧
    Block (model a v) v (Within s) ⟨s,0⟩ (finish s d) d := by
  induction sched with
  | stop =>
    exact ⟨rfl,rfl,Block.empty {h with} rfl ⟨rfl,rfl⟩ rfl rfl rfl⟩
  | step _ _ _ ih => exact ih {h with}

theorem boundary {P : Values → Prop} {endAt : Nat → World}
    (chk : c.flush s.expr = some (d,e)) (run : s.status = .running)
    (someV : ∃ v, P v)
    (all : ∀ v, P v → ∃ n, Block (model a v) v (Within s) ⟨s,0⟩ (endAt n) c ∧
      Available c v s.toMSSACore) :
    ∃ t n, ToControl a s t ∧ t.expr = e ∧ t.status = .running ∧ At (endAt n) t ∧
      d.ft = c.ft ∧ d.aliases = c.aliases ∧
      ∀ v, P v → Block (model a v) v (Within t) ⟨t,0⟩ (finish t d) d ∧
        Available d v t.toMSSACore := by
  obtain ⟨v,hv⟩ := someV
  obtain ⟨n,b,regs⟩ := all v hv
  have sched := b.scan chk
  obtain ⟨t,path,pc,live,atT,_⟩ := sched.boundary rfl run rfl regs
  obtain ⟨ft,aliases,_⟩ := sched.reset (s := t) b.facts
  refine ⟨t,n,path,pc,live,atT,ft,aliases,?_⟩
  intro u hu
  obtain ⟨_,bu,av⟩ := all u hu
  have sched' := bu.scan chk
  obtain ⟨_,other,_,_,_,ready⟩ := sched'.boundary rfl run rfl av
  cases path.unique other
  exact ⟨(sched'.reset bu.facts).2.2,ready⟩

end LambekX86Proof.ValMach
