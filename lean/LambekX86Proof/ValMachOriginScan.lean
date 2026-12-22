import LambekX86Proof.ValMachOriginStep

/-! Scheduling preserves pointer identity. Validation constrains the
provenance of each possible register copy before the block is scanned. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s t : MSSAState} {x : Verify.Ctx} {r : RawState}
  {c d : Ctx} {i j : MSSAInstr} {todo rest : List MSSAInstr} {e : MSSAExpr}

theorem CopyRule.select (src : CopyRule x r i) (ok : c.accepts i j = true) : CopyRule x r j := by
  unfold Ctx.accepts at ok
  split at ok
  · apply CopyRule.no
    rintro a b (eq|eq|⟨_,eq⟩) <;> cases eq
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
    rintro a b (eq|eq|⟨_,eq⟩) <;> cases eq
    exact src _ _ (.inr (.inr ⟨_,rfl⟩))
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rintro a b (eq|eq|⟨_,eq⟩) <;> cases eq
    exact src _ _ (.inl rfl)
  · apply CopyRule.no
    rintro a b (eq|eq|⟨_,eq⟩) <;> cases eq
  · apply CopyRule.no
    rintro a b (eq|eq|⟨_,eq⟩) <;> cases eq
  obtain rfl := beq_iff_eq.mp ok
  exact src

theorem routeConsume (routes : ∀ op ∈ todo, CopyRule x r op) (ok : c.consume i todo = some rest) :
    CopyRule x r i ∧ ∀ op ∈ rest, CopyRule x r op := by
  induction todo generalizing rest with
  | nil => cases ok
  | cons j js ih =>
    rw [Ctx.consume] at ok
    split at ok
    · rename_i accept
      cases ok
      exact ⟨(routes j (.head _)).select accept,fun op mem => routes op (.tail _ mem)⟩
    split at ok <;> try contradiction
    obtain ⟨tail,go,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨selected,other⟩ := ih (fun op mem => routes op (.tail _ mem)) go
    refine ⟨selected,?_⟩
    intro op mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact routes _ (.head _)
    exact other op m

theorem Known.scan {epoch} (h : Known x c r s.toMSSACore)
    (pend : ∀ i k op, c.pending.get i = some (k,op) → CopyRule x r op)
    (routes : ∀ op ∈ todo, CopyRule x r op)
    (ok : c.scan todo epoch s.expr = some (d,e)) (path : ToControl a s t) :
    Known x d r t.toMSSACore := by
  induction path generalizing c todo epoch with
  | @stop st stop =>
    cases pc : st.expr <;> rw [pc,Ctx.scan] at ok
    case step i n =>
      rw [ite_eq_left (stop i n pc)] at ok
      obtain ⟨_,_,ok⟩ := option_bind_some ok
      cases ok
      exact h
    all_goals try (intros; contradiction)
    all_goals split at ok <;> cases ok; exact h
  | @step st mid endState i n pc plain act _ ih =>
    rw [pc] at ok
    obtain ⟨ready,found⟩ := scanStep plain ok
    rw [MSSAStep,stepMSSA,stepRunning act,MSSACore.transition,pc] at act
    obtain ⟨⟨_,_⟩,went,rfl⟩ := Option.map_eq_some_iff.mp act
    obtain ⟨⟨_,_⟩,op,eq⟩ := option_bind_some went
    cases eq
    rcases found with ⟨j,k,get,accept,next⟩|⟨rest,consume,next⟩
    · have origin := h.step ready ((pend j _ k get).select accept) op
      exact ih origin pend routes next
    obtain ⟨route,keep⟩ := routeConsume routes consume
    have origin := h.step ready route op
    exact ih origin pend keep next

theorem Routed.flush (h : Routed x c r s.toMSSACore)
    (ok : c.flush s.expr = some (d,e)) (path : ToControl a s t) : Known x d r t.toMSSACore :=
  h.known.scan h.pending (fun op mem => h.effects op (List.mem_reverse.mp mem)) ok path

end LambekX86Proof.ValMach
