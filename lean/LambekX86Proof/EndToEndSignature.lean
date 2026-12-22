import LambekX86Proof.EndToEndCheck

/-! The validators commit batches of bodies and local counts. Renumbering
may change a port's register, but cannot create or remove an IO port. -/
namespace LambekX86Proof
open LambekSpec LambekSpec.Passes
namespace Signature

structure Same (p q : Prog) : Prop where
  entry : entryOK q = entryOK p
  foreign : q.hasExtern = p.hasExtern

variable {p q r : Prog}

theorem Same.refl (p) : Same p p := ⟨rfl,rfl⟩
theorem Same.trans (a : Same p q) (b : Same q r) : Same p r :=
  ⟨b.entry.trans a.entry,b.foreign.trans a.foreign⟩

private theorem mapped (edit : Func → Func) (ids : ∀ f, (edit f).id = f.id)
    (ports : ∀ f, entryPorts (edit f) = entryPorts f) :
    Same p {p with funcs := p.funcs.map edit} := by
  refine ⟨?_,rfl⟩
  unfold entryOK Prog.lookupFunc?
  dsimp only
  suffices ∀ fs : List Func,
      ((fs.map edit).find? fun f => f.id == p.main).any entryPorts =
      (fs.find? fun f => f.id == p.main).any entryPorts from by rw [this]
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons,ids]
    split
    · exact ports f
    exact ih

theorem batch (p edits) : Same p (StructOpt.batch p edits) :=
  mapped _ (StructOpt.edit_id edits) (fun _ => rfl)

private theorem renames (ρ : Renaming) (cs : CapPorts) :
    ((ρ.caps cs).map Prod.snd = [.effect .io]) ↔ cs.map Prod.snd = [.effect .io] := by
  cases cs with
  | nil => simp [Renaming.caps]
  | cons x xs =>
    obtain ⟨v,c⟩ := x
    cases c <;> simp [Renaming.caps,Renaming.cap]

theorem localPhase (p) : Same p (localOptProg p) := by
  apply (mapped (localPass p.wordWidth) (fun _ => rfl) (fun _ => rfl) (p := p)).trans
  apply mapped renumberFunc
  · intro f; unfold renumberFunc; dsimp only; split <;> rfl
  intro f
  unfold renumberFunc
  dsimp only
  split
  · rfl
  unfold entryPorts
  dsimp only
  simp only [renames]
  simp [Renaming.vals,Renaming.caps]

variable {ts : ProgTypes} {col : collectProgTypes p = some ts}
  {es : StructOpt.Edits} {out : {q : Prog // WfProgRefines p q}}

private theorem structAttempt (h : StructOpt.attempt p ts col es = .ok out) :
    Same p out.val := by
  unfold StructOpt.attempt at h
  dsimp only at h
  repeat' first | split at h | contradiction | (cases h; first | exact Same.refl _ | exact batch _ _)

private theorem algAttempt (h : AlgOpt.Replay.attempt p ts col es = .ok out) :
    Same p out.val := by
  unfold AlgOpt.Replay.attempt at h
  dsimp only at h
  repeat' first | split at h | contradiction | (cases h; first | exact Same.refl _ | exact batch _ _)

private theorem memAttempt (h : MemOptConc.Replay.attempt p ts col es = .ok out) :
    Same p out.val := by
  unfold MemOptConc.Replay.attempt at h
  dsimp only at h
  repeat' first | split at h | contradiction | (cases h; first | exact Same.refl _ | exact batch _ _)

theorem structPhase (p phase) : Same p (StructOpt.run phase p).val := by
  unfold StructOpt.run
  dsimp only
  split
  · split
    · exact structAttempt (by assumption)
    cases e : StructOpt.attempt _ _ _ _ with
    | error => exact Same.refl _
    | ok => exact structAttempt e
  exact Same.refl _

private theorem algValidate (phase p src col) :
    Same p (AlgOpt.Replay.validateDraftIn phase p src col).val := by
  unfold AlgOpt.Replay.validateDraftIn
  dsimp only
  split
  · exact Same.refl _
  split
  · rename_i h
    split at h
    · exact algAttempt h
    exact algAttempt h
  cases e : AlgOpt.Replay.attempt _ _ _ _ with
  | error => exact Same.refl _
  | ok => exact algAttempt e

private theorem memValidate (phase p src col) :
    Same p (MemOptConc.Replay.validateDraftIn phase p src col).val := by
  unfold MemOptConc.Replay.validateDraftIn
  dsimp only
  split
  · exact Same.refl _
  split
  · rename_i h
    split at h
    · exact memAttempt h
    exact memAttempt h
  cases e : MemOptConc.Replay.attempt _ _ _ _ with
  | error => exact Same.refl _
  | ok => exact memAttempt e

theorem memory (p) : Same p (concMemOptProg p) := by
  unfold concMemOptProg MemOptConc.Replay.run MemOptConc.Replay.runWith
  dsimp only
  have good (q a) : Same a (MemOptConc.Replay.validateDraft q a).val := memValidate _ _ _ _
  split
  · exact Same.refl _
  split
  · exact good _ _
  split
  · exact good _ _
  split
  · exact (good _ _).trans (good _ _)
  exact good _ _

theorem full (p) : Same p (fullOptProg p) := by
  unfold fullOptProg structOptProg jpLoopOptProg frameOnce unfoldProg rotateProg inlineProg
  iterate 5 apply (structPhase _ _).trans
  apply (localPhase _).trans
  apply (memory _).trans
  exact algValidate _ _ _ _

end Signature

theorem entryOK_fullOptProg {p : Prog} :
    entryOK p = true ↔ entryOK (fullOptProg p) = true := by rw [(Signature.full p).entry]

theorem fullOptProg_noExtern {p : Prog} (h : p.hasExtern = false) :
    (fullOptProg p).hasExtern = false := (Signature.full p).foreign.trans h

end LambekX86Proof
