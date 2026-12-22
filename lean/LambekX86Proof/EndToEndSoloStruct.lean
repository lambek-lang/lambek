import LambekX86Proof.EndToEndSoloInline
import LambekX86Proof.EndToEndSoloLoop

namespace LambekX86Proof.Sequential
open LambekSpec LambekSpec.Passes StructOpt

def Good (es : Edits) := ∀ i g, es.get i = some g → S g.body

theorem Good.put {es : Edits} (good : Good es) (i) {f : Func} (h : S f.body) :
    Good (es.put i f) := by
  intro j g hit
  by_cases eq : j = i
  · subst j
    rw [Verify.Table.get_put_same] at hit
    cases hit; exact h
  rw [Verify.Table.get_put_ne _ _ eq] at hit
  exact good _ _ hit

theorem noEdits : Good .nil := by
  intro i g hit
  unfold Verify.Table.get at hit
  generalize (i+1).log2 = n at hit
  cases n <;> cases hit

theorem indexed {p} (all : All p) : Good (funcIndex p) := by
  unfold All at all
  unfold funcIndex
  generalize p.funcs = fs at all ⊢
  induction fs with
  | nil => exact noEdits
  | cons f fs ih =>
    exact (ih (fun _ m => all _ (.tail _ m))).put _ (all _ (.head _))

theorem batchSafe {p es} (all : All p) (good : Good es) : All (batch p es) := by
  intro g mem
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp mem
  change S ((es.get f.id).getD f).body
  cases h : es.get f.id with
  | none => exact all _ m
  | some => exact good _ _ h

variable {p : Prog} {env : Verify.Env} {ts : ProgTypes} {col : collectProgTypes p = some ts}
  {es : Edits} {out : {q : Prog // WfProgRefines p q}}

private theorem proposal {phase f d} (all : All p) (idx : Verify.index p = some env)
    (safe : S f.body) (h : propose phase env f = some d) : S d.body := by
  unfold propose at h
  cases phase <;> dsimp only at h
  all_goals
    obtain ⟨g,hit,h⟩ := option_bind_some h
    iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
  · cases hit; exact compacted (normal safe _ _ _ empty)
  · exact expandSafe all idx safe hit
  · exact editSafe safe hit
  · exact editSafe safe hit

private theorem proposals (all : All p) (idx : Verify.index p = some env) (phase)
    (fs : List Func) (safe : ∀ f ∈ fs, S f.body) (t : Edits) (good : Good t) :
    Good (fs.foldl (fun (t : Edits) f =>
      match propose phase env f with
      | none => t
      | some d => t.put f.id d) t) := by
  induction fs generalizing t with
  | nil => exact good
  | cons f fs ih =>
    apply ih (fun _ m => safe _ (.tail _ m))
    dsimp only
    split
    · exact good
    exact good.put _ (proposal all idx (safe _ (.head _)) (by assumption))

private theorem patch (all : All p) (idx : Verify.index p = some env) (phase ts) :
    All (draftIn p phase (some env) (some ts)) := by
  intro g mem
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp mem
  change S ((candidateOnce p phase ts env f).getD f).body
  cases h : candidateOnce p phase ts env f with
  | none => exact all _ m
  | some =>
    unfold candidateOnce at h
    obtain ⟨_,hit,h⟩ := option_bind_some h
    iterate 2 obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    exact proposal all idx (all _ m) hit

private theorem accepted (all : All p) (good : Good es) (h : attempt p ts col es = .ok out) :
    All out.val := by
  unfold attempt at h
  dsimp only at h
  split at h
  · cases h; exact all
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  cases h; exact batchSafe all good

theorem structural (all : All p) (phase) : All (run phase p).val := by
  unfold run
  dsimp only
  split
  · rename_i ts env col idx
    split
    · exact accepted all (proposals all idx phase _ all _ noEdits) (by assumption)
    cases e : attempt _ _ _ _ with
    | error => exact all
    | ok => exact accepted all (indexed (patch all idx phase ts)) e
  exact all

-- The retry restores the left member of a rejected pair.
private theorem rejected {fs ds : List Func} {f test}
    (h : inspect test (fs.zip ds) = some f) : f ∈ fs := by
  induction fs generalizing ds with
  | nil => cases h
  | cons g gs ih =>
    cases ds with
    | nil => cases h
    | cons d ds =>
      rw [List.zip_cons_cons,inspect] at h
      split at h
      · exact .tail _ (ih h)
      cases h; exact .head _

private abbrev Result (p : Prog) := Except (Option Func) {q : Prog // WfProgRefines p q}

private def Preserves (p : Prog) : Result p → Prop
  | .error (some f) => f ∈ p.funcs
  | .error none => True
  | .ok q => All q.val

private theorem retry (all : All p) {first fallback : Edits}
    (init : Good first) (localEdits : Good fallback)
    (check : Edits → Result p) (ok : ∀ es, Good es → Preserves p (check es)) :
    All (match (match check first with
        | .error (some f) => check (first.put f.id f)
        | other => other) with
      | .ok q => q
      | .error _ => (check fallback).toOption.getD ⟨p,WfProgRefines.refl⟩).val := by
  have keep : All ((check fallback).toOption.getD ⟨p,WfProgRefines.refl⟩).val := by
    have safe := ok _ localEdits
    cases eq : check fallback with
    | error => exact all
    | ok => rw [eq] at safe; exact safe
  have safe := ok _ init
  cases h : check first with
  | ok => rw [h] at safe; exact safe
  | error e =>
    cases e with
    | none => exact keep
    | some f =>
      rw [h] at safe
      have again := ok _ (init.put f.id (all f safe))
      dsimp only
      cases eq : check (first.put f.id f) with
      | error => exact keep
      | ok => rw [eq] at again; exact again

private theorem algChecked (all : All p) (good : Good es) :
    Preserves p (AlgOpt.Replay.attempt p ts col es) := by
  unfold AlgOpt.Replay.attempt
  dsimp only
  split
  · exact all
  split
  · trivial
  split
  · rename_i h
    exact rejected h
  split
  · trivial
  exact batchSafe all good

private theorem algPatch {phase} (all : All p) (safe : All phase) (env ts) :
    All (AlgOpt.Replay.draftIn p phase env ts) := by
  intro g mem
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp mem
  cases ts with
  | none => exact all _ m
  | some ts =>
    cases env with
    | none => exact all _ m
    | some env =>
      change S ((AlgOpt.Replay.candidate p (AlgOpt.Replay.cleanIndex p) (funcIndex phase) ts env f).getD f).body
      cases h : AlgOpt.Replay.candidate _ _ _ _ _ _ with
      | none => exact all _ m
      | some =>
        unfold AlgOpt.Replay.candidate at h
        obtain ⟨_,hit,h⟩ := option_bind_some h
        iterate 4 obtain ⟨_,_,h⟩ := option_bind_some h
        cases h
        exact indexed safe _ _ hit

theorem algValidate {phase} (all : All p) (safe : All phase) (src col) :
    All (AlgOpt.Replay.validateDraftIn phase p src col).val := by
  cases src with
  | none => exact all
  | some ts =>
    exact retry all (indexed safe) (indexed (algPatch all safe (Verify.index p) (some ts)))
      (AlgOpt.Replay.attempt p ts col) (fun _ => algChecked all)

private theorem memChecked (all : All p) (good : Good es) :
    Preserves p (MemOptConc.Replay.attempt p ts col es) := by
  unfold MemOptConc.Replay.attempt
  dsimp only
  split
  · exact all
  split
  · trivial
  split
  · rename_i h
    exact rejected h
  split
  · trivial
  exact batchSafe all good

private theorem memPatch {phase} (all : All p) (safe : All phase) (env ts) :
    All (MemOptConc.Replay.draftIn p phase env ts) := by
  intro g mem
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp mem
  cases ts with
  | none => exact all _ m
  | some ts =>
    cases env with
    | none => exact all _ m
    | some env =>
      change S ((MemOptConc.Replay.candidate p (funcIndex phase) ts env f).getD f).body
      cases h : MemOptConc.Replay.candidate _ _ _ _ _ with
      | none => exact all _ m
      | some =>
        unfold MemOptConc.Replay.candidate at h
        obtain ⟨_,hit,h⟩ := option_bind_some h
        iterate 4 obtain ⟨_,_,h⟩ := option_bind_some h
        cases h
        exact indexed safe _ _ hit

theorem memValidate {phase} (all : All p) (safe : All phase) (src col) :
    All (MemOptConc.Replay.validateDraftIn phase p src col).val := by
  cases src with
  | none => exact all
  | some ts =>
    exact retry all (indexed safe) (indexed (memPatch all safe (Verify.index p) (some ts)))
      (MemOptConc.Replay.attempt p ts col) (fun _ => memChecked all)

end LambekX86Proof.Sequential
