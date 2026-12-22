import LambekX86Proof.ValFlatAnchoredSeal

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow

variable {s t : Out} {c : Ctx} {m : MSSAProg} {env : Scope} {e : MSSAExpr}

theorem bindArch (c : Ctx) (env : Scope) (l ps) :
    (bindTarget c env l ps).1.arch = c.arch := by unfold bindTarget; split <;> rfl

theorem Known.bind (old : Known s env) (c : Ctx) (l ps) :
    Known s (bindTarget c env l ps).2 := by
  unfold bindTarget
  split <;> exact ⟨old.joins,old.back⟩

theorem Sealed.expression (old : Sealed s) (known : Known s env) (arch : c.arch = .x86_64)
    (valid : checkScalarExpr m e = true) (ok : NativeLower.expr c env s e = .ok t) :
    Complete t ∧ s.fresh ≤ t.fresh := by
  induction e using MSSAExpr.rec (motive_2 := fun es =>
    checkScalarArms m es = true → ∀ {c env s ls t}, Complete s → Known s env →
      c.arch = .x86_64 → NativeLower.arms c env s ls es = .ok t →
        Complete t ∧ s.fresh ≤ t.fresh) generalizing c env s t
  case nil _ c env s ls t now _ _ ok =>
    rw [NativeLower.arms] at ok
    cases ok
    exact ⟨now,Nat.le_refl _⟩
  case cons a es one rest valid c env s ls t now known arch ok =>
    cases ls with
    | nil => rw [NativeLower.arms] at ok <;> first | contradiction | simp
    | cons l ls =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,first,last⟩ := bindResult ok
      obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨done,le⟩ := one (now.start l) (known.mono (Nat.le_refl _)) arch h first
      obtain ⟨final,bound⟩ := rest hs done (known.mono le) arch last
      exact ⟨final,Nat.le_trans le bound⟩
  case spawn | join => contradiction
  all_goals
    rw [NativeLower.expr] at ok
    obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
    obtain ⟨now,fresh⟩ := old.entered atSite
    have target := (enteredArch atSite).trans arch
    have labels : Known u env := known.mono (Nat.le_of_eq fresh.symm)
    rw [← fresh]
    dsimp only at run
  case step ih =>
    obtain ⟨_,step,tail⟩ := bindResult run
    obtain ⟨more,le⟩ := now.stepped target step
    obtain ⟨done,bound⟩ := ih more (labels.mono le) (by exact arch) (Bool.and_eq_true_iff.mp valid).2 tail
    exact ⟨done,Nat.le_trans le bound⟩
  case call k xs ds abi n ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have validNext : checkScalarExpr m n = true := by
      cases k <;> first | exact (Bool.and_eq_true_iff.mp valid).2 | contradiction
    have later := ih (by exact now) (by exact labels.mono (Nat.le_refl _)) (by exact arch) validNext run
    exact later
  case jp j ps b n body cont =>
    obtain ⟨_,next,run⟩ := bindResult run
    obtain ⟨⟨_,_⟩,binder,run⟩ := bindResult run
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
    have start : Sealed {u with fresh := u.fresh+1} := now.mono rfl (Nat.le_succ _)
    obtain ⟨done,le⟩ := cont start ((labels.bind c u.fresh ps).jump j ps) arch b next
    obtain ⟨first,eq⟩ := (done.start u.fresh).entered binder
    obtain ⟨last,bound⟩ := body first ((labels.bind c u.fresh ps).mono (by rw [eq]; exact Nat.le_trans (Nat.le_succ _) le)) ((bindArch c env u.fresh ps).trans arch) a run
    exact ⟨last,Nat.le_trans (by rw [eq]; exact Nat.le_trans (Nat.le_succ _) le) bound⟩
  case loop xs ps b ih =>
    obtain ⟨moves,_,body⟩ := bindResult run
    simp only [target] at body
    have label := labels.bind c u.fresh ps
    have later := ih (by exact now.loop target moves) (by
      refine ⟨fun j k args hit => Nat.lt_succ_of_lt (label.joins j k args hit),?_⟩
      intro k args hit; cases hit; exact Nat.lt_succ_self _)
      ((bindArch c env u.fresh ps).trans arch) valid body
    obtain ⟨done,le⟩ := later
    exact ⟨done,Nat.le_trans (Nat.le_succ _) le⟩
  case branch q es ih =>
    obtain ⟨_,test,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    let ids := (List.range es.length).map (u.fresh+·)
    have bound : ∀ i ∈ ids, i < u.fresh + es.length := by
      intro i hit
      obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hit
      exact Nat.add_lt_add_left (List.mem_range.mp mem) _
    have last := Ends.dispatch target bound test
    have init : Sealed {u with fresh := u.fresh+es.length} := now.mono rfl (Nat.le_add_right ..)
    obtain ⟨done,le⟩ := ih valid (s := _) (by exact init.finish (last.prefixOf _))
      (labels.mono (Nat.le_add_right ..)) arch run
    exact ⟨done,Nat.le_trans (Nat.le_add_right ..) le⟩
  case jmp =>
    split at run <;> try contradiction
    exact now.transfer target (labels.joins _ _ _ (by assumption)) run
  case contLoop =>
    split at run <;> try contradiction
    exact now.transfer target (labels.back _ _ (by assumption)) run
  case tailCall k xs a =>
    have inside : ∀ id, k ≠ .extern id := by intro id eq; subst k; contradiction
    cases k <;> try contradiction
    all_goals
      obtain ⟨_,_,run⟩ := bindResult run
      obtain ⟨_,_,run⟩ := bindResult run
      obtain ⟨_,call,eq⟩ := bindResult run
      cases Except.ok.inj eq
      exact ⟨now.finish ((Ends.tail _ target inside call).prefixOf _),Nat.le_refl _⟩
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,run⟩ := bindResult run
      | split at run
    all_goals
      cases Except.ok.inj run
      rw [target]
      first
      | exact ⟨now.finish ((Ends.ret _).prefixOf _),Nat.le_refl _⟩
      | exact ⟨now.finish ((Ends.trap _).prefixOf _),Nat.le_refl _⟩

end LambekX86Proof.Flat.Stitch.Listing
