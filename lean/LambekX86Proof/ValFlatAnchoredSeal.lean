import LambekX86Proof.ValFlatAnchoredLast

namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower Flow

variable {s t : Out} {c d : Ctx} {i : MSSAInstr} {env : Scope} {k : Nat}

theorem enteredArch (ok : NativeLower.enter c s = .ok (d,t)) : d.arch = c.arch := by
  unfold NativeLower.enter at ok
  split at ok <;> try contradiction
  rename_i pt hit
  by_cases index : pt.site = s.site
  case neg => simp only [ite_eq_left (bne_iff_ne.mpr index)] at ok; contradiction
  simp only [index,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at ok
  split at ok <;> try contradiction
  rename_i ins outs hints
  obtain ⟨saves,save,done⟩ := bindResult ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj done)
  rfl

theorem Sealed.entered (old : Sealed s) (ok : NativeLower.enter c s = .ok (d,t)) :
    Sealed t ∧ t.fresh = s.fresh := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := enterPoint ok
  exact ⟨old,rfl⟩

theorem Sealed.loop (old : Sealed s) (arch : c.arch = .x86_64) (xs : Code) :
    Sealed {((s.emit (xs ++ [jumpTo c s.fresh])).start s.fresh) with fresh := s.fresh+1} := by
  have before : Sealed {s with fresh := s.fresh+1} := old.mono rfl (Nat.le_succ _)
  have flush := (before.finish ((Ends.jump arch (Nat.lt_succ_self s.fresh)).prefixOf xs)).start s.fresh
  exact flush

theorem Sealed.stepped (old : Sealed s) (arch : c.arch = .x86_64)
    (ok : NativeLower.step c s i = .ok t) : Sealed t ∧ s.fresh ≤ t.fresh := by
  unfold NativeLower.step at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  repeat' first
    | contradiction
    | obtain ⟨_,_,ok⟩ := bindResult ok
    | split at ok
  all_goals
    cases Except.ok.inj ok
    first
    | exact ⟨old,Nat.le_refl _⟩
    | refine ⟨?_,Nat.le_succ _⟩
      simp only [Sealed,Out.emit,Out.start,List.reverseAux_eq,List.reverse_append,
        List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,jumpTo,arch,
        Array.toList_push,List.mem_append,List.mem_singleton]
      intro b hit
      rcases hit with prior|rfl
      · exact (old _ prior).more (Nat.le_succ _)
      simp only [List.reverse_reverse]
      refine ⟨_,_,rfl,trivial,?_⟩
      intro f j h
      change (if c.f.id == f then some s.fresh else none) = some j at h
      split at h <;> first | contradiction | cases h; exact Nat.lt_succ_self _

theorem Sealed.transfer {ps xs} (old : Sealed s) (arch : c.arch = .x86_64)
    (bound : k < s.fresh) (ok : transferCode c env s k ps xs = .ok t) :
    Complete t ∧ s.fresh ≤ t.fresh := by
  unfold transferCode at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := bindResult ok
  cases Except.ok.inj eq
  exact ⟨old.finish ((Ends.jump arch bound).prefixOf _),Nat.le_refl _⟩

end LambekX86Proof.Flat.Stitch.Listing
