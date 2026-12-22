import LambekX86Proof.ValFlatAnchoredListing

/-! The labels reserved by enclosing joins and remaining arms complete
the emitted labels to a permutation of the whole allocated range. -/
namespace LambekX86Proof.Flat.Stitch.Listing
open LambekBackend NativeLower

def Supply (s : Out) (pending : List Nat) : Prop :=
  List.Perm (s.blocks.toList.map NativeBlock.id ++ s.label :: pending) (List.range s.fresh)

variable {s t : Out} {c d : Ctx} {m : MSSAProg} {env : Scope}
  {e : MSSAExpr} {ls : List Nat} {l : Nat}

theorem Supply.start (old : Supply s (l :: ls)) : Supply (s.start l) ls := by
  simpa only [Supply,Out.start,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append] using old

theorem Supply.reserve (old : Supply s ls) :
    Supply {s with fresh := s.fresh+1} (s.fresh::ls) := by
  unfold Supply
  rw [List.range_succ]
  apply List.Perm.trans _ (old.append_right [s.fresh])
  rw [List.append_assoc,List.cons_append]
  exact ((List.perm_append_singleton _ ls).symm.cons _).append_left _

theorem Supply.arms (old : Supply s ls) (n : Nat) :
    Supply {s with fresh := s.fresh+n} ((List.range n).map (s.fresh+·) ++ ls) := by
  unfold Supply
  rw [List.range_add]
  apply List.Perm.trans _ (old.append_right _)
  rw [List.append_assoc,List.cons_append]
  exact (List.perm_append_comm.cons _).append_left _

theorem Supply.entered (old : Supply s ls) (ok : NativeLower.enter c s = .ok (d,t)) :
    Supply t ls := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := enterPoint ok
  exact old

theorem Supply.stepped {i : MSSAInstr} (old : Supply s ls)
    (ok : NativeLower.step c s i = .ok t) : Supply t ls := by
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
    first | exact old | simpa only [Supply,Out.start,Out.emit,Array.toList_push,List.map_append,List.map_cons,List.map_nil] using old.reserve.start

theorem Supply.transfer {ps xs} (old : Supply s ls)
    (ok : transferCode c env s l ps xs = .ok t) : Supply t ls := by
  unfold transferCode at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,eq⟩ := bindResult ok
  cases Except.ok.inj eq
  exact old

theorem Supply.expression (old : Supply s ls) (valid : checkScalarExpr m e = true)
    (ok : NativeLower.expr c env s e = .ok t) : Supply t ls := by
  induction e using MSSAExpr.rec (motive_2 := fun es =>
    checkScalarArms m es = true → ∀ {c env s} {ids : List Nat} {t ls}, ids.length = es.length →
      Supply s (ids ++ ls) → NativeLower.arms c env s ids es = .ok t → Supply t ls)
      generalizing c env s t ls
  case nil _ c env s ids t ls len prior ok =>
    cases List.eq_nil_of_length_eq_zero len
    rw [NativeLower.arms] at ok
    cases ok
    exact prior
  case cons a es one rest valid c env s ids t ls len prior ok =>
    cases ids with
    | nil => contradiction
    | cons l ids =>
      rw [NativeLower.arms] at ok
      obtain ⟨_,first,last⟩ := bindResult ok
      obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp valid
      exact rest hs (Nat.succ.inj len) (one (Supply.start prior) h first) last
  case spawn | join => contradiction
  all_goals
    rw [NativeLower.expr] at ok
    obtain ⟨⟨d,u⟩,atSite,run⟩ := bindResult ok
    have now := old.entered atSite
    dsimp only at run
  case step ih =>
    obtain ⟨_,step,tail⟩ := bindResult run
    exact ih (now.stepped step) (Bool.and_eq_true_iff.mp valid).2 tail
  case call k xs ds abi n ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    have validNext : checkScalarExpr m n = true := by
      cases k <;> first | exact (Bool.and_eq_true_iff.mp valid).2 | contradiction
    exact ih (s := _) (by exact now) validNext run
  case jp body cont =>
    obtain ⟨_,next,run⟩ := bindResult run
    obtain ⟨⟨_,_⟩,binder,run⟩ := bindResult run
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp valid
    exact body ((cont now.reserve b next).start.entered binder) a run
  case loop ih =>
    obtain ⟨moves,_,body⟩ := bindResult run
    cases h : d.arch <;> simp only [h] at body
    all_goals
      refine ih ?_ valid body
      simpa only [Supply,Out.start,Out.emit,Array.toList_push,List.map_append,List.map_cons,List.map_nil] using now.reserve.start
  case branch q es ih =>
    obtain ⟨_,_,run⟩ := bindResult run
    obtain ⟨_,_,run⟩ := bindResult run
    refine ih valid ?_ ?_ run
    · simp
    exact now.arms es.length
  case jmp | contLoop =>
    split at run <;> try contradiction
    exact now.transfer run
  all_goals
    repeat' first
      | contradiction
      | obtain ⟨_,_,run⟩ := bindResult run
      | split at run
    all_goals
      cases Except.ok.inj run
      exact now

theorem Supply.complete (ok : Supply t []) :
    List.Perm ((completed t).map NativeBlock.id) (List.range t.fresh) := by
  simpa only [Supply,completed,Array.toList_push,List.map_append,List.map_cons,List.map_nil] using ok

end LambekX86Proof.Flat.Stitch.Listing
