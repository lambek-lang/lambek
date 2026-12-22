import LambekSpec.RawMachine

namespace LambekSpec
open RawMachine

namespace RawFeatures

variable {s y : RawState} {p : Prog} {t : RawFuncTypes} {c : RawChoice} {limit : Nat}

-- Peel the partial computations, leaving only the state updates.
local macro "features" h:ident : tactic => `(tactic|
  repeat first
    | rfl
    | contradiction
    | (dsimp only at $h:ident)
    | (cases $h:ident <;> first | rfl | assumption)
    | (obtain ⟨_,_,$h:ident⟩ := option_bind_some $h:ident)
    | (split at $h:ident)
    | (unfold RawMachine.bind at $h:ident)
    | (unfold RawMachine.unpack at $h:ident)
    | (unfold RawMachine.splitIndex at $h:ident)
    | (unfold RawMachine.allocate at $h:ident)
    | (unfold RawMachine.access at $h:ident)
    | (unfold RawMachine.release at $h:ident)
    | (unfold RawMachine.enter at $h:ident)
    | (unfold RawMachine.jump at $h:ident)
    | (unfold RawMachine.resume at $h:ident)
    | (unfold RawMachine.call at $h:ident))

theorem alloc {ww : WordWidth} {a n al stack len r d}
    (h : allocate ww s a n al stack len r d = some y) : y.caps = s.caps := by
  features h

theorem mem {op} (h : memory p t limit c s op = some y) : y.caps = s.caps := by
  cases op <;> rw [memory] at h
  case pushStack =>
    unfold push at h
    dsimp only at h
    split at h
    · cases h; rfl
    obtain ⟨_,run,h⟩ := option_bind_some h
    cases h
    have eq := alloc run
    exact eq
  case mkPack =>
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,run,h⟩ := option_bind_some h
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    split at h <;> cases h <;> rfl
  all_goals features h

theorem fields {l off} (fs : List ((VReg × VReg) × FieldLayout)) :
    (fs.foldl (fun u ((d,one),f) => field u l off f d one) s).caps = s.caps := by
  induction fs generalizing s with
  | nil => rfl
  | cons a fs ih => exact ih (s := field s l off a.2 a.1.1 a.1.2)

theorem branch {op k} (h : narrow p t c s op = some (k,y)) : y.caps = s.caps := by
  cases op <;> rw [narrow] at h
  case brMatch =>
    unfold matchArm at h
    features h
    all_goals cases h <;> exact fields _
  case brAllocCell =>
    features h
    all_goals cases h <;> first | rfl | (apply alloc; assumption)
  case brLtIdx =>
    iterate 3 obtain ⟨_,_,h⟩ := option_bind_some h
    obtain ⟨_,run,h⟩ := option_bind_some h
    obtain ⟨_,_,run⟩ := option_bind_some run
    cases run
    features h
  all_goals
    try unfold binary at h
    features h
    all_goals
      first
      | (rename_i run; cases h; features run)
      | (cases h; rfl)

theorem transition {types mm ext} (h : RawMachine.transition p types mm ext limit c s = some y) :
    y.caps = s.caps := by
  unfold RawMachine.transition at h
  obtain ⟨_,_,h⟩ := option_bind_some h
  split at h
  case h_1 =>
    rename_i i next _
    cases i <;> dsimp only at h <;> obtain ⟨_,run,h⟩ := option_bind_some h <;> cases h
    case pure =>
      cases a : evalPure _ _ _ _ _ <;> rw [a] at run <;> cases run; rfl
    case mem =>
      have eq := mem run
      exact eq
    case ghost =>
      unfold ghost at run
      split at run <;> features run
    case effect =>
      unfold effect at run
      split at run <;> features run
  case h_10 =>
    obtain ⟨⟨_,_⟩,run,h⟩ := option_bind_some h
    obtain ⟨_,_,h⟩ := option_bind_some h
    cases h
    have eq := branch run
    exact eq
  all_goals features h

end RawFeatures

theorem stepRaw_caps {p types mm ext limit c s y}
    (h : stepRaw p types mm ext limit c s = .ok y) : y.caps = s.caps := by
  unfold stepRaw at h
  split at h
  · split at h <;> cases h
    exact RawFeatures.transition (by assumption)
  cases h; rfl

end LambekSpec
