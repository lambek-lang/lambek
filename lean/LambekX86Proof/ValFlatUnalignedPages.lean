import LambekX86Proof.MemControlWP

/-! A one-page translation issues exactly one request. For two pages we
also have to allow either request to overtake the other, even when the
first answer was a fault. In that case the delayed bit stays set. -/
namespace X86.User.WpEnv.Unaligned
open Prog
variable {s : WpEnv} {x : InstrState} {α β : Type} {a : α} {b : β}
  {t : Prog α} {u : Prog β} {la : U64} {kind : AccessKind}

theorem choice {Q d} (k : ∀ b, Q b x) : s.Wp (shows d) x Q :=
  ⟨trivial, fun b _ => k b⟩

private theorem either {Q} (k : ∀ b, Q b x) : s.Wp anyBool x Q :=
  ⟨trivial, fun _ _ => k _⟩

/-- The responses admitted by the user model for a mapped page. -/
inductive Page (s : WpEnv) (x : InstrState) (a : α) : Prog α → Prop
  | ask {la : U64} {acc : Access} {p} {k : Translation → Prog α}
      (model : Req.Modelled s.space x.saved (.translate la acc))
      (mapped : s.space.lookup acc.kind la.toNat = some p)
      (ok : k (.ok p) = .ret a)
      (fault : ∀ e, k (.pageFault e) = .exit (.raise (.pageFault la acc e))) :
      Page s x a (.ask (.translate la acc) k)

private theorem askMapped {la : U64} {acc : Access} {p} {k : Translation → Prog α} {Q}
    (model : Req.Modelled s.space x.saved (.translate la acc))
    (mapped : s.space.lookup acc.kind la.toNat = some p)
    (ok : s.Wp (k (.ok p)) x Q)
    (fault : ∀ e, s.Wp (k (.pageFault e)) {x with delayed := true} Q) :
    s.Wp (.ask (.translate la acc) k) x Q := by
  refine ⟨model, ?_, fault, fun _ bad => nomatch mapped.symm.trans bad.refused⟩
  rw [AddressSpace.translate, mapped]
  exact ok

theorem Page.wp {Q} (h : Page s x a t) (rs : s.Restarts x) (next : Q a x) : s.Wp t x Q := by
  cases h with
  | ask model mapped ok fault =>
    refine askMapped model mapped ?_ fun e => ?_
    · rw [ok]; exact next
    rw [fault]
    exact rs _ _ e (Option.isSome_of_eq_some mapped)

private theorem Page.singleton (h : Page s x a t) :
    Page s x [a] (interleaveAll [t]) := by
  cases h with
  | @ask la acc p k model mapped ok fault =>
    change Page _ _ _ (.ask (.translate la acc) fun ans =>
      (interleave (k ans) (.ret ([] : List α))).bind fun z => .ret (z.1 :: z.2))
    refine .ask model mapped ?_ fun e => ?_
    · rw [ok]; rfl
    rw [fault]; rfl

private theorem overFault {e Q} (h : Page s x b u) (rs : s.Restarts x)
    (fault : s.onFault e {x with delayed := true}) :
    s.Wp (interleave (.exit (.raise e) : Prog α) u) {x with delayed := true} Q := by
  cases h with
  | @ask la acc p k model mapped ok bad =>
    rw [interleave, overtake]
    refine .bind (either fun b => ?_)
    cases b
    · exact fault
    refine askMapped model mapped ?_ fun cause => ?_
    · rw [ok]; exact fault
    rw [bad, overtake]
    refine .bind (either fun b => ?_)
    cases b
    · exact fault
    exact rs la acc cause (Option.isSome_of_eq_some mapped)

private theorem pair {Q} (left : Page s x a t) (right : Page s x b u)
    (rs : s.Restarts x) (next : Q (a,b) x) : s.Wp (interleave t u) x Q := by
  cases left with
  | @ask la acc p k model mapped ok fault =>
    have first {v} (h : Page s x b v) :
        s.Wp (.ask (.translate la acc) fun ans => interleave (k ans) v) x Q := by
      refine askMapped model mapped ?_ fun e => ?_
      · rw [ok, interleave]; exact .bind (h.wp rs next)
      rw [fault]
      exact overFault h rs (rs _ _ _ (Option.isSome_of_eq_some mapped))
    cases right with
    | @ask lb ac q f model' mapped' ok' fault' =>
      rw [interleave, overtake]
      refine .bind (either fun b => ?_)
      cases b
      · exact first (.ask model' mapped' ok' fault')
      refine askMapped model' mapped' ?_ fun e => ?_
      · rw [ok', overtake]
        refine askMapped model mapped ?_ fun e => ?_
        · rw [ok]; exact next
        rw [fault]; exact rs _ _ _ (Option.isSome_of_eq_some mapped)
      rw [fault', overtake]
      have pending := rs lb ac e (Option.isSome_of_eq_some mapped')
      refine .bind (either fun b => ?_)
      cases b
      · refine askMapped model mapped ?_ fun e' => ?_
        · rw [ok]; exact pending
        rw [fault, interleave, overtake]
        refine .bind (either fun b => ?_)
        cases b
        · exact rs la acc e' (Option.isSome_of_eq_some mapped)
        exact pending
      exact pending

theorem pages {a b : Loc} {t u : Prog Loc} {d Q}
    (left : Page s x a t) (right : Page s x b u)
    (rs : s.Restarts x) (next : Q [a,b] x) :
    s.Wp (Physical.retried (parAll d [t,u])) x Q := by
  have once {P} (k : P [a,b] x) : s.Wp (parAll d [t,u]) x P := by
    refine .bind (choice fun reorder => ?_)
    cases reorder
    · exact .bind (left.wp rs (.bind (.bind (right.wp rs k))))
    exact .bind (pair left right.singleton rs k)
  refine .bind (once (.bind (choice fun again => ?_)))
  cases again
  · exact next
  exact once next

end X86.User.WpEnv.Unaligned
