import LambekX86Proof.ValMachOrigin

/-! Copies retain locations. All other in-block definitions make
words, even when the source has formed a derived pointer. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {a : MSSAMachine} {s t : MSSACore} {x : Verify.Ctx} {r : RawState}
  {c : Ctx} {op : MSSAInstr} {d j : Nat} {xs : List UInt64}

theorem Known.put {val} (known : Known x c r s) (fresh : Origin r x d val) :
    Known x (c.bind [d]) r (s.put d val) := by
  intro i hit b get
  change (c.ready.put d ()).get i = _ at hit
  change (s.regs.insert d val).find? i = _ at get
  by_cases eq : i = d
  · subst i
    rw [SortedMap.find?_insert_same] at get
    cases get
    exact fresh
  rw [SortedMap.find?_insert_ne _ _ eq] at get
  rw [Verify.Table.get_put_ne _ _ eq] at hit
  exact known _ hit _ get

private theorem fromMove {val} (known : Known x c r s) (route : CopyRule x r op)
    (ready : c.available op.uses = true) (mov : Moves op j d)
    (get : s.regs.find? j = some val) : Known x (c.bind [d]) r (s.put d val) := by
  have mem : j ∈ op.uses := by
    rcases mov with rfl|rfl|⟨_,rfl⟩ <;> exact .head _
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ready j mem)
  exact known.put (route.move mov (known j hit val get))

private theorem popRegs {k} (go : s.pop k = some t) : t.regs = s.regs := by
  unfold MSSACore.pop at go
  split at go <;> try contradiction
  repeat obtain ⟨_,_,go⟩ := option_bind_some go
  cases go
  rfl

theorem Known.step (known : Known x c r s) (ready : Ready c op) (route : CopyRule x r op)
    (go : stepMSSAInstr a s op = some (t,xs)) : Known x (c.bind op.defs) r t := by
  have plain := ready.2.2
  cases op <;> rw [stepMSSAInstr] at go <;> try contradiction
  case movReg j d | slotCast j d =>
    obtain ⟨_,hit,go⟩ := option_bind_some go
    cases go
    exact fromMove (j := j) known route ready.1 (by unfold Moves; simp) hit
  case stackFree =>
    obtain ⟨_,pop,go⟩ := option_bind_some go
    cases go
    exact known.change (Nat.le_refl _) (fun _ _ => rfl) rfl (popRegs pop)
  case store =>
    iterate 2 obtain ⟨_,_,go⟩ := option_bind_some go
    split at go <;> try contradiction
    iterate 2 obtain ⟨_,_,go⟩ := option_bind_some go
    cases go
    exact known
  all_goals
    repeat obtain ⟨_,_,go⟩ := option_bind_some go
    cases go
    first | exact known | exact known.put .word

end LambekX86Proof.ValMach
