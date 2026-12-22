import LambekX86Proof.ValFlatAnchoredOwnership

namespace LambekX86Proof.Flat.Stitch
open LambekBackend RegAlloc LambekSpec
open _root_.X86 _root_.X86.User _root_.X86.User.Linux RuntimeWP Ctrl

variable {view : ElfView} {l : FlatLayout} {m : MSSAProg} {r : Run view l m} {pt : Point}
  {h g : RawHeap} {map updated : HeapMap} {fp : Footprint} {v y : V}
  {ss : MSSASlots} {limit sp top low high i n k cost off addr al : Nat} {b : AllocBlock}
  {s t : MSSAState} {op : MSSAInstr} {e : MSSAExpr} {core dst : MSSACore}
  {fn : MSSAFunc} {fr : NativeLower.Frame} {machine' : MSSAMachine} {log : List UInt64}

/-- An operation below a suspended activation preserves every slot of
the activation. Only user-visible stack blocks can change contents. -/
structure Retention (limit : Nat) (h g : RawHeap) : Prop where
  bits : KeepsBits h g
  locals : ∀ {xs fr sp ss}, limit ≤ sp → Locals xs fr sp h ss → Locals xs fr sp g ss
  prior : ∀ i b, Live g i b → b.isStack = true → limit < b.baseAddr + max 1 b.size →
    ∃ c, Live h i c ∧ c.isStack = true ∧ c.baseAddr = b.baseAddr ∧ c.size = b.size

variable {u : RawHeap} {xs : Colours}

theorem Retention.refl (limit : Nat) (h : RawHeap) : Retention limit h h :=
  ⟨fun _ c hit => ⟨c,hit,rfl,rfl⟩,fun _ l => l,fun _ b live st _ => ⟨b,live,st,rfl,rfl⟩⟩

theorem Retention.trans (one : Retention limit h g) (two : Retention limit g u) :
    Retention limit h u := by
  refine ⟨?_,fun lo l => two.locals lo (one.locals lo l),?_⟩
  · intro i b hit
    obtain ⟨c,hc,base,size⟩ := one.bits i b hit
    obtain ⟨d,hd,addr,sz⟩ := two.bits i c hc
    exact ⟨d,hd,addr.trans base,sz.trans size⟩
  intro i b live st hi
  obtain ⟨c,hc,sc,bc,nc⟩ := two.prior i b live st hi
  obtain ⟨d,hd,sd,bd,nd⟩ := one.prior i c hc sc (by rw [bc,nc]; exact hi)
  exact ⟨d,hd,sd,bd.trans bc,nd.trans nc⟩

theorem Retention.raise (one : Retention limit h g) (le : limit ≤ high) :
    Retention high h g :=
  ⟨one.bits,fun lo => one.locals (Nat.le_trans le lo),
    fun _ _ live st hi => one.prior _ _ live st (Nat.lt_of_le_of_lt le hi)⟩

theorem Retention.coverage (one : Retention limit h g) (old : Coverage high h ss)
    (floor : Coverage limit g []) : Coverage high g ss := by
  intro i b live st
  have h := (floor i b live st).resolve_right (by rintro ⟨_,_,m⟩; cases m)
  obtain ⟨c,hc,sc,eq,_⟩ := one.prior i b live st (by omega)
  rw [← eq]
  exact old i c hc sc

theorem Replacement.retain (change : Replacement h g)
    (loc : ∀ {xs fr sp ss}, limit ≤ sp → Locals xs fr sp h ss → Locals xs fr sp g ss) :
    Retention limit h g := by
  refine ⟨change.bits,loc,?_⟩
  intro i b live st _
  obtain ⟨c,hc,bc,nc,sc,_⟩ := change.old i b live
  exact ⟨c,hc,sc.trans st,bc,nc⟩

theorem Locals.dropOther (old : Locals xs fr sp h ss)
    (step : h.freeBlock i = some g) (hit : Live h i b) (hi : b.baseAddr + max 1 b.size ≤ sp) :
    Locals xs fr sp g ss := by
  refine ⟨old.unique,?_⟩
  intro k j cost mem
  obtain ⟨p,c,get,live,stack,eq,rest⟩ := old.slot _ _ _ mem
  have ne : j ≠ i := by
    rintro rfl
    cases Option.some.inj (hit.1.symm.trans live.1)
    rw [eq] at hi
    exact (Nat.not_lt.mpr hi) (Nat.lt_of_le_of_lt (Nat.le_add_right ..)
      (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..))))
  unfold RawHeap.freeBlock at step
  rw [hit.1] at step
  dsimp only at step
  split at step <;> try contradiction
  cases step
  have id := RawHeap.loc_of_find hit.1
  exact ⟨p,c,get,⟨(RawHeap.find_other (b := {b with alive := false})
    (fun eq => ne (eq.symm.trans id)) _).trans live.1,live.2⟩,stack,eq,rest⟩

theorem Mutation.retain (edit : Mutation fp limit h map g updated) :
    Retention limit h g := by
  cases edit with
  | same => exact .refl _ _
  | write step => exact (Replacement.write step).retain (fun _ loc => loc.write step)
  | pop step hit hi =>
    exact (Replacement.free step).retain (fun lo loc => loc.dropOther step hit (Nat.le_trans hi lo))
  | release out => exact (Replacement.free out.free).retain (fun _ loc => out.locals loc)
  | alloc ext =>
    cases ext with
    | same => exact .refl _ _
    | fresh add =>
      refine ⟨.alloc add.step,fun _ loc => add.locals loc,?_⟩
      intro i b live st _
      rcases allocatedPrior add.step live with prior|⟨_,bad,_⟩
      · exact ⟨b,prior,st,rfl,rfl⟩
      exact (Bool.false_ne_true (bad.symm.trans st)).elim
  | push step bound =>
    refine ⟨.alloc step,?_,?_⟩
    · intro xs fr sp ss _ old
      refine ⟨old.unique,?_⟩
      intro k j c hit
      obtain ⟨p,b,get,live,rest⟩ := old.slot _ _ _ hit
      exact ⟨p,b,get,⟨RawHeap.alloc_preserves step live.1,live.2⟩,rest⟩
    intro i b live st hi
    rcases allocatedPrior step live with prior|⟨_,_,base,size⟩
    · exact ⟨b,prior,st,rfl,rfl⟩
    rw [base,size] at hi
    exact (Nat.not_lt.mpr bound hi).elim

end LambekX86Proof.Flat.Stitch
