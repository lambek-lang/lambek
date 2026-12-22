import LambekX86Proof.ValFlatAnchoredBudget

namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower RegAlloc

variable {m : MSSAProg} {fn : MSSAFunc} {labels env scope : Scope}
  {e n body : MSSAExpr} {ps : MPorts} {j id : Nat} {xs : List Nat} {i : MSSAInstr}
  {k : MCallTarget} {abi : CallABI} {ds : List Nat} {q : MachCond} {es : List MSSAExpr}

theorem Budget.start (arch : m.arch = .x86_64) (fn : MSSAFunc) : Budget m fn {} fn.body := by
  unfold Budget requirements needs
  rw [arch]
  exact ⟨{},_,⟨fun _ => rfl,rfl⟩,Fits.refl _⟩

theorem Budget.step (old : Budget m fn labels (.step i n)) : Budget m fn labels n := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn] at fit
  exact ⟨_,_,ports,fit⟩

theorem Budget.call (old : Budget m fn labels (.call k xs ds abi n)) :
    Budget m fn labels n ∧ abi.stackBytes ≤ (requirements m fn).outgoing ∧
    abi.sretBytes ≤ (requirements m fn).results ∧
    (targetRegs k ≠ [] → (requirements m fn).indirect = true) := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn] at fit
  have room := (Fits.tree _ _ _ _ _).trans fit
  refine ⟨⟨_,_,ports,fit⟩,Nat.le_trans (Nat.le_max_right ..) room.arguments,
    Nat.le_trans (Nat.le_max_right ..) room.results,fun h => room.target ?_⟩
  simp [Needs.transfer,Needs.call,h]

theorem Budget.arm (old : Budget m fn labels (.branch q es)) (hit : e ∈ es) :
    Budget m fn labels e := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn] at fit
  induction hit generalizing a with
  | head =>
    rw [armNeeds] at fit
    exact ⟨_,_,ports,(Fits.arms _ _ _ _ _).trans fit⟩
  | tail _ _ ih => rw [armNeeds] at fit; exact ih _ fit

theorem Budget.join (old : Budget m fn labels (.jp j ps body n))
    (same : scope.joins = labels.joins ∧ scope.back = labels.back) (id : Nat) :
    Budget m fn scope body ∧ Budget m fn {scope with joins := scope.joins.put j (id,ps)} n := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn] at fit
  have p : Ports env scope :=
    ⟨fun i => by rw [same.1,ports.joins],by rw [same.2,ports.loop]⟩
  refine ⟨⟨_,_,p,(Fits.tree _ _ _ _ _).trans fit⟩,⟨{env with joins := env.joins.put j (0,ps)},_,⟨?_,p.loop⟩,fit⟩⟩
  intro i
  dsimp only
  by_cases eq : i = j
  · subst i
    rw [LambekSpec.Verify.Table.get_put_same,LambekSpec.Verify.Table.get_put_same]
    rfl
  rw [LambekSpec.Verify.Table.get_put_ne _ _ eq,LambekSpec.Verify.Table.get_put_ne _ _ eq,p.joins]

def CycleRoom (m : MSSAProg) (fn : MSSAFunc) (xs : List Nat) (ps : MPorts) :=
  ∃ a : Needs, (a.transfer .w64 fn.classes (homes fn) xs ps).stage ≤ (requirements m fn).stage

theorem Budget.loop (old : Budget m fn labels (.loop xs ps body))
    (same : scope.joins = labels.joins) (id : Nat) :
    CycleRoom m fn xs ps ∧ Budget m fn {scope with back := some (id,ps)} body := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn] at fit
  exact ⟨⟨a,((Fits.tree _ _ _ _ _).trans fit).stage⟩,
    ⟨{env with back := some (0,ps)},_,⟨fun i => by dsimp only; rw [same,ports.joins],rfl⟩,fit⟩⟩

theorem Budget.jump (old : Budget m fn labels (.jmp j xs)) (hit : labels.joins.get j = some (id,ps)) :
    CycleRoom m fn xs ps := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn,ports.joins,hit] at fit
  exact ⟨a,fit.stage⟩

theorem Budget.back (old : Budget m fn labels (.contLoop xs)) (hit : labels.back = some (id,ps)) :
    CycleRoom m fn xs ps := by
  obtain ⟨env,a,ports,fit⟩ := old
  rw [needsIn,ports.loop,hit] at fit
  exact ⟨a,fit.stage⟩

end LambekX86Proof.Flat.Stitch
