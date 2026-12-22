import LambekX86Proof.ValMachSavedBank

/-! Readiness excludes unbound names. If such a name were ready, the
same machine register would have to contain both 0 and 1. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx ports)

variable {s m : MSSAState} {c : Ctx} {r : RawState}
  {x y : Verify.Ctx} {low high i : Nat} {ps : ValPorts}

theorem Parameters.range (params : Parameters c x ps y)
    (mem : i ∈ (ports ps).map Prod.fst) : x.vs.size ≤ i ∧ i < y.vs.size := by
  have inside : i ∈ ps.map Prod.fst := by
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨j,ty⟩,js,eq⟩ := List.mem_filterMap.mp hit
    change (if ty.isZeroSlot then none else some (j,VClass.gpr)) = _ at eq
    split at eq <;> try contradiction
    cases eq
    exact List.mem_map.mpr ⟨_,js,rfl⟩
  refine ⟨params.bounds.2 i inside,?_⟩
  obtain ⟨_,_,_,right,fold,_⟩ := params
  rw [← right]
  exact (portBounds fold).2 _ inside

theorem Retains.bind {ws}
    (h : Bank x c r s.toMSSACore low high) (params : Parameters c x ps y)
    (lim : y.vs.size ≤ low)
    (values : RawMachine.bindVals s.regs ((ports ps).map Prod.fst) ws = some m.regs)
    (heap : Extends s.heap m.heap) : Retains c s m := by
  intro i hit
  have outside : i ∉ (ports ps).map Prod.fst := by
    intro mem
    have := params.range mem
    have := h.ready hit
    omega
  have eq {xs ws rs ts} (bind : RawMachine.bindVals rs xs ws = some ts) (no : i ∉ xs) :
      ts.find? i = rs.find? i := by
    induction xs generalizing ws rs with
    | nil => cases ws <;> cases bind; rfl
    | cons j xs ih =>
      cases ws with
      | nil => contradiction
      | cons val ws =>
        simp only [List.mem_cons,not_or] at no
        rw [ih (rs := rs.insert j val) bind no.2,SortedMap.find?_insert_ne _ _ no.1]
  obtain ⟨v,hv⟩ := h.words
  obtain ⟨_,_,_,_,av⟩ := h.known v hv.scoped
  have val := av i hit
  rw [val]
  obtain ⟨_,get,bits⟩ := option_bind_some val
  exact Option.bind_eq_some_iff.mpr ⟨_,(eq values outside).trans get,heap.bits bits⟩

end LambekX86Proof.ValMach
