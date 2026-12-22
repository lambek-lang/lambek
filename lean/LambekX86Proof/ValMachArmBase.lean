import LambekX86Proof.ValMachCurrent

/-! No freshly reserved arm name can denote a live stack base. The
source valuation is arbitrary there, whereas the slot has fixed bits. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

structure ArmBase (x y : Verify.Ctx) (t : Ctx) : Prop where
  bound : Bound t x
  fresh : ∀ i, x.vs.size ≤ i → i < y.vs.size → ∀ n, t.base i n = .baseDisp i n

theorem Current.armBase {p types a r s t x low high} {y : Verify.Ctx}
    (h : Current p types a r s t x low high) (lim : y.vs.size ≤ low) : ArmBase x y t := by
  refine ⟨h.bound,?_⟩
  intro i lo hi n
  unfold Ctx.base
  split
  · rename_i k bytes al root alloc
    split
    · rename_i live
      obtain ⟨v,hv⟩ := h.words
      have fix (w : UInt64) : ∃ l size, (colours r.hwStack).lookup k = some (l,size) ∧
          mssaBits r.heap (.ptr l 0) = some w := by
        have sc : Scoped r x (Patched v i w) := by
          intro j small a get
          rw [Patched,ite_eq_right (by omega : j ≠ i)]
          exact hv j a get
        obtain ⟨z,fill,tr,facts,_⟩ := h.bank.known _ sc
        have addr := (tr.addr facts).stack alloc (eq_of_beq live)
        rw [fill.source i (Nat.lt_of_lt_of_le hi lim),Patched,ite_eq_left rfl] at addr
        exact addr
      obtain ⟨_,_,a,b⟩ := fix 0
      obtain ⟨_,_,c,d⟩ := fix 1
      rw [a] at c
      cases c
      rw [b] at d
      cases d
    rfl
  rfl

end LambekX86Proof.ValMach
