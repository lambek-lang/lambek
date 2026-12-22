import LambekX86Proof.ValFlatAnchoredNeeds
import LambekX86Proof.ValFlatTemplatesAluFrame

/-! Recover the exact intervals reserved by the final loop in frame.
Even a zero-byte colour consumes one physical byte. -/
namespace LambekX86Proof.Flat.Stitch
open LambekBackend NativeLower LambekSpec

namespace LocalLayout

abbrev Table := List (Nat × Nat)
abbrev State := NativeFrame × Table

def place (x : Nat × Nat × Nat) (s : State) : Except String (ForInStep State) := do
  let (k,n,a) := x
  if a == 0 || a &&& (a-1) != 0 then throw "invalid stack alignment"
  let (next,off) := reserve s.1 (max 1 n) a
  return .yield (next,(k,off)::s.2)

variable {xs : Colours} {s z : State} {k n a : Nat}

theorem cons (run : forIn ((k,n,a)::xs) s place = .ok z) :
    Verify.pow2 a = true ∧
    forIn xs ({s.1 with
      bytes := alignUp s.1.bytes a + max 1 n, align := max s.1.align a,
      slots := ⟨alignUp s.1.bytes a,max 1 n,a⟩ :: s.1.slots},
      (k,alignUp s.1.bytes a)::s.2) place = .ok z := by
  rw [List.forIn_cons] at run
  obtain ⟨q,h,r⟩ := Alu.bindOk run
  simp only [place] at h
  split at h
  · contradiction
  rename_i valid
  cases h
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,not_or,Decidable.not_not] at valid
  refine ⟨by simp [Verify.pow2,valid],?_⟩
  simpa [reserve] using r

theorem monotone (run : forIn xs s place = .ok z) :
    s.1.bytes ≤ z.1.bytes ∧ s.1.align ≤ z.1.align ∧
    ∀ j ∉ xs.map Prod.fst, z.2.lookup j = s.2.lookup j := by
  induction xs generalizing s with
  | nil => rw [List.forIn_nil] at run; cases run; exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨k,n,a⟩ := x
    obtain ⟨pow,rest⟩ := cons run
    obtain ⟨lo,al,lookup⟩ := ih rest
    have pos := (bne_iff_ne.mp (Bool.and_eq_true_iff.mp pow).1)
    refine ⟨Nat.le_trans (Alu.align_ge _ _ pos) (Nat.le_trans (Nat.le_add_right ..) lo),
      Nat.le_trans (Nat.le_max_left ..) al,?_⟩
    intro j miss
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    rw [lookup _ miss.2]
    simp [List.lookup,beq_eq_false_iff_ne.mpr miss.1]

def Room (xs : Colours) (first stop align : Nat) (slots : Table) :=
  ∀ k n a, (k,n,a) ∈ xs → ∃ off, slots.lookup k = some off ∧
    first ≤ off ∧ off + max 1 n ≤ stop ∧ Verify.pow2 a = true ∧
    off % a = 0 ∧ a ≤ align

theorem room (run : forIn xs s place = .ok z) (nd : (xs.map Prod.fst).Nodup) :
    Room xs s.1.bytes z.1.bytes z.1.align z.2 := by
  induction xs generalizing s with
  | nil => intro _ _ _ hit; contradiction
  | cons x xs ih =>
    obtain ⟨k,n,a⟩ := x
    obtain ⟨pow,rest⟩ := cons run
    obtain ⟨lo,al,lookup⟩ := monotone rest
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    have start := Alu.align_ge s.1.bytes a (bne_iff_ne.mp (Bool.and_eq_true_iff.mp pow).1)
    intro j m b hit
    rcases List.mem_cons.mp hit with now|later
    · cases now
      exact ⟨_,by rw [lookup _ miss]; simp [List.lookup],start,lo,pow,
        by simp [alignUp],Nat.le_trans (Nat.le_max_right ..) al⟩
    obtain ⟨off,get,bound,endAt,ok,align,le⟩ := ih rest tail _ _ _ later
    exact ⟨off,get,Nat.le_trans start (Nat.le_trans (Nat.le_add_right ..) bound),endAt,ok,align,le⟩

def Separate (xs : Colours) (slots : Table) :=
  ∀ k n a, (k,n,a) ∈ xs → ∀ j m b, (j,m,b) ∈ xs → k ≠ j →
    ∀ p q, slots.lookup k = some p → slots.lookup j = some q →
      p + max 1 n ≤ q ∨ q + max 1 m ≤ p

theorem separate (run : forIn xs s place = .ok z) (nd : (xs.map Prod.fst).Nodup) :
    Separate xs z.2 := by
  induction xs generalizing s with
  | nil => intro _ _ _ hit; contradiction
  | cons x xs ih =>
    obtain ⟨k,n,a⟩ := x
    obtain ⟨_,rest⟩ := cons run
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    have loc : z.2.lookup k = some (alignUp s.1.bytes a) := by
      rw [(monotone rest).2.2 _ miss]
      simp [List.lookup]
    have lower {j m b q} (hit : (j,m,b) ∈ xs) (get : z.2.lookup j = some q) :
        alignUp s.1.bytes a + max 1 n ≤ q := by
      obtain ⟨_,eq,lo,_⟩ := room rest tail _ _ _ hit
      cases Option.some.inj (eq.symm.trans get)
      exact lo
    intro i u c first j m b second ne p q gp gq
    rcases List.mem_cons.mp first with now|left
    · cases now
      cases Option.some.inj (loc.symm.trans gp)
      rcases List.mem_cons.mp second with eq|right
      · cases eq; exact (ne rfl).elim
      exact .inl (lower right gq)
    rcases List.mem_cons.mp second with now|right
    · cases now
      cases Option.some.inj (loc.symm.trans gq)
      exact .inr (lower left gp)
    exact ih rest tail _ _ _ left _ _ _ right ne _ _ gp gq

end LocalLayout
end LambekX86Proof.Flat.Stitch
