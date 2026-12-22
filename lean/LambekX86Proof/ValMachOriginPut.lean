import LambekX86Proof.ValMachOrigin
import LambekX86Proof.ValMachScope

/-! Extend provenance through a single fresh raw definition. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

def ForPut (x : Verify.Ctx) (c : Ctx) (r : RawState) (d : Nat) (val : RawVal) (op : MSSAInstr) :=
  ∀ i j, Moves op i j → j = d ∧
    ∀ l o, val = .ptr l o → Aliases c r → i < x.vs.size ∧ r.regs.find? i = some (.ptr l o)

variable {x y : Verify.Ctx} {r out : RawState} {s : MSSACore} {c : Ctx}
  {val : RawVal} {i d : Nat} {op : MSSAInstr}

theorem ForPut.no (h : ∀ i d, ¬Moves op i d) : ForPut x c r d val op :=
  fun i j m => False.elim (h i j m)

theorem ForPut.word {w} (defs : op.defs = [d]) : ForPut x c r d (.word w) op := by
  rintro i j (rfl|rfl|⟨_,rfl⟩) <;> cases defs <;> exact ⟨rfl,by intro _ _ eq; cases eq⟩

theorem ForPut.copy (hit : r.regs.find? i = some val) (lt : i < x.vs.size) :
    ForPut x c r d val (.movReg (c.reg i) d) := by
  rintro a b (eq|eq|⟨_,eq⟩) <;> cases eq
  refine ⟨rfl,?_⟩
  rintro l o rfl al
  rcases al.copy i with eq|⟨_,get,_⟩
  · rw [eq]
    exact ⟨lt,hit⟩
  rw [hit] at get
  cases get

theorem Routed.put (h : Routed x c r s) (fresh : x.vs.size ≤ d) (lt : d < y.vs.size) :
    Routed y c (RawMachine.put r d val) s :=
  h.change (Nat.le_trans fresh (Nat.le_of_lt lt)) (fun j bound => by
    rw [RawMachine.put,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le bound fresh))])
    rfl rfl rfl rfl

theorem Routed.install (h : Routed x c r s) (fresh : x.vs.size ≤ d) (lt : d < y.vs.size)
    (alias : Aliases c r) (step : ForPut x c r d val op) :
    Routed y (c.add op) (RawMachine.put r d val) s := by
  apply (h.put fresh lt).add
  intro i j mov
  obtain ⟨rfl,copy⟩ := step _ _ mov
  refine ⟨lt,?_⟩
  intro l o hit
  rw [RawMachine.put,SortedMap.find?_insert_same] at hit
  obtain ⟨le,get⟩ := copy _ _ (Option.some.inj hit) alias
  rw [RawMachine.put,SortedMap.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le le fresh)),get]
  exact ⟨Nat.lt_of_lt_of_le le (Nat.le_trans fresh (Nat.le_of_lt lt)),rfl⟩

theorem Routed.child (h : Routed x c r s) (k) : Routed x (c.child k) r s := by
  rcases ValMach.child c k with same|same <;> rw [same] <;> exact {h with}

end LambekX86Proof.ValMach
