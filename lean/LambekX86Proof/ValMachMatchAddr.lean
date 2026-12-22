import LambekX86Proof.ValMachArmBase
import LambekX86Proof.ValMachField

/-! Address selection for sibling fields uses the context preceding
the entire projection. Each fresh LEA preserves that selection. -/
namespace LambekX86Proof.ValMach
open LambekSpec LambekBackend
open LambekBackend.ValMach (Ctx)

variable {c : Ctx} {x y : Verify.Ctx} {ptr d : Nat} {mode : AddrMode}

theorem leaGet (c : Ctx) (mode : AddrMode) (d : Nat) :
    (c.add (.leaAddr mode d)).facts = c.facts.put d (c.fact (.leaAddr mode d)) := by
  rw [added]; rfl

theorem ArmBase.lea (base : ArmBase x y c)
    (fresh : x.vs.size ≤ d) (lt : d < y.vs.size) (j n) :
    (c.add (.leaAddr mode d)).base j n = c.base j n := by
  by_cases eq : j = d
  · subst j
    rw [base.fresh _ fresh lt,Ctx.base,leaGet,Verify.Table.get_put_same]
    cases mode <;> rfl
  rw [Ctx.base,leaGet,Verify.Table.get_put_ne _ _ eq,addFrames]
  rfl

theorem ArmBase.leaNext {z : Verify.Ctx} (base : ArmBase x y c)
    (fresh : x.vs.size ≤ d) (lt : d < y.vs.size) (grow : x.vs.size ≤ z.vs.size) :
    ArmBase z y (c.add (.leaAddr mode d)) :=
  ⟨base.bound.change (stable ..).1 grow,fun i lo hi n =>
    (base.lea fresh lt i n).trans (base.fresh _ (Nat.le_trans grow lo) hi n)⟩

theorem ArmBase.address (base : ArmBase x y c)
    (fresh : x.vs.size ≤ d) (lt : d < y.vs.size) (live : ptr < x.vs.size) (off) :
    (c.add (.leaAddr mode d)).addr ptr off = c.addr ptr off := by
  have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le (base.bound.reg live) fresh)
  obtain ⟨al,ft,_⟩ := stable c (.leaAddr mode d)
  have reg : (c.add (.leaAddr mode d)).reg ptr = c.reg ptr := by rw [Ctx.reg,al]; rfl
  simp only [Ctx.addr,reg,Ctx.dep,ft,leaGet,Verify.Table.get_put_ne _ _ ne,
    base.lea fresh lt]
  cases c.facts.get (c.reg ptr) with
  | none => rfl
  | some ins =>
    cases ins <;> rfl

end LambekX86Proof.ValMach
